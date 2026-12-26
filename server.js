'use strict';

// The Node host, static room host and client predictor share one simulation.
const Flight = (() => {
  const {sin, cos, atan2, hypot, abs, min, max, sqrt, floor, exp, PI} = Math;
  const clamp = (v,a,b) => max(a,min(b,v));
  const angle = a => atan2(sin(a),cos(a));
  const mix = (a,b,f) => a+(b-a)*f;
  const dt = 1/60, radius = 2500, ceiling = 900;
  const types = {
    jet: {min:68, cruise:196, boost:66, rate:.074, round:940, damage:17, agility:.88},
    prop:{min:43, cruise:148, boost:0, rate:.047, round:790, damage:10, agility:1.21}
  };
  function hash(x,z) {
    let a = Math.imul(x,374761393)+Math.imul(z,668265263);
    a = Math.imul(a^(a>>>13),1274126177);
    return ((a^(a>>>16))>>>0)/4294967296;
  }
  function noise(x,z) {
    const i=floor(x), j=floor(z);
    let a=x-i,b=z-j;
    a*=a*(3-2*a); b*=b*(3-2*b);
    return mix(mix(hash(i,j),hash(i+1,j),a),mix(hash(i,j+1),hash(i+1,j+1),a),b);
  }
  const islands = [
    [-730,-410,850,1070,720],[700,-1160,870,630,545],[1150,280,600,890,405],
    [-1140,1170,700,460,325],[230,1450,455,330,225],[-1980,-750,355,650,265],
    [1930,910,360,450,178],[-60,-2090,550,285,219],[1840,-1350,340,250,130]
  ];
  function height(x,z) {
    const u=x+260*(noise(x/445,z/445)-.5),v=z+270*(noise(z/386,x/386)-.5);
    let h=-120;
    for (const [cx,cz,w,d,peak] of islands) {
      const r=((u-cx)/w)**2+((v-cz)/d)**2;
      if(r<1.6) h=max(h,peak*(1-sqrt(r))-42);
    }
    if(h < -95) return -95;
    const relief=abs(noise(x/243+21,z/243)-.5)*.77+abs(noise(x/98,z/98)-.5)*.33;
    return min(746,h*(1.16-relief)+84*(noise(x/165,z/165)-.5)+27*(noise(x/52,z/52)-.5)+11*(noise(x/22,z/22)-.5));
  }
  const forward = p => ({x:sin(p.h)*cos(p.a),y:sin(p.a),z:-cos(p.h)*cos(p.a)});
  const delta = (a,b) => ({x:b.x-a.x,y:b.y-a.y,z:b.z-a.z});
  const length = d => hypot(d.x,d.y,d.z);
  const dot = (a,b) => a.x*b.x+a.y*b.y+a.z*b.z;
  const velocity = p => {
    const f=forward(p);
    return {x:f.x*p.v,y:f.y*p.v,z:f.z*p.v};
  };
  // Intercept for a round with fixed muzzle velocity in world coordinates.
  function lead(p,t) {
    const d=delta(p,t),v=velocity(t),s=types[p.type].round;
    const b=dot(d,v), c=dot(d,d), k=s*s-dot(v,v);
    const time=(b+sqrt(b*b+k*c))/k;
    return {x:t.x+v.x*time,y:t.y+v.y*time,z:t.z+v.z*time,time};
  }
  function controls(c={}) {
    const axis=n=>Number.isFinite(n)?clamp(n,-1,1):0;
    return {pitch:axis(c?.pitch),roll:axis(c?.roll),yaw:axis(c?.yaw),
      power:axis(c?.power),fire:!!c?.fire,missile:!!c?.missile};
  }
  function fly(p,c,step) {
    const s=types[p.type], recover=p.out>=5;
    p.th=clamp(p.th+c.power*step*.48,0,1);
    let roll=c.roll*1.19,pitch=c.pitch,yaw=c.yaw;
    if(recover) {
      const turn=angle(atan2(-p.x,p.z)-p.h);
      roll=clamp(turn*1.8,-1.25,1.25);
      yaw=clamp(turn*2,-1,1);
      pitch=clamp((clamp((760-p.y)/320,-.62,.48)-p.a)*2.5,-1,1);
      p.th=mix(p.th,.64,1-exp(-2*step));
    }
    const lift=clamp((p.v-s.min*.7)/(s.min*.6),.14,1);
    const agility=s.agility*clamp(1.22-p.v/s.cruise*.4,.64,1.04);
    p.r=mix(p.r,roll,1-exp(-4.5*step));
    p.w=mix(p.w,pitch*agility*lift,1-exp(-5*step));
    p.h+=step*(agility*(sin(p.r)*1.03+yaw*.42)*lift);
    p.a=clamp(p.a+step*(p.w-(1-lift)*.45-.026*sin(p.r)**2-(recover?0:.11*p.a)),-1.39,1.39);
    const desired=s.min+(s.cruise-s.min)*min(1,p.th/.88)+s.boost*max(0,(p.th-.88)/.12);
    const drag=(abs(p.w)*9+sin(p.r)**2*12);
    p.v=clamp(p.v+step*((desired-p.v)*.55-9.81*sin(p.a)-drag),s.min*.74,s.cruise+s.boost+20);
    const v=velocity(p);
    p.x+=v.x*step; p.y+=v.y*step; p.z+=v.z*step;
    p.out=hypot(p.x,p.z)>radius||p.y>ceiling?p.out+step:0;
    return p;
  }
  function createArena() {
    const pilots=new Map(), inputs=new Map();
    let rounds=[],events=[],time=0,serial=0,spawnNumber=0;
    function spawn(p) {
      const first=spawnNumber++===0;
      const theta=first?0:spawnNumber*2.4;
      let x=sin(theta)*1810,z=cos(theta)*1810,y=690,h=-theta;
      if(p.bot) {
        const human=[...pilots.values()].find(q=>!q.bot);
        if(human) {
          const f=forward(human);
          x=human.x+f.x*640+cos(human.h)*68;
          z=human.z+f.z*640+sin(human.h)*68;
          if(hypot(x,z)>2180){x=human.x*.52;z=human.z*.52}
          h=human.h+.06;
          y=clamp(human.y-20, max(400,height(x,z)+100),785);
        }
      }
      Object.assign(p,{x,y,z,h,a:0,r:0,w:0,v:p.type==='jet'?165:119,th:.61,
        hp:100,life:(p.life||0)+1,out:0,shield:p.life?1.5:.45,
        reload:0,gun:0,lock:0,target:'',firing:false});
    }
    function add(id,options={},bot=false) {
      if(pilots.has(id)||pilots.size>=12) return false;
      const name=String(options?.name||'').replace(/[^a-z0-9 _-]/gi,'').trim().slice(0,12).toUpperCase();
      const p={id,type:options?.type==='prop'?'prop':'jet',name:name||'VIPER',bot,kills:0,deaths:0};
      pilots.set(id,p);spawn(p);
      return true;
    }
    function remove(id) {
      pilots.delete(id);inputs.delete(id);
      rounds=rounds.filter(b=>b.owner!==id&&b.target!==id);
    }
    function balance() {
      const count=pilots.size-Number(pilots.has('drone'));
      if(count===1&&!pilots.has('drone')) add('drone',{name:'DRONE 01',type:'prop'},true);
      if(count!==1&&pilots.has('drone')) remove('drone');
    }
    function botPilot(p,enemy) {
      if(time<2.35)return controls({roll:.08,pitch:.02});
      const goal=lead(p,enemy);
      const d=delta(p,goal),dist=length(d);
      const breakAway=dist<275||hypot(p.x,p.z)>1830;
      const heading=breakAway?atan2(-p.x,p.z)+.44:atan2(d.x,-d.z);
      const turn=angle(heading-p.h);
      let targetAngle=breakAway?(650-p.y)/460:atan2(d.y,hypot(d.x,d.z));
      const f=forward(p);
      for(const t of [0,115,250,380]) {
        const floorY=height(p.x+f.x*t,p.z+f.z*t);
        if(floorY+110>p.y+f.y*t) targetAngle=max(.65,targetAngle);
      }
      if(p.y<210)targetAngle=.6;
      if(p.y>775)targetAngle=-.32;
      return controls({roll:turn*1.65+.11*sin(time*1.8),yaw:turn,
        pitch:(targetAngle-p.a)*2.8,power:(.58-p.th)*3,
        fire:dist<1020&&dot(d,f)/dist>.998&&time%3<1.25});
    }
    function damage(p,killer,amount,weapon) {
      if(p.shield>0&&killer) return;
      p.hp-=amount;
      if(p.hp>0) {
        if(killer) events.push({kind:'hit',by:killer.id,id:p.id,x:p.x,y:p.y,z:p.z});
        return;
      }
      if(killer) killer.kills++;
      events.push({kind:'kill',by:killer?.id,id:p.id,name:p.name,killer:killer?.name,weapon,x:p.x,y:p.y,z:p.z});
      p.deaths++;spawn(p);
    }
    function launch(p,missile) {
      const f=forward(p),s=types[p.type],speed=missile?360:s.round;
      const spread=missile?0:(p.bot?.029:.004);
      const jitter=()=>spread*(Math.random()-.5);
      const side=(serial%2?1:-1)*(missile?3:.79);
      rounds.push({n:++serial,owner:p.id,target:missile?p.target:'',
        x:p.x+f.x*9+cos(p.h)*side,y:p.y+f.y*9-.4,z:p.z+f.z*9+sin(p.h)*side,
        vx:(f.x+jitter())*speed,vy:(f.y+jitter())*speed,vz:(f.z+jitter())*speed,
        life:missile?6:1.65,damage:missile?100:s.damage});
      if(missile) events.push({kind:'missile',by:p.id,id:p.target});
    }
    function weapons(p,c) {
      p.shield=max(0,p.shield-dt);p.reload=max(0,p.reload-dt);p.gun=max(0,p.gun-dt);
      p.firing=c.fire;
      if(p.type==='jet') {
        let best=.956,target='';
        const f=forward(p);
        for(const q of pilots.values()) if(q!==p) {
          const d=delta(p,q),dist=length(d),align=dot(f,d)/dist;
          if(align>best&&dist<1650&&dist>30) {best=align;target=q.id}
        }
        p.lock=target&&target===p.target?min(1,p.lock+dt/1.05):0;
        p.target=target;
        if(c.missile&&p.lock===1&&!p.reload){launch(p,true);p.reload=5;p.lock=0}
      }
      if(c.fire&&!p.gun){launch(p,false);p.gun=types[p.type].rate}
    }
    function advance(b) {
      const owner=pilots.get(b.owner);
      if(!owner||(b.life-=dt)<=0)return false;
      const target=pilots.get(b.target);
      if(target) {
        const d=delta(b,target),v=velocity(target),dist=length(d);
        const t=min(.65,dist/490);
        const x=d.x+v.x*t,y=d.y+v.y*t,z=d.z+v.z*t;
        const s=1/(hypot(x,y,z)||1),speed=min(510,hypot(b.vx,b.vy,b.vz)+dt*170);
        const k=clamp(dt*7,0,1);
        b.vx=mix(b.vx,x*s*speed,k);b.vy=mix(b.vy,y*s*speed,k);b.vz=mix(b.vz,z*s*speed,k);
      }
      const move={x:b.vx*dt,y:b.vy*dt,z:b.vz*dt};
      for(const q of pilots.values()) if(q!==owner&&!q.shield) {
        const d=delta(b,q),t=clamp(dot(d,move)/(dot(move,move)||1),0,1);
        if(hypot(d.x-move.x*t,d.y-move.y*t,d.z-move.z*t)<(b.target?21:12)) {
          damage(q,owner,b.damage,b.target?'MISSILE':owner.type==='jet'?'CANNON':'MG');
          return false;
        }
      }
      b.x+=move.x;b.y+=move.y;b.z+=move.z;
      return b.y>0&&(b.y>746||b.y>height(b.x,b.z));
    }
    function tick() {
      time+=dt;
      const human=[...pilots.values()].find(p=>!p.bot);
      for(const p of pilots.values()) {
        const entry=inputs.get(p.id);
        const c=p.bot&&human?botPilot(p,human):entry&&time-entry.at<.55?entry.c:controls();
        fly(p,c,dt);
        if(p.y<=max(0,height(p.x,p.z))+3) damage(p,null,100,'CRASH');
        else weapons(p,c);
      }
      rounds=rounds.filter(advance);
    }
    return {
      pilots,remove,balance,add,
      input(id,c){if(pilots.has(id))inputs.set(id,{c:controls(c),at:time})},
      frame(){
        for(let i=0;i<3;i++) tick();
        const packet={time,planes:[...pilots.values()].map(p=>({...p})),
          shots:rounds.map(b=>({...b})),events};
        events=[];
        return packet;
      }
    };
  }
  return {createArena,height,noise,hash,fly,forward,velocity,lead,length,delta,angle,mix,clamp,types,radius,ceiling};
})();

if(typeof module!=='undefined'&&module.exports) {
  module.exports=Flight;
  if(require.main===module) {
    const http=require('node:http'),fs=require('node:fs'),path=require('node:path');
    const read=file=>fs.readFileSync(path.join(__dirname,file),'utf8');
    const page=read('public/index.html').replace('data-host="static"','data-host="node"');
    const files=new Map([['/',page],['/index.html',page],['/public/',page],['/public/index.html',page],
      ['/server.js',read('server.js')],['/three.min.js',read('node_modules/three/build/three.min.js')]]);
    const app=http.createServer((req,res)=>{
      const url=req.url.split('?')[0];
      if(!files.has(url)){res.writeHead(404);res.end();return}
      res.setHeader('Content-Type',url.endsWith('.js')?'application/javascript; charset=utf-8':'text/html; charset=utf-8');
      res.end(files.get(url));
    });
    const io=new (require('socket.io').Server)(app,{maxHttpBufferSize:4096});
    const arenas=new Map();
    io.on('connection',socket=>{
      let arena,room;
      function leave() {
        if(!arena)return;
        arena.remove(socket.id);arena.balance();
        if(!arena.pilots.size)arenas.delete(room);
        socket.leave(room);arena=null;
      }
      socket.on('spawn',data=>{
        if(arena)return;
        room='game:'+String(data?.room||'OPEN').toUpperCase().replace(/[^A-Z0-9]/g,'').slice(0,8);
        arena=arenas.get(room)||Flight.createArena();
        if(!arena.add(socket.id,data)){arena=null;socket.emit('full');return}
        arenas.set(room,arena);arena.balance();socket.join(room);
        socket.emit('ready',socket.id);
      });
      socket.on('control',c=>arena?.input(socket.id,c));
      socket.on('leave',leave);socket.on('disconnect',leave);
    });
    setInterval(()=>{for(const [room,a] of arenas) io.to(room).emit('frame',a.frame())},50);
    const port=Number(process.env.PORT)||3000;
    app.listen(port,()=>console.log('Vector Burn running at http://localhost:'+port));
  }
}
