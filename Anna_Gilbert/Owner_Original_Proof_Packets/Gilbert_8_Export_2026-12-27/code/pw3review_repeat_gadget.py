import json, sys, time
from pw3review_stress_pw3_table import build
from path_three import solve_graph
init_raw,steps_raw=json.load(open(sys.argv[1]))
init={tuple(map(int,k.split(','))):w for k,w in init_raw.items()}
steps=[(o,{int(k):w for k,w in l.items()}) for o,l in steps_raw]
for k in range(1,int(sys.argv[2])+1):
    t0=time.time(); G,bags=build((init,steps*k)); st=[]
    solve_graph(G,bags,sys.argv[3]=='IOMR',st)
    print(f"{k} copies: m={G.number_of_edges()}, bags={len(bags)}, largest table at one cost={max(st)}, time={time.time()-t0:.1f}s"); sys.stdout.flush()
