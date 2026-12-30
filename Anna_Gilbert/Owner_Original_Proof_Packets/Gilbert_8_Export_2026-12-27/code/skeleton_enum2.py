"""Stronger necessary condition for a single-selection-edge degree-3 gadget.
For every skeleton Q (three b-a paths of length 2..L, see skeleton_enum.py) and every admissible
port triple with the ports on a common face, try every heavy/light labelling of E(Q) with ab and the
ports light, and require:
  (R2 on Q) each C_y = ab + P_y has exactly one heavy edge (then it is broken, |P_y| <= L);
  (R1 on Q) every broken cycle of Q (one heavy edge, <= L light edges) contains ab and a port.
Any gadget contains such a Q as a subgraph and its cycles stay cycles, so this is necessary.
"""
import itertools, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from skeleton_enum import paths, edges

def cycles_of(Q, maxlen):
    out=set()
    for c in nx.simple_cycles(Q.to_directed()):
        if 3 <= len(c) <= maxlen:
            out.add(frozenset(frozenset((c[i], c[(i+1)%len(c)])) for i in range(len(c))))
    return out

def run(L):
    pool = list(range(1, 3*(L-1)+1)); ps = paths(L, pool); ab = frozenset(('a','b'))
    def canonical(P):
        order={}
        for p in P:
            for v in p[1:-1]:
                if v not in order: order[v]=len(order)+1
        return all(order[v]==v for v in order)
    tested=0; hits=[]
    for P in itertools.combinations(ps, 3):
        if not canonical(P): continue
        E=[set(edges(p)) for p in P]
        if len({frozenset(e) for e in E})<3 or any(ab in e for e in E): continue
        choices=[]
        for i in range(3):
            priv=[e for e in E[i] if all(e not in E[j] for j in range(3) if j!=i)]
            choices.append(priv)
        if not all(choices): continue
        Q=nx.Graph(); Q.add_edge('a','b')
        for e in E:
            for f in e: Q.add_edge(*tuple(f))
        QE=[frozenset(e) for e in Q.edges]
        cyc=cycles_of(Q, L+1)
        for ports in itertools.product(*choices):
            R=Q.copy()
            for i,pe in enumerate(ports):
                u,v=tuple(pe); R.remove_edge(u,v); t=('t',i); R.add_edge(u,t); R.add_edge(t,v); R.add_edge(t,'X')
            if not nx.check_planarity(R)[0]: continue
            free=[e for e in QE if e!=ab and e not in ports]
            for k in range(len(free)+1):
                for H in itertools.combinations(free,k):
                    H=set(H); tested+=1
                    if any(len(E[i]&H)!=1 for i in range(3)): continue
                    bad=False
                    for c in cyc:
                        if len(c&H)==1 and len(c)-1<=L:
                            if ab not in c or not any(p in c for p in ports): bad=True; break
                    if not bad: hits.append((P,ports,H))
        if hits: break
    print(f"L={L}: labellings tested={tested}; skeletons passing R1+R2+face: {len(hits)}")
    for P,ports,H in hits[:3]:
        print('  paths',P,'ports',[tuple(sorted(map(str,p))) for p in ports],'heavy',[tuple(sorted(map(str,h))) for h in H])
    sys.stdout.flush()

for L in (2,3,4,5):
    run(L)
