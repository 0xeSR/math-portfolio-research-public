import itertools
N={0:{1,2,3},1:{2,5,7},2:{5,6},3:{1,2,4},4:{0,1,2},5:{0,3,4,6},6:{0,1,3,4,7},7:{0,2,3,4,5}}
assert all((y in N[x])!=(x in N[y]) for x in N for y in N if x!=y)
cyc=lambda S:any((b in N[a] and c in N[b] and a in N[c]) or (a in N[b] and b in N[c] and c in N[a]) for a,b,c in itertools.combinations(sorted(S),3))
print([not cyc(N[v]) for v in N],[not cyc(set(N)-N[v]-{v}) for v in N])
two=[S for r in range(9) for S in itertools.combinations(N,r) if not cyc(S) and not cyc(set(N)-set(S))]
print("2-colourings",len(two)," 3-colourable",any(not cyc([v for v in N if f[v]==i]) and all(not cyc([v for v in N if f[v]==j]) for j in range(3)) for f in itertools.product(range(3),repeat=8) for i in [0]))
