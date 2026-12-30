# degree of M_w for w=1432 (n=4) by intersecting with random affine-linear spaces, over GF(p); expected F_w at x_p+u_k=1, i.e. 9
import sympy as sy, random, sys, time
p=32003
def quotient_dim(eqs,gens):
    G=sy.groebner(eqs,*gens,order='grevlex',modulus=p); lead=[sy.Poly(g,*gens,modulus=p).monoms(order='grevlex')[0] for g in G.exprs]
    if lead==[tuple([0]*len(gens))]: return 0
    # count standard monomials
    from itertools import product
    cnt=0; todo=[tuple([0]*len(gens))]; seen=set(todo)
    div=lambda m:any(all(a<=b for a,b in zip(l,m)) for l in lead)
    if div(todo[0]): return 0
    while todo:
        m=todo.pop(); cnt+=1
        if cnt>400: return 'infinite?'
        for i in range(len(gens)):
            q=list(m); q[i]+=1; q=tuple(q)
            if q not in seen and not div(q): seen.add(q); todo.append(q)
    return cnt
random.seed(int(sys.argv[1])); R=lambda:random.randrange(1,p)
a,b,c=sy.symbols('a b c'); T=sy.symbols('t1:5')
lin=lambda:R()+sum(R()*t for t in T)
f1=[lin() for _ in range(5)]; f2=[lin() for _ in range(5)]; f3=[lin() for _ in range(2)]   # coordinates e1,e2,e3,ze1,ze2 ; e1,e2
v1=[1,a,0,0,0]; v2=[0,1,b,0,0]; v3=[0,0,1,c,c*a]
dot=lambda f,v:sy.expand(sum(x*y for x,y in zip(f,v)))
eqs=[dot(f,v) for f in (f1,f2) for v in (v1,v2,v3)]+[dot(f3,v1[:2])]
t=time.time(); print('seed',sys.argv[1],'number of intersection points:',quotient_dim(eqs,(*T,c,b,a)),'time',round(time.time()-t,1))
