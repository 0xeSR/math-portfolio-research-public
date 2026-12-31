"""Exact integer finite clearance certificate for branch order ell=521.

Boundary level 6 is generated from the verified S-tetromino side words.
All points are multiplied by 4**6.  No floating-point geometry is used.
The independent analytic tail bound is in the manuscript: <=2**(-n).
"""
n = 6
S = 4**n
subs = {'E':'NWN', 'N':'WW', 'W':'SES', 'S':'EE'}
vec = {'E':(1,0),'N':(0,1),'W':(-1,0),'S':(0,-1)}
word = 'ENWS'
for _ in range(n):
    word = ''.join(subs[c] for c in word)
vertices=[(0,0)]
x=y=0
for c in word:
    dx,dy=vec[c]
    x+=dx; y+=dy
    u,v=x,y
    for _ in range(n):  # adj(A)=[[0,2],[-2,-1]], so A^-n=B^n / 4^n
        u,v=2*v,-2*u-v
    vertices.append((u,v))
assert vertices[0]==vertices[-1]
edges=list(zip(vertices,vertices[1:]))

def sub(a,b): return (a[0]-b[0], a[1]-b[1])
def dot(a,b): return a[0]*b[0]+a[1]*b[1]
def cross(a,b): return a[0]*b[1]-a[1]*b[0]
def orient(a,b,c): return cross(sub(b,a),sub(c,a))
def on(a,b,p):
    return orient(a,b,p)==0 and all(min(x,y)<=z<=max(x,y) for x,y,z in zip(a,b,p))
def intersect(a,b,c,d):
    o1,o2,o3,o4=orient(a,b,c),orient(a,b,d),orient(c,d,a),orient(c,d,b)
    if (o1>0>o2 or o2>0>o1) and (o3>0>o4 or o4>0>o3): return True
    return on(a,b,c) or on(a,b,d) or on(c,d,a) or on(c,d,b)
def point_segment_clear(p,a,b,h):
    """distance(p,[a,b]) >= h in scaled lattice units, exactly."""
    ab,ap=sub(b,a),sub(p,a)
    L,d=dot(ab,ab),dot(ap,ab)
    assert L>0
    if d<=0: return dot(ap,ap)>=h*h
    if d>=L:
        bp=sub(p,b); return dot(bp,bp)>=h*h
    return cross(ab,ap)**2>=h*h*L

def segment_clear(a,b,c,d,h):
    # for disjoint planar segments a closest pair includes an endpoint
    return (not intersect(a,b,c,d) and
            point_segment_clear(a,c,d,h) and point_segment_clear(b,c,d,h) and
            point_segment_clear(c,a,b,h) and point_segment_clear(d,a,b,h))

def inside(p):
    x,y=p
    parity=0
    for a,b in edges:
        assert not on(a,b,p)
        ax,ay=a; bx,by=b
        if (ay>y)==(by>y): continue
        # x_intersect = ax+(bx-ax)*(y-ay)/(by-ay)
        den=by-ay
        num=(ax-x)*den+(bx-ax)*(y-ay)
        if (num>0 if den>0 else num<0): parity^=1
    return bool(parity)

center=(S//2,S//2)
children=[(3*S//4,7*S//8),(S//4,5*S//8),(3*S//4,3*S//8),(S//4,S//8)]
assert inside(center)
assert all(point_segment_clear(center,a,b,3*S//16) for a,b in edges)
# All straight paths have polygon-boundary distance at least 3/32.
for child in children:
    assert inside(child)
    assert dot(sub(child,center),sub(child,center)) <= (S//2)**2
    assert all(segment_clear(center,child,a,b,3*S//32) for a,b in edges)
# n=6 tail <=1/64; center clearance >=3/16-1/64>1/8;
# path clearance >=3/32-1/64>1/16.
N=16*8+2  # ceil(16*(1/2)/(1/16))+2
ell=4*N+1
assert N==130 and ell==521
print('PASS',len(edges),'level-six edges; center interior and clearance >=3/16')
print('PASS all four straight segments length <=1/2 and clearance >=3/32')
print('Certified analytic transfer: rho=1/8, eta=1/16, M=1/2; N=',N,'ell=',ell)
