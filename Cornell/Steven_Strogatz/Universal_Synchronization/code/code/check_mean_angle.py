"""Mean angle identity: for every invertible T and vectors x,y, the average over random rotations k of angle(T k x, T k y) equals angle(x,y).
Monte Carlo with 4 million random orientations per line; the last column is the difference in standard errors."""
import numpy as np
rng=np.random.default_rng(5)
def ang(a,b): return np.arccos(np.clip((a*b).sum(1)/np.linalg.norm(a,axis=1)/np.linalg.norm(b,axis=1),-1,1))
for m in (2,3,4,6):
    for alpha in (.4,1.3,np.pi/2,2.6):
        T=rng.normal(size=(m,m)); n=4_000_000//(2 if m==6 else 1)
        a=rng.normal(size=(n,m)); a/=np.linalg.norm(a,axis=1)[:,None]; b=rng.normal(size=(n,m)); b-=(a*b).sum(1)[:,None]*a; b/=np.linalg.norm(b,axis=1)[:,None]
        y=np.cos(alpha)*a+np.sin(alpha)*b; v=ang(a@T.T,y@T.T)
        print('dim',m,'angle %.4f  average after stretching %.4f   (spread %.2f, difference %.1f standard errors)'%(alpha,v.mean(),v.std(),(v.mean()-alpha)/(v.std()/n**.5)))
print('dimension 2 without randomness (average over 200000 equally spaced directions):')
for t in range(5):
    T=rng.normal(size=(2,2)); al=rng.uniform(.1,3.1); s=2*np.pi*np.arange(200000)/200000; e=lambda s:np.stack([np.cos(s),np.sin(s)],1)@T.T
    print('  angle %.10f  average %.10f'%(al,ang(e(s),e(s+al)).mean()))
