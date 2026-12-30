"""Local exchange rotations for a logical Bell-pair test, in chain order."""
import numpy as np
from pathlib import Path
import csv
I=np.eye(2)
Z=np.diag([1.,-1.])
X=I[::-1]
N=Z/2-np.sqrt(3)*X/2

def pulse(axis,angle):
    return np.cos(angle/2)*I-1j*np.sin(angle/2)*axis

def rotation(theta):
    # Return gamma on 23 then eta on 12 (in radians), mapping Z to the desired axis.
    if not theta:return 0.,0.
    gamma=np.arccos((4*np.cos(theta)-1)/3)
    R=pulse(N,gamma)
    w=R@Z@R.conj().T
    eta=(np.angle(w[1,0])-(np.pi if theta<0 else 0.))%(2*np.pi)
    U=pulse(-Z,eta)@R
    assert np.allclose(U@Z@U.conj().T,np.cos(theta)*Z+np.sin(theta)*X,atol=1e-14,rtol=0.)
    return gamma,eta

def exp_swap(i,j):
    # 3-spin swap. Bit positions 2,1,0 in local order.
    s=np.arange(8)
    return np.eye(8)[s^np.where(((s>>i)^(s>>j))&1,(1<<i)+(1<<j),0)]
s12=exp_swap(2,1)
s23=exp_swap(1,0)
def obs(theta,rev):
    a,b=rotation(theta)
    def R(s,t):return np.cos(t/2)*np.eye(8)-1j*np.sin(t/2)*s
    U=R(s12,b)@R(s23,a)
    M=U@(-s12)@U.conj().T
    idx=[int(f'{x:03b}'[::-1],2) for x in range(8)]
    return M[np.ix_(idx,idx)] if rev else M

def witness():
    A=obs(0,True); X1=obs(np.pi/2,True)
    U=obs(np.pi/4,False); V=obs(-np.pi/4,False)
    return np.kron(A,U+V)+np.kron(X1,U-V)

def chsh(M,state):
    # CNOT on |+,0>, discard both interface spins and the bath. All outcomes count.
    v=((state[:,0]+state[:,2])/np.sqrt(2)).reshape(64,8)
    return float(np.vdot(v,M@v).real)
if __name__=='__main__':
    with Path(__file__).with_name('local_controls.csv').open('w',newline='') as f:
        writer=csv.writer(f)
        writer.writerow(['operation','first_link','first_area_over_pi','second_link','second_area_over_pi'])
        for lab,theta in [('prepare_A_plus',np.pi/2),('measure_A0',0.),('measure_A1',np.pi/2),
                          ('measure_B0',np.pi/4),('measure_B1',-np.pi/4)]:
            a,b=rotation(theta)
            if lab.startswith('prepare'):row=[lab,'23',a/np.pi,'12',b/np.pi]
            else:row=[lab,'12',(-b/np.pi)%2,'23',(-a/np.pi)%2]
            writer.writerow(row)
            print(*row)
    print('CHSH norm',max(abs(np.linalg.eigvalsh(witness()))))

