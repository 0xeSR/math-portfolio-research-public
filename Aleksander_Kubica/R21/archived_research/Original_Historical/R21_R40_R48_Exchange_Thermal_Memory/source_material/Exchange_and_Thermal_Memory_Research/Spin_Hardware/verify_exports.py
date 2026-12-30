"""Read only the CSV control files. Integrate in the full 64-dimensional spin space.
All steps preserve total SU(2), so testing z also tests rotations x and y.
This verifier imports no schedule generator.
"""
import csv
from pathlib import Path
from math import pi, acos, asin, sqrt
from itertools import groupby
import numpy as np

def read(name):
    with Path(__file__).with_name(name).open(newline='') as f:
        return list(csv.DictReader(f))

labels=['A3','A2','A1','B1','B2','B3']
edges=[a+b for a,b in zip(labels,labels[1:])]
I=np.eye(64,dtype=complex)
Z=np.array([np.diag(.5-((np.arange(64)>>(5-j))&1)) for j in range(6)])
F=[]
for j in range(5):
    p=list(range(6))
    p[j],p[j+1]=p[j+1],p[j]
    F.append(I.reshape([64]+[2]*6).transpose([0]+[i+1 for i in p]).reshape(64,64))

def control(angles):
    U=I
    for j,x in enumerate(angles):
        if x:U=U+np.expm1(1j*pi*x)/2*(U-F[j]@U)
    return U
def demand(test,msg):
    if not test:raise ArithmeticError(msg)

def target():
    p=acos(-1/sqrt(3))/pi; q=asin(1/3)/pi
    values={'1':1,'1/2':.5,'3/2':1.5,'p':p,'q':q,'2-p':2-p,'1-q':1-q}
    U=I
    for row in read('schedule.csv'):
        j=edges.index(row['wire_1']+row['wire_2'])
        U=control([values[row['exchange_area_over_pi']] if i==j else 0 for i in range(5)])@U
    return U

def audit(name,rows,group):
    U=I; peak=0.; duration=0.
    for k,chunk in groupby(rows,key=lambda row:row[group]):
        total=0.
        integrated=np.zeros((6,64,64),complex)
        for row in chunk:
            dt=float(row['duration'])
            rates=[float(row[edge]) for edge in edges]
            demand(0<dt and all(0<=v<=1 for v in rates),'unphysical interval')
            demand(all(a*b==0 for a,b in zip(rates,rates[1:])),'overlap')
            avg=Z.astype(complex)
            for j,v in enumerate(rates):
                if not v:continue
                x=pi*dt*v
                A=(Z[j]+Z[j+1])/2
                B=(Z[j]-Z[j+1])/2
                rot=B*np.sinc(x/pi)+1j*(F[j]@B)*(2*np.sin(x/2)**2/x)
                avg[j],avg[j+1]=A+rot,A-rot
            integrated+=dt*((U.conj().T@avg)@U)
            U=control([dt*v for v in rates])@U
            total+=dt
        if name=='gradient':residue=integrated-total*sum(Z)/6
        else:residue=sum(integrated[:3])-sum(integrated[3:])
        peak=max(peak,np.max(abs(residue)))
        duration+=total
    diff=np.max(abs(U-target()))
    print('%s duration %.10g endpoint %.4g moment %.4g'%(name,duration,diff,peak))
    demand(diff<1e-10,'wrong control unitary')
    if name!='original':demand(peak<1e-10,'moment did not cancel')
    else:demand(peak>1.,'baseline failed as a negative control')

if __name__=='__main__':
    rows=read('chain_controls.csv')
    for tag in ('original','echo'):
        audit(tag,[r for r in rows if r['design']==tag],'window')
    audit('gradient',read('gradient_controls.csv'),'FW_slot')

