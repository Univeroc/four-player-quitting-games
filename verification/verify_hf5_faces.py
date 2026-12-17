"""Exact checks of graph combinatorics and HF5 #7 obstruction bounds."""
from fractions import Fraction as F
from itertools import combinations
from audit_pureh1_all5_cores import CORES,check_3p_drift_lift
from verify_hf5_returns import load_data,params,require
import numpy as np


def run():
    cores=dict(CORES,Core4_SharedTwo3Cyc=[[1],[2,3],[0],[0]])
    counts=[]
    for name,graph in cores.items():
        faces=[]
        for I in combinations(range(4),3):
            edges=[(i,j) for i in I for j in I if j in graph[i]]
            if all(any(a==i for a,b in edges) for i in I) and all(
                    sum(b==j for a,b in edges)<=1 for j in I):
                require(len(edges)==3 and all(i!=j for i,j in edges),'triangle')
                faces.append(I)
        print(name,faces)
        counts.append(len(faces))
    require(counts==[0,0,1,1,1,2],'face counts')

    for n,row in enumerate(load_data()):
        R,B=params(row['R'])
        ok=check_3p_drift_lift(np.array(R,float),np.array(B,float))[0]
        require(ok==(n in (0,3,5,6)),'floating screen regression')
    R,B=params(load_data()[7]['R'])
    M=[[B[i][j]-R[i][j] for j in range(4)] for i in range(4)]
    require(M[0][2]<F('-5.33') and 0<M[0][3]<F('10.13'),'row 0')
    require(M[3][0]<F('-25.10') and 0<M[3][2]<F('6.61'),'row 3')
    require(M[2][0]<F('5.88') and M[2][3]<F('-10.37'),'row 2')
    require(B[3][0]>F('-21.44') and B[3][2]>F('5.88'),'quit 3')
    require(R[2][0]<F('1.79') and F('-1.07')<R[2][3]<F('-1.06'),'continue 2')
    require(R[0][2]<F('-.6') and R[0][3]<F('-.6'),'continue 0')
    require(F('6.61')/F('25.10')<F('.264') and F('10.13')/F('5.33')<F('1.901'),
            'ratio bounds')
    require(F('.264')*F('1.901')<F('.502'),'x/w')
    require(F('1.07')*F('.502')/(F('10.37')-F('5.88')*F('.502'))<F('.073'),'x')
    for x in (0,F('.073')):
        require((F('5.88')-11*x)*F('25.10')>F('21.44')*(F('6.61')-10*x),'quit sign')
    require(F('1.89')*F('.502')<F('.96'),'negative bound')
    print('PASS HF5 #7 rational bounds and lift regression')


if __name__=='__main__':
    run()
