import sympy as s
z,w=s.symbols('z w', nonzero=True)
K=s.Matrix([[1,1,0,0,1/w,0],[0,1,1,0,0,1],[1,0,1,1/z,0,0],[0,-w,0,1,1,0],[0,0,-1,0,1,1],[-z,0,0,1,0,1]])
P=11-w-1/w-(1+1/w)*z-(1+w)/z
assert s.simplify(K.det()-P)==0
assert 25**10>11**13
# Check internal connectedness and edge connections in both coordinate axes.
G=[[] for _ in range(12)]
for i in range(6):
 for j in range(6):
  if K[i,j] in [1,-1]:G[i].append(j+6);G[j+6].append(i)
visited={0}; queue=[0]
while queue:
 i=queue.pop()
 for j in G[i]:
  if j not in visited:visited.add(j);queue.append(j)
assert len(visited)==12
assert any(K[i,j] in [z,-z,1/z,-1/z] for i in range(6) for j in range(6))
assert any(K[i,j] in [w,-w,1/w,-1/w] for i in range(6) for j in range(6))
print('Exact signed determinant, primitive-cell connections, and integer inequality pass.')
