#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p Replay_Receipts
pids=()
for i in $(seq 0 7); do
  a=$((i*3184)); b=$(((i+1)*3184)); [ "$b" -le 25465 ] || b=25465
  python3 verify_exact.py certificate.json "$a" "$b" > "Replay_Receipts/shard_$i.log" 2>&1 &
  pids+=("$!")
done
for p in "${pids[@]}"; do wait "$p"; done
python3 - <<'PY'
import glob,re
rows=[]
for path in glob.glob('Replay_Receipts/shard_*.log'):
 s=open(path).read();m=re.search(r'^PASS (\d+) (\d+) leaves (\d+) maxdepth (\d+) max upper numerator (-\d+) scale (\d+)$',s,re.M)
 assert m,path
 rows.append(tuple(map(int,m.groups())))
rows.sort();assert len(rows)==8 and rows[0][0]==0 and rows[-1][1]==25465
assert all(a[1]==b[0] for a,b in zip(rows,rows[1:]))
assert sum(x[2] for x in rows)==448655
print('PASS exact full-circle subdivision cover:',sum(x[2] for x in rows),'leaves; maximum depth',max(x[3] for x in rows))
PY
# Optional independent check (requires NumPy):
# python3 verify_independent_binary64.py certificate.json
