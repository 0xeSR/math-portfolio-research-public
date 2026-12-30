#!/bin/zsh
# Repeats every computer check used in best_reply_penney.pdf, at most 3 programs at a time.
# usage: zsh check_all.sh python3 fast     (about a minute)
#        zsh check_all.sh python3 five     (all pairs of patterns of length 5)
#        zsh check_all.sh python3 seven    (the close case 1526374)
cd "${0:a:h}"; PY=${1:-python3}; export PYTHONPATH=.; mkdir -p out
CXX=(clang++ -std=c++17 -O3); [[ $(uname) == Darwin ]] && CXX=(/Library/Developer/CommandLineTools/usr/bin/clang++ -std=c++17 -O3 -isysroot /Library/Developer/CommandLineTools/SDKs/MacOSX.sdk)
for f in ver cl rig pair sim; do [[ -x $f && $f -nt $f.cpp ]] || $CXX $f.cpp -o $f || exit 1; done
case $2 in
five) for p in 0 1 2; do ./rig 5 19 $p 3 1 > out/k5_$p.txt & done; wait; echo "length 5: proved $(cat out/k5_?.txt | grep -c PROVED) of 60; undecided at this precision:"; grep -h UNDEC out/k5_?.txt; ./pair 5 22 23451 21345 51234 | tee out/k5_close.txt; B=($($PY -c "from itertools import permutations as P; print(*[q for q in map(''.join,P('12345')) if q not in('23451','21345','51234')])")); ./pair 5 20 23451 $B > out/k5_23451_all.txt; echo 'largest upper bound among all other replies to 23451:'; sed 's/.*, //; s/]//' out/k5_23451_all.txt | sort -n | tail -1;;
seven) (./pair 7 19 1526374 5142637 7142536 > out/k7_dp_1.txt) & (./pair 7 19 1526374 6142537 1253647 > out/k7_dp_2.txt) & (./pair 7 19 1526374 2153647 3152647 4152637 > out/k7_dp_3.txt) & wait; cat out/k7_dp_*.txt;;
*) (./rig 3 60 0 1 1 > out/k3.txt; ./rig 4 28 0 1 1 > out/k4.txt; for k in 6 7 8; do ./ver 1 $k; done > out/k678.txt; ./ver 2 9 25 > out/special_cpp.txt; $PY exc.py > out/exceptional.txt; $PY all7.py > out/k7_every_reply.txt) &
   (./pair 6 17 234561 612345 213456 312456 412356 512346 123456 > out/k6_dp.txt; $PY small.py 6 0 1 > out/k6_py.txt; $PY small.py 7 0 1 > out/k7_py.txt) &
   ($PY spec.py 9 25 > out/special_py.txt) & wait
   grep -c PROVED out/k3.txt out/k4.txt; grep 'classes' out/k678.txt; cat out/k6_py.txt out/k7_py.txt out/k6_dp.txt; head -9 out/k7_every_reply.txt; paste -d'\n' out/special_cpp.txt out/special_py.txt; cat out/exceptional.txt;;
esac
