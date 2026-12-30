"""Q5. Check the private-vertex rank weights in DemandGraph.lean, including unreachable pairs."""
from itertools import combinations
from deficit_dag import check


def main():
    possible = list(combinations(range(4), 2))
    cases = cycles = 0
    for size in range(7):
        for arcs in combinations(possible, size):
            for count in (1, 2):
                for pairs in combinations(possible, count):
                    cycles += check(arcs, pairs, ranked=True)
                    cases += 1
    assert cases == 64 * (6 + 15)
    print(f"PASS {cases} topologically labelled DAG and demand cases on four vertices")
    print(f"{cycles} broken cycles, all with deficit 1, exact MR and IOMR support costs matched multicut")


if __name__ == "__main__":
    main()
