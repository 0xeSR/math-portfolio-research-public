# Exchange control and thermal memory

Three research drafts for Sai Suhas Rangineeni, dated 15 December 2026. AI-assisted theory and simulation. No fabrication, device measurements, external peer review or priority determination.

## Which result to test first

Start with Exchange_Gradient_Control.pdf, especially pages 3, 7 and 8. All five links are on a six-spin line. The general schedule cancels the leading response to arbitrary static site fields. With exact control the perturbative scaling of the error probability changes from a possible quadratic term to at most fourth order when the entire drift is weak and static. The new pulse design adds substantial control time. Test gain stability and field stationarity before considering the long sequence.

| Question | Artifact |
|---|---|
| Do the exported schedules implement the intended gate? | verify_exports.py and export_test.txt |
| How much calibration error can erase the improvement? | stress.csv, stress.txt and the paired scatter plot on page 8 |
| What if each triple couples to its own interface spin throughout? | Exchange_Hardware.pdf and links.csv |
| How can singlet measurements test the gate? | Section 4 of Exchange_Hardware.pdf and local_controls.csv |
| Can an arbitrary shared bath create simultaneous faults? | Theorems 2 and 4 of Exchange_Hardware.pdf, subject to location support and key assumptions |
| Can the passive memory avoid thermal syndrome initialization? | Thermal_Spin_Memory.pdf, Theorem 4, conditional on its Hamiltonian and code hypotheses |
| Which arguments were checked in Lean? | MemoryBounds.lean and lean_check.txt |
| Which earlier claims were checked? | audit/REVIEW.md |

The published [Fong–Wandzura circuit](https://arxiv.org/abs/1102.2909) is the baseline. [Prior corrected exchange gates](https://arxiv.org/abs/1303.6950) and [full-permutation decoupling](https://arxiv.org/abs/2208.11784) motivate scrutiny of novelty. The hardware proposals and the passive storage theorem are separate. There is no demonstrated end-to-end implementation of the passive memory with these gates.

## File conventions

- The chain runs A3 A2 A1 B1 B2 B3. See the exact logical phases on page 3 of Exchange_Hardware.pdf. The codewords listed there use local order 1,2,3. The simulator reverses the A bits to represent chain order.
- chain_controls.csv has two designs. Use the rows for just one design in order. gradient_controls.csv contains the general site-gradient sequence. The column after the window or matching is duration in units of a full SWAP at maximum rate. The five edge columns are exchange fractions in [0,1]. If the physical exchange Hamiltonian is J S_i dot S_j, one time unit is pi hbar / J_max. Row angle equals pi times duration times fraction. Preserve all pauses. No mapping to a device voltage, rise time or time grid is assumed.
- schedule.csv is the abstract baseline in 13 slots, with entries in units of pi. Its p and q are defined on page 2 of Exchange_Hardware.pdf. In simulate.py each slot lasts one unit with rates set by areas. The chain and gradient comparisons use the different peak-rate normalization above. Cross-comparing the two time conventions as the same noise exposure is invalid.
- In local_controls.csv the operation name gives the triple and setting. Labels 12 and 23 refer to local spin indices. For preparation start with logical zero on both sides. For readout perform the listed rotations, then measure the 12 singlet on each side. Outcome +1 is singlet. Every other outcome is -1. The setting indices in measure_A0 and measure_B0 do not refer to interface spins.
- In bch_checks.txt the leftmost bit is position j=0. These are independent rows for both CSS check types. This is a code and bound, with ideal outer operations assumed. The archive contains no physical syndrome extraction circuit.
- The files ending in sweep.csv and stress.csv are modeled expectations, with no shot noise. Tiny negative infidelity or leakage at zero drift reflects floating-point error. The plotted ratios use the original error divided by the compiled error for each seed. The field distribution is hypothetical and the pairing is deliberate.

## Reproduction

Use Python 3.12 with assertions enabled. The numerical environment used NumPy 2.3.5 and SciPy 1.18.1. From a copy of this directory run the following. Generators rewrite their CSV outputs, so check the delivered files first.

    python3 -m pip install -r requirements.txt
    python3 verify_exports.py
    python3 hardware.py --export
    python3 readout.py
    python3 chain.py
    python3 gradients.py
    python3 verify_exports.py
    python3 simulate.py --sweep
    python3 chain_simulation.py
    python3 gradient_simulation.py
    python3 stress.py

The exact CNOT and BCH checks in hardware.py require only the standard library. The gradient compiler also checks 20 extra layer examples via quadrature. The separate CSV reader uses full-space analytic interval integrals evaluated in floating point. It uses the baseline in schedule.csv and imports no generator code. The uncorrected schedule is a negative control for the moment test. Numerical last digits can differ across libraries. For the longer runs, a single BLAS thread can be faster.

The papers build with Tectonic or XeLaTeX. Run Tectonic on each .tex file or run XeLaTeX twice. The plotted marks are fixed to the delivered run.

## Lean

Lean 4.24.0 with Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7 checked 15 declarations. We ran the compiler directly against a prebuilt Mathlib installation. In a fresh Lean setup the supplied project metadata identifies these versions.

    lake update
    lake exe cache get
    lake env lean MemoryBounds.lean

The theorem six_site_cycle uses kernel evaluation with no axioms. Other declarations use only the foundations printed in lean_check.txt. There are no admitted proofs. The file verifies selected algebraic, analytic and finite combinatorial implications. It assumes the inputs indicated in each declaration. It does not check the full physical interpretation, spectral calculus, code compiler, activation theorem, independent numerical scripts, or end-to-end capacity proofs.

## Audit priorities

1. Try faster or calibrated controls on the same five links, holding maximum exchange fixed and including extra idle time. Report the negative controls and crossover in gain scatter.
2. In the sharp joint bound, check the commutators with every other location projector. A shared bath is permitted. An unmodeled direct two-location term is excluded.
3. For the transmission theorem, verify key independence, the sampling-without-replacement step and the limit in which block length grows after fixing each inner code.
4. For the thermal results, check the v15 compiler and code assumptions separately. The no-go uses exact individual energy-gap resolution and a rate lower bound. The working theorem uses controlled filter moments.

