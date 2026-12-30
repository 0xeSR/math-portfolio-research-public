# Vu 11.6: diagonal sign resilience — verified resolution

**25 December 2026.** This submission concerns exactly Van Vu's Conjecture 11.6 (the stubborn-matrix problem), not arbitrary-site rank resilience (11.5).

## What is proved

If a square matrix has independent fair ±1 entries, with probability tending to one every choice of its diagonal signs yields a nonsingular matrix.

- Begin with proof/Proof.pdf (or its editable LaTeX source proof/Proof.tex).
- The analytic proof guide and supplemental derivations explain the independent sign-specific conditional atom argument at exponent 90. The full Lean code is included.
- The exact formal proof is a **two-toolchain certificate**. The final deduction and all new mathematical estimates are checked in Lean 4.19.0. The three premises, which are results of Xie's 2026 work, are independently checked from source in Lean 4.35.0 and exported in precisely matched definitions. There are no unproved mathematical estimates in the combined certificate. This is not yet a single-version unconditional Lean declaration; a separate version migration is not part of this verified bundle.

## Verify the certificate

### 1. New argument and conclusion (Lean 4.19.0)

From the Lean4.19 directory, with elan and a working Mathlib cache or internet access:

    lake exe cache get
    lake build Vu.StubbornVu116Assembly

The final theorem is Vu.StubbornVu116Assembly.stubborn_whp_of_xie_interfaces. The complete 77-module local dependency closure is included. The inputs are the three precisely stated theorems proved in the next suite. The conclusion is Tendsto Vu.Stubborn.failureProbability atTop (𝓝 0).

### 2. Prior theorem inputs and exact mirror (Lean 4.35.0)

From the Lean4.35-Xie directory:

    lake exe cache get
    lake build Solution
    lake env lean XieInputs435.lean

The bundled upstream proof source is from Xinyuan Xie's
[BooleanThreshold](https://github.com/XinyuanXie-hub/BooleanThreshold),
commit **c9a7b6da42ab9ed711530831add1cac2e5467627**, Apache-2.0.
The original challenge file is deliberately omitted because it consists of
unfilled statements; it is never imported by the solution. The verification
build target is Solution, not the default challenge target.
The new XieInputs435.lean exports:

- Vu435Mirror.mirrored_clean_span_input
- Vu435Mirror.mirrored_rect_card_input
- Vu435Mirror.mirrored_structured_residual_card_input

They have exactly the three mathematical proposition types consumed above.
The additional mirror_* theorems prove definitional equality to the original
source definitions; the independent text comparison confirms the seven
mirrored definitions match their 4.19 counterparts. All printed axioms are
the regular Lean foundations only (propositional extensionality, choice and
quotient soundness). There is no custom axiom, admitted proof, or native-decide
shortcut in either active source suite. See the build/axiom reports in
audits/, including the 173/173 independent Xie source replay and final exact
export check.

## Novelty and attribution

The result is a deduction from recent powerful results of Xie and Hu–Song–Wu,
using a pointwise conditional bound and the clean-span failure rate. The new
formalized sign-specific estimate and the diagonal-mask deduction do not claim
the general-support HSW theorem. Two independent searches through 25 December
2026 found no previous explicit proof of Vu's exact stubbornness conjecture,
including its older good-matrix terminology. An exhaustive historical
priority claim is not made. The relevant primary sources and exact checks are
in the proof and the priority audit.

This ZIP is isolated from the other portfolio problems. It contains only
relevant proof sources, exact upstream dependency proof sources, verification
logs, and reproduction instructions; compiled caches and incomplete
single-version migration files are deliberately excluded.
