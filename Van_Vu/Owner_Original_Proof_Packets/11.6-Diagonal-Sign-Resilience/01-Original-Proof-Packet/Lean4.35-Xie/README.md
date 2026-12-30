# BooleanThreshold

This project uses Lean to verify Theorem 1 (Counting Boolean threshold functions) and Theorem 7 (Linear dependence) from the following paper.

> Xinyuan Xie, *Boolean threshold functions, neuron capacity, and memory retrieval*, [arXiv:2609.29756v1](https://arxiv.org/abs/2609.29756v1).

## Mathematical statements

A Boolean threshold function is a map $`f:\{-1,1\}^{n}\to\{-1,1\}`$ of the form

```math
f(x)=\mathrm{sgn}(a_0+a_1x_1+\cdots+a_nx_n)
```

for real coefficients $a_0,\ldots,a_n$.

<a name="theorem-1"></a>

**Theorem 1 (Counting Boolean threshold functions).** Write $T_n$ for the number of Boolean threshold functions on $`\{-1,1\}^{n}`$. For every integer $n\ge 1$,

```math
T_n=2\binom{2^n-1}{n}\bigl(1+O(n^{-99})\bigr)
```

with an absolute implicit constant.

<a name="theorem-7"></a>

**Theorem 7 (Linear dependence).** For $1\le r\le n-1$, draw $v_1,\ldots,v_r$ independently and uniformly from $`\{-1,1\}^n`$. Then

```math
\mathbb P\{v_1,\ldots,v_r\text{ are linearly dependent}\}
=2\binom{r}{2}\,2^{-n}+O(2^{-n}e^{-cn})
```

for an absolute $c>0$ and an absolute implicit constant.

## Verification

To verify the correctness of the theorems in Lean, one only needs to check that the statements and definitions in [Challenge.lean](Challenge.lean) match [Theorem 1](#theorem-1) and [Theorem 7](#theorem-7) stated above, and confirm that `lake comparator` succeeds.

The results of `lake comparator` can be checked through the GitHub workflow provided by this project as follows:

1. Sign in to GitHub, open the “Actions” tab, then open the first workflow run listed there.
2. Click “Verify the Challenge against Solution”, then expand “Run Comparator with Lean, NanoDa, and con-ron”.
3. Check that the log (lines 198–203) reports acceptance by con-ron, NanoDa, and Lean, followed by `Your solution is okay!`.


Note: Here, we use the [“gold standard”](https://lean-lang.org/doc/reference/latest/ValidatingProofs/#validating-comparator) for validating proofs in Lean, and we refer readers to [“Challenges and External Checkers”](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#lake-comparator) for details on how it works.
