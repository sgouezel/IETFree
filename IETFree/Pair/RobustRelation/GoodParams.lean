/-
Copyright (c) 2026 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
module

public import IETFree.Pair.ReductionData

/-!
# The parametrised bad set

`Pair/ReductionData.lean` fixes the paper's constant `4` in the enumeration `smallCoeffsAt` of the
coefficient vectors and in the bad set `IsBadParam`: a parameter pair is bad when a *nontrivial*
integer relation `k + ∑ aᵢλᵢ + ∑ bⱼμⱼ = 0` between the free coordinates vanishes there with all the
coefficients — the constant term included — bounded by `4`.

The robustness of a word of length `n` needs the same construction at a threshold growing with `n`:
a displacement of `w(f, g)` is a relation whose free-coordinate coefficients are bounded by `2n`
(`WordData.lean`, the `hD` field of `WordData`), while the candidate cuts of `w` are bounded by
`2n + 2` (`hsLat`), so a whole word is handled at `4 * |w| + 4`, the bound on the *difference* of
two candidates (`Robustness.lean`).  This file provides the parametrised versions and the measure
theory that goes with them.

## Contents

The definitions and the structural lemmas at an arbitrary threshold — `smallCoeffsAt`,
`mem_smallCoeffsAt`, `IsBadParamAt`, `goodParamsAt`, `isBadParamAt_iff_coeffs`,
`IsBadParamAt.mono`, `isClosed_badParamAt`, `isOpen_goodParamsAt`, `goodParamsAt_antitone`,
`coeffs_zero_of_good_with_const_at`, `isBadParamAt_mem_badSet` — are in
`Pair/ReductionData.lean`, beside the paper's `N = 4` case they generalise, which is stated
*through* them: `IsBadParam := IsBadParamAt 4`, `goodParams := goodParamsAt 4`, and
`isBadParam_iff_coeffs`, `isOpen_goodParams`, `isBadParam_mem_badSet` are the `N = 4` instances.

What is left here is what needs the threshold to vary: `ae_goodParamsAt_all_large`, the "countably
many affine hyperplanes" of Remark 1.2 — almost every point is good at *some*, indeed at every
*large*, threshold.  The proof goes through the Diophantine tube estimates of
`Pair/Diophantine.lean` (`badSet`, `ae_eventually_notMem_badSet`), not through a separate
hyperplane computation.

The parameter space is `PReal d e`, the **free** lengths of the two exchanges, and the threshold is
a natural number `N` against which the coefficients of the relations — the constant term included —
are compared.
-/

public section

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal NNReal

namespace IntervalExchange.Pair

/-! ## Almost every point is good at some threshold

The "countably many affine hyperplanes" of the source.  The argument is the one of
`ae_goodParams_real`, with the scale `4` replaced by the scale `N` at which the point is measured:
at a point of the two free regions, being inside the tube `badSet N` is incompatible with the
Diophantine-tube estimate applied to the relation itself, and almost every point is outside
`badSet N` for all large `N`. -/

/-- **Almost every point is good at every large threshold**: a word of length `n` imposes its own
threshold `4 * n + 4`, so what the robustness argument needs is goodness at every large `N`. -/
theorem ae_goodParamsAt_all_large {d e : ℕ} [NeZero d] [NeZero e] :
    ∀ᵐ z ∂((volume.restrict (simplexRegion d)).prod (volume.restrict (simplexRegion e))),
      ∀ᶠ N in atTop, z ∈ goodParamsAt N d e := by
  filter_upwards [ae_eventually_notMem_badSet (simplexRegion d) (simplexRegion e),
    ae_mem_simplexRegion_prod (d := d) (e := e)] with z hz hmemz
  refine hz.mono ?_
  intro N hN hbad
  exact hN (isBadParamAt_mem_badSet ⟨simplexRegion_subset_ubox d hmemz.1,
    simplexRegion_subset_ubox e hmemz.2⟩ le_rfl (by rwa [toReal_simplexMap hmemz.1.1 hmemz.2.1]))

end IntervalExchange.Pair
