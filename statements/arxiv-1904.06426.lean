import Mathlib

/-!
# Malkoun's rank conjecture for Weyl-equivariant maps

Source: https://arxiv.org/html/1904.06426
Credit: @romechenko

Generalized Conjecture 1 in §2. We use the finite reduced crystallographic
root system of the semisimple Lie algebra. A regular coweight-space vector
`z` determines the positive roots. The collinear reference is the regular
triple whose first two coordinates are zero and whose third coordinate is
`z`, for which the positive and negative roots lift to the two poles.

We span the polynomial columns indexed by the whole Weyl group. Repeated
columns from the stabilizer cosets have no effect on this rank.
-/

namespace OMA.S_arxiv_1904_06426

open scoped BigOperators
open Polynomial

variable {ι M N : Type} [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N]

/-- The evaluation of a root on a triple of coweight-space vectors. -/
def rootCoordinates (P : RootPairing ι ℝ M N) (x : Fin 3 → N) (i : ι) : Fin 3 → ℝ :=
  fun k => P.toLinearMap (P.root i) (x k)

def IsHopfLift (a : Fin 3 → ℝ) (q : ℂ × ℂ) : Prop :=
  let length := Real.sqrt (∑ k : Fin 3, (a k) ^ 2)
  let complexCoord : ℂ := ⟨a 0 / length, a 1 / length⟩
  Complex.normSq q.1 + Complex.normSq q.2 = 1 ∧
    2 * q.1 * star q.2 = complexCoord ∧
    Complex.normSq q.1 - Complex.normSq q.2 = a 2 / length

noncomputable def collinearLift (P : RootPairing ι ℝ M N) (z : N) (i : ι) : ℂ × ℂ :=
  if 0 < P.toLinearMap (P.root i) z then (1, 0) else (0, 1)

noncomputable def column [Fintype ι] (P : RootPairing ι ℝ M N) (z : N)
    (multiplicity : ι → ℕ) (lift : ι → ℂ × ℂ) (g : P.weylGroup) : Polynomial ℂ := by
  classical
  exact ∏ i ∈ Finset.univ.filter (fun i => 0 < P.toLinearMap (P.root i) z),
    let q := lift (g.val.indexEquiv i)
    (C q.1 * X - C q.2) ^ multiplicity i

noncomputable def columnRank [Fintype ι] (P : RootPairing ι ℝ M N) (z : N)
    (multiplicity : ι → ℕ) (lift : ι → ℂ × ℂ) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ (Set.range (column P z multiplicity lift)))

theorem main :
    ∀ (ι M N : Type) [Fintype ι] [AddCommGroup M] [Module ℝ M]
      [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
      [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic]
      (z : N) (weight : M) (multiplicity : ι → ℕ),
      (∀ i, P.toLinearMap (P.root i) z ≠ 0) →
      (∀ i, 0 < P.toLinearMap (P.root i) z →
        P.toLinearMap weight (P.coroot i) = (multiplicity i : ℝ)) →
      ∀ (x : Fin 3 → N) (lift : ι → ℂ × ℂ),
        (∀ i, rootCoordinates P x i ≠ 0) →
        (∀ i, IsHopfLift (rootCoordinates P x i) (lift i)) →
        columnRank P z multiplicity (collinearLift P z) ≤ columnRank P z multiplicity lift := by
  sorry

end OMA.S_arxiv_1904_06426
