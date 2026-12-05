import Mathlib

namespace OMA.S_mo_160693

open scoped BigOperators
open Polynomial

abbrev Coeffs (d : ℕ) := Fin d → ZMod 2

def low {K : Type} [Field K] [Algebra (ZMod 2) K]
    {d : ℕ} (a : Coeffs d) (x : K) : K :=
  ∑ i, a i • x ^ (i : ℕ)

def evaluation {K : Type} [Field K] [Algebra (ZMod 2) K]
    (d : ℕ) (s : Finset K) : Coeffs d →ₗ[ZMod 2] (s → K) where
  toFun a x := low a x.val
  map_add' a b := by ext x; simp [low, add_smul, Finset.sum_add_distrib]
  map_smul' t a := by ext x; simp [low, Finset.smul_sum, mul_smul]

noncomputable def rootsOf {K : Type} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {d : ℕ} (a : Coeffs d) : Finset K := by
  classical
  exact Finset.univ.filter (fun x : K => x ^ d + low a x = 0)

noncomputable def subsetWeight {K : Type} [Field K] [Algebra (ZMod 2) K]
    (d : ℕ) (s : Finset K) : ℕ := by
  classical
  let L := evaluation d s
  exact if (fun x : s => -(x.val ^ d)) ∈ LinearMap.range L then
    2 ^ Module.finrank (ZMod 2) (LinearMap.ker L) else 0

theorem main : ∀ (d : ℕ) (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K],
    (∑ a : Coeffs d, (X : ℤ[X]) ^ (rootsOf (K := K) a).card) =
      ∑ s : Finset K, (subsetWeight d s : ℤ[X]) * (X - 1) ^ s.card := by
  sorry

end OMA.S_mo_160693
