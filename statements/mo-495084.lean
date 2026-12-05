import Mathlib

/-!
# Rank deficiency in a random linear space of rectangular matrices

Source: https://mathoverflow.net/questions/495084
Credit: @strickvl

The subspace is uniform among the subspaces of a fixed dimension. The
fraction counts nonzero matrices of rank less than the number of columns.
The exact variance gives a one-sided concentration bound at every threshold.
-/

namespace OMA.S_mo_495084

namespace GrassmannIncidence
open Module

abbrev Grass (F E : Type*) [Field F] [AddCommGroup E] [Module F E] (d : ℕ) :=
  {V : Submodule F E // finrank F V = d}

end GrassmannIncidence

namespace DesignMoments
open Finset
variable {Ω : Type*} [Fintype Ω]

noncomputable def mean (f : Ω → ℝ) : ℝ := (∑ w, f w) / Fintype.card Ω

end DesignMoments

namespace GrassmannDesign


noncomputable def blockSize (F : Type*) (d : ℕ) : ℕ := ((Nat.card F)^d - 1) / (Nat.card F - 1)

end GrassmannDesign

namespace MatrixRankCounts
variable {F : Type*} [Field F] {n m : ℕ}

abbrev Mat (F : Type*) (n m : ℕ) := Matrix (Fin n) (Fin m) F

def Deficient (A : Mat F n m) : Prop := A.rank < m

noncomputable def fraction (V : Submodule F (Mat F n m)) : ℝ :=
  (Nat.card {A : V // A ≠ 0 ∧ Deficient A.val} : ℝ) / (Nat.card V - 1 : ℕ)

end MatrixRankCounts

namespace MatrixAnswer
open GrassmannIncidence GrassmannDesign MatrixRankCounts
variable {F : Type*} [Field F] [Finite F] {n m d : ℕ}

abbrev Space (F : Type*) [Field F] (n m d : ℕ) := Grass F (Mat F n m) d

noncomputable def expectation (f : Space F n m d → ℝ) : ℝ := by
  classical
  letI : Finite (Submodule F (Mat F n m)) := Finite.of_injective
    (fun L : Submodule F (Mat F n m) => (L : Set (Mat F n m))) SetLike.coe_injective
  letI : Fintype (Space F n m d) := Fintype.ofFinite _
  exact DesignMoments.mean f

noncomputable def tail (F : Type*) [Field F] (n m d : ℕ) (t : ℝ) : ℝ :=
  (Nat.card {W : Space F n m d // t ≤ fraction W.1} : ℝ) / Nat.card (Space F n m d)

noncomputable def variance (F : Type*) [Field F] (n m d : ℕ) : ℝ :=
  let p := fraction (⊤ : Submodule F (Mat F n m))
  let N : ℝ := blockSize F (n*m)
  let K : ℝ := blockSize F d
  p * (1-p) * (N-K) / (K*(N-1))

end MatrixAnswer

namespace MatrixAnswer
open MatrixRankCounts

noncomputable def hit (F : Type*) [Field F] (n m d : ℕ) : ℝ :=
  (Nat.card {W : Space F n m d // 0 < fraction W.1} : ℝ) / Nat.card (Space F n m d)

end MatrixAnswer

open MatrixAnswer MatrixRankCounts

theorem main : ∀ (F : Type*) [Field F] [Finite F] (n m d : ℕ) (hm : 0 < m) (hmn : m ≤ n)
    (hd : 0 < d) (hle : d ≤ n*m),
    let p := fraction (⊤ : Submodule F (Mat F n m))
    let v := variance F n m d
    p = ((Nat.card F^(n*m) - 1 - ∏ j : Fin m, (Nat.card F^n - Nat.card F^j.val) : ℕ) : ℝ) /
      (Nat.card F^(n*m)-1 : ℕ) ∧
    expectation (fun W : Space F n m d => fraction W.1) = p ∧
    expectation (fun W : Space F n m d => (fraction W.1-p)^2) = v ∧
    (∀ s : ℝ, 0 < s → tail F n m d (p+s) ≤ v/(v+s^2)) ∧
    (let N : ℝ := GrassmannDesign.blockSize F (n*m)
     let K : ℝ := GrassmannDesign.blockSize F d
     (1 < n*m → K*p - K*(K-1)/2*p*(N*p-1)/(N-1) ≤ hit F n m d ∧ hit F n m d ≤ K*p) ∧
     (0 < p → p^2/(v+p^2) ≤ hit F n m d)) := by
  sorry

end OMA.S_mo_495084
