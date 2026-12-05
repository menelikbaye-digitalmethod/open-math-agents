import Mathlib

/-!
Babson and Spaliński, arXiv:2309.05149, Conjecture 1. Index the
Linial–Meshulam law by the size of its random faces, as in the likelihood
calculation for Theorem 3. The probability of a random face is the one in
Conjecture 1. Both laws are viewed on collections of faces of the same
labelled vertex set. Coordinates for diagonal vertex pairs are ignored.
-/

open scoped BigOperators
open Filter Finset

namespace OMA.S_arxiv_2309_05149

noncomputable def weight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

noncomputable def expectation {I : Type*} [Fintype I] (p : ℝ)
    (f : (I → Bool) → ℝ) : ℝ := by
  classical
  exact ∑ g, (∏ i, weight p (g i)) * f g

noncomputable def eventIndicator (P : Prop) : ℝ := @ite ℝ P (Classical.propDecidable P) 1 0

noncomputable def probability {I : Type*} [Fintype I] (p : ℝ)
    (E : (I → Bool) → Prop) : ℝ := expectation p (fun g => eventIndicator (E g))

abbrev Faces (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Faces n)

def neighbors {n : ℕ} (g : Sym2 (Fin n) → Bool) (S : Faces n) : Faces n :=
  (univ \ S).filter (fun v => ∀ u ∈ S, g s(v, u) = true)

noncomputable def multipleNeighbor {n : ℕ} (m : ℕ) (g : Sym2 (Fin n) → Bool) :
    Family n := by
  classical
  exact univ.filter (fun S => m ≤ (neighbors g S).card)

abbrev Slice (n k : ℕ) := {S : Faces n // S.card = k}

noncomputable def linialMeshulam {n : ℕ} {k : ℕ} (g : Slice n k → Bool) :
    Family n := by
  classical
  exact univ.filter (fun S => S.card < k ∨ ∃ h : S.card = k, g ⟨S, h⟩ = true)

noncomputable def variation {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p q : ℝ) (f : (A → Bool) → C) (g : (B → Bool) → C) : ℝ :=
  ⨆ E : Finset C, |probability p (fun x => f x ∈ E) -
    probability q (fun x => g x ∈ E)|

noncomputable def density (n k : ℕ) := (k : ℝ) - 1 / (n : ℝ)

noncomputable def edgeProb (n k : ℕ) : ℝ := (n : ℝ) ^ (-(density n k)⁻¹ : ℝ)

noncomputable def faceProb (n k m : ℕ) : ℝ :=
  (n : ℝ) ^ (-((k : ℝ) * (m : ℝ)) / density n k)

theorem main : ∀ k : ℕ, 0 < k → ∃ n : ℕ → ℕ,
    (∀ m, 2 ≤ n m) ∧ Tendsto n atTop atTop ∧
    Tendsto (fun m => variation (edgeProb (n m) k) (faceProb (n m) k m)
      (multipleNeighbor (n := n m) m) (linialMeshulam (n := n m) (k := k)))
      atTop (nhds 0) := by
  sorry

end OMA.S_arxiv_2309_05149
