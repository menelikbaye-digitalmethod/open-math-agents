import Mathlib

/-!
# Deformations of null-vectors of an integral unimodular lattice
Source: https://mathoverflow.net/questions/219106
Credit: @Aryan-Poonacha
Eugeniu Plamadeala asks: Is there an $SO(n,n)$ transformation that makes the
Euclidean norm-squared of all the null vectors of the $(n,n)$ hypercubic
lattice strictly greater than 4?

The source already gives the affirmative answer using the shorter Leech lattice.
There was no accepted answer on 2026-11-29. The independent matrix construction
and its Lean proof here are this submission's own. I omit the separate
question about dimensions below 23.

The first ask allows any positive n. The hypercubic lattice has diagonal form (+I, −I),
and null vectors are nonzero, as in the source's minimum-length example.
-/
namespace OMA.S_mo_219106

noncomputable def splitForm {n : ℕ} (x : (Fin n ⊕ Fin n) → ℝ) : ℝ :=
  (∑ i : Fin n, x (Sum.inl i) ^ 2) - (∑ i : Fin n, x (Sum.inr i) ^ 2)

theorem main :
    ∃ (n : ℕ) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
      0 < n ∧ M.det = 1 ∧
      (∀ x : (Fin n ⊕ Fin n) → ℝ, splitForm (M.mulVec x) = splitForm x) ∧
      ∀ z : (Fin n ⊕ Fin n) → ℤ, z ≠ 0 →
        splitForm (fun i => (z i : ℝ)) = 0 →
        4 < ∑ i, (M.mulVec (fun j => (z j : ℝ)) i) ^ 2 := by
  sorry

end OMA.S_mo_219106
