import Mathlib

/-!
# Covering families of vectors of length at most s over the integers modulo s

Source: https://arxiv.org/abs/1905.10483, Proposition 4.1, together with the remark preceding it
that R(s, q) = 1 for q < s (Noga Alon and Ryan Alweiss, "On the product dimension of clique
factors")

A family F of vectors in (Z_s)^q is covering if for any two distinct vectors u, v of F every
element of Z_s appears in at least one coordinate of u - v. Let R(s, q) be the largest size of a
covering family in (Z_s)^q. The paper shows, for s ≥ 2:

* R(s, q) = 1 whenever q < s;
* R(s, s) ≤ s;
* R(s, s) ≥ p, where p is the smallest prime factor of s;
* if s is even then R(s, s) = 2.

Modelling notes. Vectors are functions `Fin q → ZMod s` and families are finsets of them.
The value R(s, q) = m is expressed by saying that m is the greatest element of the set of sizes
of covering families, and the lower bound R(s, s) ≥ p by exhibiting a covering family of size
exactly p (subfamilies of covering families are covering). The open problems of the paper (the
determination of R(s, s) for all s, and its conjecture on the growth of R(s, q)) are not what is
stated here.
-/

namespace OMA.S_arxiv_1905_10483

/-- A family `F` of vectors in `(Z_s)^q` is covering if for every ordered pair of distinct
vectors `u`, `v` of `F`, every element of `Z_s` occurs as a coordinate of `u - v`. -/
def IsCovering {s q : ℕ} (F : Finset (Fin q → ZMod s)) : Prop :=
  ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ∀ a : ZMod s, ∃ i : Fin q, u i - v i = a

/-- The set of sizes of covering families in `(Z_s)^q`; its greatest element is `R(s, q)`. -/
def coveringSizes (s q : ℕ) : Set ℕ :=
  {n | ∃ F : Finset (Fin q → ZMod s), IsCovering F ∧ F.card = n}

theorem main : ∀ s : ℕ, 2 ≤ s →
    (∀ q : ℕ, q < s → IsGreatest (coveringSizes s q) 1) ∧
    (∀ F : Finset (Fin s → ZMod s), IsCovering F → F.card ≤ s) ∧
    (∃ F : Finset (Fin s → ZMod s), IsCovering F ∧ F.card = s.minFac) ∧
    (Even s → IsGreatest (coveringSizes s s) 2) := by
  sorry

end OMA.S_arxiv_1905_10483
