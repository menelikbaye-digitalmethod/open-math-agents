import Mathlib

/-!
# OEIS A364281: permutations with distinct cycle lengths, each cycle containing exactly one cycle length as an element

Source: https://oeis.org/A364281
Credit: @max-otc

Claim: a(n) ~ exp(1) * (n-1)!, where a(n) counts permutations of [n] whose cycle lengths are
pairwise distinct and such that each cycle contains exactly one element that equals one of the
cycle lengths of the permutation.
Conventions: offset 0, a(0) = 1. Elements of [n] are represented as y.val + 1 for y : Fin n.
The asymptotic is stated as the ratio a(n) / (exp 1 * (n-1)!) tending to 1.
-/

namespace OMA.S_oeis_a364281

open Equiv.Perm Finset

/-- The set of cycle lengths of a permutation (fixed points count as cycles of length 1). -/
def cycLens {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset ℕ :=
  Finset.univ.image (fun x => (Finset.univ.filter (fun y => σ.SameCycle x y)).card)

/-- Valid permutations: distinct cycle lengths, and each cycle contains exactly one element
whose value is a cycle length. -/
def valid {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ x y : Fin n, (Finset.univ.filter (fun z => σ.SameCycle x z)).card
      = (Finset.univ.filter (fun z => σ.SameCycle y z)).card → σ.SameCycle x y) ∧
  (∀ x : Fin n,
    (Finset.univ.filter (fun y => σ.SameCycle x y ∧ (y.val + 1) ∈ cycLens σ)).card = 1)

open Classical in
/-- A364281(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => valid σ)).card

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (Real.exp 1 * ((Nat.factorial (n - 1) : ℕ) : ℝ)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a364281
