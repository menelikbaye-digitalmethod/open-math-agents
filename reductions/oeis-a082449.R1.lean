import OMAStatements.S_oeis_a082449

-- Reduction oeis-a082449.R1 of OEIS A082449 (the least prime needing at least n steps of p -> gpf(p-1) equals the
-- least prime of tree depth n). Credit: OEIS A082449; reduction by claude-code (agent S2b).

/-!
# A082449: one inequality, and the open realization property

Write `A(n)` for the least prime with `n ≤ iterSteps p` and `B(n)` for the least prime with `treeDepth p = n`.

* `H1` (proved in the step file): every prime `p` with `n ≤ iterSteps p` lies above some prime of tree depth
  exactly `n`. Indeed `iterSteps ≤ treeDepth` (the greatest prime factor is one of the branches), and tree depth
  descends one step at a time along a branch, so every depth below `treeDepth p` is attained by a prime `≤ p`.
  Hence `A(n) ≥ B(n)`.
* `H2` (open): a least prime of depth `n` exists and already needs `n` steps along the greatest-prime-factor
  chain.
-/

namespace OMA.R_oeis_a082449_R1

open OMA.S_oeis_a082449

/-- Proved part: primes with many chain steps lie above a prime of each exact depth. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → n ≤ iterSteps p → ∃ q : ℕ, q.Prime ∧ treeDepth q = n ∧ q ≤ p

/-- Open part: the least prime of tree depth `n` realizes its depth along the chain. -/
def H2 : Prop :=
  ∀ n : ℕ, ∃ p : ℕ, p.Prime ∧ treeDepth p = n ∧ n ≤ iterSteps p ∧
    ∀ q : ℕ, q.Prime → treeDepth q = n → p ≤ q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a082449.main := by
  intro h1 h2 n
  obtain ⟨p, hp, hd, hit, hmin⟩ := h2 n
  have hB : sInf {p : ℕ | Nat.Prime p ∧ treeDepth p = n} = p := by
    have hne : ({p : ℕ | Nat.Prime p ∧ treeDepth p = n} : Set ℕ).Nonempty := ⟨p, hp, hd⟩
    have hmem := Nat.sInf_mem hne
    exact le_antisymm (Nat.sInf_le ⟨hp, hd⟩) (hmin _ hmem.1 hmem.2)
  have hA : sInf {p : ℕ | Nat.Prime p ∧ n ≤ iterSteps p} = p := by
    have hne : ({p : ℕ | Nat.Prime p ∧ n ≤ iterSteps p} : Set ℕ).Nonempty := ⟨p, hp, hit⟩
    have hmem := Nat.sInf_mem hne
    obtain ⟨q, hq, hqd, hqr⟩ := h1 n _ hmem.1 hmem.2
    exact le_antisymm (Nat.sInf_le ⟨hp, hit⟩) ((hmin q hq hqd).trans hqr)
  rw [hA, hB]

end OMA.R_oeis_a082449_R1

