import FormalConjectures.ErdosProblems.«885»

/-! Reduction of Erdős Problem 885 by induction on the requested intersection size.  The explicit
small witnesses provide the base case `k = 4`; the remaining input is a uniform amplification
construction enlarging both the family of integers and their common factor differences. -/

namespace OMA.R_Erdos885_erdos_885_R2

open Erdos885

/-- Small-case input, covering `1 ≤ k ≤ 4` by explicit witnesses. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
    ∃ Ns : Finset ℕ, (∀ n ∈ Ns, 1 ≤ n) ∧ Ns.card = k ∧
      (⋂ n ∈ Ns, factorDifferenceSet n).ncard ≥ k

/-- Uniform amplification: a witness family at parameter `k ≥ 4` can be enlarged to parameter
`k + 1` while preserving a common factor-difference set of the required size. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    (∃ Ns : Finset ℕ, (∀ n ∈ Ns, 1 ≤ n) ∧ Ns.card = k ∧
      (⋂ n ∈ Ns, factorDifferenceSet n).ncard ≥ k) →
    ∃ Ns : Finset ℕ, (∀ n ∈ Ns, 1 ≤ n) ∧ Ns.card = k + 1 ∧
      (⋂ n ∈ Ns, factorDifferenceSet n).ncard ≥ k + 1

theorem main : H1 → H2 → type_of% @Erdos885.erdos_885 := by
  intro hbase hstep k hk
  rcases (by omega : k ≤ 4 ∨ 4 ≤ k) with hsmall | h4
  · exact hbase k hk hsmall
  · have hall : ∀ j : ℕ,
        ∃ Ns : Finset ℕ, (∀ n ∈ Ns, 1 ≤ n) ∧ Ns.card = 4 + j ∧
          (⋂ n ∈ Ns, factorDifferenceSet n).ncard ≥ 4 + j := by
      intro j
      induction j with
      | zero => simpa using hbase 4 (by omega) (by omega)
      | succ j ih => simpa [Nat.add_assoc] using hstep (4 + j) (by omega) ih
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = 4 + j := ⟨k - 4, by omega⟩
    exact hall j

end OMA.R_Erdos885_erdos_885_R2
