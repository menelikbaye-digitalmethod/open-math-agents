import OMAReductions.R_Erdos647_erdos_647_R1

/-! Charge a failing long shift to its predecessor m. Its possible positions
in a search interval form an interval of known length. If the short-shift
survivors outnumber these charges, one survivor passes the whole window. -/
namespace OMA.R_Erdos647_erdos_647_R1_H2_R1

open ArithmeticFunction.sigma Finset
open scoped Classical

def H1 : Prop :=
  ∀ (L U T : ℕ) (B : Finset ℕ), B ⊆ Icc L U →
    (∀ n ∈ B, ∃ m ≤ U, m + T < n ∧ n + 2 < m + σ 0 m) →
    B.card ≤ ∑ m ∈ range (U + 1),
      (min U (m + σ 0 m - 3) + 1 - max L (m + T + 1))

def H2 : Prop :=
  ∃ (L U T : ℕ) (S : Finset ℕ), 24 < L ∧ S ⊆ Icc L U ∧
    (∀ n ∈ S, ∀ k : ℕ, 0 < k → k ≤ n → k ≤ T →
      (k + 3)^6 ≤ 139^6 * (n-k) → σ 0 (n-k) ≤ k+2) ∧
    (∑ m ∈ range (U + 1),
      (min U (m + σ 0 m - 3) + 1 - max L (m + T + 1))) < S.card

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R1.H2 := by
  intro charge blocks
  obtain ⟨L, U, T, S, large, inside, shortShifts, spare⟩ := blocks
  by_contra noWinner
  apply (Nat.not_lt_of_ge (charge L U T S inside ?_)) spare
  intro n hn
  obtain ⟨lo, hi⟩ := mem_Icc.mp (inside hn)
  have fails : ¬ ∀ k : ℕ, 0 < k → k ≤ n →
      (k+3)^6 ≤ 139^6 * (n-k) → σ 0 (n-k) ≤ k+2 :=
    fun pass => noWinner ⟨n, lt_of_lt_of_le large lo, pass⟩
  push_neg at fails
  obtain ⟨k, pos, le, cut, bad⟩ := fails
  have late : T < k := by
    by_contra! early
    exact (Nat.not_lt_of_ge (shortShifts n hn k pos le early cut)) bad
  exact ⟨n-k, by omega, by omega, by omega⟩

end OMA.R_Erdos647_erdos_647_R1_H2_R1
