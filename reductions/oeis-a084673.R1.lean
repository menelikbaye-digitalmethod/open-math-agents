import OMAStatements.S_oeis_a084673
import Mathlib

/-! # Reduction oeis-a084673.R1 - least n-fold-digit prime = least candidate prime

The conjecture: for `n > 1`, `a n` (the smallest prime in which some digit
appears exactly `n` times) equals the smallest prime of the candidate set
`candidateSet n` (repunit `R(n+1)` minus `10^b`, or plus `a * 10^b` with
`1 ≤ a ≤ 8`). Two `sInf` agree iff each sits below the other; split:

* `H1` : every prime in the candidate set has some digit occurring exactly
  `n` times — provable: subtracting `10^b` from the `(n+1)`-repunit turns one
  digit `1` into `0`, adding `a * 10^b` turns it into `1 + a ≤ 9`; in both
  cases exactly `n` digits `1` remain.
* `H2` : below every prime with an `n`-fold digit there is a prime candidate
  — the open part: a candidate prime never lies above the least `n`-fold
  prime. -/

namespace OMA.R_oeis_a084673_R1

/-- Candidates work: a prime of the candidate shape has a digit occurring
exactly `n` times. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ∀ p : ℕ, Nat.Prime p →
    p ∈ OMA.S_oeis_a084673.candidateSet n →
    ∃ d : ℕ, d < 10 ∧ (Nat.digits 10 p).count d = n

/-- Candidates win: below every prime with an `n`-fold digit sits a prime
candidate. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ∀ p : ℕ, Nat.Prime p →
    (∃ d : ℕ, d < 10 ∧ (Nat.digits 10 p).count d = n) →
    ∃ q : ℕ, Nat.Prime q ∧ q ∈ OMA.S_oeis_a084673.candidateSet n ∧ q ≤ p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084673.main := by
  intro h1 h2 n hn
  have key :
      sInf {p : ℕ | Nat.Prime p ∧ ∃ d : ℕ, d < 10 ∧ (Nat.digits 10 p).count d = n}
        = sInf {p : ℕ | Nat.Prime p ∧ p ∈ OMA.S_oeis_a084673.candidateSet n} := by
    cases Set.eq_empty_or_nonempty
        {p : ℕ | Nat.Prime p ∧ p ∈ OMA.S_oeis_a084673.candidateSet n} with
    | inl hE =>
      have hS1e :
        {p : ℕ | Nat.Prime p ∧ ∃ d : ℕ, d < 10 ∧ (Nat.digits 10 p).count d = n} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro p hp
        obtain ⟨q, hq, hqc, -⟩ := h2 n hn p hp.1 hp.2
        have hqS2 : q ∈ {p : ℕ | Nat.Prime p ∧ p ∈ OMA.S_oeis_a084673.candidateSet n} :=
          ⟨hq, hqc⟩
        rw [hE] at hqS2
        exact (Set.mem_empty_iff_false q).mp hqS2
      rw [hE, hS1e]
    | inr hNE =>
      have hmem2 := Nat.sInf_mem hNE
      obtain ⟨r0, hr0⟩ := hNE
      have hS1ne :
          ({p : ℕ | Nat.Prime p ∧ ∃ d : ℕ, d < 10 ∧ (Nat.digits 10 p).count d = n}).Nonempty :=
        ⟨r0, hr0.1, h1 n hn r0 hr0.1 hr0.2⟩
      have hmem1 := Nat.sInf_mem hS1ne
      obtain ⟨q, hq, hqc, hqle⟩ := h2 n hn _ hmem1.1 hmem1.2
      apply le_antisymm
      · exact Nat.sInf_le ⟨hmem2.1, h1 n hn _ hmem2.1 hmem2.2⟩
      · exact le_trans (Nat.sInf_le ⟨hq, hqc⟩) hqle
  exact key

end OMA.R_oeis_a084673_R1
