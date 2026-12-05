import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R2_H4_R1

/- Above the bounded range, the reciprocal gaps force a terminal outside
   at least one prescribed core. Bounds for the finite terminal witness
   set give a uniform bound by taking their supremum. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R2_H4_R1_H2_R2

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    ((¬ 13 ∣ n ∧ 31 ∣ n ∧ 43 ∣ n ∧ 61 ∣ n ∧ 127 ∣ n ∧ 241 ∣ n) ∨ (13 ∣ n ∧ ¬ 31 ∣ n)) →
    (∃ C ∈ ([{7, 13, 103, 241, 967, 1933}, {7, 13, 127, 241, 571, 967},
      {7, 31, 43, 61, 127, 223, 241}, {7, 31, 43, 61, 127, 241, 307},
      {7, 31, 43, 61, 127, 241, 967}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) → 64 ≤ padicValNat 2 n →
    padicValNat 2 n % 12 ≠ 6 ∧ ∃ q ∈ ({223, 307, 487, 601, 613, 853, 967, 1231, 1693, 1777, 1783, 1933, 1951, 2683, 4567, 8191, 13183, 18127} : Finset ℕ), ∃ C ∈ ([{7, 13, 103, 241, 967, 1933}, {7, 13, 127, 241, 571, 967},
      {7, 31, 43, 61, 127, 223, 241}, {7, 31, 43, 61, 127, 241, 307},
      {7, 31, 43, 61, 127, 241, 967}] : List (Finset ℕ)), (∀ p ∈ C, p ∣ n) ∧
      q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n ∧ q ∉ insert 3 (insert 5 C) ∧
      ∀ s : ℕ, s.Prime → s ≠ 2 → s ∣ n → ¬ s ^ 2 ∣ n →
        s ∉ insert 3 (insert 5 C) → ¬ s ∣ q + 1

def H2 : Prop :=
  ∀ q ∈ ({223, 307, 487, 601, 613, 853, 967, 1231, 1693, 1777, 1783, 1933, 1951, 2683, 4567, 8191, 13183, 18127} : Finset ℕ),
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    ((¬ 13 ∣ n ∧ 31 ∣ n ∧ 43 ∣ n ∧ 61 ∣ n ∧ 127 ∣ n ∧ 241 ∣ n) ∨ (13 ∣ n ∧ ¬ 31 ∣ n)) →
    (∃ C ∈ ([{7, 13, 103, 241, 967, 1933}, {7, 13, 127, 241, 571, 967},
      {7, 31, 43, 61, 127, 223, 241}, {7, 31, 43, 61, 127, 241, 307},
      {7, 31, 43, 61, 127, 241, 967}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) → 64 ≤ padicValNat 2 n →
    padicValNat 2 n % 12 ≠ 6 →
    (∃ C ∈ ([{7, 13, 103, 241, 967, 1933}, {7, 13, 127, 241, 571, 967},
      {7, 31, 43, 61, 127, 223, 241}, {7, 31, 43, 61, 127, 241, 307},
      {7, 31, 43, 61, 127, 241, 967}] : List (Finset ℕ)), (∀ p ∈ C, p ∣ n) ∧
      q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n ∧ q ∉ insert 3 (insert 5 C) ∧
      ∀ s : ℕ, s.Prime → s ≠ 2 → s ∣ n → ¬ s ^ 2 ∣ n →
        s ∉ insert 3 (insert 5 C) → ¬ s ∣ q + 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R2_H4_R1.H2 := by
  classical
  intro hWitness hBound
  let W := ({223, 307, 487, 601, 613, 853, 967, 1231, 1693, 1777, 1783, 1933, 1951, 2683, 4567, 8191, 13183, 18127} : Finset ℕ)
  let val (q : ℕ) : ℕ := if hq : q ∈ W then Classical.choose (hBound q hq) else 0
  refine ⟨max 63 (W.sup val), ?_⟩
  intro n hn hRepeated h32 h20 h28 h4 hSplit hRows
  by_cases hLarge : 64 ≤ padicValNat 2 n
  · obtain ⟨h12, q, hq, hTerm⟩ :=
      hWitness n hn hRepeated h32 h20 h28 h4 hSplit hRows hLarge
    have hLocal := (Classical.choose_spec (hBound q hq)) n hn hRepeated
      h32 h20 h28 h4 hSplit hRows hLarge h12 hTerm
    have hval : val q = Classical.choose (hBound q hq) := dif_pos hq
    rw [← hval] at hLocal
    exact hLocal.trans ((Finset.le_sup (f := val) (s := W) hq).trans (le_max_right _ _))
  · exact (show padicValNat 2 n ≤ 63 by omega).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R2_H4_R1_H2_R2
