import OMAStatements.S_oeis_a265652

/-!
# Reduction of A265652
Inclusion-exclusion expresses each value in terms of three divisor sums.
Above 150, it suffices to handle values not already obtained from coprime pairs.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a265652_R1

open OMA.S_oeis_a265652

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 150 → 0 < m → m ≠ 2 → m ≠ 5 →
    ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ T n k = m

def H2 : Prop :=
  ∀ m : ℕ, 150 < m →
    (¬ ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ n.Coprime k ∧
      (∑ d ∈ n.divisors, d) + (∑ d ∈ k.divisors, d) = m + 1) →
    ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ 1 < n.gcd k ∧
      (∑ d ∈ n.divisors, d) + (∑ d ∈ k.divisors, d) =
        m + ∑ d ∈ (n.gcd k).divisors, d

theorem T_eq_sum_divisors_of_dvd {n k : ℕ} (hn : n ≠ 0) (h : k ∣ n) :
    T n k = ∑ d ∈ n.divisors, d := by
  unfold T
  rw [Finset.union_eq_left.mpr (Nat.divisors_subset_of_dvd hn h)]

theorem T_add_sum_divisors_gcd {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    T n k + (∑ d ∈ (n.gcd k).divisors, d) =
      (∑ d ∈ n.divisors, d) + (∑ d ∈ k.divisors, d) := by
  have hg : n.gcd k ≠ 0 := (Nat.gcd_pos_of_pos_left k hn).ne'
  have hinter : n.divisors ∩ k.divisors = (n.gcd k).divisors := by
    ext d
    simp only [Finset.mem_inter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdn, _⟩, ⟨hdk, _⟩⟩
      exact ⟨Nat.dvd_gcd hdn hdk, hg⟩
    · rintro ⟨hdg, _⟩
      exact ⟨⟨hdg.trans (Nat.gcd_dvd_left n k), hn.ne'⟩,
        ⟨hdg.trans (Nat.gcd_dvd_right n k), hk.ne'⟩⟩
  unfold T
  rw [← hinter]
  exact Finset.sum_union_inter

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a265652.main := by
  intro h1 h2 m hpos hnot2 hnot5
  rcases Nat.lt_or_ge 150 m with hlarge | hsmall
  · by_cases hc : ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ n.Coprime k ∧
        (∑ d ∈ n.divisors, d) + (∑ d ∈ k.divisors, d) = m + 1
    · obtain ⟨n, k, hk, hkn, hcoprime, hsum⟩ := hc
      have hT := T_add_sum_divisors_gcd (n := n) (k := k) (by omega) (by omega)
      rw [hcoprime.gcd_eq_one, Nat.divisors_one, Finset.sum_singleton, hsum] at hT
      exact ⟨n, k, hk, hkn, Nat.add_right_cancel hT⟩
    · obtain ⟨n, k, hk, hkn, _, hsum⟩ := h2 m hlarge hc
      have hT := T_add_sum_divisors_gcd (n := n) (k := k) (by omega) (by omega)
      exact ⟨n, k, hk, hkn, Nat.add_right_cancel (hT.trans hsum)⟩
  · exact h1 m hsmall hpos hnot2 hnot5

end OMA.R_oeis_a265652_R1
