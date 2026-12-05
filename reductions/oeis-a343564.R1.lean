import OMAStatements.S_oeis_a343564

/-!
# Reduction of A343564
H1 covers the finite range. H2 only covers larger n without a Goldbach pair
whose smaller prime lies strictly between two thirds of n and n.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a343564_R1

open OMA.S_oeis_a343564

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 120 → 1 ≤ n →
    (a n ≤ n ↔ n ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ))

def H2 : Prop :=
  ∀ n : ℕ, 120 < n →
    (¬ ∃ p : ℕ, p.Prime ∧ (2 * n - p).Prime ∧ p < n ∧ 2 * n < 3 * p) →
    n < a n

theorem lt_a_of_prime_pair {n p : ℕ} (hp : p.Prime)
    (hq : (2 * n - p).Prime) (hpn : p < n) (hclose : 2 * n < 3 * p) :
    n < a n := by
  let q := 2 * n - p
  have hpq : p < q := by dsimp [q]; omega
  have hq_range : q < 2 * n := by dsimp [q]; omega
  have hqp : 2 * n - q = p := by dsimp [q]; omega
  have hmod_q : (2 * n) % q = p := by
    rw [Nat.mod_eq_sub_mod (show q ≤ 2 * n by omega), hqp, Nat.mod_eq_of_lt hpq]
  have hmod_p : (2 * n) % p = q - p := by
    rw [Nat.mod_eq_sub_mod (show p ≤ 2 * n by omega)]
    change q % p = q - p
    rw [Nat.mod_eq_sub_mod hpq.le, Nat.mod_eq_of_lt (show q - p < p by
      dsimp [q]; omega)]
  have hsubset : ({p, q} : Finset ℕ) ⊆
      (Finset.range (2 * n)).filter (fun r => r.Prime ∧ (2 * n - r).Prime) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hr with rfl | rfl
    · exact ⟨by omega, hp, hq⟩
    · exact ⟨hq_range, hq, hqp.symm ▸ hp⟩
  have hsum : (∑ r ∈ ({p, q} : Finset ℕ), (2 * n) % r) ≤ a n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hpq.ne, hmod_q, hmod_p] at hsum
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343564.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 120 n with h | h
  · have hlt : n < a n := by
      by_cases hpair : ∃ p : ℕ, p.Prime ∧ (2 * n - p).Prime ∧ p < n ∧ 2 * n < 3 * p
      · obtain ⟨p, hp, hq, hpn, hclose⟩ := hpair
        exact lt_a_of_prime_pair hp hq hpn hclose
      · exact h2 n h hpair
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · exact h1 n h hn

end OMA.R_oeis_a343564_R1
