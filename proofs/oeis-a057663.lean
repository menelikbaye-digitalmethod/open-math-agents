import OMAStatements.S_oeis_a057663

private lemma s : ∀ n, n ^ 2 ≤ n + 2 ^ n
  | 0 | 1 | 2 | 3 => by decide
  | n + 4 => by nlinarith [s (n + 3), pow_succ 2 (n + 3)]

open Finset Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a057663.main := fun k hk => by
  have := Nat.one_le_two_pow (n := k)
  refine ⟨fun he => ?_, fun ⟨h1, h2⟩ => by rw [totient_prime h1, totient_prime h2]; omega⟩
  have hp : (k + 2 ^ k).Prime := by
    by_contra c
    have h1 := minFac_prime (by omega : k + 2 ^ k ≠ 1)
    have h2 := Nat.mul_div_cancel' (minFac_dvd (k + 2 ^ k))
    have h3 := minFac_le_div (by omega) c
    generalize (k + 2 ^ k).minFac = p at *; generalize (k + 2 ^ k) / p = q at *
    have h5 := card_filter_add_card_filter_not (fun i => (p * q).Coprime i) (s := range (p * q))
    rw [← totient_eq_card_coprime, card_range] at h5
    have h6 : #(range q) ≤ #{i ∈ range (p * q) | ¬(p * q).Coprime i} :=
      card_le_card_of_injOn (p * ·) (fun i hi => mem_filter.2 ⟨mem_range.2 (by nlinarith [mem_range.1 hi, h1.one_lt]),
        not_coprime_of_dvd_of_dvd h1.one_lt (dvd_mul_right p q) (dvd_mul_right p i)⟩) fun _ _ _ _ h => by nlinarith [h1.one_lt]
    rw [card_range] at h6; rw [h2] at h5 h6
    have : k ≤ q := by by_contra! hc; nlinarith [s k, Nat.mul_le_mul_right q h3]
    have := totient_pos.2 hk; omega
  exact ⟨(totient_eq_iff_prime hk).1 (by rw [totient_prime hp] at he; omega), hp⟩
