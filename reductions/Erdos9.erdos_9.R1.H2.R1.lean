import OMAReductions.R_Erdos9_erdos_9_R1

/-!
# A divisor sieve for Erdős Problem 9

At cutoffs that are powers of four, a prime with a divisor in the sieve
range must itself be small. Removing the indices with small residuals
therefore converts a positive sieve count into the required count.

Credit: @muoshuosha
-/

namespace OMA.R_Erdos9_erdos_9_R1_H2_R1

-- Count odd numbers below 2 * 4^t for which every residual greater than one
-- has a divisor in the sieve range. This range includes the least prime
-- factor of every composite residual. Both searches have explicit finite ranges.
def H1 : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ T : ℕ, ∃ t ≥ T,
    4 ^ t ≤ c * ((Finset.range (4 ^ t)).filter fun m =>
      ∀ k l : Fin (2 * t + 1), k ≤ l → 2 ^ (k : ℕ) + 2 ^ (l : ℕ) + 1 < 2 * m + 1 →
        ∃ d : Fin (2 * 2 ^ t + 1),
          2 ≤ (d : ℕ) ∧ (d : ℕ) ∣ (2 * m + 1 - 2 ^ (k : ℕ) - 2 ^ (l : ℕ))).card

open scoped Classical

-- A small residual places the odd number in a short interval after a sum
-- of two powers. The union of these intervals has density zero.
def H2 : Prop :=
  ∀ c : ℕ, ∃ T : ℕ, ∀ t ≥ T,
    c * ((Finset.range (4 ^ t)).filter fun m =>
      ∃ k l r : ℕ, r ≤ 2 * 2 ^ t ∧ 2 * m + 1 = 2 ^ k + 2 ^ l + r).card ≤ 4 ^ t

lemma count_after_removal {M c : ℕ} {S E G : Finset ℕ}
    (hs : M ≤ c * S.card) (he : 2 * c * E.card ≤ M)
    (hsub : S \ E ⊆ G) : M ≤ 2 * c * G.card := by
  have hcard : S.card ≤ G.card + E.card :=
    Finset.card_le_card_sdiff_add_card.trans
      (Nat.add_le_add_right (Finset.card_le_card hsub) _)
  have hdouble : 2 * M ≤ 2 * c * G.card + 2 * c * E.card := calc
    2 * M ≤ 2 * c * S.card := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hs
    _ ≤ _ := by simpa only [Nat.mul_add] using Nat.mul_le_mul_left (2 * c) hcard
  omega

theorem main : H1 → H2 → OMA.R_Erdos9_erdos_9_R1.H2 := by
  rintro ⟨c, hc, hsieve⟩ hsmall
  refine ⟨2 * c, by omega, ?_⟩
  intro N
  obtain ⟨T, hT⟩ := hsmall (2 * c)
  obtain ⟨t, ht, hs⟩ := hsieve (max N T)
  have hNt : N ≤ t := (le_max_left N T).trans ht
  have hTt : T ≤ t := (le_max_right N T).trans ht
  refine ⟨4 ^ t, hNt.trans (t.lt_pow_self (by decide : 1 < 4)).le,
    Nat.succ_le_of_lt (pow_pos (by decide : 0 < (4 : ℕ)) t), ?_⟩
  apply count_after_removal hs (hT t hTt)
  intro m hm
  obtain ⟨hmS, hmE⟩ := Finset.mem_sdiff.mp hm
  obtain ⟨hmM, hs⟩ := Finset.mem_filter.mp hmS
  refine Finset.mem_filter.mpr ⟨hmM, ?_⟩
  intro k l hkl hlt hp
  have hp2 := hp.two_le
  have hpow : (2 : ℕ) ^ (2 * t + 1) = 4 ^ t * 2 := by rw [pow_succ, pow_mul]; norm_num
  have hmcut := Finset.mem_range.mp hmM
  have hexp (i : ℕ) (hi : 2 ^ i ≤ 2 ^ k + 2 ^ l) : i < 2 * t + 1 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by rw [hpow]; omega)
  obtain ⟨d, hd, hdvd⟩ := hs ⟨k, hexp k (Nat.le_add_right _ _)⟩
    ⟨l, hexp l (Nat.le_add_left _ _)⟩ hkl (by change 2 ^ k + 2 ^ l + 1 < 2 * m + 1; omega)
  have hdBound := Nat.le_of_lt_succ d.isLt
  have hdEq := ((Nat.dvd_prime hp).mp hdvd).resolve_left (by omega)
  apply hmE
  exact Finset.mem_filter.mpr ⟨hmM, k, l, d.val, hdBound, by omega⟩

end OMA.R_Erdos9_erdos_9_R1_H2_R1
