import OMAReductions.R_Erdos9_erdos_9_R1_H2_R1

/-!
# Small residuals in Erdős Problem 9

Below twice a power of four, two powers of two have only quadratically
many exponent pairs in the logarithm of the cutoff. Each small residual
and exponent pair determine at most one odd integer.

Credit: @muoshuosha
-/

namespace OMA.Erdos9SmallResiduals

open scoped Classical

-- Encode an exceptional index by the two exponents and the small residual.
lemma card_le (t : ℕ) :
    ((Finset.range (4 ^ t)).filter fun m =>
      ∃ k l r : ℕ, r ≤ 2 * 2 ^ t ∧ 2 * m + 1 = 2 ^ k + 2 ^ l + r).card ≤
      (2 * t + 2) ^ 2 * (2 * 2 ^ t + 1) := by
  let K := Finset.range (2 * t + 2)
  let B := Finset.range (2 * 2 ^ t + 1)
  let triples := (K ×ˢ K) ×ˢ B
  let index := fun x : (ℕ × ℕ) × ℕ => (2 ^ x.1.1 + 2 ^ x.1.2 + x.2) / 2
  have hpow : (2 : ℕ) ^ (2 * t + 2) = 4 ^ t * 4 := by rw [pow_add, pow_mul]; norm_num
  apply le_trans (Finset.card_le_card (t := triples.image index) ?_)
  · exact Finset.card_image_le.trans (by simp [triples, K, B, pow_two])
  · intro m hm
    obtain ⟨hm, k, l, r, hr, heq⟩ := Finset.mem_filter.mp hm
    have hm' := Finset.mem_range.mp hm
    have hsum : 2 ^ k + 2 ^ l ≤ 2 * m + 1 := heq ▸ Nat.le_add_right _ _
    have hkpow : 2 ^ k ≤ 2 * m + 1 := (Nat.le_add_right _ _).trans hsum
    have hlpow : 2 ^ l ≤ 2 * m + 1 := (Nat.le_add_left _ _).trans hsum
    have hk : k < 2 * t + 2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (by rw [hpow]; omega)
    have hl : l < 2 * t + 2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (by rw [hpow]; omega)
    apply Finset.mem_image.mpr
    refine ⟨((k, l), r), ?_, ?_⟩
    · simpa [triples, K, B] using And.intro (And.intro hk hl) (Nat.lt_succ_of_le hr)
    · change (2 ^ k + 2 ^ l + r) / 2 = m
      rw [← heq]
      omega

lemma cube_le_pow (n : ℕ) (hn : 10 ≤ n) : n ^ 3 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hstep : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hn
      nlinarith [Nat.zero_le (s ^ 2), Nat.zero_le (s ^ 3)]
    calc
      (n + 1) ^ 3 ≤ 2 * n ^ 3 := hstep
      _ ≤ 2 ^ (n + 1) := by
        rw [pow_succ 2 n, Nat.mul_comm (2 ^ n) 2]
        exact Nat.mul_le_mul_left 2 ih

end OMA.Erdos9SmallResiduals

theorem OMA.solution : OMA.R_Erdos9_erdos_9_R1_H2_R1.H2 := by
  intro c
  refine ⟨max 10 (48 * c), ?_⟩
  intro t ht
  have ht10 : 10 ≤ t := (le_max_left _ _).trans ht
  have hct : 48 * c ≤ t := (le_max_right _ _).trans ht
  have hp : 1 ≤ (2 : ℕ) ^ t := Nat.one_le_two_pow
  calc
    _ ≤ c * ((2 * t + 2) ^ 2 * (2 * 2 ^ t + 1)) :=
      Nat.mul_le_mul_left c (Erdos9SmallResiduals.card_le t)
    _ ≤ c * ((4 * t) ^ 2 * (3 * 2 ^ t)) := by gcongr <;> omega
    _ = (48 * c) * t ^ 2 * 2 ^ t := by ring
    _ ≤ t * t ^ 2 * 2 ^ t := by gcongr
    _ = t ^ 3 * 2 ^ t := by ring
    _ ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul_right _ (Erdos9SmallResiduals.cube_le_pow t ht10)
    _ = 4 ^ t := by rw [← mul_pow]; norm_num
