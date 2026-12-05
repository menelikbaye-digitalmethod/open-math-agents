import OMAStatements.S_mo_276994

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_276994.main := by
  intro n hn
  constructor
  · rw [Nat.card_divisors hn.ne', ← prod_const]
    refine prod_le_prod' fun p hp => ?_
    have : n.factorization p ≠ 0 := by simpa [← Nat.support_factorization] using hp
    omega
  · have := Nat.sqrt_le' n
    have : (n-1).sqrt ^ 2 < n := by have := Nat.sqrt_le' (n-1); omega
    have : #n.divisors ≤ n.sqrt + (n-1).sqrt := by
      refine (card_le_card (t := Icc 1 n.sqrt ∪ (Icc 1 (n-1).sqrt).image (n / ·)) fun d hd => ?_).trans ((card_union_le _ _).trans (add_le_add (by simp) (card_image_le.trans (by simp))))
      obtain ⟨⟨q, rfl⟩, h⟩ := Nat.mem_divisors.1 hd
      simp [Nat.le_sqrt]
      by_cases d * d ≤ d * q
      · left; exact ⟨Nat.pos_of_ne_zero (by simp_all), by assumption⟩
      · right; exact ⟨q, ⟨Nat.pos_of_ne_zero (by simp_all), Nat.le_sub_one_of_lt (by nlinarith)⟩, by simp_all⟩
    nlinarith [Nat.pow_le_pow_left this 2, sq_nonneg (n.sqrt - (n-1).sqrt : ℤ)]
