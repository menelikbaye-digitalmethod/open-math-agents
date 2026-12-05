import OMAStatements.S_oeis_a326781

namespace OMA.S_oeis_a326781

noncomputable instance : DecidablePred Good := Classical.decPred _

abbrev B (m : ℕ) : Prop := m &&& 32907 = 0

theorem gi {m : ℕ} (hm : m < 2 ^ 17) : Good m ↔ B m := by
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    cases hb : m.testBit i
    · simp [hb]
    have := h i hb
    by_cases hi : i < 16
    · simpa [hb] using (by decide : ∀ i < 16, (¬∃ k < 5, i + 1 = 2 ^ k) →
        Nat.testBit 32907 i = false) i hi fun ⟨k, _, hk⟩ => this ⟨k, hk⟩
    · simp [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by norm_num : 32907 < 2 ^ 16)
        (Nat.pow_le_pow_right two_pos (not_lt.1 hi)))]
  · rintro h i hi ⟨k, hk⟩
    have h1 := congrArg (Nat.testBit · i) h
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 ((Nat.ge_two_pow_of_testBit hi).trans_lt hm)
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (show 2 ^ k < 2 ^ 5 by omega)
    interval_cases k <;> obtain rfl : i = _ := Nat.succ_injective hk <;>
      simp only [Nat.testBit_land, hi, Nat.zero_testBit, Bool.true_and] at h1 <;> exact absurd h1 (by decide)

theorem key (n v : ℕ) (hv : v < 2 ^ 17) (hb : B v) (hc : Nat.count B v = n - 1) : a n = v := by
  rw [a, ← hc]
  convert Nat.nth_count ((gi hv).2 hb) using 2
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, Finset.filter_congr fun x hx => gi (by simp at hx; omega)]

end OMA.S_oeis_a326781

open OMA.S_oeis_a326781 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a326781.main) := fun h => by
  have := h.2 2049 (by norm_num)
  norm_num [key 2049 65536 (by norm_num) (by decide) (by decide +kernel),
    key 2048 32628 (by norm_num) (by decide) (by decide +kernel),
    key 2033 32512 (by norm_num) (by decide) (by decide +kernel),
    key 2032 32372 (by norm_num) (by decide) (by decide +kernel)] at this
