import OMAReductions.R_Erdos396_erdos_396_R11_H2_R1

namespace OMABigA6de

theorem odd_iff (n p j : ℕ) (hp : 0 < p) :
    Odd ((2 * n) / p ^ j) ↔ p ^ j ≤ 2 * (n % p ^ j) := by
  have hq : 0 < p ^ j := pow_pos hp j
  have he : 2 * n = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by
    have := Nat.div_add_mod n (p ^ j)
    calc 2 * n = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by rw [this]
      _ = _ := by ring
  rw [he, Nat.mul_add_div hq]
  have hr := Nat.mod_lt n hq
  have hb : 2 * (n % p ^ j) / p ^ j < 2 := Nat.div_lt_of_lt_mul (by
    calc 2 * (n % p ^ j) < 2 * p ^ j := (Nat.mul_lt_mul_left (by norm_num)).mpr hr
      _ = p ^ j * 2 := by ring)
  have hiff : 1 ≤ 2 * (n % p ^ j) / p ^ j ↔ p ^ j ≤ 2 * (n % p ^ j) := by
    rw [Nat.le_div_iff_mul_le hq, one_mul]
  rw [← hiff]
  generalize 2 * (n % p ^ j) / p ^ j = b at hb ⊢
  generalize n / p ^ j = a
  rcases (show b = 0 ∨ b = 1 by omega) with h | h
  · subst h
    constructor
    · rintro ⟨k, hk⟩
      omega
    · intro h
      omega
  · subst h
    exact ⟨fun _ => le_refl 1, fun _ => ⟨a, by ring⟩⟩

theorem big_le_carry (p : ℕ) (hp : 2 ≤ p) : ∀ n : ℕ,
    ((Nat.digits p n).filter (fun d => p / 2 < d)).length ≤
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [Nat.digits_def' (by omega) hn]
  have ih' := ih (n / p) (Nat.div_lt_self hn (by omega))
  set C := (Finset.Ico 1 (Nat.log p (2 * (n / p)) + 1)).filter
    (fun j => p ^ j ≤ 2 * ((n / p) % p ^ j)) with hC
  set D := (Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
    (fun j => p ^ j ≤ 2 * (n % p ^ j)) with hD
  have himg : C.image (· + 1) ⊆ D := by
    intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    rw [hC, Finset.mem_filter, Finset.mem_Ico] at hi
    have hcar : p ^ (i + 1) ≤ 2 * (n % p ^ (i + 1)) := by
      rw [pow_succ', Nat.mod_mul]
      calc p * p ^ i ≤ p * (2 * ((n / p) % p ^ i)) := Nat.mul_le_mul_left p hi.2
        _ = 2 * (p * (n / p % p ^ i)) := by ring
        _ ≤ 2 * (n % p + p * (n / p % p ^ i)) := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
    rw [hD, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by omega)
      (hcar.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))))⟩, hcar⟩
  have hcard : (C.image (· + 1)).card = C.card :=
    Finset.card_image_of_injective _ (add_left_injective 1)
  by_cases hbig : p / 2 < n % p
  · simp only [List.filter_cons, hbig, decide_true, if_true, List.length_cons]
    have h1 : 1 ∈ D := by
      have hc : p ≤ 2 * (n % p) := by omega
      rw [hD, Finset.mem_filter, Finset.mem_Ico, pow_one]
      refine ⟨⟨le_refl 1, Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by omega) ?_)⟩, hc⟩
      rw [pow_one]
      exact hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))
    have h1n : 1 ∉ C.image (· + 1) := by
      intro h
      rw [Finset.mem_image] at h
      obtain ⟨i, hi, hi1⟩ := h
      rw [hC, Finset.mem_filter, Finset.mem_Ico] at hi
      omega
    have := Finset.card_le_card (Finset.insert_subset h1 himg)
    rw [Finset.card_insert_of_notMem h1n, hcard] at this
    omega
  · simp only [List.filter_cons, hbig, decide_false]
    have := Finset.card_le_card himg
    rw [hcard] at this
    simp only [Bool.false_eq_true, if_false]
    omega

end OMABigA6de

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R11_H2_R1.H1 := by
  intro n p hp _ _
  calc ((Nat.digits p n).filter (fun d => p / 2 < d)).length
      ≤ ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
          (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := OMABigA6de.big_le_carry p hp.two_le n
    _ = _ := by
      congr 1
      apply Finset.filter_congr
      intro j _
      exact (OMABigA6de.odd_iff n p j hp.pos).symm
