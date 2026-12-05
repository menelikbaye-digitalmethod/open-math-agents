import OMAReductions.R_oeis_a351927_R1

-- Reduction oeis-a351927.R1.H2.R1 of step oeis-a351927.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a351927_R1_H2_R1

/-- Exclude the four admissible ternary suffixes for even exponents. -/
def H1 : Prop :=
  ∀ (m r : ℕ) (L : List ℕ), 28 ≤ m →
    r ∈ [13, 16, 22, 25] → (∀ d ∈ L, d ≤ 1) →
    2 * 4 ^ m + 27 ≠ 27 * (3 ^ L.length + 2 * Nat.ofDigits 3 L) + 2 * r

/-- Exclude the four admissible ternary suffixes for odd exponents. -/
def H2 : Prop :=
  ∀ (m r : ℕ) (L : List ℕ), 28 ≤ m →
    r ∈ [14, 17, 23, 26] → (∀ d ∈ L, d ≤ 1) →
    4 * 4 ^ m + 27 ≠ 27 * (3 ^ L.length + 2 * Nat.ofDigits 3 L) + 2 * r

private theorem shiftDigits (D : List ℕ) (h : ∀ d ∈ D, 0 < d ∧ d < 3) :
    ∃ L : List ℕ, (∀ d ∈ L, d ≤ 1) ∧
      2 * Nat.ofDigits 3 D + 1 = 3 ^ L.length + 2 * Nat.ofDigits 3 L := by
  induction D with
  | nil => exact ⟨[], by simp, by simp [Nat.ofDigits]⟩
  | cons d D ih =>
    obtain ⟨L, hL, hEq⟩ := ih (fun a ha => h a (List.mem_cons_of_mem d ha))
    have hd := h d (by simp)
    refine ⟨(d - 1) :: L, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · omega
      · exact hL a ha
    · simp only [Nat.ofDigits_cons, List.length_cons, pow_succ]
      omega

private theorem splitDigits {x : ℕ} (hx : 27 ≤ x) (hz : 0 ∉ Nat.digits 3 x) :
    ∃ L : List ℕ, (∀ d ∈ L, d ≤ 1) ∧
      x % 27 ∈ [13, 14, 16, 17, 22, 23, 25, 26] ∧
      2 * x + 27 = 27 * (3 ^ L.length + 2 * Nat.ofDigits 3 L) + 2 * (x % 27) := by
  have hbase : 1 < (3 : ℕ) := by decide
  have h0 := Nat.digits_eq_cons_digits_div hbase (show x ≠ 0 by omega)
  have h1 := Nat.digits_eq_cons_digits_div hbase (show x / 3 ≠ 0 by omega)
  have h2 := Nat.digits_eq_cons_digits_div hbase (show x / 3 / 3 ≠ 0 by omega)
  rw [h0, h1, h2] at hz
  simp only [List.mem_cons, not_or] at hz
  have hdiv : x / 3 / 3 / 3 = x / 27 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  rw [hdiv] at hz
  obtain ⟨L, hL, hEq⟩ := shiftDigits (Nat.digits 3 (x / 27)) (by
    intro d hd
    exact ⟨Nat.pos_of_ne_zero (fun he => hz.2.2.2 (he ▸ hd)),
      Nat.digits_lt_base hbase hd⟩)
  rw [Nat.ofDigits_digits] at hEq
  refine ⟨L, hL, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · omega

theorem main : H1 → H2 → OMA.R_oeis_a351927_R1.H2 := by
  intro h1 h2
  change ∀ n : ℕ, 55 < n → 15 < n → 0 ∈ Nat.digits 3 (2 ^ n)
  intro n hn _
  by_contra hz
  have hx : 27 ≤ (2 : ℕ) ^ n := calc
    27 ≤ (2 : ℕ) ^ 5 := by decide
    _ ≤ (2 : ℕ) ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨L, hL, hr, hEq⟩ := splitDigits hx hz
  let m := n / 2
  have hm : 28 ≤ m := by dsimp [m]; omega
  have hp3 : (4 : ℕ) ^ m % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have hmod : (2 : ℕ) ^ n % 27 % 3 = 2 ^ n % 3 :=
    Nat.mod_mod_of_dvd _ (by decide)
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have hn' : n = 2 * m := by dsimp [m]; omega
    have hp : (2 : ℕ) ^ n = 4 ^ m := by rw [hn', pow_mul]; norm_num
    have hr3 : (2 : ℕ) ^ n % 27 % 3 = 1 := by rw [hmod, hp, hp3]
    have hr' : (2 : ℕ) ^ n % 27 ∈ [13, 16, 22, 25] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      omega
    exact h1 m _ L hm hr' hL (by simpa only [hp] using hEq)
  · have hn' : n = 2 * m + 1 := by dsimp [m]; omega
    have hp : (2 : ℕ) ^ n = 2 * 4 ^ m := by
      rw [hn', pow_succ', pow_mul]
      norm_num
    have hr3 : (2 : ℕ) ^ n % 27 % 3 = 2 := by
      rw [hmod, hp, Nat.mul_mod, hp3]
    have hr' : (2 : ℕ) ^ n % 27 ∈ [14, 17, 23, 26] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      omega
    exact h2 m _ L hm hr' hL (by simpa only [hp, ← Nat.mul_assoc] using hEq)

end OMA.R_oeis_a351927_R1_H2_R1
