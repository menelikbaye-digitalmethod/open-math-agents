import OMAStatements.S_oeis_a307985

/-! Barker's conjectures for OEIS A307985, via the closed form noted in the entry (Jianing Song): for a triangle
a ≤ b ≤ c with c < a + b and perimeter n one has 2b < n < 4b, so b ∣ n forces n = 3b; then c = 2b - a, and the
triangle inequality is b < 2a. Hence a(n) = (n/3 + 1)/2 if 3 ∣ n and 0 otherwise, which satisfies the
recurrence; the g.f. follows coefficientwise (its denominator is 1 - x^3 - x^6 + x^9). -/

namespace OMA.P_oeis_a307985

open OMA.S_oeis_a307985 PowerSeries

lemma mem_iff (n x b c : ℕ) :
    ((x, b, c) ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun t : ℕ × ℕ × ℕ =>
      t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n ∧ t.2.2 < t.1 + t.2.1 ∧ t.2.1 ∣ n)) ↔
    (n % 3 = 0 ∧ b = n / 3 ∧ b / 2 < x ∧ x ≤ b ∧ c = 2 * b - x) := by
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hx1, hx2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩, h1, h2, h3, h4, h5⟩
    obtain ⟨q, hq⟩ := h5
    have l1 : b * 2 < b * q := by rw [← hq]; omega
    have l2 : b * q < b * 4 := by rw [← hq]; omega
    have q2 := Nat.lt_of_mul_lt_mul_left l1
    have q4 := Nat.lt_of_mul_lt_mul_left l2
    obtain rfl : q = 3 := by omega
    omega
  · rintro ⟨h1, rfl, h3, h4, rfl⟩
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, by omega, by omega,
      by omega, ⟨3, by omega⟩⟩

lemma closed (n : ℕ) : a n = if n % 3 = 0 then (n / 3 + 1) / 2 else 0 := by
  unfold a
  split_ifs with h
  · have e : (Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun t : ℕ × ℕ × ℕ =>
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n ∧ t.2.2 < t.1 + t.2.1 ∧ t.2.1 ∣ n) =
        (Finset.Ioc (n / 3 / 2) (n / 3)).map
          ⟨fun x => (x, n / 3, 2 * (n / 3) - x), fun x y hxy => by simpa using congrArg Prod.fst hxy⟩ := by
      ext ⟨x, b, c⟩
      rw [mem_iff]
      simp only [Finset.mem_map, Finset.mem_Ioc]
      constructor
      · rintro ⟨-, rfl, h3, h4, rfl⟩
        exact ⟨x, ⟨h3, h4⟩, rfl⟩
      · rintro ⟨y, ⟨h3, h4⟩, heq⟩
        have e : (y, n / 3, 2 * (n / 3) - y) = (x, b, c) := heq
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact ⟨h, rfl, h3, h4, rfl⟩
    rw [e, Finset.card_map, Nat.card_Ioc]
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨x, b, c⟩ hm hp
    have := (mem_iff n x b c).mp (Finset.mem_filter.mpr ⟨hm, hp⟩)
    exact h this.1

lemma rec_nat (n : ℕ) (hn : 9 < n) : a n + a (n - 9) = a (n - 3) + a (n - 6) := by
  rw [closed, closed, closed, closed]
  split_ifs <;> omega

lemma rec_int (n : ℕ) (hn : 9 < n) : (a n : ℤ) = a (n - 3) + a (n - 6) - a (n - 9) := by
  have := rec_nat n hn
  omega

lemma gf_eq : PowerSeries.mk (fun n => (a n : ℚ)) =
    X ^ 3 * ((1 - X) ^ 2 * (1 + X) * (1 - X + X ^ 2) * (1 + X + X ^ 2) ^ 2)⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  set F' := PowerSeries.mk (fun n => (a n : ℚ))
  have e1 : F' * ((1 - X) ^ 2 * (1 + X) * (1 - X + X ^ 2) * (1 + X + X ^ 2) ^ 2) =
      F' - X ^ 3 * F' - X ^ 6 * F' + X ^ 9 * F' := by ring
  rw [e1]
  ext n
  simp only [F', map_sub, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow]
  by_cases hn : n ≤ 9
  · interval_cases n <;> norm_num [closed]
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 10 := ⟨n - 10, by omega⟩
    have h := rec_int (j + 10) (by omega)
    rw [show j + 10 - 3 = j + 7 by omega, show j + 10 - 6 = j + 4 by omega, show j + 10 - 9 = j + 1 by omega] at h
    have q : (a (j + 10) : ℚ) = a (j + 7) + a (j + 4) - a (j + 1) := by exact_mod_cast h
    simp
    linear_combination q

theorem main_proof :
    PowerSeries.mk (fun n => (a n : ℚ)) =
      X ^ 3 * ((1 - X) ^ 2 * (1 + X) * (1 - X + X ^ 2) * (1 + X + X ^ 2) ^ 2)⁻¹ ∧
    (∀ n : ℕ, 9 < n → (a n : ℤ) = a (n - 3) + a (n - 6) - a (n - 9)) :=
  ⟨gf_eq, rec_int⟩

end OMA.P_oeis_a307985

theorem OMA.solution : type_of% @OMA.S_oeis_a307985.main :=
  OMA.P_oeis_a307985.main_proof
