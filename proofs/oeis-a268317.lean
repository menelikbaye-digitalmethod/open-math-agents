import OMAStatements.S_oeis_a268317

namespace OMA.P268317
open OMA.S_oeis_a268317 Finset

lemma onDiag_iff (n i j : ℕ) (hW : 0 < Nat.fib n) :
    OnDiagonal n i j ↔ j * Nat.fib n < Nat.fib (n + 1) * (i + 1) ∧
      Nat.fib (n + 1) * i < (j + 1) * Nat.fib n := by
  have hH : 0 < Nat.fib (n + 1) := Nat.fib_pos.mpr (Nat.succ_pos n)
  unfold OnDiagonal
  set W := Nat.fib n with hWdef
  set H := Nat.fib (n + 1) with hHdef
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  constructor
  · rintro ⟨x, y, h1, h2, h3, h4, h5⟩
    constructor
    · have : ((j * W : ℕ) : ℝ) < ((H * (i + 1) : ℕ) : ℝ) := by
        push_cast
        nlinarith
      exact_mod_cast this
    · have : ((H * i : ℕ) : ℝ) < (((j + 1) * W : ℕ) : ℝ) := by
        push_cast
        nlinarith
      exact_mod_cast this
  · rintro ⟨h1, h2⟩
    set m := max (j * W) (H * i) with hm
    have hm1 : m < W * (j + 1) := by
      rcases le_total (j * W) (H * i) with h | h
      · rw [hm, max_eq_right h]; linarith
      · rw [hm, max_eq_left h]; nlinarith
    have hm2 : m < H * (i + 1) := by
      rcases le_total (j * W) (H * i) with h | h
      · rw [hm, max_eq_right h]; nlinarith
      · rw [hm, max_eq_left h]; linarith
    have hj : j * W ≤ m := le_max_left _ _
    have hi : H * i ≤ m := le_max_right _ _
    have hm1' : ((m : ℝ) + 1) ≤ (W : ℝ) * (j + 1) := by exact_mod_cast hm1
    have hm2' : ((m : ℝ) + 1) ≤ (H : ℝ) * (i + 1) := by exact_mod_cast hm2
    have hj' : (j : ℝ) * W ≤ m := by exact_mod_cast hj
    have hi' : (H : ℝ) * i ≤ m := by exact_mod_cast hi
    refine ⟨((m : ℝ) + 1 / 2) / H, ((m : ℝ) + 1 / 2) / W, ?_, ?_, ?_, ?_, ?_⟩
    · rw [lt_div_iff₀ hHr]; linarith
    · rw [div_lt_iff₀ hHr]; linarith
    · rw [lt_div_iff₀ hWr]; linarith
    · rw [div_lt_iff₀ hWr]; linarith
    · field_simp

lemma col_count (W H i : ℕ) (hW : 0 < W) (hi : i + 1 ≤ W) :
    ((range H).filter (fun j => j * W < H * (i + 1) ∧ H * i < (j + 1) * W)).card =
      (H * (i + 1) + W - 1) / W - H * i / W := by
  have : (range H).filter (fun j => j * W < H * (i + 1) ∧ H * i < (j + 1) * W) =
      Ico (H * i / W) ((H * (i + 1) + W - 1) / W) := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    have e1 : H * i / W ≤ j ↔ H * i < (j + 1) * W := by
      rw [← Nat.div_lt_iff_lt_mul hW]; omega
    have e2 : j < (H * (i + 1) + W - 1) / W ↔ j * W < H * (i + 1) := by
      rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hW, add_mul, one_mul]; omega
    have e3 : (H * (i + 1) + W - 1) / W ≤ H := by
      rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hW]
      have : H * (i + 1) ≤ H * W := Nat.mul_le_mul_left _ hi
      rw [Nat.succ_mul]; omega
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨e1.mpr h2, e2.mpr h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, e2.mp h2, e1.mp h1⟩
  rw [this, Nat.card_Ico]

lemma ceil_eq (a W : ℕ) (hW : 0 < W) (h : a % W ≠ 0) : (a + W - 1) / W = a / W + 1 := by
  apply Nat.div_eq_of_lt_le
  · have := Nat.div_add_mod a W
    rw [add_mul, one_mul, mul_comm]; omega
  · have := Nat.div_add_mod a W
    have := Nat.mod_lt a hW
    rw [add_mul, add_mul, one_mul, mul_comm]; omega

lemma col_sum (W H : ℕ) (hW : 0 < W) (hc : Nat.Coprime W H) :
    ∀ m, 1 ≤ m → m ≤ W →
      ∑ i ∈ range m, ((H * (i + 1) + W - 1) / W - H * i / W) = (H * m + W - 1) / W + m - 1 := by
  intro m hm1 hmW
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; simp
    · rw [sum_range_succ, ih hpos (by omega)]
      have hnd : (H * m) % W ≠ 0 := by
        intro h
        have hd : W ∣ H * m := Nat.dvd_of_mod_eq_zero h
        have : W ∣ m := hc.dvd_of_dvd_mul_left hd
        have := Nat.le_of_dvd hpos this
        omega
      have e := ceil_eq _ _ hW hnd
      have hle : H * m / W ≤ (H * (m + 1) + W - 1) / W := by
        apply Nat.div_le_div_right
        have : H * m ≤ H * (m + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      generalize (H * m + W - 1) / W = A at *
      generalize (H * (m + 1) + W - 1) / W = B at *
      generalize H * m / W = C at *
      omega

lemma total (n : ℕ) :
    ∑ i ∈ range (Nat.fib n), ∑ j ∈ range (Nat.fib (n + 1)), cell n i j = Nat.fib (n + 2) - 1 := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp
  have hW : 0 < Nat.fib n := Nat.fib_pos.mpr hn
  have hc : Nat.Coprime (Nat.fib n) (Nat.fib (n + 1)) := Nat.fib_coprime_fib_succ n
  have hcol : ∀ i ∈ range (Nat.fib n), ∑ j ∈ range (Nat.fib (n + 1)), cell n i j =
      (Nat.fib (n + 1) * (i + 1) + Nat.fib n - 1) / Nat.fib n - Nat.fib (n + 1) * i / Nat.fib n := by
    intro i hi
    rw [mem_range] at hi
    rw [← col_count _ _ _ hW hi, card_filter]
    apply sum_congr rfl
    intro j _
    unfold cell
    classical
    by_cases h : OnDiagonal n i j
    · rw [if_pos h, if_pos ((onDiag_iff n i j hW).mp h)]
    · rw [if_neg h, if_neg (fun h' => h ((onDiag_iff n i j hW).mpr h'))]
  rw [sum_congr rfl hcol, col_sum _ _ hW hc _ hW le_rfl, Nat.fib_add_two]
  have : (Nat.fib (n + 1) * Nat.fib n + Nat.fib n - 1) / Nat.fib n = Nat.fib (n + 1) := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [add_mul, one_mul]; omega
  rw [this]; omega

lemma sum_Icc_shift (N : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Icc 1 N, f (k - 1) = ∑ k ∈ range N, f k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]
    simp

lemma cell_le (n i j : ℕ) : cell n i j ≤ 1 := by
  unfold cell; split_ifs <;> omega

lemma voids_add (n : ℕ) : voids n + (Nat.fib (n + 2) - 1) = Nat.fib n * Nat.fib (n + 1) := by
  rw [← total, voids, ← sum_add_distrib]
  rw [show Nat.fib n * Nat.fib (n + 1) = ∑ i ∈ range (Nat.fib n), Nat.fib (n + 1) by simp]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  rw [sum_congr rfl (fun j _ => show 1 - cell n i j + cell n i j = 1 by
    have := cell_le n i j; omega)]
  simp

end OMA.P268317

open OMA.S_oeis_a268317 in
theorem OMA.solution : type_of% @OMA.S_oeis_a268317.main := by
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩
  · unfold T A000071
    rw [OMA.P268317.sum_Icc_shift _ (fun k => ∑ j ∈ Finset.range (Nat.fib (n + 1)), cell n k j)]
    exact OMA.P268317.total n
  · unfold R A000071
    rw [OMA.P268317.sum_Icc_shift _ (fun k => ∑ i ∈ Finset.range (Nat.fib n), cell n i k),
      Finset.sum_comm]
    exact OMA.P268317.total n
  · unfold A191797
    have h1 := OMA.P268317.voids_add n
    have h2 := OMA.P268317.voids_add (n + 1)
    have p1 : 1 ≤ Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega)
    have p2 : 1 ≤ Nat.fib (n + 3) := Nat.fib_pos.mpr (by omega)
    have q1 : ((voids n : ℕ) : ℚ) + (Nat.fib (n + 2) : ℚ) - 1 =
        (Nat.fib n : ℚ) * Nat.fib (n + 1) := by
      have := congrArg (fun x : ℕ => (x : ℚ)) h1
      push_cast [Nat.cast_sub p1] at this
      linarith
    have q2 : ((voids (n + 1) : ℕ) : ℚ) + (Nat.fib (n + 3) : ℚ) - 1 =
        (Nat.fib (n + 1) : ℚ) * Nat.fib (n + 2) := by
      have := congrArg (fun x : ℕ => (x : ℚ)) h2
      push_cast [Nat.cast_sub p2] at this
      linarith
    rw [Nat.cast_choose_two]
    have f2 : (Nat.fib (n + 2) : ℚ) = Nat.fib n + Nat.fib (n + 1) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have f3 : (Nat.fib (n + 3) : ℚ) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
      rw [show n + 3 = (n + 1) + 2 by ring, Nat.fib_add_two]; push_cast; ring
    rw [f3, f2] at q2
    rw [f2] at q1
    linear_combination q2 / 2 - q1 / 2

-- The statement statements/oeis-a268317.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
