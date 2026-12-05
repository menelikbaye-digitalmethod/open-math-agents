import OMAStatements.S_oeis_a087677

-- An orbit missing every integer has rounding errors 1 or 2 after scaling by 3.
-- Nested intervals then trap one geometric progression just below integers at
-- every exponent. The two escape statements concern the multipliers 3q+1
-- and 3q+2, with no recurrence or rounding operations in either statement.
namespace OMA.R_oeis_a087677_R2

def H1 : Prop := ∀ n : ℕ, 7 ≤ n → n % 3 = 1 → ∀ C : ℝ,
  1 ≤ ((n : ℝ) - 3) * (1 - C) → ((n : ℝ) - 3) * (1 - C) ≤ 2 →
  ∃ k : ℕ, ∀ j : ℕ,
    ((n : ℝ) - 3) * ((j : ℝ) - C * ((n : ℝ) / 3) ^ k) < 1 ∨
    2 < ((n : ℝ) - 3) * ((j : ℝ) - C * ((n : ℝ) / 3) ^ k)

def H2 : Prop := ∀ n : ℕ, 7 ≤ n → n % 3 = 2 → ∀ C : ℝ,
  1 ≤ ((n : ℝ) - 3) * (1 - C) → ((n : ℝ) - 3) * (1 - C) ≤ 2 →
  ∃ k : ℕ, ∀ j : ℕ,
    ((n : ℝ) - 3) * ((j : ℝ) - C * ((n : ℝ) / 3) ^ k) < 1 ∨
    2 < ((n : ℝ) - 3) * ((j : ℝ) - C * ((n : ℝ) / 3) ^ k)

-- Orbit formula and denominator calculation adapted from @PieLord757 in R1.
theorem orbit_eq (n m : ℕ) :
    (fun x : ℚ => ((n : ℚ) / 3) * ⌊x⌋)^[m] ((n : ℚ) / 3) =
      ((n * (fun x : ℕ => n * x / 3)^[m] 1 : ℕ) : ℚ) / 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    have hf : ⌊((n * (fun x : ℕ => n * x / 3)^[m] 1 : ℕ) : ℚ) / 3⌋ =
        (((n * (fun x : ℕ => n * x / 3)^[m] 1) / 3 : ℕ) : ℤ) := by
      rw [show ((3 : ℚ)) = ((3 : ℕ) : ℚ) by norm_num, Rat.floor_natCast_div_natCast]
      push_cast
      rfl
    rw [hf]
    simp only [Int.cast_natCast, Nat.cast_mul]
    ring

theorem den_one (k : ℕ) (h : 3 ∣ k) : ((k : ℚ) / 3).den = 1 := by
  obtain ⟨j, rfl⟩ := h
  rw [show ((3 * j : ℕ) : ℚ) / 3 = ((j : ℕ) : ℚ) by push_cast; ring]
  exact Rat.den_natCast j

lemma bounds_of_no_hit (n : ℕ)
    (h : ¬ ∃ m : ℕ, ((OMA.S_oeis_a087677.g ((n : ℚ) / 3))^[m] ((n : ℚ) / 3)).den = 1)
    (k : ℕ) :
    3 * (fun x : ℕ => n * x / 3)^[k + 1] 1 + 1 ≤ n * (fun x : ℕ => n * x / 3)^[k] 1 ∧
    n * (fun x : ℕ => n * x / 3)^[k] 1 ≤ 3 * (fun x : ℕ => n * x / 3)^[k + 1] 1 + 2 := by
  have hd : ¬ 3 ∣ n * (fun x : ℕ => n * x / 3)^[k] 1 := by
    intro hd
    apply h
    refine ⟨k, ?_⟩
    unfold OMA.S_oeis_a087677.g
    rw [orbit_eq]
    exact den_one _ hd
  rw [Function.iterate_succ_apply']
  omega

-- The endpoints bracket the same real number at every time.
lemma shadow (n : ℕ) (hn : 7 ≤ n) (e : ℕ → ℕ)
    (h : ∀ k, 3 * e (k + 1) + 1 ≤ n * e k ∧ n * e k ≤ 3 * e (k + 1) + 2) :
    ∃ C : ℝ, ∀ k : ℕ,
      1 ≤ ((n : ℝ) - 3) * ((e k : ℝ) - C * ((n : ℝ) / 3)^k) ∧
      ((n : ℝ) - 3) * ((e k : ℝ) - C * ((n : ℝ) / 3)^k) ≤ 2 := by
  let a : ℝ := n / 3
  let d : ℝ := n - 3
  have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := by dsimp [a]; linarith
  have hd : 0 < d := by dsimp [d]; linarith
  let L (k : ℕ) := (d * (e k : ℝ) - 2) / a^k
  let U (k : ℕ) := (d * (e k : ℝ) - 1) / a^k
  have hL : Monotone L := by
    apply monotone_nat_of_le_succ
    intro k
    dsimp only [L]
    rw [pow_succ, div_mul_eq_div_div_swap]
    apply (div_le_div_iff_of_pos_right (pow_pos ha k)).2
    apply (le_div_iff₀ ha).2
    have hu : (n : ℝ) * e k ≤ 3 * e (k+1) + 2 := by exact_mod_cast (h k).2
    have hh := mul_le_mul_of_nonneg_left hu hd.le
    dsimp only [a, d] at hh ⊢
    nlinarith only [hh]
  have hU : Antitone U := by
    apply antitone_nat_of_succ_le
    intro k
    dsimp only [U]
    rw [pow_succ, div_mul_eq_div_div_swap]
    apply (div_le_div_iff_of_pos_right (pow_pos ha k)).2
    apply (div_le_iff₀ ha).2
    have hl : 3 * (e (k+1) : ℝ) + 1 ≤ n * (e k : ℝ) := by exact_mod_cast (h k).1
    have hh := mul_le_mul_of_nonneg_left hl hd.le
    dsimp only [a, d] at hh ⊢
    nlinarith only [hh]
  have hLU (k : ℕ) : L k ≤ U k := by
    apply (div_le_div_iff_of_pos_right (pow_pos ha k)).2
    linarith
  have cross (i k : ℕ) : L i ≤ U k := by
    exact (hL (le_max_left i k)).trans ((hLU _).trans (hU (le_max_right i k)))
  let s := sSup (Set.range L)
  have lower (k : ℕ) : L k ≤ s :=
    le_csSup ⟨U 0, Set.forall_mem_range.2 (fun i => cross i 0)⟩ (Set.mem_range_self k)
  have upper (k : ℕ) : s ≤ U k :=
    csSup_le (Set.range_nonempty _) (Set.forall_mem_range.2 (fun i => cross i k))
  refine ⟨s / d, fun k => ?_⟩
  have l := (div_le_iff₀ (pow_pos ha k)).1 (lower k)
  have u := (le_div_iff₀ (pow_pos ha k)).1 (upper k)
  change 1 ≤ d * ((e k : ℝ) - (s / d) * a ^ k) ∧
      d * ((e k : ℝ) - (s / d) * a ^ k) ≤ 2
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ s hd.ne']
  constructor <;> linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087677.main := by
  intro pos neg n hn
  by_contra miss
  let e (k : ℕ) := (fun x : ℕ => n * x / 3)^[k] 1
  have h0 : e 0 = 1 := rfl
  have step := bounds_of_no_hit n miss
  have hnd : ¬ 3 ∣ n := by
    intro h
    exact miss ⟨0, by simpa using den_one n h⟩
  have hn7 : 7 ≤ n := by omega
  obtain ⟨C, band⟩ := shadow n hn7 e step
  have init := band 0
  simp only [h0, Nat.cast_one, pow_zero, mul_one] at init
  have choice : n % 3 = 1 ∨ n % 3 = 2 := by omega
  obtain ⟨k, escape⟩ := choice.elim
    (fun h => pos n hn7 h C init.1 init.2)
    (fun h => neg n hn7 h C init.1 init.2)
  rcases escape (e k) with h | h
  · exact (not_lt_of_ge (band k).1) h
  · exact (not_lt_of_ge (band k).2) h

end OMA.R_oeis_a087677_R2
