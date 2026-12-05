import OMAStatements.S_mse_4075523

-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_mse_4075523

def q : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | k + 2 => 2 * q (k + 1) + q k

noncomputable def b (x : ℝ) : ℕ → ℝ
  | 0 => x
  | j + 1 => 2 + 1 / b x j

lemma Q : ∀ j, 0 < q (j + 2)
  | 0 => one_pos
  | j + 1 => Nat.add_pos_left (Nat.mul_pos two_pos (Q j)) _

lemma B {x} (h : 2 < x) : ∀ j, 2 < b x j
  | 0 => h
  | j + 1 => by have := B h j; simp [b]; linarith

lemma F {y : ℝ} (h : 2 < y) : ⌊2 + 1 / y⌋ = 2 := by
  simp [Int.floor_eq_zero_iff]
  exact ⟨by linarith, inv_lt_one_of_one_lt₀ (by linarith)⟩

lemma L {x} (h : 2 < x) : ∀ j, b x j * (q (j + 1) * x + (q (j + 2) - 2 * q (j + 1))) = q (j + 2) * x + q (j + 1)
  | 0 => by simp [b, q]
  | j + 1 => by
    have := B h j
    have i := L h j
    push_cast [b, q] at i ⊢
    field_simp
    linear_combination -i

theorem OMA.solution : type_of% @OMA.S_mse_4075523.main := by
  rintro (_ | j) h
  · cases h
  have Q := Q j
  have M : q (j + 2) = 2 * q (j + 1) + q j := rfl
  obtain ⟨a, c⟩ : ∃ a, a = q (j + 2) + 1 := ⟨_, rfl⟩
  have u : a ^ 2 < a ^ 2 + 2 * q (j + 1) + 1 := by omega
  have v : a ^ 2 + 2 * q (j + 1) + 1 < (a + 1) ^ 2 := by nlinarith
  refine ⟨a ^ 2 + 2 * q (j + 1) + 1, fun ⟨r, e⟩ => Nat.not_exists_sq' u v ⟨r, e ▸ sq r⟩, ?_⟩
  generalize g : √_ = s
  have t : a < s := g ▸ (Real.lt_sqrt (by positivity)).2 (mod_cast u)
  have w : s ^ 2 = a ^ 2 + 2 * q (j + 1) + 1 := by
    rw [← g, Real.sq_sqrt (by positivity)]; simp
  have R : (0 : ℝ) < q (j + 2) := mod_cast Q
  have d : (a : ℝ) = q (j + 2) + 1 := mod_cast c
  have x : 2 < s + a := by linarith
  have N : 0 < q (j + 2) * (s + a) + (q (j + 1) : ℝ) := by positivity
  have E : b (s + a) j * (s - a) = 1 := mul_right_cancel₀ N.ne' (by
    linear_combination b (s + a) j * (q (j + 2) * w - 2 * q (j + 1) * d) + L x j)
  have T : ⌊s⌋ = a := Int.floor_eq_iff.2
    ⟨mod_cast t.le, g ▸ (Real.sqrt_lt' (by positivity)).2 (mod_cast v)⟩
  have C : ∀ r i, r + i = j → cfTail s (r + 1) = b (s + a) i := by
    intro r
    induction r with
    | zero =>
      rintro i rfl
      simpa [cfTail, T] using (eq_one_div_of_mul_eq_one_left E).symm
    | succ r I =>
      intro i _
      rw [cfTail, I (i + 1) (by omega), b, F (B x i)]
      simp
  constructor
  · rintro (_ | m) h
    · cases h
    rw [add_comm (m + 1)]
    exact congrArg Int.floor (Nat.rec (by rw [cfTail, C j 0 rfl]; simp [cfTail, b])
      (fun m i => congrArg (fun y : ℝ => 1 / (y - ⌊y⌋)) i) m)
  · rintro (_ | e) h k
    · cases h
    refine ⟨j - e - 1 + 1, by omega, ?_⟩
    simp only [cfCoeff, show j - e - 1 + 1 + (e + 1) = j + 1 by omega, C j 0 rfl,
      C (j - e - 1) (e + 1) (by omega), b, F (B x e), Int.floor_add_natCast, T]
    omega
