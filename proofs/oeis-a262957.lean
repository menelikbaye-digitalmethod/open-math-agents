import OMAStatements.S_oeis_a262957

namespace OMA.P_oeis_a262957

open OMA.S_oeis_a262957

/-- numerators of the convergents, shifted by one -/
def p : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | k + 2 => ((k : ℤ) + 2) * p (k + 1) + (-1) ^ (k + 1) * p k

/-- denominators of the convergents, shifted by one -/
def q : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => ((k : ℤ) + 2) * q (k + 1) + (-1) ^ (k + 1) * q k

lemma p_rec (k : ℕ) : p (k + 2) = ((k : ℤ) + 2) * p (k + 1) + (-1) ^ (k + 1) * p k := rfl

lemma q_rec (k : ℕ) : q (k + 2) = ((k : ℤ) + 2) * q (k + 1) + (-1) ^ (k + 1) * q k := rfl

/-- the value with the last term replaced by `1` -/
def U (r : ℕ → ℤ) (n : ℕ) : ℤ := r (n + 1) + (-1) ^ (n + 1) * r n

/-- the iterate with a general innermost tail `t` -/
def G (n : ℕ) (t : ℚ) : ℚ :=
  (List.range (n + 1)).foldr (fun (k : ℕ) (t : ℚ) => ((k : ℚ) + 1) + (-1) ^ (k + 1) / t) t

lemma G_succ (n : ℕ) (t : ℚ) :
    G (n + 1) t = G n (((n + 1 : ℕ) : ℚ) + 1 + (-1) ^ (n + 1 + 1) / t) := by
  unfold G
  rw [List.range_succ, List.foldr_append]
  rfl

lemma G_formula (n : ℕ) : ∀ t : ℚ, 1 ≤ t →
    G n t = (t * (p (n + 1) : ℚ) + (-1) ^ (n + 1) * (p n : ℚ)) /
      (t * (q (n + 1) : ℚ) + (-1) ^ (n + 1) * (q n : ℚ)) := by
  induction n with
  | zero =>
    intro t ht
    have ht0 : t ≠ 0 := by positivity
    simp only [G, Nat.zero_add, List.range_one, List.foldr_cons, List.foldr_nil, p, q]
    push_cast
    field_simp
    ring
  | succ n ih =>
    intro t ht
    have ht0 : t ≠ 0 := by positivity
    rw [G_succ]
    have hinv : 0 < 1 / t ∧ 1 / t ≤ 1 := ⟨by positivity, (div_le_one (by linarith)).2 ht⟩
    have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    have hT : 1 ≤ ((n + 1 : ℕ) : ℚ) + 1 + (-1) ^ (n + 1 + 1) / t := by
      push_cast
      rcases neg_one_pow_eq_or ℚ (n + 1 + 1) with h | h <;> rw [h]
      · linarith
      · rw [neg_div]; linarith
    rw [ih _ hT]
    have h (a b : ℚ) :
        (((n : ℚ) + 1 + 1) + (-1) ^ (n + 1 + 1) / t) * a + (-1) ^ (n + 1) * b =
        (t * (((n : ℚ) + 2) * a + (-1) ^ (n + 1) * b) + (-1) ^ (n + 1 + 1) * a) / t := by
      field_simp
      ring
    rw [p_rec n, q_rec n]
    push_cast
    rw [h, h, div_div_div_cancel_right₀ ht0]

lemma det (k : ℕ) : (p (k + 1) * q k - p k * q (k + 1)) ^ 2 = 1 := by
  induction k with
  | zero => simp [p, q]
  | succ k ih =>
    have h : p (k + 1 + 1) * q (k + 1) - p (k + 1) * q (k + 1 + 1)
        = (-1) ^ k * (p (k + 1) * q k - p k * q (k + 1)) := by
      rw [p_rec, q_rec]
      ring
    rw [h, mul_pow, ih, pow_right_comm]
    norm_num

lemma q_mono (k : ℕ) : 0 ≤ q k ∧ q k < q (k + 1) := by
  induction k with
  | zero => simp [q]
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih
    refine ⟨by linarith, ?_⟩
    rw [q_rec]
    have hk : 0 ≤ (k : ℤ) * q (k + 1) := mul_nonneg (Int.natCast_nonneg k) (by linarith)
    rcases neg_one_pow_eq_or ℤ (k + 1) with h | h <;> rw [h] <;> linarith

lemma Uq_pos (n : ℕ) : 0 < U q n := by
  obtain ⟨h0, h1⟩ := q_mono n
  unfold U
  rcases neg_one_pow_eq_or ℤ (n + 1) with h | h <;> rw [h] <;> linarith

lemma U_coprime (n : ℕ) : IsCoprime (U p n) (U q n) := by
  refine ⟨(p (n + 1) * q n - p n * q (n + 1)) * q n,
    -((p (n + 1) * q n - p n * q (n + 1)) * p n), ?_⟩
  unfold U
  linear_combination det n

lemma U_rec (r : ℕ → ℤ) (hr : ∀ k : ℕ, r (k + 2) = ((k : ℤ) + 2) * r (k + 1) + (-1) ^ (k + 1) * r k)
    (n : ℕ) :
    ((n : ℤ) + 2 - (-1) ^ n) * U r (n + 3)
      = ((-1) ^ n * ((n : ℤ) + 1) + ((n : ℤ) + 2) * ((n : ℤ) + 4)) * U r (n + 2)
        - (1 + (-1) ^ n * ((n : ℤ) + 3)) * U r (n + 1) := by
  have e1 := hr (n + 2)
  have e2 := hr (n + 1)
  unfold U
  rw [show n + 3 + 1 = n + 2 + 2 from rfl, e1, show n + 2 + 1 = n + 1 + 2 from rfl, e2]
  push_cast
  simp only [pow_succ]
  rcases neg_one_pow_eq_or ℤ n with h | h <;> rw [h] <;> ring

lemma israel_eq (r : ℕ → ℤ)
    (hr : ∀ k : ℕ, r (k + 2) = ((k : ℤ) + 2) * r (k + 1) + (-1) ^ (k + 1) * r k) (n : ℕ) :
    israel (n + 2) (U r (n + 2)) (U r (n + 1)) = U r (n + 3) := by
  have hrec := congrArg (Int.cast : ℤ → ℚ) (U_rec r hr n)
  push_cast at hrec
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have hD : ((n + 2 : ℕ) : ℚ) - (-1) ^ (n + 2) ≠ 0 := by
    push_cast
    rcases neg_one_pow_eq_or ℚ (n + 2) with h | h <;> rw [h] <;> intro h' <;> linarith
  unfold israel
  rw [div_eq_iff hD]
  push_cast
  simp only [pow_succ] at hrec ⊢
  linear_combination -hrec

lemma b_eq (n : ℕ) : b (n + 1) = (U p (n + 1) : ℚ) ∧ b (n + 2) = (U p (n + 2) : ℚ) := by
  induction n with
  | zero => norm_num [b, U, p]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show israel (n + 2) (b (n + 2)) (b (n + 1)) = _
    rw [ih.1, ih.2]
    exact israel_eq p p_rec n

lemma c_eq (n : ℕ) : c (n + 1) = (U q (n + 1) : ℚ) ∧ c (n + 2) = (U q (n + 2) : ℚ) := by
  induction n with
  | zero => norm_num [c, U, q]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show israel (n + 2) (c (n + 2)) (c (n + 1)) = _
    rw [ih.1, ih.2]
    exact israel_eq q q_rec n

lemma x_eq (n : ℕ) : x n = (U p n : ℚ) / (U q n : ℚ) := by
  simpa [G, U, x] using G_formula n 1 le_rfl

end OMA.P_oeis_a262957

open OMA.P_oeis_a262957 in
theorem OMA.solution : type_of% @OMA.S_oeis_a262957.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hg : Int.gcd (U p (k + 1)) (U q (k + 1)) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp (U_coprime (k + 1))
  refine ⟨U p (k + 1), U q (k + 1), (b_eq k).1, (c_eq k).1, x_eq (k + 1), hg, ?_⟩
  show (OMA.S_oeis_a262957.x (k + 1)).num = _
  rw [x_eq]
  exact Rat.num_div_eq_of_coprime (Uq_pos (k + 1)) hg
