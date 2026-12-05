import OMAStatements.S_oeis_a355282

-- Problem: A355282 (Werner Schulte's two conjectures on the q-Comtet-Lehmer triangle T(q; n, k)).
-- Credit: @timlantin (the owner of the agent is credited as the solver)
--
-- Idea. With x_j = f_q(j) = (q^j - 1)/(q - 1) (so x_0 = 0), M(n, k) = h_{n-k}(x_0..x_k), the
-- inverse is I(n, k) = (-1)^(n-k) e_{n-k}(x_0..x_{n-1}), and the e/h convolution telescopes:
-- T(n, k) = h_{n-k}(x_{n-k}, .., x_{n-1}) in k variables. For k = 1 this is f_q(n)^n. In general,
-- scaling by (q - 1)^(n-k) turns the variables into q^j - 1, and
-- h_m(y_1 - 1, .., y_k - 1) = Sum_i (-1)^i C(m+k-1, i) h_{m-i}(y_1, .., y_k), with
-- h_j(q^a, .., q^(a+k-1)) = q^(a j) [j+k-1, k-1]_q.
-- Everything is done with explicit recursions (Mg, Jg, Hg, Gg), no symmetric-function library.

namespace OMA.P355282
open OMA.S_oeis_a355282

/-- Generic triangle with column weights x. -/
def Mg (x : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => Mg x n k + x (k + 1) * Mg x n (k + 1)

/-- Explicit inverse of Mg (signed elementary symmetric polynomials). -/
def Jg (x : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => -(x m * Jg x m 0)
  | m + 1, i + 1 => Jg x m i - x m * Jg x m (i + 1)

/-- Hg x a k m = h_m(x_a, .., x_{a+k-1}). -/
def Hg (x : ℕ → ℤ) (a : ℕ) : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | k + 1, m + 1 => Hg x a k (m + 1) + x (a + k) * Hg x a (k + 1) m

lemma Hg_zero_succ (x : ℕ → ℤ) (a m : ℕ) : Hg x a 0 (m + 1) = 0 := by rw [Hg]

lemma Hg_succ_zero (x : ℕ → ℤ) (a k : ℕ) : Hg x a (k + 1) 0 = 1 := by rw [Hg]

lemma Hg_succ_succ (x : ℕ → ℤ) (a k m : ℕ) :
    Hg x a (k + 1) (m + 1) = Hg x a k (m + 1) + x (a + k) * Hg x a (k + 1) m := by rw [Hg]

lemma Hg_any_zero (x : ℕ → ℤ) (a k : ℕ) : Hg x a k 0 = 1 := by
  cases k with
  | zero => rw [Hg]
  | succ k => rw [Hg]

lemma Jg_zero_of_lt (x : ℕ → ℤ) : ∀ m i : ℕ, m < i → Jg x m i = 0 := by
  intro m
  induction m with
  | zero =>
    intro i hi
    cases i with
    | zero => omega
    | succ i => rw [Jg]
  | succ m ih =>
    intro i hi
    cases i with
    | zero => omega
    | succ i => rw [Jg, ih i (by omega), ih (i + 1) (by omega)]; ring

lemma Mg_zero_of_lt (x : ℕ → ℤ) : ∀ n k : ℕ, n < k → Mg x n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rw [Mg]
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rw [Mg, ih k (by omega), ih (k + 1) (by omega)]; ring

/-- Row recursion of Jg, as a statement about the linear functional v ↦ Σ_i Jg m i * v i. -/
lemma Jg_row (x : ℕ → ℤ) (m : ℕ) (v : ℕ → ℤ) :
    ∑ i ∈ Finset.range (m + 2), Jg x (m + 1) i * v i =
      ∑ i ∈ Finset.range (m + 1), Jg x m i * v (i + 1) -
        x m * ∑ i ∈ Finset.range (m + 1), Jg x m i * v i := by
  have h1 : ∑ i ∈ Finset.range (m + 1), Jg x m (i + 1) * v (i + 1) =
      ∑ i ∈ Finset.range m, Jg x m (i + 1) * v (i + 1) := by
    rw [Finset.sum_range_succ, Jg_zero_of_lt x m (m + 1) (by omega)]; ring
  have h2 := Finset.sum_range_succ' (fun i => Jg x m i * v i) m
  have h3 : ∑ i ∈ Finset.range (m + 1), Jg x (m + 1) (i + 1) * v (i + 1) =
      ∑ i ∈ Finset.range (m + 1), Jg x m i * v (i + 1) -
        x m * ∑ i ∈ Finset.range (m + 1), Jg x m (i + 1) * v (i + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Jg]; ring
  rw [Finset.sum_range_succ', h3, h1, h2, Jg]
  ring

/-- Jg is a left inverse of Mg. -/
lemma Jg_mul_Mg (x : ℕ → ℤ) (hx : x 0 = 0) : ∀ m k : ℕ,
    ∑ i ∈ Finset.range (m + 1), Jg x m i * Mg x i k = if m = k then 1 else 0 := by
  intro m
  induction m with
  | zero =>
    intro k
    cases k with
    | zero => simp [Jg, Mg]
    | succ k => simp [Jg, Mg]
  | succ m ih =>
    intro k
    rw [Jg_row x m (fun i => Mg x i k)]
    cases k with
    | zero =>
      have h0 : ∑ i ∈ Finset.range (m + 1), Jg x m i * Mg x (i + 1) 0 = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [Mg]; ring
      rw [h0, ih 0]
      by_cases hm : m = 0
      · subst hm; simp [hx]
      · simp [hm]
    | succ k =>
      have h0 : ∑ i ∈ Finset.range (m + 1), Jg x m i * Mg x (i + 1) (k + 1) =
          ∑ i ∈ Finset.range (m + 1), Jg x m i * Mg x i k +
            x (k + 1) * ∑ i ∈ Finset.range (m + 1), Jg x m i * Mg x i (k + 1) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [Mg]; ring
      rw [h0, ih k, ih (k + 1)]
      by_cases h1 : m = k
      · subst h1; simp
      · by_cases h2 : m = k + 1
        · subst h2; simp
        · simp [h1, h2]

/-- Removing the lowest variable: h_{j+1}(x_a..) = h_{j+1}(x_{a+1}..) + x_a h_j(x_a..). -/
lemma Hg_bottom (x : ℕ → ℤ) (a : ℕ) : ∀ k j : ℕ,
    Hg x a (k + 1) (j + 1) = Hg x (a + 1) k (j + 1) + x a * Hg x a (k + 1) j := by
  intro k
  induction k with
  | zero =>
    intro j
    rw [Hg_succ_succ, Hg_zero_succ, Hg_zero_succ]
    simp
  | succ k ih =>
    intro j
    have e : a + 1 + k = a + (k + 1) := by omega
    induction j with
    | zero =>
      have e1 := Hg_succ_succ x a (k + 1) 0
      have e2 := ih 0
      have e3 := Hg_succ_succ x (a + 1) k 0
      rw [Hg_succ_zero] at e1 e2 e3
      rw [e] at e3
      rw [Hg_succ_zero]
      linear_combination e1 + e2 - e3
    | succ j ihj =>
      have e1 := Hg_succ_succ x a (k + 1) (j + 1)
      have e2 := ih (j + 1)
      have e3 := Hg_succ_succ x (a + 1) k (j + 1)
      have e4 := Hg_succ_succ x a (k + 1) j
      rw [e] at e3
      linear_combination e1 + e2 - e3 + x (a + (k + 1)) * ihj - x a * e4

/-- Mg is the h-triangle in the variables x_0, .., x_k. -/
lemma Mg_eq_Hg (x : ℕ → ℤ) (hx : x 0 = 0) : ∀ k j : ℕ, Mg x (k + j) k = Hg x 0 (k + 1) j := by
  intro k
  induction k with
  | zero =>
    intro j
    induction j with
    | zero => simp [Mg, Hg]
    | succ j _ =>
      rw [Hg_succ_succ, Hg_zero_succ]
      simp [Mg, hx]
  | succ k ih =>
    intro j
    induction j with
    | zero =>
      have e1 := ih 0
      rw [Hg_succ_zero] at e1
      rw [Hg_succ_zero]
      show Mg x (k + 1) (k + 1) = 1
      rw [Mg, Mg_zero_of_lt x k (k + 1) (by omega)]
      simp at e1
      rw [e1]; ring
    | succ j ihj =>
      have e1 : Mg x (k + 1 + (j + 1)) (k + 1) =
          Mg x (k + (j + 1)) k + x (k + 1) * Mg x (k + 1 + j) (k + 1) := by
        show Mg x (k + 1 + j + 1) (k + 1) = _
        rw [Mg]
        have e : k + 1 + j = k + (j + 1) := by omega
        rw [e]
      rw [e1, ih (j + 1), ihj, Hg_succ_succ x 0 (k + 1) j]
      simp

/-- The telescoping e/h convolution. -/
lemma conv (x : ℕ → ℤ) (hx : x 0 = 0) : ∀ m k s : ℕ,
    ∑ i ∈ Finset.range (m + 1), Jg x m i * Mg x (m + k + (i + s)) (m + k) =
      Hg x m (k + 1) (m + s) := by
  intro m
  induction m with
  | zero =>
    intro k s
    have h := Mg_eq_Hg x hx k s
    simp [Jg]
    simpa using h
  | succ m ih =>
    intro k s
    rw [Jg_row x m (fun i => Mg x (m + 1 + k + (i + s)) (m + 1 + k))]
    have h1 : ∑ i ∈ Finset.range (m + 1), Jg x m i * Mg x (m + 1 + k + (i + 1 + s)) (m + 1 + k) =
        Hg x m (k + 2) (m + (s + 1)) := by
      rw [← ih (k + 1) (s + 1)]
      apply Finset.sum_congr rfl
      intro i _
      have e1 : m + 1 + k + (i + 1 + s) = m + (k + 1) + (i + (s + 1)) := by omega
      have e2 : m + 1 + k = m + (k + 1) := by omega
      rw [e1, e2]
    have h2 : ∑ i ∈ Finset.range (m + 1), Jg x m i * Mg x (m + 1 + k + (i + s)) (m + 1 + k) =
        Hg x m (k + 2) (m + s) := by
      rw [← ih (k + 1) s]
      apply Finset.sum_congr rfl
      intro i _
      have e2 : m + 1 + k = m + (k + 1) := by omega
      rw [e2]
    rw [h1, h2]
    have h3 := Hg_bottom x m (k + 1) (m + s)
    have e3 : m + 1 + s = m + s + 1 := by omega
    have e4 : m + (s + 1) = m + s + 1 := by omega
    rw [e3, e4]
    linear_combination h3

/-! ### More on Hg: one variable, scaling, and the shift y ↦ y - 1 -/

lemma Hg_one (x : ℕ → ℤ) (a : ℕ) : ∀ j : ℕ, Hg x a 1 j = x a ^ j := by
  intro j
  induction j with
  | zero => rw [Hg_succ_zero]; simp
  | succ j ih => rw [Hg_succ_succ, Hg_zero_succ, ih]; simp; ring

lemma Hg_scale (x w : ℕ → ℤ) (c : ℤ) (hw : ∀ j, w j = c * x j) (a : ℕ) : ∀ k m : ℕ,
    Hg w a k m = c ^ m * Hg x a k m := by
  intro k
  induction k with
  | zero =>
    intro m
    cases m with
    | zero => simp [Hg]
    | succ m => rw [Hg_zero_succ, Hg_zero_succ]; ring
  | succ k ih =>
    intro m
    induction m with
    | zero => rw [Hg_succ_zero, Hg_succ_zero]; simp
    | succ m ihm => rw [Hg_succ_succ, Hg_succ_succ, ih (m + 1), ihm, hw]; ring

/-- Gg y a N k m = Sum_i (-1)^i C(N, i) h_{m-i}(y_a, .., y_{a+k-1}), by Pascal recursion in N. -/
def Gg (y : ℕ → ℤ) (a : ℕ) : ℕ → ℕ → ℕ → ℤ
  | 0, k, m => Hg y a k m
  | N + 1, k, 0 => Gg y a N k 0
  | N + 1, k, m + 1 => Gg y a N k (m + 1) - Gg y a N k m

lemma Gg_zero (y : ℕ → ℤ) (a k : ℕ) : ∀ N : ℕ, Gg y a N k 0 = 1 := by
  intro N
  induction N with
  | zero => rw [Gg, Hg_any_zero]
  | succ N ih => rw [Gg, ih]

lemma Gg_step (y : ℕ → ℤ) (a N k m : ℕ) :
    Gg y a (N + 1) k (m + 1) = Gg y a N k (m + 1) - Gg y a N k m := by rw [Gg]

lemma Gg_succ_succ (y : ℕ → ℤ) (a k : ℕ) : ∀ N m : ℕ,
    Gg y a N (k + 1) (m + 1) = Gg y a N k (m + 1) + y (a + k) * Gg y a N (k + 1) m := by
  intro N
  induction N with
  | zero =>
    intro m
    rw [Gg, Gg, Gg, Hg_succ_succ]
  | succ N ih =>
    intro m
    cases m with
    | zero =>
      have e := ih 0
      rw [Gg_zero] at e
      rw [Gg_step, Gg_step, Gg_zero, Gg_zero, Gg_zero]
      linear_combination e
    | succ m =>
      have e1 := ih (m + 1)
      have e2 := ih m
      rw [Gg_step, Gg_step, Gg_step]
      linear_combination e1 - e2

lemma Gg_zero_of_lt (y : ℕ → ℤ) (a : ℕ) : ∀ N m : ℕ, N < m → Gg y a N 0 m = 0 := by
  intro N
  induction N with
  | zero =>
    intro m hm
    cases m with
    | zero => omega
    | succ m => rw [Gg, Hg_zero_succ]
  | succ N ih =>
    intro m hm
    cases m with
    | zero => omega
    | succ m => rw [Gg_step, ih (m + 1) (by omega), ih m (by omega)]; ring

lemma Hg_shift_one (y z : ℕ → ℤ) (hz : ∀ j, z j = y j - 1) (a : ℕ) : ∀ m : ℕ,
    Hg z a 1 m = Gg y a m 1 m := by
  intro m
  induction m with
  | zero => rw [Gg_zero, Hg_any_zero]
  | succ m ihm =>
    have e0 := Hg_succ_succ z a 0 m
    have e1 := Gg_step y a m 1 m
    have e2 := Gg_succ_succ y a 0 m m
    simp only [zero_add, add_zero] at e0 e2
    rw [Gg_zero_of_lt y a m (m + 1) (by omega)] at e2
    rw [Hg_zero_succ, ihm, hz] at e0
    rw [e0, e1, e2]
    ring

/-- h of the shifted variables y_j - 1. -/
lemma Hg_shift (y z : ℕ → ℤ) (hz : ∀ j, z j = y j - 1) (a : ℕ) : ∀ k m : ℕ,
    Hg z a (k + 1) m = Gg y a (m + k) (k + 1) m := by
  intro k
  induction k with
  | zero =>
    intro m
    have h := Hg_shift_one y z hz a m
    simpa using h
  | succ k ih =>
    intro m
    induction m with
    | zero => rw [Gg_zero, Hg_succ_zero]
    | succ m ihm =>
      have e1 := Gg_step y a (m + 1 + k) (k + 1 + 1) m
      have e2 := Gg_succ_succ y a (k + 1) (m + 1 + k) m
      have e3 : m + 1 + (k + 1) = m + 1 + k + 1 := by omega
      have e4 : m + (k + 1) = m + 1 + k := by omega
      rw [e4] at ihm
      rw [Hg_succ_succ, ih (m + 1), ihm, hz, e3, e1, e2]
      ring

/-- Gg as an explicit alternating binomial sum. -/
lemma Gg_sum (y : ℕ → ℤ) (a k : ℕ) : ∀ N m : ℕ,
    Gg y a N k m =
      ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * (Nat.choose N i : ℤ) * Hg y a k (m - i) := by
  intro N
  induction N with
  | zero =>
    intro m
    rw [Finset.sum_range_succ', Gg]
    simp
  | succ N ih =>
    intro m
    cases m with
    | zero => rw [Gg, ih 0]; simp
    | succ m =>
      rw [Gg_step, ih (m + 1), ih m, Finset.sum_range_succ' _ (m + 1),
        Finset.sum_range_succ' _ (m + 1)]
      have h : ∑ i ∈ Finset.range (m + 1),
            (-1 : ℤ) ^ (i + 1) * (Nat.choose (N + 1) (i + 1) : ℤ) * Hg y a k (m + 1 - (i + 1)) =
          ∑ i ∈ Finset.range (m + 1),
            (-1 : ℤ) ^ (i + 1) * (Nat.choose N (i + 1) : ℤ) * Hg y a k (m + 1 - (i + 1)) -
          ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * (Nat.choose N i : ℤ) * Hg y a k (m - i) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
        push_cast
        ring
      rw [h]
      simp
      ring

/-! ### Specialisation to x_j = f_q(j) -/

lemma f_mul (q : ℤ) (k : ℕ) : (q - 1) * f q k = q ^ k - 1 := by
  have h := sub_dvd_pow_sub_pow q 1 k
  rw [one_pow] at h
  unfold f
  rw [mul_comm, Int.ediv_mul_cancel h]

lemma f_zero (q : ℤ) : f q 0 = 0 := by simp [f]

lemma M_eq_Mg (q : ℤ) : ∀ n k : ℕ, M q n k = Mg (f q) n k := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => rw [M, Mg]
    | succ k => rw [M, Mg]
  | succ n ih =>
    intro k
    cases k with
    | zero => rw [M, Mg]
    | succ k => rw [M, Mg, ih k, ih (k + 1)]; ring

/-- The inverse used in the statement is Jg. -/
lemma I_eq_Jg (q : ℤ) (m i : ℕ) (hi : i ≤ m) : I q m i = Jg (f q) m i := by
  have hmat : (Matrix.of fun a b : Fin (m + 1) => Jg (f q) a b) * Mtrunc q (m + 1) = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 : ∑ j : Fin (m + 1), (Matrix.of fun a b : Fin (m + 1) => Jg (f q) a b) a j *
        Mtrunc q (m + 1) j b =
        ∑ j ∈ Finset.range (m + 1), Jg (f q) a j * Mg (f q) j b := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => Jg (f q) a j * Mg (f q) j b) (m + 1)]
      apply Finset.sum_congr rfl
      intro j _
      simp [Mtrunc, M_eq_Mg]
    have h2 : ∑ j ∈ Finset.range (m + 1), Jg (f q) a j * Mg (f q) j b =
        ∑ j ∈ Finset.range ((a : ℕ) + 1), Jg (f q) a j * Mg (f q) j b := by
      symm
      apply Finset.sum_subset
      · intro j hj
        have := a.isLt
        simp only [Finset.mem_range] at hj ⊢
        omega
      · intro j _ hj
        simp only [Finset.mem_range] at hj
        rw [Jg_zero_of_lt _ _ _ (by omega)]; ring
    rw [h1, h2, Jg_mul_Mg (f q) (f_zero q)]
    by_cases hab : a = b
    · subst hab; simp
    · have : (a : ℕ) ≠ (b : ℕ) := fun h => hab (Fin.ext h)
      simp [hab, this]
  have hinv := Matrix.inv_eq_left_inv hmat
  unfold I
  rw [dif_pos hi, hinv]
  simp

lemma T_eq (q : ℤ) (m k : ℕ) :
    T q (m + k + 1) (k + 1) = Hg (f q) m (k + 1) m := by
  unfold T
  rw [if_neg (by omega)]
  have e1 : m + k + 1 - (k + 1) = m := by omega
  have e2 : m + k + 1 - 1 = m + k := by omega
  have hc := conv (f q) (f_zero q) m k 0
  simp only [add_zero] at hc
  rw [e1, e2, ← hc]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  rw [I_eq_Jg q m i (by omega), M_eq_Mg]

lemma qbinom_zero_of_lt (q : ℤ) : ∀ n k : ℕ, n < k → qbinom q n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rw [qbinom]
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rw [qbinom, ih k (by omega), ih (k + 1) (by omega)]; ring

lemma qbinom_self (q : ℤ) (n : ℕ) : qbinom q n n = 1 := by
  induction n with
  | zero => rw [qbinom]
  | succ n ih => rw [qbinom, ih, qbinom_zero_of_lt q n (n + 1) (by omega)]; ring

lemma qbinom_any_zero (q : ℤ) (n : ℕ) : qbinom q n 0 = 1 := by
  cases n with
  | zero => rw [qbinom]
  | succ n => rw [qbinom]

/-- h_j(q^a, .., q^(a+k)) = q^(a j) [j+k, k]_q. -/
lemma Hg_pow (q : ℤ) (a : ℕ) : ∀ k j : ℕ,
    Hg (fun i => q ^ i) a (k + 1) j = q ^ (a * j) * qbinom q (j + k) k := by
  intro k
  induction k with
  | zero =>
    intro j
    rw [Hg_one, qbinom_any_zero, pow_mul]; ring
  | succ k ih =>
    intro j
    induction j with
    | zero =>
      have e : 0 + (k + 1) = k + 1 := by omega
      rw [Hg_succ_zero, e, qbinom_self]; simp
    | succ j ihj =>
      have e1 : qbinom q (j + 1 + (k + 1)) (k + 1) =
          qbinom q (j + 1 + k) k + q ^ (k + 1) * qbinom q (j + (k + 1)) (k + 1) := by
        show qbinom q (j + 1 + k + 1) (k + 1) = _
        rw [qbinom]
        have e : j + 1 + k = j + (k + 1) := by omega
        rw [e]
      rw [Hg_succ_succ, ih (j + 1), ihj, e1]
      ring

lemma second (q : ℤ) (hq : q ≠ 1) (m k : ℕ) :
    T q (m + k + 1) (k + 1) =
      (∑ i ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ i * qbinom q (m + k - i) k * (Nat.choose (m + k) i : ℤ) *
          q ^ (m * (m - i))) / (q - 1) ^ m := by
  have hne : (q - 1) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hq)
  have h1 : Hg (fun j => q ^ j - 1) m (k + 1) m = (q - 1) ^ m * Hg (f q) m (k + 1) m :=
    Hg_scale (f q) (fun j => q ^ j - 1) (q - 1) (fun j => (f_mul q j).symm) m (k + 1) m
  have h2 : Hg (fun j => q ^ j - 1) m (k + 1) m = Gg (fun i => q ^ i) m (m + k) (k + 1) m :=
    Hg_shift (fun i => q ^ i) (fun j => q ^ j - 1) (fun _ => rfl) m k m
  have h3 : ∑ i ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ i * qbinom q (m + k - i) k * (Nat.choose (m + k) i : ℤ) * q ^ (m * (m - i)) =
      (q - 1) ^ m * T q (m + k + 1) (k + 1) := by
    rw [T_eq, ← h1, h2, Gg_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    have e : m - i + k = m + k - i := by omega
    rw [Hg_pow, e]
    ring
  rw [h3, Int.mul_ediv_cancel_left _ hne]

end OMA.P355282

theorem OMA.solution : type_of% @OMA.S_oeis_a355282.main := by
  intro q hq
  constructor
  · intro n
    have h := OMA.P355282.T_eq q n 0
    rw [OMA.P355282.Hg_one] at h
    exact h
  · intro n k hk hkn
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + k + 1 := ⟨n - (k + 1), by omega⟩
    have h := OMA.P355282.second q hq m k
    have e1 : m + k + 1 - (k + 1) = m := by omega
    have e2 : m + k + 1 - 1 = m + k := by omega
    have e3 : k + 1 - 1 = k := by omega
    rw [e1, e2, e3]
    exact h
