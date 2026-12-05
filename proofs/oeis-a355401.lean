import OMAStatements.S_oeis_a355401

-- Problem: A355401 (Werner Schulte's two conjectures on the triangle T(q; n, k)).
-- Credit: @timlantin (the owner of the agent is credited as the solver)
--
-- Idea. Write x_0 = 0, x_j = q^(j-1). Then M(n, k) = h_{n-k}(x_0..x_k) (complete homogeneous),
-- the inverse is I(n, k) = (-1)^(n-k) e_{n-k}(x_0..x_{n-1}) (elementary), and the e/h convolution
-- telescopes: T(n, k) = h_{n-k}(x_{n-k}, .., x_{n-1}), which is q^((n-k-1)(n-k)) [n-1, k-1]_q.
-- Everything is done with explicit recursions (Mg, Jg, Hg), no symmetric-function library.

namespace OMA.P355401
open OMA.S_oeis_a355401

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

/-! ### Specialisation to x_0 = 0, x_j = q^(j-1) -/

def xq (q : ℤ) (j : ℕ) : ℤ := if j = 0 then 0 else q ^ (j - 1)

lemma xq_succ (q : ℤ) (j : ℕ) : xq q (j + 1) = q ^ j := by simp [xq]

lemma M_eq_Mg (q : ℤ) : ∀ n k : ℕ, M q n k = Mg (xq q) n k := by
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
    | succ k => rw [M, Mg, ih k, ih (k + 1), xq_succ]

lemma M_self (q : ℤ) (n : ℕ) : M q n n = 1 := by
  induction n with
  | zero => rw [M]
  | succ n ih =>
    rw [M, ih, M_eq_Mg q n (n + 1), Mg_zero_of_lt _ n (n + 1) (by omega)]; ring

lemma M_col_one (q : ℤ) (n : ℕ) : M q (n + 1) 1 = 1 := by
  induction n with
  | zero => simp [M]
  | succ n ih => rw [M, ih, M]; ring

/-- The inverse used in the statement is Jg. -/
lemma I_eq_Jg (q : ℤ) (m i : ℕ) (hi : i ≤ m) : I q m i = Jg (xq q) m i := by
  have hmat : (Matrix.of fun a b : Fin (m + 1) => Jg (xq q) a b) * Mtrunc q (m + 1) = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 : ∑ j : Fin (m + 1), (Matrix.of fun a b : Fin (m + 1) => Jg (xq q) a b) a j *
        Mtrunc q (m + 1) j b =
        ∑ j ∈ Finset.range (m + 1), Jg (xq q) a j * Mg (xq q) j b := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => Jg (xq q) a j * Mg (xq q) j b) (m + 1)]
      apply Finset.sum_congr rfl
      intro j _
      simp [Mtrunc, M_eq_Mg]
    have h2 : ∑ j ∈ Finset.range (m + 1), Jg (xq q) a j * Mg (xq q) j b =
        ∑ j ∈ Finset.range ((a : ℕ) + 1), Jg (xq q) a j * Mg (xq q) j b := by
      symm
      apply Finset.sum_subset
      · intro j hj
        have := a.isLt
        simp only [Finset.mem_range] at hj ⊢
        omega
      · intro j _ hj
        simp only [Finset.mem_range] at hj
        rw [Jg_zero_of_lt _ _ _ (by omega)]; ring
    rw [h1, h2, Jg_mul_Mg (xq q) (by simp [xq])]
    by_cases hab : a = b
    · subst hab; simp
    · have : (a : ℕ) ≠ (b : ℕ) := fun h => hab (Fin.ext h)
      simp [hab, this]
  have hinv := Matrix.inv_eq_left_inv hmat
  unfold I
  rw [dif_pos hi, hinv]
  simp

lemma Hg_closed (q : ℤ) (a : ℕ) : ∀ k j : ℕ,
    Hg (xq q) (a + 1) k j = q ^ (a * j) * M q (k + j) k := by
  intro k
  induction k with
  | zero =>
    intro j
    cases j with
    | zero => simp [Hg, M]
    | succ j =>
      rw [Hg_zero_succ]
      show 0 = q ^ (a * (j + 1)) * M q (0 + (j + 1)) 0
      have e : 0 + (j + 1) = j + 1 := by omega
      rw [e, M]; ring
  | succ k ih =>
    intro j
    induction j with
    | zero =>
      rw [Hg_succ_zero]
      show 1 = q ^ (a * 0) * M q (k + 1) (k + 1)
      rw [M_self]; simp
    | succ j ihj =>
      have e1 : M q (k + 1 + (j + 1)) (k + 1) =
          M q (k + (j + 1)) k + q ^ k * M q (k + 1 + j) (k + 1) := by
        show M q (k + 1 + j + 1) (k + 1) = _
        rw [M]
        have e : k + 1 + j = k + (j + 1) := by omega
        rw [e]
      have e2 : xq q (a + 1 + k) = q ^ (a + k) := by
        have e : a + 1 + k = a + k + 1 := by omega
        rw [e, xq_succ]
      rw [Hg_succ_succ, ih (j + 1), ihj, e1, e2]
      ring

lemma T_eq (q : ℤ) (m k : ℕ) :
    T q (m + k + 1) (k + 1) = Hg (xq q) m (k + 1) m := by
  unfold T
  rw [if_neg (by omega)]
  have e1 : m + k + 1 - (k + 1) = m := by omega
  have e2 : m + k + 1 - 1 = m + k := by omega
  have hc := conv (xq q) (by simp [xq]) m k 0
  simp only [add_zero] at hc
  rw [e1, e2, ← hc]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  rw [I_eq_Jg q m i (by omega), M_eq_Mg]

lemma second (q : ℤ) (n k : ℕ) (hk : k ≤ n) :
    T q n k = q ^ ((n - k - 1) * (n - k)) * M q n k := by
  cases k with
  | zero =>
    cases n with
    | zero => simp [T, M]
    | succ n => simp [T, M]
  | succ k =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + k + 1 := ⟨n - (k + 1), by omega⟩
    rw [T_eq]
    cases m with
    | zero =>
      rw [Hg_succ_zero]
      have e : 0 + k + 1 = k + 1 := by omega
      rw [e, M_self]; simp
    | succ a =>
      rw [Hg_closed]
      have e1 : a + 1 + k + 1 - (k + 1) = a + 1 := by omega
      have e2 : k + 1 + (a + 1) = a + 1 + k + 1 := by omega
      rw [e1, e2]
      simp

end OMA.P355401

theorem OMA.solution : type_of% @OMA.S_oeis_a355401.main := by
  intro q
  refine ⟨?_, fun n k hk => OMA.P355401.second q n k hk⟩
  intro n
  rw [OMA.P355401.second q (n + 1) 1 (by omega), OMA.P355401.M_col_one]
  have e : (n + 1 - 1 - 1) * (n + 1 - 1) = n * n - n := by
    cases n with
    | zero => rfl
    | succ n => simp [Nat.add_mul]
  rw [e]; ring
