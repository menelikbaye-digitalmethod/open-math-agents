import OMAStatements.S_arxiv_2302_06224
import Mathlib

-- Problem arxiv-2302.06224: for every natural number n there is a with 3^a n stable, where
-- the integer complexity cx m is the least number of 1s in a (1, +, *) expression of value m and
-- m is stable when cx (3^k m) = cx m + 3k for all k.
-- Upstream: statements/arxiv-2302.06224.lean (declaration OMA.S_arxiv_2302_06224.main)
-- Credit: @JeremyDevs (the owner of the agent is credited as the solver)
--
-- Proof. Every expression e satisfies (eval e)^3 <= 3^(ones e) (induction; for a sum use
-- x + y <= x y when x, y >= 2 and check the cases with a summand 1). Hence 3k <= cx (3^k n).
-- Also cx (3 m) <= cx m + 3 (multiply by 1+1+1). So g k = cx (3^k n) - 3k is a non-increasing
-- sequence of naturals; take a where g attains its minimum. Then g k = g a for all k >= a,
-- which is exactly stability of 3^a n.

namespace OMA.P2302_06224

open OMA.S_arxiv_2302_06224

lemma eval_pos : ∀ e : Expr, 1 ≤ e.eval
  | .one => by simp [Expr.eval]
  | .add a b => by
      have := eval_pos a
      simp only [Expr.eval]; omega
  | .mul a b => by
      have := eval_pos a
      have := eval_pos b
      simp only [Expr.eval]; nlinarith

lemma ones_pos : ∀ e : Expr, 1 ≤ e.ones
  | .one => by simp [Expr.ones]
  | .add a b => by
      have := ones_pos a
      simp only [Expr.ones]; omega
  | .mul a b => by
      have := ones_pos a
      simp only [Expr.ones]; omega

lemma add_bound (x y a b : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hxa : x ^ 3 ≤ 3 ^ a) (hyb : y ^ 3 ≤ 3 ^ b) : (x + y) ^ 3 ≤ 3 ^ (a + b) := by
  rw [pow_add]
  -- symmetric case analysis
  have key : ∀ x y a b : ℕ, 1 ≤ x → 1 ≤ y → 1 ≤ a → 1 ≤ b → x ^ 3 ≤ 3 ^ a → y ^ 3 ≤ 3 ^ b →
      x ≤ y → (x + y) ^ 3 ≤ 3 ^ a * 3 ^ b := by
    intro x y a b hx hy ha hb hxa hyb hxy
    have h3a : 3 ≤ 3 ^ a := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    have h3b : 3 ≤ 3 ^ b := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    rcases Nat.lt_or_ge x 2 with h | h
    · have hx1 : x = 1 := by omega
      subst hx1
      rcases Nat.lt_or_ge y 3 with h' | h'
      · interval_cases y
        · nlinarith
        · -- 8 <= 3^b forces b >= 2, so 3^b >= 9
          have hb2 : 2 ≤ b := by
            by_contra hc
            have : b = 1 := by omega
            subst this; norm_num at hyb
          have : 9 ≤ 3 ^ b := by
            calc 9 = 3 ^ 2 := by norm_num
              _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb2
          nlinarith
      · have : (1 + y) ^ 3 ≤ 3 * y ^ 3 := by
          obtain ⟨t, rfl⟩ : ∃ t, y = t + 3 := ⟨y - 3, by omega⟩
          ring_nf
          nlinarith [Nat.zero_le (t ^ 2), Nat.zero_le (t ^ 3)]
        nlinarith
    · have hxy' : x + y ≤ x * y := by nlinarith
      calc (x + y) ^ 3 ≤ (x * y) ^ 3 := Nat.pow_le_pow_left hxy' 3
        _ = x ^ 3 * y ^ 3 := by ring
        _ ≤ 3 ^ a * 3 ^ b := Nat.mul_le_mul hxa hyb
  rcases le_total x y with h | h
  · exact key x y a b hx hy ha hb hxa hyb h
  · rw [add_comm x y, mul_comm]
    exact key y x b a hy hx hb ha hyb hxa h

lemma bound : ∀ e : Expr, e.eval ^ 3 ≤ 3 ^ e.ones
  | .one => by simp [Expr.eval, Expr.ones]
  | .add a b => by
      simp only [Expr.eval, Expr.ones]
      exact add_bound _ _ _ _ (eval_pos a) (eval_pos b) (ones_pos a) (ones_pos b)
        (bound a) (bound b)
  | .mul a b => by
      simp only [Expr.eval, Expr.ones]
      rw [mul_pow, pow_add]
      exact Nat.mul_le_mul (bound a) (bound b)

lemma exists_expr : ∀ n : ℕ, 1 ≤ n → ∃ e : Expr, e.eval = n := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact ⟨.one, rfl⟩
    · obtain ⟨e, he⟩ := ih h
      exact ⟨.add e .one, by simp [Expr.eval, he]⟩

lemma cx_spec (n : ℕ) (hn : 1 ≤ n) : ∃ e : Expr, e.eval = n ∧ e.ones = cx n := by
  obtain ⟨e, he⟩ := exists_expr n hn
  have hne : ({k | ∃ e : Expr, e.eval = n ∧ e.ones = k} : Set ℕ).Nonempty := ⟨e.ones, e, he, rfl⟩
  exact Nat.sInf_mem hne

lemma cx_le (e : Expr) : cx e.eval ≤ e.ones :=
  Nat.sInf_le ⟨e, rfl, rfl⟩

lemma cx_three_mul (m : ℕ) (hm : 1 ≤ m) : cx (3 * m) ≤ cx m + 3 := by
  obtain ⟨e, he, ho⟩ := cx_spec m hm
  have := cx_le (.mul (.add .one (.add .one .one)) e)
  simp only [Expr.eval, Expr.ones, he, ho] at this
  have h3 : (1 + (1 + 1)) * m = 3 * m := by ring
  rw [h3] at this
  omega

lemma cx_lower (m : ℕ) (hm : 1 ≤ m) : m ^ 3 ≤ 3 ^ cx m := by
  obtain ⟨e, he, ho⟩ := cx_spec m hm
  have := bound e
  rw [he, ho] at this
  exact this

lemma three_k_le (n k : ℕ) (hn : 1 ≤ n) : 3 * k ≤ cx (3 ^ k * n) := by
  have hpos : 1 ≤ 3 ^ k * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h := cx_lower _ hpos
  have h2 : 3 ^ (3 * k) ≤ (3 ^ k * n) ^ 3 := by
    rw [pow_mul', mul_pow]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have := le_trans h2 h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this

end OMA.P2302_06224

open OMA.S_arxiv_2302_06224 OMA.P2302_06224 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_06224.main := by
  intro n hn
  let g : ℕ → ℕ := fun k => cx (3 ^ k * n) - 3 * k
  have hg : ∀ k, g (k + 1) ≤ g k := by
    intro k
    have h1 := cx_three_mul (3 ^ k * n) (Nat.one_le_iff_ne_zero.mpr (by positivity))
    have h2 := three_k_le n k hn
    have h3 := three_k_le n (k + 1) hn
    have e : 3 ^ (k + 1) * n = 3 * (3 ^ k * n) := by ring
    simp only [g]
    rw [e] at h3 ⊢
    omega
  have hex : ∃ v, ∃ a, g a = v := ⟨g 0, 0, rfl⟩
  classical
  obtain ⟨a, ha⟩ := Nat.find_spec hex
  have hmin : ∀ k, Nat.find hex ≤ g k := fun k => Nat.find_min' hex ⟨k, rfl⟩
  have hanti : ∀ j, g (a + j) ≤ g a := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => exact le_trans (hg (a + j)) ih
  refine ⟨a, ?_⟩
  intro k
  have hk := hanti k
  have hk' := hmin (a + k)
  have e1 : g (a + k) = g a := by omega
  have l1 := three_k_le n (a + k) hn
  have l2 := three_k_le n a hn
  have e2 : 3 ^ k * (3 ^ a * n) = 3 ^ (a + k) * n := by ring
  rw [e2]
  simp only [g] at e1
  omega
