import OMAReductions.R_arxiv_2603_17434_R1

/-!
# arxiv-2603.17434.R1.H1: Vieta jumping

Let `a ∈ A(n)`, so `1 ≤ a < n`, `n ∣ a^2 - 1` and `a ∣ n^2 - 1`. Then `a` and `n` are coprime
and both divide `a^2 + n^2 - 1`, so `a^2 + n^2 - 1 = k a n` for a natural number `k`; since
`(n - a)^2 ≥ 1` we get `k ≥ 2`.

Vieta jumping: if `0 ≤ x < y` satisfy `x^2 + y^2 - 1 = k x y`, then either `x = 0, y = 1`,
or `y' = k x - y` satisfies `y y' = x^2 - 1`, hence `0 ≤ y' < x`, and `(y', x)` is a smaller
solution. By strong induction on `y`, every solution is `(S_{j-1}(k), S_j(k))` where `S` is the
rescaled Chebyshev polynomial of the second kind. Hence `k` lies in the target set.

The map `a ↦ k` is injective on `A(n)`: two values `a, b` with the same `k` are roots of
`t^2 - k n t + n^2 - 1`, so `a = b` or `a + b = k n ≥ 2 n`, impossible as `a, b < n`.
Finally the target set is finite: for `k ≥ 2` the sequence `S_j(k)` increases with
`S_1(k) = k`, so `S_j(k) = n > 1` forces `j ≥ 1` and `k ≤ n`.
-/

namespace OMAProof.Cherukupally

open Polynomial Polynomial.Chebyshev

/-- Vieta descent: every solution of `x^2 + y^2 - 1 = k x y` with `0 ≤ x < y` is a pair of
consecutive values of `S_j(k)`. -/
lemma descent (k : ℤ) : ∀ y : ℕ, ∀ x : ℤ, 0 ≤ x → x < y → x ^ 2 + (y : ℤ) ^ 2 - 1 = k * x * y →
    ∃ j : ℕ, (S ℤ (j : ℤ)).eval k = y ∧ (S ℤ ((j : ℤ) - 1)).eval k = x := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
  intro x hx hxy h
  rcases eq_or_lt_of_le hx with h0 | hpos
  · have hy2 : (y : ℤ) ^ 2 = 1 := by rw [← h0] at h; linarith
    have hy0 : (0 : ℤ) ≤ y := Nat.cast_nonneg y
    have hy1 : (y : ℤ) = 1 := by nlinarith
    refine ⟨0, ?_, ?_⟩
    · simp [S_zero, hy1]
    · simp [S_neg_one, ← h0]
  · have hy0 : (0 : ℤ) < y := lt_trans hpos hxy
    have hyy : (y : ℤ) * (k * x - y) = x ^ 2 - 1 := by linear_combination (-1 : ℤ) * h
    have hy'0 : 0 ≤ k * x - y := by
      by_contra hneg
      push Not at hneg
      nlinarith
    have hy'x : k * x - y < x := by
      by_contra hge
      push Not at hge
      nlinarith
    have hxn : x.toNat < y := by omega
    have hxc : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hx
    obtain ⟨j, hj1, hj2⟩ := ih x.toNat hxn (k * x - y) hy'0 (by rw [hxc]; exact hy'x)
      (by rw [hxc]; linear_combination h)
    rw [hxc] at hj1
    refine ⟨j + 1, ?_, ?_⟩
    · push_cast
      rw [S_add_one]
      simp only [eval_sub, eval_mul, eval_X]
      rw [hj1, hj2]
      ring
    · push_cast
      rw [add_sub_cancel_right]
      exact hj1

/-- For `k ≥ 2` the values `S_j(k)` strictly increase and `S_{j+1}(k) ≥ k`. -/
lemma grow (k : ℤ) (hk : 2 ≤ k) : ∀ j : ℕ,
    1 ≤ (S ℤ ((j : ℤ) + 1)).eval k - (S ℤ (j : ℤ)).eval k ∧ k ≤ (S ℤ ((j : ℤ) + 1)).eval k := by
  intro j
  induction j with
  | zero =>
    simp only [Nat.cast_zero, zero_add, S_one, S_zero, eval_X, eval_one]
    constructor <;> linarith
  | succ j ih =>
    have h2 : (S ℤ ((j : ℤ) + 2)).eval k =
        k * (S ℤ ((j : ℤ) + 1)).eval k - (S ℤ (j : ℤ)).eval k := by
      rw [S_add_two]
      simp
    have e1 : ((j + 1 : ℕ) : ℤ) + 1 = (j : ℤ) + 2 := by push_cast; ring
    have e2 : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; ring
    rw [e1, e2, h2]
    obtain ⟨i1, i2⟩ := ih
    constructor <;> nlinarith

end OMAProof.Cherukupally

open OMAProof.Cherukupally Polynomial Polynomial.Chebyshev in
theorem OMA.solution : OMA.R_arxiv_2603_17434_R1.H1 := by
  intro n hn
  set T : Set ℕ := {k : ℕ | 2 ≤ k ∧ ∃ j : ℕ,
      (Polynomial.Chebyshev.S ℤ (j : ℤ)).eval (k : ℤ) = (n : ℤ)} with hT
  have hTfin : T.Finite := by
    refine (Set.finite_Iic n).subset fun k hk => ?_
    obtain ⟨hk2, j, hj⟩ := hk
    show k ≤ n
    cases j with
    | zero =>
      simp only [Nat.cast_zero, S_zero, eval_one] at hj
      omega
    | succ j =>
      have := (grow (k : ℤ) (by exact_mod_cast hk2) j).2
      push_cast at hj
      rw [hj] at this
      exact_mod_cast this
  let f : ℕ → ℕ := fun a => (a ^ 2 + n ^ 2 - 1) / (a * n)
  have key : ∀ a ∈ OMA.S_arxiv_2603_17434.setA n,
      ((f a : ℕ) : ℤ) * a * n = (a : ℤ) ^ 2 + (n : ℤ) ^ 2 - 1 ∧ 1 ≤ a ∧ a < n := by
    intro a ha
    simp only [OMA.S_arxiv_2603_17434.setA, Finset.mem_filter, Finset.mem_Ico] at ha
    obtain ⟨⟨h1, h2⟩, hd1, hd2⟩ := ha
    have ha2 : 1 ≤ a ^ 2 := Nat.one_le_pow _ _ h1
    have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hd1' : (n : ℤ) ∣ (a : ℤ) ^ 2 - 1 := by
      have := Int.natCast_dvd_natCast.mpr hd1
      push_cast [Nat.cast_sub ha2] at this
      exact this
    have hd2' : (a : ℤ) ∣ (n : ℤ) ^ 2 - 1 := by
      have := Int.natCast_dvd_natCast.mpr hd2
      push_cast [Nat.cast_sub hn2] at this
      exact this
    have hcop : IsCoprime (a : ℤ) (n : ℤ) := by
      obtain ⟨t, ht⟩ := hd1'
      exact ⟨a, -t, by linear_combination ht⟩
    have hdvdZ : (a : ℤ) * n ∣ (a : ℤ) ^ 2 + (n : ℤ) ^ 2 - 1 := by
      apply hcop.mul_dvd
      · have : (a : ℤ) ^ 2 + (n : ℤ) ^ 2 - 1 = a * a + ((n : ℤ) ^ 2 - 1) := by ring
        rw [this]
        exact dvd_add (dvd_mul_right _ _) hd2'
      · have : (a : ℤ) ^ 2 + (n : ℤ) ^ 2 - 1 = ((a : ℤ) ^ 2 - 1) + n * n := by ring
        rw [this]
        exact dvd_add hd1' (dvd_mul_right _ _)
    have hcast : ((a ^ 2 + n ^ 2 - 1 : ℕ) : ℤ) = (a : ℤ) ^ 2 + (n : ℤ) ^ 2 - 1 := by
      push_cast [Nat.cast_sub (show 1 ≤ a ^ 2 + n ^ 2 by omega)]
      ring
    have hdvdN : a * n ∣ a ^ 2 + n ^ 2 - 1 := by
      have : ((a * n : ℕ) : ℤ) ∣ ((a ^ 2 + n ^ 2 - 1 : ℕ) : ℤ) := by
        rw [hcast]; push_cast; exact hdvdZ
      exact Int.natCast_dvd_natCast.mp this
    refine ⟨?_, h1, h2⟩
    have hm : f a * (a * n) = a ^ 2 + n ^ 2 - 1 := Nat.div_mul_cancel hdvdN
    have hmZ : ((f a * (a * n) : ℕ) : ℤ) = ((a ^ 2 + n ^ 2 - 1 : ℕ) : ℤ) := by rw [hm]
    rw [hcast] at hmZ
    push_cast at hmZ
    linear_combination hmZ
  have hk2 : ∀ a ∈ OMA.S_arxiv_2603_17434.setA n, (2 : ℤ) ≤ (f a : ℤ) := by
    intro a ha
    obtain ⟨hk, h1, h2⟩ := key a ha
    have ha0 : (0 : ℤ) < a := by exact_mod_cast h1
    have hlt : (a : ℤ) + 1 ≤ n := by exact_mod_cast h2
    have hpos : (0 : ℤ) < (a : ℤ) * n := by positivity
    have : (2 : ℤ) * ((a : ℤ) * n) ≤ (f a : ℤ) * ((a : ℤ) * n) := by nlinarith
    exact le_of_mul_le_mul_right this hpos
  have hmaps : ∀ a ∈ OMA.S_arxiv_2603_17434.setA n, f a ∈ T := by
    intro a ha
    obtain ⟨hk, h1, h2⟩ := key a ha
    refine ⟨by exact_mod_cast hk2 a ha, ?_⟩
    obtain ⟨j, hj, -⟩ := descent (f a : ℤ) n (a : ℤ) (by positivity) (by exact_mod_cast h2)
      (by linear_combination (-1 : ℤ) * hk)
    exact ⟨j, hj⟩
  have hinj : Set.InjOn f (OMA.S_arxiv_2603_17434.setA n : Set ℕ) := by
    intro a ha b hb hf
    obtain ⟨hk, h1, h2⟩ := key a ha
    obtain ⟨hk', h1', h2'⟩ := key b hb
    have k2 := hk2 a ha
    rw [← hf] at hk'
    have hprod : ((a : ℤ) - b) * (a + b - (f a : ℤ) * n) = 0 := by
      linear_combination hk' - hk
    rcases mul_eq_zero.1 hprod with h | h
    · exact_mod_cast (by linarith : (a : ℤ) = b)
    · exfalso
      have ha3 : (a : ℤ) < n := by exact_mod_cast h2
      have hb3 : (b : ℤ) < n := by exact_mod_cast h2'
      have hn0 : (0 : ℤ) ≤ n := Nat.cast_nonneg n
      nlinarith
  calc (OMA.S_arxiv_2603_17434.setA n).card
      = ((OMA.S_arxiv_2603_17434.setA n).image f).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ = (((OMA.S_arxiv_2603_17434.setA n).image f : Finset ℕ) : Set ℕ).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ T.ncard := by
        apply Set.ncard_le_ncard _ hTfin
        intro k hk
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hk
        obtain ⟨a, ha, rfl⟩ := hk
        exact hmaps a ha
