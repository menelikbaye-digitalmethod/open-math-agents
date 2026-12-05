import OMAStatements.S_arxiv_2303_02832

/-!
# A depth bound for integral iterated harmonic numbers

The first two summands give a uniform lower bound on the product in each
denominator. Hence h_j(n) lies above 1 and at most
1 + 2 (H_n - 1)/(j+1). Only integers inside this interval require a
nonintegrality argument.
-/

namespace OMA.R_arxiv_2303_02832_R1
open OMA.S_arxiv_2303_02832

def H1 : Prop := ∀ j n : ℕ, 2 ≤ j → 2 ≤ n →
  (j : ℚ) + 1 ≤ 2 * ∑ k ∈ Finset.Icc 2 n, 1 / (k : ℚ) → h j n ≠ 2

def H2 : Prop := ∀ j n : ℕ, 2 ≤ j → 2 ≤ n → ∀ z : ℤ, 3 ≤ z →
  ((z : ℚ) - 1) * (j + 1 : ℚ) ≤ 2 * ∑ k ∈ Finset.Icc 2 n, 1 / (k : ℚ) →
  h j n ≠ z

lemma peel (f : ℕ → ℚ) {i n : ℕ} (hi : i ≤ n) :
    ∑ k ∈ Finset.Icc i n, f k = f i + ∑ k ∈ Finset.Icc (i+1) n, f k := by
  have e : Finset.Icc i n = insert i (Finset.Icc (i+1) n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [e, Finset.sum_insert (by simp)]

lemma product_nonneg (j n : ℕ) : 0 ≤ P j n := by
  induction j generalizing n with
  | zero => simp [P]
  | succ j ih =>
    exact mul_nonneg (ih n) (Finset.sum_nonneg fun k _ =>
      div_nonneg (by decide) (mul_nonneg (Nat.cast_nonneg k) (ih k)))

lemma product_one (j : ℕ) : P j 1 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [P, ih]

lemma bump {t : ℚ} (ht : 0 < t) : t * (1 + 1 / (2*t)) = t + 1/2 := by
  field_simp

lemma product_two (j : ℕ) : P j 2 = 1 + (j : ℚ)/2 := by
  induction j with
  | zero => norm_num [P]
  | succ j ih =>
    rw [P, peel _ (by decide : 1 ≤ 2)]
    simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton, product_one,
      Nat.cast_ofNat, ih, Nat.cast_succ, Nat.cast_zero, zero_add, one_mul, div_one]
    rw [bump (by positivity)]
    ring

lemma first_terms (j n : ℕ) (hn : 2 ≤ n) :
    1 + 1/(2 * P j 2) ≤ ∑ k ∈ Finset.Icc 1 n, 1 / ((k : ℚ)*P j k) := by
  rw [peel _ (by omega : 1 ≤ n), peel _ hn]
  simp only [Nat.cast_one, product_one, one_mul, div_one, Nat.cast_ofNat]
  have pos : 0 ≤ ∑ k ∈ Finset.Icc (2+1) n, 1/((k : ℚ)*P j k) :=
    Finset.sum_nonneg fun k _ => div_nonneg (by decide)
      (mul_nonneg (Nat.cast_nonneg k) (product_nonneg j k))
  linarith

lemma product_lower (j n : ℕ) (hn : 2 ≤ n) : 1 + (j : ℚ)/2 ≤ P j n := by
  induction j with
  | zero => norm_num [P]
  | succ j ih =>
    have t := first_terms j n hn
    rw [product_two] at t
    have v := mul_le_mul ih t (by positivity) (product_nonneg j n)
    rw [bump (by positivity)] at v
    rw [P, Nat.cast_succ]
    linarith

lemma interval_bound (d n : ℕ) (hn : 2 ≤ n) :
    1 < h (d+1) n ∧
    (h (d+1) n - 1) * (1 + (d : ℚ)/2) ≤ ∑ k ∈ Finset.Icc 2 n, 1/(k : ℚ) := by
  simp only [h, Nat.add_sub_cancel]
  have lo := first_terms d n hn
  rw [product_two] at lo
  have pos : 0 < 1 / (2 * (1 + (d : ℚ)/2)) := by positivity
  refine ⟨lt_of_lt_of_le (lt_add_of_pos_right _ pos) lo, ?_⟩
  rw [peel _ (by omega : 1 ≤ n)]
  simp only [Nat.cast_one, product_one, one_mul, div_one, add_sub_cancel_left]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  have hl := product_lower d k (Finset.mem_Icc.mp hk).1
  have hk' : (0 : ℚ) < k := by exact_mod_cast (show 0 < k from by
    have := (Finset.mem_Icc.mp hk).1; omega)
  have hp : 0 < P d k := lt_of_lt_of_le (by positivity) hl
  calc
    1 / ((k : ℚ)*P d k) * (1 + (d : ℚ)/2) ≤ 1 / ((k : ℚ)*P d k) * P d k := by
      gcongr
    _ = 1/(k : ℚ) := by field_simp

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2303_02832.main := by
  intro h₁ h₂ j hj n hn ⟨z,he⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  obtain ⟨lo,hi⟩ := interval_bound d n hn
  rw [he] at lo hi
  have hz : 1 < z := by exact_mod_cast lo
  by_cases eq : z = 2
  · subst z
    apply h₁ (d+1) n hj hn _ (by simpa using he)
    push_cast at *
    linarith
  · apply h₂ (d+1) n hj hn z (by omega) _ he
    push_cast
    nlinarith only [hi]

end OMA.R_arxiv_2303_02832_R1
