import OMAStatements.S_oeis_a088617
import Mathlib

namespace OMA.A088617H
open OMA.S_oeis_a088617 Finset

lemma dvdP (n k : ℕ) (hk : k ≤ n) : (k + 1) ∣ Nat.choose (n + k) n * Nat.choose n k := by
  have h1 : Nat.choose (n + k) n = Nat.choose (n + k) k :=
    Nat.choose_symm_of_eq_add (by ring)
  have h2 := Nat.choose_mul (n := n + k) (k := 2 * k) (s := k) (by omega)
  have e1 : n + k - k = n := by omega
  have e2 : 2 * k - k = k := by omega
  rw [e1, e2] at h2
  rw [h1, ← h2]
  apply Dvd.dvd.mul_left
  rw [← Nat.centralBinom_eq_two_mul_choose]
  exact Nat.succ_dvd_centralBinom k

lemma Tmul (n k : ℕ) (hk : k ≤ n) :
    T n k * (k + 1) = Nat.choose (n + k) n * Nat.choose n k := by
  unfold T
  exact Nat.div_mul_cancel (dvdP n k hk)

lemma recR (n k : ℕ) (hk : k < n) :
    (T n (k + 1) : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
      (T n k : ℝ) * (((n : ℝ) + k + 1) * ((n : ℝ) - k)) := by
  have eA := Tmul n k hk.le
  have eB := Tmul n (k + 1) hk
  have eQ := Nat.choose_succ_right_eq n k
  have eP0 := Nat.add_one_mul_choose_eq (n + k) k
  have s0 : Nat.choose (n + k) n = Nat.choose (n + k) k :=
    Nat.choose_symm_of_eq_add (by ring)
  have s1 : Nat.choose (n + (k + 1)) n = Nat.choose (n + k + 1) (k + 1) :=
    Nat.choose_symm_of_eq_add (by ring)
  rw [s0] at eA
  rw [s1] at eB
  have eA' : (T n k : ℝ) * ((k : ℝ) + 1) = (Nat.choose (n + k) k : ℝ) * (Nat.choose n k : ℝ) := by
    exact_mod_cast eA
  have eB' : (T n (k + 1) : ℝ) * ((k : ℝ) + 2) =
      (Nat.choose (n + k + 1) (k + 1) : ℝ) * (Nat.choose n (k + 1) : ℝ) := by
    have : ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    rw [← this]; exact_mod_cast eB
  have eQ' : (Nat.choose n (k + 1) : ℝ) * ((k : ℝ) + 1) = (Nat.choose n k : ℝ) * ((n : ℝ) - k) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) eQ
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk.le] at this
    exact this
  have eP' : (Nat.choose (n + k + 1) (k + 1) : ℝ) * ((k : ℝ) + 1) =
      (Nat.choose (n + k) k : ℝ) * ((n : ℝ) + k + 1) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) eP0
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
    linarith
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  apply mul_right_cancel₀ hk1
  linear_combination ((k : ℝ) + 1) ^ 2 * eB' + (Nat.choose n (k + 1) : ℝ) * ((k : ℝ) + 1) * eP'
    + (Nat.choose (n + k) k : ℝ) * ((n : ℝ) + k + 1) * eQ' - ((n : ℝ) + k + 1) * ((n : ℝ) - k) * eA'

lemma shift (n : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ range (n + 1), (T n k : ℝ) * ((k : ℝ) * ((k : ℝ) + 1)) * g k =
      ∑ k ∈ range (n + 1), (T n k : ℝ) * (((n : ℝ) + k + 1) * ((n : ℝ) - k)) * g (k + 1) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_mul, add_zero, sub_self]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [← recR n k hk]
  push_cast
  ring

lemma poly_sum (s : Finset ℕ) (a : ℕ → ℝ) (c0 c1 c2 c3 c4 : ℝ) :
    ∑ k ∈ s, a k * (c0 + c1 * k + c2 * k ^ 2 + c3 * k ^ 3 + c4 * k ^ 4) =
      c0 * ∑ k ∈ s, a k + c1 * ∑ k ∈ s, a k * k + c2 * ∑ k ∈ s, a k * k ^ 2
        + c3 * ∑ k ∈ s, a k * k ^ 3 + c4 * ∑ k ∈ s, a k * k ^ 4 := by
  rw [show c0 * ∑ k ∈ s, a k + c1 * ∑ k ∈ s, a k * k + c2 * ∑ k ∈ s, a k * k ^ 2
        + c3 * ∑ k ∈ s, a k * k ^ 3 + c4 * ∑ k ∈ s, a k * k ^ 4 =
      ∑ k ∈ s, (c0 * a k + c1 * (a k * k) + c2 * (a k * k ^ 2) + c3 * (a k * k ^ 3)
        + c4 * (a k * k ^ 4)) by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]]
  exact Finset.sum_congr rfl (fun k _ => by ring)


def M (n j : ℕ) : ℝ := ∑ k ∈ range (n + 1), (T n k : ℝ) * (k : ℝ) ^ j

lemma toM (n : ℕ) (F : ℕ → ℝ) (c0 c1 c2 c3 c4 : ℝ)
    (hF : ∀ k, F k = (T n k : ℝ) * (c0 + c1 * k + c2 * k ^ 2 + c3 * k ^ 3 + c4 * k ^ 4)) :
    ∑ k ∈ range (n + 1), F k =
      c0 * M n 0 + c1 * M n 1 + c2 * M n 2 + c3 * M n 3 + c4 * M n 4 := by
  rw [Finset.sum_congr rfl (fun k _ => hF k), poly_sum]
  simp only [M, pow_zero, mul_one, pow_one]

lemma E1 (n : ℕ) : M n 2 + M n 1 = ((n : ℝ) ^ 2 + n) / 2 * M n 0 := by
  have h := shift n (fun _ => 1)
  rw [toM n _ 0 1 1 0 0 (fun k => by ring),
    toM n _ ((n : ℝ) ^ 2 + n) (-1) (-1) 0 0 (fun k => by ring)] at h
  linarith

lemma E2 (n : ℕ) : M n 4 - M n 2 =
    ((n : ℝ) ^ 2 + n) * M n 1 + ((n : ℝ) ^ 2 + n - 1) * M n 2 - 2 * M n 3 - M n 4 := by
  have h := shift n (fun j => (j : ℝ) * ((j : ℝ) - 1))
  rw [toM n _ 0 0 (-1) 0 1 (fun k => by ring),
    toM n _ 0 ((n : ℝ) ^ 2 + n) ((n : ℝ) ^ 2 + n - 1) (-2) (-1) (fun k => by push_cast; ring)] at h
  linarith

lemma Bd (n : ℕ) : M n 3 + M n 2 ≤ (n : ℝ) * ((n : ℝ) ^ 2 + n) * M n 0 := by
  have h1 := toM n (fun k => (T n k : ℝ) * ((k : ℝ) ^ 3 + (k : ℝ) ^ 2)) 0 0 1 1 0 (fun k => by ring)
  have h2 := toM n (fun k => (T n k : ℝ) * ((n : ℝ) * ((n : ℝ) ^ 2 + n))) ((n : ℝ) * ((n : ℝ) ^ 2 + n))
    0 0 0 0 (fun k => by ring)
  have h3 : ∑ k ∈ range (n + 1), (T n k : ℝ) * ((k : ℝ) ^ 3 + (k : ℝ) ^ 2) ≤
      ∑ k ∈ range (n + 1), (T n k : ℝ) * ((n : ℝ) * ((n : ℝ) ^ 2 + n)) := by
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_range] at hk
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : (k : ℝ) ^ 3 + (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 + (n : ℝ) ^ 2 := by gcongr
    nlinarith
  rw [h1, h2] at h3
  linarith

lemma M0pos (n : ℕ) : 0 < M n 0 := by
  unfold M
  rw [Finset.sum_range_succ']
  have h0 : T n 0 = 1 := by simp [T]
  have : 0 ≤ ∑ k ∈ range n, (T n (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 0 := by
    apply Finset.sum_nonneg; intro k _; positivity
  rw [h0]; simp only [Nat.cast_one, pow_zero, mul_one] at this ⊢
  linarith

lemma lowQ (n : ℕ) (c : ℝ) (hc0 : 0 < c) (hc : c ^ 2 = ((n : ℝ) ^ 2 + n) / 2 + 1 / 4) :
    0 ≤ (M n 3 + M n 2) + 2 * c ^ 3 * M n 1 + (c ^ 3 - 2 * c ^ 4) * M n 0 := by
  set N : ℝ := (n : ℝ) ^ 2 + n with hN
  have hQ := toM n (fun k => (T n k : ℝ) * (((k : ℝ) + 1 / 2 - c) ^ 2 * ((k : ℝ) + 1 / 2)
      * ((k : ℝ) + 1 / 2 + 2 * c)))
    (c ^ 3 - 2 * c ^ 4 + c ^ 2 * N / 2 + N ^ 2 / 4) (2 * c ^ 3 - N - c ^ 2) (1 - N - c ^ 2) 2 1
    (fun k => by linear_combination 2 * (-((k : ℝ) ^ 2) - k + c ^ 2 / 2 + (N + 2 * c ^ 2 - 1 / 2) / 4) * (T n k : ℝ) * hc)
  have hnn : 0 ≤ ∑ k ∈ range (n + 1), (T n k : ℝ) * (((k : ℝ) + 1 / 2 - c) ^ 2 * ((k : ℝ) + 1 / 2)
      * ((k : ℝ) + 1 / 2 + 2 * c)) := by
    apply Finset.sum_nonneg; intro k _; positivity
  have e1 := E1 n
  have e2 := E2 n
  rw [← hN] at e1 e2
  have key : (c ^ 3 - 2 * c ^ 4 + c ^ 2 * N / 2 + N ^ 2 / 4) * M n 0 + (2 * c ^ 3 - N - c ^ 2) * M n 1
      + (1 - N - c ^ 2) * M n 2 + 2 * M n 3 + 1 * M n 4 =
      (M n 3 + M n 2) + 2 * c ^ 3 * M n 1 + (c ^ 3 - 2 * c ^ 4) * M n 0 := by
    linear_combination (1 / 2) * e2 + (-N / 2 - c ^ 2) * e1
  linarith

lemma upQ (n : ℕ) (c : ℝ) (hc0 : 0 < c) (hc : c ^ 2 = ((n : ℝ) ^ 2 + n) / 2 + 1 / 4) :
    M n 1 ≤ (c - 1 / 2) * M n 0 := by
  have hQ := toM n (fun k => (T n k : ℝ) * ((k : ℝ) + 1 / 2 - c) ^ 2)
    ((1 / 2 - c) ^ 2) (1 - 2 * c) 1 0 0 (fun k => by ring)
  have hnn : 0 ≤ ∑ k ∈ range (n + 1), (T n k : ℝ) * ((k : ℝ) + 1 / 2 - c) ^ 2 := by
    apply Finset.sum_nonneg; intro k _; positivity
  have e1 := E1 n
  have h : c * (2 * M n 1 - (2 * c - 1) * M n 0) ≤ 0 := by
    have : c * (2 * M n 1 - (2 * c - 1) * M n 0) = -((1 / 2 - c) ^ 2 * M n 0 + (1 - 2 * c) * M n 1
      + 1 * M n 2 + 0 * M n 3 + 0 * M n 4) + (M n 2 + M n 1 - ((n : ℝ) ^ 2 + n) / 2 * M n 0)
      + (((n : ℝ) ^ 2 + n) / 2 + 1 / 4 - c ^ 2) * M n 0 := by ring
    rw [this, e1, hc]; linarith
  have h2 : 2 * M n 1 - (2 * c - 1) * M n 0 ≤ 0 := by
    by_contra hh; rw [not_le] at hh; nlinarith
  linarith


lemma expM (n : ℕ) : expectedUpSteps n = M n 1 / M n 0 := by
  unfold expectedUpSteps M
  congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;> ring

lemma bound (n : ℕ) (hn : 1 ≤ n) :
    |expectedUpSteps n - Real.sqrt (1 / 2) * n| ≤ 4 := by
  set r := Real.sqrt (1 / 2) with hrdef
  have hr2 : r ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr7 : 7 / 10 ≤ r := by nlinarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set N : ℝ := (n : ℝ) ^ 2 + n with hN
  set c := Real.sqrt (N / 2 + 1 / 4) with hcdef
  have hc : c ^ 2 = N / 2 + 1 / 4 := Real.sq_sqrt (by positivity)
  have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hcr : r * n ≤ c := by
    by_contra h
    rw [not_le] at h
    nlinarith [mul_pos (sub_pos.2 h) (add_pos hc0 hc0)]
  have hcu : c ≤ r * n + 1 := by
    by_contra h
    rw [not_le] at h
    have : 0 < r * n + 1 := by positivity
    nlinarith [mul_pos (sub_pos.2 h) (add_pos this this)]
  have hM0 := M0pos n
  have hup := upQ n c hc0 hc
  have hlo := lowQ n c hc0 hc
  have hB := Bd n
  rw [← hN] at hB
  have hc3 : (r * n) ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by positivity) hcr 3
  have hrn3 : (r * n) ^ 3 = r * (n : ℝ) ^ 3 / 2 := by
    have : (r * n) ^ 3 = r * r ^ 2 * (n : ℝ) ^ 3 := by ring
    rw [this, hr2]; ring
  have hn2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
  have hK : (n : ℝ) * N ≤ c ^ 3 * (2 * c - 2 * (r * n) + 7) := by
    have h1 : 7 * c ^ 3 ≤ c ^ 3 * (2 * c - 2 * (r * n) + 7) := by
      have : 0 ≤ c ^ 3 := by positivity
      nlinarith
    have h2 : (n : ℝ) * N = (n : ℝ) ^ 3 + (n : ℝ) ^ 2 := by rw [hN]; ring
    have h3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
    nlinarith
  have hlow : (r * n - 4) * M n 0 ≤ M n 1 := by
    have hc3p : 0 < 2 * c ^ 3 := by positivity
    have : 2 * c ^ 3 * ((r * n - 4) * M n 0) ≤ 2 * c ^ 3 * M n 1 := by
      have e : 2 * c ^ 3 * ((r * n - 4) * M n 0) =
        (2 * c ^ 4 - c ^ 3 - c ^ 3 * (2 * c - 2 * (r * n) + 7)) * M n 0 := by ring
      rw [e]
      nlinarith
    exact le_of_mul_le_mul_left this hc3p
  rw [expM, abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hM0]; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hM0]; nlinarith

end OMA.A088617H

theorem OMA.solution : type_of% @OMA.S_oeis_a088617.main := by
  set r := Real.sqrt (1 / 2) with hrdef
  have hr0 : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have key : Filter.Tendsto (fun n : ℕ => OMA.S_oeis_a088617.expectedUpSteps n / (r * n) - 1)
      Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm' (a := fun n : ℕ => (4 / r) * (1 / (n : ℝ)))
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [Real.norm_eq_abs]
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hpos : 0 < r * n := by positivity
      rw [div_sub_one hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      have := OMA.A088617H.bound n hn
      have e : 4 / r * (1 / (n : ℝ)) * (r * n) = 4 := by field_simp
      rw [e]; exact this
    · simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (4 / r)
  have := key.add_const 1
  simpa using this
