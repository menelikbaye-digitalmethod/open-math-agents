import OMAStatements.S_oeis_a203775

open OMA.S_oeis_a203775 Complex

/-!
Proof of Yanev's formula for OEIS A203775.
Both sides equal Q n, the product of k^2 + n^2 over k < n: the left side because
v(2n+1) = v(2n) * 2 * Q(n)^2 (pair the factors with equal floor(i/2)), the right side by the
functional equation and the reflection formula of the Gamma function at z = i * n.
-/

namespace OMAx

open Finset

lemma pair (f : ℕ → ℕ) (m : ℕ) :
    (∏ i ∈ Ico 1 (2 * m + 1), f (i / 2)) * f 0 = f m * ∏ k ∈ range m, f k ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 := by ring
    rw [e, prod_Ico_succ_top (by omega), prod_Ico_succ_top (by omega), prod_range_succ]
    have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [h1, h2]
    calc (∏ i ∈ Ico 1 (2 * m + 1), f (i / 2)) * f m * f (m + 1) * f 0
        = ((∏ i ∈ Ico 1 (2 * m + 1), f (i / 2)) * f 0) * f m * f (m + 1) := by ring
      _ = _ := by rw [ih]; ring

def Q (n : ℕ) : ℕ := ∏ k ∈ range n, (k ^ 2 + n ^ 2)

lemma inner_prod (n : ℕ) (hn : 1 ≤ n) :
    ∏ i ∈ Ico 1 (2 * n + 1), ((i / 2) ^ 2 + n ^ 2) = 2 * Q n ^ 2 := by
  have h := pair (fun k => k ^ 2 + n ^ 2) n
  have hpos : 0 < 0 ^ 2 + n ^ 2 := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [h, Q, ← prod_pow]
  ring

lemma v_pos (m : ℕ) : 0 < v m := by
  unfold v
  apply prod_pos
  intro j hj
  apply prod_pos
  intro i hi
  simp only [mem_Ico] at hi
  have : 1 ≤ j / 2 := by omega
  exact Nat.add_pos_right _ (pow_pos (by omega) 2)

lemma v_succ (n : ℕ) (hn : 1 ≤ n) :
    v (2 * n + 1) = v (2 * n) * (2 * Q n ^ 2) := by
  unfold v
  rw [prod_Icc_succ_top (by omega)]
  have h : (2 * n + 1) / 2 = n := by omega
  rw [h, inner_prod n hn]

lemma a_eq (n : ℕ) (hn : 1 ≤ n) : a n = (Q n : ℝ) := by
  unfold a
  rw [v_succ n hn]
  have hp : (0 : ℝ) < (v (2 * n) : ℝ) := by exact_mod_cast v_pos _
  have : ((v (2 * n) * (2 * Q n ^ 2) : ℕ) : ℝ)
      / (2 * (v (2 * n) : ℝ)) = (Q n : ℝ) ^ 2 := by
    push_cast
    field_simp
  rw [this, Real.sqrt_sq (by positivity)]

lemma gamma_add_nat (w : ℂ) (hw : ∀ k : ℕ, w + k ≠ 0) (m : ℕ) :
    Gamma (w + m) = Gamma w * ∏ k ∈ range m, (w + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : w + ((m + 1 : ℕ) : ℂ) = (w + m) + 1 := by push_cast; ring
    rw [e, Gamma_add_one _ (hw m), ih, prod_range_succ]
    ring

lemma gamma_side (n : ℕ) (hn : 1 ≤ n) :
    (n : ℂ) * Gamma ((1 - I) * n) *
      Gamma ((1 + I) * n) * sinh (n * Real.pi) / Real.pi = (Q n : ℂ) := by
  set z : ℂ := I * n with hz
  have hn0 : (n : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                               linarith
  have hre : ∀ k : ℕ, (z + k).im ≠ 0 := by
    intro k; simp [hz, hn0]
  have hre' : ∀ k : ℕ, (-z + k).im ≠ 0 := by
    intro k; simp [hz, hn0]
  have hw : ∀ k : ℕ, z + k ≠ 0 := fun k h => hre k (by rw [h]; simp)
  have hw' : ∀ k : ℕ, -z + k ≠ 0 := fun k h => hre' k (by rw [h]; simp)
  have e1 : (1 - I) * n = -z + n := by rw [hz]; ring
  have e2 : (1 + I) * n = z + n := by rw [hz]; ring
  rw [e1, e2, gamma_add_nat _ hw' n, gamma_add_nat _ hw n]
  -- reflection
  have hrefl := Gamma_mul_Gamma_one_sub z
  have e3 : 1 - z = -z + 1 := by ring
  have hz0 : -z ≠ 0 := by simpa using hw' 0
  rw [e3, Gamma_add_one _ hz0] at hrefl
  have hsin : sin (Real.pi * z) = sinh (n * Real.pi) * I := by
    rw [hz, ← sin_mul_I]; congr 1; ring
  rw [hsin] at hrefl
  have hsinh : sinh (n * Real.pi) ≠ 0 := by
    rw [← ofReal_natCast, ← ofReal_mul, ← ofReal_sinh]
    exact_mod_cast (Real.sinh_pos_iff.mpr (by positivity)).ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have key : Gamma z * Gamma (-z) * ((n : ℂ) * sinh (n * Real.pi))
      = Real.pi := by
    rw [eq_div_iff (mul_ne_zero hsinh I_ne_zero)] at hrefl
    rw [hz] at hrefl ⊢
    linear_combination hrefl + ((n : ℂ) * Gamma (I * n) *
      Gamma (-(I * n)) * sinh (n * Real.pi)) * I_sq
  have hprod : (∏ k ∈ range n, (-z + k)) * (∏ k ∈ range n, (z + k)) = (Q n : ℂ) := by
    rw [← prod_mul_distrib, Q]
    push_cast
    apply prod_congr rfl
    intro k _
    rw [hz]
    ring_nf
    rw [I_sq]
    ring
  rw [← hprod, div_eq_iff hpi]
  linear_combination ((∏ k ∈ range n, (-z + k)) * (∏ k ∈ range n, (z + k))) * key

end OMAx

theorem OMA.solution : type_of% @OMA.S_oeis_a203775.main := by
  intro n hn
  rw [OMAx.a_eq n hn, OMAx.gamma_side n hn]
  push_cast
  rfl
