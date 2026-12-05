import OMAStatements.S_oeis_a186425
import Mathlib

namespace GranvikTriangle

open Finset

/-- A coefficient shift with zero padding at negative indices. -/
def shift (f : ℕ → ℕ) (n i : ℕ) : ℕ := if i ≤ n then f (n-i) else 0

theorem shift_succ (f : ℕ → ℕ) (n i : ℕ) : shift f (n+1) (i+1) = shift f n i := by
  simp [shift]

/-- The contribution from column `k+1` to the antidiagonal at index `n+1`. -/
def entry : ℕ → ℕ → ℕ
  | 0 => fun _ => 1
  | k+1 => fun n => ∑ j ∈ range (k+1), shift (entry k) n (j+2)

theorem entry_support (k n : ℕ) (h : n < 2*k) : entry k n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [entry]
    apply sum_eq_zero
    intro j _
    unfold shift
    split
    · apply ih
      omega
    · rfl

theorem entry_difference (k n : ℕ) :
    entry (k+1) (n+1) + shift (entry k) n (k+2) =
      entry (k+1) n + shift (entry k) (n+1) 2 := by
  simp only [entry.eq_2]
  rw [sum_range_succ', sum_range_succ]
  simp only [show ∀ j : ℕ, j+1+2 = j+2+1 by omega, shift_succ]
  omega

def a (n : ℕ) : ℕ := ∑ k ∈ range (n+1), entry k n

def error (n : ℕ) : ℕ := ∑ k ∈ range (n+1), shift (entry k) n (k+3)

theorem sum_entry (n L : ℕ) (hL : n+1 ≤ L) : a n = ∑ k ∈ range L, entry k n := by
  unfold a
  apply sum_subset (range_mono hL)
  intro k _ hk
  have hkn : n+1 ≤ k := Nat.le_of_not_lt (fun h => hk (mem_range.mpr h))
  exact entry_support k n (by omega)

theorem recurrence (n : ℕ) : a (n+2) + error (n+2) = a (n+1) + a n := by
  let L := n+3
  have he (k : ℕ) : shift (entry k) (n+2) (k+3) = shift (entry k) (n+1) (k+2) := by
    exact shift_succ _ _ _
  have hstart (m : ℕ) (hm : m+1 ≤ L+1) :
      a m = (∑ k ∈ range L, entry (k+1) m)+1 := by
    rw [sum_entry m (L+1) hm, sum_range_succ']
    rfl
  have hd (k : ℕ) : shift (entry k) (n+2) 2 = entry k n := by simp [shift]
  have hs : (∑ k ∈ range L, entry (k+1) (n+2)) + error (n+2) =
      (∑ k ∈ range L, entry (k+1) (n+1)) + ∑ k ∈ range L, entry k n := by
    have hterm (k : ℕ) : entry (k+1) (n+2) + shift (entry k) (n+2) (k+3) =
        entry (k+1) (n+1) + entry k n := by
      rw [he, ← hd k]
      exact entry_difference k (n+1)
    have h := sum_congr (s₁ := range L) rfl (fun k _ => hterm k)
    simpa only [sum_add_distrib, error] using h
  rw [hstart (n+2) (by dsimp [L]; omega), hstart (n+1) (by dsimp [L]; omega),
    sum_entry n L (by dsimp [L]; omega)]
  omega

theorem entry_bound (k n : ℕ) : (entry k n : ℝ) ≤ (3/2:ℝ)^n*(4/3:ℝ)^k := by
  induction k generalizing n with
  | zero =>
    simp only [entry, Nat.cast_one, pow_zero, mul_one]
    exact one_le_pow₀ (by norm_num)
  | succ k ih =>
    rw [entry, Nat.cast_sum]
    have hsum : (∑ j ∈ range (k+1), (2/3:ℝ)^j) ≤ 3 := by
      rw [geom_sum_eq (by norm_num : (2/3:ℝ) ≠ 1)]
      have := pow_nonneg (by norm_num : (0:ℝ) ≤ 2/3) (k+1)
      norm_num [div_eq_mul_inv]
      linarith
    calc
      _ ≤ ∑ j ∈ range (k+1), (3/2:ℝ)^n*(4/3:ℝ)^k*(2/3:ℝ)^(j+2) := by
        apply sum_le_sum
        intro j _
        unfold shift
        split
        · rename_i hj
          refine (ih (n-(j+2))).trans (le_of_eq ?_)
          have hn : (3/2:ℝ)^n = (3/2:ℝ)^(n-(j+2))*(3/2:ℝ)^(j+2) := by
            rw [← pow_add, Nat.sub_add_cancel hj]
          rw [hn]
          have hp : (3/2:ℝ)^(j+2)*(2/3:ℝ)^(j+2) = 1 := by rw [← mul_pow]; norm_num
          linear_combination -(3/2:ℝ)^(n-(j+2))*(4/3:ℝ)^k*hp
        · push_cast
          positivity
      _ = ((3/2:ℝ)^n*(4/3:ℝ)^k*(2/3:ℝ)^2)* ∑ j ∈ range (k+1), (2/3:ℝ)^j := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [pow_add (2/3:ℝ)]
        ring
      _ ≤ ((3/2:ℝ)^n*(4/3:ℝ)^k*(2/3:ℝ)^2)*3 := by gcongr
      _ = _ := by rw [pow_succ]; norm_num; ring

theorem error_bound (n : ℕ) : (error n : ℝ) ≤ (8/3:ℝ)*(3/2:ℝ)^n := by
  rw [error, Nat.cast_sum]
  have hsum : (∑ k ∈ range (n+1), (8/9:ℝ)^k) ≤ 9 := by
    rw [geom_sum_eq (by norm_num : (8/9:ℝ) ≠ 1)]
    have := pow_nonneg (by norm_num : (0:ℝ) ≤ 8/9) (n+1)
    norm_num [div_eq_mul_inv]
    linarith
  calc
    _ ≤ ∑ k ∈ range (n+1), (3/2:ℝ)^n*(2/3:ℝ)^3*(8/9:ℝ)^k := by
      apply sum_le_sum
      intro k _
      unfold shift
      split
      · rename_i hk
        refine (entry_bound k (n-(k+3))).trans (le_of_eq ?_)
        have hn : (3/2:ℝ)^n = (3/2:ℝ)^(n-(k+3))*(3/2:ℝ)^(k+3) := by
          rw [← pow_add, Nat.sub_add_cancel hk]
        rw [hn]
        have hp : (2/3:ℝ)^3*(8/9:ℝ)^k = (2/3:ℝ)^(k+3)*(4/3:ℝ)^k := by
          rw [pow_add, show (8/9:ℝ)=(2/3)*(4/3) by norm_num, mul_pow]
          ring
        rw [mul_assoc ((3/2:ℝ)^(n-(k+3))*(3/2:ℝ)^(k+3)), hp]
        have hq : (3/2:ℝ)^(k+3)*(2/3:ℝ)^(k+3) = 1 := by rw [← mul_pow]; norm_num
        linear_combination -(3/2:ℝ)^(n-(k+3))*(4/3:ℝ)^k*hq
      · push_cast
        positivity
    _ = ((3/2:ℝ)^n*(2/3:ℝ)^3)*∑ k ∈ range (n+1), (8/9:ℝ)^k := (mul_sum ..).symm
    _ ≤ ((3/2:ℝ)^n*(2/3:ℝ)^3)*9 := by gcongr
    _ = _ := by norm_num; ring

end GranvikTriangle

namespace GranvikTriangle

open Finset

theorem antidiagonal_entry {T : ℕ → ℕ → ℕ}
    (hfirst : ∀ n : ℕ, 0 < n → T n 1 = 1)
    (houtside : ∀ n k : ℕ, n < k → T n k = 0)
    (hstep : ∀ n k : ℕ, 1 < k → k ≤ n →
      T n k = ∑ j ∈ range (k-1), T (n-(j+1)) (k-1))
    (k n : ℕ) (hkn : k ≤ n) : T (n+1-k) (k+1) = entry k n := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.sub_zero, entry]
    exact hfirst (n+1) (by omega)
  | succ k ih =>
    by_cases h : n < 2*(k+1)
    · rw [houtside _ _ (by omega), entry_support _ _ h]
    · rw [hstep _ _ (by omega) (by omega), entry]
      have hsize : k+1+1-1 = k+1 := by omega
      simp only [hsize]
      apply sum_congr rfl
      intro j hj
      have hjk := mem_range.mp hj
      rw [shift, if_pos (show j+2 ≤ n by omega), ← ih (n-(j+2)) (by omega)]
      congr 1
      omega

theorem antidiagonal {T : ℕ → ℕ → ℕ}
    (hfirst : ∀ n : ℕ, 0 < n → T n 1 = 1)
    (houtside : ∀ n k : ℕ, n < k → T n k = 0)
    (hstep : ∀ n k : ℕ, 1 < k → k ≤ n →
      T n k = ∑ j ∈ range (k-1), T (n-(j+1)) (k-1))
    (n : ℕ) : (∑ k ∈ range (n+1), T (n+1-k) (k+1)) = a n := by
  unfold a
  apply sum_congr rfl
  intro k hk
  exact antidiagonal_entry hfirst houtside hstep k n (by have := mem_range.mp hk; omega)

end GranvikTriangle

namespace GranvikTriangle

open Filter
open scoped Topology

noncomputable section

def r : ℝ := (Real.sqrt 5-1)/2

theorem r_bounds : (617/1000:ℝ) ≤ r ∧ r ≤ 619/1000 := by
  have h0 := Real.sqrt_nonneg (5:ℝ)
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  constructor
  · by_contra! h
    have hlo : Real.sqrt 5 ≤ 2234/1000 := by unfold r at h; linarith
    have := pow_le_pow_left₀ h0 hlo 2
    norm_num at this
  · by_contra! h
    have hhi : (2238/1000:ℝ) ≤ Real.sqrt 5 := by unfold r at h; linarith
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2238/1000) hhi 2
    norm_num at this

theorem r_pos : 0 < r := by linarith [r_bounds.1]

theorem r_lt_one : r < 1 := by linarith [r_bounds.2]

theorem r_equation : r+r^2 = 1 := by
  unfold r
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem inv_r : r⁻¹ = (1+Real.sqrt 5)/2 := by
  have hp : r*((1+Real.sqrt 5)/2) = 1 := by
    unfold r
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  exact inv_eq_of_mul_eq_one_right hp

def b (n : ℕ) : ℝ := r^n*(a n:ℝ)

def perturbation (n : ℕ) : ℝ := r^n*(error n:ℝ)

def rate : ℝ := 1857/2000

theorem b_nonneg (n : ℕ) : 0 ≤ b n := mul_nonneg (pow_nonneg r_pos.le _) (Nat.cast_nonneg _)

theorem perturbation_bound (n : ℕ) :
    0 ≤ perturbation n ∧ perturbation n ≤ (8/3:ℝ)*rate^n := by
  unfold perturbation
  refine ⟨mul_nonneg (pow_nonneg r_pos.le _) (Nat.cast_nonneg _),
    (mul_le_mul_of_nonneg_left (error_bound n) (pow_nonneg r_pos.le _)).trans ?_⟩
  rw [← mul_left_comm, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ (mul_nonneg r_pos.le (by norm_num))
  unfold rate
  linarith [r_bounds.2]

theorem normalized (n : ℕ) : b (n+2)+perturbation (n+2)=r*b (n+1)+r^2*b n := by
  have h : (a (n+2):ℝ)+(error (n+2):ℝ)=(a (n+1):ℝ)+(a n:ℝ) := by
    exact_mod_cast recurrence n
  unfold b perturbation
  rw [← mul_add, h, pow_succ r (n+1), pow_succ r n]
  ring

def state (n : ℕ) : ℝ := b (n+1)+r^2*b n

theorem state_step (n : ℕ) : state (n+1)+perturbation (n+2)=state n := by
  unfold state
  have h := normalized n
  linear_combination h + b (n+1)*r_equation

theorem difference_bound (n : ℕ) : |b (n+1)-b n| ≤ 16*rate^n := by
  have hr2 : r^2 ≤ 1/2 := by
    have := pow_le_pow_left₀ r_pos.le r_bounds.2 2
    linarith
  induction n with
  | zero =>
    have ha0 : a 0 = 1 := by decide +kernel
    have ha1 : a 1 = 1 := by decide +kernel
    rw [pow_zero, mul_one]
    change |b 1-b 0| ≤ 16
    simp only [b, ha0, ha1, Nat.cast_one, mul_one, pow_zero, pow_one]
    apply abs_le.mpr
    constructor <;> linarith [r_bounds.1, r_bounds.2]
  | succ n ih =>
    have h : b (n+2)-b (n+1) = -(r^2*(b (n+1)-b n)+perturbation (n+2)) := by
      linear_combination normalized n + b (n+1)*r_equation
    change |b (n+2)-b (n+1)| ≤ _
    rw [h, abs_neg]
    calc
      _ ≤ |r^2*(b (n+1)-b n)|+|perturbation (n+2)| := abs_add_le _ _
      _ ≤ r^2*(16*rate^n)+(8/3)*rate^(n+2) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg r), abs_of_nonneg (perturbation_bound _).1]
        exact add_le_add (mul_le_mul_of_nonneg_left ih (sq_nonneg r)) (perturbation_bound _).2
      _ = (16*r^2+(8/3)*rate^2)*rate^n := by rw [pow_add rate n 2]; ring
      _ ≤ 16*rate^(n+1) := by
        rw [pow_succ]
        have hcoef : 16*r^2+(8/3)*rate^2 ≤ 16*rate := by norm_num [rate]; linarith
        calc
          _ ≤ (16*rate)*rate^n := mul_le_mul_of_nonneg_right hcoef
            (pow_nonneg (by norm_num [rate] : 0 ≤ rate) n)
          _ = _ := by ring


end
end GranvikTriangle

namespace GranvikTriangle

open Finset Filter

noncomputable section

private theorem weighted_shift_sum (f : ℕ → ℕ) (L i : ℕ) :
    (∑ n ∈ range L, r^n*(shift f n i:ℝ)) = r^i*∑ n ∈ range (L-i), r^n*(f n:ℝ) := by
  induction i generalizing L with
  | zero => simp [shift]
  | succ i ih =>
    cases L with
    | zero => simp
    | succ L =>
      have hfirst : shift f 0 (i+1) = 0 := by simp [shift]
      rw [sum_range_succ', hfirst]
      simp only [Nat.cast_zero, mul_zero, add_zero, shift_succ, Nat.succ_sub_succ_eq_sub]
      calc
        _ = (∑ n ∈ range L, r^n*(shift f n i:ℝ))*r := by
          rw [sum_mul]
          apply sum_congr rfl
          intro n _
          rw [pow_succ]
          ring
        _ = _ := by rw [ih, pow_succ]; ring

private theorem weighted_shift_le (f : ℕ → ℕ) (L i : ℕ) :
    (∑ n ∈ range L, r^n*(shift f n i:ℝ)) ≤ r^i*∑ n ∈ range L, r^n*(f n:ℝ) := by
  rw [weighted_shift_sum]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg r_pos.le _)
  apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le ..))
  intro n _ _
  exact mul_nonneg (pow_nonneg r_pos.le _) (Nat.cast_nonneg _)

def product : ℕ → ℝ
  | 0 => 1
  | k+1 => product k*(1-r^(k+1))

private theorem product_nonneg (k : ℕ) : 0 ≤ product k := by
  induction k with
  | zero => simp [product]
  | succ k ih =>
    rw [product]
    exact mul_nonneg ih (sub_nonneg.mpr (pow_le_one₀ r_pos.le r_lt_one.le))

private theorem product_antitone : Antitone product := by
  apply antitone_nat_of_succ_le
  intro k
  rw [product]
  apply mul_le_of_le_one_right (product_nonneg k)
  linarith [pow_nonneg r_pos.le (k+1)]

private theorem scaled_geometric_sum (k : ℕ) :
    (∑ j ∈ range k, r^(j+2)) = 1-r^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, pow_succ r k, pow_add r k 2]
    linear_combination r^k*r_equation

private theorem weighted_entry_bound (k L : ℕ) :
    (∑ n ∈ range L, r^n*(entry k n:ℝ)) ≤ product k/(1-r) := by
  induction k with
  | zero =>
    simp only [entry, Nat.cast_one, mul_one, product]
    rw [geom_sum_eq r_lt_one.ne]
    have h : (r^L-1)/(r-1) = (1-r^L)/(1-r) := by
      field_simp [sub_ne_zero.mpr r_lt_one.ne, (sub_pos.mpr r_lt_one).ne']
      ring
    rw [h]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg r_pos.le L]) (by linarith [r_lt_one])
  | succ k ih =>
    calc
      _ = ∑ j ∈ range (k+1), ∑ n ∈ range L, r^n*(shift (entry k) n (j+2):ℝ) := by
        simp only [entry.eq_2, Nat.cast_sum, mul_sum]
        exact sum_comm
      _ ≤ ∑ j ∈ range (k+1), r^(j+2)*(product k/(1-r)) := by
        apply sum_le_sum
        intro j _
        exact (weighted_shift_le _ _ _).trans (mul_le_mul_of_nonneg_left ih (pow_nonneg r_pos.le _))
      _ = _ := by rw [← sum_mul, scaled_geometric_sum, product]; ring

private theorem sum_perturbation (L : ℕ) :
    (∑ n ∈ range L, perturbation n) ≤ 1-product L := by
  have hpad (n : ℕ) (hn : n ∈ range L) : error n = ∑ k ∈ range L, shift (entry k) n (k+3) := by
    unfold error
    apply sum_subset (range_mono (mem_range.mp hn))
    intro k _ hk
    have hkn := Nat.le_of_not_lt (fun h => hk (mem_range.mpr h))
    simp [shift, show ¬k+3 ≤ n by omega]
  calc
    _ = ∑ k ∈ range L, ∑ n ∈ range L, r^n*(shift (entry k) n (k+3):ℝ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro n hn
      rw [perturbation, hpad n hn, Nat.cast_sum, mul_sum]
    _ ≤ ∑ k ∈ range L, r^(k+1)*product k := by
      apply sum_le_sum
      intro k _
      have hpow : r^(k+3) = r^(k+1)*(1-r) := by rw [pow_add r (k+1) 2]; rw [show r^2=1-r by linarith [r_equation]]
      calc
        _ ≤ r^(k+3)*(∑ n ∈ range L, r^n*(entry k n:ℝ)) := weighted_shift_le _ _ _
        _ ≤ r^(k+3)*(product k/(1-r)) := by
          exact mul_le_mul_of_nonneg_left (weighted_entry_bound _ _) (pow_nonneg r_pos.le _)
        _ = _ := by
          rw [hpow]
          field_simp [(sub_pos.mpr r_lt_one).ne']
    _ = _ := by
      clear hpad
      induction L with
      | zero => simp [product]
      | succ L ih => rw [sum_range_succ, ih, product]; ring

private theorem state_plus_perturbations (n : ℕ) :
    state n + ∑ m ∈ range (n+2), perturbation m = 1 := by
  induction n with
  | zero =>
    have ha0 : a 0 = 1 := by decide +kernel
    have ha1 : a 1 = 1 := by decide +kernel
    have he0 : error 0 = 0 := by decide +kernel
    have he1 : error 1 = 0 := by decide +kernel
    change state 0 + (∑ m ∈ range 2, perturbation m) = 1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      state, b, perturbation, ha0, ha1, he0, he1, Nat.cast_zero, Nat.cast_one,
      pow_zero, pow_one, mul_zero, mul_one, add_zero]
    exact r_equation
  | succ n ih =>
    rw [sum_range_succ]
    linear_combination state_step n + ih

private theorem product_lower (k : ℕ) : (1/32:ℝ) ≤ product k := by
  have hr : r ≤ 2/3 := by linarith [r_bounds.2]
  have hr2 : r^2 ≤ (2/3:ℝ)^2 := pow_le_pow_left₀ r_pos.le hr 2
  have hr3 : r^3 ≤ (2/3:ℝ)^3 := pow_le_pow_left₀ r_pos.le hr 3
  have hp3 : (1/12:ℝ) ≤ product 3 := by
    change (1/12:ℝ) ≤ 1*(1-r^1)*(1-r^2)*(1-r^3)
    have h1 : (1/3:ℝ) ≤ 1-r^1 := by rw [pow_one]; linarith
    have h2 : (1/2:ℝ) ≤ 1-r^2 := by linarith
    have h3 : (1/2:ℝ) ≤ 1-r^3 := by linarith
    calc
      (1/12:ℝ) = 1*(1/3)*(1/2)*(1/2) := by norm_num
      _ ≤ 1*(1-r^1)*(1-r^2)*(1-r^3) := by gcongr
  by_cases hk : k ≤ 3
  · exact (by norm_num : (1/32:ℝ) ≤ 1/12).trans (hp3.trans (product_antitone hk))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
  let R (n : ℕ) := r^(n+1)/(1-r)
  have hR (n : ℕ) : R (n+1)+r^(n+1)=R n := by
    dsimp [R]
    rw [pow_succ r (n+1)]
    field_simp [(sub_pos.mpr r_lt_one).ne']
    ring
  have hR3 : R 3 = r^2 := by
    change r^4/(1-r) = r^2
    rw [← show r^2=1-r by linarith [r_equation], show (4:ℕ)=2+2 by decide, pow_add]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ r_pos.ne')
  have htail (m : ℕ) : product 3*(1-R 3) ≤ product (3+m)-product 3*R (3+m) := by
    induction m with
    | zero => simp only [Nat.add_zero]; ring_nf; rfl
    | succ m ih =>
      apply ih.trans
      have hm := product_antitone (show 3 ≤ 3+m by omega)
      have hx := mul_le_mul_of_nonneg_right hm (pow_nonneg r_pos.le (3+m+1))
      change _ ≤ product ((3+m)+1)-product 3*R ((3+m)+1)
      have hstep : product ((3+m)+1) = product (3+m)*(1-r^(3+m+1)) := rfl
      rw [hstep]
      linear_combination hx + product 3*hR (3+m)
  have hpos : 0 ≤ R (3+m) := div_nonneg (pow_nonneg r_pos.le _) (by linarith [r_lt_one])
  have h1 : (1/2:ℝ) ≤ 1-R 3 := by rw [hR3]; linarith
  have hmul := mul_le_mul hp3 h1 (by norm_num : (0:ℝ) ≤ 1/2) (product_nonneg 3)
  linarith [htail m, mul_nonneg (product_nonneg 3) hpos]

theorem eventual_state_lower : ∀ᶠ n : ℕ in atTop, (1/32:ℝ) ≤ state n := by
  apply Eventually.of_forall
  intro n
  linarith [state_plus_perturbations n, sum_perturbation (n+2), product_lower (n+2)]

end
end GranvikTriangle

namespace GranvikTriangle

open Filter
open scoped Topology

noncomputable section

theorem eventual_b_lower : ∀ᶠ n : ℕ in atTop, (1/128:ℝ) ≤ b n := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num [rate] : 0 ≤ rate)
    (by norm_num [rate] : rate < 1)).const_mul (16:ℝ)
  rw [mul_zero] at ht
  filter_upwards [eventual_state_lower, ht.eventually_lt_const (by norm_num : (0:ℝ)<1/64)] with n hs hd
  have hd' := (abs_le.mp (difference_bound n)).2.trans hd.le
  have hr2 := pow_le_one₀ r_pos.le r_lt_one.le (n := 2)
  have hm := mul_le_of_le_one_left (b_nonneg n) hr2
  unfold state at hs
  linarith

theorem ratio_b : Tendsto (fun n : ℕ => b (n+1)/b n) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num [rate] : 0 ≤ rate)
    (by norm_num [rate] : rate < 1)).const_mul (16:ℝ)
  rw [mul_zero] at ht
  filter_upwards [eventual_b_lower, ht.eventually_lt_const (show 0 < ε/128 by positivity)] with n hb hd
  have hb0 : 0 < b n := by linarith
  rw [Real.dist_eq, show b (n+1)/b n-1=(b (n+1)-b n)/b n by field_simp [hb0.ne'],
    abs_div, abs_of_pos hb0, div_lt_iff₀ hb0]
  have hmul := mul_le_mul_of_nonneg_left hb hε.le
  exact (difference_bound n).trans_lt (hd.trans_le (by linarith))

theorem ratio : Tendsto (fun n : ℕ => (a (n+1):ℝ)/a n) atTop (𝓝 ((1+Real.sqrt 5)/2)) := by
  have h := ratio_b.const_mul r⁻¹
  rw [mul_one] at h
  rw [← inv_r]
  convert h using 1
  ext n
  change (a (n+1):ℝ)/a n = r⁻¹*(r^(n+1)*(a (n+1):ℝ)/(r^n*(a n:ℝ)))
  by_cases hz : (a n:ℝ) = 0
  · simp [hz]
  · rw [pow_succ]
    field_simp [r_pos.ne', hz]



end
end GranvikTriangle

theorem OMA.solution : type_of% @OMA.S_oeis_a186425.main := by
  intro T hfirst houtside hstep
  dsimp only
  simp only [GranvikTriangle.antidiagonal hfirst houtside hstep]
  exact GranvikTriangle.ratio
