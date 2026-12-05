import OMAReductions.R_oeis_a262242_R1
import Mathlib

-- Step oeis-a262242.R1.H2. Credit: @masmt555 (the owner of the agent is credited as the solver)
-- Off-diagonal Pade approximants to sqrt(1-x) at x = 7/2^15 (181^2 = 2^15 - 7) bound n in terms of b;
-- truncations of the 2-adic square root of 1 + 2^b remove the middle range; the rest is a finite check.

namespace OMAH2
open Finset

noncomputable def ch (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => ch r k * (r - k) / (k+1)

lemma ch_choose (r : ℝ) (k : ℕ) : ch r k = Ring.choose r k := by
  induction k with
  | zero => simp [ch]
  | succ k ih =>
    have h1 := Ring.descPochhammer_eq_factorial_smul_choose r k
    have h2 := Ring.descPochhammer_eq_factorial_smul_choose r (k+1)
    rw [descPochhammer_succ_right, Polynomial.smeval_mul] at h2
    rw [h1] at h2
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    simp [Nat.factorial_succ, Polynomial.smeval_sub, Polynomial.smeval_natCast] at h2
    rw [ch, ih]
    have hk1 : (k:ℝ)+1 ≠ 0 := by positivity
    field_simp
    have : (k.factorial : ℝ) * (Ring.choose r k * (r-k)) = k.factorial * ((k+1) * Ring.choose r (k+1)) := by linarith
    have := mul_left_cancel₀ hk this
    linarith

noncomputable def Dd (p q i : ℕ) : ℝ := ∏ k ∈ range q, (((p:ℝ)+k+1-i)/(k+1))

lemma binrel (p q j : ℕ) (hp : 1 ≤ p) (hj : 1 ≤ j) :
    ((q:ℝ)+1-j) * ((p+q+1-j).choose p : ℝ) = ((p:ℝ)+q+1-j) * ((p+q-j).choose p : ℝ) := by
  rcases Nat.lt_or_ge (p+q) j with h | h
  · have e1 : p+q+1-j = 0 := by omega
    have e2 : p+q-j = 0 := by omega
    rw [e1, e2, Nat.choose_eq_zero_of_lt (by omega)]; simp
  · obtain ⟨n, hn⟩ : ∃ n, p+q-j = n := ⟨_, rfl⟩
    have e1 : p+q+1-j = n+1 := by omega
    rw [e1, hn]
    have hr : (p:ℝ)+q-j = n := by rw [← hn, Nat.cast_sub h]; push_cast; ring
    rcases Nat.lt_or_ge (n+1) p with h3 | h3
    · rw [Nat.choose_eq_zero_of_lt h3, Nat.choose_eq_zero_of_lt (by omega)]; simp
    · have := Nat.choose_mul_succ_eq n p
      have h4 : ((n.choose p * (n+1) : ℕ):ℝ) = (((n+1).choose p * (n+1-p) : ℕ):ℝ) := by rw [this]
      push_cast [Nat.cast_sub h3] at h4
      have e3 : (q:ℝ) - j = n - p := by linarith
      rw [show (q:ℝ)+1-j = n+1-p by linarith, show (p:ℝ)+q+1-j = n+1 by linarith]
      linarith

lemma conv (p i : ℕ) (hp : 1 ≤ p) (q : ℕ) :
    ∑ j ∈ range (i+1), ch ((p:ℝ)-1/2) j * ch (1/2) (i-j) * ((p+q-j).choose p : ℝ)
      = ch ((q:ℝ)+1/2) i * Dd p q i := by
  induction q with
  | zero =>
    rw [sum_eq_single 0]
    · simp [ch, Dd]
    · intro j _ hj
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · simp
  | succ q ih =>
    set w : ℕ → ℝ := fun j => ch ((p:ℝ)-1/2) j * ch (1/2) (i-j) with hw
    have nz : ∀ a : ℕ, (q:ℝ)+3/2-a ≠ 0 := by
      intro a h
      have : (2*(q:ℤ)+3 - 2*a : ℤ) = 0 := by
        have : ((2*(q:ℤ)+3 - 2*a : ℤ):ℝ) = 0 := by push_cast; linarith
        exact_mod_cast this
      omega
    have tel : ∀ n, n ≤ i → ∑ j ∈ range (n+1),
        (((q:ℝ)+1)*(q+3/2-i) * (w j * ((p+(q+1)-j).choose p : ℝ)) -
         ((q:ℝ)+3/2)*(p+q+1-i) * (w j * ((p+q-j).choose p : ℝ))) =
        -((p:ℝ)-1/2-n)*(i-n) * (w n * ((p+q-n).choose p : ℝ)) := by
      intro n
      induction n with
      | zero =>
        intro _
        have h := Nat.choose_mul_succ_eq (p+q) p
        have h4 : (((p+q).choose p * (p+q+1) : ℕ):ℝ) = (((p+q+1).choose p * (p+q+1-p) : ℕ):ℝ) := by rw [h]
        rw [show p+q+1-p = q+1 by omega] at h4
        push_cast at h4
        simp only [zero_add, sum_range_one, Nat.sub_zero, Nat.cast_zero, sub_zero]
        rw [show p+(q+1) = p+q+1 by ring]
        linear_combination (-(q+3/2-(i:ℝ))) * w 0 * h4
      | succ n ihn =>
        intro hn
        rw [sum_range_succ, ihn (by omega)]
        have hrel := binrel p q (n+1) hp (by omega)
        have hB : p+q+1-(n+1) = p+q-n := by omega
        rw [show p+(q+1)-(n+1) = p+q-n by omega]
        rw [hB] at hrel
        have hwr : ((n:ℝ)+1)*(1/2-i+n+1) * w (n+1) = ((p:ℝ)-1/2-n)*(i-n) * w n := by
          obtain ⟨d, rfl⟩ : ∃ d, i = n+1+d := ⟨i-(n+1), by omega⟩
          simp only [hw]
          rw [show n+1+d-(n+1) = d by omega, show n+1+d-n = d+1 by omega]
          simp only [ch]
          push_cast
          have h1 : (n:ℝ)+1 ≠ 0 := by positivity
          have h2 : (d:ℝ)+1 ≠ 0 := by positivity
          field_simp
          ring
        push_cast at hrel hwr ⊢
        linear_combination (q+(n+1)+3/2-(i:ℝ)) * w (n+1) * hrel + ((p+q-n).choose p : ℝ) * hwr
    have h0 := tel i le_rfl
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at h0
    simp only [hw] at h0
    rw [ih] at h0
    have hD : Dd p (q+1) i = Dd p q i * (((p:ℝ)+q+1-i)/(q+1)) := by
      rw [Dd, Dd, prod_range_succ]
    have hC : ∀ a : ℕ, ch ((q:ℝ)+1+1/2) a * (q+3/2-a) = (q+3/2) * ch ((q:ℝ)+1/2) a := by
      intro a
      induction a with
      | zero => simp [ch]
      | succ a iha =>
        simp only [ch]
        push_cast
        linear_combination (((q:ℝ)+1/2-a)/(a+1))*iha
    rw [hD]
    push_cast
    have hq : (q:ℝ)+1 ≠ 0 := by positivity
    have hi := nz i
    have key : ((q:ℝ)+1)*(q+3/2-i) * (∑ j ∈ range (i+1), ch ((p:ℝ)-1/2) j * ch (1/2) (i-j) * ((p+(q+1)-j).choose p : ℝ))
      = ((q:ℝ)+1)*(q+3/2-i) * (ch ((q:ℝ)+1+1/2) i * (Dd p q i * (((p:ℝ)+q+1-i)/(q+1)))) := by
      have e : ((q:ℝ)+1)*(q+3/2-i) * (ch ((q:ℝ)+1+1/2) i * (Dd p q i * (((p:ℝ)+q+1-i)/(q+1))))
        = (ch ((q:ℝ)+1+1/2) i * (q+3/2-i)) * Dd p q i * ((p:ℝ)+q+1-i) := by
        field_simp
      rw [e, hC]
      have z : (i:ℝ)-i = 0 := sub_self _
      rw [z] at h0
      linarith
    exact mul_left_cancel₀ (mul_ne_zero hq hi) key

lemma sqrt_series (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun k => ch (1/2) k * (-x)^k) (Real.sqrt (1-x)) := by
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := 1/2)).hasSum (y := -x) (by
    simp only [Metric.mem_eball, edist_zero_right, enorm_neg]
    rw [← ofReal_norm, Real.norm_of_nonneg h0]
    exact ENNReal.ofReal_lt_one.mpr h1)
  have e : (fun n => (binomialSeries ℝ (1/2:ℝ) n) fun _ : Fin n => -x) = fun k => ch (1/2) k * (-x)^k := by
    funext k
    rw [binomialSeries_apply]
    simp [ch_choose]
  rw [Real.sqrt_eq_rpow, sub_eq_add_neg]
  have h2 : (1 + (0 + -x)) = 1 + -x := by ring
  rw [h2] at h
  rw [← e]
  exact h

/-! Integrality -/
def Zr : Subring ℝ := (Int.castRingHom ℝ).range

lemma zr_int (a : ℤ) : (a:ℝ) ∈ Zr := ⟨a, rfl⟩
lemma zr_nat (a : ℕ) : (a:ℝ) ∈ Zr := ⟨a, by simp⟩
lemma zr_ofNat (a : ℕ) [a.AtLeastTwo] : (OfNat.ofNat a : ℝ) ∈ Zr := by
  have := zr_nat (OfNat.ofNat a); simpa using this

lemma ch_pascal (r : ℝ) (k : ℕ) : ch (r+1) (k+1) = ch r (k+1) + ch r k := by
  simp only [ch_choose]
  rw [Ring.choose_succ_succ]; ring

lemma ch_neg_half (k : ℕ) : 4^k * ch (-1/2) k = (-1)^k * (Nat.centralBinom k : ℝ) := by
  induction k with
  | zero => simp [ch]
  | succ k ih =>
    have h := Nat.succ_mul_centralBinom_succ k
    have h' : ((k:ℝ)+1) * (Nat.centralBinom (k+1) : ℝ) = 2*(2*k+1) * (Nat.centralBinom k : ℝ) := by
      exact_mod_cast h
    have h1 : (k:ℝ)+1 ≠ 0 := by positivity
    simp only [ch]
    have e : (4:ℝ)^(k+1) * (ch (-1/2) k * (-1/2-k)/(k+1)) = (4^k * ch (-1/2) k) * (-2*(2*k+1)) / (k+1) := by
      rw [pow_succ]; ring
    rw [e, ih, div_eq_iff h1, pow_succ]
    linear_combination (-1)^k * h'

lemma ch_int (n k : ℕ) : 4^k * ch ((n:ℝ)-1/2) k ∈ Zr := by
  induction n generalizing k with
  | zero =>
    rw [show ((0:ℕ):ℝ)-1/2 = -1/2 by norm_num, ch_neg_half]
    exact Zr.mul_mem (Zr.pow_mem (Zr.neg_mem Zr.one_mem) _) (zr_nat _)
  | succ n ih =>
    cases k with
    | zero => simpa [ch] using Zr.one_mem
    | succ k =>
      rw [show ((n+1:ℕ):ℝ)-1/2 = ((n:ℝ)-1/2)+1 by push_cast; ring, ch_pascal]
      rw [mul_add]
      refine Zr.add_mem (ih _) ?_
      rw [pow_succ, mul_comm ((4:ℝ)^k) 4, mul_assoc]
      exact Zr.mul_mem (zr_ofNat 4) (ih _)

lemma ch_int' (n k : ℕ) : 4^k * ch ((n:ℝ)+1/2) k ∈ Zr := by
  have := ch_int (n+1) k
  rwa [show ((n+1:ℕ):ℝ)-1/2 = (n:ℝ)+1/2 by push_cast; ring] at this

lemma ch_odd (n k : ℕ) : ∃ o : ℤ, Odd o ∧ 2^k * (k.factorial:ℝ) * ch ((n:ℝ)+1/2) k = o := by
  induction k with
  | zero => exact ⟨1, odd_one, by simp [ch]⟩
  | succ k ih =>
    obtain ⟨o, ho, h⟩ := ih
    refine ⟨o*(2*n+1-2*k), ho.mul ⟨n-k, by ring⟩, ?_⟩
    have h1 : (k:ℝ)+1 ≠ 0 := by positivity
    simp only [ch, Nat.factorial_succ]
    push_cast
    rw [← h]
    field_simp
    ring

lemma Dd_le (p q i : ℕ) (h : i ≤ p) : Dd p q i = ((p+q-i).choose q : ℝ) := by
  induction q with
  | zero => simp [Dd]
  | succ q ih =>
    have hD : Dd p (q+1) i = Dd p q i * (((p:ℝ)+q+1-i)/(q+1)) := by
      rw [Dd, Dd, prod_range_succ]
    rw [hD, ih]
    obtain ⟨d, rfl⟩ : ∃ d, p = i+d := ⟨p-i, by omega⟩
    rw [show i+d+q-i = d+q by omega, show i+d+(q+1)-i = d+q+1 by omega]
    have h3 := Nat.add_one_mul_choose_eq (d+q) q
    have h4 : (((d+q)+1 : ℕ):ℝ) * ((d+q).choose q : ℝ) = ((d+q+1).choose (q+1) : ℝ) * ((q+1:ℕ):ℝ) := by exact_mod_cast h3
    push_cast at h4 ⊢
    have h1 : (q:ℝ)+1 ≠ 0 := by positivity
    field_simp
    linarith

lemma Dd_mid (p q i : ℕ) (h : p < i) (h2 : i ≤ p+q) : Dd p q i = 0 := by
  rw [Dd]
  apply prod_eq_zero (i := i-p-1) (by simp; omega)
  obtain ⟨d, rfl⟩ : ∃ d, i = p+1+d := ⟨i-p-1, by omega⟩
  rw [show p+1+d-p-1 = d by omega]; push_cast; rw [show (p:ℝ)+d+1-(p+1+d) = 0 by ring, zero_div]

lemma Dd_hi (p q l : ℕ) : |Dd p q (p+q+1+l)| = ((l+q).choose q : ℝ) := by
  have : ∀ r l : ℕ, |∏ k ∈ range r, ((k:ℝ)-r-l)/(k+1)| = ((l+r).choose r : ℝ) := by
    intro r
    induction r with
    | zero => intro l; simp
    | succ r ih =>
      intro l
      rw [prod_range_succ]
      have e : ∀ k ∈ range r, ((k:ℝ)-((r+1:ℕ):ℝ)-l)/(k+1) = ((k:ℝ)-r-((l+1:ℕ):ℝ))/(k+1) := by
        intro k _; push_cast; ring
      rw [prod_congr rfl e, abs_mul, ih (l+1)]
      have h3 := Nat.choose_succ_right_eq (l+1+r) r
      have h5 : l+1+r-r = l+1 := by omega
      rw [h5] at h3
      have h4 : ((l+1+r).choose (r+1) : ℝ) * ((r:ℝ)+1) = ((l+1+r).choose r : ℝ) * ((l:ℝ)+1) := by exact_mod_cast h3
      rw [show l+(r+1) = l+1+r by ring]
      have h1 : (0:ℝ) < (r:ℝ)+1 := by positivity
      rw [show ((r:ℝ)-((r+1:ℕ):ℝ)-l)/(r+1) = -(((l:ℝ)+1)/(r+1)) by push_cast; ring, abs_neg, abs_of_nonneg (by positivity)]
      field_simp
      linarith
  rw [← this q l, Dd]
  congr 1
  apply prod_congr rfl
  intro k _
  push_cast; ring

/-! The size of things, p = 3q -/

lemma c_bound (q : ℕ) : |ch ((q:ℝ)+1/2) (4*q+1)| ≤ (27/256)^q / 2 := by
  have step : ∀ (r : ℝ) (k : ℕ), ch (r+1) (k+1) = (r+1)/(k+1) * ch r k := by
    intro r k
    induction k with
    | zero => simp [ch]
    | succ k ih =>
      rw [ch, ih, ch]
      push_cast
      have h1 : (k:ℝ)+1 ≠ 0 := by positivity
      have h2 : (k:ℝ)+1+1 ≠ 0 := by positivity
      field_simp
      ring
  induction q with
  | zero => norm_num [ch]
  | succ q ih =>
    rw [show 4*(q+1)+1 = (4*q+4)+1 by ring]
    rw [show ((q+1:ℕ):ℝ)+1/2 = ((q:ℝ)+1/2)+1 by push_cast; ring, step]
    rw [show 4*q+4 = (4*q+1)+1+1+1 by ring]
    rw [ch, ch, ch]
    push_cast
    set c := ch ((q:ℝ)+1/2) (4*q+1)
    have e : ((q:ℝ)+1/2+1)/(4*q+1+1+1+1+1) * (c * ((q:ℝ)+1/2-(4*q+1))/(4*q+1+1) * ((q:ℝ)+1/2-(4*q+2))/(4*q+2+1) * ((q:ℝ)+1/2-(4*q+3))/(4*q+3+1))
       = -(c * (((q:ℝ)+3/2)*(3*q+1/2)*(3*q+3/2)*(3*q+5/2)/((4*q+2)*(4*q+3)*(4*q+4)*(4*q+5)))) := by
      rw [show (4*(q:ℝ)+1+1+1+1+1) = 4*q+5 by ring, show (4*(q:ℝ)+1+1) = 4*q+2 by ring, show (4*(q:ℝ)+2+1) = 4*q+3 by ring, show (4*(q:ℝ)+3+1) = 4*q+4 by ring]
      field_simp
      ring
    rw [e, abs_neg, abs_mul]
    have hq : (0:ℝ) ≤ q := by positivity
    have hr : ((q:ℝ)+3/2)*(3*q+1/2)*(3*q+3/2)*(3*q+5/2)/((4*q+2)*(4*q+3)*(4*q+4)*(4*q+5)) ≤ 27/256 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [← sub_nonneg]; ring_nf; positivity
    rw [abs_of_nonneg (a := _/_) (by positivity)]
    calc _ ≤ (27/256)^q/2 * (27/256:ℝ) := by gcongr
      _ = _ := by rw [pow_succ]; ring

lemma ch_mono (q i l : ℕ) (h : q ≤ i) : |ch ((q:ℝ)+1/2) (i+l)| ≤ |ch ((q:ℝ)+1/2) i| := by
  induction l with
  | zero => simp
  | succ l ih =>
    refine le_trans ?_ ih
    rw [← add_assoc, ch, abs_div, abs_mul]
    push_cast
    have h1 : (0:ℝ) < (i:ℝ)+l+1 := by positivity
    rw [abs_of_pos h1, div_le_iff₀ h1]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have : (q:ℝ) ≤ i := by exact_mod_cast h
    rw [abs_le]; constructor <;> linarith [show (0:ℝ) ≤ l by positivity, show (0:ℝ) ≤ q by positivity]

lemma choose_bound (q : ℕ) : ((4*q).choose (3*q) : ℝ) ≤ (256/27)^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := Nat.choose_mul_factorial_mul_factorial (show 3*q ≤ 4*q by omega)
    have h' := Nat.choose_mul_factorial_mul_factorial (show 3*(q+1) ≤ 4*(q+1) by omega)
    rw [show 4*q-3*q = q by omega] at h
    rw [show 4*(q+1)-3*(q+1) = q+1 by omega, show 4*(q+1) = 4*q+1+1+1+1 by ring, show 3*(q+1) = 3*q+1+1+1 by ring] at h'
    simp only [Nat.factorial_succ] at h'
    have hR : ((4*q).choose (3*q) : ℝ) * (3*q).factorial * q.factorial = (4*q).factorial := by exact_mod_cast h
    have hR' : ((4*q+1+1+1+1).choose (3*q+1+1+1) : ℝ) * ((3*q+1+1+1)*((3*q+1+1)*((3*q+1)*(3*q).factorial))) * ((q+1)*q.factorial) = (4*q+1+1+1+1)*((4*q+1+1+1)*((4*q+1+1)*((4*q+1)*(4*q).factorial))) := by exact_mod_cast h'
    rw [show 4*(q+1) = 4*q+1+1+1+1 by ring, show 3*(q+1) = 3*q+1+1+1 by ring]
    have f1 : (0:ℝ) < (3*q).factorial := by positivity
    have f2 : (0:ℝ) < q.factorial := by positivity
    rw [← hR] at hR'
    set X := ((4*q+1+1+1+1).choose (3*q+1+1+1) : ℝ)
    set Y := ((4*q).choose (3*q) : ℝ)
    have hXY : X * ((3*(q:ℝ)+3)*(3*q+2)*(3*q+1)*(q+1)) = (4*q+4)*(4*q+3)*(4*q+2)*(4*q+1)*Y := by
      have : (((3*q).factorial : ℝ) * q.factorial) ≠ 0 := by positivity
      apply mul_left_cancel₀ this
      linear_combination hR'
    have hY : 0 ≤ Y := by positivity
    have hr : (4*(q:ℝ)+4)*(4*q+3)*(4*q+2)*(4*q+1) ≤ 256/27*((3*(q:ℝ)+3)*(3*q+2)*(3*q+1)*(q+1)) := by
      rw [← sub_nonneg]; ring_nf; positivity
    have : X ≤ 256/27*Y := by
      have hpos : 0 < (3*(q:ℝ)+3)*(3*q+2)*(3*q+1)*(q+1) := by positivity
      apply le_of_mul_le_mul_right _ hpos
      rw [hXY]
      nlinarith [mul_le_mul_of_nonneg_right hr hY]
    rw [pow_succ]
    linarith

lemma ch_le_choose (p j : ℕ) (h : j ≤ p) : |ch ((p:ℝ)-1/2) j| ≤ (p.choose j : ℝ) := by
  induction j with
  | zero => simp [ch]
  | succ j ih =>
    have ih := ih (by omega)
    have h3 := Nat.choose_succ_right_eq p j
    have h4 : (p.choose (j+1) : ℝ) * (j+1) = p.choose j * ((p:ℝ)-j) := by
      have : ((p.choose (j+1) * (j+1) : ℕ):ℝ) = ((p.choose j * (p-j) : ℕ):ℝ) := by rw [h3]
      push_cast [Nat.cast_sub (show j ≤ p by omega)] at this
      exact this
    have hj : (j:ℝ)+1 ≤ p := by exact_mod_cast h
    have h1 : (0:ℝ) < (j:ℝ)+1 := by positivity
    rw [ch, abs_div, abs_mul, abs_of_pos h1, div_le_iff₀ h1, h4]
    apply mul_le_mul ih _ (abs_nonneg _) (by positivity)
    rw [abs_le]; constructor <;> linarith

lemma zr_abs (r : ℝ) (h : r ∈ Zr) (h0 : r ≠ 0) : 1 ≤ |r| := by
  obtain ⟨a, rfl⟩ := h
  have : a ≠ 0 := by rintro rfl; simp at h0
  have := Int.one_le_abs this
  simp only [eq_intCast]
  exact_mod_cast this

lemma odd_ne (o : ℤ) (ho : Odd o) (r : ℝ) (hr : r ∈ Zr) : (o:ℝ) ≠ 2*r := by
  obtain ⟨a, rfl⟩ := hr
  intro h
  simp only [eq_intCast] at h
  have : o = 2*a := by exact_mod_cast h
  obtain ⟨k, hk⟩ := ho
  omega

noncomputable def X : ℝ := 7/32768
lemma X_pow (i : ℕ) : (2:ℝ)^(15*i) * (-X)^i = (-7)^i := by
  rw [pow_mul, ← mul_pow]; norm_num [X]

noncomputable def qc (q j : ℕ) : ℝ := ch (((3*q:ℕ):ℝ)-1/2) j * ((3*q+q-j).choose (3*q) : ℝ) * (-X)^j
noncomputable def ec (q i : ℕ) : ℝ := ch ((q:ℝ)+1/2) i * Dd (3*q) q i * (-X)^i
noncomputable def QQ (q : ℕ) : ℝ := ∑ j ∈ range (q+1), qc q j
noncomputable def AA (q : ℕ) : ℝ := ∑ i ∈ range (3*q+1), ec q i

lemma qc_zero (q j : ℕ) (hq : 1 ≤ q) (h : j ∉ range (q+1)) : qc q j = 0 := by
  simp at h
  rw [qc, Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma QQ_abs (q : ℕ) : |QQ q| ≤ (19/2)^q := by
  have hx : (0:ℝ) ≤ X := by norm_num [X]
  have h1 : |QQ q| ≤ ∑ j ∈ range (q+1), ((3*q).choose j : ℝ) * X^j * (256/27)^q := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    have hj' : j ≤ q := by simp at hj; omega
    rw [qc, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg hx, abs_of_nonneg (a := ((3*q+q-j).choose (3*q) : ℝ)) (by positivity)]
    have a1 := ch_le_choose (3*q) j (by omega)
    have a2 : ((3*q+q-j).choose (3*q) : ℝ) ≤ (256/27)^q := by
      refine le_trans ?_ (choose_bound q)
      exact_mod_cast Nat.choose_le_choose _ (by omega)
    calc _ ≤ ((3*q).choose j : ℝ) * (256/27)^q * X^j := by gcongr
      _ = _ := by ring
  have h2 : ∑ j ∈ range (q+1), ((3*q).choose j : ℝ) * X^j ≤ (1+X)^(3*q) := by
    rw [add_comm (1:ℝ), add_pow]
    refine (sum_le_sum_of_subset_of_nonneg (range_mono (show q+1 ≤ 3*q+1 by omega)) ?_).trans (le_of_eq ?_)
    · intros; positivity
    · apply sum_congr rfl; intros; simp; ring
  calc |QQ q| ≤ _ := h1
    _ = (∑ j ∈ range (q+1), ((3*q).choose j : ℝ) * X^j) * (256/27)^q := by rw [sum_mul]
    _ ≤ (1+X)^(3*q) * (256/27)^q := by gcongr
    _ = ((1+X)^3 * (256/27))^q := by rw [mul_pow, pow_mul]
    _ ≤ (19/2)^q := by
      apply pow_le_pow_left₀ (by positivity); norm_num [X]

lemma QQ_int (q : ℕ) : 2^(17*q) * QQ q ∈ Zr := by
  rw [QQ, mul_sum]
  refine Zr.sum_mem fun j hj => ?_
  have hj' : j ≤ q := by simp at hj; omega
  have e : (2:ℝ)^(17*q) = 2^(17*(q-j)) * 4^j * 2^(15*j) := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have : (2:ℝ)^(17*q) * qc q j = 2^(17*(q-j)) * (4^j * ch (((3*q:ℕ):ℝ)-1/2) j) * ((3*q+q-j).choose (3*q) : ℝ) * (-7)^j := by
    rw [e, qc, ← X_pow]; ring
  rw [this]
  exact Zr.mul_mem (Zr.mul_mem (Zr.mul_mem (Zr.pow_mem (zr_ofNat 2) _) (ch_int _ _)) (zr_nat _)) (Zr.pow_mem (Zr.neg_mem (zr_ofNat 7)) _)

lemma AA_int (q : ℕ) : 2^(51*q) * AA q ∈ Zr := by
  rw [AA, mul_sum]
  refine Zr.sum_mem fun i hi => ?_
  have hi' : i ≤ 3*q := by simp at hi; omega
  have e : (2:ℝ)^(51*q) = 2^(17*(3*q-i)) * 4^i * 2^(15*i) := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have : (2:ℝ)^(51*q) * ec q i = 2^(17*(3*q-i)) * (4^i * ch ((q:ℝ)+1/2) i) * ((3*q+q-i).choose q : ℝ) * (-7)^i := by
    rw [e, ec, Dd_le _ _ _ hi', ← X_pow]; ring
  rw [this]
  exact Zr.mul_mem (Zr.mul_mem (Zr.mul_mem (Zr.pow_mem (zr_ofNat 2) _) (ch_int' _ _)) (zr_nat _)) (Zr.pow_mem (Zr.neg_mem (zr_ofNat 7)) _)

lemma AA_odd (q : ℕ) : ∃ o : ℤ, Odd o ∧ ∃ r ∈ Zr, ((3*q).factorial : ℝ) * 2^(48*q) * AA q = o + 2*r := by
  have term : ∀ i ≤ 3*q, ∃ o t : ℤ, Odd o ∧ ((3*q).factorial:ℤ) = i.factorial * t ∧
      ((3*q).factorial : ℝ) * 2^(48*q) * ec q i = o * t * ((3*q+q-i).choose q : ℝ) * (-7)^i * 2^(16*(3*q-i)) := by
    intro i hi
    obtain ⟨o, ho, h⟩ := ch_odd q i
    obtain ⟨t, ht⟩ := Nat.factorial_dvd_factorial hi
    refine ⟨o, t, ho, by exact_mod_cast ht, ?_⟩
    have e : (2:ℝ)^(48*q) = 2^(16*(3*q-i)) * 2^i * 2^(15*i) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [e, ec, Dd_le _ _ _ hi, ← X_pow, ← h, ht]; push_cast; ring
  obtain ⟨o, t, ho, ht, h⟩ := term (3*q) le_rfl
  have ht1 : t = 1 := by
    have : (((3*q).factorial : ℕ):ℤ) ≠ 0 := by positivity
    apply mul_left_cancel₀ this; rw [← ht, mul_one]
  refine ⟨o * (-7)^(3*q), ho.mul (Odd.pow (by decide)), ?_⟩
  refine ⟨∑ i ∈ range (3*q), ((3*q).factorial : ℝ) * 2^(48*q) * ec q i / 2, ?_, ?_⟩
  · refine Zr.sum_mem fun i hi => ?_
    have hi' : i < 3*q := by simpa using hi
    obtain ⟨o', t', -, -, h'⟩ := term i hi'.le
    rw [h']
    obtain ⟨d, hd⟩ : ∃ d, 16*(3*q-i) = d+1 := ⟨16*(3*q-i)-1, by omega⟩
    rw [hd, pow_succ, ← mul_assoc, mul_div_assoc, div_self (by norm_num), mul_one]
    exact Zr.mul_mem (Zr.mul_mem (Zr.mul_mem (Zr.mul_mem (zr_int _) (zr_int _)) (zr_nat _)) (Zr.pow_mem (Zr.neg_mem (zr_ofNat 7)) _)) (Zr.pow_mem (zr_ofNat 2) _)
  · rw [AA, mul_sum, sum_range_succ, h, ht1, mul_sum]
    rw [show 3*q+q-3*q = q by omega]
    simp
    rw [add_comm]
    congr 1
    apply sum_congr rfl; intros; ring

lemma main_id (q : ℕ) (hq : 1 ≤ q) :
    |QQ q * Real.sqrt (1-X) - AA q| ≤ (27/256)^q/2 * X^(4*q+1) * (1/(1-X)^(q+1)) := by
  have hx : (0:ℝ) ≤ X := by norm_num [X]
  have hx1 : X < 1 := by norm_num [X]
  have hs := sqrt_series X hx hx1
  have hab : Summable fun k => ‖ch (1/2) k * (-X)^k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (summable_geometric_of_lt_one hx hx1)
    have := ch_mono 0 0 k le_rfl
    simp [ch] at this
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg hx]
    have h3 : |ch (1/2) k| ≤ 1 := by simpa using this
    calc _ ≤ 1 * X^k := by gcongr
      _ = _ := one_mul _
  have hqs : HasSum (qc q) (QQ q) := hasSum_sum_of_ne_finset_zero (fun j hj => qc_zero q j hq hj)
  have hqab : Summable fun k => ‖qc q k‖ :=
    summable_of_ne_finset_zero (s := range (q+1)) (fun j hj => by rw [qc_zero q j hq hj]; simp)
  have hmul := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hqab hab
  have hsm := summable_norm_sum_mul_range_of_summable_norm hqab hab
  have hec : (fun n => ∑ k ∈ range (n+1), qc q k * (ch (1/2) (n-k) * (-X)^(n-k))) = ec q := by
    funext n
    rw [ec, ← conv (3*q) n (by omega) q, sum_mul]
    apply sum_congr rfl
    intro k hk
    have hk' : k ≤ n := by simp at hk; omega
    rw [qc, show (-X)^n = (-X)^k * (-X)^(n-k) by rw [← pow_add]; congr 1; omega]
    ring
  rw [hqs.tsum_eq, hs.tsum_eq, hec] at hmul
  have hsm2 : Summable (ec q) := by
    have : (fun n => ‖∑ k ∈ range (n+1), qc q k * (ch (1/2) (n-k) * (-X)^(n-k))‖) = fun n => ‖ec q n‖ := by
      funext n; rw [← hec]
    rw [this] at hsm
    exact hsm.of_norm
  have hsplit := hsm2.sum_add_tsum_nat_add (4*q+1)
  have hA : ∑ i ∈ range (4*q+1), ec q i = AA q := by
    symm
    apply sum_subset (range_mono (by omega))
    intro i hi hi2
    simp at hi hi2
    rw [ec, Dd_mid _ _ _ (by omega) (by omega)]; simp
  rw [hA, ← hmul] at hsplit
  rw [← hsplit, add_sub_cancel_left]
  have hg := (hasSum_choose_mul_geometric_of_norm_lt_one q (r := X) (by rw [Real.norm_of_nonneg hx]; exact hx1)).mul_left ((27/256)^q/2 * X^(4*q+1))
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hg fun l => ?_
  rw [Real.norm_eq_abs, ec, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg hx]
  have e1 : l+(4*q+1) = 3*q+q+1+l := by ring
  rw [e1, Dd_hi]
  have h2 := (ch_mono q (4*q+1) l (by omega)).trans (c_bound q)
  rw [show 3*q+q+1+l = 4*q+1+l by ring]
  calc _ ≤ (27/256)^q/2 * ((l+q).choose q : ℝ) * X^(4*q+1+l) := by gcongr
    _ = _ := by rw [pow_add]; ring

lemma pade (m z q : ℕ) (D : ℝ) (hq : 1 ≤ q) (hm : m+9 ≤ 31*q) (hD0 : 0 ≤ D)
    (hz : (z:ℝ)^2 = 2*4^m + D) : (4:ℝ)^m ≤ D * 2^(51*q) * (19/2)^q := by
  set y : ℝ := 181*z/2^(m+8) with hy
  set s := Real.sqrt (1-X) with hsdef
  have hs2 : s^2 = 1-X := Real.sq_sqrt (by norm_num [X])
  have hs9 : 9/10 ≤ s := Real.le_sqrt_of_sq_le (by norm_num [X])
  have hy0 : 0 ≤ y := by positivity
  have hy2 : y^2 = (1-X) + (181/256)^2 * (D/4^m) := by
    have h4 : ((2:ℝ)^(m+8))^2 = 4^m * 65536 := by
      rw [pow_add, mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
    rw [hy, div_pow, h4, mul_pow, hz]
    field_simp
    norm_num [X]
    ring
  have hDm : 0 ≤ D/4^m := by positivity
  have hys : |s - y| ≤ 3/10 * (D/4^m) := by
    have h1 : s ≤ y := by
      apply le_of_sq_le_sq _ hy0 |>.trans le_rfl
      rw [hy2, hs2]; nlinarith
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    nlinarith
  set L := AA q - y * QQ q with hL
  have hLint : 2^(51*q) * L ∈ Zr := by
    have e : 2^(51*q) * L = 2^(51*q) * AA q - 181 * z * (2^(17*q) * QQ q) * 2^(34*q-(m+8)) := by
      have : (2:ℝ)^(51*q) = 2^(17*q) * 2^(34*q-(m+8)) * 2^(m+8) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hL, mul_sub, hy]
      congr 1
      rw [this]; field_simp
    rw [e]
    exact Zr.sub_mem (AA_int q) (Zr.mul_mem (Zr.mul_mem (Zr.mul_mem (zr_ofNat 181) (zr_nat z)) (QQ_int q)) (Zr.pow_mem (zr_ofNat 2) _))
  have hL0 : L ≠ 0 := by
    intro h0
    obtain ⟨o, ho, r, hr, h⟩ := AA_odd q
    have hA : AA q = y * QQ q := by linarith
    have e : ((3*q).factorial : ℝ) * 2^(48*q) * AA q = 2 * ((3*q).factorial * (181 * z * (2^(17*q) * QQ q) * 2^(31*q-(m+9)))) := by
      have : (2:ℝ)^(48*q) = 2^(17*q) * 2^(31*q-(m+9)) * 2 * 2^(m+8) := by
        rw [mul_assoc _ (2:ℝ), ← pow_succ', ← pow_add, ← pow_add]; congr 1; omega
      rw [hA, hy, this]; field_simp
    rw [e] at h
    refine odd_ne o ho ((3*q).factorial * (181 * z * (2^(17*q) * QQ q) * 2^(31*q-(m+9))) - r) ?_ (by linarith)
    exact Zr.sub_mem (Zr.mul_mem (zr_nat _) (Zr.mul_mem (Zr.mul_mem (Zr.mul_mem (zr_ofNat 181) (zr_nat z)) (QQ_int q)) (Zr.pow_mem (zr_ofNat 2) _))) hr
  have h1 := zr_abs _ hLint (mul_ne_zero (by positivity) hL0)
  rw [abs_mul, abs_of_pos (a := (2:ℝ)^(51*q)) (by positivity)] at h1
  have hT := main_id q hq
  have hTT : 2^(51*q) * ((27/256)^q/2 * X^(4*q+1) * (1/(1-X)^(q+1))) ≤ 1/2 := by
    have : (2:ℝ)^(51*q) * ((27/256)^q/2 * X^(4*q+1) * (1/(1-X)^(q+1))) = (2^51 * (27/256) * X^4 * (1/(1-X)))^q * (X * (1/(1-X))) / 2 := by
      rw [pow_mul (2:ℝ) 51 q, pow_succ X (4*q), pow_mul X 4 q, pow_succ (1-X) q]
      simp only [mul_pow, one_div, inv_pow, mul_inv]
      ring
    rw [this]
    have a : (2^51 * (27/256) * X^4 * (1/(1-X)))^q ≤ 1 := pow_le_one₀ (by norm_num [X]) (by norm_num [X])
    have b : (X * (1/(1-X))) ≤ 1 := by norm_num [X]
    have c : 0 ≤ (X * (1/(1-X))) := by norm_num [X]
    nlinarith
  have hLb : |L| ≤ |QQ q * s - AA q| + |s-y| * |QQ q| := by
    have : L = -(QQ q * s - AA q) + (s-y) * QQ q := by rw [hL]; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul]
  have hP : (0:ℝ) < 2^(51*q) := by positivity
  have hQ := QQ_abs q
  have h5 : |s-y| * |QQ q| ≤ 3/10*(D/4^m) * (19/2)^q := by gcongr
  have h6 : 2^(51*q) * |L| ≤ 1/2 + 2^(51*q) * (3/10*(D/4^m) * (19/2)^q) := by
    calc _ ≤ 2^(51*q) * (((27/256)^q/2 * X^(4*q+1) * (1/(1-X)^(q+1))) + 3/10*(D/4^m) * (19/2)^q) := by
          gcongr; linarith
      _ ≤ _ := by rw [mul_add]; linarith
  have h7 : (1:ℝ) ≤ D * 2^(51*q) * (19/2)^q / 4^m := by
    have e : D * 2^(51*q) * (19/2)^q / 4^m = 2^(51*q) * ((D/4^m) * (19/2)^q) := by ring
    rw [e]
    have : 2^(51*q) * (3/10*(D/4^m) * (19/2)^q) = 3/10 * (2^(51*q) * ((D/4^m) * (19/2)^q)) := by ring
    have h0 : 0 ≤ 2^(51*q) * ((D/4^m) * (19/2)^q) := by positivity
    linarith
  rwa [le_div_iff₀ (by positivity), one_mul] at h7

lemma big (b m z : ℕ) (h : 2^(2*m+1) + 2^b + 1 = z^2) : 7*m ≤ 31*b + 2176 := by
  set q := (m+39)/31 with hqd
  have hp := pade m z q (2^b+1) (by omega) (by omega) (by positivity) (by
    have : ((z^2 : ℕ):ℝ) = ((2^(2*m+1) + 2^b + 1 : ℕ):ℝ) := by rw [h]
    push_cast at this
    rw [this, pow_succ, pow_mul]; norm_num; ring)
  have h1 : (2:ℝ)^(2*m) ≤ 2^(b+1+55*q) := by
    calc (2:ℝ)^(2*m) = 4^m := by rw [pow_mul]; norm_num
      _ ≤ _ := hp
      _ ≤ 2^(b+1) * 2^(51*q) * 16^q := by
        have : (2:ℝ)^b + 1 ≤ 2^(b+1) := by
          rw [pow_succ]; have : (1:ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
          linarith
        have h3 : (19/2:ℝ)^q ≤ 16^q := pow_le_pow_left₀ (by norm_num) (by norm_num) q
        gcongr
      _ = _ := by rw [show (16:ℝ) = 2^4 by norm_num, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have h2 := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h1
  omega

lemma two_adic (k b n z : ℕ) (σ u : ℤ) (hb : 2 ≤ b) (hu : Odd u) (hu1 : u ≠ 1)
    (hσ : Odd σ)
    (hid : σ^2 = 1 + 4 * 2^(b-2) + (2^(b-2))^k * (4 * (2 * u)))
    (hs : |σ| < (2^(b-2))^k)
    (hn1 : k*(b-2)+2 ≤ n) (hn2 : n + 2 ≤ 2*(k*(b-2))) (hn3 : b + 1 ≤ n)
    (h : 2^n + 2^b + 1 = z^2) : False := by
  have hbb : (2:ℤ)^b = 4 * 2^(b-2) := by
    rw [show (4:ℤ) = 2^2 by norm_num, ← pow_add]; congr 1; omega
  have hz : (z:ℤ)^2 = 2^n + 4*2^(b-2) + 1 := by rw [← hbb]; exact_mod_cast h.symm
  set e := k*(b-2) with he
  have hk : ((2:ℤ)^(b-2))^k = 2^e := by rw [← pow_mul, he, mul_comm]
  rw [hk] at hid hs
  have hzodd : Odd (z:ℤ) := by
    have : Odd ((z:ℤ)^2) := by
      rw [hz]
      have : Even ((2:ℤ)^n) := by apply (even_two.pow_of_ne_zero); omega
      obtain ⟨a, ha⟩ := this
      exact ⟨a + 2*2^(b-2), by rw [ha]; ring⟩
    exact (Int.odd_pow' (by norm_num)).mp this
  have hzlt : (z:ℤ) < 2^e := by
    by_contra hc
    push Not at hc
    have h1 : ((2:ℤ)^e)^2 ≤ (z:ℤ)^2 := pow_le_pow_left₀ (by positivity) hc 2
    have h2 : (2:ℤ)^n + 2^b + 1 ≤ 2^(n+1) := by
      have : (2:ℤ)^(b+1) ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn3
      have h3 : (1:ℤ) ≤ 2^b := one_le_pow₀ (by norm_num)
      rw [pow_succ] at this ⊢
      linarith
    have h3 : (2:ℤ)^(n+1) < (2^e)^2 := by
      rw [← pow_mul]; exact pow_lt_pow_right₀ (by norm_num) (by omega)
    rw [hz] at h1; rw [hbb] at h2; linarith
  have hmul : ((z:ℤ)-σ)*(z+σ) = 2^(e+2) * (2^(n-e-2) - 2*u) := by
    have : (2:ℤ)^n = 2^(e+2)*2^(n-e-2) := by rw [← pow_add]; congr 1; omega
    have h4 : (2:ℤ)^(e+2) = 2^e*4 := by rw [pow_add]; norm_num
    rw [mul_sub, ← this, h4]
    linear_combination hz - hid
  obtain ⟨a, ha⟩ : Even ((z:ℤ)-σ) := hzodd.sub_odd hσ
  obtain ⟨c, hc⟩ : Even ((z:ℤ)+σ) := hzodd.add_odd hσ
  have hac : a*c = 2^e * (2^(n-e-2) - 2*u) := by
    have h4 : (2:ℤ)^(e+2) = 2^e*4 := by rw [pow_add]; norm_num
    rw [ha, hc, h4] at hmul
    linarith
  have hodd : Odd (a + c) := by
    have : a + c = z := by linarith
    rw [this]; exact hzodd
  have habs := abs_lt.mp hs
  have hz0 : (0:ℤ) ≤ z := by positivity
  have hcase : a = 0 ∨ c = 0 := by
    have hdvd : (2:ℤ)^e ∣ a*c := ⟨_, hac⟩
    have hp : (0:ℤ) < 2^e := by positivity
    rcases Int.even_or_odd a with hae | hao
    · left
      have hco : IsCoprime ((2:ℤ)^e) c := by
        apply IsCoprime.pow_left
        rw [Int.prime_two.coprime_iff_not_dvd]
        intro h2
        exact (Int.not_odd_iff_even.mpr (hae.add (even_iff_two_dvd.mpr h2))) hodd
      exact Int.eq_zero_of_abs_lt_dvd (hco.dvd_of_dvd_mul_right hdvd) (abs_lt.mpr ⟨by linarith, by linarith⟩)
    · right
      have hco : IsCoprime ((2:ℤ)^e) a := by
        apply IsCoprime.pow_left
        rw [Int.prime_two.coprime_iff_not_dvd]
        intro h2
        exact (Int.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2)) hao
      exact Int.eq_zero_of_abs_lt_dvd (hco.dvd_of_dvd_mul_left hdvd) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hfin : (2:ℤ)^(n-e-2) = 2*u := by
    have h0 : a*c = 0 := by rcases hcase with r | r <;> simp [r]
    rw [h0] at hac
    have : (2:ℤ)^e ≠ 0 := by positivity
    have := (mul_eq_zero.mp hac.symm).resolve_left this
    linarith
  rcases Nat.eq_zero_or_pos (n-e-2) with h0 | h0
  · rw [h0] at hfin; omega
  · obtain ⟨d, hd⟩ : ∃ d, n-e-2 = d+1 := ⟨n-e-3, by omega⟩
    rw [hd, pow_succ] at hfin
    have hu2 : u = 2^d := by linarith
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · rw [hd0] at hu2; exact hu1 (by simpa using hu2)
    · rw [hu2] at hu
      have : Even ((2:ℤ)^d) := even_two.pow_of_ne_zero (by omega)
      exact (Int.not_odd_iff_even.mpr this) hu

lemma mid5 (b n z : ℕ) (hb : 6 ≤ b) (h1 : 5*(b-2)+2 ≤ n) (h2 : n+2 ≤ 10*(b-2)) :
    2^n + 2^b + 1 ≠ z^2 := by
  intro h
  obtain ⟨t, ht, ht1⟩ : ∃ t : ℤ, (2:ℤ)^(b-2) = 4*t ∧ 4 ≤ t := by
    refine ⟨2^(b-4), ?_, ?_⟩
    · rw [show (4:ℤ) = 2^2 by norm_num, ← pow_add]; congr 1; omega
    · calc (4:ℤ) = 2^2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  refine two_adic 5 b n z (1+2*(4*t)-2*(4*t)^2+4*(4*t)^3-10*(4*t)^4) (-7+7*(4*t)-10*(4*t)^2+(25*(4*t)^2*2*t)) (by omega)
    ⟨-4+14*t-80*t^2+25*16*t^3, by ring⟩ ?_ ⟨4*t-16*t^2+2*64*t^3-5*256*t^4, by ring⟩ ?_ ?_ (by omega) (by omega) (by omega) h
  · have hf : (-7+7*(4*t)-10*(4*t)^2+(25*(4*t)^2*2*t)) = 1 + (4*t*7 - 8 + 16*t^2*(50*t-10)) := by ring
    rw [hf]
    have : 0 < 16*t^2*(50*t-10) := by apply mul_pos; positivity; linarith
    intro hh; linarith
  · rw [ht]; ring
  · rw [ht, abs_lt]
    obtain ⟨s, hs, rfl⟩ : ∃ s : ℤ, 0 ≤ s ∧ t = s+4 := ⟨t-4, by linarith, by ring⟩
    constructor
    · have : 0 < (1+2*(4*(s+4))-2*(4*(s+4))^2+4*(4*(s+4))^3-10*(4*(s+4))^4) + (4*(s+4))^5 := by ring_nf; positivity
      linarith
    · have : 0 < (4*(s+4))^5 - (1+2*(4*(s+4))-2*(4*(s+4))^2+4*(4*(s+4))^3-10*(4*(s+4))^4) := by ring_nf; positivity
      linarith

lemma mid9 (b n z : ℕ) (hb : 12 ≤ b) (h1 : 9*(b-2)+2 ≤ n) (h2 : n+2 ≤ 18*(b-2)) :
    2^n + 2^b + 1 ≠ z^2 := by
  intro h
  obtain ⟨t, ht, ht1⟩ : ∃ t : ℤ, (2:ℤ)^(b-2) = 4*t ∧ 256 ≤ t := by
    refine ⟨2^(b-4), ?_, ?_⟩
    · rw [show (4:ℤ) = 2^2 by norm_num, ← pow_add]; congr 1; omega
    · calc (256:ℤ) = 2^8 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  refine two_adic 9 b n z (1+2*(4*t)-2*(4*t)^2+4*(4*t)^3-10*(4*t)^4+28*(4*t)^5-84*(4*t)^6+264*(4*t)^7-858*(4*t)^8)
    (-715+1001*(4*t)-2106*(4*t)^2+4875*(4*t)^3-11550*(4*t)^4+26730*(4*t)^5-56628*(4*t)^6+(184041*(4*t)^6*2*t)) (by omega)
    ⟨-358+(1001*(2*t)-1053*(4*t)^2+4875*(32*t^3)-5775*(4*t)^4+13365*(4*t)^5-28314*(4*t)^6+(184041*(4*t)^6*t)), by ring⟩ ?_
    ⟨(4*t)-(4*t)^2+2*(4*t)^3-5*(4*t)^4+14*(4*t)^5-42*(4*t)^6+132*(4*t)^7-429*(4*t)^8, by ring⟩ ?_ ?_ (by omega) (by omega) (by omega) h
  · obtain ⟨s, hs, rfl⟩ : ∃ s : ℤ, 0 ≤ s ∧ t = s+256 := ⟨t-256, by linarith, by ring⟩
    have : 0 < (-715+1001*(4*(s+256))-2106*(4*(s+256))^2+4875*(4*(s+256))^3-11550*(4*(s+256))^4+26730*(4*(s+256))^5-56628*(4*(s+256))^6+(184041*(4*(s+256))^6*2*(s+256))) - 1 := by ring_nf; positivity
    intro hh; linarith
  · rw [ht]; ring
  · rw [ht, abs_lt]
    obtain ⟨s, hs, rfl⟩ : ∃ s : ℤ, 0 ≤ s ∧ t = s+256 := ⟨t-256, by linarith, by ring⟩
    constructor
    · have : 0 < (1+2*(4*(s+256))-2*(4*(s+256))^2+4*(4*(s+256))^3-10*(4*(s+256))^4+28*(4*(s+256))^5-84*(4*(s+256))^6+264*(4*(s+256))^7-858*(4*(s+256))^8) + (4*(s+256))^9 := by ring_nf; positivity
      linarith
    · have : 0 < (4*(s+256))^9 - (1+2*(4*(s+256))-2*(4*(s+256))^2+4*(4*(s+256))^3-10*(4*(s+256))^4+28*(4*(s+256))^5-84*(4*(s+256))^6+264*(4*(s+256))^7-858*(4*(s+256))^8) := by ring_nf; positivity
      linarith

def rt (m : ℕ) : ℕ := 7438955531895337273873418422761820619912405297550928223041694041433905701085676683694381710339478686941507039869824802748905737821469311563903453709338432502690818775274367269047136178162347310080481500140210353 / 2^(700-m)
def chk (b m : ℕ) : Bool :=
  let r := rt m
  let N := 2^(2*m+1) + 2^b + 1
  (Nat.blt (r*r) N) && (Nat.blt N ((r+1)*(r+1)))
def allchk : Bool :=
  (List.range 70).all fun b => (List.range 640).all fun m =>
    !(Nat.ble (6*(b+4)-8) (2*m+1) && Nat.ble (7*m) (31*(b+4)+2176) && (Nat.ble (b+4) 11 || Nat.ble (18*(b+4)-37) (2*m+1))) || chk (b+4) m

lemma allchk_true : allchk = true := by decide +kernel

lemma fin_case (b m z : ℕ) (h4 : 4 ≤ b) (h73 : b ≤ 73) (h6 : 6*b-8 ≤ 2*m+1) (h7 : 7*m ≤ 31*b+2176)
    (hc : b ≤ 11 ∨ 18*b-37 ≤ 2*m+1) : 2^(2*m+1) + 2^b + 1 ≠ z^2 := by
  have h := allchk_true
  simp only [allchk, List.all_eq_true, List.mem_range] at h
  have h := h (b-4) (by omega) m (by omega)
  rw [show b-4+4 = b by omega] at h
  have e1 : Nat.ble (6*b-8) (2*m+1) = true := Nat.ble_eq.mpr h6
  have e2 : Nat.ble (7*m) (31*b+2176) = true := Nat.ble_eq.mpr h7
  have e3 : (Nat.ble b 11 || Nat.ble (18*b-37) (2*m+1)) = true := by
    rcases hc with hc | hc
    · rw [Nat.ble_eq.mpr hc]; rfl
    · rw [Nat.ble_eq.mpr hc]; simp
  rw [e1, e2, e3] at h
  simp [chk, Nat.blt_eq] at h
  obtain ⟨ha, hb⟩ := h
  intro hz
  have ha := Nat.lt_of_le_of_lt ha (Nat.lt_succ_self _)
  simp only [Nat.succ_eq_add_one] at ha
  rw [hz] at ha hb
  have l1 : rt m < z := by nlinarith
  have l2 : z < rt m + 1 := by nlinarith
  omega

end OMAH2

theorem OMA.solution : OMA.R_oeis_a262242_R1.H2 := by
  intro m b z hb h h0
  have hbig := OMAH2.big b m z h0
  by_cases hf : b ≤ 73 ∧ (b ≤ 11 ∨ 18*b-37 ≤ 2*m+1)
  · exact OMAH2.fin_case b m z hb hf.1 h hbig hf.2 h0
  · by_cases h5 : 2*m+1+2 ≤ 10*(b-2)
    · exact OMAH2.mid5 b (2*m+1) z (by omega) (by omega) h5 h0
    · exact OMAH2.mid9 b (2*m+1) z (by omega) (by omega) (by omega) h0
