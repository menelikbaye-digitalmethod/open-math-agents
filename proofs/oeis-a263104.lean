import OMAStatements.S_oeis_a263104
import Mathlib
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/- ParityKernel.lean -/
section

namespace A263104

open PowerSeries

/-- The one-variable factor e^z / ((1+z)(1-z²)^J) in the comparison. -/
noncomputable def parityKernel (J : ℕ) : PowerSeries ℚ :=
  exp ℚ * (1 + X)⁻¹ * ((1-X^2)⁻¹)^J

noncomputable def kernelCoeff (J w : ℕ) : ℚ := coeff w (parityKernel J)

private theorem kernel_zero_identity :
    parityKernel 0 * (1+X) = exp ℚ := by
  have h : constantCoeff (1+X : PowerSeries ℚ) ≠ 0 := by simp
  simp only [parityKernel, pow_zero, mul_one, mul_assoc, PowerSeries.inv_mul_cancel _ h]

private theorem kernel_succ_identity (J : ℕ) :
    parityKernel (J+1) * (1-X^2) = parityKernel J := by
  have h : constantCoeff (1-X^2 : PowerSeries ℚ) ≠ 0 := by simp
  unfold parityKernel
  rw [pow_succ _ J, mul_assoc _ _ (1-X^2), mul_assoc _ _ (1-X^2), PowerSeries.inv_mul_cancel _ h, mul_one]

private theorem base_zero : kernelCoeff 0 0 = 1 := by
  have e := congrArg (constantCoeff (R := ℚ)) kernel_zero_identity
  simpa [kernelCoeff,coeff_zero_eq_constantCoeff] using e

private theorem base_next (w : ℕ) :
    kernelCoeff 0 (w+1) = 1 / ((w+1).factorial : ℚ) - kernelCoeff 0 w := by
  have e := congrArg (coeff (R := ℚ) (w+1)) kernel_zero_identity
  simp only [mul_add,mul_one,map_add,coeff_succ_mul_X,coeff_exp,Algebra.algebraMap_self,
    RingHom.id_apply] at e
  unfold kernelCoeff
  linarith

private theorem base_even (d : ℕ) :
    1/((2*d).factorial : ℚ) ≤ kernelCoeff 0 (2*d) := by
  induction d with
  | zero => simp [base_zero]
  | succ d ih =>
    have monotone : ((2*d).factorial : ℚ) ≤ ((2*d+1).factorial : ℚ) := by
      exact_mod_cast Nat.factorial_le (by omega : 2*d ≤ 2*d+1)
    have hpos : (0:ℚ) < (2*d).factorial := by positivity
    have ho := one_div_le_one_div_of_le hpos monotone
    rw [show 2*(d+1) = 2*d+1+1 by omega, base_next, base_next (2*d)]
    linarith

private theorem base_odd (d : ℕ) : kernelCoeff 0 (2*d+1) ≤ 0 := by
  rw [base_next]
  have hm : ((2*d).factorial : ℚ) ≤ ((2*d+1).factorial : ℚ) := by
    exact_mod_cast Nat.factorial_le (by omega : 2*d ≤ 2*d+1)
  have hpos : (0:ℚ) < (2*d).factorial := by positivity
  linarith [base_even d,one_div_le_one_div_of_le hpos hm]

private theorem base_odd_neg (d : ℕ) (hd : 1 ≤ d) : kernelCoeff 0 (2*d+1) < 0 := by
  rw [base_next]
  have hf : (0:ℚ) < (2*d).factorial := by positivity
  have hm : ((2*d).factorial : ℚ) < ((2*d+1).factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    have h : (1:ℚ) ≤ d := by exact_mod_cast hd
    norm_num
    nlinarith
  linarith [base_even d,one_div_lt_one_div_of_lt hf hm]

private theorem kernel_step (J w : ℕ) :
    kernelCoeff (J+1) w = kernelCoeff J w +
      (if 2 ≤ w then kernelCoeff (J+1) (w-2) else 0) := by
  have h := congrArg (coeff (R := ℚ) w) (kernel_succ_identity J)
  simp only [mul_sub,mul_one,map_sub,coeff_mul_X_pow'] at h
  unfold kernelCoeff
  linarith

/-- Signed coefficient equals its absolute value, and its size is monotone in the
number of factors of (1-z²)⁻¹. -/
def paritySign (w : ℕ) : ℚ := if w % 2 = 0 then 1 else -1

private lemma sign_add_two (w : ℕ) : paritySign (w+2) = paritySign w := by
  simp [paritySign]

theorem signed_kernel_nonneg (J w : ℕ) : 0 ≤ paritySign w * kernelCoeff J w := by
  induction J generalizing w with
  | zero =>
    rcases Nat.mod_two_eq_zero_or_one w with even|odd
    · obtain ⟨d,rfl⟩ : ∃ d, w = 2*d := ⟨w/2,by omega⟩
      simp [paritySign]
      exact le_trans (by positivity) (base_even d)
    · obtain ⟨d,rfl⟩ : ∃ d, w = 2*d+1 := ⟨w/2,by omega⟩
      simpa [paritySign,Nat.add_mod] using base_odd d
  | succ J ih =>
    induction w using Nat.strong_induction_on with
    | h w lower =>
      rw [kernel_step]
      by_cases hw : 2 ≤ w
      · rw [if_pos hw,mul_add]
        have eq : paritySign (w-2) = paritySign w := by
          simpa only [Nat.sub_add_cancel hw] using (sign_add_two (w-2)).symm
        have h := lower (w-2) (by omega)
        rw [eq] at h
        exact add_nonneg (ih w) h
      · simpa only [if_neg hw,add_zero] using ih w

theorem signed_kernel_mono {j J : ℕ} (hj : j ≤ J) (w : ℕ) :
    paritySign w * kernelCoeff j w ≤ paritySign w * kernelCoeff J w := by
  induction J, hj using Nat.le_induction with
  | base => rfl
  | succ J h ih =>
    apply ih.trans
    rw [kernel_step J w]
    by_cases hw : 2 ≤ w
    · rw [if_pos hw,mul_add]
      have e : paritySign (w-2) = paritySign w := by
        simpa only [Nat.sub_add_cancel hw] using (sign_add_two (w-2)).symm
      have pos := signed_kernel_nonneg (J+1) (w-2)
      rw [e] at pos
      linarith
    · simp [hw]

/-- Every index except one has a strictly nonzero contribution already at J=0. -/
theorem signed_kernel_pos (J w : ℕ) (hw : w ≠ 1) : 0 < paritySign w * kernelCoeff J w := by
  apply lt_of_lt_of_le _ (signed_kernel_mono (Nat.zero_le J) w)
  rcases Nat.mod_two_eq_zero_or_one w with even|odd
  · obtain ⟨d,rfl⟩ : ∃ d, w = 2*d := ⟨w/2,by omega⟩
    simp [paritySign]
    exact lt_of_lt_of_le (by positivity) (base_even d)
  · obtain ⟨d,rfl⟩ : ∃ d, w = 2*d+1 := ⟨w/2,by omega⟩
    simpa [paritySign,Nat.add_mod] using base_odd_neg d (by omega)

/-- Constant coefficient before multiplying by inverse quadratic factors. -/
theorem kernelCoeff_zero_zero : kernelCoeff 0 0 = 1 := base_zero

/-- The coefficient recurrence for the exponential divided by 1+z. -/
theorem kernelCoeff_zero_succ (w : ℕ) :
    kernelCoeff 0 (w+1) = 1 / ((w+1).factorial : ℚ) - kernelCoeff 0 w := base_next w

/-- Removing one inverse factor of 1-z² gives a shift by two. -/
theorem kernelCoeff_succ (J w : ℕ) : kernelCoeff (J+1) w =
    kernelCoeff J w + (if 2 ≤ w then kernelCoeff (J+1) (w-2) else 0) := kernel_step J w

end A263104

end

/- GapThreeKernel.lean -/
section

/-! Explicit binomial coefficient estimates for the one-variable gap-three kernel. -/

namespace A263104.GapThree

open A263104

private theorem first_four : kernelCoeff 0 1 = 0 ∧ kernelCoeff 0 2 = 1/2 ∧
    kernelCoeff 0 3 = -(1/3) ∧ kernelCoeff 0 4 = 3/8 := by
  have h0 := kernelCoeff_zero_zero
  have h1 := kernelCoeff_zero_succ 0
  have h2 := kernelCoeff_zero_succ 1
  have h3 := kernelCoeff_zero_succ 2
  have h4 := kernelCoeff_zero_succ 3
  norm_num [Nat.factorial] at h1 h2 h3 h4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem base_even_decreases (d : ℕ) :
    kernelCoeff 0 (2*d+2) ≤ kernelCoeff 0 (2*d) := by
  rw [show 2*d+2 = (2*d+1)+1 by omega, kernelCoeff_zero_succ, kernelCoeff_zero_succ]
  have pos : (0:ℚ) < (2*d+1).factorial := by positivity
  have mono : ((2*d+1).factorial : ℚ) ≤ ((2*d+1+1).factorial : ℚ) := by
    exact_mod_cast Nat.factorial_le (by omega : 2*d+1 ≤ 2*d+1+1)
  linarith [one_div_le_one_div_of_le pos mono]

/-- The finite alternating exponential sums at odd indices from five onwards. -/
theorem base_odd_abs_le (l : ℕ) : |kernelCoeff 0 (2*l+5)| ≤ 3/8 := by
  have small (d : ℕ) : kernelCoeff 0 (2*d+4) ≤ 3/8 := by
    induction d with
    | zero => simpa using first_four.2.2.2.le
    | succ d ih =>
      have h := base_even_decreases (d+2)
      rw [show 2*(d+2)+2 = 2*(d+1)+4 by omega, show 2*(d+2) = 2*d+4 by omega] at h
      exact h.trans ih
  have neg := signed_kernel_nonneg 0 (2*l+5)
  have odd : (2*l+5)%2 = 1 := by omega
  simp [paritySign, odd] at neg
  rw [abs_of_nonpos neg, show 2*l+5 = (2*l+4)+1 by omega, kernelCoeff_zero_succ]
  have hf : 0 ≤ 1/(((2*l+4)+1).factorial : ℚ) := by positivity
  linarith [small l]

/-- The coefficient of w^l in the inverse binomial power, including J=0. -/
def binomialWeight (J l : ℕ) : ℚ := J.multichoose l

theorem binomialWeight_eq_choose (J l : ℕ) :
    binomialWeight J l = ((J+l-1).choose l : ℚ) := by
  rw [binomialWeight, Nat.multichoose_eq]

/-- The previous coefficient, taken as zero when l=0. -/
def previousWeight (J : ℕ) : ℕ → ℚ
  | 0 => 0
  | l+1 => binomialWeight J l

theorem binomial_step (J l : ℕ) : binomialWeight (J+1) (l+1) =
    binomialWeight J (l+1) + binomialWeight (J+1) l := by
  simp [binomialWeight, Nat.multichoose_succ_succ]

private theorem previous_step (J l : ℕ) : previousWeight (J+1) (l+1) =
    previousWeight J (l+1) + previousWeight (J+1) l := by
  cases l with
  | zero => simp [previousWeight, binomialWeight]
  | succ l => exact binomial_step J l

@[simp] theorem kernelCoeff_degree_zero (J : ℕ) : kernelCoeff J 0 = 1 := by
  induction J with
  | zero => exact kernelCoeff_zero_zero
  | succ J ih => simpa [kernelCoeff_succ] using ih

@[simp] theorem kernelCoeff_degree_one (J : ℕ) : kernelCoeff J 1 = 0 := by
  induction J with
  | zero => exact first_four.1
  | succ J ih => simpa [kernelCoeff_succ] using ih

@[simp] theorem kernelCoeff_degree_three (J : ℕ) : kernelCoeff J 3 = -(1/3) := by
  induction J with
  | zero => exact first_four.2.2.1
  | succ J ih => simpa [kernelCoeff_succ] using ih

/-- The constant and quadratic coefficients give a lower bound at each even degree. -/
theorem even_kernel_lower (J l : ℕ) :
    binomialWeight J l + previousWeight J l / 2 ≤ kernelCoeff J (2*l) := by
  induction J generalizing l with
  | zero =>
    cases l with
    | zero => simp [previousWeight, binomialWeight]
    | succ l =>
      cases l with
      | zero => norm_num [previousWeight, binomialWeight, first_four.2.1]
      | succ l =>
        have h := signed_kernel_nonneg 0 (2*(l+1+1))
        simpa [previousWeight, binomialWeight, paritySign] using h
  | succ J ih =>
    induction l with
    | zero => simp [previousWeight, binomialWeight]
    | succ l il =>
      rw [kernelCoeff_succ, if_pos (by omega), show 2*(l+1)-2 = 2*l by omega,
        binomial_step J l, previous_step J l]
      linarith [ih (l+1)]

private theorem odd_kernel_lower (J l : ℕ) :
    -kernelCoeff J (2*l+3) ≤ binomialWeight J l / 3 + 3/8 * previousWeight (J+1) l := by
  induction J generalizing l with
  | zero =>
    cases l with
    | zero => norm_num [binomialWeight, previousWeight]
    | succ l =>
      have h := (neg_le_abs (kernelCoeff 0 (2*l+5))).trans (base_odd_abs_le l)
      rw [show 2*(l+1)+3 = 2*l+5 by omega]
      simpa [binomialWeight, previousWeight] using h
  | succ J ih =>
    induction l with
    | zero => norm_num [binomialWeight, previousWeight]
    | succ l il =>
      rw [kernelCoeff_succ, if_pos (by omega), show 2*(l+1)+3-2 = 2*l+3 by omega,
        binomial_step J l, previous_step (J+1) l]
      linarith [ih (l+1)]

theorem previous_weight_product (n l : ℕ) :
    previousWeight (n+1) l * n = binomialWeight n l * l := by
  cases l with
  | zero => simp [previousWeight]
  | succ l =>
    rw [previousWeight, binomialWeight_eq_choose, binomialWeight_eq_choose]
    have h := Nat.choose_succ_right_eq (n+l) l
    rw [show n+l-l = n by omega] at h
    rw [show n+1+l-1=n+l by omega, show n+(l+1)-1=n+l by omega]
    exact_mod_cast h.symm

/-- Quantitative odd-degree bound for any J≤n, in the normalized form used
to dominate a whole negative group in the gap-three transfer. -/
theorem odd_kernel_upper {J n : ℕ} (hn : 0 < n) (hJ : J ≤ n) (l : ℕ) :
    |kernelCoeff J (2*l+3)| ≤ binomialWeight n l * (1/3+3*(l:ℚ)/(8*n)) := by
  have mono := signed_kernel_mono hJ (2*l+3)
  have nonneg := signed_kernel_nonneg J (2*l+3)
  have odd : (2*l+3)%2=1 := by omega
  simp [paritySign, odd] at mono nonneg
  rw [abs_of_nonpos nonneg]
  have h := odd_kernel_lower n l
  have ratio := previous_weight_product n l
  have pos : (0:ℚ) < n := by exact_mod_cast hn
  have exactRatio : previousWeight (n+1) l = binomialWeight n l * l / n :=
    (eq_div_iff (ne_of_gt pos)).mpr ratio
  rw [exactRatio] at h
  calc
    -kernelCoeff J (2*l+3) ≤ -kernelCoeff n (2*l+3) := by linarith
    _ ≤ _ := h.trans_eq (by ring)

end A263104.GapThree

end

/- TransferKernel.lean -/
section

namespace A263104.TransferKernel

open PowerSeries

/-- The positive exponential factor with J even-step denominators. -/
noncomputable def beta (J : ℕ) : PowerSeries ℚ := exp ℚ * ((1-X^2)⁻¹)^J

private noncomputable def good (J : ℕ) : PowerSeries ℚ := beta J * (2-X)

private theorem beta_step (J : ℕ) : beta (J+1)*(1-X^2) = beta J := by
  have hc : constantCoeff (1-X^2 : PowerSeries ℚ) ≠ 0 := by simp
  rw [beta, pow_succ, ← mul_assoc, mul_assoc _ _ (1-X^2), PowerSeries.inv_mul_cancel _ hc, mul_one]
  rfl

private theorem good_step (J : ℕ) : good (J+1)*(1-X^2) = good J := by
  rw [good, mul_right_comm, beta_step]; rfl

private theorem coefficient_step {P Q : PowerSeries ℚ} (h : P*(1-X^2) = Q) (w : ℕ) :
    coeff w P = coeff w Q + if 2 ≤ w then coeff (w-2) P else 0 := by
  have e := congrArg (coeff (R := ℚ) w) h
  simp only [mul_sub,mul_one,map_sub,coeff_mul_X_pow'] at e
  linarith

theorem beta_nonneg (J w : ℕ) : 0 ≤ coeff w (beta J) := by
  induction J generalizing w with
  | zero => simp [beta,coeff_exp]
  | succ J ih =>
    induction w using Nat.strong_induction_on with
    | h w smaller =>
      rw [coefficient_step (beta_step J)]
      split_ifs with hw
      · exact add_nonneg (ih w) (smaller (w-2) (by omega))
      · simpa using ih w

private theorem base_successor (w : ℕ) :
    coeff (w+1) (good 0) = 2/((w+1).factorial : ℚ) - 1/(w.factorial : ℚ) := by
  simp only [good,beta,pow_zero,mul_one,mul_sub, mul_two,map_sub,map_add,
    coeff_succ_mul_X, coeff_exp,Algebra.algebraMap_self,RingHom.id_apply]
  ring

private theorem first_lower (w : ℕ) :
    (1/2:ℚ)+1/((w+1).factorial : ℚ) ≤ coeff w (good 1) := by
  induction w using Nat.twoStepInduction with
  | zero =>
    rw [coefficient_step (good_step 0)]
    norm_num [good,beta,coeff_zero_eq_constantCoeff]
    rw [show (2 : PowerSeries ℚ) = 1+1 by ring, map_add, map_one]; norm_num
  | one =>
    rw [coefficient_step (good_step 0),base_successor 0]
    norm_num [Nat.factorial]
  | more w ih _ =>
    rw [coefficient_step (good_step 0),if_pos (by omega),base_successor (w+1)]
    simp only [Nat.add_sub_cancel] 
    have hm : (((w+1+1).factorial : ℕ) : ℚ) ≤ ((w+1+1+1).factorial : ℚ) := by
      exact_mod_cast Nat.factorial_le (by omega : w+1+1 ≤ w+1+1+1)
    have hp : (0:ℚ) < (w+1+1).factorial := by positivity
    have inv := one_div_le_one_div_of_le hp hm
    change 1/2 + 1/((w+1+1+1).factorial : ℚ) ≤
      2/((w+1+1).factorial : ℚ) - 1/((w+1).factorial : ℚ) + coeff w (good 1)
    have cancel : 2 / ((w+1+1).factorial : ℚ) =
        1 / ((w+1+1).factorial : ℚ) + 1 / ((w+1+1).factorial : ℚ) := by ring
    rw [cancel]
    linarith only [ih, inv, one_div_pos.mpr hp]

theorem two_sub_pos (J w : ℕ) : 0 < coeff w (beta (J+1)*(2-X)) := by
  change 0 < coeff w (good (J+1))
  induction J generalizing w with
  | zero =>
    have := first_lower w
    have h : (0:ℚ) < 1/((w+1).factorial : ℚ) := by positivity
    linarith
  | succ J ih =>
    induction w using Nat.strong_induction_on with
    | h w smaller =>
      rw [coefficient_step (good_step (J+1))]
      split_ifs with hw
      · exact add_pos (ih w) (smaller (w-2) (by omega))
      · simpa using ih w

/-- The coefficient in the even-spread transfer is strictly positive at every index. -/
theorem K_sub_pos (J w : ℕ) {K : ℚ} (hK : 2 ≤ K) :
    0 < coeff w (beta (J+1)*(C K-X)) := by
  have eq : beta (J+1)*(C K-X) =
      beta (J+1)*(2-X) + C (K-2)*beta (J+1) := by
    rw [map_sub, show (2 : ℚ) = 1+1 by ring, map_add, map_one]; ring
  rw [eq,map_add,coeff_C_mul]
  exact add_pos_of_pos_of_nonneg (two_sub_pos J w)
    (mul_nonneg (sub_nonneg.mpr hK) (beta_nonneg _ _))

/-- Coefficient recurrence from one more inverse quadratic denominator. -/
theorem beta_coeff_step (J w : ℕ) : coeff w (beta (J+1)) =
    coeff w (beta J) + if 2 ≤ w then coeff (w-2) (beta (J+1)) else 0 :=
  coefficient_step (beta_step J) w

end A263104.TransferKernel

end

/- OddTerms.lean -/
section

namespace A263104.OddTransfer

open PowerSeries A263104.TransferKernel

/-- The z-series of the even number of exponential factors in the odd-spread slice. -/
noncomputable def weight (m j : ℕ) : PowerSeries ℚ :=
  beta (j+1) * (C (1 + 2*(m:ℚ)*(j+1)) - X)

noncomputable def poly (m j : ℕ) : Polynomial ℚ :=
  (1-Polynomial.X)*(1+Polynomial.X)^(2*m)*(1+Polynomial.X^2)^j

noncomputable def term (n b c m t : ℕ) : ℚ :=
  if t≤n ∧ t≤c then (poly m (n+b-m-t)).coeff (n-t) *
    ((2:ℚ)^t / ((2*m).factorial:ℚ) * ((n+b-m).choose t)) *
      coeff (c-t) (weight m (n+b-m)) else 0

end A263104.OddTransfer

end

/- ParityCentral.lean -/
section

namespace A263104.ParityCentral

open Polynomial

/-- The coefficient at the center of (1-X)P is the central coefficient
of P minus its predecessor, with coefficients of negative index taken as zero. -/
noncomputable def centered (m b : ℕ) : ℚ :=
  ((1 - X) * ((1 + X) ^ (2*m) * (1 + X^2) ^ b) : ℚ[X]).coeff (m+b)

noncomputable def d (n t m : ℕ) : ℚ := centered m (n-t-m)

def B (k : ℕ) : ℚ := (k.choose (k/2) : ℚ)

theorem coeff_one_sub_X (p : ℚ[X]) (k : ℕ) :
    ((1-X)*p).coeff k = p.coeff k - (if k=0 then 0 else p.coeff (k-1)) := by
  cases k <;> simp [sub_mul, coeff_X_mul]

theorem d_eq_coeff (n t m : ℕ) (hm : m ≤ n-t) :
    let p : ℚ[X] := (1+X)^(2*m)*(1+X^2)^(n-m-t)
    d n t m = p.coeff (n-t) - (if n-t=0 then 0 else p.coeff (n-t-1)) := by
  dsimp [d, centered]
  rw [show n-t-m=n-m-t by omega, show m+(n-m-t)=n-t by omega, coeff_one_sub_X]

private theorem evenPolyCoeff (b j : ℕ) :
    ((1 + X^2 : ℚ[X])^b).coeff j =
      if 2 ∣ j then (b.choose (j/2) : ℚ) else 0 := by
  have e : (1 + X^2 : ℚ[X])^b = expand ℚ 2 ((1 + X)^b) := by simp
  rw [e, coeff_expand (by decide : 0 < 2), coeff_one_add_X_pow]

private theorem coeff_even (b k : ℕ) :
    ((1 + X^2 : ℚ[X])^b).coeff (2*k) = (b.choose k : ℚ) := by
  rw [evenPolyCoeff, if_pos (dvd_mul_right _ _)]
  simp

private theorem coeff_odd (b k : ℕ) :
    ((1 + X^2 : ℚ[X])^b).coeff (2*k+1) = 0 := by
  rw [evenPolyCoeff, if_neg (by omega)]

private theorem zero_even (k : ℕ) : centered 0 (2*k) = ((2*k).choose k : ℚ) := by
  simp only [centered, Nat.mul_zero, pow_zero, one_mul, Nat.zero_add]
  rw [sub_mul, one_mul, coeff_sub, coeff_even]
  cases k with
  | zero => simp
  | succ k =>
    rw [show 2*(k+1) = (2*k+1)+1 by omega, coeff_X_mul, coeff_odd]
    simp

private theorem zero_odd (k : ℕ) : centered 0 (2*k+1) = -((2*k+1).choose k : ℚ) := by
  simp only [centered, Nat.mul_zero, pow_zero, one_mul, Nat.zero_add]
  rw [sub_mul, one_mul, coeff_sub, coeff_odd, coeff_X_mul, coeff_even, zero_sub]

theorem zero_formula (b : ℕ) : centered 0 b = (-1 : ℚ)^b * B b := by
  rcases Nat.even_or_odd b with ⟨k,h⟩ | ⟨k,h⟩
  · rw [show b=2*k by omega, zero_even]
    simp [B, pow_mul]
  · rw [show b=2*k+1 by omega, zero_odd]
    rw [pow_succ, pow_mul]
    simp [B, show (2*k+1)/2=k by omega]

private theorem recurrence (m b : ℕ) :
    centered (m+1) b = centered m (b+1) + 2*centered m b := by
  let p : ℚ[X] := (1-X)*((1+X)^(2*m)*(1+X^2)^b)
  have step : ((1-X)*((1+X)^(2*(m+1))*(1+X^2)^b) : ℚ[X]) =
      (1-X)*((1+X)^(2*m)*(1+X^2)^(b+1)) + (p*X + p*X) := by
    rw [Nat.mul_add, pow_add, pow_succ (1+X^2)]
    dsimp [p]
    ring
  unfold centered
  rw [step, show m+1+b=m+b+1 by omega, show m+(b+1)=m+b+1 by omega]
  simp only [coeff_add, coeff_mul_X]
  dsimp [p]
  ring

private theorem B_mono (b : ℕ) : B b ≤ B (b+1) := by
  unfold B
  exact_mod_cast (Nat.choose_le_succ b (b/2)).trans (Nat.choose_le_middle (b/2) (b+1))

private theorem B_le_twice (b : ℕ) : B (b+1) ≤ 2*B b := by
  unfold B
  norm_cast
  cases h : (b+1)/2 with
  | zero =>
    simp only [Nat.choose_zero_right]
    have ht := Nat.choose_le_middle 0 b
    simp at ht
    omega
  | succ k =>
    rw [Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    have h1 := Nat.choose_le_middle k b
    have h2 := Nat.choose_le_middle (k+1) b
    omega

private theorem B_odd_double (k : ℕ) : B (2*k+1+1) = 2*B (2*k+1) := by
  unfold B
  rw [show (2*k+1+1)/2=k+1 by omega, show (2*k+1)/2=k by omega,
      Nat.choose_succ_succ, Nat.choose_symm_half, Nat.cast_add]
  ring

private theorem one_bounds (b : ℕ) : 0 ≤ centered 1 b ∧ centered 1 b ≤ B (1+b) := by
  rw [show 1=0+1 by rfl, recurrence, zero_formula, zero_formula]
  rcases Nat.even_or_odd b with ⟨k,h⟩ | ⟨k,h⟩
  · rw [show b=2*k by omega, pow_succ, pow_mul]
    norm_num
    constructor
    · linarith [B_le_twice (2*k)]
    · rw [Nat.add_comm 1]
      linarith [B_mono (2*k)]
  · rw [show b=2*k+1 by omega, pow_succ (-1 : ℚ) (2*k+1), pow_succ, pow_mul,
      B_odd_double]
    norm_num
    unfold B
    positivity

private theorem succ_bounds (m b : ℕ) :
    0 ≤ centered (m+1) b ∧ centered (m+1) b ≤ 3^m * B (m+1+b) := by
  induction m generalizing b with
  | zero => simpa using one_bounds b
  | succ m ih =>
    rw [recurrence (m+1)]
    obtain ⟨ha, ha'⟩ := ih (b+1)
    obtain ⟨hb, hb'⟩ := ih b
    rw [show m+1+(b+1)=m+1+b+1 by omega] at ha'
    have hB := mul_le_mul_of_nonneg_left (B_mono (m+1+b)) (by positivity : (0:ℚ) ≤ 3^m)
    rw [show m+1+1+b=m+1+b+1 by omega, pow_succ]
    constructor <;> linarith

theorem d_zero (n t : ℕ) : d n t 0 = (-1 : ℚ)^(n-t) * B (n-t) := by
  simpa [d] using zero_formula (n-t)

theorem d_bounds (n t m : ℕ) (hpos : 1 ≤ m) (hm : m ≤ n-t) :
    0 ≤ d n t m ∧ d n t m ≤ 3^(m-1)*B (n-t) := by
  obtain ⟨k, rfl⟩ : ∃ k, m=k+1 := ⟨m-1, by omega⟩
  have h := succ_bounds k (n-t-(k+1))
  simpa [d, show k+1+(n-t-(k+1))=n-t by omega] using h

end A263104.ParityCentral

end

/- EvenCentral.lean -/
section

namespace A263104.EvenCentral

open Polynomial

/-- Adjacent coefficient difference after assigning the odd number of linear factors. -/
noncomputable def E (m j : ℕ) : Polynomial ℚ :=
  (1-X)*(1+X)^(2*m+1)*(1+X^2)^j

private theorem base (j k : ℕ) (hk : k ≤ j) : 0 ≤ (E 0 j).coeff k := by
  have poly : E 0 j = expand ℚ 2 ((1-X)*(1+X)^j) := by
    simp only [E, Nat.mul_zero, Nat.zero_add, pow_one, map_mul, map_sub, map_one,
      map_pow, map_add, expand_X]
    ring
  rw [poly, coeff_expand (by decide : 0 < 2)]
  split_ifs
  · rw [ParityCentral.coeff_one_sub_X]
    cases h : k/2 with
    | zero => simp [coeff_one_add_X_pow]
    | succ i =>
      simp only [Nat.succ_ne_zero, if_false, Nat.add_one_sub_one, coeff_one_add_X_pow, sub_nonneg]
      exact_mod_cast Nat.choose_le_succ_of_lt_half_left (by omega : i < j/2)
  · rfl

theorem recurrence (m j : ℕ) :
    E (m+1) j = E m (j+1) + (E m j * X + E m j * X) := by
  unfold E
  rw [show 2*(m+1)+1=(2*m+1)+2 by omega, pow_add, pow_succ (1+X^2)]
  ring

theorem coeff_nonneg (m j k : ℕ) (hk : k ≤ m+j) : 0 ≤ (E m j).coeff k := by
  induction m generalizing j k with
  | zero => exact base j k (by omega)
  | succ m ih =>
    rw [recurrence, coeff_add, coeff_add]
    have h := ih (j+1) k (by omega)
    cases k with
    | zero => simpa using h
    | succ k =>
      rw [coeff_mul_X]
      linarith [ih j k (by omega)]

theorem coeff_pos (m k : ℕ) (hk : k ≤ m) : 0 < (E m 0).coeff k := by
  simp only [E, pow_zero, mul_one]
  rw [ParityCentral.coeff_one_sub_X]
  cases k with
  | zero => simp [coeff_one_add_X_pow]
  | succ k =>
    simp only [Nat.succ_ne_zero, if_false, Nat.add_one_sub_one, coeff_one_add_X_pow, sub_pos]
    have h1 : k+1 < 2*m+1-k := by omega
    have hpos : 0 < (2*m+1).choose k := Nat.choose_pos (by omega)
    have h2 := Nat.mul_lt_mul_of_pos_left h1 hpos
    rw [← Nat.choose_succ_right_eq] at h2
    exact_mod_cast Nat.lt_of_mul_lt_mul_right h2

end A263104.EvenCentral

end

/- FinalistSlice.lean -/
section

namespace A263104

open Finset Polynomial

private abbrev ZSeries := PowerSeries ℚ
private abbrev SlicePoly := Polynomial ZSeries

/-- The homogeneous slice of total degree 2n, with u marking one of the
two degrees. The outer factor extracts the difference of adjacent coefficients. -/
noncomputable def finalistSlice (n : ℕ) : Polynomial (PowerSeries ℚ) :=
  (1-X) * ∑ m ∈ range (n+1),
    (1+X)^(2*m) * (2*X*C PowerSeries.X + (1+X^2))^(n-m) *
      C (PowerSeries.C (1/((2*m).factorial : ℚ)) * parityKernel (n-m))

private noncomputable def sliceShape (m b : ℕ) : Polynomial ℚ :=
  (1-X) * ((1+X)^(2*m)*(1+X^2)^b)

private noncomputable def sliceScalar (n m t : ℕ) : ℚ :=
  (2:ℚ)^t / (2*m).factorial * ((n-m).choose t)

private noncomputable def slicePiece (n m t : ℕ) : SlicePoly :=
  (sliceShape m (n-m-t)).map PowerSeries.C * X^t *
    C (PowerSeries.C (sliceScalar n m t) * (parityKernel (n-m) * PowerSeries.X^t))

private theorem slice_expand (n : ℕ) :
    finalistSlice n = ∑ m ∈ range (n+1), ∑ t ∈ range (n-m+1), slicePiece n m t := by
  unfold finalistSlice
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro m _
  rw [add_pow (2*X*C PowerSeries.X : SlicePoly) (1+X^2), Finset.mul_sum, Finset.sum_mul,
      Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  simp only [slicePiece, sliceShape, sliceScalar, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_add, Polynomial.map_pow,
    div_eq_mul_inv, map_one, map_mul, map_pow, map_natCast, map_ofNat, mul_pow]
  ring

private theorem slice_piece_coeff (n m t c : ℕ) (hm : m ≤ n) (ht : t ≤ n-m) :
    PowerSeries.coeff c ((slicePiece n m t).coeff n) =
      if t ≤ c then sliceScalar n m t * ParityCentral.d n t m * kernelCoeff (n-m) (c-t)
      else 0 := by
  have htn : t ≤ n := by omega
  have hcen : (sliceShape m (n-m-t)).coeff (n-t) = ParityCentral.d n t m := by
    unfold ParityCentral.d ParityCentral.centered sliceShape
    rw [show n-t-m=n-m-t by omega, show m+(n-m-t)=n-t by omega]
  rw [slicePiece, coeff_mul_C, coeff_mul_X_pow', if_pos htn, coeff_map, hcen,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
  split_ifs <;> simp [kernelCoeff]
  ring

theorem finalistSum_swap_triangle (n c : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ m ∈ range (n+1), ∑ t ∈ range (n-m+1), if t≤c then f m t else 0) =
      ∑ t ∈ range (min n c+1), ∑ m ∈ range (n-t+1), f m t := by
  let F (m t : ℕ) : ℚ := if m+t≤n ∧ t≤c then f m t else 0
  calc
    _ = ∑ m ∈ range (n+1), ∑ t ∈ range (n+1), F m t := by
      apply sum_congr rfl
      intro m hm
      have hm' := mem_range.mp hm
      have er : ∑ t ∈ range (n-m+1), F m t = ∑ t ∈ range (n+1), F m t := by
        apply sum_subset (range_mono (by omega))
        intro t ht ho
        have := mem_range.mp ht
        have hn : ¬ t < n-m+1 := fun h => ho (mem_range.mpr h)
        simp [F, show ¬m+t≤n by omega]
      rw [← er]
      apply sum_congr rfl
      intro t ht
      have := mem_range.mp ht
      simp [F, show m+t≤n by omega]
    _ = ∑ t ∈ range (n+1), ∑ m ∈ range (n+1), F m t := sum_comm
    _ = ∑ t ∈ range (min n c+1), ∑ m ∈ range (n+1), F m t := by
      symm
      apply sum_subset (range_mono (by omega))
      intro t ht ho
      have := mem_range.mp ht
      have hn : ¬ t < min n c + 1 := fun h => ho (mem_range.mpr h)
      have htc : ¬ t ≤ c := by omega
      simp [F, htc]
    _ = _ := by
      apply sum_congr rfl
      intro t ht
      have ht' := mem_range.mp ht
      have er : ∑ m ∈ range (n-t+1), F m t = ∑ m ∈ range (n+1), F m t := by
        apply sum_subset (range_mono (by omega))
        intro m hm ho
        have hn : ¬ m < n-t+1 := fun h => ho (mem_range.mpr h)
        simp [F, show ¬m+t≤n by omega]
      rw [← er]
      apply sum_congr rfl
      intro m hm
      have := mem_range.mp hm
      simp [F, show m+t≤n by omega, show t≤c by omega]

/-- Exact coefficient formula with triangle factors indexed by t in the outer sum. -/
theorem finalistSlice_coeff (n c : ℕ) :
    PowerSeries.coeff c ((finalistSlice n).coeff n) =
      ∑ t ∈ range (min n c + 1), ∑ m ∈ range (n-t+1),
        (2:ℚ)^t / (2*m).factorial * ((n-m).choose t) * ParityCentral.d n t m *
          kernelCoeff (n-m) (c-t) := by
  rw [slice_expand]
  simp only [finsetSum_coeff, map_sum]
  rw [← finalistSum_swap_triangle]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro t ht
  exact slice_piece_coeff n m t c (by simpa using hm) (by simpa using ht)

end A263104

end

/- FinalistRational.lean -/
section

namespace A263104

open Polynomial Finset

abbrev FinalistPoly := Polynomial (PowerSeries ℚ)

/-- Each additional quadratic factor in the normalized diagonal slice. -/
noncomputable def finalistRatio : FinalistPoly :=
  (2*X*C PowerSeries.X + (1+X^2))*C ((1-PowerSeries.X^2)⁻¹)

/-- The degree-k coefficient contributed by the exponential before the quadratic terms. -/
noncomputable def finalistInput (k : ℕ) : FinalistPoly :=
  (1-X)*(1+X)^k*C (PowerSeries.C (1/(k.factorial:ℚ))*parityKernel 0)

theorem finalistSlice_zero : finalistSlice 0 = finalistInput 0 := by
  simp [finalistSlice, finalistInput]

theorem finalistSlice_succ (n : ℕ) :
    finalistSlice (n+1) = finalistRatio * finalistSlice n + finalistInput (2*(n+1)) := by
  unfold finalistSlice
  rw [sum_range_succ, mul_add]
  congr 1
  · simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro m hm
    have hm' := mem_range.mp hm
    rw [show n+1-m=n-m+1 by omega]
    have kernel (j : ℕ) : parityKernel (j+1) = parityKernel j *((1-PowerSeries.X^2)⁻¹) := by
      simp [parityKernel, pow_succ, mul_assoc]
    rw [kernel, pow_succ]
    simp only [finalistRatio, map_mul]
    ring
  · simp [finalistInput, mul_assoc]

/-- The recurrence fixes every even-degree slice. -/
theorem finalistSlice_unique (f : ℕ → FinalistPoly) (h0 : f 0 = finalistInput 0)
    (hs : ∀ n, f (n+1) = finalistRatio * f n + finalistInput (2*(n+1))) :
    ∀ n, f n = finalistSlice n := by
  intro n
  induction n with
  | zero => exact h0.trans finalistSlice_zero.symm
  | succ n ih => rw [hs, ih, finalistSlice_succ]

/-- The rational kernel denominator, whose constant coefficient is one. -/
noncomputable def finalistDenominator : PowerSeries FinalistPoly :=
  1 - PowerSeries.C finalistRatio * PowerSeries.X^2

/-- The normalized series in the total homogeneous degree variable v. -/
noncomputable def finalistRational : PowerSeries FinalistPoly :=
  PowerSeries.C ((1-X)*C (parityKernel 0)) *
    PowerSeries.rescale (1+X) (PowerSeries.exp FinalistPoly) *
    PowerSeries.invOfUnit finalistDenominator 1

theorem finalistRational_mul_denominator :
    finalistRational * finalistDenominator =
      PowerSeries.C ((1-X)*C (parityKernel 0)) *
        PowerSeries.rescale (1+X) (PowerSeries.exp FinalistPoly) := by
  rw [finalistRational, mul_assoc _ _ finalistDenominator,
    PowerSeries.invOfUnit_mul _ _ (by simp [finalistDenominator]), mul_one]

private theorem rational_coeff_eq (k : ℕ) :
    PowerSeries.coeff k finalistRational -
      (if 2 ≤ k then finalistRatio * PowerSeries.coeff (k-2) finalistRational else 0) =
      finalistInput k := by
  have h := congrArg (PowerSeries.coeff (R := FinalistPoly) k) finalistRational_mul_denominator
  rw [finalistDenominator, mul_sub, mul_one, ← mul_assoc, map_sub, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp] at h
  rw [mul_comm _ finalistRatio] at h
  refine h.trans ?_
  have hc (q : ℚ) : algebraMap ℚ FinalistPoly q = C (PowerSeries.C q) := rfl
  rw [hc, finalistInput, map_mul]
  ring

/-- Exact homogeneous coefficient of the rational-exponential formal series. -/
theorem finalistRational_coeff_even (n : ℕ) :
    PowerSeries.coeff (2*n) finalistRational = finalistSlice n := by
  apply finalistSlice_unique (fun j => PowerSeries.coeff (2*j) finalistRational)
  · simpa using rational_coeff_eq 0
  · intro j
    have e := rational_coeff_eq (2*(j+1))
    rw [if_pos (by omega), show 2*(j+1)-2=2*j by omega] at e
    linear_combination e

/-- The u and z variables embedded as constant series in v. -/
noncomputable def finalistU : PowerSeries FinalistPoly := PowerSeries.C X
noncomputable def finalistZ : PowerSeries FinalistPoly := PowerSeries.C (C PowerSeries.X)

/-- P(vu,v,z) after marking x=vu and y=v. -/
noncomputable def finalistDenominatorCleared : PowerSeries FinalistPoly :=
  1-(PowerSeries.X*finalistU)^2-PowerSeries.X^2-finalistZ^2-
    2*(PowerSeries.X*finalistU)*PowerSeries.X*finalistZ

noncomputable def finalistFullExp : PowerSeries FinalistPoly :=
  PowerSeries.C (C (PowerSeries.exp ℚ)) *
    PowerSeries.rescale (1+X) (PowerSeries.exp FinalistPoly)

private theorem ratio_cancel :
    finalistRatio * C (1-PowerSeries.X^2) = 2*X*C PowerSeries.X+(1+X^2) := by
  have hh : PowerSeries.constantCoeff (1-PowerSeries.X^2 : PowerSeries ℚ) ≠ 0 := by simp
  simp only [finalistRatio, mul_assoc, ← map_mul, PowerSeries.inv_mul_cancel _ hh, map_one, mul_one]

private theorem kernel_cancel :
    (1-PowerSeries.X^2)*parityKernel 0 = (1-PowerSeries.X)*PowerSeries.exp ℚ := by
  have hh : PowerSeries.constantCoeff (1+PowerSeries.X : PowerSeries ℚ) ≠ 0 := by simp
  have hk : parityKernel 0 * (1+PowerSeries.X) = PowerSeries.exp ℚ := by
    simp [parityKernel, mul_assoc, PowerSeries.inv_mul_cancel _ hh]
  calc
    _ = (1-PowerSeries.X) * (parityKernel 0 * (1+PowerSeries.X)) := by ring
    _ = _ := by rw [hk]

theorem finalistDenominatorCleared_factor :
    finalistDenominatorCleared =
      PowerSeries.C (C (1-PowerSeries.X^2)) * finalistDenominator := by
  unfold finalistDenominator
  rw [mul_sub, mul_one]
  rw [← mul_assoc, mul_comm (PowerSeries.C (C (1-PowerSeries.X^2))) (PowerSeries.C finalistRatio),
    ← map_mul, ratio_cancel]
  simp only [finalistDenominatorCleared, finalistU, finalistZ, map_sub, map_one,
    map_pow, map_mul, map_add, map_ofNat]
  ring

theorem finalistRational_cleared :
    finalistDenominatorCleared * (PowerSeries.X * finalistRational) =
      (PowerSeries.X-PowerSeries.X*finalistU)*(1-finalistZ)*finalistFullExp := by
  rw [finalistDenominatorCleared_factor]
  have rearrange (d r v f : PowerSeries FinalistPoly) : d*r*(v*f) = v*d*(f*r) := by ring
  rw [rearrange, finalistRational_mul_denominator]
  let e := PowerSeries.rescale (1+X) (PowerSeries.exp FinalistPoly)
  change PowerSeries.X * PowerSeries.C (C (1-PowerSeries.X^2)) *
    (PowerSeries.C ((1-X)*C (parityKernel 0)) * e) = _
  have rearrangeC : C (1-PowerSeries.X^2) * ((1-X)*C (parityKernel 0)) =
      (1-X)*C ((1-PowerSeries.X)*PowerSeries.exp ℚ) := by
    rw [← kernel_cancel, map_mul]
    ring
  rw [show PowerSeries.X * PowerSeries.C (C (1-PowerSeries.X^2)) *
    (PowerSeries.C ((1-X)*C (parityKernel 0)) * e) =
    PowerSeries.X * PowerSeries.C (C (1-PowerSeries.X^2)*((1-X)*C (parityKernel 0))) * e by
      simp only [map_mul]; ring, rearrangeC]
  dsimp [e, finalistFullExp, finalistU, finalistZ]
  simp only [map_mul, map_sub, map_one]
  ring

theorem finalistDenominatorCleared_ne_zero : finalistDenominatorCleared ≠ 0 := by
  have base : (1-PowerSeries.X^2 : PowerSeries ℚ) ≠ 0 := by
    intro contra
    have := congrArg (PowerSeries.constantCoeff (R := ℚ)) contra
    simp at this
  rw [finalistDenominatorCleared_factor]
  apply mul_ne_zero
  · intro hz
    have hc := congrArg (PowerSeries.constantCoeff (R := FinalistPoly)) hz
    simp only [PowerSeries.constantCoeff_C, map_zero] at hc
    exact base (Polynomial.C_eq_zero.mp hc)
  · intro hz
    have hc := congrArg (PowerSeries.constantCoeff (R := FinalistPoly)) hz
    simp [finalistDenominator] at hc

/-- A marked coefficient series satisfying the cleared equation coincides with
the normalized rational series after the outer shift by one power of v. -/
theorem finalistRational_cleared_unique (f : PowerSeries FinalistPoly)
    (hf : finalistDenominatorCleared * f =
      (PowerSeries.X-PowerSeries.X*finalistU)*(1-finalistZ)*finalistFullExp) :
    f = PowerSeries.X * finalistRational :=
  mul_left_cancel₀ finalistDenominatorCleared_ne_zero (hf.trans finalistRational_cleared.symm)

/-- Read the x^a y^(k-a) z^c coefficient of exp(x+y+z) in the marked variables. -/
theorem finalistFullExp_read (k a c : ℕ) :
    PowerSeries.coeff c ((PowerSeries.coeff k finalistFullExp).coeff a) =
      if a ≤ k then 1 / ((a.factorial : ℚ) * (k-a).factorial * c.factorial) else 0 := by
  have hc (q : ℚ) : algebraMap ℚ FinalistPoly q = C (PowerSeries.C q) := rfl
  rw [finalistFullExp, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    hc, ← mul_assoc, coeff_mul_C, coeff_C_mul, coeff_one_add_X_pow,
    ← map_natCast (PowerSeries.C (R := ℚ)) (k.choose a), PowerSeries.coeff_mul_C,
    PowerSeries.coeff_mul_C, PowerSeries.coeff_exp]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  split_ifs with h
  · rw [Nat.cast_choose ℚ h]
    have hk : (k.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  · simp [Nat.choose_eq_zero_of_lt (by omega : k<a)]

end A263104

end

/- Regrading.lean -/
section

namespace A263104.Regrading

abbrev Tri := MvPowerSeries ℕ ℚ
abbrev Z := PowerSeries ℚ
abbrev U := Polynomial Z
abbrev V := PowerSeries U

/-- Classes are indexed by sums of distinct town labels 0,1,2. -/
noncomputable def key (a b c : ℕ) : ℕ →₀ ℕ :=
  Finsupp.single 1 a + Finsupp.single 2 b + Finsupp.single 3 c

noncomputable def mark (f : Tri) : V :=
  PowerSeries.mk fun k => ∑ a ∈ Finset.range (k+1),
    Polynomial.monomial a (PowerSeries.mk fun c => MvPowerSeries.coeff (key a (k-a) c) f)

noncomputable def read (g : V) (k a c : ℕ) : ℚ :=
  PowerSeries.coeff c ((PowerSeries.coeff k g).coeff a)

theorem ext {f g : V} (h : ∀ k a c, read f k a c = read g k a c) : f = g := by
  apply PowerSeries.ext
  intro k
  apply Polynomial.ext
  intro a
  apply PowerSeries.ext
  intro c
  exact h k a c

@[simp] theorem read_mark (f : Tri) (k a c : ℕ) : read (mark f) k a c =
    if a ≤ k then MvPowerSeries.coeff (key a (k-a) c) f else 0 := by
  classical
  unfold mark read
  by_cases ha : a ≤ k <;> simp [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, ha]

@[simp] theorem read_add (f g : V) (k a c : ℕ) :
    read (f+g) k a c = read f k a c + read g k a c := by simp [read]

@[simp] theorem read_sub (f g : V) (k a c : ℕ) :
    read (f-g) k a c = read f k a c - read g k a c := by simp [read]

@[simp] theorem mark_add (f g : Tri) : mark (f+g) = mark f + mark g := by
  apply ext; intro k a c
  by_cases ha : a ≤ k <;> simp [ha]

@[simp] theorem mark_sub (f g : Tri) : mark (f-g) = mark f - mark g := by
  apply ext; intro k a c
  by_cases ha : a ≤ k <;> simp [ha]

private theorem key_succ_x (a b c : ℕ) :
    key (a+1) b c = Finsupp.single 1 1 + key a b c := by
  simp [key, Finsupp.single_add, add_left_comm, add_assoc]

private theorem key_succ_y (a b c : ℕ) :
    key a (b+1) c = Finsupp.single 2 1 + key a b c := by
  simp [key, Finsupp.single_add, add_left_comm, add_assoc]

private theorem key_succ_z (a b c : ℕ) :
    key a b (c+1) = Finsupp.single 3 1 + key a b c := by
  simp [key, Finsupp.single_add, add_comm, add_left_comm, add_assoc]

private theorem xshift (f : Tri) (a b c : ℕ) : MvPowerSeries.coeff (key a b c)
    (MvPowerSeries.X 1 * f) = if a=0 then 0 else MvPowerSeries.coeff (key (a-1) b c) f := by
  cases a with
  | zero => simp [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul,Finsupp.single_le_iff,key]
  | succ a => simp [key_succ_x,MvPowerSeries.X,MvPowerSeries.coeff_add_monomial_mul]

private theorem yshift (f : Tri) (a b c : ℕ) : MvPowerSeries.coeff (key a b c)
    (MvPowerSeries.X 2 * f) = if b=0 then 0 else MvPowerSeries.coeff (key a (b-1) c) f := by
  cases b with
  | zero => simp [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul,Finsupp.single_le_iff,key]
  | succ b => simp [key_succ_y,MvPowerSeries.X,MvPowerSeries.coeff_add_monomial_mul]

private theorem zshift (f : Tri) (a b c : ℕ) : MvPowerSeries.coeff (key a b c)
    (MvPowerSeries.X 3 * f) = if c=0 then 0 else MvPowerSeries.coeff (key a b (c-1)) f := by
  cases c with
  | zero => simp [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul,Finsupp.single_le_iff,key]
  | succ c => simp [key_succ_z,MvPowerSeries.X,MvPowerSeries.coeff_add_monomial_mul]

noncomputable abbrev u : V := PowerSeries.C Polynomial.X
noncomputable abbrev z : V := PowerSeries.C (Polynomial.C PowerSeries.X)
noncomputable abbrev v : V := PowerSeries.X

@[simp] theorem mark_x (f : Tri) : mark (MvPowerSeries.X 1 * f) = v * (u * mark f) := by
  apply ext; intro k a c
  rw [read_mark]
  cases k with
  | zero =>
    cases a <;> simp [read,v,xshift]
  | succ k =>
    cases a with
    | zero => simp [read,v,u,xshift]
    | succ a =>
      simp only [read, v, u, PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C_mul,Polynomial.coeff_X_mul]
      change _ = read (mark f) k a c
      simp [read_mark,xshift]

@[simp] theorem mark_y (f : Tri) : mark (MvPowerSeries.X 2 * f) = v * mark f := by
  apply ext; intro k a c
  rw [read_mark]
  cases k with
  | zero => cases a <;> simp [read,v,yshift]
  | succ k =>
    change _ = PowerSeries.coeff c ((PowerSeries.coeff (k+1) (PowerSeries.X*mark f)).coeff a)
    rw [PowerSeries.coeff_succ_X_mul]
    change _ = read (mark f) k a c
    simp only [read_mark, yshift]
    by_cases ha : a ≤ k
    · rw [if_pos (by omega),if_neg (by omega),if_pos ha,
        show k+1-a-1=k-a by omega]
    · by_cases hb : a = k+1
      · subst a; simp
      · rw [if_neg (by omega),if_neg ha]

@[simp] theorem mark_z (f : Tri) : mark (MvPowerSeries.X 3 * f) = z * mark f := by
  apply ext; intro k a c
  rw [read_mark]
  cases c with
  | zero => simp [read,z,zshift]
  | succ c =>
    simp only [read,z,PowerSeries.coeff_C_mul,Polynomial.coeff_C_mul,PowerSeries.coeff_succ_X_mul]
    change _ = read (mark f) k a c
    simp [zshift,read_mark]

/-- The original triangle determinant and its y-minus-x differential numerator. -/
noncomputable def denominator : Tri :=
  1-(MvPowerSeries.X 1)^2-(MvPowerSeries.X 2)^2-(MvPowerSeries.X 3)^2-
    2*(MvPowerSeries.X 1)*(MvPowerSeries.X 2)*(MvPowerSeries.X 3)

noncomputable def numerator : Tri :=
  (MvPowerSeries.X 2 - MvPowerSeries.X 1)*(1-MvPowerSeries.X 3)

theorem mark_denominator (f : Tri) :
    mark (denominator*f) = finalistDenominatorCleared * mark f := by
  let X := (MvPowerSeries.X : ℕ → Tri)
  have expand : denominator*f = f - X 1*(X 1*f) - X 2*(X 2*f) - X 3*(X 3*f)
      - (X 1*(X 2*(X 3*f)) + X 1*(X 2*(X 3*f))) := by unfold denominator; dsimp [X]; ring
  rw [expand]
  dsimp only [X]
  simp only [mark_sub,mark_add,mark_x,mark_y,mark_z]
  change _ = (1-(v*u)^2-v^2-z^2-2*(v*u)*v*z)*mark f
  ring

theorem mark_numerator (f : Tri) :
    mark (numerator*f) = (v-v*u)*(1-z)*mark f := by
  let X := (MvPowerSeries.X : ℕ → Tri)
  have expand : numerator*f = X 2*f-X 1*f-(X 2*(X 3*f)-X 1*(X 3*f)) := by
    unfold numerator; dsimp [X]; ring
  rw [expand]
  dsimp only [X]
  simp only [mark_sub,mark_x,mark_y,mark_z]
  ring

/-- The entire first derivative, with x=v*u, y=v and z left as a series variable. -/
theorem mark_of_differential_equation (E D : Tri)
    (hE : ∀ a b c : ℕ, MvPowerSeries.coeff (key a b c) E =
      1/((a.factorial:ℚ)*b.factorial*c.factorial))
    (hD : denominator*D = numerator*E) :
    mark D = v * finalistRational := by
  have markedExp : mark E = finalistFullExp := by
    apply ext
    intro k a c
    rw [read_mark]
    change _ = PowerSeries.coeff c ((PowerSeries.coeff k finalistFullExp).coeff a)
    rw [finalistFullExp_read]
    split <;> simp [hE]
  have eq := congrArg mark hD
  rw [mark_denominator,mark_numerator,markedExp] at eq
  exact finalistRational_cleared_unique (mark D) eq

/-- General coefficient extraction, allowing either parity of a+b. -/
theorem coefficient_of_marked_derivative (E D : Tri)
    (hE : ∀ a b c : ℕ, MvPowerSeries.coeff (key a b c) E =
      1/((a.factorial:ℚ)*b.factorial*c.factorial))
    (hD : denominator*D = numerator*E) (a b c : ℕ) :
    MvPowerSeries.coeff (key a (b+1) c) D =
      PowerSeries.coeff c ((PowerSeries.coeff (a+b) finalistRational).coeff a) := by
  have val := congrArg (fun f => read f (a+b+1) a c) (mark_of_differential_equation E D hE hD)
  rw [read_mark,if_pos (by omega),show a+b+1-a=b+1 by omega] at val
  simpa [read,v] using val

/-- All formal series satisfying the EGF differential equation and usual
factorial exponential coefficients have the published marked coefficient. -/
theorem coefficient_of_differential_equation (E D : Tri)
    (hE : ∀ a b c : ℕ, MvPowerSeries.coeff (key a b c) E =
      1/((a.factorial:ℚ)*b.factorial*c.factorial))
    (hD : denominator*D = numerator*E) (n c : ℕ) :
    MvPowerSeries.coeff (key n (n+1) c) D = PowerSeries.coeff c ((finalistSlice n).coeff n) := by
  simpa only [← Nat.two_mul,finalistRational_coeff_even] using
    coefficient_of_marked_derivative E D hE hD n n c

end A263104.Regrading

end

/- EvenSpreadSlice.lean -/
section

namespace A263104

open Polynomial Finset

/-- Combining the two differentiated denominator terms gives K-z. -/
def evenSpreadK (m j : ℕ) : ℚ := 1+((j+1 : ℕ):ℚ)*(2*m+1)

noncomputable def evenSpreadWeight (m j : ℕ) : PowerSeries ℚ :=
  TransferKernel.beta (j+1) * (PowerSeries.C (evenSpreadK m j) - PowerSeries.X)

theorem evenSpreadWeight_pos (m j w : ℕ) : 0 < PowerSeries.coeff w (evenSpreadWeight m j) := by
  apply TransferKernel.K_sub_pos
  unfold evenSpreadK
  have h : (1:ℚ) ≤ (j+1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 j
  have h2 : (1:ℚ) ≤ 2*m+1 := by linarith [Nat.cast_nonneg (α:=ℚ) m]
  linarith [mul_le_mul h h2 (by norm_num : (0:ℚ) ≤ 1) (by positivity)]

/-- Homogeneous degree 2s+2 in x,y, written in u=x/y. The constant factor 2
in the second derivative is omitted. -/
noncomputable def evenSpreadSlice (s : ℕ) : Polynomial (PowerSeries ℚ) :=
  (1-X)* ∑ m ∈ range (s+1),
    (1+X)^(2*m+1) * (2*X*C PowerSeries.X+(1+X^2))^(s-m) *
      C (PowerSeries.C (1/((2*m+1).factorial:ℚ))*evenSpreadWeight m (s-m))

private noncomputable def evenScalar (m j t : ℕ) : ℚ :=
  (2:ℚ)^t/(2*m+1).factorial*(j.choose t)

private noncomputable def evenPiece (m j t : ℕ) : Polynomial (PowerSeries ℚ) :=
  (EvenCentral.E m (j-t)).map PowerSeries.C * X^t *
    C (PowerSeries.C (evenScalar m j t)*(evenSpreadWeight m j * PowerSeries.X^t))

private theorem even_expand (s : ℕ) :
    evenSpreadSlice s = ∑ m ∈ range (s+1), ∑ t ∈ range (s-m+1), evenPiece m (s-m) t := by
  unfold evenSpreadSlice
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro m _
  rw [add_pow (2*X*C PowerSeries.X : Polynomial (PowerSeries ℚ)) (1+X^2), Finset.mul_sum,
    Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  simp only [evenPiece, EvenCentral.E, evenScalar, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_add, Polynomial.map_pow,
    div_eq_mul_inv, map_one, map_mul, map_pow, map_natCast, map_ofNat, mul_pow]
  ring

private theorem even_coeff (k c m j t : ℕ) :
    PowerSeries.coeff c ((evenPiece m j t).coeff k) =
    if t≤k ∧ t≤c then (EvenCentral.E m (j-t)).coeff (k-t)*evenScalar m j t*
      PowerSeries.coeff (c-t) (evenSpreadWeight m j) else 0 := by
  rw [evenPiece, coeff_mul_C, coeff_mul_X_pow']
  by_cases hk : t ≤ k
  · rw [if_pos hk, coeff_map, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_mul_X_pow']
    by_cases hc : t ≤ c
    · rw [if_pos hc, if_pos ⟨hk,hc⟩]; ring
    · simp [hc]
  · simp [hk]

theorem evenSpreadSlice_pos (s k c : ℕ) (hk : k ≤ s) :
    0 < PowerSeries.coeff c ((evenSpreadSlice s).coeff k) := by
  rw [even_expand]
  simp only [finsetSum_coeff, map_sum, even_coeff]
  apply sum_pos'
  · intro m hm
    apply sum_nonneg
    intro t ht
    have hm' := mem_range.mp hm
    have ht' := mem_range.mp ht
    split_ifs with h
    · have hE := EvenCentral.coeff_nonneg m (s-m-t) (k-t) (by omega)
      have hs : 0 ≤ evenScalar m (s-m) t := by unfold evenScalar; positivity
      exact mul_nonneg (mul_nonneg hE hs) (evenSpreadWeight_pos _ _ _).le
    · rfl
  · refine ⟨s, by simp, ?_⟩
    simp only [Nat.sub_self, Nat.zero_add, Finset.sum_range_one, zero_le, and_self,
      if_true, Nat.sub_zero]
    have hE := EvenCentral.coeff_pos s k hk
    have hs : 0 < evenScalar s 0 0 := by simp [evenScalar]; positivity
    exact mul_pos (mul_pos hE hs) (evenSpreadWeight_pos _ _ _)

end A263104

end

/- EvenSpreadRational.lean -/
section

namespace A263104

open Finset Polynomial
private abbrev VSeries := PowerSeries FinalistPoly

noncomputable def finalistGeomInv : VSeries :=
  PowerSeries.invOfUnit finalistDenominator 1

private theorem unroll (f : VSeries) (k : ℕ) :
    PowerSeries.coeff k (f*finalistGeomInv) = PowerSeries.coeff k f +
      if 2≤k then PowerSeries.coeff (k-2) (f*finalistGeomInv) * finalistRatio else 0 := by
  have h := PowerSeries.invOfUnit_mul finalistDenominator 1 (by simp [finalistDenominator])
  have hh : (f*finalistGeomInv)*finalistDenominator = f := by
    rw [mul_assoc, finalistGeomInv, h, mul_one]
  have e := congrArg (PowerSeries.coeff (R := FinalistPoly) k) hh
  rw [finalistDenominator, mul_sub, mul_one, ← mul_assoc, map_sub, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mul_C] at e
  exact sub_eq_iff_eq_add.mp e

theorem finalistGeom_coeff (f : VSeries) (n e : ℕ) (he : e ≤ 1) :
    PowerSeries.coeff (2*n+e) (f*finalistGeomInv) =
      ∑ m ∈ range (n+1), PowerSeries.coeff (2*m+e) f * finalistRatio^(n-m) := by
  induction n with
  | zero => simp [unroll, show ¬ 2≤e by omega]
  | succ n ih =>
    rw [unroll, if_pos (by omega), show 2*(n+1)+e-2=2*n+e by omega, ih, sum_range_succ _ (n+1)]
    simp only [Nat.sub_self, pow_zero, mul_one, Finset.sum_mul]
    rw [add_comm (PowerSeries.coeff (2*(n+1)+e) f)]
    apply congrArg (· + PowerSeries.coeff (2*(n+1)+e) f)
    apply sum_congr rfl
    intro m hm
    rw [show n+1-m=(n-m)+1 by have := mem_range.mp hm; omega, pow_succ, mul_assoc]

theorem finalistGeomSq_coeff (f : VSeries) (n e : ℕ) (he : e ≤ 1) :
    PowerSeries.coeff (2*n+e) (f*finalistGeomInv*finalistGeomInv) =
      ∑ m ∈ range (n+1), (↑(n-m+1) : FinalistPoly) *
        PowerSeries.coeff (2*m+e) f * finalistRatio^(n-m) := by
  induction n with
  | zero => simp [unroll, show ¬ 2≤e by omega]
  | succ n ih =>
    rw [unroll, if_pos (by omega), show 2*(n+1)+e-2=2*n+e by omega, ih,
      finalistGeom_coeff f _ e he, sum_range_succ _ (n+1), sum_range_succ _ (n+1)]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.zero_add, Nat.cast_one, one_mul, Finset.sum_mul]
    rw [add_right_comm _ (PowerSeries.coeff (2*(n+1)+e) f), ← Finset.sum_add_distrib]
    apply congrArg (· + PowerSeries.coeff (2*(n+1)+e) f)
    apply sum_congr rfl
    intro m hm
    rw [show n+1-m=(n-m)+1 by have := mem_range.mp hm; omega, pow_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

/-- The marked expression for half of (∂_y²−∂_x²)G. All divisions are by
power series with invertible constant coefficient. -/
noncomputable def evenSpreadRational : VSeries :=
  let invD : PowerSeries ℚ := (1-PowerSeries.X^2)⁻¹
  let v : VSeries := PowerSeries.X
  let E := PowerSeries.rescale (1+X) (PowerSeries.exp FinalistPoly)
  v * PowerSeries.C ((1-X)*C ((1-PowerSeries.X)*PowerSeries.exp ℚ*invD)) *
    (E*finalistGeomInv) +
  v^2 * PowerSeries.C ((1-X)*(1+X)*C (PowerSeries.exp ℚ*invD)) *
    (E*finalistGeomInv*finalistGeomInv)

private theorem coeff_scaled_exp (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.rescale (1+X) (PowerSeries.exp FinalistPoly)) =
     (1+X)^k * C (PowerSeries.C (1/(k.factorial:ℚ))) := by
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  rfl

theorem evenSpreadRational_coeff (s : ℕ) :
    PowerSeries.coeff (2*s+2) evenSpreadRational = evenSpreadSlice s := by
  let E := PowerSeries.rescale (1+X) (PowerSeries.exp FinalistPoly)
  let D : PowerSeries ℚ := (1-PowerSeries.X^2)⁻¹
  let A : FinalistPoly := (1-X)*C ((1-PowerSeries.X)*PowerSeries.exp ℚ*D)
  let B : FinalistPoly := (1-X)*(1+X)*C (PowerSeries.exp ℚ*D)
  have repr : evenSpreadRational =
      PowerSeries.X * (PowerSeries.C A * (E*finalistGeomInv)) +
      PowerSeries.X^2 * (PowerSeries.C B * (E*finalistGeomInv*finalistGeomInv)) := by
    dsimp [evenSpreadRational,A,B,D,E]
    ring
  rw [repr, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, finalistGeom_coeff E s 1 (by decide)]
  have hb := finalistGeomSq_coeff E s 0 (by decide)
  simp only [Nat.add_zero] at hb
  rw [hb, evenSpreadSlice, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply sum_congr rfl
  intro m _
  change A * (PowerSeries.coeff (2*m+1) (PowerSeries.rescale _ (PowerSeries.exp _)) * _) +
      B * (_ * PowerSeries.coeff (2*m) (PowerSeries.rescale _ (PowerSeries.exp _)) * _) = _
  rw [coeff_scaled_exp, coeff_scaled_exp]
  have fac : (1/((2*m).factorial:ℚ)) = ((2*m+1 : ℕ):ℚ) / ((2*m+1).factorial:ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    have ha : (((2*m).factorial:ℕ):ℚ) ≠ 0 := by positivity
    have hb : ((2*m+1:ℕ):ℚ) ≠ 0 := by positivity
    field_simp
  rw [fac]
  simp only [A,B,D,evenSpreadWeight,TransferKernel.beta,evenSpreadK,finalistRatio,
    map_mul,map_sub,map_add,map_one,map_pow,map_natCast,map_ofNat,mul_pow,div_eq_mul_inv,
    Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat, pow_succ _ (s-m), pow_succ _ (2*m)]
  ring

theorem evenSpreadRational_pos (s k c : ℕ) (hk : k ≤ s) :
    0 < PowerSeries.coeff c ((PowerSeries.coeff (2*s+2) evenSpreadRational).coeff k) := by
  rw [evenSpreadRational_coeff]
  exact evenSpreadSlice_pos s k c hk

/-- The equation with both copies of P(vu,v,z) cleared. This is the marked
right side for half of the second-derivative difference. -/
theorem evenSpreadRational_cleared :
    finalistDenominatorCleared^2 * evenSpreadRational =
      (PowerSeries.X-PowerSeries.X*finalistU)*finalistFullExp *
        ((1-finalistZ)*finalistDenominatorCleared +
          (PowerSeries.X*finalistU+PowerSeries.X)*(1-finalistZ^2)) := by
  let W : VSeries := PowerSeries.C (C ((1-PowerSeries.X^2 : PowerSeries ℚ)⁻¹))
  have hW : (1-finalistZ^2)*W=1 := by
    have h : PowerSeries.constantCoeff (1-PowerSeries.X^2 : PowerSeries ℚ) ≠ 0 := by simp
    have hh := congrArg (fun q : PowerSeries ℚ => (PowerSeries.C (C q) : VSeries))
      (PowerSeries.mul_inv_cancel _ h)
    simpa only [W,finalistZ,map_mul,map_sub,map_pow,map_one] using hh
  have hI : finalistDenominator*finalistGeomInv=1 :=
    PowerSeries.mul_invOfUnit _ _ (by simp [finalistDenominator])
  have dP : finalistDenominatorCleared = (1-finalistZ^2)*finalistDenominator := by
    rw [finalistDenominatorCleared_factor]
    simp [finalistZ]
  have repr : evenSpreadRational =
      (PowerSeries.X-PowerSeries.X*finalistU)*finalistFullExp *
        (W*((1-finalistZ)*finalistGeomInv+
          PowerSeries.X*(1+finalistU)*finalistGeomInv^2)) := by
    dsimp [evenSpreadRational, W, finalistU, finalistZ, finalistFullExp]
    simp only [map_mul,map_add,map_sub,map_one]
    ring
  rw [repr, dP]
  have eq (d q w i z v u a : VSeries) :
      (d*q)^2*(a*(w*((1-z)*i+v*(1+u)*i^2))) =
      a*((d*w)*(q*i)*(d*((1-z)*q+v*(1+u)*(q*i)))) := by ring
  rw [eq, hW, hI]
  ring

theorem evenSpreadRational_cleared_unique (f : VSeries)
    (hf : finalistDenominatorCleared^2 * f =
      (PowerSeries.X-PowerSeries.X*finalistU)*finalistFullExp *
        ((1-finalistZ)*finalistDenominatorCleared +
        (PowerSeries.X*finalistU+PowerSeries.X)*(1-finalistZ^2))) :
    f = evenSpreadRational :=
  mul_left_cancel₀ (pow_ne_zero _ finalistDenominatorCleared_ne_zero)
    (hf.trans evenSpreadRational_cleared.symm)

end A263104

end

/- TagCount.lean -/
section

namespace A263104.TagCount

open OMA.S_oeis_a263104

/-- The three bundles are indexed by the sums of the endpoint numbers: 1, 2 and 3. -/
def edgeClass (v w : Fin 3) : Fin 3 :=
  match v.val + w.val with
  | 1 => 0
  | 2 => 1
  | _ => 2

def capacity (a b c : ℕ) (e : Fin 3) : ℕ := ![a,b,c] e

def bundle {len : ℕ} (v : Fin len → Fin 3) (i : Fin len) : Fin 3 :=
  edgeClass (v i) (v (nextIndex i))

abbrev Positions {len : ℕ} (v : Fin len → Fin 3) (e : Fin 3) :=
  {i : Fin len // bundle v i = e}

def Loopless {len : ℕ} (v : Fin len → Fin 3) : Prop :=
  ∀ i, v i ≠ v (nextIndex i)

private theorem capacity_eq (a b c : ℕ) (v w : Fin 3) :
    capacity a b c (edgeClass v w) = multiplicity a b c v w := by
  fin_cases v <;> fin_cases w <;> rfl

private theorem edgeClass_sum (v w : Fin 3) (h : v ≠ w) :
    (edgeClass v w).val + 1 = v.val + w.val := by
  fin_cases v <;> fin_cases w <;> first | rfl | exact False.elim (h rfl)

private theorem capacity_le (a b c : ℕ) (e : Fin 3) : capacity a b c e ≤ a+b+c := by
  fin_cases e <;> simp [capacity] <;> omega

private abbrev Family (a b c : ℕ) {len : ℕ} (v : Fin len → Fin 3) :=
  (e : Fin 3) → (Positions v e ↪ Fin (capacity a b c e))

private def getTag {a b c len : ℕ} {v : Fin len → Fin 3}
    (f : Family a b c v) (i : Fin len) : Fin (a+b+c) :=
  ⟨(f (bundle v i) ⟨i,rfl⟩).val,
    lt_of_lt_of_le (f (bundle v i) ⟨i,rfl⟩).isLt (capacity_le _ _ _ _)⟩

private theorem getTag_val {a b c len : ℕ} {v : Fin len → Fin 3}
    (f : Family a b c v) {i : Fin len} {e : Fin 3} (h : bundle v i = e) :
    (getTag f i).val = (f e ⟨i,h⟩).val := by
  subst e
  rfl

private def splitTags {a b c len : ℕ} {v : Fin len → Fin 3}
    (t : {tags : Fin len → Fin (a+b+c) // IsTrail a b c v tags}) :
    Family a b c v := fun e =>
  { toFun := fun i =>
      ⟨(t.val i.val).val, by
        calc
          _ < multiplicity a b c (v i.val) (v (nextIndex i.val)) := (t.property.1 i.val).2
          _ = capacity a b c (bundle v i.val) := (capacity_eq _ _ _ _ _).symm
          _ = capacity a b c e := congrArg _ i.property⟩
    inj' := by
      intro i j hij
      apply Subtype.ext
      apply t.property.2
      apply Prod.ext
      · change (v i.val).val + (v (nextIndex i.val)).val =
            (v j.val).val + (v (nextIndex j.val)).val
        rw [← edgeClass_sum _ _ (t.property.1 i.val).1,
            ← edgeClass_sum _ _ (t.property.1 j.val).1]
        exact congrArg (fun e : Fin 3 => e.val + 1) (i.property.trans j.property.symm)
      · exact congrArg (fun x : Fin (capacity a b c e) => x.val) hij }

private def joinTags {a b c len : ℕ} {v : Fin len → Fin 3} (h : Loopless v)
    (f : Family a b c v) : {tags : Fin len → Fin (a+b+c) // IsTrail a b c v tags} :=
  ⟨getTag f, by
    constructor
    · intro i
      refine ⟨h i, ?_⟩
      rw [← capacity_eq]
      exact (f (bundle v i) ⟨i,rfl⟩).isLt
    · intro i j hij
      have hk : bundle v i = bundle v j := by
        apply Fin.ext
        have hh := congrArg Prod.fst hij
        have hi := edgeClass_sum _ _ (h i)
        have hj := edgeClass_sum _ _ (h j)
        change (v i).val + (v (nextIndex i)).val = (v j).val + (v (nextIndex j)).val at hh
        change (edgeClass _ _).val = (edgeClass _ _).val
        omega
      have ht : (f (bundle v j) ⟨i,hk⟩).val = (f (bundle v j) ⟨j,rfl⟩).val := by
        rw [← getTag_val f hk, ← getTag_val f (rfl : bundle v j = bundle v j)]
        exact congrArg Prod.snd hij
      exact congrArg Subtype.val ((f (bundle v j)).injective (Fin.ext ht))⟩

private def tagEquiv {a b c len : ℕ} {v : Fin len → Fin 3} (h : Loopless v) :
    {tags : Fin len → Fin (a+b+c) // IsTrail a b c v tags} ≃ Family a b c v where
  toFun := splitTags
  invFun := joinTags h
  left_inv := by intro t; apply Subtype.ext; funext i; apply Fin.ext; rfl
  right_inv := by
    intro f
    funext e
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    exact getTag_val f i.property

/-- For a fixed loopless cyclic vertex word, the number of legal taggings is the
    product of the falling factorials for its three edge bundles. -/
theorem fixedWordTagCount {a b c len : ℕ} (v : Fin len → Fin 3) (h : Loopless v) :
    Set.ncard {tags : Fin len → Fin (a+b+c) | IsTrail a b c v tags} =
      a.descFactorial (Fintype.card (Positions v 0)) *
      b.descFactorial (Fintype.card (Positions v 1)) *
      c.descFactorial (Fintype.card (Positions v 2)) := by
  classical
  rw [← Nat.card_coe_set_eq]
  change Nat.card {tags : Fin len → Fin (a+b+c) // IsTrail a b c v tags} = _
  rw [Nat.card_congr (tagEquiv (a := a) (b := b) (c := c) h), Nat.card_eq_fintype_card,
    Fintype.card_pi, Fin.prod_univ_three]
  have hf (e : Fin 3) :
      Fintype.card (Positions v e ↪ Fin (capacity a b c e)) =
        (capacity a b c e).descFactorial (Fintype.card (Positions v e)) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
  rw [hf 0, hf 1, hf 2]
  rfl

/-- A cyclic word with a same-vertex step admits no tagging. -/
theorem fixedWordTagCount_of_loop {a b c len : ℕ} (v : Fin len → Fin 3) (h : ¬ Loopless v) :
    Set.ncard {tags : Fin len → Fin (a+b+c) | IsTrail a b c v tags} = 0 := by
  have emp : {tags : Fin len → Fin (a+b+c) | IsTrail a b c v tags} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro tags htags
    exact h (fun i => (htags.1 i).1)
  rw [emp, Set.ncard_empty]

instance {len : ℕ} (v : Fin len → Fin 3) : Decidable (Loopless v) := by
  unfold Loopless
  infer_instance

/-- The contribution of a cyclic vertex word, including zero for a same-vertex step. -/
noncomputable def wordWeight {len : ℕ} (a b c : ℕ) (v : Fin len → Fin 3) : ℕ :=
  if Loopless v then
    a.descFactorial (Fintype.card (Positions v 0)) *
    b.descFactorial (Fintype.card (Positions v 1)) *
    c.descFactorial (Fintype.card (Positions v 2))
  else 0

theorem rootedTrailCount_eq_sum_wordWeight (a b c len : ℕ) :
    Set.ncard {p : (Fin len → Fin 3) × (Fin len → Fin (a+b+c)) |
      IsTrail a b c p.1 p.2} = ∑ v : Fin len → Fin 3, wordWeight a b c v := by
  classical
  rw [← Nat.card_coe_set_eq]
  change Nat.card {p : (Fin len → Fin 3) × (Fin len → Fin (a+b+c)) //
      IsTrail a b c p.1 p.2} = _
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (IsTrail (len := len) a b c)),
      Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro v _
  change Fintype.card {tags : Fin len → Fin (a+b+c) // IsTrail a b c v tags} = _
  rw [← Nat.card_eq_fintype_card]
  change ({tags : Fin len → Fin (a+b+c) | IsTrail a b c v tags} : Set _).ncard = _
  by_cases h : Loopless v
  · rw [fixedWordTagCount v h, wordWeight, if_pos h]
  · rw [fixedWordTagCount_of_loop v h, wordWeight, if_neg h]

/-- The official cycle count as an exact sum of falling-factorial word weights. -/
theorem cycleCount_eq_sum_wordWeight (a b c : ℕ) :
    cycleCount a b c = ∑ len ∈ Finset.Icc 2 (a+b+c),
      (∑ v : Fin len → Fin 3, wordWeight a b c v) / (2 * len) := by
  unfold cycleCount
  simp_rw [rootedTrailCount_eq_sum_wordWeight]

end A263104.TagCount

end

/- VertexWords.lean -/
section

namespace A263104.VertexWords

open OMA.S_oeis_a263104

variable {R : Type*} [CommSemiring R]

/-- The weight of an open word with prescribed initial and terminal vertices. -/
def pathWeight (M : Matrix (Fin 3) (Fin 3) R) (start finish : Fin 3)
    {n : ℕ} (word : Fin n → Fin 3) : R :=
  ∏ s : Fin (n+1), M (Fin.cons (α := fun _ => Fin 3) start word s) (Fin.snoc (α := fun _ => Fin 3) word finish s)

private theorem pathWeight_cons (M : Matrix (Fin 3) (Fin 3) R)
    (start head finish : Fin 3) {n : ℕ} (word : Fin n → Fin 3) :
    pathWeight M start finish (Fin.cons (α := fun _ => Fin 3) head word) = M start head * pathWeight M head finish word := by
  unfold pathWeight
  rw [← Fin.cons_snoc_eq_snoc_cons, Fin.prod_univ_succ]
  simp

theorem pow_entry_eq_word_sum (M : Matrix (Fin 3) (Fin 3) R) (n : ℕ) (start finish : Fin 3) :
    (M^(n+1)) start finish = ∑ word : Fin n → Fin 3, pathWeight M start finish word := by
  induction n generalizing start finish with
  | zero => simp [pathWeight, Fin.snoc_zero]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)).sum_comp (pathWeight M start finish),
      Fintype.sum_prod_type]
    simp [Fin.consEquiv, pathWeight_cons]

private theorem cyclic_tail_snoc {n : ℕ} (v : Fin (n+1) → Fin 3) (i : Fin (n+1)) :
    Fin.snoc (α := fun _ => Fin 3) (Fin.tail v) (v 0) i = v (nextIndex i) := by
  induction i using Fin.lastCases with
  | last => simp [nextIndex]
  | cast j =>
    rw [Fin.snoc_castSucc]
    apply congrArg v
    apply Fin.ext
    simp [nextIndex, Nat.mod_eq_of_lt (by omega : j.val + 1 < n + 1)]

/-- Trace expansion on the same cyclically indexed vertex words as the desk's trail definition. -/
theorem trace_pow_eq_cyclic_word_sum (M : Matrix (Fin 3) (Fin 3) R) (n : ℕ) :
    (M^(n+1)).trace =
      ∑ v : Fin (n+1) → Fin 3, ∏ i, M (v i) (v (nextIndex i)) := by
  rw [Matrix.trace]
  change (∑ a : Fin 3, (M^(n+1)) a a) = _
  simp_rw [pow_entry_eq_word_sum]
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)).sum_comp
      (fun v => ∏ i, M (v i) (v (nextIndex i))), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro word _
  change pathWeight M a a word = ∏ i, M (Fin.cons (α := fun _ => Fin 3) a word i) (Fin.cons (α := fun _ => Fin 3) a word (nextIndex i))
  unfold pathWeight
  apply Finset.prod_congr rfl
  intro i _
  have h := cyclic_tail_snoc (Fin.cons (α := fun _ => Fin 3) a word) i
  simpa using congrArg (M (Fin.cons (α := fun _ => Fin 3) a word i)) h


/-- The three off-diagonal variables use vertex-index sums 1, 2, and 3,
as in the edge-label test of the proposed desk statement. -/
noncomputable def edgeMatrix : Matrix (Fin 3) (Fin 3) (MvPolynomial ℕ ℕ) :=
  fun a b => if a = b then 0 else MvPolynomial.X (a.val + b.val)

/-- The multiplicities of the vertex pairs in a cyclic word of any length. -/
noncomputable def edgeFrequencies {n : ℕ} (v : Fin n → Fin 3) : ℕ →₀ ℕ :=
  ∑ i, Finsupp.single ((v i).val + (v (nextIndex i)).val) 1

private theorem edge_product {n : ℕ} (v : Fin n → Fin 3) :
    (∏ i, edgeMatrix (v i) (v (nextIndex i))) =
    if TagCount.Loopless v then MvPolynomial.monomial (edgeFrequencies v) 1 else 0 := by
  classical
  by_cases h : TagCount.Loopless v
  · rw [if_pos h]
    unfold edgeFrequencies
    rw [MvPolynomial.monomial_sum_one]
    apply Finset.prod_congr rfl
    intro i _
    simp [edgeMatrix, h i, MvPolynomial.X]
  · rw [if_neg h]
    change ¬ ∀ i, v i ≠ v (nextIndex i) at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [edgeMatrix, hi])

/-- The coefficient counts indexed loopless words with the specified three edge frequencies. -/
theorem trace_coeff_eq_word_count (n : ℕ) (d : ℕ →₀ ℕ) :
    MvPolynomial.coeff d (edgeMatrix^(n+1)).trace =
      (Finset.univ.filter (fun v : Fin (n+1) → Fin 3 =>
        TagCount.Loopless v ∧ edgeFrequencies v = d)).card := by
  classical
  rw [trace_pow_eq_cyclic_word_sum, MvPolynomial.coeff_sum, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro v _
  rw [edge_product]
  by_cases h : TagCount.Loopless v
  · simp [h, MvPolynomial.coeff_monomial, eq_comm]
  · simp [h]


noncomputable def squareSum : MvPolynomial ℕ ℕ :=
  MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2

noncomputable def twiceTriangle : MvPolynomial ℕ ℕ :=
  2 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3

theorem finThree_distinct :
    (0 : Fin 3) ≠ 2 ∧ (2 : Fin 3) ≠ 0 ∧ (1 : Fin 3) ≠ 2 ∧ (2 : Fin 3) ≠ 1 := by decide

private theorem finThree_mk_two (h : 2 < 3) : (⟨2,h⟩ : Fin 3) = 2 := rfl

theorem edgeMatrix_cube :
    edgeMatrix ^ 3 = squareSum • edgeMatrix + twiceTriangle • 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, finThree_mk_two, finThree_distinct.1,
      finThree_distinct.2.1, finThree_distinct.2.2.1, finThree_distinct.2.2.2,
      edgeMatrix, squareSum, twiceTriangle, smul_eq_mul] <;> ring

theorem trace_zero : (edgeMatrix^0).trace = 3 := by
  simp [Matrix.trace]

theorem trace_one : edgeMatrix.trace = 0 := by
  simp [Matrix.trace, edgeMatrix]

theorem trace_two : (edgeMatrix^2).trace = 2 * squareSum := by
  norm_num [pow_two, Matrix.trace, Matrix.mul_apply, finThree_distinct.1,
    finThree_distinct.2.1, finThree_distinct.2.2.1, finThree_distinct.2.2.2,
    Fin.sum_univ_three, edgeMatrix, squareSum]
  ring

/-- The walk trace recurrence underlying the polynomial denominator in the paper. -/
theorem trace_recurrence (n : ℕ) :
    (edgeMatrix^(n+3)).trace =
      squareSum * (edgeMatrix^(n+1)).trace + twiceTriangle * (edgeMatrix^n).trace := by
  rw [pow_add, edgeMatrix_cube, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, pow_succ]
  rfl


/-- The polynomial evaluation that assigns distinct edge labels in each bundle. -/
noncomputable def traceWeight (a b c : ℕ) (p : MvPolynomial ℕ ℕ) : ℕ :=
  (AddMonoidAlgebra.coeff p).sum (fun d m => m * a.descFactorial (d 1) * b.descFactorial (d 2) *
    c.descFactorial (d 3))

theorem traceWeight_zero (a b c : ℕ) : traceWeight a b c 0 = 0 := by simp [traceWeight]

theorem traceWeight_add (a b c : ℕ) (p q : MvPolynomial ℕ ℕ) :
    traceWeight a b c (p+q) = traceWeight a b c p + traceWeight a b c q := by
  unfold traceWeight
  rw [AddMonoidAlgebra.coeff_add]
  apply Finsupp.sum_add_index' <;> intros <;> simp [add_mul]

theorem traceWeight_monomial (a b c : ℕ) (d : ℕ →₀ ℕ) (m : ℕ) :
    traceWeight a b c (MvPolynomial.monomial d m) =
      m * a.descFactorial (d 1) * b.descFactorial (d 2) * c.descFactorial (d 3) := by
  unfold traceWeight
  apply MvPolynomial.sum_monomial_eq
  simp

private noncomputable def traceWeightHom (a b c : ℕ) : MvPolynomial ℕ ℕ →+ ℕ where
  toFun := traceWeight a b c
  map_zero' := traceWeight_zero a b c
  map_add' := traceWeight_add a b c

private theorem bundle_iff_pair_sum {s t : Fin 3} (h : s ≠ t) (e : Fin 3) :
    TagCount.edgeClass s t = e ↔ s.val + t.val = e.val + 1 := by
  fin_cases s <;> fin_cases t <;> fin_cases e <;> first | exact False.elim (h rfl) | decide

theorem edgeFrequencies_apply {n : ℕ} (v : Fin n → Fin 3) (h : TagCount.Loopless v)
    (e : Fin 3) : edgeFrequencies v (e.val+1) = Fintype.card (TagCount.Positions v e) := by
  classical
  rw [edgeFrequencies, Finsupp.finsetSum_apply, Fintype.card_subtype, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp [Finsupp.single_apply, TagCount.bundle, bundle_iff_pair_sum (h i)]

theorem sum_wordWeight_eq_traceWeight (a b c n : ℕ) :
    (∑ v : Fin (n+1) → Fin 3, TagCount.wordWeight a b c v) =
    traceWeight a b c (edgeMatrix^(n+1)).trace := by
  rw [trace_pow_eq_cyclic_word_sum]
  change _ = traceWeightHom a b c (∑ v : Fin (n+1) → Fin 3,
    ∏ i, edgeMatrix (v i) (v (nextIndex i)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro v _
  change TagCount.wordWeight a b c v = traceWeight a b c (∏ i, edgeMatrix (v i) (v (nextIndex i)))
  rw [edge_product]
  by_cases hv : TagCount.Loopless v
  · rw [TagCount.wordWeight, if_pos hv, if_pos hv, traceWeight_monomial, one_mul]
    rw [← edgeFrequencies_apply v hv 0, ← edgeFrequencies_apply v hv 1,
      ← edgeFrequencies_apply v hv 2]
    rfl
  · simp [TagCount.wordWeight, hv, traceWeight_zero]

/-- The desk's actual tagged-trail count is the falling-factorial trace evaluation. -/
theorem rootedTrailCount_eq_traceWeight (a b c n : ℕ) :
    Set.ncard {p : (Fin (n+1) → Fin 3) × (Fin (n+1) → Fin (a+b+c)) |
      IsTrail a b c p.1 p.2} = traceWeight a b c (edgeMatrix^(n+1)).trace := by
  rw [TagCount.rootedTrailCount_eq_sum_wordWeight, sum_wordWeight_eq_traceWeight]

theorem cycleCount_eq_traceWeight (a b c : ℕ) :
    cycleCount a b c = ∑ n ∈ Finset.Icc 2 (a+b+c),
      traceWeight a b c (edgeMatrix^n).trace / (2*n) := by
  unfold cycleCount
  apply Finset.sum_congr rfl
  intro n hn
  cases n with
  | zero => simp at hn
  | succ n => rw [rootedTrailCount_eq_traceWeight]

end A263104.VertexWords

end

/- TraceDerivative.lean -/
section

namespace A263104.TraceDerivative

open MvPolynomial A263104.VertexWords

abbrev PN := MvPolynomial ℕ ℕ
abbrev PQ := MvPolynomial ℕ ℚ
abbrev MN := Matrix (Fin 3) (Fin 3) PN

noncomputable def toRat : PN →+* PQ := MvPolynomial.map (Nat.castRingHom ℚ)

/-- Degree `n` in the walk series F = sum tr(M^n)/(2n). The constant term is zero. -/
noncomputable def traceComponent (n : ℕ) : PQ :=
  C ((2 * (n : ℚ))⁻¹) * toRat (edgeMatrix ^ n).trace

private noncomputable def dm (k : ℕ) (A : MN) : MN := A.map (pderiv k)

private theorem dm_mul (k : ℕ) (A B : MN) : dm k (A*B) = dm k A * B + A * dm k B := by
  ext i j
  simp [dm, Matrix.mul_apply, Matrix.map_apply, Finset.sum_add_distrib,
    mul_comm, add_comm]

private theorem pderiv_trace (k : ℕ) (A : MN) : pderiv k A.trace = (dm k A).trace := by
  simp [Matrix.trace, Matrix.diag, dm, Matrix.map_apply]

/-- Marking any one of the `n+1` factors gives the same contribution to the trace. -/
private theorem mark_cyclic (k : ℕ) (A : MN) (n m : ℕ) :
    ((dm k (A^(n+1))) * A^m).trace = (n+1) • ((dm k A) * A^(n+m)).trace := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ A (n+1), dm_mul, add_mul, Matrix.trace_add,
      Matrix.mul_assoc, ← pow_succ', ih, Matrix.trace_mul_cycle,
      ← pow_add, Matrix.trace_mul_comm (A ^ (m + (n + 1)))]
    rw [show m+(n+1)=n+1+m by omega, show n+(m+1)=n+1+m by omega]
    simp only [succ_nsmul]

private noncomputable def marked (k n : ℕ) : PN := (dm k edgeMatrix * edgeMatrix^n).trace

theorem trace_mark (k n : ℕ) :
    pderiv k (edgeMatrix^(n+1)).trace = (n+1) • marked k n := by
  rw [pderiv_trace]
  simpa [marked] using mark_cyclic k edgeMatrix n 0

/-- A homogeneous derivative of F after cancelling its rooted-walk multiplicity. -/
theorem pderiv_component (k n : ℕ) : pderiv k (traceComponent (n+1)) =
    C (1/2 : ℚ) * toRat (marked k n) := by
  rw [traceComponent, pderiv_C_mul]
  change _ * pderiv k (MvPolynomial.map (Nat.castRingHom ℚ) _) = _
  rw [pderiv_map, trace_mark, map_nsmul, nsmul_eq_mul]
  change C _ * (C ((n+1:ℕ) : ℚ) * _) = _
  rw [← mul_assoc, ← C_mul]
  congr 2
  push_cast
  field_simp

private theorem marked_recurrence (k n : ℕ) : marked k (n+3) =
    squareSum * marked k (n+1) + twiceTriangle * marked k n := by
  unfold marked
  rw [pow_add, edgeMatrix_cube, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, pow_succ]
  rfl

noncomputable def difference (n : ℕ) : PQ :=
  pderiv 2 (traceComponent (n+1)) - pderiv 1 (traceComponent (n+1))

/-- The homogeneous recurrence with denominator 1 − (x²+y²+z²) − 2xyz. -/
theorem difference_recurrence (n : ℕ) : difference (n+3) =
    toRat squareSum * difference (n+1) + toRat twiceTriangle * difference n := by
  simp only [difference, pderiv_component, marked_recurrence, map_mul, map_add]
  ring

private theorem marked_initial :
    marked 1 0 = 0 ∧ marked 2 0 = 0 ∧
    marked 1 1 = 2 * X 1 ∧ marked 2 1 = 2 * X 2 ∧
    marked 1 2 = 2 * X 2 * X 3 ∧ marked 2 2 = 2 * X 1 * X 3 := by
  constructor <;> repeat' apply And.intro
  all_goals
    norm_num [marked, dm, Matrix.trace, Matrix.diag, finThree_distinct.1,
      finThree_distinct.2.1, finThree_distinct.2.2.1, finThree_distinct.2.2.2,
      Matrix.mul_apply, Matrix.map_apply, edgeMatrix, Fin.sum_univ_three, pow_two, pderiv_X]
    <;> ring

/-- The numerator has no constant term. -/
@[simp] theorem difference_zero : difference 0 = 0 := by
  simp [difference, pderiv_component, marked_initial.1, marked_initial.2.1]

private theorem half_two : C (σ := ℕ) ((2 : ℚ)⁻¹) * 2 = 1 := by
  change C (σ := ℕ) ((2 : ℚ)⁻¹) * C 2 = C 1
  rw [← C_mul]
  norm_num

/-- The linear numerator term is `y − x`. -/
@[simp] theorem difference_one : difference 1 = X 2 - X 1 := by
  simp [difference, pderiv_component, marked_initial.2.2.1, marked_initial.2.2.2.1,
    toRat]
  linear_combination (X 2 - X 1) * half_two

/-- The quadratic numerator term is `−z(y−x)`. -/
@[simp] theorem difference_two : difference 2 = -(X 2 - X 1) * X 3 := by
  simp [difference, pderiv_component, marked_initial.2.2.2.2.1, marked_initial.2.2.2.2.2,
    toRat]
  linear_combination (X 1 - X 2) * X 3 * half_two

/-- A bookkeeping variable records total homogeneous degree without substituting 1 in a series. -/
noncomputable def differenceSeries : PowerSeries PQ := PowerSeries.mk difference

/-- The differential identity after homogeneous scaling of `x,y,z` by a single variable.
The right side is `(y-x)t(1-zt)` and the denominator is `1 - S t² - T t³`. -/
theorem differential_identity :
    (1 - PowerSeries.C (toRat squareSum) * PowerSeries.X^2 -
      PowerSeries.C (toRat twiceTriangle) * PowerSeries.X^3) * differenceSeries =
    PowerSeries.C ((X 2 - X 1) : PQ) * PowerSeries.X -
      PowerSeries.C (((X 2 - X 1) : PQ) * X 3) * PowerSeries.X^2 := by
  have shifted (a : PQ) (k : ℕ) :
      PowerSeries.C a * PowerSeries.X^k * differenceSeries =
      PowerSeries.C a * (differenceSeries * PowerSeries.X^k) := by ring
  apply PowerSeries.ext
  intro n
  rw [sub_mul, sub_mul, one_mul, shifted, shifted]
  simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    differenceSeries, PowerSeries.coeff_mk]
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp
    ring
  · simp [difference_recurrence]

/-- Read the coefficient with multi-index `d` in its own total homogeneous degree. -/
noncomputable def diagonal (s : PowerSeries PQ) : MvPowerSeries ℕ ℚ :=
  fun d => MvPolynomial.coeff d (PowerSeries.coeff d.degree s)

@[simp] theorem coeff_diagonal (d : ℕ →₀ ℕ) (s : PowerSeries PQ) :
    MvPowerSeries.coeff d (diagonal s) = MvPolynomial.coeff d (PowerSeries.coeff d.degree s) := rfl

private theorem diagonal_monomial (d : ℕ →₀ ℕ) (a : ℚ) (s : PowerSeries PQ) :
    diagonal (PowerSeries.C (monomial d a) * (s * PowerSeries.X ^ d.degree)) =
      MvPowerSeries.monomial d a * diagonal s := by
  classical
  apply MvPowerSeries.ext
  intro m
  rw [coeff_diagonal, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    MvPolynomial.coeff_monomial_mul', MvPowerSeries.coeff_monomial_mul]
  by_cases hm : d ≤ m
  · obtain ⟨e, rfl⟩ := exists_add_of_le hm
    simp [map_add, hm]
  · simp [hm]

noncomputable def homogeneousLift : PQ →+* PowerSeries PQ :=
  MvPolynomial.eval₂Hom (PowerSeries.C.comp MvPolynomial.C)
    (fun i => PowerSeries.C (X i) * PowerSeries.X)

private theorem diagonal_add (f g : PowerSeries PQ) : diagonal (f+g) = diagonal f + diagonal g := by
  apply MvPowerSeries.ext
  intro d
  simp [coeff_diagonal]

/-- Multiplication by a polynomial respects extraction along the total-degree diagonal
when each of its variables is given weight one. -/
theorem diagonal_mul_lift (p : PQ) (s : PowerSeries PQ) :
    diagonal (homogeneousLift p * s) = (p : MvPowerSeries ℕ ℚ) * diagonal s := by
  induction p using MvPolynomial.induction_on generalizing s with
  | C a =>
    rw [show homogeneousLift (C a) = PowerSeries.C (C a) by simp [homogeneousLift],
      MvPolynomial.coe_C]
    simpa only [map_zero, pow_zero, mul_one, ← MvPolynomial.C_apply,
      MvPowerSeries.monomial_zero_eq_C_apply] using diagonal_monomial 0 a s
  | add p q hp hq => simp [add_mul, diagonal_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, mul_assoc, hp, MvPolynomial.coe_mul, mul_assoc]
    congr 1
    have h := diagonal_monomial (Finsupp.single i 1) 1 s
    simpa [homogeneousLift, MvPolynomial.X, MvPowerSeries.X, mul_assoc, mul_comm, mul_left_comm] using h

/-- The formal series whose degree-n part is `tr(M^n)/(2n)`. -/
noncomputable def walkSeries : MvPowerSeries ℕ ℚ := diagonal (PowerSeries.mk traceComponent)

@[simp] theorem coeff_walkSeries (d : ℕ →₀ ℕ) :
    MvPowerSeries.coeff d walkSeries = MvPolynomial.coeff d (traceComponent d.degree) := by
  rw [walkSeries, coeff_diagonal, PowerSeries.coeff_mk]

theorem diagonal_differenceSeries : diagonal differenceSeries =
    MvPowerSeries.pderiv ℚ 2 walkSeries - MvPowerSeries.pderiv ℚ 1 walkSeries := by
  apply MvPowerSeries.ext
  intro d
  simp [differenceSeries, difference, MvPowerSeries.coeff_pderiv, MvPolynomial.coeff_pderiv]

private theorem diagonal_one : diagonal 1 = 1 := by
  classical
  apply MvPowerSeries.ext
  intro d
  by_cases h : d = 0
  · subst d; simp
  · simp [PowerSeries.coeff_one, MvPowerSeries.coeff_one, h, Finsupp.degree_eq_zero_iff]

private theorem diagonal_lift (p : PQ) : diagonal (homogeneousLift p) = ↑p := by
  simpa [diagonal_one] using diagonal_mul_lift p 1

/-- The exact unscaled rational differential equation on the three edge variables. -/
theorem walk_differential_identity :
    (((1 - toRat squareSum - toRat twiceTriangle : PQ) : MvPowerSeries ℕ ℚ)) *
        (MvPowerSeries.pderiv ℚ 2 walkSeries - MvPowerSeries.pderiv ℚ 1 walkSeries) =
      ((((X 2 - X 1) * (1 - X 3) : PQ) : MvPowerSeries ℕ ℚ)) := by
  rw [← diagonal_differenceSeries, ← diagonal_mul_lift, ← diagonal_lift]
  apply congrArg diagonal
  have two : (PowerSeries.C (2 : PQ) : PowerSeries PQ) = 2 := map_ofNat _ 2
  have den : homogeneousLift (1 - toRat squareSum - toRat twiceTriangle) =
      1 - PowerSeries.C (toRat squareSum) * PowerSeries.X^2 -
      PowerSeries.C (toRat twiceTriangle) * PowerSeries.X^3 := by
    simp [toRat, squareSum, twiceTriangle, homogeneousLift, two]
    ring
  have num : homogeneousLift ((X 2 - X 1) * (1 - X 3)) =
      PowerSeries.C ((X 2 - X 1) : PQ) * PowerSeries.X -
      PowerSeries.C (((X 2 - X 1) : PQ) * X 3) * PowerSeries.X^2 := by
    simp [homogeneousLift]
    ring
  rw [den, num]
  exact differential_identity

abbrev S := MvPowerSeries ℕ ℚ
noncomputable abbrev dx := MvPowerSeries.pderiv ℚ (1 : ℕ)
noncomputable abbrev dy := MvPowerSeries.pderiv ℚ (2 : ℕ)
noncomputable abbrev varX : S := MvPowerSeries.X 1
noncomputable abbrev varY : S := MvPowerSeries.X 2
noncomputable abbrev varZ : S := MvPowerSeries.X 3
noncomputable def P : S := 1 - (varX^2 + varY^2 + varZ^2) - 2 * varX * varY * varZ
noncomputable def N : S := (varY - varX) * (1-varZ)

theorem first_cleared : P * (dy walkSeries - dx walkSeries) = N := by
  have csub (a b : PQ) : ((a-b : PQ) : S) = (a : S) - (b : S) :=
    (MvPolynomial.coeToMvPowerSeries.ringHom : PQ →+* S).map_sub a b
  have ctwo : ((2 : PQ) : S) = 2 := map_ofNat (MvPolynomial.coeToMvPowerSeries.ringHom : PQ →+* S) 2
  simpa [P, N, varX, varY, varZ, toRat, squareSum, twiceTriangle, csub, ctwo]
    using walk_differential_identity

/-- Two different formal partial derivatives commute coefficient by coefficient. -/
theorem commute_partials (f : S) : dx (dy f) = dy (dx f) := by
  apply MvPowerSeries.ext
  intro d
  simp [dx, dy, MvPowerSeries.coeff_pderiv, add_assoc, add_comm, add_left_comm]
  ring

private theorem sum_partial_P : dx P + dy P = -2*(varX+varY)*(1+varZ) := by
  have d2 (i : ℕ) : (MvPowerSeries.pderiv ℚ i) (2 : S) = 0 :=
    (MvPowerSeries.pderiv ℚ i).map_natCast 2
  simp [P, dx, dy, varX, varY, varZ, Derivation.leibniz, Derivation.leibniz_pow,
    smul_eq_mul, d2]
  ring

private theorem sum_partial_N : dx N + dy N = 0 := by
  simp [N, dx, dy, varX, varY, varZ, Derivation.leibniz, smul_eq_mul]

/-- The second derivative comparison for the walk series F with denominators cleared. -/
theorem second_cleared : P^2 * (dy (dy walkSeries) - dx (dx walkSeries)) =
    2*(varY-varX)*(varX+varY)*(1-varZ^2) := by
  have h := congrArg (fun f : S => dx f + dy f) first_cleared
  change dx (P*_) + dy (P*_) = dx N + dy N at h
  rw [sum_partial_N] at h
  simp only [Derivation.leibniz, smul_eq_mul, map_sub, commute_partials] at h
  have w := first_cleared
  have u := sum_partial_P
  unfold N at w
  linear_combination P * h - P * (dy walkSeries-dx walkSeries) * u +
    2*(varX+varY)*(1+varZ) * w

/-- The second derivative comparison for G=E F when each of the first partials of E is E. -/
theorem weighted_second_cleared (E : S) (ex : dx E = E) (ey : dy E = E) :
    P^2 * (dy (dy (E*walkSeries)) - dx (dx (E*walkSeries))) =
      2*(varY-varX)*E*((1-varZ)*P + (varX+varY)*(1-varZ^2)) := by
  simp only [Derivation.leibniz, smul_eq_mul, map_add, ex, ey]
  have w := first_cleared
  unfold N at w
  linear_combination E * second_cleared + 2*E*P*w

theorem P_mul_inv : P * P⁻¹ = 1 :=
  MvPowerSeries.mul_inv_cancel _ (by simp [P, varX, varY, varZ])

/-- The first difference is the numerator multiplied by the formal inverse of P. -/
theorem first_rational : dy walkSeries - dx walkSeries = N * P⁻¹ := by
  calc
    _ = (P⁻¹*P)*(dy walkSeries-dx walkSeries) := by rw [mul_comm P⁻¹, P_mul_inv, one_mul]
    _ = _ := by rw [mul_assoc, first_cleared, mul_comm]

/-- The second-order gap numerator in the form directly used for width transfers. -/
theorem weighted_second_rational (E : S) (ex : dx E = E) (ey : dy E = E) :
    dy (dy (E*walkSeries)) - dx (dx (E*walkSeries)) =
      2*(varY-varX)*E*((1-varZ)*P⁻¹ + (varX+varY)*(1-varZ^2)*(P⁻¹)^2) := by
  let D := dy (dy (E*walkSeries)) - dx (dx (E*walkSeries))
  change D = _
  calc
    D = (P*P⁻¹)^2 * D := by rw [P_mul_inv]; ring
    _ = (P⁻¹)^2 * (P^2*D) := by ring
    _ = _ := by
      rw [show P^2*D = _ from weighted_second_cleared E ex ey]
      linear_combination (2*(varY-varX)*E*(1-varZ)*P⁻¹) * P_mul_inv

end A263104.TraceDerivative

end

/- WalkSecondMarked.lean -/
section

namespace A263104.Regrading

open TraceDerivative

private theorem denominator_eq_P : denominator = P := by
  unfold denominator P
  dsimp only [varX, varY, varZ]
  ring

private theorem mark_y_sub_x (f : Tri) :
    mark ((varY-varX)*f) = (v-v*u)*mark f := by
  rw [sub_mul, mark_sub, mark_y, mark_x]
  ring

private theorem mark_x_add_y (f : Tri) :
    mark ((varX+varY)*f) = (v*u+v)*mark f := by
  rw [add_mul, mark_add, mark_x, mark_y]
  ring

private theorem mark_one_sub_z (f : Tri) :
    mark ((1-varZ)*f) = (1-z)*mark f := by
  rw [sub_mul, one_mul, mark_sub, mark_z]
  ring

private theorem mark_one_sub_z_sq (f : Tri) :
    mark ((1-varZ^2)*f) = (1-z^2)*mark f := by
  rw [sub_mul, one_mul, pow_two, mul_assoc, mark_sub, mark_z, mark_z]
  ring

/-- Regrading sends the full second derivative to twice the marked rational series. -/
theorem mark_weighted_second (E : Tri) (ex : dx E = E) (ey : dy E = E)
    (hE : ∀ a b c : ℕ, MvPowerSeries.coeff (key a b c) E =
      1/((a.factorial:ℚ)*b.factorial*c.factorial)) :
    mark (dy (dy (E*walkSeries)) - dx (dx (E*walkSeries))) = 2*evenSpreadRational := by
  let D := dy (dy (E*walkSeries)) - dx (dx (E*walkSeries))
  let A := (varY-varX)*((1-varZ)*(denominator*E) + (varX+varY)*((1-varZ^2)*E))
  have hd : denominator*(denominator*D) = A+A := by
    dsimp only [A,D]
    rw [denominator_eq_P, ← mul_assoc, ← pow_two, weighted_second_cleared E ex ey]
    ring
  have h := congrArg mark hd
  dsimp only [A] at h
  simp only [mark_denominator, mark_add, mark_y_sub_x, mark_one_sub_z, mark_x_add_y,
    mark_one_sub_z_sq] at h
  have markedExp : mark E = finalistFullExp := by
    apply ext
    intro k a c
    rw [read_mark]
    change _ = PowerSeries.coeff c ((PowerSeries.coeff k finalistFullExp).coeff a)
    rw [finalistFullExp_read]
    split <;> simp [hE]
  rw [markedExp] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 finalistDenominatorCleared_ne_zero)
  change finalistDenominatorCleared^2 * mark D = finalistDenominatorCleared^2 * (2*evenSpreadRational)
  rw [pow_two, mul_assoc, h]
  rw [show finalistDenominatorCleared*finalistDenominatorCleared*(2*evenSpreadRational) =
      2*(finalistDenominatorCleared^2 * evenSpreadRational) by ring, evenSpreadRational_cleared]
  change _ = 2*((v-v*u)*finalistFullExp*((1-z)*finalistDenominatorCleared+(v*u+v)*(1-z^2)))
  ring

/-- The same coefficient statement for every pair of exponents, including both parity cases. -/
theorem coefficient_weighted_second (E : Tri) (ex : dx E = E) (ey : dy E = E)
    (hE : ∀ a b c : ℕ, MvPowerSeries.coeff (key a b c) E =
      1/((a.factorial:ℚ)*b.factorial*c.factorial)) (a b c : ℕ) :
    MvPowerSeries.coeff (key a b c) (dy (dy (E*walkSeries)) - dx (dx (E*walkSeries))) =
      2*PowerSeries.coeff c ((PowerSeries.coeff (a+b) evenSpreadRational).coeff a) := by
  have h := congrArg (fun f => read f (a+b) a c) (mark_weighted_second E ex ey hE)
  rw [read_mark, if_pos (by omega), show a+b-a=b by omega, two_mul, read_add] at h
  simpa only [read, two_mul] using h

end A263104.Regrading

end

/- TraceDegree.lean -/
section

namespace A263104.TraceDerivative

open MvPolynomial A263104.VertexWords

private theorem edge_homogeneous (i j : Fin 3) : (edgeMatrix i j).IsHomogeneous 1 := by
  unfold edgeMatrix
  split
  · exact isHomogeneous_zero ℕ ℕ 1
  · exact isHomogeneous_X ℕ _

private theorem pow_homogeneous (n : ℕ) (i j : Fin 3) :
    ((edgeMatrix^n) i j).IsHomogeneous n := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split
    · exact isHomogeneous_one ℕ ℕ
    · exact isHomogeneous_zero ℕ ℕ 0
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply IsHomogeneous.sum
    intro k _
    exact (ih i k).mul (edge_homogeneous k j)

theorem traceComponent_homogeneous (n : ℕ) : (traceComponent n).IsHomogeneous n := by
  have h : ((edgeMatrix^n).trace).IsHomogeneous n := by
    unfold Matrix.trace
    apply IsHomogeneous.sum
    intro i _
    exact pow_homogeneous n i i
  exact (h.map (Nat.castRingHom ℚ)).C_mul _

theorem coeff_traceComponent_vanish {n : ℕ} {d : ℕ →₀ ℕ} (h : d.degree ≠ n) :
    MvPolynomial.coeff d (traceComponent n) = 0 :=
  (traceComponent_homogeneous n).coeff_eq_zero h

end A263104.TraceDerivative

end

/- WalkTruncation.lean -/
section

namespace A263104.TraceDerivative

open A263104.VertexWords

@[simp] theorem traceComponent_zero : traceComponent 0 = 0 := by
  simp [traceComponent]

@[simp] theorem traceComponent_one : traceComponent 1 = 0 := by
  simp [traceComponent,trace_one]

private theorem coeff_truncation (N : ℕ) (d : ℕ →₀ ℕ) (h : d.degree ≤ N) :
    MvPowerSeries.coeff d walkSeries =
      MvPowerSeries.coeff d (∑ n ∈ Finset.Icc 2 N, (traceComponent n : MvPowerSeries ℕ ℚ)) := by
  classical
  simp only [coeff_walkSeries,map_sum,MvPolynomial.coeff_coe]
  by_cases hd : 2 ≤ d.degree
  · symm
    apply Finset.sum_eq_single_of_mem d.degree (Finset.mem_Icc.mpr ⟨hd,h⟩)
    intro n _ hn
    exact coeff_traceComponent_vanish (Ne.symm hn)
  · rw [Finset.sum_eq_zero]
    · rcases (show d.degree = 0 ∨ d.degree = 1 by omega) with e | e <;> simp [e]
    · intro n hn
      exact coeff_traceComponent_vanish (by obtain ⟨hn',_⟩ := Finset.mem_Icc.mp hn; omega)

theorem coeff_product_truncation (E : MvPowerSeries ℕ ℚ) (d : ℕ →₀ ℕ) :
    MvPowerSeries.coeff d (E*walkSeries) = ∑ n ∈ Finset.Icc 2 d.degree,
      MvPowerSeries.coeff d (E*(traceComponent n : MvPowerSeries ℕ ℚ)) := by
  classical
  rw [← map_sum,← Finset.mul_sum]
  simp only [MvPowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ hij
  apply congrArg (_ * ·)
  apply coeff_truncation
  have e : i+j = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  change j.degree ≤ d.degree
  rw [← e, map_add]
  omega

end A263104.TraceDerivative

end

/- TrailOrbit.lean -/
section

/-! Divisibility of the labelled, rooted and oriented trail count by twice the length. -/

namespace A263104.TrailOrbit

open OMA.S_oeis_a263104

private abbrev Index (n : ℕ) := ZMod (n + 2)
private abbrev Words (n a b c : ℕ) :=
  (Index n → Fin 3) × (Index n → Fin (a+b+c))

private def edge {n a b c : ℕ} (w : Words n a b c) (i : Index n) : ℕ × ℕ :=
  ((w.1 i).val + (w.1 (i+1)).val, (w.2 i).val)

private def Valid {n a b c : ℕ} (w : Words n a b c) : Prop :=
  (∀ i, w.1 i ≠ w.1 (i+1) ∧ (w.2 i).val < multiplicity a b c (w.1 i) (w.1 (i+1))) ∧
  Function.Injective (edge w)

private def next {n : ℕ} (i : Index n) : Index n := nextIndex i

private theorem next_add_one (n : ℕ) : (@next n) = (fun i : Index n => i + 1) := by
  funext i
  apply Fin.ext
  change (Fin.val (i : Fin (n+2)) + 1) % (n+2) =
    (Fin.val (i : Fin (n+2)) + (1 % (n+2))) % (n+2)
  rw [Nat.mod_eq_of_lt (by omega : 1 < n+2)]

private theorem valid_iff {n a b c : ℕ} (w : Words n a b c) :
    Valid w ↔ IsTrail a b c w.1 w.2 := by
  change Valid w ↔
    (∀ i : Index n, w.1 i ≠ w.1 (next i) ∧ (w.2 i).val < multiplicity a b c (w.1 i) (w.1 (next i))) ∧
      Function.Injective (fun i : Index n => ((w.1 i).val + (w.1 (next i)).val, (w.2 i).val))
  rw [next_add_one]
  rfl

private def transform {n a b c : ℕ} : DihedralGroup (n+2) → Words n a b c → Words n a b c
  | .r k, w => (fun i => w.1 (i+k), fun i => w.2 (i+k))
  | .sr k, w => (fun i => w.1 (k-i), fun i => w.2 (k-i-1))

private theorem edge_rotation {n a b c : ℕ} (k : Index n) (w : Words n a b c) (i : Index n) :
    edge (transform (.r k) w) i = edge w (i+k) := by
  simp [edge, transform, add_right_comm]

private theorem edge_reflection {n a b c : ℕ} (k : Index n) (w : Words n a b c) (i : Index n) :
    edge (transform (.sr k) w) i = edge w (k-i-1) := by
  have one : k - (i+1) = k-i-1 := by abel
  simp [edge, transform, one, Nat.add_comm]

private theorem multiplicity_symm (a b c : ℕ) (v u : Fin 3) :
    multiplicity a b c v u = multiplicity a b c u v := by
  unfold OMA.S_oeis_a263104.multiplicity
  rw [Nat.add_comm v.val u.val]

private theorem valid_transform {n a b c : ℕ} (g : DihedralGroup (n+2))
    {w : Words n a b c} (h : Valid w) : Valid (transform g w) := by
  obtain ⟨good, inj⟩ := h
  cases g with
  | r k =>
    constructor
    · intro i
      simpa [transform, add_right_comm] using good (i+k)
    · intro i j eq
      rw [edge_rotation, edge_rotation] at eq
      exact add_right_cancel (inj eq)
  | sr k =>
    constructor
    · intro i
      obtain ⟨ne, bound⟩ := good (k-i-1)
      have one : k - (i+1) = k-i-1 := by abel
      change w.1 (k-i) ≠ w.1 (k-(i+1)) ∧
        (w.2 (k-i-1)).val < multiplicity a b c (w.1 (k-i)) (w.1 (k-(i+1)))
      rw [one, multiplicity_symm]
      simp only [sub_add_cancel] at ne bound
      exact ⟨Ne.symm ne, bound⟩
    · intro i j eq
      rw [edge_reflection, edge_reflection] at eq
      exact sub_right_inj.mp (sub_left_inj.mp (inj eq))

private abbrev Trails (n a b c : ℕ) := {w : Words n a b c // Valid w}

private instance action (n a b c : ℕ) : MulAction (DihedralGroup (n+2)) (Trails n a b c) where
  smul g w := ⟨transform g w.val, valid_transform g w.property⟩
  one_smul w := by
    apply Subtype.ext
    change transform (.r 0) w.val = w.val
    simp only [transform, add_zero]
  mul_smul g h w := by
    apply Subtype.ext
    change transform (g*h) w.val = transform g (transform h w.val)
    cases g <;> cases h <;> apply Prod.ext <;> funext i <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, transform] <;> abel_nf

private theorem free {n a b c : ℕ} (g : DihedralGroup (n+2)) (w : Trails n a b c)
    (fixed : g • w = w) : g = 1 := by
  have eq : transform g w.val = w.val := congrArg Subtype.val fixed
  have seen (i : Index n) := congrArg (fun u : Words n a b c => edge u i) eq
  cases g with
  | r k =>
    have atZero := seen 0
    change edge (transform (.r k) w.val) 0 = edge w.val 0 at atZero
    rw [edge_rotation, zero_add] at atZero
    rw [w.property.2 atZero, DihedralGroup.r_zero]
  | sr k =>
    have atZero := seen 0
    change edge (transform (.sr k) w.val) 0 = edge w.val 0 at atZero
    rw [edge_reflection, sub_zero] at atZero
    have shift := sub_eq_zero.mp (w.property.2 atZero)
    have first := congrArg (fun u : Words n a b c => u.1 0) eq
    change w.val.1 (k-0) = w.val.1 0 at first
    rw [sub_zero, shift] at first
    have loopless := (w.property.1 0).1
    simp only [zero_add] at loopless
    exact (loopless first.symm).elim

private theorem card_dvd_of_free {G X : Type*} [Group G] [MulAction G X] [Finite G] [Finite X]
    (hf : ∀ (g : G) (x : X), g • x = x → g = 1) : Nat.card G ∣ Nat.card X := by
  classical
  let e : (Σ g : G, MulAction.fixedBy X g) ≃ X :=
    { toFun := fun z => z.2.val
      invFun := fun x => ⟨1, x, one_smul G x⟩
      left_inv := by
        rintro ⟨g, x, hx⟩
        obtain rfl := hf g x hx
        rfl
      right_inv := fun _ => rfl }
  have eq := Nat.card_congr (e.symm.trans (MulAction.sigmaFixedByEquivOrbitsProdGroup G X))
  rw [Nat.card_prod] at eq
  exact ⟨_, eq.trans (Nat.mul_comm _ _)⟩

/-- Each unrooted, unoriented labelled trail contributes exactly twice its
length to the numerator in the site's definition of cycleCount. -/
theorem two_mul_len_dvd_trail_count (a b c len : ℕ) (hlen : 2 ≤ len) :
    2 * len ∣ Set.ncard {trail : (Fin len → Fin 3) × (Fin len → Fin (a+b+c)) |
      IsTrail a b c trail.1 trail.2} := by
  obtain ⟨n, rfl⟩ : ∃ n, len = n+2 := ⟨len-2, by omega⟩
  let p : Set (Words n a b c) := {w | Valid w}
  have eq : p = {w : Words n a b c | IsTrail a b c w.1 w.2} := by
    ext w
    exact valid_iff w
  change 2*(n+2) ∣ Set.ncard ({w : Words n a b c | IsTrail a b c w.1 w.2})
  rw [← eq]
  change 2*(n+2) ∣ Nat.card (Trails n a b c)
  rw [← DihedralGroup.nat_card]
  exact card_dvd_of_free free

end A263104.TrailOrbit

end

/- CycleMoment.lean -/
section

namespace A263104.CycleMoment

open OMA.S_oeis_a263104 A263104.VertexWords A263104.TraceDerivative MvPolynomial

/-- Evaluation in the falling-factorial basis at the three available bundle sizes. -/
noncomputable def value (a b c : ℕ) (p : PQ) : ℚ :=
  (AddMonoidAlgebra.coeff p).sum (fun d q => q * a.descFactorial (d 1) * b.descFactorial (d 2) *
    c.descFactorial (d 3))

theorem value_monomial (a b c : ℕ) (u : ℕ →₀ ℕ) (q : ℚ) :
    value a b c (monomial u q) =
    q * a.descFactorial (u 1) * b.descFactorial (u 2) * c.descFactorial (u 3) := by
  unfold value
  apply MvPolynomial.sum_monomial_eq
  simp

theorem value_add (a b c : ℕ) (p q : PQ) :
    value a b c (p+q) = value a b c p + value a b c q := by
  unfold value
  rw [AddMonoidAlgebra.coeff_add]
  apply Finsupp.sum_add_index' <;> intros <;> simp [add_mul]

theorem value_zero (a b c : ℕ) : value a b c 0 = 0 := rfl

theorem value_sub (a b c : ℕ) (p q : PQ) :
    value a b c (p-q) = value a b c p - value a b c q := by
  apply eq_sub_of_add_eq
  rw [← value_add,sub_add_cancel]

theorem value_C_mul (a b c : ℕ) (s : ℚ) (p : PQ) :
    value a b c (C s*p) = s*value a b c p := by
  induction p using MvPolynomial.induction_on' with
  | monomial u q => simp [C_mul_monomial,value_monomial,mul_assoc]
  | add p q hp hq => rw [mul_add,value_add,hp,hq,value_add,mul_add]

theorem value_toRat (a b c : ℕ) (p : PN) :
    value a b c (toRat p) = (traceWeight a b c p : ℚ) := by
  induction p using MvPolynomial.induction_on' with
  | monomial u q => simp [toRat,map_monomial,value_monomial,traceWeight_monomial]
  | add p q hp hq => simp only [map_add,value_add,traceWeight_add,Nat.cast_add,hp,hq]

private theorem desc_shift (a k : ℕ) :
    (a+1).descFactorial k = a.descFactorial k + k*a.descFactorial (k-1) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.succ_descFactorial_succ,Nat.descFactorial_succ]
    simp only [Nat.add_sub_cancel]
    by_cases h : k ≤ a
    · have s : a+1 = (a-k)+(k+1) := by omega
      rw [s,add_mul]
    · have zero : a.descFactorial k = 0 := Nat.descFactorial_of_lt (by omega)
      simp [zero]

theorem value_succ_left (a b c : ℕ) (p : PQ) :
    value (a+1) b c p = value a b c p + value a b c (pderiv 1 p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial u q =>
    rw [pderiv_monomial,value_monomial,value_monomial,value_monomial,desc_shift]
    simp [Finsupp.tsub_apply]
    ring
  | add p q hp hq => rw [map_add,value_add,hp,hq,value_add,value_add]; ring

theorem value_succ_middle (a b c : ℕ) (p : PQ) :
    value a (b+1) c p = value a b c p + value a b c (pderiv 2 p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial u q =>
    rw [pderiv_monomial,value_monomial,value_monomial,value_monomial,desc_shift]
    simp [Finsupp.tsub_apply]
    ring
  | add p q hp hq => rw [map_add,value_add,hp,hq,value_add,value_add]; ring

theorem rational_cycleCount (a b c : ℕ) :
    (cycleCount a b c : ℚ) = ∑ n ∈ Finset.Icc 2 (a+b+c), value a b c (traceComponent n) := by
  rw [cycleCount_eq_traceWeight,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have h2 := (Finset.mem_Icc.mp hn).1
  have dvd : 2*n ∣ traceWeight a b c (edgeMatrix ^ n).trace := by
    cases n with
    | zero => omega
    | succ n =>
      rw [← rootedTrailCount_eq_traceWeight]
      exact A263104.TrailOrbit.two_mul_len_dvd_trail_count _ _ _ _ h2
  rw [Nat.cast_div dvd (by positivity : ((2*n : ℕ) : ℚ) ≠ 0),traceComponent,
    value_C_mul,value_toRat, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem cycle_difference (a b c : ℕ) :
    (cycleCount a (b+1) c : ℚ) - cycleCount (a+1) b c =
      ∑ n ∈ Finset.Icc 2 (a+b+c+1),
        value a b c (pderiv 2 (traceComponent n) - pderiv 1 (traceComponent n)) := by
  rw [rational_cycleCount, rational_cycleCount, show a+(b+1)+c=a+b+c+1 by omega,
    show a+1+b+c=a+b+c+1 by omega, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [value_sub, value_succ_middle, value_succ_left]
  ring

end A263104.CycleMoment

end

/- MomentExp.lean -/
section

/-! The labelled edge moments as coefficients after multiplication by exp(x+y+z). -/

namespace A263104.MomentExp

open A263104.CycleMoment A263104.TraceDerivative MvPolynomial

/-- The three edge counts have exponent positions 1, 2 and 3. -/
noncomputable def key (a b c : ℕ) : ℕ →₀ ℕ :=
  Finsupp.single 1 a + Finsupp.single 2 b + Finsupp.single 3 c

@[simp] theorem key_one (a b c : ℕ) : key a b c 1 = a := by simp [key]
@[simp] theorem key_two (a b c : ℕ) : key a b c 2 = b := by simp [key]
@[simp] theorem key_three (a b c : ℕ) : key a b c 3 = c := by simp [key]

noncomputable def keepExponent : (ℕ →₀ ℕ) →+ (ℕ →₀ ℕ) where
  toFun d := key (d 1) (d 2) (d 3)
  map_zero' := by simp [key]
  map_add' d e := by simp [key, Finsupp.single_add]; abel

@[simp] private theorem keep_key (a b c : ℕ) : keepExponent (key a b c) = key a b c := by
  change key _ _ _ = _
  simp

private theorem keep_single {i : ℕ} (hi : i=1 ∨ i=2 ∨ i=3) (k : ℕ) :
    keepExponent (Finsupp.single i k) = Finsupp.single i k := by
  rcases hi with rfl | rfl | rfl <;> simp [keepExponent,key]

/-- All other indeterminates are evaluated at one, just as the moment formula
ignores their exponents. -/
noncomputable def projectPoly : PQ →+* PQ := AddMonoidAlgebra.mapDomainRingHom ℚ keepExponent

@[simp] theorem project_monomial (d : ℕ →₀ ℕ) (q : ℚ) :
    projectPoly (monomial d q) = monomial (keepExponent d) q := by
  exact AddMonoidAlgebra.mapDomain_single

@[simp] theorem project_C (q : ℚ) : projectPoly (C q) = C q := by
  exact (project_monomial 0 q).trans (by rw [map_zero]; exact (MvPolynomial.C_apply).symm)

theorem project_X {i : ℕ} (hi : i=1 ∨ i=2 ∨ i=3) : projectPoly (X i) = X i := by
  rw [X, project_monomial, keep_single hi]

private theorem key_le {i j k a b c : ℕ} :
    key i j k ≤ key a b c ↔ i≤a ∧ j≤b ∧ k≤c := by
  constructor
  · intro h
    exact ⟨by simpa using h 1, by simpa using h 2, by simpa using h 3⟩
  · rintro ⟨hi,hj,hk⟩ s
    by_cases a1 : s=1 <;> by_cases a2 : s=2 <;> by_cases a3 : s=3 <;>
      simp_all [key]

private theorem key_sub (a b c i j k : ℕ) :
    key a b c - key i j k = key (a-i) (b-j) (c-k) := by
  ext s
  by_cases a1 : s=1 <;> by_cases a2 : s=2 <;> by_cases a3 : s=3 <;>
    simp_all [key,Finsupp.tsub_apply]

/-- The product of the three coordinate exponential series, specified by
its coefficients. Every coefficient involving another variable vanishes. -/
noncomputable def expThree : MvPowerSeries ℕ ℚ := fun d =>
  if keepExponent d = d then 1 / ((d 1).factorial * (d 2).factorial * (d 3).factorial : ℚ) else 0

@[simp] theorem coeff_expThree (a b c : ℕ) : MvPowerSeries.coeff (key a b c) expThree =
    1 / (a.factorial * b.factorial * c.factorial : ℚ) := by
  change (if keepExponent _ = _ then _ else _) = _
  simp

theorem pderiv_expThree {i : ℕ} (hi : i=1 ∨ i=2 ∨ i=3) :
    MvPowerSeries.pderiv ℚ i expThree = expThree := by
  apply MvPowerSeries.ext
  intro d
  rw [MvPowerSeries.coeff_pderiv]
  change (if keepExponent _ = _ then _ else _) * _ = (if keepExponent _ = _ then _ else _)
  simp only [map_add, keep_single hi, add_left_inj]
  split
  · rcases hi with rfl | rfl | rfl <;>
      simp [Nat.factorial_succ] <;> field_simp
  · simp

private theorem factorial_ratio {n k : ℕ} (h : k≤n) :
    (n.descFactorial k : ℚ) / n.factorial = 1 / (n-k).factorial := by
  have h' : ((n-k).factorial : ℚ) * n.descFactorial k = n.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial h
  have a : ((n-k).factorial : ℚ) ≠ 0 := by positivity
  have b : (n.factorial : ℚ) ≠ 0 := by positivity
  apply (div_eq_div_iff b a).2
  simpa [mul_comm] using h'

/-- The normalized falling-factorial moment is the exact exponential
convolution for every polynomial, including polynomials in extra variables. -/
theorem normalized_value (a b c : ℕ) (p : PQ) :
    value a b c p / (a.factorial * b.factorial * c.factorial : ℚ) =
      MvPowerSeries.coeff (key a b c) (expThree * (projectPoly p : MvPowerSeries ℕ ℚ)) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [value_add, map_add, coe_add, mul_add, add_div, hp, hq]
  | monomial d q =>
    simp only [value_monomial, project_monomial, coe_monomial, MvPowerSeries.coeff_mul_monomial]
    change _ = if key (d 1) (d 2) (d 3) ≤ key a b c then _ else 0
    simp only [key_le]
    by_cases h : d 1≤a ∧ d 2≤b ∧ d 3≤c
    · rw [if_pos h]
      change _ = MvPowerSeries.coeff (key a b c-key (d 1) (d 2) (d 3)) expThree * q
      rw [key_sub, coeff_expThree]
      calc
        _ = q * ((a.descFactorial (d 1):ℚ)/a.factorial) *
          ((b.descFactorial (d 2):ℚ)/b.factorial) * ((c.descFactorial (d 3):ℚ)/c.factorial) := by ring
        _ = _ := by rw [factorial_ratio h.1, factorial_ratio h.2.1, factorial_ratio h.2.2]; ring
    · rw [if_neg h]
      by_cases hx : a < d 1
      · simp [Nat.descFactorial_of_lt hx]
      by_cases hy : b < d 2
      · simp [Nat.descFactorial_of_lt hy]
      have hz : c < d 3 := by omega
      simp [Nat.descFactorial_of_lt hz]


private theorem project_toRat_entry (i j : Fin 3) :
    projectPoly (toRat (A263104.VertexWords.edgeMatrix i j)) =
    toRat (A263104.VertexWords.edgeMatrix i j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [A263104.VertexWords.edgeMatrix, toRat, project_X]

/-- Only edge variables 1, 2 and 3 occur in any matrix-trace component. -/
@[simp] theorem project_traceComponent (n : ℕ) :
    projectPoly (traceComponent n) = traceComponent n := by
  have entries (m : ℕ) (i j : Fin 3) :
      projectPoly (toRat ((A263104.VertexWords.edgeMatrix^m) i j)) =
      toRat ((A263104.VertexWords.edgeMatrix^m) i j) := by
    induction m generalizing i j with
    | zero =>
      simp only [pow_zero, Matrix.one_apply]
      split <;> simp
    | succ m ih => simp only [pow_succ, Matrix.mul_apply, map_sum, map_mul, ih, project_toRat_entry]
  simp only [traceComponent, Matrix.trace, Matrix.diag_apply, map_mul, project_C, map_sum, entries]

theorem normalized_traceComponent (a b c n : ℕ) :
    value a b c (traceComponent n) / (a.factorial * b.factorial * c.factorial : ℚ) =
    MvPowerSeries.coeff (key a b c) (expThree * (traceComponent n : MvPowerSeries ℕ ℚ)) := by
  simpa using normalized_value a b c (traceComponent n)

private theorem keep_sub (d e : ℕ →₀ ℕ) :
    keepExponent (d-e) = keepExponent d - keepExponent e := by
  exact (key_sub (d 1) (d 2) (d 3) (e 1) (e 2) (e 3)).symm

theorem project_pderiv (p : PQ) {i : ℕ} (hi : i=1 ∨ i=2 ∨ i=3) :
    projectPoly (pderiv i p) = pderiv i (projectPoly p) := by
  induction p using MvPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add,ha,hb]
  | monomial d q =>
    have val : keepExponent d i = d i := by
      rcases hi with rfl | rfl | rfl <;> simp [keepExponent]
    rw [pderiv_monomial, project_monomial, project_monomial, pderiv_monomial, keep_sub,
      keep_single hi, val]

@[simp] theorem project_difference (n : ℕ) : projectPoly (difference n) = difference n := by
  simp only [difference, map_sub, project_pderiv _ (by decide : 2=1 ∨ 2=2 ∨ 2=3),
    project_pderiv _ (by decide : 1=1 ∨ 1=2 ∨ 1=3), project_traceComponent]

/-- The normalized graph count as a finite sum of actual trace convolutions. -/
theorem normalized_cycleCount_sum (a b c : ℕ) :
    (OMA.S_oeis_a263104.cycleCount a b c : ℚ) / (a.factorial*b.factorial*c.factorial:ℚ) =
      ∑ n ∈ Finset.Icc 2 (a+b+c), MvPowerSeries.coeff (key a b c)
        (expThree * (traceComponent n : MvPowerSeries ℕ ℚ)) := by
  rw [rational_cycleCount, Finset.sum_div]
  exact Finset.sum_congr rfl (fun n _ => normalized_traceComponent a b c n)

/-- The same convolution for the site's one-step balancing difference. -/
theorem normalized_difference_sum (a b c : ℕ) :
    ((OMA.S_oeis_a263104.cycleCount a (b+1) c : ℚ) - OMA.S_oeis_a263104.cycleCount (a+1) b c) /
      (a.factorial*b.factorial*c.factorial:ℚ) =
      ∑ n ∈ Finset.Icc 2 (a+b+c+1), MvPowerSeries.coeff (key a b c)
        (expThree * ((pderiv 2 (traceComponent n) - pderiv 1 (traceComponent n) : PQ) :
          MvPowerSeries ℕ ℚ)) := by
  rw [cycle_difference, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  rw [normalized_value, map_sub, project_pderiv _ (by decide : 2=1 ∨ 2=2 ∨ 2=3),
    project_pderiv _ (by decide : 1=1 ∨ 1=2 ∨ 1=3), project_traceComponent]

end A263104.MomentExp

end

/- WalkFinalist.lean -/
section

namespace A263104

open TraceDerivative

private theorem weighted_walk_equation (E : Regrading.Tri) :
    Regrading.denominator * (E*(dy walkSeries-dx walkSeries)) = Regrading.numerator*E := by
  have den : Regrading.denominator = P := by
    unfold Regrading.denominator P
    dsimp only [varX,varY,varZ]
    ring
  rw [den,mul_left_comm,first_cleared,mul_comm]
  rfl

/-- The exponential times the actual walk derivative, at every pair of exponents. -/
theorem coefficient_of_weighted_walk_general (E : Regrading.Tri)
    (hE : ∀ a b c : ℕ, MvPowerSeries.coeff (Regrading.key a b c) E =
      1/((a.factorial : ℚ)*b.factorial*c.factorial)) (a b c : ℕ) :
    MvPowerSeries.coeff (Regrading.key a (b+1) c) (E*(dy walkSeries-dx walkSeries)) =
      PowerSeries.coeff c ((PowerSeries.coeff (a+b) finalistRational).coeff a) :=
  Regrading.coefficient_of_marked_derivative E _ hE (weighted_walk_equation E) a b c

/-- The even-degree slice used at spread two. -/
theorem coefficient_of_weighted_walk_derivative (E : Regrading.Tri)
    (hE : ∀ a b c : ℕ, MvPowerSeries.coeff (Regrading.key a b c) E =
      1/((a.factorial : ℚ)*b.factorial*c.factorial)) (n c : ℕ) :
    MvPowerSeries.coeff (Regrading.key n (n+1) c) (E*(dy walkSeries-dx walkSeries)) =
      PowerSeries.coeff c ((finalistSlice n).coeff n) :=
  Regrading.coefficient_of_differential_equation E _ hE (weighted_walk_equation E) n c

/-- The odd-degree slice used at spread three. -/
theorem coefficient_of_weighted_walk_spreadThree (E : Regrading.Tri)
    (hE : ∀ a b c : ℕ, MvPowerSeries.coeff (Regrading.key a b c) E =
      1/((a.factorial : ℚ)*b.factorial*c.factorial)) (n c : ℕ) :
    MvPowerSeries.coeff (Regrading.key n (n+2) c) (E*(dy walkSeries-dx walkSeries)) =
      PowerSeries.coeff c ((PowerSeries.coeff (2*n+1) finalistRational).coeff n) := by
  simpa only [show n + (n+1)=2*n+1 by omega] using
    coefficient_of_weighted_walk_general E hE n (n+1) c

end A263104

end

/- Balancing.lean -/
section

namespace A263104

abbrev Layout := Nat × Nat × Nat

def preferred (k : Nat) : Layout :=
  let q := k / 3
  if k % 3 = 0 then (q - 1, q, q + 1)
  else if k % 3 = 1 then (q, q, q + 1)
  else (q, q + 1, q + 1)

def runnerUpAmongNarrowLayouts (k : Nat) : Layout :=
  let q := k / 3
  if k % 3 = 0 then (q, q, q)
  else if k % 3 = 1 then (q - 1, q + 1, q + 1)
  else (q, q, q + 2)

def eligible (k : Nat) (v : Layout) : Prop :=
  0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧ v.1 + v.2.1 + v.2.2 = k

private theorem preferredEligible {k : Nat} (hk : 22 ≤ k) :
    eligible k (preferred k) := by
  unfold preferred
  dsimp only
  split
  · simp only [eligible]
    omega
  · split <;> simp only [eligible] <;> omega

theorem narrowLayouts {a b c k : Nat} (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hsum : a + b + c = k) (width : c ≤ a + 2) :
    (a, b, c) = preferred k ∨ (a, b, c) = runnerUpAmongNarrowLayouts k := by
  unfold preferred runnerUpAmongNarrowLayouts
  dsimp only
  by_cases h0 : k % 3 = 0
  · simp only [if_pos h0, Prod.mk.injEq]
    omega
  · by_cases h1 : k % 3 = 1
    · simp only [if_neg h0, if_pos h1, Prod.mk.injEq]
      omega
    · have h2 : k % 3 = 2 := by omega
      simp only [if_neg h0, if_neg h1, Prod.mk.injEq]
      have gap : b = a ∨ b = a+1 ∨ b = a+2 := by omega
      rcases gap with h | h | h <;> omega

/-- Conditional reduction. A cost on labeled layouts may be compared at an unsorted
    intermediate triple. For the cycle count this is valid by relabeling the towns. -/
theorem forcedLayout (cost : Layout → Nat) {a b c k : Nat} (hk : 22 ≤ k)
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hsum : a + b + c = k)
    (minimum : ∀ v, eligible k v → cost (a,b,c) ≤ cost v)
    (transfer : a + 3 ≤ c → cost (a+2,b,c-2) < cost (a,b,c))
    (finalComparison : cost (preferred k) < cost (runnerUpAmongNarrowLayouts k)) :
    (a,b,c) = preferred k := by
  have width : c ≤ a + 2 := by
    by_cases wide : a + 3 ≤ c
    · have ok : eligible k (a+2,b,c-2) := by simp only [eligible]; omega
      exact False.elim ((Nat.not_lt_of_ge (minimum _ ok)) (transfer wide))
    · omega
  rcases narrowLayouts ha hab hbc hsum width with winner | other
  · exact winner
  · have h := minimum _ (preferredEligible hk)
    rw [other] at h
    omega

end A263104

end

/- DeskReduction.lean -/
section

/-! Conditional reduction against the pending statement at PR 123171,
commit 46001481ad429232a0b3301d8c0dc4af99939803. -/

namespace A263104

open OMA.S_oeis_a263104

private noncomputable abbrev count (v : Layout) := cycleCount v.1 v.2.1 v.2.2

def BaseComparison : Prop :=
  ∀ a b c, IsArrangement 21 a b c → (a,b,c) ≠ (5,8,8) →
    cycleCount 5 8 8 < cycleCount a b c

def NarrowComparison : Prop := ∀ k, 22 ≤ k →
  count (preferred k) < count (runnerUpAmongNarrowLayouts k)

def WidthBound : Prop := ∀ k a b c, 22 ≤ k → IsOptimal k a b c → c ≤ a+2

private theorem minimumExists {k : Nat} (hk : 21 ≤ k) :
    ∃ a b c, IsOptimal k a b c := by
  classical
  let P (n : Nat) := ∃ a b c, IsArrangement k a b c ∧ cycleCount a b c = n
  have witness : ∃ n, P n := by
    refine ⟨_, 1, 1, k-2, ?_, rfl⟩
    unfold IsArrangement
    omega
  obtain ⟨a,b,c,arr,hval⟩ := Nat.find_spec witness
  refine ⟨a,b,c,arr,?_⟩
  intro x y z xyz
  rw [hval]
  exact Nat.find_min' witness ⟨x,y,z,xyz,rfl⟩

private theorem preferredSorted {k : Nat} (hk : 22 ≤ k) :
    IsArrangement k (preferred k).1 (preferred k).2.1 (preferred k).2.2 := by
  unfold preferred
  dsimp only
  split
  · simp only [IsArrangement]; omega
  · split <;> simp only [IsArrangement] <;> omega

private theorem coordinates {k : Nat} (hk : 22 ≤ k) :
    preferred k = (predicted (3*k), predicted (3*k+1), predicted (3*k+2)) := by
  unfold preferred predicted
  dsimp only
  split
  · simp only [Prod.mk.injEq]; omega
  · split <;> simp only [Prod.mk.injEq] <;> omega

theorem deskReduction (base : BaseComparison) (narrow : NarrowComparison)
    (width : WidthBound) : type_of% @OMA.S_oeis_a263104.main := by
  intro k hk
  obtain ⟨a,b,c,opt⟩ := minimumExists hk
  by_cases first : k = 21
  · subst k
    have arr : IsArrangement 21 5 8 8 := by unfold IsArrangement; decide
    have unique : ∀ x y z, IsOptimal 21 x y z → (x,y,z) = (5,8,8) := by
      intro x y z best
      by_contra ne
      exact (Nat.not_lt_of_ge (best.2 _ _ _ arr)) (base _ _ _ best.1 ne)
    have eq := unique _ _ _ opt
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    refine ⟨(5,8,8),opt,?_,?_,?_,unique⟩ <;> decide
  · have hk' : 22 ≤ k := by omega
    have unique : ∀ x y z, IsOptimal k x y z → (x,y,z) = preferred k := by
      intro x y z best
      obtain ⟨hx,hxy,hyz,hsum⟩ := best.1
      rcases narrowLayouts hx hxy hyz hsum (width _ _ _ _ hk' best) with winner | other
      · exact winner
      · have le : count (x,y,z) ≤ count (preferred k) := best.2 _ _ _ (preferredSorted hk')
        rw [other] at le
        exact False.elim ((Nat.not_lt_of_ge le) (narrow _ hk'))
    have hc := coordinates hk'
    have eq := unique _ _ _ opt
    refine ⟨(a,b,c),opt,?_,?_,?_,?_⟩
    · intro _; exact congrArg Prod.fst (eq.trans hc)
    · intro _; exact congrArg (fun v : Layout => v.2.1) (eq.trans hc)
    · intro _; exact congrArg (fun v : Layout => v.2.2) (eq.trans hc)
    · intro x y z h; exact (unique _ _ _ h).trans eq.symm

end A263104

end

/- CycleSymmetry.lean -/
section

namespace A263104

open OMA.S_oeis_a263104

private theorem relabelCount {a b c d e f : ℕ}
    (total : a+b+c = d+e+f) (p : Equiv.Perm (Fin 3))
    (weight : ∀ v w, v ≠ w → multiplicity d e f (p v) (p w) = multiplicity a b c v w)
    (colors : ∀ v w u t : Fin 3, v ≠ w → u ≠ t →
        ((p v).val + (p w).val = (p u).val + (p t).val ↔ v.val+w.val = u.val+t.val)) :
    cycleCount a b c = cycleCount d e f := by
  classical
  unfold cycleCount
  apply Finset.sum_congr (congrArg (Finset.Icc 2) total)
  intro len hlen
  congr 1
  let tagEquiv := finCongr total
  let input : ((Fin len → Fin 3) × (Fin len → Fin (a+b+c))) ≃
      ((Fin len → Fin 3) × (Fin len → Fin (d+e+f))) :=
    ((Equiv.refl (Fin len)).arrowCongr p).prodCongr
      ((Equiv.refl (Fin len)).arrowCongr tagEquiv)
  apply Set.ncard_congr'
  apply input.subtypeEquiv
  rintro ⟨v,tags⟩
  change IsTrail a b c v tags ↔ IsTrail d e f (fun i => p (v i))
    (fun i => tagEquiv (tags i))
  have hval (i : Fin len) : (tagEquiv (tags i)).val = (tags i).val := rfl
  constructor
  · rintro ⟨h,inj⟩
    constructor
    · intro i
      exact ⟨p.injective.ne (h i).1, (hval i) ▸ (weight _ _ (h i).1) ▸ (h i).2⟩
    · intro i j hij
      have pieces := Prod.ext_iff.mp hij
      apply inj
      exact Prod.ext ((colors _ _ _ _ (h i).1 (h j).1).mp pieces.1)
        pieces.2
  · rintro ⟨h,inj⟩
    have ne (i : Fin len) : v i ≠ v (nextIndex i) := fun he => (h i).1 (congrArg p he)
    constructor
    · intro i
      exact ⟨ne i, (weight _ _ (ne i)) ▸ (h i).2⟩
    · intro i j hij
      have pieces := Prod.ext_iff.mp hij
      apply inj
      exact Prod.ext ((colors _ _ _ _ (ne i) (ne j)).mpr pieces.1)
        pieces.2

/-- Interchanging towns 1 and 2 interchanges the first two bundles of roads. -/
theorem cycleCount_swap12 (a b c : ℕ) : cycleCount a b c = cycleCount b a c := by
  apply relabelCount (by omega) (Equiv.swap (1 : Fin 3) 2)
  · intro v w hv
    fin_cases v <;> fin_cases w <;> first | exact (hv rfl).elim | rfl
  · decide

/-- Interchanging towns 0 and 1 interchanges the last two bundles of roads. -/
theorem cycleCount_swap23 (a b c : ℕ) : cycleCount a b c = cycleCount a c b := by
  apply relabelCount (by omega) (Equiv.swap (0 : Fin 3) 1)
  · intro v w hv
    fin_cases v <;> fin_cases w <;> first | exact (hv rfl).elim | rfl
  · decide

end A263104

end

/- FinalistReduction.lean -/
section

namespace A263104

open OMA.S_oeis_a263104

/-- The sign of the spread-two comparison, in terms of the parity of the fixed class. -/
def SpreadTwoParity : Prop := ∀ n c : ℕ, 1 ≤ n →
  if (n + c) % 2 = 0 then
    cycleCount (n+1) (n+1) c < cycleCount n (n+2) c
  else
    cycleCount n (n+2) c < cycleCount (n+1) (n+1) c

/-- Three possible residues of the total specialize the spread-two comparison to the
two narrow layouts in the official reduction. Swaps are the only symmetry used. -/
private theorem narrowComparison_of_parity_and_swaps (parity : SpreadTwoParity)
    (swapFirst : ∀ a b c, cycleCount a b c = cycleCount b a c)
    (swapLast : ∀ a b c, cycleCount a b c = cycleCount a c b) : NarrowComparison := by
  intro k hk
  let q := k / 3
  have hq : 7 ≤ q := by dsimp [q]; omega
  have hs : q - 1 + 1 = q := by omega
  have ht : q - 1 + 2 = q + 1 := by omega
  change cycleCount (preferred k).1 (preferred k).2.1 (preferred k).2.2 <
    cycleCount (runnerUpAmongNarrowLayouts k).1 (runnerUpAmongNarrowLayouts k).2.1
      (runnerUpAmongNarrowLayouts k).2.2
  by_cases h0 : k % 3 = 0
  · simp only [preferred, runnerUpAmongNarrowLayouts, h0, if_true]
    change cycleCount (q-1) q (q+1) < cycleCount q q q
    have h := parity (q-1) q (by omega)
    have odd : (q-1+q) % 2 ≠ 0 := by omega
    rw [if_neg odd, hs, ht] at h
    exact (swapLast (q-1) q (q+1)) ▸ h
  · by_cases h1 : k % 3 = 1
    · simp only [preferred, runnerUpAmongNarrowLayouts, h1, if_true]
      change cycleCount q q (q+1) < cycleCount (q-1) (q+1) (q+1)
      have h := parity (q-1) (q+1) (by omega)
      have even : (q-1+(q+1)) % 2 = 0 := by omega
      simpa only [if_pos even, hs, ht] using h
    · simp only [preferred, runnerUpAmongNarrowLayouts, h0, h1, if_false]
      change cycleCount q (q+1) (q+1) < cycleCount q q (q+2)
      have h := parity q q (by omega)
      have even : (q+q) % 2 = 0 := by omega
      rw [if_pos even] at h
      calc
        cycleCount q (q+1) (q+1) = cycleCount (q+1) q (q+1) := swapFirst _ _ _
        _ = cycleCount (q+1) (q+1) q := swapLast _ _ _
        _ < cycleCount q (q+2) q := h
        _ = cycleCount q q (q+2) := swapLast _ _ _

/-- The official cycle count already satisfies both required swaps by vertex relabeling. -/
theorem narrowComparison_of_spreadTwoParity (parity : SpreadTwoParity) : NarrowComparison :=
  narrowComparison_of_parity_and_swaps parity cycleCount_swap12 cycleCount_swap23

/-- Only the third coordinate at 21 edges belongs to the published index range. -/
theorem thresholdCoordinates :
    3 * 21 < 65 ∧ 3 * 21 + 1 < 65 ∧ 3 * 21 + 2 = 65 ∧ predicted 65 = 8 ∧
      preferred 22 = (7,7,8) ∧ runnerUpAmongNarrowLayouts 22 = (6,8,8) := by decide


/-- The normalized factorial majorant for the terms other than the leading term
in the published spread-two comparison. Index zero denotes the first error term. -/
def parityErrorWeight (m : ℕ) : ℚ := 3^m / ((2*m+2).factorial : ℚ)

theorem four_mul_parityErrorWeight_succ_le (m : ℕ) :
    4 * parityErrorWeight (m+1) ≤ parityErrorWeight m := by
  have nonnegative : 0 ≤ parityErrorWeight (m+1) := by
    unfold parityErrorWeight
    positivity
  have ratio : parityErrorWeight (m+1) * ((2*(m:ℚ)+3)*(2*m+4)) =
      3 * parityErrorWeight m := by
    unfold parityErrorWeight
    rw [show 2*(m+1)+2 = ((2*m+2)+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      pow_succ]
    push_cast
    field_simp
    ring
  have denom : 12 ≤ (2*(m:ℚ)+3)*(2*m+4) := by
    have hm : (0:ℚ) ≤ m := by positivity
    nlinarith [sq_nonneg (m:ℚ)]
  linarith [mul_le_mul_of_nonneg_left denom nonnegative]

theorem sum_parityErrorWeight_le (N : ℕ) :
    ∑ m ∈ Finset.range N, parityErrorWeight m ≤ 2/3 := by
  have budget (n : ℕ) : (∑ m ∈ Finset.range n, parityErrorWeight m) +
      (4/3)*parityErrorWeight n ≤ 2/3 := by
    induction n with
    | zero => norm_num [parityErrorWeight]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [four_mul_parityErrorWeight_succ_le n]
  have nonnegative : 0 ≤ parityErrorWeight N := by unfold parityErrorWeight; positivity
  linarith [budget N]

/-- Multiplying a fixed triangle-term group by its predicted sign, a bound on
every remaining term leaves at least one third of the leading contribution. -/
theorem parityGroupLowerBound (main : ℚ) (hmain : 0 ≤ main)
    (terms : ℕ → ℚ) (N : ℕ)
    (bound : ∀ m < N, |terms m| ≤ main * parityErrorWeight m) :
    main / 3 ≤ main + ∑ m ∈ Finset.range N, terms m := by
  have lower : -(main * ∑ m ∈ Finset.range N, parityErrorWeight m) ≤
      ∑ m ∈ Finset.range N, terms m := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun m hm => (abs_le.mp (bound m (Finset.mem_range.mp hm))).1
  linarith [mul_le_mul_of_nonneg_left (sum_parityErrorWeight_le N) hmain]

end A263104

end

/- FinalistSign.lean -/
section

namespace A263104

open OMA.S_oeis_a263104

noncomputable def finalistTerm (n c t m : ℕ) : ℚ :=
  (2:ℚ)^t / ((2*m).factorial : ℚ) * ((n-m).choose t : ℚ) *
    ParityCentral.d n t m * kernelCoeff (n-m) (c-t)

noncomputable def finalistSum (n c : ℕ) : ℚ :=
  ∑ t ∈ Finset.range (min n c + 1), ∑ m ∈ Finset.range (n-t+1), finalistTerm n c t m

private noncomputable def leading (n c t : ℕ) : ℚ :=
  (2:ℚ)^t * (n.choose t : ℚ) * ParityCentral.B (n-t) *
    (paritySign (c-t) * kernelCoeff n (c-t))

private theorem abs_sign (w : ℕ) : |paritySign w| = 1 := by
  unfold paritySign
  split <;> norm_num

private theorem sign_pow (n : ℕ) : paritySign n = (-1:ℚ)^n := by
  simp only [paritySign,neg_one_pow_eq_ite,Nat.even_iff]

private theorem sign_shift (n c t : ℕ) (hn : t ≤ n) (hc : t ≤ c) :
    paritySign (n+c) * (-1:ℚ)^(n-t) = paritySign (c-t) := by
  rw [← sign_pow]
  unfold paritySign
  split_ifs <;> norm_num <;> omega

private theorem abs_kernel (J w : ℕ) :
    |kernelCoeff J w| = paritySign w * kernelCoeff J w := by
  have h := signed_kernel_nonneg J w
  unfold paritySign at *
  split at * <;> simp_all

private theorem leading_nonneg (n c t : ℕ) : 0 ≤ leading n c t := by
  unfold leading ParityCentral.B
  exact mul_nonneg (by positivity) (signed_kernel_nonneg _ _)

private theorem leading_pos (n c t : ℕ) (ht : t ≤ n) (hc : c-t ≠ 1) :
    0 < leading n c t := by
  have hB : 0 < (n-t).choose ((n-t)/2) := Nat.choose_pos (by omega)
  have hC : 0 < n.choose t := Nat.choose_pos ht
  unfold leading ParityCentral.B
  exact mul_pos (by positivity) (signed_kernel_pos _ _ hc)

private theorem first_signed (n c t : ℕ) (hn : t ≤ n) (hc : t ≤ c) :
    paritySign (n+c) * finalistTerm n c t 0 = leading n c t := by
  simp only [finalistTerm, Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    Nat.sub_zero, ParityCentral.d_zero, leading]
  rw [← sign_shift n c t hn hc]
  ring

private theorem signed_error_bound (n c t m : ℕ) (hm : m < n-t) :
    |paritySign (n+c) * finalistTerm n c t (m+1)| ≤
      leading n c t * parityErrorWeight m := by
  obtain ⟨hd, hb⟩ := ParityCentral.d_bounds n t (m+1) (by omega) (by omega)
  have hc : ((n-(m+1)).choose t : ℚ) ≤ (n.choose t : ℚ) := by
    exact_mod_cast Nat.choose_le_choose t (Nat.sub_le ..)
  have hk : |kernelCoeff (n-(m+1)) (c-t)| ≤ |kernelCoeff n (c-t)| := by
    rw [abs_kernel,abs_kernel]
    exact signed_kernel_mono (Nat.sub_le ..) _
  have hp : 0 ≤ (2:ℚ)^t / ((2*(m+1)).factorial : ℚ) := by positivity
  simp only [Nat.succ_sub_one] at hb
  calc
    _ = (2:ℚ)^t / ((2*(m+1)).factorial : ℚ) * ((n-(m+1)).choose t : ℚ) *
          ParityCentral.d n t (m+1) * |kernelCoeff (n-(m+1)) (c-t)| := by
      simp only [abs_mul, abs_sign, one_mul, finalistTerm, abs_of_nonneg hp, abs_of_nonneg hd,
        abs_of_nonneg (Nat.cast_nonneg _ : (0:ℚ) ≤ (n-(m+1)).choose t)]
    _ ≤ (2:ℚ)^t / ((2*(m+1)).factorial : ℚ) * (n.choose t : ℚ) *
          (3^m * ParityCentral.B (n-t)) * |kernelCoeff n (c-t)| := by
      gcongr
      unfold ParityCentral.B
      positivity
    _ = _ := by
      rw [abs_kernel, leading, parityErrorWeight, show 2*(m+1)=2*m+2 by omega]
      ring

private theorem signed_group_lower (n c t : ℕ) (hn : t ≤ n) (hc : t ≤ c) :
    leading n c t / 3 ≤ paritySign (n+c) *
      ∑ m ∈ Finset.range (n-t+1), finalistTerm n c t m := by
  have low := parityGroupLowerBound (leading n c t) (leading_nonneg ..)
    (fun m => paritySign (n+c) * finalistTerm n c t (m+1)) (n-t)
    (fun m hm => signed_error_bound n c t m hm)
  rw [Finset.sum_range_succ', mul_add, Finset.mul_sum, first_signed n c t hn hc]
  linarith

/-- The full double sum has the strict parity sign at every n ≥ 1, including c=0,1. -/
theorem finalistSum_sign (n c : ℕ) (hn : 1 ≤ n) :
    0 < paritySign (n+c) * finalistSum n c := by
  unfold finalistSum
  rw [Finset.mul_sum]
  apply Finset.sum_pos'
  · intro t ht
    have ht' : t < min n c + 1 := Finset.mem_range.mp ht
    exact le_trans (div_nonneg (leading_nonneg ..) (by norm_num))
      (signed_group_lower n c t (by omega) (by omega))
  · let t := if c=1 then 1 else 0
    have htn : t ≤ n := by dsimp [t]; split <;> omega
    have htc : t ≤ c := by dsimp [t]; split <;> omega
    have hne : c-t ≠ 1 := by dsimp [t]; split <;> omega
    exact ⟨t,Finset.mem_range.mpr (by omega),lt_of_lt_of_le
      (div_pos (leading_pos n c t htn hne) (by norm_num)) (signed_group_lower n c t htn htc)⟩

/-- The actual marked rational generating function coefficient has the same strict sign. -/
theorem finalistSlice_sign (n c : ℕ) (hn : 1 ≤ n) :
    0 < paritySign (n+c) * PowerSeries.coeff c ((finalistSlice n).coeff n) := by
  rw [finalistSlice_coeff]
  exact finalistSum_sign n c hn

/-- Exact analytic bridge from the labeled trail count to the coefficient sum. -/
def FinalistCoefficientIdentity : Prop := ∀ n c : ℕ, 1 ≤ n →
    (cycleCount n (n+2) c : ℚ) - (cycleCount (n+1) (n+1) c : ℚ) =
    (n.factorial : ℚ) * (n+1).factorial * c.factorial * PowerSeries.coeff c ((finalistSlice n).coeff n)

theorem spreadTwoParity_of_coefficientIdentity (identity : FinalistCoefficientIdentity) :
    SpreadTwoParity := by
  intro n c hn
  have h := finalistSlice_sign n c hn
  have equality := identity n c hn
  have scale : (0:ℚ) < (n.factorial : ℚ) * (n+1).factorial * c.factorial := by positivity
  unfold paritySign at h
  split <;> rename_i hem
  · rw [if_pos hem,one_mul] at h
    have h' := mul_pos scale h
    rw [← equality] at h'
    exact_mod_cast (sub_pos.mp h')
  · rw [if_neg hem,neg_one_mul,neg_pos] at h
    have h' := mul_neg_of_pos_of_neg scale h
    rw [← equality] at h'
    exact_mod_cast (sub_neg.mp h')

end A263104

end

/- OfficialSeries.lean -/
section

namespace A263104.OfficialSeries

open OMA.S_oeis_a263104 A263104.TraceDerivative A263104.MomentExp

/-- The exponential generating function for the exact cycle count as defined in the desk statement. -/
noncomputable def G : MvPowerSeries ℕ ℚ := expThree*walkSeries

theorem coeff_G (a b c : ℕ) : MvPowerSeries.coeff (key a b c) G =
    (cycleCount a b c : ℚ) / (a.factorial*b.factorial*c.factorial:ℚ) := by
  rw [G, coeff_product_truncation, normalized_cycleCount_sum]
  simp [key,Finsupp.degree_single]

private theorem incrementX (a b c : ℕ) :
    key a b c + Finsupp.single 1 1 = key (a+1) b c := by
  simp [key, Finsupp.single_add]; abel

private theorem incrementY (a b c : ℕ) :
    key a b c + Finsupp.single 2 1 = key a (b+1) c := by
  simp [key, Finsupp.single_add]; abel

theorem coeff_dx (a b c : ℕ) : MvPowerSeries.coeff (key a b c) (dx G) =
    cycleCount (a+1) b c / (a.factorial*b.factorial*c.factorial : ℚ) := by
  rw [dx,MvPowerSeries.coeff_pderiv,incrementX,coeff_G,key_one,Nat.factorial_succ]
  push_cast
  field_simp

theorem coeff_dy (a b c : ℕ) : MvPowerSeries.coeff (key a b c) (dy G) =
    cycleCount a (b+1) c / (a.factorial*b.factorial*c.factorial : ℚ) := by
  rw [dy,MvPowerSeries.coeff_pderiv,incrementY,coeff_G,key_two,Nat.factorial_succ]
  push_cast
  field_simp

theorem coeff_first (a b c : ℕ) :
    MvPowerSeries.coeff (key a b c) (dy G-dx G) =
    ((cycleCount a (b+1) c : ℚ) - cycleCount (a+1) b c) /
    (a.factorial*b.factorial*c.factorial : ℚ) := by
  rw [map_sub,coeff_dy,coeff_dx,sub_div]

theorem coeff_second (a b c : ℕ) :
    MvPowerSeries.coeff (key a b c) (dy (dy G)-dx (dx G)) =
    ((cycleCount a (b+2) c : ℚ) - cycleCount (a+2) b c) /
    (a.factorial*b.factorial*c.factorial : ℚ) := by
  rw [map_sub,MvPowerSeries.coeff_pderiv (i:=2) (dy G),
    MvPowerSeries.coeff_pderiv (i:=1) (dx G),incrementX,incrementY,
    key_one,key_two,coeff_dy,coeff_dx,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  field_simp

theorem cleared : Regrading.denominator*(dy G-dx G) = Regrading.numerator*expThree := by
  have ex := pderiv_expThree (i:=1) (by simp)
  have ey := pderiv_expThree (i:=2) (by simp)
  have eq : dy G-dx G = expThree*(dy walkSeries-dx walkSeries) := by
    unfold G dx dy
    rw [Derivation.leibniz,Derivation.leibniz]
    simp only [smul_eq_mul,ex,ey]
    ring
  rw [eq]
  have den : Regrading.denominator = P := by
    unfold Regrading.denominator P
    dsimp only [varX,varY,varZ]
    ring
  rw [den,mul_left_comm,first_cleared,mul_comm]
  rfl

theorem official_finalist_identity : FinalistCoefficientIdentity := by
  intro n c _
  have calcSeries := Regrading.coefficient_of_differential_equation expThree (dy G-dx G)
    coeff_expThree cleared n c
  change MvPowerSeries.coeff (key n (n+1) c) _ = _ at calcSeries
  rw [coeff_first] at calcSeries
  have hp : (n.factorial * (n+1).factorial * c.factorial : ℚ) ≠ 0 := by positivity
  rw [div_eq_iff hp] at calcSeries
  rw [mul_comm] at calcSeries
  exact calcSeries

theorem narrow : NarrowComparison :=
  narrowComparison_of_spreadTwoParity (spreadTwoParity_of_coefficientIdentity official_finalist_identity)

end A263104.OfficialSeries

end

/- OfficialSecondTransfer.lean -/
section

namespace A263104.OfficialSeries

open OMA.S_oeis_a263104 TraceDerivative MomentExp

/-- Exact coefficient of the marked second derivative, with the desk's official count. -/
theorem marked_second_difference (a b c : ℕ) :
    ((cycleCount a (b+2) c : ℚ) - cycleCount (a+2) b c) /
      (a.factorial*b.factorial*c.factorial : ℚ) =
      2*PowerSeries.coeff c ((PowerSeries.coeff (a+b) evenSpreadRational).coeff a) := by
  exact (coeff_second a b c).symm.trans (Regrading.coefficient_weighted_second
    expThree (pderiv_expThree (by simp)) (pderiv_expThree (by simp)) coeff_expThree a b c)

/-- Positivity of the marked coefficient is equivalent to the strict two-road transfer. -/
theorem transfer_iff_second_pos (a b c : ℕ) :
    cycleCount (a+2) b c < cycleCount a (b+2) c ↔
      0 < PowerSeries.coeff c ((PowerSeries.coeff (a+b) evenSpreadRational).coeff a) := by
  have h := marked_second_difference a b c
  have hf : (0:ℚ) < a.factorial*b.factorial*c.factorial := by positivity
  have hx : 0 < ((cycleCount a (b+2) c : ℚ) - cycleCount (a+2) b c) /
      (a.factorial*b.factorial*c.factorial : ℚ) ↔
      cycleCount (a+2) b c < cycleCount a (b+2) c := by
    rw [div_pos_iff_of_pos_right hf, sub_pos]
    exact_mod_cast Iff.rfl
  rw [← hx, h, mul_pos_iff_of_pos_left (by norm_num : (0:ℚ)<2)]

/-- Every pair of road classes differing by an even number of at least four
admits a strict two-road transfer, for any third class. -/
theorem even_transfer (n j c : ℕ) :
    cycleCount (n+2) (n+2*j+2) c < cycleCount n (n+2*j+4) c := by
  change cycleCount (n+2) (n+2*j+2) c < cycleCount n ((n+2*j+2)+2) c
  apply (transfer_iff_second_pos _ _ _).2
  rw [show n+(n+2*j+2) = 2*(n+j)+2 by omega]
  exact evenSpreadRational_pos (n+j) n c (by omega)

/-- Form directly usable for the sorted-layout width reduction. -/
theorem even_width_transfer (a b c : ℕ) (hgap : a+4 ≤ c) (heven : (c-a)%2=0) :
    cycleCount (a+2) b (c-2) < cycleCount a b c := by
  let j := (c-a-4)/2
  have hj : c = a+2*j+4 := by dsimp [j]; omega
  have hc : c-2 = a+2*j+2 := by omega
  calc
    cycleCount (a+2) b (c-2) = cycleCount (a+2) (a+2*j+2) b := by
      rw [hc, cycleCount_swap23]
    _ < cycleCount a (a+2*j+4) b := even_transfer a j b
    _ = cycleCount a b c := by rw [← hj, cycleCount_swap23]

end A263104.OfficialSeries

end

/- OddSecondMarked.lean -/
section

namespace A263104

open Finset Polynomial

private noncomputable abbrev markedExp : PowerSeries FinalistPoly :=
  PowerSeries.rescale (1+X) (PowerSeries.exp FinalistPoly)

private theorem markedExp_coeff (k : ℕ) :
    PowerSeries.coeff k markedExp = (1+X)^k * C (PowerSeries.C (1/(k.factorial:ℚ))) := by
  rw [markedExp, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  rfl

/-- A shift and multiplication by 1+u record the extra x+y in the second summand. -/
private noncomputable abbrev shiftedExp : PowerSeries FinalistPoly :=
  PowerSeries.X * (PowerSeries.C (1+X) * markedExp)

private theorem shiftedExp_coeff (k : ℕ) :
    PowerSeries.coeff k shiftedExp = (1+X)^k * C (PowerSeries.C ((k:ℚ)/k.factorial)) := by
  cases k with
  | zero => simp [shiftedExp]
  | succ k =>
    rw [shiftedExp, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, markedExp_coeff,
      pow_succ']
    have fac : (1/(k.factorial:ℚ)) = ((k+1:ℕ):ℚ)/((k+1).factorial:ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      have h : (((k+1):ℕ):ℚ) ≠ 0 := by positivity
      have hf : (k.factorial:ℚ) ≠ 0 := by positivity
      field_simp
    rw [fac]
    ring

private noncomputable def oddSecondSlice (s : ℕ) : FinalistPoly :=
  (1-X)* ∑ m ∈ range (s+1),
    (1+X)^(2*m) * (2*X*C PowerSeries.X+(1+X^2))^(s-m) *
      C (PowerSeries.C (1/((2*m).factorial:ℚ))*OddTransfer.weight m (s-m))

private theorem oddSecondSlice_eq (s : ℕ) :
    PowerSeries.coeff (2*s+1) evenSpreadRational = oddSecondSlice s := by
  let D : PowerSeries ℚ := (1-PowerSeries.X^2)⁻¹
  let A : FinalistPoly := (1-X)*C ((1-PowerSeries.X)*PowerSeries.exp ℚ*D)
  let B : FinalistPoly := (1-X)*C (PowerSeries.exp ℚ*D)
  have repr : evenSpreadRational = PowerSeries.X *
      (PowerSeries.C A * (markedExp*finalistGeomInv) +
       PowerSeries.C B * (shiftedExp*finalistGeomInv*finalistGeomInv)) := by
    dsimp only [evenSpreadRational, shiftedExp, markedExp, A, B, D]
    simp only [map_mul]
    ring
  rw [repr, PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul]
  have h1 := finalistGeom_coeff markedExp s 0 (by decide)
  have h2 := finalistGeomSq_coeff shiftedExp s 0 (by decide)
  simp only [Nat.add_zero] at h1 h2
  rw [h1,h2,oddSecondSlice, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply sum_congr rfl
  intro m _
  rw [markedExp_coeff, shiftedExp_coeff]
  simp only [A,B,D,OddTransfer.weight,TransferKernel.beta,finalistRatio,map_mul,map_sub,
    map_add,map_one,map_pow,map_natCast,map_ofNat,mul_pow,div_eq_mul_inv,
    Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat, pow_succ _ (s-m)]
  ring

private noncomputable def secondPiece (m j t : ℕ) : FinalistPoly :=
  (OddTransfer.poly m (j-t)).map PowerSeries.C * X^t *
    C (PowerSeries.C ((2:ℚ)^t/(2*m).factorial*j.choose t) *
      (OddTransfer.weight m j * PowerSeries.X^t))

private theorem second_expand (s : ℕ) :
    oddSecondSlice s = ∑ m ∈ range (s+1), ∑ t ∈ range (s-m+1), secondPiece m (s-m) t := by
  unfold oddSecondSlice
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro m _
  rw [add_pow (2*X*C PowerSeries.X : FinalistPoly) (1+X^2), Finset.mul_sum,
    Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  simp only [secondPiece, OddTransfer.poly, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_add, Polynomial.map_pow,
    div_eq_mul_inv, map_one, map_mul, map_pow, map_natCast, map_ofNat, mul_pow]
  ring

private theorem second_piece_coeff (n b c m t : ℕ) :
    PowerSeries.coeff c ((secondPiece m (n+b-m) t).coeff n) = OddTransfer.term n b c m t := by
  rw [secondPiece, OddTransfer.term, coeff_mul_C, coeff_mul_X_pow']
  by_cases hn : t ≤ n
  · rw [if_pos hn, coeff_map, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mul_X_pow']
    by_cases hc : t ≤ c
    · rw [if_pos hc, if_pos ⟨hn,hc⟩]
      ring
    · simp [hc]
  · simp [hn]

/-- Exact odd-degree coefficient of half the second-derivative difference. The
triangle index t is outermost, so neighboring exponential terms m can be grouped. -/
theorem odd_second_coeff (n b c : ℕ) :
    PowerSeries.coeff c ((PowerSeries.coeff (2*(n+b)+1) evenSpreadRational).coeff n) =
      ∑ t ∈ range (min n c+1), ∑ m ∈ range (n+b-t+1), OddTransfer.term n b c m t := by
  rw [oddSecondSlice_eq, second_expand]
  simp only [finsetSum_coeff, map_sum, second_piece_coeff]
  have h := finalistSum_swap_triangle (n+b) (min n c) (OddTransfer.term n b c)
  have hh : min (n+b) (min n c) = min n c := by omega
  rw [hh] at h
  rw [← h]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro t _
  by_cases ht : t ≤ min n c
  · rw [if_pos ht]
  · simp [ht,OddTransfer.term,show ¬(t≤n ∧ t≤c) by omega]

end A263104

namespace A263104.OfficialSeries

open OMA.S_oeis_a263104 Finset

/-- The split sum in the odd-spread inequality has exactly the sign of the
two-road transfer for the desk's official count. -/
theorem odd_transfer_iff (n b c : ℕ) :
    cycleCount (n+2) c (n+2*b+1) < cycleCount n c (n+2*b+3) ↔
      0 < ∑ t ∈ range (min n c+1), ∑ m ∈ range (n+b-t+1), OddTransfer.term n b c m t := by
  rw [cycleCount_swap23 (n+2) c (n+2*b+1), cycleCount_swap23 n c (n+2*b+3)]
  change cycleCount (n+2) (n+2*b+1) c < cycleCount n ((n+2*b+1)+2) c ↔ _
  rw [transfer_iff_second_pos, show n+(n+2*b+1)=2*(n+b)+1 by omega, odd_second_coeff]

end A263104.OfficialSeries

end

/- TraceTerms.lean -/
section

namespace A263104.TraceTerms

open A263104.VertexWords

abbrev Powers := ℕ × ℕ × ℕ
abbrev Terms := List (Powers × ℕ)
abbrev Poly := MvPolynomial ℕ ℕ

noncomputable def mon (e : Powers) : Poly :=
  MvPolynomial.X 1 ^ e.1 * MvPolynomial.X 2 ^ e.2.1 * MvPolynomial.X 3 ^ e.2.2

noncomputable def realize : Terms → Poly
  | [] => 0
  | (e,m) :: xs => m • mon e + realize xs

/-- Sparse addition coalesces equal power triples before the next trace step. -/
def bump (e : Powers) (m : ℕ) : Terms → Terms
  | [] => [(e,m)]
  | (f,n) :: xs => if e = f then (f,m+n) :: xs else (f,n) :: bump e m xs

def compress : Terms → Terms
  | [] => []
  | (e,m) :: xs => bump e m (compress xs)

def shift (d : Powers) (m : ℕ) (xs : Terms) : Terms :=
  xs.map (fun (e,n) => ((d.1+e.1,d.2.1+e.2.1,d.2.2+e.2.2),m*n))

private theorem realize_bump (e : Powers) (m : ℕ) (xs : Terms) :
    realize (bump e m xs) = m • mon e + realize xs := by
  induction xs with
  | nil => simp [bump,realize]
  | cons t xs ih =>
    rcases t with ⟨f,n⟩
    by_cases h : e=f
    · subst f
      simp [bump,realize,add_smul,add_assoc]
    · simp [bump,realize,h,ih,add_left_comm]

private theorem realize_compress (xs : Terms) : realize (compress xs) = realize xs := by
  induction xs with
  | nil => rfl
  | cons t xs ih => rcases t with ⟨e,m⟩; rw [compress,realize_bump,ih,realize]

private theorem realize_append (xs ys : Terms) :
    realize (xs++ys) = realize xs + realize ys := by
  induction xs with
  | nil => simp [realize]
  | cons t xs ih => rcases t with ⟨e,m⟩; simp [realize,ih,add_assoc]

private theorem realize_shift (d : Powers) (m : ℕ) (xs : Terms) :
    realize (shift d m xs) = (m • mon d) * realize xs := by
  induction xs with
  | nil => simp [realize,shift]
  | cons t xs ih =>
    rcases t with ⟨e,n⟩
    change (m*n) • mon (d.1+e.1,d.2.1+e.2.1,d.2.2+e.2.2) + realize (shift d m xs)
        = (m • mon d) * (n • mon e + realize xs)
    rw [ih,mul_add]
    simp only [mon,pow_add,nsmul_eq_mul,Nat.cast_mul]
    ring

def advance (t0 t1 : Terms) : Terms :=
  compress (shift (2,0,0) 1 t1 ++ shift (0,2,0) 1 t1 ++ shift (0,0,2) 1 t1 ++
     shift (1,1,1) 2 t0)

private theorem realize_advance (p q : Terms) :
    realize (advance p q) = squareSum * realize q + twiceTriangle * realize p := by
  simp only [advance,realize_compress,realize_append,realize_shift,mon,squareSum,twiceTriangle,
    pow_zero,pow_one,one_mul,mul_one,one_smul,two_nsmul]
  ring

/-- Consecutive trace polynomials, from the characteristic identity of the
    weighted adjacency matrix. The stored lists have natural coefficients. -/
def layers : ℕ → Terms × Terms × Terms
 | 0 => ([((0,0,0),3)], [], [((2,0,0),2),((0,2,0),2),((0,0,2),2)])
 | n+1 => let t := layers n; (t.2.1,t.2.2,advance t.1 t.2.1)

private theorem zero_traces :
    realize (layers 0).1 = (edgeMatrix^0).trace ∧
    realize (layers 0).2.1 = (edgeMatrix^1).trace ∧
    realize (layers 0).2.2 = (edgeMatrix^2).trace := by
  constructor
  · simp [layers,realize,mon,Matrix.trace]
  constructor
  · simp [layers,realize,Matrix.trace,edgeMatrix]
  · change 2 • mon (2,0,0) + (2 • mon (0,2,0) + (2 • mon (0,0,2) + 0)) = _
    erw [pow_two, Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diag_apply]
    simp +decide only [mon,edgeMatrix, if_true, if_false]
    norm_num; ring

theorem layers_correct (n : ℕ) :
    realize (layers n).1 = (edgeMatrix^n).trace ∧
    realize (layers n).2.1 = (edgeMatrix^(n+1)).trace ∧
    realize (layers n).2.2 = (edgeMatrix^(n+2)).trace := by
  induction n with
  | zero => exact zero_traces
  | succ n ih =>
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    change realize (advance (layers n).1 (layers n).2.1) = (edgeMatrix^(n+3)).trace
    rw [realize_advance,ih.1,ih.2.1,trace_recurrence]

end A263104.TraceTerms

end

/- Base21.lean -/
section

namespace A263104

open OMA.S_oeis_a263104 VertexWords TraceTerms

/-- Apply the three falling factorials to a sparse polynomial with positive coefficients. -/
def bundleSum (a b c : ℕ) : Terms → ℕ
  | [] => 0
  | ((i,j,k),m) :: xs =>
      m * a.descFactorial i * b.descFactorial j * c.descFactorial k + bundleSum a b c xs

private theorem traceWeight_realize (a b c : ℕ) (xs : Terms) :
    traceWeight a b c (realize xs) = bundleSum a b c xs := by
  induction xs with
  | nil => exact traceWeight_zero _ _ _
  | cons t xs ih =>
    rcases t with ⟨⟨i,j,k⟩,m⟩
    rw [realize,traceWeight_add,ih,bundleSum]
    congr 1
    simp only [mon,MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul,
      MvPolynomial.smul_monomial,traceWeight_monomial]
    simp

/-- Computable evaluator leaving the official divisor on each individual length. -/
def sparseCount (a b c : ℕ) : ℕ :=
  ∑ n ∈ Finset.Icc 2 (a+b+c), bundleSum a b c (layers n).1 / (2*n)

theorem cycleCount_eq_sparseCount (a b c : ℕ) : cycleCount a b c = sparseCount a b c := by
  rw [cycleCount_eq_traceWeight,sparseCount]
  apply Finset.sum_congr rfl
  intro n _
  rw [← (layers_correct n).1,traceWeight_realize]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sparseCount_588 : sparseCount 5 8 8 = 827065614194184 := by decide +kernel

/- The complete finite comparison uses only the kernel decision procedure.
    A sorted positive triple of total 21 has first coordinate at most 7 and
    second coordinate at most 10, and the last coordinate is determined. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem check_all_21 : ∀ x : Fin 8, ∀ y : Fin 11,
    let z := 21 - (x : ℕ) - (y : ℕ)
    0 < (x : ℕ) → (x : ℕ) ≤ (y : ℕ) → (y : ℕ) ≤ z →
      ((x : ℕ),(y : ℕ),z) ≠ (5,8,8) →
      827065614194184 < sparseCount x y z := by decide +kernel

theorem baseComparison : BaseComparison := by
  intro a b c arr ne
  obtain ⟨ha,hab,hbc,hsum⟩ := arr
  have hx : a < 8 := by omega
  have hy : b < 11 := by omega
  have hz : 21-a-b=c := by omega
  rw [cycleCount_eq_sparseCount, cycleCount_eq_sparseCount, sparseCount_588]
  have cert := check_all_21 ⟨a,hx⟩ ⟨b,hy⟩
  change 0 < a → a ≤ b → b ≤ 21-a-b → (a,b,21-a-b) ≠ (5,8,8) →
      827065614194184 < sparseCount a b (21-a-b) at cert
  rw [hz] at cert
  exact cert ha hab hbc ne

end A263104

end

/- GapThreeArithmetic.lean -/
section

namespace A263104.GapThree

/-- An interval endpoint in the finite subdivision of [0, 1/2]. -/
def lowerEnd (i : Fin 16) : ℚ := (i.val : ℚ) / 32
def upperEnd (i : Fin 16) : ℚ := (i.val + 1 : ℚ) / 32

def lowerBound (a b : ℚ) : ℚ :=
  (1-1/100)*(1+a/(2*(1+b)))*
  (a/(3*(1-2*a+1/100)) + (1-2*b)*(1+a-1/100)/(12*(b+1/100)*(b+2/100)))

def upperBound (b : ℚ) : ℚ := (11/9)*(1/3+3*b/8)

theorem certificate : ∀ i : Fin 16, upperBound (upperEnd i) <
    lowerBound (lowerEnd i) (upperEnd i) := by
  intro i
  fin_cases i <;> norm_num [lowerEnd, upperEnd, lowerBound, upperBound, Fin.val_zero, Fin.val_one]

theorem cover (x : ℚ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    ∃ i : Fin 16, lowerEnd i ≤ x ∧ x ≤ upperEnd i := by
  by_contra! fail
  have step (i : Fin 16) : lowerEnd i ≤ x → upperEnd i < x := fun h => fail i h
  have start : lowerEnd 0 ≤ x := by simpa [lowerEnd] using hx
  have link (i : Fin 15) : upperEnd i.castSucc = lowerEnd i.succ := by
    simp [upperEnd, lowerEnd]
  have allEnds (i : Fin 16) : upperEnd i < x := by
    induction i using Fin.induction with
    | zero => exact step 0 start
    | succ j ih => exact step j.succ ((link j) ▸ ih.le)
  have h := allEnds 15
  norm_num [upperEnd] at h
  linarith

/-- A uniform lower estimate for the assigned positive terms. Here x = r/n, v = 1/n. -/
def commonBound (x v : ℚ) : ℚ :=
  (1-v)*(1+x/(2*(1+x)))*
  (x/(3*(1-2*x+v)) + (1-2*x)*(1+x-v)/(12*(x+v)*(x+2*v)))

private theorem frac_mono {a b c d : ℚ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : 0 < c) (hcd : c ≤ d) : a/d ≤ b/c :=
  (div_le_div_of_nonneg_left ha hc hcd).trans (div_le_div_of_nonneg_right hab hc.le)

theorem commonBound_gt (x v : ℚ) (hx : 0 ≤ x) (hmax : x ≤ 1/2)
    (hv : 0 < v) (hvmax : v ≤ 1/100) : upperBound x < commonBound x v := by
  obtain ⟨i,ha,hb⟩ := cover x hx hmax
  let a := lowerEnd i
  let b := upperEnd i
  change a ≤ x at ha
  change x ≤ b at hb
  have ha0 : 0 ≤ a := by dsimp [a,lowerEnd]; positivity
  have hbmax : b ≤ 1/2 := by
    have hi : (i.val : ℚ) ≤ 15 := by exact_mod_cast (show i.val ≤ 15 by omega)
    dsimp [b,upperEnd]; linarith
  have hb0 : 0 ≤ b := hx.trans hb
  have denomX : 0 < 1-2*x+v := by linarith
  have fac1 : a/(2*(1+b)) ≤ x/(2*(1+x)) := by
    apply frac_mono ha0 ha <;> linarith
  have term1 : a/(3*(1-2*a+1/100)) ≤ x/(3*(1-2*x+v)) := by
    apply frac_mono ha0 ha <;> linarith
  have num2 : (1-2*b)*(1+a-1/100) ≤ (1-2*x)*(1+x-v) := by
    apply mul_le_mul <;> linarith
  have den2 : 12*(x+v)*(x+2*v) ≤ 12*(b+1/100)*(b+2/100) := by
    gcongr
    linarith
  have term2 : (1-2*b)*(1+a-1/100)/(12*(b+1/100)*(b+2/100)) ≤
      (1-2*x)*(1+x-v)/(12*(x+v)*(x+2*v)) := by
    apply frac_mono _ num2 (by positivity) den2
    apply mul_nonneg <;> linarith
  have u : upperBound x ≤ upperBound b := by unfold upperBound; linarith
  apply lt_of_le_of_lt u
  apply lt_of_lt_of_le (certificate i)
  change lowerBound a b ≤ commonBound x v
  unfold lowerBound commonBound
  have baseNonneg : 0 ≤ 1-2*b := by linarith
  have lowerDen : 0 < 1-2*a+1/100 := by linarith
  have lowerNum : 0 < 1+a-1/100 := by linarith
  apply mul_le_mul _ (add_le_add term1 term2) (by positivity) _
  · apply mul_le_mul (by linarith : (1:ℚ)-1/100 ≤ 1-v) (by linarith : 1+a/(2*(1+b)) ≤ 1+x/(2*(1+x)))
    · positivity
    · linarith
  · apply mul_nonneg (by linarith)
    positivity


def L3 (x v : ℚ) : ℚ :=
  (1-v)*(x/(3*(1-2*x+v))*(1+(x+v)/(2*(1+x-v))) +
  (1-2*x)*(1+x)/(12*(x+v)*(x+2*v))*(1+(x+2*v)/(2*(1+x))))

def L1 (x v : ℚ) : ℚ :=
  (1-v)*((x+v)/(3*(1-2*x+v))*(1+x/(2*(1+x-2*v))) +
  (1-2*x)*(1+x-v)/(12*x*(x+v))*(1+(x+v)/(2*(1+x-v))))

/-- The two normalized lower estimates each exceed the normalized negative group bound. -/
theorem wideThird_gt (x v : ℚ) (hx : 0 ≤ x) (hm : x ≤ 1/2)
    (hv : 0 < v) (hs : v ≤ 1/100) : upperBound x < L3 x v := by
  apply lt_of_lt_of_le (commonBound_gt x v hx hm hv hs)
  have h1 : 0 ≤ 1-2*x := by linarith
  have h2 : 0 < 1+x-v := by linarith
  have h3 : 0 < 1-2*x+v := by linarith
  have r : x/(2*(1+x)) ≤ (x+v)/(2*(1+x-v)) := by
    apply frac_mono hx <;> linarith
  have s : x/(2*(1+x)) ≤ (x+2*v)/(2*(1+x)) := by
    apply div_le_div_of_nonneg_right <;> linarith
  unfold L3 commonBound
  rw [mul_assoc, mul_add, mul_comm (1+x/(2*(1+x))) _, mul_comm (1+x/(2*(1+x))) _]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left (by linarith) h1

theorem shortThird_gt (x v : ℚ) (hx : 0 < x) (hm : x ≤ 1/2)
    (hv : 0 < v) (hs : v ≤ 1/100) : upperBound x < L1 x v := by
  apply lt_of_lt_of_le (commonBound_gt x v hx.le hm hv hs)
  have h1 : 0 ≤ 1-2*x := by linarith
  have h2 : 0 < 1+x-v := by linarith
  have h3 : 0 < 1+x-2*v := by linarith
  have h4 : 0 < 1-2*x+v := by linarith
  have r : x/(2*(1+x)) ≤ x/(2*(1+x-2*v)) := by
    apply frac_mono hx.le le_rfl <;> linarith
  have s : x/(2*(1+x)) ≤ (x+v)/(2*(1+x-v)) := by
    apply frac_mono hx.le <;> linarith
  unfold L1 commonBound
  rw [mul_assoc, mul_add, mul_comm (1+x/(2*(1+x))) _, mul_comm (1+x/(2*(1+x))) _]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply add_le_add
  · apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
    apply div_le_div_of_nonneg_right (by linarith) (by positivity)
  · apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
    apply frac_mono (by positivity) le_rfl (by positivity)
    gcongr <;> linarith


/-- At t = n-2r this is the unscaled assigned contribution for a third class of n+3. -/
def assigned3 (n r : ℚ) : ℚ :=
  (n-1)/(3*n)*r/(n-2*r+1)*(1+(r+1)/(2*(n+r-1))) +
  (n-1)/(12*n)*(n-2*r)*(n+r)/((r+1)*(r+2))*(1+(r+2)/(2*(n+r)))

/-- The same contribution when the third class has n+1 roads. -/
def assigned1 (n r : ℚ) : ℚ :=
  (n-1)/(3*n)*(r+1)/(n-2*r+1)*(1+r/(2*(n+r-2))) +
  (n-1)/(12*n)*(n-2*r)*(n+r-1)/(r*(r+1))*(1+(r+1)/(2*(n+r-1)))

private theorem scaledBounds {n r : ℚ} (hn : 100 ≤ n) (hr : 0 ≤ r) (hle : 2*r ≤ n) :
    0 ≤ r/n ∧ r/n ≤ 1/2 ∧ 0 < 1/n ∧ 1/n ≤ 1/100 := by
  have hn' : 0 < n := by linarith
  refine ⟨by positivity, (div_le_iff₀ hn').2 (by linarith), by positivity, ?_⟩
  apply (div_le_iff₀ hn').2; linarith

theorem assigned3_gt {n r : ℚ} (hn : 100 ≤ n) (hr : 0 ≤ r) (hle : 2*r ≤ n) :
    upperBound (r/n) < assigned3 n r := by
  obtain ⟨hx,hm,hv,hs⟩ := scaledBounds hn hr hle
  apply lt_of_lt_of_eq (wideThird_gt (r/n) (1/n) hx hm hv hs)
  unfold L3 assigned3
  have hn' : 0 < n := by linarith
  field_simp

theorem assigned1_gt {n r : ℚ} (hn : 100 ≤ n) (hr : 0 < r) (hle : 2*r ≤ n) :
    upperBound (r/n) < assigned1 n r := by
  obtain ⟨_,hm,hv,hs⟩ := scaledBounds hn hr.le hle
  have hn' : 0 < n := by linarith
  apply lt_of_lt_of_eq (shortThird_gt (r/n) (1/n) (by positivity) hm hv hs)
  unfold L1 assigned1
  field_simp

end A263104.GapThree

end

/- FiniteTransferCore.lean -/
section

namespace A263104.FiniteTransfer

open OMA.S_oeis_a263104 A263104.GapThree

/- The rational certificate in the general spread-three proof starts at 100.
   At the integer parameters between 19 and 99 the original two assigned-share
   expressions already suffice, without grouping them into intervals. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem assigned_check : ∀ n : Fin 100, ∀ r : Fin 50,
    19 ≤ (n : ℕ) → 2*(r : ℕ) ≤ n →
      upperBound ((r : ℕ) / (n : ℚ)) < assigned3 n r ∧
      (0 < (r : ℕ) → upperBound ((r : ℕ) / (n : ℚ)) < assigned1 n r) := by
  decide +kernel

theorem assigned3_of_nat {n r : ℕ} (hn : 19 ≤ n) (hr : 2*r ≤ n) :
    upperBound ((r : ℚ) / n) < assigned3 n r := by
  by_cases h : n < 100
  · exact (assigned_check ⟨n,h⟩ ⟨r,by omega⟩ hn hr).1
  · exact assigned3_gt (by exact_mod_cast (show 100 ≤ n by omega))
      (by positivity) (by exact_mod_cast hr)

theorem assigned1_of_nat {n r : ℕ} (hn : 19 ≤ n) (hr : 2*r ≤ n) (hp : 0 < r) :
    upperBound ((r : ℚ) / n) < assigned1 n r := by
  by_cases h : n < 100
  · exact (assigned_check ⟨n,h⟩ ⟨r,by omega⟩ hn hr).2 hp
  · exact assigned1_gt (by exact_mod_cast (show 100 ≤ n by omega))
      (by exact_mod_cast hp) (by exact_mod_cast hr)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem five_check : ∀ n : Fin 6, ∀ b : Fin 11,
  0 < (n : ℕ) → (n : ℕ) ≤ b → (b : ℕ) ≤ n+5 →
  22 ≤ (n : ℕ)+b+(n+5) →
    sparseCount (n+2) b (n+3) < sparseCount n b (n+5) := by decide +kernel

theorem gapFive {n b : ℕ} (hn : 0 < n) (hs : n < 6) (hb : n ≤ b) (ht : b ≤ n+5)
    (hk : 22 ≤ n+b+(n+5)) :
    cycleCount (n+2) b (n+3) < cycleCount n b (n+5) := by
  rw [cycleCount_eq_sparseCount, cycleCount_eq_sparseCount]
  exact five_check ⟨n,hs⟩ ⟨b,by omega⟩ hn hb ht hk

end A263104.FiniteTransfer

end

/- OddTransfer.lean -/
section

namespace A263104.OddTransfer

open PowerSeries A263104 A263104.TransferKernel A263104.GapThree

private theorem even_base_upper (l : ℕ) : kernelCoeff 0 (2*l) ≤ 1 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [show 2*(l+1)=2*l+2 by omega]
    exact (base_even_decreases l).trans ih

private theorem even_kernel_upper (J l : ℕ) :
    kernelCoeff J (2*l) ≤ binomialWeight (J+1) l := by
  induction J generalizing l with
  | zero => simpa [binomialWeight] using even_base_upper l
  | succ J ih =>
    induction l with
    | zero => simp [binomialWeight]
    | succ l il =>
      rw [kernelCoeff_succ, if_pos (by omega), show 2*(l+1)-2=2*l by omega, binomial_step]
      exact add_le_add (ih (l+1)) il

/-- The leading coefficient of exp is a lower bound after convolution in either parity. -/
theorem beta_ge_weight (J l e : ℕ) (he : e ≤ 1) : binomialWeight J l ≤ coeff (2*l+e) (beta J) := by
  induction J generalizing l with
  | zero =>
    cases l with
    | zero => interval_cases e <;> norm_num [binomialWeight, beta, coeff_exp]
    | succ l => simpa [binomialWeight] using beta_nonneg 0 (2*(l+1)+e)
  | succ J ih =>
    induction l with
    | zero =>
      have h := ih 0
      simpa [binomialWeight,beta_coeff_step,show ¬2 ≤ e by omega] using h
    | succ l il =>
      rw [beta_coeff_step,if_pos (by omega),show 2*(l+1)+e-2=2*l+e by omega,binomial_step]
      exact add_le_add (ih (l+1)) il

private theorem weight_succ_ratio {N : ℕ} (hp : 0 < N) (l : ℕ) :
    binomialWeight (N+1) l = (1+(l:ℚ)/N)*binomialWeight N l := by
  cases l with
  | zero => simp [binomialWeight]
  | succ l =>
    have h := previous_weight_product N (l+1)
    rw [previousWeight] at h
    have ne : (N:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [binomial_step]
    field_simp
    linear_combination h

private theorem weight_zero (N : ℕ) : weight 0 N = parityKernel N := by
  have hp : constantCoeff (1+X : PowerSeries ℚ) ≠ 0 := by simp
  have hm : constantCoeff (1-X^2 : PowerSeries ℚ) ≠ 0 := by simp
  have factor : ((1-X^2 : PowerSeries ℚ)⁻¹)*(1-X) = (1+X)⁻¹ := by
    apply (mul_left_inj' (show (1+X : PowerSeries ℚ) ≠ 0 from fun h => hp (by rw [h,map_zero]))).mp
    rw [mul_assoc, show (1-X : PowerSeries ℚ)*(1+X) = 1-X^2 by ring,
      PowerSeries.inv_mul_cancel _ hm, PowerSeries.inv_mul_cancel _ hp]
  simp only [weight,beta,parityKernel,Nat.cast_zero,mul_zero,zero_mul,add_zero,map_one,pow_succ _ N]
  linear_combination (exp ℚ * ((1-X^2:PowerSeries ℚ)⁻¹)^N) * factor

private theorem weight_pos {m : ℕ} (hm : 0 < m) (j w : ℕ) : 0 < coeff w (weight m j) := by
  apply K_sub_pos
  have hm' : (1:ℚ) ≤ m := by exact_mod_cast hm
  nlinarith [Nat.cast_nonneg (α:=ℚ) j, mul_nonneg (by positivity : (0:ℚ) ≤ m) (Nat.cast_nonneg (α:=ℚ) j)]

private theorem beta_pos {N : ℕ} (hN : 0 < N) (w : ℕ) : 0 < coeff w (beta N) := by
  have h := beta_ge_weight N (w/2) (w%2) (by omega)
  rw [show 2*(w/2)+w%2=w by omega] at h
  apply lt_of_lt_of_le _ h
  rw [binomialWeight_eq_choose]
  exact_mod_cast Nat.choose_pos (by omega : w/2 ≤ N+w/2-1)

private theorem one_weight_lower {N : ℕ} (hN : 0 < N) (w : ℕ) :
    (2*(N:ℚ)-1) * coeff w (beta N) < coeff w (weight 1 (N-1)) := by
  have prev := two_sub_pos (N-1) w
  rw [show N-1+1=N by omega] at prev
  have hc : ((N-1:ℕ):ℚ) + 1 = N := by exact_mod_cast (show N-1+1=N by omega)
  have split : weight 1 (N-1) = beta N*(2-X)+C (2*(N:ℚ)-1)*beta N := by
    rw [weight,show N-1+1=N by omega, hc]
    simp only [Nat.cast_one,mul_one,map_sub,map_add,map_one,map_mul,map_ofNat]
    ring
  rw [split,map_add,coeff_C_mul]
  linarith

private theorem adverse_odd {N l : ℕ} (hN : 0 < N) (hl : l ≤ N) :
    |kernelCoeff N (2*l+1)| ≤ (17/24)*coeff (2*l+1) (beta N) := by
  cases l with
  | zero =>
    simpa only [Nat.mul_zero,Nat.zero_add,kernelCoeff_degree_one,abs_zero] using
      (mul_nonneg (by norm_num : (0:ℚ) ≤ 17/24) (beta_nonneg N 1))
  | succ l =>
    have bound := odd_kernel_upper (J:=N) (n:=N+1) (by omega) (by omega) l
    rw [show 2*(l+1)+1=2*l+3 by omega]
    have wge := beta_ge_weight N (l+1) 1 le_rfl
    rw [show 2*(l+1)+1=2*l+3 by omega] at wge
    have ratio := previous_weight_product N (l+1)
    rw [previousWeight] at ratio
    have hnp : (0:ℚ) < N := by exact_mod_cast hN
    have ll : (l:ℚ)+1 ≤ N := by exact_mod_cast hl
    have bpos : 0 ≤ binomialWeight N (l+1) := by unfold binomialWeight; positivity
    have smaller : binomialWeight (N+1) l ≤ binomialWeight N (l+1) := by
      apply (le_of_mul_le_mul_right · hnp)
      rw [ratio]
      push_cast
      exact mul_le_mul_of_nonneg_left ll bpos
    have frac : (1/3:ℚ)+3*l/(8*((N+1:ℕ):ℚ)) ≤ 17/24 := by
      push_cast
      have den : (0:ℚ) < 8*(N+1) := by positivity
      have := (div_le_iff₀ den).mpr (show 3*(l:ℚ) ≤ (3/8)*(8*(N+1)) by linarith)
      linarith
    exact bound.trans ((mul_le_mul smaller frac (by positivity) bpos).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left wge (by norm_num)))

private theorem adverse_even {N : ℕ} (hN : 0 < N) (l : ℕ) :
    kernelCoeff N (2*l) ≤ (1+(l:ℚ)/N)*coeff (2*l) (beta N) := by
  have h := even_kernel_upper N l
  rw [weight_succ_ratio hN] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by simpa using beta_ge_weight N l 0 (by decide)) (by positivity))

private theorem room_even {n b l : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) (large : 2 ≤ b ∨ 6 ≤ n)
    (hl : 2*l ≤ n+2*b+3) :
    2*(n+b)+2*l < (b+1)*(2*(n+b)-1) := by
  have hN : 1 ≤ 2*(n+b) := by omega
  have add : (2*(n+b)-1)+1=2*(n+b) := by omega
  by_cases one : b=1
  · subst b; omega
  · have x : 0 ≤ (b-2)*(n-1) := Nat.zero_le _
    have y : 0 ≤ (b-2)*(b-2) := Nat.zero_le _
    obtain ⟨B,rfl⟩ : ∃ B, b=B+2 := ⟨b-2,by omega⟩
    obtain ⟨M,rfl⟩ : ∃ M, n=M+1 := ⟨n-1,by omega⟩
    simp only [show 2*(M+1+(B+2))-1=2*M+2*B+5 by omega]
    nlinarith

/-- Strict dominance for the combined m=0 and m=1 terms after division by
their common positive binomial factor. The two parity possibilities of the
endpoint index are e=0 and e=1. -/
theorem normalized_pair_pos (n b e w : ℕ) (hn : 1 ≤ n) (hb : 1 ≤ b)
    (large : 2 ≤ b ∨ 6 ≤ n) (he : e ≤ 1) (hw : w ≤ n+2*b+3) :
    0 < (-1:ℚ)^e * kernelCoeff (n+b) w +
      ((b:ℚ)+e)/(2*((n+b:ℕ):ℚ)) * coeff w (weight 1 (n+b-1)) := by
  let N := n+b
  have hN : 0 < N := by dsimp [N]; omega
  have hNq : (0:ℚ) < N := by exact_mod_cast hN
  have hNb : (2:ℚ) ≤ N := by exact_mod_cast (show 2 ≤ N by dsimp [N]; omega)
  have hbq : (1:ℚ) ≤ b := by exact_mod_cast hb
  have den : 0 < (2*(N:ℚ)) := by positivity
  change 0 < (-1:ℚ)^e * kernelCoeff N w + ((b:ℚ)+e)/(2*N) * coeff w (weight 1 (N-1))
  have scaled := mul_lt_mul_of_pos_left (one_weight_lower hN w)
    (show 0 < ((b:ℚ)+e)/(2*N) by positivity)
  have pos := beta_pos hN w
  have nonneg := signed_kernel_nonneg N w
  have enough (T : ℚ) (bad : -((-1:ℚ)^e * kernelCoeff N w) ≤ T*coeff w (beta N))
      (factor : T ≤ ((b:ℚ)+e)/(2*N)*(2*N-1)) :
      0 < (-1:ℚ)^e * kernelCoeff N w + ((b:ℚ)+e)/(2*N) * coeff w (weight 1 (N-1)) := by
    have ext := mul_le_mul_of_nonneg_right factor pos.le
    rw [mul_assoc] at ext
    linarith
  by_cases same : e%2=w%2
  · apply enough 0
    · interval_cases e
      · have hz : w%2=0 := by omega
        simpa [paritySign,hz] using nonneg
      · have hz : w%2≠0 := by omega
        simpa [paritySign,hz] using nonneg
    · exact mul_nonneg (by positivity) (by linarith)
  · interval_cases e
    · have odd : w=2*(w/2)+1 := by omega
      have hl : w/2 ≤ N := by dsimp [N]; omega
      have bad := adverse_odd hN hl
      rw [← odd] at bad
      apply enough (17/24)
      · simp only [pow_zero,one_mul]; exact (neg_le_abs _).trans bad
      · push_cast
        simp only [add_zero]
        rw [div_mul_eq_mul_div,le_div_iff₀ den]
        nlinarith [mul_nonneg (sub_nonneg.mpr hbq) (by linarith : 0 ≤ 2*(N:ℚ)-1)]
    · have even : w=2*(w/2) := by omega
      have bad := adverse_even hN (w/2)
      rw [← even] at bad
      apply enough (1+((w/2:ℕ):ℚ)/N)
      · simpa using bad
      · have arithmetic := room_even hn hb large (l:=w/2) (by omega)
        have eq : (((2*(n+b)-1):ℕ):ℚ) = 2*(N:ℚ)-1 := by
          dsimp [N]; rw [Nat.cast_sub (by omega : 1 ≤ 2*(n+b))]; push_cast; ring
        have comp : 2*(N:ℚ)+2*(w/2:ℕ) < ((b:ℚ)+1)*(2*(N:ℚ)-1) := by
          rw [← eq]
          exact_mod_cast arithmetic
        push_cast
        field_simp
        linarith

private theorem stretch (p : Polynomial ℚ) (a : ℚ) (r e : ℕ) (he : e ≤ 1) :
    ((1+Polynomial.C a*Polynomial.X)*Polynomial.expand ℚ 2 p).coeff (2*r+e) = a^e * p.coeff r := by
  have even (k : ℕ) : (Polynomial.expand ℚ 2 p).coeff (2*k) = p.coeff k := by
    rw [Polynomial.coeff_expand (by decide : 0 < 2), if_pos (dvd_mul_right _ _)]
    simp
  have odd (k : ℕ) : (Polynomial.expand ℚ 2 p).coeff (2*k+1) = 0 := by
    rw [Polynomial.coeff_expand (by decide : 0 < 2), if_neg (by omega)]
  rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  interval_cases e
  · simp only [Nat.add_zero,pow_zero,one_mul,even]
    cases r with
    | zero => simp
    | succ r =>
      rw [show 2*(r+1)=2*r+1+1 by omega,Polynomial.coeff_X_mul,odd]
      ring
  · rw [odd,Polynomial.coeff_X_mul,even,pow_one,zero_add]

private theorem zero_poly (j r e : ℕ) (he : e ≤ 1) :
    (poly 0 j).coeff (2*r+e) = (-1:ℚ)^e * (j.choose r) := by
  have h := stretch ((1+Polynomial.X : Polynomial ℚ)^j) (-1) r e he
  simpa [poly, sub_eq_add_neg, Polynomial.coeff_one_add_X_pow] using h

private theorem one_poly (j r e : ℕ) (he : e ≤ 1) (hr : r ≤ j+1) :
    ((j:ℚ)+1)*(poly 1 j).coeff (2*r+e) =
      ((j:ℚ)+1-2*r)*((j+1).choose r) := by
  let P : Polynomial ℚ := (1-Polynomial.X)*(1+Polynomial.X)^j
  have repr : poly 1 j = (1+Polynomial.C 1*Polynomial.X)*Polynomial.expand ℚ 2 P := by
    simp [P,poly]; ring
  rw [repr,stretch _ _ _ _ he,one_pow,one_mul]
  change ((j:ℚ)+1)*((1-Polynomial.X)*(1+Polynomial.X)^j : Polynomial ℚ).coeff r = _
  rw [ParityCentral.coeff_one_sub_X, Polynomial.coeff_one_add_X_pow]
  cases r with
  | zero => simp
  | succ r =>
    simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,Polynomial.coeff_one_add_X_pow,Nat.cast_add,Nat.cast_one]
    have first : (j.choose (r+1):ℚ)*((j:ℚ)+1) = ((j+1).choose (r+1):ℚ)*((j:ℚ)+1-(r+1)) := by
      have h := Nat.choose_mul_succ_eq j (r+1)
      have converted : (j.choose (r+1):ℚ)*((j+1:ℕ):ℚ) =
        ((j+1).choose (r+1):ℚ)*((j+1-(r+1):ℕ):ℚ) := by exact_mod_cast h
      rw [Nat.cast_sub hr] at converted
      push_cast at converted
      exact converted
    have second : ((j:ℚ)+1)*(j.choose r:ℚ) = ((j+1).choose (r+1):ℚ)*((r:ℚ)+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq j r
    linear_combination first - second

private theorem positive_poly_nonneg (m j k : ℕ) (hk : k ≤ m+j) :
    0 ≤ (poly (m+1) j).coeff k := by
  have eq : poly (m+1) j = EvenCentral.E m j + EvenCentral.E m j*Polynomial.X := by
    unfold poly EvenCentral.E
    rw [show 2*(m+1)=2*m+1+1 by omega,pow_succ]
    ring
  rw [eq, Polynomial.coeff_add]
  have first := EvenCentral.coeff_nonneg m j k hk
  cases k with
  | zero => simpa using first
  | succ k =>
    rw [Polynomial.coeff_mul_X]
    exact add_nonneg first (EvenCentral.coeff_nonneg m j k (by omega))

theorem term_nonneg {n b c m t : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ m) (hmt : m+t ≤ n+b) :
    0 ≤ term n b c m t := by
  unfold term
  split_ifs with h
  · obtain ⟨j,rfl⟩ : ∃ j, m=j+1 := ⟨m-1,by omega⟩
    have a := positive_poly_nonneg j (n+b-(j+1)-t) (n-t) (by omega)
    have w := weight_pos (by omega : 0 < j+1) (n+b-(j+1)) (c-t)
    positivity
  · rfl

/-- For every admissible t the two terms m=0 and m=1 have strictly
positive sum, including t=n, where r=0. -/
theorem zero_one_pos (n b c t : ℕ) (hn : 1 ≤ n) (hb : 1 ≤ b) (large : 2 ≤ b ∨ 6 ≤ n)
    (hc : c ≤ n+2*b+3) (ht : t ≤ n ∧ t ≤ c) : 0 < term n b c 0 t + term n b c 1 t := by
  let N := n+b
  let r := (n-t)/2
  let e := (n-t)%2
  let j := N-1-t
  have hN : 0 < N := by dsimp [N]; omega
  have hNq : (0:ℚ) < N := by exact_mod_cast hN
  have he : e ≤ 1 := by dsimp [e]; omega
  have center : 2*r+e=n-t := by dsimp [r,e]; omega
  have jmatch : j+1=N-t := by dsimp [j,N]; omega
  have hr : r ≤ j+1 := by dsimp [r,j,N]; omega
  have nd : j+1=b+2*r+e := by dsimp [r,e,j,N]; omega
  have qd : (j:ℚ)+1=(b:ℚ)+2*r+e := by exact_mod_cast nd
  have central := one_poly j r e he hr
  rw [center,jmatch,show (j:ℚ)+1-2*r=(b:ℚ)+e by linarith] at central
  have orig := Nat.choose_mul_succ_eq (N-1) t
  rw [show N-1+1=N by omega, ← jmatch] at orig
  have outer : ((N-1).choose t : ℚ) * N = (N.choose t : ℚ) * ((j:ℚ)+1) := by
    exact_mod_cast orig
  let W : ℚ := (2:ℚ)^t * (N.choose t : ℚ) * ((N-t).choose r : ℚ)
  have Wpos : 0 < W := by
    have h1 : 0 < (N.choose t : ℚ) := by exact_mod_cast Nat.choose_pos (by dsimp [N]; omega : t ≤ N)
    have h2 : 0 < ((N-t).choose r : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : r ≤ N-t)
    dsimp [W]; positivity
  have zeroEq : term n b c 0 t = W * ((-1:ℚ)^e * kernelCoeff N (c-t)) := by
    rw [term,if_pos ht]
    change (poly 0 (N-t)).coeff (n-t) * _ * coeff (c-t) (weight 0 N) = _
    rw [← center, zero_poly _ _ _ he,weight_zero]
    simp only [W,kernelCoeff,Nat.mul_zero,Nat.factorial_zero,Nat.cast_one,div_one,Nat.sub_zero]
    ring
  have combined : (poly 1 j).coeff (n-t) * ((N-1).choose t:ℚ) * N =
      (N.choose t:ℚ) * ((N-t).choose r:ℚ) * ((b:ℚ)+e) := by
    linear_combination (poly 1 j).coeff (n-t) * outer + (N.choose t : ℚ) * central
  have scale : (poly 1 j).coeff (n-t)*((2:ℚ)^t/2*((N-1).choose t)) =
      W * (((b:ℚ)+e)/(2*N)) := by
    dsimp [W]
    field_simp
    linear_combination combined
  have oneEq : term n b c 1 t = W * ((((b:ℚ)+e)/(2*N))*coeff (c-t) (weight 1 (N-1))) := by
    rw [term,if_pos ht]
    change (poly 1 j).coeff (n-t) * ((2:ℚ)^t / ((2:ℕ).factorial:ℚ) * ((N-1).choose t)) *
      coeff (c-t) (weight 1 (N-1)) = _
    norm_num only [Nat.factorial, Nat.reduceMul, Nat.cast_ofNat]
    rw [scale,mul_assoc]
  rw [zeroEq,oneEq,←mul_add]
  exact mul_pos Wpos (normalized_pair_pos n b e (c-t) hn hb large he (by omega))

/-- Positivity of the complete odd-spread double sum at every budget
covered by the analytic transfer. -/
theorem sum_pos (n b c : ℕ) (hn : 1 ≤ n) (hb : 1 ≤ b) (large : 2 ≤ b ∨ 6 ≤ n)
    (hc : c ≤ n+2*b+3) :
    0 < ∑ t ∈ Finset.range (min n c+1), ∑ m ∈ Finset.range (n+b-t+1), term n b c m t := by
  apply Finset.sum_pos
  · intro t ht
    have hlim := Finset.mem_range.mp ht
    have h : t ≤ n ∧ t ≤ c := by omega
    have two := zero_one_pos n b c t hn hb large hc h
    have tail : 0 ≤ ∑ i ∈ Finset.range (n+b-t-1), term n b c (i+1+1) t := by
      apply Finset.sum_nonneg
      intro i hi
      have lim := Finset.mem_range.mp hi
      exact term_nonneg hb (by omega) (by omega)
    rw [show n+b-t+1=(n+b-t-1)+1+1 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
    linarith
  · exact ⟨0, Finset.mem_range.mpr (by omega)⟩

/-- The actual two-road transfer for every sorted odd spread at least five
above total twenty-one. The finite certificate covers the small spread-five cases. -/
theorem official (n b c : ℕ) (hn : 1 ≤ n) (hb : 1 ≤ b) (lo : n ≤ c)
    (hi : c ≤ n+2*b+3) (total : 22 ≤ n+c+(n+2*b+3)) :
    OMA.S_oeis_a263104.cycleCount (n+2) c (n+2*b+1) <
      OMA.S_oeis_a263104.cycleCount n c (n+2*b+3) := by
  by_cases large : 2 ≤ b ∨ 6 ≤ n
  · exact (OfficialSeries.odd_transfer_iff n b c).mpr (sum_pos n b c hn hb large hi)
  · have eq : b=1 := by omega
    subst b
    exact FiniteTransfer.gapFive hn (by omega) lo (by omega) (by omega)

end A263104.OddTransfer

end

/- GapThreeCentral.lean -/
section

namespace A263104.GapThree

open Polynomial A263104.EvenCentral

/-- Central adjacent-coefficient difference in the odd-degree transfer slice. -/
noncomputable def delta (m j : ℕ) : ℚ := (E m j).coeff (m+j)

theorem delta_succ (m j : ℕ) : delta (m+1) j = delta m (j+1) + 2*delta m j := by
  simp only [delta,recurrence,coeff_add,show m+1+j=m+j+1 by omega,coeff_mul_X,
    show m+(j+1)=m+j+1 by omega]
  ring

private theorem poly_zero (j : ℕ) : E 0 j = expand ℚ 2 ((1-X)*(1+X)^j) := by
  simp only [E, Nat.mul_zero, Nat.zero_add,pow_one,map_mul,map_sub,map_one,map_pow,
    map_add,expand_X]
  ring

@[simp] theorem delta_zero_odd (r : ℕ) : delta 0 (2*r+1) = 0 := by
  simp only [delta, Nat.zero_add,poly_zero,coeff_expand (by decide : 0 < 2)]
  rw [if_neg (by omega)]

@[simp] theorem delta_zero_even (r : ℕ) : delta 0 (2*r) = catalan r := by
  simp only [delta,Nat.zero_add,poly_zero,coeff_expand (by decide : 0 < 2),
    if_pos (dvd_mul_right _ _)]
  rw [show 2*r/2=r by omega, ParityCentral.coeff_one_sub_X, coeff_one_add_X_pow]
  cases r with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, if_false, Nat.add_one_sub_one,coeff_one_add_X_pow]
    have central := succ_mul_catalan_eq_centralBinom (k+1)
    rw [Nat.centralBinom] at central
    have ratio := Nat.choose_succ_right_eq (2*(k+1)) k
    rw [show 2*(k+1)-k=k+2 by omega] at ratio
    have H : ((k:ℚ)+2)*(catalan (k+1) : ℚ) = ((2*(k+1)).choose (k+1) : ℚ) := by
      exact_mod_cast central
    have R : ((2*(k+1)).choose (k+1) : ℚ)*((k:ℚ)+1) =
        ((2*(k+1)).choose k : ℚ)*((k:ℚ)+2) := by exact_mod_cast ratio
    have hn : (0:ℚ) < (k:ℚ)+2 := by positivity
    apply (mul_right_inj' hn.ne').mp
    linear_combination R - H

theorem delta_nonneg (m j : ℕ) : 0 ≤ delta m j :=
  coeff_nonneg _ _ _ le_rfl

private theorem cat_mono : Monotone catalan := by
  apply monotone_nat_of_le_succ
  intro n
  have h := Finset.single_le_sum (f := fun i : Fin (n+1) => catalan i * catalan (n-i))
    (fun i _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (n+1)))
  simpa [catalan_succ n] using h

/-- Binomial weights of the terms with respectively even and odd numbers of 2X factors. -/
def parityMass : ℕ → ℚ × ℚ
  | 0 => (1,0)
  | m+1 => let z := parityMass m; (z.1+2*z.2, z.2+2*z.1)

theorem parityMass_nonneg (m : ℕ) : 0 ≤ (parityMass m).1 ∧ 0 ≤ (parityMass m).2 := by
  induction m with
  | zero => norm_num [parityMass]
  | succ m h =>
    simp only [parityMass]
    constructor <;> linarith [h.1,h.2]

theorem parityMass_closed (m : ℕ) :
    (parityMass m).1 = (3^m+(-1)^m)/2 ∧ (parityMass m).2 = (3^m-(-1)^m)/2 := by
  induction m with
  | zero => norm_num [parityMass]
  | succ m h =>
    simp only [parityMass,h.1,h.2,pow_succ]
    constructor <;> ring

theorem delta_le (m j : ℕ) : delta m j ≤
    (if (m+j)%2 = 0 then (parityMass m).1 else (parityMass m).2) * catalan ((m+j)/2) := by
  induction m generalizing j with
  | zero =>
    rcases Nat.even_or_odd j with ⟨r,h⟩ | ⟨r,h⟩
    · rw [show j=2*r by omega,delta_zero_even]
      simp [parityMass]
    · rw [show j=2*r+1 by omega,delta_zero_odd]
      simp [parityMass, Nat.add_mod]
  | succ m ih =>
    rw [delta_succ,parityMass]
    have h := ih (j+1)
    have h' := ih j
    have m0 := parityMass_nonneg m
    have mon : (catalan ((m+j)/2) : ℚ) ≤ catalan ((m+1+j)/2) := by
      exact_mod_cast cat_mono (by omega : (m+j)/2 ≤ (m+1+j)/2)
    by_cases even : (m+j)%2=0
    · simp only [if_pos even] at h'
      rw [if_neg (by omega)] at h ⊢
      rw [show m+(j+1)=m+1+j by omega] at h
      nlinarith [mul_le_mul_of_nonneg_left mon m0.1]
    · simp only [if_neg even] at h'
      rw [if_pos (by omega)] at h ⊢
      rw [show m+(j+1)=m+1+j by omega] at h
      nlinarith [mul_le_mul_of_nonneg_left mon m0.2]

end A263104.GapThree

end

/- GapThreeMass.lean -/
section

namespace A263104.GapThree

private def tailWeight (m : ℕ) : ℚ := 3^(m+3) / ((2*m+7).factorial : ℚ)

private theorem tail_step (m : ℕ) : 2*tailWeight (m+1) ≤ tailWeight m := by
  have nonneg : 0 ≤ tailWeight (m+1) := by unfold tailWeight; positivity
  have ratio : tailWeight (m+1) * ((2*(m:ℚ)+8)*(2*m+9)) = 3*tailWeight m := by
    unfold tailWeight
    rw [show 2*(m+1)+7 = ((2*m+7)+1)+1 by omega, Nat.factorial_succ,Nat.factorial_succ,
      show m+1+3=m+3+1 by omega, pow_succ]
    push_cast
    field_simp
    ring
  have den : 6 ≤ (2*(m:ℚ)+8)*(2*m+9) := by
    have : (0:ℚ) ≤ m := by positivity
    nlinarith [sq_nonneg (m:ℚ)]
  linarith [mul_le_mul_of_nonneg_right den nonneg]

private theorem sum_tailWeight (N : ℕ) :
    ∑ m ∈ Finset.range N, tailWeight m ≤ 2*tailWeight 0 := by
  have all (k : ℕ) : ∑ m ∈ Finset.range k, tailWeight m + 2*tailWeight k ≤
      2*tailWeight 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [tail_step k]
  have : 0 ≤ tailWeight N := by unfold tailWeight; positivity
  linarith [all N]

private theorem mass_sum (m : ℕ) : (parityMass m).1 + (parityMass m).2 = 3^m := by
  obtain ⟨p,q⟩ := parityMass_closed m
  rw [p,q]; ring

def groupWeight (odd : Bool) (m : ℕ) : ℚ :=
  (if odd then (parityMass m).2 else (parityMass m).1) / ((2*m+1).factorial : ℚ)

theorem groupWeight_nonneg (odd : Bool) (m : ℕ) : 0 ≤ groupWeight odd m := by
  have H := parityMass_nonneg m
  unfold groupWeight
  apply div_nonneg _ (by positivity)
  cases odd <;> simp <;> tauto

private theorem group_tail_le (odd : Bool) (m : ℕ) :
    groupWeight odd (m+3) ≤ tailWeight m := by
  have h := mass_sum (m+3)
  obtain ⟨p,q⟩ := parityMass_nonneg (m+3)
  unfold groupWeight tailWeight
  rw [show 2*(m+3)+1 = 2*m+7 by omega]
  apply div_le_div_of_nonneg_right _ (by positivity)
  cases odd <;> simp <;> linarith

theorem sum_groupWeight_lt (odd : Bool) (N : ℕ) :
    ∑ m ∈ Finset.range N, groupWeight odd m < (if odd then (2/5:ℚ) else 11/9) := by
  have A : ∑ m ∈ Finset.range N, groupWeight odd m ≤
      ∑ m ∈ Finset.range (3+N), groupWeight odd m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun m _ _ => groupWeight_nonneg odd m)
  have B : ∑ m ∈ Finset.range N, groupWeight odd (3+m) ≤ 2*tailWeight 0 := by
    apply le_trans _ (sum_tailWeight N)
    exact Finset.sum_le_sum fun m _ => (Nat.add_comm 3 m) ▸ group_tail_le odd m
  rw [Finset.sum_range_add] at A
  apply lt_of_le_of_lt A
  apply lt_of_le_of_lt (add_le_add_right B _)
  cases odd <;> norm_num [Finset.sum_range_succ,groupWeight,parityMass,tailWeight,Nat.factorial]

end A263104.GapThree

end

/- GapThreeGroups.lean -/
section

namespace A263104.GapThree

/-- One contribution to the odd-degree first-derivative slice for spread three. -/
noncomputable def term (n c t m : ℕ) : ℚ :=
  (2:ℚ)^t / ((2*m+1).factorial : ℚ) * ((n-m).choose t) *
    delta m (n-m-t) * kernelCoeff (n-m) (c-t)

noncomputable def group (n c t : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (n-t+1), term n c t m

/-- The reference weight for a negative group, with l its even-pair index. -/
def W (n t r l : ℕ) : ℚ :=
  (2:ℚ)^t * n.choose t * catalan r * binomialWeight n l

end A263104.GapThree

end

/- GapThreeGroupBounds.lean -/
section

namespace A263104.GapThree

def absFactor (n t r l : ℕ) : ℚ := W n t r l * (1/3+3*(l:ℚ)/(8*n))

theorem W_pos {n t : ℕ} (hn : 0<n) (ht : t≤n) (r l : ℕ) : 0 < W n t r l := by
  have catpos : 0 < catalan r := by
    by_contra! hz
    have eq := succ_mul_catalan_eq_centralBinom r
    have hh : catalan r = 0 := by omega
    rw [hh,mul_zero] at eq
    have := Nat.centralBinom_pos r
    omega
  have chpos := Nat.choose_pos ht
  have bpos : 0 < (n+l-1).choose l := Nat.choose_pos (by omega)
  unfold W
  rw [binomialWeight_eq_choose]
  positivity

private theorem upper_term {n c t m r l : ℕ} (hn : 0<n) (hm : m≤n-t)
    (ht : t≤n) (hdeg : c-t=2*l+3) (hr : (n-t)/2=r) :
    |term n c t m| ≤ absFactor n t r l *
      groupWeight (decide ((n-t)%2 ≠ 0)) m := by
  have eq : m+(n-m-t)=n-t := by omega
  let M : ℚ := if (n-t)%2=0 then (parityMass m).1 else (parityMass m).2
  have cap : delta m (n-m-t) ≤ M*catalan r := by
    have hi := delta_le m (n-m-t)
    rwa [eq,hr] at hi
  have nonneg := delta_nonneg m (n-m-t)
  have bm : (((n-m).choose t : ℕ) : ℚ) ≤ n.choose t :=
    by exact_mod_cast Nat.choose_le_choose t (Nat.sub_le n m)
  have z := odd_kernel_upper hn (Nat.sub_le n m) l
  have Wzero : 0 ≤ binomialWeight n l := by unfold binomialWeight; positivity
  have hM : 0 ≤ M := by
    dsimp [M]; split <;> first | exact (parityMass_nonneg m).1 | exact (parityMass_nonneg m).2
  have q : (2:ℚ)^t / (2*m+1).factorial * (n-m).choose t * delta m (n-m-t) ≥ 0 := by positivity
  unfold term
  rw [abs_mul,abs_of_nonneg q,hdeg]
  calc
    _ ≤ (2:ℚ)^t / (2*m+1).factorial * n.choose t * (M*catalan r) *
          (binomialWeight n l*(1/3+3*(l:ℚ)/(8*n))) := by
      gcongr
    _ = _ := by
      unfold absFactor W groupWeight
      dsimp [M]
      by_cases h : (n-t)%2=0 <;> simp [h] <;> ring

theorem negative_group {n c t r l : ℕ} (hn : 0<n) (ht : t≤n)
    (hdeg : c-t=2*l+3) (hr : (n-t)/2=r) :
    -(absFactor n t r l *
      (if (n-t)%2 = 0 then (11/9 : ℚ) else 2/5)) < group n c t := by
  let odd := decide ((n-t)%2 ≠ 0)
  have A : 0 < absFactor n t r l := by
    unfold absFactor
    exact mul_pos (W_pos hn ht r l) (by positivity)
  have sum : -(absFactor n t r l * ∑ m ∈ Finset.range (n-t+1), groupWeight odd m) ≤
      group n c t := by
    unfold group
    rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro m hm
    exact (abs_le.mp (upper_term hn (by have := Finset.mem_range.mp hm; omega) ht hdeg hr)).1
  have bound := sum_groupWeight_lt odd (n-t+1)
  have C : (if odd then (2/5:ℚ) else 11/9) =
      (if (n-t)%2=0 then 11/9 else 2/5) := by by_cases H : (n-t)%2=0 <;> simp [odd,H]
  rw [C] at bound
  exact lt_of_lt_of_le (neg_lt_neg (mul_lt_mul_of_pos_left bound A)) sum

theorem term_nonneg {n c t m : ℕ} (he : (c-t)%2=0) :
    0 ≤ term n c t m := by
  have hk := signed_kernel_nonneg (n-m) (c-t)
  simp [paritySign,he] at hk
  unfold term
  have H := delta_nonneg m (n-m-t)
  positivity

theorem group_nonnegative {n c t : ℕ} (he : (c-t)%2=0) :
    0 ≤ group n c t :=
  Finset.sum_nonneg (fun _ _ => term_nonneg he)

theorem term_le_group {n c t m : ℕ} (he : (c-t)%2=0) (hm : m≤n-t) :
    term n c t m ≤ group n c t := by
  apply Finset.single_le_sum (fun i _ => term_nonneg (m:=i) he)
  exact Finset.mem_range.mpr (by omega)

theorem group_degree_one {n c t : ℕ} (h : c-t=1) : group n c t = 0 := by
  simp [group,term,h]

end A263104.GapThree

end

/- GapThreeBudgets.lean -/
section

namespace A263104.GapThree

/-- The paper's bound on the negative group for c=n+3 and c=n+1. -/
theorem adverse_budget {n c t r l : ℕ} (hn : 0<n) (hidx : t+2*r=n)
    (hl : l≤r) (hdeg : c-t=2*l+3) :
    -(W n t r l * upperBound ((r:ℚ)/n)) < group n c t := by
  have g := negative_group hn (by omega : t≤n) hdeg (by omega : (n-t)/2=r)
  rw [if_pos (by omega)] at g
  have nonneg := W_pos hn (by omega : t≤n) r l
  have nr : (0:ℚ) < n := by exact_mod_cast hn
  have lr : (l:ℚ) ≤ r := by exact_mod_cast hl
  have den : (0:ℚ) < 8*n := by positivity
  have h : 3*(l:ℚ)/(8*n) ≤ 3*(r:ℚ)/(8*n) :=
    div_le_div_of_nonneg_right (by linarith) den.le
  apply lt_of_le_of_lt _ g
  apply neg_le_neg
  unfold absFactor upperBound
  calc
    W n t r l * (1/3+3*(l:ℚ)/(8*n))*(11/9) ≤
      W n t r l * (1/3+3*(r:ℚ)/(8*n))*(11/9) := by gcongr
    _ = _ := by ring

private theorem W_succ_le (n t r l : ℕ) (hn : 0<n) :
    W n t r l ≤ W n t r (l+1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold W
  rw [binomial_step]
  have h : 0 ≤ binomialWeight j (l+1) := by unfold binomialWeight; positivity
  gcongr
  linarith

/-- For c=n,n+2, every negative triangular group costs less than five twenty-fourths of W. -/
theorem favorable_budget {n t r D : ℕ} (hn : t+2*r+1=n) (hD : D≤1) :
    -(W n t r (r+D)*(5/24:ℚ)) < group n (n+2*D) t := by
  have npos : 0<n := by omega
  have wpos := W_pos npos (by omega : t≤n) r (r+D)
  cases e : r+D with
  | zero =>
    rw [group_degree_one (by omega)]
    rw [e] at wpos
    nlinarith
  | succ l =>
    have g := negative_group npos (by omega : t≤n)
      (show (n+2*D)-t=2*l+3 by omega) (by omega : (n-t)/2=r)
    rw [if_neg (by omega)] at g
    apply lt_of_le_of_lt _ g
    apply neg_le_neg
    have ww := W_succ_le n t r l npos
    have wl := W_pos npos (by omega : t≤n) r l
    have nr : (0:ℚ) < n := by exact_mod_cast npos
    have ll : (2:ℚ)*l ≤ n := by exact_mod_cast (show 2*l≤n by omega)
    have small : (3*(l:ℚ))/(8*n) ≤ 3/16 :=
      (div_le_iff₀ (by positivity)).2 (by linarith)
    unfold absFactor
    calc
      W n t r l * (1/3+3*(l:ℚ)/(8*n))*(2/5) ≤
        W n t r l * (1/3+3/16)*(2/5) := by gcongr
      _ = W n t r l*(5/24) := by ring
      _ ≤ _ := by gcongr

end A263104.GapThree

end

/- NeighborSharing.lean -/
section

namespace A263104.NeighborSharing

/-- Half of the indicated mass at each neighbor, restricted to the interval 0,...,n. -/
def share (p : ℕ → ℚ) (n t : ℕ) : ℚ :=
  ((if t=0 then 0 else p (t-1)) + (if t<n then p (t+1) else 0))/2

theorem sum_share_le (p : ℕ → ℚ) (n : ℕ) (hp : ∀ t ≤ n, 0 ≤ p t) :
    ∑ t ∈ Finset.range (n+1), share p n t ≤ ∑ t ∈ Finset.range (n+1), p t := by
  have left : (∑ t ∈ Finset.range (n+1), (if t=0 then 0 else p (t-1))) =
      ∑ t ∈ Finset.range n, p t := by
    rw [Finset.sum_range_succ']; simp
  have right : (∑ t ∈ Finset.range (n+1), (if t<n then p (t+1) else 0)) =
      ∑ t ∈ Finset.range n, p (t+1) := by
    rw [Finset.sum_range_succ]
    simp only [lt_irrefl,if_false,add_zero]
    exact Finset.sum_congr rfl (fun t ht => if_pos (Finset.mem_range.mp ht))
  have a : (∑ t ∈ Finset.range n, p t) ≤ ∑ t ∈ Finset.range (n+1), p t := by
    rw [Finset.sum_range_succ]; linarith [hp n le_rfl]
  have b : (∑ t ∈ Finset.range n, p (t+1)) ≤ ∑ t ∈ Finset.range (n+1), p t := by
    rw [Finset.sum_range_succ']; linarith [hp 0 (Nat.zero_le n)]
  unfold share
  rw [← Finset.sum_div,Finset.sum_add_distrib,left,right]
  linarith

/-- Groupwise strict domination by the adjacent positive weights gives a strict total. -/
theorem total_pos {g p : ℕ → ℚ} {n : ℕ} (hp : ∀ t ≤ n, 0 ≤ p t)
    (balance : ∀ t ≤ n, 0 ≤ g t - p t + share p n t)
    (strict : ∃ t ≤ n, 0 < g t - p t + share p n t) :
    0 < ∑ t ∈ Finset.range (n+1), g t := by
  obtain ⟨i,hi,good⟩ := strict
  have s : 0 < ∑ t ∈ Finset.range (n+1), (g t-p t+share p n t) := by
    apply Finset.sum_pos' (fun t ht => balance t (by have := Finset.mem_range.mp ht; omega))
    exact ⟨i,Finset.mem_range.mpr (by omega),good⟩
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib] at s
  linarith [sum_share_le p n hp]

end A263104.NeighborSharing

end

/- OddMarkedSlice.lean -/
section

namespace A263104

open Finset Polynomial

/-- Actual odd homogeneous coefficient of the first-derivative rational factor. -/
noncomputable def oddSlice (n : ℕ) : FinalistPoly :=
  PowerSeries.coeff (2*n+1) finalistRational

/-- The central difference with an odd number of linear factors. -/
noncomputable def oddCentral (n t m : ℕ) : ℚ := (EvenCentral.E m (n-m-t)).coeff (n-t)

theorem oddSlice_sum (n : ℕ) :
    oddSlice n = (1-X) * ∑ m ∈ range (n+1),
      (1+X)^(2*m+1) * (2*X*C PowerSeries.X+(1+X^2))^(n-m) *
      C (PowerSeries.C (1/((2*m+1).factorial:ℚ))*parityKernel (n-m)) := by
  let f := PowerSeries.C ((1-X)*C (parityKernel 0)) *
    PowerSeries.rescale (1+X) (PowerSeries.exp FinalistPoly)
  change PowerSeries.coeff (2*n+1) (f*finalistGeomInv) = _
  rw [finalistGeom_coeff f n 1 (by decide), Finset.mul_sum]
  apply sum_congr rfl
  intro m _
  have hc (q : ℚ) : algebraMap ℚ FinalistPoly q = C (PowerSeries.C q) := rfl
  dsimp only [f]
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, hc]
  simp only [finalistRatio, mul_pow, parityKernel, pow_zero, mul_one, map_pow, map_mul]
  ring

private noncomputable def oddScalar (n m t : ℕ) : ℚ :=
  (2:ℚ)^t / (2*m+1).factorial * ((n-m).choose t)

private noncomputable def oddPiece (n m t : ℕ) : FinalistPoly :=
  (EvenCentral.E m (n-m-t)).map PowerSeries.C * X^t *
    C (PowerSeries.C (oddScalar n m t) * (parityKernel (n-m)*PowerSeries.X^t))

private theorem odd_expand (n : ℕ) :
    oddSlice n = ∑ m ∈ range (n+1), ∑ t ∈ range (n-m+1), oddPiece n m t := by
  rw [oddSlice_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro m _
  rw [add_pow (2*X*C PowerSeries.X : FinalistPoly) (1+X^2), Finset.mul_sum, Finset.sum_mul,
      Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  simp only [oddPiece, EvenCentral.E, oddScalar, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_add, Polynomial.map_pow,
    div_eq_mul_inv, map_one, map_mul, map_pow, map_natCast, map_ofNat, mul_pow]
  ring

private theorem odd_piece_coeff (n m t c : ℕ) (ht : t ≤ n) :
    PowerSeries.coeff c ((oddPiece n m t).coeff n) =
      if t ≤ c then oddScalar n m t * oddCentral n t m * kernelCoeff (n-m) (c-t)
      else 0 := by
  rw [oddPiece, coeff_mul_C, coeff_mul_X_pow', if_pos ht, coeff_map,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
  split_ifs <;> simp [kernelCoeff, oddCentral]
  ring

/-- The odd-degree analogue of finalistSlice_coeff, with the triangle exponent t
outermost to allow the neighboring t-groups to be estimated together. -/
theorem oddSlice_coeff (n c : ℕ) :
    PowerSeries.coeff c ((oddSlice n).coeff n) =
      ∑ t ∈ range (min n c + 1), ∑ m ∈ range (n-t+1),
        (2:ℚ)^t/(2*m+1).factorial * ((n-m).choose t) * oddCentral n t m *
          kernelCoeff (n-m) (c-t) := by
  rw [odd_expand]
  simp only [finsetSum_coeff, map_sum]
  rw [← finalistSum_swap_triangle]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro t ht
  exact odd_piece_coeff n m t c (by have := mem_range.mp ht; omega)

end A263104

end

/- GapThreeAllocation.lean -/
section

namespace A263104.GapThree

open NeighborSharing

theorem slice_eq_groups (n c : ℕ) (hc : n≤c) :
    PowerSeries.coeff c ((oddSlice n).coeff n) = ∑ t ∈ Finset.range (n+1), group n c t := by
  rw [oddSlice_coeff,Nat.min_eq_left hc]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro m hm
  have a := Finset.mem_range.mp hm
  simp only [term,delta,oddCentral,show m+(n-m-t)=n-t by omega]

noncomputable def positivePart (n c t : ℕ) : ℚ :=
  if (c-t)%2=0 then group n c t else 0

theorem positivePart_nonneg (n c t : ℕ) : 0 ≤ positivePart n c t := by
  unfold positivePart
  split <;> first | apply group_nonnegative; assumption | rfl

theorem share_nonneg (n c t : ℕ) : 0 ≤ share (positivePart n c) n t := by
  unfold share
  have left : 0 ≤ (if t=0 then 0 else positivePart n c (t-1)) := by
    split <;> first | rfl | apply positivePart_nonneg
  have right : 0 ≤ (if t<n then positivePart n c (t+1) else 0) := by
    split <;> first | rfl | apply positivePart_nonneg
  linarith

/-- A neighbor whose triangle count or exponential count exceeds the total has zero weight. -/
theorem term_le_positive {n c t m : ℕ} (he : (c-t)%2=0) (hmn : m≤n) :
    term n c t m ≤ positivePart n c t := by
  rw [positivePart,if_pos he]
  by_cases hm : m≤n-t
  · exact term_le_group he hm
  · have eq : (n-m).choose t = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simpa [term,eq] using group_nonnegative (n:=n) he

theorem neighbors_le_share {n c t m : ℕ} (ht : t≤n) (_hc : n≤c)
    (bad : (c-t)%2=1) (hm : m≤n) :
    ((if t=0 then 0 else term n c (t-1) m)+term n c (t+1) m)/2 ≤
      share (positivePart n c) n t := by
  unfold share
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply add_le_add
  · split_ifs with h
    · rfl
    · exact term_le_positive (by omega) hm
  · split_ifs with h
    · exact term_le_positive (by omega) hm
    · have z : (n-m).choose (t+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [term,z]

end A263104.GapThree

end

/- GapThreeFavorable.lean -/
section

namespace A263104.GapThree

private theorem favorableKernel (n l : ℕ) : binomialWeight n l ≤ kernelCoeff n (2*l) := by
  have hp : 0 ≤ previousWeight n l := by
    cases l <;> simp [previousWeight,binomialWeight]
  linarith [even_kernel_lower n l]

private theorem weight_succ {n : ℕ} (hn : 0<n) (l : ℕ) :
    binomialWeight n l ≤ binomialWeight n (l+1) := by
  obtain ⟨j,rfl⟩ : ∃ j, n=j+1 := ⟨n-1,by omega⟩
  unfold binomialWeight
  rw [Nat.multichoose_succ_succ]
  exact_mod_cast Nat.le_add_left _ _

private theorem cat_succ_le (r : ℕ) : catalan r ≤ catalan (r+1) := by
  have h := Finset.single_le_sum (f := fun i : Fin (r+1) => catalan i * catalan (r-i))
    (fun i _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (r+1)))
  simpa [catalan_succ r] using h

private theorem right_value (n t r D : ℕ) (hn : n=t+2*r+1) :
    term n (n+2*D) (t+1) 0 =
      (2:ℚ)^(t+1)*n.choose (t+1)*catalan r*kernelCoeff n (2*(r+D)) := by
  simp [term, show n-(t+1)=2*r by omega, show n+2*D-(t+1)=2*(r+D) by omega]

private theorem left_value (n q r D : ℕ) (hn : n=(q+1)+2*r+1) :
    term n (n+2*D) q 0 =
      (2:ℚ)^q*n.choose q*catalan (r+1)*kernelCoeff n (2*(r+D+1)) := by
  simp [term, show n-q=2*(r+1) by omega, show n+2*D-q=2*(r+D+1) by omega]

private theorem right_nonneg (n t r D : ℕ) (hn : n=t+2*r+1) :
    0 ≤ term n (n+2*D) (t+1) 0 := by
  rw [right_value n t r D hn]
  exact mul_nonneg (by positivity) (le_trans (by unfold binomialWeight; positivity) (favorableKernel _ _))

private theorem left_nonneg (n t r D : ℕ) (hn : n=t+2*r+1) :
    0 ≤ (if 0<t then term n (n+2*D) (t-1) 0 else 0) := by
  cases t with
  | zero => simp
  | succ q =>
    simp only [Nat.zero_lt_succ, if_true, Nat.add_one_sub_one]
    rw [left_value n q r D hn]
    exact mul_nonneg (by positivity) (le_trans (by unfold binomialWeight; positivity) (favorableKernel _ _))

private theorem right_lower (n t r D : ℕ) (hn : n=t+2*r+1) (ht : t≤4*r+3) :
    W n t r (r+D) ≤ 2*term n (n+2*D) (t+1) 0 := by
  have rel := Nat.choose_succ_right_eq n t
  rw [show n-t=2*r+1 by omega] at rel
  have hc : n.choose t ≤ 4*n.choose (t+1) := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<2*r+1)
    rw [← rel]
    calc
      _ ≤ n.choose (t+1)*(4*(2*r+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hq : (n.choose t : ℚ) ≤ 4*(n.choose (t+1) : ℚ) := by exact_mod_cast hc
  rw [W, right_value n t r D hn, pow_succ]
  calc
    _ ≤ (2:ℚ)^t * (4*(n.choose (t+1):ℚ)) * (catalan r:ℚ) * kernelCoeff n (2*(r+D)) := by
      have hb : 0 ≤ binomialWeight n (r+D) := by unfold binomialWeight; positivity
      gcongr
      exact favorableKernel _ _
    _ = _ := by ring

private theorem left_lower (n q r D : ℕ) (hn : n=(q+1)+2*r+1) (ht : 4*r+4≤q+1) :
    W n (q+1) r (r+D) ≤ term n (n+2*D) q 0 := by
  have rel := Nat.choose_succ_right_eq n q
  rw [show n-q=2*r+2 by omega] at rel
  have hc : 2*n.choose (q+1) ≤ n.choose q := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<2*r+2)
    rw [← rel]
    calc
      _ = n.choose (q+1)*(2*(2*r+2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hq : 2*(n.choose (q+1):ℚ) ≤ n.choose q := by exact_mod_cast hc
  rw [W, left_value n q r D hn, pow_succ, mul_assoc ((2:ℚ)^q) 2]
  have hb : 0 ≤ binomialWeight n (r+D) := by unfold binomialWeight; positivity
  have he := (weight_succ (show 0<n by omega) (r+D)).trans (favorableKernel _ _)
  have hcat : (catalan r:ℚ) ≤ catalan (r+1) := by exact_mod_cast cat_succ_le r
  gcongr

/-- In the c=n+2D families, half of each existing adjacent m=0 term
always contributes at least a quarter of the reference weight. -/
theorem favorable_neighbors (n t r D : ℕ) (hn : n=t+2*r+1) :
    W n t r (r+D)/4 ≤
      ((if 0<t then term n (n+2*D) (t-1) 0 else 0) + term n (n+2*D) (t+1) 0)/2 := by
  by_cases h : t≤4*r+3
  · linarith [right_lower n t r D hn h, left_nonneg n t r D hn]
  · cases t with
    | zero => omega
    | succ q =>
      simp only [Nat.zero_lt_succ,if_true,Nat.add_one_sub_one]
      have hW : 0 ≤ W n (q+1) r (r+D) := by unfold W binomialWeight; positivity
      linarith [left_lower n q r D hn (by omega), right_nonneg n (q+1) r D hn]

end A263104.GapThree

end

/- GapThreeNeighbors.lean -/
section

namespace A263104.GapThree

private theorem catalan_step (s : ℕ) : (4*(s:ℚ)+2)*catalan s = (s+2)*catalan (s+1) := by
  have h1 : ((s:ℚ)+1)*catalan s = s.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom s
  have h2 : ((s:ℚ)+2)*catalan (s+1) = (s+1).centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom (s+1)
  have h3 : ((s:ℚ)+1)*(s+1).centralBinom = 2*(2*s+1)*s.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ s
  apply (mul_left_inj' (by positivity : (s:ℚ)+1 ≠ 0)).mp
  linear_combination (2*(s:ℚ)+1)*2*h1 - ((s:ℚ)+1)*h2 - h3

private theorem choose_lower (n t : ℕ) (hn : 0 < n) (ht : 0 < t) :
    (((n-1).choose (t-1) : ℕ):ℚ) = (n.choose t : ℚ)*t/n := by
  have h := Nat.add_one_mul_choose_eq (n-1) (t-1)
  rw [Nat.sub_add_cancel hn,Nat.sub_add_cancel ht] at h
  apply (eq_div_iff (by positivity : (n:ℚ) ≠ 0)).2
  rw [mul_comm]
  exact_mod_cast h

private theorem choose_upper (n t r : ℕ) (hn : 0<n) (hr : 0<r) (htr : t+2*r=n) :
    ((n-1).choose (t+1) : ℚ) =
      (n.choose t : ℚ)*(2*r)*(2*r-1)/(n*(t+1)) := by
  have h1 := Nat.choose_mul_succ_eq (n-1) t
  rw [Nat.sub_add_cancel hn, show n-t = 2*r by omega] at h1
  have h2 := Nat.choose_succ_right_eq (n-1) t
  rw [show n-1-t = 2*r-1 by omega] at h2
  have hl : 1 ≤ 2*r := by omega
  have eq1 : ((n-1).choose t : ℚ)*n = (n.choose t : ℚ)*(2*r) := by exact_mod_cast h1
  have eq2 : ((n-1).choose (t+1) : ℚ)*((t:ℚ)+1) =
      ((n-1).choose t : ℚ)*(2*r-1) := by
    exact_mod_cast (show ((n-1).choose (t+1):ℤ)*(t+1) = ((n-1).choose t:ℤ)*(2*r-1) by
      exact_mod_cast h2)
  apply (eq_div_iff (by positivity : (n:ℚ)*(t+1) ≠ 0)).2
  linear_combination (2*(r:ℚ)-1)*eq1 + (n:ℚ)*eq2

private theorem weight_cross (n l : ℕ) (hn : 2≤n) :
    binomialWeight (n-1) (l+1) = binomialWeight n l * ((n:ℚ)-1)/(l+1) := by
  rw [binomialWeight_eq_choose,binomialWeight_eq_choose]
  have h := Nat.choose_succ_right_eq (n+l-1) l
  rw [show n+l-1-l = n-1 by omega] at h
  rw [show n-1+(l+1)-1 = n+l-1 by omega]
  apply (eq_div_iff (by positivity : (l:ℚ)+1 ≠ 0)).2
  have hq : ((n+l-1).choose (l+1):ℚ)*((l:ℚ)+1) = ((n+l-1).choose l:ℚ)*(n-1 : ℕ) := by
    exact_mod_cast h
  simpa only [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] using hq

private theorem weight_forward (n l : ℕ) (hn : 1≤n) :
    binomialWeight n (l+1) = binomialWeight n l * (n+l)/(l+1) := by
  rw [binomialWeight_eq_choose,binomialWeight_eq_choose]
  have h := Nat.add_one_mul_choose_eq (n+l-1) l
  rw [show n+l-1+1=n+l by omega] at h
  rw [show n+(l+1)-1=n+l by omega]
  apply (eq_div_iff (by positivity : (l:ℚ)+1 ≠ 0)).2
  rw [mul_comm ((n+l-1).choose l : ℚ)]
  exact_mod_cast h.symm

private theorem kernel_even_factor (N l : ℕ) (hN : 1 ≤ N) :
    binomialWeight N (l+1) * (1+((l:ℚ)+1)/(2*(N+l))) ≤ kernelCoeff N (2*(l+1)) := by
  have h := even_kernel_lower N (l+1)
  have eqn : previousWeight N (l+1) =
      binomialWeight N (l+1) * (l+1)/(N+l) := by
    rw [previousWeight,weight_forward _ _ hN]
    have hden : (N:ℚ)+l ≠ 0 := by positivity
    field_simp
  rw [eqn] at h
  convert h using 1
  · field_simp

private theorem kernel_plus (n l : ℕ) (hn : 3 ≤ n) :
    binomialWeight n l * ((n:ℚ)-1)/(l+1) * (1+(l+1)/(2*(n+l-1))) ≤
      kernelCoeff (n-1) (2*(l+1)) := by
  have h := kernel_even_factor (n-1) l (by omega)
  rw [weight_cross n l (by omega),Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at h
  convert h using 1
  ring

private theorem kernel_minus (n l : ℕ) (hn : 3 ≤ n) :
    binomialWeight n l * ((n:ℚ)-1)*(n+l)/((l+1)*(l+2)) * (1+(l+2)/(2*(n+l))) ≤
      kernelCoeff (n-1) (2*(l+2)) := by
  have h := kernel_plus n (l+1) hn
  rw [weight_forward n l (by omega),Nat.cast_add,Nat.cast_one] at h
  rw [show (n:ℚ)+(l+1)-1=n+l by ring,show (l:ℚ)+1+1=l+2 by ring] at h
  convert h using 1
  field_simp

/-- The common unnormalized coefficient without the z-class factor. -/
def coreWeight (n t r : ℕ) : ℚ := (2:ℚ)^t * n.choose t * catalan r

/-- The positive m=1 prefactor, independently of the even z coefficient. -/
noncomputable def halfRoadFactor (n s : ℕ) : ℚ :=
  (2:ℚ)^s/12*((n-1).choose s)*delta 1 (n-1-s)

private theorem road_plus (n t r : ℕ) (hn : 3≤n) (htr : t+2*r=n) :
    halfRoadFactor n (t+1) = coreWeight n t r * (r*(r+1))/(3*n*(t+1)) := by
  by_cases hr : r=0
  · subst r
    have ht : t=n := by omega
    subst t
    simp [halfRoadFactor, coreWeight,Nat.choose_eq_zero_of_lt (by omega : n-1<n+1)]
  · obtain ⟨s,rfl⟩ : ∃s, r=s+1 := ⟨r-1,by omega⟩
    have hc := catalan_step s
    have delta1 : delta 1 (n-1-(t+1)) = 2*(catalan s:ℚ) := by
      rw [show n-1-(t+1)=2*s by omega, show 1=0+1 by rfl, delta_succ,delta_zero_even,
        delta_zero_odd,zero_add]
    rw [halfRoadFactor,delta1,choose_upper n t (s+1) (by omega) (by omega) htr,coreWeight,
      pow_succ,Nat.cast_add,Nat.cast_one]
    have ratio : (catalan s:ℚ) = ((s:ℚ)+2)*catalan (s+1)/(4*s+2) := by
      apply (eq_div_iff (by positivity : 4*(s:ℚ)+2 ≠ 0)).2
      rwa [mul_comm]
    rw [ratio]
    have np : (n:ℚ) ≠ 0 := by positivity
    field_simp
    ring

private theorem road_minus (n t r : ℕ) (hn : 3≤n) (ht : 0<t) (htr : t+2*r=n) :
    halfRoadFactor n (t-1) = coreWeight n t r * t/(12*n) := by
  obtain ⟨s,rfl⟩ : ∃s,t=s+1 := ⟨t-1,by omega⟩
  have d1 : delta 1 (n-1-s) = 2*(catalan r:ℚ) := by
    rw [show n-1-s=2*r by omega,show 1=0+1 by rfl,delta_succ,delta_zero_even,
      delta_zero_odd,zero_add]
  have bc := choose_lower n (s+1) (by omega) (by omega)
  simp only [Nat.add_one_sub_one] at bc ⊢
  rw [halfRoadFactor,coreWeight,d1,bc,pow_succ,Nat.cast_add,Nat.cast_one]
  ring

private def assignedRaw (n t r l : ℚ) : ℚ :=
  r*(r+1)/(3*n*(t+1)) * ((n-1)/(l+1)) * (1+(l+1)/(2*(n+l-1))) +
  t/(12*n) * ((n-1)*(n+l)/((l+1)*(l+2))) * (1+(l+2)/(2*(n+l)))

private theorem half_as_factor (n c s : ℕ) : term n c s 1 / 2 =
    halfRoadFactor n s * kernelCoeff (n-1) (c-s) := by
  norm_num [term,halfRoadFactor,Nat.factorial]
  ring

private theorem factor_nonneg (n s : ℕ) : 0 ≤ halfRoadFactor n s := by
  unfold halfRoadFactor
  exact mul_nonneg (by positivity) (delta_nonneg ..)

private theorem raw_le_neighbors (n t r l c : ℕ) (hn : 3≤n)
    (ht : t+2*r=n) (hc : c=t+2*l+3) :
    W n t r l * assignedRaw n t r l ≤
      ((if t=0 then 0 else term n c (t-1) 1) + term n c (t+1) 1)/2 := by
  have hp := mul_le_mul_of_nonneg_left (kernel_plus n l hn) (factor_nonneg n (t+1))
  rw [← show c-(t+1)=2*(l+1) by omega,← half_as_factor,road_plus n t r hn ht] at hp
  let lowerM := coreWeight n t r * t/(12*n) *
    (binomialWeight n l * ((n:ℚ)-1)*(n+l)/((l+1)*(l+2)) * (1+(l+2)/(2*(n+l))))
  have hm : lowerM ≤ (if t=0 then 0 else term n c (t-1) 1)/2 := by
    by_cases ht0 : t=0
    · simp [lowerM,ht0]
    · have h := mul_le_mul_of_nonneg_left (kernel_minus n l hn) (factor_nonneg n (t-1))
      rw [← show c-(t-1)=2*(l+2) by omega,← half_as_factor,road_minus n t r hn (by omega) ht] at h
      simpa only [if_neg ht0] using h
  dsimp [lowerM] at hm
  unfold W assignedRaw
  unfold coreWeight at hp hm
  convert add_le_add hm hp using 1
  · rfl
  · simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · exact add_div _ _ _

theorem assigned3_le_neighbors (n t r : ℕ) (hn : 3≤n) (ht : t+2*r=n) :
    W n t r r * assigned3 n r ≤
      ((if t=0 then 0 else term n (n+3) (t-1) 1) + term n (n+3) (t+1) 1)/2 := by
  have h := raw_le_neighbors n t r r (n+3) (by omega) ht (by omega)
  have et : (t:ℚ)+2*r=n := by exact_mod_cast ht
  have eq : assignedRaw n t r r = assigned3 n r := by
    unfold assignedRaw assigned3
    rw [← et]
    field_simp
    ring
  rwa [eq] at h

theorem assigned1_le_neighbors (n t r : ℕ) (hn : 3≤n) (hr : 1≤r) (ht : t+2*r=n) :
    W n t r (r-1) * assigned1 n r ≤
      ((if t=0 then 0 else term n (n+1) (t-1) 1) + term n (n+1) (t+1) 1)/2 := by
  have h := raw_le_neighbors n t r (r-1) (n+1) (by omega) ht (by omega)
  have et : (t:ℚ)+2*r=n := by exact_mod_cast ht
  have er : (0:ℚ)<r := by exact_mod_cast hr
  have eq : assignedRaw n t r (r-1 : ℕ) = assigned1 n r := by
    unfold assignedRaw assigned1
    rw [Nat.cast_sub hr,Nat.cast_one, show (n:ℚ)-2*r=t by linarith,
      show (r:ℚ)-1+1=r by ring,show (r:ℚ)-1+2=r+1 by ring,
      show (n:ℚ)+(r-1)-1=n+r-2 by ring,show (n:ℚ)+(r-1)=n+r-1 by ring]
    have np : (n:ℚ) ≠ 0 := by positivity
    have leftEq : (r:ℚ)*(r+1)/(3*n*(t+1))*((n-1)/r) =
        (n-1)/(3*(n:ℚ))*(r+1)/(t+1) := by
      field_simp
    rw [leftEq]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rwa [eq] at h

end A263104.GapThree

end

/- GapThreeLarge.lean -/
section

namespace A263104.GapThree

open NeighborSharing OMA.S_oeis_a263104

private noncomputable def net (n c t : ℕ) : ℚ :=
  group n c t - positivePart n c t + share (positivePart n c) n t

private theorem net_even {n c t : ℕ} (he : (c-t)%2=0) : 0 ≤ net n c t := by
  simp [net,positivePart,he]
  exact share_nonneg n c t

private theorem net_one {n c t : ℕ} (he : c-t=1) : 0 ≤ net n c t := by
  simp only [net,positivePart,group_degree_one he,he,show 1%2≠0 by decide,
    if_false,sub_zero,zero_add]
  exact share_nonneg n c t

private theorem net_favorable {n t r D : ℕ} (ht : n=t+2*r+1) (hD : D≤1) :
    0 < net n (n+2*D) t := by
  have bad : (n+2*D-t)%2=1 := by omega
  have loss := favorable_budget (by omega : t+2*r+1=n) hD
  have gain := favorable_neighbors n t r D ht
  have cap := neighbors_le_share (n:=n) (c:=n+2*D) (m:=0) (by omega : t≤n) (by omega) bad (by omega)
  simp only [show (t=0) ↔ ¬0<t by omega,ite_not] at cap
  have hW := W_pos (by omega : 0<n) (by omega : t≤n) r (r+D)
  simp only [net,positivePart,if_neg (by omega : ¬ (n+2*D-t)%2=0),sub_zero]
  linarith

private theorem net_adverse3 {n t r : ℕ} (hn : 19≤n) (idx : t+2*r=n) :
    0 < net n (n+3) t := by
  have bad : (n+3-t)%2=1 := by omega
  have loss := adverse_budget (c:=n+3) (by omega : 0<n) idx (le_refl r) (by omega)
  have gain := assigned3_le_neighbors n t r (by omega) idx
  have cmp := FiniteTransfer.assigned3_of_nat hn (by omega : 2*r≤n)
  have Wp := W_pos (by omega : 0<n) (by omega : t≤n) r r
  have m := mul_lt_mul_of_pos_left cmp Wp
  have cap := neighbors_le_share (n:=n) (c:=n+3) (m:=1) (by omega : t≤n) (by omega) bad (by omega)
  simp only [net,positivePart,if_neg (by omega : ¬ (n+3-t)%2=0),sub_zero]
  linarith

private theorem net_adverse1 {n t r : ℕ} (hn : 19≤n) (hr : 1≤r) (idx : t+2*r=n) :
    0 < net n (n+1) t := by
  have bad : (n+1-t)%2=1 := by omega
  have loss := adverse_budget (c:=n+1) (by omega : 0<n) idx (Nat.sub_le r 1) (by omega)
  have gain := assigned1_le_neighbors n t r (by omega) hr idx
  have cmp := FiniteTransfer.assigned1_of_nat hn (by omega : 2*r≤n) (by omega)
  have Wp := W_pos (by omega : 0<n) (by omega : t≤n) r (r-1)
  have m := mul_lt_mul_of_pos_left cmp Wp
  have cap := neighbors_le_share (n:=n) (c:=n+1) (m:=1) (by omega : t≤n) (by omega) bad (by omega)
  simp only [net,positivePart,if_neg (by omega : ¬ (n+1-t)%2=0),sub_zero]
  linarith

theorem oddSlice_pos {n c : ℕ} (hn : 19≤n) (hlo : n≤c) (hhi : c≤n+3) :
    0 < PowerSeries.coeff c ((oddSlice n).coeff n) := by
  rw [slice_eq_groups n c hlo]
  apply total_pos (p:=positivePart n c) (fun t _ => positivePart_nonneg _ _ _)
  · intro t ht
    change 0 ≤ net n c t
    by_cases he : (c-t)%2=0
    · exact net_even he
    rcases (show c=n ∨ c=n+1 ∨ c=n+2 ∨ c=n+3 by omega) with H | H | H | H <;> subst c
    · simpa using (net_favorable (D:=0) (r:=(n-t-1)/2) (by omega : n=t+2*((n-t-1)/2)+1) (by decide)).le
    · by_cases h : t=n
      · exact net_one (by omega)
      · exact (net_adverse1 hn (r:=(n-t)/2) (by omega) (by omega)).le
    · exact (net_favorable (D:=1) (r:=(n-t-1)/2) (by omega : n=t+2*((n-t-1)/2)+1) (by decide)).le
    · exact (net_adverse3 hn (r:=(n-t)/2) (by omega)).le
  · rcases (show c=n ∨ c=n+1 ∨ c=n+2 ∨ c=n+3 by omega) with H | H | H | H <;> subst c
    · refine ⟨n-1,by omega,?_⟩
      change 0 < net n n (n-1)
      simpa using net_favorable (n:=n) (D:=0) (r:=0) (t:=n-1) (by omega) (by decide)
    · exact ⟨n-2,by omega,net_adverse1 hn (r:=1) (by decide) (by omega)⟩
    · exact ⟨n-1,by omega,net_favorable (n:=n) (D:=1) (r:=0) (by omega) (by decide)⟩
    · exact ⟨n,by omega,net_adverse3 hn (r:=0) (by omega)⟩

theorem transfer_of_slice {n c : ℕ} (sign : 0 < PowerSeries.coeff c ((oddSlice n).coeff n)) :
    cycleCount (n+2) c (n+1) < cycleCount n c (n+3) := by
  have coeff := coefficient_of_weighted_walk_spreadThree MomentExp.expThree
    MomentExp.coeff_expThree n c
  have eq : TraceDerivative.dy OfficialSeries.G - TraceDerivative.dx OfficialSeries.G =
      MomentExp.expThree*(TraceDerivative.dy TraceDerivative.walkSeries -
        TraceDerivative.dx TraceDerivative.walkSeries) := by
    unfold OfficialSeries.G TraceDerivative.dy TraceDerivative.dx
    simp only [Derivation.leibniz, smul_eq_mul,MomentExp.pderiv_expThree (i:=1) (by simp),
      MomentExp.pderiv_expThree (i:=2) (by simp)]
    ring
  rw [← eq] at coeff
  change MvPowerSeries.coeff (MomentExp.key n (n+2) c) _ = _ at coeff
  rw [OfficialSeries.coeff_first] at coeff
  change 0 < PowerSeries.coeff c ((PowerSeries.coeff (2*n+1) finalistRational).coeff n) at sign
  have pos := coeff.symm ▸ sign
  have scale : (0:ℚ) < n.factorial*(n+2).factorial*c.factorial := by positivity
  have h := sub_pos.mp ((div_pos_iff_of_pos_right scale).1 pos)
  have graph : cycleCount (n+1) (n+2) c < cycleCount n (n+3) c := by exact_mod_cast h
  calc
    cycleCount (n+2) c (n+1) = cycleCount (n+1) (n+2) c :=
      (cycleCount_swap23 _ _ _).trans (cycleCount_swap12 _ _ _)
    _ < cycleCount n (n+3) c := graph
    _ = cycleCount n c (n+3) := cycleCount_swap23 _ _ _

theorem transferLarge {n c : ℕ} (hn : 19≤n) (hc : n≤c) (ht : c≤n+3) :
    cycleCount (n+2) c (n+1) < cycleCount n c (n+3) :=
  transfer_of_slice (oddSlice_pos hn hc ht)

end A263104.GapThree

end

/- GapThreeSmall.lean -/
section

namespace A263104.GapThree

/-! Exact signed finite sums for the small spread-three cases. The two integer
tables are certified by the defining coefficient recurrences. -/


set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def kernelRows : Array (Array ℤ) := #[
  #[51090942171709440000, 0, 25545471085854720000, -17030314057236480000, 19159103314391040000, -18733345462960128000, 18804305104865280000, -18794168013164544000, 18795435149627136000, -18795294356686848000, 18795308435980876800, -18795307156045056000, 18795307262706374400, -18795307254501657600, 18795307255087708800, -18795307255048638720, 18795307255051080600, -18795307255050936960, 18795307255050944940, -18795307255050944520, 18795307255050944541, -18795307255050944540],
  #[51090942171709440000, 0, 76636413257564160000, -17030314057236480000, 95795516571955200000, -35763659520196608000, 114599821676820480000, -54557827533361152000, 133395256826447616000, -73353121890048000000, 152190565262428492800, -92148429046093056000, 170985872525134867200, -110943736300594713600, 189781179780222576000, -129739043555643352320, 208576487035273656600, -148534350810694289280, 227371794290324601540, -167329658065745233800, 246167101545375546081, -186124965320796178340],
  #[51090942171709440000, 0, 127727355429273600000, -17030314057236480000, 223522872001228800000, -52793973577433088000, 338122693678049280000, -107351801110794240000, 471517950504496896000, -180704923000842240000, 623708515766925388800, -272853352046935296000, 794694388292060256000, -383797088347530009600, 984475568072282832000, -513536131903173361920, 1193052055107556488600, -662070482713867651200, 1420423849397881090140, -829400140779612885000, 1666590950943256636221, -1015525106100409063340],
  #[51090942171709440000, 0, 178818297600983040000, -17030314057236480000, 402341169602211840000, -69824287634669568000, 740463863280261120000, -177176088745463808000, 1211981813784758016000, -357881011746306048000, 1835690329551683404800, -630734363793241344000, 2630384717843743660800, -1014531452140771353600, 3614860285916026492800, -1528067584043944715520, 4807912341023582981400, -2190138066757812366720, 6228336190421464071540, -3019538207537425251720, 7894927141364720707761, -4035063313637834315060],
  #[51090942171709440000, 0, 229909239772692480000, -17030314057236480000, 632250409374904320000, -86854601691906048000, 1372714272655165440000, -264030690437369856000, 2584696086439923456000, -621911702183675904000, 4420386415991606860800, -1252646065976917248000, 7050771133835350521600, -2267177518117688601600, 10665631419751377014400, -3795245102161633317120, 15473543760774959995800, -5985383168919445683840, 21701879951196424067340, -9004921376456870935560, 29596807092561144775101, -13039984690094705250620],
  #[51090942171709440000, 0, 281000181944401920000, -17030314057236480000, 913250591319306240000, -103884915749142528000, 2285964863974471680000, -367915606186512384000, 4870660950414395136000, -989827308370188288000, 9291047366406001996800, -2242473374347105536000, 16341818500241352518400, -4509650892464794137600, 27007449919992729532800, -8304895994626427454720, 42480993680767689528600, -14290279163545873138560, 64182873631964113595940, -23295200540002744074120, 93779680724525258371041, -36335185230097449324740],
  #[51090942171709440000, 0, 332091124116111360000, -17030314057236480000, 1245341715435417600000, -120915229806379008000, 3531306579409889280000, -488830835992891392000, 8401967529824284416000, -1478658144363079680000, 17693014896230286412800, -3721131518710185216000, 34034833396471638931200, -8230782411174979353600, 61042283316464368464000, -16535678405801406808320, 103523276997232057992600, -30825957569347279946880, 167706150629196171588540, -54121158109350024021000, 261485831353721429959581, -90456343339447473345740],
  #[51090942171709440000, 0, 383182066287820800000, -17030314057236480000, 1628523781723238400000, -137945543863615488000, 5159830361133127680000, -626776379856506880000, 13561797890957412096000, -2105434524219586560000, 31254812787187698508800, -5826566042929771776000, 65289646183659337440000, -14057348454104751129600, 126331929500123705904000, -30593026859906157937920, 229855206497355763896600, -61418984429253437884800, 397561357126551935485140, -115540142538603461905800, 659047188480273365444721, -205996485878050935251540],
  #[51090942171709440000, 0, 434273008459530240000, -17030314057236480000, 2062796790182768640000, -154975857920851968000, 7222627151315896320000, -781752237777358848000, 20784425042273308416000, -2887186761996945408000, 52039237829461006924800, -8713752804926717184000, 117328884013120344364800, -22771101259031468313600, 243660813513244050268800, -53364128118937626251520, 473516020010599814165400, -114783112548191064136320, 871077377137151749650540, -230323255086794526042120, 1530124565617425115095261, -436319740964845461293660],
  #[51090942171709440000, 0, 485363950631239680000, -17030314057236480000, 2548160740814008320000, -172006171978088448000, 9770787892129904640000, -953758409755447296000, 30555212934403213056000, -3840945171752392704000, 82594450763864219980800, -12554697976679109888000, 199923334776984564345600, -35325799235710578201600, 443584148290228614614400, -88689927354648204453120, 917100168300828428779800, -203473039902839268589440, 1788177545437980178430340, -433796294989633794631560, 3318302111055405293525601, -870116035954479255925220],
  #[51090942171709440000, 0, 536454892802949120000, -17030314057236480000, 3084615633616957440000, -189036486035324928000, 12855403525746862080000, -1142794895790772224000, 43410616460150075136000, -4983740067543164928000, 126005067224014295116800, -17538438044222274816000, 325928402000998859462400, -52864237279932853017600, 769512550291227474076800, -141554164634581057470720, 1686612718592055902856600, -345027204537420326060160, 3474790264030036081286940, -778823499527054120691720, 6793092375085441374812541, -1648939535481533376616940],
  #[51090942171709440000, 0, 587545834974658560000, -17030314057236480000, 3672161468591616000000, -206066800092561408000, 16527564994338478080000, -1348861695883333632000, 59938181454488553216000, -6332601763426498560000, 185943248678502848332800, -23871039807648773376000, 511871650679501707795200, -76735277087581626393600, 1281384200970729181872000, -218289441722162683864320, 2967996919562785084728600, -563316646259583009924480, 6442787183592821166015540, -1342140145786637130616200, 13235879558678262540828081, -2991079681268170507233140],
  #[51090942171709440000, 0, 638636777146368000000, -17030314057236480000, 4310798245737984000000, -223097114149797888000, 20838363240076462080000, -1571958810033131520000, 80776544694565015296000, -7904560573459630080000, 266719793373067863628800, -31775600381108403456000, 778591444052569571424000, -108510877468690029849600, 2059975645023298753296000, -326800319190852713713920, 5027972564586083838024600, -890116965450435723638400, 11470759748178905004040140, -2232257111237072854254600, 24706639306857167544868221, -5223336792505243361487740],
  #[51090942171709440000, 0, 689727719318077440000, -17030314057236480000, 5000525965056061440000, -240127428207034368000, 25838889205132523520000, -1812086238240165888000, 106615433899697538816000, -9716646811699795968000, 373335227272765402444800, -41492247192808199424000, 1151926671325334973868800, -150003124661498229273600, 3211902316348633727164800, -476803443852350942987520, 8239874880934717565189400, -1366920409302786666625920, 19710634629113622569229540, -3599177520539859520880520, 44417273935970790114097761, -8822514313045102882368260],
  #[51090942171709440000, 0, 740818661489786880000, -17030314057236480000, 5741344626545848320000, -257157742264270848000, 31580233831678371840000, -2069243980504436736000, 138195667731375910656000, -11785890792204232704000, 511530895004141313100800, -53278137985012432128000, 1663457566329476286969600, -203281262646510661401600, 4875359882678110014134400, -680084706498861604389120, 13115234763612827579323800, -2047005115801648271015040, 32825869392726450148553340, -5646182636341507791895560, 77243143328697240262651101, -14468696949386610674263820],
  #[51090942171709440000, 0, 791909603661496320000, -17030314057236480000, 6533254230207344640000, -274188056321507328000, 38113488061885716480000, -2343432036825944064000, 176309155793261627136000, -14129322829030176768000, 687840050797402940236800, -67407460814042608896000, 2351297617126879227206400, -270688723460553270297600, 7226657499804989241340800, -950773429959414874686720, 20341892263417816820664600, -2997778545761063145701760, 53167761656144266969217940, -8643961182102570937597320, 130410904984841507231869041, -23112658131489181611861140],
  #[51090942171709440000, 0, 843000545833205760000, -17030314057236480000, 7376254776040550400000, -291218370378743808000, 45489742837926266880000, -2634650407204687872000, 221798898631187894016000, -16763973236234864640000, 909638949428590834252800, -84171434050277473536000, 3260936566555470061459200, -354860157510830743833600, 10487594066360459302800000, -1305633587470245618520320, 30829486329778276123464600, -4303412133231308764222080, 83997247985922543092682540, -12947373315333879701819400, 214408152970764050324551581, -36060031446823061313680540],
  #[51090942171709440000, 0, 894091488004915200000, -17030314057236480000, 8270346264045465600000, -308248684435980288000, 53760089101971732480000, -2942899091640668160000, 275558987733159626496000, -19706872327875532800000, 1185197937161750460748800, -103878306378153006336000, 4446134503717220522208000, -458738463888983750169600, 14933728570077679825008000, -1764372051359229368689920, 45763214899855955948472600, -6067784184590538132912000, 129760462885778499041155140, -19015157499924417834731400, 344168615856542549365706721, -55075188946747479148411940],
  #[51090942171709440000, 0, 945182430176624640000, -17030314057236480000, 9215528694222090240000, -325278998493216768000, 62975617796193822720000, -3268178090133884928000, 338534605529353449216000, -22975050418009417728000, 1523732542691103909964800, -126853356796162424064000, 5969867046408324432172800, -585591820685146174233600, 20903595616486004257180800, -2349963872044375542923520, 66666810516341960205653400, -8417748056634913675835520, 196427273402120459246808540, -27432905556559331510566920, 540595889258663008612515261, -82508094503306810658978860]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def centralRows : Array (Array ℕ) := #[
  #[1, 0, 1, 0, 2, 0, 5, 0, 14, 0, 42, 0, 132, 0, 429, 0, 1430, 0, 4862],
  #[2, 1, 2, 2, 4, 5, 10, 14, 28, 42, 84, 132, 264, 429, 858, 1430, 2860, 4862],
  #[5, 4, 6, 8, 13, 20, 34, 56, 98, 168, 300, 528, 957, 1716, 3146, 5720, 10582],
  #[14, 14, 20, 29, 46, 74, 124, 210, 364, 636, 1128, 2013, 3630, 6578, 12012, 22022],
  #[42, 48, 69, 104, 166, 272, 458, 784, 1364, 2400, 4269, 7656, 13838, 25168, 46046],
  #[132, 165, 242, 374, 604, 1002, 1700, 2932, 5128, 9069, 16194, 29150, 52844, 96382],
  #[429, 572, 858, 1352, 2210, 3704, 6332, 10992, 19325, 34332, 61538, 111144, 202070],
  #[1430, 2002, 3068, 4914, 8124, 13740, 23656, 41309, 72982, 130202, 234220, 424358],
  #[4862, 7072, 11050, 17952, 29988, 51136, 88621, 155600, 276166, 494624, 892798],
  #[16796, 25194, 40052, 65892, 111112, 190893, 332842, 587366, 1046956, 1882046],
  #[58786, 90440, 145996, 242896, 413117, 714628, 1253050, 2221688, 3975958],
  #[208012, 326876, 534888, 898909, 1540862, 2682306, 4727788, 8419334],
  #[742900, 1188640, 1968685, 3338680, 5764030, 10092400, 17874910],
  #[2674440, 4345965, 7276050, 12441390, 21620460, 38059710],
  #[9694845, 15967980, 26993490, 46503240, 81300630],
  #[35357670, 58929450, 100490220, 174307110],
  #[129644790, 218349120, 375287550],
  #[477638700, 811985790],
  #[1767263190]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def kEntry (J w : ℕ) : ℤ := (kernelRows[J]?.getD #[])[w]?.getD 0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def dEntry (m j : ℕ) : ℕ := (centralRows[m]?.getD #[])[j]?.getD 0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private abbrev kernelScale : ℕ := 51090942171709440000 -- 21!
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private abbrev scalarScale : ℕ := 13763753091226345046315979581580902400000000 -- 37!
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def kValue (J w : ℕ) : ℚ := (kEntry J w : ℚ) / kernelScale

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem kBaseCheck :
    ∀ w : Fin 21, kValue 0 (w.val+1) = 1 / ((w.val+1).factorial : ℚ) - kValue 0 w := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem kStepCheck :
    ∀ J : Fin 18, ∀ w : Fin 22, kEntry (J.val+1) w =
      kEntry J w + (if 2 ≤ w.val then kEntry (J.val+1) (w.val-2) else 0) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem kCorrect {J w : ℕ} (hJ : J < 19) (hw : w < 22) :
    kernelCoeff J w = kValue J w := by
  induction J generalizing w with
  | zero =>
    induction w with
    | zero => rw [kernelCoeff_zero_zero]; decide +kernel
    | succ w ih =>
      rw [kernelCoeff_zero_succ, ih (by omega)]
      exact (kBaseCheck ⟨w,by omega⟩).symm
  | succ J ih =>
    induction w using Nat.strong_induction_on with
    | h w prev =>
      rw [kernelCoeff_succ, ih (by omega) hw]
      have step := kStepCheck ⟨J,by omega⟩ ⟨w,hw⟩
      change kEntry (J+1) w = kEntry J w + (if 2 ≤ w then kEntry (J+1) (w-2) else 0) at step
      by_cases h : 2 ≤ w
      · rw [if_pos h, prev (w-2) (by omega) (by omega)]
        rw [if_pos h] at step
        simp only [kValue,step,Int.cast_add,add_div]
      · rw [if_neg h,add_zero]
        rw [if_neg h,add_zero] at step
        simp only [kValue,step]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem dBaseEven :
    ∀ r : Fin 10, (r.val+1)*dEntry 0 (2*r.val) = (2*r.val).choose r.val := by
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem dBaseOdd : ∀ r : Fin 9, dEntry 0 (2*r.val+1) = 0 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem dStep :
    ∀ m : Fin 18, ∀ j : Fin 19, m.val+j.val < 18 →
      dEntry (m.val+1) j = dEntry m (j.val+1) + 2*dEntry m j := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem dCorrect {m j : ℕ} (h : m+j < 19) : delta m j = (dEntry m j : ℚ) := by
  induction m generalizing j with
  | zero =>
    by_cases he : j%2=0
    · obtain ⟨r,rfl⟩ : ∃ r, j=2*r := ⟨j/2, by omega⟩
      rw [delta_zero_even]
      have h1 := succ_mul_catalan_eq_centralBinom r
      rw [Nat.centralBinom] at h1
      have h2 := dBaseEven ⟨r,by omega⟩
      change (r+1)*dEntry 0 (2*r)=(2*r).choose r at h2
      exact_mod_cast Nat.eq_of_mul_eq_mul_left (by omega : 0<r+1) (h1.trans h2.symm)
    · obtain ⟨r,rfl⟩ : ∃ r, j=2*r+1 := ⟨j/2,by omega⟩
      rw [delta_zero_odd]
      exact_mod_cast (dBaseOdd ⟨r,by omega⟩).symm
  | succ m ih =>
    rw [delta_succ, ih (by omega : m+(j+1) < 19), ih (by omega : m+j < 19)]
    have H := dStep ⟨m,by omega⟩ ⟨j,by omega⟩ (by change m+j<18; omega)
    exact_mod_cast H.symm

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def numeratorTerm (n c t m : ℕ) : ℤ :=
  (2:ℤ)^t * (scalarScale / (2*m+1).factorial : ℕ) *
    ((n-m).descFactorial t / t.factorial : ℕ) * (dEntry m (n-m-t) : ℤ) * kEntry (n-m) (c-t)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem scalarCheck : ∀ m : Fin 19,
    (scalarScale / (2*m.val+1).factorial)*(2*m.val+1).factorial = scalarScale := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem term_mul_scale {n c t m : ℕ} (hn : n<19) (hc : c<22) (hm : m≤n-t) :
    term n c t m * (kernelScale*scalarScale : ℕ) = (numeratorTerm n c t m : ℚ) := by
  have fac : ((2*m+1).factorial : ℚ) ≠ 0 := by positivity
  have bound : m≤n := le_trans hm (Nat.sub_le _ _)
  have scale := scalarCheck ⟨m,by omega⟩
  change scalarScale / (2*m+1).factorial * (2*m+1).factorial = scalarScale at scale
  have scale' : ((scalarScale / (2*m+1).factorial : ℕ) : ℚ) * ((2*m+1).factorial : ℚ) =
      (scalarScale : ℚ) := by exact_mod_cast scale
  rw [term, dCorrect (by omega : m + (n-m-t) < 19), kCorrect (by omega) (by omega)]
  simp only [numeratorTerm, Nat.choose_eq_descFactorial_div_factorial, kValue,
    Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,Nat.cast_mul]
  field_simp [fac]
  linear_combination (((n-m).descFactorial t / t.factorial : ℕ) : ℚ) *
    (dEntry m (n-m-t) : ℚ) * (kEntry (n-m) (c-t) : ℚ) * (-scale')

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def sumZ (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => sumZ f k + f k

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cast_sumZ (f : ℕ → ℤ) (k : ℕ) :
    ((sumZ f k : ℤ) : ℚ) = ∑ i ∈ Finset.range k, (f i : ℚ) := by
  induction k with
  | zero => simp [sumZ]
  | succ k ih => simp [sumZ,ih,Finset.sum_range_succ]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def numerator (n c : ℕ) : ℤ :=
  sumZ (fun t => sumZ (numeratorTerm n c t) (n-t+1)) (n+1)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem numerator_correct {n c : ℕ} (hn : n<19) (hc : n≤c) (hb : c<22) :
    PowerSeries.coeff c ((oddSlice n).coeff n) * (kernelScale*scalarScale : ℕ) =
      (numerator n c : ℚ) := by
  rw [slice_eq_groups n c hc,numerator,cast_sumZ,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  rw [group,Finset.sum_mul,cast_sumZ]
  apply Finset.sum_congr rfl
  intro m hm
  exact term_mul_scale hn hb (by have := Finset.mem_range.mp hm; omega)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem smallCheck : ∀ n : Fin 19, ∀ e : Fin 4,
    22 ≤ n.val+(n.val+e.val)+(n.val+3) → 0 < numerator n (n.val+e.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- Direct signed coefficient check for all 51 low-index triples of sufficient budget. -/
theorem oddSlice_pos_small {n c : ℕ} (hn : n < 19) (hc : n ≤ c) (ht : c ≤ n+3)
    (hbudget : 22 ≤ n+c+(n+3)) : 0 < PowerSeries.coeff c ((oddSlice n).coeff n) := by
  have h := smallCheck ⟨n,hn⟩ ⟨c-n,by omega⟩
  change 22 ≤ n+(n+(c-n))+(n+3) → 0 < numerator n (n+(c-n)) at h
  rw [show n+(c-n)=c by omega] at h
  have pos : (0:ℚ) < (numerator n c : ℚ) := by exact_mod_cast h hbudget
  rw [← numerator_correct hn hc (by omega)] at pos
  exact (mul_pos_iff_of_pos_right (by positivity)).mp pos

end A263104.GapThree

end

/- GapThreeFinish.lean -/
section

namespace A263104.GapThree
open OMA.S_oeis_a263104

theorem transfer {n c : ℕ} (hc : n≤c) (ht : c≤n+3) (hk : 22 ≤ n+c+(n+3)) :
    cycleCount (n+2) c (n+1) < cycleCount n c (n+3) := by
  by_cases small : n<19
  · exact transfer_of_slice (oddSlice_pos_small small hc ht hk)
  · exact transferLarge (by omega) hc ht

end A263104.GapThree

end

/- WidthReduction.lean -/
section

namespace A263104

open OMA.S_oeis_a263104

/-- A minimum over sorted layouts is also a minimum over their relabelings. -/
theorem optimal_le_relabel {k a b c x y z : ℕ} (best : IsOptimal k a b c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (sum : x+y+z=k) :
    cycleCount a b c ≤ cycleCount x y z := by
  have leNew (i j l : ℕ) (h : IsArrangement k i j l)
      (same : cycleCount x y z = cycleCount i j l) := same ▸ best.2 i j l h
  by_cases xy : x ≤ y
  · by_cases yz : y ≤ z
    · exact best.2 _ _ _ ⟨hx,xy,yz,sum⟩
    · by_cases xz : x ≤ z
      · apply leNew x z y (by unfold IsArrangement; omega)
        exact cycleCount_swap23 _ _ _
      · apply leNew z x y (by unfold IsArrangement; omega)
        exact (cycleCount_swap23 _ _ _).trans (cycleCount_swap12 _ _ _)
  · by_cases xz : x ≤ z
    · apply leNew y x z (by unfold IsArrangement; omega)
      exact cycleCount_swap12 _ _ _
    · by_cases yz : y ≤ z
      · apply leNew y z x (by unfold IsArrangement; omega)
        exact (cycleCount_swap12 _ _ _).trans (cycleCount_swap23 _ _ _)
      · apply leNew z y x (by unfold IsArrangement; omega)
        exact (cycleCount_swap12 _ _ _).trans
          ((cycleCount_swap23 _ _ _).trans (cycleCount_swap12 _ _ _))

/-- Moving two roads from the largest class to the smallest decreases the count. -/
def StrictTransfer : Prop := ∀ a b c : ℕ,
  0 < a → a ≤ b → b ≤ c → 22 ≤ a+b+c → a+3 ≤ c →
    cycleCount (a+2) b (c-2) < cycleCount a b c

theorem width_of_strictTransfer (move : StrictTransfer) : WidthBound := by
  intro k a b c hk best
  obtain ⟨ha,hab,hbc,hsum⟩ := best.1
  by_contra! wide
  have lower := move a b c ha hab hbc (by omega) (by omega)
  exact (Nat.not_lt_of_ge (optimal_le_relabel best (x := a+2) (y := b) (z := c-2)
    (by omega) (by omega) (by omega) (by omega))) lower

end A263104

end

/- Complete.lean -/
section

namespace A263104

open OMA.S_oeis_a263104

/-- A spread of three, an even spread of at least four, and an odd spread
of at least five exhaust every transfer required by the width reduction. -/
theorem strictTransfer : StrictTransfer := by
  intro a b c ha hab hbc htotal hgap
  by_cases three : c = a+3
  · subst c
    simpa only [show a+3-2=a+1 by omega] using GapThree.transfer hab hbc htotal
  by_cases even : (c-a)%2=0
  · exact OfficialSeries.even_width_transfer a b c (by omega) even
  · let j := (c-a-3)/2
    have hj : 1 ≤ j := by dsimp [j]; omega
    have hc : c = a+2*j+3 := by dsimp [j]; omega
    have hm : c-2 = a+2*j+1 := by omega
    rw [hm,hc]
    exact OddTransfer.official a j b ha hj hab (by omega) (by omega)

end A263104

theorem OMA.solution : type_of% @OMA.S_oeis_a263104.main :=
  A263104.deskReduction A263104.baseComparison A263104.OfficialSeries.narrow
    (A263104.width_of_strictTransfer A263104.strictTransfer)

end
