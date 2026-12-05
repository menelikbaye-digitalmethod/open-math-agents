import OMAStatements.S_mo_487145

-- Problem: A new series for $\pi^2$
-- Upstream: formal-conjectures statements/mo-487145.lean:0 (declaration OMA.S_mo_487145.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO487145

open OMA.S_mo_487145

private lemma fac_pos (n : ℕ) : 0 < (n.factorial : ℝ) := by positivity

lemma f_factorial (k : ℕ) :
    f k = ((2*k).factorial : ℝ)^8 * (3*k).factorial /
      ((k.factorial : ℝ)^13 * (6*k+1).factorial * 256^k) := by
  have h₂ : k ≤ 2*k := by omega
  have h₃ : k ≤ 3*k := by omega
  have h₆ : 3*k ≤ 6*k := by omega
  unfold f
  rw [Nat.cast_choose ℝ h₂, Nat.cast_choose ℝ h₃, Nat.cast_choose ℝ h₆,
    show 2*k - k = k by omega, show 3*k - k = 2*k by omega,
    show 6*k - 3*k = 3*k by omega, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_mul]
  norm_num only [Nat.cast_one, Nat.cast_ofNat]
  field_simp [ne_of_gt (fac_pos _)]

private lemma fac_succ (n : ℕ) :
    ((n+1).factorial : ℝ) = ((n : ℝ)+1) * (n.factorial : ℝ) := by
  simp [Nat.factorial_succ]

lemma f_succ (k : ℕ) :
    f (k+1) = f k * (2*(k : ℝ)+1)^7 /
      (24 * ((k : ℝ)+1)^5 * (6*(k : ℝ)+5) * (6*(k : ℝ)+7)) := by
  rw [f_factorial, f_factorial,
    show 2 * (k + 1) = 2*k + 1 + 1 by omega,
    show 3 * (k + 1) = 3*k + 1 + 1 + 1 by omega,
    show 6 * (k + 1) + 1 = 6*k + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  simp only [fac_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, pow_succ' (256 : ℝ) k]
  have hk : (0 : ℝ) ≤ k := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have hk31 : 3 * (k : ℝ) + 1 ≠ 0 := by positivity
  have hk32 : 3 * (k : ℝ) + 2 ≠ 0 := by positivity
  have hk65 : 6 * (k : ℝ) + 5 ≠ 0 := by positivity
  have hk67 : 6 * (k : ℝ) + 7 ≠ 0 := by positivity
  simp only [show 2*(k : ℝ)+1+1 = 2*((k : ℝ)+1) by ring,
    show 3*(k : ℝ)+1+1 = 3*(k : ℝ)+2 by ring,
    show 3*(k : ℝ)+2+1 = 3*((k : ℝ)+1) by ring,
    show 6*(k : ℝ)+1+1 = 2*(3*(k : ℝ)+1) by ring, mul_pow]
  field_simp [ne_of_gt (fac_pos _), hk1, hk2, hk31, hk32, hk65, hk67]
  ring

lemma f_nonneg (k : ℕ) : 0 ≤ f k := by
  unfold f
  positivity

lemma f_le_geometric (k : ℕ) : f k ≤ (4/27 : ℝ)^k := by
  induction k with
  | zero => norm_num [f]
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := by positivity
    have h2 : (2*(k : ℝ)+1)^5 ≤ (2*((k : ℝ)+1))^5 := by
      gcongr
      linarith
    have h5 : 2*(k : ℝ)+1 ≤ (6*(k : ℝ)+5)/3 := by linarith
    have h7 : 2*(k : ℝ)+1 ≤ (6*(k : ℝ)+7)/3 := by linarith
    have hb : (2*(k : ℝ)+1)^7 ≤
        (4/27) * (24 * ((k : ℝ)+1)^5 * (6*(k : ℝ)+5) * (6*(k : ℝ)+7)) := by
      calc
        _ = (2*(k : ℝ)+1)^5 * (2*(k : ℝ)+1) * (2*(k : ℝ)+1) := by ring
        _ ≤ (2*((k : ℝ)+1))^5 * ((6*(k : ℝ)+5)/3) * ((6*(k : ℝ)+7)/3) := by
          exact mul_le_mul (mul_le_mul h2 h5 (by positivity) (by positivity)) h7
            (by positivity) (by positivity)
        _ = _ := by ring
    rw [f_succ, pow_succ, mul_div_assoc]
    exact mul_le_mul ih ((div_le_iff₀ (by positivity)).2 hb) (by positivity)
      (pow_nonneg (by norm_num) k)

end MO487145

/- The reciprocal Gamma factors absorb the poles of the finite products. -/

namespace MO487145

noncomputable section

open OMA.S_mo_487145 Complex Filter Function
open scoped Topology BigOperators

noncomputable def pair (k : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.range k, (((j : ℂ)+1/2)^2-z^2)

noncomputable def tail (k : ℕ) (z : ℂ) : ℂ :=
  (k.factorial : ℂ)^2 * (Gamma ((k : ℂ)+1+z))⁻¹ * (Gamma ((k : ℂ)+1-z))⁻¹

noncomputable def base (k : ℕ) : ℂ :=
  (f k : ℂ) / (2*(k : ℂ)+1) / (pair k 0)^4

noncomputable def kernel (k : ℕ) (a b : ℂ) : ℂ :=
  base k * (pair k a * pair k (2*a) * pair k b * pair k (2*b)) *
    (tail k (a+b) * tail k (a-b))

def weight (x a b : ℂ) : ℂ :=
  (2*x+1)*(92*x^3+54*x^2+12*x+1-(44*x+10)*(a^2+b^2)) + 64*a^2*b^2

noncomputable def term (k : ℕ) (a b : ℂ) : ℂ := kernel k a b * weight k a b

noncomputable def series (a b : ℂ) : ℂ := ∑' k, term k a b

lemma castNatHalf_re (k : ℕ) : (((k : ℂ)+1/2)).re = (k : ℝ)+1/2 := by norm_num

lemma castNatHalf_ne (k : ℕ) : (k : ℂ)+1/2 ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  rw [castNatHalf_re] at hh
  simp at hh
  linarith [Nat.cast_nonneg (α := ℝ) k]

lemma pair_zero_pos (k : ℕ) : ∃ x : ℝ, 0 < x ∧ pair k 0 = x := by
  refine ⟨∏ j ∈ Finset.range k, ((j : ℝ)+1/2)^2, Finset.prod_pos (fun _ _ => by positivity), ?_⟩
  simp [pair, Complex.ofReal_prod]

lemma pair_zero_ne (k : ℕ) : pair k 0 ≠ 0 := by
  obtain ⟨x,hx,he⟩ := pair_zero_pos k
  exact he ▸ Complex.ofReal_ne_zero.mpr hx.ne'

lemma pair_succ (k : ℕ) (z : ℂ) :
    pair (k+1) z = pair k z * (((k : ℂ)+1/2)^2-z^2) := by
  simp [pair, Finset.prod_range_succ]

lemma pair_shift (k : ℕ) (z : ℂ) :
    ((k : ℂ)-1/2-z)*pair k (z+1) = -((k : ℂ)+1/2+z)*pair k z := by
  induction k with
  | zero => simp only [Nat.cast_zero, pair, Finset.range_zero, Finset.prod_empty]; ring
  | succ k ih =>
    simp only [pair_succ, Nat.cast_succ]
    linear_combination (((k : ℂ)+1/2-z)*((k : ℂ)+3/2+z))*ih

lemma tail_even (k : ℕ) (z : ℂ) : tail k (-z) = tail k z := by
  unfold tail
  rw [← sub_eq_add_neg, sub_neg_eq_add, mul_right_comm]

lemma tail_shift (k : ℕ) (z : ℂ) :
    ((k : ℂ)+1+z)*tail k (z+1) = ((k : ℂ)-z)*tail k z := by
  unfold tail
  rw [show (k : ℂ)+1+(z+1) = ((k : ℂ)+1+z)+1 by ring,
    show (k : ℂ)+1-(z+1) = (k : ℂ)-z by ring,
    show (k : ℂ)+1-z = ((k : ℂ)-z)+1 by ring]
  conv_lhs => rw [show ∀ c A D : ℂ, c*(A*((Gamma (c+1))⁻¹)*D) =
    A*(c*(Gamma (c+1))⁻¹)*D by intros; ring]
  conv_rhs => rw [show ∀ c A D : ℂ, c*(A*D*(Gamma (c+1))⁻¹) =
    A*D*(c*(Gamma (c+1))⁻¹) by intros; ring]
  rw [← one_div_Gamma_eq_self_mul_one_div_Gamma_add_one,
    ← one_div_Gamma_eq_self_mul_one_div_Gamma_add_one]

lemma tail_succ (k : ℕ) (z : ℂ) :
    (((k : ℂ)+1)^2-z^2)*tail (k+1) z = ((k : ℂ)+1)^2 * tail k z := by
  unfold tail
  simp only [Nat.cast_succ, Nat.factorial_succ, Nat.cast_mul]
  rw [show (k : ℂ)+1+1+z = ((k : ℂ)+1+z)+1 by ring,
    show (k : ℂ)+1+1-z = ((k : ℂ)+1-z)+1 by ring]
  calc
    _ = (((k : ℂ)+1)*(k.factorial : ℂ))^2 *
        (((k : ℂ)+1+z)*(Gamma (((k : ℂ)+1+z)+1))⁻¹) *
        (((k : ℂ)+1-z)*(Gamma (((k : ℂ)+1-z)+1))⁻¹) := by ring
    _ = _ := by
      rw [← one_div_Gamma_eq_self_mul_one_div_Gamma_add_one,
        ← one_div_Gamma_eq_self_mul_one_div_Gamma_add_one]
      ring

def halfAux (x a : ℂ) : ℂ := (x-1/2-a)*(x-1/2-2*a)*(x-3/2-2*a)
def plusAux (x a b : ℂ) : ℂ := (x+1+a)^2-b^2
def minusAux (x a b : ℂ) : ℂ := (x-a)^2-b^2

def numerator (x a b : ℂ) : ℂ :=
  (((x+1/2)^2-a^2)*((x+1/2)^2-4*a^2))*(((x+1/2)^2-b^2)*((x+1/2)^2-4*b^2))

def denominator (x a b : ℂ) : ℂ :=
  (x+3/2)*(x+1)*(x+5/6)*(x+7/6)*plusAux x a b*minusAux (x+1) a b

def shiftRatio (x a b : ℂ) : ℂ :=
  -(x+1/2+a)*(x+1/2+2*a)*(x+3/2+2*a)*minusAux x a b / (halfAux x a*plusAux x a b)

def cert (x a b : ℂ) : ℂ :=
  (432*x-216)*x*(x+1/2)*(x^2-1/36)*minusAux x a b / halfAux x a

lemma cert_zero (a b : ℂ) : cert 0 a b = 0 := by simp [cert]

lemma cert_algebra (x a b : ℂ) (h₀ : halfAux x a ≠ 0) (h₁ : halfAux (x+1) a ≠ 0)
    (h₂ : plusAux x a b ≠ 0) (h₃ : denominator x a b ≠ 0) :
    ((4/27 : ℂ)*numerator x a b / denominator x a b)*cert (x+1) a b - cert x a b =
      shiftRatio x a b * weight x (a+1) b - weight x a b := by
  have hm : minusAux (x+1) a b ≠ 0 := by
    intro he; apply h₃; simp [denominator, he]
  have hfac : (x+3/2)*(x+1)*(x+5/6)*(x+7/6)*minusAux (x+1) a b ≠ 0 := by
    intro he; apply h₃
    unfold denominator
    rw [mul_right_comm, he, zero_mul]
  have haz : x-1/2-2*a ≠ 0 := by intro he; apply h₀; unfold halfAux; rw [he, mul_zero, zero_mul]
  have hpa : x+1/2-a ≠ 0 := by
    intro he; apply h₁
    have : x+1-1/2-a = 0 := by linear_combination he
    unfold halfAux
    rw [this, zero_mul, zero_mul]
  have hpaa : x+1/2-2*a ≠ 0 := by
    intro he; apply h₁
    have : x+1-1/2-2*a = 0 := by linear_combination he
    unfold halfAux
    rw [this, mul_zero, zero_mul]
  have hcancel : (4/27 : ℂ)*numerator x a b / denominator x a b * cert (x+1) a b =
      (4/27 : ℂ)*(432*(x+1)-216)*(x+1/2+a)*(x+1/2+2*a)*
        ((x+1/2)^2-b^2)*((x+1/2)^2-4*b^2) / ((x-1/2-2*a)*plusAux x a b) := by
    have hden : denominator x a b =
        ((x+3/2)*(x+1)*(x+5/6)*(x+7/6)*minusAux (x+1) a b)*plusAux x a b := by
      unfold denominator
      ring
    have hcert : cert (x+1) a b =
        (432*(x+1)-216)*((x+3/2)*(x+1)*(x+5/6)*(x+7/6)*minusAux (x+1) a b) /
          ((x+1/2-a)*(x+1/2-2*a)*(x-1/2-2*a)) := by
      unfold cert halfAux
      congr 1 <;> ring
    have hnum : numerator x a b =
        ((x+1/2+a)*(x+1/2+2*a)*((x+1/2)^2-b^2)*((x+1/2)^2-4*b^2))*
          ((x+1/2-a)*(x+1/2-2*a)) := by unfold numerator; ring
    rw [hden, hcert, hnum]
    generalize x-1/2-2*a = d at haz ⊢
    generalize x+1/2-a = e at hpa ⊢
    generalize x+1/2-2*a = g at hpaa ⊢
    generalize (x+3/2)*(x+1)*(x+5/6)*(x+7/6)*minusAux (x+1) a b = F at hfac ⊢
    field_simp [hfac, h₂, haz, hpa, hpaa]
  rw [hcancel, cert, shiftRatio]
  generalize he : x-1/2-2*a = d at haz ⊢
  field_simp [h₀, h₂, haz]
  rw [← he]
  unfold halfAux plusAux minusAux weight
  ring

private lemma nat_add_nonzero (k : ℕ) {r : ℝ} (hr : 0 < r) : (k : ℂ)+(r : ℂ) ≠ 0 := by
  rw [← ofReal_natCast, ← ofReal_add]
  exact ofReal_ne_zero.mpr (by positivity)

lemma base_succ (k : ℕ) :
    ((k : ℂ)+3/2)*((k : ℂ)+1)^5*((k : ℂ)+5/6)*((k : ℂ)+7/6)*base (k+1) =
      (4/27 : ℂ)*base k := by
  let x : ℂ := k
  have hx (r : ℝ) (hr : 0 < r) : x+(r : ℂ) ≠ 0 := nat_add_nonzero k hr
  have h1 : x+1 ≠ 0 := by simpa using hx 1 (by norm_num)
  have h3 : x+3/2 ≠ 0 := by simpa only [ofReal_div, ofReal_ofNat] using hx (3/2) (by norm_num)
  have h5 : x+5/6 ≠ 0 := by simpa only [ofReal_div, ofReal_ofNat] using hx (5/6) (by norm_num)
  have h7 : x+7/6 ≠ 0 := by simpa only [ofReal_div, ofReal_ofNat] using hx (7/6) (by norm_num)
  have hf := congrArg Complex.ofReal (f_succ k)
  push_cast at hf
  change (f (k+1) : ℂ) = _ at hf
  change ((f (k+1) : ℂ)) = (f k : ℂ) * (2*x+1)^7 /
    (24*(x+1)^5*(6*x+5)*(6*x+7)) at hf
  have hhalf : x+1/2 ≠ 0 := castNatHalf_ne k
  have hp : pair k 0 ≠ 0 := pair_zero_ne k
  unfold base
  rw [hf, pair_succ]
  simp only [Nat.cast_succ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  change (x+3/2)*(x+1)^5*(x+5/6)*(x+7/6)*
      ((f k : ℂ)*(2*x+1)^7/(24*(x+1)^5*(6*x+5)*(6*x+7))/(2*(x+1)+1)/
        (pair k 0*(x+1/2)^2)^4) = (4/27)*((f k : ℂ)/(2*x+1)/(pair k 0)^4)
  rw [show 2*x+1 = 2*(x+1/2) by ring, show 2*(x+1)+1 = 2*(x+3/2) by ring,
    show 6*x+5 = 6*(x+5/6) by ring, show 6*x+7 = 6*(x+7/6) by ring]
  generalize x+1/2 = A at hhalf ⊢
  generalize x+1 = B at h1 ⊢
  generalize x+3/2 = C at h3 ⊢
  generalize x+5/6 = D at h5 ⊢
  generalize x+7/6 = E at h7 ⊢
  field_simp [h1, h3, h5, h7, hhalf, hp]
  ring

lemma kernel_succ (k : ℕ) (a b : ℂ) :
    denominator k a b * kernel (k+1) a b = (4/27 : ℂ)*numerator k a b * kernel k a b := by
  let x : ℂ := k
  let p := fun k => pair k a * pair k (2*a) * pair k b * pair k (2*b)
  let t := fun k => tail k (a+b) * tail k (a-b)
  have hp : p (k+1) = numerator x a b * p k := by
    simp only [p, pair_succ, numerator, x]
    ring
  have ht : ((x+1)^2-(a+b)^2)*((x+1)^2-(a-b)^2)*t (k+1) = (x+1)^4*t k := by
    change _ * (_ * _) = _ * (_ * _)
    rw [show ∀ A B C D : ℂ, A*B*(C*D) = (A*C)*(B*D) by intros; ring]
    rw [tail_succ, tail_succ]
    ring
  have hd : plusAux x a b*minusAux (x+1) a b = ((x+1)^2-(a+b)^2)*((x+1)^2-(a-b)^2) := by
    unfold plusAux minusAux
    ring
  have hx : x+1 ≠ 0 := by simpa using nat_add_nonzero k (r := 1) (by norm_num)
  apply mul_left_cancel₀ (pow_ne_zero 4 hx)
  calc
    _ = (((x+3/2)*(x+1)^5*(x+5/6)*(x+7/6))*base (k+1)) *
        (p (k+1) * (((x+1)^2-(a+b)^2)*((x+1)^2-(a-b)^2)*t (k+1))) := by
      change _ * (denominator x a b * (base (k+1) * p (k+1) * t (k+1))) = _
      unfold denominator
      rw [← hd]
      ring
    _ = _ := by
      rw [base_succ, hp, ht]
      change _ = (x+1)^4*((4/27)*numerator x a b*(base k*p k*t k))
      ring

lemma kernel_shift (k : ℕ) (a b : ℂ) :
    (halfAux k a * plusAux k a b)*kernel k (a+1) b =
      -((k : ℂ)+1/2+a)*((k : ℂ)+1/2+2*a)*((k : ℂ)+3/2+2*a)*
        minusAux k a b * kernel k a b := by
  let x : ℂ := k
  have h2 : (x-1/2-2*a)*(x-3/2-2*a)*pair k (2*(a+1)) =
      (x+1/2+2*a)*(x+3/2+2*a)*pair k (2*a) := by
    have h := pair_shift k (2*a+1)
    change (x-1/2-(2*a+1))*pair k (2*a+1+1) = -(x+1/2+(2*a+1))*pair k (2*a+1) at h
    rw [show x-1/2-(2*a+1) = x-3/2-2*a by ring,
      show 2*a+1+1 = 2*(a+1) by ring, show x+1/2+(2*a+1) = x+3/2+2*a by ring] at h
    rw [mul_assoc, h]
    rw [show ∀ A B C : ℂ, A*(-B*C) = -B*(A*C) by intros; ring]
    rw [pair_shift]
    ring
  have ht : plusAux x a b * (tail k ((a+1)+b)*tail k ((a+1)-b)) =
      minusAux x a b*(tail k (a+b)*tail k (a-b)) := by
    unfold plusAux minusAux
    rw [show a+1+b = (a+b)+1 by ring, show a+1-b = (a-b)+1 by ring]
    calc
      _ = ((x+1+(a+b))*tail k ((a+b)+1))*((x+1+(a-b))*tail k ((a-b)+1)) := by ring
      _ = _ := by rw [tail_shift, tail_shift]; ring
  unfold kernel
  change (halfAux x a*plusAux x a b)*_ = _
  calc
    _ = base k * (((x-1/2-a)*pair k (a+1)) *
        ((x-1/2-2*a)*(x-3/2-2*a)*pair k (2*(a+1))) * pair k b * pair k (2*b)) *
        (plusAux x a b*(tail k ((a+1)+b)*tail k ((a+1)-b))) := by unfold halfAux; ring
    _ = _ := by rw [pair_shift, h2, ht]; ring

lemma kernel_even (k : ℕ) (a b : ℂ) : kernel k (-a) b = kernel k a b := by
  have hp (z : ℂ) : pair k (-z) = pair k z := by simp [pair]
  simp only [kernel, mul_neg, hp, show -a+b = -(a-b) by ring,
    show -a-b = -(a+b) by ring, tail_even]
  ring

end

end MO487145

/- Euler’s sine product controls the growth of the Gamma tails and the finite products together. -/

namespace MO487145

noncomputable section

open OMA.S_mo_487145 Complex Filter Function Set
open scoped Topology BigOperators

lemma tail_diff (k : ℕ) : Differentiable ℂ (tail k) := by
  unfold tail
  exact ((differentiable_one_div_Gamma.comp (by fun_prop)).const_mul _).mul
    (differentiable_one_div_Gamma.comp (by fun_prop))

lemma tail_zero_eq (z : ℂ) (hz : z ≠ 0) : tail 0 z = sin (Real.pi*z)/(Real.pi*z) := by
  simp only [tail, Nat.factorial_zero, Nat.cast_zero, Nat.cast_one, one_pow, zero_add, one_mul]
  rw [add_comm 1 z, Gamma_add_one z hz, ← mul_inv, mul_assoc, Gamma_mul_Gamma_one_sub,
    div_eq_mul_inv, ← mul_assoc, mul_inv, inv_inv]
  ring

def realFactor (r : ℝ) (j : ℕ) : ℝ := 1 + r^2/((j : ℝ)+1)^2
def realProd (r : ℝ) (k : ℕ) : ℝ := ∏ j ∈ Finset.range k, realFactor r j

lemma realFactor_ge_one (r : ℝ) (j : ℕ) : 1 ≤ realFactor r j := by
  unfold realFactor
  exact le_add_of_nonneg_right (by positivity)

lemma realProd_nonneg (r : ℝ) (k : ℕ) : 0 ≤ realProd r k :=
  Finset.prod_nonneg fun j _ => zero_le_one.trans (realFactor_ge_one r j)

lemma realProd_pos (r : ℝ) (k : ℕ) : 0 < realProd r k :=
  Finset.prod_pos fun j _ => zero_lt_one.trans_le (realFactor_ge_one r j)

lemma realProd_tendsto {r : ℝ} (hr : 0 < r) : Tendsto (realProd r) atTop
    (𝓝 (Real.sinh (Real.pi*r)/(Real.pi*r))) := by
  have hz : (r : ℂ)*I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hr.ne') I_ne_zero
  have h := continuous_re.continuousAt.tendsto.comp (tendsto_euler_sin_prod' hz)
  have hfun (n : ℕ) : (∏ j ∈ Finset.range n, (1+sineTerm ((r : ℂ)*I) j)) =
      (realProd r n : ℂ) := by
    rw [realProd, ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [realFactor, ofReal_add, ofReal_one, ofReal_div, ofReal_pow, ofReal_natCast,
      sineTerm, mul_pow, I_sq]
    ring
  have hlim : sin (↑Real.pi*((r : ℂ)*I))/(↑Real.pi*((r : ℂ)*I)) =
      ((Real.sinh (Real.pi*r)/(Real.pi*r) : ℝ) : ℂ) := by
    rw [← mul_assoc, sin_mul_I, mul_div_mul_right _ _ I_ne_zero, ← ofReal_mul,
      ← ofReal_sinh, ← ofReal_div]
  simpa only [comp_def, hfun, hlim, ofReal_re] using h

lemma realProd_le_exp {r : ℝ} (hr : 1 ≤ r) (k : ℕ) : realProd r k ≤ Real.exp (Real.pi*r) := by
  have hπ : 1 ≤ Real.pi*r := one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hr
  have ht := (realProd_tendsto (zero_lt_one.trans_le hr)).comp (tendsto_add_atTop_nat k)
  have hle : realProd r k ≤ Real.sinh (Real.pi*r)/(Real.pi*r) := by
    have hp (n : ℕ) : 1 ≤ ∏ j ∈ Finset.range n, realFactor r (k+j) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ]
        exact one_le_mul_of_one_le_of_one_le ih (realFactor_ge_one _ _)
    apply ge_of_tendsto ht
    refine Eventually.of_forall fun n => ?_
    change realProd r k ≤ realProd r (n+k)
    have hprod : realProd r (n+k) = realProd r k * ∏ j ∈ Finset.range n, realFactor r (k+j) := by
      rw [add_comm n k, realProd, Finset.prod_range_add]
      rfl
    rw [hprod]
    exact le_mul_of_one_le_right (realProd_nonneg r k) (hp n)
  apply hle.trans
  refine (div_le_iff₀ (zero_lt_one.trans_le hπ)).2 ?_
  calc
    Real.sinh (Real.pi*r) ≤ Real.exp (Real.pi*r) := by
      rw [Real.sinh_eq]
      linarith [Real.exp_pos (Real.pi*r), Real.exp_pos (-(Real.pi*r))]
    _ ≤ _ := le_mul_of_one_le_right (Real.exp_pos _).le hπ

lemma tail_mul_product (k : ℕ) (z : ℂ) :
    (∏ j ∈ Finset.range k, (1+sineTerm z j))*tail k z = tail 0 z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_assoc, ← ih]
    congr 1
    have hn : ((k : ℂ)+1)^2 ≠ 0 := pow_ne_zero _ (by simpa using nat_add_nonzero k (r := 1) (by norm_num))
    apply mul_left_cancel₀ hn
    calc
      _ = (((k : ℂ)+1)^2-z^2)*tail (k+1) z := by
        unfold sineTerm
        rw [← mul_assoc]
        field_simp [hn]
        ring
      _ = _ := tail_succ k z

lemma complexFactor_norm_le {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (j : ℕ) :
    ‖1+sineTerm z j‖ ≤ realFactor r j := by
  have hn : ‖(j : ℂ)+1‖ = (j : ℝ)+1 := by
    rw [← ofReal_natCast, ← ofReal_one, ← ofReal_add, norm_real, Real.norm_of_nonneg (by positivity)]
  apply (norm_add_le _ _).trans
  simp only [norm_one, sineTerm, norm_div, norm_neg, norm_pow, hn, realFactor]
  gcongr

lemma tail_bound_of_im {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hi : z.im ≠ 0) (hr : 1 ≤ r) (k : ℕ) :
    realProd r k * ‖tail k z‖ ≤ Real.exp (Real.pi*r) := by
  let F (j : ℕ) := 1+sineTerm z j
  have hz0 : z ≠ 0 := fun h => hi (by simp [h])
  have hzI : z ∈ integerComplement := by
    intro ⟨m, hm⟩
    exact hi (by rw [← hm, intCast_im])
  have hprod : (∏ j ∈ Finset.range k, F j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => sineTerm_ne_zero hzI j
  have ht : Tendsto (fun n : ℕ => ∏ j ∈ Finset.range n, F (k+j)) atTop (𝓝 (tail k z)) := by
    have hu := ((tendsto_euler_sin_prod' hz0).comp (tendsto_add_atTop_nat k)).div_const
      (∏ j ∈ Finset.range k, F j)
    have he : sin (Real.pi*z)/(Real.pi*z)/(∏ j ∈ Finset.range k, F j) = tail k z := by
      rw [← tail_zero_eq z hz0, ← tail_mul_product k z]
      exact mul_div_cancel_left₀ _ hprod
    rw [he] at hu
    apply hu.congr fun n => ?_
    change (∏ j ∈ Finset.range (n+k), F j)/(∏ j ∈ Finset.range k, F j) = _
    rw [add_comm n k, Finset.prod_range_add, mul_div_cancel_left₀ _ hprod]
  apply le_of_tendsto (ht.norm.const_mul (realProd r k))
  refine Eventually.of_forall fun n => ?_
  calc
    _ ≤ realProd r k * ∏ j ∈ Finset.range n, realFactor r (k+j) := by
      apply mul_le_mul_of_nonneg_left _ (realProd_nonneg r k)
      rw [norm_prod]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => complexFactor_norm_le hz (k+j)
    _ = realProd r (k+n) := (Finset.prod_range_add _ _ _).symm
    _ ≤ _ := realProd_le_exp hr (k+n)

lemma tail_bound {z : ℂ} {r : ℝ} (hz : ‖z‖ < r) (hr : 1 ≤ r) (k : ℕ) :
    realProd r k * ‖tail k z‖ ≤ Real.exp (Real.pi*r) := by
  by_cases hi : z.im = 0
  · let s := {w : ℂ | realProd r k * ‖tail k w‖ ≤ Real.exp (Real.pi*r)}
    have hs : IsClosed s := isClosed_le (continuous_const.mul (tail_diff k).continuous.norm) continuous_const
    have hz' : z ∈ closure {w : ℂ | 0 < w.im} := by
      rw [closure_setOfPred_lt_im]
      simp [hi]
    have hu : IsOpen (Metric.ball (0 : ℂ) r) := Metric.isOpen_ball
    have hzb : z ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hm : z ∈ closure ({w : ℂ | 0 < w.im} ∩ Metric.ball (0 : ℂ) r) :=
      by rw [inter_comm]; exact hu.inter_closure ⟨hzb, hz'⟩
    apply hs.closure_subset_iff.mpr ?_ hm
    intro w hw
    exact tail_bound_of_im (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw.2))
      (ne_of_gt hw.1) hr k
  · exact tail_bound_of_im hz.le hi hr k

lemma pair_bound {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (k : ℕ) :
    ‖pair k z / pair k 0‖ ≤ (1+4*r^2)*realProd r k := by
  have hstep (j : ℕ) : ‖(((j : ℂ)+1/2)^2-z^2)‖/‖((j : ℂ)+1/2)^2‖ ≤
      1+r^2/((j : ℝ)+1/2)^2 := by
    have hh : ‖(j : ℂ)+1/2‖ = (j : ℝ)+1/2 := by
      have he : (j : ℂ)+1/2 = (((j : ℝ)+1/2 : ℝ) : ℂ) := by push_cast; ring
      rw [he, norm_real, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (‖((j : ℂ)+1/2)^2‖+‖z^2‖)/‖((j : ℂ)+1/2)^2‖ := by
        gcongr
        exact norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_pow, norm_pow, hh, add_div, div_self (by positivity : ((j : ℝ)+1/2)^2 ≠ 0)]
        gcongr
  calc
    _ ≤ ∏ j ∈ Finset.range k, (1+r^2/((j : ℝ)+1/2)^2) := by
      simp only [pair, norm_div, norm_prod, zero_pow (by decide : 2 ≠ 0), sub_zero]
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => hstep j
    _ ≤ _ := by
      cases k with
      | zero => simp [realProd]; positivity
      | succ k =>
        rw [Finset.prod_range_succ', Nat.cast_zero]
        have he : 1+r^2/(0+1/2)^2 = 1+4*r^2 := by ring
        rw [he, mul_comm (1+4*r^2)]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc
          _ ≤ realProd r k := by
            refine Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => ?_
            simp only [Nat.cast_succ, realFactor]
            have h : (j : ℝ)+1 ≤ (j : ℝ)+1+1/2 := by linarith
            have hp : 0 < ((j : ℝ)+1)^2 := by positivity
            exact add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg r) hp
              (pow_le_pow_left₀ (by positivity) h 2))
          _ ≤ realProd r (k+1) := by
            have he : realProd r (k+1) = realProd r k * realFactor r k := Finset.prod_range_succ _ _
            rw [he]
            exact le_mul_of_one_le_right (realProd_nonneg r k) (realFactor_ge_one r k)

lemma kernel_norm_bound (k : ℕ) (a b : ℂ) {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ s) (hab : ‖a‖+‖b‖ < r) :
    ‖kernel k a b‖ ≤ (4/27 : ℝ)^k *
      ((1+16*r^2)^2*Real.exp (3*Real.pi*r)*((1+16*s^2)^2*Real.exp (3*Real.pi*s))) := by
  have huv : ‖a+b‖ < r := (norm_add_le a b).trans_lt hab
  have huw : ‖a-b‖ < 2*r := (norm_sub_le a b).trans_lt (by linarith)
  have hra : ‖(2:ℂ)*a‖ ≤ 2*r := by rw [norm_mul, norm_ofNat]; gcongr
  have hsb : ‖(2:ℂ)*b‖ ≤ 2*s := by rw [norm_mul, norm_ofNat]; gcongr
  have hpair (z : ℂ) (R : ℝ) (p : 1 ≤ R) (h : ‖z‖ ≤ R) :
      ‖pair k z / pair k 0‖ ≤ (1+4*R^2)*Real.exp (Real.pi*R) :=
    (pair_bound h k).trans (mul_le_mul_of_nonneg_left (realProd_le_exp p k) (by positivity))
  have hpairtail (z w : ℂ) (R : ℝ) (p : 1 ≤ R) (h : ‖z‖ ≤ R) (hw : ‖w‖ < R) :
      ‖pair k z / pair k 0‖ * ‖tail k w‖ ≤ (1+4*R^2)*Real.exp (Real.pi*R) := by
    calc
      _ ≤ ((1+4*R^2)*realProd R k)*‖tail k w‖ := by gcongr; exact pair_bound h k
      _ = (1+4*R^2)*(realProd R k*‖tail k w‖) := by ring
      _ ≤ _ := by gcongr; exact tail_bound hw p k
  have hbase : ‖(f k : ℂ)/(2*(k : ℂ)+1)‖ ≤ (4/27 : ℝ)^k := by
    have hn : ‖2*(k : ℂ)+1‖ = 2*(k : ℝ)+1 := by
      have he : (2*(k : ℂ)+1) = ((2*(k : ℝ)+1 : ℝ) : ℂ) := by push_cast; ring
      rw [he, norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_div, norm_real, Real.norm_of_nonneg (f_nonneg k), hn]
    exact (div_le_self (f_nonneg k) (by linarith [Nat.cast_nonneg (α := ℝ) k] : 1 ≤ 2*(k : ℝ)+1)).trans
      (f_le_geometric k)
  have he : kernel k a b = ((f k : ℂ)/(2*(k : ℂ)+1)) *
      ((pair k a/pair k 0)*tail k (a+b)) * ((pair k (2*a)/pair k 0)*tail k (a-b)) *
      (pair k b/pair k 0) * (pair k (2*b)/pair k 0) := by
    unfold kernel base
    ring
  rw [he]
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  calc
    _ ≤ (4/27 : ℝ)^k * ((1+4*r^2)*Real.exp (Real.pi*r)) *
        ((1+4*(2*r)^2)*Real.exp (Real.pi*(2*r))) *
        ((1+4*s^2)*Real.exp (Real.pi*s)) * ((1+4*(2*s)^2)*Real.exp (Real.pi*(2*s))) := by
      gcongr
      · simpa only [norm_mul] using hpairtail a (a+b) r hr ha huv
      · simpa only [norm_mul] using hpairtail (2*a) (a-b) (2*r) (by linarith) hra huw
      · exact hpair b s hs hb
      · exact hpair (2*b) (2*s) (by linarith) hsb
    _ ≤ _ := by
      have hr' : 1+4*r^2 ≤ 1+16*r^2 := by nlinarith [sq_nonneg r]
      have hs' : 1+4*s^2 ≤ 1+16*s^2 := by nlinarith [sq_nonneg s]
      have hr₀ : 1+4*(2*r)^2 = 1+16*r^2 := by ring
      have hs₀ : 1+4*(2*s)^2 = 1+16*s^2 := by ring
      have her : Real.pi*r + Real.pi*(2*r) = 3*Real.pi*r := by ring
      have hes : Real.pi*s + Real.pi*(2*s) = 3*Real.pi*s := by ring
      rw [hr₀, hs₀, ← her, ← hes, Real.exp_add, Real.exp_add, pow_two, pow_two]
      calc
        _ ≤ (4/27 : ℝ)^k * ((1+16*r^2)*Real.exp (Real.pi*r)) *
            ((1+16*r^2)*Real.exp (Real.pi*(2*r))) *
            ((1+16*s^2)*Real.exp (Real.pi*s)) * ((1+16*s^2)*Real.exp (Real.pi*(2*s))) := by
          gcongr <;> nlinarith
        _ = _ := by ring

end

end MO487145

/- The geometric coefficient bound gives local uniform convergence. -/

namespace MO487145

noncomputable section

open OMA.S_mo_487145 Complex Filter Function Set
open scoped Topology BigOperators

lemma norm_cast_add (k : ℕ) (v : ℂ) : ‖(k : ℂ)+v‖ ≤ ((k : ℝ)+1)*(1+‖v‖) := by
  calc
    _ ≤ (k : ℝ)+‖v‖ := by simpa using norm_add_le (k : ℂ) v
    _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (norm_nonneg v)]

lemma weight_norm_le (k : ℕ) (a b : ℂ) {r : ℝ} (hr : 1 ≤ r) (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖weight k a b‖ ≤ 1000*r^4*((k : ℝ)+1)^4 := by
  let x := (k : ℝ)+1
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have h₁ : ‖2*(k : ℂ)+1‖ ≤ 2*x := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_ofNat, norm_natCast, norm_one]
    dsimp [x]; linarith
  have h₂ : ‖44*(k : ℂ)+10‖ ≤ 44*x := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_ofNat, norm_natCast]
    dsimp [x]; linarith
  have h₃ : ‖a^2+b^2‖ ≤ 2*r^2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, norm_pow, two_mul]
    gcongr
  have h₄ : ‖92*(k : ℂ)^3+54*(k : ℂ)^2+12*(k : ℂ)+1‖ ≤ 159*x^3 := by
    calc
      _ ≤ 92*(k : ℝ)^3+54*(k : ℝ)^2+12*(k : ℝ)+1 := by
        grw [norm_add_le, norm_add_le, norm_add_le]
        simp [norm_pow]
      _ ≤ _ := by
        dsimp [x]
        have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith [sq_nonneg (k : ℝ), pow_nonneg hk 3]
  have h₅ : ‖64*a^2*b^2‖ ≤ 64*r^4 := by
    simp only [norm_mul, norm_ofNat, norm_pow]
    rw [show 64*r^4 = 64*r^2*r^2 by ring]
    gcongr
  have h₆ : x*r^2 ≤ (r*x)^3 := by
    have hR : r^2 ≤ r^3 := pow_le_pow_right₀ hr (by norm_num)
    have hX : x^1 ≤ x^3 := pow_le_pow_right₀ hx (by norm_num)
    have h : r^2*x ≤ r^3*x^3 :=
      mul_le_mul hR (by simpa only [pow_one] using hX) (by linarith) (by positivity)
    nlinarith only [h, mul_pow r x 3]
  have h₇ : x^3 ≤ (r*x)^3 := by
    gcongr
    exact le_mul_of_one_le_left (by linarith) hr
  have h₈ : x*(r*x)^3 ≤ r^4*x^4 := by
    calc
      _ ≤ (r*x)*(r*x)^3 := by gcongr; exact le_mul_of_one_le_left (by linarith) hr
      _ = _ := by ring
  have h₉ : r^4 ≤ r^4*x^4 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx)
  unfold weight
  calc
    _ ≤ ‖2*(k : ℂ)+1‖ * (‖92*(k : ℂ)^3+54*(k : ℂ)^2+12*(k : ℂ)+1‖ +
        ‖44*(k : ℂ)+10‖ * ‖a^2+b^2‖) + ‖64*a^2*b^2‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      gcongr
      exact (norm_sub_le _ _).trans_eq (by rw [norm_mul])
    _ ≤ (2*x)*(159*x^3+44*x*(2*r^2))+64*r^4 := by gcongr
    _ ≤ 1000*r^4*x^4 := by
      have hsum : 159*x^3+44*x*(2*r^2) ≤ 247*(r*x)^3 := by nlinarith only [h₆,h₇]
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*x)
      nlinarith only [hmul,h₈,h₉,show 0 ≤ r^4*x^4 by positivity]

def envelope (k : ℕ) : ℝ := ((k : ℝ)+1)^4*(4/27 : ℝ)^k
def growth (r s : ℝ) : ℝ := 289000 * r^8 * Real.exp (3*Real.pi*r) *
  ((1+16*s^2)^2*Real.exp (3*Real.pi*s))

lemma envelope_summable : Summable envelope := by
  have hb : ‖(4/27 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  have hs : Summable (fun k : ℕ => (((k+1 : ℕ) : ℝ)^4 * (4/27 : ℝ)^(k+1))) :=
    (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ)^4 * (4/27 : ℝ)^k) 1).2
      (summable_pow_mul_geometric_of_norm_lt_one 4 hb)
  refine (hs.mul_left (27/4 : ℝ)).congr fun k => ?_
  unfold envelope
  push_cast
  rw [pow_succ]
  ring

lemma term_norm_bound (k : ℕ) (a b : ℂ) {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hb : ‖b‖ ≤ s) (hab : ‖a‖+‖b‖ < r) :
    ‖term k a b‖ ≤ growth r s * envelope k := by
  have ha' : ‖a‖ ≤ r := by linarith [norm_nonneg b]
  have hb' : ‖b‖ ≤ r := by linarith [norm_nonneg a]
  have hR : 1+16*r^2 ≤ 17*r^2 := by nlinarith
  unfold term growth envelope
  rw [norm_mul]
  calc
    _ ≤ ((4/27 : ℝ)^k * ((1+16*r^2)^2*Real.exp (3*Real.pi*r)*((1+16*s^2)^2*Real.exp (3*Real.pi*s)))) *
        (1000*r^4*((k : ℝ)+1)^4) :=
      mul_le_mul (kernel_norm_bound k a b hr hs ha' hb hab) (weight_norm_le k a b hr ha' hb')
        (norm_nonneg _) (by positivity)
    _ ≤ ((4/27 : ℝ)^k * ((17*r^2)^2*Real.exp (3*Real.pi*r)*((1+16*s^2)^2*Real.exp (3*Real.pi*s)))) *
        (1000*r^4*((k : ℝ)+1)^4) := by gcongr
    _ = _ := by ring

lemma term_summable (a b : ℂ) : Summable (fun k => ‖term k a b‖) := by
  let r := 1+‖a‖+‖b‖
  let s := 1+‖b‖
  refine (envelope_summable.mul_left (growth r s)).of_nonneg_of_le (fun k => norm_nonneg _) fun k => ?_
  exact term_norm_bound k a b (by dsimp [r]; linarith [norm_nonneg a,norm_nonneg b])
    (by dsimp [s]; linarith [norm_nonneg b])
    (by dsimp [s]; linarith) (by dsimp [r]; linarith)

lemma series_growth (a b : ℂ) {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hb : ‖b‖ ≤ s)
    (hab : ‖a‖+‖b‖ < r) : ‖series a b‖ ≤ growth r s * ∑' k, envelope k := by
  unfold series
  apply (norm_tsum_le_tsum_norm (term_summable a b)).trans
  rw [← tsum_mul_left]
  exact (term_summable a b).tsum_le_tsum (fun k => term_norm_bound k a b hr hs hb hab)
    (envelope_summable.mul_left _)

lemma pair_diff (k : ℕ) : Differentiable ℂ (pair k) := by
  induction k with
  | zero =>
      rw [show pair 0 = fun _ : ℂ => (1 : ℂ) by funext z; simp [pair]]
      exact differentiable_const _
  | succ k ih => simp only [show pair (k+1) = fun z => pair k z * (((k : ℂ)+1/2)^2-z^2) by
                      funext z; exact pair_succ k z]; exact ih.mul (by fun_prop)

lemma term_diff (k : ℕ) (b : ℂ) : Differentiable ℂ (fun a => term k a b) := by
  have hp := (pair_diff k).comp (f := fun a : ℂ => 2*a) (by fun_prop)
  have ht₁ := (tail_diff k).comp (f := fun a : ℂ => a+b) (by fun_prop)
  have ht₂ := (tail_diff k).comp (f := fun a : ℂ => a-b) (by fun_prop)
  have hP : Differentiable ℂ (fun a => weight k a b) := by unfold weight; fun_prop
  exact (((((pair_diff k).mul hp).mul_const (pair k b)).mul_const (pair k (2*b))).const_mul (base k)).mul
    (ht₁.mul ht₂) |>.mul hP

lemma series_diff (b : ℂ) : Differentiable ℂ (fun a => series a b) := by
  intro a
  let R := ‖a‖+1
  let r := R+‖b‖+1
  let s := ‖b‖+1
  let ball := Metric.ball (0 : ℂ) R
  have ho : IsOpen ball := Metric.isOpen_ball
  have hM : a ∈ ball := by simp [ball, R, Metric.mem_ball, dist_zero_right]
  have h := Complex.differentiableOn_tsum_of_summable_norm
    (envelope_summable.mul_left (growth r s)) (fun k => (term_diff k b).differentiableOn) ho
    (fun k z hz => term_norm_bound k z b (by dsimp [r,R]; linarith [norm_nonneg a,norm_nonneg b])
      (by dsimp [s]; linarith [norm_nonneg b])
      (by dsimp [s]; linarith) (by
        have hnorm : ‖z‖ < R := by simpa [ball, Metric.mem_ball, dist_zero_right] using hz
        dsimp [r]; linarith))
  exact h.differentiableAt (ho.mem_nhds hM)

end

end MO487145

/- Sum the telescoping certificate and extend the period by the identity theorem. -/

namespace MO487145

noncomputable section

open OMA.S_mo_487145 Complex Filter Function Set
open scoped Topology BigOperators

lemma halfAux_ne (k : ℕ) (a : ℂ) (ha : 0 < a.im) : halfAux k a ≠ 0 := by
  unfold halfAux
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
    intro h <;> have hi := congrArg im h <;>
    norm_num [sub_im, add_im, mul_im, div_ofNat_im] at hi <;> linarith

lemma plusAux_ne (k : ℕ) (a b : ℂ) (ha : |b.im| < a.im) : plusAux k a b ≠ 0 := by
  have hb := abs_lt.mp ha
  unfold plusAux
  rw [sq_sub_sq]
  refine mul_ne_zero ?_ ?_ <;> intro h <;> have hi := congrArg im h <;> simp at hi <;> linarith

lemma minusAux_ne (k : ℕ) (a b : ℂ) (ha : |b.im| < a.im) : minusAux k a b ≠ 0 := by
  have hb := abs_lt.mp ha
  unfold minusAux
  rw [sq_sub_sq]
  refine mul_ne_zero ?_ ?_ <;> intro h <;> have hi := congrArg im h <;> simp at hi <;> linarith

lemma denom_ne (k : ℕ) (a b : ℂ) (ha : |b.im| < a.im) : denominator k a b ≠ 0 := by
  unfold denominator
  refine mul_ne_zero (mul_ne_zero ?_ (plusAux_ne k a b ha)) ?_
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;>
      intro h <;> have hr := congrArg re h <;>
      norm_num at hr <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  · simpa only [Nat.cast_succ] using minusAux_ne (k+1) a b ha

lemma certificate (k : ℕ) (a b : ℂ) (ha : |b.im| < a.im) :
    term k (a+1) b - term k a b = cert (k+1 : ℕ) a b * kernel (k+1) a b - cert k a b * kernel k a b := by
  have hp := (abs_nonneg b.im).trans_lt ha
  have h₀ := halfAux_ne k a hp
  have h₁ : halfAux ((k : ℂ)+1) a ≠ 0 := by simpa using halfAux_ne (k+1) a hp
  have h₂ := plusAux_ne k a b ha
  have h₃ := denom_ne k a b ha
  have hA : kernel k (a+1) b = shiftRatio k a b * kernel k a b := by
    rw [shiftRatio, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h₀ h₂), mul_comm]
    exact kernel_shift k a b
  have hK : kernel (k+1) a b = ((4/27)*numerator k a b/denominator k a b)*kernel k a b := by
    rw [div_mul_eq_mul_div, eq_div_iff h₃, mul_comm]
    exact kernel_succ k a b
  simp only [term, Nat.cast_succ, hA, hK]
  linear_combination -(kernel k a b) * cert_algebra k a b h₀ h₁ h₂ h₃

lemma cert_norm_bound (a b : ℂ) (ha : 0 < a.im) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖cert k a b‖ ≤ C*((k : ℝ)+1)^7 := by
  let S := 2+‖a+b‖+‖a-b‖
  have hS : 1 ≤ S := by dsimp [S]; linarith [norm_nonneg (a+b), norm_nonneg (a-b)]
  refine ⟨432*S^7/a.im^3, by positivity, fun k => ?_⟩
  let x := (k : ℝ)+1
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have habs (z : ℂ) (hz : 1+‖z‖ ≤ S) : ‖(k : ℂ)+z‖ ≤ x*S :=
    (norm_cast_add k z).trans (mul_le_mul_of_nonneg_left hz hx)
  have hu : ‖(k : ℂ)‖ ≤ x*S := by
    simpa only [add_zero] using habs 0 (by simpa using hS)
  have hhalf₁ : ‖(k : ℂ)-1/2‖ ≤ x*S := by
    rw [sub_eq_add_neg]
    apply habs
    dsimp [S]
    norm_num [norm_div]
    linarith [norm_nonneg (a+b), norm_nonneg (a-b)]
  have hhalf₂ : ‖(k : ℂ)+1/2‖ ≤ x*S := by
    apply habs
    dsimp [S]
    norm_num [norm_div]
    linarith [norm_nonneg (a+b), norm_nonneg (a-b)]
  have hsix₁ : ‖(k : ℂ)-1/6‖ ≤ x*S := by
    rw [sub_eq_add_neg]
    apply habs
    dsimp [S]
    norm_num [norm_div]
    linarith [norm_nonneg (a+b), norm_nonneg (a-b)]
  have hsix₂ : ‖(k : ℂ)+1/6‖ ≤ x*S := by
    apply habs
    dsimp [S]
    norm_num [norm_div]
    linarith [norm_nonneg (a+b), norm_nonneg (a-b)]
  have hab : ‖(k : ℂ)-(a+b)‖ ≤ x*S := by
    rw [sub_eq_add_neg]; apply habs
    simp only [norm_neg]; dsimp [S]; linarith [norm_nonneg (a-b)]
  have hab' : ‖(k : ℂ)-(a-b)‖ ≤ x*S := by
    rw [sub_eq_add_neg]; apply habs
    simp only [norm_neg]; dsimp [S]; linarith [norm_nonneg (a+b)]
  have hd : a.im^3 ≤ ‖halfAux k a‖ := by
    have h₁ : a.im ≤ ‖(k : ℂ)-1/2-a‖ := by
      apply le_trans _ (abs_im_le_norm _)
      simp [sub_im, abs_of_pos ha]
    have h₂ : a.im ≤ ‖(k : ℂ)-1/2-2*a‖ := by
      apply le_trans _ (abs_im_le_norm _)
      simp [sub_im, mul_im, abs_mul, abs_of_pos ha]
      linarith
    have h₃ : a.im ≤ ‖(k : ℂ)-3/2-2*a‖ := by
      apply le_trans _ (abs_im_le_norm _)
      simp [sub_im, div_ofNat_im, mul_im, abs_mul, abs_of_pos ha]
      linarith
    rw [show a.im^3 = a.im*a.im*a.im by ring]
    simp only [halfAux, norm_mul]
    exact mul_le_mul (mul_le_mul h₁ h₂ ha.le (norm_nonneg _)) h₃ ha.le (by positivity)
  have he : cert k a b =
      (432*((k : ℂ)-1/2)*(k : ℂ)*((k : ℂ)+1/2)*((k : ℂ)-1/6)*((k : ℂ)+1/6)*
        ((k : ℂ)-(a+b))*((k : ℂ)-(a-b))) / halfAux k a := by
    unfold cert minusAux
    congr 1
    ring
  rw [he, norm_div]
  calc
    _ ≤ (432*(x*S)^7)/a.im^3 := by
      apply div_le_div₀ (by positivity) _ (by positivity) hd
      simp only [norm_mul, norm_ofNat]
      rw [show 432*(x*S)^7 = 432*(x*S)*(x*S)*(x*S)*(x*S)*(x*S)*(x*S)*(x*S) by ring]
      gcongr
    _ = _ := by ring

lemma cert_kernel_zero (a b : ℂ) (ha : 0 < a.im) :
    Tendsto (fun k : ℕ => cert k a b * kernel k a b) atTop (𝓝 0) := by
  obtain ⟨C,hC,hcert⟩ := cert_norm_bound a b ha
  let r := 1+‖a‖+‖b‖
  let s := 1+‖b‖
  let K := (1+16*r^2)^2*Real.exp (3*Real.pi*r)*((1+16*s^2)^2*Real.exp (3*Real.pi*s))
  have hbound (k : ℕ) : ‖kernel k a b‖ ≤ (4/27 : ℝ)^k*K :=
    kernel_norm_bound k a b (by dsimp [r]; linarith [norm_nonneg a,norm_nonneg b])
      (by dsimp [s]; linarith [norm_nonneg b])
      (by dsimp [r]; linarith [norm_nonneg b]) (by dsimp [s]; linarith)
      (by dsimp [r]; linarith)
  have hq : ‖(4/27 : ℝ)‖ < 1 := by norm_num
  have hs : Summable (fun k : ℕ => (((k+1 : ℕ) : ℝ)^7 * (4/27 : ℝ)^(k+1))) :=
    (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ)^7 * (4/27 : ℝ)^k) 1).2
      (summable_pow_mul_geometric_of_norm_lt_one 7 hq)
  have hs' : Summable (fun k : ℕ => (C*K)*((k : ℝ)+1)^7*(4/27 : ℝ)^k) := by
    refine (hs.mul_left ((C*K)*(27/4))).congr fun k => ?_
    push_cast
    rw [pow_succ]
    ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hs'.tendsto_atTop_zero
  rw [norm_mul]
  calc
    _ ≤ (C*((k : ℝ)+1)^7)*((4/27 : ℝ)^k*K) :=
      mul_le_mul (hcert k) (hbound k) (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma series_shift_of_im (a b : ℂ) (ha : |b.im| < a.im) : series (a+1) b = series a b := by
  have hsum (n : ℕ) : (∑ k ∈ Finset.range n, term k (a+1) b) - (∑ k ∈ Finset.range n, term k a b) =
      cert n a b * kernel n a b := by
    induction n with
    | zero => simp [cert_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linear_combination ih + certificate n a b ha
  have h := ((term_summable (a+1) b).of_norm.hasSum.tendsto_sum_nat).sub
    ((term_summable a b).of_norm.hasSum.tendsto_sum_nat)
  have h' := (cert_kernel_zero a b ((abs_nonneg b.im).trans_lt ha)).congr (fun n => (hsum n).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique h h')

lemma series_periodic (b : ℂ) : Periodic (fun a => series a b) 1 := by
  have ho : IsOpen {z : ℂ | |b.im| < z.im} := isOpen_lt continuous_const continuous_im
  let z₀ : ℂ := ((|b.im|+1 : ℝ) : ℂ)*I
  have hz₀ : z₀ ∈ {z : ℂ | |b.im| < z.im} := by simp [z₀,mul_im]
  have h₀ : AnalyticOnNhd ℂ (fun z => series (z+1) b) univ :=
    fun z _ => ((series_diff b).comp (f := fun z : ℂ => z+1) (by fun_prop)).analyticAt z
  have h₁ : AnalyticOnNhd ℂ (fun z => series z b) univ := fun z _ => (series_diff b).analyticAt z
  have hev : (fun z => series (z+1) b) =ᶠ[𝓝 z₀] (fun z => series z b) :=
    (show ∀ᶠ z in 𝓝 z₀, z ∈ {z : ℂ | |b.im| < z.im} from ho.mem_nhds hz₀).mono
      fun z hz => series_shift_of_im z b hz
  have H := h₀.eqOn_of_preconnected_of_eventuallyEq h₁ isPreconnected_univ (mem_univ z₀) hev
  exact fun z => H (mem_univ z)

lemma series_even (a b : ℂ) : series (-a) b = series a b := by
  apply tsum_congr
  intro k
  unfold term
  rw [kernel_even]
  simp [weight]

end

end MO487145

/- Descent through the puncture, adapted from proofs/Gourevitch.gourevitch_series_identity.lean. -/

namespace MO487145

noncomputable section

open Complex Filter Function Set
open scoped Topology

private theorem q_one_periodic : Periodic (Periodic.qParam 1) (1 : ℂ) := by
  intro z
  simp [Periodic.qParam, mul_add, Complex.exp_add, Complex.exp_two_pi_mul_I]

private theorem q_one_neg (z : ℂ) : Periodic.qParam 1 (-z) = (Periodic.qParam 1 z)⁻¹ := by
  simp [Periodic.qParam, Complex.exp_neg]

/-- The periodic function descends holomorphically through the puncture
when its growth toward the upper half-plane is strictly subexponential in the inverse cusp parameter. -/
theorem exists_entire_cusp {f : ℂ → ℂ} {a C : ℝ}
    (hf : Differentiable ℂ f) (hp : Periodic f (1 : ℂ)) (ha : a < 2 * Real.pi)
    (hg : ∀ z, 0 ≤ z.im → ‖f z‖ ≤ C * Real.exp (a * z.im)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ z, F (Periodic.qParam 1 z) = f z := by
  let q := Periodic.qParam 1
  let g := fun z => q z * f z
  have hgd : Differentiable ℂ g := (Periodic.differentiable_qParam (h := 1)).mul hf
  have hgp : Periodic g (1 : ℂ) := q_one_periodic.mul hp
  have hgp' : Periodic g ((1 : ℝ) : ℂ) := by simpa using hgp
  let L := comap Complex.im (atTop : Filter ℝ)
  have him : Tendsto Complex.im L atTop := tendsto_comap
  have hnotneg : ∀ᶠ z in L, 0 ≤ z.im := him.eventually (eventually_ge_atTop 0)
  have hu : Tendsto (fun z : ℂ => C * Real.exp ((a - 2 * Real.pi) * z.im)) L (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (him.const_mul_atTop_of_neg (sub_neg.mpr ha))).const_mul C)
  have hz : ZeroAtFilter L g := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun z => norm_nonneg (g z))) ?_ hu
    filter_upwards [hnotneg] with z hz
    calc
      ‖g z‖ = Real.exp (-2 * Real.pi * z.im) * ‖f z‖ := by
        simp [g, q, Periodic.norm_qParam]
      _ ≤ Real.exp (-2 * Real.pi * z.im) * (C * Real.exp (a * z.im)) :=
        mul_le_mul_of_nonneg_left (hg z hz) (Real.exp_pos _).le
      _ = C * Real.exp ((a - 2 * Real.pi) * z.im) := by
        rw [sub_mul, sub_eq_add_neg, Real.exp_add]
        ring
  let H := Periodic.cuspFunction 1 g
  have hH0 : H 0 = 0 := Periodic.cuspFunction_zero_of_zero_at_inf zero_lt_one hz
  have hHd : Differentiable ℂ H := by
    intro w
    by_cases hw : w = 0
    · subst w
      exact Periodic.differentiableAt_cuspFunction_zero zero_lt_one hgp'
        (Eventually.of_forall hgd) hz.boundedAtFilter
    · rw [← Periodic.qParam_right_inv (h := 1) one_ne_zero hw]
      exact Periodic.differentiableAt_cuspFunction one_ne_zero hgp' (hgd _)
  let F := dslope H 0
  have hFd : Differentiable ℂ F :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      hHd.differentiableOn)
  refine ⟨F, hFd, fun z => ?_⟩
  change dslope H 0 (q z) = f z
  rw [dslope_of_ne _ (Periodic.qParam_ne_zero (h := 1) z), slope_def_field, hH0, sub_zero, sub_zero]
  have hcomp : H (q z) = g z := Periodic.eq_cuspFunction one_ne_zero hgp' z
  rw [hcomp]
  exact mul_div_cancel_left₀ _ (Periodic.qParam_ne_zero (h := 1) z)

end

end MO487145

/- Evenness and the growth bound leave an affine function of the cosine. Two terminating values determine it. -/

namespace MO487145

noncomputable section

open OMA.S_mo_487145 Complex Filter Function Set
open scoped Topology BigOperators

def cosine (z : ℂ) : ℂ := cos (2*Real.pi*z)

lemma series_exp_growth (b : ℂ) : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im →
    ‖series z b‖ ≤ C*Real.exp ((3*Real.pi+1)*z.im) := by
  let s := 1+‖b‖
  let c := 2+‖b‖
  let A := 3*Real.pi+1
  let K := 289000*((1+16*s^2)^2*Real.exp (3*Real.pi*s))*(∑' k, envelope k)
  have hK : 0 ≤ K := by
    have : 0 ≤ ∑' k, envelope k := tsum_nonneg fun k => by unfold envelope; positivity
    dsimp [K]
    positivity
  refine ⟨K*40320*Real.exp (A*c), fun z hz => ?_⟩
  let w := z-(⌊z.re⌋ : ℤ)
  let r := z.im+c
  have hwr : 0 ≤ w.re := by simp [w]
  have hwr' : w.re ≤ 1 := by
    simp only [w, sub_re, intCast_re]
    linarith [Int.lt_floor_add_one z.re]
  have hwi : w.im = z.im := by simp [w]
  have hwn : ‖w‖ ≤ 1+z.im := by
    apply (norm_le_abs_re_add_abs_im _).trans
    rw [abs_of_nonneg hwr, hwi, abs_of_nonneg hz]
    linarith
  have hseries : series w b = series z b := by
    simpa [w, sub_eq_add_neg] using (series_periodic b).int_mul (-⌊z.re⌋) z
  have hR : 1 ≤ r := by dsimp [r,c]; linarith [norm_nonneg b]
  have hbound := series_growth w b (r := r) (s := s) hR (by dsimp [s]; linarith [norm_nonneg b])
    (by dsimp [s]; linarith) (by dsimp [r,c]; linarith)
  rw [← hseries]
  have hpow : r^8 ≤ 40320*Real.exp r := by
    have he := Real.pow_div_factorial_le_exp r (show 0 ≤ r by linarith) 8
    norm_num [Nat.factorial] at he
    linarith
  refine hbound.trans ?_
  calc
    _ = K*(r^8*Real.exp (3*Real.pi*r)) := by unfold growth K; ring
    _ ≤ K*((40320*Real.exp r)*Real.exp (3*Real.pi*r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) hK
    _ = _ := by
      rw [mul_assoc (40320 : ℝ), ← Real.exp_add]
      rw [show r+3*Real.pi*r = A*c+A*z.im by unfold r A; ring, Real.exp_add]
      change K*(40320*(Real.exp (A*c)*Real.exp (A*z.im))) = _
      ring

lemma q_sum_cos (z : ℂ) : Periodic.qParam 1 z + (Periodic.qParam 1 z)⁻¹ = 2*cosine z := by
  unfold Periodic.qParam cosine Complex.cos
  simp only [ofReal_one, div_one, ← exp_neg]
  rw [show 2*(Real.pi : ℂ)*z*I = 2*(Real.pi : ℂ)*I*z by ring]
  ring

lemma series_affine_cos (b : ℂ) : ∃ c d : ℂ, ∀ z, series z b = c+d*cosine z := by
  obtain ⟨C,hC⟩ := series_exp_growth b
  let Q := Periodic.qParam 1
  let F := fun z => Q z*series z b
  have hF : Differentiable ℂ F := (Periodic.differentiable_qParam (h := 1)).mul (series_diff b)
  have hper : Periodic F 1 := q_one_periodic.mul (series_periodic b)
  have hB (z : ℂ) (hz : 0 ≤ z.im) : ‖F z‖ ≤ C*Real.exp ((Real.pi+1)*z.im) := by
    calc
      _ = Real.exp (-2*Real.pi*z.im)*‖series z b‖ := by
        simp [F, Q, Periodic.norm_qParam]
      _ ≤ Real.exp (-2*Real.pi*z.im)*(C*Real.exp ((3*Real.pi+1)*z.im)) := by
        gcongr
        exact hC z hz
      _ = _ := by
        rw [show (Real.pi+1)*z.im = -2*Real.pi*z.im+(3*Real.pi+1)*z.im by ring, Real.exp_add]
        ring
  obtain ⟨H,hHd,hH⟩ := exists_entire_cusp hF hper (by linarith [Real.pi_gt_three]) hB
  have hsym (w : ℂ) (hw : w ≠ 0) : H w = w^2*H w⁻¹ := by
    let z := Periodic.invQParam 1 w
    have hz : Q z = w := Periodic.qParam_right_inv one_ne_zero hw
    have hz' : Q (-z) = w⁻¹ := (q_one_neg z).trans (congrArg Inv.inv hz)
    calc
      H w = w*series z b := by rw [← hz, hH]
      _ = w^2*H w⁻¹ := by
        have HH : H w⁻¹ = w⁻¹*series z b := by
          rw [← hz', hH]
          exact congrArg (Q (-z) * ·) (series_even z b)
        rw [HH]
        field_simp [hw]
  let L := fun w => dslope H 0 w - H 0*w
  have hLd : Differentiable ℂ L :=
    (differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      hHd.differentiableOn)).sub (differentiable_id.const_mul _)
  have hinv (w : ℂ) (hw : w ≠ 0) : L w = L w⁻¹ := by
    have hw' : w⁻¹ ≠ 0 := inv_ne_zero hw
    simp only [L, dslope_of_ne _ hw, dslope_of_ne _ hw', slope_def_field, sub_zero]
    rw [hsym w hw]
    field_simp [hw]
    ring
  let U := Metric.closedBall (0 : ℂ) 1
  have hsub : range L ⊆ L '' U := by
    rintro _ ⟨w,rfl⟩
    by_cases hw : ‖w‖ ≤ 1
    · exact ⟨w, by simpa [U, Metric.mem_closedBall, dist_zero_right] using hw, rfl⟩
    · have hn : w ≠ 0 := by rintro rfl; simp at hw
      have hi : ‖w⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp hw))
      exact ⟨w⁻¹, by simpa [U, Metric.mem_closedBall, dist_zero_right] using hi, (hinv w hn).symm⟩
  have hL (w : ℂ) : L w = L 0 :=
    hLd.apply_eq_apply_of_bounded (((isCompact_closedBall _ _).image hLd.continuous).isBounded.subset hsub) w 0
  refine ⟨L 0, 2*H 0, fun z => ?_⟩
  have hn : Q z ≠ 0 := Periodic.qParam_ne_zero (h := 1) z
  have h := hL (Q z)
  simp only [L, dslope_of_ne _ hn, slope_def_field, sub_zero] at h
  rw [hH] at h
  have he := q_sum_cos z
  change Q z + (Q z)⁻¹ = 2*cosine z at he
  rw [show 2*H 0*cosine z = H 0*(2*cosine z) by ring, ← he]
  apply (mul_left_cancel₀ hn)
  field_simp [hn] at h ⊢
  linear_combination h

lemma tail_zero_mul (z : ℂ) : (↑Real.pi*z)*tail 0 z = sin (↑Real.pi*z) := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [tail_zero_eq z hz, mul_div_cancel₀ _ (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hz)]

lemma tail_product_cos (a b : ℂ) :
    ((2 : ℂ)*Real.pi^2*(a^2-b^2))*(tail 0 (a+b)*tail 0 (a-b)) = cosine b-cosine a := by
  calc
    _ = 2*((↑Real.pi*(a+b))*tail 0 (a+b))*((↑Real.pi*(a-b))*tail 0 (a-b)) := by ring
    _ = _ := by
      rw [tail_zero_mul, tail_zero_mul]
      unfold cosine
      rw [show 2*(Real.pi : ℂ)*b = Real.pi*(a+b)-Real.pi*(a-b) by ring,
        show 2*(Real.pi : ℂ)*a = Real.pi*(a+b)+Real.pi*(a-b) by ring,
        cos_sub, cos_add]
      ring

lemma pair_zero_at_half (k : ℕ) : pair (k+1) (1/2 : ℂ) = 0 := by
  unfold pair
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ k)) (by simp)

lemma series_quarter (b : ℂ) : series (1/4) b = 3/((Real.pi : ℂ)^2)*cosine b := by
  have hw (k : ℕ) : term (k+1) (1/4) b = 0 := by
    unfold term kernel
    rw [show (2:ℂ)*(1/4)=1/2 by norm_num, pair_zero_at_half]
    simp
  have h0 : series (1/4) b = term 0 (1/4) b := by
    unfold series
    apply tsum_eq_single 0
    intro k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    exact hw j
  have hterm : term 0 (1/4) b = 6*((1/4 : ℂ)^2-b^2)*(tail 0 (1/4+b)*tail 0 (1/4-b)) := by
    simp [term, kernel, base, pair, f, weight]
    ring
  have hc : cosine (1/4) = 0 := by
    unfold cosine
    rw [show 2*(Real.pi : ℂ)*(1/4)=Real.pi/2 by ring, cos_pi_div_two]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [h0,hterm]
  have hp := tail_product_cos (1/4) b
  rw [hc, sub_zero] at hp
  rw [← hp]
  field_simp [hπ]
  ring

lemma series_half (b : ℂ) : series (1/2) b = -(3/((Real.pi : ℂ)^2))*(cosine b+1) := by
  have hw (k : ℕ) : term (k+1) (1/2) b = 0 := by
    unfold term kernel
    rw [pair_zero_at_half]
    simp
  have h0 : series (1/2) b = term 0 (1/2) b := by
    unfold series
    apply tsum_eq_single 0
    intro k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    exact hw j
  have hterm : term 0 (1/2) b = -6*((1/2 : ℂ)^2-b^2)*(tail 0 (1/2+b)*tail 0 (1/2-b)) := by
    simp [term, kernel, base, pair, f, weight]
    ring
  have hc : cosine (1/2) = -1 := by
    unfold cosine
    rw [show 2*(Real.pi : ℂ)*(1/2)=Real.pi by ring, cos_pi]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [h0,hterm]
  have hp := tail_product_cos (1/2) b
  rw [hc, sub_neg_eq_add] at hp
  rw [← hp]
  field_simp [hπ]
  ring

lemma series_exact (a b : ℂ) : series a b = 3/((Real.pi : ℂ)^2)*
    (2*cosine a*cosine b+cosine a+cosine b) := by
  obtain ⟨c,d,h⟩ := series_affine_cos b
  have hquarter : cosine (1/4) = 0 := by
    unfold cosine
    rw [show 2*(Real.pi : ℂ)*(1/4)=Real.pi/2 by ring, cos_pi_div_two]
  have hhalf : cosine (1/2) = -1 := by
    unfold cosine
    rw [show 2*(Real.pi : ℂ)*(1/2)=Real.pi by ring, cos_pi]
  have h₀ := h (1/4)
  have h₁ := h (1/2)
  rw [series_quarter,hquarter,mul_zero,add_zero] at h₀
  rw [series_half,hhalf,mul_neg_one, ← sub_eq_add_neg] at h₁
  rw [h a, ← h₀]
  linear_combination cosine a * (h₁.trans (congrArg (· - d) h₀.symm))

end

end MO487145

/- The substitution b = ia expresses each term as a rational function of t = a^4. -/

namespace MO487145

noncomputable section

open OMA.S_mo_487145 Complex Filter Function Set
open scoped Topology BigOperators

def xhalf (j : ℕ) : ℂ := (j : ℂ)+1/2
def ywhole (j : ℕ) : ℂ := (j : ℂ)+1

def dFactor (j : ℕ) (t : ℂ) : ℂ := 1+4*t/(ywhole j)^4

def quartic (j : ℕ) (t : ℂ) : ℂ :=
  ((1-t/(xhalf j)^4)*(1-16*t/(xhalf j)^4))/dFactor j t

def simplePoly (k : ℕ) : ℂ := 92*(k : ℂ)^3+54*(k : ℂ)^2+12*(k : ℂ)+1

def specialTerm (k : ℕ) (t : ℂ) : ℂ := (f k : ℂ)*
  (simplePoly k-64*t/(2*(k : ℂ)+1))*(∏ j ∈ Finset.range k, quartic j t)

def specialSum (t : ℂ) : ℂ := ∑' k, specialTerm k t

def radius : ℝ := 1/256
def disk : Set ℂ := Metric.ball 0 radius

lemma xhalf_norm (j : ℕ) : ‖xhalf j‖ = (j : ℝ)+1/2 := by
  have h : xhalf j = (((j : ℝ)+1/2 : ℝ) : ℂ) := by unfold xhalf; push_cast; ring
  rw [h, norm_real, Real.norm_of_nonneg (by positivity)]

lemma ywhole_norm (j : ℕ) : ‖ywhole j‖ = (j : ℝ)+1 := by
  have h : ywhole j = (((j : ℝ)+1 : ℝ) : ℂ) := by simp [ywhole]
  rw [h, norm_real, Real.norm_of_nonneg (by positivity)]

lemma special_denom_norm (j : ℕ) {t : ℂ} (ht : ‖t‖ < radius) : 3/4 ≤ ‖dFactor j t‖ := by
  unfold radius at ht
  have hr : (1 : ℝ) ≤ ‖ywhole j‖^4 := by rw [ywhole_norm]; exact one_le_pow₀ (by simp)
  have hsmall : ‖4*t/(ywhole j)^4‖ ≤ 1/4 := by
    simp only [norm_div, norm_mul, norm_ofNat, norm_pow]
    apply (div_le_iff₀ (zero_lt_one.trans_le hr)).mpr
    linarith
  have hh := norm_sub_le (dFactor j t) (4*t/(ywhole j)^4)
  rw [show dFactor j t - 4*t/(ywhole j)^4 = 1 by unfold dFactor; ring, norm_one] at hh
  linarith

lemma special_denom_ne (j : ℕ) {t : ℂ} (ht : ‖t‖ < radius) : dFactor j t ≠ 0 := by
  intro he
  have h := special_denom_norm j ht
  rw [he, norm_zero] at h
  norm_num at h

lemma quartic_bound (j : ℕ) {t : ℂ} (ht : ‖t‖ < radius) : ‖quartic j t‖ ≤ 6 := by
  have hx : (1/16 : ℝ) ≤ ‖xhalf j‖^4 := by
    rw [xhalf_norm, show (1/16 : ℝ) = (1/2)^4 by norm_num]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j]) _
  have hmul (c : ℂ) (hc : ‖c‖ ≤ 16) : ‖1-c*t/(xhalf j)^4‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_one, norm_div, norm_mul, norm_pow]
    have hp : ‖c‖*‖t‖ ≤ 1/16 := by
      unfold radius at ht
      exact (mul_le_mul hc ht.le (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have hdiv : ‖c‖*‖t‖/‖xhalf j‖^4 ≤ 1 :=
      (div_le_one (lt_of_lt_of_le (by norm_num) hx)).mpr (hp.trans hx)
    linarith
  have h₁ : ‖1-t/(xhalf j)^4‖ ≤ 2 := by simpa using hmul 1 (by norm_num)
  have h₂ : ‖1-16*t/(xhalf j)^4‖ ≤ 2 := hmul 16 (by norm_num)
  simp only [quartic, norm_div, norm_mul]
  apply (div_le_iff₀ ((by norm_num : (0 : ℝ) < 3/4).trans_le (special_denom_norm j ht))).mpr
  linarith [mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), special_denom_norm j ht]

lemma specialTerm_bound (k : ℕ) {t : ℂ} (ht : ‖t‖ < radius) :
    ‖specialTerm k t‖ ≤ 300*((k : ℝ)+1)^3*(8/9 : ℝ)^k := by
  have hP : ‖simplePoly k‖ ≤ 159*((k : ℝ)+1)^3 := by
    unfold simplePoly
    calc
      _ ≤ 92*(k : ℝ)^3+54*(k : ℝ)^2+12*(k : ℝ)+1 := by
        grw [norm_add_le, norm_add_le, norm_add_le]
        simp [norm_pow]
      _ ≤ _ := by
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith [sq_nonneg (k : ℝ), pow_nonneg hk 3]
  have hn : ‖2*(k : ℂ)+1‖ = 2*(k : ℝ)+1 := by
    have he : 2*(k : ℂ)+1 = ((2*(k : ℝ)+1 : ℝ) : ℂ) := by push_cast; ring
    rw [he, norm_real, Real.norm_of_nonneg (by positivity)]
  have hd : ‖64*t/(2*(k : ℂ)+1)‖ ≤ 64 := by
    have h : (1 : ℝ) ≤ 2*(k : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    simp only [norm_div, norm_mul, norm_ofNat, hn]
    unfold radius at ht
    exact (div_le_self (by positivity) h).trans (by linarith)
  have hA : ‖simplePoly k-64*t/(2*(k : ℂ)+1)‖ ≤ 300*((k : ℝ)+1)^3 := by
    have h1 : (1 : ℝ) ≤ ((k : ℝ)+1)^3 := one_le_pow₀ (by simp)
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hprod : (∏ j ∈ Finset.range k, ‖quartic j t‖) ≤ (6 : ℝ)^k := by
    simpa only [Finset.prod_const, Finset.card_range] using
      (Finset.prod_le_prod (s := Finset.range k) (fun j _ => norm_nonneg (quartic j t))
        (fun j _ => quartic_bound j ht))
  simp only [specialTerm, norm_mul, norm_prod, norm_real, Real.norm_of_nonneg (f_nonneg k)]
  calc
    _ ≤ (4/27 : ℝ)^k*(300*((k : ℝ)+1)^3)*(6:ℝ)^k := by gcongr; exact f_le_geometric k
    _ = _ := by rw [show (8/9 : ℝ) = (4/27)*6 by norm_num, mul_pow]; ring

lemma special_bound_summable : Summable (fun k : ℕ => 300*((k : ℝ)+1)^3*(8/9 : ℝ)^k) := by
  have hq : ‖(8/9 : ℝ)‖ < 1 := by norm_num
  have hS : Summable (fun k : ℕ => (((k+1 : ℕ) : ℝ)^3*(8/9 : ℝ)^(k+1))) :=
    (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ)^3*(8/9 : ℝ)^k) 1).2
      (summable_pow_mul_geometric_of_norm_lt_one 3 hq)
  refine (hS.mul_left (675/2 : ℝ)).congr fun k => ?_
  push_cast
  rw [pow_succ]
  ring

lemma mem_disk_iff (t : ℂ) : t ∈ disk ↔ ‖t‖ < radius := by simp [disk, Metric.mem_ball, dist_zero_right]

lemma specialTerm_diff (k : ℕ) : DifferentiableOn ℂ (specialTerm k) disk := by
  intro t ht
  have hdiff (j : ℕ) : DifferentiableAt ℂ (quartic j) t := by
    unfold quartic
    exact DifferentiableAt.div (by fun_prop) (by unfold dFactor; fun_prop)
      (special_denom_ne j ((mem_disk_iff t).mp ht))
  have hp : DifferentiableAt ℂ (fun t => ∏ j ∈ Finset.range k, quartic j t) t := by
    induction k with
    | zero => simp [differentiableAt_const]
    | succ k ih => simp only [Finset.prod_range_succ]; exact ih.mul (hdiff k)
  unfold specialTerm
  exact (DifferentiableAt.mul (by fun_prop) hp).differentiableWithinAt

lemma quartic_deriv (j : ℕ) : HasDerivAt (quartic j)
    (-(17/(xhalf j)^4+4/(ywhole j)^4)) 0 := by
  have ht := hasDerivAt_id (0 : ℂ)
  have h1 := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub (ht.div_const ((xhalf j)^4))
  have h2 := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub ((ht.const_mul 16).div_const ((xhalf j)^4))
  have h3 := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_add ((ht.const_mul 4).div_const ((ywhole j)^4))
  unfold quartic dFactor
  refine ((h1.fun_mul h2).fun_div h3 (by norm_num)).congr_deriv ?_
  simp only [mul_zero, zero_div, sub_zero, add_zero, mul_one, one_mul, div_one, one_pow, id_eq]
  ring

lemma quartic_zero (j : ℕ) : quartic j 0 = 1 := by simp [quartic,dFactor]

lemma prod_quartic_deriv (k : ℕ) : HasDerivAt (fun t => ∏ j ∈ Finset.range k, quartic j t)
    (-(∑ j ∈ Finset.range k, (17/(xhalf j)^4+4/(ywhole j)^4))) 0 := by
  induction k with
  | zero => simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ))
  | succ k ih =>
    simp only [Finset.prod_range_succ, Finset.sum_range_succ]
    refine (ih.fun_mul (quartic_deriv k)).congr_deriv ?_
    simp only [quartic_zero, Finset.prod_const_one, mul_one, one_mul, neg_add]

lemma H4_succ (n : ℕ) : H4 (n+1) = H4 n + 1/((n : ℝ)+1)^4 := by
  unfold H4
  have h : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [h, Finset.sum_insert (by simp), add_comm]
  push_cast
  rfl

lemma H4_whole (k : ℕ) : (∑ j ∈ Finset.range k, (1 : ℝ)/((j : ℝ)+1)^4) = H4 k := by
  induction k with
  | zero => simp [H4]
  | succ k ih => rw [Finset.sum_range_succ, ih, H4_succ]

lemma H4_half (k : ℕ) : (∑ j ∈ Finset.range k, (1 : ℝ)/((j : ℝ)+1/2)^4) =
    16*H4 (2*k)-H4 k := by
  induction k with
  | zero => simp [H4]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, H4_succ k,
      show 2*(k+1) = 2*k+1+1 by omega, H4_succ (2*k+1), H4_succ (2*k)]
    push_cast
    rw [show 2*(k : ℝ)+1 = 2*((k : ℝ)+1/2) by ring,
      show 2*((k : ℝ)+1/2)+1 = 2*((k : ℝ)+1) by ring, mul_pow, mul_pow]
    have ha : (k : ℝ)+1/2 ≠ 0 := by positivity
    have hb : (k : ℝ)+1 ≠ 0 := by positivity
    generalize (k : ℝ)+1/2 = A at ha ⊢
    generalize (k : ℝ)+1 = B at hb ⊢
    field_simp [ha,hb]
    ring

lemma specialTerm_deriv (k : ℕ) : deriv (specialTerm k) 0 =
    -((f k * ((92*(k : ℝ)^3+54*k^2+12*k+1)*(272*H4 (2*k)-13*H4 k)+64/(2*k+1)) : ℝ) : ℂ) := by
  have hp := (hasDerivAt_const (0 : ℂ) (simplePoly k)).fun_sub
    (((hasDerivAt_id (0 : ℂ)).const_mul 64).div_const (2*(k : ℂ)+1))
  have hd := (hp.fun_mul (prod_quartic_deriv k)).const_mul (f k : ℂ)
  have he : specialTerm k = fun t => (f k : ℂ)*((simplePoly k-64*t/(2*(k : ℂ)+1))*
      (∏ j ∈ Finset.range k, quartic j t)) := by
    funext t
    unfold specialTerm
    ring
  have hdd := hd.deriv
  simp only [id_eq] at hdd
  rw [he, hdd]
  simp only [mul_zero, zero_div, sub_zero, quartic_zero, Finset.prod_const_one, mul_one]
  rw [Finset.sum_add_distrib, show (∑ j ∈ Finset.range k, 17/(xhalf j)^4) =
      17 * ((16*H4 (2*k)-H4 k : ℝ) : ℂ) by
    rw [← H4_half, ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold xhalf
    push_cast
    ring]
  rw [show (∑ j ∈ Finset.range k, 4/(ywhole j)^4) = 4 * (H4 k : ℂ) by
    rw [← H4_whole, ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold ywhole
    push_cast
    ring]
  unfold simplePoly
  push_cast
  ring

end

end MO487145

/- Split the cosine series into powers congruent to zero or two modulo four. -/

namespace MO487145

noncomputable section

open Complex Filter Function Set
open scoped Topology BigOperators

def cosCoeff (m n : ℕ) : ℂ := (2*(Real.pi : ℂ))^(4*n+m)/((4*n+m).factorial : ℂ)
def cosPart (m : ℕ) (t : ℂ) : ℂ := ∑' n, cosCoeff m n*t^n

lemma cosCoeff_norm (m n : ℕ) : ‖cosCoeff m n‖ = (2*Real.pi)^(4*n+m)/((4*n+m).factorial : ℝ) := by
  simp [cosCoeff,norm_pow,Real.norm_of_nonneg Real.pi_pos.le]

lemma cosCoeff_summable (m : ℕ) : Summable (fun n => ‖cosCoeff m n‖) := by
  simp only [cosCoeff_norm]
  exact (Real.summable_pow_div_factorial (2*Real.pi)).comp_injective
    (i := fun n : ℕ => 4*n+m) (fun x y h => by change 4*x+m=4*y+m at h; omega)

lemma cosPart_zero (m : ℕ) : cosPart m 0 = cosCoeff m 0 := by
  unfold cosPart
  rw [tsum_eq_single 0, pow_zero, mul_one]
  intro n hn
  simp [zero_pow hn]

lemma cosPart_deriv (m : ℕ) : HasDerivAt (cosPart m) (cosCoeff m 1) 0 := by
  let U := Metric.ball (0 : ℂ) 1
  have hU : IsOpen U := Metric.isOpen_ball
  have h0 : (0 : ℂ) ∈ U := Metric.mem_ball_self zero_lt_one
  have hdiff (n : ℕ) : DifferentiableOn ℂ (fun t : ℂ => cosCoeff m n*t^n) U := by fun_prop
  have hM (n : ℕ) (t : ℂ) (ht : t ∈ U) : ‖cosCoeff m n*t^n‖ ≤ ‖cosCoeff m n‖ := by
    have h : ‖t‖ ≤ 1 := by
      exact (show ‖t‖ < 1 by simpa [U,Metric.mem_ball,dist_zero_right] using ht).le
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h)
  have hsum := Complex.hasSum_deriv_of_summable_norm (cosCoeff_summable m) hdiff hU hM h0
  have hD := Complex.differentiableOn_tsum_of_summable_norm (cosCoeff_summable m) hdiff hU hM
  have hval : (∑' n : ℕ, deriv (fun t : ℂ => cosCoeff m n*t^n) 0) = cosCoeff m 1 := by
    rw [tsum_eq_single 1]
    · rw [((hasDerivAt_pow 1 (0 : ℂ)).const_mul (cosCoeff m 1)).deriv]
      simp
    · intro n hn
      rw [((hasDerivAt_pow n (0 : ℂ)).const_mul (cosCoeff m n)).deriv]
      by_cases h : n = 0
      · simp [h]
      · have hpos : 0 < n-1 := by omega
        simp [zero_pow hpos.ne']
  have hd := (hD.differentiableAt (hU.mem_nhds h0)).hasDerivAt
  exact hd.congr_deriv (hsum.tsum_eq.symm.trans hval)

lemma cos_split (z : ℂ) : cos (2*Real.pi*z) = cosPart 0 (z^4)-z^2*cosPart 2 (z^4) := by
  let X := 2*(Real.pi : ℂ)
  let F (n : ℕ) := (-1 : ℂ)^n*(X*z)^(2*n)/((2*n).factorial : ℂ)
  have h : HasSum F (cos (2*Real.pi*z)) := Complex.hasSum_cos _
  have he : Summable (fun k : ℕ => F (2*k)) :=
    h.summable.comp_injective (i := fun k : ℕ => 2*k) (fun a b e => by change 2*a=2*b at e; omega)
  have ho : Summable (fun k : ℕ => F (2*k+1)) :=
    h.summable.comp_injective (i := fun k : ℕ => 2*k+1) (fun a b e => by change 2*a+1=2*b+1 at e; omega)
  have e (k : ℕ) : F (2*k) = cosCoeff 0 k*(z^4)^k := by
    have hn : (-1 : ℂ)^(2*k)=1 := by rw [pow_mul]; simp
    unfold F cosCoeff
    rw [hn, one_mul, Nat.add_zero, show 2*(2*k)=4*k by omega, mul_pow, pow_mul z 4]
    unfold X
    ring
  have o (k : ℕ) : F (2*k+1) = -(z^2)*(cosCoeff 2 k*(z^4)^k) := by
    have hn : (-1 : ℂ)^(2*k+1) = -1 := by rw [pow_succ,pow_mul]; simp
    unfold F cosCoeff
    rw [hn, show 2*(2*k+1)=4*k+2 by omega, mul_pow, pow_add z (4*k) 2, pow_mul z 4]
    unfold X
    ring
  have hE : (∑' k, F (2*k)) = cosPart 0 (z^4) := tsum_congr e
  have hO : (∑' k, F (2*k+1)) = -(z^2)*cosPart 2 (z^4) := by
    rw [cosPart, ← tsum_mul_left]
    exact tsum_congr o
  rw [← h.tsum_eq, ← tsum_even_add_odd he ho, hE, hO]
  ring

lemma cos_i_split (z : ℂ) : cos (2*Real.pi*(I*z)) = cosPart 0 (z^4)+z^2*cosPart 2 (z^4) := by
  rw [cos_split, mul_pow I z 4, I_pow_four, one_mul, mul_pow I z 2, I_sq]
  ring

end

end MO487145

/- The derivative of the explicit quotient gives the sum. -/

namespace MO487145

noncomputable section

open OMA.S_mo_487145 Complex Filter Function Set
open scoped Topology BigOperators

lemma pair_quartic (k : ℕ) (a : ℂ) : pair k a * pair k (I*a) =
    (pair k 0)^2 * ∏ j ∈ Finset.range k, (1-a^4/(xhalf j)^4) := by
  induction k with
  | zero => simp [pair]
  | succ k ih =>
    rw [pair_succ k a, pair_succ k (I*a), pair_succ k 0, Finset.prod_range_succ]
    change (pair k a*((xhalf k)^2-a^2))*(pair k (I*a)*((xhalf k)^2-(I*a)^2)) = _
    have hfac : ((xhalf k)^2-a^2)*((xhalf k)^2-(I*a)^2) =
        ((xhalf k)^2)^2*(1-a^4/(xhalf k)^4) := by
      rw [mul_pow I a, I_sq]
      field_simp [show xhalf k ≠ 0 from castNatHalf_ne k]
      ring
    calc
      _ = (pair k a*pair k (I*a))*(((xhalf k)^2-a^2)*((xhalf k)^2-(I*a)^2)) := by ring
      _ = _ := by
        rw [ih,hfac]
        change _ = (pair k 0*((xhalf k)^2-(0:ℂ)^2))^2*_
        ring

lemma tail_quartic (k : ℕ) (a : ℂ) :
    (∏ j ∈ Finset.range k, dFactor j (a^4)) * (tail k (a+I*a)*tail k (a-I*a)) =
      tail 0 (a+I*a)*tail 0 (a-I*a) := by
  have he (j : ℕ) : dFactor j (a^4) = (1+sineTerm (a+I*a) j)*(1+sineTerm (a-I*a) j) := by
    have hp : (a+I*a)^2 = 2*I*a^2 := by
      calc
        _ = a^2+2*Complex.I*a^2+Complex.I^2*a^2 := by ring
        _ = _ := by rw [I_sq]; ring
    have hm : (a-I*a)^2 = -(2*I*a^2) := by
      calc
        _ = a^2-2*Complex.I*a^2+Complex.I^2*a^2 := by ring
        _ = _ := by rw [I_sq]; ring
    unfold dFactor
    change _ = (1+(-(a+I*a)^2)/(ywhole j)^2)*(1+(-(a-I*a)^2)/(ywhole j)^2)
    rw [hp,hm]
    rw [show ∀ z y : ℂ, (1+(-z)/y^2)*(1+(-(-z))/y^2) = 1-(z/y^2)^2 by intros; ring,
      div_pow, show (2*I*a^2)^2 = -4*a^4 by rw [mul_pow,mul_pow,I_sq]; ring,
      ← pow_mul]
    ring
  simp only [he, Finset.prod_mul_distrib]
  rw [show ∀ W X Y Z : ℂ, W*X*(Y*Z) = (W*Y)*(X*Z) by intros; ring,
    tail_mul_product, tail_mul_product]

lemma special_term_eq (k : ℕ) (a : ℂ) (ha : ‖a^4‖ < radius) :
    term k a (I*a) = (tail 0 (a+I*a)*tail 0 (a-I*a))*specialTerm k (a^4) := by
  have hp : pair k a*pair k (2*a)*pair k (I*a)*pair k (2*(I*a)) =
      (pair k 0)^4 * (∏ j ∈ Finset.range k, (1-a^4/(xhalf j)^4)) *
        (∏ j ∈ Finset.range k, (1-16*a^4/(xhalf j)^4)) := by
    rw [show 2*(I*a)=I*(2*a) by ring,
      show ∀ W X Y Z : ℂ, W*X*Y*Z = (W*Y)*(X*Z) by intros; ring, pair_quartic, pair_quartic,
      show (2*a)^4=16*a^4 by ring]
    ring
  have hD : (∏ j ∈ Finset.range k, dFactor j (a^4)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => special_denom_ne j ha)
  have ht : tail k (a+I*a)*tail k (a-I*a) =
      (tail 0 (a+I*a)*tail 0 (a-I*a))/(∏ j ∈ Finset.range k, dFactor j (a^4)) := by
    apply (eq_div_iff hD).mpr
    rw [mul_comm]
    exact tail_quartic k a
  have hw : weight k a (I*a) = (2*(k : ℂ)+1)*simplePoly k-64*a^4 := by
    unfold weight simplePoly
    rw [mul_pow I a, I_sq]
    ring
  have hn : (2*(k : ℂ)+1) ≠ 0 := by
    rw [show 2*(k : ℂ)+1=2*xhalf k by unfold xhalf; ring]
    exact mul_ne_zero (by norm_num) (castNatHalf_ne k)
  unfold term kernel base specialTerm
  rw [hp,ht,hw]
  simp only [quartic, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  generalize 2*(k : ℂ)+1 = X at hn ⊢
  field_simp [pair_zero_ne k, hD, hn]

def normalizer (t : ℂ) : ℂ := cosPart 2 t / (2*(Real.pi : ℂ)^2)
def value (t : ℂ) : ℂ := 3/(Real.pi : ℂ)^2 *
  (2*((cosPart 0 t)^2-t*(cosPart 2 t)^2)+2*cosPart 0 t)

lemma tail_at_quartic (a : ℂ) : tail 0 (a+I*a)*tail 0 (a-I*a) = normalizer (a^4) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases ha : a = 0
  · subst a
    simp [tail, normalizer, cosPart_zero, cosCoeff, Gamma_one]
    field_simp [hπ]
  · have h := tail_product_cos a (I*a)
    have hfac : (2 : ℂ)*Real.pi^2*(a^2-(I*a)^2) = 4*Real.pi^2*a^2 := by
      rw [mul_pow I a, I_sq]
      ring
    rw [hfac] at h
    unfold cosine at h
    rw [cos_i_split, cos_split] at h
    apply mul_left_cancel₀ (show (4 : ℂ)*Real.pi^2*a^2 ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hπ)) (pow_ne_zero _ ha))
    unfold normalizer
    rw [h]
    field_simp [hπ]
    ring

lemma special_identity {t : ℂ} (ht : ‖t‖ < radius) : normalizer t*specialSum t = value t := by
  obtain ⟨a,rfl⟩ := IsAlgClosed.exists_pow_nat_eq t (show 0 < 4 by decide)
  have h : series a (I*a) = (tail 0 (a+I*a)*tail 0 (a-I*a))*specialSum (a^4) := by
    unfold series specialSum
    rw [← tsum_mul_left]
    exact tsum_congr (fun k => special_term_eq k a ht)
  rw [tail_at_quartic] at h
  rw [← h, series_exact]
  unfold value cosine
  rw [cos_i_split, cos_split]
  ring

lemma cosPart_A0 : cosPart 0 0 = 1 := by simp [cosPart_zero,cosCoeff]

lemma cosPart_B0 : cosPart 2 0 = 2*(Real.pi : ℂ)^2 := by
  rw [cosPart_zero]
  norm_num [cosCoeff,Nat.factorial]
  ring

lemma cosPart_A_deriv : HasDerivAt (cosPart 0) (2/3*(Real.pi : ℂ)^4) 0 := by
  refine (cosPart_deriv 0).congr_deriv ?_
  norm_num [cosCoeff,Nat.factorial]
  ring

lemma cosPart_B_deriv : HasDerivAt (cosPart 2) (4/45*(Real.pi : ℂ)^6) 0 := by
  refine (cosPart_deriv 2).congr_deriv ?_
  norm_num [cosCoeff,Nat.factorial]
  ring

lemma normalizer_zero : normalizer 0 = 1 := by
  rw [normalizer,cosPart_B0,div_self]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_ne_zero))

lemma normalizer_deriv : HasDerivAt normalizer (2/45*(Real.pi : ℂ)^4) 0 := by
  refine (cosPart_B_deriv.div_const (2*(Real.pi : ℂ)^2)).congr_deriv ?_
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

lemma value_zero : value 0 = 12/(Real.pi : ℂ)^2 := by
  rw [value,cosPart_A0,cosPart_B0]
  ring

lemma value_deriv : HasDerivAt value (-12*(Real.pi : ℂ)^2) 0 := by
  have h := ((((cosPart_A_deriv.pow 2).fun_sub
      ((hasDerivAt_id (0 : ℂ)).fun_mul (cosPart_B_deriv.pow 2))).const_mul 2).fun_add
        (cosPart_A_deriv.const_mul 2)).const_mul (3/(Real.pi : ℂ)^2)
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply,id_eq,zero_mul]
  rw [cosPart_A0,cosPart_B0]
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

lemma specialSum_deriv : HasDerivAt specialSum (-(188/15)*(Real.pi : ℂ)^2) 0 := by
  have hD : normalizer 0 ≠ 0 := by rw [normalizer_zero]; norm_num
  have hn : ∀ᶠ t in 𝓝 (0 : ℂ), normalizer t ≠ 0 :=
    normalizer_deriv.continuousAt.eventually_ne hD
  have hB : ∀ᶠ t : ℂ in 𝓝 0, ‖t‖ < radius := by
    have h : ∀ᶠ t : ℂ in 𝓝 0, t ∈ disk :=
      Metric.ball_mem_nhds (0 : ℂ) (show 0 < radius by norm_num [radius])
    exact h.mono fun t ht => (mem_disk_iff t).mp ht
  have hEq : (fun t => value t/normalizer t) =ᶠ[𝓝 0] specialSum := by
    filter_upwards [hB,hn] with t ht hd
    exact ((eq_div_iff hd).mpr (by rw [mul_comm]; exact special_identity ht)).symm
  apply HasDerivAt.congr_of_eventuallyEq _ hEq.symm
  refine (value_deriv.fun_div normalizer_deriv hD).congr_deriv ?_
  rw [normalizer_zero,value_zero]
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

theorem result : HasSum (fun k : ℕ => f k *
    ((92 * (k : ℝ)^3 + 54*k^2 + 12*k + 1)*(272*H4 (2*k)-13*H4 k)+64/(2*k+1)))
    (188/15*Real.pi^2) := by
  have h0 : (0 : ℂ) ∈ disk := (mem_disk_iff 0).mpr (by norm_num [radius])
  have hs := Complex.hasSum_deriv_of_summable_norm special_bound_summable specialTerm_diff
    Metric.isOpen_ball (fun k t ht => specialTerm_bound k ((mem_disk_iff t).mp ht)) h0
  change HasSum (fun k => deriv (specialTerm k) 0) (deriv specialSum 0) at hs
  rw [specialSum_deriv.deriv] at hs
  have hr := Complex.hasSum_re hs.neg
  have he : -(-(188/15)*(Real.pi : ℂ)^2) = ((188/15*Real.pi^2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he,ofReal_re] at hr
  refine hr.congr_fun fun k => ?_
  rw [specialTerm_deriv,neg_neg,ofReal_re]

end

end MO487145

theorem OMA.solution : type_of% @OMA.S_mo_487145.main := by
  exact MO487145.result
