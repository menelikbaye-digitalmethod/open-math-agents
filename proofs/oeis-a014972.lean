import OMAStatements.S_oeis_a014972

-- Problem: A014972: Expansion of (theta3(q) / theta4(q))^4 in powers of q
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a014972.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A014972

open OMA.S_oeis_a014972 Finset PowerSeries
noncomputable section

abbrev q : ℝ := Real.exp (-Real.pi)
def term (a : PowerSeries ℤ) (k : ℕ) : ℝ := (coeff k a : ℤ) * q ^ k
def Evaluates (a : PowerSeries ℤ) (x : ℝ) := HasSum (term a) x

lemma q_small : 3 * q < 1 := by
  rw [show q = (Real.exp Real.pi)⁻¹ by exact Real.exp_neg _]
  rw [← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  linarith [Real.add_one_le_exp Real.pi, Real.pi_gt_three]

lemma eval_one : Evaluates 1 1 := by
  apply (hasSum_ite_eq (0:ℕ) (1:ℝ)).congr_fun
  intro n
  by_cases h : n = 0 <;> simp [term, coeff_one, h]

lemma eval_mul {a b : PowerSeries ℤ} {x y : ℝ} (ha : Evaluates a x) (hb : Evaluates b y) :
    Evaluates (a*b) (x*y) := by
  have H := hasSum_sum_range_mul_of_summable_norm ha.summable.norm hb.summable.norm
  rw [ha.tsum_eq, hb.tsum_eq] at H
  apply H.congr_fun
  intro n
  unfold term
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i a * coeff j b)]
  push_cast
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  have e : i + (n-i) = n := Nat.add_sub_of_le (mem_range_succ_iff.mp hi)
  rw [mul_mul_mul_comm (↑((coeff i) a) : ℝ) (q^i), ← pow_add, e]

lemma eval_pow {a : PowerSeries ℤ} {x : ℝ} (ha : Evaluates a x) (m : ℕ) :
    Evaluates (a^m) (x^m) := by
  induction m with
  | zero => simpa using eval_one
  | succ m ih => simpa only [pow_succ] using eval_mul ih ha

def recip := invOfUnit theta4 (1 : ℤˣ)

lemma recip_spec : theta4 * recip = 1 := by
  apply mul_invOfUnit
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [theta4]

lemma theta4_bound (n : ℕ) : |coeff n theta4| ≤ 2 := by
  simp only [theta4, coeff_mk]
  split_ifs <;> simp [abs_mul, abs_pow]

lemma recip_bound (n : ℕ) : |coeff n recip| ≤ (3:ℤ)^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have eqn := congrArg (coeff n) recip_spec
    rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i recip * coeff j theta4), sum_range_succ, Nat.sub_self,
        show coeff 0 theta4 = 1 by simp [theta4], mul_one, coeff_one] at eqn
    by_cases hz : n = 0
    · subst n
      simpa using le_of_eq (congrArg abs (by simpa using eqn : coeff 0 recip = 1))
    rw [if_neg hz] at eqn
    rw [show coeff n recip = -(∑ i ∈ range n, coeff i recip * coeff (n-i) theta4) by linarith,
      abs_neg]
    calc
      _ ≤ ∑ i ∈ range n, |coeff i recip * coeff (n-i) theta4| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range n, (3:ℤ)^i * 2 := by
        apply sum_le_sum
        intro i hi
        rw [abs_mul]
        exact mul_le_mul (ih i (mem_range.mp hi)) (theta4_bound _) (abs_nonneg _) (by positivity)
      _ ≤ (3:ℤ)^n := by
        rw [← sum_mul]
        have h := geom_sum_mul (3:ℤ) n
        norm_num at h
        linarith

lemma recip_sum : Summable (term recip) := by
  have hp : 0 ≤ q := (Real.exp_pos _).le
  apply Summable.of_norm_bounded (g := fun k : ℕ => (3*q)^k)
    (summable_geometric_of_lt_one (by positivity) q_small)
  intro k
  simp only [term, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hp, mul_pow]
  gcongr
  exact_mod_cast recip_bound k

lemma eval_quotient {x y : ℝ} (hx : Evaluates theta3 x) (hy : Evaluates theta4 y)
    (hq : x^4 = 2*y^4) {f : PowerSeries ℤ} (hf : theta4^4*f = theta3^4) :
    Evaluates f 2 := by
  let z := ∑' n, term recip n
  have hz : Evaluates recip z := recip_sum.hasSum
  have hyz := eval_mul hy hz
  rw [recip_spec] at hyz
  have e : y*z = 1 := hyz.unique eval_one
  have ef : f = (theta3 * recip)^4 := by
    calc
      f = (theta4 * recip)^4 * f := by rw [recip_spec]; simp
      _ = (theta4^4*f)*recip^4 := by ring
      _ = (theta3 * recip)^4 := by rw [hf, mul_pow]
  rw [ef, ← show (x*z)^4 = 2 by rw [mul_pow, hq, mul_assoc, ← mul_pow, e]; norm_num]
  exact eval_pow (eval_mul hx hz) 4

end
end A014972

namespace A014972

noncomputable def tg (t s : ℝ) (n : ℤ) : ℝ :=
  Real.exp (-Real.pi * t * ((n : ℝ) + s)^2)

lemma tg_sum (t s : ℝ) (ht : 0 < t) : Summable (tg t s) := by
  let z : ℂ := (t * s : ℝ) * Complex.I
  let u : ℂ := (t : ℂ) * Complex.I
  have hu : 0 < u.im := by simpa [u] using ht
  have h := ((summable_jacobiTheta₂_term_iff z u).2 hu).norm.mul_left (Real.exp (-Real.pi*t*s^2))
  refine h.congr (fun n => ?_)
  simp only [norm_jacobiTheta₂_term, z, u, Complex.mul_I_im, Complex.ofReal_re,
    ← Real.exp_add, tg]
  congr 1; ring

noncomputable def tsign (n : ℤ) : ℝ := (-1 : ℝ)^n * tg 1 0 n

lemma tsign_sum : Summable tsign := by
  refine (tg_sum 1 0 (by norm_num)).of_norm_bounded (fun n => ?_)
  simp [tsign, Real.norm_eq_abs, tg]

private def teqv (k : ℤ) : ((ℤ × ℤ) ⊕ (ℤ × ℤ)) ≃ (ℤ × ℤ) where
  toFun := Sum.elim (fun (x,y) => (x+y,x-y)) (fun (x,y) => (x+y+1+k,x-y+k))
  invFun := fun (m,n) =>
    if (m+n)%2=0 then Sum.inl ((m+n)/2,(m-n)/2)
    else Sum.inr ((m+n)/2-k,(m-n)/2)
  left_inv := by
    rintro (⟨x,y⟩|⟨x,y⟩) <;> dsimp <;> split
    all_goals congr 2 <;> omega
  right_inv := by
    rintro ⟨m,n⟩
    dsimp
    split <;> dsimp <;> congr 1 <;> omega

private lemma th_split (k : ℤ) (f : ℤ × ℤ → ℝ) (hf : Summable f) :
    (∑' p, f p) =
      (∑' p : ℤ × ℤ, f (p.1+p.2,p.1-p.2)) +
      (∑' p : ℤ × ℤ, f (p.1+p.2+1+k,p.1-p.2+k)) := by
  let e := teqv k
  have h : Summable (f ∘ e) := hf.comp_injective e.injective
  exact ((e.tsum_eq f).symm).trans
    (Summable.tsum_sum (f := f ∘ e) (h.comp_injective Sum.inl_injective)
      (h.comp_injective Sum.inr_injective))

private lemma th_prod (u v : ℤ → ℝ) (hu : Summable u) (hv : Summable v) :
    (∑' p : ℤ × ℤ, u p.1*v p.2) = (∑' i,u i)*(∑' i,v i) :=
  (tsum_mul_tsum_of_summable_norm hu.norm hv.norm).symm

private lemma th_dup (f a b c d : ℤ → ℝ) (k : ℤ) (w : ℝ)
    (hf : Summable f) (ha : Summable a) (hb : Summable b)
    (hc : Summable c) (hd : Summable d)
    (h₁ : ∀ x y, f (x+y)*f (x-y) = a x * b y)
    (h₂ : ∀ x y, f (x+y+1+k)*f (x-y+k) = w * (c x * d y)) :
    (∑' i, f i)^2 =
      (∑' i,a i)*(∑' i,b i) + w*((∑' i,c i)*(∑' i,d i)) := by
  rw [pow_two, ← th_prod _ _ hf hf, ← th_prod _ _ ha hb, ← th_prod _ _ hc hd,
    ← tsum_mul_left]
  exact (th_split k (fun p => f p.1 * f p.2)
    (summable_mul_of_summable_norm hf.norm hf.norm)).trans
    (congrArg₂ (· + ·) (tsum_congr fun p => h₁ p.1 p.2)
      (tsum_congr fun p => h₂ p.1 p.2))

private lemma th_gdup :
    (∑' i, tg 1 0 i)^2 = (∑' i,tg 2 0 i)^2 + (∑' i,tg 2 (1/2) i)^2 := by
  have h := th_dup (tg 1 0) (tg 2 0) (tg 2 0) (tg 2 (1/2)) (tg 2 (1/2)) 0 1
    (tg_sum _ _ (by norm_num)) (tg_sum _ _ (by norm_num)) (tg_sum _ _ (by norm_num))
    (tg_sum _ _ (by norm_num)) (tg_sum _ _ (by norm_num))
  simpa only [pow_two, one_mul] using h (by
    intro x y; simp only [tg, ← Real.exp_add]; congr 1; push_cast; ring) (by
    intro x y; simp only [one_mul, tg, ← Real.exp_add]; congr 1; push_cast; ring)

private lemma th_hdup :
    (∑' i, tg 1 (1/2) i)^2 = 2 * ((∑' i,tg 2 0 i) * ∑' i,tg 2 (1/2) i) := by
  have h := th_dup (tg 1 (1/2)) (tg 2 (1/2)) (tg 2 0) (tg 2 0) (tg 2 (1/2)) (-1) 1
    (tg_sum _ _ (by norm_num)) (tg_sum _ _ (by norm_num)) (tg_sum _ _ (by norm_num))
    (tg_sum _ _ (by norm_num)) (tg_sum _ _ (by norm_num))
  rw [h (by
    intro x y; simp only [tg, ← Real.exp_add]; congr 1; push_cast; ring) (by
    intro x y; simp only [one_mul, tg, ← Real.exp_add]; congr 1; push_cast; ring)]
  ring

private lemma th_sdup :
    (∑' i, tsign i)^2 = (∑' i,tg 2 0 i)^2 - (∑' i,tg 2 (1/2) i)^2 := by
  have h := th_dup tsign (tg 2 0) (tg 2 0) (tg 2 (1/2)) (tg 2 (1/2)) 0 (-1)
    tsign_sum (tg_sum _ _ (by norm_num)) (tg_sum _ _ (by norm_num))
    (tg_sum _ _ (by norm_num)) (tg_sum _ _ (by norm_num))
  rw [h (by
    intro x y
    unfold tsign
    rw [mul_mul_mul_comm, ← zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0)]
    rw [(show Even (x+y+(x-y)) from ⟨x, by ring⟩).neg_one_zpow, one_mul]
    simp only [tg, ← Real.exp_add]; congr 1; push_cast; ring) (by
    intro x y
    unfold tsign
    rw [mul_mul_mul_comm, ← zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0)]
    rw [(show Odd (x+y+1+0+(x-y+0)) from ⟨x, by ring⟩).neg_one_zpow]
    congr 1; simp only [tg, ← Real.exp_add]; congr 1; push_cast; ring)]
  ring

private lemma th_poisson :
    (∑' i, tsign i) = ∑' i,tg 1 (1/2) i := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum, Complex.ofReal_tsum]
  have hp := Complex.tsum_exp_neg_quadratic (a := 1) (by simp) (-Complex.I/2)
  simp only [Complex.one_cpow, div_one, one_mul] at hp
  refine (tsum_congr (fun (n : ℤ) => ?_)).trans (hp.trans (tsum_congr (fun n => ?_)))
  · simp only [tsign, tg, Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_pow, Complex.ofReal_intCast, add_zero, mul_one]
    rw [Complex.exp_add]
    have he : (2 * (Real.pi : ℂ) * (-Complex.I/2) * n) = (-(n:ℂ)) * (Real.pi * Complex.I) := by ring
    rw [he, ← Int.cast_neg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one, mul_comm]
  · simp only [tg, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_intCast, Complex.ofReal_div,
      Complex.ofReal_ofNat, mul_one]
    congr 1
    rw [show Complex.I * (-Complex.I/2) = 1/2 by rw [mul_div_assoc', mul_neg, Complex.I_mul_I]; ring]

lemma theta_quartic : (∑' n : ℤ, Real.exp (-Real.pi * (n:ℝ)^2))^4 =
    2 * (∑' n : ℤ, (-1:ℝ)^n.natAbs * Real.exp (-Real.pi * (n:ℝ)^2))^4 := by
  have h : ∀ n : ℤ, (-1:ℝ)^n.natAbs * Real.exp (-Real.pi*(n:ℝ)^2) = tsign n := by
    intro n
    rcases n with n | n <;> simp [tsign, tg, zpow_negSucc, ← inv_pow]
  simp_rw [h]
  have hh : (fun n : ℤ => Real.exp (-Real.pi * (n:ℝ)^2)) = tg 1 0 := by
    funext n; simp [tg]
  rw [hh]
  have ha := th_gdup
  have hb := th_hdup
  have hc := th_sdup
  rw [← th_poisson] at hb
  linear_combination (norm := ring_nf) ((∑' i,tg 1 0 i)^2 + (∑' i,tg 2 0 i)^2 + (∑' i,tg 2 (1/2) i)^2)*ha -
    ((∑' i,tsign i)^2 + 2*((∑' i,tg 2 0 i)*(∑' i,tg 2 (1/2) i)))*hb -
    ((∑' i,tsign i)^2 + (∑' i,tg 2 0 i)^2 - (∑' i,tg 2 (1/2) i)^2)*hc

end A014972

namespace A014972

open OMA.S_oeis_a014972 PowerSeries

private lemma sq_sums {a : PowerSeries ℤ} {g : ℤ → ℝ} (hg : Summable g)
    (ho : ∀ k, ¬ IsSquare k → term a k = 0)
    (he : ∀ n : ℕ, term a (n^2) = (g n + g (-(n : ℤ))) - (if n = 0 then g 0 else 0)) :
    Evaluates a (∑' n, g n) := by
  have hi : Function.Injective (fun n : ℕ => n^2) := by intro i j h; dsimp at h; nlinarith
  apply (hi.hasSum_iff (f := term a) (fun k hk => ho k (fun ⟨d, hd⟩ =>
    hk ⟨d, by simpa [pow_two] using hd.symm⟩))).1
  have h := (hg.hasSum.nat_add_neg).sub (hasSum_ite_eq (0:ℕ) (g 0))
  rw [add_sub_cancel_right] at h
  exact h.congr_fun (fun n => he n)

private lemma sq_weight (n : ℕ) : q^(n^2) = Real.exp (-Real.pi * (n:ℝ)^2) := by
  unfold q
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma theta3_eval : Evaluates theta3 (∑' n : ℤ, Real.exp (-Real.pi * (n:ℝ)^2)) := by
  apply sq_sums
  · exact (tg_sum 1 0 (by norm_num)).congr (fun n => by simp [tg])
  · intro k hk
    have hk0 : k ≠ 0 := by rintro rfl; exact hk ⟨0, by simp⟩
    simp [term, theta3, hk0, hk]
  · intro n
    by_cases h : n = 0
    · subst n; simp [term, theta3]
    · simp [term, theta3, IsSquare.sq, h, sq_weight, two_mul]

lemma theta4_eval : Evaluates theta4
    (∑' n : ℤ, (-1:ℝ)^n.natAbs * Real.exp (-Real.pi * (n:ℝ)^2)) := by
  apply sq_sums
  · refine tsign_sum.congr (fun n => ?_)
    rcases n with n | n <;> simp [tsign, tg, zpow_negSucc, ← inv_pow]
  · intro k hk
    have hk0 : k ≠ 0 := by rintro rfl; exact hk ⟨0, by simp⟩
    simp [term, theta4, hk0, hk]
  · intro n
    by_cases h : n = 0
    · subst n; simp [term, theta4]
    · simp [term, theta4, IsSquare.sq, h, sq_weight, Nat.sqrt_eq', two_mul, add_mul]

end A014972

theorem OMA.solution : type_of% @OMA.S_oeis_a014972.main := by
  intro f hf
  have h := A014972.eval_quotient A014972.theta3_eval A014972.theta4_eval A014972.theta_quartic hf
  apply h.congr_fun
  intro n
  simp only [A014972.term, A014972.q, Real.exp_neg, Real.exp_nat_mul, inv_pow, div_eq_mul_inv]
