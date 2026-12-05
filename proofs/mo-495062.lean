import OMAStatements.S_mo_495062
open Polynomial MeasureTheory ProbabilityTheory Real
namespace HermiteExample

theorem derivative_succ (n : ℕ) : derivative (hermite (n+1)) = C ((n:ℤ)+1) * hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hermite_succ (n+1), map_sub, derivative_mul, derivative_X, one_mul, ih,
      derivative_mul, derivative_C, zero_mul, zero_add]
    push_cast
    simp only [map_add, map_one, map_natCast]
    linear_combination ((n : Polynomial ℤ)+1) * (hermite_succ n).symm

noncomputable def H (n : ℕ) (y : ℝ) : ℝ := aeval y (hermite n)

theorem rec_two (n : ℕ) (y : ℝ) :
    H (n+2) y = y * H (n+1) y - ((n:ℝ)+1) * H n y := by
  unfold H
  rw [hermite_succ (n+1), derivative_succ]
  simp

theorem crude (N : ℕ) (y : ℝ) :
    ∀ k : ℕ, k ≤ N → |H k y| ≤ (|y| + √(N+1:ℝ))^k := by
  let t := |y| + √(N+1:ℝ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simp [H]
  | one =>
    intro _
    simp [H]
  | more k ih₀ ih₁ =>
    intro hk
    have hk' : (k:ℝ)+1 ≤ (N:ℝ)+1 := by exact_mod_cast (show k+1 ≤ N+1 by omega)
    have hprod : |y| * t + ((k:ℝ)+1) ≤ t^2 := by
      dsimp [t]
      nlinarith [Real.sq_sqrt (show 0 ≤ (N:ℝ)+1 by positivity),
        mul_nonneg (abs_nonneg y) (Real.sqrt_nonneg (N+1:ℝ))]
    rw [rec_two]
    calc
      _ ≤ |y * H (k+1) y| + |((k:ℝ)+1)*H k y| := abs_sub _ _
      _ ≤ |y| * t^(k+1) + ((k:ℝ)+1)*t^k := by
        rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (k:ℝ)+1 by positivity)]
        gcongr
        · exact ih₁ (by omega)
        · exact ih₀ (by omega)
      _ = (|y| * t + ((k:ℝ)+1))*t^k := by ring
      _ ≤ t^2*t^k := mul_le_mul_of_nonneg_right hprod (pow_nonneg ht _)
      _ = _ := by change t^2*t^k=t^(k+2); ring

theorem envelope (n : ℕ) (y : ℝ) :
    |H n y| ≤ √(n.factorial:ℝ) * exp (√(n+1:ℝ) * (|y| + √(n+1:ℝ))) := by
  let s := √(n+1:ℝ)
  let t := |y|+s
  let f : ℝ := n.factorial
  have hs : 0 < s := by dsimp [s]; positivity
  have hf : 0 < f := by dsimp [f]; positivity
  have ht : 0 ≤ t := add_nonneg (abs_nonneg _) hs.le
  have hsq : s^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hnf : f ≤ (s^n)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hsq]
    have h : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast n.factorial_le_pow
    exact h.trans (by gcongr; linarith)
  have hroot : √f ≤ s^n := (Real.sqrt_le_iff).mpr ⟨pow_nonneg hs.le _, hnf⟩
  have hfs : f ≤ √f*s^n := by
    calc f = √f*√f := (Real.mul_self_sqrt hf.le).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)
  have he := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (s*t) (mul_nonneg hs.le ht) n)
  rw [mul_pow] at he
  apply (crude n y n le_rfl).trans
  apply le_of_mul_le_mul_left (a := s^n) _ (pow_pos hs n)
  calc
    _ ≤ exp (s*t)*f := he
    _ ≤ exp (s*t)*(√f*s^n) := mul_le_mul_of_nonneg_left hfs (exp_pos _).le
    _ = _ := by change _ = s^n*(√f*exp (s*t)); ring

theorem mgf (c : ℝ) : (∫ x, exp (c*x) ∂gaussianReal 0 1) = exp (c^2/2) := by
  have h := congrFun (mgf_id_gaussianReal (μ:=0) (v:=1)) c
  simpa [ProbabilityTheory.mgf] using h

theorem moment {σ p : ℝ} (hσ : 0 < σ) (hp : 0 < p) (heq : p*σ^2 = 2) (n : ℕ) :
    Integrable (fun x : ℝ => |H n (σ*x)|^p) (gaussianReal 0 1) ∧
      (∫ x, |H n (σ*x)|^p ∂gaussianReal 0 1) ≤
        2 * (n.factorial:ℝ)^(p/2) * exp (2*p*(n+1)) := by
  let s := √(n+1:ℝ)
  let c := p*s*σ
  let B := (n.factorial:ℝ)^(p/2) * exp (p*(n+1))
  have hsf : s^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hf : 0 < (n.factorial:ℝ) := by positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have bound (x : ℝ) : |H n (σ*x)|^p ≤ B*(exp (c*x)+exp (-c*x)) := by
    have hb := Real.rpow_le_rpow (abs_nonneg _) (envelope n (σ*x)) hp.le
    rw [Real.mul_rpow (Real.sqrt_nonneg _) (exp_pos _).le, ← Real.exp_mul,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hf.le] at hb
    have hsimp : (1/2:ℝ)*p = p/2 := by ring
    rw [hsimp, abs_mul, abs_of_pos hσ] at hb
    change _ ≤ _ * exp (s*(σ*|x|+s)*p) at hb
    have hx' : s*(σ*|x|+s)*p = p*(n+1)+c*|x| := by
      dsimp [c]; rw [← hsf]; ring
    rw [hx', Real.exp_add, ← mul_assoc] at hb
    apply hb.trans
    change B*exp (c*|x|) ≤ _
    apply mul_le_mul_of_nonneg_left _ hB
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [exp_pos (-c*x)]
    · rw [abs_of_neg hx, mul_neg, ← neg_mul]; linarith [exp_pos (c*x)]
  have fmeas : Continuous (fun x : ℝ => |H n (σ*x)|^p) := by
    have h : Continuous (H n) := (hermite n).continuous_aeval
    exact (h.comp (continuous_const.mul continuous_id)).abs.rpow_const (fun _ => Or.inr hp.le)
  have hbint := ((integrable_exp_mul_gaussianReal (μ:=0) (v:=1) c).add
    (integrable_exp_mul_gaussianReal (μ:=0) (v:=1) (-c))).const_mul B
  have hi : Integrable (fun x : ℝ => |H n (σ*x)|^p) (gaussianReal 0 1) := by
    apply hbint.mono' fmeas.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using bound x
  refine ⟨hi, (integral_mono hi hbint bound).trans_eq ?_⟩
  rw [MeasureTheory.integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add (integrable_exp_mul_gaussianReal _)
    (integrable_exp_mul_gaussianReal _), mgf, mgf, neg_sq]
  have hc : c^2/2 = p*(n+1) := by
    change (p*s*σ)^2/2 = _
    rw [← hsf]
    linear_combination (p*s^2/2)*heq
  rw [hc, show 2*p*((n:ℝ)+1) = p*(n+1)+p*(n+1) by ring, Real.exp_add]
  dsimp [B]
  ring

theorem absorb (a q : ℝ) (hq : 0 < q) (n : ℕ) :
    exp (a*n) ≤ exp (exp (a/q)*q) * (n.factorial:ℝ)^q := by
  let b := exp (a/q)
  have hf : 0 < (n.factorial:ℝ) := by positivity
  have hb : 0 < b := exp_pos _
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp b hb.le n)
  have hp := Real.rpow_le_rpow (pow_nonneg hb.le _) h hq.le
  rw [Real.mul_rpow (exp_pos _).le hf.le, ← Real.exp_mul] at hp
  change _ ≤ exp (b*q) * _
  apply le_trans _ hp
  apply le_of_eq
  dsimp [b]
  rw [← Real.rpow_natCast_mul (exp_pos _).le, ← Real.exp_mul]
  congr 1
  field_simp

end HermiteExample

theorem OMA.solution : type_of% @OMA.S_mo_495062.main := by
  intro σ hσ
  let p := 2/σ^2
  have hs : 0 < σ := by linarith
  have hp : 0 < p := by dsimp [p]; positivity
  have heq : p*σ^2 = 2 := by dsimp [p]; field_simp
  have hp2 : p < 2 := by
    dsimp [p]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  let q := 1-p/2
  have hq : 0 < q := by dsimp [q]; linarith
  refine ⟨2*exp (2*p)*exp (exp (2*p/q)*q), ?_⟩
  intro n
  obtain ⟨hi,hb⟩ := HermiteExample.moment hs hp heq n
  refine ⟨hi, hb.trans ?_⟩
  have ha := HermiteExample.absorb (2*p) q hq n
  have hf : 0 < (n.factorial:ℝ) := by positivity
  have ht : (n.factorial:ℝ)^(p/2) * (n.factorial:ℝ)^q = n.factorial := by
    rw [← Real.rpow_add hf, show p/2+q=1 by dsimp [q]; ring, Real.rpow_one]
  rw [show 2*p*((n:ℝ)+1)=2*p+2*p*n by ring, Real.exp_add]
  calc
    _ ≤ 2*(n.factorial:ℝ)^(p/2)*(exp (2*p)*(exp (exp (2*p/q)*q)*(n.factorial:ℝ)^q)) := by gcongr
    _ = _ := by linear_combination (2*exp (2*p)*exp (exp (2*p/q)*q))*ht
