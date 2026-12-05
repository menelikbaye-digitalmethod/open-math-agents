import OMAStatements.S_oeis_a247112
import Mathlib

namespace Forberg
open Finset Polynomial
noncomputable section

def W (b : ℕ) : Polynomial ℚ := (X+1)^b-1
def G (b : ℕ) : Polynomial ℚ := ∑ j ∈ range b, (X+1)^j

lemma W_factor (b : ℕ) : W b = X*G b := by
  unfold W G; have h := geom_sum_mul_add (X : Polynomial ℚ) b; linear_combination -h + (by ring : (0 : Polynomial ℚ)=0)

lemma g_zero (b : ℕ) : (G b).eval 0=(b:ℚ) := by simp [G,eval_finsetSum]

def basis (a b i : ℕ) : Polynomial ℚ := (W b)^i * W (a+b-b*i)
def pivot (a b i : ℕ) : Polynomial ℚ := (G b)^i * G (a+b-b*i)

lemma basis_factor (a b i : ℕ) : basis a b i=X^(i+1)*pivot a b i := by
  simp only [basis,pivot,W_factor,mul_pow,pow_succ]; ring

lemma pivot_nonzero {a b i : ℕ} (hb : 0 < b) (hi : b*i < a+b) : (pivot a b i).eval 0 ≠ 0 := by
  simp only [pivot,eval_mul,eval_pow,g_zero]; have := Nat.sub_pos_of_lt hi; positivity

def residual (a b k : ℕ) (c : ℕ → ℚ) : Polynomial ℚ :=
  (∑ i ∈ range k, C (c i)*basis a b i) - W b

lemma cancel_step {a b k : ℕ} (hb : 0 < b) (hi : b*k < a+b) (c : ℕ → ℚ)
    (hc : X^(k+1) ∣ residual a b k c) :
    ∃ c' : ℕ → ℚ, (∀ i < k, c' i=c i) ∧ X^(k+2) ∣ residual a b (k+1) c' := by
  obtain ⟨S,hS⟩ := hc
  let u := -(S.eval 0)/(pivot a b k).eval 0
  let c' := Function.update c k u
  have eq (i : ℕ) (h : i < k) : c' i=c i := Function.update_of_ne (ne_of_lt h) _ _
  refine ⟨c',eq,?_⟩
  have base : residual a b (k+1) c' = residual a b k c+C u*basis a b k := by
    simp only [residual,sum_range_succ,c', Function.update_self]
    have h : (∑ i ∈ range k, C (Function.update c k u i)*basis a b i) =
        ∑ i ∈ range k, C (c i)*basis a b i :=
      sum_congr rfl (fun i h => by rw [Function.update_of_ne (ne_of_lt (mem_range.mp h))])
    rw [h]; ring
  have z : (S + C u*pivot a b k).eval 0 = 0 := by
    simp only [eval_add,eval_mul,eval_C,u]; field_simp [pivot_nonzero hb hi]; ring
  have div : X ∣ S + C u*pivot a b k := X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using z)
  obtain ⟨q,hq⟩ := div
  refine ⟨q,?_⟩
  calc
    residual a b (k+1) c' = X^(k+1)*(S+C u*pivot a b k) := by rw [base,hS,basis_factor]; ring
    _ = _ := by rw [hq,pow_succ X (k+1)]; ring

/-- All k cancellations are triangular, over the rational field. -/
lemma stencil {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {K : ℕ} (hK : b*K < a+b) :
    ∃ c : ℕ → ℚ, c 0 = (b:ℚ)/(a+b) ∧ X^(K+2) ∣ residual a b (K+1) c := by
  induction K with
  | zero =>
    let c : ℕ → ℚ := fun _ => (b:ℚ)/(a+b)
    refine ⟨c,rfl,?_⟩
    have hres : residual a b 1 c = X*(C (c 0)*G (a+b)-G b) := by
      simp only [residual,sum_range_one,basis,Nat.mul_zero,Nat.sub_zero,pow_zero,one_mul,W_factor]; ring
    have z : (C (c 0)*G (a+b)-G b).eval 0 = 0 := by
      simp only [eval_sub,eval_mul,eval_C,g_zero,c,Nat.cast_add]; field_simp; ring
    obtain ⟨q,hq⟩ := X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using z)
    exact ⟨q,by rw [hres,hq];ring⟩
  | succ k ih =>
    obtain ⟨c,h0,hc⟩ := ih (by nlinarith)
    obtain ⟨c',he,hh⟩ := cancel_step hb hK c hc
    exact ⟨c',(he 0 (by omega)).trans h0,hh⟩

lemma residual_ne {a b K} (hb : 0 < b) (hn : ¬b ∣ a) (c : ℕ → ℚ) (h0 : c 0 ≠ 0) :
    residual a b (K+1) c ≠ 0 := by
  let z := Complex.exp (2*Real.pi*Complex.I/b)
  have hz : IsPrimitiveRoot z b := Complex.isPrimitiveRoot_exp b (by omega)
  let f := Rat.castHom ℂ
  have ew (i : ℕ) : eval₂ f (z-1) (W i) = z^i-1 := by simp [W,eval₂_pow,sub_add_cancel]
  have zeroW : eval₂ f (z-1) (W b)=0 := by rw [ew,hz.pow_eq_one, sub_self]
  have e (i : ℕ) (h : i ≠ 0) : eval₂ f (z-1) (C (c i)*basis a b i)=0 := by
    simp [basis,eval₂_pow,zeroW,h]
  intro hr
  have H := congrArg (eval₂ f (z-1)) hr
  simp only [residual,eval₂_finsetSum,eval₂_sub,eval₂_zero,zeroW,sub_zero] at H
  rw [sum_eq_single 0 (fun i _ hi => e i hi) (by simp)] at H
  simp only [basis,eval₂_mul,eval₂_C,Nat.mul_zero,Nat.sub_zero,pow_zero,one_mul,ew,pow_add,
    hz.pow_eq_one,mul_one] at H
  rcases mul_eq_zero.mp H with h|h
  · exact h0 (by change (c 0 : ℂ)=0 at h; exact_mod_cast h)
  · exact hn ((hz.pow_eq_one_iff_dvd _).mp (sub_eq_zero.mp h))

end
end Forberg

namespace Forberg
open Finset Polynomial Filter
noncomputable section

abbrev evalR (P : Polynomial ℚ) (v : ℝ) := P.eval₂ (Rat.castHom ℝ) v

def primitive (a b k : ℕ) (c : ℕ → ℚ) : Polynomial ℚ :=
  ∑ i ∈ range k, C (c i)*X^(a+b-b*i)

def root (b j : ℕ) : ℝ := (j:ℝ)^((b:ℝ)⁻¹)

def stepRatio (b j : ℕ) : ℝ := root b (j+1)/root b j-1

lemma power_root {b} (hb : 0 < b) (n : ℕ) : root b (n^b) = (n:ℝ) := by
  simp only [root,Nat.cast_pow]; exact Real.pow_rpow_inv_natCast (by positivity) (by omega)

lemma root_power {b} (hb : 0 < b) (j : ℕ) : (root b j)^b = (j:ℝ) :=
  Real.rpow_inv_natCast_pow (by positivity) (by omega)

lemma root_a (a b j : ℕ) : (root b j)^a = (j:ℝ)^((a:ℝ)/(b:ℝ)) := by
  rw [root,← Real.rpow_mul_natCast (by positivity)]; congr 1; ring

lemma root_pos {j} (b : ℕ) (hj : 0 < j) : 0 < root b j := Real.rpow_pos_of_pos (by exact_mod_cast hj) _

lemma ratio_data {b j} (hb : 0 < b) (hj : 0 < j) :
    0 < stepRatio b j ∧ stepRatio b j ≤ (j:ℝ)⁻¹ ∧
    (root b j)^b * evalR (W b) (stepRatio b j) = 1 ∧
    root b (j+1) = root b j*(1+stepRatio b j) := by
  let r := root b j; let s := root b (j+1); let t := stepRatio b j
  have hr := root_pos b hj
  have hrs : r < s := by
    apply Real.rpow_lt_rpow (by positivity) (by exact_mod_cast Nat.lt_succ_self j) (by positivity)
  have eq : s = r*(1+t) := by dsimp [r,s,t,stepRatio]; field_simp; ring
  have ht : 0 < t := by dsimp [t,stepRatio]; exact sub_pos.mpr ((one_lt_div hr).2 hrs)
  have eqw : r^b * ((t+1)^b-1)=1 := by
    have hy := root_power hb (j+1)
    change s^b=((j+1:ℕ):ℝ) at hy
    rw [eq,mul_pow,add_comm 1 t] at hy
    change r^b * ((t+1)^b-1)=1
    have hx : r^b=(j:ℝ) := root_power hb j
    push_cast at hy; nlinarith
  have tm : t+1 ≤ (t+1)^b := by
    simpa using (pow_le_pow_right₀ (by linarith : 1 ≤ t+1) hb)
  have eqw' : (j:ℝ)*((t+1)^b-1)=1 := by simpa only [r,root_power hb] using eqw
  refine ⟨ht,?_,?_,eq⟩
  · change t ≤ (j:ℝ)⁻¹
    rw [←one_div,le_div_iff₀ (by exact_mod_cast hj)]; nlinarith [mul_le_mul_of_nonneg_left tm (by positivity : 0 ≤ (j:ℝ))]
  · simpa [evalR,W,eval₂_pow,r,t] using eqw

lemma ratio_zero {b} (hb : 0 < b) : Tendsto (stepRatio b) atTop (nhds 0) := by
  have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply squeeze_zero' (g := fun j : ℕ => (j:ℝ)⁻¹) _ _ h
  · filter_upwards [eventually_ge_atTop 1] with j hj; exact (ratio_data hb hj).1.le
  · filter_upwards [eventually_ge_atTop 1] with j hj; exact (ratio_data hb hj).2.1

lemma unit_residual {a b K} (hK : b*K < a+b) (c : ℕ → ℚ) {j : ℕ} (hb : 0 < b) (hj : 0 < j) :
    let U := primitive a b (K+1) c
    evalR U (root b (j+1))-evalR U (root b j)-(root b j)^a =
      (root b j)^(a+b) * evalR (residual a b (K+1) c) (stepRatio b j) := by
  let r := root b j; let s := root b (j+1); let t := stepRatio b j
  let w := evalR (W b) t
  obtain ⟨_,_,hrw,hs⟩ := ratio_data hb hj
  change r^b * w=1 at hrw
  change s=r*(1+t) at hs
  have wt (i : ℕ) : r^(b*i)*w^i=1 := by rw [pow_mul,←mul_pow,hrw,one_pow]
  have right (i : ℕ) (hi : i ≤ K) : r^(a+b)*w^i=r^(a+b-b*i) := by
    have e : a+b=(a+b-b*i)+b*i := by have := Nat.mul_le_mul_left b hi; omega
    conv_lhs => rw [e,pow_add,mul_assoc,wt,mul_one]
  have wab : r^(a+b)*w=r^a := by rw [pow_add,mul_assoc,hrw,mul_one]
  have basisReal (i : ℕ) : evalR (basis a b i) t = w^i*((1+t)^(a+b-b*i)-1) := by
    simp only [basis,evalR,eval₂_mul,eval₂_pow,W,eval₂_sub,eval₂_add,eval₂_X,eval₂_one]
    simp only [w,evalR,W,eval₂_sub,eval₂_pow,eval₂_add,eval₂_X,eval₂_one,add_comm t 1]
  have summand (i : ℕ) (hi : i ∈ range (K+1)) :
      (c i:ℝ)*s^(a+b-b*i)-(c i:ℝ)*r^(a+b-b*i) = r^(a+b)*((c i:ℝ)*evalR (basis a b i) t) := by
    rw [hs,mul_pow,basisReal]
    have p := right i (by have := mem_range.mp hi; omega)
    linear_combination -(c i:ℝ)*((1+t)^(a+b-b*i)-1)*p
  change evalR (primitive a b (K+1) c) s-evalR (primitive a b (K+1) c) r-r^a =
      r^(a+b)*evalR (residual a b (K+1) c) t
  simp only [evalR,primitive,residual,eval₂_finsetSum,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,eval₂_sub]
  rw [mul_sub,Finset.mul_sum,←Finset.sum_sub_distrib]
  change _ = _ - r^(a+b)*w
  rw [wab]; congr 1
  exact sum_congr rfl summand

end
end Forberg

namespace Forberg
open Finset Polynomial Filter
open OMA.S_oeis_a247112
noncomputable section

def unitError (a b : ℕ) (R : Polynomial ℚ) (j : ℕ) : ℝ :=
  (root b j)^(a+b)*evalR R (stepRatio b j)

lemma strict_side {a b : ℕ} (hb : 0 < b) (R : Polynomial ℚ) (hR : R ≠ 0) :
    (∀ᶠ j : ℕ in atTop, 0 < unitError a b R j) ∨ (∀ᶠ j : ℕ in atTop, unitError a b R j < 0) := by
  obtain ⟨Q,he,hn⟩ := R.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hR 0
  simp only [map_zero,sub_zero] at he hn
  have hrat : Q.eval 0 ≠ 0 := fun h => hn (X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using h))
  have z : evalR Q 0 ≠ 0 := by
    have hh : evalR Q 0 = ((Q.eval 0:ℚ):ℝ) := by simp [evalR,coeff_zero_eq_eval_zero]
    rw [hh]; exact_mod_cast hrat
  have lim : Tendsto (fun j => evalR Q (stepRatio b j)) atTop (nhds (evalR Q 0)) :=
    (Q.continuous_eval₂ (Rat.castHom ℝ)).continuousAt.tendsto.comp (ratio_zero hb)
  have fac (j : ℕ) : unitError a b R j = (root b j)^(a+b)*(stepRatio b j)^(R.rootMultiplicity 0)*evalR Q (stepRatio b j) := by
    have F := congrArg (fun p : Polynomial ℚ => evalR p (stepRatio b j)) he
    change evalR R _ = evalR (X^R.rootMultiplicity 0*Q) _ at F
    simp only [evalR,eval₂_mul,eval₂_pow,eval₂_X] at F
    unfold unitError evalR; rw [F]; ring
  rcases lt_or_gt_of_ne z with h|h
  · right; filter_upwards [lim.eventually_lt_const h,eventually_ge_atTop 1] with j hj hpos
    rw [fac]; exact mul_neg_of_pos_of_neg (mul_pos (pow_pos (root_pos _ hpos) _) (pow_pos (ratio_data hb hpos).1 _)) hj
  · left; filter_upwards [lim.eventually_const_lt h,eventually_ge_atTop 1] with j hj hpos
    rw [fac]; exact mul_pos (mul_pos (pow_pos (root_pos _ hpos) _) (pow_pos (ratio_data hb hpos).1 _)) hj

lemma small_units {a b K : ℕ} (hb : 0 < b) (hK : a+b+(b+1) ≤ b*(K+2))
    {R : Polynomial ℚ} (hd : X^(K+2) ∣ R) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ j : ℕ in atTop, |unitError a b R j| * (root b j)^(b+1) ≤ C := by
  obtain ⟨Q,hQ⟩ := hd
  let U := |evalR Q 0|+1
  have hU : 0 < U := by dsimp [U]; positivity
  refine ⟨U,hU,?_⟩
  have upper : Tendsto (fun j => |evalR Q (stepRatio b j)|) atTop (nhds |evalR Q 0|) :=
    ((Q.continuous_eval₂ (Rat.castHom ℝ)).continuousAt.tendsto.comp (ratio_zero hb)).abs
  filter_upwards [upper.eventually_lt_const (by dsimp [U]; linarith : |evalR Q 0| < U),eventually_ge_atTop 1] with j hue hj
  let r := root b j; let t := stepRatio b j
  have hr : 1 ≤ r := Real.one_le_rpow (by exact_mod_cast hj) (by positivity)
  have ht := (ratio_data hb hj).1
  have htr : t*r^b ≤ 1 := by
    rw [show r^b=(j:ℝ) from root_power hb j]
    have p := (ratio_data hb hj).2.1
    change t ≤ (j:ℝ)⁻¹ at p
    rw [←one_div,le_div_iff₀ (by exact_mod_cast hj)] at p; exact p
  have mm : r^(a+b+(b+1))*t^(K+2) ≤ 1 := by
    calc
      r^(a+b+(b+1))*t^(K+2) ≤ r^(b*(K+2))*t^(K+2) := by
        apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr hK); exact pow_nonneg ht.le _
      _ = (t*r^b)^(K+2) := by rw [mul_pow,pow_mul]; ring
      _ ≤ 1 := pow_le_one₀ (mul_nonneg ht.le (by positivity)) htr
  have absR : |unitError a b R j| = r^(a+b)*t^(K+2)*|evalR Q t| := by
    rw [unitError,hQ]; simp only [evalR,eval₂_mul,eval₂_pow,eval₂_X,abs_mul]
    rw [abs_of_nonneg (pow_nonneg (zero_le_one.trans hr) _),abs_of_nonneg (pow_nonneg ht.le _)]; ring
  change |unitError a b R j| *r^(b+1) ≤ U
  rw [absR]
  calc
    _ = (r^(a+b+(b+1))*t^(K+2))*|evalR Q t| := by rw [pow_add]; ring
    _ ≤ 1*|evalR Q t| := mul_le_mul_of_nonneg_right mm (abs_nonneg _)
    _ ≤ U := by simpa [t] using hue.le

def onBlock (b : ℕ) (f : ℕ → ℝ) (n : ℕ) := ∑ j ∈ Ico (n^b) ((n+1)^b), f j

lemma n_le_base {b} (hb : 0 < b) (n : ℕ) : n ≤ n^b := by
  rcases n with _|n
  · simp
  · simpa using pow_le_pow_right₀ (by omega : 1 ≤ n+1) hb

lemma block_side {b} (hb : 0 < b) {f : ℕ → ℝ} (hs : ∀ᶠ j in atTop, 0 < f j) :
    ∀ᶠ n in atTop, 0 < onBlock b f n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  filter_upwards [eventually_ge_atTop N] with n hn
  have hAB : n^b < (n+1)^b := Nat.pow_lt_pow_left (by omega) hb.ne'
  apply sum_pos; · intro j hj; exact hN _ (hn.trans ((n_le_base hb n).trans (mem_Ico.mp hj).1))
  · exact ⟨n^b,mem_Ico.mpr ⟨le_rfl,hAB⟩⟩

lemma block_zero {b} (hb : 0 < b) {f : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ j in atTop, |f j| *(root b j)^(b+1) ≤ C) : Tendsto (onBlock b f) atTop (nhds 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have bound : ∀ᶠ n : ℕ in atTop, |onBlock b f n| ≤ (2^b*C)/(n:ℝ) := by
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn hpos
    let J := Ico (n^b) ((n+1)^b)
    have each (j : ℕ) (hj : j ∈ J) : |f j| ≤ C/(n:ℝ)^(b+1) := by
      have hi := (mem_Ico.mp hj).1
      have hh := hN j (hn.trans ((n_le_base hb n).trans hi))
      have nr : (n:ℝ) ≤ root b j := by
        rw [← power_root hb n]
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hi) (by positivity)
      apply (le_div_iff₀ (by positivity)).2
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) nr _) (abs_nonneg _)).trans hh
    change |∑ j ∈ J, f j| ≤ _
    calc
      _ ≤ ∑ j ∈ J, |f j| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _j ∈ J, C/(n:ℝ)^(b+1) := sum_le_sum each
      _ = (J.card:ℝ)*(C/(n:ℝ)^(b+1)) := by simp [nsmul_eq_mul]
      _ ≤ ((2:ℝ)*(n:ℝ))^b*(C/(n:ℝ)^(b+1)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hc : J.card ≤ (2*n)^b := by dsimp [J]; rw [Nat.card_Ico]; exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (by omega) _)
        exact_mod_cast hc
      _ = _ := by rw [mul_pow,pow_succ]; field_simp
  have lim : Tendsto (fun n : ℕ => (2^b*C)/(n:ℝ)) atTop (nhds 0) := by
    simp_rw [div_eq_mul_inv]; simpa using (tendsto_const_nhds (x:=(2^b*C))).mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 (squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) bound lim)

end
end Forberg

namespace Forberg
open Finset Polynomial Filter
open OMA.S_oeis_a247112
noncomputable section

lemma power_jump (D t r i : ℕ) : ∃ a : ℤ,
    ((D*t+r:ℕ):ℤ)^i=(r:ℤ)^i+(D:ℤ)*a := by
  induction i with
  | zero => exact ⟨0,by simp⟩
  | succ i ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨(t:ℤ)*(r:ℤ)^i+k*((D*t+r:ℕ):ℤ),?_⟩
    rw [pow_succ,pow_succ,hk]; push_cast; ring

lemma period (P : Polynomial ℚ) : ∃ D : ℕ, 0 < D ∧ ∀ r t : ℕ, ∃ z : ℤ,
    P.eval ((D*t+r:ℕ):ℚ)=P.eval (r:ℚ)+(z:ℚ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨D,hD,p1⟩ := hp; obtain ⟨K,hK,q1⟩ := hq
    refine ⟨D*K,by positivity,?_⟩; intro r t
    obtain ⟨v,hv⟩ := p1 r (K*t); obtain ⟨w,hw⟩ := q1 r (D*t)
    rw [←Nat.mul_assoc] at hv; rw [←Nat.mul_assoc,Nat.mul_comm K D] at hw
    exact ⟨v+w,by rw [eval_add,eval_add,hv,hw]; push_cast;ring⟩
  | monomial i c =>
    refine ⟨c.den,c.den_pos,?_⟩; intro r t
    obtain ⟨z,hz⟩ := power_jump c.den t r i
    have hq : ((c.den*t+r:ℕ):ℚ)^i = (r:ℚ)^i+(c.den:ℚ)*(z:ℚ) := by exact_mod_cast hz
    refine ⟨c.num*z,?_⟩
    rw [eval_monomial,eval_monomial,hq]
    push_cast
    have hh : (c.num:ℚ)/(c.den:ℚ)=c := c.num_div_den
    have hc : c*(c.den:ℚ) = (c.num:ℚ) := ((eq_div_iff (by exact_mod_cast c.den_nz : (c.den:ℚ)≠0)).mp hh.symm)
    linear_combination (z:ℚ)*hc

lemma floor_side (q : ℚ) (e : ℕ → ℝ) (he : Tendsto e atTop (nhds 0))
    (hs : (∀ᶠ n in atTop, 0 < e n) ∨ (∀ᶠ n in atTop, e n < 0)) :
    ∃ z : ℤ, 0 ≤ q-(z:ℚ) ∧ q-(z:ℚ) ≤ 1 ∧ ∀ᶠ n in atTop, ⌊(q:ℝ)+e n⌋ = z := by
  rcases hs with hp|hm
  · let z := ⌊q⌋
    have h1 : (z:ℚ) ≤ q := Int.floor_le _
    have h2 : q < (z:ℚ)+1 := Int.lt_floor_add_one _
    refine ⟨z,by linarith,by linarith,?_⟩
    have hr1 : (z:ℝ) ≤ (q:ℝ) := by exact_mod_cast h1
    have hr2 : (q:ℝ) < (z:ℝ)+1 := by exact_mod_cast h2
    filter_upwards [hp,he.eventually_lt_const (by linarith : 0 < (z:ℝ)+1-(q:ℝ))] with n hp hsmall
    exact Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  · let z := ⌈q⌉-1
    have h1 : (z:ℚ) < q := by dsimp [z]; push_cast; linarith [Int.ceil_lt_add_one q]
    have h2 : q ≤ (z:ℚ)+1 := by dsimp [z]; push_cast; simpa using Int.le_ceil q
    refine ⟨z,by linarith,by linarith,?_⟩
    have hr1 : (z:ℝ) < (q:ℝ) := by exact_mod_cast h1
    have hr2 : (q:ℝ) ≤ (z:ℝ)+1 := by exact_mod_cast h2
    filter_upwards [hm,he.eventually_const_lt (by linarith : (z:ℝ)-(q:ℝ)<0)] with n hm hsmall
    exact Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩

lemma round_result {a b : ℕ} (P : Polynomial ℚ)
    (he : Tendsto (fun n : ℕ => block a b n - ((P.eval (n:ℚ):ℚ):ℝ)) atTop (nhds 0))
    (hs : (∀ᶠ n : ℕ in atTop,0 < block a b n - ((P.eval (n:ℚ):ℚ):ℝ)) ∨
          (∀ᶠ n : ℕ in atTop,block a b n - ((P.eval (n:ℚ):ℚ):ℝ) < 0)) :
    ∃ D : ℕ, 0 < D ∧ ∀ r : Fin D, ∃ F C R : Polynomial ℚ, ∃ u : ℚ,
      0 ≤ u ∧ u ≤ 1 ∧
      (∀ᶠ t : ℕ in atTop, let n := D*t+r.val
        (⌊block a b n⌋:ℚ)=F.eval (n:ℚ) ∧ (⌈block a b n⌉:ℚ)=C.eval (n:ℚ) ∧
        (⌊block a b n+1/2⌋:ℚ)=R.eval (n:ℚ)) ∧
      Tendsto (fun t : ℕ => Int.fract (block a b (D*t+r.val))) atTop (nhds (u:ℝ)) ∧
      ((∀ᶠ t : ℕ in atTop, (u:ℝ) < Int.fract (block a b (D*t+r.val))) ∨
       (∀ᶠ t : ℕ in atTop, Int.fract (block a b (D*t+r.val)) < (u:ℝ))) := by
  obtain ⟨D,hD,hperiod⟩ := period P
  refine ⟨D,hD,?_⟩; intro r
  let N (t : ℕ) := D*t+r.val
  let e (t : ℕ) := block a b (N t) - ((P.eval (N t:ℚ):ℚ):ℝ)
  let q := P.eval (r.val:ℚ)
  have toN : Tendsto N atTop atTop := by
    apply tendsto_atTop_atTop.mpr; intro n
    refine ⟨n,?_⟩; intro t ht
    dsimp [N]; nlinarith
  have limE : Tendsto e atTop (nhds 0) := he.comp toN
  have signE : (∀ᶠ t in atTop, 0 < e t) ∨ (∀ᶠ t in atTop, e t < 0) :=
    hs.imp toN.eventually toN.eventually
  obtain ⟨k,hk,hk',ef⟩ := floor_side q e limE signE
  obtain ⟨s,_,_,er⟩ := floor_side (q+1/2) e limE signE
  obtain ⟨c,_,_,ec⟩ := floor_side (-q) (fun t => -e t) (by simpa using limE.neg) (by
    rcases signE with h|h
    · exact Or.inr (h.mono fun _ hp => neg_lt_zero.mpr hp)
    · exact Or.inl (h.mono fun _ hp => neg_pos.mpr hp))
  let F := P + Polynomial.C ((k:ℚ)-q)
  let C := P + Polynomial.C (-(c:ℚ)-q)
  let R := P + Polynomial.C ((s:ℚ)-q)
  have eqs : ∀ᶠ t in atTop, (⌊block a b (N t)⌋:ℚ)=F.eval (N t:ℚ) ∧
      (⌈block a b (N t)⌉:ℚ)=C.eval (N t:ℚ) ∧ (⌊block a b (N t)+1/2⌋:ℚ)=R.eval (N t:ℚ) := by
    filter_upwards [ef,er,ec] with t hf hr hc
    obtain ⟨z,hz⟩ := hperiod r.val t
    change P.eval (N t:ℚ)=q+(z:ℚ) at hz
    have hzr : ((P.eval (N t:ℚ):ℚ):ℝ)=(q:ℝ)+(z:ℝ) := by exact_mod_cast hz
    have B : block a b (N t) = ((q:ℝ)+e t)+(z:ℝ) := by dsimp [e]; linarith
    have B' : -block a b (N t) = ((-q:ℚ):ℝ) + -e t + ((-z:ℤ):ℝ) := by push_cast; linarith
    have B'' : block a b (N t)+1/2 = ((q+1/2:ℚ):ℝ) + e t + (z:ℝ) := by push_cast; linarith
    refine ⟨?_,?_,?_⟩
    · rw [B,Int.floor_add_intCast,hf]; simp [F,hz]; ring
    · have hcneg : ⌈block a b (N t)⌉ = -⌊-block a b (N t)⌋ := by simp [Int.floor_neg]
      rw [hcneg,B',Int.floor_add_intCast,hc]; simp [C,hz]; ring
    · rw [B'',Int.floor_add_intCast,hr]; simp [R,hz]; ring
  refine ⟨F,C,R,q-(k:ℚ),hk,hk',eqs,?_⟩
  have eqFrac : (fun t => Int.fract (block a b (N t))) =ᶠ[atTop] (fun t => ((q-(k:ℚ):ℚ):ℝ)+e t) := by
    filter_upwards [eqs] with t ht
    have hf : (⌊block a b (N t)⌋:ℝ)=((P.eval (N t:ℚ):ℚ):ℝ)+((k:ℤ):ℝ)-(q:ℝ) := by
      have h := ht.1
      simp only [F,eval_add,eval_C] at h
      have hh : (⌊block a b (N t)⌋:ℝ)=((P.eval (N t:ℚ):ℚ):ℝ)+((k:ℝ)-(q:ℝ)) := by exact_mod_cast h
      linarith
    simp only [Int.fract,e,Rat.cast_sub,Rat.cast_intCast]; linarith
  constructor
  · apply Tendsto.congr' eqFrac.symm
    simpa using (tendsto_const_nhds (x:=((q-(k:ℚ):ℚ):ℝ))).add limE
  · rcases signE with h|h
    · left
      filter_upwards [eqFrac,h] with t ht he
      change ((q-(k:ℚ):ℚ):ℝ) < Int.fract (block a b (N t))
      rw [ht]; exact lt_add_of_pos_right _ he
    · right
      filter_upwards [eqFrac,h] with t ht he
      change Int.fract (block a b (N t)) < ((q-(k:ℚ):ℚ):ℝ)
      rw [ht]; exact add_lt_of_neg_right _ he

end
end Forberg

namespace Forberg
open Finset Polynomial Filter
noncomputable section

lemma rec_of_residues (f : ℕ → ℤ) (D : ℕ) (hD : 0 < D)
    (h : ∀ r : Fin D, ∃ P : Polynomial ℚ,
      ∀ᶠ t : ℕ in atTop,(f (D*t+r.val):ℚ)=P.eval ((D*t+r.val:ℕ):ℚ)) : OMA.S_oeis_a247112.integerRecurrence f := by
  classical
  choose P hP using h
  have hN (r : Fin D) := eventually_atTop.mp (hP r)
  choose N hN using hN
  let T := ∑ r : Fin D, N r
  let Q (r : Fin D) := (P r).comp (C (D:ℚ)*X+C (r.val:ℚ))
  let k := (∑ r : Fin D, (Q r).natDegree)+1
  refine ⟨D,k,hD,by dsimp [k]; omega,?_⟩
  filter_upwards [eventually_ge_atTop (D*T)] with n hn
  let r : Fin D := ⟨n%D,Nat.mod_lt _ hD⟩
  let t := n/D
  have he : D*t+r.val=n := by dsimp [r,t]; exact Nat.div_add_mod _ _
  have ht : N r ≤ t := by
    have h₁ : N r ≤ T := single_le_sum (f:=fun r => N r) (fun i _ => Nat.zero_le _) (mem_univ r)
    exact h₁.trans ((Nat.le_div_iff_mul_le hD).mpr (by simpa [Nat.mul_comm] using hn))
  have hd : (Q r).natDegree < k := (single_le_sum (f:=fun r => (Q r).natDegree) (fun i _ => Nat.zero_le _) (mem_univ r)).trans_lt (Nat.lt_succ_self _)
  have z := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hd) (t:ℚ)
  rw [fwdDiff_iter_eq_sum_shift] at z
  change (∑ j ∈ range (k+1), ((-1:ℤ)^(k-j)*(k.choose j:ℤ)) • (Q r).eval ((t:ℚ)+j • (1:ℚ)))=0 at z
  have v (j : ℕ) : (Q r).eval ((t:ℚ)+j • (1:ℚ)) = (f (n+D*j):ℚ) := by
    have v := hN r (t+j) (by omega)
    have sign : D*(t+j)+r.val=n+D*j := by rw [←he]; ring
    rw [sign] at v
    rw [v]; simp only [Q,eval_comp,eval_add,eval_mul,eval_X,eval_C,nsmul_eq_mul,mul_one]
    congr 1
    calc
      _ = ((D*(t+j)+r.val:ℕ):ℚ) := by push_cast; ring
      _ = _ := by rw [sign]
  simp only [v,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast] at z
  exact_mod_cast z

end
end Forberg

namespace Forberg
open Finset Polynomial Filter
open OMA.S_oeis_a247112
noncomputable section

lemma eval_real_rat (Q : Polynomial ℚ) (q : ℚ) : evalR Q (q:ℝ)=((Q.eval q:ℚ):ℝ) := by
  exact eval₂_at_apply (p:=Q) (Rat.castHom ℝ) q

def blockPoly (Q : Polynomial ℚ) (a : ℕ) : Polynomial ℚ := Q.comp (X+1)-Q-X^a

lemma block_identity {a b K} (hb : 0 < b) (hK : b*K < a+b) (c : ℕ → ℚ) {n : ℕ} (hn : 0 < n) :
    let R := residual a b (K+1) c
    let U := primitive a b (K+1) c
    block a b n - (( (blockPoly U a).eval (n:ℚ):ℚ):ℝ) = -onBlock b (unitError a b R) n := by
  let A := n^b; let B := (n+1)^b
  let U := primitive a b (K+1) c; let R := residual a b (K+1) c
  let F (j : ℕ) := evalR U (root b j)
  let f (j : ℕ) : ℝ := (j:ℝ)^((a:ℝ)/(b:ℝ))
  have hAB : A < B := Nat.pow_lt_pow_left (by omega) hb.ne'
  have der (j : ℕ) (hj : j ∈ Ico A B) : F (j+1)-F j = f j+unitError a b R j := by
    have hjp : 0 < j := (pow_pos hn b).trans_le (mem_Ico.mp hj).1
    have t := unit_residual hK c hb hjp
    change F (j+1)-F j-(root b j)^a=unitError a b R j at t
    rw [root_a] at t; exact eq_add_of_sub_eq' t
  have telescope : (∑ j ∈ Ico A B, (F (j+1)-F j))=F B-F A := by
    rw [sum_Ico_eq_sub _ hAB.le,sum_range_sub,sum_range_sub]; ring
  rw [sum_congr rfl der,sum_add_distrib] at telescope
  have spl : Ico A B = insert A (Ioo A B) := by ext j; simp; omega
  have sumb : (∑ j ∈ Ico A B, f j)=f A+block a b n := by
    unfold block; change _ = f A+∑ j ∈ Ioo A B, f j
    rw [spl,sum_insert (by simp)]
  rw [sumb] at telescope
  have fa : f A=(n:ℝ)^a := by change ((n^b:ℕ):ℝ)^((a:ℝ)/(b:ℝ))=_; rw [←root_a,power_root hb]
  have wa : F A=evalR U (n:ℝ) := by simp [F,A,power_root hb]
  have wb : F B=evalR U ((n+1:ℕ):ℝ) := by simp [F,B,power_root hb]
  rw [fa,wa,wb] at telescope
  have poly : (((blockPoly U a).eval (n:ℚ):ℚ):ℝ) =
      evalR U ((n+1:ℕ):ℝ)-evalR U (n:ℝ)-(n:ℝ)^a := by
    have e1 := eval_real_rat U ((n+1:ℕ):ℚ)
    have e0 := eval_real_rat U (n:ℚ)
    push_cast at e1 e0 ⊢
    rw [e1,e0]; simp [blockPoly,eval_comp]
  change block a b n-(((blockPoly U a).eval (n:ℚ):ℚ):ℝ)=-∑ j ∈ Ico A B, unitError a b R j
  rw [poly]; linarith

lemma approximation {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : ¬b ∣ a) :
    ∃ P : Polynomial ℚ, Tendsto (fun n : ℕ => block a b n-((P.eval (n:ℚ):ℚ):ℝ)) atTop (nhds 0) ∧
    ((∀ᶠ n : ℕ in atTop,0 < block a b n-((P.eval (n:ℚ):ℚ):ℝ)) ∨
     (∀ᶠ n : ℕ in atTop,block a b n-((P.eval (n:ℚ):ℚ):ℝ) < 0)) := by
  let K := a/b+1
  have re := Nat.mod_add_div a b
  have hr := Nat.mod_lt a hb
  have hr' : 0 < a%b := Nat.pos_of_ne_zero (fun hz => hn (Nat.dvd_of_mod_eq_zero hz))
  have cut : b*K < a+b := by dsimp [K]; nlinarith
  have small : a+b+(b+1) ≤ b*(K+2) := by dsimp [K]; nlinarith
  obtain ⟨c,h0,hs⟩ := stencil ha hb cut
  let R := residual a b (K+1) c; let U := primitive a b (K+1) c
  let f := unitError a b R
  let P := blockPoly U a
  let e (n : ℕ) := block a b n-((P.eval (n:ℚ):ℚ):ℝ)
  have hR : R ≠ 0 := residual_ne hb hn c (by rw [h0]; positivity)
  obtain ⟨L,hL,hunits⟩ := small_units (R:=R) hb small hs
  have eq : e =ᶠ[atTop] (fun n => -onBlock b f n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn; exact block_identity hb cut c hn
  have lim := block_zero (f:=f) hb hL hunits
  refine ⟨P,Tendsto.congr' eq.symm (by simpa using lim.neg),?_⟩
  rcases strict_side (a:=a) hb R hR with pos|neg
  · right
    filter_upwards [block_side (b:=b) hb pos,eq] with n hp he
    change e n < 0; rw [he]; exact neg_lt_zero.mpr hp
  · left
    have pos : ∀ᶠ j : ℕ in atTop, 0 < -f j := neg.mono fun _ h => neg_pos.mpr h
    filter_upwards [block_side (b:=b) hb pos,eq] with n h he
    change 0 < e n; rw [he]; simpa [onBlock] using h

theorem result : OMA.S_oeis_a247112.Statement := by
  intro a b ha hb hn
  obtain ⟨P,he,hs⟩ := approximation ha hb hn
  have law : residueLaw a b := round_result P he hs
  refine ⟨law,?_⟩
  obtain ⟨D,hD,h⟩ := law
  refine ⟨rec_of_residues (fun n => ⌊block a b n⌋) D hD ?_,
    rec_of_residues (fun n => ⌈block a b n⌉) D hD ?_,
    rec_of_residues (fun n => ⌊block a b n+1/2⌋) D hD ?_⟩
  · intro r; obtain ⟨F,C,R,u,_,_,hed,_⟩ := h r
    exact ⟨F,hed.mono fun _ hit => hit.1⟩
  · intro r; obtain ⟨F,C,R,u,_,_,hed,_⟩ := h r
    exact ⟨C,hed.mono fun _ hit => hit.2.1⟩
  · intro r; obtain ⟨F,C,R,u,_,_,hed,_⟩ := h r
    exact ⟨R,hed.mono fun _ hit => hit.2.2⟩

end
end Forberg

theorem OMA.solution : type_of% @OMA.S_oeis_a247112.main := Forberg.result
