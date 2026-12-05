import OMAStatements.S_mo_342070
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
 
/-!
Matched binomial tails and likelihood at the Clopper–Pearson endpoints.
Source: MathOverflow question 342070, asked by user113925.
The argument below proves both comparisons for every tail probability below one half.
-/

open Set Filter
open scoped BigOperators Topology
open OMA.S_mo_342070
namespace A

lemma O (n k : ℕ) : Continuous (mass n k) := by
  unfold mass
  fun_prop

lemma J (n k : ℕ) : Continuous (lowerTail n k) := by
  unfold lowerTail mass
  fun_prop

lemma K (n k : ℕ) : Continuous (upperTail n k) := by
  unfold upperTail mass
  fun_prop

lemma l {n k : ℕ} (hk : k ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    0 < mass n k x := by
  have hc : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  exact mul_pos (mul_pos hc (pow_pos hx.1 _)) (pow_pos (sub_pos.mpr hx.2) _)

lemma V (x : ℝ) (hx : x ≠ 0) (k : ℕ) :
    (k:ℝ) * x^(k-1) = (k:ℝ)*x^k/x := by
  cases k with
  | zero => simp
  | succ k => simp only [Nat.succ_sub_one, pow_succ]; field_simp

lemma E {n k : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt (mass n k)
      (mass n k x * ((k:ℝ)/x - ((n-k:ℕ):ℝ)/(1-x))) x := by
  have hh := (((hasDerivAt_id x).pow k).const_mul (n.choose k : ℝ)).mul
    (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).pow (n-k))
  apply hh.congr_deriv
  simp only [Pi.pow_apply, Pi.sub_apply, id_eq, mul_one, zero_sub, mul_neg]
  rw [V x (ne_of_gt hx.1), V (1-x) (ne_of_gt (sub_pos.mpr hx.2))]
  unfold mass
  ring

lemma W {n k : ℕ} (hk : k < n) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    ((k+1:ℕ):ℝ)*mass n (k+1) x/x = ((n-k:ℕ):ℝ)*mass n k x/(1-x) := by
  have hc : (n.choose (k+1):ℝ) * ((k+1:ℕ):ℝ) = (n.choose k:ℝ) * ((n-k:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  have e : n-k = n-(k+1)+1 := by omega
  have hp : x ≠ 0 := ne_of_gt hx.1
  have hq : 1-x ≠ 0 := ne_of_gt (sub_pos.mpr hx.2)
  unfold mass
  rw [show (1-x)^(n-k) = (1-x)^(n-(k+1))*(1-x) by rw [e, pow_succ], pow_succ x k]
  calc
    _ = ((n.choose (k+1):ℝ)*((k+1:ℕ):ℝ)) * x^k * (1-x)^(n-(k+1)) := by field_simp
    _ = _ := by rw [hc]; field_simp

lemma P {n k : ℕ} (hk : k ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt (lowerTail n k) (- (((n-k:ℕ):ℝ) * mass n k x / (1-x))) x := by
  induction k with
  | zero =>
    have eqf : lowerTail n 0 = mass n 0 := by funext y; simp [lowerTail]
    rw [eqf]
    apply (E (n:=n) (k:=0) hx).congr_deriv
    push_cast; ring
  | succ k ih =>
    have hl := (ih (by omega)).add (E (n:=n) (k:=k+1) hx)
    have ha := W (n:=n) (k:=k) (by omega) hx
    have eqf : lowerTail n (k+1) = lowerTail n k + mass n (k+1) := by
      funext y; simp [lowerTail, Finset.sum_range_succ]
    rw [eqf]
    apply hl.congr_deriv
    linear_combination ha

lemma C {n k : ℕ} (hk : k ≤ n) (x : ℝ) :
    lowerTail n k x + upperTail n k x = 1 + mass n k x := by
  have full : ∑ j ∈ Finset.range (n+1), mass n j x = 1 := by
    simpa [mass, mul_comm, mul_left_comm, mul_assoc] using (add_pow x (1-x) n).symm
  have join := Finset.sum_range_add_sum_Ico (fun j => mass n j x) (show k ≤ n+1 by omega)
  rw [Finset.Ico_add_one_right_eq_Icc] at join
  unfold lowerTail upperTail
  rw [Finset.sum_range_succ]
  linarith

lemma Y {n k : ℕ} (hk : k ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt (upperTail n k) ((k:ℝ)*mass n k x/x) x := by
  have hh := ((hasDerivAt_const x (1:ℝ)).add (E (n:=n) (k:=k) hx)).sub (P hk hx)
  have eqf : upperTail n k = (fun _ => (1:ℝ)) + mass n k - lowerTail n k := by
    funext y
    have := C hk y
    change upperTail n k y = 1 + mass n k y - lowerTail n k y
    linarith
  rw [eqf]
  apply hh.congr_deriv
  ring

lemma q {n k : ℕ} (hk : 0 < k) : mass n k 0 = 0 := by
  simp [mass,zero_pow (Nat.ne_of_gt hk)]
lemma m {n k : ℕ} (hk : k < n) : mass n k 1 = 0 := by
  simp [mass,zero_pow (show n-k ≠ 0 by omega)]
lemma Q {n k : ℕ} (hk : k < n) : lowerTail n k 1 = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  exact m (by have := Finset.mem_range.mp hi; omega)
lemma N {n k : ℕ} (hk : 0 < k) : upperTail n k 0 = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  exact q (lt_of_lt_of_le hk (Finset.mem_Icc.mp hi).1)

lemma D {f : ℝ → ℝ} (hm : StrictMonoOn f (Icc 0 1)) (hc : Continuous f)
    (h₀ : f 0 = 0) (h₁ : f 1 = 1) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t, g t ∈ Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc 0 1, f (g t) = t) ∧ g 0 = 0 ∧
      ∀ t ∈ Set.Ioo 0 1, g t ∈ Set.Ioo 0 1 := by
  let I := Icc (0:ℝ) 1
  have image : f '' I = I := by
    dsimp [I]; rw [hc.continuousOn.image_Icc_of_monotoneOn zero_le_one hm.monotoneOn,h₀,h₁]
  let e : I ≃o I := (hm.orderIso f I).trans (OrderIso.setCongr _ _ image)
  let g (t : ℝ) : ℝ := (e.symm (projIcc 0 1 zero_le_one t) : I)
  have mem (t : ℝ) : g t ∈ Set.Icc 0 1 := (e.symm _).property
  have eqn (t : ℝ) (ht : t ∈ Set.Icc 0 1) : f (g t) = t := by
    have he := congrArg Subtype.val (e.apply_symm_apply (projIcc 0 1 zero_le_one t))
    change f (g t) = (projIcc 0 1 zero_le_one t : I) at he
    simpa [projIcc_of_mem zero_le_one ht] using he
  refine ⟨g, continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc), mem, eqn, ?_, ?_⟩
  · apply hm.injOn (mem 0) (by simp)
    rw [eqn 0 (by simp),h₀]
  · intro t ht
    have h := eqn t ⟨ht.1.le,ht.2.le⟩
    constructor
    · refine (mem t).1.lt_of_ne ?_
      intro z; rw [← z,h₀] at h; exact ht.1.ne h
    · refine (mem t).2.lt_of_ne ?_
      intro z; rw [z,h₁] at h; exact ht.2.ne h.symm

lemma F {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hc : Continuous f) (hz : f 0 = 0)
    (hd : ∀ t ∈ Set.Ioc (0:ℝ) T, f t < 0 → ∃ d, 0 < d ∧ HasDerivAt f d t) :
    0 ≤ f T := by
  by_contra! q23
  obtain ⟨c,hcI,q8⟩ := isCompact_Icc.exists_isMinOn (s:=Icc 0 T)
    (Set.nonempty_Icc.mpr hT.le) hc.continuousOn
  have cneg : f c < 0 := (isMinOn_iff.mp q8 T (right_mem_Icc.mpr hT.le)).trans_lt q23
  have cpos : 0 < c := hcI.1.lt_of_ne (fun h => by rw [← h,hz] at cneg; exact lt_irrefl _ cneg)
  obtain ⟨d,dpos,dh⟩ := hd c ⟨cpos,hcI.2⟩ cneg
  have hs := dh.tendsto_slope_zero_left.eventually (Ioi_mem_nhds dpos)
  have q5 : ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 := self_mem_nhdsWithin
  have q7 : ∀ᶠ t : ℝ in 𝓝[<] 0, -c < t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (neg_neg_of_pos cpos))
  obtain ⟨t,ht,q5,q7⟩ := (hs.and (q5.and q7)).exists
  have hmin' := isMinOn_iff.mp q8 (c+t) (show c+t ∈ Set.Icc 0 T from ⟨by linarith, by linarith [hcI.2]⟩)
  change 0 < t⁻¹ * (f (c+t)-f c) at ht
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr q5.le) (sub_nonneg.mpr hmin'))) ht

/-- Log likelihood on a pair of odds symmetric around the geometric mean s. -/
noncomputable def gap (a b s r : ℝ) : ℝ :=
  (a-b) * Real.log r + (a+b) * (Real.log (s+r) - Real.log (1+s*r))

lemma Z {a b s r : ℝ} (hab : a ≤ b) (hs : 0 < s) (hc : a ≤ b*s) (hr : 1 ≤ r) :
    gap a b s r ≤ 0 := by
  let g := gap a b s
  have dh (z : ℝ) (hz : 0 < z) : HasDerivAt g
      ((a-b)/z + (a+b)*(1/(s+z)-s/(1+s*z))) z := by
    have d₁ := (Real.hasDerivAt_log hz.ne').const_mul (a-b)
    have d₂ := ((hasDerivAt_id z).const_add s).log (by positivity : s+z ≠ 0)
    have d₃ := (((hasDerivAt_id z).const_mul s).const_add 1).log (by positivity : 1+s*z ≠ 0)
    apply (d₁.add ((d₂.sub d₃).const_mul (a+b))).congr_deriv
    simp [div_eq_mul_inv]
  have hg : AntitoneOn g (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · intro z hz; exact (dh z hz).continuousAt.continuousWithinAt
    · intro z hz; exact (dh z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' : 0 < z := interior_subset hz
      rw [(dh z hz').deriv]
      have den : 0 < z*(s+z)*(1+s*z) := by positivity
      apply nonpos_of_mul_nonpos_left (b := z*(s+z)*(1+s*z)) _ den
      calc
        _ = (a-b)*s*(z-1)^2 + 2*z*(1+s)*(a-b*s) := by
          field_simp [ne_of_gt hz',show s+z ≠ 0 by positivity,show 1+s*z ≠ 0 by positivity]
          ring
        _ ≤ 0 := add_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) hs.le) (sq_nonneg _))
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hc))
  have z := hg (show (1:ℝ) ∈ Set.Ioi 0 by norm_num) (show r ∈ Set.Ioi 0 from lt_of_lt_of_le zero_lt_one hr) hr
  simpa [g,gap,add_comm s 1] using z

lemma R {n k : ℕ} (q9 : 2*k ≤ n) (hk : 0 < k)
    {u v : ℝ} (hu : u ∈ Set.Ioo 0 1) (hv : v ∈ Set.Ioo 0 1) (huv : u < v)
    (hm : mass n k u < mass n k v) :
    (((n-k:ℕ):ℝ))^2*u*v < (k:ℝ)^2*(1-u)*(1-v) := by
  let a : ℝ := k
  let b : ℝ := n-k
  have q6 : b = ((n-k:ℕ):ℝ) := by dsimp [b]; exact (Nat.cast_sub (by omega : k ≤ n)).symm
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hk
  have hab : a ≤ b := by rw [q6]; dsimp [a]; exact_mod_cast (show k ≤ n-k by omega)
  have hb : 0 < b := ha.trans_le hab
  have hu' : 0 < 1-u := sub_pos.mpr hu.2
  have hv' : 0 < 1-v := sub_pos.mpr hv.2
  let x := u/(1-u)
  let y := v/(1-v)
  have hx : 0 < x := div_pos hu.1 hu'
  have hy : 0 < y := div_pos hv.1 hv'
  have hxy : x < y := by
    dsimp [x,y]; apply (div_lt_div_iff₀ hu' hv').2; nlinarith
  let r := Real.sqrt (y/x)
  have hr0 : 0 < r := Real.sqrt_pos.2 (div_pos hy hx)
  have hr2 : r^2 = y/x := Real.sq_sqrt (div_nonneg hy.le hx.le)
  have q14 : r^2*x=y := (eq_div_iff hx.ne').mp hr2
  have hr : 1 ≤ r := by
    have : 1 < y/x := (one_lt_div hx).2 hxy
    nlinarith
  let s := x*r
  have hs : 0 < s := mul_pos hx hr0
  have sy : s*r = y := by dsimp [s]; nlinarith only [q14]
  have su : s/(s+r)=u := by
    apply (div_eq_iff (show s+r ≠ 0 by positivity)).2
    have hxu : x*(1-u)=u := div_mul_cancel₀ _ hu'.ne'
    dsimp [s]; linear_combination r*hxu
  have sv : (s*r)/(1+s*r)=v := by
    apply (div_eq_iff (show 1+s*r ≠ 0 by positivity)).2
    rw [sy]
    have hyv : y*(1-v)=v := div_mul_cancel₀ _ hv'.ne'
    linarith
  have su' : r/(s+r)=1-u := by rw [← su]; field_simp; ring
  have sv' : 1/(1+s*r)=1-v := by rw [← sv]; field_simp; ring
  have hc : (0:ℝ)<n.choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have pl (p : ℝ) (hp : p ∈ Set.Ioo 0 1) : 0 < mass n k p :=
    mul_pos (mul_pos hc (pow_pos hp.1 _)) (pow_pos (sub_pos.mpr hp.2) _)
  have hl := Real.log_lt_log (pl u hu) hm
  have logm (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
      Real.log (mass n k p)=Real.log (n.choose k : ℝ)+a*Real.log p+b*Real.log (1-p) := by
    simp only [mass,Real.log_mul (ne_of_gt (mul_pos hc (pow_pos hp.1 _))) (pow_ne_zero _ (sub_pos.mpr hp.2).ne'),
      Real.log_mul hc.ne' (pow_ne_zero _ hp.1.ne'),Real.log_pow,q6,a]
  rw [logm u hu,logm v hv,← su',← sv',← su,← sv] at hl
  have ha₁ : s+r ≠ 0 := by positivity
  have ha₂ : 1+s*r ≠ 0 := by positivity
  have ha₃ : s*r ≠ 0 := by positivity
  simp only [Real.log_div hs.ne' ha₁, Real.log_div hr0.ne' ha₁, Real.log_div ha₃ ha₂,
    Real.log_div one_ne_zero ha₂, Real.log_mul hs.ne' hr0.ne', Real.log_one, zero_sub] at hl
  by_contra! h
  have q22 : a ≤ b*s := by
    have hs2 : s^2=x*y := by dsimp [s]; linear_combination x*q14
    have he : s^2*(1-u)*(1-v)=u*v := by rw [hs2]; dsimp [x,y]; field_simp
    rw [← q6] at h
    change a^2*(1-u)*(1-v) ≤ b^2*u*v at h
    rw [mul_assoc (b^2) u v, ← he] at h
    have h' : a^2 ≤ b^2*s^2 := by
      exact (mul_le_mul_iff_left₀ (mul_pos hu' hv')).mp (by nlinarith only [h])
    by_contra! B
    have hh := mul_self_lt_mul_self (mul_pos hb hs).le B
    nlinarith only [hh,h']
  have := Z hab hs q22 hr
  unfold gap at this
  linarith

lemma G {n k : ℕ} (hk : 0 < k) (q9 : 2*k ≤ n)
    (odds_bound : ∀ {u v : ℝ}, u ∈ Set.Ioo 0 1 → v ∈ Set.Ioo 0 1 → u < v →
        mass n k u < mass n k v →
        ((n-k:ℕ):ℝ)^2*u*v < (k:ℝ)^2*(1-u)*(1-v))
    {δ pBig pSmall : ℝ} (hδ : 0 < δ) (X : δ < 1/2)
    (hB : pBig ∈ Set.Icc 0 1) (hS : pSmall ∈ Set.Icc 0 1)
    (hL : lowerTail n k pBig = δ) (hU : upperTail n k pSmall = δ) :
    mass n (k-1) pBig ≤ mass n (k-1) pSmall ∧ mass n k pBig ≤ mass n k pSmall := by
  have B : k < n := by omega
  have ha : (0:ℝ) < k := by exact_mod_cast hk
  have hb : (0:ℝ) < (n-k:ℕ) := by exact_mod_cast (show 0 < n-k by omega)
  let U := upperTail n k
  let L := lowerTail n k
  let M := mass n k
  have monoU : StrictMonoOn U (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (K n k).continuousOn
    intro x hx; rw [interior_Icc] at hx
    rw [(Y B.le hx).deriv]
    exact div_pos (mul_pos ha (l B.le hx)) hx.1
  have antiL : StrictAntiOn L (Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (J n k).continuousOn
    intro x hx; rw [interior_Icc] at hx
    rw [(P B.le hx).deriv]
    exact neg_neg_of_pos (div_pos (mul_pos hb (l B.le hx)) (sub_pos.mpr hx.2))
  have u0 : U 0 = 0 := N hk
  have l1 : L 1 = 0 := Q B
  have u1 : U 1 = 1 := by
    have hh := C B.le 1; rw [Q B,m B] at hh; simpa [U] using hh
  have l0 : L 0 = 1 := by
    have hh := C B.le 0; rw [N hk,q hk] at hh; simpa [L] using hh
  obtain ⟨u,uc,umem,ue,uz,ui⟩ := D monoU (K n k) u0 u1
  have monoQ : StrictMonoOn (fun x => 1-L x) (Icc 0 1) :=
    fun _ hx _ hy hxy => sub_lt_sub_left (antiL hx hy hxy) _
  have q0 : 1 - L 0 = 0 := by rw [l0]; ring
  have q1 : 1 - L 1 = 1 := by rw [l1]; ring
  obtain ⟨w,wc,wmem,we,_,wi⟩ := D monoQ (continuous_const.sub (J n k)) q0 q1
  let v (t : ℝ) := w (1-t)
  have vc : Continuous v := wc.comp (continuous_const.sub continuous_id)
  have vmem (t : ℝ) : v t ∈ Set.Icc 0 1 := wmem _
  have ve (t : ℝ) (ht : t ∈ Set.Icc 0 1) : L (v t) = t := by
    have h := we (1-t) (show 1-t ∈ Set.Icc 0 1 from ⟨by linarith [ht.2],by linarith [ht.1]⟩)
    change 1 - L (v t) = 1-t at h
    linarith
  have vi (t : ℝ) (ht : t ∈ Set.Ioo 0 1) : v t ∈ Set.Ioo 0 1 :=
    wi _ ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have vz : v 0 = 1 := antiL.injOn (vmem 0) (by simp) (by rw [ve 0 (by simp),l1])
  have sep (t : ℝ) (ht : t ∈ Set.Ioo 0 (1/2)) : u t < v t := by
    have S : t ∈ Set.Ioo 0 1 := ⟨ht.1,by linarith [ht.2]⟩
    have q3 : t ∈ Set.Icc 0 1 := ⟨S.1.le,S.2.le⟩
    by_contra! h
    have h' := monoU.monotoneOn (vmem t) (umem t) h
    have h'' := C B.le (v t)
    change L (v t) + U (v t) = 1 + M (v t) at h''
    rw [ve t q3] at h''
    rw [ue t q3] at h'
    have hp : 0 < M (v t) := l B.le (vi t S)
    linarith [ht.2]
  let f (t : ℝ) := M (u t)-M (v t)
  have fc : Continuous f := ((O n k).comp uc).sub ((O n k).comp vc)
  have fz : f 0 = 0 := by dsimp [f,M]; rw [uz,vz,q hk,m B]; ring
  have q4 (t : ℝ) (ht : t ∈ Set.Ioc 0 δ) (hn : f t < 0) :
      ∃ d, 0 < d ∧ HasDerivAt f d t := by
    have ht₀ : t ∈ Set.Ioo 0 (1/2) := ⟨ht.1,ht.2.trans_lt X⟩
    have S : t ∈ Set.Ioo 0 1 := ⟨ht.1,by linarith [ht₀.2]⟩
    have hu := ui t S
    have hv := vi t S
    have hMu : 0 < M (u t) := l B.le hu
    have hMv : 0 < M (v t) := l B.le hv
    have eu : ∀ᶠ z in 𝓝 t, U (u z) = z := by
      filter_upwards [Ioo_mem_nhds S.1 S.2] with z hz
      exact ue z ⟨hz.1.le,hz.2.le⟩
    have ev : ∀ᶠ z in 𝓝 t, L (v z) = z := by
      filter_upwards [Ioo_mem_nhds S.1 S.2] with z hz
      exact ve z ⟨hz.1.le,hz.2.le⟩
    have du := (Y B.le hu).of_local_left_inverse uc.continuousAt
      (ne_of_gt (div_pos (mul_pos ha hMu) hu.1)) eu
    have dv := (P B.le hv).of_local_left_inverse vc.continuousAt
      (ne_of_lt (neg_neg_of_pos (div_pos (mul_pos hb hMv) (sub_pos.mpr hv.2)))) ev
    have dh := ((E (n:=n) (k:=k) hu).comp t du).sub ((E (n:=n) (k:=k) hv).comp t dv)
    let a : ℝ := k
    let b : ℝ := (n-k:ℕ)
    let d := 1 - b*(u t)/(a*(1-u t)) + a*(1-v t)/(b*v t) - 1
    have hu' := sub_pos.mpr hu.2
    have hv' := sub_pos.mpr hv.2
    have q17 : M (u t) < M (v t) := sub_neg.mp hn
    have ho := odds_bound hu hv (sep t ht₀) q17
    refine ⟨d, ?_, ?_⟩
    · have hdiv : b*u t/(a*(1-u t)) < a*(1-v t)/(b*v t) := by
        apply (div_lt_div_iff₀ (mul_pos ha hu') (mul_pos hb hv.1)).2
        change b^2 * u t * v t < a^2*(1-u t)*(1-v t) at ho
        nlinarith only [ho]
      dsimp [d]; linarith
    · apply dh.congr_deriv
      change (M (u t) * (a/u t-b/(1-u t)))*(a*M (u t)/u t)⁻¹ -
        (M (v t) * (a/v t-b/(1-v t)))*(-(b*M (v t)/(1-v t)))⁻¹ = d
      dsimp only [d]
      field_simp [ha.ne',hb.ne',hu.1.ne',hv.1.ne',hu'.ne',hv'.ne',hMu.ne',hMv.ne',
        (show a ≠ 0 from ha.ne'),(show b ≠ 0 from hb.ne')]
      ring
  have H := F hδ fc fz q4
  have q10 : δ ∈ Set.Ioo 0 1 := ⟨hδ,by linarith⟩
  have hdI : δ ∈ Set.Icc 0 1 := ⟨hδ.le,q10.2.le⟩
  have huS : u δ = pSmall := monoU.injOn (umem _) hS ((ue _ hdI).trans hU.symm)
  have hvB : v δ = pBig := antiL.injOn (vmem _) hB ((ve _ hdI).trans hL.symm)
  change 0 ≤ mass n k (u δ) - mass n k (v δ) at H
  rw [huS,hvB] at H
  have hmass' := sub_nonneg.mp H
  have hs := ui δ q10; rw [huS] at hs
  have hb' := vi δ q10; rw [hvB] at hb'
  have q15 := sep δ ⟨hδ,X⟩; rw [huS,hvB] at q15
  refine ⟨?_,hmass'⟩
  have pred (p : ℝ) (hp : p ∈ Set.Ioo 0 1) : ((n-(k-1):ℕ):ℝ) * mass n (k-1) p =
      (k:ℝ) * mass n k p * ((1-p)/p) := by
    have h := W (n:=n) (k:=k-1) (by omega) hp
    rw [show k-1+1=k by omega] at h
    field_simp [hp.1.ne',(sub_pos.mpr hp.2).ne'] at h ⊢
    linarith
  have q12 : (0:ℝ)<(n-(k-1):ℕ) := by exact_mod_cast (show 0<n-(k-1) by omega)
  apply le_of_mul_le_mul_left _ q12
  rw [pred _ hb',pred _ hs]
  apply mul_le_mul (mul_le_mul_of_nonneg_left hmass' ha.le) _ (div_nonneg (sub_pos.mpr hb'.2).le hb'.1.le)
    (mul_pos ha (l B.le hs)).le
  apply (div_le_div_iff₀ hb'.1 hs.1).2
  nlinarith only [q15.le]

lemma q2 {n k : ℕ} (hk : 0 < k) (q9 : 2*k ≤ n)
    {δ pBig pSmall : ℝ} (hδ : 0 < δ) (X : δ < 1/2)
    (hB : pBig ∈ Set.Icc 0 1) (hS : pSmall ∈ Set.Icc 0 1)
    (hL : lowerTail n k pBig = δ) (hU : upperTail n k pSmall = δ) :
    mass n (k-1) pBig ≤ mass n (k-1) pSmall ∧ mass n k pBig ≤ mass n k pSmall :=
  G hk q9 (R q9 hk) hδ X hB hS hL hU

end A

theorem OMA.solution : type_of% @OMA.S_mo_342070.main := by
  intro n k hk q9 δ hδ hthird pBig pSmall hB hS hL hU
  exact A.q2 hk q9 hδ (by linarith) hB hS hL hU
