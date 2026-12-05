import OMAStatements.S_arxiv_2606_30287

/-!
Reduction for Milojević and Sudakov's weighted Bernoulli conjecture.
Credit: @Ico-NLE

The bias can be taken to equal the weight of a designated subset. At this
bias the selected weight outside the subset must strictly exceed the omitted
weight inside it. The two remaining steps have respectively two and at least
three coordinates in the designated subset. Four-colour packings, a bound near
1/3, and an upper bound on the weight of all winning partners restrict both steps.
The comparison is strict because it records the event immediately to the right
of a subset sum. The original conjecture counts ties as successes. The file
also proves the strict bound on dimension-dependent right neighbourhoods of
every reciprocal bias 1/n for n ≥ 4. Exponential tilting also gives a
strict inequality event of probability at least the bias when one coordinate
dominates the sum of squares of the remaining weights.
-/

namespace OMA.R_arxiv_2606_30287_R2

open Finset OMA.S_arxiv_2606_30287

def H1 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
        1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
        (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
        (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
        (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
        S.card = 2 →
        s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

def H2 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
        1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
        (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
        (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
        (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
        3 ≤ S.card →
        s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

set_option maxHeartbeats 2400000 in
open Filter Topology in
theorem strict_of_coordinate {m : ℕ} (w : Fin m → ℝ) (i : Fin m) (p : ℝ)
    (hp : 0 < p) (hp' : p ≤ 1/3) (hw : ∀ j, 0 < w j) (hs : ∑ j, w j = 1)
    (hvar : (1-p)*(∑ j, if j=i then 0 else (w j)^2) ≤ (1-2*p)^3*(w i)^2) :
    p ≤ ∑ x : Fin m → Bool, (∏ j, if x j then p else 1-p) *
      (if p < (∑ j, w j * (if x j then 1 else 0)) then 1 else 0) := by
  classical
  let atom {m : ℕ} (r : Fin m → ℝ) (x : Fin m → Bool) : ℝ :=
    ∏ i, if x i then r i else 1-r i
  let E {m : ℕ} (r : Fin m → ℝ) (f : (Fin m → Bool) → ℝ) : ℝ :=
    ∑ x, atom r x * f x
  let z {m : ℕ} (w r : Fin m → ℝ) (x : Fin m → Bool) : ℝ :=
    ∑ i, w i * ((if x i then 1 else 0) - r i)
  have splitE {m : ℕ} (r : Fin (m+1) → ℝ) (f : (Fin (m+1) → Bool) → ℝ) :
      E r f = (1-r 0)*E (fun i => r i.succ) (fun x => f (Fin.cons false x)) +
        r 0*E (fun i => r i.succ) (fun x => f (Fin.cons true x)) := by
    unfold E atom
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fintype.sum_bool, Finset.mul_sum, mul_assoc, Bool.false_eq_true, if_false, if_true]
    exact add_comm _ _
  have Ec {m : ℕ} (r : Fin m → ℝ) (c : ℝ) : E r (fun _ => c) = c := by
    induction m with
    | zero => simp [E, atom, Finset.univ_unique]
    | succ m ih => rw [splitE, ih]; ring
  have Ea {m : ℕ} (r : Fin m → ℝ) (f g : (Fin m → Bool) → ℝ) :
      E r (fun x => f x + g x) = E r f + E r g := by simp [E, mul_add, Finset.sum_add_distrib]
  have Em {m : ℕ} (r : Fin m → ℝ) (c : ℝ) (f : (Fin m → Bool) → ℝ) :
      E r (fun x => c*f x) = c*E r f := by
    unfold E
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have zcons {m : ℕ} (w r : Fin (m+1) → ℝ) (v : Bool) (x : Fin m → Bool) :
      z w r (Fin.cons v x) = w 0*((if v then 1 else 0)-r 0) +
        z (fun i => w i.succ) (fun i => r i.succ) x := by simp [z, Fin.sum_univ_succ]
  have moments {m : ℕ} (w r : Fin m → ℝ) :
      E r (z w r) = 0 ∧ E r (fun x => (z w r x)^2) = ∑ i, (w i)^2*r i*(1-r i) := by
    induction m with
    | zero => simp [E, z]
    | succ m ih =>
      let W := fun i : Fin m => w i.succ
      let R := fun i : Fin m => r i.succ
      obtain ⟨mean,var⟩ := ih W R
      have lin (c : ℝ) : E R (fun x => c+z W R x) = c := by rw [Ea, Ec,mean,add_zero]
      have quad (c : ℝ) : E R (fun x => (c+z W R x)^2) = c^2 + ∑ i, (W i)^2*R i*(1-R i) := by
        simp_rw [show ∀ y : ℝ, (c+y)^2 = c^2+(2*c)*y+y^2 by intro; ring]
        rw [Ea, Ea, Ec, Em, mean, var]; ring
      constructor
      · rw [splitE]; simp only [zcons, Bool.false_eq_true, if_false, if_true]
        change (1-r 0)*E R (fun x => _+z W R x) + r 0*E R (fun x => _+z W R x) = 0
        rw [lin,lin]; ring
      · rw [splitE, Fin.sum_univ_succ]; simp only [zcons, Bool.false_eq_true, if_false, if_true]
        change (1-r 0)*E R (fun x => (_+z W R x)^2) + r 0*E R (fun x => (_+z W R x)^2) = _
        rw [quad,quad]; dsimp only [R,W]; ring
  let fac (p t : ℝ) := (1-p)*Real.exp (-(p*t)) + p*Real.exp ((1-p)*t)
  have fac_pos {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (t : ℝ) : 0 < fac p t := by
    unfold fac
    positivity [show 0 ≤ 1-p by linarith]
  have reflect {p t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (ht : 0 ≤ t) :
      fac p (-t) ≤ fac p t := by
    let F := fun u : ℝ => p*Real.sinh ((1-p)*u) - (1-p)*Real.sinh (p*u)
    have deriv (u : ℝ) : HasDerivAt F
        (p*(1-p)*(Real.cosh ((1-p)*u)-Real.cosh (p*u))) u := by
      dsimp [F]
      convert (((Real.hasDerivAt_sinh _).comp u ((hasDerivAt_id u).const_mul (1-p))).const_mul p).sub
        (((Real.hasDerivAt_sinh _).comp u ((hasDerivAt_id u).const_mul p)).const_mul (1-p)) using 1 <;>
        first | rfl | (simp only [id_eq]; ring)
    have mono : MonotoneOn F (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _) (fun u _ => (deriv u).continuousAt.continuousWithinAt)
        (fun u _ => (deriv u).differentiableAt.differentiableWithinAt)
      intro u hu
      have u0 : 0 ≤ u := interior_subset hu
      rw [(deriv u).deriv]
      have cu : Real.cosh (p*u) ≤ Real.cosh ((1-p)*u) := by
        apply Real.cosh_le_cosh.mpr
        rw [abs_of_nonneg (mul_nonneg hp u0), abs_of_nonneg (mul_nonneg (by linarith) u0)]
        exact mul_le_mul_of_nonneg_right (by linarith) u0
      positivity [sub_nonneg.mpr cu, show 0 ≤ 1-p by linarith]
    have res := mono (show 0 ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr (le_refl _)) ht ht
    simp [F, Real.sinh_eq, fac] at res ⊢
    linarith
  let bias (p u : ℝ) := p*Real.exp ((1-p)*u) / fac p u
  have bias_cases {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (u : ℝ) (v : Bool) :
      fac p u * (if v then bias p u else 1-bias p u) =
      (if v then p else 1-p) * Real.exp (u*((if v then 1 else 0)-p)) := by
    have nz := (fac_pos hp hp' u).ne'
    cases v <;> simp only [Bool.false_eq_true, if_false, if_true, zero_sub, bias]
    · field_simp [nz]
      unfold fac
      ring
    · field_simp [nz]
  have bias_bounds {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (u : ℝ) :
      0 ≤ bias p u ∧ bias p u ≤ 1 := by
    constructor
    · exact div_nonneg (mul_nonneg hp.le (Real.exp_pos _).le) (fac_pos hp hp' u).le
    · apply (div_le_one (fac_pos hp hp' u)).mpr
      unfold fac
      linarith [mul_nonneg (show 0 ≤ 1-p by linarith) (Real.exp_pos (-(p*u))).le]
  have bias_alt {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (u : ℝ) :
      bias p u = p/(p + (1-p)*Real.exp (-u)) := by
    have pos : 0 < p + (1-p)*Real.exp (-u) := by
      linarith [mul_nonneg (show 0 ≤ 1-p by linarith) (Real.exp_pos (-u)).le]
    unfold bias
    apply (div_eq_div_iff (fac_pos hp hp' u).ne' pos.ne').mpr
    unfold fac
    rw [show -(p*u) = (1-p)*u + (-u) by ring, Real.exp_add]; ring
  have set_mean {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
      {p d : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 ≤ d) (hmax : d < ∑ i, w i*(1-p)) :
      ∃ t : ℝ, 0 ≤ t ∧ ∑ i, w i*(bias p (t*w i)-p) = d := by
    let F (t : ℝ) := ∑ i, w i*(p/(p+(1-p)*Real.exp (-(t*w i)))-p)
    have pos (i : Fin m) (t : ℝ) : 0 < p+(1-p)*Real.exp (-(t*w i)) := by
      linarith [mul_nonneg (show 0 ≤ 1-p by linarith) (Real.exp_pos (-(t*w i))).le]
    have cont : Continuous F := by
      unfold F
      fun_prop (disch := intro t; exact (pos _ t).ne')
    have lim : Tendsto F atTop (𝓝 (∑ i, w i*(1-p))) := by
      apply tendsto_finsetSum
      intro i _
      have ex : Tendsto (fun t : ℝ => Real.exp (-(t*w i))) atTop (𝓝 0) := by
        simpa only [mul_comm (w i),Function.comp_def,id_eq] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop (hw i))
      have den := (tendsto_const_nhds (x := p)).add (ex.const_mul (1-p))
      have den' : Tendsto (fun t : ℝ => p+(1-p)*Real.exp (-(t*w i))) atTop (𝓝 p) := by simpa using den
      have ratio := (tendsto_const_nhds (x := p)).div den' hp.ne'
      simpa [hp.ne'] using (ratio.sub_const p).const_mul (w i)
    obtain ⟨b,hb,hFb⟩ := ((eventually_ge_atTop (0:ℝ)).and (lim.eventually_const_lt hmax)).exists
    have start : F 0 = 0 := by simp [F]
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hb cont.continuousOn
      (show d ∈ Set.Icc (F 0) (F b) from ⟨by rwa [start],hFb.le⟩)
    exact ⟨t,ht.1,by simpa only [bias_alt hp hp'] using eq⟩
  let M {m : ℕ} (w : Fin m → ℝ) (p t : ℝ) := ∏ i, fac p (t*w i)
  have change_atom {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
      (t : ℝ) (x : Fin m → Bool) :
      M w p t * atom (fun i => bias p (t*w i)) x =
        atom (fun _ => p) x * Real.exp (t*z w (fun _ => p) x) := by
    unfold M atom z
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [bias_cases hp hp']
    ring_nf
  have mgf {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (t : ℝ) :
      E (fun _ => p) (fun x => Real.exp (t*z w (fun _ => p) x)) = M w p t := by
    unfold E
    simp_rw [← change_atom w hp hp' t, ← Finset.mul_sum]
    have prob := Ec (fun i => bias p (t*w i)) 1
    simp only [E, mul_one] at prob
    rw [prob, mul_one]
  have mass_nonneg {m : ℕ} {r : Fin m → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
      (x : Fin m → Bool) : 0 ≤ atom r x :=
    Finset.prod_nonneg fun i _ => by split <;> linarith [(hr i).1,(hr i).2]
  have E_le {m : ℕ} {r : Fin m → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
      {f g : (Fin m → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : E r f ≤ E r g :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (mass_nonneg hr x)
  have middle {m : ℕ} (w r : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
      {p d : ℝ} (hp' : p ≤ 1/2) (hd : 0 < d)
      (hv : (1-p)*(∑ i, (w i)^2) ≤ 4*(1-2*p)*d^2) :
      p ≤ (1-p)*E r (fun x => if |z w r x| < d then 1 else 0) := by
    let I := fun x => if |z w r x| < d then (1:ℝ) else 0
    have point (x) : d^2 + (-d^2)*I x ≤ (z w r x)^2 := by
      by_cases h : |z w r x| < d
      · simp [I,h,sq_nonneg]
      · simp only [I,if_neg h,mul_zero,add_zero]
        nlinarith only [sq_abs (z w r x), mul_nonneg
          (show 0 ≤ |z w r x|-d by linarith) (show 0 ≤ |z w r x|+d by positivity)]
    have ch := E_le hr point
    rw [Ea, Ec, Em, (moments w r).2] at ch
    have var : (∑ i, (w i)^2*r i*(1-r i)) ≤ (∑ i, (w i)^2)/4 := by
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro i _
      nlinarith only [mul_nonneg (sq_nonneg (w i)) (sq_nonneg (r i-1/2))]
    change p ≤ (1-p)*E r I
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hd)
    nlinarith only [hv, mul_le_mul_of_nonneg_left (ch.trans var) (show 0 ≤ 1-p by linarith)]
  let strictProb {m : ℕ} (w : Fin m → ℝ) (p : ℝ) : ℝ :=
    E (fun _ => p) (fun x => if p < (∑ i, w i * (if x i then 1 else 0)) then 1 else 0)
  have strictProb_eq_sum {m : ℕ} (w : Fin m → ℝ) (p : ℝ) :
      strictProb w p = ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) *
        (if p < (∑ i, w i * (if x i then 1 else 0)) then 1 else 0) := rfl
  have strict_of_dominant_coordinate {m : ℕ} (w : Fin m → ℝ) (a p : ℝ)
      (hp : 0 < p) (hp' : p ≤ 1/3) (ha : 0 < a) (hw : ∀ i, 0 < w i)
      (hs : a + ∑ i, w i = 1)
      (hvar : (1-p)*(∑ i, (w i)^2) ≤ (1-2*p)^3*a^2) :
      p ≤ strictProb (Fin.cons a w) p := by
    unfold strictProb
    let P := fun _ : Fin m => p
    let Y := z w P
    let H := fun x => if p*a < Y x then (1:ℝ) else 0
    let L := fun x => if Y x ≤ -((1-p)*a) then (1:ℝ) else 0
    have p1 : p ≤ 1 := by linarith
    have pe (x : Fin m → Bool) :
        Y x = (∑ i, w i*(if x i then 1 else 0)) - p*(∑ i,w i) := by
      simp only [Y,z,P,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,mul_comm p]
    have split : E (fun _ => p) (fun x => if p < (∑ i, Fin.cons a w i * (if x i then 1 else 0)) then 1 else 0) =
        (1-p)*E P H + p*(1-E P L) := by
      change E (fun _ => p) (fun x => if p < ∑ i, Fin.cons a w i*(if x i then 1 else 0) then 1 else 0) = _
      rw [splitE]
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, if_false,
        if_true, mul_zero, zero_add, mul_one]
      have hi (x : Fin m → Bool) : (p < ∑ i, w i*(if x i then 1 else 0)) ↔ p*a < Y x := by
        rw [pe, show (∑ i,w i) = 1-a by linarith]; constructor <;> intro h <;> linarith
      simp_rw [hi]
      have lo (x : Fin m → Bool) : (if p < a + ∑ i,w i*(if x i then 1 else 0) then (1:ℝ) else 0) =
          1 + (-1)*L x := by
        dsimp only [L]; rw [pe,show (∑ i,w i) = 1-a by linarith]
        split_ifs <;> norm_num <;> linarith
      simp_rw [lo]
      rw [Ea, Ec, Em]
      dsimp only [P,H]; ring
    by_cases heavy : p < a
    · have eq : L = fun _ => 0 := by
        funext x
        have pos : 0 ≤ ∑ i, w i*(if x i then 1 else 0) :=
          Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (by split <;> norm_num)
        simp only [L,pe,show (∑ i,w i) = 1-a by linarith]
        rw [if_neg (by linarith)]
      have h0 : 0 ≤ E P H := by
        rw [← Ec P 0]
        apply E_le (fun i => ⟨hp.le,p1⟩)
        intro x; dsimp only [H]; split <;> norm_num
      rw [split,eq,Ec]
      nlinarith only [mul_nonneg (show 0 ≤ 1-p by linarith) h0]
    have cap : a/2 < ∑ i, w i * (1-p) := by
      rw [← Finset.sum_mul,show (∑ i,w i) = 1-a by linarith]
      nlinarith only [mul_nonneg (show 0 ≤ 1-p by linarith) (show 0 ≤ 1/3-a by linarith),
        mul_nonneg (show 0 ≤ 1/3-p by linarith) (show (0:ℝ) ≤ 2/3 by norm_num), show a ≤ 1/3 by linarith]
    obtain ⟨t,ht,center⟩ := set_mean w hw hp p1 (show 0 ≤ a/2 by positivity) cap
    let r := fun i => bias p (t*w i)
    let d := (1-2*p)*a/2
    let I := fun x => if |z w r x| < d then (1:ℝ) else 0
    let B := Real.exp (t*((1-p)*a))
    have shift (x : Fin m → Bool) : Y x = z w r x + a/2 := by
      dsimp only [Y,z]
      rw [← center, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [P,r]; ring
    have coverage : p ≤ (1-p)*E r I := by
      apply middle w r (fun i => bias_bounds hp p1 _) (by linarith)
        (show 0 < d from div_pos (mul_pos (by linarith) ha) (by norm_num))
      dsimp [d]; nlinarith only [hvar]
    have high (x : Fin m → Bool) : M w p t*(atom r x*I x) ≤ B*(atom P x*H x) := by
      have pos := mass_nonneg (r := P) (fun i => ⟨hp.le,p1⟩) x
      rw [← mul_assoc,change_atom w hp p1]
      by_cases h : |z w r x| < d
      · obtain ⟨l,u⟩ := abs_lt.mp h
        have yl : p*a < Y x := by rw [shift]; dsimp [d] at l; linarith
        have yu : Y x ≤ (1-p)*a := by rw [shift]; dsimp [d] at u; linarith
        simp only [I,H,if_pos h,if_pos yl,mul_one]
        rw [mul_comm B]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left yu ht)) pos
      · simp only [I,if_neg h,mul_zero]
        apply mul_nonneg (Real.exp_pos _).le (mul_nonneg pos _)
        dsimp only [H]; split <;> norm_num
    have upper : M w p t*E r I ≤ B*E P H := by
      simpa only [E, Finset.mul_sum] using Finset.sum_le_sum (s := univ) (fun x _ => high x)
    have low (x : Fin m → Bool) : B*L x ≤ Real.exp ((-t)*Y x) := by
      by_cases h : Y x ≤ -((1-p)*a)
      · simp only [L,if_pos h,mul_one]
        apply Real.exp_le_exp.mpr
        calc t*((1-p)*a) ≤ t*(-Y x) := mul_le_mul_of_nonneg_left (by linarith) ht
             _ = (-t)*Y x := by ring
      · simpa [L,h] using (Real.exp_pos ((-t)*Y x)).le
    have lower := E_le (r := P) (fun i => ⟨hp.le,p1⟩) low
    rw [Em,mgf w hp p1] at lower
    have refl : M w p (-t) ≤ M w p t := by
      apply Finset.prod_le_prod (fun i _ => (fac_pos hp p1 _).le)
      intro i _
      rw [neg_mul]; exact reflect hp.le (by linarith) (mul_nonneg ht (hw i).le)
    have mm : 0 ≤ M w p t := Finset.prod_nonneg fun i _ => (fac_pos hp p1 _).le
    have cost : p*(B*E P L) ≤ (1-p)*(B*E P H) := by
      nlinarith only [mul_le_mul_of_nonneg_left (lower.trans refl) hp.le,
        mul_le_mul_of_nonneg_left coverage mm,
        mul_le_mul_of_nonneg_left upper (show 0 ≤ 1-p by linarith)]
    have odds : p*E P L ≤ (1-p)*E P H := by
      apply le_of_mul_le_mul_left _ (Real.exp_pos (t*((1-p)*a)))
      change B*_ ≤ B*_; linarith only [show B*(p*E P L) = p*(B*E P L) by ring,
        show B*((1-p)*E P H) = (1-p)*(B*E P H) by ring, cost]
    rw [split]; linarith
  have strict_of_coordinate {m : ℕ} (w : Fin m → ℝ) (i : Fin m) (p : ℝ)
      (hp : 0 < p) (hp' : p ≤ 1/3) (hw : ∀ j, 0 < w j) (hs : ∑ j, w j = 1)
      (hvar : (1-p)*(∑ j, if j=i then 0 else (w j)^2) ≤ (1-2*p)^3*(w i)^2) :
      p ≤ strictProb w p := by
    cases m with
    | zero => exact Fin.elim0 i
    | succ m =>
      have shuffle : strictProb w p = strictProb (Fin.cons (w i) (fun j => w (i.succAbove j))) p := by
        unfold strictProb E atom
        conv_lhs => rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (m+1) => Bool) i)]
        conv_rhs => rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool))]
        apply Finset.sum_congr rfl
        intro x _
        simp only [Fin.insertNthEquiv_apply, Fin.consEquiv_apply]
        conv_lhs => rw [Fin.prod_univ_succAbove _ i, Fin.sum_univ_succAbove _ i]
        conv_rhs => rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.cons_zero, Fin.cons_succ]
      rw [shuffle]
      rw [Fin.sum_univ_succAbove _ i] at hs
      rw [Fin.sum_univ_succAbove _ i] at hvar
      apply strict_of_dominant_coordinate _ _ _ hp hp' (hw i) (fun j => hw _) hs
      simpa only [if_true, Fin.succAbove_ne, if_false, zero_add] using hvar
  simpa only [strictProb_eq_sum] using strict_of_coordinate w i p hp hp' hw hs hvar

lemma product_pushforward {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq B] (f : A → B) (d : A → ℝ) (g : (I → B) → ℝ) :
    ∑ y : I → B, (∏ i, ∑ a, if f a = y i then d a else 0) * g y =
      ∑ x : I → A, (∏ i, d (x i)) * g (f ∘ x) := by
  classical
  simp_rw [Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f ∘ x)]
  · simp
  · intro y _ hy
    obtain ⟨i, hi⟩ : ∃ i, f (x i) ≠ y i := by
      by_contra! h
      exact hy (funext (fun i => (h i).symm))
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), zero_mul]
  · simp

lemma colouring_law {A : Type*} [Fintype A] (f : A → Bool) (d : A → ℝ)
    (p : ℝ) (hf : ∀ b : Bool, (∑ a, if f a = b then d a else 0) = if b then p else 1-p)
    (m : ℕ) (w : Fin m → ℝ) :
    probAboveMean m w p =
      ∑ x : Fin m → A, (∏ i, d (x i)) *
        (if p ≤ ∑ i, w i * (if f (x i) then 1 else 0) then 1 else 0) := by
  classical
  unfold probAboveMean
  simpa only [hf, Function.comp_apply] using
    product_pushforward (I := Fin m) f d
      (fun y => if p ≤ ∑ i, w i * (if y i then 1 else 0) then 1 else 0)

theorem test_family {A T : Type*} [Fintype A] [Fintype T] [Nonempty T]
    (d : A → ℝ) (hd : ∀ a, 0 ≤ d a) (hd₁ : ∑ a, d a = 1)
    (test : T → A → Bool) (p : ℝ)
    (hbal : ∀ t (b : Bool), (∑ a, if test t a = b then d a else 0) = if b then p else 1-p)
    (m : ℕ) (w : Fin m → ℝ)
    (hgood : ∀ x : Fin m → A, (Fintype.card T : ℝ) * p ≤
      ∑ t, (if p ≤ ∑ i, w i * (if test t (x i) then 1 else 0) then (1 : ℝ) else 0)) :
    p ≤ probAboveMean m w p := by
  classical
  have total : (∑ x : Fin m → A, ∏ i, d (x i)) = 1 := by
    rw [← Fintype.prod_sum, hd₁]
    simp
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (hgood x) (Finset.prod_nonneg (s := Finset.univ) (fun i _ => hd (x i)))
  simp_rw [Finset.mul_sum] at h
  rw [← Finset.sum_mul, total, one_mul, Finset.sum_comm] at h
  simp_rw [← colouring_law _ _ _ (hbal _) m w] at h
  simpa using (le_of_mul_le_mul_left (by simpa using h) (Nat.cast_pos.mpr (Fintype.card_pos (α := T)) : (0 : ℝ) < Fintype.card T))

lemma balanced_of_true {A : Type*} [Fintype A] (d : A → ℝ) (f : A → Bool)
    (p : ℝ) (hs : ∑ a, d a = 1) (ht : (∑ a, if f a = true then d a else 0) = p) :
    ∀ b : Bool, (∑ a, if f a = b then d a else 0) = if b then p else 1-p := by
  intro b
  cases b with
  | true => exact ht
  | false =>
    have h : (∑ a, if f a = false then d a else 0) + p = 1 := by
      rw [← ht, ← Finset.sum_add_distrib, ← hs]
      apply Finset.sum_congr rfl
      intro a _
      cases f a <;> simp
    simpa using eq_sub_of_add_eq h

theorem erase_zero {m : ℕ} (i : Fin (m+1)) (w : Fin (m+1) → ℝ) (hi : w i = 0)
    (p : ℝ) : probAboveMean (m+1) w p = probAboveMean m (fun j => w (i.succAbove j)) p := by
  classical
  unfold probAboveMean
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (m+1) => Bool) i), Fintype.sum_prod_type]
  simp only [Fin.insertNthEquiv_apply]
  conv_lhs =>
    enter [2,b,2,x]
    rw [Fin.prod_univ_succAbove _ i, Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hi, zero_mul, zero_add,
      mul_assoc]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, ← Finset.mul_sum]
  ring

theorem allow_zero (p : ℝ)
    (h : ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      p ≤ probAboveMean m w p)
    (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    p ≤ probAboveMean m w p := by
  induction m with
  | zero => simp at hsum
  | succ m ih =>
    by_cases pos : ∀ i, 0 < w i
    · exact h _ w (by omega) pos hsum
    · push Not at pos
      obtain ⟨i, hi⟩ := pos
      have hzero := le_antisymm hi (hw i)
      rw [erase_zero i w hzero]
      apply ih _ (fun j => hw (i.succAbove j))
      simpa only [Fin.sum_univ_succAbove w i, hzero, zero_add] using hsum

theorem reciprocal (n : ℕ) (hn : 0 < n) (m : ℕ) (w : Fin m → ℝ) (hw : ∑ i, w i = 1) :
    1 / (n : ℝ) ≤ probAboveMean m w (1 / n) := by
  classical
  let bucket {A : Type} [DecidableEq A] {m : ℕ} (x : Fin m → A)
      (w : Fin m → ℝ) (a : A) : ℝ := ∑ i, if x i = a then w i else 0

  have bucket_sum {A : Type} [DecidableEq A] {m : ℕ} (x : Fin m → A)
      (w : Fin m → ℝ) (s : Finset A) :
      ∑ a ∈ s, bucket x w a = ∑ i, w i * (if x i ∈ s then 1 else 0) := by
    unfold bucket
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq, mul_ite]
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : (∑ _ : Fin n, 1 / (n : ℝ)) = 1 := by simp [hn.ne']
  apply test_family (fun _ : Fin n => 1 / (n : ℝ)) (fun _ => by positivity) hd
    (fun t a : Fin n => decide (a = t))
  · intro t
    apply balanced_of_true _ _ _ hd
    simp
  · intro x
    have hs : ∑ t, bucket x w t = 1 := by simpa [hw] using bucket_sum x w univ
    obtain ⟨t, ht⟩ : ∃ t, 1 / (n : ℝ) ≤ bucket x w t := by
      by_contra! contra
      have hlt := Finset.sum_lt_sum_of_nonempty (s := univ) Finset.univ_nonempty (fun a _ => contra a)
      linarith
    simp [bucket, mul_ite, hn.ne'] at ht ⊢
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩

theorem upper_strip_iff :
    (∀ p : ℝ, 1/4 < p → p ≤ 1/3 →
        ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
          p ≤ probAboveMean m w p) ↔ (type_of% @OMA.S_arxiv_2606_30287.main) := by
  classical
  let coin (r : ℝ) (b : Bool) : ℝ := if b then r else 1-r

  let outcomeMass {m : ℕ} (r : ℝ) (x : Fin m → Bool) : ℝ := ∏ i, coin r (x i)

  let selected {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) : ℝ :=
    ∑ i, w i * (if x i then 1 else 0)

  let remaining {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) (i : Fin m) : ℝ :=
    if x i then 0 else w i

  have disjoint_sample (p r : ℝ) (he : (1-r)*p = r) (m : ℕ) (w : Fin m → ℝ) :
      probAboveMean m w r =
        ∑ x : Fin m → Bool, outcomeMass r x * ∑ y : Fin m → Bool, outcomeMass p y *
          (if r ≤ selected (remaining w x) y then 1 else 0) := by
    classical
    let d (a : Bool × Bool) := coin r a.1 * coin p a.2
    let f (a : Bool × Bool) := !a.1 && a.2
    have hd : ∑ a, d a = 1 := by
      simp [Fintype.sum_prod_type, d, coin]
      ring
    rw [colouring_law f d r (balanced_of_true d f r hd (by
      simpa [Fintype.sum_prod_type, f, d, coin] using he)) m w]
    let e := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Bool) (fun _ => Bool)
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    change (∏ i, coin r (x i) * coin p (y i)) *
      (if r ≤ ∑ i, w i * (if (!x i && y i) then 1 else 0) then 1 else 0) = _
    rw [Finset.prod_mul_distrib, mul_assoc]
    have h : (∑ i, w i * (if (!x i && y i) then 1 else 0)) = selected (remaining w x) y := by
      apply Finset.sum_congr rfl
      intro i _
      cases h : x i <;> simp [remaining, h]
    rw [h]

  have lift_remainder {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
      (m : ℕ) (w : Fin m → ℝ) (hw : ∑ i, w i = 1)
      (good : ∀ x : Fin m → Bool, let v := remaining w x
        let s := ∑ i, v i
        0 < s → p ≤ probAboveMean m (fun i => v i / s) p) :
      p / (1+p) ≤ probAboveMean m w (p / (1+p)) := by
    classical
    let r := p / (1+p)
    have hd : 0 < 1+p := by linarith
    have hr : 0 < r := div_pos hp hd
    have hr₁ : r < 1 := (div_lt_one hd).mpr (by linarith)
    have he : (1-r)*p = r := by dsimp [r]; field_simp; ring
    let P := probAboveMean m w r
    let second (x : Fin m → Bool) := ∑ y : Fin m → Bool, outcomeMass p y *
      (if r ≤ selected (remaining w x) y then (1 : ℝ) else 0)
    have nonneg {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (x : Fin m → Bool) : 0 ≤ outcomeMass a x :=
      Finset.prod_nonneg (fun i _ => by unfold coin; split <;> linarith)
    have bound (x : Fin m → Bool) : (if r ≤ selected w x then 0 else p) ≤ second x := by
      split_ifs with hx
      · apply Finset.sum_nonneg
        intro y _
        exact mul_nonneg (nonneg hp.le hp₁ y) (by split <;> norm_num)
      · let v := remaining w x
        let s := ∑ i, v i
        have hs : s + selected w x = 1 := by
          dsimp only [s, selected]
          refine Eq.trans ?_ hw
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          cases h : x i <;> simp [v, remaining, h]
        have hs₀ : 0 < s := by linarith
        apply (good x hs₀).trans
        apply Finset.sum_le_sum
        intro y _
        apply mul_le_mul_of_nonneg_left _ (nonneg hp.le hp₁ y)
        have hy : selected (fun i => v i / s) y = selected v y / s := by
          unfold selected
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i _
          ring
        change (if p ≤ selected (fun i => v i / s) y then (1 : ℝ) else 0) ≤
          (if r ≤ selected v y then 1 else 0)
        rw [hy]
        by_cases h : p ≤ selected v y / s
        · have h₁ := (le_div_iff₀ hs₀).mp h
          have h₂ := mul_le_mul_of_nonneg_left (show 1-r ≤ s by linarith) hp.le
          have : r ≤ selected v y := by linarith
          simp [h, this]
        · simp only [if_neg h]
          split <;> norm_num
    have mass_one : (∑ x : Fin m → Bool, outcomeMass r x) = 1 := by
      unfold outcomeMass
      rw [← Fintype.prod_sum (fun (_ : Fin m) b => coin r b)]
      simp [coin]
    have split_mass : ∑ x : Fin m → Bool, outcomeMass r x *
        (if r ≤ selected w x then 0 else p) = p * (1-P) := by
      rw [← mass_one]
      dsimp only [P, probAboveMean]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      change outcomeMass r x * (if r ≤ selected w x then 0 else p) =
        p * (outcomeMass r x - outcomeMass r x * if r ≤ selected w x then 1 else 0)
      split <;> ring
    have h : p * (1-P) ≤ P := by
      rw [← split_mass]
      change _ ≤ probAboveMean m w r
      rw [disjoint_sample p r he]
      exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (bound x) (nonneg hr.le hr₁.le x))
    apply (div_le_iff₀ hd).mpr
    change p ≤ P * (1+p)
    linarith

  have lift_nonnegative {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
      (good : ∀ (m : ℕ) (w : Fin m → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        p ≤ probAboveMean m w p)
      (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
      p / (1+p) ≤ probAboveMean m w (p / (1+p)) := by
    apply lift_remainder hp hp₁ m w hsum
    intro x
    dsimp only
    intro hs
    apply good
    · intro i
      apply div_nonneg _ hs.le
      unfold remaining
      split <;> simp [hw i]
    · rw [← Finset.sum_div, div_self hs.ne']
  constructor
  · intro strip p hp hp₃ m w hm hw hsum
    rcases eq_or_lt_of_le hp with he | hp
    · subst p
      unfold probAboveMean
      apply Finset.sum_nonneg
      intro v _
      exact mul_nonneg (Finset.prod_nonneg (fun i _ => by split <;> norm_num))
        (by split <;> norm_num)
    have hrec : 3 ≤ 1/p := (le_div_iff₀ hp).mpr (by linarith)
    let n := ⌊1/p-3⌋₊
    let a := 1/p-(n : ℝ)
    have ha : 3 ≤ a := by
      have h : (n : ℝ) ≤ 1/p-3 := Nat.floor_le (by linarith)
      dsimp [a]; linarith
    have ha' : a < 4 := by
      have h : 1/p-3 < (n : ℝ)+1 := Nat.lt_floor_add_one _
      dsimp [a]; linarith
    have ha₀ : 0 < a := by linarith
    have iter (j : ℕ) : ∀ (m : ℕ) (u : Fin m → ℝ), (∀ i, 0 ≤ u i) → ∑ i, u i = 1 →
        1/(a+j) ≤ probAboveMean m u (1/(a+j)) := by
      induction j with
      | zero =>
        simpa only [Nat.cast_zero, add_zero] using
          allow_zero (1/a) (strip (1/a) ((div_lt_div_iff₀ (by norm_num : (0:ℝ)<4) ha₀).mpr (by linarith))
            ((one_div_le_one_div_of_le (by norm_num) ha)))
      | succ j ih =>
        intro m u hu hs
        have hd : 0 < a+j := by positivity
        have h₁ : 1/(a+(j:ℝ)) ≤ 1 := (div_le_one hd).mpr (by linarith [Nat.cast_nonneg j (α := ℝ)])
        have hh := lift_nonnegative (one_div_pos.mpr hd) h₁ ih m u hu hs
        have eq : (1/(a+(j:ℝ)))/(1+1/(a+j)) = 1/(a+(j+1)) := by
          field_simp
          ring
        simpa only [Nat.cast_succ, eq] using hh
    have he : 1/(a+(n:ℝ)) = p := by simp [a]
    simpa only [he] using iter n m w (fun i => (hw i).le) hsum
  · intro full p hp
    exact full p (by linarith)

/-- If an increasing event has probability at least p under bias p, it has probability
at least q under any larger bias q below one. -/
theorem increasing_event_bound {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1)
    {m : ℕ} (f : (Fin m → Bool) → Bool) (hf : Monotone f) (h : p ≤ (∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) * (if f x then (1:ℝ) else 0))) :
    q ≤ (∑ x : Fin m → Bool, (∏ i, if x i then q else 1-q) * (if f x then (1:ℝ) else 0)) := by
  classical
  let average {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → ℝ) : ℝ :=
    ∑ x, (∏ i, if x i then p else 1-p) * f x

  have split_average {m : ℕ} (p : ℝ) (f : (Fin (m+1) → Bool) → ℝ) :
      average p f = (1-p) * average p (fun x => f (Fin.cons false x)) +
        p * average p (fun x => f (Fin.cons true x)) := by
    unfold average
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fintype.sum_bool, Finset.mul_sum, mul_assoc]
    simp only [Bool.false_eq_true, if_false, if_true]
    exact add_comm _ _

  have average_mono {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
      {f g : (Fin m → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : average p f ≤ average p g :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x)
      (Finset.prod_nonneg (fun i _ => by split <;> linarith))

  have average_const {m : ℕ} (p c : ℝ) :
      average p (fun _ : Fin m → Bool => c) = c := by
    unfold average
    rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then p else 1-p)]
    simp

  let eventProb {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → Bool) : ℝ :=
    average p (fun x => if f x then 1 else 0)

  have event_bounds {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
      (f : (Fin m → Bool) → Bool) : eventProb p f ∈ Set.Icc 0 1 := by
    constructor
    · rw [← average_const (m := m) p 0]
      exact average_mono hp hp' fun x => by split <;> norm_num
    · rw [← average_const (m := m) p 1]
      exact average_mono hp hp' fun x => by split <;> norm_num

  let boost (c x : ℝ) := (1+c)*x/(1+c*x)

  have boost_mono {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hab : a ≤ b) :
      boost c a ≤ boost c b := by
    have hb := ha.trans hab
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (show 0 ≤ 1+c by linarith) (sub_nonneg.mpr hab)]

  have boost_mix {p q c a b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : p ≤ q)
      (hc : 0 ≤ c) (hrel : q-p = c*p*(1-q)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      boost c ((1-p)*a+p*b) ≤ (1-q)*boost c a+q*boost c b := by
    let x := (1-p)*a+p*b
    have hb₀ := ha.trans hab
    have hx : 0 ≤ x := add_nonneg (mul_nonneg (sub_nonneg.mpr hp') ha) (mul_nonneg hp hb₀)
    have hqp := sub_nonneg.mpr hq
    have hqb := hp.trans hq
    have hp1 := sub_nonneg.mpr hp'
    have hb1 := sub_nonneg.mpr hb
    have hcross : 0 ≤ q*(1+c*x)-p*(1+c*b) := by
      calc 0 ≤ (q-p)*(1-b) + c*q*(1-p)*a := by positivity
           _ = q*(1+c*x)-p*(1+c*b) := by dsimp [x]; linear_combination -b*hrel
    have da : 0 < 1+c*a := by positivity
    have db : 0 < 1+c*b := by positivity
    have dx : 0 < 1+c*x := by positivity
    apply sub_nonneg.mp
    change 0 ≤ (1-q)*boost c a+q*boost c b-boost c x
    calc 0 ≤ (1+c)*(b-a)*(q*(1+c*x)-p*(1+c*b))/((1+c*a)*(1+c*b)*(1+c*x)) := by positivity
         _ = _ := by
           unfold boost
           field_simp
           dsimp [x]
           ring

  have bias_comparison {p q c : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
      (hc : 0 ≤ c) (hrel : q-p = c*p*(1-q)) (m : ℕ) (f : (Fin m → Bool) → Bool)
      (hf : Monotone f) : boost c (eventProb p f) ≤ eventProb q f := by
    induction m with
    | zero =>
      have h0 (r : ℝ) : eventProb r f = (if f default then 1 else 0) := by
        calc eventProb r f = average r (fun _ : Fin 0 → Bool => if f default then 1 else 0) := by
               unfold eventProb
               congr 1
               funext x
               rw [Subsingleton.elim x (default : Fin 0 → Bool)]
             _ = _ := average_const _ _
      simp only [h0]
      cases f default <;> simp [boost, (show (1+c) ≠ 0 by positivity)]
    | succ m ih =>
      let f₀ (x : Fin m → Bool) := f (Fin.cons false x)
      let f₁ (x : Fin m → Bool) := f (Fin.cons true x)
      have hcons {b b' : Bool} {x x' : Fin m → Bool} (h₁ : b ≤ b') (h₂ : x ≤ x') :
          Fin.cons (α := fun _ : Fin (m+1) => Bool) b x ≤ Fin.cons b' x' :=
        (Fin.consOrderIso (fun _ : Fin (m+1) => Bool)).monotone (show (b,x) ≤ (b',x') from ⟨h₁,h₂⟩)
      have h₀ := ih f₀ (fun _ _ h => hf (hcons le_rfl h))
      have h₁ := ih f₁ (fun _ _ h => hf (hcons le_rfl h))
      have hab : eventProb p f₀ ≤ eventProb p f₁ := by
        apply average_mono hp (hpq.trans hq)
        intro x
        have h : f₀ x ≤ f₁ x := hf (hcons (by decide : false ≤ true) (le_refl x))
        cases h0 : f₀ x <;> cases h1 : f₁ x <;> simp_all
        exact False.elim ((by decide : ¬true ≤ false) h)
      have hsplit (r : ℝ) : eventProb r f = (1-r)*eventProb r f₀ + r*eventProb r f₁ :=
        split_average r _
      rw [hsplit, hsplit]
      apply (boost_mix hp (hpq.trans hq) hpq hc hrel (event_bounds hp (hpq.trans hq) f₀).1
        hab (event_bounds hp (hpq.trans hq) f₁).2).trans
      exact add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hq))
        (mul_le_mul_of_nonneg_left h₁ (hp.trans hpq))

  have propagate {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1)
      {m : ℕ} (f : (Fin m → Bool) → Bool) (hf : Monotone f) (h : p ≤ eventProb p f) :
      q ≤ eventProb q f := by
    let c := (q-p)/(p*(1-q))
    have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hpq) (by positivity)
    have hrel : q-p = c*p*(1-q) := by dsimp [c]; field_simp [sub_ne_zero.mpr hq.ne']
    have hfix : boost c p = q := by
      unfold boost
      apply (div_eq_iff (by positivity : 1+c*p ≠ 0)).mpr
      linarith
    exact hfix.ge.trans ((boost_mono hc hp.le h).trans (bias_comparison hp.le hpq hq.le hc hrel m f hf))
  exact propagate hp hpq hq f hf h

/-- In each fixed dimension, all normalized nonnegative weight vectors satisfy the
strict-tail inequality on a common right neighbourhood of every reciprocal 1/n, n ≥ 4. -/
theorem reciprocal_right_band {n : ℕ} (hn : 4 ≤ n) (m : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℝ, 1/n ≤ p → p ≤ 1/n+ε →
      ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        p ≤ (∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) * (if p < ∑ i, if x i then w i else 0 then (1:ℝ) else 0)) := by
  classical
  let average {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → ℝ) : ℝ :=
    ∑ x, (∏ i, if x i then p else 1-p) * f x

  have split_average {m : ℕ} (p : ℝ) (f : (Fin (m+1) → Bool) → ℝ) :
      average p f = (1-p) * average p (fun x => f (Fin.cons false x)) +
        p * average p (fun x => f (Fin.cons true x)) := by
    unfold average
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fintype.sum_bool, Finset.mul_sum, mul_assoc]
    simp only [Bool.false_eq_true, if_false, if_true]
    exact add_comm _ _

  have average_mono {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
      {f g : (Fin m → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : average p f ≤ average p g :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x)
      (Finset.prod_nonneg (fun i _ => by split <;> linarith))

  have average_const {m : ℕ} (p c : ℝ) :
      average p (fun _ : Fin m → Bool => c) = c := by
    unfold average
    rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then p else 1-p)]
    simp

  let eventProb {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → Bool) : ℝ :=
    average p (fun x => if f x then 1 else 0)

  have avg_add {m : ℕ} (p : ℝ) (f g : (Fin m → Bool) → ℝ) :
      average p (fun x => f x + g x) = average p f + average p g := by
    simp [average, mul_add, Finset.sum_add_distrib]

  have avg_scale {m : ℕ} (p a : ℝ) (f : (Fin m → Bool) → ℝ) :
      average p (fun x => a * f x) = a * average p f := by
    unfold average
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring

  let load {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) := ∑ i, if x i then w i else 0

  have load_monotone {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
      Monotone (load w) := by
    intro x y h
    apply Finset.sum_le_sum
    intro i _
    have hi := h i
    cases hx : x i <;> cases hy : y i <;> simp_all
    exact False.elim ((by decide : ¬true ≤ false) hi)

  let strictTail {m : ℕ} (p : ℝ) (w : Fin m → ℝ) (u : ℝ) :=
    average p (fun x => if u < load w x then 1 else 0)

  have strictTail_split {m : ℕ} (p a : ℝ) (w : Fin m → ℝ) (u : ℝ) :
      strictTail p (Fin.cons a w) u = (1-p)*strictTail p w u + p*strictTail p w (u-a) := by
    have e (v : ℝ) : u < a+v ↔ u-a < v := by constructor <;> intro h <;> linarith
    unfold strictTail
    rw [split_average]
    simp only [load, Fin.sum_univ_succ, Fin.cons_succ, Fin.cons_zero, Bool.false_eq_true,
      if_false, if_true, zero_add, e]

  have fair_two_cuts (m : ℕ) (w : Fin m → ℝ) (u v : ℝ)
      (h : u+v < ∑ i, w i) :
      1 ≤ strictTail (1/2) w u + strictTail (1/2) w v := by
    induction m generalizing u v with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h
      simp [strictTail, average, load]
      split_ifs <;> norm_num at *
      linarith
    | succ m ih =>
      let z (i : Fin m) := w i.succ
      have E : w = Fin.cons (w 0) z := by ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
      rw [Fin.sum_univ_succ] at h
      have A := ih z (u-w 0) v (by dsimp [z]; linarith)
      have B := ih z u (v-w 0) (by dsimp [z]; linarith)
      rw [E, strictTail_split, strictTail_split]
      linarith

  have fair_half_cut {m : ℕ} (w : Fin m → ℝ) (u : ℝ) (h : 2*u < ∑ i, w i) :
      1/2 ≤ strictTail (1/2) w u := by
    linarith [fair_two_cuts m w u u (by linarith)]

  have strictTail_nonneg {m : ℕ} (w : Fin m → ℝ) (u p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
      0 ≤ strictTail p w u := by
    rw [← average_const (m := m) p 0]
    exact average_mono hp hq fun x => by split <;> norm_num

  have fair_half_tie (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
      (u : ℝ) (hu : 0 < u) (ht : ∑ i, w i = 2*u) : 1/4 ≤ strictTail (1/2) w u := by
    induction m with
    | zero => simp at ht; linarith
    | succ m ih =>
      let z (i : Fin m) := w i.succ
      have E : w = Fin.cons (w 0) z := by ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
      rw [Fin.sum_univ_succ] at ht
      rw [E, strictTail_split]
      by_cases h0 : 0 < w 0
      · have H := fair_half_cut z (u-w 0) (by dsimp [z]; linarith)
        linarith [strictTail_nonneg z u (1/2) (by norm_num) (by norm_num)]
      · have eq := le_antisymm (le_of_not_gt h0) (hw 0)
        rw [eq, sub_zero]
        have H := ih z (fun j => hw j.succ) (by dsimp [z]; linarith)
        linarith

  let masked {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) (i : Fin m) :=
    if x i then w i else 0

  have strict_thinning (r p : ℝ) (m : ℕ) (w : Fin m → ℝ) (u : ℝ) :
      strictTail (r*p) w u = average r (fun x => strictTail p (masked w x) u) := by
    induction m generalizing u with
    | zero => simp [strictTail, average, load]
    | succ m ih =>
      let z (i : Fin m) := w i.succ
      have E : w = Fin.cons (w 0) z := by ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
      have M (b : Bool) (x : Fin m → Bool) : masked w (Fin.cons b x) =
          Fin.cons (if b then w 0 else 0) (masked z x) := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [masked, z]
      conv_lhs => rw [E, strictTail_split]
      conv_rhs => rw [split_average]
      simp only [M, strictTail_split, Bool.false_eq_true, if_false, if_true, sub_zero, avg_add, avg_scale]
      rw [ih z u, ih z (u-w 0)]
      ring

  have average_flip {m : ℕ} (r : ℝ) (f : (Fin m → Bool) → ℝ) :
      average r (fun x => f (fun i => !(x i))) = average (1-r) f := by
    classical
    let e := (Equiv.refl (Fin m)).arrowCongr Equiv.boolNot
    have E (x : Fin m → Bool) : e x = fun i => !(x i) := rfl
    let mass (x : Fin m → Bool) := ∏ i, if x i then 1-r else 1-(1-r)
    have weight (x : Fin m → Bool) : (∏ i, if x i then r else 1-r) = mass (e x) := by
      apply Finset.prod_congr rfl
      intro i _
      cases h : x i <;> simp [E, h]
    unfold average
    simpa only [weight, E, mass] using (e.sum_comp (fun x => mass x * f x))

  have fair_flip {m : ℕ} (f : (Fin m → Bool) → ℝ) :
      average (1/2) (fun x => f (fun i => !(x i))) = average (1/2) f := by
    convert average_flip (1/2) f using 1
    norm_num

  have strict_one_quarter {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
      (ht : ∑ i, w i = 1) :
      1/4 ≤ eventProb (1/4) (fun x => decide ((1/4:ℝ) < ∑ i, if x i then w i else 0)) := by
    simp only [eventProb, decide_eq_true_eq]
    change 1/4 ≤ strictTail (1/4) w (1/4)
    rw [show (1/4:ℝ) = (1/2)*(1/2) by norm_num, strict_thinning]
    norm_num1
    let F (x : Fin m → Bool) := strictTail (1/2) (masked w x) (1/4)
    have point (x : Fin m → Bool) : 1/2 ≤ F x + F (fun i => !(x i)) := by
      let y (i : Fin m) := !(x i)
      have total : (∑ i, masked w x i) + (∑ i, masked w y i) = 1 := by
        rw [← ht, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        cases h : x i <;> simp [masked, y, h]
      have pos (v : Fin m → Bool) (i : Fin m) : 0 ≤ masked w v i := by
        unfold masked
        split <;> simp [hw]
      change 1/2 ≤ strictTail (1/2) (masked w x) (1/4) + strictTail (1/2) (masked w y) (1/4)
      rcases lt_trichotomy (∑ i, masked w x i) (1/2) with small | same | big
      · linarith [fair_half_cut (masked w y) (1/4) (by linarith),
          strictTail_nonneg (masked w x) (1/4) (1/2) (by norm_num) (by norm_num)]
      · linarith [fair_half_tie m (masked w x) (pos x) (1/4) (by norm_num) (by linarith),
          fair_half_tie m (masked w y) (pos y) (1/4) (by norm_num) (by linarith)]
      · linarith [fair_half_cut (masked w x) (1/4) (by linarith),
          strictTail_nonneg (masked w y) (1/4) (1/2) (by norm_num) (by norm_num)]
    have avg := average_mono (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) point
    rw [average_const, avg_add, fair_flip F] at avg
    change 1/4 ≤ average (1/2) F
    linarith

  have strict_lift {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
      (good : ∀ (m : ℕ) (w : Fin m → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → p ≤ strictTail p w p)
      (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
      p/(1+p) ≤ strictTail (p/(1+p)) w (p/(1+p)) := by
    let r := p/(1+p)
    have D : 0 < 1+p := by linarith
    have R : 0 < r := div_pos hp D
    have R' : r < 1 := (div_lt_one D).mpr (by linarith)
    have coeff : (1-r)*p = r := by dsimp [r]; field_simp; ring
    let rest (x : Fin m → Bool) := masked w (fun i => !(x i))
    let P := strictTail r w r
    let F (x : Fin m → Bool) : ℝ := if r < load w x then 1 else 0
    have point (x : Fin m → Bool) :
        p + (-p)*F x ≤ strictTail p (rest x) r := by
      by_cases hit : r < load w x
      · simpa [F, hit] using strictTail_nonneg (rest x) r p hp.le hp'
      let s := ∑ i, rest x i
      have total : s+load w x = 1 := by
        unfold s load
        rw [← ht, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        cases b : x i <;> simp [rest, masked, b]
      have S : 0 < s := by linarith
      have nonneg (i) : 0 ≤ rest x i := by
        cases b : x i <;> simp [rest, masked, b, hw]
      have H := good m (fun i => rest x i / s) (fun i => div_nonneg (nonneg i) S.le)
        (by rw [← Finset.sum_div]; exact div_self (ne_of_gt S))
      simp only [F, if_neg hit, mul_zero, add_zero]
      apply H.trans
      apply average_mono hp.le hp'
      intro y
      have scale : load (fun i => rest x i / s) y = load (rest x) y / s := by
        unfold load
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        cases y i <;> simp
      have inc (h : p < load (fun i => rest x i / s) y) : r < load (rest x) y := by
        rw [scale, lt_div_iff₀ S] at h
        have bound := mul_le_mul_of_nonneg_right (show 1-r ≤ s by linarith) hp.le
        linarith
      by_cases h : p < load (fun i => rest x i / s) y
      · simp only [h, inc h, if_true, le_refl]
      · simp only [if_neg h]; split <;> norm_num
    have lower := average_mono R.le R'.le point
    rw [avg_add, average_const, avg_scale] at lower
    have second : average r (fun x => strictTail p (rest x) r) = P := by
      calc _ = average (1-r) (fun x => strictTail p (masked w x) r) :=
             average_flip r (fun x => strictTail p (masked w x) r)
           _ = strictTail ((1-r)*p) w r := (strict_thinning _ _ _ _ _).symm
           _ = _ := by rw [coeff]
    rw [second] at lower
    change p + (-p)*P ≤ P at lower
    change p/(1+p) ≤ P
    apply (div_le_iff₀ D).mpr
    linarith

  have strict_reciprocal {n : ℕ} (hn : 4 ≤ n) (m : ℕ) (w : Fin m → ℝ)
      (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
      1/(n:ℝ) ≤ eventProb (1/n) (fun x => decide (1/(n:ℝ) < ∑ i, if x i then w i else 0)) := by
    have aux (k : ℕ) (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
        1/(4+(k:ℝ)) ≤ strictTail (1/(4+k)) w (1/(4+k)) := by
      induction k generalizing m with
      | zero =>
        have Q := strict_one_quarter w hw ht
        simpa only [Nat.cast_zero, add_zero, eventProb, decide_eq_true_eq, strictTail, load] using Q
      | succ k ih =>
        have K : (0:ℝ) < 4+k := by positivity
        have H := strict_lift (p := 1/(4+(k:ℝ))) (by positivity) (by rw [div_le_one K]; linarith [Nat.cast_nonneg (α := ℝ) k])
          ih m w hw ht
        have e : (1/(4+(k:ℝ)))/(1+1/(4+k)) = 1/(4+(k+1)) := by field_simp; ring
        simpa only [Nat.cast_succ, e] using H
    obtain ⟨k,hk⟩ : ∃ k, n=4+k := ⟨n-4, by omega⟩
    subst n
    simp only [Nat.cast_add, Nat.cast_ofNat, eventProb, decide_eq_true_eq]
    exact aux k m w hw ht

  have propagate {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1)
      {m : ℕ} (f : (Fin m → Bool) → Bool) (hf : Monotone f) (h : p ≤ eventProb p f) :
      q ≤ eventProb q f := increasing_event_bound hp hpq hq f hf h
  have right_band_of_strict (m : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
      (good : ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        r ≤ eventProb r (fun x => decide (r < ∑ i, if x i then w i else 0))) :
      ∃ ε : ℝ, 0 < ε ∧ ∀ (p : ℝ), r ≤ p → p ≤ r+ε →
        ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
          p ≤ eventProb p (fun x => decide (p < ∑ i, if x i then w i else 0)) := by
    classical
    let K : Set (Fin m → ℝ) := Set.Icc 0 1 ∩ {w | ∑ i, w i = 1}
    have compact : IsCompact K := isCompact_Icc.inter_right
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    let C (f : (Fin m → Bool) → Bool) : Set (ℝ × (Fin m → ℝ)) :=
      {z | ∀ x, f x = true → z.1 < load z.2 x}
    have Copen (f : (Fin m → Bool) → Bool) : IsOpen (C f) := by
      have eq : C f = ⋂ x : {x // f x = true}, {z : ℝ × (Fin m → ℝ) | z.1 < load z.2 x.val} := by
        ext z
        simp [C]
      rw [eq]
      apply isOpen_iInter_of_finite
      intro x
      apply isOpen_lt continuous_fst
      unfold load
      apply continuous_finsetSum
      intro i _
      cases x.val i <;> simp <;> fun_prop
    let methods := {f : (Fin m → Bool) → Bool // Monotone f ∧ r ≤ eventProb r f}
    let U := ⋃ f : methods, C f.val
    have subset : ({r} : Set ℝ) ×ˢ K ⊆ U := by
      intro z hz
      obtain ⟨rfl, hz⟩ : z.1 = r ∧ z.2 ∈ K := hz
      let f (x : Fin m → Bool) := decide (z.1 < load z.2 x)
      have mono : Monotone f := by
        intro x y h
        by_cases h' : z.1 < load z.2 x
        · simp [f, h', h'.trans_le (load_monotone z.2 hz.1.1 h)]
        · simp [f, h']
      apply Set.mem_iUnion.mpr
      refine ⟨⟨f,mono,good z.2 hz.1.1 hz.2⟩,?_⟩
      intro x hx
      exact of_decide_eq_true hx
    obtain ⟨v, W, Vo, _, rv, KW, rect⟩ := generalized_tube_lemma isCompact_singleton compact
      (isOpen_iUnion fun f : methods => Copen f.val) subset
    obtain ⟨d, dpos, ball⟩ := Metric.isOpen_iff.mp Vo r (rv (Set.mem_singleton r))
    refine ⟨min (d/2) ((1-r)/2), lt_min (by positivity) (by linarith), ?_⟩
    intro p rp pp w hw ht
    have pd : p-r < d := by linarith [min_le_left (d/2) ((1-r)/2)]
    have p1 : p < 1 := by linarith [min_le_right (d/2) ((1-r)/2)]
    have pv : p ∈ v := ball (by simpa only [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr rp)] using pd)
    have wk : w ∈ K := ⟨⟨hw,fun i => (Finset.single_le_sum (f := w) (fun j _ => hw j) (mem_univ i)).trans_eq ht⟩,ht⟩
    obtain ⟨f, member⟩ := Set.mem_iUnion.mp (rect (show (p,w) ∈ v ×ˢ W from ⟨pv,KW wk⟩))
    have lower := propagate hr rp p1 f.val f.property.1 f.property.2
    apply lower.trans
    apply average_mono (hr.le.trans rp) p1.le
    intro x
    by_cases h : f.val x = true
    · have e : p < ∑ i, if x i then w i else 0 := member x h
      simp only [decide_eq_true_eq, if_pos e, if_pos h, le_refl]
    · simp only [decide_eq_true_eq, if_neg h]
      split_ifs <;> norm_num

  have reciprocal_right_band {n : ℕ} (hn : 4 ≤ n) (m : ℕ) :
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℝ, 1/n ≤ p → p ≤ 1/n+ε →
        ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
          p ≤ eventProb p (fun x => decide (p < ∑ i, if x i then w i else 0)) := by
    have N : (4:ℝ) ≤ n := by exact_mod_cast hn
    exact right_band_of_strict m (by positivity) ((div_lt_one (by linarith)).mpr (by linarith))
      (strict_reciprocal hn m)
  obtain ⟨ε,hε,H⟩ := reciprocal_right_band hn m
  refine ⟨ε,hε,?_⟩
  intro p hp hp' w hw ht
  simpa only [eventProb, average, decide_eq_true_eq] using H p hp hp' w hw ht

theorem forced_colour {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (p : ℝ)
    (hp : 1/4 ≤ p) (hp' : p < 1)
    (h : ∀ x : Fin m → Fin 4, ∃ c : Fin 4, p ≤ ∑ i, if x i = c then w i else 0) :
    p ≤ probAboveMean m w p := by
  classical
  let average {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → ℝ) : ℝ :=
    ∑ x, (∏ i, if x i then p else 1-p) * f x

  have split_average {m : ℕ} (p : ℝ) (f : (Fin (m+1) → Bool) → ℝ) :
      average p f = (1-p) * average p (fun x => f (Fin.cons false x)) +
        p * average p (fun x => f (Fin.cons true x)) := by
    unfold average
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fintype.sum_bool, Finset.mul_sum, mul_assoc]
    simp only [Bool.false_eq_true, if_false, if_true]
    exact add_comm _ _

  have average_mono {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
      {f g : (Fin m → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : average p f ≤ average p g :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x)
      (Finset.prod_nonneg (fun i _ => by split <;> linarith))

  have average_const {m : ℕ} (p c : ℝ) :
      average p (fun _ : Fin m → Bool => c) = c := by
    unfold average
    rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then p else 1-p)]
    simp

  let eventProb {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → Bool) : ℝ :=
    average p (fun x => if f x then 1 else 0)

  have propagate {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1)
      {m : ℕ} (f : (Fin m → Bool) → Bool) (hf : Monotone f) (h : p ≤ eventProb p f) :
      q ≤ eventProb q f := increasing_event_bound hp hpq hq f hf h

  let load {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) := ∑ i, if x i then w i else 0

  have load_monotone {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
      Monotone (load w) := by
    intro x y h
    apply Finset.sum_le_sum
    intro i _
    have hi := h i
    cases hx : x i <;> cases hy : y i <;> simp_all
    exact False.elim ((by decide : ¬true ≤ false) hi)
  classical
  let f (v : Fin m → Bool) := decide (p ≤ load w v)
  have hf : Monotone f := by
    intro x y hxy
    by_cases hwin : p ≤ load w x
    · simp [f, hwin, hwin.trans (load_monotone w hw hxy)]
    · simp [f, hwin]
  have scalePos : 0 < (1/4 : ℝ)/p := by apply div_pos (by norm_num) (by linarith)
  let z (i : Fin m) := ((1/4 : ℝ)/p)*w i
  have scale (v : Fin m → Bool) :
      (1/4 : ℝ) ≤ ∑ i, z i * (if v i then 1 else 0) ↔ p ≤ load w v := by
    have eq : (∑ i, z i * (if v i then 1 else 0)) = ((1/4 : ℝ)/p)*load w v := by
      unfold load
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      cases v i <;> simp [z]
    rw [eq, ← mul_le_mul_iff_right₀ scalePos]
    field_simp [show p ≠ 0 by linarith] 
  have base : (1/4 : ℝ) ≤ probAboveMean m z (1/4) := by
    have hd : (∑ _ : Fin 4, (1/4 : ℝ)) = 1 := by norm_num
    apply test_family (fun _ : Fin 4 => (1/4 : ℝ)) (fun _ => by norm_num) hd
      (fun t a : Fin 4 => decide (a = t))
    · intro t
      apply balanced_of_true _ _ _ hd
      simp
    · intro x
      obtain ⟨t, ht⟩ := h x
      have won : (1/4 : ℝ) ≤ ∑ i, z i * (if decide (x i = t) then 1 else 0) :=
        (scale _).mpr (by simpa [load] using ht)
      have term := Finset.single_le_sum (f := fun c : Fin 4 =>
        if (1/4 : ℝ) ≤ ∑ i, z i * (if decide (x i = c) then 1 else 0) then (1:ℝ) else 0)
        (fun c _ => by split <;> norm_num) (Finset.mem_univ t)
      rw [if_pos won] at term
      rw [show (Fintype.card (Fin 4) : ℝ)*(1/4) = 1 by norm_num]
      exact term
  have eql : probAboveMean m z (1/4) = eventProb (1/4) f := by
    unfold probAboveMean eventProb average
    apply Finset.sum_congr rfl
    intro v _
    simp only [scale, f, decide_eq_true_eq]
  have eqp : probAboveMean m w p = eventProb p f := by
    unfold probAboveMean eventProb average
    apply Finset.sum_congr rfl
    intro v _
    have hs : (∑ i, w i * (if v i then 1 else 0)) = load w v := by simp [load, mul_ite]
    rw [hs]
    by_cases hc : p ≤ load w v <;> simp [f, hc]
  rw [eqp]
  exact propagate (by norm_num) hp hp' f hf (base.trans_eq eql)

theorem four_class_reduction :
    (∀ (p : ℝ), 1/4 < p → p < 1/3 →
      ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
        (∃ x : Fin m → Fin 4, ∀ c : Fin 4, (∑ i, if x i = c then w i else 0) < p) →
          p ≤ probAboveMean m w p) ↔ (type_of% @OMA.S_arxiv_2606_30287.main) := by
  constructor
  · intro packed
    apply upper_strip_iff.mp
    intro p hp hthird m w hm hw hsum
    rcases hthird.eq_or_lt with h | h
    · subst p
      simpa using reciprocal 3 (by decide) m w hsum
    by_cases small : ∃ x : Fin m → Fin 4, ∀ c : Fin 4, (∑ i, if x i = c then w i else 0) < p
    · exact packed p hp h m w hm hw hsum small
    · push Not at small
      exact forced_colour w (fun i => (hw i).le) p hp.le (by linarith) small
  · intro full p hp hp' m w hm hw hsum _
    exact full p (by linarith) hp'.le m w hm hw hsum

theorem of_large_weight {m : ℕ} (w : Fin m → ℝ) (p : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (a : Fin m) (ha : p ≤ w a) : p ≤ probAboveMean m w p := by
  classical
  let d (i : Fin m) (b : Bool) : ℝ := if b then p else if i = a then 0 else 1-p
  have marg : (∑ v : Fin m → Bool, ∏ i, d i (v i)) = p := by
    rw [← Fintype.prod_sum]
    calc ∏ i, ∑ b, d i b = ∏ i : Fin m, (if i = a then p else 1) := by
          apply Finset.prod_congr rfl
          intro i _
          by_cases h : i = a <;> simp [d, h]
         _ = p := by simp
  apply marg.ge.trans
  unfold probAboveMean
  apply Finset.sum_le_sum
  intro v _
  by_cases hva : v a = true
  · have hsum : p ≤ ∑ i, w i * (if v i then 1 else 0) := ha.trans (by
      have hh := Finset.single_le_sum (f := fun i => w i * (if v i then 1 else 0))
        (fun i _ => mul_nonneg (hw i) (by split <;> norm_num)) (Finset.mem_univ a)
      simpa [hva] using hh)
    rw [if_pos hsum, mul_one]
    apply le_of_eq
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i = a
    · subst i
      simp [d, hva]
    · simp [d, h]
  · have h0 : d a (v a) = 0 := by simp [d, hva]
    rw [Finset.prod_eq_zero (Finset.mem_univ a) h0]
    apply mul_nonneg
    · apply Finset.prod_nonneg
      intro i _
      split <;> linarith
    · split <;> norm_num

lemma disjoint_winners {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 < p)
    (hp' : p ≤ 1/3) (hw : ∑ i, w i = 1) (light : ∀ i, w i < p) :
    ∃ S : Finset (Fin m), p ≤ ∑ i ∈ S, w i ∧ p ≤ ∑ i ∈ Sᶜ, w i := by
  classical
  let wins : Finset (Finset (Fin m)) := univ.filter (fun S => p ≤ ∑ i ∈ S, w i)
  have U : univ ∈ wins := mem_filter.mpr ⟨mem_univ _, by rw [hw]; linarith⟩
  obtain ⟨S, Sw, least⟩ := exists_min_image wins Finset.card ⟨_,U⟩
  have hS := (mem_filter.mp Sw).2
  have hne : S.Nonempty := by
    by_contra! e
    simp [e] at hS
    linarith
  obtain ⟨i,hi⟩ := hne
  have small : (∑ j ∈ S.erase i, w j) < p := by
    by_contra! h
    have bound := least _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact (not_lt_of_ge bound) (card_erase_lt_of_mem hi)
  have add := Finset.add_sum_erase S w hi
  have comp := Finset.sum_add_sum_compl S w
  exact ⟨S, hS, by linarith [light i]⟩

theorem near_one_third {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 < p)
    (hp' : p ≤ 1/3) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hband : 3*p ≤ ((3:ℝ)^m+1)*p^m) : p ≤ probAboveMean m w p := by
  classical
  let bucket {A : Type} [DecidableEq A] {m : ℕ} (x : Fin m → A)
      (w : Fin m → ℝ) (a : A) : ℝ := ∑ i, if x i = a then w i else 0

  have bucket_sum {A : Type} [DecidableEq A] {m : ℕ} (x : Fin m → A)
      (w : Fin m → ℝ) (s : Finset A) :
      ∑ a ∈ s, bucket x w a = ∑ i, w i * (if x i ∈ s then 1 else 0) := by
    unfold bucket
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq, mul_ite]

  let load {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) := ∑ i, if x i then w i else 0
  by_cases heavy : ∃ i, p ≤ w i
  · obtain ⟨i,hi⟩ := heavy
    exact of_large_weight w p hp.le (by linarith) hw i hi
  push Not at heavy
  obtain ⟨S, hs, hcompl⟩ := disjoint_winners w hp hp' ht heavy
  let W (x : Fin m → Fin 3) (c : Fin 3) : ℝ := if p ≤ bucket x w c then 1 else 0
  have cover (x : Fin m → Fin 3) : 1 ≤ ∑ c, W x c := by
    have sum : ∑ c, bucket x w c = 1 := by simpa [ht] using bucket_sum x w univ
    obtain ⟨j,hj⟩ : ∃ j, p ≤ bucket x w j := by
      by_contra! h
      have hsum := Finset.sum_lt_sum_of_nonempty (s := univ) Finset.univ_nonempty (fun c _ => h c)
      simp [sum] at hsum
      linarith
    have h := Finset.single_le_sum (f := W x) (fun i _ => by dsimp [W]; split <;> norm_num)
      (mem_univ j)
    simpa only [W, if_pos hj] using h
  let xstar (i : Fin m) : Fin 3 := if i ∈ S then 0 else 1
  have h0 : bucket xstar w 0 = ∑ i ∈ S, w i := by
    unfold bucket
    rw [← Finset.sum_filter]
    congr 1
    ext i
    by_cases hi : i ∈ S <;> simp [xstar, hi]
  have h1 : bucket xstar w 1 = ∑ i ∈ Sᶜ, w i := by
    unfold bucket
    rw [← Finset.sum_filter]
    congr 1
    ext i
    by_cases hi : i ∈ S <;> simp [xstar, hi]
  have star : 2 ≤ ∑ c, W xstar c := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    change 2 ≤ W xstar 0 + (W xstar 1 + (W xstar 2 + 0))
    have h2 : 0 ≤ W xstar 2 := by dsimp [W]; split <;> norm_num
    have h₀ : W xstar 0 = 1 := if_pos (hs.trans_eq h0.symm)
    have h₁ : W xstar 1 = 1 := if_pos (hcompl.trans_eq h1.symm)
    linarith
  have all : (3:ℝ)^m+1 ≤ ∑ x, ∑ c, W x c := by
    have hh := Finset.sum_le_sum (s := univ) (f := fun x => (1:ℝ) + if x = xstar then 1 else 0)
      (g := fun x => ∑ c, W x c) (fun x _ => by
        by_cases h : x=xstar
        · subst x; norm_num; exact star
        · simpa [h] using cover x)
    simpa [Finset.sum_add_distrib] using hh
  have per (c : Fin 3) : p^m * (∑ x, W x c) ≤ probAboveMean m w p := by
    let f (a : Fin 3) := decide (a=c)
    have marg (b : Bool) : (∑ a : Fin 3, if f a = b then p else 0) = if b then p else 2*p := by
      have one : (∑ a : Fin 3, if f a=true then p else 0) = p := by simp [f]
      cases b with
      | true => exact one
      | false =>
        have h : (∑ a : Fin 3, if f a=false then p else 0)+p = 3*p := by
          conv_lhs => rhs; rw [← one]
          rw [← Finset.sum_add_distrib]
          calc _ = ∑ _ : Fin 3, p := by
                 apply Finset.sum_congr rfl
                 intro i _
                 cases f i <;> simp
               _ = _ := by simp
        simp only [Bool.false_eq_true, if_false]; linarith
    let G (y : Fin m → Bool) : ℝ := if p ≤ load w y then 1 else 0
    have push := product_pushforward (I := Fin m) f (fun _ => p) G
    have equals : p^m * (∑ x, W x c) =
        ∑ y : Fin m → Bool, (∏ i, if y i then p else 2*p)*G y := by
      calc _ = ∑ x, (∏ _ : Fin m, p) * G (f ∘ x) := by
             rw [Finset.mul_sum]
             apply Finset.sum_congr rfl
             intro x _
             apply congrArg₂ (· * ·)
             · simp
             · by_cases win : p ≤ ∑ i, if x i = c then w i else 0 <;>
                 simp [G, W, bucket, load, f, Function.comp_def, win]
           _ = _ := by simpa only [marg] using push.symm
    rw [equals]
    unfold probAboveMean
    apply Finset.sum_le_sum
    intro y _
    have eq : (∑ i, w i * (if y i then 1 else 0)) = load w y := by simp [load, mul_ite]
    rw [eq]
    apply mul_le_mul_of_nonneg_right _ (show 0 ≤ G y by dsimp [G]; split <;> norm_num)
    apply Finset.prod_le_prod
    · intro i _
      split <;> linarith
    · intro i _
      cases y i <;> simp
      linarith
  have lower := mul_le_mul_of_nonneg_left all (pow_nonneg hp.le m)
  have both := Finset.sum_le_sum (s := univ) (fun c _ => per c)
  rw [← Finset.mul_sum, Finset.sum_comm] at both
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at both
  rw [mul_comm _ (p^m)] at hband
  linarith

lemma move_to_front {m : ℕ} (w : Fin (m+1) → ℝ) (i : Fin (m+1)) (p : ℝ) :
    probAboveMean (m+1) w p =
      probAboveMean (m+1) (Fin.cons (w i) (fun j => w (i.succAbove j))) p := by
  classical
  unfold probAboveMean
  conv_lhs => rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (m+1) => Bool) i)]
  conv_rhs => rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool))]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Fin.insertNthEquiv_apply, Fin.consEquiv_apply]
  conv_lhs => rw [Fin.prod_univ_succAbove _ i, Fin.sum_univ_succAbove _ i]
  conv_rhs => rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.cons_zero, Fin.cons_succ]

theorem of_partner_weight {m : ℕ} (w : Fin m → ℝ) (hw : ∀ k, 0 ≤ w k) (i : Fin m)
    {p : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
    (weight : 2*p ≤ ∑ j, if j ≠ i ∧ p ≤ w i+w j then w j else 0) :
    p ≤ probAboveMean m w p := by
  classical
  let average {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → ℝ) : ℝ :=
    ∑ x, (∏ i, if x i then p else 1-p) * f x

  have split_average {m : ℕ} (p : ℝ) (f : (Fin (m+1) → Bool) → ℝ) :
      average p f = (1-p) * average p (fun x => f (Fin.cons false x)) +
        p * average p (fun x => f (Fin.cons true x)) := by
    unfold average
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fintype.sum_bool, Finset.mul_sum, mul_assoc]
    simp only [Bool.false_eq_true, if_false, if_true]
    exact add_comm _ _

  have average_mono {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
      {f g : (Fin m → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : average p f ≤ average p g :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x)
      (Finset.prod_nonneg (fun i _ => by split <;> linarith))

  have average_const {m : ℕ} (p c : ℝ) :
      average p (fun _ : Fin m → Bool => c) = c := by
    unfold average
    rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then p else 1-p)]
    simp

  let load {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) := ∑ i, if x i then w i else 0

  let tailAt {m : ℕ} (p : ℝ) (w : Fin m → ℝ) (u : ℝ) :=
    average p (fun x => if u ≤ load w x then 1 else 0)

  have tailAt_split {m : ℕ} (p : ℝ) (w : Fin (m+1) → ℝ) (u : ℝ) :
      tailAt p w u = (1-p)*tailAt p (fun i => w i.succ) u +
        p*tailAt p (fun i => w i.succ) (u-w 0) := by
    unfold tailAt
    rw [split_average]
    have eq (x : Fin m → Bool) : u ≤ w 0 + load (fun i => w i.succ) x ↔
        u-w 0 ≤ load (fun i => w i.succ) x := by constructor <;> intro h <;> linarith
    simp only [load] at eq ⊢
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, if_false,
      if_true, zero_add, eq]

  have tailAt_nonneg {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 ≤ p)
      (hp' : p ≤ 1) (u : ℝ) : 0 ≤ tailAt p w u := by
    rw [← average_const (m := m) p 0]
    exact average_mono hp hp' fun x => by split <;> norm_num

  have tailAt_antitone {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 ≤ p)
      (hp' : p ≤ 1) : Antitone (tailAt p w) := by
    intro u v huv
    apply average_mono hp hp'
    intro x
    by_cases h : v ≤ load w x
    · simp [h, huv.trans h]
    · simp [h]; split <;> norm_num

  have tailAt_full {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
      (p : ℝ) {u : ℝ} (hu : u ≤ 0) : tailAt p w u = 1 := by
    have h (x : Fin m → Bool) : u ≤ load w x :=
      hu.trans (Finset.sum_nonneg (fun i _ => by split <;> simp [hw i]))
    simp only [tailAt, h, if_true, average_const]

  let pairCost (t : ℝ) (i j : ℕ) : ℝ :=
    if i = j then 2*t^(i+1) else t^(max i j)

  have pairCost_symm (t : ℝ) (i j : ℕ) : pairCost t i j = pairCost t j i := by
    by_cases h : i=j
    · subst i; rfl
    · simp [pairCost, h, Ne.symm h, max_comm]

  have pairCost_le_left {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (i j : ℕ) :
      pairCost t i j ≤ t^i := by
    by_cases h : i=j
    · simp only [pairCost, if_pos h, pow_succ]
      nlinarith only [mul_nonneg (pow_nonneg ht i) (show 0 ≤ 1-2*t by linarith)]
    · simp only [pairCost, if_neg h]
      exact pow_le_pow_of_le_one ht (by linarith) (le_max_left _ _)

  have pairCost_split {t : ℝ} (ht : 1/3 ≤ t) (i j : ℕ) :
      pairCost t i j ≤ pairCost t (i+1) j + pairCost t i (j+1) := by
    have ht0 : 0 ≤ t := by linarith
    wlog hij : i ≤ j generalizing i j
    · rw [pairCost_symm t i j, pairCost_symm t (i+1) j, pairCost_symm t i (j+1), add_comm]
      exact this j i (by omega)
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp [pairCost, two_mul]
    · by_cases adj : i+1=j
      · subst j
        simp only [pairCost, Nat.ne_of_lt hlt, if_false, if_true,
          max_eq_right hlt.le, show i ≠ i+1+1 by omega, max_eq_right (show i ≤ i+1+1 by omega)]
        rw [pow_succ t (i+1)]
        nlinarith only [mul_nonneg (pow_nonneg ht0 (i+1)) (show 0 ≤ 3*t-1 by linarith)]
      · have gap : i+1 < j := by omega
        simp only [pairCost, Nat.ne_of_lt hlt, Nat.ne_of_lt gap, show i ≠ j+1 by omega,
          if_false, max_eq_right hlt.le, max_eq_right gap.le, max_eq_right (show i ≤ j+1 by omega)]
        linarith [pow_nonneg ht0 (j+1)]

  let markedCount {m : ℕ} (b : Fin m → Bool) : ℕ := ∑ i, if b i then 1 else 0

  have two_tail_lower {p t : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
      (ht : 1/3 ≤ t) (ht' : t ≤ 1/2) (hrel : (1-p)*t=p)
      (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (b : Fin m → Bool)
      (u v : ℝ) (i j : ℕ) (hs : u+v ≤ ∑ k, if b k then w k else 0) :
      (1-p)^(markedCount b) * pairCost t i j ≤ t^i*tailAt p w u + t^j*tailAt p w v := by
    have P : 0 ≤ p := by linarith
    have Q : 0 ≤ 1-p := by linarith
    have T : 0 ≤ t := by linarith
    induction m generalizing u v i j with
    | zero =>
      simp only [markedCount, Finset.univ_eq_empty, Finset.sum_empty, pow_zero, one_mul] at hs ⊢
      by_cases U : u ≤ 0
      · rw [tailAt_full w hw p U, mul_one]
        exact (pairCost_le_left T ht' i j).trans (le_add_of_nonneg_right
          (mul_nonneg (pow_nonneg T _) (tailAt_nonneg w P (by linarith) v)))
      · rw [tailAt_full w hw p (show v ≤ 0 by linarith), mul_one, pairCost_symm t i j]
        exact (pairCost_le_left T ht' j i).trans (le_add_of_nonneg_left
          (mul_nonneg (pow_nonneg T _) (tailAt_nonneg w P (by linarith) u)))
    | succ m ih =>
      let z (k : Fin m) := w k.succ
      let c (k : Fin m) := b k.succ
      have hz (k) : 0 ≤ z k := hw _
      rw [Fin.sum_univ_succ] at hs
      have hc : markedCount b = (if b 0 then 1 else 0)+markedCount c := by
        simp only [markedCount, Fin.sum_univ_succ, c]
      rw [hc, tailAt_split p w u, tailAt_split p w v]
      change _ ≤ t^i*((1-p)*tailAt p z u+p*tailAt p z (u-w 0)) +
        t^j*((1-p)*tailAt p z v+p*tailAt p z (v-w 0))
      cases h : b 0 with
      | false =>
        simp only [h, Bool.false_eq_true, if_false, zero_add] at hs ⊢
        have H := ih z hz c u v i j hs
        have A := tailAt_antitone z P (by linarith) (show u-w 0 ≤ u by linarith [hw 0])
        have B := tailAt_antitone z P (by linarith) (show v-w 0 ≤ v by linarith [hw 0])
        nlinarith only [H, mul_nonneg (mul_nonneg (pow_nonneg T i) P) (sub_nonneg.mpr A),
          mul_nonneg (mul_nonneg (pow_nonneg T j) P) (sub_nonneg.mpr B)]
      | true =>
        simp only [h, if_true] at hs ⊢
        have A := ih z hz c (u-w 0) v (i+1) j (by change _ ≤ ∑ k : Fin m, if b k.succ then w k.succ else 0; linarith)
        have B := ih z hz c u (v-w 0) i (j+1) (by change _ ≤ ∑ k : Fin m, if b k.succ then w k.succ else 0; linarith)
        have H := mul_le_mul_of_nonneg_left (pairCost_split ht i j) (pow_nonneg Q (markedCount c))
        rw [mul_add] at H
        have C := mul_le_mul_of_nonneg_left (H.trans (add_le_add A B)) Q
        rw [Nat.add_comm 1, pow_succ]
        simp only [pow_succ] at C
        linear_combination C + (t^i*tailAt p z (u-w 0)+t^j*tailAt p z (v-w 0))*hrel

  have half_total_tail {p : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
      (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (b : Fin m → Bool)
      (u : ℝ) (h : 2*u ≤ ∑ i, if b i then w i else 0) :
      p/(1-p) * (1-p)^(∑ i, if b i then 1 else 0 : ℕ) ≤
        average p (fun x => if u ≤ ∑ i, (if x i then w i else 0) then 1 else 0) := by
    let t := p/(1-p)
    have hq : 0 < 1-p := by linarith
    have ht : 1/3 ≤ t := (le_div_iff₀ hq).mpr (by linarith)
    have ht' : t ≤ 1/2 := (div_le_iff₀ hq).mpr (by linarith)
    have hrel : (1-p)*t=p := by dsimp [t]; field_simp
    have L := two_tail_lower hp hp' ht ht' hrel m w hw b u u 0 0 (by linarith)
    simp only [pairCost, if_true, Nat.zero_add, pow_one, pow_zero, one_mul] at L
    change t*(1-p)^(markedCount b) ≤ tailAt p w u
    linarith

  have one_marked_suffices {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
      (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (b : Fin m → Bool)
      (u : ℝ) (h : ∀ i, b i = true → u ≤ w i) :
      1-(1-p)^(markedCount b) ≤ tailAt p w u := by
    induction m with
    | zero =>
      simp only [markedCount, Finset.univ_eq_empty, Finset.sum_empty, pow_zero, sub_self]
      exact tailAt_nonneg w hp hp' u
    | succ m ih =>
      let z (k : Fin m) := w k.succ
      let c (k : Fin m) := b k.succ
      have hz (k) : 0 ≤ z k := hw _
      have ih' := ih z hz c (fun k => h k.succ)
      have A := mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr hp')
      have hc : markedCount b = (if b 0 then 1 else 0)+markedCount c := by
        simp only [markedCount, Fin.sum_univ_succ, c]
      rw [hc, tailAt_split]
      change _ ≤ (1-p)*tailAt p z u+p*tailAt p z (u-w 0)
      cases H : b 0 with
      | true =>
        simp only [if_true, Nat.add_comm 1, pow_succ]
        rw [tailAt_full z hz p (show u-w 0 ≤ 0 by linarith [h 0 H])]
        linarith
      | false =>
        simp only [Bool.false_eq_true, if_false, zero_add]
        have hh := tailAt_antitone z hp hp' (show u-w 0 ≤ u by linarith [hw 0])
        nlinarith only [ih', mul_nonneg hp (sub_nonneg.mpr hh)]

  have partners_of_total {m : ℕ} {p : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
      (a : ℝ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (b : Fin m → Bool)
      (partners : ∀ i, b i = true → p ≤ a+w i)
      (weight : 2*p ≤ ∑ i, if b i then w i else 0) :
      p ≤ probAboveMean (m+1) (Fin.cons a w) p := by
    have qpos : 0 < 1-p := by linarith
    have miss := one_marked_suffices (by linarith : 0 ≤ p) (by linarith : p ≤ 1) m w hw b (p-a)
      (fun i hi => by linarith [partners i hi])
    have win := half_total_tail hp hp' m w hw b p weight
    change p/(1-p)*(1-p)^(markedCount b) ≤ tailAt p w p at win
    have wcomp := mul_le_mul_of_nonneg_left win qpos.le
    rw [← mul_assoc, show (1-p)*(p/(1-p))=p by field_simp] at wcomp
    have mcomp := mul_le_mul_of_nonneg_left miss (show 0 ≤ p by linarith)
    have eq : probAboveMean (m+1) (Fin.cons a w) p = tailAt p (Fin.cons a w) p := by
      unfold probAboveMean tailAt average load
      apply Finset.sum_congr rfl
      intro x _
      simp [mul_ite]
    rw [eq, tailAt_split]
    simpa only [Fin.cons_zero, Fin.cons_succ] using
      (show p ≤ (1-p)*tailAt p w p + p*tailAt p w (p-a) by linarith)
  cases m with
  | zero => exact i.elim0
  | succ m =>
    rw [move_to_front w i p]
    let b (k : Fin m) := decide (p ≤ w i + w (i.succAbove k))
    apply partners_of_total hp hp' (w i) (fun k => w (i.succAbove k)) (fun k => hw _) b
    · intro k hk
      exact of_decide_eq_true hk
    · rw [Fin.sum_univ_succAbove _ i] at weight
      simpa [b, Fin.succAbove_ne] using weight

theorem of_critical_subsets :
    (∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
        1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
        (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
        (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
        (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
        s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) ↔
        (type_of% @OMA.S_arxiv_2606_30287.main) := by
  classical
  let average {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → ℝ) : ℝ :=
    ∑ x, (∏ i, if x i then p else 1-p) * f x

  have split_average {m : ℕ} (p : ℝ) (f : (Fin (m+1) → Bool) → ℝ) :
      average p f = (1-p) * average p (fun x => f (Fin.cons false x)) +
        p * average p (fun x => f (Fin.cons true x)) := by
    unfold average
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fintype.sum_bool, Finset.mul_sum, mul_assoc]
    simp only [Bool.false_eq_true, if_false, if_true]
    exact add_comm _ _

  have average_mono {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
      {f g : (Fin m → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : average p f ≤ average p g :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x)
      (Finset.prod_nonneg (fun i _ => by split <;> linarith))

  have average_const {m : ℕ} (p c : ℝ) :
      average p (fun _ : Fin m → Bool => c) = c := by
    unfold average
    rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then p else 1-p)]
    simp

  let eventProb {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → Bool) : ℝ :=
    average p (fun x => if f x then 1 else 0)

  have propagate {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1)
      {m : ℕ} (f : (Fin m → Bool) → Bool) (hf : Monotone f) (h : p ≤ eventProb p f) :
      q ≤ eventProb q f := increasing_event_bound hp hpq hq f hf h

  let load {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) := ∑ i, if x i then w i else 0

  have load_monotone {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
      Monotone (load w) := by
    intro x y h
    apply Finset.sum_le_sum
    intro i _
    have hi := h i
    cases hx : x i <;> cases hy : y i <;> simp_all
    exact False.elim ((by decide : ¬true ≤ false) hi)

  let tailAt {m : ℕ} (p : ℝ) (w : Fin m → ℝ) (u : ℝ) :=
    average p (fun x => if u ≤ load w x then 1 else 0)

  have target_tail {m : ℕ} (w : Fin m → ℝ) (p : ℝ) :
      probAboveMean m w p = tailAt p w p := by
    unfold probAboveMean tailAt average load
    apply Finset.sum_congr rfl
    intro x _
    simp [mul_ite]

  have selected_sum {m : ℕ} (w : Fin m → ℝ) (s : Finset (Fin m)) :
      load w (fun i => decide (i ∈ s)) = ∑ i ∈ s, w i := by
    simp only [load, decide_eq_true_eq, ← Finset.sum_filter]
    have h : univ.filter (fun i => i ∈ s) = s := by ext; simp
    rw [h]

  have exchange_event {m : ℕ} (w : Fin m → ℝ) (s : Finset (Fin m)) (x : Fin m → Bool) :
      ((∑ i ∈ s, if x i then 0 else w i) < ∑ i ∈ sᶜ, if x i then w i else 0) ↔
        (∑ i ∈ s, w i) < load w x := by
    have hs : (∑ i ∈ s, if x i then w i else 0) + (∑ i ∈ s, if x i then 0 else w i) = ∑ i ∈ s, w i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases x i <;> simp
    have ht := Finset.sum_add_sum_compl s (fun i => if x i then w i else (0:ℝ))
    unfold load
    constructor <;> intro h <;> linarith

  have continuous_event {m : ℕ} (f : (Fin m → Bool) → Bool) :
      Continuous (fun p : ℝ => eventProb p f) := by
    unfold eventProb average
    apply continuous_finsetSum
    intro x _
    apply Continuous.mul _ continuous_const
    apply continuous_finsetProd
    intro i _
    cases x i <;> simp <;> fun_prop

  have critical_subset_reduction :
      (∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
        ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
          1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
          (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
          (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
          (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
          s ≤ eventProb s (fun x => decide
            ((∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0))) ↔
          (type_of% @OMA.S_arxiv_2606_30287.main) := by
    classical
    constructor
    · intro critical
      apply four_class_reduction.mp
      intro p hp hthird m w hm hw ht packed
      let losses := univ.filter (fun v : Fin m → Bool => load w v < p)
      have hloss : losses.Nonempty := by
        refine ⟨fun _ => false, mem_filter.mpr ⟨mem_univ _,?_⟩⟩
        simp [load]
        linarith
      obtain ⟨z, hz, maxz⟩ := Finset.exists_max_image losses (load w) hloss
      let s := load w z
      let S := univ.filter (fun i => z i = true)
      have hS : ∑ i ∈ S, w i = s := by simp [S, s, load, Finset.sum_filter]
      have sp : s < p := (Finset.mem_filter.mp hz).2
      have highest {x : Fin m → Bool} (hx : load w x < p) : load w x ≤ s :=
        maxz _ (Finset.mem_filter.mpr ⟨mem_univ _,hx⟩)
      have same (x : Fin m → Bool) : s < load w x ↔ p ≤ load w x := by
        constructor
        · intro h
          exact le_of_not_gt (fun hn => (highest hn).not_gt h)
        · exact fun h => sp.trans_le h
      let f (x : Fin m → Bool) := decide (s < load w x)
      have hf : Monotone f := by
        intro x y h
        by_cases a : s < load w x
        · simp [f, a, a.trans_le (load_monotone w (fun i => (hw i).le) h)]
        · simp [f, a]
      have eq : probAboveMean m w p = eventProb p f := by
        rw [target_tail]
        unfold tailAt eventProb
        apply congrArg (average p)
        funext x
        simp only [f, decide_eq_true_eq, same]
      rw [eq]
      by_cases lo : s ≤ 1/4
      · apply propagate (by norm_num : (0:ℝ) < 1/4) hp.le (by linarith) f hf
        obtain ⟨ε,hε,B⟩ := reciprocal_right_band (n := 4) (by decide) m
        have h := B (1/4) (by norm_num) (by norm_num; linarith) w (fun i => (hw i).le) ht
        apply h.trans
        apply average_mono (by norm_num) (by norm_num)
        intro x
        change (if 1/4 < load w x then (1:ℝ) else 0) ≤ (if f x then 1 else 0)
        by_cases hx : 1/4 < load w x
        · simp only [f, hx, lo.trans_lt hx, decide_true, if_true, le_refl]
        · simp only [if_neg hx]; split <;> norm_num
      by_cases heavy : ∃ i, s ≤ w i
      · obtain ⟨i,hi⟩ := heavy
        rw [← eq]
        by_cases solo : p ≤ w i
        · exact of_large_weight w p (by linarith) (by linarith) (fun k => (hw k).le) i solo
        apply of_partner_weight w (fun k => (hw k).le) i hp.le hthird.le
        have wins (j) (hj : j ≠ i) : p ≤ w i+w j := by
          let U : Finset (Fin m) := {i,j}
          have hU : load w (fun l => decide (l ∈ U)) = w i+w j := by
            rw [selected_sum]; simp [U, Ne.symm hj]
          rw [← hU]
          apply (same _).mp
          rw [hU]; linarith [hw j]
        have weight : (∑ j, if j ≠ i ∧ p ≤ w i+w j then w j else 0)+w i = 1 := by
          have onlyI : (∑ j, if j=i then w j else 0) = w i := by simp
          rw [← ht, ← onlyI, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j=i <;> simp [hj, wins]
        linarith
      push Not at heavy
      by_cases near : 3*p ≤ ((3:ℝ)^m+1)*p^m
      · rw [← eq]
        exact near_one_third w (by linarith) hthird.le (fun k => (hw k).le) ht near
      have s0 : 0 < s := by linarith
      have far : ((3:ℝ)^m+1)*s^m < 3*s := by
        obtain ⟨k,hk⟩ : ∃ k, m=k+1 := ⟨m-1, by omega⟩
        rw [hk, pow_succ p, ← mul_assoc, not_le] at near
        have E := lt_of_mul_lt_mul_right near (by linarith : 0 ≤ p)
        rw [hk, pow_succ s, ← mul_assoc]
        apply mul_lt_mul_of_pos_right _ s0
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s0.le sp.le k) (by positivity)).trans_lt E
      by_cases high : ∃ i, 2*s < ∑ j, if j ≠ i ∧ s < w i+w j then w j else 0
      · obtain ⟨i,hi⟩ := high
        let M := ∑ j, if j ≠ i ∧ s < w i+w j then w j else 0
        let r := min p ((2*s+M)/4)
        have sr : s < r := lt_min sp (by change s < (2*s+M)/4; change 2*s < M at hi; linarith)
        have rp : r ≤ p := min_le_left _ _
        have cap : 2*r ≤ M := by
          have h : r ≤ (2*s+M)/4 := min_le_right _ _
          change 2*s < M at hi
          linarith
        have sameR (x : Fin m → Bool) : s < load w x ↔ r ≤ load w x :=
          ⟨fun h => rp.trans ((same x).mp h), fun h => sr.trans_le h⟩
        have pairEq (j : Fin m) (hj : j ≠ i) : s < w i+w j ↔ r ≤ w i+w j := by
          have e := sameR (fun l => decide (l ∈ ({i,j} : Finset (Fin m))))
          simpa only [selected_sum, Finset.sum_pair (Ne.symm hj)] using e
        have mass : (∑ j, if j ≠ i ∧ r ≤ w i+w j then w j else 0) = M := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j=i
          · simp [hj]
          · simp [hj, pairEq j hj]
        have lower := of_partner_weight w (fun k => (hw k).le) i
          (show 1/4 ≤ r by linarith) (rp.trans hthird.le) (cap.trans_eq mass.symm)
        apply propagate (s0.trans sr) rp (by linarith) f hf
        rw [target_tail] at lower
        apply lower.trans_eq
        unfold tailAt eventProb
        apply congrArg (average r)
        funext x
        simp only [f, decide_eq_true_eq, sameR]
      push Not at high
      by_cases exceptional : ∃ i, (1-s)*(∑ j, if j=i then 0 else (w j)^2) ≤ (1-2*s)^3*(w i)^2
      · obtain ⟨i,hi⟩ := exceptional
        have tilted := strict_of_coordinate w i s s0 (sp.le.trans hthird.le) hw ht hi
        apply propagate s0 sp.le (by linarith) f hf
        simpa only [eventProb, average, f, load, decide_eq_true_eq,
          mul_ite, mul_one, mul_zero] using tilted
      push Not at exceptional
      apply propagate (by linarith : 0 < s) sp.le (by linarith) f hf
      have packS : ∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s := by
        obtain ⟨y,hy⟩ := packed
        refine ⟨y, fun c => ?_⟩
        have e : load w (fun i => decide (y i=c)) = ∑ i, if y i=c then w i else 0 := by simp [load]
        rw [← e]
        exact highest (by rw [e]; exact hy c)
      have hc := critical m w hm hw ht S
      dsimp only at hc
      rw [hS] at hc
      have he (x : Fin m → Bool) := exchange_event w S x
      simp only [hS] at he
      simpa only [he, f] using hc (lt_of_not_ge lo) (sp.trans hthird) far heavy exceptional high packS
    · intro full m w hm hw ht S
      dsimp only
      let s := ∑ i ∈ S, w i
      intro lo hi _ _ _ _ _
      let f (x : Fin m → Bool) := decide ((∑ i ∈ S, if x i then 0 else w i) <
        ∑ i ∈ Sᶜ, if x i then w i else 0)
      change s ≤ eventProb s f
      have closed : IsClosed {r : ℝ | r ≤ eventProb r f} := isClosed_le continuous_id (continuous_event f)
      have incl : Set.Ioc s (1/3 : ℝ) ⊆ {r : ℝ | r ≤ eventProb r f} := by
        intro r hr
        obtain ⟨sr, hr'⟩ := hr
        have h := full r (by dsimp [s] at sr; linarith) hr' m w hm hw ht
        rw [target_tail] at h
        apply h.trans
        apply average_mono (by dsimp [s] at sr; linarith) (by linarith)
        intro x
        have E := exchange_event w S x
        change _ ↔ s < load w x at E
        by_cases h' : r ≤ load w x
        · simp [f, h', E, sr.trans_le h']
        · simp [f, h']; split <;> norm_num
      apply closed.closure_subset_iff.mpr incl
      rw [closure_Ioc (show s ≠ 1/3 from ne_of_lt hi)]
      exact ⟨le_rfl, le_of_lt hi⟩
  simpa only [eventProb, average, decide_eq_true_eq] using critical_subset_reduction

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2606_30287.main := by
  intro pairs larger
  apply of_critical_subsets.mp
  intro m w hm hw ht S
  dsimp only
  intro lo hi far light spread partners packed
  have size : 2 ≤ S.card := by
    by_contra! h
    rcases (show S.card = 0 ∨ S.card = 1 by omega) with zero | one
    · have hS := Finset.card_eq_zero.mp zero
      norm_num [hS] at lo
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp one
      simpa using light i
  by_cases two : S.card = 2
  · exact pairs m w hm hw ht S lo hi far light spread partners packed two
  · exact larger m w hm hw ht S lo hi far light spread partners packed (by omega)

end OMA.R_arxiv_2606_30287_R2
