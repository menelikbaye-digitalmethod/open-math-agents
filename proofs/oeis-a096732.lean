import OMAStatements.S_oeis_a096732

-- OEIS A096732, conjectured by Vaclav Kotesovec. Numerical evidence against the limit was independently recorded by ComblocMarket.

section
namespace OMA.T70Sol

open Finset Matrix PowerSeries
open scoped BigOperators PowerSeries

lemma coeff_pow_before_degree {g : ℂ⟦X⟧} (h0 : constantCoeff g=0)
    {i j : ℕ} (h : i<j) : coeff i (g^j)=0 := by
  obtain ⟨q,rfl⟩ := X_dvd_iff.mpr h0
  simp [mul_pow,coeff_X_pow_mul',h.not_ge]

lemma coeff_pow_at_degree {g : ℂ⟦X⟧} (h0 : constantCoeff g=0)
    (h1 : coeff 1 g=1) (j : ℕ) : coeff j (g^j)=1 := by
  obtain ⟨q,rfl⟩ := X_dvd_iff.mpr h0
  have hq : constantCoeff q=1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_succ_X_mul 0 q]
    exact h1
  simp [mul_pow,coeff_X_pow_mul',coeff_zero_eq_constantCoeff_apply,hq]

lemma positive_coeff_subst {g : ℂ⟦X⟧} (h0 : constantCoeff g=0)
    (F : ℂ⟦X⟧) {n : ℕ} (i : Fin n) :
    coeff (i.val+1) (F.subst g) =
      ∑ j : Fin n, coeff (j.val+1) F * coeff (i.val+1) (g^(j.val+1)) := by
  classical
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' h0)]
  let S := (univ : Finset (Fin n)).image (fun j => j.val+1)
  rw [finsum_eq_sum_of_support_subset (s:=S) _ ?_]
  · dsimp only [S]
    rw [sum_image]
    · simp [smul_eq_mul]
    · intro a _ b _ h
      apply Fin.ext
      change a.val+1=b.val+1 at h
      exact Nat.add_right_cancel h
  · intro j hj
    by_contra hn
    have hv : j=0 ∨ n<j := by
      by_contra! hx
      apply hn
      have hi : j-1<n := by omega
      exact mem_image.mpr ⟨⟨j-1,hi⟩, mem_univ _, by simp; omega⟩
    rcases hv with rfl | h
    · simp [Function.mem_support] at hj
    · have h' : i.val+1<j := by omega
      simp [Function.mem_support, coeff_pow_before_degree h0 h'] at hj

lemma separate_substitution_matrix {g : ℂ⟦X⟧} (h0 : constantCoeff g=0)
    (h1 : coeff 1 g=1) (a : ℕ → ℕ → ℂ) (n : ℕ) :
    let L : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j => coeff (i.val+1) (g^(j.val+1))
    let N : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => a (i.val+1) (j.val+1)
    let F (j : ℕ) : ℂ⟦X⟧ := mk (fun i => a i j)
    let H (i : ℕ) : ℂ⟦X⟧ := mk (fun j => coeff i ((F j).subst g))
    let B : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j => coeff (j.val+1) ((H (i.val+1)).subst g)
    L.IsLowerTriangular ∧ (∀ i, L i i=1) ∧ B=L*N*L.transpose := by
  dsimp
  constructor
  · intro i j hij
    apply coeff_pow_before_degree h0
    exact Nat.add_lt_add_right (show i.val<j.val from hij) 1
  constructor
  · intro i
    exact coeff_pow_at_degree h0 h1 _
  · ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [positive_coeff_subst h0 _ j]
    apply Finset.sum_congr rfl
    intro k _
    simp only [coeff_mk]
    congr 1
    rw [positive_coeff_subst h0 _ i]
    apply Finset.sum_congr rfl
    intro l _
    simp [coeff_mk,mul_comm]

end OMA.T70Sol
end

section
open Set Metric Filter
namespace OMA.T70TerraCauchy

noncomputable def mixedCoeff (F : ℂ → ℂ → ℂ) (i j : ℕ) : ℂ :=
  iteratedDeriv i (fun z => iteratedDeriv j (F z) 0) 0 / ((i.factorial * j.factorial : ℕ) : ℂ)

lemma mixedCoeff_bound (F : ℂ → ℂ → ℂ) (r C : ℝ) (hr : 0 < r) (hC : 0 ≤ C)
    (hvertical : ∀ z ∈ sphere (0:ℂ) r, DiffContOnCl ℂ (F z) (ball 0 r))
    (hrow : ∀ j : ℕ, DiffContOnCl ℂ (fun z => iteratedDeriv j (F z) 0) (ball 0 r))
    (hbound : ∀ z ∈ sphere (0:ℂ) r, ∀ w ∈ sphere (0:ℂ) r, ‖F z w‖ ≤ C)
    (i j : ℕ) : ‖mixedCoeff F i j‖ ≤ C / r^(i+j) := by
  have hcol : ∀ z ∈ sphere (0:ℂ) r, ‖iteratedDeriv j (F z) 0‖ ≤ j.factorial * C / r^j := by
    intro z hz
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr (hvertical z hz) (hbound z hz)
  have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i hr (hrow j) hcol
  have hf : (0:ℝ) < (i.factorial:ℝ) * (j.factorial:ℝ) := by positivity
  have hrpow : 0 < r^(i+j) := pow_pos hr _
  have hi : (0:ℝ) < r^i := pow_pos hr _
  have hj : (0:ℝ) < r^j := pow_pos hr _
  unfold mixedCoeff
  simp only [norm_div, Nat.cast_mul, Complex.norm_mul, Complex.norm_natCast]
  apply (div_le_iff₀ hf).2
  have heq : (i.factorial:ℝ) * ((j.factorial:ℝ) * C / r^j) / r^i =
      C / r^(i+j) * ((i.factorial:ℝ) * (j.factorial:ℝ)) := by
    rw [pow_add]
    ring
  exact hh.trans_eq heq

lemma analytic_outer_diffCont_inner (f : ℂ → ℂ) (r R : ℝ)
    (hr : 0 < r) (hrr : r < R) (hf : AnalyticOnNhd ℂ f (ball 0 R)) :
    DiffContOnCl ℂ f (ball 0 r) := by
  apply DifferentiableOn.diffContOnCl
  apply hf.differentiableOn.mono
  exact closure_minimal ball_subset_closedBall isClosed_closedBall |>.trans (closedBall_subset_ball hrr)

lemma scalar_series_coeff (f : ℂ → ℂ) (a : ℕ → ℂ)
    (h : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0) (n : ℕ) :
    a n = iteratedDeriv n f 0 / (n.factorial : ℂ) := by
  have heq := h.eq_formalMultilinearSeries h.analyticAt.hasFPowerSeriesAt
  have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) heq
  simpa using hc

lemma mixedCoeff_eq_series (F : ℂ → ℂ → ℂ) (B : ℕ → ℂ → ℂ) (b : ℕ → ℕ → ℂ)
    (hinner : ∀ᶠ z in nhds (0:ℂ), ∀ j : ℕ,
      HasFPowerSeriesAt (F z) (FormalMultilinearSeries.ofScalars ℂ (fun j => B j z)) 0)
    (houter : ∀ j : ℕ,
      HasFPowerSeriesAt (B j) (FormalMultilinearSeries.ofScalars ℂ (fun i => b i j)) 0)
    (i j : ℕ) : mixedCoeff F i j = b i j := by
  have hevent : (fun z => iteratedDeriv j (F z) 0) =ᶠ[nhds 0]
      (fun z => (j.factorial:ℂ)*B j z) := by
    filter_upwards [hinner] with z hz
    have h := scalar_series_coeff (F z) (fun j => B j z) (hz j) j
    have hfac : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    apply (eq_div_iff hfac).mp at h
    simpa [mul_comm] using h.symm
  have ho := scalar_series_coeff (B j) (fun i => b i j) (houter j) i
  have hder := hevent.iteratedDeriv_eq i
  unfold mixedCoeff
  rw [hder, iteratedDeriv_const_mul_field]
  simp only [Nat.cast_mul]
  have hi : (i.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hj : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  rw [ho]
  field_simp

lemma coeff_bound_of_outer_series
    (F : ℂ → ℂ → ℂ) (B : ℕ → ℂ → ℂ) (b : ℕ → ℕ → ℂ)
    (r R C : ℝ) (hr : 0 < r) (hrr : r < R) (hC : 0 ≤ C)
    (hvertical : ∀ z ∈ ball (0:ℂ) R, AnalyticOnNhd ℂ (F z) (ball 0 R))
    (hinner : ∀ z ∈ ball (0:ℂ) R,
      HasFPowerSeriesAt (F z) (FormalMultilinearSeries.ofScalars ℂ (fun j => B j z)) 0)
    (hBanalytic : ∀ j, AnalyticOnNhd ℂ (B j) (ball 0 R))
    (hBseries : ∀ j, HasFPowerSeriesAt (B j) (FormalMultilinearSeries.ofScalars ℂ (fun i => b i j)) 0)
    (hbound : ∀ z ∈ sphere (0:ℂ) r, ∀ w ∈ sphere (0:ℂ) r, ‖F z w‖ ≤ C)
    (i j : ℕ) : ‖b i j‖ ≤ C / r^(i+j) := by
  have hR : 0 < R := lt_trans hr hrr
  have hsphere : sphere (0:ℂ) r ⊆ ball 0 R := (sphere_subset_closedBall).trans (closedBall_subset_ball hrr)
  have hevent : ∀ᶠ z in nhds (0:ℂ), ∀ j : ℕ,
      HasFPowerSeriesAt (F z) (FormalMultilinearSeries.ofScalars ℂ (fun j => B j z)) 0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with z hz j
    exact hinner z hz
  have hcoeff := mixedCoeff_eq_series F B b hevent hBseries i j
  rw [← hcoeff]
  apply mixedCoeff_bound F r C hr hC
  · intro z hz
    exact analytic_outer_diffCont_inner (F z) r R hr hrr (hvertical z (hsphere hz))
  · intro k
    apply analytic_outer_diffCont_inner _ r R hr hrr
    intro z hz
    have hmult : AnalyticAt ℂ (fun z => (k.factorial:ℂ)*B k z) z := by
      exact analyticAt_const.mul (hBanalytic k z hz)
    apply hmult.congr
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hh := scalar_series_coeff (F w) (fun j => B j w) (hinner w hw) k
    have hn : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    apply (eq_div_iff hn).mp at hh
    simpa [mul_comm] using hh
  · exact hbound
end OMA.T70TerraCauchy
end

section
namespace OMA.A096732Double
open PowerSeries Finset Filter Topology
open scoped PowerSeries
noncomputable def J (f : ℂ → ℂ) (i : ℕ) := iteratedDeriv i f 0 / (i.factorial:ℂ)
lemma J_germ {f h : ℂ → ℂ} (eqn : f =ᶠ[𝓝 0] h) (i : ℕ) : J f i = J h i := by
  exact congrArg (fun t : ℂ => t/(i.factorial:ℂ)) (eqn.iteratedDeriv i).eq_of_nhds

lemma mixed_as_J (F : ℂ → ℂ → ℂ) (i j : ℕ) :
    OMA.T70TerraCauchy.mixedCoeff F i j = J (fun x => J (F x) j) i := by
  simp only [OMA.T70TerraCauchy.mixedCoeff,J,div_eq_mul_inv]
  rw [show (fun x : ℂ => iteratedDeriv j (F x) 0 * (j.factorial:ℂ)⁻¹) =
      (fun x => (j.factorial:ℂ)⁻¹ * iteratedDeriv j (F x) 0) by funext x; ring]
  rw [iteratedDeriv_const_mul_field]
  simp; ring

lemma J_sum {α : Type*} [Fintype α] (f : α → ℂ → ℂ) (v : α → ℂ)
    (hf : ∀ a, AnalyticAt ℂ (f a) 0) (i : ℕ) :
    J (fun x => ∑ k, f k x*v k) i = ∑ k, J (f k) i*v k := by
  rw [J,iteratedDeriv_fun_sum]
  · rw [Finset.sum_div]
    apply sum_congr rfl
    intro k _
    rw [show (fun x => f k x*v k)=(fun x => v k*f k x) by funext x; ring]
    rw [iteratedDeriv_const_mul_field]
    simp [J];ring
  · intro k _
    exact ((hf k).mul analyticAt_const).contDiffAt

lemma double_substitution (F : ℂ → ℂ → ℂ) (g : ℂ → ℂ) (U : ℂ⟦X⟧)
    (u0 : constantCoeff U=0) (g0 : g 0=0) (ag : AnalyticAt ℂ g 0)
    (hvertical : ∀ᶠ x in 𝓝 (0:ℂ), AnalyticAt ℂ (F (g x)) 0)
    (hrow : ∀ k, AnalyticAt ℂ (fun z => J (F z) k) 0)
    (hcomp : ∀ f : ℂ → ℂ, AnalyticAt ℂ f 0 → ∀ n,
      J (fun x => f (g x)) n = coeff n ((mk (J f)).subst U)) (i j : ℕ) :
    let N := fun l k => J (fun z => J (F z) k) l
    let H := mk fun k => coeff i ((mk fun l => N l k).subst U)
    OMA.T70TerraCauchy.mixedCoeff (fun x y => F (g x) (g y)) i (j+1) =
      coeff (j+1) (H.subst U) := by
  classical
  dsimp only
  let last : Fin (j+1) := ⟨j,by omega⟩
  let f := fun (k : Fin (j+1)) (x : ℂ) => J (F (g x)) (k.val+1)
  let v := fun (k : Fin (j+1)) => coeff (j+1) (U^(k.val+1))
  have heq : (fun x => J (fun y => F (g x) (g y)) (j+1)) =ᶠ[𝓝 0]
      fun x => ∑ k, f k x*v k := by
    filter_upwards [hvertical] with x h
    rw [hcomp (F (g x)) h]
    have e := OMA.T70Sol.positive_coeff_subst u0 (mk (J (F (g x)))) last
    simpa only [coeff_mk,last,f,v] using e
  have ha (k : Fin (j+1)) : AnalyticAt ℂ (f k) 0 := by
    apply (show AnalyticAt ℂ (fun z => J (F z) (k.val+1)) (g 0) from by rw [g0]; exact hrow _).comp ag
  rw [mixed_as_J,J_germ heq,J_sum f v ha]
  have e := OMA.T70Sol.positive_coeff_subst u0 (mk fun k => coeff i
    ((mk (fun l => J (fun z => J (F z) k) l)).subst U)) last
  rw [show coeff (j+1) ((mk fun k => coeff i ((mk (fun l => J (fun z => J (F z) k) l)).subst U)).subst U) = _ from e]
  apply sum_congr rfl
  intro k _
  simp only [f,v,last,coeff_mk]
  rw [hcomp (fun z => J (F z) (k.val+1)) (hrow _)]
end OMA.A096732Double
end

section
namespace OMA.A096732Domain
open Set Real Topology

noncomputable def phase (x : ℝ) := x+sin x
lemma strict_phase : StrictMono phase := by
  intro a b hab
  have hp : 0 < (b-a)/2 := by linarith
  have hs := abs_sin_lt_abs hp.ne'
  rw [abs_of_pos hp] at hs
  have h₁ : |sin b - sin a| < b-a := by
    rw [sin_sub_sin, abs_mul, abs_mul]
    calc
      _ ≤ 2*|sin ((b-a)/2)| := by
        rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        nlinarith [mul_le_mul_of_nonneg_right (abs_cos_le_one ((b+a)/2)) (abs_nonneg (sin ((b-a)/2)))]
      _ < _ := by linarith
  have h₂ := neg_abs_le (sin b-sin a)
  unfold phase
  linarith

lemma onto_phase : Function.Surjective phase := by
  intro x
  have hc : Continuous phase := continuous_id.add continuous_sin
  obtain ⟨y,_,hy⟩ := intermediate_value_Icc (a:=x-2) (b:=x+2) (by linarith) hc.continuousOn
    (show x ∈ Icc (phase (x-2)) (phase (x+2)) by
      constructor <;> unfold phase <;> linarith [sin_le_one (x-2),neg_one_le_sin (x+2)])
  exact ⟨y,hy⟩

noncomputable def P : ℝ ≃o ℝ := strict_phase.orderIsoOfSurjective phase onto_phase
noncomputable def radius (z : ℂ) := exp (-cos (P.symm (arccos (z.re/‖z‖))))
def Domain : Set ℂ := {z | ‖z‖ < radius z}

lemma radius_pos (z : ℂ) : 0 < radius z := exp_pos _
lemma zero_mem : (0:ℂ) ∈ Domain := by simpa [Domain] using radius_pos 0
lemma radius_low (z : ℂ) : exp (-1) ≤ radius z := by
  exact exp_le_exp.mpr (neg_le_neg (cos_le_one _))
lemma radius_high (z : ℂ) : radius z ≤ exp 1 := by
  apply exp_le_exp.mpr; linarith [neg_one_le_cos (P.symm (arccos (z.re/‖z‖)))]
lemma radius_cont {z : ℂ} (hz : z ≠ 0) : ContinuousAt radius z := by
  unfold radius
  exact Real.continuous_exp.continuousAt.comp ((Real.continuous_cos.continuousAt.comp
    (P.symm.continuous.continuousAt.comp (Real.continuous_arccos.continuousAt.comp
      (Complex.continuous_re.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hz))))).neg)

lemma domain_open : IsOpen Domain := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  by_cases h : z=0
  · subst z
    apply Filter.mem_of_superset (Metric.ball_mem_nhds _ (exp_pos (-1)))
    intro w hw
    exact (by simpa [Metric.mem_ball,dist_zero_right] using hw : ‖w‖ < exp (-1)).trans_le (radius_low w)
  · exact (continuous_norm.continuousAt.eventually_lt (radius_cont h) hz)

lemma domain_compact : IsCompact (closure Domain) := by
  apply (isCompact_closedBall (0:ℂ) (exp 1)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  simpa [Metric.mem_closedBall,dist_zero_right] using (show ‖z‖ ≤ exp 1 from (le_of_lt hz).trans (radius_high z))
end OMA.A096732Domain
end

section
namespace OMA.A096732Domain
open Set Real Topology
lemma radius_smul (z : ℂ) {a : ℝ} (ha : 0<a) : radius (a • z) = radius z := by
  simp [radius, Complex.real_smul, norm_mul, abs_of_pos ha, mul_div_mul_left _ _ ha.ne']

lemma domain_star : StarConvex ℝ 0 Domain := by
  apply starConvex_zero_iff.mpr
  intro z hz a ha hh
  rcases ha.eq_or_lt with rfl|ha
  · simpa using zero_mem
  · change ‖a • z‖ < radius (a • z)
    rw [radius_smul z ha,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans_lt hz

lemma domain_connected : IsPreconnected Domain := (domain_star.isPathConnected zero_mem).isConnected.isPreconnected

lemma le_radius_on_closure {z : ℂ} (hz : z ∈ closure Domain) : ‖z‖ ≤ radius z := by
  by_cases z0 : z=0
  · subst z; exact le_of_lt zero_mem
  · by_contra! hn
    have ev := (radius_cont z0).eventually_lt continuous_norm.continuousAt hn
    obtain ⟨w,hw,hh⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually ev).exists
    exact (not_lt_of_ge hh.le) hw

lemma radius_boundary {z : ℂ} (hz : z ∈ closure Domain) (hd : z ∉ Domain) :
    ‖z‖ = radius z := le_antisymm (le_radius_on_closure hz) (le_of_not_gt hd)

lemma P_zero : P 0=0 := by change 0+sin 0=0; simp
lemma P_pi : P π=π := by change π+sin π=π; simp
lemma P_neg (t : ℝ) : P (-t) = -P t := by change -t + sin (-t) = -(t+sin t); simp; ring
lemma radius_arg {z : ℂ} (h : z ≠ 0) : radius z = exp (-cos (P.symm |z.arg|)) := by
  have hm := z.arg_mem_Ioc
  have ha : |z.arg| ≤ π := abs_le.mpr ⟨hm.1.le,hm.2⟩
  have eqn := Real.arccos_cos (abs_nonneg z.arg) ha
  simpa [radius, Real.cos_abs,Complex.cos_arg h] using congrArg (fun t : ℝ => exp (-cos (P.symm t))) eqn

lemma pole_avoided {u : ℂ} (hu : u ∈ closure Domain) : 1-(2/5:ℂ)*u ≠ 0 := by
  intro h
  have eqn : u=(5/2:ℂ) := by linear_combination -(5/2:ℂ)*h
  subst u
  have ne : (5/2:ℂ) ≠ 0 := by norm_num
  have hl := le_radius_on_closure hu
  rw [radius_arg ne] at hl
  have pp : P.symm 0 = 0 := P.symm_apply_eq.mpr P_zero.symm
  have ap : Complex.arg (5/2:ℂ)=0 := by
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
      (Complex.arg_ofReal_of_nonneg (show (0:ℝ) ≤ 5/2 by norm_num))
  norm_num [ap,pp] at hl
  have he : Real.exp (-1) ≤ 1 := by simp
  linarith
end OMA.A096732Domain
end

section
namespace OMA.A096732Interval

structure Box where
  lo : ℤ
  hi : ℤ
deriving DecidableEq, Repr

def Q : ℤ := 17592186044416
def boxRat (a b : ℤ) : Box := ⟨(a*Q)/b, -((-a*Q)/b)⟩
def add (a b : Box) : Box := ⟨a.lo+b.lo, a.hi+b.hi⟩
def neg (a : Box) : Box := ⟨-a.hi,-a.lo⟩
def sub (a b : Box) : Box := add a (neg b)
def mul (a b : Box) : Box :=
  let l := min (min (a.lo*b.lo) (a.hi*b.lo)) (min (a.lo*b.hi) (a.hi*b.hi))
  let h := max (max (a.lo*b.lo) (a.hi*b.lo)) (max (a.lo*b.hi) (a.hi*b.hi))
  ⟨l/Q,-((-h)/Q)⟩
def inv (a : Box) : Box := ⟨(Q*Q)/a.hi,-((-(Q*Q))/a.lo)⟩

def quotBox (a b : Box) := mul a (inv b)
def widen (a : Box) : Box := add a ⟨-2,2⟩
def clamp01 (a : Box) : Box := ⟨max 0 a.lo,min Q a.hi⟩
def horner (cs : List Box) (x : Box) : Box :=
  cs.foldr (fun c y => add c (mul x y)) (boxRat 0 1)
def sgn (j : ℕ) : ℤ := (-1)^j
def ce : List Box := (List.range 17).map fun j => boxRat 1 j.factorial
def cc : List Box := (List.range 9).map fun j => boxRat (sgn j) (2*j).factorial
def cs : List Box := (List.range 9).map fun j => boxRat (sgn j) (2*j+1).factorial
def one := boxRat 1 1
def two := boxRat 2 1
def three := boxRat 3 1
def four := boxRat 4 1
def c := boxRat 2 5
def qa := boxRat 27 64
def qb := boxRat (-3) 16
def qd := boxRat 5 128
def sqn (x : Box) : ℕ → Box
  | 0 => x
  | n+1 => let t := sqn x n; mul t t

structure Trace where
  s : Box
  e : Box
  u : Box
  norm : Box
  den : Box
  p : Box
  q : Box
  re : Box
  base : Box
  final : Box

def traceBox (x : Box) : Trace :=
  let s := clamp01 (sub one (mul x x))
  let e := widen (horner ce (neg x))
  let u := mul e (sub (mul x (widen (horner cc s))) (mul s (widen (horner cs s))))
  let norm := mul e e
  let den := add (sub one (mul (mul two c) u)) (mul (mul c c) norm)
  let p := quotBox (sub u (mul c norm)) den
  let q := quotBox norm den
  let t := sub (mul (mul two p) p) q
  let r := sub (mul (mul (mul four p) p) p) (mul (mul three p) q)
  let re := add (add (mul qa p) (mul qb t)) (mul qd r)
  let base := add one (mul (mul two re) (boxRat 1 65536))
  ⟨s,e,u,norm,den,p,q,re,base,mul q (sqn base 16)⟩

def passed (x : Box) : Bool :=
  let tr := traceBox x
  decide (0 < tr.den.lo ∧ 0 ≤ tr.base.lo ∧ Q*1001^2 < tr.final.lo*2000^2)

def treeWith (ok : Box → Bool) (depth : ℕ) (x : Box) : Bool :=
  if ok x then true else
  match depth with
  | 0 => false
  | d+1 => let m := (x.lo+x.hi)/2
           treeWith ok d ⟨x.lo,m⟩ && treeWith ok d ⟨m,x.hi⟩

abbrev tree := treeWith passed

end OMA.A096732Interval
end

section
namespace OMA.A096732Interval
def Mem (b : Box) (x : ℝ) : Prop := b.lo ≤ x * Q ∧ x * Q ≤ b.hi
lemma q_pos : 0 < Q := by decide
lemma qr_pos : 0 < (Q : ℝ) := by exact_mod_cast q_pos

lemma lo_ediv (a b : ℤ) (h : 0 < b) : ((a/b : ℤ) : ℝ) ≤ (a : ℝ)/b := by
  apply (le_div_iff₀ (by exact_mod_cast h : (0:ℝ) < b)).2
  exact_mod_cast Int.ediv_mul_le a (ne_of_gt h)

lemma hi_ediv (a b : ℤ) (h : 0 < b) : (a : ℝ)/b ≤ -(((-a)/b : ℤ) : ℝ) := by
  have hl := lo_ediv (-a) b h
  push_cast at hl
  rw [neg_div] at hl
  linarith

lemma rat_mem (a b : ℤ) (h : 0 < b) : Mem (boxRat a b) ((a:ℝ)/b) := by
  have hl := lo_ediv (a*Q) b h
  have hh := hi_ediv (a*Q) b h
  simpa [Mem, boxRat, div_mul_eq_mul_div, neg_mul] using And.intro hl hh

lemma add_mem {a b : Box} {x y : ℝ} (ha : Mem a x) (hb : Mem b y) : Mem (add a b) (x+y) := by
  simpa [Mem,add,add_mul] using And.intro (add_le_add ha.1 hb.1) (add_le_add ha.2 hb.2)

lemma neg_mem {a : Box} {x : ℝ} (ha : Mem a x) : Mem (neg a) (-x) := by
  simpa [Mem,neg] using And.intro (neg_le_neg ha.2) (neg_le_neg ha.1)

lemma sub_mem {a b : Box} {x y : ℝ} (ha : Mem a x) (hb : Mem b y) : Mem (sub a b) (x-y) :=
  add_mem ha (neg_mem hb)

lemma lin_box {lo hi t z : ℝ} (hl : lo ≤ t) (hu : t ≤ hi) :
    min (lo*z) (hi*z) ≤ t*z ∧ t*z ≤ max (lo*z) (hi*z) := by
  rcases le_total 0 z with hp|hn
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl hp),
      (mul_le_mul_of_nonneg_right hu hp).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hu hn),
      (mul_le_mul_of_nonpos_right hl hn).trans (le_max_left _ _)⟩
lemma mul_mem {a b : Box} {x y : ℝ} (ha : Mem a x) (hb : Mem b y) : Mem (mul a b) (x*y) := by
  let L := min (min (a.lo*b.lo) (a.hi*b.lo)) (min (a.lo*b.hi) (a.hi*b.hi))
  let H := max (max (a.lo*b.lo) (a.hi*b.lo)) (max (a.lo*b.hi) (a.hi*b.hi))
  have c := lin_box hb.1 hb.2 (z := x*Q)
  have e := lin_box ha.1 ha.2 (z := (b.lo:ℝ))
  have f := lin_box ha.1 ha.2 (z := (b.hi:ℝ))
  have hL : (L : ℝ) ≤ y*Q*(x*Q) := by
    apply le_trans _ c.1
    simp only [L,Int.cast_min, Int.cast_mul]
    exact le_min ((min_le_left _ _).trans (by simpa [mul_comm] using e.1))
      ((min_le_right _ _).trans (by simpa [mul_comm] using f.1))
  have hH : y*Q*(x*Q) ≤ (H : ℝ) := by
    apply le_trans c.2
    simp only [H,Int.cast_max,Int.cast_mul]
    apply max_le
    · exact (show (b.lo:ℝ)*(x*Q) ≤ _ from by simpa [mul_comm] using e.2).trans (le_max_left _ _)
    · exact (show (b.hi:ℝ)*(x*Q) ≤ _ from by simpa [mul_comm] using f.2).trans (le_max_right _ _)
  change ((L/Q:ℤ):ℝ) ≤ x*y*Q ∧ x*y*Q ≤ ((-((-H)/Q):ℤ):ℝ)
  push_cast
  constructor
  · apply (lo_ediv L Q q_pos).trans
    apply (div_le_iff₀ qr_pos).2
    calc
      _ ≤ _ := hL
      _ = _ := by ring
  · apply le_trans _ (hi_ediv H Q q_pos)
    apply (le_div_iff₀ qr_pos).2
    calc
      _ = _ := by ring
      _ ≤ _ := hH

lemma inv_mem {a : Box} {x : ℝ} (ha : Mem a x) (h : 0 < a.lo) : Mem (inv a) x⁻¹ := by
  have hp : (0:ℝ) < a.lo := by exact_mod_cast h
  have hxq := hp.trans_le ha.1
  have hx : 0 < x := pos_of_mul_pos_left hxq qr_pos.le
  have hh := hxq.trans_le ha.2
  have hh' : 0 < a.hi := by exact_mod_cast hh
  constructor
  · apply (lo_ediv (Q*Q) a.hi hh').trans
    rw [Int.cast_mul, div_le_iff₀ hh, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hx]
    nlinarith [mul_le_mul_of_nonneg_right ha.2 qr_pos.le]
  · change x⁻¹ * Q ≤ ((-((- (Q*Q))/a.lo):ℤ):ℝ)
    push_cast
    apply le_trans _ (hi_ediv (Q*Q) a.lo h)
    rw [Int.cast_mul, le_div_iff₀ hp, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hx]
    nlinarith [mul_le_mul_of_nonneg_right ha.1 qr_pos.le]
end OMA.A096732Interval
end

section
namespace OMA.A096732Interval
lemma tree_covers (ok : Box → Bool) {P : ℝ → Prop} (h : ∀ b x, ok b = true → Mem b x → P x)
    (d : ℕ) (b : Box) (x : ℝ) (hb : treeWith ok d b=true) (hm : Mem b x) : P x := by
  induction d generalizing b with
  | zero =>
    by_cases hp : ok b = true
    · exact h b x hp hm
    · rw [treeWith, if_neg hp] at hb
      contradiction
  | succ d ih =>
    by_cases hp : ok b = true
    · exact h b x hp hm
    · rw [treeWith, if_neg hp] at hb
      have pair := Bool.and_eq_true_iff.mp hb
      let m := (b.lo+b.hi)/2
      rcases le_total (x*Q) (m:ℝ) with hl|hr
      · exact ih ⟨b.lo,m⟩ pair.1 ⟨hm.1,hl⟩
      · exact ih ⟨m,b.hi⟩ pair.2 ⟨hr,hm.2⟩
end OMA.A096732Interval
end

section
namespace OMA.A096732Taylor
open Finset

noncomputable def ep (x : ℝ) := ∑ j ∈ range 17, x^j / j.factorial
noncomputable def cp (s : ℝ) := ∑ j ∈ range 9, ((-1:ℝ)^j / (2*j).factorial)*s^j
noncomputable def sp (s : ℝ) := ∑ j ∈ range 9, ((-1:ℝ)^j / (2*j+1).factorial)*s^j

lemma ep_approx {x : ℝ} (hx : |x| ≤ 1) : |Real.exp x - ep x| ≤ 2/17592186044416 := by
  have h := Real.exp_bound hx (by decide : 0 < 17)
  have hh : |x|^17 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  unfold ep
  apply h.trans
  norm_num [Nat.factorial]
  nlinarith only [hh,abs_nonneg x, pow_nonneg (abs_nonneg x) 17]

lemma polynomial_split (y : ℝ) :
    ∑ k ∈ range 18, ((y:ℂ)*Complex.I)^k / k.factorial =
      (cp (y*y) : ℂ) + (y*sp (y*y) : ℝ)*Complex.I := by
  have h5 : Complex.I^5 = Complex.I := by rw [Complex.I_pow_eq_pow_mod]; norm_num
  have h6 : Complex.I^6 = -1 := by rw [Complex.I_pow_eq_pow_mod]; norm_num
  have h7 : Complex.I^7 = -Complex.I := by rw [Complex.I_pow_eq_pow_mod]; norm_num
  have h8 : Complex.I^8 = 1 := by rw [Complex.I_pow_eq_pow_mod]; norm_num
  have h9 : Complex.I^9 = Complex.I := by rw [Complex.I_pow_eq_pow_mod]; norm_num
  have h10 : Complex.I^10 = -1 := by rw [Complex.I_pow_eq_pow_mod]; norm_num
  have h11 : Complex.I^11 = -Complex.I := by rw [Complex.I_pow_eq_pow_mod]; norm_num
  have h12 : Complex.I^12 = 1 := by rw [Complex.I_pow_eq_pow_mod]; norm_num
  have h13 : Complex.I^13 = Complex.I := by rw [Complex.I_pow_eq_pow_mod]; norm_num
  have h14 : Complex.I^14 = -1 := by rw [Complex.I_pow_eq_pow_mod]; norm_num
  have h15 : Complex.I^15 = -Complex.I := by rw [Complex.I_pow_eq_pow_mod]; norm_num
  have h16 : Complex.I^16 = 1 := by rw [Complex.I_pow_eq_pow_mod]; norm_num
  have h17 : Complex.I^17 = Complex.I := by rw [Complex.I_pow_eq_pow_mod]; norm_num
  norm_num [cp,sp,sum_range_succ,Nat.factorial,mul_pow,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div]
  ring

lemma trig_approx {y : ℝ} (hy : |y| ≤ 1) :
    |Real.cos y-cp (y*y)| ≤ 2/17592186044416 ∧
    |Real.sinc y-sp (y*y)| ≤ 2/17592186044416 := by
  have hyc : ‖(y:ℂ)*Complex.I‖ ≤ 1 := by simpa using hy
  have h := Complex.exp_bound hyc (by decide : 0 < 18)
  rw [polynomial_split] at h
  have hq : ((18:ℕ).succ:ℝ) / ((18:ℕ).factorial*18) ≤ 2/17592186044416 := by norm_num [Nat.factorial]
  have hp : |y|^18 ≤ |y| := by
    calc
      _ = |y|^17*|y| := by ring
      _ ≤ 1*|y| := mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hy) (abs_nonneg _)
      _ = _ := one_mul _
  have hsmall : ‖Complex.exp ((y:ℂ)*Complex.I)-((cp (y*y):ℂ)+(y*sp (y*y):ℝ)*Complex.I)‖ ≤ |y| * (2/17592186044416) := by
    apply h.trans
    simp only [norm_mul, Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
    apply mul_le_mul hp _ (by positivity) (abs_nonneg _)
    exact_mod_cast hq
  have hre := (Complex.abs_re_le_norm _).trans hsmall
  have him := (Complex.abs_im_le_norm _).trans hsmall
  simp [Complex.exp_mul_I, Complex.add_re,Complex.add_im,Complex.mul_I_re,Complex.mul_I_im] at hre him
  constructor
  · exact hre.trans (by nlinarith)
  · by_cases hz : y=0
    · subst y
      norm_num [sp,sum_range_succ, Nat.factorial]
    · rw [Real.sinc_of_ne_zero hz]
      apply (mul_le_mul_iff_right₀ (abs_pos.mpr hz)).1
      rw [← abs_mul]
      have eqn : y*(Real.sin y/y - sp (y*y)) = Real.sin y - y*sp (y*y) := by field_simp
      rw [eqn]
      exact him
end OMA.A096732Taylor
end

section
namespace OMA.A096732Interval
open OMA.A096732Taylor Finset
noncomputable def hr (cs : List ℝ) (x : ℝ) : ℝ := cs.foldr (fun c y => c+x*y) 0
lemma hr_append (l q : List ℝ) (x : ℝ) : hr (l++q) x = hr l x+x^l.length*hr q x := by
  induction l with
  | nil => simp [hr]
  | cons a l ih =>
    change a+x*hr (l++q) x = a+x*hr l x+x^(l.length+1)*hr q x
    rw [ih,pow_succ]; ring

lemma hr_range (n : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    hr ((List.range n).map f) x = ∑ j ∈ range n,f j*x^j := by
  induction n with
  | zero => simp [hr]
  | succ n ih =>
    rw [List.range_succ, List.map_append, hr_append, ih, sum_range_succ]
    simp [hr,mul_comm]

lemma horner_mem {b : Box} {x : ℝ} (hx : Mem b x) (l : List ℕ)
    (f : ℕ → Box) (g : ℕ → ℝ) (hg : ∀ j, Mem (f j) (g j)) :
    Mem (horner (l.map f) b) (hr (l.map g) x) := by
  induction l with
  | nil => simpa [horner,hr] using rat_mem 0 1 (by decide)
  | cons a l ih => exact add_mem (hg a) (mul_mem hx ih)

lemma polynomial_inputs {b : Box} {x : ℝ} (hx : Mem b x) :
    Mem (horner ce b) (ep x) ∧ Mem (horner cc b) (cp x) ∧ Mem (horner cs b) (sp x) := by
  have e := horner_mem hx (List.range 17) (fun j => boxRat 1 j.factorial)
    (fun j => (1:ℝ)/j.factorial) (fun j => by simpa using rat_mem 1 j.factorial (by exact_mod_cast Nat.factorial_pos j))
  have c₁ := horner_mem hx (List.range 9) (fun j => boxRat (sgn j) (2*j).factorial)
    (fun j => ((sgn j:ℤ):ℝ)/(2*j).factorial)
    (fun j => by simpa using rat_mem (sgn j) (2*j).factorial (by exact_mod_cast Nat.factorial_pos _))
  have c₂ := horner_mem hx (List.range 9) (fun j => boxRat (sgn j) (2*j+1).factorial)
    (fun j => ((sgn j:ℤ):ℝ)/(2*j+1).factorial)
    (fun j => by simpa using rat_mem (sgn j) (2*j+1).factorial (by exact_mod_cast Nat.factorial_pos _))
  rw [hr_range] at e c₁ c₂
  refine ⟨?_,?_,?_⟩
  · simpa [ce,ep,div_eq_mul_inv,mul_comm] using e
  · simpa [cc,cp,sgn] using c₁
  · simpa [cs,sp,sgn] using c₂

lemma widen_mem {b : Box} {x y : ℝ} (hm : Mem b x) (he : |y-x| ≤ 2/17592186044416) :
    Mem (widen b) y := by
  have hh := abs_le.mp he
  have hδ : Mem ⟨-2,2⟩ (y-x) := by
    change ((-2:ℤ):ℝ) ≤ (y-x)*Q ∧ (y-x)*Q ≤ ((2:ℤ):ℝ)
    norm_num [Q] at * <;> constructor <;> linarith
  simpa [widen] using (add_mem hm hδ)

lemma clamp_mem {b : Box} {x : ℝ} (hm : Mem b x) (hl : 0 ≤ x) (hh : x ≤ 1) :
    Mem (clamp01 b) x := by
  constructor
  · simp only [clamp01,Int.cast_max,Int.cast_zero,max_le_iff]
    exact ⟨mul_nonneg hl qr_pos.le,hm.1⟩
  · simp only [clamp01,Int.cast_min,le_min_iff]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hh qr_pos.le],hm.2⟩

lemma quo_mem {a b : Box} {x y : ℝ} (ha : Mem a x) (hb : Mem b y) (h : 0 < b.lo) :
    Mem (quotBox a b) (x/y) := by simpa [quotBox,div_eq_mul_inv] using mul_mem ha (inv_mem hb h)

lemma sqn_mem {b : Box} {x : ℝ} (hb : Mem b x) (n : ℕ) : Mem (sqn b n) (x^(2^n)) := by
  induction n with
  | zero => simpa [sqn] using hb
  | succ n ih =>
    simpa [sqn,pow_succ (2:ℕ),pow_mul,sq] using (mul_mem ih ih)
end OMA.A096732Interval
end

section
namespace OMA.A096732Interval
open OMA.A096732Taylor

structure RealTrace where
  e : ℝ
  u : ℝ
  norm : ℝ
  den : ℝ
  p : ℝ
  q : ℝ
  re : ℝ

noncomputable def realTrace (x y : ℝ) : RealTrace :=
  let e := Real.exp (-x)
  let s := y*y
  let u := e*(x*Real.cos y-s*Real.sinc y)
  let norm := e*e
  let den := 1-2*(2/5)*u+(2/5)*(2/5)*norm
  let p := (u-2/5*norm)/den
  let q := norm/den
  let r := 27/64*p+(-3/16)*(2*p*p-q)+5/128*(4*p*p*p-3*p*q)
  ⟨e,u,norm,den,p,q,r⟩

lemma final_cmp {l : ℤ} {a : ℝ} (g : Q*1001^2 < l*2000^2) (hl : (l:ℝ) ≤ a*Q) :
    (1001/2000:ℝ)^2 < a := by
  have h : (Q:ℝ)*1001^2 < (l:ℝ)*2000^2 := by exact_mod_cast g
  norm_num [Q] at h hl ⊢
  linarith

lemma trace_sound {b : Box} {x y : ℝ} (hx : Mem b x) (h₀ : |x| ≤ 1)
    (h₁ : |y| ≤ 1) (circle : y*y=1-x*x) (hg : passed b=true) :
    (1001/2000:ℝ)^2 < (realTrace x y).q * Real.exp (2*(realTrace x y).re) := by
  have hd : 0 < (traceBox b).den.lo ∧ 0 ≤ (traceBox b).base.lo ∧
      Q*1001^2 < (traceBox b).final.lo*2000^2 := of_decide_eq_true hg
  have r1 : Mem one 1 := by simpa [one] using rat_mem 1 1 (by decide)
  have r2 : Mem two 2 := by simpa [two] using rat_mem 2 1 (by decide)
  have r3 : Mem three 3 := by simpa [three] using rat_mem 3 1 (by decide)
  have r4 : Mem four 4 := by simpa [four] using rat_mem 4 1 (by decide)
  have rc : Mem c (2/5) := by simpa [c] using rat_mem 2 5 (by decide)
  have ra : Mem qa (27/64) := by simpa [qa] using rat_mem 27 64 (by decide)
  have rb : Mem qb (-3/16) := by simpa [qb] using rat_mem (-3) 16 (by decide)
  have rd : Mem qd (5/128) := by simpa [qd] using rat_mem 5 128 (by decide)
  have hz : Mem (boxRat 1 65536) (1/65536) := by simpa using rat_mem 1 65536 (by decide)
  have hsq : Mem (traceBox b).s (y*y) := by
    apply clamp_mem
    · rw [circle]; exact sub_mem r1 (mul_mem hx hx)
    · nlinarith [sq_nonneg y]
    · nlinarith [sq_nonneg x]
  have he : Mem (traceBox b).e (Real.exp (-x)) := widen_mem
    (polynomial_inputs (neg_mem hx)).1 (ep_approx (by simpa using h₀))
  have hc := widen_mem (polynomial_inputs hsq).2.1 (trig_approx h₁).1
  have hs := widen_mem (polynomial_inputs hsq).2.2 (trig_approx h₁).2
  have hu : Mem (traceBox b).u (realTrace x y).u := mul_mem he (sub_mem (mul_mem hx hc) (mul_mem hsq hs))
  have hn : Mem (traceBox b).norm (realTrace x y).norm := mul_mem he he
  have hden : Mem (traceBox b).den (realTrace x y).den := add_mem (sub_mem r1 (mul_mem (mul_mem r2 rc) hu)) (mul_mem (mul_mem rc rc) hn)
  have hp : Mem (traceBox b).p (realTrace x y).p := quo_mem (sub_mem hu (mul_mem rc hn)) hden hd.1
  have hq : Mem (traceBox b).q (realTrace x y).q := quo_mem hn hden hd.1
  have hre : Mem (traceBox b).re (realTrace x y).re :=
    add_mem (add_mem (mul_mem ra hp) (mul_mem rb (sub_mem (mul_mem (mul_mem r2 hp) hp) hq)))
      (mul_mem rd (sub_mem (mul_mem (mul_mem (mul_mem r4 hp) hp) hp) (mul_mem (mul_mem r3 hp) hq)))
  let t := 2*(realTrace x y).re
  have hb : Mem (traceBox b).base (1+t*(1/65536)) := add_mem r1 (mul_mem (mul_mem r2 hre) hz)
  have hf : Mem (traceBox b).final ((realTrace x y).q*(1+t*(1/65536))^(2^16:ℕ)) :=
    mul_mem hq (sqn_mem hb 16)
  have b₀ : 0 ≤ 1+t*(1/65536) := by
    have g : (0:ℝ) ≤ (traceBox b).base.lo := by exact_mod_cast hd.2.1
    exact nonneg_of_mul_nonneg_left (g.trans hb.1) qr_pos
  have q₀ : 0 ≤ (realTrace x y).q := by
    have g : (0:ℝ) < (traceBox b).den.lo := by exact_mod_cast hd.1
    have e := pos_of_mul_pos_left (g.trans_le hden.1) qr_pos.le
    exact div_nonneg (mul_self_nonneg _) e.le
  have major : (1+t*(1/65536))^(2^16:ℕ) ≤ Real.exp t := by
    calc
      _ ≤ (Real.exp (t*(1/65536)))^(2^16:ℕ) :=
        pow_le_pow_left₀ b₀ (by linarith [Real.add_one_le_exp (t*(1/65536))]) _
      _ = _ := by rw [←Real.exp_nat_mul]; norm_num <;> ring
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left major q₀)
  exact final_cmp hd.2.2 hf.1

end OMA.A096732Interval
end

section
namespace OMA.A096732Interval
lemma join_branches (ok : Box → Bool) (d : ℕ) (b : Box)
    (hl : treeWith ok d ⟨b.lo,(b.lo+b.hi)/2⟩ = true)
    (hr : treeWith ok d ⟨(b.lo+b.hi)/2,b.hi⟩ = true) :
    treeWith ok (d+1) b = true := by
  rw [treeWith]
  split <;> simp_all
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg2048 : tree 3 ⟨-17592186044416,-17575006175232⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg2049 : tree 3 ⟨-17575006175232,-17557826306048⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg1025 : tree 4 ⟨-17557826306048,-17523466567680⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg1026 : tree 4 ⟨-17523466567680,-17489106829312⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg1027 : tree 4 ⟨-17489106829312,-17454747090944⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg1028 : tree 4 ⟨-17454747090944,-17420387352576⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg1029 : tree 4 ⟨-17420387352576,-17386027614208⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg1030 : tree 4 ⟨-17386027614208,-17351667875840⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg1031 : tree 4 ⟨-17351667875840,-17317308137472⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg516 : tree 5 ⟨-17317308137472,-17248588660736⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg517 : tree 5 ⟨-17248588660736,-17179869184000⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg518 : tree 5 ⟨-17179869184000,-17111149707264⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg519 : tree 5 ⟨-17111149707264,-17042430230528⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg520 : tree 5 ⟨-17042430230528,-16973710753792⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg521 : tree 5 ⟨-16973710753792,-16904991277056⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg522 : tree 5 ⟨-16904991277056,-16836271800320⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg523 : tree 5 ⟨-16836271800320,-16767552323584⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg262 : tree 6 ⟨-16767552323584,-16630113370112⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg263 : tree 6 ⟨-16630113370112,-16492674416640⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg264 : tree 6 ⟨-16492674416640,-16355235463168⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg265 : tree 6 ⟨-16355235463168,-16217796509696⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg266 : tree 6 ⟨-16217796509696,-16080357556224⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg267 : tree 6 ⟨-16080357556224,-15942918602752⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg134 : tree 7 ⟨-15942918602752,-15668040695808⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg135 : tree 7 ⟨-15668040695808,-15393162788864⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg136 : tree 7 ⟨-15393162788864,-15118284881920⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg137 : tree 7 ⟨-15118284881920,-14843406974976⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg138 : tree 7 ⟨-14843406974976,-14568529068032⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg139 : tree 7 ⟨-14568529068032,-14293651161088⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg70 : tree 8 ⟨-14293651161088,-13743895347200⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg71 : tree 8 ⟨-13743895347200,-13194139533312⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg72 : tree 8 ⟨-13194139533312,-12644383719424⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg73 : tree 8 ⟨-12644383719424,-12094627905536⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg74 : tree 8 ⟨-12094627905536,-11544872091648⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg75 : tree 8 ⟨-11544872091648,-10995116277760⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg38 : tree 9 ⟨-10995116277760,-9895604649984⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg39 : tree 9 ⟨-9895604649984,-8796093022208⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg40 : tree 9 ⟨-8796093022208,-7696581394432⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg41 : tree 9 ⟨-7696581394432,-6597069766656⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg42 : tree 9 ⟨-6597069766656,-5497558138880⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg43 : tree 9 ⟨-5497558138880,-4398046511104⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg44 : tree 9 ⟨-4398046511104,-3298534883328⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg45 : tree 9 ⟨-3298534883328,-2199023255552⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg46 : tree 9 ⟨-2199023255552,-1099511627776⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg47 : tree 9 ⟨-1099511627776,0⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg48 : tree 9 ⟨0,1099511627776⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg49 : tree 9 ⟨1099511627776,2199023255552⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg50 : tree 9 ⟨2199023255552,3298534883328⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg102 : tree 8 ⟨3298534883328,3848290697216⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg103 : tree 8 ⟨3848290697216,4398046511104⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg104 : tree 8 ⟨4398046511104,4947802324992⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg105 : tree 8 ⟨4947802324992,5497558138880⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg106 : tree 8 ⟨5497558138880,6047313952768⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg214 : tree 7 ⟨6047313952768,6322191859712⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg215 : tree 7 ⟨6322191859712,6597069766656⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg216 : tree 7 ⟨6597069766656,6871947673600⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg217 : tree 7 ⟨6871947673600,7146825580544⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg218 : tree 7 ⟨7146825580544,7421703487488⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg219 : tree 7 ⟨7421703487488,7696581394432⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg220 : tree 7 ⟨7696581394432,7971459301376⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg442 : tree 6 ⟨7971459301376,8108898254848⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg443 : tree 6 ⟨8108898254848,8246337208320⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg444 : tree 6 ⟨8246337208320,8383776161792⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg445 : tree 6 ⟨8383776161792,8521215115264⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg446 : tree 6 ⟨8521215115264,8658654068736⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg447 : tree 6 ⟨8658654068736,8796093022208⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg448 : tree 6 ⟨8796093022208,8933531975680⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg449 : tree 6 ⟨8933531975680,9070970929152⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg450 : tree 6 ⟨9070970929152,9208409882624⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg451 : tree 6 ⟨9208409882624,9345848836096⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg452 : tree 6 ⟨9345848836096,9483287789568⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg453 : tree 6 ⟨9483287789568,9620726743040⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg454 : tree 6 ⟨9620726743040,9758165696512⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg455 : tree 6 ⟨9758165696512,9895604649984⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg456 : tree 6 ⟨9895604649984,10033043603456⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg457 : tree 6 ⟨10033043603456,10170482556928⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg916 : tree 5 ⟨10170482556928,10239202033664⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg917 : tree 5 ⟨10239202033664,10307921510400⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg918 : tree 5 ⟨10307921510400,10376640987136⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg919 : tree 5 ⟨10376640987136,10445360463872⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg920 : tree 5 ⟨10445360463872,10514079940608⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg921 : tree 5 ⟨10514079940608,10582799417344⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg922 : tree 5 ⟨10582799417344,10651518894080⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg923 : tree 5 ⟨10651518894080,10720238370816⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg924 : tree 5 ⟨10720238370816,10788957847552⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg925 : tree 5 ⟨10788957847552,10857677324288⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg926 : tree 5 ⟨10857677324288,10926396801024⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg927 : tree 5 ⟨10926396801024,10995116277760⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg928 : tree 5 ⟨10995116277760,11063835754496⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg929 : tree 5 ⟨11063835754496,11132555231232⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg930 : tree 5 ⟨11132555231232,11201274707968⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg931 : tree 5 ⟨11201274707968,11269994184704⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg932 : tree 5 ⟨11269994184704,11338713661440⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg933 : tree 5 ⟨11338713661440,11407433138176⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg934 : tree 5 ⟨11407433138176,11476152614912⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg935 : tree 5 ⟨11476152614912,11544872091648⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg936 : tree 5 ⟨11544872091648,11613591568384⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg937 : tree 5 ⟨11613591568384,11682311045120⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg938 : tree 5 ⟨11682311045120,11751030521856⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg939 : tree 5 ⟨11751030521856,11819749998592⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg940 : tree 5 ⟨11819749998592,11888469475328⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg941 : tree 5 ⟨11888469475328,11957188952064⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg942 : tree 5 ⟨11957188952064,12025908428800⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg943 : tree 5 ⟨12025908428800,12094627905536⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg472 : tree 6 ⟨12094627905536,12232066859008⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg473 : tree 6 ⟨12232066859008,12369505812480⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg474 : tree 6 ⟨12369505812480,12506944765952⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg475 : tree 6 ⟨12506944765952,12644383719424⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg476 : tree 6 ⟨12644383719424,12781822672896⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg477 : tree 6 ⟨12781822672896,12919261626368⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg478 : tree 6 ⟨12919261626368,13056700579840⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg479 : tree 6 ⟨13056700579840,13194139533312⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg480 : tree 6 ⟨13194139533312,13331578486784⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg481 : tree 6 ⟨13331578486784,13469017440256⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg482 : tree 6 ⟨13469017440256,13606456393728⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg483 : tree 6 ⟨13606456393728,13743895347200⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg484 : tree 6 ⟨13743895347200,13881334300672⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg485 : tree 6 ⟨13881334300672,14018773254144⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg486 : tree 6 ⟨14018773254144,14156212207616⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg487 : tree 6 ⟨14156212207616,14293651161088⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg488 : tree 6 ⟨14293651161088,14431090114560⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg489 : tree 6 ⟨14431090114560,14568529068032⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg490 : tree 6 ⟨14568529068032,14705968021504⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg491 : tree 6 ⟨14705968021504,14843406974976⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg492 : tree 6 ⟨14843406974976,14980845928448⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg493 : tree 6 ⟨14980845928448,15118284881920⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg494 : tree 6 ⟨15118284881920,15255723835392⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg990 : tree 5 ⟨15255723835392,15324443312128⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg991 : tree 5 ⟨15324443312128,15393162788864⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg992 : tree 5 ⟨15393162788864,15461882265600⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg993 : tree 5 ⟨15461882265600,15530601742336⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg994 : tree 5 ⟨15530601742336,15599321219072⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg995 : tree 5 ⟨15599321219072,15668040695808⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg996 : tree 5 ⟨15668040695808,15736760172544⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg997 : tree 5 ⟨15736760172544,15805479649280⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg998 : tree 5 ⟨15805479649280,15874199126016⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg999 : tree 5 ⟨15874199126016,15942918602752⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg1000 : tree 5 ⟨15942918602752,16011638079488⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg1001 : tree 5 ⟨16011638079488,16080357556224⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg1002 : tree 5 ⟨16080357556224,16149077032960⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg1003 : tree 5 ⟨16149077032960,16217796509696⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg1004 : tree 5 ⟨16217796509696,16286515986432⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg1005 : tree 5 ⟨16286515986432,16355235463168⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg1006 : tree 5 ⟨16355235463168,16423954939904⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg1007 : tree 5 ⟨16423954939904,16492674416640⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg1008 : tree 5 ⟨16492674416640,16561393893376⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg1009 : tree 5 ⟨16561393893376,16630113370112⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg1010 : tree 5 ⟨16630113370112,16698832846848⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg1011 : tree 5 ⟨16698832846848,16767552323584⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg1012 : tree 5 ⟨16767552323584,16836271800320⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg1013 : tree 5 ⟨16836271800320,16904991277056⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg1014 : tree 5 ⟨16904991277056,16973710753792⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg1015 : tree 5 ⟨16973710753792,17042430230528⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg2032 : tree 4 ⟨17042430230528,17076789968896⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg2033 : tree 4 ⟨17076789968896,17111149707264⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg2034 : tree 4 ⟨17111149707264,17145509445632⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg2035 : tree 4 ⟨17145509445632,17179869184000⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg2036 : tree 4 ⟨17179869184000,17214228922368⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg2037 : tree 4 ⟨17214228922368,17248588660736⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg2038 : tree 4 ⟨17248588660736,17282948399104⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg2039 : tree 4 ⟨17282948399104,17317308137472⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg2040 : tree 4 ⟨17317308137472,17351667875840⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg2041 : tree 4 ⟨17351667875840,17386027614208⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg2042 : tree 4 ⟨17386027614208,17420387352576⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg2043 : tree 4 ⟨17420387352576,17454747090944⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg2044 : tree 4 ⟨17454747090944,17489106829312⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg2045 : tree 4 ⟨17489106829312,17523466567680⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg2046 : tree 4 ⟨17523466567680,17557826306048⟩ = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma seg2047 : tree 4 ⟨17557826306048,17592186044416⟩ = true := by decide +kernel
lemma seg1024 : tree 4 ⟨-17592186044416,-17557826306048⟩ = true := join_branches passed 3 ⟨-17592186044416,-17557826306048⟩ seg2048 seg2049
lemma seg512 : tree 5 ⟨-17592186044416,-17523466567680⟩ = true := join_branches passed 4 ⟨-17592186044416,-17523466567680⟩ seg1024 seg1025
lemma seg513 : tree 5 ⟨-17523466567680,-17454747090944⟩ = true := join_branches passed 4 ⟨-17523466567680,-17454747090944⟩ seg1026 seg1027
lemma seg256 : tree 6 ⟨-17592186044416,-17454747090944⟩ = true := join_branches passed 5 ⟨-17592186044416,-17454747090944⟩ seg512 seg513
lemma seg514 : tree 5 ⟨-17454747090944,-17386027614208⟩ = true := join_branches passed 4 ⟨-17454747090944,-17386027614208⟩ seg1028 seg1029
lemma seg515 : tree 5 ⟨-17386027614208,-17317308137472⟩ = true := join_branches passed 4 ⟨-17386027614208,-17317308137472⟩ seg1030 seg1031
lemma seg257 : tree 6 ⟨-17454747090944,-17317308137472⟩ = true := join_branches passed 5 ⟨-17454747090944,-17317308137472⟩ seg514 seg515
lemma seg128 : tree 7 ⟨-17592186044416,-17317308137472⟩ = true := join_branches passed 6 ⟨-17592186044416,-17317308137472⟩ seg256 seg257
lemma seg258 : tree 6 ⟨-17317308137472,-17179869184000⟩ = true := join_branches passed 5 ⟨-17317308137472,-17179869184000⟩ seg516 seg517
lemma seg259 : tree 6 ⟨-17179869184000,-17042430230528⟩ = true := join_branches passed 5 ⟨-17179869184000,-17042430230528⟩ seg518 seg519
lemma seg129 : tree 7 ⟨-17317308137472,-17042430230528⟩ = true := join_branches passed 6 ⟨-17317308137472,-17042430230528⟩ seg258 seg259
lemma seg64 : tree 8 ⟨-17592186044416,-17042430230528⟩ = true := join_branches passed 7 ⟨-17592186044416,-17042430230528⟩ seg128 seg129
lemma seg260 : tree 6 ⟨-17042430230528,-16904991277056⟩ = true := join_branches passed 5 ⟨-17042430230528,-16904991277056⟩ seg520 seg521
lemma seg261 : tree 6 ⟨-16904991277056,-16767552323584⟩ = true := join_branches passed 5 ⟨-16904991277056,-16767552323584⟩ seg522 seg523
lemma seg130 : tree 7 ⟨-17042430230528,-16767552323584⟩ = true := join_branches passed 6 ⟨-17042430230528,-16767552323584⟩ seg260 seg261
lemma seg131 : tree 7 ⟨-16767552323584,-16492674416640⟩ = true := join_branches passed 6 ⟨-16767552323584,-16492674416640⟩ seg262 seg263
lemma seg65 : tree 8 ⟨-17042430230528,-16492674416640⟩ = true := join_branches passed 7 ⟨-17042430230528,-16492674416640⟩ seg130 seg131
lemma seg32 : tree 9 ⟨-17592186044416,-16492674416640⟩ = true := join_branches passed 8 ⟨-17592186044416,-16492674416640⟩ seg64 seg65
lemma seg132 : tree 7 ⟨-16492674416640,-16217796509696⟩ = true := join_branches passed 6 ⟨-16492674416640,-16217796509696⟩ seg264 seg265
lemma seg133 : tree 7 ⟨-16217796509696,-15942918602752⟩ = true := join_branches passed 6 ⟨-16217796509696,-15942918602752⟩ seg266 seg267
lemma seg66 : tree 8 ⟨-16492674416640,-15942918602752⟩ = true := join_branches passed 7 ⟨-16492674416640,-15942918602752⟩ seg132 seg133
lemma seg67 : tree 8 ⟨-15942918602752,-15393162788864⟩ = true := join_branches passed 7 ⟨-15942918602752,-15393162788864⟩ seg134 seg135
lemma seg33 : tree 9 ⟨-16492674416640,-15393162788864⟩ = true := join_branches passed 8 ⟨-16492674416640,-15393162788864⟩ seg66 seg67
lemma seg16 : tree 10 ⟨-17592186044416,-15393162788864⟩ = true := join_branches passed 9 ⟨-17592186044416,-15393162788864⟩ seg32 seg33
lemma seg68 : tree 8 ⟨-15393162788864,-14843406974976⟩ = true := join_branches passed 7 ⟨-15393162788864,-14843406974976⟩ seg136 seg137
lemma seg69 : tree 8 ⟨-14843406974976,-14293651161088⟩ = true := join_branches passed 7 ⟨-14843406974976,-14293651161088⟩ seg138 seg139
lemma seg34 : tree 9 ⟨-15393162788864,-14293651161088⟩ = true := join_branches passed 8 ⟨-15393162788864,-14293651161088⟩ seg68 seg69
lemma seg35 : tree 9 ⟨-14293651161088,-13194139533312⟩ = true := join_branches passed 8 ⟨-14293651161088,-13194139533312⟩ seg70 seg71
lemma seg17 : tree 10 ⟨-15393162788864,-13194139533312⟩ = true := join_branches passed 9 ⟨-15393162788864,-13194139533312⟩ seg34 seg35
lemma seg8 : tree 11 ⟨-17592186044416,-13194139533312⟩ = true := join_branches passed 10 ⟨-17592186044416,-13194139533312⟩ seg16 seg17
lemma seg36 : tree 9 ⟨-13194139533312,-12094627905536⟩ = true := join_branches passed 8 ⟨-13194139533312,-12094627905536⟩ seg72 seg73
lemma seg37 : tree 9 ⟨-12094627905536,-10995116277760⟩ = true := join_branches passed 8 ⟨-12094627905536,-10995116277760⟩ seg74 seg75
lemma seg18 : tree 10 ⟨-13194139533312,-10995116277760⟩ = true := join_branches passed 9 ⟨-13194139533312,-10995116277760⟩ seg36 seg37
lemma seg19 : tree 10 ⟨-10995116277760,-8796093022208⟩ = true := join_branches passed 9 ⟨-10995116277760,-8796093022208⟩ seg38 seg39
lemma seg9 : tree 11 ⟨-13194139533312,-8796093022208⟩ = true := join_branches passed 10 ⟨-13194139533312,-8796093022208⟩ seg18 seg19
lemma seg4 : tree 12 ⟨-17592186044416,-8796093022208⟩ = true := join_branches passed 11 ⟨-17592186044416,-8796093022208⟩ seg8 seg9
lemma seg20 : tree 10 ⟨-8796093022208,-6597069766656⟩ = true := join_branches passed 9 ⟨-8796093022208,-6597069766656⟩ seg40 seg41
lemma seg21 : tree 10 ⟨-6597069766656,-4398046511104⟩ = true := join_branches passed 9 ⟨-6597069766656,-4398046511104⟩ seg42 seg43
lemma seg10 : tree 11 ⟨-8796093022208,-4398046511104⟩ = true := join_branches passed 10 ⟨-8796093022208,-4398046511104⟩ seg20 seg21
lemma seg22 : tree 10 ⟨-4398046511104,-2199023255552⟩ = true := join_branches passed 9 ⟨-4398046511104,-2199023255552⟩ seg44 seg45
lemma seg23 : tree 10 ⟨-2199023255552,0⟩ = true := join_branches passed 9 ⟨-2199023255552,0⟩ seg46 seg47
lemma seg11 : tree 11 ⟨-4398046511104,0⟩ = true := join_branches passed 10 ⟨-4398046511104,0⟩ seg22 seg23
lemma seg5 : tree 12 ⟨-8796093022208,0⟩ = true := join_branches passed 11 ⟨-8796093022208,0⟩ seg10 seg11
lemma seg2 : tree 13 ⟨-17592186044416,0⟩ = true := join_branches passed 12 ⟨-17592186044416,0⟩ seg4 seg5
lemma seg24 : tree 10 ⟨0,2199023255552⟩ = true := join_branches passed 9 ⟨0,2199023255552⟩ seg48 seg49
lemma seg51 : tree 9 ⟨3298534883328,4398046511104⟩ = true := join_branches passed 8 ⟨3298534883328,4398046511104⟩ seg102 seg103
lemma seg25 : tree 10 ⟨2199023255552,4398046511104⟩ = true := join_branches passed 9 ⟨2199023255552,4398046511104⟩ seg50 seg51
lemma seg12 : tree 11 ⟨0,4398046511104⟩ = true := join_branches passed 10 ⟨0,4398046511104⟩ seg24 seg25
lemma seg52 : tree 9 ⟨4398046511104,5497558138880⟩ = true := join_branches passed 8 ⟨4398046511104,5497558138880⟩ seg104 seg105
lemma seg107 : tree 8 ⟨6047313952768,6597069766656⟩ = true := join_branches passed 7 ⟨6047313952768,6597069766656⟩ seg214 seg215
lemma seg53 : tree 9 ⟨5497558138880,6597069766656⟩ = true := join_branches passed 8 ⟨5497558138880,6597069766656⟩ seg106 seg107
lemma seg26 : tree 10 ⟨4398046511104,6597069766656⟩ = true := join_branches passed 9 ⟨4398046511104,6597069766656⟩ seg52 seg53
lemma seg108 : tree 8 ⟨6597069766656,7146825580544⟩ = true := join_branches passed 7 ⟨6597069766656,7146825580544⟩ seg216 seg217
lemma seg109 : tree 8 ⟨7146825580544,7696581394432⟩ = true := join_branches passed 7 ⟨7146825580544,7696581394432⟩ seg218 seg219
lemma seg54 : tree 9 ⟨6597069766656,7696581394432⟩ = true := join_branches passed 8 ⟨6597069766656,7696581394432⟩ seg108 seg109
lemma seg221 : tree 7 ⟨7971459301376,8246337208320⟩ = true := join_branches passed 6 ⟨7971459301376,8246337208320⟩ seg442 seg443
lemma seg110 : tree 8 ⟨7696581394432,8246337208320⟩ = true := join_branches passed 7 ⟨7696581394432,8246337208320⟩ seg220 seg221
lemma seg222 : tree 7 ⟨8246337208320,8521215115264⟩ = true := join_branches passed 6 ⟨8246337208320,8521215115264⟩ seg444 seg445
lemma seg223 : tree 7 ⟨8521215115264,8796093022208⟩ = true := join_branches passed 6 ⟨8521215115264,8796093022208⟩ seg446 seg447
lemma seg111 : tree 8 ⟨8246337208320,8796093022208⟩ = true := join_branches passed 7 ⟨8246337208320,8796093022208⟩ seg222 seg223
lemma seg55 : tree 9 ⟨7696581394432,8796093022208⟩ = true := join_branches passed 8 ⟨7696581394432,8796093022208⟩ seg110 seg111
lemma seg27 : tree 10 ⟨6597069766656,8796093022208⟩ = true := join_branches passed 9 ⟨6597069766656,8796093022208⟩ seg54 seg55
lemma seg13 : tree 11 ⟨4398046511104,8796093022208⟩ = true := join_branches passed 10 ⟨4398046511104,8796093022208⟩ seg26 seg27
lemma seg6 : tree 12 ⟨0,8796093022208⟩ = true := join_branches passed 11 ⟨0,8796093022208⟩ seg12 seg13
lemma seg224 : tree 7 ⟨8796093022208,9070970929152⟩ = true := join_branches passed 6 ⟨8796093022208,9070970929152⟩ seg448 seg449
lemma seg225 : tree 7 ⟨9070970929152,9345848836096⟩ = true := join_branches passed 6 ⟨9070970929152,9345848836096⟩ seg450 seg451
lemma seg112 : tree 8 ⟨8796093022208,9345848836096⟩ = true := join_branches passed 7 ⟨8796093022208,9345848836096⟩ seg224 seg225
lemma seg226 : tree 7 ⟨9345848836096,9620726743040⟩ = true := join_branches passed 6 ⟨9345848836096,9620726743040⟩ seg452 seg453
lemma seg227 : tree 7 ⟨9620726743040,9895604649984⟩ = true := join_branches passed 6 ⟨9620726743040,9895604649984⟩ seg454 seg455
lemma seg113 : tree 8 ⟨9345848836096,9895604649984⟩ = true := join_branches passed 7 ⟨9345848836096,9895604649984⟩ seg226 seg227
lemma seg56 : tree 9 ⟨8796093022208,9895604649984⟩ = true := join_branches passed 8 ⟨8796093022208,9895604649984⟩ seg112 seg113
lemma seg228 : tree 7 ⟨9895604649984,10170482556928⟩ = true := join_branches passed 6 ⟨9895604649984,10170482556928⟩ seg456 seg457
lemma seg458 : tree 6 ⟨10170482556928,10307921510400⟩ = true := join_branches passed 5 ⟨10170482556928,10307921510400⟩ seg916 seg917
lemma seg459 : tree 6 ⟨10307921510400,10445360463872⟩ = true := join_branches passed 5 ⟨10307921510400,10445360463872⟩ seg918 seg919
lemma seg229 : tree 7 ⟨10170482556928,10445360463872⟩ = true := join_branches passed 6 ⟨10170482556928,10445360463872⟩ seg458 seg459
lemma seg114 : tree 8 ⟨9895604649984,10445360463872⟩ = true := join_branches passed 7 ⟨9895604649984,10445360463872⟩ seg228 seg229
lemma seg460 : tree 6 ⟨10445360463872,10582799417344⟩ = true := join_branches passed 5 ⟨10445360463872,10582799417344⟩ seg920 seg921
lemma seg461 : tree 6 ⟨10582799417344,10720238370816⟩ = true := join_branches passed 5 ⟨10582799417344,10720238370816⟩ seg922 seg923
lemma seg230 : tree 7 ⟨10445360463872,10720238370816⟩ = true := join_branches passed 6 ⟨10445360463872,10720238370816⟩ seg460 seg461
lemma seg462 : tree 6 ⟨10720238370816,10857677324288⟩ = true := join_branches passed 5 ⟨10720238370816,10857677324288⟩ seg924 seg925
lemma seg463 : tree 6 ⟨10857677324288,10995116277760⟩ = true := join_branches passed 5 ⟨10857677324288,10995116277760⟩ seg926 seg927
lemma seg231 : tree 7 ⟨10720238370816,10995116277760⟩ = true := join_branches passed 6 ⟨10720238370816,10995116277760⟩ seg462 seg463
lemma seg115 : tree 8 ⟨10445360463872,10995116277760⟩ = true := join_branches passed 7 ⟨10445360463872,10995116277760⟩ seg230 seg231
lemma seg57 : tree 9 ⟨9895604649984,10995116277760⟩ = true := join_branches passed 8 ⟨9895604649984,10995116277760⟩ seg114 seg115
lemma seg28 : tree 10 ⟨8796093022208,10995116277760⟩ = true := join_branches passed 9 ⟨8796093022208,10995116277760⟩ seg56 seg57
lemma seg464 : tree 6 ⟨10995116277760,11132555231232⟩ = true := join_branches passed 5 ⟨10995116277760,11132555231232⟩ seg928 seg929
lemma seg465 : tree 6 ⟨11132555231232,11269994184704⟩ = true := join_branches passed 5 ⟨11132555231232,11269994184704⟩ seg930 seg931
lemma seg232 : tree 7 ⟨10995116277760,11269994184704⟩ = true := join_branches passed 6 ⟨10995116277760,11269994184704⟩ seg464 seg465
lemma seg466 : tree 6 ⟨11269994184704,11407433138176⟩ = true := join_branches passed 5 ⟨11269994184704,11407433138176⟩ seg932 seg933
lemma seg467 : tree 6 ⟨11407433138176,11544872091648⟩ = true := join_branches passed 5 ⟨11407433138176,11544872091648⟩ seg934 seg935
lemma seg233 : tree 7 ⟨11269994184704,11544872091648⟩ = true := join_branches passed 6 ⟨11269994184704,11544872091648⟩ seg466 seg467
lemma seg116 : tree 8 ⟨10995116277760,11544872091648⟩ = true := join_branches passed 7 ⟨10995116277760,11544872091648⟩ seg232 seg233
lemma seg468 : tree 6 ⟨11544872091648,11682311045120⟩ = true := join_branches passed 5 ⟨11544872091648,11682311045120⟩ seg936 seg937
lemma seg469 : tree 6 ⟨11682311045120,11819749998592⟩ = true := join_branches passed 5 ⟨11682311045120,11819749998592⟩ seg938 seg939
lemma seg234 : tree 7 ⟨11544872091648,11819749998592⟩ = true := join_branches passed 6 ⟨11544872091648,11819749998592⟩ seg468 seg469
lemma seg470 : tree 6 ⟨11819749998592,11957188952064⟩ = true := join_branches passed 5 ⟨11819749998592,11957188952064⟩ seg940 seg941
lemma seg471 : tree 6 ⟨11957188952064,12094627905536⟩ = true := join_branches passed 5 ⟨11957188952064,12094627905536⟩ seg942 seg943
lemma seg235 : tree 7 ⟨11819749998592,12094627905536⟩ = true := join_branches passed 6 ⟨11819749998592,12094627905536⟩ seg470 seg471
lemma seg117 : tree 8 ⟨11544872091648,12094627905536⟩ = true := join_branches passed 7 ⟨11544872091648,12094627905536⟩ seg234 seg235
lemma seg58 : tree 9 ⟨10995116277760,12094627905536⟩ = true := join_branches passed 8 ⟨10995116277760,12094627905536⟩ seg116 seg117
lemma seg236 : tree 7 ⟨12094627905536,12369505812480⟩ = true := join_branches passed 6 ⟨12094627905536,12369505812480⟩ seg472 seg473
lemma seg237 : tree 7 ⟨12369505812480,12644383719424⟩ = true := join_branches passed 6 ⟨12369505812480,12644383719424⟩ seg474 seg475
lemma seg118 : tree 8 ⟨12094627905536,12644383719424⟩ = true := join_branches passed 7 ⟨12094627905536,12644383719424⟩ seg236 seg237
lemma seg238 : tree 7 ⟨12644383719424,12919261626368⟩ = true := join_branches passed 6 ⟨12644383719424,12919261626368⟩ seg476 seg477
lemma seg239 : tree 7 ⟨12919261626368,13194139533312⟩ = true := join_branches passed 6 ⟨12919261626368,13194139533312⟩ seg478 seg479
lemma seg119 : tree 8 ⟨12644383719424,13194139533312⟩ = true := join_branches passed 7 ⟨12644383719424,13194139533312⟩ seg238 seg239
lemma seg59 : tree 9 ⟨12094627905536,13194139533312⟩ = true := join_branches passed 8 ⟨12094627905536,13194139533312⟩ seg118 seg119
lemma seg29 : tree 10 ⟨10995116277760,13194139533312⟩ = true := join_branches passed 9 ⟨10995116277760,13194139533312⟩ seg58 seg59
lemma seg14 : tree 11 ⟨8796093022208,13194139533312⟩ = true := join_branches passed 10 ⟨8796093022208,13194139533312⟩ seg28 seg29
lemma seg240 : tree 7 ⟨13194139533312,13469017440256⟩ = true := join_branches passed 6 ⟨13194139533312,13469017440256⟩ seg480 seg481
lemma seg241 : tree 7 ⟨13469017440256,13743895347200⟩ = true := join_branches passed 6 ⟨13469017440256,13743895347200⟩ seg482 seg483
lemma seg120 : tree 8 ⟨13194139533312,13743895347200⟩ = true := join_branches passed 7 ⟨13194139533312,13743895347200⟩ seg240 seg241
lemma seg242 : tree 7 ⟨13743895347200,14018773254144⟩ = true := join_branches passed 6 ⟨13743895347200,14018773254144⟩ seg484 seg485
lemma seg243 : tree 7 ⟨14018773254144,14293651161088⟩ = true := join_branches passed 6 ⟨14018773254144,14293651161088⟩ seg486 seg487
lemma seg121 : tree 8 ⟨13743895347200,14293651161088⟩ = true := join_branches passed 7 ⟨13743895347200,14293651161088⟩ seg242 seg243
lemma seg60 : tree 9 ⟨13194139533312,14293651161088⟩ = true := join_branches passed 8 ⟨13194139533312,14293651161088⟩ seg120 seg121
lemma seg244 : tree 7 ⟨14293651161088,14568529068032⟩ = true := join_branches passed 6 ⟨14293651161088,14568529068032⟩ seg488 seg489
lemma seg245 : tree 7 ⟨14568529068032,14843406974976⟩ = true := join_branches passed 6 ⟨14568529068032,14843406974976⟩ seg490 seg491
lemma seg122 : tree 8 ⟨14293651161088,14843406974976⟩ = true := join_branches passed 7 ⟨14293651161088,14843406974976⟩ seg244 seg245
lemma seg246 : tree 7 ⟨14843406974976,15118284881920⟩ = true := join_branches passed 6 ⟨14843406974976,15118284881920⟩ seg492 seg493
lemma seg495 : tree 6 ⟨15255723835392,15393162788864⟩ = true := join_branches passed 5 ⟨15255723835392,15393162788864⟩ seg990 seg991
lemma seg247 : tree 7 ⟨15118284881920,15393162788864⟩ = true := join_branches passed 6 ⟨15118284881920,15393162788864⟩ seg494 seg495
lemma seg123 : tree 8 ⟨14843406974976,15393162788864⟩ = true := join_branches passed 7 ⟨14843406974976,15393162788864⟩ seg246 seg247
lemma seg61 : tree 9 ⟨14293651161088,15393162788864⟩ = true := join_branches passed 8 ⟨14293651161088,15393162788864⟩ seg122 seg123
lemma seg30 : tree 10 ⟨13194139533312,15393162788864⟩ = true := join_branches passed 9 ⟨13194139533312,15393162788864⟩ seg60 seg61
lemma seg496 : tree 6 ⟨15393162788864,15530601742336⟩ = true := join_branches passed 5 ⟨15393162788864,15530601742336⟩ seg992 seg993
lemma seg497 : tree 6 ⟨15530601742336,15668040695808⟩ = true := join_branches passed 5 ⟨15530601742336,15668040695808⟩ seg994 seg995
lemma seg248 : tree 7 ⟨15393162788864,15668040695808⟩ = true := join_branches passed 6 ⟨15393162788864,15668040695808⟩ seg496 seg497
lemma seg498 : tree 6 ⟨15668040695808,15805479649280⟩ = true := join_branches passed 5 ⟨15668040695808,15805479649280⟩ seg996 seg997
lemma seg499 : tree 6 ⟨15805479649280,15942918602752⟩ = true := join_branches passed 5 ⟨15805479649280,15942918602752⟩ seg998 seg999
lemma seg249 : tree 7 ⟨15668040695808,15942918602752⟩ = true := join_branches passed 6 ⟨15668040695808,15942918602752⟩ seg498 seg499
lemma seg124 : tree 8 ⟨15393162788864,15942918602752⟩ = true := join_branches passed 7 ⟨15393162788864,15942918602752⟩ seg248 seg249
lemma seg500 : tree 6 ⟨15942918602752,16080357556224⟩ = true := join_branches passed 5 ⟨15942918602752,16080357556224⟩ seg1000 seg1001
lemma seg501 : tree 6 ⟨16080357556224,16217796509696⟩ = true := join_branches passed 5 ⟨16080357556224,16217796509696⟩ seg1002 seg1003
lemma seg250 : tree 7 ⟨15942918602752,16217796509696⟩ = true := join_branches passed 6 ⟨15942918602752,16217796509696⟩ seg500 seg501
lemma seg502 : tree 6 ⟨16217796509696,16355235463168⟩ = true := join_branches passed 5 ⟨16217796509696,16355235463168⟩ seg1004 seg1005
lemma seg503 : tree 6 ⟨16355235463168,16492674416640⟩ = true := join_branches passed 5 ⟨16355235463168,16492674416640⟩ seg1006 seg1007
lemma seg251 : tree 7 ⟨16217796509696,16492674416640⟩ = true := join_branches passed 6 ⟨16217796509696,16492674416640⟩ seg502 seg503
lemma seg125 : tree 8 ⟨15942918602752,16492674416640⟩ = true := join_branches passed 7 ⟨15942918602752,16492674416640⟩ seg250 seg251
lemma seg62 : tree 9 ⟨15393162788864,16492674416640⟩ = true := join_branches passed 8 ⟨15393162788864,16492674416640⟩ seg124 seg125
lemma seg504 : tree 6 ⟨16492674416640,16630113370112⟩ = true := join_branches passed 5 ⟨16492674416640,16630113370112⟩ seg1008 seg1009
lemma seg505 : tree 6 ⟨16630113370112,16767552323584⟩ = true := join_branches passed 5 ⟨16630113370112,16767552323584⟩ seg1010 seg1011
lemma seg252 : tree 7 ⟨16492674416640,16767552323584⟩ = true := join_branches passed 6 ⟨16492674416640,16767552323584⟩ seg504 seg505
lemma seg506 : tree 6 ⟨16767552323584,16904991277056⟩ = true := join_branches passed 5 ⟨16767552323584,16904991277056⟩ seg1012 seg1013
lemma seg507 : tree 6 ⟨16904991277056,17042430230528⟩ = true := join_branches passed 5 ⟨16904991277056,17042430230528⟩ seg1014 seg1015
lemma seg253 : tree 7 ⟨16767552323584,17042430230528⟩ = true := join_branches passed 6 ⟨16767552323584,17042430230528⟩ seg506 seg507
lemma seg126 : tree 8 ⟨16492674416640,17042430230528⟩ = true := join_branches passed 7 ⟨16492674416640,17042430230528⟩ seg252 seg253
lemma seg1016 : tree 5 ⟨17042430230528,17111149707264⟩ = true := join_branches passed 4 ⟨17042430230528,17111149707264⟩ seg2032 seg2033
lemma seg1017 : tree 5 ⟨17111149707264,17179869184000⟩ = true := join_branches passed 4 ⟨17111149707264,17179869184000⟩ seg2034 seg2035
lemma seg508 : tree 6 ⟨17042430230528,17179869184000⟩ = true := join_branches passed 5 ⟨17042430230528,17179869184000⟩ seg1016 seg1017
lemma seg1018 : tree 5 ⟨17179869184000,17248588660736⟩ = true := join_branches passed 4 ⟨17179869184000,17248588660736⟩ seg2036 seg2037
lemma seg1019 : tree 5 ⟨17248588660736,17317308137472⟩ = true := join_branches passed 4 ⟨17248588660736,17317308137472⟩ seg2038 seg2039
lemma seg509 : tree 6 ⟨17179869184000,17317308137472⟩ = true := join_branches passed 5 ⟨17179869184000,17317308137472⟩ seg1018 seg1019
lemma seg254 : tree 7 ⟨17042430230528,17317308137472⟩ = true := join_branches passed 6 ⟨17042430230528,17317308137472⟩ seg508 seg509
lemma seg1020 : tree 5 ⟨17317308137472,17386027614208⟩ = true := join_branches passed 4 ⟨17317308137472,17386027614208⟩ seg2040 seg2041
lemma seg1021 : tree 5 ⟨17386027614208,17454747090944⟩ = true := join_branches passed 4 ⟨17386027614208,17454747090944⟩ seg2042 seg2043
lemma seg510 : tree 6 ⟨17317308137472,17454747090944⟩ = true := join_branches passed 5 ⟨17317308137472,17454747090944⟩ seg1020 seg1021
lemma seg1022 : tree 5 ⟨17454747090944,17523466567680⟩ = true := join_branches passed 4 ⟨17454747090944,17523466567680⟩ seg2044 seg2045
lemma seg1023 : tree 5 ⟨17523466567680,17592186044416⟩ = true := join_branches passed 4 ⟨17523466567680,17592186044416⟩ seg2046 seg2047
lemma seg511 : tree 6 ⟨17454747090944,17592186044416⟩ = true := join_branches passed 5 ⟨17454747090944,17592186044416⟩ seg1022 seg1023
lemma seg255 : tree 7 ⟨17317308137472,17592186044416⟩ = true := join_branches passed 6 ⟨17317308137472,17592186044416⟩ seg510 seg511
lemma seg127 : tree 8 ⟨17042430230528,17592186044416⟩ = true := join_branches passed 7 ⟨17042430230528,17592186044416⟩ seg254 seg255
lemma seg63 : tree 9 ⟨16492674416640,17592186044416⟩ = true := join_branches passed 8 ⟨16492674416640,17592186044416⟩ seg126 seg127
lemma seg31 : tree 10 ⟨15393162788864,17592186044416⟩ = true := join_branches passed 9 ⟨15393162788864,17592186044416⟩ seg62 seg63
lemma seg15 : tree 11 ⟨13194139533312,17592186044416⟩ = true := join_branches passed 10 ⟨13194139533312,17592186044416⟩ seg30 seg31
lemma seg7 : tree 12 ⟨8796093022208,17592186044416⟩ = true := join_branches passed 11 ⟨8796093022208,17592186044416⟩ seg14 seg15
lemma seg3 : tree 13 ⟨0,17592186044416⟩ = true := join_branches passed 12 ⟨0,17592186044416⟩ seg6 seg7
lemma seg1 : tree 14 ⟨-17592186044416,17592186044416⟩ = true := join_branches passed 13 ⟨-17592186044416,17592186044416⟩ seg2 seg3
end OMA.A096732Interval
end

section
namespace OMA.A096732Interval
lemma certified_modulus {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (circle : y*y=1-x*x) : (1001/2000:ℝ)^2 < (realTrace x y).q * Real.exp (2*(realTrace x y).re) := by
  apply tree_covers passed (P := fun t => |t| ≤ 1 → y*y=1-t*t →
      (1001/2000:ℝ)^2 < (realTrace t y).q*Real.exp (2*(realTrace t y).re))
    (fun b z h hm hz eqn => trace_sound hm hz hy eqn h) 14 ⟨-Q,Q⟩ x seg1 _ hx circle
  obtain ⟨hl,hh⟩ := abs_le.mp hx
  change ((-Q:ℤ):ℝ) ≤ x*Q ∧ x*Q ≤ (Q:ℝ)
  norm_num [Q] at * <;> constructor <;> linarith
end OMA.A096732Interval
end

section
namespace OMA.A096732Interval
open Real
noncomputable def gamma (t : ℝ) : ℂ :=
    ((Real.exp (-cos t):ℝ):ℂ) * Complex.exp (((t+sin t:ℝ):ℂ)*Complex.I)
noncomputable def mob (u : ℂ) : ℂ := u/(1-(2/5:ℂ)*u)
noncomputable def pol (z : ℂ) : ℂ := 27*z/64-3*z^2/16+5*z^3/128
noncomputable def chart (u : ℂ) := mob u * Complex.exp (pol (mob u))

lemma gamma_norm (t : ℝ) : ‖gamma t‖=Real.exp (-cos t) := by
  rw [gamma,norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Complex.norm_exp]
  simp only [Complex.mul_I_re,Complex.ofReal_im, neg_zero,Real.exp_zero,mul_one]
lemma gamma_re (t : ℝ) : (gamma t).re=(realTrace (cos t) (sin t)).u := by
  have hs : sin t * Real.sinc (sin t) = sin (sin t) := by
    by_cases h : sin t=0
    · simp [h]
    · rw [Real.sinc_of_ne_zero h]; field_simp
  have rr (s : ℝ) : (Complex.exp ((s:ℂ)*Complex.I)).re = cos s := by
    rw [Complex.exp_mul_I,Complex.add_re,Complex.mul_I_re,← Complex.ofReal_sin,←Complex.ofReal_cos]
    simp only [Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero]
  rw [gamma,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,rr,Real.cos_add]
  change _ = Real.exp (-cos t)*(cos t*cos (sin t)-sin t*sin t*sinc (sin t))
  rw [mul_assoc (sin t),hs]

lemma den_norm (t : ℝ) :
    Complex.normSq (1-(2/5:ℂ)*gamma t) = (realTrace (cos t) (sin t)).den := by
  have h := Complex.sq_norm (gamma t)
  rw [gamma_norm] at h
  simp only [Complex.normSq_apply] at h
  change _ = 1-2*(2/5)*(realTrace (cos t) (sin t)).u+(2/5)*(2/5)*(Real.exp (-cos t)*Real.exp (-cos t))
  rw [←gamma_re]
  norm_num [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  nlinarith only [h]

lemma mob_norm (t : ℝ) : Complex.normSq (mob (gamma t))=(realTrace (cos t) (sin t)).q := by
  rw [mob,Complex.normSq_div,←Complex.sq_norm,gamma_norm,den_norm]
  simp [realTrace,sq]

lemma mob_re (t : ℝ) : (mob (gamma t)).re = (realTrace (cos t) (sin t)).p := by
  have h := Complex.sq_norm (gamma t)
  rw [gamma_norm] at h
  simp only [Complex.normSq_apply] at h
  rw [mob,Complex.div_re, den_norm,←add_div]
  apply congrArg (fun x : ℝ => x/(realTrace (cos t) (sin t)).den)
  change _ = (realTrace (cos t) (sin t)).u-2/5*(Real.exp (-cos t)*Real.exp (-cos t))
  rw [←gamma_re]
  norm_num [Complex.mul_re,Complex.mul_im]
  nlinarith only [h]

lemma poly_re (t : ℝ) : (pol (mob (gamma t))).re = (realTrace (cos t) (sin t)).re := by
  let z := mob (gamma t)
  have h := mob_norm t
  have hp := mob_re t
  change (pol z).re = _
  change _ = 27/64*(realTrace (cos t) (sin t)).p+(-3/16)*(2*(realTrace (cos t) (sin t)).p*(realTrace (cos t) (sin t)).p-(realTrace (cos t) (sin t)).q)+5/128*(4*(realTrace (cos t) (sin t)).p*(realTrace (cos t) (sin t)).p*(realTrace (cos t) (sin t)).p-3*(realTrace (cos t) (sin t)).p*(realTrace (cos t) (sin t)).q)
  rw [←hp,←h]
  change (pol z).re = 27/64*z.re+(-3/16)*(2*z.re*z.re-Complex.normSq z)+5/128*(4*z.re*z.re*z.re-3*z.re*Complex.normSq z)
  norm_num [pol,Complex.normSq_apply,Complex.div_re,Complex.mul_re,Complex.mul_im,pow_succ]
  ring

lemma chart_boundary (t : ℝ) : (1001/2000:ℝ) < ‖chart (gamma t)‖ := by
  have h := certified_modulus (abs_cos_le_one t) (abs_sin_le_one t)
    (show sin t*sin t=1-cos t*cos t by nlinarith [sin_sq_add_cos_sq t])
  have eqn : ‖chart (gamma t)‖^2 = (realTrace (cos t) (sin t)).q * Real.exp (2*(realTrace (cos t) (sin t)).re) := by
    rw [chart,norm_mul,mul_pow,Complex.sq_norm,mob_norm,Complex.norm_exp,poly_re]
    rw [show ∀ x : ℝ, (Real.exp x)^2=Real.exp (2*x) from fun x => by rw [two_mul,Real.exp_add,sq]]
  rw [←eqn] at h
  nlinarith [norm_nonneg (chart (gamma t))]
end OMA.A096732Interval
end

section
namespace OMA.A096732Domain
open Real Set OMA.A096732Interval
lemma symm_zero : P.symm 0=0 := P.symm_apply_eq.mpr P_zero.symm
lemma symm_neg (a : ℝ) : P.symm (-a) = -P.symm a := by
  apply P.injective
  rw [P.apply_symm_apply,P_neg,P.apply_symm_apply]
lemma symm_abs (a : ℝ) : P.symm |a|=|P.symm a| := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h,abs_of_nonneg (by simpa [symm_zero] using P.symm.monotone h)]
  · rw [abs_of_nonpos h,symm_neg,abs_of_nonpos (by simpa [symm_zero] using P.symm.monotone h)]
lemma boundary_param {z : ℂ} (hz : z ∈ closure Domain) (hd : z ∉ Domain) :
    ∃ t : ℝ, gamma t=z := by
  have nz : z ≠ 0 := by rintro rfl; exact hd zero_mem
  let t := P.symm z.arg
  refine ⟨t,?_⟩
  have phase_eq : t+sin t=z.arg := P.apply_symm_apply _
  have radial : ‖z‖ = exp (-cos t) := by
    rw [radius_boundary hz hd,radius_arg nz,symm_abs,cos_abs]
  rw [gamma,phase_eq,←radial,Complex.norm_mul_exp_arg_mul_I]
lemma domain_chart_bound {z : ℂ} (hz : z ∈ closure Domain) (hd : z ∉ Domain) :
    (1001/2000:ℝ) < ‖chart z‖ := by
  obtain ⟨t,rfl⟩ := boundary_param hz hd
  exact chart_boundary t
end OMA.A096732Domain
end

section
namespace OMA.T70TerraRoots

def p (x : ℝ) : ℝ := 15*x^3-48*x^2+54*x+128
def q (x : ℝ) : ℝ := 150*x^3-480*x^2+519*x-376

lemma p_strict : StrictMono p := by
  intro x y hxy
  have hp : 0 < 15*(y+x/2-8/5)^2+(45/4:ℝ)*(x-16/15)^2+14/5 := by positivity
  have hm := mul_pos (sub_pos.mpr hxy) hp
  have hid : p y-p x = (y-x)*(15*(y+x/2-8/5)^2+(45/4:ℝ)*(x-16/15)^2+14/5) := by unfold p; ring
  linarith

lemma q_strict : StrictMono q := by
  intro x y hxy
  have hp : 0 < 150*(y+x/2-8/5)^2+(450/4:ℝ)*(x-16/15)^2+7 := by positivity
  have hm := mul_pos (sub_pos.mpr hxy) hp
  have hid : q y-q x = (y-x)*(150*(y+x/2-8/5)^2+(450/4:ℝ)*(x-16/15)^2+7) := by unfold q; ring
  linarith

lemma real_root_bounds (x : ℝ) (hx : p x = 0) :
    -(132/125:ℝ) ≤ x ∧ x ≤ -(1053/1000:ℝ) := by
  have h1 : p (-(132/125:ℝ)) < 0 := by norm_num [p]
  have h2 : 0 < p (-(1053/1000:ℝ)) := by norm_num [p]
  constructor
  · by_contra hn
    have h := p_strict (lt_of_not_ge hn)
    linarith
  · by_contra hn
    have h := p_strict (lt_of_not_ge hn)
    linarith

lemma complex_real_bounds (x : ℝ) (hx : q x = 0) :
    (1063/500:ℝ) ≤ x ∧ x ≤ (2129/1000:ℝ) := by
  have h1 : q (1063/500:ℝ) < 0 := by norm_num [q]
  have h2 : 0 < q (2129/1000:ℝ) := by norm_num [q]
  constructor
  · by_contra hn
    have h := q_strict (lt_of_not_ge hn)
    linarith
  · by_contra hn
    have h := q_strict (lt_of_not_ge hn)
    linarith
lemma roots_split (z : ℂ) (hz : 15*z^3-48*z^2+54*z+128=0) :
    (-(132/125:ℝ) ≤ z.re ∧ z.re ≤ -(1053/1000:ℝ) ∧ z.im = 0) ∨
    ((1063/500:ℝ) ≤ z.re ∧ z.re ≤ (2129/1000:ℝ) ∧ 3 ≤ z.im^2) := by
  have hre : 15*z.re^3-48*z.re^2-45*z.re*z.im^2+54*z.re+48*z.im^2+128=0 := by
    have h := congrArg Complex.re hz
    norm_num [Complex.mul_re, Complex.mul_im, pow_succ] at h
    nlinarith
  have him : z.im * (45*z.re^2-96*z.re-15*z.im^2+54)=0 := by
    have h := congrArg Complex.im hz
    norm_num [Complex.mul_re, Complex.mul_im, pow_succ] at h
    nlinarith
  rcases mul_eq_zero.mp him with hy | hy
  · have hp : p z.re = 0 := by unfold p; rw [hy] at hre; nlinarith
    obtain ⟨h1,h2⟩ := real_root_bounds z.re hp
    exact Or.inl ⟨h1,h2,hy⟩
  · have hxy := congrArg (fun a : ℝ => z.re*a) hy
    have hq : q z.re = 0 := by unfold q; nlinarith
    obtain ⟨h1,h2⟩ := complex_real_bounds z.re hq
    have hy2 : 3 ≤ z.im^2 := by nlinarith [sq_nonneg (z.re- (1063/500:ℝ))]
    exact Or.inr ⟨h1,h2,hy2⟩

noncomputable def P (z : ℂ) : ℂ := 27*z/64-3*z^2/16+5*z^3/128

lemma p_real_at_root (z : ℂ) (hz : 15*z^3-48*z^2+54*z+128=0) :
    (P z).re = (9/32:ℝ)*z.re - (z.re^2-z.im^2)/16 - 1/3 := by
  have heq : P z = 9*z/32-z^2/16-1/3 := by
    unfold P
    linear_combination (1/384 : ℂ)*hz
  rw [heq]
  norm_num [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, pow_succ]
  ring

lemma exp_lower : (15299/16000:ℝ)^16 ≤ Real.exp (-(701/1000:ℝ)) := by
  have he := Real.add_one_le_exp (-(701/16000:ℝ))
  have he' : (15299/16000:ℝ) ≤ Real.exp (-(701/16000:ℝ)) := by linarith
  have hp := pow_le_pow_left₀ (show (0:ℝ) ≤ 15299/16000 by norm_num) he' 16
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp ⊢
  exact hp

lemma critical_value_bound (z : ℂ) (hz : 15*z^3-48*z^2+54*z+128=0) :
    (1001/2000:ℝ) < ‖z * Complex.exp (P z)‖ := by
  rw [Complex.norm_mul, Complex.norm_exp]
  have hp := p_real_at_root z hz
  have hzbound := Complex.abs_re_le_norm z
  rcases roots_split z hz with ⟨hlo,hhi,him⟩ | ⟨hlo,hhi,him⟩
  · have hnorm : (1053/1000:ℝ) ≤ ‖z‖ := by
      rw [abs_of_nonpos (by linarith : z.re ≤ 0)] at hzbound
      linarith
    have hprod : 0 ≤ (z.re+(132/125:ℝ))*((132/125:ℝ)-z.re) := mul_nonneg (by linarith) (by linarith)
    have hP : -(701/1000:ℝ) ≤ (P z).re := by rw [hp,him]; nlinarith
    have he : Real.exp (-(701/1000:ℝ)) ≤ Real.exp (P z).re := Real.exp_le_exp.mpr hP
    have hepos : 0 ≤ Real.exp (P z).re := le_of_lt (Real.exp_pos _)
    have hmul : (1053/1000:ℝ)*((15299/16000:ℝ)^16) ≤ ‖z‖ * Real.exp (P z).re :=
      mul_le_mul hnorm (exp_lower.trans he) (by positivity) (by norm_num)
    have hr : (1001/2000:ℝ) < (1053/1000:ℝ)*((15299/16000:ℝ)^16) := by norm_num
    exact lt_of_lt_of_le hr hmul
  · have hnorm : (1063/500:ℝ) ≤ ‖z‖ := by
      have ha := le_abs_self z.re
      linarith
    have hprod : 0 ≤ (z.re-(1063/500:ℝ))*((2129/1000:ℝ)-z.re) := mul_nonneg (by linarith) (by linarith)
    have hP : 0 ≤ (P z).re := by rw [hp]; nlinarith
    have he : (1:ℝ) ≤ Real.exp (P z).re := by
      have h := Real.add_one_le_exp (P z).re
      linarith
    have hm : (1063/500:ℝ) ≤ ‖z‖ * Real.exp (P z).re := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hnorm) (sub_nonneg.mpr he)]
    linarith
end OMA.T70TerraRoots
end

section
open Set
namespace OMA.T70TerraLift

lemma disk_inverse_branch (E : Type*) [TopologicalSpace E]
    (f : E → ℂ) (R : ℝ) (hR : 0 < R)
    (hcover : IsCoveringMapOn f (Metric.ball (0:ℂ) R))
    (e₀ : E) (hzero : f e₀ = 0) :
    ∃ F : C(Metric.ball (0:ℂ) R, E),
      F ⟨0, by simpa using hR⟩ = e₀ ∧ ∀ z, f (F z) = z := by
  letI : ContractibleSpace (Metric.ball (0:ℂ) R) := Metric.contractibleSpace_ball hR
  letI : SimplyConnectedSpace (Metric.ball (0:ℂ) R) := inferInstance
  letI : LocallyPathConnectedSpace (Metric.ball (0:ℂ) R) := Metric.isOpen_ball.locallyPathConnectedSpace
  let incl : C(Metric.ball (0:ℂ) R, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  let z₀ : Metric.ball (0:ℂ) R := ⟨0, by simpa using hR⟩
  obtain ⟨F, ⟨hF, hcomp⟩, _⟩ :=
    hcover.existsUnique_continuousMap_lifts incl (a₀ := z₀) (e₀ := e₀)
      (by simpa [incl,z₀] using hzero) (fun z => z.property)
  refine ⟨F, hF, ?_⟩
  intro z
  have h := congrFun hcomp z
  simpa [incl, Function.comp_def] using h

lemma disk_inverse_branch_of_compact_local
    (E : Type*) [TopologicalSpace E] [T2Space E] [CompactSpace E]
    (f : E → ℂ) (R : ℝ) (hR : 0 < R) (hf : Continuous f)
    (hlocal : IsLocalHomeomorphOn f (f ⁻¹' Metric.ball (0:ℂ) R))
    (e₀ : E) (hzero : f e₀ = 0) :
    ∃ F : C(Metric.ball (0:ℂ) R, E),
      F ⟨0, by simpa using hR⟩ = e₀ ∧ ∀ z, f (F z) = z := by
  have hcover : IsCoveringMapOn f (Metric.ball (0:ℂ) R) :=
    IsCoveringMapOn.of_isLocalHomeomorphOn hf hlocal
  exact disk_inverse_branch E f R hR hcover e₀ hzero

lemma inverse_holomorphic_on_open (S : Set ℂ) (f g : ℂ → ℂ)
    (hopen : IsOpen S) (hg : ContinuousOn g S)
    (hfg : ∀ z ∈ S, f (g z) = z)
    (hderiv : ∀ z ∈ S, ∃ d : ℂ, HasDerivAt f d (g z) ∧ d ≠ 0) :
    DifferentiableOn ℂ g S := by
  intro z hz
  obtain ⟨d,hd,hne⟩ := hderiv z hz
  have hc : ContinuousAt g z := hg.continuousAt (hopen.mem_nhds hz)
  have hl : ∀ᶠ x in nhds z, f (g x) = x := by
    filter_upwards [hopen.mem_nhds hz] with x hx
    exact hfg x hx
  exact (hd.of_local_left_inverse hc hne hl).differentiableAt.differentiableWithinAt
end OMA.T70TerraLift
end

section
open Set Topology
namespace OMA.T70TerraRestricted

lemma local_on_closure {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (D : Set X) (f : X → Y) (hD : IsOpen D)
    (hf : IsLocalHomeomorphOn f D) :
    IsLocalHomeomorphOn (fun x : closure D => f x.1) ((Subtype.val : closure D → X) ⁻¹' D) := by
  let inc : D → closure D := Set.inclusion subset_closure
  have hval : IsLocalHomeomorph (Subtype.val : D → X) := hD.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hinc : IsLocalHomeomorph inc := by
    apply Topology.IsOpenEmbedding.isLocalHomeomorph
    apply Topology.IsOpenEmbedding.inclusion
    exact hD.preimage continuous_subtype_val
  have hcomp : IsLocalHomeomorphOn (fun x : D => f x.1) Set.univ := by
    apply hf.comp hval.isLocalHomeomorphOn
    intro x hx
    exact x.property
  change IsLocalHomeomorphOn ((fun x : closure D => f x.1) ∘ inc) Set.univ at hcomp
  have hout := hcomp.of_comp_right hinc.isLocalHomeomorphOn
  apply hout.mono
  intro x hx
  exact ⟨⟨x.1,hx⟩, Set.mem_univ _, Subtype.ext rfl⟩
lemma local_on_closure_subset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (D E : Set X) (f : X → Y) (hD : IsOpen D) (hED : E ⊆ D)
    (hf : IsLocalHomeomorphOn f E) :
    IsLocalHomeomorphOn (fun x : closure D => f x.1) ((Subtype.val : closure D → X) ⁻¹' E) := by
  let inc : D → closure D := Set.inclusion subset_closure
  have hval : IsLocalHomeomorph (Subtype.val : D → X) := hD.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hinc : IsLocalHomeomorph inc := by
    apply Topology.IsOpenEmbedding.isLocalHomeomorph
    apply Topology.IsOpenEmbedding.inclusion
    exact hD.preimage continuous_subtype_val
  have hcomp : IsLocalHomeomorphOn (fun x : D => f x.1) ((Subtype.val : D → X) ⁻¹' E) := by
    apply hf.comp hval.isLocalHomeomorphOn
    intro x hx
    exact hx
  change IsLocalHomeomorphOn ((fun x : closure D => f x.1) ∘ inc) _ at hcomp
  have hout := hcomp.of_comp_right hinc.isLocalHomeomorphOn
  apply hout.mono
  intro x hx
  exact ⟨⟨x.1,hED hx⟩, hx, Subtype.ext rfl⟩
end OMA.T70TerraRestricted
end

section
open Set Topology
namespace OMA.T70TerraDisk
open OMA.T70TerraRoots

noncomputable def ψ (u : ℂ) : ℂ := u/(1-(2/5:ℂ)*u)
noncomputable def H (u : ℂ) : ℂ := ψ u * Complex.exp (P (ψ u))

lemma P_hasDeriv (z : ℂ) : HasDerivAt P ((27/64:ℂ)-(3/8)*z+(15/128)*z^2) z := by
  have h1 : HasDerivAt (fun z : ℂ => (27/64:ℂ)*z) (27/64) z := by simpa using (hasDerivAt_id z).const_mul (27/64:ℂ)
  have h2 : HasDerivAt (fun z : ℂ => (3/16:ℂ)*z^2) ((3/16:ℂ)*2*z) z := by
    simpa [mul_assoc] using ((hasDerivAt_id z).pow 2).const_mul (3/16:ℂ)
  have h3 : HasDerivAt (fun z : ℂ => (5/128:ℂ)*z^3) ((5/128:ℂ)*3*z^2) z := by
    simpa [mul_assoc] using ((hasDerivAt_id z).pow 3).const_mul (5/128:ℂ)
  have heq : P = (fun z : ℂ => (27/64:ℂ)*z) - (fun z : ℂ => (3/16:ℂ)*z^2) + (fun z : ℂ => (5/128:ℂ)*z^3) := by
    funext x
    dsimp [P]
    ring
  have hval : (27/64:ℂ)-(3/8)*z+(15/128)*z^2 = (27/64:ℂ)-(3/16)*2*z+(5/128)*3*z^2 := by ring
  rw [heq,hval]
  exact (h1.sub h2).add h3

noncomputable def base (z : ℂ) : ℂ := z * Complex.exp (P z)
noncomputable def cubic (z : ℂ) : ℂ := 15*z^3-48*z^2+54*z+128

lemma base_hasDeriv (z : ℂ) :
    HasDerivAt base (Complex.exp (P z) * (cubic z / 128)) z := by
  have h := (hasDerivAt_id z).mul (P_hasDeriv z).cexp
  have heq : base = fun x => x * Complex.exp (P x) := rfl
  have hd : Complex.exp (P z) * (cubic z / 128) =
      1 * Complex.exp (P z) + z * (Complex.exp (P z) * ((27/64:ℂ)-(3/8)*z+(15/128)*z^2)) := by
    dsimp [cubic]
    ring
  rw [heq,hd]
  exact h

lemma psi_hasDeriv (u : ℂ) (hu : 1-(2/5:ℂ)*u ≠ 0) :
    HasDerivAt ψ ((1-(2/5:ℂ)*u)^2)⁻¹ u := by
  have hden : HasDerivAt (fun x : ℂ => 1-(2/5:ℂ)*x) (-(2/5:ℂ)) u := by
    have heq : (fun x : ℂ => 1-(2/5:ℂ)*x) = (fun _ : ℂ => 1) - (fun x : ℂ => (2/5:ℂ)*x) := rfl
    rw [heq]
    simpa using (hasDerivAt_const u (1:ℂ)).sub ((hasDerivAt_id u).const_mul (2/5:ℂ))
  have h := (hasDerivAt_id u).div hden hu
  have hd : ((1-(2/5:ℂ)*u)^2)⁻¹ =
      (1*(1-(2/5:ℂ)*u)-u*(-(2/5:ℂ)))/(1-(2/5:ℂ)*u)^2 := by
    field_simp
    ring
  rw [show ψ = (fun x : ℂ => x/(1-(2/5:ℂ)*x)) by rfl, hd]
  exact h

lemma H_hasDeriv (u : ℂ) (hu : 1-(2/5:ℂ)*u ≠ 0) :
    HasDerivAt H (Complex.exp (P (ψ u)) * (cubic (ψ u) / 128) * ((1-(2/5:ℂ)*u)^2)⁻¹) u := by
  exact (base_hasDeriv (ψ u)).comp u (psi_hasDeriv u hu)

lemma noncritical_below (u : ℂ) (hu : 1-(2/5:ℂ)*u ≠ 0)
    (hsmall : ‖H u‖ < (1001/2000:ℝ)) :
    ∃ d : ℂ, HasDerivAt H d u ∧ d ≠ 0 := by
  have hc : cubic (ψ u) ≠ 0 := by
    intro hzero
    have hb := critical_value_bound (ψ u) hzero
    exact (not_lt_of_ge hsmall.le) hb
  refine ⟨_, H_hasDeriv u hu, ?_⟩
  apply mul_ne_zero
  · apply mul_ne_zero (Complex.exp_ne_zero _)
    exact div_ne_zero hc (by norm_num)
  · exact inv_ne_zero (pow_ne_zero 2 hu)
lemma H_analytic (u : ℂ) (hu : 1-(2/5:ℂ)*u ≠ 0) : AnalyticAt ℂ H u := by
  unfold H ψ P
  fun_prop

lemma H_local (u : ℂ) (hu : 1-(2/5:ℂ)*u ≠ 0)
    (hsmall : ‖H u‖ < (1001/2000:ℝ)) :
    IsLocalHomeomorphOn H {u} := by
  intro x hx
  have hx : x=u := by simpa using hx
  subst x
  obtain ⟨d,hd,hne⟩ := noncritical_below u hu hsmall
  have hs := (H_analytic u hu).hasStrictDerivAt
  rw [hd.deriv] at hs
  exact ⟨_, (hs.hasStrictFDerivAt_equiv hne).mem_toOpenPartialHomeomorph_source, by simp⟩

lemma concrete_inverse (D : Set ℂ)
    (hcompact : IsCompact (closure D)) (hopen : IsOpen D) (hzero : (0:ℂ) ∈ D)
    (hpole : ∀ u ∈ closure D, 1-(2/5:ℂ)*u ≠ 0)
    (hboundary : ∀ u ∈ closure D, u ∉ D → (1001/2000:ℝ) ≤ ‖H u‖) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 (1001/2000:ℝ)) ∧
      g 0 = 0 ∧ (∀ z ∈ Metric.ball 0 (1001/2000:ℝ), H (g z)=z) ∧
      MapsTo g (Metric.ball 0 (1001/2000:ℝ)) D ∧ HasDerivAt g 1 0 := by
  classical
  let S : Set ℂ := Metric.ball 0 (1001/2000:ℝ)
  let E : Set ℂ := D ∩ H ⁻¹' S
  have hE : IsLocalHomeomorphOn H E := by
    intro u hu
    have hsmall : ‖H u‖ < (1001/2000:ℝ) := by simpa [S, Metric.mem_ball, dist_zero_right] using hu.2
    exact H_local u (hpole u (subset_closure hu.1)) hsmall u (by simp)
  have hr := OMA.T70TerraRestricted.local_on_closure_subset D E H hopen inter_subset_left hE
  have hlocal : IsLocalHomeomorphOn (fun x : closure D => H x.1)
      ((fun x : closure D => H x.1) ⁻¹' S) := by
    apply hr.mono
    intro x hx
    change x.1 ∈ E
    refine ⟨?_,hx⟩
    by_contra hn
    have hb := hboundary x x.2 hn
    have hs : ‖H x‖ < (1001/2000:ℝ) := by simpa [S, Metric.mem_ball, dist_zero_right] using hx
    linarith
  have hcont : Continuous (fun x : closure D => H x.1) := by
    have hc : ContinuousOn H (closure D) := by
      intro x hx
      exact (H_analytic x (hpole x hx)).continuousAt.continuousWithinAt
    exact continuousOn_iff_continuous_domRestrict.mp hc
  letI : CompactSpace (closure D) := isCompact_iff_compactSpace.mp hcompact
  let e₀ : closure D := ⟨0,subset_closure hzero⟩
  have hH0 : H 0 = 0 := by simp [H,ψ]
  obtain ⟨F,hF,hHF⟩ := OMA.T70TerraLift.disk_inverse_branch_of_compact_local
    (closure D) (fun x => H x.1) (1001/2000:ℝ) (by norm_num) hcont hlocal e₀ (by simpa [e₀] using hH0)
  let g : ℂ → ℂ := fun z => if hz : z ∈ S then (F ⟨z,hz⟩).1 else 0
  have hg0 : g 0 = 0 := by
    have hz : (0:ℂ) ∈ S := by simp [S]
    simp only [g, hz, dif_pos]
    have hv := congrArg Subtype.val hF
    simpa [e₀] using hv
  have hfg : ∀ z ∈ S, H (g z)=z := by
    intro z hz
    simpa [g,hz] using hHF ⟨z,hz⟩
  have hgc : ContinuousOn g S := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : S.domRestrict g = (fun z : S => (F z).1) := by
      funext z
      simp [g,z.property]
    rw [heq]
    exact continuous_subtype_val.comp F.continuous
  have hmap : MapsTo g S D := by
    intro z hz
    have hmem : g z ∈ closure D := by simpa [g,hz] using (F ⟨z,hz⟩).2
    by_contra hn
    have hb := hboundary (g z) hmem hn
    rw [hfg z hz] at hb
    have hs : ‖z‖ < (1001/2000:ℝ) := by simpa [S, Metric.mem_ball, dist_zero_right] using hz
    linarith
  have hgder : ∀ z ∈ S, ∃ d : ℂ, HasDerivAt H d (g z) ∧ d ≠ 0 := by
    intro z hz
    have hmem : g z ∈ closure D := by simpa [g,hz] using (F ⟨z,hz⟩).2
    have hs : ‖H (g z)‖ < (1001/2000:ℝ) := by
      rw [hfg z hz]
      simpa [S, Metric.mem_ball, dist_zero_right] using hz
    exact noncritical_below (g z) (hpole (g z) hmem) hs
  have hdiff : DifferentiableOn ℂ g S :=
    OMA.T70TerraLift.inverse_holomorphic_on_open S H g Metric.isOpen_ball hgc hfg hgder
  have hz : (0:ℂ) ∈ S := by simp [S]
  have hgcont : ContinuousAt g 0 := hgc.continuousAt (Metric.isOpen_ball.mem_nhds hz)
  have hid : ∀ᶠ x in nhds (0:ℂ), H (g x)=x := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with x hx
    exact hfg x hx
  have hHder : HasDerivAt H 1 0 := by
    have h := H_hasDeriv 0 (by norm_num)
    simpa [ψ,P,cubic] using h
  have hgder0 : HasDerivAt g 1 0 := by
    have h := (show HasDerivAt H 1 (g 0) by simpa [hg0] using hHder).of_local_left_inverse hgcont (by norm_num) hid
    simpa using h
  exact ⟨g,hdiff,hg0,hfg,hmap,hgder0⟩
end OMA.T70TerraDisk
end

section
namespace OMA.A096732Domain
open Set OMA.T70TerraDisk OMA.A096732Interval
lemma disk_chart_exists :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 (1001/2000:ℝ)) ∧
      g 0 = 0 ∧ (∀ z ∈ Metric.ball 0 (1001/2000:ℝ), H (g z)=z) ∧
      MapsTo g (Metric.ball 0 (1001/2000:ℝ)) Domain ∧ HasDerivAt g 1 0 := by
  obtain ⟨g,hg,hz,h₁,h₂,h₃⟩ := concrete_inverse Domain domain_compact domain_open zero_mem
    (fun _ h => pole_avoided h) (fun _ hz hd => (domain_chart_bound hz hd).le)
  exact ⟨g,hg,hz,h₁,h₂,h₃⟩
end OMA.A096732Domain
end

section
namespace OMA.T70Sol

open Set Filter Topology

lemma extend_lift_in_chart {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E→X} {γ : ℝ→X} (hγ : Continuous γ)
    {a b : ℝ} (ha : 0≤a) (_hab : a≤b)
    {G : ℝ→E} (hG : ContinuousOn G (Icc 0 a))
    (hmap : ∀ s∈Icc 0 a, f (G s)=γ s)
    (e : OpenPartialHomeomorph E X) (he : (e : E→X)=f)
    (hs : G a∈e.source) (ht : MapsTo γ (Icc a b) e.target) :
    ∃ L : ℝ→E, ContinuousOn L (Icc 0 b) ∧ L 0=G 0 ∧
      ∀ s∈Icc 0 b, f (L s)=γ s := by
  classical
  let L := fun s => if s≤a then G s else e.symm (γ s)
  have h0 : ContinuousOn L (Icc 0 a) := hG.congr (fun s hs=>if_pos hs.2)
  have h1 : ContinuousOn L (Icc a b) := by
    apply (e.continuousOn_invFun.comp hγ.continuousOn ht).congr
    intro s hst
    dsimp [L]
    split_ifs with hle
    · have : s=a := le_antisymm hle hst.1
      subst s
      rw [←hmap a ⟨ha,le_rfl⟩,←he,e.left_inv hs]
    · rfl
  refine ⟨L,(h0.union_of_isClosed h1 isClosed_Icc isClosed_Icc).mono ?_,
    if_pos ha,?_⟩
  · intro s hst
    rcases le_total s a with h | h
    · exact Or.inl ⟨hst.1,h⟩
    · exact Or.inr ⟨h,hst.2⟩
  · intro s hst
    dsimp [L]
    split_ifs with hle
    · exact hmap s ⟨hst.1,hle⟩
    · rw [←he,e.right_inv (ht ⟨le_of_not_ge hle,hst.2⟩)]

lemma interval_lift_of_bounded_prefixes
    {E X : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [TopologicalSpace X] [T2Space X] {f : E→X} (hf : Continuous f)
    {γ : ℝ→X} (hγ : Continuous γ) (e₀ : E) (hz : f e₀=γ 0)
    (charts : ∀ t∈Icc (0:ℝ) 1, ∀ x, f x=γ t →
      ∃ e : OpenPartialHomeomorph E X, (e : E→X)=f ∧ x∈e.source)
    (cap : ∃ M : ℝ, ∀ t∈Icc (0:ℝ) 1, ∀ G : ℝ→E,
      ContinuousOn G (Icc 0 t) → G 0=e₀ →
      (∀ s∈Icc 0 t, f (G s)=γ s) → ‖G t‖≤M) :
    ∃ G : ℝ→E, ContinuousOn G (Icc 0 1) ∧ G 0=e₀ ∧
      ∀ s∈Icc 0 1, f (G s)=γ s := by
  let S := {t∈Icc (0:ℝ) 1 | ∃ G : ℝ→E, ContinuousOn G (Icc 0 t) ∧
    G 0=e₀ ∧ ∀ s∈Icc 0 t, f (G s)=γ s}
  have zero : 0∈S := by
    refine ⟨⟨le_rfl,zero_le_one⟩,fun _=>e₀,continuousOn_const,rfl,?_⟩
    simpa using hz
  have bdd : BddAbove S := ⟨1,fun x hx=>hx.1.2⟩
  let τ := sSup S
  have hτ : τ∈Icc (0:ℝ) 1 :=
    ⟨le_csSup bdd zero,csSup_le ⟨0,zero⟩ (fun _ h=>h.1.2)⟩
  obtain ⟨t,_,htl,hS⟩ := exists_seq_tendsto_sSup ⟨0,zero⟩ bdd
  choose G hGc hG₀ hG using fun n=>(hS n).2
  obtain ⟨M,hM⟩ := cap
  let ends := fun n=>G n (t n)
  have hend (n : ℕ) : ends n ∈ Metric.closedBall (0:E) M := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hM (t n) (hS n).1 (G n) (hGc n) (hG₀ n) (hG n)
  obtain ⟨x,_,sub,hsub,hx⟩ := (isCompact_closedBall (0:E) M).tendsto_subseq hend
  have ht' : Tendsto (t ∘ sub) atTop (𝓝 τ) := htl.comp hsub.tendsto_atTop
  have fx : f x=γ τ := by
    have h₁ := hf.continuousAt.tendsto.comp hx
    have h₂ := hγ.continuousAt.tendsto.comp ht'
    have eq : f ∘ (ends ∘ sub) = γ ∘ (t ∘ sub) := by
      funext i
      exact hG (sub i) _ ⟨(hS (sub i)).1.1,le_rfl⟩
    rw [eq] at h₁
    exact tendsto_nhds_unique h₁ h₂
  obtain ⟨e,he,hxes⟩ := charts τ hτ x fx
  have hγt : γ τ∈e.target := by rw [←fx,←he]; exact e.map_source hxes
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (hγ.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hγt))
  let b := min 1 (τ+δ/2)
  have hτb : τ≤b := le_min hτ.2 (by linarith)
  have htb : ∀ n, t n≤b := fun n=>(le_csSup bdd (hS n)).trans hτb
  have near : ∀ᶠ n in atTop, (t∘sub) n∈Metric.ball τ δ :=
    ht'.eventually (Metric.ball_mem_nhds τ hδ)
  have source : ∀ᶠ n in atTop, (ends∘sub) n∈e.source :=
    hx.eventually (e.open_source.mem_nhds hxes)
  obtain ⟨n,hn,hnx⟩ := (near.and source).exists
  let a := t (sub n)
  have htarget : MapsTo γ (Icc a b) e.target := by
    intro s hs
    apply hball
    rw [Metric.mem_ball,Real.dist_eq] at hn ⊢
    apply abs_lt.mpr
    have hlower : -δ < a-τ := (abs_lt.mp hn).1
    have hupper : b≤τ+δ/2 := min_le_right _ _
    constructor <;> linarith [hs.1,hs.2]
  obtain ⟨L,hLc,hL₀,hL⟩ := extend_lift_in_chart hγ (hS (sub n)).1.1 (htb _) (hGc _)
    (hG _) e he hnx htarget
  have inS : b∈S := ⟨⟨hτ.1.trans hτb,min_le_left _ _⟩,L,hLc,hL₀.trans (hG₀ _),hL⟩
  have hbτ : b≤τ := le_csSup bdd inS
  have hb₁ : b=1 := by
    rcases le_total (1:ℝ) (τ+δ/2) with h | h
    · exact min_eq_left h
    · rw [show b=τ+δ/2 from min_eq_right h] at hbτ
      linarith
  rw [hb₁] at inS
  exact inS.2

end OMA.T70Sol
end

section
namespace OMA.T70Sol

open Set

private lemma exp_flip {z w : ℂ}
    (h : z.im-w.im=Real.pi ∨ z.im-w.im= -Real.pi) :
    Complex.exp z = -((Real.exp (z.re-w.re):ℂ)*Complex.exp w) := by
  have hd : z = (w+((z.re-w.re:ℝ):ℂ)) + ((z.im-w.im:ℝ):ℂ)*Complex.I := by
    apply Complex.ext <;> simp
  have hphase : Complex.exp (((z.im-w.im:ℝ):ℂ)*Complex.I) = -1 := by
    rcases h with hp | hp
    · rw [hp,Complex.exp_pi_mul_I]
    · rw [hp,Complex.ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
      norm_num
  calc
    Complex.exp z =
        Complex.exp (w+((z.re-w.re:ℝ):ℂ)) *
          Complex.exp (((z.im-w.im:ℝ):ℂ)*Complex.I) := by
      rw [←Complex.exp_add,←hd]
    _ = _ := by rw [hphase,Complex.exp_add,← Complex.ofReal_exp]; ring

lemma radial_imag_drift {A B : ℝ → ℂ} {u : ℂ} {a b : ℝ}
    (ha : 0 < a) (hab : a≤b) (hB : ContinuousOn B (Icc a b))
    (hA : ∀ t ∈ Icc a b, A t=(t:ℂ)*u*Complex.exp (B t))
    (hRe : ∀ t ∈ Icc a b, 0<(A t).re) :
    |(B b).im-(B a).im|<Real.pi := by
  have hcont := Complex.continuous_im.comp_continuousOn hB
  have hcontra (s : ℝ) (hs : s∈Icc a b)
      (hflip : (B s).im-(B a).im=Real.pi ∨ (B s).im-(B a).im= -Real.pi) : False := by
    have hAt := hA s hs
    have hAa := hA a ⟨le_rfl,hab⟩
    have H : (a:ℂ)*A s = -((s * Real.exp ((B s).re-(B a).re):ℝ):ℂ)*A a := by
      rw [hAt,hAa,exp_flip hflip]
      push_cast
      ring
    have HR := congrArg Complex.re H
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.neg_re, neg_mul] at HR
    have hs' : 0<s := ha.trans_le hs.1
    have hRs := mul_pos ha (hRe s hs)
    have hRa := mul_pos (mul_pos hs' (Real.exp_pos ((B s).re-(B a).re))) (hRe a ⟨le_rfl,hab⟩)
    linarith
  apply abs_lt.mpr
  constructor
  · by_contra! h
    obtain ⟨s,hs,heq⟩ := intermediate_value_Icc' hab hcont
      (show (B a).im-Real.pi∈Icc (B b).im (B a).im from
        ⟨by linarith,by linarith [Real.pi_pos]⟩)
    exact hcontra s hs (Or.inr (by dsimp only [Function.comp_apply] at heq; linarith))
  · by_contra! h
    obtain ⟨s,hs,heq⟩ := intermediate_value_Icc hab hcont
      (show (B a).im+Real.pi∈Icc (B a).im (B b).im from
        ⟨by linarith [Real.pi_pos],by linarith⟩)
    exact hcontra s hs (Or.inl (by dsimp only [Function.comp_apply] at heq; linarith))

private lemma right_from_first {A B u v : ℂ} {t : ℝ} (ht : 0<t) (ht₁ : t≤1)
    (hu : u≠0) (hv : v≠0)
    (hA : A=(t:ℂ)*u*Complex.exp B) (hB : B=(t:ℂ)*v*Complex.exp A)
    (hlarge : ‖u‖*Real.exp (‖v‖+1)≤‖A‖) :
    0<A.re ∧ 0<B.re := by
  have hU : 0<‖u‖ := norm_pos_iff.mpr hu
  have hV : 0<‖v‖ := norm_pos_iff.mpr hv
  have hnA : ‖A‖=t*‖u‖*Real.exp B.re := by
    rw [hA,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,Complex.norm_exp]
  have hnB : ‖B‖=t*‖v‖*Real.exp A.re := by
    rw [hB,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,Complex.norm_exp]
  have hmajorA : ‖A‖≤‖u‖*Real.exp B.re := by
    rw [hnA]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hU.le ht₁) (Real.exp_pos _).le
  have hReB : ‖v‖+1≤B.re :=
    Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ hU).mp (hlarge.trans hmajorA))
  have hNormB : B.re≤‖B‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  refine ⟨?_,by linarith⟩
  by_contra! hn
  have he : Real.exp A.re≤1 := by simpa using Real.exp_le_exp.mpr hn
  have hc : ‖B‖≤‖v‖ := by
    rw [hnB]
    exact (mul_le_of_le_one_right (mul_nonneg ht.le hV.le) he).trans
      (mul_le_of_le_one_left hV.le ht₁)
  linarith

lemma radial_norm_forces_right {A B u v : ℂ} {t : ℝ} (ht : 0<t) (ht₁ : t≤1)
    (hu : u≠0) (hv : v≠0)
    (hA : A=(t:ℂ)*u*Complex.exp B) (hB : B=(t:ℂ)*v*Complex.exp A)
    (hlarge : ‖u‖*Real.exp (‖v‖+1)≤‖A‖ ∨ ‖v‖*Real.exp (‖u‖+1)≤‖B‖) :
    0<A.re ∧ 0<B.re := by
  rcases hlarge with ha | hb
  · exact right_from_first ht ht₁ hu hv hA hB ha
  · exact (right_from_first ht ht₁ hv hu hB hA hb).symm

end OMA.T70Sol
end

section
namespace OMA.T70Sol

open Set

private lemma branch_endpoint_log_bound {A B v : ℂ} {a b M R : ℝ}
    (ha : 0 < a) (hab : a≤b) (hv : v≠0)
    (hB : B=(b:ℂ)*v*Complex.exp A)
    (hA : 0<A.re) (hAim : |A.im|≤M) (hR : ‖B‖≤R) :
    ‖A‖≤Real.log R + (M-Real.log (a*‖v‖)) := by
  have hb := ha.trans_le hab
  have hv' := norm_pos_iff.mpr hv
  have hnorm : ‖B‖= b*‖v‖*Real.exp A.re := by
    rw [hB,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,Complex.norm_exp]
  have hpB : 0<‖B‖ := by rw [hnorm]; positivity
  have hlogB : Real.log ‖B‖ = Real.log (b*‖v‖)+A.re := by
    rw [hnorm,Real.log_mul (by positivity) (by positivity),Real.log_exp]
  have hlogR := Real.log_le_log hpB hR
  have hloga := Real.log_le_log (mul_pos ha hv') (mul_le_mul_of_nonneg_right hab hv'.le)
  have hbound := Complex.norm_le_abs_re_add_abs_im A
  rw [abs_of_pos hA] at hbound
  linarith

private lemma abs_im_le_of_drift {A₀ A₁ : ℂ} {M : ℝ}
    (hM : ‖A₀‖≤M) (h : |A₁.im-A₀.im|<Real.pi) :
    |A₁.im|≤M+Real.pi := by
  calc
    |A₁.im| = |(A₁.im-A₀.im)+A₀.im| := by congr 1; ring
    _ ≤ |A₁.im-A₀.im|+|A₀.im| := abs_add_le ..
    _ ≤ _ := by linarith [Complex.abs_im_le_norm A₀]

lemma radial_excursion_cap {A B : ℝ → ℂ} {u v : ℂ} {a b M : ℝ}
    (ha : 0 < a) (hab : a≤b) (hu : u≠0) (hv : v≠0)
    (hAc : ContinuousOn A (Icc a b)) (hBc : ContinuousOn B (Icc a b))
    (hA : ∀ t ∈ Icc a b, A t=(t:ℂ)*u*Complex.exp (B t))
    (hB : ∀ t ∈ Icc a b, B t=(t:ℂ)*v*Complex.exp (A t))
    (hRe : ∀ t ∈ Icc a b, 0<(A t).re ∧ 0<(B t).re)
    (hAM : ‖A a‖≤M) (hBM : ‖B a‖≤M) :
    max ‖A b‖ ‖B b‖ ≤ 2*(M+Real.pi+Real.log 2-1+
      max (-Real.log (a*‖u‖)) (-Real.log (a*‖v‖))) := by
  let R := max ‖A b‖ ‖B b‖
  have himB := abs_im_le_of_drift hBM (radial_imag_drift ha hab hBc hA fun t ht => (hRe t ht).1)
  have himA := abs_im_le_of_drift hAM (radial_imag_drift ha hab hAc hB fun t ht => (hRe t ht).2)
  have hb : b∈Icc a b := ⟨hab,le_rfl⟩
  have hRb : ‖B b‖≤R := le_max_right _ _
  have hRa : ‖A b‖≤R := le_max_left _ _
  have hAl := branch_endpoint_log_bound ha hab hv (hB b hb) (hRe b hb).1 himA hRb
  have hBl := branch_endpoint_log_bound ha hab hu (hA b hb) (hRe b hb).2 himB hRa
  have hRpos : 0<R :=
    ((hRe b hb).1.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))).trans_le hRa
  have hRlog := Real.log_le_sub_one_of_pos (show 0<R/2 by positivity)
  rw [Real.log_div hRpos.ne' (by norm_num : (2:ℝ)≠0)] at hRlog
  have hRv : R ≤ Real.log R + (M+Real.pi+
      max (-Real.log (a*‖u‖)) (-Real.log (a*‖v‖))) := by
    apply max_le
    · linarith [le_max_right (-Real.log (a*‖u‖)) (-Real.log (a*‖v‖))]
    · linarith [le_max_left (-Real.log (a*‖u‖)) (-Real.log (a*‖v‖))]
  linarith

lemma last_level_interval {f : ℝ → ℝ} {s t M : ℝ}
    (hst : s≤t) (hc : ContinuousOn f (Icc s t))
    (h0 : f s≤M) (h1 : M<f t) :
    ∃ a∈Icc s t, f a=M ∧ ∀ b∈Icc a t, M≤f b := by
  let L := Icc s t ∩ f ⁻¹' Iic M
  have hL : IsCompact L :=
    hc.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc M
  obtain ⟨a,ha⟩ := hL.exists_isGreatest ⟨s,⟨le_rfl,hst⟩,h0⟩
  have ha' : a∈Icc s t := ha.1.1
  have ha0 : f a≤M := ha.1.2
  have sub : Icc a t ⊆ Icc s t := Icc_subset_Icc_left ha'.1
  obtain ⟨c,hc',he⟩ := intermediate_value_Icc ha'.2 (hc.mono sub) ⟨ha0,h1.le⟩
  have hca : c≤a := ha.2 ⟨sub hc',he.le⟩
  have haM : f a=M := by rwa [le_antisymm hca hc'.1] at he
  refine ⟨a,ha',haM,?_⟩
  intro b hb
  by_contra! bad
  have hba : b≤a := ha.2 ⟨sub hb,bad.le⟩
  have eq : b=a := le_antisymm hba hb.1
  rw [eq,haM] at bad
  exact lt_irrefl M bad

lemma radial_uniform_norm_cap {A B : ℝ → ℂ} {u v : ℂ} {ε t M : ℝ}
    (he : 0 < ε) (het : ε≤t) (ht : t≤1) (hu : u≠0) (hv : v≠0)
    (hAc : ContinuousOn A (Icc ε t)) (hBc : ContinuousOn B (Icc ε t))
    (hA : ∀ q ∈ Icc ε t, A q=(q:ℂ)*u*Complex.exp (B q))
    (hB : ∀ q ∈ Icc ε t, B q=(q:ℂ)*v*Complex.exp (A q))
    (hM₀ : max ‖A ε‖ ‖B ε‖≤M)
    (hMu : ‖u‖*Real.exp (‖v‖+1)≤M)
    (hMv : ‖v‖*Real.exp (‖u‖+1)≤M) :
    max ‖A t‖ ‖B t‖ ≤ max M (2*(M+Real.pi+Real.log 2-1+
      max (-Real.log (ε*‖u‖)) (-Real.log (ε*‖v‖)))) := by
  let R := fun q : ℝ => max ‖A q‖ ‖B q‖
  by_cases small : R t≤M
  · exact small.trans (le_max_left _ _)
  have hc : ContinuousOn R (Icc ε t) := continuous_max.comp_continuousOn (hAc.norm.prodMk hBc.norm)
  obtain ⟨a,ha,haM,hr⟩ := last_level_interval het hc hM₀ (lt_of_not_ge small)
  have sub : Icc a t ⊆ Icc ε t := Icc_subset_Icc_left ha.1
  have haPos := he.trans_le ha.1
  have hRe (q : ℝ) (hq : q∈Icc a t) : 0<(A q).re ∧ 0<(B q).re := by
    apply radial_norm_forces_right (haPos.trans_le hq.1) (hq.2.trans ht) hu hv
      (hA q (sub hq)) (hB q (sub hq))
    have hqM := hr q hq
    change M ≤ max ‖A q‖ ‖B q‖ at hqM
    rcases le_total ‖A q‖ ‖B q‖ with h | h
    · rw [max_eq_right h] at hqM
      exact Or.inr (hMv.trans hqM)
    · rw [max_eq_left h] at hqM
      exact Or.inl (hMu.trans hqM)
  have hAM : ‖A a‖≤M := (le_max_left _ _).trans haM.le
  have hBM : ‖B a‖≤M := (le_max_right _ _).trans haM.le
  have cap := radial_excursion_cap haPos ha.2 hu hv (hAc.mono sub) (hBc.mono sub)
    (fun q hq=>hA q (sub hq)) (fun q hq=>hB q (sub hq)) hRe hAM hBM
  refine cap.trans ?_
  apply le_max_of_le_right
  have cmp (w : ℂ) (hw : w≠0) :
      -Real.log (a*‖w‖)≤ -Real.log (ε*‖w‖) := by
    have hp := norm_pos_iff.mpr hw
    exact neg_le_neg (Real.log_le_log (mul_pos he hp)
      (mul_le_mul_of_nonneg_right ha.1 hp.le))
  have hcmp := max_le_max (cmp u hu) (cmp v hv)
  linarith

end OMA.T70Sol
end

section
namespace OMA.T70Sol

open Set Filter Topology

lemma implicit_map_invertible_derivative (A B : ℂ) (h : 1-A*B≠0) :
    ∃ E : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ),
      HasFDerivAt (fun p : ℂ × ℂ =>
        (p.1*Complex.exp (-p.2),p.2*Complex.exp (-p.1))) E.toContinuousLinearMap (A,B) := by
  let P := ContinuousLinearMap.fst ℂ ℂ ℂ
  let Q := ContinuousLinearMap.snd ℂ ℂ ℂ
  let L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    (A • (Complex.exp (-B) • -Q) + Complex.exp (-B) • P).prod
      (B • (Complex.exp (-A) • -P) + Complex.exp (-A) • Q)
  let K : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    ((1-A*B)⁻¹ • (Complex.exp B • P+(A*Complex.exp A) • Q)).prod
      ((1-A*B)⁻¹ • ((B*Complex.exp B) • P+Complex.exp A • Q))
  have hL (x : ℂ × ℂ) : L x =
      (Complex.exp (-B)*(x.1-A*x.2), Complex.exp (-A)*(x.2-B*x.1)) := by
    apply Prod.ext <;> simp [L,P,Q,smul_eq_mul] <;> ring
  have hK (x : ℂ × ℂ) : K x =
      ((Complex.exp B*x.1+A*Complex.exp A*x.2)/(1-A*B),
        (B*Complex.exp B*x.1+Complex.exp A*x.2)/(1-A*B)) := by
    apply Prod.ext <;> simp [K,P,Q,smul_eq_mul,div_eq_mul_inv] <;> ring
  have hLK : L.toLinearMap.comp K.toLinearMap=LinearMap.id := by
    apply LinearMap.ext
    intro x
    change L (K x)=x
    rw [hL,hK]
    apply Prod.ext <;> simp only [Complex.exp_neg] <;>
      field_simp [h, (show 1-B*A≠0 by simpa [mul_comm] using h), Complex.exp_ne_zero] <;> ring
  have hKL : K.toLinearMap.comp L.toLinearMap=LinearMap.id := by
    apply LinearMap.ext
    intro x
    change K (L x)=x
    rw [hK,hL]
    apply Prod.ext <;> simp only [Complex.exp_neg] <;>
      field_simp [h, (show 1-B*A≠0 by simpa [mul_comm] using h), Complex.exp_ne_zero] <;> ring
  let E : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    (LinearEquiv.ofLinearMap L.toLinearMap K.toLinearMap hLK hKL).toContinuousLinearEquiv
  refine ⟨E,?_⟩
  change HasFDerivAt _ L (A,B)
  have hP : HasFDerivAt (@Prod.fst ℂ ℂ) P (A,B) := hasFDerivAt_fst
  have hQ : HasFDerivAt (@Prod.snd ℂ ℂ) Q (A,B) := hasFDerivAt_snd
  exact (hP.mul hQ.neg.cexp).prodMk (hQ.mul hP.neg.cexp)

lemma implicit_map_chart (A B : ℂ) (h : 1-A*B≠0) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ),
      (e : (ℂ × ℂ) → ℂ × ℂ) = (fun p =>
        (p.1*Complex.exp (-p.2),p.2*Complex.exp (-p.1))) ∧
      (A,B) ∈ e.source ∧ DifferentiableAt ℂ e.symm (e (A,B)) := by
  let f := fun p : ℂ × ℂ =>
    (p.1*Complex.exp (-p.2),p.2*Complex.exp (-p.1))
  obtain ⟨E,hE⟩ := implicit_map_invertible_derivative A B h
  have hf : ContDiff ℂ 1 f := by dsimp [f]; fun_prop
  have hS : HasStrictFDerivAt f E.toContinuousLinearMap (A,B) :=
    hf.contDiffAt.hasStrictFDerivAt' hE (by decide)
  refine ⟨hS.toOpenPartialHomeomorph f, rfl, hS.mem_toOpenPartialHomeomorph_source, ?_⟩
  exact hS.to_localInverse.hasFDerivAt.differentiableAt

end OMA.T70Sol
end

section
namespace OMA.T70Sol

open Set Filter Topology

lemma continuous_endpoints_of_lifts
    {E X Z : Type*} [TopologicalSpace E] [T2Space E] [TopologicalSpace X]
    [TopologicalSpace Z] {p : E → Z} (hp : IsLocalHomeomorph p)
    (F : C(unitInterval × X, Z)) (e₀ : E)
    (h : ∀ x : X, ∃ G : C(unitInterval,E),
      (∀ t, p (G t)=F (t,x)) ∧ G 0=e₀) :
    ∃ f : X→E, Continuous f ∧ ∀ x, p (f x)=F (1,x) := by
  choose G hG hG₀ using h
  let g : unitInterval×X→E := fun t => G t.2 t.1
  have lifts : p ∘ g=F := funext fun t=>hG t.2 t.1
  have zero : Continuous (fun x=>g (0,x)) := by
    simpa only [g,hG₀] using (continuous_const : Continuous fun _ : X => e₀)
  have varying : Continuous g :=
    hp.continuous_lift (T2Space.isSeparatedMap p) F lifts zero fun x => (G x).continuous
  exact ⟨fun x=>g (1,x),varying.comp (Continuous.prodMk_right 1),fun x=>hG x 1⟩

lemma implicit_branch_from_radial_lifts
    (D : Set (ℂ × ℂ)) (hD : IsOpen D)
    (hstar : ∀ z∈D, ∀ t : unitInterval, ((t.val:ℂ) • z)∈D)
    (hcrit : ∀ q : ℂ × ℂ,
      (q.1*Complex.exp (-q.2),q.2*Complex.exp (-q.1))∈D → 1-q.1*q.2≠0)
    (hpaths : ∀ z∈D, ∃ G : C(unitInterval,ℂ × ℂ), G 0=0 ∧
      ∀ t, ((G t).1*Complex.exp (-(G t).2),(G t).2*Complex.exp (-(G t).1))=
        (t.val:ℂ) • z) :
    ∃ g : (ℂ × ℂ)→ℂ × ℂ, g 0=0 ∧ DifferentiableOn ℂ g D ∧
      ∀ z∈D, ((g z).1*Complex.exp (-(g z).2),(g z).2*Complex.exp (-(g z).1))=z := by
  let Φ := fun q : ℂ × ℂ => (q.1*Complex.exp (-q.2),q.2*Complex.exp (-q.1))
  let R := {q : ℂ × ℂ | 1-q.1*q.2≠0}
  have hR : IsOpen R := isOpen_ne_fun (by fun_prop) continuous_const
  let p : R→(ℂ × ℂ) := Φ ∘ Subtype.val
  have hl : IsLocalHomeomorphOn Φ R := by
    intro q hq
    obtain ⟨e,he,hqe,_⟩ := implicit_map_chart q.1 q.2 hq
    exact ⟨e,hqe,he.symm⟩
  have hp : IsLocalHomeomorph p := by
    refine isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr ?_
    exact hl.comp hR.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      (fun q _=>q.2)
  let F : C(unitInterval × D,ℂ × ℂ) :=
    ⟨fun tx=>((tx.1.val:ℂ) • tx.2.val),by fun_prop⟩
  let e₀ : R := ⟨0,by simp [R]⟩
  have lifted : ∀ x : D, ∃ G : C(unitInterval,R),
      (∀ t, p (G t)=F (t,x)) ∧ G 0=e₀ := by
    intro x
    obtain ⟨G,h₀,hG⟩ := hpaths x.val x.2
    have r (t : unitInterval) : G t∈R := by
      apply hcrit
      rw [hG t]
      exact hstar x.val x.2 t
    refine ⟨⟨fun t=>⟨G t,r t⟩,G.continuous.subtype_mk _⟩,hG,?_⟩
    exact Subtype.ext h₀
  obtain ⟨g,hg,hgφ⟩ := continuous_endpoints_of_lifts hp F e₀ lifted
  classical
  let g' := fun z : ℂ × ℂ => if hz : z∈D then (g ⟨z,hz⟩).val else 0
  have hc : ContinuousOn g' D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have eq : D.domRestrict g' = (fun x : D => (g x).val) := by
      funext x
      simp [Set.domRestrict,g']
    rw [eq]
    exact continuous_subtype_val.comp hg
  have hs (z) (hz : z∈D) : Φ (g' z)=z := by
    simpa [p,F,g',hz] using hgφ ⟨z,hz⟩
  have hzero : g' 0=0 := by
    by_cases hz : 0∈D
    · have h1 := congrArg Prod.fst (hs 0 hz)
      have h2 := congrArg Prod.snd (hs 0 hz)
      apply Prod.ext
      · simpa [Φ,mul_eq_zero,Complex.exp_ne_zero] using h1
      · simpa [Φ,mul_eq_zero,Complex.exp_ne_zero] using h2
    · simp [g',hz]
  refine ⟨g',hzero,?_,hs⟩
  intro z hz
  have hreg : 1-(g' z).1*(g' z).2≠0 := hcrit _ (by rwa [← hs z hz] at hz)
  obtain ⟨e,he,hsrc,hdiff⟩ := implicit_map_chart (g' z).1 (g' z).2 hreg
  have etarget : e (g' z)=z := by simpa [he] using hs z hz
  have hgAt : ContinuousAt g' z := (hc z hz).continuousAt (hD.mem_nhds hz)
  have eq : g' =ᶠ[𝓝 z] e.symm := by
    filter_upwards [hD.mem_nhds hz,hgAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)]
      with z' hz' he'
    calc
      g' z' = e.symm (e (g' z')) := (e.left_inv he').symm
      _ = e.symm z' := by
        rw [he]
        exact congrArg e.symm (hs z' hz')
  exact (etarget ▸ hdiff).congr_of_eventuallyEq eq |>.differentiableWithinAt

end OMA.T70Sol
end

section
namespace OMA.T70Sol
open Set Filter Topology

lemma prefix_lift_unique {E X : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace X] {Φ : E→X} {R : Set E} (hR : IsOpen R)
    (hl : IsLocalHomeomorphOn Φ R) {F G : ℝ→E} {a : ℝ} (ha : 0≤a)
    (hFc : ContinuousOn F (Icc 0 a)) (hGc : ContinuousOn G (Icc 0 a))
    (hFr : MapsTo F (Icc 0 a) R) (hGr : MapsTo G (Icc 0 a) R)
    (heq : EqOn (Φ ∘ F) (Φ ∘ G) (Icc 0 a)) (hzero : F 0=G 0) :
    EqOn F G (Icc 0 a) := by
  let p : R→X := Φ ∘ Subtype.val
  have hp : IsLocalHomeomorph p := by
    refine isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr ?_
    exact hl.comp hR.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      (fun q _=>q.2)
  let F' : ↑(Icc 0 a)→R := fun t=>⟨F t,hFr t.2⟩
  let G' : ↑(Icc 0 a)→R := fun t=>⟨G t,hGr t.2⟩
  have hf : Continuous F' := (continuousOn_iff_continuous_domRestrict.mp hFc).subtype_mk _
  have hg : Continuous G' := (continuousOn_iff_continuous_domRestrict.mp hGc).subtype_mk _
  have hfg : p ∘ F'=p ∘ G' := funext fun t=>heq t.2
  have : PreconnectedSpace ↑(Icc (0:ℝ) a) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let z : ↑(Icc (0:ℝ) a) := ⟨0,le_rfl,ha⟩
  have eq := (T2Space.isSeparatedMap p).eq_of_comp_eq hp.isLocallyInjective
    hf hg hfg z (Subtype.ext hzero)
  exact fun t ht=>congrArg Subtype.val (congrFun eq ⟨t,ht⟩)

lemma implicit_radial_lifts (D : Set (ℂ × ℂ))
    (hstar : ∀ z∈D, ∀ t : unitInterval, ((t.val:ℂ) • z)∈D)
    (hcrit : ∀ q : ℂ × ℂ,
      (q.1*Complex.exp (-q.2),q.2*Complex.exp (-q.1))∈D → 1-q.1*q.2≠0)
    (z : ℂ × ℂ) (hz : z∈D) :
    ∃ G : C(unitInterval,ℂ × ℂ), G 0=0 ∧
      ∀ t, ((G t).1*Complex.exp (-(G t).2),(G t).2*Complex.exp (-(G t).1))=
        (t.val:ℂ) • z := by
  by_cases hu : z.1=0
  · refine ⟨⟨fun t=>(0,(t.val:ℂ)*z.2),by fun_prop⟩,?_,?_⟩
    · change ((0:ℂ),(↑(0:unitInterval).val:ℂ)*z.2)=(0,0)
      simp
    · intro t
      ext <;> simp [hu]
  by_cases hv : z.2=0
  · refine ⟨⟨fun t=>((t.val:ℂ)*z.1,0),by fun_prop⟩,?_,?_⟩
    · change (((↑(0:unitInterval).val:ℂ)*z.1),0)=(0,0)
      simp
    · intro t
      ext <;> simp [hv]
  let Φ := fun q : ℂ × ℂ => (q.1*Complex.exp (-q.2),q.2*Complex.exp (-q.1))
  let γ := fun t : ℝ => (t:ℂ) • z
  let R := {q : ℂ × ℂ | 1-q.1*q.2≠0}
  have hΦ : Continuous Φ := by fun_prop
  have hγ : Continuous γ := by fun_prop
  have hR : IsOpen R := isOpen_ne_fun (by fun_prop) continuous_const
  have hl : IsLocalHomeomorphOn Φ R := by
    intro q hq
    obtain ⟨e,he,hqe,_⟩ := implicit_map_chart q.1 q.2 hq
    exact ⟨e,hqe,he.symm⟩
  have hreg (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (q : ℂ × ℂ) (hq : Φ q=γ t) :
      q∈R := by
    apply hcrit q
    change Φ q∈D
    rw [hq]
    exact hstar z hz ⟨t,ht⟩
  have charts (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (q : ℂ × ℂ) (hq : Φ q=γ t) :
      ∃ e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ), (e : _→_)=Φ ∧ q∈e.source := by
    obtain ⟨e,he,hqe,_⟩ := implicit_map_chart q.1 q.2 (hreg t ht q hq)
    exact ⟨e,he,hqe⟩
  have initial : Φ 0=γ 0 := by simp [Φ,γ]
  obtain ⟨e,he,hes⟩ := charts 0 ⟨le_rfl,zero_le_one⟩ 0 initial
  have hγt : γ 0∈e.target := by rw [←initial,←he]; exact e.map_source hes
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (hγ.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hγt))
  let ε := min 1 (δ/2)
  have heps : 0 < ε := lt_min zero_lt_one (by linarith)
  have hγeps : MapsTo γ (Icc 0 ε) e.target := by
    intro t ht
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    have hb : ε≤δ/2 := min_le_right _ _
    linarith [ht.2]
  let G0 := e.symm ∘ γ
  have hG0c : ContinuousOn G0 (Icc 0 ε) :=
    e.continuousOn_invFun.comp hγ.continuousOn hγeps
  have hG00 : G0 0=0 := by
    change e.symm (γ 0)=0
    rw [←initial,←he,e.left_inv hes]
  have hG0 (t : ℝ) (ht : t∈Icc 0 ε) : Φ (G0 t)=γ t := by
    rw [←he]
    exact e.right_inv (hγeps ht)
  obtain ⟨t0,_,ht0⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) ε).Nonempty from ⟨0,le_rfl,heps.le⟩) hG0c.norm
  let M0 := ‖G0 t0‖
  let M := max M0 (max (‖z.1‖*Real.exp (‖z.2‖+1)) (‖z.2‖*Real.exp (‖z.1‖+1)))
  let N := max M (2*(M+Real.pi+Real.log 2-1+
      max (-Real.log (ε*‖z.1‖)) (-Real.log (ε*‖z.2‖))))
  have hinit (t : ℝ) (ht : t∈Icc 0 ε) : ‖G0 t‖≤M :=
    (ht0 ht).trans (le_max_left _ _)
  have cap : ∃ N : ℝ, ∀ t∈Icc (0:ℝ) 1, ∀ G : ℝ→ℂ × ℂ,
      ContinuousOn G (Icc 0 t) → G 0=0 →
      (∀ s∈Icc 0 t, Φ (G s)=γ s) → ‖G t‖≤N := by
    refine ⟨N,?_⟩
    intro t ht G hGc hGz hG
    have agrees (a : ℝ) (ha : 0≤a) (hat : a≤t) (haeps : a≤ε) :
        EqOn G G0 (Icc 0 a) := by
      have sub : Icc 0 a ⊆ Icc 0 t := Icc_subset_Icc_right hat
      have sub0 : Icc 0 a ⊆ Icc 0 ε := Icc_subset_Icc_right haeps
      exact prefix_lift_unique hR hl ha (hGc.mono sub) (hG0c.mono sub0)
        (fun s hs=>hreg s ⟨hs.1,hs.2.trans (hat.trans ht.2)⟩ _ (hG s (sub hs)))
        (fun s hs=>hreg s ⟨hs.1,hs.2.trans (hat.trans ht.2)⟩ _ (hG0 s (sub0 hs)))
        (fun s hs=>(hG s (sub hs)).trans (hG0 s (sub0 hs)).symm) (hGz.trans hG00.symm)
    by_cases small : t≤ε
    · have h := agrees t ht.1 le_rfl small ⟨ht.1,le_rfl⟩
      rw [h]
      exact (hinit t ⟨ht.1,small⟩).trans (le_max_left _ _)
    have hte : ε≤t := le_of_not_ge small
    have hb := agrees ε heps.le hte le_rfl ⟨heps.le,le_rfl⟩
    have hbM : max ‖(G ε).1‖ ‖(G ε).2‖≤M := by
      rw [hb]
      exact hinit ε ⟨heps.le,le_rfl⟩
    have sub := Icc_subset_Icc_left (b:=t) heps.le
    have hA (s : ℝ) (hs : s∈Icc ε t) : (G s).1=(s:ℂ)*z.1*Complex.exp (G s).2 := by
      have eq := congrArg Prod.fst (hG s (sub hs))
      change (G s).1*Complex.exp (-(G s).2)=(s:ℂ)*z.1 at eq
      rwa [Complex.exp_neg,mul_inv_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)] at eq
    have hB (s : ℝ) (hs : s∈Icc ε t) : (G s).2=(s:ℂ)*z.2*Complex.exp (G s).1 := by
      have eq := congrArg Prod.snd (hG s (sub hs))
      change (G s).2*Complex.exp (-(G s).1)=(s:ℂ)*z.2 at eq
      rwa [Complex.exp_neg,mul_inv_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)] at eq
    exact radial_uniform_norm_cap heps hte ht.2 hu hv (hGc.mono sub).fst (hGc.mono sub).snd
      hA hB hbM ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨G,hGc,hGz,hG⟩ := interval_lift_of_bounded_prefixes hΦ hγ 0 initial charts cap
  exact ⟨⟨fun t=>G t,hGc.comp_continuous continuous_subtype_val (fun t=>t.2)⟩,
    hGz,fun t=>hG t t.2⟩

lemma implicit_branch_of_star (D : Set (ℂ × ℂ)) (hD : IsOpen D)
    (hstar : ∀ z∈D, ∀ t : unitInterval, ((t.val:ℂ) • z)∈D)
    (hcrit : ∀ q : ℂ × ℂ,
      (q.1*Complex.exp (-q.2),q.2*Complex.exp (-q.1))∈D → 1-q.1*q.2≠0) :
    ∃ g : (ℂ × ℂ)→ℂ × ℂ, g 0=0 ∧ DifferentiableOn ℂ g D ∧
      ∀ z∈D, ((g z).1*Complex.exp (-(g z).2),(g z).2*Complex.exp (-(g z).1))=z :=
  implicit_branch_from_radial_lifts D hD hstar hcrit (implicit_radial_lifts D hstar hcrit)

end OMA.T70Sol
end

section
namespace OMA.T70TerraCritical

lemma log_radius_lower (ρ c : ℝ) (hρ : 1 ≤ ρ) (hc : -1 ≤ c) :
    -c ≤ Real.log ρ - c / ρ := by
  have hp : 0 < ρ := by linarith
  have hi : 0 < ρ⁻¹ := inv_pos.mpr hp
  have hle : ρ⁻¹ ≤ 1 := by rw [inv_le_one₀ hp]; exact hρ
  have hl := Real.log_le_sub_one_of_pos hi
  rw [Real.log_inv] at hl
  have hx : 0 ≤ (1+c)*(1-ρ⁻¹) := mul_nonneg (by linarith) (by linarith)
  rw [div_eq_mul_inv]
  nlinarith

lemma log_radius_strict (ρ c : ℝ) (hρ : 1 < ρ) (hc : -1 ≤ c) :
    -c < Real.log ρ - c / ρ := by
  have hp : 0 < ρ := by linarith
  have hi : 0 < ρ⁻¹ := inv_pos.mpr hp
  have hlt : ρ⁻¹ < 1 := by rw [inv_lt_one₀ hp]; exact hρ
  have hne : ρ⁻¹ ≠ 1 := ne_of_lt hlt
  have hl := Real.log_lt_sub_one_of_pos hi hne
  rw [Real.log_inv] at hl
  have hx : 0 ≤ (1+c)*(1-ρ⁻¹) := mul_nonneg (by linarith) (by linarith)
  rw [div_eq_mul_inv]
  nlinarith

lemma phase_before_boundary (ρ θ : ℝ) (hρ : 1 ≤ ρ) (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    θ + Real.sin θ / ρ ≤ θ + Real.sin θ := by
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ
  have hp : 0 < ρ := by linarith
  have hi : ρ⁻¹ ≤ 1 := by rw [inv_le_one₀ hp]; exact hρ
  rw [div_eq_mul_inv]
  nlinarith [mul_nonneg hs (sub_nonneg.mpr hi)]

lemma critical_above_boundary (ρ θ φ : ℝ) (hρ : 1 ≤ ρ)
    (hφ : 0 ≤ φ) (hφθ : φ ≤ θ) (hθ : θ ≤ Real.pi) :
    -Real.cos φ ≤ Real.log ρ - Real.cos θ / ρ := by
  have hθ0 : 0 ≤ θ := hφ.trans hφθ
  have hc : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hcos : Real.cos θ ≤ Real.cos φ :=
    Real.antitoneOn_cos ⟨hφ, hφθ.trans hθ⟩ ⟨hθ0, hθ⟩ hφθ
  have hmain := log_radius_lower ρ (Real.cos θ) hρ hc
  linarith

lemma boundary_phase_strict : StrictMonoOn (fun θ : ℝ => θ + Real.sin θ) (Set.Icc 0 Real.pi) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi)
  · fun_prop
  · intro x hx
    rw [interior_Icc] at hx
    have hc : -1 < Real.cos x := by
      have h := Real.strictAntiOn_cos (show x ∈ Set.Icc 0 Real.pi from ⟨hx.1.le,hx.2.le⟩)
        (show Real.pi ∈ Set.Icc 0 Real.pi from ⟨Real.pi_pos.le,le_rfl⟩) hx.2
      simpa using h
    have hd : deriv (fun θ : ℝ => θ + Real.sin θ) x = 1 + Real.cos x := by
      exact ((hasDerivAt_id x).add (Real.hasDerivAt_sin x)).deriv
    rw [hd]
    linarith

lemma critical_phase_comparison (ρ θ φ : ℝ) (hρ : 1 ≤ ρ)
    (hφ0 : 0 ≤ φ) (hφπ : φ ≤ Real.pi) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi)
    (hphase : φ + Real.sin φ = θ + Real.sin θ / ρ) :
    -Real.cos φ ≤ Real.log ρ - Real.cos θ / ρ := by
  have hb := phase_before_boundary ρ θ hρ hθ0 hθπ
  have hφθ : φ ≤ θ := by
    by_contra hn
    have hlt : θ < φ := lt_of_not_ge hn
    have hp := boundary_phase_strict ⟨hθ0,hθπ⟩ ⟨hφ0,hφπ⟩ hlt
    linarith
  exact critical_above_boundary ρ θ φ hρ hφ0 hφθ hθπ

lemma critical_boundary_angle_exists (ρ θ : ℝ) (hρ : 1 ≤ ρ)
    (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    ∃ φ ∈ Set.Icc 0 θ, φ + Real.sin φ = θ + Real.sin θ / ρ := by
  let f : ℝ → ℝ := fun x => x + Real.sin x
  have hf : ContinuousOn f (Set.Icc 0 θ) := by fun_prop
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ
  have hlow : f 0 ≤ θ + Real.sin θ / ρ := by
    dsimp [f]
    simp only [Real.sin_zero, add_zero]
    exact add_nonneg h0 (div_nonneg hs (by linarith))
  have hhigh : θ + Real.sin θ / ρ ≤ f θ := phase_before_boundary ρ θ hρ h0 hπ
  have hv : θ + Real.sin θ / ρ ∈ Set.Icc (f 0) (f θ) := ⟨hlow,hhigh⟩
  obtain ⟨φ, hφ, heq⟩ := intermediate_value_Icc h0 hf hv
  exact ⟨φ,hφ,heq⟩

end OMA.T70TerraCritical
end

section
namespace OMA.A096732Domain
open Real Set
noncomputable def polar (r t : ℝ) : ℂ := (r:ℂ)*Complex.exp ((t:ℂ)*Complex.I)
lemma polar_norm {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖polar r t‖=r := by
  rw [polar,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,Complex.norm_exp]
  simp
lemma polar_re (r t : ℝ) : (polar r t).re = r*cos t := by
  rw [polar,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_mul_I,
    Complex.add_re,Complex.mul_I_re,←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp only [Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero]
lemma polar_prod (r t s u : ℝ) : polar r t * polar s u = polar (r*s) (t+u) := by
  simp only [polar,Complex.ofReal_mul,Complex.ofReal_add,add_mul,Complex.exp_add]
  ring
lemma polar_exp (z : ℂ) : Complex.exp z=polar (Real.exp z.re) z.im := by
  rw [polar,Complex.ofReal_exp,←Complex.exp_add,Complex.re_add_im]

lemma polar_critical {a : ℂ} (ha : a ≠ 0) :
    a*Complex.exp (-a⁻¹) =
      polar (‖a‖*exp (-cos a.arg/‖a‖)) (a.arg+sin a.arg/‖a‖) := by
  have hp := (norm_pos_iff.mpr ha).ne'
  have re : (-a⁻¹).re = -cos a.arg/‖a‖ := by
    rw [Complex.neg_re,Complex.inv_re,←Complex.sq_norm,←Complex.norm_mul_cos_arg a]
    field_simp
  have im : (-a⁻¹).im = sin a.arg/‖a‖ := by
    rw [Complex.neg_im,Complex.inv_im,←Complex.sq_norm,←Complex.norm_mul_sin_arg a]
    field_simp
  rw [polar_exp,re,im]
  calc
    _ = polar ‖a‖ a.arg * polar (exp (-cos a.arg/‖a‖)) (sin a.arg/‖a‖) := by
      rw [show polar ‖a‖ a.arg=a from Complex.norm_mul_exp_arg_mul_I a]
    _ = _ := polar_prod _ _ _ _

lemma sin_abs_on {t : ℝ} (h : |t| ≤ π) : |sin t| = sin |t| := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht] at h ⊢
    exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi ht h)
  · rw [abs_of_nonpos ht] at h ⊢
    rw [←abs_neg (sin t),←sin_neg]
    exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr ht) h)

lemma large_coord_out {a : ℂ} (hρ : 1 ≤ ‖a‖) : a*Complex.exp (-a⁻¹) ∉ Domain := by
  have hr : 0 < ‖a‖ := lt_of_lt_of_le zero_lt_one hρ
  have ht : |a.arg| ≤ π := abs_le.mpr ⟨a.arg_mem_Ioc.1.le,a.arg_mem_Ioc.2⟩
  let t := a.arg
  let s := t+sin t/‖a‖
  let R := ‖a‖*exp (-cos t/‖a‖)
  have hR : 0 < R := mul_pos hr (exp_pos _)
  have hs : |s| ≤ P |t| := by
    change |t+sin t/‖a‖| ≤ |t|+sin |t|
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos hr,sin_abs_on ht]
    gcongr
    exact div_le_self (by rw [←sin_abs_on ht]; positivity) hρ
  have hsp : |s| ≤ π := hs.trans (by simpa [P_pi] using P.monotone ht)
  have hang : arccos ((polar R s).re/‖polar R s‖) = |s| := by
    rw [polar_re,polar_norm hR.le,mul_div_cancel_left₀ _ hR.ne',←cos_abs s,arccos_cos (abs_nonneg _) hsp]
  have hφ : P.symm |s| ≤ |t| := P.symm_apply_le.mpr hs
  have hφ₀ : 0 ≤ P.symm |s| := by simpa [symm_zero] using P.symm.monotone (abs_nonneg s)
  have hc := Real.antitoneOn_cos ⟨hφ₀,hφ.trans ht⟩ ⟨abs_nonneg t,ht⟩ hφ
  have hl := OMA.T70TerraCritical.log_radius_lower ‖a‖ (cos t) hρ (neg_one_le_cos t)
  rw [cos_abs] at hc
  rw [polar_critical (norm_pos_iff.mp hr)]
  change ¬ ‖polar R s‖ < radius (polar R s)
  rw [radius,hang,polar_norm hR.le]
  apply not_lt.mpr
  calc
    _ ≤ exp (log ‖a‖ + (-cos t / ‖a‖)) := by apply exp_le_exp.mpr; rw [neg_div]; linarith only [hc,hl]
    _ = R := by rw [exp_add, exp_log hr]
lemma no_critical {a b : ℂ} (hu : a*Complex.exp (-b) ∈ Domain)
    (hv : b*Complex.exp (-a) ∈ Domain) : a*b ≠ 1 := by
  intro h
  have ha : a ≠ 0 := by rintro rfl; simp at h
  have hb : b ≠ 0 := by rintro rfl; simp at h
  have binv : b=a⁻¹ := by field_simp; simpa [mul_comm] using h
  have ainv : a=b⁻¹ := by rw [binv,inv_inv]
  have p : ‖a‖*‖b‖=1 := by rw [←norm_mul,h,norm_one]
  by_cases h₁ : 1 ≤ ‖a‖
  · rw [binv] at hu; exact large_coord_out h₁ hu
  · have h₂ : 1 ≤ ‖b‖ := by
      by_contra! hn
      nlinarith [mul_lt_mul_of_pos_right (lt_of_not_ge h₁) (norm_pos_iff.mpr hb)]
    rw [ainv] at hv; exact large_coord_out h₂ hv
end OMA.A096732Domain
end

section
namespace OMA.A096732Domain

open Set Filter Topology
open OMA.T70Sol

lemma branchOnDomain :
    ∃ g : (ℂ × ℂ)→ℂ × ℂ, g 0=0 ∧ DifferentiableOn ℂ g (Domain ×ˢ Domain) ∧
      ∀ z∈Domain ×ˢ Domain,
        ((g z).1*Complex.exp (-(g z).2),(g z).2*Complex.exp (-(g z).1))=z := by
  apply implicit_branch_of_star (Domain ×ˢ Domain) (domain_open.prod domain_open)
  · intro z hz t
    exact ⟨starConvex_zero_iff.mp domain_star hz.1 t.2.1 t.2.2,
      starConvex_zero_iff.mp domain_star hz.2 t.2.1 t.2.2⟩
  · intro q hq
    exact sub_ne_zero.mpr (Ne.symm (no_critical hq.1 hq.2))

lemma branchAnalyticOnDomain {g : (ℂ × ℂ)→ℂ × ℂ}
    (hg : ContinuousOn g (Domain ×ˢ Domain))
    (hφ : ∀ z ∈ Domain ×ˢ Domain,
      ((g z).1*Complex.exp (-(g z).2),(g z).2*Complex.exp (-(g z).1))=z) :
    AnalyticOnNhd ℂ g (Domain ×ˢ Domain) := by
  intro z hz
  have hD : IsOpen (Domain ×ˢ Domain) := domain_open.prod domain_open
  have hreg : 1-(g z).1*(g z).2≠0 := by
    rw [←hφ z hz] at hz
    exact sub_ne_zero.mpr (Ne.symm (no_critical hz.1 hz.2))
  obtain ⟨e,he,hsrc,_⟩ := implicit_map_chart (g z).1 (g z).2 hreg
  obtain ⟨E,hE⟩ := implicit_map_invertible_derivative (g z).1 (g z).2 hreg
  have heA : AnalyticAt ℂ (e : (ℂ × ℂ)→ℂ × ℂ) (g z) := by
    rw [he]
    have h₁ : AnalyticAt ℂ (fun p : ℂ × ℂ=>p.1) (g z) := analyticAt_fst
    have h₂ : AnalyticAt ℂ (fun p : ℂ × ℂ=>p.2) (g z) := analyticAt_snd
    exact (h₁.mul h₂.neg.cexp').prod (h₂.mul h₁.neg.cexp')
  have hd : fderiv ℂ (e : (ℂ × ℂ)→ℂ × ℂ) (g z)=E := by
    rw [he]
    exact hE.fderiv
  have hinv := e.analyticAt_symm' hsrc heA hd
  have ez : e (g z)=z := by simpa only [he] using hφ z hz
  have hgAt : ContinuousAt g z := (hg z hz).continuousAt (hD.mem_nhds hz)
  have eq : e.symm =ᶠ[𝓝 z] g := by
    filter_upwards [hD.mem_nhds hz,hgAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)]
      with w hw hgw
    calc
      e.symm w = e.symm (e (g w)) := by rw [he]; exact congrArg e.symm (hφ w hw).symm
      _ = g w := e.left_inv hgw
  exact (ez ▸ hinv).congr eq

lemma generatingFunctionOnDomain_analytic :
    ∃ F : (ℂ × ℂ)→ℂ, AnalyticOnNhd ℂ F (Domain ×ˢ Domain) ∧ F 0=1 ∧
      (fun q : ℂ × ℂ => F (q.1,q.2*Complex.exp (-q.1*Complex.exp q.2))) =ᶠ[𝓝 0]
        (fun q : ℂ × ℂ => (1-(q.1*Complex.exp q.2)*q.2)⁻¹) := by
  obtain ⟨g,hg0,hg,hφ⟩ := branchOnDomain
  let F : ℂ × ℂ → ℂ := fun z => (1-(g z).1*(g z).2)⁻¹
  have nonzero (z : ℂ × ℂ) (hz : z∈Domain ×ˢ Domain) : 1-(g z).1*(g z).2≠0 := by
    rw [←hφ z hz] at hz
    exact sub_ne_zero.mpr (Ne.symm (no_critical hz.1 hz.2))
  have hga := branchAnalyticOnDomain hg.continuousOn hφ
  have hF : AnalyticOnNhd ℂ F (Domain ×ˢ Domain) := by
    intro z hz
    have h₁ : AnalyticAt ℂ (fun w => (g w).1) z :=
      (show AnalyticAt ℂ (fun p : ℂ × ℂ=>p.1) (g z) from analyticAt_fst).comp (hga z hz)
    have h₂ : AnalyticAt ℂ (fun w => (g w).2) z :=
      (show AnalyticAt ℂ (fun p : ℂ × ℂ=>p.2) (g z) from analyticAt_snd).comp (hga z hz)
    exact (analyticAt_const.sub (h₁.mul h₂)).inv (nonzero z hz)
  have hF0 : F 0=1 := by simp [F,hg0]
  refine ⟨F,hF,hF0,?_⟩
  let Φ := fun q : ℂ × ℂ => (q.1*Complex.exp (-q.2),q.2*Complex.exp (-q.1))
  let Q := fun q : ℂ × ℂ => (q.1*Complex.exp q.2,q.2)
  let U := fun q : ℂ × ℂ => (q.1,q.2*Complex.exp (-q.1*Complex.exp q.2))
  have hQ : Continuous Q := by fun_prop
  have hU : Continuous U := by fun_prop
  have hQ0 : Q 0=0 := by simp [Q]
  have hU0 : U 0=0 := by simp [U]
  have hΦQ (q : ℂ × ℂ) : Φ (Q q)=U q := by
    apply Prod.ext
    · change (q.1*Complex.exp q.2)*Complex.exp (-q.2)=q.1
      rw [mul_assoc,←Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]
    · change q.2*Complex.exp (-(q.1*Complex.exp q.2)) =
        q.2*Complex.exp (-q.1*Complex.exp q.2)
      rw [neg_mul]
  obtain ⟨e,he,hsrc,_⟩ := implicit_map_chart (0:ℂ) (0:ℂ) (by simp)
  have hsrc : (0:ℂ × ℂ)∈e.source := hsrc
  have hD : IsOpen (Domain ×ˢ Domain) := domain_open.prod domain_open
  have h0D : (0:ℂ × ℂ)∈Domain ×ˢ Domain := ⟨zero_mem,zero_mem⟩
  have hgAt : ContinuousAt g 0 :=
    (hg.continuousOn 0 h0D).continuousAt (hD.mem_nhds h0D)
  have hUat : ContinuousAt U 0 := hU.continuousAt
  have hgs : ∀ᶠ q in 𝓝 (0:ℂ × ℂ), g (U q)∈e.source := by
    apply (hgAt.comp_of_eq hUat hU0).preimage_mem_nhds
    change e.source ∈ 𝓝 (g (U 0))
    rw [hU0,hg0]
    exact e.open_source.mem_nhds hsrc
  have hqs : ∀ᶠ q in 𝓝 (0:ℂ × ℂ), Q q∈e.source := by
    apply hQ.continuousAt.preimage_mem_nhds
    rw [hQ0]
    exact e.open_source.mem_nhds hsrc
  have hus : ∀ᶠ q in 𝓝 (0:ℂ × ℂ), U q∈Domain ×ˢ Domain := by
    apply hUat.preimage_mem_nhds
    rw [hU0]
    exact hD.mem_nhds h0D
  filter_upwards [hgs,hqs,hus] with q hgs hqs hu
  have eq : g (U q)=Q q := by
    apply e.injOn hgs hqs
    rw [he]
    exact (hφ _ hu).trans (hΦQ q).symm
  change F (U q)=(1-(Q q).1*(Q q).2)⁻¹
  simp only [F,eq]

lemma generatingFunctionOnDomain :
    ∃ F : (ℂ × ℂ)→ℂ, DifferentiableOn ℂ F (Domain ×ˢ Domain) ∧ F 0=1 ∧
      (fun q : ℂ × ℂ => F (q.1,q.2*Complex.exp (-q.1*Complex.exp q.2))) =ᶠ[𝓝 0]
        (fun q : ℂ × ℂ => (1-(q.1*Complex.exp q.2)*q.2)⁻¹) := by
  obtain ⟨F,hF,h0,hgerm⟩ := generatingFunctionOnDomain_analytic
  exact ⟨F,hF.differentiableOn,h0,hgerm⟩

end OMA.A096732Domain
end

section
open Set Metric Filter
namespace OMA.T70TerraPartial

noncomputable def partW (F : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := (fderiv ℂ F z) (0,1)

lemma partW_analytic {F : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : AnalyticAt ℂ F z) :
    AnalyticAt ℂ (partW F) z := by
  unfold partW
  exact (((ContinuousLinearMap.apply ℂ ℂ) (0,1)).analyticAt _).comp h.fderiv

lemma partW_deriv {F : ℂ × ℂ → ℂ} {z w : ℂ} (h : AnalyticAt ℂ F (z,w)) :
    deriv (fun t => F (z,t)) w = partW F (z,w) := by
  have hs : HasDerivAt (fun t : ℂ => (z,t)) (0,1) w := by
    simpa using (hasDerivAt_const w z).prodMk (hasDerivAt_id w)
  have hf := h.differentiableAt.hasFDerivAt
  have hh := hf.comp_hasDerivAt w hs
  simpa [partW,Function.comp_def] using hh.deriv
noncomputable def partIter (F : ℂ × ℂ → ℂ) : ℕ → (ℂ × ℂ → ℂ)
  | 0 => F
  | n+1 => partW (partIter F n)

lemma partIter_analytic {F : ℂ × ℂ → ℂ} {U V : Set ℂ}
    (hF : AnalyticOnNhd ℂ F (U ×ˢ V)) (n : ℕ) :
    AnalyticOnNhd ℂ (partIter F n) (U ×ˢ V) := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    intro p hp
    exact partW_analytic (ih p hp)

lemma partIter_eq_iterated {F : ℂ × ℂ → ℂ} {U V : Set ℂ}
    (hV : IsOpen V) (hF : AnalyticOnNhd ℂ F (U ×ˢ V)) (n : ℕ)
    (z w : ℂ) (hz : z ∈ U) (hw : w ∈ V) :
    iteratedDeriv n (fun t => F (z,t)) w = partIter F n (z,w) := by
  induction n generalizing w with
  | zero => simp [partIter]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hevent : iteratedDeriv n (fun t => F (z,t)) =ᶠ[nhds w]
        (fun t => partIter F n (z,t)) := by
      filter_upwards [hV.mem_nhds hw] with t ht
      exact ih t ht
    rw [hevent.deriv_eq]
    exact partW_deriv ((partIter_analytic hF n) (z,w) ⟨hz,hw⟩)
end OMA.T70TerraPartial
end

section
open Set Metric Filter
namespace OMA.T70TerraBi

lemma joint_analytic_mixed_bound (F : ℂ × ℂ → ℂ) (r R : ℝ)
    (hr : 0 < r) (hrr : r < R)
    (hF : AnalyticOnNhd ℂ F (ball 0 R ×ˢ ball 0 R)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j : ℕ,
      ‖OMA.T70TerraCauchy.mixedCoeff (fun z w => F (z,w)) i j‖ ≤ C/r^(i+j) := by
  have hR : 0 < R := lt_trans hr hrr
  have hz0 : (0:ℂ) ∈ ball 0 R := mem_ball_self hR
  have hsphere : sphere (0:ℂ) r ⊆ ball 0 R := sphere_subset_closedBall.trans (closedBall_subset_ball hrr)
  let T : Set (ℂ × ℂ) := sphere 0 r ×ˢ sphere 0 r
  have hT : IsCompact T := (isCompact_sphere (0:ℂ) r).prod (isCompact_sphere (0:ℂ) r)
  have hTP : T ⊆ ball 0 R ×ˢ ball 0 R := by
    intro p hp
    exact ⟨hsphere hp.1, hsphere hp.2⟩
  have hcont : ContinuousOn F T := hF.differentiableOn.continuousOn.mono hTP
  obtain ⟨M,hM⟩ := hT.exists_bound_of_continuousOn hcont
  let C := max M 1
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_right M 1)
  refine ⟨C,hC,?_⟩
  intro i j
  apply OMA.T70TerraCauchy.mixedCoeff_bound (fun z w => F (z,w)) r C hr hC.le
  · intro z hz
    apply OMA.T70TerraCauchy.analytic_outer_diffCont_inner _ r R hr hrr
    intro w hw
    have hp : AnalyticAt ℂ (fun w : ℂ => (z,w)) w := by fun_prop
    exact (hF (z,w) ⟨hsphere hz,hw⟩).comp hp
  · intro k
    apply OMA.T70TerraCauchy.analytic_outer_diffCont_inner _ r R hr hrr
    intro z hz
    have hp : AnalyticAt ℂ (fun z : ℂ => (z,(0:ℂ))) z := by fun_prop
    have ha : AnalyticAt ℂ (fun z : ℂ => OMA.T70TerraPartial.partIter F k (z,0)) z :=
      AnalyticAt.comp (f := fun z : ℂ => (z,(0:ℂ)))
        ((OMA.T70TerraPartial.partIter_analytic hF k) (z,0) ⟨hz,hz0⟩) hp
    apply ha.congr
    filter_upwards [isOpen_ball.mem_nhds hz] with z' hz'
    exact (OMA.T70TerraPartial.partIter_eq_iterated isOpen_ball hF k z' 0 hz' hz0).symm
  · intro z hz w hw
    have hm := hM (z,w) (show (z,w) ∈ T from ⟨hz,hw⟩)
    exact hm.trans (le_max_left M 1)
end OMA.T70TerraBi
end

section
namespace OMA.T70TerraGlue
open Set Filter Metric Topology
open OMA.A096732Domain OMA.A096732Double

lemma analytic_glue (F : ℂ × ℂ → ℂ) (g : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (Domain ×ˢ Domain))
    (hg : DifferentiableOn ℂ g (ball 0 (1001/2000:ℝ)))
    (hg0 : g 0 = 0)
    (hmap : MapsTo g (ball 0 (1001/2000:ℝ)) Domain) :
    AnalyticAt ℂ g 0 ∧
    (∀ᶠ x in nhds (0:ℂ), AnalyticAt ℂ (fun y => F (g x,y)) 0) ∧
    (∀ k : ℕ, AnalyticAt ℂ (fun z => J (fun y => F (z,y)) k) 0) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i j : ℕ,
      ‖OMA.T70TerraCauchy.mixedCoeff (fun x y => F (g x,g y)) i j‖ ≤ C/(2001/4000:ℝ)^(i+j) := by
  have hR : (0:ℝ) < 1001/2000 := by norm_num
  have hr : (0:ℝ) < 2001/4000 := by norm_num
  have hrr : (2001/4000:ℝ) < 1001/2000 := by norm_num
  have h0 : (0:ℂ) ∈ ball 0 (1001/2000:ℝ) := mem_ball_self hR
  have hgA : AnalyticOnNhd ℂ g (ball 0 (1001/2000:ℝ)) := hg.analyticOnNhd isOpen_ball
  refine ⟨hgA 0 h0, ?_, ?_, ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds h0] with x hx
    have hp : AnalyticAt ℂ (fun y : ℂ => (g x,y)) 0 := by fun_prop
    exact (hF (g x,0) ⟨hmap hx,zero_mem⟩).comp hp
  · intro k
    have hp : AnalyticAt ℂ (fun z : ℂ => (z,(0:ℂ))) 0 := by fun_prop
    have ha : AnalyticAt ℂ (fun z : ℂ => OMA.T70TerraPartial.partIter F k (z,0)) 0 :=
      AnalyticAt.comp (f := fun z : ℂ => (z,(0:ℂ)))
        ((OMA.T70TerraPartial.partIter_analytic hF k) (0,0) ⟨zero_mem,zero_mem⟩) hp
    have hevent : (fun z : ℂ => OMA.T70TerraPartial.partIter F k (z,0) / (k.factorial:ℂ)) =ᶠ[nhds 0]
        (fun z => J (fun y => F (z,y)) k) := by
      filter_upwards [domain_open.mem_nhds zero_mem] with z hz
      simp only [J]
      rw [OMA.T70TerraPartial.partIter_eq_iterated domain_open hF k z 0 hz zero_mem]
    have hb : AnalyticAt ℂ (fun z => OMA.T70TerraPartial.partIter F k (z,0) / (k.factorial:ℂ)) 0 := ha.div_const
    exact hb.congr hevent
  · have hcomp : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => F (g p.1,g p.2))
        (ball 0 (1001/2000:ℝ) ×ˢ ball 0 (1001/2000:ℝ)) := by
      intro p hp
      have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ => g q.1) p := (hgA p.1 hp.1).comp analyticAt_fst
      have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => g q.2) p := (hgA p.2 hp.2).comp analyticAt_snd
      have hpairs : AnalyticAt ℂ (fun q : ℂ × ℂ => (g q.1,g q.2)) p := h1.prod h2
      exact AnalyticAt.comp (f := fun q : ℂ × ℂ => (g q.1,g q.2))
        (hF (g p.1,g p.2) ⟨hmap hp.1,hmap hp.2⟩) hpairs
    obtain ⟨C,hC,hb⟩ := OMA.T70TerraBi.joint_analytic_mixed_bound
      (fun p : ℂ × ℂ => F (g p.1,g p.2)) (2001/4000:ℝ) (1001/2000:ℝ) hr hrr hcomp
    refine ⟨max C 1, le_max_right _ _, ?_⟩
    intro i j
    exact (hb i j).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
end OMA.T70TerraGlue
end

section
namespace OMA.T70Sol

open Finset Matrix
open scoped BigOperators Nat

lemma det_under_unit_lower_change {n : ℕ} (L A : Matrix (Fin n) (Fin n) ℂ)
    (lower : L.IsLowerTriangular) (one : ∀ i, L i i=1) :
    (L*A*L.transpose).det=A.det := by
  have hd : L.det=1 := by
    simp [Matrix.det_of_isLowerTriangular L lower,one]
  simp [Matrix.det_mul,hd]

lemma det_le_weighted_entries {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    {w : Fin n → ℝ} {C : ℝ}
    (hb : ∀ i j, ‖B i j‖ ≤ (w i*w j)*C) :
    ‖B.det‖ ≤ (n ! : ℝ)*(∏ i,w i)^2*C^n := by
  classical
  rw [Matrix.det_apply]
  have bound (s : Equiv.Perm (Fin n)) :
      ‖Equiv.Perm.sign s • ∏ i, B (s i) i‖ ≤ (∏ i,w i)^2*C^n := by
    have sign : ‖Equiv.Perm.sign s • ∏ i, B (s i) i‖ = ‖∏ i, B (s i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> simp [h]
    rw [sign, norm_prod]
    calc
      (∏ i, ‖B (s i) i‖) ≤ ∏ i, (w (s i)*w i)*C :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hb (s i) i)
      _ = (∏ i,w i)^2*C^n := by
        rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Equiv.prod_comp]
        simp [pow_two]
  calc
    ‖∑ s : Equiv.Perm (Fin n), Equiv.Perm.sign s • ∏ i, B (s i) i‖ ≤
        ∑ s : Equiv.Perm (Fin n), ‖Equiv.Perm.sign s • ∏ i, B (s i) i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _s : Equiv.Perm (Fin n), (∏ i,w i)^2*C^n :=
      Finset.sum_le_sum (fun s _ => bound s)
    _ = (n ! : ℝ)*(∏ i,w i)^2*C^n := by simp [Fintype.card_perm,mul_assoc]

lemma det_transfer_from_coefficients {n : ℕ}
    (A N B L : Matrix (Fin n) (Fin n) ℂ)
    (lower : L.IsLowerTriangular) (one : ∀ i, L i i=1)
    (hA : A = Matrix.diagonal (fun i => ((i.val+1)! : ℂ))*N*
      Matrix.diagonal (fun i => ((i.val+1)! : ℂ)))
    (hB : B=L*N*L.transpose)
    {w : Fin n → ℝ} {C : ℝ}
    (hb : ∀ i j, ‖B i j‖ ≤ (w i*w j)*C) :
    ‖A.det‖ ≤ (n ! : ℝ)*(∏ i : Fin n, ((i.val+1)! : ℝ))^2*
      (∏ i,w i)^2*C^n := by
  have hdet : N.det=B.det := (hB ▸ det_under_unit_lower_change L N lower one).symm
  have hnorm : ‖A.det‖ =
      (∏ i : Fin n, ((i.val+1)! : ℝ))^2*‖B.det‖ := by
    rw [hA, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hdet,
      norm_mul,norm_mul,norm_prod]
    simp only [Complex.norm_natCast]
    ring
  rw [hnorm]
  calc
    (∏ i : Fin n, ((i.val+1)! : ℝ))^2*‖B.det‖ ≤
        (∏ i : Fin n, ((i.val+1)! : ℝ))^2*((n ! : ℝ)*(∏ i,w i)^2*C^n) :=
      mul_le_mul_of_nonneg_left (det_le_weighted_entries hb) (sq_nonneg _)
    _ = _ := by ring

end OMA.T70Sol
end

section
namespace OMA.T70Sol

open Finset Set Real
open scoped BigOperators Nat Interval

private lemma log_factorial_as_sum (n : ℕ) :
    log (n ! : ℝ)=∑ i ∈ range n, log (1+(i:ℝ)) := by
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  rw [Real.log_prod (fun i _ => by positivity)]
  simp [add_comm]

lemma log_factorial_le_integral (n : ℕ) :
    log (n ! : ℝ) ≤ ((n:ℝ)+1)*log ((n:ℝ)+1)-n := by
  have mono : MonotoneOn log (Icc (1:ℝ) (1+(n:ℝ))) :=
    strictMonoOn_log.monotoneOn.mono (fun x hx => show 0<x from lt_of_lt_of_le zero_lt_one hx.1)
  have h := mono.sum_le_integral
  rw [← log_factorial_as_sum,integral_log,Real.log_one] at h
  rw [show (1+(n:ℝ))=(n:ℝ)+1 by ring] at h
  linarith only [h]

lemma log_factorial_le_nlog (n : ℕ) :
    log (n ! : ℝ) ≤ (n:ℝ)*log n := by
  rw [log_factorial_as_sum]
  calc
    ∑ i ∈ range n, log (1+(i:ℝ)) ≤ ∑ _i ∈ range n, log (n:ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have h : i+1 ≤ n := by simpa [Nat.succ_le_iff,Finset.mem_range] using hi
      exact Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 1+i≤n))
    _ = _ := by simp

private lemma two_mul_sum_succ (n : ℕ) :
    2*(∑ i ∈ range n, ((i:ℝ)+1))=(n:ℝ)*((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun i : ℕ => (i:ℝ)+1) n, Nat.cast_succ]
    linarith [ih]

private lemma integral_xlog {b : ℝ} (hb : 2≤b) :
    (∫ x in (2:ℝ)..b, x*log x) = b^2/2*log b-b^2/4-(2*log 2-1) := by
  let antiderivative := fun x : ℝ => x^2/2*log x-x^2/4
  have dh (x : ℝ) (hx : 0<x) :
      HasDerivAt antiderivative (x*log x) x := by
    have h := ((((hasDerivAt_id x).pow 2).div_const 2).mul
      (hasDerivAt_log hx.ne')).sub (((hasDerivAt_id x).pow 2).div_const 4)
    convert h using 1
    all_goals first | rfl |
      (change x*log x = 2*x^1*1/2*log x+x^2/2*x⁻¹-2*x^1*1/4
       field_simp [hx.ne'] <;> ring)
  have hcont : ContinuousOn (fun x : ℝ => x*log x) (uIcc 2 b) := by
    apply continuous_id.continuousOn.mul
    exact continuousOn_log.mono (by rw [uIcc_of_le hb]; intro x hx; exact (by linarith [hx.1] : x≠0))
  calc
    _ = antiderivative b-antiderivative 2 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hcont.intervalIntegrable
      intro x hx
      rw [uIcc_of_le hb] at hx
      exact dh x (by linarith [hx.1])
    _ = _ := by dsimp [antiderivative]; ring

lemma twice_sum_log_factorial_upper (n : ℕ) (hn : 0<n) :
    2*(∑ i ∈ range n, log ((i+1)! : ℝ)) ≤
      (n:ℝ)^2*(log n-3/2)+8*(n:ℝ)*log n+20*(n:ℝ) := by
  have hx : (1:ℝ)≤n := by exact_mod_cast hn
  have hp : 0<(n:ℝ) := by positivity
  have hlog : 0≤log (n:ℝ) := log_nonneg hx
  have hmono : MonotoneOn (fun x : ℝ => x*log x) (Icc 2 (2+(n:ℝ))) := by
    intro x hxa y hya hxy
    have hx2 : (1:ℝ)≤x := by linarith [hxa.1]
    exact mul_le_mul hxy (log_le_log (by linarith) hxy) (log_nonneg hx2) (by linarith [hya.1])
  have hint := hmono.sum_le_integral
  rw [integral_xlog (by linarith : (2:ℝ)≤2+(n:ℝ))] at hint
  have hsum : (∑ i ∈ range n, log ((i+1)! : ℝ)) ≤
      (∑ i ∈ range n, (2+(i:ℝ))*log (2+(i:ℝ))) -
      (∑ i ∈ range n, ((i:ℝ)+1)) := by
    calc
      _ ≤ ∑ i ∈ range n, ((2+(i:ℝ))*log (2+(i:ℝ))-((i:ℝ)+1)) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [Nat.cast_add,Nat.cast_one,show (i:ℝ)+1+1=2+(i:ℝ) by ring] using
          log_factorial_le_integral (i+1)
      _ = _ := by simp only [Finset.sum_sub_distrib]
  have hbase : 2*(∑ i ∈ range n, log ((i+1)! : ℝ)) ≤
      (2+(n:ℝ))^2*log (2+(n:ℝ))-(2+(n:ℝ))^2/2-
        (n:ℝ)*((n:ℝ)+1)-4*log 2+2 := by
    linarith [two_mul_sum_succ n]
  have hlogplus : log (2+(n:ℝ)) ≤ log (n:ℝ)+2/(n:ℝ) := by
    have h := log_le_sub_one_of_pos (show 0<(2+(n:ℝ))/(n:ℝ) by positivity)
    rw [log_div (by positivity) hp.ne'] at h
    have eq : (2+(n:ℝ))/(n:ℝ)-1=2/(n:ℝ) := by field_simp [hp.ne']; ring
    rw [eq] at h
    linarith
  have hterm := mul_le_mul_of_nonneg_left hlogplus (sq_nonneg (2+(n:ℝ)))
  have hratio : (2+(n:ℝ))^2*(2/(n:ℝ)) ≤ 18*(n:ℝ) := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hp).mpr
    have hcross := mul_le_mul (show 2+(n:ℝ)≤3*(n:ℝ) by linarith)
      (show 2+(n:ℝ)≤3*(n:ℝ) by linarith) (by positivity) (by positivity)
    nlinarith only [hcross]
  have hlead : (2+(n:ℝ))^2*log (n:ℝ) ≤ (n:ℝ)^2*log n+8*(n:ℝ)*log n := by
    have hround := mul_le_mul_of_nonneg_right (show (2+(n:ℝ))^2≤(n:ℝ)^2+8*(n:ℝ) by nlinarith) hlog
    nlinarith only [hround]
  have htwo : 0≤log (2:ℝ) := log_nonneg (by norm_num)
  nlinarith [hbase,hterm,hratio,hlead,htwo,hx]

end OMA.T70Sol
end

section
namespace OMA.T70Sol

open Filter Topology

lemma not_tendsto_of_log_bound
    {a e : ℕ → ℝ} {r : ℝ} (hr : 1/2 < r)
    (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, Real.log (a n)/(n:ℝ)^2-Real.log n ≤
      -(3/2:ℝ)-Real.log r+e n) :
    ¬Tendsto (fun n : ℕ => (a n)^(1/(n:ℝ)^2)/(n:ℝ)) atTop
      (𝓝 (2*Real.exp (-(3/2:ℝ)))) := by
  intro hlim
  have hpos : 0 < r := by linarith
  have herror : Tendsto (fun n => (-(3/2:ℝ)-Real.log r)+e n) atTop
      (𝓝 (-(3/2:ℝ)-Real.log r)) := by
    simpa using (tendsto_const_nhds.add he :
      Tendsto (fun n => (-(3/2:ℝ)-Real.log r)+e n) atTop
        (𝓝 ((-(3/2:ℝ)-Real.log r)+0)))
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp herror
  have hpoint : ∀ᶠ n in atTop,
      (a n)^(1/(n:ℝ)^2)/(n:ℝ) ≤ Real.exp (-(3/2:ℝ)-Real.log r+e n) := by
    filter_upwards [hb, eventually_gt_atTop (0:ℕ)] with n h hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    calc
      (a n)^(1/(n:ℝ)^2)/(n:ℝ) ≤ |(a n)^(1/(n:ℝ)^2)|/(n:ℝ) :=
        div_le_div_of_nonneg_right (le_abs_self _) hn'.le
      _ ≤ Real.exp (Real.log (a n)*(1/(n:ℝ)^2))/(n:ℝ) :=
        div_le_div_of_nonneg_right (Real.abs_rpow_le_exp_log_mul _ _) hn'.le
      _ = Real.exp (Real.log (a n)/(n:ℝ)^2-Real.log n) := by
        rw [show Real.log (a n)*(1/(n:ℝ)^2)=Real.log (a n)/(n:ℝ)^2 by ring,
          Real.exp_sub,Real.exp_log hn']
      _ ≤ _ := Real.exp_le_exp.mpr h
  have hfinal := le_of_tendsto_of_tendsto hlim hexp hpoint
  rw [Real.exp_sub,Real.exp_log hpos] at hfinal
  have hstrict : Real.exp (-(3/2:ℝ))/r < 2*Real.exp (-(3/2:ℝ)) := by
    apply (div_lt_iff₀ hpos).mpr
    have h := mul_lt_mul_of_pos_left (show 1<2*r by linarith) (Real.exp_pos (-(3/2:ℝ)))
    simpa only [one_mul, mul_one, mul_left_comm, mul_comm, mul_assoc] using h
  exact (not_le_of_gt hstrict) hfinal

end OMA.T70Sol
end

section
namespace OMA.T70Sol

open Filter Topology Real Finset
open scoped BigOperators Nat

lemma not_tendsto_of_factorial_bound
    {a : ℕ → ℝ} {r C : ℝ} (hr : 1/2 < r) (hr₁ : r≤1) (hC : 1≤C)
    (hb : ∀ᶠ n in atTop, |a n| ≤ (n ! : ℝ)*
      (∏ i ∈ range n, ((i+1)! : ℝ))^2*(r⁻¹)^(n*(n+1))*C^n) :
    ¬Tendsto (fun n : ℕ => (a n)^(1/(n:ℝ)^2)/(n:ℝ)) atTop
      (𝓝 (2*exp (-(3/2:ℝ)))) := by
  let e := fun n : ℕ => 9*(log (n:ℝ)/(n:ℝ))+(20-log r+log C)/(n:ℝ)
  have hratio : Tendsto (fun n : ℕ => log (n:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (hratio.const_mul 9).add
      (tendsto_const_div_atTop_nhds_zero_nat (20-log r+log C))
  apply not_tendsto_of_log_bound hr he
  filter_upwards [hb, eventually_gt_atTop (0:ℕ)] with n hn hnpos
  let P := ∏ i ∈ range n, ((i+1)! : ℝ)
  have hs : (0:ℝ)<n := by exact_mod_cast hnpos
  have hrpos : 0<r := by linarith
  have hCpos : 0<C := by linarith
  have hN : (1:ℝ)≤ n ! := by exact_mod_cast (Nat.factorial_pos n)
  have hP : (1:ℝ)≤P := by
    exact Finset.one_le_prod fun i _ => by exact_mod_cast (Nat.factorial_pos (i+1))
  have hPpos : 0<P := by linarith
  have hi : (1:ℝ)≤r⁻¹ := (one_le_inv₀ hrpos).mpr hr₁
  have hbase : (1:ℝ)≤(n ! : ℝ)*P^2*r⁻¹^(n*(n+1))*C^n := by
    calc
      (1:ℝ) = 1*1*1*1 := by norm_num
      _ ≤ _ := by
        exact mul_le_mul (mul_le_mul (mul_le_mul hN (one_le_pow₀ hP) (by norm_num) (by positivity))
          (one_le_pow₀ hi) (by norm_num) (by positivity))
          (one_le_pow₀ hC) (by norm_num) (by positivity)
  have hlog : log (a n) ≤ log ((n ! : ℝ)*P^2*r⁻¹^(n*(n+1))*C^n) := by
    rw [← log_abs]
    by_cases hz : a n=0
    · simpa [hz] using log_nonneg hbase
    · exact log_le_log (abs_pos.mpr hz) hn
  have hlogP : log P = ∑ i ∈ range n, log ((i+1)! : ℝ) := by
    exact log_prod (fun i _ => by positivity)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at hlog
  simp only [log_pow,log_inv,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add,Nat.cast_one,hlogP] at hlog
  have htotal : log (a n) ≤
      (n:ℝ)^2*(log n-3/2-log r) + 9*(n:ℝ)*log n+(20-log r+log C)*(n:ℝ) := by
    nlinarith only [hlog, log_factorial_le_nlog n, twice_sum_log_factorial_upper n hnpos]
  have hdiv := sub_le_sub_right (div_le_div_of_nonneg_right htotal (sq_nonneg (n:ℝ))) (log (n:ℝ))
  have heq :
      ((n:ℝ)^2*(log n-3/2-log r) + 9*(n:ℝ)*log n+(20-log r+log C)*(n:ℝ)) /
          (n:ℝ)^2 - log n = -(3/2:ℝ)-log r+e n := by
    dsimp [e]
    field_simp [hs.ne']
    ring
  rw [heq] at hdiv
  exact hdiv

end OMA.T70Sol
end

section
namespace OMA.T70Sol

open Filter Topology Matrix Finset
open scoped BigOperators Nat

private lemma exponent_sum (n : ℕ) :
    (∑ i ∈ range n, (i+1))*2=n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    calc
      ((∑ i ∈ range n, (i+1))+(n+1))*2 =
          (∑ i ∈ range n,(i+1))*2+2*(n+1) := by ring
      _ = _ := by rw [ih]; ring

lemma geometric_weight_product (n : ℕ) (r : ℝ) :
    (∏ i : Fin n, (r⁻¹)^(i.val+1))^2=(r⁻¹)^(n*(n+1)) := by
  rw [Finset.prod_pow_eq_pow_sum,← pow_mul,Fin.sum_univ_eq_sum_range
    (fun i : ℕ => i+1),exponent_sum]

lemma not_tendsto_of_coefficient_matrices
    {a : ℕ → ℝ} {r C : ℝ} (hr : 1/2 < r) (hr₁ : r≤1) (hC : 1≤C)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℂ)
    (ha : ∀ n, (A n).det=(a n : ℂ))
    (hcoeff : ∀ᶠ n in atTop,
      ∃ N B L : Matrix (Fin n) (Fin n) ℂ,
        L.IsLowerTriangular ∧ (∀ i,L i i=1) ∧
        A n = diagonal (fun i => ((i.val+1)! : ℂ))*N*
          diagonal (fun i => ((i.val+1)! : ℂ)) ∧
        B=L*N*L.transpose ∧
        ∀ i j, ‖B i j‖ ≤ ((r⁻¹)^(i.val+1)*(r⁻¹)^(j.val+1))*C) :
    ¬Tendsto (fun n : ℕ => (a n)^(1/(n:ℝ)^2)/(n:ℝ)) atTop
      (𝓝 (2*Real.exp (-(3/2:ℝ)))) := by
  apply not_tendsto_of_factorial_bound hr hr₁ hC
  filter_upwards [hcoeff] with n h
  obtain ⟨N,B,L,hl,hone,hA,hB,hb⟩ := h
  have bound := det_transfer_from_coefficients (A n) N B L hl hone hA hB hb
  rw [ha,Complex.norm_real,Real.norm_eq_abs,geometric_weight_product,
    Fin.prod_univ_eq_prod_range (fun i : ℕ => ((i+1)! : ℝ))] at bound
  exact bound

end OMA.T70Sol
end

section
namespace OMA.T70Sol

open Filter Topology Matrix PowerSeries
open scoped BigOperators Nat PowerSeries

lemma not_tendsto_of_substituted_coeff_bound
    (M : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ n (i j : Fin n),
      M n i j = (i.val+1:ℤ)^(j.val+1)*(j.val+1:ℤ)^(i.val+1))
    {r C : ℝ} (hr : 1/2 < r) (hr₁ : r≤1) (hC : 1≤C)
    (g : ℂ⟦X⟧) (hg₀ : constantCoeff g=0) (hg₁ : coeff 1 g=1)
    (N : ℕ→ℕ→ℂ)
    (hN : ∀ i j, 0 < i → 0 < j →
      N i j = (i:ℂ)^j*(j:ℂ)^i/((i.factorial:ℂ)*(j.factorial:ℂ)))
    (hb : ∀ i j, 0 < i → 0 < j →
      let H : ℂ⟦X⟧ := mk fun k => coeff i ((mk fun l => N l k).subst g)
      ‖coeff j (H.subst g)‖ ≤ C / r^(i+j)) :
    ¬Tendsto (fun n : ℕ => ((M n).det:ℝ)^(1/(n:ℝ)^2)/(n:ℝ)) atTop
      (𝓝 (2*Real.exp (-3/2))) := by
  have er : (-3/2:ℝ) = -(3/2:ℝ) := by ring
  rw [er]
  let A (n : ℕ) := (M n).map (fun x=> (x:ℂ))
  have ha (n) : (A n).det = (((M n).det : ℝ) : ℂ) := by
    rw [Complex.ofReal_intCast]
    exact (Int.cast_det (M n)).symm
  refine not_tendsto_of_coefficient_matrices hr hr₁ hC A ha ?_
  filter_upwards with n
  let L : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => coeff (i.val+1) (g^(j.val+1))
  let Nn : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => N (i.val+1) (j.val+1)
  let H (i : ℕ) : ℂ⟦X⟧ := mk fun k => coeff i ((mk fun l => N l k).subst g)
  let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => coeff (j.val+1) ((H (i.val+1)).subst g)
  obtain ⟨hl,hdiag,heq⟩ : L.IsLowerTriangular ∧ (∀ i,L i i=1) ∧ B=L*Nn*L.transpose :=
    separate_substitution_matrix hg₀ hg₁ N n
  refine ⟨Nn,B,L,hl,hdiag,?_,heq,?_⟩
  · ext i j
    simp only [A, Matrix.map_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Nn, Matrix.of_apply, hM, Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_natCast,
      Int.cast_one]
    rw [hN _ _ (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)]
    have hi : ((i.val+1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj : ((j.val+1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp
  · intro i j
    change ‖coeff (j.val+1) ((H (i.val+1)).subst g)‖ ≤ _
    have bound := hb _ _ (Nat.zero_lt_succ i.val) (Nat.zero_lt_succ j.val)
    refine bound.trans_eq ?_
    rw [pow_add,div_eq_mul_inv,_root_.mul_inv_rev]
    simp only [inv_pow,Nat.succ_eq_add_one]
    ring

end OMA.T70Sol
end

section
namespace OMA.T70Sol

open PowerSeries Filter Topology Finset
open scoped PowerSeries BigOperators Nat

noncomputable def jetSeries (f : ℂ→ℂ) : ℂ⟦X⟧ :=
  mk fun n => iteratedDeriv n f 0/(n.factorial:ℂ)

@[simp] lemma jetSeries_coeff (f : ℂ→ℂ) (n : ℕ) :
    coeff n (jetSeries f)=iteratedDeriv n f 0/(n.factorial:ℂ) := coeff_mk _ _

@[simp] lemma jetSeries_constantCoeff (f : ℂ→ℂ) :
    constantCoeff (jetSeries f)=f 0 := by
  rw [←coeff_zero_eq_constantCoeff_apply,jetSeries_coeff]
  simp

lemma jetSeries_hasFPowerSeriesAt {f : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ (fun n => coeff n (jetSeries f))) 0 := by
  simpa using hf.hasFPowerSeriesAt

lemma jetSeries_eventuallyEq {f g : ℂ→ℂ} (h : f =ᶠ[𝓝 0] g) :
    jetSeries f=jetSeries g := by
  ext n
  simp only [jetSeries_coeff,h.iteratedDeriv_eq n]

@[simp] lemma jetSeries_const (a : ℂ) : jetSeries (fun _=>a)=C a := by
  ext n
  cases n <;> simp [jetSeries_coeff,coeff_C,iteratedDeriv_const]

@[simp] lemma jetSeries_one : jetSeries (fun _=>1)=1 := by rw [jetSeries_const,map_one]

@[simp] lemma jetSeries_id : jetSeries (fun z=>z)=X := by
  ext n
  rw [jetSeries_coeff,iteratedDeriv_fun_id_zero,coeff_X]
  split_ifs with h
  · subst n
    simp
  · simp

lemma jetSeries_deriv (f : ℂ→ℂ) :
    jetSeries (deriv f)=PowerSeries.derivative ℂ (jetSeries f) := by
  ext n
  rw [coeff_derivative,jetSeries_coeff,jetSeries_coeff,←iteratedDeriv_succ',Nat.factorial_succ,
    Nat.cast_mul]
  have fac : (n.factorial:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have pos : ((n+1:ℕ):ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  field_simp
  push_cast
  rfl

lemma jetSeries_mul {f g : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetSeries (fun z=>f z*g z)=jetSeries f*jetSeries g := by
  ext n
  rw [jetSeries_coeff,iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,coeff_mul,
    Nat.antidiagonal_eq_map,Finset.sum_map,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [jetSeries_coeff]
  change (n.choose i:ℂ)*iteratedDeriv i f 0*iteratedDeriv (n-i) g 0/(n.factorial:ℂ) =
    (iteratedDeriv i f 0/(i.factorial:ℂ))*(iteratedDeriv (n-i) g 0/((n-i).factorial:ℂ))
  have fac : (n.factorial:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have fi : (i.factorial:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have fj : ((n-i).factorial:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc : (n.choose i:ℂ)*(i.factorial:ℂ)*((n-i).factorial:ℂ)=(n.factorial:ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
  field_simp
  linear_combination iteratedDeriv i f 0 * iteratedDeriv (n-i) g 0 * hc

lemma jetSeries_pow {f : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    jetSeries (fun z=>f z^n)=(jetSeries f)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ]
    rw [jetSeries_mul (f:=fun z=>f z^n) (hf.pow n) hf,ih]

lemma jetSeries_const_mul (a : ℂ) (f : ℂ→ℂ) :
    jetSeries (fun z=>a*f z)=C a*jetSeries f := by
  ext n
  rw [jetSeries_coeff,coeff_C_mul,jetSeries_coeff,iteratedDeriv_const_mul_field]
  ring

private lemma TaylorPoly_coeff (f : ℂ→ℂ) (n m : ℕ) (hm : m≤n) :
    iteratedDeriv m (fun z=>∑ k ∈ range (n+1),coeff k (jetSeries f)*z^k) 0 =
      iteratedDeriv m f 0 := by
  rw [iteratedDeriv_fun_sum (fun k hk=>by fun_prop)]
  simp only [iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero,Nat.cast_ite,
    Nat.cast_zero,mul_ite,mul_zero,Finset.sum_ite_eq]
  simp only [mem_range, Nat.lt_succ_iff, hm, if_true,jetSeries_coeff]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

lemma jetSeries_comp {f g : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hg0 : g 0=0) : jetSeries (f ∘ g)=(jetSeries f).subst (jetSeries g) := by
  ext n
  let T : ℂ→ℂ := fun z=>∑ k ∈ range (n+1), coeff k (jetSeries f)*z^k
  have hT : AnalyticAt ℂ T 0 := by fun_prop
  have hR : AnalyticAt ℂ (f-T) 0 := hf.sub hT
  have hr : (n+1:ℕ) ≤ analyticOrderAt (f-T) 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hR).mpr
    intro m hm
    rw [iteratedDeriv_sub hf.contDiffAt hT.contDiffAt, TaylorPoly_coeff f n m (Nat.le_of_lt_succ hm),
      sub_self]
  have hgord : (1:ℕ) ≤ analyticOrderAt g 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg).mpr
    intro m hm
    have : m=0 := by omega
    subst m
    simpa using hg0
  obtain ⟨R,hRa,hRfac⟩ := (natCast_le_analyticOrderAt hR).mp hr
  obtain ⟨G,hGa,hGfac⟩ := (natCast_le_analyticOrderAt hg).mp hgord
  have hRg : AnalyticAt ℂ (R ∘ g) 0 :=
    (show AnalyticAt ℂ R (g 0) by simpa only [hg0] using hRa).comp hg
  have hfg : AnalyticAt ℂ (f ∘ g) 0 :=
    (show AnalyticAt ℂ f (g 0) by simpa only [hg0] using hf).comp hg
  have hTg : AnalyticAt ℂ (T ∘ g) 0 :=
    (show AnalyticAt ℂ T (g 0) by simpa only [hg0] using hT).comp hg
  have htend : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [hg0] using hg.continuousAt.tendsto
  have hcompord : (n+1:ℕ) ≤ analyticOrderAt ((f ∘ g)-(T ∘ g)) 0 := by
    apply (natCast_le_analyticOrderAt (hfg.sub hTg)).mpr
    refine ⟨fun z=>G z^(n+1)*(R ∘ g) z,(hGa.pow _).mul hRg,?_⟩
    have hr' : ∀ᶠ z in 𝓝 0, (f-T) (g z) = (g z-0)^(n+1) • R (g z) :=
      htend.eventually hRfac
    filter_upwards [hr',hGfac] with z h₁ h₂
    change f (g z)-T (g z) = _
    change f (g z)-T (g z) = _ at h₁
    rw [h₁]
    simp only [sub_zero,smul_eq_mul,pow_one,Function.comp_apply] at h₂ ⊢
    rw [show (g z)^(n+1)=(z*G z)^(n+1) from congrArg (· ^ (n+1)) h₂,mul_pow]
    ring
  have hvan := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hfg.sub hTg)).mp
    hcompord n n.lt_succ_self
  rw [iteratedDeriv_sub hfg.contDiffAt hTg.contDiffAt] at hvan
  have hgzero : constantCoeff (jetSeries g)=0 := by simpa using hg0
  rw [jetSeries_coeff,sub_eq_zero.mp hvan]
  change iteratedDeriv n (fun z=>∑ k ∈ range (n+1),coeff k (jetSeries f)*g z^k) 0 /
    (n.factorial:ℂ) = _
  have hs (k : ℕ) (_hk : k ∈ range (n+1)) :
      ContDiffAt ℂ n (fun z=>coeff k (jetSeries f)*g z^k) 0 :=
    (analyticAt_const.mul (hg.pow k)).contDiffAt
  rw [iteratedDeriv_fun_sum hs,
    Finset.sum_div,coeff_subst' (HasSubst.of_constantCoeff_zero' hgzero)]
  rw [finsum_eq_sum_of_support_subset (s:=range (n+1)) _ ?_]
  · apply Finset.sum_congr rfl
    intro k _
    rw [iteratedDeriv_const_mul_field,mul_div_assoc,←jetSeries_coeff,jetSeries_pow hg,smul_eq_mul]
  · intro k hk
    by_contra hn
    have hkn : n<k := by simpa [mem_range] using hn
    simp [Function.mem_support,coeff_pow_before_degree hgzero hkn] at hk

lemma jetSeries_comp_coeff {f g : ℂ→ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hg0 : g 0=0) (n : ℕ) :
    coeff n (jetSeries (f ∘ g)) =
      ∑ k ∈ range (n+1), coeff k (jetSeries f)*coeff n (jetSeries (fun z=>g z^k)) := by
  have hgzero : constantCoeff (jetSeries g)=0 := by simpa using hg0
  rw [jetSeries_comp hf hg hg0, coeff_subst' (HasSubst.of_constantCoeff_zero' hgzero)]
  rw [finsum_eq_sum_of_support_subset (s:=range (n+1)) _ ?_]
  · simp only [jetSeries_pow hg,smul_eq_mul]
  · intro k hk
    by_contra hn
    have hkn : n<k := by simpa [mem_range] using hn
    simp [Function.mem_support,coeff_pow_before_degree hgzero hkn] at hk

end OMA.T70Sol
end

section
namespace OMA.A096732Euler

noncomputable def eul (f : ℂ → ℂ) (z : ℂ) := z*deriv f z
noncomputable def orbit (f : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => f
  | n+1 => eul (orbit f n)

lemma analytic_orbit {f : ℂ → ℂ} (hf : ∀ z, AnalyticAt ℂ f z)
    (n : ℕ) (z : ℂ) : AnalyticAt ℂ (orbit f n) z := by
  induction n generalizing z with
  | zero => exact hf z
  | succ n ih => exact (analyticAt_id (𝕜:=ℂ)).mul (ih z).deriv

lemma eul_composition {f : ℂ → ℂ} (hf : ∀ z, AnalyticAt ℂ f z) (u : ℂ) (j : ℕ) :
    iteratedDeriv j (fun t => f (u*Complex.exp t)) = fun t => orbit f j (u*Complex.exp t) := by
  induction j with
  | zero => simp [orbit]
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have hd := ((analytic_orbit hf j (u*Complex.exp t)).differentiableAt.hasDerivAt).comp t
      ((Complex.hasDerivAt_exp t).const_mul u)
    simpa [orbit,eul,mul_comm,Function.comp_def] using hd.deriv

lemma analytic_it {f : ℂ → ℂ} (hf : ∀ z, AnalyticAt ℂ f z) (i : ℕ) (z : ℂ) :
    AnalyticAt ℂ (iteratedDeriv i f) z := by
  induction i with
  | zero => simpa using hf z
  | succ i ih => simpa only [iteratedDeriv_succ] using ih.deriv

lemma iterated_eul {f : ℂ → ℂ} (hf : ∀ z, AnalyticAt ℂ f z) (i : ℕ) :
    iteratedDeriv i (eul f) = fun z => z*iteratedDeriv (i+1) f z+(i:ℂ)*iteratedDeriv i f z := by
  induction i with
  | zero => simp only [iteratedDeriv_zero, Nat.cast_zero, zero_mul,add_zero, iteratedDeriv_succ]; rfl
  | succ i ih =>
    rw [iteratedDeriv_succ,ih]
    funext z
    have h := ((hasDerivAt_id z).mul ((analytic_it hf (i+1) z).differentiableAt.hasDerivAt)).add
      (((analytic_it hf i z).differentiableAt.hasDerivAt).const_mul (i:ℂ))
    have hd := h.deriv
    change deriv (fun w => w * iteratedDeriv (i+1) f w+(i:ℂ)*iteratedDeriv i f w) z = _
    simp only [Pi.add_apply,Pi.mul_apply,id_eq,Function.comp_def] at hd
    change deriv (id * iteratedDeriv (i + 1) f + fun y => (i:ℂ)*iteratedDeriv i f y) z = _
    rw [hd]
    simp only [iteratedDeriv_succ,Nat.cast_add_one,id_eq]
    ring

lemma orbit_at_zero {f : ℂ → ℂ} (hf : ∀ z, AnalyticAt ℂ f z) (j i : ℕ) :
    iteratedDeriv i (orbit f j) 0 = (i:ℂ)^j*iteratedDeriv i f 0 := by
  induction j with
  | zero => simp [orbit]
  | succ j ih =>
    simp only [orbit,iterated_eul (analytic_orbit hf j),zero_mul,zero_add,ih,pow_succ]
    ring

lemma deriv_scaled_exp (c : ℂ) (i : ℕ) :
    iteratedDeriv i (fun u => Complex.exp (c*u)) = fun u => c^i*Complex.exp (c*u) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ,ih]
    funext u
    have hd := (((Complex.hasDerivAt_exp (c*u)).comp u ((hasDerivAt_id u).const_mul c)).const_mul (c^i)).deriv
    simpa [pow_succ,mul_comm,mul_left_comm,mul_assoc] using hd

lemma second_extraction (i j : ℕ) :
    iteratedDeriv i (fun u : ℂ => iteratedDeriv j (fun t : ℂ =>
      Complex.exp ((j:ℂ)*u*Complex.exp t)) 0) 0 = (i:ℂ)^j*(j:ℂ)^i := by
  let f := fun u : ℂ => Complex.exp ((j:ℂ)*u)
  have hf : ∀ z, AnalyticAt ℂ f z := by intro z; dsimp [f]; fun_prop
  have eqn : (fun u : ℂ => iteratedDeriv j (fun t : ℂ => Complex.exp ((j:ℂ)*u*Complex.exp t)) 0) =
      orbit f j := by
    funext u
    have h := congrFun (eul_composition hf u j) 0
    simpa [f,mul_assoc] using h
  rw [eqn, orbit_at_zero hf]
  simp [f,deriv_scaled_exp]
end OMA.A096732Euler
end

section
namespace OMA.A096732Final
open Filter Topology PowerSeries OMA.A096732Double OMA.T70Sol
open scoped PowerSeries

lemma normalized_rows (F : ℂ × ℂ → ℂ)
    (h : ∀ j : ℕ, ∀ᶠ z in 𝓝 (0:ℂ),
      J (fun t => F (z,t)) j = J (fun t => Complex.exp ((j:ℂ)*z*Complex.exp t)) j)
    (i j : ℕ) :
    J (fun z => J (fun t => F (z,t)) j) i =
      (i:ℂ)^j*(j:ℂ)^i / ((i.factorial:ℂ)*(j.factorial:ℂ)) := by
  rw [J_germ (h j), ← mixed_as_J (fun z t : ℂ => Complex.exp ((j:ℂ)*z*Complex.exp t))]
  simp only [OMA.T70TerraCauchy.mixedCoeff, OMA.A096732Euler.second_extraction, Nat.cast_mul]

lemma conclude (F : ℂ × ℂ → ℂ) (g : ℂ → ℂ)
    (hg0 : g 0=0) (hg1 : HasDerivAt g 1 0) (ag : AnalyticAt ℂ g 0)
    (hv : ∀ᶠ x in 𝓝 (0:ℂ), AnalyticAt ℂ (fun y => F (g x,y)) 0)
    (hrow : ∀ k, AnalyticAt ℂ (fun z => J (fun y => F (z,y)) k) 0)
    (h : ∀ j : ℕ, ∀ᶠ z in 𝓝 (0:ℂ),
      J (fun t => F (z,t)) j = J (fun t => Complex.exp ((j:ℂ)*z*Complex.exp t)) j)
    (C : ℝ) (hC : 1 ≤ C)
    (hb : ∀ i j : ℕ, ‖OMA.T70TerraCauchy.mixedCoeff (fun x y => F (g x,g y)) i j‖ ≤
      C/(2001/4000:ℝ)^(i+j)) :
    ¬ (type_of% @OMA.S_oeis_a096732.main) := by
  let U := jetSeries g
  have h0 : constantCoeff U=0 := by simpa [U] using hg0
  have h1 : coeff 1 U=1 := by simpa [U] using hg1.deriv
  let N := fun i j => J (fun z => J (fun t => F (z,t)) j) i
  apply not_tendsto_of_substituted_coeff_bound OMA.S_oeis_a096732.M
    (fun n i j => rfl) (r:=2001/4000) (by norm_num) (by norm_num) hC U h0 h1 N
    (fun i j _ _ => normalized_rows F h i j)
  intro i j hi hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  have hc (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (n : ℕ) :
      J (fun x => f (g x)) n = coeff n ((mk (J f)).subst U) := by
    change J (f ∘ g) n = coeff n ((jetSeries f).subst (jetSeries g))
    rw [← jetSeries_comp hf ag hg0,jetSeries_coeff]
    rfl
  have D := double_substitution (fun x y => F (x,y)) g U h0 hg0 ag hv hrow hc i k
  have b := hb i (k+1)
  dsimp only at D
  rw [D] at b
  exact b

end OMA.A096732Final
end

section
namespace OMA.A096732Final
open OMA.A096732Double OMA.T70Sol OMA.A096732Domain Filter Topology PowerSeries

lemma from_germ_extraction
    (extract : ∀ F : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ F (Domain ×ˢ Domain) →
      ((fun q : ℂ × ℂ => F (q.1,q.2*Complex.exp (-q.1*Complex.exp q.2))) =ᶠ[𝓝 0]
      (fun q : ℂ × ℂ => (1-(q.1*Complex.exp q.2)*q.2)⁻¹)) →
      ∀ j : ℕ, ∀ᶠ z in 𝓝 (0:ℂ), 
        coeff j (jetSeries (fun t => F (z,t))) =
        coeff j (jetSeries (fun t => Complex.exp ((j:ℂ)*z*Complex.exp t)))) :
    ¬ (type_of% @OMA.S_oeis_a096732.main) := by
  obtain ⟨F,hF,_,heq⟩ := generatingFunctionOnDomain_analytic
  obtain ⟨g,hg,h0,_,hmap,h1⟩ := disk_chart_exists
  obtain ⟨ag,hv,hrow,C,hC,hb⟩ := OMA.T70TerraGlue.analytic_glue F g hF hg h0 hmap
  apply conclude F g h0 h1 ag hv hrow _ C hC hb
  intro j
  filter_upwards [extract F hF heq j] with z h
  simpa only [J,jetSeries_coeff] using h

end OMA.A096732Final
end

section
namespace OMA.A096732Final
open Filter Topology Set OMA.A096732Domain

lemma split_germ {f h : ℂ × ℂ → ℂ} (e : f =ᶠ[𝓝 0] h) :
    ∀ᶠ u in 𝓝 (0:ℂ), (fun t => f (u,t)) =ᶠ[𝓝 0] (fun t => h (u,t)) := by
  have hset : {p : ℂ × ℂ | f p = h p} ∈ 𝓝 ((0,0):ℂ × ℂ) := e
  rw [nhds_prod_eq] at hset
  obtain ⟨s,hs,t,ht,hsub⟩ := Filter.mem_prod_iff.mp hset
  filter_upwards [hs] with z hz
  filter_upwards [ht] with v hv
  exact hsub ⟨hz,hv⟩

lemma vertical_near_zero (F : ℂ × ℂ → ℂ) (hf : AnalyticOnNhd ℂ F (Domain ×ˢ Domain)) :
    ∀ᶠ u in 𝓝 (0:ℂ), AnalyticAt ℂ (fun t => F (u,t)) 0 := by
  filter_upwards [domain_open.mem_nhds zero_mem] with u hu
  have hp : AnalyticAt ℂ (fun t : ℂ => (u,t)) 0 := by fun_prop
  exact (hf (u,0) ⟨hu,zero_mem⟩).comp hp

end OMA.A096732Final
end

section
namespace T70Luna

open PowerSeries

private lemma pow_unit_cancel
    {R : Type*} [CommRing R] (v w : PowerSeries R) (hvw : v * w = 1)
    (k r : ℕ) : v ^ k * w ^ (k + r) = w ^ r := by
  calc
    v ^ k * w ^ (k + r) = v ^ k * (w ^ k * w ^ r) := by rw [← pow_add]
    _ = (v ^ k * w ^ k) * w ^ r := by ring
    _ = w ^ r := by rw [← mul_pow, hvw, one_pow, one_mul]

lemma monomial_substitution_shape
    {R : Type*} [CommRing R] (v w G : PowerSeries R) (hvw : v * w = 1)
    (hG : G = X * v) (k n : ℕ) (hkn : k ≤ n) :
    G ^ k * derivative R G * w ^ (n + 1) =
      X ^ k * (w ^ (n - k) + X * (derivative R v * w ^ (n - k + 1))) := by
  have hDG : derivative R G = v + X * derivative R v := by
    rw [hG]
    have h := Derivation.leibniz (derivative R) X v
    simpa [smul_eq_mul, derivative_X, mul_comm] using h
  have hn1 : n + 1 = (k + 1) + (n - k) := by omega
  have hn2 : n + 1 = k + (n - k + 1) := by omega
  calc
    G ^ k * derivative R G * w ^ (n + 1) =
        X ^ k * (v ^ (k + 1) * w ^ ((k + 1) + (n-k)) +
          X * (derivative R v * (v ^ k * w ^ (k + (n-k+1))))) := by
      rw [hDG, hG, hn1]
      rw [show k + (n - k + 1) = k + 1 + (n-k) by omega]
      ring
    _ = X ^ k * (w ^ (n-k) + X * (derivative R v * w ^ (n-k+1))) := by
      rw [pow_unit_cancel v w hvw (k + 1) (n-k),
        pow_unit_cancel v w hvw k (n-k+1)]

lemma coefficient_change_monomial_cancel
    {R : Type*} [CommRing R] [CharZero R] [NoZeroDivisors R]
    (v w : PowerSeries R) (hvw : v * w = 1) (m : ℕ) (hm : 0 < m) :
    coeff m (w ^ m + X * (derivative R v * w ^ (m + 1))) = 0 := by
  have hder : derivative R (v * w) = derivative R (1 : PowerSeries R) :=
    congrArg (derivative R) hvw
  have hLeib := Derivation.leibniz (derivative R) v w
  simp only [derivative_one] at hder
  rw [hder] at hLeib
  have hsum : v * derivative R w + derivative R v * w = 0 := by
    have := hLeib
    simp only [smul_eq_mul] at this
    simpa [mul_comm] using this.symm
  have hDw : derivative R w = -(w ^ 2 * derivative R v) := by
    have hcomm : w * v = 1 := by simpa [mul_comm] using hvw
    have hinner : v * derivative R w = -(derivative R v * w) :=
      eq_neg_iff_add_eq_zero.mpr hsum
    calc
      derivative R w = (w * v) * derivative R w := by rw [hcomm, one_mul]
      _ = w * (v * derivative R w) := by ring
      _ = w * (-(derivative R v * w)) := by rw [hinner]
      _ = -(w ^ 2 * derivative R v) := by ring
  have hpow : derivative R (w ^ m) = -((PowerSeries.C (m : R)) *
      (w ^ (m + 1) * derivative R v)) := by
    rw [derivative_pow, hDw]
    calc
      (↑m : PowerSeries R) * w ^ (m - 1) * -(w ^ 2 * derivative R v) =
          -(PowerSeries.C (m : R) * (w ^ (m - 1) * w ^ 2 * derivative R v)) := by
            change PowerSeries.C (m : R) * w ^ (m - 1) * -(w ^ 2 * derivative R v) = _
            ring
      _ = -(PowerSeries.C (m : R) * (w ^ (m + 1) * derivative R v)) := by
        congr 2
        rw [← pow_add, show m - 1 + 2 = m + 1 by omega]
  have hcoeffD : coeff (m - 1) (derivative R (w ^ m)) =
      coeff m (w ^ m) * (m : R) := by
    rw [coeff_derivative]
    have hi : m - 1 + 1 = m := Nat.sub_add_cancel (by omega : 1 ≤ m)
    have hs : ((m - 1 : ℕ) : R) + 1 = (m : R) := by exact_mod_cast hi
    rw [hi, hs]
  rw [hpow] at hcoeffD
  simp only [map_neg, coeff_C_mul] at hcoeffD
  have hcoeffD' : -((m : R) * coeff (m - 1) (derivative R v * w ^ (m + 1))) =
      coeff m (w ^ m) * (m : R) := by
    simpa [mul_comm] using hcoeffD
  have hcancel : (m : R) *
      (coeff m (w ^ m) + coeff (m - 1) (derivative R v * w ^ (m + 1))) = 0 := by
    rw [mul_add, mul_comm (m : R) (coeff m (w ^ m)), ← hcoeffD']
    ring
  have hmcast : (m : R) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum : coeff m (w ^ m) +
      coeff (m - 1) (derivative R v * w ^ (m + 1)) = 0 := by
    rcases mul_eq_zero.mp hcancel with h | h
    · exact (hmcast h).elim
    · exact h
  have hshift : coeff m (X * (derivative R v * w ^ (m + 1))) =
      coeff (m - 1) (derivative R v * w ^ (m + 1)) := by
    rw [← pow_one (X : PowerSeries R)]
    rw [coeff_X_pow_mul']
    rw [if_pos (show 1 ≤ m by omega)]
  rw [map_add, hshift]
  exact hsum

noncomputable def truncation {R : Type*} [CommSemiring R] (a : ℕ → R) (n : ℕ) : PowerSeries R :=
  ∑ k ∈ Finset.range (n + 1), C (a k) * X ^ k

lemma coeff_truncation
    {R : Type*} [CommSemiring R] (F : PowerSeries R) (n m : ℕ) (hm : m ≤ n) :
    coeff m (truncation (fun k => coeff k F) n) = coeff m F := by
  simp [truncation, coeff_X_pow, coeff_C_mul, not_lt.mpr hm]

lemma subst_truncation
    {R : Type*} [CommRing R] (G : PowerSeries R) (hG0 : G.constantCoeff = 0)
    (a : ℕ → R) (n : ℕ) :
    (truncation a n).subst G =
      ∑ k ∈ Finset.range (n + 1), C (a k) * G ^ k := by
  let hsub : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero hG0
  rw [truncation, ← PowerSeries.coe_substAlgHom hsub]
  simp only [map_sum, map_mul, map_pow, PowerSeries.substAlgHom_X]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show C (a k) = algebraMap R (PowerSeries R) (a k) by exact C_eq_algebraMap]
  rw [AlgHom.commutes]

lemma monomial_weighted_coefficient
    {R : Type*} [CommRing R] [CharZero R] [NoZeroDivisors R]
    (v w G : PowerSeries R) (hvw : v * w = 1) (hG : G = X * v)
    (k n : ℕ) (hkn : k ≤ n) :
    coeff n (G ^ k * derivative R G * w ^ (n + 1)) = if k = n then 1 else 0 := by
  rw [monomial_substitution_shape v w G hvw hG k n hkn]
  rw [coeff_X_pow_mul', if_pos hkn]
  by_cases h : k = n
  · subst n
    simp
  · have hm : 0 < n - k := by omega
    have hc := coefficient_change_monomial_cancel v w hvw (n-k) hm
    simpa [h] using hc

lemma finite_coefficient_change
    {R : Type*} [CommRing R] [CharZero R] [NoZeroDivisors R]
    (v w G : PowerSeries R) (hvw : v * w = 1) (hG : G = X * v)
    (a : ℕ → R) (n : ℕ) :
    coeff n ((∑ k ∈ Finset.range (n + 1), C (a k) * G ^ k) *
        derivative R G * w ^ (n + 1)) = a n := by
  rw [show ((∑ k ∈ Finset.range (n + 1), C (a k) * G ^ k) *
      derivative R G * w ^ (n + 1)) =
      (∑ k ∈ Finset.range (n + 1), C (a k) * G ^ k) *
        (derivative R G * w ^ (n + 1)) by ring]
  rw [Finset.sum_mul, map_sum]
  have hassoc (k : ℕ) :
      (C (a k) * G ^ k) * (derivative R G * w ^ (n + 1)) =
        C (a k) * (G ^ k * derivative R G * w ^ (n + 1)) := by ring
  simp_rw [hassoc]
  simp_rw [PowerSeries.coeff_C_mul]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      coeff n (G ^ k * derivative R G * w ^ (n + 1)) = if k = n then 1 else 0 := by
    intro k hk
    apply monomial_weighted_coefficient v w G hvw hG k n
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  change (∑ k ∈ Finset.range (n + 1),
      a k * coeff n (G ^ k * derivative R G * w ^ (n + 1))) = a n
  have hsum :
      (∑ k ∈ Finset.range (n + 1),
        a k * coeff n (G ^ k * derivative R G * w ^ (n + 1))) =
      ∑ k ∈ Finset.range (n + 1), a k * (if k = n then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hterm k hk]
  rw [hsum]
  simp

lemma coefficient_change_truncation
    {R : Type*} [CommRing R] [CharZero R] [NoZeroDivisors R]
    (F v w G : PowerSeries R) (hvw : v * w = 1) (hG : G = X * v)
    (n : ℕ) :
    coeff n ((truncation (fun k => coeff k F) n).subst G *
        derivative R G * w ^ (n + 1)) = coeff n F := by
  have hG0 : G.constantCoeff = 0 := by
    rw [hG]
    simp
  rw [subst_truncation G hG0 (fun k => coeff k F) n]
  exact finite_coefficient_change v w G hvw hG (fun k => coeff k F) n

lemma coefficient_change_full
    {R : Type*} [CommRing R] [CharZero R] [NoZeroDivisors R]
    (F v w G : PowerSeries R) (hvw : v * w = 1) (hG : G = X * v)
    (n : ℕ) :
    coeff n (F.subst G * derivative R G * w ^ (n + 1)) = coeff n F := by
  let T := truncation (fun k => coeff k F) n
  have hG0 : G.constantCoeff = 0 := by rw [hG]; simp
  let hsub : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero hG0
  have hcoeff : ∀ m, m < n + 1 → coeff m (F - T) = 0 := by
    intro m hm
    have hmle : m ≤ n := by omega
    rw [map_sub, coeff_truncation F n m hmle]
    exact sub_self _
  have hdiv : (X : PowerSeries R) ^ (n + 1) ∣ F - T :=
    (X_pow_dvd_iff).2 hcoeff
  rcases hdiv with ⟨H, hH⟩
  have htail : (F - T).subst G = X ^ (n + 1) *
      (v ^ (n + 1) * H.subst G) := by
    rw [hH, subst_mul hsub, subst_pow hsub, subst_X hsub, hG, mul_pow]
    ring
  have htailzero : coeff n ((F - T).subst G * derivative R G * w ^ (n + 1)) = 0 := by
    rw [show (F - T).subst G * derivative R G * w ^ (n + 1) =
        X ^ (n + 1) * ((v ^ (n + 1) * H.subst G) * derivative R G * w ^ (n + 1)) by
          rw [htail]; ring]
    rw [coeff_X_pow_mul', if_neg (by omega)]
  have hdecomp : F.subst G = T.subst G + (F - T).subst G := by
    calc
      F.subst G = (T + (F - T)).subst G := by congr 1 <;> ring
      _ = T.subst G + (F - T).subst G := subst_add hsub T (F - T)
  rw [hdecomp,
    show (T.subst G + (F - T).subst G) * derivative R G * w ^ (n + 1) =
      T.subst G * derivative R G * w ^ (n + 1) +
        (F - T).subst G * derivative R G * w ^ (n + 1) by ring,
    map_add, htailzero]
  rw [coefficient_change_truncation F v w G hvw hG n]
  simp

end T70Luna
end

section
namespace OMA.T70LunaJet

open Filter Topology PowerSeries
open OMA.T70Sol

private noncomputable def vFun (u t : ℂ) : ℂ := Complex.exp (-u * Complex.exp t)
private noncomputable def wFun (u t : ℂ) : ℂ := Complex.exp (u * Complex.exp t)
private noncomputable def gFun (u t : ℂ) : ℂ := t * vFun u t
private noncomputable def hFun (u : ℂ) (j : ℕ) (t : ℂ) : ℂ :=
  Complex.exp ((j : ℂ) * u * Complex.exp t)

lemma local_chart_weight (u t : ℂ) (j : ℕ)
    (hden : 1 - (u * Complex.exp t) * t ≠ 0) :
    (1 - (u * Complex.exp t) * t)⁻¹ * deriv (gFun u) t * (wFun u t) ^ (j + 1) =
      hFun u j t := by
  have hin : HasDerivAt (fun z : ℂ => -u * Complex.exp z)
      (-u * Complex.exp t) t := by
    simpa using (Complex.hasDerivAt_exp t).const_mul (-u)
  have hv := hin.cexp
  have hg := (hasDerivAt_id t).mul hv
  have hder : deriv (gFun u) t =
      Complex.exp (-u * Complex.exp t) * (1 - (u * Complex.exp t) * t) := by
    have : deriv (gFun u) t =
        Complex.exp (-u * Complex.exp t) +
          t * (Complex.exp (-u * Complex.exp t) * (-u * Complex.exp t)) := by
      have hgd := hg.deriv
      change deriv (fun z : ℂ => z * Complex.exp (-u * Complex.exp z)) t = _ at hgd
      change deriv (fun z : ℂ => z * Complex.exp (-u * Complex.exp z)) t = _
      simpa [id_eq, one_mul] using hgd
    rw [this]
    ring
  rw [hder]
  simp only [wFun, hFun]
  rw [← Complex.exp_nat_mul (u * Complex.exp t) (j + 1)]
  field_simp [hden]
  rw [← Complex.exp_add]
  have hexp : -(u * Complex.exp t) + (u * Complex.exp t) * ((j + 1 : ℕ) : ℂ) =
      (u * Complex.exp t) * (j : ℂ) := by push_cast; ring
  rw [hexp]

lemma scalar_first_coefficient_transport
    (F : ℂ → ℂ → ℂ) (u : ℂ) (j : ℕ)
    (hF : AnalyticAt ℂ (fun z => F u z) 0)
    (hloc : (fun t => F u (gFun u t) * deriv (gFun u) t * (wFun u t) ^ (j + 1)) =ᶠ[𝓝 0]
      hFun u j) :
    coeff j (jetSeries (fun z => F u z)) = coeff j (jetSeries (hFun u j)) := by
  let f : ℂ → ℂ := fun z => F u z
  let v : ℂ → ℂ := vFun u
  let w : ℂ → ℂ := wFun u
  let g : ℂ → ℂ := gFun u
  have hv : AnalyticAt ℂ v 0 := by
    change AnalyticAt ℂ (fun t => Complex.exp (-u * Complex.exp t)) 0
    fun_prop
  have hw : AnalyticAt ℂ w 0 := by
    change AnalyticAt ℂ (fun t => Complex.exp (u * Complex.exp t)) 0
    fun_prop
  have hg : AnalyticAt ℂ g 0 := by
    change AnalyticAt ℂ (fun t => t * Complex.exp (-u * Complex.exp t)) 0
    fun_prop
  have hg0 : g 0 = 0 := by simp [g, gFun, vFun]
  have hfg : AnalyticAt ℂ (f ∘ g) 0 := by
    apply (show AnalyticAt ℂ f (g 0) by simpa [hg0] using hF).comp hg
  have hderg : AnalyticAt ℂ (deriv g) 0 := hg.deriv
  have hwpow : AnalyticAt ℂ (fun t => w t ^ (j + 1)) 0 := hw.pow _
  have hVW : jetSeries v * jetSeries w = 1 := by
    calc
      jetSeries v * jetSeries w = jetSeries (fun t => v t * w t) :=
        (jetSeries_mul hv hw).symm
      _ = jetSeries (fun _ => 1) := jetSeries_eventuallyEq (by
        filter_upwards [] with t
        simp [v, w, vFun, wFun, Complex.exp_neg])
      _ = 1 := jetSeries_one
  have hG : jetSeries g = X * jetSeries v := by
    change jetSeries (fun t => t * v t) = X * jetSeries v
    have hm := jetSeries_mul (analyticAt_id (𝕜 := ℂ)) hv
    have hid : jetSeries id = X := by
      change jetSeries (fun z : ℂ => z) = X
      exact jetSeries_id
    calc
      jetSeries (fun t => t * v t) = jetSeries id * jetSeries v := hm
      _ = X * jetSeries v := by rw [hid]
  have hprod : jetSeries (fun t => f (g t) * deriv g t * w t ^ (j + 1)) =
      jetSeries (f ∘ g) * jetSeries (deriv g) * (jetSeries w) ^ (j + 1) := by
    calc
      jetSeries (fun t => f (g t) * deriv g t * w t ^ (j + 1)) =
          jetSeries (fun t => ((f ∘ g) t * deriv g t) * w t ^ (j + 1)) := rfl
      _ = jetSeries (fun t => (f ∘ g) t * deriv g t) *
          jetSeries (fun t => w t ^ (j + 1)) :=
            jetSeries_mul (hfg.mul hderg) hwpow
      _ = jetSeries (f ∘ g) * jetSeries (deriv g) * (jetSeries w) ^ (j + 1) := by
        rw [jetSeries_mul hfg hderg, jetSeries_pow hw]
  have hcomp : jetSeries (f ∘ g) = (jetSeries f).subst (jetSeries g) :=
    jetSeries_comp hF hg hg0
  have hderiv : jetSeries (deriv g) = PowerSeries.derivative ℂ (jetSeries g) :=
    jetSeries_deriv g
  have hlocalJet := jetSeries_eventuallyEq hloc
  have hshape : jetSeries (fun t => f (g t) * deriv g t * w t ^ (j + 1)) =
      (jetSeries f).subst (jetSeries g) * PowerSeries.derivative ℂ (jetSeries g) *
        (jetSeries w) ^ (j + 1) := by
    rw [hprod, hcomp, hderiv]
  have hchange := T70Luna.coefficient_change_full (jetSeries f) (jetSeries v)
    (jetSeries w) (jetSeries g) hVW hG j
  rw [← hshape, hlocalJet] at hchange
  exact hchange.symm

lemma scalar_first_coefficient_transport_eventually
    (F : ℂ → ℂ → ℂ) (j : ℕ)
    (hF : ∀ᶠ u in 𝓝 0, AnalyticAt ℂ (fun z => F u z) 0)
    (hloc : ∀ᶠ u in 𝓝 0,
      (fun t => F u (gFun u t) * deriv (gFun u) t * (wFun u t) ^ (j + 1)) =ᶠ[𝓝 0]
        hFun u j) :
    ∀ᶠ u in 𝓝 0,
      coeff j (jetSeries (fun z => F u z)) = coeff j (jetSeries (hFun u j)) := by
  filter_upwards [hF, hloc] with u hf hl
  exact scalar_first_coefficient_transport F u j hf hl

lemma scalar_first_coefficient_from_chart
    (F : ℂ → ℂ → ℂ) (u : ℂ) (j : ℕ)
    (hF : AnalyticAt ℂ (fun z => F u z) 0)
    (hchart : (fun t => F u (gFun u t)) =ᶠ[𝓝 0]
      fun t => (1 - (u * Complex.exp t) * t)⁻¹) :
    coeff j (jetSeries (fun z => F u z)) = coeff j (jetSeries (hFun u j)) := by
  apply scalar_first_coefficient_transport F u j hF
  have hden : ∀ᶠ t in 𝓝 (0:ℂ), 1 - (u * Complex.exp t) * t ≠ 0 := by
    have hc : ContinuousAt (fun t : ℂ => 1 - (u * Complex.exp t) * t) 0 := by fun_prop
    exact hc.eventually_ne (by simp)
  filter_upwards [hchart, hden] with t ht hd
  rw [ht]
  exact local_chart_weight u t j hd

lemma scalar_first_coefficient_from_chart_eventually
    (F : ℂ → ℂ → ℂ) (j : ℕ)
    (hF : ∀ᶠ u in 𝓝 0, AnalyticAt ℂ (fun z => F u z) 0)
    (hchart : ∀ᶠ u in 𝓝 0,
      (fun t => F u (gFun u t)) =ᶠ[𝓝 0]
        fun t => (1 - (u * Complex.exp t) * t)⁻¹) :
    ∀ᶠ u in 𝓝 0,
      coeff j (jetSeries (fun z => F u z)) = coeff j (jetSeries (hFun u j)) := by
  filter_upwards [hF, hchart] with u hf hc
  exact scalar_first_coefficient_from_chart F u j hf hc

end OMA.T70LunaJet
end

section
open Filter Topology PowerSeries OMA.A096732Final OMA.T70Sol

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a096732.main) := by
  apply from_germ_extraction
  intro F hF heq j
  exact OMA.T70LunaJet.scalar_first_coefficient_from_chart_eventually
    (fun u t => F (u,t)) j (vertical_near_zero F hF) (split_germ heq)
end
