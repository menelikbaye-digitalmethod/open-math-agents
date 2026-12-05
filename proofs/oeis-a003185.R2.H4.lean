import OMAReductions.R_oeis_a003185_R2
import Mathlib

/-!
# Division by a weight-two form on Gamma0(96)

The divisor is η(16z)² η(96z)¹² / (η(32z)⁴ η(48z)⁶).
Its Fourier expansion begins with q³². At every inequivalent cusp its
absolute value after slashing tends to a positive constant. These two facts
allow division of a cusp form precisely when its first 32 coefficients vanish.
-/

namespace Level96

def weighted (v : List (ℕ × ℤ)) (f : ℕ → ℕ) : ℤ :=
  (v.map (fun (d,r) => (f d : ℤ) * r)).sum

end Level96

namespace Level96
open Complex UpperHalfPlane ModularForm Function Filter
open scoped Topology

noncomputable section


def etaProduct (v : List (ℕ × ℤ)) (z : ℍ) : ℂ :=
  (v.map fun (e : ℕ × ℤ) => ModularForm.eta (e.1 * (z:ℂ)) ^ e.2).prod

def euler (q : ℂ) := ∏' n : ℕ, (1 - q^(n+1))
def unitPart (v : List (ℕ × ℤ)) (q : ℂ) : ℂ :=
  (v.map fun e => euler (q^e.1) ^ e.2).prod

private lemma scaledQ (h : ℝ) (d : ℕ) (z : ℂ) : Periodic.qParam h (d*z) = Periodic.qParam h z ^ d := by
  simp only [Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma q24 (z : ℂ) : Periodic.qParam 24 z ^ 24 = Periodic.qParam 1 z := by
  simp only [Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma eta_factor (v : List (ℕ × ℤ)) (z : ℍ) :
    etaProduct v z = Periodic.qParam 24 z ^ weighted v id * unitPart v (Periodic.qParam 1 z) := by
  induction v with
  | nil => simp [etaProduct,weighted,unitPart]
  | cons e v ih =>
    rcases e with ⟨d,r⟩
    simp only [etaProduct,List.map_cons,List.prod_cons] at ih ⊢
    rw [ih]
    simp only [ModularForm.eta,eta_q,scaledQ,weighted,List.map_cons,List.sum_cons,id_eq,
      unitPart,List.prod_cons,mul_zpow,zpow_add₀ (Periodic.qParam_ne_zero _),
      zpow_mul, zpow_natCast,euler]
    ring

private lemma euler_zero : euler 0 = 1 := by simp [euler]
private lemma unit_analytic (v : List (ℕ × ℤ)) (hv : ∀ e ∈ v, 0 < e.1) :
    unitPart v 0 = 1 ∧ AnalyticAt ℂ (unitPart v) 0 := by
  induction v with
  | nil => exact ⟨rfl,analyticAt_const⟩
  | cons e v ih =>
    obtain ⟨val,an⟩ := ih (fun e he => hv e (List.mem_cons_of_mem _ he))
    have hd := hv e List.mem_cons_self
    have zero : euler ((0:ℂ)^e.1) = 1 := by simp [zero_pow hd.ne',euler_zero]
    have eu : AnalyticAt ℂ euler (0:ℂ) :=
      differentiableOn_tprod_one_sub_pow.analyticAt (Metric.ball_mem_nhds _ one_pos)
    have comp : AnalyticAt ℂ (fun q : ℂ => euler (q^e.1)) 0 := by
      have atPow : AnalyticAt ℂ euler ((0:ℂ)^e.1) := by simpa [zero_pow hd.ne'] using eu
      exact atPow.comp (f:=fun q : ℂ => q^e.1) (by fun_prop)
    change euler ((0:ℂ)^e.1)^e.2 * unitPart v 0 = 1 ∧
      AnalyticAt ℂ (fun q => euler (q^e.1)^e.2 * unitPart v q) 0
    exact ⟨by simp [zero,val], (comp.zpow (by simp [zero])).mul an⟩

private lemma cusp_germ (f : ℍ → ℂ) (g : ℂ → ℂ) (hg : ContinuousAt g 0)
    (rep : ∀ z : ℍ, f z = g (Periodic.qParam 1 z)) : cuspFunction 1 f =ᶠ[𝓝 0] g := by
  have punct : cuspFunction 1 f =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0:ℂ) one_pos)] with q hne hball
    have hq : q ≠ 0 := hne
    have him := Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (by simpa using hball) hq
    simp only [cuspFunction, Periodic.cuspFunction_eq_of_nonzero 1 _ hq,comp_apply,
      ofComplex_apply_of_im_pos him, rep ⟨_,him⟩, Periodic.qParam_right_inv one_ne_zero hq]
  apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE punct
  change Periodic.cuspFunction 1 _ 0 = _
  rw [Periodic.cuspFunction_zero_eq_limUnder_nhds_ne]
  exact ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' punct.symm).limUnder_eq

theorem eta_value {v : List (ℕ × ℤ)} {m : ℕ} (weight : weighted v id = 24 * (m:ℤ)) (z : ℍ) :
    etaProduct v z = (Periodic.qParam 1 z)^m * unitPart v (Periodic.qParam 1 z) := by
  rw [eta_factor,weight,zpow_mul,zpow_natCast]
  norm_cast
  rw [q24]

theorem eta_germ {v : List (ℕ × ℤ)} (hv : ∀ e ∈ v, 0 < e.1)
    {m : ℕ} (weight : weighted v id = 24 * (m:ℤ)) :
    unitPart v 0 = 1 ∧ AnalyticAt ℂ (unitPart v) 0 ∧
      cuspFunction 1 (etaProduct v) =ᶠ[𝓝 0] fun q => q^m * unitPart v q := by
  obtain ⟨zero,an⟩ := unit_analytic v hv
  refine ⟨zero,an,cusp_germ _ _ ((show AnalyticAt ℂ (fun q : ℂ => q^m) 0 by fun_prop).mul an).continuousAt ?_⟩
  intro z
  rw [eta_factor,weight,zpow_mul,zpow_natCast]
  norm_cast
  rw [q24]

theorem eta_coeff {v : List (ℕ × ℤ)} (hv : ∀ e ∈ v, 0 < e.1)
    {m n : ℕ} (weight : weighted v id = 24 * (m:ℤ)) (hn : n ≤ m) :
    (qExpansion 1 (etaProduct v)).coeff n = if n = m then 1 else 0 := by
  obtain ⟨u0,au,germ⟩ := eta_germ hv weight
  have p : AnalyticAt ℂ (fun q : ℂ => q^m) 0 := by fun_prop
  rw [qExpansion_coeff, germ.iteratedDeriv_eq n, iteratedDeriv_fun_mul p.contDiffAt au.contDiffAt]
  simp_rw [iteratedDeriv_fun_pow_zero]
  by_cases eq : n = m
  · subst n
    simp [u0,Nat.factorial_ne_zero]
  · have each : ∀ i ∈ Finset.range (n+1), i ≠ m := by
      intro i hi
      have := Finset.mem_range.mp hi
      omega
    rw [Finset.sum_eq_zero (fun i hi => by simp [each i hi])]
    simp [eq]

end
end Level96

namespace Level96
open UpperHalfPlane CongruenceSubgroup ModularForm Function Filter
open OMA.R_oeis_a003185_R2
open scoped Topology

noncomputable section
def divisorRow : List (ℕ × ℤ) := [(16,2),(32,-4),(48,-6),(96,12)]

theorem divisor_data :
    (∀ e ∈ divisorRow, 0 < e.1 ∧ e.1 ∣ 96) ∧
    weighted divisorRow (fun _ => 1) = 4 ∧ weighted divisorRow id = 768 ∧
    weighted divisorRow (fun d => 96/d) % 24 = 0 ∧
    weighted divisorRow (padicValNat 2) % 2 = 0 ∧
    weighted divisorRow (padicValNat 3) % 2 = 0 ∧
    ∀ c : Fin 97, c.val ∣ 96 →
      weighted divisorRow (fun d => (96/d)*Nat.gcd c.val d^2) =
        if c.val = 96 then 73728 else 0 := by decide +kernel

theorem divisor_nonzero (z : ℍ) : etaProduct divisorRow z ≠ 0 := by
  have aux (v : List (ℕ × ℤ)) (pos : ∀ e ∈ v, 0 < e.1) : etaProduct v z ≠ 0 := by
    induction v with
    | nil => exact one_ne_zero
    | cons e v ih =>
      have hz : 0 < ((e.1:ℂ)*(z:ℂ)).im := by
        have := pos e List.mem_cons_self
        have := z.im_pos
        simp; positivity
      exact mul_ne_zero (zpow_ne_zero _ (ModularForm.eta_ne_zero hz))
        (ih fun t h => pos t (List.mem_cons_of_mem _ h))
  exact aux _ (fun e he => ((divisor_data.1 e he).1))

private theorem germD :
    unitPart divisorRow 0 = 1 ∧ AnalyticAt ℂ (unitPart divisorRow) 0 ∧
      cuspFunction 1 (etaProduct divisorRow) =ᶠ[𝓝 0] fun q => q^32 * unitPart divisorRow q :=
  eta_germ (fun e he => (divisor_data.1 e he).1) (by decide +kernel)

/-- The condition on the first 32 coefficients is exactly divisibility by qD
in the ring of analytic germs at infinity. The extra factor q forces the quotient to vanish. -/
theorem divide_germ_iff {k : ℤ} (f : CuspForm (Gamma0 96) k) :
    (∀ i : Fin 32, (qExpansion 1 f).coeff (i.val+1) = 0) ↔
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b 0 ∧
      cuspFunction 1 f =ᶠ[𝓝 0] fun q => q * b q * cuspFunction 1 (etaProduct divisorRow) q := by
  have af := ModularFormClass.analyticAt_cuspFunction_zero f one_pos level_period
  have atLeast : (∀ i : Fin 32, (qExpansion 1 f).coeff (i.val+1) = 0) ↔
      (33:ℕ) ≤ analyticOrderAt (cuspFunction 1 f) 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero af]
    constructor
    · intro vanish n hn
      cases n with
      | zero => simpa using CuspFormClass.cuspFunction_apply_zero f one_pos level_period
      | succ n =>
        have h := vanish ⟨n,by omega⟩
        simpa [qExpansion_coeff,Nat.factorial_ne_zero] using h
    · intro vanish i
      rw [qExpansion_coeff,vanish _ (by omega),mul_zero]
  obtain ⟨u0,au,germ⟩ := germD
  rw [atLeast,natCast_le_analyticOrderAt af]
  constructor
  · rintro ⟨a,ha,he⟩
    refine ⟨fun q => a q / unitPart divisorRow q,ha.div au (by simp [u0]),?_⟩
    have unitNear := au.continuousAt.eventually_ne (show unitPart divisorRow 0 ≠ 0 by simp [u0])
    filter_upwards [he,germ,unitNear] with q hf hd hu
    rw [hf,hd]
    simp only [sub_zero,smul_eq_mul]
    field_simp
  · rintro ⟨b,hb,he⟩
    refine ⟨fun q => b q * unitPart divisorRow q,hb.mul au,?_⟩
    filter_upwards [he,germ] with q hf hd
    rw [hf,hd]
    simp only [sub_zero,smul_eq_mul]
    ring

/-- In the forward direction the actual pointwise quotient tends to zero at infinity. -/
theorem divide_zero_at_infty {k : ℤ} (f : CuspForm (Gamma0 96) k)
    (vanish : ∀ i : Fin 32, (qExpansion 1 f).coeff (i.val+1) = 0) :
    IsZeroAtImInfty (fun z => f z / etaProduct divisorRow z) := by
  obtain ⟨b,hb,eq⟩ := (divide_germ_iff f).mp vanish
  let Q : ℍ → ℂ := fun z => Periodic.qParam 1 z
  have lim : Tendsto Q atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos
  have unitG := lim.eventually germD.2.2
  have fac (z : ℍ) :
      etaProduct divisorRow z = (Q z)^32 * unitPart divisorRow (Q z) := by
    exact eta_value (m:=32) (by decide +kernel) z
  have result : Tendsto (fun z => Q z * b (Q z)) atImInfty (𝓝 0) := by
    simpa only [zero_mul,Function.comp_apply] using lim.mul (hb.continuousAt.tendsto.comp lim)
  apply result.congr'
  filter_upwards [lim.eventually eq,unitG] with z he hd
  rw [SlashInvariantFormClass.eq_cuspFunction f z level_period one_ne_zero] at he
  change cuspFunction 1 (etaProduct divisorRow) (Q z) = _ at hd
  rw [hd,← fac z] at he
  rw [he,mul_div_cancel_right₀ _ (divisor_nonzero z)]

end
end Level96

namespace Level96
open Complex UpperHalfPlane CongruenceSubgroup ModularForm Function Filter
open OMA.R_oeis_a003185_R2 SlashInvariantForm
open scoped Topology ModularForm MatrixGroups Manifold

/-- A modular realization of the displayed eta quotient and a positive lower bound on its other
cusps suffice for the division criterion in every integral weight. -/
theorem division_of_other_cusps (D : ModularForm (Gamma0 96) 2)
    (realize : (⇑D : ℍ → ℂ) = etaProduct divisorRow)
    (other : ∀ γ : SL(2, ℤ), ((γ : GL (Fin 2) ℝ) ∉ (Gamma0 96 : Subgroup (GL (Fin 2) ℝ))) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ z in atImInfty, ε ≤ ‖((⇑D : ℍ → ℂ) ∣[(2:ℤ)] γ) z‖) : H4 := by
  have nz (z : ℍ) : D z ≠ 0 := by rw [show D z = _ from congrFun realize z]; exact divisor_nonzero z
  refine ⟨D,nz,fun k f => ?_⟩
  let quot : ℍ → ℂ := ⇑f / ⇑D
  have equiv (γ : SL(2, ℤ)) : quot ∣[k] γ = (⇑f ∣[k+2] γ) / (⇑D ∣[(2:ℤ)] γ) := by
    simpa only [add_sub_cancel_right] using div_slash_SL2 (k+2) 2 γ (⇑f) (⇑D)
  have fixed (γ : SL(2, ℤ)) (hg : (γ : GL (Fin 2) ℝ) ∈ (Gamma0 96 : Subgroup (GL (Fin 2) ℝ))) :
      quot ∣[k] γ = quot := by
    rw [equiv,SL_slash,SL_slash,slash_action_eqn f _ hg,slash_action_eqn D _ hg]
  constructor
  · intro vanish
    have qi : IsZeroAtImInfty quot := by
      change IsZeroAtImInfty (fun z => f z / D z)
      rw [realize]
      exact divide_zero_at_infty f vanish
    let g : CuspForm (Gamma0 96) k :=
      { toFun := quot
        slash_action_eq' := by
          rintro A ⟨γ,hγ,rfl⟩
          exact fixed γ ⟨_,hγ,rfl⟩
        holo' := f.holo'.div D.holo' nz
        zero_at_cusps' := by
          intro c hc
          rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
          apply (OnePoint.isZeroAt_iff_forall_SL2Z hc).2
          intro γ _
          by_cases hg : (γ : GL (Fin 2) ℝ) ∈ (Gamma0 96 : Subgroup (GL (Fin 2) ℝ))
          · simpa only [fixed γ hg] using qi
          · obtain ⟨ε,hε,lower⟩ := other γ hg
            rw [equiv]
            have z : Tendsto ((⇑f : ℍ → ℂ) ∣[k+2] γ) atImInfty (𝓝 0) :=
              CuspFormClass.zero_at_infty_slash f γ
            change Tendsto _ atImInfty (𝓝 0)
            have ub : Tendsto (fun t => ‖((⇑f : ℍ → ℂ) ∣[k+2] γ) t‖ / ε) atImInfty (𝓝 0) := by
              simpa only [norm_zero,zero_div] using z.norm.div_const ε
            apply squeeze_zero_norm' ?_ ub
            · filter_upwards [lower] with t ht
              rw [Pi.div_apply,norm_div]
              exact div_le_div_of_nonneg_left (norm_nonneg _) hε ht
 }
    refine ⟨g,?_⟩
    ext z
    exact div_mul_cancel₀ (f z) (nz z)
  · rintro ⟨g,rfl⟩ i
    change (qExpansion 1 (⇑g * ⇑D)).coeff _ = 0
    rw [ModularForm.qExpansion_mul_coe one_pos level_period g D,PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have total : p.1 + p.2 = i.val+1 := by simpa using hp
    by_cases h : p.1 = 0
    · rw [h,CuspFormClass.qExpansion_coeff_zero g one_pos level_period,zero_mul]
    · have small : p.2 < 32 := by have := i.isLt; omega
      have hd : ∀ e ∈ divisorRow, 0 < e.1 := fun e he => (divisor_data.1 e he).1
      rw [realize,eta_coeff hd (m:=32) (by decide +kernel) small.le,if_neg small.ne,mul_zero]

end Level96

namespace Level96
open Complex UpperHalfPlane Filter Function ModularForm Matrix Matrix.SpecialLinearGroup CongruenceSubgroup SlashInvariantForm
open scoped Topology MatrixGroups ModularForm

/-- Triangular factorization of diag(m,1) times an integral unimodular matrix. -/
theorem triangular_scale (m : ℕ) (hm : 0 < m) (a b c t : ℤ) (det : a*t-b*c=1) :
    let g := Int.gcd m c
    ∃ h : ℕ, 0 < h ∧ m=g*h ∧ ∃ A B C E s : ℤ,
      A*E-B*C=1 ∧ A*g=m*a ∧ C*g=c ∧ A*s+B*h=m*b ∧ C*s+E*h=t := by
  dsimp only
  let g := Int.gcd m c
  have gp : 0 < g := by
    by_contra! hz
    have dz := Int.gcd_dvd_left (m:ℤ) c
    change (g:ℤ) ∣ m at dz
    rw [show g=0 by omega] at dz
    simp_all
  have gm : g ∣ m := by exact_mod_cast Int.gcd_dvd_left (m:ℤ) c
  obtain ⟨h,eh⟩ := gm
  have ehz : (m:ℤ)=g*(h:ℤ) := by exact_mod_cast eh
  have hp : 0 < h := Nat.pos_of_ne_zero (by rintro rfl; simp_all)
  obtain ⟨C,ec⟩ := Int.gcd_dvd_right (m:ℤ) c
  change c = (g:ℤ)*C at ec
  let u := Int.gcdA m c
  let v := Int.gcdB m c
  have bez : (g:ℤ) = m*u+c*v := Int.gcd_eq_gcd_ab _ _
  let A : ℤ := h*a
  let E : ℤ := u*t
  let B : ℤ := u*m*b-v
  have ea : A*(g:ℤ)=m*a := by dsimp [A]; rw [ehz]; ring
  have eC : C*(g:ℤ)=c := by rw [ec,mul_comm]
  have det' : A*E-B*C=1 := by
    apply mul_right_cancel₀ (show (g:ℤ)≠0 by positivity)
    calc (A*E-B*C)*(g:ℤ) = (m*a)*E-B*c := by rw [←ea,←eC]; ring
         _ = (1:ℤ)*g := by dsimp [B,E]; linear_combination (m:ℤ)*u*det - bez
  have hbot : A*t-C*(m*b)=(h:ℤ) := by
    apply mul_right_cancel₀ (show (g:ℤ)≠0 by positivity)
    calc (A*t-C*(m*b))*(g:ℤ) = (m*a)*t-c*(m*b) := by rw [←ea,←eC]; ring
         _ = (h:ℤ)*g := by linear_combination (m:ℤ)*det + ehz
  refine ⟨h,hp,eh,A,B,C,E,E*(m*b)-B*t,det',ea,eC,?_,?_⟩
  · linear_combination (m*b)*det' - B*hbot
  · linear_combination t*det' - E*hbot

end Level96

namespace Level96
open Complex UpperHalfPlane Filter Function ModularForm Matrix Matrix.SpecialLinearGroup CongruenceSubgroup SlashInvariantForm
open scoped Topology MatrixGroups ModularForm
noncomputable section

def autom (γ : SL(2,ℤ)) (z : ℍ) : ℂ := (γ 1 0:ℂ)*z+(γ 1 1:ℂ)
lemma autom_ne (γ : SL(2,ℤ)) (z : ℍ) : autom γ z ≠ 0 := by
  simpa [autom,denom] using denom_ne_zero (γ : GL (Fin 2) ℝ) z

lemma eta_norm_action (γ : SL(2,ℤ)) (w : ℍ) :
    ‖ModularForm.eta ((γ • w : ℍ):ℂ)‖^2 = ‖autom γ w‖ * ‖ModularForm.eta w‖^2 := by
  have inv : (ModularForm.discriminant ∣[(12:ℤ)] γ) = ModularForm.discriminant := by
    rw [SL_slash]
    exact slash_action_eqn CuspForm.discriminant _ ⟨γ,rfl⟩
  have tr := (slash_action_eq'_iff 12 _ γ w).mp (congrFun inv w)
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 12 ≠ 0)).mp
  have H := congrArg norm tr
  simpa only [discriminant,norm_pow,norm_mul, zpow_ofNat, mul_pow,←pow_mul, autom] using H

def upperTri (g h : ℕ) (s : ℤ) (hg : 0 < g) (hh : 0 < h) (z : ℍ) : ℍ :=
  ⟨((g:ℂ)*z+s)/h,by
    have := z.im_pos
    simp [Complex.div_natCast_im]; positivity⟩

lemma upperTri_im (g h : ℕ) (s : ℤ) (hg : 0<g) (hh : 0<h) (z : ℍ) :
    (upperTri g h s hg hh z).im = g*z.im/h := by simp [upperTri,Complex.div_natCast_im]

lemma scale_action (m : ℕ) (hm : 0 < m) (γ : SL(2,ℤ)) :
    let g := Int.gcd m (γ 1 0)
    ∃ (h : ℕ) (s : ℤ) (hg : 0 < g) (hh : 0 < h), m = g*h ∧
      ∀ z : ℍ, ‖ModularForm.eta ((m:ℂ)*((γ • z : ℍ):ℂ))‖^2 =
        ‖autom γ z‖ / h * ‖ModularForm.eta (upperTri g h s hg hh z)‖^2 := by
  let g := Int.gcd m (γ 1 0)
  have det := γ.property
  rw [Matrix.det_fin_two] at det
  obtain ⟨h,hh,hmul,A,B,C,E,s,det',u,v,w,y⟩ :=
    triangular_scale m hm _ _ _ _ det
  change A*(g:ℤ)=_ at u
  change C*(g:ℤ)=_ at v
  have hg : 0<g := by by_contra! hn; change m=g*h at hmul; simp_all
  let M : SL(2,ℤ) := ⟨!![A,B;C,E],by simpa [Matrix.det_fin_two] using det'⟩
  refine ⟨h,s,hg,hh,hmul,fun z => ?_⟩
  let x := upperTri g h s hg hh z
  have hx : (x:ℂ) = ((g:ℂ)*z+s)/h := rfl
  have h0 : (h:ℂ)≠0 := by exact_mod_cast hh.ne'
  have uc : (A:ℂ)*g=m*(γ 0 0:ℂ) := by exact_mod_cast u
  have vc : (C:ℂ)*g=(γ 1 0:ℂ) := by exact_mod_cast v
  have wc : (A:ℂ)*s+B*(h:ℂ)=m*(γ 0 1:ℂ) := by exact_mod_cast w
  have yc : (C:ℂ)*s+E*(h:ℂ)=(γ 1 1:ℂ) := by exact_mod_cast y
  have den : autom M x = autom γ z / h := by
    change (C:ℂ)*x+E = _; rw [hx,autom]
    field_simp
    linear_combination (z:ℂ)*vc + yc
  have num : (A:ℂ)*x+B = m*((γ 0 0:ℂ)*z+(γ 0 1:ℂ))/h := by
    rw [hx]; field_simp
    linear_combination (z:ℂ)*uc + wc
  have mob (P : SL(2,ℤ)) (t : ℍ) :
      ((P • t : ℍ):ℂ) = ((P 0 0:ℂ)*t+(P 0 1:ℂ))/autom P t := by
    rw [coe_specialLinearGroup_apply]; simp [autom]
  have arg : ((M • x : ℍ):ℂ) = (m:ℂ)*((γ • z : ℍ):ℂ) := by
    rw [mob,mob]
    change ((A:ℂ)*x+B)/autom M x=_
    rw [num,den]; field_simp [autom_ne γ z]
  rw [←arg,eta_norm_action,den,norm_div]
  simp only [Complex.norm_natCast]; rfl

end
end Level96

namespace Level96
open Complex UpperHalfPlane Filter Function ModularForm Matrix Matrix.SpecialLinearGroup CongruenceSubgroup SlashInvariantForm
open scoped Topology MatrixGroups ModularForm
noncomputable section

def radial (z : ℍ) := Real.exp (-Real.pi*z.im/(6*96))
def widthTerm (γ : SL(2,ℤ)) (m : ℕ) := (96/m)*(Int.gcd m (γ 1 0))^2
def residual (γ : SL(2,ℤ)) (m : ℕ) (z : ℍ) :=
  ‖ModularForm.eta ((m:ℂ)*((γ • z : ℍ):ℂ))‖^2 /
    (‖autom γ z‖ * radial z ^ widthTerm γ m)

lemma radial_pos (z : ℍ) : 0 < radial z := Real.exp_pos _
lemma res_pos (γ : SL(2,ℤ)) (m : ℕ) (hm : 0 < m) (z : ℍ) : 0 < residual γ m z := by
  have im := (γ • z).im_pos
  have nz := ModularForm.eta_ne_zero (show 0 < ((m:ℂ)*((γ • z : ℍ):ℂ)).im by simp; positivity)
  exact div_pos (pow_pos (norm_pos_iff.mpr nz) _) (mul_pos (norm_pos_iff.mpr (autom_ne _ _))
    (pow_pos (radial_pos _) _))

/-- The normalized factor at a cusp has limit gcd(m,c)/m. -/
theorem residual_limit (γ : SL(2,ℤ)) {m : ℕ} (hm : 0 < m) (hdiv : m ∣ 96) :
    Tendsto (residual γ m) atImInfty (𝓝 ((Int.gcd m (γ 1 0):ℝ)/m)) := by
  let g := Int.gcd m (γ 1 0)
  obtain ⟨h,s,hg,hh,mm,ev⟩ := scale_action m hm γ
  change m=g*h at mm
  let w := upperTri g h s hg hh
  have toInf : Tendsto w atImInfty atImInfty := by
    rw [atImInfty,tendsto_comap_iff]
    change Tendsto (fun z => (w z).im) atImInfty atTop
    have base : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
    simpa only [w,upperTri_im,div_eq_mul_inv] using
      ((base.const_mul_atTop (by exact_mod_cast hg : (0:ℝ)<g)).atTop_mul_const
       (inv_pos.mpr (by exact_mod_cast hh : (0:ℝ)<h)))
  have eu : ContinuousAt euler (0:ℂ) :=
    (differentiableOn_tprod_one_sub_pow.analyticAt (Metric.ball_mem_nhds _ one_pos)).continuousAt
  have ht := (eu.tendsto.comp ((qParam_tendsto_atImInfty one_pos).comp toInf)).norm.pow 2
  have eu0 : euler 0 = 1 := by simp [euler]
  have ht' : Tendsto (fun z => ‖euler (Periodic.qParam 1 (w z))‖^2) atImInfty (𝓝 1) := by
    simpa [Function.comp_def,eu0] using ht
  have gn : (g:ℝ)≠0 := by exact_mod_cast (show 0 < g from hg).ne'
  have limval : (g:ℝ)/m = 1/h := by rw [mm]; push_cast; field_simp [gn]
  change Tendsto _ _ (𝓝 ((g:ℝ)/m))
  rw [limval]
  apply (ht'.div_const (h:ℝ)).congr'
  filter_upwards with z
  have ord : ((96/m:ℕ):ℝ) * m = 96 := by exact_mod_cast Nat.div_mul_cancel hdiv
  have mreal : (m:ℝ) = g*(h:ℝ) := by exact_mod_cast mm
  have mult : ((widthTerm γ m:ℕ):ℝ) * h = 96*g := by
    change (((96/m)*g^2 : ℕ):ℝ)*h=_
    push_cast
    calc ((96/m:ℕ):ℝ) * (g:ℝ)^2 * h = (((96/m:ℕ):ℝ)*m)*g := by rw [mreal]; ring
         _ = 96*g := by rw [ord]
  have expo : ‖Periodic.qParam 24 (w z)‖^2 = radial z ^ widthTerm γ m := by
    have him : ((w z):ℂ).im = g*z.im/h := upperTri_im _ _ _ _ _ _
    rw [Periodic.norm_qParam,radial,←Real.exp_nat_mul,←Real.exp_nat_mul,him,
      (eq_div_iff (by exact_mod_cast hh.ne' : (h:ℝ)≠0)).mpr mult]
    congr 1
    push_cast
    ring
  have eta : ‖ModularForm.eta (w z)‖^2 = radial z ^ widthTerm γ m *
      ‖euler (Periodic.qParam 1 (w z))‖^2 := by
    rw [←expo,ModularForm.eta,norm_mul,mul_pow]; rfl
  unfold residual
  rw [ev,show upperTri ((m:ℤ).gcd (γ 1 0)) h s hg hh z = w z from rfl,eta]
  field_simp [(norm_pos_iff.mpr (autom_ne γ z)).ne', (radial_pos z).ne']

end
end Level96

namespace Level96
open UpperHalfPlane Filter Function ModularForm Matrix Matrix.SpecialLinearGroup CongruenceSubgroup SlashInvariantForm
open scoped Topology MatrixGroups ModularForm

lemma width_balance (γ : SL(2,ℤ)) (hg : γ ∉ Gamma0 96) :
    widthTerm γ 16 + 6*widthTerm γ 96 = 2*widthTerm γ 32 + 3*widthTerm γ 48 := by
  let c := (γ 1 0).natAbs
  let j := Nat.gcd 96 c
  have jd : j ∣ 96 := Nat.gcd_dvd_left _ _
  have jle : j ≤ 96 := Nat.le_of_dvd (by decide) jd
  have jn : j ≠ 96 := by
    intro eq
    have dc := Nat.gcd_dvd_right 96 c
    change j ∣ c at dc
    rw [eq] at dc
    apply hg
    apply Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact Int.natCast_dvd.mpr dc
  have test := divisor_data.2.2.2.2.2.2 ⟨j,by omega⟩ jd
  change weighted _ (fun d => (96/d)*j.gcd d ^ 2) = if j=96 then _ else _ at test
  rw [if_neg jn] at test
  have wk (m : ℕ) (hd : m ∣ 96) : widthTerm γ m = (96/m)*j.gcd m ^ 2 := by
    change (96/m)*(Nat.gcd m c)^2=_
    rw [show Nat.gcd j m = Nat.gcd m c by
      dsimp [j]; rw [Nat.gcd_comm (Nat.gcd 96 c),← Nat.gcd_assoc,Nat.gcd_eq_left hd]]
  norm_num [divisorRow,weighted] at test
  rw [wk 16 (by decide),wk 32 (by decide),wk 48 (by decide),wk 96 (by decide)]
  norm_num
  exact_mod_cast (by linarith : (6:ℤ)*(j.gcd 16:ℤ)^2 + 6*(j.gcd 96:ℤ)^2 =
    2*(3*(j.gcd 32:ℤ)^2) + 3*(2*(j.gcd 48:ℤ)^2))

noncomputable section
def cuspConstant (γ : SL(2,ℤ)) :=
  let l (m : ℕ) := (Int.gcd m (γ 1 0):ℝ)/m
  l 16 * l 96 ^ 6 / (l 32 ^ 2 * l 48 ^ 3)

lemma cuspConstant_pos (γ : SL(2,ℤ)) : 0 < cuspConstant γ := by
  have pos (m : ℕ) (h : 0 < m) : 0 < (Int.gcd m (γ 1 0) : ℝ)/m := by
    have dp : 0 < Nat.gcd m (γ 1 0).natAbs := Nat.gcd_pos_of_pos_left _ h
    change 0 < (Nat.gcd m (γ 1 0).natAbs : ℝ)/m
    positivity
  exact div_pos (mul_pos (pos 16 (by decide)) (pow_pos (pos 96 (by decide)) _))
    (mul_pos (pow_pos (pos 32 (by decide)) _) (pow_pos (pos 48 (by decide)) _))

lemma slash_norm_residual (γ : SL(2,ℤ)) (hg : γ ∉ Gamma0 96) (z : ℍ) :
    ‖(etaProduct divisorRow ∣[(2:ℤ)] γ) z‖ =
    residual γ 16 z * residual γ 96 z ^ 6 / (residual γ 32 z ^ 2 * residual γ 48 z ^ 3) := by
  let J := ‖autom γ z‖
  let X := radial z
  let n (m : ℕ) := ‖ModularForm.eta ((m:ℂ)*((γ • z : ℍ):ℂ))‖
  let R (m : ℕ) := residual γ m z
  let w := widthTerm γ
  have hp : 0 < J := norm_pos_iff.mpr (autom_ne _ _)
  have xp : 0 < X := radial_pos _
  have factor (m : ℕ) : (n m)^2 = R m * J * X^(w m) := by
    change (n m)^2 = ((n m)^2/(J*X^(w m)))*J*X^(w m)
    field_simp [hp.ne',xp.ne']
  have raw : ‖(etaProduct divisorRow ∣[(2:ℤ)] γ) z‖ =
      ((n 16)^2 * ((n 96)^2)^6) / (((n 32)^2)^2 * ((n 48)^2)^3 * J^2) := by
    have den : denom γ z = autom γ z := by simp [autom,denom]
    simp [SL_slash_apply,divisorRow,etaProduct,den,norm_pow,norm_inv,
      J,n,_root_.zpow_neg,div_eq_mul_inv]
    ring
  rw [raw,factor 16,factor 32,factor 48,factor 96]
  change _ = R 16*R 96^6/(R 32^2*R 48^3)
  have rx (m : ℕ) (hm : 0 < m) : R m ≠ 0 := (res_pos γ m hm z).ne'
  have eqpow : X^(w 16) * (X^(w 96))^6 = (X^(w 32))^2*(X^(w 48))^3 := by
    simp only [←pow_mul,←pow_add]; congr 1
    have := width_balance γ hg
    dsimp [w]; omega
  field_simp [(rx 32 (by decide)),(rx 48 (by decide)),hp.ne',xp.ne']
  linear_combination (norm:=ring) R 16 * R 96^6 * eqpow

theorem other_cusp_limit (γ : SL(2,ℤ)) (hg : γ ∉ Gamma0 96) :
    Tendsto (fun z => ‖(etaProduct divisorRow ∣[(2:ℤ)] γ) z‖) atImInfty (𝓝 (cuspConstant γ)) := by
  have limit (m : ℕ) (hm : 0 < m) (hd : m ∣ 96) := residual_limit γ hm hd
  simp_rw [slash_norm_residual γ hg]
  apply ((limit 16 (by decide) (by decide)).mul ((limit 96 (by decide) (by decide)).pow 6)).div
    (((limit 32 (by decide) (by decide)).pow 2).mul ((limit 48 (by decide) (by decide)).pow 3))
  have nz (m : ℕ) (hm : 0 < m) : (Int.gcd m (γ 1 0):ℝ)/m ≠ 0 := by
    have hh := Nat.gcd_pos_of_pos_left (γ 1 0).natAbs hm
    change (Nat.gcd m (γ 1 0).natAbs : ℝ)/m ≠ 0
    positivity
  exact mul_ne_zero (pow_ne_zero _ (nz 32 (by decide))) (pow_ne_zero _ (nz 48 (by decide)))

end
end Level96

namespace Level96
open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

/-- Values indexed by the four matrix entries modulo three. The generator relations
and normalization at the identity certify the table on determinant-one matrices. -/
private def tab3 : Array ℕ := #[
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  2,1,0,0,0,0,1,2,0,0,0,0,0,0,0,2,
  0,0,1,0,0,1,0,0,0,0,2,0,0,0,2,0,
  1,0,0,0,0,0,0,0,0,0,0,1,0,0,2,0,
  0,2,0,0,0,1,0,0,0,0,1,2,0,0,0,0,
  0]

def phi3 (a b c d : ZMod 3) : ZMod 3 :=
  (tab3[((a.val*3+b.val)*3+c.val)*3+d.val]! : ℕ)

theorem step3 : ∀ a b c d : ZMod 3, a*d-b*c=1 →
    phi3 b (-a) d (-c) = phi3 a b c d - 3 ∧
    phi3 a (a+b) c (c+d) = phi3 a b c d + 1 := by decide +kernel

theorem cancel3 : ∀ a b w t : ZMod 3, a*t-b*(96*w)=1 →
    phi3 a (16*b) (6*w) t + 6*phi3 a (96*b) w t =
      2*phi3 a (32*b) (3*w) t + 3*phi3 a (48*b) (2*w) t := by decide +kernel

def lift3 : ZMod 3 →+ ZMod 12 where
  toFun x := 4 * (x.val : ZMod 12)
  map_zero' := by decide
  map_add' := by decide +kernel

/-- Corresponding character exponents modulo four. The two tables combine modulo twelve. -/
private def tab4 : Array ℕ := #[
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,3,2,1,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,1,2,3,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,3,0,0,0,2,0,0,0,1,0,0,
  0,1,0,0,0,0,0,0,0,0,0,3,2,0,0,0,
  0,2,0,0,0,0,0,1,0,0,0,0,0,0,0,3,
  0,3,0,0,2,0,0,0,0,0,0,1,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,2,0,0,0,0,1,0,3,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,3,0,1,0,0,0,0,0,0,0,0,2,
  0,0,0,2,0,0,0,3,0,0,0,0,0,0,0,1,
  0,0,0,1,0,0,2,0,0,3,0,0,0,0,0,0,
  0,0,0,0,0,1,0,0,0,0,0,2,0,3,0,0,
  0,0,0,3,0,0,0,0,0,1,0,0,0,0,2,0]

def phi4 (a b c d : ZMod 4) : ZMod 4 :=
  (tab4[((a.val*4+b.val)*4+c.val)*4+d.val]! : ℕ)

theorem step4 : ∀ a b c d : ZMod 4, a*d-b*c=1 →
    phi4 b (-a) d (-c) = phi4 a b c d - 3 ∧
    phi4 a (a+b) c (c+d) = phi4 a b c d + 1 := by decide +kernel

theorem cancel4 : ∀ a b w t : ZMod 4, a*t-b*(96*w)=1 →
    phi4 a (16*b) (6*w) t + 6*phi4 a (96*b) w t =
      2*phi4 a (32*b) (3*w) t + 3*phi4 a (48*b) (2*w) t := by decide +kernel

def lift4 : ZMod 4 →+ ZMod 12 where
  toFun x := 9 * (x.val : ZMod 12)
  map_zero' := by decide
  map_add' := by decide +kernel


def phase (a b c d : ℤ) : ZMod 12 :=
  lift3 (phi3 a b c d) + lift4 (phi4 a b c d)

theorem phase_steps (a b c d : ℤ) (det : a*d-b*c=1) :
    phase b (-a) d (-c) = phase a b c d - 3 ∧
    phase a (a+b) c (c+d) = phase a b c d + 1 := by
  have h3 := step3 a b c d (by exact_mod_cast congrArg (Int.castRingHom (ZMod 3)) det)
  have h4 := step4 a b c d (by exact_mod_cast congrArg (Int.castRingHom (ZMod 4)) det)
  have hS : lift3 3 + lift4 3 = (3:ZMod 12) := by decide
  have hT : lift3 1 + lift4 1 = (1:ZMod 12) := by decide
  unfold phase
  push_cast
  constructor
  · rw [h3.1,h4.1,map_sub,map_sub,←hS]; abel
  · rw [h3.2,h4.2,map_add,map_add,←hT]; abel

theorem phase_cancel (a b w t : ℤ) (det : a*t-b*(96*w)=1) :
    phase a (16*b) (6*w) t + 6 • phase a (96*b) w t =
      2 • phase a (32*b) (3*w) t + 3 • phase a (48*b) (2*w) t := by
  have h3 := cancel3 a b w t (by exact_mod_cast congrArg (Int.castRingHom (ZMod 3)) det)
  have h4 := cancel4 a b w t (by exact_mod_cast congrArg (Int.castRingHom (ZMod 4)) det)
  have h (n : ℕ) (L : ZMod n →+ ZMod 12) (p q u v : ZMod n)
      (e : p+6*q=2*u+3*v) : L p + 6 • L q = 2 • L u + 3 • L v := by
    have eq : p+6 • q=2 • u+3 • v := by simpa only [nsmul_eq_mul,Nat.cast_ofNat] using e
    simpa only [map_add,map_nsmul] using congrArg L eq
  have e3 := h 3 lift3 _ _ _ _ h3
  have e4 := h 4 lift4 _ _ _ _ h4
  unfold phase
  push_cast
  simp only [nsmul_add]
  linear_combination (norm:=abel) e3+e4

end Level96

namespace Level96
open Complex UpperHalfPlane ModularForm Matrix Matrix.SpecialLinearGroup ModularGroup Function
open scoped MatrixGroups ModularForm
noncomputable section

def etaSq (z : ℍ) := ModularForm.eta z ^ 2
def character (e : ZMod 12) := ZMod.stdAddChar e

lemma etaSq_S : etaSq ∣[(1:ℤ)] S = character (-3) • etaSq := by
  have ch : character (-3) = -Complex.I := by
    change ZMod.stdAddChar (((-3:ℤ):ZMod 12)) = _
    rw [ZMod.stdAddChar_coe,←Complex.exp_neg_pi_div_two_mul_I]
    congr 1
    push_cast
    ring
  ext z
  have he : ModularForm.eta (-(z:ℂ)⁻¹) = (Complex.sqrt Complex.I)⁻¹ *
      (Complex.sqrt z * ModularForm.eta z) := by
    simpa [neg_div] using ModularForm.eta_comp_eq_csqrt_I_inv z.2
  rw [ch,SL_slash_apply,denom_S,etaSq,modular_S_smul]
  change ModularForm.eta ((-(z:ℂ))⁻¹)^2 * _ = -Complex.I * ModularForm.eta z ^2
  have sqr (u : ℂ) (hu : u ≠ 0) : Complex.sqrt u ^ 2 = u := by
    rw [sqrt_eq_exp hu,←Complex.exp_nat_mul]
    convert Complex.exp_log hu using 2
    push_cast; ring
  rw [inv_neg,he,mul_pow,mul_pow,inv_pow,sqr _ Complex.I_ne_zero,sqr _ z.ne_zero,Complex.inv_I]
  simp only [_root_.zpow_neg_one]; field_simp [z.ne_zero]

lemma etaSq_T : etaSq ∣[(1:ℤ)] T = character 1 • etaSq := by
  have qp (z : ℂ) : Periodic.qParam 1 (1+z)=Periodic.qParam 1 z := by
    simp only [Periodic.qParam,Complex.ofReal_one,div_one,mul_add,mul_one,Complex.exp_add]
    rw [Complex.exp_two_pi_mul_I,one_mul]
  have pref (z : ℂ) : Periodic.qParam 24 (1+z) =
      Complex.exp (2*Real.pi*Complex.I/24) * Periodic.qParam 24 z := by
    simp only [Periodic.qParam,←Complex.exp_add]
    congr 1
    push_cast; ring
  have ch : character 1 = Complex.exp (2*Real.pi*Complex.I/24)^2 := by
    change ZMod.stdAddChar ((1:ℤ):ZMod 12) = _
    rw [ZMod.stdAddChar_coe, ← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  ext z
  rw [SL_slash_apply,show denom (T : GL (Fin 2) ℝ) z = 1 by change ((0:ℤ):ℂ)*z+((1:ℤ):ℂ)=1; simp,modular_T_smul]
  change ModularForm.eta (↑((1:ℝ)+ᵥz : ℍ):ℂ)^2 * _ = character 1 * ModularForm.eta z ^2
  simp only [coe_vadd,Complex.ofReal_one,ModularForm.eta,eta_q,qp,pref,ch,_root_.one_zpow,mul_one]
  ring

end
end Level96

namespace Level96
open Complex UpperHalfPlane ModularForm Matrix Matrix.SpecialLinearGroup ModularGroup Function
open scoped MatrixGroups ModularForm
noncomputable section

def matPhase (A : SL(2,ℤ)) := phase (A 0 0) (A 0 1) (A 1 0) (A 1 1)

theorem eta_character (γ : SL(2,ℤ)) : etaSq ∣[(1:ℤ)] γ = character (matPhase γ) • etaSq := by
  let P (M : SL(2,ℤ)) := etaSq ∣[(1:ℤ)] M = character (matPhase M) • etaSq
  have edge (M G : SL(2,ℤ)) (v : ZMod 12) (hG : etaSq ∣[(1:ℤ)] G = character v • etaSq)
      (step : matPhase (M*G) = matPhase M + v) : P (M*G) ↔ P M := by
    have charAdd (a b : ZMod 12) : character (a+b) = character a * character b :=
      ZMod.stdAddChar.map_add_eq_mul _ _
    have rhs : (character (matPhase M) • etaSq) ∣[(1:ℤ)] G = character (matPhase (M*G)) • etaSq := by
      rw [SL_smul_slash,hG,smul_smul,step,charAdd]
    dsimp [P]
    rw [SlashAction.slash_mul,←rhs]
    refine ⟨fun eq => ?_,fun eq => by rw [eq]⟩
    have := congrArg (fun f : ℍ → ℂ => f ∣[(1:ℤ)] G⁻¹) eq
    simpa only [←SlashAction.slash_mul,mul_assoc,mul_inv_cancel,mul_one,SlashAction.slash_one] using this
  have entry (M G : SL(2,ℤ)) (i j : Fin 2) : (M*G) i j = M i 0*G 0 j + M i 1*G 1 j := by
    change (M.val * G.val) i j = _
    rw [Matrix.mul_apply,Fin.sum_univ_two]
  have both (M G : SL(2,ℤ)) (hG : G ∈ ({S,T} : Set (SL(2,ℤ)))) : P (M*G) ↔ P M := by
    obtain ⟨hs,ht⟩ := phase_steps (M 0 0) (M 0 1) (M 1 0) (M 1 1)
      (by have hd := M.property; rwa [Matrix.det_fin_two] at hd)
    rcases hG with rfl | hG
    · apply edge _ _ (-3) etaSq_S
      have m0 (i : Fin 2) : (M*S) i 0 = M i 1 := by
        rw [entry]; change M i 0*0+M i 1*1=_; ring
      have m1 (i : Fin 2) : (M*S) i 1 = -M i 0 := by
        rw [entry]; change M i 0*(-1)+M i 1*0=_; ring
      simp only [matPhase,m0,m1]
      simpa only [sub_eq_add_neg] using hs
    · have : G = T := hG
      subst G
      apply edge _ _ 1 etaSq_T
      have m0 (i : Fin 2) : (M*T) i 0 = M i 0 := by
        rw [entry]; change M i 0*1+M i 1*0=_; ring
      have m1 (i : Fin 2) : (M*T) i 1 = M i 0+M i 1 := by
        rw [entry]; change M i 0*1+M i 1*1=_; ring
      simp only [matPhase,m0,m1]
      exact ht
  have mem : γ ∈ Subgroup.closure ({S,T} : Set (SL(2,ℤ))) := by rw [SpecialLinearGroup.SL2Z_generators]; trivial
  apply Subgroup.closure_induction_right (p:=fun M _ => P M) _ _ _ mem
  · have : matPhase 1 = 0 := by decide +kernel
    simp [P,this,character,SlashAction.slash_one]
  · intro M _ G hG old
    exact (both M G hG).mpr old
  · intro M _ G hG old
    apply (both (M*G⁻¹) G hG).mp
    simpa using old

theorem eta_square_transform (M : SL(2,ℤ)) (w : ℍ) :
    etaSq (M • w) = character (matPhase M) * autom M w * etaSq w := by
  have h := congrFun (eta_character M) w
  rw [SL_slash_apply] at h
  have den : denom M w = autom M w := by simp [denom,autom]
  change etaSq (M • w) * denom M w ^ (-(1:ℤ)) = character (matPhase M) * etaSq w at h
  rw [den,_root_.zpow_neg_one] at h
  field_simp [autom_ne M w] at h
  linear_combination h

end
end Level96

namespace Level96
open Complex UpperHalfPlane ModularForm Matrix Matrix.SpecialLinearGroup ModularGroup Function CongruenceSubgroup
open scoped MatrixGroups ModularForm
noncomputable section

lemma char_ne (v : ZMod 12) : character v ≠ 0 := by
  change ZMod.stdAddChar v ≠ 0
  rw [ZMod.stdAddChar_apply]
  exact Circle.coe_ne_zero _

def scaledSquare (m : ℕ) (z : ℍ) := ModularForm.eta ((m:ℂ)*z)^2

lemma divisor_ratio (z : ℍ) : etaProduct divisorRow z =
    scaledSquare 16 z * scaledSquare 96 z ^ 6 / (scaledSquare 32 z ^ 2 * scaledSquare 48 z ^ 3) := by
  simp [scaledSquare,etaProduct,divisorRow,_root_.zpow_neg,div_eq_mul_inv]
  ring

lemma scaled_character (γ : SL(2,ℤ)) (w : ℤ) (hc : γ 1 0 = 96*w)
    (m v : ℕ) (hm : 0 < m) (hmv : m*v=96) (z : ℍ) :
    scaledSquare m (γ • z) =
      character (phase (γ 0 0) (m*γ 0 1) (v*w) (γ 1 1)) * autom γ z * scaledSquare m z := by
  have d : γ 0 0 * γ 1 1 - γ 0 1 * (96*w)=1 := by
    rw [←hc]; have hd := γ.property; rwa [Matrix.det_fin_two] at hd
  have hmv' : (m:ℤ)*v=96 := by exact_mod_cast hmv
  let M : SL(2,ℤ) := ⟨!![γ 0 0,(m:ℤ)*γ 0 1; (v:ℤ)*w,γ 1 1],by
    rw [Matrix.det_fin_two_of]
    linear_combination d - (γ 0 1*w)*hmv'⟩
  let x : ℍ := ⟨(m:ℂ)*z,by have := z.im_pos; simp; positivity⟩
  have cv : ((v:ℂ)*w)*m = (γ 1 0:ℂ) := by
    exact_mod_cast (show ((v:ℤ)*w)*m = γ 1 0 by rw [hc,←hmv']; ring)
  have de : autom M x = autom γ z := by
    change (((v:ℤ)*w:ℤ):ℂ)*((m:ℂ)*z)+(γ 1 1:ℂ) = (γ 1 0:ℂ)*z+(γ 1 1:ℂ)
    push_cast; linear_combination (z:ℂ)*cv
  have mob (P : SL(2,ℤ)) (t : ℍ) :
      ((P • t : ℍ):ℂ) = ((P 0 0:ℂ)*t+(P 0 1:ℂ))/autom P t := by
    rw [coe_specialLinearGroup_apply]; simp [autom]
  have arg : ((M • x : ℍ):ℂ) = (m:ℂ)*((γ • z : ℍ):ℂ) := by
    rw [mob,mob,de]
    change ((γ 0 0:ℂ)*((m:ℂ)*z)+(((m:ℤ)*γ 0 1:ℤ):ℂ))/_=_
    push_cast; ring
  have tr := eta_square_transform M x
  change ModularForm.eta ((M • x : ℍ):ℂ)^2 = _ at tr
  rw [arg,de] at tr
  exact tr

theorem divisor_invariant (γ : SL(2,ℤ)) (hg : γ ∈ Gamma0 96) :
    etaProduct divisorRow ∣[(2:ℤ)] γ = etaProduct divisorRow := by
  obtain ⟨w,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
  change γ 1 0 = 96*w at hc
  let e (m v : ℕ) := phase (γ 0 0) (m*γ 0 1) (v*w) (γ 1 1)
  have d : γ 0 0 * γ 1 1 - γ 0 1 * (96*w)=1 := by
    rw [←hc]; have hd := γ.property; rwa [Matrix.det_fin_two] at hd
  have ce : character (e 16 6) * character (e 96 1)^6 =
      character (e 32 3)^2 * character (e 48 2)^3 := by
    have h := congrArg (ZMod.stdAddChar (N:=12)) (phase_cancel _ _ _ _ d)
    simp only [AddChar.map_add_eq_mul,AddChar.map_nsmul_eq_pow] at h
    simpa only [character,e,Nat.cast_ofNat,Nat.cast_one,one_mul] using h
  funext z
  apply (slash_action_eq'_iff _ _ γ z).mpr
  change etaProduct divisorRow (γ • z) = autom γ z ^ (2:ℤ) * etaProduct divisorRow z
  rw [divisor_ratio,divisor_ratio]
  have tr (m v : ℕ) (p : 0 < m) (q : m*v=96) := scaled_character γ w hc m v p q z
  rw [tr 16 6 (by decide) (by decide), tr 96 1 (by decide) (by decide),
      tr 32 3 (by decide) (by decide), tr 48 2 (by decide) (by decide)]
  change (character (e 16 6)*autom γ z*scaledSquare 16 z) *
      (character (e 96 1)*autom γ z*scaledSquare 96 z)^6 /
      ((character (e 32 3)*autom γ z*scaledSquare 32 z)^2 *
       (character (e 48 2)*autom γ z*scaledSquare 48 z)^3) = _
  have sn (m : ℕ) (hm : 0 < m) : scaledSquare m z ≠ 0 := by
    have := z.im_pos
    exact pow_ne_zero _ (ModularForm.eta_ne_zero (by simp; positivity))
  simp only [mul_pow,zpow_ofNat]
  field_simp [sn _ (by decide : 0 < 32), sn _ (by decide : 0 < 48),char_ne,autom_ne]
  linear_combination (norm:=ring) scaledSquare 16 z * scaledSquare 96 z ^ 6 * ce

end
end Level96

namespace Level96
open Complex UpperHalfPlane CongruenceSubgroup ModularForm Function Filter
open OMA.R_oeis_a003185_R2
open scoped Topology ModularForm MatrixGroups Manifold
theorem full_division : H4 := by
  have hd : ∀ e ∈ divisorRow, 0 < e.1 := fun e he => (divisor_data.1 e he).1
  have weight : weighted divisorRow id = 24 * ((32:ℕ):ℤ) := by decide +kernel
  have zero : IsZeroAtImInfty (etaProduct divisorRow) := by
    obtain ⟨_,an,_⟩ := eta_germ hd weight
    have tt := ((continuousAt_id.pow 32).mul an.continuousAt).tendsto.comp
      (qParam_tendsto_atImInfty (h:=1) one_pos)
    change Tendsto (etaProduct divisorRow) atImInfty (𝓝 0)
    rw [show etaProduct divisorRow = _ from funext (eta_value weight)]
    simpa only [Function.comp_def,Pi.mul_apply,Pi.pow_apply,id_eq,zero_pow (by decide : 32 ≠ 0),zero_mul] using tt
  have holo : MDiff (etaProduct divisorRow) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have all (v : List (ℕ × ℤ)) (pos : ∀ e ∈ v, 0 < e.1) (z : ℂ) (hz : 0 < z.im) :
        DifferentiableAt ℂ (fun y : ℂ =>
          (v.map (fun (d,r) => ModularForm.eta (d*y)^r)).prod) z := by
      induction v with
      | nil => exact differentiableAt_const _
      | cons e v ih =>
        have hpos := pos e List.mem_cons_self
        have him : 0 < ((e.1:ℂ)*z).im := by simp; positivity
        have he := (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet him).comp z
          (show DifferentiableAt ℂ (fun y : ℂ => (e.1:ℂ)*y) z by fun_prop)
        exact (he.zpow (m:=e.2) (Or.inl (ModularForm.eta_ne_zero him))).mul
          (ih (fun t ht => pos t (List.mem_cons_of_mem _ ht)))
    apply DifferentiableOn.congr (f:=fun y : ℂ => (divisorRow.map (fun (d,r) => ModularForm.eta (d*y)^r)).prod) (fun z hz => (all _ hd z hz).differentiableWithinAt)
    intro z hz
    simp [etaProduct, Function.comp_apply, ofComplex_apply_of_im_pos hz]
  let D : ModularForm (Gamma0 96) 2 :=
    { toFun := etaProduct divisorRow
      slash_action_eq' := by
        rintro A ⟨γ,hγ,rfl⟩
        exact divisor_invariant γ hγ
      holo' := holo
      bdd_at_cusps' := by
        intro c hc
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        apply (OnePoint.isBoundedAt_iff_forall_SL2Z hc).2
        intro γ _
        by_cases hg : γ ∈ Gamma0 96
        · rw [divisor_invariant γ hg]
          exact zero.isBoundedAtImInfty
        · have ub := (other_cusp_limit γ hg).eventually (gt_mem_nhds (show cuspConstant γ < cuspConstant γ+1 by linarith))
          obtain ⟨A,hA⟩ := (atImInfty_mem _).mp ub
          exact isBoundedAtImInfty_iff.mpr ⟨cuspConstant γ+1,A,fun z hz => (show ‖(etaProduct divisorRow ∣[(2:ℤ)] γ) z‖ < _ from hA z hz).le⟩ }
  apply division_of_other_cusps D rfl
  intro γ hg
  have hn : γ ∉ Gamma0 96 := fun h => hg ⟨γ,h,rfl⟩
  refine ⟨cuspConstant γ/2,half_pos (cuspConstant_pos γ),?_⟩
  have h := (other_cusp_limit γ hn).eventually (lt_mem_nhds (half_lt_self (cuspConstant_pos γ)))
  exact h.mono fun z hz => le_of_lt hz
end Level96

theorem OMA.solution : OMA.R_oeis_a003185_R2.H4 := by
  exact Level96.full_division
