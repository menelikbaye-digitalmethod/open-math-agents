import OMAReductions.R_oeis_a003185_R2
import Mathlib

/-!
# Interpolation of the first 32 Fourier coefficients at level 96

For each m from 1 to 32 we exhibit a weight-six eta quotient beginning with q^m
and leading coefficient one. The exponents are even, so modularity follows
from the character of η². We compute that character from S and T and verify
its cancellation for each row modulo 3 and modulo 4. For every matrix taking
infinity to a cusp the quotient norm factors as a positive power of a radial
parameter times a function with a finite limit. Triangular elimination then
interpolates any 32 complex coefficients.
-/
namespace Level96
def weighted (v : List (ℕ × ℤ)) (f : ℕ → ℕ) : ℤ :=
  (v.map (fun (d,r) => (f d : ℤ) * r)).sum
end Level96

namespace Level96
open UpperHalfPlane CongruenceSubgroup ModularForm
open OMA.R_oeis_a003185_R2

/-- Successively correct one coefficient while preserving all earlier ones. -/
theorem triangular {V : Type*} [AddCommMonoid V] [Module ℂ V] {N : ℕ}
    (J : V →ₗ[ℂ] (Fin N → ℂ))
    (basis : ∀ i : Fin N, ∃ v : V, J v i = 1 ∧ ∀ j < i, J v j = 0) :
    Function.Surjective J := by
  intro y
  have build (m : ℕ) (hm : m ≤ N) : ∃ x : V, ∀ j : Fin N, j.val < m → J x j = y j := by
    induction m with
    | zero => exact ⟨0, fun j hj => by omega⟩
    | succ m ih =>
      let i : Fin N := ⟨m,by omega⟩
      obtain ⟨x,hx⟩ := ih (by omega)
      obtain ⟨v,one,zero⟩ := basis i
      refine ⟨x + (y i - J x i) • v,fun j hj => ?_⟩
      simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      by_cases earlier : j.val < m
      · rw [zero j earlier,hx j earlier]; ring
      · have he : j = i := Fin.ext (by dsimp [i]; omega)
        subst j
        rw [one]; ring
  obtain ⟨x,hx⟩ := build N le_rfl
  exact ⟨x,funext fun j => hx j j.isLt⟩

theorem level96_interpolation
    (basis : ∀ i : Fin 32, ∃ f : CuspForm (Gamma0 96) 6,
      (qExpansion 1 f).coeff (i.val+1) = 1 ∧
      ∀ j : Fin 32, j < i → (qExpansion 1 f).coeff (j.val+1) = 0) : H2 := by
  let J : CuspForm (Gamma0 96) 6 →ₗ[ℂ] (Fin 32 → ℂ) :=
    { toFun := fun f i => (qExpansion 1 f).coeff (i.val+1)
      map_add' := by
        intro f g
        funext i
        change (qExpansion 1 (⇑f + ⇑g)).coeff _ = _
        rw [ModularForm.qExpansion_add one_pos level_period f g, map_add]
        rfl
      map_smul' := by
        intro a f
        funext i
        change (qExpansion 1 (a • ⇑f)).coeff _ = _
        rw [ModularForm.qExpansion_smul one_pos level_period a f, map_smul]
        rfl }
  exact triangular J basis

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
open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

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

def lift3 : ZMod 3 →+ ZMod 12 where
  toFun x := 4 * (x.val : ZMod 12)
  map_zero' := by decide
  map_add' := by decide +kernel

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

def scaledSquare (m : ℕ) (z : ℍ) := ModularForm.eta ((m:ℂ)*z)^2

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

end
end Level96

namespace Level96
private def evenTable : Array (List (ℕ × ℤ)) := #[
  [(2,6)],
  [(2,4),(8,2)],
  [(2,2),(8,4)],
  [(8,6)],
  [(8,3),(12,3)],
  [(12,6)],
  [(2,2),(8,1),(24,3)],
  [(16,6)],
  [(6,2),(24,4)],
  [(4,1),(12,1),(16,1),(24,1),(32,2)],
  [(2,2),(32,4)],
  [(1,2),(2,1),(12,1),(32,1),(96,1)],
  [(6,2),(8,2),(32,1),(96,1)],
  [(2,1),(6,1),(8,1),(24,1),(32,1),(96,1)],
  [(2,2),(24,2),(32,1),(96,1)],
  [(16,3),(48,3)],
  [(4,1),(8,1),(16,1),(32,1),(48,1),(96,1)],
  [(1,2),(6,1),(16,1),(96,2)],
  [(12,1),(16,1),(24,1),(32,1),(48,1),(96,1)],
  [(4,2),(16,1),(24,1),(96,2)],
  [(1,1),(3,1),(8,1),(48,1),(96,2)],
  [(16,3),(24,1),(96,2)],
  [(8,1),(12,-1),(16,1),(24,3),(96,2)],
  [(48,6)],
  [(8,2),(12,1),(32,1),(48,-1),(96,3)],
  [(8,1),(16,1),(48,2),(96,2)],
  [(4,1),(24,2),(32,1),(48,-1),(96,3)],
  [(4,2),(8,-1),(16,1),(32,1),(96,3)],
  [(4,1),(8,-1),(32,2),(48,2),(96,2)],
  [(24,1),(48,3),(96,2)],
  [(8,1),(12,1),(32,-1),(48,2),(96,3)],
  [(32,3),(96,3)]]

def evenRow (i : Fin 32) := evenTable[i.val]!
def sumExp {A : Type*} [AddCommGroup A] (v : List (ℕ × ℤ)) (f : ℕ → A) : A :=
  (v.map (fun e => e.2 • f e.1)).sum
def twiceRow (v : List (ℕ × ℤ)) := v.map (fun e => (e.1,2*e.2))

def levelDivisors : List ℕ := [1,2,3,4,6,8,12,16,24,32,48,96]
theorem covers : ∀ j : Fin 97, j.val ∣ 96 → j.val ∈ levelDivisors := by decide +kernel
theorem checked_rows : ∀ i : Fin 32,
    (∀ e ∈ evenRow i, 0 < e.1 ∧ e.1 ∣ 96) ∧ sumExp (evenRow i) (fun _ => (1:ℤ)) = 6 ∧
    weighted (twiceRow (evenRow i)) id = 24*(i.val+1:ℤ) ∧
    ∀ j ∈ levelDivisors, 0 < sumExp (evenRow i) (fun m => (((96/m)*(Nat.gcd j m)^2:ℕ):ℤ)) := by
  intro i; fin_cases i <;> decide +kernel

theorem even_data : ∀ i : Fin 32,
    (∀ e ∈ evenRow i, 0 < e.1 ∧ e.1 ∣ 96) ∧ sumExp (evenRow i) (fun _ => (1:ℤ)) = 6 ∧
    weighted (twiceRow (evenRow i)) id = 24*(i.val+1:ℤ) ∧
    ∀ j : Fin 97, j.val ∣ 96 → 0 < sumExp (evenRow i) (fun m => (((96/m)*(j.val.gcd m)^2:ℕ):ℤ)) := by
  intro i
  have h := checked_rows i
  exact ⟨h.1,h.2.1,h.2.2.1,fun j hj => h.2.2.2 _ (covers j hj)⟩

end Level96

namespace Level96
def phiSum3 (v : List (ℕ × ℤ)) (a b w t : ZMod 3) :=
  sumExp v (fun m => phi3 a (m*b) ((96/m:ℕ)*w) t)
def phiSum4 (v : List (ℕ × ℤ)) (a b w t : ZMod 4) :=
  sumExp v (fun m => phi4 a (m*b) ((96/m:ℕ)*w) t)

theorem even3 : ∀ i : Fin 32, ∀ a b w : ZMod 3, a*a=1 → phiSum3 (evenRow i) a b w a=0 := by intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 1200000 in
theorem even4 : ∀ i : Fin 32, ∀ a b w : ZMod 4, a*a=1 → phiSum4 (evenRow i) a b w a=0 := by intro i; fin_cases i <;> decide +kernel

theorem phase_zero (i : Fin 32) (a b w t : ℤ) (hd : a*t-b*(96*w)=1) :
    sumExp (evenRow i) (fun m => phase a (m*b) ((96/m:ℕ)*w) t) = 0 := by
  have det3 : (a:ZMod 3)*t=1 := by
    have h : (a:ZMod 3)*t-b*(96*w)=1 := by exact_mod_cast congrArg (Int.castRingHom (ZMod 3)) hd
    simpa only [show (96:ZMod 3)=0 by decide,zero_mul,mul_zero,sub_zero] using h
  have det4 : (a:ZMod 4)*t=1 := by
    have h : (a:ZMod 4)*t-b*(96*w)=1 := by exact_mod_cast congrArg (Int.castRingHom (ZMod 4)) hd
    simpa only [show (96:ZMod 4)=0 by decide,zero_mul,mul_zero,sub_zero] using h
  have diag3 : ∀ a t : ZMod 3, a*t=1 → t=a := by decide
  have diag4 : ∀ a t : ZMod 4, a*t=1 → t=a := by decide
  have h3 : phiSum3 (evenRow i) a b w t = 0 := by rw [diag3 _ _ det3] at *; exact even3 i _ _ _ det3
  have h4 : phiSum4 (evenRow i) a b w t = 0 := by rw [diag4 _ _ det4] at *; exact even4 i _ _ _ det4
  have combine (v : List (ℕ × ℤ)) :
      sumExp v (fun m => phase a (m*b) ((96/m:ℕ)*w) t) =
      lift3 (phiSum3 v a b w t) + lift4 (phiSum4 v a b w t) := by
    induction v with
    | nil => simp [sumExp,phiSum3,phiSum4]
    | cons e v ih =>
      simp only [phiSum3,phiSum4,sumExp,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      simp only [phase,Int.cast_mul,Int.cast_natCast,zsmul_add,map_add,map_zsmul]
      abel
  rw [combine,h3,h4,map_zero,map_zero,add_zero]

end Level96

namespace Level96
open Complex UpperHalfPlane ModularForm Function Filter Matrix CongruenceSubgroup SlashInvariantForm
open scoped MatrixGroups ModularForm Topology
noncomputable section

def productExp {K : Type*} [CommGroupWithZero K] (v : List (ℕ × ℤ)) (f : ℕ → K) : K :=
  (v.map (fun e => (f e.1)^e.2)).prod

lemma productExp_mul {K : Type*} [CommGroupWithZero K] (v : List (ℕ × ℤ)) (f g : ℕ → K) :
    productExp v (fun m => f m*g m) = productExp v f * productExp v g := by
  induction v with
  | nil => simp [productExp]
  | cons e v ih =>
    simp only [productExp,List.map_cons,List.prod_cons,mul_zpow] at ih ⊢
    rw [ih]; ac_rfl

lemma productExp_power {K : Type*} [Field K] (v : List (ℕ × ℤ)) (x : K) (hx : x≠0) (f : ℕ → ℤ) :
    productExp v (fun m => x^f m) = x^(sumExp v f) := by
  induction v with
  | nil => simp [productExp,sumExp]
  | cons e v ih =>
    simp only [productExp,sumExp,List.map_cons,List.prod_cons,List.sum_cons] at ih ⊢
    rw [ih,zpow_add₀ hx,←_root_.zpow_mul,zsmul_eq_mul,mul_comm (f e.1) e.2]
    simp

lemma productExp_const {K : Type*} [Field K] (v : List (ℕ × ℤ)) (x : K) (hx : x≠0) :
    productExp v (fun _ => x) = x^(sumExp v (fun _ => (1:ℤ))) := by
  simpa only [zpow_one] using productExp_power v x hx (fun _ => (1:ℤ))

lemma productExp_congr {K : Type*} [CommGroupWithZero K] (v : List (ℕ × ℤ)) (f g : ℕ → K)
    (h : ∀ e ∈ v, f e.1 = g e.1) : productExp v f = productExp v g := by
  unfold productExp
  congr 1
  exact List.map_congr_left fun e he => congrArg (fun t : K => t^e.2) (h e he)

lemma even_value (v : List (ℕ × ℤ)) (z : ℍ) :
    etaProduct (twiceRow v) z = productExp v (fun m => scaledSquare m z) := by
  induction v with
  | nil => rfl
  | cons e v ih =>
    simp only [twiceRow,etaProduct,productExp,List.map_cons,List.prod_cons] at ih ⊢
    rw [ih]
    congr 1
    simp [scaledSquare,_root_.zpow_mul]

lemma productExp_character (v : List (ℕ × ℤ)) (f : ℕ → ZMod 12) :
    productExp v (fun m => character (f m)) = character (sumExp v f) := by
  induction v with
  | nil => simp [productExp,sumExp,character]
  | cons e v ih =>
    simp only [productExp,sumExp,List.map_cons,List.prod_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simp only [character,AddChar.map_add_eq_mul,AddChar.map_zsmul_eq_zpow]

end
end Level96

namespace Level96
open Complex UpperHalfPlane ModularForm Function Filter Matrix CongruenceSubgroup SlashInvariantForm
open scoped MatrixGroups ModularForm Topology
noncomputable section

theorem even_invariant (i : Fin 32) (γ : SL(2,ℤ)) (hg : γ ∈ Gamma0 96) :
    etaProduct (twiceRow (evenRow i)) ∣[(6:ℤ)] γ = etaProduct (twiceRow (evenRow i)) := by
  obtain ⟨w,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
  change γ 1 0 = 96*w at hc
  have det : γ 0 0*γ 1 1-γ 0 1*(96*w)=1 := by
    rw [←hc]; have d := γ.property; rwa [Matrix.det_fin_two] at d
  let ph (m : ℕ) := phase (γ 0 0) (m*γ 0 1) ((96/m:ℕ)*w) (γ 1 1)
  funext z
  apply (slash_action_eq'_iff _ _ γ z).mpr
  change etaProduct _ (γ • z) = autom γ z ^ (6:ℤ) * etaProduct _ z
  rw [even_value,even_value]
  have transform := productExp_congr (evenRow i) (fun m => scaledSquare m (γ • z))
    (fun m => (character (ph m)*autom γ z)*scaledSquare m z) (by
      intro e he
      obtain ⟨hp,hd⟩ := (even_data i).1 e he
      exact scaled_character γ w hc _ _ hp (Nat.mul_div_cancel' hd) z)
  rw [transform,productExp_mul,productExp_mul,productExp_character,
      productExp_const _ _ (autom_ne _ _),(even_data i).2.1]
  change character (sumExp _ (fun m => phase _ _ _ _))*_ * _ = _
  rw [phase_zero i _ _ _ _ det]
  simp [character]
end
end Level96

namespace Level96
open Complex UpperHalfPlane ModularForm Function Filter Matrix CongruenceSubgroup SlashInvariantForm
open scoped MatrixGroups ModularForm Topology
noncomputable section

lemma productExp_norm (v : List (ℕ × ℤ)) (f : ℕ → ℂ) :
    ‖productExp v f‖ = productExp v (fun m => ‖f m‖) := by
  induction v with
  | nil => simp [productExp]
  | cons e v ih => simpa only [productExp,List.map_cons,List.prod_cons,norm_mul,norm_zpow] using congrArg (‖f e.1‖ ^ e.2 * ·) ih

lemma radial_zero : Tendsto radial atImInfty (𝓝 0) := by
  have im : Tendsto (fun z : ℍ => z.im) atImInfty atTop := tendsto_comap
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (im.const_mul_atTop (show (0:ℝ) < Real.pi/(6*96) by positivity))
  apply h.congr
  intro z
  change Real.exp (-(Real.pi / (6*96) * z.im)) = Real.exp (-Real.pi*z.im/(6*96))
  congr 1
  ring

lemma residual_product (γ : SL(2,ℤ)) (v : List (ℕ × ℤ))
    (hd : ∀ e ∈ v, 0 < e.1 ∧ e.1 ∣ 96) :
    Tendsto (fun z => productExp v (fun m => residual γ m z)) atImInfty
      (𝓝 (productExp v (fun m => (Int.gcd m (γ 1 0):ℝ)/m))) := by
  induction v with
  | nil => exact tendsto_const_nhds
  | cons e v ih =>
    obtain ⟨hm,div⟩ := hd e List.mem_cons_self
    have nz : (Int.gcd e.1 (γ 1 0):ℝ)/e.1 ≠ 0 := by
      have hh := Nat.gcd_pos_of_pos_left (γ 1 0).natAbs hm
      change (Nat.gcd e.1 (γ 1 0).natAbs:ℝ)/e.1 ≠ 0
      positivity
    exact ((residual_limit γ hm div).zpow₀ e.2 (Or.inl nz)).mul
      (ih (fun t ht => hd t (List.mem_cons_of_mem _ ht)))

lemma width_positive (γ : SL(2,ℤ)) (i : Fin 32) :
    0 < sumExp (evenRow i) (fun m => (widthTerm γ m : ℤ)) := by
  let c := (γ 1 0).natAbs
  let j := Nat.gcd 96 c
  have jd : j ∣ 96 := Nat.gcd_dvd_left _ _
  have jle : j ≤ 96 := Nat.le_of_dvd (by decide) jd
  have h := (even_data i).2.2.2 ⟨j,by omega⟩ jd
  convert h using 1
  unfold sumExp
  congr 1
  apply List.map_congr_left
  intro e he
  have hd := ((even_data i).1 e he).2
  have eq : Nat.gcd j e.1 = Nat.gcd e.1 c := by
    dsimp [j]; rw [Nat.gcd_comm (Nat.gcd 96 c),←Nat.gcd_assoc,Nat.gcd_eq_left hd]
  change e.2 • (((96/e.1)*(Nat.gcd e.1 c)^2:ℕ):ℤ) = e.2 • (((96/e.1)*(Nat.gcd j e.1)^2:ℕ):ℤ)
  rw [eq]

theorem even_cuspidal (i : Fin 32) (γ : SL(2,ℤ)) :
    IsZeroAtImInfty (etaProduct (twiceRow (evenRow i)) ∣[(6:ℤ)] γ) := by
  let v := evenRow i
  let W := sumExp v (fun m => (widthTerm γ m:ℤ))
  have hw : 0 < W := width_positive γ i
  have order : W = (W.toNat : ℤ) := (Int.toNat_of_nonneg hw.le).symm
  have wz : W.toNat ≠ 0 := by omega
  have vanish : Tendsto (fun z => radial z ^ W) atImInfty (𝓝 0) := by
    have h := radial_zero.pow W.toNat
    rw [zero_pow wz] at h
    convert h using 1
    funext z
    exact congrArg (fun e : ℤ => radial z ^ e) order
  have normfac (z : ℍ) :
      ‖(etaProduct (twiceRow v) ∣[(6:ℤ)] γ) z‖ =
      productExp v (fun m => residual γ m z) * radial z ^ W := by
    let J := ‖autom γ z‖
    let X := radial z
    have hj : J ≠ 0 := (norm_pos_iff.mpr (autom_ne _ _)).ne'
    have hx : X ≠ 0 := (radial_pos z).ne'
    have den : denom γ z = autom γ z := by simp [autom,denom]
    rw [SL_slash_apply,den,even_value, norm_mul,productExp_norm,norm_zpow]
    have each (m : ℕ) : ‖scaledSquare m (γ • z)‖ = (residual γ m z * J) * X^(widthTerm γ m:ℤ) := by
      simp only [scaledSquare,norm_pow,zpow_natCast,residual,J,X]
      field_simp [(radial_pos z).ne',autom_ne]
    simp_rw [each]
    rw [productExp_mul,productExp_mul,productExp_const _ _ hj,productExp_power _ _ hx]
    change (productExp v _ * J^(sumExp v (fun _ => (1:ℤ))) * X^W) * J^(-(6:ℤ)) = _
    rw [show sumExp v (fun _ => (1:ℤ))=6 from (even_data i).2.1,_root_.zpow_neg]
    field_simp
    rfl
  change Tendsto _ atImInfty (𝓝 0)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  change Tendsto (fun z => ‖(etaProduct (twiceRow v) ∣[(6:ℤ)] γ) z‖) atImInfty (𝓝 0)
  simp_rw [normfac]
  simpa only [mul_zero] using (residual_product γ v (even_data i).1).mul vanish
end
end Level96

namespace Level96
open Complex UpperHalfPlane CongruenceSubgroup ModularForm Function Filter
open OMA.R_oeis_a003185_R2
open scoped Topology ModularForm MatrixGroups Manifold
theorem even_interpolates : H2 := by
  apply level96_interpolation
  intro i
  let v := twiceRow (evenRow i)
  have hd : ∀ e ∈ v, 0 < e.1 := by
    intro e he
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
    exact ((even_data i).1 t ht).1
  have holo : MDiff (etaProduct v) := by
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
    apply DifferentiableOn.congr (f:=fun y : ℂ => (v.map (fun (d,r) => ModularForm.eta (d*y)^r)).prod) (fun z hz => (all _ hd z hz).differentiableWithinAt)
    intro z hz
    simp [etaProduct, Function.comp_apply, ofComplex_apply_of_im_pos hz]
  let f : CuspForm (Gamma0 96) 6 :=
    { toFun := etaProduct v
      slash_action_eq' := by
        rintro A ⟨γ,hγ,rfl⟩
        exact even_invariant i γ hγ
      holo' := holo
      zero_at_cusps' := by
        intro c hc
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        apply (OnePoint.isZeroAt_iff_forall_SL2Z hc).2
        intro γ _
        exact even_cuspidal i γ }
  have eq : (⇑f : ℍ → ℂ) = etaProduct v := rfl
  have hwt : weighted v id = 24 * ((i.val+1:ℕ):ℤ) := by exact_mod_cast (even_data i).2.2.1
  refine ⟨f,?_,fun j hj => ?_⟩
  · rw [eq,eta_coeff hd hwt le_rfl,if_pos rfl]
  · have h : j.val+1 < i.val+1 := Nat.succ_lt_succ hj
    rw [eq,eta_coeff hd hwt h.le,if_neg h.ne]
end Level96

theorem OMA.solution : OMA.R_oeis_a003185_R2.H2 := by
  exact Level96.even_interpolates
