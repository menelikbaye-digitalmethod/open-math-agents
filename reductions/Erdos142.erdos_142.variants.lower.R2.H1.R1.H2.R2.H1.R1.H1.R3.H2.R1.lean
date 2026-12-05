import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3
import Mathlib

/-! Every finite difference support of quasipolynomial size can be blocked by a
single palette on all its translates. Above the universal density threshold it
suffices to find a family of two-color charts on the four-free set whose residual
differences have small support. Independent chart palette costs add. The count is of distinct steps and permits
arbitrarily many surviving triples per step. Below the threshold all steps fit.
The shell-product examples motivating this formulation have a two-coloring with
no residual steps. The critical-fan and short-step results of the sibling
first-crossing reduction motivate using support in place of raw triple counts. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3_H2_R1

open Finset Filter

/-- Geometric input in the fixed above-threshold range with coefficient five. Overlapping two-color
charts localize surviving differences. Their palettes have additive cost. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S⊆Icc 1 N →
    (S : Set ℕ).IsAPOfLengthFree 4 → N<S.card^2 →
    (N:ℝ)*Real.exp (-5*Real.sqrt (Real.log N))<(S.card:ℝ) →
    ∃ (m : ℕ) (U : Fin m → Finset ℕ) (s : Fin m → ℕ)
      (c : Fin m → ℕ → Fin 2) (D : Fin m → Finset ℕ), S⊆univ.biUnion U ∧
      (∑ i, (2*s i+1)*2^(4*s i))^2*S.card≤K*N ∧
      ∀ i, U i⊆S ∧ 0<s i ∧ D i⊆Icc 1 N ∧ 2*(D i).card<2^(2*(s i)^2) ∧
      ∀ a d : ℕ, 0<d → a∈U i → a+d∈U i → a+2*d∈U i →
        c i a=c i (a+d) → c i (a+d)=c i (a+2*d) → d∈D i

/-- A single global palette blocks every translate of each selected difference. -/
def H2 : Prop :=
  ∀ (s : ℕ) (D : Finset ℕ), 0<s → (∀ d∈D, 0<d) → 2*D.card<2^(2*s^2) →
    ∃ c : ℕ → Fin (2*((2*s+1)*2^(4*s))), ∀ a d : ℕ, d∈D →
      c a=c (a+d) → c (a+d)≠c (a+2*d)

open Real

theorem balanced_scale (η : ℝ) (heta : 0<η) :
    ∃ K : ℝ, 0<K ∧ ∀ N : ℕ, 2≤N → ∃ s : ℕ, 0<s ∧ N≤2^(2*s^2) ∧
      (2*(s:ℝ)+1)*(2:ℝ)^(4*s) ≤ K*exp ((2*sqrt (2*log 2)+η)*sqrt (log N)) := by
  let P := sqrt (2*log 2)
  have log2 : 0<log 2 := log_pos (by norm_num)
  have hp : 0<P := sqrt_pos.mpr (by positivity)
  have hp2 : P^2=2*log 2 := sq_sqrt (by positivity)
  let K := 3+2/(P*η)
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨16*K,by positivity,?_⟩
  intro N hN
  have npos : (1:ℝ)<N := by exact_mod_cast hN
  have lpos : 0<log N := log_pos npos
  let z := sqrt (log N)
  let u := z/P
  have zpos : 0<z := sqrt_pos.mpr lpos
  have hz2 : z^2=log N := sq_sqrt lpos.le
  have upos : 0<u := div_pos zpos hp
  have eqzu : u*P=z := div_mul_cancel₀ _ hp.ne'
  let s := ⌈u⌉₊
  have lower : u≤(s:ℝ) := Nat.le_ceil _
  have upper : (s:ℝ)<u+1 := Nat.ceil_lt_add_one upos.le
  have hs : 0<s := Nat.one_le_ceil_iff.mpr upos
  have period : N≤2^(2*s^2) := by
    have hlog : log N≤log ((2:ℝ)^(2*s^2)) := by
      rw [Real.log_pow,←hz2,←eqzu,mul_pow,hp2]
      push_cast
      have cmp := pow_le_pow_left₀ upos.le lower 2
      nlinarith [mul_nonneg (show 0≤(s:ℝ)^2-u^2 by linarith) log2.le]
    have h := (log_le_log_iff (by positivity : (0:ℝ)<N) (by positivity)).mp hlog
    exact_mod_cast h
  have powform : (2:ℝ)^(4*s) = exp (log 2*(4*(s:ℝ))) := by
    rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num)]
    push_cast
    rfl
  have fourlog : exp (4*log 2)=16 := by
    rw [show (4:ℝ)*log 2=(4:ℕ)*log 2 by norm_num,Real.exp_nat_mul,Real.exp_log (by norm_num)]
    norm_num
  have pw : (2:ℝ)^(4*s)≤16*exp ((2*P)*z) := by
    rw [powform,←fourlog,←exp_add]
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left upper.le (mul_nonneg (show (0:ℝ)≤4 by norm_num) log2.le)
    rw [←eqzu]
    nlinarith [congrArg (fun v:ℝ => (2*u)*v) hp2]
  have leone : 1≤exp (η*z) := one_le_exp (by positivity)
  have lelin : η*z≤exp (η*z) := by linarith [Real.add_one_le_exp (η*z)]
  have posC : 0≤2/(P*η) := by positivity
  have weight : (2/(P*η))*(η*z)=2*u := by dsimp [u];field_simp
  have lp : 2*(s:ℝ)+1 ≤ K*exp (η*z) := by
    have h₁ := mul_le_mul_of_nonneg_left lelin posC
    rw [weight] at h₁
    dsimp [K]
    nlinarith

  refine ⟨s,hs,period,?_⟩
  calc (2*(s:ℝ)+1)*(2:ℝ)^(4*s) ≤ (K*exp (η*z))*(16*exp ((2*P)*z)) :=
      mul_le_mul lp pw (by positivity) (by positivity)
    _ = _ := by
      change _ = (16*K)*exp ((2*P+η)*z)
      rw [add_mul (2*P) η z,Real.exp_add];ring

theorem sharp_fixed_cutoff (a : ℝ) (ha : 4*sqrt (2*log 2)<a) :
    ∃ K : ℝ, 0<K ∧ ∀ N : ℕ, 2≤N → ∃ s : ℕ, 0<s ∧ 2*N<2^(2*s^2) ∧
      (2*(s:ℝ)+1)^2*(2:ℝ)^(8*s) ≤ K*exp (a*sqrt (log N)) := by
  let P := sqrt (2*log 2)
  have log2 : 0<log 2 := Real.log_pos (by norm_num)
  have hp : 0<P := sqrt_pos.mpr (by positivity)
  have ha' : 4*P<a := ha
  have ap : 0<a := by linarith
  let η := a/2-2*P
  have ep : 0<η := by dsimp [η];linarith
  obtain ⟨K,hK,bound⟩ := balanced_scale η ep
  refine ⟨K^2*exp (a*sqrt (log 4)),by positivity,?_⟩
  intro N hN
  obtain ⟨s,hs,per,cost⟩ := bound (4*N) (by omega)
  refine ⟨s,hs,by omega,?_⟩
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have nl : 0≤log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have lp : 0≤log 4 := Real.log_nonneg (by norm_num)
  have root : sqrt (log ((4*N:ℕ):ℝ)) ≤ sqrt (log 4)+sqrt (log N) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) np.ne']
    nlinarith [Real.sq_sqrt (add_nonneg lp nl),Real.sq_sqrt lp,Real.sq_sqrt nl,
      mul_nonneg (Real.sqrt_nonneg (log 4)) (Real.sqrt_nonneg (log N)),
      Real.sqrt_nonneg (log 4+log N),Real.sqrt_nonneg (log N),Real.sqrt_nonneg (log 4)]
  have cexp : 2*sqrt (2*log 2)+η=a/2 := by change 2*P+η=a/2;dsimp [η];ring
  rw [cexp] at cost
  have c2 := pow_le_pow_left₀ (by positivity : 0≤(2*(s:ℝ)+1)*(2:ℝ)^(4*s)) cost 2
  have pwr : ((2:ℝ)^(4*s))^2=(2:ℝ)^(8*s) := by rw [←pow_mul];congr 1;ring
  rw [mul_pow,pwr,mul_pow,←exp_nat_mul] at c2
  apply c2.trans
  rw [show ↑(2:ℕ)*(a/2*sqrt (log ((4*N:ℕ):ℝ)))=a*sqrt (log ((4*N:ℕ):ℝ)) by norm_num;ring]
  calc K^2*exp (a*sqrt (log ((4*N:ℕ):ℝ))) ≤ K^2*exp (a*(sqrt (log 4)+sqrt (log N))) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left root ap.le)) (sq_nonneg K)
    _ = _ := by rw [mul_add,exp_add];ring

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3.H2 := by
  classical
  rintro ⟨K,hgeo⟩ hpalette C _
  have log₂ : (0:ℝ)<log 2 := log_pos (by norm_num)
  have upper : 4*sqrt (2*log 2)<5 := by
    nlinarith [sq_sqrt (show 0≤2*log 2 by positivity),sqrt_nonneg (2*log 2),Real.log_two_lt_d9]
  obtain ⟨F,hF,scales⟩ := sharp_fixed_cutoff 5 upper
  obtain ⟨L,hL⟩ := exists_nat_gt F
  let M : ℕ := 16*(K+L+1)+2
  refine ⟨(M:ℝ),by exact_mod_cast (show 2≤M by dsimp [M];omega),?_⟩
  filter_upwards [hgeo,eventually_ge_atTop 2] with N geom hN
  intro S hS hfour hquad _
  have charts : ∃ (m : ℕ) (U : Fin m → Finset ℕ) (s : Fin m → ℕ)
      (c : Fin m → ℕ → Fin 2) (D : Fin m → Finset ℕ), S⊆univ.biUnion U ∧
      (∑ i, (2*s i+1)*2^(4*s i))^2*S.card≤(K+L+1)*N ∧
      ∀ i, U i⊆S ∧ 0<s i ∧ D i⊆Icc 1 N ∧ 2*(D i).card<2^(2*(s i)^2) ∧
      ∀ a d : ℕ, 0<d → a∈U i → a+d∈U i → a+2*d∈U i →
        c i a=c i (a+d) → c i (a+d)=c i (a+2*d) → d∈D i := by
    by_cases hard : (N:ℝ)*Real.exp (-5*sqrt (log N))<(S.card:ℝ)
    · obtain ⟨m,U,s,c,D,cover,price,props⟩ := geom S hS hfour hquad hard
      exact ⟨m,U,s,c,D,cover,price.trans (Nat.mul_le_mul_right N (by omega)),props⟩
    · have size := le_of_not_gt hard
      obtain ⟨s,hs,per,cost⟩ := scales N hN
      have real_price : (2*(s:ℝ)+1)^2*(2:ℝ)^(8*s)*(S.card:ℝ) ≤ (L:ℝ)*(N:ℝ) := calc
        _ ≤ (F*exp (5*sqrt (log N)))*((N:ℝ)*exp (-5*sqrt (log N))) :=
          mul_le_mul cost size (by positivity) (by positivity)
        _ = F*(N:ℝ) := by
          rw [neg_mul,Real.exp_neg]
          field_simp
        _ ≤ (L:ℝ)*(N:ℝ) := mul_le_mul_of_nonneg_right hL.le (by positivity)
      have price : (2*s+1)^2*2^(8*s)*S.card≤L*N := by exact_mod_cast real_price
      refine ⟨1,fun _ => S,fun _ => s,fun _ _ => 0,fun _ => Icc 1 N,?_,?_,?_⟩
      · exact fun x hx => mem_biUnion.mpr ⟨0,mem_univ _,hx⟩
      · have power : (2^(4*s):ℕ)^2=2^(8*s) := by rw [←pow_mul];congr 1;ring
        simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_nsmul,mul_pow,power]
          using price.trans (Nat.mul_le_mul_right N (show L≤K+L+1 by omega))
      · intro i
        refine ⟨Subset.rfl,hs,Subset.rfl,by simpa [Nat.card_Icc] using per,?_⟩
        intro a d pos _ _ hz _ _
        have last := (mem_Icc.mp (hS hz)).2
        exact mem_Icc.mpr ⟨pos,by omega⟩
  obtain ⟨m,U,s,c,D,covered,price,props⟩ := charts
  choose g hg using fun i => hpalette (s i) (D i) (props i).2.1
    (fun d h => (mem_Icc.mp ((props i).2.2.1 h)).1) (props i).2.2.2.1
  let w (i : Fin m) := 2*(2*((2*s i+1)*2^(4*s i)))
  let color (i : Fin m) (x : ℕ) : Fin (w i) := finProdFinEquiv (c i x,g i x)
  let ι := (i : Fin m) × Fin (w i)
  let q := Fintype.card ι
  let equiv : ι ≃ Fin q := Fintype.equivFin ι
  let cell (p : ι) := (U p.1).filter fun x => color p.1 x=p.2
  let B (j : Fin q) := cell (equiv.symm j)
  refine ⟨q,B,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,hU⟩ := mem_biUnion.mp (covered hx)
    let p : ι := ⟨i,color i x⟩
    refine mem_biUnion.mpr ⟨equiv p,mem_univ _,?_⟩
    change x∈cell (equiv.symm (equiv p))
    rw [equiv.symm_apply_apply]
    exact mem_filter.mpr ⟨hU,rfl⟩
  · intro j
    let p := equiv.symm j
    let i := p.1
    change cell p⊆Icc 1 N ∧ (cell p : Set ℕ).IsAPOfLengthFree 3
    refine ⟨(filter_subset _ _).trans ((props i).1.trans hS),?_⟩
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide : 1<3)
    rintro ⟨a,d,pos,line⟩
    have h₀ := line 0 (by decide)
    have h₁ := line 1 (by decide)
    have h₂ := line 2 (by decide)
    change a+0*d∈cell p at h₀
    change a+1*d∈cell p at h₁
    change a+2*d∈cell p at h₂
    simp only [zero_mul,Nat.add_zero,one_mul] at h₀ h₁
    obtain ⟨mem₀,col₀⟩ := mem_filter.mp h₀
    obtain ⟨mem₁,col₁⟩ := mem_filter.mp h₁
    obtain ⟨mem₂,col₂⟩ := mem_filter.mp h₂
    have first : (c i a,g i a)=(c i (a+d),g i (a+d)) := finProdFinEquiv.injective (col₀.trans col₁.symm)
    have next : (c i (a+d),g i (a+d))=(c i (a+2*d),g i (a+2*d)) := finProdFinEquiv.injective (col₁.trans col₂.symm)
    apply hg i a d ((props i).2.2.2.2 a d pos mem₀ mem₁ mem₂ (congrArg Prod.fst first) (congrArg Prod.fst next))
      (congrArg Prod.snd first) (congrArg Prod.snd next)
  · have eq : q=4*∑ i, (2*s i+1)*2^(4*s i) := by
      dsimp [q,ι]
      rw [Fintype.card_sigma,Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      simp [w]
      ring
    have bound : q^2*S.card ≤ M^3*N := calc
      q^2*S.card = 16*((∑ i, (2*s i+1)*2^(4*s i))^2*S.card) := by rw [eq];ring
      _ ≤ 16*((K+L+1)*N) := Nat.mul_le_mul_left _ price
      _ ≤ M^3*N := by
        rw [←mul_assoc]
        apply Nat.mul_le_mul_right
        exact (show 16*(K+L+1)≤M by dsimp [M];omega).trans (Nat.le_self_pow (by decide) M)
    exact_mod_cast bound

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3_H2_R1
