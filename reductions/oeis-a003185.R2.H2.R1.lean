import OMAReductions.R_oeis_a003185_R2
import Mathlib.NumberTheory.ModularForms.DedekindEta

/-!
Prescribe the first 32 coefficients of a weight-six cusp form on Γ₀(96).
The eta products listed in the proof have consecutive leading terms q through q^32.
H1 is the level-96 eta-quotient transformation law. H2 is cusp decay away from
infinity under the positive-order criterion. The proof verifies holomorphy on the
upper half plane, decay at infinity and the leading Fourier coefficients.

Credit: @IvanWest33
-/

namespace OMA.R_oeis_a003185_R2_H2_R1

open Complex UpperHalfPlane ModularForm Function Filter CongruenceSubgroup
open OMA.R_oeis_a003185_R2
open scoped Topology ModularForm MatrixGroups Manifold

def H1 : Prop := ∀ v : List (ℕ × ℤ),
  let w := fun (t : ℕ → ℕ) => (v.map (fun (d,r) => (t d : ℤ) * r)).sum
  let F : ℍ → ℂ := fun z => (v.map (fun (d,r) => ModularForm.eta (d * (z:ℂ)) ^ r)).prod
  (∀ e ∈ v, e.1 ∣ 96) → w (fun _ => 1) = 12 →
  w id % 24 = 0 → w (fun d => 96/d) % 24 = 0 →
  w (padicValNat 2) % 2 = 0 → w (padicValNat 3) % 2 = 0 →
  ∀ γ ∈ (Gamma0 96 : Subgroup (GL (Fin 2) ℝ)), F ∣[(6 : ℤ)] γ = F

def H2 : Prop := ∀ v : List (ℕ × ℤ),
  let w := fun (t : ℕ → ℕ) => (v.map (fun (d,r) => (t d : ℤ) * r)).sum
  let F : ℍ → ℂ := fun z => (v.map (fun (d,r) => ModularForm.eta (d * (z:ℂ)) ^ r)).prod
  (∀ e ∈ v, e.1 ∣ 96) → w (fun _ => 1) = 12 →
  (∀ c : Fin 97, c.val ∣ 96 → 0 < w (fun d => (96/d) * Nat.gcd c.val d ^ 2)) →
  ∀ c : OnePoint ℝ, IsCusp c (Gamma0 96 : Subgroup (GL (Fin 2) ℝ)) →
    c ≠ OnePoint.infty → c.IsZeroAt F 6

section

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
      ∀ j : Fin 32, j < i → (qExpansion 1 f).coeff (j.val+1) = 0) : OMA.R_oeis_a003185_R2.H2 := by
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

private lemma scaledQ (h : ℝ) (d : ℕ) (z : ℂ) : Periodic.qParam h (d*z) = Periodic.qParam h z ^ d := by
  simp only [Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma q24 (z : ℂ) : Periodic.qParam 24 z ^ 24 = Periodic.qParam 1 z := by
  simp only [Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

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

end

theorem main : H1 → H2 → OMA.R_oeis_a003185_R2.H2 := by
  intro h1 h2
  let rows : Fin 32 → List (ℕ × ℤ) := ![
    [(2,12)],
    [(4,12)],
    [(6,12)],
    [(8,12)],
    [(8,6), (12,6)],
    [(12,12)],
    [(4,6), (24,6)],
    [(16,12)],
    [(12,6), (24,6)],
    [(12,4), (16,6), (48,2)],
    [(2,4), (32,8)],
    [(24,12)],
    [(6,4), (8,4), (32,2), (96,2)],
    [(4,4), (16,2), (48,6)],
    [(12,2), (24,6), (48,4)],
    [(16,6), (48,6)],
    [(2,2), (12,3), (16,3), (32,1), (96,3)],
    [(12,4), (48,8)],
    [(4,1), (12,3), (16,2), (32,3), (96,3)],
    [(8,2), (12,4), (16,2), (96,4)],
    [(3,4), (6,2), (48,2), (96,4)],
    [(16,6), (24,2), (96,4)],
    [(4,2), (16,1), (32,3), (48,3), (96,3)],
    [(48,12)],
    [(8,1), (12,2), (16,1), (24,1), (48,3), (96,4)],
    [(8,2), (16,2), (48,4), (96,4)],
    [(3,4), (12,1), (48,1), (96,6)],
    [(4,1), (12,-3), (16,-1), (48,15)],
    [(2,2), (6,-2), (16,-4), (48,16)],
    [(24,2), (48,6), (96,4)],
    [(4,6), (24,-2), (96,8)],
    [(32,6), (96,6)]]

  let weighted (v : List (ℕ × ℤ)) (f : ℕ → ℕ) : ℤ :=
    (v.map (fun (d,r) => (f d : ℤ) * r)).sum

  have certificate (i : Fin 32) :
      (∀ e ∈ rows i, e.1 ∣ 96) ∧
      weighted (rows i) (fun _ => 1) = 12 ∧
      weighted (rows i) id = 24 * (i.val + 1 : ℕ) ∧
      weighted (rows i) (fun d => 96/d) % 24 = 0 ∧
      weighted (rows i) (padicValNat 2) % 2 = 0 ∧
      weighted (rows i) (padicValNat 3) % 2 = 0 ∧
      (∀ c : Fin 97, c.val ∣ 96 →
        0 < weighted (rows i) (fun d => (96/d) * Nat.gcd c.val d ^ 2)) := by
    revert i
    decide +kernel +revert

  let etaProduct (v : List (ℕ × ℤ)) (z : ℍ) : ℂ :=
    (v.map fun (e : ℕ × ℤ) => ModularForm.eta (e.1 * (z:ℂ)) ^ e.2).prod

  let euler (q : ℂ) := ∏' n : ℕ, (1 - q^(n+1))
  let unitPart (v : List (ℕ × ℤ)) (q : ℂ) : ℂ :=
    (v.map fun e => euler (q^e.1) ^ e.2).prod

  have eta_factor (v : List (ℕ × ℤ)) (z : ℍ) :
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

  have euler_zero : euler 0 = 1 := by simp [euler]
  have unit_analytic (v : List (ℕ × ℤ)) (hv : ∀ e ∈ v, 0 < e.1) :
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

  have eta_coeff {v : List (ℕ × ℤ)} (hv : ∀ e ∈ v, 0 < e.1)
      {m n : ℕ} (weight : weighted v id = 24 * (m:ℤ)) (hn : n ≤ m) :
      (qExpansion 1 (etaProduct v)).coeff n = if n = m then 1 else 0 := by
    obtain ⟨u0,au⟩ := unit_analytic v hv
    have p : AnalyticAt ℂ (fun q : ℂ => q^m) 0 := by fun_prop
    have germ := cusp_germ (etaProduct v) (fun q => q^m * unitPart v q)
      (p.mul au).continuousAt (by
        intro z
        rw [eta_factor,weight,zpow_mul, zpow_natCast]
        norm_cast
        rw [q24])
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
  apply level96_interpolation
  intro i
  have hd : ∀ e ∈ rows i, 0 < e.1 := fun e he =>
    Nat.pos_of_dvd_of_pos ((certificate i).1 e he) (by decide)
  have weight : weighted (rows i) id = 24 * ((i.val+1:ℕ):ℤ) := by
    exact_mod_cast (certificate i).2.2.1
  have cert := certificate i
  have holo : MDiff (etaProduct (rows i)) := by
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
    apply DifferentiableOn.congr (f:=fun y : ℂ => ((rows i).map (fun (d,r) => ModularForm.eta (d*y)^r)).prod) (fun z hz => (all _ hd z hz).differentiableWithinAt)
    intro z hz
    simp [etaProduct, Function.comp_apply, ofComplex_apply_of_im_pos hz]
  let f : CuspForm (Gamma0 96) 6 :=
    { toFun := etaProduct (rows i)
      slash_action_eq' := h1 (rows i) cert.1 cert.2.1
        (by dsimp; change weighted (rows i) id % 24 = 0; rw [weight]; simp)
        cert.2.2.2.1 cert.2.2.2.2.1 cert.2.2.2.2.2.1
      holo' := holo
      zero_at_cusps' := by
        intro c hc
        by_cases ec : c = OnePoint.infty
        · subst c
          apply OnePoint.isZeroAt_infty_iff.mpr
          obtain ⟨_,an⟩ := unit_analytic _ hd
          have tt := ((continuousAt_id.pow (i.val+1)).mul an.continuousAt).tendsto.comp
            (qParam_tendsto_atImInfty (h:=1) one_pos)
          change Tendsto (etaProduct (rows i)) atImInfty (𝓝 0)
          have fac (z : ℍ) : etaProduct (rows i) z =
              (Periodic.qParam 1 z)^(i.val+1) * unitPart (rows i) (Periodic.qParam 1 z) := by
            rw [eta_factor,weight,zpow_mul,zpow_natCast]
            norm_cast
            rw [q24]
          rw [show etaProduct (rows i) = _ from funext fac]
          simpa only [Function.comp_def, Pi.mul_apply, Pi.pow_apply, id_eq, zero_pow (Nat.succ_ne_zero _), zero_mul]
            using tt
        · exact h2 (rows i) cert.1 cert.2.1 cert.2.2.2.2.2.2 c hc ec }
  have eq : (⇑f : ℍ → ℂ) = etaProduct (rows i) := rfl
  refine ⟨f,?_,fun j hj => ?_⟩
  · rw [eq,eta_coeff hd weight le_rfl,if_pos rfl]
  · have lt : j.val + 1 < i.val + 1 := Nat.succ_lt_succ hj
    rw [eq,eta_coeff hd weight lt.le,if_neg lt.ne]

end OMA.R_oeis_a003185_R2_H2_R1
