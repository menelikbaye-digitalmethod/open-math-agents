import OMAStatements.S_mo_507505

/-! A classification and interpolation theorem for the shifted powers in Malkoun’s MO question 507505. -/

section
open Set Filter Complex Polynomial
open scoped Topology
noncomputable section
namespace FelixPowers

/-- A holomorphic logarithm of the displacement from the specified vertex. -/
def LogBranch (U : Set ℂ) (v : ℂ) (L : ℂ → ℂ) : Prop :=
  (∀ z ∈ U, DifferentiableAt ℂ L z) ∧ (∀ z ∈ U, Complex.exp (L z) = z-v)

/-- The real power defined by the chosen logarithm. -/
def branchPower (L : ℂ → ℂ) (a : ℝ) (z : ℂ) : ℂ := Complex.exp ((a:ℂ) * L z)

def fall (a : ℝ) : ℕ → ℂ
  | 0 => 1
  | m+1 => fall a m * ((a:ℂ)-(m:ℂ))

lemma fall_ne {a : ℝ} (ha : a ∉ Set.range ((↑) : ℕ → ℝ)) (m:ℕ) : fall a m ≠ 0 := by
  induction m with
  | zero => simp [fall]
  | succ m ih =>
    apply mul_ne_zero ih
    intro he
    apply ha
    exact ⟨m,by exact_mod_cast (sub_eq_zero.mp he).symm⟩

lemma branch_deriv {U : Set ℂ} (hU : IsOpen U) {v z : ℂ} {L : ℂ → ℂ}
    (hL : LogBranch U v L) (hz : z ∈ U) (a : ℝ) :
    HasDerivAt (branchPower L a) ((a:ℂ) * branchPower L (a-1) z) z := by
  have hd := (hL.1 z hz).hasDerivAt
  have he : (fun w => Complex.exp (L w)) =ᶠ[𝓝 z] (fun w => w-v) :=
    Filter.mem_of_superset (hU.mem_nhds hz) (fun w hw => hL.2 w hw)
  have he' := (hd.cexp.congr_of_eventuallyEq he.symm).unique ((hasDerivAt_id z).sub_const v)
  have hpow := (hd.const_mul (a:ℂ)).cexp
  convert! hpow using 1
  change (a:ℂ) * Complex.exp (↑(a-1)*L z) =
    Complex.exp ((a:ℂ)*L z) * ((a:ℂ)*deriv L z)
  have hs : ((a:ℂ) * L z) = ((a-1:ℝ):ℂ) * L z + L z := by push_cast;ring
  rw [hs,Complex.exp_add]
  linear_combination -(a:ℂ)*Complex.exp (((a-1:ℝ):ℂ)*L z)*he'

lemma differentiate_relation {n : ℕ} (U : Set ℂ) (hU : IsOpen U)
    (v : Fin n → ℂ) (L : Fin n → ℂ → ℂ) (a : Fin n → ℝ)
    (hbranch : ∀ j, LogBranch U (v j) (L j))
    (c : Fin n → ℂ) (P : ℂ[X])
    (h : ∀ z ∈ U, ∑ j, c j * branchPower (L j) (a j) z = P.eval z) (m : ℕ) :
    ∃ Q : ℂ[X], ∀ z ∈ U, ∑ j, (c j * fall (a j) m) *
      branchPower (L j) (a j - m) z = Q.eval z := by
  induction m with
  | zero => exact ⟨P,by simpa [fall] using h⟩
  | succ m ih =>
    obtain ⟨Q,hQ⟩ := ih
    refine ⟨Q.derivative,fun z hz => ?_⟩
    have hsum := HasDerivAt.fun_sum
      (u:=Finset.univ)
      (fun (j:Fin n) _ => (branch_deriv hU (hbranch j) hz (a j - m)).const_mul
        (c j * fall (a j) m))
    have he : (fun x => ∑ j, (c j * fall (a j) m) *
      branchPower (L j) (a j - m) x) =ᶠ[𝓝 z] (fun x => Q.eval x) :=
      Filter.mem_of_superset (hU.mem_nhds hz) (fun x hx => hQ x hx)
    have ht := (hsum.congr_of_eventuallyEq he.symm).unique (Q.hasDerivAt z)
    convert! ht using 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [show a j - ((m+1:ℕ):ℝ) = a j - m - 1 by push_cast; ring, fall]
    push_cast
    ring

lemma branch_norm {U : Set ℂ} {v z : ℂ} {L : ℂ → ℂ}
    (h : LogBranch U v L) (hz : z ∈ U) (a : ℝ) :
    ‖branchPower L a z‖ = ‖z-v‖^a := by
  rw [← h.2 z hz,branchPower,Complex.norm_exp,Complex.norm_exp, Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp]
  congr 1
  simp [mul_comm]

end FelixPowers
end

section
open Set Filter Complex
open scoped Topology

namespace FelixPowers

lemma log_derivative {U : Set ℂ} (hU : IsOpen U) {v z : ℂ} {L : ℂ → ℂ}
    (h : LogBranch U v L) (hz : z ∈ U) : (z-v) * deriv L z = 1 := by
  have he : (fun w => Complex.exp (L w)) =ᶠ[𝓝 z] (fun w => w-v) :=
    Filter.mem_of_superset (hU.mem_nhds hz) (fun w hw => h.2 w hw)
  rw [←h.2 z hz]
  exact (((h.1 z hz).hasDerivAt.cexp).congr_of_eventuallyEq he.symm).unique ((hasDerivAt_id z).sub_const v)

lemma powers_proportional {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    {v : ℂ} {L M : ℂ → ℂ} (hL : LogBranch U v L) (hM : LogBranch U v M) (a : ℝ) :
    ∃ q : ℂ, q ≠ 0 ∧ ∀ z ∈ U, branchPower L a z = q * branchPower M a z := by
  have hder : U.EqOn (deriv L) (deriv M) := by
    intro z hz
    apply mul_left_cancel₀ (a:=z-v)
    · rw [←hL.2 z hz]
      exact Complex.exp_ne_zero _
    · rw [log_derivative hU hL hz,log_derivative hU hM hz]
  obtain ⟨p,hp⟩ := hU.exists_eq_add_of_deriv_eq hc
    (fun z hz => (hL.1 z hz).differentiableWithinAt)
    (fun z hz => (hM.1 z hz).differentiableWithinAt) hder
  refine ⟨Complex.exp ((a:ℂ)*p), Complex.exp_ne_zero _, fun z hz => ?_⟩
  simp only [branchPower, hp hz, mul_add, Complex.exp_add, mul_comm]

lemma power_nat {U : Set ℂ} {v z : ℂ} {L : ℂ → ℂ} (h : LogBranch U v L)
    (hz : z ∈ U) (m : ℕ) : branchPower L m z = (z-v)^m := by
  simp [branchPower, Complex.exp_nat_mul, h.2 z hz]

end FelixPowers
end

section
open Set Filter Complex Polynomial
open scoped Topology
noncomputable section

namespace FelixPowers

lemma modulo_polynomials {n : ℕ} (U : Set ℂ) (hU : IsOpen U)
    (v : Fin n → ℂ) (L : Fin n → ℂ → ℂ) (a : Fin n → ℝ)
    (hclose : ∀ j, v j ∈ closure U) (hbranch : ∀ j, LogBranch U (v j) (L j))
    (hnat : ∀ j, a j ∉ Set.range ((↑) : ℕ → ℝ))
    (hpair : Function.Injective (fun j => (v j, a j)))
    (c : Fin n → ℂ) (P : ℂ[X])
    (h : ∀ z ∈ U, ∑ j, c j * branchPower (L j) (a j) z = P.eval z) :
    ∀ j, c j = 0 := by
  classical
  by_contra! hbad
  let s := Finset.univ.filter (fun j => c j ≠ 0)
  have hs : s.Nonempty := by simpa [s,Finset.Nonempty] using hbad
  obtain ⟨i,hi,hmin⟩ := s.exists_min_image a hs
  have hci : c i ≠ 0 := by simpa [s] using hi
  obtain ⟨m,hm⟩ := exists_nat_gt (a i)
  obtain ⟨Q,hQ⟩ := differentiate_relation U hU v L a hbranch c P h m
  let b (j : Fin n) := c j * fall (a j) m
  let D (z : ℂ) := branchPower (L i) (a i - m) z
  let l := 𝓝[U] (v i)
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hclose i)
  have hn : Tendsto id l (𝓝 (v i)) := nhdsWithin_le_nhds
  have hu : ∀ᶠ z in l, z ∈ U := self_mem_nhdsWithin
  have hdist (j : Fin n) : Tendsto (fun z => ‖z-v j‖) l (𝓝 ‖v i-v j‖) :=
    (hn.sub tendsto_const_nhds).norm
  have hpow (u : ℝ) (hu : 0<u) : Tendsto (fun z => ‖z-v i‖^u) l (𝓝 0) :=
    (by simpa using hdist i : Tendsto (fun z => ‖z-v i‖) l (𝓝 0)).rpow_const_nhds_zero hu
  have hD (z) : D z ≠ 0 := Complex.exp_ne_zero _
  have hinv : Tendsto (fun z => ‖(D z)⁻¹‖) l (𝓝 0) := by
    apply (hpow ((m:ℝ)-a i) (sub_pos.mpr hm)).congr'
    filter_upwards [hu] with z hz
    rw [norm_inv,show ‖D z‖ = _ from branch_norm (hbranch i) hz (a i-m),
      ← Real.rpow_neg (norm_nonneg _)]
    congr 1
    ring
  have hquot (j : Fin n) (hj : j ≠ i) :
      Tendsto (fun z => b j * (branchPower (L j) (a j-m) z / D z)) l (𝓝 0) := by
    by_cases hc : c j = 0
    · simp [b,hc]
    suffices hT : Tendsto (fun z => branchPower (L j) (a j-m) z / D z) l (𝓝 0) by
      simpa using hT.const_mul (b j)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    by_cases hv : v j = v i
    · have hle := hmin j (by simpa [s] using hc)
      have hlt : a i < a j := lt_of_le_of_ne hle (by
        intro he
        exact hj (hpair (Prod.ext hv he.symm)))
      apply (hpow (a j-a i) (sub_pos.mpr hlt)).congr'
      filter_upwards [hu] with z hz
      have hpos : 0 < ‖z-v i‖ := norm_pos_iff.mpr (by
        rw [←(hbranch i).2 z hz]
        exact Complex.exp_ne_zero _)
      rw [norm_div, branch_norm (hbranch j) hz,show ‖D z‖ = _ from branch_norm (hbranch i) hz _,hv,
        ← Real.rpow_sub hpos]
      congr 1
      ring
    · have hk := (hdist j).rpow_const (p:=a j-m)
          (Or.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hv))))
      have hprod := hk.mul hinv
      rw [mul_zero] at hprod
      apply hprod.congr'
      filter_upwards [hu] with z hz
      rw [div_eq_mul_inv,norm_mul,branch_norm (hbranch j) hz]
  have hsum : Tendsto (fun z => ∑ j, b j * (branchPower (L j) (a j-m) z / D z))
      l (𝓝 (∑ j : Fin n, if j=i then b i else 0)) := by
    apply tendsto_finsetSum
    intro j _
    by_cases hj : j=i
    · subst j
      simp only [if_true]
      simp [D,div_self (hD _)]
    · simpa [hj] using hquot j hj
  have hqi : Tendsto (fun z => Q.eval z / D z) l (𝓝 0) := by
    have hi' : Tendsto (fun z => (D z)⁻¹) l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hinv
    simpa [div_eq_mul_inv] using (Q.continuous.continuousAt.tendsto.comp hn).mul hi'
  have hzero : Tendsto (fun z => ∑ j, b j * (branchPower (L j) (a j-m) z / D z)) l (𝓝 0) := by
    apply hqi.congr'
    filter_upwards [hu] with z hz
    rw [← hQ z hz, Finset.sum_div]
    simp [b,mul_div_assoc]
  have hbi := tendsto_nhds_unique hsum hzero
  exact (mul_ne_zero hci (fall_ne (hnat i) m)) (by simpa [b] using hbi)

end FelixPowers
end

section
namespace FelixPowers

open Polynomial

/-- All linear relations are given by a finite, explicit binomial matrix. -/
theorem mixed_relations {n m : ℕ} {U : Set ℂ} (hU : U.Infinite)
    (F : Fin n → ℂ → ℂ)
    (hsep : ∀ (c : Fin n → ℂ) (P : ℂ[X]),
      (∀ z ∈ U, ∑ i, c i * F i z = P.eval z) → ∀ i, c i = 0)
    (w : Fin m → ℂ) (d : Fin m → ℕ) (D : ℕ) (hd : ∀ j, d j ≤ D)
    (c : Fin n → ℂ) (b : Fin m → ℂ) :
    (∀ z ∈ U, (∑ i, c i * F i z) + ∑ j, b j * (z - w j) ^ d j = 0) ↔
      (∀ i, c i = 0) ∧ ∀ k : Fin (D + 1),
        ∑ j, b j * ((-w j) ^ (d j - k.val) * ((d j).choose k.val : ℂ)) = 0 := by
  classical
  let Q : ℂ[X] := ∑ j, C (b j) * (X + C (-w j)) ^ d j
  have hv (z : ℂ) : Q.eval z = ∑ j, b j * (z - w j) ^ d j := by
    simp [Q, eval_finsetSum, sub_eq_add_neg]
  have hcoeff (k : ℕ) : Q.coeff k =
      ∑ j, b j * ((-w j) ^ (d j - k) * ((d j).choose k : ℂ)) := by
    simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow]
  constructor
  · intro h
    have hc := hsep c (-Q) (fun z hz => by
      rw [eval_neg, hv]
      exact eq_neg_of_add_eq_zero_left (h z hz))
    have hq : Q = 0 := Q.eq_zero_of_infinite_isRoot (hU.mono (fun z hz => by
      change Q.eval z = 0
      simpa [hv, hc] using h z hz))
    refine ⟨hc, fun k => ?_⟩
    rw [← hcoeff, hq, coeff_zero]
  · rintro ⟨hc, hb⟩
    have hq : Q = 0 := by
      ext k
      rw [coeff_zero, hcoeff]
      by_cases hk : k ≤ D
      · exact hb ⟨k, by omega⟩
      · apply Finset.sum_eq_zero
        intro j _
        simp [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (hd j) (Nat.lt_of_not_ge hk))]
    intro z _
    rw [← hv, hq]
    simp [hc]

end FelixPowers
end

section
namespace FelixPowers

open Polynomial

/-- To select a function basis, keep the nonpolynomial terms and any maximal
independent columns of the ordinary binomial matrix. -/
theorem mixed_independent_iff {n m : ℕ} {U : Set ℂ} (hU : U.Infinite)
    (F : Fin n → ℂ → ℂ)
    (hsep : ∀ (c : Fin n → ℂ) (P : ℂ[X]),
      (∀ z ∈ U, ∑ i, c i * F i z = P.eval z) → ∀ i, c i = 0)
    (w : Fin m → ℂ) (d : Fin m → ℕ) (D : ℕ) (hd : ∀ j, d j ≤ D) :
    LinearIndependent ℂ (Sum.elim (fun i (z : U) => F i z)
        (fun j (z : U) => ((z : ℂ) - w j) ^ d j)) ↔
      LinearIndependent ℂ (fun j (k : Fin (D+1)) =>
        (-w j) ^ (d j - k.val) * ((d j).choose k.val : ℂ)) := by
  classical
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro h b hb j
    have hb' (k : Fin (D+1)) := congrFun hb k
    have hfun := (mixed_relations hU F hsep w d D hd 0 b).2
      ⟨by simp, fun k => by simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hb' k⟩
    apply h (Sum.elim 0 b) _ (Sum.inr j)
    funext z
    simpa [Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hfun z z.property
  · intro h a hav
    have hfun (z : ℂ) (hz : z ∈ U) := congrFun hav (⟨z, hz⟩ : U)
    obtain ⟨ha, hb⟩ := (mixed_relations hU F hsep w d D hd
      (fun i => a (.inl i)) (fun j => a (.inr j))).1 (fun z hz => by
        simpa [Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hfun z hz)
    have hh := h (fun j => a (.inr j)) (by
      funext k
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hb k)
    intro ij
    cases ij with
    | inl i => exact ha i
    | inr j => exact hh j

end FelixPowers
end

section
namespace FelixPowers

/-- Independent functions admit distinct interpolation nodes for arbitrary prescribed data. -/
theorem interpolation_nodes {X : Type*} {n : ℕ} (f : Fin n → X → ℂ)
    (hf : LinearIndependent ℂ f) :
    ∃ p : Fin n ↪ X, (Matrix.of (fun i j => f j (p i))).det ≠ 0 ∧
        ∀ y : Fin n → ℂ, ∃! c : Fin n → ℂ, ∀ i, ∑ j, f j (p i) * c j = y i := by
  classical
  let row (x : X) (i : Fin n) := f i x
  let B := Pi.basisFun ℂ (Fin n)
  have hs : Submodule.span ℂ (Set.range row) = ⊤ := by
    by_contra h
    obtain ⟨L, hn, hk⟩ := (Submodule.span ℂ (Set.range row)).exists_le_ker_of_lt_top
      (lt_top_iff_ne_top.mpr h)
    have expansion (v : Fin n → ℂ) : (∑ i, v i * L (B i)) = L v := by
      simpa [B] using congrArg L (B.sum_repr v)
    have hL : ∀ i, L (B i) = 0 := by
      apply Fintype.linearIndependent_iff.mp hf
      funext x
      have hx : L (row x) = 0 := hk (Submodule.subset_span (Set.mem_range_self x))
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row, mul_comm] using
        (expansion (row x)).trans hx
    apply hn
    apply LinearMap.ext
    intro v
    change L v = 0
    rw [← expansion]
    simp [hL]
  have sel := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range row)
  rw [hs] at sel
  have hdim : Module.finrank ℂ (⊤ : Submodule ℂ (Fin n → ℂ)) = n := by
    rw [finrank_top]
    simp
  rw [hdim] at sel
  obtain ⟨g, hg, -, hgi⟩ := sel
  choose pts hp using hg
  have hp_inj : Function.Injective pts := by
    intro i j hij
    apply hgi.injective
    rw [← hp i, ← hp j, hij]
  let p : Fin n ↪ X := ⟨pts, hp_inj⟩
  let A := Matrix.of (fun i j : Fin n => f j (p i))
  have heq : A.row = g := funext fun i => hp i
  have hd : A.det ≠ 0 := Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.linearIndependent_row_iff.mp (heq.symm ▸ hgi))
  refine ⟨p, hd, fun y => ?_⟩
  have hunit : IsUnit A := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)
  obtain ⟨c, hc⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hunit) y
  refine ⟨c, fun i => congrFun hc i, fun d h => ?_⟩
  apply (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
  exact (funext h).trans hc.symm

end FelixPowers
end

section
namespace FelixPowers

open Set Filter Topology

/-- Within a connected domain the nonsingular sampling tuples form a relatively open dense set. -/
theorem generic_nodes {n : ℕ} {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (f : Fin n → ℂ → ℂ) (ha : ∀ j, AnalyticOnNhd ℂ (f j) U)
    (hl : LinearIndependent ℂ (fun j (z : U) => f j z)) :
    let Ω := univ.pi (fun _ : Fin n => U)
    let G := {p : Fin n → ℂ | p ∈ Ω ∧ (Matrix.of fun i j => f j (p i)).det ≠ 0}
    IsOpen G ∧ Ω ⊆ closure G := by
  classical
  let Ω := univ.pi (fun _ : Fin n => U)
  let D (p : Fin n → ℂ) := (Matrix.of fun i j => f j (p i)).det
  change IsOpen {p | p ∈ Ω ∧ D p ≠ 0} ∧ Ω ⊆ closure {p | p ∈ Ω ∧ D p ≠ 0}
  have ho : IsOpen Ω := isOpen_set_pi (Set.finite_univ) (fun _ _ => hU)
  have hΩ : IsPreconnected Ω := isPreconnected_univ_pi fun _ => hc
  have hD : AnalyticOnNhd ℂ D Ω := by
    intro p hp
    simp only [D, Matrix.det_apply', Matrix.of_apply]
    apply Finset.analyticAt_fun_sum
    intro σ _
    apply AnalyticAt.mul analyticAt_const
    apply Finset.analyticAt_fun_prod
    intro j _
    let proj := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) (σ j)
    change AnalyticAt ℂ (f j ∘ proj) p
    exact (ha j (proj p) (hp (σ j) (mem_univ _))).comp (proj.analyticAt p)
  obtain ⟨p, hgood, -⟩ := interpolation_nodes _ hl
  have hp : (fun i => (p i : ℂ)) ∈ Ω := fun i _ => (p i).property
  refine ⟨?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, hne⟩
    exact Filter.inter_mem (ho.mem_nhds hz) (((hD z hz).continuousAt).eventually_ne hne)
  · intro z hz
    rw [mem_closure_iff]
    intro V hV hzV
    by_contra hempty
    have hv : D =ᶠ[𝓝 z] 0 := by
      filter_upwards [hV.mem_nhds hzV, ho.mem_nhds hz] with x hxV hx
      by_contra h
      exact hempty ⟨x, hxV, hx, h⟩
    exact hgood (hD.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ hz hv hp)

end FelixPowers
end

section
open Set Complex Polynomial
open scoped Topology
namespace FelixPowers

theorem complete : type_of% @OMA.S_mo_507505.main := by
  constructor
  · intro n m D U hU hne v L a hclose hbranch hnat hpair w d hd
    obtain ⟨z,hz⟩ := hne
    constructor
    · exact mixed_relations (infinite_of_mem_nhds z (hU.mem_nhds hz))
        (fun i => branchPower (L i) (a i))
        (modulo_polynomials U hU v L a hclose hbranch hnat hpair) w d D hd
    · exact mixed_independent_iff (infinite_of_mem_nhds z (hU.mem_nhds hz))
        (fun i => branchPower (L i) (a i))
        (modulo_polynomials U hU v L a hclose hbranch hnat hpair) w d D hd
  refine ⟨fun U hu hc v L M hL hM a => powers_proportional hu hc hL hM a,
    fun U v L h z hz m => power_nat h hz m, ?_⟩
  intro n U hU hc f ha hl
  exact ⟨interpolation_nodes _ hl, generic_nodes hU hc f ha hl⟩

end FelixPowers
end

theorem OMA.solution : type_of% @OMA.S_mo_507505.main := FelixPowers.complete
