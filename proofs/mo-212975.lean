import OMAStatements.S_mo_212975
import Mathlib

namespace MO212975
open OMA.S_mo_212975
open scoped InnerProductSpace

noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2

lemma two_toReal : (2 : ENNReal).toReal = 2 := by norm_num

lemma summ (x : H) : Summable fun n => ‖x n‖ ^ 2 := by
  have := (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp (lp.memℓp x)
  simpa [two_toReal, Real.rpow_two] using this

lemma memℓp_of_summ {f : ℕ → ℂ} (h : Summable fun n => ‖f n‖ ^ 2) : Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simpa [two_toReal, Real.rpow_two] using h

lemma sq_norm (x : H) : ‖x‖ ^ 2 = ∑' n, ‖x n‖ ^ 2 := by
  have := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) x
  simpa [two_toReal, Real.rpow_two] using this

lemma ext_H {x y : H} (h : ∀ n, x n = y n) : x = y := Subtype.ext (funext h)

/-! the projection `P₁` onto `{x | x 0 = 0}` -/
def ind (n : ℕ) : ℂ := if n = 0 then 0 else 1

lemma norm_ind (n : ℕ) : ‖ind n‖ ≤ 1 := by unfold ind; split_ifs <;> simp

noncomputable def P1lin : H →ₗ[ℂ] H where
  toFun x := ⟨fun n => ind n * x n, memℓp_of_summ <| (summ x).of_nonneg_of_le
      (fun n => by positivity) (fun n => by
        rw [norm_mul, mul_pow]
        have : ‖ind n‖ ^ 2 ≤ 1 := by
          have := norm_ind n
          nlinarith [norm_nonneg (ind n)]
        nlinarith [sq_nonneg ‖x n‖])⟩
  map_add' x y := by apply Subtype.ext; funext n; simp [mul_add]; rfl
  map_smul' c x := by apply Subtype.ext; funext n; simp; ring

lemma P1lin_apply (x : H) (n : ℕ) : (P1lin x) n = ind n * x n := rfl

lemma norm_P1lin (x : H) : ‖P1lin x‖ ≤ 1 * ‖x‖ := by
  have h : ‖P1lin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [sq_norm, sq_norm]
    refine Summable.tsum_le_tsum (fun n => ?_) (summ _) (summ x)
    rw [P1lin_apply, norm_mul, mul_pow]
    have : ‖ind n‖ ^ 2 ≤ 1 := by
      have := norm_ind n
      nlinarith [norm_nonneg (ind n)]
    nlinarith [sq_nonneg ‖x n‖]
  rw [one_mul]
  nlinarith [norm_nonneg (P1lin x), norm_nonneg x]

noncomputable def P1 : H →L[ℂ] H := LinearMap.mkContinuous P1lin 1 norm_P1lin

lemma P1_apply (x : H) (n : ℕ) : (P1 x) n = ind n * x n := rfl

lemma P1_idem : P1 * P1 = P1 := by
  ext1 x; apply ext_H; intro n
  simp only [ContinuousLinearMap.mul_apply, P1_apply, ind]
  split_ifs <;> simp

lemma ind_conj (n : ℕ) : (starRingEnd ℂ) (ind n) = ind n := by
  unfold ind; split_ifs <;> simp

lemma P1_sa : star P1 = P1 := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1; funext n
  rw [P1_apply, P1_apply]
  simp only [RCLike.inner_apply, map_mul, ind_conj]; ring

/-! the von Neumann algebra `M = {P₁}''` -/
def S0 : Set (H →L[ℂ] H) := Set.centralizer {P1}

noncomputable def M : VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ S0
  centralizer_centralizer' := by
    show Set.centralizer (Set.centralizer (StarSubalgebra.centralizer ℂ S0 : Set (H →L[ℂ] H))) =
      (StarSubalgebra.centralizer ℂ S0 : Set (H →L[ℂ] H))
    rw [StarSubalgebra.coe_centralizer, Set.centralizer_centralizer_centralizer]

lemma mem_M {x : H →L[ℂ] H} : x ∈ M ↔ ∀ g ∈ S0, g * x = x * g ∧ star g * x = x * star g :=
  StarSubalgebra.mem_centralizer_iff ℂ

lemma P1_mem_S0 : P1 ∈ S0 := Set.mem_centralizer_iff.mpr fun m hm => by
  rw [Set.mem_singleton_iff.mp hm]

lemma mem_S0_of_mem_M {x : H →L[ℂ] H} (hx : x ∈ M) : x ∈ S0 := by
  refine Set.mem_centralizer_iff.mpr fun m hm => ?_
  rw [Set.mem_singleton_iff.mp hm]
  exact (mem_M.mp hx P1 P1_mem_S0).1

lemma comm_M {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) : x * y = y * x :=
  (mem_M.mp hx y (mem_S0_of_mem_M hy)).1.symm

lemma P1_mem_M : P1 ∈ M := by
  refine mem_M.mpr fun g hg => ⟨?_, ?_⟩
  · exact ((Set.mem_centralizer_iff.mp hg) P1 rfl).symm
  · have h := (Set.mem_centralizer_iff.mp hg) P1 rfl
    have h2 := congrArg star h
    simp only [star_mul, P1_sa] at h2
    exact h2

/-! the trace -/
noncomputable def e (i : ℕ) : H := lp.single 2 i (1 : ℂ)

lemma inner_e (i : ℕ) (f : H) : ⟪e i, f⟫_ℂ = f i := by
  simp [e, lp.inner_single_left]

lemma e_apply (i n : ℕ) : (e i) n = if n = i then 1 else 0 := by
  simp only [e, lp.single_apply, Pi.single_apply]

noncomputable def c : ℂ := (Real.sqrt (1 / 2) : ℝ)

lemma cc : (starRingEnd ℂ) c * c = 1 / 2 := by
  have h : (Real.sqrt (1 / 2)) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  simp only [c, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, h]; push_cast; ring

noncomputable def ξ (k : ℕ) : H := if k = 0 then c • e 0 else if k = 1 then c • e 1 else 0

noncomputable def tr (x : H →L[ℂ] H) : ℂ := ∑' k, ⟪ξ k, x (ξ k)⟫_ℂ

lemma tr_eq (x : H →L[ℂ] H) : tr x = (x (e 0)) 0 / 2 + (x (e 1)) 1 / 2 := by
  unfold tr
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [ξ, hk.1, hk.2])]
  rw [Finset.sum_pair (by norm_num)]
  have ξ0 : ξ 0 = c • e 0 := by simp [ξ]
  have ξ1 : ξ 1 = c • e 1 := by simp [ξ]
  rw [ξ0, ξ1, map_smul, map_smul, inner_smul_left, inner_smul_left, inner_smul_right,
    inner_smul_right, inner_e, inner_e, ← mul_assoc, ← mul_assoc, cc]; ring

lemma inner_adj_self (x : H →L[ℂ] H) (v : H) :
    ⟪v, (star x * x) v⟫_ℂ = ((‖x v‖ ^ 2 : ℝ) : ℂ) := by
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

lemma tr_star (x : H →L[ℂ] H) :
    tr (star x * x) = ((‖x (e 0)‖ ^ 2 / 2 + ‖x (e 1)‖ ^ 2 / 2 : ℝ) : ℂ) := by
  rw [tr_eq, ← inner_e, ← inner_e, inner_adj_self, inner_adj_self]
  push_cast; ring

/-- every vector is `y e₁ + y e₀` for some `y` commuting with `P₁` -/
noncomputable def yz (z : H) : H →L[ℂ] H :=
  (innerSL ℂ (e 1)).smulRight (P1 z) + (innerSL ℂ (e 0)).smulRight (z - P1 z)

lemma yz_apply (z w : H) : yz z w = w 1 • P1 z + w 0 • (z - P1 z) := by
  simp [yz, innerSL_apply_apply, inner_e]

lemma yz_mem (z : H) : yz z ∈ S0 := by
  refine Set.mem_centralizer_iff.mpr fun m hm => ?_
  rw [Set.mem_singleton_iff.mp hm]
  ext1 w
  simp only [ContinuousLinearMap.mul_apply, yz_apply, map_add, map_smul, map_sub]
  have h1 : (P1 w) 1 = w 1 := by simp [P1_apply, ind]
  have h0 : (P1 w) 0 = 0 := by simp [P1_apply, ind]
  have hPP : P1 (P1 z) = P1 z := by
    rw [← ContinuousLinearMap.mul_apply, P1_idem]
  rw [h1, h0, hPP]; simp

lemma yz_e (z : H) : yz z (e 1) + yz z (e 0) = z := by
  rw [yz_apply, yz_apply, e_apply, e_apply, e_apply, e_apply]
  simp

lemma faithful {x : H →L[ℂ] H} (hx : x ∈ M) (h0 : x (e 0) = 0) (h1 : x (e 1) = 0) : x = 0 := by
  ext1 z
  have hc := (mem_M.mp hx (yz z) (yz_mem z)).1
  rw [← yz_e z, map_add, ← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, ← hc,
    ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, h0, h1]
  simp

lemma trace_ok : IsFaithfulNormalTrace M tr := by
  refine ⟨fun x _ y _ => ?_, fun a x _ => ?_, fun x hx y hy => by rw [comm_M hx hy],
    fun x _ => ?_, fun x hx h => ?_, ?_, ⟨ξ, ?_, fun x _ => rfl⟩⟩
  · rw [tr_eq, tr_eq, tr_eq]; simp only [ContinuousLinearMap.add_apply, lp.coeFn_add,
      Pi.add_apply]; ring
  · rw [tr_eq, tr_eq]; simp only [ContinuousLinearMap.smul_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul]; ring
  · rw [tr_star]; constructor
    · rw [Complex.ofReal_re]; positivity
    · exact Complex.ofReal_im _
  · rw [tr_star] at h
    have h' : ‖x (e 0)‖ ^ 2 / 2 + ‖x (e 1)‖ ^ 2 / 2 = 0 := by exact_mod_cast h
    have a0 : ‖x (e 0)‖ = 0 := by nlinarith [sq_nonneg ‖x (e 0)‖, sq_nonneg ‖x (e 1)‖, norm_nonneg (x (e 0))]
    have a1 : ‖x (e 1)‖ = 0 := by nlinarith [sq_nonneg ‖x (e 0)‖, sq_nonneg ‖x (e 1)‖, norm_nonneg (x (e 1))]
    exact faithful hx (norm_eq_zero.mp a0) (norm_eq_zero.mp a1)
  · rw [tr_eq]; simp [e_apply]; norm_num
  · apply summable_of_ne_finset_zero (s := ({0, 1} : Finset ℕ))
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [ξ, hk.1, hk.2]

/-! the shift `T`: injective with range `P₁ H` -/
noncomputable def Sh : H →ₗ[ℂ] H where
  toFun x := ⟨fun n => if n = 0 then 0 else x (n - 1), memℓp_of_summ <| by
      rw [← summable_nat_add_iff 1]
      simpa using summ x⟩
  map_add' x y := by
    apply Subtype.ext; funext n
    show (if n = 0 then 0 else (x + y) (n - 1)) = (if n = 0 then 0 else x (n - 1)) +
      (if n = 0 then 0 else y (n - 1))
    split_ifs <;> simp
  map_smul' a x := by
    apply Subtype.ext; funext n
    show (if n = 0 then 0 else (a • x) (n - 1)) = a • (if n = 0 then 0 else x (n - 1))
    split_ifs <;> simp

lemma Sh_apply (x : H) (n : ℕ) : (Sh x) n = if n = 0 then 0 else x (n - 1) := rfl

lemma Sh_inj : Function.Injective Sh := by
  intro x y h
  apply ext_H; intro n
  have := congrArg (fun v : H => v (n + 1)) h
  simpa [Sh_apply] using this

lemma range_Sh : LinearMap.range Sh = LinearMap.range (P1 : H →ₗ[ℂ] H) := by
  ext y
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨Sh x, ext_H fun n => ?_⟩
    rw [P1_apply, Sh_apply, ind]; split_ifs <;> simp
  · rintro ⟨z, rfl⟩
    let x : H := ⟨fun n => (P1 z) (n + 1), memℓp_of_summ <| by
      have := (summable_nat_add_iff 1).mpr (summ (P1 z))
      simpa using this⟩
    refine ⟨x, ext_H fun n => ?_⟩
    rw [Sh_apply]
    split_ifs with hn
    · subst hn; simp [P1_apply, ind]
    · show (P1 z) (n - 1 + 1) = (P1 z) n
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]

theorem disproof : ¬ (type_of% @OMA.S_mo_212975.main) := by
  intro h
  let T : LinearMap.range ((1 : H →L[ℂ] H) : H →ₗ[ℂ] H) →ₗ[ℂ] H :=
    Sh.comp (Submodule.subtype _)
  have hsurj : LinearMap.range (Submodule.subtype (LinearMap.range ((1 : H →L[ℂ] H) : H →ₗ[ℂ] H)))
      = ⊤ := by
    rw [Submodule.range_subtype]
    exact LinearMap.range_eq_top.mpr (fun y => ⟨y, rfl⟩)
  have hT : LinearMap.range T = LinearMap.range (P1 : H →ₗ[ℂ] H) := by
    rw [LinearMap.range_comp, hsurj, Submodule.map_top, range_Sh]
  have hker : (LinearMap.ker T).map (Submodule.subtype _) =
      LinearMap.range ((0 : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
    have : LinearMap.ker T = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      exact Sh_inj.comp Subtype.val_injective
    rw [this, Submodule.map_bot, ContinuousLinearMap.coe_zero, LinearMap.range_zero]
  have key := h H M tr trace_ok 1 (one_mem M) P1 P1_mem_M 0 (zero_mem M) (one_mul 1) (star_one _)
    P1_idem P1_sa (zero_mul 0) (star_zero _) T hT hker
  rw [tr_eq, tr_eq, tr_eq] at key
  simp [P1_apply, ind, e_apply] at key

end MO212975

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212975.main) := MO212975.disproof
