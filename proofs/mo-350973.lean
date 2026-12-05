import OMAStatements.S_mo_350973
import Mathlib

noncomputable section

namespace OMA.P_mo_350973

open OMA.S_mo_350973

private theorem finite_propertyT (K : Type) [Group K] [Finite K] : PropertyT K := by
  intro V _ _ _ π hπ
  classical
  have := Fintype.ofFinite K
  obtain ⟨v, hv1, hv⟩ := hπ Finset.univ 1 one_pos
  refine ⟨∑ k, π k v, ?_, ?_⟩
  · intro h0
    have key : ‖∑ k, (π k v - v)‖ < Fintype.card K := by
      calc ‖∑ k, (π k v - v)‖ ≤ ∑ k, ‖π k v - v‖ := norm_sum_le _ _
        _ < ∑ _k : K, (1:ℝ) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
              (fun k _ => hv k (Finset.mem_univ k))
        _ = Fintype.card K := by simp
    rw [Finset.sum_sub_distrib, h0, zero_sub, norm_neg, Finset.sum_const, Finset.card_univ,
      RCLike.norm_nsmul ℂ, hv1, nsmul_eq_mul, mul_one] at key
    exact lt_irrefl _ key
  · intro n _
    rw [map_sum]
    have h : ∀ k, (π n) (π k v) = π (n * k) v := by
      intro k
      rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    simp_rw [h]
    exact Fintype.sum_equiv (Equiv.mulLeft n) _ _ (fun k => rfl)

private abbrev V := lp (fun _ : ℤ => ℂ) 2

private lemma memℓp_comp (x : V) (e : ℤ ≃ ℤ) : Memℓp (fun n => x (e n)) 2 := by
  have hx := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num)] at hx ⊢
  exact e.summable_iff.2 hx

private lemma norm_comp (x : V) (e : ℤ ≃ ℤ) : ‖(⟨fun n => x (e n), memℓp_comp x e⟩ : V)‖ = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
  congr 1
  exact e.tsum_eq (fun n => ‖x n‖ ^ (2:ENNReal).toReal)

private def reindex (e : ℤ ≃ ℤ) : V ≃ₗᵢ[ℂ] V where
  toFun x := ⟨fun n => x (e n), memℓp_comp x e⟩
  invFun x := ⟨fun n => x (e.symm n), memℓp_comp x e.symm⟩
  map_add' x y := by ext n; rfl
  map_smul' c x := by ext n; rfl
  left_inv x := by ext n; simp
  right_inv x := by ext n; simp
  norm_map' x := norm_comp x e

private lemma reindex_apply (e : ℤ ≃ ℤ) (x : V) (n : ℤ) : reindex e x n = x (e n) := rfl

private lemma reindex_symm_apply (e : ℤ ≃ ℤ) (x : V) (n : ℤ) :
    (reindex e).symm x n = x (e.symm n) := rfl

private def sOp : V ≃ₗᵢ[ℂ] V := reindex (Equiv.neg ℤ)
private def tOp : V ≃ₗᵢ[ℂ] V := reindex (Equiv.subLeft 1)

private lemma sOp_apply (x : V) (n : ℤ) : sOp x n = x (-n) := rfl
private lemma tOp_apply (x : V) (n : ℤ) : tOp x n = x (1 - n) := rfl

private lemma sOp_sq : sOp * sOp = 1 := by
  apply LinearIsometryEquiv.ext
  intro x
  ext n
  simp [sOp_apply]

private lemma tOp_symm_apply (x : V) (n : ℤ) : tOp.symm x n = x (1 - n) := by
  show (reindex (Equiv.subLeft 1)).symm x n = _
  rw [reindex_symm_apply]
  simp [neg_add_eq_sub]

/-- The bound for words in the generators. -/
private lemma bound (g : V ≃ₗᵢ[ℂ] V) (hg : g ∈ Subgroup.closure ({sOp, tOp} : Set (V ≃ₗᵢ[ℂ] V))) :
    ∃ C : ℕ, ∀ v : V, ‖g v - v‖ ≤ C * (‖sOp v - v‖ + ‖tOp v - v‖) := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨1, fun v => by simp [norm_nonneg]⟩
    · exact ⟨1, fun v => by simp [norm_nonneg]⟩
  | one => exact ⟨0, fun v => by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨C1, h1⟩ := hx
    obtain ⟨C2, h2⟩ := hy
    refine ⟨C1 + C2, fun v => ?_⟩
    have : ‖(x * y) v - v‖ ≤ ‖y v - v‖ + ‖x v - v‖ := by
      rw [LinearIsometryEquiv.coe_mul, Function.comp_apply]
      calc ‖x (y v) - v‖ = ‖(x (y v) - x v) + (x v - v)‖ := by congr 1; abel
        _ ≤ ‖x (y v) - x v‖ + ‖x v - v‖ := norm_add_le _ _
        _ = ‖y v - v‖ + ‖x v - v‖ := by rw [← map_sub, LinearIsometryEquiv.norm_map]
    push_cast
    linarith [h1 v, h2 v]
  | inv x _ hx =>
    obtain ⟨C, h⟩ := hx
    refine ⟨C, fun v => ?_⟩
    have : ‖x⁻¹ v - v‖ = ‖x v - v‖ := by
      calc ‖x⁻¹ v - v‖ = ‖x (x⁻¹ v - v)‖ := (LinearIsometryEquiv.norm_map _ _).symm
        _ = ‖v - x v‖ := by
            rw [map_sub, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply]
        _ = ‖x v - v‖ := norm_sub_rev _ _
    rw [this]
    exact h v

private lemma norm_sq_of_support (x : V) (s : Finset ℤ) (hs : ∀ n ∉ s, x n = 0) :
    ‖x‖ ^ 2 = ∑ n ∈ s, ‖x n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [h, tsum_eq_sum (fun n hn => by simp [hs n hn])]

private def boxFun (N : ℕ) : ℤ → ℂ := fun n => if n ∈ Finset.Icc (-(N:ℤ)) N then 1 else 0

private lemma boxFun_mem (N : ℕ) : Memℓp (boxFun N) 2 := by
  refine (memℓp_zero ?_).of_exponent_ge (by norm_num)
  refine (Finset.Icc (-(N:ℤ)) N).finite_toSet.subset ?_
  intro n hn
  rw [Finset.mem_coe]
  by_contra h
  exact hn (if_neg h)

private def box (N : ℕ) : V := ⟨boxFun N, boxFun_mem N⟩

private lemma box_apply (N : ℕ) (n : ℤ) : box N n = boxFun N n := rfl

private lemma box_norm_sq (N : ℕ) : ‖box N‖ ^ 2 = 2 * N + 1 := by
  rw [norm_sq_of_support (box N) (Finset.Icc (-(N:ℤ)) N)]
  · rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ))]
    · simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
      have : ((N:ℤ) + 1 - -(N:ℤ)).toNat = 2 * N + 1 := by omega
      rw [this]
      push_cast
      ring
    · intro n hn
      simp [box_apply, boxFun, hn]
  · intro n hn
    simp [box_apply, boxFun, hn]

private lemma sOp_box (N : ℕ) : sOp (box N) = box N := by
  ext n
  rw [sOp_apply, box_apply, box_apply]
  simp only [boxFun, Finset.mem_Icc]
  split_ifs <;> first | rfl | omega

private lemma tOp_box_norm_sq (N : ℕ) : ‖tOp (box N) - box N‖ ^ 2 = 2 := by
  rw [norm_sq_of_support _ {-(N:ℤ), (N:ℤ) + 1}]
  · rw [Finset.sum_pair (by omega)]
    simp only [lp.coeFn_sub, Pi.sub_apply, tOp_apply, box_apply, boxFun, Finset.mem_Icc]
    have e1 : ¬ (-(N:ℤ) ≤ 1 - -(N:ℤ) ∧ 1 - -(N:ℤ) ≤ N) := by omega
    have e2 : (-(N:ℤ) ≤ -(N:ℤ) ∧ -(N:ℤ) ≤ N) := by omega
    have e3 : (-(N:ℤ) ≤ 1 - ((N:ℤ) + 1) ∧ 1 - ((N:ℤ) + 1) ≤ N) := by omega
    have e4 : ¬ (-(N:ℤ) ≤ (N:ℤ) + 1 ∧ (N:ℤ) + 1 ≤ N) := by omega
    rw [if_neg e1, if_pos e2, if_pos e3, if_neg e4]
    norm_num
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp only [lp.coeFn_sub, Pi.sub_apply, tOp_apply, box_apply, boxFun, Finset.mem_Icc]
    split_ifs <;> first | omega | simp

private lemma exists_almost (η : ℝ) (hη : 0 < η) :
    ∃ u : V, ‖u‖ = 1 ∧ ‖sOp u - u‖ + ‖tOp u - u‖ < η := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / η ^ 2)
  have hv2 := box_norm_sq N
  have hw2 := tOp_box_norm_sq N
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hvpos : 0 < ‖box N‖ := by
    by_contra h
    have h0 : ‖box N‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h0] at hv2
    nlinarith
  have hηN : 2 < N * η ^ 2 := (div_lt_iff₀ (by positivity)).1 hN
  have key : ‖tOp (box N) - box N‖ < η * ‖box N‖ := by
    refine (pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [hw2, mul_pow, hv2]
    nlinarith [sq_nonneg η]
  refine ⟨((‖box N‖⁻¹ : ℝ) : ℂ) • box N, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hvpos.ne']
  · rw [map_smul, map_smul, sOp_box, sub_self, norm_zero, zero_add, ← smul_sub, norm_smul,
      Complex.norm_real, norm_inv, norm_norm, inv_mul_lt_iff₀ hvpos]
    linarith [key]

private lemma eq_zero_of_inv (v : V) (h1 : sOp v = v) (h2 : (tOp * sOp * tOp⁻¹) v = v) : v = 0 := by
  have hs : ∀ n, v (-n) = v n := fun n => by
    have := congrArg (fun x : V => x n) h1
    simpa [sOp_apply] using this
  have h3 : sOp (tOp.symm v) = tOp.symm v := by
    simp only [LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_inv,
      Function.comp_apply] at h2
    have := congrArg tOp.symm h2
    rwa [LinearIsometryEquiv.symm_apply_apply] at this
  have ht : ∀ n, v (1 + n) = v (1 - n) := fun n => by
    have := congrArg (fun x : V => x n) h3
    simp only [sOp_apply, tOp_symm_apply, sub_neg_eq_add] at this
    exact this
  have hp : ∀ n, v (n + 2) = v n := fun n => by
    rw [show n + 2 = 1 + (n + 1) by ring, ht, show 1 - (n + 1) = -n by ring, hs]
  have hpk : ∀ (m : ℤ) (k : ℕ), v (m + 2 * k) = v m := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show m + 2 * ((k + 1 : ℕ) : ℤ) = (m + 2 * k) + 2 by push_cast; ring, hp, ih]
  ext m
  by_contra hm
  have hsum : Summable (fun n : ℤ => ‖v n‖ ^ 2) := by
    have := lp.memℓp v
    rw [memℓp_gen_iff (by norm_num)] at this
    simpa using this
  have hinj : Function.Injective (fun k : ℕ => m + 2 * (k : ℤ)) := by
    intro a b hab
    simp only [add_right_inj, mul_eq_mul_left_iff] at hab
    omega
  have hc := hsum.comp_injective hinj
  simp only [Function.comp_def, hpk] at hc
  rw [summable_const_iff] at hc
  apply hm
  simpa using hc

private def Gp : Subgroup (V ≃ₗᵢ[ℂ] V) := Subgroup.closure {sOp, tOp}

private theorem answer : ¬ ∀ (G : Type) [Group G], Group.FG G → ∀ H : Subgroup G, Group.FG H →
    PropertyT H → RelativePropertyT G (Subgroup.normalClosure (H : Set G)) := by
  intro hall
  classical
  have hsG : sOp ∈ Gp := Subgroup.subset_closure (by simp)
  have htG : tOp ∈ Gp := Subgroup.subset_closure (by simp)
  let s : Gp := ⟨sOp, hsG⟩
  let t : Gp := ⟨tOp, htG⟩
  have hFG : Group.FG Gp := (Group.fg_iff_subgroup_fg Gp).2 ⟨{sOp, tOp}, by simp [Gp]⟩
  let H : Subgroup Gp := Subgroup.zpowers s
  have hHFG : Group.FG H :=
    (Group.fg_iff_subgroup_fg H).2 ⟨{s}, by simp [H, Subgroup.zpowers_eq_closure]⟩
  have hfin : IsOfFinOrder s :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, Subtype.ext (by simp [s, pow_two, sOp_sq])⟩
  have hHfin : Finite H := hfin.finite_zpowers.to_subtype
  have hT : PropertyT H := finite_propertyT H
  have hAlm : AlmostHasInvariantVectors Gp.subtype := by
    intro S ε hε
    choose C hC using fun g : Gp => bound g.1 g.2
    obtain ⟨u, hu1, hu⟩ := exists_almost (ε / ((∑ g ∈ S, C g : ℕ) + 1)) (by positivity)
    refine ⟨u, hu1, fun g hg => ?_⟩
    have hCg : (C g : ℝ) ≤ (∑ g ∈ S, C g : ℕ) := by
      exact_mod_cast Finset.single_le_sum (fun _ _ => Nat.zero_le _) hg
    have hδ0 : 0 ≤ ‖sOp u - u‖ + ‖tOp u - u‖ := by positivity
    have hlt : (((∑ g ∈ S, C g : ℕ) : ℝ) + 1) * (‖sOp u - u‖ + ‖tOp u - u‖) < ε := by
      rw [lt_div_iff₀ (by positivity)] at hu
      linarith
    calc ‖Gp.subtype g u - u‖ = ‖(g : V ≃ₗᵢ[ℂ] V) u - u‖ := rfl
      _ ≤ C g * (‖sOp u - u‖ + ‖tOp u - u‖) := hC g u
      _ ≤ (((∑ g ∈ S, C g : ℕ) : ℝ) + 1) * (‖sOp u - u‖ + ‖tOp u - u‖) := by
          gcongr
          linarith
      _ < ε := hlt
  obtain ⟨v, hv0, hv⟩ := hall Gp hFG H hHFG hT V Gp.subtype hAlm
  have hsN : s ∈ Subgroup.normalClosure (H : Set Gp) :=
    Subgroup.subset_normalClosure (Subgroup.mem_zpowers s)
  have hcN : t * s * t⁻¹ ∈ Subgroup.normalClosure (H : Set Gp) :=
    (Subgroup.normalClosure_normal).conj_mem s hsN t
  have h1 : sOp v = v := hv s hsN
  have h2 : (tOp * sOp * tOp⁻¹) v = v := hv _ hcN
  exact hv0 (eq_zero_of_inv v h1 h2)

end OMA.P_mo_350973

end

open OMA.P_mo_350973 in
theorem OMA.solution : type_of% @OMA.S_mo_350973.main := answer
