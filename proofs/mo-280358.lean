import OMAStatements.S_mo_280358
import Mathlib

namespace MO280358

open BoundedContinuousFunction

abbrev Y := ℤ →ᵇ ℂ
abbrev X := Y × ℂ

noncomputable def mk (f : ℤ → ℂ) (C : ℝ) (h : ∀ n, ‖f n‖ ≤ C) : Y :=
  ofNormedAddCommGroupDiscrete f C h

@[simp] lemma mk_apply (f : ℤ → ℂ) (C : ℝ) (h : ∀ n, ‖f n‖ ≤ C) (n : ℤ) :
    mk f C h n = f n := rfl

noncomputable def shift (k : ℤ) : Y →L[ℂ] Y :=
  LinearMap.mkContinuous
    { toFun := fun x => mk (fun n => x (n - k)) ‖x‖ (fun n => norm_coe_le_norm x _)
      map_add' := fun x y => by ext n; simp
      map_smul' := fun a x => by ext n; simp } 1
    (fun x => by rw [one_mul]; exact (norm_le (norm_nonneg _)).2 (fun n => norm_coe_le_norm x _))

@[simp] lemma shift_apply (k : ℤ) (x : Y) (n : ℤ) : shift k x n = x (n - k) := rfl

noncomputable def U : Y →L[ℂ] Y := shift 1
noncomputable def V : Y →L[ℂ] Y := shift (-1)

lemma UV : U * V = 1 := by ext x n; simp [U, V]
lemma VU : V * U = 1 := by ext x n; simp [U, V]

lemma U_unit : IsUnit U := ⟨⟨U, V, UV, VU⟩, rfl⟩

noncomputable def T : X →L[ℂ] X := U.prodMap (0 : ℂ →L[ℂ] ℂ)
noncomputable def P : X →L[ℂ] X := (0 : Y →L[ℂ] Y).prodMap (ContinuousLinearMap.id ℂ ℂ)

@[simp] lemma T_apply (v : X) : T v = (U v.1, 0) := rfl
@[simp] lemma P_apply (v : X) : P v = (0, v.2) := rfl

lemma pm_apply {A B C D : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B]
    [NormedSpace ℂ B] [NormedAddCommGroup C] [NormedSpace ℂ C] [NormedAddCommGroup D]
    [NormedSpace ℂ D] (f : A →L[ℂ] B) (g : C →L[ℂ] D) (v : A × C) :
    (f.prodMap g) v = (f v.1, g v.2) := rfl

lemma alg_apply (z : ℂ) (v : X) : (algebraMap ℂ (X →L[ℂ] X) z) v = z • v := by
  simp [Algebra.algebraMap_eq_smul_one]

lemma algY_apply (z : ℂ) (v : Y) : (algebraMap ℂ (Y →L[ℂ] Y) z) v = z • v := by
  simp [Algebra.algebraMap_eq_smul_one]

lemma spec_T : ({0} : Set ℂ) ∪ spectrum ℂ U = spectrum ℂ T := by
  ext z
  simp only [Set.mem_union, Set.mem_singleton_iff, spectrum.mem_iff]
  constructor
  · rintro (rfl | hz) hu
    · obtain ⟨u, hu⟩ := hu
      have h1 : (u : X →L[ℂ] X) (0, 1) = 0 := by
        rw [hu]; simp [alg_apply]
      have h2 : ((u⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) ((u : X →L[ℂ] X) (0, 1)) = (0, 1) := by
        rw [← ContinuousLinearMap.mul_apply, Units.inv_mul]; rfl
      rw [h1, map_zero] at h2
      have := congrArg Prod.snd h2
      simp at this
    · apply hz
      obtain ⟨u, hu⟩ := hu
      have hz0 : z ≠ 0 := by
        rintro rfl
        have h1 : (u : X →L[ℂ] X) (0, 1) = 0 := by
          rw [hu]; simp [alg_apply]
        have h2 : ((u⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) ((u : X →L[ℂ] X) (0, 1)) = (0, 1) := by
          rw [← ContinuousLinearMap.mul_apply, Units.inv_mul]; rfl
        rw [h1, map_zero] at h2
        have := congrArg Prod.snd h2
        simp at this
      set S : X →L[ℂ] X := ((u⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X)
      have hS1 : ∀ v, (u : X →L[ℂ] X) (S v) = v := fun v => by
        show ((u : X →L[ℂ] X) * S) v = v; rw [Units.mul_inv]; rfl
      have hS2 : ∀ v, S ((u : X →L[ℂ] X) v) = v := fun v => by
        show (S * (u : X →L[ℂ] X)) v = v; rw [Units.inv_mul]; rfl
      rw [hu] at hS1 hS2
      let W : Y →L[ℂ] Y :=
        (ContinuousLinearMap.fst ℂ Y ℂ).comp (S.comp (ContinuousLinearMap.inl ℂ Y ℂ))
      have hW : ∀ x, W x = (S (x, 0)).1 := fun x => rfl
      have hsnd : ∀ x : Y, (S (x, 0)).2 = 0 := fun x => by
        have := congrArg Prod.snd (hS1 (x, 0))
        simp [alg_apply] at this
        rcases this with h | h
        · exact absurd h hz0
        · exact h
      refine ⟨⟨algebraMap ℂ (Y →L[ℂ] Y) z - U, W, ?_, ?_⟩, rfl⟩
      · ext x n
        have := congrArg Prod.fst (hS1 (x, 0))
        simp only [ContinuousLinearMap.sub_apply, alg_apply, T_apply, Prod.fst_sub,
          Prod.smul_fst] at this
        simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply, algY_apply,
          hW, ContinuousLinearMap.one_apply]
        rw [this]
      · ext x n
        have h := hS2 (x, 0)
        have e : (algebraMap ℂ (X →L[ℂ] X) z - T) (x, 0)
            = ((algebraMap ℂ (Y →L[ℂ] Y) z - U) x, 0) := by
          ext <;> simp [alg_apply, algY_apply]
        rw [e] at h
        simp only [ContinuousLinearMap.mul_apply, hW, ContinuousLinearMap.one_apply]
        rw [h]
  · intro h
    by_contra hcon
    push_neg at hcon
    obtain ⟨hz0, hzU⟩ := hcon
    apply h
    obtain ⟨w, hw⟩ := hzU
    set W : Y →L[ℂ] Y := ((w⁻¹ : (Y →L[ℂ] Y)ˣ) : Y →L[ℂ] Y)
    have hW1 : ∀ v, (algebraMap ℂ (Y →L[ℂ] Y) z - U) (W v) = v := fun v => by
      rw [← hw]; show ((w : Y →L[ℂ] Y) * W) v = v; rw [Units.mul_inv]; rfl
    have hW2 : ∀ v, W ((algebraMap ℂ (Y →L[ℂ] Y) z - U) v) = v := fun v => by
      rw [← hw]; show (W * (w : Y →L[ℂ] Y)) v = v; rw [Units.inv_mul]; rfl
    refine ⟨⟨algebraMap ℂ (X →L[ℂ] X) z - T, W.prodMap ((z⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ),
      ?_, ?_⟩, rfl⟩
    · refine ContinuousLinearMap.ext fun v => ?_
      have := hW1 v.1
      simp only [ContinuousLinearMap.sub_apply, algY_apply] at this
      refine Prod.ext ?_ ?_
      · simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply, alg_apply,
          T_apply, pm_apply, Prod.fst_sub, Prod.smul_fst,
          ContinuousLinearMap.one_apply]
        exact this
      · simp [alg_apply, pm_apply, mul_inv_cancel_left₀ hz0]
    · refine ContinuousLinearMap.ext fun v => ?_
      have := hW2 v.1
      simp only [ContinuousLinearMap.sub_apply, algY_apply] at this
      refine Prod.ext ?_ ?_
      · simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply, alg_apply,
          T_apply, pm_apply, Prod.fst_sub, Prod.smul_fst,
          ContinuousLinearMap.one_apply]
        exact this
      · simp [alg_apply, pm_apply, inv_mul_cancel_left₀ hz0]

def Msub : Submodule ℂ X where
  carrier := {v | (∀ n : ℤ, n < 0 → v.1 n = 0) ∧ v.1 0 = v.2}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨fun n hn => by simp [ha1 n hn, hb1 n hn], by simp [ha2, hb2]⟩
  zero_mem' := ⟨fun n _ => rfl, rfl⟩
  smul_mem' := by
    rintro c a ⟨ha1, ha2⟩
    refine ⟨fun n hn => by simp [ha1 n hn], by simp [ha2]⟩

lemma M_closed : IsClosed (Msub : Set X) := by
  show IsClosed {v : X | (∀ n : ℤ, n < 0 → v.1 n = 0) ∧ v.1 0 = v.2}
  simp only [Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter (isClosed_iInter fun n => isClosed_iInter fun _ => ?_) ?_
  · exact isClosed_eq ((continuous_eval_const n).comp continuous_fst) continuous_const
  · exact isClosed_eq ((continuous_eval_const 0).comp continuous_fst) continuous_snd

lemma M_inv : ∀ v ∈ Msub, T v ∈ Msub := by
  rintro ⟨x, c⟩ ⟨h1, h2⟩
  refine ⟨fun n hn => ?_, ?_⟩
  · simp [U]; exact h1 _ (by omega)
  · simp [U]; exact h1 _ (by norm_num)

noncomputable def e0 : Y := mk (fun n => if n = 0 then 1 else 0) 1 (fun n => by split_ifs <;> simp)

theorem disproof : ¬ (type_of% @OMA.S_mo_280358.main) := by
  intro h
  have hdisj : Disjoint ({0} : Set ℂ) (spectrum ℂ U) := by
    rw [Set.disjoint_singleton_left]
    exact (spectrum.zero_notMem_iff ℂ).2 U_unit
  have hPP : P * P = P := by ext ⟨x, c⟩ <;> simp
  have hPT : P * T = T * P := by ext ⟨x, c⟩ <;> simp
  have hran : ∀ z ∉ ({0} : Set ℂ), ∀ y ∈ Set.range P, ∃! x, x ∈ Set.range P ∧ T x - z • x = y := by
    rintro z hz _ ⟨⟨a, μ⟩, rfl⟩
    have hz0 : z ≠ 0 := hz
    refine ⟨(0, -μ / z), ⟨⟨(0, -μ / z), by simp⟩, ?_⟩, ?_⟩
    · ext n
      · simp
      · simp; field_simp
    · rintro x ⟨⟨⟨b, ν⟩, rfl⟩, hx⟩
      have := congrArg Prod.snd hx
      simp at this
      have hν : ν = -μ / z := by rw [eq_div_iff hz0]; linear_combination -this
      ext n
      · simp
      · simp [hν]
  have hker : ∀ z ∉ spectrum ℂ U, ∀ y, P y = 0 → ∃! x, P x = 0 ∧ T x - z • x = y := by
    intro z hz y hy
    rw [spectrum.mem_iff, not_not] at hz
    obtain ⟨w, hw⟩ := hz
    set W : Y →L[ℂ] Y := ((w⁻¹ : (Y →L[ℂ] Y)ˣ) : Y →L[ℂ] Y)
    have hW1 : ∀ v, (algebraMap ℂ (Y →L[ℂ] Y) z - U) (W v) = v := fun v => by
      rw [← hw]; show ((w : Y →L[ℂ] Y) * W) v = v; rw [Units.mul_inv]; rfl
    have hinj : ∀ v, (algebraMap ℂ (Y →L[ℂ] Y) z - U) v = 0 → v = 0 := fun v hv => by
      have : W ((w : Y →L[ℂ] Y) v) = v := by
        show (W * (w : Y →L[ℂ] Y)) v = v; rw [Units.inv_mul]; rfl
      rw [hw, hv, map_zero] at this; exact this.symm
    have hy2 : y.2 = 0 := by simpa using congrArg Prod.snd hy
    refine ⟨(-W y.1, 0), ⟨by simp, ?_⟩, ?_⟩
    · have := hW1 y.1
      simp only [ContinuousLinearMap.sub_apply, algY_apply] at this
      ext1
      · show U (-W y.1) - z • (-W y.1) = y.1
        rw [map_neg, smul_neg, sub_neg_eq_add, neg_add_eq_sub]; exact this
      · simp [hy2]
    · rintro ⟨a, b⟩ ⟨hP, hx⟩
      have hb : b = 0 := by simpa using congrArg Prod.snd hP
      subst hb
      have h1 := congrArg Prod.fst hx
      simp at h1
      have := hW1 y.1
      simp only [ContinuousLinearMap.sub_apply, algY_apply] at this
      have hd : (algebraMap ℂ (Y →L[ℂ] Y) z - U) (a + W y.1) = 0 := by
        simp only [map_add, ContinuousLinearMap.sub_apply, algY_apply] at this ⊢
        rw [this, ← h1]; abel
      have := hinj _ hd
      rw [eq_neg_of_add_eq_zero_left this]
  have hmem : ((e0, 1) : X) ∈ Msub := ⟨fun n hn => by simp [e0]; omega, by simp [e0]⟩
  have := h X T {0} (spectrum ℂ U) isCompact_singleton (spectrum.isCompact U) hdisj spec_T P
    hPP hPT hran hker Msub M_closed M_inv _ hmem
  have h0 := this.2
  simp at h0

end MO280358

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280358.main) := MO280358.disproof
