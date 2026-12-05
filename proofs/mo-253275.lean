import OMAStatements.S_mo_253275
import Mathlib

namespace OMA.S_mo_253275

open LinearMap

private theorem common_generator {A : Type} [AddCommGroup A] [Module.IsTorsionFree ℤ A]
    (hA : Module.rank ℤ A = 1) (x y : A) :
    ∃ (z : A) (a b : ℤ), a • z = x ∧ b • z = y := by
  classical
  let S := Submodule.span ℤ ({x, y} : Set A)
  have hs : S.FG := ⟨{x, y}, by simp [S]⟩
  let : Module.Finite ℤ S := Module.Finite.iff_fg.mpr hs
  have hS : Module.rank ℤ S ≤ 1 := (Submodule.rank_le S).trans hA.le
  obtain ⟨z, hz⟩ := rank_le_one_iff.mp hS
  have hx : x ∈ S := Submodule.subset_span (by simp)
  have hy : y ∈ S := Submodule.subset_span (by simp)
  obtain ⟨a, ha⟩ := hz ⟨x, hx⟩
  obtain ⟨b, hb⟩ := hz ⟨y, hy⟩
  exact ⟨z, a, b, congrArg Subtype.val ha, congrArg Subtype.val hb⟩

private theorem rank_one_relation {A : Type} [AddCommGroup A] [Module.IsTorsionFree ℤ A]
    (hA : Module.rank ℤ A = 1) {x : A} (hx : x ≠ 0) (y : A) :
    ∃ (a b : ℤ), a ≠ 0 ∧ a • y = b • x := by
  obtain ⟨z, a, b, ha, hb⟩ := common_generator hA x y
  have han : a ≠ 0 := by
    intro e
    exact hx (by simpa [e] using ha.symm)
  exact ⟨a, b, han, by rw [← ha, ← hb, smul_smul, smul_smul, mul_comm a b]⟩

private theorem rank_one_injective {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module.IsTorsionFree ℤ A] [Module.IsTorsionFree ℤ B] (hA : Module.rank ℤ A = 1)
    {f : A →ₗ[ℤ] B} (hf : f ≠ 0) : Function.Injective f := by
  have h : ∃ x, f x ≠ 0 := by
    by_contra! h
    apply hf
    ext x
    exact h x
  obtain ⟨x, hx⟩ := h
  have hx' : x ≠ 0 := by
    intro h
    exact hx (by simp [h])
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨a, b, ha, hab⟩ := rank_one_relation hA hx' y
  have hb : b = 0 := by
    have h := congrArg f hab
    rw [map_smul, map_smul, LinearMap.mem_ker.mp hy, smul_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_right hx
  rw [hb, zero_smul] at hab
  exact (smul_eq_zero.mp hab).resolve_left ha

private theorem endomorphism_multiple {A : Type} [AddCommGroup A] [Module.IsTorsionFree ℤ A]
    (hA : Module.rank ℤ A = 1) {f : A →ₗ[ℤ] A} (hf : f ≠ 0) :
    ∃ (a b : ℤ), b ≠ 0 ∧ ∀ y, a • f y = b • y := by
  have h : ∃ x, f x ≠ 0 := by
    by_contra! h
    apply hf
    ext x
    exact h x
  obtain ⟨x, hx⟩ := h
  have hx' : x ≠ 0 := by
    intro e
    exact hx (by simp [e])
  obtain ⟨a, b, ha, hab⟩ := rank_one_relation hA hx' (f x)
  have hb : b ≠ 0 := by
    intro e
    rw [e, zero_smul] at hab
    exact hx ((smul_eq_zero.mp hab).resolve_left ha)
  refine ⟨a, b, hb, fun y => ?_⟩
  obtain ⟨c, d, hc, hcd⟩ := rank_one_relation hA hx' y
  have hcf : c • f y = d • f x := by
    simpa only [map_smul] using congrArg f hcd
  apply smul_right_injective A hc
  calc
    c • (a • f y) = a • (c • f y) := by rw [smul_smul, smul_smul, mul_comm c a]
    _ = d • (a • f x) := by rw [hcf, smul_smul, smul_smul, mul_comm a d]
    _ = b • (c • y) := by rw [hab, smul_smul, mul_comm d b, ← smul_smul, ← hcd]
    _ = c • (b • y) := by rw [smul_smul, smul_smul, mul_comm b c]

private theorem range_of_quotient_exponent {A : Type} [AddCommGroup A]
    [Module.IsTorsionFree ℤ A] (hA : Module.rank ℤ A = 1) (H : Submodule ℤ A)
    {n : ℕ} (hn : 0 < n) (hH : ∀ x : A, n • x ∈ H) :
    ∃ d : ℕ, 0 < d ∧ ∀ x : A, x ∈ H ↔ ∃ a : A, d • a = x := by
  let q := H.mkQ
  let orders := Set.range (fun a : A => addOrderOf (q a))
  have hqzero (x : A) : q x = 0 ↔ x ∈ H := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  have hdvd (x : A) : addOrderOf (q x) ∣ n := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [← map_nsmul]
    exact (hqzero _).mpr (hH x)
  have hpos (x : A) : 0 < addOrderOf (q x) := Nat.pos_of_dvd_of_pos (hdvd x) hn
  have hbdd : BddAbove orders := ⟨n, by rintro _ ⟨x, rfl⟩; exact Nat.le_of_dvd hn (hdvd x)⟩
  let d := sSup orders
  obtain ⟨w, hw⟩ : d ∈ orders := Nat.sSup_mem ⟨_, Set.mem_range_self 0⟩ hbdd
  change addOrderOf (q w) = d at hw
  have hle (x : A) : addOrderOf (q x) ≤ d := le_csSup hbdd (Set.mem_range_self x)
  have hgen (x : A) : ∃ (z : A) (b : ℤ), b • z = x ∧ d = addOrderOf (q z) := by
    obtain ⟨z, a, b, ha, hb⟩ := common_generator hA w x
    refine ⟨z, b, hb, le_antisymm ?_ (hle z)⟩
    apply Nat.le_of_dvd (hpos z)
    rw [← hw, ← ha, map_zsmul]
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [← natCast_zsmul, smul_smul, mul_comm, ← smul_smul, natCast_zsmul,
      addOrderOf_nsmul_eq_zero, smul_zero]
  refine ⟨d, hw ▸ hpos w, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨z, b, hb, hd⟩ := hgen x
    have hbzero : b • q z = 0 := by rw [← map_zsmul, hb]; exact (hqzero _).mpr hx
    have hdiv : (d : ℤ) ∣ b := by
      rw [hd]
      exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hbzero
    obtain ⟨k, hk⟩ := hdiv
    refine ⟨k • z, ?_⟩
    rw [← natCast_zsmul, smul_smul, ← hk, hb]
  · rintro ⟨y, rfl⟩
    apply (hqzero _).mp
    obtain ⟨z, b, hb, hd⟩ := hgen y
    rw [map_nsmul, ← hb, map_zsmul, ← natCast_zsmul, smul_smul, mul_comm,
      ← smul_smul, natCast_zsmul, hd, addOrderOf_nsmul_eq_zero, smul_zero]

private theorem scaled_equiv_of_two_maps {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module.IsTorsionFree ℤ A] [Module.IsTorsionFree ℤ B]
    (hA : Module.rank ℤ A = 1) (hB : Module.rank ℤ B = 1)
    {f : A →ₗ[ℤ] B} {g : B →ₗ[ℤ] A} (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ (d : ℕ) (e : B ≃ₗ[ℤ] A), 0 < d ∧ ∀ y, g y = d • e y := by
  have hgi := rank_one_injective hB hg
  have hgf : g.comp f ≠ 0 := by
    intro h
    apply hf
    ext x
    apply hgi
    simpa using LinearMap.congr_fun h x
  obtain ⟨a, b, hb, hcomp⟩ := endomorphism_multiple hA hgf
  have hr (x : A) : b • x ∈ g.range := ⟨a • f x, by simpa [map_smul] using hcomp x⟩
  have habs (x : A) : b.natAbs • x ∈ g.range := by
    rw [← natCast_zsmul]
    rcases Int.natAbs_eq b with h | h
    · simpa only [← h] using hr x
    · have h' : (b.natAbs : ℤ) = -b := by omega
      rw [h', neg_smul]
      exact g.range.neg_mem (hr x)
  obtain ⟨d, hd, he⟩ := range_of_quotient_exponent hA g.range (Int.natAbs_pos.mpr hb) habs
  let dm : A →ₗ[ℤ] A := (d : ℤ) • LinearMap.id
  have hdmi : Function.Injective dm := by
    change Function.Injective (fun x : A => (d : ℤ) • x)
    apply smul_right_injective A
    exact_mod_cast hd.ne'
  have hR : g.range = dm.range := by
    ext x
    simpa only [LinearMap.mem_range, dm, LinearMap.smul_apply, LinearMap.id_apply, natCast_zsmul]
      using he x
  let e := (LinearEquiv.ofInjective g hgi).trans
    ((LinearEquiv.ofEq _ _ hR).trans (LinearEquiv.ofInjective dm hdmi).symm)
  refine ⟨d, e, hd, fun y => ?_⟩
  have h' : dm (e y) = g y := by
    simp [e]
  rw [← h']
  simp [dm]

private theorem small_retract {C D : Type} [AddCommGroup C] [AddCommGroup D]
    (hC : 1 < Module.rank ℤ C) (hD : Module.rank ℤ D = 1)
    (i : D →ₗ[ℤ] C) (r : C →ₗ[ℤ] D) (hr : Function.LeftInverse r i) :
    ¬ Indecomposable C := by
  intro hi
  let p := i.comp r
  have hp : IsIdempotentElem p := by
    ext x
    change i (r (i (r x))) = i (r x)
    rw [hr]
  have hre : p.range = i.range := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨r y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨i y, by simp [p, hr y]⟩
  have hpr : Module.rank ℤ p.range = 1 := by
    rw [hre, rank_range_of_injective i hr.injective, hD]
  rcases hi p.range p.ker hp.isCompl with hs | ht
  · rw [hs, rank_bot] at hpr
    exact zero_ne_one hpr
  · have hj := LinearMap.ker_eq_bot.mp ht
    have hj' : Function.Injective p.rangeRestrict := fun x y h =>
      hj (congrArg Subtype.val h)
    exact hC.not_ge ((LinearMap.rank_le_of_injective p.rangeRestrict hj').trans hpr.le)

private theorem split_second {G A C D : Type}
    [AddCommGroup G] [AddCommGroup A] [AddCommGroup C] [AddCommGroup D]
    (hC : 1 < Module.rank ℤ C) (hD : Module.rank ℤ D = 1)
    (e : G ≃ₗ[ℤ] A × C) (i : D →ₗ[ℤ] G) (r : G →ₗ[ℤ] D)
    (hr : Function.LeftInverse r i)
    (hz : ∀ x : D, r (e.symm ((e (i x)).1, 0)) = 0) :
    ¬ Indecomposable C := by
  let ic := (LinearMap.snd ℤ A C).comp (e.toLinearMap.comp i)
  let rc := r.comp (e.symm.toLinearMap.comp (LinearMap.inr ℤ A C))
  apply small_retract hC hD ic rc
  intro x
  change r (e.symm (0, (e (i x)).2)) = x
  have h : ((e (i x)).1, (0 : C)) + ((0 : A), (e (i x)).2) = e (i x) := by simp
  have he := congrArg (fun y => r (e.symm y)) h
  simpa only [map_add, hz, e.symm_apply_apply, hr x, zero_add] using he

end OMA.S_mo_253275

open OMA.S_mo_253275 LinearMap

theorem OMA.solution : type_of% @OMA.S_mo_253275.main := by
  intro B₁ B₂ B₃ A C _ _ _ _ _ _ _ _ _ _ h₁ h₂ _ hA hC _ _ _ _ hindecomp ⟨e⟩
  let G := (B₁ × B₂) × B₃
  let i₁ : B₁ →ₗ[ℤ] G :=
    (LinearMap.inl ℤ (B₁ × B₂) B₃).comp (LinearMap.inl ℤ B₁ B₂)
  let i₂ : B₂ →ₗ[ℤ] G :=
    (LinearMap.inl ℤ (B₁ × B₂) B₃).comp (LinearMap.inr ℤ B₁ B₂)
  let r₁ : G →ₗ[ℤ] B₁ := (LinearMap.fst ℤ B₁ B₂).comp (LinearMap.fst ℤ (B₁ × B₂) B₃)
  let r₂ : G →ₗ[ℤ] B₂ := (LinearMap.snd ℤ B₁ B₂).comp (LinearMap.fst ℤ (B₁ × B₂) B₃)
  let f₁ := r₁.comp (e.symm.toLinearMap.comp (LinearMap.inl ℤ A C))
  let f₂ := r₂.comp (e.symm.toLinearMap.comp (LinearMap.inl ℤ A C))
  let g₁ := (LinearMap.fst ℤ A C).comp (e.toLinearMap.comp i₁)
  let g₂ := (LinearMap.fst ℤ A C).comp (e.toLinearMap.comp i₂)
  have hl : 1 < Module.rank ℤ C := hC.symm ▸ (by norm_num : (1 : Cardinal) < 3)
  by_cases hf₁ : f₁ = 0
  · apply split_second hl h₁ e i₁ r₁ (fun _ => rfl) _ hindecomp
    intro x
    exact LinearMap.congr_fun hf₁ (e (i₁ x)).1
  by_cases hf₂ : f₂ = 0
  · apply split_second hl h₂ e i₂ r₂ (fun _ => rfl) _ hindecomp
    intro x
    exact LinearMap.congr_fun hf₂ (e (i₂ x)).1
  by_cases hg₁ : g₁ = 0
  · apply split_second hl h₁ e i₁ r₁ (fun _ => rfl) _ hindecomp
    intro x
    have hx : (e (i₁ x)).1 = 0 := LinearMap.congr_fun hg₁ x
    rw [hx]
    change r₁ (e.symm 0) = 0
    simp
  by_cases hg₂ : g₂ = 0
  · apply split_second hl h₂ e i₂ r₂ (fun _ => rfl) _ hindecomp
    intro x
    have hx : (e (i₂ x)).1 = 0 := LinearMap.congr_fun hg₂ x
    rw [hx]
    change r₂ (e.symm 0) = 0
    simp
  obtain ⟨m, u, hm, hu⟩ := scaled_equiv_of_two_maps hA h₁ hf₁ hg₁
  obtain ⟨n, v, hn, hv⟩ := scaled_equiv_of_two_maps hA h₂ hf₂ hg₂
  have hgcd : 0 < Int.gcd (m : ℤ) (n : ℤ) := by
    simpa using Nat.gcd_pos_of_pos_left n hm
  obtain ⟨a, b, hab, ha, hb⟩ := Int.exists_gcd_one hgcd
  let s := Int.gcdB a b
  let t := Int.gcdA a b
  have hbez : s * b - t * (-a) = 1 := by
    have hh := Int.gcd_eq_gcd_ab a b
    rw [hab] at hh
    dsimp [s, t]
    norm_num at hh
    linear_combination -hh
  have hrel : (m : ℤ) * b + (n : ℤ) * (-a) = 0 := by
    linear_combination b * ha - a * hb
  let i : A →ₗ[ℤ] G := i₁.comp (b • u.symm.toLinearMap) + i₂.comp ((-a) • v.symm.toLinearMap)
  let r : G →ₗ[ℤ] A := s • (u.toLinearMap.comp r₁) - t • (v.toLinearMap.comp r₂)
  have hix (x : A) : i x = ((u.symm (b • x), v.symm ((-a) • x)), 0) := by
    change ((b • u.symm x, (0 : B₂)), (0 : B₃)) + ((0, (-a) • v.symm x), 0) = _
    simp [map_smul]
  have hleft : Function.LeftInverse r i := by
    intro x
    rw [hix]
    change s • u (u.symm (b • x)) - t • v (v.symm ((-a) • x)) = x
    rw [u.apply_symm_apply, v.apply_symm_apply, smul_smul, smul_smul, ← sub_smul, hbez, one_smul]
  have hzero (x : A) : (e (i x)).1 = 0 := by
    have he : (e (i x)).1 = g₁ (u.symm (b • x)) + g₂ (v.symm ((-a) • x)) := by
      rw [hix]
      have hxy : ((u.symm (b • x), v.symm ((-a) • x)), (0 : B₃)) =
          i₁ (u.symm (b • x)) + i₂ (v.symm ((-a) • x)) := by
        change _ = ((u.symm (b • x), (0 : B₂)), (0 : B₃)) +
          ((0, v.symm ((-a) • x)), 0)
        simp only [Prod.mk_add_mk, add_zero, zero_add]
      rw [hxy, map_add]
      rfl
    rw [he, hu, hv, u.apply_symm_apply, v.apply_symm_apply, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, hrel, zero_smul]
  apply split_second hl hA e i r hleft _ hindecomp
  intro x
  rw [hzero x]
  change r (e.symm 0) = 0
  simp
