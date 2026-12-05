import OMAStatements.S_mo_98269
import Mathlib

namespace OMA.W239

lemma comm_of_gens {α H : Type*} [Group H] (φ : FreeGroup α →* H)
    (hg : ∀ x y, Commute (φ (FreeGroup.of x)) (φ (FreeGroup.of y))) :
    ∀ a b, Commute (φ a) (φ b) := by
  have h1 : ∀ x b, Commute (φ (FreeGroup.of x)) (φ b) := by
    intro x b
    induction b using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact Commute.one_right _
    | of y => exact hg x y
    | inv_of y ih => rw [map_inv]; exact ih.inv_right
    | mul u v hu hv => rw [map_mul]; exact hu.mul_right hv
  intro a b
  induction a using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact Commute.one_left _
  | of y => exact h1 y b
  | inv_of y ih => rw [map_inv]; exact ih.inv_left
  | mul u v hu hv => rw [map_mul]; exact hu.mul_left hv

lemma comm_sub {α : Type*} [Subsingleton α] (a b : FreeGroup α) : Commute a b := by
  have := comm_of_gens (MonoidHom.id (FreeGroup α)) (fun x y => by
    rw [Subsingleton.elim x y]; exact Commute.refl _) a b
  simpa using this

lemma s3_fact : ∀ g k : Equiv.Perm (Fin 3), g * (k * g * k⁻¹) = (k * g * k⁻¹) * g →
    k * (g * k * g⁻¹) = (g * k * g⁻¹) * k → g * k = k * g := by
  decide

lemma d4_fact : ∀ g h : DihedralGroup 4,
    g * (h * g * h⁻¹) * g⁻¹ * (h * g * h⁻¹)⁻¹ = 1 := by
  decide

lemma d4_nc : DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr 0 ≠
    DihedralGroup.sr 0 * DihedralGroup.r 1 := by
  decide

lemma s3_nc : (Equiv.swap (0 : Fin 3) 1) * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by
  decide

open OMA.S_mo_98269

lemma rel_one_of_sub (n : ℕ) (hn : n ≤ 1) :
    Subgroup.normalClosure (milnorRelators n) = ⊥ := by
  have : Subsingleton (Fin n) := by
    constructor; intro a b; ext; omega
  rw [eq_bot_iff]
  apply Subgroup.normalClosure_le_normal
  rintro r ⟨i, h, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_bot]
  have hc : h * FreeGroup.of i * h⁻¹ = FreeGroup.of i := by
    rw [(comm_sub h (FreeGroup.of i)).eq]; group
  rw [hc]; group

lemma all_comm_s3 (n : ℕ) (ψ : MilnorTrivial n →* Equiv.Perm (Fin 3)) (x y : MilnorTrivial n) :
    Commute (ψ x) (ψ y) := by
  let φ : FreeGroup (Fin n) →* Equiv.Perm (Fin 3) :=
    ψ.comp (QuotientGroup.mk' (Subgroup.normalClosure (milnorRelators n)))
  have hrel : ∀ (i : Fin n) (h : FreeGroup (Fin n)),
      φ (FreeGroup.of i) * (φ h * φ (FreeGroup.of i) * (φ h)⁻¹) =
        (φ h * φ (FreeGroup.of i) * (φ h)⁻¹) * φ (FreeGroup.of i) := by
    intro i h
    have hm : FreeGroup.of i * (h * FreeGroup.of i * h⁻¹) * (FreeGroup.of i)⁻¹ *
        (h * FreeGroup.of i * h⁻¹)⁻¹ ∈ Subgroup.normalClosure (milnorRelators n) :=
      Subgroup.subset_normalClosure ⟨i, h, rfl⟩
    have h1 : φ (FreeGroup.of i * (h * FreeGroup.of i * h⁻¹) * (FreeGroup.of i)⁻¹ *
        (h * FreeGroup.of i * h⁻¹)⁻¹) = 1 := by
      change ψ (QuotientGroup.mk' _ _) = 1
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr hm, map_one]
    simp only [map_mul, map_inv] at h1
    rw [← mul_inv_eq_one, ← mul_assoc, mul_inv_rev, ← mul_assoc]
    rw [← h1]; group
  have hg : ∀ a b, Commute (φ (FreeGroup.of a)) (φ (FreeGroup.of b)) := fun a b =>
    s3_fact _ _ (hrel a (FreeGroup.of b)) (hrel b (FreeGroup.of a))
  obtain ⟨x', rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.normalClosure (milnorRelators n)) x
  obtain ⟨y', rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.normalClosure (milnorRelators n)) y
  exact comm_of_gens φ hg x' y'

end OMA.W239

theorem OMA.solution : type_of% @OMA.S_mo_98269.main := by
  refine ⟨fun n => inferInstance, fun n => ⟨fun hfree => ?_, fun hn => ?_⟩⟩
  · by_contra hn
    push Not at hn
    classical
    by_cases hs : Subsingleton (IsFreeGroup.Generators (OMA.S_mo_98269.MilnorTrivial n))
    · -- the group would be commutative
      have hcomm : ∀ a b : OMA.S_mo_98269.MilnorTrivial n, a * b = b * a := by
        intro a b
        have := (OMA.W239.comm_sub (IsFreeGroup.toFreeGroup _ a) (IsFreeGroup.toFreeGroup _ b)).eq
        rw [← map_mul, ← map_mul] at this
        exact (IsFreeGroup.toFreeGroup _).injective this
      let χ0 : FreeGroup (Fin n) →* DihedralGroup 4 := FreeGroup.lift (fun i =>
        if i.val = 0 then DihedralGroup.r 1 else if i.val = 1 then DihedralGroup.sr 0 else 1)
      have hle : Subgroup.normalClosure (OMA.S_mo_98269.milnorRelators n) ≤ χ0.ker := by
        apply Subgroup.normalClosure_le_normal
        rintro r ⟨i, h, rfl⟩
        rw [SetLike.mem_coe, MonoidHom.mem_ker]
        simp only [map_mul, map_inv]
        exact OMA.W239.d4_fact _ _
      let χ := QuotientGroup.lift _ χ0 hle
      have e := congrArg χ (hcomm (QuotientGroup.mk (FreeGroup.of ⟨0, by omega⟩))
        (QuotientGroup.mk (FreeGroup.of ⟨1, by omega⟩)))
      simp only [map_mul, χ, QuotientGroup.lift_mk, χ0, FreeGroup.lift_apply_of] at e
      exact OMA.W239.d4_nc (by simpa using e)
    · rw [not_subsingleton_iff_nontrivial] at hs
      obtain ⟨x1, x2, hne⟩ := exists_pair_ne (IsFreeGroup.Generators (OMA.S_mo_98269.MilnorTrivial n))
      let ψ : OMA.S_mo_98269.MilnorTrivial n →* Equiv.Perm (Fin 3) := IsFreeGroup.lift (fun x =>
        if x = x1 then Equiv.swap 0 1 else if x = x2 then Equiv.swap 1 2 else 1)
      have := (OMA.W239.all_comm_s3 n ψ (IsFreeGroup.of x1) (IsFreeGroup.of x2)).eq
      simp only [ψ, IsFreeGroup.lift_of, if_neg hne.symm] at this
      exact OMA.W239.s3_nc this
  · exact IsFreeGroup.ofMulEquiv ((QuotientGroup.quotientMulEquivOfEq
      (OMA.W239.rel_one_of_sub n hn)).trans QuotientGroup.quotientBot).symm
