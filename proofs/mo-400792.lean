import OMAStatements.S_mo_400792
import Mathlib

namespace OMA.MO400792

universe u

open Equiv

abbrev S3 := Perm (Fin 3)

/-- The subgroup of `I → S3` of families whose entries all have the same sign. -/
def NN (I : Type u) : Subgroup (I → S3) where
  carrier := {x | ∀ i j, Perm.sign (x i) = Perm.sign (x j)}
  mul_mem' := by
    intro a b ha hb i j
    simp only [Pi.mul_apply, map_mul]
    rw [ha i j, hb i j]
  one_mem' := by intro i j; simp
  inv_mem' := by
    intro a ha i j
    simp only [Pi.inv_apply, map_inv]
    rw [ha i j]

lemma s3a : ∀ σ : S3, Perm.sign σ = 1 → σ * swap 0 1 * σ⁻¹ * (swap 0 1)⁻¹ = σ * σ := by
  decide

lemma s3b : ∀ σ : S3, Perm.sign σ = 1 → (σ * σ) * (σ * σ) = σ := by
  decide

/-- A 3-cycle. -/
def c3 : S3 := swap 0 1 * swap 1 2

lemma sign_c3 : Perm.sign c3 = 1 := by decide

lemma c3_ne : c3 ≠ 1 := by decide

/-- The diagonal embedding of `S3`. -/
def diag (I : Type u) : ULift.{u} S3 →* NN I where
  toFun g := ⟨fun _ => g.down, fun _ _ => rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma diag_inj (I : Type u) [Nonempty I] : Function.Injective (diag I) := by
  intro g h hgh
  obtain ⟨i⟩ := ‹Nonempty I›
  have := congrFun (congrArg Subtype.val hgh) i
  exact ULift.ext _ _ this

lemma closure_top (I : Type u) [Nonempty I] :
    Subgroup.normalClosure (Set.range (diag I)) = ⊤ := by
  set D := Subgroup.normalClosure (Set.range (diag I)) with hD
  have hDn : D.Normal := Subgroup.normalClosure_normal
  set sb : NN I := diag I ⟨swap 0 1⟩ with hsb
  have hs : sb ∈ D := Subgroup.subset_normalClosure ⟨_, rfl⟩
  have step1 : ∀ a : NN I, (∀ i, Perm.sign (a.1 i) = 1) → a ∈ D := by
    intro a ha
    have hc : a * sb * a⁻¹ * sb⁻¹ ∈ D := D.mul_mem (hDn.conj_mem sb hs a) (D.inv_mem hs)
    have hc2 : a * sb * a⁻¹ * sb⁻¹ = a * a := by
      apply Subtype.ext
      funext i
      exact s3a (a.1 i) (ha i)
    rw [hc2] at hc
    have hc3 : (a * a) * (a * a) = a := by
      apply Subtype.ext
      funext i
      exact s3b (a.1 i) (ha i)
    rw [← hc3]
    exact D.mul_mem hc hc
  rw [eq_top_iff]
  intro x _
  obtain ⟨i0⟩ := ‹Nonempty I›
  rcases Int.units_eq_one_or (Perm.sign (x.1 i0)) with h | h
  · exact step1 x (fun i => (x.2 i i0).trans h)
  · have hy : x * sb⁻¹ ∈ D := by
      apply step1
      intro i
      show Perm.sign (x.1 i * (swap (0 : Fin 3) 1)⁻¹) = 1
      rw [map_mul, map_inv, x.2 i i0, h, Perm.sign_swap (by decide)]
      decide
    have : x = x * sb⁻¹ * sb := by group
    rw [this]
    exact D.mul_mem hy hs

lemma sign_single (I : Type u) [DecidableEq I] (k i : I) :
    Perm.sign ((Pi.mulSingle k c3 : I → S3) i) = 1 := by
  by_cases h : i = k
  · subst h; simp [sign_c3]
  · simp [Pi.mulSingle_eq_of_ne h]

end OMA.MO400792

theorem OMA.solution : type_of% @OMA.S_mo_400792.main := by
  open OMA.MO400792 in
  constructor
  · refine ⟨PUnit, inferInstance, 1, ?_⟩
    intro N _ f _ hf
    have hr : Set.range f ⊆ ((⊥ : Subgroup N) : Set N) := by
      rintro _ ⟨x, rfl⟩
      have : x = 1 := Subsingleton.elim _ _
      rw [this, map_one]
      exact Subgroup.one_mem _
    have hle : Subgroup.normalClosure (Set.range f) ≤ ⊥ := Subgroup.normalClosure_le_normal hr
    rw [hf] at hle
    have hsub : Subsingleton N := by
      refine ⟨fun a b => ?_⟩
      have ha : a ∈ (⊥ : Subgroup N) := hle (Subgroup.mem_top a)
      have hb : b ∈ (⊥ : Subgroup N) := hle (Subgroup.mem_top b)
      rw [Subgroup.mem_bot] at ha hb
      rw [ha, hb]
    exact Cardinal.le_one_iff_subsingleton.mpr hsub
  · refine ⟨ULift S3, inferInstance, ?_⟩
    intro κ
    classical
    refine ⟨NN (Option (Quotient.out κ)), inferInstance, diag _, diag_inj _, closure_top _, ?_⟩
    let ι : Quotient.out κ → NN (Option (Quotient.out κ)) := fun j =>
      ⟨Pi.mulSingle (some j) c3, fun i i' => by rw [sign_single, sign_single]⟩
    have hinj : Function.Injective ι := by
      intro j j' h
      by_contra hne
      have h1 := congrFun (congrArg Subtype.val h) (some j)
      have h2 : (some j : Option (Quotient.out κ)) ≠ some j' := by
        intro h3; exact hne (Option.some.inj h3)
      simp only [ι, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne h2] at h1
      exact c3_ne h1
    have := Cardinal.mk_le_of_injective hinj
    rwa [Cardinal.mk_out] at this
