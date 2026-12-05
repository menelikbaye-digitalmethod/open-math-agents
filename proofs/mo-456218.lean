import OMAStatements.S_mo_456218
import Mathlib

open Cardinal
open OMA.S_mo_456218

theorem OMA.solution : type_of% @OMA.S_mo_456218.main := by
  classical
  intro I M _ _ _ U A hA hfin
  let Q := Quotient (ultrapowerSetoid (M := M) U)
  let q : (I → M) → Q := Quotient.mk _
  change Cardinal.mk Q = _
  let J (i : I) := {j : I // i ∈ A j}
  letI (i : I) : Fintype (J i) := (hfin i).fintype
  let code (i : I) (b : J i → Bool) : M :=
    Infinite.natEmbedding M ((Fintype.equivFin (J i → Bool)) b).val
  have hcode (i : I) : Function.Injective (code i) := by
    intro b c h
    apply (Fintype.equivFin (J i → Bool)).injective
    apply Fin.ext
    exact (Infinite.natEmbedding M).injective h
  let encode (S : Set I) (i : I) : M := code i (fun j => if j.val ∈ S then true else false)
  have hencode : Function.Injective (fun S : Set I => q (encode S)) := by
    intro S T h
    have he : ∀ᶠ i in (U : Filter I), encode S i = encode T i := Quotient.exact h
    ext j
    have hn : ∃ i, encode S i = encode T i ∧ i ∈ A j :=
      (he.and (hA j)).exists
    obtain ⟨i, hi, hj⟩ := hn
    have hh := congrFun (hcode i hi) (⟨j, hj⟩ : J i)
    change (if j ∈ S then true else false) = (if j ∈ T then true else false) at hh
    by_cases hs : j ∈ S <;> by_cases ht : j ∈ T <;> simp_all
  have hlow : Cardinal.mk (Set I) ≤ Cardinal.mk Q :=
    Cardinal.mk_le_of_injective hencode
  have hpow : 2 ^ Cardinal.mk I ≤ Cardinal.mk Q := by
    rw [← Cardinal.mk_set]
    exact hlow
  apply le_antisymm _ hpow
  have hq : Function.Surjective q := by
    intro x
    induction x using Quotient.inductionOn with
    | _ f => exact ⟨f, rfl⟩
  have hm : Cardinal.mk M ≤ 2 ^ Cardinal.mk I := by
    have hcount : Cardinal.mk M ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    have hsing : Cardinal.mk I ≤ Cardinal.mk (Set I) :=
      Cardinal.mk_le_of_injective (f := fun i : I => ({i} : Set I)) Set.singleton_injective
    rw [Cardinal.mk_set] at hsing
    exact hcount.trans ((Cardinal.aleph0_le_mk I).trans hsing)
  calc
    Cardinal.mk Q ≤ Cardinal.mk (I → M) := Cardinal.mk_le_of_surjective hq
    _ = Cardinal.mk M ^ Cardinal.mk I := (Cardinal.power_def M I).symm
    _ ≤ (2 ^ Cardinal.mk I) ^ Cardinal.mk I := Cardinal.power_le_power_right hm
    _ = 2 ^ Cardinal.mk I := by
      rw [← Cardinal.power_mul, Cardinal.mul_eq_max (Cardinal.aleph0_le_mk I)
        (Cardinal.aleph0_le_mk I), max_self]
