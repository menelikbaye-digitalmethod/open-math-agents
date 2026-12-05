import OMAStatements.S_mo_409257
import Mathlib
open OMA.S_mo_409257
private theorem support {S : Sig} {n} {P : Rel n} (h : Def S P) : ∃ F : Finset ℚ, ∀ g ∈ Aut S, (∀ a ∈ F, g a = a) → ∀ x, P x ↔ P (g ∘ x) := by
  classical
  induction h with
  | eqv i j => exact ⟨∅, fun g _ _ x => g.injective.eq_iff.symm⟩
  | par i a =>
    refine ⟨{a}, fun g _ h x => ?_⟩
    change x i = a ↔ g (x i) = a
    constructor
    · intro hx
      rw [hx, h a (by simp)]
    · intro hx
      exact g.injective (hx.trans (h a (by simp)).symm)
  | atom i => exact ⟨∅, fun g hg _ => hg i⟩
  | sub _ f ih => obtain ⟨F,hF⟩ := ih; exact ⟨F, fun g hg h x => hF g hg h (x ∘ f)⟩
  | conj _ _ ih ik =>
    obtain ⟨F,hF⟩ := ih; obtain ⟨K,hK⟩ := ik
    exact ⟨F ∪ K, fun g hg h x => and_congr (hF g hg (fun a ha => h a (Finset.mem_union_left _ ha)) x) (hK g hg (fun a ha => h a (Finset.mem_union_right _ ha)) x)⟩
  | neg _ ih => obtain ⟨F,hF⟩ := ih; exact ⟨F, fun g hg h x => not_congr (hF g hg h x)⟩
  | ex _ ih =>
    obtain ⟨F,hF⟩ := ih
    refine ⟨F, fun g hg h x => ?_⟩
    have e (a : ℚ) : g ∘ Fin.cons a x = Fin.cons (g a) (g ∘ x) := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    constructor
    · rintro ⟨a,ha⟩; exact ⟨g a, e a ▸ (hF g hg h _).mp ha⟩
    · rintro ⟨b,hb⟩; obtain ⟨a,rfl⟩ := g.surjective b; exact ⟨a,(hF g hg h _).mpr (e a ▸ hb)⟩
theorem OMA.solution : type_of% @OMA.S_mo_409257.main := by
  classical
  rintro G ⟨S,rfl,he⟩
  let i : Fin fieldSig.k := ⟨0, by decide⟩
  obtain ⟨F,hF⟩ := support ((he 3 (fieldSig.r i)).mpr (Def.atom i))
  refine ⟨insert 1 F, fun g hg h => ?_⟩
  have add (a b : ℚ) : g (a+b) = g a + g b := by
    have hh := (hF g hg (fun x hx => h x (Finset.mem_insert_of_mem hx)) ![a,b,a+b])
    have hz : fieldSig.r i ![a,b,a+b] := by simp [fieldSig, i]
    symm
    simpa [fieldSig, i, Function.comp_apply] using hh.mp hz
  have hz : g 0 = 0 := by have t := add 0 0; simp at t; exact t
  let hom : ℚ →+ ℚ := { toFun := g, map_zero' := hz, map_add' := add }
  have hone : hom 1 = 1 := h 1 (Finset.mem_insert_self 1 F)
  ext x
  change hom x = x
  simpa only [hone, Rat.smul_def, Rat.cast_id, mul_one] using map_rat_smul hom x (1 : ℚ)
