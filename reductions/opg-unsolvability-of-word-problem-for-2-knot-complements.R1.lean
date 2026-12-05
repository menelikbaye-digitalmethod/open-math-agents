import OMAStatements.S_opg_unsolvability_of_word_problem_for_2_knot_complements
import Mathlib

/-!
A rooted tree with m edges presents a ribbon 2-knot group. We first ask for
one such presentation in which identity of words encodes halting, then ask
for the independent realization of connected Wirtinger trees in four-space.
The construction of the hard labelled tree remains open.

Harlander and Rosebrock, Ribbon 2-knot groups of Coxeter type, section 2,
give the relators and the ribbon realization (arXiv:2103.01987).
-/

-- Credit: @perturbedmuffin
namespace OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1

open OMA.S_opg_unsolvability_of_word_problem_for_2_knot_complements

def H1 : Prop :=
  ∃ (m : ℕ) (p : Fin m → Fin (m+1)) (w : Fin m → FreeGroup (Fin (m+1))),
    (∀ i, p i ≤ i.castSucc) ∧
    let R := Set.range (fun i : Fin m ↦
      FreeGroup.of (p i) * w i * (w i * FreeGroup.of i.succ)⁻¹)
    ∃ f : Nat.Partrec.Code → List (Fin (m+1) × Bool), Computable f ∧
      ∀ c, (Nat.Partrec.Code.eval c 0).Dom ↔ PresentedGroup.mk R (FreeGroup.mk (f c)) = 1

def H2 : Prop :=
  ∀ (m : ℕ) (p q : Fin m → Fin (m+1)) (w : Fin m → FreeGroup (Fin (m+1))),
    (∀ v, Relation.EqvGen (fun x y ↦ ∃ i, p i = x ∧ q i = y) 0 v) →
    let R := Set.range (fun i : Fin m ↦
      FreeGroup.of (p i) * w i * (w i * FreeGroup.of (q i))⁻¹)
    ∃ (e : S2 → E4) (x : ↥(Set.range e)ᶜ), IsSmoothEmbedding e ∧
      ∃ h : PresentedGroup R →* FundamentalGroup (↥(Set.range e)ᶜ) x, Function.Injective h

lemma rooted_tree_connected {m : ℕ} (p : Fin m → Fin (m+1))
    (hp : ∀ i, p i ≤ i.castSucc) (v : Fin (m+1)) :
    Relation.EqvGen (fun x y ↦ ∃ i : Fin m, p i = x ∧ i.succ = y) 0 v := by
  induction v using Fin.strong_induction_on with
  | h v ih =>
    cases v using Fin.cases with
    | zero => exact .refl _
    | succ i =>
      exact .trans 0 (p i) i.succ (ih (p i) (lt_of_le_of_lt (hp i) Fin.castSucc_lt_succ))
        (.rel _ _ ⟨i, rfl, rfl⟩)

lemma word_test_of_embedding {H G : Type*} [Group H] [Group G] (i : H →* G)
    (hi : Function.Injective i) (hG : SolvableWordProblem G) {k : ℕ} (t : Fin k → H) :
    ComputablePred (fun w : List (Fin k × Bool) ↦ FreeGroup.lift t (FreeGroup.mk w) = 1) := by
  classical
  obtain ⟨l, g, hg, hword⟩ := hG
  have hx (a : Fin k × Bool) : ∃ u : List (Fin l × Bool),
      FreeGroup.lift g (FreeGroup.mk u) = i (FreeGroup.lift t (FreeGroup.mk [a])) := by
    obtain ⟨h, hh⟩ := hg (i (FreeGroup.lift t (FreeGroup.mk [a])))
    exact ⟨h.toWord, by rwa [FreeGroup.mk_toWord]⟩
  choose sub hsub using hx
  have hc : Primrec (fun w : List (Fin k × Bool) ↦ w.flatMap sub) :=
    Primrec.list_flatMap Primrec.id ((Primrec.dom_finite sub).comp₂ Primrec₂.right)
  have hsound (w : List (Fin k × Bool)) : FreeGroup.lift g (FreeGroup.mk (w.flatMap sub)) =
      i (FreeGroup.lift t (FreeGroup.mk w)) := by
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [List.flatMap_cons, ← FreeGroup.mul_mk, map_mul, hsub, ih, ← map_mul, ← map_mul,
        FreeGroup.mul_mk]
      rfl
  have htest : ComputablePred (fun w : List (Fin k × Bool) ↦
      FreeGroup.lift g (FreeGroup.mk (w.flatMap sub)) = 1) :=
    (hword.decide.comp hc.to_comp).computablePred
  apply htest.of_eq
  intro w
  rw [hsound, ← i.map_one]
  exact hi.eq_iff

theorem main : H1 → H2 → type_of% @OMA.S_opg_unsolvability_of_word_problem_for_2_knot_complements.main := by
  rintro ⟨m, p, w, hp, f, hf, hcode⟩ hr
  let R := Set.range (fun i : Fin m ↦
    FreeGroup.of (p i) * w i * (w i * FreeGroup.of i.succ)⁻¹)
  obtain ⟨e, x, he, h, hi⟩ := hr m p Fin.succ w (rooted_tree_connected p hp)
  refine ⟨e, x, he, fun hsol ↦ ?_⟩
  have htest := word_test_of_embedding h hi hsol (PresentedGroup.of (rels := R))
  have hproj : FreeGroup.lift (PresentedGroup.of (rels := R)) = PresentedGroup.mk R := by
    apply FreeGroup.ext_hom
    intro i
    simp [PresentedGroup.of]
  rw [hproj] at htest
  classical
  apply ComputablePred.halting_problem 0
  exact (htest.decide.comp hf).computablePred.of_eq (fun c ↦ (hcode c).symm)

end OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1
