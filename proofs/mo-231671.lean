import OMAStatements.S_mo_231671
import Mathlib

/-!
MO 231671: a unique k-optimal tour has globally minimum length.

AI-assisted (Claude). Credit @timlantin.

Proof: the set of tours is a nonempty finite set, so some tour has minimum length. That tour
is k-optimal for every k, so uniqueness forces any k-optimal tour to equal it.
-/

namespace OMA.P231671

open OMA.S_mo_231671 in
theorem tours_nonempty (n : ℕ) : (tours n).Nonempty := by
  unfold tours
  exact Finset.image_nonempty.mpr Finset.univ_nonempty

open OMA.S_mo_231671 in
theorem exists_global_min {n : ℕ} (points : Fin n ↪ Point) (k : ℕ) :
    ∃ m, locallyOptimal points k m ∧
      ∀ other ∈ tours n, tourLength points m ≤ tourLength points other := by
  obtain ⟨m, hm, hmin⟩ :=
    Finset.exists_min_image (tours n) (tourLength points) (tours_nonempty n)
  refine ⟨m, ?_, hmin⟩
  unfold locallyOptimal
  exact ⟨hm, fun o ho _ => hmin o ho⟩

end OMA.P231671

theorem OMA.solution : type_of% @OMA.S_mo_231671.main := by
  intro n points k hu tour ht other ho
  obtain ⟨m, hml, hmin⟩ := OMA.P231671.exists_global_min points k
  have h : tour = m := hu.unique ht hml
  rw [h]
  exact hmin other ho
