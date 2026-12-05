import OMAStatements.S_mo_281390
import Mathlib

namespace W254C
open OMA.S_mo_281390

lemma ce_refl {n : ℕ} (S : Finset (Permutation n)) : CayleyEquivalent S S :=
  ⟨1, fun _ _ => Iff.rfl⟩

lemma ce_symm {n : ℕ} {S T : Finset (Permutation n)} (h : CayleyEquivalent S T) :
    CayleyEquivalent T S := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun x y => ?_⟩
  have := he (e.symm x) (e.symm y)
  simp only [Equiv.apply_symm_apply] at this
  exact this.symm

lemma ce_trans {n : ℕ} {S T U : Finset (Permutation n)} (h1 : CayleyEquivalent S T)
    (h2 : CayleyEquivalent T U) : CayleyEquivalent S U := by
  obtain ⟨e, he⟩ := h1
  obtain ⟨f, hf⟩ := h2
  exact ⟨f * e, fun x y => (he x y).trans (hf (e x) (e y))⟩

lemma keep_sub {n : ℕ} : ∀ l : List (Finset (Permutation n)), ∀ T ∈ keepRepresentatives l, T ∈ l
  | [] => by simp [keepRepresentatives]
  | S :: rest => by
    intro T hT
    have ih := keep_sub rest
    simp only [keepRepresentatives] at hT
    split_ifs at hT with h
    · exact List.mem_cons_of_mem _ (ih T hT)
    · rcases List.mem_cons.1 hT with rfl | hT
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih T hT)

lemma keep_pw {n : ℕ} : ∀ l : List (Finset (Permutation n)),
    (keepRepresentatives l).Pairwise (fun A B => ¬ CayleyEquivalent A B)
  | [] => by simp [keepRepresentatives]
  | S :: rest => by
    have ih := keep_pw rest
    simp only [keepRepresentatives]
    split_ifs with h
    · exact ih
    · refine List.Pairwise.cons (fun T hT hST => h ?_) ih
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨T, hT, hST⟩

lemma keep_cover {n : ℕ} : ∀ l : List (Finset (Permutation n)),
    ∀ S ∈ l, ∃ T ∈ keepRepresentatives l, CayleyEquivalent S T
  | [] => by simp
  | S :: rest => by
    intro U hU
    have ih := keep_cover rest
    simp only [keepRepresentatives]
    rcases List.mem_cons.1 hU with rfl | hU
    · split_ifs with h
      · simp only [List.any_eq_true, decide_eq_true_eq] at h
        exact h
      · exact ⟨U, List.mem_cons_self, ce_refl U⟩
    · obtain ⟨T, hT, hUT⟩ := ih U hU
      split_ifs with h
      · exact ⟨T, hT, hUT⟩
      · exact ⟨T, List.mem_cons_of_mem _ hT, hUT⟩

lemma allperms_nodup (n : ℕ) : (permsOfList (List.finRange n)).Nodup :=
  nodup_permsOfList (List.nodup_finRange n)

lemma mem_allperms {n : ℕ} (σ : Permutation n) : σ ∈ permsOfList (List.finRange n) :=
  mem_permsOfList_of_mem (fun x _ => List.mem_finRange x)

lemma pw_ne {n : ℕ} : ∀ {l : List (Finset (Permutation n))},
    l.Pairwise (fun A B => ¬ CayleyEquivalent A B) →
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ¬ CayleyEquivalent a b
  | [], _ => by simp
  | c :: rest, h => by
    rw [List.pairwise_cons] at h
    intro a ha b hb hab
    rcases List.mem_cons.1 ha with ha1 | ha1 <;> rcases List.mem_cons.1 hb with hb1 | hb1
    · exact absurd (ha1.trans hb1.symm) hab
    · subst ha1; exact h.1 b hb1
    · subst hb1; exact fun e => h.1 a ha1 (ce_symm e)
    · exact pw_ne h.2 a ha1 b hb1 hab

end W254C

open W254C in
theorem OMA.solution : type_of% @OMA.S_mo_281390.main := by
  intro n k
  have hpw := keep_pw (OMA.S_mo_281390.candidates n k)
  refine ⟨?_, ?_, ?_⟩
  · exact hpw.imp (by intro A B h hAB; subst hAB; exact h (ce_refl A))
  · intro T hT
    have hc := keep_sub _ T hT
    simp only [OMA.S_mo_281390.candidates, List.mem_map, List.mem_sublistsLen] at hc
    obtain ⟨l, ⟨hsub, hlen⟩, rfl⟩ := hc
    rw [List.toFinset_card_of_nodup (hsub.nodup (allperms_nodup n)), hlen]
  · intro S hS
    set L := permsOfList (List.finRange n)
    set l := L.filter (fun σ => decide (σ ∈ S)) with hl
    have hsub : l.Sublist L := List.filter_sublist
    have hlS : l.toFinset = S := by
      ext σ
      simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨mem_allperms σ, h⟩⟩
    have hlen : l.length = k := by
      rw [← List.toFinset_card_of_nodup (hsub.nodup (allperms_nodup n)), hlS, hS]
    have hmem : S ∈ OMA.S_mo_281390.candidates n k := by
      simp only [OMA.S_mo_281390.candidates, List.mem_map, List.mem_sublistsLen]
      exact ⟨l, ⟨hsub, hlen⟩, hlS⟩
    obtain ⟨T, hT, hST⟩ := keep_cover _ S hmem
    refine ⟨T, ⟨hT, hST⟩, ?_⟩
    rintro T' ⟨hT', hST'⟩
    by_contra hne
    exact pw_ne hpw T' hT' T hT hne (ce_trans (ce_symm hST') hST)
