import OMAStatements.S_mo_238558
import Mathlib

namespace OMA.Proof_mo_238558

open OMA.S_mo_238558

private lemma mem_sums_iff (l : List ℕ) (n : ℕ) :
    n ∈ sums l ↔ ∃ t : List ℕ, t.Sublist l ∧ t.sum = n := by
  induction l generalizing n with
  | nil =>
    simp only [sums, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨[], List.Sublist.slnil, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      rw [List.sublist_nil.mp ht]
      rfl
  | cons a l ih =>
    simp only [sums, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨m, ⟨t, ht, rfl⟩, rfl⟩)
      · exact ⟨t, ht.cons a, rfl⟩
      · exact ⟨a :: t, ht.cons_cons a, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      cases ht with
      | cons _ ht' => exact Or.inl ⟨t, ht', rfl⟩
      | cons_cons _ ht' => exact Or.inr ⟨_, ⟨_, ht', rfl⟩, rfl⟩

private lemma sublist_sum_le {t l : List ℕ} (h : t.Sublist l) : t.sum ≤ l.sum := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    simp only [List.sum_cons]
    omega
  | cons_cons a _ ih =>
    simp only [List.sum_cons]
    omega

private lemma card_sums_le (l : List ℕ) : (sums l).card ≤ l.sum + 1 := by
  have hsub : sums l ⊆ Finset.range (l.sum + 1) := by
    intro n hn
    rw [Finset.mem_range, Nat.lt_succ_iff]
    obtain ⟨t, ht, rfl⟩ := (mem_sums_iff l n).mp hn
    exact sublist_sum_le ht
  calc
    (sums l).card ≤ (Finset.range (l.sum + 1)).card := Finset.card_le_card hsub
    _ = l.sum + 1 := Finset.card_range _

end OMA.Proof_mo_238558

theorem OMA.solution : type_of% @OMA.S_mo_238558.main :=
  fun l => ⟨OMA.Proof_mo_238558.mem_sums_iff l, OMA.Proof_mo_238558.card_sums_le l⟩
