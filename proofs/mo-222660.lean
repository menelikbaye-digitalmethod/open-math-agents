import OMAStatements.S_mo_222660
import Mathlib

open OMA.S_mo_222660

theorem OMA.solution : type_of% @OMA.S_mo_222660.main := by
  classical
  intro C
  constructor
  · rintro ⟨_, _, hd, _, _, hs⟩
    have transfer (l m : List ℕ) (e : l.sum = m.sum) (h : C l) : C m := by
      simpa using hs l m [] e (by simpa using h)
    by_cases h : ∃ n : ℕ, ¬ C [n]
    · right
      refine ⟨Nat.find h, fun l => ⟨fun hl => ?_, fun hb => ?_⟩⟩
      · by_contra! hb
        have ht := transfer l [Nat.find h, l.sum - Nat.find h] (by simp; omega) hl
        exact Nat.find_spec h (hd [Nat.find h] (l.sum - Nat.find h) ht)
      · apply transfer [l.sum] l (by simp)
        exact of_not_not (Nat.find_min h hb)
    · left
      intro l
      exact transfer [l.sum] l (by simp) (by by_contra hn; exact h ⟨_, hn⟩)
  · rintro (h | ⟨n,h⟩)
    · exact ⟨fun _ _ _ => h _, fun _ _ _ _ _ => h _, fun _ _ _ => h _, fun _ _ _ => h _, fun _ _ _ _ => h _, fun _ _ _ _ _ => h _⟩
    · unfold Closed
      simp only [h, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intros; omega
      · intros; omega
      · intros; omega
      · intros; omega
      · intro l m p; rw [p.sum_eq]; exact id
      · intro u v w e; rw [e]; exact id
