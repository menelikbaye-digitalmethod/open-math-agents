import OMAStatements.S_mo_453390
import Mathlib

open OMA.S_mo_453390

theorem OMA.solution : type_of% @OMA.S_mo_453390.main := by
  intro M _ N f hs
  let act : N → Point N → Point N := fun n => Quotient.lift
    (fun x : M => (project ((n : M) + x) : Point N)) (by
      intro a b hab
      apply Quotient.sound
      change (n : M) + a = (n : M) + b ∨ ((n : M) + a ∈ N ∧ (n : M) + b ∈ N)
      change a = b ∨ (a ∈ N ∧ b ∈ N) at hab
      rcases hab with rfl | ⟨ha, hb⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨N.add_mem n.property ha, N.add_mem n.property hb⟩)
  have heq (x y : M) : (project x : Point N) = project y ↔ x = y ∨ (x ∈ N ∧ y ∈ N) := by
    constructor
    · intro h
      exact Quotient.exact h
    · intro h
      apply Quotient.sound
      exact h
  have hz (x : M) : (project x : Point N) = project 0 ↔ x ∈ N := by
    rw [heq]
    exact ⟨fun h => h.elim (fun e => e.symm ▸ N.zero_mem) And.left,
      fun h => Or.inr ⟨h, N.zero_mem⟩⟩
  refine ⟨act, fun _ _ => rfl, ?_, ?_, ?_, hz, ?_, ?_, ?_, ?_⟩
  · intro q
    refine Quotient.inductionOn q (fun x => ?_)
    change project ((0 : M) + x) = (project x : Point N)
    rw [zero_add]
  · intro n m q
    refine Quotient.inductionOn q (fun x => ?_)
    change project (((n : M) + (m : M)) + x) = (project ((n : M) + ((m : M) + x)) : Point N)
    rw [add_assoc]
  · intro n
    apply (hz _).2
    change (n : M) + 0 ∈ N
    simpa using n.property
  · intro x y hx
    rw [heq]
    exact ⟨fun h => h.elim id (fun h' => (hx h'.1).elim), Or.inl⟩
  · intro q
    refine Quotient.inductionOn q (fun x => ?_)
    obtain ⟨k, l, h⟩ := hs x
    refine ⟨k, (hz _).2 ?_⟩
    change k • (f : M) + x ∈ N
    rw [add_comm, h]
    exact N.nsmul_mem f.property l
  · constructor
    · intro h
      exact top_unique (fun x _ => (hz x).1 (h.elim _ _))
    · intro h
      have hall (q : Point N) : q = project (0 : M) := by
        refine Quotient.inductionOn q (fun x => (hz x).2 ?_)
        rw [h]
        trivial
      exact ⟨fun a b => (hall a).trans (hall b).symm⟩
  · intro A g hg
    refine ⟨Quotient.lift g ?_, fun _ => rfl, ?_⟩
    · intro a b hab
      change a = b ∨ (a ∈ N ∧ b ∈ N) at hab
      rcases hab with rfl | ⟨ha, hb⟩
      · rfl
      · exact (hg a ha).trans (hg b hb).symm
    · intro h hh
      funext q
      exact Quotient.inductionOn q hh
