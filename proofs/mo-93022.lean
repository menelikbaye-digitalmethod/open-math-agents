import OMAStatements.S_mo_93022
import Mathlib

open OMA.S_mo_93022

private def tr (b : Fin 2) : Fin 5 → Fin 5 := if b = 0 then ![3, 4, 2, 0, 1] else ![4, 2, 1, 0, 3]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_93022.main) := by
  intro h
  obtain ⟨v, hv, hc⟩ := h 5 2 (by decide) tr
    (fun p q => by obtain ⟨_, f, hf⟩ := (by decide +kernel : ∀ p q : Fin 5, ∃ (k : Fin 5) (f : Fin k → Fin 2), run tr (List.ofFn f) p = q) p q; exact ⟨_, hf⟩)
    ⟨[0, 1, 0, 1, 1, 1], fun p q _ => by obtain ⟨k, he⟩ := (by decide : ∀ p q : Fin 5, ∃ k : Fin 5, (run tr [0, 1, 0, 1, 1, 1])^[k.1 + 1] p = q) p q; exact ⟨_, Nat.succ_pos _, .inl he⟩⟩
  obtain ⟨tag, hinv, p, q, hdif⟩ := (by decide +kernel :
    ∀ (k : Fin 5) (f : Fin k → Fin 2), ∃ tag : Fin 5 → Bool,
      (∀ i, tag (run tr (List.ofFn f) i) = tag i) ∧ ∃ p q, tag p ≠ tag q) ⟨v.length, by omega⟩ v.get
  rw [List.ofFn_get] at hinv
  have keep (m : ℕ) (s : Fin 5) : tag ((run tr v)^[m] s) = tag s := by
    induction m <;> simp [Function.iterate_succ_apply', hinv, *]
  obtain ⟨m, -, hm | hm⟩ := hc p q fun e => hdif (e ▸ rfl)
  · exact hdif (hm ▸ keep m p).symm
  · exact hdif (hm ▸ keep m q)
