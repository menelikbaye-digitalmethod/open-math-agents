import OMAStatements.S_mo_378744
import Mathlib

open OMA.S_mo_378744

theorem OMA.solution : type_of% @OMA.S_mo_378744.main := by
  have h₁ : ∀ p : Fin 4 × Fin 4, (encode p).card % 2 = 0 := by decide
  have h₂ : ∀ p q : Fin 4 × Fin 4, encode p = encode q → p = q := by decide
  have h₃ : ∀ s : Finset (Fin 5),
      s.card % 2 = 0 → ∃ p : Fin 4 × Fin 4, encode p = s := by decide
  exact ⟨fun p => Nat.even_iff.mpr (h₁ p), h₂, fun s hs => h₃ s (Nat.even_iff.mp hs)⟩
