import OMAStatements.S_mo_394324
import Mathlib
open OMA.S_mo_394324
private theorem impossibleBase (s : ℕ) (hs : 1 < s) : ¬ ∃ p : P, ∀ a b c : ℕ, a*b = c ↔ prov s a b c p := by
  rintro ⟨p, hp⟩
  have h := (hp 1 1 1).mp (by decide)
  have e := (hp 1 1 (s+1)).mpr (by
    intro m hm v w ha hb hc
    apply h m hm v w ha hb
    intro i hi
    simp at hi
    subst i
    have t := hc 0 (Nat.zero_le _)
    simpa [Nat.add_mod, Nat.mod_eq_of_lt hs] using t)
  omega
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394324.main) := by
  intro h
  exact impossibleBase 2 (by decide) (h 2 (by decide))
