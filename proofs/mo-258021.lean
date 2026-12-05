import OMAStatements.S_mo_258021
import Mathlib

open OMA.S_mo_258021

private theorem sieve_ext (a b : Sieve) (h : a.holds = b.holds) : a = b := by
  cases a
  cases b
  congr

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258021.main) := by
  intro h
  let p : Formula 1 := .or (.var 0) (.not (.var 0))
  have hg : GlobalValid p := by
    intro v hv
    have hall (k : ℕ) : (v 0).holds k ↔ (v 0).holds 0 := by
      have e := congrArg (fun s : Sieve => s.holds 0) (hv 0 k)
      simpa [shift] using e
    apply sieve_ext
    funext k
    apply propext
    change ((v 0).holds k ∨ (∀ m, (v 0).holds (k + m) → False)) ↔ True
    constructor
    · intro _; trivial
    · intro _
      by_cases h0 : (v 0).holds 0
      · exact Or.inl ((hall k).2 h0)
      · exact Or.inr (fun m hm => h0 ((hall (k + m)).1 hm))
  have hi := (h 1 p).1 hg
  have ht : (internalClosure p).holds 0 := by rw [hi]; trivial
  let positive : Sieve := ⟨fun n => 0 < n, fun {n m} hn => by omega⟩
  have hf := ht 0 (fun _ => positive)
  change (0 < (0 : ℕ)) ∨ (∀ m : ℕ, 0 < 0 + m → False) at hf
  exact hf.elim (by omega) (fun hn => hn 1 (by decide))
