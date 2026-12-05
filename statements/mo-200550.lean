import Mathlib

/-!
# Recovering integral matrix generators by bounded search

Source: https://mathoverflow.net/questions/200550
Credit: @marcusbuffett
-/

namespace OMA.S_mo_200550

open Finset

abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ
abbrev Vec := Fin 3 → ℤ

/-- The matrices and seed are stored together as seven rows of integers. -/
abbrev Candidate := Fin 7 → Vec

def recover (c : Candidate) (word : List Bool) : Vec :=
  word.foldr (fun b v => Matrix.mulVec (fun i j : Fin 3 =>
    c ⟨(if b then 3 else 0) + i, by split <;> omega⟩ j) v) (c 6)

/-- A bounded search enumerates all matrix entries, seed entries and words
within the bound, then tests that every input vector is reached. -/
def search (data : Finset Vec) (bound : ℕ) : Finset Candidate :=
  ((Fintype.piFinset fun _ : Fin 7 => Fintype.piFinset fun _ : Fin 3 =>
      (range (2 * bound + 1)).image (fun k : ℕ => (k : ℤ) - bound))).filter fun c =>
    data ⊆ (univ : Finset (Fin bound → Option Bool)).image
      (fun w => recover c ((List.ofFn w).reduceOption))

theorem main :
    ∀ data : Finset Vec,
      (∃ c : Candidate, ∀ x ∈ data, ∃ w : List Bool, recover c w = x) →
      (∀ b c, c ∈ search data b → ∀ x ∈ data, ∃ w : List Bool, recover c w = x) ∧
      ∃ b, (search data b).Nonempty := by
  sorry

end OMA.S_mo_200550
