import Mathlib
/-! # Decidable properties of the Cayley complex of a presentation
https://mathoverflow.net/questions/201008

The Cayley 1-skeleton admits a two-coloring exactly when every input word has even length. Signed letters encode the relators of an arbitrary finite presentation. The Boolean test is an executable algorithm, including for empty lists and presentations with loops. -/
namespace OMA.S_mo_201008
abbrev Word (n : ℕ) := List (Fin n × Bool)
def word {n} : Word n → FreeGroup (Fin n)
  | [] => 1
  | (s,b)::w => (if b then FreeGroup.of s else (FreeGroup.of s)⁻¹) * word w
def rels {n} (R : List (Word n)) := {r | ∃ w ∈ R, word w = r}
theorem main : ∀ (n : ℕ) (R : List (Word n)),
    R.all (fun w => w.length % 2 == 0) = true ↔
    ∃ c : PresentedGroup (rels R) → ZMod 2, ∀ g s, c (g * PresentedGroup.of s) ≠ c g := by sorry
end OMA.S_mo_201008
