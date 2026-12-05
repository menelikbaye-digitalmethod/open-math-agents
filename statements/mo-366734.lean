import Mathlib

/-!
# Face-preserving maps from a simplex to its boundary

There is no continuous map $f : \Delta_n \to \partial \Delta_n$ such that every face of
$\Delta_n$ is mapped into itself.

[MathOverflow question](https://mathoverflow.net/questions/366734)
-/

namespace OMA.S_mo_366734

def face (n : ℕ) (s : Finset (Fin (n + 1))) : Set (stdSimplex ℝ (Fin (n + 1))) :=
  {x | ∀ i : Fin (n + 1), i ∉ s → x.1 i = 0}

def boundary (n : ℕ) : Set (stdSimplex ℝ (Fin (n + 1))) :=
  {x | ∃ i : Fin (n + 1), x.1 i = 0}

theorem main :
    ∀ n : ℕ, ¬ ∃ f : C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 1))),
      (∀ x, f x ∈ boundary n) ∧
      (∀ (s : Finset (Fin (n + 1))) (x : stdSimplex ℝ (Fin (n + 1))),
        x ∈ face n s → f x ∈ face n s) := by
  sorry

end OMA.S_mo_366734
