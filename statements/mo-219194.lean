import Mathlib

/-!
The 5 × 10 matrix displayed in the question has the stated row and column
weight distributions, but it does not satisfy the stated overlap condition:
there are eight unordered pairs of distinct columns sharing at least two
rows. This is checked directly from the displayed entries.

Source: https://mathoverflow.net/questions/219194
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_219194

open Matrix

def H : Matrix (Fin 5) (Fin 10) ℕ :=
  !![1,1,0,1,1,0,0,1,0,0;
     0,1,1,0,1,1,1,0,0,0;
     0,0,0,1,0,0,0,1,1,1;
     1,1,0,0,0,1,1,0,1,0;
     0,0,1,0,0,1,0,1,0,1]

theorem main :
    (Finset.univ.filter (fun i : Fin 5 => (∑ j : Fin 10, H i j) = 4)).card = 2 ∧
    (Finset.univ.filter (fun i : Fin 5 => (∑ j : Fin 10, H i j) = 5)).card = 3 ∧
    (Finset.univ.filter (fun j : Fin 10 => (∑ i : Fin 5, H i j) = 2)).card = 7 ∧
    (Finset.univ.filter (fun j : Fin 10 => (∑ i : Fin 5, H i j) = 3)).card = 3 ∧
    (Finset.univ.filter (fun p : Fin 10 × Fin 10 => p.1 < p.2 ∧
      1 < ∑ i : Fin 5, H i p.1 * H i p.2)).card = 8 := by sorry

end OMA.S_mo_219194