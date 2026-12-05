import Mathlib

/-!
# Computing the bounded-degree factor probability for a sparse binary polynomial

Source: https://mathoverflow.net/questions/62498

The input exponents below the leading term are sampled without replacement.
List all irreducible binary polynomials in the desired degree interval and multiply
them to obtain M. The count can then be computed by dynamic programming on the
remaining exponents, remaining weight, and the residue modulo M. A terminal residue
contributes exactly when it is not coprime to M.
-/

namespace OMA.S_mo_62498

open Polynomial
open scoped BigOperators

abbrev BinaryPoly := (ZMod 2)[X]

noncomputable def samples : List BinaryPoly → ℕ → BinaryPoly → List BinaryPoly
  | [], 0, a => [a]
  | [], _ + 1, _ => []
  | _ :: xs, 0, a => samples xs 0 a
  | x :: xs, k + 1, a => samples xs (k + 1) a ++ samples xs k (a + x)

noncomputable def countHits (M : BinaryPoly) : List BinaryPoly → ℕ → BinaryPoly → ℕ := by
  classical
  exact fun xs => match xs with
    | [] => fun k r => if k = 0 ∧ ¬ IsCoprime M r then 1 else 0
    | x :: tail => fun k r => match k with
      | 0 => countHits M tail 0 r
      | k + 1 => countHits M tail (k+1) r + countHits M tail k ((r + x) %ₘ M)

open Classical in
theorem main :
    ∀ (lo hi d w : ℕ) (F : Finset BinaryPoly),
      (∀ p, p ∈ F ↔ Irreducible p ∧ lo ≤ p.natDegree ∧ p.natDegree ≤ hi) →
      let M := ∏ p ∈ F, p
      let powers : List BinaryPoly := (List.range d).map (fun i => X^i)
      let choices := samples powers w (X^d)
      choices.length = d.choose w ∧
      ((choices.filter (fun p => decide (∃ q ∈ F, q ∣ p))).length : ℚ) / (d.choose w : ℚ) =
        (countHits M powers w ((X^d) %ₘ M) : ℚ) / (d.choose w : ℚ) := by
  sorry

end OMA.S_mo_62498
