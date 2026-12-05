import Mathlib

/-!
# MathOverflow 229246: Question on abstract polytopes

Source: https://mathoverflow.net/questions/229246
Credit: @YevhenDiachenko0

The question: let `P` be an abstract `n`-polytope, `n ≥ 2`, and `H, H', K` be `m`-faces with
`0 ≤ m ≤ n - 2`. Is there a sequence `H = H_0, H_1, ..., H_r = H'` of faces, consecutive ones
incident (comparable), with `H_i` an `m`-face for even `i` and an `(n-1)`-face not above `K` for
odd `i`?

Conventions. An abstract `n`-polytope (McMullen-Schulte) is given as a poset `P` with a rank
function `rk : P → ℤ`: `rk` is strictly monotone, there are a least face of rank `-1` and a
greatest face of rank `n`, a face lies strictly between any two comparable faces whose ranks
differ by more than `1` (so every flag has exactly `n + 2` faces), the diamond condition holds
(exactly two faces strictly between `F < G` when the ranks differ by `2`), and every section of
rank at least `2` is connected (strong connectedness). An `m`-face is a face of rank `m`.
The question does not say whether `K` may equal `H` or `H'` (for `K = H ≠ H'` the claim fails for
a trivial reason, since `H_1 ≥ H = K`); we state the claim only for `K` different from `H` and
`H'`, which is the weaker claim.
-/

namespace OMA.S_mo_229246

/-- `P` with rank function `rk` (values `-1, ..., n`) is an abstract `n`-polytope. -/
structure IsAbstractPolytope {P : Type} [PartialOrder P] (n : ℕ) (rk : P → ℤ) : Prop where
  /-- the rank is strictly monotone -/
  strictMono : ∀ F G : P, F < G → rk F < rk G
  /-- there is a least face, of rank `-1` -/
  exists_least : ∃ b : P, rk b = -1 ∧ ∀ x, b ≤ x
  /-- there is a greatest face, of rank `n` -/
  exists_greatest : ∃ t : P, rk t = n ∧ ∀ x, x ≤ t
  /-- flags have no gaps, so every flag has `n + 2` faces -/
  no_gap : ∀ F G : P, F < G → rk F + 1 < rk G → ∃ H, F < H ∧ H < G
  /-- diamond condition: exactly two faces strictly between `F < G` of ranks differing by `2` -/
  diamond : ∀ F G : P, F < G → rk G = rk F + 2 →
    ∃ A B : P, A ≠ B ∧ ∀ H, (F < H ∧ H < G) ↔ (H = A ∨ H = B)
  /-- strong connectedness: in a section `G/F` of rank at least `2`, any two proper faces are
  joined by a sequence of proper faces of the section with consecutive ones incident -/
  strongly_connected : ∀ F G : P, F < G → rk F + 3 ≤ rk G →
    ∀ A B : P, F < A → A < G → F < B → B < G →
      Relation.ReflTransGen (fun X Y => F < Y ∧ Y < G ∧ (X ≤ Y ∨ Y ≤ X)) A B

theorem main :
    ∀ (P : Type) [PartialOrder P] (n : ℕ) (rk : P → ℤ), IsAbstractPolytope n rk → 2 ≤ n →
      ∀ m : ℤ, 0 ≤ m → m ≤ (n : ℤ) - 2 →
      ∀ H H' K : P, rk H = m → rk H' = m → rk K = m → H ≠ K → H' ≠ K →
      ∃ (r : ℕ) (s : ℕ → P), s 0 = H ∧ s r = H' ∧
        (∀ i < r, s i ≤ s (i + 1) ∨ s (i + 1) ≤ s i) ∧
        (∀ i ≤ r, Even i → rk (s i) = m) ∧
        (∀ i ≤ r, Odd i → rk (s i) = (n : ℤ) - 1 ∧ ¬ K ≤ s i) := by
  sorry

end OMA.S_mo_229246
