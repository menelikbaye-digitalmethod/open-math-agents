import Mathlib

namespace OMA.S_arxiv_2604_23188

/-- Number of `a` (`true`) letters in a binary word `w : List Bool`. -/
def countA (w : List Bool) : ℕ := w.count true

/-- Number of `b` (`false`) letters in a binary word `w : List Bool`. -/
def countB (w : List Bool) : ℕ := w.count false

/-- A binary word `u` is an abelian square if `u = x ++ y` with `|x| = |y| > 0`
and `|x|_a = |y|_a` (equivalently, `x` and `y` have the same Parikh vector). -/
def IsAbelianSquare (u : List Bool) : Prop :=
  ∃ x y : List Bool, x.length = y.length ∧ 0 < x.length ∧ countA x = countA y ∧ u = x ++ y

/-- A trivial abelian square has the form `a^{2m}` or `b^{2m}` for some `m > 0`. -/
def IsTrivialAbelianSquare (u : List Bool) : Prop :=
  ∃ (c : Bool) (m : ℕ), 0 < m ∧ u = List.replicate (2 * m) c

/-- Decidable test for whether a binary word `u` is an abelian square. -/
def isAbelianSquareB (u : List Bool) : Bool :=
  decide (u.length % 2 = 0 ∧ 0 < u.length ∧
    countA (u.take (u.length / 2)) = countA (u.drop (u.length / 2)))

/-- Finset of all contiguous factors `w[i .. i + l)` of `w`. -/
def factors (w : List Bool) : Finset (List Bool) :=
  ((Finset.range (w.length + 1)).product (Finset.range (w.length + 1))).image
    fun p => (w.drop p.1).take p.2

/-- Finset of all distinct abelian squares occurring as factors of `w`. -/
def abelianSquares (w : List Bool) : Finset (List Bool) :=
  (factors w).filter fun u => isAbelianSquareB u = true

/-- Number `θ(w)` of distinct abelian squares occurring in `w`. -/
def theta (w : List Bool) : ℕ := (abelianSquares w).card

/-- Effective partition `e(n) = (p, q)` for `n ≥ 4`: `p + q = n`, `p < q`, `q` odd,
and `q` minimal among all such pairs. -/
def IsEffectivePartition (n p q : ℕ) : Prop :=
  0 < p ∧ 0 < q ∧ p + q = n ∧ p < q ∧ q % 2 = 1 ∧
  ∀ p' q', 0 < p' → 0 < q' → p' + q' = n → p' < q' → q' % 2 = 1 → q ≤ q'

/-- Main theorems of Fazekas, Mammoliti, Mercaş & Simpson (arXiv:2604.23188):
1. Theorem 2 (3-run theorem): Any binary word containing a factor `a^{i₁} b^{j₁} a^{i₂} b^{j₂} a^{i₃}`
   with `i₁, j₁, i₂, j₂, i₃ ≥ 1` contains a non-trivial abelian square.
2. Theorem 3 (`x = 0`): For `n ≥ 1`, every length-`n` word with `0` `a`'s has `θ(w) = ⌊n / 2⌋`.
3. Theorem 4 (`x = 1`): For `n ≥ 1`, `M(1, n) = ⌊n / 4⌋`.
4. Theorem 5 (`x = 2`): For `n ≥ 3`, `M(2, n) = ⌊(n - 2) / 2⌋`.
5. Theorem 6 (`x = 3`): For `n ≥ 5`, `M(3, n) = ⌊(n + 2) / 4⌋`.
6. Theorem 7 (Effective partition): For `n ≥ 4`, `(n - (2 * ((n + 2) / 4) + 1), 2 * ((n + 2) / 4) + 1)`
   is the unique effective partition of `n`.
7. Theorem 9 (Effective words): For `m ≥ 4, n ≥ 4`, the effective word `w = a^h b^i a^j b^k`
   (where `(h, j) = e(m)` and `(k, i) = e(n)`) has only trivial abelian squares, satisfies
   `θ(w) = ⌊(m + 2) / 4⌋ + ⌊(n + 2) / 4⌋`, and satisfies `θ(w) ≥ ⌊(m + n) / 4⌋`. -/
theorem main :
    (∀ (w : List Bool) (i₁ j₁ i₂ j₂ i₃ : ℕ),
      0 < i₁ → 0 < j₁ → 0 < i₂ → 0 < j₂ → 0 < i₃ →
      (List.replicate i₁ true ++ List.replicate j₁ false ++ List.replicate i₂ true ++
        List.replicate j₂ false ++ List.replicate i₃ true) <:+: w →
      ∃ u, u <:+: w ∧ IsAbelianSquare u ∧ ¬ IsTrivialAbelianSquare u) ∧
    (∀ (n : ℕ), 1 ≤ n →
      (∀ w : List Bool, w.length = n → countA w = 0 → theta w = n / 2) ∧
      (∃ w : List Bool, w.length = n ∧ countA w = 0 ∧ theta w = n / 2)) ∧
    (∀ (n : ℕ), 1 ≤ n →
      (∀ w : List Bool, w.length = n → countA w = 1 → n / 4 ≤ theta w) ∧
      (∃ w : List Bool, w.length = n ∧ countA w = 1 ∧ theta w = n / 4)) ∧
    (∀ (n : ℕ), 3 ≤ n →
      (∀ w : List Bool, w.length = n → countA w = 2 → (n - 2) / 2 ≤ theta w) ∧
      (∃ w : List Bool, w.length = n ∧ countA w = 2 ∧ theta w = (n - 2) / 2)) ∧
    (∀ (n : ℕ), 5 ≤ n →
      (∀ w : List Bool, w.length = n → countA w = 3 → (n + 2) / 4 ≤ theta w) ∧
      (∃ w : List Bool, w.length = n ∧ countA w = 3 ∧ theta w = (n + 2) / 4)) ∧
    (∀ (n : ℕ), 4 ≤ n →
      let q := 2 * ((n + 2) / 4) + 1
      let p := n - q
      IsEffectivePartition n p q ∧
      ∀ p' q', IsEffectivePartition n p' q' → p' = p ∧ q' = q) ∧
    (∀ (m n h j k i : ℕ), 4 ≤ m → 4 ≤ n →
      IsEffectivePartition m h j → IsEffectivePartition n k i →
      let w := List.replicate h true ++ List.replicate i false ++
        List.replicate j true ++ List.replicate k false
      (∀ u, u <:+: w → IsAbelianSquare u → IsTrivialAbelianSquare u) ∧
      theta w = (m + 2) / 4 + (n + 2) / 4 ∧
      (m + n) / 4 ≤ theta w) := by
  sorry

end OMA.S_arxiv_2604_23188
