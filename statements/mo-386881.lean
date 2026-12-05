import Mathlib

/-!
# A coefficient-denominator conjecture for a sum over partitions

Source: https://mathoverflow.net/questions/386881
Credit: @matteson

We use positive n, where the source logarithmic factor (length - 1)! is defined.
Cells are stored with zero-based indices, but location uses the one-based coordinates
specified in the source clarification. The linked Sage notebook instead uses zero-based
locations; translating every variable by X(t1+t2) preserves the assertion for all symmetric f.

For fixed n, every symmetric polynomial in n variables is a specialization of a rational
symmetric function, so quantifying over IsSymmetric polynomials states the full source scope.
The cell alphabet uses the chosen finite-set enumeration within each separately indexed inner partition;
symmetry makes this ordering immaterial. There are exactly n cells in the concatenated list.
Coefficients are indexed by all integers because the sum is a formal Laurent series in X.
-/

open scoped BigOperators PowerSeries

namespace OMA.S_mo_386881

abbrev Coeff := FractionRing (MvPolynomial (Fin 2) ℚ)
abbrev Series := LaurentSeries Coeff

noncomputable def t1 : Coeff := algebraMap (MvPolynomial (Fin 2) ℚ) Coeff (MvPolynomial.X 0)
noncomputable def t2 : Coeff := algebraMap (MvPolynomial (Fin 2) ℚ) Coeff (MvPolynomial.X 1)

/-- The decreasing list of positive row lengths. -/
def rows {n : ℕ} (p : Nat.Partition n) : List ℕ := p.parts.sort (· ≥ ·)

def cells {n : ℕ} (p : Nat.Partition n) : Finset (ℕ × ℕ) :=
  ((Finset.range (rows p).length) ×ˢ Finset.range n).filter
    (fun b => b.2 < (rows p)[b.1]?.getD 0)

def arm {n : ℕ} (p : Nat.Partition n) (b : ℕ × ℕ) : ℕ :=
  (rows p)[b.1]?.getD 0 - b.2 - 1

def leg {n : ℕ} (p : Nat.Partition n) (b : ℕ × ℕ) : ℕ :=
  ((Finset.range (rows p).length).filter
    (fun i => b.1 < i ∧ b.2 < (rows p)[i]?.getD 0)).card

noncomputable def location (b : ℕ × ℕ) : Coeff := ((b.1 + 1 : ℕ) : Coeff) * t1 + ((b.2 + 1 : ℕ) : Coeff) * t2
noncomputable def weight1 {n : ℕ} (p : Nat.Partition n) (b : ℕ × ℕ) : Coeff :=
  ((leg p b + 1 : ℕ) : Coeff) * t1 - (arm p b : Coeff) * t2
noncomputable def weight2 {n : ℕ} (p : Nat.Partition n) (b : ℕ × ℕ) : Coeff :=
  -(leg p b : Coeff) * t1 + ((arm p b + 1 : ℕ) : Coeff) * t2

/-- Formal substitution f(aX), followed by the standard power-series-to-Laurent-series map. -/
noncomputable def scaled (f : PowerSeries ℚ) (a : Coeff) : Series :=
  ((PowerSeries.rescale a) (PowerSeries.map (algebraMap ℚ Coeff) f) : PowerSeries Coeff)

noncomputable def aut {n : ℕ} (p : Nat.Partition n) : ℕ :=
  ∏ a ∈ p.parts.toFinset, Nat.factorial (p.parts.count a)

abbrev InnerPartitions {n : ℕ} (p : Nat.Partition n) :=
  (i : Fin (rows p).length) → Nat.Partition ((rows p).get i)

/-- The complete alphabet of cell locations, including each separately indexed inner partition. -/
noncomputable def alphabet {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p) : List Coeff :=
  (List.finRange (rows p).length).flatMap
    (fun i => (cells (q i)).toList.map location)

noncomputable def insertion {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p)
    (f : MvPolynomial (Fin n) ℚ) : Series :=
  MvPolynomial.eval₂ (algebraMap ℚ Series)
    (fun j => scaled PowerSeries.X ((alphabet p q)[j.val]?.getD 0)) f

noncomputable def summand {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p)
    (f : MvPolynomial (Fin n) ℚ) (gamma : PowerSeries ℚ) : Series :=
  algebraMap ℚ Series
      (((-1 : ℚ) ^ (rows p).length * (Nat.factorial ((rows p).length - 1) : ℚ)) /
        (aut p : ℚ)) * insertion p q f *
    ∏ i, ∏ b ∈ cells (q i),
      1 / (scaled gamma (weight1 (q i) b) * scaled gamma (weight2 (q i) b))

noncomputable def coefficient (n : ℕ) (f : MvPolynomial (Fin n) ℚ)
    (gamma : PowerSeries ℚ) (k : ℤ) : Coeff :=
  (∑ p : Nat.Partition n, ∑ q : InnerPartitions p, summand p q f gamma).coeff k

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (f : MvPolynomial (Fin n) ℚ), f.IsSymmetric →
      ∀ (gamma : PowerSeries ℚ), PowerSeries.coeff 0 gamma = 0 →
      PowerSeries.coeff 1 gamma ≠ 0 → ∀ (k : ℤ),
      ∃ P : MvPolynomial (Fin 2) ℚ,
        t1 * t2 * coefficient n f gamma k = algebraMap (MvPolynomial (Fin 2) ℚ) Coeff P := by
  sorry

end OMA.S_mo_386881
