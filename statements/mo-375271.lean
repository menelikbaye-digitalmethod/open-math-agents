import Mathlib

/-!
# A denominator conjecture for a sum over partitions

Source: https://mathoverflow.net/questions/375271
Credit: @matteson

We state the full conjecture for arbitrary rational power series, with gamma of valuation one.
The positive range of n is the one used by the author's linked worksheet: the factor
(length - 1)! is otherwise undefined at the empty partition. Cell coordinates are zero-based,
as in that worksheet (Sage's Partition.cells), and arms and legs count boxes strictly to the
right and below. Aut of the outer partition is the product of factorials of its part
multiplicities. Equal outer parts still have separately indexed inner partitions.

All expressions are formal Laurent series in X over the rational function field Q(t1,t2).
The assertion concerns the coefficient of X^0, not an analytic limit or a specialization of t1,t2.
-/

open scoped BigOperators PowerSeries

namespace OMA.S_mo_375271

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

noncomputable def location (b : ℕ × ℕ) : Coeff := (b.1 : Coeff) * t1 + (b.2 : Coeff) * t2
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

noncomputable def summand {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p)
    (k : ℕ) (phi psi gamma : PowerSeries ℚ) : Series :=
  algebraMap ℚ Series
      (((-1 : ℚ) ^ (rows p).length * (Nat.factorial ((rows p).length - 1) : ℚ)) /
        (aut p : ℚ)) *
    (∑ i, ∑ b ∈ cells (q i), scaled phi (location b)) ^ k *
    ∏ i, ∏ b ∈ cells (q i),
      scaled psi (location b) / (scaled gamma (weight1 (q i) b) * scaled gamma (weight2 (q i) b))

noncomputable def constantTerm (n k : ℕ) (phi psi gamma : PowerSeries ℚ) : Coeff :=
  (∑ p : Nat.Partition n, ∑ q : InnerPartitions p, summand p q k phi psi gamma).coeff 0

theorem main :
    ∀ (n k : ℕ), 0 < n → ∀ (phi psi gamma : PowerSeries ℚ),
      PowerSeries.coeff 0 gamma = 0 → PowerSeries.coeff 1 gamma ≠ 0 →
      ∃ a b : ℚ, constantTerm n k phi psi gamma =
        ((a : Coeff) * t1 ^ 2 + (b : Coeff) * t1 * t2 + (a : Coeff) * t2 ^ 2) / (t1 * t2) := by
  sorry

end OMA.S_mo_375271
