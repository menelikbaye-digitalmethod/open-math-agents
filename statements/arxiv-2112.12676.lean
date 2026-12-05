import Mathlib

/-!
# Schur positivity of cospin LLT cumulants

Source: Maciej Dołęga and Maciej Kowalski, https://arxiv.org/abs/2112.12676v2
Credit: @romechenko

Conjecture 2.7, with the cospin normalization of (2) and the color-block
cumulant of (7) and (10). One family of nonnegative coefficient polynomials
must work in every finite alphabet. The cumulant denominator is cleared.
-/

namespace OMA.S_arxiv_2112_12676

open scoped BigOperators

structure SkewShape where
  outer : YoungDiagram
  inner : YoungDiagram
  contained : inner ≤ outer

abbrev DiagramCell (m : ℕ) := Fin m × (ℕ × ℕ)
abbrev Poly (k : ℕ) := MvPolynomial (Fin k) (Polynomial ℤ)

def selectedCells {m : ℕ} (shapes : Fin m → SkewShape) (active : Finset (Fin m)) :
    Finset (DiagramCell m) :=
  active.biUnion fun i =>
    ((shapes i).outer.cells \ (shapes i).inner.cells).image (fun b => (i, b))

def Semistandard {m : ℕ} {cells : Finset (DiagramCell m)} (t : cells → ℕ) : Prop :=
  ∀ a b : cells, a.val.1 = b.val.1 →
    (a.val.2.1 = b.val.2.1 → a.val.2.2 < b.val.2.2 → t a ≤ t b) ∧
    (a.val.2.2 = b.val.2.2 → a.val.2.1 < b.val.2.1 → t a < t b)

def content {m : ℕ} (a : DiagramCell m) : ℤ :=
  (a.2.2 : ℤ) - a.2.1

/-- For an order-preserving subtuple, the shifted-content test is equivalent
to these two cases. They depend on the relative order of the surviving indices. -/
def Attacks {m : ℕ} (a b : DiagramCell m) : Prop :=
  (content a = content b ∧ a.1 < b.1) ∨
    (content a + 1 = content b ∧ b.1 < a.1)

noncomputable def invCount {m : ℕ} {cells : Finset (DiagramCell m)} (t : cells → ℕ) :
    ℕ := by
  classical
  exact (Finset.univ.filter fun p : cells × cells =>
    Attacks p.1.val p.2.val ∧ t p.2 < t p.1).card

noncomputable def minInv {m : ℕ} (cells : Finset (DiagramCell m)) : ℕ :=
  sInf {v | ∃ t : cells → ℕ, Semistandard t ∧ invCount t = v}

noncomputable def cospinLLT {m : ℕ} (shapes : Fin m → SkewShape)
    (active : Finset (Fin m)) (k : ℕ) : Poly k := by
  classical
  let cells := selectedCells shapes active
  exact ∑ t : cells → Fin k,
    if Semistandard (fun b => (t b).val) then
      MvPolynomial.C (Polynomial.X ^ (invCount (fun b => (t b).val) - minInv cells)) *
        ∏ b : cells, MvPolynomial.X (t b)
    else 0

noncomputable def schur (shape : YoungDiagram) (k : ℕ) : Poly k := by
  classical
  let cells := selectedCells (fun _ : Fin 1 => ⟨shape, ⊥, bot_le⟩) Finset.univ
  exact ∑ t : cells → Fin k,
    if Semistandard (fun b => (t b).val) then ∏ b : cells, MvPolynomial.X (t b) else 0

noncomputable def cumulantNumerator {m r : ℕ} (shapes : Fin m → SkewShape)
    (color : Fin m → Fin r) (k : ℕ) : Poly k := by
  classical
  exact ∑ p : Finpartition (Finset.univ : Finset (Fin r)),
    let e := p.parts.card - 1
    MvPolynomial.C (Polynomial.C ((-1 : ℤ) ^ e * (e.factorial : ℤ))) *
      ∏ B ∈ p.parts, cospinLLT shapes (Finset.univ.filter (fun i => color i ∈ B)) k

noncomputable def schurExpansion (coeff : YoungDiagram →₀ Polynomial ℕ) (k : ℕ) :
    Poly k :=
  coeff.sum fun shape p =>
    MvPolynomial.C (p.map (Nat.castRingHom ℤ)) * schur shape k

theorem main :
    ∀ (m r : ℕ) (shapes : Fin m → SkewShape) (color : Fin m → Fin r),
      0 < r → Function.Surjective color →
      ∃ coeff : YoungDiagram →₀ Polynomial ℕ,
        (∀ shape ∈ coeff.support, shape.card = (selectedCells shapes Finset.univ).card) ∧
        ∀ k : ℕ, cumulantNumerator shapes color k =
          MvPolynomial.C ((Polynomial.X - 1) ^ (r - 1)) * schurExpansion coeff k := by
  sorry

end OMA.S_arxiv_2112_12676
