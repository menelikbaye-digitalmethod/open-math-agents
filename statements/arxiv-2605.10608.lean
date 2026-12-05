import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial

namespace OMA.S_arxiv_2605_10608

abbrev Coefficient := RatFunc ℚ
abbrev SymmetricPolynomial (n : ℕ) := MvPolynomial (Fin n) Coefficient
abbrev ShapeCoefficients := YoungDiagram →₀ Coefficient

noncomputable def monomialSymmetric (n : ℕ) (shape : YoungDiagram) :
    SymmetricPolynomial n := by
  classical
  let E := (Finset.univ : Finset (Fin n → Fin (shape.card + 1))).filter fun a =>
    ∃ σ : Equiv.Perm (Fin n), ∀ i, (a i).val = shape.rowLen (σ i).val
  exact ∑ a ∈ E, ∏ i : Fin n, MvPolynomial.X i ^ (a i).val

noncomputable def powerSymmetric (n : ℕ) (shape : YoungDiagram) :
    SymmetricPolynomial n :=
  ∏ r ∈ Finset.range shape.rowLens.length,
    ∑ i : Fin n, MvPolynomial.X i ^ shape.rowLen r

def centralizerSize (shape : YoungDiagram) : ℕ :=
  ∏ r ∈ (Finset.range (shape.card + 1)).erase 0,
    r ^ (shape.rowLens.count r) * (shape.rowLens.count r).factorial

noncomputable def powerPairing (a b : ShapeCoefficients) : Coefficient :=
  a.sum fun shape t =>
    t * b shape * (centralizerSize shape : Coefficient) *
      (RatFunc.X : Coefficient) ^ shape.rowLens.length

def IsHomogeneousOf (a : ShapeCoefficients) (d : ℕ) : Prop :=
  ∀ shape ∈ a.support, shape.card = d

def DominatedBy (a b : YoungDiagram) : Prop :=
  ∀ j : ℕ, (∑ i ∈ Finset.range j, a.rowLen i) ≤ ∑ i ∈ Finset.range j, b.rowLen i

structure JackTable (n : ℕ) where
  monic : YoungDiagram → SymmetricPolynomial n
  powers : YoungDiagram → ShapeCoefficients

def IsJackTable {n : ℕ} (T : JackTable n) : Prop :=
  (∀ shape : YoungDiagram, shape.card ≤ n →
    IsHomogeneousOf (T.powers shape) shape.card ∧
    T.monic shape =
      (T.powers shape).sum (fun μ a => MvPolynomial.C a * powerSymmetric n μ) ∧
    ∃ lower : ShapeCoefficients,
      (∀ μ ∈ lower.support, μ.card = shape.card ∧ μ ≠ shape ∧ DominatedBy μ shape) ∧
      T.monic shape = monomialSymmetric n shape +
        lower.sum (fun μ a => MvPolynomial.C a * monomialSymmetric n μ)) ∧
  ∀ a b : YoungDiagram, a.card ≤ n → b.card ≤ n → a ≠ b →
    powerPairing (T.powers a) (T.powers b) = 0

def arm (shape : YoungDiagram) (b : ℕ × ℕ) : ℕ :=
  shape.rowLen b.1 - (b.2 + 1)

def leg (shape : YoungDiagram) (b : ℕ × ℕ) : ℕ :=
  shape.colLen b.2 - (b.1 + 1)

noncomputable def hook (shape : YoungDiagram) (b : ℕ × ℕ) (upper : Bool) :
    Coefficient :=
  if upper then (RatFunc.X : Coefficient) * ((arm shape b : Coefficient) + 1) +
      (leg shape b : Coefficient)
  else (RatFunc.X : Coefficient) * (arm shape b : Coefficient) +
    (leg shape b : Coefficient) + 1

abbrev HookChoice (shape : YoungDiagram) := ↥shape.cells → Bool

noncomputable def hookProduct (shape : YoungDiagram) (h : HookChoice shape) : Coefficient :=
  ∏ b : ↥shape.cells, hook shape b.val (h b)

def upperCount (shape : YoungDiagram) (h : HookChoice shape) : ℕ :=
  (Finset.univ.filter fun b => h b = true).card

def ordinaryHookProduct (shape : YoungDiagram) : ℕ :=
  ∏ b ∈ shape.cells, (arm shape b + leg shape b + 1)

noncomputable def integralJack {n : ℕ} (T : JackTable n) (shape : YoungDiagram) :
    SymmetricPolynomial n :=
  MvPolynomial.C (hookProduct shape (fun _ => false)) * T.monic shape

def IsProductExpansion {n : ℕ} (T : JackTable n) (a b : YoungDiagram)
    (g : ShapeCoefficients) : Prop :=
  IsHomogeneousOf g (a.card + b.card) ∧
    integralJack T a * integralJack T b =
      g.sum (fun shape c => MvPolynomial.C c * integralJack T shape)

def SchurMultiplicityOne (a b c : YoungDiagram) (g : Coefficient) : Prop :=
  RatFunc.eval (RingHom.id ℚ) 1 g * (ordinaryHookProduct c : ℚ) =
    (ordinaryHookProduct a : ℚ) * (ordinaryHookProduct b : ℚ)

def HasBalancedHookFormula (a b c : YoungDiagram) (g : Coefficient) : Prop :=
  ∃ (ha : HookChoice a) (hb : HookChoice b) (hc : HookChoice c),
    upperCount a ha + upperCount b hb = upperCount c hc ∧
    g = hookProduct a ha * hookProduct b hb / hookProduct c hc

/-- The strong Stanley conjecture, including balance of the upper hooks. -/
theorem main :
    ∀ n : ℕ, ∃ T : JackTable n, IsJackTable T ∧
      ∀ a b : YoungDiagram, a.card + b.card ≤ n →
        ∃ g : ShapeCoefficients, IsProductExpansion T a b g ∧
          ∀ c : YoungDiagram, c.card = a.card + b.card →
            SchurMultiplicityOne a b c (g c) → HasBalancedHookFormula a b c (g c) := by
  sorry

end OMA.S_arxiv_2605_10608
