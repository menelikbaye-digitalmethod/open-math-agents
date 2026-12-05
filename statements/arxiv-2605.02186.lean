import Mathlib

namespace OMA.S_arxiv_2605_02186

open MeasureTheory
open scoped ENNReal ComplexConjugate Matrix

abbrev Torus := AddCircle (1 : ℝ)
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Symbol (n : ℕ) := Torus → Mat n

/-- Fourier-coordinate realization of the vector-valued Hardy Hilbert space. -/
abbrev Hardy (n : ℕ) := PiLp 2 (fun _ : Fin n => lp (fun _ : ℕ => ℂ) 2)

noncomputable def potapovFactor {n : ℕ} (a : ℂ) (P : Mat n) : Symbol n :=
  fun x =>
    let z := fourier 1 x
    ((z - a) / (1 - conj a * z)) • P + (1 - P)

/-- A constant unitary followed by finitely many elementary factors. -/
inductive FiniteBP {n : ℕ} : Symbol n → Prop where
  | unitary (U : Mat n) (h : U ∈ unitary (Mat n)) : FiniteBP (fun _ => U)
  | append {Q : Symbol n} (hQ : FiniteBP Q) (a : ℂ) (ha : ‖a‖ < 1)
      (P : Mat n) (hP : P * P = P) (hstar : Pᴴ = P) :
      FiniteBP (fun x => Q x * potapovFactor a P x)

def BoundedSymbol {n : ℕ} (Φ : Symbol n) : Prop :=
  ∀ i j, MemLp (fun x => Φ x i j) ∞ AddCircle.haarAddCircle

/-- The matrix of the Hardy compression in the standard Fourier basis. -/
def IsToeplitz {n : ℕ} (Φ : Symbol n) (T : Hardy n →L[ℂ] Hardy n) : Prop :=
  ∀ (i j : Fin n) (r s : ℕ),
    T (PiLp.single 2 j (lp.single 2 s (1 : ℂ))) i r =
      fourierCoeff (fun x => Φ x i j) ((r : ℤ) - s)

/-- For an essentially bounded symbol, membership in matrix H∞ is characterized
by vanishing of the negative Fourier coefficients of every entry. -/
def AnalyticSymbol {n : ℕ} (Φ : Symbol n) : Prop :=
  ∀ (i j : Fin n) (k : ℤ), k < 0 → fourierCoeff (fun x => Φ x i j) k = 0

/-- A bounded normal extension intertwining the isometric inclusion. -/
def Subnormal {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : Prop :=
  ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (J : H →ₗᵢ[ℂ] K) (N : K →L[ℂ] K), IsStarNormal N ∧ ∀ x, N (J x) = J (T x)

/-- Does subnormality force normality or analyticity for the specified symbols? -/
theorem main : ∀ (n : ℕ) (Φ Q : Symbol n) (T : Hardy n →L[ℂ] Hardy n),
    BoundedSymbol Φ → FiniteBP Q →
    (∀ᵐ x ∂AddCircle.haarAddCircle, Φ x = Q x * (Φ x)ᴴ) →
    IsToeplitz Φ T → Subnormal T → IsStarNormal T ∨ AnalyticSymbol Φ := by
  sorry

end OMA.S_arxiv_2605_02186
