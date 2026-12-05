import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Ring
import Mathlib.Data.List.MinMax
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Nearest positive semidefinite matrix in the entrywise maximum norm
Source: https://mathoverflow.net/questions/359363 (CC BY-SA). Credit: @davidNbreslauer.

For every complex Hermitian matrix, the elementwise sup-norm distance to the positive
semidefinite cone has an attained dual certificate. Its unit constraint is the sum of
moduli of all matrix entries. The certificate identifies the entire set of minimizers.

For every positive dimension and T ≥ 1, the algorithm starts at zero, selects an entry
of largest residual modulus and takes a subgradient step, then projects by symmetrizing
and clipping negative eigenvalues. It returns the feasible iterate with the smallest
residual. The additive objective error is at most 2 n ‖A‖ / √T, with an explicit
iteration count for any positive tolerance. A single pass retaining the best iterate
uses at most T spectral projections and O(T n²) other scalar work. The separate
two-dimensional formula is exact, including zero or nonunique minimizers.
-/

section
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OMA.S_mo_359363

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable def entrySum {n : ℕ} (A : Mat n) : ℝ := ∑ i, ∑ j, ‖A i j‖

def pair {n : ℕ} (Y X : Mat n) : ℝ := ∑ i, ∑ j, ((star (Y i j)) * X i j).re

def dualFeasible {n : ℕ} (Y : Mat n) : Prop := Y.PosSemidef ∧ entrySum Y ≤ 1

end OMA.S_mo_359363
end
end

section
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OMA.S_mo_359363

abbrev HSpace (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n × Bool)

def decode {n : ℕ} (x : HSpace n) : Mat n :=
  fun i j => ⟨x (i,j,false), x (i,j,true)⟩

def encode {n : ℕ} (A : Mat n) : HSpace n :=
  WithLp.toLp 2 (fun ij => if ij.2.2 then (A ij.1 ij.2.1).im else (A ij.1 ij.2.1).re)

end OMA.S_mo_359363
end
end

section
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OMA.S_mo_359363

noncomputable def phase (z : ℂ) : ℂ := (‖z‖⁻¹ : ℝ) • z

noncomputable def hermPart {n : ℕ} (B : Mat n) : Mat n := (1/2 : ℝ) • (B + B.conjTranspose)

end OMA.S_mo_359363
end
end

section
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OMA.S_mo_359363

def indices (n : ℕ) : List (Fin n × Fin n) := (List.finRange n).product (List.finRange n)

noncomputable def largest {n : ℕ} (B : Mat (n+1)) : Fin (n+1) × Fin (n+1) :=
  ((indices (n+1)).argmax (fun ij => ‖B ij.1 ij.2‖)).getD (0,0)

noncomputable def objective {n : ℕ} (A : Mat n) (x : HSpace n) : ℝ := ‖decode x - A‖

noncomputable def entryGradient {n : ℕ} (i j : Fin n) (z : ℂ) : HSpace n :=
  PiLp.single 2 (i,j,false) z.re + PiLp.single 2 (i,j,true) z.im

noncomputable def gradient {n : ℕ} (A : Mat (n+1)) (x : HSpace (n+1)) : HSpace (n+1) :=
  let D := decode x-A
  let ij := largest D
  entryGradient ij.1 ij.2 (phase (D ij.1 ij.2))

end OMA.S_mo_359363
end
end

section
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace
open Matrix
noncomputable section
namespace OMA.S_mo_359363

noncomputable def spectralClip {n : ℕ} (B : Mat n) : Mat n := (hermPart B)⁺

end OMA.S_mo_359363
end
end

section
open scoped ComplexOrder InnerProductSpace Matrix.Norms.Elementwise
noncomputable section
namespace OMA.S_mo_359363

def descentRadius {n : ℕ} (A : Mat n) : ℝ := 2*(n:ℝ)*‖A‖

def clipStep {n : ℕ} (x : HSpace n) : HSpace n := encode (spectralClip (decode x))

end OMA.S_mo_359363
end
end

section
open scoped ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OMA.S_mo_359363

def streamState {n : ℕ} (A : Mat (n+1)) (η : ℝ) (T : ℕ) :
    HSpace (n+1) × HSpace (n+1) :=
  (List.range T).foldl (fun s _ =>
    let x := s.1
    let keep := if objective A x < objective A s.2 then x else s.2
    (clipStep (x-η • gradient A x),keep)) (0,0)

def streamApprox {n : ℕ} (A : Mat (n+1)) (T : ℕ) : Mat (n+1) :=
  decode (streamState A (descentRadius A / Real.sqrt T) T).2

end OMA.S_mo_359363
end
end

section
open scoped ComplexOrder Matrix.Norms.Elementwise
open Matrix
noncomputable section
namespace OMA.S_mo_359363

def doubleHerm (a b : ℝ) (z : ℂ) : Mat 2 :=
  !![(a:ℂ), z; star z, (b:ℂ)]

def radiusTwo (a b s : ℝ) : ℝ :=
  let d := max 0 (max (-a) (-b))
  if s ≤ d then d else max d ((s^2-a*b)/(a+b+2*s))

end OMA.S_mo_359363
end
end

section
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OMA.S_mo_359363

noncomputable def stepsFor {n : ℕ} (A : Mat n) (ε : ℝ) : ℕ :=
  max 1 ⌈(descentRadius A / ε)^2⌉₊

end OMA.S_mo_359363
end
end

open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise
namespace OMA.S_mo_359363
theorem main :
    (∀ (n : ℕ) (A : Mat n), A.IsHermitian →
      ∃ P Y : Mat n, P.PosSemidef ∧ dualFeasible Y ∧ -pair Y A = ‖A-P‖ ∧
        (∀ Z : Mat n, dualFeasible Z → -pair Z A ≤ -pair Y A) ∧
        ∀ X : Mat n, X.PosSemidef →
          ((∀ Q : Mat n, Q.PosSemidef → ‖A-X‖ ≤ ‖A-Q‖) ↔ ‖A-X‖ = -pair Y A)) ∧
    (∀ (n : ℕ) (A : Mat (n+1)), A.IsHermitian → ∀ T : ℕ, 0<T →
      (streamApprox A T).PosSemidef ∧ ∀ Z : Mat (n+1), Z.PosSemidef →
        ‖A-streamApprox A T‖ ≤ ‖A-Z‖ + descentRadius A / Real.sqrt T) ∧
    (∀ (n : ℕ) (A : Mat (n+1)), A.IsHermitian → ∀ ε : ℝ, 0<ε →
      (streamApprox A (stepsFor A ε)).PosSemidef ∧ ∀ Z : Mat (n+1), Z.PosSemidef →
        ‖A-streamApprox A (stepsFor A ε)‖ ≤ ‖A-Z‖+ε) ∧
    ∀ (a b : ℝ) (z : ℂ) (r : ℝ),
      (∃ X : Mat 2, X.PosSemidef ∧ ‖X-doubleHerm a b z‖≤r) ↔ radiusTwo a b ‖z‖ ≤ r := by
  sorry

end OMA.S_mo_359363
