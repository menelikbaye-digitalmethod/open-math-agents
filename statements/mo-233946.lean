import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Convex.Hull

/-!
# Convexity and simplicity of a polygon from its discrete Fourier coefficients

Source: https://mathoverflow.net/questions/233946, Menachem (CC BY-SA).
Formalization: @davidNbreslauer.

The forward transform uses the negative exponential convention. The finite
chord-product tests use coefficient quadratic forms and real comparisons.
A second convexity test uses positive semidefiniteness of a Hermitian form
of cyclic convolutions. Edge supports may admit multiple traversals. For
ordinary simple convexity we require injectivity on the cyclic perimeter;
half-open edge parameters count each shared endpoint once.
-/

namespace OMA.S_mo_233946
open Set Finset
noncomputable section
variable {N : ℕ} [NeZero N]
def edgePoint (a b : ℂ) (t : ℝ) : ℂ := a + (t:ℂ)*(b-a)

def shadowHit (x k : ℝ) : Prop :=
  if 0 < k then x < 1 ∧ 0 < x+k
  else if k < 0 then 0 ≤ x ∧ x+k < 1
  else x ∈ Ico (0:ℝ) 1

def hitNormal (A V : ℂ) : Prop :=
  if V.im = 0 then A.im = 0 ∧ shadowHit A.re V.re
  else let s := -A.im/V.im
       s ∈ Ico (0:ℝ) 1 ∧ A.re+s*V.re ∈ Ico (0:ℝ) 1

def charDiff (k a b : ZMod N) : ℂ :=
  ZMod.stdAddChar (k*b) - ZMod.stdAddChar (k*a)

def chordGram (X : ZMod N → ℂ) (a b c d : ZMod N) : ℂ :=
  ((N:ℂ)^2)⁻¹ * ∑ k, ∑ l, star (X k) * X l * star (charDiff k a b) * charDiff l c d

def freqConv (V E : ZMod N → ℂ) (k : ZMod N) : ℂ := ∑ l, V l * E (k-l)

def edgeSpectrum (χ : AddChar (ZMod N) ℂ) (X : ZMod N → ℂ) (r k : ZMod N) : ℂ :=
  (χ (r*k)-1)*X k

def turnPSD (χ : AddChar (ZMod N) ℂ) (X : ZMod N → ℂ) (r : ZMod N) (σ : ℝ) : Prop :=
  ∀ V : ZMod N → ℂ, 0 ≤ σ*(∑ k, star (freqConv V (edgeSpectrum χ X 1) k)*
    freqConv V (edgeSpectrum χ X r) k).im

def simpleWalk {ι : Type*} (next : ι → ι) (x : ι → ℂ) : Prop :=
  Function.Injective (fun p : ι × Ico (0:ℝ) 1 => edgePoint (x p.1) (x (next p.1)) p.2)

def simpleFromGram {ι : Type*} (next : ι → ι) (G : ι → ι → ι → ι → ℂ) : Prop :=
  (∀ i, G i (next i) i (next i) ≠ 0) ∧
  ∀ i j, i ≠ j → ¬hitNormal
    (G i (next i) i j / G i (next i) i (next i))
    (G i (next i) j (next j) / G i (next i) i (next i))

def supportsHull {ι : Type*} (next : ι → ι) (x : ι → ℂ) : Prop :=
  ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧ ∀ i, ∀ z ∈ convexHull ℝ (Set.range x),
    0 ≤ σ*(star (x (next i)-x i)*(z-x i)).im

def gramSupport (X : ZMod N → ℂ) : Prop :=
  ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧ ∀ i j, 0 ≤ σ * (chordGram X i (i+1) i j).im

def psdSupport (X : ZMod N → ℂ) : Prop :=
  ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧ ∀ r, turnPSD ZMod.stdAddChar X r σ

def gramSimple (X : ZMod N → ℂ) : Prop := simpleFromGram (·+1) (chordGram X)

def simpleConvex (x : ZMod N → ℂ) : Prop := simpleWalk (·+1) x ∧ supportsHull (·+1) x

/-- A one-pass sufficient test on the nonconstant Fourier coefficients. -/
def dominatedModes (X : ZMod N → ℂ) : Prop :=
  (∑ k ∈ (Finset.range N).filter (fun k => 2 ≤ k), (k:ℝ)^2*‖X (k:ZMod N)‖) < ‖X 1‖

theorem main :
    ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ x : ZMod n → ℂ,
    (simpleWalk (·+1) x ↔ gramSimple (ZMod.dft x)) ∧
    (supportsHull (·+1) x ↔ gramSupport (ZMod.dft x)) ∧
    (supportsHull (·+1) x ↔ psdSupport (ZMod.dft x)) ∧
    (simpleConvex x ↔ gramSimple (ZMod.dft x) ∧ gramSupport (ZMod.dft x)) ∧
    (dominatedModes (ZMod.dft x) → simpleConvex x) := by
  sorry

end
end OMA.S_mo_233946
