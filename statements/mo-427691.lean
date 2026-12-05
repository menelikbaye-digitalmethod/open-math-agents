import Mathlib

/-!
# Equality with no common SVD for the spectral norm

Source: https://mathoverflow.net/questions/427691.
`SpectralValue` expresses the least nonnegative Euclidean operator bound
by an upper bound and an attaining unit vector. Both middle factors are
displayed, and each admits its own unitary factors, but no common ones.
-/
namespace OMA.S_mo_427691
open Matrix

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

def Unitary (U : M) : Prop := Uᴴ * U = 1 ∧ U * Uᴴ = 1

def Factor (A D U V : M) : Prop := Unitary U ∧ Unitary V ∧ A = U * D * Vᴴ

noncomputable def normSq (v : Fin 2 → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

def SpectralValue (A : M) (s : ℝ) : Prop :=
  0 ≤ s ∧ (∀ v, normSq (A *ᵥ v) ≤ s^2 * normSq v) ∧
    ∃ v, normSq v = 1 ∧ normSq (A *ᵥ v) = s^2

theorem main : ∃ (X Y : M) (a b : Fin 2 → ℝ) (s : ℝ),
    0 ≤ a 1 ∧ a 1 ≤ a 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ b 0 ∧
    (∃ U V, Factor X (diagonal (fun i => (a i : ℂ))) U V) ∧
    (∃ U V, Factor Y (diagonal (fun i => (b i : ℂ))) U V) ∧
    SpectralValue (X-Y) s ∧ SpectralValue (diagonal (fun i => ((a i - b i : ℝ) : ℂ))) s ∧
    ¬ ∃ U V, Factor X (diagonal (fun i => (a i : ℂ))) U V ∧
      Factor Y (diagonal (fun i => (b i : ℂ))) U V := by
  sorry

end OMA.S_mo_427691
