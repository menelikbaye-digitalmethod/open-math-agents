import Mathlib

namespace OMA.S_mo_33255

open Matrix Polynomial

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

/-- The two real roots, in decreasing order and counted with multiplicity. -/
def spectrum₂ (A : M) (a b : ℝ) : Prop :=
  A.IsHermitian ∧ b ≤ a ∧
    A.charpoly = (X - C (a : ℂ)) * (X - C (b : ℂ))

/-- Fix the job spectra in the Littlewood–Richardson cone. The last
    spectrum is the negative of the two loads in reverse order. -/
def slice {m : ℕ} (w : Fin m → ℝ) (u v : ℝ) : Prop :=
  ∃ (A : Fin m → M) (B : M), (∑ j, A j) + B = 0 ∧
    (∀ j, spectrum₂ (A j) (w j) 0) ∧ spectrum₂ B (-u) (-v)

def load {m : ℕ} (w : Fin m → ℝ) (f : Fin m → Bool) (s : Bool) : ℝ :=
  ∑ j, if f j = s then w j else 0

/-- Minimize v on the spectral slice to relax two-machine makespan
    minimization. The three-job instance witnesses a strict lower value. -/
theorem main :
    (∀ (m : ℕ) (w : Fin m → ℝ), (∀ j, 0 ≤ w j) → ∀ f : Fin m → Bool,
      slice w (min (load w f false) (load w f true))
        (max (load w f false) (load w f true))) ∧
    slice ![3,4,5] 6 6 ∧
    (∀ f : Fin 3 → Bool, 7 ≤ max (load ![3,4,5] f false) (load ![3,4,5] f true)) := by
  sorry

end OMA.S_mo_33255
