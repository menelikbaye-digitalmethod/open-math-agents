import Mathlib

namespace OMA.S_arxiv_2610_12228

abbrev M := Matrix (Fin 3) (Fin 3) ℂ

def upper (a : ℂ) (b : ℝ) : M :=
  !![a, -(b:ℂ), 0; (b:ℂ), star a, 0; 0, 0, 1]

def lower (a : ℂ) (b : ℝ) : M :=
  !![1, 0, 0; 0, a, -(b:ℂ); 0, (b:ℂ), star a]

/-- Product of the three input factors for the symmetric turnover at phase
ρ = -1 in the changed variables of Section 3. -/
def input (u : ℂ) (v c s : ℝ) (σ γ : ℂ) : M :=
  !![γ*(c:ℂ)*σ, -(s:ℂ), 0; (s:ℂ), star γ*(c:ℂ)*star σ, 0; 0, 0, 1] *
    lower u v *
    !![(c:ℂ)*σ, -(s:ℂ), 0; (s:ℂ), (c:ℂ)*star σ, 0; 0, 0, 1]

/-- Example 5.4 of Esquivel-Rosado et al. The two real output rotations use
c = s = 1/√2; their phase variables are one. The displayed parameter defects
tend to zero, while no inputs have the required exact product. -/
theorem main : ∀ ε : ℝ, 0 < ε → ε < 1 →
    let c := 1 / Real.sqrt 2
    let v := Real.sqrt (2*ε)
    let T := lower (c:ℂ) c * upper 1 v * lower (c:ℂ) c
    let r : ℂ := Real.sqrt ε
    c^2 + c^2 - 1 = 0 ∧ 1 + v^2 - 1 = 2*ε ∧
    T = !![1, -r, r; r, 0, -1; r, 1, 0] ∧
    ¬ ∃ (u : ℂ) (v c s : ℝ) (σ γ : ℂ), input u v c s σ γ = T := by sorry

end OMA.S_arxiv_2610_12228
