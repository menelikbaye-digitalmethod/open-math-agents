import OMAStatements.S_mo_494950

/-! Separate the surface area bound, thin-sheet approximation and exact
constructions. No assumption restricts the optimization to aligned rectangles. -/
namespace OMA.R_mo_494950_R1
open OMA.S_mo_494950

def H1 : Prop := ∀ n : ℕ, 0 < n → ∀ a ∈ feasible n, 6/(n:ℝ) ≤ a

def H2 : Prop := ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
  ∃ a ∈ feasible n, a < 6/(n:ℝ)+ε

def H3 : Prop := ∀ n : ℕ, 0 < n → (2 ∣ n ∨ 3 ∣ n ∨ ¬ Squarefree n) →
  6/(n:ℝ) ∈ feasible n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_494950.main := by
  intro h₁ h₂ h₃ n hn
  have bound : 6/(n:ℝ) ∈ lowerBounds (feasible n) := h₁ n hn
  have glb : IsGLB (feasible n) (6/(n:ℝ)) := by
    refine ⟨bound,?_⟩
    intro y hy
    by_contra! h
    obtain ⟨a,ha,hlt⟩ := h₂ n hn (y-6/(n:ℝ)) (sub_pos.mpr h)
    have := hy ha
    linarith
  refine ⟨glb,?_,fun hc => ⟨h₃ n hn hc,bound⟩⟩
  intro a
  constructor
  · intro h
    exact ⟨le_antisymm (glb.2 h.2) (bound h.1),h.1⟩
  · rintro ⟨rfl,ha⟩
    exact ⟨ha,bound⟩

end OMA.R_mo_494950_R1
