import OMAStatements.S_wp_earth_moon_problem

namespace OMA.R_wp_earth_moon_problem_R1

open OMA.S_wp_earth_moon_problem

/-- Some finite biplanar graph has chromatic number `11`. -/
def H1 : Prop :=
  11 ∈ {k : ℕ∞ | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    IsBiplanar G ∧ G.chromaticNumber = k}

/-- Every finite biplanar graph has chromatic number at most `11`. -/
def H2 : Prop :=
  ∀ k ∈ {k : ℕ∞ | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    IsBiplanar G ∧ G.chromaticNumber = k}, k ≤ 11

theorem main : H1 → H2 → type_of% @OMA.S_wp_earth_moon_problem.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_wp_earth_moon_problem_R1
