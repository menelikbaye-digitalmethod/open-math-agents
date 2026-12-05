import OMAStatements.S_oeis_a087982

namespace OMA.R_oeis_a087982_R1

open OMA.S_oeis_a087982

/-- The Kraüter matrix permanent is attained as a nonzero-determinant sign-matrix permanent. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → (kraeuterMatrix n).permanent ∈
    {p : ℤ | ∃ A : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A.det ≠ 0 ∧ A.permanent = p}

/-- Every nonzero-determinant sign-matrix permanent is at most the Kraüter matrix permanent. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ p ∈
    {p : ℤ | ∃ A : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A.det ≠ 0 ∧ A.permanent = p},
    p ≤ (kraeuterMatrix n).permanent

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087982.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a087982_R1
