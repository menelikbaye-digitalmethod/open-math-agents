import OMAStatements.S_oeis_a391538

namespace OMA.R_oeis_a391538_R1

open OMA.S_oeis_a391538

/-- The proposed forcing number can be forced for every `n > 4`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n → (n + n * (n - 1) / 6) ∈ {t : ℕ | CanForce t (Finset.Icc 1 n) (fun _ => 0)}

/-- Every forcible number is bounded by the proposed forcing number for every `n > 4`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n → ∀ t ∈ {t : ℕ | CanForce t (Finset.Icc 1 n) (fun _ => 0)},
    t ≤ n + n * (n - 1) / 6

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391538.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a391538_R1
