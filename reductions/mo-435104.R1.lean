import OMAStatements.S_mo_435104

namespace OMA.R_mo_435104_R1

open OMA.S_mo_435104

/-- The harmonic-number formula for the entries. -/
def H1 : Prop :=
  ∀ (n k : ℕ), 0 < k → entries n k = ((k*H n k + H n (k-1) : ℕ) : ℚ)

/-- The Stirling-number formula at indices `2^r - 1`. -/
def H2 : Prop :=
  ∀ (r k : ℕ), 0 < k → entries (2^r-1) k = Nat.stirlingSecond (r+2) k

theorem main : H1 → H2 → type_of% @OMA.S_mo_435104.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_435104_R1
