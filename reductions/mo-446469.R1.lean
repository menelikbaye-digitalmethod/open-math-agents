import OMAStatements.S_mo_446469
import Mathlib.NumberTheory.SumTwoSquares

namespace OMA.R_mo_446469_R1

def H1 : Prop := ∀ a : ℕ, 300 ≤ a → a < 65836 →
  ∃ x y z t : ℕ, 2*a+1 = x^2+y^2+z^4+t^4

def H2 : Prop := ∀ a : ℕ, 65836 ≤ a → ∃ z t r : ℕ,
  2*a+1 = r+z^4+t^4 ∧ ∀ q ∈ r.primeFactors, q % 4 = 3 → Even (padicValNat q r)

theorem main : H1 → H2 → type_of% @OMA.S_mo_446469.main := by
  intro low high a ha
  by_cases h : a < 65836
  · exact low a (by omega) h
  · obtain ⟨z,t,r,hr,hv⟩ := high a (by omega)
    obtain ⟨x,y,hxy⟩ := Nat.eq_sq_add_sq_iff.mpr hv
    exact ⟨x,y,z,t, hxy ▸ hr⟩

end OMA.R_mo_446469_R1
