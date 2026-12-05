import OMAStatements.S_oeis_a020700
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Ring

namespace OMA.R_oeis_a020700_R1

/-- Two linear primes and two quadratic values with equal prime-factor deficits. -/
def H1 : Prop :=
  {t : ℕ |
    let r := 24*t^2 + 44*t + 21
    let s := 24*t^2 + 42*t + 19
    (4*t+3).Prime ∧ (6*t+5).Prime ∧
      r + s.primeFactorsList.sum = s + r.primeFactorsList.sum}.Infinite

/-- Transfer a deficit match to the prime-factor sums of the two products. -/
def H2 : Prop :=
  ∀ a b r s : ℕ, a.Prime → b.Prime → 0 < r → 0 < s →
    a+r = b+s →
    r + s.primeFactorsList.sum = s + r.primeFactorsList.sum →
    (3*a*r).primeFactorsList.sum = (2*b*s).primeFactorsList.sum+1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a020700.main := by
  intro h₁ h₂
  let candidate (t : ℕ) := 3*(4*t+3)*(24*t^2+44*t+21)
  have hmono : StrictMono candidate := by
    intro a b hab
    have hlinear : 3*(4*a+3) < 3*(4*b+3) := by omega
    have hsquare : a^2 ≤ b^2 := Nat.pow_le_pow_left hab.le _
    have hquad : 24*a^2+44*a+21 ≤ 24*b^2+44*b+21 := by omega
    exact Nat.mul_lt_mul_of_lt_of_le hlinear hquad (by omega)
  exact (h₁.image hmono.injective.injOn).mono (by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨hp,hq,hdef⟩ := ht
    have hprod : candidate t+1 = 2*(6*t+5)*(24*t^2+42*t+19) := by
      dsimp [candidate]
      ring
    have hsum := h₂ _ _ _ _ hp hq (by omega) (by omega) (by ring) hdef
    change 1 ≤ candidate t ∧
      OMA.S_oeis_a020700.a075254 (candidate t) =
        OMA.S_oeis_a020700.a075254 (candidate t+1)
    refine ⟨?_, ?_⟩
    · dsimp [candidate]
      exact Nat.mul_pos (by omega) (by omega)
    unfold OMA.S_oeis_a020700.a075254
    rw [← hprod] at hsum
    change (candidate t).primeFactorsList.sum = (candidate t+1).primeFactorsList.sum+1 at hsum
    omega)

end OMA.R_oeis_a020700_R1
