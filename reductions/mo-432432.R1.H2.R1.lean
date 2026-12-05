import OMAReductions.R_mo_432432_R1
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.Linarith

/-!
# The square branch of the powerful-value problem

In the reduction by @mwiederrecht the remaining square equation is
(2u)² − 3(2k−1)² = 1. The fundamental unit 2+√3 generates its positive
Pell solutions. Even powers have an odd real coordinate, so only odd
powers occur. Writing X_m + Y_m√3 = (2+√3)^m, the two signed candidates
are X_m Y_(m+1) and −X_(m+1) Y_m. They have consecutive absolute values.

The finite step checks both signs at indices 0 through 499. The other
two steps ask for a prime of valuation one on each remaining branch.
The cross-product identity below shows that the two factors on either
branch have no common odd divisor greater than one.
-/

-- Credit: @csjune
namespace OMA.R_mo_432432_R1_H2_R1
open Pell Pell.Solution₁

theorem adjacent (a : Solution₁ 3) (hx : a.x = 2) (hy : a.y = 1) (m : ℕ) :
    (a^m).x * (a^(m+1)).y - (a^(m+1)).x * (a^m).y = 1 := by
  simp only [pow_succ, x_mul, y_mul, hx, hy]
  nlinarith [(a^m).prop]

theorem parametrization (a : Solution₁ 3) (hx : a.x = 2) (hy : a.y = 1)
    {k : ℤ} {u : ℕ} (square : 3*k^2 - 3*k + 1 = (u : ℤ)^2) :
    ∃ m : ℕ, k = (a^m).x * (a^(m+1)).y ∨ k = -((a^(m+1)).x * (a^m).y) := by
  have fund : IsFundamental a := ⟨by omega, by omega, fun h => by omega⟩
  have pell : (2*(u : ℤ))^2 - 3*|2*k-1|^2 = 1 := by
    rw [sq_abs]
    nlinarith [square]
  let b := Solution₁.mk _ _ pell
  have xpos : 0 < (2*(u : ℤ)) := by
    by_contra h
    have hu : (u : ℤ) = 0 := by omega
    rw [hu] at pell
    nlinarith [sq_nonneg |2*k-1|]
  obtain ⟨n, hn⟩ := fund.eq_pow_of_nonneg (a := b) xpos (abs_nonneg _)
  have bx := congrArg Solution₁.x hn
  have byval := congrArg Solution₁.y hn
  change 2*(u : ℤ) = (a^n).x at bx
  change |2*k-1| = (a^n).y at byval
  let m := n/2
  have odd : n = m + (m+1) := by
    by_contra he
    have twice : n = m+m := by
      change n ≠ n/2 + (n/2+1) at he
      change n = n/2 + n/2
      omega
    have twice_x : (a^(m+m)).x = 1+6*(a^m).y^2 := by
      rw [pow_add, x_mul]
      nlinarith [(a^m).prop]
    rw [twice, twice_x] at bx
    omega
  refine ⟨m, ?_⟩
  rw [odd, pow_add, y_mul] at byval
  have det := adjacent a hx hy m
  rw [mul_comm (a^m).y] at byval
  rcases abs_choice (2*k-1) with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- A common divisor of either pair of factors divides two. -/
theorem cross_trace (a : Solution₁ 3) (hx : a.x = 2) (hy : a.y = 1) (m : ℕ) :
    (a^m).x * (a^(m+1)).x - 3 * (a^m).y * (a^(m+1)).y = 2 := by
  simp only [pow_succ, x_mul, y_mul, hx, hy]
  nlinarith [(a^m).prop]

/-- Certify the 500 initial indices for both signs. -/
def H1 : Prop :=
  ∀ a : Pell.Solution₁ 3, a.x = 2 → a.y = 1 → ∀ m : ℕ, m < 500 → ∀ k : ℤ,
    (k = (a^m).x * (a^(m+1)).y ∨ k = -((a^(m+1)).x * (a^m).y)) →
    k ≠ 0 → k ≠ 1 → k ≠ 8 →
    ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ (p : ℤ) ∣ k ∧ ¬ (p : ℤ)^2 ∣ k

/-- Find a prime of valuation one on the positive tail. -/
def H2 : Prop :=
  ∀ a : Pell.Solution₁ 3, a.x = 2 → a.y = 1 → ∀ m : ℕ, 500 ≤ m →
    let k := (a^m).x * (a^(m+1)).y
    ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ (p : ℤ) ∣ k ∧ ¬ (p : ℤ)^2 ∣ k

/-- Find a prime of valuation one on the negative tail. -/
def H3 : Prop :=
  ∀ a : Pell.Solution₁ 3, a.x = 2 → a.y = 1 → ∀ m : ℕ, 500 ≤ m →
    let k := -((a^(m+1)).x * (a^m).y)
    ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ (p : ℤ) ∣ k ∧ ¬ (p : ℤ)^2 ∣ k

theorem main : H1 → H2 → H3 → OMA.R_mo_432432_R1.H2 := by
  intro first plus minus k zero one eight powerful ⟨u,square⟩
  let a : Pell.Solution₁ 3 := Pell.Solution₁.mk 2 1 (by decide)
  obtain ⟨m, branches⟩ := parametrization a rfl rfl square
  have witness : ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ (p : ℤ) ∣ k ∧ ¬ (p : ℤ)^2 ∣ k := by
    rcases lt_or_ge m 500 with small | large
    · exact first a rfl rfl m small k branches zero one eight
    · rcases branches with rfl | rfl
      · exact plus a rfl rfl m large
      · exact minus a rfl rfl m large
  obtain ⟨p,prime,other,div,once⟩ := witness
  exact once (powerful p prime other div)

end OMA.R_mo_432432_R1_H2_R1
