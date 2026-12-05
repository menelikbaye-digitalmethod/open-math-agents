import Mathlib

/-!
# Dickson's (and Bunyakovsky's) conjecture with compositeness constraints

Source: https://math.stackexchange.com/questions/1054560/dicksons-and-bunyakovskys-conjecture-with-compositeness-constraints
Credit: @Aryan-Poonacha

Following the source, prescribe finitely many further forms to be composite,
disjoint from those required to be prime. For Dickson these are linear forms
with natural coefficients and positive slope (the example includes X).
For Bunyakovsky use nonconstant integer polynomials with positive leading
coefficient, equivalently those tending to positive infinity. Only the
polynomial required to be prime must be irreducible over the rationals.
Arbitrarily large positive integer inputs express infinitude in the naturals.
-/

namespace OMA.S_mse_1054560

open Polynomial Filter

def linearForm (f : ℤ[X]) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ f = C (a : ℤ) * X + C (b : ℤ)

def growing (f : ℤ[X]) : Prop :=
  Tendsto f.eval atTop atTop

def dicksonFamily (F : Finset ℤ[X]) : Prop := ∀ f ∈ F, linearForm f

def bunyakovskyFamily (F : Finset ℤ[X]) : Prop :=
  ∃ f : ℤ[X], F = {f} ∧ growing f ∧ Irreducible (f.map (Int.castRingHom ℚ))

def admissible (F : Finset ℤ[X]) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ x : ℤ, ∀ f ∈ F, ¬ (p : ℤ) ∣ f.eval x

def positivePrime (z : ℤ) : Prop := ∃ p : ℕ, p.Prime ∧ z = p

def realizes (F G : Finset ℤ[X]) (n : ℤ) : Prop :=
  (∀ f ∈ F, positivePrime (f.eval n)) ∧
    ∀ g ∈ G, 1 < g.eval n ∧ ¬ positivePrime (g.eval n)

def ordinary (family : Finset ℤ[X] → Prop) : Prop :=
  ∀ F, family F → admissible F → ∃ᶠ n : ℤ in atTop, realizes F ∅ n

def withComposites (family : Finset ℤ[X] → Prop) (form : ℤ[X] → Prop) : Prop :=
  ∀ F G, family F → admissible F → Disjoint F G → (∀ g ∈ G, form g) →
    ∃ᶠ n : ℤ in atTop, realizes F G n

theorem main :
    (ordinary dicksonFamily ↔ withComposites dicksonFamily linearForm) ∧
    (ordinary bunyakovskyFamily ↔ withComposites bunyakovskyFamily growing) := by
  sorry

end OMA.S_mse_1054560
