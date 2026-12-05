import Mathlib

/-!
# The projective monomial curve with the Frobenius number as last exponent

Source: https://mathoverflow.net/questions/514938
Credit: @strickvl

A degree-k monomial has weight z when its parameterization is t^z s^(dk-z).
The endpoint parameters X and W have weights 0 and d. In this domain they
form a homogeneous system of parameters. Cohen–Macaulayness is therefore
equivalent to W being regular modulo X, expressed by cancellation below.
For a Cohen–Macaulay ring its regularity is the last nonzero degree modulo
these linear parameters. The original ordering b < ab-a-b excludes a=2.
-/

namespace OMA.S_mo_514938

def Weight (a b d k z : ℕ) : Prop :=
  ∃ i j l : ℕ, i+j+l ≤ k ∧ z = a*i + b*j + d*l

def Cancellation (a b d : ℕ) : Prop :=
  ∀ k z : ℕ, Weight a b d k z → Weight a b d k (z+d) →
    ∃ l : ℕ, k = l+1 ∧ Weight a b d l z

def Survives (a b d k z : ℕ) : Prop :=
  Weight a b d k z ∧ ¬ ∃ l : ℕ, k = l+1 ∧
    (Weight a b d l z ∨ ∃ u : ℕ, z = u+d ∧ Weight a b d l u)

def InSemigroup (a b d z : ℕ) : Prop :=
  ∃ i j l : ℕ, z = a*i + b*j + d*l

theorem main : ∀ a b : ℕ, 2 ≤ a → a < b → a.Coprime b →
    let d := a*b-a-b
    b < d →
    (¬ Cancellation a b d ↔ a = 2) ∧
    IsGreatest {k : ℕ | ∃ z : ℕ, Survives a b d k z} (a+b-5) ∧
    ∃ p : ℕ, p.Prime ∧ InSemigroup a b d p ∧
      ¬ ∃ u : ℕ, p = u+d ∧ InSemigroup a b d u := by
  sorry

end OMA.S_mo_514938
