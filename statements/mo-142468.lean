import Mathlib

/-!
# Reduction of weight from level one to level p modulo p

Source: https://mathoverflow.net/questions/142468
Credit: @romechenko

For odd primes the proposed weight drop is p-1, with congruence
measured on the q-expansions at infinity of width one. Coefficients
are rational numbers with denominators prime to p. At p=2 the
unrestricted statement fails: the weight-four Eisenstein series
has constant coefficient one, while the target weight is odd.
-/

namespace OMA.S_mo_142468

def level (N : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  ↑(CongruenceSubgroup.Gamma0 N)

def ReducesTo (p : ℕ) (z : ℂ) (r : ZMod p) : Prop :=
  ∃ a b : ℤ, (b : ZMod p) ≠ 0 ∧ z * (b : ℂ) = (a : ℂ) ∧
    r * (b : ZMod p) = (a : ZMod p)

def IsIntegralAt (p : ℕ) (f : UpperHalfPlane → ℂ) : Prop :=
  ∀ n : ℕ, ∃ r : ZMod p, ReducesTo p ((UpperHalfPlane.qExpansion 1 f).coeff n) r

def CongruentAt (p : ℕ) (f g : UpperHalfPlane → ℂ) : Prop :=
  ∀ n : ℕ, ∃ r : ZMod p,
    ReducesTo p ((UpperHalfPlane.qExpansion 1 f).coeff n) r ∧
      ReducesTo p ((UpperHalfPlane.qExpansion 1 g).coeff n) r

theorem main :
    (∀ (p : ℕ) (k : ℤ), p.Prime → 3 ≤ p → (p : ℤ) + 1 ≤ k →
      ∀ f : ModularForm (level 1) k, IsIntegralAt p f →
        ∃ g : ModularForm (level p) (k - ((p : ℤ) - 1)), CongruentAt p f g) ∧
    (∃ f : ModularForm (level 1) 4, IsIntegralAt 2 f ∧
      ¬ ∃ g : ModularForm (level 2) 3, CongruentAt 2 f g) := by
  sorry

end OMA.S_mo_142468
