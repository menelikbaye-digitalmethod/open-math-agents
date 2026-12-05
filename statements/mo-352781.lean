import Mathlib

/-! # Relations between spectral parameters of automorphic representations
Source: https://mathoverflow.net/questions/352781 -/

namespace OMA.S_mo_352781

def localCoeff (a b : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), a ^ j * b ^ (n - j)

def sameValues (a b x y : ℂ) : Set ℂ :=
  {z | ∃ u v s t : ℂ, ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ∧
    ((s = x ∧ t = y) ∨ (s = y ∧ t = x)) ∧ z = u * s + v * t}

def twistedValues (a b x y : ℂ) (r s : ℕ) : Set ℂ :=
  {z | ∃ u v w t : ℂ, ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ∧
    ((w = x ∧ t = y) ∨ (w = y ∧ t = x)) ∧ z = u ^ r * t ^ s + w ^ r * v ^ s}

theorem main :
    ∀ (c : ℕ → ℂ) (p q : ℕ), p.Prime → q.Prime → p ≠ q →
    ∀ (a b x y : ℂ), a * b = 1 → x * y = 1 →
    (∀ n, c (p ^ n) = localCoeff a b n) →
    (∀ n, c (q ^ n) = localCoeff x y n) →
    (∀ m n, c (p ^ m * q ^ n) = c (p ^ m) * c (q ^ n)) →
    ((∀ n, a ^ (n + 2) + b ^ (n + 2) = c (p ^ (n + 2)) - c (p ^ n)) ∧
     (∀ n, x ^ (n + 2) + y ^ (n + 2) = c (q ^ (n + 2)) - c (q ^ n)) ∧
     (c p = a + b ∧ c q = x + y) ∧
     (sameValues a b x y = {z | z ^ 2 - c (p * q) * z + (c p ^ 2 + c q ^ 2 - 4) = 0}) ∧
     ((∀ z ∈ sameValues a b x y, ∀ w ∈ sameValues a b x y, z = w) ↔ a = b ∨ x = y) ∧
     (∀ r s, twistedValues a b x y r s =
       {a ^ r * y ^ s + x ^ r * b ^ s, b ^ r * y ^ s + x ^ r * a ^ s,
        a ^ r * x ^ s + y ^ r * b ^ s, b ^ r * x ^ s + y ^ r * a ^ s}) ∧
     (∀ r, twistedValues a b x y r r =
       {z | z ^ 2 - (a ^ r + b ^ r) * (x ^ r + y ^ r) * z +
         ((a ^ r + b ^ r) ^ 2 + (x ^ r + y ^ r) ^ 2 - 4) = 0})) := by sorry

end OMA.S_mo_352781
