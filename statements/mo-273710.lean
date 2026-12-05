import Mathlib

/-!
# MathOverflow 273710: Real symmetric operators in $\ell^p$, for $p\neq 2$

Source: https://mathoverflow.net/questions/273710
Credit: @YevhenDiachenko0

The post takes a bounded linear operator S on l^infty (complex sequences indexed by the naturals)
such that, for every p >= 1, S maps l^p into l^p and its restriction to l^p is a bounded operator
on l^p; S is symmetric, <S f, g> = <f, S g> for f in l^p, g in l^q, 1 <= p < infinity, with q the
conjugate exponent; and S commutes with complex conjugation. It observes that for p = 2 the
spectrum is real and asks: is the same true for p different from 2?  `main` states that it is:
for every p in [1, infinity] other than 2, the spectrum of the restriction of S to l^p is real.

Conventions. Sequences in l^p are elements of `lp (fun _ : ℕ => ℂ) p`; membership of a sequence
of l^infty in l^p is `Memℓp`. The restriction of S to l^p is a continuous linear map T on
`lp _ p` that agrees with S coordinatewise (T f n = S g n whenever g in l^infty is the same
sequence as f); the second hypothesis says such a T exists for every p >= 1 (this is the
boundedness of the restrictions), and the conclusion is about any such T. The usual pairing is the
bilinear one, the sum of f n * g n (since S commutes with conjugation, the sesquilinear pairing
gives an equivalent condition); conjugate exponents are p⁻¹ + q⁻¹ = 1 in `ℝ≥0∞`, so p = 1 goes
with q = infinity. The spectrum is the spectrum of T in the Banach algebra of bounded operators
on l^p, and real means that every point of it has imaginary part 0. The exponent p = infinity is
included, as in the post (it considers l^p for 1 <= p <= infinity); the answer does not hinge on
it (the claim already fails at p = 8).
-/

open scoped ENNReal

namespace OMA.S_mo_273710

theorem main :
    ∀ S : lp (fun _ : ℕ => ℂ) ∞ →L[ℂ] lp (fun _ : ℕ => ℂ) ∞,
      (∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : lp (fun _ : ℕ => ℂ) ∞,
        Memℓp (f : ℕ → ℂ) p → Memℓp (S f : ℕ → ℂ) p) →
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
        ∃ T : lp (fun _ : ℕ => ℂ) p →L[ℂ] lp (fun _ : ℕ => ℂ) p,
          ∀ (f : lp (fun _ : ℕ => ℂ) p) (g : lp (fun _ : ℕ => ℂ) ∞),
            (∀ n, g n = f n) → ∀ n, T f n = S g n) →
      (∀ p q : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → p⁻¹ + q⁻¹ = 1 →
        ∀ f g : lp (fun _ : ℕ => ℂ) ∞, Memℓp (f : ℕ → ℂ) p → Memℓp (g : ℕ → ℂ) q →
          ∑' n, S f n * g n = ∑' n, f n * S g n) →
      (∀ f g : lp (fun _ : ℕ => ℂ) ∞, (∀ n, g n = starRingEnd ℂ (f n)) →
        ∀ n, S g n = starRingEnd ℂ (S f n)) →
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ 2 →
        ∀ T : lp (fun _ : ℕ => ℂ) p →L[ℂ] lp (fun _ : ℕ => ℂ) p,
          (∀ (f : lp (fun _ : ℕ => ℂ) p) (g : lp (fun _ : ℕ => ℂ) ∞),
            (∀ n, g n = f n) → ∀ n, T f n = S g n) →
          ∀ z ∈ spectrum ℂ T, z.im = 0 := by
  sorry

end OMA.S_mo_273710
