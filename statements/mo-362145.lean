import Mathlib

/-!
# Distribution of greatest common divisors of polynomial values in a box

Source: https://mathoverflow.net/questions/362145
Credit: @romechenko

For fixed polynomials the probability of a positive gcd is a product
of exact local valuation probabilities. The fraction of pairs with
gcd greater than X squared tends to zero. The same tail estimate
holds uniformly for the two varying specializations of a fixed
binary form of full degree in the first variable.
-/

open Filter Polynomial
open scoped Topology

namespace OMA.S_mo_362145

noncomputable def box (X : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(X : ℤ)) (X : ℤ)).product (Finset.Icc (-(X : ℤ)) (X : ℤ))

def valueGcd (f g : ℤ[X]) (a : ℤ × ℤ) : ℕ :=
  Int.gcd (f.eval a.1) (g.eval a.2)

noncomputable def frequency (X : ℕ) (P : ℤ × ℤ → Prop) : ℝ := by
  classical
  exact ((box X |>.filter P).card : ℝ) / (2 * (X : ℝ) + 1) ^ 2

noncomputable def rootFrequency (f : ℤ[X]) (q : ℕ) : ℝ :=
  ((Finset.univ.filter (fun a : Fin q => (q : ℤ) ∣ f.eval (a.val : ℤ))).card : ℝ) / q

noncomputable def localMass (f g : ℤ[X]) (d p : ℕ) : ℝ :=
  let e := d.factorization p
  rootFrequency f (p ^ e) * rootFrequency g (p ^ e) -
    rootFrequency f (p ^ (e + 1)) * rootFrequency g (p ^ (e + 1))

noncomputable def specialize {r : ℕ} (c : Fin (r + 1) → ℤ) (a : ℤ) : ℤ[X] :=
  ∑ i : Fin (r + 1), C (c i * a ^ (r - i.val)) * Polynomial.X ^ i.val

theorem main :
    (∀ (f g : ℤ[X]) (r : ℕ), 3 ≤ r → f.natDegree = r → g.natDegree = r →
      IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)) →
      (∀ d : ℕ, 0 < d →
        Tendsto (fun X : ℕ => frequency X (fun a => valueGcd f g a = d))
          atTop (𝓝 (∏' p : {p : ℕ // p.Prime}, localMass f g d p.val))) ∧
      Tendsto (fun X : ℕ => frequency X (fun a => X ^ 2 < valueGcd f g a)) atTop (𝓝 0)) ∧
    (∀ (r : ℕ) (c : Fin (r + 1) → ℤ), 3 ≤ r → c (Fin.last r) ≠ 0 →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
        ∀ a b : ℤ, a ≠ b → |a| ≤ (X : ℤ) → |b| ≤ (X : ℤ) →
          frequency X (fun z => X ^ 2 < valueGcd (specialize c a) (specialize c b) z) < ε) := by
  sorry

end OMA.S_mo_362145
