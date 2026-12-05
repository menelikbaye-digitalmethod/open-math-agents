import Mathlib

/-!
# OEIS A105876: primes for which -4 is a primitive root

Source: https://oeis.org/A105876
-- Credit: @max-otc

A105876 lists the primes for which -4 is a primitive root. Jianing Song comments (Oct 06 2026):
"On Artin's conjecture, the number of terms <= N is asymptotically equivalent to C*primepi(N),
where C = A005596 is Artin's constant."

Reading: "On Artin's conjecture" means "assuming Artin's conjecture", so `main` is an implication.
The source does not restate Artin's conjecture. The hypothesis used here is its standard
quantitative form (with Hooley's correction factors). Let `a` be an integer other than -1 that is
not a square. Let `h` be the largest exponent such that `a` is an `h`-th power, and write
`a = a₁ * a₂ ^ 2` with `a₁` squarefree. Then the number of primes `p ≤ N` having `a` as a
primitive root is asymptotically `δ * π(N)`, where
`A(h) = ∏_{q ∤ h} (1 - 1/(q(q-1))) * ∏_{q ∣ h} (1 - 1/(q-1))` (over primes `q`), and
`δ = A(h)` if `a₁ ≢ 1 (mod 4)`, while otherwise
`δ = A(h) * (1 - μ(|a₁|) * ∏_{q ∣ a₁, q ∣ h} 1/(q-2) * ∏_{q ∣ a₁, q ∤ h} 1/(q^2-q-1))`.

Conventions: `a` is a primitive root modulo a prime `p` when its residue in `ZMod p` has
multiplicative order exactly `p - 1`. Artin's constant (A005596) is
`∏_{q prime} (1 - 1/(q(q-1)))`. `primepi(N)` is `Nat.primeCounting N`, and the asymptotic
equivalence is `Asymptotics.IsEquivalent` along `Filter.atTop` over `N : ℕ`.
-/

namespace OMA.S_oeis_a105876

/-- `a` is a primitive root modulo `p` (used for prime `p`): the residue of `a` has
`a ^ (p - 1) = 1` and no smaller positive power equal to `1`. -/
def IsPrimRoot (a : ℤ) (p : ℕ) : Prop :=
  (a : ZMod p) ^ (p - 1) = 1 ∧ ∀ k ∈ Finset.Ico 1 (p - 1), (a : ZMod p) ^ k ≠ 1

instance (a : ℤ) (p : ℕ) : Decidable (IsPrimRoot a p) := by
  unfold IsPrimRoot
  infer_instance

/-- The number of primes `p ≤ N` for which `a` is a primitive root.
For `a = -4`, this is the number of terms of A105876 that are `≤ N`. -/
def count (a : ℤ) (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter (fun p => p.Prime ∧ IsPrimRoot a p)).card

/-- Artin's constant (A005596): the product over all primes `q` of `1 - 1/(q(q-1))`. -/
noncomputable def artinConstant : ℝ :=
  ∏' q : Nat.Primes, (1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1)))

/-- The factor `A(h)` in Artin's conjecture, where `h` is the maximal power exponent. -/
noncomputable def artinFactor (h : ℕ) : ℝ :=
  ∏' q : Nat.Primes,
    if (q : ℕ) ∣ h then 1 - 1 / (((q : ℕ) : ℝ) - 1)
    else 1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1))

/-- The conjectured density `δ`, in terms of the maximal power exponent `h` of `a`
and the squarefree part `a₁` of `a`. -/
noncomputable def artinDensity (h : ℕ) (a₁ : ℤ) : ℝ :=
  if a₁ % 4 = 1 then
    artinFactor h *
      (1 - (ArithmeticFunction.moebius a₁.natAbs : ℝ) *
        ∏ q ∈ a₁.natAbs.primeFactors,
          if q ∣ h then 1 / ((q : ℝ) - 2) else 1 / ((q : ℝ) ^ 2 - (q : ℝ) - 1))
  else artinFactor h

/-- Artin's primitive root conjecture, in quantitative form with correction factors. -/
def ArtinConjecture : Prop :=
  ∀ (a : ℤ) (h : ℕ) (a₁ a₂ : ℤ),
    a ≠ -1 → ¬ IsSquare a →
    (∃ b : ℤ, b ^ h = a) → (∀ k : ℕ, (∃ b : ℤ, b ^ k = a) → k ≤ h) →
    Squarefree a₁ → a = a₁ * a₂ ^ 2 →
    Asymptotics.IsEquivalent Filter.atTop (fun N : ℕ => (count a N : ℝ))
      (fun N : ℕ => artinDensity h a₁ * (Nat.primeCounting N : ℝ))

theorem main :
    ArtinConjecture →
      Asymptotics.IsEquivalent Filter.atTop (fun N : ℕ => (count (-4) N : ℝ))
        (fun N : ℕ => artinConstant * (Nat.primeCounting N : ℝ)) := by
  sorry

end OMA.S_oeis_a105876
