import Mathlib

/-!
# MathOverflow 506709 — Are all Rajah loops elementary?

Source: https://mathoverflow.net/questions/506709
Credit: @Andyi955

A loop `X` is called *elementary* if every element of `X` is contained in a cyclic subgroup of
prime order.

In A. Rajah (2001), *Moufang loops of odd order pq^3*, J. Algebra 235 (1), 66-93 (see also
W. L. Chee and A. Rajah, Loops '11), for any odd primes `p, q` with `p ∣ q - 1`, any integer `μ`
with `μ ^ p ≡ 1 [ZMOD q]` and `μ ≢ 1 [ZMOD q]`, and any integer `φ` satisfying either `p = 3` or
`φ * (μ - 1) ≡ -2 [ZMOD q]`, Andrew Rajah constructed a non-associative Moufang loop
`Rajah(p, q, μ, φ)` of order `p * q ^ 3` on `ZMod p × ZMod q × ZMod q × ZMod q` (representing
`x ^ α · y ^ β z ^ γ k ^ δ`) with multiplication:
- `α(1, 2) = α₁ + α₂` in `ZMod p`,
- `β(1, 2) = β₁ * μ ^ ((p - 1) * α₂) + β₂` in `ZMod q`,
- `γ(1, 2) = γ₁ * μ ^ ((p - 1) * α₂) + γ₂` in `ZMod q`,
- `δ(1, 2) = δ₁ * μ ^ α₂ + δ₂ + φ * β₂ * γ₁ * μ ^ ((p - 1) * α₂)
    + (β₁ * γ₁ * (μ ^ α₂ - μ ^ ((p - 2) * α₂))
      + (β₁ * γ₂ - β₂ * γ₁) * (μ ^ (α₁ + α₂) - μ ^ ((p - 1) * α₂))) * (μ - 1)⁻¹` in `ZMod q`.

## Encoding

* `RajahElem p q` is the underlying set `ZMod p × ZMod q × ZMod q × ZMod q`, with identity
  `rajahOne p q := (0, 0, 0, 0)` and binary operation `rajahMul p q μ φ`.
* `IsElementary mul one` asserts that every element `x` lies in the image of an injective
  homomorphism `emb : (ZMod r, +, 0) → (X, mul, one)` for some prime `r`, which is equivalent to
  every element being contained in a cyclic subgroup (associative subloop) of prime order.
-/

namespace OMA.S_mo_506709

/-- Underlying set of the Rajah loop `Rajah(p, q, μ, φ)` of order `p * q ^ 3`,
representing `x ^ α · y ^ β z ^ γ k ^ δ`. -/
abbrev RajahElem (p q : ℕ) : Type :=
  ZMod p × ZMod q × ZMod q × ZMod q

/-- The identity element `(0, 0, 0, 0)` of the Rajah loop `Rajah(p, q, μ, φ)`. -/
def rajahOne (p q : ℕ) : RajahElem p q :=
  (0, 0, 0, 0)

/-- The multiplication operation of Andrew Rajah's Moufang loop `Rajah(p, q, μ, φ)` of order
`p * q ^ 3`. -/
def rajahMul (p q : ℕ) (μ φ : ℤ) (e₁ e₂ : RajahElem p q) : RajahElem p q :=
  let (α₁, β₁, γ₁, δ₁) := e₁
  let (α₂, β₂, γ₂, δ₂) := e₂
  let m : ZMod q := (μ : ZMod q)
  let f : ZMod q := (φ : ZMod q)
  ( α₁ + α₂,
    β₁ * m ^ ((p - 1) * α₂.val) + β₂,
    γ₁ * m ^ ((p - 1) * α₂.val) + γ₂,
    δ₁ * m ^ α₂.val + δ₂
      + f * β₂ * γ₁ * m ^ ((p - 1) * α₂.val)
      + (β₁ * γ₁ * (m ^ α₂.val - m ^ ((p - 2) * α₂.val))
         + (β₁ * γ₂ - β₂ * γ₁) * (m ^ (α₁.val + α₂.val) - m ^ ((p - 1) * α₂.val)))
        * (m - 1)⁻¹ )

/-- A unital magma `(X, mul, one)` is *elementary* if every element is contained in a cyclic
subgroup of prime order, i.e., lies in the image of an injective homomorphism from `(ZMod r, +, 0)`
for some prime `r`. -/
def IsElementary {X : Type*} (mul : X → X → X) (one : X) : Prop :=
  ∀ x : X, ∃ r : ℕ, r.Prime ∧
    ∃ emb : ZMod r → X,
      Function.Injective emb ∧
      emb 0 = one ∧
      (∀ i j : ZMod r, mul (emb i) (emb j) = emb (i + j)) ∧
      ∃ i : ZMod r, emb i = x

/-- **MathOverflow 506709**: Every Rajah loop `Rajah(p, q, μ, φ)` is elementary. -/
theorem main :
    ∀ (p q : ℕ) (μ φ : ℤ),
      p.Prime → q.Prime → p ≠ 2 → q ≠ 2 → p ∣ q - 1 →
      (μ : ZMod q) ^ p = 1 → (μ : ZMod q) ≠ 1 →
      (p = 3 ∨ (φ : ZMod q) * ((μ : ZMod q) - 1) = -2) →
      IsElementary (rajahMul p q μ φ) (rajahOne p q) := by
  sorry

end OMA.S_mo_506709
