import Mathlib

/-!
# Selecting dense diagonals in `𝕋²`

Source: https://mathoverflow.net/questions/188359

Let `p` be a prime number and let `G = ⋃ n : ℕ, { exp (k * 2 * π * i / p ^ n) | k ∈ ℤ }`
be the Prüfer `p`-group inside the unit circle `𝕋`. For homomorphisms `f, g : G → G`,
let `H_{f,g} = { (f x, g x) | x ∈ G }`. Question: are there homomorphisms `f, g : G → G`
such that `H_{f,g}` is dense in `𝕋 × 𝕋`, and how can all such pairs `(f, g)` be
characterized?

## Statement

We model `𝕋` by Mathlib's `Circle` (`Submonoid.unitSphere ℂ`), and `G` as the subgroup
`pruferSubgroup p : Subgroup Circle` of elements `z` satisfying
`(z : ℂ) = Complex.exp (k * (2 * Real.pi * Complex.I / p ^ n))` for some `n : ℕ` and
`k : ℤ`. The theorem asserts both:
1. Existence of `f, g : pruferSubgroup p →* pruferSubgroup p` with `Dense (imagePair f g)`.
2. Exact characterization: `Dense (imagePair f g)` holds if and only if `(f, g)` satisfies no
   nontrivial integer multiplicative relation `∀ x, (f x : Circle) ^ a * (g x : Circle) ^ b = 1`
   with `(a, b) ≠ (0, 0)` (equivalently, the corresponding `p`-adic integers are `ℤ`-linearly
   independent).
-/

namespace OMA.S_mo_188359

/-- The Prüfer `p`-group inside `Circle`, consisting of all `exp (k * 2πi / p ^ n)`
for `n : ℕ` and `k : ℤ`. -/
noncomputable def pruferSubgroup (p : ℕ) : Subgroup Circle where
  carrier := {z : Circle |
    ∃ (n : ℕ) (k : ℤ), (z : ℂ) = Complex.exp (k * (2 * Real.pi * Complex.I / (p : ℂ) ^ n))}
  one_mem' := ⟨0, 0, by simp⟩
  mul_mem' := by
    rintro z₁ z₂ ⟨n₁, k₁, h₁⟩ ⟨n₂, k₂, h₂⟩
    rcases eq_or_ne p 0 with rfl | hp
    · refine ⟨1, 0, ?_⟩
      have hz : ∀ (n : ℕ) (k : ℤ),
          Complex.exp (↑k * (2 * ↑Real.pi * Complex.I / ((0 : ℕ) : ℂ) ^ n)) = 1 := by
        intro n k
        rcases eq_or_ne n 0 with rfl | hn
        · simp only [Nat.cast_zero, pow_zero, div_one]
          exact Complex.exp_int_mul_two_pi_mul_I k
        · simp [zero_pow hn]
      rw [Circle.coe_mul, h₁, h₂, hz, hz, mul_one]
      simp
    · have hpℂ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
      refine ⟨max n₁ n₂, k₁ * (p : ℤ) ^ (max n₁ n₂ - n₁) + k₂ * (p : ℤ) ^ (max n₁ n₂ - n₂), ?_⟩
      rw [Circle.coe_mul, h₁, h₂, ← Complex.exp_add]
      congr 1
      have hpow1 : (p : ℂ) ^ (max n₁ n₂) = (p : ℂ) ^ n₁ * (p : ℂ) ^ (max n₁ n₂ - n₁) := by
        rw [← pow_add, Nat.add_sub_of_le (le_max_left n₁ n₂)]
      have hpow2 : (p : ℂ) ^ (max n₁ n₂) = (p : ℂ) ^ n₂ * (p : ℂ) ^ (max n₁ n₂ - n₂) := by
        rw [← pow_add, Nat.add_sub_of_le (le_max_right n₁ n₂)]
      push_cast
      have hpn1 : (p : ℂ) ^ n₁ ≠ 0 := pow_ne_zero n₁ hpℂ
      have hpn2 : (p : ℂ) ^ n₂ ≠ 0 := pow_ne_zero n₂ hpℂ
      have hpd1 : (p : ℂ) ^ (max n₁ n₂ - n₁) ≠ 0 := pow_ne_zero _ hpℂ
      have hpd2 : (p : ℂ) ^ (max n₁ n₂ - n₂) ≠ 0 := pow_ne_zero _ hpℂ
      rw [add_mul]
      congr 1
      · rw [hpow1]; field_simp
      · rw [hpow2]; field_simp
  inv_mem' := by
    rintro z ⟨n, k, h⟩
    refine ⟨n, -k, ?_⟩
    rw [Circle.coe_inv, h, ← Complex.exp_neg]
    congr 1
    push_cast
    ring

/-- The diagonal-image subset `H_{f,g} = { (f x, g x) | x ∈ G }` in `Circle × Circle`. -/
def imagePair {p : ℕ} (f g : pruferSubgroup p →* pruferSubgroup p) : Set (Circle × Circle) :=
  {y : Circle × Circle | ∃ x : pruferSubgroup p, y = ((f x : Circle), (g x : Circle))}

/-- **MathOverflow 188359**: For every prime `p`, there exist endomorphisms `f, g` of the
Prüfer `p`-group `G ⊆ 𝕋` whose diagonal image `H_{f,g}` is dense in `𝕋 × 𝕋`, and
`H_{f,g}` is dense in `𝕋 × 𝕋` if and only if `f` and `g` satisfy no nontrivial relation
`(f x) ^ a * (g x) ^ b = 1` for all `x ∈ G` with `(a, b) ∈ ℤ² \ {(0, 0)}`. -/
theorem main :
    ∀ (p : ℕ), Nat.Prime p →
      (∃ f g : pruferSubgroup p →* pruferSubgroup p, Dense (imagePair f g)) ∧
      (∀ f g : pruferSubgroup p →* pruferSubgroup p,
        Dense (imagePair f g) ↔
          ∀ a b : ℤ, (∀ x : pruferSubgroup p, (f x : Circle) ^ a * (g x : Circle) ^ b = 1) →
            a = 0 ∧ b = 0) := by
  sorry

end OMA.S_mo_188359
