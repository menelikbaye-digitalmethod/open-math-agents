import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi

/-!
# Binary word encoding into double length with circular discrepancy greater than 2

Source: https://mathoverflow.net/questions/488814

For an `s`-bit binary word `x`, let `W(x)` denote its Hamming weight (the number of `1` bits),
let `R^k(x)` denote the left circular shift (bitwise rotation) of `x` by `k` positions, and let
`a ⊕ b` denote bitwise exclusive-or. Define the circular discrepancy (minimum Hamming distance
over all circular shifts) between two `s`-bit words `a` and `b` by
`f(a, b) = min_{0 ≤ k < s} W(a ⊕ R^k(b))`.

The question asks for a generalized construction, valid for every integer `m ≥ 8`, of an injective
function `g : {0, 1}^m → {0, 1}^{2m}` such that for all distinct `x₁ ≠ x₂`,
`f(g(x₁), g(x₂)) > 2`.

Conventions:
* An `s`-bit binary word is represented as a function `Fin s → Bool`.
* Left bitwise rotation `R^k` shifts index `i` to `(i + k) mod s`.
* `main` asserts the existence of such an injective encoding `g` for every `m ≥ 8` (omitting the
  informal computational efficiency desideratum; a disproof of `main` therefore rules out any such
  function, efficient or not).
-/

namespace OMA.S_mo_488814

/-- Number of `true` bits (Hamming weight) in an `s`-bit binary word. -/
def weight {s : ℕ} (x : Fin s → Bool) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

/-- Left circular shift (bitwise rotation) of an `s`-bit word by `k` positions. -/
def rot {s : ℕ} (k : ℕ) (x : Fin s → Bool) : Fin s → Bool :=
  fun i => x ⟨(i.val + k) % s, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- Bitwise exclusive-or of two `s`-bit words. -/
def bxor {s : ℕ} (a b : Fin s → Bool) : Fin s → Bool :=
  fun i => xor (a i) (b i)

/-- Circular Hamming discrepancy `f(a, b) = min_{0 ≤ k < s} W(a ⊕ R^k(b))`. -/
def circDist {s : ℕ} (hs : 0 < s) (a b : Fin s → Bool) : ℕ :=
  (Finset.univ.image (fun k : Fin s => weight (bxor a (rot k.val b)))).min'
    (Finset.image_nonempty.mpr ⟨⟨0, hs⟩, Finset.mem_univ _⟩)

/-- For every `m ≥ 8`, does there exist an injective map `g : {0, 1}^m → {0, 1}^{2m}` such that
any two distinct `m`-bit words map to `2m`-bit words with circular discrepancy strictly greater
than `2`? -/
theorem main :
    ∀ (m : ℕ) (hm : 8 ≤ m),
      ∃ g : (Fin m → Bool) → (Fin (2 * m) → Bool),
        Function.Injective g ∧
        ∀ x₁ x₂ : Fin m → Bool, x₁ ≠ x₂ →
          2 < circDist (by omega) (g x₁) (g x₂) := by
  sorry

end OMA.S_mo_488814
