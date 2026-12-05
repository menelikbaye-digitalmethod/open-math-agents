import Mathlib

/-!
# Binary operation approximating addition on $2^\omega$

Source: https://mathoverflow.net/questions/414738
Credit: @faddat

The question defines three operations on `2^ω` (functions `ω → {0,1}`):

* the shift `≪ 1`: `f ↦ s(f)` where `s(f)(0) = 0` and `s(f)(n+1) = f(n)`;
* `⊕`: `(f ⊕ g)(n) = f(n) + g(n)` modulo 2 (bitwise XOR);
* `∧`: `(f ∧ g)(n) = inf {f(n), g(n)}` (bitwise AND);

and then `+' : 2^ω × 2^ω → 2^ω` by `(a, b) ↦ (a ⊕ b) ⊕ ((a ∧ b) ≪ 1)`.

Question (quoted): Is there an uncountable subset `S ⊆ 2^ω` such that `S` is closed under `+'`,
and `+'` restricted to `S` is associative?

Formalisation choices. `2^ω` is modelled as `ℕ → Bool`; XOR is `xor`, AND is `&&`.
`shift` is the operation `≪ 1` and `padd` is the operation `+'`, exactly as defined in the
question. `main` asserts the existence of a subset `S` that is not countable, closed under
`padd`, and on which `padd` is associative (for all `a b c ∈ S`,
`(a +' b) +' c = a +' (b +' c)`).
-/

namespace OMA.S_mo_414738

/-- The shift `≪ 1`: `shift f 0 = 0` and `shift f (n+1) = f n`. -/
def shift (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => f n

/-- The operation `+'`: `a +' b = (a ⊕ b) ⊕ ((a ∧ b) ≪ 1)`. -/
def padd (a b : ℕ → Bool) : ℕ → Bool :=
  fun n => xor (xor (a n) (b n)) (shift (fun k => a k && b k) n)

/-- There is an uncountable subset of `2^ω` closed under `+'` on which `+'` is associative. -/
theorem main : ∃ S : Set (ℕ → Bool), ¬ S.Countable ∧
    (∀ a ∈ S, ∀ b ∈ S, padd a b ∈ S) ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, padd (padd a b) c = padd a (padd b c)) := by
  sorry

end OMA.S_mo_414738
