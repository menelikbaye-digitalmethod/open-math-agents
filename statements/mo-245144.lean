import Mathlib

/-!
# Residues reached by permuting the coefficients of b₁sⁿ⁻¹ + ⋯ + bₙ

Source: https://mathoverflow.net/questions/245144
Credit: @MBMMurad

Setting: n ≥ 3, p a prime with n ∣ p - 1, residues a₁, ..., a₂ₙ₋₁ mod p in which each class
occurs at most n - 1 times, and s of multiplicative order n mod p. A "valid operation" puts n of
the aᵢ, in some order, into b₁sⁿ⁻¹ + b₂sⁿ⁻² + ⋯ + bₙ. The asker shows that the cyclic
rotations of one choice give either only 0 or n distinct classes, and asks whether one gets at
least n + 1 classes.

Reading: the asker's clarifying comment asks to take one subsequence b₁, ..., bₙ and permute its
coefficients so that the evaluations give n + 1 distinct classes. We state this positive answer:
some choice of n distinct positions (values may repeat) has at least n + 1 distinct values over
all orderings of the chosen entries. It implies the weaker reading in which different choices may
be combined. The asker proves the case n = 3.

`evalCoeffs s [b₁, ..., bₙ]` is the Horner evaluation b₁sⁿ⁻¹ + ⋯ + bₙ.
-/

namespace OMA.S_mo_245144

/-- The number of positions `i` with `a i = x`. -/
def multiplicity {m p : ℕ} (a : Fin m → ZMod p) (x : ZMod p) : ℕ :=
  (Finset.univ.filter fun i => a i = x).card

/-- `s` has multiplicative order exactly `n`. -/
def HasExactOrder {p : ℕ} (s : ZMod p) (n : ℕ) : Prop :=
  0 < n ∧ s ^ n = 1 ∧ ∀ k ∈ Finset.Ico 1 n, s ^ k ≠ 1

/-- `evalCoeffs s [b₁, ..., bₙ] = b₁ * s ^ (n - 1) + ⋯ + bₙ` (Horner's rule). -/
def evalCoeffs {p : ℕ} (s : ZMod p) (b : List (ZMod p)) : ZMod p :=
  b.foldl (fun acc c => acc * s + c) 0

/-- The classes obtained by evaluating all orderings of the coefficient list `b`. -/
def residues {p : ℕ} (s : ZMod p) (b : List (ZMod p)) : Finset (ZMod p) :=
  (b.permutations.map (evalCoeffs s)).toFinset

/-- Some choice of `n` of the `2n - 1` entries reaches at least `n + 1` classes when its
entries are permuted. -/
theorem main :
    ∀ (n p : ℕ), 3 ≤ n → p.Prime → n ∣ p - 1 →
      ∀ (a : Fin (2 * n - 1) → ZMod p) (s : ZMod p),
        (∀ x : ZMod p, multiplicity a x ≤ n - 1) →
        HasExactOrder s n →
        ∃ f : Fin n → Fin (2 * n - 1), Function.Injective f ∧
          n + 1 ≤ (residues s (List.ofFn fun i => a (f i))).card := by
  sorry

end OMA.S_mo_245144
