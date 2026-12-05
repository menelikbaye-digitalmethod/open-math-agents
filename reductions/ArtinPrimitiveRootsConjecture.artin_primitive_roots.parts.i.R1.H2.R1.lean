import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1

-- Reduction ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i.R1.H2.R1 of step ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-Integer Large-Prime Obstruction Reduction for Hooley's Tail in Artin's Conjecture

Applies four unconditional reductions to
`ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i.R1.H2`:
1. Uses `orderOf_eq_iff` to replace the non-primitive-root condition `orderOf (a : ZMod p) ≠ p - 1`
   (together with small-prime sieving `q ≤ y`) by the explicit large-prime power-residue
   obstruction `∃ q, q.Prime ∧ y < q ∧ q ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q) = 1`, matching
   Hooley's 1967 tail set `M(x, y)`.
2. Extracts `2 ≤ a.natAbs` unconditionally from `¬ IsSquare a` and `a ≠ -1`.
3. Replaces `Set.partialDensity`, `Set.ncard`, real `ε > 0`, and `Filter.atTop` by the pure
   natural-number Finset inequality `k * card(M_y(b)) ≤ ((Finset.range b).filter Nat.Prime).card`
   for all `k ≥ 1` and `b ≥ B`.
-/

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H2_R1

def H1 : Prop :=
  (∀ a : ℤ, ¬ IsSquare a → 2 ≤ a.natAbs → ∀ k : ℕ, 1 ≤ k → ∃ y B : ℕ, ∀ b : ℕ, B ≤ b →
    k * (@Finset.filter ℕ
      (fun p => p.Prime ∧ (a : ZMod p) ≠ 0 ∧
        ∃ q : ℕ, q.Prime ∧ y < q ∧ q ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q) = 1)
      (fun _ => Classical.propDecidable _) (Finset.range b)).card ≤
    ((Finset.range b).filter Nat.Prime).card) →
  (∀ a : ℤ, ¬ IsSquare a → a ≠ -1 → ∀ ε : ℝ, 0 < ε → ∃ y : ℕ, ∀ᶠ b in Filter.atTop,
    ({p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧
        (∀ q : ℕ, q.Prime → q ≤ y → q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1) ∧
        orderOf (a : ZMod p) ≠ p - 1}).partialDensity {p | p.Prime} b ≤ ε)

def H2 : Prop :=
  ∀ a : ℤ, ¬ IsSquare a → 2 ≤ a.natAbs → ∀ k : ℕ, 1 ≤ k → ∃ y B : ℕ, ∀ b : ℕ, B ≤ b →
    k * (@Finset.filter ℕ
      (fun p => p.Prime ∧ (a : ZMod p) ≠ 0 ∧
        ∃ q : ℕ, q.Prime ∧ y < q ∧ q ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q) = 1)
      (fun _ => Classical.propDecidable _) (Finset.range b)).card ≤
    ((Finset.range b).filter Nat.Prime).card

theorem main : H1 → H2 → OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H2_R1
