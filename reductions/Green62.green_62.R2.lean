import FormalConjectures.GreensOpenProblems.«62»

/-!
# Prime powers in modular product classes

For each nonzero residue, division into that residue pairs each first factor
with its unique partner. Discarding proper prime powers in either coordinate
costs at most twice their total number below the modulus.
-/
-- Credit: @GodParticle72774

namespace OMA.R_Green62_green_62_R2

open Filter

/-- A uniform lower bound for the number of prime-power representations. -/
def H1 : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ x : ℕ, 1 ≤ x ∧ x < p →
    let powers := (Finset.range p).filter IsPrimePow
    let partner := fun a : ℕ => ((x : ZMod p) * (a : ZMod p)⁻¹).val
    2 * (p.sqrt * Nat.log 2 p) < (powers.filter fun a => partner a ∈ powers).card

/-- Count proper prime powers by their bases up to the square root and their exponents. -/
def H2 : Prop :=
  ∀ p : ℕ, let powers := (Finset.range p).filter IsPrimePow
    (powers.filter fun a => ¬a.Prime).card ≤ p.sqrt * Nat.log 2 p

theorem main : H1 → H2 → type_of% @Green62.green_62 := by
  intro lower upper
  filter_upwards [lower] with p hl
  intro hp A x hx
  let : Fact p.Prime := ⟨hp⟩
  let powers := (Finset.range p).filter IsPrimePow
  let partner := fun a : ℕ => ((x : ZMod p) * (a : ZMod p)⁻¹).val
  let pairs := powers.filter fun a => partner a ∈ powers
  let bad := powers.filter fun a => ¬a.Prime
  have hlow : 2 * (p.sqrt * Nat.log 2 p) < pairs.card := hl hp x hx
  have hupp : bad.card ≤ p.sqrt * Nat.log 2 p := upper p
  have nonzero {n : ℕ} (hn : n ≠ 0) (hlt : n < p) : (n : ZMod p) ≠ 0 := by
    intro h
    apply hn
    simpa only [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] using congrArg ZMod.val h
  have hx0 : (x : ZMod p) ≠ 0 := nonzero (by omega) hx.2
  have hcast (a : ℕ) : (partner a : ZMod p) = (x : ZMod p) / a :=
    (ZMod.natCast_zmod_val _).trans (div_eq_mul_inv _ _).symm
  have invol {a : ℕ} (ha : a < p) : partner (partner a) = a := by
    change ((x : ZMod p) * (partner a : ZMod p)⁻¹).val = a
    rw [← div_eq_mul_inv, hcast, div_div_cancel₀ hx0, ZMod.val_natCast_of_lt ha]
  by_contra hnone
  have cover : pairs ⊆ bad ∪ bad.image partner := by
    intro a ha
    obtain ⟨haPow, hbPow⟩ := Finset.mem_filter.mp ha
    have haRange : a ∈ Finset.range p := (Finset.mem_filter.mp haPow).1
    have hbRange : partner a ∈ Finset.range p := (Finset.mem_filter.mp hbPow).1
    by_cases hpa : a.Prime
    · have hnb : ¬(partner a).Prime := by
        intro hpb
        apply hnone
        refine ⟨a, Finset.mem_filter.mpr ⟨haRange, hpa⟩, partner a,
          Finset.mem_filter.mpr ⟨hbRange, hpb⟩, ?_⟩
        rw [hcast, mul_div_cancel₀ _ (nonzero hpa.ne_zero (Finset.mem_range.mp haRange))]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨partner a, Finset.mem_filter.mpr ⟨hbPow, hnb⟩, invol (Finset.mem_range.mp haRange)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haPow, hpa⟩)
  have hcover := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have himage : (bad.image partner).card ≤ bad.card := Finset.card_image_le
  omega

end OMA.R_Green62_green_62_R2
