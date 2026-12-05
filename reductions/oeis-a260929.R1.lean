import OMAStatements.S_oeis_a260929

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a260929_R1

/-- A finite verification range for the primes below the counting threshold. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 17 < p → p < 15000 →
    ∃ k : Fin p, 0 < k.val ∧ ∃ t : ℕ,
      k.val + ((k.val : ZMod p)⁻¹).val = t * (t + 1) / 2

/-- A lower count for triangular residues in the upper half of the residue interval
admitting a modular inverse pair. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 15000 ≤ p →
    p.sqrt / 8 ≤ ((Finset.range p).filter fun t =>
      p ≤ 2 * (t * (t + 1) / 2) ∧ t * (t + 1) / 2 < p ∧
      ∃ k : Fin p, 0 < k.val ∧
        (k.val + ((k.val : ZMod p)⁻¹).val) % p = t * (t + 1) / 2).card

/-- An upper count for triangles in the same interval whose modular inverse pair
can have canonical sum equal to the triangle plus p. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 15000 ≤ p →
    ((Finset.range p).filter fun t =>
      p ≤ 2 * (t * (t + 1) / 2) ∧ t * (t + 1) / 2 < p ∧
      ∃ k : Fin p, 0 < k.val ∧
        k.val + ((k.val : ZMod p)⁻¹).val = p + t * (t + 1) / 2).card < p.sqrt / 8

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a260929.main := by
  intro hfinite hlower hupper p hp hp17
  by_cases hshort : p < 15000
  · obtain ⟨k, hk, t, ht⟩ := hfinite p hp hp17 hshort
    exact ⟨k.val, hk, k.isLt, t, ht⟩
  have hpwide : 15000 ≤ p := by omega
  letI : NeZero p := ⟨hp.ne_zero⟩
  let candidates := (Finset.range p).filter fun t =>
    p ≤ 2 * (t * (t + 1) / 2) ∧ t * (t + 1) / 2 < p ∧
    ∃ k : Fin p, 0 < k.val ∧
      (k.val + ((k.val : ZMod p)⁻¹).val) % p = t * (t + 1) / 2
  let exceptions := (Finset.range p).filter fun t =>
    p ≤ 2 * (t * (t + 1) / 2) ∧ t * (t + 1) / 2 < p ∧
    ∃ k : Fin p, 0 < k.val ∧
      k.val + ((k.val : ZMod p)⁻¹).val = p + t * (t + 1) / 2
  have hcard : exceptions.card < candidates.card :=
    (hupper p hp hpwide).trans_le (hlower p hp hpwide)
  obtain ⟨t, ht, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨htp, htriLeft, htriRight, k, hk, hmod⟩ := Finset.mem_filter.mp ht
  let s := k.val + ((k.val : ZMod p)⁻¹).val
  let tri := t * (t + 1) / 2
  change s % p = tri at hmod
  change tri < p at htriRight
  have hinv := ZMod.val_lt ((k.val : ZMod p)⁻¹)
  have hsum : s < 2 * p := by
    dsimp [s]
    have hkp := k.isLt
    omega
  refine ⟨k.val, hk, k.isLt, t, ?_⟩
  change s = tri
  by_cases h : s < p
  · simpa only [Nat.mod_eq_of_lt h] using hmod
  · rw [Nat.mod_eq_sub_mod (by omega : p ≤ s),
      Nat.mod_eq_of_lt (by omega : s - p < p)] at hmod
    have hwrong : s = p + tri := by omega
    exact False.elim (hnot (Finset.mem_filter.mpr
      ⟨htp, htriLeft, htriRight, k, hk, hwrong⟩))

end OMA.R_oeis_a260929_R1
