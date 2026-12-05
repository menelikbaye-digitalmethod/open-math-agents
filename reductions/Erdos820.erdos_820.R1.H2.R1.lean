import OMAReductions.R_Erdos820_erdos_820_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat

-- Reduction Erdos820.erdos_820.R1.H2.R1 of step Erdos820.erdos_820.R1.H2
-- Credit: @Alewawa

namespace OMA.R_Erdos820_erdos_820_R1_H2_R1

private def primeExponents (N X : ℕ) : Finset ℕ :=
  (Finset.Icc N X).filter Nat.Prime

private noncomputable def obstructedExponents
    (inRange : ℕ → ℕ → Prop) (N X : ℕ) : Finset ℕ := by
  classical
  exact (primeExponents N X).filter fun q =>
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ inRange q p ∧ q ∣ p - 1 ∧
      2 ^ q % p = 1 ∧ 3 ^ q % p = 1

/-- Eventually, at most half the prime exponents in each tail have an obstructor at most `q ^ 2`. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ X₀ : ℕ, ∀ X ≥ X₀,
    2 * (obstructedExponents (fun q p => p ≤ q ^ 2) N X).card ≤
      (primeExponents N X).card

/-- On arbitrarily long initial intervals of each tail, fewer than half have an obstructor above `q ^ 2`. -/
def H2 : Prop :=
  ∀ N X₀ : ℕ, ∃ X ≥ X₀,
    2 * (obstructedExponents (fun q p => q ^ 2 < p) N X).card <
      (primeExponents N X).card

private theorem primeExponent_dvd_sub_one {q p : ℕ} (hq : q.Prime)
    (hp : p.Prime) (hp5 : 5 ≤ p) (h : 2 ^ q % p = 1) : q ∣ p - 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have htwo : 2 < p := by omega
  have hone : 1 < p := by omega
  have hpow : (2 : ZMod p) ^ q = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff' (2 ^ q) 1 p).2 (by rwa [Nat.mod_eq_of_lt hone])
  have hneOne : (2 : ZMod p) ≠ 1 := by
    intro heq
    have hm := (ZMod.natCast_eq_natCast_iff' 2 1 p).1
      (by simpa only [Nat.cast_ofNat, Nat.cast_one] using heq)
    rw [Nat.mod_eq_of_lt htwo, Nat.mod_eq_of_lt hone] at hm
    omega
  have hneZero : (2 : ZMod p) ≠ 0 := by
    intro heq
    have hm := (ZMod.natCast_eq_natCast_iff' 2 0 p).1
      (by simpa only [Nat.cast_ofNat, Nat.cast_zero] using heq)
    rw [Nat.mod_eq_of_lt htwo, Nat.zero_mod] at hm
    omega
  have horder : orderOf (2 : ZMod p) = q := orderOf_eq_prime hpow hneOne
  rw [← horder]
  exact ZMod.orderOf_dvd_card_sub_one hneZero

theorem main : H1 → H2 → OMA.R_Erdos820_erdos_820_R1.H2 := by
  classical
  intro hsmall hlarge N
  obtain ⟨X₀, hsmall⟩ := hsmall N
  obtain ⟨X, hX, hlarge⟩ := hlarge N X₀
  let candidates := primeExponents N X
  let small := obstructedExponents (fun q p => p ≤ q ^ 2) N X
  let large := obstructedExponents (fun q p => q ^ 2 < p) N X
  have hs : 2 * small.card ≤ candidates.card := hsmall X hX
  have hl : 2 * large.card < candidates.card := hlarge
  have hcard : (small ∪ large).card < candidates.card := by
    have hu := Finset.card_union_le small large
    omega
  obtain ⟨q, hq, havoids⟩ : ∃ q ∈ candidates, q ∉ small ∪ large := by
    by_contra! hall
    exact (not_le_of_gt hcard) (Finset.card_le_card hall)
  obtain ⟨hqInterval, hqPrime⟩ := Finset.mem_filter.mp hq
  refine ⟨q, (Finset.mem_Icc.mp hqInterval).1, hqPrime.one_lt.le, ?_⟩
  intro p hp hp5
  by_contra! hboth
  obtain ⟨h2, h3⟩ := hboth
  have hdvd := primeExponent_dvd_sub_one hqPrime hp hp5 h2
  apply havoids
  apply Finset.mem_union.mpr
  rcases le_or_gt p (q ^ 2) with hle | hgt
  · left
    exact Finset.mem_filter.mpr ⟨hq, p, hp, hp5, hle, hdvd, h2, h3⟩
  · right
    exact Finset.mem_filter.mpr ⟨hq, p, hp, hp5, hgt, hdvd, h2, h3⟩

end OMA.R_Erdos820_erdos_820_R1_H2_R1
