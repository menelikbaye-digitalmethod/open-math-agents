import OMAReductions.R_oeis_a123365_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The cube map is surjective over prime fields of order 2 modulo 3.
Consequently each odd prime divisor of a candidate has exponent at least two. -/
namespace OMA.R_oeis_a123365_R1_H1_R1
open OMA.S_oeis_a123365

private theorem all_prime_cubes (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 2) : cubes p = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hc : (Nat.card (ZMod p)ˣ).Coprime 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    exact ((Nat.prime_three.coprime_iff_not_dvd).mpr (by have := hp.two_le; omega)).symm
  have hs : Function.Surjective (fun x : ZMod p => x ^ 3) := by
    intro y
    by_cases hy : y = 0
    · exact ⟨0,by simp [hy]⟩
    · obtain ⟨u,hu⟩ := hc.pow_left_bijective.2 (Units.mk0 y hy)
      exact ⟨u,by simpa using congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) hu⟩
  unfold cubes
  rw [hs.range_eq, Nat.card_coe_set_eq]
  simp

private theorem odd_prime_square {B q : ℕ} (hp : q.Prime) (hq : q ≠ 2)
    (hm : q % 3 = 2) (hd : q ∣ B) (he : 3 * cubes B = B + 2) : q ^ 2 ∣ B := by
  obtain ⟨m,hB⟩ := hd
  by_contra h
  have hc : q.Coprime m := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hqm
    obtain ⟨t,rfl⟩ := hqm
    exact h ⟨t,by rw [hB]; ring⟩
  have hdvd : q ∣ B + 2 := by
    rw [← he,hB,OMA.R_oeis_a123365_R1.L3_cubes_mul _ _ hc,all_prime_cubes q hp hm]
    exact ⟨3 * cubes m,by ring⟩
  have htwo : q ∣ 2 := by
    have ht := Nat.dvd_sub hdvd (show q ∣ B from ⟨m,hB⟩)
    simpa using ht
  exact hq (le_antisymm (Nat.le_of_dvd (by decide) htwo) hp.two_le)

/-- Remaining odd moduli. -/
def H1 : Prop := ∀ B : ℕ, 1 < B → Odd B → B % 3 = 1 →
    (∀ q, q.Prime → q ∣ B → q % 3 = 2) →
    (∀ q, q.Prime → q ≠ 2 → q ∣ B → q^2 ∣ B) →
    3 * cubes B ≠ B + 2

/-- Remaining even moduli. -/
def H2 : Prop := ∀ B : ℕ, 1 < B → Even B → B % 3 = 1 →
    (∀ q, q.Prime → q ∣ B → q % 3 = 2) →
    (∀ q, q.Prime → q ≠ 2 → q ∣ B → q^2 ∣ B) →
    3 * cubes B ≠ B + 2

theorem main : H1 → H2 → OMA.R_oeis_a123365_R1.H1 := by
  intro ho he B hB hf h
  have hm : B % 3 = 1 := by omega
  have hs q hp hq hd := odd_prime_square hp hq (hf q hp hd) hd h
  rcases Nat.even_or_odd B with hb | hb
  · exact he B hB hb hm hf hs h
  · exact ho B hB hb hm hf hs h

end OMA.R_oeis_a123365_R1_H1_R1

