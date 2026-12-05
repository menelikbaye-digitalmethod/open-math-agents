import OMAReductions.R_oeis_a174326_R1
import Mathlib

/-!
The known factors in OEIS A094499 certify the full interval 6 ≤ k ≤ 17.
An independent integer search supplies eight more proper-divisor witnesses.
The checker reduces both powers by repeated modular squaring, keeping all
evaluated values bounded by the divisor rather than evaluating the full
generalized Fermat number.

Source for the consecutive factor witnesses: https://oeis.org/A094499
-/

namespace OMA.R_oeis_a174326_R1_H2_R1

private def powTwoMod (a m : ℕ) : ℕ → ℕ
  | 0 => a % m
  | k + 1 => (powTwoMod a m k * powTwoMod a m k) % m

private theorem powTwoMod_eq (a m k : ℕ) :
    powTwoMod a m k = a ^ (2 ^ k) % m := by
  induction k with
  | zero => simp [powTwoMod]
  | succ k ih =>
    rw [powTwoMod, ih, ← Nat.mul_mod, pow_succ 2, pow_mul, sq]

private theorem nonprime_of_test {d k : ℕ} (hd : 1 < d)
    (hsmall : d ≤ 2 ^ 64) (hk : 6 ≤ k)
    (hcheck : (powTwoMod 3 d k + powTwoMod 2 d k) % d = 0) :
    ¬ (3 ^ (2 ^ k) + 2 ^ (2 ^ k)).Prime := by
  intro hp
  have hdvd : d ∣ 3 ^ (2 ^ k) + 2 ^ (2 ^ k) := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rwa [powTwoMod_eq, powTwoMod_eq, ← Nat.add_mod] at hcheck
  have hpow : 2 ^ 64 ≤ (2 : ℕ) ^ (2 ^ k) :=
    Nat.pow_le_pow_right (by decide) (by simpa using Nat.pow_le_pow_right (n := 2) (by decide) hk)
  rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
  · omega
  · have hpos : 0 < (3 : ℕ) ^ (2 ^ k) := by positivity
    omega

private def witnesses : List ℕ :=
  [769,257,72222721,4043777,2330249132033,625483777,286721,
   14496395542529,2752513,65537,319291393,54498164737]

private theorem checked : ∀ i : Fin witnesses.length,
    let d := witnesses[i.val]
    1 < d ∧ d ≤ 2^64 ∧
    (powTwoMod 3 d (6+i.val) + powTwoMod 2 d (6+i.val)) % d = 0 := by
  decide +kernel

private theorem finite_composite (k : ℕ) (hk : 6 ≤ k) (hhi : k ≤ 17) :
    ¬ (3 ^ (2 ^ k) + 2 ^ (2 ^ k)).Prime := by
  let i : Fin witnesses.length := ⟨k-6, by simp [witnesses]; omega⟩
  have hi : 6 + i.val = k := by dsimp [i]; omega
  obtain ⟨hpos, hsmall, hcheck⟩ := checked i
  exact nonprime_of_test hpos hsmall hk (hi ▸ hcheck)

private def extra : List (ℕ × ℕ) :=
  [(19,7340033),(20,23068673),(22,453236490241),(23,106216554497),
   (24,342456532993),(27,488015659009),(37,6597069766657),(38,46179488366593)]

private theorem checked_extra : ∀ i : Fin extra.length,
    let k := (extra[i.val]).1
    let d := (extra[i.val]).2
    6 ≤ k ∧ 1 < d ∧ d ≤ 2^64 ∧
    (powTwoMod 3 d k + powTwoMod 2 d k) % d = 0 := by
  decide +kernel

private theorem extra_composite (k : ℕ) (hk : k ∈ [19,20,22,23,24,27,37,38]) :
    ¬ (3 ^ (2 ^ k) + 2 ^ (2 ^ k)).Prime := by
  have hmem : k ∈ extra.map Prod.fst := by simpa [extra] using hk
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hw
  have hc := checked_extra i
  change 6 ≤ (extra.get i).1 ∧ 1 < (extra.get i).2 ∧ (extra.get i).2 ≤ 2^64 ∧
    (powTwoMod 3 (extra.get i).2 (extra.get i).1 +
        powTwoMod 2 (extra.get i).2 (extra.get i).1) % (extra.get i).2 = 0 at hc
  rw [hi] at hc
  exact nonprime_of_test hc.2.1 hc.2.2.1 hc.1 hc.2.2.2

/-- Even indices remaining after the checked proper-divisor witnesses. -/
def H1 : Prop := ∀ k : ℕ, 18 ≤ k → Even k → k ∉ ([19,20,22,23,24,27,37,38] : List ℕ) →
  ¬ (3 ^ (2 ^ k) + 2 ^ (2 ^ k)).Prime

/-- Odd indices remaining after the checked proper-divisor witnesses. -/
def H2 : Prop := ∀ k : ℕ, 18 ≤ k → Odd k → k ∉ ([19,20,22,23,24,27,37,38] : List ℕ) →
  ¬ (3 ^ (2 ^ k) + 2 ^ (2 ^ k)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a174326_R1.H2 := by
  intro he ho k hk
  by_cases h17 : k ≤ 17
  · exact finite_composite k hk h17
  by_cases hm : k ∈ ([19,20,22,23,24,27,37,38] : List ℕ)
  · exact extra_composite k hm
  · rcases Nat.even_or_odd k with hh | hh
    · exact he k (by omega) hh hm
    · exact ho k (by omega) hh hm

end OMA.R_oeis_a174326_R1_H2_R1
