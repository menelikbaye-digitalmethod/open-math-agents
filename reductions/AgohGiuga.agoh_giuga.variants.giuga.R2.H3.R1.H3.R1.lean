import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1

-- Reduction AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H3.R1 of step AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H3
-- Credit: @TheLittleOne1234

/-!
Sub-regime 3C (every prime factor `≡ 3 (mod 4)`, `ω(n) ≡ 1 (mod 4)`): two new congruences.

* Every prime factor `p` and `n` itself are prime to `6`, so `p^2 ≡ 1 (mod 24)` and
  `n / p ≡ n * p (mod 24)`. The integer sum identity `∑ n / p = k * n + 1` then gives
  `∑ p ≡ k + n (mod 24)`.
* Write each `p ≡ -1 + 4 f (mod 8)`. Then `∏ p ≡ (-1)^ω + 4 t` and `∑ p ≡ -ω + 4 t (mod 8)`
  with the same `t`, so `∑ p + ω ≡ n + 1 (mod 8)` when `ω` is odd. Together with the first
  congruence, `k + ω ≡ 1 (mod 8)`.

H1 is the case `ω ≡ 1 (mod 8)`, which forces `k ≡ 0 (mod 8)`. H2 is the case `ω ≡ 5 (mod 8)`,
which forces `k ≡ 4 (mod 8)`. Both keep the mod-24 sum congruence.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1

open OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1 (sum_div_eq_mul_add_one prod_primeFactors_of_sqf)

/-- Sub-regime 3C with `ω(n) ≡ 1 (mod 8)`: then `k ≡ 0 (mod 8)` and `∑ p ≡ k + n (mod 24)`. -/
def H1 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →
    n % 4 = 3 →
    n.primeFactors.card % 8 = 1 → 5000000 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, 7 ≤ p ∧ p % 4 = 3) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∃ k : ℕ, 8 ≤ k ∧ k % 8 = 0 ∧ (∑ p ∈ n.primeFactors, p) % 24 = (k + n) % 24 ∧
      ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) →
    False

/-- Sub-regime 3C with `ω(n) ≡ 5 (mod 8)`: then `k ≡ 4 (mod 8)` and `∑ p ≡ k + n (mod 24)`. -/
def H2 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →
    n % 4 = 3 →
    n.primeFactors.card % 8 = 5 → 5000000 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, 7 ≤ p ∧ p % 4 = 3) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∃ k : ℕ, 4 ≤ k ∧ k % 8 = 4 ∧ (∑ p ∈ n.primeFactors, p) % 24 = (k + n) % 24 ∧
      ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) →
    False

/-- A number prime to `6` squares to `1` modulo `24`. -/
lemma sq_eq_one_zmod24 (m : ℕ) (h2 : m % 2 = 1) (h3 : m % 3 ≠ 0) : (m : ZMod 24) ^ 2 = 1 := by
  rw [← ZMod.natCast_mod m 24]
  have hr : m % 24 < 24 := Nat.mod_lt _ (by norm_num)
  have h2' : m % 24 % 2 = 1 := by omega
  have h3' : m % 24 % 3 ≠ 0 := by omega
  generalize m % 24 = r at hr h2' h3' ⊢
  interval_cases r <;> first | omega | decide

/-- Factors `≡ 3 (mod 4)`: `∏ p ≡ (-1)^card + 4 t` and `∑ p ≡ -card + 4 t (mod 8)`. -/
lemma sum_prod_zmod8 (s : Finset ℕ) (hs : ∀ p ∈ s, p % 4 = 3) :
    ∃ t : ZMod 8, (∏ p ∈ s, (p : ZMod 8)) = (-1) ^ s.card + 4 * t ∧
      (∑ p ∈ s, (p : ZMod 8)) = -(s.card : ZMod 8) + 4 * t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨t, hprod, hsum⟩ := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
    have ha3 : a % 4 = 3 := hs a (Finset.mem_insert_self a s)
    have hf : ∃ f : ZMod 8, (a : ZMod 8) = -1 + 4 * f := by
      rw [← ZMod.natCast_mod a 8]
      have : a % 8 = 3 ∨ a % 8 = 7 := by omega
      rcases this with h | h
      · exact ⟨1, by rw [h]; decide⟩
      · exact ⟨0, by rw [h]; decide⟩
    obtain ⟨f, hfa⟩ := hf
    have h8 : (8 : ZMod 8) = 0 := by decide
    refine ⟨t + f, ?_, ?_⟩
    · rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, hprod, hfa, pow_succ]
      rcases neg_one_pow_eq_or (ZMod 8) s.card with h | h
      · rw [h]
        linear_combination (-t + 2 * f * t) * h8
      · rw [h]
        linear_combination (-t - f + 2 * f * t) * h8
    · rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, hsum, hfa]
      push_cast
      ring

theorem main : H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1.H3 := by
  intro hA hB n hcomp hsq hodd h3 hn4 hcard1 hcard hp37 hkor hcompat hk
  obtain ⟨k, hk3, hk4, hsum⟩ := hk
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hn3 : n % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  have hdiv := sum_div_eq_mul_add_one hn0 hsum
  -- The mod-24 congruence `∑ p ≡ k + n`.
  have hpe : ∀ p ∈ n.primeFactors, ((n / p : ℕ) : ZMod 24) = (n : ZMod 24) * (p : ZMod 24) := by
    intro p hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have h1 : ((n / p : ℕ) : ZMod 24) * (p : ZMod 24) = (n : ZMod 24) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hpd]
    have hp2 : (p : ZMod 24) ^ 2 = 1 := by
      have hpo : p % 2 = 1 := by have := (hp37 p hp).2; omega
      have hp3 : p % 3 ≠ 0 := fun h => h3 ((Nat.dvd_of_mod_eq_zero h).trans hpd)
      exact sq_eq_one_zmod24 p hpo hp3
    calc ((n / p : ℕ) : ZMod 24) = ((n / p : ℕ) : ZMod 24) * (p : ZMod 24) ^ 2 := by
          rw [hp2, mul_one]
      _ = (n : ZMod 24) * (p : ZMod 24) := by rw [← h1]; ring
  have hcast : ((∑ p ∈ n.primeFactors, n / p : ℕ) : ZMod 24) = ((k * n + 1 : ℕ) : ZMod 24) := by
    rw [hdiv]
  rw [Nat.cast_sum, Finset.sum_congr rfl hpe, ← Finset.mul_sum, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one] at hcast
  have hnsq : (n : ZMod 24) ^ 2 = 1 := sq_eq_one_zmod24 n hn2 hn3
  have hkey : (∑ p ∈ n.primeFactors, (p : ZMod 24)) = (k : ZMod 24) + (n : ZMod 24) := by
    linear_combination (n : ZMod 24) * hcast +
      ((k : ZMod 24) - ∑ p ∈ n.primeFactors, (p : ZMod 24)) * hnsq
  have h24 : (∑ p ∈ n.primeFactors, p) % 24 = (k + n) % 24 := by
    have : ((∑ p ∈ n.primeFactors, p : ℕ) : ZMod 24) = ((k + n : ℕ) : ZMod 24) := by
      push_cast
      exact hkey
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp this
  -- The mod-8 congruence `∑ p + ω + 1 ≡ n`.
  obtain ⟨t, hprod, hsum8⟩ := sum_prod_zmod8 n.primeFactors (fun p hp => (hp37 p hp).2)
  have hoddc : Odd n.primeFactors.card := Nat.odd_iff.mpr (by omega)
  have hnprod : (n : ZMod 8) = ∏ p ∈ n.primeFactors, (p : ZMod 8) := by
    rw [← Nat.cast_prod, prod_primeFactors_of_sqf hsq hn0]
  have h8 : (∑ p ∈ n.primeFactors, p + n.primeFactors.card) % 8 = (n + 1) % 8 := by
    have : ((∑ p ∈ n.primeFactors, p + n.primeFactors.card : ℕ) : ZMod 8) = ((n + 1 : ℕ) : ZMod 8) := by
      push_cast
      rw [hnprod, hprod, hoddc.neg_one_pow, hsum8]
      ring
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp this
  have hk8 : (k + n.primeFactors.card) % 8 = 1 := by omega
  have hw : n.primeFactors.card % 8 = 1 ∨ n.primeFactors.card % 8 = 5 := by omega
  rcases hw with hw | hw
  · exact hA n hcomp hsq hodd h3 hn4 hw hcard hp37 hkor hcompat
      ⟨k, by omega, by omega, h24, hsum⟩
  · exact hB n hcomp hsq hodd h3 hn4 hw hcard hp37 hkor hcompat
      ⟨k, hk3, by omega, h24, hsum⟩

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1
