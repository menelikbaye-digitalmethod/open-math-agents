import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R2

/-!
# Core congruence closure and shift-budget elimination for `a % 8 = 4`

We reduce the `a % 8 = 4` branch (`17 ∣ c ∨ 17 ∈ S`) into three hypotheses while
closing every odd powerful core `c` with `¬ 289 ∣ c` and `¬ 9 ∣ c` unconditionally:

1. `H1`: a self-contained arithmetic theorem proving that under the shift-divisibility
   budget with `a % 8 = 4`, membership `17 ∈ S` forces `9 ∣ c` (from `ordCompl[2] 18 = 9`
   and squarefreeness of the prime support), upgrades `p * r ∣ 2 ^ a + 1` to the triple
   divisibility `17 * p * r ∣ 2 ^ a + 1`, and yields the exact cancelled shift-half
   divisibility `9 * ((1 + p) / 2) * ((1 + r) / 2) ∣ c * ∏ q ∈ ((S.erase 17).erase p).erase r, q`.
2. `H2`: uniform bound on ordered pairs `17 < p < r` when `289 ∣ c` (upgraded from
   `17 ∣ c` by powerfulness of `c`), with `12 ≤ a`.
3. `H3`: uniform bound on ordered pairs `17 < p < r` when `9 ∣ c` and `17 ∈ S`,
   carrying the triple seed divisibility and cancelled shift-half divisibility from `H1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R2_H1_R4

/-- Under a shift-divisibility budget with `a % 8 = 4` and an odd powerful core `c`,
membership `17 ∈ S` forces `9 ∣ c` and gives the triple seed divisibility and exact
erased-support shift-half divisibility for any distinct primes `p, r ∈ S` above `17`
congruent to `1 (mod 8)`. -/
def H1 : Prop :=
  ∀ c a : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    a % 8 = 4 →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c) →
      (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q →
      17 ∈ S →
      9 ∣ c ∧
      ∀ p r : ℕ, p ∈ S → r ∈ S → p ≠ r → 17 < p → 17 < r →
        p * r ∣ 2 ^ a + 1 → p % 8 = 1 → r % 8 = 1 →
        17 * p * r ∣ 2 ^ a + 1 ∧
        9 * ((1 + p) / 2) * ((1 + r) / 2) ∣ c * ∏ q ∈ ((S.erase 17).erase p).erase r, q

/-- Ordered seed pairs `17 < p < r` for `a % 8 = 4` (`12 ≤ a`) on strictly deficient
odd powerful cores divisible by `289`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < 2 * c →
    289 ∣ c →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      12 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 8 = 4 →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S →
      17 < p → p < r → p % 8 = 1 → r % 8 = 1 →
      Nat.gcd (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) ∣ c →
      p ≤ B

/-- Ordered seed pairs `17 < p < r` for `a % 8 = 4` (`12 ≤ a`) on strictly deficient
odd powerful cores divisible by `9` with `17 ∈ S`, carrying the triple divisibility
and cancelled shift-half budget. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < 2 * c →
    9 ∣ c →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      12 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 8 = 4 → 17 ∈ S →
      ∀ p r : ℕ, p.Prime → r.Prime → 17 * p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S →
      17 < p → p < r → p % 8 = 1 → r % 8 = 1 →
      Nat.gcd (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) ∣ c →
      9 * ((1 + p) / 2) * ((1 + r) / 2) ∣ c * ∏ q ∈ ((S.erase 17).erase p).erase r, q →
      p ≤ B

lemma two_eight_nine_dvd_of_seventeen_dvd {c : ℕ} (hc : Odd c)
    (hpow : ∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) (h17 : 17 ∣ c) :
    289 ∣ c := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have h17p : Nat.Prime 17 := by decide
  have hmem : 17 ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨h17p, h17, hc0⟩
  have hle : 2 ≤ c.factorization 17 := hpow 17 hmem
  have hsq : 17 ^ 2 ∣ c := (h17p.pow_dvd_iff_le_factorization hc0).mpr hle
  simpa using hsq

lemma ordered_bound {c B2 B3 a : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hpow : ∀ q ∈ c.primeFactors, 2 ≤ c.factorization q)
    (h1 : H1)
    (h289 : 289 ∣ c →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S →
      17 < p → p < r → p % 8 = 1 → r % 8 = 1 →
      Nat.gcd (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) ∣ c → p ≤ B2)
    (h9 : 9 ∣ c → 17 ∈ S →
      ∀ p r : ℕ, p.Prime → r.Prime → 17 * p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S →
      17 < p → p < r → p % 8 = 1 → r % 8 = 1 →
      Nat.gcd (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) ∣ c →
      9 * ((1 + p) / 2) * ((1 + r) / 2) ∣ c * ∏ q ∈ ((S.erase 17).erase p).erase r, q → p ≤ B3)
    (ha : 5 ≤ a) (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q))
    (ha84 : a % 8 = 4) (h17or : 17 ∣ c ∨ 17 ∈ S)
    {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p * r ∣ 2 ^ a + 1)
    (hpS : p ∈ S) (hrS : r ∈ S) (hp17 : 17 < p) (hr17 : 17 < r) (hplt : p < r)
    (hp8 : p % 8 = 1) (hr8 : r % 8 = 1)
    (hcoll : Nat.gcd (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) ∣ c) :
    p ≤ max B2 B3 := by
  rcases h17or with h17c | h17S
  · have hc289 : 289 ∣ c := two_eight_nine_dvd_of_seventeen_dvd hc hpow h17c
    exact (h289 hc289 p r hp hr hpr hpS hrS hp17 hplt hp8 hr8 hcoll).trans (le_max_left _ _)
  · have hbudget : (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q :=
      OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega) hc S hbal
    obtain ⟨hc9, htriple⟩ := h1 c a hc hpow ha84 S hS hbudget h17S
    obtain ⟨h17pr, hshift⟩ := htriple p r hpS hrS (ne_of_lt hplt) hp17 hr17 hpr hp8 hr8
    exact (h9 hc9 h17S p r hp hr h17pr hpS hrS hp17 hplt hp8 hr8 hcoll hshift).trans
      (le_max_right _ _)

lemma close_bound {c B2 B3 : ℕ}
    (hc : Odd c) (hpow : ∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) (h1 : H1)
    (hB2 : 289 ∣ c →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        12 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
        a % 8 = 4 →
        ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S →
        17 < p → p < r → p % 8 = 1 → r % 8 = 1 →
        Nat.gcd (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) ∣ c → p ≤ B2)
    (hB3 : 9 ∣ c →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        12 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
        a % 8 = 4 → 17 ∈ S →
        ∀ p r : ℕ, p.Prime → r.Prime → 17 * p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S →
        17 < p → p < r → p % 8 = 1 → r % 8 = 1 →
        Nat.gcd (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) ∣ c →
        9 * ((1 + p) / 2) * ((1 + r) / 2) ∣ c * ∏ q ∈ ((S.erase 17).erase p).erase r, q →
        p ≤ B3) :
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 8 = 4 → (17 ∣ c ∨ 17 ∈ S) →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      17 < p → 17 < r → p % 8 = 1 → r % 8 = 1 →
      Nat.gcd (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) ∣ c →
      min p r ≤ max B2 B3 := by
  intro a S b u ha hS4 hSsub hS hbal ha84 h17or p r hp hr hpr hpS hrS hne
    hp17 hr17 hp8 hr8 hcoll
  have ha12 : 12 ≤ a := by omega
  rcases lt_or_gt_of_ne hne with hplt | hrlt
  · rw [min_eq_left (le_of_lt hplt)]
    exact ordered_bound hc hpow h1
      (fun h => hB2 h a S ha12 hS4 hSsub hS hbal ha84)
      (fun h h17S => hB3 h a S ha12 hS4 hSsub hS hbal ha84 h17S)
      ha hS hbal ha84 h17or hp hr hpr hpS hrS hp17 hr17 hplt hp8 hr8 hcoll
  · rw [min_eq_right (le_of_lt hrlt)]
    have hrp : r * p ∣ 2 ^ a + 1 := by rwa [mul_comm]
    have hcoll' : Nat.gcd (ordCompl[2] (1 + r)) (ordCompl[2] (1 + p)) ∣ c := by
      rwa [Nat.gcd_comm]
    exact ordered_bound hc hpow h1
      (fun h => hB2 h a S ha12 hS4 hSsub hS hbal ha84)
      (fun h h17S => hB3 h a S ha12 hS4 hSsub hS hbal ha84 h17S)
      ha hS hbal ha84 h17or hr hp hrp hrS hpS hr17 hp17 hrlt hr8 hp8 hcoll'

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R2.H1 := by
  intro h1 h2 h3 c hc hpow hdef
  by_cases hc289 : 289 ∣ c
  · obtain ⟨B2, hB2⟩ := h2 c hc hpow hdef hc289
    by_cases hc9 : 9 ∣ c
    · obtain ⟨B3, hB3⟩ := h3 c hc hpow hdef hc9
      exact ⟨max B2 B3, close_bound hc hpow h1 (fun _ => hB2) (fun _ => hB3)⟩
    · exact ⟨max B2 0, close_bound hc hpow h1 (fun _ => hB2) (fun h => (hc9 h).elim)⟩
  · by_cases hc9 : 9 ∣ c
    · obtain ⟨B3, hB3⟩ := h3 c hc hpow hdef hc9
      exact ⟨max 0 B3, close_bound hc hpow h1 (fun h => (hc289 h).elim) (fun _ => hB3)⟩
    · exact ⟨max 0 0, close_bound hc hpow h1 (fun h => (hc289 h).elim) (fun h => (hc9 h).elim)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R2_H1_R4
