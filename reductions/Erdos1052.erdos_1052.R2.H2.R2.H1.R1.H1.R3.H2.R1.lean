import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3

/-!
# Synchronized 2-adic multiplicative order, biquadratic mod-8 rigidity, and triple-seed splitting

We reduce `Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R3.H2` (bounding `min p r` on large simple
supports `K < S.card` when `p, r ∈ S` are distinct primes dividing `2 ^ a + 1`):

1. **`H1` (Synchronized 2-adic order & biquadratic mod-8 theorem)**:
   Every prime `p > 3` dividing `2 ^ a + 1` (`1 ≤ a`) satisfies:
   - `(orderOf (2 : ZMod p)).factorization 2 = a.factorization 2 + 1` (hence any two support
     primes `p, r ∣ 2 ^ a + 1` share the exact same `2`-adic multiplicative order valuation!),
   - `p % 8 ≠ 7` and `(1 + p).factorization 2 ≤ 2`,
   - `Even a → p % 4 = 1 ∧ (1 + p).factorization 2 = 1`, and `4 ∣ a → p % 8 = 1` (via the
     identity `(x - x ^ 3) ^ 2 = 2` when `x ^ 4 = -1` in `ZMod p`),
   - `Odd a → (p % 8 = 1 ∨ p % 8 = 3)` together with `3 ∣ 2 ^ a + 1`.
2. **Proved unconditionally in this reduction**:
   - Elimination of `3 ∈ {p, r}` (`min p r ≤ 3`).
   - Seed-cancelled shift-demand divisibility
     `ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣ c * ∏ q ∈ (S.erase p).erase r, q`.
   - Clean split of `p, r > 3` into:
     - **`H2` (`Even a`)**: synchronized `2`-adic order `v_2(ord_p(2)) = v_2(ord_r(2)) = v_2(a) + 1`,
       unit shift valuations `v_2(1 + p) = v_2(1 + r) = 1`, and `4 ∣ a → p % 8 = 1 ∧ r % 8 = 1`.
     - **`H3` (`Odd a`)**: forced triple-seed `3 * p * r ∣ 2 ^ a + 1` with `3 ∣ c ∨ 3 ∈ S`,
       `v_2(ord_p(2)) = v_2(ord_r(2)) = 1`, and `p % 8, r % 8 ∈ {1, 3}`.
   - Formal necessity (`hypotheses_necessary : target → H2 ∧ H3`).
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R3.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R3.H2
-- Credit: @keiichisince1986-bot

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3_H2_R1

open scoped BigOperators

/-- Synchronized `2`-adic multiplicative order valuation, mod-8 biquadratic law, and parity
rigidity for odd primes dividing `2 ^ a + 1`. -/
def H1 : Prop :=
  (∀ p a : ℕ, p.Prime → 3 < p → 1 ≤ a → p ∣ 2 ^ a + 1 →
    (orderOf (2 : ZMod p)).factorization 2 = a.factorization 2 + 1 ∧
    p % 8 ≠ 7 ∧ (1 + p).factorization 2 ≤ 2 ∧
    (Even a → p % 4 = 1 ∧ (1 + p).factorization 2 = 1) ∧
    (4 ∣ a → p % 8 = 1) ∧
    (Odd a → (p % 8 = 1 ∨ p % 8 = 3))) ∧
  (∀ a : ℕ, Odd a → 3 ∣ 2 ^ a + 1)

/-- Even-exponent large-support seed-pair bound with synchronized `2`-adic order valuation,
locked unit shift valuations `(1 + p).factorization 2 = (1 + r).factorization 2 = 1`,
biquadratic `1 (mod 8)` lock for `4 ∣ a`, and seed-cancelled shift demand divisibility. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → Even a → 4 ≤ S.card → K < S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      ∀ p r : ℕ, p.Prime → r.Prime → 3 < p → 3 < r →
      p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      (orderOf (2 : ZMod p)).factorization 2 = a.factorization 2 + 1 →
      (orderOf (2 : ZMod r)).factorization 2 = a.factorization 2 + 1 →
      p % 4 = 1 → r % 4 = 1 →
      (1 + p).factorization 2 = 1 → (1 + r).factorization 2 = 1 →
      (4 ∣ a → p % 8 = 1 ∧ r % 8 = 1) →
      ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣ c * ∏ q ∈ (S.erase p).erase r, q →
      min p r ≤ B

/-- Odd-exponent large-support triple-seed bound (`3 * p * r ∣ 2 ^ a + 1`, `3 ∣ c ∨ 3 ∈ S`)
with exact order `2`-adic valuation `1` and `{1, 3} (mod 8)` residue lock on `p` and `r`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → Odd a → 4 ≤ S.card → K < S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      (3 ∣ c ∨ 3 ∈ S) →
      ∀ p r : ℕ, p.Prime → r.Prime → 3 < p → 3 < r →
      3 * p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      (orderOf (2 : ZMod p)).factorization 2 = 1 →
      (orderOf (2 : ZMod r)).factorization 2 = 1 →
      (p % 8 = 1 ∨ p % 8 = 3) → (r % 8 = 1 ∨ r % 8 = 3) →
      (1 + p).factorization 2 ≤ 2 → (1 + r).factorization 2 ≤ 2 →
      ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣ c * ∏ q ∈ (S.erase p).erase r, q →
      min p r ≤ B

/-- Cancelling `p * r ∣ 2 ^ a + 1` from `seed_divisibility` shows that the odd shift parts of
`p` and `r` jointly divide `c * ∏ q ∈ (S.erase p).erase r, q`. -/
theorem cancelled_shift_demands_dvd {a c p r : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q))
    (hpr : p * r ∣ 2 ^ a + 1) (hpS : p ∈ S) (hrS : r ∈ S) (hne : p ≠ r) :
    ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣ c * ∏ q ∈ (S.erase p).erase r, q := by
  have hseed : (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal
  have hrSp : r ∈ S.erase p := Finset.mem_erase.mpr ⟨hne.symm, hrS⟩
  have hprod_split : ∏ q ∈ S, q = p * r * ∏ q ∈ (S.erase p).erase r, q := by
    rw [← Finset.mul_prod_erase S _ hpS, ← Finset.mul_prod_erase (S.erase p) _ hrSp, mul_assoc]
  have hdem_split : ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣
      ∏ q ∈ S, ordCompl[2] (1 + q) := by
    rw [← Finset.mul_prod_erase S _ hpS, ← Finset.mul_prod_erase (S.erase p) _ hrSp, ← mul_assoc]
    exact dvd_mul_right _ _
  have hfull : (p * r) * (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) ∣
      (p * r) * (c * ∏ q ∈ (S.erase p).erase r, q) := by
    have h1 := (Nat.mul_dvd_mul hpr hdem_split).trans hseed
    simpa only [hprod_split, mul_left_comm, mul_comm, mul_assoc] using h1
  have hpr_pos : 0 < p * r := Nat.mul_pos (hS p hpS).1.pos (hS r hrS).1.pos
  exact (Nat.mul_dvd_mul_iff_left hpr_pos).mp hfull

/-- Every prime dividing `2 ^ a + 1` divides `c` or belongs to `S`. -/
theorem dvd_c_or_mem_S_of_dvd_seed {a c q : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hq : q.Prime) (hq_seed : q ∣ 2 ^ a + 1)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) *
      (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * (∏ s ∈ S, s)) :
    q ∣ c ∨ q ∈ S := by
  by_cases hqc : q ∣ c
  · exact Or.inl hqc
  · right
    have hseed := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal
    have hq_rhs : q ∣ c * ∏ s ∈ S, s :=
      (dvd_mul_of_dvd_left hq_seed _).trans hseed
    have hq_prod : q ∣ ∏ s ∈ S, s := (hq.dvd_mul.mp hq_rhs).resolve_left hqc
    obtain ⟨s, hsS, hqs⟩ := (hq.prime.dvd_finsetProd_iff _).mp hq_prod
    have hqeq : s = q := ((hS s hsS).1.dvd_iff_eq hq.ne_one).mp hqs
    exact hqeq ▸ hsS

/-- Both `H2` and `H3` are formally necessary consequences of the target. -/
theorem hypotheses_necessary
    (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3.H2) : H2 ∧ H3 := by
  constructor
  · intro c hc hpow
    obtain ⟨K, B, hB⟩ := h c hc hpow
    refine ⟨K, B, ?_⟩
    intro a S b u ha _ hcard hK hsub hS heq p r hp hr _ _ hpr hpS hrS hne _ _ _ _ _ _ _ _
    exact hB a S ha hcard hK hsub hS heq p r hp hr hpr hpS hrS hne
  · intro c hc hpow
    obtain ⟨K, B, hB⟩ := h c hc hpow
    refine ⟨K, B, ?_⟩
    intro a S b u ha _ hcard hK hsub hS heq _ p r hp hr _ _ h3pr hpS hrS hne _ _ _ _ _ _ _
    have hpr : p * r ∣ 2 ^ a + 1 :=
      (show p * r ∣ 3 * p * r by refine ⟨3, ?_⟩; ring).trans h3pr
    exact hB a S ha hcard hK hsub hS heq p r hp hr hpr hpS hrS hne

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3.H2 := by
  intro hsync heven hodd c hc hpow
  obtain ⟨K₁, B₁, hB₁⟩ := heven c hc hpow
  obtain ⟨K₂, B₂, hB₂⟩ := hodd c hc hpow
  refine ⟨max K₁ K₂, max (max B₁ B₂) 3, ?_⟩
  intro a S b u ha hcard hK hsub hS heq p r hp hr hpr hpS hrS hne
  by_cases hsmall : p ≤ 3 ∨ r ≤ 3
  · rcases hsmall with hp3 | hr3
    · exact (min_le_left p r).trans (hp3.trans (le_max_right _ _))
    · exact (min_le_right p r).trans (hr3.trans (le_max_right _ _))
  push Not at hsmall
  obtain ⟨hp3, hr3⟩ := hsmall
  have hp_seed : p ∣ 2 ^ a + 1 := (dvd_mul_right p r).trans hpr
  have hr_seed : r ∣ 2 ^ a + 1 := (dvd_mul_left r p).trans hpr
  have hp_info := hsync.1 p a hp hp3 (by omega) hp_seed
  have hr_info := hsync.1 r a hr hr3 (by omega) hr_seed
  have hdem := cancelled_shift_demands_dvd (by omega) hc hS heq hpr hpS hrS hne
  have hK₁ : K₁ < S.card := (le_max_left K₁ K₂).trans_lt hK
  have hK₂ : K₂ < S.card := (le_max_right K₁ K₂).trans_lt hK
  rcases Nat.even_or_odd a with ha_even | ha_odd
  · obtain ⟨hp4, hpv1⟩ := hp_info.2.2.2.1 ha_even
    obtain ⟨hr4, hrv1⟩ := hr_info.2.2.2.1 ha_even
    have h4a : 4 ∣ a → p % 8 = 1 ∧ r % 8 = 1 := fun h4 =>
      ⟨hp_info.2.2.2.2.1 h4, hr_info.2.2.2.2.1 h4⟩
    exact (hB₁ a S ha ha_even hcard hK₁ hsub hS heq p r hp hr hp3 hr3 hpr hpS hrS hne
      hp_info.1 hr_info.1 hp4 hr4 hpv1 hrv1 h4a hdem).trans
      ((le_max_left B₁ B₂).trans (le_max_left _ 3))
  · have h3_seed : 3 ∣ 2 ^ a + 1 := hsync.2 a ha_odd
    have h3_loc : 3 ∣ c ∨ 3 ∈ S :=
      dvd_c_or_mem_S_of_dvd_seed (by omega) hc Nat.prime_three h3_seed hS heq
    have hcop_3p : Nat.Coprime 3 p :=
      Nat.prime_three.coprime_iff_not_dvd.mpr fun hd => by
        have := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd
        omega
    have hcop_3r : Nat.Coprime 3 r :=
      Nat.prime_three.coprime_iff_not_dvd.mpr fun hd => by
        have := (hr.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd
        omega
    have h3pr : 3 * p * r ∣ 2 ^ a + 1 := by
      rw [mul_assoc]
      exact (hcop_3p.mul_right hcop_3r).mul_dvd_of_dvd_of_dvd h3_seed hpr
    have ha_fac0 : a.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd =>
        Nat.not_even_iff_odd.mpr ha_odd (even_iff_two_dvd.mpr hd)
    have hp_ord1 : (orderOf (2 : ZMod p)).factorization 2 = 1 := by
      rw [hp_info.1, ha_fac0]
    have hr_ord1 : (orderOf (2 : ZMod r)).factorization 2 = 1 := by
      rw [hr_info.1, ha_fac0]
    exact (hB₂ a S ha ha_odd hcard hK₂ hsub hS heq h3_loc p r hp hr hp3 hr3 h3pr hpS hrS hne
      hp_ord1 hr_ord1 (hp_info.2.2.2.2.2 ha_odd) (hr_info.2.2.2.2.2 ha_odd)
      hp_info.2.2.1 hr_info.2.2.1 hdem).trans
      ((le_max_right B₁ B₂).trans (le_max_left _ 3))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3_H2_R1
