import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2

/-!
# Biquadratic mod-8 order lock (`4 ∣ a`) vs Fermat-5 seed-core dichotomy (`a ≡ 2 (mod 4)`) for even-exponent forks

We reduce `Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R2.H1` (bounding `min p r` when `p, r ∈ S` are
distinct fork children of a seed prime `q > 3` dividing `2 ^ a + 1` with `Even a`, `q % 4 = 1`, and
`(1 + q).factorization 2 = 1`) orthogonally to grandchild-companion cutoffs (`.R1`):

1. **`H1` (Biquadratic mod-8 / order-8 law for `4 ∣ a` and Fermat-5 law for `a % 4 = 2`)**:
   - Whenever `4 ∣ a` and a prime `q > 3` divides `2 ^ a + 1`, `q % 8 = 1`,
     `8 ∣ orderOf (2 : ZMod q)`, and `¬ 5 ∣ 2 ^ a + 1`.
   - Whenever `a % 4 = 2`, `5 ∣ 2 ^ a + 1`.
2. **Proved unconditionally in this reduction**:
   - Elimination of `p ≤ 5 ∨ r ≤ 5` (`min p r ≤ 5`), leaving `5 < p`, `5 < r`, and `5 < q`
     (in fact `p * r ≥ 6 * 6`, so `35 ≤ q`), together with `p * r ∣ ordCompl[2] (1 + q)`.
   - Splitting `Even a` (`5 ≤ a`) into `4 ∣ a` (`8 ≤ a`) vs `a % 4 = 2` (`6 ≤ a`):
     - **`H2` (`4 ∣ a`, `8 ≤ a`)**: locks `q % 8 = 1`, `8 ∣ orderOf (2 : ZMod q)`, and
       `¬ 5 ∣ 2 ^ a + 1`.
     - **`H3` (`a % 4 = 2`, `6 ≤ a`)**: `5 ∣ 2 ^ a + 1` forces `5 * q ∣ 2 ^ a + 1` and
       `5 ∣ c ∨ 5 ∈ S`; whenever `¬ 5 ∣ c`, `5 ∈ S` forbids `5 ∣ 1 + s` across all `s ∈ S`
       (eliminating `q % 20 = 9` completely); whenever `q % 5 = 4`, `25 ∣ c * ∏ s ∈ S, s` forces
       `5 ∣ c` and `5 * p * r ∣ ordCompl[2] (1 + q)`.
   - Formal necessity (`hypotheses_necessary : target → H2 ∧ H3`).
-/

-- uses note #233731
-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R2.H1.R2 of step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R2.H1
-- Credit: @keiichisince1986-bot

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R2

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2
  (mem_S_of_dvd_c_mul_prod dvd_c_of_sq_dvd_c_mul_prod unique_parent_and_nonseed)

/-- Biquadratic mod-8 / order-8 law for `4 ∣ a` and `5 ∣ 2 ^ a + 1` for `a % 4 = 2`. -/
def H1 : Prop :=
  (∀ q a : ℕ, q.Prime → 3 < q → 4 ∣ a → q ∣ 2 ^ a + 1 →
    q % 8 = 1 ∧ 8 ∣ orderOf (2 : ZMod q) ∧ ¬ 5 ∣ 2 ^ a + 1) ∧
  (∀ a : ℕ, a % 4 = 2 → 5 ∣ 2 ^ a + 1)

/-- Doubly-even exponent branch (`4 ∣ a`, `8 ≤ a`): every seed root `q` satisfies `q % 8 = 1`,
`8 ∣ orderOf (2 : ZMod q)`, and `¬ 5 ∣ 2 ^ a + 1`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      8 ≤ a → 4 ∣ a → ¬ 5 ∣ 2 ^ a + 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ q ∈ S, 5 < q → q ∣ 2 ^ a + 1 →
      q % 8 = 1 → 8 ∣ orderOf (2 : ZMod q) → (1 + q).factorization 2 = 1 →
      ∀ p r : ℕ, p ∈ S → r ∈ S → 5 < p → 5 < r → p ≠ r → p < q → r < q →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      p * r ∣ ordCompl[2] (1 + q) →
      ¬ p * p ∣ ordCompl[2] (1 + q) → ¬ r * r ∣ ordCompl[2] (1 + q) →
      min p r ≤ B

/-- Singly-even exponent branch (`a % 4 = 2`, `6 ≤ a`): `5 * q ∣ 2 ^ a + 1` and `5 ∣ c ∨ 5 ∈ S`,
forbidding `5 ∣ 1 + s` (`s ∈ S`) whenever `¬ 5 ∣ c` and forcing `5 ∣ c ∧ 5 * p * r ∣ ordCompl[2] (1 + q)`
whenever `q % 5 = 4`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      6 ≤ a → a % 4 = 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      (5 ∣ c ∨ 5 ∈ S) →
      ∀ q ∈ S, 5 < q → 5 * q ∣ 2 ^ a + 1 →
      q % 4 = 1 → (1 + q).factorization 2 = 1 →
      ∀ p r : ℕ, p ∈ S → r ∈ S → 5 < p → 5 < r → p ≠ r → p < q → r < q →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      p * r ∣ ordCompl[2] (1 + q) →
      ¬ p * p ∣ ordCompl[2] (1 + q) → ¬ r * r ∣ ordCompl[2] (1 + q) →
      (¬ 5 ∣ c → 5 ∈ S ∧ ∀ s ∈ S, ¬ 5 ∣ 1 + s) →
      (q % 5 = 4 → 5 ∣ c ∧ 5 * p * r ∣ ordCompl[2] (1 + q)) →
      min p r ≤ B

/-- Neither fork child `p ∈ S` can divide `ordCompl[2] (1 + q)` to multiplicity two. -/
theorem not_sq_child_dvd_ordCompl {a c q p : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hqS : q ∈ S) (hpS : p ∈ S)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) *
      (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s) :
    ¬ p * p ∣ ordCompl[2] (1 + q) := fun hsq =>
  (hS p hpS).2 (dvd_mul_of_dvd_right
    (dvd_c_of_sq_dvd_c_mul_prod (fun s hs => (hS s hs).1) (hS p hpS).1
      ((hsq.trans (Finset.dvd_prod_of_mem (fun s => ordCompl[2] (1 + s)) hqS)).trans
        ((dvd_mul_left _ (2 ^ a + 1)).trans
          (OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal)))) _)

/-- Whenever `5 ∣ 2 ^ a + 1` and `q ∈ S` satisfies `q % 5 = 4`, `5 ∣ c`. -/
theorem five_dvd_c_of_q_mod_five_eq_four {a c q : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hqS : q ∈ S) (hq_mod5 : q % 5 = 4)
    (h5_seed : 5 ∣ 2 ^ a + 1)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) *
      (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s) :
    5 ∣ c := by
  have h5_ord : 5 ∣ ordCompl[2] (1 + q) :=
    Nat.dvd_ordCompl_of_dvd_not_dvd (by omega : 5 ∣ 1 + q) (by decide : ¬ 2 ∣ 5)
  have h5_prod : 5 ∣ ∏ s ∈ S, ordCompl[2] (1 + s) :=
    h5_ord.trans (Finset.dvd_prod_of_mem (fun s => ordCompl[2] (1 + s)) hqS)
  have hseed := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal
  have h25 : 5 * 5 ∣ c * ∏ s ∈ S, s := (Nat.mul_dvd_mul h5_seed h5_prod).trans hseed
  exact dvd_c_of_sq_dvd_c_mul_prod (fun s hs => (hS s hs).1) (by decide : Nat.Prime 5) h25

/-- Both `H2` and `H3` are formally necessary consequences of the target. -/
theorem hypotheses_necessary
    (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2.H1) : H2 ∧ H3 := by
  constructor
  · intro c hc hpow
    obtain ⟨B, hB⟩ := h c hc hpow
    refine ⟨B, ?_⟩
    intro a S b u ha8 h4a _ hcard hsub hS heq q hqS hq5 hq_seed hq8 _ hv1
      p r hpS hrS _ _ hne hpq hrq hnp hnr huniq hpr_ord _ _
    obtain ⟨t, rfl⟩ := h4a
    exact hB (4 * t) S (by omega) ⟨2 * t, by ring⟩ hcard hsub hS heq
      q hqS (by omega) hq_seed (by omega) hv1
      p r hpS hrS hne hpq hrq hnp hnr huniq (hpr_ord.trans (Nat.ordCompl_dvd (1 + q) 2))
  · intro c hc hpow
    obtain ⟨B, hB⟩ := h c hc hpow
    refine ⟨B, ?_⟩
    intro a S b u ha6 ha4 hcard hsub hS heq _ q hqS hq5 h5q hq4 hv1
      p r hpS hrS _ _ hne hpq hrq hnp hnr huniq hpr_ord _ _ _ _
    have ha_even : Even a := ⟨a / 2, by omega⟩
    exact hB a S (by omega) ha_even hcard hsub hS heq
      q hqS (by omega) ((dvd_mul_left q 5).trans h5q) hq4 hv1
      p r hpS hrS hne hpq hrq hnp hnr huniq (hpr_ord.trans (Nat.ordCompl_dvd (1 + q) 2))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2.H1 := by
  intro haux hdiv4 hmod2 c hc hpow
  obtain ⟨B₁, hB₁⟩ := hdiv4 c hc hpow
  obtain ⟨B₂, hB₂⟩ := hmod2 c hc hpow
  refine ⟨max (max B₁ B₂) 5, ?_⟩
  intro a S b u ha heven hcard hsub hS heq q hqS hq3 hq_seed hq4 hv1
    p r hpS hrS hne hpq hrq hnp hnr huniq hpr
  by_cases hsmall : p ≤ 5 ∨ r ≤ 5
  · rcases hsmall with hp5 | hr5
    · exact (min_le_left p r).trans (hp5.trans (le_max_right _ _))
    · exact (min_le_right p r).trans (hr5.trans (le_max_right _ _))
  push Not at hsmall
  obtain ⟨hp5, hr5⟩ := hsmall
  have hq5 : 5 < q := by omega
  have hqp : q.Prime := (hS q hqS).1
  have hpp : p.Prime := (hS p hpS).1
  have hrp : r.Prime := (hS r hrS).1
  have hp_cop2 : Nat.Coprime p 2 :=
    hpp.coprime_iff_not_dvd.mpr fun hd => by
      have := (Nat.prime_two.dvd_iff_eq hpp.ne_one).mp hd
      omega
  have hr_cop2 : Nat.Coprime r 2 :=
    hrp.coprime_iff_not_dvd.mpr fun hd => by
      have := (Nat.prime_two.dvd_iff_eq hrp.ne_one).mp hd
      omega
  have hpr_cop2v : Nat.Coprime (p * r) (2 ^ (1 + q).factorization 2) :=
    (hp_cop2.mul_left hr_cop2).pow_right _
  have hpr_ord : p * r ∣ ordCompl[2] (1 + q) := by
    have hproj := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [← hproj] at hpr
    exact hpr_cop2v.dvd_of_dvd_mul_left hpr
  have hnot_pp : ¬ p * p ∣ ordCompl[2] (1 + q) :=
    not_sq_child_dvd_ordCompl (by omega) hc hqS hpS hS heq
  have hnot_rr : ¬ r * r ∣ ordCompl[2] (1 + q) :=
    not_sq_child_dvd_ordCompl (by omega) hc hqS hrS hS heq
  obtain ⟨m, hm⟩ := heven
  have ha_mod4 : 4 ∣ a ∨ a % 4 = 2 := by omega
  rcases ha_mod4 with h4a | ha2
  · have ha8 : 8 ≤ a := by
      obtain ⟨t, rfl⟩ := h4a
      omega
    obtain ⟨hq8, hord8, hnot5⟩ := haux.1 q a hqp hq3 h4a hq_seed
    exact (hB₁ a S ha8 h4a hnot5 hcard hsub hS heq q hqS hq5 hq_seed hq8 hord8 hv1
      p r hpS hrS hp5 hr5 hne hpq hrq hnp hnr huniq hpr_ord hnot_pp hnot_rr).trans
      ((le_max_left B₁ B₂).trans (le_max_left _ 5))
  · have ha6 : 6 ≤ a := by omega
    have h5_seed : 5 ∣ 2 ^ a + 1 := haux.2 a ha2
    have hseed := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega) hc S heq
    have h5_rhs : 5 ∣ c * ∏ s ∈ S, s :=
      (h5_seed.trans (dvd_mul_right (2 ^ a + 1) _)).trans hseed
    have h5loc : 5 ∣ c ∨ 5 ∈ S := by
      by_cases h5c : 5 ∣ c
      · exact Or.inl h5c
      · exact Or.inr (mem_S_of_dvd_c_mul_prod (fun s hs => (hS s hs).1)
          (by decide : Nat.Prime 5) h5c h5_rhs)
    have h5q : 5 * q ∣ 2 ^ a + 1 := by
      have hcop5q : Nat.Coprime 5 q :=
        (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr fun hd => by
          have := (hqp.dvd_iff_eq (by decide : 5 ≠ 1)).mp hd
          omega
      exact hcop5q.mul_dvd_of_dvd_of_dvd h5_seed hq_seed
    have hnot5c_info : ¬ 5 ∣ c → 5 ∈ S ∧ ∀ s ∈ S, ¬ 5 ∣ 1 + s := by
      intro hnot5c
      have h5S : 5 ∈ S := h5loc.resolve_left hnot5c
      refine ⟨h5S, fun s hsS hd => ?_⟩
      exact (unique_parent_and_nonseed (by omega) hc hS heq hsS h5S hd).1 h5_seed
    have hq5_4_triple : q % 5 = 4 → 5 ∣ c ∧ 5 * p * r ∣ ordCompl[2] (1 + q) := by
      intro hq_m4
      have h5c := five_dvd_c_of_q_mod_five_eq_four (by omega) hc hqS hq_m4 h5_seed hS heq
      have h5_ord : 5 ∣ ordCompl[2] (1 + q) :=
        Nat.dvd_ordCompl_of_dvd_not_dvd (by omega : 5 ∣ 1 + q) (by decide : ¬ 2 ∣ 5)
      have hcop_5p : Nat.Coprime 5 p :=
        (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr fun hd => by
          have := (hpp.dvd_iff_eq (by decide : 5 ≠ 1)).mp hd
          omega
      have hcop_5r : Nat.Coprime 5 r :=
        (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr fun hd => by
          have := (hrp.dvd_iff_eq (by decide : 5 ≠ 1)).mp hd
          omega
      rw [mul_assoc]
      exact ⟨h5c, (hcop_5p.mul_right hcop_5r).mul_dvd_of_dvd_of_dvd h5_ord hpr_ord⟩
    exact (hB₂ a S ha6 ha2 hcard hsub hS heq h5loc q hqS hq5 h5q hq4 hv1
      p r hpS hrS hp5 hr5 hne hpq hrq hnp hnr huniq hpr_ord hnot_pp hnot_rr
      hnot5c_info hq5_4_triple).trans
      ((le_max_right B₁ B₂).trans (le_max_left _ 5))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R2
