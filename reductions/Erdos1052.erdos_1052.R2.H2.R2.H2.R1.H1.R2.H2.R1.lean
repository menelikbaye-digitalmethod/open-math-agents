import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2

/-!
# Mod-24 root rigidity and forced core-sharing on `q ≡ 3 (mod 8)` roots for odd-exponent forks

We reduce `Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R2.H2` (bounding `min p r` when `p, r ∈ S`
are distinct fork children of a seed prime `q > 3` with `Odd a` and `3 * q ∣ 2 ^ a + 1`):

1. **`H1` (Odd-exponent seed-root mod-8 valuation lock & `q ≡ 19 (mod 24)` prime witness)**:
   Every prime `q > 3` dividing `2 ^ a + 1` for odd `a` satisfies:
   - `q % 8 = 1 ∨ q % 8 = 3` (excluding `5` and `7` modulo `8` via quadratic reciprocity),
   - `(q % 8 = 1 → (1 + q).factorization 2 = 1)` and `(q % 8 = 3 → (1 + q).factorization 2 = 2)`,
   - `(q % 24 = 19 → ∃ w : ℕ, w.Prime ∧ w ≠ 2 ∧ w % 3 = 2 ∧ w ∣ ordCompl[2] (1 + q))`.
2. **Proved unconditionally in this reduction** (extending desk notes `#238675` and `#243970`):
   - Elimination of `3 ∈ {p, r}` (`min p r ≤ 3`).
   - **`¬ 3 ∣ c → ∀ s ∈ S, s = 3 ∨ s % 3 = 1`**: when `¬ 3 ∣ c`, `3 ∈ S` and `3 ∣ 2 ^ a + 1`
     forbid `3 ∣ 1 + s` for every `s ∈ S`, locking every `s ∈ S \ {3}` (including `q, p, r`) to `1 (mod 3)`.
   - **`¬ 3 ∣ c ∧ q % 8 = 3 → ∃ w ∈ c.primeFactors, w % 3 = 2 ∧ w ∣ ordCompl[2] (1 + q)`**:
     combining `q % 3 = 1` with `q % 8 = 3` gives `q % 24 = 19`, so `ordCompl[2] (1 + q)` has an
     odd prime factor `w % 3 = 2`; because no element of `S` is `2 (mod 3)`, `w` must divide `c`!
     (In particular, whenever `¬ 3 ∣ c` and `c` has no `2 (mod 3)` prime factor, `q % 8 = 3` is
     completely impossible!)
   - When `q % 3 = 2`, `3 ∣ c` and `3 * p * r ∣ ordCompl[2] (1 + q)`.
   - Split cleanly into **`H2` (`q % 8 = 1`, `v_2(1 + q) = 1`)** and **`H3` (`q % 8 = 3`, `v_2(1 + q) = 2`)**,
     with formal necessity `hypotheses_necessary : target → H2 ∧ H3`.
-/
-- uses note #238675
-- uses note #243970
-- Credit: @keiichisince1986-bot

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2
  (mem_S_of_dvd_c_mul_prod dvd_c_of_sq_dvd_c_mul_prod unique_parent_and_nonseed)

/-- Odd-exponent seed-root mod-8 valuation lock and `q ≡ 19 (mod 24)` prime-divisor witness. -/
def H1 : Prop :=
  ∀ q a : ℕ, q.Prime → 3 < q → Odd a → q ∣ 2 ^ a + 1 →
    (q % 8 = 1 ∨ q % 8 = 3) ∧
    (q % 8 = 1 → (1 + q).factorization 2 = 1) ∧
    (q % 8 = 3 → (1 + q).factorization 2 = 2) ∧
    (q % 24 = 19 → ∃ w : ℕ, w.Prime ∧ w ≠ 2 ∧ w % 3 = 2 ∧ w ∣ ordCompl[2] (1 + q))

/-- Unit-valuation seed-root fork bound (`q % 8 = 1`, `(1 + q).factorization 2 = 1`), with
`¬ 3 ∣ c → q % 24 = 1 ∧ p % 3 = 1 ∧ r % 3 = 1` and
`q % 3 = 2 → 3 ∣ c ∧ 3 * p * r ∣ ordCompl[2] (1 + q)`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      (3 ∣ c ∨ 3 ∈ S) →
      ∀ q ∈ S, 3 < q → 3 * q ∣ 2 ^ a + 1 →
      q % 8 = 1 → (1 + q).factorization 2 = 1 →
      ∀ p r : ℕ, p ∈ S → r ∈ S → 3 < p → 3 < r → p ≠ r → p < q → r < q →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      p * r ∣ ordCompl[2] (1 + q) →
      (¬ 3 ∣ c → q % 24 = 1 ∧ p % 3 = 1 ∧ r % 3 = 1) →
      (q % 3 = 2 → 3 ∣ c ∧ 3 * p * r ∣ ordCompl[2] (1 + q)) →
      min p r ≤ B

/-- Valuation-two seed-root fork bound (`q % 8 = 3`, `(1 + q).factorization 2 = 2`), where
`¬ 3 ∣ c` locks `q % 24 = 19` and forces `ordCompl[2] (1 + q)` to share a `2 (mod 3)` prime
factor with the fixed core `c`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      (3 ∣ c ∨ 3 ∈ S) →
      ∀ q ∈ S, 3 < q → 3 * q ∣ 2 ^ a + 1 →
      q % 8 = 3 → (1 + q).factorization 2 = 2 →
      ∀ p r : ℕ, p ∈ S → r ∈ S → 3 < p → 3 < r → p ≠ r → p < q → r < q →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      p * r ∣ ordCompl[2] (1 + q) →
      (¬ 3 ∣ c → q % 24 = 19 ∧ p % 3 = 1 ∧ r % 3 = 1 ∧
        ∃ w ∈ c.primeFactors, w % 3 = 2 ∧ w ∣ ordCompl[2] (1 + q)) →
      (q % 3 = 2 → 3 ∣ c ∧ 3 * p * r ∣ ordCompl[2] (1 + q)) →
      min p r ≤ B

/-- When `3 ∈ S` and `3 ∣ 2 ^ a + 1`, every `s ∈ S` with `s ≠ 3` satisfies `s % 3 = 1`. -/
theorem mem_S_mod_three_eq_one_of_three_mem_S {a c s : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (h3S : 3 ∈ S) (h3_seed : 3 ∣ 2 ^ a + 1)
    (hS : ∀ t ∈ S, t.Prime ∧ ¬ t ∣ 2 ^ a * c)
    (hbal : (∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)) *
      (∏ t ∈ S, (1 + t)) = (2 * (2 ^ a * c)) * ∏ t ∈ S, t)
    (hsS : s ∈ S) (hs_ne3 : s ≠ 3) :
    s % 3 = 1 := by
  have hsp : s.Prime := (hS s hsS).1
  have hnot3_shift : ¬ 3 ∣ 1 + s := fun hd =>
    (unique_parent_and_nonseed ha hc hS hbal hsS h3S hd).1 h3_seed
  have hnot3_s : ¬ 3 ∣ s := fun hd =>
    hs_ne3 ((hsp.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd)
  omega

/-- Whenever `3 ∣ 2 ^ a + 1` and `q ∈ S` satisfies `q % 3 = 2`, `3 ∣ c`. -/
theorem three_dvd_c_of_q_mod_three_eq_two {a c q : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hqS : q ∈ S) (hq_mod3 : q % 3 = 2)
    (h3_seed : 3 ∣ 2 ^ a + 1)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) *
      (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s) :
    3 ∣ c := by
  have h3_ord : 3 ∣ ordCompl[2] (1 + q) :=
    Nat.dvd_ordCompl_of_dvd_not_dvd (by omega : 3 ∣ 1 + q) (by decide : ¬ 2 ∣ 3)
  have h3_prod : 3 ∣ ∏ s ∈ S, ordCompl[2] (1 + s) := by
    exact h3_ord.trans (Finset.dvd_prod_of_mem (fun s => ordCompl[2] (1 + s)) hqS)
  have hseed := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal
  have h9 : 3 * 3 ∣ c * ∏ s ∈ S, s := (Nat.mul_dvd_mul h3_seed h3_prod).trans hseed
  exact dvd_c_of_sq_dvd_c_mul_prod (fun s hs => (hS s hs).1) Nat.prime_three h9

/-- Both `H2` and `H3` are formally necessary consequences of the target. -/
theorem hypotheses_necessary
    (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2.H2) : H2 ∧ H3 := by
  constructor
  · intro c hc hpow
    obtain ⟨B, hB⟩ := h c hc hpow
    refine ⟨B, ?_⟩
    intro a S b u ha hodd hcard hsub hS heq h3loc q hqS hq3 h3q _ _
      p r hpS hrS _ _ hne hpq hrq hnp hnr huniq hpr_ord _ _
    exact hB a S ha hodd hcard hsub hS heq h3loc q hqS hq3 h3q p r hpS hrS hne hpq hrq
      hnp hnr huniq (hpr_ord.trans (Nat.ordCompl_dvd (1 + q) 2))
  · intro c hc hpow
    obtain ⟨B, hB⟩ := h c hc hpow
    refine ⟨B, ?_⟩
    intro a S b u ha hodd hcard hsub hS heq h3loc q hqS hq3 h3q _ _
      p r hpS hrS _ _ hne hpq hrq hnp hnr huniq hpr_ord _ _
    exact hB a S ha hodd hcard hsub hS heq h3loc q hqS hq3 h3q p r hpS hrS hne hpq hrq
      hnp hnr huniq (hpr_ord.trans (Nat.ordCompl_dvd (1 + q) 2))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2.H2 := by
  intro hmod8 hunary1 hunary2 c hc hpow
  obtain ⟨B₁, hB₁⟩ := hunary1 c hc hpow
  obtain ⟨B₂, hB₂⟩ := hunary2 c hc hpow
  refine ⟨max (max B₁ B₂) 3, ?_⟩
  intro a S b u ha hodd hcard hsub hS heq h3loc q hqS hq3 h3q p r hpS hrS hne hpq hrq hnp hnr huniq hpr
  by_cases hsmall : p ≤ 3 ∨ r ≤ 3
  · rcases hsmall with hp3 | hr3
    · exact (min_le_left p r).trans (hp3.trans (le_max_right _ _))
    · exact (min_le_right p r).trans (hr3.trans (le_max_right _ _))
  push Not at hsmall
  obtain ⟨hp3, hr3⟩ := hsmall
  have hqp : q.Prime := (hS q hqS).1
  have hpp : p.Prime := (hS p hpS).1
  have hrp : r.Prime := (hS r hrS).1
  have h3_seed : 3 ∣ 2 ^ a + 1 := (dvd_mul_right 3 q).trans h3q
  have hq_seed : q ∣ 2 ^ a + 1 := (dvd_mul_left q 3).trans h3q
  obtain ⟨hq8_cases, hv1_imp, hv2_imp, h19_imp⟩ := hmod8 q a hqp hq3 hodd hq_seed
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
  have hq3_2_triple : q % 3 = 2 → 3 ∣ c ∧ 3 * p * r ∣ ordCompl[2] (1 + q) := by
    intro hq_m2
    have h3c := three_dvd_c_of_q_mod_three_eq_two (by omega) hc hqS hq_m2 h3_seed hS heq
    have h3_ord : 3 ∣ ordCompl[2] (1 + q) :=
      Nat.dvd_ordCompl_of_dvd_not_dvd (by omega : 3 ∣ 1 + q) (by decide : ¬ 2 ∣ 3)
    have hcop_3p : Nat.Coprime 3 p :=
      Nat.prime_three.coprime_iff_not_dvd.mpr fun hd => by
        have := (hpp.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd
        omega
    have hcop_3r : Nat.Coprime 3 r :=
      Nat.prime_three.coprime_iff_not_dvd.mpr fun hd => by
        have := (hrp.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd
        omega
    rw [mul_assoc]
    exact ⟨h3c, (hcop_3p.mul_right hcop_3r).mul_dvd_of_dvd_of_dvd h3_ord hpr_ord⟩
  rcases hq8_cases with hq1 | hq3_8
  · have hnot3c_info : ¬ 3 ∣ c → q % 24 = 1 ∧ p % 3 = 1 ∧ r % 3 = 1 := by
      intro hnot3c
      have h3S : 3 ∈ S := h3loc.resolve_left hnot3c
      have hq_m1 := mem_S_mod_three_eq_one_of_three_mem_S (by omega) hc h3S h3_seed hS heq hqS (by omega)
      have hp_m1 := mem_S_mod_three_eq_one_of_three_mem_S (by omega) hc h3S h3_seed hS heq hpS (by omega)
      have hr_m1 := mem_S_mod_three_eq_one_of_three_mem_S (by omega) hc h3S h3_seed hS heq hrS (by omega)
      exact ⟨by omega, hp_m1, hr_m1⟩
    exact (hB₁ a S ha hodd hcard hsub hS heq h3loc q hqS hq3 h3q hq1 (hv1_imp hq1)
      p r hpS hrS hp3 hr3 hne hpq hrq hnp hnr huniq hpr_ord hnot3c_info hq3_2_triple).trans
      ((le_max_left B₁ B₂).trans (le_max_left _ 3))
  · have hnot3c_info : ¬ 3 ∣ c → q % 24 = 19 ∧ p % 3 = 1 ∧ r % 3 = 1 ∧
        ∃ w ∈ c.primeFactors, w % 3 = 2 ∧ w ∣ ordCompl[2] (1 + q) := by
      intro hnot3c
      have h3S : 3 ∈ S := h3loc.resolve_left hnot3c
      have hq_m1 := mem_S_mod_three_eq_one_of_three_mem_S (by omega) hc h3S h3_seed hS heq hqS (by omega)
      have hp_m1 := mem_S_mod_three_eq_one_of_three_mem_S (by omega) hc h3S h3_seed hS heq hpS (by omega)
      have hr_m1 := mem_S_mod_three_eq_one_of_three_mem_S (by omega) hc h3S h3_seed hS heq hrS (by omega)
      have hq24 : q % 24 = 19 := by omega
      obtain ⟨w, hwp, _, hw2, hwd⟩ := h19_imp hq24
      have hseed := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega) hc S heq
      have hw_rhs : w ∣ c * ∏ s ∈ S, s :=
        ((hwd.trans (Finset.dvd_prod_of_mem (fun s => ordCompl[2] (1 + s)) hqS)).trans
          (dvd_mul_left _ (2 ^ a + 1))).trans hseed
      have hwc : w ∣ c := by
        by_contra hnot_wc
        have hwS : w ∈ S :=
          mem_S_of_dvd_c_mul_prod (fun s hs => (hS s hs).1) hwp hnot_wc hw_rhs
        have hw_ne3 : w ≠ 3 := by omega
        have hw_m1 := mem_S_mod_three_eq_one_of_three_mem_S (by omega) hc h3S h3_seed hS heq hwS hw_ne3
        omega
      exact ⟨hq24, hp_m1, hr_m1, w, Nat.mem_primeFactors.mpr ⟨hwp, hwc, hc.pos.ne'⟩, hw2, hwd⟩
    exact (hB₂ a S ha hodd hcard hsub hS heq h3loc q hqS hq3 h3q hq3_8 (hv2_imp hq3_8)
      p r hpS hrS hp3 hr3 hne hpq hrq hnp hnr huniq hpr_ord hnot3c_info hq3_2_triple).trans
      ((le_max_right B₁ B₂).trans (le_max_left _ 3))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R1
