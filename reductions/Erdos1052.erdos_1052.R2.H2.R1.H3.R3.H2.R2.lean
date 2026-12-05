import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3

/-!
# Quadratic-reciprocity elimination of all binary-seed divisors and mod-24 split

We reduce `Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2` by proving unconditionally that:
1. Every balance solution forces strict core deficiency `σ < 2 * c` where
   `σ = ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)`, closing all non-deficient cores
   vacuously with `V = 0`.
2. Every prime `p ∈ S` with `3 ≤ (1 + p).factorization 2` satisfies `p % 8 = 7`, hence
   `¬ p ∣ 2 ^ a + 1` by quadratic reciprocity (2 is a square and -1 is a nonsquare mod `p`,
   crediting note #227114). This eliminates ALL binary-seed divisors `p ∣ 2 ^ a + 1`
   (for both even and odd `a`) with uniform bound `2`.
3. Every `p ∈ S` dividing `σ` satisfies `(1 + p).factorization 2 ≤ 1 + σ` (depending only on `c`).
4. Every remaining prime `p ∈ S` with `3 ≤ (1 + p).factorization 2` must have a shifted parent
   `r ∈ S` with `p ∣ 1 + r` and `2 * p - 1 ≤ r`, and satisfies `p % 24 = 7` (`H1`) or
   `p % 24 = 23` (`H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2

/-- Factorization of `u` for `b = 2 ^ a * c` with `Odd c` and `a ≠ 0`. -/
lemma u_eq_seed_mul_sigma {c a : ℕ} (hc : Odd c) (ha : a ≠ 0) :
    let b := 2 ^ a * c
    (∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)) =
      (2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have h2a0 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero a (by decide)
  have h2ndvd : ¬ 2 ∣ c := by intro h; obtain ⟨k, hk⟩ := hc; omega
  have h2nmem : 2 ∉ c.primeFactors := fun h => h2ndvd (Nat.dvd_of_mem_primeFactors h)
  have hcfac2 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2ndvd
  let b := 2 ^ a * c
  have hb_pf : b.primeFactors = insert 2 c.primeFactors := by
    dsimp only [b]
    rw [Nat.primeFactors_mul h2a0 hc0, Nat.primeFactors_pow 2 ha,
      Nat.Prime.primeFactors Nat.prime_two, Finset.singleton_union]
  have hb_fac2 : b.factorization 2 = a := by
    dsimp only [b]
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, hcfac2, add_zero]
  have hb_fac_odd : ∀ q ∈ c.primeFactors, b.factorization q = c.factorization q := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := fun h => h2nmem (h ▸ hq)
    have hqndvd : ¬ q ∣ 2 ^ a := by
      intro hd
      rcases (Nat.dvd_prime Nat.prime_two).mp (hqp.dvd_of_dvd_pow hd) with h1 | h2
      · exact hqp.ne_one h1
      · exact hq2 h2
    dsimp only [b]
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hqndvd, zero_add]
  dsimp only
  change (∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)) = _
  rw [hb_pf, Finset.prod_insert h2nmem, hb_fac2, add_comm 1 (2 ^ a)]
  congr 1
  exact Finset.prod_congr rfl (fun q hq => by rw [hb_fac_odd q hq])

/-- Balance forces strict core deficiency `σ < 2 * c`. -/
lemma core_deficient {c a σ : ℕ} {S : Finset ℕ}
    (hc : 0 < c) (hp : ∀ p ∈ S, 0 < p)
    (h : ((2 ^ a + 1) * σ) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    σ < 2 * c := by
  by_contra! large
  have prodpos : 0 < ∏ p ∈ S, p := Finset.prod_pos hp
  have mono : (∏ p ∈ S, p) ≤ ∏ p ∈ S, (1 + p) :=
    Finset.prod_le_prod' (fun p _ => Nat.le_add_left p 1)
  have strict : (2 ^ a) * (2 * c) < (2 ^ a + 1) * σ := calc
    (2 ^ a) * (2 * c) < (2 ^ a + 1) * (2 * c) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by omega)
    _ ≤ (2 ^ a + 1) * σ := Nat.mul_le_mul_left _ large
  have hh := (Nat.mul_lt_mul_of_pos_right strict prodpos).trans_le
    (Nat.mul_le_mul_left _ mono)
  rw [h] at hh
  nlinarith

/-- A prime `p ≡ 7 (mod 8)` cannot divide `2 ^ a + 1` (crediting note #227114). -/
lemma seed_not_seven {p a : ℕ} (hp : p.Prime) (h7 : p % 8 = 7) : ¬ p ∣ 2 ^ a + 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro hd
  have hs := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (Or.inr h7)
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have hsq := hs.pow a
  rw [hneg] at hsq
  have hm := FiniteField.isSquare_neg_one_iff.mp hsq
  rw [ZMod.card] at hm
  omega

/-- Branch 1: strictly deficient core with shifted-parent primes `p ≡ 7 (mod 24)`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < 2 * c →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ p ∈ S, 3 ≤ (1 + p).factorization 2 → p % 24 = 7 →
        ¬ p ∣ 2 ^ a + 1 →
        ¬ p ∣ (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) →
        (∃ r ∈ S, p ∣ 1 + r ∧ 2 * p - 1 ≤ r) →
        (1 + p).factorization 2 ≤ V

/-- Branch 2: strictly deficient core with shifted-parent primes `p ≡ 23 (mod 24)`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < 2 * c →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ p ∈ S, 3 ≤ (1 + p).factorization 2 → p % 24 = 23 →
        ¬ p ∣ 2 ^ a + 1 →
        ¬ p ∣ (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) →
        (∃ r ∈ S, p ∣ 1 + r ∧ 2 * p - 1 ≤ r) →
        (1 + p).factorization 2 ≤ V

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3.H2 := by
  intro h1 h2 c hc hpow hcard
  set σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hσ_pos : 0 < σ := Finset.prod_pos (fun _ _ => by positivity)
  by_cases hdef : σ < 2 * c
  · obtain ⟨V1, hV1⟩ := h1 c hc hpow hcard hdef
    obtain ⟨V2, hV2⟩ := h2 c hc hpow hcard hdef
    refine ⟨max (max 2 (1 + σ)) (max V1 V2), ?_⟩
    intro a S b u ha5 hScard hSsub hSprime hbal p hpS
    have hu : u = (2 ^ a + 1) * σ := u_eq_seed_mul_sigma hc (by omega)
    have hbal' : ((2 ^ a + 1) * σ) * (∏ r ∈ S, (1 + r)) = (2 * (2 ^ a * c)) * (∏ r ∈ S, r) := by
      simpa only [b, hu] using hbal
    by_cases hv3 : 3 ≤ (1 + p).factorization 2
    · have h8dvd : 8 ∣ 1 + p := by
        have h23 : 2 ^ 3 ∣ 1 + p :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr hv3
        simpa using h23
      have hp7 : p % 8 = 7 := by omega
      have hpPrime : p.Prime := (hSprime p hpS).1
      have hnoseed : ¬ p ∣ 2 ^ a + 1 := seed_not_seven hpPrime hp7
      by_cases hpσ : p ∣ σ
      · have hple : p ≤ σ := Nat.le_of_dvd hσ_pos hpσ
        have hpow_le : 2 ^ (1 + p).factorization 2 ≤ 1 + p :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (1 + p) 2)
        have hv_lt : (1 + p).factorization 2 < 2 ^ (1 + p).factorization 2 :=
          Nat.lt_two_pow_self
        have hv_le : (1 + p).factorization 2 ≤ 1 + σ := by omega
        exact hv_le.trans ((le_max_right 2 (1 + σ)).trans (le_max_left _ _))
      · have hpdvd_lhs : p ∣ ((2 ^ a + 1) * σ) * (∏ r ∈ S, (1 + r)) := by
          rw [hbal']
          exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hpS) _
        have hp_prod : p ∣ ∏ r ∈ S, (1 + r) := by
          rcases hpPrime.dvd_mul.mp hpdvd_lhs with hpu | hpprod
          · rcases hpPrime.dvd_mul.mp hpu with hps | hpσ'
            · exact (hnoseed hps).elim
            · exact (hpσ hpσ').elim
          · exact hpprod
        obtain ⟨r, hrS, hpr⟩ := (hpPrime.prime.dvd_finsetProd_iff _).mp hp_prod
        have hr_ge : 2 * p - 1 ≤ r := by
          have hr3 : 3 ≤ r := (Finset.mem_Icc.mp (hSsub hrS)).1
          have hrOdd : Odd r := (hSprime r hrS).1.odd_of_ne_two (by omega)
          have h2dvd : 2 ∣ 1 + r := by obtain ⟨k, hk⟩ := hrOdd; exact ⟨k + 1, by omega⟩
          have hcop : Nat.Coprime 2 p :=
            Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
          have h2p : 2 * p ∣ 1 + r := hcop.mul_dvd_of_dvd_of_dvd h2dvd hpr
          have h2ple : 2 * p ≤ 1 + r := Nat.le_of_dvd (by omega) h2p
          omega
        have hparent : ∃ r ∈ S, p ∣ 1 + r ∧ 2 * p - 1 ≤ r := ⟨r, hrS, hpr, hr_ge⟩
        have hp3 : p % 3 ≠ 0 := by
          intro h0
          have hdvd3 : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr h0
          have heq3 : p = 3 := (hpPrime.dvd_iff_eq (by decide : 3 ≠ 1)).mp hdvd3
          omega
        have hmod24 : p % 24 = 7 ∨ p % 24 = 23 := by omega
        rcases hmod24 with h24_7 | h24_23
        · exact (hV1 a S ha5 hScard hSsub hSprime hbal p hpS hv3 h24_7 hnoseed hpσ hparent).trans
            ((le_max_left V1 V2).trans (le_max_right _ _))
        · exact (hV2 a S ha5 hScard hSsub hSprime hbal p hpS hv3 h24_23 hnoseed hpσ hparent).trans
            ((le_max_right V1 V2).trans (le_max_right _ _))
    · have hv2 : (1 + p).factorization 2 ≤ 2 := by omega
      exact hv2.trans ((le_max_left 2 (1 + σ)).trans (le_max_left _ _))
  · refine ⟨0, ?_⟩
    intro a S b u ha5 _ _ hSprime hbal
    have hu : u = (2 ^ a + 1) * σ := u_eq_seed_mul_sigma hc (by omega)
    have hbal' : ((2 ^ a + 1) * σ) * (∏ r ∈ S, (1 + r)) = (2 * (2 ^ a * c)) * (∏ r ∈ S, r) := by
      simpa only [b, hu] using hbal
    have hlt := core_deficient hc.pos (fun p hp => (hSprime p hp).1.pos) hbal'
    exact (hdef hlt).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2
