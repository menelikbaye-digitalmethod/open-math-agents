import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3

/-!
# Core-deficiency closure, mod-4 congruence, and 5-adic relative-support split for `a ≡ 2 (mod 4)`

We reduce `Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2` by proving unconditionally that:
1. Every balance solution forces strict core deficiency `σ < 2 * c` where
   `σ = ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)`, closing all non-deficient cores
   vacuously with `B = 0`.
2. Since `a % 4 = 2` is even, `2 ^ a + 1 = (2 ^ (a / 2)) ^ 2 + 1`, so `-1` is a square modulo
   every prime divisor `q ∣ 2 ^ a + 1`, forcing `p % 4 = 1` and `r % 4 = 1`.
3. Also `5 ∣ 2 ^ a + 1`, so `5 ∣ c ∨ 5 ∈ S`.
4. Whenever `¬ 5 ∣ c` and `((2 ^ a + 1).primeFactors \ c.primeFactors).card ≤ 2`, we have
   `min p r ≤ 5` (crediting notes #229694 and #245640).

Closing pairs with `min p r ≤ 5` unconditionally (`B = 5`), we split strictly deficient cores
with `5 < p`, `5 < r`, `p % 4 = 1`, `r % 4 = 1` into:
- `H1`: `5 ∣ c` (core absorbs 5).
- `H2`: `¬ 5 ∣ c`, which forces `5 ∈ S` and `3 ≤ ((2 ^ a + 1).primeFactors \ c.primeFactors).card`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2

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

/-- For `a % 4 = 2`, `5` divides `2 ^ a + 1`. -/
lemma five_dvd_seed_of_mod4_eq2 {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 2 ^ a + 1 := by
  have hx : a = 2 * (2 * (a / 4) + 1) := by omega
  rw [hx, pow_mul]
  have ho : Odd (2 * (a / 4) + 1) := ⟨_, rfl⟩
  have hdiv := ho.nat_add_dvd_pow_add_pow (4 : ℕ) 1
  have h4 : (2 : ℕ) ^ 2 = 4 := by decide
  rw [h4]
  simpa only [one_pow] using hdiv

/-- For even `a`, every prime `q ∣ 2 ^ a + 1` satisfies `q % 4 = 1`. -/
lemma even_seed_mod_four {q a : ℕ} (hq : q.Prime) (ha : a % 2 = 0) (ha0 : 0 < a)
    (hd : q ∣ 2 ^ a + 1) : q % 4 = 1 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hodd : Odd (2 ^ a + 1) := ((by decide : Even (2 : ℕ)).pow_of_ne_zero (by omega)).add_one
    exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hd)
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod q) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have hsq : IsSquare (-1 : ZMod q) := by
    refine ⟨(2 : ZMod q) ^ (a / 2), ?_⟩
    rw [← hneg, ← pow_add, show a / 2 + a / 2 = a by omega]
  have hm := FiniteField.isSquare_neg_one_iff.mp hsq
  rw [ZMod.card] at hm
  omega

/-- Relative-support bound (crediting notes #229694 and #245640): if `¬ 5 ∣ c` and `5 < p, r`,
then `3 ≤ ((2 ^ a + 1).primeFactors \ c.primeFactors).card`. -/
lemma three_le_relative_seed_support {a c p r : ℕ}
    (ha : a % 4 = 2) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (hd : p * r ∣ 2 ^ a + 1)
    (hpc : ¬ p ∣ c) (hrc : ¬ r ∣ c) (h5c : ¬ 5 ∣ c)
    (hp5 : 5 < p) (hr5 : 5 < r) :
    3 ≤ ((2 ^ a + 1).primeFactors \ c.primeFactors).card := by
  have h0 : (2 : ℕ) ^ a + 1 ≠ 0 := Nat.succ_ne_zero _
  have h5 : 5 ∣ 2 ^ a + 1 := five_dvd_seed_of_mod4_eq2 ha
  have hpT : p ∈ (2 ^ a + 1).primeFactors \ c.primeFactors :=
    Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_right p r).trans hd, h0⟩,
      fun h => hpc (Nat.mem_primeFactors.mp h).2.1⟩
  have hrT : r ∈ (2 ^ a + 1).primeFactors \ c.primeFactors :=
    Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr, (dvd_mul_left r p).trans hd, h0⟩,
      fun h => hrc (Nat.mem_primeFactors.mp h).2.1⟩
  have h5T : 5 ∈ (2 ^ a + 1).primeFactors \ c.primeFactors :=
    Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h5, h0⟩,
      fun h => h5c (Nat.mem_primeFactors.mp h).2.1⟩
  have hs : ({p, r, 5} : Finset ℕ) ⊆ (2 ^ a + 1).primeFactors \ c.primeFactors := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hpT, hrT, h5T⟩
  have hcard := Finset.card_le_card hs
  have hpne5 : p ≠ 5 := by omega
  have hrne5 : r ≠ 5 := by omega
  simp [hne, hpne5, hrne5] at hcard
  exact hcard

/-- Branch 1: strictly deficient core divisible by 5, with `p % 4 = 1`, `r % 4 = 1`, `5 < p, r`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < 2 * c →
    5 ∣ c →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 4 = 2 →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      5 < p → 5 < r → p % 4 = 1 → r % 4 = 1 →
      min p r ≤ B

/-- Branch 2: strictly deficient core not divisible by 5, forcing `5 ∈ S` and at least three
relative seed prime factors outside `c`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < 2 * c →
    ¬ 5 ∣ c →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 4 = 2 → 5 ∈ S →
      3 ≤ ((2 ^ a + 1).primeFactors \ c.primeFactors).card →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      5 < p → 5 < r → p % 4 = 1 → r % 4 = 1 →
      min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3.H2 := by
  intro h1 h2 c hc hpow
  set σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  by_cases hdef : σ < 2 * c
  · by_cases h5c : 5 ∣ c
    · obtain ⟨B1, hB1⟩ := h1 c hc hpow hdef h5c
      refine ⟨max 5 B1, ?_⟩
      intro a S b u ha5 hScard hSsub hSprime hbal ha4 p r hp hr hpr hpS hrS hne
      by_cases h5 : p ≤ 5 ∨ r ≤ 5
      · exact (show min p r ≤ 5 by omega).trans (le_max_left 5 B1)
      · have hp5 : 5 < p := by omega
        have hr5 : 5 < r := by omega
        have hp4 : p % 4 = 1 :=
          even_seed_mod_four hp (by omega) (by omega) ((dvd_mul_right p r).trans hpr)
        have hr4 : r % 4 = 1 :=
          even_seed_mod_four hr (by omega) (by omega) ((dvd_mul_left r p).trans hpr)
        exact (hB1 a S ha5 hScard hSsub hSprime hbal ha4 p r hp hr hpr hpS hrS hne
          hp5 hr5 hp4 hr4).trans (le_max_right 5 B1)
    · obtain ⟨B2, hB2⟩ := h2 c hc hpow hdef h5c
      refine ⟨max 5 B2, ?_⟩
      intro a S b u ha5 hScard hSsub hSprime hbal ha4 p r hp hr hpr hpS hrS hne
      by_cases h5 : p ≤ 5 ∨ r ≤ 5
      · exact (show min p r ≤ 5 by omega).trans (le_max_left 5 B2)
      · have hp5 : 5 < p := by omega
        have hr5 : 5 < r := by omega
        have hp4 : p % 4 = 1 :=
          even_seed_mod_four hp (by omega) (by omega) ((dvd_mul_right p r).trans hpr)
        have hr4 : r % 4 = 1 :=
          even_seed_mod_four hr (by omega) (by omega) ((dvd_mul_left r p).trans hpr)
        have hpc : ¬ p ∣ c := fun hd => (hSprime p hpS).2 (dvd_mul_of_dvd_right hd _)
        have hrc : ¬ r ∣ c := fun hd => (hSprime r hrS).2 (dvd_mul_of_dvd_right hd _)
        have hrel : 3 ≤ ((2 ^ a + 1).primeFactors \ c.primeFactors).card :=
          three_le_relative_seed_support ha4 hp hr hne hpr hpc hrc h5c hp5 hr5
        have h5mem : 5 ∈ S := by
          have hseed : 2 ^ a + 1 ∣ c * ∏ q ∈ S, q :=
            (dvd_mul_right (2 ^ a + 1) _).trans
              (OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega) hc S hbal)
          have h5dvd : 5 ∣ c * ∏ q ∈ S, q := (five_dvd_seed_of_mod4_eq2 ha4).trans hseed
          have h5p : Nat.Prime 5 := by decide
          have h5prod : 5 ∣ ∏ q ∈ S, q := (h5p.dvd_mul.mp h5dvd).resolve_left h5c
          exact OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3.mem_prime_support_of_dvd
            (fun q hq => (hSprime q hq).1) h5p h5prod
        exact (hB2 a S ha5 hScard hSsub hSprime hbal ha4 h5mem hrel p r hp hr hpr hpS hrS hne
          hp5 hr5 hp4 hr4).trans (le_max_right 5 B2)
  · refine ⟨0, ?_⟩
    intro a S b u ha5 _ _ hSprime hbal
    have hu : u = (2 ^ a + 1) * σ := u_eq_seed_mul_sigma hc (by omega)
    have hbal' : ((2 ^ a + 1) * σ) * (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q) := by
      simpa only [b, hu] using hbal
    have hlt := core_deficient hc.pos (fun q hq => (hSprime q hq).1.pos) hbal'
    exact (hdef hlt).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2
