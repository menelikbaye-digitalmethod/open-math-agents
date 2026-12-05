import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3

/-!
# Core-deficiency closure and quadratic-reciprocity mod-8 split for odd-exponent seed pairs

We reduce `Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H1` by proving unconditionally that:
1. Every balance solution forces strict core deficiency `σ < 2 * c` where
   `σ = ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)`, closing all non-deficient cores
   vacuously with `B = 0`.
2. For odd `a`, every prime `q ∣ 2 ^ a + 1` satisfies `q % 8 = 1 ∨ q % 8 = 3`:
   - `q % 8 = 7` is impossible because `2` is a square and `-1` is a nonsquare in `ZMod q`.
   - `q % 8 = 5` is impossible because `-1` is a square and `2` is a nonsquare in `ZMod q`,
     whereas `2 ^ (2m + 1) = 2 * (2 ^ m) ^ 2` would force `2` to be a square.
3. Pairs involving `3` satisfy `min p r ≤ 3` immediately.

This splits the remaining pairs `(p, r)` on strictly deficient cores with `3 < p`, `3 < r` into:
- `H1`: both `p % 8 = 1` and `r % 8 = 1`.
- `H2`: at least one of `p, r` satisfies `q % 8 = 3`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R2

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

/-- For odd `a`, every prime `q ∣ 2 ^ a + 1` satisfies `q % 8 = 1 ∨ q % 8 = 3`. -/
lemma odd_seed_mod_eight {q a : ℕ} (hq : q.Prime) (ha : a % 2 = 1) (hd : q ∣ 2 ^ a + 1) :
    q % 8 = 1 ∨ q % 8 = 3 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hodd : Odd (2 ^ a + 1) := ((by decide : Even (2 : ℕ)).pow_of_ne_zero (by omega)).add_one
    exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hd)
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod q) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have hne7 : q % 8 ≠ 7 := by
    intro h7
    have hs := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inr h7)
    have hsq := hs.pow a
    rw [hneg] at hsq
    have hm := FiniteField.isSquare_neg_one_iff.mp hsq
    rw [ZMod.card] at hm
    omega
  have hne5 : q % 8 ≠ 5 := by
    intro h5
    have h2nsq : ¬ IsSquare (2 : ZMod q) := by
      rw [ZMod.exists_sq_eq_two_iff hq2]
      omega
    have hneg1_sq : IsSquare (-1 : ZMod q) := by
      rw [FiniteField.isSquare_neg_one_iff, ZMod.card]
      omega
    obtain ⟨y, hy⟩ := hneg1_sq
    set m := a / 2
    have haeq : a = 2 * m + 1 := by omega
    have h2ne0 : (2 : ZMod q) ≠ 0 := by
      intro h0
      have h2cast : ((2 : ℕ) : ZMod q) = 0 := by simpa using h0
      have hqdvd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2cast
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hqdvd2)
    have h2mne0 : (2 : ZMod q) ^ m ≠ 0 := pow_ne_zero m h2ne0
    have h2eq : (2 : ZMod q) = (y * ((2 : ZMod q) ^ m)⁻¹) * (y * ((2 : ZMod q) ^ m)⁻¹) := by
      have hmul : (2 : ZMod q) * ((2 : ZMod q) ^ m * (2 : ZMod q) ^ m) = y * y := by
        calc
          (2 : ZMod q) * ((2 : ZMod q) ^ m * (2 : ZMod q) ^ m)
              = (2 : ZMod q) ^ (2 * m + 1) := by ring
          _ = (2 : ZMod q) ^ a := by rw [← haeq]
          _ = -1 := hneg
          _ = y * y := hy
      calc
        (2 : ZMod q) = (2 : ZMod q) * ((2 : ZMod q) ^ m * (2 : ZMod q) ^ m) *
            (((2 : ZMod q) ^ m)⁻¹ * ((2 : ZMod q) ^ m)⁻¹) := by
          field_simp [h2mne0]
        _ = (y * y) * (((2 : ZMod q) ^ m)⁻¹ * ((2 : ZMod q) ^ m)⁻¹) := by rw [hmul]
        _ = (y * ((2 : ZMod q) ^ m)⁻¹) * (y * ((2 : ZMod q) ^ m)⁻¹) := by ring
    exact h2nsq ⟨y * ((2 : ZMod q) ^ m)⁻¹, h2eq⟩
  omega

/-- Branch 1: strictly deficient core with both `p % 8 = 1` and `r % 8 = 1` (`3 < p`, `3 < r`). -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < 2 * c →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 2 = 1 →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      3 < p → 3 < r → p % 8 = 1 → r % 8 = 1 →
      min p r ≤ B

/-- Branch 2: strictly deficient core with `p % 8 = 3 ∨ r % 8 = 3` (`3 < p`, `3 < r`). -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < 2 * c →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 2 = 1 →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      3 < p → 3 < r → (p % 8 = 3 ∨ r % 8 = 3) →
      min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3.H1 := by
  intro h1 h2 c hc hpow
  set σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  by_cases hdef : σ < 2 * c
  · obtain ⟨B1, hB1⟩ := h1 c hc hpow hdef
    obtain ⟨B2, hB2⟩ := h2 c hc hpow hdef
    refine ⟨max 3 (max B1 B2), ?_⟩
    intro a S b u ha5 hScard hSsub hSprime hbal haodd p r hp hr hpr hpS hrS hne
    by_cases h3 : p ≤ 3 ∨ r ≤ 3
    · have hmin : min p r ≤ 3 := by omega
      exact hmin.trans (le_max_left 3 _)
    · have hp3 : 3 < p := by omega
      have hr3 : 3 < r := by omega
      have hp8 : p % 8 = 1 ∨ p % 8 = 3 :=
        odd_seed_mod_eight hp haodd ((dvd_mul_right p r).trans hpr)
      have hr8 : r % 8 = 1 ∨ r % 8 = 3 :=
        odd_seed_mod_eight hr haodd ((dvd_mul_left r p).trans hpr)
      rcases hp8 with hp1 | hp3_8
      · rcases hr8 with hr1 | hr3_8
        · exact (hB1 a S ha5 hScard hSsub hSprime hbal haodd p r hp hr hpr hpS hrS hne
            hp3 hr3 hp1 hr1).trans ((le_max_left B1 B2).trans (le_max_right 3 _))
        · exact (hB2 a S ha5 hScard hSsub hSprime hbal haodd p r hp hr hpr hpS hrS hne
            hp3 hr3 (Or.inr hr3_8)).trans ((le_max_right B1 B2).trans (le_max_right 3 _))
      · exact (hB2 a S ha5 hScard hSsub hSprime hbal haodd p r hp hr hpr hpS hrS hne
          hp3 hr3 (Or.inl hp3_8)).trans ((le_max_right B1 B2).trans (le_max_right 3 _))
  · refine ⟨0, ?_⟩
    intro a S b u ha5 _ _ hSprime hbal
    have hu : u = (2 ^ a + 1) * σ := u_eq_seed_mul_sigma hc (by omega)
    have hbal' : ((2 ^ a + 1) * σ) * (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q) := by
      simpa only [b, hu] using hbal
    have hlt := core_deficient hc.pos (fun q hq => (hSprime q hq).1.pos) hbal'
    exact (hdef hlt).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R2
