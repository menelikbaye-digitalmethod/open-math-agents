import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2

/-!
# Core-deficiency closure, support forcing, collision gcd, and parity/QR split

We reduce `Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1` by proving unconditionally that:
1. Every balance solution forces strict core deficiency `σ < 2 * c`, closing all non-deficient
   cores vacuously with `B = 0`.
2. From `c < p`, `c < r`, `p * r ∣ 2 ^ a + 1`, and `seed_divisibility`, both primes are forced
   into `S` and must be distinct (`p ∈ S ∧ r ∈ S ∧ p ≠ r`), and their odd-part shift gcd divides
   the core: `Nat.gcd (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) ∣ c`.
3. Splitting by the parity of `a` with quadratic reciprocity in `ZMod q`:
   - `H1` (`Even a`): forces `p % 4 = 1 ∧ r % 4 = 1`.
   - `H2` (`Odd a`): forces `(p % 8 = 1 ∨ p % 8 = 3) ∧ (r % 8 = 1 ∨ r % 8 = 3)` and
     `3 ∣ c ∨ 3 ∈ S`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2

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

/-- A prime dividing `∏ q ∈ S, q` (where `S` consists of primes) belongs to `S`. -/
lemma mem_prime_support_of_dvd {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ q ∈ S, q) : p ∈ S := by
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hdvd
  have heq : q = p := ((hS q hq).dvd_iff_eq hp.ne_one).mp hpq
  exact heq ▸ hq

/-- Two primes `p, r > c` with `p * r ∣ c * ∏ q ∈ S, q` lie in `S` and are distinct. -/
lemma distinct_mem_support_of_gt_core {c : ℕ} (hc : Odd c) {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hdiv : p * r ∣ c * ∏ q ∈ S, q) (hpc : c < p) (hrc : c < r) :
    p ∈ S ∧ r ∈ S ∧ p ≠ r := by
  have hpndvd : ¬ p ∣ c := fun hd => by have := Nat.le_of_dvd hc.pos hd; omega
  have hrndvd : ¬ r ∣ c := fun hd => by have := Nat.le_of_dvd hc.pos hd; omega
  have hp_prod : p ∣ ∏ q ∈ S, q :=
    (hp.dvd_mul.mp ((dvd_mul_right p r).trans hdiv)).resolve_left hpndvd
  have hr_prod : r ∣ ∏ q ∈ S, q :=
    (hr.dvd_mul.mp ((dvd_mul_left r p).trans hdiv)).resolve_left hrndvd
  have hpS : p ∈ S := mem_prime_support_of_dvd hS hp hp_prod
  have hrS : r ∈ S := mem_prime_support_of_dvd hS hr hr_prod
  have hne : p ≠ r := by
    rintro rfl
    have hcop_p : p.Coprime c := hp.coprime_iff_not_dvd.mpr hpndvd
    have hsq_prod : p * p ∣ ∏ q ∈ S, q :=
      (hcop_p.mul_left hcop_p).dvd_of_dvd_mul_left hdiv
    rw [← Finset.mul_prod_erase S (fun q : ℕ => q) hpS] at hsq_prod
    have hp_erase : p ∣ ∏ q ∈ S.erase p, q := Nat.dvd_of_mul_dvd_mul_left hp.pos hsq_prod
    have hp_mem_erase : p ∈ S.erase p :=
      mem_prime_support_of_dvd (fun q hq => hS q (Finset.mem_of_mem_erase hq)) hp hp_erase
    exact absurd rfl (Finset.mem_erase.mp hp_mem_erase).1
  exact ⟨hpS, hrS, hne⟩

/-- Odd-part shift collision bound for distinct `p, r ∈ S`. -/
lemma collision {a c p r : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : ∀ q ∈ S, q.Prime) (hp : p ∈ S) (hr : r ∈ S) (hne : p ≠ r)
    (hbal : (∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)) *
      (∏ t ∈ S, (1 + t)) = 2 * (2 ^ a * c) * (∏ t ∈ S, t)) :
    Nat.gcd (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) ∣ c := by
  let d : ℕ := Nat.gcd (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r))
  have hs : Squarefree (∏ q ∈ S, q) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun x hx y hy hxy => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS x hx) (hS y hy)).mpr hxy))
      (fun x hx => (hS x hx).squarefree)
  have hsub : ({p, r} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hr
  have hd : d * d ∣ ∏ q ∈ S, ordCompl[2] (1 + q) := by
    have hp' : d ∣ ordCompl[2] (1 + p) := Nat.gcd_dvd_left _ _
    have hr' : d ∣ ordCompl[2] (1 + r) := Nat.gcd_dvd_right _ _
    have hd' := Finset.prod_dvd_prod_of_subset ({p, r} : Finset ℕ) S (fun q => ordCompl[2] (1 + q)) hsub
    have he : (∏ q ∈ ({p, r} : Finset ℕ), ordCompl[2] (1 + q)) =
        ordCompl[2] (1 + p) * ordCompl[2] (1 + r) := by simp [hne]
    rw [he] at hd'
    exact (Nat.mul_dvd_mul hp' hr').trans hd'
  have seed := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal
  have hdd : d * d ∣ c * ∏ q ∈ S, q := (hd.trans (dvd_mul_left _ _)).trans seed
  exact hs.dvd_of_squarefree_of_mul_dvd_mul_left hdd

/-- For even `a`, every prime `q ∣ 2 ^ a + 1` satisfies `q % 4 = 1`. -/
lemma even_seed_mod_four {q a : ℕ} (hq : q.Prime) (ha : Even a) (ha0 : 0 < a)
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
  obtain ⟨m, rfl⟩ := ha
  have hsq : IsSquare (-1 : ZMod q) := by
    refine ⟨(2 : ZMod q) ^ m, ?_⟩
    rw [← hneg, ← pow_add]
  have hm := FiniteField.isSquare_neg_one_iff.mp hsq
  rw [ZMod.card] at hm
  omega

/-- For odd `a`, every prime `q ∣ 2 ^ a + 1` satisfies `q % 8 = 1 ∨ q % 8 = 3`. -/
lemma odd_seed_mod_eight {q a : ℕ} (hq : q.Prime) (ha : Odd a) (hd : q ∣ 2 ^ a + 1) :
    q % 8 = 1 ∨ q % 8 = 3 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hodd : Odd (2 ^ a + 1) := ((by decide : Even (2 : ℕ)).pow_of_ne_zero (by obtain ⟨m, rfl⟩ := ha; omega)).add_one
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
    obtain ⟨m, rfl⟩ := ha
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

/-- Branch 1: strictly deficient cores with even `a`, forcing `p, r ∈ S`, `p ≠ r`,
`p % 4 = r % 4 = 1`, and the odd-part shift gcd dividing `c`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < 2 * c →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → c < p → c < r →
      p ∈ S → r ∈ S → p ≠ r → p % 4 = 1 → r % 4 = 1 →
      Nat.gcd (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) ∣ c →
      min p r ≤ B

/-- Branch 2: strictly deficient cores with odd `a`, forcing `3 ∣ c ∨ 3 ∈ S`, `p, r ∈ S`, `p ≠ r`,
`(p % 8 = 1 ∨ p % 8 = 3)`, `(r % 8 = 1 ∨ r % 8 = 3)`, and the odd-part shift gcd dividing `c`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < 2 * c →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → (3 ∣ c ∨ 3 ∈ S) → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → c < p → c < r →
      p ∈ S → r ∈ S → p ≠ r →
      (p % 8 = 1 ∨ p % 8 = 3) → (r % 8 = 1 ∨ r % 8 = 3) →
      Nat.gcd (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) ∣ c →
      min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2.H1 := by
  intro h1 h2 c hc hpow
  set σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  by_cases hdef : σ < 2 * c
  · obtain ⟨B1, hB1⟩ := h1 c hc hpow hdef
    obtain ⟨B2, hB2⟩ := h2 c hc hpow hdef
    refine ⟨max B1 B2, ?_⟩
    intro a S b u ha5 hScard hSsub hSprime hbal p r hp hr hpr hpc hrc
    have hseed : 2 ^ a + 1 ∣ c * ∏ q ∈ S, q :=
      (dvd_mul_right (2 ^ a + 1) _).trans
        (OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega) hc S hbal)
    obtain ⟨hpS, hrS, hne⟩ :=
      distinct_mem_support_of_gt_core hc (fun q hq => (hSprime q hq).1) hp hr (hpr.trans hseed) hpc hrc
    have hcoll : Nat.gcd (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) ∣ c :=
      collision (by omega) hc (fun q hq => (hSprime q hq).1) hpS hrS hne hbal
    rcases Nat.even_or_odd a with ha_even | ha_odd
    · have hp4 : p % 4 = 1 :=
        even_seed_mod_four hp ha_even (by omega) ((dvd_mul_right p r).trans hpr)
      have hr4 : r % 4 = 1 :=
        even_seed_mod_four hr ha_even (by omega) ((dvd_mul_left r p).trans hpr)
      exact (hB1 a S ha5 ha_even hScard hSsub hSprime hbal p r hp hr hpr hpc hrc
        hpS hrS hne hp4 hr4 hcoll).trans (le_max_left B1 B2)
    · have hp8 : p % 8 = 1 ∨ p % 8 = 3 :=
        odd_seed_mod_eight hp ha_odd ((dvd_mul_right p r).trans hpr)
      have hr8 : r % 8 = 1 ∨ r % 8 = 3 :=
        odd_seed_mod_eight hr ha_odd ((dvd_mul_left r p).trans hpr)
      have h3or : 3 ∣ c ∨ 3 ∈ S := by
        by_cases h3c : 3 ∣ c
        · exact Or.inl h3c
        · right
          have h3p : Nat.Prime 3 := by decide
          have h3seed : 3 ∣ 2 ^ a + 1 := by
            simpa only [one_pow] using ha_odd.nat_add_dvd_pow_add_pow 2 1
          have h3prod : 3 ∣ ∏ q ∈ S, q := (h3p.dvd_mul.mp (h3seed.trans hseed)).resolve_left h3c
          exact mem_prime_support_of_dvd (fun q hq => (hSprime q hq).1) h3p h3prod
      exact (hB2 a S ha5 ha_odd h3or hScard hSsub hSprime hbal p r hp hr hpr hpc hrc
        hpS hrS hne hp8 hr8 hcoll).trans (le_max_right B1 B2)
  · refine ⟨0, ?_⟩
    intro a S b u ha5 _ _ hSprime hbal
    have hu : u = (2 ^ a + 1) * σ := u_eq_seed_mul_sigma hc (by omega)
    have hbal' : ((2 ^ a + 1) * σ) * (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q) := by
      simpa only [b, hu] using hbal
    have hlt := core_deficient hc.pos (fun q hq => (hSprime q hq).1.pos) hbal'
    exact (hdef hlt).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2
