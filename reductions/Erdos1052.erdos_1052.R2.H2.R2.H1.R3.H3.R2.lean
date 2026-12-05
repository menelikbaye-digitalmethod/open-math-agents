import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3

/-!
# Core-deficiency closure, 2-adic order congruences, and mod-8 exponent split for `4 ∣ a`

We reduce `Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H3` by proving unconditionally that:
1. Every balance solution forces strict core deficiency `σ < 2 * c`, closing all non-deficient
   cores vacuously with `B = 0`.
2. For any `2 ^ k ∣ a` and prime `q ∣ 2 ^ a + 1`, the element `2 ^ (a / 2 ^ k)` in `(ZMod q)ˣ`
   has multiplicative order `2 ^ (k + 1)`, so `2 ^ (k + 1) ∣ q - 1`. In particular `4 ∣ a`
   forces `p % 8 = 1` and `r % 8 = 1`, and `8 ∣ a` upgrades this to `p % 16 = 1` and `r % 16 = 1`.
3. For distinct `p, r ∈ S`, `Nat.gcd (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) ∣ c`
   (crediting note #235865).

Splitting `4 ∣ a` into `a % 8 = 4` vs `8 ∣ a`:
- `H1` (`a % 8 = 4`): forces `17 ∣ 2 ^ a + 1`, hence `17 ∣ c ∨ 17 ∈ S`, with `17 < p, r`
  (pairs with `min p r ≤ 17` closed unconditionally), `p % 8 = 1 ∧ r % 8 = 1`, and the odd-part
  gcd collision bound.
- `H2` (`8 ∣ a`): upgrades the congruence to `p % 16 = 1 ∧ r % 16 = 1`, alongside the odd-part
  gcd collision bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R2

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

/-- If `2 ^ k ∣ a` and `q` is a prime dividing `2 ^ a + 1`, then `2 ^ (k + 1) ∣ q - 1`. -/
lemma two_pow_succ_dvd_pred_of_dvd_seed {q a k : ℕ} (hq : q.Prime) (ha : 0 < a)
    (hpow : 2 ^ k ∣ a) (hd : q ∣ 2 ^ a + 1) : 2 ^ (k + 1) ∣ q - 1 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hodd : Odd (2 ^ a + 1) := ((by decide : Even (2 : ℕ)).pow_of_ne_zero (by omega)).add_one
    exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hd)
  obtain ⟨m, rfl⟩ := hpow
  have : Fact q.Prime := ⟨hq⟩
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h2cast : ((2 : ℕ) : ZMod q) = 0 := by simpa using h0
    have hqdvd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2cast
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hqdvd2)
  let u : (ZMod q)ˣ := Units.mk0 (2 : ZMod q) h2ne0
  let x : (ZMod q)ˣ := u ^ m
  have hx_val : ((x ^ (2 ^ k) : (ZMod q)ˣ) : ZMod q) = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (2 ^ (2 ^ k * m) + 1) q).mpr hd
    push_cast at hz
    have hneg : (2 : ZMod q) ^ (2 ^ k * m) = -1 := eq_neg_of_add_eq_zero_left hz
    calc
      ((x ^ (2 ^ k) : (ZMod q)ˣ) : ZMod q) = (2 : ZMod q) ^ (m * 2 ^ k) := by
        simp [x, u, pow_mul]
      _ = (2 : ZMod q) ^ (2 ^ k * m) := by rw [mul_comm]
      _ = -1 := hneg
  have hx_pow_neg : x ^ (2 ^ k) = -1 := by
    apply Units.ext
    simpa using hx_val
  have hx_pow_one : x ^ (2 ^ (k + 1)) = 1 := by
    rw [pow_succ, pow_mul, hx_pow_neg]
    norm_num
  have hord_dvd : orderOf x ∣ 2 ^ (k + 1) := orderOf_dvd_of_pow_eq_one hx_pow_one
  obtain ⟨j, hjle, hjeq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hjk : j = k + 1 := by
    by_contra hne
    have hj_le_k : j ≤ k := by omega
    have hord_k : orderOf x ∣ 2 ^ k := by
      rw [hjeq]
      exact Nat.pow_dvd_pow 2 hj_le_k
    have hx1 : x ^ (2 ^ k) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_k
    have hneg1 : (-1 : ZMod q) = 1 := by
      rw [← hx_val, hx1]
      simp
    have h2zero : (2 : ZMod q) = 0 := by
      calc
        (2 : ZMod q) = 1 + 1 := by norm_num
        _ = (-1 : ZMod q) + 1 := by rw [hneg1]
        _ = 0 := neg_add_cancel 1
    exact h2ne0 h2zero
  have hord_eq : orderOf x = 2 ^ (k + 1) := by rw [hjeq, hjk]
  have hdvd_card : 2 ^ (k + 1) ∣ Fintype.card (ZMod q)ˣ := by
    rw [← hord_eq]
    exact orderOf_dvd_card
  rwa [ZMod.card_units_eq_totient, Nat.totient_prime hq] at hdvd_card

/-- For `a % 8 = 4`, `17` divides `2 ^ a + 1`. -/
lemma seventeen_dvd_seed_of_mod8_eq4 {a : ℕ} (ha : a % 8 = 4) : 17 ∣ 2 ^ a + 1 := by
  have hx : a = 4 * (2 * (a / 8) + 1) := by omega
  rw [hx, pow_mul]
  have ho : Odd (2 * (a / 8) + 1) := ⟨_, rfl⟩
  have hdiv := ho.nat_add_dvd_pow_add_pow (16 : ℕ) 1
  have h16 : (2 : ℕ) ^ 4 = 16 := by decide
  rw [h16]
  simpa only [one_pow] using hdiv

/-- Odd-part shift collision bound for distinct `p, r ∈ S` (crediting note #235865). -/
lemma collision {a c p r : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : ∀ q ∈ S, q.Prime) (hp : p ∈ S) (hr : r ∈ S) (hne : p ≠ r)
    (hbal : (∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)) *
      (∏ t ∈ S, (1 + t)) = 2 * (2 ^ a * c) * (∏ t ∈ S, t)) :
    Nat.gcd (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) ∣ c := by
  let d : ℕ := Nat.gcd (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r))
  have hs : Squarefree (∏ q ∈ S, q) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime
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

/-- Branch 1: `a % 8 = 4` on strictly deficient cores, with `17 ∣ c ∨ 17 ∈ S`, `17 < p, r`,
`p % 8 = 1 ∧ r % 8 = 1`, and the odd-part shift gcd dividing `c`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < 2 * c →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 8 = 4 → (17 ∣ c ∨ 17 ∈ S) →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      17 < p → 17 < r → p % 8 = 1 → r % 8 = 1 →
      Nat.gcd (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) ∣ c →
      min p r ≤ B

/-- Branch 2: `8 ∣ a` on strictly deficient cores, upgrading congruences to
`p % 16 = 1 ∧ r % 16 = 1` alongside the odd-part shift gcd dividing `c`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < 2 * c →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      8 ∣ a →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      p % 16 = 1 → r % 16 = 1 →
      Nat.gcd (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) ∣ c →
      min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3.H3 := by
  intro h1 h2 c hc hpow
  set σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  by_cases hdef : σ < 2 * c
  · obtain ⟨B1, hB1⟩ := h1 c hc hpow hdef
    obtain ⟨B2, hB2⟩ := h2 c hc hpow hdef
    refine ⟨max 17 (max B1 B2), ?_⟩
    intro a S b u ha5 hScard hSsub hSprime hbal ha4 p r hp hr hpr hpS hrS hne
    have hcoll : Nat.gcd (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) ∣ c :=
      collision (by omega) hc (fun q hq => (hSprime q hq).1) hpS hrS hne hbal
    by_cases ha8 : 8 ∣ a
    · have hp16_dvd : 16 ∣ p - 1 :=
        two_pow_succ_dvd_pred_of_dvd_seed hp (by omega) (k := 3) ha8 ((dvd_mul_right p r).trans hpr)
      have hr16_dvd : 16 ∣ r - 1 :=
        two_pow_succ_dvd_pred_of_dvd_seed hr (by omega) (k := 3) ha8 ((dvd_mul_left r p).trans hpr)
      have hp16 : p % 16 = 1 := by have := hp.two_le; omega
      have hr16 : r % 16 = 1 := by have := hr.two_le; omega
      exact (hB2 a S ha5 hScard hSsub hSprime hbal ha8 p r hp hr hpr hpS hrS hne
        hp16 hr16 hcoll).trans ((le_max_right B1 B2).trans (le_max_right 17 _))
    · have ha84 : a % 8 = 4 := by
        obtain ⟨k, rfl⟩ := ha4
        have hk : ¬ 2 ∣ k := fun ⟨m, hm⟩ => ha8 ⟨m, by rw [hm]; ring⟩
        omega
      by_cases h17 : p ≤ 17 ∨ r ≤ 17
      · exact (show min p r ≤ 17 by omega).trans (le_max_left 17 _)
      · have hp17 : 17 < p := by omega
        have hr17 : 17 < r := by omega
        have hp8_dvd : 8 ∣ p - 1 :=
          two_pow_succ_dvd_pred_of_dvd_seed hp (by omega) (k := 2) ha4 ((dvd_mul_right p r).trans hpr)
        have hr8_dvd : 8 ∣ r - 1 :=
          two_pow_succ_dvd_pred_of_dvd_seed hr (by omega) (k := 2) ha4 ((dvd_mul_left r p).trans hpr)
        have hp8 : p % 8 = 1 := by have := hp.two_le; omega
        have hr8 : r % 8 = 1 := by have := hr.two_le; omega
        have h17or : 17 ∣ c ∨ 17 ∈ S := by
          by_cases h17c : 17 ∣ c
          · exact Or.inl h17c
          · right
            have hseed : 2 ^ a + 1 ∣ c * ∏ q ∈ S, q :=
              (dvd_mul_right (2 ^ a + 1) _).trans
                (OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega) hc S hbal)
            have h17dvd : 17 ∣ c * ∏ q ∈ S, q := (seventeen_dvd_seed_of_mod8_eq4 ha84).trans hseed
            have h17p : Nat.Prime 17 := by decide
            have h17prod : 17 ∣ ∏ q ∈ S, q := (h17p.dvd_mul.mp h17dvd).resolve_left h17c
            exact OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3.mem_prime_support_of_dvd
              (fun q hq => (hSprime q hq).1) h17p h17prod
        exact (hB1 a S ha5 hScard hSsub hSprime hbal ha84 h17or p r hp hr hpr hpS hrS hne
          hp17 hr17 hp8 hr8 hcoll).trans ((le_max_left B1 B2).trans (le_max_right 17 _))
  · refine ⟨0, ?_⟩
    intro a S b u ha5 _ _ hSprime hbal
    have hu : u = (2 ^ a + 1) * σ := u_eq_seed_mul_sigma hc (by omega)
    have hbal' : ((2 ^ a + 1) * σ) * (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q) := by
      simpa only [b, hu] using hbal
    have hlt := core_deficient hc.pos (fun q hq => (hSprime q hq).1.pos) hbal'
    exact (hdef hlt).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R2
