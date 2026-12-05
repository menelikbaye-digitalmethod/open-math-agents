import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1

/-!
# Mersenne impossibility and shift-child dichotomy for seed prime pairs

We reduce `Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1` (bounding `min p r` for two distinct
support primes `p, r ∈ S` dividing the seed `2^a + 1`) via the odd shift-children
`ordCompl[2] (1 + p)` and `ordCompl[2] (1 + r)`, completely independent of the
Fermat-factor/cofactor split in `.R1`.

Unconditionally proved below:
1. Mersenne-prime impossibility on `2^a + 1` (`one_lt_ordCompl_two_of_dvd_two_pow_add_one`):
   no Mersenne prime `p = 2^u - 1 > 3` can ever divide `2^a + 1` (since `u` must be odd,
   forcing `orderOf (2 : (ZMod p)ˣ)` to be odd, hence dividing `a`, yielding `2^a ≡ 1 ≡ -1`
   mod `p`). Consequently, every prime `p > 3` dividing `2^a + 1` satisfies
   `1 < ordCompl[2] (1 + p)`.
2. Shift-child absorption, squarefreeness, pairwise coprimality, and seed disjointness
   (`shift_children_escaping_props`): when both `1 + p` and `1 + r` are coprime to the
   core `c`, the product `ordCompl[2] (1 + p) * ordCompl[2] (1 + r)` divides the
   squarefree product `∏ q ∈ (S.erase p).erase r, q`, forcing both odd shift-children to
   be `> 1`, squarefree, pairwise coprime, and coprime to `2^a + 1`.

This splits `min p r` cleanly into:
- `H1` (core-hitting shift child): at least one of `1 + p, 1 + r` shares an odd prime
  factor with the fixed core `c` (congruence-constrained prime `p ≡ -1 (mod q)` for `q ∣ c`).
- `H2` (pure `S`-escaping shift children): both `1 + p` and `1 + r` are coprime to `c`,
  forcing two nontrivial, squarefree, pairwise coprime, seed-disjoint shift-child products
  inside `S \ {p, r}`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2

/-- Core-hitting shift child: for two distinct support primes p, r > 3 dividing 2^a + 1,
if at least one of 1 + p or 1 + r shares a prime factor with the fixed core c, then
min p r is bounded in terms of c. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r →
      3 < p → 3 < r → 1 < ordCompl[2] (1 + p) → 1 < ordCompl[2] (1 + r) →
      (¬ Nat.Coprime (1 + p) c ∨ ¬ Nat.Coprime (1 + r) c) → min p r ≤ B

/-- Pure S-escaping shift children: when both 1 + p and 1 + r are coprime to c, their
odd parts ordCompl[2] (1 + p) and ordCompl[2] (1 + r) are strictly greater than 1,
squarefree, pairwise coprime, coprime to 2^a + 1, and their product divides the
remaining support product; this hypothesis bounds min p r in that regime. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r →
      3 < p → 3 < r →
      1 < ordCompl[2] (1 + p) → 1 < ordCompl[2] (1 + r) →
      Nat.Coprime (1 + p) c → Nat.Coprime (1 + r) c →
      Nat.Coprime (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) →
      Nat.Coprime (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) (2^a + 1) →
      Squarefree (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) →
      ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣ ∏ q ∈ (S.erase p).erase r, q →
      min p r ≤ B

/-- If p > 3 is prime and p + 1 = 2^u, then u must be odd. -/
lemma odd_exponent_of_mersenne_prime {p u : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hpow : 1 + p = 2 ^ u) : Odd u := by
  by_contra hnotodd
  rw [Nat.not_odd_iff_even] at hnotodd
  obtain ⟨k, hk⟩ := hnotodd
  have hu2 : 2 < u := by
    by_contra! hle
    have : 2 ^ u ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hle
    omega
  have hk2 : 2 ≤ k := by omega
  have hpowk : 2 ^ k ≥ 4 := calc
    2 ^ k ≥ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hk2
    _ = 4 := by decide
  have hfac : (2 ^ k - 1) * (2 ^ k + 1) = p := by
    have h2u : 2 ^ u = 2 ^ k * 2 ^ k := by rw [hk, pow_add]
    zify [show 1 ≤ 2 ^ k by omega, show 1 ≤ 2 ^ u by omega]
    have h1 : (1 : ℤ) + p = (2 ^ k : ℤ) * (2 ^ k : ℤ) := by exact_mod_cast hpow.trans h2u
    linarith
  rcases hp.eq_one_or_self_of_dvd (2 ^ k - 1) ⟨2 ^ k + 1, hfac.symm⟩ with h1 | h2
  · omega
  · have : 2 ^ k + 1 = 1 := by
      have hpos : 0 < p := hp.pos
      nlinarith
    omega

/-- No Mersenne prime p > 3 can divide 2^a + 1. -/
lemma one_lt_ordCompl_two_of_dvd_two_pow_add_one {p a : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hdvd : p ∣ 2 ^ a + 1) : 1 < ordCompl[2] (1 + p) := by
  have hpos : 0 < ordCompl[2] (1 + p) :=
    Nat.pos_of_ne_zero (Nat.ordCompl_pos 2 (by omega : 1 + p ≠ 0)).ne'
  by_contra! hle
  have h1 : ordCompl[2] (1 + p) = 1 := by omega
  let u := (1 + p).factorization 2
  have hpow : 1 + p = 2 ^ u := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
    rw [h1, mul_one] at h
    exact h.symm
  have huodd : Odd u := odd_exponent_of_mersenne_prime hp hp3 hpow
  haveI : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) h2d
    omega
  let x : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) h2ne
  have hxu : x ^ u = 1 := by
    apply Units.ext
    change (2 : ZMod p) ^ u = 1
    have hcast : ((1 + p : ℕ) : ZMod p) = ((2 ^ u : ℕ) : ZMod p) := congrArg Nat.cast hpow
    push_cast at hcast
    rw [ZMod.natCast_self, add_zero] at hcast
    exact hcast.symm
  have hxa_neg : (x ^ a : ZMod p) = -1 := by
    change (2 : ZMod p) ^ a = -1
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hx2a : x ^ (2 * a) = 1 := by
    apply Units.ext
    rw [pow_mul', Units.val_pow_eq_pow_val, Units.val_one]
    change ((x ^ a : ZMod p)) ^ 2 = 1
    rw [hxa_neg]
    norm_num
  have hord_u : orderOf x ∣ u := orderOf_dvd_iff_pow_eq_one.mpr hxu
  have hord_2a : orderOf x ∣ 2 * a := orderOf_dvd_iff_pow_eq_one.mpr hx2a
  have hord_odd : Odd (orderOf x) := huodd.of_dvd_nat hord_u
  have hcop2 : (orderOf x).Coprime 2 := Nat.coprime_two_right.mpr hord_odd
  have hord_a : orderOf x ∣ a := hcop2.dvd_of_dvd_mul_left hord_2a
  have hxa_one : x ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_a
  have hcontra : (1 : ZMod p) = -1 := by
    have := congrArg Units.val hxa_one
    rw [Units.val_one] at this
    exact this.symm.trans hxa_neg
  have h2zero : (2 : ZMod p) = 0 := by
    have : (1 : ZMod p) + 1 = 0 := by linear_combination hcontra
    simpa [one_add_one_eq_two] using this
  exact h2ne h2zero

/-- A product of distinct primes in a Finset is squarefree. -/
lemma squarefree_prod_primes {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime) :
    Squarefree (∏ q ∈ T, q) := by
  induction T using Finset.induction_on with
  | empty =>
    simpa using squarefree_one
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs]
    have hx : x.Prime := hT x (Finset.mem_insert_self x s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime x (∏ q ∈ s, q) :=
      Nat.coprime_prod_right_iff.mpr fun q hq =>
        (hx.coprime_iff_not_dvd.mpr fun hd =>
          hxs (((hs q hq).dvd_iff_eq hx.ne_one).mp hd ▸ hq))
    exact (Nat.squarefree_mul hcop).mpr ⟨hx.squarefree, ih hs⟩

/-- Divisors of a squarefree natural number are squarefree, and two factors whose product
divides a squarefree number are pairwise coprime. -/
lemma coprime_of_mul_dvd_squarefree {x y z : ℕ} (hz : Squarefree z) (hd : x * y ∣ z) :
    Nat.Coprime x y := by
  refine Nat.coprime_of_dvd fun q hq hqx hqy => ?_
  have hq2 : q * q ∣ z := (Nat.mul_dvd_mul hqx hqy).trans hd
  exact hq.not_isUnit (hz q hq2)

/-- When both 1 + p and 1 + r are coprime to c, their odd shift-children divide the
remaining support product, are squarefree, pairwise coprime, and coprime to 2^a + 1. -/
lemma shift_children_escaping_props {a c p r : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * ∏ q ∈ S, q)
    (hpr_dvd : p * r ∣ 2 ^ a + 1) (hpS : p ∈ S) (hrS : r ∈ S) (hne : p ≠ r)
    (hcop_p : Nat.Coprime (1 + p) c) (hcop_r : Nat.Coprime (1 + r) c) :
    let dp := ordCompl[2] (1 + p)
    let dr := ordCompl[2] (1 + r)
    Nat.Coprime dp dr ∧
    Nat.Coprime (dp * dr) (2 ^ a + 1) ∧
    Squarefree (dp * dr) ∧
    dp * dr ∣ ∏ q ∈ (S.erase p).erase r, q := by
  intro dp dr
  have hseed : (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal
  have hrSp : r ∈ S.erase p := Finset.mem_erase.mpr ⟨hne.symm, hrS⟩
  have hprod_split : ∏ q ∈ S, q = p * r * ∏ q ∈ (S.erase p).erase r, q := by
    rw [← Finset.mul_prod_erase S _ hpS, ← Finset.mul_prod_erase (S.erase p) _ hrSp, mul_assoc]
  have hdem_split : dp * dr ∣ ∏ q ∈ S, ordCompl[2] (1 + q) := by
    rw [← Finset.mul_prod_erase S _ hpS, ← Finset.mul_prod_erase (S.erase p) _ hrSp, ← mul_assoc]
    exact dvd_mul_right _ _
  have hfull : (2 ^ a + 1) * (dp * dr) ∣ c * ∏ q ∈ S, q :=
    (Nat.mul_dvd_mul_left (2 ^ a + 1) hdem_split).trans hseed
  have hcop_dp_c : Nat.Coprime dp c := hcop_p.coprime_dvd_left (Nat.ordCompl_dvd (1 + p) 2)
  have hcop_dr_c : Nat.Coprime dr c := hcop_r.coprime_dvd_left (Nat.ordCompl_dvd (1 + r) 2)
  have hcop_prod_c : Nat.Coprime (dp * dr) c := hcop_dp_c.mul_left hcop_dr_c
  -- Cancel p * r and c to show dp * dr ∣ ∏ q ∈ (S.erase p).erase r, q.
  have hpr_mul : (p * r) * (dp * dr) ∣ (p * r) * (c * ∏ q ∈ (S.erase p).erase r, q) := by
    have h1 := (Nat.mul_dvd_mul_right hpr_dvd (dp * dr)).trans hfull
    simpa only [hprod_split, mul_left_comm, mul_comm, mul_assoc] using h1
  have hpr_pos : 0 < p * r := Nat.mul_pos (hS p hpS).1.pos (hS r hrS).1.pos
  have hdvd_c : dp * dr ∣ c * ∏ q ∈ (S.erase p).erase r, q :=
    (Nat.mul_dvd_mul_iff_left hpr_pos).mp hpr_mul
  have hdvd_rem : dp * dr ∣ ∏ q ∈ (S.erase p).erase r, q :=
    hcop_prod_c.dvd_of_dvd_mul_left hdvd_c
  have hsq_S : Squarefree (∏ q ∈ S, q) := squarefree_prod_primes fun q hq => (hS q hq).1
  have hsq_rem : Squarefree (∏ q ∈ (S.erase p).erase r, q) :=
    squarefree_prod_primes fun q hq => (hS q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))).1
  have hsq_prod : Squarefree (dp * dr) := hsq_rem.squarefree_of_dvd hdvd_rem
  have hcop_dp_dr : Nat.Coprime dp dr := coprime_of_mul_dvd_squarefree hsq_rem hdvd_rem
  -- Show dp * dr is coprime to 2^a + 1: any shared prime divides S (not c), hence squares in S.
  have hcop_seed : Nat.Coprime (dp * dr) (2 ^ a + 1) := by
    refine Nat.coprime_of_dvd fun q hq hqd hqs => ?_
    have hq_not_c : ¬ q ∣ c := fun hqc =>
      hq.not_dvd_one (hcop_prod_c.gcd_eq_one ▸ Nat.dvd_gcd hqd hqc)
    have hq2 : q * q ∣ c * ∏ x ∈ S, x := (Nat.mul_dvd_mul hqs hqd).trans hfull
    have hcop_q2_c : Nat.Coprime (q * q) c :=
      (hq.coprime_iff_not_dvd.mpr hq_not_c).mul_left (hq.coprime_iff_not_dvd.mpr hq_not_c)
    exact hq.not_isUnit (hsq_S q (hcop_q2_c.dvd_of_dvd_mul_left hq2))
  exact ⟨hcop_dp_dr, hcop_seed, hsq_prod, hdvd_rem⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1.H1 := by
  intro h1 h2 c hc hpow
  obtain ⟨B₁, hB₁⟩ := h1 c hc hpow
  obtain ⟨B₂, hB₂⟩ := h2 c hc hpow
  refine ⟨max (max B₁ B₂) 3, ?_⟩
  intro a S b u ha hcard hsub hS heq p r hp hr hpr hpS hrS hne
  by_cases hsmall : p ≤ 3 ∨ r ≤ 3
  · rcases hsmall with hp3 | hr3
    · exact le_trans (min_le_left p r) (le_trans hp3 (le_max_right _ _))
    · exact le_trans (min_le_right p r) (le_trans hr3 (le_max_right _ _))
  · push Not at hsmall
    obtain ⟨hp3, hr3⟩ := hsmall
    have hp_seed : p ∣ 2 ^ a + 1 := (dvd_mul_right p r).trans hpr
    have hr_seed : r ∣ 2 ^ a + 1 := (dvd_mul_left r p).trans hpr
    have hdp : 1 < ordCompl[2] (1 + p) := one_lt_ordCompl_two_of_dvd_two_pow_add_one hp hp3 hp_seed
    have hdr : 1 < ordCompl[2] (1 + r) := one_lt_ordCompl_two_of_dvd_two_pow_add_one hr hr3 hr_seed
    by_cases hhit : ¬ Nat.Coprime (1 + p) c ∨ ¬ Nat.Coprime (1 + r) c
    · exact le_trans (hB₁ a S ha hcard hsub hS heq p r hp hr hpr hpS hrS hne hp3 hr3 hdp hdr hhit)
        (le_trans (le_max_left B₁ B₂) (le_max_left _ 3))
    · push Not at hhit
      obtain ⟨hcop_p, hcop_r⟩ := hhit
      obtain ⟨hcop_dp_dr, hcop_seed, hsq_prod, hdvd_rem⟩ :=
        shift_children_escaping_props (by omega) hc hS heq hpr hpS hrS hne hcop_p hcop_r
      exact le_trans
        (hB₂ a S ha hcard hsub hS heq p r hp hr hpr hpS hrS hne hp3 hr3 hdp hdr
          hcop_p hcop_r hcop_dp_dr hcop_seed hsq_prod hdvd_rem)
        (le_trans (le_max_right B₁ B₂) (le_max_left _ 3))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2
