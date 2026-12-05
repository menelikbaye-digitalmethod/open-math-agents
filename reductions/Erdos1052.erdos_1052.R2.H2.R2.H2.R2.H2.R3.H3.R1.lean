import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R3

/-! An exact prime-power restriction on odd binary exponents. -/

namespace OMA.FixedCoreLayers

open scoped BigOperators

theorem odd_pow_add_one_int (z : ℤ) (k : ℕ) :
    (z + 1) ^ 2 ∣ z ^ (2 * k + 1) + 1 - (2 * (k : ℤ) + 1) * (z + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨z ^ 2 * c + ((2 * (k : ℤ) + 1) * (z - 1) - 1), ?_⟩
    push_cast
    linear_combination z ^ 2 * hc

theorem exists_quot_mod {z e : ℕ} (he : Odd e) :
    ∃ Q : ℕ, 1 + z ^ e = (z + 1) * Q ∧ Q % (z + 1) = e % (z + 1) := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨Q, hQ⟩ := Odd.nat_add_dvd_pow_add_pow z 1 (n := 2 * k + 1) ⟨k, rfl⟩
  rw [one_pow] at hQ
  refine ⟨Q, by linarith, ?_⟩
  obtain ⟨c, hc⟩ := odd_pow_add_one_int (z : ℤ) k
  have hQ' : ((z : ℤ)) ^ (2 * k + 1) + 1 = ((z : ℤ) + 1) * Q := by exact_mod_cast hQ
  have hz1 : ((z : ℤ) + 1) ≠ 0 := by positivity
  have h2 : (Q : ℤ) - (2 * (k : ℤ) + 1) = ((z : ℤ) + 1) * c := by
    apply mul_left_cancel₀ hz1
    linear_combination hc - hQ'
  have h3 : (Q : ℤ) ≡ ((2 * k + 1 : ℕ) : ℤ) [ZMOD ((z + 1 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-c, by push_cast; linarith⟩
  exact Int.natCast_modEq_iff.mp h3

theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

theorem odd_layer {a p t : ℕ} (ha : Odd a) (pp : p.Prime) (hp3 : p % 3 = 2)
    (hd : p ^ (t + 1) ∣ a) : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r % 3 = 2 ∧
      r ∣ 2 ^ a + 1 ∧ orderOf (-2 : ZMod r) = p ^ (t + 1) := by
  have pp2 : p ≠ 2 := fun e => (Nat.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr
    ((dvd_pow_self 2 (by omega : t + 1 ≠ 0)).trans (e ▸ hd)))
  have po := pp.odd_of_ne_two pp2
  let z := 2 ^ (p ^ t)
  obtain ⟨Q, he, hcon⟩ := exists_quot_mod (z := z) po
  have three : 3 ∣ z + 1 := by
    simpa [z] using (po.pow (n := t)).nat_add_dvd_pow_add_pow 2 1
  have qm : Q % 3 = 2 := (show Q % 3 = p % 3 from Nat.ModEq.of_dvd three hcon).trans hp3
  obtain ⟨r, rp, rQ, rmod⟩ := exists_prime_mod3 Q qm
  have large : r ∣ 2 ^ (p ^ (t + 1)) + 1 := by
    rw [pow_succ, pow_mul, add_comm, he]
    exact dvd_mul_of_dvd_right rQ _
  have small : ¬ r ∣ z + 1 := by
    intro hz
    have rm : Q ≡ p [MOD r] := Nat.ModEq.of_dvd hz hcon
    have rpd : r ∣ p := (rm.dvd_iff dvd_rfl).mp rQ
    obtain rfl := (Nat.prime_dvd_prime_iff_eq rp pp).mp rpd
    let _ : Fact r.Prime := ⟨rp⟩
    have hzmod := (ZMod.natCast_eq_zero_iff _ r).mpr hz
    change ((2 ^ (r ^ t) + 1 : ℕ) : ZMod r) = 0 at hzmod
    push_cast at hzmod
    rw [ZMod.pow_card_pow] at hzmod
    have r3 : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp (by norm_num at hzmod ⊢; exact hzmod)
    have := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp r3
    omega
  have r2 : r ≠ 2 := by
    intro e
    have even : 2 ∣ 2 ^ (p ^ (t + 1)) := dvd_pow_self 2 (pow_ne_zero _ pp.ne_zero)
    exact (by decide : ¬ 2 ∣ (1 : ℕ)) ((Nat.dvd_add_right even).mp (e ▸ large))
  have root : r ∣ 2 ^ a + 1 := by
    obtain ⟨m, hm⟩ := hd
    have mo := (Nat.odd_mul.mp (hm ▸ ha)).2
    have div := mo.nat_add_dvd_pow_add_pow (2 ^ (p ^ (t + 1))) 1
    rw [one_pow, ← pow_mul, ← hm] at div
    exact large.trans div
  refine ⟨r, rp, r2, rmod, root, ?_⟩
  let _ : Fact p.Prime := ⟨pp⟩
  apply orderOf_eq_prime_pow
  · rw [(po.pow : Odd (p ^ t)).neg_pow]
    intro hh
    apply small
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    change ((2 ^ (p ^ t) + 1 : ℕ) : ZMod r) = 0
    push_cast
    linear_combination -hh
  · rw [(po.pow : Odd (p ^ (t + 1))).neg_pow]
    have hz := (ZMod.natCast_eq_zero_iff _ r).mpr large
    push_cast at hz
    linear_combination -hz

private theorem odd_div {a d : ℕ} (ha : Odd a) (hd : d ∣ a) : 2 ^ d + 1 ∣ 2 ^ a + 1 := by
  obtain ⟨m, he⟩ := hd
  have hm := (Nat.odd_mul.mp (he ▸ ha)).2
  simpa only [← pow_mul, one_pow, ← he] using hm.nat_add_dvd_pow_add_pow (2 ^ d) 1

private theorem squarefree_support {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr ne))
    (fun p hp => (hs p hp).squarefree)

private theorem noncore_no_square {S : Finset ℕ} {c r : ℕ} (hs : ∀ p ∈ S, p.Prime)
    (rp : r.Prime) (outside : ¬ r ∣ c) : ¬ r ^ 2 ∣ c * ∏ p ∈ S, p := by
  intro h
  have co := (rp.coprime_iff_not_dvd.mpr outside).pow_left 2
  have div := co.dvd_of_dvd_mul_left h
  exact (Nat.squarefree_iff_prime_squarefree.mp (squarefree_support hs) r rp) (by simpa only [pow_two] using div)

/-- The fixed-core divisor condition rules out every repeated support child. -/
theorem no_square_child {a c q p : ℕ} {S : Finset ℕ}
    (hs : ∀ r ∈ S, r.Prime ∧ ¬ r ∣ 2 ^ a * c) (hq : q ∈ S) (hp : p ∈ S) (p2 : p ≠ 2)
    (balance : (2 ^ a + 1) * (∏ r ∈ S, ordCompl[2] (1 + r)) ∣ c * ∏ r ∈ S, r) :
    ¬ p ^ 2 ∣ 1 + q := by
  intro d
  have outside : ¬ p ∣ c := fun h => (hs p hp).2 (dvd_mul_of_dvd_right h _)
  have no2 : ¬ 2 ∣ p ^ 2 := fun h => p2
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hs p hp).1).mp (Nat.prime_two.dvd_of_dvd_pow h)).symm
  have inner := Nat.dvd_ordCompl_of_dvd_not_dvd d no2
  exact noncore_no_square (fun x hx => (hs x hx).1) (hs p hp).1 outside
    (inner.trans ((Finset.dvd_prod_of_mem (fun r => ordCompl[2] (1 + r)) hq).trans
      ((dvd_mul_left _ _).trans balance)))

private theorem mem_of_dvd_support {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) {r : ℕ}
    (rp : r.Prime) (d : r ∣ ∏ p ∈ S, p) : r ∈ S := by
  obtain ⟨p, hp, rd⟩ := (rp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp d
  exact (Nat.prime_dvd_prime_iff_eq rp (hs p hp)).mp rd ▸ hp

/-- An odd binary exponent with 3 outside the core cannot contain the prime 3.
Every attained prime power with base 2 mod 3 is the exact order of -2 at a core prime. -/
theorem odd_core_cut {a c : ℕ} {S : Finset ℕ} (ha : Odd a) (no3 : ¬ 3 ∣ c)
    (hs : ∀ r ∈ S, r.Prime)
    (balance : (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q) :
    (¬ 3 ∣ a) ∧
      ∀ p t : ℕ, p.Prime → p % 3 = 2 → p ^ (t + 1) ∣ a →
        ∃ r ∈ c.primeFactors, r % 3 = 2 ∧ orderOf (-2 : ZMod r) = p ^ (t + 1) := by
  have noSquare := noncore_no_square hs Nat.prime_three no3
  have seed : 3 ∣ 2 ^ a + 1 := by simpa using ha.nat_add_dvd_pow_add_pow 2 1
  have source (r : ℕ) (hr : r ∈ S) : r % 3 ≠ 2 := by
    intro m
    have d : 3 ∣ ordCompl[2] (1 + r) := Nat.dvd_ordCompl_of_dvd_not_dvd (by omega) (by decide)
    have dprod := d.trans (Finset.dvd_prod_of_mem (fun q => ordCompl[2] (1 + q)) hr)
    have both : 3^2 ∣ (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) :=
      Nat.mul_dvd_mul seed dprod
    exact noSquare (both.trans balance)
  refine ⟨?_, ?_⟩
  · intro h
    exact noSquare (((by decide : 3 ^ 2 ∣ (2 : ℕ) ^ 3 + 1).trans (odd_div ha h)).trans
      ((dvd_mul_right _ _).trans balance))
  · intro p t pp pm pd
    obtain ⟨r, rp, _, rm, root, ho⟩ := odd_layer ha pp pm pd
    have dvd := root.trans ((dvd_mul_right _ _).trans balance)
    refine ⟨r, Nat.mem_primeFactors.mpr ⟨rp, ?_, ?_⟩, rm, ho⟩
    · rcases rp.dvd_mul.mp dvd with h | h
      · exact h
      · exact (source r (mem_of_dvd_support hs rp h) rm).elim
    · intro h
      exact no3 (h ▸ dvd_zero 3)

/-- If 3 is in the core, none of the support primes are 3 and it supplies every 3-charge. -/
theorem three_core_cut {a c : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (yes3 : 3 ∣ c)
    (hs : ∀ r ∈ S, r.Prime ∧ ¬ r ∣ 2 ^ a * c)
    (balance : (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q) :
    (2 ^ a + 1).factorization 3 ≤ c.factorization 3 := by
  have no : ¬ 3 ∣ ∏ q ∈ S, q := fun hd =>
    (hs 3 (mem_of_dvd_support (fun q hq => (hs q hq).1) Nat.prime_three hd)).2 (dvd_mul_of_dvd_right yes3 _)
  have pow := Nat.ordProj_dvd (2 ^ a + 1) 3
  have whole := pow.trans ((dvd_mul_right _ _).trans balance)
  have co := (Nat.prime_three.coprime_iff_not_dvd.mpr no).pow_left ((2 ^ a + 1).factorization 3)
  exact (Nat.prime_three.pow_dvd_iff_le_factorization hc).mp (co.dvd_of_dvd_mul_right whole)

/-- A binary seed of even exponent only has odd prime divisors congruent to 1 modulo 4. -/
theorem even_seed_cut {t a : ℕ} (tp : t.Prime) (t2 : t ≠ 2) (ha : Even a) (hd : t ∣ 2 ^ a + 1) :
    t % 4 = 1 := by
  let _ : Fact t.Prime := ⟨tp⟩
  let _ : Fact (2 < t) := ⟨lt_of_le_of_ne tp.two_le (Ne.symm t2)⟩
  have hz : (2 : ZMod t) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ t).mpr hd
  obtain ⟨k, hk⟩ := ha
  have hsq : IsSquare (-1 : ZMod t) := ⟨2 ^ k, by rw [← pow_add, ← hk]; exact (eq_neg_of_add_eq_zero_left hz).symm⟩
  have h4 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  have ho := Nat.odd_iff.mp (tp.odd_of_ne_two t2)
  omega

end OMA.FixedCoreLayers

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R2.H2.R3.H3.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H2.R2.H2.R3.H3
-- Credit: @kumagi
-- uses note #281599
-- The quotient and mod-3 divisor lemmas are adapted from R1.H2.R1.H1.R1 and R1.H2.R1.

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R3_H3_R1

open scoped BigOperators
open OMA.FixedCoreLayers
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2 (seed_divisibility)

/-- Even binary exponents with the seed congruence on the initial prime. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      Even a → 5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
      let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
      let largest := fun x y => edge x y ∧ ∀ z, edge x z → z ≤ y
      ∀ t ∈ S, t ∣ 2 ^ a + 1 → t % 4 = 1 → ∀ f h q : ℕ, q ∈ S →
        Relation.ReflTransGen sole t f → largest f h →
        (∃ z, edge f z ∧ z ≠ h) → Relation.ReflTransGen largest h q →
        5 ≤ h → q ≤ h → h < f → f ≤ 2 ^ a + 1 → 6 * q ≤ 2 ^ a + 2 →
        ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q →
          p ≠ r → edge q p → edge q r →
          min p r ≤ B

/-- Odd binary exponents whose core already carries all powers of three in the seed. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      Odd a → 3 ∣ c → (2 ^ a + 1).factorization 3 ≤ c.factorization 3 → 5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
      let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
      let largest := fun x y => edge x y ∧ ∀ z, edge x z → z ≤ y
      ∀ t ∈ S, t ∣ 2 ^ a + 1 → ∀ f h q : ℕ, q ∈ S →
        Relation.ReflTransGen sole t f → largest f h →
        (∃ z, edge f z ∧ z ≠ h) → Relation.ReflTransGen largest h q →
        5 ≤ h → q ≤ h → h < f → f ≤ 2 ^ a + 1 → 6 * q ≤ 2 ^ a + 2 →
        ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q →
          p ≠ r → edge q p → edge q r →
          min p r ≤ B

/-- Odd binary exponents without a core factor of three. The admissible layers are confined to the fixed core. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      Odd a → ¬ 3 ∣ c → ¬ 3 ∣ a →
      (∀ p t : ℕ, p.Prime → p % 3 = 2 → p ^ (t + 1) ∣ a →
        ∃ r ∈ c.primeFactors, r % 3 = 2 ∧ orderOf (-2 : ZMod r) = p ^ (t + 1)) →
      let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
      let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
      let largest := fun x y => edge x y ∧ ∀ z, edge x z → z ≤ y
      ∀ t ∈ S, t ∣ 2 ^ a + 1 → ∀ f h q : ℕ, q ∈ S →
        Relation.ReflTransGen sole t f → largest f h →
        (∃ z, edge f z ∧ z ≠ h) → Relation.ReflTransGen largest h q →
        5 ≤ h → q ≤ h → h < f → f ≤ 2 ^ a + 1 → 6 * q ≤ 2 ^ a + 2 →
        ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q →
          p ≠ r → edge q p → edge q r →
          min p r ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R3.H3 := by
  intro evenBound oddCore oddOutside c hc hcPower
  obtain ⟨B₁, hb₁⟩ := evenBound c hc hcPower
  obtain ⟨B₂, hb₂⟩ := oddCore c hc hcPower
  obtain ⟨B₃, hb₃⟩ := oddOutside c hc hcPower
  refine ⟨max B₁ (max B₂ B₃), ?_⟩
  intro a S b u ha hcard hsub hs hbal edge sole largest t ht htseed f h q hq htf hfh
    hfork hhq hh5 hqh hhf hfa h6q p r pp rp hd split
  have seed := seed_divisibility (by omega : 0 < a) hc S hbal
  rcases split with ⟨different, hqp, hqr⟩ | ⟨same, hqp, hsquare⟩
  · by_cases phase : Even a
    · have ht2 : t ≠ 2 := by have := (Finset.mem_Icc.mp (hsub ht)).1; omega
      have ht4 := even_seed_cut (hs t ht).1 ht2 phase htseed
      exact (hb₁ a S phase ha hcard hsub hs hbal t ht htseed ht4 f h q hq htf hfh hfork hhq hh5
        hqh hhf hfa h6q p r pp rp hd different hqp hqr).trans (le_max_left _ _)
    · have odd := Nat.not_even_iff_odd.mp phase
      by_cases c3 : 3 ∣ c
      · have bound := three_core_cut hc.pos.ne' c3 hs seed
        exact (hb₂ a S odd c3 bound ha hcard hsub hs hbal t ht htseed f h q hq htf hfh hfork hhq hh5
          hqh hhf hfa h6q p r pp rp hd different hqp hqr).trans ((le_max_left _ _).trans (le_max_right _ _))
      · obtain ⟨noThree, levels⟩ := odd_core_cut odd c3 (fun z hz => (hs z hz).1) seed
        exact (hb₃ a S ha hcard hsub hs hbal odd c3 noThree levels t ht htseed f h q hq htf hfh hfork hhq hh5
          hqh hhf hfa h6q p r pp rp hd different hqp hqr).trans ((le_max_right _ _).trans (le_max_right _ _))
  · have hp2 : p ≠ 2 := by have := (Finset.mem_Icc.mp (hsub hqp.1)).1; omega
    exact (no_square_child hs hq hqp.1 hp2 seed ((dvd_mul_left _ _).trans hsquare)).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R3_H3_R1
