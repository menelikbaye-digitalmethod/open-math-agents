import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1

/-!
Assign each simple seed prime p other than 3 to the least odd prime factor q of p + 1.
Such a factor exists because a prime divisor of 1 + 2^a cannot be 7 modulo 8.

If k primes are assigned to q, their shifts consume k units of q-adic valuation
in addition to those used by the seed. Moreover q divides p + 1, so q is coprime
to p - 1. Removing the q-part of a therefore preserves the seed congruence modulo p.
The product of the k distinct primes divides this smaller seed and is at least
(2q - 1)^k. The second hypothesis is needed only when both estimates allow k ≥ 2.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2

/-- Bound the number of distinct least odd prime factors of the shifts. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    let S := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ∣ 1 + 2 ^ n.factorization 2)
    ((S.erase 3).image (fun p => (ordCompl[2] (p + 1)).minFac)).card ≤ D

/-- Bound the simple prime factors of the shortened seed in the class -1 modulo q
when both the remaining valuation and the size of the seed allow a collision. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
    let a := n.factorization 2
    let m := 1 + 2 ^ (ordCompl[q] a)
    (1 + 2 ^ a).factorization q + 2 ≤ n.factorization q →
    (2 * q - 1) ^ 2 ≤ m →
    (m.primeFactors.filter (fun p => n.factorization p = 1 ∧ q ∣ 1 + p)).card ≤ C

lemma seed_ne_seven {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 1 + 2 ^ a) : p % 8 ≠ 7 := by
  let : Fact p.Prime := ⟨hp⟩
  intro h7
  have htwo := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr h7)
  have heq : (2 : ZMod p) ^ a = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at hz
    linear_combination hz
  have hsq := IsSquare.pow a htwo
  rw [heq] at hsq
  have h4 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  omega

lemma least_odd_shift_factor {p a : ℕ} (hp : p.Prime) (hpgt : 3 < p)
    (hd : p ∣ 1 + 2 ^ a) :
    (ordCompl[2] (p + 1)).minFac.Prime ∧ (ordCompl[2] (p + 1)).minFac ≠ 2 ∧
      (ordCompl[2] (p + 1)).minFac ∣ 1 + p := by
  have h7 := seed_ne_seven hp (by omega) hd
  have hv : (p + 1).factorization 2 < 3 := by
    by_contra! h
    have h8 : 8 ∣ p + 1 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h
    omega
  have hu : ordCompl[2] (p + 1) ≠ 1 := by
    intro h
    have hprod := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
    rw [h, mul_one] at hprod
    change 2 ^ (p + 1).factorization 2 = p + 1 at hprod
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show (p + 1).factorization 2 ≤ 2 by omega)
    omega
  have hdiv := Nat.minFac_dvd (ordCompl[2] (p + 1))
  have hdshift : (ordCompl[2] (p + 1)).minFac ∣ p + 1 := hdiv.trans (Nat.ordCompl_dvd (p + 1) 2)
  refine ⟨Nat.minFac_prime hu, ?_, by simpa only [Nat.add_comm 1 p] using hdshift⟩
  intro h
  rw [h] at hdiv
  exact (Nat.prime_two.coprime_iff_not_dvd.mp
    (Nat.coprime_ordCompl Nat.prime_two (by omega : p + 1 ≠ 0))) hdiv

lemma shift_capacity {n q : ℕ} {F : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ n.factorization 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hF : ∀ p ∈ F, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 ∧ q ∣ 1 + p) :
    (1 + 2 ^ n.factorization 2).factorization q + F.card ≤ n.factorization q := by
  let f := fun p => 1 + p ^ n.factorization p
  let T := n.primeFactors.erase 2
  have htwo : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hbalance : (1 + 2 ^ n.factorization 2) * (∏ p ∈ T, f p) = 2 * n :=
    (Finset.mul_prod_erase n.primeFactors f htwo).trans
      (OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn)
  have hsub : F ⊆ T := by
    intro p hp
    exact Finset.mem_erase.mpr ⟨(hF p hp).2.1, (hF p hp).1⟩
  have hpower : q ^ F.card ∣ ∏ p ∈ T, f p := by
    rw [← Finset.prod_const]
    refine (Finset.prod_dvd_prod_of_dvd _ f ?_).trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    intro p hp
    obtain ⟨_, _, he, hqdiv⟩ := hF p hp
    simpa [f, he] using hqdiv
  have hprod : (∏ p ∈ T, f p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by dsimp [f]; omega
  have hval := (hq.pow_dvd_iff_le_factorization hprod).mp hpower
  have heq := congrArg (fun x : ℕ => x.factorization q) hbalance
  have hseed : (1 + 2 ^ n.factorization 2) ≠ 0 := by positivity
  simp only [Nat.factorization_mul hseed hprod, Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne',
    Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq2, zero_add] at heq
  omega

lemma shortened_seed {a p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hs : p ∣ 1 + 2 ^ a) (hqp : q ∣ 1 + p) :
    p ∣ 1 + 2 ^ (ordCompl[q] a) := by
  let : Fact p.Prime := ⟨hp⟩
  let b := ordCompl[q] a
  let k := q ^ a.factorization q
  have hab : k * b = a := Nat.ordProj_mul_ordCompl_eq_self a q
  have hcop : Nat.Coprime q (p - 1) := by
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    have hdiv := Nat.dvd_sub hqp hd
    have hpge := hp.two_le
    have htwo : q ∣ 2 := by convert hdiv using 1; omega
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp htwo)
  have ht : (2 : ZMod p) ≠ 0 := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)))
  have hneg : (2 : ZMod p) ^ a = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hs
    push_cast at hz
    linear_combination hz
  let o := orderOf (2 : ZMod p)
  have hoc : Nat.Coprime o k :=
    ((hcop.symm.coprime_dvd_left (ZMod.orderOf_dvd_card_sub_one ht)).pow_right _)
  have hod : o ∣ k * (b * 2) := by
    rw [← Nat.mul_assoc, hab]
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, hneg]
    norm_num
  have hsq : ((2 : ZMod p) ^ b) ^ 2 = 1 := by
    rw [← pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp (hoc.dvd_of_dvd_mul_left hod)
  have hne : (2 : ZMod p) ^ b ≠ 1 := by
    intro h
    rw [← hab, Nat.mul_comm, pow_mul, h, one_pow] at hneg
    apply ht
    linear_combination hneg
  have hshort := (sq_eq_one_iff.mp hsq).resolve_left hne
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  push_cast
  change 1 + (2 : ZMod p) ^ b = 0
  rw [hshort, add_neg_cancel]

lemma shift_product_bound {m q : ℕ} {F : Finset ℕ} (hm : 0 < m)
    (hq : q.Prime) (hq2 : q ≠ 2)
    (hF : ∀ p ∈ F, p.Prime ∧ p ≠ 2 ∧ p ∣ m ∧ q ∣ 1 + p) :
    (2 * q - 1) ^ F.card ≤ m := by
  calc
    (2 * q - 1) ^ F.card = ∏ _p ∈ F, (2 * q - 1) := by simp
    _ ≤ ∏ p ∈ F, p := by
      apply Finset.prod_le_prod'
      intro p hp
      obtain ⟨hpr, hp2, _, hdiv⟩ := hF p hp
      have := OMA.R_Erdos1052_erdos_1052_R4_H1_R1.two_mul_le_of_odd_prime_dvd_one_add_odd
        hq hq2 (hpr.odd_of_ne_two hp2) hdiv
      omega
    _ ≤ m := Nat.le_of_dvd hm (Finset.prod_primes_dvd _
      (fun p hp => (hF p hp).1.prime) fun p hp => (hF p hp).2.2.1)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1.H1 := by
  rintro ⟨D, hD⟩ ⟨C, hC⟩
  refine ⟨1 + max 1 C * D, fun n hn ha => ?_⟩
  let a := n.factorization 2
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ∣ 1 + 2 ^ a)
  let T := S.erase 3
  let f := fun p : ℕ => (ordCompl[2] (p + 1)).minFac
  have spec (p) (hp : p ∈ T) : (f p).Prime ∧ f p ≠ 2 ∧ f p ∣ 1 + p := by
    obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpn, hp2, _, hdiv⟩ := Finset.mem_filter.mp hs
    have hpr := Nat.prime_of_mem_primeFactors hpn
    exact least_odd_shift_factor hpr (by have := hpr.two_le; omega) hdiv
  have hfiber (q) (hqT : q ∈ T.image f) : (T.filter (fun p => f p = q)).card ≤ max 1 C := by
    let F := T.filter (fun p => f p = q)
    change F.card ≤ max 1 C
    by_cases hsmall : F.card ≤ 1
    · exact hsmall.trans (le_max_left _ _)
    obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp hqT
    obtain ⟨hq, hq2, _⟩ := heq ▸ spec r hr
    let m := 1 + 2 ^ (ordCompl[q] a)
    have hF (p) (hp : p ∈ F) :
        p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 ∧ p ∣ 1 + 2 ^ a ∧ q ∣ 1 + p := by
      obtain ⟨hpt, heq⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpn, hp2, he, hd⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hpt)
      exact ⟨hpn, hp2, he, hd, heq ▸ (spec p hpt).2.2⟩
    have hval := shift_capacity hn ha hq hq2 (F := F) (fun p hp => by
      obtain ⟨hpn, hp2, he, _, hd⟩ := hF p hp
      exact ⟨hpn, hp2, he, hd⟩)
    have hshort (p) (hp : p ∈ F) : p.Prime ∧ p ≠ 2 ∧ p ∣ m ∧ q ∣ 1 + p := by
      obtain ⟨hpn, hp2, _, hs, hd⟩ := hF p hp
      have hpr := Nat.prime_of_mem_primeFactors hpn
      exact ⟨hpr, hp2, shortened_seed hpr hp2 hq hq2 hs hd, hd⟩
    have hm : 0 < m := by dsimp only [m]; positivity
    have hpow := shift_product_bound hm hq hq2 hshort
    have hsquare : (2 * q - 1) ^ 2 ≤ m :=
      (Nat.pow_le_pow_right (by have := hq.two_le; omega) (by omega : 2 ≤ F.card)).trans hpow
    have hsub : F ⊆ m.primeFactors.filter (fun p => n.factorization p = 1 ∧ q ∣ 1 + p) := by
      intro p hp
      obtain ⟨hpr, _, hd, hqdiv⟩ := hshort p hp
      exact Finset.mem_filter.mpr ⟨hpr.mem_primeFactors hd hm.ne', (hF p hp).2.2.1, hqdiv⟩
    exact (Finset.card_le_card hsub).trans ((hC n q hn ha hq hq2 (by omega) hsquare).trans
      (le_max_right _ _))
  have hT := (Finset.card_le_mul_card_image T (max 1 C) hfiber).trans
    (Nat.mul_le_mul_left _ (hD n hn ha))
  have hrem : S.card - 1 ≤ T.card := Finset.pred_card_le_card_erase
  change S.card ≤ _
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2
