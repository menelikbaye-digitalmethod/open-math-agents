import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H2_R1

/-! Write the binary exponent as `2^k * m`, with `m` odd. For every odd prime
of the seed, replace `m` by `g = gcd(m,p-1)`. The shortened exponent
`2^k * g` divides `(p-1)/2`, and shortening loses exactly `v_p(m)` copies of
`p`. This gives a two-way reduction using only the binary exponent to test
individual primes. The signed-base period test is also used in the merged
reduction in PR #54379. PR #48454 develops the related Fermat-quotient approach. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1

open scoped Classical BigOperators

private lemma signed_test {p b m : ℕ} (hm : Odd m) :
    p ∣ b ^ m + 1 ↔ orderOf (-(b : ZMod p)) ∣ m := by
  rw [orderOf_dvd_iff_pow_eq_one, hm.neg_pow, ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination -h

/-- The 2-part of the multiplicative order forces the dyadic level of the exponent. -/
private lemma dyadic_order {k m p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hs : p ∣ 2 ^ (2 ^ k * m) + 1) : 2 ^ (k + 1) ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have ht : (2 : ZMod p) ≠ 0 := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)))
  have hneg : (-1 : ZMod p) ≠ 1 := by
    intro h
    apply ht
    linear_combination -h
  let x := (2 : ZMod p)^m
  have hx : x ^ (2 ^ k) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hs
    push_cast at h
    dsimp [x]
    rw [← pow_mul, Nat.mul_comm m]
    linear_combination h
  have hnext : x ^ (2 ^ (k+1)) = 1 := by rw [pow_succ, pow_mul, hx]; norm_num
  have horder := orderOf_eq_prime_pow (p := 2) (fun e => hneg (hx.symm.trans e)) hnext
  rw [← horder]
  exact ZMod.orderOf_dvd_card_sub_one (pow_ne_zero m ht)

/-- Shorten the odd part of a seed to a divisor of `p-1`, keeping the exact valuation. -/
theorem compression {k m p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : Odd m)
    (hs : p ∣ 2 ^ (2 ^ k * m) + 1) :
    let g := Nat.gcd m (p-1)
    p ∣ 2 ^ (2^k * g) + 1 ∧ 2 ^ (k+1) * g ∣ p-1 ∧
      (2 ^ (2^k * m) + 1).factorization p =
        (2 ^ (2^k * g) + 1).factorization p + m.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  let b := 2 ^ (2 ^ k)
  let g := Nat.gcd m (p-1)
  have hgm : g ∣ m := Nat.gcd_dvd_left ..
  have hgp : g ∣ p-1 := Nat.gcd_dvd_right ..
  have hgo := hm.of_dvd_nat hgm
  have hmp : 0 < p-1 := by have := hp.two_le; omega
  have hgd : ¬ p ∣ g := fun hd => (Nat.not_dvd_of_pos_of_lt hmp (by omega)) (hd.trans hgp)
  have hb : p ∣ b ^ m + 1 := by simpa [b, ← pow_mul] using hs
  have ht := (signed_test hm).mp hb
  have hx : -(b : ZMod p) ≠ 0 := by
    intro he
    have h := orderOf_dvd_iff_pow_eq_one.mp ht
    rw [he, zero_pow hm.pos.ne'] at h
    exact zero_ne_one h
  have hd := Nat.dvd_gcd ht (ZMod.orderOf_dvd_card_sub_one hx)
  have hshort : p ∣ b ^ g + 1 := (signed_test hgo).mpr hd
  have hshort' : p ∣ 2 ^ (2^k * g) + 1 := by simpa [b, ← pow_mul] using hshort
  have hmult := ((Nat.coprime_two_left.mpr hgo).pow_left (k+1)).mul_dvd_of_dvd_of_dvd
    (dyadic_order hp hp2 hs) hgp
  refine ⟨hshort', hmult, ?_⟩
  obtain ⟨u, hu⟩ := hgm
  have huodd := hm.of_dvd_nat (show u ∣ m from hu ▸ dvd_mul_left _ _)
  have hnob : ¬ p ∣ b^g := fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hshort)
  have hval := padicValNat.pow_add_pow (hp.odd_of_ne_two hp2) hshort hnob huodd
  simp only [one_pow, ← pow_mul, ← hu] at hval
  have hmu : m.factorization p = u.factorization p := by
    rw [hu, Nat.factorization_mul hgo.pos.ne' huodd.pos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hgd, zero_add]
  change (2 ^ (2^k * m) + 1).factorization p = (2 ^ (2^k * g) + 1).factorization p + _
  rw [hmu]
  simpa only [b, ← pow_mul, Nat.factorization_def _ hp] using hval

/-- Off the Fermat factor, an exponent prime needs a distinct smaller exponent prime. -/
theorem lower_prime {k m p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : Odd m)
    (hs : p ∣ 2 ^ (2^k * m) + 1) (hf : ¬ p ∣ 2 ^ (2^k) + 1) :
    ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ r ∣ p-1 ∧ r < p := by
  let g := m.gcd (p-1)
  have h := (compression hp hp2 hm hs).1
  have hg1 : g ≠ 1 := by
    intro he
    change p ∣ 2 ^ (2^k * g) + 1 at h
    exact hf (by simpa [he] using h)
  have hr := Nat.minFac_dvd g
  have hl := hr.trans (Nat.gcd_dvd_right m (p-1))
  have hp' := hp.two_le
  have := Nat.le_of_dvd (by omega : 0 < p-1) hl
  exact ⟨g.minFac, Nat.minFac_prime hg1, hr.trans (Nat.gcd_dvd_left ..), hl, by omega⟩

/-- In particular, no prime of a prime-power odd exponent can collide off the Fermat factor. -/
theorem prime_power_obstruction {k t r p : ℕ} (hr : r.Prime) (hp : p.Prime)
    (hp2 : p ≠ 2) (hm : Odd (r^t)) (hd : p ∣ r^t) (hs : p ∣ 2^(2^k * r^t)+1) :
    p ∣ 2^(2^k)+1 := by
  by_contra hf
  obtain ⟨q, hq, hqm, _, hqp⟩ := lower_prime hp hp2 hm hs hf
  have hp' := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hd)
  have hq' := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hqm)
  omega

private lemma odd_part {a : ℕ} (ha : 0 < a) : Odd (ordCompl[2] a) :=
  Nat.not_even_iff_odd.mp fun h => Nat.not_dvd_ordCompl Nat.prime_two ha.ne' h.two_dvd

private lemma short_dvd {a p : ℕ} (ha : 0 < a) :
    2 ^ (2 ^ a.factorization 2 * ((ordCompl[2] a).gcd (p - 1))) + 1 ∣ 2 ^ a + 1 := by
  let s := 2 ^ a.factorization 2
  let m := ordCompl[2] a
  let g := m.gcd (p-1)
  have hs : s * m = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  obtain ⟨u, hu⟩ := (show g ∣ m from Nat.gcd_dvd_left ..)
  have huodd := (odd_part ha).of_dvd_nat (show u ∣ m from hu ▸ dvd_mul_left _ _)
  have h := huodd.nat_add_dvd_pow_add_pow (2^(s*g)) 1
  change 2 ^ (s*g) + 1 ∣ _
  simpa only [one_pow, ← pow_mul, Nat.mul_assoc, ← hu, hs] using h

private lemma short_profile {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hs : p ∣ 2^a+1) :
    let m := ordCompl[2] a
    let U := 2 ^ (2 ^ a.factorization 2 * m.gcd (p - 1)) + 1
    p ∣ U ∧ U ≤ 2 ^ p + 1 ∧
      (2 ^ a + 1).factorization p = U.factorization p + m.factorization p := by
  let k := a.factorization 2
  let m := ordCompl[2] a
  let g := m.gcd (p-1)
  have split : 2 ^ k * m = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  obtain ⟨hshort, hdiv, hval⟩ := compression hp hp2 (odd_part ha) (split ▸ hs)
  have hpos : 0 < p-1 := by have := hp.two_le; omega
  have hle := Nat.le_of_dvd hpos hdiv
  change 2^(k+1)*g ≤ p-1 at hle
  have hsmall : 2^k*g ≤ p := by
    rw [pow_succ, Nat.mul_right_comm] at hle
    omega
  change (2^(2^k * m)+1).factorization p =
    (2^(2^k*g)+1).factorization p + m.factorization p at hval
  rw [split] at hval
  exact ⟨hshort, Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hsmall) 1, hval⟩

/-- Bound exponent prime powers at the larger endpoint of a pair of exponent primes.
Both divisibility tests involving the seed use explicitly specified short exponents. -/
def H1 : Prop := ∃ C : ℕ, ∀ n : ℕ, (
  Erdos1052.IsUnitaryPerfect n ∧
  4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ∧
  (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).Nonempty ∧
  4 ≤ n.factorization 2 ∧ 1 < ordCompl[2] (n.factorization 2)) →
  let a := n.factorization 2
  let m := ordCompl[2] a
  ∀ p r : ℕ, p.Prime → p ≠ 2 → p ∣ m → r.Prime → r < p → r ∣ m → r ∣ p-1 →
    ¬ p ∣ 2 ^ (2 ^ a.factorization 2) + 1 →
    p ∣ 2 ^ (2 ^ a.factorization 2 * m.gcd (p - 1)) + 1 → p ^ m.factorization p ≤ C

/-- Bound the primes coprime to the odd exponent that occur twice already at the
shortened exponent. This is a local square-divisibility test at an exponent at most `(p-1)/2`. -/
def H2 : Prop := ∃ W : ℕ, ∀ n : ℕ, (
  Erdos1052.IsUnitaryPerfect n ∧
  4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ∧
  (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).Nonempty ∧
  4 ≤ n.factorization 2 ∧ 1 < ordCompl[2] (n.factorization 2)) →
  let a := n.factorization 2
  let m := ordCompl[2] a
  ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ m →
    ¬ p ∣ 2 ^ (2 ^ a.factorization 2) + 1 →
    p ^ 2 ∣ 2 ^ (2 ^ a.factorization 2 * m.gcd (p - 1)) + 1 → p ≤ W

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H2_R1.H1 := by
  rintro ⟨C,hC⟩ ⟨W,hW⟩
  let B := max C W
  let K := (2^B+1) * (C+1)
  refine ⟨K^(B+1), ?_⟩
  intro n hn
  dsimp only
  intro hS hR ha4 hm1
  let a := n.factorization 2
  let m := ordCompl[2] a
  let F := 2 ^ (2 ^ a.factorization 2) + 1
  let Q := (2 ^ a + 1) / F
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let T := R.filter (fun p => ¬ p ∣ F ∧ 2 ≤ Q.factorization p)
  have ha : 0 < a := by change 0 < n.factorization 2; omega
  have split : 2 ^ a.factorization 2 * m = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have point (p : ℕ) (ht : p ∈ T) : p ≤ B ∧ p ^ min (n.factorization p) (Q.factorization p) ≤ K := by
    let U := 2 ^ (2 ^ a.factorization 2 * m.gcd (p - 1)) + 1
    obtain ⟨hr,hf,hv⟩ := Finset.mem_filter.mp ht
    obtain ⟨hnp,hp2,_⟩ := Finset.mem_filter.mp hr
    have hp := Nat.prime_of_mem_primeFactors hnp
    have hvq : Q.factorization p = (2^a+1).factorization p :=
      OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H2_R1.quotient_factorization_of_not_dvd_fermat ha hf
    have hs : p ∣ 2^a+1 := Nat.dvd_of_factorization_pos (by omega)
    obtain ⟨hs', hsize, hcomp⟩ := short_profile ha hp hp2 hs
    change (2 ^ a + 1).factorization p = U.factorization p + m.factorization p at hcomp
    have hpart : p ≤ B ∧ p ^ m.factorization p ≤ C+1 := by
      by_cases hpm : p ∣ m
      · have hfull : p ∣ 2^(2^a.factorization 2 * m)+1 := by rw [split]; exact hs
        obtain ⟨r,hr,hrm,hrp,hlt⟩ := lower_prime hp hp2 (odd_part ha) hfull hf
        have hb := hC n ⟨hn,hS,hR,ha4,hm1⟩ p r hp hp2 hpm hr hlt hrm hrp hf hs'
        change p ^ m.factorization p ≤ C at hb
        have hvpos := hp.factorization_pos_of_dvd (odd_part ha).pos.ne' hpm
        exact ⟨((Nat.le_self_pow hvpos.ne' p).trans hb).trans (le_max_left ..), Nat.le_succ_of_le hb⟩
      · have hz : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpm
        have hsq := (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr
          (by omega : 2 ≤ U.factorization p)
        exact ⟨(hW n ⟨hn,hS,hR,ha4,hm1⟩ p hp hp2 hpm hf hsq).trans (le_max_right ..), by simp [hz]⟩
    refine ⟨hpart.1, ?_⟩
    calc
      p ^ min (n.factorization p) (Q.factorization p) ≤ p ^ (Q.factorization p) :=
        Nat.pow_le_pow_right hp.pos (min_le_right ..)
      _ = p ^ U.factorization p * p ^ m.factorization p := by
        rw [hvq,hcomp,pow_add]
      _ ≤ K := Nat.mul_le_mul ((Nat.ordProj_le p (Nat.succ_ne_zero _)).trans
        (hsize.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hpart.1) 1))) hpart.2
  have hsub : T ⊆ Finset.range (B+1) := fun p hp => Finset.mem_range.mpr (by have := (point p hp).1; omega)
  have hcard : T.card ≤ B+1 := (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
  change (∏ p ∈ T, p ^ min (n.factorization p) (Q.factorization p)) ≤ _
  exact (Finset.prod_le_pow_card T _ K (fun p h => (point p h).2)).trans
    (Nat.pow_le_pow_right (by dsimp [K]; positivity) hcard)

/-- Conversely, each local bound inherits the constant of the original product. -/
theorem converse (h : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H2_R1.H1) : H1 ∧ H2 := by
  obtain ⟨A,hA⟩ := h
  have bound (n : ℕ) (hn :
      Erdos1052.IsUnitaryPerfect n ∧
      4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ∧
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).Nonempty ∧
      4 ≤ n.factorization 2 ∧ 1 < ordCompl[2] (n.factorization 2)) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
      (hf : ¬ p ∣ 2^(2^(n.factorization 2).factorization 2)+1)
      (hsq : 2 ≤ (2^n.factorization 2+1).factorization p) :
      p ^ (2^n.factorization 2+1).factorization p ≤ A := by
    obtain ⟨hun,hS,hR,ha4,hm⟩ := hn
    let a := n.factorization 2
    let F := 2 ^ (2 ^ a.factorization 2) + 1
    let Q := (2 ^ a + 1) / F
    let R := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q ≠ 1)
    let T := R.filter (fun q => ¬ q ∣ F ∧ 2 ≤ Q.factorization q)
    have ha : 0 < a := by change 0 < n.factorization 2; omega
    have h2n : 2 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact ha.ne'
    obtain ⟨hnpos,hbal⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hun
    rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hbal
    have hseed : 2^a+1 ∣ 2*n := hbal ▸ (by
      simpa only [a, Nat.add_comm] using
        (Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q) h2n))
    have hodd : Odd (2^a+1) := by
      obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
      exact ⟨2^t, by rw [ht,pow_succ]; omega⟩
    have hsn := hodd.coprime_two_right.dvd_of_dvd_mul_left hseed
    have hvn := (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero _) hnpos.ne').mpr hsn p
    change (2^a+1).factorization p ≤ n.factorization p at hvn
    change 2 ≤ (2^a+1).factorization p at hsq
    have hs : p ∣ 2^a+1 := Nat.dvd_of_factorization_pos (by omega)
    have hpn := Nat.mem_primeFactors.mpr ⟨hp,hs.trans hsn,hnpos.ne'⟩
    have hvq : Q.factorization p = (2^a+1).factorization p :=
      OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H2_R1.quotient_factorization_of_not_dvd_fermat ha hf
    have ht : p ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpn,hp2,by omega⟩,hf,by omega⟩
    have hpos : 0 < ∏ q ∈ T, q ^ min (n.factorization q) (Q.factorization q) := by
      apply Finset.prod_pos
      intro q hq
      exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).pos _
    have hle := Nat.le_of_dvd hpos
      (Finset.dvd_prod_of_mem (fun q => q ^ min (n.factorization q) (Q.factorization q)) ht)
    rw [hvq, min_eq_right hvn] at hle
    exact hle.trans (hA n hun hS hR ha4 hm)
  refine ⟨⟨A, ?_⟩, ⟨A, ?_⟩⟩
  · intro n hn
    dsimp only
    intro p r hp hp2 hpm _ _ _ _ hf hshort
    let a := n.factorization 2
    let m := ordCompl[2] a
    have ha : 0 < a := lt_of_lt_of_le (by decide : 0 < 4) hn.2.2.2.1
    have hs := hshort.trans (short_dvd ha)
    obtain ⟨_,_,hval⟩ := short_profile ha hp hp2 hs
    have hmpos := hp.factorization_pos_of_dvd (odd_part ha).pos.ne' hpm
    have hshortpos := hp.factorization_pos_of_dvd (Nat.succ_ne_zero _) hshort
    change 0 < m.factorization p at hmpos
    let U := 2 ^ (2 ^ a.factorization 2 * m.gcd (p - 1)) + 1
    change 0 < U.factorization p at hshortpos
    change (2 ^ a + 1).factorization p = U.factorization p + m.factorization p at hval
    have hsq : 2 ≤ (2^a+1).factorization p := by omega
    exact (Nat.pow_le_pow_right hp.pos (by omega : m.factorization p ≤ (2^a+1).factorization p)).trans
      (bound n hn p hp hp2 hf hsq)
  · intro n hn
    dsimp only
    intro p hp hp2 _ hf hshort
    have ha : 0 < n.factorization 2 := lt_of_lt_of_le (by decide : 0 < 4) hn.2.2.2.1
    have hd := hshort.trans (short_dvd ha)
    have hv := (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp hd
    change 2 ≤ (2^n.factorization 2+1).factorization p at hv
    exact (Nat.le_self_pow (by omega : (2^n.factorization 2+1).factorization p ≠ 0) p).trans
      (bound n hn p hp hp2 hf hv)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1
