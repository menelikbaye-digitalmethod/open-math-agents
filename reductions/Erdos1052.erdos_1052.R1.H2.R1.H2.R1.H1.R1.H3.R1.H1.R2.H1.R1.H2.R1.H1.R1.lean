import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1

/-!
KevinBigham's predecessor leaves five possible primes for the third member of
the repeated odd support. In the parallel branch PR 112735 proved divisibility
by sixteen at 21031 and 23011 and excluded several higher residues.

Here 59548897 divides 21031^16+1 and its successor is divisible by 389.
Also 7681 divides 21031^256+1 and its successor is divisible by 23.
Together with the intervening valuations this gives divisibility by 512.
At 23011 a Lucas certificate proves that (23011^16+1)/2 is prime.
Its successor supplies the forbidden prime 157. The prime witnesses
1810997109776899100494657 and 2356097281 at powers 32 and 64
have successors divisible by the forbidden prime 11. At power 128
the prime 257 from PR 112735 gives divisibility by 256. At power 256 the
cofactor (23011^256+1)/(2*65537) has residue two modulo three and avoids
2, 5 and 65537. It supplies a further excluded prime, giving 512 at 23011.
The two residual bounds separate these strengthened cases from the other
three candidates inherited from the preceding reduction.
-/

-- Credit: @DanielZagaynov

namespace CandidateValuations

/-- Every positive integer congruent to two modulo three has a prime divisor
in the same residue class. -/
private theorem prime_factor_two_mod_three (m : ℕ) (hm : m % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ q ∣ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    by_cases hr : p % 3 = 2
    · exact ⟨p,hp,hr,hd⟩
    obtain ⟨u,hu⟩ := hd
    have hmu : (p % 3 * (u % 3)) % 3 = 2 := by rwa [hu, Nat.mul_mod] at hm
    have hr1 : p % 3 = 1 := by
      by_contra hn
      have hz : p % 3 = 0 := by omega
      simp [hz] at hmu
    have hu2 : u % 3 = 2 := by simpa [hr1] using hmu
    have hlt : u < m := by
      rw [hu]
      exact lt_mul_of_one_lt_left (show 0 < u by omega) hp.one_lt
    obtain ⟨q,hq,hqr,hqd⟩ := ih u hlt hu2
    exact ⟨q,hq,hqr,hu ▸ dvd_mul_of_dvd_right hqd p⟩

private theorem prime_227209669510913 : Nat.Prime 227209669510913 := by
  refine lucas_primality 227209669510913 (5 : ZMod 227209669510913) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 227209669510913 - 1 = [2^8, 11^1, 449^1, 547^1, 328519^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

private theorem prime_912557383 : Nat.Prime 912557383 := by
  refine lucas_primality 912557383 (3 : ZMod 912557383) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 912557383 - 1 = [2^1, 3^1, 11^1, 17^2, 47843^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

private theorem prime_5917191395503759644193 : Nat.Prime 5917191395503759644193 := by
  refine lucas_primality 5917191395503759644193 (10 : ZMod 5917191395503759644193) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 5917191395503759644193 - 1 = [2^5, 3^1, 43^1, 233^1, 6741551^1, 912557383^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_912557383).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

private theorem prime_3089853460689664037700454460711396012913475423080302283453666751570081 : Nat.Prime 3089853460689664037700454460711396012913475423080302283453666751570081 := by
  refine lucas_primality 3089853460689664037700454460711396012913475423080302283453666751570081 (7 : ZMod 3089853460689664037700454460711396012913475423080302283453666751570081) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 3089853460689664037700454460711396012913475423080302283453666751570081 - 1 = [2^5, 3^1, 5^1, 11^1, 13^1, 17^1, 59^1, 97^1, 523^1, 617^1, 58193^1, 2729413^1, 6714577^1, 227209669510913^1, 5917191395503759644193^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_227209669510913).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_5917191395503759644193).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

private theorem prime_20074268814119147 : Nat.Prime 20074268814119147 := by
  refine lucas_primality 20074268814119147 (2 : ZMod 20074268814119147) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 20074268814119147 - 1 = [2^1, 11^1, 89^1, 1049^1, 54503^1, 179321^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

private theorem prime_1810997109776899100494657 : Nat.Prime 1810997109776899100494657 := by
  refine lucas_primality 1810997109776899100494657 (5 : ZMod 1810997109776899100494657) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 1810997109776899100494657 - 1 = [2^6, 3^2, 156623^1, 20074268814119147^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_20074268814119147).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

private theorem prime_2356097281 : Nat.Prime 2356097281 := by
  refine lucas_primality 2356097281 (7 : ZMod 2356097281) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 2356097281 - 1 = [2^8, 3^1, 5^1, 19^1, 43^1, 751^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

private theorem force_prime {n p q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (h2 : ¬ q ∣ 2)
    (hd : q ∣ p ^ n.factorization p + 1) : q ∣ n := by
  obtain ⟨hn, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.ne'] at hsum
  have h : 1 + p ^ n.factorization p ∣ 2*n := by
    rw [← hsum]
    exact Finset.dvd_prod_of_mem _ hp
  rw [add_comm] at hd
  exact (hq.dvd_mul.mp (hd.trans h)).resolve_left h2

private theorem lift_power {n w d q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hw : w ∈ n.primeFactors) (hq : q.Prime) (h2 : ¬ q ∣ 2)
    (hd : q ∣ w^d + 1) (hno : ¬ q ∣ n) (hm : d ∣ n.factorization w) :
    (2*d) ∣ n.factorization w := by
  obtain ⟨t,ht⟩ := hm
  by_cases he : Even t
  · obtain ⟨x,hx⟩ := he
    exact ⟨x, by rw [ht,hx]; ring⟩
  · have hodd : Odd t := by simpa using he
    have hs := hodd.nat_add_dvd_pow_add_pow (w^d) 1
    simp only [one_pow, ← pow_mul, ← ht] at hs
    exact (hno (force_prime hu hw hq h2 (hd.trans hs))).elim

/-- At each listed prime the unitary-perfect balance forces a higher power of
two in its exponent. The three larger powers distinguish the surviving cases. -/
theorem forced_power {n w : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p : ℕ, p ∈ ({3967,65537,w} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hw : w ∈ ({20809,21031,22531,23011,24391} : Finset ℕ))
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ n → p < 2224 →
      p ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ))
    (hmod : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p % 3 = 2 → p ∣ n →
      p ∈ ({3967,65537,w} : Finset ℕ)) :
    (if w = 21031 ∨ w = 23011 then 512
     else if w = 20809 then 64 else if w = 22531 then 32 else 16) ∣
      n.factorization w := by
  have hn := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu).1
  have wf := (hS w).mp (by simp)
  have wmem : w ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨wf.1, (dvd_pow_self w (by decide : 2 ≠ 0)).trans wf.2.2, hn.ne'⟩
  have small (q : ℕ) (pr : q.Prime) (hlt : q < 2224)
      (ha : q ∉ ({2,3,5,7,19,31,223,607} : Finset ℕ)) : ¬ q ∣ n :=
    fun hd => ha (hsmall q pr hd hlt)
  have large (q : ℕ) (pr : q.Prime) (h2 : q ≠ 2) (h5 : q ≠ 5) (hr : q%3=2)
      (ha : q ∉ ({3967,65537,w} : Finset ℕ)) : ¬ q ∣ n :=
    fun hd => ha (hmod q pr h2 h5 hr hd)
  have backward (p q : ℕ) (hp : p.Prime) (h2p : p ≠ 2)
      (hnot : p ∉ ({3967,65537,w} : Finset ℕ)) (hq : q.Prime)
      (h2q : ¬ q ∣ 2) (hd : q ∣ p+1) (hno : ¬ q ∣ n) : ¬ p ∣ n := by
    intro hpn
    have one : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hn.ne' hpn
    have few : ¬ 2 ≤ n.factorization p := fun h =>
      hnot ((hS p).mpr ⟨hp,h2p,(hp.pow_dvd_iff_le_factorization hn.ne').mpr h⟩)
    have hval : n.factorization p = 1 := by omega
    exact hno (force_prime hu (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.ne'⟩) hq h2q
      (by simpa only [hval, pow_one] using hd))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl

  · have h2 : 2 ∣ n.factorization 20809 :=
      lift_power (d:=1) hu wmem (q:=2081) (by norm_num1) (by decide) (by decide)
        (small 2081 (by norm_num1) (by decide) (by decide)) (one_dvd _)
    have h4 : 4 ∣ n.factorization 20809 :=
      lift_power (d:=2) hu wmem (q:=11969) (by norm_num1) (by decide) (by decide)
        (large 11969 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h2
    have h8 : 8 ∣ n.factorization 20809 :=
      lift_power (d:=4) hu wmem (q:=337) (by norm_num1) (by decide) (by decide)
        (small 337 (by norm_num1) (by decide) (by decide)) h4
    have h16 : 16 ∣ n.factorization 20809 :=
      lift_power (d:=8) hu wmem (q:=257) (by norm_num1) (by decide) (by decide)
        (small 257 (by norm_num1) (by decide) (by decide)) h8
    have h32 : 32 ∣ n.factorization 20809 :=
      lift_power (d:=16) hu wmem (q:=97) (by norm_num1) (by decide) (by decide)
        (small 97 (by norm_num1) (by decide) (by decide)) h16
    have h64 : 64 ∣ n.factorization 20809 :=
      lift_power (d:=32) hu wmem (q:=193) (by norm_num1) (by decide) (by decide)
        (small 193 (by norm_num1) (by decide) (by decide)) h32
    exact h64
  · have h2 : 2 ∣ n.factorization 21031 :=
      lift_power (d:=1) hu wmem (q:=11) (by norm_num1) (by decide) (by decide)
        (small 11 (by norm_num1) (by decide) (by decide)) (one_dvd _)
    have h4 : 4 ∣ n.factorization 21031 :=
      lift_power (d:=2) hu wmem (q:=241) (by norm_num1) (by decide) (by decide)
        (small 241 (by norm_num1) (by decide) (by decide)) h2
    have h8 : 8 ∣ n.factorization 21031 :=
      lift_power (d:=4) hu wmem (q:=17) (by norm_num1) (by decide) (by decide)
        (small 17 (by norm_num1) (by decide) (by decide)) h4
    have h16 : 16 ∣ n.factorization 21031 :=
      lift_power (d:=8) hu wmem (q:=97) (by norm_num1) (by decide) (by decide)
        (small 97 (by norm_num1) (by decide) (by decide)) h8
    have h32 : 32 ∣ n.factorization 21031 :=
      lift_power (d:=16) hu wmem (q:=59548897) (by norm_num1) (by decide) (by decide)
        (backward 59548897 389 (by norm_num1) (by decide) (by decide) (by norm_num1) (by decide) (by decide) (small 389 (by norm_num1) (by decide) (by decide))) h16
    have h64 : 64 ∣ n.factorization 21031 :=
      lift_power (d:=32) hu wmem (q:=4163009) (by norm_num1) (by decide) (by decide)
        (large 4163009 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h32
    have h128 : 128 ∣ n.factorization 21031 :=
      lift_power (d:=64) hu wmem (q:=641) (by norm_num1) (by decide) (by decide)
        (small 641 (by norm_num1) (by decide) (by decide)) h64
    have h256 : 256 ∣ n.factorization 21031 :=
      lift_power (d:=128) hu wmem (q:=257) (by norm_num1) (by decide) (by decide)
        (small 257 (by norm_num1) (by decide) (by decide)) h128
    have h512 : 512 ∣ n.factorization 21031 :=
      lift_power (d:=256) hu wmem (q:=7681) (by norm_num1) (by decide) (by decide)
        (backward 7681 23 (by norm_num1) (by decide) (by decide) (by norm_num1) (by decide) (by decide) (small 23 (by norm_num1) (by decide) (by decide))) h256
    exact h512
  · have h2 : 2 ∣ n.factorization 22531 :=
      lift_power (d:=1) hu wmem (q:=43) (by norm_num1) (by decide) (by decide)
        (small 43 (by norm_num1) (by decide) (by decide)) (one_dvd _)
    have h4 : 4 ∣ n.factorization 22531 :=
      lift_power (d:=2) hu wmem (q:=797) (by norm_num1) (by decide) (by decide)
        (small 797 (by norm_num1) (by decide) (by decide)) h2
    have h8 : 8 ∣ n.factorization 22531 :=
      lift_power (d:=4) hu wmem (q:=113) (by norm_num1) (by decide) (by decide)
        (small 113 (by norm_num1) (by decide) (by decide)) h4
    have h16 : 16 ∣ n.factorization 22531 :=
      lift_power (d:=8) hu wmem (q:=17) (by norm_num1) (by decide) (by decide)
        (small 17 (by norm_num1) (by decide) (by decide)) h8
    have h32 : 32 ∣ n.factorization 22531 :=
      lift_power (d:=16) hu wmem (q:=859841) (by norm_num1) (by decide) (by decide)
        (large 859841 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h16
    exact h32
  · have h2 : 2 ∣ n.factorization 23011 :=
      lift_power (d:=1) hu wmem (q:=11) (by norm_num1) (by decide) (by decide)
        (small 11 (by norm_num1) (by decide) (by decide)) (one_dvd _)
    have h4 : 4 ∣ n.factorization 23011 :=
      lift_power (d:=2) hu wmem (q:=97) (by norm_num1) (by decide) (by decide)
        (small 97 (by norm_num1) (by decide) (by decide)) h2
    have h8 : 8 ∣ n.factorization 23011 :=
      lift_power (d:=4) hu wmem (q:=617) (by norm_num1) (by decide) (by decide)
        (small 617 (by norm_num1) (by decide) (by decide)) h4
    have h16 : 16 ∣ n.factorization 23011 :=
      lift_power (d:=8) hu wmem (q:=17) (by norm_num1) (by decide) (by decide)
        (small 17 (by norm_num1) (by decide) (by decide)) h8
    have h32 : 32 ∣ n.factorization 23011 :=
      lift_power (d:=16) hu wmem (q:=3089853460689664037700454460711396012913475423080302283453666751570081) prime_3089853460689664037700454460711396012913475423080302283453666751570081 (by decide) (by decide)
        (backward 3089853460689664037700454460711396012913475423080302283453666751570081 157 prime_3089853460689664037700454460711396012913475423080302283453666751570081 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (small 157 (by norm_num1) (by decide) (by decide))) h16
    have h64 : 64 ∣ n.factorization 23011 :=
      lift_power (d:=32) hu wmem (q:=1810997109776899100494657) prime_1810997109776899100494657 (by decide) (by decide)
        (backward 1810997109776899100494657 11 prime_1810997109776899100494657 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (small 11 (by norm_num1) (by decide) (by decide))) h32
    have h128 : 128 ∣ n.factorization 23011 :=
      lift_power (d:=64) hu wmem (q:=2356097281) prime_2356097281 (by decide) (by decide)
        (backward 2356097281 11 prime_2356097281 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (small 11 (by norm_num1) (by decide) (by decide))) h64
    have h256 : 256 ∣ n.factorization 23011 :=
      lift_power (d:=128) hu wmem (q:=257) (by norm_num1) (by decide) (by decide)
        (small 257 (by norm_num1) (by decide) (by decide)) h128
    let J : ℕ := (23011^256+1)/(2*65537)
    obtain ⟨q,hq,hr,hqd⟩ := prime_factor_two_mod_three J (by decide)
    have nq2 : q ≠ 2 := fun he => (show ¬ 2 ∣ J by decide) (he ▸ hqd)
    have nq5 : q ≠ 5 := fun he => (show ¬ 5 ∣ J by decide) (he ▸ hqd)
    have nq65 : q ≠ 65537 := fun he => (show ¬ 65537 ∣ J by decide) (he ▸ hqd)
    have nqs : q ∉ ({3967,65537,23011} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl)
      · norm_num at hr
      · exact nq65 rfl
      · norm_num at hr
    have nqTwo : ¬ q ∣ 2 := fun hd => nq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
    exact lift_power (d:=256) hu wmem hq nqTwo (hqd.trans (show J ∣ 23011^256+1 by decide))
      (large q hq nq2 nq5 hr nqs) h256
  · have h2 : 2 ∣ n.factorization 24391 :=
      lift_power (d:=1) hu wmem (q:=3049) (by norm_num1) (by decide) (by decide)
        (backward 3049 61 (by norm_num1) (by decide) (by decide) (by norm_num1) (by decide) (by decide) (small 61 (by norm_num1) (by decide) (by decide))) (one_dvd _)
    have h4 : 4 ∣ n.factorization 24391 :=
      lift_power (d:=2) hu wmem (q:=17) (by norm_num1) (by decide) (by decide)
        (small 17 (by norm_num1) (by decide) (by decide)) h2
    have h8 : 8 ∣ n.factorization 24391 :=
      lift_power (d:=4) hu wmem (q:=457) (by norm_num1) (by decide) (by decide)
        (small 457 (by norm_num1) (by decide) (by decide)) h4
    have h16 : 16 ∣ n.factorization 24391 :=
      lift_power (d:=8) hu wmem (q:=505409) (by norm_num1) (by decide) (by decide)
        (large 505409 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h8
    exact h16

end CandidateValuations

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q) →
    n.factorization 3967 % 2 = 1 → 7 ≤ n.factorization 3967 →
    (∀ d ∈ ({3, 5, 11, 13, 17, 23, 29, 31, 41, 47, 53, 137, 173, 193, 233, 281, 443, 491} : Finset ℕ),
      ¬ d ∣ n.factorization 3967) →
    (∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S → 128 ∣ n.factorization 65537 →
    S.card = 3 → 7933 ∣ n → 8191 ∣ n → 16381 ∣ n → 19423 ∣ n → 63463 ∣ n →
    n.factorization 7933 = 1 → n.factorization 8191 = 1 → n.factorization 16381 = 1 →
    n.factorization 19423 = 1 → n.factorization 63463 = 1 →
    (∃ w ∈ S, S = {3967, 65537, w} ∧ ((w = 21031 ∧ 512 ∣ n.factorization w) ∨
      (w = 23011 ∧ 512 ∣ n.factorization w))) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q) →
    n.factorization 3967 % 2 = 1 → 7 ≤ n.factorization 3967 →
    (∀ d ∈ ({3, 5, 11, 13, 17, 23, 29, 31, 41, 47, 53, 137, 173, 193, 233, 281, 443, 491} : Finset ℕ),
      ¬ d ∣ n.factorization 3967) →
    (∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S → 128 ∣ n.factorization 65537 →
    S.card = 3 → 7933 ∣ n → 8191 ∣ n → 16381 ∣ n → 19423 ∣ n → 63463 ∣ n →
    n.factorization 7933 = 1 → n.factorization 8191 = 1 → n.factorization 16381 = 1 →
    n.factorization 19423 = 1 → n.factorization 63463 = 1 →
    (∃ w ∈ S, S = {3967, 65537, w} ∧ ((w = 20809 ∧ 64 ∣ n.factorization w) ∨
      (w = 22531 ∧ 32 ∣ n.factorization w) ∨ (w = 24391 ∧ 16 ∣ n.factorization w))) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hu hsquare S hs hprod h3 h5 h7 h19 h31 h223 h607 h3967
    hsmall hmod hodd hseven hlist hno31 ha h65 h128 hc h79 h81 h16 h19' h63
    v79 v81 v16 v19 v63 hwin
  obtain ⟨w, hw, hsEq, hcand⟩ := hwin
  have hpow := CandidateValuations.forced_power (w := w) hu (hsEq ▸ hs) hcand
    (fun q hq hd hl => by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using (hsmall q hq hd hl))
    (fun q hq h2 h5' hr hd => hsEq ▸ (hmod q hq h2 h5' hr hd).1)
  by_cases hfirst : w = 21031 ∨ w = 23011
  · apply (le_max_left A B).trans'
    apply hA n hu hsquare S hs hprod h3 h5 h7 h19 h31 h223 h607 h3967 hsmall
      hmod hodd hseven hlist hno31 ha h65 h128 hc h79 h81 h16 h19' h63 v79 v81 v16 v19 v63
    refine ⟨w,hw,hsEq,?_⟩
    rcases hfirst with rfl | rfl
    · exact Or.inl ⟨rfl, hpow⟩
    · exact Or.inr ⟨rfl, hpow⟩
  · apply (le_max_right A B).trans'
    apply hB n hu hsquare S hs hprod h3 h5 h7 h19 h31 h223 h607 h3967 hsmall
      hmod hodd hseven hlist hno31 ha h65 h128 hc h79 h81 h16 h19' h63 v79 v81 v16 v19 v63
    refine ⟨w,hw,hsEq, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcand
    rcases hcand with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl,hpow⟩
    · exact (hfirst (Or.inl rfl)).elim
    · exact Or.inr (Or.inl ⟨rfl,hpow⟩)
    · exact (hfirst (Or.inr rfl)).elim
    · exact Or.inr (Or.inr ⟨rfl,hpow⟩)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1_H1_R1
