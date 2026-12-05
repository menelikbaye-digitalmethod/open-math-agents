import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
In this branch 65537 has exponent at least 128. Its component forces the
prime 14379237889 into the repeated-prime set, with exponent divisible by 16.
It is 1 modulo 3, so it cannot occupy any of the slots counted by the
cyclotomic layers for 65537. This gives a bound of 120 on the contribution
of the component of 2 to the 65537-adic valuation of the unitary divisor sum.
At least eight more copies of 65537 must come from odd components.

The two remaining exponent bounds distinguish where at least half of this
deficit occurs, among simple odd primes or among repeated odd primes.
The cardinality and cyclotomic layer lemmas below are from the sibling
reduction at commit 0fe7f2da8. The Lucas certificate for 14379237889 is
from commit e044821fe.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.Erdos1052H2H1 (component_dvd lift_odd_dvd)

private theorem prime_14379237889 : Nat.Prime 14379237889 := by
  refine lucas_primality 14379237889 (29 : ZMod 14379237889) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 14379237889-1 = [2^9, 3^1, 23^1, 191^1, 2131^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^7189618944 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^4793079296 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^625184256 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 191)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^75283968 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2131)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^6747648 ≠ 1
    reduce_mod_char
    decide

private theorem card_cap {S : Finset ℕ} (h : 65537 ∈ S)
    (hf : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hp : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) :
    S.card ≤ 121 := by
  let f (z : ℕ) := (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))
  have hden {z : ℕ} (hz : z ∈ S) : 0 < (z:ℚ)-2-(S.card:ℚ) := by
    have : (S.card:ℚ) + 3 ≤ z := by exact_mod_cast (hf z hz).2
    linarith
  have hle {z : ℕ} (hz : z ∈ S) : 1 ≤ f z := by
    dsimp [f]
    apply (le_div_iff₀ (hden hz)).mpr
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have hrest : 1 ≤ ∏ z ∈ S.erase 65537, f z :=
    Finset.one_le_prod (fun _ hz => hle (Finset.mem_of_mem_erase hz))
  change (∏ z ∈ S, f z) ≤ _ at hp
  rw [← Finset.mul_prod_erase _ _ h] at hp
  have h1 : f 65537 ≤ 2101/2097 := (le_mul_of_one_le_right (by linarith [hle h]) hrest).trans hp
  have hh := (div_le_iff₀ (hden h)).mp h1
  norm_num at hh
  by_contra! hh'
  have hh'' : (122 : ℚ) ≤ S.card := by exact_mod_cast hh'
  linarith

theorem erdos1052_fresh_layer_general {r x : ℕ} (hr : r.Prime) (hro : Odd r)
    (hr3 : r % 3 = 2) (hx3 : x % 3 = 1) (hrx : r ∣ x + 1) :
    ∃ q : ℕ, q.Prime ∧ q ≠ r ∧ q % 3 = 2 ∧ q ∣ (x ^ r + 1) ∧ ¬ q ∣ (x + 1) := by
  let : Fact r.Prime := ⟨hr⟩
  have hnrx : ¬ r ∣ x := by
    intro h
    exact hr.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right h).mp hrx))
  obtain ⟨m, hm⟩ : x + 1 ∣ x ^ r + 1 := by
    simpa only [one_pow] using hro.nat_add_dvd_pow_add_pow x 1
  have hm0 : m ≠ 0 := by
    intro h
    simp [h] at hm
  have hmval : padicValNat r m = 1 := by
    have h : padicValNat r (x ^ r + 1) = padicValNat r (x + 1) + 1 := by
      simpa only [one_pow, padicValNat_self] using
        (padicValNat.pow_add_pow (p := r) (x := x) (y := 1) hro hrx hnrx hro)
    rw [hm, padicValNat.mul (Nat.succ_ne_zero x) hm0] at h
    exact Nat.add_left_cancel h
  obtain ⟨k, hk⟩ : r ∣ m :=
    (dvd_iff_padicValNat_ne_zero hm0).mpr (hmval.trans_ne (by decide))
  have hk0 : k ≠ 0 := by
    intro h
    exact hm0 (by simp [hk, h])
  have hkn : ¬ r ∣ k := by
    rw [hk, padicValNat.mul hr.ne_zero hk0, padicValNat_self] at hmval
    exact mt (one_le_padicValNat_of_dvd hk0) (by omega)
  have hxmod : x ≡ 1 [MOD 3] := hx3
  have hv3 : (x ^ r + 1) % 3 = 2 := by
    have h := (hxmod.pow r).add (Nat.ModEq.refl 1)
    rw [one_pow] at h
    exact h
  have hbase3 : (x + 1) % 3 = 2 := hxmod.add (Nat.ModEq.refl 1)
  have hm3 : m % 3 = 1 := by
    rw [hm, Nat.mul_mod (x + 1) m 3, hbase3] at hv3
    omega
  have hk3 : k % 3 = 2 := by
    rw [hk, Nat.mul_mod r k 3, hr3] at hm3
    omega
  obtain ⟨q, hq, hqk, hq3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 k hk3
  have hqne : q ≠ r := by
    rintro rfl
    exact hkn hqk
  have hqm : q ∣ m := hk ▸ dvd_mul_of_dvd_right hqk r
  refine ⟨q, hq, hqne, hq3, hm ▸ dvd_mul_of_dvd_right hqm (x + 1), ?_⟩
  intro hqx
  let s : ℤ := ∑ j ∈ Finset.range r, (x : ℤ) ^ j * (-1 : ℤ) ^ (r - 1 - j)
  have hs : s * ((x : ℤ) + 1) = (x : ℤ) ^ r + 1 := by
    simpa only [s, sub_neg_eq_add, Odd.neg_pow hro, one_pow] using geom_sum₂_mul (x : ℤ) (-1) r
  have hmZ : (x : ℤ) ^ r + 1 = ((x : ℤ) + 1) * (m : ℤ) := by exact_mod_cast hm
  have hsm : s = (m : ℤ) := by
    apply mul_right_cancel₀ (show (x : ℤ) + 1 ≠ 0 by positivity)
    rw [hs, hmZ, mul_comm]
  have hqZ : (q : ℤ) ∣ (x : ℤ) - (-1 : ℤ) := by
    rw [sub_neg_eq_add]
    exact_mod_cast hqx
  have hqs : (q : ℤ) ∣ s := by
    rw [hsm]
    exact_mod_cast hqm
  have hqr := (dvd_geom_sum₂_iff_of_dvd_sub (n := r) hqZ).mp hqs
  have he : Even (r - 1) := by
    obtain ⟨a, ha⟩ := hro
    exact ⟨a, by omega⟩
  rw [he.neg_one_pow, mul_one] at hqr
  exact hqne ((Nat.prime_dvd_prime_iff_eq hq hr).mp (by exact_mod_cast hqr))

namespace Erdos1052Factor

theorem general_layer_count {m r : ℕ} {S : Finset ℕ} (hm : m % 32 = 16)
    (hr : r.Prime) (hrOdd : Odd r) (hr3 : r % 3 = 2) (hrd : r ∣ 2 ^ m + 1)
    (hforce : ∀ q : ℕ, q.Prime → q % 3 = 2 → q ∣ 2 ^ m + 1 → q ∈ S)
    (hlayer : ∀ x r : ℕ, r.Prime → Odd r → r % 3 = 2 → x % 3 = 1 →
      r ∣ x + 1 → ∃ q : ℕ, q.Prime ∧ q ≠ r ∧ q % 3 = 2 ∧
        q ∣ x ^ r + 1 ∧ ¬ q ∣ x + 1) :
    padicValNat r m < S.card := by
  classical
  let k := padicValNat r m
  obtain ⟨u, hu⟩ : r ^ k ∣ m := pow_padicValNat_dvd
  have hmEven : Even m := Nat.even_iff.mpr (by omega)
  have huEven : Even u := by
    rw [hu, Nat.even_mul] at hmEven
    exact hmEven.resolve_left (Nat.not_even_iff_odd.mpr (hrOdd.pow (n := k)))
  let a (i : ℕ) := u * r ^ i
  have ha_succ (i : ℕ) : a (i + 1) = a i * r := by
    dsimp [a]
    rw [pow_succ, mul_assoc]
  have hlevel_m (i : ℕ) (hi : i ≤ k) : 2 ^ a i + 1 ∣ 2 ^ m + 1 := by
    have ha : m = a i * r ^ (k - i) := by
      calc
        m = r ^ k * u := hu
        _ = u * (r ^ i * r ^ (k - i)) := by
          rw [← pow_add, Nat.add_sub_of_le hi, mul_comm]
        _ = a i * r ^ (k - i) := by rw [mul_assoc]
    rw [ha, pow_mul (2 : ℕ) (a i) (r ^ (k - i))]
    simpa using (hrOdd.pow (n := k - i)).nat_add_dvd_pow_add_pow (2 ^ a i) 1
  have hlevel_succ (i : ℕ) : 2 ^ a i + 1 ∣ 2 ^ a (i + 1) + 1 := by
    rw [ha_succ, pow_mul (2 : ℕ) (a i) r]
    simpa using hrOdd.nat_add_dvd_pow_add_pow (2 ^ a i) 1
  let : Fact r.Prime := ⟨hr⟩
  have hzero : (2 : ZMod r) ^ u + 1 = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff _ r).mpr hrd
    push_cast at hz
    rw [hu, mul_comm (r ^ k) u, pow_mul, ZMod.pow_card_pow] at hz
    exact hz
  have hbase (i : ℕ) : r ∣ 2 ^ a i + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    push_cast
    dsimp [a]
    rw [pow_mul, ZMod.pow_card_pow]
    exact hzero
  have hmod (i : ℕ) : 2 ^ a i % 3 = 1 := by
    have hEven : Even (a i) := huEven.mul_right _
    obtain ⟨j, hj⟩ := hEven.two_dvd
    rw [hj, pow_mul]
    change 4 ^ j ≡ 1 [MOD 3]
    simpa using (show 4 ≡ 1 [MOD 3] by decide).pow j
  let T (i : ℕ) := S.filter (fun q => q ∣ 2 ^ a i + 1)
  have hcard (i : ℕ) (hi : i ≤ k) : i + 1 ≤ (T i).card := by
    induction i with
    | zero =>
      have hmem : r ∈ T 0 := Finset.mem_filter.mpr ⟨hforce r hr hr3 hrd, hbase 0⟩
      exact Finset.card_pos.mpr ⟨_, hmem⟩
    | succ i ih =>
      obtain ⟨q, hq, _, hq3, hqnext, hqprev⟩ :=
        hlayer (2 ^ a i) r hr hrOdd hr3 (hmod i) (hbase i)
      have hqdiv : q ∣ 2 ^ a (i + 1) + 1 := by
        rwa [ha_succ, pow_mul]
      have hqS := hforce q hq hq3 (hqdiv.trans (hlevel_m (i + 1) hi))
      have hqT : q ∈ T (i + 1) := Finset.mem_filter.mpr ⟨hqS, hqdiv⟩
      have hqnot : q ∉ T i := fun h => hqprev (Finset.mem_filter.mp h).2
      have hsub : insert q (T i) ⊆ T (i + 1) := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact hqT
        · obtain ⟨hpS, hpd⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨hpS, hpd.trans (hlevel_succ i)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hqnot] at hle
      exact (Nat.add_le_add_right (ih (Nat.le_of_succ_le hi)) 1).trans hle
  exact (hcard k le_rfl).trans (Finset.card_le_card (Finset.filter_subset _ _))

end Erdos1052Factor

namespace Erdos1052Factor

private theorem odd_component_dvd {n b q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hb : b.Prime) (hbn : b ∣ n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ b ^ n.factorization b + 1) : q ∣ n := by
  have hm := Nat.mem_primeFactors.mpr ⟨hb, hbn, hn.2.ne'⟩
  have hprod : q ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact (by simpa [Nat.add_comm] using hd : q ∣ 1 + b ^ n.factorization b).trans
      (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hm)
  exact (hq.dvd_mul.mp hprod).resolve_left fun h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)

private theorem five_not_dvd_component {b e : ℕ} (hb : b ≡ 2 [MOD 5])
    (he : 4 ∣ e) : ¬ 5 ∣ b ^ e + 1 := by
  obtain ⟨k, rfl⟩ := he
  intro hd
  have hb4 : b ^ 4 ≡ 1 [MOD 5] := (hb.pow 4).trans (by decide)
  have h : b ^ (4 * k) + 1 ≡ 2 [MOD 5] := by
    rw [pow_mul]
    simpa using (hb4.pow k).add_right 1
  rw [Nat.dvd_iff_mod_eq_zero] at hd
  change (b ^ (4 * k) + 1) % 5 = 2 at h
  omega

private theorem mem_repeated_of_mod3 {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3S : 3 ∉ S) (h5S : 5 ∉ S)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq3 : q % 3 = 2) (hqn : q ∣ n) :
    q ∈ S := by
  by_contra hqS
  obtain ⟨K, K', P, hP, hK, _, _, hE, hmem⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.setup7 hn hS h2
  obtain ⟨_, _, hunique, _, _, _, _, _⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP hK hE
  exact hq5 (hunique 3 (by decide) (by decide) h3S q
    ((hmem q).mpr ⟨hq, hq2, hqn, hqS⟩) 5
    ((hmem 5).mpr ⟨by decide, by decide, h5, h5S⟩) (by omega) (by decide))

theorem two_component_mod3_repeated {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h5 : 5 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 25000 ≤ z) (hm : padicValNat 2 n % 32 = 16)
    (q : ℕ) (hq : q.Prime) (hq3 : q % 3 = 2)
    (hd : q ∣ 2 ^ padicValNat 2 n + 1) : q ∈ S := by
  have hmpos : 0 < padicValNat 2 n := by omega
  have htwo : 2 ∣ n := dvd_of_one_le_padicValNat hmpos
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hpow : 2 ∣ 2 ^ padicValNat 2 n :=
      by simpa only [pow_one] using (pow_dvd_pow 2 hmpos)
    omega
  have hq5 : q ≠ 5 := by
    rintro rfl
    exact five_not_dvd_component (b := 2) (by decide) (by omega) hd
  have hqn := odd_component_dvd hn Nat.prime_two htwo hq hq2
    (by rwa [Nat.factorization_def _ Nat.prime_two])
  exact mem_repeated_of_mod3 hn htwo h5 hS (fun h => by have := hge 3 h; omega)
    (fun h => by have := hge 5 h; omega) hq hq2 hq5 hq3 hqn

end Erdos1052Factor

private theorem forced_prime {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hF : 65537 ∈ S) (he : n.factorization 65537 % 256 = 128)
    (hmiss : ∀ r ∈ ({83, 613, 17, 193} : Finset ℕ), ¬ r ∣ n) :
    14379237889 ∈ S ∧ 16 ∣ n.factorization 14379237889 := by
  have hFn : 65537 ∣ n :=
    (dvd_pow_self 65537 (by decide : 2 ≠ 0)).trans ((hS _).mp hF).2.2
  have hp := prime_14379237889
  have hpn : 14379237889 ∣ n :=
    component_dvd hn ((hS _).mp hF).1 hFn hp (by decide)
      (lift_odd_dvd (d := 128) he (by decide))
  have exclude (d r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2)
      (hm : r ∈ ({83, 613, 17, 193} : Finset ℕ)) (hit : r ∣ 14379237889 ^ d + 1) :
      n.factorization 14379237889 % (2 * d) ≠ d := fun hc =>
    hmiss r hm (component_dvd hn hp hpn hr hr2 (lift_odd_dvd hc hit))
  have h1 := exclude 1 83 (by norm_num) (by decide) (by decide) (by decide)
  have h2 := exclude 2 613 (by norm_num) (by decide) (by decide) (by decide)
  have h4 := exclude 4 17 (by norm_num) (by decide) (by decide) (by decide)
  have h8 := exclude 8 193 (by norm_num) (by decide) (by decide) (by decide)
  have h16 : 16 ∣ n.factorization 14379237889 := by omega
  have hpos := hp.factorization_pos_of_dvd hn.2.ne' hpn
  have hsquare : 14379237889 ^ 2 ∣ n :=
    (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)
  exact ⟨(hS _).mpr ⟨hp, by decide, hsquare⟩, h16⟩

private theorem seed_valuation {m : ℕ} (hm : m % 32 = 16) :
    (1 + 2 ^ m).factorization 65537 = 1 + padicValNat 65537 m := by
  have hF : Nat.Prime 65537 := by norm_num
  let : Fact (Nat.Prime 65537) := ⟨hF⟩
  obtain ⟨u, hu⟩ : ∃ u, m = 16 * (2 * u + 1) := ⟨m / 32, by omega⟩
  have huOdd : Odd (2 * u + 1) := ⟨u, rfl⟩
  have hlte := padicValNat.pow_add_pow (p := 65537) (x := (2 : ℕ) ^ 16) (y := 1)
    (by decide : Odd 65537) (by decide) (by decide) huOdd
  rw [one_pow, show (2 : ℕ) ^ 16 + 1 = 65537 by decide, padicValNat_self] at hlte
  rw [Nat.factorization_def _ hF, hu, pow_mul, Nat.add_comm 1, hlte,
    padicValNat.mul (by decide : 16 ≠ 0) (by omega),
    padicValNat.eq_zero_of_not_dvd (by decide : ¬65537 ∣ 16), zero_add]

theorem valuation_balance {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hm : padicValNat 2 n % 32 = 16) :
    n.factorization 65537 = 1 + padicValNat 65537 (padicValNat 2 n) +
      (∑ q ∈ n.primeFactors.erase 2 \ S, (q + 1).factorization 65537) +
      ∑ q ∈ S, (1 + q ^ n.factorization q).factorization 65537 := by
  classical
  let f (p : ℕ) := (1 + p ^ n.factorization p).factorization 65537
  have hfull : (∑ p ∈ n.primeFactors, f p) = n.factorization 65537 := by
    have h := congrArg (fun t : ℕ => t.factorization 65537)
      (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 65537 =
      (2 * n).factorization 65537 at h
    have nz (p : ℕ) (_ : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ≠ 0 := by omega
    rw [Nat.factorization_prod nz, Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 65537 ∣ 2), zero_add] at h
    exact h
  have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn.2.ne'⟩
  have hsub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpr, hne, hsq⟩ := (hS p).mp hp
    exact Finset.mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr
      ⟨hpr, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq, hn.2.ne'⟩⟩
  have simple (q : ℕ) (hq : q ∈ n.primeFactors.erase 2 \ S) :
      f q = (q + 1).factorization 65537 := by
    obtain ⟨hqodd, hqS⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hne, hqn⟩ := Finset.mem_erase.mp hqodd
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hqn
    have hlo := hpr.factorization_pos_of_dvd hn.2.ne' hd
    have hhi : ¬ 2 ≤ n.factorization q := fun h =>
      hqS ((hS _).mpr ⟨hpr, hne, (hpr.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    simp [f, show n.factorization q = 1 by omega, Nat.add_comm]
  have hone := Finset.sum_congr rfl simple
  have hrest := Finset.sum_sdiff (f := f) hsub
  have htwo := Finset.sum_erase_add _ f hmem
  have hseed : f 2 = 1 + padicValNat 65537 (padicValNat 2 n) := by
    dsimp [f]
    rw [Nat.factorization_def n Nat.prime_two, seed_valuation hm]
  change n.factorization 65537 = _ + ∑ q ∈ S, f q
  rw [← hfull, ← htwo, ← hrest, hone, hseed]
  ac_rfl


/-- Simple odd primes supply at least half of the missing factors of 65537. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, z = 65537 ∨ 40422 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    ¬ (126943 ∣ n ∧ ¬ 126943 ^ 2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071 ^ 2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383 ^ 2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111 ^ 2 ∣ n) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    (∀ d ∈ ({3, 7, 17, 31, 41, 43, 73, 83, 109} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    n.factorization 65537 % 256 = 128 →
    (∀ d ∈ ({7, 13, 41} : Finset ℕ), ¬ d ∣ n.factorization 65537) →
    14379237889 ∈ S → 16 ∣ n.factorization 14379237889 →
    padicValNat 65537 (padicValNat 2 n) ≤ 119 →
    n.factorization 65537 ≤ 1 + padicValNat 65537 (padicValNat 2 n) +
      2 * (∑ q ∈ n.primeFactors.erase 2 \ S, (q + 1).factorization 65537) →
    padicValNat 2 n ≤ A

/-- Repeated odd primes supply at least half of the missing factors of 65537. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, z = 65537 ∨ 40422 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    ¬ (126943 ∣ n ∧ ¬ 126943 ^ 2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071 ^ 2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383 ^ 2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111 ^ 2 ∣ n) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    (∀ d ∈ ({3, 7, 17, 31, 41, 43, 73, 83, 109} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    n.factorization 65537 % 256 = 128 →
    (∀ d ∈ ({7, 13, 41} : Finset ℕ), ¬ d ∣ n.factorization 65537) →
    14379237889 ∈ S → 16 ∣ n.factorization 14379237889 →
    padicValNat 65537 (padicValNat 2 n) ≤ 119 →
    n.factorization 65537 ≤ 1 + padicValNat 65537 (padicValNat 2 n) +
      2 * (∑ q ∈ S, (1 + q ^ n.factorization q).factorization 65537) →
    padicValNat 2 n ≤ A


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns S hS hadm hthin h4 h3 h5 h7 h19 hsup h16 h64 h31 h223 h607 h3967 h80 hY hge
    h8191 h7933 h16381 h19423 hall hsimple hfour hm hF hma he hde
  have hmiss : ∀ r ∈ ({83, 613, 17, 193} : Finset ℕ), ¬ r ∣ n := by
    intro r hr hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      have h := hall _ (by norm_num) hd (by decide) <;> norm_num at h
  obtain ⟨hpS, hp16⟩ := forced_prime hn hS hF he hmiss
  have hlarge (z : ℕ) (hz : z ∈ S) : 25000 ≤ z := by
    rcases hge z hz with h | h
    · rw [h]
      decide
    · exact (by decide : 25000 ≤ 40422).trans h
  have hseed : 65537 ∣ 2 ^ padicValNat 2 n + 1 :=
    lift_odd_dvd (d := 16) hm (by decide)
  have hpr := ((hS _).mp hF).1
  have hforce (q : ℕ) (hq : q.Prime) (hq3 : q % 3 = 2) (hd : q ∣ 2 ^ padicValNat 2 n + 1) :
      q ∈ S.erase 14379237889 := by
    refine Finset.mem_erase.mpr ⟨?_, Erdos1052Factor.two_component_mod3_repeated hn h5 hS hlarge hm q hq hq3 hd⟩
    rintro rfl
    norm_num at hq3
  have hcount := Erdos1052Factor.general_layer_count hm hpr (by decide : Odd 65537)
    (by decide) hseed hforce (fun _ _ => erdos1052_fresh_layer_general)
  have hcap := card_cap hF hadm hthin
  have herase := Finset.card_erase_add_one hpS
  have count_bound {x k s : ℕ} (hx : x < k) (hk : k + 1 = s) (hs : s ≤ 121) : x ≤ 119 := by
    clear * - hx hk hs
    omega
  have hbound := count_bound hcount herase hcap
  have htwo : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 80).trans h80)
  have hbal := valuation_balance hn htwo hS hm
  have hsmall := hA n hn hns S hS hadm hthin h4 h3 h5 h7 h19 hsup h16 h64 h31 h223 h607 h3967 h80 hY hge
    h8191 h7933 h16381 h19423 hall hsimple hfour hm hF hma he hde hpS hp16 hbound
  have hbig := hB n hn hns S hS hadm hthin h4 h3 h5 h7 h19 hsup h16 h64 h31 h223 h607 h3967 h80 hY hge
    h8191 h7933 h16381 h19423 hall hsimple hfour hm hF hma he hde hpS hp16 hbound
  have halves {e v x y : ℕ} (hs : e = 1 + v + x + y) :
      e ≤ 1 + v + 2 * x ∨ e ≤ 1 + v + 2 * y := by
    clear * - hs
    omega
  rcases halves hbal with h | h
  · exact (hsmall h).trans (le_max_left _ _)
  · exact (hbig h).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
