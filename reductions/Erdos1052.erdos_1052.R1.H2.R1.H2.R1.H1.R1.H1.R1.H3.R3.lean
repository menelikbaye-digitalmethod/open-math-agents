import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3
-- Credit: @RubberDuckDebug316
-- uses note #196651
-- uses note #188789
/-!
# Odd suppliers in the thick 223, 991, 1783 family

Write a for the exponent of 2 in n and S for the repeated odd primes. If
2048 divides a, some q in S below 280000 does not divide 2^a+1. For a fixed
a at most one direct prime can occur below that threshold. Its minimum is
114689. The other 19 possible terms are too small in aggregate for the thick
product. This excludes a family of candidate exponent classes from the
purely direct case.

H1 retains the purely direct case at lower 2-adic order. H2 has an odd
prime-power component supplying at least two copies of a bounded q. In H3
every component supplies at most one, and exactly v_q(n) distinct odd prime
components other than q must supply it. Each question fixes a single bounded
prime, and a finite maximum combines their bounds.

@Mapika's PR 38938 and its note #188789 supplied the cardinality and small
member estimates used here, building on the project's UnitaryThickKernel
calculation. The order argument extends @adammcarter's PR 8848 and the
compiled three-prime calculation in note #196651. The unitary product formula
is the accepted R1 result.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3

private theorem neg_of_root {q a : ℕ} (h : q ∣ 2^a + 1) : (2:ZMod q)^a = -1 := by
  have hv := (ZMod.natCast_eq_zero_iff (2^a+1) q).mpr h
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at hv
  exact eq_neg_of_add_eq_zero_left hv

private theorem neg_one_different {q : ℕ} (h : 2 < q) : (-1:ZMod q) ≠ 1 := by
  intro hx
  have h2 : (2:ZMod q) = 0 := by linear_combination -hx
  have hcast : ((2:ℕ):ZMod q) = 0 := by simpa using h2
  have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 q).mp hcast)
  omega

private theorem pminus_one {q t : ℕ} (hq : q.Prime) (hgt : 2 < q)
    (hr : (2:ZMod q)^(2048*t) = -1) : 4096 ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hx : ((2:ZMod q)^t)^2048 = -1 := by rwa [←pow_mul, Nat.mul_comm t]
  have ho : orderOf ((2:ZMod q)^t) = 2^(11+1) := orderOf_eq_prime_pow (p:=2) (n:=11)
    (by rw [show (2:ℕ)^11 = 2048 by decide,hx];exact neg_one_different hgt)
    (by rw [show (2:ℕ)^(11+1) = 2048*2 by decide,pow_mul,hx];norm_num)
  have hn : (2:ZMod q) ≠ 0 := by
    intro he
    have hcast : ((2:ℕ):ZMod q) = 0 := by simpa using he
    have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 q).mp hcast)
    omega
  simpa only [ho, show (2:ℕ)^(11+1)=4096 by decide] using ZMod.orderOf_dvd_card_sub_one (pow_ne_zero t hn)

private theorem odd_refutes {q b t s : ℕ} (hq : 2 < q) (hs : Odd s)
    (hperiod : (b : ZMod q)^s = 1) (hroot : (b : ZMod q)^t = -1) : False := by
  have hneg : ((b:ZMod q)^t)^s = -1 := by rw [hroot,hs.neg_one_pow]
  rw [←pow_mul, mul_comm t s, pow_mul,hperiod,one_pow] at hneg
  exact neg_one_different hq hneg.symm

private theorem unique_residue {q b t o r : ℕ} (ho : 0 < o)
    (hperiod : (b:ZMod q)^o = 1) (hroot : (b:ZMod q)^t = -1)
    (unique : ∀ i : Fin o, (b:ZMod q)^i.val = -1 → i.val = r) : t % o = r := by
  have hred : (b:ZMod q)^(t%o) = (b:ZMod q)^t := by
    calc
      _ = (b:ZMod q)^(t%o) * ((b:ZMod q)^o)^(t/o) := by rw [hperiod,one_pow,mul_one]
      _ = _ := by rw [←pow_mul, ←pow_add, Nat.mod_add_div]
  exact unique ⟨t%o, Nat.mod_lt _ ho⟩ (hred.trans hroot)


private theorem candidate_prime {q : ℕ} (hq : q.Prime) (hbig : 2 < q) (hbound : q < 280000)
    (hmod : 4096 ∣ q-1) : q = 12289 ∨ q = 40961 ∨ q = 61441 ∨ q = 65537 ∨ q = 86017 ∨ q = 114689 ∨ q = 147457 ∨ q = 151553 ∨ q = 163841 ∨ q = 176129 ∨ q = 184321 ∨ q = 188417 ∨ q = 249857 ∨ q = 270337 := by
  obtain ⟨k,hk⟩ := hmod
  have hkle : k ≤ 68 := by omega
  have heq : q = 4096*k + 1 := by omega
  subst q
  interval_cases k <;> first | decide | exact (by norm_num at hq)

theorem direct_classification {q a : ℕ} (hq : q.Prime) (hbig : 2 < q) (hbound : q < 280000)
    (hm : 2048 ∣ a) (hd : q ∣ 2^a+1) :
    (q = 114689 ∧ a % 8192 = 4096) ∨
    (q = 163841 ∧ a % 81920 = 40960) ∨
    (q = 188417 ∧ a % 94208 = 47104) := by
  obtain ⟨t,ht⟩ := hm
  have hroot := neg_of_root hd
  rw [ht] at hroot
  rcases candidate_prime hq hbig hbound (pminus_one hq hbig hroot) with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    have hbase : (2:ZMod 12289)^2048 = 6048 := by
      rw [show (2048:ℕ) = 32*64 by decide, pow_mul,
        show (2:ZMod 12289)^32=10952 by reduce_mod_char]
      reduce_mod_char
    rw [pow_mul,hbase] at hroot
    exact (odd_refutes (q:=12289) (b:=6048) (s:=3) (by decide) (by decide)
      (by reduce_mod_char) hroot).elim
  · subst q
    have hbase : (2:ZMod 40961)^2048 = 5114 := by
      rw [show (2048:ℕ) = 32*64 by decide, pow_mul,
        show (2:ZMod 40961)^32=1641 by reduce_mod_char]
      reduce_mod_char
    rw [pow_mul,hbase] at hroot
    exact (odd_refutes (q:=40961) (b:=5114) (s:=5) (by decide) (by decide)
      (by reduce_mod_char) hroot).elim
  · subst q
    have hbase : (2:ZMod 61441)^2048 = 49200 := by
      rw [show (2048:ℕ) = 32*64 by decide, pow_mul,
        show (2:ZMod 61441)^32=57073 by reduce_mod_char]
      reduce_mod_char
    rw [pow_mul,hbase] at hroot
    exact (odd_refutes (q:=61441) (b:=49200) (s:=5) (by decide) (by decide)
      (by reduce_mod_char) hroot).elim
  · subst q
    have hbase : (2:ZMod 65537)^2048 = 1 := by
      rw [show (2048:ℕ) = 32*64 by decide, pow_mul,
        show (2:ZMod 65537)^32=1 by reduce_mod_char]
      reduce_mod_char
    rw [pow_mul,hbase] at hroot
    exact (odd_refutes (q:=65537) (b:=1) (s:=1) (by decide) (by decide)
      (by reduce_mod_char) hroot).elim
  · subst q
    have hbase : (2:ZMod 86017)^2048 = 51331 := by
      rw [show (2048:ℕ) = 32*64 by decide, pow_mul,
        show (2:ZMod 86017)^32=52469 by reduce_mod_char]
      reduce_mod_char
    rw [pow_mul,hbase] at hroot
    exact (odd_refutes (q:=86017) (b:=51331) (s:=21) (by decide) (by decide)
      (by reduce_mod_char) hroot).elim
  · subst q
    have hbase : (2:ZMod 114689)^2048 = 56022 := by
      rw [show (2048:ℕ) = 32*64 by decide, pow_mul,
        show (2:ZMod 114689)^32=93624 by reduce_mod_char]
      reduce_mod_char
    rw [pow_mul,hbase] at hroot
    have hres := unique_residue (q:=114689) (b:=56022) (o:=4) (r:=2)
      (by decide) (by reduce_mod_char) hroot (by decide)
    exact Or.inl ⟨rfl, by omega⟩
  · subst q
    have hbase : (2:ZMod 147457)^2048 = 3260 := by
      rw [show (2048:ℕ) = 32*64 by decide, pow_mul,
        show (2:ZMod 147457)^32=134714 by reduce_mod_char]
      reduce_mod_char
    rw [pow_mul,hbase] at hroot
    exact (odd_refutes (q:=147457) (b:=3260) (s:=9) (by decide) (by decide)
      (by reduce_mod_char) hroot).elim
  · subst q
    have hbase : (2:ZMod 151553)^2048 = 12381 := by
      rw [show (2048:ℕ) = 32*64 by decide, pow_mul,
        show (2:ZMod 151553)^32=106829 by reduce_mod_char]
      reduce_mod_char
    rw [pow_mul,hbase] at hroot
    exact (odd_refutes (q:=151553) (b:=12381) (s:=37) (by decide) (by decide)
      (by reduce_mod_char) hroot).elim
  · subst q
    have hbase : (2:ZMod 163841)^2048 = 104823 := by
      rw [show (2048:ℕ) = 32*64 by decide, pow_mul,
        show (2:ZMod 163841)^32=39322 by reduce_mod_char]
      reduce_mod_char
    rw [pow_mul,hbase] at hroot
    have hres := unique_residue (q:=163841) (b:=104823) (o:=40) (r:=20)
      (by decide) (by reduce_mod_char) hroot (by decide)
    exact Or.inr (Or.inl ⟨rfl, by omega⟩)
  · subst q
    have hbase : (2:ZMod 176129)^2048 = 96147 := by
      rw [show (2048:ℕ) = 32*64 by decide, pow_mul,
        show (2:ZMod 176129)^32=61631 by reduce_mod_char]
      reduce_mod_char
    rw [pow_mul,hbase] at hroot
    exact (odd_refutes (q:=176129) (b:=96147) (s:=43) (by decide) (by decide)
      (by reduce_mod_char) hroot).elim
  · subst q
    have hbase : (2:ZMod 184321)^2048 = 36123 := by
      rw [show (2048:ℕ) = 32*64 by decide, pow_mul,
        show (2:ZMod 184321)^32=103675 by reduce_mod_char]
      reduce_mod_char
    rw [pow_mul,hbase] at hroot
    exact (odd_refutes (q:=184321) (b:=36123) (s:=45) (by decide) (by decide)
      (by reduce_mod_char) hroot).elim
  · subst q
    have hbase : (2:ZMod 188417)^2048 = 101898 := by
      rw [show (2048:ℕ) = 32*64 by decide, pow_mul,
        show (2:ZMod 188417)^32=1781 by reduce_mod_char]
      reduce_mod_char
    rw [pow_mul,hbase] at hroot
    have hres := unique_residue (q:=188417) (b:=101898) (o:=46) (r:=23)
      (by decide) (by reduce_mod_char) hroot (by decide)
    exact Or.inr (Or.inr ⟨rfl, by omega⟩)
  · subst q
    have hbase : (2:ZMod 249857)^2048 = 184471 := by
      rw [show (2048:ℕ) = 32*64 by decide, pow_mul,
        show (2:ZMod 249857)^32=175323 by reduce_mod_char]
      reduce_mod_char
    rw [pow_mul,hbase] at hroot
    exact (odd_refutes (q:=249857) (b:=184471) (s:=61) (by decide) (by decide)
      (by reduce_mod_char) hroot).elim
  · subst q
    have hbase : (2:ZMod 270337)^2048 = 45429 := by
      rw [show (2048:ℕ) = 32*64 by decide, pow_mul,
        show (2:ZMod 270337)^32=123377 by reduce_mod_char]
      reduce_mod_char
    rw [pow_mul,hbase] at hroot
    exact (odd_refutes (q:=270337) (b:=45429) (s:=33) (by decide) (by decide)
      (by reduce_mod_char) hroot).elim

private theorem product_bounds (s : Finset ℕ) (t : ℕ → ℚ)
    (ht : ∀ i, 0 ≤ t i) :
    1 + ∑ i ∈ s, t i ≤ ∏ i ∈ s, (1 + t i) ∧
    (∏ i ∈ s, (1 + t i)) - 1 ≤ (∏ i ∈ s, (1 + t i)) * ∑ i ∈ s, t i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hs : 0 ≤ ∑ i ∈ s, t i := Finset.sum_nonneg fun i _ => ht i
    have hp : 1 ≤ ∏ i ∈ s, (1 + t i) := by linarith [ih.1]
    have h₁ := mul_nonneg (ht a) (sub_nonneg.mpr hp)
    have h₂ := mul_nonneg (mul_nonneg (ht a) (by linarith : 0 ≤ ∏ i ∈ s, (1 + t i)))
      (add_nonneg (ht a) hs)
    constructor <;> nlinarith [ih.1, ih.2]

theorem card_le_twenty (S : Finset ℕ)
    (hadm : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) : S.card ≤ 20 := by
  by_contra! hc
  have hcard : (21 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hc
  have hsmall := (product_bounds S (fun z => 24 / (z : ℚ)) (by intros; positivity)).1
  have hlarge := (product_bounds S (fun z => 5 / (z : ℚ)) (by intros; positivity)).2
  have hcompare : ∏ z ∈ S, (1 + 24 / (z : ℚ)) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    apply Finset.prod_le_prod (fun z _ => by positivity)
    intro z hz
    have hz' : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hadm z hz
    have hpos : 0 < (z : ℚ) := by linarith
    have hd : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
    apply (le_div_iff₀ hd).mpr
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hcard) hpos.le]
  have hsum : (∑ z ∈ S, 24 / (z : ℚ)) = (24 / 5) * ∑ z ∈ S, 5 / (z : ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [hsum] at hsmall
  have hb : (∑ z ∈ S, 5 / (z : ℚ)) ≤ 5 / 12582 := by
    linarith [hsmall.trans (hcompare.trans hupper)]
  have hp : 0 ≤ ∏ z ∈ S, (1 + 5 / (z : ℚ)) := by linarith
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hb)]

theorem small_kernel_member (S : Finset ℕ) (hc : S.card ≤ 20)
    (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    ∃ r ∈ S, r < 250100 := by
  by_contra! hn
  have hc' : (S.card : ℚ) ≤ 20 := by exact_mod_cast hc
  have hs : (∑ z ∈ S, 5 / (z : ℚ)) ≤ 1 / 2501 := calc
    _ ≤ ∑ _z ∈ S, (5 / 250100 : ℚ) := by
      apply Finset.sum_le_sum
      intro z hz
      have hz' : (250100 : ℚ) ≤ z := by exact_mod_cast hn z hz
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hz'
    _ ≤ _ := by rw [Finset.sum_const, nsmul_eq_mul]; linarith
  have hlarge := (product_bounds S (fun z => 5 / (z : ℚ)) (by intros; positivity)).2
  have hpos : 0 ≤ ∏ z ∈ S, (1 + 5 / (z : ℚ)) := by linarith
  nlinarith [mul_nonneg hpos (sub_nonneg.mpr hs)]


private theorem sole_possible {a q r : ℕ} (hm : 2048 ∣ a)
    (hq : q.Prime) (hq2 : 2 < q) (hqb : q < 280000) (hdq : q ∣ 2^a+1)
    (hr : r.Prime) (hr2 : 2 < r) (hrb : r < 280000) (hdr : r ∣ 2^a+1) : r = q := by
  rcases direct_classification hq hq2 hqb hm hdq with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ <;>
    rcases direct_classification hr hr2 hrb hm hdr with ⟨rfl,h'⟩ | ⟨rfl,h'⟩ | ⟨rfl,h'⟩ <;> omega

theorem bounded_nondirect {a : ℕ} (S : Finset ℕ) (hm : 2048 ∣ a)
    (hp : ∀ q ∈ S, q.Prime ∧ 2 < q) (hc : S.card ≤ 20)
    (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    ∃ q ∈ S, q < 280000 ∧ ¬ q ∣ 2^a+1 := by
  classical
  by_contra! hdir
  obtain ⟨q,hqS,hqsmall⟩ := small_kernel_member S hc hthick
  have hqbound : q < 280000 := by omega
  have hdq := hdir q hqS hqbound
  have hqmin : 114689 ≤ q := by
    rcases direct_classification (hp q hqS).1 (hp q hqS).2 hqbound hm hdq with
      ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have hlarge : ∀ z ∈ S.erase q, 280000 ≤ z := by
    intro z hz
    by_contra! hsmall
    have hzm := Finset.mem_of_mem_erase hz
    exact Finset.ne_of_mem_erase hz (sole_possible hm (hp q hqS).1 (hp q hqS).2 hqbound hdq
      (hp z hzm).1 (hp z hzm).2 hsmall (hdir z hzm hsmall))
  have hsum : (∑ z ∈ S, 5/(z:ℚ)) ≤ 1/2501 := calc
    _ = 5/(q:ℚ) + ∑ z ∈ S.erase q, 5/(z:ℚ) := (Finset.add_sum_erase _ _ hqS).symm
    _ ≤ 5/114689 + ∑ _z ∈ S.erase q, (5/280000:ℚ) := by
      apply add_le_add
      · exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hqmin)
      · apply Finset.sum_le_sum
        intro z hz
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hlarge z hz)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have hcn : (S.erase q).card ≤ 19 := by rw [Finset.card_erase_of_mem hqS]; omega
      have hcq : ((S.erase q).card : ℚ) ≤ 19 := by exact_mod_cast hcn
      linarith
  have hy := (product_bounds S (fun z => 5/(z:ℚ)) (by intros; positivity)).2
  have hpos : 0 ≤ ∏ z ∈ S, (1+5/(z:ℚ)) := by linarith
  nlinarith [mul_nonneg hpos (sub_nonneg.mpr hsum)]


private theorem val_prod {r : ℕ} [Fact r.Prime] (P : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p, 0 < f p) :
    padicValNat r (∏ p ∈ P, f p) = ∑ p ∈ P, padicValNat r (f p) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert x P hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx,
      padicValNat.mul (hf x).ne' (Finset.prod_pos (fun p _ => hf p)).ne', ih]

private theorem val_balance {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime)
    (hodd : 2 < r) :
    n.factorization r = ∑ p ∈ n.primeFactors, padicValNat r (p^(n.factorization p)+1) := by
  let : Fact r.Prime := ⟨hr⟩
  have hn2 : ¬r ∣ 2 := fun h => Nat.not_le_of_lt hodd (Nat.le_of_dvd (by decide) h)
  calc
    n.factorization r = padicValNat r (2*n) := by
      rw [Nat.factorization_def n hr,padicValNat.mul (by decide) hn.2.ne',
        padicValNat.eq_zero_of_not_dvd hn2,zero_add]
    _ = padicValNat r (∏ p ∈ n.primeFactors, (1+p^(n.factorization p))) := by
      rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    _ = _ := by
      rw [val_prod n.primeFactors (fun p => 1+p^(n.factorization p)) (fun p => by positivity)]
      simp only [Nat.add_comm 1]

theorem count_odd_suppliers {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime)
    (hodd : 2 < r) (hno : ¬ r ∣ 2^(padicValNat 2 n)+1)
    (hsolo : ∀ p ∈ n.primeFactors, ¬r^2 ∣ p^(n.factorization p)+1) :
    n.factorization r =
      (((n.primeFactors.erase 2).erase r).filter (fun p => r ∣ p^(n.factorization p)+1)).card := by
  classical
  let : Fact r.Prime := ⟨hr⟩
  have hsingle : ∀ p ∈ n.primeFactors, padicValNat r (p^(n.factorization p)+1) =
      if r ∣ p^(n.factorization p)+1 then 1 else 0 := by
    intro p hp
    split_ifs with h
    · have h0 : p^(n.factorization p)+1 ≠ 0 := by positivity
      have hl := (padicValNat_dvd_iff_le (p:=r) (n:=1) h0).mp (by simpa using h)
      have hnl : ¬2 ≤ padicValNat r (p^(n.factorization p)+1) :=
        fun hh => hsolo p hp ((padicValNat_dvd_iff_le h0).mpr hh)
      omega
    · exact padicValNat.eq_zero_of_not_dvd h
  have hset : n.primeFactors.filter (fun p => r ∣ p^(n.factorization p)+1) =
      ((n.primeFactors.erase 2).erase r).filter (fun p => r ∣ p^(n.factorization p)+1) := by
    apply Finset.Subset.antisymm
    · intro p hp
      obtain ⟨hpm,hd⟩ := Finset.mem_filter.mp hp
      have hp2 : p ≠ 2 := by
        rintro rfl
        rw [Nat.factorization_def n Nat.prime_two] at hd
        exact hno hd
      have hpr : p ≠ r := by
        rintro rfl
        have he := hr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpm)
        exact hr.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p he.ne')).mp hd)
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hpr,Finset.mem_erase.mpr ⟨hp2,hpm⟩⟩,hd⟩
    · intro p hp
      obtain ⟨hpm,hd⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpm),hd⟩
  calc
    n.factorization r = _ := val_balance hn hr hodd
    _ = ∑ p ∈ n.primeFactors, if r ∣ p^(n.factorization p)+1 then 1 else 0 :=
      Finset.sum_congr rfl hsingle
    _ = _ := by rw [← hset]; simp


private theorem square_parent_other {n r p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hp : p ∈ n.primeFactors) (hno : ¬r ∣ 2^(padicValNat 2 n)+1)
    (hsq : r^2 ∣ p^(n.factorization p)+1) : p ≠ 2 ∧ p ≠ r := by
  have hd := (dvd_pow_self r (by decide : 2 ≠ 0)).trans hsq
  constructor
  · rintro rfl
    rw [Nat.factorization_def n Nat.prime_two] at hd
    exact hno hd
  · rintro rfl
    have he := hr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    exact hr.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p he.ne')).mp hd)


private theorem common_bound {m : ℕ} (f g h : Fin m → ℕ) :
    ∃ A : ℕ, ∀ i, f i ≤ A ∧ g i ≤ A ∧ h i ≤ A := by
  let b (i : Fin m) := max (f i) (max (g i) (h i))
  refine ⟨Finset.univ.sup b, ?_⟩
  intro i
  have hi : b i ≤ Finset.univ.sup b := Finset.le_sup (f := b) (Finset.mem_univ i)
  exact ⟨(le_max_left _ _).trans hi,
    (le_max_left _ _).trans ((le_max_right _ _).trans hi),
    (le_max_right _ _).trans ((le_max_right _ _).trans hi)⟩

def H1 : Prop :=
  ∀ r : Fin 280000, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r.val ∈ S →
    r.val < 250100 → (∀ q ∈ S, q < 280000 → q ∣ 2^(padicValNat 2 n)+1) →
    (¬2048 ∣ padicValNat 2 n) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ r : Fin 280000, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r.val ∈ S →
    (¬r.val ∣ 2^(padicValNat 2 n)+1) →
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r.val ∧ r.val^2 ∣ p^(n.factorization p)+1) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∀ r : Fin 280000, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r.val ∈ S →
    (¬r.val ∣ 2^(padicValNat 2 n)+1) →
    (∀ p ∈ n.primeFactors, ¬r.val^2 ∣ p^(n.factorization p)+1) →
    n.factorization r.val =
      (((n.primeFactors.erase 2).erase r.val).filter (fun p => r.val ∣ p^(n.factorization p)+1)).card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  classical
  intro h₁ h₂ h₃
  obtain ⟨A,hA⟩ := common_bound (fun r => (h₁ r).choose) (fun r => (h₂ r).choose)
    (fun r => (h₃ r).choose)
  refine ⟨A, ?_⟩
  intro n hn hs S hS hadm hu h4 h3 h5 h7 h19 hN h16 h64 h31 hq h223 h991 h1783 h48 ht
  have hc := card_le_twenty S (fun z hz => (hadm z hz).2) hu ht
  have hp : ∀ q ∈ S, q.Prime ∧ 2 < q := fun q hqS =>
    ⟨((hS q).mp hqS).1, lt_of_lt_of_le (by decide : 2 < 128) (hadm q hqS).1⟩
  by_cases hall : ∀ r ∈ S, r < 280000 → r ∣ 2^(padicValNat 2 n)+1
  · obtain ⟨r,hr,hrb⟩ := small_kernel_member S hc ht
    let i : Fin 280000 := ⟨r, lt_trans hrb (by decide : 250100 < 280000)⟩
    have hn2048 : ¬2048 ∣ padicValNat 2 n := by
      intro hd
      obtain ⟨q,hqS,hqb,hno⟩ := bounded_nondirect S hd hp hc ht
      exact hno (hall q hqS hqb)
    have h := (h₁ i).choose_spec n hn hs S hS hadm hu h4 h3 h5 h7 h19 hN h16 h64 h31 hq
      h223 h991 h1783 h48 ht hc hr hrb hall hn2048
    exact h.trans (hA i).1
  · push Not at hall
    obtain ⟨r,hr,hrb,hno⟩ := hall
    let i : Fin 280000 := ⟨r,hrb⟩
    by_cases hsquare : ∃ p ∈ n.primeFactors, r^2 ∣ p^(n.factorization p)+1
    · obtain ⟨p,hpm,hd⟩ := hsquare
      have hne := square_parent_other hn (hp r hr).1 hpm hno hd
      have h := (h₂ i).choose_spec n hn hs S hS hadm hu h4 h3 h5 h7 h19 hN h16 h64 h31 hq
        h223 h991 h1783 h48 ht hc hr hno ⟨p,hpm,hne.1,hne.2,hd⟩
      exact h.trans (hA i).2.1
    · push Not at hsquare
      have hcount := count_odd_suppliers hn (hp r hr).1 (hp r hr).2 hno hsquare
      have h := (h₃ i).choose_spec n hn hs S hS hadm hu h4 h3 h5 h7 h19 hN h16 h64 h31 hq
        h223 h991 h1783 h48 ht hc hr hno hsquare hcount
      exact h.trans (hA i).2.2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3
