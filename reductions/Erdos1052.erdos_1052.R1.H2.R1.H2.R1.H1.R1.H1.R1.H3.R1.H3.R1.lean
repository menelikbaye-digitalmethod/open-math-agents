import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

/-!
# Local exponent bounds at the least repeated odd prime

The two product inequalities put the least repeated odd prime z in [2622,250100)
and bound the number of repeated odd primes by 20. Write e for its exponent.
Each odd prime below 1899 dividing z^e+1 occurs simply and belongs to
{19,991,1783}. The other allowed odd primes have already been supplied by
5+1, 19+1, 223+1, 991+1, and 1783+1. Since all three surviving primes are
3 modulo 4, none can divide z^e+1 when e is even.

For odd e, descent through the odd prime divisors of successive p+1 leaves
six possible bases. Every prime below z in the descent is simple. Its odd
successor part is squarefree, and the finite tables close the induction. If e is an odd multiple of 2^b for 1 ≤ b ≤ 7,
test z^(2^b)+1 instead. Below z only 16381 and 37657 can divide an even-exponent numerator.
Neither survives at 256 dividing e. These tests concern only the fixed base and dyadic
class, independently of n. The remaining case has 256 dividing e.
The bounds in the three subproblems may depend on the fixed base and class.
Taking a maximum over the finite ranges gives the original uniform bound.
-/

-- Credit: @Pixelstorm44
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (prod_one_add_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11 (adm_hY5 ge_2622)

private theorem locate {S : Finset ℕ}
    (hS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-S.card)) ≤ 2101/2097)
    (hth : 2501/2500 < ∏ z ∈ S, (1+5/(z : ℚ))) (hk : 2 ≤ S.card) :
    (∀ z ∈ S, 2622 ≤ z) ∧ S.card ≤ 20 ∧ ∃ z ∈ S, z < 250100 := by
  have hc : S.card ≤ 20 := by
    by_contra! h
    have hkq : (21 : ℚ) ≤ S.card := by exact_mod_cast h
    have large : ∏ z ∈ S, (1 + 24 / (z : ℚ)) ≤ 2101/2097 := by
      refine (Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => ?_)).trans hadm
      have hden : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hS z hz).2.2
      have hzq : 0 < (z : ℚ) := by linarith
      rw [le_div_iff₀ (by linarith)]
      field_simp
      nlinarith [mul_nonneg (show 0 ≤ (S.card : ℚ) - 21 by linarith) hzq.le,
        (show 0 ≤ (S.card : ℚ) by positivity)]
    have h := prod_one_add_mul_le S (fun z : ℕ => 24 / (z : ℚ)) (5/24)
      (by norm_num) (by norm_num) (fun z _ => by positivity)
    have eqn (z : ℕ) : (5/24 : ℚ)*(24/(z : ℚ)) = 5/z := by ring
    simp only [eqn] at h
    linarith
  refine ⟨ge_2622 (fun z hz => (hS z hz).1.ne_zero) (adm_hY5 hS hk hadm), hc, ?_⟩
  by_contra! hall
  have hle : ∏ z ∈ S, (1+5/(z : ℚ)) ≤ (1+5/250100 : ℚ)^S.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => by positivity) (fun z hz => add_le_add_right ?_ _)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hall z hz)
  have hpow : (1+5/250100 : ℚ)^S.card ≤ (1+5/250100 : ℚ)^20 :=
    pow_le_pow_right₀ (by norm_num) hc
  exact (not_lt_of_ge ((hle.trans hpow).trans (by norm_num))) hth

-- A repeated prime and a different simple component cannot both supply q
-- if q occurs only once in n.
private theorem collision {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hne : z ≠ p)
    (he : n.factorization p = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : ¬ q^2 ∣ n) (hqp : q ∣ p+1) : ¬ q ∣ z^n.factorization z+1 := by
  intro hd
  have sub : ({z,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hp
  have hprod := Finset.prod_dvd_prod_of_subset ({z,p} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne, he, pow_one, prod_eq_two_mul hn] at hprod
  have hdiv : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hd : q ∣ 1+z^n.factorization z)
      (by simpa [Nat.add_comm] using hqp : q ∣ 1+p)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)

set_option maxHeartbeats 800000 in
private theorem local_sieve {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (zmem : z ∈ n.primeFactors) (zlo : 1899 ≤ z)
    (hbig : ∀ t ∈ S, 2622 ≤ t)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) :
    ∀ q : ℕ, q.Prime → q ≠ 2 → q < 1899 → q ∣ z^n.factorization z+1 →
      (q = 19 ∨ q = 991 ∨ q = 1783) ∧ ¬ q^2 ∣ z^n.factorization z+1 := by
  have nz := hn.2.ne'
  have small {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hlt : q < 2622) : ¬ q^2 ∣ n :=
    fun hd => Nat.not_le_of_gt hlt (hbig q ((hS q).mpr ⟨hq,h2,hd⟩))
  have clashes {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 1899) (hpdiv : p ∣ n)
      (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 2622) (hsuc : q ∣ p+1) :
      ¬ q ∣ z^n.factorization z+1 := by
    have he := hp.factorization_pos_of_dvd nz hpdiv
    have hne := small hp hp2 (hlt.trans (by decide : 1899 < 2622))
    rw [hp.pow_dvd_iff_le_factorization nz] at hne
    exact collision hn zmem (Nat.mem_primeFactors.mpr ⟨hp,hpdiv,nz⟩)
      (by exact ne_of_gt (hlt.trans_le zlo)) (by clear * - he hne; omega) hq hq2 (small hq hq2 hqlt) hsuc
  have component : z^n.factorization z+1 ∣ 2*n := by
    rw [← prod_eq_two_mul hn, Nat.add_comm (z^n.factorization z) 1]
    exact Finset.dvd_prod_of_mem _ zmem
  intro q hq hq2 hlt hd
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  have hqn := hcop.dvd_of_dvd_mul_left (hd.trans component)
  refine ⟨?_, fun h => small hq hq2 (by omega) ((hcop.pow_left 2).dvd_of_dvd_mul_left (h.trans component))⟩
  rcases hs q hq hqn hlt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · contradiction
  · exact (clashes (by norm_num) (by decide) (by decide) h5 hq hq2 (by decide) (by decide) hd).elim
  · exact (clashes (by norm_num) (by decide) (by decide) h19 hq hq2 (by decide) (by decide) hd).elim
  · exact (clashes (by norm_num) (by decide) (by decide) h223 hq hq2 (by decide) (by decide) hd).elim
  · simp
  · exact (clashes (by norm_num) (by decide) (by decide) h991 hq hq2 (by decide) (by decide) hd).elim
  · exact (clashes (by norm_num) (by decide) (by decide) h1783 hq hq2 (by decide) (by decide) hd).elim
  · simp
  · simp

private theorem even_sieve {z e : ℕ} (he : Even e)
    (hs : ∀ q : ℕ, q.Prime → q ≠ 2 → q < 1899 → q ∣ z^e+1 →
      (q = 19 ∨ q = 991 ∨ q = 1783) ∧ ¬ q^2 ∣ z^e+1) :
    ∀ q : ℕ, q.Prime → q ≠ 2 → q < 1899 → ¬ q ∣ z^e+1 := by
  intro q hq h2 hlt hd
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k,hk⟩ := he
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hzero
  have heq : ((z : ZMod q)^k)^2 = -1 := by
    rw [← pow_mul, show k*2 = e by omega]
    exact eq_neg_of_add_eq_zero_left hzero
  have hmod := ZMod.mod_four_ne_three_of_sq_eq_neg_one heq
  rcases (hs q hq h2 hlt hd).1 with rfl | rfl | rfl <;> exact hmod (by decide)

-- At 256 | e the small-prime sieve ends: every odd numerator prime is
-- 1 modulo 512, whose first prime representative is 7681.
private theorem high_sieve {z e q : ℕ} (he : 256 ∣ e) (hq : q.Prime) (h2 : q ≠ 2)
    (hd : q ∣ z^e+1) : 7681 ≤ q ∧ 512 ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨u,rfl⟩ := he
  let x := (z : ZMod q)^u
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hzero
  have hneg : x^256 = -1 := by
    dsimp only [x]
    rw [← pow_mul, Nat.mul_comm]
    exact eq_neg_of_add_eq_zero_left hzero
  have hqgt : 2 < q := lt_of_le_of_ne hq.two_le (Ne.symm h2)
  have hord : orderOf x = 2^(8+1) := orderOf_eq_prime_pow (p := 2) (n := 8)
    (by change x^256 ≠ 1; rw [hneg]; exact
          OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.Erdos1052C17.neg_one_ne_one hqgt)
    (by rw [show (2 : ℕ)^(8+1) = 256*2 by decide,pow_mul,hneg]; norm_num)
  have hx : x ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide)] at hneg
    exact one_ne_zero (neg_eq_zero.mp hneg.symm)
  have hdiv := ZMod.orderOf_dvd_card_sub_one hx
  rw [hord] at hdiv
  change 512 ∣ q-1 at hdiv
  refine ⟨?_,hdiv⟩
  by_contra! hlt
  obtain ⟨j,hj⟩ := hdiv
  have hqj : q = 512*j+1 := by omega
  have hjlt : j ≤ 14 := by omega
  subst q
  interval_cases j <;> norm_num at hq


-- Finite arithmetic tables for odd successor chains. The first enumerates
-- squarefree odd parts, the second tests the resulting primes.
set_option maxRecDepth 16000 in
private theorem odd_parts : ∀ t ∈ ({19,991,1783,7927,8191,16381,37657,131071,228223} : Finset ℕ).powerset,
    (∏ q ∈ t, q) ≤ 250100 → (∏ q ∈ t, q) ∈ ({1,19,991,1783,7927,8191,16381,18829,33877,37657,131071,150613,155629,228223} : Finset ℕ) := by decide

set_option maxRecDepth 16000 in
private theorem next_primes : ∀ v ∈ ({1,19,991,1783,7927,8191,16381,18829,33877,37657,131071,150613,155629,228223} : Finset ℕ), ∀ j ∈ Finset.range 18,
    let p := 2^j*v-1
    1899 ≤ p → p < 250100 → p ∈ ({7927,8191,16381,37657,131071,228223} : Finset ℕ) ∨ ∃ d ∈ ({2,3,5,7,11,13,17,19,23,71,83,167,181,317} : Finset ℕ), 1 < d ∧ d < p ∧ d ∣ p := by decide

private theorem closed_step {p : ℕ} (hp : p.Prime) (hlo : 1899 ≤ p) (hhi : p < 250100)
    (hodd : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ ({19,991,1783,7927,8191,16381,37657,131071,228223} : Finset ℕ) ∧ ¬ q^2 ∣ p+1) :
    p ∈ ({7927,8191,16381,37657,131071,228223} : Finset ℕ) := by
  obtain ⟨j,v,hv,hj⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero p)
  change p+1 = 2^j*v at hj
  have vdiv : v ∣ p+1 := by rw [hj]; exact dvd_mul_left .. 
  have sub : v.primeFactors ⊆ ({19,991,1783,7927,8191,16381,37657,131071,228223} : Finset ℕ) := by
    intro q hq
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
    have q2 : q ≠ 2 := fun he => hv.not_two_dvd_nat (he ▸ qd)
    exact (hodd q qp q2 (qd.trans vdiv)).1
  have sq : Squarefree v := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro q qp qsq
    have qd := (dvd_mul_right q q).trans qsq
    have q2 : q ≠ 2 := fun he => hv.not_two_dvd_nat (he ▸ qd)
    exact (hodd q qp q2 (qd.trans vdiv)).2 (by simpa [pow_two] using qsq.trans vdiv))
  have prod_eq := Nat.prod_primeFactors_of_squarefree sq
  have hvl : v ≤ 250100 := (Nat.le_of_dvd (Nat.succ_pos p) vdiv).trans hhi
  have vin := odd_parts _ (Finset.mem_powerset.mpr sub)
  rw [prod_eq] at vin
  have jlt : j < 18 := by
    by_contra! h
    have htwo := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have hdiv : 2^j ∣ p+1 := by rw [hj]; exact dvd_mul_right .. 
    have hbound := Nat.le_of_dvd (Nat.succ_pos p) hdiv
    norm_num at htwo
    omega
  have e : 2^j*v-1 = p := by omega
  have hh := next_primes v (vin hvl) j (Finset.mem_range.mpr jlt)
  dsimp only at hh
  rw [e] at hh
  rcases hh hlo hhi with hout | ⟨d,_,h1,h2,hd⟩
  · exact hout
  · rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
private theorem descent {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hbig : ∀ t ∈ S, 2622 ≤ t) (hmin : ∀ t ∈ S, z ≤ t) (hzb : z < 250100)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) :
    ∀ p : ℕ, p.Prime → p ∣ n → 1899 ≤ p → p ≤ z → Odd (n.factorization p) →
      p ∈ ({7927,8191,16381,37657,131071,228223} : Finset ℕ) := by
  have nz := hn.2.ne'
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hpn hlo hpz he
    have pm := Nat.mem_primeFactors.mpr ⟨hp,hpn,nz⟩
    have ls := local_sieve hn hS pm hlo hbig hs h5 h19 h223 h991 h1783
    have suc : p+1 ∣ p^n.factorization p+1 := by simpa using he.nat_add_dvd_pow_add_pow p 1
    have comp : p^n.factorization p+1 ∣ 2*n := by
      rw [← prod_eq_two_mul hn,Nat.add_comm (p^n.factorization p) 1]
      exact Finset.dvd_prod_of_mem _ pm
    apply closed_step hp hlo (hpz.trans_lt hzb)
    intro q hq h2 hd
    have cop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr h2
    have hqn := cop.dvd_of_dvd_mul_left ((hd.trans suc).trans comp)
    have po := Nat.odd_iff.mp (hp.odd_of_ne_two (ne_of_gt (lt_of_lt_of_le (by decide : 2 < 1899) hlo)))
    have qo := Nat.odd_iff.mp (hq.odd_of_ne_two h2)
    have qle := Nat.le_of_dvd (Nat.succ_pos p) hd
    have qne : q ≠ p := by
      rintro rfl
      have h1 := (Nat.dvd_add_right (dvd_refl q)).mp hd
      exact (Nat.not_le_of_gt hq.one_lt) (Nat.le_of_dvd (by decide : 0 < 1) h1)
    have qlt : q < p := by clear * - qle po qo qne; omega
    have sq : ¬ q^2 ∣ n := fun h => (Nat.not_le_of_gt (qlt.trans_le hpz))
      (hmin q ((hS q).mpr ⟨hq,h2,h⟩))
    refine ⟨?_,fun hh => sq ((cop.pow_left 2).dvd_of_dvd_mul_left ((hh.trans suc).trans comp))⟩
    by_cases small : q < 1899
    · rcases (ls q hq h2 small (hd.trans suc)).1 with rfl | rfl | rfl <;> decide
    · have qe := hq.factorization_pos_of_dvd nz hqn
      rw [hq.pow_dvd_iff_le_factorization nz] at sq
      have one : n.factorization q = 1 := by clear * - qe sq; omega
      have mem := ih q qlt hq hqn (Nat.le_of_not_gt small) (qlt.le.trans hpz) (one ▸ odd_one)
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mem))

private theorem smaller_even_donors {n z e : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hmin : ∀ p ∈ S, z ≤ p) (he : Even e) (hcomponent : z^e+1 ∣ 2*n)
    (hnosmall : ∀ q : ℕ, q.Prime → q ≠ 2 → q < 1899 → ¬ q ∣ z^e+1)
    (hdesc : ∀ p : ℕ, p.Prime → p ∣ n → 1899 ≤ p → p ≤ z → Odd (n.factorization p) →
      p ∈ ({7927,8191,16381,37657,131071,228223} : Finset ℕ)) :
    ∀ q : ℕ, q.Prime → q ≠ 2 → q < z → q ∣ z^e+1 → q = 16381 ∨ q = 37657 := by
  intro q hq h2 hlt hd
  have : Fact q.Prime := ⟨hq⟩
  have hqn := ((Nat.coprime_primes hq Nat.prime_two).mpr h2).dvd_of_dvd_mul_left (hd.trans hcomponent)
  have hlo := Nat.le_of_not_gt (fun h => hnosmall q hq h2 h hd)
  have hsq : ¬ q^2 ∣ n := fun hd => Nat.not_le_of_gt hlt (hmin q ((hS q).mpr ⟨hq,h2,hd⟩))
  rw [hq.pow_dvd_iff_le_factorization hn.2.ne'] at hsq
  have hpos := hq.factorization_pos_of_dvd hn.2.ne' hqn
  have h1 : n.factorization q = 1 := by clear * - hpos hsq; omega
  have hm := hdesc q hq hqn hlo hlt.le (h1 ▸ odd_one)
  obtain ⟨k,hk⟩ := he
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hzero
  have hneg : ((z : ZMod q)^k)^2 = -1 := by
    rw [← pow_mul,show k*2 = e by clear * - hk; omega]
    exact eq_neg_of_add_eq_zero_left hzero
  have hmod := ZMod.mod_four_ne_three_of_sq_eq_neg_one hneg
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact (hmod (by decide)).elim

def H1 : Prop :=
  ∀ z : ℕ, ∃ A : ℕ, ∀ n : ℕ, z.Prime → 2622 ≤ z → z < 250100 →
    z ∈ ({7927,8191,16381,37657,131071,228223} : Finset ℕ) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q < 1899 → q ∣ z+1 →
      (q = 19 ∨ q = 991 ∨ q = 1783) ∧ ¬ q^2 ∣ z+1) →
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    S.card ≤ 20 → z ∈ S → (∀ p ∈ S, z ≤ p) → Odd (n.factorization z) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ z b : ℕ, ∃ A : ℕ, ∀ n : ℕ, z.Prime → 2622 ≤ z → z < 250100 →
    1 ≤ b → b ≤ 7 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q < 1899 → ¬ q ∣ z^(2^b)+1) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q < z → q ∣ z^(2^b)+1 → q = 16381 ∨ q = 37657) →
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    S.card ≤ 20 → z ∈ S → (∀ p ∈ S, z ≤ p) → (∃ u : ℕ, Odd u ∧ n.factorization z = 2^b*u) → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∀ z : ℕ, ∃ A : ℕ, ∀ n : ℕ, z.Prime → 2622 ≤ z → z < 250100 →
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    S.card ≤ 20 → z ∈ S → (∀ p ∈ S, z ≤ p) → 256 ∣ n.factorization z →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ z^n.factorization z+1 → z ≤ q ∧ 7681 ≤ q ∧ 512 ∣ q-1) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  classical
  intro h₁ h₂ h₃
  choose B₁ hb₁ using h₁
  choose B₂ hb₂ using h₂
  choose B₃ hb₃ using h₃
  let bound (z : ℕ) := max (B₁ z) (max ((Finset.range 8).sup (B₂ z)) (B₃ z))
  refine ⟨(Finset.range 250100).sup bound, ?_⟩
  intro n hn hns S hs hadm hp h4 h3 h5 h7 h19 hext h16 hmod h31 hsmall h223 h991 h1783 hm hth hc h128
  obtain ⟨hbig,hcard,w,hw,hwb⟩ := locate (fun p h => ⟨((hs p).mp h).1, hadm p h⟩) hp hth hc
  let z := S.min' ⟨w,hw⟩
  have hz : z ∈ S := S.min'_mem _
  have hmin : ∀ p ∈ S, z ≤ p := fun p h => S.min'_le p h
  have hzb : z < 250100 := (hmin w hw).trans_lt hwb
  obtain ⟨hzp,hz2,hzsq⟩ := (hs z).mp hz
  have he := (hzp.pow_dvd_iff_le_factorization hn.2.ne').mp hzsq
  have zdiv := (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzsq
  have zlo := (by decide : 1899 ≤ 2622).trans (hbig z hz)
  have zm := Nat.mem_primeFactors.mpr ⟨hzp,zdiv,hn.2.ne'⟩
  have zcomp : z^n.factorization z+1 ∣ 2*n := by
    rw [← prod_eq_two_mul hn,Nat.add_comm (z^n.factorization z) 1]
    exact Finset.dvd_prod_of_mem _ zm
  have down := descent hn hs hbig hmin hzb hsmall h5 h19 h223 h991 h1783
  have sieve := local_sieve hn hs zm zlo hbig hsmall h5 h19 h223 h991 h1783
  refine le_trans ?_ (Finset.le_sup (f := bound) (Finset.mem_range.mpr hzb))
  obtain ⟨b,u,hu,hu'⟩ := Nat.exists_eq_two_pow_mul_odd (show n.factorization z ≠ 0 by exact Nat.ne_of_gt (by exact (by decide : 0 < 2).trans_le he))
  have divides : z^(2^b)+1 ∣ z^n.factorization z+1 := by
    simpa only [hu',pow_mul,one_pow] using hu.nat_add_dvd_pow_add_pow (z^(2^b)) 1
  by_cases hb0 : b = 0
  · subst b
    simp only [pow_zero,one_mul,pow_one] at hu' divides
    have test := fun (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hlt : q < 1899) (hd : q ∣ z+1) =>
      And.intro (sieve q hq h2 hlt (hd.trans divides)).1
        (fun hsquare : q^2 ∣ z+1 => (sieve q hq h2 hlt (hd.trans divides)).2 (hsquare.trans divides))
    exact (hb₁ z n hzp (hbig z hz) hzb (down z hzp zdiv zlo le_rfl (hu' ▸ hu)) test hn hns S hs hadm hp h4 h3 h5 h7 h19 hext h16 hmod h31 hsmall h223 h991 h1783 hm hth hc h128 hcard hz hmin (hu' ▸ hu)).trans (le_max_left ..)
  · have heven : Even (n.factorization z) := by
        rw [hu']
        exact Even.mul_right (Even.pow_of_ne_zero (by decide : Even (2 : ℕ)) hb0) _
    have smallDonors := smaller_even_donors hn hs hmin heven zcomp (even_sieve heven sieve) down
    by_cases hbl : b < 8
    · have test := fun (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hlt : q < 1899) (hd : q ∣ z^(2^b)+1) =>
        even_sieve heven sieve q hq h2 hlt (hd.trans divides)
      have hlocal := hb₂ z b n hzp (hbig z hz) hzb (Nat.one_le_iff_ne_zero.mpr hb0) (Nat.le_of_lt_succ hbl) test (fun q hq h2 hlt hd => smallDonors q hq h2 hlt (hd.trans divides)) hn hns S hs hadm hp h4 h3 h5 h7 h19 hext h16 hmod h31 hsmall h223 h991 h1783 hm hth hc h128 hcard hz hmin ⟨u,hu,hu'⟩
      exact hlocal.trans ((Finset.le_sup (f := B₂ z) (Finset.mem_range.mpr hbl)).trans
        ((le_max_left ..).trans (le_max_right ..)))
    · have hd : 256 ∣ n.factorization z := by
        rw [hu']
        exact (pow_dvd_pow 2 (show 8 ≤ b from Nat.le_of_not_gt hbl)).trans (dvd_mul_right ..)
      have high (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hdiv : q ∣ z^n.factorization z+1) :
          z ≤ q ∧ 7681 ≤ q ∧ 512 ∣ q-1 := by
        have cond := high_sieve hd hq h2 hdiv
        refine ⟨Nat.le_of_not_gt (fun lt => ?_),cond⟩
        rcases smallDonors q hq h2 lt hdiv with rfl | rfl <;> exact absurd cond.2 (by decide)
      exact (hb₃ z n hzp (hbig z hz) hzb hn hns S hs hadm hp h4 h3 h5 h7 h19 hext h16 hmod h31 hsmall h223 h991 h1783 hm hth hc h128 hcard hz hmin hd high).trans ((le_max_right ..).trans (le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
