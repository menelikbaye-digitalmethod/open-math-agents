import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3

/-! For an odd predecessor put a equal to its binary exponent. The order
of minus two at any ordinary prime r of the binary source has a prime factor
dividing a. Since a+1 is two to the index, a second multiplicative order
exhibits a prime factor of the index smaller than r. If the index has no
small prime divisor, the normalized source is one modulo three. Its negative
primes therefore occur in pairs, or its positive source supplies a prime
nineteen modulo twenty-four with a negative immediate successor.

Removing two large paying binary primes leaves five ternary units.
Two finite trees with 137 and 145 nodes force nineteen and thirty-one in
the predecessor. All interval and divisor calculations use exact arithmetic.
The parent contraction is due to @Rexarrior. The six-prime normalization
and source and terminal estimates build on the reductions of @studer,
@Dugongue, @adammcarter and @kaleidoKurt.
-/

namespace FermatLiftSources

namespace E1052ElevenForced
open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma cap_mono :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    ∀ {q r : ℕ} (_hq : 2 ≤ q) (_hqr : q ≤ r),
    cap r ≤ cap q := by
  intro cap q r hq hqr
  have a : (2:ℚ) ≤ q := by exact_mod_cast hq
  have b : (q:ℚ) ≤ r := by exact_mod_cast hqr
  apply (div_le_div_iff₀ (by linarith : (0:ℚ)<r-1) (by linarith : (0:ℚ)<q-1)).2
  nlinarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma raw_le_cap :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    ∀ {q : ℕ} (_hq : 2 ≤ q),
    1+1/(q:ℚ) ≤ cap q := by
  intro cap q hq
  have a : (2:ℚ) ≤ q := by exact_mod_cast hq
  have e : (1+1/(q:ℚ)) = ((q:ℚ)+1)/q := by field_simp
  unfold cap
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma weight_eq_of_not_small :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let weight (q : ℕ) : ℚ :=
      if q=3 then 1 else
      if q=7 then 1 else
      if q=5 then 128/97 else
      if q=19 then 320/291 else
      if q=37 then 304/291 else
      if q=73 then 296/291 else
      if q=23 then 18/17 else
      if q=47 then 36/35 else
      if q=31 then 256/243 else
      if q=61 then 248/243 else
      if q=127 then 96/95 else
      if q=53 then 36/35 else
      if q=71 then 48/47 else
      cap q
    let small : Finset ℕ := {3,7,5,19,37,73,23,47,31,61,127,53,71}
    ∀ {p : ℕ} (_hp : p ∉ small),
    weight p=cap p := by
  intro cap weight small p hp
  simp only [small, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  rcases hp with ⟨h3,h7,h5,h19,h37,h73,h23,h47,h31,h61,h127,h53,h71⟩
  simp only [weight,if_neg h3,if_neg h7,if_neg h5,if_neg h19,if_neg h37,if_neg h73,if_neg h23,if_neg h47,if_neg h31,if_neg h61,if_neg h127,if_neg h53,if_neg h71]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem weight_bounds :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let weight (q : ℕ) : ℚ :=
      if q=3 then 1 else
      if q=7 then 1 else
      if q=5 then 128/97 else
      if q=19 then 320/291 else
      if q=37 then 304/291 else
      if q=73 then 296/291 else
      if q=23 then 18/17 else
      if q=47 then 36/35 else
      if q=31 then 256/243 else
      if q=61 then 248/243 else
      if q=127 then 96/95 else
      if q=53 then 36/35 else
      if q=71 then 48/47 else
      cap q
    let _small : Finset ℕ := {3,7,5,19,37,73,23,47,31,61,127,53,71}
    ∀ {p : ℕ} (_hprime : p.Prime) (_h3 : p≠3) (_h7 : p≠7),
    1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ cap p := by
  intro cap weight small p hprime h3 h7
  by_cases hs : p ∈ small
  · simp only [small, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight,cap] at *
  · have eq : weight p=cap p := weight_eq_of_not_small hs
    rw [eq]
    exact ⟨raw_le_cap hprime.two_le,le_rfl⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem active_closed :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let weight (q : ℕ) : ℚ :=
      if q=3 then 1 else
      if q=7 then 1 else
      if q=5 then 128/97 else
      if q=19 then 320/291 else
      if q=37 then 304/291 else
      if q=73 then 296/291 else
      if q=23 then 18/17 else
      if q=47 then 36/35 else
      if q=31 then 256/243 else
      if q=61 then 248/243 else
      if q=127 then 96/95 else
      if q=53 then 36/35 else
      if q=71 then 48/47 else
      cap q
    let active : Finset ℕ := {5,19,37,73,23,47,31,61,127,53,71}
    ∀ {c : ℕ} (_h : c∈active),
    (∀ k : Fin 8, (c*k.val-1).Prime → (1+1/(c:ℚ))*weight (c*k.val-1) ≤ weight c) ∧
    2 ≤ 8*c-1 ∧ (1+1/(c:ℚ))*cap (8*c-1) ≤ weight c := by
  intro cap weight active c h
  simp only [active,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem weight_step :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let weight (q : ℕ) : ℚ :=
      if q=3 then 1 else
      if q=7 then 1 else
      if q=5 then 128/97 else
      if q=19 then 320/291 else
      if q=37 then 304/291 else
      if q=73 then 296/291 else
      if q=23 then 18/17 else
      if q=47 then 36/35 else
      if q=31 then 256/243 else
      if q=61 then 248/243 else
      if q=127 then 96/95 else
      if q=53 then 36/35 else
      if q=71 then 48/47 else
      cap q
    let _small : Finset ℕ := {3,7,5,19,37,73,23,47,31,61,127,53,71}
    let _active : Finset ℕ := {5,19,37,73,23,47,31,61,127,53,71}
    ∀ {p c : ℕ} (_hp : p.Prime) (_hp3 : p ≠ 3) (_hp7 : p ≠ 7) (_hc3 : c≠3) (_hc7 : c≠7) (_hd : c ∣ p+1) (_hw : weight c ≠ cap c),
    (1+1/(c:ℚ))*weight p ≤ weight c := by
  intro cap weight small active p c hp hp3 hp7 hc3 hc7 hd hw
  have hs : c ∈ small := by
    by_contra h
    exact hw (weight_eq_of_not_small h)
  have ha : c ∈ active := by
    simp only [small,active,Finset.mem_insert,Finset.mem_singleton] at hs ⊢
    tauto
  have h := active_closed ha
  obtain ⟨k,hk⟩ := hd
  have eq : p=c*k-1 := by omega
  by_cases hb : k<8
  · have result := h.1 ⟨k,hb⟩
    change (c*k-1).Prime → (1+1/(c:ℚ))*weight (c*k-1) ≤ weight c at result
    rw [←eq] at result
    exact result hp
  · have mul := Nat.mul_le_mul_left c (by omega : 8≤k)
    rw [Nat.mul_comm c 8] at mul
    have d := (weight_bounds hp hp3 hp7).2.trans (cap_mono h.2.1 (by omega : 8*c-1≤p))
    exact (mul_le_mul_of_nonneg_left d (by positivity)).trans h.2.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem regular_bound :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let weight (q : ℕ) : ℚ :=
      if q=3 then 1 else
      if q=7 then 1 else
      if q=5 then 128/97 else
      if q=19 then 320/291 else
      if q=37 then 304/291 else
      if q=73 then 296/291 else
      if q=23 then 18/17 else
      if q=47 then 36/35 else
      if q=31 then 256/243 else
      if q=61 then 248/243 else
      if q=127 then 96/95 else
      if q=53 then 36/35 else
      if q=71 then 48/47 else
      cap q
    let regularRate : ℚ := 95/94
    ∀ {q : ℕ} (_hq : q.Prime) (_h2 : q≠2) (_h5 : q≠5) (_h7 : q≠7) (_h11:q≠11) (_h17:q≠17) (_h23:q≠23) (_h47:q≠47) (_h3 : 3 ∣ q+1) (_hs : ∀ r ∈ (q+1).primeFactors, r=2 ∨ r=3),
    weight q ≤ regularRate^((q+1).factorization 3) := by
  intro cap weight regularRate q hq h2 h5 h7 h11 h17 h23 h47 h3 hs
  by_cases hl : 191≤q
  · have wd := (weight_bounds hq (by omega) h7).2
    have hv := (show Nat.Prime 3 by decide).factorization_pos_of_dvd (by omega) h3
    have hu : (1:ℚ) ≤ regularRate := by norm_num [regularRate]
    calc
      weight q ≤ cap 191 := wd.trans (cap_mono (by decide) hl)
      _ ≤ regularRate := by norm_num [cap, regularRate]
      _ = regularRate^1 := by ring
      _ ≤ _ := pow_le_pow_right₀ hu hv
  · have check : ∀ p : Fin 191, p.val.Prime → p.val≠2 → p.val≠5 →
          p.val≠7 → p.val≠11 → p.val≠17 → p.val≠23 → p.val≠47 →
          3 ∣ p.val+1 → (∀ r ∈ (p.val+1).primeFactors, r=2 ∨ r=3) →
          weight p.val ≤ regularRate^((p.val+1).factorization 3) := by decide +kernel
    exact check ⟨q,by omega⟩ hq h2 h5 h7 h11 h17 h23 h47 h3 hs

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem mixed_bound :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let weight (q : ℕ) : ℚ :=
      if q=3 then 1 else
      if q=7 then 1 else
      if q=5 then 128/97 else
      if q=19 then 320/291 else
      if q=37 then 304/291 else
      if q=73 then 296/291 else
      if q=23 then 18/17 else
      if q=47 then 36/35 else
      if q=31 then 256/243 else
      if q=61 then 248/243 else
      if q=127 then 96/95 else
      if q=53 then 36/35 else
      if q=71 then 48/47 else
      cap q
    let regularRate : ℚ := 95/94
    ∀ (S : Finset ℕ) (_roots : ∀ q ∈ S, q.Prime ∧ q≠2 ∧ q≠7 ∧ q≠11 ∧ q≠17 ∧ 3 ∣ q+1 ∧
        ∀ r ∈ (q+1).primeFactors, r=2 ∨ r=3) (_budget : ∑ q ∈ S,(q+1).factorization 3 ≤ 7),
    ∏ q ∈ S, weight q ≤ (128/97:ℚ)*(18/17)*(36/35)*regularRate^4 := by
  intro cap weight regularRate S roots budget
  let v (q : ℕ) := (q+1).factorization 3
  let correction (p : ℕ) : ℚ := weight p / regularRate
  have hunit : (1:ℚ) ≤ regularRate := by norm_num [regularRate]
  have hfix : ∀ p ∈ ({5,23,47}:Finset ℕ), 1 ≤ correction p := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num [correction,regularRate,weight]
  have hq (q : ℕ) (hq : q∈S) : weight q ≤ regularRate^(v q)*
      (if q=5 then correction 5 else 1)*(if q=23 then correction 23 else 1)*
      (if q=47 then correction 47 else 1) := by
    obtain ⟨pr,h2,h7,h11,h17,h3,hs⟩ := roots q hq
    by_cases a : q=5
    · subst q; decide +kernel
    by_cases b : q=23
    · subst q; decide +kernel
    by_cases c : q=47
    · subst q; decide +kernel
    have val : weight q≤regularRate^((q+1).factorization 3) := regular_bound pr h2 a h7 h11 h17 b c h3 hs
    simpa [a,b,c,v] using val
  have factor (p : ℕ) (hp : p ∈ ({5,23,47}:Finset ℕ)) :
      (∏ q ∈ S, if q=p then correction p else 1) ≤ correction p := by
    rw [prod_ite_eq']
    split <;> first | exact le_rfl | exact hfix p hp
  have ha := factor 5 (by decide)
  have hb := factor 23 (by decide)
  have hc := factor 47 (by decide)
  have hsum : (∏ q ∈ S,regularRate^(v q)) ≤ regularRate^7 := by
    rw [prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ hunit budget
  have pos (p : ℕ) (hp : p∈({5,23,47}:Finset ℕ)) :
      0 ≤ ∏ q ∈ S, if q=p then correction p else 1 := by
    apply prod_nonneg; intro x hx; split <;> first | exact zero_le_one.trans (hfix p hp) | norm_num
  have posWeight (q : ℕ) (h : q ∈ S) : 0 ≤ weight q := by
    obtain ⟨pr,_,h7,_,_,hd,_⟩ := roots q h
    exact (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans (weight_bounds pr (by omega) h7).1
  have bound := Finset.prod_le_prod posWeight hq
  simp only [prod_mul_distrib] at bound
  have p5 := pos 5 (by decide)
  have p23 := pos 23 (by decide)
  have p47 := pos 47 (by decide)
  have pT : 0 ≤ ∏ q ∈ S, regularRate^(v q) :=
    prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans hunit) _
  calc
    _ ≤ _ := bound
    _ ≤ regularRate^7*correction 5*correction 23*correction 47 := by
      gcongr
    _ = _ := by norm_num [regularRate,correction,weight]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem three_budget {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q∈Q, q.Prime ∧ q≠3) (odd : a%2=1)
    (E : (2^a+1)*8192*∏ p∈Q,(p+1)=2^(a+1)*6561*∏ p∈Q,p) :
    ∑ q∈Q,(q+1).factorization 3 ≤ 7 := by
  have h3seed : 3 ∣ 2^a+1 := by
    have h := Odd.nat_add_dvd_pow_add_pow 2 1 (Nat.odd_iff.mpr odd)
    simpa only [one_pow] using h
  have hn : 3 * (∏ q∈Q,(q+1)) ∣ 2^(a+1)*6561*∏ q∈Q,q := by
    rw [←E]
    exact mul_dvd_mul (h3seed.trans (dvd_mul_right _ _)) (dvd_refl _)
  have nz (q : ℕ) (hq : q∈Q) : q ≠ 0 := (hQ q hq).1.ne_zero
  have pos (q : ℕ) (_ : q∈Q) : q+1≠0 := by omega
  have hp : (∏ q∈Q,q) ≠ 0 := prod_ne_zero_iff.mpr nz
  have hs : (∏ q∈Q,(q+1)) ≠ 0 := prod_ne_zero_iff.mpr pos
  have hr : 2^(a+1)*6561*(∏ q∈Q,q) ≠ 0 := Nat.mul_ne_zero (by positivity) hp
  have v := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (by decide : 3≠0) hs) hr).mpr hn 3
  have hq0 (q : ℕ) (hq : q∈Q) : q.factorization 3=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun d => (hQ q hq).2
      ((Nat.prime_dvd_prime_iff_eq (show Nat.Prime 3 by decide) (hQ q hq).1).mp d).symm)
  have ht : (2^(a+1)).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun d => (by decide : ¬3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow d))
  have hk : Nat.factorization 6561 3=8 := by decide +kernel
  have hthree : Nat.factorization 3 3=1 := by decide +kernel
  have hz : ∑ q∈Q,q.factorization 3=0 := sum_eq_zero hq0
  rw [Nat.factorization_mul (by decide) hs, Finsupp.add_apply, hthree,
    Nat.factorization_prod_apply pos, Nat.factorization_mul (by positivity) hp, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply,
    Nat.factorization_prod_apply nz, ht, hk, hz] at v
  omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- An odd exponent in the residual exponent-eleven balance forces eleven. -/
theorem eleven_after_strip :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let _weight (q : ℕ) : ℚ :=
      if q=3 then 1 else
      if q=7 then 1 else
      if q=5 then 128/97 else
      if q=19 then 320/291 else
      if q=37 then 304/291 else
      if q=73 then 296/291 else
      if q=23 then 18/17 else
      if q=47 then 36/35 else
      if q=31 then 256/243 else
      if q=61 then 248/243 else
      if q=127 then 96/95 else
      if q=53 then 36/35 else
      if q=71 then 48/47 else
      cap q
    let _regularRate : ℚ := 95/94
    ∀ {a : ℕ} {Q : Finset ℕ} (_ha : 10≤a) (_odd : a%2=1) (_hQ : ∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠7 ∧ q≠17) (_E : (2^a+1)*8192*∏ p∈Q,(p+1) = 2^(a+1)*6561*∏ p∈Q,p),
    11∈Q := by
  intro cap weight regularRate a Q ha odd hQ E
  classical
  by_contra h11
  have bk := prime_dvd_prime_pow (e:=8) (show Nat.Prime 3 by decide)
  change ∀ c, c.Prime → c∣6561 → c∈({3}:Finset ℕ) at bk
  have hb (p : ℕ) (hp : p∈Q) : 1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ cap p :=
    weight_bounds (hQ p hp).1 (hQ p hp).2.2.1 (hQ p hp).2.2.2.1
  obtain ⟨L,hL,leaf,main⟩ := master_gen (fun p hp => ⟨(hQ p hp).1,(hQ p hp).2.1⟩)
    bk (by decide) E weight hb (fun p hp c hc hd _ hne =>
      weight_step (hQ p hp).1 (hQ p hp).2.2.1 (hQ p hp).2.2.2.1
        (hQ c hc).2.2.1 (hQ c hc).2.2.2.1 hd hne)
  let T := L.filter (fun q => 3 ∣ q+1)
  let M := L.filter (fun q => ¬3 ∣ q+1)
  have hm (q : ℕ) (hq : q∈M) : ∃ i, q+1=2^i := by
    obtain ⟨hql,hnd⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hpr hc2 hd
    exact hnd ((mem_singleton.mp (leaf q hql c hpr hc2 hd)) ▸ hd)
  have mB := mersenne_bound weight M (fun q h => (hQ q (hL (mem_filter.mp h).1)).1) hm
    (fun q h => by
      have hq := hL (mem_filter.mp h).1
      have hp : (0:ℚ) ≤ 1/(q:ℚ) := by positivity
      exact ⟨lt_of_lt_of_le (by linarith) (hb q hq).1,(hb q hq).2⟩)
    (by norm_num [weight])
  have sub : T⊆Q := (filter_subset _ _).trans hL
  have tb := three_budget (fun q h => ⟨(hQ q h).1,(hQ q h).2.2.1⟩) odd E
  have sm : ∑ q∈T,(q+1).factorization 3 ≤ 7 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans tb
  have tB := mixed_bound T (fun q h => by
    obtain ⟨pr,h2,h3,h7,h17⟩ := hQ q (sub h)
    exact ⟨pr,h2,h7,fun he => h11 (he ▸ sub h),h17,(mem_filter.mp h).2,
      fun c hc => or_iff_not_imp_left.mpr (fun hc2 => mem_singleton.mp
        (leaf q (mem_filter.mp h).1 c (Nat.prime_of_mem_primeFactors hc)
          hc2 (Nat.dvd_of_mem_primeFactors hc)))⟩) sm
  have eq : (∏ q∈T,weight q)*(∏ q∈M,weight q)=∏ q∈L,weight q :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [←eq] at main
  have mp : 0 ≤ ∏ q∈M,weight q := prod_nonneg fun q h =>
    (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (hb q (hL (mem_filter.mp h).1)).1
  have tp : 0 ≤ ∏ q∈T,weight q := prod_nonneg fun q h =>
    (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (hb q (sub h)).1
  have powlb : (2:ℚ)^10 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1+1/(2:ℚ)^a ≤ 1025/1024 := by
    norm_num at powlb
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  have upper := calc
    (1+1/(2:ℚ)^a)*(8192/6561)*((∏ q∈T,weight q)*(∏ q∈M,weight q)) ≤
      (1025/1024)*(8192/6561)*(((128/97)*(18/17)*(36/35)*regularRate^4)*
      ((weight 3*weight 7*weight 31*weight 127)*(2048/2047))) := by gcongr
    _ < 2 := by norm_num [weight,regularRate]
  exact (not_lt_of_ge main) upper

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The simple odd prime factors in the original exponent-eleven balance contain eleven
whenever the two-adic exponent is odd. -/
theorem eleven_in_simple_primes {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2) (h3 : 3∉P) (odd : a%2=1)
    (E : (2^a+1)*(1+3^11)*∏ p∈P,(p+1) = 2^(a+1)*3^11*∏ p∈P,p) : 11∈P := by
  obtain ⟨s1,_,_,_,_,_,s7,_⟩ := facts hP
    (prime_dvd_prime_pow (e:=11) (by decide : Nat.Prime 3)) E
  have hF := E1052Strip.forced_fixed s1 s7
  have E' := E1052Strip.strip_eleven hF E
  have low := ElevenLeaves.twelve_after_strip (fun q hq => hP q (sdiff_subset hq)) E'
  apply (sdiff_subset : P \ {7,17,67,83,331,661} ⊆ P)
  apply eleven_after_strip (by omega) odd _ E'
  intro q hq
  obtain ⟨hq,hn⟩ := mem_sdiff.mp hq
  exact ⟨(hP q hq).1,(hP q hq).2,fun e => h3 (e ▸ hq),
    fun e => hn (by simp [e]),fun e => hn (by simp [e])⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Eleven divides every unitary-perfect integer whose sole repeated odd prime is three
with exponent eleven, provided the two-adic exponent is odd. -/
theorem eleven_dvd_unitary (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=11) (odd : padicValNat 2 n%2=1) : 11 ∣ n := by
  have hn0 : n≠0 := h.2.ne'
  have hs : ∀ r∈n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr hr2 hr3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hi : ¬ 2 ≤ n.factorization r := fun hh =>
      hr3 ((hiff r).mp ⟨pr,hr2,(pr.pow_dvd_iff_le_factorization hn0).mpr hh⟩)
    omega
  have h3 : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hp3 : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hn0⟩
  have ha : n.factorization 2=padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP,E⟩ := kernel_balance_one h hp3 (by norm_num) hs
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r∈({3}:Finset ℕ)) := by simp
  rw [he,ha] at E
  have hp := eleven_in_simple_primes hP h3P odd E
  exact Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hp).1)

end E1052ElevenForced

namespace E1052FiveLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The Graham terminal-path bound on any closed component with unique
incoming ordinary factors. A terminal prime has no ordinary odd children. -/
theorem component_frontier {T : Finset ℕ} (β : ℕ → ℚ)
    (hT : ∀p∈T, p.Prime ∧ p≠2)
    (closed : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T)
    (unique : ∀q∈T, ∀p∈T, ∀r∈T, q∣p+1 → q∣r+1 → p=r)
    (hb : ∀p∈T, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/(p-1:ℚ))
    (step : ∀p∈T, ∀q∈T, q∣p+1 → β q≠((q:ℚ)+1)/(q-1:ℚ) →
      (1+1/(q:ℚ))*β p≤β q) :
    ∃L : Finset ℕ, L⊆T ∧
      (∀p∈L, ∀q, q.Prime → q≠2 → q∣p+1 → q=3) ∧
      (∏p∈T,(((p:ℚ)+1)/p))≤∏q∈L,β q := by
  classical
  obtain ⟨g,hg⟩ := exists_child ({3}:Finset ℕ)
  let L := T.filter (fun p => g p∉T)
  have subL : L⊆T := filter_subset _ _
  have gmem {p : ℕ} (hp : p∈T) (ng : g p≠1) : g p∈T := by
    obtain ⟨pr,n2,n3⟩ := (hg p).2.2.1 ng
    exact closed p hp (g p) pr n2 (by simpa using n3) (hg p).1
  have edges (p : ℕ) (hp : p∈T) (hm : g p∈T) : 2*(g p)≤p+1 :=
    two_mul_le (hT _ hm).1 (hT _ hm).2 (hT p hp).1 (hT p hp).2 (hg p).1
  refine ⟨L,subL,?_,?_⟩
  · intro p hp q pr n2 hd
    have ng := (mem_filter.mp hp).2
    have eq : g p=1 := by by_contra hn; exact ng (gmem (subL hp) hn)
    exact mem_singleton.mp ((hg p).2.1 eq q pr n2 hd)
  · have path : (∏p∈T,(1+1/(p:ℚ)))≤∏q∈L,β q := by
      apply path_bound g β T.card T rfl (fun p hp => (hT p hp).1.pos)
      · intro p hp gh
        have lo := (hT _ gh).1.two_le
        have lim := edges p hp gh
        omega
      · intro p hp r hr gh eq
        exact unique (g p) gh p hp r hr (hg p).1 (eq ▸ (hg r).1)
      · intro p hp
        exact (hb p hp).1
      · intro p hp gh
        by_cases eq : β (g p)=(((g p:ℕ):ℚ)+1)/((g p:ℕ)-1:ℚ)
        · rw [eq]
          exact (mul_le_mul_of_nonneg_left (hb p hp).2 (by positivity)).trans
            (B_step (hT _ gh).1.two_le (edges p hp gh))
        · exact step p hp (g p) gh (hg p).1 eq
    have ratios : (∏p∈T,(((p:ℚ)+1)/p))=∏p∈T,(1+1/(p:ℚ)) :=
      prod_congr rfl fun p hp => by
        have pn : (p:ℚ)≠0 := by exact_mod_cast (hT p hp).1.ne_zero
        rw [add_div,div_self pn]
    exact ratios.trans_le path

end E1052FiveLeaves


namespace E5RemainderLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_le_B B_step two_mul_le path_bound exists_child two_pow_of_no_odd_prime)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Once the known nodes include every ternary donor, each remaining terminal
is Mersenne or has all of its odd successor factors in the known set. Two
different terminals use disjoint sets of these known nodes. -/
theorem remainder_bound {Q K : Finset ℕ} (sub : K⊆Q)
    (valid : ∀ p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (paid : ∀ p∈Q,3∣p+1 → p∈K)
    (closed : ∀ p∈Q,∀ q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀ q∈Q,∀ p∈Q,∀ x∈Q,q∣p+1 → q∣x+1 → p=x) :
    ∃ H M : Finset ℕ, H⊆Q\K ∧ M⊆Q\K ∧
      (∀ p∈H,(∃ q∈K,q∣p+1) ∧ ∀ q,q.Prime → q≠2 → q∣p+1 → q∈K) ∧
      (∀ p∈M,∃ e : ℕ,p+1=2^e) ∧
      (∀ p∈H,∀ r∈H,∀ q∈K,q∣p+1 → q∣r+1 → p=r) ∧
      (∀ p∈H,∀ q∈K,q∣p+1 → ∀ r∈K,¬q∣r+1) ∧
      (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q ≤ (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*((∏p∈H,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(∏p∈M,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)) := by
  classical
  let R := Q\K
  let N := insert 3 K
  obtain ⟨g,hg⟩ := exists_child N
  let L := R.filter (fun p => g p∉R)
  let F := fun p : ℕ => ∃ q∈K,q∣p+1
  let H := L.filter F
  let M := L.filter (fun p => ¬F p)
  have hL : L⊆R := filter_subset _ _
  have hH : H⊆R := (filter_subset _ _).trans hL
  have hM : M⊆R := (filter_subset _ _).trans hL
  have rQ : R⊆Q := sdiff_subset
  have path : (∏p∈R,(1+1/(p:ℚ)))≤∏p∈L,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := by
    apply path_bound g (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) R.card R rfl
    · intro p hp; exact (valid p (rQ hp)).1.pos
    · intro p hp hc
      have hh := two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1
      have := (valid _ (rQ hc)).1.two_le
      omega
    · intro p hp x hx hc eq
      exact unique _ (rQ hc) p (rQ hp) x (rQ hx) (hg p).1 (eq ▸ (hg x).1)
    · intro p hp; exact one_add_le_B (valid p (rQ hp)).1.two_le
    · intro p hp hc
      exact B_step (valid _ (rQ hc)).1.two_le (two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1)
  have support (p : ℕ) (hp : p∈L) (q : ℕ) (pr : q.Prime) (q2 : q≠2) (hd : q∣p+1) : q∈K := by
    obtain ⟨hpR, hout⟩ := mem_filter.mp hp
    have he : g p=1 := by
      by_contra hn
      obtain ⟨gp,g2,gn⟩ := (hg p).2.2.1 hn
      have sep : g p≠3 ∧ g p∉K := by simpa [N] using gn
      exact hout (mem_sdiff.mpr ⟨closed p (rQ hpR) _ gp g2 sep.1 (hg p).1,sep.2⟩)
    have either : q=3 ∨ q∈K := by simpa [N] using (hg p).2.1 he q pr q2 hd
    rcases either with rfl|hk
    · exact False.elim ((mem_sdiff.mp hpR).2 (paid p (rQ hpR) hd))
    · exact hk
  have hr (p : ℕ) (hp : p∈M) : ∃ e : ℕ,p+1=2^e := by
    obtain ⟨pl,no⟩:=mem_filter.mp hp
    apply two_pow_of_no_odd_prime
    intro c pr c2 d
    exact no ⟨c,support p pl c pr c2 d,d⟩
  refine ⟨H,M,hH,hM,?_,hr,?_,?_,?_⟩
  · intro p hp
    exact ⟨(mem_filter.mp hp).2,support p (mem_filter.mp hp).1⟩
  · intro p hp r hr q hq
    exact unique q (sub hq) p (rQ (hH hp)) r (rQ (hH hr))
  · intro p hp q hq hd r hkr d
    have eq := unique q (sub hq) p (rQ (hH hp)) r (sub hkr) hd d
    exact (mem_sdiff.mp (hH hp)).2 (eq ▸ hkr)
  · have ident : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) R=∏p∈R,(1+1/(p:ℚ)) := by
      apply prod_congr rfl
      intro p hp
      have nz : (p:ℚ)≠0 := by exact_mod_cast (valid p (rQ hp)).1.ne_zero
      field_simp
    have split : (∏p∈H,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(∏p∈M,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)=∏p∈L,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_filter_mul_prod_filter_not _ _ _
    have mult : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) R*(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K=(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q := prod_sdiff sub
    rw [←mult,mul_comm ((fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) R),split,ident]
    exact mul_le_mul_of_nonneg_left path (prod_nonneg fun p hp => by positivity)

end E5RemainderLeaves

namespace E5RemainderLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (tail_bound)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem small_mersenne {p e : ℕ} (h : p.Prime) (eq : p+1=2^e)
    (small : p<2^29-1) : p∈({3,7,31,127,8191,131071,524287}:Finset ℕ) := by
  have bound : e≤28 := by
    by_contra! large
    have w : (2:ℕ)^29≤2^e := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have pform : p=2^e-1 := by omega
  rw [pform] at h ⊢
  interval_cases e <;> first | decide +kernel | norm_num at h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cap_anti {p q : ℕ} (hp : 2≤p) (h : p≤q) : (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) q≤(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := by
  have a : (2:ℚ)≤p := by exact_mod_cast hp
  have b : (p:ℚ)≤q := by exact_mod_cast h
  apply (div_le_div_iff₀ (by linarith : 0<(q:ℚ)-1) (by linarith : 0<(p:ℚ)-1)).2
  nlinarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem one_cap {p : ℕ} (h : 2≤p) : 1≤(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := by
  have a : (2:ℚ)≤p := by exact_mod_cast h
  apply (one_le_div (by linarith : 0<(p:ℚ)-1)).2
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem base_product {Q K : Finset ℕ} (sub : K⊆Q) (valid : ∀p∈Q,0<p)
    {p : ℕ} (mem : p∈Q) (outside : p∉K) :
    (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((p:ℚ)+1)/p) ≤ (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q := by
  have inclusion : insert p K⊆Q := insert_subset_iff.mpr ⟨mem,sub⟩
  have good (q : ℕ) (hq : q∈Q) : 1≤((q:ℚ)+1)/q := by
    apply (one_le_div (show (0:ℚ)<q by exact_mod_cast valid q hq)).2
    linarith
  have h := prod_le_prod_of_subset_of_one_le (f:=fun q:ℕ => ((q:ℚ)+1)/q) inclusion
    (fun _ hm => zero_le_one.trans (good _ (inclusion hm))) (fun _ hm _ => good _ hm)
  rw [prod_insert outside, mul_comm] at h
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem powers_form {p : ℕ} (pr : p.Prime) (ne : p≠2)
    (simplicity : ∀ q, q.Prime → q≠2 → q∣p+1 → ¬q^2∣p+1) :
    let W := (p+1).primeFactors.erase 2
    p+1=2^(p+1).factorization 2*(∏ q∈W,q) := by
  have pos : p+1≠0 := by omega
  have even : 2∣p+1 := by rcases pr.eq_two_or_odd with bad|good; exact False.elim (ne bad); omega
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,pos⟩
  have all := Nat.prod_factorization_pow_eq_self pos
  rw [Finsupp.prod,Nat.support_factorization] at all
  have exp (q : ℕ) (hq : q∈(p+1).primeFactors.erase 2) : (p+1).factorization q=1 := by
    obtain ⟨h2, hf⟩ := mem_erase.mp hq
    have qp := Nat.prime_of_mem_primeFactors hf
    have d := Nat.dvd_of_mem_primeFactors hf
    have x := qp.factorization_pos_of_dvd pos d
    have y : ¬2≤(p+1).factorization q := fun high => simplicity q qp h2 d ((qp.pow_dvd_iff_le_factorization pos).2 high)
    omega
  have rem : (∏q∈(p+1).primeFactors.erase 2,q^(p+1).factorization q)=∏q∈(p+1).primeFactors.erase 2,q := by
    apply prod_congr rfl
    intro q hq
    rw [exp q hq,pow_one]
  have factor := mul_prod_erase (p+1).primeFactors (fun q:ℕ => q^(p+1).factorization q) htwo
  rw [all,rem] at factor
  exact factor.symm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Finite checks over subsets of the available parent labels and binary
exponents at most 31 certify a numerical bound for a fixed known set. -/
theorem finite_upper {Q K D J : Finset ℕ} {hi : ℚ} (f : ℕ → ℕ)
    (sub : K⊆Q) (ban : Disjoint Q D)
    (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (paid : ∀p∈Q,3∣p+1 → p∈K)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀x∈Q,q∣p+1 → q∣x+1 → p=x)
    (square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1)
    (high : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q≤hi) (Jpos : ∀p∈J,2≤p)
    (sizes : ∀k∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,2≤f k ∧ f k≤2^30)
    (mers : ∀p∈({3,7,31,127,8191,131071,524287}:Finset ℕ),p∈K ∨ p∈D ∨ p∈J ∨ hi<(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((p:ℚ)+1)/p))
    (cert : ∀W∈((fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K).powerset, ∀ wn : W.Nonempty, ∀e : Fin 32,
      let p := 2^e.val*(∏q∈W,q)-1
      f (W.min' wn)≤p ∨ p∈K ∨ p∈D ∨ hi<(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((p:ℚ)+1)/p) ∨
        p%3≠1 ∨ ¬p.Prime) :
    (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q ≤ (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*((∏q∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f q))*((∏p∈J,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(536870912/536870908))) := by
  classical
  obtain ⟨H,M,subH,subM,support,mp,uniq,unused,estimate⟩ := remainder_bound sub valid paid closed unique
  have vpos (p : ℕ) (hp : p∈Q) := (valid p hp).1.pos
  have ok (p : ℕ) (hp : p∈Q\K) : p∉K ∧ p∉D ∧ (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((p:ℚ)+1)/p)≤hi := by
    obtain ⟨hq,hk⟩ := mem_sdiff.mp hp
    exact ⟨hk,fun h => disjoint_left.mp ban hq h,(base_product sub vpos hq hk).trans high⟩
  have lempr (p : ℕ) (hp : p∈H) : p.Prime := (valid p (mem_sdiff.mp (subH hp)).1).1
  have resp (p : ℕ) (hp : p∈H) :
      ∃q∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,q∣p+1 ∧ f q≤p := by
    obtain ⟨q,hq,qd⟩ := (support p hp).1
    have r := subH hp
    have pq := (mem_sdiff.mp r).1
    have pk := (mem_sdiff.mp r).2
    have vu:=valid p pq
    let W := (p+1).primeFactors.erase 2
    have wmem : q∈W := mem_erase.mpr ⟨(valid q (sub hq)).2.1,
      Nat.mem_primeFactors.mpr ⟨(valid q (sub hq)).1,qd,by omega⟩⟩
    have wn : W.Nonempty := ⟨q,wmem⟩
    have subW : W⊆(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K := by
      intro x hx
      obtain ⟨hne,hf⟩:=mem_erase.mp hx
      have d:=Nat.dvd_of_mem_primeFactors hf
      have hk: x∈K := (support p hp).2 x (Nat.prime_of_mem_primeFactors hf) hne d
      exact mem_filter.mpr ⟨hk,unused p hp x hk d⟩
    have form := powers_form vu.1 vu.2.1 (fun u pu u2 ud => by
      by_cases h3:u=3
      · subst u; exact False.elim (pk (paid p pq ud))
      · exact square p pq u pu u2 h3 ud)
    change p+1=2^(p+1).factorization 2*(∏q∈W,q) at form
    have mk := W.min'_mem wn
    have fr := sizes _ (subW mk)
    refine ⟨_,subW mk,Nat.dvd_of_mem_primeFactors (mem_of_mem_erase mk),?_⟩
    by_contra! lt
    have prodPositive : 0<∏q∈W,q := prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)).pos)
    have bpow := Nat.mul_le_mul_left (2^(p+1).factorization 2) (show 1≤∏q∈W,q by omega)
    simp only [Nat.mul_one] at bpow
    have ep : (p+1).factorization 2<32 := by
      by_contra! hh
      have z := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hh
      omega
    have res := cert W (mem_powerset.mpr subW) wn ⟨_,ep⟩
    change f (W.min' wn)≤2^(p+1).factorization 2*(∏q∈W,q)-1 ∨ _ at res
    have eq : 2^(p+1).factorization 2*(∏q∈W,q)-1=p := by omega
    simp only [eq] at res
    have rem := ok p r
    have nzero : p%3≠0 := by
      intro h
      exact vu.2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three vu.1).mp (Nat.dvd_of_mod_eq_zero h)).symm
    have no3 : ¬3∣p+1 := fun h => pk (paid p pq h)
    have residue : p%3=1 := by omega
    rcases res with v|v|v|v|v|v
    · omega
    · exact rem.1 v
    · exact rem.2.1 v
    · exact (not_lt_of_ge rem.2.2) v
    · exact v residue
    · exact v vu.1
  choose! g gr gd ge using resp
  have inj : Set.InjOn g ↑H := by
    intro x hx y hy eq
    exact uniq x hx y hy (g x) (mem_filter.mp (gr x hx)).1 (gd x hx) (eq ▸ gd y hy)
  have im : H.image g⊆(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K := by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hx
    exact gr p hp
  have hpBound : (∏p∈H,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)≤∏q∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f q) := by
    calc _ ≤ ∏p∈H,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f (g p)) := prod_le_prod
          (fun p hp => zero_le_one.trans (one_cap (lempr p hp).two_le))
          (fun p hp => cap_anti (sizes _ (gr p hp)).1 (ge p hp))
      _ = ∏x∈H.image g,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f x) := (prod_image (f:=fun x : ℕ => (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f x)) inj).symm
      _ ≤ _ := prod_le_prod_of_subset_of_one_le im
         (fun _ hx => zero_le_one.trans (one_cap (sizes _ (im hx)).1)) (fun _ hx _ => one_cap (sizes _ hx).1)
  let U := M.filter (fun p => p<2^29-1)
  let V := M.filter (fun p => ¬p<2^29-1)
  have sm : U⊆J := by
    intro p hp
    obtain ⟨hm,lt⟩:=mem_filter.mp hp
    obtain ⟨e,eq⟩:=mp p hm
    have h:=mers p (small_mersenne (valid p (mem_sdiff.mp (subM hm)).1).1 eq lt)
    have rest:=ok p (subM hm)
    exact ((h.resolve_left rest.1).resolve_left rest.2.1).resolve_right (not_lt_of_ge rest.2.2)
  have hU := prod_le_prod_of_subset_of_one_le (f:=(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1))) sm
    (fun _ hx => zero_le_one.trans (one_cap (Jpos _ (sm hx)))) (fun _ hx _ => one_cap (Jpos _ hx))
  have hV := tail_bound V.card V (2^29-1) rfl (by decide)
    (fun p hp => by have := (mem_filter.mp hp).2; omega)
    (fun p hp q hq lt => by
      obtain ⟨e,he⟩:=mp p (mem_filter.mp hp).1
      obtain ⟨d,hd⟩:=mp q (mem_filter.mp hq).1
      have ed : e<d := by
        by_contra! h
        have pr := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) h
        omega
      have fit := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show e+1≤d by omega)
      rw [pow_succ] at fit
      omega)
  have tiny : (∏p∈V,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)≤(536870912/536870908:ℚ) := by
    exact hV.trans (by norm_num)
  have msplit : (∏p∈U,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(∏p∈V,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)=∏p∈M,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_filter_mul_prod_filter_not _ _ _
  have mpos : 0≤∏p∈V,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM (mem_filter.mp hp).1)).1).1.two_le))
  have jp : 0≤∏p∈J,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_nonneg (fun p hp => zero_le_one.trans (one_cap (Jpos p hp)))
  have mB := mul_le_mul hU tiny mpos jp
  rw [msplit] at mB
  have zeroM : 0≤∏p∈M,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM hp)).1).1.two_le))
  have zeroRoots : 0≤∏p∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f p) := prod_nonneg (fun p hp => zero_le_one.trans (one_cap (sizes p hp).1))
  exact estimate.trans (mul_le_mul_of_nonneg_left (mul_le_mul hpBound mB zeroM zeroRoots)
    (prod_nonneg fun p hp => by positivity))

end E5RemainderLeaves


namespace E5RemainderLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_le_B B_step two_mul_le path_bound exists_child two_pow_of_no_odd_prime tail_bound)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem multi_remainder {Q K : Finset ℕ} (sub : K⊆Q)
    (valid : ∀ p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (closed : ∀ p∈Q,∀ q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀ q∈Q,∀ p∈Q,∀ x∈Q,q∣p+1 → q∣x+1 → p=x) :
    ∃ H M : Finset ℕ, H⊆Q\K ∧ M⊆Q\K ∧
      (∀ p∈H,(∃ q∈insert 3 K,q∣p+1) ∧ ∀ q,q.Prime → q≠2 → q∣p+1 → q∈insert 3 K) ∧
      (∀ p∈M,∃ e : ℕ,p+1=2^e) ∧
      (∀ p∈H,∀ r∈H,∀ q∈K,q∣p+1 → q∣r+1 → p=r) ∧
      (∀ p∈H,∀ q∈K,q∣p+1 → ∀ r∈K,¬q∣r+1) ∧
      (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q ≤ (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*((∏p∈H,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(∏p∈M,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)) := by
  classical
  let R := Q\K
  let N := insert 3 K
  obtain ⟨g,hg⟩ := exists_child N
  let L := R.filter (fun p => g p∉R)
  let F := fun p : ℕ => ∃ q∈insert 3 K,q∣p+1
  let H := L.filter F
  let M := L.filter (fun p => ¬F p)
  have hL : L⊆R := filter_subset _ _
  have hH : H⊆R := (filter_subset _ _).trans hL
  have hM : M⊆R := (filter_subset _ _).trans hL
  have rQ : R⊆Q := sdiff_subset
  have path : (∏p∈R,(1+1/(p:ℚ)))≤∏p∈L,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := by
    apply path_bound g (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) R.card R rfl
    · intro p hp; exact (valid p (rQ hp)).1.pos
    · intro p hp hc
      have hh := two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1
      have := (valid _ (rQ hc)).1.two_le
      omega
    · intro p hp x hx hc eq
      exact unique _ (rQ hc) p (rQ hp) x (rQ hx) (hg p).1 (eq ▸ (hg x).1)
    · intro p hp; exact one_add_le_B (valid p (rQ hp)).1.two_le
    · intro p hp hc
      exact B_step (valid _ (rQ hc)).1.two_le (two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1)
  have support (p : ℕ) (hp : p∈L) (q : ℕ) (pr : q.Prime) (q2 : q≠2) (hd : q∣p+1) : q∈insert 3 K := by
    obtain ⟨hpR, hout⟩ := mem_filter.mp hp
    have he : g p=1 := by
      by_contra hn
      obtain ⟨gp,g2,gn⟩ := (hg p).2.2.1 hn
      have sep : g p≠3 ∧ g p∉K := by simpa [N] using gn
      exact hout (mem_sdiff.mpr ⟨closed p (rQ hpR) _ gp g2 sep.1 (hg p).1,sep.2⟩)
    exact (hg p).2.1 he q pr q2 hd
  have hr (p : ℕ) (hp : p∈M) : ∃ e : ℕ,p+1=2^e := by
    obtain ⟨pl,no⟩:=mem_filter.mp hp
    apply two_pow_of_no_odd_prime
    intro c pr c2 d
    exact no ⟨c,support p pl c pr c2 d,d⟩
  refine ⟨H,M,hH,hM,?_,hr,?_,?_,?_⟩
  · intro p hp
    exact ⟨(mem_filter.mp hp).2,support p (mem_filter.mp hp).1⟩
  · intro p hp r hr q hq dp dr
    exact unique q (sub hq) p (rQ (hH hp)) r (rQ (hH hr)) dp dr
  · intro p hp q hq hd r hkr d
    have eq := unique q (sub hq) p (rQ (hH hp)) r (sub hkr) hd d
    exact (mem_sdiff.mp (hH hp)).2 (eq ▸ hkr)
  · have ident : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) R=∏p∈R,(1+1/(p:ℚ)) := by
      apply prod_congr rfl
      intro p hp
      have nz : (p:ℚ)≠0 := by exact_mod_cast (valid p (rQ hp)).1.ne_zero
      field_simp
    have split : (∏p∈H,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(∏p∈M,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)=∏p∈L,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_filter_mul_prod_filter_not _ _ _
    have mult : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) R*(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K=(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q := prod_sdiff sub
    rw [←mult,mul_comm ((fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) R),split,ident]
    exact mul_le_mul_of_nonneg_left path (prod_nonneg fun p hp => by positivity)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem multi_powers {p : ℕ} (pr : p.Prime) (ne : p≠2)
    (simplicity : ∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) :
    let W := ((p+1).primeFactors.erase 2).erase 3
    p+1=2^(p+1).factorization 2*3^(p+1).factorization 3*(∏q∈W,q) := by
  classical
  have pos : p+1≠0 := by omega
  have even : 2∣p+1 := by rcases pr.eq_two_or_odd with h|h; exact False.elim (ne h); omega
  let S := (p+1).primeFactors.erase 2
  let W := S.erase 3
  let f (q : ℕ) := q^(p+1).factorization q
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,pos⟩
  have all := Nat.prod_factorization_pow_eq_self pos
  rw [Finsupp.prod,Nat.support_factorization] at all
  have two := mul_prod_erase (p+1).primeFactors f h2
  change f 2*(∏q∈S,f q)=∏q∈(p+1).primeFactors,q^(p+1).factorization q at two
  rw [all] at two
  have three : f 3*(∏q∈W,f q)=∏q∈S,f q := by
    by_cases h3 : 3∈S
    · exact mul_prod_erase S f h3
    · have z : (p+1).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd (fun d =>
        h3 (mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d,pos⟩⟩))
      simp [f,W,erase_eq_of_notMem h3,z]
  have ww : (∏q∈W,f q)=∏q∈W,q := by
    apply prod_congr rfl
    intro q hq
    obtain ⟨q3,hS⟩ := mem_erase.mp hq
    obtain ⟨q2,hf⟩ := mem_erase.mp hS
    have qp := Nat.prime_of_mem_primeFactors hf
    have d := Nat.dvd_of_mem_primeFactors hf
    have lo := qp.factorization_pos_of_dvd pos d
    have hi : ¬2≤(p+1).factorization q := fun h => simplicity q qp q2 q3 d ((qp.pow_dvd_iff_le_factorization pos).2 h)
    have eq : (p+1).factorization q=1 := by omega
    simp [f,eq]
  rw [←three,ww] at two
  change p+1=f 2*f 3*(∏q∈W,q)
  simpa [mul_assoc] using two.symm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem multi_upper {Q K D J : Finset ℕ} {hi : ℚ} {t g : ℕ} (f : ℕ→ℕ)
    (sub : K⊆Q) (ban : Disjoint Q D)
    (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (budget : (∑p∈Q\K,(p+1).factorization 3)≤t)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀x∈Q,q∣p+1 → q∣x+1 → p=x)
    (square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1)
    (high : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q≤hi) (Jpos : ∀p∈J,2≤p)
    (sizes : ∀k∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,2≤f k ∧ f k≤2^30) (gsize : 2≤g ∧ g≤2^30)
    (mers : ∀p∈({3,7,31,127,8191,131071,524287}:Finset ℕ),p∈K ∨ p∈D ∨ p∈J ∨ hi<(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((p:ℚ)+1)/p))
    (cert : ∀W∈((fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K).powerset,∀c : Fin (t+1),∀e : Fin 32,
      let p:=2^e.val*3^c.val*(∏q∈W,q)-1
      (if wn : W.Nonempty then f (W.min' wn) else g)≤p ∨ (W=∅ ∧ c.val=0) ∨
      p∈K ∨ p∈D ∨ hi<(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((p:ℚ)+1)/p) ∨ ¬p.Prime) :
    (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q≤(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((∏q∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f q))*(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) g^t)*
      ((∏p∈J,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(536870912/536870908))) := by
  classical
  obtain ⟨H,M,subH,subM,support,mp,uniq,unused,estimate⟩ := multi_remainder sub valid closed unique
  have vpos (p : ℕ) (hp : p∈Q) := (valid p hp).1.pos
  have ok (p : ℕ) (hp : p∈Q\K) : p∉K ∧ p∉D ∧ (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((p:ℚ)+1)/p)≤hi := by
    obtain ⟨hq,hk⟩ := mem_sdiff.mp hp
    exact ⟨hk,fun h => disjoint_left.mp ban hq h,(base_product sub vpos hq hk).trans high⟩
  have lempr (p : ℕ) (hp : p∈H) : p.Prime := (valid p (mem_sdiff.mp (subH hp)).1).1
  let W (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3
  let v (p : ℕ) := (p+1).factorization 3
  have ws (p : ℕ) (hp : p∈H) : W p⊆(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K := by
    intro q hq
    obtain ⟨q3,h2⟩ := mem_erase.mp hq
    obtain ⟨q2,hf⟩ := mem_erase.mp h2
    have d := Nat.dvd_of_mem_primeFactors hf
    have hk := (mem_insert.mp ((support p hp).2 q (Nat.prime_of_mem_primeFactors hf) q2 d)).resolve_left q3
    exact mem_filter.mpr ⟨hk,unused p hp q hk d⟩
  have mixed (p : ℕ) (hp : p∈H) : (W p).Nonempty ∨ 0<v p := by
    obtain ⟨q,hq,div⟩ := (support p hp).1
    rcases mem_insert.mp hq with rfl|hk
    · exact Or.inr (Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) div)
    · have e := valid q (sub hk)
      exact Or.inl ⟨q,mem_erase.mpr ⟨e.2.2,mem_erase.mpr ⟨e.2.1,Nat.mem_primeFactors.mpr ⟨e.1,div,by omega⟩⟩⟩⟩
  have minimum (p : ℕ) (hp : p∈H) :
      (if wn : (W p).Nonempty then f ((W p).min' wn) else g)≤p := by
    let b := if wn : (W p).Nonempty then f ((W p).min' wn) else g
    have bs : b≤2^30 := by
      dsimp only [b]; split
      next wn => exact (sizes _ (ws p hp ((W p).min'_mem wn))).2
      next => exact gsize.2
    have rem := subH hp
    have pq := (mem_sdiff.mp rem).1
    have vp := valid p pq
    have cv : v p≤t := (single_le_sum (f:=v) (fun x _ => Nat.zero_le _) rem).trans budget
    have form := multi_powers vp.1 vp.2.1 (square p pq)
    change p+1=2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q) at form
    have posW : 0<∏q∈W p,q := prod_pos (fun q hq =>
      (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase hq))).pos)
    have hpower : 2^(p+1).factorization 2≤p+1 := by
      calc _ ≤ 2^(p+1).factorization 2*3^(v p) := Nat.le_mul_of_pos_right _ (by positivity : (0:ℕ)<3^(v p))
           _ ≤ 2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q) := Nat.le_mul_of_pos_right _ posW
           _ = _ := form.symm
    change b≤p
    by_contra! small
    have eBound : (p+1).factorization 2<32 := by
      by_contra! hh
      have h := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hh
      omega
    have h := cert (W p) (mem_powerset.mpr (ws p hp)) ⟨v p,by omega⟩ ⟨_,eBound⟩
    change b≤2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q)-1 ∨ _ at h
    have eq : 2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q)-1=p := by omega
    simp only [eq] at h
    rcases h with z|z|z|z|z|z
    · omega
    · have non := mixed p hp
      obtain ⟨noW,zero⟩ := z
      change v p=0 at zero
      exact non.elim (fun w => w.ne_empty noW) (fun vv => by omega)
    · exact (ok p rem).1 z
    · exact (ok p rem).2.1 z
    · exact (not_lt_of_ge (ok p rem).2.2) z
    · exact z vp.1
  let O := H.filter (fun p => (W p).Nonempty)
  let Vt := H.filter (fun p => ¬(W p).Nonempty)
  have sO : O⊆H := filter_subset _ _
  have sT : Vt⊆H := filter_subset _ _
  have rg (p : ℕ) (hp : p∈O) :
      ∃q∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,q∣p+1 ∧ f q≤p := by
    have wn := (mem_filter.mp hp).2
    have mem := (W p).min'_mem wn
    have lim := minimum p (sO hp)
    rw [dif_pos wn] at lim
    exact ⟨_,ws p (sO hp) mem,Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase mem)),lim⟩
  choose! code lab dvd thresh using rg
  have inj : Set.InjOn code ↑O := by
    intro x hx y hy eq
    exact uniq x (sO hx) y (sO hy) (code x) (mem_filter.mp (lab x hx)).1 (dvd x hx) (eq ▸ dvd y hy)
  have image_mem : O.image code⊆(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact lab q hq
  have aOrd : (∏p∈O,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)≤∏q∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f q) := by
    calc _ ≤ ∏p∈O,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f (code p)) := prod_le_prod
          (fun p hp => zero_le_one.trans (one_cap (lempr p (sO hp)).two_le))
          (fun p hp => cap_anti (sizes _ (lab p hp)).1 (thresh p hp))
         _ = ∏q∈O.image code,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f q) := (prod_image (f:=fun q : ℕ => (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f q)) inj).symm
         _ ≤ _ := prod_le_prod_of_subset_of_one_le image_mem
           (fun _ h => zero_le_one.trans (one_cap (sizes _ (image_mem h)).1))
           (fun _ h _ => one_cap (sizes _ h).1)
  have vt : Vt⊆Q\K := sT.trans subH
  have aT : (∏p∈Vt,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)≤(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) g^t := by
    have card : Vt.card≤t := by
      calc _ = ∑_∈Vt,(1:ℕ) := by simp
           _ ≤ ∑p∈Vt,v p := sum_le_sum (fun p hp => (mixed p (sT hp)).resolve_left (mem_filter.mp hp).2)
           _ ≤ ∑p∈Q\K,v p := sum_le_sum_of_subset_of_nonneg vt (fun _ _ _ => Nat.zero_le _)
           _ ≤ _ := budget
    calc _ ≤ ∏_∈Vt,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) g := prod_le_prod
           (fun p hp => zero_le_one.trans (one_cap (lempr p (sT hp)).two_le))
           (fun p hp => cap_anti gsize.1 (by simpa only [dif_neg (mem_filter.mp hp).2] using minimum p (sT hp)))
         _ = (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) g^Vt.card := by simp only [Finset.prod_const]
         _ ≤ _ := pow_le_pow_right₀ (one_cap gsize.1) card
  have op : 0≤∏q∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f q) := prod_nonneg (fun _ h => zero_le_one.trans (one_cap (sizes _ h).1))
  have tp : 0≤∏p∈Vt,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_nonneg (fun p h => zero_le_one.trans (one_cap (lempr p (sT h)).two_le))
  have hpBound := mul_le_mul aOrd aT tp op
  have st : (∏p∈O,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(∏p∈Vt,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)=∏p∈H,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_filter_mul_prod_filter_not _ _ _
  rw [st] at hpBound
  let U := M.filter (fun p => p<2^29-1)
  let V := M.filter (fun p => ¬p<2^29-1)
  have sm : U⊆J := by
    intro p hp
    obtain ⟨hm,lt⟩:=mem_filter.mp hp
    obtain ⟨e,eq⟩:=mp p hm
    have h:=mers p (small_mersenne (valid p (mem_sdiff.mp (subM hm)).1).1 eq lt)
    have rest:=ok p (subM hm)
    exact ((h.resolve_left rest.1).resolve_left rest.2.1).resolve_right (not_lt_of_ge rest.2.2)
  have hU := prod_le_prod_of_subset_of_one_le (f:=(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1))) sm
    (fun _ hx => zero_le_one.trans (one_cap (Jpos _ (sm hx)))) (fun _ hx _ => one_cap (Jpos _ hx))
  have hV := tail_bound V.card V (2^29-1) rfl (by decide)
    (fun p hp => by have := (mem_filter.mp hp).2; omega)
    (fun p hp q hq lt => by
      obtain ⟨e,he⟩:=mp p (mem_filter.mp hp).1
      obtain ⟨d,hd⟩:=mp q (mem_filter.mp hq).1
      have ed : e<d := by
        by_contra! h
        have pr := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) h
        omega
      have fit := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show e+1≤d by omega)
      rw [pow_succ] at fit
      omega)
  have tiny : (∏p∈V,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)≤(536870912/536870908:ℚ) := by
    exact hV.trans (by norm_num)
  have msplit : (∏p∈U,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(∏p∈V,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)=∏p∈M,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_filter_mul_prod_filter_not _ _ _
  have mpos : 0≤∏p∈V,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM (mem_filter.mp hp).1)).1).1.two_le))
  have jp : 0≤∏p∈J,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_nonneg (fun p hp => zero_le_one.trans (one_cap (Jpos p hp)))
  have mB := mul_le_mul hU tiny mpos jp
  rw [msplit] at mB
  have zeroM : 0≤∏p∈M,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM hp)).1).1.two_le))
  have zeroRoots : 0≤(∏q∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f q))*(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) g^t := mul_nonneg op (pow_nonneg (zero_le_one.trans (one_cap gsize.1)) _)
  exact estimate.trans (mul_le_mul_of_nonneg_left (mul_le_mul hpBound mB zeroM zeroRoots)
    (prod_nonneg fun p hp => by positivity))

end E5RemainderLeaves

namespace E11PrimeNumeric
open Finset E5RemainderLeaves



set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem low_node {Q K D : Finset ℕ} {v : ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤v) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50)))
    (sub : K⊆Q) (ban : Disjoint Q D)
    (J R factors : Finset ℕ) (t g z : ℕ) (f : ℕ→ℕ)
    (root : (fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K=R)
    (cost : (∑p∈K,(p+1).factorization 3)+t=v)
    (jpos : ∀p∈J,2≤p) (sz : ∀q∈R,2≤f q ∧ f q≤2^30) (gs : 2≤g ∧ g≤2^30)
    (ms : ∀p∈({3,7,31,127,8191,131071,524287}:Finset ℕ),p∈K ∨ p∈D ∨ p∈J ∨ (6561/4096+1/(2:ℚ)^50)<(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((p:ℚ)+1)/p))
    (zp : 0<z) (cut : (6561/4096+1/(2:ℚ)^50)<(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((z:ℚ)+1)/z))
    (cert : ∀W∈R.powerset,∀c : Fin (t+1),∀e : Fin 32,
      let p:=2^e.val*3^c.val*(∏q∈W,q)-1
      (if wn : W.Nonempty then f (W.min' wn) else g)≤p ∨ (W=∅ ∧ c.val=0) ∨
      p∈K ∨ p∈D ∨ (0<p ∧ p≤z) ∨ ∃d∈factors,1<d ∧ d<p ∧ d∣p)
    (gap : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((∏q∈R,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f q))*(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) g^t)*((∏p∈J,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(536870912/536870908)))<(6561/4096-1/(2:ℚ)^50)) :
    False := by
  have budget : (∑p∈Q\K,(p+1).factorization 3)≤t := by
    have dif : (∑p∈Q\K,(p+1).factorization 3)+(∑p∈K,(p+1).factorization 3)=∑p∈Q,(p+1).factorization 3 :=
      sum_sdiff sub
    have total := h.2.1
    omega
  have s : ∀q∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,2≤f q ∧ f q≤2^30 := root ▸ sz
  have ready := E5RemainderLeaves.multi_upper (K:=K) (D:=D) (J:=J) (hi:=(6561/4096+1/(2:ℚ)^50)) (t:=t) (g:=g)
    f sub ban h.1 budget h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2 jpos s gs ms (by
      rw [root]
      intro W hw c e
      let p := 2^e.val*3^c.val*(∏q∈W,q)-1
      rcases cert W hw c e with a|a|a|a|a|⟨d,_,above,below,dvd⟩
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl a))
      · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
      · apply Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cut.trans_le ?_)))))
        apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun x _ => by positivity))
        have hz : (0:ℚ)<z := by exact_mod_cast zp
        have hp : (0:ℚ)<p := by exact_mod_cast a.1
        apply (div_le_div_iff₀ hz hp).2
        have q : (p:ℚ)≤z := by exact_mod_cast a.2
        change ((z:ℚ)+1)*p≤((p:ℚ)+1)*z
        nlinarith only [q]
      · apply Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
        intro hp
        rcases (Nat.dvd_prime hp).mp dvd with d1|de <;> omega)
  rw [root] at ready
  exact (not_lt_of_ge h.2.2.2.2.2.1) (ready.trans_lt gap)

end E11PrimeNumeric

namespace ElevenEightFermat5Except19
open Finset E5RemainderLeaves E11PrimeNumeric

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n132 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,23,29,31,67,83,331,661} : Finset ℕ)) : False := by
  have n134 (inc : ({5,11,43,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,31,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,43,47} : Finset ℕ) ({2,3,5} : Finset ℕ)
      2 71 5 (fun q : ℕ => if q=5 then 59 else if q=43 then 78 else if q=47 then 78 else 2)
    all_goals decide +kernel
  have n135 (inc : ({5,11,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,31,47,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,43} : Finset ℕ) ({2,3,5} : Finset ℕ)
      3 53 5 (fun q : ℕ => if q=5 then 59 else if q=43 then 128 else 2)
    all_goals decide +kernel
  have n133 (inc : ({5,11,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,31,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n134 ?_ ban
      rw [show ({5,11,43,47} : Finset ℕ)=insert 47 ({5,11,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n135 inc
      rw [show ({3,7,17,19,23,29,31,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,7,17,19,23,29,31,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n136 (inc : ({5,11} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,31,43,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,11} : Finset ℕ) ({2,3,5} : Finset ℕ)
      3 47 4 (fun q : ℕ => if q=5 then 59 else if q=11 then 83 else 2)
    all_goals decide +kernel
  by_cases hQ : 43∈Q
  · apply n133 ?_ ban
    rw [show ({5,11,43} : Finset ℕ)=insert 43 ({5,11} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n136 inc
    rw [show ({3,7,17,19,23,29,31,43,67,83,331,661} : Finset ℕ)=insert 43 ({3,7,17,19,23,29,31,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n127 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,23,29,43,47,53,67,83,331,661} : Finset ℕ)) : False := by
  have n128 (inc : ({5,11,31,59} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,43,47,53,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,31,59} : Finset ℕ) ({2,3,5} : Finset ℕ)
      2 71 6 (fun q : ℕ => if q=11 then 84 else if q=31 then 61 else if q=59 then 84 else 2)
    all_goals decide +kernel
  have n130 (inc : ({5,11,31,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,43,47,53,59,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,11,61} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
      3 71 6 (fun q : ℕ => if q=5 then 79 else if q=11 then 131 else if q=61 then 158 else 2)
    all_goals decide +kernel
  have n131 (inc : ({5,11,31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,43,47,53,59,61,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,11,31} : Finset ℕ) ({2,3,5} : Finset ℕ)
      3 71 5 (fun q : ℕ => if q=5 then 79 else if q=11 then 91 else if q=31 then 91 else 2)
    all_goals decide +kernel
  have n129 (inc : ({5,11,31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,43,47,53,59,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 61∈Q
    · apply n130 ?_ ban
      rw [show ({5,11,31,61} : Finset ℕ)=insert 61 ({5,11,31} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n131 inc
      rw [show ({3,7,17,19,23,29,43,47,53,59,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,7,17,19,23,29,43,47,53,59,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 59∈Q
  · apply n128 ?_ ban
    rw [show ({5,11,31,59} : Finset ℕ)=insert 59 ({5,11,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n129 inc
    rw [show ({3,7,17,19,23,29,43,47,53,59,67,83,331,661} : Finset ℕ)=insert 59 ({3,7,17,19,23,29,43,47,53,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n126 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,31,53} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,23,29,43,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,11,31,53} : Finset ℕ) ({2,3} : Finset ℕ)
    0 2 6 (fun q : ℕ => if q=5 then 60 else if q=11 then 60 else if q=31 then 60 else if q=53 then 60 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n122 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,31,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,23,29,43,59,67,83,331,661} : Finset ℕ)) : False := by
  have n123 (inc : ({5,11,31,47,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,43,59,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,11,47,61} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
      2 71 7 (fun q : ℕ => if q=5 then 79 else if q=11 then 131 else if q=47 then 203 else if q=61 then 203 else 2)
    all_goals decide +kernel
  have n124 (inc : ({5,11,31,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,43,59,61,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,11,31,47} : Finset ℕ) ({2,3,5} : Finset ℕ)
      2 71 6 (fun q : ℕ => if q=5 then 79 else if q=11 then 117 else if q=31 then 117 else if q=47 then 117 else 2)
    all_goals decide +kernel
  by_cases hQ : 61∈Q
  · apply n123 ?_ ban
    rw [show ({5,11,31,47,61} : Finset ℕ)=insert 61 ({5,11,31,47} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n124 inc
    rw [show ({3,7,17,19,23,29,43,59,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,7,17,19,23,29,43,59,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n121 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,31,47,59} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,23,29,43,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,31,47,59} : Finset ℕ) ({2,3,5} : Finset ℕ)
    1 96 7 (fun q : ℕ => if q=11 then 96 else if q=31 then 61 else if q=47 then 96 else if q=59 then 96 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n117 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,31,43,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,23,29,47,53,59,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,43,61} : Finset ℕ) ({2,3,5} : Finset ℕ)
    3 107 7 (fun q : ℕ => if q=5 then 79 else if q=43 then 120 else if q=61 then 120 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n116 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,31,43,61,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,23,29,47,53,59,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,43,61,71} : Finset ℕ) ({2,3,5} : Finset ℕ)
    1 106 8 (fun q : ℕ => if q=5 then 79 else if q=43 then 106 else if q=61 then 106 else if q=71 then 106 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n112 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,23,29,47,53,67,83,331,661} : Finset ℕ)) : False := by
  have n113 (inc : ({5,11,31,43,59} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,47,53,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({31,43,59} : Finset ℕ) ({2,3,5} : Finset ℕ)
      2 71 7 (fun q : ℕ => if q=31 then 61 else if q=43 then 160 else if q=59 then 160 else 2)
    all_goals decide +kernel
  have n115 (inc : ({5,11,31,43,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,47,53,59,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 71∈Q
    · apply n116 h ?_ ban
      rw [show ({5,11,31,43,61,71} : Finset ℕ)=insert 71 ({5,11,31,43,61} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n117 h inc
      rw [show ({3,7,17,19,23,29,47,53,59,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,7,17,19,23,29,47,53,59,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n118 (inc : ({5,11,31,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,47,53,59,61,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,31,43} : Finset ℕ) ({2,3,5} : Finset ℕ)
      3 71 6 (fun q : ℕ => if q=5 then 79 else if q=31 then 189 else if q=43 then 189 else 2)
    all_goals decide +kernel
  have n114 (inc : ({5,11,31,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,47,53,59,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 61∈Q
    · apply n115 ?_ ban
      rw [show ({5,11,31,43,61} : Finset ℕ)=insert 61 ({5,11,31,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n118 inc
      rw [show ({3,7,17,19,23,29,47,53,59,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,7,17,19,23,29,47,53,59,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 59∈Q
  · apply n113 ?_ ban
    rw [show ({5,11,31,43,59} : Finset ℕ)=insert 59 ({5,11,31,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n114 inc
    rw [show ({3,7,17,19,23,29,47,53,59,67,83,331,661} : Finset ℕ)=insert 59 ({3,7,17,19,23,29,47,53,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n111 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,31,43,53} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,23,29,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,31,43,53} : Finset ℕ) ({2,3} : Finset ℕ)
    0 2 7 (fun q : ℕ => if q=5 then 76 else if q=31 then 61 else if q=43 then 76 else if q=53 then 76 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n105 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,31,43,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,23,29,59,67,83,331,661} : Finset ℕ)) : False := by
  have n107 (inc : ({5,11,31,43,47,61,71} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,59,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,43,47,61,71} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
      0 2 9 (fun q : ℕ => if q=5 then 79 else if q=43 then 147 else if q=47 then 147 else if q=61 then 147 else if q=71 then 147 else 2)
    all_goals decide +kernel
  have n108 (inc : ({5,11,31,43,47,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,59,67,71,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,43,47,61} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
      2 147 8 (fun q : ℕ => if q=5 then 79 else if q=43 then 147 else if q=47 then 147 else if q=61 then 147 else 2)
    all_goals decide +kernel
  have n106 (inc : ({5,11,31,43,47,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,59,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 71∈Q
    · apply n107 ?_ ban
      rw [show ({5,11,31,43,47,61,71} : Finset ℕ)=insert 71 ({5,11,31,43,47,61} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n108 inc
      rw [show ({3,7,17,19,23,29,59,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,7,17,19,23,29,59,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n109 (inc : ({5,11,31,43,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,59,61,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,31,43,47} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
      2 71 7 (fun q : ℕ => if q=5 then 79 else if q=31 then 212 else if q=43 then 212 else if q=47 then 212 else 2)
    all_goals decide +kernel
  by_cases hQ : 61∈Q
  · apply n106 ?_ ban
    rw [show ({5,11,31,43,47,61} : Finset ℕ)=insert 61 ({5,11,31,43,47} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n109 inc
    rw [show ({3,7,17,19,23,29,59,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,7,17,19,23,29,59,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n104 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,31,43,47,59} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,23,29,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({31,43,47,59} : Finset ℕ) ({2,3,5} : Finset ℕ)
    1 133 8 (fun q : ℕ => if q=31 then 61 else if q=43 then 133 else if q=47 then 133 else if q=59 then 133 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n101 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,23,29,67,83,331,661} : Finset ℕ)) : False := by
  have n103 (inc : ({5,11,31,43,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 59∈Q
    · apply n104 h ?_ ban
      rw [show ({5,11,31,43,47,59} : Finset ℕ)=insert 59 ({5,11,31,43,47} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n105 h inc
      rw [show ({3,7,17,19,23,29,59,67,83,331,661} : Finset ℕ)=insert 59 ({3,7,17,19,23,29,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n110 (inc : ({5,11,31,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,47,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 53∈Q
    · apply n111 h ?_ ban
      rw [show ({5,11,31,43,53} : Finset ℕ)=insert 53 ({5,11,31,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n112 h inc
      rw [show ({3,7,17,19,23,29,47,53,67,83,331,661} : Finset ℕ)=insert 53 ({3,7,17,19,23,29,47,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n102 (inc : ({5,11,31,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n103 ?_ ban
      rw [show ({5,11,31,43,47} : Finset ℕ)=insert 47 ({5,11,31,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n110 inc
      rw [show ({3,7,17,19,23,29,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,7,17,19,23,29,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n120 (inc : ({5,11,31,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,43,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 59∈Q
    · apply n121 h ?_ ban
      rw [show ({5,11,31,47,59} : Finset ℕ)=insert 59 ({5,11,31,47} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n122 h inc
      rw [show ({3,7,17,19,23,29,43,59,67,83,331,661} : Finset ℕ)=insert 59 ({3,7,17,19,23,29,43,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n125 (inc : ({5,11,31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,43,47,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 53∈Q
    · apply n126 h ?_ ban
      rw [show ({5,11,31,53} : Finset ℕ)=insert 53 ({5,11,31} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n127 h inc
      rw [show ({3,7,17,19,23,29,43,47,53,67,83,331,661} : Finset ℕ)=insert 53 ({3,7,17,19,23,29,43,47,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n119 (inc : ({5,11,31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,43,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n120 ?_ ban
      rw [show ({5,11,31,47} : Finset ℕ)=insert 47 ({5,11,31} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n125 inc
      rw [show ({3,7,17,19,23,29,43,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,7,17,19,23,29,43,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 43∈Q
  · apply n102 ?_ ban
    rw [show ({5,11,31,43} : Finset ℕ)=insert 43 ({5,11,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n119 inc
    rw [show ({3,7,17,19,23,29,43,67,83,331,661} : Finset ℕ)=insert 43 ({3,7,17,19,23,29,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n99 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,29} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,23,31,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,29} : Finset ℕ) ({2,3,5} : Finset ℕ)
    2 47 5 (fun q : ℕ => if q=11 then 43 else if q=29 then 99 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n95 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,29,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,23,47,61,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({29,31,43} : Finset ℕ) ({2,3,5} : Finset ℕ)
    2 71 8 (fun q : ℕ => if q=29 then 148 else if q=31 then 148 else if q=43 then 148 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n94 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,29,31,43,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,23,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({29,43,61} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    2 71 9 (fun q : ℕ => if q=29 then 173 else if q=43 then 257 else if q=61 then 385 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n90 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,29,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,23,67,83,331,661} : Finset ℕ)) : False := by
  have n92 (inc : ({5,11,29,31,43,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({29,31,43,47} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
      1 190 10 (fun q : ℕ => if q=29 then 173 else if q=31 then 61 else if q=43 then 190 else if q=47 then 190 else 2)
    all_goals decide +kernel
  have n93 (inc : ({5,11,29,31,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,47,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 61∈Q
    · apply n94 h ?_ ban
      rw [show ({5,11,29,31,43,61} : Finset ℕ)=insert 61 ({5,11,29,31,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n95 h inc
      rw [show ({3,7,17,19,23,47,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,7,17,19,23,47,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n91 (inc : ({5,11,29,31,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n92 ?_ ban
      rw [show ({5,11,29,31,43,47} : Finset ℕ)=insert 47 ({5,11,29,31,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n93 inc
      rw [show ({3,7,17,19,23,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,7,17,19,23,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n97 (inc : ({5,11,29,31,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,43,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,29,31,47} : Finset ℕ) ({2,3,5} : Finset ℕ)
      1 121 8 (fun q : ℕ => if q=11 then 121 else if q=29 then 121 else if q=31 then 61 else if q=47 then 121 else 2)
    all_goals decide +kernel
  have n98 (inc : ({5,11,29,31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,43,47,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,29,31} : Finset ℕ) ({2,3,5} : Finset ℕ)
      2 71 6 (fun q : ℕ => if q=11 then 130 else if q=29 then 130 else if q=31 then 61 else 2)
    all_goals decide +kernel
  have n96 (inc : ({5,11,29,31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,43,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n97 ?_ ban
      rw [show ({5,11,29,31,47} : Finset ℕ)=insert 47 ({5,11,29,31} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n98 inc
      rw [show ({3,7,17,19,23,43,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,7,17,19,23,43,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 43∈Q
  · apply n91 ?_ ban
    rw [show ({5,11,29,31,43} : Finset ℕ)=insert 43 ({5,11,29,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n96 inc
    rw [show ({3,7,17,19,23,43,67,83,331,661} : Finset ℕ)=insert 43 ({3,7,17,19,23,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n81 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,29,31,67,83,331,661} : Finset ℕ)) : False := by
  have n83 (inc : ({5,11,23,43,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,31,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,23,43,47} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
      1 123 8 (fun q : ℕ => if q=5 then 59 else if q=23 then 123 else if q=43 then 123 else if q=47 then 123 else 2)
    all_goals decide +kernel
  have n84 (inc : ({5,11,23,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,31,47,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,23,43} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
      2 71 6 (fun q : ℕ => if q=5 then 59 else if q=23 then 134 else if q=43 then 134 else 2)
    all_goals decide +kernel
  have n82 (inc : ({5,11,23,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,31,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n83 ?_ ban
      rw [show ({5,11,23,43,47} : Finset ℕ)=insert 47 ({5,11,23,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n84 inc
      rw [show ({3,7,17,19,29,31,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,7,17,19,29,31,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n86 (inc : ({5,11,23,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,31,43,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,11,23,47} : Finset ℕ) ({2,3,5} : Finset ℕ)
      1 91 6 (fun q : ℕ => if q=5 then 59 else if q=11 then 91 else if q=23 then 91 else if q=47 then 91 else 2)
    all_goals decide +kernel
  have n87 (inc : ({5,11,23} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,31,43,47,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,11,23} : Finset ℕ) ({2,3,5} : Finset ℕ)
      2 71 5 (fun q : ℕ => if q=5 then 59 else if q=11 then 76 else if q=23 then 76 else 2)
    all_goals decide +kernel
  have n85 (inc : ({5,11,23} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,31,43,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n86 ?_ ban
      rw [show ({5,11,23,47} : Finset ℕ)=insert 47 ({5,11,23} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n87 inc
      rw [show ({3,7,17,19,29,31,43,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,7,17,19,29,31,43,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 43∈Q
  · apply n82 ?_ ban
    rw [show ({5,11,23,43} : Finset ℕ)=insert 43 ({5,11,23} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n85 inc
    rw [show ({3,7,17,19,29,31,43,67,83,331,661} : Finset ℕ)=insert 43 ({3,7,17,19,29,31,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n74 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,29,43,47,59,67,83,331,661} : Finset ℕ)) : False := by
  have n76 (inc : ({5,11,23,31,61,71} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,43,47,59,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,11,23,61,71} : Finset ℕ) ({2,3,7,11} : Finset ℕ)
      0 2 9 (fun q : ℕ => if q=5 then 79 else if q=11 then 144 else if q=23 then 144 else if q=61 then 144 else if q=71 then 144 else 2)
    all_goals decide +kernel
  have n77 (inc : ({5,11,23,31,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,43,47,59,67,71,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,11,23,61} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      2 150 8 (fun q : ℕ => if q=5 then 79 else if q=11 then 131 else if q=23 then 137 else if q=61 then 150 else 2)
    all_goals decide +kernel
  have n75 (inc : ({5,11,23,31,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,43,47,59,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 71∈Q
    · apply n76 ?_ ban
      rw [show ({5,11,23,31,61,71} : Finset ℕ)=insert 71 ({5,11,23,31,61} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n77 inc
      rw [show ({3,7,17,19,29,43,47,59,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,7,17,19,29,43,47,59,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n79 (inc : ({5,11,23,31,71} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,43,47,59,61,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,11,23,31,71} : Finset ℕ) ({2,3,7} : Finset ℕ)
      0 2 8 (fun q : ℕ => if q=5 then 79 else if q=11 then 111 else if q=23 then 111 else if q=31 then 111 else if q=71 then 111 else 2)
    all_goals decide +kernel
  have n80 (inc : ({5,11,23,31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,43,47,59,61,67,71,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,11,23,31} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
      2 117 7 (fun q : ℕ => if q=5 then 79 else if q=11 then 117 else if q=23 then 117 else if q=31 then 117 else 2)
    all_goals decide +kernel
  have n78 (inc : ({5,11,23,31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,43,47,59,61,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 71∈Q
    · apply n79 ?_ ban
      rw [show ({5,11,23,31,71} : Finset ℕ)=insert 71 ({5,11,23,31} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n80 inc
      rw [show ({3,7,17,19,29,43,47,59,61,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,7,17,19,29,43,47,59,61,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 61∈Q
  · apply n75 ?_ ban
    rw [show ({5,11,23,31,61} : Finset ℕ)=insert 61 ({5,11,23,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n78 inc
    rw [show ({3,7,17,19,29,43,47,59,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,7,17,19,29,43,47,59,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n73 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,31,59} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,29,43,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,23,31,59} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
    1 130 8 (fun q : ℕ => if q=11 then 130 else if q=23 then 130 else if q=31 then 61 else if q=59 then 130 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n69 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,31,47,61,79} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,29,43,59,67,83,127,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({11,23,47,61,79} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    1 173 12 (fun q : ℕ => if q=11 then 131 else if q=23 then 137 else if q=47 then 173 else if q=61 then 173 else if q=79 then 157 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n68 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,31,47,61,79,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,29,43,59,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({11,23,47,61,79,127} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    1 191 13 (fun q : ℕ => if q=11 then 131 else if q=23 then 137 else if q=47 then 281 else if q=61 then 431 else if q=79 then 157 else if q=127 then 431 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n65 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,31,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,29,43,59,67,83,331,661} : Finset ℕ)) : False := by
  have n67 (inc : ({5,11,23,31,47,61,79} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,43,59,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 127∈Q
    · apply n68 h ?_ ban
      rw [show ({5,11,23,31,47,61,79,127} : Finset ℕ)=insert 127 ({5,11,23,31,47,61,79} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n69 h inc
      rw [show ({3,7,17,19,29,43,59,67,83,127,331,661} : Finset ℕ)=insert 127 ({3,7,17,19,29,43,59,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n70 (inc : ({5,11,23,31,47,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,43,59,67,79,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,11,23,47,61} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      1 191 10 (fun q : ℕ => if q=5 then 109 else if q=11 then 131 else if q=23 then 137 else if q=47 then 259 else if q=61 then 259 else 2)
    all_goals decide +kernel
  have n66 (inc : ({5,11,23,31,47,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,43,59,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 79∈Q
    · apply n67 ?_ ban
      rw [show ({5,11,23,31,47,61,79} : Finset ℕ)=insert 79 ({5,11,23,31,47,61} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n70 inc
      rw [show ({3,7,17,19,29,43,59,67,79,83,331,661} : Finset ℕ)=insert 79 ({3,7,17,19,29,43,59,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n71 (inc : ({5,11,23,31,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,43,59,61,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,11,23,31,47} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
      1 171 8 (fun q : ℕ => if q=5 then 79 else if q=11 then 131 else if q=23 then 137 else if q=31 then 171 else if q=47 then 171 else 2)
    all_goals decide +kernel
  by_cases hQ : 61∈Q
  · apply n66 ?_ ban
    rw [show ({5,11,23,31,47,61} : Finset ℕ)=insert 61 ({5,11,23,31,47} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n71 inc
    rw [show ({3,7,17,19,29,43,59,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,7,17,19,29,43,59,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n64 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,31,47,59} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,29,43,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,23,31,47,59} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    0 2 10 (fun q : ℕ => if q=11 then 196 else if q=23 then 196 else if q=31 then 61 else if q=47 then 196 else if q=59 then 196 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n58 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,31,43,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,29,47,59,67,71,79,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,23,43,61} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    2 191 10 (fun q : ℕ => if q=5 then 89 else if q=23 then 137 else if q=43 then 257 else if q=61 then 311 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n55 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,31,43,61,79} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,29,47,59,67,71,83,331,661} : Finset ℕ)) : False := by
  have n56 (inc : ({5,11,23,31,43,61,79,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,47,59,67,71,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,61,79,127} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      2 191 14 (fun q : ℕ => if q=23 then 137 else if q=43 then 257 else if q=61 then 349 else if q=79 then 157 else if q=127 then 349 else 2)
    all_goals decide +kernel
  have n57 (inc : ({5,11,23,31,43,61,79} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,47,59,67,71,83,127,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,61,79} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      2 167 12 (fun q : ℕ => if q=23 then 137 else if q=43 then 167 else if q=61 then 167 else if q=79 then 157 else 2)
    all_goals decide +kernel
  by_cases hQ : 127∈Q
  · apply n56 ?_ ban
    rw [show ({5,11,23,31,43,61,79,127} : Finset ℕ)=insert 127 ({5,11,23,31,43,61,79} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n57 inc
    rw [show ({3,7,17,19,29,47,59,67,71,83,127,331,661} : Finset ℕ)=insert 127 ({3,7,17,19,29,47,59,67,71,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n51 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,29,47,59,67,83,331,661} : Finset ℕ)) : False := by
  have n53 (inc : ({5,11,23,31,43,61,71} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,47,59,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,23,43,61,71} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      0 2 12 (fun q : ℕ => if q=5 then 79 else if q=23 then 243 else if q=43 then 243 else if q=61 then 243 else if q=71 then 243 else 2)
    all_goals decide +kernel
  have n54 (inc : ({5,11,23,31,43,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,47,59,67,71,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 79∈Q
    · apply n55 h ?_ ban
      rw [show ({5,11,23,31,43,61,79} : Finset ℕ)=insert 79 ({5,11,23,31,43,61} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n58 h inc
      rw [show ({3,7,17,19,29,47,59,67,71,79,83,331,661} : Finset ℕ)=insert 79 ({3,7,17,19,29,47,59,67,71,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n52 (inc : ({5,11,23,31,43,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,47,59,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 71∈Q
    · apply n53 ?_ ban
      rw [show ({5,11,23,31,43,61,71} : Finset ℕ)=insert 71 ({5,11,23,31,43,61} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n54 inc
      rw [show ({3,7,17,19,29,47,59,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,7,17,19,29,47,59,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n60 (inc : ({5,11,23,31,43,71} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,47,59,61,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,23,31,43,71} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
      0 2 10 (fun q : ℕ => if q=5 then 79 else if q=23 then 163 else if q=31 then 163 else if q=43 then 163 else if q=71 then 163 else 2)
    all_goals decide +kernel
  have n61 (inc : ({5,11,23,31,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,47,59,61,67,71,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,23,31,43} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      2 165 9 (fun q : ℕ => if q=5 then 79 else if q=23 then 137 else if q=31 then 165 else if q=43 then 165 else 2)
    all_goals decide +kernel
  have n59 (inc : ({5,11,23,31,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,47,59,61,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 71∈Q
    · apply n60 ?_ ban
      rw [show ({5,11,23,31,43,71} : Finset ℕ)=insert 71 ({5,11,23,31,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n61 inc
      rw [show ({3,7,17,19,29,47,59,61,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,7,17,19,29,47,59,61,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 61∈Q
  · apply n52 ?_ ban
    rw [show ({5,11,23,31,43,61} : Finset ℕ)=insert 61 ({5,11,23,31,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n59 inc
    rw [show ({3,7,17,19,29,47,59,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,7,17,19,29,47,59,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n50 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,31,43,59} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,29,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({23,31,43,59} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
    1 191 10 (fun q : ℕ => if q=23 then 137 else if q=31 then 61 else if q=43 then 257 else if q=59 then 332 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n47 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,31,43,47,79} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,29,59,61,67,83,127,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,31,43,47,79} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
    1 185 13 (fun q : ℕ => if q=23 then 137 else if q=31 then 185 else if q=43 then 185 else if q=47 then 185 else if q=79 then 157 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n46 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,31,43,47,79,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,29,59,61,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,31,43,47,79,127} : Finset ℕ) ({2,3,5,7,11,13} : Finset ℕ)
    1 191 15 (fun q : ℕ => if q=23 then 137 else if q=31 then 398 else if q=43 then 257 else if q=47 then 281 else if q=79 then 157 else if q=127 then 398 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n43 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,31,43,47,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,29,59,67,79,83,127,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({5,23,43,47,61} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    1 191 14 (fun q : ℕ => if q=5 then 192 else if q=23 then 137 else if q=43 then 192 else if q=47 then 192 else if q=61 then 192 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n42 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,31,43,47,61,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,29,59,67,79,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({5,23,43,47,61,127} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    1 191 16 (fun q : ℕ => if q=5 then 229 else if q=23 then 137 else if q=43 then 257 else if q=47 then 281 else if q=61 then 386 else if q=127 then 386 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n38 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,31,43,47,61,79} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,29,59,67,83,127,331,661} : Finset ℕ)) : False := by
  have n39 (inc : ({5,11,23,31,43,47,61,79,137} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,59,67,83,127,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({43,47,61,79,137} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
      0 2 20 (fun q : ℕ => if q=43 then 234 else if q=47 then 234 else if q=61 then 234 else if q=79 then 157 else if q=137 then 234 else 2)
    all_goals decide +kernel
  have n40 (inc : ({5,11,23,31,43,47,61,79} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,59,67,83,127,137,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,47,61,79} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      1 191 17 (fun q : ℕ => if q=23 then 257 else if q=43 then 257 else if q=47 then 257 else if q=61 then 257 else if q=79 then 157 else 2)
    all_goals decide +kernel
  by_cases hQ : 137∈Q
  · apply n39 ?_ ban
    rw [show ({5,11,23,31,43,47,61,79,137} : Finset ℕ)=insert 137 ({5,11,23,31,43,47,61,79} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n40 inc
    rw [show ({3,7,17,19,29,59,67,83,127,137,331,661} : Finset ℕ)=insert 137 ({3,7,17,19,29,59,67,83,127,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n36 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,31,43,47,61,79,127,157} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,29,59,67,83,137,191,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,47,61,127,157} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    1 383 24 (fun q : ℕ => if q=23 then 367 else if q=43 then 257 else if q=47 then 281 else if q=61 then 487 else if q=127 then 490 else if q=157 then 313 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n35 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,31,43,47,61,79,127,157,191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,29,59,67,83,137,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,47,61,127,157,191} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    0 2 27 (fun q : ℕ => if q=23 then 367 else if q=43 then 434 else if q=47 then 434 else if q=61 then 434 else if q=127 then 434 else if q=157 then 313 else if q=191 then 434 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n31 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,31,43,47,61,79,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,29,59,67,83,331,661} : Finset ℕ)) : False := by
  have n32 (inc : ({5,11,23,31,43,47,61,79,127,137} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,59,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({43,47,61,79,127,137} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      0 2 24 (fun q : ℕ => if q=43 then 378 else if q=47 then 378 else if q=61 then 378 else if q=79 then 157 else if q=127 then 378 else if q=137 then 378 else 2)
    all_goals decide +kernel
  have n34 (inc : ({5,11,23,31,43,47,61,79,127,157} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,59,67,83,137,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 191∈Q
    · apply n35 h ?_ ban
      rw [show ({5,11,23,31,43,47,61,79,127,157,191} : Finset ℕ)=insert 191 ({5,11,23,31,43,47,61,79,127,157} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n36 h inc
      rw [show ({3,7,17,19,29,59,67,83,137,191,331,661} : Finset ℕ)=insert 191 ({3,7,17,19,29,59,67,83,137,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n37 (inc : ({5,11,23,31,43,47,61,79,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,59,67,83,137,157,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,47,61,79,127} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      1 191 20 (fun q : ℕ => if q=23 then 367 else if q=43 then 257 else if q=47 then 281 else if q=61 then 383 else if q=79 then 383 else if q=127 then 383 else 2)
    all_goals decide +kernel
  have n33 (inc : ({5,11,23,31,43,47,61,79,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,59,67,83,137,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 157∈Q
    · apply n34 ?_ ban
      rw [show ({5,11,23,31,43,47,61,79,127,157} : Finset ℕ)=insert 157 ({5,11,23,31,43,47,61,79,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n37 inc
      rw [show ({3,7,17,19,29,59,67,83,137,157,331,661} : Finset ℕ)=insert 157 ({3,7,17,19,29,59,67,83,137,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 137∈Q
  · apply n32 ?_ ban
    rw [show ({5,11,23,31,43,47,61,79,127,137} : Finset ℕ)=insert 137 ({5,11,23,31,43,47,61,79,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n33 inc
    rw [show ({3,7,17,19,29,59,67,83,137,331,661} : Finset ℕ)=insert 137 ({3,7,17,19,29,59,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n28 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,31,43,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,29,59,67,83,331,661} : Finset ℕ)) : False := by
  have n30 (inc : ({5,11,23,31,43,47,61,79} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,59,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 127∈Q
    · apply n31 h ?_ ban
      rw [show ({5,11,23,31,43,47,61,79,127} : Finset ℕ)=insert 127 ({5,11,23,31,43,47,61,79} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n38 h inc
      rw [show ({3,7,17,19,29,59,67,83,127,331,661} : Finset ℕ)=insert 127 ({3,7,17,19,29,59,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n41 (inc : ({5,11,23,31,43,47,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,59,67,79,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 127∈Q
    · apply n42 h ?_ ban
      rw [show ({5,11,23,31,43,47,61,127} : Finset ℕ)=insert 127 ({5,11,23,31,43,47,61} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n43 h inc
      rw [show ({3,7,17,19,29,59,67,79,83,127,331,661} : Finset ℕ)=insert 127 ({3,7,17,19,29,59,67,79,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n29 (inc : ({5,11,23,31,43,47,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,59,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 79∈Q
    · apply n30 ?_ ban
      rw [show ({5,11,23,31,43,47,61,79} : Finset ℕ)=insert 79 ({5,11,23,31,43,47,61} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n41 inc
      rw [show ({3,7,17,19,29,59,67,79,83,331,661} : Finset ℕ)=insert 79 ({3,7,17,19,29,59,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n45 (inc : ({5,11,23,31,43,47,79} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,59,61,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 127∈Q
    · apply n46 h ?_ ban
      rw [show ({5,11,23,31,43,47,79,127} : Finset ℕ)=insert 127 ({5,11,23,31,43,47,79} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n47 h inc
      rw [show ({3,7,17,19,29,59,61,67,83,127,331,661} : Finset ℕ)=insert 127 ({3,7,17,19,29,59,61,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n48 (inc : ({5,11,23,31,43,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,59,61,67,79,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,23,31,43,47} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      1 190 11 (fun q : ℕ => if q=5 then 190 else if q=23 then 137 else if q=31 then 190 else if q=43 then 190 else if q=47 then 190 else 2)
    all_goals decide +kernel
  have n44 (inc : ({5,11,23,31,43,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,59,61,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 79∈Q
    · apply n45 ?_ ban
      rw [show ({5,11,23,31,43,47,79} : Finset ℕ)=insert 79 ({5,11,23,31,43,47} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n48 inc
      rw [show ({3,7,17,19,29,59,61,67,79,83,331,661} : Finset ℕ)=insert 79 ({3,7,17,19,29,59,61,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 61∈Q
  · apply n29 ?_ ban
    rw [show ({5,11,23,31,43,47,61} : Finset ℕ)=insert 61 ({5,11,23,31,43,47} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n44 inc
    rw [show ({3,7,17,19,29,59,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,7,17,19,29,59,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n27 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,31,43,47,59} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,29,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({23,31,43,47,59} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    0 2 14 (fun q : ℕ => if q=23 then 367 else if q=31 then 61 else if q=43 then 485 else if q=47 then 485 else if q=59 then 485 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n24 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,29,67,83,331,661} : Finset ℕ)) : False := by
  have n26 (inc : ({5,11,23,31,43,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 59∈Q
    · apply n27 h ?_ ban
      rw [show ({5,11,23,31,43,47,59} : Finset ℕ)=insert 59 ({5,11,23,31,43,47} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n28 h inc
      rw [show ({3,7,17,19,29,59,67,83,331,661} : Finset ℕ)=insert 59 ({3,7,17,19,29,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n49 (inc : ({5,11,23,31,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,47,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 59∈Q
    · apply n50 h ?_ ban
      rw [show ({5,11,23,31,43,59} : Finset ℕ)=insert 59 ({5,11,23,31,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n51 h inc
      rw [show ({3,7,17,19,29,47,59,67,83,331,661} : Finset ℕ)=insert 59 ({3,7,17,19,29,47,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n25 (inc : ({5,11,23,31,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n26 ?_ ban
      rw [show ({5,11,23,31,43,47} : Finset ℕ)=insert 47 ({5,11,23,31,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n49 inc
      rw [show ({3,7,17,19,29,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,7,17,19,29,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n63 (inc : ({5,11,23,31,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,43,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 59∈Q
    · apply n64 h ?_ ban
      rw [show ({5,11,23,31,47,59} : Finset ℕ)=insert 59 ({5,11,23,31,47} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n65 h inc
      rw [show ({3,7,17,19,29,43,59,67,83,331,661} : Finset ℕ)=insert 59 ({3,7,17,19,29,43,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n72 (inc : ({5,11,23,31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,43,47,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 59∈Q
    · apply n73 h ?_ ban
      rw [show ({5,11,23,31,59} : Finset ℕ)=insert 59 ({5,11,23,31} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n74 h inc
      rw [show ({3,7,17,19,29,43,47,59,67,83,331,661} : Finset ℕ)=insert 59 ({3,7,17,19,29,43,47,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n62 (inc : ({5,11,23,31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,43,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n63 ?_ ban
      rw [show ({5,11,23,31,47} : Finset ℕ)=insert 47 ({5,11,23,31} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n72 inc
      rw [show ({3,7,17,19,29,43,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,7,17,19,29,43,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 43∈Q
  · apply n25 ?_ ban
    rw [show ({5,11,23,31,43} : Finset ℕ)=insert 43 ({5,11,23,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n62 inc
    rw [show ({3,7,17,19,29,43,67,83,331,661} : Finset ℕ)=insert 43 ({3,7,17,19,29,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n20 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,29} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,31,67,83,331,661} : Finset ℕ)) : False := by
  have n21 (inc : ({5,11,23,29,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,31,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({23,29,43} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
      1 47 9 (fun q : ℕ => if q=23 then 137 else if q=29 then 138 else if q=43 then 138 else 2)
    all_goals decide +kernel
  have n22 (inc : ({5,11,23,29} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,31,43,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,23,29} : Finset ℕ) ({2,3,5} : Finset ℕ)
      1 47 7 (fun q : ℕ => if q=11 then 90 else if q=23 then 90 else if q=29 then 90 else 2)
    all_goals decide +kernel
  by_cases hQ : 43∈Q
  · apply n21 ?_ ban
    rw [show ({5,11,23,29,43} : Finset ℕ)=insert 43 ({5,11,23,29} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n22 inc
    rw [show ({3,7,17,19,31,43,67,83,331,661} : Finset ℕ)=insert 43 ({3,7,17,19,31,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n19 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,29,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,43,47,61,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,23,29,31} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
    1 129 10 (fun q : ℕ => if q=11 then 129 else if q=23 then 129 else if q=29 then 129 else if q=31 then 129 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n18 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,29,31,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,43,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,23,29,61} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    1 191 12 (fun q : ℕ => if q=11 then 131 else if q=23 then 137 else if q=29 then 173 else if q=61 then 213 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n14 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,29,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,47,61,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({23,29,31,43} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
    1 191 13 (fun q : ℕ => if q=23 then 137 else if q=29 then 173 else if q=31 then 223 else if q=43 then 223 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n9 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,29,31,43,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,47,67,83,331,661} : Finset ℕ)) : False := by
  have n11 (inc : ({5,11,23,29,31,43,61,127,137} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,47,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({29,43,61,127,137} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
      0 2 24 (fun q : ℕ => if q=29 then 257 else if q=43 then 257 else if q=61 then 257 else if q=127 then 257 else if q=137 then 257 else 2)
    all_goals decide +kernel
  have n12 (inc : ({5,11,23,29,31,43,61,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,47,67,83,137,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,29,43,61,127} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      1 191 21 (fun q : ℕ => if q=23 then 366 else if q=29 then 173 else if q=43 then 257 else if q=61 then 366 else if q=127 then 366 else 2)
    all_goals decide +kernel
  have n10 (inc : ({5,11,23,29,31,43,61,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,47,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 137∈Q
    · apply n11 ?_ ban
      rw [show ({5,11,23,29,31,43,61,127,137} : Finset ℕ)=insert 137 ({5,11,23,29,31,43,61,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n12 inc
      rw [show ({3,7,17,19,47,67,83,137,331,661} : Finset ℕ)=insert 137 ({3,7,17,19,47,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n13 (inc : ({5,11,23,29,31,43,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,47,67,83,127,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,29,43,61} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      1 191 17 (fun q : ℕ => if q=23 then 137 else if q=29 then 173 else if q=43 then 230 else if q=61 then 230 else 2)
    all_goals decide +kernel
  by_cases hQ : 127∈Q
  · apply n10 ?_ ban
    rw [show ({5,11,23,29,31,43,61,127} : Finset ℕ)=insert 127 ({5,11,23,29,31,43,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n13 inc
    rw [show ({3,7,17,19,47,67,83,127,331,661} : Finset ℕ)=insert 127 ({3,7,17,19,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n7 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,29,31,43,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,61,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({23,29,31,43,47} : Finset ℕ) ({2,3,5,7,11,13} : Finset ℕ)
    0 2 19 (fun q : ℕ => if q=23 then 299 else if q=29 then 299 else if q=31 then 299 else if q=43 then 299 else if q=47 then 299 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n6 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,29,31,43,47,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({23,29,43,47,61} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    0 2 29 (fun q : ℕ => if q=23 then 367 else if q=29 then 463 else if q=43 then 2721 else if q=47 then 751 else if q=61 then 487 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n3 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,29,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,67,83,331,661} : Finset ℕ)) : False := by
  have n5 (inc : ({5,11,23,29,31,43,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 61∈Q
    · apply n6 h ?_ ban
      rw [show ({5,11,23,29,31,43,47,61} : Finset ℕ)=insert 61 ({5,11,23,29,31,43,47} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n7 h inc
      rw [show ({3,7,17,19,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,7,17,19,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n8 (inc : ({5,11,23,29,31,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,47,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 61∈Q
    · apply n9 h ?_ ban
      rw [show ({5,11,23,29,31,43,61} : Finset ℕ)=insert 61 ({5,11,23,29,31,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n14 h inc
      rw [show ({3,7,17,19,47,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,7,17,19,47,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n4 (inc : ({5,11,23,29,31,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n5 ?_ ban
      rw [show ({5,11,23,29,31,43,47} : Finset ℕ)=insert 47 ({5,11,23,29,31,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n8 inc
      rw [show ({3,7,17,19,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,7,17,19,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n16 (inc : ({5,11,23,29,31,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,43,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,23,29,31,47} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      0 2 13 (fun q : ℕ => if q=11 then 338 else if q=23 then 338 else if q=29 then 338 else if q=31 then 61 else if q=47 then 338 else 2)
    all_goals decide +kernel
  have n17 (inc : ({5,11,23,29,31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,43,47,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 61∈Q
    · apply n18 h ?_ ban
      rw [show ({5,11,23,29,31,61} : Finset ℕ)=insert 61 ({5,11,23,29,31} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n19 h inc
      rw [show ({3,7,17,19,43,47,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,7,17,19,43,47,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n15 (inc : ({5,11,23,29,31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,43,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n16 ?_ ban
      rw [show ({5,11,23,29,31,47} : Finset ℕ)=insert 47 ({5,11,23,29,31} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n17 inc
      rw [show ({3,7,17,19,43,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,7,17,19,43,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 43∈Q
  · apply n4 ?_ ban
    rw [show ({5,11,23,29,31,43} : Finset ℕ)=insert 43 ({5,11,23,29,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n15 inc
    rw [show ({3,7,17,19,43,67,83,331,661} : Finset ℕ)=insert 43 ({3,7,17,19,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n0 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,67,83,331,661} : Finset ℕ)) : False := by
  have n2 (inc : ({5,11,23,29} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 31∈Q
    · apply n3 h ?_ ban
      rw [show ({5,11,23,29,31} : Finset ℕ)=insert 31 ({5,11,23,29} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n20 h inc
      rw [show ({3,7,17,19,31,67,83,331,661} : Finset ℕ)=insert 31 ({3,7,17,19,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n23 (inc : ({5,11,23} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 31∈Q
    · apply n24 h ?_ ban
      rw [show ({5,11,23,31} : Finset ℕ)=insert 31 ({5,11,23} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n81 h inc
      rw [show ({3,7,17,19,29,31,67,83,331,661} : Finset ℕ)=insert 31 ({3,7,17,19,29,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n1 (inc : ({5,11,23} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 29∈Q
    · apply n2 ?_ ban
      rw [show ({5,11,23,29} : Finset ℕ)=insert 29 ({5,11,23} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n23 inc
      rw [show ({3,7,17,19,29,67,83,331,661} : Finset ℕ)=insert 29 ({3,7,17,19,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n89 (inc : ({5,11,29} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 31∈Q
    · apply n90 h ?_ ban
      rw [show ({5,11,29,31} : Finset ℕ)=insert 31 ({5,11,29} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n99 h inc
      rw [show ({3,7,17,19,23,31,67,83,331,661} : Finset ℕ)=insert 31 ({3,7,17,19,23,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n100 (inc : ({5,11} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 31∈Q
    · apply n101 h ?_ ban
      rw [show ({5,11,31} : Finset ℕ)=insert 31 ({5,11} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n132 h inc
      rw [show ({3,7,17,19,23,29,31,67,83,331,661} : Finset ℕ)=insert 31 ({3,7,17,19,23,29,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n88 (inc : ({5,11} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 29∈Q
    · apply n89 ?_ ban
      rw [show ({5,11,29} : Finset ℕ)=insert 29 ({5,11} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n100 inc
      rw [show ({3,7,17,19,23,29,67,83,331,661} : Finset ℕ)=insert 29 ({3,7,17,19,23,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 23∈Q
  · apply n1 ?_ ban
    rw [show ({5,11,23} : Finset ℕ)=insert 23 ({5,11} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n88 inc
    rw [show ({3,7,17,19,23,67,83,331,661} : Finset ℕ)=insert 23 ({3,7,17,19,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exclusion {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50)))
    (inc : ({5,11} : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,7,17,19,67,83,331,661} : Finset ℕ)) : False := n0 h inc ban
end ElevenEightFermat5Except19


namespace ElevenEightFermat5Except31
open Finset E5RemainderLeaves E11PrimeNumeric

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n140 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,23,29,31,67,83,331,661} : Finset ℕ)) : False := by
  have n142 (inc : ({5,11,43,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,31,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,43,47} : Finset ℕ) ({2,3,5} : Finset ℕ)
      2 71 5 (fun q : ℕ => if q=5 then 59 else if q=43 then 78 else if q=47 then 78 else 2)
    all_goals decide +kernel
  have n143 (inc : ({5,11,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,31,47,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,43} : Finset ℕ) ({2,3,5} : Finset ℕ)
      3 53 5 (fun q : ℕ => if q=5 then 59 else if q=43 then 128 else 2)
    all_goals decide +kernel
  have n141 (inc : ({5,11,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,31,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n142 ?_ ban
      rw [show ({5,11,43,47} : Finset ℕ)=insert 47 ({5,11,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n143 inc
      rw [show ({3,7,17,19,23,29,31,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,7,17,19,23,29,31,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n144 (inc : ({5,11} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,29,31,43,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,11} : Finset ℕ) ({2,3,5} : Finset ℕ)
      3 47 4 (fun q : ℕ => if q=5 then 59 else if q=11 then 83 else 2)
    all_goals decide +kernel
  by_cases hQ : 43∈Q
  · apply n141 ?_ ban
    rw [show ({5,11,43} : Finset ℕ)=insert 43 ({5,11} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n144 inc
    rw [show ({3,7,17,19,23,29,31,43,67,83,331,661} : Finset ℕ)=insert 43 ({3,7,17,19,23,29,31,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n139 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,29} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,23,31,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,29} : Finset ℕ) ({2,3,5} : Finset ℕ)
    2 47 5 (fun q : ℕ => if q=11 then 43 else if q=29 then 99 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n131 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,29,31,67,83,331,661} : Finset ℕ)) : False := by
  have n133 (inc : ({5,11,23,43,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,31,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,23,43,47} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
      1 123 8 (fun q : ℕ => if q=5 then 59 else if q=23 then 123 else if q=43 then 123 else if q=47 then 123 else 2)
    all_goals decide +kernel
  have n134 (inc : ({5,11,23,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,31,47,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,23,43} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
      2 71 6 (fun q : ℕ => if q=5 then 59 else if q=23 then 134 else if q=43 then 134 else 2)
    all_goals decide +kernel
  have n132 (inc : ({5,11,23,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,31,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n133 ?_ ban
      rw [show ({5,11,23,43,47} : Finset ℕ)=insert 47 ({5,11,23,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n134 inc
      rw [show ({3,7,17,19,29,31,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,7,17,19,29,31,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n136 (inc : ({5,11,23,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,31,43,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,11,23,47} : Finset ℕ) ({2,3,5} : Finset ℕ)
      1 91 6 (fun q : ℕ => if q=5 then 59 else if q=11 then 91 else if q=23 then 91 else if q=47 then 91 else 2)
    all_goals decide +kernel
  have n137 (inc : ({5,11,23} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,31,43,47,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,11,23} : Finset ℕ) ({2,3,5} : Finset ℕ)
      2 71 5 (fun q : ℕ => if q=5 then 59 else if q=11 then 76 else if q=23 then 76 else 2)
    all_goals decide +kernel
  have n135 (inc : ({5,11,23} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,29,31,43,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n136 ?_ ban
      rw [show ({5,11,23,47} : Finset ℕ)=insert 47 ({5,11,23} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n137 inc
      rw [show ({3,7,17,19,29,31,43,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,7,17,19,29,31,43,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 43∈Q
  · apply n132 ?_ ban
    rw [show ({5,11,23,43} : Finset ℕ)=insert 43 ({5,11,23} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n135 inc
    rw [show ({3,7,17,19,29,31,43,67,83,331,661} : Finset ℕ)=insert 43 ({3,7,17,19,29,31,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n128 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,23,29} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,19,31,67,83,331,661} : Finset ℕ)) : False := by
  have n129 (inc : ({5,11,23,29,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,31,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({23,29,43} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
      1 47 9 (fun q : ℕ => if q=23 then 137 else if q=29 then 138 else if q=43 then 138 else 2)
    all_goals decide +kernel
  have n130 (inc : ({5,11,23,29} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,31,43,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,23,29} : Finset ℕ) ({2,3,5} : Finset ℕ)
      1 47 7 (fun q : ℕ => if q=11 then 90 else if q=23 then 90 else if q=29 then 90 else 2)
    all_goals decide +kernel
  by_cases hQ : 43∈Q
  · apply n129 ?_ ban
    rw [show ({5,11,23,29,43} : Finset ℕ)=insert 43 ({5,11,23,29} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n130 inc
    rw [show ({3,7,17,19,31,43,67,83,331,661} : Finset ℕ)=insert 43 ({3,7,17,19,31,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n125 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,23,31,37,43,47,53,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,19} : Finset ℕ) ({2,3,5} : Finset ℕ)
    3 71 6 (fun q : ℕ => if q=11 then 81 else if q=19 then 81 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n124 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,53} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,23,31,37,43,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,19,53} : Finset ℕ) ({2,3} : Finset ℕ)
    0 2 7 (fun q : ℕ => if q=11 then 52 else if q=19 then 52 else if q=53 then 52 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n120 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,23,31,37,47,53,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({19,43} : Finset ℕ) ({2,3,5} : Finset ℕ)
    3 71 7 (fun q : ℕ => if q=19 then 113 else if q=43 then 216 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n119 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,43,53} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,23,31,37,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({19,43,53} : Finset ℕ) ({2} : Finset ℕ)
    0 2 8 (fun q : ℕ => if q=19 then 65 else if q=43 then 65 else if q=53 then 65 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n115 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,23,31,37,67,83,331,661} : Finset ℕ)) : False := by
  have n117 (inc : ({5,11,19,43,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,23,31,37,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({19,43,47} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
      2 71 8 (fun q : ℕ => if q=19 then 113 else if q=43 then 244 else if q=47 then 244 else 2)
    all_goals decide +kernel
  have n118 (inc : ({5,11,19,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,23,31,37,47,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 53∈Q
    · apply n119 h ?_ ban
      rw [show ({5,11,19,43,53} : Finset ℕ)=insert 53 ({5,11,19,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n120 h inc
      rw [show ({3,7,17,23,31,37,47,53,67,83,331,661} : Finset ℕ)=insert 53 ({3,7,17,23,31,37,47,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n116 (inc : ({5,11,19,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,23,31,37,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n117 ?_ ban
      rw [show ({5,11,19,43,47} : Finset ℕ)=insert 47 ({5,11,19,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n118 inc
      rw [show ({3,7,17,23,31,37,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,7,17,23,31,37,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n122 (inc : ({5,11,19,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,23,31,37,43,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,19,47} : Finset ℕ) ({2,3,5} : Finset ℕ)
      2 71 7 (fun q : ℕ => if q=11 then 106 else if q=19 then 106 else if q=47 then 106 else 2)
    all_goals decide +kernel
  have n123 (inc : ({5,11,19} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,23,31,37,43,47,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 53∈Q
    · apply n124 h ?_ ban
      rw [show ({5,11,19,53} : Finset ℕ)=insert 53 ({5,11,19} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n125 h inc
      rw [show ({3,7,17,23,31,37,43,47,53,67,83,331,661} : Finset ℕ)=insert 53 ({3,7,17,23,31,37,43,47,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n121 (inc : ({5,11,19} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,23,31,37,43,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n122 ?_ ban
      rw [show ({5,11,19,47} : Finset ℕ)=insert 47 ({5,11,19} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n123 inc
      rw [show ({3,7,17,23,31,37,43,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,7,17,23,31,37,43,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 43∈Q
  · apply n116 ?_ ban
    rw [show ({5,11,19,43} : Finset ℕ)=insert 43 ({5,11,19} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n121 inc
    rw [show ({3,7,17,23,31,37,43,67,83,331,661} : Finset ℕ)=insert 43 ({3,7,17,23,31,37,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n112 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,37} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,23,31,43,47,53,67,83,331,661} : Finset ℕ)) : False := by
  have n113 (inc : ({5,11,19,37,71} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,23,31,43,47,53,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,37,71} : Finset ℕ) ({2,3,5} : Finset ℕ)
      1 91 8 (fun q : ℕ => if q=11 then 91 else if q=37 then 73 else if q=71 then 91 else 2)
    all_goals decide +kernel
  have n114 (inc : ({5,11,19,37} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,23,31,43,47,53,67,71,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,37} : Finset ℕ) ({2,3,5} : Finset ℕ)
      3 100 7 (fun q : ℕ => if q=11 then 100 else if q=37 then 73 else 2)
    all_goals decide +kernel
  by_cases hQ : 71∈Q
  · apply n113 ?_ ban
    rw [show ({5,11,19,37,71} : Finset ℕ)=insert 71 ({5,11,19,37} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n114 inc
    rw [show ({3,7,17,23,31,43,47,53,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,7,17,23,31,43,47,53,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n111 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,37,53} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,23,31,43,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,37,53} : Finset ℕ) ({2,3} : Finset ℕ)
    0 2 9 (fun q : ℕ => if q=11 then 68 else if q=37 then 68 else if q=53 then 68 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n109 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,37,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,23,31,43,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,37,47} : Finset ℕ) ({2,3,5} : Finset ℕ)
    2 137 9 (fun q : ℕ => if q=11 then 131 else if q=37 then 73 else if q=47 then 137 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n108 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,37,47,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,23,31,43,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,37,47,71} : Finset ℕ) ({2,3} : Finset ℕ)
    0 2 10 (fun q : ℕ => if q=11 then 133 else if q=37 then 73 else if q=47 then 133 else if q=71 then 133 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n101 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,37,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,23,31,47,53,67,83,331,661} : Finset ℕ)) : False := by
  have n102 (inc : ({5,11,19,37,43,71} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,23,31,47,53,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({37,43,71} : Finset ℕ) ({2,5} : Finset ℕ)
      1 139 11 (fun q : ℕ => if q=37 then 73 else if q=43 then 139 else if q=71 then 139 else 2)
    all_goals decide +kernel
  have n104 (inc : ({5,11,19,37,43,73} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,23,31,47,53,67,71,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({43,73} : Finset ℕ) ({2,3,5} : Finset ℕ)
      3 107 10 (fun q : ℕ => if q=43 then 257 else if q=73 then 272 else 2)
    all_goals decide +kernel
  have n105 (inc : ({5,11,19,37,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,23,31,47,53,67,71,73,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({37,43} : Finset ℕ) ({2,5} : Finset ℕ)
      3 107 9 (fun q : ℕ => if q=37 then 140 else if q=43 then 140 else 2)
    all_goals decide +kernel
  have n103 (inc : ({5,11,19,37,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,23,31,47,53,67,71,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 73∈Q
    · apply n104 ?_ ban
      rw [show ({5,11,19,37,43,73} : Finset ℕ)=insert 73 ({5,11,19,37,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n105 inc
      rw [show ({3,7,17,23,31,47,53,67,71,73,83,331,661} : Finset ℕ)=insert 73 ({3,7,17,23,31,47,53,67,71,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 71∈Q
  · apply n102 ?_ ban
    rw [show ({5,11,19,37,43,71} : Finset ℕ)=insert 71 ({5,11,19,37,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n103 inc
    rw [show ({3,7,17,23,31,47,53,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,7,17,23,31,47,53,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n100 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,37,43,53} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,23,31,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({37,43,53} : Finset ℕ) ({2,5} : Finset ℕ)
    0 2 11 (fun q : ℕ => if q=37 then 73 else if q=43 then 104 else if q=53 then 104 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n98 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,37,43,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,23,31,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({37,43,47} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    2 191 12 (fun q : ℕ => if q=37 then 73 else if q=43 then 257 else if q=47 then 262 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n97 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,37,43,47,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,23,31,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({37,43,47,71} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    0 2 14 (fun q : ℕ => if q=37 then 73 else if q=43 then 268 else if q=47 then 268 else if q=71 then 268 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n94 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,37} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,23,31,67,83,331,661} : Finset ℕ)) : False := by
  have n96 (inc : ({5,11,19,37,43,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,23,31,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 71∈Q
    · apply n97 h ?_ ban
      rw [show ({5,11,19,37,43,47,71} : Finset ℕ)=insert 71 ({5,11,19,37,43,47} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n98 h inc
      rw [show ({3,7,17,23,31,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,7,17,23,31,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n99 (inc : ({5,11,19,37,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,23,31,47,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 53∈Q
    · apply n100 h ?_ ban
      rw [show ({5,11,19,37,43,53} : Finset ℕ)=insert 53 ({5,11,19,37,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n101 h inc
      rw [show ({3,7,17,23,31,47,53,67,83,331,661} : Finset ℕ)=insert 53 ({3,7,17,23,31,47,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n95 (inc : ({5,11,19,37,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,23,31,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n96 ?_ ban
      rw [show ({5,11,19,37,43,47} : Finset ℕ)=insert 47 ({5,11,19,37,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n99 inc
      rw [show ({3,7,17,23,31,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,7,17,23,31,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n107 (inc : ({5,11,19,37,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,23,31,43,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 71∈Q
    · apply n108 h ?_ ban
      rw [show ({5,11,19,37,47,71} : Finset ℕ)=insert 71 ({5,11,19,37,47} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n109 h inc
      rw [show ({3,7,17,23,31,43,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,7,17,23,31,43,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n110 (inc : ({5,11,19,37} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,23,31,43,47,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 53∈Q
    · apply n111 h ?_ ban
      rw [show ({5,11,19,37,53} : Finset ℕ)=insert 53 ({5,11,19,37} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n112 h inc
      rw [show ({3,7,17,23,31,43,47,53,67,83,331,661} : Finset ℕ)=insert 53 ({3,7,17,23,31,43,47,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n106 (inc : ({5,11,19,37} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,23,31,43,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n107 ?_ ban
      rw [show ({5,11,19,37,47} : Finset ℕ)=insert 47 ({5,11,19,37} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n110 inc
      rw [show ({3,7,17,23,31,43,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,7,17,23,31,43,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 43∈Q
  · apply n95 ?_ ban
    rw [show ({5,11,19,37,43} : Finset ℕ)=insert 43 ({5,11,19,37} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n106 inc
    rw [show ({3,7,17,23,31,43,67,83,331,661} : Finset ℕ)=insert 43 ({3,7,17,23,31,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n92 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,37,43,47,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,19,23} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
    2 109 8 (fun q : ℕ => if q=11 then 109 else if q=19 then 109 else if q=23 then 109 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n91 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,37,43,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,19,23,71} : Finset ℕ) ({2,3,7} : Finset ℕ)
    0 2 10 (fun q : ℕ => if q=11 then 103 else if q=19 then 103 else if q=23 then 103 else if q=71 then 103 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n87 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,37,47,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({19,23,43} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    2 164 11 (fun q : ℕ => if q=19 then 113 else if q=23 then 137 else if q=43 then 164 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n86 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,43,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,37,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({19,23,43,71} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
    0 2 13 (fun q : ℕ => if q=19 then 146 else if q=23 then 146 else if q=43 then 146 else if q=71 then 146 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n80 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,43,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,37,67,83,113,331,661} : Finset ℕ)) : False := by
  have n82 (inc : ({5,11,19,23,43,47,127,137} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,37,67,83,113,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({19,43,47,127,137} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
      0 2 20 (fun q : ℕ => if q=19 then 151 else if q=43 then 227 else if q=47 then 227 else if q=127 then 227 else if q=137 then 227 else 2)
    all_goals decide +kernel
  have n83 (inc : ({5,11,19,23,43,47,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,37,67,83,113,137,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({19,23,43,47,127} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      1 191 17 (fun q : ℕ => if q=19 then 151 else if q=23 then 250 else if q=43 then 250 else if q=47 then 250 else if q=127 then 250 else 2)
    all_goals decide +kernel
  have n81 (inc : ({5,11,19,23,43,47,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,37,67,83,113,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 137∈Q
    · apply n82 ?_ ban
      rw [show ({5,11,19,23,43,47,127,137} : Finset ℕ)=insert 137 ({5,11,19,23,43,47,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n83 inc
      rw [show ({3,7,17,31,37,67,83,113,137,331,661} : Finset ℕ)=insert 137 ({3,7,17,31,37,67,83,113,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n84 (inc : ({5,11,19,23,43,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,37,67,83,113,127,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({19,23,43,47} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
      1 168 15 (fun q : ℕ => if q=19 then 151 else if q=23 then 137 else if q=43 then 168 else if q=47 then 168 else 2)
    all_goals decide +kernel
  by_cases hQ : 127∈Q
  · apply n81 ?_ ban
    rw [show ({5,11,19,23,43,47,127} : Finset ℕ)=insert 127 ({5,11,19,23,43,47} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n84 inc
    rw [show ({3,7,17,31,37,67,83,113,127,331,661} : Finset ℕ)=insert 127 ({3,7,17,31,37,67,83,113,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n79 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,43,47,113} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,37,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({23,43,47,113} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    0 2 17 (fun q : ℕ => if q=23 then 205 else if q=43 then 205 else if q=47 then 205 else if q=113 then 205 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n76 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,37,67,83,331,661} : Finset ℕ)) : False := by
  have n78 (inc : ({5,11,19,23,43,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,37,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 113∈Q
    · apply n79 h ?_ ban
      rw [show ({5,11,19,23,43,47,113} : Finset ℕ)=insert 113 ({5,11,19,23,43,47} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n80 h inc
      rw [show ({3,7,17,31,37,67,83,113,331,661} : Finset ℕ)=insert 113 ({3,7,17,31,37,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n85 (inc : ({5,11,19,23,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,37,47,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 71∈Q
    · apply n86 h ?_ ban
      rw [show ({5,11,19,23,43,71} : Finset ℕ)=insert 71 ({5,11,19,23,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n87 h inc
      rw [show ({3,7,17,31,37,47,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,7,17,31,37,47,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n77 (inc : ({5,11,19,23,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,37,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n78 ?_ ban
      rw [show ({5,11,19,23,43,47} : Finset ℕ)=insert 47 ({5,11,19,23,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n85 inc
      rw [show ({3,7,17,31,37,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,7,17,31,37,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n89 (inc : ({5,11,19,23,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,37,43,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,19,23,47} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
      1 172 11 (fun q : ℕ => if q=11 then 131 else if q=19 then 113 else if q=23 then 137 else if q=47 then 172 else 2)
    all_goals decide +kernel
  have n90 (inc : ({5,11,19,23} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,37,43,47,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 71∈Q
    · apply n91 h ?_ ban
      rw [show ({5,11,19,23,71} : Finset ℕ)=insert 71 ({5,11,19,23} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n92 h inc
      rw [show ({3,7,17,31,37,43,47,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,7,17,31,37,43,47,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n88 (inc : ({5,11,19,23} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,37,43,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n89 ?_ ban
      rw [show ({5,11,19,23,47} : Finset ℕ)=insert 47 ({5,11,19,23} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n90 inc
      rw [show ({3,7,17,31,37,43,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,7,17,31,37,43,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 43∈Q
  · apply n77 ?_ ban
    rw [show ({5,11,19,23,43} : Finset ℕ)=insert 43 ({5,11,19,23} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n88 inc
    rw [show ({3,7,17,31,37,43,67,83,331,661} : Finset ℕ)=insert 43 ({3,7,17,31,37,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n73 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,37} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,43,47,67,71,83,331,661} : Finset ℕ)) : False := by
  have n74 (inc : ({5,11,19,23,37,73} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,43,47,67,71,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,23,73} : Finset ℕ) ({2,3,5,7,11,13,17,19} : Finset ℕ)
      2 191 14 (fun q : ℕ => if q=11 then 131 else if q=23 then 137 else if q=73 then 2348 else 2)
    all_goals decide +kernel
  have n75 (inc : ({5,11,19,23,37} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,43,47,67,71,73,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,23,37} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      2 170 11 (fun q : ℕ => if q=11 then 131 else if q=23 then 137 else if q=37 then 170 else 2)
    all_goals decide +kernel
  by_cases hQ : 73∈Q
  · apply n74 ?_ ban
    rw [show ({5,11,19,23,37,73} : Finset ℕ)=insert 73 ({5,11,19,23,37} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n75 inc
    rw [show ({3,7,17,31,43,47,67,71,73,83,331,661} : Finset ℕ)=insert 73 ({3,7,17,31,43,47,67,71,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n72 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,37,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,43,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,23,37,71} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
    0 2 14 (fun q : ℕ => if q=11 then 252 else if q=23 then 252 else if q=37 then 73 else if q=71 then 252 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n66 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,37,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,43,67,73,83,331,661} : Finset ℕ)) : False := by
  have n68 (inc : ({5,11,19,23,37,47,127,131} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,43,67,73,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,37,47,127,131} : Finset ℕ) ({2,3,7,11} : Finset ℕ)
      0 2 21 (fun q : ℕ => if q=23 then 225 else if q=37 then 225 else if q=47 then 225 else if q=127 then 225 else if q=131 then 225 else 2)
    all_goals decide +kernel
  have n69 (inc : ({5,11,19,23,37,47,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,43,67,73,83,131,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({11,23,37,47,127} : Finset ℕ) ({2,3,5,7,11,13} : Finset ℕ)
      1 191 18 (fun q : ℕ => if q=11 then 263 else if q=23 then 137 else if q=37 then 325 else if q=47 then 281 else if q=127 then 325 else 2)
    all_goals decide +kernel
  have n67 (inc : ({5,11,19,23,37,47,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,43,67,73,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 131∈Q
    · apply n68 ?_ ban
      rw [show ({5,11,19,23,37,47,127,131} : Finset ℕ)=insert 131 ({5,11,19,23,37,47,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n69 inc
      rw [show ({3,7,17,31,43,67,73,83,131,331,661} : Finset ℕ)=insert 131 ({3,7,17,31,43,67,73,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n70 (inc : ({5,11,19,23,37,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,43,67,73,83,127,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({11,23,37,47} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      1 191 16 (fun q : ℕ => if q=11 then 131 else if q=23 then 137 else if q=37 then 204 else if q=47 then 204 else 2)
    all_goals decide +kernel
  by_cases hQ : 127∈Q
  · apply n67 ?_ ban
    rw [show ({5,11,19,23,37,47,127} : Finset ℕ)=insert 127 ({5,11,19,23,37,47} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n70 inc
    rw [show ({3,7,17,31,43,67,73,83,127,331,661} : Finset ℕ)=insert 127 ({3,7,17,31,43,67,73,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n62 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,37,47,73,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,43,67,83,131,137,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({11,23,47,73,127} : Finset ℕ) ({2,3,5,7,11,19} : Finset ℕ)
    1 191 25 (fun q : ℕ => if q=11 then 263 else if q=23 then 367 else if q=47 then 281 else if q=73 then 509 else if q=127 then 509 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n61 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,37,47,73,127,137} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,43,67,83,131,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({11,47,73,127,137} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    0 2 31 (fun q : ℕ => if q=11 then 321 else if q=47 then 321 else if q=73 then 321 else if q=127 then 321 else if q=137 then 321 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n57 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,37,47,73} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,43,67,83,331,661} : Finset ℕ)) : False := by
  have n59 (inc : ({5,11,19,23,37,47,73,127,131} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,43,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,47,73,127,131} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      0 2 31 (fun q : ℕ => if q=23 then 324 else if q=47 then 324 else if q=73 then 324 else if q=127 then 324 else if q=131 then 324 else 2)
    all_goals decide +kernel
  have n60 (inc : ({5,11,19,23,37,47,73,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,43,67,83,131,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 137∈Q
    · apply n61 h ?_ ban
      rw [show ({5,11,19,23,37,47,73,127,137} : Finset ℕ)=insert 137 ({5,11,19,23,37,47,73,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n62 h inc
      rw [show ({3,7,17,31,43,67,83,131,137,331,661} : Finset ℕ)=insert 137 ({3,7,17,31,43,67,83,131,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n58 (inc : ({5,11,19,23,37,47,73,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,43,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 131∈Q
    · apply n59 ?_ ban
      rw [show ({5,11,19,23,37,47,73,127,131} : Finset ℕ)=insert 131 ({5,11,19,23,37,47,73,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n60 inc
      rw [show ({3,7,17,31,43,67,83,131,331,661} : Finset ℕ)=insert 131 ({3,7,17,31,43,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n64 (inc : ({5,11,19,23,37,47,73,131} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,43,67,83,127,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,47,73,131} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      0 2 25 (fun q : ℕ => if q=23 then 207 else if q=47 then 207 else if q=73 then 207 else if q=131 then 207 else 2)
    all_goals decide +kernel
  have n65 (inc : ({5,11,19,23,37,47,73} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,43,67,83,127,131,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({11,23,47,73} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      1 191 20 (fun q : ℕ => if q=11 then 263 else if q=23 then 137 else if q=47 then 281 else if q=73 then 305 else 2)
    all_goals decide +kernel
  have n63 (inc : ({5,11,19,23,37,47,73} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,43,67,83,127,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 131∈Q
    · apply n64 ?_ ban
      rw [show ({5,11,19,23,37,47,73,131} : Finset ℕ)=insert 131 ({5,11,19,23,37,47,73} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n65 inc
      rw [show ({3,7,17,31,43,67,83,127,131,331,661} : Finset ℕ)=insert 131 ({3,7,17,31,43,67,83,127,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 127∈Q
  · apply n58 ?_ ban
    rw [show ({5,11,19,23,37,47,73,127} : Finset ℕ)=insert 127 ({5,11,19,23,37,47,73} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n63 inc
    rw [show ({3,7,17,31,43,67,83,127,331,661} : Finset ℕ)=insert 127 ({3,7,17,31,43,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n53 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,37,43,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,47,67,71,73,83,137,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,37,43,127} : Finset ℕ) ({2,3,5,7,11,13} : Finset ℕ)
    2 191 19 (fun q : ℕ => if q=23 then 280 else if q=37 then 280 else if q=43 then 257 else if q=127 then 280 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n52 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,37,43,127,137} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,47,67,71,73,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({37,43,127,137} : Finset ℕ) ({2,3,5,13} : Finset ℕ)
    1 191 22 (fun q : ℕ => if q=37 then 247 else if q=43 then 247 else if q=127 then 247 else if q=137 then 247 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n46 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,37,43,73,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,47,67,71,83,137,331,661} : Finset ℕ)) : False := by
  have n47 (inc : ({5,11,19,23,37,43,73,127,191} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,47,67,71,83,137,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,73,127,191} : Finset ℕ) ({2,3,5,7,11,19} : Finset ℕ)
      1 383 31 (fun q : ℕ => if q=23 then 367 else if q=43 then 257 else if q=73 then 466 else if q=127 then 466 else if q=191 then 466 else 2)
    all_goals decide +kernel
  have n48 (inc : ({5,11,19,23,37,43,73,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,47,67,71,83,137,191,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,73,127} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      2 348 26 (fun q : ℕ => if q=23 then 348 else if q=43 then 257 else if q=73 then 348 else if q=127 then 348 else 2)
    all_goals decide +kernel
  by_cases hQ : 191∈Q
  · apply n47 ?_ ban
    rw [show ({5,11,19,23,37,43,73,127,191} : Finset ℕ)=insert 191 ({5,11,19,23,37,43,73,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n48 inc
    rw [show ({3,7,17,31,47,67,71,83,137,191,331,661} : Finset ℕ)=insert 191 ({3,7,17,31,47,67,71,83,137,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n45 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,37,43,73,127,137} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,47,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({43,73,127,137} : Finset ℕ) ({2,3,5,11,19} : Finset ℕ)
    1 191 33 (fun q : ℕ => if q=43 then 257 else if q=73 then 543 else if q=127 then 543 else if q=137 then 543 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n42 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,37,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,47,67,71,83,331,661} : Finset ℕ)) : False := by
  have n44 (inc : ({5,11,19,23,37,43,73,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,47,67,71,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 137∈Q
    · apply n45 h ?_ ban
      rw [show ({5,11,19,23,37,43,73,127,137} : Finset ℕ)=insert 137 ({5,11,19,23,37,43,73,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n46 h inc
      rw [show ({3,7,17,31,47,67,71,83,137,331,661} : Finset ℕ)=insert 137 ({3,7,17,31,47,67,71,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n49 (inc : ({5,11,19,23,37,43,73} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,47,67,71,83,127,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,73} : Finset ℕ) ({2,3,5,7,11,13,17,19} : Finset ℕ)
      2 191 21 (fun q : ℕ => if q=23 then 137 else if q=43 then 257 else if q=73 then 1825 else 2)
    all_goals decide +kernel
  have n43 (inc : ({5,11,19,23,37,43,73} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,47,67,71,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 127∈Q
    · apply n44 ?_ ban
      rw [show ({5,11,19,23,37,43,73,127} : Finset ℕ)=insert 127 ({5,11,19,23,37,43,73} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n49 inc
      rw [show ({3,7,17,31,47,67,71,83,127,331,661} : Finset ℕ)=insert 127 ({3,7,17,31,47,67,71,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n51 (inc : ({5,11,19,23,37,43,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,47,67,71,73,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 137∈Q
    · apply n52 h ?_ ban
      rw [show ({5,11,19,23,37,43,127,137} : Finset ℕ)=insert 137 ({5,11,19,23,37,43,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n53 h inc
      rw [show ({3,7,17,31,47,67,71,73,83,137,331,661} : Finset ℕ)=insert 137 ({3,7,17,31,47,67,71,73,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n54 (inc : ({5,11,19,23,37,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,47,67,71,73,83,127,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,37,43} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      2 185 16 (fun q : ℕ => if q=23 then 137 else if q=37 then 185 else if q=43 then 185 else 2)
    all_goals decide +kernel
  have n50 (inc : ({5,11,19,23,37,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,47,67,71,73,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 127∈Q
    · apply n51 ?_ ban
      rw [show ({5,11,19,23,37,43,127} : Finset ℕ)=insert 127 ({5,11,19,23,37,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n54 inc
      rw [show ({3,7,17,31,47,67,71,73,83,127,331,661} : Finset ℕ)=insert 127 ({3,7,17,31,47,67,71,73,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 73∈Q
  · apply n43 ?_ ban
    rw [show ({5,11,19,23,37,43,73} : Finset ℕ)=insert 73 ({5,11,19,23,37,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n50 inc
    rw [show ({3,7,17,31,47,67,71,73,83,331,661} : Finset ℕ)=insert 73 ({3,7,17,31,47,67,71,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n39 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,37,43,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,47,67,83,331,661} : Finset ℕ)) : False := by
  have n40 (inc : ({5,11,19,23,37,43,71,73} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,47,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({23,43,71,73} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      0 2 32 (fun q : ℕ => if q=23 then 367 else if q=43 then 1845 else if q=71 then 283 else if q=73 then 1845 else 2)
    all_goals decide +kernel
  have n41 (inc : ({5,11,19,23,37,43,71} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,47,67,73,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({23,37,43,71} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
      0 2 22 (fun q : ℕ => if q=23 then 283 else if q=37 then 283 else if q=43 then 283 else if q=71 then 283 else 2)
    all_goals decide +kernel
  by_cases hQ : 73∈Q
  · apply n40 ?_ ban
    rw [show ({5,11,19,23,37,43,71,73} : Finset ℕ)=insert 73 ({5,11,19,23,37,43,71} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n41 inc
    rw [show ({3,7,17,31,47,67,73,83,331,661} : Finset ℕ)=insert 73 ({3,7,17,31,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n32 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,37,43,47,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,67,73,83,137,191,331,661} : Finset ℕ)) : False := by
  have n33 (inc : ({5,11,19,23,37,43,47,127,257} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,73,83,137,191,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,37,47,127,257} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      0 2 38 (fun q : ℕ => if q=23 then 367 else if q=37 then 405 else if q=47 then 405 else if q=127 then 405 else if q=257 then 405 else 2)
    all_goals decide +kernel
  have n34 (inc : ({5,11,19,23,37,43,47,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,73,83,137,191,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,37,43,47,127} : Finset ℕ) ({2,3,5,7,11,13} : Finset ℕ)
      1 383 33 (fun q : ℕ => if q=23 then 367 else if q=37 then 443 else if q=43 then 587 else if q=47 then 281 else if q=127 then 587 else 2)
    all_goals decide +kernel
  by_cases hQ : 257∈Q
  · apply n33 ?_ ban
    rw [show ({5,11,19,23,37,43,47,127,257} : Finset ℕ)=insert 257 ({5,11,19,23,37,43,47,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n34 inc
    rw [show ({3,7,17,31,67,73,83,137,191,257,331,661} : Finset ℕ)=insert 257 ({3,7,17,31,67,73,83,137,191,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n31 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,37,43,47,127,191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,67,73,83,137,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,37,43,47,127,191} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    0 2 40 (fun q : ℕ => if q=23 then 367 else if q=37 then 542 else if q=43 then 542 else if q=47 then 542 else if q=127 then 542 else if q=191 then 542 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n27 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,37,43,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,67,73,83,331,661} : Finset ℕ)) : False := by
  have n29 (inc : ({5,11,19,23,37,43,47,127,137} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,73,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({37,43,47,127,137} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      0 2 44 (fun q : ℕ => if q=37 then 458 else if q=43 then 458 else if q=47 then 458 else if q=127 then 458 else if q=137 then 458 else 2)
    all_goals decide +kernel
  have n30 (inc : ({5,11,19,23,37,43,47,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,73,83,137,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 191∈Q
    · apply n31 h ?_ ban
      rw [show ({5,11,19,23,37,43,47,127,191} : Finset ℕ)=insert 191 ({5,11,19,23,37,43,47,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n32 h inc
      rw [show ({3,7,17,31,67,73,83,137,191,331,661} : Finset ℕ)=insert 191 ({3,7,17,31,67,73,83,137,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n28 (inc : ({5,11,19,23,37,43,47,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,73,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 137∈Q
    · apply n29 ?_ ban
      rw [show ({5,11,19,23,37,43,47,127,137} : Finset ℕ)=insert 137 ({5,11,19,23,37,43,47,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n30 inc
      rw [show ({3,7,17,31,67,73,83,137,331,661} : Finset ℕ)=insert 137 ({3,7,17,31,67,73,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n36 (inc : ({5,11,19,23,37,43,47,137} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,73,83,127,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({37,43,47,137} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
      0 2 32 (fun q : ℕ => if q=37 then 270 else if q=43 then 270 else if q=47 then 270 else if q=137 then 270 else 2)
    all_goals decide +kernel
  have n37 (inc : ({5,11,19,23,37,43,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,73,83,127,137,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,37,43,47} : Finset ℕ) ({2,3,5,7,11,13} : Finset ℕ)
      1 191 26 (fun q : ℕ => if q=23 then 345 else if q=37 then 345 else if q=43 then 257 else if q=47 then 281 else 2)
    all_goals decide +kernel
  have n35 (inc : ({5,11,19,23,37,43,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,73,83,127,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 137∈Q
    · apply n36 ?_ ban
      rw [show ({5,11,19,23,37,43,47,137} : Finset ℕ)=insert 137 ({5,11,19,23,37,43,47} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n37 inc
      rw [show ({3,7,17,31,67,73,83,127,137,331,661} : Finset ℕ)=insert 137 ({3,7,17,31,67,73,83,127,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 127∈Q
  · apply n28 ?_ ban
    rw [show ({5,11,19,23,37,43,47,127} : Finset ℕ)=insert 127 ({5,11,19,23,37,43,47} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n35 inc
    rw [show ({3,7,17,31,67,73,83,127,331,661} : Finset ℕ)=insert 127 ({3,7,17,31,67,73,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n24 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,37,43,47,73} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,67,83,127,137,191,331,661} : Finset ℕ)) : False := by
  have n25 (inc : ({5,11,19,23,37,43,47,73,257} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,83,127,137,191,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,47,73,257} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      0 2 50 (fun q : ℕ => if q=23 then 367 else if q=47 then 428 else if q=73 then 428 else if q=257 then 428 else 2)
    all_goals decide +kernel
  have n26 (inc : ({5,11,19,23,37,43,47,73} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,83,127,137,191,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,47,73} : Finset ℕ) ({2,3,5,7,11,19} : Finset ℕ)
      1 383 41 (fun q : ℕ => if q=23 then 367 else if q=43 then 718 else if q=47 then 281 else if q=73 then 718 else 2)
    all_goals decide +kernel
  by_cases hQ : 257∈Q
  · apply n25 ?_ ban
    rw [show ({5,11,19,23,37,43,47,73,257} : Finset ℕ)=insert 257 ({5,11,19,23,37,43,47,73} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n26 inc
    rw [show ({3,7,17,31,67,83,127,137,191,257,331,661} : Finset ℕ)=insert 257 ({3,7,17,31,67,83,127,137,191,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n23 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,37,43,47,73,191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,67,83,127,137,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,47,73,191} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    0 2 53 (fun q : ℕ => if q=23 then 367 else if q=43 then 631 else if q=47 then 631 else if q=73 then 631 else if q=191 then 631 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n19 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,37,43,47,73,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,67,83,137,191,257,281,331,367,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,47,73,127} : Finset ℕ) ({2,3,5,7,11,17,19,31} : Finset ℕ)
    1 383 62 (fun q : ℕ => if q=23 then 1103 else if q=43 then 1031 else if q=47 then 563 else if q=73 then 5443 else if q=127 then 761 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n16 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,37,43,47,73,127,367} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,67,83,137,191,257,281,331,661} : Finset ℕ)) : False := by
  have n17 (inc : ({5,11,19,23,37,43,47,73,127,367,383} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,83,137,191,257,281,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({43,47,73,127,367,383} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      0 2 95 (fun q : ℕ => if q=43 then 1717 else if q=47 then 751 else if q=73 then 1717 else if q=127 then 1717 else if q=367 then 733 else if q=383 then 1531 else 2)
    all_goals decide +kernel
  have n18 (inc : ({5,11,19,23,37,43,47,73,127,367} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,83,137,191,257,281,331,383,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({43,47,73,127,367} : Finset ℕ) ({2,3,5,7,11,13,17,19} : Finset ℕ)
      1 2049 76 (fun q : ℕ => if q=43 then 1031 else if q=47 then 563 else if q=73 then 2049 else if q=127 then 761 else if q=367 then 733 else 2)
    all_goals decide +kernel
  by_cases hQ : 383∈Q
  · apply n17 ?_ ban
    rw [show ({5,11,19,23,37,43,47,73,127,367,383} : Finset ℕ)=insert 383 ({5,11,19,23,37,43,47,73,127,367} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n18 inc
    rw [show ({3,7,17,31,67,83,137,191,257,281,331,383,661} : Finset ℕ)=insert 383 ({3,7,17,31,67,83,137,191,257,281,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n11 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,37,43,47,73,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,67,83,137,191,331,661} : Finset ℕ)) : False := by
  have n12 (inc : ({5,11,19,23,37,43,47,73,127,257} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,83,137,191,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,47,73,127,257} : Finset ℕ) ({2,3,5,7,11,13} : Finset ℕ)
      0 2 83 (fun q : ℕ => if q=23 then 367 else if q=47 then 751 else if q=73 then 1702 else if q=127 then 1702 else if q=257 then 1702 else 2)
    all_goals decide +kernel
  have n14 (inc : ({5,11,19,23,37,43,47,73,127,281} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,83,137,191,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,73,127,281} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      0 2 81 (fun q : ℕ => if q=23 then 367 else if q=43 then 1266 else if q=73 then 1266 else if q=127 then 1266 else if q=281 then 1123 else 2)
    all_goals decide +kernel
  have n15 (inc : ({5,11,19,23,37,43,47,73,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,83,137,191,257,281,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 367∈Q
    · apply n16 h ?_ ban
      rw [show ({5,11,19,23,37,43,47,73,127,367} : Finset ℕ)=insert 367 ({5,11,19,23,37,43,47,73,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n19 h inc
      rw [show ({3,7,17,31,67,83,137,191,257,281,331,367,661} : Finset ℕ)=insert 367 ({3,7,17,31,67,83,137,191,257,281,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n13 (inc : ({5,11,19,23,37,43,47,73,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,83,137,191,257,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 281∈Q
    · apply n14 ?_ ban
      rw [show ({5,11,19,23,37,43,47,73,127,281} : Finset ℕ)=insert 281 ({5,11,19,23,37,43,47,73,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n15 inc
      rw [show ({3,7,17,31,67,83,137,191,257,281,331,661} : Finset ℕ)=insert 281 ({3,7,17,31,67,83,137,191,257,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 257∈Q
  · apply n12 ?_ ban
    rw [show ({5,11,19,23,37,43,47,73,127,257} : Finset ℕ)=insert 257 ({5,11,19,23,37,43,47,73,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n13 inc
    rw [show ({3,7,17,31,67,83,137,191,257,331,661} : Finset ℕ)=insert 257 ({3,7,17,31,67,83,137,191,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n10 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,37,43,47,73,127,191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,67,83,137,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,47,73,127,191} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    0 2 94 (fun q : ℕ => if q=23 then 367 else if q=43 then 3656 else if q=47 then 751 else if q=73 then 3656 else if q=127 then 3656 else if q=191 then 3656 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n6 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,37,43,47,73} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,67,83,331,661} : Finset ℕ)) : False := by
  have n8 (inc : ({5,11,19,23,37,43,47,73,127,137} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,83,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({43,47,73,127,137} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      0 2 116 (fun q : ℕ => if q=43 then 3108 else if q=47 then 751 else if q=73 then 3108 else if q=127 then 3108 else if q=137 then 547 else 2)
    all_goals decide +kernel
  have n9 (inc : ({5,11,19,23,37,43,47,73,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,83,137,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 191∈Q
    · apply n10 h ?_ ban
      rw [show ({5,11,19,23,37,43,47,73,127,191} : Finset ℕ)=insert 191 ({5,11,19,23,37,43,47,73,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n11 h inc
      rw [show ({3,7,17,31,67,83,137,191,331,661} : Finset ℕ)=insert 191 ({3,7,17,31,67,83,137,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n7 (inc : ({5,11,19,23,37,43,47,73,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 137∈Q
    · apply n8 ?_ ban
      rw [show ({5,11,19,23,37,43,47,73,127,137} : Finset ℕ)=insert 137 ({5,11,19,23,37,43,47,73,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n9 inc
      rw [show ({3,7,17,31,67,83,137,331,661} : Finset ℕ)=insert 137 ({3,7,17,31,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n21 (inc : ({5,11,19,23,37,43,47,73,137} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,83,127,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({43,47,73,137} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      0 2 60 (fun q : ℕ => if q=43 then 498 else if q=47 then 498 else if q=73 then 498 else if q=137 then 498 else 2)
    all_goals decide +kernel
  have n22 (inc : ({5,11,19,23,37,43,47,73} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,83,127,137,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 191∈Q
    · apply n23 h ?_ ban
      rw [show ({5,11,19,23,37,43,47,73,191} : Finset ℕ)=insert 191 ({5,11,19,23,37,43,47,73} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n24 h inc
      rw [show ({3,7,17,31,67,83,127,137,191,331,661} : Finset ℕ)=insert 191 ({3,7,17,31,67,83,127,137,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n20 (inc : ({5,11,19,23,37,43,47,73} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,83,127,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 137∈Q
    · apply n21 ?_ ban
      rw [show ({5,11,19,23,37,43,47,73,137} : Finset ℕ)=insert 137 ({5,11,19,23,37,43,47,73} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n22 inc
      rw [show ({3,7,17,31,67,83,127,137,331,661} : Finset ℕ)=insert 137 ({3,7,17,31,67,83,127,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 127∈Q
  · apply n7 ?_ ban
    rw [show ({5,11,19,23,37,43,47,73,127} : Finset ℕ)=insert 127 ({5,11,19,23,37,43,47,73} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n20 inc
    rw [show ({3,7,17,31,67,83,127,331,661} : Finset ℕ)=insert 127 ({3,7,17,31,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n3 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11,19,23,37} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,67,83,331,661} : Finset ℕ)) : False := by
  have n5 (inc : ({5,11,19,23,37,43,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 73∈Q
    · apply n6 h ?_ ban
      rw [show ({5,11,19,23,37,43,47,73} : Finset ℕ)=insert 73 ({5,11,19,23,37,43,47} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n27 h inc
      rw [show ({3,7,17,31,67,73,83,331,661} : Finset ℕ)=insert 73 ({3,7,17,31,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n38 (inc : ({5,11,19,23,37,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,47,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 71∈Q
    · apply n39 h ?_ ban
      rw [show ({5,11,19,23,37,43,71} : Finset ℕ)=insert 71 ({5,11,19,23,37,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n42 h inc
      rw [show ({3,7,17,31,47,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,7,17,31,47,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n4 (inc : ({5,11,19,23,37,43} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n5 ?_ ban
      rw [show ({5,11,19,23,37,43,47} : Finset ℕ)=insert 47 ({5,11,19,23,37,43} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n38 inc
      rw [show ({3,7,17,31,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,7,17,31,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n56 (inc : ({5,11,19,23,37,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,43,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 73∈Q
    · apply n57 h ?_ ban
      rw [show ({5,11,19,23,37,47,73} : Finset ℕ)=insert 73 ({5,11,19,23,37,47} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n66 h inc
      rw [show ({3,7,17,31,43,67,73,83,331,661} : Finset ℕ)=insert 73 ({3,7,17,31,43,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n71 (inc : ({5,11,19,23,37} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,43,47,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 71∈Q
    · apply n72 h ?_ ban
      rw [show ({5,11,19,23,37,71} : Finset ℕ)=insert 71 ({5,11,19,23,37} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n73 h inc
      rw [show ({3,7,17,31,43,47,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,7,17,31,43,47,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n55 (inc : ({5,11,19,23,37} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,43,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n56 ?_ ban
      rw [show ({5,11,19,23,37,47} : Finset ℕ)=insert 47 ({5,11,19,23,37} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n71 inc
      rw [show ({3,7,17,31,43,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,7,17,31,43,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 43∈Q
  · apply n4 ?_ ban
    rw [show ({5,11,19,23,37,43} : Finset ℕ)=insert 43 ({5,11,19,23,37} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n55 inc
    rw [show ({3,7,17,31,43,67,83,331,661} : Finset ℕ)=insert 43 ({3,7,17,31,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n0 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50))) (inc : ({5,11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,17,31,67,83,331,661} : Finset ℕ)) : False := by
  have n2 (inc : ({5,11,19,23} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 37∈Q
    · apply n3 h ?_ ban
      rw [show ({5,11,19,23,37} : Finset ℕ)=insert 37 ({5,11,19,23} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n76 h inc
      rw [show ({3,7,17,31,37,67,83,331,661} : Finset ℕ)=insert 37 ({3,7,17,31,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n93 (inc : ({5,11,19} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,23,31,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 37∈Q
    · apply n94 h ?_ ban
      rw [show ({5,11,19,37} : Finset ℕ)=insert 37 ({5,11,19} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n115 h inc
      rw [show ({3,7,17,23,31,37,67,83,331,661} : Finset ℕ)=insert 37 ({3,7,17,23,31,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n1 (inc : ({5,11,19} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,31,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 23∈Q
    · apply n2 ?_ ban
      rw [show ({5,11,19,23} : Finset ℕ)=insert 23 ({5,11,19} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n93 inc
      rw [show ({3,7,17,23,31,67,83,331,661} : Finset ℕ)=insert 23 ({3,7,17,31,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n127 (inc : ({5,11,23} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,31,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 29∈Q
    · apply n128 h ?_ ban
      rw [show ({5,11,23,29} : Finset ℕ)=insert 29 ({5,11,23} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n131 h inc
      rw [show ({3,7,17,19,29,31,67,83,331,661} : Finset ℕ)=insert 29 ({3,7,17,19,31,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n138 (inc : ({5,11} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,23,31,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 29∈Q
    · apply n139 h ?_ ban
      rw [show ({5,11,29} : Finset ℕ)=insert 29 ({5,11} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n140 h inc
      rw [show ({3,7,17,19,23,29,31,67,83,331,661} : Finset ℕ)=insert 29 ({3,7,17,19,23,31,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n126 (inc : ({5,11} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,17,19,31,67,83,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 23∈Q
    · apply n127 ?_ ban
      rw [show ({5,11,23} : Finset ℕ)=insert 23 ({5,11} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n138 inc
      rw [show ({3,7,17,19,23,31,67,83,331,661} : Finset ℕ)=insert 23 ({3,7,17,19,31,67,83,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 19∈Q
  · apply n1 ?_ ban
    rw [show ({5,11,19} : Finset ℕ)=insert 19 ({5,11} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n126 inc
    rw [show ({3,7,17,19,31,67,83,331,661} : Finset ℕ)=insert 19 ({3,7,17,31,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exclusion {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤5) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50)))
    (inc : ({5,11} : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,7,17,31,67,83,331,661} : Finset ℕ)) : False := n0 h inc ban
end ElevenEightFermat5Except31


namespace E11FermatPredecessor
open Finset E5RemainderLeaves

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem double_erase_window {A B C X Z V : ℚ}
    (aa : 0≤A) (bb : 0≤B) (cc : 0≤C)
    (hx : (2:ℚ)^55≤X) (hz : (2:ℚ)^55≤Z) (hv : (2:ℚ)^55≤V)
    (eqA : A*(X+1)=(6561/4096)*X)
    (eqB : A*Z=B*(Z+1)) (eqC : B*V=C*(V+1)) :
    6561/4096-1/(2:ℚ)^50≤C ∧ C≤6561/4096+1/(2:ℚ)^50 := by
  have pos : 0<(2:ℚ)^55 := by norm_num
  have one : (6561/4096-A)*X=A := by nlinarith only [eqA]
  have two : (A-B)*Z=B := by nlinarith only [eqB]
  have three : (B-C)*V=C := by nlinarith only [eqC]
  have dx := nonneg_of_mul_nonneg_left (one ▸ aa) (pos.trans_le hx)
  have dz := nonneg_of_mul_nonneg_left (two ▸ bb) (pos.trans_le hz)
  have dv := nonneg_of_mul_nonneg_left (three ▸ cc) (pos.trans_le hv)
  have x := mul_le_mul_of_nonneg_left hx dx
  have z := mul_le_mul_of_nonneg_left hz dz
  have v := mul_le_mul_of_nonneg_left hv dv
  rw [one] at x
  rw [two] at z
  rw [three] at v
  norm_num at x z v ⊢
  constructor <;> linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem erase_amount {R : Finset ℕ} {z : ℕ} (hz : z∈R) (pos : 0<z) :
    (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) R*(z:ℚ)=(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) (R.erase z)*((z:ℚ)+1) := by
  let f := fun t : ℕ => ((t:ℚ)+1)/t
  have prod := mul_prod_erase R f hz
  change (((z:ℚ)+1)/z)*(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) (R.erase z)=(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) R at prod
  have zp : (z:ℚ)≠0 := by exact_mod_cast pos.ne'
  rw [←prod]
  field_simp


end E11FermatPredecessor


namespace E11FermatPredecessor
open Finset E5RemainderLeaves
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq prime_dvd_prime_pow)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem two_negative_large {a z w : ℕ} {Q : Finset ℕ}
    (hQ : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (five : 5∈Q) (eleven : 11∈Q) (bans : Disjoint Q ({3,7,17,67,83,331,661}:Finset ℕ))
    (E : (2^a+1)*8192*(∏q∈Q,(q+1))=2^(a+1)*6561*(∏q∈Q,q))
    (odd : a%2=1) (large : 55≤a)
    (zp : z.Prime) (wp : w.Prime) (different : z≠w)
    (zs : z∣2^a+1) (ws : w∣2^a+1) (zc : 3∣z+1) (wc : 3∣w+1)
    (zbig : 2^55≤z) (wbig : 2^55≤w) : 19∈Q ∧ 31∈Q := by
  classical
  have pair (p : ℕ) (hp : p∈Q) := And.intro (hQ p hp).1 (hQ p hp).2.1
  have bk : ∀q : ℕ,q.Prime → q∣6561 → q∈({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=8) Nat.prime_three
  obtain ⟨child,root,unique,separate,_,_,_,_⟩ := facts pair bk E
  have zR : z∈Q := root z zp (by norm_num at zbig; omega) (by simp; norm_num at zbig; omega) zs
  have wR : w∈Q := root w wp (by norm_num at wbig; omega) (by simp; norm_num at wbig; omega) ws
  let U := Q.erase z
  let T := U.erase w
  have iu : U⊆Q := erase_subset _ _
  have it : T⊆U := erase_subset _ _
  have inc := it.trans iu
  have wm : w∈U := mem_erase.mpr ⟨different.symm,wR⟩
  have small {p : ℕ} (p40 : p≤40) (hq : p∈Q) : p∈T := mem_erase.mpr
    ⟨by norm_num at wbig; omega,mem_erase.mpr ⟨by norm_num at zbig; omega,hq⟩⟩
  have global := E1052ElevenForced.three_budget (fun q h => ⟨(hQ q h).1,(hQ q h).2.2⟩) odd E
  have sumZ := sum_erase_add Q (fun p : ℕ => (p+1).factorization 3) zR
  have sumW := sum_erase_add U (fun p : ℕ => (p+1).factorization 3) wm
  have firstCost := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero z) zc
  have secondCost := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero w) wc
  change 0<(z+1).factorization 3 at firstCost
  change 0<(w+1).factorization 3 at secondCost
  have cost : (∑p∈T,(p+1).factorization 3)≤5 := by
    change (∑p∈U,(p+1).factorization 3)+(z+1).factorization 3=∑p∈Q,(p+1).factorization 3 at sumZ
    change (∑p∈T,(p+1).factorization 3)+(w+1).factorization 3=∑p∈U,(p+1).factorization 3 at sumW
    omega
  have clipped (p : ℕ) (hp : p∈T) (q : ℕ) (pq : q.Prime) (n2 : q≠2) (n3 : q≠3) (d : q∣p+1) : q∈T := by
    have nr : q∈Q := child q pq n2 (by simpa using n3) p (inc hp) d
    have nz : q≠z := by rintro rfl; exact separate q pq n2 (by simpa using n3) zs p (inc hp) d
    have nw : q≠w := by rintro rfl; exact separate q pq n2 (by simpa using n3) ws p (inc hp) d
    exact mem_erase.mpr ⟨nw,mem_erase.mpr ⟨nz,nr⟩⟩
  have square (p : ℕ) (hp : p∈T) (q : ℕ) (qp : q.Prime) (q2 : q≠2) (q3 : q≠3) (_ : q∣p+1) :
      ¬q^2∣p+1 := by
    intro bad
    have hd := (show q*q∣p+1 by simpa [pow_two] using bad).trans
      (dvd_prod_of_mem (fun t : ℕ => t+1) (inc hp))
    exact S_sq pair bk E qp q2 (by simpa using q3) (hd.mul_left _)
  have pos (G : Finset ℕ) : 0≤(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) G := prod_nonneg (fun i _ => by positivity)
  have ax : (2:ℚ)^55≤(2:ℚ)^a := pow_le_pow_right₀ (by norm_num) large
  have az : (2:ℚ)^55≤z := by exact_mod_cast zbig
  have aw : (2:ℚ)^55≤w := by exact_mod_cast wbig
  have relation : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q*((2:ℚ)^a+1)=(6561/4096)*(2:ℚ)^a := by
    have hprod : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q=((∏q∈Q,(q+1):ℕ):ℚ)/((∏q∈Q,q:ℕ):ℚ) := by
      dsimp only
      push_cast
      rw [←prod_div_distrib]
    rw [hprod]
    have quo : (0:ℚ)<((∏q∈Q,q:ℕ):ℚ) := by exact_mod_cast (prod_pos (fun q h => (hQ q h).1.pos))
    have cast : ((2:ℚ)^a+1)*8192*((∏q∈Q,(q+1):ℕ):ℚ) =
        (2:ℚ)^(a+1)*6561*((∏q∈Q,q:ℕ):ℚ) := by exact_mod_cast E
    rw [pow_succ] at cast
    field_simp
    nlinarith only [cast]
  have window := double_erase_window (pos Q) (pos U) (pos T) ax az aw relation
    (erase_amount zR zp.pos) (erase_amount wm wp.pos)
  have inputs : ((∀p∈T,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈T,(p+1).factorization 3)≤5) ∧ (∀p∈T,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T) ∧ (∀q∈T,∀p∈T,∀r∈T,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈T,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (6561/4096-1/(2:ℚ)^50≤(∏p∈T,(((p:ℚ)+1)/p))) ∧ ((∏p∈T,(((p:ℚ)+1)/p))≤6561/4096+1/(2:ℚ)^50)) := ⟨fun p hp => hQ p (inc hp),cost,clipped,
    fun q hq p hp r hr => unique q (hQ q (inc hq)).1 (hQ q (inc hq)).2.1
      (by simpa using (hQ q (inc hq)).2.2) p (inc hp) r (inc hr),square,window.1,window.2⟩
  have base : Disjoint T ({3,7,17,67,83,331,661}:Finset ℕ) := bans.mono_left inc
  have both : ({5,11}:Finset ℕ)⊆T := by simp [insert_subset_iff,small (by decide : 5≤40) five,small (by decide : 11≤40) eleven]
  constructor
  · apply inc
    by_contra no
    apply ElevenEightFermat5Except19.exclusion inputs both
    rw [show ({3,7,17,19,67,83,331,661}:Finset ℕ)=insert 19 {3,7,17,67,83,331,661} by decide]
    exact disjoint_insert_right.mpr ⟨no,base⟩
  · apply inc
    by_contra no
    apply ElevenEightFermat5Except31.exclusion inputs both
    rw [show ({3,7,17,31,67,83,331,661}:Finset ℕ)=insert 31 {3,7,17,67,83,331,661} by decide]
    exact disjoint_insert_right.mpr ⟨no,base⟩

end E11FermatPredecessor



namespace UnitaryOddSource

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- For odd a, multiplying 2^a = -1 by 2 exhibits -2 as a square
at every prime divisor of 2^a+1. -/
theorem source_mod_eight {a p : ℕ} (ha : a % 2 = 1) (hp : p.Prime)
    (hd : p ∣ 2^a+1) : p % 8 = 1 ∨ p % 8 = 3 := by
  obtain ⟨k,hk⟩ : ∃ k, a=2*k+1 := ⟨a/2,by omega⟩
  have hne : p ≠ 2 := by
    rintro rfl
    rw [hk,pow_succ] at hd
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  have hz : (2:ZMod p)^a+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (2^a+1) p).2 hd
  apply (ZMod.exists_sq_eq_neg_two_iff hne).mp
  refine ⟨(2:ZMod p)^(k+1),?_⟩
  rw [← pow_add,show k+1+(k+1)=a+1 by omega,pow_succ]
  linear_combination -2*hz

end UnitaryOddSource


namespace E11FermatPredecessor

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- A nontrivial prime divisor of the exponent orders two modulo a divisor of r−1. -/
theorem index_factor_below_source {a k r : ℕ} (index : 0<k) (shape : a+1=2^k)
    (odd : Odd a) (rp : r.Prime) (_r2 : r≠2) (r3 : r≠3) (source : r∣2^a+1) :
    ∃t,t.Prime ∧ t∣k ∧ t<r := by
  let : Fact r.Prime := ⟨rp⟩
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) r).mpr source
  push_cast at hz
  have pr : (-(2 : ZMod r))^a=1 := by rw [odd.neg_pow]; linear_combination -hz
  have ur : -(2 : ZMod r)≠0 := by
    intro h
    rw [h,zero_pow odd.pos.ne'] at pr
    exact zero_ne_one pr
  have nontrivial : orderOf (-(2 : ZMod r))≠1 := by
    intro h
    have eq := orderOf_eq_one_iff.mp h
    have dvd : r∣3 := (ZMod.natCast_eq_zero_iff 3 r).mp (by norm_num; linear_combination -eq)
    exact r3 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp dvd)
  obtain ⟨d,dp,dr⟩ := Nat.exists_prime_and_dvd nontrivial
  have da : d∣a := dr.trans (orderOf_dvd_of_pow_eq_one pr)
  have d2 : d≠2 := by rintro rfl; exact odd.not_two_dvd_nat da
  let : Fact d.Prime := ⟨dp⟩
  have ad := (ZMod.natCast_eq_zero_iff a d).mpr da
  have pd : (2 : ZMod d)^k=1 := by
    have eq := congrArg (fun x : ℕ => (x : ZMod d)) shape
    push_cast at eq
    rw [ad,zero_add] at eq
    exact eq.symm
  have ud : (2:ZMod d)≠0 := by
    intro h
    rw [h,zero_pow index.ne'] at pd
    exact zero_ne_one pd
  have nd : orderOf (2:ZMod d)≠1 := by
    intro h
    have eq := orderOf_eq_one_iff.mp h
    exact one_ne_zero (by linear_combination eq : (1:ZMod d)=0)
  obtain ⟨t,tp,td⟩ := Nat.exists_prime_and_dvd nd
  have tk : t∣k := td.trans (orderOf_dvd_of_pow_eq_one pd)
  have kd : t∣d-1 := td.trans (ZMod.orderOf_dvd_card_sub_one ud)
  have dr' : d∣r-1 := dr.trans (ZMod.orderOf_dvd_card_sub_one ur)
  have dl := Nat.le_of_dvd (show 0<r-1 by have := rp.two_le; omega) dr'
  have kl := Nat.le_of_dvd (show 0<d-1 by have := dp.two_le; omega) kd
  have dpos := dp.pos
  have rpos := rp.pos
  exact ⟨t,tp,tk,by omega⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem prime_index_below_source {a k r : ℕ} (index : k.Prime) (shape : a+1=2^k)
    (odd : Odd a) (rp : r.Prime) (r2 : r≠2) (r3 : r≠3) (source : r∣2^a+1) : k<r := by
  obtain ⟨t,tp,tk,lt⟩:=index_factor_below_source index.pos shape odd rp r2 r3 source
  exact ((Nat.prime_dvd_prime_iff_eq tp index).mp tk) ▸ lt

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem odd_index_residue {k a : ℕ} (ko : Odd k) (shape : a+1=2^k) :
    a%3=1 := by
  obtain ⟨t,ht⟩ := ko
  have power : (2:ZMod 3)^k=2 := by
    rw [show k=2*t+1 by omega,pow_succ,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow,one_mul]
  have eq := congrArg (fun n : ℕ => (n : ZMod 3)) shape
  push_cast at eq
  rw [power] at eq
  apply (ZMod.natCast_eq_natCast_iff a 1 3).mp
  norm_num
  linear_combination eq

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem normalized_residues {a S : ℕ} (odd : Odd a) (large : 3≤a) (res : a%3=1)
    (source : 2^a+1=3*S) : S%3=1 ∧ S%8=3 := by
  have ao := Nat.odd_iff.mp odd
  have power : (2:ZMod 9)^a=2 := by
    rw [show a=6*(a/6)+1 by omega,pow_succ,pow_mul,show (2:ZMod 9)^6=1 by decide,one_pow,one_mul]
  have r9 : (2^a+1)%9=3 := by
    apply (ZMod.natCast_eq_natCast_iff (2^a+1) 3 9).mp
    push_cast
    rw [power]
    decide
  have eight : 8∣2^a := (pow_dvd_pow 2 large : 2^3∣2^a)
  have z := Nat.mod_eq_zero_of_dvd eight
  rw [source] at r9
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem prime_at_residue {h : ℕ} (hm : h%3=2) : ∃ r,r.Prime ∧ r∣h ∧ r%3=2 := by
  classical
  by_contra! bad
  have nz : h≠0 := by omega
  have all (r : ℕ) (hr : r∈h.primeFactorsList) : r%3=1 := by
    have pr:=Nat.prime_of_mem_primeFactorsList hr
    have d:=Nat.dvd_of_mem_primeFactorsList hr
    have no2:=bad r pr d
    have no0 : r%3≠0 := by
      intro z
      have hh := (Nat.dvd_of_mod_eq_zero z).trans d
      omega
    omega
  have neutral (L : List ℕ) (good : ∀x∈L,x%3=1) : L.prod%3=1 := by
    induction L with
    | nil => decide
    | cons b L ih =>
      rw [List.prod_cons,Nat.mul_mod,good b (by simp),ih (fun q hq => good q (by simp [hq]))]
  have hh:=neutral h.primeFactorsList all
  rw [Nat.prod_primeFactorsList nz] at hh
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- In the residue-one normalized source, distinct factors congruent to two occur together. -/
theorem second_negative {S z : ℕ} (res : S%3=1) (_zp : z.Prime)
    (zd : z∣S) (zr : z%3=2) (simple : ¬z*z∣S) :
    ∃ w,w.Prime ∧ w∣S ∧ w%3=2 ∧ z≠w := by
  obtain ⟨d,eq⟩ := zd
  have dr : d%3=2 := by rw [eq,Nat.mul_mod,zr] at res; omega
  obtain ⟨w,wp,wd,wr⟩ := prime_at_residue dr
  exact ⟨w,wp,eq ▸ wd.mul_left z,wr,fun e => simple (eq ▸ Nat.mul_dvd_mul_left z (e ▸ wd))⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem positive_child {a S B : ℕ}
    (large : ∀r : ℕ,r.Prime → r≠2 → r≠3 → r∣2^a+1 → B<r)
    (power : 2^a+1=3*S) (res : S%8=3) (all : ∀r,r.Prime → r∣S → r%3=1)
    (mod8 : ∀r,r.Prime → r∣2^a+1 → r%8=1 ∨ r%8=3) :
    ∃r w,r.Prime ∧ r∣S ∧ r%24=19 ∧ B<r ∧ w.Prime ∧ w∣(r+1)/4 ∧ w%3=2 := by
  have exists_mark : ∃r : ℕ,r.Prime ∧ r∣S ∧ r%8=3 := by
    by_contra! bad
    have hp (r : ℕ) (hr : r∈S.primeFactorsList) : r%8=1 := by
      have rp := Nat.prime_of_mem_primeFactorsList hr
      have d := Nat.dvd_of_mem_primeFactorsList hr
      exact (mod8 r rp (power ▸ d.mul_left 3)).resolve_right (bad r rp d)
    have neutral (L : List ℕ) (ok : ∀r∈L,r%8=1) : L.prod%8=1 := by
      induction L with
      | nil => decide
      | cons x L ih => rw [List.prod_cons,Nat.mul_mod,ok x (by simp),ih (fun p h => ok p (by simp [h]))]
    have total := neutral S.primeFactorsList hp
    rw [Nat.prod_primeFactorsList (by omega : S≠0)] at total
    omega
  obtain ⟨r,rp,d,r8⟩ := exists_mark
  have r3 := all r rp d
  have size := large r rp (by omega) (by omega) (power ▸ d.mul_left 3)
  have s : (r+1)/4%3=2 := by omega
  obtain ⟨w,wp,wd,w2⟩ := prime_at_residue s
  exact ⟨r,w,rp,d,by omega,size,wp,wd,w2⟩

end E11FermatPredecessor


namespace E11FermatPredecessor
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (S_sq prime_dvd_prime_pow)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem source_alternative {a k S : ℕ} {Q : Finset ℕ}
    (hQ : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^a+1)*8192*(∏q∈Q,(q+1))=2^(a+1)*6561*(∏q∈Q,q))
    (odd : Odd a) (shape : a+1=2^k) (rough : ∀t : ℕ,t.Prime → t∣k → 2^55<t)
    (big : 0<k) (large : 55≤a)
    (power : 2^a+1=3*S)
    (noPair : ¬∃ z w : ℕ,z.Prime ∧ w.Prime ∧ z≠w ∧ z∣2^a+1 ∧ w∣2^a+1 ∧
      3∣z+1 ∧ 3∣w+1 ∧ 2^55≤z ∧ 2^55≤w) :
    (∀r,r.Prime → r∣S → r%3=1) ∧
      ∃r w,r.Prime ∧ r∣S ∧ r%24=19 ∧ 2^55<r ∧ w.Prime ∧ w∣(r+1)/4 ∧ w%3=2 := by
  have k2 : ¬2∣k := by
    intro h
    have no:=rough 2 Nat.prime_two h
    norm_num at no
  have kp : Odd k := Nat.odd_iff.mpr (by omega)
  have size (r : ℕ) (rp : r.Prime) (r2 : r≠2) (r3 : r≠3) (d : r∣2^a+1) : 2^55<r := by
    obtain ⟨t,tp,tk,tr⟩:=index_factor_below_source big shape odd rp r2 r3 d
    exact (rough t tp tk).trans tr
  have am := odd_index_residue kp shape
  obtain ⟨s3,s8⟩ := normalized_residues odd (by omega) am power
  have bk : ∀q : ℕ,q.Prime → q∣6561 → q∈({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=8) Nat.prime_three
  have d2 : ¬2∣2^a+1 := by
    have d := dvd_pow_self 2 odd.pos.ne'
    exact fun h => (by decide : ¬(2:ℕ)∣1) ((Nat.dvd_add_right d).mp h)
  have all (z : ℕ) (zp : z.Prime) (zd : z∣S) : z%3=1 := by
    have zsource : z∣2^a+1 := power ▸ zd.mul_left 3
    have z2 : z≠2 := fun eq => d2 (eq ▸ zsource)
    have z3 : z≠3 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd zd; omega
    have z0 : z%3≠0 := fun h => z3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three zp).mp (Nat.dvd_of_mod_eq_zero h)).symm
    by_contra n1
    have zr : z%3=2 := by omega
    have square : ¬z*z∣S := by
      intro d
      have whole : z*z∣2^a+1 := power ▸ d.mul_left 3
      exact S_sq (fun p h => ⟨(hQ p h).1,(hQ p h).2.1⟩) bk E zp z2 (by simpa using z3)
        ((whole.mul_right 8192).mul_right _)
    obtain ⟨w,wp,wd,wr,ne⟩ := second_negative s3 zp zd zr square
    have wsource : w∣2^a+1 := power ▸ wd.mul_left 3
    have w2 : w≠2 := fun eq => d2 (eq ▸ wsource)
    have hz := size z zp z2 z3 zsource
    have hw := size w wp w2 (by omega) wsource
    exact noPair ⟨z,w,zp,wp,ne,zsource,wsource,Nat.dvd_of_mod_eq_zero (by omega),
      Nat.dvd_of_mod_eq_zero (by omega),by omega,by omega⟩
  exact ⟨all,positive_child size power s8 all
    (fun _ rp hd => UnitaryOddSource.source_mod_eight (Nat.odd_iff.mp odd) rp hd)⟩

end E11FermatPredecessor


namespace E11FermatPredecessor
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem stripped_with_support (n : ℕ) (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (eleven : n.factorization 3=11)
    (five : 5∣n) (odd : padicValNat 2 n%2=1) :
    ∃ Q : Finset ℕ, (∀q∈Q,q∣n) ∧ (∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3) ∧ 5∈Q ∧ 11∈Q ∧ Disjoint Q ({3,7,17,67,83,331,661}:Finset ℕ) ∧
      (2^(padicValNat 2 n)+1)*8192*(∏q∈Q,(q+1))=
        2^(padicValNat 2 n+1)*6561*(∏q∈Q,q) := by
  classical
  have nz : n≠0 := perfect.2.ne'
  have simple : ∀r∈n.primeFactors,r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr h2 h3
    have pr := Nat.prime_of_mem_primeFactors hr
    have hp := pr.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬2≤n.factorization r := fun hh =>
      h3 ((repeated r).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization nz).mpr hh⟩)
    omega
  have h3n : 3∣n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,nz⟩
  obtain ⟨hP,E⟩ := kernel_balance_one perfect h3pf (by decide) simple
  rw [eleven,Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({3}:Finset ℕ))
  have hP3 : 3∉P := by simp [P]
  have hp5 : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,five,nz⟩
  have h5P : 5∈P := by simp [P,hp5]
  have kernel : ∀q : ℕ,q.Prime → q∣3^11 → q∈({3}:Finset ℕ) := prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child,_,_,_,_,_,seed,_⟩ := facts hP kernel E
  have fixed := E1052Strip.forced_fixed child seed
  have stripped := E1052Strip.strip_eleven fixed E
  let Q := P \ {7,17,67,83,331,661}
  have h11 := E1052ElevenForced.eleven_in_simple_primes hP hP3 odd E
  refine ⟨Q,?_,?_,?_,?_,?_,stripped⟩
  · intro p hp
    exact Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp (mem_sdiff.mp hp).1).1)
  · intro q hq
    have pm : q∈P := (mem_sdiff.mp hq).1
    exact ⟨(hP q pm).1,(hP q pm).2,fun h => hP3 (h ▸ pm)⟩
  · exact mem_sdiff.mpr ⟨h5P,by decide⟩
  · exact mem_sdiff.mpr ⟨h11,by decide⟩

  · apply Finset.disjoint_left.mpr
    intro q hq hd
    rcases Finset.mem_insert.mp hd with eq|other
    · subst q; exact hP3 (Finset.mem_sdiff.mp hq).1
    · exact (Finset.mem_sdiff.mp hq).2 other


end E11FermatPredecessor

end FermatLiftSources

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1
open Finset

/-- With fewer than two large paying sources, an index without a small prime
factor has a positive normalized source and a large 19-modulo-24 prime whose
successor supplies an ordinary prime congruent to two modulo three. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k m a : ℕ, a=padicValNat 2 m → 59<k → (2^(2^k)+1 : ℕ).Prime →
    Erdos1052.IsUnitaryPerfect m → (∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣m ↔ p=3) →
    m.factorization 3=11 → m.factorization (2^(2^k)+1)=0 → a+1=2^k →
    (∀j∈({4,6,10,14,21,22,29,46,55,69,82,91,94,106,117,119,121,131,166,183,194,226,303,375,411,443}:Finset ℕ),¬j∣k) →
    (¬∃z w : ℕ,z.Prime ∧ w.Prime ∧ z≠w ∧ z∣2^a+1 ∧ w∣2^a+1 ∧ 3∣z+1 ∧ 3∣w+1 ∧ 2^55≤z ∧ 2^55≤w) →
    ((∃t : ℕ,t.Prime ∧ t∣k ∧ t≤2^55) ∨
      ((∀r : ℕ,r.Prime → r∣(2^a+1)/3 → r%3=1) ∧
        ∃r w : ℕ,r.Prime ∧ r∣(2^a+1)/3 ∧ r%24=19 ∧ 2^55<r ∧ w.Prime ∧
          w∣(r+1)/4 ∧ w%3=2 ∧ r∣m ∧ w∣m)) → k≤K

/-- Two large paying prime roots force nineteen and thirty-one in the
unitary predecessor. Bound the index only on their common support. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k m a : ℕ, a=padicValNat 2 m → 59<k → (2^(2^k)+1 : ℕ).Prime →
    Erdos1052.IsUnitaryPerfect m → (∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣m ↔ p=3) →
    m.factorization 3=11 → m.factorization (2^(2^k)+1)=0 → a+1=2^k →
    (∀j∈({4,6,10,14,21,22,29,46,55,69,82,91,94,106,117,119,121,131,166,183,194,226,303,375,411,443}:Finset ℕ),¬j∣k) →
    (∃z w : ℕ,z.Prime ∧ w.Prime ∧ z≠w ∧ z∣2^a+1 ∧ w∣2^a+1 ∧ 3∣z+1 ∧ 3∣w+1 ∧ 2^55≤z ∧ 2^55≤w) →
    19∣m → 31∣m → k≤K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3.H1 := by
  rintro ⟨A,lone⟩ ⟨B,paired⟩
  refine ⟨max A B,?_⟩
  intro k m index fermat perfect repeated eleven gone exponent sieve
  let a := padicValNat 2 m
  change a+1=2^k at exponent
  have d2 : 2∣2^k := dvd_pow_self 2 (by omega : k≠0)
  have ao : Odd a := Nat.odd_iff.mpr (by omega)
  have lb := Nat.pow_le_pow_right (n:=2) (by decide) (show 6≤k by omega)
  have large : 55≤a := by norm_num at lb; omega
  obtain ⟨Q,inN,hQ,h5,h11,bans,E⟩ := FermatLiftSources.E11FermatPredecessor.stripped_with_support m
    perfect repeated eleven (ElevenLeaves.five_dvd_unitary m perfect repeated eleven) (Nat.odd_iff.mp ao)
  change (2^a+1)*8192*(∏q∈Q,(q+1))=2^(a+1)*6561*(∏q∈Q,q) at E
  by_cases two : ∃z w : ℕ,z.Prime ∧ w.Prime ∧ z≠w ∧ z∣2^a+1 ∧ w∣2^a+1 ∧
      3∣z+1 ∧ 3∣w+1 ∧ 2^55≤z ∧ 2^55≤w
  · have original := two
    obtain ⟨z,w,zp,wp,ne,zs,ws,zc,wc,zb,wb⟩ := two
    have supported := FermatLiftSources.E11FermatPredecessor.two_negative_large hQ h5 h11 bans E
      (Nat.odd_iff.mp ao) large zp wp ne zs ws zc wc zb wb
    exact (paired k m a rfl index fermat perfect repeated eleven gone exponent sieve original
      (inN _ supported.1) (inN _ supported.2)).trans (le_max_right _ _)
  · apply (le_max_left A B).trans' (lone k m a rfl index fermat perfect repeated eleven gone exponent sieve two ?_)
    by_cases small : ∃t : ℕ,t.Prime ∧ t∣k ∧ t≤2^55
    · exact Or.inl small
    apply Or.inr
    have rough (t : ℕ) (tp : t.Prime) (d : t∣k) : 2^55<t := by
      by_contra! h
      exact small ⟨t,tp,d,h⟩
    obtain ⟨S,source⟩ : 3∣2^a+1 := by simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow 2 1 ao
    obtain ⟨yes,r,w,rp,rs,r24,rb,wp,wd,w3⟩ :=
      FermatLiftSources.E11FermatPredecessor.source_alternative hQ E ao exponent rough (by omega) large source two
    have quo : (2^a+1)/3=S := by rw [source, Nat.mul_div_cancel_left S (by decide)]
    rw [quo]
    have bk : ∀p : ℕ,p.Prime → p∣6561 → p∈({3}:Finset ℕ) :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (e:=8) Nat.prime_three
    obtain ⟨child,root,_,_,_,_,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
      (fun p h => ⟨(hQ p h).1,(hQ p h).2.1⟩) bk E
    have rmem : r∈Q := root r rp (by omega) (by simp; omega) (source ▸ rs.mul_left 3)
    have succ : w∣r+1 := by
      calc w ∣ (r+1)/4 := wd
           _ ∣ 4*((r+1)/4) := dvd_mul_left _ _
           _ = r+1 := by omega
    have w2 : w≠2 := by rintro rfl; omega
    have wmem := child w wp w2 (by simp; omega) r rmem succ
    exact ⟨yes,r,w,rp,rs,r24,rb,wp,wd,w3,inN _ rmem,inN _ wmem⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1
