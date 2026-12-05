import OMAStatements.S_oeis_a353638

namespace OMA.ShiftDivisors
open Nat Finset ArithmeticFunction OMA.S_oeis_a353638



private theorem prev_inj {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (p2 : p≠2) (q2 : q≠2) (eq : (Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)) = (Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1))) : p=q := by
  have pos {x : ℕ} (pr : x.Prime) (ne : x≠2) : 0 < Nat.count Nat.Prime x := by
    by_contra! h
    have e := Nat.nth_count pr
    rw [show Nat.count Nat.Prime x=0 by omega, Nat.nth_prime_zero_eq_two] at e
    exact ne e.symm
  have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective eq
  change Nat.count Nat.Prime p-1 = Nat.count Nat.Prime q-1 at h
  have pc := pos pp p2
  have qc := pos qp q2
  rw [← Nat.nth_count pp, ← Nat.nth_count qp]
  congr 1
  omega

/-- The exponent of each odd prime survives, at the preceding prime. -/
theorem shifted_val (n p : ℕ) (pp : p.Prime) (p2 : p ≠ 2) :
    (A064989 n).factorization ((Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1))) = n.factorization p := by
  classical
  let f : ℕ → ℕ := fun q => (if q=2 then 1 else (Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1)))^n.factorization q
  have ef : A064989 n = ∏ q ∈ n.primeFactors, f q := rfl
  have nonzero (q : ℕ) : f q ≠ 0 := by
    by_cases h : q=2
    · simp [f,h]
    · exact pow_ne_zero _ (by simpa [h] using (Nat.prime_nth_prime (Nat.count Nat.Prime q-1)).ne_zero)
  rw [ef,Nat.factorization_prod (fun q _ => nonzero q),Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single p]
  · simp [f,p2,(Nat.prime_nth_prime (Nat.count Nat.Prime p-1)).factorization_pow]
  · intro q hq ne
    by_cases h2 : q=2
    · simp [f,h2]
    · have qp := Nat.prime_of_mem_primeFactors hq
      have diff : (Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1)) ≠ (Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)) := fun h => ne (prev_inj qp pp h2 p2 h)
      change ((if q = 2 then 1 else (Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1)))^n.factorization q).factorization ((Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1))) = 0
      have prevPrime : ((Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1))).Prime := Nat.prime_nth_prime _
      rw [if_neg h2,prevPrime.factorization_pow]
      simp [Ne.symm diff]
  · intro hp
    have e : n.factorization p=0 := by simpa [← Nat.support_factorization] using hp
    simp [f,e]

private theorem eq_dyadic {m n : ℕ} (hm : m≠0) (hn : Odd n) (eq : A064989 m=A064989 n) :
    m=2^(m.factorization 2)*n := by
  have nz : n≠0 := by intro h; simp [h] at hn
  apply Nat.eq_of_factorization_eq hm (Nat.mul_ne_zero (pow_ne_zero _ (by decide)) nz)
  intro p
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) nz, Nat.prime_two.factorization_pow, Finsupp.add_apply]
  by_cases p2 : p=2
  · subst p
    have nd : ¬ 2 ∣ n := by simpa [← even_iff_two_dvd] using Nat.not_even_iff_odd.mpr hn
    simp [Nat.factorization_eq_zero_of_not_dvd nd] 
  · rw [Finsupp.single_eq_of_ne p2,zero_add]
    by_cases pp : p.Prime
    · rw [← shifted_val m p pp p2,← shifted_val n p pp p2,eq]
    · simp [Nat.factorization_eq_zero_of_not_prime _ pp]


private lemma sigma_gt {n : ℕ} (hn : 1<n) : n < sigma 1 n := by
  have h := Finset.single_le_sum (f:=id) (fun (d : ℕ) _ => Nat.zero_le d) (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  change 1 ≤ ∑ d ∈ n.properDivisors, d at h
  omega

private lemma not_self_geom {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ¬p ∣ ∑ i ∈ Finset.range (e+1), p^i := by
  rw [Finset.sum_range_succ']
  simp only [pow_succ',←Finset.mul_sum,pow_zero]
  intro h
  have : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_right p _)).mpr h
  exact hp.not_dvd_one this

private lemma shared_factor {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q<p)
    (hE : 0<E) (dvd : p ∣ ∑ i ∈ Finset.range E, q^i) : 1 < Nat.gcd (p-1) E := by
  let : Fact p.Prime := ⟨hp⟩
  have z : (q:ZMod p)≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hq.pos hlt
  have no : (q:ZMod p)≠1 := by
    rw [←Nat.cast_one (R:=ZMod p),ne_eq,ZMod.natCast_eq_natCast_iff']
    simpa [Nat.mod_eq_of_lt hlt,Nat.mod_eq_of_lt hp.one_lt] using hq.ne_one
  have sumzero := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  push_cast at sumzero
  have e : (q : ZMod p)^E=1 := by
    have g := geom_sum_mul (q:ZMod p) E
    rw [sumzero,zero_mul] at g
    exact sub_eq_zero.mp g.symm
  have u := @orderOf_dvd_iff_pow_eq_one _ _ (q:ZMod p) E |>.mpr e
  have v : orderOf (q:ZMod p) ∣ p-1 := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one z)
  have both := Nat.dvd_gcd v u
  have nz := Nat.pos_of_dvd_of_pos u hE
  have ne := mt orderOf_eq_one_iff.mp no
  have pos := Nat.gcd_pos_of_pos_right (p-1) hE
  have bound := Nat.le_of_dvd pos both
  omega

/-- The largest prime must receive a contribution from a strictly smaller prime
    with exponent at least two and a shared divisor of the two order bounds. -/
theorem largest_witness {n : ℕ} (hn : 1<n) (ho : Odd n) (hd : n ∣ sigma 1 n) :
    ∃ P ∈ n.primeFactors, (∀ x ∈ n.primeFactors, x≤P) ∧
      ∃ q ∈ n.primeFactors, q<P ∧ 2≤n.factorization q ∧ 1<Nat.gcd (P-1) (n.factorization q+1) ∧
        P ∣ ∑ i ∈ Finset.range (n.factorization q+1), q^i := by
  let ne := Nat.nonempty_primeFactors.mpr hn
  let P := n.primeFactors.max' ne
  have mem : P∈n.primeFactors := Finset.max'_mem _ _
  have largest (q : ℕ) (hq : q∈n.primeFactors) : q≤P := Finset.le_max' _ q hq
  have pp := Nat.prime_of_mem_primeFactors mem
  have pd := Nat.dvd_of_mem_primeFactors mem
  have pd' := pd.trans hd
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (by omega : n≠0)] at pd'
  simp only [mul_one] at pd'
  obtain ⟨q,qmem,contrib⟩ := (pp.prime.dvd_finsetProd_iff _).mp pd'
  have qp := Nat.prime_of_mem_primeFactors qmem
  have lt : q<P := lt_of_le_of_ne (largest _ qmem) (fun h => by subst q; exact not_self_geom pp _ contrib)
  have pOdd : Odd P := Odd.of_dvd_nat ho pd
  have qOdd : Odd q := Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors qmem)
  have pq : q+1<P := by obtain ⟨a,ha⟩ := pOdd; obtain ⟨b,hb⟩ := qOdd; omega
  have big : 2≤n.factorization q := by
    have pos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (show q∈n.factorization.support from qmem))
    by_contra! h
    rw [show n.factorization q=1 by omega] at contrib
    have small : P∣q+1 := by simpa [Finset.sum_range_succ,add_comm] using contrib
    exact Nat.not_dvd_of_pos_of_lt (by omega) pq small
  exact ⟨P,mem,largest,q,qmem,lt,big,shared_factor pp qp lt (by omega) contrib,contrib⟩


/-- A uniform upper bound on the possible multiplier uses only the prime support. -/
theorem radical_bound {n k : ℕ} (hn : 1<n) (eq : sigma 1 n=2^k*n) :
    2^k * (∏ p ∈ n.primeFactors, (p-1)) < ∏ p ∈ n.primeFactors, p := by
  let s := n.primeFactors
  let g := fun p : ℕ => ∑ j ∈ Finset.range (n.factorization p+1), p^j
  have sg : sigma 1 n = ∏ p ∈ s, g p := by
    simpa [s,g] using (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) (n:=n) (by omega))
  have low {p : ℕ} (h : p∈s) : 1<p := (Nat.prime_of_mem_primeFactors h).one_lt
  have pos (p : ℕ) : 0<g p := by
    have := Finset.single_le_sum (f:=fun j => p^j) (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ (n.factorization p)))
    have h : 1 ≤ g p := by simpa only [g,pow_zero] using this
    omega
  have strict (p : ℕ) (hp : p∈s) : g p*(p-1)<p^(n.factorization p)*p := by
    have := geom_sum_mul_add (p-1) (n.factorization p+1)
    rw [Nat.sub_add_cancel (low hp).le,pow_succ] at this
    change (∑ j ∈ Finset.range (n.factorization p+1), p^j)*(p-1)<_
    omega
  have b := Finset.prod_lt_prod_of_nonempty (fun p hp => Nat.mul_pos (pos p) (by have := low hp; omega)) strict (Nat.nonempty_primeFactors.mpr hn)
  simp only [Finset.prod_mul_distrib] at b
  rw [←sg,eq] at b
  have pr : (∏ p ∈ s, p^n.factorization p) = n := (Nat.prod_primeFactors_pow_factorization (n:=n) (by omega)).symm
  rw [pr] at b
  exact (Nat.mul_lt_mul_left (by omega : 0<n)).mp (by simpa [s,mul_assoc,mul_left_comm,mul_comm] using b)

private lemma even_geom {p e : ℕ} (oddp : Odd p) (odde : Odd e) :
    2 ∣ ∑ j ∈ Finset.range (e+1), p^j := by
  apply (ZMod.natCast_eq_zero_iff _ 2).mp
  have po : (p : ZMod 2)=1 := by
    rw [← Nat.cast_one (R:= ZMod 2), ZMod.natCast_eq_natCast_iff']
    simpa using Nat.odd_iff.mp oddp
  push_cast
  simp only [po,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  exact (ZMod.natCast_eq_zero_iff _ 2).mpr (by obtain ⟨j,h⟩ := odde; omega)

/-- Every odd exponent contributes a factor two to the divisor sum. -/
theorem odd_count_bound {n k : ℕ} (hn : 1<n) (oddn : Odd n) (eq : sigma 1 n=2^k*n) :
    (n.primeFactors.filter (fun p => Odd (n.factorization p))).card ≤ k := by
  let g := fun p : ℕ => ∑ j ∈ Finset.range (n.factorization p+1), p^j
  have sg : sigma 1 n = ∏ p ∈ n.primeFactors, g p := by
    simpa [g] using (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) (n:=n) (by omega))
  let S := n.primeFactors.filter (fun p => Odd (n.factorization p))
  have hdiv : 2^S.card ∣ ∏ p ∈ S, g p := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have h := Finset.mem_filter.mp hp
    exact even_geom (Odd.of_dvd_nat oddn (Nat.dvd_of_mem_primeFactors h.1)) h.2
  have d := hdiv.trans (Finset.prod_dvd_prod_of_subset _ _ g (Finset.filter_subset _ _))
  rw [← sg,eq] at d
  have cop : Nat.Coprime (2^S.card) n := (Nat.coprime_two_left.mpr oddn).pow_left _
  have bound := (Nat.le_of_dvd (by positivity : 0<2^k) (cop.dvd_of_dvd_mul_right d))
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound


theorem shift_dyadic (n k : ℕ) (hn : n ≠ 0) : A064989 (2^k*n)=A064989 n := by
  unfold A064989
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hn,Nat.prime_two.factorization_pow,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)]
  rw [Finsupp.prod_single_index (by simp)]
  simp only [↓reduceIte,one_pow,one_mul]

/-- The prime-shift equality detects exactly the odd multiperfect numbers whose multiplier is a power of two. -/
theorem equality_iff {n : ℕ} (hn : 1<n) (oddn : Odd n) :
    A064989 (sigma 1 n) = A064989 n ↔ ∃ k : ℕ, 0<k ∧ sigma 1 n=2^k*n := by
  have gt := sigma_gt hn
  constructor
  · intro e
    have m := eq_dyadic (by omega) oddn e
    refine ⟨_,?_,m⟩
    by_contra! hz
    rw [show (sigma 1 n).factorization 2 = 0 by omega] at m
    simp at m
    omega
  · rintro ⟨k,_,e⟩
    rw [e,shift_dyadic n k (by omega)]


/-- The twenty smallest odd primes already maximize this product among any
    twenty odd primes. Its value is less than four. -/
private lemma small_support (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime ∧ 3≤p) (hcard : S.card≤20) :
    (∏ p ∈ S, ((p:ℚ)/((p:ℚ)-1))) < 4 := by
  let B := (Finset.Icc 3 73).filter Nat.Prime
  let f (p : ℕ) : ℚ := (72*(p:ℚ))/(73*((p:ℚ)-1))
  have pos (p : ℕ) (hp : 3≤p) : 0≤f p := by
    have : (3:ℚ)≤p := by exact_mod_cast hp
    have hx : (0:ℚ) < (p:ℚ)-1 := by linarith
    dsimp [f]; positivity
  have hb (p : ℕ) (hp : p∈B) : 1≤f p := by
    obtain ⟨⟨lo,hi⟩,_⟩ := (show (3≤p ∧ p≤73) ∧ p.Prime by simpa [B] using hp)
    have h : (3:ℚ)≤p := by exact_mod_cast lo
    have hx : (0:ℚ) < (p:ℚ)-1 := by linarith
    apply (le_div_iff₀ (by positivity : (0:ℚ)<73*((p:ℚ)-1))).mpr
    have u : (p:ℚ)≤73 := by exact_mod_cast hi
    linarith
  have out (p : ℕ) (hp : p∈S\B) : f p≤1 := by
    obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨pp,lo⟩ := pr p hs
    have high : 73<p := by
      by_contra! hl
      exact hn (by simp [B,pp,lo,hl])
    have h : (73:ℚ)<p := by exact_mod_cast high
    have hx : (0:ℚ) < (p:ℚ)-1 := by linarith
    apply (div_le_iff₀ (by positivity : (0:ℚ)<73*((p:ℚ)-1))).mpr
    linarith
  have inside : (∏ p ∈ S∩B, f p) ≤ ∏ p ∈ B, f p := Finset.prod_le_prod_of_subset_of_one_le
    Finset.inter_subset_right (fun p hp => pos p (pr p (Finset.mem_inter.mp hp).1).2) (fun p hp _ => hb p hp)
  have outside := Finset.prod_le_one (fun p hp => pos p (pr p (Finset.mem_sdiff.mp hp).1).2) out
  have cmp : (∏ p ∈ S, f p) ≤ ∏ p ∈ B, f p := by
    rw [←Finset.prod_inter_mul_prod_sdiff S B]
    exact (mul_le_of_le_one_right (Finset.prod_nonneg fun p hp => pos p (pr p (Finset.mem_inter.mp hp).1).2) outside).trans inside
  have degree : (73/72:ℚ)^S.card ≤ (73/72:ℚ)^20 := pow_le_pow_right₀ (by norm_num) hcard
  have prodForm : (∏ p ∈ S, ((p:ℚ)/((p:ℚ)-1))) = (73/72:ℚ)^S.card * ∏ p ∈ S, f p := by
    rw [← Finset.prod_const, ←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have h : (3:ℚ)≤p := by exact_mod_cast (pr p hp).2
    have hx : (p:ℚ)-1≠0 := by linarith
    dsimp [f]; field_simp
  rw [prodForm]
  apply lt_of_le_of_lt (mul_le_mul degree cmp (Finset.prod_nonneg (fun p hp => pos p (pr p hp).2)) (by positivity))
  change (73/72:ℚ)^20 * ∏ p ∈ (Finset.Icc 3 73).filter Nat.Prime, 72*(p:ℚ)/(73*((p:ℚ)-1)) < 4
  decide +kernel

theorem many_primes {n k : ℕ} (hn : 1<n) (ho : Odd n) (hk : 2≤k) (eq : sigma 1 n=2^k*n) : 21≤n.primeFactors.card := by
  by_contra! small
  have pr (p : ℕ) (hp : p∈n.primeFactors) : p.Prime ∧ 3≤p := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have od := Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hp)
    have := pp.two_le
    obtain ⟨t,ht⟩ := od
    exact ⟨pp,by omega⟩
  have rat := small_support n.primeFactors pr (by omega)
  rw [Finset.prod_div_distrib] at rat
  have denpos : 0 < ∏ p ∈ n.primeFactors, ((p:ℚ)-1) := Finset.prod_pos (fun p hp => by
    have : (3:ℚ)≤p := by exact_mod_cast (pr p hp).2
    linarith)
  have rat' := (div_lt_iff₀ denpos).mp rat
  have h := radical_bound hn eq
  have four : 4 ≤ 2^k := (by simpa using (Nat.pow_le_pow_right (by decide : 0<2) hk))
  have bad := lt_of_le_of_lt (Nat.mul_le_mul_right (∏ p ∈ n.primeFactors, (p-1)) four) h
  have cast0 : ((4 * (∏ p ∈ n.primeFactors, (p-1)) : ℕ):ℚ) < ((∏ p ∈ n.primeFactors, p : ℕ):ℚ) := by exact_mod_cast bad
  have cast : (4:ℚ) * (∏ p ∈ n.primeFactors, ((p-1:ℕ):ℚ)) < ∏ p ∈ n.primeFactors, (p:ℚ) := by simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_ofNat] using cast0
  have same : (∏ p ∈ n.primeFactors, ((p-1:ℕ):ℚ))=∏ p ∈ n.primeFactors, ((p:ℚ)-1) :=
    Finset.prod_congr rfl fun p hp => by rw [Nat.cast_sub (by have := (pr p hp).2; omega),Nat.cast_one]
  rw [same] at cast
  linarith


/-- If every prime exponent is even, every geometric factor is odd. -/
theorem odd_exponent_witness {n k : ℕ} (hn : 1<n) (oddn : Odd n) (hk : 0<k)
    (eq : sigma 1 n=2^k*n) : ∃ p ∈ n.primeFactors, Odd (n.factorization p) := by
  by_contra! allEven
  have d : 2 ∣ sigma 1 n := by
    rw [eq]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 hk.ne') n
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (by omega : n≠0)] at d
  simp only [mul_one] at d
  obtain ⟨p,hp,ev⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp d
  have o := Odd.of_dvd_nat oddn (Nat.dvd_of_mem_primeFactors hp)
  have po : (p : ZMod 2)=1 := by
    rw [← Nat.cast_one (R:=ZMod 2),ZMod.natCast_eq_natCast_iff']; simpa using Nat.odd_iff.mp o
  have z := (ZMod.natCast_eq_zero_iff _ 2).mpr ev
  push_cast at z
  simp only [po,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at z
  have dv := (ZMod.natCast_eq_zero_iff _ 2).mp z
  have notOdd := allEven p hp
  simp only [Nat.odd_iff] at notOdd
  omega

end OMA.ShiftDivisors

namespace OMA.R_oeis_a353638_R1
open Nat Finset ArithmeticFunction OMA.S_oeis_a353638

/-- Ordinary odd perfect numbers would need one odd exponent and the displayed
    prime chain, as well as the strict product bound. -/
def H1 : Prop := ∀ n : ℕ, 1<n → Odd n →
  (n.primeFactors.filter (fun p => Odd (n.factorization p))).card=1 →
  2*(∏ p ∈ n.primeFactors, (p-1)) < ∏ p ∈ n.primeFactors, p →
  (∃ P ∈ n.primeFactors, (∀ x ∈ n.primeFactors, x≤P) ∧ ∃ q ∈ n.primeFactors, q<P ∧ 2≤n.factorization q ∧ 1<Nat.gcd (P-1) (n.factorization q+1) ∧ P ∣ ∑ i ∈ Finset.range (n.factorization q+1), q^i) → ¬n.Perfect

/-- For a higher power of two, isolate odd inputs with at least 21 prime
    divisors and the necessary exponent and prime-chain restrictions. -/
def H2 : Prop := ∀ n k : ℕ, 1<n → Odd n → 2≤k → 21≤n.primeFactors.card →
  0<(n.primeFactors.filter (fun p => Odd (n.factorization p))).card →
  (n.primeFactors.filter (fun p => Odd (n.factorization p))).card≤k →
  2^k*(∏ p ∈ n.primeFactors, (p-1)) < ∏ p ∈ n.primeFactors, p →
  (∃ P ∈ n.primeFactors, (∀ x ∈ n.primeFactors, x≤P) ∧ ∃ q ∈ n.primeFactors, q<P ∧ 2≤n.factorization q ∧ 1<Nat.gcd (P-1) (n.factorization q+1) ∧ P ∣ ∑ i ∈ Finset.range (n.factorization q+1), q^i) → sigma 1 n≠2^k*n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a353638.main := by
  intro ordinary higher n hn
  by_cases oddn : Odd n
  · have modn := Nat.odd_iff.mp oddn
    have neq : A064989 (sigma 1 n) ≠ A064989 n := by
      intro e
      obtain ⟨k,hk,eq⟩ := (OMA.ShiftDivisors.equality_iff hn oddn).mp e
      have dvd : n∣sigma 1 n := by rw [eq]; exact dvd_mul_left _ _
      have chain := OMA.ShiftDivisors.largest_witness hn oddn dvd
      have rb := OMA.ShiftDivisors.radical_bound hn eq
      have ob := OMA.ShiftDivisors.odd_count_bound hn oddn eq
      obtain ⟨p,pm,pe⟩ := OMA.ShiftDivisors.odd_exponent_witness hn oddn hk eq
      have nz : 0 < (n.primeFactors.filter (fun x => Odd (n.factorization x))).card := Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨pm,pe⟩⟩
      by_cases one : k=1
      · subst k
        have perf : n.Perfect := (Nat.perfect_iff_sum_divisors_eq_two_mul (by omega)).mpr (by simpa [sigma_one_apply] using eq)
        exact ordinary n hn oddn (by omega) (by simpa using rb) chain perf
      · exact higher n k hn oddn (by omega) (OMA.ShiftDivisors.many_primes hn oddn (by omega) eq) nz ob rb chain eq
    rcases lt_or_gt_of_ne neq with h|h
    · simp [a,b,oddn,modn,h,not_lt_of_gt h]
    · simp [a,b,oddn,modn,h,not_lt_of_gt h]
  · have modn : n%2=0 := by rw [Nat.odd_iff] at oddn; omega
    simp [a,b,oddn,modn]

end OMA.R_oeis_a353638_R1
