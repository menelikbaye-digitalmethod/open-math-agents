import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2

/-!
The two Aurifeuillean factors at a ternary index divisible by three give
two distinct primitive primes at each order 6p^k. Each factor separately
exceeds the entire preceding seed. Squarefreeness therefore guarantees a
new prime in each one. At an ordinary prime-power index, reduction modulo
four selects a primitive prime whose successor is divisible by four when
p is three modulo four.

The base-three factorization is classical. See S. Wagstaff, “Algebraic
factors of b^n-1 and b^n+1”, and A. Schinzel, “On primitive prime factors of
a^n-b^n” (1962) for the general primitive-factor theory. The earlier
ternary cyclotomic lemma `two_classes` gives one prime at each order 6d
in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R2.H1.R1.H1.R1.
The unitary product, odd-power quotient congruence and formalization of
Subbarao and Warren's fixed-prime-count finiteness theorem are from
@adammcarter. The ternary count adapts the argument in @jacklarmer's
PR #40468.

Credit: @UlteriorAI
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2_H4_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul exists_quot_mod)

private theorem odd_index_dvd {d e : ℕ} (he : Odd e) (hd : d ∣ e) :
    3 ^ d + 1 ∣ 3 ^ e + 1 := by
  obtain ⟨k, rfl⟩ := hd
  have odd := (Nat.odd_mul.mp he).2
  simpa only [pow_mul, one_pow] using odd.nat_add_dvd_pow_add_pow (3 ^ d) 1

private theorem subtract_old_primes {x old : ℕ} (hs : Squarefree x)
    (h : old < x) (pos : 0 < old) : ∃ q : ℕ, q.Prime ∧ q ∣ x ∧ ¬ q ∣ old := by
  by_contra! all
  have sub : x.primeFactors ⊆ old.primeFactors := by
    intro q hq
    have pr := Nat.prime_of_mem_primeFactors hq
    exact Nat.mem_primeFactors.mpr ⟨pr, all q pr (Nat.dvd_of_mem_primeFactors hq), pos.ne'⟩
  have dv := (Nat.prod_primeFactors_dvd_iff pos.ne').mpr sub
  rw [Nat.prod_primeFactors_of_squarefree hs] at dv
  exact (Nat.not_le_of_lt h) (Nat.le_of_dvd pos dv)

private theorem neg_power {q d : ℕ} (h : q ∣ 3 ^ d + 1) : (3 : ZMod q) ^ d = -1 := by
  apply eq_neg_of_add_eq_zero_left
  simpa using (ZMod.natCast_eq_zero_iff _ _).mpr h

private theorem dvd_of_neg_power {q d : ℕ} (h : (3 : ZMod q) ^ d = -1) :
    q ∣ 3 ^ d + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  simp [h]

/-- Strip an odd multiplier when the order already divides twice the smaller index. -/
private theorem descend_minus_one {q d k : ℕ} (odd : Odd k)
    (per : orderOf (3 : ZMod q) ∣ 2 * d) (seed : q ∣ 3 ^ (d * k) + 1) :
    q ∣ 3 ^ d + 1 := by
  obtain ⟨j, rfl⟩ := odd
  have unit := orderOf_dvd_iff_pow_eq_one.mp per
  have neg := neg_power seed
  rw [show d * (2*j+1) = (2*d)*j+d by ring, pow_add, pow_mul, unit, one_pow, one_mul] at neg
  exact dvd_of_neg_power neg

private theorem half_period {q d : ℕ} (seed : q ∣ 3 ^ d + 1) :
    orderOf (3 : ZMod q) ∣ 2 * d := by
  apply orderOf_dvd_of_pow_eq_one
  rw [two_mul, pow_add, neg_power seed]
  simp

private theorem no_full_period {q d : ℕ} (big : 2 < q) (seed : q ∣ 3 ^ d + 1) :
    ¬ orderOf (3 : ZMod q) ∣ d := by
  have : Fact (2 < q) := ⟨big⟩
  intro hd
  exact ZMod.neg_one_ne_one ((neg_power seed).symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd))

/-- A proper divisor of N still divides N/r for some prime cofactor r. -/
private theorem exact_period {o N : ℕ} (div : o ∣ N)
    (full : ∀ r : ℕ, r.Prime → r ∣ N → ¬ o ∣ N / r) : o = N := by
  obtain ⟨c, hc⟩ := div
  by_cases one : c = 1
  · simpa [one] using hc.symm
  obtain ⟨r, hr, t, ht⟩ := Nat.exists_prime_and_dvd one
  have eq : N = (o*t)*r := by rw [hc, ht]; ring
  have rd : r ∣ N := eq ▸ dvd_mul_left _ _
  apply False.elim (full r hr rd ?_)
  rw [eq, Nat.mul_div_cancel _ hr.pos]
  exact dvd_mul_right _ _

private theorem order_two_level {p k q : ℕ} (pp : p.Prime) (ql : 2 < q)
    (seed : q ∣ 3 ^ (p ^ (k+1)) + 1) (fresh : ¬q ∣ 3 ^ (p ^ k) + 1)
    (odd : Odd p) : orderOf (3 : ZMod q) = 2 * p ^ (k+1) := by
  apply exact_period (half_period seed)
  intro r pr rd
  rcases pr.dvd_mul.mp rd with h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h
    subst r
    simpa using no_full_period ql seed
  · have eq := (Nat.prime_dvd_prime_iff_eq pr pp).mp (pr.dvd_of_dvd_pow h)
    subst r
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ pp.pos]
    intro per
    exact fresh (descend_minus_one odd per (by simpa [pow_succ] using seed))

private theorem order_six_level {p k q : ℕ} (pp : p.Prime) (ql : 2 < q)
    (seed : q ∣ 3 ^ (3 * p ^ (k+1)) + 1) (low : ¬ q ∣ 3 ^ (p ^ (k+1)) + 1)
    (previous : ¬ q ∣ 3 ^ (3 * p ^ k) + 1) (odd : Odd p) :
    orderOf (3 : ZMod q) = 6 * p ^ (k+1) := by
  have h6 : 6 * p^(k+1) = 2 * (3 * p^(k+1)) := by omega
  apply exact_period (h6 ▸ half_period seed)
  intro r pr rd
  rcases pr.dvd_mul.mp rd with h | h
  · have small : r = 2 ∨ r = 3 := by
      rw [show (6:ℕ) = 2*3 by decide] at h
      rcases pr.dvd_mul.mp h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp h)
    rcases small with rfl | rfl
    · rw [h6, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact no_full_period ql seed
    · rw [show 6*p^(k+1) = (2*p^(k+1))*3 by ring, Nat.mul_div_cancel _ (by decide : 0<3)]
      exact fun per => low (descend_minus_one (by decide : Odd 3) per (by simpa [Nat.mul_comm] using seed))
  · have eq := (Nat.prime_dvd_prime_iff_eq pr pp).mp (pr.dvd_of_dvd_pow h)
    subst r
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ pp.pos]
    intro per
    apply previous (descend_minus_one odd (by simpa only [← Nat.mul_assoc] using per) ?_)
    simpa [pow_succ, Nat.mul_assoc] using seed

-- The elementary mod-four prime-factor argument is adapted from @jacklarmer's
-- GeneralZ.prime_three_mod_four.
private theorem prime_three_mod_four (M : ℕ) (res : M % 4 = 3) :
    ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q % 4 = 3 := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    let q := M.minFac
    have prime : q.Prime := Nat.minFac_prime (by omega)
    have div : q ∣ M := Nat.minFac_dvd M
    by_cases good : q % 4 = 3
    · exact ⟨q, prime, div, good⟩
    obtain ⟨u, hu⟩ := div
    have prod : (q % 4 * (u % 4)) % 4 = 3 := by rwa [← Nat.mul_mod, ← hu]
    have ures : u % 4 = 3 := by
      have := Nat.mod_lt q (by decide : 0 < 4)
      have := Nat.mod_lt u (by decide : 0 < 4)
      interval_cases x : q % 4 <;> interval_cases y : u % 4 <;> simp_all
    have lt : u < M := by
      rw [hu]
      simpa using Nat.mul_lt_mul_of_pos_right prime.one_lt (show 0 < u by omega)
    obtain ⟨r, rp, rd, rr⟩ := ih u lt ures
    exact ⟨r, rp, rd.trans (hu ▸ dvd_mul_left _ _), rr⟩

/-- At every prime-power divisor of e, there is a simple prime of the
specified order. When p is 3 mod 4 it can be chosen to be 3 mod 4. -/
theorem ordinary_order_witness {e p k : ℕ} (oe : Odd e) (pp : p.Prime) (big : 5 ≤ p)
    (dv : p^(k+1) ∣ e)
    (square : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q*q ∣ 3^e+1) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ 3^e+1 ∧ orderOf (3 : ZMod q) = 2*p^(k+1) ∧
      (p % 4 = 3 → q % 4 = 3) := by
  let u := p^k
  let d := p^(k+1)
  have odd := pp.odd_of_ne_two (by omega)
  have uodd : Odd u := odd.pow
  have u0 : 0 < u := pow_pos pp.pos _
  have du : d = u*p := pow_succ _ _
  have ud : u < d := by rw [du]; simpa using Nat.mul_lt_mul_of_pos_left pp.one_lt u0
  have lift := odd_index_dvd oe dv
  obtain ⟨F, prod, residue⟩ := exists_quot_mod (z := 3^u) odd
  have eq : (3^u+1)*F = 3^d+1 := by simpa only [du, pow_mul, Nat.add_comm 1] using prod.symm
  have four : 4 ∣ 3^u+1 := by
    have := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3.three_pow_mod_eight_odd uodd
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have res : F % 4 = p % 4 := Nat.ModEq.of_dvd four residue
  have gt := Nat.pow_lt_pow_right (by decide : 1 < 3) ud
  have Fbig : F ≠ 1 := by intro h; simp [h] at eq; omega
  have fodd : F % 2 = 1 := by have := Nat.odd_iff.mp odd; omega
  obtain ⟨q, qp, qF, qres⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ F ∧ (p%4=3 → q%4=3) := by
    by_cases ph : p%4=3
    · obtain ⟨q, hq, hd, hm⟩ := prime_three_mod_four F (res.trans ph)
      exact ⟨q,hq,hd,fun _ => hm⟩
    · obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd Fbig
      exact ⟨q,hq,hd,fun h => (ph h).elim⟩
  have q2 : q ≠ 2 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd qF; omega
  have small : q ∣ 3^d+1 := eq ▸ dvd_mul_of_dvd_right qF _
  have fresh : ¬ q ∣ 3^u+1 := by
    intro old
    exact square q qp q2 (((mul_dvd_mul old qF).trans (dvd_of_eq eq)).trans lift)
  exact ⟨q, qp, q2, small.trans lift,
    order_two_level pp (by have := qp.two_le; omega) small fresh odd, qres⟩

/-- The two signs in the base-three Aurifeuillean factorization produce
distinct primitive divisors at every 6p^(k+1) in this branch. -/
theorem paired_order_witnesses {e p k : ℕ} (oe : Odd e) (pp : p.Prime) (big : 5 ≤ p)
    (dv : 3 * p^(k+1) ∣ e)
    (square : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q*q ∣ 3^e+1) :
    let d := p^(k+1)
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧
      q ∣ 3^d+1-3^(d/2+1) ∧ r ∣ 3^d+1+3^(d/2+1) ∧
      q ∣ 3^e+1 ∧ r ∣ 3^e+1 ∧
      orderOf (3 : ZMod q) = 6*d ∧ orderOf (3 : ZMod r) = 6*d := by
  let u := p^k
  let d := p^(k+1)
  change ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ _ ∣ _ ∧ _ ∣ _ ∧ _ ∣ _ ∧ _ ∣ _ ∧
    orderOf (3 : ZMod q) = 6*d ∧ orderOf (3 : ZMod r) = 6*d
  let x := 3^d
  let y := 3^(d/2+1)
  let L := x+1-y
  let U := x+1+y
  have odd := pp.odd_of_ne_two (by omega)
  have u0 : 0 < u := pow_pos pp.pos _
  have dodd : d % 2 = 1 := Nat.odd_iff.mp odd.pow
  have du : d = u*p := pow_succ _ _
  have d5 : 5*u ≤ d := by rw [du]; simpa [Nat.mul_comm] using Nat.mul_le_mul_left u big
  have hxy : y ≤ x := Nat.pow_le_pow_right (by decide : 0<3) (by omega : d/2+1 ≤ d)
  have ys : y*y = 3*x := by
    change 3^(d/2+1)*3^(d/2+1) = 3*3^d
    rw [← pow_add,show d/2+1+(d/2+1)=d+1 by omega,pow_succ,Nat.mul_comm]
  have ysquare : L*U+y*y=(x+1)^2 := by
    dsimp only [L,U]; zify [show y≤x+1 by omega]; ring
  have factor : (x+1)*(L*U) = 3^(3*d)+1 := by
    rw [show 3*d=d*3 by omega, pow_mul]
    change (x+1)*(L*U) = x^3+1
    nlinarith only [congrArg ((x+1)*·) ysquare, congrArg ((x+1)*·) ys]
  have lift := odd_index_dvd oe dv
  have source : (x+1)*(L*U) ∣ 3^e+1 := factor ▸ lift
  let old := 3^(3*u)+1
  have oldpos : 0 < old := Nat.succ_pos _
  have grow : old < L := by
    have exp : d=d-1+1 := by omega
    have hx : x=3^(d-1)*3 := by change 3^d=_; conv_lhs => rw [exp, pow_succ]
    have h1 := Nat.pow_le_pow_right (by decide : 0<3) (show 3*u≤d-1 by omega)
    have h2 := Nat.pow_le_pow_right (by decide : 0<3) (show d/2+1≤d-1 by omega)
    have hpos := pow_pos (by decide : 0<3) (d-1)
    dsimp only [old,L,y] at *
    omega
  have lval : L+y=x+1 := Nat.sub_add_cancel (by omega)
  have odds : Odd L ∧ Odd U := by
    have ox : Odd x := (by decide : Odd (3:ℕ)).pow
    have oy : Odd y := (by decide : Odd (3:ℕ)).pow
    simp only [Nat.odd_iff] at ox oy ⊢
    dsimp only [U]
    omega
  have get (V W : ℕ) (fac : (x+1)*(V*W) ∣ 3^e+1) (localFac : (x+1)*(V*W) = 3^(3*d)+1)
      (vo : Odd V) (large : old<V) : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ V ∧
      q ∣ 3^e+1 ∧ orderOf (3 : ZMod q) = 6*d := by
    have divides : V ∣ (x+1)*(V*W) := (dvd_mul_right V W).trans (dvd_mul_left _ _)
    have sq : Squarefree V := by
      apply Nat.squarefree_iff_prime_squarefree.mpr
      intro q qp both
      have qV : q ∣ V := (dvd_mul_right q q).trans both
      have q2 : q ≠ 2 := by rintro rfl; exact vo.not_two_dvd_nat qV
      exact square q qp q2 ((both.trans divides).trans fac)
    obtain ⟨q, qp, qV, fresh⟩ := subtract_old_primes sq large oldpos
    have q2 : q ≠ 2 := by rintro rfl; exact vo.not_two_dvd_nat qV
    have low : ¬ q ∣ x+1 := by
      intro oldq
      exact square q qp q2 ((mul_dvd_mul oldq (dvd_mul_of_dvd_left qV W)).trans fac)
    have seed : q ∣ 3^(3*d)+1 := localFac ▸ qV.trans divides
    exact ⟨q,qp,q2,qV,seed.trans lift,
      order_six_level pp (by have := qp.two_le; omega) seed low fresh odd⟩
  obtain ⟨q, qp, q2, qL, qs, qo⟩ := get L U source factor odds.1 grow
  have le : L ≤ U := (Nat.sub_le (x+1) y).trans (Nat.le_add_right (x+1) y)
  obtain ⟨r, rp, _, rU, rs, ro⟩ := get U L (by simpa only [Nat.mul_comm U L] using source)
    (by simpa only [Nat.mul_comm U L] using factor) odds.2 (grow.trans_le le)
  have qr : q ≠ r := by
    rintro rfl
    exact square q qp q2 (((mul_dvd_mul qL rU).trans (dvd_mul_left _ _)).trans source)
  exact ⟨q,r,qp,rp,qr,qL,rU,qs,rs,qo,ro⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_three_pow facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3 (simple_factorization_eq_one)

private theorem ternary_square {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 3) (epos : 0 < n.factorization 3)
    (q : ℕ) (qp : q.Prime) (q2 : q ≠ 2) : ¬ q*q ∣ 3^(n.factorization 3)+1 := by
  have three : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    Nat.dvd_of_factorization_pos epos.ne', perfect.2.ne'⟩
  have seed : 3^n.factorization 3+1 ∣ 2*n := by
    rw [←prod_eq_two_mul perfect, Nat.add_comm (3^_)]
    exact Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) three
  intro sq
  have q3 : q = 3 := (only q).mp ⟨qp,q2, by
    rw [pow_two]
    have odd := qp.odd_of_ne_two q2
    exact (Nat.coprime_two_right.mpr (odd.mul odd)).dvd_of_dvd_mul_left (sq.trans seed)⟩
  subst q
  have d := (dvd_mul_right 3 3).trans sq
  exact Nat.prime_three.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow_self 3 epos.ne')).mpr d)

-- @witeg4's Mersenne exclusion (desk note 128653), also formalized by @Progren.
private theorem mersenne_exclusion {q j a : ℕ} (qp : q.Prime) (big : 3 < q)
    (eq : q+1 = 2^j) : ¬ q ∣ 2^a+1 := by
  have qm : q = mersenne j := by unfold mersenne; omega
  have jp := Nat.Prime.of_mersenne (qm ▸ qp)
  have odd := jp.odd_of_ne_two (by rintro rfl; norm_num at eq; omega)
  have one : (2 : ZMod q)^j = 1 := by simpa using congrArg (fun t : ℕ => (t : ZMod q)) eq.symm
  intro div
  have neg : (2 : ZMod q)^a = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr div
  have : Fact (2 < q) := ⟨by omega⟩
  apply ZMod.neg_one_ne_one (n := q)
  calc
    (-1 : ZMod q) = ((2 : ZMod q)^a)^j := by rw [neg, odd.neg_one_pow]
    _ = ((2 : ZMod q)^j)^a := by rw [←pow_mul, ←pow_mul, Nat.mul_comm]
    _ = 1 := by simp [one]

/-- For fixed e, count only the large primes outside the binary seed that
do not supply a factor of three. Each omitted binary root either supplies
three or maps injectively to a prime outside the binary seed. -/
theorem count_outside_roots {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 3) :
    let e := n.factorization 3
    let X := 2^(padicValNat 2 n)+1
    n.primeFactors.card ≤ 2 + 2*(3^e+2 +
      (n.primeFactors.filter (fun q => 3^e+1<q ∧ ¬q∣X ∧ ¬3∣q+1)).card) + 3*e := by
  classical
  let e := n.factorization 3
  let X := 2^(padicValNat 2 n)+1
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
  let V := P.filter (fun p => ¬ p ∣ X)
  let C := P.filter (fun p => 3 ∣ p+1)
  let R := P.filter (fun p => p ∣ X ∧ ¬ 3 ∣ p+1)
  let T := n.primeFactors.filter (fun p => 3^e+1 < p ∧ ¬p ∣ X ∧ ¬3 ∣ p+1)
  change n.primeFactors.card ≤ 2+2*(3^e+2+T.card)+3*e
  have mem {p : ℕ} (hp : p ∈ P) : p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ≠ 3 := by
    obtain ⟨h, h3⟩ := Finset.mem_filter.mp hp
    exact ⟨Finset.mem_of_mem_erase h, Finset.ne_of_mem_erase h, by simpa using h3⟩
  have three : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    (by decide : 3 ∣ 3^2).trans ((only 3).mpr rfl).2.2, perfect.2.ne'⟩
  have simple (p : ℕ) (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (h3 : p ≠ 3) :=
    simple_factorization_eq_one perfect.2 only (Nat.prime_of_mem_primeFactors hp) h2 h3
      (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨pr, bal⟩ := kernel_balance_one perfect three (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at bal
  obtain ⟨closed, _, unique, disjoint, _⟩ := facts pr prime_dvd_three_pow bal
  have threeCost : C.card ≤ e := by
    have paid : 3^C.card ∣ 2*n := by
      rw [←prod_eq_two_mul perfect, ←Finset.prod_const]
      refine (Finset.prod_dvd_prod_of_dvd _ _ ?_).trans
        (Finset.prod_dvd_prod_of_subset _ _ _ (fun p hp => (mem (Finset.mem_filter.mp hp).1).1))
      intro p hp
      obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hp
      obtain ⟨hn,h2,h3⟩ := mem hm
      simpa [simple p hn h2 h3, Nat.add_comm] using hd
    have cap := (Nat.prime_three.pow_dvd_iff_le_factorization
      (mul_ne_zero (by decide) perfect.2.ne')).mp paid
    simpa [e, Nat.factorization_mul (by decide : (2:ℕ)≠0) perfect.2.ne',
      Nat.factorization_eq_zero_of_lt (by decide : 2 < 3)] using cap
  have children (p : R) : ∃ r : V, r.val ∣ p.val+1 := by
    obtain ⟨pP, seed, no3⟩ := Finset.mem_filter.mp p.property
    obtain ⟨hn,p2,p3⟩ := mem pP
    have prime := Nat.prime_of_mem_primeFactors hn
    have large : 3 < p.val := by have := prime.two_le; omega
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p.val+1) with ⟨j,hj⟩ | ⟨r,rp,rd,odd⟩
    · exact (mersenne_exclusion prime large hj seed).elim
    · have r2 : r ≠ 2 := by rintro rfl; exact odd.not_two_dvd_nat dvd_rfl
      have r3 : r ∉ ({3} : Finset ℕ) := by simpa using (show r ≠ 3 from fun h => no3 (h ▸ rd))
      have rm := closed r rp r2 r3 p pP rd
      exact ⟨⟨r, Finset.mem_filter.mpr ⟨rm, fun h => disjoint r rp r2 r3 h p pP rd⟩⟩, rd⟩
  let f (p : R) : V := (children p).choose
  have inj : Function.Injective f := by
    intro p q eq
    have rm := (Finset.mem_filter.mp (f p).property).1
    obtain ⟨hn,r2,r3⟩ := mem rm
    have hq := (children q).choose_spec
    change (f q).val ∣ q.val+1 at hq
    rw [←eq] at hq
    apply Subtype.ext
    exact unique (f p) (Nat.prime_of_mem_primeFactors hn) r2 (by simpa using r3)
      p (Finset.mem_filter.mp p.property).1 q (Finset.mem_filter.mp q.property).1
      (children p).choose_spec hq
  have rcount := Finset.card_le_card_of_injective inj
  have cover : P ⊆ V ∪ C ∪ R := by
    intro p hp
    simp only [V,C,R,Finset.mem_union,Finset.mem_filter,hp,true_and]
    tauto
  have outside : V ⊆ Finset.range (3^e+2) ∪ C ∪ T := by
    intro p hp
    obtain ⟨pP,nonroot⟩ := Finset.mem_filter.mp hp
    by_cases small : p < 3^e+2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr small))
    by_cases paid : 3 ∣ p+1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨pP, paid⟩))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(mem pP).1,by omega,nonroot,paid⟩)
  have all : n.primeFactors ⊆ insert 2 (insert 3 P) := by
    intro p hp
    by_cases h2 : p=2
    · simp [h2]
    by_cases h3 : p=3
    · simp [h3]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨h2,hp⟩,by simpa using h3⟩))
  have hP := Finset.card_le_card cover
  have hV := Finset.card_le_card outside
  have hn := Finset.card_le_card all
  have := Finset.card_union_le (V ∪ C) R
  have := Finset.card_union_le V C
  have := Finset.card_union_le (Finset.range (3^e+2) ∪ C) T
  have := Finset.card_union_le (Finset.range (3^e+2)) C
  have := Finset.card_insert_le 2 (insert 3 P)
  have := Finset.card_insert_le 3 P
  rw [Finset.card_range] at *
  omega

private theorem bound_from_prime_powers {e B : ℕ} (pos : 0 < e)
    (levels : ∀ p ∈ e.primeFactors, p^e.factorization p ≤ B) : e ≤ B.factorial := by
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p j prime div
  by_cases zero : j = 0
  · simp [zero]
  have mem := Nat.mem_primeFactors.mpr ⟨prime,(dvd_pow_self p zero).trans div,pos.ne'⟩
  have size := (prime.pow_dvd_iff_le_factorization pos.ne').mp div
  exact (pow_dvd_pow _ size).trans (Nat.dvd_factorial (pow_pos prime.pos _) (levels p mem))

/-- At fixed e, count the primes above the whole ternary seed that are
absent from the binary seed and supply no power of three. -/
def H1 : Prop :=
  ∀ e : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) → n.factorization 3 = e →
    Odd e → (e = 5 ∨ e = 7 ∨ e = 11 ∨ e = 13 ∨ e = 19 ∨ 41 ≤ e) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      e % (2*d) ≠ d) → 4 ≤ padicValNat 2 n →
    (n.primeFactors.filter (fun q => 3^e+1 < q ∧ ¬ q ∣ 2^(padicValNat 2 n)+1 ∧ ¬ 3 ∣ q+1)).card ≤ K

/-- When e is prime to three, bound orders at its maximal prime-power
divisors, using the mod-four refinement where applicable. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    let e := n.factorization 3
    Odd e → 41 ≤ e → ¬ 3 ∣ e →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      e % (2*d) ≠ d) → 4 ≤ padicValNat 2 n →
    ∀ p ∈ e.primeFactors, 5 ≤ p →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 3^e+1 →
      orderOf (3 : ZMod q) = 2*p^e.factorization p →
      (p % 4 = 3 → q % 4 = 3) → orderOf (3 : ZMod q) ≤ B

/-- When three divides e, bound just the common order witnessed by
different primes of the two indicated Aurifeuillean factors. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    let e := n.factorization 3
    Odd e → 41 ≤ e → 3 ∣ e →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      e % (2*d) ≠ d) → 4 ≤ padicValNat 2 n →
    ∀ p ∈ e.primeFactors, 5 ≤ p →
      let d := p^e.factorization p
      ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r →
        q ∣ 3^d+1-3^(d/2+1) → r ∣ 3^d+1+3^(d/2+1) → q ∣ 3^e+1 → r ∣ 3^e+1 →
        orderOf (3 : ZMod q) = 6*d → orderOf (3 : ZMod r) = 6*d → orderOf (3 : ZMod q) ≤ C

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2.H4 := by
  classical
  rintro localCount ⟨B, single⟩ ⟨C, paired⟩
  choose K costs using localCount
  let M := max 3 (max B C)
  let E := max 40 M.factorial
  let T := (Finset.range (E+1)).sup K
  let N := 2+2*(3^E+2+T)+3*E
  have finite := (Set.finite_Iic N).biUnion fun i _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors i
  obtain ⟨A, cap⟩ := (finite.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n perfect only cases sieve odd low _ _ _ four _ _ _
  let e := n.factorization 3
  have square := ternary_square perfect only (by omega : 0 < n.factorization 3)
  have pos : 0 < e := odd.pos
  have bounded : e ≤ E := by
    by_cases high : 41 ≤ e
    · apply (le_trans · (le_max_right 40 M.factorial))
      apply bound_from_prime_powers pos
      intro p mem
      have prime := Nat.prime_of_mem_primeFactors mem
      have pd := Nat.dvd_of_mem_primeFactors mem
      have p2 : p ≠ 2 := fun eq => odd.not_two_dvd_nat (eq ▸ pd)
      by_cases p3 : p = 3
      · subst p
        have no9 := sieve 9 (by decide)
        have nine : ¬ 3^2 ∣ e := by
          have := Nat.odd_iff.mp odd
          change n.factorization 3 % 18 ≠ 9 at no9
          change ¬9 ∣ n.factorization 3
          omega
        have small : e.factorization 3 ≤ 1 := by
          by_contra! large
          exact nine ((Nat.prime_three.pow_dvd_iff_le_factorization pos.ne').mpr large)
        have cap3 : 3^e.factorization 3 ≤ 3 := by
          simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 3) small
        exact cap3.trans (le_max_left _ _)
      have big : 5 ≤ p := by
        have := prime.two_le
        have : p ≠ 4 := fun eq => (by decide : ¬ Nat.Prime 4) (eq ▸ prime)
        omega
      obtain ⟨k, depth⟩ := Nat.exists_eq_succ_of_ne_zero
        (prime.factorization_pos_of_dvd pos.ne' pd).ne'
      change e.factorization p = k+1 at depth
      have power : p^(k+1) ∣ e := (prime.pow_dvd_iff_le_factorization pos.ne').mpr (by omega)
      by_cases three : 3 ∣ e
      · have cop := ((Nat.coprime_primes Nat.prime_three prime).mpr (Ne.symm p3)).pow_right (k+1)
        have witnesses := paired_order_witnesses odd prime big (cop.mul_dvd_of_dvd_of_dvd three power) square
        rw [←depth] at witnesses
        obtain ⟨q,r,qp,rp,qr,qL,rU,qs,rs,qo,ro⟩ := witnesses
        have limit := paired n perfect only odd high three sieve four p mem big q r qp rp qr qL rU qs rs qo ro
        rw [qo] at limit
        exact (show p^e.factorization p ≤ C by omega).trans ((le_max_right B C).trans (le_max_right 3 _))
      · obtain ⟨q,qp,q2,qs,qo,res⟩ := ordinary_order_witness odd prime big power square
        have qo' : orderOf (3 : ZMod q) = 2*p^e.factorization p := by simpa [depth] using qo
        have limit := single n perfect only odd high three sieve four p mem big q qp q2 qs qo' res
        rw [qo'] at limit
        exact (show p^e.factorization p ≤ B by omega).trans ((le_max_left B C).trans (le_max_right 3 _))
    · exact (show e ≤ 40 by omega).trans (le_max_left _ _)
  have eMem : e ∈ Finset.range (E+1) := Finset.mem_range.mpr (by omega)
  have KT := Finset.le_sup (f := K) eMem
  have tail := costs e n perfect only rfl odd cases sieve four
  have count := count_outside_roots perfect only
  have exp := Nat.pow_le_pow_right (by decide : 0<3) bounded
  have small : n.primeFactors.card ≤ N := by
    dsimp only [N,T,e] at *
    omega
  apply cap
  exact ⟨n,Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr small) ⟨perfect,rfl⟩,rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2_H4_R2
