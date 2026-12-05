import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @drdedge

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3

/-! Only prime and prime-square odd exponents can have at most two large seed primes
once the exponent exceeds 120. The main exclusion splits the support for 3p into
its two prime-root components and checks their possible powers of 3.
The path estimates use Graham's abundancy argument and the existing project lemmas.
The support reconstruction and six-prime cancellation also occur in PR 40235. -/

open Finset Function

/-- If every non-root has a predecessor at least twice as far from 1,
    D + 1 rounds suffice when all roots are at most 2^D + 1. -/
lemma reach_all (roots support : Finset ℕ) (children : ℕ → Finset ℕ) (D : ℕ)
    (roots_mem : roots ⊆ support)
    (closed : ∀ p ∈ support, children p ⊆ support)
    (source : ∀ q ∈ support, q ∈ roots ∨ ∃ p ∈ support, q ∈ children p)
    (large : ∀ q ∈ support, 2 ≤ q)
    (shrinks : ∀ p ∈ support, ∀ q ∈ children p, 2 * (q - 1) ≤ p - 1)
    (root_bound : ∀ q ∈ roots, q - 1 ≤ 2^D) :
    (fun s : Finset ℕ => s ∪ s.biUnion children)^[D + 1] roots = support := by
  let step := fun s : Finset ℕ => s ∪ s.biUnion children
  change step^[D+1] roots = support
  have inside (i : ℕ) : step^[i] roots ⊆ support := by
    induction i with
    | zero => exact roots_mem
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact Finset.union_subset ih (Finset.biUnion_subset.mpr fun p hp => closed p (ih hp))
  have starts (i : ℕ) : roots ⊆ step^[i] roots := by
    induction i with
    | zero => exact fun _ h => h
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Finset.subset_union_left
  have bound (p : ℕ) (hp : p ∈ support) : p - 1 ≤ 2^D := by
    let t := support.max' ⟨p, hp⟩
    have ht : t ∈ support := Finset.max'_mem _ _
    have hr : t ∈ roots := by
      rcases source t ht with hr | ⟨u, hu, htu⟩
      · exact hr
      · have := shrinks u hu t htu
        have : u ≤ t := Finset.le_max' _ _ hu
        have := large t ht
        omega
    have : p ≤ t := Finset.le_max' _ _ hp
    exact (Nat.sub_le_sub_right this 1).trans (root_bound t hr)
  have ancestor (i q : ℕ) (hq : q ∈ support) (miss : q ∉ step^[i] roots) :
      ∃ p ∈ support, 2^i * (q-1) ≤ p-1 := by
    induction i generalizing q with
    | zero => exact ⟨q, hq, by simp⟩
    | succ i ih =>
      have hr : q ∉ roots := fun h => miss (starts _ h)
      obtain ⟨u, hu, hqu⟩ := (source q hq).resolve_left hr
      have hmiss : u ∉ step^[i] roots := by
        intro h
        apply miss
        rw [Function.iterate_succ_apply']
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, h, hqu⟩)
      obtain ⟨p, hp, hsize⟩ := ih u hu hmiss
      refine ⟨p, hp, ?_⟩
      rw [pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (shrinks u hu q hqu)).trans hsize
  apply Finset.Subset.antisymm (inside _)
  intro q hq
  by_contra miss
  obtain ⟨p, hp, hsize⟩ := ancestor _ q hq miss
  have hq' := large q hq
  have hone : 1 ≤ q-1 := by omega
  have hpow := Nat.mul_le_mul_left (2^(D+1)) hone
  rw [Nat.mul_one] at hpow
  have h := (hpow.trans hsize).trans (bound p hp)
  rw [pow_succ] at h
  have : 0 < 2^D := by positivity
  omega

lemma reconstruct (a : ℕ) (Q : Finset ℕ)
    (primes : ∀ p ∈ Q, Nat.Prime p ∧ 3 < p)
    (balance : (2^a + 1) * 8192 * (∏ p ∈ Q, (p+1)) =
      2^(a+1) * 6561 * (∏ p ∈ Q, p)) :
    (fun s : Finset ℕ => s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1]
      ((2^a+1).primeFactors.filter (3 < ·)) = Q := by
  let roots := (2^a+1).primeFactors.filter (3 < ·)
  let next := fun p : ℕ => (p+1).primeFactors.filter (3 < ·)
  have sources (q : ℕ) (hq : q.Prime) (hq3 : 3 < q) :
      q ∈ Q ↔ q ∣ 2^a + 1 ∨ ∃ p ∈ Q, q ∣ p+1 := by
    have n2 : ¬q ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    have n3 : ¬q ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
    have n8192 : ¬q ∣ 8192 := fun h => n2 (hq.dvd_of_dvd_pow (n := 13) h)
    have n6561 : ¬q ∣ 6561 := fun h => n3 (hq.dvd_of_dvd_pow (n := 8) h)
    have n2pow : ¬q ∣ 2^(a+1) := fun h => n2 (hq.dvd_of_dvd_pow h)
    have left : q ∣ (2^a + 1) * 8192 * (∏ p ∈ Q, (p+1)) ↔
        q ∣ 2^a+1 ∨ ∃ p ∈ Q, q ∣ p+1 := by
      simp only [hq.dvd_mul, n8192, or_false, Prime.dvd_finsetProd_iff hq.prime]
    rw [← left, balance, hq.dvd_mul, hq.dvd_mul]
    simp only [n2pow, n6561, false_or, Prime.dvd_finsetProd_iff hq.prime]
    constructor
    · exact fun h => ⟨q, h, dvd_refl q⟩
    · rintro ⟨p, hp, hqp⟩
      exact ((Nat.prime_dvd_prime_iff_eq hq (primes p hp).1).mp hqp) ▸ hp
  apply reach_all roots Q next a
  · intro q h
    obtain ⟨hp, hq⟩ := Finset.mem_filter.mp h
    exact (sources q (Nat.prime_of_mem_primeFactors hp) hq).mpr
      (Or.inl (Nat.dvd_of_mem_primeFactors hp))
  · intro p hp q h
    obtain ⟨hprime, hq⟩ := Finset.mem_filter.mp h
    exact (sources q (Nat.prime_of_mem_primeFactors hprime) hq).mpr
      (Or.inr ⟨p, hp, Nat.dvd_of_mem_primeFactors hprime⟩)
  · intro q hq
    obtain ⟨pr, big⟩ := primes q hq
    rcases (sources q pr big).mp hq with h | ⟨p, hp, hd⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr, h, by positivity⟩, big⟩)
    · exact Or.inr ⟨p, hp, Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨pr, hd, by omega⟩, big⟩⟩
  · intro p hp
    exact (by decide : 2 ≤ 3).trans (primes p hp).2.le
  · intro p hp q hq
    obtain ⟨pprime, pbig⟩ := primes p hp
    obtain ⟨hfac, qbig⟩ := Finset.mem_filter.mp hq
    have qprime := Nat.prime_of_mem_primeFactors hfac
    obtain ⟨u, hu⟩ := Nat.dvd_of_mem_primeFactors hfac
    have hpodd := pprime.eq_two_or_odd.resolve_left (by omega)
    have hqodd := qprime.eq_two_or_odd.resolve_left (by omega)
    have hge : 2 ≤ u := by
      by_contra! h
      interval_cases u <;> simp_all
      omega
    have := Nat.mul_le_mul_left q hge
    omega
  · intro q hq
    have hd := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hupper : q ≤ (2 : ℕ)^a+1 := Nat.le_of_dvd (Nat.succ_pos _) hd
    exact Nat.sub_le_of_le_add hupper

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- Remove the six prime factors forced by 3^11 + 1 and their successors.
    The same cancellation occurs in studer's reduction in PR 35627. -/
lemma remove_fixed {a : ℕ} {P : Finset ℕ}
    (primeP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (bal : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) =
        2^(a+1)*3^11*(∏ p ∈ P, p)) :
    let Q := P \ {7,17,67,83,331,661}
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p) := by
  obtain ⟨follow, _, _, _, _, _, start, _⟩ :=
    facts primeP (prime_dvd_prime_pow (e := 11) Nat.prime_three) bal
  have h67 := start 67 (by norm_num) (by decide) (by decide) (by decide)
  have h661 := start 661 (by norm_num) (by decide) (by decide) (by decide)
  have h17 := follow 17 (by norm_num) (by decide) (by decide) 67 h67 (by decide)
  have h331 := follow 331 (by norm_num) (by decide) (by decide) 661 h661 (by decide)
  have h83 := follow 83 (by norm_num) (by decide) (by decide) 331 h331 (by decide)
  have h7 := follow 7 (by norm_num) (by decide) (by decide) 83 h83 (by decide)
  let K : Finset ℕ := {7,17,67,83,331,661}
  have sub : K ⊆ P := by simp [K, Finset.insert_subset_iff, h7, h17, h67, h83, h331, h661]
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p+1) sub,
      ← Finset.prod_sdiff (f := fun p : ℕ => p) sub] at bal
  have num : (∏ p ∈ K, (p+1)) = 180778493952 := by decide
  have den : (∏ p ∈ K, p) = 144786913369 := by decide
  rw [num, den] at bal
  change (2^a+1)*8192*(∏ p ∈ P \ K, (p+1)) = 2^(a+1)*6561*(∏ p ∈ P \ K, p)
  nlinarith only [bal]

lemma unitary_support {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hrepeated : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (e : n.factorization 3 = 11) :
    let a := padicValNat 2 n
    let roots := (2^a+1).primeFactors.filter (3 < ·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] roots
    (∀ p ∈ Q, p.Prime ∧ 3 < p) ∧ Disjoint Q {7,17,67,83,331,661} ∧
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p) := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  let K : Finset ℕ := {7,17,67,83,331,661}
  let Q := P \ K
  have hn := h.2.ne'
  have three : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn⟩
  have simple (p : ℕ) (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (h3 : p ≠ 3) :
      n.factorization p = 1 := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have hpos := pr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬2 ≤ n.factorization p := fun hle =>
      h3 ((hrepeated p).mp ⟨pr, h2, (pr.pow_dvd_iff_le_factorization hn).mpr hle⟩)
    omega
  obtain ⟨hP, hbal⟩ := kernel_balance_one h three (by decide) simple
  rw [e, Nat.factorization_def n Nat.prime_two] at hbal
  have hQbal := remove_fixed hP hbal
  have hQ (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ 3 < p := by
    have hmem : p ∈ P := Finset.sdiff_subset hp
    obtain ⟨pr, h2⟩ := hP p hmem
    have h3 : p ≠ 3 := by simpa using (Finset.mem_filter.mp hmem).2
    exact ⟨pr, by have := pr.two_le; omega⟩
  have heq := reconstruct (padicValNat 2 n) Q hQ hQbal
  dsimp only
  rw [heq]
  exact ⟨hQ, Finset.sdiff_disjoint, hQbal⟩

lemma other_prime {x : ℕ} (hx : Odd x) (small : 3^(padicValNat 3 x) < x) :
    ∃ q, q.Prime ∧ 3 < q ∧ q ∣ x := by
  by_contra missing
  have uniq {q : ℕ} (hp : q.Prime) (hd : q ∣ x) : q = 3 := by
    have h2 : q ≠ 2 := fun e => hx.not_two_dvd_nat (e ▸ hd)
    have := hp.two_le
    by_contra h3
    exact missing ⟨q, hp, by omega, hd⟩
  have pure := Nat.eq_prime_pow_of_unique_prime_dvd hx.pos.ne' uniq
  have val := congrArg (padicValNat 3) pure
  rw [padicValNat.prime_pow] at val
  rw [val, ← pure] at small
  exact (lt_irrefl _ small)


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound two_mul_le B_step one_add_le_B mersenne_bound exists_child two_pow_of_no_odd_prime
    prod_le_pow_of_card exists_prime_mod3 three_not_dvd_rhs)

lemma primes_in_support :
  let roots (a : ℕ) := (2^a+1).primeFactors.filter (3 < ·)
  let support (a : ℕ) := (fun s : Finset ℕ =>
    s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] (roots a)
  ∀ (a p : ℕ) (hp : p ∈ support a),
    p.Prime ∧ 3 < p := by
  intro roots support a p hp
  let step := fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3 < ·))
  suffices ∀ i, ∀ q ∈ step^[i] (roots a), q.Prime ∧ 3 < q from this _ _ hp
  intro i
  induction i with
  | zero =>
    intro q h
    obtain ⟨hm, hq⟩ := Finset.mem_filter.mp (show q ∈ roots a from h)
    exact ⟨Nat.prime_of_mem_primeFactors hm,hq⟩
  | succ i ih =>
    intro q h
    rw [Function.iterate_succ_apply'] at h
    rcases Finset.mem_union.mp h with h | h
    · exact ih _ h
    · obtain ⟨p, _, hq⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hm,hbig⟩ := Finset.mem_filter.mp hq
      exact ⟨Nat.prime_of_mem_primeFactors hm,hbig⟩

lemma simple_of_balance :
  let roots (a : ℕ) := (2^a+1).primeFactors.filter (3 < ·)
  let simple (a : ℕ) := ∀ q : ℕ, q.Prime → 3 < q → ¬ q*q ∣ 2^a+1
  let balance (a : ℕ) (Q : Finset ℕ) :=
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)
  let support (a : ℕ) := (fun s : Finset ℕ =>
    s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] (roots a)
  ∀ {a : ℕ} (h : balance a (support a)),
    simple a := by
  intro roots simple balance support a h
  have hP := fun p hp => And.intro (primes_in_support a p hp).1
    (show p ≠ 2 by have := (primes_in_support a p hp).2; omega)
  obtain ⟨_, _, _, _, ns, _⟩ := facts hP (prime_dvd_prime_pow (e := 8) Nat.prime_three) h
  exact fun p hp hb => ns p hp (by omega) (by simp; omega)

lemma old_seed {d r : ℕ} (hr : Odd r) : 2^d+1 ∣ 2^(d*r)+1 := by
  rw [pow_mul]
  simpa using hr.nat_add_dvd_pow_add_pow (2^d) 1

lemma inherit_simple :
  let simple (a : ℕ) := ∀ q : ℕ, q.Prime → 3 < q → ¬ q*q ∣ 2^a+1
  ∀ {a b : ℕ} (h : simple a) (dv : 2^b+1 ∣ 2^a+1),
    simple b := by
  intro simple a b h dv
  exact fun q hp hb hd => h q hp hb (hd.trans dv)

lemma roots_mono :
  let roots (a : ℕ) := (2^a+1).primeFactors.filter (3 < ·)
  ∀ {a b : ℕ} (dv : 2^a+1 ∣ 2^b+1),
    roots a ⊆ roots b := by
  intro roots a b dv
  intro p h
  obtain ⟨hm, hg⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hm,
    (Nat.dvd_of_mem_primeFactors hm).trans dv, by positivity⟩, hg⟩

lemma quotient_large {x r : ℕ} (hx : 2 ≤ x) (hr : 3 ≤ r) (away : 3 ≤ x ∨ 5 ≤ r) :
    r*(x+1) < x^r+1 := by
  have increase (j : ℕ) (hj : 1 ≤ j) (h : j*(x+1) < x^j+1) :
      (j+1)*(x+1) < x^(j+1)+1 := by
    rw [pow_succ]
    have hh := Nat.mul_le_mul_right (x+1) hj
    nlinarith [Nat.mul_le_mul (show 2 ≤ x by omega) (show j*(x+1) ≤ x^j by omega)]
  rcases away with x3 | r5
  · induction r, hr using Nat.le_induction with
    | base => nlinarith [Nat.pow_le_pow_left x3 2, Nat.mul_le_mul_left (x^2) x3]
    | succ i hi ih => exact increase i (by omega) ih
  · clear hr
    induction r, r5 using Nat.le_induction with
    | base =>
      have h4 := Nat.pow_le_pow_left hx 4
      nlinarith [Nat.mul_le_mul_right x h4]
    | succ i hi ih => exact increase i (by omega) ih

lemma seed_mod_three (d : ℕ) (hd : Odd d) : 2^d % 3 = 2 := by
  obtain ⟨j,rfl⟩ := hd
  rw [pow_succ, pow_mul]
  have h : Nat.ModEq 3 (2^2) 1 := by decide
  have t := h.pow j
  rw [one_pow] at t
  change (2^2)^j % 3 = 1 at t
  rw [Nat.mul_mod, t]

/-- Multiplying an exponent by an odd factor introduces a new seed prime when the old primes occur simply. -/
lemma new_root :
  let roots (a : ℕ) := (2^a+1).primeFactors.filter (3 < ·)
  let simple (a : ℕ) := ∀ q : ℕ, q.Prime → 3 < q → ¬ q*q ∣ 2^a+1
  ∀ {d r : ℕ} (hd : 0 < d) (hr : Odd r) (r3 : 3 ≤ r) (away : 2 ≤ d ∨ 5 ≤ r) (sq : simple (d*r)),
    (roots d).card < (roots (d*r)).card := by
  intro roots simple d r hd hr r3 away sq
  let x := 2^d
  let w := (x^r+1)/(x+1)
  have hx : 2 ≤ x := by dsimp [x]; exact Nat.le_self_pow (by omega) 2
  have dv : x+1 ∣ x^r+1 := by simpa using hr.nat_add_dvd_pow_add_pow x 1
  have eqw : (x+1)*w = x^r+1 := Nat.mul_div_cancel' dv
  have rootEq : 2^(d*r)+1 = (x+1)*w := by rw [pow_mul]; exact eqw.symm
  have wbig : r < w := by
    have hx3 : 3 ≤ x ∨ 5 ≤ r := away.imp (fun h => (by decide : 3 ≤ 2^2).trans
      (Nat.pow_le_pow_right (by decide) h)) id
    have h := quotient_large hx r3 hx3
    by_contra! small
    have := Nat.mul_le_mul_left (x+1) small
    nlinarith only [this,h,eqw]
  have weven : Even x := Even.pow_of_ne_zero (by decide : Even 2) (by omega : d ≠ 0)
  have wodd : Odd w := Odd.of_dvd_nat ((weven.pow_of_ne_zero (by omega : r ≠ 0)).add_one)
    (by rw [← eqw]; exact dvd_mul_left ..)
  have low : 3^(padicValNat 3 w) < w := by
    by_cases three : 3 ∣ x+1
    · have nx : ¬ 3 ∣ x := fun h => by have := Nat.dvd_sub three h; simp at this
      have lift := padicValNat.pow_add_pow (p:=3) (x:=x) (y:=1) (by decide : Odd 3) three nx hr
      rw [one_pow] at lift
      have v : padicValNat 3 w = padicValNat 3 r := by
        dsimp [w]
        rw [padicValNat.div_of_dvd dv,lift]
        omega
      rw [v]
      exact (Nat.le_of_dvd (by omega) pow_padicValNat_dvd).trans_lt wbig
    · have xm : x % 3 = 1 := by
        have nx : ¬3 ∣ x := fun h => (by decide : ¬3 ∣ 2)
          (Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ 2^d from h))
        omega
      have modpow := (show Nat.ModEq 3 x 1 from xm).pow r
      rw [one_pow] at modpow
      change x^r % 3 = 1 at modpow
      have no : ¬ 3 ∣ w := fun h => by
        have hl : 3 ∣ x^r+1 := eqw ▸ h.mul_left (x+1)
        omega
      rw [padicValNat.eq_zero_of_not_dvd no, pow_zero]
      omega
  obtain ⟨q,qp,hbig,qd⟩ := other_prime wodd low
  have fresh : q ∉ roots d := by
    intro hm
    apply sq q qp hbig
    rw [rootEq]
    exact Nat.mul_dvd_mul (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hm).1) qd
  have present : q ∈ roots (d*r) := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨qp,rootEq ▸ qd.mul_left _, by positivity⟩, hbig⟩
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (roots_mono (old_seed hr))).2 ⟨q,present,fresh⟩)

lemma roots_pos :
  let roots (a : ℕ) := (2^a+1).primeFactors.filter (3 < ·)
  let simple (a : ℕ) := ∀ q : ℕ, q.Prime → 3 < q → ¬ q*q ∣ 2^a+1
  ∀ {d : ℕ} (hd : 2 ≤ d) (hne : d ≠ 3) (sq : simple d),
    0 < (roots d).card := by
  intro roots simple d hd hne sq
  rcases Nat.even_or_odd d with ⟨j,rfl⟩ | odd
  · have modpow := (show Nat.ModEq 3 (2^2) 1 by decide).pow j
    rw [one_pow, ← pow_mul, two_mul] at modpow
    change 2^(j+j)%3 = 1 at modpow
    have no : ¬3 ∣ 2^(j+j)+1 := by omega
    have even : Even (2^(j+j)) := Even.pow_of_ne_zero (by decide : Even 2) (by omega)
    obtain ⟨q,hq,large,dv⟩ := other_prime even.add_one (by
      rw [padicValNat.eq_zero_of_not_dvd no,pow_zero]
      have : 0 < (2:ℕ)^(j+j) := by positivity
      omega)
    exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hq,dv,by positivity⟩,large⟩⟩
  · have d5 : 5 ≤ d := by have := Nat.odd_iff.mp odd; omega
    have grow := new_root (d:=1) (r:=d) (by decide) odd (by omega) (Or.inr d5) (by simpa using sq)
    simp only [one_mul] at grow
    dsimp only [roots] at *; omega

lemma three_roots_of_split :
  let roots (a : ℕ) := (2^a+1).primeFactors.filter (3 < ·)
  let simple (a : ℕ) := ∀ q : ℕ, q.Prime → 3 < q → ¬ q*q ∣ 2^a+1
  ∀ {d r s : ℕ} (hd : 2 ≤ d) (hne : d ≠ 3) (hr : Odd r) (hs : Odd s) (r3 : 3 ≤ r) (s3 : 3 ≤ s) (sq : simple (d*r*s)),
    3 ≤ (roots (d*r*s)).card := by
  intro roots simple d r s hd hne hr hs r3 s3 sq
  have sq' := inherit_simple sq (old_seed hs)
  have start := roots_pos hd hne (inherit_simple sq' (old_seed hr))
  have first := new_root (by omega : 0 < d) hr r3 (Or.inl hd) sq'
  have dr := Nat.mul_le_mul hd r3
  have second := new_root (by omega : 0 < d*r) hs s3 (Or.inl (by omega)) sq
  dsimp only [roots] at *; omega

/-- Three odd prime factors counted with multiplicity force at least three seed primes, apart from exponents at most 27. -/
lemma two_roots_odd :
  let roots (a : ℕ) := (2^a+1).primeFactors.filter (3 < ·)
  let balance (a : ℕ) (Q : Finset ℕ) :=
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)
  let support (a : ℕ) := (fun s : Finset ℕ =>
    s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] (roots a)
  ∀ {a : ℕ} (big : 27 < a) (odd : Odd a) (two : (roots a).card ≤ 2) (bal : balance a (support a)),
    a.Prime ∨ ∃ p q, p.Prime ∧ q.Prime ∧ a = p*q := by
  intro roots balance support a big odd two bal
  by_cases ap : a.Prime
  · exact Or.inl ap
  right
  let p := a.minFac
  obtain ⟨b, eq⟩ := Nat.minFac_dvd a
  change a = p*b at eq
  have pp : p.Prime := Nat.minFac_prime (by omega)
  by_cases bp : b.Prime
  · exact ⟨p,b,pp,bp,eq⟩
  have b1 : b ≠ 1 := by rintro rfl; simp at eq; exact ap (eq ▸ pp)
  let q := b.minFac
  obtain ⟨d, split⟩ := Nat.minFac_dvd b
  change b = q*d at split
  have qp : q.Prime := Nat.minFac_prime b1
  have bpos : 0 < b := by by_contra! h; simp [show b=0 by omega] at eq; omega
  have dpos : 0 < d := by by_contra! h; simp [show d=0 by omega] at split; omega
  have d1 : d ≠ 1 := by rintro rfl; simp at split; exact bp (split ▸ qp)
  have qd : q ≤ d := Nat.minFac_le_of_dvd (by omega) (split ▸ dvd_mul_left ..)
  have pq : p ≤ q := Nat.minFac_le_of_dvd qp.two_le ((Nat.minFac_dvd b).trans (eq ▸ dvd_mul_left ..))
  have d4 : 4 ≤ d := by
    by_contra! small
    have h := Nat.mul_le_mul (show p ≤ 3 by omega) (Nat.mul_le_mul (show q ≤ 3 by omega) (show d ≤ 3 by omega))
    rw [eq,split] at big
    omega
  have form : a = d*p*q := by rw [eq,split]; ring
  obtain ⟨_,qo⟩ := Nat.odd_mul.mp (form ▸ odd)
  have po := (Nat.odd_mul.mp ((Nat.odd_mul.mp (form ▸ odd)).1)).2
  have ps := pp.two_le
  have qs := qp.two_le
  have po' := Nat.odd_iff.mp po
  have qo' := Nat.odd_iff.mp qo
  rw [form] at bal two
  have := three_roots_of_split (by omega : 2 ≤ d) (by omega) po qo (by omega) (by omega)
    (simple_of_balance bal)
  dsimp only [roots] at *; omega

lemma quotient_mod_three {x : ℕ} (hx : x%3 = 2) (k : ℕ) :
    ∃ w : ℕ, (x+1)*w = x^(2*k+1)+1 ∧ w%3 = (2*k+1)%3 := by
  induction k with
  | zero => exact ⟨1,by simp,by decide⟩
  | succ k ih =>
    obtain ⟨w,eq,modw⟩ := ih
    let j := 2*k+1
    have x1 : x-1+1 = x := by omega
    have mj : x^j%3 = 2 := by
      have h := (show Nat.ModEq 3 x 2 from hx).pow j
      exact Eq.trans (show x^j%3 = 2^j%3 from h) (seed_mod_three j ⟨k,rfl⟩)
    refine ⟨w+x^j*(x-1),?_,?_⟩
    · rw [show 2*(k+1)+1 = j+2 by dsimp [j]; omega,pow_add x j 2]
      change (x+1)*w = x^j+1 at eq
      have hh := congrArg (fun t => (x+1)*x^j*t) x1
      change (x+1)*x^j*(x-1+1) = (x+1)*x^j*x at hh
      nlinarith only [hh,eq]
    · have xm : (x-1)%3=1 := by omega
      rw [Nat.add_mod, Nat.mul_mod, mj,xm,modw]
      omega

lemma bad_mono :
  let roots (a : ℕ) := (2^a+1).primeFactors.filter (3 < ·)
  let badRoots (a : ℕ) := (roots a).filter (fun p => p % 3 = 2)
  ∀ {d r : ℕ} (hr : Odd r),
    badRoots d ⊆ badRoots (d*r) := by
  intro roots badRoots d r hr
  intro p hp
  obtain ⟨hm,h3⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨roots_mono (old_seed hr) hm,h3⟩

lemma new_bad_root :
  let roots (a : ℕ) := (2^a+1).primeFactors.filter (3 < ·)
  let badRoots (a : ℕ) := (roots a).filter (fun p => p % 3 = 2)
  let simple (a : ℕ) := ∀ q : ℕ, q.Prime → 3 < q → ¬ q*q ∣ 2^a+1
  ∀ {d r : ℕ} (hd : Odd d) (hr : Odd r) (rmod : r%3=2) (sq : simple (d*r)),
    (badRoots d).card < (badRoots (d*r)).card := by
  intro roots badRoots simple d r hd hr rmod sq
  obtain ⟨k,eqr⟩ := hr
  obtain ⟨w,eq,m⟩ := quotient_mod_three (seed_mod_three d hd) k
  rw [← eqr] at eq m
  obtain ⟨q,qp,dv,q3⟩ := exists_prime_mod3 w (m.trans rmod)
  have e : 2^(d*r)+1 = (2^d+1)*w := by rw [pow_mul]; exact eq.symm
  have dd := hd.pos
  have rpos : 0 < r := by omega
  have seedodd := (Even.pow_of_ne_zero (by decide : Even 2) (Nat.mul_pos dd rpos).ne').add_one
  have qs : q ∣ 2^(d*r)+1 := e ▸ dv.mul_left _
  have q2 : q ≠ 2 := fun h => seedodd.not_two_dvd_nat (h ▸ qs)
  have qb : 3 < q := by have := qp.two_le; omega
  have fresh : q ∉ badRoots d := by
    intro h
    apply sq q qp qb
    rw [e]
    exact Nat.mul_dvd_mul (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1) dv
  have pres : q ∈ badRoots (d*r) := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨qp,qs,by positivity⟩,qb⟩,q3⟩
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (bad_mono ⟨k,eqr⟩)).2 ⟨q,pres,fresh⟩)

lemma bad_factor_count :
  let roots (a : ℕ) := (2^a+1).primeFactors.filter (3 < ·)
  let badRoots (a : ℕ) := (roots a).filter (fun p => p % 3 = 2)
  let simple (a : ℕ) := ∀ q : ℕ, q.Prime → 3 < q → ¬ q*q ∣ 2^a+1
  ∀ (L : List ℕ) (odd : Odd L.prod) (sq : simple L.prod),
    (L.filter (fun r => r%3=2)).length ≤ (badRoots L.prod).card := by
  intro roots badRoots simple L odd sq
  induction L with
  | nil => simp
  | cons r L ih =>
    simp only [List.prod_cons] at odd sq ⊢
    obtain ⟨hr,hd⟩ := Nat.odd_mul.mp odd
    rw [Nat.mul_comm r L.prod] at sq ⊢
    have old := ih hd (inherit_simple sq (old_seed hr))
    by_cases m : r%3=2
    · have grow := new_bad_root hd hr m sq
      simp [m]
      dsimp only [badRoots,roots] at *; omega
    · have grow := Finset.card_le_card (bad_mono (d:=L.prod) hr)
      simpa [m] using old.trans grow

lemma budget :
  let roots (a : ℕ) := (2^a+1).primeFactors.filter (3 < ·)
  let badRoots (a : ℕ) := (roots a).filter (fun p => p % 3 = 2)
  let balance (a : ℕ) (Q : Finset ℕ) :=
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)
  let support (a : ℕ) := (fun s : Finset ℕ =>
    s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] (roots a)
  ∀ {a : ℕ} (bal : balance a (support a)),
    padicValNat 3 (2^a+1) + (badRoots a).card ≤ 8 := by
  intro roots badRoots balance support a bal
  let Q := support a
  have good (p : ℕ) (h : p ∈ Q) := primes_in_support a p h
  have hp : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 := fun p h =>
    ⟨(good p h).1, by have := (good p h).2; omega⟩
  have h3Q : 3 ∉ Q := fun h => (lt_irrefl 3) (good 3 h).2
  obtain ⟨_,start,_⟩ := facts hp (prime_dvd_prime_pow (e:=8) Nat.prime_three) bal
  have sub : badRoots a ⊆ Q := by
    intro p h
    obtain ⟨hm,p3⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h).1
    exact start p (Nat.prime_of_mem_primeFactors hm) (by omega) (by simp; omega)
      (Nat.dvd_of_mem_primeFactors hm)
  have enough : 3^(badRoots a).card ∣ ∏ p ∈ Q, (p+1) := by
    apply Dvd.dvd.trans _ (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) sub)
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p h => by
      have := (Finset.mem_filter.mp h).2
      change p%3=2 at this
      omega)
  by_contra! h
  have dv := (pow_dvd_pow 3 (show 9 ≤ padicValNat 3 (2^a+1) + (badRoots a).card by omega))
  rw [pow_add] at dv
  have lhs := dv.trans (Nat.mul_dvd_mul (show 3^padicValNat 3 (2^a+1) ∣ 2^a+1 from pow_padicValNat_dvd) enough)
  have big : 3^9 ∣ (2^a+1)*8192*(∏ p ∈ Q, (p+1)) := by
    exact lhs.trans ⟨8192,by ring⟩
  change (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = _ at bal
  rw [bal] at big
  have right : 2^(a+1)*6561*(∏ p ∈ Q, p) = 3^8*(2^(a+1)*(∏ p ∈ Q, p)) := by ring
  rw [right, show (3:ℕ)^9=3^8*3 by decide] at big
  exact three_not_dvd_rhs hp h3Q (Nat.dvd_of_mul_dvd_mul_left (by positivity) big)

lemma odd_multiplicity_budget :
  let roots (a : ℕ) := (2^a+1).primeFactors.filter (3 < ·)
  let balance (a : ℕ) (Q : Finset ℕ) :=
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)
  let support (a : ℕ) := (fun s : Finset ℕ =>
    s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] (roots a)
  ∀ {a : ℕ} (odd : Odd a) (bal : balance a (support a)),
    padicValNat 3 a + (a.primeFactorsList.filter (fun p => p%3=2)).length ≤ 7 := by
  intro roots balance support a odd bal
  have eq := Nat.prod_primeFactorsList odd.pos.ne'
  have count := bad_factor_count a.primeFactorsList (by rwa [eq]) (by rw [eq]; exact simple_of_balance bal)
  rw [eq] at count
  have cap := budget bal
  have v : padicValNat 3 (2^a+1) = 1 + padicValNat 3 a := by
    simpa [padicValNat.self (by decide : 1 < 3)] using
      (padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (by decide : Odd 3) (by decide) (by decide) odd)
  omega

lemma seed_disjoint :
  let roots (a : ℕ) := (2^a+1).primeFactors.filter (3 < ·)
  ∀ {p q : ℕ} (cop : Nat.Coprime p q),
    Disjoint (roots p) (roots q) := by
  intro roots p q cop
  apply Finset.disjoint_left.mpr
  intro r hr hs
  have div (k : ℕ) (h : r ∈ roots k) : r ∣ 4^k-1 := by
    have dv := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1
    have hk : 1 ≤ 2^k := Nat.one_le_pow k 2 (by decide)
    have hh := Nat.sub_add_cancel hk
    have e : 4^k-1 = (2^k+1)*(2^k-1) := by
      rw [show (4:ℕ) = 2*2 by decide,mul_pow]
      have key : 2^k*2^k = (2^k+1)*(2^k-1)+1 := by
        nlinarith only [hh,congrArg (fun t => t * 2^k) hh]
      omega
    rw [e]
    exact dv.mul_right _
  have h := Nat.dvd_gcd (div p hr) (div q hs)
  rw [Nat.pow_sub_one_gcd_pow_sub_one,cop.gcd_eq_one] at h
  have l := Nat.le_of_dvd (by decide : 0 < 4^1-1) h
  have := (Finset.mem_filter.mp hr).2
  omega

/-- Coprime odd prime exponents have disjoint seed factors. A size comparison supplies a third factor for their product. -/
lemma distinct_large_primes :
  let roots (a : ℕ) := (2^a+1).primeFactors.filter (3 < ·)
  let simple (a : ℕ) := ∀ q : ℕ, q.Prime → 3 < q → ¬ q*q ∣ 2^a+1
  ∀ {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (pn : 3 < p) (qn : 3 < q) (ne : p ≠ q) (sq : simple (p*q)),
    3 ≤ (roots (p*q)).card := by
  intro roots simple p q pp qp pn qn ne sq
  have po := Nat.odd_iff.mpr (pp.eq_two_or_odd.resolve_left (by omega))
  have qo := Nat.odd_iff.mpr (qp.eq_two_or_odd.resolve_left (by omega))
  have dp := old_seed (d:=p) qo
  have dq : 2^q+1 ∣ 2^(p*q)+1 := by rw [Nat.mul_comm]; exact old_seed po
  have dis := seed_disjoint ((Nat.coprime_primes pp qp).mpr ne)
  have hp := roots_pos (by omega : 2 ≤ p) (by omega) (inherit_simple sq dp)
  have hq := roots_pos (by omega : 2 ≤ q) (by omega) (inherit_simple sq dq)
  have sub := Finset.union_subset (roots_mono dp) (roots_mono dq)
  by_contra! small
  have cover : roots p ∪ roots q = roots (p*q) := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_union_of_disjoint dis]
    dsimp only [roots] at *; omega
  have no3 : ¬3 ∣ p*q := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp h; omega
  have v : padicValNat 3 (2^(p*q)+1) = 1 := by
    simpa [padicValNat.self (by decide : 1 < 3),padicValNat.eq_zero_of_not_dvd no3] using
      (padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (by decide : Odd 3) (by decide) (by decide) (po.mul qo))
  have seedodd : Odd (2^(p*q)+1) := (Even.pow_of_ne_zero (by decide : Even 2) (Nat.mul_pos pp.pos qp.pos).ne').add_one
  have free : Squarefree (2^(p*q)+1) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro t tp
    rcases lt_or_ge 3 t with ht | ht
    · exact sq t tp ht
    have smallp := tp.two_le
    rcases (show t=2 ∨ t=3 by omega) with rfl | rfl
    · exact fun h => seedodd.not_two_dvd_nat ((dvd_mul_right 2 2).trans h)
    · intro h
      have vx := (Nat.prime_three.pow_dvd_iff_le_factorization seedodd.pos.ne').mp (show 3^2 ∣ _ from h)
      rw [Nat.factorization_def _ Nat.prime_three,v] at vx
      omega
  have product : 2^(p*q)+1 ∣ (2^p+1)*(2^q+1) := by
    rw [← Nat.prod_primeFactors_of_squarefree free]
    apply (Nat.prod_primeFactors_dvd_iff (by positivity)).mpr
    intro t ht
    have tp := Nat.prime_of_mem_primeFactors ht
    apply Nat.mem_primeFactors.mpr
    refine ⟨tp,?_,by positivity⟩
    by_cases big : 3 < t
    · have hr : t ∈ roots (p*q) := Finset.mem_filter.mpr ⟨ht,big⟩
      rw [← cover] at hr
      rcases Finset.mem_union.mp hr with h | h
      · exact (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1).mul_right _
      · exact (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1).mul_left _
    · have n2 : t ≠ 2 := by
        rintro rfl
        exact seedodd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors ht)
      have t2 := tp.two_le
      obtain rfl : t=3 := by omega
      have := seed_mod_three p po
      exact (show 3 ∣ 2^p+1 by omega).mul_right _
  have smallprod := Nat.le_of_dvd (by positivity) product
  have ex : p+q+2 ≤ p*q := by
    have := Nat.mul_le_mul (show 2 ≤ p-1 by omega) (show 2 ≤ q-1 by omega)
    have ep : p-1+1=p := by omega
    have eq : q-1+1=q := by omega
    nlinarith only [this,congrArg₂ (·*·) ep eq,ep,eq]
  have powers := Nat.pow_le_pow_right (by decide : 0 < 2) ex
  rw [pow_add,pow_add] at powers
  have lp : 2 ≤ 2^p := Nat.le_self_pow pp.pos.ne' _
  have lq : 2 ≤ 2^q := Nat.le_self_pow qp.pos.ne' _
  nlinarith [Nat.mul_le_mul_left (2^q) lp,Nat.mul_le_mul_right (2^p) lq]

lemma two_roots_odd_shape :
  let roots (a : ℕ) := (2^a+1).primeFactors.filter (3 < ·)
  let balance (a : ℕ) (Q : Finset ℕ) :=
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)
  let support (a : ℕ) := (fun s : Finset ℕ =>
    s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] (roots a)
  ∀ {a : ℕ} (big : 27 < a) (odd : Odd a) (two : (roots a).card ≤ 2) (bal : balance a (support a)),
    a.Prime ∨ (∃ p, p.Prime ∧ a = p^2) ∨ ∃ p, p.Prime ∧ a = 3*p := by
  intro roots balance support a big odd two bal
  rcases two_roots_odd big odd two bal with prime | ⟨p,q,pp,qp,eq⟩
  · exact Or.inl prime
  right
  by_cases same : p=q
  · exact Or.inl ⟨p,pp,by simpa [same,pow_two] using eq⟩
  by_cases p3 : p=3
  · exact Or.inr ⟨q,qp,by simpa [p3] using eq⟩
  by_cases q3 : q=3
  · exact Or.inr ⟨p,pp,by simpa [q3,Nat.mul_comm] using eq⟩
  rw [eq] at odd two bal
  have po := Nat.odd_iff.mp (Nat.odd_mul.mp odd).1
  have qo := Nat.odd_iff.mp (Nat.odd_mul.mp odd).2
  have ph := pp.two_le
  have qh := qp.two_le
  have := distinct_large_primes pp qp (by omega) (by omega) same (simple_of_balance bal)
  dsimp only [roots] at *; omega

lemma child_iff :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  ∀ {p c : ℕ},
    c ∈ kids p ↔ c.Prime ∧ 3 < c ∧ c ∣ p+1 := by
  intro kids p c
  simp only [kids,mem_filter,Nat.mem_primeFactors]
  tauto

lemma factor_successor :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  ∀ {p : ℕ} (sq : ∀ t ∈ kids p, ¬t*t ∣ p+1),
    p+1 = 2^(p+1).factorization 2 * 3^(p+1).factorization 3 * ∏ t ∈ kids p, t := by
  intro kids p sq
  let S := (p+1).primeFactors
  let F := fun t => t^(p+1).factorization t
  have sub : S ⊆ insert 2 (insert 3 (kids p)) := by
    intro t ht
    by_cases h : 3 < t
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨ht,h⟩))
    · have := (Nat.prime_of_mem_primeFactors ht).two_le
      rcases (show t=2 ∨ t=3 by omega) with rfl | rfl <;> simp
  have fresh2 : 2 ∉ insert 3 (kids p) := by simp [kids]
  have fresh3 : 3 ∉ kids p := by simp [kids]
  calc
    _ = ∏ t ∈ S, F t := Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero _)
    _ = ∏ t ∈ insert 2 (insert 3 (kids p)), F t := by
      apply Finset.prod_subset sub
      intro t _ h
      have v : (p+1).factorization t = 0 := Finsupp.notMem_support_iff.mp (by simpa [S] using h)
      simp [F,v]
    _ = _ := by
      rw [prod_insert fresh2,prod_insert fresh3,← mul_assoc]
      apply congrArg (fun x => F 2 * F 3 * x)
      apply prod_congr rfl
      intro t ht
      obtain ⟨hp,_,dv⟩ := child_iff.mp ht
      have pos : 0 < (p+1).factorization t := hp.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
      have small : ¬ 2 ≤ (p+1).factorization t := fun h => sq t ht
        (by simpa [pow_two] using (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr h)
      have eq : (p+1).factorization t = 1 := by omega
      simp only [F,eq,pow_one]

lemma branch_balance :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let charge (S : Finset ℕ) (z : ℕ) : ℕ := ∑ p ∈ S, (p+1).factorization z
  let Branch (Q : Finset ℕ) (r : ℕ) : Prop :=
    r ∈ Q ∧ (∀ p ∈ Q, p.Prime ∧ 3 < p) ∧ Q.biUnion kids = Q.erase r ∧
    (∀ p ∈ Q, ∀ q ∈ Q, ∀ t ∈ kids p, t ∈ kids q → p=q) ∧
    (∀ p ∈ Q, ∀ t ∈ kids p, ¬t*t ∣ p+1)
  ∀ {Q : Finset ℕ} {r : ℕ} (b : Branch Q r),
    r * (∏ p ∈ Q, (p+1)) = 2^(charge Q 2)*3^(charge Q 3)*(∏ p ∈ Q, p) := by
  intro kids charge Branch Q r b
  have dis : (Q : Set ℕ).PairwiseDisjoint kids := by
    intro p hp q hq neq
    exact Finset.disjoint_left.mpr (fun t ht ht' => neq (b.2.2.2.1 p hp q hq t ht ht'))
  have split : (∏ p ∈ Q, ∏ q ∈ kids p, q) = ∏ q ∈ Q.erase r, q := by
    rw [← Finset.prod_biUnion dis,b.2.2.1]
  have terms := Finset.prod_congr (s₁:=Q) (s₂:=Q) rfl fun p hp => factor_successor (b.2.2.2.2 p hp)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum,split] at terms
  rw [terms,← Finset.mul_prod_erase Q (fun p : ℕ => p) b.1]
  dsimp only [charge]
  ring

/-- Split the support by reachability from each of the two roots. Uniqueness of each incoming edge makes the parts disjoint. -/
lemma split_at_two_roots :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let Branch (Q : Finset ℕ) (r : ℕ) : Prop :=
    r ∈ Q ∧ (∀ p ∈ Q, p.Prime ∧ 3 < p) ∧ Q.biUnion kids = Q.erase r ∧
    (∀ p ∈ Q, ∀ q ∈ Q, ∀ t ∈ kids p, t ∈ kids q → p=q) ∧
    (∀ p ∈ Q, ∀ t ∈ kids p, ¬t*t ∣ p+1)
  ∀ {Q : Finset ℕ} {a u v : ℕ} (primes : ∀ p ∈ Q, p.Prime ∧ 3 < p) (bal : (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)) (roots : (2^a+1).primeFactors.filter (3 < ·) = {u,v}) (ne : u≠v),
    ∃ C D : Finset ℕ, Disjoint C D ∧ C ∪ D = Q ∧ Branch C u ∧ Branch D v := by
  intro kids Branch Q a u v primes bal roots ne
  classical
  have hp : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 := fun p h => ⟨(primes p h).1,by have := (primes p h).2; omega⟩
  obtain ⟨closed,start,unique,consumed,_,ns,_⟩ := facts hp (prime_dvd_prime_pow (e:=8) Nat.prime_three) bal
  have pair (r : ℕ) (h : r = u ∨ r = v) : r.Prime ∧ 3 < r ∧ r ∣ 2^a+1 := by
    have rm : r ∈ (2^a+1).primeFactors.filter (3 < ·) := by rw [roots]; simpa using h
    obtain ⟨hpf,h3⟩ := mem_filter.mp rm
    exact ⟨Nat.prime_of_mem_primeFactors hpf,h3,Nat.dvd_of_mem_primeFactors hpf⟩
  have base (r : ℕ) (hr : r = u ∨ r = v) : r ∈ Q := by
    obtain ⟨pr,large,dv⟩ := pair r hr
    exact start _ pr (by omega) (by simp;omega) dv
  have next {p t : ℕ} (h : p ∈ Q) (ht : t ∈ kids p) : t ∈ Q := by
    obtain ⟨pr,large,dv⟩ := child_iff.mp ht
    exact closed t pr (by omega) (by simp;omega) p h dv
  have nobody {p r : ℕ} (h : p ∈ Q) (hr : r = u ∨ r = v) : r ∉ kids p := by
    obtain ⟨pr,large,dv⟩ := pair r hr
    exact fun hk => consumed r pr (by omega) (by simp;omega) dv p h (child_iff.mp hk).2.2
  have un {p q t : ℕ} (hp : p ∈ Q) (hq : q ∈ Q) (ht : t ∈ kids p) (ht' : t ∈ kids q) : p=q := by
    obtain ⟨pr,large,dv⟩ := child_iff.mp ht
    exact unique t pr (by omega) (by simp;omega) p hp q hq dv (child_iff.mp ht').2.2
  have once {p t : ℕ} (hp : p ∈ Q) (ht : t ∈ kids p) : ¬t*t ∣ p+1 := by
    obtain ⟨pr,large,_⟩ := child_iff.mp ht
    exact ns t pr (by omega) (by simp;omega) p hp
  have incoming {t : ℕ} (ht : t ∈ Q) (hu : t≠u) (hv : t≠v) : ∃ p ∈ Q, t ∈ kids p := by
    obtain ⟨pr,large⟩ := primes t ht
    have dv : t ∣ 2^(a+1)*6561*(∏ p ∈ Q, p) :=
      (Finset.dvd_prod_of_mem (fun p : ℕ => p) ht).mul_left _
    rw [← bal] at dv
    rcases pr.dvd_mul.mp dv with lhs | prod
    · rcases pr.dvd_mul.mp lhs with seed | power
      · have rm := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,seed,by positivity⟩,large⟩
        rw [roots] at rm
        simp [hu,hv] at rm
      · have two := pr.dvd_of_dvd_pow (n:=13) (show t ∣ 2^13 from power)
        have := Nat.le_of_dvd (by decide : 0<2) two
        omega
    · obtain ⟨p,hp,d⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp prod
      exact ⟨p,hp,child_iff.mpr ⟨pr,large,d⟩⟩
  let reaches := Relation.ReflTransGen (fun p t => t ∈ kids p) u
  let C := Q.filter reaches
  let D := Q \ C
  have reachable {t : ℕ} (path : reaches t) : t ∈ Q := by
    induction path with
    | refl => exact base u (Or.inl rfl)
    | tail _ edge ih => exact next ih edge
  have cm {t : ℕ} : t ∈ C ↔ reaches t := ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨reachable h,h⟩⟩
  have um : u ∈ C := cm.mpr .refl
  have vn : v ∉ C := by
    intro h
    rcases (cm.mp h).cases_tail with e | ⟨p,hp,edge⟩
    · exact ne e.symm
    · exact nobody (reachable hp) (Or.inr rfl) edge
  have vm : v ∈ D := mem_sdiff.mpr ⟨base v (Or.inr rfl),vn⟩
  have cs : C ⊆ Q := filter_subset _ _
  have ds : D ⊆ Q := sdiff_subset
  have left {p t : ℕ} (h : p ∈ C) (hk : t ∈ kids p) : t ∈ C := cm.mpr ((cm.mp h).tail hk)
  have right {p t : ℕ} (h : p ∈ D) (hk : t ∈ kids p) : t ∈ D := by
    apply mem_sdiff.mpr
    refine ⟨next (ds h) hk,?_⟩
    intro ht
    rcases (cm.mp ht).cases_tail with e | ⟨q,path,edge⟩
    · exact nobody (ds h) (Or.inl e) hk
    · exact (mem_sdiff.mp h).2 ((un (ds h) (reachable path) hk edge).symm ▸ cm.mpr path)
  refine ⟨C,D,Finset.disjoint_sdiff,Finset.union_sdiff_of_subset cs,
    ⟨um,fun p h => primes p (cs h),?_,fun _ h _ h' _ => un (cs h) (cs h'),fun _ h _ => once (cs h)⟩,
    ⟨vm,fun p h => primes p (ds h),?_,fun _ h _ h' _ => un (ds h) (ds h'),fun _ h _ => once (ds h)⟩⟩
  · ext t
    constructor
    · intro h
      obtain ⟨p,hp,hk⟩ := mem_biUnion.mp h
      exact mem_erase.mpr ⟨fun e => nobody (cs hp) (Or.inl e) hk,left hp hk⟩
    · intro h
      obtain ⟨hne,hm⟩ := mem_erase.mp h
      rcases (cm.mp hm).cases_tail with e | ⟨p,path,edge⟩
      · exact (hne e).elim
      · exact mem_biUnion.mpr ⟨p,cm.mpr path,edge⟩
  · ext t
    constructor
    · intro h
      obtain ⟨p,hp,hk⟩ := mem_biUnion.mp h
      exact mem_erase.mpr ⟨fun e => nobody (ds hp) (Or.inr e) hk,right hp hk⟩
    · intro h
      obtain ⟨hne,hm⟩ := mem_erase.mp h
      have notu : t≠u := fun e => (mem_sdiff.mp hm).2 (e ▸ um)
      obtain ⟨p,hp,edge⟩ := incoming (ds hm) notu hne
      exact mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨hp,fun hc => (mem_sdiff.mp hm).2 (left hc edge)⟩,edge⟩

lemma gain_ge_one :
  let gain (p : ℕ) : ℚ := 1 + 1/(p:ℚ)
  ∀ (p : ℕ),
    1 ≤ gain p := by
  intro gain p
  exact le_add_of_nonneg_right (by positivity)

lemma abundance_mono :
  let gain (p : ℕ) : ℚ := 1 + 1/(p:ℚ)
  let abundance (C : Finset ℕ) : ℚ := ∏ p ∈ C, gain p
  ∀ {C D : Finset ℕ} (sub : C ⊆ D),
    abundance C ≤ abundance D := by
  intro gain abundance C D sub
  exact Finset.prod_le_prod_of_subset_of_one_le sub (fun i _ => (by positivity : (0:ℚ) ≤ 1+1/i))
      (fun i _ _ => gain_ge_one i)

lemma potential_decreases :
  let potential (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
  ∀ {p k : ℕ} (h : 2 ≤ k) (hle : k ≤ p),
    potential p ≤ potential k := by
  intro potential p k h hle
  have hk : (2:ℚ) ≤ k := by exact_mod_cast h
  have hp : (k:ℚ) ≤ p := by exact_mod_cast hle
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

/-- Cancelling all nonroot factors inside a component gives its exact rational abundancy. -/
lemma local_ratio :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let charge (S : Finset ℕ) (z : ℕ) : ℕ := ∑ p ∈ S, (p+1).factorization z
  let Branch (Q : Finset ℕ) (r : ℕ) : Prop :=
    r ∈ Q ∧ (∀ p ∈ Q, p.Prime ∧ 3 < p) ∧ Q.biUnion kids = Q.erase r ∧
    (∀ p ∈ Q, ∀ q ∈ Q, ∀ t ∈ kids p, t ∈ kids q → p=q) ∧
    (∀ p ∈ Q, ∀ t ∈ kids p, ¬t*t ∣ p+1)
  let gain (p : ℕ) : ℚ := 1 + 1/(p:ℚ)
  let abundance (C : Finset ℕ) : ℚ := ∏ p ∈ C, gain p
  ∀ {C : Finset ℕ} {r : ℕ} (branch : Branch C r),
    (r:ℚ) * abundance C = 2^(charge C 2) * 3^(charge C 3) := by
  intro kids charge Branch gain abundance C r branch
  have pos : (0:ℚ) < ∏ q ∈ C, (q:ℚ) := prod_pos (fun q h => by exact_mod_cast (branch.2.1 q h).1.pos)
  have cast := congrArg (Nat.cast : ℕ → ℚ) (branch_balance branch)
  push_cast at cast
  have e : abundance C = (∏ q ∈ C, ((q:ℚ)+1))/(∏ q ∈ C, (q:ℚ)) := by
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro q h
    have hq : (0:ℚ) < q := by exact_mod_cast (branch.2.1 q h).1.pos
    dsimp [gain]
    field_simp
  rw [e,← mul_div_assoc,div_eq_iff pos.ne']
  exact cast

lemma leaf_factors :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let leaves (C : Finset ℕ) : Finset ℕ := C.filter (fun p => kids p = ∅)
  ∀ {C : Finset ℕ} {q : ℕ} (h : q ∈ leaves C),
    ∀ t ∈ (q+1).primeFactors, t=2 ∨ t=3 := by
  intro kids leaves C q h
  intro t ht
  have eq := (mem_filter.mp h).2
  have small : ¬3<t := fun hg => by
    have hh : t ∈ kids q := mem_filter.mpr ⟨ht,hg⟩
    rw [eq] at hh
    exact notMem_empty _ hh
  have := (Nat.prime_of_mem_primeFactors ht).two_le
  omega

lemma charge_small :
  let charge (S : Finset ℕ) (z : ℕ) : ℕ := ∑ p ∈ S, (p+1).factorization z
  ∀ {C : Finset ℕ} (T : Finset ℕ) (sub : T ⊆ C) (dv : ∀ q ∈ T, 3 ∣ q+1),
    T.card ≤ charge C 3 := by
  intro charge C T sub dv
  have h : T.card ≤ ∑ q ∈ T, (q+1).factorization 3 := by
    simpa using Finset.sum_le_sum (s:=T) (f:=fun _ => 1) (g:=fun q => (q+1).factorization 3)
      (fun q h => Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) (dv q h))
  exact h.trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))

lemma charged_subset :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let leaves (C : Finset ℕ) : Finset ℕ := C.filter (fun p => kids p = ∅)
  let chargedLeaves (C : Finset ℕ) : Finset ℕ := (leaves C).filter (fun p => 3 ∣ p+1)
  ∀ (C : Finset ℕ),
    chargedLeaves C ⊆ C := by
  intro kids leaves chargedLeaves C
  exact (filter_subset _ _).trans (filter_subset _ _)

lemma all_charged_are_leaves :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let charge (S : Finset ℕ) (z : ℕ) : ℕ := ∑ p ∈ S, (p+1).factorization z
  let leaves (C : Finset ℕ) : Finset ℕ := C.filter (fun p => kids p = ∅)
  let chargedLeaves (C : Finset ℕ) : Finset ℕ := (leaves C).filter (fun p => 3 ∣ p+1)
  ∀ {C : Finset ℕ} (sat : (chargedLeaves C).card = charge C 3),
    ∀ p ∈ C, 3 ∣ p+1 → p ∈ chargedLeaves C := by
  intro kids charge leaves chargedLeaves C sat
  intro p hp hd
  by_contra hn
  have sub : insert p (chargedLeaves C) ⊆ C := insert_subset hp (charged_subset C)
  have h := charge_small _ sub (fun q h => by
    rcases mem_insert.mp h with rfl | mem
    · exact hd
    · exact (mem_filter.mp mem).2)
  rw [card_insert_of_notMem hn,sat] at h
  dsimp only [charge] at *; omega

lemma unit_leaf_cost :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let charge (S : Finset ℕ) (z : ℕ) : ℕ := ∑ p ∈ S, (p+1).factorization z
  let leaves (C : Finset ℕ) : Finset ℕ := C.filter (fun p => kids p = ∅)
  let chargedLeaves (C : Finset ℕ) : Finset ℕ := (leaves C).filter (fun p => 3 ∣ p+1)
  ∀ {C : Finset ℕ} (sat : (chargedLeaves C).card = charge C 3) {p : ℕ} (hp : p ∈ chargedLeaves C),
    (p+1).factorization 3 = 1 := by
  intro kids charge leaves chargedLeaves C sat p hp
  have one : 0 < (p+1).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) (mem_filter.mp hp).2
  let T := (chargedLeaves C).erase p
  have small : T.card ≤ ∑ q ∈ T, (q+1).factorization 3 := by
    simpa using Finset.sum_le_sum (s:=T) (f:=fun _ => 1) (g:=fun q => (q+1).factorization 3)
      (fun q h => Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _)
        (mem_filter.mp (mem_of_mem_erase h)).2)
  have total : ∑ q ∈ chargedLeaves C, (q+1).factorization 3 ≤ charge C 3 :=
    sum_le_sum_of_subset_of_nonneg (charged_subset C) (fun _ _ _ => Nat.zero_le _)
  have er : (p+1).factorization 3 + (∑ q ∈ T, (q+1).factorization 3) =
      ∑ q ∈ chargedLeaves C, (q+1).factorization 3 :=
    Finset.add_sum_erase (chargedLeaves C) (fun q => (q+1).factorization 3) hp
  have sz : T.card+1 = (chargedLeaves C).card := Finset.card_erase_add_one hp
  omega

/-- Choose one child of each non-leaf and telescope the Graham weight along the resulting disjoint paths. -/
lemma local_upper :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let Branch (Q : Finset ℕ) (r : ℕ) : Prop :=
    r ∈ Q ∧ (∀ p ∈ Q, p.Prime ∧ 3 < p) ∧ Q.biUnion kids = Q.erase r ∧
    (∀ p ∈ Q, ∀ q ∈ Q, ∀ t ∈ kids p, t ∈ kids q → p=q) ∧
    (∀ p ∈ Q, ∀ t ∈ kids p, ¬t*t ∣ p+1)
  let gain (p : ℕ) : ℚ := 1 + 1/(p:ℚ)
  let potential (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
  let abundance (C : Finset ℕ) : ℚ := ∏ p ∈ C, gain p
  let leaves (C : Finset ℕ) : Finset ℕ := C.filter (fun p => kids p = ∅)
  ∀ {C : Finset ℕ} {r : ℕ} (b : Branch C r) (w : ℕ → ℚ) (caps : ∀ p ∈ C, gain p ≤ w p ∧ w p ≤ potential p) (step : ∀ p ∈ C, ∀ q ∈ kids p, w q ≠ potential q → gain q * w p ≤ w q),
    abundance C ≤ ∏ q ∈ leaves C, w q := by
  intro kids Branch gain potential abundance leaves C r b w caps step
  classical
  let g := fun p => if h : (kids p).Nonempty then (kids p).min' h else 1
  have cm {p t : ℕ} (hp : p ∈ C) (ht : t ∈ kids p) : t ∈ C :=
    mem_of_mem_erase (b.2.2.1 ▸ mem_biUnion.mpr ⟨p,hp,ht⟩)
  have gm {p : ℕ} (h : g p ∈ C) : g p ∈ kids p := by
    by_cases n : (kids p).Nonempty
    · simpa [g,n] using min'_mem (kids p) n
    · have := (b.2.1 _ h).2
      simp [g,n] at this
  have eql : C.filter (fun p => g p ∉ C) = leaves C := by
    ext p
    simp only [leaves,mem_filter]
    refine and_congr_right fun hp => ⟨?_,?_⟩
    · intro hn
      by_contra notempty
      have n := Finset.nonempty_iff_ne_empty.mpr notempty
      apply hn (cm hp _)
      simpa [g,n] using min'_mem (kids p) n
    · intro eq h
      have := gm h
      simpa [eq] using this
  rw [← eql]
  apply path_bound g w C.card C rfl (fun p hp => (b.2.1 p hp).1.pos)
  · intro p hp h
    obtain ⟨pr,gt,dv⟩ := child_iff.mp (gm h)
    have := two_mul_le pr (by omega) (b.2.1 _ hp).1 (by have := (b.2.1 _ hp).2; omega) dv
    omega
  · intro p hp t ht h eq
    exact b.2.2.2.1 p hp t ht _ (gm h) (eq ▸ gm (eq ▸ h))
  · exact fun p hp => (caps p hp).1
  · intro p hp h
    by_cases eq : w (g p) = potential (g p)
    · rw [eq]
      obtain ⟨pr,gt,dv⟩ := child_iff.mp (gm h)
      exact (mul_le_mul_of_nonneg_left (caps p hp).2 (by positivity)).trans
        (B_step pr.two_le (two_mul_le pr (by omega) (b.2.1 _ hp).1 (by have := (b.2.1 _ hp).2; omega) dv))
    · exact step p hp _ (gm h) eq

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma path_bounds :
  let weight (p : ℕ) : ℚ :=
    if p=3 then 1 else
    if p=7 then 1 else
    if p=11 then 9/8 else
    if p=43 then 33/32 else
    if p=23 then 96/91 else
    if p=137 then 92/91 else
    if p=31 then 256/243 else
    if p=61 then 248/243 else
    if p=47 then 36/35 else
    if p=127 then 96/95 else
    ((p:ℚ)+1)/(p-1)
  ∀ {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (h7 : p ≠ 7),
    1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ ((p:ℚ)+1)/(p-1) := by
  intro weight p hp h3 h7
  have lower := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B hp.two_le
  by_cases small : p < 488
  · exact (by decide +kernel : ∀ x : Fin 488, x.val.Prime → x.val ≠ 3 → x.val ≠ 7 →
      1+1/(x.val:ℚ) ≤ weight x.val ∧ weight x.val ≤ ((x.val:ℚ)+1)/(x.val-1)) ⟨p,small⟩ hp h3 h7
  have eq : weight p = ((p:ℚ)+1)/(p-1) := by simp [weight, show ∀ t < 488, p ≠ t from fun t ht => by omega, *]
  rw [eq]
  exact ⟨lower, le_rfl⟩

private theorem standard_decreasing {p k : ℕ} (hk : 2 ≤ k) (hkp : k ≤ p) :
    ((p:ℚ)+1)/(p-1) ≤ ((k:ℚ)+1)/(k-1) := by
  have h₁ : (2:ℚ) ≤ k := by exact_mod_cast hk
  have h₂ : (k:ℚ) ≤ p := by exact_mod_cast hkp
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

lemma step_at :
  let weight (p : ℕ) : ℚ :=
    if p=3 then 1 else
    if p=7 then 1 else
    if p=11 then 9/8 else
    if p=43 then 33/32 else
    if p=23 then 96/91 else
    if p=137 then 92/91 else
    if p=31 then 256/243 else
    if p=61 then 248/243 else
    if p=47 then 36/35 else
    if p=127 then 96/95 else
    ((p:ℚ)+1)/(p-1)
  ∀ {p c T J : ℕ} (hpp : p.Prime) (h3 : p ≠ 3) (h7 : p ≠ 7) (hd : c ∣ p+1) (ht : 2 ≤ T) (hc : 0 < c) (hj : T < c*J) (tail : (1+1/(c:ℚ))*(((T:ℚ)+1)/(T-1)) ≤ weight c) (test : ∀ j : Fin J, (c*j.val-1).Prime →
      (1+1/(c:ℚ))*weight (c*j.val-1) ≤ weight c),
    (1+1/(c:ℚ))*weight p ≤ weight c := by
  intro weight p c T J hpp h3 h7 hd ht hc hj tail test
  by_cases large : T ≤ p
  · exact (mul_le_mul_of_nonneg_left ((path_bounds hpp h3 h7).2.trans
      (standard_decreasing ht large)) (by positivity)).trans tail
  obtain ⟨j,eq⟩ := hd
  have jlt : j < J := by
    by_contra! h
    have := Nat.mul_le_mul_left c h
    omega
  have ep : p = c*j-1 := by omega
  rw [ep] at hpp ⊢
  exact test ⟨j,jlt⟩ hpp

lemma step :
  let gain (p : ℕ) : ℚ := 1 + 1/(p:ℚ)
  let potential (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
  let weight (p : ℕ) : ℚ :=
    if p=3 then 1 else
    if p=7 then 1 else
    if p=11 then 9/8 else
    if p=43 then 33/32 else
    if p=23 then 96/91 else
    if p=137 then 92/91 else
    if p=31 then 256/243 else
    if p=61 then 248/243 else
    if p=47 then 36/35 else
    if p=127 then 96/95 else
    ((p:ℚ)+1)/(p-1)
  ∀ {p c : ℕ} (hp : p.Prime) (h3p : p ≠ 3) (h7p : p ≠ 7) (h3c : c ≠ 3) (h7c : c ≠ 7) (hd : c ∣ p+1) (changeW : weight c ≠ potential c),
    gain c * weight p ≤ weight c := by
  intro gain potential weight p c hp h3p h7p h3c h7c hd changeW
  by_cases h11 : c=11
  · subst c
    exact step_at (T:=65) (J:=6) hp h3p h7p hd (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)
  by_cases h43 : c=43
  · subst c
    exact step_at (T:=257) (J:=6) hp h3p h7p hd (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)
  by_cases h23 : c=23
  · subst c
    exact step_at (T:=183) (J:=8) hp h3p h7p hd (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)
  by_cases h137 : c=137
  · subst c
    exact step_at (T:=547) (J:=4) hp h3p h7p hd (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)
  by_cases h31 : c=31
  · subst c
    exact step_at (T:=99) (J:=4) hp h3p h7p hd (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)
  by_cases h61 : c=61
  · subst c
    exact step_at (T:=487) (J:=8) hp h3p h7p hd (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)
  by_cases h47 : c=47
  · subst c
    exact step_at (T:=281) (J:=6) hp h3p h7p hd (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)
  by_cases h127 : c=127
  · subst c
    exact step_at (T:=761) (J:=6) hp h3p h7p hd (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)
  exact (changeW (by simp [weight,potential,h3c,h7c,h11,h43,h23,h137,h31,h61,h47,h127])).elim

lemma prime_of_single_factor {u q : ℕ} (hu : 1 < u) (hq : q.Prime)
    (one : ∀ {t}, t.Prime → t ∣ u → t=q) (sq : ¬ q*q ∣ u) : u.Prime := by
  have e := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : u ≠ 0) one
  generalize h : u.primeFactorsList.length = k at e
  cases k with
  | zero => simp_all
  | succ k =>
    cases k with
    | zero => simpa [e] using hq
    | succ k =>
      exfalso
      apply sq
      rw [e,pow_succ,pow_succ]
      exact ⟨q^k,by ring⟩

lemma prime_pair :
  let roots (a : ℕ) := (2^a+1).primeFactors.filter (3 < ·)
  let simple (a : ℕ) := ∀ q : ℕ, q.Prime → 3 < q → ¬ q*q ∣ 2^a+1
  ∀ {a u v : ℕ} (hu : 1 < u) (hv : 1 < v) (good : ∀ t : ℕ, t.Prime → (t ∣ u ∨ t ∣ v) → 3 < t) (seed : 2^a+1 = 9*u*v) (sq : simple a) (two : (roots a).card=2),
    u.Prime ∧ v.Prime ∧ u≠v ∧ roots a = {u,v} := by
  intro roots simple a u v hu hv good seed sq two
  let s := u.minFac
  let t := v.minFac
  have ps : s.Prime := Nat.minFac_prime (by omega)
  have pt : t.Prime := Nat.minFac_prime (by omega)
  have ds : s ∣ u := Nat.minFac_dvd _
  have dt : t ∣ v := Nat.minFac_dvd _
  have du : u ∣ 2^a+1 := seed ▸ dvd_mul_of_dvd_left (dvd_mul_left u 9) v
  have dv : v ∣ 2^a+1 := seed ▸ dvd_mul_left v _
  have mem {q : ℕ} (pr : q.Prime) (hd : q ∣ u ∨ q ∣ v) : q ∈ roots a := by
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,
      hd.elim (fun h=>h.trans du) (fun h=>h.trans dv),by positivity⟩,good q pr hd⟩
  have distinct {q : ℕ} (pr : q.Prime) (h : q ∣ u) (h' : q ∣ v) : False := by
    apply sq q pr (good q pr (Or.inl h))
    rw [seed,mul_assoc]
    exact (Nat.mul_dvd_mul h h').mul_left 9
  have st : s≠t := fun h => distinct ps ds (h ▸ dt)
  have both : ({s,t} : Finset ℕ) ⊆ roots a := by
    simp [Finset.insert_subset_iff,mem ps (Or.inl ds),mem pt (Or.inr dt)]
  have all := (Finset.eq_of_subset_of_card_le both (by simp [two,st])).symm
  have only {q : ℕ} (pr : q.Prime) (h : q ∣ u ∨ q ∣ v) : q=s ∨ q=t := by
    simpa [all] using mem pr h
  have up := prime_of_single_factor hu ps (fun pr h => (only pr (Or.inl h)).resolve_right
    (fun eq => distinct pr h (eq ▸ dt))) (fun h => sq s ps (good s ps (Or.inl ds)) (h.trans du))
  have vp := prime_of_single_factor hv pt (fun pr h => (only pr (Or.inr h)).resolve_left
    (fun eq => distinct pr (eq ▸ ds) h)) (fun h => sq t pt (good t pt (Or.inr dt)) (h.trans dv))
  have es : s=u := (Nat.prime_dvd_prime_iff_eq ps up).mp ds
  have et : t=v := (Nat.prime_dvd_prime_iff_eq pt vp).mp dt
  exact ⟨up,vp,es ▸ et ▸ st,es ▸ et ▸ all⟩

/-- For a=3p the seed is nine times two coprime cofactors. Two simple roots force both cofactors to be prime. -/
lemma triple_seed :
  let roots (a : ℕ) := (2^a+1).primeFactors.filter (3 < ·)
  let simple (a : ℕ) := ∀ q : ℕ, q.Prime → 3 < q → ¬ q*q ∣ 2^a+1
  ∀ {p : ℕ} (pp : p.Prime) (big : 41 ≤ p) (sq : simple (3*p)) (two : (roots (3*p)).card=2),
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u≠v ∧ roots (3*p) = {u,v} ∧
          3*u=2^p+1 ∧ 3*v+2^p=(2^p)^2+1 ∧ 2^(3*p)+1=9*u*v ∧
          u%8=3 ∧ v%8=3 ∧ 2^34+1 ≤ u ∧ 2^34+1 ≤ v := by
  intro roots simple p pp big sq two
  have po := pp.odd_of_ne_two (by omega)
  let x := 2^p
  have xm : x%3=2 := seed_mod_three p po
  let t := x/3
  have xe : x=3*t+2 := by dsimp [t]; omega
  let u := t+1
  let v := 3*t*(t+1)+1
  have e1 : 3*u=x+1 := by rw [xe]; dsimp [u]; ring
  have e2 : 3*v+x=x^2+1 := by rw [xe]; dsimp [v]; ring
  have seed : 2^(3*p)+1=9*u*v := by
    rw [Nat.mul_comm 3 p,pow_mul]
    change x^3+1=_
    rw [xe]
    dsimp [u,v]
    ring
  have xmax : 2^41 ≤ x := Nat.pow_le_pow_right (by decide) big
  have ub : 2^34+1 ≤ u := by norm_num at xmax ⊢; omega
  have vb : 2^34+1 ≤ v := by
    have ht : 1 ≤ t := by dsimp [u] at ub; omega
    have := Nat.mul_le_mul ht (show 1 ≤ t+1 by omega)
    dsimp [v,u] at *
    nlinarith [Nat.mul_le_mul_left (t+1) ht]
  have np : ¬3 ∣ p := fun h => (by omega : 3≠p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h)
  have val : padicValNat 3 (x+1)=1 := by
    simpa [x,padicValNat.self (by decide : 1<3),padicValNat.eq_zero_of_not_dvd np] using
      (padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (by decide : Odd 3) (by decide) (by decide) po)
  have no3u : ¬3 ∣ u := by
    intro h
    have dv : 3^2 ∣ x+1 := e1 ▸ Nat.mul_dvd_mul (dvd_refl 3) h
    have hh := (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity : x+1≠0)).mp dv
    rw [Nat.factorization_def _ Nat.prime_three,val] at hh
    omega
  have xm8 : x%8=0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact pow_dvd_pow 2 (by omega : 3 ≤ p)
  have u8 : u%8=3 := by omega
  have v8 : v%8=3 := by
    have hx2 : x^2%8=0 := by rw [Nat.pow_mod,xm8]
    omega
  have good (q : ℕ) (pr : q.Prime) (dv : q ∣ u ∨ q ∣ v) : 3 < q := by
    have hq := pr.two_le
    by_contra! small
    rcases (show q=2 ∨ q=3 by omega) with rfl | rfl
    · rcases dv with h | h <;> omega
    · rcases dv with h | h
      · exact no3u h
      · dsimp [v] at h; have : 3 ∣ 3*t*(t+1) := dvd_mul_of_dvd_left (dvd_mul_right 3 t) _; omega
  obtain ⟨up,vp,ne,eq⟩ := prime_pair (by omega : 1<u) (by omega : 1<v) good seed sq two
  exact ⟨u,v,up,vp,ne,eq,e1,e2,seed,u8,v8,ub,vb⟩

lemma charge_totals :
  let balance (a : ℕ) (Q : Finset ℕ) :=
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let charge (S : Finset ℕ) (z : ℕ) : ℕ := ∑ p ∈ S, (p+1).factorization z
  let Branch (Q : Finset ℕ) (r : ℕ) : Prop :=
    r ∈ Q ∧ (∀ p ∈ Q, p.Prime ∧ 3 < p) ∧ Q.biUnion kids = Q.erase r ∧
    (∀ p ∈ Q, ∀ q ∈ Q, ∀ t ∈ kids p, t ∈ kids q → p=q) ∧
    (∀ p ∈ Q, ∀ t ∈ kids p, ¬t*t ∣ p+1)
  ∀ {p u v : ℕ} {Q C D : Finset ℕ} (cu : Branch C u) (dv : Branch D v) (dis : Disjoint C D) (all : C∪D=Q) (e : balance (3*p) Q) (seed : 2^(3*p)+1 = 9*u*v),
    charge C 2 + charge D 2 + 12 = 3*p ∧ charge C 3 + charge D 3 = 6 := by
  intro balance kids charge Branch p u v Q C D cu dv dis all e seed
  have b1 := branch_balance cu
  have b2 := branch_balance dv
  dsimp only [balance] at e
  rw [← all,prod_union dis,prod_union dis,seed] at e
  have posC : 0 < ∏ q ∈ C, q := prod_pos (fun q h => (cu.2.1 q h).1.pos)
  have posD : 0 < ∏ q ∈ D, q := prod_pos (fun q h => (dv.2.1 q h).1.pos)
  have eq : 2^(charge C 2+charge D 2+13)*3^(charge C 3+charge D 3+2) = 2^(3*p+1)*3^8 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos posC posD)
    simp only [pow_add]
    calc
      _ = 9*8192*((2^charge C 2*3^charge C 3*(∏ q ∈ C, q))*(2^charge D 2*3^charge D 3*(∏ q ∈ D, q))) := by ring
      _ = _ := by rw [← b1,← b2]; rw [pow_succ (2:ℕ) (3*p)] at e; nlinarith only [e]
  have ek := congrArg (padicValNat 2) eq
  have ej := congrArg (padicValNat 3) eq
  rw [padicValNat_mul_pow_left _ _ (by decide : 2≠3),padicValNat_mul_pow_left _ _ (by decide : 2≠3)] at ek
  rw [padicValNat_mul_pow_right _ _ (by decide : 3≠2),padicValNat_mul_pow_right _ _ (by decide : 3≠2)] at ej
  omega

lemma bracket :
  let delta : ℚ := 1+1/2^33
  let close (z t : ℚ) : Prop := t ≤ z*delta ∧ z ≤ t*delta
  ∀ {x z t : ℚ} (hx : (2:ℚ)^41 ≤ x) (hz : 0 ≤ z) (ht : 0 ≤ t) (eq : (x+1)*z=t*x ∨ (x^2-x+1)*z=t*x^2),
    close z t := by
  intro delta close x z t hx hz ht eq
  have xp : 0 < x := by norm_num at hx; linarith
  have de : (1:ℚ) ≤ delta := by norm_num [delta]
  have x1 : x+1 ≤ x*delta := by norm_num [delta] at *; linarith
  have x2 : x^2 ≤ (x^2-x+1)*delta := by
    norm_num [delta] at *
    nlinarith [mul_nonneg (show 0 ≤ x-8589934593 by linarith) xp.le]
  have x3 : x^2-x+1 ≤ x^2 := by norm_num at hx; linarith
  rcases eq with h | h
  · constructor
    · apply (le_of_mul_le_mul_right (a:=x) _ xp)
      nlinarith only [h,mul_le_mul_of_nonneg_right x1 hz]
    · have le : z ≤ t := by
        apply le_of_mul_le_mul_right (a:=x) _ xp
        nlinarith only [h,hz]
      exact le.trans (le_mul_of_one_le_right ht de)
  · constructor
    · have le : t ≤ z := by
        apply le_of_mul_le_mul_right (a:=x^2) _ (sq_pos_of_pos xp)
        nlinarith only [h,mul_le_mul_of_nonneg_right x3 hz]
      exact le.trans (le_mul_of_one_le_right hz de)
    · apply le_of_mul_le_mul_right (a:=x^2) _ (sq_pos_of_pos xp)
      nlinarith only [h,mul_le_mul_of_nonneg_right x2 hz,congrArg (fun w : ℚ => w*delta) h]

lemma target_floor :
  let delta : ℚ := 1+1/2^33
  let target (j d : ℕ) : ℚ := 3^(j+1)/2^d
  let close (z t : ℚ) : Prop := t ≤ z*delta ∧ z ≤ t*delta
  ∀ {z : ℚ} {j d : ℕ} (lo : 1 ≤ z) (h : close z (target j d)),
    2^d * 2^33 ≤ 3^(j+1)*(2^33+1) := by
  intro delta target close z j d lo h
  have e := lo.trans h.2
  dsimp only [target,delta] at e
  have p : (0:ℚ) < 2^d := by positivity
  field_simp at e
  exact_mod_cast e

/-- The total charges are 3p minus 12 at 2 and six at 3. Each component has abundancy between one and two. Rounding to a power of three divided by a power of two leaves three unordered charge allocations. -/
lemma select :
  let balance (a : ℕ) (Q : Finset ℕ) :=
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let charge (S : Finset ℕ) (z : ℕ) : ℕ := ∑ p ∈ S, (p+1).factorization z
  let Branch (Q : Finset ℕ) (r : ℕ) : Prop :=
    r ∈ Q ∧ (∀ p ∈ Q, p.Prime ∧ 3 < p) ∧ Q.biUnion kids = Q.erase r ∧
    (∀ p ∈ Q, ∀ q ∈ Q, ∀ t ∈ kids p, t ∈ kids q → p=q) ∧
    (∀ p ∈ Q, ∀ t ∈ kids p, ¬t*t ∣ p+1)
  let gain (p : ℕ) : ℚ := 1 + 1/(p:ℚ)
  let abundance (C : Finset ℕ) : ℚ := ∏ p ∈ C, gain p
  let delta : ℚ := 1+1/2^33
  let close (z t : ℚ) : Prop := t ≤ z*delta ∧ z ≤ t*delta
  ∀ {p u v : ℕ} {Q C D : Finset ℕ} (big : 41 ≤ p) (cu : Branch C u) (dv : Branch D v) (dis : Disjoint C D) (all : C∪D=Q) (bal : balance (3*p) Q) (seed : 2^(3*p)+1=9*u*v) (ue : 3*u=2^p+1) (ve : 3*v+2^p=(2^p)^2+1),
    (charge C 3=0 ∨ charge D 3=0) ∨
        (charge C 3=1 ∧ close (abundance C) (9/8)) ∨
        (charge D 3=1 ∧ close (abundance D) (9/8)) ∨
        (charge C 3=3 ∧ close (abundance C) (81/64) ∧ charge D 3=3 ∧ close (abundance D) (81/64)) := by
  intro balance kids charge Branch gain abundance delta close p u v Q C D big cu dv dis all bal seed ue ve
  let target (j d : ℕ) : ℚ := 3^(j+1)/2^d
  obtain ⟨E,J⟩ := charge_totals cu dv dis all bal seed
  change charge C 2 + charge D 2 + 12 = 3*p at E
  change charge C 3 + charge D 3 = 6 at J
  have one (S : Finset ℕ) : 1 ≤ abundance S := by
    simpa [abundance,gain] using (abundance_mono (empty_subset S))
  have hu := local_ratio cu
  have hv := local_ratio dv
  let x : ℚ := 2^p
  have xlarge : (2:ℚ)^41 ≤ x := pow_le_pow_right₀ (by norm_num) big
  have xp : 0 < x := by dsimp [x]; positivity
  have ueq : 3*(u:ℚ)=x+1 := by dsimp [x]; exact_mod_cast ue
  have veq : 3*(v:ℚ)+x=x^2+1 := by dsimp [x]; exact_mod_cast ve
  have en : (2:ℚ)^(charge C 2+charge D 2)*4096=x^3 := by
    have h := congrArg (fun n : ℕ => (2:ℚ)^n) E
    norm_num [x,pow_add,Nat.mul_comm 3 p,pow_mul] at h ⊢; exact h
  have jn : (3:ℚ)^charge C 3*3^charge D 3=729 := by rw [← pow_add,J]; norm_num
  have both : (u:ℚ)*v*(abundance C*abundance D)*4096=x^3*729 := by
    calc
      _ = (((u:ℚ)*abundance C)*((v:ℚ)*abundance D))*4096 := by ring
      _ = _ := by rw [hu,hv]; rw [← jn,← en,pow_add]; ring
  have uve : 9*(u:ℚ)*v=x^3+1 := by nlinarith only [congrArg (fun w : ℚ => w*(3*v)) ueq,congrArg (fun w : ℚ => w*(x+1)) veq]
  have prodsmall : abundance C * abundance D < 2 := by
    by_contra! h
    have uvpos : 0 ≤ (u:ℚ)*v := by positivity
    have := mul_le_mul_of_nonneg_left h uvpos
    nlinarith only [this,both,uve,show (0:ℚ) ≤ x^3 by positivity]
  have lt (S T : Finset ℕ) (e : abundance S * abundance T < 2) : abundance S < 2 :=
    (le_mul_of_one_le_right (zero_le_one.trans (one S)) (one T)).trans_lt e
  have exp {s k r : ℕ} {z y : ℚ} (e : (r:ℚ)*z=2^s*3^k) (zlt : z<2) (rpos : 0<(r:ℚ))
      (rlt : 2*(r:ℚ) < y) : (2:ℚ)^s < y := by
    have h : (2:ℚ)^s ≤ 2^s*3^k := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    rw [← e] at h
    exact h.trans_lt ((mul_lt_mul_of_pos_left zlt rpos).trans (by linarith))
  have lu : charge C 2 ≤ p := by
    have h := exp hu (lt C D prodsmall) (by exact_mod_cast (cu.2.1 _ cu.1).1.pos)
      (y:=x) (by norm_num at xlarge; linarith)
    exact (Nat.le_of_lt ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp h))
  have lv : charge D 2 ≤ 2*p := by
    have h := exp hv (lt D C (mul_comm (abundance D) _ ▸ prodsmall)) (by exact_mod_cast (dv.2.1 _ dv.1).1.pos)
      (y:=x^2) (by norm_num at xlarge; nlinarith [sq_nonneg x])
    have hx : x^2=(2:ℚ)^(2*p) := by rw [Nat.mul_comm 2 p,pow_mul]
    rw [hx] at h
    exact (Nat.le_of_lt ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp h))
  let d := p-charge C 2
  let e := 2*p-charge D 2
  have sd : d+e=12 := by dsimp [d,e]; omega
  have dex : (2:ℚ)^charge C 2*2^d=x := by rw [← pow_add]; dsimp [d,x]; congr 1; omega
  have eex : (2:ℚ)^charge D 2*2^e=x^2 := by rw [← pow_add]; dsimp [e,x]; rw [←pow_mul]; congr 1; omega
  have tc := bracket (z:=abundance C) (t:=target (charge C 3) d) xlarge (zero_le_one.trans (one C))
    (by dsimp [target]; positivity) (Or.inl (by
      rw [← ueq,← dex]; dsimp [target]; rw [pow_succ]; field_simp; nlinarith only [hu]))
  have td := bracket (z:=abundance D) (t:=target (charge D 3) e) xlarge (zero_le_one.trans (one D))
    (by dsimp [target]; positivity) (Or.inr (by
      have v3 : x^2-x+1=3*(v:ℚ) := by linarith
      rw [v3,← eex]; dsimp [target]; rw [pow_succ]; field_simp; nlinarith only [hv]))
  have t1 := target_floor (one C) tc
  have t2 := target_floor (one D) td
  have t3 : charge D 3=6-charge C 3 := by omega
  have t4 : e=12-d := by omega
  rw [t3,t4] at t2
  have tab : ∀ j : Fin 7, ∀ k : Fin 13,
      2^k.val*2^33 ≤ 3^(j.val+1)*(2^33+1) →
      2^(12-k.val)*2^33 ≤ 3^(6-j.val+1)*(2^33+1) →
      j.val=0 ∨ j.val=6 ∨ (j.val=1 ∧ k.val=3) ∨ (j.val=5 ∧ k.val=9) ∨ (j.val=3 ∧ k.val=6) := by decide +kernel
  rcases tab ⟨charge C 3,by omega⟩ ⟨d,by omega⟩ t1 t2 with h | h | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (by dsimp at h; omega))
  · dsimp at h k; exact Or.inr (Or.inl ⟨h,by norm_num [h,k,target] at tc; norm_num [close,delta]; exact tc⟩)
  · dsimp at h k; have j : charge D 3=1 := by omega
    have ee : e=3 := by omega
    exact Or.inr (Or.inr (Or.inl ⟨j,by norm_num [j,ee,target] at td; norm_num [close,delta]; exact td⟩))
  · dsimp at h k; have j : charge D 3=3 := by omega
    have ee : e=6 := by omega
    exact Or.inr (Or.inr (Or.inr ⟨h,by norm_num [h,k,target] at tc; norm_num [close,delta]; exact tc,j,by norm_num [j,ee,target] at td; norm_num [close,delta]; exact td⟩))

lemma kid_mem :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let Branch (Q : Finset ℕ) (r : ℕ) : Prop :=
    r ∈ Q ∧ (∀ p ∈ Q, p.Prime ∧ 3 < p) ∧ Q.biUnion kids = Q.erase r ∧
    (∀ p ∈ Q, ∀ q ∈ Q, ∀ t ∈ kids p, t ∈ kids q → p=q) ∧
    (∀ p ∈ Q, ∀ t ∈ kids p, ¬t*t ∣ p+1)
  ∀ {C : Finset ℕ} {r p q : ℕ} (b : Branch C r) (hp : p ∈ C) (hc : q ∈ kids p),
    q ∈ C := by
  intro kids Branch C r p q b hp hc
  exact mem_of_mem_erase (b.2.2.1 ▸ mem_biUnion.mpr ⟨p,hp,hc⟩)

lemma w_bounds :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let Branch (Q : Finset ℕ) (r : ℕ) : Prop :=
    r ∈ Q ∧ (∀ p ∈ Q, p.Prime ∧ 3 < p) ∧ Q.biUnion kids = Q.erase r ∧
    (∀ p ∈ Q, ∀ q ∈ Q, ∀ t ∈ kids p, t ∈ kids q → p=q) ∧
    (∀ p ∈ Q, ∀ t ∈ kids p, ¬t*t ∣ p+1)
  let gain (p : ℕ) : ℚ := 1 + 1/(p:ℚ)
  let potential (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
  let weight (p : ℕ) : ℚ :=
    if p=3 then 1 else
    if p=7 then 1 else
    if p=11 then 9/8 else
    if p=43 then 33/32 else
    if p=23 then 96/91 else
    if p=137 then 92/91 else
    if p=31 then 256/243 else
    if p=61 then 248/243 else
    if p=47 then 36/35 else
    if p=127 then 96/95 else
    ((p:ℚ)+1)/(p-1)
  ∀ {C : Finset ℕ} {r p : ℕ} (b : Branch C r) (seven : 7 ∉ C) (h : p ∈ C),
    gain p ≤ weight p ∧ weight p ≤ potential p := by
  intro kids Branch gain potential weight C r p b seven h
  exact path_bounds (b.2.1 _ h).1 (by have := (b.2.1 _ h).2; omega) (by rintro rfl; exact seven h)

lemma w_step :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let Branch (Q : Finset ℕ) (r : ℕ) : Prop :=
    r ∈ Q ∧ (∀ p ∈ Q, p.Prime ∧ 3 < p) ∧ Q.biUnion kids = Q.erase r ∧
    (∀ p ∈ Q, ∀ q ∈ Q, ∀ t ∈ kids p, t ∈ kids q → p=q) ∧
    (∀ p ∈ Q, ∀ t ∈ kids p, ¬t*t ∣ p+1)
  let gain (p : ℕ) : ℚ := 1 + 1/(p:ℚ)
  let potential (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
  let weight (p : ℕ) : ℚ :=
    if p=3 then 1 else
    if p=7 then 1 else
    if p=11 then 9/8 else
    if p=43 then 33/32 else
    if p=23 then 96/91 else
    if p=137 then 92/91 else
    if p=31 then 256/243 else
    if p=61 then 248/243 else
    if p=47 then 36/35 else
    if p=127 then 96/95 else
    ((p:ℚ)+1)/(p-1)
  ∀ {C : Finset ℕ} {r p q : ℕ} (b : Branch C r) (seven : 7 ∉ C) (h : p ∈ C) (hq : q ∈ kids p) (ch : weight q ≠ potential q),
    gain q * weight p ≤ weight q := by
  intro kids Branch gain potential weight C r p q b seven h hq ch
  have hh := kid_mem b h hq
  apply step (b.2.1 _ h).1 (by have := (b.2.1 _ h).2; omega)
    (by rintro rfl; exact seven h) (by have := (b.2.1 _ hh).2; omega)
    (by rintro rfl; exact seven hh) (child_iff.mp hq).2.2 ch

lemma potential_root :
  let potential (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
  let slack : ℚ := 1+1/2^33
  ∀ {r : ℕ} (hr : 2^34+1 ≤ r),
    potential r ≤ slack := by
  intro potential slack r hr
  exact (potential_decreases (by decide : 2 ≤ 2^34+1) hr).trans (by decide +kernel)

lemma pure_product :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let Branch (Q : Finset ℕ) (r : ℕ) : Prop :=
    r ∈ Q ∧ (∀ p ∈ Q, p.Prime ∧ 3 < p) ∧ Q.biUnion kids = Q.erase r ∧
    (∀ p ∈ Q, ∀ q ∈ Q, ∀ t ∈ kids p, t ∈ kids q → p=q) ∧
    (∀ p ∈ Q, ∀ t ∈ kids p, ¬t*t ∣ p+1)
  let leaves (C : Finset ℕ) : Finset ℕ := C.filter (fun p => kids p = ∅)
  let pureLeaves (C : Finset ℕ) : Finset ℕ := (leaves C).filter (fun p => ¬ 3 ∣ p+1)
  let weight (p : ℕ) : ℚ :=
    if p=3 then 1 else
    if p=7 then 1 else
    if p=11 then 9/8 else
    if p=43 then 33/32 else
    if p=23 then 96/91 else
    if p=137 then 92/91 else
    if p=31 then 256/243 else
    if p=61 then 248/243 else
    if p=47 then 36/35 else
    if p=127 then 96/95 else
    ((p:ℚ)+1)/(p-1)
  ∀ {C : Finset ℕ} {r : ℕ} (b : Branch C r) (seven : 7 ∉ C),
    (∏ q ∈ pureLeaves C, weight q) ≤
        (if 31 ∈ C then (256/243 : ℚ) else 1)*(96/95)*(2048/2047) := by
  intro kids Branch leaves pureLeaves weight C r b seven
  classical
  let w := fun q => if q=31 ∧ 31 ∉ C then (1:ℚ) else weight q
  have sm {q : ℕ} (hq : q ∈ pureLeaves C) : q ∈ C := (mem_filter.mp (mem_filter.mp hq).1).1
  have weq {q : ℕ} (hq : q ∈ pureLeaves C) : w q=weight q := by
    have h := sm hq
    dsimp [w]
    split_ifs with cond
    · exact (cond.2 (cond.1 ▸ h)).elim
    · rfl
  have est := mersenne_bound w (pureLeaves C) (fun q h => (b.2.1 q (sm h)).1)
    (fun q h => two_pow_of_no_odd_prime (fun c hc hn hdiv => by
      have := leaf_factors (mem_filter.mp h).1 c (Nat.mem_primeFactors.mpr ⟨hc,hdiv,by positivity⟩)
      exact (mem_filter.mp h).2 ((this.resolve_left hn) ▸ hdiv)))
    (fun q h => by rw [weq h]; exact ⟨(by positivity : (0:ℚ)<1).trans_le
       ((gain_ge_one q).trans (w_bounds b seven (sm h)).1),(w_bounds b seven (sm h)).2⟩)
    (by by_cases h : 31∈C <;> simp [w,h,weight] <;> norm_num)
  rw [prod_congr rfl (fun q h => weq h)] at est
  by_cases h : 31∈C <;> simpa [w,h,weight] using est

lemma path_upper :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let Branch (Q : Finset ℕ) (r : ℕ) : Prop :=
    r ∈ Q ∧ (∀ p ∈ Q, p.Prime ∧ 3 < p) ∧ Q.biUnion kids = Q.erase r ∧
    (∀ p ∈ Q, ∀ q ∈ Q, ∀ t ∈ kids p, t ∈ kids q → p=q) ∧
    (∀ p ∈ Q, ∀ t ∈ kids p, ¬t*t ∣ p+1)
  let gain (p : ℕ) : ℚ := 1 + 1/(p:ℚ)
  let potential (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
  let abundance (C : Finset ℕ) : ℚ := ∏ p ∈ C, gain p
  let leaves (C : Finset ℕ) : Finset ℕ := C.filter (fun p => kids p = ∅)
  let chargedLeaves (C : Finset ℕ) : Finset ℕ := (leaves C).filter (fun p => 3 ∣ p+1)
  let weight (p : ℕ) : ℚ :=
    if p=3 then 1 else
    if p=7 then 1 else
    if p=11 then 9/8 else
    if p=43 then 33/32 else
    if p=23 then 96/91 else
    if p=137 then 92/91 else
    if p=31 then 256/243 else
    if p=61 then 248/243 else
    if p=47 then 36/35 else
    if p=127 then 96/95 else
    ((p:ℚ)+1)/(p-1)
  ∀ {C : Finset ℕ} {r : ℕ} (b : Branch C r) (seven : 7 ∉ C) (w : ℕ → ℚ) (caps : ∀ p ∈ C, gain p ≤ w p ∧ w p ≤ potential p) (step : ∀ p ∈ C, ∀ q ∈ kids p, w q ≠ potential q → gain q * w p ≤ w q) (less : ∀ p, w p ≤ weight p),
    abundance C ≤ (∏ q ∈ chargedLeaves C, w q) *
          ((if 31 ∈ C then (256/243 : ℚ) else 1)*(96/95)*(2048/2047)) := by
  intro kids Branch gain potential abundance leaves chargedLeaves weight C r b seven w caps step less
  let pureLeaves (C : Finset ℕ) : Finset ℕ := (leaves C).filter (fun p => ¬ 3 ∣ p+1)
  have h := local_upper b w caps step
  have e : (∏ q ∈ chargedLeaves C, w q)*(∏ q ∈ pureLeaves C, w q) = ∏ q ∈ leaves C,w q :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [← e] at h
  have nonneg {p : ℕ} (hp : p ∈ C) := (zero_le_one.trans (gain_ge_one p)).trans (caps p hp).1
  have pure := (prod_le_prod (s:=pureLeaves C) (f:=w) (g:=weight)
    (fun q h => nonneg (mem_filter.mp (mem_filter.mp h).1).1) (fun q _ => less q)).trans (pure_product b seven)
  exact h.trans (mul_le_mul_of_nonneg_left pure (prod_nonneg fun q h => nonneg (charged_subset C h)))

lemma plain_upper :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let Branch (Q : Finset ℕ) (r : ℕ) : Prop :=
    r ∈ Q ∧ (∀ p ∈ Q, p.Prime ∧ 3 < p) ∧ Q.biUnion kids = Q.erase r ∧
    (∀ p ∈ Q, ∀ q ∈ Q, ∀ t ∈ kids p, t ∈ kids q → p=q) ∧
    (∀ p ∈ Q, ∀ t ∈ kids p, ¬t*t ∣ p+1)
  let gain (p : ℕ) : ℚ := 1 + 1/(p:ℚ)
  let abundance (C : Finset ℕ) : ℚ := ∏ p ∈ C, gain p
  let leaves (C : Finset ℕ) : Finset ℕ := C.filter (fun p => kids p = ∅)
  let chargedLeaves (C : Finset ℕ) : Finset ℕ := (leaves C).filter (fun p => 3 ∣ p+1)
  let weight (p : ℕ) : ℚ :=
    if p=3 then 1 else
    if p=7 then 1 else
    if p=11 then 9/8 else
    if p=43 then 33/32 else
    if p=23 then 96/91 else
    if p=137 then 92/91 else
    if p=31 then 256/243 else
    if p=61 then 248/243 else
    if p=47 then 36/35 else
    if p=127 then 96/95 else
    ((p:ℚ)+1)/(p-1)
  let mcap : ℚ := (256/243)*(96/95)*(2048/2047)
  ∀ {C : Finset ℕ} {r : ℕ} (b : Branch C r) (seven : 7 ∉ C),
    abundance C ≤ (∏ q ∈ chargedLeaves C, weight q)*mcap := by
  intro kids Branch gain abundance leaves chargedLeaves weight mcap C r b seven
  have h := path_upper b seven weight (fun _ => w_bounds b seven) (fun _ h _ hk => w_step b seven h hk)
    (fun _ => le_rfl)
  split_ifs at h with hm
  · exact h
  · have pos : 0 ≤ ∏ q ∈ chargedLeaves C, weight q := prod_nonneg (fun q h =>
      ((zero_le_one.trans (gain_ge_one q)).trans (w_bounds b seven (charged_subset C h)).1))
    exact h.trans (mul_le_mul_of_nonneg_left (by norm_num [mcap]) pos)

lemma pinned_upper :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let Branch (Q : Finset ℕ) (r : ℕ) : Prop :=
    r ∈ Q ∧ (∀ p ∈ Q, p.Prime ∧ 3 < p) ∧ Q.biUnion kids = Q.erase r ∧
    (∀ p ∈ Q, ∀ q ∈ Q, ∀ t ∈ kids p, t ∈ kids q → p=q) ∧
    (∀ p ∈ Q, ∀ t ∈ kids p, ¬t*t ∣ p+1)
  let gain (p : ℕ) : ℚ := 1 + 1/(p:ℚ)
  let abundance (C : Finset ℕ) : ℚ := ∏ p ∈ C, gain p
  let leaves (C : Finset ℕ) : Finset ℕ := C.filter (fun p => kids p = ∅)
  let chargedLeaves (C : Finset ℕ) : Finset ℕ := (leaves C).filter (fun p => 3 ∣ p+1)
  let weight (p : ℕ) : ℚ :=
    if p=3 then 1 else
    if p=7 then 1 else
    if p=11 then 9/8 else
    if p=43 then 33/32 else
    if p=23 then 96/91 else
    if p=137 then 92/91 else
    if p=31 then 256/243 else
    if p=61 then 248/243 else
    if p=47 then 36/35 else
    if p=127 then 96/95 else
    ((p:ℚ)+1)/(p-1)
  let slack : ℚ := 1+1/2^33
  let pinned (q i : ℕ) : ℚ := if i=q then min (weight i) (gain i*slack) else weight i
  ∀ {C : Finset ℕ} {r q : ℕ} (b : Branch C r) (seven : 7 ∉ C) (hr : 2^34+1 ≤ r) (direct : q ∈ kids r),
    abundance C ≤ (∏ c ∈ chargedLeaves C, pinned q c)*
          ((if 31 ∈ C then (256/243 : ℚ) else 1)*(96/95)*(2048/2047)) := by
  intro kids Branch gain abundance leaves chargedLeaves weight slack pinned C r q b seven hr direct
  let potential (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
  have less (p : ℕ) : pinned q p ≤ weight p := by
    simp only [pinned]
    split_ifs <;> first | exact min_le_left .. | rfl
  apply path_upper b seven _ _ _ less
  · intro p hp
    refine ⟨?_,(less p).trans (w_bounds b seven hp).2⟩
    by_cases e : p=q
    · simp only [pinned,if_pos e,le_min_iff]
      exact ⟨(w_bounds b seven hp).1,le_mul_of_one_le_right (zero_le_one.trans (gain_ge_one p)) (by norm_num [slack])⟩
    · simpa [pinned,e] using (w_bounds b seven hp).1
  · intro p hp c hc ch
    by_cases ce : c=q
    · subst c
      have pr := b.2.2.2.1 p hp r b.1 q hc direct
      subst p
      rw [show pinned q q = min (weight q) (gain q*slack) by simp [pinned]]
      rw [le_min_iff]
      have pos := zero_le_one.trans (gain_ge_one q)
      have std : gain q * weight r ≤ weight q := by
        by_cases cstd : weight q = potential q
        · rw [cstd]
          have qpr := (child_iff.mp direct).1
          have rpr := (b.2.1 _ b.1).1
          have h2 := (child_iff.mp direct).2.1
          have r2 := (b.2.1 _ b.1).2
          exact (mul_le_mul_of_nonneg_left (w_bounds b seven b.1).2 pos).trans
            (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_step qpr.two_le
              (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le qpr (by omega) rpr
                (by omega) (child_iff.mp direct).2.2))
        · exact w_step b seven b.1 direct cstd
      have upper := mul_le_mul_of_nonneg_left (less r) pos
      exact ⟨upper.trans std,upper.trans (mul_le_mul_of_nonneg_left
        ((w_bounds b seven b.1).2.trans (potential_root hr)) pos)⟩
    · simp only [pinned,if_neg ce] at ch ⊢
      exact (mul_le_mul_of_nonneg_left (less p) (zero_le_one.trans (gain_ge_one c))).trans
        (w_step b seven hp hc ch)

/-- When every power of three is used by a distinct leaf, the root congruence forces one such leaf to be its direct child. -/
lemma saturated_child :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let charge (S : Finset ℕ) (z : ℕ) : ℕ := ∑ p ∈ S, (p+1).factorization z
  let Branch (Q : Finset ℕ) (r : ℕ) : Prop :=
    r ∈ Q ∧ (∀ p ∈ Q, p.Prime ∧ 3 < p) ∧ Q.biUnion kids = Q.erase r ∧
    (∀ p ∈ Q, ∀ q ∈ Q, ∀ t ∈ kids p, t ∈ kids q → p=q) ∧
    (∀ p ∈ Q, ∀ t ∈ kids p, ¬t*t ∣ p+1)
  let leaves (C : Finset ℕ) : Finset ℕ := C.filter (fun p => kids p = ∅)
  let chargedLeaves (C : Finset ℕ) : Finset ℕ := (leaves C).filter (fun p => 3 ∣ p+1)
  ∀ {C : Finset ℕ} {r : ℕ} (b : Branch C r) (hr : 12 ≤ r) (res : r%8=3) (sat : (chargedLeaves C).card=charge C 3),
    ∃ q ∈ chargedLeaves C, q ∈ kids r := by
  intro kids charge Branch leaves chargedLeaves C r b hr res sat
  have dv4 : 2^2 ∣ r+1 := by norm_num; omega
  have v2 : (r+1).factorization 2=2 := by
    have lower := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mp dv4
    have upper : ¬ 3 ≤ (r+1).factorization 2 := fun h =>
      (by norm_num; omega : ¬2^3 ∣ r+1) ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr h)
    change 2 ≤ (r+1).factorization 2 at lower
    omega
  have no : ¬3 ∣ r+1 := by
    intro d
    have mem := all_charged_are_leaves sat r b.1 d
    have k := (mem_filter.mp (mem_filter.mp mem).1).2
    have e := factor_successor (b.2.2.2.2 r b.1)
    rw [k,prod_empty,unit_leaf_cost sat mem,v2] at e
    omega
  have r3 : ¬3 ∣ r := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (b.2.1 _ b.1).1).mp h
    omega
  have divfour : (r+1)/4*4 = r+1 := Nat.div_mul_cancel dv4
  have rres : (r+1)%3=2 := by omega
  have cong : ((r+1)/4)%3=2 := by
    rw [← divfour, Nat.mul_mod] at rres
    simpa using rres
  obtain ⟨q,qp,dv,q3⟩ := exists_prime_mod3 _ cong
  have n2 : q≠2 := by rintro rfl; omega
  have big : 3 < q := by have := qp.two_le; omega
  have hd := dv.trans (Nat.div_dvd_of_dvd dv4)
  have kc := child_iff.mpr ⟨qp,big,hd⟩
  exact ⟨q,all_charged_are_leaves sat q (kid_mem b b.1 kc) (by omega),kc⟩

lemma no_exception_at_roots :
  let exceptions : Finset ℕ := {23,47,191,383}
  ∀ {q p u v : ℕ} (hq : q ∈ exceptions) (po : Odd p) (e1 : 3*u=2^p+1) (e2 : 3*v+2^p=(2^p)^2+1),
    ¬ q ∣ u+1 ∧ ¬ q ∣ v+1 := by
  intro exceptions q p u v hq po e1 e2
  have test : ∀ z : ZMod q, 2*z^2+4 ≠ 0 ∧ (2*z^2)^2+4 ≠ 2*z^2 := by
    simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨k,hk⟩ := po
  let y : ℕ := 2^k
  have xx : 2^p = 2*y^2 := by
    rw [hk,pow_succ, Nat.mul_comm 2 k,pow_mul]; dsimp only [y]; ring
  rw [xx] at e1 e2
  have E1 := congrArg (fun n : ℕ => (n : ZMod q)) e1
  have E2 := congrArg (fun n : ℕ => (n : ZMod q)) e2
  push_cast at E1 E2
  constructor
  · intro h
    have hz : (u : ZMod q)+1=0 := by simpa using (ZMod.natCast_eq_zero_iff (u+1) q).2 h
    apply (test (y : ZMod q)).1
    linear_combination 3*hz - E1
  · intro h
    have hz : (v : ZMod q)+1=0 := by simpa using (ZMod.natCast_eq_zero_iff (v+1) q).2 h
    apply (test (y : ZMod q)).2
    linear_combination 3*hz - E2

lemma card_bound :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let charge (S : Finset ℕ) (z : ℕ) : ℕ := ∑ p ∈ S, (p+1).factorization z
  let leaves (C : Finset ℕ) : Finset ℕ := C.filter (fun p => kids p = ∅)
  let chargedLeaves (C : Finset ℕ) : Finset ℕ := (leaves C).filter (fun p => 3 ∣ p+1)
  ∀ (C : Finset ℕ),
    (chargedLeaves C).card ≤ charge C 3 := by
  intro kids charge leaves chargedLeaves C
  exact charge_small _ (charged_subset C) (fun _ h => (mem_filter.mp h).2)

lemma no_zero :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let charge (S : Finset ℕ) (z : ℕ) : ℕ := ∑ p ∈ S, (p+1).factorization z
  let Branch (Q : Finset ℕ) (r : ℕ) : Prop :=
    r ∈ Q ∧ (∀ p ∈ Q, p.Prime ∧ 3 < p) ∧ Q.biUnion kids = Q.erase r ∧
    (∀ p ∈ Q, ∀ q ∈ Q, ∀ t ∈ kids p, t ∈ kids q → p=q) ∧
    (∀ p ∈ Q, ∀ t ∈ kids p, ¬t*t ∣ p+1)
  ∀ {C : Finset ℕ} {r : ℕ} (b : Branch C r) (hr : 12 ≤ r) (res : r%8=3) (j : charge C 3=0),
    False := by
  intro kids charge Branch C r b hr res j
  have sat := le_antisymm (card_bound C) (by dsimp only [charge] at *; omega)
  obtain ⟨q,h,_⟩ := saturated_child b hr res sat
  have := card_pos.mpr ⟨q,h⟩
  dsimp only [charge] at *; omega

lemma product_pair {S : Finset ℕ} {w : ℕ → ℚ} {A B : ℚ} {i : ℕ} (hb : 1≤B) (ba : B≤A)
    (sz : S.card ≤ 2) (all : ∀ q∈S, 0≤w q ∧ w q≤A) (rest : ∀ q∈S, q≠i → w q≤B) :
    (∏ q ∈ S,w q) ≤ A*B := by
  by_cases hm : i∈S
  · have est := prod_le_pow_of_card hb (S:=S.erase i) (β:=w) (k:=1)
      (fun q h => ⟨(all q (mem_of_mem_erase h)).1,rest q (mem_of_mem_erase h) (ne_of_mem_erase h)⟩)
      (by have := card_erase_add_one hm; omega)
    rw [pow_one] at est
    rw [← mul_prod_erase _ _ hm]
    exact mul_le_mul (all i hm).2 est (prod_nonneg fun q h => (all q (mem_of_mem_erase h)).1) (hb.trans ba |> zero_le_one.trans)
  · have est := prod_le_pow_of_card hb (β:=w) (k:=2) (fun q h =>
      ⟨(all q h).1,rest q h (by rintro rfl; exact hm h)⟩) sz
    rw [pow_two] at est
    exact est.trans (mul_le_mul_of_nonneg_right ba (zero_le_one.trans hb))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma small_direct :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let Branch (Q : Finset ℕ) (r : ℕ) : Prop :=
    r ∈ Q ∧ (∀ p ∈ Q, p.Prime ∧ 3 < p) ∧ Q.biUnion kids = Q.erase r ∧
    (∀ p ∈ Q, ∀ q ∈ Q, ∀ t ∈ kids p, t ∈ kids q → p=q) ∧
    (∀ p ∈ Q, ∀ t ∈ kids p, ¬t*t ∣ p+1)
  let leaves (C : Finset ℕ) : Finset ℕ := C.filter (fun p => kids p = ∅)
  let chargedLeaves (C : Finset ℕ) : Finset ℕ := (leaves C).filter (fun p => 3 ∣ p+1)
  let exceptions : Finset ℕ := {23,47,191,383}
  ∀ {C : Finset ℕ} {r q : ℕ} (b : Branch C r) (five : 5∉C) (small : q<1000) (c : q∈chargedLeaves C) (one : (q+1).factorization 3=1) (avoid : ∀ t∈exceptions, ¬t ∣ r+1) (edge : q∈kids r),
    q=11 := by
  intro kids Branch leaves chargedLeaves exceptions C r q b five small c one avoid edge
  have classify : ∀ t : Fin 1000, t.val.Prime → 3<t.val → 3∣t.val+1 →
      (t.val+1).factorization 3=1 → (∀ j∈(t.val+1).primeFactors, j=2 ∨ j=3) →
      t.val=5 ∨ t.val=11 ∨ t.val∈exceptions := by decide +kernel
  have cm := charged_subset C c
  rcases classify ⟨q,small⟩ (b.2.1 q cm).1 (b.2.1 q cm).2 (mem_filter.mp c).2 one
    (leaf_factors (mem_filter.mp c).1) with h | h | h
  · exact (five (h ▸ cm)).elim
  · exact h
  · exact (avoid q h (child_iff.mp edge).2.2).elim

lemma gain_upper :
  let gain (p : ℕ) : ℚ := 1 + 1/(p:ℚ)
  ∀ {q : ℕ} (big : 1000≤q),
    gain q ≤ 1001/1000 := by
  intro gain q big
  have h : (1000:ℚ) ≤ q := by exact_mod_cast big
  dsimp [gain]
  have hq : (0:ℚ)<q := by linarith
  rw [add_comm,← le_sub_iff_add_le,(div_le_iff₀ hq)]
  linarith

lemma defeat :
  let delta : ℚ := 1+1/2^33
  let close (z t : ℚ) : Prop := t ≤ z*delta ∧ z ≤ t*delta
  let slack : ℚ := 1+1/2^33
  ∀ {z t k : ℚ} (h : close z t) (upper : z ≤ k) (less : k*slack<t),
    False := by
  intro delta close slack z t k h upper less
  have e := h.1
  change t ≤ z*slack at e
  exact (not_lt_of_ge (e.trans (mul_le_mul_of_nonneg_right upper (by norm_num [slack])))) less

lemma mcap_upper :
  let mcap : ℚ := (256/243)*(96/95)*(2048/2047)
  ∀ (C : Finset ℕ),
    (if 31∈C then (256/243 : ℚ) else 1)*(96/95)*(2048/2047) ≤ mcap := by
  intro mcap C
  split_ifs <;> norm_num [mcap]

/-- At charge one a small direct child must be 11. The presence and absence of 31 each contradict the required abundancy. -/
lemma one_charge :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let charge (S : Finset ℕ) (z : ℕ) : ℕ := ∑ p ∈ S, (p+1).factorization z
  let Branch (Q : Finset ℕ) (r : ℕ) : Prop :=
    r ∈ Q ∧ (∀ p ∈ Q, p.Prime ∧ 3 < p) ∧ Q.biUnion kids = Q.erase r ∧
    (∀ p ∈ Q, ∀ q ∈ Q, ∀ t ∈ kids p, t ∈ kids q → p=q) ∧
    (∀ p ∈ Q, ∀ t ∈ kids p, ¬t*t ∣ p+1)
  let gain (p : ℕ) : ℚ := 1 + 1/(p:ℚ)
  let abundance (C : Finset ℕ) : ℚ := ∏ p ∈ C, gain p
  let delta : ℚ := 1+1/2^33
  let close (z t : ℚ) : Prop := t ≤ z*delta ∧ z ≤ t*delta
  let exceptions : Finset ℕ := {23,47,191,383}
  ∀ {C : Finset ℕ} {r : ℕ} (b : Branch C r) (hr : 2^34+1 ≤ r) (res : r%8=3) (seven : 7 ∉ C) (avoid : ∀ t∈exceptions, ¬t ∣ r+1) (j : charge C 3=1) (cl : close (abundance C) (9/8)),
    False := by
  intro kids charge Branch gain abundance delta close exceptions C r b hr res seven avoid j cl
  let leaves (C : Finset ℕ) : Finset ℕ := C.filter (fun p => kids p = ∅)
  let chargedLeaves (C : Finset ℕ) : Finset ℕ := (leaves C).filter (fun p => 3 ∣ p+1)
  let weight (p : ℕ) : ℚ :=
    if p=3 then 1 else
    if p=7 then 1 else
    if p=11 then 9/8 else
    if p=43 then 33/32 else
    if p=23 then 96/91 else
    if p=137 then 92/91 else
    if p=31 then 256/243 else
    if p=61 then 248/243 else
    if p=47 then 36/35 else
    if p=127 then 96/95 else
    ((p:ℚ)+1)/(p-1)
  let slack : ℚ := 1+1/2^33
  let mcap : ℚ := (256/243)*(96/95)*(2048/2047)
  let pinned (q i : ℕ) : ℚ := if i=q then min (weight i) (gain i*slack) else weight i
  have five : 5∉C := by
    intro h
    have lo := abundance_mono (singleton_subset_iff.mpr h)
    have hi := cl.2
    norm_num [abundance,gain,delta] at lo hi; linarith
  have sz := card_bound C
  by_cases sat : (chargedLeaves C).card=charge C 3
  · obtain ⟨q,hq,edge⟩ := saturated_child b (by norm_num at hr; omega) res sat
    have singleton : chargedLeaves C={q} :=
      eq_of_subset_of_card_le (singleton_subset_iff.mpr hq) (by rw [sat,j,card_singleton]) |>.symm
    have bound := pinned_upper b seven hr edge
    change abundance C ≤ (∏ c∈chargedLeaves C,pinned q c)*((if 31∈C then (256/243:ℚ) else 1)*(96/95)*(2048/2047)) at bound
    rw [singleton,prod_singleton] at bound
    have pw : pinned q q ≤ gain q*slack := by simpa [pinned] using (min_le_right (weight q) (gain q*slack))
    by_cases small : q<1000
    · have eq := small_direct b five small hq (unit_leaf_cost sat hq) avoid edge
      subst q
      have absent : 31∉C := by
        intro h
        have sub : ({11,31}:Finset ℕ) ⊆ C := by simp [insert_subset_iff,h,charged_subset C hq]
        have lo := abundance_mono sub
        have hi := cl.2
        norm_num [abundance,gain,delta] at lo hi; linarith
      rw [if_neg absent] at bound
      apply defeat cl (bound.trans (mul_le_mul_of_nonneg_right pw (by norm_num)))
      norm_num [slack,gain]
    · have z := mul_le_mul_of_nonneg_right (gain_upper (by omega : 1000≤q)) (show (0 : ℚ) ≤ slack by norm_num [slack])
      apply defeat cl (bound.trans (mul_le_mul (pw.trans z) (mcap_upper C) (by split_ifs <;> norm_num)
        (by norm_num [slack])))
      norm_num [mcap,slack]
  · have nil : chargedLeaves C=∅ := card_eq_zero.mp (by dsimp only [chargedLeaves,leaves,kids,charge] at *; omega)
    have up := plain_upper b seven
    change abundance C ≤ (∏ c∈chargedLeaves C,weight c)*mcap at up
    rw [nil,prod_empty,one_mul] at up
    exact defeat cl up (by norm_num [mcap,slack])

lemma leaf_bounds :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let Branch (Q : Finset ℕ) (r : ℕ) : Prop :=
    r ∈ Q ∧ (∀ p ∈ Q, p.Prime ∧ 3 < p) ∧ Q.biUnion kids = Q.erase r ∧
    (∀ p ∈ Q, ∀ q ∈ Q, ∀ t ∈ kids p, t ∈ kids q → p=q) ∧
    (∀ p ∈ Q, ∀ t ∈ kids p, ¬t*t ∣ p+1)
  let leaves (C : Finset ℕ) : Finset ℕ := C.filter (fun p => kids p = ∅)
  let chargedLeaves (C : Finset ℕ) : Finset ℕ := (leaves C).filter (fun p => 3 ∣ p+1)
  let weight (p : ℕ) : ℚ :=
    if p=3 then 1 else
    if p=7 then 1 else
    if p=11 then 9/8 else
    if p=43 then 33/32 else
    if p=23 then 96/91 else
    if p=137 then 92/91 else
    if p=31 then 256/243 else
    if p=61 then 248/243 else
    if p=47 then 36/35 else
    if p=127 then 96/95 else
    ((p:ℚ)+1)/(p-1)
  ∀ {C : Finset ℕ} {r q : ℕ} (b : Branch C r) (five : 5∉C) (seven : 7∉C) (sevteen : 17∉C) (hq : q∈chargedLeaves C),
    0≤weight q ∧ weight q≤9/8 ∧ (q≠11 → weight q≤96/91) ∧
          (q≠11 → q≠23 → (q+1).factorization 3=1 → weight q≤36/35) := by
  intro kids Branch leaves chargedLeaves weight C r q b five seven sevteen hq
  let potential (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
  have m := charged_subset C hq
  have pos := (zero_le_one.trans (gain_ge_one q)).trans (w_bounds b seven m).1
  refine ⟨pos,?_⟩
  by_cases h : q<100
  · have table : ∀ t : Fin 100, t.val.Prime → 3<t.val → t.val≠5 → t.val≠7 → t.val≠17 →
        3∣t.val+1 → (∀ j∈(t.val+1).primeFactors, j=2 ∨ j=3) →
        weight t.val≤9/8 ∧ (t.val≠11 → weight t.val≤96/91) ∧
        (t.val≠11 → t.val≠23 → (t.val+1).factorization 3=1 → weight t.val≤36/35) := by decide +kernel
    exact table ⟨q,h⟩ (b.2.1 _ m).1 (b.2.1 _ m).2 (by rintro rfl; exact five m)
      (by rintro rfl; exact seven m) (by rintro rfl; exact sevteen m) (mem_filter.mp hq).2 (leaf_factors (mem_filter.mp hq).1)
  · have hh := ((w_bounds b seven m).2.trans (potential_decreases (by decide : 2≤100) (by omega : 100≤q)))
    norm_num [potential] at hh
    exact ⟨by linarith,fun _ => by linarith,fun _ _ _ => by linarith⟩

/-- At charge three use the component omitting 5. At most two charged leaves give too small a product. With three leaves the direct child either is large or must equal 11, and sharpening its path weight excludes both. -/
lemma three_charge :
  let kids (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)
  let charge (S : Finset ℕ) (z : ℕ) : ℕ := ∑ p ∈ S, (p+1).factorization z
  let Branch (Q : Finset ℕ) (r : ℕ) : Prop :=
    r ∈ Q ∧ (∀ p ∈ Q, p.Prime ∧ 3 < p) ∧ Q.biUnion kids = Q.erase r ∧
    (∀ p ∈ Q, ∀ q ∈ Q, ∀ t ∈ kids p, t ∈ kids q → p=q) ∧
    (∀ p ∈ Q, ∀ t ∈ kids p, ¬t*t ∣ p+1)
  let gain (p : ℕ) : ℚ := 1 + 1/(p:ℚ)
  let abundance (C : Finset ℕ) : ℚ := ∏ p ∈ C, gain p
  let delta : ℚ := 1+1/2^33
  let close (z t : ℚ) : Prop := t ≤ z*delta ∧ z ≤ t*delta
  let exceptions : Finset ℕ := {23,47,191,383}
  ∀ {C : Finset ℕ} {r : ℕ} (b : Branch C r) (hr : 2^34+1 ≤ r) (res : r%8=3) (five : 5∉C) (seven : 7∉C) (sevteen : 17∉C) (avoid : ∀ t∈exceptions, ¬t ∣ r+1) (j : charge C 3=3) (cl : close (abundance C) (81/64)),
    False := by
  intro kids charge Branch gain abundance delta close exceptions C r b hr res five seven sevteen avoid j cl
  let leaves (C : Finset ℕ) : Finset ℕ := C.filter (fun p => kids p = ∅)
  let chargedLeaves (C : Finset ℕ) : Finset ℕ := (leaves C).filter (fun p => 3 ∣ p+1)
  let weight (p : ℕ) : ℚ :=
    if p=3 then 1 else
    if p=7 then 1 else
    if p=11 then 9/8 else
    if p=43 then 33/32 else
    if p=23 then 96/91 else
    if p=137 then 92/91 else
    if p=31 then 256/243 else
    if p=61 then 248/243 else
    if p=47 then 36/35 else
    if p=127 then 96/95 else
    ((p:ℚ)+1)/(p-1)
  let slack : ℚ := 1+1/2^33
  let mcap : ℚ := (256/243)*(96/95)*(2048/2047)
  let pinned (q i : ℕ) : ℚ := if i=q then min (weight i) (gain i*slack) else weight i
  have leaf := fun q (h : q∈chargedLeaves C) => leaf_bounds b five seven sevteen h
  have pair (S : Finset ℕ) (sub : S ⊆ chargedLeaves C) (sz : S.card≤2) :
      (∏ q∈S,weight q) ≤ (9/8)*(96/91) := product_pair (i:=11) (by norm_num) (by norm_num) sz
      (fun q h => ⟨(leaf q (sub h)).1,(leaf q (sub h)).2.1⟩) (fun q h => (leaf q (sub h)).2.2.1)
  have sizes := card_bound C
  by_cases sat : (chargedLeaves C).card=charge C 3
  · obtain ⟨q,hq,edge⟩ := saturated_child b (by norm_num at hr; omega) res sat
    let S := (chargedLeaves C).erase q
    have sub : S⊆chargedLeaves C := erase_subset q _
    have sz : S.card≤2 := by have := card_erase_add_one hq; dsimp [S]; dsimp only [chargedLeaves,leaves,kids,charge] at *; omega
    have bound := pinned_upper b seven hr edge
    rw [← mul_prod_erase _ _ hq] at bound
    have e : (∏ c∈S,pinned q c)=(∏ c∈S,weight c) := prod_congr rfl (fun _ h => if_neg (ne_of_mem_erase h))
    change abundance C ≤ (pinned q q*(∏ c∈S,pinned q c))*_ at bound
    rw [e] at bound
    have pw : pinned q q ≤ gain q*slack := by simpa [pinned] using (min_le_right (weight q) (gain q*slack))
    have pp : 0 ≤ ∏ c∈S,weight c := prod_nonneg fun c h => (leaf c (sub h)).1
    have common {f t : ℚ} (pos : 0≤f) (small : gain q≤f) (est : (∏ c∈S,weight c)≤t)
        (test : (f*slack*t*mcap)*slack<81/64) : False := by
      have z := mul_le_mul_of_nonneg_right small (show (0 : ℚ) ≤ slack by norm_num [slack])
      apply defeat cl (bound.trans (mul_le_mul (mul_le_mul (pw.trans z) est pp (mul_nonneg pos (by norm_num [slack])))
        (mcap_upper C) (by split_ifs <;> norm_num) (mul_nonneg (mul_nonneg pos (by norm_num [slack])) (pp.trans est))))
      exact test
    by_cases sm : q<1000
    · have eq := small_direct b five sm hq (unit_leaf_cost sat hq) avoid edge
      have excl (c : ℕ) (h : c∈S) : c≠11 := eq ▸ ne_of_mem_erase h
      have pair' : (∏ c∈S,weight c) ≤ (96/91)*(36/35) := product_pair (i:=23) (by norm_num) (by norm_num) sz
        (fun c h => ⟨(leaf c (sub h)).1,(leaf c (sub h)).2.2.1 (excl c h)⟩)
        (fun c h ne => (leaf c (sub h)).2.2.2 (excl c h) ne (unit_leaf_cost sat (sub h)))
      exact common (f:=12/11) (by norm_num) (by rw [eq]; norm_num [gain]) pair' (by norm_num [mcap,slack])
    · exact common (by norm_num) (gain_upper (by omega : 1000≤q)) (pair S sub sz) (by norm_num [mcap,slack])
  · have bound := plain_upper b seven
    exact defeat cl (bound.trans (mul_le_mul_of_nonneg_right (pair _ (fun _ h => h) (by dsimp only [chargedLeaves,leaves,kids,charge] at *; omega)) (by norm_num [mcap])))
      (by norm_num [mcap,slack])

/-- Exclude the entire two-root family a=3p for every prime p at least 41 by applying the component bounds to the three possible charge allocations. -/
lemma no_three_times_prime :
  let roots (a : ℕ) := (2^a+1).primeFactors.filter (3 < ·)
  let balance (a : ℕ) (Q : Finset ℕ) :=
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)
  let support (a : ℕ) := (fun s : Finset ℕ =>
    s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] (roots a)
  ∀ {p : ℕ} (pr : p.Prime) (big : 41 ≤ p) (bal : balance (3*p) (support (3*p))) (disj : Disjoint (support (3*p)) ({7,17,67,83,331,661} : Finset ℕ)) (two : (roots (3*p)).card=2),
    False := by
  intro roots balance support p pr big bal disj two
  let exceptions : Finset ℕ := {23,47,191,383}
  obtain ⟨u,v,_,_,ne,eq,eu,ev,seed,ru,rv,bu,bv⟩ :=
    triple_seed pr big (simple_of_balance bal) two
  obtain ⟨C,D,cd,all,cu,dv⟩ := split_at_two_roots (primes_in_support _) bal eq ne
  have banned (S : Finset ℕ) (sub : S ⊆ support (3*p)) : 7 ∉ S ∧ 17 ∉ S :=
    ⟨fun h => disjoint_left.mp disj (sub h) (by decide),fun h => disjoint_left.mp disj (sub h) (by decide)⟩
  have bc := banned C (by change C∪D = support (3*p) at all; rw [← all]; exact subset_union_left)
  have bd := banned D (by change C∪D = support (3*p) at all; rw [← all]; exact subset_union_right)
  have avoid := fun q (h : q∈exceptions) => no_exception_at_roots h (pr.odd_of_ne_two (by omega)) eu ev
  rcases select big cu dv cd all bal seed eu ev with (j|j) | ⟨j,cl⟩ | ⟨j,cl⟩ | ⟨j,cl,k,dl⟩
  · exact no_zero cu (by norm_num at bu; omega) ru j
  · exact no_zero dv (by norm_num at bv; omega) rv j
  · exact one_charge cu bu ru bc.1 (fun q h => (avoid q h).1) j cl
  · exact one_charge dv bv rv bd.1 (fun q h => (avoid q h).2) j cl
  · by_cases h : 5∈C
    · exact three_charge dv bv rv (fun m => disjoint_left.mp cd h m) bd.1 bd.2 (fun q t => (avoid q t).2) k dl
    · exact three_charge cu bu ru h bc.1 bc.2 (fun q t => (avoid q t).1) j cl

/- The three-adic budget and the Mersenne tail adapt the path estimate in PR 40666
by npnelson and the preceding Graham reduction of Dugongue and adammcarter. -/
namespace ElevenForced
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma path_bounds :
  let weight (p : ℕ) : ℚ :=
    if p=3 then 1 else
    if p=7 then 1 else
    if p=5 then 112/85 else
    if p=19 then 56/51 else
    if p=23 then 96/91 else
    if p=31 then 3072/2921 else
    if p=37 then 266/255 else
    if p=47 then 36/35 else
    if p=53 then 36/35 else
    if p=61 then 2976/2921 else
    if p=71 then 48/47 else
    if p=73 then 259/255 else
    if p=127 then 96/95 else
    if p=137 then 92/91 else
    if p=487 then 2928/2921 else
    ((p:ℚ)+1)/(p-1)
  ∀ {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (h7 : p ≠ 7),
    1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ ((p:ℚ)+1)/(p-1) := by
  intro weight p hp h3 h7
  have lower := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B hp.two_le
  by_cases small : p < 488
  · exact (by decide +kernel : ∀ x : Fin 488, x.val.Prime → x.val ≠ 3 → x.val ≠ 7 →
      1+1/(x.val:ℚ) ≤ weight x.val ∧ weight x.val ≤ ((x.val:ℚ)+1)/(x.val-1)) ⟨p,small⟩ hp h3 h7
  have eq : weight p = ((p:ℚ)+1)/(p-1) := by simp [weight, show ∀ t < 488, p ≠ t from fun t ht => by omega, *]
  rw [eq]
  exact ⟨lower, le_rfl⟩

private theorem standard_decreasing {p k : ℕ} (hk : 2 ≤ k) (hkp : k ≤ p) :
    ((p:ℚ)+1)/(p-1) ≤ ((k:ℚ)+1)/(k-1) := by
  have h₁ : (2:ℚ) ≤ k := by exact_mod_cast hk
  have h₂ : (k:ℚ) ≤ p := by exact_mod_cast hkp
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

lemma step_at :
  let forbidden : Finset ℕ := {7,11,17,67,83,331,661}
  let weight (p : ℕ) : ℚ :=
    if p=3 then 1 else
    if p=7 then 1 else
    if p=5 then 112/85 else
    if p=19 then 56/51 else
    if p=23 then 96/91 else
    if p=31 then 3072/2921 else
    if p=37 then 266/255 else
    if p=47 then 36/35 else
    if p=53 then 36/35 else
    if p=61 then 2976/2921 else
    if p=71 then 48/47 else
    if p=73 then 259/255 else
    if p=127 then 96/95 else
    if p=137 then 92/91 else
    if p=487 then 2928/2921 else
    ((p:ℚ)+1)/(p-1)
  ∀ {p c T J : ℕ} (hpp : p.Prime) (hf : p ∉ forbidden) (h3 : p ≠ 3) (h7 : p ≠ 7) (hd : c ∣ p+1) (ht : 2 ≤ T) (hc : 0 < c) (hj : T < c*J) (tail : (1+1/(c:ℚ))*(((T:ℚ)+1)/(T-1)) ≤ weight c) (test : ∀ j : Fin J, (c*j.val-1).Prime → c*j.val-1 ∉ forbidden →
      (1+1/(c:ℚ))*weight (c*j.val-1) ≤ weight c),
    (1+1/(c:ℚ))*weight p ≤ weight c := by
  intro forbidden weight p c T J hpp hf h3 h7 hd ht hc hj tail test
  by_cases large : T ≤ p
  · exact (mul_le_mul_of_nonneg_left ((path_bounds hpp h3 h7).2.trans
      (standard_decreasing ht large)) (by positivity)).trans tail
  obtain ⟨j,eq⟩ := hd
  have jlt : j < J := by
    by_contra! h
    have := Nat.mul_le_mul_left c h
    omega
  have ep : p = c*j-1 := by omega
  rw [ep] at hpp hf ⊢
  exact test ⟨j,jlt⟩ hpp hf

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma step :
  let forbidden : Finset ℕ := {7,11,17,67,83,331,661}
  let weight (p : ℕ) : ℚ :=
    if p=3 then 1 else
    if p=7 then 1 else
    if p=5 then 112/85 else
    if p=19 then 56/51 else
    if p=23 then 96/91 else
    if p=31 then 3072/2921 else
    if p=37 then 266/255 else
    if p=47 then 36/35 else
    if p=53 then 36/35 else
    if p=61 then 2976/2921 else
    if p=71 then 48/47 else
    if p=73 then 259/255 else
    if p=127 then 96/95 else
    if p=137 then 92/91 else
    if p=487 then 2928/2921 else
    ((p:ℚ)+1)/(p-1)
  ∀ {p c : ℕ} (hp : p.Prime) (hf : p ∉ forbidden) (h3p : p ≠ 3) (h7p : p ≠ 7) (h3c : c ≠ 3) (h7c : c ≠ 7) (hd : c ∣ p+1) (changed : weight c ≠ ((c:ℚ)+1)/(c-1)),
    (1+1/(c:ℚ))*weight p ≤ weight c := by
  intro forbidden weight p c hp hf h3p h7p h3c h7c hd changed
  by_cases h5 : c=5
  · subst c
    exact step_at (T:=22) (J:=5) hp hf h3p h7p hd (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)
  by_cases h19 : c=19
  · subst c
    exact step_at (T:=48) (J:=3) hp hf h3p h7p hd (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)
  by_cases h23 : c=23
  · subst c
    exact step_at (T:=183) (J:=8) hp hf h3p h7p hd (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)
  by_cases h31 : c=31
  · subst c
    exact step_at (T:=108) (J:=4) hp hf h3p h7p hd (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)
  by_cases h37 : c=37
  · subst c
    exact step_at (T:=129) (J:=4) hp hf h3p h7p hd (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)
  by_cases h47 : c=47
  · subst c
    exact step_at (T:=281) (J:=6) hp hf h3p h7p hd (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)
  by_cases h53 : c=53
  · subst c
    exact step_at (T:=211) (J:=4) hp hf h3p h7p hd (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)
  by_cases h61 : c=61
  · subst c
    exact step_at (T:=836) (J:=14) hp hf h3p h7p hd (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)
  by_cases h71 : c=71
  · subst c
    exact step_at (T:=283) (J:=4) hp hf h3p h7p hd (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)
  by_cases h73 : c=73
  · subst c
    exact step_at (T:=1021) (J:=14) hp hf h3p h7p hd (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)
  by_cases h127 : c=127
  · subst c
    exact step_at (T:=761) (J:=6) hp hf h3p h7p hd (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)
  by_cases h137 : c=137
  · subst c
    exact step_at (T:=547) (J:=4) hp hf h3p h7p hd (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)
  by_cases h487 : c=487
  · subst c
    exact step_at (T:=5843) (J:=12) hp hf h3p h7p hd (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)
  exact (changed (by simp [weight,h3c,h7c,h5,h19,h23,h31,h37,h47,h53,h61,h71,h73,h127,h137,h487])).elim

lemma small_leaves :
  let forbidden : Finset ℕ := {7,11,17,67,83,331,661}
  let leafCandidates : Finset ℕ := {5,23,47,53,71,107,191}
  ∀ {q : ℕ} (h : q ≤ 214) (hp : q.Prime) (h2 : q ≠ 2) (h17 : q ∉ forbidden) (hd : 3 ∣ q+1) (hfac : ∀ r ∈ (q+1).primeFactors, r=2 ∨ r=3),
    q ∈ leafCandidates := by
  intro forbidden leafCandidates q h hp h2 h17 hd hfac
  have test : ∀ q : Fin 215, q.val.Prime → q.val ≠ 2 → q.val ∉ forbidden → 3 ∣ q.val+1 →
      (∀ r ∈ (q.val+1).primeFactors, r=2 ∨ r=3) → q.val ∈ leafCandidates := by decide +kernel
  exact test ⟨q,by omega⟩ hp h2 h17 hd hfac

lemma cost_eq :
  let leafCandidates : Finset ℕ := {5,23,47,53,71,107,191}
  let leafCost : ℕ → ℕ := fun
    | 53 | 107 => 3
    | 71 => 2
    | _ => 1
  ∀ {q : ℕ} (h : q ∈ leafCandidates),
    leafCost q = (q+1).factorization 3 := by
  intro leafCandidates leafCost q h
  have test : ∀ i ∈ leafCandidates, leafCost i = (i+1).factorization 3 := by decide +kernel
  exact test q h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma small_product :
  let leafCandidates : Finset ℕ := {5,23,47,53,71,107,191}
  let leafWeight : ℕ → ℚ := fun
    | 5 => 112/85
    | 23 => 96/91
    | 47 => 36/35
    | 53 => 36/35
    | 71 => 48/47
    | 107 => 54/53
    | 191 => 96/95
    | _ => 1
  let leafCost : ℕ → ℕ := fun
    | 53 | 107 => 3
    | 71 => 2
    | _ => 1
  ∀ {S : Finset ℕ} (hS : S ⊆ leafCandidates) (hc : ∑ q ∈ S, leafCost q ≤ 8),
    (∏ q ∈ S, leafWeight q) * (5047/5000 : ℚ)^(8 - ∑ q ∈ S, leafCost q)
          ≤ 14487544479744/9636376953125 := by
  intro leafCandidates leafWeight leafCost S hS hc
  have test : ∀ P ∈ leafCandidates.powerset, (∑ q ∈ P, leafCost q ≤ 8) →
      (∏ q ∈ P, leafWeight q) * (5047/5000 : ℚ)^(8 - ∑ q ∈ P, leafCost q)
        ≤ 14487544479744/9636376953125 := by decide +kernel
  exact test S (Finset.mem_powerset.mpr hS) hc

lemma leaf_bound :
  let leafCandidates : Finset ℕ := {5,23,47,53,71,107,191}
  let leafWeight : ℕ → ℚ := fun
    | 5 => 112/85
    | 23 => 96/91
    | 47 => 36/35
    | 53 => 36/35
    | 71 => 48/47
    | 107 => 54/53
    | 191 => 96/95
    | _ => 1
  ∀ {T : Finset ℕ} {w : ℕ → ℚ} (hnonneg : ∀ q ∈ T, 0 ≤ w q) (hsmall : ∀ q ∈ T, q ≤ 214 → q ∈ leafCandidates) (hcap : ∀ q ∈ T, q ∈ leafCandidates → w q ≤ leafWeight q) (hlarge : ∀ q ∈ T, 214 < q → w q ≤ 5047/5000) (hd : ∀ q ∈ T, 3 ∣ q+1) (hcost : ∑ q ∈ T, (q+1).factorization 3 ≤ 8),
    ∏ q ∈ T, w q ≤ 14487544479744/9636376953125 := by
  intro leafCandidates leafWeight T w hnonneg hsmall hcap hlarge hd hcost
  let leafCost : ℕ → ℕ := fun
    | 53 | 107 => 3
    | 71 => 2
    | _ => 1
  let S := T.filter (· ≤ 214)
  let R := T \ S
  have sub : S ⊆ T := Finset.filter_subset _ _
  have small : S ⊆ leafCandidates := fun q h =>
    hsmall q (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2
  have rest {q} (h : q ∈ R) : q ∈ T ∧ 214 < q := by
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp h
    exact ⟨ht, lt_of_not_ge fun hle => hn (Finset.mem_filter.mpr ⟨ht,hle⟩)⟩
  have sumeq : ∑ q ∈ S, leafCost q = ∑ q ∈ S, (q+1).factorization 3 :=
    Finset.sum_congr rfl fun i hi => cost_eq (small hi)
  have rc : R.card ≤ ∑ q ∈ R, (q+1).factorization 3 := by
    simpa using Finset.sum_le_sum (s := R) (f := fun _ => 1) (g := fun q => (q+1).factorization 3)
      (fun q h => Nat.prime_three.factorization_pos_of_dvd (by omega) (hd q (rest h).1))
  have sumsplit := Finset.sum_sdiff (f := fun q => (q+1).factorization 3) sub
  change (∑ q ∈ R, _) + _ = _ at sumsplit
  have sumcost : R.card + (∑ q ∈ S, leafCost q) ≤ 8 := by omega
  have lhs : (∏ q ∈ R, w q) ≤ (5047/5000 : ℚ)^R.card := by
    simpa only [Finset.prod_const] using Finset.prod_le_prod (s := R) (f := w) (g := fun _ => 5047/5000)
      (fun q h => hnonneg _ (rest h).1) (fun q h => hlarge _ (rest h).1 (rest h).2)
  have rhs : (∏ q ∈ S, w q) ≤ ∏ q ∈ S, leafWeight q :=
    Finset.prod_le_prod (fun q h => hnonneg _ (sub h)) (fun q h => hcap _ (sub h) (small h))
  have large := (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 5047/5000)
    (show R.card ≤ 8 - ∑ q ∈ S, leafCost q by omega))
  rw [← Finset.prod_sdiff (f := w) sub, mul_comm]
  exact (mul_le_mul rhs (lhs.trans large) (Finset.prod_nonneg fun q h => hnonneg _ (rest h).1)
    ((Finset.prod_nonneg fun q h => hnonneg _ (sub h)).trans rhs)).trans (small_product small (show (∑ q ∈ S, leafCost q) ≤ 8 by omega))

theorem stripped_three_budget {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 3)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p) :
    ∑ q ∈ Q,(q+1).factorization 3 ≤ 8 := by
  have dn : (∏ p ∈ Q, (p+1)) ∣ 2^(a+1)*6561*∏ p ∈ Q,p := E ▸ dvd_mul_left _ _
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd : ∀ p ∈ Q, p+1 ≠ 0 := fun p _ => by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2 ((Nat.prime_dvd_prime_iff_eq
      (show Nat.Prime 3 by decide) (hQ q hq).1).mp h).symm)
  have htwo : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h))
  have hkernel : Nat.factorization 6561 3 = 8 := by decide +kernel
  rw [Nat.factorization_prod_apply hd,Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply hnq, htwo, hkernel] at v
  have hz : ∑ q ∈ Q, q.factorization 3 = 0 := sum_eq_zero hq0
  simpa [hz] using v

theorem stripped_weight_contradiction {a : ℕ} {Q : Finset ℕ} (ha : 10 ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 17)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p)
    (w : ℕ → ℚ)
    (hb : ∀ p ∈ Q, 1 + 1/(p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ)+1)/((p : ℚ)-1))
    (hstep : ∀ p ∈ Q, ∀ c ∈ Q, c ∣ p+1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({3} : Finset ℕ) → r ∣ p+1 → c ≤ r) →
      w c ≠ ((c : ℚ)+1)/((c : ℚ)-1) → (1+1/(c : ℚ))*w p ≤ w c)
    (s3 : w 3 = 1) (s7 : w 7 = 1) (s31 : w 31 = 3072/2921) (s127 : w 127 = 96/95)
    (bound : ∀ T ⊆ Q, (∀ q ∈ T, q.Prime ∧ q ≠ 2 ∧ q ≠ 17 ∧ 3 ∣ q+1 ∧
      ∀ r ∈ (q+1).primeFactors, r = 2 ∨ r = 3) → (∑ q ∈ T,(q+1).factorization 3) ≤ 8 →
      ∏ q ∈ T,w q ≤ (14487544479744/9636376953125 : ℚ)) : False := by
  classical
  have bk := prime_dvd_prime_pow (e:=8) (show Nat.Prime 3 by decide)
  change ∀ c, c.Prime → c ∣ 6561 → c ∈ ({3} : Finset ℕ) at bk
  obtain ⟨L,hL,leaf,main⟩ := master_gen (fun p hp => ⟨(hQ p hp).1,(hQ p hp).2.1⟩)
    bk (by decide) E w hb hstep
  let T := L.filter (fun q => 3 ∣ q+1)
  let M := L.filter (fun q => ¬3 ∣ q+1)
  have hm (q : ℕ) (hq : q ∈ M) : ∃ i, q+1=2^i := by
    obtain ⟨hql,hnd⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hcp hc2 hc
    exact hnd ((mem_singleton.mp (leaf q hql c hcp hc2 hc)) ▸ hc)
  have mB := mersenne_bound w M (fun q h => (hQ q (hL (mem_filter.mp h).1)).1) hm
    (fun q h => by
      have hq := hL (mem_filter.mp h).1
      have pos : (0:ℚ) ≤ 1 / (q:ℚ) := by positivity
      exact ⟨lt_of_lt_of_le (by linarith) (hb q hq).1, (hb q hq).2⟩)
    (by norm_num [s3,s7,s31,s127])
  have sub : T ⊆ Q := (filter_subset _ _).trans hL
  have tb := stripped_three_budget (fun q h => ⟨(hQ q h).1,(hQ q h).2.2.1⟩) E
  have sm : ∑ q ∈ T, (q+1).factorization 3 ≤ 8 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans tb
  have tB := bound T sub (fun q h => by
    have p := hQ q (sub h)
    exact ⟨p.1,p.2.1,p.2.2.2.2,(mem_filter.mp h).2,
      fun t ht => or_iff_not_imp_left.mpr (fun ht2 => mem_singleton.mp
        (leaf q (mem_filter.mp h).1 t (Nat.prime_of_mem_primeFactors ht) ht2
          (Nat.dvd_of_mem_primeFactors ht)))⟩) sm
  have eq : (∏ q ∈ T, w q)*(∏ q ∈ M, w q) = ∏ q ∈ L, w q :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [← eq] at main
  have mpos : 0 ≤ ∏ q ∈ M, w q := prod_nonneg (fun q h =>
    (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans (hb q (hL (mem_filter.mp h).1)).1)
  have tpos : 0 ≤ ∏ q ∈ T, w q := prod_nonneg (fun q h =>
    (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans (hb q (sub h)).1)
  have powlb : (2:ℚ)^10 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1+1/(2:ℚ)^a ≤ 1025/1024 := by
    norm_num at powlb
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  have upper := calc
    (1+1/(2:ℚ)^a)*(8192/6561)*((∏ q ∈ T, w q)*(∏ q ∈ M, w q)) ≤
        (1025/1024)*(8192/6561)*((14487544479744/9636376953125)*
          ((w 3*w 7*w 31*w 127)*(2048/2047))) := by gcongr
    _ < 2 := by norm_num [s3,s7,s31,s127]
  exact (not_lt_of_ge main) upper

set_option maxRecDepth 8192 in
lemma force_eleven :
  ∀ {a : ℕ} {Q : Finset ℕ} (ha : 10 ≤ a) (primeQ : ∀ q ∈ Q, q.Prime ∧ 3 < q) (dis : Disjoint Q {7,17,67,83,331,661}) (E : (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)),
    11 ∈ Q := by
  intro a Q ha primeQ dis E
  let forbidden : Finset ℕ := {7,11,17,67,83,331,661}
  let weight (p : ℕ) : ℚ :=
    if p=3 then 1 else
    if p=7 then 1 else
    if p=5 then 112/85 else
    if p=19 then 56/51 else
    if p=23 then 96/91 else
    if p=31 then 3072/2921 else
    if p=37 then 266/255 else
    if p=47 then 36/35 else
    if p=53 then 36/35 else
    if p=61 then 2976/2921 else
    if p=71 then 48/47 else
    if p=73 then 259/255 else
    if p=127 then 96/95 else
    if p=137 then 92/91 else
    if p=487 then 2928/2921 else
    ((p:ℚ)+1)/(p-1)
  let leafCandidates : Finset ℕ := {5,23,47,53,71,107,191}
  let leafWeight : ℕ → ℚ := fun
    | 5 => 112/85
    | 23 => 96/91
    | 47 => 36/35
    | 53 => 36/35
    | 71 => 48/47
    | 107 => 54/53
    | 191 => 96/95
    | _ => 1
  by_contra no
  have permit (q : ℕ) (hq : q ∈ Q) : q ∉ forbidden := by
    intro h
    have d := Finset.disjoint_left.mp dis hq
    simp only [forbidden,Finset.mem_insert,Finset.mem_singleton] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at d
    rcases h with h | h | h | h | h | h | h <;> subst q <;> tauto
  have hp (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 17 := by
    obtain ⟨pr,h3⟩ := primeQ q hq
    have h := permit q hq
    simp only [forbidden,Finset.mem_insert,Finset.mem_singleton,not_or] at h
    exact ⟨pr,by omega,by omega,h.1,h.2.2.1⟩
  refine stripped_weight_contradiction ha hp E weight
    (fun q h => path_bounds (hp q h).1 (hp q h).2.2.1 (hp q h).2.2.2.1) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  · intro p h c hc hd _ changeW
    exact step (hp p h).1 (permit p h) (hp p h).2.2.1 (hp p h).2.2.2.1
      (hp c hc).2.2.1 (hp c hc).2.2.2.1 hd changeW
  · intro T sub factsT costs
    apply leaf_bound _ _ _ _ _ costs
    · intro q h
      exact (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans
        (path_bounds (hp q (sub h)).1 (hp q (sub h)).2.2.1 (hp q (sub h)).2.2.2.1).1
    · intro q h lo
      obtain ⟨pr,n2,_,dv,fac⟩ := factsT q h
      exact small_leaves lo pr n2 (permit q (sub h)) dv fac
    · have w : ∀ q ∈ leafCandidates, weight q = leafWeight q := by decide +kernel
      exact fun q _ h => (w q h).le
    · intro q h large
      have cap := (path_bounds (hp q (sub h)).1 (hp q (sub h)).2.2.1 (hp q (sub h)).2.2.2.1).2
      have lo : (215:ℚ) ≤ q := by exact_mod_cast (show 215 ≤ q by omega)
      exact cap.trans ((div_le_iff₀ (by linarith)).2 (by linarith))
    · exact fun q h => (factsT q h).2.2.2.1

end ElevenForced

/-- At most two seed primes, with the exponent restricted to a prime or its square. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, 262 ≤ a → Odd a →
    let roots := (2^a+1).primeFactors.filter (3 < ·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] roots
    Disjoint Q {7,17,67,83,331,661} → 11 ∈ Q →
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    padicValNat 3 a + (a.primeFactorsList.filter (fun p => p%3=2)).length ≤ 7 →
    roots.card ≤ 2 → (a.Prime ∨ ∃ p, p.Prime ∧ a=p^2) → a ≤ A

/-- At least three seed primes, subject to the multiplicity bound. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, 262 ≤ a → Odd a →
    let roots := (2^a+1).primeFactors.filter (3 < ·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] roots
    Disjoint Q {7,17,67,83,331,661} → 11 ∈ Q →
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    padicValNat 3 a + (a.primeFactorsList.filter (fun p => p%3=2)).length ≤ 7 →
    3 ≤ roots.card → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨A,small⟩ ⟨B,large⟩
  refine ⟨max A B,?_⟩
  intro n perf unique e11 odd big sieve _
  let a := padicValNat 2 n
  let R := (2^a+1).primeFactors.filter (3 < ·)
  have ho : Odd a := Nat.odd_iff.mpr odd
  obtain ⟨primes,dis,bal⟩ := unitary_support perf unique e11
  have eleven := ElevenForced.force_eleven (a:=a) (by change 262 ≤ a at big; omega) primes dis bal
  have budget := odd_multiplicity_budget (a:=a) ho bal
  by_cases few : R.card ≤ 2
  · apply le_trans _ (le_max_left _ _)
    apply small a big ho dis eleven bal sieve budget few
    rcases two_roots_odd_shape (a:=a) (by dsimp [a]; omega) ho few bal with prime | square | ⟨p,pr,hp⟩
    · exact Or.inl prime
    · exact Or.inr square
    · have minp : 41 ≤ p := by change 262 ≤ a at big; omega
      have po := pr.odd_of_ne_two (by omega)
      have n3 : 3*p=p*3 := Nat.mul_comm _ _
      have s := simple_of_balance (a:=a) bal
      have ss := hp ▸ s
      rw [n3] at ss
      have u := roots_pos (by omega : 2≤p) (by omega) (inherit_simple ss (old_seed (by decide : Odd 3)))
      have v := new_root (d:=p) (r:=3) pr.pos (by decide) (by decide) (Or.inl (by omega)) ss
      have upper : ((2^(p*3)+1).primeFactors.filter (3 < ·)).card ≤ 2 := by
        simpa only [R,hp,n3] using few
      have count : ((2^(3*p)+1).primeFactors.filter (3 < ·)).card=2 := by rw [n3]; dsimp only [] at *; omega
      exact (no_three_times_prime pr minp (hp ▸ bal) (hp ▸ dis) count).elim
  · exact (large a big ho dis eleven bal sieve budget (by change 3 ≤ R.card; omega)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3
