import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H2_R1

/-!
# Finite successor tests at two-prime divisors of the exponent

For an odd divisor n of e, the seed 1+5^n divides 1+5^e. Restrict the
ambient prime set to primes at most the smaller seed. Every odd prime
other than five entering the smaller product remains in this set and
occurs at most once. This gives a finite necessary test at n involving
only the seed, prime successors and coprimality.

H1 asks for a bound on the larger prime of a pair passing this test
at n=q*r. H2 asks for one failed test along n=q^k*r for each fixed
ordered pair with q>853. These local obstruction statements suffice
to bound e and hence h. They are open. The four explicit obstructions below
apply to every odd multiple of their indices.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H2_R1_H1_R1

open Finset

/-- Uniform support bound from tests at squarefree semiprime indices. -/
def H1 : Prop :=
  let fits := fun n : ℕ =>
    (∀ d, d ∣ n → Nat.Coprime n (1 + 5^d)) ∧
    ∃ U : Finset ℕ,
      (∀ p ∈ U, p ≤ 1 + 5^n ∧ p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ (p = 3 ∨ p % 3 = 1)) ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 →
        let w := (1 + 5^n) * (∏ p ∈ U, (p+1))
        q ∣ w → q ∈ U ∧ ¬ q^2 ∣ w
  ∃ B : ℕ, ∀ q r : ℕ, q.Prime → r.Prime → 853 ≤ q → q < r →
    q % 6 = 1 → r % 6 = 1 → fits (q*r) → r ≤ B

/-- For fixed distinct prime indices, one rung obstructs every later
rung. The original branch already excludes the fifth power of 853. -/
def H2 : Prop :=
  let fits := fun n : ℕ =>
    (∀ d, d ∣ n → Nat.Coprime n (1 + 5^d)) ∧
    ∃ U : Finset ℕ,
      (∀ p ∈ U, p ≤ 1 + 5^n ∧ p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ (p = 3 ∨ p % 3 = 1)) ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 →
        let w := (1 + 5^n) * (∏ p ∈ U, (p+1))
        q ∣ w → q ∈ U ∧ ¬ q^2 ∣ w
  ∀ q r : ℕ, q.Prime ∧ r.Prime ∧ 853 < q ∧ 853 ≤ r ∧
    q % 6 = 1 ∧ r % 6 = 1 ∧ q ≠ r →
    ∃ k : ℕ, 0 < k ∧ ¬ fits (q^k*r)

/-- Odd exponent divisibility makes the corresponding plus-seeds divide. -/
theorem seed_dvd {n e : ℕ} (odd : Odd e) (div : n ∣ e) : 1 + 5^n ∣ 1 + 5^e := by
  obtain ⟨k,rfl⟩ := div
  have hk := (Nat.odd_mul.mp odd).2
  simpa only [one_pow, ← pow_mul] using hk.nat_add_dvd_pow_add_pow 1 (5^n)

/-- In the exact balance the exponent of any ordinary prime is at most one. -/
theorem ordinary_squarefree {q j v : ℕ} {T : Finset ℕ} (member : q ∈ T)
    (prime : ∀ p ∈ T, p.Prime) (n2 : q ≠ 2) (n5 : q ≠ 5) :
    ¬ q^2 ∣ 2^j * 5^v * (∏ p ∈ T, p) := by
  have qp := prime q member
  have c2 := ((Nat.coprime_primes qp Nat.prime_two).mpr n2).pow_right j
  have c5 := ((Nat.coprime_primes qp Nat.prime_five).mpr n5).pow_right v
  have rest : q.Coprime (∏ p ∈ T.erase q, p) :=
    Nat.coprime_prod_right_iff.mpr fun p hp =>
      (Nat.coprime_primes qp (prime p (mem_of_mem_erase hp))).mpr (Ne.symm (mem_erase.mp hp).1)
  intro sq
  rw [← mul_prod_erase T (fun p : ℕ => p) member] at sq
  have rewritten : q*q ∣ q * ((2^j * 5^v) * (∏ p ∈ T.erase q, p)) := by
    simpa only [pow_two, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using sq
  have dvd := Nat.dvd_of_mul_dvd_mul_left qp.pos rewritten
  exact qp.coprime_iff_not_dvd.mp ((c2.mul_right c5).mul_right rest) dvd

/-- Restriction to any odd divisor gives a bounded witness. Extra primes
of the ambient set above the smaller seed can be discarded. -/
theorem restrict_index {e n : ℕ} {T : Finset ℕ} (odd : Odd e) (div : n ∣ e)
    (cop : ∀ d, d ∣ e → Nat.Coprime e (1+5^d))
    (prime : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ (p=3 ∨ p%3=1))
    (closed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 →
      q ∣ (1+5^e) * (∏ p ∈ T, (p+1)) →
      q ∈ T ∧ ¬ q^2 ∣ (1+5^e) * (∏ p ∈ T, (p+1))) :
    (∀ d, d ∣ n → Nat.Coprime n (1 + 5^d)) ∧
    ∃ U : Finset ℕ,
      (∀ p ∈ U, p ≤ 1 + 5^n ∧ p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ (p = 3 ∨ p % 3 = 1)) ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 →
        let w := (1 + 5^n) * (∏ p ∈ U, (p+1))
        q ∣ w → q ∈ U ∧ ¬ q^2 ∣ w := by
  let U := T.filter fun p => p ≤ 1+5^n
  have sub : U ⊆ T := filter_subset _ _
  have big := mul_dvd_mul (seed_dvd odd div)
    (prod_dvd_prod_of_subset U T (fun p => p+1) sub)
  refine ⟨fun d hd => Nat.Coprime.of_dvd_left div (cop d (hd.trans div)), U, ?_, ?_⟩
  · intro p hp
    exact ⟨(mem_filter.mp hp).2, prime p (sub hp)⟩
  · intro q qp q2 q5
    dsimp only
    intro hq
    have ⟨qt,free⟩ := closed q qp q2 q5 (hq.trans big)
    refine ⟨mem_filter.mpr ⟨qt, ?_⟩, fun sq => free (sq.trans big)⟩
    rcases qp.dvd_mul.mp hq with root | fromSucc
    · exact Nat.le_of_dvd (by positivity) root
    obtain ⟨p,hp,factor⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp fromSucc
    have lim := (mem_filter.mp hp).2
    have spec := prime p (sub hp)
    have op := spec.1.odd_of_ne_two spec.2.1
    have os := (by decide : Odd (5:ℕ)).pow (n:=n)
    obtain ⟨i,hi⟩ := op
    obtain ⟨l,hl⟩ := os
    have small := Nat.le_of_dvd (Nat.succ_pos p) factor
    omega

/-- The finite test itself passes to divisors of odd indices. Thus a
failed test at a rung also excludes every odd multiple of that rung. -/
theorem hereditary {n e : ℕ} (odd : Odd e) (div : n ∣ e) :
  let fits := fun n : ℕ =>
    (∀ d, d ∣ n → Nat.Coprime n (1 + 5^d)) ∧
    ∃ U : Finset ℕ,
      (∀ p ∈ U, p ≤ 1 + 5^n ∧ p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ (p = 3 ∨ p % 3 = 1)) ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 →
        let w := (1 + 5^n) * (∏ p ∈ U, (p+1))
        q ∣ w → q ∈ U ∧ ¬ q^2 ∣ w
  fits e → fits n := by
  dsimp only
  rintro ⟨cop, T, prime, closed⟩
  exact restrict_index odd div cop (fun p hp => (prime p hp).2) closed

/-- A forbidden prime divisor of a single odd seed excludes every
odd multiple of its exponent from any locally closed witness. -/
theorem forbidden_seed {d n z : ℕ} (odd : Odd n) (div : d ∣ n)
    (zp : z.Prime) (z2 : z≠2) (z5 : z≠5) (res : ¬(z=3 ∨ z%3=1))
    (seed : z ∣ 1+5^d) (U : Finset ℕ) (allowed : ∀ p ∈ U, p=3 ∨ p%3=1)
    (closed : ∀ q : ℕ, q.Prime → q≠2 → q≠5 →
      q ∣ (1+5^n)*(∏ p ∈ U, (p+1)) → q∈U) : False :=
  res (allowed z (closed z zp z2 z5 (dvd_mul_of_dvd_left (seed.trans (seed_dvd odd div)) _)))

/-- Concrete hereditary obstructions at two eligible prime indices. -/
theorem two_forbidden_indices {n : ℕ} (odd : Odd n) (U : Finset ℕ)
    (allowed : ∀ p ∈ U, p=3 ∨ p%3=1)
    (closed : ∀ q : ℕ, q.Prime → q≠2 → q≠5 →
      q ∣ (1+5^n)*(∏ p ∈ U, (p+1)) → q∈U) : ¬859∣n ∧ ¬997∣n := by
  constructor
  · intro h
    exact forbidden_seed (z:=647687) odd h (by norm_num1) (by decide) (by decide)
      (by decide) (by decide +kernel) U allowed closed
  · intro h
    exact forbidden_seed (z:=45863) odd h (by norm_num1) (by decide) (by decide)
      (by decide) (by decide +kernel) U allowed closed

/-- An allowable seed prime can force a forbidden successor one level later. -/
theorem forbidden_successor {d n p z : ℕ} (odd : Odd n) (div : d ∣ n)
    (pp : p.Prime) (p2 : p≠2) (p5 : p≠5) (seed : p ∣ 1+5^d)
    (zp : z.Prime) (z2 : z≠2) (z5 : z≠5) (res : ¬(z=3 ∨ z%3=1)) (edge : z ∣ p+1)
    (U : Finset ℕ) (allowed : ∀ x ∈ U, x=3 ∨ x%3=1)
    (closed : ∀ q : ℕ, q.Prime → q≠2 → q≠5 →
      q ∣ (1+5^n)*(∏ x ∈ U, (x+1)) → q∈U) : False := by
  have pU := closed p pp p2 p5 (dvd_mul_of_dvd_left (seed.trans (seed_dvd odd div)) _)
  have qdiv := edge.trans (dvd_prod_of_mem (fun x : ℕ => x+1) pU)
  exact res (allowed z (closed z zp z2 z5 (dvd_mul_of_dvd_right qdiv _)))

/-- The successor chains at 1087 and 1123 end at 47 and 311. -/
theorem two_successor_indices {n : ℕ} (odd : Odd n) (U : Finset ℕ)
    (allowed : ∀ p ∈ U, p=3 ∨ p%3=1)
    (closed : ∀ q : ℕ, q.Prime → q≠2 → q≠5 →
      q ∣ (1+5^n)*(∏ p ∈ U, (p+1)) → q∈U) : ¬1087∣n ∧ ¬1123∣n := by
  constructor
  · intro h
    exact forbidden_successor (p:=84787) (z:=47) odd h (by norm_num1) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) U allowed closed
  · intro h
    exact forbidden_successor (p:=40429) (z:=311) odd h (by norm_num1) (by decide) (by decide)
      (by decide +kernel) (by norm_num1) (by decide) (by decide) (by decide) (by decide) U allowed closed

/-- Pass from individual prime-pair obstructions to finitely many
rungs, once the support bound has been applied. -/
private theorem finite_rungs {P : ℕ → ℕ → Prop} {F : ℕ → ℕ → ℕ → Prop}
    (one : ∀ q r, P q r → ∃ k : ℕ, F q r k) (B : ℕ) :
    ∃ K ≥ 5, ∀ q ≤ B, ∀ r ≤ B, P q r → ∃ k ≤ K, F q r k := by
  classical
  let w (q r : ℕ) := if h : P q r then (one q r h).choose else 0
  let I := range (B+1)
  refine ⟨max 5 (I.sup fun q => I.sup (w q)), le_max_left _ _, ?_⟩
  intro q hq r hr pair
  refine ⟨w q r, ?_, ?_⟩
  · exact ((le_sup (s:=I) (f:=w q) (b:=r) (mem_range.mpr (by omega))).trans
      (le_sup (s:=I) (f:=fun p => I.sup (w p)) (b:=q) (mem_range.mpr (by omega)))).trans
      (le_max_right _ _)
  · simpa only [w, dif_pos pair] using (one q r pair).choose_spec

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H2_R1.H1 := by
  intro pairs powers
  let fits := fun n : ℕ =>
    (∀ d, d ∣ n → Nat.Coprime n (1 + 5^d)) ∧
    ∃ U : Finset ℕ,
      (∀ p ∈ U, p ≤ 1 + 5^n ∧ p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ (p = 3 ∨ p % 3 = 1)) ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 →
        let w := (1 + 5^n) * (∏ p ∈ U, (p+1))
        q ∣ w → q ∈ U ∧ ¬ q^2 ∣ w
  change ∃ B : ℕ, ∀ q r : ℕ, q.Prime → r.Prime → 853 ≤ q → q < r →
    q % 6 = 1 → r % 6 = 1 → fits (q*r) → r ≤ B at pairs
  obtain ⟨B,pairBound⟩ := pairs
  let pair := fun q r : ℕ => q.Prime ∧ r.Prime ∧ 853 < q ∧ 853 ≤ r ∧
    q % 6=1 ∧ r % 6=1 ∧ q≠r
  change ∀ q r, pair q r → ∃ k : ℕ, 0 < k ∧ ¬ fits (q^k*r) at powers
  obtain ⟨K,K5,rungs⟩ := finite_rungs (P:=pair)
    (F:=fun q r k => 0<k ∧ ¬ fits (q^k*r)) powers B
  refine ⟨((B+1)^K)^(B+1), ?_⟩
  intro e j v h T mixed big odd fifth indices cop closure residues sum bal _ _ _ _ _
  have nz : e ≠ 0 := by omega
  have traits p (hp : p ∈ T) :=
    And.intro ((closure p).mp hp).1 (And.intro ((closure p).mp hp).2.1
      (And.intro ((closure p).mp hp).2.2.1 (residues p hp)))
  have localTest n (hn : n ∣ e) : fits n := by
    apply restrict_index odd hn cop traits
    intro q qp q2 q5 dvd
    have mem := (closure q).mpr ⟨qp,q2,q5,dvd⟩
    refine ⟨mem,?_⟩
    rw [bal]
    exact ordinary_squarefree mem (fun p hp => (traits p hp).1) q2 q5
  have support (q) (hq : q∈e.primeFactors) : q ≤ B := by
    obtain ⟨r,hr,rq⟩ := exists_mem_ne mixed q
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
    obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hr
    obtain ⟨ql,q6⟩ := indices q qp qd
    obtain ⟨rl,r6⟩ := indices r rp rd
    have primePair := (Nat.coprime_primes qp rp).mpr (Ne.symm rq)
    have both := localTest (q*r) (primePair.mul_dvd_of_dvd_of_dvd qd rd)
    rcases lt_or_gt_of_ne rq with less | more
    · exact pairBound r q rp qp rl less r6 q6 (Nat.mul_comm q r ▸ both)
    · exact more.le.trans (pairBound q r qp rp ql more q6 r6 both)
  have multiplicity (q) (hq : q∈e.primeFactors) : e.factorization q ≤ K := by
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
    obtain ⟨ql,q6⟩ := indices q qp qd
    by_cases eq : q=853
    · subst q
      by_contra! failed
      exact fifth ((qp.pow_dvd_iff_le_factorization nz).mpr (by omega))
    obtain ⟨r,hr,rq⟩ := exists_mem_ne mixed q
    obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hr
    obtain ⟨rl,r6⟩ := indices r rp rd
    obtain ⟨k,small,_,bad⟩ := rungs q (support q hq) r (support r hr)
      ⟨qp,rp,by omega,rl,q6,r6,Ne.symm rq⟩
    by_contra! failed
    have powerDiv := (qp.pow_dvd_iff_le_factorization nz).mpr (show k ≤ e.factorization q by omega)
    have primePair := (Nat.coprime_primes qp rp).mpr (Ne.symm rq)
    exact bad (localTest _ ((primePair.pow_left k).mul_dvd_of_dvd_of_dvd powerDiv rd))
  have card : e.primeFactors.card ≤ B+1 := by
    simpa only [card_range] using (card_le_card (show e.primeFactors ⊆ range (B+1) from
      fun q hq => mem_range.mpr (by have := support q hq; omega)))
  have bound : e ≤ ((B+1)^K)^(B+1) := calc
    e = ∏ q ∈ e.primeFactors, q ^ e.factorization q := Nat.prod_primeFactors_pow_factorization nz
    _ ≤ ∏ _q ∈ e.primeFactors, (B+1)^K := Finset.prod_le_prod' fun q hq =>
      (Nat.pow_le_pow_left (show q≤B+1 by have := support q hq; omega) _).trans
        (Nat.pow_le_pow_right (by omega) (multiplicity q hq))
    _ = ((B+1)^K)^e.primeFactors.card := prod_const _
    _ ≤ ((B+1)^K)^(B+1) := Nat.pow_le_pow_right (by positivity) card
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H2_R1_H1_R1
