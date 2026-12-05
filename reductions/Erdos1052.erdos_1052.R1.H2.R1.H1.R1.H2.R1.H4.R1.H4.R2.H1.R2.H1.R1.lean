import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R2

/-!
# A periodic obstruction from the prime supplied by the repeated component

Suppose that the unique repeated odd prime is `z` with exponent `2^t`, and
`1 + z^(2^t) = 2*q` with `q` prime. The shift `q+1` is a factor of the
unitary divisor sum. If `z ≠ 13`, the simple component 13 already supplies
7. Any additional simple prime below 65 outside 3, 5, 7, 13 supplies too
much abundancy. This excludes six possible divisors of `z^(2^t)+3`.
Repeated squaring modulo those primes has period dividing 12 from index 3.
Five bases fail for every index. For base 53 the witness is 7 at even
indices, 61 at indices 1 modulo 4 and 31 at indices 3 modulo 4.

If `q` is largest, the budget forces `2^a` to divide `(q+1)!`, so `a ≤ q`
and bounding `t` suffices. A larger prime `P` must divide `2^a+1`,
together with 5, giving `5*z^(2^t) < 2^(a+1)`.

We use the single-repeated-prime balance and uniqueness lemmas from
@adammcarter and @DPS0340, @adammcarter’s `weight_kill` abundancy lemma,
and the prime case of @perturbedmuffin. The two sources for the largest prime
are identified in @Hankyone’s R3.H2.R14. The factorial estimate below uses Legendre's
formula, as in @ryansolves’s `FiveBasesCutoff.total` on the R1.H2.R1.H1.R1.H2.R1.H4.R2 branch.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one two_mul_le five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1 (weight_kill)

private theorem iterated_square {p : ℕ} (x : ZMod p) (j : ℕ) :
    ((fun y : ZMod p => y*y)^[j]) x = x ^ (2^j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul, pow_two]

private theorem shift_period {p : ℕ} (hp : p ∈ ([7,19,31,37,43,61] : List ℕ))
    (x : ZMod p) {t : ℕ} (ht : 3 ≤ t) :
    x ^ (2 ^ (3 + (t-3) % 12)) = x ^ (2 ^ t) := by
  have cert : ∀ p ∈ ([7,19,31,37,43,61] : List ℕ), ∀ r : Fin p,
      ((fun y : ZMod p => y*y)^[15]) (r.val : ZMod p) =
        ((fun y : ZMod p => y*y)^[3]) (r.val : ZMod p) := by decide +kernel
  have positive : 0 < p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    omega
  have : NeZero p := ⟨positive.ne'⟩
  have base := cert p hp ⟨x.val,x.val_lt⟩
  rw [ZMod.natCast_zmod_val, iterated_square, iterated_square] at base
  have per : Function.Periodic (fun k : ℕ => x ^ (2 ^ (3+k))) 12 := by
    intro k
    induction k with
    | zero => exact base
    | succ k ih =>
      change x^(2^(3+(k+1+12))) = x^(2^(3+(k+1)))
      change x^(2^(3+(k+12))) = x^(2^(3+k)) at ih
      rw [show 3+(k+1+12) = (3+(k+12))+1 by omega, show 3+(k+1)=(3+k)+1 by omega,
        pow_succ 2, pow_mul, ih, pow_succ 2, pow_mul]
  simpa only [show 3+(t-3)=t by omega] using per.map_mod_nat (t-3)

private theorem core_prime_large {z t q : ℕ} (hz11 : 11 ≤ z) (ht : 3 ≤ t)
    (hc : 1+z^(2^t) = 2*q) : 13 < q ∧ z < q := by
  have hexp : 2 ≤ 2^t := by
    calc 2 = 2^1 := by decide
         _ ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
  have hsq := Nat.pow_le_pow_right (by omega : 0 < z) hexp
  rw [pow_two] at hsq
  constructor <;> nlinarith

/-- Each test involves at most fourteen squarings, independently of `t`. -/
theorem shifted_prime_sieve {n z t q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz11 : 11 ≤ z) (hz13 : z ≠ 13)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h13 : 13 ∣ n)
    (ht : 3 ≤ t) (he : n.factorization z = 2^t) (hq : q.Prime)
    (hcore : 1 + z^(2^t) = 2*q) :
    ∀ p ∈ ([7,19,31,37,43,61] : List ℕ),
      (z : ZMod p)^(2^(3+(t-3)%12)) + 3 ≠ 0 := by
  obtain ⟨hzn,simple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩)
    (by omega) simple
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({z} : Finset ℕ))
  obtain ⟨step,_,unique,_,_,_,start,_⟩ := facts hP (prime_dvd_prime_pow hz) E
  have memP (c : ℕ) (hc : c.Prime) (hd : c ∣ n) (h2 : c ≠ 2) (hcz : c ≠ z) : c ∈ P := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hc,hd,hn.2.ne'⟩⟩,
      by simpa using hcz⟩
  have mem3 := memP 3 (by decide) h3 (by decide) (by omega)
  have mem5 := memP 5 (by decide) h5 (by decide) (by omega)
  have mem7 := memP 7 (by decide) h7 (by decide) (by omega)
  have mem13 := memP 13 (by decide) h13 (by decide) hz13.symm
  have big := (core_prime_large hz11 ht hcore).1
  have zm : z ∣ z^(2^t) := dvd_pow_self _ (by positivity)
  have qnz : q ≠ z := by
    intro eq
    subst q
    have : z ∣ 1 + z^(2^t) := hcore ▸ dvd_mul_left _ _
    exact hz.not_dvd_one ((Nat.dvd_add_left zm).mp this)
  have memq : q ∈ P := start q hq (by omega) (by simpa using qnz)
    (by rw [he, hcore]; exact dvd_mul_left _ _)
  intro p hp
  rw [shift_period hp _ ht]
  intro bad
  have hpProp : p.Prime ∧ 2 < p ∧ p ≤ 63 ∧ (p = 7 ∨ 13 < p) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hd : p ∣ z^(2^t)+3 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact bad)
  have hpz : p ≠ z := by
    intro eq
    subst p
    have h3 := (Nat.dvd_add_right zm).mp hd
    exact (by omega : ¬ z ≤ 3) (Nat.le_of_dvd (by decide) h3)
  have hd2 : p ∣ 2*(q+1) := by rwa [show 2*(q+1)=z^(2^t)+3 by omega]
  have hdq : p ∣ q+1 := (hpProp.1.dvd_mul.mp hd2).resolve_left
    (fun h => (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) h))
  rcases hpProp.2.2.2 with rfl | hlarge
  · have h := unique 7 (by decide) (by decide) (by simp; omega) q memq 13 mem13 hdq (by decide)
    omega
  · have memp : p ∈ P := step p hpProp.1 (by omega) (by simpa using hpz) q memq hdq
    apply weight_kill (L := [p,3,5,7,13]) hP E
    · simp; omega
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption
    · simp only [List.prod_cons, List.prod_nil, List.map_cons, List.map_nil]
      omega

/-- None of these five bases passes even a single residue class. -/
theorem excluded_bases {z t : ℕ} (hz : z ∈ ([53,887,1229,1423,1783] : List ℕ)) :
    ∃ p ∈ ([7,19,31,37,43,61] : List ℕ), (z : ZMod p)^(2^(3+(t-3)%12)) + 3 = 0 := by
  have table : ∀ b ∈ ([53,887,1229,1423,1783] : List ℕ), ∀ j : Fin 12,
      ∃ p ∈ ([7,19,31,37,43,61] : List ℕ), ((fun y : ZMod p => y*y)^[3+j.val]) (b : ZMod p) + 3 = 0 := by
    decide +kernel
  simpa only [iterated_square] using table z hz ⟨(t-3)%12, Nat.mod_lt _ (by decide)⟩

/-- The admissible index classes for the other five small bases isolated by the parent. -/
theorem small_base_indices {z t : ℕ} (ht : 3 ≤ t) (test : z ≠ 13 →
    ∀ p ∈ ([7,19,31,37,43,61] : List ℕ), (z : ZMod p)^(2^(3+(t-3)%12)) + 3 ≠ 0) :
    (z = 11 → t%4 = 3) ∧ (z = 17 → t%6 = 1 ∨ t%6 = 3) ∧
    (z = 19 → t%12 = 4 ∨ t%12 = 8) ∧ (z = 23 → t%6 = 0 ∨ t%6 = 4) ∧
    (z = 41 → t%2 = 1 ∨ t%12 = 4) := by
  by_cases small : z ∈ ([11,17,19,23,41] : List ℕ)
  · have table : ∀ b ∈ ([11,17,19,23,41] : List ℕ), ∀ j : Fin 12,
        (∀ p ∈ ([7,19,31,37,43,61] : List ℕ),
          ((fun y : ZMod p => y*y)^[3+j.val]) (b : ZMod p) + 3 ≠ 0) →
        (b = 11 → (3+j.val)%4 = 3) ∧ (b = 17 → (3+j.val)%6 = 1 ∨ (3+j.val)%6 = 3) ∧
        (b = 19 → (3+j.val)%12 = 4 ∨ (3+j.val)%12 = 8) ∧
        (b = 23 → (3+j.val)%6 = 0 ∨ (3+j.val)%6 = 4) ∧
        (b = 41 → (3+j.val)%2 = 1 ∨ (3+j.val)%12 = 4) := by decide +kernel
    have hz13 : z ≠ 13 := by
      intro eq
      subst z
      exact (by decide : 13 ∉ ([11,17,19,23,41] : List ℕ)) small
    let j : Fin 12 := ⟨(t-3)%12, Nat.mod_lt _ (by decide)⟩
    have row := table z small j (fun p hp => by rw [iterated_square]; exact test hz13 p hp)
    have h2 : (3+j.val)%2 = t%2 := by dsimp [j]; omega
    have h4 : (3+j.val)%4 = t%4 := by dsimp [j]; omega
    have h6 : (3+j.val)%6 = t%6 := by dsimp [j]; omega
    have h12 : (3+j.val)%12 = t%12 := by dsimp [j]; omega
    simpa only [h2, h4, h6, h12] using row
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at small
    obtain ⟨h11,h17,h19,h23,h41⟩ := small
    simp [h11,h17,h19,h23,h41]

/-- Legendre's bound applied to the distinct shifts of the simple components. -/
private theorem budget_le_largest {m z e q M : ℕ} {S : Finset ℕ}
    (hqodd : Odd q) (hc : 1+z^e = 2*q)
    (bal : (2^m+1)*(1+z^e)*(∏ p ∈ S, (p+1)) = 2^(m+1)*z^e*(∏ p ∈ S, p))
    (hM : ∀ p ∈ S, p ≤ M) : m ≤ M := by
  have cancel : ((2^m+1)*q)*(∏ p ∈ S, (p+1)) = 2^m*(z^e*(∏ p ∈ S, p)) := by
    rw [hc, pow_succ 2 m] at bal
    nlinarith only [bal]
  have cop : (2^m).Coprime ((2^m+1)*q) :=
    Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _),
      hqodd.coprime_two_left.pow_left _⟩
  have divides : 2^m ∣ ∏ p ∈ S, (p+1) := cop.dvd_of_dvd_mul_left (cancel ▸ dvd_mul_right _ _)
  have sub : S ⊆ Finset.range (M+1) := fun p hp => Finset.mem_range.mpr (by have := hM p hp; omega)
  have fac : 2^m ∣ (M+1).factorial := by
    rw [Nat.factorial_eq_prod_range_add_one]
    exact divides.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p+1) sub)
  have bound := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp fac
  rw [Nat.factorization_def _ Nat.prime_two] at bound
  exact bound.trans (Nat.lt_succ_iff.mp (padicValNat_factorial_lt_of_ne_zero 2 (Nat.succ_ne_zero M)))

/-- If the largest prime exceeds `q`, the binary seed supplies it alongside 5. -/
private theorem largest_seed {m z e q P : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (bal : (2^m+1)*(1+z^e)*(∏ p ∈ S, (p+1)) = 2^(m+1)*z^e*(∏ p ∈ S, p))
    (hc : 1+z^e = 2*q) (hq : 5 < q) (hqP : q < P)
    (hP : P ∈ S) (hmax : ∀ p ∈ S, p ≤ P) (hfive : 5 ∣ 2^m+1) :
    5*P ∣ 2^m+1 ∧ 5*z^e < 2^(m+1) := by
  have hp := (hS P hP).1
  have hd : P ∣ (2^m+1)*(1+z^e)*(∏ p ∈ S, (p+1)) := by
    rw [bal]
    exact (Finset.dvd_prod_of_mem (fun p => p) hP).mul_left _
  have seed : P ∣ 2^m+1 := by
    rcases hp.dvd_mul.mp hd with hd | hd
    · rcases hp.dvd_mul.mp hd with seed | core
      · exact seed
      · rw [hc] at core
        rcases hp.dvd_mul.mp core with h | h
        · have := Nat.le_of_dvd (by decide) h
          omega
        · have := Nat.le_of_dvd (by omega) h
          omega
    · obtain ⟨p,hpS,hdp⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
      have := two_mul_le hp (by omega) (hS p hpS).1 (hS p hpS).2 hdp
      have := hmax p hpS
      omega
  have cop : Nat.Coprime 5 P := (Nat.coprime_primes Nat.prime_five hp).mpr (by omega)
  have both := cop.mul_dvd_of_dvd_of_dvd hfive seed
  refine ⟨both, ?_⟩
  have := Nat.le_of_dvd (Nat.succ_pos _) both
  rw [pow_succ 2 m]
  omega

/-- When the repeated component supplies the largest prime, a uniform bound on the index suffices. -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) → 3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    ∀ t q : ℕ, 3 ≤ t →
    n.factorization z = 2^t → q.Prime → 1 + z^(2^t) = 2*q →
    3*2^(t+1) ∣ q-1 → n.factorization q = 1 →
    ((z = 11 → 13 ≤ t ∧ t%4 = 3) ∧ (z = 17 → 9 ≤ t ∧ (t%6 = 1 ∨ t%6 = 3)) ∧
      (z = 19 → 14 ≤ t ∧ (t%12 = 4 ∨ t%12 = 8)) ∧ (z = 23 → 11 ≤ t ∧ (t%6 = 0 ∨ t%6 = 4)) ∧
      (z = 41 → 14 ≤ t ∧ (t%2 = 1 ∨ t%12 = 4))) →
    z ∉ ([53,887,1229,1423,1783] : List ℕ) →
    (z ≠ 13 → ∀ p ∈ ([7,19,31,37,43,61] : List ℕ),
      (z : ZMod p)^(2^(3+(t-3)%12)) + 3 ≠ 0) →
    (∀ p ∈ n.primeFactors, p ≤ q) → t ≤ T

/-- In the other case the binary seed supplies a larger prime and exceeds five times the repeated power after doubling. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) → 3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    ∀ t q : ℕ, 3 ≤ t →
    n.factorization z = 2^t → q.Prime → 1 + z^(2^t) = 2*q →
    3*2^(t+1) ∣ q-1 → n.factorization q = 1 →
    ((z = 11 → 13 ≤ t ∧ t%4 = 3) ∧ (z = 17 → 9 ≤ t ∧ (t%6 = 1 ∨ t%6 = 3)) ∧
      (z = 19 → 14 ≤ t ∧ (t%12 = 4 ∨ t%12 = 8)) ∧ (z = 23 → 11 ≤ t ∧ (t%6 = 0 ∨ t%6 = 4)) ∧
      (z = 41 → 14 ≤ t ∧ (t%2 = 1 ∨ t%12 = 4))) →
    z ∉ ([53,887,1229,1423,1783] : List ℕ) →
    (z ≠ 13 → ∀ p ∈ ([7,19,31,37,43,61] : List ℕ),
      (z : ZMod p)^(2^(3+(t-3)%12)) + 3 ≠ 0) →
    ∀ P ∈ n.primeFactors, (∀ p ∈ n.primeFactors, p ≤ P) → q < P →
    5*P ∣ 2^padicValNat 2 n + 1 → 5*z^(2^t) < 2^(padicValNat 2 n+1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R2.H1 := by
  rintro ⟨T,largestCore⟩ ⟨A,largerSeed⟩
  refine ⟨max (2100^(2^T)) A, ?_⟩
  intro n hn z hz h11 h2100 hs h4 h20 h28 h3 h5 h7 h13 t q ht _ he hq hc hprog hq1 limits
  have test := fun (hz13 : z ≠ 13) =>
    shifted_prime_sieve hn hz h11 hz13 hs h3 h5 h7 h13 ht he hq hc
  obtain ⟨r11,r17,r19,r23,r41⟩ := small_base_indices ht test
  obtain ⟨l11,l17,l19,l23,l41,_⟩ := limits
  have small := And.intro (fun h => And.intro (l11 h) (r11 h))
    (And.intro (fun h => And.intro (l17 h) (r17 h))
      (And.intro (fun h => And.intro (l19 h) (r19 h))
        (And.intro (fun h => And.intro (l23 h) (r23 h)) (fun h => And.intro (l41 h) (r41 h)))))
  have hout : z ∉ ([53,887,1229,1423,1783] : List ℕ) := by
    intro inside
    have hz13 : z ≠ 13 := by
      intro eq
      subst z
      exact (by decide : 13 ∉ ([53,887,1229,1423,1783] : List ℕ)) inside
    obtain ⟨p,hp,bad⟩ := excluded_bases (t := t) inside
    exact test hz13 p hp bad
  obtain ⟨hzn,simple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hS,bal⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩)
    (by omega) simple
  let S := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({z} : Finset ℕ))
  have allPrimes (p : ℕ) (hp : p ∈ S) : p ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
  have hzq := (core_prime_large h11 ht hc).2
  by_cases top : ∀ p ∈ n.primeFactors, p ≤ q
  · have htT := largestCore n hn z hz h11 h2100 hs h4 h20 h28 h3 h5 h7 h13 t q ht he
      hq hc hprog hq1 small hout test top
    have hqOdd := hq.odd_of_ne_two (by omega)
    have bound := budget_le_largest hqOdd (he ▸ hc) bal (fun p hp => top p (allPrimes p hp))
    rw [Nat.factorization_def n Nat.prime_two] at bound
    have mono : z^(2^t) ≤ 2100^(2^T) := (Nat.pow_le_pow_left h2100.le _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) htT))
    exact (bound.trans (by omega : q ≤ 2100^(2^T))).trans (le_max_left _ _)
  · obtain ⟨p,hp,hqp⟩ : ∃ p ∈ n.primeFactors, q < p := by simpa [and_assoc] using top
    let P := n.primeFactors.max' ⟨p,hp⟩
    have hmax (r : ℕ) (hr : r ∈ n.primeFactors) : r ≤ P := Finset.le_max' _ _ hr
    have hmem : P ∈ n.primeFactors := Finset.max'_mem _ _
    have hqP : q < P := hqp.trans_le (hmax p hp)
    have hPS : P ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega,hmem⟩,
      by simp; omega⟩
    have five := five_dvd_two_pow_add_one (m := n.factorization 2)
      (by rwa [Nat.factorization_def n Nat.prime_two])
    obtain ⟨divides, size⟩ := largest_seed hS bal (he ▸ hc) (by omega) hqP hPS
      (fun r hr => hmax r (allPrimes r hr)) five
    rw [Nat.factorization_def n Nat.prime_two] at divides size
    rw [he] at size
    exact (largerSeed n hn z hz h11 h2100 hs h4 h20 h28 h3 h5 h7 h13 t q ht he hq hc
      hprog hq1 small hout test P hmem hmax hqP divides size).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R2_H1_R1
