import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Counting links by the divisors of the binary exponent

Give a prime p > 3 a mark if p is 1 modulo 3 and (p+1)/2 is prime.
Expand p+1 into primes and repeat above 3. The additive weight W counts
all marks with multiplicity. The unitary balance counts each link exactly
once. The factor 244 supplies the link from 31 to 61. Every other link
comes from one of the integer factors |Φ_d(-2)| indexed by divisors of a.
The permitted indices below 258 contribute zero, including all descendants.
For each remaining index retain the prime powers whose primes are at least
258 and one modulo three. At most five discarded prime factors occur in a,
counting multiplicity. At most 32 indices have any given retained product.
This leaves uniform bounds on the number of nontrivial retained products
for contributing indices and on the contribution of a single index.

The additive recursion and cancellation are adapted from @IBaklanov's
ThreeWeight.weight_exists and ThreeWeight.exact_balance in PR #43899.
The prime-predecessor argument follows @intellicoins1's
endpoint reduction. The cyclotomic product follows @jakubkrcmar's R2.H2.R12.
The link count and exponent-five hypotheses are from @gdyan2022's PR #64059.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R2

open Nat Finset Polynomial
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

private theorem weight_exists (u v : ℕ) (toll : ℕ → ℕ) :
    ∃ W : ℕ → ℕ, W 2 = u ∧ W 3 = v ∧
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x*y) = W x + W y) ∧
      (∀ p : ℕ, p.Prime → 3 < p → W (p+1) + toll p = W p) := by
  classical
  let rule (p : ℕ) (prev : ∀ q : ℕ, q < p → ℕ) : ℕ :=
    if hp : 3 < p then
      u + (∑ q ∈ (p/2+1).primeFactors.attach, (p/2+1).factorization q.val *
        prev q.val (by have hq := Nat.le_of_mem_primeFactors q.property; omega)) + toll p
    else if p = 2 then u else if p = 3 then v else 0
  let weight (p : ℕ) : ℕ := Nat.strongRecOn p rule
  have rec_eq (p : ℕ) : weight p = rule p (fun q _ => weight q) :=
    Nat.strongRecOn_eq rule p
  let W : ℕ → ℕ := fun n => n.factorization.sum fun q k => k * weight q
  have primeValue {p : ℕ} (hp : p.Prime) : W p = weight p := by simp [W, hp.factorization]
  have two : W 2 = u := by
    rw [primeValue Nat.prime_two]
    rw [rec_eq 2]
    norm_num [rule]
  have three : W 3 = v := by
    rw [primeValue Nat.prime_three]
    rw [rec_eq 3]
    norm_num [rule]
  have mul (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) : W (x*y) = W x + W y := by
    dsimp only [W]
    rw [Nat.factorization_mul hx hy]
    exact Finsupp.sum_add_index' (fun q => Nat.zero_mul _) (fun q i j => Nat.add_mul i j _)
  refine ⟨W, two, three, mul, ?_⟩
  intro p hp p3
  have odd := hp.odd_of_ne_two (by omega)
  obtain ⟨r, hr⟩ := odd
  have eq : p+1 = 2*(p/2+1) := by omega
  rw [eq, mul 2 (p/2+1) (by decide) (by omega), two, primeValue hp]
  rw [rec_eq p]
  dsimp only [rule]
  split
  · apply congrArg (fun t : ℕ => u+t+toll p)
    exact (Finset.sum_attach (p/2+1).primeFactors (fun q => (p/2+1).factorization q * weight q)).symm
  · rename_i no
    exact (no p3).elim
private theorem exact_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (W toll : ℕ → ℕ) (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x*y) = W x + W y)
    (step : ∀ p : ℕ, p.Prime → 3 < p → W (p+1) + toll p = W p) :
    let a := n.factorization 2
    let e := n.factorization 3
    W (2^a + 1) + W (3^e + 1) = (a+1) * W 2 + e * W 3 +
      ∑ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)), toll p := by
  classical
  have one : W 1 = 0 := by
    have eq := mul 1 1 (by decide) (by decide)
    simp only [Nat.one_mul] at eq
    omega
  have power (b k : ℕ) (hb : b ≠ 0) : W (b^k) = k * W b := by
    induction k with
    | zero => simpa using one
    | succ k ih => rw [pow_succ, mul _ _ (pow_ne_zero _ hb) hb, ih, Nat.succ_mul]
  have product (s : Finset ℕ) (f : ℕ → ℕ) (nonzero : ∀ p ∈ s, f p ≠ 0) :
      W (∏ p ∈ s, f p) = ∑ p ∈ s, W (f p) := by
    induction s using Finset.induction_on with
    | empty => simpa using one
    | @insert p s hp ih =>
      have nz : ∀ q ∈ s, f q ≠ 0 := fun q hq => nonzero q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hp, Finset.sum_insert hp,
        mul _ _ (nonzero p (Finset.mem_insert_self ..)) (Finset.prod_ne_zero_iff.mpr nz), ih nz]
  have threesq := ((only 3).mpr rfl).2.2
  have three : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans threesq, h.2.ne'⟩
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr r2 r3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun big => r3 ((only r).mp
      ⟨pr, r2, (pr.pow_dvd_iff_le_factorization h.2.ne').mpr big⟩)
    omega
  obtain ⟨primes, eq⟩ := kernel_balance_one h three (by decide) simple
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have cancel : (∑ p ∈ P, W p) = (∑ p ∈ P, W (p+1)) + ∑ p ∈ P, toll p := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have pp := primes p hp
    have n3 : p ≠ 3 := fun e => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton.mpr e)
    exact (step p pp.1 (by have := pp.1.two_le; have := pp.2; omega)).symm
  have nz : ∀ p ∈ P, p ≠ 0 := fun p hp => (primes p hp).1.ne_zero
  have nz' : ∀ p ∈ P, p+1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
  let a := n.factorization 2
  let e := n.factorization 3
  change (2^a + 1) * (1 + 3^e) * (∏ p ∈ P, (p+1)) =
    2^(a+1) * 3^e * (∏ p ∈ P, p) at eq
  rw [Nat.add_comm 1 (3^e)] at eq
  have result := congrArg W eq
  rw [mul _ _ (by positivity) (Finset.prod_ne_zero_iff.mpr nz'),
    mul _ _ (by positivity) (Finset.prod_ne_zero_iff.mpr nz),
    mul _ _ (by positivity) (by positivity), mul _ _ (by positivity) (by positivity),
    product P (·+1) nz', product P (fun q => q) nz, cancel,
    power 2 (a+1) (by decide), power 3 e (by decide)] at result
  change W (2^a+1) + W (3^e+1) = (a+1)* W 2 + e * W 3 + ∑ p ∈ P, toll p
  omega

theorem prod_seed {a : ℕ} (ha : Odd a) : ∏ d ∈ a.divisors, (fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) d = 2^a+1 := by
  have h := congrArg (fun P : ℤ[X] => P.eval (-2)) (prod_cyclotomic_eq_X_pow_sub_one ha.pos ℤ)
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at h
  have hneg : (-2:ℤ)^a = -(2^a:ℤ) := ha.neg_pow 2
  rw [hneg,←neg_add'] at h
  change (∏ d ∈ a.divisors, Int.natAbsHom ((cyclotomic d ℤ).eval (-2)))=_
  rw [←map_prod, h]
  change Int.natAbs (-(2 ^ a + 1 : ℤ)) = 2^a+1
  rw [Int.natAbs_neg]
  exact Int.natAbs_natCast (2^a+1)

/-- Mark the upper member of a link and count all such marks in the factor tree. -/
theorem link_weight_exists :
    ∃ W : ℕ → ℕ, W 2 = 0 ∧ W 3 = 0 ∧
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x*y) = W x + W y) ∧
      ∀ p : ℕ, p.Prime → 3 < p →
        W (p+1) + (if p%3=1 ∧ ((p+1)/2).Prime then 1 else 0) = W p :=
  weight_exists 0 0 _

private theorem weight_prod {W : ℕ → ℕ}
    (additive : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x*y) = W x + W y)
    (S : Finset ℕ) (f : ℕ → ℕ) (nz : ∀ x ∈ S, f x ≠ 0) :
    W (∏ x ∈ S, f x) = ∑ x ∈ S, W (f x) := by
  induction S using Finset.induction_on with
  | empty =>
    have h := additive 1 1 (by decide) (by decide)
    simp only [one_mul] at h
    simpa using (show W 1 = 0 by omega)
  | @insert p S hp ih =>
    have tail := fun x (hx : x ∈ S) => nz x (mem_insert_of_mem hx)
    rw [prod_insert hp, sum_insert hp, additive _ _ (nz p (mem_insert_self ..))
      (prod_ne_zero_iff.mpr tail), ih tail]

private theorem small_weights {W : ℕ → ℕ} (two : W 2 = 0) (three : W 3 = 0)
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x*y) = W x + W y)
    (step : ∀ p : ℕ, p.Prime → 3 < p →
      W (p+1) + (if p%3=1 ∧ ((p+1)/2).Prime then 1 else 0) = W p) :
    W 244 = 1 ∧ ∀ d ∈ ({1,3,5,7,9,11,13} : Finset ℕ), W (2^d+1) = 0 := by
  have m4 := mul 2 2 (by decide) (by decide)
  have m6 := mul 2 3 (by decide) (by decide)
  have m12 := mul 4 3 (by decide) (by decide)
  have m20 := mul 4 5 (by decide) (by decide)
  have m32 := mul 4 8 (by decide) (by decide)
  have m8 := mul 2 4 (by decide) (by decide)
  have m44 := mul 4 11 (by decide) (by decide)
  have m62 := mul 2 31 (by decide) (by decide)
  have m9 := mul 3 3 (by decide) (by decide)
  have m36 := mul 4 9 (by decide) (by decide)
  have m684 := mul 36 19 (by decide) (by decide)
  have m2732 := mul 4 683 (by decide) (by decide)
  have m244 := mul 4 61 (by decide) (by decide)
  have m33 := mul 3 11 (by decide) (by decide)
  have m129 := mul 3 43 (by decide) (by decide)
  have m27 := mul 9 3 (by decide) (by decide)
  have m513 := mul 27 19 (by decide) (by decide)
  have m2049 := mul 3 683 (by decide) (by decide)
  have m8193 := mul 3 2731 (by decide) (by decide)
  have s5 := step 5 (by decide) (by decide)
  have s11 := step 11 (by decide) (by decide)
  have s19 := step 19 (by decide) (by decide)
  have s31 := step 31 (by decide) (by decide)
  have s43 := step 43 (by decide) (by decide)
  have s61 := step 61 (by decide) (by decide)
  have s683 := step 683 (by norm_num) (by decide)
  have s2731 := step 2731 (by norm_num) (by decide)
  norm_num at m4 m6 m12 m20 m32 m8 m44 m62 m9 m36 m684 m2732 m244 m33 m129 m27 m513 m2049 m8193 s5 s11 s19 s31 s43 s61 s683 s2731
  constructor
  · omega
  · intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> omega

private theorem small_divisor {a d : ℕ} (odd : Odd a) (hd : d ∈ a.divisors) (lt : d < 258)
    (sieve : ∀ j, 10≤j → j≤257 → j∉({11,13}:Finset ℕ) → a%(2*j)≠j) :
    d ∈ ({1,3,5,7,9,11,13} : Finset ℕ) := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mem_divisors hd
  have od := Nat.odd_mul.mp (hk ▸ odd)
  have dpos := Nat.pos_of_mem_divisors hd
  have rem : a % (2*d) = d := by
    obtain ⟨j, hj⟩ := od.2
    rw [hk, hj, show d*(2*j+1) = d+(2*d)*j by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have o := Nat.odd_iff.mp od.1
  by_contra outside
  simp only [mem_insert, mem_singleton] at outside
  exact sieve d (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega) rem

private theorem half_in_support {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3)
    (hp : p ∈ n.primeFactors) (res : p%3=1) (prime : ((p+1)/2).Prime) :
    (p+1)/2 ∈ n.primeFactors := by
  obtain ⟨pp, dp, _⟩ := Nat.mem_primeFactors.mp hp
  have podd := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  have half2 : (p+1)/2 ≠ 2 := by omega
  have e : n.factorization p = 1 := by
    have lo := pp.factorization_pos_of_dvd hn.2.ne' dp
    by_contra! ne
    have sq := (pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2 ≤ n.factorization p by omega)
    have := (only p).mp ⟨pp, by omega, sq⟩
    omega
  have h := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) hp
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, e, pow_one] at h
  have half : (p+1)/2 ∣ 1+p := ⟨2, by omega⟩
  rcases prime.dvd_mul.mp (half.trans h) with h2 | hdiv
  · exact (half2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h2)).elim
  exact Nat.mem_primeFactors.mpr ⟨prime, hdiv, hn.2.ne'⟩

private theorem link_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) :
    (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ)),
       if p%3=1 ∧ ((p+1)/2).Prime then 1 else 0) =
    (n.primeFactors.filter (fun q => q%3=1 ∧ 2*q-1∈n.primeFactors)).card := by
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
  let E := n.primeFactors.filter (fun q => q%3=1 ∧ 2*q-1 ∈ n.primeFactors)
  have image_eq : E.image (fun q => 2*q-1) = P.filter (fun p => p%3=1 ∧ ((p+1)/2).Prime) := by
    ext p
    constructor
    · rintro hp
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      obtain ⟨qm, res, pm⟩ := mem_filter.mp hq
      have qp := Nat.prime_of_mem_primeFactors qm
      have lo := qp.two_le
      have inP : 2*q-1 ∈ P := mem_filter.mpr
        ⟨mem_erase.mpr ⟨by omega, pm⟩, by simp only [mem_singleton]; omega⟩
      exact mem_filter.mpr ⟨inP, by omega, by simpa only [show (2*q-1+1)/2=q by omega] using qp⟩
    · intro h
      obtain ⟨pm, res, half⟩ := mem_filter.mp h
      have pin := Finset.mem_of_mem_erase (Finset.mem_filter.mp pm).1
      have podd := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors pin).odd_of_ne_two (by omega))
      have eq : 2*((p+1)/2)-1=p := by omega
      exact mem_image.mpr ⟨(p+1)/2,mem_filter.mpr
        ⟨half_in_support hn only pin res half, by omega, by rwa [eq]⟩,eq⟩
  change (∑ p ∈ P, if p%3=1 ∧ ((p+1)/2).Prime then 1 else 0) = E.card
  rw [Finset.sum_boole, ←image_eq, Finset.card_image_of_injOn]
  · simp
  intro p hp q hq eq
  have a := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
  have b := (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).two_le
  dsimp at eq
  omega

/-- The exact link count, including the contribution from the ternary factor. -/
theorem layer_identity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (five : n.factorization 3=5)
    (odd : Odd (padicValNat 2 n))
    (sieve : ∀ j, 10≤j → j≤257 → j∉({11,13}:Finset ℕ) → padicValNat 2 n%(2*j)≠j) :
    let a := padicValNat 2 n
    let W := Classical.choose link_weight_exists
    let L := fun d => W (((cyclotomic d ℤ).eval (-2)).natAbs)
    (n.primeFactors.filter (fun q => q%3=1 ∧ 2*q-1∈n.primeFactors)).card =
      1 + ∑ d ∈ a.divisors.filter (fun d => 258≤d ∧ 0<L d), L d := by
  intro a W L
  obtain ⟨two, three, mul, step⟩ := Classical.choose_spec link_weight_exists
  change W 2 = 0 at two
  change W 3 = 0 at three
  change ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x*y) = W x + W y at mul
  change ∀ p : ℕ, p.Prime → 3 < p →
    W (p+1) + (if p%3=1 ∧ ((p+1)/2).Prime then 1 else 0) = W p at step
  have small := small_weights two three mul step
  have acc := exact_balance hn only W _ mul step
  dsimp only at acc
  rw [five, Nat.factorization_def n Nat.prime_two, two, three, Nat.mul_zero,
    Nat.mul_zero, zero_add, zero_add, show 3^5+1 = 244 by decide, small.1, link_count hn only] at acc
  let C := fun d => ((cyclotomic d ℤ).eval (-2)).natAbs
  have factors (t : ℕ) (h : Odd t) : W (2^t+1) = ∑ d ∈ t.divisors, L d := by
    have product : ∏ d ∈ t.divisors, C d = 2^t+1 := prod_seed h
    have nz : ∏ d ∈ t.divisors, C d ≠ 0 := by rw [product]; exact Nat.succ_ne_zero _
    rw [←product]
    exact weight_prod mul _ _ (prod_ne_zero_iff.mp nz)
  have vanish (d : ℕ) (hd : d ∈ a.divisors) (lt : d < 258) : L d = 0 := by
    obtain ⟨k,hk⟩ := Nat.dvd_of_mem_divisors hd
    have od := (Nat.odd_mul.mp (hk ▸ odd : Odd (d*k))).1
    have le := Finset.single_le_sum (f:=L) (fun i _ => Nat.zero_le (L i))
      (Nat.mem_divisors.mpr ⟨dvd_refl d,od.pos.ne'⟩)
    rw [←factors d od, small.2 d (small_divisor odd hd lt sieve)] at le
    omega
  have trimmed : (∑ d ∈ a.divisors.filter (fun d => 258≤d ∧ 0<L d), L d) =
      ∑ d ∈ a.divisors, L d := by
    apply Finset.sum_subset (filter_subset ..)
    intro d hd out
    by_cases low : d < 258
    · exact vanish d hd low
    by_contra! pos
    exact out (mem_filter.mpr ⟨hd, by omega, by omega⟩)
  rw [trimmed, ←factors a odd, Nat.add_comm 1]
  exact acc.symm

/-- Outside the large primes congruent to one modulo three, at most five
prime factors of a remain, counted with multiplicity. -/
theorem discarded_factors {a : ℕ} (odd : Odd a)
    (sieve : ∀ j, 10≤j → j≤257 → j∉({11,13}:Finset ℕ) → a%(2*j)≠j)
    (shape : ∀ p∈a.primeFactors, p∈({3,5,7,11,13}:Finset ℕ) ∨ 258≤p)
    (zero : a.factorization 3=0)
    (budget : (∑ p ∈ a.primeFactors.filter (fun p => p%3=2), a.factorization p) ≤ 4) :
    ((a.primeFactorsList : Multiset ℕ).filter (fun p => ¬(258≤p ∧ p%3=1))).card ≤ 5 := by
  have forbidden (d : ℕ) (mem : d ∈ ({49,91,169} : Finset ℕ)) : ¬d ∣ a := by
    intro h
    have hd := Nat.mem_divisors.mpr ⟨h,odd.pos.ne'⟩
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl | rfl | rfl <;>
      have := small_divisor odd hd (by decide) sieve <;> norm_num at this
  have h7 : a.factorization 7 ≤ 1 := by
    by_contra! big
    exact forbidden 49 (by decide) (((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization odd.pos.ne').mpr big : 7^2 ∣ a)
  have h13 : a.factorization 13 ≤ 1 := by
    by_contra! big
    exact forbidden 169 (by decide) (((by decide : Nat.Prime 13).pow_dvd_iff_le_factorization odd.pos.ne').mpr big : 13^2 ∣ a)
  have small : a.factorization 7 + a.factorization 13 ≤ 1 := by
    by_contra! big
    have d7 := ((by decide : Nat.Prime 7).dvd_iff_one_le_factorization odd.pos.ne').mpr
      (show 1 ≤ a.factorization 7 by omega)
    have d13 := ((by decide : Nat.Prime 13).dvd_iff_one_le_factorization odd.pos.ne').mpr
      (show 1 ≤ a.factorization 13 by omega)
    exact forbidden 91 (by decide) ((by decide : Nat.Coprime 7 13).mul_dvd_of_dvd_of_dvd d7 d13)
  let B := (a.primeFactorsList : Multiset ℕ).filter (fun p => ¬(258≤p ∧ p%3=1))
  have included : ∀ p ∈ B, p ∈ a.primeFactors := by
    intro p hp
    have h := (Multiset.mem_filter.mp hp).1
    exact List.mem_toFinset.mpr (Multiset.mem_coe.mp h)
  have local_bound (p : ℕ) (hp : p∈a.primeFactors) :
      B.count p ≤ (if p%3=2 then a.factorization p else 0) +
        (if p=7 then a.factorization p else 0) + (if p=13 then a.factorization p else 0) := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have n3 : p≠3 := by
      rintro rfl
      have := pp.factorization_pos_of_dvd odd.pos.ne' (Nat.dvd_of_mem_primeFactors hp)
      omega
    have r0 : p%3≠0 := fun h => n3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
    simp only [B, Multiset.count_filter, Multiset.coe_count, Nat.primeFactorsList_count_eq]
    by_cases good : 258≤p ∧ p%3=1
    · simp [good]
    by_cases r : p%3=2
    · simp [r]
      omega
    have low : p ∈ ({3,5,7,11,13} : Finset ℕ) := (shape p hp).resolve_right (by omega)
    simp only [mem_insert, mem_singleton] at low
    have eq : p = 7 ∨ p = 13 := by omega
    rcases eq with rfl | rfl <;> simp
  have total := Finset.sum_le_sum local_bound
  rw [Multiset.sum_count_eq_card included] at total
  simp only [sum_add_distrib, Finset.sum_ite_eq'] at total
  rw [← Finset.sum_filter] at total
  change B.card ≤ 5
  split_ifs at total <;> omega

/-- For a fixed product of retained prime powers, the other part is the
product of a submultiset of the discarded factors. -/
theorem divisor_fibers {a : ℕ} (pos : a ≠ 0) (S : Finset ℕ) (sub : S ⊆ a.divisors)
    (keep : ℕ → Prop) [DecidablePred keep] (K : ℕ)
    (limit : ((a.primeFactorsList : Multiset ℕ).filter (fun p => ¬keep p)).card ≤ K) :
    let c := fun d : ℕ => ((d.primeFactorsList : Multiset ℕ).filter keep).prod
    S.card ≤ 2^K * ((S.image c).erase 1).card + 2^K := by
  intro c
  let B := fun d : ℕ => (d.primeFactorsList : Multiset ℕ).filter (fun p => ¬keep p)
  let T := (B a).powerset.toFinset
  have prod_eq (d : ℕ) (hd : d∈S) : c d * (B d).prod = d := by
    have h := congrArg Multiset.prod (Multiset.filter_add_not keep (d.primeFactorsList : Multiset ℕ))
    rw [Multiset.prod_add, Multiset.prod_coe, Nat.prod_primeFactorsList (Nat.pos_of_mem_divisors (sub hd)).ne'] at h
    exact h
  have inject : S.card ≤ (T ×ˢ S.image c).card := by
    apply Finset.card_le_card_of_injOn (fun d => (B d, c d))
    · intro d hd
      have list_le := Nat.primeFactorsList_sublist_of_dvd (Nat.dvd_of_mem_divisors (sub hd)) pos
      have ble : B d ≤ B a := Multiset.filter_le_filter _ (Multiset.coe_le.mpr list_le.subperm)
      exact mem_product.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr ble), mem_image_of_mem c hd⟩
    · intro d hd e he eq
      have b : B d = B e := congrArg Prod.fst eq
      have h : c d = c e := congrArg Prod.snd eq
      rw [←prod_eq d hd, ←prod_eq e he, b, h]
  have cardT : T.card ≤ 2^K := by
    calc T.card ≤ (B a).powerset.card := Multiset.toFinset_card_le _
      _ = 2^(B a).card := Multiset.card_powerset _
      _ ≤ 2^K := Nat.pow_le_pow_right (by decide) limit
  have cardI : (S.image c).card ≤ ((S.image c).erase 1).card + 1 := by
    by_cases mem : 1 ∈ S.image c
    · rw [card_erase_of_mem mem]
      omega
    · rw [erase_eq_of_notMem mem]
      omega
  rw [card_product] at inject
  simpa only [Nat.mul_add, Nat.mul_one] using inject.trans (Nat.mul_le_mul cardT cardI)

/-- Count the distinct nontrivial products of large primes one modulo three
among the indices whose cyclotomic factors contribute a link. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    n.factorization 3=5 →
    let a := padicValNat 2 n
    262≤a → 61∣n → 31∣n → Odd a →
    (∀ d, 10≤d → d≤257 → d∉({11,13}:Finset ℕ) → a%(2*d)≠d) →
    (∀ p∈a.primeFactors, p∈({3,5,7,11,13}:Finset ℕ) ∨ 258≤p) →
    a.factorization 3=0 →
    (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)≤4-0 →
    (∀ d∈({263,283,293,337,367,397,443,449}:Finset ℕ), ¬d∣a) →
    let W := Classical.choose link_weight_exists
    let L := fun d => W (((cyclotomic d ℤ).eval (-2)).natAbs)
    let c := fun d : ℕ => ((d.primeFactorsList : Multiset ℕ).filter (fun p => 258≤p ∧ p%3=1)).prod
    let S := a.divisors.filter (fun d => 258≤d ∧ 0<L d)
    ((S.image c).erase 1).card ≤ A

/-- Uniformly bound the number of links contributed by a single cyclotomic
factor. Its weight is a function of the divisor index alone. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    n.factorization 3=5 →
    let a := padicValNat 2 n
    262≤a → 61∣n → 31∣n → Odd a →
    (∀ d, 10≤d → d≤257 → d∉({11,13}:Finset ℕ) → a%(2*d)≠d) →
    (∀ p∈a.primeFactors, p∈({3,5,7,11,13}:Finset ℕ) ∨ 258≤p) →
    a.factorization 3=0 →
    (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)≤4-0 →
    (∀ d∈({263,283,293,337,367,397,443,449}:Finset ℕ), ¬d∣a) →
    let W := Classical.choose link_weight_exists
    let L := fun d => W (((cyclotomic d ℤ).eval (-2)).natAbs)
    ∀ d ∈ a.divisors, 258≤d → L d ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2.H1 := by
  rintro ⟨B,hB⟩ ⟨M,hM⟩
  refine ⟨1+(32*B+32)*M, ?_⟩
  intro n hn only five
  dsimp only
  intro large d61 d31 odd sieve shape zero budget avoid
  let a := padicValNat 2 n
  let W := Classical.choose link_weight_exists
  let L := fun d => W (((cyclotomic d ℤ).eval (-2)).natAbs)
  let keep := fun p : ℕ => 258≤p ∧ p%3=1
  let c := fun d : ℕ => ((d.primeFactorsList : Multiset ℕ).filter keep).prod
  let S := a.divisors.filter (fun d => 258≤d ∧ 0<L d)
  have images : ((S.image c).erase 1).card ≤ B := hB n hn only five large d61 d31 odd sieve shape zero budget avoid
  have each : ∀ d ∈ a.divisors, 258≤d → L d ≤ M := hM n hn only five large d61 d31 odd sieve shape zero budget avoid
  have discarded := discarded_factors odd sieve shape zero (by simpa using budget)
  have packing : S.card ≤ 32 * ((S.image c).erase 1).card + 32 :=
    divisor_fibers odd.pos.ne' S (filter_subset ..) keep 5 discarded
  have cap : S.card ≤ 32*B+32 :=
    packing.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 32 images) 32)
  have sum_le := Finset.sum_le_card_nsmul S L M (fun d hd =>
    each d (mem_filter.mp hd).1 (mem_filter.mp hd).2.1)
  calc
    _ = 1 + ∑ d ∈ S, L d := layer_identity hn only five odd sieve
    _ ≤ 1 + S.card * M := Nat.add_le_add_left (by simpa only [nsmul_eq_mul, Nat.cast_id] using sum_le) 1
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right M cap) 1

/-- Both bounds follow from the link count, with the same constant. -/
theorem necessary (parent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2.H1) : H1 ∧ H2 := by
  obtain ⟨A,hA⟩ := parent
  constructor <;> refine ⟨A, ?_⟩ <;> intro n hn only five <;> dsimp only <;>
    intro large d61 d31 odd sieve shape zero budget avoid
  all_goals
    let a := padicValNat 2 n
    let W := Classical.choose link_weight_exists
    let L := fun d => W (((cyclotomic d ℤ).eval (-2)).natAbs)
    let keep := fun p : ℕ => 258≤p ∧ p%3=1
    let c := fun d : ℕ => ((d.primeFactorsList : Multiset ℕ).filter keep).prod
    let S := a.divisors.filter (fun d => 258≤d ∧ 0<L d)
    have cap := hA n hn only five large d61 d31 odd sieve shape zero budget avoid
    have eq := layer_identity hn only five odd sieve
    change _ = 1 + ∑ d ∈ S, L d at eq
    have total : ∑ d ∈ S, L d ≤ A := by omega
  · have count : S.card ≤ ∑ d ∈ S, L d := by
      calc S.card = ∑ _ ∈ S, 1 := by simp
           _ ≤ _ := sum_le_sum (fun d hd => (mem_filter.mp hd).2.2)
    change ((S.image c).erase 1).card ≤ A
    exact (card_le_card (erase_subset ..)).trans (Finset.card_image_le.trans (count.trans total))
  · intro d hd large_d
    change L d ≤ A
    by_cases positive : 0 < L d
    · have mem : d ∈ S := mem_filter.mpr ⟨hd, large_d, positive⟩
      exact (Finset.single_le_sum (fun i _ => Nat.zero_le (L i)) mem).trans total
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R2






