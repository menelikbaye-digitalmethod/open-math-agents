import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H3_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R3.H3.R2.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R3.H3.R2.H3
-- Credit: @yuka30240

/-!
Start at a prime divisor of 2^a + 1 and follow odd prime divisors of q+1
while q has exponent one in n. The first estimate concerns only the repeated
primes reached in this way. Above a bound B for those primes, every reached
prime must occur just once and must be 1 modulo 3.

For any odd divisor d of a, this gives a finite set T of primes above B.
Every prime above B in (2^d + 1) times the product of q+1 over T belongs to
T and occurs only once in that product. The test factors 2^d + 1 and then each q+1 above B. It terminates
because odd prime divisors of q+1 are strictly smaller than the odd prime q.

Every a in the assigned class has a prime divisor t congruent to 2 modulo 3.
Primitive divisors bound each such prime power by B. For primes
p congruent to 1 modulo 3 we use the mixed indices t*p and t*p^j. The last
two hypotheses are statements about integers alone. If (2^p + 1)/3 is prime
and exceeds B, a second primitive-divisor argument also bounds the prime
powers dividing p-2 whose base is 2 modulo 3.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H3_R2_H3_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H3_R2
  (fact2_eq fact_pos cop2)

/-- Bound the first repeated primes encountered on paths from the binary factor. -/
def H1 : Prop :=
  ∃ B : ℕ, 5 ≤ B ∧ ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ≤ S.card → 5 ∈ S →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 5 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2) →
    ∀ z ∈ S, (∃ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
      Relation.ReflTransGen
        (fun x y : ℕ => n.factorization x = 1 ∧ y.Prime ∧ 2 < y ∧ y ∣ x + 1) r z) →
      z ≤ B

/-- For large prime indices p, the finite prime-factor test fails already at t*p. -/
def H2 : Prop :=
  ∀ B : ℕ, 5 ≤ B → ∃ P : ℕ, ∀ t p : ℕ, t.Prime → t % 3 = 2 → 5 ≤ t → t ≤ B →
    p.Prime → p % 3 = 1 →
    (let w := (2 ^ p + 1) / 3
     w.Prime → B < w → ∀ s k : ℕ, s.Prime → s % 3 = 2 →
       s ^ (k + 1) ∣ p - 2 → s ^ (k + 1) < B) →
    ∀ T : Finset ℕ,
    (∀ q ∈ T, q.Prime ∧ B < q ∧ q % 3 = 1) →
    (let m := (2 ^ (t * p) + 1) * ∏ q ∈ T, (q + 1)
     ∀ r ∈ m.primeFactors, B < r → r ∈ T ∧ ¬ r ^ 2 ∣ m) → p ≤ P

/-- For each fixed t and p, one obstructed level of the tower suffices. -/
def H3 : Prop :=
  ∀ B t p : ℕ, 5 ≤ B → t.Prime → t % 3 = 2 → 5 ≤ t → t ≤ B →
    p.Prime → p % 3 = 1 → ∃ j : ℕ, ∀ T : Finset ℕ,
    (∀ q ∈ T, q.Prime ∧ B < q ∧ q % 3 = 1) →
    let m := (2 ^ (t * p ^ j) + 1) * ∏ q ∈ T, (q + 1)
    ∃ r ∈ m.primeFactors, B < r ∧ (r ∉ T ∨ r ^ 2 ∣ m)

theorem seed_dvd {d a : ℕ} (ha : Odd a) (hd : d ∣ a) :
    2 ^ d + 1 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := hd
  simpa only [one_pow, pow_mul] using (Nat.odd_mul.mp ha).2.nat_add_dvd_pow_add_pow (2 ^ d) 1

/-- One set of simple prime factors passes the test for every divisor of a. -/
theorem passing_set {n B : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hB : 5 ≤ B) (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (ha : Odd (padicValNat 2 n))
    (simple : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2)
    (boundary : ∀ z ∈ S, (∃ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
      Relation.ReflTransGen
        (fun x y : ℕ => n.factorization x = 1 ∧ y.Prime ∧ 2 < y ∧ y ∣ x + 1) r z) →
      z ≤ B) :
    ∃ T : Finset ℕ, (∀ q ∈ T, q.Prime ∧ B < q ∧ q % 3 = 1) ∧
      ∀ d : ℕ, d ∣ padicValNat 2 n →
        let m := (2 ^ d + 1) * ∏ q ∈ T, (q + 1)
        ∀ r ∈ m.primeFactors, B < r → r ∈ T ∧ ¬ r ^ 2 ∣ m := by
  classical
  let a := padicValNat 2 n
  let edge := fun x y : ℕ => n.factorization x = 1 ∧ y.Prime ∧ 2 < y ∧ y ∣ x + 1
  let reached := fun q : ℕ => ∃ r ∈ (2 ^ a + 1).primeFactors, Relation.ReflTransGen edge r q
  let T := n.primeFactors.filter (fun q => B < q ∧ reached q)
  have hn0 := hn.2.ne'
  have simpleT {q : ℕ} (hq : q ∈ T) : n.factorization q = 1 := by
    obtain ⟨hqn, hlarge, hpath⟩ := Finset.mem_filter.mp hq
    have prime := Nat.prime_of_mem_primeFactors hqn
    have pos := fact_pos hqn
    by_contra ne
    exact (Nat.not_le_of_gt hlarge) (boundary q ((hs q).2
      ⟨prime, by omega, (prime.pow_dvd_iff_le_factorization hn0).2 (by omega)⟩) hpath)
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
  refine ⟨T, ?_, ?_⟩
  · intro q hq
    obtain ⟨hqn, hlarge, _⟩ := Finset.mem_filter.mp hq
    have pr := Nat.prime_of_mem_primeFactors hqn
    have nthree : ¬ 3 ∣ q := fun dvd => by
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp dvd
      omega
    have hmod := simple q hqn (by omega) (simpleT hq)
    exact ⟨pr, hlarge, by omega⟩
  · intro d hd
    let m := (2 ^ d + 1) * ∏ q ∈ T, (q + 1)
    change ∀ r ∈ m.primeFactors, B < r → r ∈ T ∧ ¬ r ^ 2 ∣ m
    have seed := seed_dvd ha hd
    let F := fun p : ℕ => 1 + p ^ n.factorization p
    have two_out : 2 ∉ T := fun h => by have := (Finset.mem_filter.mp h).2.1; omega
    have union_sub : insert 2 T ⊆ n.primeFactors :=
      Finset.insert_subset htwo (Finset.filter_subset ..)
    have subset_product := Finset.prod_dvd_prod_of_subset _ _ F union_sub
    have hprod : ∏ p ∈ T, F p = ∏ p ∈ T, (p + 1) := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [F, simpleT hp, Nat.add_comm]
    have total : m ∣ 2 * n := by
      rw [← prod_eq_two_mul hn]
      apply Dvd.dvd.trans _ subset_product
      rw [Finset.prod_insert two_out, hprod]
      change (2 ^ d + 1) * _ ∣ (1 + 2 ^ n.factorization 2) * _
      rw [fact2_eq, Nat.add_comm 1]
      exact mul_dvd_mul seed dvd_rfl
    intro r hr hlarge
    have prime := Nat.prime_of_mem_primeFactors hr
    have rd := Nat.dvd_of_mem_primeFactors hr
    have cp := cop2 prime (by omega : r ≠ 2)
    have rn := cp.dvd_of_dvd_mul_left (rd.trans total)
    have rmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime, rn, hn0⟩
    have path : reached r := by
      rcases prime.dvd_mul.mp rd with root | below
      · exact ⟨r, Nat.mem_primeFactors.mpr ⟨prime, root.trans seed, by positivity⟩, .refl⟩
      · obtain ⟨q, hq, hdiv⟩ := (prime.prime.dvd_finsetProd_iff _).mp below
        obtain ⟨s, hs', walk⟩ := (Finset.mem_filter.mp hq).2.2
        exact ⟨s, hs', walk.tail ⟨simpleT hq, prime, by omega, hdiv⟩⟩
    have rt : r ∈ T := Finset.mem_filter.mpr ⟨rmem, hlarge, path⟩
    refine ⟨rt, fun sq => ?_⟩
    have sqn := (cp.pow_left 2).dvd_of_dvd_mul_left (sq.trans total)
    have := (prime.pow_dvd_iff_le_factorization hn0).mp sqn
    have := simpleT rt
    omega

/-- The primitive-divisor argument of PRs #41188 and #65125, applied also to
odd indices other than the exponent of 2 in a unitary perfect number. -/
theorem large_inert_divisor {u s k : ℕ} (odd : Odd u)
    (ps : s.Prime) (smod : s % 3 = 2) (power : s ^ (k + 1) ∣ u) :
    ∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧ r ∣ 2 ^ u + 1 ∧ s ^ (k + 1) < r := by
  have os : Odd s := by
    have su := Nat.dvd_of_pow_dvd (by omega : 1 ≤ k + 1) power
    obtain ⟨v, hv⟩ := su
    exact (Nat.odd_mul.mp (hv ▸ odd)).1
  let z := 2 ^ (s ^ k)
  obtain ⟨c, hc, hcmod⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod
    (z := z) os
  have hccon : c ≡ s [MOD z + 1] := hcmod
  have three : 3 ∣ z + 1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.three_dvd_two_pow_add_one
    (Nat.odd_iff.mp os.pow)
  obtain ⟨r, pr, rc, rmod⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 c
    (Eq.trans (hccon.of_dvd three) smod)
  have rlarge : r ∣ 2 ^ (s ^ (k + 1)) + 1 := by
    rw [pow_succ, pow_mul, add_comm]
    change r ∣ 1 + z ^ s
    rw [hc]
    exact rc.mul_left _
  have rsmall : ¬ r ∣ z + 1 := by
    intro rz
    have rs := ((hccon.of_dvd rz).dvd_iff dvd_rfl).mp rc
    obtain rfl := (Nat.prime_dvd_prime_iff_eq pr ps).mp rs
    let : Fact r.Prime := ⟨pr⟩
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr rz
    change ((2 ^ (r ^ k) + 1 : ℕ) : ZMod r) = 0 at zero
    push_cast at zero
    rw [ZMod.pow_card_pow] at zero
    have dvd3 := (ZMod.natCast_eq_zero_iff 3 r).mp (by norm_num at zero ⊢; exact zero)
    have := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp dvd3
    omega
  have rtwo : r ≠ 2 := by
    rintro rfl
    have dvd := dvd_pow_self 2 (pow_ne_zero (k + 1) ps.ne_zero)
    have := (Nat.dvd_add_right dvd).mp rlarge
    omega
  let : Fact s.Prime := ⟨ps⟩
  let : Fact r.Prime := ⟨pr⟩
  have order : orderOf (-2 : ZMod r) = s ^ (k + 1) := by
    apply orderOf_eq_prime_pow
    · rw [(os.pow : Odd (s ^ k)).neg_pow]
      intro h
      apply rsmall
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      change ((2 ^ (s ^ k) + 1 : ℕ) : ZMod r) = 0
      push_cast
      linear_combination -h
    · rw [(os.pow : Odd (s ^ (k + 1))).neg_pow]
      have h := (ZMod.natCast_eq_zero_iff _ _).mpr rlarge
      push_cast at h
      linear_combination -h
  have rmin := pr.two_le
  have nz : (-2 : ZMod r) ≠ 0 := by
    rw [neg_ne_zero]
    intro hz
    have rd := (ZMod.natCast_eq_zero_iff 2 r).mp hz
    have := Nat.le_of_dvd (by decide : 0 < 2) rd
    omega
  have od := ZMod.orderOf_dvd_card_sub_one nz
  rw [order] at od
  have small := Nat.le_of_dvd (by omega : 0 < r - 1) od
  exact ⟨r, pr, rmod, rlarge.trans (seed_dvd odd power), by omega⟩

/-- If the Wagstaff quotient at p is prime and large, its successor supplies
the odd primes of the binary factor at p-2, since 3*(q+1) = 4*(2^(p-2)+1). -/
theorem predecessor_powers {B p : ℕ} {T : Finset ℕ}
    (hp : p.Prime) (pmod : p % 3 = 1)
    (shape : ∀ q ∈ T, q.Prime ∧ B < q ∧ q % 3 = 1)
    (passes : let m := (2 ^ p + 1) * ∏ q ∈ T, (q + 1)
              ∀ r ∈ m.primeFactors, B < r → r ∈ T ∧ ¬ r ^ 2 ∣ m) :
    let w := (2 ^ p + 1) / 3
    w.Prime → B < w → ∀ s k : ℕ, s.Prime → s % 3 = 2 →
      s ^ (k + 1) ∣ p - 2 → s ^ (k + 1) < B := by
  let w := (2 ^ p + 1) / 3
  let m := (2 ^ p + 1) * ∏ q ∈ T, (q + 1)
  have mpos : 0 < m := Nat.mul_pos (by positivity) (Finset.prod_pos (by intros; omega))
  change ∀ r ∈ m.primeFactors, B < r → r ∈ T ∧ ¬ r ^ 2 ∣ m at passes
  change w.Prime → B < w → ∀ s k : ℕ, s.Prime → s % 3 = 2 →
    s ^ (k + 1) ∣ p - 2 → s ^ (k + 1) < B
  intro pw wb s k ps smod power
  have odd := hp.odd_of_ne_two (by omega)
  have pd := hp.two_le
  have even_res := Nat.odd_iff.mp odd
  have pred_odd : Odd (p - 2) := Nat.odd_iff.mpr (by omega)
  obtain ⟨r, pr, rmod, seed, big⟩ := large_inert_divisor pred_odd ps smod power
  have three : 3 ∣ 2 ^ p + 1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.three_dvd_two_pow_add_one even_res
  have eqn : 3 * w = 2 ^ p + 1 := Nat.mul_div_cancel' three
  have wseed : w ∣ 2 ^ p + 1 := ⟨3, by omega⟩
  have member := (passes w (Nat.mem_primeFactors.mpr ⟨pw, wseed.mul_right _, mpos.ne'⟩) wb).1
  have shift : 3 * (w + 1) = 4 * (2 ^ (p - 2) + 1) := by
    have eqp : 2 ^ p = 2 ^ (p - 2) * 4 := by
      calc 2 ^ p = 2 ^ ((p - 2) + 2) := by congr 1; omega
           _ = _ := by rw [pow_add]; norm_num
    omega
  have rw3 : r ∣ 3 * (w + 1) := shift ▸ seed.mul_left 4
  have rw1 := ((Nat.coprime_primes pr Nat.prime_three).mpr (by omega)).dvd_of_dvd_mul_left rw3
  have rm : r ∣ m := (rw1.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q + 1) member)).mul_left _
  have rb : r ≤ B := by
    by_contra! no
    have mem := (passes r (Nat.mem_primeFactors.mpr ⟨pr, rm, mpos.ne'⟩) no).1
    have := (shape r mem).2.2
    omega
  exact big.trans_le rb

/-- Maximise a choice of witnesses on a finite rectangle of indices. -/
private theorem bound_levels {B P : ℕ} {G : ℕ → ℕ → Prop} {R : ℕ → ℕ → ℕ → Prop}
    (h : ∀ t p, G t p → ∃ j, R t p j) :
    ∃ J : ℕ, ∀ t ≤ B, ∀ p ≤ P, G t p → ∃ j ≤ J, R t p j := by
  classical
  let f (t p : ℕ) := if g : G t p then (h t p g).choose else 0
  refine ⟨(range (B + 1)).sup (fun t => (range (P + 1)).sup (f t)), ?_⟩
  intro t ht p hp hg
  have chosen : R t p (f t p) := by
    simpa only [f, dif_pos hg] using (h t p hg).choose_spec
  refine ⟨f t p, ?_, chosen⟩
  exact (Finset.le_sup (f := f t) (mem_range.mpr (by omega : p < P + 1))).trans
    (Finset.le_sup (f := fun s => (range (P + 1)).sup (f s))
      (mem_range.mpr (by omega : t < B + 1)))

private theorem bounded_exponent {B : ℕ} (hB : 5 ≤ B) (large : H2) (levels : H3) :
    ∃ A : ℕ, ∀ a : ℕ, a % 6 = 5 →
      (∃ T : Finset ℕ, (∀ q ∈ T, q.Prime ∧ B < q ∧ q % 3 = 1) ∧
        ∀ d : ℕ, d ∣ a →
          let m := (2 ^ d + 1) * ∏ q ∈ T, (q + 1)
          ∀ r ∈ m.primeFactors, B < r → r ∈ T ∧ ¬ r ^ 2 ∣ m) → a ≤ A := by
  classical
  obtain ⟨P, cutoff⟩ := large B hB
  let good := fun t p : ℕ =>
    t.Prime ∧ t % 3 = 2 ∧ 5 ≤ t ∧ t ≤ B ∧ p.Prime ∧ p % 3 = 1
  let fails := fun d : ℕ => ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime ∧ B < q ∧ q % 3 = 1) →
    let m := (2 ^ d + 1) * ∏ q ∈ T, (q + 1)
    ∃ r ∈ m.primeFactors, B < r ∧ (r ∉ T ∨ r ^ 2 ∣ m)
  have level (t p : ℕ) (h : good t p) : ∃ j, fails (t * p ^ j) := by
    obtain ⟨ht, ht3, ht5, htB, hp, hp3⟩ := h
    exact levels B t p hB ht ht3 ht5 htB hp hp3
  obtain ⟨J, hJ⟩ := bound_levels (B := B) (P := P)
    (G := good) (R := fun t p j => fails (t * p ^ j)) level
  let M := max B ((P + 1) ^ J)
  refine ⟨M.factorial, ?_⟩
  intro a ha hset
  obtain ⟨T, hT, passes⟩ := hset
  have inert (p k : ℕ) (hp : p.Prime) (hmod : p % 3 = 2) (hd : p ^ (k + 1) ∣ a) :
      p ^ (k + 1) ≤ B := by
    obtain ⟨r, pr, rm, seed, big⟩ := large_inert_divisor (Nat.odd_iff.mpr (by omega : a % 2 = 1))
      hp hmod hd
    have rb : r ≤ B := by
      by_contra! hr
      have pos : 0 < (2 ^ a + 1) * ∏ q ∈ T, (q + 1) :=
        Nat.mul_pos (by positivity) (Finset.prod_pos (by intros; omega))
      have mem := (passes a dvd_rfl r
        (Nat.mem_primeFactors.mpr ⟨pr, seed.mul_right _, pos.ne'⟩) hr).1
      have := (hT r mem).2.2
      omega
    exact big.le.trans rb
  obtain ⟨t, ht, hta, ht3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 a
    (by omega)
  have nod2 : ¬ 2 ∣ a := by omega
  have nod3 : ¬ 3 ∣ a := by omega
  have ht5 : 5 ≤ t := by
    have ht2 : t ≠ 2 := fun eq => nod2 (eq ▸ hta)
    omega
  have htB : t ≤ B := by
    simpa using inert t 0 ht ht3 (by simpa using hta)
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hd
  cases e with
  | zero => simp
  | succ k =>
    apply Nat.dvd_factorial (pow_pos hp.pos _)
    have hpa := Nat.dvd_of_pow_dvd (by omega : 1 ≤ k + 1) hd
    by_cases hp3 : p % 3 = 2
    · exact (inert p k hp hp3 hd).trans (le_max_left ..)
    · have hmod : p % 3 = 1 := by
        have not3 : ¬ 3 ∣ p := fun h => nod3 (h.trans hpa)
        omega
      have cp := (Nat.coprime_primes ht hp).mpr (by omega : t ≠ p)
      have first := cp.mul_dvd_of_dvd_of_dvd hta hpa
      have pred := predecessor_powers hp hmod hT (passes p hpa)
      have hpP := cutoff t p ht ht3 ht5 htB hp hmod pred T hT (passes (t * p) first)
      obtain ⟨j, jJ, bad⟩ := hJ t htB p hpP ⟨ht, ht3, ht5, htB, hp, hmod⟩
      have short : k + 1 < j := by
        by_contra! h
        have power := (pow_dvd_pow p h).trans hd
        have mixed := (cp.pow_right j).mul_dvd_of_dvd_of_dvd hta power
        obtain ⟨r, hr, rb, violation⟩ := bad T hT
        obtain ⟨inside, once⟩ := passes _ mixed r hr rb
        exact violation.elim (fun outside => outside inside) once
      exact ((Nat.pow_le_pow_left (by omega : p ≤ P + 1) _).trans
        (Nat.pow_le_pow_right (by omega : 0 < P + 1) (by omega : k + 1 ≤ J))).trans
        (le_max_right ..)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H3_R2.H3 := by
  rintro ⟨B, hB, boundary⟩ large levels
  obtain ⟨A, hA⟩ := bounded_exponent hB large levels
  refine ⟨A, ?_⟩
  intro n hn S hs _ _ e3 ha _ _ _ five _ _ _ _ _ _ _ simple _ _ _ card _
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have hb := boundary n S hn hs card five e3 ha simple
  exact hA _ ha (passing_set hn hB hs odd simple hb)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H3_R2_H3_R1
