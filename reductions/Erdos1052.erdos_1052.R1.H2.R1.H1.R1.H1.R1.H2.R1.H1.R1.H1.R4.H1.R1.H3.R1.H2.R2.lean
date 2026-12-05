import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H3_R1

/-!
The 3-adic balance bounds the sum of the multiplicity of 3 in the binary
exponent and the multiplicities of its prime factors congruent to 2 modulo 3.
The factorization of the binary exponent then leaves two tasks: bound its
prime support and bound the exponent of each fixed prime congruent to 1 modulo 3.
The divisor-chain lemmas are adapted from drdedge's merged R3 reduction of the
odd binary exponent. The exact balance and closure lemmas come from the ancestors.
-/

namespace ElevenExponentBudget

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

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

lemma seed_mod_three (d : ℕ) (hd : Odd d) : 2^d % 3 = 2 := by
  obtain ⟨j,rfl⟩ := hd
  rw [pow_succ, pow_mul]
  have h : Nat.ModEq 3 (2^2) 1 := by decide
  have t := h.pow j
  rw [one_pow] at t
  change (2^2)^j % 3 = 1 at t
  rw [Nat.mul_mod, t]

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

lemma core_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ 3 ∉ P ∧
      (2 ^ padicValNat 2 n + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * 3 ^ 11 * ∏ p ∈ P, p := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun hv =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hv⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by decide) hsimple
  rw [he, Nat.factorization_def _ Nat.prime_two] at E
  exact ⟨_, hP, by simp, E⟩

lemma multiplicity_budget {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P) (ha : Odd a)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    padicValNat 3 a + (a.primeFactorsList.filter (fun p => p % 3 = 2)).length ≤ 7 := by
  let R := ((2 ^ a + 1).primeFactors.filter (3 < ·)).filter (fun p => p % 3 = 2)
  have hK : ∀ p : ℕ, p.Prime → p ∣ 3 ^ 11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, seed, _, disjoint, square, _, ternary, _⟩ := facts hP hK E
  have simple : ∀ p : ℕ, p.Prime → 3 < p → ¬ p * p ∣ 2 ^ a + 1 := fun p hp h =>
    square p hp (by omega) (by simp; omega)
  have hcount := bad_factor_count a.primeFactorsList
    (by rwa [Nat.prod_primeFactorsList ha.pos.ne'])
    (by rw [Nat.prod_primeFactorsList ha.pos.ne']; exact simple)
  rw [Nat.prod_primeFactorsList ha.pos.ne'] at hcount
  change (a.primeFactorsList.filter (fun p => p % 3 = 2)).length ≤ R.card at hcount
  have hsub : R ⊆ P := by
    intro q hq
    obtain ⟨hmem, hq3⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
    exact seed q (Nat.prime_of_mem_primeFactors hmem) (by omega) (by simp; omega)
      (Nat.dvd_of_mem_primeFactors hmem)
  have h67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (by decide) (by decide)
  have h661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (by decide) (by decide)
  have h331 : 331 ∈ P := child 331 (by norm_num) (by decide) (by decide) 661 h661 (by decide)
  have h17 : 17 ∈ P := child 17 (by norm_num) (by decide) (by decide) 67 h67 (by decide)
  have h83 : 83 ∈ P := child 83 (by norm_num) (by decide) (by decide) 331 h331 (by decide)
  let T : Finset ℕ := {17, 83}
  have hT : T ⊆ P := by
    intro q hq
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  have hdis : Disjoint R T := by
    apply Finset.disjoint_left.mpr
    intro q hq hqT
    have hseed := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hqT
    rcases hqT with rfl | rfl
    · exact disjoint 17 (by norm_num) (by decide) (by decide) hseed 67 h67 (by decide)
    · exact disjoint 83 (by norm_num) (by decide) (by decide) hseed 331 h331 (by decide)
  have hR : 3 ^ R.card ∣ ∏ q ∈ R, (q + 1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    have := (Finset.mem_filter.mp hq).2
    change q % 3 = 2 at this
    omega
  have hprod : 3 ^ (R.card + 3) ∣ ∏ q ∈ P, (q + 1) := by
    rw [pow_add]
    have hu := mul_dvd_mul hR (show 3 ^ 3 ∣ ∏ q ∈ T, (q + 1) by decide)
    rw [← Finset.prod_union hdis] at hu
    exact hu.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.union_subset hsub hT))
  have hval : padicValNat 3 (2 ^ a + 1) = 1 + padicValNat 3 a := by
    simpa [padicValNat.self (by decide : 1 < 3)] using
      (padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1) (by decide : Odd 3) (by decide) (by decide) ha)
  have hseed : 3 ^ (1 + padicValNat 3 a) ∣ 2 ^ a + 1 := by
    rw [← hval]
    exact pow_padicValNat_dvd
  by_contra! hl
  have bound : 12 ≤ (1 + padicValNat 3 a) + (R.card + 3) := by omega
  have hlarge : 3 ^ ((1 + padicValNat 3 a) + (R.card + 3)) ∣
      (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ q ∈ P, (q + 1) := by
    rw [pow_add]
    exact mul_dvd_mul (hseed.trans (dvd_mul_right _ _)) hprod
  have h12 := (pow_dvd_pow 3 bound).trans hlarge
  have hrhs : 2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p =
      3 ^ 11 * (2 ^ (a + 1) * ∏ p ∈ P, p) := by ring
  rw [E, show (3 : ℕ) ^ 12 = 3 ^ 11 * 3 by decide, hrhs] at h12
  have h3 := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < (3 : ℕ) ^ 11) h12
  rcases Nat.prime_three.dvd_mul.mp h3 with h2 | hp
  · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h2)
  · obtain ⟨p, hmem, hdp⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hp
    exact h3P ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hmem).1).mp hdp ▸ hmem)

private lemma inert_count_le {q : ℕ} (hq : q % 3 = 2) (L : List ℕ) :
    L.count q ≤ (L.filter (fun p => p % 3 = 2)).length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    by_cases hp : p = q
    · subst p
      simpa [List.count_cons, hq] using Nat.succ_le_succ ih
    · by_cases he : p % 3 = 2 <;> simp [List.count_cons, hp, Ne.symm hp, he] <;> omega

lemma multiplicity_le_of_not_split {a q : ℕ} (hq : q.Prime) (hres : q % 3 ≠ 1)
    (budget : padicValNat 3 a + (a.primeFactorsList.filter (fun p => p % 3 = 2)).length ≤ 7) :
    a.factorization q ≤ 7 := by
  have hcases : q % 3 = 0 ∨ q % 3 = 2 := by omega
  rcases hcases with hm | hm
  · have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero hm)
    subst q
    rw [Nat.factorization_def _ Nat.prime_three]
    omega
  · rw [← Nat.primeFactorsList_count_eq]
    exact (inert_count_le hm _).trans (by omega)

end ElevenExponentBudget

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H3_R1_H2_R2

/-- A common bound for the primes dividing the binary exponent. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, let a := padicValNat 2 n; Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    a % 2 = 1 →
    262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      a % (2 * d) ≠ d) →
    a % 802 ≠ 401 →
    (∀ k ∈ ({419, 421, 433, 439, 449, 461, 467, 479, 499, 509, 523, 541, 557, 569, 577, 587, 607, 617, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 769, 773, 787, 797, 807, 809, 813, 821, 823, 853, 859, 877} ∪
      {881, 883, 887, 911, 919, 929, 933, 937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1041, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181, 1193, 1223, 1227, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1293, 1307} ∪
      {1319, 1327, 1329, 1345, 1355, 1361, 1367, 1399, 1427, 1439, 1451, 1461, 1481, 1483, 1487, 1493, 1499, 1509, 1511, 1523, 1555, 1559, 1565, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1713, 1721, 1733, 1735, 1759, 1765, 1779} ∪
      {1789, 1797, 1803, 1823, 1839, 1857, 1871, 1889, 1897, 1915, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2045, 2069, 2081, 2099, 2103, 2129, 2141, 2153, 2155, 2157, 2177, 2191, 2199, 2203, 2215, 2217, 2221, 2237, 2239, 2243, 2269, 2271} ∪
      {2273, 2285, 2293, 2333, 2339, 2341, 2347, 2357, 2381, 2383, 2393, 2399, 2429, 2435, 2441, 2447, 2471, 2477, 2503, 2517, 2543, 2549, 2571, 2579, 2589, 2605, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2721, 2735, 2741, 2753, 2817, 2819} ∪
      {2837, 2851, 2855, 2863, 2903, 2927, 2939, 2949, 2953, 2957, 2965, 2981, 2995, 3005, 3037, 3061, 3065, 3067, 3089, 3093, 3101, 3121, 3137, 3167, 3169, 3177, 3189, 3191, 3203, 3209, 3215} : Finset ℕ),
      a % (2 * k) ≠ 1 * k) →
    a.primeFactors.card ≤ 2 →
    a % 8 = 5 →
    (padicValNat 3 a +
      (a.primeFactorsList.filter (fun p => p % 3 = 2)).length ≤ 7) →
    ∀ q ∈ a.primeFactors, q ≤ B

/-- A bound for the multiplicity of each fixed prime congruent to 1 modulo 3. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ M : ℕ, ∀ n : ℕ, let a := padicValNat 2 n; Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    a % 2 = 1 →
    262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      a % (2 * d) ≠ d) →
    a % 802 ≠ 401 →
    (∀ k ∈ ({419, 421, 433, 439, 449, 461, 467, 479, 499, 509, 523, 541, 557, 569, 577, 587, 607, 617, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 769, 773, 787, 797, 807, 809, 813, 821, 823, 853, 859, 877} ∪
      {881, 883, 887, 911, 919, 929, 933, 937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1041, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181, 1193, 1223, 1227, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1293, 1307} ∪
      {1319, 1327, 1329, 1345, 1355, 1361, 1367, 1399, 1427, 1439, 1451, 1461, 1481, 1483, 1487, 1493, 1499, 1509, 1511, 1523, 1555, 1559, 1565, 1567, 1571, 1579, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1713, 1721, 1733, 1735, 1759, 1765, 1779} ∪
      {1789, 1797, 1803, 1823, 1839, 1857, 1871, 1889, 1897, 1915, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2045, 2069, 2081, 2099, 2103, 2129, 2141, 2153, 2155, 2157, 2177, 2191, 2199, 2203, 2215, 2217, 2221, 2237, 2239, 2243, 2269, 2271} ∪
      {2273, 2285, 2293, 2333, 2339, 2341, 2347, 2357, 2381, 2383, 2393, 2399, 2429, 2435, 2441, 2447, 2471, 2477, 2503, 2517, 2543, 2549, 2571, 2579, 2589, 2605, 2609, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2721, 2735, 2741, 2753, 2817, 2819} ∪
      {2837, 2851, 2855, 2863, 2903, 2927, 2939, 2949, 2953, 2957, 2965, 2981, 2995, 3005, 3037, 3061, 3065, 3067, 3089, 3093, 3101, 3121, 3137, 3167, 3169, 3177, 3189, 3191, 3203, 3209, 3215} : Finset ℕ),
      a % (2 * k) ≠ 1 * k) →
    a.primeFactors.card ≤ 2 →
    a % 8 = 5 →
    (padicValNat 3 a +
      (a.primeFactorsList.filter (fun p => p % 3 = 2)).length ≤ 7) →
    q.Prime → q % 3 = 1 → a.factorization q ≤ M

open ElevenExponentBudget (core_balance multiplicity_budget multiplicity_le_of_not_split)

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H3_R1.H2 := by
  intro supportBound multiplicityBound
  classical
  obtain ⟨B, hB⟩ := supportBound
  choose M hM using multiplicityBound
  refine ⟨∏ q ∈ Finset.range (B + 1), (q + 1) ^ max 7 (M q), ?_⟩
  intro n hn hs he ho lower small no401 sieve _inert support ha8
  let a := padicValNat 2 n
  have ha : Odd a := Nat.odd_iff.mpr ho
  obtain ⟨P, hP, h3, balance⟩ := core_balance hn hs he
  have budget := multiplicity_budget hP h3 ha balance
  have prime_bound : ∀ q ∈ a.primeFactors, q ≤ B :=
    hB n hn hs he ho lower small no401 sieve support ha8 budget
  have in_range : a.primeFactors ⊆ Finset.range (B + 1) := fun q hq =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (prime_bound q hq))
  have exp_bound {q : ℕ} (hq : q ∈ a.primeFactors) : a.factorization q ≤ max 7 (M q) := by
    have prime := Nat.prime_of_mem_primeFactors hq
    by_cases hres : q % 3 = 1
    · exact (hM q n hn hs he ho lower small no401 sieve support ha8 budget prime hres).trans
        (le_max_right _ _)
    · exact (multiplicity_le_of_not_split prime hres budget).trans
        (le_max_left _ _)
  change a ≤ _
  calc
    a = ∏ q ∈ a.primeFactors, q ^ a.factorization q := Nat.prod_primeFactors_pow_factorization ha.pos.ne'
    _ ≤ ∏ q ∈ a.primeFactors, (q + 1) ^ max 7 (M q) := by
      apply Finset.prod_le_prod'
      intro q hq
      exact (Nat.pow_le_pow_left (Nat.le_succ q) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos q) (exp_bound hq))
    _ ≤ ∏ q ∈ Finset.range (B + 1), (q + 1) ^ max 7 (M q) :=
      Finset.prod_le_prod_of_subset_of_one_le' in_range (fun q _ _ => Nat.one_le_pow _ _ (Nat.succ_pos q))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H3_R1_H2_R2
