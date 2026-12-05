import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2

/-!
Write a = v₂(n) = 2^k t with t odd. After the six forced primes are stripped,
let M count the remaining Mersenne primes. We prove τ(t) ≤ ω(2^a+1) ≤ M+8.
When 4 divides a, the upper bound improves to M+7.
The left inequality uses a separate cyclotomic factor for every divisor of t.
For the right inequality, a prime outside the Mersenne leaves and the eight
possible suppliers of 3 has a successor outside the seed. Different primes
have different successors by the stripped balance of @studer and the
unique-source lemma of @adammcarter.

The remaining estimates concern the number of Mersenne leaves, adjacent
divisor ratios at bounded divisor count, and the least prime of the seed at
bounded odd part. Each is a uniformity question about the original candidates.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R4 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R4

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one exists_prime_mod3)

/-- Each divisor of the odd part indexes a distinct prime of the squarefree seed. -/
theorem odd_part_divisor_count {k t : ℕ} (ht : Odd t)
    (sq : ∀ q, q.Prime → ¬ q*q ∣ 2^(2^k*t)+1) :
    t.divisors.card ≤ (2^(2^k*t)+1).primeFactors.card := by
  classical
  let x : ℕ := 2^(2^k)
  let D := (2*t).divisors \ t.divisors
  let F (d : ℕ) := ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs
  have ht0 : t ≠ 0 := by have := Nat.odd_iff.mp ht; omega
  have hx : 1 < x := Nat.one_lt_pow (by positivity) (by decide)
  have hD : t.divisors.card ≤ D.card := by
    apply Finset.card_le_card_of_injOn (fun d : ℕ => 2*d)
    · intro d hd
      refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors hd),by positivity⟩,?_⟩
      intro h
      have := (dvd_mul_right 2 d).trans (Nat.dvd_of_mem_divisors h)
      have := Nat.odd_iff.mp ht
      omega
    · intro a _ b _ h
      dsimp at h
      omega
  have hprod : ∏ d ∈ D, F d = 2^(2^k*t)+1 := by
    have poly := Polynomial.X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
      (dvd_mul_left t 2) (by positivity : 2*t ≠ 0)
    have ev := congrArg (Polynomial.eval (x:ℤ)) poly
    simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_one,Polynomial.eval_prod] at ev
    change ((x:ℤ)^t-1)*(∏ d ∈ D,(Polynomial.cyclotomic d ℤ).eval (x:ℤ)) =
      (x:ℤ)^(2*t)-1 at ev
    rw [Nat.mul_comm 2 t, pow_mul] at ev
    have xpos : (1:ℤ) < (x:ℤ)^t :=
      one_lt_pow₀ (by exact_mod_cast hx) ht0
    have val : ∏ d ∈ D,(Polynomial.cyclotomic d ℤ).eval (x:ℤ) = (x:ℤ)^t+1 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt xpos) : (x:ℤ)^t-1 ≠ 0)
      rw [ev]
      ring
    have mapped := congrArg Int.natAbsHom val
    rw [map_prod] at mapped
    change ∏ d ∈ D,F d = Int.natAbs ((x:ℤ)^t+1) at mapped
    rw [← Nat.cast_pow, ← Nat.cast_one (R:=ℤ), ← Nat.cast_add] at mapped
    change ∏ d ∈ D,F d = x^t+1 at mapped
    simpa [x,← pow_mul] using mapped
  have large (d : ℕ) (hd : d ∈ D) : 1 < F d := by
    obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hd
    have lo := Nat.pos_of_mem_divisors hin
    have ne : d ≠ 1 := by rintro rfl; exact hout (Nat.one_mem_divisors.mpr ht0)
    have eval := Polynomial.sub_one_lt_natAbs_cyclotomic_eval (n:=d) (q:=x) (by omega) (by omega)
    dsimp [F]
    omega
  apply hD.trans
  apply Finset.card_le_card_of_injOn (fun d => (F d).minFac)
  · intro d hd
    have hp := Nat.minFac_prime (ne_of_gt (large d hd))
    have dvd := (Nat.minFac_dvd (F d)).trans (Finset.dvd_prod_of_mem F hd)
    rw [hprod] at dvd
    exact Nat.mem_primeFactors.mpr ⟨hp,dvd,by positivity⟩
  · intro i hi j hj hij
    by_contra ne
    let q := (F i).minFac
    have qi : q ∣ F i := Nat.minFac_dvd _
    have qj : q ∣ F j := by change (F i).minFac ∣ F j; rw [show (F i).minFac = (F j).minFac from hij]; exact Nat.minFac_dvd _
    have sub : ({i,j} : Finset ℕ) ⊆ D := by simpa [Finset.insert_subset_iff] using And.intro (show i ∈ D from hi) (show j ∈ D from hj)
    have pair := Finset.prod_dvd_prod_of_subset _ _ F sub
    rw [Finset.prod_pair ne,hprod] at pair
    exact sq q (Nat.minFac_prime (ne_of_gt (large i hi))) ((mul_dvd_mul qi qj).trans pair)

/-- A bound on adjacent divisor ratios bounds the largest divisor exponentially in their count. -/
private theorem from_gaps {t B : ℕ} (ht : t ≠ 0) (hB : 1 ≤ B)
    (step : ∀ d ∈ t.divisors, 1 < d → ∃ e ∈ t.divisors, e < d ∧ d ≤ B*e) :
    t ≤ B^t.divisors.card := by
  have bound (d : ℕ) (hd : d ∈ t.divisors) :
      d ≤ B^(t.divisors.filter (· ≤ d)).card := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases small : d ≤ 1
      · exact small.trans (Nat.one_le_pow _ _ hB)
      obtain ⟨e,he,hed,hle⟩ := step d hd (by omega)
      have sub : t.divisors.filter (· ≤ e) ⊂ t.divisors.filter (· ≤ d) := by
        apply Finset.ssubset_iff_of_subset (Finset.monotone_filter_right _ (by omega : ∀ x ∈ t.divisors, x ≤ e → x ≤ d)) |>.mpr
        exact ⟨d,Finset.mem_filter.mpr ⟨hd,le_rfl⟩,by simp [hed.not_ge]⟩
      have hcard := Finset.card_lt_card sub
      calc
        d ≤ B*e := hle
        _ ≤ B*B^(t.divisors.filter (· ≤ e)).card := Nat.mul_le_mul_left _ (ih e hed he)
        _ = B^((t.divisors.filter (· ≤ e)).card+1) := (pow_succ' ..).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) hcard
  exact (bound t (Nat.mem_divisors.mpr ⟨dvd_rfl,ht⟩)).trans
    (Nat.pow_le_pow_right (by omega) (Finset.card_le_card (Finset.filter_subset ..)))

/-- In the stripped balance, each nonterminal prime uses a distinct prime outside the seed.
When four divides the exponent, a seed prime supplying three must either have a child
or consume at least two of the eight available factors of three. -/
theorem stripped_seed_prime_count {a : ℕ} {Q : Finset ℕ}
    (hp : ∀ p ∈ Q, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ Q)
    (ha : 0 < a) (even : a % 2 = 0)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p) :
    (∀ q, q.Prime → ¬ q*q ∣ 2^a+1) ∧
    (2^a+1).primeFactors.card ≤ (Q.filter (fun p => (p+1).primeFactors ⊆ {2})).card + (if 4 ∣ a then 7 else 8) := by
  classical
  have hk : ∀ c, Nat.Prime c → c ∣ 6561 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (e:=8) (by decide : Nat.Prime 3)
  obtain ⟨step,seed,unique,disjointSeed,square,_,_,_⟩ := facts hp hk E
  have hn2 : ¬ 2 ∣ 2^a+1 := by have := dvd_pow_self 2 ha.ne'; omega
  have exp : a = 2*(a/2) := by omega
  have hm : (2^a+1)%3 = 2 := by
    conv_lhs => rw [exp,pow_mul]
    rw [Nat.add_mod,Nat.pow_mod]
    norm_num
  have hn3 : ¬3 ∣ 2^a+1 := by omega
  have squarefree (q : ℕ) (hq : q.Prime) : ¬q*q ∣ 2^a+1 := by
    intro hd
    have d := (dvd_mul_right q q).trans hd
    apply square q hq (by rintro rfl; exact hn2 d) _ hd
    simpa using (show q ≠ 3 by rintro rfl; exact hn3 d)
  refine ⟨squarefree,?_⟩
  let R := (2^a+1).primeFactors
  let T := Q.filter (fun p => 3 ∣ p+1 ∧ (p+1).primeFactors ⊆ {2,3})
  let M := Q.filter (fun p => (p+1).primeFactors ⊆ {2})
  let U := Q \ (T ∪ M)
  have rsub : R ⊆ Q := by
    intro q hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    exact seed q (Nat.prime_of_mem_primeFactors hq) (by rintro rfl; exact hn2 hd)
      (by simpa using (show q ≠ 3 by rintro rfl; exact hn3 hd)) hd
  have budget : ¬ 3^9 ∣ ∏ p ∈ Q,(p+1) := by
    intro big
    have rhs := big.trans (dvd_mul_left (∏ p ∈ Q,(p+1)) ((2^a+1)*8192))
    rw [E,show 2^(a+1)*6561*(∏ p ∈ Q,p) = 3^8*(2^(a+1)*(∏ p ∈ Q,p)) by ring] at rhs
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.three_not_dvd_rhs hp h3
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3^8) (show 3^8*3 ∣ _ from rhs))
  have pay (S : Finset ℕ) (hS : S ⊆ T) : 3^S.card ∣ ∏ p ∈ S,(p+1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p h => (Finset.mem_filter.mp (hS h)).2.1)
  have cap (s : ℕ) (sd : 3^s ∣ ∏ p ∈ Q,(p+1)) : s ≤ 8 := by
    by_contra! h
    exact budget ((pow_dvd_pow 3 (by omega : 9 ≤ s)).trans sd)
  have small : T.card ≤ (if 4 ∣ a then 7 else 8) := by
    split
    · rename_i four
      obtain ⟨q,qp,qd,qr⟩ := exists_prime_mod3 _ hm
      have qmem := rsub (Nat.mem_primeFactors.mpr ⟨qp,qd,by positivity⟩)
      have q2 := (hp _ qmem).2
      have d3 : 3 ∣ q+1 := by omega
      by_cases qt : q ∈ T
      · have q4 : q % 4 = 1 := by
          have div : q ∣ (2^(a/2))^(2^1)+1 := by
            rw [← pow_mul,show a/2*2^1=a by omega]
            exact qd
          obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt qp q2 div
          omega
        have q5 : q ≠ 5 := by
          rintro rfl
          obtain ⟨v,hv⟩ := four
          have m5 : (2^a+1)%5=2 := by rw [hv,pow_mul,Nat.add_mod,Nat.pow_mod]; norm_num
          omega
        have six : 6 ∣ q+1 := by omega
        obtain ⟨v,hv⟩ := six
        have vn : v ≠ 1 := by omega
        obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd vn
        have rq : r ∣ q+1 := rd.trans (hv ▸ dvd_mul_left v 6)
        have rm := (Finset.mem_filter.mp qt).2.2 (Nat.mem_primeFactors.mpr ⟨rp,rq,by omega⟩)
        have r2 : r ≠ 2 := by rintro rfl; omega
        have r3 : r=3 := by simpa [r2] using rm
        have d9 : 9 ∣ q+1 := by subst r; omega
        have D := mul_dvd_mul d9 (pay (T.erase q) (Finset.erase_subset ..))
        rw [Finset.mul_prod_erase T (fun p => p+1) qt] at D
        have rank := Finset.card_erase_add_one qt
        have exp9 : 3^(T.card+1) = 9*3^(T.erase q).card := by
          rw [← rank,pow_succ,pow_succ]; ring
        have limit := cap (T.card+1) (exp9 ▸ D.trans
          (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ Q)))
        omega
      · have D := mul_dvd_mul d3 (pay T (by rfl))
        have sub : insert q T ⊆ Q := Finset.insert_subset qmem (Finset.filter_subset ..)
        have div := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) sub
        rw [Finset.prod_insert qt] at div
        have limit := cap (T.card+1) (pow_succ' 3 T.card ▸ D.trans div)
        omega
    · exact cap _ ((pay T (by rfl)).trans
        (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ Q)))
  have child (p : ℕ) (h : p ∈ U) : ∃ q ∈ Q \ R, q ∣ p+1 := by
    obtain ⟨pm,exc⟩ := Finset.mem_sdiff.mp h
    have notT : p ∉ T := fun d => exc (Finset.mem_union_left _ d)
    have notM : p ∉ M := fun d => exc (Finset.mem_union_right _ d)
    have ex : ∃ q ∈ (p+1).primeFactors, q ≠ 2 ∧ q ≠ 3 := by
      by_contra! all
      by_cases d3 : 3 ∣ p+1
      · apply notT (Finset.mem_filter.mpr ⟨pm,d3,?_⟩)
        intro r hr
        by_cases r2 : r=2
        · simp [r2]
        · simp [all r hr r2]
      · apply notM (Finset.mem_filter.mpr ⟨pm,?_⟩)
        intro r hr
        apply Finset.mem_singleton.mpr
        by_contra r2
        exact d3 (all r hr r2 ▸ Nat.dvd_of_mem_primeFactors hr)
    obtain ⟨q,qr,q2,qne⟩ := ex
    have qp := Nat.prime_of_mem_primeFactors qr
    have qd := Nat.dvd_of_mem_primeFactors qr
    have q3 : q ∉ ({3} : Finset ℕ) := by simpa using qne
    refine ⟨q,Finset.mem_sdiff.mpr ⟨step q qp q2 q3 p pm qd,?_⟩,qd⟩
    exact fun qr => disjointSeed q qp q2 q3 (Nat.dvd_of_mem_primeFactors qr) p pm qd
  have edgecount : U.card ≤ (Q \ R).card := by
    choose f fm fd using child
    apply Finset.card_le_card_of_injective (f:=fun p : U => (⟨f p.val p.property,fm _ _⟩ : ↥(Q \ R)))
    intro p v eq
    have same := congrArg Subtype.val eq
    change f p.val p.property = f v.val v.property at same
    let q := f p.val p.property
    have qm := (Finset.mem_sdiff.mp (fm p.val p.property)).1
    apply Subtype.ext
    exact unique q (hp _ qm).1 (hp _ qm).2
      (by simpa using (show q ≠ 3 by rintro h; exact h3 (h ▸ qm)))
      _ (Finset.mem_sdiff.mp p.property).1 _ (Finset.mem_sdiff.mp v.property).1
      (fd _ _) (by change f p.val p.property ∣ v.val+1; rw [same]; exact fd _ _)
  have cover := Finset.card_le_card_sdiff_add_card (s:=Q) (t:=T ∪ M)
  have union := Finset.card_union_le T M
  rw [Finset.card_sdiff_of_subset rsub] at edgecount
  have low := Finset.card_le_card rsub
  change R.card ≤ M.card + (if 4 ∣ a then 7 else 8)
  change Q.card ≤ U.card + (T ∪ M).card at cover
  omega

/-- Uniformly bound the number of remaining primes whose successor is a power of two. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({6, 15, 17, 19, 21, 41, 107, 113, 159, 166, 173, 178, 194, 200, 202, 206, 213, 214,
        218, 226, 227, 232, 233, 237, 239, 241, 248, 253, 254, 263, 267, 274, 278, 279, 283, 293,
        296, 298, 299, 301, 305, 309, 326, 327, 329, 331, 337, 341, 344, 365, 367, 373, 381, 382,
        386, 394, 395, 397, 398} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 1000^6 < padicValNat 2 n →
    (∀ d ∈ ({419, 421, 446, 454, 458, 461, 466, 499, 502, 509, 526, 536, 538, 541, 542, 554, 557, 562, 569, 577, 586, 607, 614, 617, 622, 626, 641, 659, 661, 662, 674, 683, 698, 712, 718, 727, 746, 751, 758, 766, 769, 773, 776, 778, 787, 794, 797, 807, 808, 809, 813, 818, 821, 823, 824, 838, 856, 862, 866, 877, 878, 881, 883, 887, 898, 904, 911, 914, 922, 933, 934, 937, 941, 947, 967, 971, 974, 977, 997, 998} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →

    padicValNat 2 n % 2 = 0 →
    let Q := ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))) \ ({7,17,67,83,331,661} : Finset ℕ)
    (Q.filter (fun p => (p+1).primeFactors ⊆ {2})).card ≤ A

/-- At bounded divisor count, successive divisors of the odd part have bounded ratio. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({6, 15, 17, 19, 21, 41, 107, 113, 159, 166, 173, 178, 194, 200, 202, 206, 213, 214,
        218, 226, 227, 232, 233, 237, 239, 241, 248, 253, 254, 263, 267, 274, 278, 279, 283, 293,
        296, 298, 299, 301, 305, 309, 326, 327, 329, 331, 337, 341, 344, 365, 367, 373, 381, 382,
        386, 394, 395, 397, 398} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 1000^6 < padicValNat 2 n →
    (∀ d ∈ ({419, 421, 446, 454, 458, 461, 466, 499, 502, 509, 526, 536, 538, 541, 542, 554, 557, 562, 569, 577, 586, 607, 614, 617, 622, 626, 641, 659, 661, 662, 674, 683, 698, 712, 718, 727, 746, 751, 758, 766, 769, 773, 776, 778, 787, 794, 797, 807, 808, 809, 813, 818, 821, 823, 824, 838, 856, 862, 866, 877, 878, 881, 883, 887, 898, 904, 911, 914, 922, 933, 934, 937, 941, 947, 967, 971, 974, 977, 997, 998} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →

    padicValNat 2 n % 2 = 0 →
    ∀ k t : ℕ, Odd t → padicValNat 2 n = 2^k*t → t.divisors.card ≤ K →
      ∀ d ∈ t.divisors, 1 < d → ∃ e ∈ t.divisors, e < d ∧ d ≤ A*e

/-- At bounded odd part, the power sum has a uniformly bounded least prime factor. -/
def H3 : Prop :=
  ∀ T : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({6, 15, 17, 19, 21, 41, 107, 113, 159, 166, 173, 178, 194, 200, 202, 206, 213, 214,
        218, 226, 227, 232, 233, 237, 239, 241, 248, 253, 254, 263, 267, 274, 278, 279, 283, 293,
        296, 298, 299, 301, 305, 309, 326, 327, 329, 331, 337, 341, 344, 365, 367, 373, 381, 382,
        386, 394, 395, 397, 398} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 1000^6 < padicValNat 2 n →
    (∀ d ∈ ({419, 421, 446, 454, 458, 461, 466, 499, 502, 509, 526, 536, 538, 541, 542, 554, 557, 562, 569, 577, 586, 607, 614, 617, 622, 626, 641, 659, 661, 662, 674, 683, 698, 712, 718, 727, 746, 751, 758, 766, 769, 773, 776, 778, 787, 794, 797, 807, 808, 809, 813, 818, 821, 823, 824, 838, 856, 862, 866, 877, 878, 881, 883, 887, 898, 904, 911, 914, 922, 933, 934, 937, 941, 947, 967, 971, 974, 977, 997, 998} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →

    padicValNat 2 n % 2 = 0 →
    ∀ k t : ℕ, Odd t → padicValNat 2 n = 2^k*t → t ≤ T →
      (2^(padicValNat 2 n)+1).minFac ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.H2 := by
  rintro ⟨M,hM⟩ gaps least
  obtain ⟨B,hB⟩ := gaps (M+8)
  let T := (max 1 B)^(M+8)
  obtain ⟨C,hC⟩ := least T
  refine ⟨C*T,?_⟩
  intro n hperfect hexc he old₁ old₂ old₃ hfive hlarge modular even
  have hn0 : n ≠ 0 := hperfect.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun hi =>
      hr3 ((hexc r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hi⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one hperfect h3pf (by norm_num) hs
  rw [he,ha] at E

  let P := ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)))
  let Q := P \ ({7,17,67,83,331,661} : Finset ℕ)
  have h3P : 3 ∉ P := by simp [P]
  obtain ⟨step,_,_,_,_,_,seed,_⟩ := facts hP
    (prime_dvd_prime_pow (e:=11) (by decide : Nat.Prime 3)) E
  have stripped := E1052Strip.strip_eleven (E1052Strip.forced_fixed step seed) E
  let a := padicValNat 2 n
  have hap : 0 < a := by dsimp [a]; omega
  obtain ⟨hsq,hr⟩ := stripped_seed_prime_count (Q:=Q) (fun p h => hP p (Finset.sdiff_subset h))
    (fun h => h3P (Finset.sdiff_subset h)) hap even stripped
  obtain ⟨k,t,ht,eq⟩ := Nat.exists_eq_two_pow_mul_odd hap.ne'
  have count := odd_part_divisor_count ht (eq ▸ hsq)
  rw [← eq] at count
  have leaves := hM n hperfect hexc he old₁ old₂ old₃ hfive hlarge modular even
  change (Q.filter (fun p => (p+1).primeFactors ⊆ {2})).card ≤ M at leaves
  have addle : (if 4 ∣ a then 7 else 8) ≤ 8 := by split <;> decide
  have cap : t.divisors.card ≤ M+8 := count.trans (hr.trans (Nat.add_le_add leaves addle))
  have gap := hB n hperfect hexc he old₁ old₂ old₃ hfive hlarge modular even k t ht eq cap
  have oddBound : t ≤ T := by
    have bound := from_gaps (t:=t) (B:=max 1 B) (by have := Nat.odd_iff.mp ht; omega)
      (le_max_left _ _) (by
        intro d hd hd1
        obtain ⟨e,he,hed,hde⟩ := gap d hd hd1
        exact ⟨e,he,hed,hde.trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩)
    exact bound.trans (Nat.pow_le_pow_right (by omega) cap)
  have hc := hC n hperfect hexc he old₁ old₂ old₃ hfive hlarge modular even k t ht eq oddBound
  let q := (2^a+1).minFac
  have hq : q.Prime := Nat.minFac_prime (Nat.ne_of_gt (Nat.lt_add_of_pos_left (by positivity : 0 < 2^a)))
  have hd : q ∣ 2^a+1 := Nat.minFac_dvd _
  have q2 : q ≠ 2 := by rintro e; rw [e] at hd; have := dvd_pow_self 2 hap.ne'; omega
  rw [eq,Nat.mul_comm (2^k) t,pow_mul] at hd
  obtain ⟨j,heq⟩ := Nat.pow_pow_add_primeFactors_one_lt hq q2 hd
  have jpos : 0 < j := by
    by_contra! hz
    have := hq.two_le
    simp [Nat.eq_zero_of_le_zero hz] at heq
    omega
  have dyadic : 2^k ≤ q := by
    have hstep := Nat.le_mul_of_pos_left (2^(k+1)) jpos
    have mono := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ k)
    omega
  change a ≤ C*T
  rw [eq]
  exact Nat.mul_le_mul (dyadic.trans hc) oddBound

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R4
