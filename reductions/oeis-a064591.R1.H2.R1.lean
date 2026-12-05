import OMAReductions.R_oeis_a064591_R1
import Mathlib

/-!
# Prime squares in a nonunitary-perfect integer

A prime p divides both d and n/d precisely on the divisor block p times the
divisors of n/p². The intersections of these blocks yield an inclusion-exclusion
formula using only ordinary divisor sums. With one squared prime the
classification is proved here. With two there is an explicit three-term test,
and any solution there is even and has a third distinct prime divisor. The final equivalence identifies the
two remaining arithmetic questions.

The definition and the even perfect family are from the parent reduction.
For background see Ligh and Wall, "Functions of nonunitary divisors" (1987),
and Hagis, "Odd nonunitary perfect numbers" (1990). The parallel MathOverflow
reduction #90581 treats numbers whose odd part is squarefree. The exclusion of
numbers supported on 2 and one odd prime was previously observed in the
2024 answer https://mathoverflow.net/a/463487. Here it follows directly from
the two-block identity after clearing a geometric denominator.
-/

namespace OMA.R_oeis_a064591_R1_H2_R1

open Finset ArithmeticFunction OMA.S_oeis_a064591

/-- A common prime factor of both sides of a divisor pair occurs squared in n. -/
theorem common_square {n d p : ℕ} (hd : d ∣ n) (h1 : p ∣ d) (h2 : p ∣ n/d) :
    p*p ∣ n := by
  have h := Nat.mul_dvd_mul h1 h2
  rwa [Nat.mul_div_cancel' hd] at h

/-- Scaling by p enumerates exactly the divisor pairs with p on both sides. -/
theorem divisor_block {p m : ℕ} (hp : 0 < p) (hm : 0 < m) :
    (p*p*m).divisors.filter (fun d => p ∣ d ∧ p ∣ (p*p*m)/d) =
      m.divisors.image (p*·) := by
  ext d
  constructor
  · intro hd
    obtain ⟨hd,⟨t,ht⟩,⟨s,hs⟩⟩ := mem_filter.mp hd
    have dd := (Nat.mem_divisors.mp hd).1
    have fact : p*p*m = (p*t)*(p*s) := by rw [← ht,← hs,Nat.mul_div_cancel' dd]
    have mt : m = t*s := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp hp)
      calc p*p*m = (p*t)*(p*s) := fact
           _ = p*p*(t*s) := by ring
    exact mem_image.mpr ⟨t,Nat.mem_divisors.mpr ⟨⟨s,mt⟩,hm.ne'⟩,ht.symm⟩
  · intro hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    obtain ⟨s,hs⟩ := (Nat.mem_divisors.mp ht).1
    have tp := Nat.pos_of_mem_divisors ht
    have prod : p*p*m=(p*t)*(p*s) := by rw [hs]; ring
    apply mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨⟨p*s,prod⟩,by positivity⟩,dvd_mul_right _ _,?_⟩
    rw [prod,Nat.mul_div_cancel_left _ (Nat.mul_pos hp tp)]
    exact dvd_mul_right _ _

theorem block_sum {p m : ℕ} (hp : 0 < p) (hm : 0 < m) :
    (∑ d ∈ (p*p*m).divisors.filter (fun d => p ∣ d ∧ p ∣ (p*p*m)/d), d) =
      p * sigma 1 m := by
  rw [divisor_block hp hm,sum_image (by
    intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hp h),sigma_one_apply,mul_sum]

theorem square_witness {n : ℕ} (h : IsNonunitaryPerfect n) :
    ∃ p : ℕ, p.Prime ∧ p*p ∣ n := by
  have pos : 0 < ∑ d ∈ n.divisors.filter (fun d => 1 < Nat.gcd d (n/d)), d :=
    calc 0 < n := h.1
         _ = nonunitarySigma n := h.2.symm
  obtain ⟨d,hd,_⟩ := Finset.sum_pos_iff_of_nonneg (f:=fun d : ℕ => d) (by simp) |>.mp pos
  obtain ⟨mem,gt⟩ := mem_filter.mp hd
  obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd d (n/d) ≠ 1)
  exact ⟨p,hp,common_square (Nat.mem_divisors.mp mem).1 (hg.trans (Nat.gcd_dvd_left _ _))
    (hg.trans (Nat.gcd_dvd_right _ _))⟩

/-- With one repeated prime the nonunitary sum becomes an ordinary divisor sum. -/
theorem only_square_sum {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (only : ∀ q : ℕ, q.Prime → q*q ∣ p*p*m → q=p) :
    nonunitarySigma (p*p*m) = p * sigma 1 m := by
  have eq : (p*p*m).divisors.filter (fun d => 1 < Nat.gcd d (p*p*m/d)) =
      (p*p*m).divisors.filter (fun d => p ∣ d ∧ p ∣ p*p*m/d) := by
    apply filter_congr
    intro d hd
    constructor
    · intro gt
      obtain ⟨q,hq,hg⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd d (p*p*m/d) ≠ 1)
      have qd := hg.trans (Nat.gcd_dvd_left _ _)
      have qd' := hg.trans (Nat.gcd_dvd_right _ _)
      have := only q hq (common_square (Nat.mem_divisors.mp hd).1 qd qd')
      subst q
      exact ⟨qd,qd'⟩
    · rintro ⟨h1,h2⟩
      have dg : p ∣ Nat.gcd d (p*p*m/d) := Nat.dvd_gcd h1 h2
      exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_mem_divisors hd)) dg)
  rw [nonunitarySigma,eq,block_sum hp.pos hm]

theorem prime_sigma {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  simp [sigma_one_apply,hp.divisors,hp.ne_one.symm,add_comm]

/-- Each odd prime factor appearing once contributes an even divisor sum. -/
theorem odd_squarefree_sigma_even {t : ℕ} (ho : Odd t) (hs : Squarefree t) (hn : t ≠ 1) :
    2 ∣ sigma 1 t := by
  obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd hn
  have po : Odd p := hp.odd_of_ne_two (by rintro rfl; exact ho.not_two_dvd_nat (dvd_mul_right _ _))
  obtain ⟨a,ha⟩ := po
  rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hs),prime_sigma hp]
  exact dvd_mul_of_dvd_left (show 2 ∣ p+1 from ⟨a+1,by omega⟩) _

theorem odd_squarefree_one_or_prime {t : ℕ} (ho : Odd t) (hs : Squarefree t)
    (ht : ¬ 4 ∣ sigma 1 t) : t=1 ∨ t.Prime := by
  by_cases h : t=1
  · exact Or.inl h
  right
  obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd h
  by_cases hk : k=1
  · simpa [hk] using hp
  exfalso
  have ⟨po,ko⟩ := Nat.odd_mul.mp ho
  obtain ⟨a,ha⟩ := po
  have pd : 2 ∣ p+1 := ⟨a+1,by omega⟩
  have kd := odd_squarefree_sigma_even ko hs.of_mul_right hk
  apply ht
  rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hs),prime_sigma hp]
  exact Nat.mul_dvd_mul pd kd

/-- A squarefree integer with at most one factor of two in its divisor sum
has at most the primes 2 and one odd prime. Its abundancy is at most two. -/
theorem squarefree_sigma_budget {t : ℕ} (hs : Squarefree t) (ht : ¬ 4 ∣ sigma 1 t) :
    sigma 1 t ≤ 2*t := by
  rcases Nat.even_or_odd t with he | ho
  · obtain ⟨s,rfl⟩ := even_iff_two_dvd.mp he
    have cop := Nat.coprime_of_squarefree_mul hs
    have so : Odd s := Nat.odd_iff.mpr (by
      have h := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mp cop
      omega)
    have prod : sigma 1 (2*s) = 3*sigma 1 s := by
      rw [isMultiplicative_sigma.map_mul_of_coprime cop,prime_sigma Nat.prime_two]
    have s4 : ¬ 4 ∣ sigma 1 s := by
      intro d
      exact ht (prod ▸ dvd_mul_of_dvd_right d 3)
    rw [prod]
    rcases odd_squarefree_one_or_prime so hs.of_mul_right s4 with rfl | sp
    · simp
    · rw [prime_sigma sp]
      have h2 : s ≠ 2 := by rintro rfl; exact so.not_two_dvd_nat (by decide)
      have := sp.two_le
      omega
  · rcases odd_squarefree_one_or_prime ho hs ht with rfl | tp
    · simp
    · rw [prime_sigma tp]
      have := tp.two_le
      omega

theorem odd_power_sigma_lt {p : ℕ} (hp : p.Prime) (hn : p ≠ 2) (j : ℕ) :
    2 * sigma 1 (p^j) < p^(j+1) := by
  have p3 : 3 ≤ p := by have := hp.two_le; omega
  induction j with
  | zero => simpa using (show 2 < p by omega)
  | succ j ih =>
      have next : sigma 1 (p^(j+1)) = sigma 1 (p^j) + p^(j+1) := by
        rw [sigma_one_apply_prime_pow hp,sigma_one_apply_prime_pow hp,sum_range_succ]
      rw [next,pow_succ p (j+1)]
      calc 2 * (sigma 1 (p^j) + p^(j+1)) < 3 * p^(j+1) := by omega
           _ ≤ p^(j+1)*p := by rw [mul_comm (p^(j+1))]; exact Nat.mul_le_mul_right _ p3

/-- Removing the square of a unique odd repeated prime cannot leave
a p-fold perfect number. -/
theorem odd_multiperfect_impossible {p j t : ℕ} (hp : p.Prime) (hn : p ≠ 2)
    (cop : p.Coprime t) (hs : Squarefree t) : sigma 1 (p^j*t) ≠ p*(p^j*t) := by
  intro eq
  rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_left j)] at eq
  have mul : p*(p^j*t) = p^(j+1)*t := by ring
  rw [mul] at eq
  have cp : Nat.Coprime 4 (p^(j+1)) := by
    have h := (hp.odd_of_ne_two hn).coprime_two_left
    exact (h.pow_left 2).pow_right (j+1)
  have not4 : ¬ 4 ∣ sigma 1 t := by
    intro h
    have d : 4 ∣ p^(j+1)*t := eq ▸ dvd_mul_of_dvd_right h _
    exact (Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two) (cp.dvd_of_dvd_mul_left d)
  have budget := squarefree_sigma_budget hs not4
  have small := odd_power_sigma_lt hp hn j
  have tp : 0 < t := Nat.pos_of_ne_zero hs.ne_zero
  have contradiction : sigma 1 (p^j)*sigma 1 t < p^(j+1)*t :=
    calc sigma 1 (p^j)*sigma 1 t ≤ sigma 1 (p^j)*(2*t) := Nat.mul_le_mul_left _ budget
         _ = (2*sigma 1 (p^j))*t := by ring
         _ < p^(j+1)*t := Nat.mul_lt_mul_of_pos_right small tp
  omega

/-- Classification on the entire stratum with a single squared prime divisor. -/
theorem unique_repeated_classification {n p : ℕ} (h : IsNonunitaryPerfect n)
    (hp : p.Prime) (hd : p*p ∣ n)
    (only : ∀ q : ℕ, q.Prime → q*q ∣ n → q=p) :
    p=2 ∧ ∃ m : ℕ, Even m ∧ m.Perfect ∧ n=4*m := by
  obtain ⟨m,rfl⟩ := hd
  have hm : 0 < m := by by_contra! z; have := h.1; simp [show m=0 by omega] at this
  have sig : sigma 1 m = p*m := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc p * sigma 1 m = nonunitarySigma (p*p*m) := (only_square_sum hp hm only).symm
         _ = p*p*m := h.2
         _ = p*(p*m) := by ring
  by_cases eq : p=2
  · subst p
    have perf : m.Perfect := (Nat.perfect_iff_sum_divisors_eq_two_mul hm).mpr
      (by simpa [sigma_one_apply] using sig)
    have he : Even m := by
      rcases Nat.even_or_odd m with even | odd
      · exact even
      · exact (A064591Reciprocals.odd_perfect_counterexample odd perf h).elim
    exact ⟨rfl,m,he,perf,rfl⟩
  · let t := ordCompl[p] m
    have mt : p^(m.factorization p)*t=m := Nat.ordProj_mul_ordCompl_eq_self m p
    have cop : p.Coprime t := Nat.coprime_ordCompl hp hm.ne'
    have sf : Squarefree t := by
      refine Nat.squarefree_iff_prime_squarefree.mpr ?_
      intro q hq hqt
      have qt : q*q ∣ p*p*m :=
        hqt.trans ((Nat.ordCompl_dvd m p).trans (dvd_mul_left m (p*p)))
      have qp := only q hq qt
      subst q
      exact (hp.coprime_iff_not_dvd.mp cop) ((dvd_mul_right p p).trans hqt)
    exact (odd_multiperfect_impossible (j:=m.factorization p) hp eq cop sf (by simpa [mt] using sig)).elim

/-- A prime block lies among the nonunitary divisors. -/
theorem block_subset {p n : ℕ} (hp : p.Prime) :
    n.divisors.filter (fun d => p ∣ d ∧ p ∣ n/d) ⊆
      n.divisors.filter (fun d => 1 < Nat.gcd d (n/d)) := by
  intro d mem
  obtain ⟨hd,h1,h2⟩ := mem_filter.mp mem
  have h := Nat.dvd_gcd h1 h2
  exact mem_filter.mpr ⟨hd,hp.one_lt.trans_le
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_mem_divisors hd)) h)⟩

/-- If 4m has a repeated odd prime q, its nonunitary sum exceeds 2σ(m)
by at least q, since q is an additional divisor outside the block of 2. -/
theorem extra_odd_prime {m q : ℕ} (hm : 0 < m) (hq : q.Prime) (hn : q ≠ 2)
    (hs : q*q ∣ 4*m) : q + 2*sigma 1 m ≤ nonunitarySigma (4*m) := by
  let A := (4*m).divisors.filter (fun d => 2 ∣ d ∧ 2 ∣ 4*m/d)
  let B := (4*m).divisors.filter (fun d => 1 < Nat.gcd d (4*m/d))
  have qB : q ∈ B := by
    obtain ⟨k,hk⟩ := hs
    have eq : 4*m=q*(q*k) := by rw [hk]; ring
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨q*k,eq⟩,by positivity⟩,?_⟩
    rw [eq,Nat.mul_div_cancel_left _ hq.pos,Nat.gcd_eq_left (dvd_mul_right _ _)]
    exact hq.one_lt
  have qA : q ∉ A := fun mem => (hq.odd_of_ne_two hn).not_two_dvd_nat (mem_filter.mp mem).2.1
  have sub : insert q A ⊆ B := insert_subset qB (block_subset Nat.prime_two)
  calc q + 2*sigma 1 m = q + ∑ d ∈ A,d := by rw [← block_sum (p:=2) (by decide) hm]
       _ = ∑ d ∈ insert q A,d := by rw [sum_insert qA]
       _ ≤ ∑ d ∈ B,d := sum_le_sum_of_subset_of_nonneg sub (by intros; omega)

theorem known_family_no_odd_square {m q : ℕ} (he : Even m) (hp : m.Perfect)
    (hq : q.Prime) (hn : q ≠ 2) : ¬ q*q ∣ 4*m := by
  intro hs
  have h4 := A064591Reciprocals.four_even_perfect he hp
  have smaller := extra_odd_prime hp.2 hq hn hs
  have sig : sigma 1 m = 2*m := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hp.2).mp hp
  rw [h4.2,sig] at smaller
  have := hq.pos
  omega

/-- Each prime dividing both members of a divisor pair covers one block. -/
theorem all_blocks {n : ℕ} (hn : 0 < n) :
    n.divisors.filter (fun d => 1 < Nat.gcd d (n/d)) =
      (n.primeFactors.filter (fun p => p*p ∣ n)).biUnion
        (fun p => n.divisors.filter (fun d => p ∣ d ∧ p ∣ n/d)) := by
  ext d
  constructor
  · intro h
    obtain ⟨hd,gt⟩ := mem_filter.mp h
    obtain ⟨p,hp,pg⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd d (n/d) ≠ 1)
    have pd := pg.trans (Nat.gcd_dvd_left _ _)
    have pc := pg.trans (Nat.gcd_dvd_right _ _)
    have dn := (Nat.mem_divisors.mp hd).1
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,pd.trans dn,hn.ne'⟩,
      common_square dn pd pc⟩,mem_filter.mpr ⟨hd,pd,pc⟩⟩
  · intro h
    obtain ⟨p,hp,hd⟩ := mem_biUnion.mp h
    exact block_subset (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1) hd

/-- Intersecting blocks amounts to multiplying their distinct primes. -/
theorem intersect_prime_blocks (n : ℕ) {T : Finset ℕ} (hne : T.Nonempty)
    (prime : ∀ p ∈ T, Nat.Prime p) :
    T.inf' hne (fun p => n.divisors.filter (fun d => p ∣ d ∧ p ∣ n/d)) =
      n.divisors.filter (fun d => (∏ p ∈ T,p) ∣ d ∧ (∏ p ∈ T,p) ∣ n/d) := by
  ext d
  rw [mem_inf',mem_filter]
  constructor
  · intro h
    obtain ⟨r,hr⟩ := hne
    refine ⟨(mem_filter.mp (h r hr)).1,?_,?_⟩
    · exact T.prod_primes_dvd d (fun p hp => (prime p hp).prime) fun p hp => (mem_filter.mp (h p hp)).2.1
    · exact T.prod_primes_dvd (n/d) (fun p hp => (prime p hp).prime) fun p hp => (mem_filter.mp (h p hp)).2.2
  · rintro ⟨hd,h1,h2⟩ p hp
    have dv : p ∣ ∏ i ∈ T,i := dvd_prod_of_mem (fun i : ℕ => i) hp
    exact mem_filter.mpr ⟨hd,dv.trans h1,dv.trans h2⟩

theorem product_of_squares {n : ℕ} {T : Finset ℕ}
    (prime : ∀ p ∈ T, Nat.Prime p) (squares : ∀ p ∈ T,p*p ∣ n) :
    (∏ p ∈ T,p) * (∏ p ∈ T,p) ∣ n := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_dvd_of_isRelPrime _ squares
  intro p hp q hq ne
  have cp : p.Coprime q := (Nat.coprime_primes (prime p hp) (prime q hq)).mpr ne
  exact Nat.coprime_iff_isRelPrime.mp (by simpa [pow_two] using (cp.pow_left 2).pow_right 2)

/-- Exact inclusion-exclusion formula, entirely in terms of the ordinary
divisor sums of the quotients n/r² for squarefree products r. -/
theorem inclusion_formula {n : ℕ} (hn : 0 < n) :
    let S := n.primeFactors.filter (fun p => p*p ∣ n)
    (nonunitarySigma n : ℤ) =
      ∑ T : S.powerset.filter (·.Nonempty),
        let r := ∏ p ∈ T.1,p
        (-1:ℤ)^(T.1.card+1) * (r * sigma 1 (n/(r*r)) : ℕ) := by
  dsimp only
  let S := n.primeFactors.filter (fun p => p*p ∣ n)
  let B (p : ℕ) := n.divisors.filter (fun d => p ∣ d ∧ p ∣ n/d)
  calc (nonunitarySigma n : ℤ) = ∑ d ∈ S.biUnion B,(d:ℤ) := by
         rw [nonunitarySigma,Nat.cast_sum,all_blocks hn]
       _ = ∑ T : S.powerset.filter (·.Nonempty),
           (-1:ℤ)^(T.1.card+1) • ∑ d ∈ T.1.inf' (mem_filter.mp T.2).2 B,(d:ℤ) :=
         inclusion_exclusion_sum_biUnion S B (fun d => (d:ℤ))
       _ = _ := by
         apply sum_congr rfl
         intro T _
         let r := ∏ p ∈ T.1,p
         have sub : T.1 ⊆ S := mem_powerset.mp (mem_filter.mp T.2).1
         have primes : ∀ p ∈ T.1, Nat.Prime p :=
           fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp (sub hp)).1
         have square := product_of_squares primes (fun p hp => (mem_filter.mp (sub hp)).2)
         have rp : 0 < r := Finset.prod_pos (fun p hp => (primes p hp).pos)
         change r*r ∣ n at square
         obtain ⟨m,hm⟩ := square
         have mp : 0 < m := by by_contra! z; simp [show m=0 by omega] at hm; omega
         have reduced : n/(r*r)=m := by rw [hm,Nat.mul_div_cancel_left _ (Nat.mul_pos rp rp)]
         have blocks := intersect_prime_blocks n (mem_filter.mp T.2).2 primes
         have value : (∑ d ∈ T.1.inf' (mem_filter.mp T.2).2 B,d) = r*sigma 1 m := by
           change (∑ d ∈ T.1.inf' _ (fun p => n.divisors.filter (fun d => p ∣ d ∧ p ∣ n/d)),d) = _
           rw [blocks]
           change (∑ d ∈ n.divisors.filter (fun d => r ∣ d ∧ r ∣ n/d),d) = _
           rw [hm]
           exact block_sum rp mp
         change (-1:ℤ)^(T.1.card+1) • _ = (-1:ℤ)^(T.1.card+1) * (r*sigma 1 (n/(r*r)) : ℕ)
         rw [reduced,zsmul_eq_mul,← Nat.cast_sum,value]
         simp

/-- Including two prime blocks and subtracting their common block gives a
lower bound in general, and the exact nonunitary sum if they cover all
squared primes. -/
theorem pair_blocks {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (neq : p ≠ q) (hm : 0 < m) :
    let n := (p*q)*(p*q)*m
    let ordinary := p*sigma 1 (q*q*m) + q*sigma 1 (p*p*m)
    ordinary ≤ nonunitarySigma n + p*q*sigma 1 m ∧
    ((∀ r : ℕ, r.Prime → r*r ∣ n → r=p ∨ r=q) →
      nonunitarySigma n + p*q*sigma 1 m = ordinary) := by
  dsimp only
  let n := (p*q)*(p*q)*m
  let F (r : ℕ) := n.divisors.filter (fun d => r ∣ d ∧ r ∣ n/d)
  let B := n.divisors.filter (fun d => 1 < Nat.gcd d (n/d))
  have cp := (Nat.coprime_primes hp hq).mpr neq
  have both : F p ∩ F q = F (p*q) := by
    ext d
    simp only [F,mem_inter,mem_filter]
    constructor
    · rintro ⟨⟨hd,pd,pc⟩,⟨_,qd,qc⟩⟩
      exact ⟨hd,cp.mul_dvd_of_dvd_of_dvd pd qd,cp.mul_dvd_of_dvd_of_dvd pc qc⟩
    · rintro ⟨hd,dd,dc⟩
      exact ⟨⟨hd,(dvd_mul_right p q).trans dd,(dvd_mul_right p q).trans dc⟩,
             ⟨hd,(dvd_mul_left q p).trans dd,(dvd_mul_left q p).trans dc⟩⟩
  have value {r k : ℕ} (rp : 0 < r) (kp : 0 < k) (eq : n=r*r*k) :
      (∑ d ∈ F r,d) = r*sigma 1 k := by
    dsimp only [F]
    rw [eq]
    exact block_sum rp kp
  have pp := hp.pos
  have qp := hq.pos
  have line := sum_union_inter (s₁:=F p) (s₂:=F q) (f:=fun d : ℕ => d)
  rw [both,value (r:=p*q) (Nat.mul_pos pp qp) hm rfl,
    value (r:=p) (k:=q*q*m) pp (by positivity) (by dsimp [n]; ring),
    value (r:=q) (k:=p*p*m) qp (by positivity) (by dsimp [n]; ring)] at line
  have sub : F p ∪ F q ⊆ B := union_subset (block_subset hp) (block_subset hq)
  constructor
  · have lower : (∑ d ∈ F p ∪ F q,d) ≤ nonunitarySigma n :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
    rw [← line]
    exact Nat.add_le_add_right lower _
  · intro cover
    have equal : F p ∪ F q = B := by
      apply Subset.antisymm sub
      intro d hd
      obtain ⟨mem,gt⟩ := mem_filter.mp hd
      obtain ⟨r,hr,rg⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd d (n/d) ≠ 1)
      have rd := rg.trans (Nat.gcd_dvd_left _ _)
      have rc := rg.trans (Nat.gcd_dvd_right _ _)
      rcases cover r hr (common_square (Nat.mem_divisors.mp mem).1 rd rc) with rfl | rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨mem,rd,rc⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem,rd,rc⟩)
    rwa [equal] at line

/-- For any two distinct prime squares in a positive n this gives an
integral parameter m with n=(pq)²m, without a coprimality condition on m. -/
theorem pair_parameter {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (pd : p*p ∣ n) (qd : q*q ∣ n) :
    ∃ m : ℕ, 0 < m ∧ n = (p*q)*(p*q)*m := by
  have cp := (Nat.coprime_primes hp hq).mpr ne
  have cp2 : (p*p).Coprime (q*q) := by simpa only [pow_two] using (cp.pow_left 2).pow_right 2
  obtain ⟨m,hm⟩ := cp2.mul_dvd_of_dvd_of_dvd pd qd
  refine ⟨m,?_,?_⟩
  · by_contra! h
    simp [show m=0 by omega] at hm
    omega
  · rw [hm]
    ring

/-- For odd n off the squares, divisor complementation pairs the
nonunitary divisors into pairs of odd integers. -/
theorem odd_nonunitary_square {n : ℕ} (ho : Odd n) (h : IsNonunitaryPerfect n) :
    IsSquare n := by
  by_contra ns
  let B := n.divisors.filter (fun d => 1 < Nat.gcd d (n/d))
  have swap {d : ℕ} (hd : d ∈ B) : n/(n/d) = d := by
    have dn := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    have pos : 0 < n/d := Nat.div_pos (Nat.le_of_dvd h.1 dn) (Nat.pos_of_mem_divisors (mem_filter.mp hd).1)
    calc n/(n/d) = ((n/d)*d)/(n/d) := congrArg (fun k => k/(n/d)) (Nat.div_mul_cancel dn).symm
         _ = d := Nat.mul_div_cancel_left _ pos
  have closed {d : ℕ} (hd : d ∈ B) : n/d ∈ B := by
    obtain ⟨dd,gt⟩ := mem_filter.mp hd
    apply mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp dd).1,h.1.ne'⟩,?_⟩
    rwa [swap hd,Nat.gcd_comm]
  have odd_val {d : ℕ} (hd : d ∈ B) : (d : ZMod 2) = 1 :=
    (Odd.of_dvd_nat ho (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)).natCast_zmod_two
  have sum0 : (∑ d ∈ B,(d : ZMod 2)) = 0 := by
    apply sum_involution (fun d _ => n/d)
    · intro d hd
      rw [odd_val hd,odd_val (closed hd)]
      decide
    · intro d hd _ fixed
      apply ns
      exact ⟨d,by simpa [fixed] using (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)).symm⟩
    · exact fun d hd => closed hd
    · exact fun d hd => swap hd
  have even : Even n := by
    rw [← h.2,← ZMod.natCast_eq_zero_iff_even,nonunitarySigma,Nat.cast_sum]
    exact sum0
  exact (Nat.not_even_iff_odd.mpr ho) even

/-- A nonunitary-perfect integer has ordinary divisor sum at least 2n,
since n itself is outside its nonunitary divisor set. -/
theorem ordinary_abundance {n : ℕ} (h : IsNonunitaryPerfect n) : 2*n ≤ sigma 1 n := by
  let B := n.divisors.filter (fun d => 1 < Nat.gcd d (n/d))
  have outside : n ∉ B := by simp [B,Nat.div_self h.1]
  have sub : insert n B ⊆ n.divisors := insert_subset (Nat.mem_divisors_self n h.1.ne') (filter_subset _ _)
  calc 2*n = n + ∑ d ∈ B,d := by change 2*n = n + nonunitarySigma n; rw [h.2]; omega
       _ = ∑ d ∈ insert n B,d := by rw [sum_insert outside]
       _ ≤ sigma 1 n := by rw [sigma_one_apply]; exact sum_le_sum_of_subset_of_nonneg sub (by intros; omega)

/-- For p ≥ a+1 finite geometric sums have abundancy strictly less than (a+1)/a. -/
theorem power_abundancy {p a : ℕ} (hp : p.Prime) (ha : a+1 ≤ p) (j : ℕ) :
    a*sigma 1 (p^j) < (a+1)*p^j := by
  induction j with
  | zero => simp
  | succ j ih =>
      have next : sigma 1 (p^(j+1)) = sigma 1 (p^j)+p^(j+1) := by
        rw [sigma_one_apply_prime_pow hp,sigma_one_apply_prime_pow hp,sum_range_succ]
      have le : (a+1)*p^j ≤ p^(j+1) := by rw [pow_succ]; simpa [mul_comm] using Nat.mul_le_mul_right (p^j) ha
      rw [next,mul_add,add_mul,one_mul]
      omega

theorem two_odd_deficient {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (p3 : 3 ≤ p) (q5 : 5 ≤ q) (ne : p ≠ q) (j k : ℕ) :
    sigma 1 (p^j*q^k) < 2*(p^j*q^k) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (((Nat.coprime_primes hp hq).mpr ne).pow_left j |>.pow_right k)]
  have s := power_abundancy (a:=2) hp p3 j
  have t := power_abundancy (a:=4) hq q5 k
  have small := Nat.mul_le_mul s.le t.le
  nlinarith only [small,show 0 < p^j*q^k by positivity]

/-- An odd nonunitary-perfect integer cannot have all its prime divisors
in any given pair of distinct odd primes. -/
theorem odd_support_exclusion {n p q : ℕ} (h : IsNonunitaryPerfect n) (ho : Odd n)
    (hp : p.Prime) (hq : q.Prime) (p3 : 3 ≤ p) (q5 : 5 ≤ q) (pq : p ≠ q)
    (only : ∀ r : ℕ, r.Prime → r*r ∣ n → r=p ∨ r=q) : False := by
  obtain ⟨x,hx⟩ := odd_nonunitary_square ho h
  have cover {r : ℕ} (hr : r.Prime) (rd : r ∣ n) : r=p ∨ r=q := by
    rw [hx] at rd
    have rx := (hr.dvd_mul.mp rd).elim id id
    apply only r hr
    rw [hx]
    exact Nat.mul_dvd_mul rx rx
  let u := ordCompl[p] n
  let v := ordCompl[q] u
  have hu : 0 < u := Nat.ordCompl_pos p h.1.ne'
  have vu : v ∣ u := Nat.ordCompl_dvd u q
  have un : u ∣ n := Nat.ordCompl_dvd n p
  have veq : v=1 := by
    by_contra hv
    obtain ⟨r,hr,rv⟩ := Nat.exists_prime_and_dvd hv
    rcases cover hr (rv.trans (vu.trans un)) with rfl | rfl
    · exact (Nat.not_dvd_ordCompl hp h.1.ne') (rv.trans vu)
    · exact (Nat.not_dvd_ordCompl hq hu.ne') rv
  have split : n = p^(n.factorization p)*q^(u.factorization q) := by
    have vfac : q^(u.factorization q)*v=u := Nat.ordProj_mul_ordCompl_eq_self u q
    rw [veq,mul_one] at vfac
    have ufac : p^(n.factorization p)*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
    exact ufac.symm.trans (congrArg (p^(n.factorization p)*·) vfac.symm)
  have large := ordinary_abundance h
  have small := two_odd_deficient hp hq p3 q5 pq (n.factorization p) (u.factorization q)
  rw [← split] at small
  omega

/-- The ordinary geometric divisor sum, cleared of its denominator. -/
theorem geometric_sigma_int {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ((p:ℤ)-1)*(sigma 1 (p^j) : ℤ) = (p:ℤ)^(j+1)-1 := by
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  exact mul_geom_sum (p:ℤ) (j+1)

/-- Bounding the larger prime power below by its square gives a strict gap. -/
theorem two_prime_gap {p A Q : ℤ} (p3 : 3≤p) (ap : 1≤A) (distinct : A≠p)
    (high : p^2≤Q) : Q*(2*A-2*p+1) ≠ (p+1)*A+p-2 := by
  intro eq
  have rhs : 0<(p+1)*A+p-2 := by nlinarith [mul_nonneg (by omega : 0≤p+1) (by omega : 0≤A-1)]
  have coef : 0<2*A-2*p+1 := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (by nlinarith [sq_nonneg p] : 0≤Q) h
    omega
  have diff : 1≤A-p := by omega
  have scaled := mul_le_mul_of_nonneg_right high coef.le
  have larger : 2<(2*p+1)*(A-p) := calc
    2 < 2*p+1 := by omega
    _ = (2*p+1)*1 := by ring
    _ ≤ (2*p+1)*(A-p) := mul_le_mul_of_nonneg_left diff (by omega)
  have gap := mul_pos (by omega : 0<p-1) (by omega : 0<(2*p+1)*(A-p)-2)
  nlinarith only [scaled,gap,eq]

/-- Elimination of the two geometric sums in the pair-block equation. -/
theorem pair_polynomial {p x y s t : ℤ} (hs : s=2*x-1) (ht : (p-1)*t=p*y-1)
    (h : 4*p^2*x*y+2*p*s*t = 2*s*(t+(p+p^2)*y)+p*(8*x-1)*t) :
    (p^2*y)*(2*(4*x)-2*p+1) = (p+1)*(4*x)+p-2 := by
  subst s
  linear_combination -(p-1)*h+(2-p-4*x*(p+1))*ht

/-- When the only prime factors are 2 and p, both cannot occur to exponent at least two. -/
theorem powers_pair_test {p : ℕ} (hp : p.Prime) (odd : p≠2) (i j : ℕ) :
    let m := 2^i*p^j
    (2*p)*(2*p)*m+2*p*sigma 1 m ≠ 2*sigma 1 (p*p*m)+p*sigma 1 (2*2*m) := by
  dsimp only
  intro eq
  have cp := (Nat.coprime_primes Nat.prime_two hp).mpr odd.symm
  have mult (a b : ℕ) : sigma 1 (2^a*p^b) = sigma 1 (2^a)*sigma 1 (p^b) :=
    isMultiplicative_sigma.map_mul_of_coprime ((cp.pow_left a).pow_right b)
  rw [show p*p*(2^i*p^j)=2^i*p^(j+2) by ring,
      show 2*2*(2^i*p^j)=2^(i+2)*p^j by ring,mult,mult,mult] at eq
  have step : sigma 1 (p^(j+2)) = sigma 1 (p^j) + (p+p^2)*p^j := by
    rw [sigma_one_apply_prime_pow hp,sigma_one_apply_prime_pow hp,sum_range_succ,sum_range_succ]
    ring
  rw [step] at eq
  let x : ℤ := 2^i
  let y : ℤ := (p:ℤ)^j
  let s : ℤ := sigma 1 (2^i)
  let t : ℤ := sigma 1 (p^j)
  have hs : s=2*x-1 := by simpa [s,x,pow_succ,mul_comm] using geometric_sigma_int Nat.prime_two i
  have ht : ((p:ℤ)-1)*t=p*y-1 := by simpa [t,y,pow_succ,mul_comm] using geometric_sigma_int hp j
  have hs2 : (sigma 1 (2^(i+2)):ℤ)=8*x-1 := by
    convert geometric_sigma_int Nat.prime_two (i+2) using 1 <;> norm_num [x,pow_succ]
    ring
  have eqZ := congrArg (fun n : ℕ => (n:ℤ)) eq
  push_cast at eqZ
  rw [hs2] at eqZ
  have poly := pair_polynomial (p:=(p:ℤ)) (x:=x) (y:=y) (s:=s) (t:=t) hs ht (by
    dsimp only [x,y,s,t] at *
    linear_combination eqZ)
  have xp : 0<x := by dsimp [x]; positivity
  have yp0 : 0<y := by
    have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
    dsimp [y]
    positivity
  have yp : 1≤y := by omega
  have p3 : 3≤p := by have := hp.two_le; omega
  have parity : (4*x:ℤ)≠(p:ℤ) := by obtain ⟨u,hu⟩ := hp.odd_of_ne_two odd; omega
  apply two_prime_gap (p:=(p:ℤ)) (A:=4*x) (Q:=(p:ℤ)^2*y) (by exact_mod_cast p3) (by omega) parity _ poly
  nlinarith [mul_nonneg (sq_nonneg (p:ℤ)) (by omega : 0≤y-1)]

/-- Removing the two full prime powers leaves a unit if there are no other prime divisors. -/
theorem powers_of_pair_support {m p q : ℕ} (hm : 0 < m) (hp : p.Prime) (hq : q.Prime)
    (cover : ∀ r : ℕ, r.Prime → r ∣ m → r=p ∨ r=q) : ∃ i j : ℕ, m=p^i*q^j := by
  let u := ordCompl[p] m
  let v := ordCompl[q] u
  have hu : 0<u := Nat.ordCompl_pos p hm.ne'
  have vu : v ∣ u := Nat.ordCompl_dvd u q
  have um : u ∣ m := Nat.ordCompl_dvd m p
  have one : v=1 := by
    by_contra ne
    obtain ⟨r,hr,rv⟩ := Nat.exists_prime_and_dvd ne
    rcases cover r hr (rv.trans (vu.trans um)) with rfl|rfl
    · exact (Nat.not_dvd_ordCompl hp hm.ne') (rv.trans vu)
    · exact (Nat.not_dvd_ordCompl hq hu.ne') rv
  have vf : q^(u.factorization q)*v=u := Nat.ordProj_mul_ordCompl_eq_self u q
  rw [one,mul_one] at vf
  have uf : p^(m.factorization p)*u=m := Nat.ordProj_mul_ordCompl_eq_self m p
  exact ⟨_,_,uf.symm.trans (congrArg (p^(m.factorization p)*·) vf.symm)⟩

/-- If the even two-block equation holds, m has a prime divisor outside the two blocks. -/
theorem third_prime_required {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (hm : 0 < m) (he : Even ((p*q)*(p*q)*m))
    (equation : (p*q)*(p*q)*m+p*q*sigma 1 m=p*sigma 1 (q*q*m)+q*sigma 1 (p*p*m)) :
    ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ r≠p ∧ r≠q := by
  by_contra none
  have cover (r : ℕ) (hr : r.Prime) (rd : r ∣ m) : r=p ∨ r=q := by
    by_cases a : r=p
    · exact Or.inl a
    · exact Or.inr (by by_contra b; exact none ⟨r,hr,rd,a,b⟩)
  obtain ⟨i,j,rfl⟩ := powers_of_pair_support hm hp hq cover
  have q2 : q≠2 := by have := hp.two_le; omega
  by_cases p2 : p=2
  · subst p
    exact powers_pair_test hq q2 i j equation
  · have a := hp.odd_of_ne_two p2
    have b := hq.odd_of_ne_two q2
    have odd : Odd ((p*q)*(p*q)*(p^i*q^j)) :=
      ((a.mul b).mul (a.mul b)).mul ((show Odd (p^i) from a.pow).mul (show Odd (q^j) from b.pow))
    exact odd.not_two_dvd_nat he.two_dvd

/-- A single squared prime gives the known family, including the assertion
that the repeated prime itself is 2. -/
def H1 : Prop :=
  ∀ n p : ℕ, IsNonunitaryPerfect n → p.Prime → p*p ∣ n →
    (∀ q : ℕ, q.Prime → q*q ∣ n → q=p) →
    p=2 ∧ ∃ m : ℕ, Even m ∧ m.Perfect ∧ n=4*m

/-- Exactly two repeated primes in an even number with another prime divisor. All sums are ordinary σ. -/
def H2 : Prop :=
  ∀ p q m : ℕ, p.Prime → q.Prime → p < q → 0 < m →
    let n := (p*q)*(p*q)*m
    Even n → (∀ r : ℕ, r.Prime → r*r ∣ n → r=p ∨ r=q) →
      (∃ r : ℕ, r.Prime ∧ r ∣ m ∧ r≠p ∧ r≠q) →
      n + p*q*sigma 1 m ≠ p*sigma 1 (q*q*m) + q*sigma 1 (p*p*m)

/-- Three or more repeated primes. The remaining equality is an explicit
inclusion-exclusion sum in ordinary σ. The parity, abundance and pair bounds
are necessary conditions already established for every possible solution. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n →
    let S := n.primeFactors.filter (fun p => p*p ∣ n)
    3 ≤ S.card → (Even n ∨ IsSquare n) → 2*n ≤ sigma 1 n →
    (∀ p q m : ℕ, p.Prime → q.Prime → p < q → 0 < m → n=(p*q)*(p*q)*m →
      p*sigma 1 (q*q*m) + q*sigma 1 (p*p*m) ≤ n + p*q*sigma 1 m) →
    (∑ T : S.powerset.filter (·.Nonempty),
      let r := ∏ p ∈ T.1,p
      (-1:ℤ)^(T.1.card+1) * (r*sigma 1 (n/(r*r)) : ℕ)) ≠ (n:ℤ)

theorem one_prime_step : H1 := fun _ _ => unique_repeated_classification

theorem repeated_mem {n p : ℕ} (hn : 0 < n) :
    p ∈ n.primeFactors.filter (fun q => q*q ∣ n) ↔ p.Prime ∧ p*p ∣ n := by
  rw [mem_filter]
  constructor
  · rintro ⟨hp,hd⟩
    exact ⟨Nat.prime_of_mem_primeFactors hp,hd⟩
  · rintro ⟨hp,hd⟩
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp,(dvd_mul_right p p).trans hd,hn.ne'⟩,hd⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a064591_R1.H2 := by
  intro one two many n h
  let S := n.primeFactors.filter (fun p => p*p ∣ n)
  have mem (p : ℕ) : p ∈ S ↔ p.Prime ∧ p*p ∣ n := repeated_mem h.1
  by_cases big : 3 ≤ S.card
  · exfalso
    apply many n h.1 big
    · rcases Nat.even_or_odd n with he | ho
      · exact Or.inl he
      · exact Or.inr (odd_nonunitary_square ho h)
    · exact ordinary_abundance h
    · intro p q m hp hq lt hm nm
      have b := (pair_blocks hp hq lt.ne hm).1
      rw [← nm,h.2] at b
      exact b
    · have formula := (inclusion_formula h.1).symm
      exact formula.trans (by exact_mod_cast h.2)
  by_cases small : S.card ≤ 1
  · obtain ⟨p,hp,pd⟩ := square_witness h
    apply (one n p h hp pd ?_).2
    exact fun q hq qd => card_le_one.mp small q ((mem q).mpr ⟨hq,qd⟩)
      p ((mem p).mpr ⟨hp,pd⟩)
  have card : S.card=2 := by omega
  obtain ⟨p,q,ne,pair⟩ := Finset.card_eq_two.mp card
  have sorted : ∃ a b : ℕ, a<b ∧ S={a,b} := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨p,q,lt,pair⟩
    · exact ⟨q,p,gt,by rw [pair,pair_comm]⟩
  obtain ⟨a,b,lt,ab⟩ := sorted
  have sq_a := (mem a).mp (by simp [ab])
  have sq_b := (mem b).mp (by simp [ab])
  have cover (r : ℕ) (hr : r.Prime) (rr : r*r ∣ n) : r=a ∨ r=b := by
    simpa [ab] using (mem r).mpr ⟨hr,rr⟩
  obtain ⟨m,hm,nm⟩ := pair_parameter h.1 sq_a.1 sq_b.1 lt.ne sq_a.2 sq_b.2
  have even : Even n := by
    rcases Nat.even_or_odd n with he | ho
    · exact he
    · have a2 : a ≠ 2 := by
        rintro rfl
        exact ho.not_two_dvd_nat ((dvd_mul_right 2 2).trans sq_a.2)
      have a3 : 3 ≤ a := by have := sq_a.1.two_le; omega
      have b4 : b ≠ 4 := by
        rintro rfl
        exact (by decide : ¬ Nat.Prime 4) sq_b.1
      have b5 : 5 ≤ b := by omega
      exact (odd_support_exclusion h ho sq_a.1 sq_b.1 a3 b5 lt.ne cover).elim
  have forbidden := two a b m sq_a.1 sq_b.1 lt hm
  rw [← nm] at forbidden
  have exact_sum := (pair_blocks sq_a.1 sq_b.1 lt.ne hm).2
  rw [← nm] at exact_sum
  have e := exact_sum cover
  rw [h.2] at e
  have more := third_prime_required sq_a.1 sq_b.1 lt hm (by rw [← nm]; exact even)
    (by rw [← nm]; exact e)
  exact (forbidden even cover more e).elim

theorem residual_equivalence : OMA.R_oeis_a064591_R1.H2 ↔ H2 ∧ H3 := by
  constructor
  · intro classify
    have family {n : ℕ} (hn : 0 < n) (eq : nonunitarySigma n=n)
        {r : ℕ} (hr : r.Prime) (hd : r*r ∣ n) : r=2 := by
      obtain ⟨k,he,perf,hk⟩ := classify n ⟨hn,eq⟩
      by_contra ne
      exact known_family_no_odd_square he perf hr ne (hk ▸ hd)
    constructor
    · intro p q m hp hq lt hm
      dsimp only
      intro _ cover _ eq
      let n := (p*q)*(p*q)*m
      have pos : 0 < n := by dsimp [n]; have := hp.pos; have := hq.pos; positivity
      have sigma_n := (pair_blocks hp hq lt.ne hm).2 cover
      change n + p*q*sigma 1 m = _ at eq
      change nonunitarySigma n + p*q*sigma 1 m = _ at sigma_n
      have perf := Nat.add_right_cancel (sigma_n.trans eq.symm)
      have pd : p*p ∣ n := ⟨q*q*m,by dsimp [n]; ring⟩
      have qd : q*q ∣ n := ⟨p*p*m,by dsimp [n]; ring⟩
      exact lt.ne ((family pos perf hp pd).trans (family pos perf hq qd).symm)
    · intro n hn
      dsimp only
      intro big _ _ _ eq
      have cast_eq := (inclusion_formula hn).trans eq
      have h : nonunitarySigma n=n := by exact_mod_cast cast_eq
      let S := n.primeFactors.filter (fun p => p*p ∣ n)
      have only : S ⊆ {2} := by
        intro r hr
        obtain ⟨rp,rd⟩ := (repeated_mem hn).mp hr
        exact mem_singleton.mpr (family hn h rp rd)
      have small : S.card ≤ 1 := by simpa using card_le_card only
      change 3 ≤ S.card at big
      omega
  · rintro ⟨two,many⟩
    exact main one_prime_step two many

end OMA.R_oeis_a064591_R1_H2_R1
