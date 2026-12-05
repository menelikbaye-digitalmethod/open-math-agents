import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R2

/-!
Write `a = v₂(n)` and let `p²` divide `a/2`. The factors of `4^(p²)+1`
fall into the initial factor 5 and four quotient factors. The first two
come from the conjugate factors of `4^p+1`. The second two come from
the conjugate factors at `p²` after their parts in `4^p+1` are removed.

The fixed source at 3 supplies 41, and 41 supplies 7. Removing 5, 41
and 7 from the unitary divisor-sum identity leaves 762 powers of 3
and bounds the total multiplicative increase by 205/144. Processing
the other simple primes in decreasing order gives an exact product
identity for each quotient, with disjoint prime supports. In at least one
layer, the two identities use at most 381 powers of 3 together, hence
one uses at most 190. Each prime support is bounded by its own quotient.
The remaining questions ask which primes can pass both finite arithmetic
tests within the first layer or within the second layer.

If 4d+1 is prime for an odd divisor d>1 of a/2, Euler's criterion
puts it in the binary source. Its successor cannot supply 5, 7 or 41.
At d=887² this gives an unconditional exclusion.

The factorization and largest-prime elimination build on IBaklanov's
parent reduction. The fixed prime 41 and its successor divisor 7 are
from heavydawson's ancestor reduction.
-/

-- Credit: @yuka30240

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R2 (halves_prod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_three_pow two_pow_mul_pow_of_odd_primes_eq)

/-- The two Aurifeuillean factors for an odd exponent are coprime. -/
private theorem coprime_halves {m : ℕ} (hm : Odd m) :
    Nat.Coprime (2^m+1-2^((m+1)/2)) (2^m+1+2^((m+1)/2)) := by
  let w := 2^((m+1)/2)
  have mp := hm.pos
  have hle : w ≤ 2^m+1 :=
    (Nat.pow_le_pow_right (by decide) (by omega : (m+1)/2 ≤ m)).trans (Nat.le_succ _)
  have evenX : 2 ∣ 2^m := dvd_pow_self 2 (by omega)
  have evenW : 2 ∣ w := dvd_pow_self 2 (by omega)
  apply Nat.coprime_of_dvd
  intro r hr hleft hright
  have sum : (2^m+1-w) + (w+w) = 2^m+1+w := by omega
  have rd : r ∣ w+w := (Nat.dvd_add_iff_right hleft).mpr (sum ▸ hright)
  have two : r = 2 := by
    rw [← two_mul] at rd
    rcases hr.dvd_mul.mp rd with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h
    · exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)
  subst r
  change 2 ∣ 2^m+1+w at hright
  omega

/-- Dividing each half by the part of the preceding seed that it contains
leaves two quotients whose product is exactly the new layer. -/
private theorem layer_identity {old m : ℕ} (hm : Odd m) (hd : old ∣ 2^(2*m)+1) :
    let l := 2^m+1-2^((m+1)/2)
    let u := 2^m+1+2^((m+1)/2)
    old * (l / old.gcd l) * (u / old.gcd u) = 2^(2*m)+1 := by
  intro l u
  have halves : l*u = 2^(2*m)+1 := halves_prod hm
  have g : old.gcd l * old.gcd u = old :=
    (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (coprime_halves hm)).2 (halves ▸ hd)
  calc
    old * (l / old.gcd l) * (u / old.gcd u) =
        ((l / old.gcd l) * old.gcd l) * ((u / old.gcd u) * old.gcd u) := by
          conv_lhs => lhs; lhs; rw [← g]
          ac_rfl
    _ = _ := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right ..),
                      Nat.div_mul_cancel (Nat.gcd_dvd_right ..), halves]

private theorem odd_seed_dvd {d m : ℕ} (hm : Odd m) (hd : d ∣ m) :
    2^(2*d)+1 ∣ 2^(2*m)+1 := by
  obtain ⟨t, rfl⟩ := hd
  have ht := (Nat.odd_mul.mp hm).2
  simpa only [one_pow, ← pow_mul, Nat.mul_assoc] using
    (ht.nat_add_dvd_pow_add_pow (2^(2*d)) 1)

private theorem largest_not_in_shifts {P : Finset ℕ} {q : ℕ} (hq : q.Prime)
    (prime : ∀ r ∈ P, r.Prime ∧ 3 < r) (largest : ∀ r ∈ P, r ≤ q) :
    ¬ q ∣ ∏ r ∈ P, (r+1) := by
  intro div
  obtain ⟨r, hr, hd⟩ := (hq.prime.dvd_finsetProd_iff _).mp div
  have hle := Nat.le_of_dvd (Nat.succ_pos _) hd
  have ub := largest r hr
  have rp := prime r hr
  have ro := Nat.odd_iff.mp (rp.1.odd_of_ne_two (by omega))
  have qo := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have eq : q = r := by omega
  subst r
  exact hq.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl q)).mpr hd)

/-- The largest ordinary prime in an isolated balance divides its initial
factor. This makes the support search finite for each positive seed. -/
private theorem support_bound {s y : ℕ} {S : Finset ℕ} (pos : 0 < s)
    (prime : ∀ q ∈ S, q.Prime ∧ 3 < q)
    (eqn : s * (∏ q ∈ S, (q+1)) = y * ∏ q ∈ S, q) (r) (hr : r ∈ S) : r ≤ s := by
  let q := S.max' ⟨r, hr⟩
  have hq : q ∈ S := S.max'_mem _
  have top (t) (ht : t ∈ S) : t ≤ q := Finset.le_max' S t ht
  have hdiv : q ∣ s * (∏ t ∈ S, (t+1)) := by
    rw [eqn]
    exact (Finset.dvd_prod_of_mem (fun t : ℕ => t) hq).mul_left _
  have prim := (prime q hq).1
  have src := (prim.dvd_mul.mp hdiv).resolve_right (largest_not_in_shifts prim prime top)
  exact (top r hr).trans (Nat.le_of_dvd pos src)

/-- Track the ordinary primes used by each factor during largest-prime elimination.
The elimination order is the one in IBaklanov's parent reduction. -/
private theorem trace_factors {ι : Type*} [Fintype ι] (P : Finset ℕ) (M : ℕ)
    (x : ι → ℕ) (prime : ∀ q ∈ P, q.Prime ∧ 3 < q)
    (balance : (∏ i, x i) * (∏ q ∈ P, (q+1)) = M * ∏ q ∈ P, q) :
    ∃ (y : ι → ℕ) (S : ι → Finset ℕ), (∏ i, y i) = M ∧
      (∀ i, S i ⊆ P ∧ x i ≤ y i ∧
        x i * (∏ q ∈ S i, (q+1)) = y i * ∏ q ∈ S i, q) ∧
      Pairwise (fun i j => Disjoint (S i) (S j)) := by
  classical
  induction P using Finset.induction_on_max generalizing x with
  | empty =>
    refine ⟨x, fun _ => ∅, by simpa using balance, by simp, ?_⟩
    intro i j _
    simp
  | insert q T lt ih =>
    have hq := prime q (Finset.mem_insert_self q T)
    have out : q ∉ T := fun h => (lt q h).false
    have primeT (r) (hr : r ∈ T) := prime r (Finset.mem_insert_of_mem hr)
    have div : q ∣ (∏ i, x i) * ∏ r ∈ insert q T, (r+1) := by
      rw [balance]
      exact (Finset.dvd_prod_of_mem (fun r : ℕ => r) (Finset.mem_insert_self q T)).mul_left _
    have src : q ∣ ∏ i, x i := by
      apply (hq.1.dvd_mul.mp div).resolve_right
      apply largest_not_in_shifts hq.1 prime
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | h
      · exact le_rfl
      · exact (lt r h).le
    obtain ⟨i,_,z,hz⟩ := (hq.1.prime.dvd_finsetProd_iff _).mp src
    let x' := Function.update x i ((q+1)*z)
    have same : (∏ j ∈ Finset.univ.erase i, x' j) = ∏ j ∈ Finset.univ.erase i, x j := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [x', (Finset.mem_erase.mp hj).1]
    have move : (∏ j, x' j) * q = (∏ j, x j) * (q+1) := by
      rw [← Finset.univ.mul_prod_erase x' (Finset.mem_univ i),
        ← Finset.univ.mul_prod_erase x (Finset.mem_univ i), same, hz]
      simp only [x', Function.update_self]
      ac_rfl
    have next : (∏ j, x' j) * (∏ r ∈ T, (r+1)) = M * ∏ r ∈ T, r := by
      apply Nat.eq_of_mul_eq_mul_right hq.1.pos
      rw [Finset.prod_insert out, Finset.prod_insert out] at balance
      calc
        _ = ((∏ j, x' j) * q) * (∏ r ∈ T, (r+1)) := by ac_rfl
        _ = _ := by rw [move]; simpa only [mul_assoc, mul_left_comm, mul_comm] using balance
    obtain ⟨y,S,prod,hs,sep⟩ := ih x' primeT next
    refine ⟨y, Function.update S i (insert q (S i)), prod, ?_, ?_⟩
    · intro j
      obtain ⟨sub,inc,eqn⟩ := hs j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self, x'] at inc eqn ⊢
        have fresh : q ∉ S i := fun h => out (sub h)
        refine ⟨Finset.insert_subset_insert q sub, ?_, ?_⟩
        · rw [hz]
          exact (Nat.mul_le_mul_right z (Nat.le_succ q)).trans inc
        · rw [hz, Finset.prod_insert fresh, Finset.prod_insert fresh]
          calc
            _ = q * (((q+1)*z) * ∏ r ∈ S i, (r+1)) := by ac_rfl
            _ = _ := by rw [eqn]; ac_rfl
      · simp only [x', Function.update_of_ne hj] at inc eqn ⊢
        exact ⟨sub.trans (Finset.subset_insert q T), inc, eqn⟩
    · intro j k diff
      by_cases ji : j = i <;> by_cases ki : k = i
      · exact (diff (ji.trans ki.symm)).elim
      · subst j
        simpa only [Function.update_self, Function.update_of_ne ki, Finset.disjoint_insert_left]
          using And.intro (fun h => out ((hs k).1 h)) (sep diff)
      · subst k
        simpa only [Function.update_self, Function.update_of_ne ji, Finset.disjoint_insert_right]
          using And.intro (fun h => out ((hs j).1 h)) (sep diff)
      · simpa only [Function.update_of_ne ji, Function.update_of_ne ki] using sep diff

/-- Remove the sources 5 and 41 and the successor 7 of 41. The three
successors contribute 6, 42 and 8. Cancelling their ordinary primes
leaves a factor 32 on the left and removes two powers of 3 on the right. -/
private theorem reserve_primes {n a V Z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3 = 764)
    (ha : a = padicValNat 2 n) (hv : 2^a+1 = 5*V) (hz : 1+3^764 = 41*Z) :
    ∃ R : Finset ℕ, (∀ r ∈ R, r.Prime ∧ 3 < r ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 41) ∧
      (32*V*Z)*(∏ r ∈ R, (r+1)) = 2^(a+1)*3^762*∏ r ∈ R, r := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have ordinary (r) (hr : r ∈ n.primeFactors) (h2 : r ≠ 2) (h3 : r ≠ 3) :
      n.factorization r = 1 := by
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have no : ¬ 2 ≤ n.factorization r := fun h => h3 ((rep r).mp
      ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  have m3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega : n.factorization 3 ≠ 0), hn.2.ne'⟩
  obtain ⟨pr, bal⟩ := kernel_balance_one hn m3 (by decide) ordinary
  change (∀ r ∈ P, r.Prime ∧ r ≠ 2) at pr
  rw [he, Nat.factorization_def n Nat.prime_two, ← ha] at bal
  change (2^a+1)*(1+3^764)*(∏ r ∈ P, (r+1)) = 2^(a+1)*3^764*∏ r ∈ P, r at bal
  obtain ⟨succ,bin,_,_,_,_,tern,_⟩ := facts pr (prime_dvd_three_pow (e:=764)) bal
  have five := bin 5 (by decide) (by decide) (by decide) (hv ▸ dvd_mul_right 5 V)
  have forty := tern 41 (by decide) (by decide) (by decide) (hz ▸ dvd_mul_right 41 Z)
  have seven := succ 7 (by decide) (by decide) (by decide) 41 forty (by decide)
  let F : Finset ℕ := {5,7,41}
  have sub : F ⊆ P := by simpa [F, Finset.insert_subset_iff] using And.intro five (And.intro seven forty)
  refine ⟨P \ F, ?_, ?_⟩
  · intro r hr
    obtain ⟨hP, hF⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨hpr, h2⟩ := pr r hP
    have h3 : r ≠ 3 := by simpa [P] using (Finset.mem_filter.mp hP).2
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hF
    exact ⟨hpr, by have := hpr.two_le; omega, fun h => hF (.inl h),
      fun h => hF (.inr (.inl h)), fun h => hF (.inr (.inr h))⟩
  · have split (f : ℕ → ℕ) : (∏ r ∈ P, f r) = (∏ r ∈ F, f r)*(∏ r ∈ P \ F, f r) := by
      rw [mul_comm, Finset.prod_sdiff sub]
    rw [split (fun r => r+1), split (fun r => r), hv, hz] at bal
    have n1 : (∏ r ∈ F, (r+1)) = 2016 := by decide
    have n2 : (∏ r ∈ F, r) = 1435 := by decide
    rw [n1,n2, show (3:ℕ)^764 = 3^762*9 from by decide +kernel] at bal
    apply Nat.eq_of_mul_eq_mul_left (n:=12915) (by decide)
    generalize (3:ℕ)^762 = power at bal ⊢
    convert bal using 1 <;> ring

private theorem prime_in_ordinary_part {q a b : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (big : 3 < q) (pr : ∀ r ∈ S, r.Prime)
    (hd : q ∣ (2^a*3^b)*∏ r ∈ S, r) : q ∈ S := by
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h)
      omega
  · obtain ⟨r,hr,dr⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hq (pr r hr)).mp dr]

private theorem linear_seed_prime {d : ℕ} (odd : Odd d) (hp : (4*d+1).Prime) :
    4*d+1 ∣ 2^(2*d)+1 := by
  let q := 4*d+1
  let : Fact q.Prime := ⟨hp⟩
  have od := Nat.odd_iff.mp odd
  have mod8 : q % 8 = 5 := by dsimp [q]; omega
  have ns : legendreSym q 2 = -1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    simp [show q%2=1 by omega, mod8]
  have euler := legendreSym.eq_pow q (2 : ℤ)
  rw [ns, show q/2 = 2*d by dsimp [q]; omega] at euler
  have half : (2 : ZMod q)^(2*d) = -1 := by exact_mod_cast euler.symm
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  push_cast
  rw [half]
  simp

/-- A direct sieve for any odd divisor of the half exponent. A prime
4d+1 must occur in the binary source. Its successor cannot supply 5,
7 or 41 a second time. -/
theorem progression_obstruction {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=764)
    (ha : padicValNat 2 n % 4=2) (hd : d ∣ padicValNat 2 n / 2) (large : 1 < d)
    (hp : (4*d+1).Prime) : (2*d+1).Coprime 1435 := by
  let a := padicValNat 2 n
  change a%4=2 at ha
  have om : Odd (a/2) := Nat.odd_iff.mpr (by omega)
  have od : Odd d := by obtain ⟨t,ht⟩ := hd; exact (Nat.odd_mul.mp (ht ▸ om)).1
  obtain ⟨V,hv⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one ha
  obtain ⟨Z,hz⟩ := (show 41 ∣ 1+3^764 from by decide +kernel)
  obtain ⟨R, good, bal⟩ := reserve_primes hn rep he (a:=a) rfl hv hz
  have inc := odd_seed_dvd om hd
  rw [show 2*(a/2) = a by omega, hv] at inc
  have inV : 4*d+1 ∣ V := by
    rcases hp.dvd_mul.mp ((linear_seed_prime od hp).trans inc) with h | h
    · have := Nat.le_of_dvd (by decide : 0<5) h
      omega
    · exact h
  have pr (q) (h : q ∈ R) := (good q h).1
  have inR : 4*d+1 ∈ R := by
    apply prime_in_ordinary_part hp (by omega) pr (a:=a+1) (b:=762)
    rw [← bal]
    exact (((inV.mul_left 32).mul_right Z).mul_right _)
  apply Nat.coprime_of_dvd
  intro r hr dv divides
  have opts : r=5 ∨ r=7 ∨ r=41 := by
    rw [show 1435 = 5*(7*41) by decide] at divides
    rcases hr.dvd_mul.mp divides with h | h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp h)
    · rcases hr.dvd_mul.mp h with h | h
      · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 7)).mp h))
      · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 41)).mp h))
  have shift : r ∣ 4*d+1+1 := by
    rw [show 4*d+1+1 = 2*(2*d+1) by ring]
    exact dv.mul_left _
  have rR : r ∈ R := by
    apply prime_in_ordinary_part hr (by rcases opts with rfl|rfl|rfl <;> decide) pr (a:=a+1) (b:=762)
    rw [← bal]
    exact (shift.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) inR)).mul_left _
  obtain ⟨_,_,n5,n7,n41⟩ := good r rR
  exact opts.elim n5 (fun h => h.elim n7 n41)

/-- The square layer at 887 supplies the prime 3147077. Its successor
would supply a second copy of 41. -/
theorem exclude_887_square {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=764)
    (ha : padicValNat 2 n % 4=2) : ¬ 887^2 ∣ padicValNat 2 n / 2 := by
  intro hd
  have test := progression_obstruction hn rep he ha hd (by decide) (by norm_num)
  exact (by decide : ¬ (2*887^2+1).Coprime 1435) test

private theorem group_growth {ι : Type*} [Fintype ι] (x y : ι → ℕ) (U : Finset ι)
    (inc : ∀ i, x i ≤ y i) (total : 144*(∏ i, y i) < 205*(∏ i, x i)) :
    144*(∏ i ∈ U, y i) < 205*(∏ i ∈ U, x i) := by
  classical
  by_contra! bad
  have other : (∏ j ∈ Finset.univ \ U, x j) ≤ ∏ j ∈ Finset.univ \ U, y j :=
    Finset.prod_le_prod' (fun j _ => inc j)
  have split (f : ι → ℕ) : (∏ i, f i) =
      (∏ i ∈ U, f i) * ∏ i ∈ Finset.univ \ U, f i := by
    rw [mul_comm, Finset.prod_sdiff (Finset.subset_univ U)]
  rw [split x, split y] at total
  exact total.not_ge (by simpa only [mul_assoc] using Nat.mul_le_mul bad other)

private theorem three_budget {a : ℕ} {y : Fin 5 → ℕ}
    (prod : (∏ i, y i) = 2^a*3^762) :
    ∃ k j : Fin 5 → ℕ, (∀ i, y i = 2^(k i)*3^(j i)) ∧
      (j 0 + j 1 ≤ 381 ∨ j 2 + j 3 ≤ 381) := by
  classical
  have product_ne : (∏ i, y i) ≠ 0 := by rw [prod]; positivity
  have nz (i) : y i ≠ 0 := (Finset.prod_ne_zero_iff.mp product_ne) i (Finset.mem_univ i)
  have smooth (i) : ∃ k j : ℕ, y i = 2^k*3^j := by
    apply two_pow_mul_pow_of_odd_primes_eq (nz i)
    intro r hr hr2 hrdiv
    have divides := hrdiv.trans (Finset.dvd_prod_of_mem y (Finset.mem_univ i))
    rw [prod] at divides
    rcases hr.dvd_mul.mp divides with h | h
    · exact (hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))).elim
    · exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow h)
  choose k j spec using smooth
  have valuation (b c : ℕ) : (2^b*3^c : ℕ).factorization 3 = c := by
    simp [Nat.factorization_mul, Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
  have sum := congrArg (fun u : ℕ => u.factorization 3) prod
  change (∏ i, y i).factorization 3 = (2^a*3^762 : ℕ).factorization 3 at sum
  rw [Nat.factorization_prod_apply (fun i _ => nz i), valuation] at sum
  simp only [spec, valuation, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero] at sum
  refine ⟨k,j,spec,?_⟩
  change j 0 + (j 1 + (j 2 + (j 3 + j 4))) = 762 at sum
  omega

private theorem growth_bound {a V Z : ℕ} (hv : 2^a+1 = 5*V) (hz : 1+3^764 = 41*Z) :
    144*(2^(a+1)*3^762) < 205*(32*V*Z) := by
  calc
    144*(2^(a+1)*3^762) = 32*(2^a*3^764) := by
      rw [pow_succ, show (3:ℕ)^764 = 3^762*9 from by decide +kernel]
      generalize (3:ℕ)^762 = power
      ring
    _ < 32*((2^a+1)*(1+3^764)) := by
      apply Nat.mul_lt_mul_of_pos_left _ (by decide)
      exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left ..) (by positivity)
    _ = _ := by rw [hv,hz]; ring

/-- Bound the primes passing the two simultaneous tests from the first layer. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ p : ℕ, p.Prime → 5 < p →
    ((4*p+1).Prime → (2*p+1).Coprime 1435) →
    let lo := 2^p+1-2^((p+1)/2)
    let hi := 2^p+1+2^((p+1)/2)
    let L := lo / Nat.gcd 5 lo
    let U := hi / Nat.gcd 5 hi
    ∀ (S T : Finset ℕ) (u v w z : ℕ), v+z ≤ 381 →
      (Disjoint S T ∧
       (∀ q ∈ S ∪ T, q.Prime ∧ 3 < q ∧ q ≠ 5 ∧ q ≠ 7 ∧ ¬ q ∣ 1+3^764) ∧
       (∀ q ∈ S, q ≤ L) ∧ (∀ q ∈ T, q ≤ U) ∧
       L*(∏ q ∈ S, (q+1)) = (2^u*3^v)*∏ q ∈ S, q ∧
       U*(∏ q ∈ T, (q+1)) = (2^w*3^z)*∏ q ∈ T, q ∧
       144*((2^u*3^v)*(2^w*3^z)) < 205*(L*U)) → p ≤ K

/-- Bound the primes passing the two simultaneous tests from the square layer. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ p : ℕ, p.Prime → 5 < p →
    let m := p^2
    ((4*m+1).Prime → (2*m+1).Coprime 1435) →
    let lo := 2^m+1-2^((m+1)/2)
    let hi := 2^m+1+2^((m+1)/2)
    let L := lo / Nat.gcd (2^(2*p)+1) lo
    let U := hi / Nat.gcd (2^(2*p)+1) hi
    ∀ (S T : Finset ℕ) (u v w z : ℕ), v+z ≤ 381 →
      (Disjoint S T ∧
       (∀ q ∈ S ∪ T, q.Prime ∧ 3 < q ∧ q ≠ 5 ∧ q ≠ 7 ∧ ¬ q ∣ 1+3^764) ∧
       (∀ q ∈ S ∪ T, ¬ q ∣ 2^(2*p)+1) ∧
       (∀ q ∈ S, q ≤ L) ∧ (∀ q ∈ T, q ≤ U) ∧
       L*(∏ q ∈ S, (q+1)) = (2^u*3^v)*∏ q ∈ S, q ∧
       U*(∏ q ∈ T, (q+1)) = (2^w*3^z)*∏ q ∈ T, q ∧
       144*((2^u*3^v)*(2^w*3^z)) < 205*(L*U)) → p ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R2.H2 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 5 (max A B), ?_⟩
  intro n hn rep he ha _ _ p hp psq
  by_cases smallp : p ≤ 5
  · exact smallp.trans (le_max_left ..)
  have large : 5 < p := Nat.lt_of_not_ge smallp
  let a := padicValNat 2 n
  have amod : a % 4 = 2 := ha
  have oddHalf : Odd (a/2) := Nat.odd_iff.mpr (by omega)
  have pa := hp.odd_of_ne_two (by omega)
  have p2odd := pa.pow (n:=2)
  let lo (m : ℕ) := 2^m+1-2^((m+1)/2)
  let hi (m : ℕ) := 2^m+1+2^((m+1)/2)
  let seed := 2^(2*p)+1
  let x₀ := lo p / Nat.gcd 5 (lo p)
  let x₁ := hi p / Nat.gcd 5 (hi p)
  let x₂ := lo (p^2) / Nat.gcd seed (lo (p^2))
  let x₃ := hi (p^2) / Nat.gcd seed (hi (p^2))
  have fromFive : 5 ∣ seed := odd_seed_dvd (d:=1) pa (one_dvd _)
  have fromP : seed ∣ 2^(2*p^2)+1 :=
    odd_seed_dvd p2odd (dvd_pow_self p (by decide : 2 ≠ 0))
  have inner : 5*x₀*x₁ = seed := layer_identity pa fromFive
  have outer : seed*x₂*x₃ = 2^(2*p^2)+1 := layer_identity p2odd fromP
  have divides := odd_seed_dvd (d:=p^2) oddHalf psq
  rw [show 2*(a/2) = a by omega] at divides
  obtain ⟨t,ht⟩ := divides
  let V := x₀*x₁*x₂*x₃*t
  have hv : 2^a+1 = 5*V := by
    calc
      _ = (2^(2*p^2)+1)*t := ht
      _ = (seed*x₂*x₃)*t := by rw [outer]
      _ = (5*x₀*x₁*x₂*x₃)*t := by rw [inner]
      _ = _ := by dsimp only [V]; ac_rfl
  obtain ⟨Z,hz⟩ := (show 41 ∣ 1+3^764 from by decide +kernel)
  obtain ⟨R,good,bal⟩ := reserve_primes hn rep he (a:=a) rfl hv hz
  let x : Fin 5 → ℕ := ![x₀, x₁, x₂, x₃, 32*t*Z]
  have mass : (∏ i, x i) = 32*V*Z := by
    simp [x, Fin.prod_univ_succ, V]
    ring
  have initial : (∏ i, x i)*(∏ q ∈ R, (q+1)) = 2^(a+1)*3^762*∏ q ∈ R, q := by
    rwa [mass]
  obtain ⟨y,S,prod,trace,sep⟩ := trace_factors R _ x (fun q h => ⟨(good q h).1, (good q h).2.1⟩) initial
  obtain ⟨u,v,smooth,small⟩ := three_budget prod
  have total : 144*(∏ i, y i) < 205*(∏ i, x i) := by
    rw [mass, prod]
    exact growth_bound hv hz
  have xpos (i) : 0 < x i := by
    have vp : V ≠ 0 := by
      intro h
      rw [h,mul_zero] at hv
      exact Nat.succ_ne_zero _ hv
    have zp : Z ≠ 0 := by
      intro h
      rw [h,mul_zero] at hz
      exact (Nat.ne_of_gt (Nat.add_pos_left (by decide : 0 < 1) _)) hz
    have ne : (∏ j, x j) ≠ 0 := by rw [mass]; exact mul_ne_zero (mul_ne_zero (by decide) vp) zp
    exact Nat.pos_of_ne_zero ((Finset.prod_ne_zero_iff.mp ne) i (Finset.mem_univ i))
  have bounded (i) := support_bound (xpos i)
    (fun q h => ⟨(good q ((trace i).1 h)).1, (good q ((trace i).1 h)).2.1⟩) (trace i).2.2
  have root_mem (i) {q : ℕ} (pr : q.Prime) (gt : 3 < q) (hd : q ∣ x i) : q ∈ S i := by
    apply prime_in_ordinary_part pr gt (fun r hr => (good r ((trace i).1 hr)).1) (a:=u i) (b:=v i)
    rw [← smooth, ← (trace i).2.2]
    exact hd.mul_right _
  have outside_fixed {i : Fin 5} (diff : i ≠ 4) {q : ℕ} (hq : q ∈ S i) : ¬ q ∣ 1+3^764 := by
    intro div
    obtain ⟨pr,gt,_,_,ne41⟩ := good q ((trace i).1 hq)
    rw [hz] at div
    rcases pr.dvd_mul.mp div with h|h
    · exact ne41 ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 41)).mp h)
    · have mem := root_mem 4 pr gt (show q ∣ 32*t*Z from h.mul_left _)
      exact Finset.disjoint_left.mp (sep diff) hq mem
  have outside_inner {i : Fin 5} (n0 : i ≠ 0) (n1 : i ≠ 1) {q : ℕ} (hq : q ∈ S i) : ¬ q ∣ seed := by
    intro div
    obtain ⟨pr,gt,ne5,_,_⟩ := good q ((trace i).1 hq)
    rw [← inner] at div
    rcases pr.dvd_mul.mp div with h|h
    · rcases pr.dvd_mul.mp h with h5|h0
      · exact ne5 ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5)).mp h5)
      · exact Finset.disjoint_left.mp (sep n0) hq (root_mem 0 pr gt h0)
    · exact Finset.disjoint_left.mp (sep n1) hq (root_mem 1 pr gt h)
  have pair (i j : Fin 5) (ne : i ≠ j) (ni : i ≠ 4) (nj : j ≠ 4) :
      Disjoint (S i) (S j) ∧
      (∀ q ∈ S i ∪ S j, q.Prime ∧ 3 < q ∧ q ≠ 5 ∧ q ≠ 7 ∧ ¬ q ∣ 1+3^764) ∧
      (∀ q ∈ S i, q ≤ x i) ∧ (∀ q ∈ S j, q ≤ x j) ∧
      x i*(∏ q ∈ S i, (q+1)) = (2^(u i)*3^(v i))*∏ q ∈ S i, q ∧
      x j*(∏ q ∈ S j, (q+1)) = (2^(u j)*3^(v j))*∏ q ∈ S j, q ∧
      144*((2^(u i)*3^(v i))*(2^(u j)*3^(v j))) < 205*(x i*x j) := by
    simp only [← smooth]
    refine ⟨sep ne, ?_, bounded i, bounded j, (trace i).2.2, (trace j).2.2, ?_⟩
    · intro q h
      have hr : q ∈ R := (Finset.mem_union.mp h).elim (fun m => (trace i).1 m) (fun m => (trace j).1 m)
      obtain ⟨pr,gt,n5,n7,_⟩ := good q hr
      exact ⟨pr,gt,n5,n7,(Finset.mem_union.mp h).elim (outside_fixed ni) (outside_fixed nj)⟩
    · simpa only [Finset.prod_pair ne] using
        group_growth x y {i,j} (fun k => (trace k).2.1) total
  apply le_trans _ (le_max_right 5 _)
  rcases small with innerBound|outerBound
  · apply le_trans _ (le_max_left A B)
    have sieve := progression_obstruction hn rep he ha ((dvd_pow_self p (by decide : 2 ≠ 0)).trans psq)
      (by omega : 1 < p)
    exact hA p hp large sieve (S 0) (S 1) (u 0) (v 0) (u 1) (v 1) innerBound
      (pair 0 1 (by decide) (by decide) (by decide))
  · apply le_trans _ (le_max_right A B)
    have sieve := progression_obstruction hn rep he ha psq (one_lt_pow₀ (by omega : 1 < p) (by decide))
    obtain ⟨dis,pr,rest⟩ := pair 2 3 (by decide) (by decide) (by decide)
    apply hB p hp large sieve (S 2) (S 3) (u 2) (v 2) (u 3) (v 3) outerBound
    refine ⟨dis,pr,?_,rest⟩
    intro q hq
    rcases Finset.mem_union.mp hq with h|h
    · exact outside_inner (i:=2) (by decide) (by decide) h
    · exact outside_inner (i:=3) (by decide) (by decide) h

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1
