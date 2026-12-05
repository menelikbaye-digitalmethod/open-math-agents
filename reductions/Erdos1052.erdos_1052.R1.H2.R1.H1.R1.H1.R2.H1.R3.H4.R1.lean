import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R3

/-! A bound on the multiplicative index of 2 bounds a prime exponent in the
all-Mersenne ternary seed case. Every other prime exponent supplies a smaller
odd prime outside the binary and ternary seeds. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R3_H4_R1

/-- An odd prime of the ternary seed for prime exponent e is one modulo e. -/
theorem exponent_dvd_pred {e q : ℕ} (he : e.Prime) (ho : Odd e)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 3^e+1) : e ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hp : (-3 : ZMod q)^e = 1 := by rw [ho.neg_pow]; linear_combination -hz
  have h3 : (3 : ZMod q) ≠ 0 := by
    intro z
    rw [z, zero_pow he.ne_zero] at hz
    simp at hz
  have horder := he.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hp)
  have hn : orderOf (-3 : ZMod q) ≠ 1 := by
    intro h
    have hu := orderOf_eq_one_iff.mp h
    have hfour : ((4 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -hu
    have hdiv := (ZMod.natCast_eq_zero_iff 4 q).mp hfour
    have h2 := hq.dvd_mul.mp (show q ∣ 2*2 from hdiv)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (h2.elim id id))
  rw [← horder.resolve_left hn]
  exact ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr h3)

private theorem two_ne_zero {e : ℕ} (he : e.Prime) (he2 : e ≠ 2) : (2 : ZMod e) ≠ 0 := by
  intro z
  exact he2 ((Nat.prime_dvd_prime_iff_eq he Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 e).mp (by simpa using z)))

private theorem mersenne_size {e q : ℕ} (he : e.Prime) (he2 : e ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqseed : q ∣ 3^e+1)
    (hm : ∃ h : ℕ, q+1 = 2^h) :
    ∃ B : ℕ, B ^ orderOf (2 : ZMod e) ≤ q ∧ q ≤ B ^ (orderOf (2 : ZMod e) + 1) := by
  let : Fact e.Prime := ⟨he⟩
  have qpos := hq.two_le
  obtain ⟨h, hh⟩ := hm
  cases h with
  | zero => simp at hh; omega
  | succ s =>
    have hpred := exponent_dvd_pred he (he.odd_of_ne_two he2) hq hq2 hqseed
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hpred
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_eq_zero] at hz
    have hh' := congrArg (fun n : ℕ => (n : ZMod e)) hh
    push_cast at hh'
    rw [hz, pow_succ] at hh'
    have period : (2 : ZMod e)^s = 1 := by
      apply mul_right_cancel₀ (two_ne_zero he he2)
      linear_combination -hh'
    obtain ⟨k, hk⟩ := orderOf_dvd_of_pow_eq_one period
    have hs : s ≠ 0 := by
      rintro rfl
      norm_num at hh
      omega
    have hkpos : 1 ≤ k := by
      cases k with
      | zero => simp_all
      | succ k => omega
    let B : ℕ := 2^k
    have twoB : 2 ≤ B := by simpa [B] using (Nat.pow_le_pow_right (by decide : 0 < 2) hkpos)
    have eq : q+1 = B^(orderOf (2 : ZMod e))*2 := by
      rw [hh, pow_succ, hk, Nat.mul_comm (orderOf (2 : ZMod e)) k, pow_mul]
    refine ⟨B, by omega, ?_⟩
    rw [pow_succ]
    exact (by omega : q ≤ B^orderOf (2 : ZMod e)*2).trans (Nat.mul_le_mul_left _ twoB)

/-- The same adjacent-power bounds hold for the product, with multiplicities. -/
private theorem product_size (d N : ℕ) (hN : N ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ N → ∃ B : ℕ, B^d ≤ q ∧ q ≤ B^(d+1)) :
    ∃ B : ℕ, B^d ≤ N ∧ N ≤ B^(d+1) := by
  induction N using Nat.recOnMul with
  | zero => contradiction
  | one => exact ⟨1, by simp, by simp⟩
  | prime p hp => exact h p hp dvd_rfl
  | mul a b ha hb =>
    obtain ⟨A, hA, hA'⟩ := ha (left_ne_zero_of_mul hN)
      (fun q hp hq => h q hp (dvd_mul_of_dvd_left hq _))
    obtain ⟨B, hB, hB'⟩ := hb (right_ne_zero_of_mul hN)
      (fun q hp hq => h q hp (dvd_mul_of_dvd_right hq _))
    exact ⟨A*B, by simpa [mul_pow] using Nat.mul_le_mul hA hB,
      by simpa [mul_pow] using Nat.mul_le_mul hA' hB'⟩

private theorem bernoulli_nat (B d : ℕ) : (B+d)*B^d ≤ B*(B+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hm := Nat.mul_le_mul_right (B+1) ih
    simp only [pow_succ]
    nlinarith only [hm, Nat.zero_le (d*B^d)]

/-- If all odd prime divisors of 3^e+1 are Mersenne, the index of 2 bounds e.
This arithmetic implication holds independently of unitary perfection. -/
theorem all_mersenne_index_bound {e : ℕ} (he : e.Prime) (he2 : e ≠ 2)
    (hm : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 3^e+1 → ∃ h : ℕ, q+1 = 2^h) :
    let I := (e-1) / orderOf (2 : ZMod e)
    e < 1 + I*(2*I+2)*3^I := by
  let : Fact e.Prime := ⟨he⟩
  let d := orderOf (2 : ZMod e)
  let I := (e-1)/d
  change e < 1+I*(2*I+2)*3^I
  have divides : d ∣ e-1 := ZMod.orderOf_dvd_card_sub_one (two_ne_zero he he2)
  have deq : I*d = e-1 := Nat.div_mul_cancel divides
  have ege := he.two_le
  have ee : e = I*d+1 := by omega
  obtain ⟨j,hj⟩ := he.odd_of_ne_two he2
  have mod8 : 3^e % 8 = 3 := by
    rw [hj, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  let T := (3^e+1)/4
  have split : 4*T = 3^e+1 := by dsimp [T]; omega
  have oddT : ¬2 ∣ T := by omega
  have posT : T ≠ 0 := by have := Nat.one_le_pow e 3 (by decide); omega
  obtain ⟨B, hlow, hhigh⟩ := product_size d T posT (by
    intro q hq hd
    have hn : q ≠ 2 := by rintro rfl; exact oddT hd
    have hseed : q ∣ 3^e+1 := split ▸ dvd_mul_of_dvd_right hd _
    exact mersenne_size he he2 hq hn hseed (hm q hq hn hseed))
  let A := 3^I
  have seed : 4*T = 3*A^d+1 := by
    calc 4*T = 3^e+1 := split
         _ = 3*A^d+1 := by rw [ee, pow_succ, pow_mul]; simp [A, Nat.mul_comm]
  have hAd : 1 < A^d := by
    change 1 < (3^I)^d
    rw [←pow_mul]; apply Nat.one_lt_pow <;> omega
  have hBA : B < A := by
    by_contra! hn
    have := Nat.pow_le_pow_left hn d
    omega
  have hB : 0 < B := by
    by_contra! zero
    have bz : B=0 := by omega
    simp [bz] at hhigh
    contradiction
  have hBd : 0 < B^d := pow_pos hB _
  have acap : A^d ≤ 4*B*B^d := by rw [pow_succ] at hhigh; nlinarith only [hhigh,seed]
  -- Each block of B exponents gains a factor of at least two.
  have block : 2*B^B ≤ A^B := by
    have gap := (bernoulli_nat B B).trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hBA B))
    apply Nat.le_of_mul_le_mul_left _ hB
    nlinarith only [gap]
  let k := 2*I+2
  have largeFactor : 4*B < 2^k := by
    have upper : A ≤ 4^I := Nat.pow_le_pow_left (by decide : 3 ≤ 4) I
    have kpow : 2^k = 4 * 4^I := by
      dsimp [k]
      rw [pow_add, pow_mul]
      ring
    rw [kpow]
    omega
  have short : d < B*k := by
    by_contra! step
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le step
    have blocks := Nat.pow_le_pow_left block k
    rw [mul_pow, ←pow_mul, ←pow_mul] at blocks
    have gain : 2^k * B^d ≤ A^d := by
      rw [ht, pow_add B (B*k) t, pow_add A (B*k) t, ←Nat.mul_assoc]
      exact Nat.mul_le_mul blocks (Nat.pow_le_pow_left hBA.le t)
    have bad := Nat.le_of_mul_le_mul_right (gain.trans acap) hBd
    omega
  have dcap : d < (2*I+2)*3^I := by
    calc d < B*k := short
         _ ≤ A*k := Nat.mul_le_mul_right _ hBA.le
         _ = _ := Nat.mul_comm _ _
  have Ipos : 0 < I := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,zero_mul] at deq
    omega
  have hprod := Nat.mul_lt_mul_of_pos_left dcap Ipos
  calc e = I*d+1 := ee
       _ < 1+I*(2*I+2)*3^I := by nlinarith only [hprod]

/-- For index one the only odd prime exponent with an all-Mersenne seed is 3. -/
theorem primitive_all_mersenne_eq_three {e : ℕ} (he : e.Prime) (he2 : e ≠ 2)
    (hi : (e-1) / orderOf (2 : ZMod e) = 1)
    (hm : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 3^e+1 → ∃ h : ℕ, q+1=2^h) :
    e = 3 := by
  have cap := all_mersenne_index_bound he he2 hm
  dsimp only at cap
  rw [hi] at cap
  norm_num at cap
  have cases : e=3 ∨ e=5 ∨ e=7 ∨ e=11 := by
    interval_cases e <;> norm_num at *
  have no_between (q k : ℕ) (low : 2^k < q+1) (high : q+1 < 2^(k+1)) :
      ¬ ∃ h : ℕ, q+1=2^h := by
    rintro ⟨h,eq⟩
    by_cases hh : h ≤ k
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) hh; omega
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k+1 ≤ h); omega
  rcases cases with h|h|h|h <;> subst e
  · rfl
  · exact (no_between 61 5 (by decide) (by decide) (hm 61 (by decide) (by decide) (by decide))).elim
  · exact (no_between 547 9 (by decide) (by decide) (hm 547 (by norm_num) (by decide) (by decide))).elim
  · exact (no_between 67 6 (by decide) (by decide) (hm 67 (by decide) (by decide) (by decide))).elim

/-- A square root of -3 modulo q yields a nontrivial cube root of unity. -/
theorem three_dvd_pred {e q : ℕ} (ho : Odd e) (hq : q.Prime)
    (hq2 : q ≠ 2) (hd : q ∣ 3^e+1) : 3 ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have two_ne := two_ne_zero hq hq2
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  obtain ⟨j,hj⟩ := ho
  rw [hj, pow_succ, Nat.mul_comm 2 j, pow_mul] at hz
  let x : ZMod q := 3^j
  have root : 3*x^2+1=0 := by simpa [x, mul_comm] using hz
  have hthree : (3 : ZMod q) ≠ 0 := by intro z; rw [z] at root; simp at root
  let w : ZMod q := (3*x-1)/2
  have cycl : w^2+w+1 = 0 := by
    dsimp [w]
    field_simp
    linear_combination 3*root
  have wne : w ≠ 1 := by
    intro h
    rw [h] at cycl
    exact hthree (by linear_combination cycl)
  have cube : w^3 = 1 := by linear_combination (w-1)*cycl
  have nz : w ≠ 0 := by intro z; simp [z] at cube
  have ord := Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one cube)
  rw [← ord.resolve_left (fun h => wne (orderOf_eq_one_iff.mp h))]
  exact ZMod.orderOf_dvd_card_sub_one nz

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_pow_of_no_odd_prime kernel_balance_one prime_dvd_three_pow facts)

/-- An odd successor divisor belongs to neither seed. The prime occurs only
once on the right of the unitary equation, and q+1 already supplies it. -/
theorem external_successor {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : (n.factorization 3).Prime) (he2 : n.factorization 3 ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 3^(n.factorization 3)+1)
    (hm : ¬ ∃ h : ℕ, q+1=2^h) :
    ∃ r ∈ n.primeFactors, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r < q ∧ r ∣ q+1 ∧
      ¬r ∣ 3^(n.factorization 3)+1 ∧ ¬r ∣ 2^(n.factorization 2)+1 := by
  have three : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    dvd_trans (by decide : 3 ∣ 3^2) ((uniq 3).mpr rfl).2.2, hn.2.ne'⟩
  have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have prime := Nat.prime_of_mem_primeFactors hp
    have pos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have small : ¬2 ≤ n.factorization p := fun h => hp3 ((uniq p).mp
      ⟨prime,hp2,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  obtain ⟨ps, balance⟩ := kernel_balance_one hn three (by decide) simple
  obtain ⟨closure, _, _, binary, _, _, ternaryMem, ternary⟩ := facts ps prime_dvd_three_pow balance
  have q3 := three_dvd_pred (he.odd_of_ne_two he2) hq hq2 hd
  have qpos := hq.two_le
  have qnot3 : q ∉ ({3} : Finset ℕ) := by simpa only [Finset.mem_singleton] using (show q ≠ 3 by omega)
  have mem := ternaryMem q hq hq2 qnot3 (by simpa [Nat.add_comm] using hd)
  obtain ⟨r,hr,r2,hrd⟩ : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ q+1 := by
    by_contra! all
    exact hm (two_pow_of_no_odd_prime all)
  have r3 : r ≠ 3 := by rintro rfl; omega
  have out : r ∉ ({3} : Finset ℕ) := by simpa using r3
  have rm := closure r hr r2 out q mem hrd
  have lt : r < q := by
    obtain ⟨k,hk⟩ := hq.odd_of_ne_two hq2
    obtain ⟨l,hl⟩ := hr.odd_of_ne_two r2
    have le := Nat.le_of_dvd (by omega : 0 < q+1) hrd
    have nr : r ≠ q := by rintro rfl; exact hq.not_dvd_one (by simpa using (Nat.dvd_add_iff_right dvd_rfl).mp hrd)
    omega
  refine ⟨r, Finset.mem_of_mem_erase (Finset.mem_filter.mp rm).1, hr, r2, r3, lt, hrd, ?_, ?_⟩
  · intro ds
    exact ternary r hr r2 out (by simpa [Nat.add_comm] using ds) q mem hrd
  · exact fun ds => binary r hr r2 out ds q mem hrd

/-- Bound the composite exponents. -/
def H1 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) ∧
  41 ≤ n.factorization 3 ∧
  (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
    n.factorization 3 % (2*d) ≠ d) ∧
  (∀ p ∈ n.primeFactors.erase 2, n.factorization p=1 →
    ∀ r : ℕ, r.Prime → r≠2 → r ∣ p+1 → r ∈ n.primeFactors.erase 2) ∧
  (∀ q : ℕ, q.Prime → q ∣ 2^padicValNat 2 n+1 →
    2^(padicValNat 2 (padicValNat 2 n)+1)+1 ≤ q) ∧
  (n.primeFactors.erase 2).card ≤ padicValNat 2 n+1) → ¬(n.factorization 3).Prime → n.factorization 3 ≤ E

/-- Bound prime exponents with an external successor. -/
def H2 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) ∧
  41 ≤ n.factorization 3 ∧
  (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
    n.factorization 3 % (2*d) ≠ d) ∧
  (∀ p ∈ n.primeFactors.erase 2, n.factorization p=1 →
    ∀ r : ℕ, r.Prime → r≠2 → r ∣ p+1 → r ∈ n.primeFactors.erase 2) ∧
  (∀ q : ℕ, q.Prime → q ∣ 2^padicValNat 2 n+1 →
    2^(padicValNat 2 (padicValNat 2 n)+1)+1 ≤ q) ∧
  (n.primeFactors.erase 2).card ≤ padicValNat 2 n+1) → (n.factorization 3).Prime →
    (∃ q r : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ 3^(n.factorization 3)+1 ∧ 6*(n.factorization 3) ∣ q-1 ∧
    r ∈ n.primeFactors ∧ r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r < q ∧ r ∣ q+1 ∧
    ¬r ∣ 3^(n.factorization 3)+1 ∧ ¬r ∣ 2^(n.factorization 2)+1) → n.factorization 3 ≤ E

/-- In the all-Mersenne case it suffices to bound the index, a divisor of e-1. -/
def H3 : Prop :=
  ∃ J : ℕ, ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) ∧
  41 ≤ n.factorization 3 ∧
  (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
    n.factorization 3 % (2*d) ≠ d) ∧
  (∀ p ∈ n.primeFactors.erase 2, n.factorization p=1 →
    ∀ r : ℕ, r.Prime → r≠2 → r ∣ p+1 → r ∈ n.primeFactors.erase 2) ∧
  (∀ q : ℕ, q.Prime → q ∣ 2^padicValNat 2 n+1 →
    2^(padicValNat 2 (padicValNat 2 n)+1)+1 ≤ q) ∧
  (n.primeFactors.erase 2).card ≤ padicValNat 2 n+1) → (n.factorization 3).Prime →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 3^(n.factorization 3)+1 → ∃ h : ℕ, q+1=2^h) →
    (n.factorization 3-1) / orderOf (2 : ZMod (n.factorization 3)) ≤ J

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R3.H4 := by
  rintro ⟨C, composite⟩ ⟨P, external⟩ ⟨J, index⟩
  refine ⟨max C (max P (1+J*(2*J+2)*3^J)), ?_⟩
  intro n unitary sole _ sieve large closure orderBound card
  let e := n.factorization 3
  have adm : (Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) ∧
  41 ≤ n.factorization 3 ∧
  (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
    n.factorization 3 % (2*d) ≠ d) ∧
  (∀ p ∈ n.primeFactors.erase 2, n.factorization p=1 →
    ∀ r : ℕ, r.Prime → r≠2 → r ∣ p+1 → r ∈ n.primeFactors.erase 2) ∧
  (∀ q : ℕ, q.Prime → q ∣ 2^padicValNat 2 n+1 →
    2^(padicValNat 2 (padicValNat 2 n)+1)+1 ≤ q) ∧
  (n.primeFactors.erase 2).card ≤ padicValNat 2 n+1) := ⟨unitary, sole, large, sieve, closure, orderBound, card⟩
  by_cases prime : e.Prime
  · have ne2 : e ≠ 2 := by dsimp [e]; omega
    by_cases allM : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 3^e+1 → ∃ h : ℕ, q+1=2^h
    · have hi := index n adm prime allM
      have bound := all_mersenne_index_bound prime ne2 allM
      let I := (e-1)/orderOf (2 : ZMod e)
      change I ≤ J at hi
      change e < 1+I*(2*I+2)*3^I at bound
      have cap : 1+I*(2*I+2)*3^I ≤ 1+J*(2*J+2)*3^J := by gcongr; decide
      exact ((bound.le.trans cap).trans (le_max_right _ _)).trans (le_max_right _ _)
    · push Not at allM
      obtain ⟨q,hq,hq2,hd,notM⟩ := allM
      have hm : ¬ ∃ h : ℕ, q+1=2^h := by simpa using notM
      obtain ⟨r,hr⟩ := external_successor unitary sole prime ne2 hq hq2 hd hm
      have eqd := exponent_dvd_pred prime (prime.odd_of_ne_two ne2) hq hq2 hd
      have three := three_dvd_pred (prime.odd_of_ne_two ne2) hq hq2 hd
      obtain ⟨j,hj⟩ := hq.odd_of_ne_two hq2
      have six : 6 ∣ q-1 := by omega
      have cop : e.Coprime 6 := prime.coprime_iff_not_dvd.mpr (fun h => by
        have le := Nat.le_of_dvd (by decide : 0 < 6) h
        change 41 ≤ e at large
        omega)
      have step : (∃ q r : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ 3^e+1 ∧ 6*e ∣ q-1 ∧
    r ∈ n.primeFactors ∧ r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r < q ∧ r ∣ q+1 ∧
    ¬r ∣ 3^e+1 ∧ ¬r ∣ 2^(n.factorization 2)+1) := ⟨q,r,hq,hq2,hd,cop.symm.mul_dvd_of_dvd_of_dvd six eqd,hr⟩
      exact ((external n adm prime step).trans (le_max_left _ _)).trans (le_max_right _ _)
  · exact (composite n adm prime).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R3_H4_R1
