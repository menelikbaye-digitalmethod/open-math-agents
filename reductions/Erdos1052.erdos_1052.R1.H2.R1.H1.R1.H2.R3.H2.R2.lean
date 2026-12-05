import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3

/-! A simple prime can supply the factor three only once in the unitary divisor product.
Tracing one further simple predecessor gives a second singleton. Outside these two primes,
removing the powers of two and z from p+1 leaves only primes congruent to one modulo three. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H2
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)

/-- Reciprocity excludes a prime congruent to minus one modulo both four and z
from the factors of every z^e+1. -/
private theorem no_core_source {p z e : ℕ} (hp : p.Prime) (hz : z.Prime)
    (hz2 : z ≠ 2) (hpz : p ≠ z) (four : p%4 = 3) (hit : z ∣ p+1) : ¬ p ∣ 1+z^e := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact z.Prime := ⟨hz⟩
  have negp : (p : ZMod z) = -1 := by
    have eq := (ZMod.natCast_eq_zero_iff _ _).2 hit
    push_cast at eq
    linear_combination eq
  have sq : IsSquare (z : ZMod p) := by
    by_cases zone : z%4 = 1
    · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=z) (q:=p) zone (by omega)).mp
      rw [negp]
      exact ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    · have := hz.odd_of_ne_two hz2
      have zthree : z%4 = 3 := by obtain ⟨k,hk⟩ := this; omega
      apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three four zthree hpz).mpr
      rw [negp]
      exact fun h => ZMod.exists_sq_eq_neg_one_iff.mp h zthree
  intro hd
  have eq := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at eq
  have neg : (z : ZMod p)^e = -1 := by linear_combination eq
  exact ZMod.exists_sq_eq_neg_one_iff.mp (neg ▸ sq.pow e) four

/-- A divisor of 2^a+1 cannot be minus one modulo eight. -/
private theorem no_binary_source {p a : ℕ} (hp : p.Prime) (residue : p%8 = 7) :
    ¬ p ∣ 2^a+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have sq := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).2 (Or.inr residue)
  intro hd
  have eq := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at eq
  have neg : (2 : ZMod p)^a = -1 := by linear_combination eq
  exact ZMod.exists_sq_eq_neg_one_iff.mp (neg ▸ sq.pow a) (by omega)

/-- Multiplication preserves the residue one modulo three. -/
private theorem product_residue (m : ℕ) (hm : 0 < m)
    (h : ∀ q ∈ m.primeFactors, q % 3 = 1) : m % 3 = 1 := by
  induction m using Nat.recOnMul with
  | zero => omega
  | one => decide
  | prime p hp => exact h p (Nat.mem_primeFactors.mpr ⟨hp,dvd_refl _,hp.ne_zero⟩)
  | mul a b ia ib =>
    have ha : a ≠ 0 := by aesop
    have hb : b ≠ 0 := by aesop
    rw [Nat.primeFactors_mul ha hb] at h
    rw [Nat.mul_mod, ia (by omega) (fun q hq => h q (mem_union_left _ hq)),
      ib (by omega) (fun q hq => h q (mem_union_right _ hq))]

/-- When the dyadic valuation is even, the missing minus sign comes from an odd power of z. -/
private theorem regular_even {p z : ℕ} (h : (p % 3 = 1 ∧ ∀ q ∈ (ordCompl[z] (ordCompl[2] (p+1))).primeFactors, q % 3 = 1)) (he : Even (((p+1).factorization 2))) :
    z % 3 = 2 ∧ Odd ((p+1).factorization z) := by
  have A := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  have B := Nat.ordProj_mul_ordCompl_eq_self (ordCompl[2] (p+1)) z
  change 2^((p+1).factorization 2) * ordCompl[2] (p+1) = p+1 at A
  let j := (ordCompl[2] (p+1)).factorization z
  change z^j * (ordCompl[z] (ordCompl[2] (p+1))) = ordCompl[2] (p+1) at B
  have hm := product_residue ((ordCompl[z] (ordCompl[2] (p+1)))) (Nat.ordCompl_pos _ (Nat.ordCompl_pos _ (by omega : p+1 ≠ 0)).ne') h.2
  have two : 2^((p+1).factorization 2) % 3 = 1 := by
    obtain ⟨k,hk⟩ := he
    rw [show ((p+1).factorization 2) = 2*k by omega, pow_mul, Nat.pow_mod]
    simp
  have result : z^j % 3 = 2 := by
    have eq := congrArg (fun x : ℕ => x % 3) A
    rw [Nat.mul_mod,two,← B,Nat.mul_mod (z^j),hm] at eq
    have := h.1
    omega
  have hz0 : z % 3 ≠ 0 := by
    intro hz
    rw [Nat.pow_mod,hz] at result
    by_cases ej : j = 0
    · simp [ej] at result
    · simp [zero_pow ej] at result
  have hz1 : z % 3 ≠ 1 := by
    intro hz
    rw [Nat.pow_mod,hz] at result
    simp at result
  have hz2 : z % 3 = 2 := by omega
  have zj : z ≠ 2 := by
    intro eq
    subst z
    have hn := Nat.not_dvd_ordCompl Nat.prime_two (by omega : p+1 ≠ 0)
    have e : j = 0 := Nat.factorization_eq_zero_of_not_dvd hn
    simp [e] at result
  have hv : j = (p+1).factorization z := by
    simp [j, Nat.factorization_ordCompl, Finsupp.erase_ne zj]
  refine ⟨hz2, ?_⟩
  rw [← hv, Nat.odd_iff]
  by_contra hodd
  have evenj : j = 2*(j/2) := by omega
  rw [Nat.pow_mod z, hz2, evenj, pow_mul, Nat.pow_mod (2^2)] at result
  simp at result

/-- Outside the first two predecessors of three, every remaining odd factor is one modulo three. -/
private theorem regular_of_avoids {P : Finset ℕ} {z p : ℕ} (hz : z.Prime)
    (hp : p.Prime) (nonM : p+1 ≠ 2^((p+1).factorization 2)) (direct : ¬3 ∣ p+1) (second : ¬ (∃ u ∈ P, 3 ∣ u+1 ∧ u ∣ p+1))
    (close : ∀ q, q.Prime → q ≠ 2 → q ≠ z → q ∣ p+1 → q ∈ P) : (p % 3 = 1 ∧ ∀ q ∈ (ordCompl[z] (ordCompl[2] (p+1))).primeFactors, q % 3 = 1) := by
  have pn3 : p ≠ 3 := by
    intro e
    subst p
    exact nonM (by change 4 = 2^((2^2 : ℕ).factorization 2); rw [Nat.factorization_pow_self Nat.prime_two]; decide)
  have p3 : ¬3 ∣ p := fun hd => pn3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
  refine ⟨by omega, ?_⟩
  intro q hq
  have qp := Nat.prime_of_mem_primeFactors hq
  have dv := Nat.dvd_of_mem_primeFactors hq
  have inOdd := dv.trans (Nat.ordCompl_dvd (ordCompl[2] (p+1)) z)
  have inShift := inOdd.trans (Nat.ordCompl_dvd (p+1) 2)
  have ne2 : q ≠ 2 := fun e => Nat.not_dvd_ordCompl Nat.prime_two (by omega : p+1 ≠ 0) (e ▸ inOdd)
  have nez : q ≠ z := fun e => Nat.not_dvd_ordCompl hz (Nat.ordCompl_pos _ (by omega : p+1 ≠ 0)).ne' (e ▸ dv)
  have q3 : ¬3 ∣ q := fun h => direct (h.trans inShift)
  have step := close q qp ne2 nez inShift
  by_contra h
  exact second ⟨q,step,by omega,inShift⟩

/-- Bound the odd dyadic valuations with the restricted odd cofactor. -/
def H1 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    let w := fun p : ℕ => (p+1).factorization 2
    let S := P.filter fun p => p+1 ≠ 2^w p
    let good := fun p : ℕ => p % 3 = 1 ∧ ∀ q ∈ (ordCompl[z] (ordCompl[2] (p+1))).primeFactors, q % 3 = 1
    (S.filter (fun p => good p ∧ Odd (w p))).sum w ≤ C

/-- Even dyadic valuations can survive the cofactor restriction only at odd multiplicity of z. -/
def H2 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    let w := fun p : ℕ => (p+1).factorization 2
    let S := P.filter fun p => p+1 ≠ 2^w p
    let good := fun p : ℕ => p % 3 = 1 ∧ ∀ q ∈ (ordCompl[z] (ordCompl[2] (p+1))).primeFactors, q % 3 = 1
    let supplied := fun p : ℕ => (¬ p ∣ 1+z^(n.factorization z)) ∧ ((w p = 2 ∧ p ∣ 2^(n.factorization 2)+1) ∨ ∃ q ∈ P, p < q ∧ p ∣ q+1)
    (S.filter (fun p => good p ∧ Even (w p) ∧ z%3 = 2 ∧ Odd ((p+1).factorization z) ∧ supplied p)).sum w ≤ C

/-- A pointwise bound for high valuations at distance one or two from three. -/
def H3 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    let w := fun p : ℕ => (p+1).factorization 2
    let S := P.filter fun p => p+1 ≠ 2^w p
    (¬3 ∣ 2^(n.factorization 2)+1) → (¬3 ∣ 1+z^(n.factorization z)) →
    ∀ p ∈ S, 2 < w p →
      (3 ∣ p+1 ∨ ∃ u ∈ P, 3 ∣ u+1 ∧ u ∣ p+1) → w p ≤ C

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨A+B+2*max 2 C, ?_⟩
  intro n hn z hz hlo hhi hrep hmod h5 h7
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  let w := fun p : ℕ => (p+1).factorization 2
  let S := P.filter fun p => p+1 ≠ 2^w p
  let good := fun p : ℕ => p % 3 = 1 ∧ ∀ q ∈ (ordCompl[z] (ordCompl[2] (p+1))).primeFactors, q % 3 = 1
  let supplied := fun p : ℕ => (¬ p ∣ 1+z^(n.factorization z)) ∧ ((w p = 2 ∧ p ∣ 2^(n.factorization 2)+1) ∨ ∃ q ∈ P, p < q ∧ p ∣ q+1)
  let first := fun p : ℕ => 3 ∣ p+1
  let next := fun p : ℕ => ∃ u ∈ P, 3 ∣ u+1 ∧ u ∣ p+1
  have oddBound := hA n hn z hz hlo hhi hrep hmod h5 h7
  have evenBound := hB n hn z hz hlo hhi hrep hmod h5 h7
  have point := hC n hn z hz hlo hhi hrep hmod h5 h7
  have oddBoundClean : (S.filter (fun p => good p ∧ Odd (w p))).sum w ≤ A := by
    convert oddBound using 1
    congr 1
    ext p
    simp [S,P,w,good]
  have evenBoundClean : (S.filter (fun p => good p ∧ Even (w p) ∧ z%3 = 2 ∧ Odd ((p+1).factorization z) ∧ supplied p)).sum w ≤ B := by
    exact evenBound
  have hzs := ((hrep z).mpr rfl).2.2
  have hzmem := Nat.mem_primeFactors.mpr ⟨hz,(dvd_pow_self z (by decide : 2 ≠ 0)).trans hzs,hn.2.ne'⟩
  have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ z → n.factorization p = 1 := by
    intro p hp hp2 hpz
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpos := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    by_contra hf
    exact hpz ((hrep p).mp ⟨hpr,hp2,(hpr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  obtain ⟨primes,E⟩ := kernel_balance_one hn hzmem (by omega) simple
  have ledger := facts primes (prime_dvd_prime_pow hz) E
  obtain ⟨close,_,unique,awayTwo,_,_,_,awayZ⟩ := ledger
  have n3z : 3 ∉ ({z} : Finset ℕ) := by simpa using (show 3 ≠ z by omega)
  have uniqueFirst (u : ℕ) (hu : u ∈ P) (v : ℕ) (hv : v ∈ P) (fu : first u) (fv : first v) : u = v :=
    unique 3 Nat.prime_three (by decide) n3z u hu v hv fu fv
  have uniqueNext (p : ℕ) (hp : p ∈ P) (r : ℕ) (hr : r ∈ P) (fp : next p) (fr : next r) : p = r := by
    obtain ⟨u,hu,fu,du⟩ := fp
    obtain ⟨v,hv,fv,dv⟩ := fr
    obtain rfl := uniqueFirst u hu v hv fu fv
    exact unique u (primes u hu).1 (primes u hu).2 (mem_filter.mp hu).2 p hp r hr du dv
  have eligible (p : ℕ) (hp : p ∈ S) (exceptional : first p ∨ next p) : w p ≤ max 2 C := by
    by_cases small : w p ≤ 2
    · exact small.trans (le_max_left _ _)
    have existsFirst : ∃ u ∈ P, first u := by
      rcases exceptional with f | ⟨u,hu,fu,_⟩
      · exact ⟨p,(mem_filter.mp hp).1,f⟩
      · exact ⟨u,hu,fu⟩
    obtain ⟨u,hu,fu⟩ := existsFirst
    exact (point (fun hd => awayTwo 3 Nat.prime_three (by decide) n3z hd u hu fu)
      (fun hd => awayZ 3 Nat.prime_three (by decide) n3z hd u hu fu) p hp
      (show 2 < w p by omega) exceptional).trans (le_max_right _ _)
  have donor (p : ℕ) (hp : p ∈ S) (ev : Even (w p)) (oddz : Odd ((p+1).factorization z)) : supplied p := by
    have pm := (mem_filter.mp hp).1
    have pr := (primes p pm).1
    have pz : p ≠ z := fun eq => (mem_filter.mp pm).2 (mem_singleton.mpr eq)
    have twoDiv : 2 ∣ p+1 := by obtain ⟨j,hj⟩ := pr.odd_of_ne_two (primes p pm).2; omega
    have pos : 0 < w p := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) twoDiv
    have four : 4 ∣ p+1 := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).2
      (show 2 ≤ w p by obtain ⟨j,hj⟩ := ev; omega)
    have hit : z ∣ p+1 := (hz.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mpr
      (show 1 ≤ (p+1).factorization z by obtain ⟨j,hj⟩ := oddz; omega)
    have noZ := no_core_source (e:=n.factorization z) pr hz (by omega) pz (by omega) hit
    refine ⟨noZ, ?_⟩
    by_cases fromTwo : p ∣ 2^(n.factorization 2)+1
    · left
      refine ⟨?_,fromTwo⟩
      by_contra ne
      have eight : 8 ∣ p+1 := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).2
        (show 3 ≤ w p by obtain ⟨j,hj⟩ := ev; omega)
      exact no_binary_source pr (by omega) fromTwo
    · right
      have dvdR := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun t : ℕ => t) pm)
        (2^(n.factorization 2+1) * z^(n.factorization z))
      rw [← E] at dvdR
      rcases pr.dvd_mul.mp dvdR with special | fromP
      · exact False.elim ((pr.dvd_mul.mp special).elim fromTwo noZ)
      obtain ⟨q,hq,hd⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp fromP
      have le := Nat.le_of_dvd (Nat.succ_pos q) hd
      have ppodd := pr.odd_of_ne_two (primes p pm).2
      have qodd := (primes q hq).1.odd_of_ne_two (primes q hq).2
      have ne : p ≠ q := by
        rintro rfl
        have hd1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp hd
        exact pr.not_dvd_one hd1
      exact ⟨q,hq,by obtain ⟨j,hj⟩ := ppodd; obtain ⟨k,hk⟩ := qodd; omega,hd⟩
  have sparse (F : ℕ → Prop) [DecidablePred F]
      (unq : ∀ p ∈ P, ∀ r ∈ P, F p → F r → p = r)
      (inc : ∀ p, F p → first p ∨ next p) : (S.filter F).sum w ≤ max 2 C := by
    have card : (S.filter F).card ≤ 1 := card_le_one.mpr (fun p hp r hr =>
      unq p (mem_filter.mp (mem_filter.mp hp).1).1 r (mem_filter.mp (mem_filter.mp hr).1).1
        (mem_filter.mp hp).2 (mem_filter.mp hr).2)
    calc
      _ ≤ ∑ _p ∈ S.filter F, max 2 C := sum_le_sum (fun p hp =>
        eligible p (mem_filter.mp hp).1 (inc p (mem_filter.mp hp).2))
      _ = (S.filter F).card * max 2 C := by simp
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (max 2 C) card
  have directBound := sparse first uniqueFirst (fun _ => Or.inl)
  have nextBound := sparse next uniqueNext (fun _ => Or.inr)
  let O := S.filter (fun p => good p ∧ Odd (w p))
  let T := S.filter (fun p => good p ∧ Even (w p) ∧ z%3 = 2 ∧ Odd ((p+1).factorization z) ∧ supplied p)
  let U := S.filter first
  let V := S.filter next
  have cover : S ⊆ (O ∪ T) ∪ (U ∪ V) := by
    intro p hp
    have pp := (mem_filter.mp hp).1
    by_cases d : first p
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp,d⟩))
    by_cases e : next p
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp,e⟩))
    have g : good p := regular_of_avoids hz (primes p pp).1 (mem_filter.mp hp).2 d e
      (fun q hq hq2 hqz => close q hq hq2 (by simpa using hqz) p pp)
    apply mem_union_left
    rcases Nat.even_or_odd (w p) with evenw | oddw
    · obtain ⟨res,oddz⟩ := regular_even g evenw
      exact mem_union_right _ (mem_filter.mpr ⟨hp,g,evenw,res,oddz,donor p hp evenw oddz⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,g,oddw⟩)
  have sumUnion (X Y : Finset ℕ) : (X ∪ Y).sum w ≤ X.sum w + Y.sum w := by
    have eq : (X ∪ Y).sum w + (X ∩ Y).sum w = X.sum w + Y.sum w := sum_union_inter
    omega
  change S.sum w ≤ _
  calc
    _ ≤ ((O ∪ T) ∪ (U ∪ V)).sum w := sum_le_sum_of_subset cover
    _ ≤ (O.sum w + T.sum w) + (U.sum w + V.sum w) :=
      (sumUnion _ _).trans (Nat.add_le_add (sumUnion _ _) (sumUnion _ _))
    _ ≤ _ := by
      change O.sum w ≤ A at oddBoundClean
      change T.sum w ≤ B at evenBoundClean
      change U.sum w ≤ _ at directBound
      change V.sum w ≤ _ at nextBound
      omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2
