import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R2
import Mathlib

/-!
# Counting suppliers of Mersenne prime factors

For each simple prime q, consider the Mersenne primes p congruent to 7 mod 24
dividing q+1. These sets are disjoint. Every leaf of the target occurs in
one of them. At most five suppliers are 2 mod 3, by the 3-adic budget.
Thus bounds B on the number of occupied suppliers 1 mod 3 and W on the
size of each set give the uniform bound (B+5)*W. Conversely, a bound on
the leaves bounds both quantities. The cofactor obstruction below also
excludes an infinite Pell family of prospective edges.

The exclusion from the binary seed follows the project proof in
Erdos1052.erdos_1052.R2.H2.R3.H1.R1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R2_H1_R1

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
    let M := P.filter (fun p => p % 24 = 7 ∧ p+1 = 2^((p+1).factorization 2))
    (P.filter (fun (q : ℕ) => q % 3 = 1 ∧ (M.filter (fun p => p ∣ q+1)).Nonempty)).card ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
    let M := P.filter (fun p => p % 24 = 7 ∧ p+1 = 2^((p+1).factorization 2))
    ∀ q ∈ P, (M.filter (fun p => p ∣ q+1)).card ≤ A

theorem mersenne_not_dvd_seed {q k a : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hk : q + 1 = 2 ^ k) : ¬ q ∣ 2 ^ a + 1 := by
  have hform : q = mersenne k := by unfold mersenne; omega
  have hkp : k.Prime := Nat.Prime.of_mersenne (hform ▸ hq)
  have hk2 : k ≠ 2 := by rintro rfl; norm_num at hk; omega
  have hko := hkp.odd_of_ne_two hk2
  intro hd
  have hqz := ZMod.natCast_self q
  have he : (2 : ZMod q) ^ k = 1 := by
    simpa [hqz] using congrArg (fun t : ℕ => (t : ZMod q)) hk.symm
  have hz : (2 : ZMod q) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ q).mpr hd
  have hn : (2 : ZMod q) ^ a = -1 := by linear_combination hz
  have bad : (1 : ZMod q) = -1 := calc
    1 = ((2 : ZMod q) ^ k) ^ a := by simp [he]
    _ = ((2 : ZMod q) ^ a) ^ k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = -1 := by rw [hn, hko.neg_one_pow]
  have two : (2 : ZMod q) = 0 := by linear_combination bad
  have hdiv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using two)
  have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  omega

/-- When both d/2 and d+1 are squares, d cannot be the cofactor of a
Mersenne divisor of q+1 for a prime q and an odd Mersenne exponent. -/
theorem pell_cofactor {p q d u v k : ℕ} (prime : q.Prime) (hp : p+1 = 2^(2*k+1))
    (hd : d = 2*u^2) (hv : d+1 = v^2) (hu : 0 < u) (hk : 0 < k) :
    q+1 ≠ d*p := by
  intro eq
  let z := 2^(k+1)*u
  have poweq : 2^(2*k+1) * (2*u^2) = z^2 := by
    dsimp [z]
    rw [show 2*k+1 = k+k+1 by omega,pow_succ (2:ℕ) (k+k),pow_add,pow_succ]
    ring
  have base : q + v^2 = z^2 := by
    nlinarith only [eq,hv,hd,poweq,congrArg (fun a : ℕ => a*(2*u^2)) hp]
  have growth : 4*u ≤ z := by
    exact Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k+1))
  have vu : v ≤ 2*u := by nlinarith
  have diff : z-v+v = z := Nat.sub_add_cancel (by omega)
  have fac : (z-v)*(z+v) = q := by
    nlinarith only [base,congrArg (fun t : ℕ => t*(z+v)) diff]
  exact Nat.not_prime_of_mul_eq fac (by omega) (by omega) prime

theorem forbidden_leaf_cofactor {p q e d u v : ℕ} (pp : p.Prime) (qp : q.Prime)
    (h7 : p % 24 = 7) (he : p+1 = 2^e) (hd : d = 2*u^2) (hv : d+1 = v^2) :
    q+1 ≠ d*p := by
  have form : p = mersenne e := by unfold mersenne; omega
  have ep := Nat.Prime.of_mersenne (form ▸ pp)
  have ne : e ≠ 2 := by rintro rfl; norm_num at he; omega
  obtain ⟨k,hk⟩ := ep.odd_of_ne_two ne
  have kpos : 0 < k := by have := ep.two_le; omega
  by_cases hu : u = 0
  · simp [hu] at hd
    simp [hd]
  · exact pell_cofactor qp (by simpa [hk] using he) hd hv (by omega) kpos

theorem leaf_sets {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p) :
    P.filter (fun p => p % 24 = 7 ∧ (P.filter (fun r => r ∣ p+1)).card = 0) =
    P.filter (fun p => p % 24 = 7 ∧ p+1 = 2^((p+1).factorization 2)) := by
  obtain ⟨closed,_⟩ := facts hP (prime_dvd_prime_pow (z := 3) (by norm_num)) E
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨hp,h7,h0⟩
    refine ⟨hp,h7,?_⟩
    have only2 (r : ℕ) (hr : r ∈ (p+1).primeFactors) : r = 2 := by
      by_contra hr2
      have dv := Nat.dvd_of_mem_primeFactors hr
      have hn3 : r ∉ ({3} : Finset ℕ) := by simp only [mem_singleton]; rintro rfl; omega
      have mem := closed r (Nat.prime_of_mem_primeFactors hr) hr2 hn3 p hp dv
      have pos : 0 < (P.filter (fun r => r ∣ p+1)).card := card_pos.mpr ⟨r,mem_filter.mpr ⟨mem,dv⟩⟩
      omega
    have h2 : 2 ∈ (p+1).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by omega,by omega⟩
    have hs : (p+1).primeFactors = {2} := by
      ext r
      exact ⟨fun hr => mem_singleton.mpr (only2 r hr),fun hr => mem_singleton.mp hr ▸ h2⟩
    have eq : ∏ r ∈ (p+1).primeFactors, r^(p+1).factorization r = p+1 := Nat.prod_factorization_pow_eq_self (show p+1 ≠ 0 by omega)
    simpa only [hs,prod_singleton] using eq.symm
  · rintro ⟨hp,h7,he⟩
    refine ⟨hp,h7,?_⟩
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨hrP,hd⟩ := mem_filter.mp hr
    rw [he] at hd
    exact (hP r hrP).2 ((Nat.prime_dvd_prime_iff_eq (hP r hrP).1 Nat.prime_two).mp
      ((hP r hrP).1.dvd_of_dvd_pow hd))

theorem supplier_counts {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (no3 : 3 ∉ P)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p) :
    let M := P.filter (fun p => p % 24 = 7 ∧ p+1 = 2^((p+1).factorization 2))
    let O := P.filter (fun (q : ℕ) => q % 3 = 1 ∧ (M.filter (fun p => p ∣ q+1)).Nonempty)
    (∀ B W, O.card ≤ B → (∀ q ∈ P, (M.filter (fun p => p ∣ q+1)).card ≤ W) →
      M.card ≤ (B+5)*W) ∧ O.card ≤ M.card := by
  classical
  intro M O
  let S := P.filter (fun q => 3 ∣ q+1)
  let F := fun q : ℕ => M.filter (fun p => p ∣ q+1)
  obtain ⟨_,_,owned,_⟩ := facts hP (prime_dvd_prime_pow (z := 3) (by norm_num)) E
  have hS : S.card ≤ 5 := by
    by_contra! big
    have dvd := prod_dvd_prod_of_dvd (s:=S) (fun _ => 3) (fun q => q+1)
      (fun q hq => (mem_filter.mp hq).2)
    rw [prod_const] at dvd
    exact budget_kernel3 hP no3 E (filter_subset _ _) ((pow_dvd_pow 3 (by omega : 5+1 ≤ S.card)).trans
      (dvd_mul_of_dvd_right dvd _))
  have cover : M ⊆ (O ∪ S).biUnion F := by
    intro p hp
    obtain ⟨hpP,h7,poweq⟩ := mem_filter.mp hp
    have prime := (hP p hpP).1
    have dv : p ∣ ∏ p ∈ P, p := dvd_prod_of_mem id hpP
    have left := dvd_mul_of_dvd_right dv (2^(m+1)*3^5)
    rw [← E] at left
    have h244 : ¬p ∣ 1+3^5 := by
      intro hd
      have h : p ∣ 2*2*61 := hd
      rcases prime.dvd_mul.mp h with h | h
      · rcases prime.dvd_mul.mp h with h | h <;> have := Nat.le_of_dvd (by decide : 0 < 2) h <;> omega
      · have := (Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 61)).mp h
        omega
    rcases prime.dvd_mul.mp left with h | h
    · exact ((prime.dvd_mul.mp h).elim (mersenne_not_dvd_seed prime (by omega) poweq) h244).elim
    obtain ⟨q,hq,hd⟩ := (prime.prime.dvd_finsetProd_iff _).mp h
    refine mem_biUnion.mpr ⟨q,?_,mem_filter.mpr ⟨hp,hd⟩⟩
    have h3q : ¬3 ∣ q := fun dv => no3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP q hq).1).mp dv) ▸ hq)
    by_cases hreg : q % 3 = 1
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,hreg,p,mem_filter.mpr ⟨hp,hd⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hq,by omega⟩)
  constructor
  · intro B W hB hW
    calc
      M.card ≤ ((O ∪ S).biUnion F).card := card_le_card cover
      _ ≤ ∑ q ∈ O ∪ S, (F q).card := card_biUnion_le
      _ ≤ ∑ _q ∈ O ∪ S, W := sum_le_sum (fun q hq => hW q
        ((union_subset (filter_subset _ _) (filter_subset _ _) : O ∪ S ⊆ P) hq))
      _ = (O ∪ S).card * W := by simp
      _ ≤ (B+5)*W := Nat.mul_le_mul_right _ ((card_union_le _ _).trans (Nat.add_le_add hB hS))
  · have witness : ∀ q ∈ O, ∃ p ∈ M, p ∣ q+1 := fun q hq => by
      obtain ⟨p,hp⟩ := (mem_filter.mp hq).2.2
      exact ⟨p,mem_filter.mp hp⟩
    choose! f hf using witness
    apply card_le_card_of_injOn f (fun q hq => (hf q hq).1)
    intro x hx y hy eq
    obtain ⟨hp,_,_⟩ := mem_filter.mp (hf x hx).1
    apply owned (f x) (hP _ hp).1 (hP _ hp).2 (by simpa using (show f x ≠ 3 from fun hh => no3 (hh ▸ hp)))
      x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (hf x hx).2
    rw [eq]
    exact (hf y hy).2

theorem branch_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 5) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ))
    let m := padicValNat 2 n
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ 3 ∉ P ∧
    (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  let m := padicValNat 2 n
  rw [ha, he] at E
  change (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) = 2 ^ (m+1) * 3^5 * ∏ p ∈ P, p at E
  exact ⟨hP,h3P,E⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R2.H1 := by
  rintro ⟨B,hB⟩ ⟨W,hW⟩
  refine ⟨(B+5)*W, fun n h hiff he hlo hsieve hfermat hodd => ?_⟩
  obtain ⟨hP,h3P,E⟩ := branch_balance h hiff he
  dsimp only
  rw [leaf_sets hP E]
  exact (supplier_counts hP h3P E).1 B W (hB n h hiff he hlo hsieve hfermat hodd)
    (hW n h hiff he hlo hsieve hfermat hodd)

theorem converse : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R2.H1 → H1 ∧ H2 := by
  rintro ⟨L,hL⟩
  constructor <;> refine ⟨L, fun n h hiff he hlo hsieve hfermat hodd => ?_⟩
  all_goals
    obtain ⟨hP,h3P,E⟩ := branch_balance h hiff he
    have bound := hL n h hiff he hlo hsieve hfermat hodd
    dsimp only at bound
    rw [leaf_sets hP E] at bound
  · exact (supplier_counts hP h3P E).2.trans bound
  · dsimp only
    intro q _
    exact (card_filter_le _ (fun p : ℕ => p ∣ q+1)).trans bound

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R2_H1_R1
