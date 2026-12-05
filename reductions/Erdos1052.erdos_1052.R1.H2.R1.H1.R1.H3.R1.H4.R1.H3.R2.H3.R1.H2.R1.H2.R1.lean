import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H2_R1
import Mathlib

/-! A unique five-supplier pays the whole valuation. Lifting the exponent
identifies the complementary prime power that divides its base plus one
or its squared base plus one. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.H3.R1.H2.R1.H2.R1
-- Credit: @kumagi

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H2_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H2_R1 (double_five_of_residue)

set_option maxRecDepth 10000 in
private theorem roots625_table : (List.range 625).all (fun i =>
    (i^2+1)%625 != 0 || i == 182 || i == 443) = true := by
  decide +kernel

theorem quadratic_roots_625 {q : ℕ} (h : 625 ∣ q^2+1) :
    q % 625 = 182 ∨ q % 625 = 443 := by
  have hm : q%625 ∈ List.range 625 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have ck := List.all_eq_true.mp roots625_table _ hm
  have eq : ((q%625)^2+1)%625 = 0 := calc
    _ = (((q%625)^2)%625+1)%625 := (Nat.mod_add_mod ..).symm
    _ = ((q^2)%625+1)%625 := by rw [← Nat.pow_mod]
    _ = (q^2+1)%625 := Nat.mod_add_mod ..
    _ = 0 := Nat.mod_eq_zero_of_dvd h
  simpa only [eq, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq] using ck

/-- A unique supplier is responsible for the entire five-adic valuation. -/
theorem single_full_charge {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors)
    (only : ∀ r ∈ n.primeFactors.erase q, ¬ 5 ∣ 1 + r^n.factorization r) :
    (1+q^n.factorization q).factorization 5 = n.factorization 5 := by
  let f := fun p : ℕ => 1 + p^n.factorization p
  have nonzero (p : ℕ) : f p ≠ 0 := by dsimp [f]; positivity
  have total : ∑ p ∈ n.primeFactors, (f p).factorization 5 = n.factorization 5 := by
    rw [← Nat.factorization_prod_apply (fun p _ => nonzero p)]
    change ((∏ p ∈ n.primeFactors, (1 + p^n.factorization p))).factorization 5 = _
    rw [prod_eq_two_mul h, Nat.factorization_mul (by decide) h.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization]
    simp
  have rest : ∑ p ∈ n.primeFactors.erase q, (f p).factorization 5 = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    by_contra neq
    exact only p hp (Nat.dvd_of_factorization_pos neq)
  have split := Finset.sum_erase_add _ (fun p => (f p).factorization 5) hq
  rwa [rest, zero_add, total] at split

private theorem no_binary_five {n : ℕ} (phase : padicValNat 2 n % 8 = 0) :
    ¬5 ∣ 1 + 2^n.factorization 2 := by
  rw [Nat.factorization_def n Nat.prime_two]
  have eq : padicValNat 2 n = 8 * (padicValNat 2 n / 8) := by omega
  intro bad
  have z := (ZMod.natCast_eq_zero_iff _ 5).mpr bad
  push_cast at z
  rw [eq, pow_mul, show (2:ZMod 5)^8 = 1 by decide, one_pow] at z
  exact (by decide : (1:ZMod 5)+1 ≠ 0) z

private theorem simple_supplier_residue {n r : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2∣n)
    (simple : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1)
    (hr : r ∈ n.primeFactors) (h2 : r ≠ 2) (notRepeated : r ∉ S)
    (supply : 5∣1+r^n.factorization r) : r%30=19 := by
  have hp := Nat.prime_of_mem_primeFactors hr
  have pos := hp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hr)
  have once : n.factorization r = 1 := by
    by_contra neq
    exact notRepeated ((hS r).mpr ⟨hp,h2,
      (hp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩)
  have three := simple r hr h2 once
  have two := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  rw [once, pow_one] at supply
  omega

/-- Lifting the exponent expresses the exact charge of an odd power in the
five-adic balance. -/
private theorem five_lte {x m : ℕ} (div : 5 ∣ x+1) (coprime : ¬ 5 ∣ x) (odd : Odd m) :
    (1+x^m).factorization 5 = (x+1).factorization 5 + m.factorization 5 := by
  have prime : Nat.Prime 5 := by decide
  let _ : Fact (Nat.Prime 5) := ⟨prime⟩
  rw [Nat.factorization_def _ prime, Nat.factorization_def _ prime, Nat.factorization_def _ prime]
  have h := padicValNat.pow_add_pow (p:=5) (x:=x) (y:=1)
    (by decide : Odd (5:ℕ)) div coprime odd
  rwa [one_pow, Nat.add_comm (x^m) 1] at h

/-- The single supplier has a prescribed residue modulo the entire power of
five left after subtracting the valuation of its exponent. -/
private theorem unique_root_cases {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors)
    (only : ∀ r ∈ n.primeFactors.erase q, ¬ 5 ∣ 1 + r^n.factorization r)
    (residue : (q%25=24 ∧ n.factorization q%2=1) ∨
      ((q%25=7 ∨ q%25=18) ∧ n.factorization q%4=2)) :
    let e := n.factorization q
    let m := n.factorization 5 - e.factorization 5
    (Odd e ∧ 5^m∣q+1 ∧ (4 ≤ m → q%625=624)) ∨
      (e%4=2 ∧ 5^m∣q^2+1 ∧ (4 ≤ m → q%625=182 ∨ q%625=443)) := by
  dsimp only
  let e := n.factorization q
  let m := n.factorization 5 - e.factorization 5
  have prime : Nat.Prime 5 := by decide
  have narrows {a : ℕ} (h : 4 ≤ m) (d : 5^m ∣ a) : 625 ∣ a :=
    (pow_dvd_pow 5 h).trans d
  have charge := single_full_charge h hq only
  rcases residue with ⟨qa,phase⟩ | ⟨qa,phase⟩
  · have dvd : 5∣q+1 := by omega
    have no : ¬ 5∣q := by omega
    have odd : Odd e := Nat.odd_iff.mpr phase
    have hsum := five_lte dvd no odd
    have fac : (q+1).factorization 5=m := by
      dsimp [m,e]
      exact Nat.eq_sub_of_add_eq (hsum.symm.trans charge)
    have power : 5^m∣q+1 := (prime.pow_dvd_iff_le_factorization (by omega)).mpr fac.ge
    exact Or.inl ⟨odd,power,fun hm => by have d := narrows hm power; omega⟩
  · have odd : Odd (e/2) := Nat.odd_iff.mpr (by dsimp [e]; omega)
    have eq : e = 2*(e/2) := by dsimp [e]; omega
    have qm : q%5=2 ∨ q%5=3 := by rcases qa with h7 | h18 <;> omega
    have no : ¬5∣q^2 := fun hd => by
      have bad := Nat.mod_eq_zero_of_dvd (prime.dvd_of_dvd_pow hd)
      omega
    have dvd : 5∣q^2+1 := by
      apply Nat.dvd_of_mod_eq_zero
      have powmod : q^2%5=4 := by
        rw [Nat.pow_mod]
        rcases qm with h2 | h3 <;> rw [‹q%5=_›]
      rw [Nat.add_mod,powmod]
    have half : (e/2).factorization 5 = e.factorization 5 := by
      conv_rhs => rw [eq,Nat.factorization_mul (by decide) odd.pos.ne',Finsupp.add_apply,
        Nat.prime_two.factorization]
      simp
    have hsum := five_lte dvd no odd
    rw [← pow_mul, ← eq, half] at hsum
    have fac : (q^2+1).factorization 5=m := by
      dsimp [m,e]
      exact Nat.eq_sub_of_add_eq (hsum.symm.trans charge)
    have power : 5^m∣q^2+1 := (prime.pow_dvd_iff_le_factorization (by positivity)).mpr fac.ge
    exact Or.inr ⟨phase,power,fun hm => quadratic_roots_625 (narrows hm power)⟩

private def bounded (test : ℕ → Finset ℕ → Prop) : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ 3 ∣ n → padicValNat 2 n % 8 = 0 → 488 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ padicValNat 2 n → ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (t + 2) ∣ q - 1) →
    (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q ^ n.factorization q).factorization z)) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      (n.factorization 257 % 4 = 2 → 5 ∈ S) ∧
      (n.factorization 257 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (n.factorization 257 % 32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      (n.factorization 65537 % 4 = 2 → 5 ∈ S ∧ 8681 ∈ S) ∧
      (n.factorization 65537 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (n.factorization 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (n.factorization 641 % 16 = 8 → 17 ∈ S)) →
    5 ∈ S → n.factorization 7 ≠ 1 →
    4 ≤ n.factorization 5 →
    test n S → padicValNat 2 n ≤ A

private def class25 (n q : ℕ) : Prop :=
  (q%25=24 ∧ n.factorization q%2=1) ∨
    ((q%25=7 ∨ q%25=18) ∧ n.factorization q%4=2)

/-- At least two odd prime-power components supply five. The first is the
repeated component with the prescribed residue modulo 25. -/
def H1 : Prop := bounded (fun n S =>
  ∃ q ∈ S, class25 n q ∧ ∃ r ∈ n.primeFactors.erase q,
    r≠2 ∧ 5∣1+r^n.factorization r ∧ (r ∉ S → r%30=19))

/-- The unique supplier carries the entire five-adic valuation. Its base
satisfies the congruence after subtracting the exponent's five-adic valuation. -/
def H2 : Prop := bounded (fun n S =>
  ∃ q ∈ S, class25 n q ∧
    (∀ r ∈ n.primeFactors.erase q, ¬ 5∣1+r^n.factorization r) ∧
    (1+q^n.factorization q).factorization 5 = n.factorization 5 ∧
    let e := n.factorization q
    let m := n.factorization 5 - e.factorization 5
    (Odd e ∧ 5^m∣q+1 ∧ (4 ≤ m → q%625=624)) ∨
      (e%4=2 ∧ 5^m∣q^2+1 ∧ (4 ≤ m → q%625=182 ∨ q%625=443)))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H2_R1.H2 := by
  rintro ⟨A,left⟩ ⟨B,right⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hS cardLow noThree phase minA simple even card sources binaryOrder
    twoSources h257 h65537 h641 h274177 successors257 successors65537 successors641
    fiveMem notSimpleSeven high witness
  obtain ⟨q, qS, qclass⟩ := witness
  have ⟨qprime, _, qsq⟩ := (hS q).mp qS
  have qdvd : q∣n := (dvd_pow_self q (by decide : 2 ≠ 0)).trans qsq
  have qmem := Nat.mem_primeFactors.mpr ⟨qprime, qdvd, hn.2.ne'⟩
  by_cases only : ∀ r ∈ n.primeFactors.erase q, ¬ 5∣1+r^n.factorization r
  · have bound := right n hn S hS cardLow noThree phase minA simple even card sources binaryOrder
      twoSources h257 h65537 h641 h274177 successors257 successors65537 successors641
      fiveMem notSimpleSeven high
      ⟨q,qS,qclass,only,single_full_charge hn qmem only,unique_root_cases hn qmem only qclass⟩
    exact bound.trans (le_max_right A B)
  · push Not at only
    obtain ⟨r,rm,rs⟩ := only
    have r2 : r≠2 := fun eq => no_binary_five phase (eq ▸ rs)
    have smaller := simple_supplier_residue hn S hS simple (Finset.mem_of_mem_erase rm) r2
    have bound := left n hn S hS cardLow noThree phase minA simple even card sources binaryOrder
      twoSources h257 h65537 h641 h274177 successors257 successors65537 successors641
      fiveMem notSimpleSeven high ⟨q,qS,qclass,r,rm,r2,rs,fun notS => smaller notS rs⟩
    exact bound.trans (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H2_R1_H2_R1
