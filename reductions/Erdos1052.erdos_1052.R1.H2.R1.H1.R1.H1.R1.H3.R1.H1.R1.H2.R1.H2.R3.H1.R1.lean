import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3
import Mathlib

/-! Factorization of an odd prime's incoming suppliers in a unitary balance. -/

namespace Erdos1052SupplierMass

open Finset
open scoped BigOperators

private theorem no_base_dvd {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) :
    ¬ q ∣ p := fun d => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp d)

private theorem prime_product_value {S : Finset ℕ} {q : ℕ}
    (primes : ∀ p ∈ S, p.Prime) (hq : q ∈ S) :
    (∏ p ∈ S, p).factorization q = 1 := by
  rw [Nat.factorization_prod_apply (fun p hp => (primes p hp).ne_zero)]
  rw [Finset.sum_eq_single q]
  · rw [(primes q hq).factorization, Finsupp.single_eq_same]
  · intro p hp hpq
    rw [(primes p hp).factorization, Finsupp.single_eq_of_ne hpq.symm]
  · exact fun h => False.elim (h hq)

/-- A non-core prime present in the support has exactly one unit of incoming multiplicity. -/
theorem incoming_mass {a e A B q : ℕ} {S : Finset ℕ} (hA : A ≠ 0) (hB : B ≠ 0)
    (primes : ∀ p ∈ S, p.Prime) (hq : q ∈ S) (q₂ : q ≠ 2) (q₃ : q ≠ 3)
    (bal : A*B*(∏ p ∈ S, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ S, p)) :
    A.factorization q + B.factorization q + ∑ p ∈ S, (p+1).factorization q = 1 := by
  have stepNe (p : ℕ) : p+1 ≠ 0 := Nat.succ_ne_zero p
  have shiftNe : (∏ p ∈ S, (p+1)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => stepNe p
  have prodNe : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (primes p hp).ne_zero
  have qprime := primes q hq
  have two : ((2 : ℕ)^(a+1)).factorization q = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd => no_base_dvd qprime Nat.prime_two q₂ (qprime.dvd_of_dvd_pow hd)
  have three : ((3 : ℕ)^e).factorization q = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd => no_base_dvd qprime Nat.prime_three q₃ (qprime.dvd_of_dvd_pow hd)
  have left : (A*B*(∏ p∈S, (p+1))).factorization q =
      A.factorization q + B.factorization q + ∑ p ∈ S, (p+1).factorization q := by
    rw [Nat.factorization_mul (mul_ne_zero hA hB) shiftNe, Finsupp.add_apply,
      Nat.factorization_mul hA hB, Finsupp.add_apply, Nat.factorization_prod_apply (fun p _ => stepNe p)]
  rw [← left, bal, Nat.factorization_mul (by positivity) prodNe, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    two, three, prime_product_value primes hq]

/-- A non-core supplier cannot introduce a prime outside the support. -/
theorem supplied_mem {a e A B q : ℕ} {S : Finset ℕ}
    (primes : ∀ p ∈ S, p.Prime) (qprime : q.Prime) (q₂ : q ≠ 2) (q₃ : q ≠ 3)
    (bal : A*B*(∏ p ∈ S, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ S, p))
    (hdiv : q ∣ A*B*(∏ p ∈ S, (p+1))) : q ∈ S := by
  rw [bal] at hdiv
  have first := (qprime.dvd_mul.mp hdiv).resolve_left (fun h => by
    rcases qprime.dvd_mul.mp h with h | h
    · exact no_base_dvd qprime Nat.prime_two q₂ (qprime.dvd_of_dvd_pow h)
    · exact no_base_dvd qprime Nat.prime_three q₃ (qprime.dvd_of_dvd_pow h))
  obtain ⟨p, hp, hd⟩ := (qprime.prime.dvd_finsetProd_iff _).mp first
  have same := (Nat.prime_dvd_prime_iff_eq qprime (primes p hp)).mp hd
  simpa only [same] using hp

end Erdos1052SupplierMass

namespace Erdos1052SupplierMass

open Finset
open scoped BigOperators

/-- The primes descended from the fixed seed form a closed component, and their
suppliers do not cross into the other component. -/
theorem exists_seed_component {a e A B : ℕ} {S : Finset ℕ} (hA : A ≠ 0) (hB : B ≠ 0)
    (primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (bal : A*B*(∏ p∈S, (p+1)) = 2^(a+1)*3^e*(∏ p∈S, p)) :
    ∃ C ⊆ S,
      (∀ q, q.Prime → q≠2 → q≠3 → q∣B → q∈C) ∧
      (∀ p ∈ C, ∀ q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈C) ∧
      (∀ q ∈ C, ¬ q∣A ∧ ∀ p ∈ S, q∣p+1 → p∈C) := by
  classical
  let edge (p q : ℕ) := p∈S ∧ q∈S ∧ q∣p+1
  let C := S.filter (fun q => ∃ b ∈ S, b∣B ∧ Relation.ReflTransGen edge b q)
  have hpS : ∀ p ∈ S, p.Prime := fun p hp => (primes p hp).1
  refine ⟨C,Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro q qp q2 q3 hq
    have hprod : q ∣ A*B*(∏ p∈S, (p+1)) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq A) _
    have mem := supplied_mem hpS qp q2 q3 bal hprod
    exact Finset.mem_filter.mpr ⟨mem,q,mem,hq,Relation.ReflTransGen.refl⟩
  · intro p hp q qp q2 q3 hq
    obtain ⟨hpS',b,hb,hbdiv,trace⟩ := Finset.mem_filter.mp hp
    have prodD : q ∣ ∏ p∈S, (p+1) :=
      hq.trans (Finset.dvd_prod_of_mem (fun p => p+1) hpS')
    have hmem := supplied_mem hpS qp q2 q3 bal (dvd_mul_of_dvd_right prodD _)
    exact Finset.mem_filter.mpr ⟨hmem,b,hb,hbdiv,trace.tail ⟨hpS',hmem,hq⟩⟩
  · intro q hq
    obtain ⟨hqS,b,hb,hbDiv,trace⟩ := Finset.mem_filter.mp hq
    have data := primes q hqS
    have mas := incoming_mass hA hB hpS hqS data.2.1 data.2.2 bal
    have valA (h : q∣A) : 0 < A.factorization q := data.1.factorization_pos_of_dvd hA h
    have valB (h : q∣B) : 0 < B.factorization q := data.1.factorization_pos_of_dvd hB h
    have valShift {x : ℕ} (h : q∣x+1) : 0 < (x+1).factorization q :=
      data.1.factorization_pos_of_dvd (Nat.succ_ne_zero x) h
    have sumShift {x : ℕ} (hx : x∈S) :
        (x+1).factorization q ≤ ∑ p∈S, (p+1).factorization q :=
      Finset.single_le_sum (f:=fun p => (p+1).factorization q) (fun _ _ => Nat.zero_le _) hx
    cases trace with
    | refl =>
      have positive := valB hbDiv
      refine ⟨fun h => by have := valA h; omega, ?_⟩
      intro x hx hd
      have pos := valShift hd
      have le := sumShift hx
      omega
    | @tail p q trace last =>
      obtain ⟨hp, _, hpd⟩ := last
      have present : p∈C := Finset.mem_filter.mpr ⟨hp,b,hb,hbDiv,trace⟩
      have pos := valShift hpd
      have le := sumShift hp
      refine ⟨fun h => by have := valA h; omega, ?_⟩
      intro x hx hd
      by_cases eq : x=p
      · simpa only [eq] using present
      have erase : x∈S.erase p := Finset.mem_erase.mpr ⟨eq,hx⟩
      have lo : (x+1).factorization q ≤ ∑ y∈S.erase p, (y+1).factorization q :=
        Finset.single_le_sum (f:=fun y => (y+1).factorization q) (fun _ _ => Nat.zero_le _) erase
      have split := Finset.sum_erase_add S (fun y => (y+1).factorization q) hp
      have xpos := valShift hd
      omega

end Erdos1052SupplierMass

namespace Erdos1052SupplierMass

open Finset
open scoped BigOperators

private theorem prime_pow_value (p k q : ℕ) (pr : p.Prime) :
    (p^k).factorization q = if p=q then k else 0 := by
  rw [Nat.factorization_pow, pr.factorization, Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp

private theorem prime_product_at {C : Finset ℕ} (primes : ∀ p∈C, p.Prime) (q : ℕ) :
    (∏ p∈C,p).factorization q = if q∈C then 1 else 0 := by
  classical
  by_cases hq : q∈C
  · simpa only [if_pos hq] using prime_product_value primes hq
  · rw [if_neg hq,Nat.factorization_prod_apply (fun p hp => (primes p hp).ne_zero)]
    apply Finset.sum_eq_zero
    intro p hp
    have hne : q≠p := by
      intro h
      exact hq (by simpa only [h] using hp)
    rw [(primes p hp).factorization,Finsupp.single_eq_of_ne hne]

/-- The fixed seed and shifts of its closed component have exactly the
component primes and the two core-prime powers in their factorization. -/
theorem component_product {a e A B : ℕ} {C S : Finset ℕ}
    (hA : A ≠ 0) (hB : B ≠ 0) (Btwo : B.factorization 2=1) (Bthree : B.factorization 3=0)
    (pr : ∀ p∈S, p.Prime ∧ p≠2 ∧ p≠3) (sub : C ⊆ S)
    (fromB : ∀ q, q.Prime → q≠2 → q≠3 → q∣B → q∈C)
    (closed : ∀ p∈C, ∀ q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈C)
    (internal : ∀ q∈C, ¬ q∣A ∧ ∀ p∈S, q∣p+1 → p∈C)
    (bal : A*B*(∏ p∈S, (p+1)) = 2^(a+1)*3^e*(∏ p∈S,p)) :
    B*(∏ p∈C, (p+1)) =
      2^((∑ p∈C, (p+1).factorization 2)+1)*(3^(∑ p∈C, (p+1).factorization 3))*(∏ p∈C,p) := by
  classical
  let E := ∑ p∈C, (p+1).factorization 2
  let F := ∑ p∈C, (p+1).factorization 3
  change B*(∏ p∈C, (p+1)) = 2^(E+1)*3^F*(∏ p∈C,p)
  have pS : ∀ p∈S,p.Prime := fun p hp => (pr p hp).1
  have pC : ∀ p∈C,p.Prime := fun p hp => pS p (sub hp)
  have U_ne : (∏ p∈C, (p+1)) ≠ 0 := prod_ne_zero_iff.mpr (fun p _ => Nat.succ_ne_zero p)
  have V_ne : (∏ p∈C,p) ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => (pC p hp).ne_zero)
  have power_ne : (2 : ℕ)^(E+1)*3^F ≠ 0 := by positivity
  apply Nat.eq_of_factorization_eq (mul_ne_zero hB U_ne) (mul_ne_zero power_ne V_ne)
  intro q
  by_cases qprime : q.Prime
  · have left : (B*(∏ p∈C, (p+1))).factorization q =
        B.factorization q + ∑ p∈C, (p+1).factorization q := by
      rw [Nat.factorization_mul hB U_ne,Finsupp.add_apply,
        Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)]
    have right : (2^(E+1)*3^F*(∏ p∈C,p)).factorization q =
        (if 2=q then E+1 else 0) + (if 3=q then F else 0) + (if q∈C then 1 else 0) := by
      rw [Nat.factorization_mul power_ne V_ne,Finsupp.add_apply,
        Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
        prime_pow_value _ _ _ Nat.prime_two,prime_pow_value _ _ _ Nat.prime_three,
        prime_product_at pC q]
    by_cases q₂ : q=2
    · subst q
      have notC : 2∉C := fun h => (pr 2 (sub h)).2.1 rfl
      rw [left,right,Btwo]
      simp [E,notC,Nat.add_comm]
    by_cases q₃ : q=3
    · subst q
      have notC : 3∉C := fun h => (pr 3 (sub h)).2.2 rfl
      rw [left,right,Bthree]
      simp [F,notC]
    rw [left,right,if_neg (Ne.symm q₂),if_neg (Ne.symm q₃),zero_add]
    by_cases member : q∈C
    · have mass := incoming_mass hA hB pS (sub member) q₂ q₃ bal
      have noA := Nat.factorization_eq_zero_of_not_dvd (internal q member).1
      have eq : (∑ p∈C, (p+1).factorization q) = ∑ p∈S, (p+1).factorization q := by
        exact Finset.sum_subset sub (fun p hp hpc =>
          Nat.factorization_eq_zero_of_not_dvd (fun h => hpc ((internal q member).2 p hp h)))
      rw [noA,zero_add,← eq] at mass
      simpa only [if_pos member] using mass
    · have noB := Nat.factorization_eq_zero_of_not_dvd (fun h => member (fromB q qprime q₂ q₃ h))
      have zero : (∑ p∈C, (p+1).factorization q) = 0 :=
        Finset.sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd
          (fun h => member (closed p hp q qprime q₂ q₃ h))
      rw [noB,zero,if_neg member]
  · rw [Nat.factorization_eq_zero_of_not_prime _ qprime,Nat.factorization_eq_zero_of_not_prime _ qprime]

end Erdos1052SupplierMass
namespace Erdos1052FixedSeed

open Finset
open scoped BigOperators

/-- The whole unitary product bounds every subset's shift-to-prime ratio. -/
theorem component_ratio_lt {a e : ℕ} {C S : Finset ℕ} (sub : C ⊆ S)
    (primes : ∀ p ∈ S, p.Prime)
    (balance : (2^a+1)*(3^e+1)*(∏ p∈S, (p+1)) = 2^(a+1)*3^e*(∏ p∈S, p)) :
    (∏ p∈C, (p+1)) < 2 * (∏ p∈C, p) := by
  have positive : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (primes p hp).pos
  have seedGrowth : 2^a*3^e < (2^a+1)*(3^e+1) := by
    calc
      2^a*3^e < (2^a+1)*3^e := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
      _ ≤ (2^a+1)*(3^e+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have total : (∏ p∈S, (p+1)) < 2 * (∏ p∈S, p) := by
    by_contra h
    have below := Nat.mul_le_mul_left ((2^a+1)*(3^e+1)) (Nat.le_of_not_gt h)
    rw [balance] at below
    have above := Nat.mul_lt_mul_of_pos_right seedGrowth (by omega : 0 < 2*(∏ p∈S,p))
    have eq : 2^(a+1)*3^e*(∏ p∈S,p) = 2^a*3^e*(2*(∏ p∈S,p)) := by
      rw [Nat.pow_succ (2 : ℕ) a]
      ring
    rw [eq] at below
    exact (not_le_of_gt above) below
  classical
  have positiveD : 0 < ∏ p∈S\C, p :=
    Finset.prod_pos fun p hp => (primes p (Finset.mem_sdiff.mp hp).1).pos
  have prodLe : (∏ p∈S\C, p) ≤ ∏ p∈S\C, (p+1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  apply (Nat.mul_lt_mul_right positiveD).mp
  calc
    (∏ p∈C, (p+1))*(∏ p∈S\C, p) ≤
        (∏ p∈C, (p+1))*(∏ p∈S\C, (p+1)) := Nat.mul_le_mul_left _ prodLe
    _ = ∏ p∈S, (p+1) := by rw [mul_comm, Finset.prod_sdiff sub]
    _ < 2*(∏ p∈S, p) := total
    _ = (2*(∏ p∈C, p))*(∏ p∈S\C, p) := by rw [← Finset.prod_sdiff sub]; ac_rfl

end Erdos1052FixedSeed
namespace Erdos1052FixedSeed

/-- Positive 3-adic mass and the component product identity bound the 2-adic mass. -/
theorem two_mass_le_1209 {E F U V : ℕ} (positive : 0 < V) (ratio : U < 2 * V)
    (three : 1 ≤ F)
    (balance : (3 ^ 764 + 1) * U = 2 ^ (E + 1) * 3 ^ F * V) : E ≤ 1209 := by
  have h := Nat.mul_lt_mul_of_pos_left ratio (by positivity : 0 < (3 : ℕ)^764+1)
  rw [balance] at h
  have product : (2^E*3^F)*(2*V) < (3^764+1)*(2*V) := by
    rw [Nat.pow_succ] at h
    simpa only [mul_assoc,mul_comm,mul_left_comm] using h
  have mass : 2^E*3^F < 3^764+1 := (Nat.mul_lt_mul_right (by omega : 0<2*V)).mp product
  have hF : 3 ≤ 3^F := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 3) three
  have comparison := Nat.mul_le_mul_left (2^E) hF
  have small : 2^E ≤ 3^763 := by
    rw [show (764 : ℕ) = 763+1 by decide, pow_succ] at mass
    omega
  have gap : (3 : ℕ)^763 < 2^1210 := by
    have h41 : (3 : ℕ)^41 < 2^65 := by norm_num
    have h25 : (3 : ℕ)^25 < 2^40 := by norm_num
    calc
      (3 : ℕ)^763 = ((3 : ℕ)^41)^18 * 3^25 := by rw [← pow_mul, ← pow_add]
      _ < ((3 : ℕ)^41)^18 * 2^40 := Nat.mul_lt_mul_of_pos_left h25 (by positivity)
      _ ≤ ((2 : ℕ)^65)^18 * 2^40 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h41.le 18)
      _ = 2^1210 := by rw [← pow_mul, ← pow_add]
  by_contra hE
  have hlarge := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1210 ≤ E by omega)
  exact (not_le_of_gt (small.trans_lt gap)) hlarge

end Erdos1052FixedSeed


namespace Erdos1052SupplierMass

open Finset
open scoped BigOperators

/-- At an even repeated exponent, the complete simple support carries the 2-adic mass. -/
theorem total_shift_mass {a e : ℕ} {S : Finset ℕ} (aPos : 0<a)
    (prime : ∀ p∈S, p.Prime ∧ p≠2 ∧ p≠3) (bTwo : ((3 : ℕ)^e+1).factorization 2=1)
    (bal : (2^a+1)*(3^e+1)*(∏ p∈S,(p+1)) = 2^(a+1)*3^e*(∏ p∈S,p)) :
    (∑ p∈S, (p+1).factorization 2) = a := by
  classical
  have pS : ∀ p∈S, p.Prime := fun p hp => (prime p hp).1
  have not2 : 2∉S := fun hm => (prime 2 hm).2.1 rfl
  have noTwo : ¬2∣(2 : ℕ)^a+1 := by
    intro h
    obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : a ≠ 0)
    obtain ⟨j, hj⟩ := h
    omega
  have L : ((2^a+1)*(3^e+1)*(∏ p∈S,(p+1))).factorization 2 =
      1+∑ p∈S, (p+1).factorization 2 := by
    rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p),
      Finsupp.add_apply,Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd noTwo,bTwo,zero_add,
      Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)]
  have R : (2^(a+1)*3^e*(∏ p∈S,p)).factorization 2 = a+1 := by
    rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr fun p hp => (pS p hp).ne_zero),
      Finsupp.add_apply,Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      prime_pow_value _ _ _ Nat.prime_two,prime_pow_value _ _ _ Nat.prime_three,prime_product_at pS 2]
    simp [not2]
  have equal := L.symm.trans (by rw [bal,R])
  omega

set_option maxRecDepth 8000 in
/-- The component descended from the fixed 3-seed has at most 1209 units of 2-adic mass. -/
theorem fixed_seed_split_764 {a : ℕ} {S : Finset ℕ} (aPos : 0<a)
    (prime : ∀ p∈S, p.Prime ∧ p≠2 ∧ p≠3)
    (bal : (2^a+1)*(3^764+1)*(∏ p∈S,(p+1)) = 2^(a+1)*3^764*(∏ p∈S,p)) :
    ∃ C ⊆ S,
      (∀ q, q.Prime → q≠2 → q≠3 → q∣(3^764+1 : ℕ) → q∈C) ∧
      (∀ p∈C, ∀ q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈C) ∧
      (∀ q∈C, ¬q∣(2^a+1 : ℕ) ∧ ∀ p∈S, q∣p+1 → p∈C) ∧
      (∑ p∈C,(p+1).factorization 2) ≤ 1209 ∧
      1 ≤ (∑ p∈C,(p+1).factorization 3) ∧
      ((3^764+1)*(∏ p∈C,(p+1)) =
        2^((∑ p∈C,(p+1).factorization 2)+1)*3^(∑ p∈C,(p+1).factorization 3)*(∏ p∈C,p)) ∧
      a = (∑ p∈C,(p+1).factorization 2) + ∑ p∈S\C,(p+1).factorization 2 := by
  classical
  have Bnonzero : (3 : ℕ)^764+1 ≠ 0 := by positivity
  have Btwo : ((3 : ℕ)^764+1).factorization 2=1 := by
    have dvd : (2 : ℕ)^1 ∣ (3 : ℕ)^764+1 := by decide +kernel
    have nodvd : ¬ (2 : ℕ)^2 ∣ (3 : ℕ)^764+1 := by decide +kernel
    have lo := (Nat.prime_two.pow_dvd_iff_le_factorization Bnonzero).mp dvd
    have hi : ¬ 2 ≤ ((3 : ℕ)^764+1).factorization 2 :=
      fun h => nodvd ((Nat.prime_two.pow_dvd_iff_le_factorization Bnonzero).mpr h)
    omega
  have Bthree : ((3 : ℕ)^764+1).factorization 3=0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide +kernel)
  obtain ⟨C, sub, roots, closes, noCross⟩ :=
    exists_seed_component (by positivity) Bnonzero prime bal
  have fortyOne : 41∈C := roots 41 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have three41 : 1 ≤ (41+1 : ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have positiveF : 1 ≤ ∑ p∈C, (p+1).factorization 3 :=
    three41.trans (Finset.single_le_sum (f:=fun p => (p+1).factorization 3) (fun _ _ => Nat.zero_le _) fortyOne)
  have purePrime : ∀ p∈S, p.Prime := fun p hp => (prime p hp).1
  have prodPos : 0< ∏ p∈C,p := Finset.prod_pos fun p hp => (purePrime p (sub hp)).pos
  have ratio := Erdos1052FixedSeed.component_ratio_lt sub purePrime bal
  have component := component_product (by positivity) Bnonzero Btwo Bthree prime sub roots closes noCross bal
  have bound := Erdos1052FixedSeed.two_mass_le_1209 prodPos ratio positiveF component
  have value := total_shift_mass aPos prime Btwo bal
  have sumSplit := Finset.sum_sdiff sub (f:=fun p => (p+1).factorization 2)
  exact ⟨C,sub,roots,closes,noCross,bound,positiveF,component,by omega⟩

end Erdos1052SupplierMass

namespace Erdos1052SupplierMass

open Finset
open scoped BigOperators

/-- The 3-adic mass available to all the shifted primes is at most the repeated exponent. -/
theorem total_three_mass_le {a e A B : ℕ} {S : Finset ℕ}
    (hA : A ≠ 0) (hB : B ≠ 0) (prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (bal : A*B*(∏ p ∈ S, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ S, p)) :
    (∑ p ∈ S, (p+1).factorization 3) ≤ e := by
  classical
  have pS : ∀ p∈S, p.Prime := fun p hp => (prime p hp).1
  have not3 : 3∉S := fun hm => (prime 3 hm).2.2 rfl
  have L : (A*B*(∏ p∈S,(p+1))).factorization 3 =
      A.factorization 3 + B.factorization 3 + ∑ p∈S, (p+1).factorization 3 := by
    rw [Nat.factorization_mul (mul_ne_zero hA hB)
      (prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p), Finsupp.add_apply,
      Nat.factorization_mul hA hB, Finsupp.add_apply,
      Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)]
  have R : (2^(a+1)*3^e*(∏ p∈S,p)).factorization 3 = e := by
    rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr fun p hp => (pS p hp).ne_zero),
      Finsupp.add_apply, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      prime_pow_value _ _ _ Nat.prime_two, prime_pow_value _ _ _ Nat.prime_three, prime_product_at pS 3]
    simp [not3]
  have equal := L.symm.trans (by rw [bal, R])
  omega

/-- Removing the closed component cancels its prime products and core prime powers from the balance. -/
theorem complement_product {a e A B E F : ℕ} {C S : Finset ℕ}
    (pr : ∀ p∈S, p.Prime) (sub : C ⊆ S) (hE : E ≤ a) (hF : F ≤ e)
    (bal : A*B*(∏ p∈S,(p+1)) = 2^(a+1)*3^e*(∏ p∈S,p))
    (fixed : B*(∏ p∈C,(p+1)) = 2^(E+1)*3^F*(∏ p∈C,p)) :
    A*(∏ p∈S\C,(p+1)) = 2^(a-E)*3^(e-F)*(∏ p∈S\C,p) := by
  classical
  have shifted : (∏ p∈S\C,(p+1))*(∏ p∈C,(p+1)) = ∏ p∈S,(p+1) :=
    Finset.prod_sdiff sub
  have primes : (∏ p∈S\C,p)*(∏ p∈C,p) = ∏ p∈S,p :=
    Finset.prod_sdiff sub
  have h2 : (2 : ℕ)^(E+1) * 2^(a-E) = 2^(a+1) := by
    rw [← pow_add]
    congr 1
    omega
  have h3 : (3 : ℕ)^F * 3^(e-F) = 3^e := by
    rw [← pow_add, Nat.add_sub_of_le hF]
  have equality :
      (B*(∏ p∈C,(p+1)))*(A*(∏ p∈S\C,(p+1))) =
        (2^(E+1)*3^F*(∏ p∈C,p))*(2^(a-E)*3^(e-F)*(∏ p∈S\C,p)) := by
    calc
      _ = A*B*((∏ p∈S\C,(p+1))*(∏ p∈C,(p+1))) := by ring
      _ = 2^(a+1)*3^e*(∏ p∈S,p) := shifted ▸ bal
      _ = (2^(E+1)*2^(a-E))*(3^F*3^(e-F))*((∏ p∈S\C,p)*(∏ p∈C,p)) := by
        rw [h2, h3, primes]
      _ = _ := by ring
  rw [fixed] at equality
  have pos : 0 < 2^(E+1)*3^F*(∏ p∈C,p) := by
    have : 0 < ∏ p∈C,p := Finset.prod_pos fun p hp => (pr p (sub hp)).pos
    positivity
  exact Nat.eq_of_mul_eq_mul_left pos equality

end Erdos1052SupplierMass


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H1_R1

open scoped BigOperators

/-- Uniform bound on the number of shifted primes coprime to 3 in the residual balance. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (a b f : ℕ) (D : Finset ℕ), 0 < a → a % 2 = 0 →
    b ≤ a → a ≤ b + 1209 → f ≤ 763 →
    (∀ p ∈ D, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    (2^a+1)*(∏ p ∈ D,(p+1)) = 2^b*3^f*(∏ p ∈ D,p) →
    (D.filter (fun p => ¬ 3 ∣ p+1)).card ≤ K

/-- Uniform bound on each 2-adic valuation among those residual shifted primes. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (a b f : ℕ) (D : Finset ℕ), 0 < a → a % 2 = 0 →
    b ≤ a → a ≤ b + 1209 → f ≤ 763 →
    (∀ p ∈ D, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    (2^a+1)*(∏ p ∈ D,(p+1)) = 2^b*3^f*(∏ p ∈ D,p) →
    ∀ p ∈ D.filter (fun p => ¬ 3 ∣ p+1), (p+1).factorization 2 ≤ K

set_option maxRecDepth 8000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3.H1 := by
  classical
  rintro ⟨count, hc⟩ ⟨weight, hw⟩
  refine ⟨1209 + count * weight, ?_⟩
  intro a apos even S prime three hbalance
  have pr : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := fun p hp =>
    ⟨(prime p hp).1, (prime p hp).2, fun eq => three (eq ▸ hp)⟩
  have bal : (2^a+1)*(3^764+1)*(∏ p ∈ S, (p+1)) =
      2^(a+1)*3^764*(∏ p ∈ S, p) := by
    simpa only [Nat.add_comm (1 : ℕ) (3^764)] using hbalance
  obtain ⟨C, sub, _, _, _, fixedTwo, posThree, component, splitTwo⟩ :=
    Erdos1052SupplierMass.fixed_seed_split_764 apos pr bal
  let E := ∑ p ∈ C, (p+1).factorization 2
  let F := ∑ p ∈ C, (p+1).factorization 3
  have Fle : F ≤ 764 :=
    (Finset.sum_le_sum_of_subset sub : F ≤ ∑ p ∈ S, (p+1).factorization 3).trans
      (Erdos1052SupplierMass.total_three_mass_le (by positivity) (by positivity) pr bal)
  have Ele : E ≤ a := by rw [splitTwo]; exact Nat.le_add_right _ _
  have hleft : a ≤ (a - E) + 1209 := by
    change E ≤ 1209 at fixedTwo
    omega
  have hthree : 764 - F ≤ 763 := by
    change 1 ≤ F at posThree
    omega
  let D := S \ C
  have prD : ∀ p ∈ D, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 :=
    fun p hp => pr p (Finset.mem_sdiff.mp hp).1
  have residual : (2^a+1)*(∏ p ∈ D,(p+1)) = 2^(a-E)*3^(764-F)*(∏ p ∈ D,p) :=
    Erdos1052SupplierMass.complement_product (a := a) (e := 764)
      (A := 2^a+1) (B := 3^764+1) (E := E) (F := F)
      (fun p hp => (pr p hp).1) sub Ele Fle bal component
  let T := S.filter (fun p => ¬ 3 ∣ p+1)
  let w : ℕ → ℕ := fun p => (p+1).factorization 2
  have relevant : T \ C = D.filter (fun p => ¬ 3 ∣ p+1) := by
    ext p
    simp only [T, D, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have inside : (∑ p ∈ T ∩ C, w p) ≤ 1209 :=
    (Finset.sum_le_sum_of_subset (Finset.inter_subset_right : T ∩ C ⊆ C)).trans fixedTwo
  have outside : (∑ p ∈ T \ C, w p) ≤ count * weight := by
    rw [relevant]
    calc
      _ ≤ ∑ p ∈ D.filter (fun p => ¬ 3 ∣ p+1), weight :=
        Finset.sum_le_sum fun p hp =>
          hw a (a-E) (764-F) D apos even (Nat.sub_le _ _) hleft hthree prD residual p hp
      _ ≤ _ := by
        have bounded := hc a (a-E) (764-F) D apos even (Nat.sub_le _ _) hleft hthree prD residual
        simpa using Nat.mul_le_mul_right weight bounded
  change (∑ p ∈ T, w p) ≤ _
  rw [← Finset.sum_sdiff (Finset.inter_subset_left : T ∩ C ⊆ T)]
  have diff : T \ (T ∩ C) = T \ C := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [diff]
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H1_R1
