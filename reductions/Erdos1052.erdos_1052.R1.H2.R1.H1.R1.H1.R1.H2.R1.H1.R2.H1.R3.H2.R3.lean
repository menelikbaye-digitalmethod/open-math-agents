import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3

/-!
# Bounding the children of binary prime factors for the 3^11 branch

Let a be the binary exponent. The roots are the primes q>3 that divide
2^a+1. Their children are the primes p>3 dividing at least one q+1.
This reduction only asks for uniform bounds on large children, divided
according to q modulo 8. A bound X on the children bounds a by an explicit
quadratic polynomial in the binary logarithm of X+1.

The root graph and prime support follow the earlier unitary-product method.
The 19-present branch is @npnelson's #42323. The nine-prime cancellation
comes from #66051. The prime-root growth discussion in notes #258757 and
#377137 inspired the first-layer question. The counting argument below
also applies when the odd exponent a is composite.
-/

/- Immediate child products for all odd binary exponents in the 3^11 case. -/

/- Factorization of the binary successor away from the unique repeated odd component. -/

namespace OMA.ElevenBinarySquarefree
open Finset

theorem valued {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (eleven : n.factorization 3 = 11) (ha : a = n.factorization 2) (odd : Odd a) :
    (2^a+1 = 3^((2^a+1).factorization 3) * ∏ q ∈ (2^a+1).primeFactors.erase 3, q) ∧
    (2^a+1).factorization 3 ≤ 11 ∧
    ∀ q ∈ (2^a+1).primeFactors.erase 3, q ∈ n.primeFactors ∧ n.factorization q=1 := by
  have apos : 0 < a := by obtain ⟨k,h⟩ := odd; omega
  let m : ℕ := 2^a+1
  have hn0 : n ≠ 0 := hn.2.ne'
  have hm0 : m ≠ 0 := by dsimp [m]; positivity
  have evenTwo : 2 ∣ 2^a := dvd_pow_self _ (by omega : a ≠ 0)
  have oddM : ¬ 2 ∣ m := by dsimp [m]; omega
  have h2n : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  have divides : m ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn]
    simpa [m,ha,Nat.add_comm] using
      (dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) h2n)
  have div3 : 3 ∣ m := by simpa [m] using odd.nat_add_dvd_pow_add_pow 2 1
  have h3m := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,div3,hm0⟩
  have cap := (Nat.factorization_le_iff_dvd hm0 (by positivity : 2*n ≠ 0)).mpr divides 3
  rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣2), zero_add, eleven] at cap
  have support (q : ℕ) (hq : q ∈ m.primeFactors.erase 3) :
      q ∈ n.primeFactors ∧ n.factorization q = 1 ∧ m.factorization q = 1 := by
    obtain ⟨hq3,hqm⟩ := mem_erase.mp hq
    obtain ⟨prime,divM,_⟩ := Nat.mem_primeFactors.mp hqm
    have hq2 : q ≠ 2 := fun h => oddM (h ▸ divM)
    have hq2nd : ¬q ∣ 2 := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
    have divN := (prime.dvd_mul.mp (divM.trans divides)).resolve_left hq2nd
    have posN := prime.factorization_pos_of_dvd hn0 divN
    have small : ¬2 ≤ n.factorization q := fun h => hq3
      ((unique q).mp ⟨prime,hq2,(prime.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    have leN := (Nat.factorization_le_iff_dvd hm0 (by positivity : 2*n ≠ 0)).mpr divides q
    rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq2nd, zero_add] at leN
    have posM := prime.factorization_pos_of_dvd hm0 divM
    exact ⟨Nat.mem_primeFactors.mpr ⟨prime,divN,hn0⟩,by omega,by omega⟩
  refine ⟨?_,cap,fun q hq => ⟨(support q hq).1,(support q hq).2.1⟩⟩
  change m = 3^(m.factorization 3) * ∏ q ∈ m.primeFactors.erase 3, q
  calc
    m = ∏ q ∈ m.primeFactors, q^m.factorization q :=
      Nat.prod_primeFactors_pow_factorization hm0
    _ = 3^m.factorization 3 * (∏ q ∈ m.primeFactors.erase 3, q^m.factorization q) :=
      (mul_prod_erase _ _ h3m).symm
    _ = _ := by
      apply congrArg (fun x => 3^(m.factorization 3) * x)
      exact prod_congr rfl (fun q hq => by rw [(support q hq).2.2,pow_one])

theorem bounded {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (eleven : n.factorization 3 = 11) (ha : a = n.factorization 2) (odd : Odd a) :
    (∏ q ∈ (2^a+1).primeFactors.erase 3, q) ≤ 2^a+1 ∧
    2^a+1 ≤ 3^11 * (∏ q ∈ (2^a+1).primeFactors.erase 3, q) ∧
    ∀ q ∈ (2^a+1).primeFactors.erase 3, q ∈ n.primeFactors ∧ n.factorization q=1 := by
  obtain ⟨eqn,cap,sup⟩ := valued hn unique eleven ha odd
  refine ⟨?_,?_,sup⟩
  · calc
      _ = 1 * (∏ q ∈ (2^a+1).primeFactors.erase 3, q) := (one_mul _).symm
      _ ≤ _ := (Nat.mul_le_mul_right _ (show 1 ≤ 3^((2^a+1).factorization 3) by exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide)))).trans_eq eqn.symm
  · exact eqn.le.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<3) cap))

theorem binary {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (ha : a = n.factorization 2) (ap : a.Prime) (h3a : 3 < a) :
    (2^a+1 = 3 * ∏ q ∈ (2^a+1).primeFactors.erase 3, q) ∧
    ∀ q ∈ (2^a+1).primeFactors.erase 3, q ∈ n.primeFactors ∧ n.factorization q=1 := by
  let m : ℕ := 2^a+1
  have hn0 : n ≠ 0 := hn.2.ne'
  have hm0 : m ≠ 0 := by dsimp [m]; positivity
  have evenTwo : 2 ∣ 2^a := dvd_pow_self _ (by omega : a ≠ 0)
  have oddM : ¬ 2 ∣ m := by dsimp [m]; omega
  have h2n : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  have divides : m ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn]
    simpa [m,ha,Nat.add_comm] using
      (dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) h2n)
  have ha3 : ¬ 3 ∣ a := fun h => (by omega : 3 ≠ a)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three ap).mp h)
  have oddA := ap.odd_of_ne_two (by omega)
  have modA : a % 6 = 1 ∨ a % 6 = 5 := by
    rw [Nat.odd_iff] at oddA
    omega
  have decomp : 2 ^ a = 2^(a%6) * ((2:ℕ)^6)^(a/6) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  have mod9 : 2^a ≡ 2^(a%6) [MOD 9] := by
    conv_lhs => rw [decomp]
    simpa using (Nat.ModEq.refl (2^(a%6))).mul
      ((show (2:ℕ)^6 ≡ 1 [MOD 9] by decide).pow (a/6))
  change 2^a % 9 = 2^(a%6) % 9 at mod9
  have h3 : 3 ∣ m ∧ ¬ 9 ∣ m := by
    dsimp [m]
    rcases modA with h | h <;> rw [h] at mod9 <;> norm_num at mod9 <;> omega
  have h3m := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3.1,hm0⟩
  have h3pos := Nat.prime_three.factorization_pos_of_dvd hm0 h3.1
  have h3small : ¬ 2 ≤ m.factorization 3 :=
    fun h => h3.2 ((Nat.prime_three.pow_dvd_iff_le_factorization hm0).mpr h)
  have h3val : m.factorization 3 = 1 := by omega
  have support (q : ℕ) (hq : q ∈ m.primeFactors.erase 3) :
      q ∈ n.primeFactors ∧ n.factorization q = 1 ∧ m.factorization q = 1 := by
    obtain ⟨hq3,hqm⟩ := mem_erase.mp hq
    obtain ⟨prime,divM,_⟩ := Nat.mem_primeFactors.mp hqm
    have hq2 : q ≠ 2 := fun h => oddM (h ▸ divM)
    have hq2nd : ¬q ∣ 2 := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
    have divN := (prime.dvd_mul.mp (divM.trans divides)).resolve_left hq2nd
    have posN := prime.factorization_pos_of_dvd hn0 divN
    have small : ¬2 ≤ n.factorization q := fun h => hq3
      ((unique q).mp ⟨prime,hq2,(prime.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    have leN := (Nat.factorization_le_iff_dvd hm0 (by positivity : 2*n ≠ 0)).mpr divides q
    rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq2nd, zero_add] at leN
    have posM := prime.factorization_pos_of_dvd hm0 divM
    exact ⟨Nat.mem_primeFactors.mpr ⟨prime,divN,hn0⟩,by omega,by omega⟩
  refine ⟨?_,fun q hq => ⟨(support q hq).1,(support q hq).2.1⟩⟩
  change m = 3 * ∏ q ∈ m.primeFactors.erase 3, q
  calc
    m = ∏ q ∈ m.primeFactors, q^m.factorization q :=
      Nat.prod_primeFactors_pow_factorization hm0
    _ = (∏ q ∈ m.primeFactors.erase 3, q^m.factorization q) * 3^m.factorization 3 :=
      (prod_erase_mul _ _ h3m).symm
    _ = 3 * ∏ q ∈ m.primeFactors.erase 3, q := by
      rw [h3val,pow_one,mul_comm]
      congr 1
      exact prod_congr rfl (fun q hq => by rw [(support q hq).2.2,pow_one])

end OMA.ElevenBinarySquarefree

namespace OMA.ElevenExceptionalRoots

theorem residue {a r : ℕ} (oa : Odd a) (hr : r.Prime) (hd : r ∣ 2^a+1) :
    r%8 = 1 ∨ r%8 = 3 := by
  let _ : Fact r.Prime := ⟨hr⟩
  obtain ⟨k,rfl⟩ := oa
  have h2 : r ≠ 2 := by
    rintro rfl
    have even : 2 ∣ 2^(2*k+1) := dvd_pow_self _ (by omega)
    exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_right even).mp hd)
  apply (ZMod.exists_sq_eq_neg_two_iff h2).mp
  have hz := (ZMod.natCast_eq_zero_iff (2^(2*k+1)+1) r).mpr hd
  push_cast at hz
  refine ⟨(2 : ZMod r)^(k+1), ?_⟩
  rw [← pow_add, show k+1+(k+1)=2*k+1+1 by omega, pow_succ]
  linear_combination -2 * hz

end OMA.ElevenExceptionalRoots

/- The product of the immediate ordinary children of binary roots. The point of
taking the entire product of the successors is that at every odd prime its
valuation is bounded by the corresponding valuation in the unitary perfect number. -/

namespace OMA.ElevenRootChildren

open Finset

theorem product_bound {n : ℕ} {R : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (roots : ∀ q∈R, q∈n.primeFactors ∧ n.factorization q=1)
    (res : ∀ q∈R, q%8=1 ∨ q%8=3) :
    let D := ∏ q∈R,(q+1)
    let L := D.primeFactors.filter (fun p => 3<p)
    D ≤ 3^(D.factorization 3)*4^R.card*(∏p∈L,p) := by
  classical
  intro D L
  have dn : D∣2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn]
    have same : D = ∏ q∈R,(1+q^n.factorization q) := by
      apply prod_congr rfl
      intro q hq
      simp [(roots q hq).2,Nat.add_comm]
    rw [same]
    exact prod_dvd_prod_of_subset _ _ _ (fun q hq => (roots q hq).1)
  have dp : 0<D := prod_pos (fun q _ => by omega)
  let U := 3^(D.factorization 3)*4^R.card*(∏p∈L,p)
  have prodP : 0<∏p∈L,p := prod_pos fun p hp => by
    have h := (mem_filter.mp (show p∈D.primeFactors.filter (fun z => 3<z) from hp)).2
    omega
  have up : 0<U := by dsimp only [U]; positivity
  have oddval {p : ℕ} (pp : p.Prime) (p2 : p≠2) : D.factorization p ≤ n.factorization p := by
    have h := (Nat.factorization_le_iff_dvd dp.ne' (Nat.mul_ne_zero (by decide) hn.2.ne')).mpr dn p
    have z : (2:ℕ).factorization p=0 := Nat.factorization_eq_zero_of_not_dvd
      (fun d => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d))
    simpa only [Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne',Finsupp.add_apply,z,zero_add] using h
  have twoD : D.factorization 2 ≤ R.card*2 := by
    change (∏q∈R,(q+1)).factorization 2 ≤ _
    rw [Nat.factorization_prod_apply (fun (q : ℕ) _ => Nat.succ_ne_zero q)]
    calc
      _ ≤ ∑ _∈R,(2:ℕ) := by
        apply sum_le_sum
        intro q hq
        by_contra! hi
        have d := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mpr
          (show 3≤(q+1).factorization 2 from hi)
        have h8 : 8∣q+1 := d
        rcases res q hq with h|h <;> omega
      _ = _ := by simp
  have divides : D∣U := by
    apply (Nat.factorization_le_iff_dvd dp.ne' up.ne').mp
    intro p
    by_cases mem : p∈D.primeFactors
    · have pp := Nat.prime_of_mem_primeFactors mem
      by_cases two : p=2
      · subst p
        have d : 2^(R.card*2)∣U := by
          dsimp only [U]
          rw [Nat.mul_comm R.card, pow_mul]
          exact (dvd_mul_left (4^R.card) (3^(D.factorization 3))).mul_right _
        exact twoD.trans ((Nat.prime_two.pow_dvd_iff_le_factorization up.ne').mp d)
      by_cases three : p=3
      · subst p
        have d : 3^(D.factorization 3)∣U := by
          exact (dvd_mul_right (3^(D.factorization 3)) (4^R.card)).mul_right _
        exact (Nat.prime_three.pow_dvd_iff_le_factorization up.ne').mp d
      have high : 3<p := by have := pp.two_le; omega
      have single : n.factorization p≤1 := by
        by_contra! h
        exact three ((unique p).mp ⟨pp,two,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
      have pl : p∈L := mem_filter.mpr ⟨mem,high⟩
      have d : p∣U := (dvd_prod_of_mem (fun q : ℕ => q) pl).mul_left _
      exact ((oddval pp two).trans single).trans (pp.factorization_pos_of_dvd up.ne' d)
    · have nd : ¬p∣D ∨ ¬p.Prime := by
        by_contra! h
        exact mem (Nat.mem_primeFactors.mpr ⟨h.2,h.1,dp.ne'⟩)
      rcases nd with h|h
      · rw [Nat.factorization_eq_zero_of_not_dvd h]; exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ h]; exact Nat.zero_le _
  exact Nat.le_of_dvd up divides

/-- The seed and all its ordinary successors are disjoint components of the same
unitary divisor sum. Their combined ternary valuation is at most eleven. -/
theorem combined_three {n a : ℕ} {R : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (he : n.factorization 3=11) (ha : a=n.factorization 2) (apos : 0<a)
    (roots : ∀q∈R,q∈n.primeFactors ∧ n.factorization q=1) (oddRoots : 2∉R) :
    (2^a+1).factorization 3+(∏ q∈R,(q+1)).factorization 3 ≤ 11 := by
  have hm : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (ha ▸ apos.ne'),hn.2.ne'⟩
  have sub : insert 2 R ⊆ n.primeFactors := insert_subset hm (fun q hq => (roots q hq).1)
  have setdvd := Finset.prod_dvd_prod_of_subset _ _
    (fun p => 1+p^n.factorization p) sub
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn,prod_insert oddRoots,←ha] at setdvd
  have eq : (∏q∈R,(1+q^n.factorization q))=(∏q∈R,(q+1)) := by
    exact prod_congr rfl fun q hq => by simp [(roots q hq).2,Nat.add_comm]
  rw [eq,Nat.add_comm 1 (2^a)] at setdvd
  have dp : (∏q∈R,(q+1))≠0 := prod_ne_zero_iff.mpr (fun (q : ℕ) _ => Nat.succ_ne_zero q)
  have h := (Nat.factorization_le_iff_dvd
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) dp) (Nat.mul_ne_zero (by decide) hn.2.ne')).mpr setdvd 3
  have zero : (2:ℕ).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  simpa only [Nat.factorization_mul (Nat.succ_ne_zero _) dp, Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne',
    Finsupp.add_apply,zero,zero_add,he] using h

end OMA.ElevenRootChildren

/- The immediate ordinary children of binary root primes, as in desk note #377137.
The seed and its children share the eleven available copies of three. -/

namespace OMA.ElevenRootChildren

open Finset

theorem actual_sharp {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (eleven : n.factorization 3=11)
    (ha : a=n.factorization 2) (odd : Odd a) :
    let R := (2^a+1).primeFactors.erase 3
    let D := ∏ q∈R,(q+1)
    let L := D.primeFactors.filter (fun p => 3<p)
    2^a < 3^11*4^R.card*(∏p∈L,p) ∧ (∏q∈R,q) ≤ 2^a+1 := by
  intro R D L
  obtain ⟨seed,_,roots⟩ := OMA.ElevenBinarySquarefree.valued hn unique eleven ha odd
  have res (q : ℕ) (hq : q∈R) : q%8=1 ∨ q%8=3 := by
    have m : q∈(2^a+1).primeFactors := (mem_erase.mp hq).2
    exact OMA.ElevenExceptionalRoots.residue odd (Nat.prime_of_mem_primeFactors m)
      (Nat.dvd_of_mem_primeFactors m)
  have cap := product_bound (R:=R) hn unique roots res
  change D ≤ 3^(D.factorization 3)*4^R.card*(∏p∈L,p) at cap
  have apos : 0<a := by obtain ⟨k,h⟩ := odd; omega
  have nr : 2∉R := by intro h; rcases res 2 h with z|z <;> omega
  have joint := combined_three (R:=R) hn eleven ha apos roots nr
  change (2^a+1).factorization 3+D.factorization 3≤11 at joint
  let t := (2^a+1).factorization 3
  change 2^a+1=3^t*(∏q∈R,q) at seed
  have monotone : (∏q∈R,q) ≤ D := prod_le_prod' (fun q _ => Nat.le_succ q)
  constructor
  · calc
      2^a < 2^a+1 := Nat.lt_succ_self _
      _ = 3^t*(∏q∈R,q) := seed
      _ ≤ 3^t*D := Nat.mul_le_mul_left _ monotone
      _ ≤ 3^t*(3^(D.factorization 3)*4^R.card*(∏p∈L,p)) := Nat.mul_le_mul_left _ cap
      _ = 3^(t+D.factorization 3)*4^R.card*(∏p∈L,p) := by rw [pow_add]; ring
      _ ≤ 3^11*4^R.card*(∏p∈L,p) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) joint))
  · rw [seed]
    exact Nat.le_mul_of_pos_left _ (by positivity)

theorem actual {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (eleven : n.factorization 3=11)
    (ha : a=n.factorization 2) (odd : Odd a) :
    let R := (2^a+1).primeFactors.erase 3
    let D := ∏ q∈R,(q+1)
    let L := D.primeFactors.filter (fun p => 3<p)
    2^a < 3^22*4^R.card*(∏p∈L,p) ∧ (∏q∈R,q) ≤ 2^a+1 := by
  intro R D L
  obtain ⟨lower,upper⟩ := actual_sharp hn unique eleven ha odd
  refine ⟨lower.trans_le ?_,upper⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 3^11≤3^22))

end OMA.ElevenRootChildren

/- A finite graph in which each vertex has at most one incoming parent
has at least as many terminal vertices as any chosen subset of roots. -/

open Finset

namespace OMA.ElevenRootTerminals

theorem count {V R : Finset ℕ} (edge : ℕ→ℕ→Prop) [DecidableRel edge] (subset : R⊆V)
    (root : ∀r∈R, ∀u∈V, ¬edge u r)
    (unique : ∀v∈V, ∀u∈V, ∀w∈V, edge u v → edge w v → u=w) :
    R.card ≤ (V.filter (fun u => ∀v∈V, ¬edge u v)).card := by
  classical
  let T := V.filter (fun u => ∀v∈V, ¬edge u v)
  have child (u : ℕ) (hu : u∈V\T) : ∃v∈V\R, edge u v := by
    obtain ⟨uv,ut⟩ := mem_sdiff.mp hu
    have out : ¬∀v∈V, ¬edge u v := fun h => ut (mem_filter.mpr ⟨uv,h⟩)
    push Not at out
    obtain ⟨v,hv,e⟩ := out
    exact ⟨v,mem_sdiff.mpr ⟨hv,fun hr => root v hr u uv e⟩,e⟩
  let f := fun u => if h : u∈V\T then (child u h).choose else u
  have spec {u : ℕ} (hu : u∈V\T) : f u∈V\R ∧ edge u (f u) := by
    simpa only [f,dif_pos hu] using (child u hu).choose_spec
  have comp : (V\T).card ≤ (V\R).card := by
    apply card_le_card_of_injOn f
    · exact fun u hu => (spec hu).1
    · intro u hu w hw eq
      have a := spec hu
      have b := spec hw
      exact unique (f u) (mem_sdiff.mp a.1).1 u (mem_sdiff.mp hu).1 w
        (mem_sdiff.mp hw).1 a.2 (eq ▸ b.2)
  have hR := card_sdiff_add_card_eq_card subset
  have hT := card_sdiff_add_card_eq_card (show T⊆V from filter_subset _ _)
  change R.card ≤ T.card
  omega

end OMA.ElevenRootTerminals

/- Valuation capacities in the stripped exponent-eleven balance. -/

open Finset

namespace OMA.ElevenStrippedValuations

private theorem valuation {a r : ℕ} {V : Finset ℕ}
    (hP : ∀p∈V,p.Prime ∧ p≠2) (miss : ∀p∈V, ¬r∣p)
    (E : (2^a+1)*2^18*(∏p∈V,(p+1))=2^(a+1)*(3^6*209)*(∏p∈V,p)) :
    (2^a+1).factorization r + (2^18 : ℕ).factorization r + (∑p∈V,(p+1).factorization r) =
      (2^(a+1)).factorization r + (3^6*209 : ℕ).factorization r := by
  have vn : (∏p∈V,p)≠0 := prod_ne_zero_iff.mpr (fun p hp => (hP p hp).1.ne_zero)
  have sn : (∏p∈V,(p+1))≠0 := prod_ne_zero_iff.mpr (fun p _ => by omega)
  have v0 : (∏p∈V,p).factorization r=0 := by
    rw [Nat.factorization_prod_apply (fun p hp => (hP p hp).1.ne_zero)]
    exact sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd (miss p hp)
  have mul {x y : ℕ} (hx : x≠0) (hy : y≠0) :
      (x*y).factorization r=x.factorization r+y.factorization r := by
    rw [Nat.factorization_mul hx hy,Finsupp.add_apply]
  calc
    _ = ((2^a+1)*2^18*(∏p∈V,(p+1))).factorization r := by
      rw [mul (by positivity) sn,mul (by positivity) (by decide),
        Nat.factorization_prod_apply (fun p _ => by omega)]
    _ = (2^(a+1)*(3^6*209)*(∏p∈V,p)).factorization r := by rw [E]
    _ = _ := by rw [mul (by positivity) vn,v0,add_zero,mul (by positivity) (by decide)]

theorem odd_budget {a r : ℕ} {V : Finset ℕ} (hr : r.Prime) (r2 : r≠2) (out : r∉V)
    (hP : ∀p∈V,p.Prime ∧ p≠2)
    (E : (2^a+1)*2^18*(∏p∈V,(p+1))=2^(a+1)*(3^6*209)*(∏p∈V,p)) :
    (2^a+1).factorization r + (∑p∈V,(p+1).factorization r) =
      (3^6*209 : ℕ).factorization r := by
  have missing (k : ℕ) : (2^k).factorization r=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => r2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)))
  have v := valuation hP (fun p hp h => out (((Nat.prime_dvd_prime_iff_eq hr (hP p hp).1).mp h) ▸ hp)) E
  simpa only [missing,zero_add,add_zero] using v

theorem two_budget {a : ℕ} {V : Finset ℕ} (hP : ∀p∈V,p.Prime ∧ p≠2)
    (E : (2^a+1)*2^18*(∏p∈V,(p+1))=2^(a+1)*(3^6*209)*(∏p∈V,p)) :
    18 + (∑p∈V,(p+1).factorization 2) ≤ a+1 := by
  have v := valuation hP (fun p hp h => (hP p hp).2
    (((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp h).symm)) E
  have fixed : (3^6*209 : ℕ).factorization 2=0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [Nat.factorization_pow_self Nat.prime_two,Nat.factorization_pow_self Nat.prime_two,fixed] at v
  omega

end OMA.ElevenStrippedValuations

/- Distinct Mersenne primes at least eleven consume at least five, seven,
nine, and so on in the binary valuation of their shifted product. -/

namespace OMA.ElevenMersennePacking
open Finset

private theorem odd_sum (J : Finset ℕ) :
    ∀ b : ℕ, (∀j∈J, Odd j ∧ 2*b+1≤j) →
      J.card*(J.card+2*b) ≤ ∑ j∈J,j := by
  classical
  induction J using Finset.induction_on_min with
  | empty => simp
  | insert a J first ih =>
    intro b good
    have amin := good a (mem_insert_self _ _)
    have miss : a∉J := fun ma => (lt_irrefl a) (first a ma)
    have next (j : ℕ) (mj : j∈J) : Odd j ∧ 2*(b+1)+1≤j := by
      have jj := good j (mem_insert_of_mem mj)
      refine ⟨jj.1,?_⟩
      have lt := first j mj
      obtain ⟨i,hi⟩ := amin.1
      obtain ⟨t,ht⟩ := jj.1
      omega
    have rest := ih (b+1) next
    rw [card_insert_of_notMem miss, sum_insert miss]
    nlinarith only [rest, amin.2]

theorem weight {L : Finset ℕ}
    (prime : ∀p∈L,p.Prime) (large : ∀p∈L,11≤p)
    (form : ∀p∈L,∃j : ℕ,p+1=2^j) :
    L.card*(L.card+4) ≤ ∑p∈L,(p+1).factorization 2 := by
  classical
  let f := fun p : ℕ => (p+1).factorization 2
  have eqn {p : ℕ} (hp : p∈L) : p+1=2^(f p) := by
    obtain ⟨j,hj⟩ := form p hp
    have val : f p=j := by
      dsimp only [f]
      rw [hj,Nat.factorization_pow_self Nat.prime_two]
    rwa [val]
  have inject : Set.InjOn f ↑L := by
    intro p hp q hq same
    have eq := (eqn hp).trans ((congrArg (fun i : ℕ => 2^i) same).trans (eqn hq).symm)
    omega
  have good (j : ℕ) (hj : j∈L.image f) : Odd j ∧ 2*2+1≤j := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    have before : 3<f p := by
      by_contra! short
      have h := Nat.pow_le_pow_right (by decide : 0<2) short
      have ex := eqn hp
      have lo := large p hp
      omega
    have mers : (2^(f p)-1).Prime := by
      rw [←eqn hp,Nat.add_sub_cancel]
      exact prime p hp
    have ep := (Nat.prime_of_pow_sub_one_prime (show f p≠1 by omega) mers).2
    have odd := ep.odd_of_ne_two (by omega)
    refine ⟨odd,?_⟩
    obtain ⟨t,ht⟩ := odd
    omega
  have w := odd_sum (L.image f) 2 good
  rw [Finset.card_image_of_injOn inject, Finset.sum_image inject] at w
  exact w

theorem bound {L : Finset ℕ} {a : ℕ}
    (prime : ∀p∈L,p.Prime) (large : ∀p∈L,11≤p)
    (form : ∀p∈L,∃j : ℕ,p+1=2^j)
    (budget : (∑p∈L,(p+1).factorization 2)≤a-17) :
    L.card*(L.card+4)≤a-17 :=
  (weight prime large form).trans budget

end OMA.ElevenMersennePacking

/- Bound the number of ordinary binary factors by the dyadic cost of distinct Mersenne terminals. -/
namespace OMA.ElevenRootPacking
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)

/- The following two lemmas are the fixed-prime cancellation of #66051,
using @studer's six-prime strip and @npnelson's ordinary-prime support. -/
private theorem ordinary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 11) :
    let a := padicValNat 2 n
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ 3 ∉ P ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → (q ∈ P ↔ q ∣ n)) ∧
    ({7,17,67,83,331,661}:Finset ℕ) ⊆ P ∧
    (2^a+1)*(1+3^11)*(∏ p∈P,(p+1)) = 2^(a+1)*3^11*(∏ p∈P,p) := by
  have hn0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr h2 h3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun hh =>
      h3 ((hu r).mp ⟨pr, h2, (pr.pow_dvd_iff_le_factorization hn0).mpr hh⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  obtain ⟨hp,E⟩ := kernel_balance_one hn h3 (by norm_num) hs
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨child,_,_,_,_,_,seed,_⟩ := facts hp (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  refine ⟨hp, by simp, ?_, E1052Strip.forced_fixed child seed, E⟩
  intro q hq q2 q3
  simp [Nat.mem_primeFactors,hq,hn0,q2,q3]

private theorem supports {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 11)
    (h5 : 5 ∣ n) (h11 : 11 ∣ n) (h19 : 19 ∣ n) :
    let a := padicValNat 2 n
    ∃ R V : Finset ℕ, (∀ p, p ∈ R ↔ p.Prime ∧ p ∣ n ∧ p ∉ ({2,3,7,17,67,83,331,661} : Finset ℕ)) ∧
      (2^a+1)*2^13*(∏ p∈R,(p+1)) = 2^(a+1)*3^8*(∏ p∈R,p) ∧
      (∀ p, p ∈ V ↔ p.Prime ∧ p ∣ n ∧
      p ∉ ({2,3,5,7,11,17,19,67,83,331,661} : Finset ℕ)) ∧
      (2^a+1)*2^18*(∏ p∈V,(p+1)) = 2^(a+1)*(3^6*209)*(∏ p∈V,p) := by
  let F := ({7,17,67,83,331,661} : Finset ℕ)
  let T := ({5,11,19} : Finset ℕ)
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
  let R := P \ F
  let V := R \ T
  obtain ⟨hp,h3,memP,core,E⟩ := ordinary hn hu he
  have hR := E1052Strip.strip_eleven core E
  change (2^(padicValNat 2 n)+1)*8192*(∏ p∈R,(p+1)) =
    2^(padicValNat 2 n+1)*6561*(∏ p∈R,p) at hR
  have p5 : 5 ∈ P := (memP 5 (by decide) (by decide) (by decide)).mpr h5
  have p11 : 11 ∈ P := (memP 11 (by decide) (by decide) (by decide)).mpr h11
  have p19 : 19 ∈ P := (memP 19 (by decide) (by decide) (by decide)).mpr h19
  have sub : T ⊆ R := by
    intro p h
    simp only [T,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact mem_sdiff.mpr ⟨p5,by decide⟩
    · exact mem_sdiff.mpr ⟨p11,by decide⟩
    · exact mem_sdiff.mpr ⟨p19,by decide⟩
  refine ⟨R, V, ?_, hR, ?_, ?_⟩
  · intro p
    have hn0 : n ≠ 0 := hn.2.ne'
    have hset : ({2,3,7,17,67,83,331,661} : Finset ℕ) = ({2,3} : Finset ℕ) ∪ F := by decide
    simp only [hset,R,P,mem_sdiff,mem_filter,mem_erase,mem_singleton,mem_union,mem_insert,
      Nat.mem_primeFactors,not_or]
    tauto
  · intro p
    have hn0 : n ≠ 0 := hn.2.ne'
    have hset : ({2,3,5,7,11,17,19,67,83,331,661} : Finset ℕ) = (({2,3} : Finset ℕ) ∪ F) ∪ T := by decide
    simp only [hset,V,R,P,mem_sdiff,mem_filter,mem_erase,mem_singleton,mem_union,
      mem_insert,Nat.mem_primeFactors,not_or]
    tauto
  · rw [← prod_sdiff (f := fun p : ℕ => p+1) sub, ← prod_sdiff (f := fun p : ℕ => p) sub] at hR
    have u : (∏ p∈T,(p+1)) = 1440 := by decide
    have v : (∏ p∈T,p) = 1045 := by decide
    rw [u,v] at hR
    change (2^(padicValNat 2 n)+1)*2^18*(∏ p ∈ R \ T,(p+1)) =
      2^(padicValNat 2 n+1)*(3^6*209)*(∏ p ∈ R \ T,p)
    nlinarith only [hR]

private theorem charged_card {r : ℕ} (prime : r.Prime) (V : Finset ℕ) :
    (V.filter (fun p => r∣p+1)).card ≤ ∑p∈V,(p+1).factorization r := by
  classical
  let C := V.filter (fun p => r∣p+1)
  calc
    C.card = ∑ _p ∈ C, (1:ℕ) := by simp
    _ ≤ ∑p∈C,(p+1).factorization r := sum_le_sum (fun p hp =>
      prime.factorization_pos_of_dvd (Nat.succ_ne_zero _) (mem_filter.mp hp).2)
    _ ≤ ∑p∈V,(p+1).factorization r := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _)

private theorem scalar_prime {p : ℕ} (hp : p.Prime) (div : p∣3^6*209) :
    p ∈ ({3,11,19}:Finset ℕ) := by
  change p∣3^6*(11*19) at div
  rcases hp.dvd_mul.mp div with h|h
  · simp [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h)]
  · rcases hp.dvd_mul.mp h with h|h
    · simp [(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp h]
    · simp [(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 19)).mp h]

private theorem outside_count {m : ℕ} (hm : 0 < m) (R:Finset ℕ)
    (div : ∀p∈R,p∣m) :
    R.card ≤ (R \ ({11,19}:Finset ℕ)).card + m.factorization 11 + m.factorization 19 := by
  classical
  let X := R.filter (·=11)
  let Y := R.filter (·=19)
  have unit (r : ℕ) (p : r.Prime) :
      (R.filter (·=r)).card ≤ m.factorization r := by
    by_cases hr : r∈R
    · have eq : R.filter (·=r) = {r} := by ext i; simp; aesop
      rw [eq,card_singleton]
      exact p.factorization_pos_of_dvd hm.ne' (div r hr)
    · have eq : R.filter (·=r) = ∅ := by ext i; simp; aesop
      simp [eq]
  have sub : R⊆((R \ ({11,19}:Finset ℕ))∪X)∪Y := by
    intro p hp
    by_cases h11:p=11
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,h11⟩))
    by_cases h19:p=19
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h19⟩)
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hp,by simp [h11,h19]⟩))
  have hx : X.card ≤ m.factorization 11 := unit 11 (by decide)
  have hy : Y.card ≤ m.factorization 19 := unit 19 (by decide)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by
    have := card_union_le (R \ ({11,19}:Finset ℕ)) X
    omega))

theorem actual {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3=11)
    (ha : a=padicValNat 2 n) (hodd : Odd a)
    (h5 : 5∣n) (h11 : 11∣n) (h19 : 19∣n) :
    let R := (2^a+1).primeFactors.erase 3
    (R.card-7)*(R.card-7+4)+17 ≤ a := by
  classical
  intro R
  obtain ⟨_,V,_,_,hV,E⟩ := supports hn hu he h5 h11 h19
  rw [←ha] at E
  have pv (p : ℕ) (hp:p∈V) := (hV p).mp hp
  have hP (p : ℕ) (hp:p∈V) : p.Prime ∧ p≠2 := by
    obtain ⟨prime,_,outside⟩ := pv p hp
    exact ⟨prime,fun h=>outside (by simp [h])⟩
  have outside (r : ℕ) (h : r∈({3,11,19}:Finset ℕ)) : r∉V := by
    intro hr
    apply (pv r hr).2.2
    simp only [mem_insert,mem_singleton] at h ⊢
    tauto
  obtain ⟨child,binary,one,noedge,_,_,_,_⟩ := facts (N:=({3,11,19}:Finset ℕ)) hP
    (fun c pc d => scalar_prime pc d) E
  let R0 := R \ ({11,19}:Finset ℕ)
  have rdata (q : ℕ) (hq:q∈R0) : q.Prime ∧ q≠2 ∧ q∉({3,11,19}:Finset ℕ) ∧ q∣2^a+1 := by
    obtain ⟨raw,rest⟩ := mem_sdiff.mp hq
    obtain ⟨q3,main⟩ := mem_erase.mp raw
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp main
    have pos : a≠0 := by obtain ⟨j,hj⟩ := hodd; omega
    have two : 2∣2^a := dvd_pow_self _ pos
    exact ⟨pr, by rintro rfl; omega, by simp only [mem_insert,mem_singleton] at rest ⊢; tauto, d⟩
  have roots : R0 ⊆ V := fun q hq =>
    binary q (rdata q hq).1 (rdata q hq).2.1 (rdata q hq).2.2.1 (rdata q hq).2.2.2
  let T := V.filter (fun p => ∀q∈V,¬q∣p+1)
  have graph : R0.card ≤ T.card := by
    apply ElevenRootTerminals.count (fun u v => v∣u+1) roots
    · intro q hq
      exact noedge q (rdata q hq).1 (rdata q hq).2.1 (rdata q hq).2.2.1 (rdata q hq).2.2.2
    · intro q hq
      exact one q (hP q hq).1 (hP q hq).2 (fun h => outside q h hq)
  let M := V.filter (fun p => ∃ j:ℕ, p+1=2^j)
  let C (r:ℕ) := V.filter (fun p => r∣p+1)
  have cover : T⊆((M∪C 3)∪C 11)∪C 19 := by
    intro p hp
    obtain ⟨pm,terminal⟩ := mem_filter.mp hp
    by_cases h19' : 19∣p+1
    · exact mem_union_right _ (mem_filter.mpr ⟨pm,h19'⟩)
    by_cases h11' : 11∣p+1
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨pm,h11'⟩))
    by_cases h3 : 3∣p+1
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨pm,h3⟩)))
    apply mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨pm,?_⟩)))
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p) ?_⟩
    intro q pr div
    by_contra q2
    have out : q∉({3,11,19}:Finset ℕ) := by
      simp only [mem_insert,mem_singleton]; rintro (rfl|rfl|rfl) <;> contradiction
    exact terminal q (child q pr q2 out p pm div) div
  have boundT : T.card ≤ M.card+(C 3).card+(C 11).card+(C 19).card := by
    have a1 := card_le_card cover
    have a2 := card_union_le ((M∪C 3)∪C 11) (C 19)
    have a3 := card_union_le (M∪C 3) (C 11)
    have a4 := card_union_le M (C 3)
    omega
  have c (r:ℕ) (pr:r.Prime) (r2:r≠2) (hin:r∈({3,11,19}:Finset ℕ)) :
      (2^a+1).factorization r + (C r).card ≤ (3^6*209:ℕ).factorization r := by
    rw [←ElevenStrippedValuations.odd_budget pr r2 (outside r hin) hP E]
    exact Nat.add_le_add_left (charged_card pr V) _
  have c3 := c 3 (by decide) (by decide) (by decide)
  have c11 := c 11 (by decide) (by decide) (by decide)
  have c19 := c 19 (by decide) (by decide) (by decide)
  have n3 : (3^6*209:ℕ).factorization 3=6 := by decide +kernel
  have n11 : (3^6*209:ℕ).factorization 11=1 := by decide +kernel
  have n19 : (3^6*209:ℕ).factorization 19=1 := by decide +kernel
  rw [n3] at c3
  rw [n11] at c11
  rw [n19] at c19
  have pos3 : 0<(2^a+1).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd (by positivity)
      (by simpa using (hodd.nat_add_dvd_pow_add_pow 2 1))
  have outer : R.card ≤ R0.card + (2^a+1).factorization 11 + (2^a+1).factorization 19 :=
    outside_count (by positivity) R (fun q hq => Nat.dvd_of_mem_primeFactors (mem_erase.mp hq).2)
  have rank : R.card-7 ≤ M.card := by omega
  have hM (p:ℕ) (hp:p∈M) : p.Prime ∧ 11≤p := by
    obtain ⟨prime,_,ex⟩ := pv p (mem_filter.mp hp).1
    refine ⟨prime,?_⟩
    by_contra! small
    interval_cases p <;> first | exact (by decide : ¬Nat.Prime _) prime | exact ex (by decide)
  have pack := ElevenMersennePacking.weight (L:=M) (fun p hp => (hM p hp).1) (fun p hp => (hM p hp).2) (fun p hp => (mem_filter.mp hp).2)
  have top := ElevenStrippedValuations.two_budget hP E
  have sub : (∑p∈M,(p+1).factorization 2) ≤ ∑p∈V,(p+1).factorization 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have mono := Nat.mul_le_mul rank (Nat.add_le_add_right rank 4)
  omega

end OMA.ElevenRootPacking

/- First-layer children of the binary factors have no incoming edges after
the binary roots are removed. Cutting off at X preserves every ordinary child
because an odd prime divisor of p+1 is at most p for odd p. -/

namespace OMA.ElevenLeafBound

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)

theorem parents_of_prod (R : Finset ℕ) {p : ℕ}
    (hp : p ∈ (∏ q∈R,(q+1)).primeFactors.filter (fun t => 3<t)) :
    p.Prime ∧ 3<p ∧ ∃q∈R,p∣q+1 := by
  obtain ⟨mem,gt⟩ := mem_filter.mp hp
  have pp := Nat.prime_of_mem_primeFactors mem
  exact ⟨pp,gt,(Prime.dvd_finsetProd_iff pp.prime _).mp (Nat.dvd_of_mem_primeFactors mem)⟩

theorem bound {P R L : Finset ℕ} {X b : ℕ}
    (prop : ∀p∈P,p.Prime ∧ 3<p) (rootMem : R⊆P)
    (rootNo : ∀q∈R,∀p∈P,¬q∣p+1)
    (child : ∀q:ℕ,q.Prime→3<q→∀p∈P,q∣p+1→q∈P)
    (one : ∀q∈P,∀p∈P,∀r∈P,q∣p+1→q∣r+1→p=r)
    (parents : ∀p∈L,p.Prime ∧ 3<p ∧ (∃q∈R,p∣q+1))
    (cap : ∀p∈L,p≤X) (paid : (P.filter (fun p=>p%3=2)).card≤b) :
    ∃ M:Finset ℕ,M⊆P ∧ (∀p∈M,p.Prime ∧ 3<p ∧ p≤X ∧ ∃j:ℕ,p+1=2^j) ∧ L.card≤b+M.card := by
  classical
  let S := (P.filter (fun p => p≤X)) \ R
  have parts {p : ℕ} (h : p∈S) : p∈P ∧ p≤X ∧ p∉R := by
    obtain ⟨mem,out⟩ := mem_sdiff.mp h
    exact ⟨(mem_filter.mp mem).1,(mem_filter.mp mem).2,out⟩
  have includeL : L⊆S := by
    intro p hp
    obtain ⟨prime,gt,q,hq,dv⟩ := parents p hp
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨child p prime gt q (rootMem hq) dv,cap p hp⟩,
      fun h => rootNo p h q (rootMem hq) dv⟩
  let T := S.filter (fun p => ∀q∈S,¬q∣p+1)
  have lower : L.card ≤ T.card := by
    apply ElevenRootTerminals.count (fun u v => v∣u+1) includeL
    · intro p hp u hu dv
      obtain ⟨_,_,q,hq,arrow⟩ := parents p hp
      have eq := one p (parts (includeL hp)).1 u (parts hu).1 q (rootMem hq) dv arrow
      exact (parts hu).2.2 (eq ▸ hq)
    · intro q hq u hu v hv
      exact one q (parts hq).1 u (parts hu).1 v (parts hv).1
  let M := S.filter (fun p => ∃j:ℕ,p+1=2^j)
  let C := P.filter (fun p => p%3=2)
  have cover : T⊆C∪M := by
    intro p hp
    obtain ⟨hs,terminal⟩ := mem_filter.mp hp
    obtain ⟨pm,px,_⟩ := parts hs
    by_cases three : 3∣p+1
    · exact mem_union_left _ (mem_filter.mpr ⟨pm,by omega⟩)
    apply mem_union_right _ (mem_filter.mpr ⟨hs,?_⟩)
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p) ?_⟩
    intro q prime dv
    by_contra q2
    have q3 : q≠3 := by rintro rfl; exact three dv
    have gt : 3<q := by have := prime.two_le; omega
    have small : q≤p := by
      have le := Nat.le_of_dvd (Nat.succ_pos p) dv
      obtain ⟨j,hj⟩ := prime.odd_of_ne_two q2
      obtain ⟨k,hk⟩ := (prop p pm).1.odd_of_ne_two (by have := (prop p pm).2; omega)
      omega
    have hq : q∈S := mem_sdiff.mpr ⟨mem_filter.mpr ⟨child q prime gt p pm dv,small.trans px⟩,
      fun h => rootNo q h p pm dv⟩
    exact terminal q hq dv
  refine ⟨M,fun _ h => (parts (mem_filter.mp h).1).1,?_,?_⟩
  · intro p hp
    obtain ⟨hs,pow⟩ := mem_filter.mp hp
    obtain ⟨pm,px,_⟩ := parts hs
    exact ⟨(prop p pm).1,(prop p pm).2,px,pow⟩
  · exact lower.trans ((card_le_card cover).trans ((card_union_le C M).trans (Nat.add_le_add_right paid M.card)))

end OMA.ElevenLeafBound

/- Small terminal primes and the product of at most seventeen ordinary children. -/

namespace OMA.ElevenTerminals
open Finset

theorem classify {p : ℕ} (hp : p.Prime) (p3 : 3 < p) (cap : p ≤ 2^20)
    (dyadic : ∃ k : ℕ, p+1=2^k) :
    p ∈ ({7,31,127,8191,131071,524287} : Finset ℕ) := by
  obtain ⟨k,hk⟩ := dyadic
  have small : k < 21 := by
    by_contra! bad
    have bigger : (2 : ℕ)^21 ≤ 2^k := Nat.pow_le_pow_right (by decide) bad
    rw [← hk] at bigger
    omega
  have candidates : ∀ i : Fin 21,
      (2^i.val-1 ∈ ({7,31,127,8191,131071,524287} : Finset ℕ)) ∨
      (2^i.val-1 : ℕ) ≤ 3 ∨ ∃ d∈({3,7,23} : Finset ℕ),
        d∣2^i.val-1 ∧ d<2^i.val-1 := by decide +kernel
  have eq : 2^k-1 = p := by omega
  rcases candidates ⟨k,small⟩ with yes | tiny | composite
  · exact eq ▸ yes
  · exact False.elim (p3.not_ge (eq ▸ tiny))
  · obtain ⟨d,hd,div,lt⟩ := composite
    change d∣2^k-1 at div
    change d<2^k-1 at lt
    rw [eq] at div lt
    rcases (Nat.dvd_prime hp).mp div with one | same
    · subst d
      exact False.elim ((by decide : 1∉({3,7,23}:Finset ℕ)) hd)
    · exact False.elim (lt.ne same)

theorem card_le_six (T : Finset ℕ)
    (term : ∀p∈T,p.Prime ∧ 3<p ∧ p≤2^20 ∧ ∃k:ℕ,p+1=2^k) :
    T.card ≤ 6 := by
  have sub : T ⊆ ({7,31,127,8191,131071,524287} : Finset ℕ) := by
    intro p h
    obtain ⟨hp,p3,cap,dyadic⟩ := term p h
    exact classify hp p3 cap dyadic
  exact (card_le_card sub).trans (by decide)

theorem card_le_prime_exponents (T : Finset ℕ) (X : ℕ)
    (term : ∀p∈T,p.Prime ∧ 3<p ∧ p≤X ∧ ∃k:ℕ,p+1=2^k) :
    T.card ≤ ((Finset.range ((X+1).log2+1)).filter Nat.Prime).card := by
  let f := fun p : ℕ => (p+1).log2
  have repr (p : ℕ) (h : p∈T) : p+1=2^(f p) := by
    obtain ⟨_,_,_,k,hk⟩ := term p h
    simp only [f,hk,Nat.log2_two_pow]
  have inj : Set.InjOn f ↑T := by
    intro p hp q hq h
    exact Nat.add_right_cancel ((repr p hp).trans ((congrArg (2^·) h).trans (repr q hq).symm))
  have sub : T.image f ⊆ (Finset.range ((X+1).log2+1)).filter Nat.Prime := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨prime,large,size,_⟩ := term p hp
    have eq := repr p hp
    have le : f p ≤ (X+1).log2 := (Nat.le_log2 (by omega)).mpr (eq ▸ Nat.add_le_add_right size 1)
    have ne : f p ≠ 1 := by
      intro one
      rw [one,pow_one] at eq
      omega
    have pp : (2^(f p)-1).Prime := by rwa [←eq,Nat.add_sub_cancel]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      (Nat.prime_of_pow_sub_one_prime ne pp).2⟩
  exact (Finset.card_image_of_injOn inj) ▸ Finset.card_le_card sub

theorem card_le_log (T : Finset ℕ) (X : ℕ)
    (term : ∀p∈T,p.Prime ∧ 3<p ∧ p≤X ∧ ∃k:ℕ,p+1=2^k) :
    T.card ≤ (X+1).log2 := by
  let k := (X+1).log2
  have sub : (range (k+1)).filter Nat.Prime ⊆ (range (k+1)).erase 0 := by
    intro j h
    obtain ⟨mem,prime⟩ := mem_filter.mp h
    exact mem_erase.mpr ⟨prime.ne_zero,mem⟩
  have count := (card_le_prime_exponents T X term).trans (card_le_card sub)
  rw [Finset.card_erase_of_mem (show 0∈range (k+1) by simp),Finset.card_range] at count
  simpa only [Nat.add_sub_cancel] using count

end OMA.ElevenTerminals

open Finset

namespace OMA.RootLogTransport42323

/-- A positive root below sixteen is one of fifteen possible small factors. -/
theorem packing {a : ℕ} (R : Finset ℕ) (ha : 0 < a)
    (positive : ∀ q ∈ R, 0 < q) (rootProduct : (∏ q ∈ R, q) ≤ 2 ^ a + 1) :
    4 * R.card ≤ a + 60 := by
  let S := R.filter (fun q => q < 16)
  let B := R.filter (fun q => ¬ q < 16)
  have small : S.card ≤ 15 := by
    have sub : S ⊆ Ico 1 16 := fun q hq =>
      mem_Ico.mpr ⟨positive q (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
    simpa using card_le_card sub
  have splitCard : S.card + B.card = R.card :=
    card_filter_add_card_filter_not (s := R) (fun q => q < 16)
  have splitProd : (∏ q ∈ S, q) * (∏ q ∈ B, q) = ∏ q ∈ R, q :=
    prod_filter_mul_prod_filter_not R (fun q => q < 16) id
  have smallPos : 1 ≤ ∏ q ∈ S, q :=
    prod_pos fun q hq => positive q (mem_filter.mp hq).1
  have bigOnly : (∏ q ∈ B, q) ≤ ∏ q ∈ R, q := by
    rw [← splitProd]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (∏ q ∈ B, q) smallPos
  have floorBound : 2 ^ (4 * B.card) ≤ ∏ q ∈ B, q := calc
    _ = ((2 : ℕ) ^ 4) ^ B.card := pow_mul 2 4 B.card
    _ = ∏ _q ∈ B, (2 : ℕ) ^ 4 := by rw [prod_const]
    _ ≤ _ := prod_le_prod' fun q hq => le_of_not_gt (mem_filter.mp hq).2
  have next : 2 ^ a + 1 < 2 ^ (a + 1) := by
    rw [pow_succ]
    have := Nat.one_lt_pow ha.ne' (by decide : 1 < 2)
    omega
  have large := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    (lt_of_le_of_lt ((floorBound.trans bigOnly).trans rootProduct) next)
  omega

/-- A dyadic ceiling and a cardinality bound control the entire child product. -/
theorem child_budget {a r K s b M : ℕ} (L : Finset ℕ)
    (growth : 2 ^ a < K * 4 ^ r * (∏ p ∈ L, p)) (constant : K ≤ 2 ^ s)
    (leaves : ∀ p ∈ L, p ≤ 2 ^ b) (count : L.card ≤ M) :
    a < 2 * r + (s + M * b) := by
  have children : (∏ p ∈ L, p) ≤ 2 ^ (M * b) := calc
    _ ≤ ∏ _p ∈ L, (2 : ℕ) ^ b := prod_le_prod' leaves
    _ = ((2 : ℕ) ^ b) ^ L.card := by rw [prod_const]
    _ = 2 ^ (L.card * b) := by rw [Nat.mul_comm L.card b, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right _ count)
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  calc
    2 ^ a < K * 4 ^ r * (∏ p ∈ L, p) := growth
    _ = 4 ^ r * (K * (∏ p ∈ L, p)) := by ring
    _ ≤ 4 ^ r * (2 ^ s * 2 ^ (M * b)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul constant children)
    _ = _ := by
      rw [pow_add (2 : ℕ) (2*r) (s+M*b), pow_add (2 : ℕ) s (M*b),
      pow_mul (2 : ℕ) 2 r]
      rfl

end OMA.RootLogTransport42323

/- Numeric consequences of the square-root bound on the number of binary roots. -/
namespace OMA.ElevenChildArithmetic

theorem digits {a r t m : ℕ} (h : 2^a < 3^11*4^r*m) (cap : 3^11*m < 2^t) :
    a < 2*r+t := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp
  calc
    2^a < 3^11*4^r*m := h
    _ = 4^r*(3^11*m) := by ring
    _ < 4^r*2^t := Nat.mul_lt_mul_of_pos_left cap (by positivity)
    _ = 2^(2*r+t) := by rw [pow_add,pow_mul];rfl

theorem bound {a r b s : ℕ} (pack : (r-7)*(r-7+4)+17≤a)
    (h : a < 2*r+b) (large : 7 ≤ s) (slope : 2*s+b ≤ (s-7)*(s-7+4)+17) :
    a < 2*s+b-2 := by
  by_cases hr : r < s
  · omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hr)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le large
  subst s
  subst r
  simp only [Nat.add_sub_cancel_left,show 7+j+k-7=j+k by omega] at slope pack
  nlinarith [Nat.zero_le (j*k),Nat.zero_le (k*k)]

theorem weak {a r : ℕ} (pack : (r-7)*(r-7+4)+17≤a) (h : a<2*r+358) : a≤405 := by
  have := bound (s:=25) pack h (by decide) (by decide)
  omega

theorem strong {a r : ℕ} (pack : (r-7)*(r-7+4)+17≤a) (h : a<2*r+258) : a≤299 := by
  have := bound (s:=22) pack h (by decide) (by decide)
  omega

end OMA.ElevenChildArithmetic

/- The six cancellations and forced paths are from @npnelson's #42323
(using @studer's core). Keeping the binary factor sharpens the 3-budget. -/
namespace OMA.ElevenStrippedSeed
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)

private theorem forced_subset {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p) : ({7,17,67,83,331,661} : Finset ℕ) ⊆ P := by
  obtain ⟨child,_,_,_,_,_,seed,_⟩ := facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  have p67 := seed 67 (by norm_num) (by decide) (by decide) (by decide)
  have p661 := seed 661 (by norm_num) (by decide) (by decide) (by decide)
  have p331 := child 331 (by norm_num) (by decide) (by decide) _ p661 (by decide)
  have p83 := child 83 (by norm_num) (by decide) (by decide) _ p331 (by decide)
  have p7 := child 7 (by norm_num) (by decide) (by decide) _ p83 (by decide)
  have p17 := child 17 (by norm_num) (by decide) (by decide) _ p67 (by decide)
  simp [insert_subset_iff, *]

theorem support {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) :
    ∃ R : Finset ℕ, R ⊆ n.primeFactors ∧
      (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,7,17,67,83,331,661} : Finset ℕ)) ∧
      ((2^(padicValNat 2 n)+1)*2^13*∏ p ∈ R,(p+1) = 2^(padicValNat 2 n+1)*3^8*∏ p ∈ R,p) := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun h2 =>
      hr3 ((unique r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hP,bal⟩ := kernel_balance_one hn h3 (by norm_num) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at bal
  let forced : Finset ℕ := {7,17,67,83,331,661}
  have sub : forced ⊆ _ := forced_subset hP bal
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))
  let R := P \ forced
  have hR (p : ℕ) (hp : p ∈ R) : p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 forced := by
    obtain ⟨mem,rem⟩ := mem_sdiff.mp hp
    refine ⟨(hP p mem).1,(hP p mem).2,?_⟩
    exact fun h => (mem_insert.mp h).elim (fun e => (mem_filter.mp mem).2 (mem_singleton.mpr e)) rem
  have E : (2^(padicValNat 2 n)+1)*2^13*(∏ p ∈ R,(p+1)) =
      2^(padicValNat 2 n+1)*3^8*(∏ p ∈ R,p) := by
    rw [← prod_sdiff (f:=fun p : ℕ => p+1) sub, ← prod_sdiff (f:=fun p : ℕ => p) sub] at bal
    have num : (∏ p ∈ forced,(p+1)) = 180778493952 := by decide +kernel
    have den : (∏ p ∈ forced,p) = 144786913369 := by decide +kernel
    rw [num,den] at bal
    change (2^(padicValNat 2 n)+1)*(1+3^11)*((∏ p ∈ R,(p+1))*180778493952) =
      2^(padicValNat 2 n+1)*3^11*((∏ p ∈ R,p)*144786913369) at bal
    nlinarith only [bal]
  exact ⟨R,fun _ hp => mem_of_mem_erase (mem_filter.mp (sdiff_subset hp)).1,hR,E⟩
theorem seven {a : ℕ} {P : Finset ℕ} (oa : Odd a)
    (prop : ∀p∈P,p.Prime ∧ p≠3)
    (E : (2^a+1)*2^13*(∏p∈P,(p+1))=2^(a+1)*3^8*(∏p∈P,p)) :
    padicValNat 3 a + (P.filter (fun p => p%3=2)).card ≤ 7 := by
  have pos (p : ℕ) (hp : p∈P) : p≠0 := (prop _ hp).1.ne_zero
  have sh (p : ℕ) (_ : p∈P) : p+1≠0 := by omega
  have zero (p : ℕ) (hp : p∈P) : p.factorization 3=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (prop _ hp).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (prop p hp).1).mp hd).symm)
  have vz := sum_eq_zero zero
  have h2 (j : ℕ) : (2^j).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow hd))
  have mul {x y : ℕ} (hx : x≠0) (hy : y≠0) :
      (x*y).factorization 3=x.factorization 3+y.factorization 3 := by
    rw [Nat.factorization_mul hx hy,Finsupp.add_apply]
  have vals : (2^a+1).factorization 3+(∑p∈P,(p+1).factorization 3)=8 := by
    calc
      _ = ((2^a+1)*2^13*(∏p∈P,(p+1))).factorization 3 := by
        rw [mul (by positivity) (prod_ne_zero_iff.mpr sh), mul (by positivity) (by decide),
          h2,add_zero,Nat.factorization_prod_apply sh]
      _ = (2^(a+1)*3^8*(∏p∈P,p)).factorization 3 := by rw [E]
      _ = _ := by
        rw [mul (by positivity) (prod_ne_zero_iff.mpr pos), mul (by positivity) (by decide),
          h2,Nat.factorization_pow_self Nat.prime_three,Nat.factorization_prod_apply pos,vz]
        omega
  have hL := padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1)
    (by decide : Odd 3) (by decide) (by decide) oa
  have vL : (2^a+1).factorization 3=1+padicValNat 3 a := by
    rw [Nat.factorization_def _ Nat.prime_three]
    simpa using hL
  let B := P.filter (fun p => p%3=2)
  have count : B.card≤∑p∈P,(p+1).factorization 3 := by
    calc
      B.card = ∑_p∈B,1 := by simp
      _ ≤ ∑p∈B,(p+1).factorization 3 := by
        apply sum_le_sum
        intro p hp
        have h := (mem_filter.mp hp).2
        apply Nat.prime_three.factorization_pos_of_dvd (by omega)
        exact Nat.dvd_of_mod_eq_zero (by omega)
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  change padicValNat 3 a+B.card≤7
  omega

end OMA.ElevenStrippedSeed

/- The terminal count after six forced prime factors are removed. -/
namespace OMA.ElevenTerminalSeven
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

theorem actual {n a X : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (eleven : n.factorization 3=11)
    (ha : a=n.factorization 2) (odd : Odd a) :
    let R := (2^a+1).primeFactors.erase 3
    let D := ∏q∈R,(q+1)
    let L := D.primeFactors.filter (fun p => 3<p)
    (∀p∈L,p≤X) →
    ∃M : Finset ℕ, (∀p∈M,p.Prime ∧ 3<p ∧ p≤X ∧ p≠7 ∧ ∃j : ℕ,p+1=2^j) ∧
      L.card + padicValNat 3 a ≤ 7+M.card := by
  classical
  intro R D L small
  obtain ⟨V,_,prop,b⟩ := ElevenStrippedSeed.support hn unique eleven
  rw [← Nat.factorization_def _ Nat.prime_two,← ha] at b
  have vp (p : ℕ) (hp : p∈V) : p.Prime ∧ 3<p := by
    obtain ⟨pp,np,miss⟩ := prop p hp
    have ne3 : p≠3 := by rintro rfl; exact miss (by decide)
    have := pp.two_le
    exact ⟨pp,by omega⟩
  have v3 (p : ℕ) (hp : p∈V) : p.Prime ∧ p≠3 := ⟨(vp p hp).1, by have := (vp p hp).2; omega⟩
  obtain ⟨child,root,one,nr,_,_,_,_⟩ :=
    facts (fun p hp => ⟨(prop p hp).1,(prop p hp).2.1⟩) (prime_dvd_prime_pow (e:=8) Nat.prime_three) b
  have apos : 0<a := by obtain ⟨k,h⟩ := odd; omega
  have rs (r : ℕ) (hr : r∈R) : r.Prime ∧ r≠2 ∧ r≠3 ∧ r∣2^a+1 := by
    obtain ⟨h3,hp⟩ := mem_erase.mp hr
    have hd := Nat.dvd_of_mem_primeFactors hp
    refine ⟨Nat.prime_of_mem_primeFactors hp,?_,h3,hd⟩
    rintro rfl
    have even : 2∣2^a := dvd_pow_self 2 (by omega)
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right even).mp hd)
  have roots : R⊆V := by
    intro r hr
    obtain ⟨pp,n2,n3,dv⟩ := rs r hr
    exact root r pp n2 (by simpa using n3) dv
  have rootNo (r : ℕ) (hr : r∈R) (p : ℕ) (hp : p∈V) : ¬r∣p+1 := by
    obtain ⟨pp,n2,n3,dv⟩ := rs r hr
    exact nr r pp n2 (by simpa using n3) dv p hp
  have charge := ElevenStrippedSeed.seven odd v3 b
  let b0 := (V.filter (fun p => p%3=2)).card
  have cnt : padicValNat 3 a+b0≤7 := charge
  obtain ⟨M,mv,mm,card⟩ :=
    ElevenLeafBound.bound (P:=V) (R:=R) (L:=L) (X:=X) (b:=b0) vp roots rootNo
      (fun q qq gt => child q qq (by omega) (by simp; omega))
      (fun q hq => one q (vp q hq).1 (prop q hq).2.1 (by simp; have := (vp q hq).2; omega))
      (fun _ hp => ElevenLeafBound.parents_of_prod R hp) small le_rfl
  refine ⟨M,?_,by omega⟩
  intro p hp
  obtain ⟨pp,gt,up,ex⟩ := mm p hp
  have n7 : p≠7 := by rintro rfl; exact (prop 7 (mv hp)).2.2 (by decide)
  exact ⟨pp,gt,up,n7,ex⟩

end OMA.ElevenTerminalSeven

/- Terminal counts and the finite first-layer obstruction under the original hypotheses. -/
namespace OMA.ElevenChildEndpoint
open Finset

theorem count {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀p:ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3=11)
    (ha : a=padicValNat 2 n) (odd : Odd a) (_h5 : 5∣n) (_h11 : 11∣n) (_h19 : 19∣n)
    (X : ℕ) :
    let R := (2^a+1).primeFactors.erase 3
    let L := (∏ q∈R,(q+1)).primeFactors.filter (fun p => 3<p)
    (∀p∈L,p≤X) → L.card + padicValNat 3 a ≤
      7+((range ((X+1).log2+1)).filter Nat.Prime).card := by
  intro R L small
  have af : a=n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  obtain ⟨M,term,size⟩ := OMA.ElevenTerminalSeven.actual hn hu he af odd small
  exact size.trans (Nat.add_le_add_left (OMA.ElevenTerminals.card_le_prime_exponents M X
    (fun p hp => ⟨(term p hp).1,(term p hp).2.1,(term p hp).2.2.1,(term p hp).2.2.2.2⟩)) 7)

theorem uniform {a X : ℕ} (R L : Finset ℕ) (ha : 0<a) (pos : ∀q∈R,0<q)
    (root : (∏q∈R,q)≤2^a+1) (growth : 2^a < 3^11*4^R.card*(∏p∈L,p))
    (small : ∀p∈L,p≤X)
    (count : L.card + padicValNat 3 a ≤ 7+((range ((X+1).log2+1)).filter Nat.Prime).card) :
    a ≤ 2*(18+(7+((range ((X+1).log2+1)).filter Nat.Prime).card)*((X+1).log2+1))+58 := by
  have pack := OMA.RootLogTransport42323.packing R ha pos root
  have cap (p : ℕ) (hp : p∈L) : p≤2^((X+1).log2+1) :=
    (small p hp).trans ((Nat.le_succ X).trans Nat.lt_log2_self.le)
  have size : L.card≤7+((range ((X+1).log2+1)).filter Nat.Prime).card := by omega
  have upper := OMA.RootLogTransport42323.child_budget L growth
    (by decide : (3:ℕ)^11≤2^18) cap size
  omega

theorem big {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀p:ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3=11)
    (ha : a=padicValNat 2 n) (odd : Odd a) (h5 : 5∣n) (h11 : 11∣n) (h19 : 19∣n)
    (high : 299<a) :
    let R := (2^a+1).primeFactors.erase 3
    let L := (∏ q∈R,(q+1)).primeFactors.filter (fun p => 3<p)
    ∃p∈L,1048576<p := by
  intro R L
  by_contra! small
  have af : a=n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  obtain ⟨M,term,size⟩ := OMA.ElevenTerminalSeven.actual hn hu he af odd (X:=2^20) small
  have sub : M⊆({31,127,8191,131071,524287}:Finset ℕ) := by
    intro p hp
    obtain ⟨pr,gt,lo,n7,e⟩ := term p hp
    exact (mem_insert.mp (OMA.ElevenTerminals.classify pr gt lo e)).resolve_left n7
  have cnt : M.card≤5 := (card_le_card sub).trans (by decide)
  change L.card + padicValNat 3 a ≤ 7+M.card at size
  have lc : L.card≤12 := by omega
  have bit : (∏p∈L,p) ≤ 2^240 := calc
    _ ≤ ∏_p∈L,(2:ℕ)^20 := prod_le_prod' small
    _ = ((2:ℕ)^20)^L.card := prod_const ..
    _ ≤ ((2:ℕ)^20)^12 := Nat.pow_le_pow_right (by decide) lc
    _ = 2^240 := by decide
  have child : 3^11*(∏p∈L,p) < 2^(18+240) := calc
    _ ≤ (3:ℕ)^11*2^240 := Nat.mul_le_mul_left _ bit
    _ < 2^18*2^240 := Nat.mul_lt_mul_of_pos_right (by decide : (3:ℕ)^11<2^18) (by positivity)
    _ = _ := (pow_add 2 18 240).symm
  obtain ⟨growth,_⟩ := OMA.ElevenRootChildren.actual_sharp hn hu he af odd
  have pack := OMA.ElevenRootPacking.actual hn hu he ha odd h5 h11 h19
  have logbound := OMA.ElevenChildArithmetic.digits (t:=18+240) growth child
  exact (Nat.not_le_of_gt high) (OMA.ElevenChildArithmetic.strong pack logbound)

end OMA.ElevenChildEndpoint

/- A Lucas certificate with one modular exponentiation per distinct prime divisor. -/

namespace OMA.ElevenLucasCompact

theorem lucas {n g : ℕ} (factors : List (ℕ × ℕ))
    (factor : n-1 = (factors.map (fun z => z.1^z.2)).prod)
    (primes : ∀z∈factors,z.1.Prime) :
    let step := fun (b : Bool) (_ y : ℕ) => if b then y*y*g%n else y*y%n
    let power := Nat.binaryRec (motive:=fun _ => ℕ) 1 step
    (power (n-1) : ZMod n) = 1 →
      (∀z∈factors,(power ((n-1)/z.1) : ZMod n) ≠ 1) → n.Prime := by
  intro step power full tests
  have spec (k : ℕ) : (power k : ZMod n) = (g:ZMod n)^k := by
    induction k using Nat.binaryRec' with
    | zero => simp only [power,Nat.binaryRec_zero,Nat.cast_one,pow_zero]
    | bit b k nonzero ih =>
      rw [show power (Nat.bit b k) = step b k (power k) from Nat.binaryRec_eq b k (Or.inr nonzero)]
      cases b <;> simp [step,Nat.bit,Nat.two_mul,pow_add,ZMod.natCast_mod,ih,mul_assoc]
  apply lucas_primality n (g:ZMod n) (by rwa [←spec])
  intro q hq dv
  have contains (L : List (ℕ×ℕ)) (hp : ∀z∈L,z.1.Prime)
      (hit : q∣(L.map (fun z => z.1^z.2)).prod) : ∃z∈L,z.1=q := by
    induction L with
    | nil => exact False.elim (hq.not_dvd_one hit)
    | cons z l ih =>
      simp only [List.map_cons,List.prod_cons] at hit
      rcases hq.dvd_mul.mp hit with atHead | tail
      · exact ⟨z,List.mem_cons_self,
          ((Nat.prime_dvd_prime_iff_eq hq (hp z List.mem_cons_self)).mp
            (hq.dvd_of_dvd_pow atHead)).symm⟩
      · obtain ⟨w,hw,eq⟩ := ih (fun w hw => hp w (List.mem_cons_of_mem _ hw)) tail
        exact ⟨w,List.mem_cons_of_mem _ hw,eq⟩
  obtain ⟨z,hz,eq⟩ := contains factors primes (factor ▸ dv)
  simpa only [spec,eq] using tests z hz

end OMA.ElevenLucasCompact

/- The following finite divisor exclusions specialize @adammcarter's merged
contributions #9785 and #36608 to odd binary exponents through 405.
Forty divisor exclusions below are from #9785. The exclusions at 269,
271, 311, 313, 347, 353, 383 and 401 are from #36608. Their generators,
factorizations, and successor chains are reused with Lucas certificates
verified by repeated squaring. -/

namespace OMA.ElevenPriorFiniteTrim

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1
theorem prime_715827883 : Nat.Prime 715827883 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,1),(7,1),(11,1),(31,1),(151,1),(331,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_2932031007403 : Nat.Prime 2932031007403 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,1),(7,2),(43,1),(127,1),(337,1),(5419,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_165768537521 : Nat.Prime 165768537521 := by
  let f : List (ℕ×ℕ) := [(2,4),(5,1),(47,1),(2887,1),(15271,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_4363953127297 : Nat.Prime 4363953127297 := by
  let f : List (ℕ×ℕ) := [(2,7),(3,1),(7,2),(127,1),(337,1),(5419,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_67254877 : Nat.Prime 67254877 := by
  let f : List (ℕ×ℕ) := [(2,2),(3,2),(13,1),(131,1),(1097,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_28059810762433 : Nat.Prime 28059810762433 := by
  let f : List (ℕ×ℕ) := [(2,6),(3,1),(41,1),(53,1),(67254877,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_67254877 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_1275445943747 : Nat.Prime 1275445943747 := by
  let f : List (ℕ×ℕ) := [(2,1),(13,1),(227,1),(12239,1),(17657,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_768614336404564651 : Nat.Prime 768614336404564651 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,1),(5,2),(7,1),(11,1),(13,1),(31,1),(41,1),(61,1),(151,1),(331,1),(1321,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_56409643 : Nat.Prime 56409643 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,3),(71,1),(14713,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_408485041 : Nat.Prime 408485041 := by
  let f : List (ℕ×ℕ) := [(2,4),(3,1),(5,1),(643,1),(2647,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=14) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_1795918038741070627 : Nat.Prime 1795918038741070627 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,1),(73,1),(811,1),(12377,1),(408485041,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_408485041 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_194247044059 : Nat.Prime 194247044059 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,1),(1553,1),(20846431,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=10) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_448979509685267657 : Nat.Prime 448979509685267657 := by
  let f : List (ℕ×ℕ) := [(2,3),(59,2),(83,1),(194247044059,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_194247044059 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_1247165304681299 : Nat.Prime 1247165304681299 := by
  let f : List (ℕ×ℕ) := [(2,1),(71,1),(1675721,1),(5241239,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_24943306093625981 : Nat.Prime 24943306093625981 := by
  let f : List (ℕ×ℕ) := [(2,2),(5,1),(1247165304681299,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_1247165304681299 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_201487636602438195784363 : Nat.Prime 201487636602438195784363 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,1),(7,1),(79,1),(2731,1),(8191,1),(121369,1),(22366891,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_62020897 : Nat.Prime 62020897 := by
  let f : List (ℕ×ℕ) := [(2,5),(3,1),(7,1),(17,1),(61,1),(89,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=15) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_845100400152152934331135470251 : Nat.Prime 845100400152152934331135470251 := by
  let f : List (ℕ×ℕ) := [(2,1),(5,3),(11,1),(31,1),(41,1),(101,1),(251,1),(601,1),(1801,1),(4051,1),(8101,1),(268501,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=6) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_19616871237013 : Nat.Prime 19616871237013 := by
  let f : List (ℕ×ℕ) := [(2,2),(3,3),(7,1),(1217,1),(21321481,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_8142767081771726171 : Nat.Prime 8142767081771726171 := by
  let f : List (ℕ×ℕ) := [(2,1),(5,1),(13,1),(31,1),(103,1),(19616871237013,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=6) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_19616871237013 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_104124649 : Nat.Prime 104124649 := by
  let f : List (ℕ×ℕ) := [(2,3),(3,1),(53,1),(109,1),(751,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=7) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_77158673929 : Nat.Prime 77158673929 := by
  let f : List (ℕ×ℕ) := [(2,3),(3,3),(7,1),(73,1),(699053,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=11) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_56713727820156410577229101238628035243 : Nat.Prime 56713727820156410577229101238628035243 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,2),(7,2),(19,1),(43,1),(73,1),(127,1),(337,1),(5419,1),(92737,1),(649657,1),(77158673929,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_77158673929 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_60193061 : Nat.Prime 60193061 := by
  let f : List (ℕ×ℕ) := [(2,2),(5,1),(659,1),(4567,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_105498212027592977 : Nat.Prime 105498212027592977 := by
  let f : List (ℕ×ℕ) := [(2,4),(137,1),(799573,1),(60193061,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_60193061 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_18717738334417 : Nat.Prime 18717738334417 := by
  let f : List (ℕ×ℕ) := [(2,4),(3,2),(11,1),(19,1),(23,1),(131,1),(151,1),(1367,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_3139258129883 : Nat.Prime 3139258129883 := by
  let f : List (ℕ×ℕ) := [(2,1),(7,1),(2411,1),(3673,1),(25321,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_1023398150341859 : Nat.Prime 1023398150341859 := by
  let f : List (ℕ×ℕ) := [(2,1),(163,1),(3139258129883,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=6) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_3139258129883 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_2812085643403 : Nat.Prime 2812085643403 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,3),(7,1),(379,1),(19628971,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_11248342573613 : Nat.Prime 11248342573613 := by
  let f : List (ℕ×ℕ) := [(2,2),(2812085643403,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    all_goals first | exact prime_2812085643403 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_57912614113275649087721 : Nat.Prime 57912614113275649087721 := by
  let f : List (ℕ×ℕ) := [(2,3),(5,1),(83,1),(383,1),(4049,1),(11248342573613,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=6) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_11248342573613 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_13455809771 : Nat.Prime 13455809771 := by
  let f : List (ℕ×ℕ) := [(2,1),(5,1),(13,1),(83,1),(1247063,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=6) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_62357403192785191176690552862561408838653121833643 : Nat.Prime 62357403192785191176690552862561408838653121833643 := by
  let f : List (ℕ×ℕ) := [(2,1),(167,1),(499,1),(1163,1),(2657,1),(155377,1),(13455809771,1),(57912614113275649087721,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_13455809771 | exact prime_57912614113275649087721 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_4651012967 : Nat.Prime 4651012967 := by
  let f : List (ℕ×ℕ) := [(2,1),(17,1),(3943,1),(34693,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_4929910764223610387 : Nat.Prime 4929910764223610387 := by
  let f : List (ℕ×ℕ) := [(2,1),(13,2),(31,1),(101161,1),(4651012967,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_4651012967 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_58745093521 : Nat.Prime 58745093521 := by
  let f : List (ℕ×ℕ) := [(2,4),(3,1),(5,1),(29,1),(61,1),(179,1),(773,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=19) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_88114244437 : Nat.Prime 88114244437 := by
  let f : List (ℕ×ℕ) := [(2,2),(3,2),(983,1),(2489947,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_3011347479614249131 : Nat.Prime 3011347479614249131 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,1),(5,1),(19,1),(59957,1),(88114244437,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=11) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_88114244437 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_30327152671 : Nat.Prime 30327152671 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,2),(5,1),(19,1),(17735177,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_420778751 : Nat.Prime 420778751 := by
  let f : List (ℕ×ℕ) := [(2,1),(5,4),(7,1),(19,1),(2531,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=7) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_1046183622564446793972631570534611069350392574077339085483 : Nat.Prime 1046183622564446793972631570534611069350392574077339085483 := by
  let f : List (ℕ×ℕ) := [(2,1),(11,1),(31,1),(191,1),(2281,1),(174763,1),(524287,1),(420778751,1),(30327152671,1),(3011347479614249131,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_420778751 | exact prime_30327152671 | exact prime_3011347479614249131 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_197002597249 : Nat.Prime 197002597249 := by
  let f : List (ℕ×ℕ) := [(2,7),(3,2),(59,1),(197,1),(14713,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=7) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_71925114571 : Nat.Prime 71925114571 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,1),(5,1),(29527,1),(81197,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_242099935645987 : Nat.Prime 242099935645987 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,2),(11,1),(17,1),(71925114571,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_71925114571 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_33057806959 : Nat.Prime 33057806959 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,2),(11,1),(757,1),(220553,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_267823007376498379256993682056860433753700498963798805883563 : Nat.Prime 267823007376498379256993682056860433753700498963798805883563 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,2),(7,1),(19,1),(23,1),(67,1),(73,1),(89,1),(199,1),(683,1),(5347,1),(20857,1),(153649,1),(599479,1),(33057806959,1),(242099935645987,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_33057806959 | exact prime_242099935645987 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_5344743097 : Nat.Prime 5344743097 := by
  let f : List (ℕ×ℕ) := [(2,3),(3,3),(7,1),(11,1),(211,1),(1523,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=15) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_219256122131 : Nat.Prime 219256122131 := by
  let f : List (ℕ×ℕ) := [(2,1),(5,1),(223,1),(293,1),(335567,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=6) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_2030149279 : Nat.Prime 2030149279 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,3),(19,1),(97,1),(20399,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_456666521 : Nat.Prime 456666521 := by
  let f : List (ℕ×ℕ) := [(2,3),(5,1),(19,1),(600877,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=6) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_13763928942941 : Nat.Prime 13763928942941 := by
  let f : List (ℕ×ℕ) := [(2,2),(5,1),(11,1),(137,1),(456666521,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_456666521 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_8363266032167696303 : Nat.Prime 8363266032167696303 := by
  let f : List (ℕ×ℕ) := [(2,1),(149,1),(2039,1),(13763928942941,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_13763928942941 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_602702831155456667576098259 : Nat.Prime 602702831155456667576098259 := by
  let f : List (ℕ×ℕ) := [(2,1),(23,1),(419,1),(3739,1),(8363266032167696303,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_8363266032167696303 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_213499192307 : Nat.Prime 213499192307 := by
  let f : List (ℕ×ℕ) := [(2,1),(17,1),(29,1),(467,1),(463663,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_317476714947585913 : Nat.Prime 317476714947585913 := by
  let f : List (ℕ×ℕ) := [(2,3),(3,2),(19,1),(1087,1),(213499192307,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=10) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_213499192307 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_1262459819501720324200409493797 : Nat.Prime 1262459819501720324200409493797 := by
  let f : List (ℕ×ℕ) := [(2,2),(19,1),(877,1),(4013,1),(14867,1),(317476714947585913,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_317476714947585913 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_15333417141003794339164342447265426158851946182451963484372297 : Nat.Prime 15333417141003794339164342447265426158851946182451963484372297 := by
  let f : List (ℕ×ℕ) := [(2,3),(11,1),(229,1),(602702831155456667576098259,1),(1262459819501720324200409493797,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_602702831155456667576098259 | exact prime_1262459819501720324200409493797 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_609216967367 : Nat.Prime 609216967367 := by
  let f : List (ℕ×ℕ) := [(2,1),(7,3),(17,1),(19,1),(2749447,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_436199348634773 : Nat.Prime 436199348634773 := by
  let f : List (ℕ×ℕ) := [(2,2),(179,1),(609216967367,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_609216967367 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_247446349 : Nat.Prime 247446349 := by
  let f : List (ℕ×ℕ) := [(2,2),(3,1),(19,1),(73,1),(14867,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_1511103107581937986112879 : Nat.Prime 1511103107581937986112879 := by
  let f : List (ℕ×ℕ) := [(2,1),(7,1),(247446349,1),(436199348634773,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=11) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_247446349 | exact prime_436199348634773 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_5143794978208916904728240117 : Nat.Prime 5143794978208916904728240117 := by
  let f : List (ℕ×ℕ) := [(2,2),(23,1),(37,1),(1511103107581937986112879,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_1511103107581937986112879 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_101592497 : Nat.Prime 101592497 := by
  let f : List (ℕ×ℕ) := [(2,4),(6349531,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_56688613327 : Nat.Prime 56688613327 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,2),(31,1),(101592497,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_101592497 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_146015998229939627978883160681418486308944251 : Nat.Prime 146015998229939627978883160681418486308944251 := by
  let f : List (ℕ×ℕ) := [(2,1),(5,3),(2003,1),(56688613327,1),(5143794978208916904728240117,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_56688613327 | exact prime_5143794978208916904728240117 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_1440990623 : Nat.Prime 1440990623 := by
  let f : List (ℕ×ℕ) := [(2,1),(149,1),(4835539,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_5058345723951854688505665428846313806490903121677364358901199128608233 : Nat.Prime 5058345723951854688505665428846313806490903121677364358901199128608233 := by
  let f : List (ℕ×ℕ) := [(2,3),(3,2),(23,1),(47,1),(251,1),(2029,1),(606503,1),(1440990623,1),(146015998229939627978883160681418486308944251,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=15) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_1440990623 | exact prime_146015998229939627978883160681418486308944251 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_37239639534523 : Nat.Prime 37239639534523 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,3),(31,1),(101,1),(257,1),(857029,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_25792643401363 : Nat.Prime 25792643401363 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,2),(67,1),(277,1),(4703,1),(16417,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_5203536083 : Nat.Prime 5203536083 := by
  let f : List (ℕ×ℕ) := [(2,1),(281,1),(9258961,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_144542669 : Nat.Prime 144542669 := by
  let f : List (ℕ×ℕ) := [(2,2),(383,1),(94349,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_1249678499 : Nat.Prime 1249678499 := by
  let f : List (ℕ×ℕ) := [(2,1),(29,1),(307,1),(70183,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=6) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_326330579 : Nat.Prime 326330579 := by
  let f : List (ℕ×ℕ) := [(2,1),(7,1),(23,2),(139,1),(317,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=7) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_131282633 : Nat.Prime 131282633 := by
  let f : List (ℕ×ℕ) := [(2,3),(13,1),(349,1),(3617,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_15625216421 : Nat.Prime 15625216421 := by
  let f : List (ℕ×ℕ) := [(2,2),(5,1),(11,2),(107,1),(60343,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_1110671633637523 : Nat.Prime 1110671633637523 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,2),(11,1),(359,1),(15625216421,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_15625216421 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_15012732261073 : Nat.Prime 15012732261073 := by
  let f : List (ℕ×ℕ) := [(2,4),(3,1),(7,1),(13,1),(379,1),(9068551,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_1492616053 : Nat.Prime 1492616053 := by
  let f : List (ℕ×ℕ) := [(2,2),(3,3),(409,1),(33791,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_317012317 : Nat.Prime 317012317 := by
  let f : List (ℕ×ℕ) := [(2,2),(3,1),(26417693,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_1174847646803 : Nat.Prime 1174847646803 := by
  let f : List (ℕ×ℕ) := [(2,1),(17,1),(109,1),(317012317,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_317012317 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_2742094407638203 : Nat.Prime 2742094407638203 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,1),(389,1),(1174847646803,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_1174847646803 | norm_num1
  · decide +kernel
  · decide +kernel

theorem bud_cons {m j i q : ℕ} {P S : Finset ℕ}
    (h : S ⊆ P ∧ 3 ^ j ∣ (2 ^ m + 1) * ∏ p ∈ S, (p + 1)) (hq : q ∈ P) (hqS : q ∉ S)
    (h3 : 3 ^ i ∣ q + 1) :
    insert q S ⊆ P ∧ 3 ^ (j + i) ∣ (2 ^ m + 1) * ∏ p ∈ insert q S, (p + 1) := by
  refine ⟨Finset.insert_subset hq h.1, ?_⟩
  rw [Finset.prod_insert hqS, pow_add]
  have e1 : (2 ^ m + 1) * ((q + 1) * ∏ p ∈ S, (p + 1)) =
      ((2 ^ m + 1) * ∏ p ∈ S, (p + 1)) * (q + 1) := by ring
  rw [e1]
  exact mul_dvd_mul h.2 h3

theorem k_d23 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 23 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g2796203 : 2796203 ∈ P := S2 2796203 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 2796203 ∣ 2 ^ 23 + 1).trans hd)
  have g5419 : 5419 ∈ P := S1 5419 (by norm_num) (by norm_num) (hnz (by norm_num)) 2796203 g2796203 (by norm_num)
  have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 5419 g5419 (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 271 g271 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d31 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 31 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g715827883 : 715827883 ∈ P := S2 715827883 prime_715827883 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 715827883 ∣ 2 ^ 31 + 1).trans hd)
  have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 715827883 g715827883 (by norm_num)
  have g3033169 : 3033169 ∈ P := S1 3033169 (by norm_num) (by norm_num) (hnz (by norm_num)) 715827883 g715827883 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 3033169 g3033169 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d43 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 43 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g2932031007403 : 2932031007403 ∈ P := S2 2932031007403 prime_2932031007403 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 2932031007403 ∣ 2 ^ 43 + 1).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  exact absurd (S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 2932031007403 g2932031007403 331 g331 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d47 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 47 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g165768537521 : 165768537521 ∈ P := S2 165768537521 prime_165768537521 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 165768537521 ∣ 2 ^ 47 + 1).trans hd)
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 165768537521 g165768537521 (by norm_num)

theorem k_d49 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 49 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g4363953127297 : 4363953127297 ∈ P := S2 4363953127297 prime_4363953127297 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 4363953127297 ∣ 2 ^ 49 + 1).trans hd)
  exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 4363953127297 g4363953127297 (by norm_num)

theorem k_d53 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 53 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g107 : 107 ∈ P := S2 107 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 107 ∣ 2 ^ 53 + 1).trans hd)
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 (by norm_num)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  have g28059810762433 : 28059810762433 ∈ P := S2 28059810762433 prime_28059810762433 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 28059810762433 ∣ 2 ^ 53 + 1).trans hd)
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 28059810762433 g28059810762433 (by norm_num)
  have g1275445943747 : 1275445943747 ∈ P := S1 1275445943747 prime_1275445943747 (by norm_num) (hnz (by norm_num)) 28059810762433 g28059810762433 (by norm_num)
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1275445943747 g1275445943747 (by norm_num)
  have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 (by norm_num)
  have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 1 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
    ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (by norm_num : 3 ^ 1 ∣ 2 ^ 53 + 1).trans hd⟩
  have b1 := bud_cons b0 g107 (by simp) (by norm_num : 3 ^ 3 ∣ 107 + 1)
  have b2 := bud_cons b1 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
  have b3 := bud_cons b2 g83 (by simp) (by norm_num : 3 ^ 1 ∣ 83 + 1)
  have b4 := bud_cons b3 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
  have b5 := bud_cons b4 g1275445943747 (by simp) (by norm_num : 3 ^ 2 ∣ 1275445943747 + 1)
  have b6 := bud_cons b5 g29 (by simp) (by norm_num : 3 ^ 1 ∣ 29 + 1)
  have b7 := bud_cons b6 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
  exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)

theorem k_d61 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 61 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g768614336404564651 : 768614336404564651 ∈ P := S2 768614336404564651 prime_768614336404564651 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 768614336404564651 ∣ 2 ^ 61 + 1).trans hd)
  have g37171 : 37171 ∈ P := S1 37171 (by norm_num) (by norm_num) (hnz (by norm_num)) 768614336404564651 g768614336404564651 (by norm_num)
  have g9293 : 9293 ∈ P := S1 9293 (by norm_num) (by norm_num) (hnz (by norm_num)) 37171 g37171 (by norm_num)
  have g1549 : 1549 ∈ P := S1 1549 (by norm_num) (by norm_num) (hnz (by norm_num)) 9293 g9293 (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1549 g1549 (by norm_num)

theorem k_d71 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 71 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g56409643 : 56409643 ∈ P := S2 56409643 prime_56409643 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 56409643 ∣ 2 ^ 71 + 1).trans hd)
  have g14102411 : 14102411 ∈ P := S1 14102411 (by norm_num) (by norm_num) (hnz (by norm_num)) 56409643 g56409643 (by norm_num)
  have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 14102411 g14102411 (by norm_num)
  have g8971 : 8971 ∈ P := S1 8971 (by norm_num) (by norm_num) (hnz (by norm_num)) 14102411 g14102411 (by norm_num)
  have g2243 : 2243 ∈ P := S1 2243 (by norm_num) (by norm_num) (hnz (by norm_num)) 8971 g8971 (by norm_num)
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 2243 g2243 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d73 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 73 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1753 : 1753 ∈ P := S2 1753 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 1753 ∣ 2 ^ 73 + 1).trans hd)
  have g877 : 877 ∈ P := S1 877 (by norm_num) (by norm_num) (hnz (by norm_num)) 1753 g1753 (by norm_num)
  have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 877 g877 (by norm_num)
  have g1795918038741070627 : 1795918038741070627 ∈ P := S2 1795918038741070627 prime_1795918038741070627 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 1795918038741070627 ∣ 2 ^ 73 + 1).trans hd)
  have g448979509685267657 : 448979509685267657 ∈ P := S1 448979509685267657 prime_448979509685267657 (by norm_num) (hnz (by norm_num)) 1795918038741070627 g1795918038741070627 (by norm_num)
  have g24943306093625981 : 24943306093625981 ∈ P := S1 24943306093625981 prime_24943306093625981 (by norm_num) (hnz (by norm_num)) 448979509685267657 g448979509685267657 (by norm_num)
  have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 24943306093625981 g24943306093625981 (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 151 g151 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 439 g439 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d79 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 79 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g201487636602438195784363 : 201487636602438195784363 ∈ P := S2 201487636602438195784363 prime_201487636602438195784363 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 201487636602438195784363 ∣ 2 ^ 79 + 1).trans hd)
  have g78233 : 78233 ∈ P := S1 78233 (by norm_num) (by norm_num) (hnz (by norm_num)) 201487636602438195784363 g201487636602438195784363 (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 78233 g78233 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d89 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 89 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g179 : 179 ∈ P := S2 179 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 179 ∣ 2 ^ 89 + 1).trans hd)
  have g62020897 : 62020897 ∈ P := S2 62020897 prime_62020897 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 62020897 ∣ 2 ^ 89 + 1).trans hd)
  have g2459 : 2459 ∈ P := S1 2459 (by norm_num) (by norm_num) (hnz (by norm_num)) 62020897 g62020897 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 179 g179 2459 g2459 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d101 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 101 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g845100400152152934331135470251 : 845100400152152934331135470251 ∈ P := S2 845100400152152934331135470251 prime_845100400152152934331135470251 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 845100400152152934331135470251 ∣ 2 ^ 101 + 1).trans hd)
  exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 845100400152152934331135470251 g845100400152152934331135470251 (by norm_num)

theorem k_d103 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 103 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g8142767081771726171 : 8142767081771726171 ∈ P := S2 8142767081771726171 prime_8142767081771726171 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 8142767081771726171 ∣ 2 ^ 103 + 1).trans hd)
  have g6221 : 6221 ∈ P := S1 6221 (by norm_num) (by norm_num) (hnz (by norm_num)) 8142767081771726171 g8142767081771726171 (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 6221 g6221 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d109 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 109 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g104124649 : 104124649 ∈ P := S2 104124649 prime_104124649 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 104124649 ∣ 2 ^ 109 + 1).trans hd)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 104124649 g104124649 (by norm_num)

theorem k_d127 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 127 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g56713727820156410577229101238628035243 : 56713727820156410577229101238628035243 ∈ P := S2 56713727820156410577229101238628035243 prime_56713727820156410577229101238628035243 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 56713727820156410577229101238628035243 ∣ 2 ^ 127 + 1).trans hd)
  have g4051 : 4051 ∈ P := S1 4051 (by norm_num) (by norm_num) (hnz (by norm_num)) 56713727820156410577229101238628035243 g56713727820156410577229101238628035243 (by norm_num)
  have g1013 : 1013 ∈ P := S1 1013 (by norm_num) (by norm_num) (hnz (by norm_num)) 4051 g4051 (by norm_num)
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1013 g1013 (by norm_num)

theorem k_d137 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 137 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g105498212027592977 : 105498212027592977 ∈ P := S2 105498212027592977 prime_105498212027592977 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 105498212027592977 ∣ 2 ^ 137 + 1).trans hd)
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 105498212027592977 g105498212027592977 (by norm_num)

theorem k_d139 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 139 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g4506937 : 4506937 ∈ P := S2 4506937 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 4506937 ∣ 2 ^ 139 + 1).trans hd)
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 4506937 g4506937 67 g67 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d151 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 151 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g18717738334417 : 18717738334417 ∈ P := S2 18717738334417 prime_18717738334417 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 18717738334417 ∣ 2 ^ 151 + 1).trans hd)
  have g2351 : 2351 ∈ P := S1 2351 (by norm_num) (by norm_num) (hnz (by norm_num)) 18717738334417 g18717738334417 (by norm_num)
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2351 g2351 (by norm_num)

theorem k_d163 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 163 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1023398150341859 : 1023398150341859 ∈ P := S2 1023398150341859 prime_1023398150341859 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 1023398150341859 ∣ 2 ^ 163 + 1).trans hd)
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1023398150341859 g1023398150341859 67 g67 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d167 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 167 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g62357403192785191176690552862561408838653121833643 : 62357403192785191176690552862561408838653121833643 ∈ P := S2 62357403192785191176690552862561408838653121833643 prime_62357403192785191176690552862561408838653121833643 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 62357403192785191176690552862561408838653121833643 ∣ 2 ^ 167 + 1).trans hd)
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 62357403192785191176690552862561408838653121833643 g62357403192785191176690552862561408838653121833643 (by norm_num)

theorem k_d169 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 169 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g4929910764223610387 : 4929910764223610387 ∈ P := S2 4929910764223610387 prime_4929910764223610387 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 4929910764223610387 ∣ 2 ^ 169 + 1).trans hd)
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 4929910764223610387 g4929910764223610387 67 g67 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d179 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 179 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g58745093521 : 58745093521 ∈ P := S2 58745093521 prime_58745093521 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 58745093521 ∣ 2 ^ 179 + 1).trans hd)
  have g126457 : 126457 ∈ P := S1 126457 (by norm_num) (by norm_num) (hnz (by norm_num)) 58745093521 g58745093521 (by norm_num)
  have g1193 : 1193 ∈ P := S1 1193 (by norm_num) (by norm_num) (hnz (by norm_num)) 126457 g126457 (by norm_num)
  have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 1193 g1193 (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)

theorem k_d181 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 181 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g31675363 : 31675363 ∈ P := S2 31675363 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 31675363 ∣ 2 ^ 181 + 1).trans hd)
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 31675363 g31675363 (by norm_num)

theorem k_d191 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 191 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1046183622564446793972631570534611069350392574077339085483 : 1046183622564446793972631570534611069350392574077339085483 ∈ P := S2 1046183622564446793972631570534611069350392574077339085483 prime_1046183622564446793972631570534611069350392574077339085483 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 1046183622564446793972631570534611069350392574077339085483 ∣ 2 ^ 191 + 1).trans hd)
  have g379 : 379 ∈ P := S1 379 (by norm_num) (by norm_num) (hnz (by norm_num)) 1046183622564446793972631570534611069350392574077339085483 g1046183622564446793972631570534611069350392574077339085483 (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1046183622564446793972631570534611069350392574077339085483 g1046183622564446793972631570534611069350392574077339085483 379 g379 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d193 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 193 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g35679139 : 35679139 ∈ P := S2 35679139 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 35679139 ∣ 2 ^ 193 + 1).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 35679139 g35679139 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d197 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 197 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g197002597249 : 197002597249 ∈ P := S2 197002597249 prime_197002597249 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 197002597249 ∣ 2 ^ 197 + 1).trans hd)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 197002597249 g197002597249 (by norm_num)

theorem k_d199 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 199 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g267823007376498379256993682056860433753700498963798805883563 : 267823007376498379256993682056860433753700498963798805883563 ∈ P := S2 267823007376498379256993682056860433753700498963798805883563 prime_267823007376498379256993682056860433753700498963798805883563 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 267823007376498379256993682056860433753700498963798805883563 ∣ 2 ^ 199 + 1).trans hd)
  have g197002597249 : 197002597249 ∈ P := S1 197002597249 prime_197002597249 (by norm_num) (hnz (by norm_num)) 267823007376498379256993682056860433753700498963798805883563 g267823007376498379256993682056860433753700498963798805883563 (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 197002597249 g197002597249 (by norm_num)

theorem k_d211 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 211 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g5344743097 : 5344743097 ∈ P := S2 5344743097 prime_5344743097 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 5344743097 ∣ 2 ^ 211 + 1).trans hd)
  have g32381 : 32381 ∈ P := S1 32381 (by norm_num) (by norm_num) (hnz (by norm_num)) 5344743097 g5344743097 (by norm_num)
  have g82529 : 82529 ∈ P := S1 82529 (by norm_num) (by norm_num) (hnz (by norm_num)) 5344743097 g5344743097 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 32381 g32381 82529 g82529 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d223 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 223 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g219256122131 : 219256122131 ∈ P := S2 219256122131 prime_219256122131 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 219256122131 ∣ 2 ^ 223 + 1).trans hd)
  have g2030149279 : 2030149279 ∈ P := S1 2030149279 prime_2030149279 (by norm_num) (hnz (by norm_num)) 219256122131 g219256122131 (by norm_num)
  have g551671 : 551671 ∈ P := S1 551671 (by norm_num) (by norm_num) (hnz (by norm_num)) 2030149279 g2030149279 (by norm_num)
  have g6269 : 6269 ∈ P := S1 6269 (by norm_num) (by norm_num) (hnz (by norm_num)) 551671 g551671 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2030149279 g2030149279 6269 g6269 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d229 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 229 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g15333417141003794339164342447265426158851946182451963484372297 : 15333417141003794339164342447265426158851946182451963484372297 ∈ P := S2 15333417141003794339164342447265426158851946182451963484372297 prime_15333417141003794339164342447265426158851946182451963484372297 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 15333417141003794339164342447265426158851946182451963484372297 ∣ 2 ^ 229 + 1).trans hd)
  have g1835027 : 1835027 ∈ P := S1 1835027 (by norm_num) (by norm_num) (hnz (by norm_num)) 15333417141003794339164342447265426158851946182451963484372297 g15333417141003794339164342447265426158851946182451963484372297 (by norm_num)
  have g1307 : 1307 ∈ P := S1 1307 (by norm_num) (by norm_num) (hnz (by norm_num)) 1835027 g1835027 (by norm_num)
  exact absurd (S3 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 15333417141003794339164342447265426158851946182451963484372297 g15333417141003794339164342447265426158851946182451963484372297 1307 g1307 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d251 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 251 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g238451 : 238451 ∈ P := S2 238451 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 238451 ∣ 2 ^ 251 + 1).trans hd)
  have g5058345723951854688505665428846313806490903121677364358901199128608233 : 5058345723951854688505665428846313806490903121677364358901199128608233 ∈ P := S2 5058345723951854688505665428846313806490903121677364358901199128608233 prime_5058345723951854688505665428846313806490903121677364358901199128608233 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 5058345723951854688505665428846313806490903121677364358901199128608233 ∣ 2 ^ 251 + 1).trans hd)
  exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 238451 g238451 5058345723951854688505665428846313806490903121677364358901199128608233 g5058345723951854688505665428846313806490903121677364358901199128608233 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d257 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 257 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g37239639534523 : 37239639534523 ∈ P := S2 37239639534523 prime_37239639534523 (by norm_num) (hnz (by norm_num))
    ((by decide +kernel : 37239639534523 ∣ 2 ^ 257 + 1).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 37239639534523 g37239639534523 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d277 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 277 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g25792643401363 : 25792643401363 ∈ P := S2 25792643401363 prime_25792643401363 (by norm_num) (hnz (by norm_num))
    ((by decide +kernel : 25792643401363 ∣ 2 ^ 277 + 1).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 25792643401363 g25792643401363 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d281 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 281 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g5203536083 : 5203536083 ∈ P := S2 5203536083 prime_5203536083 (by norm_num) (hnz (by norm_num))
    ((by decide +kernel : 5203536083 ∣ 2 ^ 281 + 1).trans hd)
  have g144542669 : 144542669 ∈ P := S1 144542669 prime_144542669 (by norm_num) (hnz (by norm_num)) 5203536083 g5203536083 (by norm_num)
  exact S6 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 144542669 g144542669 (by norm_num)

theorem k_d307 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 307 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1249678499 : 1249678499 ∈ P := S2 1249678499 prime_1249678499 (by norm_num) (hnz (by norm_num))
    ((by decide +kernel : 1249678499 ∣ 2 ^ 307 + 1).trans hd)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1249678499 g1249678499 (by norm_num)

theorem k_d317 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 317 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g326330579 : 326330579 ∈ P := S2 326330579 prime_326330579 (by norm_num) (hnz (by norm_num))
    ((by decide +kernel : 326330579 ∣ 2 ^ 317 + 1).trans hd)
  have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 326330579 g326330579 (by norm_num)
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (by norm_num)

theorem k_d349 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 349 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g131282633 : 131282633 ∈ P := S2 131282633 prime_131282633 (by norm_num) (hnz (by norm_num))
    ((by decide +kernel : 131282633 ∣ 2 ^ 349 + 1).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 131282633 g131282633 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d359 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 359 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1110671633637523 : 1110671633637523 ∈ P := S2 1110671633637523 prime_1110671633637523 (by norm_num) (hnz (by norm_num))
    ((by decide +kernel : 1110671633637523 ∣ 2 ^ 359 + 1).trans hd)
  have g431581 : 431581 ∈ P := S1 431581 (by norm_num) (by norm_num) (hnz (by norm_num)) 1110671633637523 g1110671633637523 (by norm_num)
  have g6961 : 6961 ∈ P := S1 6961 (by norm_num) (by norm_num) (hnz (by norm_num)) 431581 g431581 (by norm_num)
  exact S6 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 6961 g6961 (by norm_num)

theorem k_d379 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 379 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g15012732261073 : 15012732261073 ∈ P := S2 15012732261073 prime_15012732261073 (by norm_num) (hnz (by norm_num))
    ((by decide +kernel : 15012732261073 ∣ 2 ^ 379 + 1).trans hd)
  have g1492616053 : 1492616053 ∈ P := S1 1492616053 prime_1492616053 (by norm_num) (hnz (by norm_num)) 15012732261073 g15012732261073 (by norm_num)
  have g7245709 : 7245709 ∈ P := S1 7245709 (by norm_num) (by norm_num) (hnz (by norm_num)) 1492616053 g1492616053 (by norm_num)
  have g19583 : 19583 ∈ P := S1 19583 (by norm_num) (by norm_num) (hnz (by norm_num)) 7245709 g7245709 (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 19583 g19583 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d389 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 389 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g2742094407638203 : 2742094407638203 ∈ P := S2 2742094407638203 prime_2742094407638203 (by norm_num) (hnz (by norm_num))
    ((by decide +kernel : 2742094407638203 ∣ 2 ^ 389 + 1).trans hd)
  have g1091 : 1091 ∈ P := S1 1091 (by norm_num) (by norm_num) (hnz (by norm_num)) 2742094407638203 g2742094407638203 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1091 g1091 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1091 g1091 13 g13 (by norm_num) (by norm_num)) (by norm_num)

theorem prime_369054083513 : Nat.Prime 369054083513 := by
  let f : List (ℕ×ℕ) := [(2,3),(17,1),(643,1),(4220269,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_424255915796187428893811 : Nat.Prime 424255915796187428893811 := by
  let f : List (ℕ×ℕ) := [(2,1),(5,1),(13,1),(269,1),(32873221,1),(369054083513,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=7) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_369054083513 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_98305423 : Nat.Prime 98305423 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,1),(16384237,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=6) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_1561512307516024940642967698779 : Nat.Prime 1561512307516024940642967698779 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,1),(13,2),(216493,1),(2934583,1),(24656971,1),(98305423,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_98305423 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_167553393621084508180871720014384259 : Nat.Prime 167553393621084508180871720014384259 := by
  let f : List (ℕ×ℕ) := [(2,1),(13,1),(4127,1),(1561512307516024940642967698779,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_1561512307516024940642967698779 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_1453023029482044854944519555964740294049 : Nat.Prime 1453023029482044854944519555964740294049 := by
  let f : List (ℕ×ℕ) := [(2,5),(271,1),(167553393621084508180871720014384259,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_167553393621084508180871720014384259 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_406072181461 : Nat.Prime 406072181461 := by
  let f : List (ℕ×ℕ) := [(2,2),(3,1),(5,1),(11,1),(4871,1),(126311,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_42007034230754173811 : Nat.Prime 42007034230754173811 := by
  let f : List (ℕ×ℕ) := [(2,1),(5,1),(17,1),(19,1),(32027,1),(406072181461,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_406072181461 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_1393915463 : Nat.Prime 1393915463 := by
  let f : List (ℕ×ℕ) := [(2,1),(2063,1),(337837,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_1262887409479 : Nat.Prime 1262887409479 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,1),(151,1),(1393915463,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=6) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_1393915463 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_810861401403659 : Nat.Prime 810861401403659 := by
  let f : List (ℕ×ℕ) := [(2,1),(11,2),(31,1),(67,1),(4441,1),(363257,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_1292321638187455252994177180183 : Nat.Prime 1292321638187455252994177180183 := by
  let f : List (ℕ×ℕ) := [(2,1),(631,1),(1262887409479,1),(810861401403659,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_1262887409479 | exact prime_810861401403659 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_441710011 : Nat.Prime 441710011 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,4),(5,1),(7,2),(31,1),(359,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_17670495028872163 : Nat.Prime 17670495028872163 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,1),(6667457,1),(441710011,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_441710011 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_516319099 : Nat.Prime 516319099 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,1),(977,1),(88079,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 : Nat.Prime 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 := by
  let f : List (ℕ×ℕ) := [(2,3),(3,1),(311,1),(39439,1),(148873,1),(516319099,1),(17670495028872163,1),(42007034230754173811,1),(1292321638187455252994177180183,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=7) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_516319099 | exact prime_17670495028872163 | exact prime_42007034230754173811 | exact prime_1292321638187455252994177180183 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_308761441 : Nat.Prime 308761441 := by
  let f : List (ℕ×ℕ) := [(2,5),(3,1),(5,1),(13,1),(49481,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=17) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_84159375948762099254554456081 : Nat.Prime 84159375948762099254554456081 := by
  let f : List (ℕ×ℕ) := [(2,4),(3,2),(5,1),(7,1),(13,1),(17,1),(97,1),(257,1),(421,1),(673,1),(859,1),(90841,1),(137089,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=83) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 : Nat.Prime 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,1),(5,1),(7,1),(13,2),(17,1),(53,1),(79,1),(157,1),(241,1),(313,1),(1249,1),(1613,1),(2731,1),(3121,1),(8191,1),(21841,1),(121369,1),(858001,1),(22366891,1),(308761441,1),(84159375948762099254554456081,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=7) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_308761441 | exact prime_84159375948762099254554456081 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_179299534877 : Nat.Prime 179299534877 := by
  let f : List (ℕ×ℕ) := [(2,2),(7,1),(11,1),(53,1),(73,1),(379,1),(397,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_155285743288572277679887 : Nat.Prime 155285743288572277679887 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,1),(7,1),(37,2),(83,1),(173,1),(1049,1),(179299534877,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=7) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_179299534877 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_28046273581 : Nat.Prime 28046273581 := by
  let f : List (ℕ×ℕ) := [(2,2),(3,2),(5,1),(13,1),(307,1),(39041,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_1643464247728189221623609 : Nat.Prime 1643464247728189221623609 := by
  let f : List (ℕ×ℕ) := [(2,3),(17,1),(173,1),(22541,1),(110491,1),(28046273581,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_28046273581 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_35374479827 : Nat.Prime 35374479827 := by
  let f : List (ℕ×ℕ) := [(2,1),(7,1),(23,1),(173,1),(635021,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=7) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_47635010587 : Nat.Prime 47635010587 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,2),(173,1),(2437,1),(6277,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_70084436712553223 : Nat.Prime 70084436712553223 := by
  let f : List (ℕ×ℕ) := [(2,1),(173,1),(3181,1),(37987,1),(1676281,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 : Nat.Prime 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 := by
  let f : List (ℕ×ℕ) := [(2,1),(347,1),(4153,1),(730753,1),(1505447,1),(35374479827,1),(47635010587,1),(70084436712553223,1),(155285743288572277679887,1),(1643464247728189221623609,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_35374479827 | exact prime_47635010587 | exact prime_70084436712553223 | exact prime_155285743288572277679887 | exact prime_1643464247728189221623609 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_22165207135937 : Nat.Prime 22165207135937 := by
  let f : List (ℕ×ℕ) := [(2,6),(659,1),(1217,1),(431833,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_20390349929234344504446761 : Nat.Prime 20390349929234344504446761 := by
  let f : List (ℕ×ℕ) := [(2,3),(5,1),(11,1),(19,1),(83,1),(1325771,1),(22165207135937,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=15) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_22165207135937 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_3803909572078746837295094051706948091 : Nat.Prime 3803909572078746837295094051706948091 := by
  let f : List (ℕ×ℕ) := [(2,1),(3,1),(5,1),(23,1),(31,2),(353,1),(797,1),(20390349929234344504446761,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=10) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_20390349929234344504446761 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_91870409 : Nat.Prime 91870409 := by
  let f : List (ℕ×ℕ) := [(2,3),(7,1),(37,1),(101,1),(439,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_1002640523 : Nat.Prime 1002640523 := by
  let f : List (ℕ×ℕ) := [(2,1),(13,1),(103,1),(374399,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_4195047948233 : Nat.Prime 4195047948233 := by
  let f : List (ℕ×ℕ) := [(2,3),(523,1),(1002640523,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_1002640523 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_5609122817914313723820539 : Nat.Prime 5609122817914313723820539 := by
  let f : List (ℕ×ℕ) := [(2,1),(19,1),(383,1),(91870409,1),(4195047948233,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=6) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_91870409 | exact prime_4195047948233 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_168386849 : Nat.Prime 168386849 := by
  let f : List (ℕ×ℕ) := [(2,5),(7,1),(751727,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_215530409 : Nat.Prime 215530409 := by
  let f : List (ℕ×ℕ) := [(2,3),(461,1),(58441,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_93485380298571895397009 : Nat.Prime 93485380298571895397009 := by
  let f : List (ℕ×ℕ) := [(2,4),(7,1),(109,1),(211,1),(168386849,1),(215530409,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_168386849 | exact prime_215530409 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_18885983617 : Nat.Prime 18885983617 := by
  let f : List (ℕ×ℕ) := [(2,7),(3,2),(401,1),(40883,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=15) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_1080210017 : Nat.Prime 1080210017 := by
  let f : List (ℕ×ℕ) := [(2,5),(33756563,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    all_goals norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_47529240749 : Nat.Prime 47529240749 := by
  let f : List (ℕ×ℕ) := [(2,2),(11,1),(1080210017,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_1080210017 | norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_3178641606717935496778334833 : Nat.Prime 3178641606717935496778334833 := by
  let f : List (ℕ×ℕ) := [(2,4),(3,1),(31,1),(59,1),(401,1),(6451,1),(294479,1),(47529240749,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=11) f (by decide)
  · intro z hz; simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_47529240749 | norm_num1
  · decide +kernel
  · decide +kernel

theorem kn_d269 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 269 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g424255915796187428893811 : 424255915796187428893811 ∈ P := S2 424255915796187428893811 prime_424255915796187428893811 (by norm_num) (hnz (by norm_num))
    ((by decide +kernel : 424255915796187428893811 ∣ 2 ^ 269 + 1).trans hd)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 424255915796187428893811 g424255915796187428893811 (by norm_num) (by norm_num)) (by norm_num)

theorem kn_d271 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 271 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1453023029482044854944519555964740294049 : 1453023029482044854944519555964740294049 ∈ P := S2 1453023029482044854944519555964740294049 prime_1453023029482044854944519555964740294049 (by norm_num) (hnz (by norm_num))
    ((by decide +kernel : 1453023029482044854944519555964740294049 ∣ 2 ^ 271 + 1).trans hd)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1453023029482044854944519555964740294049 g1453023029482044854944519555964740294049 (by norm_num)

theorem kn_d311 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 311 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 : 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 ∈ P := S2 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 prime_21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 (by norm_num) (hnz (by norm_num))
    ((by decide +kernel : 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 ∣ 2 ^ 311 + 1).trans hd)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 g21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 (by norm_num)

theorem kn_d313 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 313 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 : 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 ∈ P := S2 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 prime_5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 (by norm_num) (hnz (by norm_num))
    ((by decide +kernel : 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 ∣ 2 ^ 313 + 1).trans hd)
  have g21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 : 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 ∈ P := S1 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 prime_21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 (by norm_num) (hnz (by norm_num)) 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 g5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 g21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 (by norm_num)

theorem kn_d347 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 347 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 : 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 ∈ P := S2 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 prime_95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 (by norm_num) (hnz (by norm_num))
    ((by decide +kernel : 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 ∣ 2 ^ 347 + 1).trans hd)
  exact absurd (S3 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 g95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 (by norm_num) (by norm_num)) (by norm_num)

theorem kn_d353 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 353 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g3803909572078746837295094051706948091 : 3803909572078746837295094051706948091 ∈ P := S2 3803909572078746837295094051706948091 prime_3803909572078746837295094051706948091 (by norm_num) (hnz (by norm_num))
    ((by decide +kernel : 3803909572078746837295094051706948091 ∣ 2 ^ 353 + 1).trans hd)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 3803909572078746837295094051706948091 g3803909572078746837295094051706948091 (by norm_num) (by norm_num)) (by norm_num)

theorem kn_d383 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 383 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g5609122817914313723820539 : 5609122817914313723820539 ∈ P := S2 5609122817914313723820539 prime_5609122817914313723820539 (by norm_num) (hnz (by norm_num))
    ((by decide +kernel : 5609122817914313723820539 ∣ 2 ^ 383 + 1).trans hd)
  have g93485380298571895397009 : 93485380298571895397009 ∈ P := S1 93485380298571895397009 prime_93485380298571895397009 (by norm_num) (hnz (by norm_num)) 5609122817914313723820539 g5609122817914313723820539 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5609122817914313723820539 g5609122817914313723820539 93485380298571895397009 g93485380298571895397009 (by norm_num) (by norm_num)) (by norm_num)

theorem kn_d401 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 401 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g18885983617 : 18885983617 ∈ P := S2 18885983617 prime_18885983617 (by norm_num) (hnz (by norm_num))
    ((by decide +kernel : 18885983617 ∣ 2 ^ 401 + 1).trans hd)
  have g3178641606717935496778334833 : 3178641606717935496778334833 ∈ P := S2 3178641606717935496778334833 prime_3178641606717935496778334833 (by norm_num) (hnz (by norm_num))
    ((by decide +kernel : 3178641606717935496778334833 ∣ 2 ^ 401 + 1).trans hd)
  have g619 : 619 ∈ P := S1 619 (by norm_num) (by norm_num) (hnz (by norm_num)) 3178641606717935496778334833 g3178641606717935496778334833 (by norm_num)
  exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 18885983617 g18885983617 619 g619 (by norm_num) (by norm_num)) (by norm_num)

end OMA.ElevenPriorFiniteTrim

/- Finite index dispatch for the exponent exclusions in #9785, #36608, and their ancestors. -/

namespace OMA.ElevenPriorFiniteDispatch
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1
open OMA.ElevenPriorFiniteTrim

private theorem select (ds : List ℕ) {a : ℕ} (low : 17≤a) (high : a≤405) (odd : Odd a)
    (cert : (List.range 406).all (fun m =>
      decide (m<17) || (m%2==0) || ds.any (fun d => m%(2*d)==d)) = true) :
    ∃ d∈ds, a%(2*d)=d := by
  have hit := List.all_eq_true.mp cert a (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,List.any_eq_true,beq_iff_eq,decide_eq_true_eq] at hit
  have parity := Nat.odd_iff.mp odd
  exact hit.resolve_left (by omega)

private theorem divides {a d : ℕ} (rem : a%(2*d)=d) : 2^d+1∣2^a+1 := by
  have eqn : a = d*(2*(a/(2*d))+1) := by
    calc
      a = a%(2*d)+(2*d)*(a/(2*d)) := (Nat.mod_add_div a (2*d)).symm
      _ = _ := by rw [rem]; ring
  have odd : Odd (2*(a/(2*d))+1) := ⟨a/(2*d),rfl⟩
  calc
    2^d+1 ∣ (2^d)^(2*(a/(2*d))+1)+1 := by
      simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^d) 1
    _ = 2^a+1 := by rw [←pow_mul,←eqn]

set_option maxRecDepth 4096 in
theorem actual {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3=11)
    (odd : Odd (padicValNat 2 n)) (h5 : 5∣n) (h11 : 11∣n) (h19 : 19∣n) :
    405 < padicValNat 2 n := by
  classical
  let a := padicValNat 2 n
  have low : 17≤a := by
    have := ElevenRootPacking.actual hn hu he rfl odd h5 h11 h19
    dsimp only at this
    omega
  have simple : ∀ r∈n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr r2 r3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have lim : ¬2≤n.factorization r := fun h => r3 ((hu r).mp
      ⟨prime,r2,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  have h3 : 3∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3 (by decide) simple
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => r∉({3}:Finset ℕ))
  have miss : 3∉P := by simp [P]
  have bad : ∀d∈([15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,47,49,53,55,59,61,65,67,71,73,77,79,83,89,91,97,101,103,107,109,113,121,127,131,137,139,143,149,151,157,163,167,169,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401]:List ℕ),
      2^d+1∣2^a+1 → False := by
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
    exact ⟨kE11_d15 hP E,
      kE11_d17 hP E,
      kE11_d19 hP E,
      kE11_d21 hP E,
      k_d23 hP E,
      kill2_d25 hP E,
      kill2_d27 hP E,
      kill2_d29 hP E,
      k_d31 hP E,
      kill2_d33 hP E,
      kill2_d35 hP E,
      kill2_d37 hP E,
      kill2_d39 hP E,
      kE11_d41 hP E,
      k_d43 hP E,
      k_d47 hP E,
      k_d49 hP E,
      k_d53 hP miss E,
      kill2_d55 hP E,
      kill2_d59 hP E,
      k_d61 hP E,
      kill2_d65 hP E,
      kill2_d67 hP E,
      k_d71 hP E,
      k_d73 hP E,
      kill2_d77 hP E,
      k_d79 hP E,
      kill2_d83 hP E,
      k_d89 hP E,
      kill2_d91 hP E,
      kill2_d97 hP E,
      k_d101 hP E,
      k_d103 hP E,
      kE11_d107 hP E,
      k_d109 hP E,
      kE11_d113 hP E,
      kill2_d121 hP E,
      k_d127 hP E,
      kill2_d131 hP E,
      k_d137 hP E,
      k_d139 hP E,
      kill2_d143 hP E,
      kill2_d149 hP E,
      k_d151 hP E,
      kill2_d157 hP E,
      k_d163 hP E,
      k_d167 hP E,
      k_d169 hP E,
      kE11_d173 hP E,
      k_d179 hP E,
      k_d181 hP E,
      k_d191 hP E,
      k_d193 hP E,
      k_d197 hP E,
      k_d199 hP E,
      k_d211 hP E,
      k_d223 hP E,
      kE11_d227 hP E,
      k_d229 hP E,
      kE11_d233 hP E,
      kE11_d239 hP E,
      kE11_d241 hP E,
      k_d251 hP E,
      k_d257 hP E,
      kE11_d263 hP E,
      kn_d269 hP miss E,
      kn_d271 hP miss E,
      k_d277 hP E,
      k_d281 hP E,
      kE11_d283 hP E,
      kE11_d293 hP E,
      k_d307 hP E,
      kn_d311 hP miss E,
      kn_d313 hP miss E,
      k_d317 hP E,
      kE11_d331 hP E,
      kE11_d337 hP E,
      kn_d347 hP miss E,
      k_d349 hP E,
      kn_d353 hP miss E,
      k_d359 hP E,
      kE11_d367 hP E,
      kE11_d373 hP E,
      k_d379 hP E,
      kn_d383 hP miss E,
      k_d389 hP E,
      kE11_d397 hP E,
      kn_d401 hP miss E⟩
  by_contra! small
  have hit := select [15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,47,49,53,55,59,61,65,67,71,73,77,79,83,89,91,97,101,103,107,109,113,121,127,131,137,139,143,149,151,157,163,167,169,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401] low small odd (by decide +kernel)
  obtain ⟨d,hm,res⟩ := hit
  exact bad d hm (divides res)

end OMA.ElevenPriorFiniteDispatch

/- A large prime child for every exponent in the branch. -/

namespace OMA.ElevenChildEndpoint

open Finset

/-- In this branch some immediate ordinary child of a binary prime exceeds 2²⁰. -/
theorem large_child {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3=11)
    (od : Odd (padicValNat 2 n)) (h5 : 5∣n) (h11 : 11∣n) (h19 : 19∣n) :
    ∃ q p : ℕ, q.Prime ∧ 3<q ∧ q∣2^(padicValNat 2 n)+1 ∧
      p.Prime ∧ 2^20<p ∧ p∣q+1 := by
  have floor := OMA.ElevenPriorFiniteDispatch.actual hn hu he od h5 h11 h19
  obtain ⟨p,mem,high⟩ := big hn hu he rfl od h5 h11 h19 (by omega)
  obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp mem).1
  obtain ⟨q,hq,hqp⟩ := (Prime.dvd_finsetProd_iff prime.prime _).mp dv
  obtain ⟨ne,mq⟩ := mem_erase.mp hq
  obtain ⟨pr,dq,_⟩ := Nat.mem_primeFactors.mp mq
  have oddq : q≠2 := by
    rintro rfl
    obtain ⟨k,hk⟩ := od
    have two : 2∣2^(padicValNat 2 n) := dvd_pow_self _ (by omega : padicValNat 2 n≠0)
    omega
  have lb := pr.two_le
  exact ⟨q,p,pr,by omega,dq,prime,high,hqp⟩

end OMA.ElevenChildEndpoint

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3_H2_R3

open Finset

/-- Uniformly bound large immediate ordinary children of binary primes congruent to
one modulo eight under the established packing and product estimates. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) → n.factorization 3=11 →
    padicValNat 2 n % 2=1 → 5∣n → 11∣n → 19∣n → (23∣n ∨ 31∣n) →
    let a := padicValNat 2 n
    let R := (2^a+1).primeFactors.erase 3
    let L := (∏q∈R,(q+1)).primeFactors.filter (fun p => 3<p)
    405<a → (R.card-7)*(R.card-7+4)+17≤a →
    2^a < 3^11*4^R.card*(∏p∈L,p) →
    (∀ X : ℕ, (∀p∈L,p≤X) → L.card+padicValNat 3 a ≤ 7+((range ((X+1).log2+1)).filter Nat.Prime).card) →
    (∃ p∈L,2^20<p) →
    ∀ q∈R, q%8=1 → ∀ p∈L, p∣q+1 → 2^20<p → p≤B

/-- The corresponding bound for binary primes congruent to three modulo eight. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) → n.factorization 3=11 →
    padicValNat 2 n % 2=1 → 5∣n → 11∣n → 19∣n → (23∣n ∨ 31∣n) →
    let a := padicValNat 2 n
    let R := (2^a+1).primeFactors.erase 3
    let L := (∏q∈R,(q+1)).primeFactors.filter (fun p => 3<p)
    405<a → (R.card-7)*(R.card-7+4)+17≤a →
    2^a < 3^11*4^R.card*(∏p∈L,p) →
    (∀ X : ℕ, (∀p∈L,p≤X) → L.card+padicValNat 3 a ≤ 7+((range ((X+1).log2+1)).filter Nat.Prime).card) →
    (∃ p∈L,2^20<p) →
    ∀ q∈R, q%8=3 → ∀ p∈L, p∣q+1 → 2^20<p → p≤B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3.H2 := by
  rintro ⟨B,bound₁⟩ ⟨C,bound₃⟩
  let X := max (2^20) (max B C)
  refine ⟨2*(18+(7+((range ((X+1).log2+1)).filter Nat.Prime).card)*((X+1).log2+1))+58,?_⟩
  intro n hn unique he ao h5 h11 h19 branches
  let a := padicValNat 2 n
  let R := (2^a+1).primeFactors.erase 3
  let L := (∏q∈R,(q+1)).primeFactors.filter (fun p => 3<p)
  change a ≤ _
  have odd : Odd a := Nat.odd_iff.mpr ao
  have high : 405<a := OMA.ElevenPriorFiniteDispatch.actual hn unique he odd h5 h11 h19
  have rootPower : a=n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  obtain ⟨growth,prodR⟩ := OMA.ElevenRootChildren.actual_sharp hn unique he rootPower odd
  have packing := OMA.ElevenRootPacking.actual hn unique he (a:=a) rfl odd h5 h11 h19
  have counts : ∀ Z : ℕ, (∀p∈L,p≤Z) → L.card+padicValNat 3 a ≤ 7+((range ((Z+1).log2+1)).filter Nat.Prime).card :=
    fun Z small => OMA.ElevenChildEndpoint.count hn unique he (a:=a) rfl odd h5 h11 h19 Z small
  have hasLarge := OMA.ElevenChildEndpoint.big hn unique he (a:=a) rfl odd h5 h11 h19 (show 299<a by omega)
  have upper : ∀ p∈L,p≤X := by
    intro p hp
    by_cases lo : p≤2^20
    · exact lo.trans (le_max_left ..)
    have big : 2^20<p := Nat.lt_of_not_ge lo
    have d := (mem_filter.mp hp).1
    have prime := Nat.prime_of_mem_primeFactors d
    obtain ⟨q,rq,supply⟩ := (Prime.dvd_finsetProd_iff prime.prime _).mp
      (Nat.dvd_of_mem_primeFactors d)
    have rq' : q∈(2^a+1).primeFactors := (mem_erase.mp rq).2
    rcases OMA.ElevenExceptionalRoots.residue odd (Nat.prime_of_mem_primeFactors rq')
        (Nat.dvd_of_mem_primeFactors rq') with hq|hq
    · have ub := bound₁ n hn unique he ao h5 h11 h19 branches high packing growth counts
        hasLarge q rq hq p hp supply big
      exact ub.trans ((le_max_left B C).trans (le_max_right _ _))
    · have ub := bound₃ n hn unique he ao h5 h11 h19 branches high packing growth counts
        hasLarge q rq hq p hp supply big
      exact ub.trans ((le_max_right B C).trans (le_max_right _ _))
  have rootPos (q : ℕ) (hq : q∈R) := (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2).pos
  have out := OMA.ElevenChildEndpoint.uniform R L (by omega : 0<a) rootPos
    prodR growth upper (counts X upper)
  exact out

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3_H2_R3
