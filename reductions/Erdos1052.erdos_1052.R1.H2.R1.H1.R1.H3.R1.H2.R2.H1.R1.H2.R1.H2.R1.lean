import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
The first hypothesis is the odd-index prime case of the theorem on
Jacobsthal perfect powers by Paulius Virbalas (arXiv:2605.31114v2).
Once h=1, lifting the exponent computes the exact binary contribution
to the valuation at y. Parity forces either odd valuation at y in a/p
or an ordinary prime supplier with odd valuation at y. Factoring
2^(p+1)-1 eliminates the smallest possible supplier.
-/
-- Credit: @davidNbreslauer
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1


private theorem seed_value {p y a : ℕ} (yp : y.Prime) (yr : y%24=19) (oddA : Odd a)
    (pa : p∣a) (eq : 2^p+1=3*y) :
    (1+2^a).factorization y = 1+(a/p).factorization y := by
  let : Fact y.Prime := ⟨yp⟩
  obtain ⟨v,hv⟩ := pa
  have p0 : 0<p := by
    by_contra! h
    have hz : p=0 := by omega
    rw [hz,pow_zero] at eq
    omega
  have vo := Odd.of_dvd_nat oddA (show v∣a from ⟨p,by simpa [Nat.mul_comm] using hv⟩)
  have ht : y∣2^p+1 := eq ▸ dvd_mul_left _ _
  have no : ¬y∣(2:ℕ)^p := fun h => yp.not_dvd_one ((Nat.dvd_add_left h).mp (show y ∣ 1+2^p by simpa [Nat.add_comm] using ht))
  have pl := padicValNat.pow_add_pow (p:=y) (x:=2^p) (y:=1) (yp.odd_of_ne_two (by omega)) ht no vo
  rw [one_pow,←pow_mul,←hv,eq] at pl
  have nz : ¬y∣3 := fun e => (by omega : ¬y≤3) (Nat.le_of_dvd (by decide) e)
  rw [←Nat.factorization_def _ yp,←Nat.factorization_def _ yp,←Nat.factorization_def _ yp,
    Nat.factorization_mul (by decide) yp.ne_zero,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nz,Nat.Prime.factorization_self yp,zero_add] at pl
  rw [hv,Nat.mul_div_cancel_left _ p0]
  simpa only [←hv,Nat.add_comm (1:ℕ) (2^a)] using pl

private theorem even_source {y z e : ℕ} (yp : y.Prime) (yr : y%24=19) (ev : Even e) :
    ¬ y ∣ 1+z^e := by
  let : Fact y.Prime := ⟨yp⟩
  intro dz
  have h := (ZMod.natCast_eq_zero_iff _ y).mpr dz
  push_cast at h
  obtain ⟨k,hk⟩ := ev
  let b := (z : ZMod y)^k
  have hsq : b^2= -1 := by
    rw [show e=k*2 by omega,pow_mul] at h
    dsimp [b]
    linear_combination h
  have bn : b≠0 := by
    intro be
    rw [be,zero_pow (by decide : (2:ℕ)≠0)] at hsq
    simp at hsq
  have fe := ZMod.pow_card_sub_one_eq_one bn
  rw [show y-1=2*(2*(y/4)+1) by omega,pow_mul,hsq,
    (show Odd (2*(y/4)+1) from ⟨_,rfl⟩).neg_one_pow] at fe
  have tw : (2 : ZMod y) = 0 := by linear_combination -fe
  exact (by omega : ¬y≤2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 y).mp tw))

private theorem no_double {p y z : ℕ} (hp : Odd p) (high : 100<p) (eq : 2^p+1=3*y)
    (zp : z.Prime) : z+1≠2*y := by
  intro edge
  let k := (p+1)/2
  have ko : p+1=2*k := by have := Nat.odd_iff.mp hp; dsimp [k]; omega
  have kl : 3≤k := by dsimp [k]; omega
  let x := 2^k
  have x8 : 8≤x := Nat.pow_le_pow_right (by decide : 0<2) kl
  have square : x*x=2*2^p := by
    change 2^k*2^k=2*2^p
    rw [←pow_add,show k+k=p+1 by omega,pow_succ,Nat.mul_comm]
  have ex : 3*z=(x-1)*(x+1) := by
    have sub : x-1+1=x := by omega
    nlinarith [congrArg (fun a : ℕ => a*x) sub]
  have zd : z∣(x-1)*(x+1) := ex ▸ dvd_mul_left _ _
  have big : x+1<z := by nlinarith [Nat.mul_self_le_mul_self x8]
  rcases zp.dvd_mul.mp zd with a|b
  · have := Nat.le_of_dvd (show 0<x-1 by omega) a
    omega
  · exact (not_le_of_gt big) (Nat.le_of_dvd (by omega) b)

private theorem price {p y z : ℕ} (hp : Odd p) (high : 100<p) (eq : 2^p+1=3*y)
    (yr : y%24=19) (zp : z.Prime) (zo : Odd z) (zr : z%3=1) (dz : y∣1+z) :
    8*y ≤ z+1 := by
  obtain ⟨t,ht⟩ := dz
  have h8 : 8≤t := by
    by_contra! small
    have a := congrArg (fun n : ℕ => n%6) ht
    have y6 : y%6=1 := by omega
    have z2 := Nat.odd_iff.mp zo
    change (1+z)%6=(y*t)%6 at a
    rw [Nat.mul_mod,y6,one_mul,Nat.mod_mod] at a
    have t2 : t=2 := by omega
    rw [t2,Nat.mul_comm] at ht
    exact no_double hp high eq zp (by omega)
  rw [Nat.add_comm z 1,ht,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ h8


private theorem alternatives {n a y p : ℕ} (nz : n≠0) (yp : y.Prime) (yr : y%24=19)
    (hp : Odd p) (high : 100<p) (pa : p∣a) (oa : Odd a) (eq : 2^p+1=3*y)
    (binary : n.factorization 2=a) (three : n.factorization 3=1)
    (five : n.factorization 5 % 8=4) (ey : Even (n.factorization y))
    (simple : ∀ z∈n.primeFactors, z≠2 → z≠3 → z≠5 → z≠y →
      n.factorization z=1 ∧ z%3=1)
    (balance : ∏ z ∈ n.primeFactors, (1+z^n.factorization z)=2*n) :
    (Odd ((a/p).factorization y) ∧ p*y≤a) ∨
    ∃ z∈n.primeFactors, n.factorization z=1 ∧ z%3=1 ∧
      Odd ((1+z).factorization y) ∧ y∣1+z ∧ 8*y≤z+1 := by
  classical
  rcases Nat.even_or_odd ((a/p).factorization y) with small|big
  swap
  · have yd : y ∣ a/p := by
      by_contra nd
      rw [Nat.factorization_eq_zero_of_not_dvd nd] at big
      exact (by decide : ¬ Odd (0:ℕ)) big
    have hq : 0<a/p := Nat.div_pos (Nat.le_of_dvd oa.pos pa) (by omega)
    have bound := Nat.mul_le_mul_left p (Nat.le_of_dvd hq yd)
    rw [Nat.mul_div_cancel' pa] at bound
    exact Or.inl ⟨big,bound⟩
  right
  by_contra absent
  let f := fun z : ℕ => (1+z^n.factorization z).factorization y
  have erow (z : ℕ) (h : z ∈ n.primeFactors.erase 2) : Even (f z) := by
    obtain ⟨z2,zm⟩ := Finset.mem_erase.mp h
    have zp := Nat.prime_of_mem_primeFactors zm
    by_cases z3 : z=3
    · subst z
      have nd : ¬ y ∣ 4 := fun dv => (by omega : ¬y≤4) (Nat.le_of_dvd (by decide) dv)
      simp [f,three,Nat.factorization_eq_zero_of_not_dvd nd]
    by_cases z5 : z=5
    · subst z
      have ef : Even (n.factorization 5) := Nat.even_iff.mpr (by omega)
      simp [f,Nat.factorization_eq_zero_of_not_dvd (even_source (z:=5) yp yr ef)]
    by_cases zy : z=y
    · subst z
      simp [f,Nat.factorization_eq_zero_of_not_dvd (even_source (z:=y) yp yr ey)]
    obtain ⟨one,r3⟩ := simple z zm z2 z3 z5 zy
    change Even ((1+z^n.factorization z).factorization y)
    rw [one,pow_one]
    rcases Nat.even_or_odd ((1+z).factorization y) with pos|neg
    · exact pos
    have dz : y∣1+z := by
      by_contra no
      rw [Nat.factorization_eq_zero_of_not_dvd no] at neg
      exact (by decide : ¬Odd (0:ℕ)) neg
    exact (absent ⟨z,zm,one,r3,neg,dz,price hp high eq yr zp (zp.odd_of_ne_two z2) r3 dz⟩).elim
  have twoExp : 1≤n.factorization 2 := by rw [binary]; exact oa.pos
  have tm : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    by simpa using (Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr twoExp,nz⟩
  have other : Even (∑z∈n.primeFactors.erase 2,f z) := Finset.even_sum f erow
  have d : ¬y∣2 := fun dv => (by omega : ¬y≤2) (Nat.le_of_dvd (by decide) dv)
  have val := congrArg (fun x : ℕ => x.factorization y) balance
  change (∏ z ∈ n.primeFactors, (1+z^n.factorization z)).factorization y = (2*n).factorization y at val
  rw [Nat.factorization_prod_apply (by intro z hz; omega),Nat.factorization_mul (by decide) nz,
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd d,zero_add] at val
  change (∑z∈n.primeFactors, f z)=n.factorization y at val
  rw [←Finset.sum_erase_add n.primeFactors f tm] at val
  have v2 : f 2=1+(a/p).factorization y := by
    dsimp [f]; rw [binary]; exact seed_value yp yr oa pa eq
  rw [v2] at val
  have := Nat.even_iff.mp other
  have := Nat.even_iff.mp small
  have := Nat.even_iff.mp ey
  omega


private theorem modular_filter {y z t p : ℕ} (yr : y%24=19) (eq : 2^p+1=3*y)
    (hr : z+1=2*y*t) (zp : z.Prime) (tc : t%3=1) :
    (2*t-1).Coprime (2^(p-1)-1) := by
  apply Nat.coprime_of_dvd
  intro r rp rt rd
  have t0 : 0<t := by omega
  have y0 : 1<y := by omega
  have p0 : 0<p := by
    by_contra! bad
    have : p=0 := by omega
    rw [this,pow_zero] at eq
    omega
  have pform : p-1+1=p := by omega
  have ppos : 0<(2:ℕ)^(p-1) := Nat.pow_pos (by decide)
  have diff : 3*(y-1)=2*(2^(p-1)-1) := by
    have ep := eq
    rw [←pform,pow_succ] at ep
    omega
  have r3 : ¬r∣3 := by
    intro rr
    have e := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp rr
    rw [e] at rt
    omega
  have ry : r∣y-1 := (rp.dvd_mul.mp (diff ▸ dvd_mul_of_dvd_right rd 2)).resolve_left r3
  have f : z=(2*t-1)+(y-1)*(2*t) := by
    have d : y-1+1=y := by omega
    have d' : 2*t-1+1=2*t := by omega
    nlinarith [congrArg (fun x : ℕ => x*(2*t)) d]
  have rz : r∣z := f ▸ dvd_add rt (dvd_mul_of_dvd_left ry _)
  have same := (Nat.prime_dvd_prime_iff_eq rp zp).mp rz
  have le := Nat.le_of_dvd (show 0<2*t-1 by omega) rt
  have gt : 2*t-1<z := by
    rw [f]
    apply Nat.lt_add_of_pos_right
    exact Nat.mul_pos (by omega) (by omega)
  omega

private theorem strengthened_price {p y z : ℕ} (hp : Odd p) (high : 100<p) (p3 : p%3=1)
    (eq : 2^p+1=3*y) (yr : y%24=19) (zp : z.Prime) (zo : Odd z) (zr : z%3=1)
    (dz : y∣1+z) : 14*y ≤ z+1 := by
  have low := price hp high eq yr zp zo zr dz
  obtain ⟨t,ht⟩ := dz
  have a := congrArg (fun n : ℕ => n%6) ht
  have y6 : y%6=1 := by omega
  have z2 := Nat.odd_iff.mp zo
  change (1+z)%6=(y*t)%6 at a
  rw [Nat.mul_mod,y6,one_mul,Nat.mod_mod] at a
  have t14 : 14≤t := by
    by_contra! small
    have t8 : 8≤t := by
      have cmp : y*8≤y*t := by rw [←ht]; omega
      exact Nat.le_of_mul_le_mul_left cmp (show 0<y by omega)
    have tEq : t=8 := by omega
    have f := modular_filter yr eq (t:=4) (z:=z)
      (by rw [tEq] at ht; rw [Nat.add_comm] at ht; nlinarith) zp (by decide)
    have sevenD : 7∣2^(p-1)-1 := by
      have idx : p-1=3*(p/3) := by omega
      have mod : 2^(p-1)%7=1 := by rw [idx,pow_mul,Nat.pow_mod]; norm_num
      omega
    change Nat.Coprime 7 (2^(p-1)-1) at f
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mp f sevenD
  rw [Nat.add_comm z 1,ht,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ t14


def H1 : Prop :=
  ∀ p y h : ℕ, p.Prime → 100 < p → y.Prime → Odd h →
    2^p+1=3*y^h → h=1

def H2 : Prop :=
  ∃ M : ℕ, ∀ n a y : ℕ, (Erdos1052.IsUnitaryPerfect n ∧ a=padicValNat 2 n ∧
    (∀ r, r∈({5,y}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n) ∧ y≠5 ∧
    n.factorization 5%8=4 ∧ n.factorization 3=1 ∧ a%6=1 ∧
    (∀ p : ℕ, p.Prime → p∣a → p%3=1) ∧
    (∀ p∈n.primeFactors, p≠2 → p≠3 → p∉({5,y}:Finset ℕ) → p%3=1) ∧
    (∀ z∈({5,y}:Finset ℕ), z%3=2 → Even (n.factorization z)) ∧
    (∀ z∈({5,y}:Finset ℕ), z^2∣2^a+1 ∨ ∃ r∈n.primeFactors, r≠2 ∧ r≠z ∧ z∣1+r^n.factorization r) ∧
    (∀ p : ℕ, p.Prime → p≤100 → ¬p^2∣a) ∧ (∃ p : ℕ, p.Prime ∧ p∣a ∧ 100<p) ∧
    2^a.primeFactors.card + (if n.factorization 19=1 then 1 else 0) +
      (if n.factorization 79=1 then 1 else 0) +
      (if y%3=2 then (2^a+1).factorization y else 0) ≤
      1+n.factorization 5 + (if y%3=2 then n.factorization y else if y%24=19 then 2 else 0) ∧
    (y%3=2 → y∣2^a+1 → 12005≤y ∧ y^2∣2^a+1 ∧ y^2∣2^(y-1)-1)) →
    ∀ p : ℕ, p.Prime → 100 < p → p∣a → ¬p^2∣a → y%24=19 →
    2^p+1=3*y → orderOf (2:ZMod y)=2*p → Even (n.factorization y) →
    n.factorization 79=1 → (Odd ((a/p).factorization y) ∧ p*y≤a) → p≤M

def H3 : Prop :=
  ∃ M : ℕ, ∀ n a y : ℕ, (Erdos1052.IsUnitaryPerfect n ∧ a=padicValNat 2 n ∧
    (∀ r, r∈({5,y}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n) ∧ y≠5 ∧
    n.factorization 5%8=4 ∧ n.factorization 3=1 ∧ a%6=1 ∧
    (∀ p : ℕ, p.Prime → p∣a → p%3=1) ∧
    (∀ p∈n.primeFactors, p≠2 → p≠3 → p∉({5,y}:Finset ℕ) → p%3=1) ∧
    (∀ z∈({5,y}:Finset ℕ), z%3=2 → Even (n.factorization z)) ∧
    (∀ z∈({5,y}:Finset ℕ), z^2∣2^a+1 ∨ ∃ r∈n.primeFactors, r≠2 ∧ r≠z ∧ z∣1+r^n.factorization r) ∧
    (∀ p : ℕ, p.Prime → p≤100 → ¬p^2∣a) ∧ (∃ p : ℕ, p.Prime ∧ p∣a ∧ 100<p) ∧
    2^a.primeFactors.card + (if n.factorization 19=1 then 1 else 0) +
      (if n.factorization 79=1 then 1 else 0) +
      (if y%3=2 then (2^a+1).factorization y else 0) ≤
      1+n.factorization 5 + (if y%3=2 then n.factorization y else if y%24=19 then 2 else 0) ∧
    (y%3=2 → y∣2^a+1 → 12005≤y ∧ y^2∣2^a+1 ∧ y^2∣2^(y-1)-1)) →
    ∀ p : ℕ, p.Prime → 100 < p → p∣a → ¬p^2∣a → y%24=19 →
    2^p+1=3*y → orderOf (2:ZMod y)=2*p → Even (n.factorization y) →
    n.factorization 79=1 → (∃ z∈n.primeFactors, n.factorization z=1 ∧ z%3=1 ∧
      Odd ((1+z).factorization y) ∧ y∣1+z ∧ 14*y≤z+1) → p≤M

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro jac binary supplier
  obtain ⟨u,hu⟩ := binary
  obtain ⟨v,hv⟩ := supplier
  refine ⟨max u v, ?_⟩
  intro n a y cfg p h pp high pa simpleP yr oh power order evenY at79
  have hu0 := hu n a y cfg
  have hv0 := hv n a y cfg
  obtain ⟨hn,eqa,rep,_,at5,at3,am,pmods,mods,rest⟩ := cfg
  have yp := ((rep y).mp (by simp)).1
  have he := jac p y h pp high yp oh power
  subst h
  rw [pow_one] at power
  have simple (z : ℕ) (zm : z ∈ n.primeFactors) (n2 : z ≠ 2) (n3 : z ≠ 3) (n5 : z ≠ 5) (ny : z ≠ y) :
      n.factorization z = 1 ∧ z%3=1 := by
    have outside : z ∉ ({5,y}:Finset ℕ) := by simp [n5,ny]
    have zp := Nat.prime_of_mem_primeFactors zm
    have pos := zp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors zm)
    have small : ¬ 2 ≤ n.factorization z := fun hz =>
      outside ((rep z).mpr ⟨zp,n2,(zp.pow_dvd_iff_le_factorization hn.2.ne').mpr hz⟩)
    exact ⟨by omega,mods z zm n2 n3 outside⟩
  have bounds := alternatives hn.2.ne' yp yr (pp.odd_of_ne_two (by omega)) high pa
    (Nat.odd_iff.mpr (by omega)) power ((Nat.factorization_def n Nat.prime_two).trans eqa.symm)
    at3 at5 evenY simple (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn)
  rcases bounds with e | e
  · exact (hu0 p pp high pa simpleP yr power order evenY at79 e).trans (le_max_left _ _)
  · obtain ⟨z,zm,simpZ,modZ,oddZ,divZ,basePrice⟩ := e
    have zp := Nat.prime_of_mem_primeFactors zm
    have zOdd := zp.odd_of_ne_two (by omega)
    have price := strengthened_price (pp.odd_of_ne_two (by omega)) high (pmods p pp pa)
      power yr zp zOdd modZ divZ
    exact (hv0 p pp high pa simpleP yr power order evenY at79
      ⟨z,zm,simpZ,modZ,oddZ,divZ,price⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1
