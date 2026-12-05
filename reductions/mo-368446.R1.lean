import OMAStatements.S_mo_368446

/-!
# Modular sums of cubes and the height of exact solutions

Can 1³ + 2³ + ⋯ + n³ be exactly the sum of two positive cubes for infinitely many n? Write T=n(n+1)/2, so the target is T². This partial result proves that every n passes every modular test. Given any positive modulus and any bound B, there exist y>B and a prime p>y such that p and y are coprime and p³+y³≡T² modulo that modulus. This includes n=1, where equality over positive integers is impossible.

The proof constructs solutions over prime fields, handles 7 and the singular prime 3 explicitly, lifts to prime powers, and combines them by the Chinese remainder theorem. Dirichlet's theorem in arithmetic progressions gives the prime representative. For each n, an exact finite divisor test recovers a pair of positive cubes precisely when one exists. At modulus 2T²+1, let H be the least possible maximum of two positive modular representatives. An exact solution exists precisely when H³≤T². The first reduction hypothesis, modular solubility, is proved for all indices. Whether the height bound holds at arbitrarily large indices remains open.

Kevin Broughan characterized sums of two cubes and the exceptional moduli 7 and 9 in [Characterizing the Sum of Two Cubes](https://cs.uwaterloo.ca/journals/JIS/VOL6/Broughan/broughan25.html). Here the triangular-square family admits a first coordinate invertible modulo every modulus, including the exceptional ones. The [original MathOverflow question](https://mathoverflow.net/questions/368446) supplies the example n=524³, also checked in this file. The desk notes of @kenja-b give an earlier finite divisor search and @nijv studies polynomial parametrizations. Credit to @JeremyDevs for the registered statement.
-/

namespace OMA.CubePairs
open Finset

private theorem locations {m j i : ℕ} (hm : 3 ≤ m) (h1 : 1 ≤ j) (h2 : j ≤ 2)
    (bound : i ≤ 2*m+1) :
    m ∣ m-j+i ↔ i=j ∨ i=m+j ∨ i=2*m+j := by
  constructor
  · rintro ⟨k,hk⟩
    have cap : k ≤ 3 := by
      by_contra! big
      have u := Nat.mul_le_mul_left m big
      omega
    interval_cases k <;> simp_all <;> omega
  · rintro (rfl|rfl|rfl)
    · exact ⟨1,by omega⟩
    · exact ⟨2,by omega⟩
    · exact ⟨3,by omega⟩

private theorem pick {K : Type*} [Field K] (d k : ℕ) :
    (∑ i ∈ range (d+1), if i=k then (d.choose i:K) else 0)=(d.choose k:K) := by
  classical
  simp only [sum_ite_eq',mem_range]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega : d<k),Nat.cast_zero]

private def moment {p : ℕ} [Fact p.Prime] (m j : ℕ) (f : ZMod p → ZMod p) : ZMod p :=
  -∑ x : (ZMod p)ˣ, (x : ZMod p)^(3*(m-j))*f ((x : ZMod p)^3)

theorem moment_binomial {p m j d : ℕ} [Fact p.Prime] (hp : p=3*m+1)
    (hm : 3 ≤ m) (h1 : 1 ≤ j) (h2 : j ≤ 2) (hd : d ≤ 2*m+1) :
    moment (p:=p) m j (fun z => (z+1)^d) =
    (d.choose j:ZMod p) + (d.choose (m+j):ZMod p) + (d.choose (2*m+j):ZMod p) := by
  classical
  unfold moment
  simp only [add_pow,one_pow,mul_one,mul_sum]
  rw [sum_comm,← sum_neg_distrib]
  have entry (i : ℕ) (hi : i∈range (d+1)) :
      -(∑ x : (ZMod p)ˣ, (x:ZMod p)^(3*(m-j))*(((x:ZMod p)^3)^i * (d.choose i:ZMod p))) =
      (if i=j then (d.choose i:ZMod p) else 0) +
      (if i=m+j then (d.choose i:ZMod p) else 0) +
      (if i=2*m+j then (d.choose i:ZMod p) else 0) := by
    simp only [← mul_assoc,← pow_mul,← pow_add,← sum_mul]
    rw [← Nat.mul_add,FiniteField.sum_pow_units,ZMod.card]
    have eq : p-1=3*m := by omega
    simp only [eq,Nat.mul_dvd_mul_iff_left (by decide : 0<3)]
    simp only [locations (i:=i) hm h1 h2 (by have := mem_range.mp hi;omega)]
    by_cases a : i=j <;> by_cases b : i=m+j <;> by_cases c : i=2*m+j <;>
      simp_all
  rw [sum_congr rfl entry,sum_add_distrib,sum_add_distrib,pick,pick,pick]

theorem moment_relation {p m j : ℕ} [Fact p.Prime] (b : ZMod p)
    (h : ∀ x : ZMod p, (x^3+1)^(2*m+1)-(1+b)*(x^3+1)^(m+1)+b*(x^3+1)=0) :
    moment m j (fun z => (z+1)^(2*m+1)) - (1+b)*moment m j (fun z => (z+1)^(m+1))
      + b*moment m j (fun z => (z+1)^1)=0 := by
  classical
  unfold moment
  simp only [mul_neg,Finset.mul_sum,pow_one]
  have sumzero : (∑ x : (ZMod p)ˣ, (
      (x:ZMod p)^(3*(m-j)) * ((x:ZMod p)^3+1)^(2*m+1) -
      (1+b)*((x:ZMod p)^(3*(m-j)) * ((x:ZMod p)^3+1)^(m+1)) +
      b*((x:ZMod p)^(3*(m-j))*((x:ZMod p)^3+1))))=0 := by
    apply Finset.sum_eq_zero
    intro x _
    linear_combination ((x:ZMod p)^(3*(m-j)))*h (x:ZMod p)
  rw [sum_add_distrib,sum_sub_distrib] at sumzero
  linear_combination -sumzero

end OMA.CubePairs

namespace OMA.CubePairs

theorem cube_of_power_one {p m : ℕ} [Fact p.Prime] (hp : p=3*m+1)
    (hm : 0 < m) {a : ZMod p} (ha : a^m=1) : ∃ x : ZMod p, x^3=a := by
  have nz : a≠0 := by intro z;rw [z,zero_pow hm.ne'] at ha;exact zero_ne_one ha
  let u := Units.mk0 a nz
  have hu : u^m=1 := Units.ext (by simpa [u] using ha)
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α:=(ZMod p)ˣ)
  have ord : orderOf g=3*m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg,Nat.card_units,Nat.card_eq_fintype_card,ZMod.card]
    omega
  obtain ⟨i,hi⟩ := mem_powers_iff_mem_zpowers.mpr (hg u)
  change g^i=u at hi
  have v : g^(i*m)=1 := by rw [pow_mul,hi,hu]
  have dv := orderOf_dvd_of_pow_eq_one v
  rw [ord] at dv
  obtain ⟨k,hk⟩ := (Nat.mul_dvd_mul_iff_right hm).mp dv
  refine ⟨↑(g^k),?_⟩
  have h : (g^k)^3=u := by rw [← pow_mul,Nat.mul_comm,← hk,hi]
  exact congrArg Units.val h

theorem missing_polynomial {p m : ℕ} [Fact p.Prime] (hp : p=3*m+1) (hm : 0 < m)
    {t : ZMod p} (missing : ¬ ∃ x y : ZMod p, x^3+y^3=t) :
    ∃ b : ZMod p, b^2+b+1=0 ∧ ∀ x : ZMod p,
      (x^3+1)^(2*m+1) - (1+b)*(x^3+1)^(m+1) + b*(x^3+1)=0 := by
  have fermat (u : ZMod p) (hu : u≠0) : (u^m)^3=1 := by
    rw [← pow_mul,show m*3=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hu
  have tn : t≠0 := by rintro rfl;exact missing ⟨0,0,by norm_num⟩
  let d := t^m
  have one : d≠1 := by
    intro h
    obtain ⟨u,h⟩ := cube_of_power_one hp hm h
    exact missing ⟨u,0,by simp [h]⟩
  have cub : d^3=1 := fermat t tn
  have prod : (d-1)*(d^2+d+1)=0 := by linear_combination cub
  have quad := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr one)
  let b := d^2
  have sb : d+b = -1 := by dsimp [b];linear_combination quad
  have db : d*b=1 := by dsimp [b];linear_combination cub
  refine ⟨b,?_,?_⟩
  · dsimp [b];linear_combination d*cub + quad
  · intro x
    let a := x^3+1
    have result : a*(a^m-1)*(a^m-b)=0 := by
      by_cases zero : a=0
      · simp [zero]
      have no : a^m≠d := by
        intro e
        have power : (t/a)^m=1 := by rw [div_pow,e];exact div_self (pow_ne_zero _ tn)
        obtain ⟨u,hu⟩ := cube_of_power_one hp hm power
        refine missing ⟨x*u,u,?_⟩
        rw [mul_pow,hu,← add_one_mul]
        change a*(t/a)=t
        field_simp
      have h : (a^m-1)*(a^m-d)*(a^m-b)=0 := by
        calc _ = (a^m-1)*((a^m)^2-(d+b)*a^m+d*b) := by ring
             _ = 0 := by rw [sb,db];linear_combination fermat a zero
      rcases mul_eq_zero.mp h with h|h
      · rcases mul_eq_zero.mp h with h|h
        · rw [h];ring
        · exact False.elim (no (sub_eq_zero.mp h))
      · rw [h,mul_zero]
    change a^(2*m+1)-(1+b)*a^(m+1)+b*a=0
    rw [pow_succ,pow_succ,Nat.mul_comm 2 m,pow_mul]
    linear_combination result

end OMA.CubePairs

namespace OMA.CubePairs

theorem obstruct {p m : ℕ} [Fact p.Prime] (hp : p=3*m+1) (hm : 3 ≤ m)
    {b : ZMod p} (quad : b^2+b+1=0)
    (relation : ∀ x : ZMod p,(x^3+1)^(2*m+1)-(1+b)*(x^3+1)^(m+1)+b*(x^3+1)=0) :
    p ∣ 7 := by
  have first := moment_relation (m:=m) (j:=1) b relation
  have second := moment_relation (m:=m) (j:=2) b relation
  simp only [moment_binomial hp hm (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) (by omega : 2*m+1 ≤ 2*m+1),
    moment_binomial hp hm (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) (by omega : m+1 ≤ 2*m+1),
    moment_binomial hp hm (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) (by omega : 1 ≤ 2*m+1)] at first
  simp only [moment_binomial hp hm (by decide : 1 ≤ 2) (by decide : 2 ≤ 2) (by omega : 2*m+1 ≤ 2*m+1),
    moment_binomial hp hm (by decide : 1 ≤ 2) (by decide : 2 ≤ 2) (by omega : m+1 ≤ 2*m+1),
    moment_binomial hp hm (by decide : 1 ≤ 2) (by decide : 2 ≤ 2) (by omega : 1 ≤ 2*m+1)] at second
  simp only [Nat.choose_one_right,Nat.choose_self,Nat.choose_eq_zero_of_lt (by omega : m+1 < 2*m+1),
    Nat.choose_eq_zero_of_lt (by omega : 1 < m+1),Nat.choose_eq_zero_of_lt (by omega : 1 < 2*m+1),
    Nat.cast_zero,Nat.cast_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at first
  simp only [Nat.choose_eq_zero_of_lt (by omega : 2*m+1 < 2*m+2),
    Nat.choose_eq_zero_of_lt (by omega : m+1 < m+2),Nat.choose_eq_zero_of_lt (by omega : m+1 < 2*m+2),
    Nat.choose_eq_zero_of_lt (by omega : 1 < m+2),Nat.choose_eq_zero_of_lt (by omega : 1 < 2*m+2),
    Nat.choose_eq_zero_of_lt (by decide : 1 < 2),Nat.cast_zero,add_zero,mul_zero] at second
  have choose2 (n : ℕ) (hn : 1 ≤ n) :
      ((n.choose 2 : ℕ):ZMod p)*2=(n:ZMod p)*((n:ZMod p)-1) := by
    have eq := Nat.choose_succ_right_eq n 1
    simp only [Nat.choose_one_right] at eq
    have h := congrArg (fun v : ℕ => (v:ZMod p)) eq
    push_cast [Nat.cast_sub hn] at h
    exact h
  have shift : (((2*m+1).choose (m+2):ℕ):ZMod p)*((m:ZMod p)+2) =
      (((2*m+1).choose (m+1):ℕ):ZMod p)*(m:ZMod p) := by
    have eq := Nat.choose_succ_right_eq (2*m+1) (m+1)
    rw [show 2*m+1-(m+1)=m by omega] at eq
    simpa [Nat.add_assoc] using congrArg (fun z : ℕ => (z:ZMod p)) eq
  have large := choose2 (2*m+1) (by omega)
  have small := choose2 (m+1) (by omega)
  push_cast at large small
  have factor : (m:ZMod p)*((m:ZMod p)+1)*(2*(2*(m:ZMod p)+1)-(1+b)*(m:ZMod p))=0 := by
    linear_combination 2*((m:ZMod p)+2)*second - ((m:ZMod p)+2)*large - 2*shift +
      (1+b)*((m:ZMod p)+2)*small - 2*(m:ZMod p)*first
  have char : 3*(m:ZMod p)+1=0 := by
    have H : ((3*m+1:ℕ):ZMod p)=0 := by rw [← hp];simp
    simpa using H
  have nz (n : ℕ) (h : 0 < n) (k : n < p) : (n:ZMod p)≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt h k
  have mn := nz m (by omega) (by omega)
  have sn : (m:ZMod p)+1≠0 := by exact_mod_cast nz (m+1) (by omega) (by omega)
  have core := (mul_eq_zero.mp factor).resolve_left (mul_ne_zero mn sn)
  have bzero : (m:ZMod p)*(b+3)=0 := by linear_combination -core + 2*char
  have be := (mul_eq_zero.mp bzero).resolve_left mn
  have seven : (7:ZMod p)=0 := by linear_combination quad - (b-2)*be
  exact (ZMod.natCast_eq_zero_iff 7 p).mp seven

end OMA.CubePairs

namespace OMA.CubePairs
open Finset

private def triangle : ℕ → ℕ
  | 0 => 0
  | n+1 => triangle n + (n+1)

theorem twice_triangle (n : ℕ) : 2*triangle n=n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [triangle]; nlinarith

theorem cube_sum (n : ℕ) : ∑ k ∈ Icc 1 n,k^3 = (triangle n)^2 := by
  induction n with
  | zero => simp [triangle]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),ih,triangle]
    nlinarith [congrArg (fun x => x*(n+1)) (twice_triangle n)]

theorem periodic_nine (n : ℕ) :
    ((triangle n:ZMod 9)^2=0 ∨ (triangle n:ZMod 9)^2=1) := by
  have finite : ∀ t u : ZMod 9, 2*t = u*(u+1) → t^2=0 ∨ t^2=1 := by decide +kernel
  apply finite _ (n:ZMod 9)
  simpa using congrArg (fun z : ℕ => (z:ZMod 9)) (twice_triangle n)

theorem exceptional_seven (n : ℕ) : ∃ x y : ZMod 7, x≠0 ∧ x^3+y^3=(triangle n:ZMod 7)^2 := by
  have finite : ∀ t u : ZMod 7, 2*t=u*(u+1) → ∃ x y : ZMod 7, x≠0 ∧ x^3+y^3=t^2 := by decide +kernel
  apply finite _ (n:ZMod 7)
  simpa using congrArg (fun z : ℕ => (z:ZMod 7)) (twice_triangle n)

end OMA.CubePairs

namespace OMA.CubePairs

theorem prime_universal {p : ℕ} [Fact p.Prime] (other : p≠7) (t : ZMod p) :
    ∃ x y : ZMod p, x^3+y^3=t := by
  have prime : p.Prime := Fact.out
  by_cases zero : t=0
  · exact ⟨0,0,by simp [zero]⟩
  by_cases three : p=3
  · subst p
    exact ⟨t,0,by simpa using FiniteField.pow_card t⟩
  by_cases one : p%3=1
  · let m := p/3
    have hp : p=3*m+1 := by dsimp [m];omega
    have hm : 3 ≤ m := by
      by_contra! sm
      interval_cases m <;> simp_all <;> norm_num at prime
    by_contra missing
    obtain ⟨b,quad,h⟩ := missing_polynomial hp (by omega) missing
    have dvd := obstruct hp hm quad h
    have eq := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp dvd
    exact eq.elim prime.ne_one other
  · have non : ¬ 3 ∣ p := fun h => three (((Nat.dvd_prime prime).mp h).resolve_left (by decide)).symm
    have rem : p%3=2 := by omega
    obtain ⟨m,hm⟩ : ∃ m : ℕ,p=3*m+2 := ⟨p/3,by omega⟩
    have hpow : t^(p-1)=1 := ZMod.pow_card_sub_one_eq_one zero
    refine ⟨t^(2*m+1),0,?_⟩
    rw [← pow_mul,show (2*m+1)*3=(p-1)*2+1 by omega,pow_succ,pow_mul,hpow]
    simp

theorem prime_regular {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ∃ x y : ZMod p, x≠0 ∧ x^3+y^3=(triangle n:ZMod p)^2 := by
  by_cases seven : p=7
  · subst p;exact exceptional_seven n
  · by_cases zero : (triangle n:ZMod p)^2=0
    · exact ⟨1,-1,one_ne_zero,by rw [zero];ring⟩
    obtain ⟨x,y,h⟩ := prime_universal seven ((triangle n:ZMod p)^2)
    by_cases hx : x=0
    · refine ⟨y,x,?_,by rwa [add_comm]⟩
      intro hy;rw [hx,hy] at h;simp at h;exact zero h.symm
    · exact ⟨x,y,hx,h⟩

end OMA.CubePairs

namespace OMA.CubePairs

private def cubic (a b c x : ℤ) := a*x^3+b*x^2+c*x
private def tangent (a b c x : ℤ) := 3*a*x^2+2*b*x+c

theorem lift_cubic {p : ℕ} [Fact p.Prime] (a b c n u : ℤ)
    (root : (p:ℤ) ∣ n-cubic a b c u)
    (simple : ((tangent a b c u:ℤ):ZMod p)≠0) (e : ℕ) :
    ∃ x : ℤ, (x:ZMod p)=(u:ZMod p) ∧ (p:ℤ)^(e+1) ∣ n-cubic a b c x := by
  induction e with
  | zero => exact ⟨u,rfl,by simpa using root⟩
  | succ e ih =>
    obtain ⟨x,hx,q,hq⟩ := ih
    let M : ℤ := (p:ℤ)^(e+1)
    change n-cubic a b c x=M*q at hq
    have D : ((tangent a b c x:ℤ):ZMod p)≠0 := by
      unfold tangent at simple ⊢;push_cast at simple ⊢;rwa [hx]
    let residue : ZMod p := (q:ZMod p)/(tangent a b c x:ℤ)
    let h : ℤ := residue.val
    have rh : (h:ZMod p)=residue := by simp [h]
    have divi : (p:ℤ) ∣ q - h*tangent a b c x := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
      push_cast
      rw [rh]
      exact div_mul_cancel₀ _ D
    obtain ⟨z,hz⟩ := divi
    let R := a*(3*x*h^2+M*h^3)+b*h^2
    have expand : cubic a b c (x+M*h)=cubic a b c x + M*h*tangent a b c x + M^2*R := by
      unfold cubic tangent R;ring
    refine ⟨x+M*h,?_,?_⟩
    · simp [M,hx]
    · refine ⟨z-(p:ℤ)^e*R,?_⟩
      rw [expand,pow_succ (p:ℤ) (e+1)]
      change n - (cubic a b c x + M*h*tangent a b c x + M^2*R) = M*p * (z-(p:ℤ)^e*R)
      have hM : M=(p:ℤ)^e*p := pow_succ _ _
      linear_combination hq + M*hz - M*R*hM

end OMA.CubePairs

namespace OMA.CubePairs

private def attainable (d : ℕ) (t : ℤ) : Prop := ∃ x y : ZMod d, IsUnit x ∧ x^3+y^3=(t:ZMod d)

theorem from_integral {p e : ℕ} [Fact p.Prime] {t x y : ℤ} (regular : (x:ZMod p)≠0) (h : (p:ℤ)^e ∣ t-(x^3+y^3)) :
    attainable (p^e) t := by
  have c := (ZMod.coe_int_isUnit_iff_isCoprime x p).mp (isUnit_iff_ne_zero.mpr regular)
  have unit : IsUnit (x:ZMod (p^e)) := (ZMod.coe_int_isUnit_iff_isCoprime x _).mpr (by push_cast;exact c.pow_left)
  refine ⟨x,y,unit,?_⟩
  have hh : ((x^3+y^3:ℤ):ZMod (p^e))=(t:ZMod (p^e)) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (by simpa using h)
  simpa using hh

theorem three_powers {t y q : ℤ} (base : t=1+y^3+9*q) (e : ℕ) :
    attainable (3^(e+1)) t := by
  have start : (3:ℤ) ∣ q-cubic 3 3 1 q := ⟨-q^3-q^2,by unfold cubic;ring⟩
  have unit : ((tangent 3 3 1 q:ℤ):ZMod 3)≠0 := by
    unfold tangent;push_cast;norm_num
    simp only [show (9:ZMod 3)=0 by decide,show (6:ZMod 3)=0 by decide,zero_mul,zero_add,one_ne_zero,not_false_eq_true]
  obtain ⟨z,_,j,hj⟩ := lift_cubic (p:=3) 3 3 1 q q start unit e
  apply from_integral (x:=1+3*z) (y:=y)
  · push_cast
    simp [show (3:ZMod 3)=0 by decide]
  refine ⟨9*j,?_⟩
  rw [base]
  unfold cubic at hj
  linear_combination 9*hj

theorem prime_powers {p : ℕ} (pr : p.Prime) (n e : ℕ) :
    attainable (p^(e+1)) ((triangle n:ℤ)^2) := by
  let : Fact p.Prime := ⟨pr⟩
  let t := (triangle n:ℤ)^2
  change attainable _ t
  by_cases three : p=3
  · subst p
    rcases periodic_nine n with a|a
    · have h : (9:ℤ) ∣ t-0 := (ZMod.intCast_eq_intCast_iff_dvd_sub 0 t 9).mp (by simpa [t] using a.symm)
      obtain ⟨q,hq⟩ := h
      apply three_powers (y:=-1) (q:=q) _ e
      linear_combination hq
    · have h : (9:ℤ) ∣ t-1 := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 t 9).mp (by simpa [t] using a.symm)
      obtain ⟨q,hq⟩ := h
      apply three_powers (y:=0) (q:=q) _ e
      linear_combination hq
  · obtain ⟨v,w,hv,eq⟩ := prime_regular (p:=p) n
    let u : ℤ := v.val
    let y : ℤ := w.val
    have ux : (u:ZMod p)=v := by simp [u]
    have uy : (y:ZMod p)=w := by simp [y]
    have start : (p:ℤ) ∣ (t-y^3)-cubic 1 0 0 u := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
      simp [cubic,t,ux,uy]
      linear_combination eq
    have non : (3:ZMod p)≠0 := by
      have notdiv : ¬ p ∣ 3 := fun h => ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h).elim pr.ne_one three
      exact fun h => notdiv ((ZMod.natCast_eq_zero_iff 3 p).mp h)
    have unit : ((tangent 1 0 0 u:ℤ):ZMod p)≠0 := by
      simpa [tangent,ux] using mul_ne_zero non (pow_ne_zero 2 hv)
    obtain ⟨x,xResid,j,hj⟩ := lift_cubic (p:=p) 1 0 0 (t-y^3) u start unit e
    apply from_integral (x:=x) (y:=y) (by rwa [xResid,ux])
    exact ⟨j,by unfold cubic at hj;linear_combination hj⟩

theorem all_moduli (n d : ℕ) (hd : d≠0) : attainable d ((triangle n:ℤ)^2) := by
  let t := (triangle n:ℤ)^2
  change attainable d t
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hd rfl).elim
  | one => exact ⟨1,0,isUnit_one,Subsingleton.elim _ _⟩
  | prime_pow p e hp he =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    exact prime_powers hp n k
  | coprime a b ha hb h ihA ihB =>
    obtain ⟨x,y,xunit,xy⟩ := ihA (by omega)
    obtain ⟨u,v,uunit,uv⟩ := ihB (by omega)
    let E := ZMod.chineseRemainder h
    have unit : IsUnit (x,u) := Prod.isUnit_iff.mpr ⟨xunit,uunit⟩
    refine ⟨E.symm (x,u),E.symm (y,v),unit.map E.symm.toMonoidHom,E.injective ?_⟩
    rw [map_add,map_pow,map_pow,E.apply_symm_apply,E.apply_symm_apply,map_intCast]
    exact Prod.ext xy uv

end OMA.CubePairs

namespace OMA.CubePairs

private def represented (n : ℕ) : Prop := ∃ x y : ℕ, 0<x ∧ 0<y ∧ x^3+y^3=(triangle n)^2

/-- Given a divisor d=x+y of the target, use the floor square root of the discriminant. -/
private def splitTest (T d : ℕ) : Bool :=
  let v := (4*(T^2/d)-d^2)/3
  let w := Nat.sqrt v
  decide (0<d ∧ d ∣ T^2 ∧ w<d ∧ w%2=d%2 ∧ 4*(T^2/d)=d^2+3*w^2)

theorem split_exact (n : ℕ) : represented n ↔ ∃ d ∈ (triangle n^2).divisors,
    splitTest (triangle n) d=true := by
  let T := triangle n
  constructor
  · rintro ⟨x,y,hx,hy,eq⟩
    wlog hxy : x ≤ y generalizing x y
    · exact this y x hy hx ((Nat.add_comm _ _).trans eq) (by omega)
    let d := x+y
    let w := y-x
    have add : w+x=y := Nat.sub_add_cancel hxy
    have eq' : T^2=x^3+y^3 := eq.symm
    have pos : 0<T^2 := by rw [eq'];positivity
    have div : d ∣ T^2 := by
      simpa [eq',d] using ((show Odd 3 from ⟨1,rfl⟩).nat_add_dvd_pow_add_pow (x:=x) (y:=y))
    have factor : 4*T^2=d*(d^2+3*w^2) := by dsimp [d];rw [eq',← add];ring
    have exactDiv : 4*(T^2/d)=d^2+3*w^2 := by
      have hc : T^2/d*d=T^2 := Nat.div_mul_cancel div
      have posD : 0<d := by dsimp [d];omega
      apply Nat.eq_of_mul_eq_mul_left posD
      nlinarith only [factor,congrArg (fun t => 4*t) hc]
    have square : (4*(T^2/d)-d^2)/3=w^2 := by rw [exactDiv];simp
    refine ⟨d,Nat.mem_divisors.mpr ⟨div,pos.ne'⟩,?_⟩
    change splitTest T d=true
    unfold splitTest
    simp only [square,Nat.sqrt_eq']
    apply decide_eq_true
    refine ⟨by dsimp [d];omega,div,by dsimp [d];omega,by dsimp [d];omega,exactDiv⟩
  · rintro ⟨d,_,h⟩
    let w := Nat.sqrt ((4*(T^2/d)-d^2)/3)
    change decide (0<d ∧ d∣T^2 ∧ w<d ∧ w%2=d%2 ∧ 4*(T^2/d)=d^2+3*w^2)=true at h
    obtain ⟨hd,dv,hw,par,eq⟩ := of_decide_eq_true h
    let x := (d-w)/2
    let y := (d+w)/2
    have hx : 0<x := by dsimp [x];omega
    have hy : 0<y := by dsimp [y];omega
    have sum : d=x+y := by dsimp [x,y];omega
    have diff : y=w+x := by dsimp [x,y];omega
    have ef : 4*T^2=d*(d^2+3*w^2) := by
      have c := Nat.div_mul_cancel dv
      nlinarith only [congrArg (fun z => d*z) eq,congrArg (fun z => 4*z) c]
    refine ⟨x,y,hx,hy,?_⟩
    change x^3+y^3=T^2
    rw [sum,diff] at ef
    rw [diff]
    nlinarith only [ef]

end OMA.CubePairs

namespace OMA.CubePairs

private def feasible (n d : ℕ) : Set ℕ := {h | ∃ x y : ℕ, 0<x ∧ 0<y ∧ x ≤ h ∧ y ≤ h ∧
    x^3+y^3 ≡ (triangle n)^2 [MOD d]}

private noncomputable def height (n d : ℕ) := sInf (feasible n d)
private def modulus (n : ℕ) := 2*(triangle n)^2+1

theorem local_positive (n d : ℕ) (hd : 0<d) : d∈feasible n d := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨u,v,_,eq⟩ := all_moduli n d hd.ne'
  let rep (a : ZMod d) := (a-1).val+1
  have lift (a : ZMod d) : (rep a : ZMod d)=a := by simp [rep]
  refine ⟨rep u, rep v,by simp [rep],by simp [rep],?_,?_,?_⟩
  · exact ZMod.val_lt _
  · exact ZMod.val_lt _
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast at eq ⊢
    rwa [lift,lift]

theorem height_iff {n : ℕ} (localSol : (feasible n (modulus n)).Nonempty) :
    height n (modulus n)^3 ≤ triangle n^2 ↔ represented n := by
  constructor
  · intro bound
    obtain ⟨x,y,hx,hy,sx,sy,cong⟩ := (csInf_mem localSol : height n (modulus n)∈feasible n (modulus n))
    have bx := (Nat.pow_le_pow_left sx 3).trans bound
    have byy := (Nat.pow_le_pow_left sy 3).trans bound
    refine ⟨x,y,hx,hy,cong.eq_of_lt_of_lt ?_ ?_⟩ <;> unfold modulus <;> omega
  · rintro ⟨x,y,hx,hy,eq⟩
    have good : max x y∈feasible n (modulus n) :=
      ⟨x,y,hx,hy,le_max_left _ _,le_max_right _ _,eq ▸ Nat.ModEq.refl _⟩
    have bound : height n (modulus n) ≤ max x y := csInf_le' good
    apply (Nat.pow_le_pow_left bound 3).trans
    rw [← eq]
    rcases le_total x y with e|e
    · rw [max_eq_right e];omega
    · rw [max_eq_left e];omega


/-- The first summand can even be prime, larger than an arbitrarily large coprime second summand. -/
theorem prime_witnesses (n d B : ℕ) (hd : 0<d) : ∃ p y : ℕ, B<y ∧ y<p ∧
    p.Prime ∧ p.Coprime y ∧ p^3+y^3 ≡ triangle n^2 [MOD d] := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨u,v,hu,eq⟩ := all_moduli n d hd.ne'
  let y := (v-1).val+1+d*(B+1)
  have hy : B<y := by
    have h := Nat.mul_le_mul_right (B+1) hd
    dsimp [y];simp only [Nat.one_mul] at h;omega
  have vy : (y:ZMod d)=v := by simp [y]
  obtain ⟨p,hp,pr,up⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu y
  refine ⟨p,y,hy,hp,pr,pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hp),?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast at eq ⊢
  rwa [up,vy]

/-- Index one is locally soluble for every modulus but fails over positive integers. -/
theorem one_fails : ¬ represented 1 := by
  rintro ⟨x,y,hx,hy,eq⟩
  have x0 : 0 < x^3 := pow_pos hx 3
  have y0 : 0 < y^3 := pow_pos hy 3
  have val : triangle 1=1 := rfl
  rw [val,one_pow] at eq
  omega

theorem published_example : represented (524^3) := by
  refine ⟨32201140654,41934379346,by decide,by decide,?_⟩
  have v : triangle (524^3)=10350414191426400 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [twice_triangle]
    norm_num1
  rw [v];norm_num1

end OMA.CubePairs

namespace OMA.R_mo_368446_R1
open OMA.CubePairs

/-- Every partial cube sum has modular witnesses at every modulus, with positive representatives. -/
def H1 : Prop := ∀ n d : ℕ, 0<d → d∈feasible n d

/-- At unbounded indices the least modular witness already has globally admissible height. -/
def H2 : Prop := ∀ B : ℕ, ∃ n>B, height n (modulus n)^3 ≤ triangle n^2

theorem first_hypothesis : H1 := local_positive

theorem necessary (valid : type_of% @OMA.S_mo_368446.main) : H2 := by
  intro B
  obtain ⟨n,rep,lt⟩ := valid.exists_gt B
  obtain ⟨x,y,hx,hy,eq⟩ := rep
  have actual : represented n := ⟨x,y,hx,hy,by rw [← cube_sum,eq]⟩
  exact ⟨n,lt,(height_iff ⟨_,local_positive n _ (by simp [modulus])⟩).mpr actual⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_368446.main := by
  intro localSol often
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n,lt,bound⟩ := often B
  obtain ⟨x,y,hx,hy,eq⟩ := (height_iff ⟨_,localSol n _ (by simp [modulus])⟩).mp bound
  exact ⟨n,⟨x,y,hx,hy,(cube_sum n).trans eq.symm⟩,lt⟩

end OMA.R_mo_368446_R1
