import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2

/-!
The factor 113 in #50855 is accompanied by the repeated prime 1501720415371049.
Their incoming multiplicities from 354689 are exact, and the binary term
supplies neither. This gives two ways for the required squares to be present.
The product argument uses the unitary divisor identity from the first reduction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H2_R1

/-- At least one of the two primes has another odd source. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    n.factorization 354689 % 8 = 4 → 113 ∈ S →
    1501720415371049∈S →
    (∃ r∈n.primeFactors, r≠2 ∧ r≠354689 ∧
      ((r≠113 ∧ 113∣1+r^n.factorization r) ∨
       (r≠1501720415371049 ∧ 1501720415371049∣1+r^n.factorization r))) →
    padicValNat 2 n ≤ A

/-- Both multiplicities come entirely from the 354689 component. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    n.factorization 354689 % 8 = 4 → 113 ∈ S →
    1501720415371049∈S →
    n.factorization 113=1+padicValNat 113 (n.factorization 354689) →
    n.factorization 1501720415371049=1+padicValNat 1501720415371049 (n.factorization 354689) →
    678777627747714148 ∣ n.factorization 354689 → padicValNat 2 n ≤ A

theorem modular_chain (m g e v : ℕ)
    (chk : ((List.range (e.log2+1)).reverse.foldl (fun st i : _ =>
      if e.testBit i then (2*st.1+1,(st.2*st.2*g)%m) else (2*st.1,(st.2*st.2)%m))
        (0,1) : ℕ × ℕ) = (e,v)) : (g:ZMod m)^e=(v:ℕ) := by
  let step (st : ℕ × ℕ) (i : ℕ) :=
    if e.testBit i then (2*st.1+1,(st.2*st.2*g)%m) else (2*st.1,(st.2*st.2)%m)
  have fold (is : List ℕ) (a b : ℕ) (h : (g:ZMod m)^a=(b:ℕ)) :
      (g:ZMod m)^(is.foldl step (a,b)).1=((is.foldl step (a,b)).2:ℕ) := by
    induction is generalizing a b with
    | nil => exact h
    | cons i is ih =>
      simp only [List.foldl_cons,step]
      split
      · apply ih
        simp only [two_mul,pow_succ,pow_add,h,ZMod.natCast_mod,Nat.cast_mul]
      · apply ih
        simp only [two_mul,pow_add,h,ZMod.natCast_mod,Nat.cast_mul]
  have result := fold (List.range (e.log2+1)).reverse 0 1 (by simp)
  change (List.range (e.log2+1)).reverse.foldl step (0,1) = (e,v) at chk
  rw [chk] at result
  exact result

theorem big_prime : Nat.Prime 1501720415371049 := by
  apply lucas_primality 1501720415371049 (3:ZMod 1501720415371049)
  · exact modular_chain _ 3 _ 1 (by decide +kernel)
  · intro q prime hd
    have fact : 1501720415371049-1=2^3*47*79*587*3209*26839 := by decide
    rw [fact] at hd
    simp only [Nat.Prime.dvd_mul prime] at hd
    rcases hd with (((((small | a) | b) | c) | d) | e)
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow small)
      exact ne_of_eq_of_ne (modular_chain _ 3 _ 1501720415371048 (by decide +kernel)) (by decide)
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp a
      exact ne_of_eq_of_ne (modular_chain _ 3 _ 1047957606422577 (by decide +kernel)) (by decide)
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp b
      exact ne_of_eq_of_ne (modular_chain _ 3 _ 524540455112279 (by decide +kernel)) (by decide)
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp c
      exact ne_of_eq_of_ne (modular_chain _ 3 _ 1124162805664715 (by decide +kernel)) (by decide)
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp d
      exact ne_of_eq_of_ne (modular_chain _ 3 _ 358714021572563 (by decide +kernel)) (by decide)
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq prime (by norm_num)).mp e
      exact ne_of_eq_of_ne (modular_chain _ 3 _ 843591429823107 (by decide +kernel)) (by decide)


private theorem binary_miss {q a k : ℕ} (gt : 2<q) (odd : Odd k)
    (ord : (2:ZMod q)^(4*k)=1) (ha : 4∣a) : ¬q∣2^a+1 := by
  obtain ⟨m,rfl⟩ := ha
  intro hd
  have h := (ZMod.natCast_eq_zero_iff (2^(4*m)+1) q).mpr hd
  push_cast at h
  have neg : (2:ZMod q)^(4*m) = -1 := by linear_combination h
  have ret : ((2:ZMod q)^(4*m))^k=1 := by
    rw [←pow_mul,mul_right_comm,pow_mul,ord,one_pow]
  rw [neg,odd.neg_one_pow] at ret
  have bad : (2:ZMod q)=0 := by linear_combination -ret
  exact (Nat.not_dvd_of_pos_of_lt (by decide) gt) ((ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast bad))

theorem neither_binary {a : ℕ} (ha : 4∣a) :
    ¬113∣2^a+1 ∧ ¬1501720415371049∣2^a+1 := by
  constructor
  · apply binary_miss (k:=7) (by decide) (by decide) _ ha
    exact modular_chain _ 2 _ 1 (by decide +kernel)
  · apply binary_miss (k:=187715051921381) (by decide) (by decide) _ ha
    exact modular_chain _ 2 _ 1 (by decide +kernel)

private theorem core_val {q e : ℕ} (pr : q.Prime) (odd : Odd q) (nd : ¬ q∣4)
    (dv : q ∣ 354689^4+1) (only1 : ¬q^2∣354689^4+1) (he : e%8=4) :
    padicValNat q (354689^e+1) = 1+padicValNat q e := by
  have : Fact q.Prime := ⟨pr⟩
  have hpos : 354689^4+1≠0 := by positivity
  have p1 : 1 ≤ padicValNat q (354689^4+1) := (padicValNat_dvd_iff_le hpos).mp (by simpa using dv)
  have p2 : ¬2 ≤ padicValNat q (354689^4+1) := fun h => only1 ((padicValNat_dvd_iff_le hpos).mpr h)
  have val : padicValNat q (354689^4+1)=1 := by omega
  have no : ¬q ∣ 354689^4 := by
    intro h
    have one : q∣1 := (Nat.dvd_add_iff_right h).mpr dv
    exact (Nat.not_dvd_of_pos_of_lt (by decide) pr.one_lt) one
  have m : 4*(e/4)=e := by omega
  have oddm : Odd (e/4) := ⟨e/8,by omega⟩
  have eq := padicValNat.pow_add_pow (p:=q) (x:=354689^4) (y:=1) odd dv no oddm
  simp only [one_pow,←pow_mul,m,val] at eq
  have vm := padicValNat.mul (p:=q) (by decide : 4≠0) (show e/4≠0 by omega)
  rw [m,padicValNat.eq_zero_of_not_dvd nd,zero_add] at vm
  exact eq.trans (by rw [vm])

theorem both_core_vals {e : ℕ} (he : e%8=4) :
    padicValNat 113 (354689^e+1)=1+padicValNat 113 e ∧
    padicValNat 1501720415371049 (354689^e+1)=1+padicValNat 1501720415371049 e :=
  ⟨core_val (by decide) (by decide) (by decide) (by decide) (by decide) he,
   core_val big_prime (by decide) (by decide) (by decide) (by decide) he⟩



open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src)

private theorem thick {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n)
    (simple : ∀ r∈n.primeFactors, r≠2 → n.factorization r=1 → r%3=1)
    (pf : 354689∈n.primeFactors) (pr : q.Prime) (large : 2<q) (q3 : q%3=2)
    (dvd : q∣1+354689^n.factorization 354689) : q∈S := by
  have q2 : q≠2 := by omega
  have dd := ((Nat.coprime_primes pr Nat.prime_two).mpr q2).dvd_of_dvd_mul_left
    (dvd_two_mul_of_src hn pf dvd)
  have qp := Nat.mem_primeFactors.mpr ⟨pr,dd,hn.2.ne'⟩
  have ne : n.factorization q≠1 := fun h => by have := simple q qp q2 h; omega
  have pos := pr.factorization_pos_of_dvd hn.2.ne' dd
  exact (hS q).mpr ⟨pr,q2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩

private theorem outside_or_eq {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pf : 354689∈n.primeFactors) (pr : q.Prime) (large : 2<q)
    (no2 : ¬q∣2^(padicValNat 2 n)+1)
    (val : padicValNat q (354689^n.factorization 354689+1) = 1+padicValNat q (n.factorization 354689)) :
    (∃ r∈n.primeFactors,
  r≠2 ∧ r≠354689 ∧ r≠q ∧ q∣1+r^n.factorization r) ∨ n.factorization q = 1+padicValNat q (n.factorization 354689) := by
  classical
  by_cases out : (∃ r∈n.primeFactors,
  r≠2 ∧ r≠354689 ∧ r≠q ∧ q∣1+r^n.factorization r)
  · exact Or.inl out
  right
  let f := fun t : ℕ => (1+t^n.factorization t).factorization q
  have sum : (∑ t∈n.primeFactors,f t)=n.factorization q := by
    calc
      _ = (∏ t∈n.primeFactors,(1+t^n.factorization t)).factorization q :=
        (Nat.factorization_prod_apply (fun _ _ => by positivity)).symm
      _ = (2*n).factorization q := by rw [prod_eq_two_mul hn]
      _ = n.factorization q := by
        rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) large),zero_add]
  have vanish (r : ℕ) (hr : r∈n.primeFactors) (nr : r≠354689) : f r=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    by_cases r2 : r=2
    · subst r
      exact no2 (by simpa [Nat.factorization_def n Nat.prime_two,add_comm] using hd)
    by_cases eq : r=q
    · subst r
      have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.mem_primeFactors.mp hr).2.1
      have div : q∣q^n.factorization q := dvd_pow_self q (by omega)
      have one : q∣1 := (Nat.dvd_add_iff_left div).mpr hd
      exact (Nat.not_dvd_of_pos_of_lt (by decide) pr.one_lt) one
    exact out ⟨r,hr,r2,nr,eq,hd⟩
  have tally : (∑ t∈n.primeFactors,f t)=f 354689 := sum_eq_single_of_mem _ pf vanish
  rw [←sum,tally]
  simpa only [f,Nat.factorization_def _ pr,Nat.add_comm 1 (354689^_)] using val

theorem two_thick_constraints {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n)
    (simple : ∀ r∈n.primeFactors, r≠2 → n.factorization r=1 → r%3=1)
    (sq : 354689^2∣n) (binary : padicValNat 2 n % 8=4) (he : n.factorization 354689 % 8=4) :
    113∈S ∧ 1501720415371049∈S ∧
      ((∃ r∈n.primeFactors,
  r≠2 ∧ r≠354689 ∧ r≠113 ∧ 113∣1+r^n.factorization r) ∨ n.factorization 113=1+padicValNat 113 (n.factorization 354689)) ∧
      ((∃ r∈n.primeFactors,
  r≠2 ∧ r≠354689 ∧ r≠1501720415371049 ∧ 1501720415371049∣1+r^n.factorization r) ∨ n.factorization 1501720415371049=1+padicValNat 1501720415371049 (n.factorization 354689)) := by
  let p := n.factorization 354689
  have pf : 354689∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,
    (by decide : 354689∣354689^2).trans sq,hn.2.ne'⟩
  have dvd : 354689^4+1∣354689^p+1 := by
    simpa only [Nat.add_comm 1 _] using
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z:=354689) (e0:=4) (e:=p) he)
  obtain ⟨miss1,miss2⟩ := neither_binary (show 4∣padicValNat 2 n by omega)
  obtain ⟨v1,v2⟩ := both_core_vals he
  exact ⟨thick hn hS simple pf (by norm_num) (by decide) (by decide)
    (by simpa [Nat.add_comm] using (by decide : 113∣354689^4+1).trans dvd),
    thick hn hS simple pf big_prime (by decide) (by decide)
    (by simpa [Nat.add_comm] using (by decide : 1501720415371049∣354689^4+1).trans dvd),
    outside_or_eq hn pf (by norm_num) (by decide) miss1 v1,
    outside_or_eq hn pf big_prime (by decide) miss2 v2⟩

theorem outside_or_product {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n)
    (simple : ∀ r∈n.primeFactors, r≠2 → n.factorization r=1 → r%3=1)
    (sq : 354689^2∣n) (binary : padicValNat 2 n % 8=4) (he : n.factorization 354689 % 8=4) :
    (∃ r∈n.primeFactors,
  r≠2 ∧ r≠354689 ∧ r≠113 ∧ 113∣1+r^n.factorization r) ∨ (∃ r∈n.primeFactors,
  r≠2 ∧ r≠354689 ∧ r≠1501720415371049 ∧ 1501720415371049∣1+r^n.factorization r) ∨
      169694406936928537 ∣ n.factorization 354689 := by
  obtain ⟨m₁,m₂,out₁,out₂⟩ := two_thick_constraints hn hS simple sq binary he
  rcases out₁ with o | v₁
  · exact Or.inl o
  rcases out₂ with o | v₂
  · exact Or.inr (Or.inl o)
  right
  right
  have divides {q : ℕ} (pm : q∈S) (e : n.factorization q=1+padicValNat q (n.factorization 354689)) :
      q∣n.factorization 354689 := by
    obtain ⟨prime,_,square⟩ := (hS q).mp pm
    have : Fact q.Prime := ⟨prime⟩
    have two := (prime.pow_dvd_iff_le_factorization hn.2.ne').mp square
    have n0 : n.factorization 354689≠0 := by omega
    have hd := (padicValNat_dvd_iff_le (p:=q) n0).mpr (show 1 ≤ padicValNat q (n.factorization 354689) by omega)
    simpa using hd
  exact (show Nat.Coprime 113 1501720415371049 by decide).mul_dvd_of_dvd_of_dvd (divides m₁ v₁) (divides m₂ v₂)



private theorem four_exponent {e : ℕ} (he : e%8=4) : 4∣e := by omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn S hS hcard hfail h3 heven hmin simple hpar seed cardpar sources binary h17 d17 sq count stage he m113
  obtain ⟨_,mQ,o₁,o₂⟩ := two_thick_constraints hn hS simple sq binary he
  have someSource (existsSource : (∃ r∈n.primeFactors, r≠2 ∧ r≠354689 ∧
      ((r≠113 ∧ 113∣1+r^n.factorization r) ∨
       (r≠1501720415371049 ∧ 1501720415371049∣1+r^n.factorization r)))) : padicValNat 2 n ≤ max A B :=
    (hA n hn S hS hcard hfail h3 heven hmin simple hpar seed cardpar sources binary h17 d17 sq count stage he m113 mQ existsSource).trans (le_max_left A B)
  by_cases external : (∃ r∈n.primeFactors, r≠2 ∧ r≠354689 ∧
      ((r≠113 ∧ 113∣1+r^n.factorization r) ∨
       (r≠1501720415371049 ∧ 1501720415371049∣1+r^n.factorization r)))
  · exact someSource external
  have no₁ : ¬(∃ r∈n.primeFactors, r≠2 ∧ r≠354689 ∧ r≠113 ∧ 113∣1+r^n.factorization r) :=
    fun ⟨r,h,hr,hp,hq,hd⟩ => external ⟨r,h,hr,hp,Or.inl ⟨hq,hd⟩⟩
  have no₂ : ¬(∃ r∈n.primeFactors, r≠2 ∧ r≠354689 ∧ r≠1501720415371049 ∧ 1501720415371049∣1+r^n.factorization r) :=
    fun ⟨r,h,hr,hp,hq,hd⟩ => external ⟨r,h,hr,hp,Or.inr ⟨hq,hd⟩⟩
  have both := ((outside_or_product hn hS simple sq binary he).resolve_left no₁).resolve_left no₂
  have four := four_exponent he
  have all := (show Nat.Coprime 4 169694406936928537 by decide).mul_dvd_of_dvd_of_dvd four both
  exact (hB n hn S hS hcard hfail h3 heven hmin simple hpar seed cardpar sources binary h17 d17 sq count stage he m113 mQ (o₁.resolve_left no₁) (o₂.resolve_left no₂) all).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H2_R1
