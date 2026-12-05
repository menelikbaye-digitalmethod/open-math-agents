import OMAStatements.S_oeis_a302987

namespace OMA.R_oeis_a302987_R1

open OMA.S_oeis_a302987

private def half (p : ℕ) : ℕ := (p+3)/2

private theorem cast_divides {q m : ℕ} (d : q ∣ m) : (m : ZMod q) = 0 :=
  (ZMod.natCast_eq_zero_iff m q).mpr d

private theorem three_pow_add_three {p q : ℕ} (d : q ∣ 3^p+3) :
    (3 : ZMod q)^p+3=0 := by
  have h := cast_divides d
  push_cast at h
  exact h

private theorem base_odd_data {p : ℕ} (hp : p.Prime) (big : 7 < p)
    (hit : p+3 ∣ 3^p+3) :
    p%4=3 ∧ p+3=2*half p ∧ Odd (half p) ∧ ¬3 ∣ half p := by
  have odd := hp.odd_of_ne_two (by omega)
  have mod2 := Nat.odd_iff.mp odd
  have small : ¬4 ∣ p+3 := by
    intro four
    have z := three_pow_add_three (dvd_trans four hit)
    obtain ⟨k,e⟩ := odd
    have exp : p=2*k+1 := by omega
    have t : (3 : ZMod 4)^p = 3 := by
      rw [exp,pow_add,pow_mul,show (3 : ZMod 4)^2=1 by decide,one_pow,one_mul,pow_one]
    rw [t] at z
    exact (by decide : (3 : ZMod 4)+3≠0) z
  have mod4 : p%4=3 := by omega
  have hhalf : p+3=2*half p := by dsimp [half]; omega
  have oddHalf : Odd (half p) := by rw [Nat.odd_iff]; dsimp [half]; omega
  have no3 : ¬3 ∣ half p := by
    intro d
    have p3 : 3 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 3 p3 with h | h <;> omega
  exact ⟨mod4,hhalf,oddHalf,no3⟩

private theorem neg_one_at_factor {p q : ℕ} (pgt : 7 < p) (qgt : 3<q) (qp : q.Prime)
    (d : q ∣ 3^p+3) : (3 : ZMod q)^(p-1) = -1 := by
  let _ : Fact q.Prime := ⟨qp⟩
  have nz : (3 : ZMod q) ≠ 0 := by
    intro zz
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<3) qgt) ((ZMod.natCast_eq_zero_iff 3 q).mp zz)
  apply mul_right_cancel₀ nz
  rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p),neg_one_mul]
  exact add_eq_zero_iff_eq_neg.mp (three_pow_add_three d)

private theorem three_flt {q : ℕ} (pp : q.Prime) (gt : 3 < q) :
    (3 : ZMod q)^(q-1) = 1 := by
  let _ : Fact q.Prime := ⟨pp⟩
  have nz : (3 : ZMod q) ≠ 0 := fun zz =>
    (Nat.not_dvd_of_pos_of_lt (by decide : 0<3) gt) ((ZMod.natCast_eq_zero_iff 3 q).mp zz)
  apply mul_right_cancel₀ nz
  rw [← pow_succ,one_mul,Nat.sub_add_cancel (by omega : 1 ≤ q),ZMod.pow_card]

private theorem residue_at_factor {p q : ℕ} (pgt : 7 < p) (pmod : p%4=3)
    (qgt : 3 < q) (qp : q.Prime) (pass : (3 : ZMod q)^(p-1) = -1) :
    q%4=1 := by
  let _ : Fact q.Prime := ⟨qp⟩
  let x : ZMod q := (3 : ZMod q)^((p-1)/2)
  have e : ((p-1)/2)*2=p-1 := by omega
  have sq : x^2 = -1 := by dsimp [x]; rw [← pow_mul,e,pass]
  have fourth : x^4=1 := by rw [show (4 : ℕ) = 2*2 by decide,pow_mul,sq,neg_sq,one_pow]
  have no2 : ¬orderOf x ∣ 2 := by
    intro h
    have yes := (orderOf_dvd_iff_pow_eq_one.mp h : x^2=1)
    have eq : (-1 : ZMod q)=1 := sq.symm.trans yes
    have zz : (2 : ZMod q)=0 := by linear_combination -eq
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<q))
      ((ZMod.natCast_eq_zero_iff 2 q).mp zz)
  have ord : orderOf x=4 := by
    obtain ⟨a,ha,r⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two (m := 2)).mp (orderOf_dvd_of_pow_eq_one fourth)
    interval_cases a
    · exfalso
      exact no2 (by simp [r])
    · exfalso
      exact no2 (by simpa [r])
    · simpa using r
  have fe : x^(q-1)=1 := by
    dsimp [x]
    rw [← pow_mul,mul_comm,pow_mul,three_flt qp qgt,one_pow]
  have d := orderOf_dvd_of_pow_eq_one fe
  rw [ord] at d
  omega

private theorem candidate_local {p q : ℕ} (hp : p.Prime) (gt : 7 < p)
    (pass : p+3 ∣ 3^p+3) (qp : q.Prime) (qd : q ∣ half p) :
    3 < q ∧ q%4=1 ∧ (3 : ZMod q)^(p-1) = -1 := by
  obtain ⟨pmod,hhalf,oddHalf,no3⟩ := base_odd_data hp gt pass
  have qgt : 3<q := by
    have two : q≠2 := fun e => oddHalf.not_two_dvd_nat (e ▸ qd)
    have three : q≠3 := fun e => no3 (e ▸ qd)
    have := qp.two_le
    omega
  have qbig : q ∣ p+3 := by rw [hhalf]; exact dvd_mul_of_dvd_right qd _
  have localpass := neg_one_at_factor gt qgt qp (qbig.trans pass)
  exact ⟨qgt,residue_at_factor gt pmod qgt qp localpass,localpass⟩

private theorem p_mod_eight {p : ℕ} (hp : p.Prime) (gt : 7 < p)
    (pass : p+3 ∣ 3^p+3) : p%8=7 := by
  obtain ⟨_,hhalf,_,_⟩ := base_odd_data hp gt pass
  have nz : half p ≠ 0 := by omega
  have castOne : (half p : ZMod 4) = 1 := by
    rw [← Nat.prod_primeFactorsList nz,Nat.cast_list_prod]
    apply List.prod_eq_one
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    have qr := (candidate_local hp gt pass
      (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)).2.1
    exact (ZMod.natCast_eq_natCast_iff' q 1 4).mpr qr
  have hmod := (ZMod.natCast_eq_natCast_iff' (half p) 1 4).mp castOne
  omega

private theorem five_power_mod_ten (e : ℕ) : 5^(e+1)%10=5 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [show e.succ+1=e+1+1 by omega,pow_succ,Nat.mul_mod,ih]

private theorem no_prime_power {p : ℕ} (hp : p.Prime) (gt : 7 < p)
    (pass : p+3 ∣ 3^p+3) : ¬IsPrimePow (half p) := by
  intro primePower
  obtain ⟨q,e,qp,ep,power⟩ := (isPrimePow_nat_iff (half p)).mp primePower
  obtain ⟨_,hhalf,_,_⟩ := base_odd_data hp gt pass
  have qd : q ∣ half p := by rw [← power]; exact dvd_pow_self q ep.ne'
  obtain ⟨qgt,_,cond⟩ := candidate_local hp gt pass qp qd
  let _ : Fact q.Prime := ⟨qp⟩
  have d : q-1 ∣ half p-1 := by rw [← power]; exact Nat.sub_one_dvd_pow_sub_one q e
  have pd : q-1 ∣ p+1 := by
    rw [show p+1 = 2*(half p-1) by omega]
    exact dvd_mul_of_dvd_right d _
  have one : (3 : ZMod q)^(p+1)=1 := by
    obtain ⟨r,he⟩ := pd
    rw [he,pow_mul,three_flt qp qgt,one_pow]
  have negNine : (3 : ZMod q)^(p+1) = -9 := by
    rw [show p+1=p-1+2 by omega,pow_add,cond]
    ring
  have ten : (10 : ZMod q)=0 := by linear_combination negNine-one
  have q10 := (ZMod.natCast_eq_zero_iff 10 q).mp ten
  have q5 : q = 5 := by
    rcases qp.dvd_mul.mp (show q ∣ 2*5 from q10) with two | five
    · have := Nat.le_of_dvd (by decide : 0<2) two
      omega
    · exact ((Nat.prime_five.eq_one_or_self_of_dvd q five).resolve_left qp.ne_one)
  have e2 : 2 ≤ e := by
    by_contra! small
    have e1 : e=1 := by omega
    rw [q5,e1,pow_one] at power
    omega
  have h25 : 25 ∣ half p := by
    rw [← power,q5,show (25 : ℕ)=5^2 by decide]
    exact pow_dvd_pow 5 e2
  have co : 25 ∣ p+3 := by rw [hhalf]; exact dvd_mul_of_dvd_right h25 _
  have z := three_pow_add_three (co.trans pass)
  have h10 : half p%10=5 := by
    rw [← power,q5,← Nat.sub_add_cancel (by omega : 1 ≤ e)]
    exact five_power_mod_ten _
  have p20 : p%20=7 := by omega
  have eq : (3 : ZMod 25)^p = (3 : ZMod 25)^7 := by
    rw [← Nat.mod_add_div p 20,p20,pow_add,pow_mul,show (3 : ZMod 25)^20=1 by decide,one_pow,mul_one]
  rw [eq] at z
  exact (by decide : (3 : ZMod 25)^7+3≠0) z

private def Necessary (p : ℕ) : Prop :=
  p.Prime ∧ 7 < p ∧ p%8=7 ∧ 2 ≤ (half p).primeFactors.card ∧
    ∀ q ∈ (half p).primeFactors, q%4=1 ∧ (3 : ZMod q)^(p-1)= -1

/-! Beyond the small primes, every candidate is seven modulo eight. Its half
modulus has at least two distinct prime factors, all one modulo four. The
residual finiteness problems concern squarefree and repeated factors. -/

def H1 : Prop := {p : ℕ | Necessary p ∧ Squarefree (half p)}.Finite

def H2 : Prop := {p : ℕ | Necessary p ∧ ¬Squarefree (half p) ∧ p+3 ∣ 3^p+3}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a302987.main := by
  intro h1 h2
  refine ((Set.finite_Iic 7).union (h1.union h2)).subset ?_
  intro p mem
  obtain ⟨hp,pass⟩ := mem
  by_cases small : p ≤ 7
  · exact Or.inl small
  · have gt : 7<p := by omega
    have two : 2 ≤ half p := by dsimp [half]; omega
    have many := (Finset.one_lt_card_iff_nontrivial.mpr
      ((Nat.not_isPrimePow_iff_nontrivial_of_two_le two).mp (no_prime_power hp gt pass)))
    have facts : Necessary p := ⟨hp,gt,p_mod_eight hp gt pass,many,fun q hq => by
      obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
      exact (candidate_local hp gt pass qp qd).2⟩
    by_cases sqf : Squarefree (half p)
    · exact Or.inr (Or.inl ⟨facts,sqf⟩)
    · exact Or.inr (Or.inr ⟨facts,sqf,pass⟩)

end OMA.R_oeis_a302987_R1
