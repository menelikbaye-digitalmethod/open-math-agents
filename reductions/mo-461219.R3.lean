import OMAStatements.S_mo_461219

namespace OMA.R_mo_461219_R3

open Finset

def H1 : Prop := ∀ cofactor prime base rest : ℕ,
  0 < cofactor → prime.Prime → (∀ factor : ℕ, factor.Prime → factor ∣ cofactor → factor ≤ prime) →
  prime ≤ cofactor → base.Prime → 0 < rest → ¬ base ∣ rest → prime ∣ base+1 →
  ((rest*base+1 = 2*(cofactor*prime) ∧ rest ≡ 1 [MOD prime]) ∨
   (rest*base = 2*(cofactor*prime)+1 ∧ prime ∣ rest+1)) →
  (cofactor*prime*Nat.totient (2*(cofactor*prime)) ∣
    (∑ d ∈ (2*(cofactor*prime)-1).divisors, d)*(∑ d ∈ (2*(cofactor*prime)+1).divisors, d)) →
  (2*(cofactor*prime)-1).Prime

def H2 : Prop := ∀ cofactor prime base exponent rest : ℕ,
  0 < cofactor → prime.Prime → (∀ factor : ℕ, factor.Prime → factor ∣ cofactor → factor ≤ prime) →
  prime ≤ cofactor → base.Prime → 2 ≤ exponent → 0 < rest → ¬ base ∣ rest →
  prime ∣ ∑ index ∈ range (exponent+1), base^index →
  ((rest*base^exponent+1 = 2*(cofactor*prime) ∧ prime ∣ rest+base) ∨
   (rest*base^exponent = 2*(cofactor*prime)+1 ∧ rest ≡ base [MOD prime])) →
  (cofactor*prime*Nat.totient (2*(cofactor*prime)) ∣
    (∑ d ∈ (2*(cofactor*prime)-1).divisors, d)*(∑ d ∈ (2*(cofactor*prime)+1).divisors, d)) →
  (2*(cofactor*prime)-1).Prime

def H3 : Prop := ∀ cofactor prime base exponent : ℕ,
  0 < cofactor → cofactor < prime → prime.Prime → base.Prime → 3 ≤ base → 2 ≤ exponent → (exponent+1).Prime →
  prime = ∑ index ∈ range (exponent+1), base^index →
  (2*cofactor+(base-1) = 2*base^exponent ∨ 2*cofactor = 2*base^exponent+(base-1)) →
  (cofactor*prime*Nat.totient (2*(cofactor*prime)) ∣
    (∑ d ∈ (2*(cofactor*prime)-1).divisors, d)*(∑ d ∈ (2*(cofactor*prime)+1).divisors, d)) →
  (2*(cofactor*prime)-1).Prime

theorem select_block {value prime : ℕ} (positive : 0 < value) (primality : prime.Prime)
    (divides : prime ∣ ∑ d ∈ value.divisors, d) :
    ∃ base exponent rest : ℕ, base.Prime ∧ 0 < exponent ∧ 0 < rest ∧ ¬ base ∣ rest ∧
      rest*base^exponent = value ∧ prime ∣ ∑ index ∈ range (exponent+1), base^index := by
  rw [Nat.sum_divisors positive.ne'] at divides
  obtain ⟨base,inside,block⟩ := primality.prime.exists_mem_finset_dvd divides
  have bp := Nat.prime_of_mem_primeFactors inside
  have exactValue := Nat.ordProj_mul_ordCompl_eq_self value base
  change base^value.factorization base * (value / base^value.factorization base) = value at exactValue
  refine ⟨base,value.factorization base,value / base^value.factorization base,bp,
    bp.factorization_pos_of_dvd positive.ne' (Nat.dvd_of_mem_primeFactors inside),?_,
    Nat.not_dvd_ordCompl bp positive.ne',by simpa [Nat.mul_comm] using exactValue,block⟩
  apply Nat.pos_of_ne_zero
  intro zero
  rw [zero,mul_zero] at exactValue
  omega

private theorem residues {cofactor prime base exponent rest : ℕ}
    (divides : prime ∣ ∑ index ∈ range (exponent+1), base^index)
    (side : rest*base^exponent+1 = 2*(cofactor*prime) ∨ rest*base^exponent = 2*(cofactor*prime)+1) :
    (rest*base^exponent+1 = 2*(cofactor*prime) ∧ prime ∣ rest+base) ∨
    (rest*base^exponent = 2*(cofactor*prime)+1 ∧ rest ≡ base [MOD prime]) := by
  have zero : (∑ index ∈ range (exponent+1), (base : ZMod prime)^index) = 0 := by
    simpa only [Nat.cast_sum,Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ prime).2 divides
  have geom := geom_sum_mul (base : ZMod prime) (exponent+1)
  rw [zero,zero_mul] at geom
  have power : (base : ZMod prime)^(exponent+1) = 1 := by linear_combination -geom
  have cancel : (rest : ZMod prime)*base^exponent*base = rest := by rw [mul_assoc,← pow_succ,power,mul_one]
  rcases side with minus | plus
  · left; refine ⟨minus,(ZMod.natCast_eq_zero_iff _ prime).mp ?_⟩
    have sign : (rest : ZMod prime)*base^exponent+1 = 0 := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,ZMod.natCast_self,mul_zero] using congrArg (fun value : ℕ => (value : ZMod prime)) minus
    rw [Nat.cast_add]
    calc
      _ = (rest : ZMod prime)*base^exponent*base+base := by rw [cancel]
      _ = ((rest : ZMod prime)*base^exponent+1)*base := by ring
      _ = 0 := by rw [sign,zero_mul]
  · right; refine ⟨plus,(ZMod.natCast_eq_natCast_iff _ _ prime).mp ?_⟩
    have sign : (rest : ZMod prime)*base^exponent = 1 := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,ZMod.natCast_self,mul_zero,zero_add] using congrArg (fun value : ℕ => (value : ZMod prime)) plus
    calc (rest : ZMod prime) = (rest : ZMod prime)*base^exponent*base := cancel.symm
         _ = base := by rw [sign,one_mul]

private theorem split_neighbors {number : ℕ} (positive : 1 < number) :
    (∑ d ∈ (4*number^2-1).divisors, d) = (∑ d ∈ (2*number-1).divisors, d)*(∑ d ∈ (2*number+1).divisors, d) := by
  have lower : 1 ≤ 2*number := by omega
  have upper : 1 ≤ 4*number^2 := by nlinarith [show 0 < number^2 by positivity]
  have square : 4*number^2-1 = (2*number-1)*(2*number+1) := by
    zify [lower,upper]; ring
  have twin : (2*number-1).Coprime (2*number+1) := by
    apply Nat.coprime_of_dvd
    intro divisor primality left right
    have diff := Nat.dvd_sub right left
    rw [show 2*number+1-(2*number-1)=2 by omega] at diff
    have eq := (Nat.prime_dvd_prime_iff_eq primality Nat.prime_two).mp diff
    subst divisor; omega
  rw [square,twin.sum_divisors_mul]

private theorem totient_scale {number : ℕ} (positive : 0 < number) :
    Nat.totient (2*number^2) = number*Nat.totient (2*number) := by
  have support : ((2*number)*number).primeFactors = (2*number).primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) positive.ne']
    exact Finset.union_eq_left.mpr (Nat.primeFactors_mono (dvd_mul_left number 2) (by positivity))
  have congr := Nat.totient_mul_prod_primeFactors ((2*number)*number)
  have base := Nat.totient_mul_prod_primeFactors (2*number)
  rw [support] at congr
  rw [show 2*number^2 = (2*number)*number by ring]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < ∏ p ∈ (2*number).primeFactors, p from Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  rw [congr]
  conv_rhs => rw [mul_assoc,base]
  ring

private theorem simple_residues {cofactor prime base rest : ℕ} (next : prime ∣ base+1)
    (side : (rest*base+1 = 2*(cofactor*prime) ∧ prime ∣ rest+base) ∨
      (rest*base = 2*(cofactor*prime)+1 ∧ rest ≡ base [MOD prime])) :
    (rest*base+1 = 2*(cofactor*prime) ∧ rest ≡ 1 [MOD prime]) ∨
      (rest*base = 2*(cofactor*prime)+1 ∧ prime ∣ rest+1) := by
  have zbase : (base : ZMod prime)+1 = 0 := by simpa using (ZMod.natCast_eq_zero_iff _ prime).2 next
  rcases side with ⟨left,dvd_sum⟩ | ⟨right,equal⟩
  · left; refine ⟨left,(ZMod.natCast_eq_natCast_iff rest 1 prime).mp ?_⟩
    have zrest : (rest : ZMod prime)+base = 0 := by simpa using (ZMod.natCast_eq_zero_iff _ prime).2 dvd_sum
    simp only [Nat.cast_one]; linear_combination zrest-zbase
  · right; refine ⟨right,(ZMod.natCast_eq_zero_iff _ prime).mp ?_⟩
    simpa only [Nat.cast_add,Nat.cast_one,(ZMod.natCast_eq_natCast_iff _ _ prime).mpr equal] using zbase

private theorem find_block {cofactor prime : ℕ} (positive : 1 < cofactor*prime) (primality : prime.Prime)
    (covered : prime ∣
      (∑ d ∈ (2*(cofactor*prime)-1).divisors, d)*(∑ d ∈ (2*(cofactor*prime)+1).divisors, d)) :
    ∃ base exponent rest : ℕ, base.Prime ∧ 0 < exponent ∧ 0 < rest ∧ ¬ base ∣ rest ∧
      (prime ∣ ∑ index ∈ range (exponent+1), base^index) ∧
      (rest*base^exponent+1 = 2*(cofactor*prime) ∨ rest*base^exponent = 2*(cofactor*prime)+1) := by
  rcases primality.dvd_mul.mp covered with minus | plus
  · obtain ⟨base,exponent,rest,bp,ep,rp,fresh,eq,divides⟩ := select_block (by omega : 0 < 2*(cofactor*prime)-1) primality minus
    exact ⟨base,exponent,rest,bp,ep,rp,fresh,divides,Or.inl (by omega)⟩
  · obtain ⟨base,exponent,rest,bp,ep,rp,fresh,eq,divides⟩ := select_block (by omega : 0 < 2*(cofactor*prime)+1) primality plus
    exact ⟨base,exponent,rest,bp,ep,rp,fresh,divides,Or.inr eq⟩

private theorem first_multiple {value modulus : ℕ} (vp : 0 < value) (small : value < 2*modulus)
    (divides : modulus ∣ value) : value = modulus := by
  obtain ⟨quotient,rfl⟩ := divides
  have nonzero : quotient ≠ 0 := by rintro rfl; simp at vp
  by_cases once : quotient=1
  · simp [once]
  · have := Nat.mul_le_mul_left modulus (show 2 ≤ quotient by omega); omega

private theorem triple_bound {base exponent : ℕ} (size : 3 ≤ base) :
    2*(∑ index ∈ range (exponent+1), base^index) < 3*base^exponent := by
  induction exponent with
  | zero => simp
  | succ exponent ih =>
    rw [sum_range_succ,pow_succ]
    nlinarith [Nat.mul_le_mul_left (base^exponent) size]

private theorem geometric_identity {base exponent : ℕ} (positive : 1 ≤ base) :
    (∑ index ∈ range (exponent+1), base^index)*(base-1)+1 = base*base^exponent := by
  have equation := geom_sum_mul_add (base-1) (exponent+1)
  rw [Nat.sub_add_cancel positive,pow_succ,mul_comm (base^exponent) base] at equation
  exact equation

private theorem repunit_bound_int {prime base rest power total : ℤ}
    (bp : 2 ≤ base) (below : base < prime) (outside : base < rest) (sides : 2*prime ≤ rest+base)
    (size : rest*power+2*prime ≤ 2*prime*prime+1) (geom : total*(base-1)+1 = base*power) : total < 2*prime := by
  by_contra! high
  have first := mul_le_mul_of_nonneg_right high (show 0 ≤ rest*(base-1) by apply mul_nonneg <;> omega)
  have second := mul_le_mul_of_nonneg_right sides (show 0 ≤ 2*prime*(base-1) by apply mul_nonneg <;> omega)
  have third := mul_le_mul_of_nonneg_right size (show 0 ≤ base by omega)
  have identity := congrArg (rest*·) geom
  have correction : 0 ≤ 2*prime*(base-2)*(prime-base) := by apply mul_nonneg <;> first | apply mul_nonneg <;> omega | omega
  nlinarith only [first,second,third,identity,correction,outside]

theorem unbalanced_block {cofactor prime base exponent rest : ℕ}
    (apos : 0 < cofactor) (unbalanced : cofactor < prime) (primality : prime.Prime) (bp : base.Prime)
    (ep : 0 < exponent) (rp : 0 < rest) (fresh : ¬ base ∣ rest)
    (composite : ¬ (2*(cofactor*prime)-1).Prime)
    (divides : prime ∣ ∑ index ∈ range (exponent+1), base^index)
    (side : rest*base^exponent+1 = 2*(cofactor*prime) ∨ rest*base^exponent = 2*(cofactor*prime)+1) :
    3 ≤ base ∧ 2 ≤ exponent ∧ prime = ∑ index ∈ range (exponent+1), base^index ∧
    (2*cofactor+(base-1) = 2*base^exponent ∨ 2*cofactor = 2*base^exponent+(base-1)) := by
  have not_two : prime ≠ 2 := by
    rintro rfl; have one : cofactor=1 := by omega
    exact composite (by rw [one]; decide)
  have cop := Nat.coprime_two_left.mpr (primality.odd_of_ne_two not_two)
  have wordOdd : Odd (rest*base^exponent) := Nat.odd_iff.mpr (by rcases side with minus | plus <;> omega)
  have ⟨restOdd,powOdd⟩ := Nat.odd_mul.mp wordOdd
  have baseOdd := (Nat.odd_pow_iff ep.ne').mp powOdd
  have rm := Nat.odd_iff.mp restOdd
  have qm := Nat.odd_iff.mp baseOdd
  have q3 : 3 ≤ base := by have := bp.two_le; omega
  have delta := Nat.mul_le_mul_right prime (show cofactor+1 ≤ prime by omega)
  have nearby : rest*base^exponent ≤ 2*(cofactor*prime)+1 := by rcases side with minus | plus <;> omega
  have size : rest*base^exponent+2*prime ≤ 2*prime*prime+1 := by nlinarith only [nearby,delta]
  have signs := residues divides side
  have repeated : 2 ≤ exponent := by
    by_contra tiny
    have once : exponent=1 := by omega
    subst exponent
    have next : prime ∣ base+1 := by simpa [Finset.sum_range_succ,add_comm] using divides
    have big := Nat.le_of_dvd (by omega : 0 < base+1) (cop.mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ base+1) next)
    rw [pow_one] at size
    have small : rest < prime := by
      by_contra high
      have first := Nat.mul_le_mul_right base (show prime ≤ rest by omega)
      have second := Nat.mul_le_mul_left prime big
      nlinarith only [first,second,size,primality.one_lt]
    rcases simple_residues next (by simpa only [pow_one] using signs) with ⟨near,same⟩ | ⟨_,hit⟩
    · have equal := same.eq_of_lt_of_lt small primality.one_lt
      rw [equal,one_mul] at near
      exact composite ((show 2*(cofactor*prime)-1 = base by omega) ▸ bp)
    · have := Nat.le_of_dvd (by omega : 0 < rest+1) (cop.mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ rest+1) hit)
      omega
  refine ⟨q3,repeated,?_⟩
  have square := Nat.pow_le_pow_right bp.pos repeated
  have whole : base^2 ≤ rest*base^exponent := square.trans (Nat.le_mul_of_pos_left _ rp)
  have qsmall : base < 2*prime := by
    by_contra high
    have := Nat.mul_self_le_mul_self (show 2*prime ≤ base by omega)
    nlinarith only [this,whole,size,primality.two_le,sq_nonneg (prime : ℤ)]
  have doubledSigns : (rest*base^exponent+1 = 2*(cofactor*prime) ∧ 2*prime ∣ rest+base) ∨
      (rest*base^exponent = 2*(cofactor*prime)+1 ∧ rest ≡ base [MOD 2*prime]) := by
    rcases signs with ⟨minus,same⟩ | ⟨plus,same⟩
    · exact Or.inl ⟨minus,cop.mul_dvd_of_dvd_of_dvd (by omega) same⟩
    · exact Or.inr ⟨plus,(Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨show rest%2=base%2 by omega,same⟩⟩
  have minsum : 2*prime ≤ rest+base := by
    rcases doubledSigns with ⟨_,mult⟩ | ⟨_,same⟩
    · exact Nat.le_of_dvd (by omega) mult
    · by_contra low
      have equal := same.eq_of_lt_of_lt (by omega) qsmall
      exact fresh (equal.symm ▸ dvd_refl base)
  have below : base < prime := by
    by_contra high
    have pp := Nat.mul_self_le_mul_self (show prime ≤ base by omega)
    by_cases many : 2 ≤ rest
    · have bigger := Nat.mul_le_mul many square
      nlinarith only [pp,bigger,size,primality.two_le]
    · have one : rest=1 := by omega
      rw [one,one_mul] at size
      rw [one] at minsum
      have bigger := Nat.mul_self_le_mul_self minsum
      nlinarith only [bigger,size,square,qsmall,primality.two_le,Nat.mul_le_mul_left prime primality.two_le]
  have outside : base < rest := by omega
  let total := ∑ index ∈ range (exponent+1), base^index
  have geom : total*(base-1)+1 = base*base^exponent := geometric_identity (by omega)
  have totpos : 0 < total := geom_sum_pos (Nat.zero_le _) (by omega)
  have short : total < 2*prime := by
    zify [show 1 ≤ base by omega] at geom size ⊢
    exact repunit_bound_int (by exact_mod_cast bp.two_le) (by exact_mod_cast below)
      (by exact_mod_cast outside) (by exact_mod_cast minsum) size geom
  have equal_total := first_multiple totpos short divides
  refine ⟨equal_total.symm,?_⟩
  rw [equal_total] at geom
  have growth : 2*prime < 3*base^exponent := by simpa only [← equal_total,total] using triple_bound (exponent := exponent) q3
  have mult := Nat.mul_lt_mul_of_pos_left growth rp
  have restBound : rest ≤ 3*cofactor := by
    by_contra high
    have highProduct := Nat.mul_le_mul_right prime (show 3*cofactor+1 ≤ rest by omega)
    nlinarith only [mult,nearby,highProduct,primality.two_le]
  rcases doubledSigns with ⟨minus,hit⟩ | ⟨plus,same⟩
  · left
    have outer := first_multiple (by omega : 0 < rest+base) (by omega : rest+base < 2*(2*prime)) hit
    apply Nat.eq_of_mul_eq_mul_right primality.pos
    nlinarith only [congrArg (·*base^exponent) outer,minus,geom]
  · right
    have lower : 2*prime ≤ rest := by
      by_contra low
      have equal := same.eq_of_lt_of_lt (by omega) qsmall
      exact fresh (equal.symm ▸ dvd_refl base)
    change rest%(2*prime) = base%(2*prime) at same
    rw [Nat.mod_eq_sub_mod lower,Nat.mod_eq_of_lt (show rest-2*prime < 2*prime by omega),Nat.mod_eq_of_lt qsmall] at same
    have outer : rest=2*prime+base := by omega
    apply Nat.eq_of_mul_eq_mul_right primality.pos
    nlinarith only [congrArg (·*base^exponent) outer,plus,geom]

private theorem repunit_product (base length copies : ℕ) :
    (∑ index ∈ range (length*copies), base^index) =
    (∑ index ∈ range length, base^index)*(∑ index ∈ range copies,(base^length)^index) := by
  induction copies with
  | zero => simp
  | succ copies ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    simp_rw [pow_add]
    rw [← Finset.mul_sum,pow_mul]; ring

private theorem prime_repunit_length {base length : ℕ} (positive : 0 < base) (large : 2 ≤ length)
    (primality : Nat.Prime (∑ index ∈ range length, base^index)) : length.Prime := by
  have bigger (value width : ℕ) (vp : 0 < value) (wp : 2 ≤ width) : 1 < ∑ index ∈ range width, value^index := by
    have enough := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono wp) (f := fun index => value^index) (fun _ _ _ => Nat.zero_le _)
    simpa [sum_range_succ] using (show 1 < ∑ index ∈ range 2, value^index by simp [sum_range_succ]; omega).trans_le enough
  obtain ⟨factor,fp,divides⟩ := Nat.exists_prime_and_dvd (show length ≠ 1 by omega)
  obtain ⟨copies,shape⟩ := divides
  by_cases once : copies=1
  · rw [shape,once,mul_one]; exact fp
  · have two : 2 ≤ copies := by
      have nz : copies ≠ 0 := by rintro rfl; simp at shape; omega
      omega
    rw [shape,repunit_product] at primality
    exact False.elim (Nat.not_prime_mul (bigger base factor positive fp.two_le).ne'
      (bigger (base^factor) copies (by positivity) two).ne' primality)

theorem unbalanced_shape {cofactor prime : ℕ} (apos : 0 < cofactor) (unbalanced : cofactor < prime)
    (primality : prime.Prime) (composite : ¬ (2*(cofactor*prime)-1).Prime)
    (condition : prime ∣ ∑ d ∈ (4*(cofactor*prime)^2-1).divisors, d) :
    ∃ base exponent : ℕ, base.Prime ∧ 3 ≤ base ∧ 2 ≤ exponent ∧ (exponent+1).Prime ∧
    prime = ∑ index ∈ range (exponent+1), base^index ∧
    (2*cofactor+(base-1) = 2*base^exponent ∨ 2*cofactor = 2*base^exponent+(base-1)) := by
  have positive : 1 < cofactor*prime := by nlinarith only [Nat.mul_le_mul_right prime (show 1 ≤ cofactor by omega),primality.one_lt]
  rw [split_neighbors positive] at condition
  obtain ⟨base,exponent,rest,bp,ep,rp,fresh,divides,side⟩ := find_block positive primality condition
  have ⟨q3,e2,equal,pattern⟩ := unbalanced_block apos unbalanced primality bp ep rp fresh composite divides side
  exact ⟨base,exponent,bp,q3,e2,prime_repunit_length bp.pos (by omega) (equal ▸ primality),equal,pattern⟩

theorem unbalanced_iff {cofactor prime : ℕ} (apos : 0 < cofactor) (unbalanced : cofactor < prime)
    (primality : prime.Prime) (composite : ¬ (2*(cofactor*prime)-1).Prime) :
    (prime ∣ ∑ d ∈ (4*(cofactor*prime)^2-1).divisors, d) ↔
    ∃ base exponent : ℕ, base.Prime ∧ 3 ≤ base ∧ 2 ≤ exponent ∧ (exponent+1).Prime ∧
    prime = ∑ index ∈ range (exponent+1), base^index ∧
    (2*cofactor+(base-1) = 2*base^exponent ∨ 2*cofactor = 2*base^exponent+(base-1)) := by
  refine ⟨unbalanced_shape apos unbalanced primality composite,?_⟩
  rintro ⟨base,exponent,bp,q3,e2,_,equal,pattern⟩
  have positive : 1 < cofactor*prime := by nlinarith only [Nat.mul_le_mul_right prime (show 1 ≤ cofactor by omega),primality.one_lt]
  have last := Finset.single_le_sum (f := fun index : ℕ => base^index) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show exponent < exponent+1 by omega))
  rw [← equal] at last
  have square := Nat.pow_le_pow_right bp.pos e2
  have qlt : base < prime := by nlinarith only [square,last,Nat.mul_le_mul_right base q3,bp.pos]
  have nd : ¬ base ∣ 2*prime := by
    intro divides
    rcases bp.dvd_mul.mp divides with two | other
    · have := (Nat.prime_dvd_prime_iff_eq bp Nat.prime_two).mp two; omega
    · have := (Nat.prime_dvd_prime_iff_eq bp primality).mp other; omega
  have geom := geometric_identity (exponent := exponent) (show 1 ≤ base by omega)
  rw [← equal] at geom
  have blockSum : (∑ d ∈ (base^exponent).divisors, d) = prime := by
    rw [← ArithmeticFunction.sigma_one_apply,ArithmeticFunction.sigma_one_apply_prime_pow bp,← equal]
  have local_dvd (rest : ℕ) (cop : ¬ base ∣ rest) : prime ∣ ∑ d ∈ (rest*base^exponent).divisors, d := by
    rw [((bp.coprime_iff_not_dvd.mpr cop).pow_left exponent).symm.sum_divisors_mul,blockSum]
    exact dvd_mul_left _ _
  rw [split_neighbors positive]
  rcases pattern with minus | plus
  · have sub : 2*prime-base+base=2*prime := Nat.sub_add_cancel (by omega)
    have left : 2*(cofactor*prime)-1=(2*prime-base)*base^exponent := by
      nlinarith only [congrArg (·*prime) minus,congrArg (·*base^exponent) sub,geom,Nat.sub_add_cancel (show 1 ≤ 2*(cofactor*prime) by omega)]
    rw [left]
    apply dvd_mul_of_dvd_left (local_dvd _ ?_)
    intro divides; exact nd (sub ▸ Nat.dvd_add divides (dvd_refl base))
  · have right : 2*(cofactor*prime)+1=(2*prime+base)*base^exponent := by
      nlinarith only [congrArg (·*prime) plus,geom]
    rw [right]
    apply dvd_mul_of_dvd_right (local_dvd _ ?_)
    intro divides; exact nd ((Nat.dvd_add_iff_left (dvd_refl base)).mpr divides)

theorem large_prime_factor {cofactor prime : ℕ} (apos : 0 < cofactor) (primality : prime.Prime)
    (large : 2*cofactor ≤ prime)
    (condition : Nat.totient (2*(cofactor*prime)^2) ∣ ∑ d ∈ (4*(cofactor*prime)^2-1).divisors, d) :
    (2*(cofactor*prime)-1).Prime := by
  by_contra composite
  rw [totient_scale (Nat.mul_pos apos primality.pos)] at condition
  have covered := (dvd_mul_of_dvd_left (dvd_mul_left prime cofactor) (Nat.totient (2*(cofactor*prime)))).trans condition
  obtain ⟨base,exponent,bp,q3,e2,_,equal,pattern⟩ := unbalanced_shape apos (by omega) primality composite covered
  have bound := triple_bound (exponent := exponent) q3
  rw [← equal] at bound
  have square := Nat.pow_le_pow_right bp.pos e2
  have twice : 2*(base-1) ≤ base^exponent := by nlinarith only [square,Nat.mul_le_mul_right base (show 2 ≤ base by omega),Nat.sub_le base 1]
  rcases pattern with minus | plus <;> omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_461219.main := by
  intro simple repeated exceptional number positive condition
  have nonempty := Nat.nonempty_primeFactors.mpr positive
  let prime := number.primeFactors.max' nonempty
  have pin : prime ∈ number.primeFactors := Finset.max'_mem _ _
  have primality := Nat.prime_of_mem_primeFactors pin
  let cofactor := number / prime
  have shape : cofactor*prime=number := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors pin)
  have apos : 0 < cofactor := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,zero_mul] at shape; omega
  have maximal : ∀ factor : ℕ, factor.Prime → factor ∣ cofactor → factor ≤ prime := by
    intro factor fp inside
    exact Finset.le_max' _ _ (fp.mem_primeFactors (shape ▸ dvd_mul_of_dvd_left inside prime) (by omega))
  rw [← shape] at positive condition ⊢
  rw [totient_scale (by omega),split_neighbors positive] at condition
  by_contra composite
  have covered := (dvd_mul_of_dvd_left (dvd_mul_left prime cofactor) (Nat.totient (2*(cofactor*prime)))).trans condition
  obtain ⟨base,exponent,rest,bp,ep,rp,fresh,divides,side⟩ := find_block positive primality covered
  by_cases bound : prime ≤ cofactor
  swap
  · have ⟨q3,e2,prime_eq,pattern⟩ := unbalanced_block apos (by omega) primality bp ep rp fresh composite divides side
    have len := prime_repunit_length bp.pos (by omega) (prime_eq ▸ primality)
    exact composite (exceptional cofactor prime base exponent apos (by omega) primality bp q3 e2 len prime_eq pattern condition)
  have signs := residues divides side
  by_cases once : exponent=1
  · subst exponent
    have next : prime ∣ base+1 := by simpa [Finset.sum_range_succ,add_comm] using divides
    exact composite (simple cofactor prime base rest apos primality maximal bound bp rp fresh next
      (simple_residues next (by simpa only [pow_one] using signs)) condition)
  · exact composite (repeated cofactor prime base exponent rest apos primality maximal bound bp (by omega) rp fresh divides signs condition)

end OMA.R_mo_461219_R3
