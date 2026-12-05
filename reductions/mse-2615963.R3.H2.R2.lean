import OMAReductions.R_mse_2615963_R3

-- uses note #577292

namespace OMA.R_mse_2615963_R3_H2_R2

open Finset

def H1 : Prop := ∀ (base left right : ℕ) (coeff eps : ℤ),
  1 < base → left.Prime → right.Prime → 5 ≤ left → left < right →
  (∀ prime ∈ base.primeFactors, prime < left) → eps ^ 2 = 1 →
  coeff ≠ 0 → 2 * |coeff| < base → |coeff| * left ≤ 2 * base →
  (∀ prime ∈ base.primeFactors, (prime : ℤ) ∣ coeff ^ 2 - ((base / prime : ℕ) : ℤ) ^ 2) →
  (coeff * left + eps * base) * (coeff * right + eps * base) = coeff + (base : ℤ) ^ 2 →
  ((left : ℤ) - eps) ∣ coeff + (base : ℤ) ^ 2 → ((right : ℤ) - eps) ∣ coeff + (base : ℤ) ^ 2 →
  let num := base * left * right
  Squarefree num → Odd num → 5 ≤ num.primeFactors.card →
  (∀ prime ∈ num.primeFactors,
    ((prime - 1) ∣ (num - 1) ∧ ¬ ((prime + 1) ∣ (num - 1)) ∧ Int.ModEq (prime : ℤ) ((num / prime : ℕ) : ℤ) 1) ∨
    ((prime + 1) ∣ (num - 1) ∧ ¬ ((prime - 1) ∣ (num - 1)) ∧ Int.ModEq (prime : ℤ) ((num / prime : ℕ) : ℤ) (-1))) → False

def H2 : Prop := ∀ (base left right : ℕ) (coeff eps : ℤ),
  1 < base → left.Prime → right.Prime → 5 ≤ left → left < right →
  (∀ prime ∈ base.primeFactors, prime < left) → eps ^ 2 = 1 →
  coeff ≠ 0 → 2 * |coeff| < base → |coeff| * left ≤ 2 * base →
  (∀ prime ∈ base.primeFactors, (prime : ℤ) ∣ coeff ^ 2 - ((base / prime : ℕ) : ℤ) ^ 2) →
  (coeff * left + eps * base) * (coeff * right - eps * base) = coeff - (base : ℤ) ^ 2 →
  ((left : ℤ) - eps) ∣ coeff - (base : ℤ) ^ 2 → ((right : ℤ) + eps) ∣ coeff - (base : ℤ) ^ 2 →
  let num := base * left * right
  Squarefree num → Odd num → 5 ≤ num.primeFactors.card →
  (∀ prime ∈ num.primeFactors,
    ((prime - 1) ∣ (num - 1) ∧ ¬ ((prime + 1) ∣ (num - 1)) ∧ Int.ModEq (prime : ℤ) ((num / prime : ℕ) : ℤ) 1) ∨
    ((prime + 1) ∣ (num - 1) ∧ ¬ ((prime - 1) ∣ (num - 1)) ∧ Int.ModEq (prime : ℤ) ((num / prime : ℕ) : ℤ) (-1))) → False

section Certificates

private theorem largest_two {num : ℕ} (positive : 1 < num) (sqfree : Squarefree num)
    (many : 5 ≤ num.primeFactors.card) :
    ∃ base left right : ℕ, num = base * left * right ∧ 1 < base ∧ left.Prime ∧ right.Prime ∧
      5 ≤ left ∧ left < right ∧ ∀ prime ∈ base.primeFactors, prime < left := by
  classical
  let primes := num.primeFactors
  have nonempty : primes.Nonempty := card_pos.mp (by dsimp [primes]; omega)
  let right := primes.max' nonempty
  have rightMem : right ∈ primes := max'_mem _ _
  let rest := primes.erase right
  have count : rest.card = primes.card - 1 := card_erase_of_mem rightMem
  have restNonempty : rest.Nonempty := card_pos.mp (by dsimp [primes] at count; omega)
  let left := rest.max' restNonempty
  have leftRest : left ∈ rest := max'_mem _ _
  obtain ⟨different,leftMem⟩ := mem_erase.mp leftRest
  have lt : left < right := lt_of_le_of_ne (le_max' _ _ leftMem) different
  have leftPrime := Nat.prime_of_mem_primeFactors leftMem
  have rightPrime := Nat.prime_of_mem_primeFactors rightMem
  have leftLarge : 5 ≤ left := by
    by_contra! small
    have sub : rest ⊆ Icc 2 4 := by
      intro prime mem
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (mem_erase.mp mem).2).two_le,
        (le_max' _ _ mem).trans (show left ≤ 4 by omega)⟩
    have bound := card_le_card sub
    have four : (Icc 2 4 : Finset ℕ).card = 3 := by decide
    dsimp [primes] at count
    omega
  have cop := (Nat.coprime_primes leftPrime rightPrime).mpr different
  obtain ⟨base, mulEq⟩ := cop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors leftMem)
    (Nat.dvd_of_mem_primeFactors rightMem)
  have product : num = base * left * right := by rw [mulEq]; ring
  have baseLarge : 1 < base := by
    by_contra! small
    have casesBase : base=0 ∨ base=1 := by omega
    rcases casesBase with zero | one
    · rw [zero] at product; simp at product; omega
    · rw [one, one_mul] at product
      rw [product, Nat.primeFactors_mul leftPrime.ne_zero rightPrime.ne_zero,
        leftPrime.primeFactors, rightPrime.primeFactors] at many
      have card := card_union_le ({left} : Finset ℕ) {right}
      simp only [card_singleton] at card
      omega
  refine ⟨base,left,right,product,baseLarge,leftPrime,rightPrime,leftLarge,lt,?_⟩
  intro prime mem
  have dv := Nat.dvd_of_mem_primeFactors mem
  have inNum : prime ∈ primes := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors mem,
    dvd_trans dv (by rw [product]; exact ⟨left*right, by ring⟩), by omega⟩
  have nr : prime ≠ right := by
    rintro rfl
    obtain ⟨factor, he⟩ := dv
    exact Nat.squarefree_iff_prime_squarefree.mp sqfree _ rightPrime ⟨factor*left, by rw [product,he]; ring⟩
  have nl : prime ≠ left := by
    rintro rfl
    obtain ⟨factor, he⟩ := dv
    exact Nat.squarefree_iff_prime_squarefree.mp sqfree _ leftPrime ⟨factor*right, by rw [product,he]; ring⟩
  exact lt_of_le_of_ne (le_max' rest _ (mem_erase.mpr ⟨nr,inNum⟩)) nl

private theorem sign_data {num prime : ℕ} (hn : 1 < num) (hp : prime.Prime)
    (condition : ((prime-1) ∣ (num-1) ∧ ¬ ((prime+1) ∣ (num-1)) ∧
      Int.ModEq (prime:ℤ) ((num/prime:ℕ):ℤ) 1) ∨
      ((prime+1) ∣ (num-1) ∧ ¬ ((prime-1) ∣ (num-1)) ∧
      Int.ModEq (prime:ℤ) ((num/prime:ℕ):ℤ) (-1))) :
    ∃ eps : ℤ, (eps = 1 ∨ eps = -1) ∧ (prime:ℤ) ∣ ((num/prime:ℕ):ℤ)-eps ∧
      ((prime:ℤ)-eps) ∣ (num:ℤ)-1 := by
  rcases condition with h | h
  · refine ⟨1,Or.inl rfl,h.2.2.symm.dvd,?_⟩
    have cast : ((prime-1 : ℕ):ℤ) ∣ ((num-1 : ℕ):ℤ) := by exact_mod_cast h.1
    simpa only [Int.natCast_sub hp.one_lt.le, Int.natCast_sub hn.le, Nat.cast_one] using cast
  · refine ⟨-1,Or.inr rfl,h.2.2.symm.dvd,?_⟩
    have cast : ((prime+1 : ℕ):ℤ) ∣ ((num-1 : ℕ):ℤ) := by exact_mod_cast h.1
    simpa only [Int.natCast_add, Int.natCast_sub hn.le, Nat.cast_one, sub_neg_eq_add] using cast

private theorem paired_numerator {base left right eps eta : ℤ}
    (se : eps=1 ∨ eps= -1) (sf : eta=1 ∨ eta= -1)
    (cop : IsCoprime left right) (dl : left ∣ base*right-eps) (dr : right ∣ base*left-eta) :
    ∃ coeff : ℤ, coeff*left*right + base*(eps*right+eta*left) = 1 := by
  obtain ⟨kl,hl⟩ := dl
  obtain ⟨kr,hr⟩ := dr
  have ld : left ∣ 1-base*(eps*right+eta*left) := by
    refine ⟨-eps*kl-base*eta,?_⟩
    rcases se with rfl|rfl
    · linear_combination -hl
    · linear_combination hl
  have rd : right ∣ 1-base*(eps*right+eta*left) := by
    refine ⟨-eta*kr-base*eps,?_⟩
    rcases sf with rfl|rfl
    · linear_combination -hr
    · linear_combination hr
  obtain ⟨coeff,eqn⟩ := cop.mul_dvd ld rd
  exact ⟨coeff, by linear_combination -eqn⟩

theorem completion_bounds {base left right coeff eps eta : ℤ} (hb : 1 < base)
    (hl : 5 ≤ left) (lr : left < right) (se : eps=1 ∨ eps= -1) (sf : eta=1 ∨ eta= -1)
    (eqn : coeff*left*right + base*(eps*right+eta*left) = 1) :
    coeff ≠ 0 ∧ 2 * |coeff| < base ∧ |coeff| * left ≤ 2*base := by
  have nonzero : coeff ≠ 0 := by
    rintro rfl
    have dvd : base ∣ 1 := ⟨eps*right+eta*left, by simpa using eqn.symm⟩
    have := Int.le_of_dvd (by decide : (0:ℤ)<1) dvd
    omega
  have half : |coeff| * left ≤ 2*base := by
    apply le_of_mul_le_mul_right (a := right) _ (by omega)
    have gap := mul_le_mul_of_nonneg_left (show left+1 ≤ right by omega) (show 0 ≤ base by omega)
    have bx : 0 ≤ base*left := mul_nonneg (by omega) (by omega)
    have byy : 0 ≤ base*right := mul_nonneg (by omega) (by omega)
    rcases se with rfl|rfl <;> rcases sf with rfl|rfl <;>
      rcases le_total 0 coeff with pos|neg <;>
      first | rw [abs_of_nonneg pos]; nlinarith only [eqn,gap,bx,byy,hb] | rw [abs_of_nonpos neg]; nlinarith only [eqn,gap,bx,byy,hb]
  have low := mul_le_mul_of_nonneg_left hl (abs_nonneg coeff)
  exact ⟨nonzero, by omega, half⟩

private theorem single_period {base left right coeff eps eta : ℤ}
    (se : eps=1 ∨ eps= -1) (period : (left-eps) ∣ base*left*right-1)
    (eqn : coeff*left*right+base*(eps*right+eta*left)=1) : (left-eps) ∣ coeff*right+eta*base := by
  obtain ⟨periodFactor,pe⟩ := period
  have raw : (left-eps) ∣ (coeff*right+eta*base)*left := by
    refine ⟨-periodFactor+base*right,?_⟩
    linear_combination eqn - pe
  have cop : IsCoprime (left-eps) left := by
    rcases se with rfl|rfl
    · exact IsCoprime.sub_one_left_of_dvd (dvd_refl left)
    · simpa only [sub_neg_eq_add] using IsCoprime.add_one_left_of_dvd (dvd_refl left)
  exact cop.dvd_of_dvd_mul_right raw

theorem completion_product {base left right coeff eps eta : ℤ}
    (eqn : coeff*left*right+base*(eps*right+eta*left)=1) :
    (coeff*left+eps*base)*(coeff*right+eta*base)=coeff+eps*eta*base^2 := by
  linear_combination coeff*eqn

theorem recover_pair {base left right coeff eps eta : ℤ} (nonzero : coeff ≠ 0)
    (targetNonzero : coeff+eps*eta*base^2 ≠ 0)
    (factor : (coeff*left+eps*base)*(coeff*right+eta*base)=coeff+eps*eta*base^2) :
    let divisor := coeff*left+eps*base
    ((divisor-eps*base)/coeff, ((coeff+eps*eta*base^2)/divisor-eta*base)/coeff)=(left,right) := by
  dsimp only
  have divisorNonzero : coeff*left+eps*base ≠ 0 := by
    intro bad
    rw [bad, zero_mul] at factor
    exact targetNonzero factor.symm
  rw [←factor, Int.mul_ediv_cancel_left _ divisorNonzero, add_sub_cancel_right, add_sub_cancel_right,
    Int.mul_ediv_cancel_left _ nonzero, Int.mul_ediv_cancel_left _ nonzero]

private theorem integer_cap {value cap den : ℤ} (large : 1 < den)
    (bound : value*den ≤ cap*den+1) : value ≤ cap := by
  by_contra! bad
  have step := mul_le_mul_of_nonneg_right (show cap+1 ≤ value by omega) (show 0 ≤ den by omega)
  nlinarith only [bound,step,large]

theorem signed_cofactor_sum {num : ℕ} (sqfree : Squarefree num) (sign : ℕ → ℤ)
    (signs : ∀ prime ∈ num.primeFactors, sign prime=1 ∨ sign prime= -1)
    (localTest : ∀ prime ∈ num.primeFactors, (prime:ℤ) ∣ ((num/prime:ℕ):ℤ)-sign prime) :
    (num:ℤ) ∣ (∑ prime ∈ num.primeFactors, sign prime*((num/prime:ℕ):ℤ))-1 := by
  classical
  have prodEq : (∏ prime ∈ num.primeFactors, (prime:ℤ))=num := by
    rw [←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree sqfree]
  rw [←prodEq]
  apply Finset.prod_dvd_of_coprime
  · intro prime hp other hq ne
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr ne).isCoprime
  · intro prime hp
    rw [←Finset.sum_erase_add num.primeFactors (fun other => sign other*((num/other:ℕ):ℤ)) hp,add_sub_assoc]
    apply dvd_add
    · apply Finset.dvd_sum
      intro other hm
      obtain ⟨ne,hq⟩ := Finset.mem_erase.mp hm
      have cop := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq) (Nat.prime_of_mem_primeFactors hp)).mpr ne
      have divides : prime ∣ num/other := Nat.dvd_div_of_mul_dvd (cop.mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hp))
      exact dvd_mul_of_dvd_right (show (prime:ℤ) ∣ ((num/other:ℕ):ℤ) by exact_mod_cast divides) _
    · obtain ⟨mult,eqn⟩ := localTest prime hp
      rcases signs prime hp with pos|neg
      · rw [pos] at eqn ⊢; exact ⟨mult,by linear_combination eqn⟩
      · rw [neg] at eqn ⊢; exact ⟨-mult,by linear_combination -eqn⟩

theorem exact_five_sum {num first second third left right sa sb sc sl sr : ℤ}
    (large : 27 ≤ num) (ha : |sa|=1) (hb : |sb|=1) (hc : |sc|=1) (hl : |sl|=1) (hr : |sr|=1)
    (fpos : 0 ≤ first) (spos : 0 ≤ second) (tpos : 0 ≤ third) (lpos : 0 ≤ left) (rpos : 0 ≤ right)
    (fa : 3*first≤num) (fb : 5*second≤num) (fc : 7*third≤num) (fl : 7*left≤num) (fr : 7*right≤num)
    (congruence : num ∣ (sa*first+sb*second+sc*third+sl*left+sr*right)-1) :
    sa*first+sb*second+sc*third+sl*left+sr*right=1 := by
  have box (sign value : ℤ) (hs : |sign|=1) (hv : 0≤value) : -value ≤ sign*value ∧ sign*value ≤ value :=
    abs_le.mp (by rw [abs_mul,hs,one_mul,abs_of_nonneg hv])
  obtain ⟨alo,ahi⟩ := box sa first ha fpos
  obtain ⟨blo,bhi⟩ := box sb second hb spos
  obtain ⟨clo,chi⟩ := box sc third hc tpos
  obtain ⟨llo,lhi⟩ := box sl left hl lpos
  obtain ⟨rlo,rhi⟩ := box sr right hr rpos
  obtain ⟨multiple,eqn⟩ := congruence
  have zero : multiple=0 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with neg|pos
    · have gap := mul_le_mul_of_nonneg_left (show multiple ≤ -1 by omega) (show 0≤num by omega)
      linarith only [gap,eqn,large,alo,blo,clo,llo,rlo,fa,fb,fc,fl,fr]
    · have gap := mul_le_mul_of_nonneg_left (show 1 ≤ multiple by omega) (show 0≤num by omega)
      linarith only [gap,eqn,large,ahi,bhi,chi,lhi,rhi,fa,fb,fc,fl,fr]
  rw [zero,mul_zero] at eqn
  omega

theorem five_prefix_bounds {first second third left right sa sb sc sl sr : ℤ}
    (positive : 1 < first) (lt1 : first < second) (lt2 : second < third)
    (lt3 : third < left) (lt4 : left < right)
    (ha : |sa|=1) (hb : |sb|=1) (hc : |sc|=1) (hl : |sl|=1) (hr : |sr|=1)
    (identity : sa*second*third*left*right + sb*first*third*left*right +
      sc*first*second*left*right + sl*first*second*third*right + sr*first*second*third*left=1) :
    second ≤ 4*first ∧ |sa*second+sb*first| * third ≤ 3*first*second := by
  have fp : 0 < first := by omega
  have sp : 0 < second := by omega
  have tp : 0 < third := by omega
  have lp : 0 < left := by omega
  have rp : 0 < right := by omega
  have box (sign value : ℤ) (hs : |sign|=1) (hv : 0≤value) : -value ≤ sign*value ∧ sign*value ≤ value :=
    abs_le.mp (by rw [abs_mul,hs,one_mul,abs_of_nonneg hv])
  obtain ⟨blo,bhi⟩ := box sb (first*third*left*right) hb (by positivity)
  obtain ⟨clo,chi⟩ := box sc (first*second*left*right) hc (by positivity)
  obtain ⟨llo,lhi⟩ := box sl (first*second*third*right) hl (by positivity)
  obtain ⟨rlo,rhi⟩ := box sr (first*second*third*left) hr (by positivity)
  have comp1 := mul_le_mul_of_nonneg_right lt2.le (show 0 ≤ first*left*right by positivity)
  have comp2 := mul_le_mul_of_nonneg_right lt3.le (show 0 ≤ first*second*right by positivity)
  have comp3 := mul_le_mul_of_nonneg_right lt4.le (show 0 ≤ first*second*third by positivity)
  have den : 1 < left*right := by
    nlinarith [mul_nonneg (show 0≤left-1 by omega) (show 0≤right-1 by omega)]
  have big : 1 < third*left*right := by
    nlinarith only [den, mul_nonneg (show 0≤third-1 by omega) (show 0≤left*right by positivity)]
  constructor
  · have bound : |sa*(second*third*left*right)| ≤ 4*(first*third*left*right)+1 := by
      apply abs_le.mpr
      constructor <;> nlinarith only [identity,blo,bhi,clo,chi,llo,lhi,rlo,rhi,comp1,comp2,comp3]
    rw [abs_mul,ha,one_mul,abs_of_nonneg (by positivity)] at bound
    apply integer_cap big
    nlinarith only [bound]
  · have bound : |(sa*second+sb*first)*(third*left*right)| ≤ 3*(first*second*left*right)+1 := by
      apply abs_le.mpr
      constructor <;> nlinarith only [identity,clo,chi,llo,lhi,rlo,rhi,comp2,comp3]
    rw [abs_mul,abs_of_nonneg (show 0 ≤ third*left*right by positivity)] at bound
    apply integer_cap den
    nlinarith only [bound]

private theorem prefix_residue {prime part base left right coeff eps eta sign : ℤ}
    (signSq : sign=1 ∨ sign= -1) (parts : base=prime*part)
    (localDv : prime ∣ part*left*right-sign)
    (eqn : coeff*left*right+base*(eps*right+eta*left)=1) : prime ∣ coeff^2-part^2 := by
  obtain ⟨mult,hm⟩ := localDv
  have dv : prime ∣ coeff-sign*part := by
    refine ⟨-sign*coeff*mult-sign*part^2*(eps*right+eta*left),?_⟩
    rw [parts] at eqn
    rcases signSq with rfl|rfl
    · linear_combination -coeff*hm + part*eqn
    · linear_combination coeff*hm - part*eqn
  obtain ⟨factor,he⟩ := dv
  refine ⟨factor*(coeff+sign*part),?_⟩
  rcases signSq with rfl|rfl
  · linear_combination (coeff+part)*he
  · linear_combination (coeff-part)*he

end Certificates

theorem main : H1 → H2 → OMA.R_mse_2615963_R3.H2 := by
  intro same opposite num hn _ sqfree odd many conditions
  obtain ⟨base,left,right,product,hb,lp,rp,hl,lr,smaller⟩ := largest_two hn sqfree many
  have nn : num ≠ 0 := by omega
  have ld : left ∣ num := ⟨base*right, by rw [product]; ring⟩
  have rd : right ∣ num := ⟨base*left, by rw [product]; ring⟩
  obtain ⟨eps,se,ldv,pl⟩ := sign_data hn lp (conditions left (Nat.mem_primeFactors.mpr ⟨lp,ld,nn⟩))
  obtain ⟨eta,sf,rdv,pr⟩ := sign_data hn rp (conditions right (Nat.mem_primeFactors.mpr ⟨rp,rd,nn⟩))
  have lco : num/left = base*right := by rw [product,show base*left*right=left*(base*right) by ring,Nat.mul_div_cancel_left _ lp.pos]
  have rco : num/right = base*left := by rw [product,Nat.mul_div_cancel _ rp.pos]
  rw [lco, Nat.cast_mul] at ldv
  rw [rco, Nat.cast_mul] at rdv
  have cop := (Nat.coprime_primes lp rp).mpr (ne_of_lt lr)
  obtain ⟨coeff,eqn⟩ := paired_numerator se sf cop.isCoprime ldv rdv
  have hbi : (1:ℤ)<base := by exact_mod_cast hb
  have hli : (5:ℤ)≤left := by exact_mod_cast hl
  have lri : (left:ℤ)<right := by exact_mod_cast lr
  obtain ⟨nz,center,bound⟩ := completion_bounds hbi hli lri se sf eqn
  have residues : ∀ prime ∈ base.primeFactors, (prime:ℤ) ∣ coeff^2-((base/prime:ℕ):ℤ)^2 := by
    intro prime mem
    have fact := Nat.dvd_of_mem_primeFactors mem
    have bp : base=prime*(base/prime) := (Nat.mul_div_cancel' fact).symm
    have np : num=prime*((base/prime)*left*right) := by calc
      num = base*left*right := product
      _ = (prime*(base/prime))*left*right := by rw [←bp]
      _ = _ := by ring
    have primeP := Nat.prime_of_mem_primeFactors mem
    have pm : prime ∈ num.primeFactors := Nat.mem_primeFactors.mpr ⟨primeP,⟨_,np⟩,nn⟩
    obtain ⟨sign,ss,divides,_⟩ := sign_data hn primeP (conditions prime pm)
    have quotient : num/prime=(base/prime)*left*right := by rw [np,Nat.mul_div_cancel_left _ primeP.pos]
    rw [quotient, Nat.cast_mul, Nat.cast_mul] at divides
    exact prefix_residue ss (by exact_mod_cast bp) divides eqn
  rw [product, Nat.cast_mul, Nat.cast_mul] at pl pr
  have perL := single_period se pl eqn
  have perR := single_period sf (show ((right:ℤ)-eta) ∣ (base:ℤ)*right*left-1 by convert pr using 1; ring)
    (show coeff*(right:ℤ)*left+(base:ℤ)*(eta*left+eps*right)=1 by linear_combination eqn)
  have factor := completion_product eqn
  have perLeft := perL.trans (dvd_mul_left (coeff*right+eta*base) (coeff*left+eps*base))
  have perRight := perR.trans (dvd_mul_right (coeff*left+eps*base) (coeff*right+eta*base))
  rw [factor] at perLeft perRight
  have epsSq : eps^2=1 := by rcases se with rfl|rfl <;> norm_num
  have split : eta=eps ∨ eta= -eps := by omega
  rcases split with agree | neg
  · rw [agree] at factor perLeft perRight
    have eq : eps*eps=1 := by simpa [sq] using epsSq
    simp only [eq,one_mul] at factor perLeft perRight
    apply same base left right coeff eps hb lp rp hl lr smaller epsSq nz center bound residues factor perLeft perRight
    all_goals rwa [←product]
  · rw [neg] at factor perLeft perRight
    have eq : eps*(-eps)= -1 := by rw [mul_neg,←sq,epsSq]
    simp only [eq,neg_mul,one_mul,←sub_eq_add_neg,sub_neg_eq_add] at factor perLeft perRight
    apply opposite base left right coeff eps hb lp rp hl lr smaller epsSq nz center bound residues factor perLeft perRight
    all_goals rwa [←product]

end OMA.R_mse_2615963_R3_H2_R2
