import OMAStatements.S_oeis_a057896

namespace OMA.R_oeis_a057896_R1

open OMA.S_oeis_a057896

def H1 : Prop := ∀ base ordinate : ℕ, 2 ≤ base → ordinate^2 + ordinate + base = base^3 →
  base = 2 ∨ base = 6

def H2 : Prop := ∀ base exponent : ℕ, 2 ≤ base → 5 ≤ exponent → Odd exponent → ¬ IsSquare base →
  IsSquare (4*(base^exponent-base)+1) →
  base^exponent-base ∈ ({30,240,8190,78120,24299970} : Set ℕ)

def H3 : Prop := ∀ base higher lower : ℕ, 2 ≤ base → 3 ≤ lower → lower < higher →
  higher.Coprime lower → (∀ degree : ℕ, degree.Prime → degree ∣ lower → ¬ ∃ root : ℕ, root^degree = base) →
  let value := base^higher-base
  let candidate := sInf {root : ℕ | value < root^lower}
  (base.gcd candidate)^lower ∣ candidate-base → candidate^lower = value+candidate → value = 2184

theorem power_gap {left right degree : ℕ} (positive : 0 < left) (order : left < right) (wide : 2 ≤ degree) :
    left^degree + right^(degree-1) < right^degree := by
  cases degree with
  | zero => omega
  | succ degree =>
    simp only [Nat.succ_sub_one, pow_succ]
    calc
      _ < right^degree*left+right^degree := Nat.add_lt_add_right
        (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left order (by omega)) positive) _
      _ = right^degree*(left+1) := by ring
      _ ≤ right^degree*right := Nat.mul_le_mul_left _ order

theorem no_common_power {value small large first second degree : ℕ}
    (nonzero : 0 < value+small) (order : small < large) (squareBound : large^2 ≤ value+large)
    (degreeBound : 2 ≤ degree) (shiftSmall : value+small = first^degree)
    (shiftLarge : value+large = second^degree) : False := by
  have increasing : first < second := by
    by_contra! decrease
    have := Nat.pow_le_pow_left decrease degree
    omega
  have pos : 0 < first := by
    by_contra! zero
    rw [show first = 0 by omega, zero_pow (by omega : degree ≠ 0)] at shiftSmall
    omega
  have bound : large^2 ≤ (second^(degree-1))^2 := calc
    _ ≤ value+large := squareBound
    _ = second^degree := shiftLarge
    _ ≤ second^((degree-1)*2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = _ := pow_mul _ _ _
  have size : large ≤ second^(degree-1) := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp bound
  have gap := power_gap pos increasing degreeBound
  omega

theorem candidate_eq {value base exponent : ℕ} (size : 2 ≤ base) (power : 2 ≤ exponent)
    (representation : value+base = base^exponent) : sInf {root : ℕ | value < root^exponent} = base := by
  apply IsLeast.csInf_eq
  constructor
  · change value < base^exponent; omega
  · intro root member
    change value < root^exponent at member
    by_contra! less
    by_cases empty : root = 0
    · rw [empty,zero_pow (by omega : exponent ≠ 0)] at member; omega
    have gap := power_gap (by omega : 0 < root) less power
    have bound : base ≤ base^(exponent-1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < base) (show 1 ≤ exponent-1 by omega)
    omega

private theorem representation_cases {base exponent value : ℕ} (positive : 0 < value)
    (represented : (base : ℤ)^exponent-base = value) :
    (base = 0 ∧ exponent = 0 ∧ value = 1) ∨
    (2 ≤ base ∧ 2 ≤ exponent ∧ value+base = base^exponent ∧ 2 ≤ value) := by
  have equation : value+base = base^exponent := by
    exact_mod_cast (show (value : ℤ)+base=(base : ℤ)^exponent by linarith only [represented])
  by_cases empty : base=0
  · subst base; by_cases zero : exponent=0
    · subst exponent; simp_all
    · simp [zero] at equation; omega
  have two : 2 ≤ base := by
    by_contra! small; have one : base=1 := by omega
    simp [one] at equation; omega
  have power : 2 ≤ exponent := by
    by_contra! small; interval_cases exponent <;> simp_all <;> omega
  have square := Nat.pow_le_pow_right (by omega : 0 < base) (show 2 ≤ exponent from power)
  right; refine ⟨two,power,equation,?_⟩
  nlinarith only [square,equation,Nat.mul_le_mul_left base two,two]

private theorem classify (cubic : H1) (quadratic : H2) (higherPowers : H3)
    {value small large higher lower : ℕ} (smallBase : 2 ≤ small) (order : small < large)
    (largeExp : 2 ≤ lower) (left : value+small = small^higher) (right : value+large = large^lower) :
    value ∈ ({0,6,30,210,240,2184,8190,78120,24299970} : Set ℕ) := by
  have squareBound : large^2 ≤ value+large := right ▸ Nat.pow_le_pow_right (by omega) largeExp
  have reversed : lower < higher := by
    by_contra! comparable
    have powers := Nat.pow_le_pow_right (by omega : 0 < small) comparable
    have gap := power_gap (by omega : 0 < small) order largeExp
    have growth : large ≤ large^(lower-1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < large) (show 1 ≤ lower-1 by omega)
    omega
  have shared {degree first second : ℕ} (wide : 2 ≤ degree)
      (one : small^higher = first^degree) (two : large^lower = second^degree) : False :=
    no_common_power (by omega : 0 < value+small) order squareBound wide (left.trans one) (right.trans two)
  have factor {exponent degree : ℕ} (divides : degree ∣ exponent) (base : ℕ) :
      ∃ root : ℕ, base^exponent = root^degree := by
    obtain ⟨quotient,rfl⟩ := divides
    exact ⟨base^quotient,by rw [Nat.mul_comm degree quotient,pow_mul]⟩
  have coprime : higher.Coprime lower := by
    change higher.gcd lower = 1
    by_contra failure
    have pos := Nat.gcd_pos_of_pos_left lower (by omega : 0 < higher)
    obtain ⟨first,one⟩ := factor (Nat.gcd_dvd_left higher lower) small
    obtain ⟨second,two⟩ := factor (Nat.gcd_dvd_right higher lower) large
    exact shared (by omega) one two
  have primitive {degree : ℕ} (wide : 2 ≤ degree) (divides : degree ∣ lower) :
      ¬ ∃ root : ℕ, root^degree = small := by
    rintro ⟨root,hr⟩
    obtain ⟨second,two⟩ := factor divides large
    apply shared wide (first := root^higher) (second := second) _ two
    rw [←hr,←pow_mul,←pow_mul,Nat.mul_comm degree higher]
  have eqValue : small^higher-small = value := by omega
  by_cases isQuadratic : lower=2
  · subst lower
    obtain ⟨ordinate,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show large ≠ 0 by omega)
    have form : ordinate^2+ordinate = value := by nlinarith only [right]
    by_cases isCubic : higher=3
    · subst higher
      rcases cubic small ordinate smallBase (by omega) with h | h <;> subst small <;>
        norm_num at left <;> simp only [Set.mem_insert_iff,Set.mem_singleton_iff] <;> omega
    · have odd : Odd higher := by
        by_contra notOdd
        have even : 2 ∣ higher := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp notOdd)
        obtain ⟨root,hr⟩ := factor even small
        exact shared (by decide) hr rfl
      have notSquare : ¬ IsSquare small := by
        rintro ⟨root,hr⟩; exact primitive (by decide : 2 ≤ 2) (dvd_refl _) ⟨root,by simpa [pow_two] using hr.symm⟩
      have square : IsSquare (4*(small^higher-small)+1) := by
        refine ⟨2*ordinate+1,?_⟩; rw [eqValue,←form]; ring
      have five : 5 ≤ higher := by obtain ⟨half,hhalf⟩ := odd; omega
      have hit := quadratic small higher smallBase five odd notSquare square
      rw [eqValue] at hit
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hit ⊢; tauto
  · have sieveLeft := pow_dvd_pow_of_dvd_of_le (Nat.gcd_dvd_left small large) reversed.le
    have sieveRight := pow_dvd_pow_of_dvd (Nat.gcd_dvd_right small large) lower
    have sieve : (small.gcd large)^lower ∣ large-small := by
      rw [show large-small = large^lower-small^higher by omega]
      exact Nat.dvd_sub sieveRight sieveLeft
    have result := higherPowers small higher lower smallBase (by omega) reversed coprime
      (fun degree prime divides => primitive prime.two_le divides)
    dsimp only at result; rw [eqValue,candidate_eq (by omega : 2 ≤ large) largeExp right] at result
    have eq := result sieve right.symm
    simp [eq]

private theorem listed {value : ℕ} (mem : value ∈ ({0,6,30,210,240,2184,8190,78120,24299970} : Set ℕ)) :
    IsTerm value := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1,1,2,1,by decide,by decide,by decide⟩
  · exact ⟨2,3,3,2,by decide,by decide,by decide⟩
  · exact ⟨2,5,6,2,by decide,by decide,by decide⟩
  · exact ⟨6,3,15,2,by decide,by decide,by decide⟩
  · exact ⟨3,5,16,2,by decide,by decide,by decide⟩
  · exact ⟨3,7,13,3,by decide,by decide,by decide⟩
  · exact ⟨2,13,91,2,by decide,by decide,by decide⟩
  · exact ⟨5,7,280,2,by decide,by decide,by decide⟩
  · exact ⟨30,5,4930,2,by decide,by decide,by decide⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a057896.main := by
  intro cubic quadratic higherPowers
  ext value; constructor
  · rintro ⟨first,firstExp,second,secondExp,distinct,left,right⟩
    by_cases zero : value=0
    · simp [zero]
    have pos : 0 < value := by omega
    rcases representation_cases pos left with ⟨rfl,rfl,hv⟩ | ⟨firstBase,firstPower,firstRep,firstVal⟩
    · rcases representation_cases pos right with ⟨rfl,rfl,_⟩ | ⟨_,_,_,impossible⟩
      · exact (distinct rfl).elim
      · omega
    · rcases representation_cases pos right with ⟨_,_,impossible⟩ | ⟨secondBase,secondPower,secondRep,_⟩
      · omega
      · rcases lt_trichotomy first second with smaller | same | larger
        · exact classify cubic quadratic higherPowers firstBase smaller secondPower firstRep secondRep
        · subst second
          have eq := Nat.pow_right_injective firstBase (firstRep.symm.trans secondRep)
          exact (distinct (by rw [eq])).elim
        · exact classify cubic quadratic higherPowers secondBase larger firstPower secondRep firstRep
  · exact listed

end OMA.R_oeis_a057896_R1
