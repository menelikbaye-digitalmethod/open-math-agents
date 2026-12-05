import OMAStatements.S_mo_390459

namespace QuadraticPowerDisproof

structure Form where
  first : ℤ
  cross : ℤ
  last : ℤ
  linear : ℤ
  other : ℤ

def Form.eval (form : Form) (horizontal vertical : ℤ) : ℤ :=
  form.first * horizontal ^ 2 + 2 * form.cross * horizontal * vertical + form.last * vertical ^ 2 +
    form.linear * horizontal + form.other * vertical

structure Universal (form : Form) : Prop where
  nonnegative : ∀ horizontal vertical, 0 ≤ form.eval horizontal vertical
  evenValue : ∀ horizontal vertical, Even (form.eval horizontal vertical)
  covers : ∀ target : ℕ, 0 < target → ∃ (horizontal vertical : ℤ) (exponent : ℕ),
    form.eval horizontal vertical + 2 * (2 : ℤ) ^ exponent = 2 * target

theorem integer_form (assumption : type_of% @OMA.S_mo_390459.main) :
    ∃ form : Form, Universal form ∧ (form.first ≠ 0 ∨ form.cross ≠ 0 ∨ form.last ≠ 0) := by
  obtain ⟨first, cross, last, linear, other, constant, quadratic, integer, coverage⟩ := assumption
  let expression (horizontal vertical : ℤ) : ℚ := first * horizontal ^ 2 + cross * horizontal * vertical +
    last * vertical ^ 2 + linear * horizontal + other * vertical + constant
  have lattice (horizontal vertical : ℤ) : 0 ≤ expression horizontal vertical := by
    obtain ⟨value, equal⟩ := integer horizontal vertical
    change expression horizontal vertical = value at equal
    have positive := (coverage (value + 1)).2 ⟨horizontal, vertical, 0, by
      change expression horizontal vertical + (2 : ℚ) ^ 0 = ((value + 1 : ℤ) : ℚ)
      simp [equal]⟩
    rw [equal]
    exact_mod_cast (by omega : 0 ≤ value)
  obtain ⟨originX, originY, initial, origin_eq⟩ := (coverage 1).1 (by decide)
  change expression originX originY + (2 : ℚ) ^ initial = 1 at origin_eq
  have zero : expression originX originY = 0 := by
    have unit : 1 ≤ (2 : ℚ) ^ initial := one_le_pow₀ (by norm_num)
    linarith [lattice originX originY]
  obtain ⟨east, east_eq⟩ := integer (originX + 1) originY
  obtain ⟨west, west_eq⟩ := integer (originX - 1) originY
  obtain ⟨north, north_eq⟩ := integer originX (originY + 1)
  obtain ⟨south, south_eq⟩ := integer originX (originY - 1)
  obtain ⟨corner, corner_eq⟩ := integer (originX + 1) (originY + 1)
  let form : Form := ⟨east + west, corner - east - north, north + south, east - west, north - south⟩
  dsimp [expression] at zero
  push_cast at east_eq west_eq north_eq south_eq corner_eq
  have first_coeff : (form.first : ℚ) = 2 * first := by
    dsimp [form]; push_cast; linear_combination -east_eq - west_eq + 2 * zero
  have cross_coeff : (form.cross : ℚ) = cross := by
    dsimp [form]; push_cast; linear_combination -corner_eq + east_eq + north_eq - zero
  have last_coeff : (form.last : ℚ) = 2 * last := by
    dsimp [form]; push_cast; linear_combination -north_eq - south_eq + 2 * zero
  have translation (horizontal vertical : ℤ) :
      (form.eval horizontal vertical : ℚ) = 2 * expression (originX + horizontal) (originY + vertical) := by
    dsimp [Form.eval, form, expression]
    push_cast
    rw [← east_eq, ← west_eq, ← north_eq, ← south_eq, ← corner_eq]
    linear_combination 2 * ((horizontal : ℚ) ^ 2 - horizontal * vertical + (vertical : ℚ) ^ 2 - 1) * zero
  refine ⟨form, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro horizontal vertical
    have nonneg : 0 ≤ (form.eval horizontal vertical : ℚ) := by
      rw [translation]; exact mul_nonneg (by norm_num) (lattice _ _)
    exact_mod_cast nonneg
  · intro horizontal vertical
    obtain ⟨value, equal⟩ := integer (originX + horizontal) (originY + vertical)
    change expression _ _ = value at equal
    refine ⟨value, ?_⟩
    have casted : (form.eval horizontal vertical : ℚ) = (value : ℚ) + value := by
      rw [translation, equal]; ring
    exact_mod_cast casted
  · intro target positive
    obtain ⟨oldX, oldY, exponent, represented⟩ := (coverage (target : ℤ)).1 (by exact_mod_cast positive)
    change expression oldX oldY + (2 : ℚ) ^ exponent = ((target : ℤ) : ℚ) at represented
    refine ⟨oldX - originX, oldY - originY, exponent, ?_⟩
    have casted : (form.eval (oldX - originX) (oldY - originY) : ℚ) + 2 * (2 : ℚ) ^ exponent =
        2 * (target : ℚ) := by
      rw [translation, show originX + (oldX - originX) = oldX by omega,
        show originY + (oldY - originY) = oldY by omega]
      push_cast at represented
      linear_combination 2 * represented
    exact_mod_cast casted
  · by_contra! all_zero
    rcases all_zero with ⟨both, mixed, final⟩
    rw [both] at first_coeff
    rw [mixed] at cross_coeff
    rw [final] at last_coeff
    rcases quadratic with not_first | not_cross | not_last <;> apply_assumption <;> norm_num at * <;> linarith

theorem pullback {old new : Form} (valid : Universal old) (change : ℤ → ℤ → ℤ × ℤ)
    (evaluates : ∀ horizontal vertical, new.eval horizontal vertical =
      old.eval (change horizontal vertical).1 (change horizontal vertical).2)
    (onto : ∀ horizontal vertical, ∃ first second, change first second = (horizontal,vertical)) :
    Universal new := by
  refine ⟨fun horizontal vertical => by rw [evaluates]; exact valid.nonnegative _ _,
    fun horizontal vertical => by rw [evaluates]; exact valid.evenValue _ _, ?_⟩
  intro target positive
  obtain ⟨horizontal, vertical, exponent, witnesses⟩ := valid.covers target positive
  obtain ⟨first, second, preimage⟩ := onto horizontal vertical
  exact ⟨first, second, exponent, by simpa only [evaluates, preimage] using witnesses⟩

def Form.swap (form : Form) : Form := ⟨form.last, form.cross, form.first, form.other, form.linear⟩

theorem swap_universal {form : Form} (valid : Universal form) : Universal form.swap := by
  apply pullback valid (fun horizontal vertical => (vertical,horizontal))
  · intro horizontal vertical; dsimp [Form.swap, Form.eval]; ring
  · intro horizontal vertical; exact ⟨vertical, horizontal, rfl⟩

def Form.shear (form : Form) (shift : ℤ) : Form :=
  ⟨form.first, form.cross - form.first * shift,
    form.first * shift ^ 2 - 2 * form.cross * shift + form.last,
    form.linear, form.other - form.linear * shift⟩

theorem shear_universal {form : Form} (valid : Universal form) (shift : ℤ) :
    Universal (form.shear shift) := by
  apply pullback valid (fun horizontal vertical => (horizontal - shift * vertical, vertical))
  · intro horizontal vertical; dsimp [Form.shear, Form.eval]; ring
  · intro horizontal vertical; exact ⟨horizontal + shift * vertical, vertical, by simp⟩

theorem axes {form : Form} (valid : Universal form) :
    -form.first ≤ form.linear ∧ form.linear ≤ form.first ∧
    -form.last ≤ form.other ∧ form.other ≤ form.last := by
  have east := valid.nonnegative 1 0
  have west := valid.nonnegative (-1) 0
  have north := valid.nonnegative 0 1
  have south := valid.nonnegative 0 (-1)
  simp [Form.eval] at east west north south
  omega

theorem homogeneous_nonnegative {form : Form} (valid : Universal form) (horizontal vertical : ℤ) :
    0 ≤ form.first * horizontal ^ 2 + 2 * form.cross * horizontal * vertical + form.last * vertical ^ 2 := by
  have direct := valid.nonnegative horizontal vertical
  have reverse := valid.nonnegative (-horizontal) (-vertical)
  dsimp [Form.eval] at direct reverse
  nlinarith only [direct, reverse]

theorem flat_cross {form : Form} (valid : Universal form) (flat : form.last = 0) : form.cross = 0 := by
  have axis := axes valid
  have first_nonneg : 0 ≤ form.first := by omega
  have direct := homogeneous_nonnegative valid 1 (-(form.first+1))
  have reverse := homogeneous_nonnegative valid 1 (form.first+1)
  rw [flat] at direct reverse
  rcases lt_trichotomy form.cross 0 with negative | zero | positive
  · nlinarith [mul_nonneg first_nonneg (by omega : 0 ≤ -form.cross-1)]
  · exact zero
  · nlinarith [mul_nonneg first_nonneg (by omega : 0 ≤ form.cross-1)]

theorem ordered_from (height : ℕ) : ∀ form : Form, Universal form → 0 < form.first →
    form.first.toNat = height → ∃ reduced : Form, Universal reduced ∧
      0 < reduced.first ∧ reduced.first ≤ reduced.last ∧
      -reduced.first ≤ 2 * reduced.cross ∧ 2 * reduced.cross ≤ reduced.first := by
  induction height using Nat.strong_induction_on with
  | h height descent =>
    intro form valid positive size
    let shift := (form.cross + form.first / 2) / form.first
    let next := form.shear shift
    have valid_next : Universal next := shear_universal valid shift
    have centered : -next.first ≤ 2 * next.cross ∧ 2 * next.cross ≤ next.first := by
      have remainder := Int.emod_add_mul_ediv (form.cross + form.first / 2) form.first
      have lower := Int.emod_nonneg (form.cross + form.first / 2) (ne_of_gt positive)
      have upper := Int.emod_lt_of_pos (form.cross + form.first / 2) positive
      dsimp [next, Form.shear, shift]; omega
    have still : next.first = form.first := rfl
    by_cases order : next.first ≤ next.last
    · exact ⟨next, valid_next, still ▸ positive, order, centered⟩
    · have bounds := axes valid_next
      by_cases flat : next.last = 0
      · have mixed := flat_cross valid_next flat
        have linear_zero : next.other = 0 := by omega
        let thick : Form := ⟨next.first, 0, 2*next.first, next.linear, 0⟩
        have value (horizontal vertical : ℤ) : thick.eval horizontal vertical =
            next.eval horizontal 0 + 2*next.first*vertical^2 := by dsimp [thick,Form.eval]; ring
        have valid_thick : Universal thick := by
          refine ⟨?_, ?_, ?_⟩
          · intro horizontal vertical
            rw [value]; exact add_nonneg (valid_next.nonnegative _ _)
              (mul_nonneg (by omega) (sq_nonneg _))
          · intro horizontal vertical
            obtain ⟨half, twice⟩ := valid_next.evenValue horizontal 0
            exact ⟨half+next.first*vertical^2, by rw [value,twice]; ring⟩
          · intro target pos
            obtain ⟨horizontal,vertical,exponent,rep⟩ := valid_next.covers target pos
            refine ⟨horizontal, 0, exponent, ?_⟩
            simpa [Form.eval,thick,flat,mixed,linear_zero] using rep
        exact ⟨thick, valid_thick, by dsimp [thick]; omega, by dsimp [thick]; omega,
          by dsimp [thick]; omega, by dsimp [thick]; omega⟩
      · have other_pos : 0 < next.last := by omega
        exact descent next.last.toNat (by omega) next.swap (swap_universal valid_next) other_pos rfl

theorem ordered_form (assumption : type_of% @OMA.S_mo_390459.main) :
    ∃ reduced : Form, Universal reduced ∧ 0 < reduced.first ∧ reduced.first ≤ reduced.last ∧
      -reduced.first ≤ 2*reduced.cross ∧ 2*reduced.cross ≤ reduced.first := by
  obtain ⟨form, valid, nonzero⟩ := integer_form assumption
  have bounds := axes valid
  by_cases pos : 0 < form.first
  · exact ordered_from _ form valid pos rfl
  · have other_pos : 0 < form.last := by
      by_contra! failed
      have zero : form.last = 0 := by omega
      have cross := flat_cross valid zero
      rcases nonzero with first | mixed | last <;> omega
    exact ordered_from _ form.swap (swap_universal valid) other_pos rfl

def Form.determinant (form : Form) := form.first * form.last - form.cross ^ 2

def Form.quad (form : Form) (horizontal vertical : ℤ) :=
  form.first * horizontal ^ 2 + 2 * form.cross * horizontal * vertical + form.last * vertical ^ 2

def canonical (first cross last slope base : ℤ) : Form :=
  ⟨first,cross,last,first-2*slope,last-2*base⟩

def Form.orient (form : Form) (horizontal vertical : ℤ) : Form :=
  ⟨form.first,horizontal*vertical*form.cross,form.last,horizontal*form.linear,vertical*form.other⟩

theorem orient_universal {form : Form} (valid : Universal form) {sx sy : ℤ}
    (hx : sx^2=1) (hy : sy^2=1) : Universal (form.orient sx sy) := by
  apply pullback valid (fun horizontal vertical => (sx*horizontal,sy*vertical))
  · intro horizontal vertical
    dsimp [Form.orient,Form.eval]
    linear_combination (-form.first*horizontal^2)*hx + (-form.last*vertical^2)*hy
  · intro horizontal vertical
    refine ⟨sx*horizontal,sy*vertical,Prod.ext ?_ ?_⟩
    · dsimp; linear_combination horizontal*hx
    · dsimp; linear_combination vertical*hy

theorem canonical_form (assumption : type_of% @OMA.S_mo_390459.main) :
    ∃ first cross last slope base : ℤ, Universal (canonical first cross last slope base) ∧
    0 < first ∧ first ≤ last ∧ -first ≤ 2*cross ∧ 2*cross ≤ first ∧
    0 ≤ slope ∧ 2*slope ≤ first ∧ 0 ≤ base ∧ 2*base ≤ last := by
  obtain ⟨form, valid, positive, order, lo, hi⟩ := ordered_form assumption
  let sx : ℤ := if form.linear < 0 then -1 else 1
  let sy : ℤ := if form.other < 0 then -1 else 1
  let changed := form.orient sx sy
  have changed_valid : Universal changed := orient_universal valid
    (by dsimp [sx]; split <;> norm_num) (by dsimp [sy]; split <;> norm_num)
  have changed_bounds := axes changed_valid
  have lin_pos : 0 ≤ changed.linear := by dsimp [changed,Form.orient,sx]; split <;> simp <;> omega
  have other_pos : 0 ≤ changed.other := by dsimp [changed,Form.orient,sy]; split <;> simp <;> omega
  have first_eq : changed.first = form.first := rfl
  have last_eq : changed.last = form.last := rfl
  have cross_bounds : -changed.first ≤ 2*changed.cross ∧ 2*changed.cross ≤ changed.first := by
    dsimp [changed,Form.orient,sx,sy]; split <;> split <;> simp <;> omega
  obtain ⟨halfX, parityX⟩ := changed_valid.evenValue 1 0
  obtain ⟨halfY, parityY⟩ := changed_valid.evenValue 0 1
  simp [Form.eval] at parityX parityY
  let slope := (changed.first-changed.linear)/2
  let base := (changed.last-changed.other)/2
  have lin : changed.first-2*slope=changed.linear := by dsimp [slope]; omega
  have alt : changed.last-2*base=changed.other := by dsimp [base]; omega
  have equal : canonical changed.first changed.cross changed.last slope base = changed := by
    dsimp only [canonical]; rw [lin,alt]
  exact ⟨changed.first,changed.cross,changed.last,slope,base,equal ▸ changed_valid,by omega,by omega,
    cross_bounds.1,cross_bounds.2,by omega,by omega,by omega,by omega⟩

theorem midpoint_bounds {form : Form} (valid : Universal form) (positive : 0 < form.first)
    (order : form.first ≤ form.last) (upper_cross : 2*form.cross ≤ form.first)
    {left low right high threshold : ℤ} (first : form.eval left low ≤ 2*threshold)
    (second : form.eval right high ≤ 2*threshold) :
    form.quad (left-right) (low-high) ≤ 8*threshold + 2*form.first + form.last ∧
    (low = high → form.first * (left-right)^2 ≤ 8*threshold + form.first) := by
  let middleX := (left+right)/2
  let middleY := (low+high)/2
  have balance : form.quad (left-right) (low-high) =
      2*(form.eval left low + form.eval right high - form.eval middleX middleY -
        form.eval (left+right-middleX) (low+high-middleY)) +
      form.quad (left+right-2*middleX) (low+high-2*middleY) := by
    dsimp only [Form.quad,Form.eval]; ring
  have xmod : left+right-2*middleX = (left+right)%2 := by dsimp [middleX]; omega
  have ymod : low+high-2*middleY = (low+high)%2 := by dsimp [middleY]; omega
  rw [xmod,ymod] at balance
  have xcases : (left+right)%2 = 0 ∨ (left+right)%2 = 1 := by omega
  have ycases : (low+high)%2 = 0 ∨ (low+high)%2 = 1 := by omega
  have center := valid.nonnegative middleX middleY
  have opposite := valid.nonnegative (left+right-middleX) (low+high-middleY)
  have bound : form.quad ((left+right)%2) ((low+high)%2) ≤ 2*form.first+form.last := by
    rcases xcases with hx | hx <;> rcases ycases with hy | hy <;> simp [Form.quad,hx,hy] <;> omega
  refine ⟨by linarith only [balance,bound,first,second,center,opposite],?_⟩
  intro same
  have same_mod : (low+high)%2 = 0 := by omega
  have row_bound : form.quad ((left+right)%2) ((low+high)%2) ≤ form.first := by
    rcases xcases with hx | hx <;> simp [Form.quad,hx,same_mod] <;> omega
  have lhs : form.quad (left-right) (low-high) = form.first*(left-right)^2 := by simp [Form.quad,same]
  linarith only [balance,lhs,row_bound,first,second,center,opposite]

theorem vertical_bound {form : Form} (positive : 0 < form.first) (order : form.first ≤ form.last)
    (low : -form.first ≤ 2*form.cross) (high : 2*form.cross ≤ form.first) (horizontal vertical : ℤ) :
    3 * form.last * vertical ^ 2 ≤ 4 * form.quad horizontal vertical := by
  have bounds := mul_nonneg (show 0 ≤ form.first-2*form.cross by omega)
    (show 0 ≤ form.first+2*form.cross by omega)
  have area := mul_nonneg positive.le (sub_nonneg.mpr order)
  have det : 0 ≤ form.first*form.last - 4*form.cross^2 := by nlinarith only [bounds,area]
  have weighted := mul_nonneg det (sq_nonneg vertical)
  have identity : form.first * (4*form.quad horizontal vertical - 3*form.last*vertical^2) =
      4*(form.first*horizontal+form.cross*vertical)^2 + (form.first*form.last-4*form.cross^2)*vertical^2 := by
    dsimp [Form.quad]; ring
  by_contra! wrong
  have opposite := mul_neg_of_pos_of_neg positive (sub_neg.mpr wrong)
  linarith only [identity,opposite,weighted,sq_nonneg (form.first*horizontal+form.cross*vertical)]

theorem first_bound {form : Form} (valid : Universal form) (positive : 0 < form.first)
    (order : form.first ≤ form.last) (lo : -form.first ≤ 2*form.cross) (hi : 2*form.cross ≤ form.first) :
    form.first ≤ 84 := by
  classical
  by_contra! large
  choose horizontal vertical exponent witness using fun index : Fin 85 => valid.covers (index.val+1) (by omega)
  have range (index : Fin 85) : (index.val : ℤ) ≤ 84 := by exact_mod_cast (by omega : index.val ≤ 84)
  have small (index : Fin 85) : form.eval (horizontal index) (vertical index) ≤ 2*84 := by
    have rep := witness index
    push_cast at rep
    have unit : 1 ≤ (2 : ℤ)^(exponent index) := one_le_pow₀ (by decide)
    linarith [range index]
  have exp_bound (index : Fin 85) : exponent index < 7 := by
    by_contra! not_small
    have lower : (2 : ℤ)^7 ≤ (2 : ℤ)^(exponent index) := pow_le_pow_right₀ (by decide) not_small
    norm_num at lower
    have rep := witness index
    push_cast at rep
    linarith [range index,valid.nonnegative (horizontal index) (vertical index)]
  let encode (index : Fin 85) : ZMod 3 × ZMod 4 × Fin 7 :=
    (horizontal index,vertical index,⟨exponent index,exp_bound index⟩)
  have injective : Function.Injective encode := by
    intro left right equal
    have xmod := (ZMod.intCast_eq_intCast_iff' _ _ 3).mp (congrArg Prod.fst equal)
    have ymod := (ZMod.intCast_eq_intCast_iff' _ _ 4).mp (congrArg (fun code => code.2.1) equal)
    have k_eq : exponent left = exponent right := congrArg (fun code => code.2.2.val) equal
    have midpoint := midpoint_bounds valid positive order hi (small left) (small right)
    have vertical_cap := vertical_bound positive order lo hi (horizontal left-horizontal right)
      (vertical left-vertical right)
    have shortY : (vertical left-vertical right)^2 < 16 := by
      by_contra! wide
      have scaled := mul_nonneg (show 0 ≤ form.last by omega) (sub_nonneg.mpr wide)
      nlinarith only [scaled,vertical_cap,midpoint.1,large,order]
    have dy0 : -4 < vertical left-vertical right := by nlinarith [sq_nonneg (vertical left-vertical right+4)]
    have dy1 : vertical left-vertical right < 4 := by nlinarith [sq_nonneg (vertical left-vertical right-4)]
    have sameY : vertical left = vertical right := by omega
    have row := midpoint.2 sameY
    have shortX : (horizontal left-horizontal right)^2 < 9 := by
      by_contra! wide
      have scaled := mul_nonneg positive.le (sub_nonneg.mpr wide)
      nlinarith only [scaled,row,large]
    have dx0 : -3 < horizontal left-horizontal right := by nlinarith [sq_nonneg (horizontal left-horizontal right+3)]
    have dx1 : horizontal left-horizontal right < 3 := by nlinarith [sq_nonneg (horizontal left-horizontal right-3)]
    have sameX : horizontal left = horizontal right := by omega
    have left_w := witness left
    have right_w := witness right
    rw [sameX,sameY,k_eq] at left_w
    push_cast at left_w right_w
    apply Fin.ext
    omega
  have card := Fintype.card_le_of_injective encode injective
  norm_num [Fintype.card_prod,ZMod.card] at card

def Form.normValue (form : Form) (twiceValue : ℤ) := form.first *
  (4 * form.determinant * twiceValue + form.last * form.linear ^ 2 -
    2 * form.cross * form.linear * form.other + form.first * form.other ^ 2)

theorem ordinate_cap {form : Form} (valid : Universal form) (positive : 0 < form.first)
    (order : form.first ≤ form.last) (lo : -form.first ≤ 2*form.cross) (hi : 2*form.cross ≤ form.first)
    {horizontal vertical : ℤ} (threshold : ℕ) (bounded : form.eval horizontal vertical ≤ 2*threshold) :
    vertical.natAbs ≤ Nat.sqrt ((32*threshold+12*form.last.toNat)/(3*form.last.toNat)) := by
  have origin : form.eval 0 0 ≤ 2*(threshold : ℤ) := by simp [Form.eval]
  have midpoint := (midpoint_bounds valid positive order hi bounded origin).1
  simp only [sub_zero] at midpoint
  have vertical_low := vertical_bound positive order lo hi horizontal vertical
  have cap : 3*form.last*(vertical*vertical) ≤ 32*(threshold : ℤ)+12*form.last := by
    nlinarith only [midpoint,vertical_low,order]
  have last_nat : (form.last.toNat : ℤ) = form.last := Int.toNat_of_nonneg (by omega)
  apply Nat.le_sqrt.mpr
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 3*form.last.toNat)).mpr
  zify
  push_cast
  rw [last_nat,abs_mul_abs_self]
  linarith only [cap]

theorem abscissa_cap {form : Form} (valid : Universal form) (positive : 0 < form.first)
    (lo : -form.first ≤ 2*form.cross) (hi : 2*form.cross ≤ form.first)
    {horizontal vertical : ℤ} (threshold : ℕ) (bounded : form.eval horizontal vertical ≤ 2*threshold) :
    horizontal.natAbs ≤ vertical.natAbs+1+Nat.sqrt ((2*threshold)/form.first.toNat) := by
  let radius : ℤ := |vertical|+1
  have radius_pos : 0 ≤ radius := by dsimp [radius]; positivity
  have product_cap : |2*form.cross*vertical| ≤ form.first*|vertical| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨lo,hi⟩) (abs_nonneg _)
  have product_bounds := abs_le.mp product_cap
  have axis := axes valid
  have coefficient : -(form.first*radius) ≤ 2*form.cross*vertical+form.linear ∧
      2*form.cross*vertical+form.linear ≤ form.first*radius := by dsimp [radius]; constructor <;> nlinarith
  have nat_first : (form.first.toNat : ℤ) = form.first := Int.toNat_of_nonneg positive.le
  have radius_eq : ((vertical.natAbs+1 : ℕ) : ℤ) = radius := by simp [radius]
  by_cases near : horizontal.natAbs ≤ vertical.natAbs+1
  · omega
  · have dist : 0 ≤ |horizontal|-radius := by rw [← Int.natCast_natAbs,← radius_eq]; omega
    have sq_bound : form.first*(|horizontal|-radius)^2 ≤ 2*(threshold : ℤ) := by
      by_cases side : 0 ≤ horizontal
      · rw [abs_of_nonneg side] at dist ⊢
        have nonneg := valid.nonnegative radius vertical
        have slack := mul_nonneg dist (show 0 ≤ 2*form.first*radius+(2*form.cross*vertical+form.linear) by
          nlinarith only [coefficient.1,mul_nonneg positive.le radius_pos])
        dsimp [Form.eval] at bounded nonneg
        nlinarith only [slack,bounded,nonneg]
      · rw [abs_of_neg (lt_of_not_ge side)] at dist ⊢
        have nonneg := valid.nonnegative (-radius) vertical
        have slack := mul_nonneg dist (show 0 ≤ 2*form.first*radius-(2*form.cross*vertical+form.linear) by
          nlinarith only [coefficient.2,mul_nonneg positive.le radius_pos])
        dsimp [Form.eval] at bounded nonneg
        nlinarith only [slack,bounded,nonneg]
    have answer : horizontal.natAbs-(vertical.natAbs+1) ≤ Nat.sqrt ((2*threshold)/form.first.toNat) := by
      apply Nat.le_sqrt.mpr
      apply (Nat.le_div_iff_mul_le (by omega : 0 < form.first.toNat)).mpr
      zify [show vertical.natAbs+1 ≤ horizontal.natAbs by omega]
      push_cast
      rw [nat_first]
      dsimp [radius] at sq_bound
      nlinarith only [sq_bound]
    omega

theorem norm_identity (form : Form) (horizontal vertical : ℤ) :
    form.normValue (form.eval horizontal vertical) =
      (2 * form.determinant * vertical + form.first * form.other - form.cross * form.linear) ^ 2 -
      (-form.determinant) * (2 * form.first * horizontal + 2 * form.cross * vertical + form.linear) ^ 2 := by
  dsimp [Form.normValue,Form.eval,Form.determinant]; ring

theorem inert_excludes {form : Form} {twiceValue : ℤ} {prime : ℕ} (primality : prime.Prime)
    (inert : jacobiSym (-form.determinant) prime = -1)
    (once : (prime : ℤ) ∣ form.normValue twiceValue)
    (not_twice : ¬ (prime : ℤ) ^ 2 ∣ form.normValue twiceValue)
    {horizontal vertical : ℤ} (represented : form.eval horizontal vertical = twiceValue) : False := by
  let : Fact prime.Prime := ⟨primality⟩
  rw [← represented, norm_identity] at once not_twice
  obtain ⟨⟨first, first_eq⟩, ⟨second, second_eq⟩⟩ := jacobiSym.prime_dvd_of_eq_neg_one inert once
  apply not_twice
  refine ⟨first ^ 2 - (-form.determinant) * second ^ 2, ?_⟩
  rw [first_eq, second_eq]; ring

def PrimeObstruction (form : Form) (number exponent prime : ℕ) : Prop :=
  prime.Prime ∧ jacobiSym (-form.determinant) prime = -1 ∧
  (prime : ℤ) ∣ form.normValue (2 * (number : ℤ) - 2 * (2 : ℤ) ^ exponent) ∧
  ¬ (prime : ℤ) ^ 2 ∣ form.normValue (2 * (number : ℤ) - 2 * (2 : ℤ) ^ exponent)

theorem reject_by_primes (form : Form) (number : ℕ) (primes : List ℕ)
    (positive : 0 < number) (upper : number < 2 ^ primes.length)
    (certified : ∀ exponent : Fin primes.length, PrimeObstruction form number exponent primes[exponent.val]) :
    ¬ Universal form := by
  intro valid
  obtain ⟨horizontal, vertical, exponent, represented⟩ := valid.covers number positive
  have size : (2 : ℤ) ^ exponent ≤ (number : ℤ) := by linarith [valid.nonnegative horizontal vertical]
  have index : exponent < primes.length := by
    by_contra! greater
    have order : (2 : ℕ) ^ primes.length ≤ 2 ^ exponent := pow_le_pow_right₀ (by decide) greater
    have small : (2 : ℕ)^exponent ≤ number := by exact_mod_cast size
    omega
  obtain ⟨primality, inert, once, twice⟩ := certified ⟨exponent,index⟩
  exact inert_excludes primality inert once twice (by linarith only [represented] :
    form.eval horizontal vertical = 2 * (number : ℤ) - 2 * (2 : ℤ) ^ exponent)

theorem sun_candidate_fails : ¬ Universal ⟨3,0,7,1,1⟩ := by
  apply reject_by_primes _ 8557169401
    [73,79,13,127,487,12491,29,1997,47791,73,127,59,557,53,13,9973,227,127,73,349,181,5507,3947,26591,
     127,4159,13,73,61,10627,149,127,1153] (by decide) (by decide)
  intro exponent
  fin_cases exponent <;> norm_num [PrimeObstruction, Form.normValue, Form.determinant, List.getElem_cons_succ]

def modularPower (base : ℤ) (prime : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 1 % (prime : ℤ)
  | fuel+1, exponent => if exponent = 0 then 1 % (prime : ℤ) else
    let half := modularPower base prime fuel (exponent/2)
    (half*half*(if exponent%2 = 0 then 1 else base)) % (prime : ℤ)

theorem modularPower_cast (base : ℤ) (prime fuel exponent : ℕ) (size : exponent < 2^fuel) :
    (modularPower base prime fuel exponent : ZMod prime) = (base : ZMod prime)^exponent := by
  induction fuel generalizing exponent with
  | zero =>
    have eq : exponent=0 := by simpa using size
    subst exponent
    simp [modularPower,ZMod.intCast_mod]
  | succ fuel induct =>
    rw [pow_succ] at size
    by_cases zero : exponent=0
    · subst exponent; simp [modularPower,ZMod.intCast_mod]
    · have smaller : exponent/2 < 2^fuel := by omega
      simp only [modularPower,if_neg zero,ZMod.intCast_mod,Int.cast_mul,induct _ smaller]
      split
      · rename_i even
        have eq : exponent/2+exponent/2=exponent := by omega
        simp [← pow_add,eq]
      · rename_i odd
        have eq : exponent/2+exponent/2+1=exponent := by omega
        rw [← pow_add,← pow_succ,eq]

def smallPrime (prime : ℕ) : Bool := decide (2 ≤ prime) &&
  (List.range (prime.sqrt-1)).all (fun offset => decide (prime%(offset+2) ≠ 0))

theorem smallPrime_sound {prime : ℕ} (checked : smallPrime prime = true) : prime.Prime := by
  simp only [smallPrime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at checked
  refine Nat.prime_def_le_sqrt.mpr ⟨checked.1,?_⟩
  intro divisor lower upper divides
  have blocked := checked.2 (divisor-2) (List.mem_range.mpr (by omega))
  rw [show divisor-2+2=divisor by omega] at blocked
  exact blocked (Nat.mod_eq_zero_of_dvd divides)

def testedPrime (form : Form) (number exponent prime : ℕ) : Bool :=
  let residue := modularPower (-form.determinant) prime 32 (prime/2)
  let norm := form.normValue (2*(number : ℤ)-2*(2 : ℤ)^exponent)
  decide (smallPrime prime = true ∧ 0 < prime/2 ∧ 2*(prime/2)=prime-1 ∧ prime/2<2^32 ∧
    residue % (prime : ℤ) ≠ 0 % (prime : ℤ) ∧ residue % (prime : ℤ) ≠ 1 % (prime : ℤ) ∧
    norm % (prime : ℤ) = 0 ∧ norm % ((prime : ℤ)^2) ≠ 0)

theorem testedPrime_sound {form : Form} {number exponent prime : ℕ}
    (tested : testedPrime form number exponent prime = true) : PrimeObstruction form number exponent prime := by
  obtain ⟨test, positive, parity, size, not_zero, not_one, divides, not_divides⟩ := of_decide_eq_true tested
  have primality := smallPrime_sound test
  let : Fact prime.Prime := ⟨primality⟩
  refine ⟨primality, ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr ?_, Int.dvd_of_emod_eq_zero divides,
    fun repeated => not_divides (Int.emod_eq_zero_of_dvd repeated)⟩
  rintro ⟨root, square⟩
  have casted := modularPower_cast (-form.determinant) prime 32 (prime/2) size
  rw [square,← sq,← pow_mul,parity] at casted
  by_cases zero : root=0
  · subst root
    have nonzero : prime-1 ≠ 0 := by omega
    rw [zero_pow nonzero] at casted
    apply not_zero
    exact (ZMod.intCast_eq_intCast_iff' _ 0 prime).mp (by simpa only [Int.cast_zero] using casted)
  · rw [ZMod.pow_card_sub_one_eq_one zero] at casted
    apply not_one
    exact (ZMod.intCast_eq_intCast_iff' _ 1 prime).mp (by simpa only [Int.cast_one] using casted)

def signedRange (radius : ℕ) : List ℤ := (List.range (2*radius+1)).map (fun index : ℕ => (index : ℤ)-(radius : ℤ))

theorem in_signed_range {coord : ℤ} {radius : ℕ} (bound : coord.natAbs ≤ radius) : coord ∈ signedRange radius := by
  have absolute : |coord| ≤ (radius : ℤ) := by
    simpa only [Int.natCast_natAbs] using (show (coord.natAbs : ℤ) ≤ radius by exact_mod_cast bound)
  have limits := abs_le.mp absolute
  change coord ∈ (List.range (2*radius+1)).map (fun index : ℕ => (index : ℤ)-radius)
  apply List.mem_map.mpr
  refine ⟨(coord+radius).toNat,?_,?_⟩
  · apply List.mem_range.mpr; omega
  · omega

def rowPossible (form : Form) (remaining : ℕ) (ordinate : ℤ) : Bool :=
  let linear := 2*form.cross*ordinate+form.linear
  let disc := linear^2-4*form.first*(form.last*ordinate^2+form.other*ordinate-2*(remaining : ℤ))
  let root : ℤ := Nat.sqrt disc.toNat
  decide (root^2=disc ∧ ((root-linear)%(2*form.first)=0 ∨ (-root-linear)%(2*form.first)=0))

theorem square_root_integer (term : ℤ) : (Nat.sqrt (term^2).toNat : ℤ) = |term| := by
  have sq_nat : (term^2).toNat = term.natAbs*term.natAbs := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (sq_nonneg _),Int.natAbs_mul_self,pow_two]
  rw [sq_nat,Nat.sqrt_eq,Int.natCast_natAbs]

theorem rowPossible_sound {form : Form} {remaining : ℕ} {horizontal vertical : ℤ}
    (hit : form.eval horizontal vertical = 2*(remaining : ℤ)) : rowPossible form remaining vertical = true := by
  let linear := 2*form.cross*vertical+form.linear
  let root := 2*form.first*horizontal+linear
  have discriminant : linear^2-4*form.first*(form.last*vertical^2+form.other*vertical-2*(remaining : ℤ)) =
      root^2 := by dsimp [linear,root,Form.eval] at *; linear_combination (-4*form.first)*hit
  change decide (((Nat.sqrt (linear^2-4*form.first*(form.last*vertical^2+form.other*vertical-2*(remaining : ℤ))).toNat : ℤ)^2 = _)
    ∧ ((_ : ℤ)%(2*form.first)=0 ∨ (_ : ℤ)%(2*form.first)=0)) = true
  rw [discriminant,square_root_integer]
  apply decide_eq_true
  refine ⟨sq_abs _,?_⟩
  have divides : 2*form.first ∣ root-linear := ⟨horizontal,by dsimp [root];ring⟩
  by_cases side : 0 ≤ root
  · exact Or.inl (by rw [abs_of_nonneg side]; exact Int.emod_eq_zero_of_dvd divides)
  · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge side),neg_neg]; exact Int.emod_eq_zero_of_dvd divides)

def yRadius (last : ℤ) (threshold : ℕ) : ℕ := Nat.sqrt ((32*threshold+12*last.toNat)/(3*last.toNat))

def exponentBlocked (form : Form) (number exponent prime : ℕ) : Bool :=
  if prime = 0 then
    let remaining := number-2^exponent
    !(signedRange (yRadius form.last remaining)).any (rowPossible form remaining)
  else testedPrime form number exponent prime

def certificateOK (form : Form) (number : ℕ) (primes : List ℕ) : Bool :=
  decide (0 < number ∧ number < 2^primes.length) &&
    primes.zipIdx.all (fun entry => exponentBlocked form number entry.2 entry.1)

theorem certificate_excludes {form : Form} (positive : 0 < form.first) (order : form.first ≤ form.last)
    (lo : -form.first ≤ 2*form.cross) (hi : 2*form.cross ≤ form.first)
    {number : ℕ} {primes : List ℕ} (checked : certificateOK form number primes = true) : ¬ Universal form := by
  intro valid
  simp only [certificateOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at checked
  obtain ⟨horizontal,vertical,exponent,rep⟩ := valid.covers number checked.1.1
  have low_power : 2^exponent ≤ number := by
    exact_mod_cast (by linarith [valid.nonnegative horizontal vertical] : (2 : ℤ)^exponent ≤ number)
  have index : exponent < primes.length := by
    by_contra! greater
    have stronger : (2 : ℕ)^primes.length ≤ 2^exponent := pow_le_pow_right₀ (by decide) greater
    omega
  let prime := primes[exponent]
  have blocked := checked.2 (prime,exponent) (by
    apply List.mem_iff_getElem.mpr
    exact ⟨exponent,by simpa using index,by simp [prime]⟩)
  change exponentBlocked form number exponent prime = true at blocked
  by_cases fallback : prime=0
  · simp only [exponentBlocked,if_pos fallback,Bool.not_eq_true'] at blocked
    have equal : form.eval horizontal vertical = 2*(((number-2^exponent : ℕ) : ℤ)) := by
      push_cast [low_power]; linarith only [rep]
    have member := in_signed_range (ordinate_cap valid positive order lo hi (number-2^exponent) equal.le)
    have allowed := List.any_eq_true.mpr ⟨vertical,member,rowPossible_sound equal⟩
    exact Bool.noConfusion (allowed.symm.trans blocked)
  · simp only [exponentBlocked,if_neg fallback] at blocked
    obtain ⟨primality,inert,once,twice⟩ := testedPrime_sound blocked
    exact inert_excludes primality inert once twice (by linarith only [rep] :
      form.eval horizontal vertical = 2*(number : ℤ)-2*(2 : ℤ)^exponent)

def smallPowers : ℕ := 18446744078004584726

theorem small_power_bit {exponent : ℕ} (less : exponent < 7) : smallPowers.testBit (2^exponent) = true := by
  interval_cases exponent <;> decide

def bitUnion : List ℕ → ℕ
  | [] => 0
  | first::rest => first ||| bitUnion rest

theorem bitUnion_hits {values : List ℕ} {value index : ℕ} (member : value ∈ values)
    (hit : value.testBit index = true) : (bitUnion values).testBit index = true := by
  induction values with
  | nil => simp at member
  | cons head tail induct =>
    rw [bitUnion,Nat.testBit_or]
    rcases List.mem_cons.mp member with equal | contained
    · subst head; simp [hit]
    · simp [induct contained]

def lineSlope (last base ordinate : ℤ) := last*(ordinate+1)-2*base

def lineValue (first cross slope ordinate coefficient axis : ℤ) :=
  first*axis*(axis+1)+2*cross*axis*ordinate-2*slope*axis+ordinate*coefficient

theorem line_value_eq (first cross last slope base axis ordinate : ℤ) :
    lineValue first cross slope ordinate (lineSlope last base ordinate) axis =
      (canonical first cross last slope base).eval axis ordinate := by
  dsimp [lineValue,lineSlope,canonical,Form.eval]; ring

def xRadius (first ordinate : ℤ) (threshold : ℕ) := ordinate.natAbs+1+Nat.sqrt (2*threshold/first.toNat)

def shiftedBits (twiceValue : ℤ) : ℕ :=
  if 0 ≤ twiceValue ∧ twiceValue < 254 then smallPowers <<< (twiceValue/2).toNat else 0

def rowBits (first cross slope ordinate coefficient : ℤ) := bitUnion
  ((signedRange (xRadius first ordinate 127)).map (fun axis =>
    shiftedBits (lineValue first cross slope ordinate coefficient axis)))

theorem small_rep {form : Form} (valid : Universal form) {axis ordinate : ℤ} {exponent number : ℕ}
    (witness : form.eval axis ordinate + 2*(2 : ℤ)^exponent = 2*number) :
    2^exponent ≤ number ∧ form.eval axis ordinate = 2*(((number-2^exponent : ℕ) : ℤ)) := by
  have below : (2 : ℕ)^exponent ≤ number := by
    exact_mod_cast (by linarith [valid.nonnegative axis ordinate] : (2 : ℤ)^exponent ≤ number)
  refine ⟨below,?_⟩
  push_cast [below]; linarith only [witness]

theorem rowBits_hits {first cross last slope base axis ordinate : ℤ} {exponent number : ℕ}
    (valid : Universal (canonical first cross last slope base)) (pos : 0 < first)
    (lo : -first ≤ 2*cross) (hi : 2*cross ≤ first) (small : number ≤ 127)
    (witness : (canonical first cross last slope base).eval axis ordinate + 2*(2 : ℤ)^exponent = 2*number) :
    (rowBits first cross slope ordinate (lineSlope last base ordinate)).testBit number = true := by
  obtain ⟨power,equal⟩ := small_rep valid witness
  have exp_lt : exponent < 7 := by
    by_contra! large
    have bound : (2 : ℕ)^7 ≤ 2^exponent := pow_le_pow_right₀ (by decide) large
    norm_num at bound; omega
  have positive_power : 0 < (2 : ℕ)^exponent := by positivity
  have small_value : number-2^exponent < 127 := by omega
  have cap : (canonical first cross last slope base).eval axis ordinate ≤ 2*(127 : ℕ) := by
    rw [equal]; omega
  have member := in_signed_range (abscissa_cap valid pos lo hi 127 cap)
  apply bitUnion_hits (List.mem_map.mpr ⟨axis,member,rfl⟩)
  rw [line_value_eq,equal]
  have shift : shiftedBits (2*(((number-2^exponent : ℕ) : ℤ))) = smallPowers <<< (number-2^exponent) := by
    dsimp only [shiftedBits]
    rw [if_pos (by omega)]
    congr 1; omega
  rw [shift,Nat.testBit_shiftLeft,show number-(number-2^exponent)=2^exponent by omega,small_power_bit exp_lt]
  simp [show number ≥ number-2^exponent by omega]

def nextGap (mask : ℕ) : ℕ := ((List.range 62).find? (fun index => !mask.testBit (index+1))).getD 62 + 1

theorem radius_antitone {first last : ℤ} (pos : 0 < first) (order : first ≤ last) (threshold : ℕ) :
    yRadius last threshold ≤ yRadius first threshold := by
  have divide (size : ℕ) (positive : 0 < size) :
      (32*threshold+12*size)/(3*size) = 32*threshold/(3*size)+4 := by
    rw [show 12*size=3*size*4 by omega,Nat.add_mul_div_left _ _ (by omega)]
  dsimp [yRadius]
  apply Nat.sqrt_le_sqrt
  rw [divide _ (by omega),divide _ (by omega)]
  exact Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) 4

def trialLine (first cross slope : ℤ) (number exponent : ℕ) (axis ordinate : ℤ) : Option (ℤ × ℤ) :=
  let difference := 2*((number : ℤ)-(2 : ℤ)^exponent)-lineValue first cross slope ordinate 0 axis
  let coefficient := difference/ordinate
  if ordinate ≠ 0 ∧ (2 : ℕ)^exponent ≤ number ∧ difference%ordinate = 0 ∧
    ((0<ordinate ∧ first*ordinate ≤ coefficient) ∨ (ordinate<0 ∧ coefficient ≤ first*(ordinate+1)))
  then some (ordinate,coefficient) else none

def minCoefficient (first ordinate : ℤ) := if 0 < ordinate then first*ordinate else first*(ordinate+1)

def worthTrying (first cross slope axis ordinate : ℤ) (number : ℕ) :=
  decide (lineValue first cross slope ordinate (minCoefficient first ordinate) axis ≤ 2*(number : ℤ)-2)

def hitLines (first cross slope : ℤ) (number : ℕ) : List (ℤ × ℤ) :=
  ((signedRange (yRadius first number)).flatMap (fun ordinate =>
    if ordinate = 0 then [] else (signedRange (xRadius first ordinate number)).flatMap (fun axis =>
      if worthTrying first cross slope axis ordinate number then
        (List.range 6).filterMap (fun exponent => trialLine first cross slope number exponent axis ordinate)
      else []))).eraseDups

theorem representedLine {first cross last slope base axis ordinate : ℤ} {number exponent : ℕ}
    (valid : Universal (canonical first cross last slope base)) (pos : 0 < first) (order : first ≤ last)
    (lo : -first ≤ 2*cross) (hi : 2*cross ≤ first) (base_pos : 0 ≤ base) (base_max : 2*base ≤ last)
    (small : number ≤ 62) (nonzero : ordinate ≠ 0)
    (witness : (canonical first cross last slope base).eval axis ordinate + 2*(2 : ℤ)^exponent = 2*number) :
    ordinate ∈ signedRange (yRadius first number) ∧ axis ∈ signedRange (xRadius first ordinate number) ∧ exponent < 6 ∧
    worthTrying first cross slope axis ordinate number = true ∧
    trialLine first cross slope number exponent axis ordinate = some (ordinate,lineSlope last base ordinate) := by
  obtain ⟨power,equal⟩ := small_rep valid witness
  have bound : (canonical first cross last slope base).eval axis ordinate ≤ 2*number := by
    have nonneg : 0 ≤ (2 : ℤ)^exponent := by positivity
    linarith only [witness,nonneg]
  have exp_lt : exponent < 6 := by
    by_contra! large
    have at_least : (2 : ℕ)^6 ≤ 2^exponent := pow_le_pow_right₀ (by decide) large
    norm_num at at_least;omega
  have ymem := in_signed_range ((ordinate_cap valid pos order lo hi number bound).trans (radius_antitone pos order number))
  have xmem := in_signed_range (abscissa_cap valid pos lo hi number bound)
  have diff : 2*((number : ℤ)-(2 : ℤ)^exponent)-lineValue first cross slope ordinate 0 axis =
      ordinate*(lineSlope last base ordinate) := by
    dsimp [lineValue,lineSlope,canonical,Form.eval] at *; linear_combination -witness
  have left_or_right : (0<ordinate ∧ first*ordinate ≤ lineSlope last base ordinate) ∨
      (ordinate<0 ∧ lineSlope last base ordinate ≤ first*(ordinate+1)) := by
    rcases lt_or_gt_of_ne nonzero with negative | positive
    · have product := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr order) (by omega : ordinate+1 ≤ 0)
      refine Or.inr ⟨negative,?_⟩
      dsimp [lineSlope]; nlinarith only [base_pos,product]
    · have product := mul_nonneg (sub_nonneg.mpr order) positive.le
      refine Or.inl ⟨positive,?_⟩
      dsimp [lineSlope]; nlinarith only [base_max,product]
  have floor_le : ordinate*minCoefficient first ordinate ≤ ordinate*lineSlope last base ordinate := by
    rcases left_or_right with ⟨side,low⟩ | ⟨side,high⟩
    · rw [minCoefficient,if_pos side]; exact mul_le_mul_of_nonneg_left low side.le
    · rw [minCoefficient,if_neg (not_lt.mpr side.le)]; exact mul_le_mul_of_nonpos_left high side.le
  have worth : worthTrying first cross slope axis ordinate number = true := by
    apply decide_eq_true
    have least : 1 ≤ (2 : ℤ)^exponent := one_le_pow₀ (by decide)
    dsimp only [lineValue] at diff ⊢; linarith only [diff,floor_le,least]
  refine ⟨ymem,xmem,exp_lt,worth,?_⟩
  simp only [trialLine,diff,Int.mul_emod_right,Int.mul_ediv_cancel_left _ nonzero]
  simp [nonzero,power,left_or_right]

theorem hitLines_mem {first cross last slope base axis ordinate : ℤ} {number exponent : ℕ}
    (valid : Universal (canonical first cross last slope base)) (pos : 0 < first) (order : first ≤ last)
    (lo : -first ≤ 2*cross) (hi : 2*cross ≤ first) (base_pos : 0 ≤ base) (base_max : 2*base ≤ last)
    (small : number ≤ 62) (nonzero : ordinate ≠ 0)
    (witness : (canonical first cross last slope base).eval axis ordinate + 2*(2 : ℤ)^exponent = 2*number) :
    (ordinate,lineSlope last base ordinate) ∈ hitLines first cross slope number := by
  obtain ⟨ymem,xmem,exp_lt,worth,trial⟩ := representedLine valid pos order lo hi base_pos base_max small nonzero witness
  apply List.mem_eraseDups.mpr
  refine List.mem_flatMap.mpr ⟨ordinate,ymem,?_⟩
  simp only [if_neg nonzero]
  refine List.mem_flatMap.mpr ⟨axis,xmem,?_⟩
  simp only [worth,ite_true]
  exact List.mem_filterMap.mpr ⟨exponent,List.mem_range.mpr exp_lt,trial⟩

def centralAxis (first cross slope ordinate : ℤ) := -((2*first-2*slope+2*cross*ordinate)/(2*first))

def trialShape (first : ℤ) (left right : ℤ × ℤ) : Option (ℤ × ℤ) :=
  let dy := left.1-right.1
  let difference := left.2-right.2
  let last := difference/dy
  let twiceBase := last*(left.1+1)-left.2
  if dy ≠ 0 ∧ difference%dy=0 ∧ first ≤ last ∧ 0 ≤ twiceBase ∧ twiceBase ≤ last ∧ twiceBase%2=0
  then some (last,twiceBase/2) else none

theorem trialShape_present {first last base row other : ℤ} (distinct : row ≠ other)
    (order : first ≤ last) (base_pos : 0 ≤ base) (base_max : 2*base ≤ last) :
    trialShape first (row,lineSlope last base row) (other,lineSlope last base other) = some (last,base) := by
  have nonzero : row-other ≠ 0 := sub_ne_zero.mpr distinct
  have diff : lineSlope last base row-lineSlope last base other = (row-other)*last := by dsimp [lineSlope]; ring
  have twice : last*(row+1)-lineSlope last base row = 2*base := by dsimp [lineSlope]; ring
  simp [trialShape,diff,nonzero,Int.mul_ediv_cancel_left _ nonzero,twice,order,base_pos,base_max]

def gapOK (bits number : ℕ) := decide (0 < number ∧ number ≤ 62) && !bits.testBit number

theorem gapOK_spec {bits number : ℕ} (checked : gapOK bits number = true) :
    0 < number ∧ number ≤ 62 ∧ bits.testBit number = false := by
  simpa [gapOK,and_assoc] using checked

def zeroBits (first slope : ℤ) := rowBits first 0 slope 0 0

theorem zeroBits_eq (first cross last slope base : ℤ) :
    rowBits first cross slope 0 (lineSlope last base 0) = zeroBits first slope := by
  simp [rowBits,zeroBits,lineValue,lineSlope]

def checkOther (first : ℤ) (known : ℤ → ℤ → Bool) (line other : ℤ × ℤ) :=
  match trialShape first line other with
  | none => true
  | some (last,base) => known last base

def scanSecond (first cross slope skip : ℤ) (number : ℕ) (accept : ℤ × ℤ → Bool) :=
  (signedRange (yRadius first number)).all (fun ordinate =>
    if ordinate = 0 ∨ ordinate = skip then true else
    (signedRange (xRadius first ordinate number)).all (fun axis =>
      if worthTrying first cross slope axis ordinate number then
        (List.range 6).all (fun exponent => ((trialLine first cross slope number exponent axis ordinate).map accept).getD true)
      else true))

theorem scanSecond_sound {first cross last slope base skip axis ordinate : ℤ} {number exponent : ℕ} {accept : ℤ × ℤ → Bool}
    (valid : Universal (canonical first cross last slope base)) (pos : 0 < first) (order : first ≤ last)
    (lo : -first ≤ 2*cross) (hi : 2*cross ≤ first) (base_pos : 0 ≤ base) (base_max : 2*base ≤ last)
    (small : number ≤ 62) (nonzero : ordinate ≠ 0) (distinct : ordinate ≠ skip)
    (witness : (canonical first cross last slope base).eval axis ordinate + 2*(2 : ℤ)^exponent = 2*number)
    (checked : scanSecond first cross slope skip number accept = true) : accept (ordinate,lineSlope last base ordinate) = true := by
  obtain ⟨ymem,xmem,exp_lt,worth,trial⟩ := representedLine valid pos order lo hi base_pos base_max small nonzero witness
  have row := List.all_eq_true.mp checked ordinate ymem
  simp only [if_neg (not_or.mpr ⟨nonzero,distinct⟩)] at row
  have column := List.all_eq_true.mp row axis xmem
  simp only [worth,ite_true] at column
  have result := List.all_eq_true.mp column exponent (List.mem_range.mpr exp_lt)
  simpa only [trial,Option.map_some,Option.getD_some] using result

def checkLine (first cross slope : ℤ) (known : ℤ → ℤ → Bool) (initial : ℕ) (line : ℤ × ℤ) :=
  if lineValue first cross slope line.1 line.2 (centralAxis first cross slope line.1) < 0 then true else
  let mask := initial ||| rowBits first cross slope line.1 line.2
  let number := nextGap mask
  gapOK mask number && scanSecond first cross slope line.1 number (checkOther first known line)

def checkShape (first cross slope : ℤ) (known : ℤ → ℤ → Bool) :=
  let initial := zeroBits first slope
  let number := nextGap initial
  gapOK initial number && (hitLines first cross slope number).all (checkLine first cross slope known initial)

theorem checkShape_sound {first cross last slope base : ℤ} {known : ℤ → ℤ → Bool}
    (valid : Universal (canonical first cross last slope base)) (pos : 0 < first) (order : first ≤ last)
    (lo : -first ≤ 2*cross) (hi : 2*cross ≤ first) (base_pos : 0 ≤ base) (base_max : 2*base ≤ last)
    (checked : checkShape first cross slope known = true) : known last base = true := by
  let initial := zeroBits first slope
  let number := nextGap initial
  change (gapOK initial number && _) = true at checked
  simp only [Bool.and_eq_true] at checked
  obtain ⟨gap,lines⟩ := checked
  obtain ⟨positive,small,absent⟩ := gapOK_spec gap
  obtain ⟨axis,row,exponent,rep⟩ := valid.covers number positive
  have row_ne : row ≠ 0 := by
    intro zero; subst row
    have hit := rowBits_hits valid pos lo hi (by omega : number ≤ 127) rep
    rw [zeroBits_eq] at hit
    exact Bool.noConfusion (hit.symm.trans absent)
  let line := (row,lineSlope last base row)
  have one := List.all_eq_true.mp lines line (hitLines_mem valid pos order lo hi base_pos base_max small row_ne rep)
  have safe : ¬lineValue first cross slope line.1 line.2 (centralAxis first cross slope line.1) < 0 := by
    change ¬lineValue first cross slope row (lineSlope last base row) _ < 0
    rw [line_value_eq]; exact not_lt.mpr (valid.nonnegative _ _)
  let bits := initial ||| rowBits first cross slope line.1 line.2
  let next := nextGap bits
  simp only [checkLine,if_neg safe] at one
  change (gapOK bits next && _) = true at one
  simp only [Bool.and_eq_true] at one
  obtain ⟨another,others⟩ := one
  obtain ⟨next_pos,next_small,next_absent⟩ := gapOK_spec another
  obtain ⟨axis2,row2,exponent2,rep2⟩ := valid.covers next next_pos
  have hit := rowBits_hits valid pos lo hi (by omega : next ≤ 127) rep2
  have missing : initial.testBit next = false ∧ (rowBits first cross slope row (lineSlope last base row)).testBit next = false := by
    simpa [bits,line,Nat.testBit_or] using next_absent
  have other_ne : row2 ≠ 0 := by
    intro zero; subst row2; rw [zeroBits_eq] at hit
    exact Bool.noConfusion (hit.symm.trans missing.1)
  have distinct : row ≠ row2 := by
    intro same; subst row2; exact Bool.noConfusion (hit.symm.trans missing.2)
  let other := (row2,lineSlope last base row2)
  have result := scanSecond_sound valid pos order lo hi base_pos base_max next_small other_ne distinct.symm rep2 others
  simpa only [checkOther,line,other,trialShape_present distinct order base_pos base_max] using result

def smallHit (target offset : ℕ) : Prop :=
  target = offset+1 ∨ target = offset+2 ∨ target = offset+4 ∨ target = offset+8

instance (target offset : ℕ) : Decidable (smallHit target offset) := by unfold smallHit; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem four_offsets_miss : ∀ left middle right : Fin 13, ∃ index : Fin 13,
    ¬(smallHit (index.val+1) 0 ∨ smallHit (index.val+1) left ∨ smallHit (index.val+1) middle ∨ smallHit (index.val+1) right) := by
  decide +kernel

theorem reduced_minimum {form : Form} (positive : 0 < form.first) (order : form.first ≤ form.last)
    (lo : -form.first ≤ 2*form.cross) (hi : 2*form.cross ≤ form.first) {axis row : ℤ}
    (nonzero : axis ≠ 0 ∨ row ≠ 0) : form.first ≤ form.quad axis row := by
  have unit {coord : ℤ} (ne : coord ≠ 0) : 1 ≤ coord^2 := by have := sq_pos_of_ne_zero ne; omega
  have gap := mul_nonneg (sub_nonneg.mpr order) (sq_nonneg row)
  by_cases zero : axis = 0
  · subst axis
    have nz : row ≠ 0 := by simpa using nonzero
    have weight := mul_nonneg positive.le (sub_nonneg.mpr (unit nz))
    dsimp [Form.quad]; nlinarith only [weight,gap]
  by_cases flat : row = 0
  · subst row
    have weight := mul_nonneg positive.le (sub_nonneg.mpr (unit zero))
    dsimp [Form.quad]; nlinarith only [weight]
  have size := mul_nonneg positive.le (show 0 ≤ axis^2+row^2-2 by linarith only [unit zero,unit flat])
  dsimp [Form.quad]
  by_cases sign : 0 ≤ axis*row
  · have mixed := mul_nonneg (by omega : 0 ≤ 2*form.cross+form.first) sign
    have distance := mul_nonneg positive.le (sq_nonneg (axis-row))
    nlinarith only [mixed,distance,gap,size]
  · have mixed := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ form.first-2*form.cross) (le_of_not_ge sign)
    have distance := mul_nonneg positive.le (sq_nonneg (axis+row))
    nlinarith only [mixed,distance,gap,size]

theorem low_parity_unique {form : Form} (valid : Universal form) (large : 24 < form.first)
    (order : form.first ≤ form.last) (lo : -form.first ≤ 2*form.cross) (hi : 2*form.cross ≤ form.first)
    {left low right high : ℤ} (xmod : left%2 = right%2) (ymod : low%2 = high%2)
    (small_left : form.eval left low ≤ 24) (small_right : form.eval right high ≤ 24) : (left,low) = (right,high) := by
  let horizontal := (left-right)/2
  let vertical := (low-high)/2
  have hx : left = right+2*horizontal := by dsimp [horizontal]; omega
  have hy : low = high+2*vertical := by dsimp [vertical]; omega
  have identity : form.eval left low+form.eval right high =
      2*(form.eval (right+horizontal) (high+vertical)+form.quad horizontal vertical) := by
    calc
      _ = form.eval (right+2*horizontal) (high+2*vertical)+form.eval right high := congrArg₂ (fun x y => form.eval x y+form.eval right high) hx hy
      _ = _ := by dsimp [Form.eval,Form.quad]; ring
  by_contra different
  have nonzero : horizontal ≠ 0 ∨ vertical ≠ 0 := by
    by_contra! both; apply different; exact Prod.ext (by omega) (by omega)
  have minimum := reduced_minimum (by omega : 0 < form.first) order lo hi nonzero
  linarith only [valid.nonnegative (right+horizontal) (high+vertical),identity,minimum,small_left,small_right,large]

theorem short_first_bound {form : Form} (valid : Universal form) (positive : 0 < form.first)
    (order : form.first ≤ form.last) (lo : -form.first ≤ 2*form.cross) (hi : 2*form.cross ≤ form.first) :
    form.first ≤ 24 := by
  classical
  by_contra! large
  let good (rx ry : ℤ) (point : ℤ × ℤ) := point.1%2 = rx ∧ point.2%2 = ry ∧ form.eval point.1 point.2 ≤ 24
  let rep (rx ry : ℤ) := if ex : ∃ point, good rx ry point then Classical.choose ex else (0,0)
  have unique {rx ry : ℤ} {point : ℤ × ℤ} (member : good rx ry point) : rep rx ry = point := by
    have ex : ∃ p, good rx ry p := ⟨point,member⟩
    simp only [rep,dif_pos ex]
    have pick := Classical.choose_spec ex
    exact low_parity_unique valid large order lo hi (pick.1.trans member.1.symm) (pick.2.1.trans member.2.1.symm) pick.2.2 member.2.2
  have small (rx ry : ℤ) : form.eval (rep rx ry).1 (rep rx ry).2 ≤ 24 := by
    by_cases ex : ∃ point, good rx ry point
    · simp only [rep,dif_pos ex]; exact (Classical.choose_spec ex).2.2
    · simp only [rep,dif_neg ex]; norm_num [Form.eval]
  let offset (rx ry : ℤ) : Fin 13 := ⟨(form.eval (rep rx ry).1 (rep rx ry).2/2).toNat,by have := small rx ry; omega⟩
  have origin : (offset 0 0).val = 0 := by
    have at_zero : good 0 0 (0,0) := by simp [good,Form.eval]
    simp [offset,unique at_zero,Form.eval]
  obtain ⟨index,miss⟩ := four_offsets_miss (offset 0 1) (offset 1 0) (offset 1 1)
  obtain ⟨axis,row,exponent,witness⟩ := valid.covers (index.val+1) (by omega)
  obtain ⟨power,equal⟩ := small_rep valid witness
  have hsmall : index.val < 13 := index.isLt
  have unit : 0 < (2 : ℕ)^exponent := by positivity
  have low : form.eval axis row ≤ 24 := by rw [equal]; omega
  have position := unique (rx := axis%2) (ry := row%2) (point := (axis,row)) ⟨rfl,rfl,low⟩
  have off : (offset (axis%2) (row%2)).val = index.val+1-2^exponent := by
    dsimp only [offset]; rw [position]; change (form.eval axis row/2).toNat = _; rw [equal]; omega
  have duration : exponent < 4 := by
    by_contra! long
    have stronger : (2 : ℕ)^4 ≤ 2^exponent := pow_le_pow_right₀ (by decide) long
    norm_num at stronger; omega
  have hit : smallHit (index.val+1) (offset (axis%2) (row%2)).val := by
    rw [off]; interval_cases exponent <;> simp [smallHit] at * <;> omega
  have xc : axis%2 = 0 ∨ axis%2 = 1 := by omega
  have yc : row%2 = 0 ∨ row%2 = 1 := by omega
  apply miss
  rcases xc with hx | hx <;> rcases yc with hy | hy <;> rw [hx,hy] at hit
  · exact Or.inl (origin ▸ hit)
  · exact Or.inr (Or.inl hit)
  · exact Or.inr (Or.inr (Or.inl hit))
  · exact Or.inr (Or.inr (Or.inr hit))

def squareResidues : ℕ := 0x402082010440290000080600482010610082000481008442002418082280410002401002010213

def residueHit (value : ℤ) := squareResidues.testBit (value%315).toNat

set_option maxHeartbeats 0 in
theorem residue_table : ∀ index : Fin 315, residueHit ((index.val : ℤ)^2) = true := by decide +kernel

theorem square_survives (value : ℤ) : residueHit (value^2) = true := by
  let index := (value%315).toNat
  have cast : (index : ℤ) = value%315 := Int.toNat_of_nonneg (by omega)
  have eq : value ≡ (index : ℤ) [ZMOD 315] := by change value%315 = (index : ℤ)%315; rw [cast]; omega
  have squared : (value^2)%315 = ((index : ℤ)^2)%315 := eq.pow 2
  simpa only [residueHit,squared] using residue_table ⟨index,by dsimp [index]; omega⟩

def discriminant (form : Form) (remaining : ℕ) (row : ℤ) :=
  (2*form.cross*row+form.linear)^2 - 4*form.first*(form.last*row^2+form.other*row-2*(remaining : ℤ))

theorem possible_square {form : Form} {remaining : ℕ} {row : ℤ} (possible : rowPossible form remaining row = true) :
    0 ≤ discriminant form remaining row ∧ residueHit (discriminant form remaining row) = true := by
  let disc := discriminant form remaining row
  let root : ℤ := Nat.sqrt disc.toNat
  change decide (root^2 = disc ∧ _) = true at possible
  have square := (of_decide_eq_true possible).1
  change 0 ≤ disc ∧ residueHit disc = true
  rw [← square]; exact ⟨sq_nonneg _,square_survives _⟩

theorem discriminant_periodic (form : Form) (remaining : ℕ) {left right : ℤ} (period : left ≡ right [ZMOD 315]) :
    discriminant form remaining left ≡ discriminant form remaining right [ZMOD 315] := by
  unfold discriminant
  exact (((Int.ModEq.refl (2*form.cross)).mul period).add (Int.ModEq.refl form.linear)).pow 2 |>.sub
    ((Int.ModEq.refl (4*form.first)).mul ((((Int.ModEq.refl form.last).mul (period.pow 2)).add
      ((Int.ModEq.refl form.other).mul period)).sub (Int.ModEq.refl (2*(remaining : ℤ)))))

def quickRow (form : Form) (remaining : ℕ) (row : ℤ) :=
  let disc := discriminant form remaining row
  decide (0 ≤ disc) && residueHit disc && rowPossible form remaining row

def classClear (form : Form) (remaining radius offset : ℕ) :=
  let origin : ℤ := (offset : ℤ)-(radius : ℤ)
  !residueHit (discriminant form remaining origin) ||
    (List.range ((2*radius-offset)/315+1)).all (fun block =>
      !rowPossible form remaining (origin+315*(block : ℤ)))

def fastNone (form : Form) (remaining : ℕ) :=
  let radius := yRadius form.last remaining
  if radius < 158 then !(signedRange radius).any (quickRow form remaining) else
    (List.range 315).all (classClear form remaining radius)

theorem fastNone_sound {form : Form} {remaining : ℕ} (fast : fastNone form remaining = true) :
    (!(signedRange (yRadius form.last remaining)).any (rowPossible form remaining)) = true := by
  let radius := yRadius form.last remaining
  change (!((signedRange radius).any (rowPossible form remaining))) = true
  simp only [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro found
  obtain ⟨row,member,possible⟩ := List.any_eq_true.mp found
  have square := possible_square possible
  by_cases short : radius < 158
  · change (if radius < 158 then _ else _) = true at fast
    rw [if_pos short] at fast
    have quick : quickRow form remaining row = true := by simp [quickRow,square.1,square.2,possible]
    have hit := List.any_eq_true.mpr ⟨row,member,quick⟩
    simp only [Bool.not_eq_true'] at fast; exact Bool.noConfusion (hit.symm.trans fast)
  · change (if radius < 158 then _ else _) = true at fast
    rw [if_neg short] at fast
    obtain ⟨index,inRange,translated⟩ := List.mem_map.mp member
    have bound := List.mem_range.mp inRange
    let offset := index%315
    let block := index/315
    let origin : ℤ := (offset : ℤ)-(radius : ℤ)
    have offset_bound : offset < 315 := by dsimp [offset]; omega
    have block_bound : block < (2*radius-offset)/315+1 := by dsimp [block,offset]; omega
    have row_eq : row = origin+315*(block : ℤ) := by
      change (index : ℤ)-(radius : ℤ) = row at translated
      dsimp [origin,offset,block]; omega
    have period : row ≡ origin [ZMOD 315] := by change row%315 = origin%315; omega
    have residues : residueHit (discriminant form remaining row) = residueHit (discriminant form remaining origin) := by
      unfold residueHit; rw [show (discriminant form remaining row)%315 = (discriminant form remaining origin)%315 from discriminant_periodic form remaining period]
    have at_origin := residues.symm.trans square.2
    have avoided := List.all_eq_true.mp fast offset (List.mem_range.mpr offset_bound)
    change (!residueHit (discriminant form remaining origin) || _) = true at avoided
    simp only [at_origin,Bool.not_true,Bool.false_or] at avoided
    have refused := List.all_eq_true.mp avoided block (List.mem_range.mpr block_bound)
    change (!rowPossible form remaining (origin+315*(block : ℤ))) = true at refused
    rw [← row_eq,possible] at refused; contradiction

def fastBlock (form : Form) (number exponent prime : ℕ) :=
  if prime = 0 then fastNone form (number-2^exponent) else testedPrime form number exponent prime

def fastCertificate (form : Form) (number : ℕ) (primes : List ℕ) :=
  decide (0 < number ∧ number < 2^primes.length) && primes.zipIdx.all (fun entry => fastBlock form number entry.2 entry.1)

theorem fastCertificate_sound {form : Form} {number : ℕ} {primes : List ℕ} (checked : fastCertificate form number primes = true) :
    certificateOK form number primes = true := by
  simp only [fastCertificate,certificateOK,Bool.and_eq_true,List.all_eq_true] at checked ⊢
  refine ⟨checked.1,?_⟩
  intro entry member
  have tested := checked.2 entry member
  by_cases zero : entry.1 = 0
  · simp only [fastBlock,exponentBlocked,if_pos zero] at tested ⊢; exact fastNone_sound tested
  · simpa only [fastBlock,exponentBlocked,if_neg zero] using tested

abbrev CertRow := ℕ × ℕ × ℕ × List ℕ

def unpackInt (code : ℕ) : ℤ := if code%2 = 0 then (code/2 : ℕ) else -((code/2+1 : ℕ) : ℤ)

def checkedRow (first cross slope : ℤ) (row : CertRow) : Bool :=
  let form := canonical first cross row.1 slope row.2.1
  let number := row.2.2.1
  let data := row.2.2.2
  if number = 0 then decide (form.eval (unpackInt (data[0]?.getD 0)) (unpackInt (data[1]?.getD 0)) < 0) else
  fastCertificate form number (if data.isEmpty then List.replicate (number.log2+1) 0 else data)

theorem checkedRow_refutes {first cross slope : ℤ} {row : CertRow}
    (positive : 0 < first) (order : first ≤ row.1) (lo : -first ≤ 2*cross) (hi : 2*cross ≤ first)
    (checked : checkedRow first cross slope row = true) : ¬Universal (canonical first cross row.1 slope row.2.1) := by
  by_cases zero : row.2.2.1 = 0
  · simp only [checkedRow,if_pos zero,decide_eq_true_eq] at checked
    intro valid; exact (not_lt.mpr (valid.nonnegative _ _)) checked
  · simp only [checkedRow,if_neg zero] at checked
    exact certificate_excludes positive order lo hi (fastCertificate_sound checked)

def recordsMask : List CertRow → ℕ
  | [] => 0
  | row::rest => (1 <<< Nat.pair row.1 row.2.1) ||| recordsMask rest

theorem recordsMask_present {rows : List CertRow} {last base : ℕ}
    (present : (recordsMask rows).testBit (Nat.pair last base) = true) :
    ∃ row ∈ rows, row.1 = last ∧ row.2.1 = base := by
  induction rows with
  | nil => simp [recordsMask] at present
  | cons head tail induct =>
    simp only [recordsMask,Nat.testBit_or,Bool.or_eq_true] at present
    rcases present with first | later
    · rw [Nat.testBit_shiftLeft] at first
      simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero] at first
      have same : Nat.pair last base = Nat.pair head.1 head.2.1 := by omega
      have pair := congrArg Nat.unpair same
      simp only [Nat.unpair_pair] at pair
      exact ⟨head,List.mem_cons_self,congrArg Prod.fst pair.symm,congrArg Prod.snd pair.symm⟩
    · obtain ⟨row,member,equalities⟩ := induct later
      exact ⟨row,List.mem_cons_of_mem _ member,equalities⟩

abbrev GroupData := ℤ × ℕ × List CertRow

def selectGroup (groups : List GroupData) (cross : ℤ) : ℕ × List CertRow :=
  ((groups.find? (fun entry => entry.1 == cross)).map Prod.snd).getD (0,[])

def maskKnown (mask : ℕ) (last base : ℤ) := mask.testBit (Nat.pair last.toNat base.toNat)

def sliceOK (first slope : ℕ) (groups : List GroupData) :=
  (signedRange (first/2)).all (fun cross =>
    let group := selectGroup groups cross
    decide (group.1 = recordsMask group.2) && group.2.all (checkedRow first cross slope) &&
      checkShape first cross slope (maskKnown group.1))

def ImpossibleSlice (first slope : ℕ) := ∀ cross last base : ℤ,
  0 < (first : ℤ) → (first : ℤ) ≤ last → -(first : ℤ) ≤ 2*cross → 2*cross ≤ (first : ℤ) →
  0 ≤ base → 2*base ≤ last → ¬ Universal (canonical first cross last slope base)

theorem sliceOK_sound {first slope : ℕ} (groups : List GroupData) (checked : sliceOK first slope groups = true) :
    ImpossibleSlice first slope := by
  intro cross last base positive order lo hi base_pos base_max valid
  have cross_bounded : cross.natAbs ≤ first/2 := by omega
  have all_tests := List.all_eq_true.mp checked cross (in_signed_range cross_bounded)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at all_tests
  obtain ⟨⟨mask,records⟩,classification⟩ := all_tests
  have found := checkShape_sound valid positive order lo hi base_pos base_max classification
  dsimp only [maskKnown] at found
  rw [mask] at found
  obtain ⟨row,member,hLast,hBase⟩ := recordsMask_present found
  have last_eq : (row.1 : ℤ) = last := by rw [hLast,Int.toNat_of_nonneg (by omega)]
  have base_eq : (row.2.1 : ℤ) = base := by rw [hBase,Int.toNat_of_nonneg base_pos]
  have evidence := List.all_eq_true.mp records row member
  exact checkedRow_refutes positive (last_eq.symm ▸ order) lo hi evidence (last_eq.symm ▸ base_eq.symm ▸ valid)

def MaskRefutes (first cross slope : ℤ) (mask : ℕ) := ∀ (last base : ℤ),
  0 < first → first ≤ last → -first ≤ 2*cross → 2*cross ≤ first → 0 ≤ base →
  maskKnown mask last base = true → ¬Universal (canonical first cross last slope base)

abbrev Pack (first cross slope : ℤ) := {mask : ℕ // MaskRefutes first cross slope mask}

def checkedPack {first cross slope : ℤ} (rows : List CertRow) (tested : rows.all (checkedRow first cross slope) = true) : Pack first cross slope := by
  refine ⟨recordsMask rows,?_⟩
  intro last base pos order lo hi base_pos included valid
  obtain ⟨row,member,last_value,base_value⟩ := recordsMask_present included
  have last_eq : (row.1 : ℤ) = last := by rw [last_value,Int.toNat_of_nonneg (by omega)]
  have base_eq : (row.2.1 : ℤ) = base := by rw [base_value,Int.toNat_of_nonneg base_pos]
  have test := List.all_eq_true.mp tested row member
  exact checkedRow_refutes pos (last_eq.symm ▸ order) lo hi test (last_eq.symm ▸ base_eq.symm ▸ valid)

def mergedPacks {first cross slope : ℤ} : List (Pack first cross slope) → Pack first cross slope
  | [] => ⟨0,by intro last base pos order lo hi base_pos present; simp [maskKnown] at present⟩
  | head::tail =>
    let more := mergedPacks tail
    ⟨head.val ||| more.val,by
      intro last base pos order lo hi base_pos present
      simp only [maskKnown,Nat.testBit_or,Bool.or_eq_true] at present
      rcases present with left | right
      · exact head.property last base pos order lo hi base_pos left
      · exact more.property last base pos order lo hi base_pos right⟩

def ImpossibleCross (first cross slope : ℤ) := ∀ last base : ℤ,
  0 < first → first ≤ last → -first ≤ 2*cross → 2*cross ≤ first → 0 ≤ base → 2*base ≤ last →
  ¬Universal (canonical first cross last slope base)

structure SolvedCross (first slope : ℕ) where
  cross : ℤ
  solved : ImpossibleCross first cross slope

def groupProof {first slope : ℕ} (cross : ℤ) (mask : ℕ) (parts : List (Pack first cross slope))
    (agrees : (mergedPacks parts).val = mask) (allForms : checkShape first cross slope (maskKnown mask) = true) : SolvedCross first slope := by
  refine ⟨cross,?_⟩
  intro last base pos order lo hi base_pos base_max valid
  have present := checkShape_sound valid pos order lo hi base_pos base_max allForms
  rw [← agrees] at present
  exact (mergedPacks parts).property last base pos order lo hi base_pos present valid

theorem splitAll {items : List α} {test : α → Bool} (count : ℕ)
    (front : (items.take count).all test = true) (back : (items.drop count).all test = true) : items.all test = true := by
  calc
    _ = ((items.take count) ++ (items.drop count)).all test := congrArg (fun entries => entries.all test) (List.take_append_drop count items).symm
    _ = true := by rw [List.all_append,front,back]; rfl

def shapeLines (first cross slope : ℤ) := hitLines first cross slope (nextGap (zeroBits first slope))

theorem shapeFromParts {first cross slope : ℤ} {known : ℤ → ℤ → Bool}
    (ready : gapOK (zeroBits first slope) (nextGap (zeroBits first slope)) = true)
    (allLines : (shapeLines first cross slope).all (checkLine first cross slope known (zeroBits first slope)) = true) :
    checkShape first cross slope known = true := by
  change (gapOK _ _ && (shapeLines first cross slope).all _) = true
  rw [ready,allLines]; rfl

def gridCheck {first slope : ℕ} (groups : List (SolvedCross first slope)) (cross : ℤ) :=
  groups.any (fun entry => entry.cross == cross) || checkShape first cross slope (fun _ _ => false)

theorem solveGrid {first slope : ℕ} (groups : List (SolvedCross first slope))
    (checked : (signedRange (first/2)).all (gridCheck groups) = true) : ImpossibleSlice first slope := by
  intro cross last base pos order lo hi base_pos base_max valid
  have bound : cross.natAbs ≤ first/2 := by omega
  have result := List.all_eq_true.mp checked cross (in_signed_range bound)
  simp only [gridCheck,Bool.or_eq_true,List.any_eq_true,beq_iff_eq] at result
  rcases result with ⟨solved,_,equal⟩ | noForm
  · subst cross; exact solved.solved last base pos order lo hi base_pos base_max valid
  · exact Bool.noConfusion (checkShape_sound valid pos order lo hi base_pos base_max noForm)

theorem disprove_with (resolved : ∀ first slope : ℕ, 0 < first → first ≤ 24 → 2*slope ≤ first → ImpossibleSlice first slope) :
    ¬ (type_of% @OMA.S_mo_390459.main) := by
  intro assumption
  obtain ⟨first,cross,last,slope,base,valid,positive,order,lo,hi,slope_pos,slope_max,base_pos,base_max⟩ := canonical_form assumption
  have upper : first ≤ 24 := short_first_bound valid positive order lo hi
  have answer := resolved first.toNat slope.toNat (by omega) (by omega) (by omega)
  unfold ImpossibleSlice at answer
  rw [Int.toNat_of_nonneg positive.le,Int.toNat_of_nonneg slope_pos] at answer
  exact answer cross last base positive order lo hi base_pos base_max valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts1_0 : List (SolvedCross 1 0) := [
groupProof (0) 0x100000000000006000000000000600000000000380000000000380000000000a0000000000c8000000003a000000001a00000000e80000000e80000003e0000003e000000f800000f800001600003a00007800078001e000e003801c07020c4 [
checkedPack [
(1,0,6222,[7,139,3,7,3,11,7,19,3,7,3,59,7]),(2,0,13977,[7,23,13,5,61,29,7,5,31,7,173,5,7,31]),(2,1,21735,[7,5,13,7,239,463,7,157,23,5,223,47,7,5,13]),(3,1,190981,[11,89,107,59,23,5,491,167,41,5,11,461,89,5,47,23,71,5]),(4,0,1284,[7,31,3,7,3,11,7,19,3,7,3]),(4,1,6222,[7,139,3,7,3,11,7,19,3,7,3,59,7]),
(4,2,875,[7,11,3,7,3,19,7,43,3,7]),(5,0,195,[19,31,13,751,719,131,0,0]),(5,1,5071193,[31,277,3851,11,17,31,37,13,1097,3557,31,157,17,11,2377,31,19,131,137,13,17,113,1151]),(5,2,5542,[17,11,31,151,19,193,59,31,17,37,13,11,31]),(6,1,8655919,[4049,1213,619,41,17,43,23,211,113,277,541,2269,17,863,37,5347,61,23,10343,43,17,239,6781,41]),(6,2,47115564,[47,9949,17,17729,839,13,41,109,37,647,17,383,19,139,61,257,157,13,17,503,211,2393,71,47,571,67]),
(6,3,27,[]),(7,1,2446,[17,3,83,3,47,313,31,3,17,3,13,5]),(7,2,485,[3,17,3,13,5,19,3,41,3]),(7,3,54,[]),(8,1,6988,[23,13,5,61,29,7,5,31,7,173,5,7,31]),(8,2,13977,[7,23,13,5,61,29,7,5,31,7,173,5,7,31]),
(8,3,10660,[13,31,7,5,127,7,31,5,7,29,37,5,13,23]),(8,4,241,[0,0,7,5,0,0,0,0])] (by decide +kernel),
checkedPack [
(9,1,206979,[71,79,7,467,59,7,11,31,7,23,659,7,31,43,7,131,11,31]),(9,2,159412,[31,11,7,179,1087,7,23,1039,7,47,31,7,523,19,7,31,491,7]),(9,3,1932,[103,7,0,43,7,11,47,7,0,19,7]),(9,4,100419,[43,7,131,127,7,911,11,7,67,103,23,83,19,7,43,191,7]),(10,1,81862,[29,3,67,3,17,107,31,3,313,3,43,31,17,3,61,3,31]),(10,2,85068,[17,3,389,257,991,3,67,3,17,125269,43,3,829,3,79,191,17]),
(10,3,27717,[3,97,3,191,41039,31,3,593,3,83,31,269,3,457,3]),(10,4,60960,[3,17,3,149,439,31,3,107,3,17,31,227,3,113,3,31]),(11,1,840,[0,7,29,41,7,17,13,7,61,19]),(11,3,9988,[7,83,17,0,19,0,7,0,149,7,17,73,7,0]),(11,4,2363,[17,7,73,43,7,0,13,7,17,139,7,19]),(11,5,16584,[0,601,7,29,0,7,17,61,0,13,19,7,0,0,0]),
(12,1,89,[]),(12,2,1615468,[11,17,5,971,1091,743,5,23,89,17,11,359,5591,1223,5,41,29,17,5,89,11]),(12,4,47745,[107,59,23,5,491,167,41,5,11,461,89,5,47,23,71,5]),(13,1,252,[0,0,0,0,0,0,0,0]),(13,2,365,[3,127,41,37,3,0,0,0,0]),(13,3,5919,[3,5,11393,73,3,5,3,457,43,5,3,109,3]),
(13,4,12667,[23,3,5,43,251,3,107,3,37,79,5,3,41,3]),(13,5,8148,[5,541,23,3,199,3,131,149,5,3,127,3,5])] (by decide +kernel),
checkedPack [
(14,1,1156,[31,89,0,0,41,31,0,17,11,47,0]),(14,2,423,[0,0,43,0,73,29,0,0,0]),(14,3,891,[31,0,0,17,29,31,0,0,97,11]),(14,4,13984,[43,701,31,29,659,17,67,31,0,11,379,199,31,17]),(14,5,9420,[557,29,149,11,103,41,709,379,53,659,241,313,0,11]),(15,1,637,[73,7,0,0,7,0,0,7,0,0]),
(15,2,2811,[149,11,0,0,67,29,0,41,0,13,0,11]),(15,3,27,[]),(15,4,112,[]),(15,5,151,[0,0,0,0,0,0,0,0]),(16,1,297,[0,0,0,0,0,0,0,0,0]),(16,2,41,[]),
(16,3,1281,[3,7,3,31,7,23,3,7,3,71,0]),(16,4,1284,[7,31,3,7,3,11,7,19,3,7,0]),(16,5,825,[23,3,7,3,59,7,11,3,7,0]),(17,1,97,[]),(17,3,846,[0,37,0,59,0,0,5,0,0,0]),(17,4,229,[0,0,0,0,0,0,0,0]),
(17,5,543,[37,0,5,0,0,0,5,0,0,0]),(18,1,2690,[5,293,7,173,5,7,431,367,5,31,29,7])] (by decide +kernel),
checkedPack [
(18,3,69,[]),(18,4,774,[5,7,23,13,5,79,61,7,5,0]),(18,5,117,[]),(19,1,495,[0,0,0,0,0,0,0,0,0]),(19,3,601,[31,3,127,13,0,3,113,0,0,0]),(19,4,910,[71,3,13,3,31,1237,0,3,41,0]),
(20,1,97,[]),(20,3,927,[17,97,19,79,71,13,59,0,17,0]),(20,4,43,[]),(20,5,195,[0,0,0,0,0,0,0,0]),(21,1,290,[0,0,0,0,0,0,0,0,0]),(21,4,1805,[0,0,0,131,13,0,61,73,0,0,0]),
(21,5,16576,[151,13,157,137,79,29,61,433,53,67,0,0,0,13,0]),(22,3,885,[7,17,3,5,3,157,7,5,3,0]),(22,5,101,[]),(23,3,117,[]),(23,4,58,[]),(23,5,39,[]),
(24,3,27,[]),(24,4,180,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(24,5,1930,[0,13,0,0,61,0,19,41,0,17,0]),(25,3,189,[0,0,0,0,0,0,0,0]),(25,4,249,[0,0,0,0,0,0,0,0]),(26,3,213,[0,0,0,0,0,0,0,0]),(26,4,28,[]),(27,4,62,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (splitAll 6 (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel)))))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled1_0 : ImpossibleSlice 1 0 :=
  solveGrid facts1_0 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts2_0 : List (SolvedCross 2 0) := [
groupProof (-1) 0x100000000010000000004000000004000000014000000360000009800000d800003600003e0000f800078001e000e003c01c07030c0 [
checkedPack [
(2,0,0,[1,1]),(2,1,63,[]),(3,0,0,[1,1]),(3,1,3384222,[17,13,97,19,31,53,613,11,17,31,179,5011,6359,13,31,37,17,11,157,31,739,19]),(4,0,0,[1,1]),(4,1,2446,[17,3,83,3,47,313,31,3,17,3,13,5]),
(4,2,485,[3,17,3,13,5,19,3,41,3]),(5,0,0,[1,1]),(5,1,196508,[59,719,31,7,11,1783,7,31,199,7,71,79,7,691,11,7,227,31]),(5,2,239004,[1559,7,11,127,7,167,131,223,1571,47,7,1451,11,7,19,43,7,127]),(6,0,0,[1,1]),(6,1,39,[]),
(6,2,75,[]),(6,3,65,[]),(7,1,5256,[3,263,3,5,107,97,3,5,3,137,37,5,3]),(7,2,222,[41,3,5,3,23,367,0,0]),(7,3,648,[41,3,5,3,131,1187,5,3,23,0]),(8,1,1405,[11,0,0,67,29,0,41,0,13,0,11]),
(8,2,75,[]),(8,3,108,[])] (by decide +kernel),
checkedPack [
(8,4,25,[]),(9,1,219,[0,0,0,0,0,0,0,0]),(9,2,826,[233,5,0,67,0,5,0,47,37,5]),(9,3,282,[0,0,29,5,0,0,0,0,0]),(9,4,97,[]),(10,1,63,[]),
(10,2,23,[]),(10,3,49,[]),(10,4,45,[]),(10,5,35,[]),(11,1,441,[0,0,13,0,113,0,83,61,0]),(11,2,278,[0,0,0,0,0,0,0,0,0]),
(11,3,165,[0,0,0,0,0,0,0,0]),(11,4,357,[79,73,0,149,29,0,0,0,0]),(11,5,320,[0,0,0,0,0,0,0,0,0]),(12,1,147,[0,0,0,0,0,0,0,0]),(12,2,29,[]),(12,4,87,[]),
(12,5,35,[]),(13,1,169,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(13,2,110,[]),(13,4,121,[]),(13,5,224,[0,0,0,0,0,0,0,0]),(14,1,55,[]),(14,2,35,[]),(14,5,51,[]),
(15,1,42,[]),(15,2,68,[]),(15,4,26,[]),(15,5,102,[]),(16,2,29,[]),(16,4,33,[]),
(17,4,48,[]),(18,4,33,[]),(19,4,37,[]),(20,4,37,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 12 (by decide +kernel) (by decide +kernel))),
groupProof (0) 0x20000002000001e00001e00005800078000a000e00180180603080 [
checkedPack [
(2,1,6222,[7,139,3,7,3,11,7,19,3,7,3,59,7]),(3,0,162,[431,257,47,1237,17,19,263,0]),(3,1,27977274,[17,383,239,257,13,43,61,89,47,3469,23,1823,19,4933,1237,1069,13,1097,89,43,593,23,2129,71,17]),(4,1,13977,[7,23,13,5,61,29,7,5,31,7,173,5,7,31]),(4,2,17,[]),(5,1,19599,[3,29,17,101,3,673,3,43,28657,31,3,313,3,191,31]),
(5,2,40673,[3,1097,3,17,29,107,3,109,3,31,313,17,3,457,3,199]),(6,1,95490,[89,107,59,23,5,491,167,41,5,11,461,89,5,47,23,71,5]),(6,2,19,[]),(7,1,2856,[17,11,107,67,0,317,43,41,17,0,29,11]),(7,2,1337,[67,17,89,109,0,41,29,11,0,17,0]),(7,3,30,[]),
(8,1,1650,[7,23,3,7,3,59,7,11,3,7,3]),(8,3,597,[7,3,11,3,71,67,7,3,43,0]),(9,1,5196,[37,5,7,47,29,7,167,31,7,5,103,661,31]),(9,2,42,[]),(9,3,15,[]),(9,4,4604,[5,229,7,71,5,7,23,101,7,47,37,7,5]),
(10,1,87,[]),(10,2,19,[])] (by decide +kernel),
checkedPack [
(10,4,15,[]),(11,1,216,[0,0,0,0,0,0,0,0]),(11,2,56,[]),(11,3,113,[]),(11,4,19,[]),(12,1,26,[]),
(12,2,25,[]),(12,3,162,[0,0,0,0,0,0,0,0]),(12,4,19,[]),(13,3,15,[]),(14,3,182,[0,0,0,0,0,0,0,0])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x8000000000800000000200000000200000000a0000001b0000004c000006c00001b00001f0000fc0003c001f000f003c00c07030c0 [
checkedPack [
(2,0,63,[]),(2,1,63,[]),(3,0,3384222,[17,13,97,19,31,53,613,11,17,31,179,5011,6359,13,31,37,17,11,157,31,739,19]),(3,1,737,[19,17,419,2917,577,13,2693,2437,11,17]),(4,0,2446,[17,3,83,3,47,313,31,3,17,3,13,5]),(4,1,485,[3,17,3,13,5,19,3,41,3]),
(4,2,485,[3,17,3,13,5,19,3,41,3]),(5,0,196508,[59,719,31,7,11,1783,7,31,199,7,71,79,7,691,11,7,227,31]),(5,1,239004,[1559,7,11,127,7,167,131,223,1571,47,7,1451,11,7,19,43,7,127]),(6,0,39,[]),(6,1,75,[]),(6,2,65,[]),
(6,3,65,[]),(7,0,5256,[3,263,3,5,107,97,3,5,3,137,37,5,3]),(7,1,222,[41,3,5,3,23,367,0,0]),(7,2,648,[41,3,5,3,131,1187,5,3,23,0]),(7,3,25,[]),(8,0,1405,[11,0,0,67,29,0,41,0,13,0,11]),
(8,1,75,[]),(8,2,108,[])] (by decide +kernel),
checkedPack [
(8,3,25,[]),(8,4,25,[]),(9,0,219,[0,0,0,0,0,0,0,0]),(9,1,826,[233,5,0,67,0,5,0,47,37,5]),(9,2,282,[0,0,29,5,0,0,0,0,0]),(9,3,97,[]),
(10,0,63,[]),(10,1,23,[]),(10,2,49,[]),(10,3,45,[]),(10,4,35,[]),(10,5,35,[]),
(11,0,441,[0,0,13,0,113,0,83,61,0]),(11,1,278,[0,0,0,0,0,0,0,0,0]),(11,2,165,[0,0,0,0,0,0,0,0]),(11,3,357,[79,73,0,149,29,0,0,0,0]),(11,4,320,[0,0,0,0,0,0,0,0,0]),(12,0,147,[0,0,0,0,0,0,0,0]),
(12,1,29,[]),(12,3,87,[])] (by decide +kernel),
checkedPack [
(12,4,35,[]),(13,0,169,[0,0,0,0,0,0,0,0]),(13,1,110,[]),(13,3,121,[]),(13,4,224,[0,0,0,0,0,0,0,0]),(14,0,55,[]),
(14,1,35,[]),(14,4,51,[]),(15,0,42,[]),(15,1,68,[]),(15,3,26,[]),(15,4,102,[]),
(16,1,29,[]),(16,3,33,[]),(17,3,48,[]),(18,3,33,[]),(19,3,37,[]),(20,3,37,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 12 (by decide +kernel) (by decide +kernel)))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled2_0 : ImpossibleSlice 2 0 :=
  solveGrid facts2_0 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts2_1 : List (SolvedCross 2 1) := [
groupProof (-1) 0x200000000000002000000000000080000000000008000000000002000000000002000000000008000000000080000000040000000004200000001c80000001c80000003a0000007b0000012c00001ec00003100003b00002c0006c000f000f003c01c03030c0 [
checkedPack [
(2,0,63,[]),(2,1,34,[]),(3,0,3384222,[17,13,97,19,31,53,613,11,17,31,179,5011,6359,13,31,37,17,11,157,31,739,19]),(3,1,1978513,[353,1451,397,17,419,13,271,59,11,1493,37,17,3533,337,19,5333,199,13,11,17,239]),(4,0,2446,[17,3,83,3,47,313,31,3,17,3,13,5]),(4,1,54,[]),
(5,0,196508,[59,719,31,7,11,1783,7,31,199,7,71,79,7,691,11,7,227,31]),(5,1,1932,[103,7,0,43,7,11,47,7,0,19,7]),(5,2,18033,[71,7,271,11,31,79,67,7,59,31,7,103,19,7,31]),(6,0,39,[]),(6,1,30,[]),(6,2,55,[]),
(6,3,30,[]),(7,0,5256,[3,263,3,5,107,97,3,5,3,137,37,5,3]),(7,1,4486,[5,3,73,3,5,23,41,3,5,3,401,73,5]),(7,2,655,[3,5,3,73,1231,5,3,79,3,0]),(7,3,234,[3,5,443,23,3,5,0,0]),(8,0,1405,[11,0,0,67,29,0,41,0,13,0,11]),
(8,1,55,[]),(8,2,207,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(8,3,56,[]),(9,0,219,[0,0,0,0,0,0,0,0]),(9,1,544,[0,5,83,0,0,5,97,43,29,0]),(9,3,903,[5,29,0,0,19,37,43,0,5,0]),(9,4,3952,[173,113,5,269,0,0,5,0,0,0,5,43]),(10,0,63,[]),
(10,1,42,[]),(10,3,22,[]),(11,0,441,[0,0,13,0,113,0,83,61,0]),(11,1,88,[]),(11,3,1375,[67,0,127,43,227,53,13,0,167,127,0]),(11,4,139,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(11,5,12846,[0,163,331,0,0,53,79,59,0,97,0,29,0,313]),(12,0,147,[0,0,0,0,0,0,0,0]),(12,4,19,[]),(12,5,60,[]),(13,0,169,[0,0,0,0,0,0,0,0]),(13,1,156,[0,0,0,0,0,0,0,0]),
(13,3,15,[]),(13,4,90,[]),(13,5,91,[]),(13,6,47,[]),(14,0,55,[]),(14,1,30,[]),
(14,3,58,[]),(14,6,23,[]),(15,0,42,[]),(15,1,31,[]),(15,3,255,[0,0,0,0,0,0,0,0]),(15,4,67,[]),
(15,5,22,[]),(15,6,21,[])] (by decide +kernel),
checkedPack [
(16,1,60,[]),(16,3,28,[]),(16,4,21,[]),(16,5,22,[]),(17,1,46,[]),(17,4,39,[]),
(17,5,47,[]),(17,6,23,[]),(18,1,34,[]),(18,4,19,[]),(18,5,22,[]),(18,6,21,[]),
(19,1,43,[]),(19,6,99,[]),(20,6,23,[]),(21,1,43,[]),(22,1,30,[]),(23,1,31,[]),
(24,1,46,[]),(25,1,49,[])] (by decide +kernel),
checkedPack [
(26,1,34,[]),(27,1,43,[]),(28,1,60,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (splitAll 6 (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))))),
groupProof (0) 0x10000000000001000000000000480000000000680000000001f0000000001f0000000003c000000007c00000001d00000001700000006c0000007e000001f800000f800003e00003e00007800078001e000e003c01c06030c0 [
checkedPack [
(2,0,6222,[7,139,3,7,3,11,7,19,3,7,3,59,7]),(2,1,23,[]),(3,0,196,[521,311,19,137,13,263,353,0]),(3,1,55832434,[13,17,23,47,61,1559,19,379,887,43,41,89,13,23,239,109,277,17,397,743,911,71,89,43,13,17]),(4,1,21735,[7,5,13,7,239,463,7,157,23,5,223,47,7,5,13]),(4,2,95,[]),
(5,0,120,[]),(5,1,26582,[163,3,17,3,31,29,61,3,109,3,17,1913,271,3,31]),(5,2,13641,[3,163,227,31,3,73,3,61,31,29,3,83,3,31]),(6,0,67,[]),(6,1,63,[]),(6,2,578441,[677,2411,5,107,23,401,227,11,29,113,5,491,41,53,5,17,1061,11,5,233]),
(6,3,34,[]),(7,1,2761,[43,41,0,29,97,353,0,89,11,103,149,0]),(7,2,1416,[43,0,31,0,89,0,0,31,0,11,0]),(7,3,1669,[29,43,0,0,0,0,11,0,53,0,41]),(8,1,169,[0,0,0,0,0,0,0,0]),(8,2,6222,[7,139,3,7,3,11,7,19,3,7,3,59,7]),
(8,3,375,[7,47,3,7,3,11,7,59,0]),(8,4,23,[])] (by decide +kernel),
checkedPack [
(9,1,820,[7,5,127,7,23,5,7,53,109,7]),(9,2,1161,[5,13,23,7,5,31,7,47,5,7,0]),(9,3,120,[]),(9,4,383,[5,7,29,13,7,127,103,7,0]),(10,1,87,[]),(10,2,6729,[37,157,31,179,0,0,11,31,0,0,53,0,31]),
(10,3,46,[]),(10,4,6706,[11,0,311,0,0,0,71,0,0,73,11,59,0]),(11,1,59,[]),(11,2,387,[3,7,3,127,7,67,3,0,0]),(11,3,120,[]),(11,4,124,[]),
(11,5,189,[0,0,0,0,0,0,0,0]),(12,1,420,[17,89,0,23,0,0,19,0,0])] (by decide +kernel),
checkedPack [
(12,2,247,[0,0,0,0,0,0,0,0]),(12,3,196,[0,0,0,0,0,0,0,0]),(12,4,43,[]),(12,5,336,[17,0,13,0,0,0,0,0,0]),(13,1,121,[]),(13,2,347,[0,0,0,0,0,0,0,0,0]),
(13,3,364,[103,11,0,0,0,0,0,0,0]),(13,4,172,[0,0,0,0,0,0,0,0]),(13,5,84,[]),(14,1,35,[]),(14,2,477,[3,13,3,59,479,5,3,0,0]),(14,3,34,[]),
(14,4,121,[]),(14,5,39,[]),(14,6,225,[0,0,0,0,0,0,0,0]),(15,1,141,[0,0,0,0,0,0,0,0]),(15,2,112,[]),(15,3,130,[0,0,0,0,0,0,0,0]),
(15,4,99,[]),(15,5,899,[21557,61,4297,73,41,1601,19,83,359,0])] (by decide +kernel),
checkedPack [
(15,6,55,[]),(16,2,819,[0,5,0,0,7,5,23,0,0,0]),(16,3,162,[0,0,0,0,0,0,0,0]),(16,5,60,[]),(16,6,120,[]),(17,2,92,[]),
(17,3,42,[]),(17,4,118,[]),(17,6,60,[]),(18,2,109,[]),(18,4,60,[]),(18,5,28,[]),
(18,6,61,[]),(19,2,45,[]),(19,3,46,[]),(19,4,34,[]),(19,5,28,[]),(19,6,28,[]),
(20,2,63,[]),(20,3,45,[])] (by decide +kernel),
checkedPack [
(20,4,23,[]),(20,5,120,[]),(21,2,47,[]),(21,3,46,[]),(21,4,409,[0,0,0,0,0,0,0,0,0]),(21,5,74,[]),
(21,6,127,[]),(22,2,69,[]),(22,3,42,[]),(22,4,49,[]),(22,5,39,[]),(22,6,76,[]),
(23,3,59,[]),(23,5,138,[0,0,0,0,0,0,0,0]),(23,6,141,[0,0,0,0,0,0,0,0]),(24,3,49,[]),(24,6,67,[]),(25,6,34,[]),
(26,6,34,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (splitAll 6 (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))))),
groupProof (1) 0x200000000000002000000000000080000000000008000000000002000000000002000000000008000000000080000000040000000004200000001c80000001c80000003a0000007b0000012c00001ec00003100003b00002c0006c000f000f003c01c03030c0 [
checkedPack [
(2,0,63,[]),(2,1,34,[]),(3,0,3384222,[17,13,97,19,31,53,613,11,17,31,179,5011,6359,13,31,37,17,11,157,31,739,19]),(3,1,1978513,[353,1451,397,17,419,13,271,59,11,1493,37,17,3533,337,19,5333,199,13,11,17,239]),(4,0,2446,[17,3,83,3,47,313,31,3,17,3,13,5]),(4,1,54,[]),
(5,0,196508,[59,719,31,7,11,1783,7,31,199,7,71,79,7,691,11,7,227,31]),(5,1,1932,[103,7,0,43,7,11,47,7,0,19,7]),(5,2,18033,[71,7,271,11,31,79,67,7,59,31,7,103,19,7,31]),(6,0,39,[]),(6,1,30,[]),(6,2,55,[]),
(6,3,30,[]),(7,0,5256,[3,263,3,5,107,97,3,5,3,137,37,5,3]),(7,1,4486,[5,3,73,3,5,23,41,3,5,3,401,73,5]),(7,2,655,[3,5,3,73,1231,5,3,79,3,0]),(7,3,234,[3,5,443,23,3,5,0,0]),(8,0,1405,[11,0,0,67,29,0,41,0,13,0,11]),
(8,1,55,[]),(8,2,207,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(8,3,56,[]),(9,0,219,[0,0,0,0,0,0,0,0]),(9,1,544,[0,5,83,0,0,5,97,43,29,0]),(9,3,903,[5,29,0,0,19,37,43,0,5,0]),(9,4,3952,[173,113,5,269,0,0,5,0,0,0,5,43]),(10,0,63,[]),
(10,1,42,[]),(10,3,22,[]),(11,0,441,[0,0,13,0,113,0,83,61,0]),(11,1,88,[]),(11,3,1375,[67,0,127,43,227,53,13,0,167,127,0]),(11,4,139,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(11,5,12846,[0,163,331,0,0,53,79,59,0,97,0,29,0,313]),(12,0,147,[0,0,0,0,0,0,0,0]),(12,4,19,[]),(12,5,60,[]),(13,0,169,[0,0,0,0,0,0,0,0]),(13,1,156,[0,0,0,0,0,0,0,0]),
(13,3,15,[]),(13,4,90,[]),(13,5,91,[]),(13,6,47,[]),(14,0,55,[]),(14,1,30,[]),
(14,3,58,[]),(14,6,23,[]),(15,0,42,[]),(15,1,31,[]),(15,3,255,[0,0,0,0,0,0,0,0]),(15,4,67,[]),
(15,5,22,[]),(15,6,21,[])] (by decide +kernel),
checkedPack [
(16,1,60,[]),(16,3,28,[]),(16,4,21,[]),(16,5,22,[]),(17,1,46,[]),(17,4,39,[]),
(17,5,47,[]),(17,6,23,[]),(18,1,34,[]),(18,4,19,[]),(18,5,22,[]),(18,6,21,[]),
(19,1,43,[]),(19,6,99,[]),(20,6,23,[]),(21,1,43,[]),(22,1,30,[]),(23,1,31,[]),
(24,1,46,[]),(25,1,49,[])] (by decide +kernel),
checkedPack [
(26,1,34,[]),(27,1,43,[]),(28,1,60,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (splitAll 6 (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel)))))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled2_1 : ImpossibleSlice 2 1 :=
  solveGrid facts2_1 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts3_0 : List (SolvedCross 3 0) := [
groupProof (-1) 0x4000000000004000000000010000000000100000000004000000000400000000100000000100000000c0000000c00000030000003000000e00000e00003800038000e000e00380180703000 [
checkedPack [
(3,0,0,[1,1]),(3,1,10867,[5,13,7,239,463,7,157,23,5,223,47,7,5,13]),(4,0,0,[1,1]),(4,1,650385,[13,17,29,3467,7,73,107,7,61,17,7,359,13,7,73,1187,7,17,19,7]),(4,2,146218,[127,149,7,13,19,7,17,127,7,241,271,7,29,73,17,13,41,7]),(5,1,10518448,[31,277,149,541,593,31,17,11,29,23531,31,241,167,53,17,31,7907,491,9227,331,31,1097,17,1993]),
(5,2,5826009,[41,1429,31,317,827,73,439,11,3259,1213,10559,109,31,3023,73,17,197,11,1753,29,41,67,31]),(6,1,418586,[19,191,1619,127,241,5,1933,43,181,5,127,37,47,5,5077,97,193,5,19])] (by decide +kernel),
checkedPack [
(6,2,13593783,[5,223,383,127,5,37,821,1873,0,47,127,97,5,1601,193,19,5,127,2969,4729,5,653,29,2377])] (by decide +kernel),
checkedPack [
(6,3,96820,[113,73,5,47,269,67,5,19,83,41,5,601,919,1153,233,1609,43])] (by decide +kernel),
checkedPack [
(7,1,200346,[397,233,0,17,0,13,11,113,31,137,131,17,53,31,0,19,11,13])] (by decide +kernel),
checkedPack [
(7,2,207513,[1913,31,97,13,11,617,31,71,853,19,59,31,37,317,11,13,31,113]),(7,3,7770,[13,251,17,19,11,0,79,353,137,179,17,193,13]),(8,1,19018,[19,5,11,89,7,5,67,7,97,5,7,17,11,7,89]),(8,2,9702,[227,7,0,5,7,17,19,5,0,43,7,5,103,7]),(8,3,3719,[7,11,97,5,103,17,7,5,37,7,19,5]),(9,1,367569,[0,59,83,89,73,997,11,61,79,29,103,499,643,73,67,241,11,19,373])] (by decide +kernel),
checkedPack [
(9,2,81123,[0,457,23,307,19,11,0,41,29,977,0,0,0,23,0,11,0])] (by decide +kernel),
checkedPack [
(9,3,2225872,[127,103,59,29,67,0,73,127,577,11,23,0,61,89,127,73,157,19,193,0,173,23])] (by decide +kernel),
checkedPack [
(10,1,5496,[17,7,67,0,7,223,0,7,17,0,7,113,41]),(10,2,768,[7,193,0,7,113,17,0,0,0,0]),(10,3,3591,[7,67,73,7,103,83,7,71,239,7,0,73]),(11,1,60,[]),(11,2,555,[0,13,7,5,29,7,31,0,0,0]),(11,3,4935,[53,7,5,173,7,157,5,7,13,31,5,421,71]),
(12,1,8694,[19,23,137,89,37,139,41,0,43,241,101,0,23,0]),(12,2,23538,[0,0,23,53,31,137,859,439,619,31,59,277,19,23,31]),(12,3,245,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(13,2,47997,[1613,31,0,5,11,101,31,5,71,41,691,5,0,0,11,5]),(13,3,972,[5,0,0,0,5,11,0,43,5,79]),(14,2,1578,[0,0,83,29,17,0,103,13,23,0,0]),(14,3,5073,[0,17,229,13,271,0,53,0,0,17,0,0,0]),(15,2,63,[]),(15,3,6291,[0,13,7,0,0,7,73,0,7,29,0,7,19])] (by decide +kernel),
checkedPack [
(16,2,1404,[11,13,0,179,31,5,19,23,0,5,0]),(16,3,42,[]),(17,2,405,[0,0,0,0,0,0,0,0,0]),(18,2,468,[0,0,0,0,0,0,0,0,0]),(19,2,951,[11,17,0,29,97,0,0,0,103,0]),(20,2,106,[]),
(21,2,414,[0,0,0,0,0,0,0,0,0]),(22,2,108,[]),(23,2,176,[0,0,0,0,0,0,0,0]),(24,2,51,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (0) 0x6000000180000000000006000006000000000180006000000180180202000 [
checkedPack [
(3,1,47195,[19,7,167,463,7,11,271,7,59,31,7,47,311,7,31,11]),(4,1,24,[]),(5,1,55,[]),(5,2,108,[]),(6,1,17466,[53,7,5,61,7,37,5,7,23,13,7,157,223,7,5]),(6,2,913,[61,7,13,31,7,5,29,7,31,5]),
(8,1,97,[]),(8,2,162,[0,0,0,0,0,0,0,0]),(9,1,1274,[17,5,137,0,131,179,0,11,17,5,0]),(9,2,91,[]),(11,1,28,[]),(11,2,57,[]),
(12,1,29,[]),(12,2,184,[0,0,0,0,0,0,0,0]),(14,1,28,[]),(14,2,30,[]),(15,1,29,[]),(15,2,93,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x200000000000200000000000800000000008000000000200000000020000000008000000008000000060000000600000018000001800000700000700001c0001c00070007003c01c0703000 [
checkedPack [
(3,0,10867,[5,13,7,239,463,7,157,23,5,223,47,7,5,13]),(3,1,13977,[7,23,13,5,61,29,7,5,31,7,173,5,7,31]),(4,0,650385,[13,17,29,3467,7,73,107,7,61,17,7,359,13,7,73,1187,7,17,19,7]),(4,1,146218,[127,149,7,13,19,7,17,127,7,241,271,7,29,73,17,13,41,7]),(4,2,146218,[127,149,7,13,19,7,17,127,7,241,271,7,29,73,17,13,41,7]),(5,0,10518448,[31,277,149,541,593,31,17,11,29,23531,31,241,167,53,17,31,7907,491,9227,331,31,1097,17,1993]),
(5,1,5826009,[41,1429,31,317,827,73,439,11,3259,1213,10559,109,31,3023,73,17,197,11,1753,29,41,67,31]),(5,2,231,[97,367,17,1787,1723,11,103,0]),(6,0,418586,[19,191,1619,127,241,5,1933,43,181,5,127,37,47,5,5077,97,193,5,19])] (by decide +kernel),
checkedPack [
(6,1,13593783,[5,223,383,127,5,37,821,1873,0,47,127,97,5,1601,193,19,5,127,2969,4729,5,653,29,2377])] (by decide +kernel),
checkedPack [
(6,2,96820,[113,73,5,47,269,67,5,19,83,41,5,601,919,1153,233,1609,43]),(6,3,96820,[113,73,5,47,269,67,5,19,83,41,5,601,919,1153,233,1609,43])] (by decide +kernel),
checkedPack [
(7,0,200346,[397,233,0,17,0,13,11,113,31,137,131,17,53,31,0,19,11,13])] (by decide +kernel),
checkedPack [
(7,1,207513,[1913,31,97,13,11,617,31,71,853,19,59,31,37,317,11,13,31,113]),(7,2,7770,[13,251,17,19,11,0,79,353,137,179,17,193,13]),(8,0,19018,[19,5,11,89,7,5,67,7,97,5,7,17,11,7,89]),(8,1,9702,[227,7,0,5,7,17,19,5,0,43,7,5,103,7]),(8,2,3719,[7,11,97,5,103,17,7,5,37,7,19,5]),(9,0,367569,[0,59,83,89,73,997,11,61,79,29,103,499,643,73,67,241,11,19,373])] (by decide +kernel),
checkedPack [
(9,1,81123,[0,457,23,307,19,11,0,41,29,977,0,0,0,23,0,11,0])] (by decide +kernel),
checkedPack [
(9,2,2225872,[127,103,59,29,67,0,73,127,577,11,23,0,61,89,127,73,157,19,193,0,173,23])] (by decide +kernel),
checkedPack [
(10,0,5496,[17,7,67,0,7,223,0,7,17,0,7,113,41]),(10,1,768,[7,193,0,7,113,17,0,0,0,0]),(10,2,3591,[7,67,73,7,103,83,7,71,239,7,0,73]),(11,0,60,[]),(11,1,555,[0,13,7,5,29,7,31,0,0,0]),(11,2,4935,[53,7,5,173,7,157,5,7,13,31,5,421,71]),
(12,0,8694,[19,23,137,89,37,139,41,0,43,241,101,0,23,0]),(12,1,23538,[0,0,23,53,31,137,859,439,619,31,59,277,19,23,31]),(12,2,245,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(13,1,47997,[1613,31,0,5,11,101,31,5,71,41,691,5,0,0,11,5]),(13,2,972,[5,0,0,0,5,11,0,43,5,79]),(14,1,1578,[0,0,83,29,17,0,103,13,23,0,0]),(14,2,5073,[0,17,229,13,271,0,53,0,0,17,0,0,0]),(15,1,63,[]),(15,2,6291,[0,13,7,0,0,7,73,0,7,29,0,7,19])] (by decide +kernel),
checkedPack [
(16,1,1404,[11,13,0,179,31,5,19,23,0,5,0]),(16,2,42,[]),(17,1,405,[0,0,0,0,0,0,0,0,0]),(18,1,468,[0,0,0,0,0,0,0,0,0]),(19,1,951,[11,17,0,29,97,0,0,0,103,0]),(20,1,106,[]),
(21,1,414,[0,0,0,0,0,0,0,0,0]),(22,1,108,[]),(23,1,176,[0,0,0,0,0,0,0,0]),(24,1,51,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled3_0 : ImpossibleSlice 3 0 :=
  solveGrid facts3_0 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts3_1 : List (SolvedCross 3 1) := [
groupProof (-1) 0x8000000000000000020000000000000000208000000000000008200000000000000c20000000000000308000000000000348000000000000da000000000000da00000000000369000000000036d00000000005b4000000000db4000000003658000000016d800000003b600000003b60000000ad80000005d8000001f6000000f6000003f800001f800007f00003f0000fc0007c001f000f003c01c0703000 [
checkedPack [
(3,0,10867,[5,13,7,239,463,7,157,23,5,223,47,7,5,13]),(3,1,21735,[7,5,13,7,239,463,7,157,23,5,223,47,7,5,13]),(4,0,650385,[13,17,29,3467,7,73,107,7,61,17,7,359,13,7,73,1187,7,17,19,7]),(4,1,112360,[61,19,139,7,13,337,7,239,491,7,1229,17,7,197,211,7,13]),(4,2,103796,[7,937,149,7,769,211,7,283,17,7,29,13,7,479,139,7,17]),(5,0,10518448,[31,277,149,541,593,31,17,11,29,23531,31,241,167,53,17,31,7907,491,9227,331,31,1097,17,1993]),
(5,1,16386474,[17,11,73,41,7541,613,53,163,17,211,199,73,37,389,311,97,17,179,149,107,73,11,10079,41]),(5,2,491141,[73,31,1847,5081,41,5077,31,11,877,73,29,31,109,167,107,43,31,11,73]),(6,0,418586,[19,191,1619,127,241,5,1933,43,181,5,127,37,47,5,5077,97,193,5,19]),(6,1,888111,[37,19,43,5,73,971,383,23003,103,241,41,5,4003,73,7001,5,43,29,1601,5]),(6,2,2508839,[5,73,19,2711,41,1619,6791,173,5,191,73,3727,5,97,43,1009,5,1171,1279,73,5,181]),(6,3,5342613,[241,223,5,269,37,307,5,43,103,1291,5,191,109,197,67,47,19,173,5,2417,877,43,5])] (by decide +kernel),
checkedPack [
(7,0,200346,[397,233,0,17,0,13,11,113,31,137,131,17,53,31,0,19,11,13])] (by decide +kernel),
checkedPack [
(7,1,6199220,[17,11,73,53,19,31,173,13,17,5573,31,11,1213,1699,3613,31,17,1013,97,13,31,11,19]),(7,2,737,[19,17,419,2917,577,13,2693,2437,11,17]),(7,3,2771,[11,31,151,19,193,59,31,17,37,13,11,31]),(8,0,19018,[19,5,11,89,7,5,67,7,97,5,7,17,11,7,89]),(8,1,10244,[5,61,7,11,5,7,19,0,5,191,43,7,5,11]),(8,2,13017,[7,17,19,5,263,97,7,5,227,7,11,5,7,43]),
(8,3,43900,[5,11,61,7,5,17,7,43,5,7,113,11,5,17,19,7]),(8,4,8629,[5,7,137,19,7,0,17,7,5,11,7,79,5,7]),(9,0,367569,[0,59,83,89,73,997,11,61,79,29,103,499,643,73,67,241,11,19,373]),(9,1,284767,[97,83,3319,1117,11,89,2029,23,1109,53,163,19,599,1033,389,2141,89,29,23]),(9,2,9332,[191,89,19,0,0,227,11,0,0,0,0,0,29,83])] (by decide +kernel),
checkedPack [
(9,3,1671,[11,67,41,0,79,227,0,19,53,0,11]),(9,4,31468,[79,0,89,269,11,0,23,137,19,0,0,1307,199,59,11]),(10,0,5496,[17,7,67,0,7,223,0,7,17,0,7,113,41]),(10,1,91,[]),(10,2,2030,[0,23,7,17,0,7,157,83,0,0,59]),(10,3,2269,[229,23,7,461,151,7,71,0,7,59,179,0]),
(10,4,3604,[0,193,7,157,101,7,167,97,7,23,37,7])] (by decide +kernel),
checkedPack [
(10,5,12485,[23,227,59,97,0,41,449,37,0,0,67,23,0,0]),(11,0,60,[]),(11,1,277,[0,0,0,0,0,0,0,0,0]),(11,2,9205,[7,5,31,7,701,5,7,31,29,5,13,23,7,173]),(11,3,13977,[7,23,13,5,61,29,7,5,31,7,173,5,7,31]),(11,4,1747,[5,61,29,7,5,31,7,173,5,7,31]),
(11,5,14105,[5,29,7,47,71,7,31,0,5,0,53,31,5,37]),(12,0,8694,[19,23,137,89,37,139,41,0,43,241,101,0,23,0])] (by decide +kernel),
checkedPack [
(12,1,25555,[0,19,0,0,23,37,31,269,61,0,53,31,443,521,0]),(12,2,122,[]),(12,3,30903,[23,0,31,127,263,19,0,31,839,197,43,23,31,0,101])] (by decide +kernel),
checkedPack [
(12,4,484315,[929,53,61,31,2213,769,37,113,31,19,127,5059,3671,31,41,269,0,127,31]),(12,5,2387,[107,23,23831,37,131,2141,1787,19,101,1103,43,3391]),(12,6,1413,[0,0,53,59,19,277,0,23,37,0,113]),(13,1,23132,[103,97,5,0,43,1301,5,0,557,0,5,0,11,163,5]),(13,2,6326,[163,5,11,31,113,0,149,79,31,5,0,613,11])] (by decide +kernel),
checkedPack [
(13,3,2283,[11,241,5,0,0,0,2699,0,151,113,5,0]),(13,4,49,[]),(13,5,40877,[31,751,389,89,5,31,193,0,5,11,31,0,5,197,89,31]),(13,6,84,[]),(14,1,340,[0,0,0,0,0,0,0,0,0]),(14,2,2069,[23,29,17,0,229,59,0,293,97,13,17,0]),
(14,3,486,[13,101,0,29,0,0,103,0,0]),(14,4,5317,[109,0,89,0,17,107,0,29,59,0,13,131,17]),(14,5,206,[0,0,0,0,0,0,0,0]),(14,6,225,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(14,7,6880,[0,53,0,17,31,0,13,23,0,31,977,17,83]),(15,1,931,[239,17,41,7,0,19,7,101,29,7]),(15,2,95,[]),(15,4,117,[]),(15,5,735,[7,173,19,7,13,0,7,0,17,0]),(15,6,174,[0,0,0,0,0,0,0,0]),
(15,7,3541,[17,7,149,29,7,109,13,7,17,43,7,83]),(16,1,1882,[151,13,5,199,41,29,11,19,113,23,5]),(16,2,2717,[0,0,5,0,11,0,499,29,13,139,5,19]),(16,4,80,[]),(16,5,773,[31,0,5,0,11,31,5,0,0,0]),(16,6,462,[0,43,5,0,67,0,0,0,0]),
(16,7,250,[0,0,0,0,0,0,0,0]),(16,8,277,[0,0,0,0,0,0,0,0,0]),(17,1,155,[0,0,0,0,0,0,0,0]),(17,2,77,[]),(17,4,111,[]),(17,5,3467,[23,0,0,31,47,13,37,61,31,0,0,23]),
(17,6,57,[])] (by decide +kernel),
checkedPack [
(17,8,962,[23,157,7,0,103,7,0,31,7,0]),(18,1,139,[0,0,0,0,0,0,0,0]),(18,2,98,[]),(18,4,60,[]),(18,5,62,[]),(18,7,148,[0,0,0,0,0,0,0,0]),
(18,9,1239,[5,0,107,7,5,11,7,0,5,7,0]),(19,1,500,[0,0,0,0,0,0,0,0,0]),(19,2,464,[0,0,0,0,0,0,0,0,0]),(19,4,577,[0,53,17,29,47,0,0,0,0,0]),(19,5,2093,[16741,29,73,47,11,16493,1249,17,241,12653,43,0]),(19,7,5794,[439,29,47,0,0,11,107,0,0,67,0,0,0]),
(19,8,1193,[31,0,97,29,0,31,0,0,103,11,0]),(19,9,1722,[31,0,0,0,0,31,11,17,29,0,31]),(20,1,1506,[31,0,0,13,11,31,0,0,0,37,0]),(20,2,110,[])] (by decide +kernel),
checkedPack [
(20,4,1918,[11,31,89,0,97,0,23,0,13,0,11]),(20,5,743,[0,0,191,97,43,0,0,11,0,0]),(20,7,25,[]),(20,8,80,[]),(20,9,114,[]),(21,1,3384,[5,17,0,127,5,149,109,23,5,17,127,317]),
(21,2,3106,[0,17,227,5,293,131,0,5,0,17,271,5]),(21,4,148,[0,0,0,0,0,0,0,0]),(21,5,98,[]),(21,7,63,[]),(21,8,35,[]),(21,10,40,[]),
(22,1,922,[17,0,167,0,251,0,0,53,17,0]),(22,2,60,[]),(22,4,1012,[41,163,0,7,0,17,7,47,0,0]),(22,7,75,[]),(22,8,77,[]),(22,10,151,[0,0,0,0,0,0,0,0]),
(22,11,40,[]),(23,2,113,[])] (by decide +kernel),
checkedPack [
(23,4,174,[0,0,0,0,0,0,0,0]),(23,5,233,[0,0,0,0,0,0,0,0]),(23,7,113,[]),(23,8,50,[]),(23,10,25,[]),(23,11,1484,[5,0,0,197,5,0,97,0,5,0,0]),
(24,2,62,[]),(24,4,60,[]),(24,5,68,[]),(24,7,87,[]),(24,8,84,[]),(24,10,397,[0,0,0,0,0,0,0,0,0]),
(25,2,68,[]),(25,4,662,[0,0,0,0,0,0,0,0,0,0]),(25,5,80,[]),(25,7,88,[]),(25,8,29,[]),(25,10,40,[]),
(25,11,166,[0,0,0,0,0,0,0,0]),(26,2,194,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(26,5,126,[]),(26,7,340,[0,0,0,0,0,0,0,0,0]),(26,8,98,[]),(26,10,91,[]),(26,11,40,[]),(27,5,139,[0,0,0,0,0,0,0,0]),
(27,7,97,[]),(27,8,194,[0,0,0,0,0,0,0,0]),(27,10,46,[]),(27,11,98,[]),(28,5,35,[]),(28,7,70,[]),
(28,8,131,[0,0,0,0,0,0,0,0]),(28,10,40,[]),(28,11,29,[]),(29,5,122,[]),(29,8,131,[0,0,0,0,0,0,0,0]),(29,10,111,[]),
(29,11,40,[]),(30,5,275,[0,0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(30,10,49,[]),(30,11,244,[0,0,0,0,0,0,0,0]),(31,5,75,[]),(31,10,46,[]),(31,11,77,[]),(32,5,138,[0,0,0,0,0,0,0,0]),
(32,11,50,[]),(33,5,77,[]),(33,11,114,[]),(34,11,35,[]),(35,11,131,[0,0,0,0,0,0,0,0])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (by decide +kernel))))))))))))),
groupProof (0) 0x1000000000000000000000000000000010400000000000000000000000000000410000000000000000000000000000041000000000000000000000000000010400000000000000000000000000010400000000000000000000000000041000000000000000000000000000c10000000000000000000000000030400000000000000000000000003040000000000000000000000000c10000000000000000000000000810000000000000000000000003040000000000000000000000030400000000000000000000002c100000000000000000000002c10000000000000000000000b04000000000000000000000b0400000000000000000000241800000000000000000002c180000000000000000000b260000000000000000000a260000000000000000002c98000000000000000002c9800000000000000000b660000000000000000036600000000000000002d980000000000000002d98000000000000000966000000000000000be6000000000000002f98000000000000027180000000000000bf60000000000000ff60000000000003fd8000000000001ec800000000000ff600000000000ffe00000000001ff80000000003ff8000000000f7e000000000ffe000000001ff000000001fb800000003fe00000003fe0000000ff80000007f8000000fe000000fe000003f800001f800007e00003f0000f800078001f000f003c01c0703000 [
checkedPack [
(3,0,47195,[19,7,167,463,7,11,271,7,59,31,7,47,311,7,31,11]),(3,1,7152,[7,239,31,7,19,43,7,31,11,7,151,23,7]),(4,0,289220,[2411,5,107,23,401,227,11,29,113,5,491,41,53,5,17,1061,11,5,233]),(4,1,190981,[11,89,107,59,23,5,491,167,41,5,11,461,89,5,47,23,71,5]),(4,2,218772,[5,467,17,41,5,11,173,593,5,29,17,107,83,53,401,11,5,47]),(5,0,75,[]),
(5,1,19367,[337,7,127,11,7,29,13,7,89,127,7,71,397,11,73]),(5,2,395977,[389,7,13,37,7,59,73,7,41,103,127,11,191,7,13,73,7,127,29]),(6,0,6745,[7,23,239,7,5,269,7,71,5,7,53,31,5]),(6,1,13977,[7,23,13,5,61,29,7,5,31,7,173,5,7,31]),(6,2,21735,[7,5,13,7,239,463,7,157,23,5,223,47,7,5,13]),(6,3,19989,[13,7,293,5,7,509,367,5,23,31,1327,5,37,7,31]),
(7,0,105,[]),(7,1,2795854842,[18731,5023,311,503,59,233,151,1847,47,16693,13,79,157799,97,463,1907,83,157,20341,67,1409,151,13,80363,5573,14831,61,29,91807,2503,20477,47]),(7,2,158180502,[151,67,13,127,3581,83,29,233,937,4919,127,43,1831,10799,13,151,3541,127,79,887,617,59,33569,53,127,43,13,131]),(7,3,8557169401,[73,79,13,127,487,12491,29,1997,47791,73,127,59,557,53,13,9973,227,127,73,349,181,5507,3947,26591,127,4159,13,73,61,10627,149,127,1153]),(8,0,70,[]),(8,1,1561609,[43,17,23,257,47,113,1693,239,71,17,421,4021,331,23,37,4099,283,13,569,257,137]),
(8,2,27977274,[17,383,239,257,13,43,61,89,47,3469,23,1823,19,4933,1237,1069,13,1097,89,43,593,23,2129,71,17]),(8,3,22437790,[157,3089,17,19219,19,719,11437,67,239,47,17,1459,41,37,599,23,43,881,17,359,61,2633,19,4219,71])] (by decide +kernel),
checkedPack [
(8,4,316,[0,0,0,0,19,17,23,0,0]),(9,1,1513590,[5,53,761,17,5,89,71,263,47,11,359,17,5,269,23,101,5,4259,311,17,5]),(9,2,1599922,[5,233,89,17,5,53,419,23,5,11,401,17,0,89,353,41,5,857,23,11,5]),(9,3,190981,[11,89,107,59,23,5,491,167,41,5,11,461,89,5,47,23,71,5]),(9,4,475287,[23,17,5,173,317,89,5,11,101,17,5,23,557,131,5,29,89,11,41]),(10,1,3015094,[7,73,19,7,41,83,107,811,1663,7,73,193,7,16903,1877,7,401,719,7,73,19,7]),
(10,2,3346593,[7,719,73,7,2081,457,7,53,61,7,947,73,7,19,139,83,5527,7927,7,449,73,7])] (by decide +kernel),
checkedPack [
(10,3,1233666,[0,127,19,7,3823,331,7,3019,127,7,71,193,7,61,359,7,83,2383,7,41,19]),(10,4,16536153,[197,19,71,7,557,6073,7,73,53,7,2011,97,7,103,433,7,73,173,7,19,683,41,7517,337]),(10,5,45,[]),(11,0,95,[]),(11,1,7075585,[5,13,73,227,5,1279,31,18461,5,10009,107,31,83,13,131,1427,5,67,359,1091,5,31,53]),(11,2,2032711,[4481,1151,347,331,31,2339,13,5,431,31,2411,5,2591,643,31,5,61,53,13,5,3229]),
(11,3,4160038,[13,5,2243,103,619,5,463,83,239,53,827,89,13,5,449,997,1597,5,163,109,1171,5]),(11,4,14000582,[13,109,5,199,2957,509,5,31,35731,337,131,83,13,67,5,17359,113,31,5,107,823,1279,5,773]),(11,5,2431397,[241,31,13,5,541,107,31,5,83,103,2143,31,193,8419,13,5,31,167,643,5,431,31]),(12,1,369,[43,7,23,11,7,0,0,0,0]),(12,2,23597,[7,167,463,7,11,271,7,59,31,7,47,311,7,31,11]),(12,3,47195,[19,7,167,463,7,11,271,7,59,31,7,47,311,7,31,11]),
(12,4,218225,[139,31,7,1607,2239,7,31,71,7,23,239,7,11,47,487,43,31,7]),(12,5,7152,[7,239,31,7,19,43,7,31,11,7,151,23,7]),(12,6,46,[]),(13,1,817,[7,23,0,7,0,0,7,0,19,0])] (by decide +kernel),
checkedPack [
(13,2,11502,[19,7,23,0,7,0,17,7,0,107,7,0,97,7]),(13,3,5239,[7,23,97,7,101,37,7,163,263,7,131,19,7]),(13,4,91,[]),(13,5,8175,[73,7,0,67,17,0,0,7,0,23,7,163,17]),(13,6,6256,[67,7,37,73,7,0,19,7,23,101,7,31,73]),(14,1,127735,[5,3499,11,101,5,1013,139,107,5,79,991,97,11,311,19,167,5]),
(14,2,151732,[5,73,151,127,5,11,101,47,19,107,73,617,5,137,1451,11,5,127]),(14,3,1645275,[5,6301,12037,127,5,11,109,6703,5,19,127,619,179,79,2963,11,5,127,137,281,5]),(14,4,559720,[47,5,19,643,3001,5,11,73,79,5,641,137,113,5,173,983,11,1621,1627,101]),(14,5,87104,[5,37,19,97,5,109,11,167,5,47,541,677,3847,1613,523,113,5]),(14,6,541507,[127,1153,97,5,3499,677,47,5,19,101,751,42649,1453,4139,127,5,3121,11,173,5]),(14,7,57,[]),
(15,1,14025,[0,11,13,0,31,19,0,233,71,31,17,11,239,0]),(15,2,793,[17,31,0,79,13,0,31,11,17,0]),(15,3,759584,[13,59,3271,17,31,53,1373,73,11,31,313,17,13,97,31,2239,73,19,11,17])] (by decide +kernel),
checkedPack [
(15,4,6790,[0,0,11,0,19,59,0,0,13,199,37,0,11]),(15,5,737,[19,17,419,2917,577,13,2693,2437,11,0]),(15,6,494229,[37,17,13,31,19,3517,151,11,31,17,337,3593,71,31,13,313,97,11,31]),(15,7,37946,[11,233,19,17,31,613,71,271,37,31,11,17,13,0,31,0]),(16,1,710983,[191,59,5,131,23,11,41999,2909,1733,4349,5,1289,71,17,5,11,263,4241,5,587]),(16,2,227,[0,0,0,0,0,0,0,0]),
(16,3,7294,[137,17,11,5,233,467,113,5,59,17,83,5,11]),(16,4,289220,[2411,5,107,23,401,227,11,29,113,5,491,41,53,5,17,1061,11,5,233]),(16,5,11936,[23,5,491,167,41,5,11,461,89,5,47,23,71,5]),(16,6,900,[5,17,0,53,5,0,29,41,5,0]),(16,7,1300,[311,5,17,23,131,5,107,11,113,5,0]),(17,1,1583,[0,83,7,89,53,7,59,31,7,79,0]),
(17,2,1912,[0,137,7,31,73,7,53,0,7,37,61]),(17,3,192125,[31,193,7,79,53,31,0,199,7,37,31,7,367,239,7,31,191,7]),(17,4,88,[]),(17,5,7290,[7,89,73,7,47,53,7,37,97,7,0,73,7])] (by decide +kernel),
checkedPack [
(17,6,158653,[31,7,251,109,7,31,569,7,149,1109,7,0,89,37,139,31,7,83]),(17,7,297,[0,0,0,0,0,0,0,0,0]),(17,8,140923,[31,7,3299,53,7,31,149,7,0,2713,7,383,73,7,1283,31,7,397]),(18,1,469,[0,0,0,0,0,0,0,0,0]),(18,2,6137,[163,181,17,13,47,0,0,0,139,61,17,0,307])] (by decide +kernel),
checkedPack [
(18,3,221236,[23,401,17,761,113,0,0,229,13,37,17,23,43,61,277,281,19,1367]),(18,4,13452,[19,137,0,0,181,0,13,257,307,71,0,37,67,47]),(18,5,27790,[13,233,37,17,61,0,71,263,1223,0,0,17,13,163,157])] (by decide +kernel),
checkedPack [
(18,6,6902,[17,13,0,0,41,23,0,19,17,0,0,113,47]),(18,7,12517,[23,859,89,0,523,71,157,0,0,907,19,13,0,89])] (by decide +kernel),
checkedPack [
(18,8,186089,[613,2039,13,0,19,37,137,23,41,3547,17,157,569,0,13,0,71,0]),(18,9,106,[]),(19,1,21980,[5,1823,7,37,5,7,13,659,5,137,17,7,5,163,7]),(19,2,1023,[13,5,17,227,7,5,43,7,137,5]),(19,3,1975,[5,7,43,163,5,59,37,7,5,13,7]),(19,4,1089,[5,13,17,7,5,43,7,37,5,7,0]),
(19,5,45736,[7,59,13,5,71,17,7,5,163,7,919,5,7,17,13,5]),(19,6,55458,[43,7,5,919,7,3001,5,7,373,149,5,107,1531,7,5,199]),(19,7,138,[0,0,0,0,0,0,0,0]),(19,8,26231,[2111,5,13,37,43,5,17,59,71,5,463,1741,1021,5,13]),(19,9,11544,[5,7,139,37,5,463,881,7,13,97,7,383,5,7]),(20,1,194,[0,0,0,0,0,0,0,0]),
(20,2,62149,[13,67,7,277,43,7,41,71,7,521,157,7,13,37,7,193]),(20,3,398,[0,0,0,0,0,0,0,0,0]),(20,4,267135,[13,7,73,11,7,907,89,59,397,157,7,73,13,7,277,193,7,89,43]),(20,5,75,[]),(20,6,133802,[46811,13,43,7,97,2287,7,523,1049,7,163,179,7,13,89,7,43,547]),(20,7,144,[0,0,0,0,0,0,0,0]),
(20,8,6187,[73,7,41,103,127,11,191,7,13,73,7,127,29])] (by decide +kernel),
checkedPack [
(20,9,122,[]),(21,1,111,[]),(21,2,696,[31,19,17,5,103,31,0,5,0,0]),(21,3,293,[0,0,0,0,0,0,0,0,0]),(21,5,3463,[103,139,5,31,17,19,5,0,31,0,5,13]),(21,6,3007,[19,31,47,5,101,157,31,5,167,0,59,13]),
(21,7,84,[]),(21,8,207,[0,0,0,0,0,0,0,0]),(21,9,1740,[59,73,0,13,0,5,0,0,0,5,73]),(21,10,340,[0,0,0,0,0,0,0,0,0]),(22,2,5362,[31,359,0,29,443,31,89,149,223,0,31,0,0]),(22,3,110,[]),
(22,4,3270,[37,197,113,73,0,0,0,0,0,0,0,0]),(22,5,542,[0,0,0,0,0,0,0,0,0,0]),(22,6,1694,[31,37,229,19,0,31,73,181,113,0,31]),(22,7,1742,[0,0,43,263,157,0,19,37,0,137,89])] (by decide +kernel),
checkedPack [
(22,8,5230,[19,43,211,0,73,157,167,0,199,0,0,0,37]),(22,9,4100,[0,0,193,167,31,601,19,103,241,31,743,0,0]),(22,10,92,[]),(23,1,912,[11,0,0,101,31,0,0,0,0,0]),(23,2,7339,[0,37,31,593,11,313,29,31,101,107,211,733,31]),(23,3,7503,[0,0,271,41,37,457,1213,29,61,11,0,107,439]),
(23,4,6654,[821,0,227,37,139,0,0,11,0,233,0,263,0]),(23,5,8795,[0,211,163,0,29,307,41,11,0,0,929,83,331,0]),(23,6,585,[0,0,0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(23,7,5892,[157,41,0,11,0,0,0,0,83,0,659,151,0]),(23,8,8225,[0,0,0,0,11,0,227,61,0,0,139,0,241,0]),(23,9,91,[]),(23,10,35,[]),(23,11,12897,[0,157,0,0,0,991,0,11,0,163,0,29,0,41])] (by decide +kernel),
checkedPack [
(24,1,477,[0,0,0,0,0,0,0,0,0]),(24,2,312,[0,0,0,0,0,0,0,0,0]),(24,3,455,[0,0,0,0,0,0,0,0,0]),(24,4,9814,[5,13,7,0,5,7,181,79,7,0,53,7,5,13]),(24,5,122,[]),(24,6,6745,[7,23,239,7,5,269,7,71,5,7,53,31,5]),
(24,8,1223,[7,0,5,7,13,0,7,23,71,7,0]),(24,9,5506,[13,431,109,5,31,127,239,5,23,31,61,5,13]),(24,10,946,[0,7,0,5,7,71,0,5,0,0]),(24,11,95,[]),(25,1,98307,[11,0,0,89,293,1307,0,17,41,23,11,113,71,137,89,17,0]),(25,2,310,[0,0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(25,3,532,[0,0,0,0,0,0,0,0,0,0]),(25,4,3707,[0,11,41,0,0,59,563,23,0,0,281,11]),(25,5,1655,[0,0,23,11,0,1949,41,53,0,1373,0]),(25,6,391,[0,0,0,0,0,0,0,0,0]),(25,7,4729,[23,389,29,167,11,0,71,743,41,0,113,23,0]),(25,8,1455,[29,23,0,0,17,149,0,83,0,47,0]),
(25,9,2170,[71,23,53,17,59,41,0,113,101,11,0,0]),(25,10,1820,[59,0,17,83,0,0,41,11,1877,47,17]),(25,11,2391,[17,23,29,179,0,47,11,0,17,89,0,0]),(26,1,50,[]),(26,2,70,[]),(26,3,2772,[5,11,17,7,5,157,7,181,5,7,17,11]),
(26,4,235,[0,0,0,0,0,0,0,0]),(26,5,2771,[17,7,59,83,7,5,139,113,17,5,7,11]),(26,6,88,[]),(26,7,14580,[17,5,139,457,7,5,97,7,17,5,7,83,113,5]),(26,8,460,[0,0,0,0,0,0,0,0,0]),(26,9,644,[0,0,0,0,0,0,0,0,0,0]),
(26,10,45,[]),(27,1,859,[7,11,0,7,103,0,7,83,0,0])] (by decide +kernel),
checkedPack [
(27,2,122,[]),(27,3,510,[0,0,0,0,0,0,0,0,0]),(27,4,924,[7,0,43,7,19,263,7,0,0,0]),(27,5,62,[]),(27,6,144,[0,0,0,0,0,0,0,0]),(27,7,938,[47,23,7,11,31,7,107,67,0,0]),
(27,8,510,[0,0,0,0,0,0,0,0,0]),(27,9,1820,[7,0,71,7,59,11,7,23,0,7,19]),(27,10,1299,[31,7,59,0,7,31,71,7,11,19,0]),(27,11,2143,[31,7,103,0,7,31,23,7,19,11,7,0]),(28,1,1244,[47,13,0,29,0,137,0,61,59,0,0]),(28,2,11842,[151,13,43,0,47,131,0,0,97,29,241,157,313,0]),
(28,4,4073,[127,281,0,43,0,53,67,127,13,59,547,163]),(28,5,730,[0,0,0,0,0,0,0,0,0,0]),(28,6,97,[]),(28,7,105,[]),(28,8,345,[0,0,0,0,0,0,0,0,0]),(28,9,106,[])] (by decide +kernel),
checkedPack [
(28,10,61605,[2579,163,0,13,59,61,127,233,29,0,0,0,0,127,73,13]),(28,11,46,[]),(29,1,167,[0,0,0,0,0,0,0,0]),(29,4,597,[0,0,0,0,0,0,0,0,0,0]),(29,5,239,[0,0,0,0,0,0,0,0]),(29,7,259,[0,0,0,0,0,0,0,0,0]),
(29,8,70,[]),(29,9,1077,[229,59,0,43,0,0,5,19,107,0,0]),(29,10,117,[]),(30,1,418,[0,0,0,0,0,0,0,0,0]),(30,2,234,[0,0,0,0,0,0,0,0]),(30,4,152,[0,0,0,0,0,0,0,0]),
(30,5,75,[])] (by decide +kernel),
checkedPack [
(30,6,25400,[0,0,1511,31,17,61,43,113,31,97,67,0,17,31,523]),(30,7,1127,[31,17,0,0,113,31,149,43,229,0,0]),(30,8,68,[]),(30,9,15986,[67,0,0,479,107,17,113,73,71,29,0,0,0,17]),(30,10,45,[]),(30,11,114,[]),
(31,1,390,[0,0,0,0,0,0,0,0,0]),(31,2,537,[0,0,0,0,0,0,0,0,0,0]),(31,4,84,[]),(31,5,1991,[7,5,19,7,281,163,7,37,101,5,73]),(31,6,250,[0,0,0,0,0,0,0,0]),(31,7,70,[]),
(31,8,967,[5,13,7,103,2833,7,163,41,0,0]),(31,9,1469,[5,7,229,19,5,13,11,7,5,37,0]),(31,10,50,[]),(31,11,1068,[7,173,5,7,67,19,61,13,0,0,0]),(32,1,266,[0,0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(32,2,5672,[17,307,19,23,0,0,0,0,13,0,0,0,0]),(32,4,176,[0,0,0,0,0,0,0,0]),(32,5,1482,[0,13,67,0,17,113,0,0,0,181,0]),(32,6,413,[0,0,0,0,0,0,0,0,0]),(32,7,75,[]),(32,8,70,[]),
(32,9,107,[]),(32,11,46,[]),(33,1,92,[]),(33,2,77,[]),(33,6,2551,[491,0,17,7,0,43,7,0,29,7,17,0]),(33,7,110,[]),
(33,8,95,[]),(33,11,117,[]),(34,1,702,[0,0,0,0,0,0,0,0,0,0]),(34,2,437,[0,0,0,0,0,0,0,0,0]),(34,5,167,[0,0,0,0,0,0,0,0]),(34,6,68,[]),
(34,7,77,[]),(34,8,293,[0,0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(34,9,1099,[5,347,11,7,5,47,7,227,0,0,0]),(34,11,68,[]),(35,1,4030,[59,0,17,23,0,29,223,401,389,0,17,37]),(35,2,199,[0,0,0,0,0,0,0,0]),(35,5,80,[]),(35,6,173,[0,0,0,0,0,0,0,0]),
(35,7,201,[0,0,0,0,0,0,0,0]),(35,8,111,[]),(35,9,3267,[0,499,0,17,29,151,0,0,0,1061,61,17]),(35,11,46,[]),(36,1,98,[]),(36,2,97,[]),
(36,5,298,[0,0,0,0,0,0,0,0,0]),(36,6,467,[0,0,0,0,0,0,0,0,0]),(36,8,298,[0,0,0,0,0,0,0,0,0]),(36,11,366,[0,0,0,0,0,0,0,0,0]),(37,1,201,[0,0,0,0,0,0,0,0]),(37,2,70,[]),
(37,5,82,[]),(37,6,111,[])] (by decide +kernel),
checkedPack [
(37,8,498,[0,0,0,0,0,0,0,0,0]),(37,9,77,[]),(37,11,88,[]),(38,1,502,[0,0,0,0,0,0,0,0,0]),(38,2,82,[]),(38,5,45,[]),
(38,6,1517,[11,7,53,199,7,83,0,7,0,0,0]),(38,8,229,[0,0,0,0,0,0,0,0]),(38,9,91,[]),(38,11,137,[0,0,0,0,0,0,0,0]),(39,1,63,[]),(39,2,105,[]),
(39,5,342,[0,0,0,0,0,0,0,0,0]),(39,6,1315,[5,0,0,23,5,0,0,0,37,0,0]),(39,8,301,[0,0,0,0,0,0,0,0,0]),(39,9,169,[0,0,0,0,0,0,0,0]),(40,1,88,[]),(40,2,84,[]),
(40,5,75,[]),(40,6,46,[])] (by decide +kernel),
checkedPack [
(40,8,144,[0,0,0,0,0,0,0,0]),(40,9,399,[0,0,0,0,0,0,0,0,0]),(40,11,91,[]),(41,1,166,[0,0,0,0,0,0,0,0]),(41,2,107,[]),(41,5,111,[]),
(41,8,103,[]),(41,9,419,[0,0,0,0,0,0,0,0,0]),(41,11,98,[]),(42,1,216,[0,0,0,0,0,0,0,0]),(42,2,239,[0,0,0,0,0,0,0,0]),(42,5,87,[]),
(42,8,145,[0,0,0,0,0,0,0,0]),(42,9,120,[]),(42,11,60,[]),(43,1,207,[0,0,0,0,0,0,0,0]),(43,2,217,[0,0,0,0,0,0,0,0]),(43,5,50,[]),
(43,9,206,[0,0,0,0,0,0,0,0]),(43,11,57,[])] (by decide +kernel),
checkedPack [
(44,1,92,[]),(44,2,77,[]),(44,5,585,[0,0,0,0,0,0,0,0,0,0]),(44,8,106,[]),(44,9,84,[]),(44,11,95,[]),
(45,1,107,[]),(45,2,370,[0,0,0,0,0,0,0,0,0]),(45,8,587,[0,0,0,0,0,0,0,0,0,0]),(45,9,174,[0,0,0,0,0,0,0,0]),(45,11,46,[]),(46,1,247,[0,0,0,0,0,0,0,0]),
(46,2,107,[]),(46,8,122,[]),(46,11,57,[]),(47,2,113,[]),(47,8,88,[]),(47,9,122,[]),
(47,11,98,[]),(48,2,114,[])] (by decide +kernel),
checkedPack [
(48,8,818,[0,0,0,0,0,0,0,0,0,0]),(48,9,123,[]),(48,11,476,[0,0,0,0,0,0,0,0,0]),(49,2,82,[]),(49,8,111,[]),(49,9,234,[0,0,0,0,0,0,0,0]),
(49,11,60,[]),(50,2,269,[0,0,0,0,0,0,0,0,0]),(50,8,88,[]),(50,9,376,[0,0,0,0,0,0,0,0,0]),(50,11,68,[]),(51,2,84,[]),
(51,8,92,[]),(51,9,91,[]),(52,2,113,[]),(52,8,114,[]),(52,9,120,[]),(53,2,97,[]),
(53,9,106,[]),(54,2,455,[0,0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(54,8,68,[]),(54,9,107,[]),(55,2,469,[0,0,0,0,0,0,0,0,0]),(55,8,131,[0,0,0,0,0,0,0,0]),(55,9,123,[]),(56,2,122,[]),
(56,8,70,[]),(56,9,131,[0,0,0,0,0,0,0,0]),(57,2,167,[0,0,0,0,0,0,0,0]),(57,8,95,[]),(57,9,97,[]),(58,2,167,[0,0,0,0,0,0,0,0]),
(58,8,120,[]),(59,2,169,[0,0,0,0,0,0,0,0]),(59,8,173,[0,0,0,0,0,0,0,0]),(60,2,169,[0,0,0,0,0,0,0,0]),(60,8,122,[]),(61,2,105,[]),
(61,8,145,[0,0,0,0,0,0,0,0]),(62,2,172,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(62,8,103,[]),(63,2,107,[]),(63,8,139,[0,0,0,0,0,0,0,0]),(64,8,68,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (by decide +kernel)))))))))))))),
groupProof (1) 0x1000000000000000000000000000000010400000000000000000000000000000010000000000000000000000000000040000000000000000000000000000010400000000000000000000000000000400000000000000000000000000040000000000000000000000000000c10000000000000000000000000020400000000000000000000000001000000000000000000000000000c100000000000000000000000008100000000000000000000000010000000000000000000000000204000000000000000000000028100000000000000000000002400000000000000000000000304000000000000000000000a0400000000000000000000240800000000000000000000c1800000000000000000008240000000000000000000922000000000000000000081800000000000000000289000000000000000000962000000000000000003460000000000000000289000000000000000005880000000000000003460000000000000008a000000000000000278800000000000000d180000000000000ab40000000000000dd20000000000001d18000000000002ad0000000000005f20000000000070e00000000002af000000000037c800000000074e0000000003bc000000003dd800000001d3800000003bc00000003f60000000f380000007f0000001f6000000fe000003f800001f800007e00003e0000f800078001e000f003801c0703000 [
checkedPack [
(3,0,13977,[7,23,13,5,61,29,7,5,31,7,173,5,7,31]),(3,1,66588,[7,31,5,7,23,37,5,13,29,7,71,31,7,53,5,7,31]),(4,0,117,[]),(4,1,925611,[29,743,7,19,17,7,127,43,7,73,701,13,17,127,7,61,139,7,73,109]),(4,2,103796,[7,937,149,7,769,211,7,283,17,7,29,13,7,479,139,7,17]),(5,0,2093,[16741,29,73,47,11,16493,1249,17,241,12653,43,0]),
(5,1,5651274,[947,2699,11,31,593,47,1019,10111,31,37,17,73,11,31,67,613,41,103,17,53,29,199,11]),(5,2,6335880,[17,29,11,73,223,43,277,757,17,67,353,443,11,47,1229,107,17,179,683,43,89,73,11]),(6,1,4563262,[277,857,47,5,41,967,193,5,43,173,59,127,29,19,337,5,1049,877,127,5,61,113,43]),(6,2,6828860,[103,41,5,239,337,43,5,127,37,29,5,2213,83,59,127,12343,19,3931,5,43,67,41,5]),(6,3,5342613,[241,223,5,269,37,307,5,43,103,1291,5,191,109,197,67,47,19,173,5,2417,877,43,5]),(7,0,97,[]),
(7,1,234564,[11,1297,1579,757,113,317,37,79,17,19,11,617,0,199,937,0,17,139]),(7,2,3093009,[73,31,13,11,17,353,31,137,191,73,977,31,17,11,13,19,31,59,73,2657,17,31])] (by decide +kernel),
checkedPack [
(7,3,22477,[19,13,73,0,31,593,11,17,0,31,113,73,0,13,31]),(8,1,1041,[7,5,19,7,0,5,7,17,0,5,0]),(8,2,11065,[7,5,137,7,11,5,7,107,79,7,67,157,7,5]),(8,3,14918,[103,5,11,0,7,5,0,7,0,5,7,43,11,7]),(8,4,8629,[5,7,137,19,7,0,17,7,5,11,7,79,5,7])] (by decide +kernel),
checkedPack [
(9,1,479156,[23,101,127,11,929,83,73,173,1289,127,331,23,0,11,0,41,19,59,811])] (by decide +kernel),
checkedPack [
(9,2,75922,[41,127,23,0,101,0,439,73,11,0,29,53,0,23,137,127,73])] (by decide +kernel),
checkedPack [
(9,3,175515,[19,11,41,67,0,23,0,59,0,353,1093,11,0,0,89,0,23,1601])] (by decide +kernel),
checkedPack [
(9,4,32723,[89,0,23,457,181,11,61,19,0,191,0,67,0,23,199]),(10,1,8057,[89,17,7,23,59,7,101,37,7,17,73,7,41]),(10,2,3836,[7,23,59,7,17,223,7,0,67,7,71,61]),(10,3,175,[0,0,0,0,0,0,0,0]),(10,4,9315,[0,7,337,0,7,23,17,239,0,0,7,0,0,7])] (by decide +kernel),
checkedPack [
(10,5,12485,[23,227,59,97,0,41,449,37,0,0,67,23,0,0]),(11,1,328,[31,61,5,23,7,31,0,0,0]),(11,2,234,[0,0,0,0,0,0,0,0]),(11,3,1686,[157,5,7,37,13,7,53,29,7,5,71]),(11,4,469,[5,37,0,7,29,13,7,0,0]),(11,5,419,[5,7,101,37,5,23,31,0,0]),
(12,1,14534,[0,23,0,31,883,59,67,0,19,53,107,229,23,31]),(12,2,1642,[31,0,251,53,19,31,59,229,113,0,31])] (by decide +kernel),
checkedPack [
(12,3,52785,[967,1321,23,19,113,0,0,1087,59,0,443,241,0,23,0,0]),(12,4,490401,[953,31,43,23,41,2213,31,241,509,617,59,31,113,1453,23,19,31,2027,479]),(12,5,50,[]),(12,6,1413,[0,0,53,59,19,277,0,23,37,0,113]),(13,1,1245,[5,281,349,31,5,0,0,11,5,0,0]),(13,2,7439,[5,83,11,151,5,41,61,149,5,389,0,739,5]),
(13,3,25,[]),(13,4,879,[5,43,0,61,5,89,83,11,5,0])] (by decide +kernel),
checkedPack [
(13,5,50,[]),(13,6,13270,[5,43,0,0,5,167,41,0,5,11,997,131,5,0]),(14,1,170,[0,0,0,0,0,0,0,0]),(14,2,3786,[0,251,127,0,521,43,17,0,359,127,13,0]),(14,3,755,[0,83,0,13,0,53,29,0,0,0]),(14,4,4555,[0,0,17,53,0,0,431,0,229,457,17,13,0]),
(14,5,3606,[631,149,23,0,29,139,223,0,0,43,13,0]),(14,6,416,[0,89,0,0,13,0,0,0,0])] (by decide +kernel),
checkedPack [
(14,7,6880,[0,53,0,17,31,0,13,23,0,31,977,17,83]),(15,1,923,[17,7,0,0,7,29,0,7,17,43]),(15,2,202,[0,0,0,0,0,0,0,0]),(15,3,325,[0,0,0,0,0,0,0,0,0]),(15,4,29,[]),(15,5,170,[0,0,0,0,0,0,0,0]),
(15,6,1740,[7,0,0,7,173,83,7,17,61,7,29]),(15,7,29,[]),(16,1,462,[0,11,0,5,13,0,0,0,0]),(16,2,1415,[227,31,5,0,13,11,31,0,137,0,0]),(16,4,1802,[227,41,5,0,0,23,5,13,0,11,5]),(16,5,62,[]),
(16,6,202,[0,0,0,0,0,0,0,0]),(16,7,113,[]),(16,8,277,[0,0,0,0,0,0,0,0,0]),(17,2,477,[31,7,0,0,7,0,0,0,0]),(17,3,917,[7,31,0,7,0,53,7,239,13,0]),(17,4,2734,[7,277,0,31,29,61,7,79,31,7,13,0])] (by decide +kernel),
checkedPack [
(17,5,110,[]),(17,6,35,[]),(17,7,8574,[1063,7,317,173,13,29,359,7,0,53,7,223,229,0]),(17,8,144,[0,0,0,0,0,0,0,0]),(18,1,50,[]),(18,2,1597,[397,7,5,107,7,0,5,7,11,0,5]),
(18,3,87,[]),(18,6,63,[]),(18,7,29,[]),(18,8,418,[0,0,0,0,0,0,0,0,0]),(18,9,1239,[5,0,107,7,5,11,7,0,5,7,0]),(19,1,522,[17,0,0,0,0,0,0,0,0,0]),
(19,2,97,[]),(19,4,2664,[0,41,17,0,37,0,0,0,11,0,17,0]),(19,5,68,[]),(19,6,616,[17,0,53,11,0,43,0,0,0,0]),(19,7,243,[0,0,0,0,0,0,0,0]),(19,8,3200,[31,0,11,0,41,31,0,89,0,0,31,149]),
(19,9,145,[0,0,0,0,0,0,0,0]),(20,2,105,[])] (by decide +kernel),
checkedPack [
(20,3,269,[0,0,0,0,0,0,0,0,0]),(20,4,49,[]),(20,5,45,[]),(20,7,57,[]),(20,8,2685,[31,37,0,103,0,31,0,11,13,149,31,0]),(20,9,686,[229,0,13,31,0,113,11,0,0,0]),
(21,1,50,[]),(21,2,1270,[0,17,5,101,0,0,5,89,109,17,0]),(21,3,340,[0,0,0,0,0,0,0,0,0]),(21,6,216,[0,0,0,0,0,0,0,0]),(21,8,352,[0,0,0,0,0,0,0,0,0]),(21,9,84,[]),
(21,10,35,[]),(22,1,63,[]),(22,2,236,[0,0,0,0,0,0,0,0]),(22,4,117,[]),(22,5,50,[]),(22,6,46,[]),
(22,8,152,[0,0,0,0,0,0,0,0]),(22,9,160,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(22,10,35,[]),(22,11,40,[]),(23,2,114,[]),(23,3,287,[0,0,0,0,0,0,0,0,0]),(23,4,49,[]),(23,5,45,[]),
(23,7,810,[19,0,29,43,0,5,193,0,0,0]),(23,8,285,[0,0,0,0,0,0,0,0,0]),(23,9,107,[]),(24,1,50,[]),(24,2,112,[]),(24,3,60,[]),
(24,6,88,[]),(24,8,616,[0,0,0,0,0,0,0,0,0,0]),(24,9,160,[0,0,0,0,0,0,0,0]),(24,10,35,[]),(25,1,63,[]),(25,4,111,[]),
(25,5,50,[]),(25,6,46,[])] (by decide +kernel),
checkedPack [
(25,7,57,[]),(25,8,260,[0,0,0,0,0,0,0,0,0]),(25,10,45,[]),(25,11,98,[]),(26,2,300,[0,0,0,0,0,0,0,0,0]),(26,3,60,[]),
(26,4,49,[]),(26,5,45,[]),(26,7,120,[]),(26,9,329,[0,0,0,0,0,0,0,0,0]),(26,11,1193,[29,11117,5,1229,23,10837,5,9941,19,0,0]),(27,1,50,[]),
(27,2,70,[]),(27,3,60,[]),(27,8,280,[0,0,0,0,0,0,0,0,0]),(27,9,84,[]),(27,10,35,[]),(28,1,63,[]),
(28,4,327,[0,0,0,0,0,0,0,0,0]),(28,5,50,[])] (by decide +kernel),
checkedPack [
(28,6,46,[]),(28,7,57,[]),(28,8,92,[]),(28,10,45,[]),(29,2,70,[]),(29,4,49,[]),
(29,5,45,[]),(29,7,70,[]),(29,9,425,[0,0,0,0,0,0,0,0,0]),(29,11,46,[]),(30,1,50,[]),(30,2,70,[]),
(30,6,63,[]),(30,8,70,[]),(30,9,735,[0,0,0,0,0,0,0,0,0,0]),(30,10,35,[]),(31,1,63,[]),(31,4,84,[]),
(31,6,46,[]),(31,7,57,[])] (by decide +kernel),
checkedPack [
(31,8,68,[]),(31,10,35,[]),(31,11,68,[]),(32,2,84,[]),(32,4,49,[]),(32,5,45,[]),
(32,7,70,[]),(32,9,77,[]),(32,11,57,[]),(33,1,50,[]),(33,2,70,[]),(33,6,63,[]),
(33,8,70,[]),(33,9,120,[]),(34,1,63,[]),(34,5,50,[]),(34,6,46,[]),(34,7,57,[]),
(34,8,68,[]),(34,11,46,[])] (by decide +kernel),
checkedPack [
(35,5,45,[]),(35,7,70,[]),(35,11,57,[]),(36,1,50,[]),(36,2,70,[]),(36,6,63,[]),
(36,8,70,[]),(36,9,84,[]),(37,1,63,[]),(37,5,50,[]),(37,6,46,[]),(37,8,68,[]),
(38,2,84,[]),(38,5,45,[]),(38,9,77,[]),(38,11,57,[]),(39,1,50,[]),(39,2,70,[]),
(39,6,63,[]),(39,8,70,[])] (by decide +kernel),
checkedPack [
(39,9,84,[]),(40,1,63,[]),(40,5,50,[]),(40,6,46,[]),(40,8,68,[]),(40,11,57,[]),
(41,2,82,[]),(41,5,45,[]),(41,9,77,[]),(41,11,57,[]),(42,1,50,[]),(42,2,70,[]),
(42,9,84,[]),(43,1,63,[]),(43,5,50,[]),(43,8,68,[]),(43,11,46,[]),(44,2,84,[]),
(44,5,45,[]),(44,11,57,[])] (by decide +kernel),
checkedPack [
(45,1,50,[]),(45,2,70,[]),(45,8,70,[]),(45,9,84,[]),(46,1,63,[]),(46,8,68,[]),
(46,11,68,[]),(47,2,84,[]),(47,9,77,[]),(47,11,57,[]),(48,2,70,[]),(48,8,70,[]),
(48,9,84,[]),(49,8,68,[]),(49,11,68,[]),(50,2,77,[]),(50,9,77,[]),(50,11,57,[]),
(51,2,70,[]),(51,9,84,[])] (by decide +kernel),
checkedPack [
(52,8,68,[]),(53,2,84,[]),(53,9,77,[]),(54,2,70,[]),(54,8,70,[]),(54,9,84,[]),
(55,8,68,[]),(56,2,84,[]),(56,9,77,[]),(57,2,70,[]),(57,8,70,[]),(57,9,84,[]),
(58,8,68,[]),(59,2,84,[]),(60,2,70,[]),(60,8,70,[]),(61,8,68,[]),(62,2,84,[]),
(63,2,70,[]),(63,8,70,[])] (by decide +kernel),
checkedPack [
(64,8,68,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (by decide +kernel))))))))))))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled3_1 : ImpossibleSlice 3 1 :=
  solveGrid facts3_1 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts4_0 : List (SolvedCross 4 0) := [
groupProof (-2) 0x20000000080000000800000020000000000000800000800006000060001c000c00340140200000 [
checkedPack [
(4,1,0,[1,1]),(5,0,0,[1,1]),(5,2,84,[]),(6,0,0,[1,1]),(6,2,21,[]),(6,3,30,[]),
(7,2,156,[0,0,0,0,0,0,0,0]),(7,3,18,[]),(8,2,11,[]),(8,3,2028,[3,227,3,19,31,5,3,13,3,5,521]),(8,4,9,[]),(9,3,71,[]),
(9,4,30,[]),(10,3,22,[]),(10,4,17,[]),(11,3,22,[]),(12,3,24,[]),(14,3,39,[]),
(15,3,39,[]),(16,3,18,[])] (by decide +kernel),
checkedPack [
(17,3,29,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x20000000080000000a00000028000002800000200000a00002000028000e000e00380180700000 [
checkedPack [
(4,0,0,[1,1]),(4,1,27,[]),(4,2,183510,[659,67,127,73,163,11,929,131,43,101,823,223,73,29,37,11,127,13]),(5,1,29973,[3,67,3,53,3833,31,3,109,3,293,31,373,3,181,3]),(5,2,25090,[31,3,41,3,13,31,37,3,173,3,31,59,379,3,373]),(6,1,633,[5,0,43,7,5,61,7,103,5,0]),
(6,2,379,[5,7,0,83,5,11,53,7,0]),(6,3,23,[]),(7,1,34,[]),(7,2,20072,[677,263,5,173,83,17,11,563,107,41,5,71,191,17,5]),(7,3,52465,[389,17,47,11,311,353,5,257,23,17,5,29,1097,11,5,113]),(8,1,69,[]),
(8,2,159,[0,0,0,0,0,0,0,0]),(8,3,29,[]),(9,1,339,[23,0,0,0,0,0,0,0,0]),(9,3,60,[]),(10,3,217,[0,0,0,0,0,0,0,0]),(11,1,286,[0,0,0,0,0,0,0,0,0]),
(11,3,105,[]),(12,1,339,[5,0,11,0,5,0,0,0,0])] (by decide +kernel),
checkedPack [
(13,1,27,[]),(13,3,30,[]),(14,1,115,[]),(14,3,17,[]),(15,1,141,[0,0,0,0,0,0,0,0]),(15,3,78,[]),
(16,3,47,[]),(17,3,578,[3,5,3,191,2797,587,3,0,0,0])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x18000180000000600180180600000 [
checkedPack [
(4,1,1284,[7,31,3,7,3,11,7,19,3,7,3]),(4,2,11,[]),(5,1,130,[0,0,0,0,0,0,0,0]),(5,2,216,[37,0,0,19,13,0,0,0]),(6,1,51,[]),(6,2,21,[]),
(7,1,84,[]),(7,2,60,[]),(9,1,11,[]),(9,2,311,[0,7,11,131,7,0,43,0,0]),(10,1,19,[]),(10,2,11,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x1000000004000000050000001400000140000010000050000100001400070007003c01c0700000 [
checkedPack [
(4,0,27,[]),(4,1,183510,[659,67,127,73,163,11,929,131,43,101,823,223,73,29,37,11,127,13]),(4,2,183510,[659,67,127,73,163,11,929,131,43,101,823,223,73,29,37,11,127,13]),(5,0,29973,[3,67,3,53,3833,31,3,109,3,293,31,373,3,181,3]),(5,1,25090,[31,3,41,3,13,31,37,3,173,3,31,59,379,3,373]),(5,2,207,[59,3,37,3,383,13,41,0]),
(6,0,633,[5,0,43,7,5,61,7,103,5,0]),(6,1,379,[5,7,0,83,5,11,53,7,0]),(6,2,23,[]),(6,3,23,[]),(7,0,34,[]),(7,1,20072,[677,263,5,173,83,17,11,563,107,41,5,71,191,17,5]),
(7,2,52465,[389,17,47,11,311,353,5,257,23,17,5,29,1097,11,5,113]),(8,0,69,[]),(8,1,159,[0,0,0,0,0,0,0,0]),(8,2,29,[]),(9,0,339,[23,0,0,0,0,0,0,0,0]),(9,2,60,[]),
(10,2,217,[0,0,0,0,0,0,0,0]),(11,0,286,[0,0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(11,2,105,[]),(12,0,339,[5,0,11,0,5,0,0,0,0]),(13,0,27,[]),(13,2,30,[]),(14,0,115,[]),(14,2,17,[]),
(15,0,141,[0,0,0,0,0,0,0,0]),(15,2,78,[]),(16,2,47,[]),(17,2,578,[3,5,3,191,2797,587,3,0,0,0])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x80000000200000002000000080000000000002000002000018000180017000f002c01c0200000 [
checkedPack [
(4,1,24,[]),(5,0,84,[]),(5,1,30,[]),(5,2,30,[]),(6,0,21,[]),(6,1,30,[]),
(6,3,30,[]),(7,0,156,[0,0,0,0,0,0,0,0]),(7,1,18,[]),(7,2,475,[0,17,13,0,23,61,0,0,41]),(7,3,475,[0,17,13,0,23,61,0,0,41]),(8,0,11,[]),
(8,1,2028,[3,227,3,19,31,5,3,13,3,5,521]),(8,2,9,[]),(8,4,9,[]),(9,1,71,[]),(9,2,30,[]),(10,1,22,[]),
(10,2,17,[]),(11,1,22,[])] (by decide +kernel),
checkedPack [
(12,1,24,[]),(14,1,39,[]),(15,1,39,[]),(16,1,18,[]),(17,1,29,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled4_0 : ImpossibleSlice 4 0 :=
  solveGrid facts4_0 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts4_1 : List (SolvedCross 4 1) := [
groupProof (-2) 0x2000000000000030000000000000c000000000001c0000000000070000000000050000000000190000000001d00000000034000000007400000001d00000001f00000007c0000007c000001f000000b000007400003c0000f000070001d000d003c01c0500000 [
checkedPack [
(4,0,0,[1,1]),(4,2,190981,[11,89,107,59,23,5,491,167,41,5,11,461,89,5,47,23,71,5]),(5,0,0,[1,1]),(5,1,1284,[7,31,3,7,3,11,7,19,3,7,3]),(5,2,6222,[7,139,3,7,3,11,7,19,3,7,3,59,7]),(6,0,0,[1,1]),
(6,1,195,[19,31,13,751,719,131,0,0]),(6,2,5071193,[31,277,3851,11,17,31,37,13,1097,3557,31,157,17,11,2377,31,19,131,137,13,17,113,1151]),(6,3,5542,[17,11,31,151,19,193,59,31,17,37,13,11,31]),(7,0,0,[1,1]),(7,2,8655919,[4049,1213,619,41,17,43,23,211,113,277,541,2269,17,863,37,5347,61,23,10343,43,17,239,6781,41]),(7,3,47115564,[47,9949,17,17729,839,13,41,109,37,647,17,383,19,139,61,257,157,13,17,503,211,2393,71,47,571,67]),
(8,0,0,[1,1]),(8,2,2446,[17,3,83,3,47,313,31,3,17,3,13,5]),(8,3,485,[3,17,3,13,5,19,3,41,3]),(8,4,54,[]),(9,2,6988,[23,13,5,61,29,7,5,31,7,173,5,7,31]),(9,3,13977,[7,23,13,5,61,29,7,5,31,7,173,5,7,31]),
(9,4,10660,[13,31,7,5,127,7,31,5,7,29,37,5,13,23]),(10,2,206979,[71,79,7,467,59,7,11,31,7,23,659,7,31,43,7,131,11,31])] (by decide +kernel),
checkedPack [
(10,3,159412,[31,11,7,179,1087,7,23,1039,7,47,31,7,523,19,7,31,491,7]),(10,4,1932,[103,7,0,43,7,11,47,7,0,19,7]),(10,5,100419,[43,7,131,127,7,911,11,7,67,103,23,83,19,7,43,191,7]),(11,2,81862,[29,3,67,3,17,107,31,3,313,3,43,31,17,3,61,3,31]),(11,3,85068,[17,3,389,257,991,3,67,3,17,125269,43,3,829,3,79,191,17]),(11,4,27717,[3,97,3,191,41039,31,3,593,3,83,31,269,3,457,3]),
(11,5,60960,[3,17,3,149,439,31,3,107,3,17,31,227,3,113,3,31]),(12,2,840,[0,7,29,41,7,17,13,7,61,19]),(12,4,9988,[7,83,17,0,19,0,7,0,149,7,17,73,7,0]),(12,5,2363,[17,7,73,43,7,0,13,7,17,139,7,0]),(12,6,16584,[0,601,7,29,0,7,17,61,0,13,19,7,0,0,0]),(13,2,89,[]),
(13,3,1615468,[11,17,5,971,1091,743,5,23,89,17,11,359,5591,1223,5,41,29,17,5,89,11]),(13,5,47745,[107,59,23,5,491,167,41,5,11,461,89,5,47,23,71,5]),(14,2,252,[0,0,0,0,0,0,0,0]),(14,3,365,[0,0,0,0,0,0,0,0,0]),(14,4,5919,[3,5,11393,73,3,5,3,457,43,5,3,109,3]),(14,5,12667,[23,3,5,43,251,3,107,3,37,79,5,3,41,3]),
(14,6,8148,[5,541,23,3,199,3,131,149,5,3,127,3,5]),(15,2,1156,[31,89,0,0,41,31,0,17,11,47,0])] (by decide +kernel),
checkedPack [
(15,3,423,[0,0,43,0,73,0,0,0,0]),(15,4,891,[31,0,0,17,29,31,0,0,97,0]),(15,5,13984,[43,701,31,29,659,17,67,31,0,11,379,199,31,17]),(15,6,9420,[557,29,149,11,103,41,709,379,53,659,241,313,0,11]),(16,2,637,[73,7,0,0,7,0,0,7,0,0]),(16,3,2811,[149,11,0,0,67,29,0,41,0,13,0,11]),
(16,4,27,[]),(16,5,112,[]),(16,6,151,[0,0,0,0,0,0,0,0]),(17,2,297,[0,0,0,0,0,0,0,0,0]),(17,3,41,[]),(17,4,1281,[3,7,3,31,7,23,3,7,3,71,0]),
(17,5,1284,[7,31,3,7,3,11,7,19,3,7,0]),(17,6,825,[23,3,7,3,59,7,11,3,7,0]),(18,2,97,[]),(18,4,846,[0,37,0,59,0,0,5,0,0,0]),(18,5,229,[0,0,0,0,0,0,0,0]),(18,6,543,[37,0,5,0,0,0,0,0,0,0]),
(19,2,2690,[5,293,7,173,5,7,431,367,5,31,29,7]),(19,4,69,[])] (by decide +kernel),
checkedPack [
(19,5,774,[5,7,23,13,5,79,61,7,5,0]),(19,6,117,[]),(20,2,495,[0,0,0,0,0,0,0,0,0]),(20,4,601,[31,3,127,13,0,3,113,0,0,0]),(20,5,910,[71,3,13,3,31,1237,0,3,41,0]),(21,2,97,[]),
(21,4,927,[17,97,19,79,71,13,59,0,17,0]),(21,5,43,[]),(21,6,195,[0,0,0,0,0,0,0,0]),(22,2,290,[0,0,0,0,0,0,0,0,0]),(22,5,1805,[0,0,0,131,13,0,61,73,0,0,0]),(22,6,16576,[151,13,157,137,79,29,61,433,53,67,0,0,0,13,0]),
(23,4,885,[7,17,3,5,3,157,7,5,3,0]),(23,6,101,[]),(24,4,117,[]),(24,5,58,[]),(24,6,39,[]),(25,4,27,[]),
(25,5,180,[0,0,0,0,0,0,0,0]),(25,6,1930,[0,13,0,0,61,0,19,41,0,17,0])] (by decide +kernel),
checkedPack [
(26,4,189,[0,0,0,0,0,0,0,0]),(26,5,249,[0,0,0,0,0,0,0,0]),(27,4,213,[0,0,0,0,0,0,0,0]),(27,5,28,[]),(28,5,62,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel)))),
groupProof (-1) 0x2000000002200000000880000000880000003200000013000000dc000005c0000270000370000880005c001f000f003c01c0700000 [
checkedPack [
(4,0,27,[]),(4,1,151,[11,7,13,43,7,179,0,0]),(4,2,49497,[37,7,59,73,7,41,103,127,11,191,7,13,73,7,127,29]),(5,0,29973,[3,67,3,53,3833,31,3,109,3,293,31,373,3,181,3]),(5,1,6528,[3,193,3,127,31,97,3,13,3,31,127,89,3]),(5,2,18471,[257,29,13,3,337,3,103,41,67,3,331,3,167,37,13]),
(6,0,633,[5,0,43,7,5,61,7,103,5,0]),(6,1,50,[]),(6,2,117,[]),(6,3,906,[7,5,0,7,0,5,7,11,19,5]),(7,0,34,[]),(7,1,108378,[5,11,17,47,5,29,113,1259,3593,587,17,11,5,53,89,59,5]),
(7,2,131515,[71,11,101,83,5,17,89,359,5,41,23,11,5,17,521,113,5,89]),(7,3,492,[0,17,29,5,0,11,0,5,0]),(8,0,69,[]),(8,1,319,[0,3,11,179,17,3,13,0,0]),(8,2,125,[]),(8,3,478,[13,3,61,3,23,29,0,3,0]),
(8,4,15,[]),(9,0,339,[23,0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(9,1,455,[193,31,19,6271,2053,1187,31,4591,0]),(9,2,759,[0,19,0,0,23,0,181,0,101,31]),(9,4,1318,[137,19,67,0,0,0,23,0,0,0,59]),(10,1,24,[]),(10,5,1140,[97,7,0,67,7,23,0,7,0,17,0]),(11,0,286,[0,0,0,0,0,0,0,0,0]),
(11,1,51,[]),(11,2,20,[]),(11,4,196,[0,0,0,0,0,0,0,0]),(11,5,20,[]),(12,0,339,[5,0,11,0,5,0,0,0,0]),(12,1,28,[]),
(12,2,21,[]),(12,5,20,[]),(13,0,27,[]),(13,1,250,[0,0,0,0,0,0,0,0]),(13,2,89,[]),(13,4,196,[0,0,0,0,0,0,0,0]),
(14,0,115,[]),(14,1,28,[])] (by decide +kernel),
checkedPack [
(14,2,51,[]),(14,4,15,[]),(14,5,20,[]),(15,0,141,[0,0,0,0,0,0,0,0]),(15,1,132,[0,0,0,0,0,0,0,0]),(15,4,28,[]),
(16,1,224,[0,0,0,0,0,0,0,0]),(16,4,81,[]),(16,5,24,[]),(17,1,39,[]),(17,5,39,[]),(18,1,34,[]),
(18,5,20,[]),(19,1,48,[]),(19,5,27,[]),(20,1,34,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (0) 0x100000000000006000000000000600000000000380000000000380000000000a0000000000c8000000003a000000001a00000000e80000000e80000003e0000003e000000f800000f800001600003a00007800078001e000e003801c0700000 [
checkedPack [
(4,0,1284,[7,31,3,7,3,11,7,19,3,7,3]),(4,1,6222,[7,139,3,7,3,11,7,19,3,7,3,59,7]),(4,2,875,[7,11,3,7,3,19,7,43,3,7]),(5,0,195,[19,31,13,751,719,131,0,0]),(5,1,5071193,[31,277,3851,11,17,31,37,13,1097,3557,31,157,17,11,2377,31,19,131,137,13,17,113,1151]),(5,2,5542,[17,11,31,151,19,193,59,31,17,37,13,11,31]),
(6,1,8655919,[4049,1213,619,41,17,43,23,211,113,277,541,2269,17,863,37,5347,61,23,10343,43,17,239,6781,41]),(6,2,47115564,[47,9949,17,17729,839,13,41,109,37,647,17,383,19,139,61,257,157,13,17,503,211,2393,71,47,571,67]),(6,3,27,[]),(7,1,2446,[17,3,83,3,47,313,31,3,17,3,13,5]),(7,2,485,[3,17,3,13,5,19,3,41,3]),(7,3,54,[]),
(8,1,6988,[23,13,5,61,29,7,5,31,7,173,5,7,31]),(8,2,13977,[7,23,13,5,61,29,7,5,31,7,173,5,7,31]),(8,3,10660,[13,31,7,5,127,7,31,5,7,29,37,5,13,23]),(8,4,241,[0,0,7,5,0,0,0,0]),(9,1,206979,[71,79,7,467,59,7,11,31,7,23,659,7,31,43,7,131,11,31]),(9,2,159412,[31,11,7,179,1087,7,23,1039,7,47,31,7,523,19,7,31,491,7]),
(9,3,1932,[103,7,0,43,7,11,47,7,0,19,7]),(9,4,100419,[43,7,131,127,7,911,11,7,67,103,23,83,19,7,43,191,7])] (by decide +kernel),
checkedPack [
(10,1,81862,[29,3,67,3,17,107,31,3,313,3,43,31,17,3,61,3,31]),(10,2,85068,[17,3,389,257,991,3,67,3,17,125269,43,3,829,3,79,191,17]),(10,3,27717,[3,97,3,191,41039,31,3,593,3,83,31,269,3,457,3]),(10,4,60960,[3,17,3,149,439,31,3,107,3,17,31,227,3,113,3,31]),(11,1,840,[0,7,29,41,7,17,13,7,61,19]),(11,3,9988,[7,83,17,0,19,0,7,0,149,7,17,73,7,0]),
(11,4,2363,[17,7,73,43,7,0,13,7,17,139,7,19]),(11,5,16584,[0,601,7,29,0,7,17,61,0,13,19,7,0,0,0]),(12,1,89,[]),(12,2,1615468,[11,17,5,971,1091,743,5,23,89,17,11,359,5591,1223,5,41,29,17,5,89,11]),(12,4,47745,[107,59,23,5,491,167,41,5,11,461,89,5,47,23,71,5]),(13,1,252,[0,0,0,0,0,0,0,0]),
(13,2,365,[3,127,41,37,3,0,0,0,0]),(13,3,5919,[3,5,11393,73,3,5,3,457,43,5,3,109,3]),(13,4,12667,[23,3,5,43,251,3,107,3,37,79,5,3,41,3]),(13,5,8148,[5,541,23,3,199,3,131,149,5,3,127,3,5]),(14,1,1156,[31,89,0,0,41,31,0,17,11,47,0]),(14,2,423,[0,0,43,0,73,29,0,0,0]),
(14,3,891,[31,0,0,17,29,31,0,0,97,11])] (by decide +kernel),
checkedPack [
(14,4,13984,[43,701,31,29,659,17,67,31,0,11,379,199,31,17]),(14,5,9420,[557,29,149,11,103,41,709,379,53,659,241,313,0,11]),(15,1,637,[73,7,0,0,7,0,0,7,0,0]),(15,2,2811,[149,11,0,0,67,29,0,41,0,13,0,11]),(15,3,27,[]),(15,4,112,[]),
(15,5,151,[0,0,0,0,0,0,0,0]),(16,1,297,[0,0,0,0,0,0,0,0,0]),(16,2,41,[]),(16,3,1281,[3,7,3,31,7,23,3,7,3,71,0]),(16,4,1284,[7,31,3,7,3,11,7,19,3,7,0]),(16,5,825,[23,3,7,3,59,7,11,3,7,0]),
(17,1,97,[]),(17,3,846,[0,37,0,59,0,0,5,0,0,0]),(17,4,229,[0,0,0,0,0,0,0,0]),(17,5,543,[37,0,5,0,0,0,5,0,0,0]),(18,1,2690,[5,293,7,173,5,7,431,367,5,31,29,7]),(18,3,69,[]),
(18,4,774,[5,7,23,13,5,79,61,7,5,0]),(18,5,117,[])] (by decide +kernel),
checkedPack [
(19,1,495,[0,0,0,0,0,0,0,0,0]),(19,3,601,[31,3,127,13,0,3,113,0,0,0]),(19,4,910,[71,3,13,3,31,1237,0,3,41,0]),(20,1,97,[]),(20,3,927,[17,97,19,79,71,13,59,0,17,0]),(20,4,43,[]),
(20,5,195,[0,0,0,0,0,0,0,0]),(21,1,290,[0,0,0,0,0,0,0,0,0]),(21,4,1805,[0,0,0,131,13,0,61,73,0,0,0]),(21,5,16576,[151,13,157,137,79,29,61,433,53,67,0,0,0,13,0]),(22,3,885,[7,17,3,5,3,157,7,5,3,0]),(22,5,101,[]),
(23,3,117,[]),(23,4,58,[]),(23,5,39,[]),(24,3,27,[]),(24,4,180,[0,0,0,0,0,0,0,0]),(24,5,1930,[0,13,0,0,61,0,19,41,0,17,0]),
(25,3,189,[0,0,0,0,0,0,0,0]),(25,4,249,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(26,3,213,[0,0,0,0,0,0,0,0]),(26,4,28,[]),(27,4,62,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (1) 0x20000000000020000000000020000000000a00000000020000000002800000000600000000e000000000000000180000005000000f000002900003d0000b400034001d000d003c01c0500000 [
checkedPack [
(4,0,183510,[659,67,127,73,163,11,929,131,43,101,823,223,73,29,37,11,127,13]),(4,2,49497,[37,7,59,73,7,41,103,127,11,191,7,13,73,7,127,29]),(5,0,54926,[3,13,3,193,89,167,3,41,3,331,107,31,3,13,3,89]),(5,1,3343,[31,3,13,3,59,31,29,3,67,3,31,1823]),(5,2,6783,[3,127,29,31,3,67,3,37,31,13,3,53,3]),(6,0,5151,[7,5,0,7,19,5,7,0,0,5,67,0,7]),
(6,1,28,[]),(6,2,349,[7,5,17,7,79,5,7,0,0]),(6,3,906,[7,5,0,7,0,5,7,11,19,5]),(7,0,1601637,[41,263,17,5,857,11,23,5,269,311,17,5,59,593,941,11,107,23,17,5,41]),(7,2,157060,[179,5,1193,47,587,23,1013,509,113,5,1451,53,71,5,197,59,23,5]),(7,3,305124,[47,5,23,149,17,11,29,59,137,5,227,503,17,5,521,11,263,5,131]),
(8,0,501,[11,3,0,3,13,0,37,3,29]),(8,2,39,[]),(8,3,1428,[11,3,17,3,0,229,13,3,29,3,11]),(8,4,15,[]),(9,0,1566,[37,0,19,0,0,41,43,0,0,233,193]),(9,2,568,[0,31,0,0,0,0,31,0,19,0]),
(9,3,440,[43,409,31,2017,5939,127,23,31,0]),(10,0,83,[])] (by decide +kernel),
checkedPack [
(10,2,139,[0,0,0,0,0,0,0,0]),(10,3,66,[]),(10,5,1140,[97,7,0,67,7,23,0,7,0,17,0]),(11,0,701,[3,5,3,61,7,5,3,7,3,0]),(11,2,69,[]),(11,3,41,[]),
(11,4,115,[]),(11,5,72,[]),(12,0,27,[]),(12,3,24,[]),(12,5,97,[]),(13,2,62,[]),
(13,3,425,[0,0,31,0,37,137,0,0,0]),(13,4,27,[]),(13,5,43,[]),(14,2,15,[]),(14,4,21,[]),(15,3,34,[]),
(15,4,21,[]),(17,3,89,[])] (by decide +kernel),
checkedPack [
(17,4,66,[]),(17,5,115,[]),(18,3,24,[]),(18,4,21,[]),(19,3,45,[]),(19,5,91,[]),
(20,5,73,[]),(21,3,48,[]),(21,5,51,[]),(22,3,28,[]),(23,5,28,[]),(24,5,28,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (2) 0x10000000000000180000000000006000000000000e00000000000380000000000280000000000c8000000000e8000000001a000000003a00000000e80000000f80000003e0000003e000000f8000005800007a00001e0000f800078001e000e003c01c0600000 [
checkedPack [
(4,1,190981,[11,89,107,59,23,5,491,167,41,5,11,461,89,5,47,23,71,5]),(4,2,190981,[11,89,107,59,23,5,491,167,41,5,11,461,89,5,47,23,71,5]),(5,0,1284,[7,31,3,7,3,11,7,19,3,7,3]),(5,1,6222,[7,139,3,7,3,11,7,19,3,7,3,59,7]),(5,2,875,[7,11,3,7,3,19,7,43,3,7]),(6,0,195,[19,31,13,751,719,131,0,0]),
(6,1,5071193,[31,277,3851,11,17,31,37,13,1097,3557,31,157,17,11,2377,31,19,131,137,13,17,113,1151]),(6,2,5542,[17,11,31,151,19,193,59,31,17,37,13,11,31]),(6,3,5542,[17,11,31,151,19,193,59,31,17,37,13,11,31]),(7,1,8655919,[4049,1213,619,41,17,43,23,211,113,277,541,2269,17,863,37,5347,61,23,10343,43,17,239,6781,41]),(7,2,47115564,[47,9949,17,17729,839,13,41,109,37,647,17,383,19,139,61,257,157,13,17,503,211,2393,71,47,571,67]),(7,3,27,[]),
(8,1,2446,[17,3,83,3,47,313,31,3,17,3,13,5]),(8,2,485,[3,17,3,13,5,19,3,41,3]),(8,3,54,[]),(8,4,54,[]),(9,1,6988,[23,13,5,61,29,7,5,31,7,173,5,7,31]),(9,2,13977,[7,23,13,5,61,29,7,5,31,7,173,5,7,31]),
(9,3,10660,[13,31,7,5,127,7,31,5,7,29,37,5,13,23]),(9,4,241,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(10,1,206979,[71,79,7,467,59,7,11,31,7,23,659,7,31,43,7,131,11,31]),(10,2,159412,[31,11,7,179,1087,7,23,1039,7,47,31,7,523,19,7,31,491,7]),(10,3,1932,[103,7,0,43,7,11,47,7,0,19,7]),(10,4,100419,[43,7,131,127,7,911,11,7,67,103,23,83,19,7,43,191,7]),(10,5,100419,[43,7,131,127,7,911,11,7,67,103,23,83,19,7,43,191,7]),(11,1,81862,[29,3,67,3,17,107,31,3,313,3,43,31,17,3,61,3,31]),
(11,2,85068,[17,3,389,257,991,3,67,3,17,125269,43,3,829,3,79,191,17]),(11,3,27717,[3,97,3,191,41039,31,3,593,3,83,31,269,3,457,3]),(11,4,60960,[3,17,3,149,439,31,3,107,3,17,31,227,3,113,3,31]),(12,1,840,[0,7,29,41,7,17,13,7,61,19]),(12,3,9988,[7,83,17,0,19,0,7,0,149,7,17,73,7,0]),(12,4,2363,[17,7,73,43,7,0,13,7,17,139,7,0]),
(12,5,16584,[0,601,7,29,0,7,17,61,0,13,19,7,0,0,0])] (by decide +kernel),
checkedPack [
(12,6,16584,[0,601,7,29,0,7,17,61,0,13,19,7,0,0,0]),(13,1,89,[]),(13,2,1615468,[11,17,5,971,1091,743,5,23,89,17,11,359,5591,1223,5,41,29,17,5,89,11]),(13,4,47745,[107,59,23,5,491,167,41,5,11,461,89,5,47,23,71,5]),(14,1,252,[0,0,0,0,0,0,0,0]),(14,2,365,[0,0,0,0,0,0,0,0,0]),
(14,3,5919,[3,5,11393,73,3,5,3,457,43,5,3,109,3]),(14,4,12667,[23,3,5,43,251,3,107,3,37,79,5,3,41,3]),(14,5,8148,[5,541,23,3,199,3,131,149,5,3,127,3,5]),(15,1,1156,[31,89,0,0,41,31,0,17,11,47,0]),(15,2,423,[0,0,43,0,73,0,0,0,0]),(15,3,891,[31,0,0,17,29,31,0,0,97,0]),
(15,4,13984,[43,701,31,29,659,17,67,31,0,11,379,199,31,17]),(15,5,9420,[557,29,149,11,103,41,709,379,53,659,241,313,0,11]),(16,1,637,[73,7,0,0,7,0,0,7,0,0])] (by decide +kernel),
checkedPack [
(16,2,2811,[149,11,0,0,67,29,0,41,0,13,0,11]),(16,3,27,[]),(16,4,112,[]),(16,5,151,[0,0,0,0,0,0,0,0]),(17,1,297,[0,0,0,0,0,0,0,0,0]),(17,2,41,[]),
(17,3,1281,[3,7,3,31,7,23,3,7,3,71,0]),(17,4,1284,[7,31,3,7,3,11,7,19,3,7,0]),(17,5,825,[23,3,7,3,59,7,11,3,7,0]),(18,1,97,[]),(18,3,846,[0,37,0,59,0,0,5,0,0,0]),(18,4,229,[0,0,0,0,0,0,0,0]),
(18,5,543,[37,0,5,0,0,0,0,0,0,0]),(19,1,2690,[5,293,7,173,5,7,431,367,5,31,29,7]),(19,3,69,[]),(19,4,774,[5,7,23,13,5,79,61,7,5,0]),(19,5,117,[]),(20,1,495,[0,0,0,0,0,0,0,0,0]),
(20,3,601,[31,3,127,13,0,3,113,0,0,0]),(20,4,910,[71,3,13,3,31,1237,0,3,41,0])] (by decide +kernel),
checkedPack [
(21,1,97,[]),(21,3,927,[17,97,19,79,71,13,59,0,17,0]),(21,4,43,[]),(21,5,195,[0,0,0,0,0,0,0,0]),(22,1,290,[0,0,0,0,0,0,0,0,0]),(22,4,1805,[0,0,0,131,13,0,61,73,0,0,0]),
(22,5,16576,[151,13,157,137,79,29,61,433,53,67,0,0,0,13,0]),(23,3,885,[7,17,3,5,3,157,7,5,3,0]),(23,5,101,[]),(24,3,117,[]),(24,4,58,[]),(24,5,39,[]),
(25,3,27,[]),(25,4,180,[0,0,0,0,0,0,0,0]),(25,5,1930,[0,13,0,0,61,0,19,41,0,17,0]),(26,3,189,[0,0,0,0,0,0,0,0]),(26,4,249,[0,0,0,0,0,0,0,0]),(27,3,213,[0,0,0,0,0,0,0,0]),
(27,4,28,[]),(28,4,62,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled4_1 : ImpossibleSlice 4 1 :=
  solveGrid facts4_1 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts4_2 : List (SolvedCross 4 2) := [
groupProof (-2) 0x800000020000000000000800000a00006800048000b000b003c01c0200000 [
checkedPack [
(4,1,190981,[11,89,107,59,23,5,491,167,41,5,11,461,89,5,47,23,71,5]),(5,0,84,[]),(5,1,179,[7,3,71,7,11,3,0,0]),(5,2,2046,[31,3,7,3,19,7,43,3,167,3,31]),(6,0,21,[]),(6,1,92,[]),
(6,2,23,[]),(6,3,21,[]),(7,0,156,[0,0,0,0,0,0,0,0]),(7,1,30,[]),(7,3,168,[0,0,0,0,0,0,0,0]),(8,0,11,[]),
(8,1,242,[17,3,13,5,19,0,0,0]),(8,3,27,[]),(9,1,23,[]),(9,4,14,[]),(10,1,39,[]),(10,3,14,[]),
(10,4,13,[]),(11,1,25,[])] (by decide +kernel),
checkedPack [
(11,3,30,[]),(12,3,27,[]),(14,3,14,[]),(15,3,30,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x20000000000008000000000008000000000020000000000200000000010000000001800000000600000000600000001c0000000c00000070000007000001d00001900007400074001d000f001c01c0300000 [
checkedPack [
(4,0,183510,[659,67,127,73,163,11,929,131,43,101,823,223,73,29,37,11,127,13]),(4,1,49497,[37,7,59,73,7,41,103,127,11,191,7,13,73,7,127,29]),(5,0,54926,[3,13,3,193,89,167,3,41,3,331,107,31,3,13,3,89]),(5,1,9809,[31,3,409,29,563,3,547,3,71,2617,31,3,107,3]),(5,2,5219,[3,127,97,71,3,53,3,29,127,13,3,41,3]),(6,0,5151,[7,5,0,7,19,5,7,0,0,5,67,0,7]),
(6,1,59,[]),(6,2,17,[]),(7,0,1601637,[41,263,17,5,857,11,23,5,269,311,17,5,59,593,941,11,107,23,17,5,41]),(7,1,404097,[59,5,17,47,23,5,11,29,131,5,17,701,257,5,41,23,11,1493,17]),(7,2,116,[]),(7,3,36100,[1019,29,5,11,23,17,5,71,113,1187,5,41,617,11,5,23]),
(8,0,501,[11,3,0,3,13,0,37,3,29]),(8,2,107,[]),(8,3,53,[]),(8,4,25,[]),(9,0,1566,[37,0,19,0,0,41,43,0,0,233,193]),(9,2,2057,[28789,1151,19,2207,28579,53,43,27011,25219,4327,23,0]),
(9,3,30,[]),(9,4,155,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(10,0,83,[]),(10,2,23,[]),(10,3,27,[]),(10,4,95,[]),(11,0,701,[3,5,3,61,7,5,3,7,3,0]),(11,3,434,[3,7,3,61,7,29,3,7,0]),
(11,4,28,[]),(12,0,27,[]),(12,2,23,[]),(12,3,37,[]),(12,4,47,[]),(13,2,17,[]),
(13,3,30,[]),(13,4,323,[0,0,0,0,0,0,0,0,0]),(14,2,53,[]),(14,3,31,[]),(14,4,25,[]),(15,2,41,[]),
(15,3,213,[0,0,0,0,0,0,0,0]),(16,2,29,[])] (by decide +kernel),
checkedPack [
(16,3,37,[]),(16,4,55,[]),(17,3,42,[]),(17,4,28,[]),(18,3,42,[]),(18,4,55,[]),
(19,3,44,[]),(19,4,49,[]),(20,4,31,[]),(21,3,42,[]),(22,3,46,[]),(23,3,44,[]),
(24,3,27,[]),(25,3,42,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (0) 0x80000000800000068000006800001200001a00000800068000e000e00380180200000 [
checkedPack [
(4,1,875,[7,11,3,7,3,19,7,43,3,7]),(5,1,3759,[0,137,0,0,0,53,79,13,11,193,37,0]),(5,2,3353,[0,311,0,0,0,71,0,0,73,11,59,0]),(6,1,190,[71,113,13,547,523,0,0,0]),(6,2,41,[]),(6,3,17,[]),
(7,1,711,[5,3,173,1459,5,3,13,3,5,17]),(7,2,872,[5,3,61,19,5,3,167,3,5,83]),(7,3,152,[0,0,0,0,0,0,0,0]),(8,1,120,[]),(8,2,17,[]),(8,3,60,[]),
(9,1,86,[]),(9,3,59,[]),(9,4,157,[0,0,0,0,0,0,0,0]),(10,1,56,[])] (by decide +kernel),
checkedPack [
(11,1,91,[]),(11,3,38,[]),(11,4,42,[]),(12,1,28,[]),(12,4,15,[]),(13,1,29,[]),
(13,3,17,[]),(13,4,46,[]),(14,1,30,[]),(14,3,41,[]),(14,4,15,[]),(15,3,17,[]),
(16,3,84,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x20000000000008000000000008000000000020000000000200000000010000000001800000000600000000600000001c0000000c00000070000007000001d00001900007400074001d000f001c01c0300000 [
checkedPack [
(4,0,183510,[659,67,127,73,163,11,929,131,43,101,823,223,73,29,37,11,127,13]),(4,1,49497,[37,7,59,73,7,41,103,127,11,191,7,13,73,7,127,29]),(5,0,54926,[3,13,3,193,89,167,3,41,3,331,107,31,3,13,3,89]),(5,1,9809,[31,3,409,29,563,3,547,3,71,2617,31,3,107,3]),(5,2,5219,[3,127,97,71,3,53,3,29,127,13,3,41,3]),(6,0,5151,[7,5,0,7,19,5,7,0,0,5,67,0,7]),
(6,1,59,[]),(6,2,17,[]),(7,0,1601637,[41,263,17,5,857,11,23,5,269,311,17,5,59,593,941,11,107,23,17,5,41]),(7,1,404097,[59,5,17,47,23,5,11,29,131,5,17,701,257,5,41,23,11,1493,17]),(7,2,116,[]),(7,3,36100,[1019,29,5,11,23,17,5,71,113,1187,5,41,617,11,5,23]),
(8,0,501,[11,3,0,3,13,0,37,3,29]),(8,2,107,[]),(8,3,53,[]),(8,4,25,[]),(9,0,1566,[37,0,19,0,0,41,43,0,0,233,193]),(9,2,2057,[28789,1151,19,2207,28579,53,43,27011,25219,4327,23,0]),
(9,3,30,[]),(9,4,155,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(10,0,83,[]),(10,2,23,[]),(10,3,27,[]),(10,4,95,[]),(11,0,701,[3,5,3,61,7,5,3,7,3,0]),(11,3,434,[3,7,3,61,7,29,3,7,0]),
(11,4,28,[]),(12,0,27,[]),(12,2,23,[]),(12,3,37,[]),(12,4,47,[]),(13,2,17,[]),
(13,3,30,[]),(13,4,323,[0,0,0,0,0,0,0,0,0]),(14,2,53,[]),(14,3,31,[]),(14,4,25,[]),(15,2,41,[]),
(15,3,213,[0,0,0,0,0,0,0,0]),(16,2,29,[])] (by decide +kernel),
checkedPack [
(16,3,37,[]),(16,4,55,[]),(17,3,42,[]),(17,4,28,[]),(18,3,42,[]),(18,4,55,[]),
(19,3,44,[]),(19,4,49,[]),(20,4,31,[]),(21,3,42,[]),(22,3,46,[]),(23,3,44,[]),
(24,3,27,[]),(25,3,42,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (2) 0x800000020000000000000800000a00006800048000b000b003c01c0200000 [
checkedPack [
(4,1,190981,[11,89,107,59,23,5,491,167,41,5,11,461,89,5,47,23,71,5]),(5,0,84,[]),(5,1,179,[7,3,71,7,11,3,0,0]),(5,2,2046,[31,3,7,3,19,7,43,3,167,3,31]),(6,0,21,[]),(6,1,92,[]),
(6,2,23,[]),(6,3,21,[]),(7,0,156,[0,0,0,0,0,0,0,0]),(7,1,30,[]),(7,3,168,[0,0,0,0,0,0,0,0]),(8,0,11,[]),
(8,1,242,[17,3,13,5,19,0,0,0]),(8,3,27,[]),(9,1,23,[]),(9,4,14,[]),(10,1,39,[]),(10,3,14,[]),
(10,4,13,[]),(11,1,25,[])] (by decide +kernel),
checkedPack [
(11,3,30,[]),(12,3,27,[]),(14,3,14,[]),(15,3,30,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled4_2 : ImpossibleSlice 4 2 :=
  solveGrid facts4_2 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts5_0 : List (SolvedCross 5 0) := [
groupProof (-2) 0x400000050000005000001c00001c00007000070001c000800340140000000 [
checkedPack [
(5,0,0,[1,1]),(5,2,60,[]),(6,0,0,[1,1]),(6,2,24,[]),(6,3,28806,[11,0,19,0,53,331,89,0,73,157,11,83,173,41,0]),(7,3,501,[23,61,3,43,3,11,13,0,3]),
(8,2,78,[]),(8,3,16877,[7,487,31,7,47,23,7,31,83,7,11,107,7,19,43]),(8,4,53,[]),(9,2,225,[0,0,0,0,0,0,0,0]),(9,3,924,[0,31,17,101,0,137,31,23,0,0]),(9,4,26,[]),
(10,2,122,[]),(10,3,2254,[7,3,17,7,59,3,7,3,89,7,13,0]),(10,4,224,[0,0,0,0,0,0,0,0]),(11,2,99,[])] (by decide +kernel),
checkedPack [
(11,3,213,[0,0,0,0,0,0,0,0]),(11,4,1968,[181,7,59,109,7,0,83,7,379,0,281]),(12,2,30,[]),(12,3,1263,[0,223,163,0,53,0,0,11,0,0,0]),(12,4,149,[0,0,0,0,0,0,0,0]),(13,2,20,[]),
(13,4,750,[103,3,37,0,181,3,389,3,0,0]),(14,2,90,[])] (by decide +kernel),
checkedPack [
(14,4,42502,[1987,59,0,467,0,1087,947,37,0,29,19,0,0,43,0,149]),(15,2,33,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x20000002000000c00000c000038000380006000e00380180000000 [
checkedPack [
(5,1,249,[43,0,0,37,41,0,19,0]),(5,2,2724118,[41,283,23,13,89,17,1483,617,641,229,1049,37,67,17,19,13,353,311,8461,43,41,17]),(6,1,984,[7,59,17,7,61,0,7,0,41,7]),(6,2,4739,[7,0,17,7,61,101,7,0,0,7,17,0,7]),(6,3,35160,[107,7,97,73,7,199,17,7,0,317,7,227,73,7,17,0]),(7,1,2271,[3,11,3,293,2273,547,3,193,3,41,13,11]),
(7,2,15341,[3,127,41,11,3,1433,3,13,127,101,3,139,3,11]),(7,3,704,[3,227,3,41,3469,11,3,107,3,73]),(8,1,7692,[179,17,7,0,0,7,67,19,7,17,23,7,307]),(8,2,8671,[7,179,29,7,107,0,7,0,19,7,379,0,7,97]),(9,1,18,[]),(9,2,68,[]),
(9,3,3543,[19,0,7,13,283,17,359,79,7,479,0,7])] (by decide +kernel),
checkedPack [
(10,1,255,[0,0,0,0,0,0,0,0]),(10,2,26,[]),(10,3,500,[3,19,3,79,59,107,3,67,0]),(11,2,905,[13,0,0,19,0,0,17,0,0,43]),(11,3,15,[]),(12,2,28,[]),
(12,3,126,[]),(13,3,224,[0,0,0,0,0,0,0,0]),(14,3,180,[0,0,0,0,0,0,0,0])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x2000008000000002000200180180000000 [
checkedPack [
(5,1,99,[]),(5,2,14,[]),(6,1,251,[19,7,541,1171,7,5279,347,0]),(6,2,24,[]),(7,1,49,[]),(8,1,25,[]),
(10,1,12,[]),(11,1,25,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x10000001000000600000600001c0001c00030007003c01c0000000 [
checkedPack [
(5,0,249,[43,0,0,37,41,0,19,0]),(5,1,2724118,[41,283,23,13,89,17,1483,617,641,229,1049,37,67,17,19,13,353,311,8461,43,41,17]),(5,2,162,[431,257,47,1237,17,0,0,0]),(6,0,984,[7,59,17,7,61,0,7,0,41,7]),(6,1,4739,[7,0,17,7,61,101,7,0,0,7,17,0,7]),(6,2,35160,[107,7,97,73,7,199,17,7,0,317,7,227,73,7,17,0]),
(6,3,35160,[107,7,97,73,7,199,17,7,0,317,7,227,73,7,17,0]),(7,0,2271,[3,11,3,293,2273,547,3,193,3,41,13,11]),(7,1,15341,[3,127,41,11,3,1433,3,13,127,101,3,139,3,11]),(7,2,704,[3,227,3,41,3469,11,3,107,3,73]),(8,0,7692,[179,17,7,0,0,7,67,19,7,17,23,7,307])] (by decide +kernel),
checkedPack [
(8,1,8671,[7,179,29,7,107,0,7,0,19,7,379,0,7,97]),(9,0,18,[]),(9,1,68,[]),(9,2,3543,[19,0,7,13,283,17,359,79,7,479,0,7]),(10,0,255,[0,0,0,0,0,0,0,0]),(10,1,26,[]),
(10,2,500,[3,19,3,79,59,107,3,67,0]),(11,1,905,[13,0,0,19,0,0,17,0,0,43]),(11,2,15,[]),(12,1,28,[]),(12,2,126,[]),(13,2,224,[0,0,0,0,0,0,0,0]),
(14,2,180,[0,0,0,0,0,0,0,0])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x100000014000001400000700000700001c0001c0017000e003c01c0000000 [
checkedPack [
(5,0,60,[]),(5,1,166895005,[73,43,29137,59,4733,151,29,401,397,73,97,3659,1321,2917,7321,43,113,79,73,13,151,5237,53,211,379,251,233,73]),(5,2,166895005,[73,43,29137,59,4733,151,29,401,397,73,97,3659,1321,2917,7321,43,113,79,73,13,151,5237,53,211,379,251,233,73]),(6,0,24,[]),(6,1,28806,[11,0,19,0,53,331,89,0,73,157,11,83,173,41,0]),(6,2,50,[])] (by decide +kernel),
checkedPack [
(6,3,28806,[11,0,19,0,53,331,89,0,73,157,11,83,173,41,0]),(7,1,501,[23,61,3,43,3,11,13,0,3]),(7,2,14687,[3,83,23,43,3,17,3,523,11,179,3,53,3,17]),(7,3,14687,[3,83,23,43,3,17,3,523,11,179,3,53,3,17]),(8,0,78,[]),(8,1,16877,[7,487,31,7,47,23,7,31,83,7,11,107,7,19,43]),
(8,2,53,[]),(8,4,53,[]),(9,0,225,[0,0,0,0,0,0,0,0]),(9,1,924,[0,31,17,101,0,137,31,23,0,0]),(9,2,26,[]),(10,0,122,[]),
(10,1,2254,[7,3,17,7,59,3,7,3,89,7,13,0]),(10,2,224,[0,0,0,0,0,0,0,0]),(11,0,99,[])] (by decide +kernel),
checkedPack [
(11,1,213,[0,0,0,0,0,0,0,0]),(11,2,1968,[181,7,59,109,7,0,83,7,379,0,281]),(12,0,30,[]),(12,1,1263,[0,223,163,0,53,0,0,11,0,0,0]),(12,2,149,[0,0,0,0,0,0,0,0]),(13,0,20,[]),
(13,2,750,[103,3,37,0,181,3,389,3,0,0]),(14,0,90,[])] (by decide +kernel),
checkedPack [
(14,2,42502,[1987,59,0,467,0,1087,947,37,0,29,19,0,0,43,0,149]),(15,0,33,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled5_0 : ImpossibleSlice 5 0 :=
  solveGrid facts5_0 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts5_1 : List (SolvedCross 5 1) := [
groupProof (-2) 0x800000000000000000000020000000000000000000002000000000000000000000800000000000000000000800000000000000000002000000000000000000020000000000000000000800000000000000000000000000000000000020000000000000000020000000000000000080000000000000000800000000000000020000000000000002000000000000000800000000000000a00000000000002800000000000028000000000000b0000000000003000000000002c00000000006c0000000001b0000000001b0000000006c00000000ec00000003b00000003b0000000ec000000ac000003b0000017000007c00003c0000d000074001d000f003c0140000000 [
checkedPack [
(5,0,0,[1,1]),(5,2,3341384,[83,487,2089,113,211,43,73,131,397,5003,13,163,2083,641,769,73,149,227,29,43,1061,137]),(6,0,0,[1,1]),(6,1,52,[]),(6,2,40921,[59,11,1163,89,311,83,191,887,193,769,0,11,0,227,53,61])] (by decide +kernel),
checkedPack [
(6,3,345819,[719,11,97,0,787,163,0,0,887,2677,0,11,2237,19,29,83,0,599,0])] (by decide +kernel),
checkedPack [
(7,0,0,[1,1]),(7,1,30,[]),(7,2,7622,[11,3,29,79,167,3,0,3,37,13,11,3,151]),(7,3,9945,[3,13,3,17,23,29,3,11,3,229,10243,17,3,13]),(8,0,0,[1,1]),(8,2,61,[]),
(8,3,291708,[7,11,31,19,107,1759,7,31,947,7,263,11,7,47,67,7,59,31,7]),(8,4,13,[]),(9,0,0,[1,1]),(9,2,325,[0,13,89,0,31,23,0,0,0]),(9,3,153,[0,0,0,0,0,0,0,0]),(9,4,187,[0,0,0,0,0,0,0,0]),
(10,2,41,[]),(10,4,352,[17,13,7,3,59,3,97,0,0]),(10,5,745,[3,163,3,7,17,263,3,137,3,0]),(11,2,627,[7,0,53,7,163,0,7,0,137,0]),(11,3,2821,[31,7,47,109,7,31,101,7,37,0,7,53]),(11,4,40,[]),
(11,5,53528,[7,0,53,7,0,1277,1223,101,31,7,461,773,7,31,47,7]),(12,2,61,[])] (by decide +kernel),
checkedPack [
(12,3,60,[]),(12,4,55,[]),(12,5,79,[]),(12,6,117,[]),(13,2,125,[]),(13,3,213,[0,0,0,0,0,0,0,0]),
(13,4,360,[3,53,3,0,0,0,0,0,0]),(13,6,462,[3,53,3,199,37,0,3,0,0]),(14,2,2190,[149,0,29,0,0,113,0,139,89,19,0,0]),(14,3,3210,[31,0,29,0,0,31,89,257,0,59,31,479]),(14,5,401,[0,263,31,73,149,0,0,0,0]),(14,6,95,[]),
(14,7,55,[]),(15,2,61,[]),(15,3,69,[]),(15,5,55,[]),(15,7,46,[]),(16,2,203,[0,0,0,0,0,0,0,0]),
(16,3,123,[]),(16,5,88,[])] (by decide +kernel),
checkedPack [
(16,6,46,[]),(16,7,58,[]),(17,2,125,[]),(17,3,69,[]),(17,5,307,[0,0,0,0,0,0,0,0,0]),(17,6,166,[0,0,0,0,0,0,0,0]),
(17,7,24,[]),(18,2,214,[0,0,0,0,0,0,0,0]),(18,3,51,[]),(18,5,84,[]),(18,6,60,[]),(18,7,172,[0,0,0,0,0,0,0,0]),
(19,2,41,[]),(19,3,46,[]),(19,5,532,[0,71,3,0,3,0,0,0,0,0]),(19,6,771,[1039,71,3,131,3,17,11,193,3,0]),(19,7,61,[]),(20,2,81,[]),
(20,3,53,[]),(20,5,92,[])] (by decide +kernel),
checkedPack [
(20,6,247,[0,0,0,0,0,0,0,0]),(21,2,52,[]),(21,3,81,[]),(21,5,73,[]),(21,6,51,[]),(22,2,53,[]),
(22,3,55,[]),(22,5,53,[]),(22,6,30,[]),(23,2,168,[0,0,0,0,0,0,0,0]),(23,3,106,[]),(23,5,108,[]),
(23,6,296,[0,0,0,0,0,0,0,0,0]),(24,2,109,[]),(24,3,51,[]),(24,5,55,[]),(25,2,106,[]),(25,3,108,[]),
(26,2,123,[]),(26,3,53,[])] (by decide +kernel),
checkedPack [
(26,5,80,[]),(27,3,60,[]),(27,5,55,[]),(28,3,55,[]),(28,5,44,[]),(29,3,46,[]),
(29,5,122,[]),(30,5,73,[]),(31,5,125,[]),(32,5,84,[]),(33,5,73,[]),(34,5,88,[]),
(35,5,140,[0,0,0,0,0,0,0,0]),(36,5,79,[]),(38,5,92,[]),(39,5,55,[]),(40,5,44,[]),(41,5,84,[]),
(42,5,73,[]),(43,5,109,[])] (by decide +kernel),
checkedPack [
(44,5,84,[]),(45,5,73,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (by decide +kernel))))))),
groupProof (-1) 0x40000000000100000000001000000000040000000004000000001000000001000000004000000008000001a000001a800006a00002a0000ec0006c001f000f003c0140000000 [
checkedPack [
(5,0,249,[43,0,0,37,41,0,19,0]),(5,2,27977274,[17,383,239,257,13,43,61,89,47,3469,23,1823,19,4933,1237,1069,13,1097,89,43,593,23,2129,71,17]),(6,0,984,[7,59,17,7,61,0,7,0,41,7]),(6,1,13286,[59,23,7,157,113,7,67,997,7,41,137,7,23,0]),(6,2,11976,[7,139,37,7,0,193,7,23,0,7,89,71,7,41]),(6,3,30083,[17,7,1571,71,7,41,0,7,17,101,7,151,89,7,61]),
(7,0,2271,[3,11,3,293,2273,547,3,193,3,41,13,11]),(7,1,14793,[3,13,3,103,107,47,3,53,3,11,1613,1193,3,13]),(7,2,16052,[13,3,131,3,11,233,53,3,691,3,1301,3067,13,3]),(7,3,1107,[73,191,3,11,3,13,1051,97,3,73,0]),(8,0,7692,[179,17,7,0,0,7,67,19,7,17,23,7,307]),(8,1,58,[]),
(8,2,3397,[107,151,37,163,0,7,53,29,7,19,0,7]),(8,3,200,[0,0,0,0,0,0,0,0]),(8,4,94,[]),(9,0,18,[]),(9,1,181,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(9,3,3366,[0,0,0,7,0,109,7,0,41,7,29,0]),(9,4,210,[0,0,0,0,0,0,0,0]),(10,0,255,[0,0,0,0,0,0,0,0]),(10,1,1222,[23,3,83,3,79,8647,67,3,31,3,0]),(10,3,7239,[3,11,23,71,3,19,3,31,10139,79,3,11,3]),(10,4,1192,[11,3,283,3,307,8423,43,3,23,3,0]),
(10,5,230,[0,0,0,0,0,0,0,0]),(11,1,30,[]),(11,3,3443,[43,23,17,211,0,0,0,19,13,0,17,0]),(11,5,44,[]),(12,1,94,[]),(12,3,30,[]),
(12,5,1624,[31,47,0,13,101,11,23,0,0,0,31]),(12,6,1203,[0,0,0,13,23,131,179,0,0,11,0]),(13,1,264,[0,0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(13,3,360,[7,11,3,7,0,0,0,0,0]),(13,5,206,[0,0,0,0,0,0,0,0]),(13,6,231,[0,0,0,0,0,0,0,0]),(14,3,2562,[109,61,11,457,0,0,271,37,0,0,0,0]),(14,5,30,[]),(14,6,451,[31,11,41,0,37,31,139,0,0]),
(15,3,99,[]),(16,6,24,[]),(17,6,720,[557,43,181,17099,29,13,137,59,157,0]),(18,6,90,[]),(19,6,214,[0,0,0,0,0,0,0,0]),(20,6,373,[0,0,0,0,0,0,0,0,0]),
(21,6,24,[]),(22,6,30,[]),(23,6,41,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (by decide +kernel))))),
groupProof (0) 0x100000000000000000000010000000000000000000004000000000000000000004000000000000000000010000000000000000000100000000000000000000000000000000000000400000000000000000100000000000000000000000000000000000400000000000000004000000000000000100000000000000010000000000000004000000000000004000000000000014000000000000140000000000005000000000000580000000000160000000000160000000000d8000000000d80000000026000000003600000001d80000001d80000005000000076000001d8000015000003e00003e00007800078001e000e001801c0000000 [
checkedPack [
(5,0,99,[]),(5,1,403,[3,7,3,11,7,19,3,7,3]),(5,2,6222,[7,139,3,7,3,11,7,19,3,7,3,59,7]),(6,1,10585705,[7,41,1283,7,53,28031,7,61,73,599,15923,19,7,127,449,7,107,73,7,1187,127,7,569,109])] (by decide +kernel),
checkedPack [
(6,2,1590890,[71,0,19,73,7,929,41,7,773,6211,7,211,73,7,293,337,7,53,83,7,19])] (by decide +kernel),
checkedPack [
(7,1,183388,[2087,139,0,19,163,37,2089,461,409,0,53,0,1181,241,443,457,0,0])] (by decide +kernel),
checkedPack [
(7,2,1536,[31,19,67,0,0,31,0,311,0,0,31]),(7,3,191573,[61,197,163,337,89,53,41,127,19,229,1163,317,139,113,127,59,619,0]),(8,1,65740,[3,17,43,31,3,347,3,199,31,17,3,109,3,31,191,61,0]),(8,2,19599,[3,29,17,101,3,673,3,43,28657,31,3,313,3,191,31]),(8,3,811,[71,3,17,3,61,2309,191,3,31,3]),(8,4,140,[0,0,0,0,0,0,0,0]),
(9,1,61844,[239,439,293,31,17,13,1091,11,31,199,2897,19,17,31,71,131]),(9,2,1484572,[31,11,53,17,419,31,313,191,1451,13,31,11,331,1051,37,31,3217,19,173,17,31]),(9,3,13,[]),(9,4,474210,[17,37,71,11,53,31,97,337,17,3919,19,13,271,11,173,31,17,953,191]),(10,1,334,[31,7,0,103,7,23,37,0,0]),(10,2,3960,[149,7,101,223,7,167,79,7,13,0,7,0]),
(10,3,112,[]),(10,4,307,[0,0,7,0,61,7,0,0,0]),(11,1,385,[3,19,3,0,29,0,3,0,0]),(11,2,745,[23,3,0,3,47,727,0,3,0,0]),(11,3,1246,[61,3,47,3,19,1237,0,3,0,3,0]),(11,4,364,[3,47,367,41,3,19,3,0,0]),
(11,5,127,[]),(12,1,746,[29,7,0,13,7,0,37,7,0,0])] (by decide +kernel),
checkedPack [
(12,2,8414,[59,11,13,673,7,367,97,7,43,37,7,11,277,0]),(12,3,55,[]),(12,4,11953,[821,7,11,929,7,43,509,7,29,41,7,67,11,7]),(12,5,487,[7,29,11,7,0,0,7,0,0]),(13,2,510,[7,53,0,17,179,0,7,0,0]),(13,4,385,[0,7,0,17,7,0,0,0,0]),
(13,6,391,[241,17,7,0,0,7,0,0,0]),(14,1,3053,[83,23,31,3,157,3,13,11,487,3,199,3]),(14,2,5116,[29,11,31,3,523,3,113,31,13,3,41,3,23]),(14,4,532,[23,149,3,193,3,13,113,227,0,0]),(14,5,9168,[13,31,3,11,3,293,31,677,3,149,3,31,13,11]),(14,6,177,[0,0,0,0,0,0,0,0]),
(15,1,41,[]),(15,2,373,[0,0,0,0,0,0,0,0,0]),(15,4,309,[0,0,0,0,0,0,0,0,0]),(15,5,3588,[281,17,191,233,11,0,0,0,257,17,107,0]),(15,6,139,[0,0,0,0,0,0,0,0]),(16,4,130,[0,0,0,0,0,0,0,0]),
(16,6,187,[0,0,0,0,0,0,0,0]),(17,1,95,[])] (by decide +kernel),
checkedPack [
(17,2,424,[0,0,0,0,0,0,0,0,0]),(17,4,214,[0,0,0,0,0,0,0,0]),(17,5,117,[]),(17,6,24,[]),(18,1,112,[]),(18,2,46,[]),
(18,4,44,[]),(18,5,153,[0,0,0,0,0,0,0,0]),(18,6,30,[]),(19,1,148,[0,0,0,0,0,0,0,0]),(19,2,90,[]),(19,4,157,[0,0,0,0,0,0,0,0]),
(19,5,123,[]),(20,1,719,[43,3,19,0,7,3,11,3,0,0]),(20,2,433,[0,0,0,0,0,0,0,0,0]),(20,5,99,[]),(21,1,1597,[601,0,347,61,0,181,0,331,59,0,29]),(21,2,1639,[0,0,0,23,0,379,281,61,37,0,0]),
(21,4,509,[0,0,0,0,0,0,0,0,0]),(21,5,753,[79,0,0,0,0,0,23,0,0,0])] (by decide +kernel),
checkedPack [
(22,1,61,[]),(22,2,438,[0,0,0,0,0,0,0,0,0]),(22,4,55,[]),(22,5,30,[]),(23,1,52,[]),(23,2,51,[]),
(23,4,44,[]),(24,1,53,[]),(24,2,46,[]),(24,4,108,[]),(25,1,154,[0,0,0,0,0,0,0,0]),(25,2,53,[]),
(25,4,94,[]),(26,2,201,[0,0,0,0,0,0,0,0]),(26,4,80,[]),(27,2,55,[]),(27,4,53,[]),(28,2,159,[0,0,0,0,0,0,0,0]),
(28,4,73,[]),(29,4,55,[])] (by decide +kernel),
checkedPack [
(30,4,79,[]),(31,4,79,[]),(32,4,53,[]),(33,4,121,[]),(34,4,55,[]),(36,4,84,[]),
(37,4,94,[]),(39,4,84,[]),(40,4,73,[]),(41,4,44,[]),(42,4,96,[]),(43,4,88,[]),
(44,4,92,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (by decide +kernel))))),
groupProof (1) 0x100000000000000000000400000000000000000000000000000000000000100000000000000000000000000000000000004000000000000000004000000000000000010000000000000000100000000000000044000000000000004400000000000000100000000000001900000000000002400000000000040000000000001b0000000000013000000000006400000000002d000000000084000000000b4000000004d000000000d00000000340000001b40000005900000019000001b400001f400006d00003d0000f80007c001d000f003c01c0000000 [
checkedPack [
(5,0,2724118,[41,283,23,13,89,17,1483,617,641,229,1049,37,67,17,19,13,353,311,8461,43,41,17]),(5,1,196,[521,311,19,137,13,263,0,0]),(5,2,14210362,[229,379,13,43,4261,37,17,23,4673,19,163,281,139,41,13,349,1847,43,23,1361,71,1861,17,67]),(6,0,38865,[229,23,17,449,71,0,617,101,1129,167,17,157,23,0,199,59]),(6,1,1375,[7,107,23,7,179,101,7,37,59,7,0]),(6,2,6463,[7,61,17,7,103,97,7,73,0,7,17,101,7]),
(6,3,30083,[17,7,1571,71,7,41,0,7,17,101,7,151,89,7,61]),(7,0,1384,[11,3,293,3,41,47,73,3,53,3,11]),(7,1,13713,[3,11,223,701,3,103,3,313,13,419,3,11,3,101]),(7,2,49964,[103,3,263,3,11,13,73,3,383,3,229,101,1609,3,11,3]),(7,3,15930,[3,127,80221,13,3,1039,3,11,127,107,3,881,3,463]),(8,0,3983,[31,7,0,0,7,31,37,7,163,97,19,0]),
(8,2,6248,[7,17,107,7,23,19,7,0,131,7,0,0,7]),(8,3,11167,[7,73,0,7,31,29,7,263,97,7,73,0,7,23])] (by decide +kernel),
checkedPack [
(8,4,94,[]),(9,0,549,[43,7,61,79,7,13,19,7,0,0]),(9,1,590,[73,43,7,0,13,7,17,139,7,0]),(9,2,117,[]),(9,3,3846,[7,13,61,7,29,107,7,0,139,7,307,19]),(9,4,178,[0,0,0,0,0,0,0,0]),
(10,1,234,[0,0,0,0,0,0,0,0]),(10,2,12073,[3,23,31,11,3,251,3,31,6599,19,3,983,3,11]),(10,3,1584,[3,11,127,79,3,31,3,131,9643,127,3]),(10,4,18,[]),(10,5,230,[0,0,0,0,0,0,0,0]),(11,0,8179,[0,71,47,41,859,0,17,13,0,23,0,43,0]),
(11,2,10474,[181,0,43,641,17,19,157,23,167,0,47,277,17,61]),(11,3,125109,[13,37,3499,89,19,0,641,157,503,2347,191,47,13,137,89,1847,421])] (by decide +kernel),
checkedPack [
(11,4,18,[]),(11,5,741,[281,0,0,109,43,307,19,13,163,0]),(12,0,60,[]),(12,2,49,[]),(12,3,27,[]),(12,5,118,[]),
(12,6,1203,[0,0,0,13,23,131,179,0,0,11,0]),(13,0,441,[3,7,3,31,7,19,3,0,0]),(13,2,157,[0,0,0,0,0,0,0,0]),(13,3,1284,[7,31,3,7,3,11,7,19,3,7,0]),(13,4,147,[0,0,0,0,0,0,0,0]),(13,5,53,[]),
(13,6,2797,[7,3,11,7,43,3,7,3,83,7,59,3]),(14,0,1063,[11,233,31,0,337,0,101,31,0,0,0]),(14,2,292,[0,0,0,0,0,0,0,0,0]),(14,3,7586,[0,859,37,0,463,461,0,0,211,0,29,0,101]),(14,5,234,[0,0,0,0,0,0,0,0]),(14,6,1804,[11,83,0,37,0,0,457,0,29,41,11])] (by decide +kernel),
checkedPack [
(15,0,465,[0,0,43,0,131,0,101,0,0]),(15,3,51,[]),(15,4,109,[]),(16,0,30,[]),(16,3,81,[]),(16,4,24,[]),
(16,6,219,[0,0,0,0,0,0,0,0]),(17,0,222,[0,0,0,0,0,0,0,0]),(17,2,1200,[59,0,0,13,0,0,0,0,0,79,0]),(17,3,136,[0,0,0,0,0,0,0,0]),(17,5,84,[]),(17,6,360,[0,0,0,0,0,0,0,0,0]),
(18,0,51,[]),(18,2,73,[]),(18,3,60,[]),(19,0,49,[]),(19,2,490,[0,0,0,0,0,0,0,0,0]),(19,3,90,[]),
(20,0,181,[0,0,0,0,0,0,0,0]),(20,2,73,[])] (by decide +kernel),
checkedPack [
(20,3,354,[0,0,0,0,0,0,0,0,0]),(20,6,187,[0,0,0,0,0,0,0,0]),(21,0,51,[]),(21,2,49,[]),(21,3,51,[]),(21,5,52,[]),
(22,0,52,[]),(22,5,41,[]),(23,0,408,[0,0,0,0,0,0,0,0,0]),(23,2,51,[]),(23,3,60,[]),(23,5,53,[]),
(24,2,49,[]),(24,5,105,[]),(24,6,30,[]),(25,2,49,[]),(25,3,27,[]),(25,6,30,[]),
(26,2,51,[]),(26,3,41,[])] (by decide +kernel),
checkedPack [
(26,5,60,[]),(26,6,30,[]),(27,6,117,[]),(28,2,53,[]),(28,5,52,[]),(29,2,53,[]),
(29,5,53,[]),(29,6,37,[]),(30,2,67,[]),(31,2,49,[]),(31,6,30,[]),(32,2,181,[0,0,0,0,0,0,0,0]),
(32,6,37,[]),(33,2,51,[]),(34,2,95,[]),(35,2,53,[]),(36,2,49,[]),(38,2,51,[]),
(40,2,53,[]),(41,2,81,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (by decide +kernel))))),
groupProof (2) 0x10000000000000000000010000000000000000000040000000000000000000400000000000000000010000000000000000001000000000000000000000000000000000000400000000000000001000000000000000100000000000000004400000000000000440000000000000190000000000000190000000000000640000000000002c000000000001b000000000001a000000000000d00000000006d0000000001b400000000014000000006d000000006d00000001040000001f40000003900000075000003f400001f400007c00002f0000fc0007c001f000f003c0140000000 [
checkedPack [
(5,0,166895005,[73,43,29137,59,4733,151,29,401,397,73,97,3659,1321,2917,7321,43,113,79,73,13,151,5237,53,211,379,251,233,73]),(5,2,85566096,[19457,251,83,127,2819,13,43,379,73,47,127,10781,25589,29,569,1409,4283,13,1091,2657,43,1151,487,22811,127,59,73]),(6,0,23095,[103,61,23,1039,59,0,11,0,353,0,199,173,181,23,41])] (by decide +kernel),
checkedPack [
(6,1,333316,[41,89,53,19,0,67,101,11,587,0,0,401,89,97,0,281,0,11,29])] (by decide +kernel),
checkedPack [
(6,2,446385,[127,1223,389,103,0,11,6421,127,6397,101,67,3727,1429,269,19,11,1823,401,97])] (by decide +kernel),
checkedPack [
(6,3,345819,[719,11,97,0,787,163,0,0,887,2677,0,11,2237,19,29,83,0,599,0])] (by decide +kernel),
checkedPack [
(7,0,159,[0,0,0,0,0,0,0,0]),(7,1,301,[17,3,23,337,53,3,37,0,0]),(7,2,157,[0,0,0,0,0,0,0,0]),(7,3,3393,[3,17,13,137,3,53,3,11,1801,17,3,29]),(8,0,14483,[31,7,0,0,7,31,0,7,107,79,11,19,0,7]),(8,1,270,[719,7,79,11,7,23,0,0,0]),
(8,2,3722,[11,67,7,0,43,7,0,83,7,47,11,7]),(8,3,79706,[11,7,179,1087,7,23,1039,7,47,31,7,523,19,7,31,491,7]),(8,4,13,[]),(9,0,4998,[23,13,0,0,0,59,0,53,0,0,89,23,0])] (by decide +kernel),
checkedPack [
(9,1,9394,[0,13,0,139,53,0,43,29,103,59,17,0,0,13]),(9,2,1908,[31,89,53,23,0,31,107,13,457,97,31]),(9,3,8598,[131,0,163,0,31,0,0,0,13,31,0,0,0,0]),(9,4,2431,[0,0,0,17,13,0,53,23,0,163,101,17]),(10,0,1308,[7,13,3,7,3,199,7,29,3,7,3]),(10,1,655,[101,3,277,883,7,3,13,3,29,0])] (by decide +kernel),
checkedPack [
(10,2,476,[17,3,7,103,101,3,13,3,0]),(10,3,255,[0,0,0,0,0,0,0,0]),(10,4,18,[]),(10,5,745,[3,163,3,7,17,263,3,137,3,0]),(11,0,51,[]),(11,1,58,[]),
(11,2,348,[59,7,0,0,7,0,0,0,0]),(11,3,4035,[7,59,47,7,281,0,1181,79,389,7,0,0]),(11,5,1279,[0,7,0,0,7,0,0,7,0,139,0]),(12,2,49,[]),(12,3,828,[149,31,0,11,0,47,31,0,0,0]),(12,4,25,[]),
(12,5,433,[47,31,0,0,0,0,29,0,0]),(12,6,117,[]),(13,0,643,[0,19,0,3,17,3,0,29,37,0]),(13,2,581,[239,3,163,3,101,4969,37,3,0,0]),(13,3,60,[]),(13,4,18,[]),
(13,5,455,[271,3,103,3,19,17,0,0,0]),(13,6,55,[])] (by decide +kernel),
checkedPack [
(14,0,15104,[641,19,0,257,29,881,293,139,829,43,0,37,0,601]),(14,2,106,[]),(14,3,80,[]),(14,4,61,[]),(14,5,2199,[31,29,251,0,0,31,103,37,0,0,31,0]),(14,6,51,[]),
(14,7,55,[]),(15,0,126,[]),(15,2,271,[0,0,0,0,0,0,0,0,0]),(15,4,268,[0,0,0,0,0,0,0,0,0]),(15,5,53,[]),(15,6,147,[0,0,0,0,0,0,0,0]),
(16,0,105,[]),(16,3,565,[0,89,41,3,0,3,0,29,0,0]),(16,4,18,[]),(16,5,161,[0,0,0,0,0,0,0,0]),(17,0,1161,[7,211,31,7,443,379,7,0,23,7,0]),(17,2,431,[0,0,0,0,0,0,0,0,0]),
(17,3,271,[0,0,0,0,0,0,0,0,0]),(17,4,25,[])] (by decide +kernel),
checkedPack [
(17,5,52,[]),(17,6,118,[]),(18,0,30,[]),(18,6,69,[]),(19,0,154,[0,0,0,0,0,0,0,0]),(19,2,143,[0,0,0,0,0,0,0,0]),
(19,3,111,[]),(19,5,53,[]),(19,6,30,[]),(20,0,49,[]),(20,2,84,[]),(20,3,41,[]),
(20,5,41,[]),(20,6,37,[]),(21,0,60,[]),(21,2,171,[0,0,0,0,0,0,0,0]),(22,0,51,[]),(22,2,79,[]),
(22,3,55,[]),(22,5,112,[])] (by decide +kernel),
checkedPack [
(22,6,225,[0,0,0,0,0,0,0,0]),(23,0,49,[]),(23,2,246,[0,0,0,0,0,0,0,0]),(23,3,159,[0,0,0,0,0,0,0,0]),(23,5,178,[0,0,0,0,0,0,0,0]),(23,6,53,[]),
(24,0,60,[]),(24,2,61,[]),(24,3,27,[]),(25,3,51,[]),(25,5,60,[]),(25,6,55,[]),
(26,2,118,[]),(26,3,52,[]),(26,5,60,[]),(26,6,37,[]),(27,2,49,[]),(27,3,60,[]),
(27,5,127,[]),(28,2,124,[])] (by decide +kernel),
checkedPack [
(28,5,52,[]),(28,6,51,[]),(29,2,51,[]),(29,5,53,[]),(29,6,235,[0,0,0,0,0,0,0,0]),(30,2,67,[]),
(30,5,70,[]),(30,6,30,[]),(31,2,53,[]),(31,6,37,[]),(32,2,80,[]),(32,6,55,[]),
(33,6,44,[]),(34,2,49,[]),(35,2,81,[]),(37,2,61,[]),(38,2,53,[]),(39,2,61,[]),
(40,2,88,[]),(41,2,84,[])] (by decide +kernel),
checkedPack [
(42,2,49,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (by decide +kernel))))))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled5_1 : ImpossibleSlice 5 1 :=
  solveGrid facts5_1 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts5_2 : List (SolvedCross 5 2) := [
groupProof (-2) 0x1800000000000060000000000006000000000001a00000000001a00000000006800000000008800000001a200000001a20000000008000000688000001aa0000000f000002bc00001bc00007d00002f0000dc0007c000f000e003c01c0000000 [
checkedPack [
(5,0,60,[]),(5,1,3341384,[83,487,2089,113,211,43,73,131,397,5003,13,163,2083,641,769,73,149,227,29,43,1061,137]),(5,2,616,[61,7369,13,7297,379,43,53,5857,29,0]),(6,0,24,[])] (by decide +kernel),
checkedPack [
(6,1,315474,[787,11,173,89,23,0,0,59,163,67,617,11,83,0,89,23,0,19,277])] (by decide +kernel),
checkedPack [
(6,2,51302,[503,29,67,11,53,401,331,103,0,79,277,0,0,11,19,0])] (by decide +kernel),
checkedPack [
(6,3,6933,[0,0,0,11,23,277,587,0,157,0,29,83,19]),(7,1,1303,[11,3,0,3,17,73,13,3,23,3,11]),(7,2,3371,[3,43,3,17,13,61,3,53,3,151,11,17]),(7,3,3278,[3,17,3,0,0,11,3,0,3,13,647,0]),(8,0,78,[]),(8,1,103249,[7,503,19,7,1619,11,7,83,487,7,23,223,7,127,131,11,103]),
(8,2,25142,[599,0,11,19,31,7,0,59,7,31,383,7,11,23,7]),(8,3,875,[7,11,23,7,79,19,7,43,127,7]),(9,0,225,[0,0,0,0,0,0,0,0]),(9,1,1587,[23,0,29,17,43,31,83,0,0,0,31]),(9,2,20,[])] (by decide +kernel),
checkedPack [
(9,3,198,[0,0,0,0,0,0,0,0]),(9,4,189,[0,0,0,0,0,0,0,0]),(10,0,122,[]),(10,1,1476,[3,7,3,89,7,97,3,7,3,277,0]),(10,2,1800,[13,7,29,3,7,3,173,7,59,3,7]),(10,4,486,[3,7,3,13,7,17,3,7,0]),
(10,5,3041,[3,7,3,13,7,461,3,7,3,17,7,89]),(11,0,99,[]),(11,1,90,[]),(11,2,8280,[7,0,31,7,367,139,7,31,79,7,163,53,31,0]),(11,3,63,[]),(11,5,810,[7,0,0,7,37,61,0,73,31,7]),
(12,0,30,[]),(12,2,245,[0,0,0,0,0,0,0,0]),(12,3,36,[]),(12,4,273,[0,0,0,0,0,0,0,0,0]),(12,5,20,[]),(12,6,36,[]),
(13,0,20,[]),(13,1,414,[3,53,3,103,401,89,3,0,0])] (by decide +kernel),
checkedPack [
(13,2,24,[]),(13,3,143,[0,0,0,0,0,0,0,0]),(13,5,175,[0,0,0,0,0,0,0,0]),(13,6,20,[]),(14,0,90,[]),(14,1,241,[0,0,0,0,0,0,0,0]),
(14,2,30,[]),(14,3,270,[0,0,0,0,0,0,0,0,0]),(14,5,104,[]),(14,7,229,[0,0,0,0,0,0,0,0]),(15,0,33,[]),(15,1,366,[0,0,0,0,0,0,0,0,0]),
(15,2,31,[]),(15,3,588,[7,61,0,7,67,13,7,0,0,0]),(16,1,226,[0,0,0,0,0,0,0,0]),(16,3,71,[]),(16,5,55,[]),(16,7,205,[0,0,0,0,0,0,0,0]),
(16,8,148,[0,0,0,0,0,0,0,0]),(17,1,229,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(17,5,1739,[43,7,107,11,7,103,151,7,523,23,7]),(17,7,489,[167,59,0,11,71,19,0,0,0]),(17,8,496,[107,7,0,11,7,251,0,0,0]),(18,1,174,[0,0,0,0,0,0,0,0]),(19,1,241,[0,0,0,0,0,0,0,0]),(19,5,330,[0,0,0,0,0,0,0,0,0]),
(19,7,52,[]),(19,8,132,[0,0,0,0,0,0,0,0]),(20,1,593,[0,17,13,71,0,0,0,0,0,0]),(20,5,250,[0,0,0,0,0,0,0,0]),(20,7,31,[]),(20,8,30,[]),
(21,1,30,[]),(21,5,65,[]),(22,5,30,[]),(22,7,33,[]),(22,8,93,[]),(23,5,31,[]),
(23,7,212,[0,0,0,0,0,0,0,0]),(23,8,33,[])] (by decide +kernel),
checkedPack [
(24,5,79,[]),(24,7,57,[]),(24,8,110,[]),(25,7,31,[]),(25,8,30,[]),(26,7,317,[0,0,0,0,0,0,0,0,0]),
(26,8,36,[]),(27,7,33,[]),(27,8,71,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (by decide +kernel)))))))),
groupProof (-1) 0x800000000000000008000000000000000200000000000000020000000000000008000000000000018000000000000160000000000001600000000000050000000000005800000000001600000000001690000000005a40000000042400000000e900000001e900000007a40000007e4000001b9000000d1000003ec00001ec00007b00003b0000d80003c001f000f003c01c0000000 [
checkedPack [
(5,0,2724118,[41,283,23,13,89,17,1483,617,641,229,1049,37,67,17,19,13,353,311,8461,43,41,17]),(5,1,27977274,[17,383,239,257,13,43,61,89,47,3469,23,1823,19,4933,1237,1069,13,1097,89,43,593,23,2129,71,17]),(5,2,162,[859,13,281,17,19,0,0,0]),(6,0,38865,[229,23,17,449,71,0,617,101,1129,167,17,157,23,0,199,59]),(6,1,1028,[0,7,0,41,7,17,0,7,0,37,0]),(6,2,1605,[317,17,7,0,337,7,0,37,7,17,0]),
(6,3,597,[17,23,0,7,0,0,7,41,17,0]),(7,0,1384,[11,3,293,3,41,47,73,3,53,3,11]),(7,1,882,[101,3,163,881,191,3,13,3,139,11]),(7,2,1623,[41,3,163,3,11,229,53,3,101,3,227]),(7,3,49756,[127,11,13,3,107,3,211,127,53,3,1487,3,103,41,13,3]),(8,0,3983,[31,7,0,0,7,31,37,7,163,97,19,0]),
(8,1,4740,[29,7,31,379,7,0,0,7,0,17,7,19,31]),(8,2,138,[0,0,0,0,0,0,0,0]),(8,3,399,[7,17,19,7,67,0,7,97,0])] (by decide +kernel),
checkedPack [
(8,4,12641,[7,193,23,7,0,0,7,0,173,7,0,113,7,0]),(9,0,549,[43,7,61,79,7,13,19,7,0,0]),(9,1,2581,[19,13,0,17,41,107,149,167,0,109,0,17]),(9,2,111,[]),(9,3,5214,[7,523,107,7,61,73,7,19,13,7,29,0,7]),(10,1,122,[]),
(10,2,614,[31,271,3,11,3,31,19,167,3,0]),(10,4,207,[0,0,0,0,0,0,0,0]),(10,5,174,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(11,0,8179,[0,71,47,41,859,0,17,13,0,23,0,43,0]),(11,1,31,[]),(11,3,930,[47,239,19,13,41,61,0,23,113,109]),(11,4,30702,[0,1093,17,13,19,353,71,167,23,0,17,181,0,379,37]),(11,5,84,[]),(12,0,60,[]),
(12,1,122,[]),(12,3,30,[]),(12,4,65,[]),(12,5,252,[0,0,0,0,0,0,0,0]),(12,6,132,[0,0,0,0,0,0,0,0]),(13,0,441,[3,7,3,31,7,19,3,0,0]),
(13,1,110,[]),(13,3,30,[]),(13,4,80,[])] (by decide +kernel),
checkedPack [
(13,5,756,[7,3,11,7,31,3,0,3,0,0]),(13,6,52,[]),(14,0,1063,[11,233,31,0,337,0,101,31,0,0,0]),(14,1,551,[31,0,29,0,317,31,37,0,0,0]),(14,3,49,[]),(14,4,122,[]),
(14,5,126,[]),(14,6,55,[]),(14,7,155,[0,0,0,0,0,0,0,0]),(15,0,465,[0,0,43,0,131,0,101,0,0]),(15,4,83,[]),(15,6,30,[]),
(15,7,161,[0,0,0,0,0,0,0,0]),(16,0,30,[]),(16,3,33,[]),(16,4,77,[]),(16,5,111,[]),(16,7,86,[]),
(16,8,57,[]),(17,0,222,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(17,3,52,[]),(17,4,580,[29,13,59,0,0,0,0,0,0,0]),(17,5,111,[]),(17,6,144,[0,0,0,0,0,0,0,0]),(17,7,31,[]),(17,8,33,[]),
(18,0,51,[]),(18,3,72,[]),(18,5,93,[]),(18,6,33,[]),(18,7,20,[]),(18,8,48,[]),
(19,0,49,[]),(19,3,30,[]),(19,5,65,[]),(19,6,118,[]),(19,7,185,[0,0,0,0,0,0,0,0]),(19,8,59,[]),
(20,0,181,[0,0,0,0,0,0,0,0]),(20,3,495,[0,0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(20,5,45,[]),(20,6,47,[]),(20,7,184,[0,0,0,0,0,0,0,0]),(21,0,51,[]),(21,3,49,[]),(21,8,33,[]),
(22,0,52,[]),(22,3,33,[]),(22,5,80,[]),(22,6,30,[]),(22,8,38,[]),(23,0,408,[0,0,0,0,0,0,0,0,0]),
(23,3,107,[]),(23,5,51,[]),(23,6,31,[]),(23,8,63,[]),(24,5,49,[]),(24,6,144,[0,0,0,0,0,0,0,0]),
(24,8,52,[]),(25,5,65,[])] (by decide +kernel),
checkedPack [
(25,6,33,[]),(25,8,38,[]),(26,6,79,[]),(26,8,38,[]),(27,5,122,[]),(27,6,30,[]),
(27,8,33,[]),(28,5,173,[0,0,0,0,0,0,0,0]),(28,6,31,[]),(28,8,156,[0,0,0,0,0,0,0,0]),(29,5,57,[]),(29,6,59,[]),
(30,5,45,[]),(31,5,144,[0,0,0,0,0,0,0,0]),(32,5,57,[]),(33,5,99,[]),(34,5,49,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (by decide +kernel))))))),
groupProof (0) 0x40000000000000000000001000000000000000000000100000000000000000000040000000000000000000040000000000000000000100000000000000000001000000000000000000040000000000000000000000000000000000001000000000000000001000000000000000004100000000000000041000000000000000040000000000000104000000000000041000000000000041000000000000104000000000001940000000000027000000000003700000000001dc0000000001dc0000000003700000000077800000001de000000014e00000007d80000006f8000001fe000000fa000001f800001f800003e00003e00007800078001e000e003c0180000000 [
checkedPack [
(5,1,6222,[7,139,3,7,3,11,7,19,3,7,3,59,7]),(5,2,1668,[7,3,23,7,19,3,7,3,31,7,11]),(6,0,150,[0,0,0,0,0,0,0,0]),(6,1,461405,[7,109,41,7,71,19,7,89,839,7,1291,457,7,5821,197,7,313,1307,89]),(6,2,170040,[761,7,211,19,7,1319,2341,7,83,827,2039,521,443,7,1511,2473,7,41]),(6,3,36,[]),
(7,1,19701,[0,19,0,41,0,661,337,0,0,0,163,107,53,241,181])] (by decide +kernel),
checkedPack [
(7,2,396533,[613,31,19,107,317,181,31,4219,23,347,61,31,67,0,0,0,31,101,0])] (by decide +kernel),
checkedPack [
(7,3,63570,[23,0,137,0,229,31,461,251,67,37,31,23,163,1861,0,31]),(8,1,34548,[3,61,43,31,3,17,3,191,31,239,3,233,3,17,107,181]),(8,2,40673,[3,1097,3,17,29,107,3,109,3,31,313,17,3,457,3,199]),(8,3,30480,[17,3,149,439,31,3,107,3,17,31,227,3,113,3,31]),(8,4,177,[0,0,0,0,0,0,0,0]),(9,1,228432,[337,11,13,31,173,197,19,479,31,79,1237,11,73,31,13,751,59,53]),
(9,2,2374,[11,113,131,251,17,293,197,73,97,271,11,13]),(9,3,1482,[11,0,17,0,59,13,113,53,137,0,11]),(9,4,255,[11,37,73,53,0,0,0,0]),(10,1,204,[0,0,0,0,0,0,0,0]),(10,2,140,[0,0,0,0,0,0,0,0]),(10,3,5955,[37,53,7,23,0,7,71,31,7,239,13,7,31]),
(10,4,1533,[0,7,31,53,7,0,0,31,23,47,7])] (by decide +kernel),
checkedPack [
(11,1,1474,[37,3,19,3,53,0,23,3,0,3,0]),(11,2,854,[3,19,23,0,3,0,3,29,0,0]),(11,3,323,[3,0,3,23,313,0,0,0,0]),(11,4,289,[0,0,0,0,0,0,0,0,0]),(11,5,428,[3,29,3,0,0,0,3,37,0]),(12,1,1420,[7,29,0,7,11,0,7,13,0,7,0]),
(12,2,117836,[67,43,7,29,3643,7,11,97,7,131,13,7,59,2437,7,43,11]),(12,3,108,[]),(12,4,33208,[37,7,41,71,29,59,11,7,547,13,7,277,239,7,103,101]),(12,5,255,[0,0,0,0,0,0,0,0]),(13,1,819,[7,83,0,7,0,0,7,0,0,0]),(13,2,551,[47,0,7,17,0,7,53,251,0,0]),
(13,3,285,[0,0,0,0,0,0,0,0,0]),(13,4,114,[]),(13,5,1718,[41,0,7,0,0,7,373,0,7,0,251]),(13,6,90,[]),(14,1,1533,[15901,487,3,83,3,23,149,11,3,13,3]),(14,2,4094,[3,1039,137,1019,3,13,3,463,41,149,3,23]),
(14,3,6527,[3,109,3,23,173,127,3,83,3,773,13,601,3]),(14,4,940,[109,263,23,3,13,3,11,127,89,3])] (by decide +kernel),
checkedPack [
(14,5,236,[0,0,0,0,0,0,0,0]),(14,6,1310,[3,541,179,193,3,23,3,29,643,13,0]),(15,1,48177,[11,0,239,23,0,107,587,71,17,53,11,0,167,0,23,0]),(15,3,111,[]),(15,4,14569,[17,23,0,11,431,149,113,107,17,83,383,0,23,11])] (by decide +kernel),
checkedPack [
(15,5,75949,[137,53,17,173,599,11,0,383,83,0,17,47,0,23,149,11,0]),(15,6,57,[]),(15,7,303,[0,0,0,0,0,0,0,0,0]),(16,1,546,[157,0,0,131,0,11,0,0,0,0]),(16,2,161,[0,0,0,0,0,0,0,0]),(16,3,195,[0,0,0,0,0,0,0,0]),
(16,4,216,[0,0,0,0,0,0,0,0]),(16,5,248,[0,0,0,0,0,0,0,0]),(16,6,114,[]),(16,7,366,[0,0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(16,8,63,[]),(17,1,49,[]),(17,2,161,[0,0,0,0,0,0,0,0]),(17,3,236,[0,0,0,0,0,0,0,0]),(17,4,268,[0,0,0,0,0,0,0,0,0]),(17,5,36,[]),
(17,7,31,[]),(17,8,323,[0,0,0,0,0,0,0,0,0]),(18,1,347,[0,0,0,0,0,0,0,0,0]),(18,2,353,[0,0,0,0,0,0,0,0,0]),(18,4,936,[229,0,479,17,461,29,0,109,269,0]),(18,5,191,[0,0,0,0,0,0,0,0]),
(18,6,63,[]),(18,7,31,[]),(18,8,414,[0,0,0,0,0,0,0,0,0]),(19,1,273,[0,0,0,0,0,0,0,0,0]),(19,2,47,[]),(19,3,96,[]),
(19,6,96,[]),(19,8,71,[])] (by decide +kernel),
checkedPack [
(20,1,52,[]),(20,2,38,[]),(20,3,162,[0,0,0,0,0,0,0,0]),(20,4,49,[]),(20,6,224,[0,0,0,0,0,0,0,0]),(20,7,231,[0,0,0,0,0,0,0,0]),
(20,8,144,[0,0,0,0,0,0,0,0]),(21,1,113,[]),(21,2,49,[]),(21,3,48,[]),(21,4,173,[0,0,0,0,0,0,0,0]),(21,6,159,[0,0,0,0,0,0,0,0]),
(21,7,114,[]),(21,8,1347,[0,0,0,337,0,37,149,29,61,23,0]),(22,2,110,[]),(22,3,52,[]),(22,4,51,[]),(22,6,30,[]),
(22,7,45,[]),(23,2,51,[])] (by decide +kernel),
checkedPack [
(23,3,174,[0,0,0,0,0,0,0,0]),(23,4,52,[]),(23,6,55,[]),(23,7,114,[]),(23,8,86,[]),(24,2,176,[0,0,0,0,0,0,0,0]),
(24,3,51,[]),(24,4,308,[0,0,0,0,0,0,0,0,0]),(24,6,150,[0,0,0,0,0,0,0,0]),(24,7,31,[]),(24,8,87,[]),(25,2,59,[]),
(25,3,52,[]),(25,4,147,[0,0,0,0,0,0,0,0]),(25,6,57,[]),(25,7,38,[]),(26,2,227,[0,0,0,0,0,0,0,0]),(26,3,177,[0,0,0,0,0,0,0,0]),
(26,4,55,[]),(26,7,78,[])] (by decide +kernel),
checkedPack [
(27,2,194,[0,0,0,0,0,0,0,0]),(27,4,59,[]),(27,7,100,[]),(27,8,57,[]),(28,2,110,[]),(28,8,65,[]),
(29,2,47,[]),(29,8,59,[]),(30,2,79,[]),(30,8,55,[]),(31,2,49,[]),(31,8,71,[]),
(32,2,116,[]),(33,2,51,[]),(33,8,63,[]),(34,2,146,[0,0,0,0,0,0,0,0]),(34,8,59,[]),(35,8,60,[]),
(36,8,112,[]),(38,8,63,[])] (by decide +kernel),
checkedPack [
(39,8,55,[]),(40,8,65,[]),(41,8,57,[]),(42,8,55,[]),(43,8,55,[]),(44,8,57,[]),
(45,8,57,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (by decide +kernel))))))),
groupProof (1) 0x40000000000000000000001000000000000000000000100000000000000000000040000000000000000000040000000000000000000100000000000000000000000000000000000000040000000000000000004000000000000000000000000000000000001000000000000000004100000000000000001000000000000001040000000000000104000000000000041000000000000041000000000000004000000000001940000000000067000000000007700000000001dc0000000001dc0000000003600000000053800000001d6000000019e00000005b80000007f8000001be0000007e000003f800001f800005c00003e0000f800070001e000e003c01c0000000 [
checkedPack [
(5,0,162,[431,257,47,1237,17,0,0,0]),(5,1,14210362,[229,379,13,43,4261,37,17,23,4673,19,163,281,139,41,13,349,1847,43,23,1361,71,1861,17,67]),(5,2,33,[]),(6,0,30,[]),(6,1,1746,[61,0,7,0,17,7,113,347,7,0,0]),(6,2,98,[]),
(6,3,597,[17,23,0,7,0,0,7,41,17,0]),(7,1,8467,[103,3,11,3,157,41,13,3,101,3,379,223,11,3]),(7,2,43391,[3,619,3,163,13,11,3,349,3,547,41,127,3,157,3,11]),(7,3,2561,[2579,11,3,103,3,41,97,241,3,191,3,11]),(8,1,9662,[0,257,7,101,31,7,73,53,7,31,23,7,0,67]),(8,2,2994,[107,19,17,29,0,7,0,0,7,0,17,7]),
(8,3,51,[]),(8,4,12641,[7,193,23,7,0,0,7,0,173,7,0,113,7,0])] (by decide +kernel),
checkedPack [
(9,2,488,[13,127,7,41,197,7,107,19,0]),(9,3,33,[]),(9,4,408,[17,0,13,7,0,0,7,19,0]),(10,1,1642,[23,43,227,3,67,3,199,11,59,3,127]),(10,2,381,[11,3,167,2711,83,3,43,0,0]),(10,3,2858,[3,43,3,139,11,359,3,239,3,19,2663,379]),
(10,4,2980,[43,3,383,863,23,3,11,3,199,59,151,3]),(10,5,174,[0,0,0,0,0,0,0,0]),(11,1,346,[0,13,0,19,0,0,0,0,0]),(11,2,114,[]),(11,3,144,[0,0,0,0,0,0,0,0]),(11,4,1775,[37,13,163,0,61,71,139,0,0,17,19]),
(11,5,31212,[43,17,349,13,47,353,191,0,239,17,23,19,37,0,43]),(12,2,187,[0,0,0,0,0,0,0,0]),(12,3,55,[]),(12,4,147,[0,0,0,0,0,0,0,0]),(12,6,132,[0,0,0,0,0,0,0,0]),(13,1,52,[]),
(13,2,57,[]),(13,3,63,[])] (by decide +kernel),
checkedPack [
(13,4,90,[]),(13,5,141,[0,0,0,0,0,0,0,0]),(13,6,20,[]),(14,1,468,[307,0,0,0,0,0,11,0,0]),(14,2,1127,[31,0,0,0,0,11,0,41,107,0,0]),(14,3,147,[0,0,0,0,0,0,0,0]),
(14,4,59,[]),(14,5,532,[31,0,0,0,0,31,157,331,0,0]),(14,6,63,[]),(14,7,155,[0,0,0,0,0,0,0,0]),(15,1,72,[]),(15,2,65,[]),
(15,3,240,[0,0,0,0,0,0,0,0]),(15,4,90,[]),(15,5,65,[]),(15,6,78,[]),(16,1,99,[]),(16,2,38,[]),
(16,3,82,[]),(16,4,82,[])] (by decide +kernel),
checkedPack [
(16,5,36,[]),(16,7,114,[]),(16,8,57,[]),(17,1,439,[0,0,0,0,0,0,0,0,0]),(17,2,82,[]),(17,3,60,[]),
(17,4,83,[]),(17,5,52,[]),(17,6,36,[]),(17,7,189,[0,0,0,0,0,0,0,0]),(17,8,60,[]),(18,1,72,[]),
(18,2,530,[349,199,197,0,11,389,0,0,0,0]),(18,3,108,[]),(18,5,38,[]),(18,6,30,[]),(18,8,71,[]),(19,1,31,[]),
(19,2,47,[]),(19,3,86,[])] (by decide +kernel),
checkedPack [
(19,4,52,[]),(19,7,117,[]),(19,8,86,[]),(20,1,49,[]),(20,2,171,[0,0,0,0,0,0,0,0]),(20,4,657,[7,61,43,7,149,13,7,0,0,0]),
(20,6,83,[]),(20,7,31,[]),(20,8,87,[]),(21,1,60,[]),(21,2,49,[]),(21,3,87,[]),
(21,6,84,[]),(21,8,86,[]),(22,3,80,[]),(22,4,55,[]),(22,6,83,[]),(22,7,105,[]),
(23,2,51,[]),(23,3,90,[])] (by decide +kernel),
checkedPack [
(23,4,49,[]),(23,6,30,[]),(23,7,112,[]),(23,8,108,[]),(24,2,98,[]),(24,3,48,[]),
(24,4,108,[]),(24,6,36,[]),(24,7,78,[]),(24,8,86,[]),(25,2,47,[]),(25,3,80,[]),
(25,4,51,[]),(25,6,77,[]),(25,7,31,[]),(25,8,87,[]),(26,2,79,[]),(26,3,83,[]),
(26,4,52,[]),(26,7,86,[])] (by decide +kernel),
checkedPack [
(26,8,55,[]),(27,2,38,[]),(27,4,84,[]),(27,7,38,[]),(27,8,80,[]),(28,2,116,[]),
(29,2,51,[]),(29,8,126,[]),(30,2,80,[]),(30,8,59,[]),(31,2,59,[]),(31,8,60,[]),
(32,2,82,[]),(32,8,108,[]),(33,2,86,[]),(34,2,84,[]),(34,8,63,[]),(35,8,144,[0,0,0,0,0,0,0,0]),
(37,8,80,[]),(38,8,79,[])] (by decide +kernel),
checkedPack [
(40,8,107,[]),(41,8,57,[]),(42,8,71,[]),(43,8,59,[]),(44,8,60,[]),(45,8,55,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (by decide +kernel))))))),
groupProof (2) 0x800000000000000008000000000000000000000000000000020000000000000000000000000000018000000000000160000000000001200000000000018000000000004000000000000410000000001490000000005a40000000050400000001a900000000a100000000a40000003e400000139000000a9000003ec00001ac00007a00001b0000ec0007c000b000f002c01c0000000 [
checkedPack [
(5,0,166895005,[73,43,29137,59,4733,151,29,401,397,73,97,3659,1321,2917,7321,43,113,79,73,13,151,5237,53,211,379,251,233,73]),(5,1,85566096,[19457,251,83,127,2819,13,43,379,73,47,127,10781,25589,29,569,1409,4283,13,1091,2657,43,1151,487,22811,127,59,73]),(5,2,114,[]),(6,0,23095,[103,61,23,1039,59,0,11,0,353,0,199,173,181,23,41]),(6,1,251,[41,0,29,0,11,0,0,0]),(6,3,6933,[0,0,0,11,23,277,587,0,157,0,29,83,19]),
(7,0,159,[0,0,0,0,0,0,0,0]),(7,1,2274,[11,3,53,3,23,0,37,3,0,3,11,13])] (by decide +kernel),
checkedPack [
(7,2,3417,[137,3,17,3,43,11,13,3,0,3,17,0]),(7,3,603,[3,17,3,23,337,53,3,37,3,0]),(8,0,14483,[31,7,0,0,7,31,0,7,107,79,11,19,0,7]),(8,1,1371,[11,7,47,31,7,43,19,7,31,199,7]),(8,3,186062,[7,311,67,7,31,23,7,11,2003,31,103,719,7,199,31,7,23,11]),(9,0,4998,[23,13,0,0,0,59,0,53,0,0,89,23,0]),
(9,1,47,[]),(9,2,411,[0,17,31,29,23,0,0,31,0]),(9,3,192,[0,0,0,0,0,0,0,0]),(9,4,317,[0,0,13,59,0,0,17,0,0]),(10,0,1308,[7,13,3,7,3,199,7,29,3,7,3]),(10,1,378,[7,3,13,7,241,3,7,0,0]),
(10,3,784,[17,3,89,7,13,3,7,3,17,7])] (by decide +kernel),
checkedPack [
(10,4,198,[0,0,0,0,0,0,0,0]),(10,5,3041,[3,7,3,13,7,461,3,7,3,17,7,89]),(11,0,51,[]),(11,1,1659,[7,263,37,7,73,53,7,0,89,7,0]),(11,3,21513,[53,59,7,181,31,7,0,61,7,31,1117,7,389,0,7]),(11,4,217,[0,0,0,0,0,0,0,0]),
(12,1,31,[]),(12,3,231,[0,0,0,0,0,0,0,0]),(12,4,497,[0,31,0,0,0,53,31,0,0]),(12,5,111,[]),(12,6,36,[]),(13,0,643,[0,19,0,3,17,3,0,29,37,0]),
(13,1,272,[0,0,0,0,0,0,0,0,0]),(13,3,78,[]),(13,5,3092,[181,0,3,0,3,29,421,37,3,179,3,373]),(13,6,136,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(14,0,15104,[641,19,0,257,29,881,293,139,829,43,0,37,0,601]),(14,1,1963,[0,0,37,241,0,0,199,89,0,467,43]),(14,3,111,[]),(14,4,65,[]),(14,5,207,[0,0,0,0,0,0,0,0]),(14,6,52,[]),
(14,7,229,[0,0,0,0,0,0,0,0]),(15,0,126,[]),(15,3,30,[]),(15,5,141,[0,0,0,0,0,0,0,0]),(15,7,20,[]),(16,0,105,[]),
(16,3,187,[0,0,0,0,0,0,0,0]),(16,4,207,[0,0,0,0,0,0,0,0]),(16,5,1173,[0,3,223,3,53,257,103,3,67,3,0]),(16,8,148,[0,0,0,0,0,0,0,0]),(17,0,1161,[7,211,31,7,443,379,7,0,23,7,0]),(17,3,114,[]),
(17,4,31,[]),(17,5,72,[])] (by decide +kernel),
checkedPack [
(17,6,250,[0,0,0,0,0,0,0,0]),(17,7,20,[]),(18,0,30,[]),(18,3,30,[]),(18,5,80,[]),(19,0,154,[0,0,0,0,0,0,0,0]),
(19,5,132,[0,0,0,0,0,0,0,0]),(19,7,113,[]),(20,0,49,[]),(20,3,52,[]),(20,5,162,[0,0,0,0,0,0,0,0]),(20,7,31,[]),
(20,8,141,[0,0,0,0,0,0,0,0]),(21,0,60,[]),(21,6,30,[]),(21,8,33,[]),(22,0,51,[]),(22,3,52,[]),
(22,5,171,[0,0,0,0,0,0,0,0]),(22,6,30,[])] (by decide +kernel),
checkedPack [
(22,8,159,[0,0,0,0,0,0,0,0]),(23,0,49,[]),(23,3,55,[]),(23,6,31,[]),(23,8,33,[]),(24,0,60,[]),
(24,6,30,[]),(25,8,77,[]),(26,5,45,[]),(26,6,30,[]),(27,5,49,[]),(27,8,33,[]),
(28,5,86,[]),(28,6,33,[]),(28,8,38,[]),(29,5,51,[]),(29,6,33,[]),(31,5,65,[]),
(33,5,72,[]),(34,5,84,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (by decide +kernel)))))))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled5_2 : ImpossibleSlice 5 2 :=
  solveGrid facts5_2 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts6_0 : List (SolvedCross 6 0) := [
groupProof (-3) 0x400000040000000000010000040000000010000000080000000000 [
checkedPack [
(6,1,0,[1,1]),(8,4,13,[]),(10,4,18,[]),(11,4,13,[]),(13,4,18,[]),(14,4,13,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x800000000080000000020000000020000000080000000800000020000002000001800001800007000070001c000c00340000000000 [
checkedPack [
(6,0,0,[1,1]),(6,2,13,[]),(6,3,7507,[7,181,13,5,157,31,7,5,103,7,23,5,7]),(7,2,24,[]),(7,3,26331,[0,61,5,0,1801,557,11,229,251,131,5,0,439,283,5]),(8,2,27,[]),
(8,3,13506,[7,0,17,7,227,41,7,19,29,1667,17,0,7,0]),(8,4,11,[]),(9,2,954,[7,13,0,7,0,191,7,167,37,7]),(9,3,30,[]),(9,4,60,[]),(10,2,17,[]),
(10,3,51,[]),(10,4,35,[]),(11,3,951,[0,5,0,0,73,5,151,0,59,5]),(11,4,72,[]),(12,3,198,[0,0,0,0,0,0,0,0]),(12,4,15,[])] (by decide +kernel),
checkedPack [
(13,3,305,[0,0,0,0,0,0,0,0,0]),(14,3,60,[]),(15,3,36,[]),(16,3,42,[]),(17,3,84,[]),(18,3,165,[0,0,0,0,0,0,0,0]),
(19,3,45,[]),(20,3,141,[0,0,0,0,0,0,0,0])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x800000020000003000000c00000e00003800038000e000e00380000000000 [
checkedPack [
(6,1,43,[]),(6,2,47,[]),(6,3,33,[]),(7,1,36,[]),(7,2,3054,[0,0,31,17,0,359,139,31,13,23,107,17]),(7,3,6561,[193,17,31,13,53,103,0,31,107,17,43,0,31]),
(8,1,45,[]),(8,2,69,[]),(8,3,385,[5,0,31,0,5,0,0,23,0]),(9,1,375,[7,0,199,5,157,0,7,5,0]),(9,2,942,[7,41,173,7,0,61,7,5,367,7]),(9,3,111,[]),
(10,1,45,[]),(10,2,39,[]),(10,3,21,[]),(11,1,55,[]),(11,2,48,[]),(11,3,54,[]),
(12,2,69,[]),(12,3,63,[])] (by decide +kernel),
checkedPack [
(13,2,72,[]),(13,3,72,[]),(14,3,57,[]),(15,3,48,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x180000000000 [
checkedPack [
(6,1,369,[43,7,23,11,7,0,0,7,0]),(6,2,13,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x400000010000001800000600000700001c0001c00070007003c0000000000 [
checkedPack [
(6,0,43,[]),(6,1,47,[]),(6,2,33,[]),(6,3,33,[]),(7,0,36,[]),(7,1,3054,[0,0,31,17,0,359,139,31,13,23,107,17]),
(7,2,6561,[193,17,31,13,53,103,0,31,107,17,43,0,31]),(8,0,45,[]),(8,1,69,[]),(8,2,385,[5,0,31,0,5,0,0,23,0]),(9,0,375,[7,0,199,5,157,0,7,5,0]),(9,1,942,[7,41,173,7,0,61,7,5,367,7]),
(9,2,111,[]),(10,0,45,[]),(10,1,39,[]),(10,2,21,[]),(11,0,55,[]),(11,1,48,[]),
(11,2,54,[]),(12,1,69,[])] (by decide +kernel),
checkedPack [
(12,2,63,[]),(13,1,72,[]),(13,2,72,[]),(14,2,57,[]),(15,2,48,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x200000000020000000008000000008000000020000000200000008000000800000600000600001c0001c0017000f002c0000000000 [
checkedPack [
(6,0,13,[]),(6,1,7507,[7,181,13,5,157,31,7,5,103,7,23,5,7]),(6,3,7507,[7,181,13,5,157,31,7,5,103,7,23,5,7]),(7,0,24,[]),(7,1,26331,[0,61,5,0,1801,557,11,229,251,131,5,0,439,283,5]),(7,2,475,[5,31,11,97,5,0,31,0,5]),
(7,3,475,[5,31,11,97,5,0,31,0,5]),(8,0,27,[]),(8,1,13506,[7,0,17,7,227,41,7,19,29,1667,17,0,7,0]),(8,2,11,[]),(8,4,11,[]),(9,0,954,[7,13,0,7,0,191,7,167,37,7]),
(9,1,30,[]),(9,2,60,[]),(10,0,17,[]),(10,1,51,[]),(10,2,35,[]),(11,1,951,[0,5,0,0,73,5,151,0,59,5]),
(11,2,72,[])] (by decide +kernel),
checkedPack [
(12,1,198,[0,0,0,0,0,0,0,0]),(12,2,15,[]),(13,1,305,[0,0,0,0,0,0,0,0,0]),(14,1,60,[]),(15,1,36,[]),(16,1,42,[]),
(17,1,84,[]),(18,1,165,[0,0,0,0,0,0,0,0]),(19,1,45,[]),(20,1,141,[0,0,0,0,0,0,0,0])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x8000000800000000000200000800050001e000a00180000000000 [
checkedPack [
(6,1,43,[]),(6,2,43,[]),(7,1,18,[]),(7,3,18,[]),(8,1,13,[]),(8,2,12,[]),
(8,3,12,[]),(8,4,13,[]),(9,2,28,[]),(9,4,28,[]),(10,1,18,[]),(11,1,13,[]),
(13,1,18,[]),(14,1,13,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled6_0 : ImpossibleSlice 6 0 :=
  solveGrid facts6_0 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts6_1 : List (SolvedCross 6 1) := [
groupProof (-3) 0x800000000000000000800000000000000002000000000000000020000000000000000800000000000000080000000000000040800000000000060800000000000102000000000001820000000000060800000000006080000000000400000000000c20000000003c0000000001c8000000007a400000003a40000000e90000000690000000ec000000ed000001f400001fc00006d00003f0000f80007c000f000f00380000000000 [
checkedPack [
(6,1,0,[1,1]),(6,2,43,[]),(6,3,102,[]),(7,0,0,[1,1]),(7,1,0,[1,1]),(7,2,2225977,[13,31,5,277,73,137,5,347,239,89,5,31,13,73,5,541,31,61,131,107,89,31]),
(7,3,6942384,[31,5,487,2179,347,5,6689,239,8219,67,13,269,223,5,61,31,409,5,83,227,31,5,13]),(8,0,0,[1,1]),(8,1,0,[1,1]),(8,2,911,[17,0,7,0,29,7,0,0,7,0]),(8,3,948,[17,0,7,23,0,7,0,37,7,0]),(9,0,0,[1,1]),
(9,1,0,[1,1]),(9,2,295,[0,37,0,17,13,0,0,0,0]),(9,3,195,[0,0,0,0,0,0,0,0]),(9,4,13438,[739,19,11,191,31,17,277,13,37,31,137,79,11,17]),(10,1,0,[1,1]),(10,2,63,[]),
(10,3,70,[]),(10,4,91,[])] (by decide +kernel),
checkedPack [
(10,5,62,[]),(11,0,0,[1,1]),(11,1,0,[1,1]),(11,2,26544,[7,5,17,7,71,5,7,463,971,5,17,421,7,59,919]),(11,3,7277,[13,7,43,5,7,137,139,5,809,877,7,5,13]),(11,4,5726,[7,101,17,5,97,683,7,5,13,7,17,5,7]),
(11,5,4842,[7,17,13,5,601,1009,7,5,107,7,149,5,7]),(12,0,0,[1,1]),(12,2,61,[]),(12,3,28,[]),(12,5,36,[]),(12,6,383,[5,0,31,0,5,47,0,0,0]),
(13,0,0,[1,1]),(13,1,0,[1,1]),(13,2,125,[]),(13,3,59,[]),(13,4,205,[0,0,0,0,0,0,0,0]),(13,5,3013,[11,31,151,0,41,0,31,0,223,173,11,31]),
(13,6,1421,[307,0,0,0,61,0,29,41,109,0,229]),(14,0,0,[1,1])] (by decide +kernel),
checkedPack [
(14,2,51,[]),(14,3,30,[]),(14,4,31,[]),(14,5,30,[]),(14,6,59,[]),(15,0,0,[1,1]),
(15,2,320,[0,0,0,0,0,0,0,0,0]),(15,3,191,[0,0,0,0,0,0,0,0]),(15,5,4119,[7,167,19,7,103,43,7,59,23,7,11,0,0]),(15,6,305,[0,0,0,0,0,0,0,0,0]),(15,7,1820,[7,0,71,7,59,11,7,23,0,7,19]),(16,2,43,[]),
(16,3,36,[]),(16,5,52,[]),(16,6,54,[]),(16,7,52,[]),(17,2,904,[5,7,11,229,5,433,37,7,5,0]),(17,5,36,[]),
(17,7,230,[0,0,0,0,0,0,0,0]),(17,8,413,[0,0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(18,2,43,[]),(18,5,54,[]),(18,7,38,[]),(18,8,19,[]),(18,9,26,[]),(19,2,237,[0,0,0,0,0,0,0,0]),
(19,5,38,[]),(19,7,181,[0,0,0,0,0,0,0,0]),(19,8,30,[]),(19,9,31,[]),(20,2,47,[]),(20,5,36,[]),
(20,7,26,[]),(20,8,19,[]),(20,9,28,[]),(20,10,27,[]),(21,5,103,[]),(21,8,30,[]),
(21,9,31,[]),(21,10,232,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(22,8,27,[]),(22,9,26,[]),(22,10,31,[]),(22,11,28,[]),(23,5,27,[]),(23,10,253,[0,0,0,0,0,0,0,0]),
(23,11,36,[]),(24,10,27,[]),(25,5,27,[]),(25,11,38,[]),(25,12,425,[0,0,0,0,0,0,0,0,0]),(26,5,30,[]),
(26,11,28,[]),(26,12,27,[]),(27,5,46,[]),(27,11,96,[]),(27,12,39,[]),(28,5,30,[]),
(28,12,39,[]),(29,5,61,[])] (by decide +kernel),
checkedPack [
(29,11,107,[]),(29,12,107,[]),(30,5,46,[]),(30,12,27,[]),(31,11,59,[]),(32,11,28,[]),
(33,11,46,[]),(34,11,30,[]),(35,11,79,[]),(36,11,38,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (by decide +kernel))))))))))),
groupProof (-2) 0x2000000000000000000000020000000000000000000000000000000000000000000080000000000000000000022000000000000000000002000000000000000000080000000000000000000880000000000000000002000000000000000001000000000000000000c800000000000000000800000000000000030000000000000000340000000000000001800000000000000c0000000000000016200000000000006200000000000080000000000000f8800000000000c2000000000010000000000006c80000000003c800000000100000000000f2000000007c800000000200000000fa0000000760000000b4000000ec0000036000000f400006d000018000074000340018000d00340000000000 [
checkedPack [
(6,0,0,[1,1]),(6,2,3372,[7,157,5,7,37,13,7,53,29,7,5,71]),(6,3,13977,[7,23,13,5,61,29,7,5,31,7,173,5,7,31]),(7,0,0,[1,1]),(7,2,12182,[11,71,0,5,223,0,79,5,61,41,11,43,89,0]),(7,3,2773,[0,31,5,89,61,71,5,0,127,11,5,31]),
(8,3,420,[7,29,41,7,17,13,7,61,0]),(8,4,30,[]),(9,0,0,[1,1]),(9,2,106,[]),(9,3,105,[]),(10,0,0,[1,1]),
(10,2,299,[0,0,0,0,0,0,0,0,0]),(10,3,118,[]),(10,4,99,[]),(11,3,140,[0,0,0,0,0,0,0,0]),(11,4,199,[0,0,0,0,0,0,0,0]),(12,0,0,[1,1]),
(12,2,28,[]),(12,3,30,[])] (by decide +kernel),
checkedPack [
(12,5,19,[]),(12,6,43,[]),(13,0,0,[1,1]),(13,2,71,[]),(13,3,28,[]),(13,4,30,[]),
(13,5,280,[0,0,0,0,0,0,0,0,0]),(14,3,824,[53,0,11,59,0,0,13,73,0,0]),(14,4,31,[]),(14,6,203,[0,0,0,0,0,0,0,0]),(14,7,154,[0,0,0,0,0,0,0,0]),(15,2,28,[]),
(15,3,30,[]),(15,5,19,[]),(15,6,19,[]),(15,7,560,[0,0,101,73,0,0,13,59,0,0]),(16,2,39,[]),(16,4,30,[]),
(16,5,176,[0,0,0,0,0,0,0,0]),(16,7,45,[])] (by decide +kernel),
checkedPack [
(17,3,38,[]),(17,4,31,[]),(17,6,36,[]),(17,7,51,[]),(17,8,26,[]),(18,3,30,[]),
(18,5,19,[]),(18,6,36,[]),(18,7,51,[]),(18,8,52,[]),(18,9,19,[]),(19,5,47,[]),
(20,3,38,[]),(20,6,59,[]),(20,7,61,[]),(20,8,59,[]),(20,9,38,[]),(20,10,28,[]),
(21,3,30,[]),(21,6,36,[])] (by decide +kernel),
checkedPack [
(21,7,68,[]),(21,8,43,[]),(21,9,27,[]),(22,10,36,[]),(23,3,38,[]),(23,6,50,[]),
(23,7,52,[]),(23,8,45,[]),(23,9,36,[]),(24,3,30,[]),(24,6,36,[]),(24,7,77,[]),
(24,9,27,[]),(24,10,36,[]),(25,10,36,[]),(26,3,38,[]),(26,8,45,[]),(26,9,27,[]),
(27,3,30,[]),(27,7,61,[])] (by decide +kernel),
checkedPack [
(27,8,43,[]),(27,9,27,[]),(27,10,39,[]),(27,11,38,[]),(28,11,38,[]),(29,3,38,[]),
(29,7,52,[]),(29,8,38,[]),(30,3,30,[]),(30,7,68,[]),(30,8,43,[]),(30,10,45,[]),
(31,10,36,[]),(31,11,38,[]),(32,7,52,[]),(32,8,45,[]),(33,8,43,[]),(33,10,45,[]),
(33,11,46,[]),(34,10,36,[])] (by decide +kernel),
checkedPack [
(34,11,38,[]),(35,7,45,[]),(36,7,68,[]),(36,10,36,[]),(36,11,46,[]),(37,10,36,[]),
(38,7,52,[]),(39,7,68,[]),(39,11,38,[]),(40,11,38,[]),(41,7,51,[]),(42,7,45,[]),
(42,11,46,[]),(43,11,38,[]),(45,11,46,[]),(46,11,38,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (by decide +kernel))))))))),
groupProof (-1) 0x200000000000480000000000480000000001a0000000001a00000000068000000002000000000a4000000004000000198000000f8000002e800001e800000e00003f00001c0007c001f000f003c0000000000 [
checkedPack [
(6,0,43,[]),(6,1,26,[]),(6,2,79,[]),(6,3,214,[19,929,409,23,89,3191,0,0]),(7,0,36,[]),(7,1,19,[]),
(7,2,1535,[157,43,0,13,0,29,23,17,0,0,53]),(7,3,27,[]),(8,0,45,[]),(8,1,114,[]),(8,2,119,[]),(8,3,28,[]),
(8,4,43,[]),(9,0,375,[7,0,199,5,157,0,7,5,0]),(9,1,78,[]),(9,2,26,[]),(9,3,1156,[43,0,5,0,11,7,5,0,7,107,0]),(9,4,2516,[193,643,7,0,11,7,61,5,7,47,163,5]),
(10,0,45,[]),(10,1,26,[])] (by decide +kernel),
checkedPack [
(10,2,43,[]),(11,0,55,[]),(11,1,31,[]),(11,2,50,[]),(11,3,15,[]),(11,4,598,[0,0,7,17,0,7,0,0,7,0]),
(11,5,295,[15307,0,0,0,0,0,0,0,0]),(12,1,28,[]),(12,2,83,[]),(12,3,28,[]),(13,1,59,[]),(13,3,45,[]),
(13,4,46,[]),(13,5,52,[]),(13,6,51,[]),(14,1,26,[]),(14,3,30,[]),(14,4,19,[]),
(14,5,38,[]),(14,7,46,[])] (by decide +kernel),
checkedPack [
(15,3,31,[]),(15,4,52,[]),(15,5,71,[]),(15,6,96,[]),(15,7,43,[]),(16,3,36,[]),
(16,4,19,[]),(16,7,28,[]),(16,8,31,[]),(17,4,52,[]),(18,4,55,[]),(18,7,28,[]),
(18,9,26,[]),(19,9,27,[]),(20,7,30,[]),(20,9,30,[]),(20,10,19,[]),(21,7,31,[]),
(21,9,36,[]),(21,10,28,[])] (by decide +kernel),
checkedPack [
(22,7,28,[]),(22,9,26,[]),(22,10,19,[]),(23,7,55,[]),(23,10,70,[]),(24,7,30,[]),
(24,10,27,[]),(25,7,31,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (by decide +kernel)))))))),
groupProof (0) 0x100000000000000000000004000000000000000000000400000000000000000000100000000000000000000110000000000000000000440000000000000000004400000000000000000110000000000000000011000000000000000006400000000000000002400000000000000019000000000000000190000000000000002c000000000000002800000000000001b00000000000001b100000000000068400000000000284000000000017100000000001f100000000007c40000000005e400000000159000000001f9000000003e4000000036400000005d00000007d0000000fc000000fe000001f8000017800007e00003e00007c0007c000e000f003c0000000000 [
checkedPack [
(6,0,369,[43,7,23,11,7,0,0,7,0]),(6,1,111,[]),(6,2,47195,[19,7,167,463,7,11,271,7,59,31,7,47,311,7,31,11]),(6,3,74,[]),(7,0,68,[]),(7,1,448202,[97,173,5,1667,127,113,5,47,11,19,5,127,1163,461,5,3301,1013,421,11]),
(7,2,2603856,[811,5,11,127,347,5,2999,12479,277,631,127,719,11,5,109,3407,19,5,151,167,491,5])] (by decide +kernel),
checkedPack [
(7,3,15996870,[127,3943,11,0,5519,241,107,5,619,1291,1249,5,11,19,127,5,2803,797,823,5,577,97,11,509])] (by decide +kernel),
checkedPack [
(8,1,536351,[41,5,191,1427,971,5,353,29,821,5,59,23,107,17,809,11,173,5,1289,359]),(8,2,95490,[89,107,59,23,5,491,167,41,5,11,461,89,5,47,23,71,5]),(8,3,807734,[17,5,971,1091,743,5,23,89,17,11,359,5591,1223,5,41,29,17,5,89,11]),(9,0,54,[]),(9,1,9540,[13,109,23,311,0,47,239,0,43,113,19,37,13,23]),(9,2,8918,[17,401,0,191,0,37,23,163,17,0,43,13,0,0])] (by decide +kernel),
checkedPack [
(9,3,250669,[71,0,13,17,0,1531,89,401,23,163,43,17,263,0,13,211,0,89])] (by decide +kernel),
checkedPack [
(9,4,8135,[37,0,0,13,0,23,0,0,397,263,89,109,19]),(10,0,176,[0,0,0,0,0,0,0,0]),(10,1,83,[]),(10,2,28432,[7,11,223,7,149,43,7,277,73,7,367,11,7,13,59]),(10,3,218,[0,0,0,0,0,0,0,0]),(10,4,66416,[283,37,7,41,71,29,59,11,7,547,13,7,277,239,7,103,101]),
(11,1,16342,[821,0,89,103,31,37,0,0,223,29,0,0,283,89])] (by decide +kernel),
checkedPack [
(11,2,5615,[37,103,0,0,19,283,263,0,89,29,0,523,0]),(11,3,9416,[73,139,0,31,1249,179,59,283,31,73,0,19,0,31]),(11,4,3400,[229,257,73,19,113,137,0,89,0,0,0,0])] (by decide +kernel),
checkedPack [
(11,5,55641,[29,199,0,0,0,0,0,0,2477,211,89,0,19,337,0,0])] (by decide +kernel),
checkedPack [
(12,1,627,[7,0,5,7,23,13,5,0,0,0]),(12,2,94,[]),(12,3,17466,[53,7,5,61,7,37,5,7,23,13,7,157,223,7,5]),(12,4,19,[]),(12,5,207,[0,0,0,0,0,0,0,0]),(12,6,51,[]),
(13,1,1216,[7,5,241,7,17,11,7,311,31,5,0]),(13,2,990,[5,113,7,17,5,31,139,11,5,83]),(13,3,2495,[7,23,59,5,43,31,7,5,11,7,31,5]),(13,4,301,[0,0,0,0,0,0,0,0,0]),(13,6,1601,[17,5,73,11,7,5,227,7,17,2719,7]),(14,1,27,[]),
(14,2,2563,[0,137,13,0,0,61,0,113,0,43,0,0]),(14,3,50,[]),(14,4,860,[0,79,227,67,0,47,0,0,13,0]),(14,5,83,[]),(14,6,531,[13,53,0,0,0,0,43,0,0,0]),(15,1,28,[]),
(15,2,640,[43,17,0,0,0,0,29,229,0,0]),(15,3,1900,[67,31,233,107,0,17,31,137,307,0,29])] (by decide +kernel),
checkedPack [
(15,4,310,[0,0,0,0,0,0,0,0,0]),(15,5,1551,[17,37189,2857,31,137,36469,1879,6833,17,61,1151]),(15,6,1616,[149,0,181,0,17,0,311,0,0,0,0]),(15,7,59,[]),(16,2,220,[0,0,0,0,0,0,0,0]),(16,3,818,[0,47,17,0,43,19,71,0,0,0]),
(16,4,51,[]),(16,5,211,[0,0,0,0,0,0,0,0]),(16,6,181,[0,0,0,0,0,0,0,0]),(16,7,45,[]),(17,2,824,[7,73,11,7,137,19,7,31,281,0]),(17,4,484,[347,5,239,31,11,0,0,0,0]),
(17,5,55,[]),(17,6,1600,[7,5,73,7,67,5,7,11,421,5,29]),(17,7,511,[7,5,241,7,107,5,0,0,0]),(17,8,63,[]),(18,2,996,[53,5,83,11,59,5,0,131,0,5]),(18,4,96,[]),
(18,5,43,[]),(18,6,643,[11,0,0,29,17,41,5,23,0,0])] (by decide +kernel),
checkedPack [
(18,8,191,[0,0,0,0,0,0,0,0]),(19,2,176,[0,0,0,0,0,0,0,0]),(19,5,887,[7,173,0,7,379,67,11,157,0,0]),(19,6,90,[]),(19,8,348,[0,0,0,0,0,0,0,0,0]),(19,9,36,[]),
(20,2,54,[]),(20,5,251,[0,0,0,0,0,0,0,0]),(20,6,116,[]),(20,7,280,[0,0,0,0,0,0,0,0,0]),(20,8,27,[]),(20,9,232,[0,0,0,0,0,0,0,0]),
(21,2,172,[0,0,0,0,0,0,0,0]),(21,5,31,[]),(21,6,476,[0,0,0,0,0,0,0,0,0]),(21,7,237,[0,0,0,0,0,0,0,0]),(21,8,27,[]),(21,9,39,[]),
(21,10,38,[]),(22,2,202,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(22,5,31,[]),(22,6,84,[]),(22,8,76,[]),(22,10,38,[]),(23,2,111,[]),(23,5,95,[]),
(23,6,148,[0,0,0,0,0,0,0,0]),(23,7,52,[]),(23,8,91,[]),(23,10,158,[0,0,0,0,0,0,0,0]),(24,2,750,[71,0,7,0,0,7,11,0,0,0]),(24,6,369,[0,0,0,0,0,0,0,0,0]),
(24,7,430,[0,0,0,0,0,0,0,0,0]),(24,8,27,[]),(24,9,92,[]),(24,10,157,[0,0,0,0,0,0,0,0]),(25,2,107,[]),(25,6,82,[]),
(25,7,54,[]),(25,8,36,[])] (by decide +kernel),
checkedPack [
(25,9,54,[]),(25,10,260,[0,0,0,0,0,0,0,0,0]),(26,2,200,[0,0,0,0,0,0,0,0]),(26,6,456,[0,0,0,0,0,0,0,0,0]),(26,7,38,[]),(26,8,92,[]),
(26,10,46,[]),(27,2,61,[]),(27,7,186,[0,0,0,0,0,0,0,0]),(27,9,45,[]),(28,2,77,[]),(28,7,68,[]),
(28,9,45,[]),(28,10,46,[]),(29,2,63,[]),(29,6,68,[]),(29,7,198,[0,0,0,0,0,0,0,0]),(29,9,39,[]),
(29,10,38,[]),(30,6,223,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(30,7,38,[]),(30,9,36,[]),(30,10,46,[]),(31,7,38,[]),(31,9,36,[]),(32,6,364,[0,0,0,0,0,0,0,0,0]),
(32,7,61,[]),(32,9,61,[]),(33,6,276,[0,0,0,0,0,0,0,0,0]),(33,9,39,[]),(33,10,38,[]),(34,6,74,[]),
(34,9,36,[]),(34,10,38,[]),(35,6,74,[]),(35,9,45,[]),(36,6,45,[]),(36,9,54,[]),
(36,10,71,[]),(37,6,45,[])] (by decide +kernel),
checkedPack [
(37,10,38,[]),(38,6,77,[]),(38,10,55,[]),(39,6,96,[]),(39,10,55,[]),(40,6,45,[]),
(40,10,176,[0,0,0,0,0,0,0,0]),(41,6,96,[]),(41,10,46,[]),(42,10,46,[]),(43,10,61,[]),(44,10,61,[]),
(45,10,46,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (by decide +kernel))))))))),
groupProof (1) 0x80000000000000000800000000000000000000000000000002000000000000000000000000000000000000000000006080000000000060800000000000000000000000182000000000000000000000000000000000142000000001c2000000004c000000003c800000008a400000078400000108000000690000034c000016800002900003700002c00024001b000a00340000000000 [
checkedPack [
(6,0,47,[]),(6,2,75,[]),(6,3,214,[19,929,409,23,89,3191,0,0]),(7,1,516,[23,0,83,0,157,101,17,0,0,0]),(7,3,199,[0,0,43,0,0,0,0,0]),(8,0,59,[]),
(8,1,36,[]),(8,3,176,[0,0,0,0,0,0,0,0]),(8,4,43,[]),(9,0,276,[0,0,0,5,0,131,0,0,0]),(9,3,116,[]),(10,0,19,[]),
(10,1,90,[]),(10,3,38,[]),(11,0,77,[]),(11,1,28,[]),(11,2,15,[]),(11,4,43,[]),
(11,5,399,[0,0,41,0,0,0,0,0,0]),(12,0,27,[])] (by decide +kernel),
checkedPack [
(12,3,27,[]),(12,5,84,[]),(13,1,30,[]),(13,3,46,[]),(13,4,27,[]),(13,6,19,[]),
(14,0,39,[]),(14,1,28,[]),(14,4,28,[]),(14,6,19,[]),(14,7,46,[]),(15,0,27,[]),
(15,3,27,[]),(15,5,28,[]),(15,6,15,[]),(16,3,52,[]),(16,8,31,[]),(17,0,47,[]),
(17,5,54,[]),(17,6,76,[])] (by decide +kernel),
checkedPack [
(17,7,28,[]),(17,8,15,[]),(18,0,27,[]),(18,3,27,[]),(18,5,26,[]),(18,9,26,[]),
(19,3,46,[]),(19,6,19,[]),(19,7,30,[]),(19,8,59,[]),(19,9,28,[]),(20,6,19,[]),
(20,7,26,[]),(20,10,19,[]),(21,3,27,[]),(21,8,31,[]),(21,9,30,[]),(21,10,39,[]),
(22,3,46,[]),(22,8,27,[])] (by decide +kernel),
checkedPack [
(22,10,27,[]),(25,3,27,[]),(25,9,28,[]),(25,10,27,[]),(27,3,27,[]),(27,9,30,[]),
(27,10,45,[]),(28,3,30,[]),(28,9,28,[]),(28,10,27,[]),(31,9,28,[]),(33,9,30,[]),
(34,9,28,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel)))),
groupProof (2) 0x10000000000000040000000000000400000000000012000000000001200000000000680000000000680000000001a0000000001b0000000006c000000003c00000000f6000000076000000078000000f9000003e400001f400007f00003d00007c0007c001f000f003c0000000000 [
checkedPack [
(6,0,7507,[7,181,13,5,157,31,7,5,103,7,23,5,7]),(6,1,19,[]),(6,2,3494,[13,5,61,29,7,5,31,7,173,5,7,31]),(6,3,13977,[7,23,13,5,61,29,7,5,31,7,173,5,7,31]),(7,0,5610,[5,0,0,229,5,41,11,607,5,0,691,0,61]),(7,1,108871,[0,251,132383,11,1097,149,5,41,401,0,5,43,733,11,5,409,0])] (by decide +kernel),
checkedPack [
(7,2,8804,[5,11,619,41,5,31,0,229,5,61,31,11,0,0]),(7,3,231,[157,11,5,83,71,41,0,0]),(8,0,38,[]),(8,1,976,[7,13,127,7,41,197,7,107,19,7]),(8,2,75,[]),(8,3,10428,[271,7,523,107,7,61,73,7,19,13,7,29,0,7]),
(8,4,30,[]),(9,0,3666,[7,53,197,7,0,31,191,199,37,7,31,13]),(9,1,1495,[7,167,13,7,37,47,7,71,23,7,197]),(9,2,767,[7,0,79,7,29,0,7,13,263,149]),(9,3,145,[0,0,0,0,0,0,0,0]),(9,4,31,[]),
(10,0,123,[]),(10,1,71,[]),(10,2,2093,[16741,29,73,47,11,16493,1249,17,241,12653,43,0]),(10,3,108,[]),(10,4,994,[11,0,31,0,0,0,53,31,0,0]),(11,0,795,[0,73,149,0,5,0,373,0,5,0]),
(11,2,83,[]),(11,3,480,[5,0,0,0,5,0,0,19,0])] (by decide +kernel),
checkedPack [
(11,4,910,[0,0,23,59,137,5,17,0,0,5]),(11,5,1145,[5,149,0,0,17,67,0,157,5,23,0]),(12,0,26,[]),(12,1,214,[0,0,0,0,0,0,0,0]),(12,2,55,[]),(12,3,126,[]),
(12,4,46,[]),(12,5,935,[5,0,0,0,5,19,193,41,5,0]),(12,6,43,[]),(13,0,27,[]),(13,2,55,[]),(13,3,45,[]),
(13,4,19,[]),(13,5,38,[]),(13,6,36,[]),(14,0,171,[0,0,0,0,0,0,0,0]),(14,3,195,[0,0,0,0,0,0,0,0]),(14,4,52,[]),
(14,5,38,[]),(14,6,45,[])] (by decide +kernel),
checkedPack [
(14,7,154,[0,0,0,0,0,0,0,0]),(15,0,123,[]),(15,3,207,[0,0,0,0,0,0,0,0]),(15,4,118,[]),(15,5,70,[]),(15,6,27,[]),
(15,7,43,[]),(16,3,201,[0,0,0,0,0,0,0,0]),(16,4,70,[]),(16,5,62,[]),(16,6,28,[]),(17,3,51,[]),
(17,4,55,[]),(17,6,106,[]),(17,7,28,[]),(17,8,47,[]),(18,3,92,[]),(18,4,52,[]),
(18,6,30,[]),(18,7,46,[])] (by decide +kernel),
checkedPack [
(18,8,45,[]),(18,9,19,[]),(19,6,27,[]),(19,7,30,[]),(19,8,61,[]),(19,9,36,[]),
(20,6,27,[]),(20,7,31,[]),(20,9,36,[]),(20,10,28,[]),(21,6,28,[]),(21,7,28,[]),
(21,9,26,[]),(21,10,36,[]),(22,7,28,[]),(22,9,26,[]),(22,10,61,[]),(23,7,30,[]),
(23,9,27,[]),(23,10,27,[])] (by decide +kernel),
checkedPack [
(24,7,30,[]),(24,9,96,[]),(24,10,27,[]),(25,7,28,[]),(25,10,28,[]),(26,7,54,[]),
(26,10,43,[]),(27,10,27,[]),(28,10,28,[]),(29,10,46,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (by decide +kernel))))))))),
groupProof (3) 0x200000000000000000200000000000000000800000000000000008000000000000000200000000000000020000000000000010200000000000018200000000000040800000000000608000000000018200000000001820000000000100000000000f08000000002f0000000001f2000000005e900000003e90000000ba40000007a40000003b000000fb0000007c00001fc00005b00003f0000bc0007c000b000f003c0000000000 [
checkedPack [
(6,0,43,[]),(6,1,102,[]),(6,2,63,[]),(6,3,102,[]),(7,0,2225977,[13,31,5,277,73,137,5,347,239,89,5,31,13,73,5,541,31,61,131,107,89,31]),(7,1,6942384,[31,5,487,2179,347,5,6689,239,8219,67,13,269,223,5,61,31,409,5,83,227,31,5,13]),
(7,2,51412,[13,773,1721,2857,31,1487,1013,5,61,31,131,5,13,379,31,5]),(7,3,51412,[13,773,1721,2857,31,1487,1013,5,61,31,131,5,13,379,31,5]),(8,0,911,[17,0,7,0,29,7,0,0,7,0]),(8,1,948,[17,0,7,23,0,7,0,37,7,0]),(8,3,27,[]),(9,0,295,[0,37,0,17,13,0,0,0,0]),
(9,1,195,[0,0,0,0,0,0,0,0]),(9,2,13438,[739,19,11,191,31,17,277,13,37,31,137,79,11,17]),(9,3,5577,[13,11,0,0,0,0,31,17,0,0,19,11,13])] (by decide +kernel),
checkedPack [
(9,4,5577,[13,11,0,0,0,0,31,17,0,0,19,11,13]),(10,0,63,[]),(10,1,70,[]),(10,2,91,[]),(10,3,62,[]),(10,5,62,[]),
(11,0,26544,[7,5,17,7,71,5,7,463,971,5,17,421,7,59,919]),(11,1,7277,[13,7,43,5,7,137,139,5,809,877,7,5,13]),(11,2,5726,[7,101,17,5,97,683,7,5,13,7,17,5,7]),(11,3,4842,[7,17,13,5,601,1009,7,5,107,7,149,5,7]),(11,4,803,[5,7,59,17,5,71,13,7,5,0]),(11,5,803,[5,7,59,17,5,71,13,7,5,0]),
(12,0,61,[]),(12,1,28,[]),(12,3,36,[]),(12,4,383,[5,0,31,0,5,47,0,0,0]),(12,6,383,[5,0,31,0,5,47,0,0,0]),(13,0,125,[]),
(13,1,59,[]),(13,2,205,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(13,3,3013,[11,31,151,0,41,0,31,0,223,173,11,31]),(13,4,1421,[307,0,0,0,61,0,29,41,109,0,229]),(13,5,4479,[499,157,31,61,0,0,11,31,0,41,37,0,31]),(13,6,4479,[499,157,31,61,0,0,11,31,0,41,37,0,31]),(14,0,51,[]),(14,1,30,[]),
(14,2,31,[]),(14,3,30,[]),(14,4,59,[]),(15,0,320,[0,0,0,0,0,0,0,0,0]),(15,1,191,[0,0,0,0,0,0,0,0]),(15,3,4119,[7,167,19,7,103,43,7,59,23,7,11,0,0]),
(15,4,305,[0,0,0,0,0,0,0,0,0]),(15,5,1820,[7,0,71,7,59,11,7,23,0,7,19]),(15,6,2246,[19,7,0,103,7,379,31,23,43,79,7,0]),(15,7,2246,[19,7,0,103,7,379,31,23,43,79,7,0]),(16,0,43,[]),(16,1,36,[]),
(16,3,52,[]),(16,4,54,[])] (by decide +kernel),
checkedPack [
(16,5,52,[]),(17,0,904,[5,7,11,229,5,433,37,7,5,0]),(17,3,36,[]),(17,5,230,[0,0,0,0,0,0,0,0]),(17,6,413,[0,0,0,0,0,0,0,0,0]),(17,7,235,[0,0,0,0,0,0,0,0]),
(17,8,235,[0,0,0,0,0,0,0,0]),(18,0,43,[]),(18,3,54,[]),(18,5,38,[]),(18,6,19,[]),(18,7,26,[]),
(18,9,26,[]),(19,0,237,[0,0,0,0,0,0,0,0]),(19,3,38,[]),(19,5,181,[0,0,0,0,0,0,0,0]),(19,6,30,[]),(19,7,31,[]),
(19,8,5021,[0,0,23,17,61,0,1249,0,337,401,0,17,0]),(19,9,5021,[0,0,23,17,61,0,1249,0,337,401,0,17,0])] (by decide +kernel),
checkedPack [
(20,0,47,[]),(20,3,36,[]),(20,5,26,[]),(20,6,19,[]),(20,7,28,[]),(20,8,27,[]),
(20,10,27,[]),(21,3,103,[]),(21,6,30,[]),(21,7,31,[]),(21,8,232,[0,0,0,0,0,0,0,0]),(21,9,68,[]),
(21,10,68,[]),(22,6,27,[]),(22,7,26,[]),(22,8,31,[]),(22,9,28,[]),(22,11,28,[]),
(23,3,27,[]),(23,8,253,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(23,9,36,[]),(23,10,573,[0,0,0,0,0,0,0,0,0,0]),(23,11,573,[0,0,0,0,0,0,0,0,0,0]),(24,8,27,[]),(25,3,27,[]),(25,9,38,[]),
(25,10,425,[0,0,0,0,0,0,0,0,0]),(26,3,30,[]),(26,9,28,[]),(26,10,27,[]),(27,3,46,[]),(27,9,96,[]),
(27,10,39,[]),(28,3,30,[]),(28,10,39,[]),(29,3,61,[]),(29,9,107,[]),(29,10,107,[]),
(30,3,46,[]),(30,10,27,[])] (by decide +kernel),
checkedPack [
(31,9,59,[]),(32,9,28,[]),(33,9,46,[]),(34,9,30,[]),(35,9,79,[]),(36,9,38,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (splitAll 3 (by decide +kernel) (by decide +kernel))))))))))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled6_1 : ImpossibleSlice 6 1 :=
  solveGrid facts6_1 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts6_2 : List (SolvedCross 6 2) := [
groupProof (-3) 0x4000000000000040000000000001000000000000100000000000440000000000e40000000003900000000039000000000f600000000f600000003c80000003d8000000f6000000fe000002e8000017800007e00003e0000fc0007c001f000f003c0000000000 [
checkedPack [
(6,0,0,[1,1]),(6,1,43,[]),(6,2,63,[]),(6,3,17,[]),(7,0,0,[1,1]),(7,1,2225977,[13,31,5,277,73,137,5,347,239,89,5,31,13,73,5,541,31,61,131,107,89,31]),
(7,2,3336279,[5,367,2971,13,31,257,11059,499,5,31,89,193,5,61,31,13,5,907,19753,31,5,89]),(7,3,7401817,[5,2437,1951,31,5,1061,109,1543,31,773,337,563,5,31,389,269,5,53,13,479,5,167,463]),(8,0,0,[1,1]),(8,1,911,[17,0,7,0,29,7,0,0,7,0]),(8,2,37,[]),(8,3,509,[17,73,7,113,0,7,23,0,7]),
(8,4,399,[7,17,19,7,67,0,7,97,0]),(9,0,0,[1,1]),(9,1,295,[0,37,0,17,13,0,0,0,0]),(9,2,2413325,[31,13,8693,11,151,31,6079,4219,53,17,31,293,113,11,197,31,419,17,9277,151,31,1097]),(9,3,928,[17,97,19,79,71,13,59,0,17,11]),(9,4,2666,[151,0,37,11,0,17,71,0,19,0,0,13]),
(10,0,0,[1,1]),(10,1,63,[])] (by decide +kernel),
checkedPack [
(10,2,47,[]),(10,3,21,[]),(10,4,33,[]),(10,5,35,[]),(11,1,26544,[7,5,17,7,71,5,7,463,971,5,17,421,7,59,919]),(11,2,62421,[13,97,7,113843,1759,7,2657,5,7,37,2287,5,13,17,7,5]),
(11,3,21252,[5,7,13,17,5,199,389,7,5,97,7,109,5,7,13]),(11,4,7098,[7,5,17,7,139,5,71,227,197,7,17,881,7]),(11,5,240,[0,0,0,0,0,0,0,0]),(12,1,61,[]),(12,2,29,[]),(12,3,105,[]),
(12,4,39,[]),(12,5,113,[]),(12,6,225,[0,0,0,0,0,0,0,0]),(13,1,125,[])] (by decide +kernel),
checkedPack [
(13,2,27602,[1613,29,0,0,661,101,0,11,1609,0,0,1993,0,0,0]),(13,3,3555,[31,41,0,11,0,31,0,29,241,0,31,0])] (by decide +kernel),
checkedPack [
(13,4,2409,[0,503,0,487,0,29,109,0,0,97,0,0]),(13,6,10580,[0,263,0,191,0,1019,661,0,41,223,83,0,29,109]),(14,1,51,[]),(14,3,57,[]),(14,4,41,[]),(14,5,47,[]),
(14,7,21,[]),(15,1,320,[0,0,0,0,0,0,0,0,0]),(15,2,39,[]),(15,3,107,[]),(15,4,263,[0,0,0,0,0,0,0,0,0]),(15,5,113,[]),
(15,6,205,[0,0,0,0,0,0,0,0]),(15,7,58,[]),(16,1,43,[]),(16,2,29,[]),(16,4,157,[0,0,0,0,0,0,0,0]),(16,5,49,[]),
(16,6,24,[]),(16,7,61,[])] (by decide +kernel),
checkedPack [
(17,1,904,[5,7,11,229,5,433,37,7,5,0]),(17,2,222,[0,0,0,0,0,0,0,0]),(17,4,161,[0,0,0,0,0,0,0,0]),(17,5,23,[]),(17,6,2777,[13,73,5,41,37,7,19,11,7,281,5,7]),(17,7,21,[]),
(18,1,43,[]),(18,4,29,[]),(18,5,51,[]),(18,6,59,[]),(18,7,37,[]),(19,1,237,[0,0,0,0,0,0,0,0]),
(19,2,222,[0,0,0,0,0,0,0,0]),(19,4,160,[0,0,0,0,0,0,0,0]),(19,5,209,[0,0,0,0,0,0,0,0]),(19,6,24,[]),(19,7,58,[]),(20,1,47,[]),
(20,2,29,[]),(20,4,79,[])] (by decide +kernel),
checkedPack [
(20,5,43,[]),(20,6,41,[]),(20,7,51,[]),(21,2,80,[]),(21,5,100,[]),(21,6,99,[]),
(21,7,44,[]),(22,2,39,[]),(22,5,47,[]),(22,6,43,[]),(22,7,67,[]),(23,2,47,[]),
(23,5,114,[]),(23,6,44,[]),(23,7,77,[]),(24,2,37,[]),(24,6,79,[]),(25,2,69,[]),
(26,2,39,[]),(27,2,44,[])] (by decide +kernel),
checkedPack [
(28,2,37,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel)))),
groupProof (-2) 0x8000000000200000000020000000008000000008000000020000000000000018000001000000600000280000a400064000d000f003c0000000000 [
checkedPack [
(6,0,13,[]),(6,1,3372,[7,157,5,7,37,13,7,53,29,7,5,71]),(6,2,17,[]),(6,3,3167,[5,13,127,31,5,71,109,7,5,127,7,23]),(7,0,24,[]),(7,1,160,[0,0,0,0,0,0,0,0]),
(7,2,959,[31,0,0,5,223,31,0,5,11,97]),(7,3,1590,[11,31,0,5,101,0,31,5,149,41,11]),(8,0,27,[]),(8,2,19,[]),(8,3,763,[7,0,17,7,13,0,7,19,43,7]),(9,0,954,[7,13,0,7,0,191,7,167,37,7]),
(9,3,93,[]),(9,4,339,[541,29,7,0,47,7,31,0,0]),(10,0,17,[]),(10,3,231,[0,0,0,0,0,0,0,0]),(10,5,290,[0,17,37,0,0,0,0,0,0]),(11,3,113,[]),
(11,5,119,[]),(12,5,44,[])] (by decide +kernel),
checkedPack [
(12,6,19,[]),(13,6,143,[0,0,0,0,0,0,0,0]),(14,5,206,[0,0,0,0,0,0,0,0]),(14,6,17,[]),(16,5,233,[0,0,0,0,0,0,0,0]),(17,5,209,[0,0,0,0,0,0,0,0]),
(18,5,50,[]),(19,5,23,[]),(20,5,65,[]),(21,5,23,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (-1) 0x20000000000000800000000000000000000000020000000000220000000001c00000000014800000000220000000078000000016c00000008c000000780000005b0000001c00000b000005b0000270000f00006c0017000e002c0000000000 [
checkedPack [
(6,0,47,[]),(6,1,79,[]),(6,3,41,[]),(7,1,114,[]),(7,2,17,[]),(7,3,1504,[0,17,157,131,109,127,103,0,107,0,0]),
(8,0,59,[]),(8,1,97,[]),(8,2,29,[]),(8,4,127,[]),(9,0,276,[0,0,0,5,0,131,0,0,0]),(9,1,44,[]),
(9,3,119,[]),(9,4,1307,[5,11,227,193,5,0,211,0,5,59,47]),(10,2,17,[]),(10,3,33,[]),(10,4,87,[]),(10,5,41,[]),
(11,0,77,[]),(11,1,1399,[139,7,0,0,7,67,109,7,47,233,7])] (by decide +kernel),
checkedPack [
(11,2,21,[]),(11,5,44,[]),(12,0,27,[]),(12,1,29,[]),(12,3,39,[]),(12,4,23,[]),
(12,6,21,[]),(13,2,17,[]),(13,3,1905,[3137,109,5,89,157,29,5,353,19,13007,5]),(13,5,50,[]),(14,0,39,[]),(14,1,37,[]),
(14,2,21,[]),(15,0,27,[]),(15,1,29,[]),(15,3,33,[]),(15,4,23,[]),(15,6,21,[]),
(16,3,39,[]),(16,4,35,[])] (by decide +kernel),
checkedPack [
(16,5,35,[]),(16,6,33,[]),(17,0,47,[]),(17,1,37,[]),(17,5,24,[]),(18,0,27,[]),
(18,1,29,[]),(18,3,33,[]),(18,4,23,[]),(18,6,21,[]),(19,3,49,[]),(19,4,99,[]),
(19,5,24,[]),(19,6,37,[]),(20,1,37,[]),(20,5,24,[]),(21,1,29,[]),(21,4,23,[]),
(21,6,21,[]),(22,4,35,[])] (by decide +kernel),
checkedPack [
(22,5,35,[]),(22,6,33,[]),(23,1,37,[]),(23,5,24,[]),(24,1,29,[]),(26,1,37,[]),
(27,1,29,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (0) 0x2000000000000020000000000000a000000000000a000000000002a00000000002a000000000028000000000a80000000002000000002a00000001880000001a80000005a0000007a000001e800001e800003a00003a0000b800078000e000e00380000000000 [
checkedPack [
(6,1,47195,[19,7,167,463,7,11,271,7,59,31,7,47,311,7,31,11]),(6,2,23,[]),(6,3,92,[]),(7,1,8302661,[127,113,5,11,463,443,5,127,241,167,5,107,617,11,127,139,19,3793,5,233,97,127,5])] (by decide +kernel),
checkedPack [
(7,2,6537957,[2593,173,5,79,241,30259,5,11,5711,19,5,47,709,269,5,139,769,11,0,37,1609,281,5])] (by decide +kernel),
checkedPack [
(7,3,4888495,[73,8849,5,2221,21859,79,11,37,137,73,5,6703,19,641,5,101,11,139,5,47,1109,1559,5]),(8,1,14589,[5,137,17,11,5,233,467,113,5,59,17,83,5,11]),(8,2,19,[]),(8,3,1808527,[5,107,4799,17,5,173,293,317,5,23,839,17,5,971,11,353,41,5507,683,17,5]),(9,1,165,[0,0,0,0,0,0,0,0]),(9,2,38026,[71,23,19,47,1123,0,43,13,0,41,61,211,23,307,37,17]),
(9,3,11720,[137,37,0,181,257,17,23,13,503,0,19,47,0,0]),(9,4,1704,[47,13,109,0,19,0,263,37,41,0,23]),(10,1,267604,[157,46811,13,43,7,97,2287,7,523,1049,7,163,179,7,13,89,7,43,547]),(10,2,21,[]),(10,3,12374,[59,73,7,41,103,127,11,191,7,13,73,7,127,29]),(10,5,29,[]),
(11,1,150,[0,0,0,0,0,0,0,0]),(11,3,1947,[0,31,139,19,89,0,31,241,101,103,0]),(11,4,3589,[727,19,0,937,0,37,43,0,0,29,113,0])] (by decide +kernel),
checkedPack [
(11,5,5255,[139,359,31,19,0,73,0,31,29,0,0,0,31]),(12,1,58,[]),(12,3,913,[61,7,13,31,7,5,29,7,31,5]),(12,4,17,[]),(12,5,834,[5,7,29,0,5,23,61,7,37,0]),(13,1,945,[7,5,17,7,23,5,7,59,31,5]),
(13,3,6472,[557,31,17,283,5,223,31,509,5,11,17,31,5]),(13,4,101,[]),(13,5,98,[]),(13,6,2312,[11,17,7,211,23,7,5,577,7,17,5,0]),(14,1,690,[0,79,29,137,0,97,151,0,0,0]),(14,3,8149,[29,127,281,0,43,0,53,67,127,13,59,547,163]),
(14,4,17,[]),(14,5,8554,[13,0,0,0,113,0,571,29,131,137,59,0,13,0]),(14,6,43,[]),(15,1,1529,[0,149,31,17,0,0,0,31,0,0,0])] (by decide +kernel),
checkedPack [
(15,3,18960,[0,1193,31,79,0,109,0,31,29,71,0,61,31,0,163]),(15,4,3728,[31,0,107,61,0,31,17,0,71,0,29,421]),(15,5,199,[0,0,0,0,0,0,0,0]),(15,6,50,[]),(16,1,151,[0,0,0,0,0,0,0,0]),(16,3,1084,[67,17,0,19,0,13,23,0,47,17,0]),
(16,4,21,[]),(16,6,19,[]),(17,1,225,[0,0,0,0,0,0,0,0]),(17,3,58,[]),(17,5,85,[]),(17,6,193,[0,0,0,0,0,0,0,0]),
(18,1,44,[]),(18,5,63,[]),(18,6,19,[]),(19,1,244,[0,0,0,0,0,0,0,0]),(19,3,95,[])] (by decide +kernel),
checkedPack [
(19,5,534,[61,0,17,0,11,0,0,0,0,0]),(20,1,182,[0,0,0,0,0,0,0,0]),(21,1,44,[]),(21,3,27,[]),(21,5,29,[]),(22,1,898,[5,0,0,61,5,83,53,269,5,0]),
(22,3,950,[0,0,0,269,0,0,5,0,0,0]),(23,1,212,[0,0,0,0,0,0,0,0]),(23,3,27,[]),(23,5,182,[0,0,0,0,0,0,0,0]),(24,1,50,[]),(24,3,226,[0,0,0,0,0,0,0,0]),
(24,5,187,[0,0,0,0,0,0,0,0]),(25,3,893,[17,113,43,19,0,0,229,0,0,0]),(25,5,29,[]),(26,3,226,[0,0,0,0,0,0,0,0]),(26,5,126,[]),(27,5,29,[]),
(28,5,174,[0,0,0,0,0,0,0,0])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (1) 0x80000000002000000000200000000090000000090000000240000002400000190000019000006400000c0000f000070001d000f003c0000000000 [
checkedPack [
(6,0,33,[]),(6,1,75,[]),(6,2,19,[]),(6,3,41,[]),(7,0,612,[17,0,0,0,53,0,0,281,17,0]),(7,1,133,[0,0,0,0,0,0,0,0]),
(7,2,1148,[0,23,0,149,0,0,0,109,0,103,0]),(7,3,114,[]),(8,0,321,[23,0,0,0,19,43,67,0,0]),(8,2,77,[]),(8,3,33,[]),(8,4,127,[]),
(9,2,206,[0,0,0,0,0,0,0,0]),(9,3,1365,[137,5,0,107,7,5,223,7,11,1447,7]),(9,4,67,[]),(10,2,23,[]),(10,3,33,[]),(10,4,37,[]),
(10,5,41,[]),(11,2,24,[])] (by decide +kernel),
checkedPack [
(11,3,87,[]),(12,2,29,[]),(12,5,35,[]),(12,6,21,[]),(13,2,41,[]),(13,5,23,[]),
(13,6,21,[]),(14,2,27,[]),(14,5,23,[]),(14,6,23,[]),(15,2,119,[]),(15,5,245,[0,0,0,0,0,0,0,0]),
(16,2,29,[]),(16,5,47,[]),(17,2,140,[0,0,0,0,0,0,0,0]),(17,5,23,[]),(18,2,35,[]),(18,5,27,[]),
(19,5,29,[]),(20,5,29,[])] (by decide +kernel),
checkedPack [
(21,5,27,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x20000000000000200000000000002000000000000a000000000000200000000000a00000000008000000000088000000000a0000000028000000010800000012800000018000000720000002800000e000006200002a0000f000078000a000e00280000000000 [
checkedPack [
(6,1,3494,[13,5,61,29,7,5,31,7,173,5,7,31]),(6,3,3167,[5,13,127,31,5,71,109,7,5,127,7,23]),(7,1,7236,[101,11,41,71,83,257,0,5,149,1009,277,5,557]),(7,2,12887,[409,31,5,11,863,439,31,0,607,83,5,31,0,11]),(7,3,7225,[61,0,5,11,0,167,5,0,31,0,5,131,0]),(8,1,4549,[7,73,13,7,43,197,7,0,19,7,17,0,7]),
(8,3,3953,[17,13,7,149,107,503,211,41,7,29,0,7]),(9,1,98,[]),(9,2,19,[]),(9,3,813,[127,53,7,0,31,7,269,13,7,29]),(9,4,17,[]),(10,2,19,[]),
(10,3,2386,[11,31,0,97,29,0,31,0,0,103,11,31]),(10,4,17,[]),(10,5,290,[0,17,37,0,0,0,0,0,0]),(11,1,58,[])] (by decide +kernel),
checkedPack [
(11,3,164,[0,0,0,0,0,0,0,0]),(11,5,126,[]),(12,1,226,[0,0,0,0,0,0,0,0]),(12,5,397,[5,67,0,0,5,37,0,0,0]),(12,6,19,[]),(13,3,123,[]),
(13,4,21,[]),(13,5,44,[]),(14,1,101,[]),(14,3,47,[]),(15,1,70,[]),(15,4,17,[]),
(15,5,169,[0,0,0,0,0,0,0,0]),(15,6,27,[]),(16,3,153,[0,0,0,0,0,0,0,0]),(16,4,17,[]),(17,1,44,[]),(17,3,50,[]),
(17,6,23,[]),(18,1,44,[])] (by decide +kernel),
checkedPack [
(18,6,23,[]),(19,3,58,[]),(19,5,29,[]),(20,1,50,[]),(20,3,44,[]),(21,1,44,[]),
(21,5,29,[]),(22,5,29,[]),(23,1,50,[]),(23,3,44,[]),(24,1,44,[]),(25,3,27,[]),
(25,5,29,[]),(26,3,44,[]),(27,5,49,[]),(28,5,29,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (3) 0x2000000000000020000000000000800000000000080000000000220000000000720000000001c8000000001c8000000007b000000007b00000001e40000001ec0000007b0000007f0000037400000bc00007f00001f0000fc0007c001f000f003c0000000000 [
checkedPack [
(6,0,43,[]),(6,1,63,[]),(6,2,17,[]),(6,3,17,[]),(7,0,2225977,[13,31,5,277,73,137,5,347,239,89,5,31,13,73,5,541,31,61,131,107,89,31]),(7,1,3336279,[5,367,2971,13,31,257,11059,499,5,31,89,193,5,61,31,13,5,907,19753,31,5,89]),
(7,2,7401817,[5,2437,1951,31,5,1061,109,1543,31,773,337,563,5,31,389,269,5,53,13,479,5,167,463]),(7,3,503,[241,859,53,13,5,5653,479,643,5]),(8,0,911,[17,0,7,0,29,7,0,0,7,0]),(8,1,37,[]),(8,2,509,[17,73,7,113,0,7,23,0,7]),(8,3,399,[7,17,19,7,67,0,7,97,0]),
(8,4,399,[7,17,19,7,67,0,7,97,0]),(9,0,295,[0,37,0,17,13,0,0,0,0]),(9,1,2413325,[31,13,8693,11,151,31,6079,4219,53,17,31,293,113,11,197,31,419,17,9277,151,31,1097]),(9,2,928,[17,97,19,79,71,13,59,0,17,11]),(9,3,2666,[151,0,37,11,0,17,71,0,19,0,0,13]),(9,4,210,[0,0,0,0,0,0,0,0]),
(10,0,63,[]),(10,1,47,[])] (by decide +kernel),
checkedPack [
(10,2,21,[]),(10,3,33,[]),(10,4,35,[]),(10,5,35,[]),(11,0,26544,[7,5,17,7,71,5,7,463,971,5,17,421,7,59,919]),(11,1,62421,[13,97,7,113843,1759,7,2657,5,7,37,2287,5,13,17,7,5]),
(11,2,21252,[5,7,13,17,5,199,389,7,5,97,7,109,5,7,13]),(11,3,7098,[7,5,17,7,139,5,71,227,197,7,17,881,7]),(11,4,240,[0,0,0,0,0,0,0,0]),(12,0,61,[]),(12,1,29,[]),(12,2,105,[]),
(12,3,39,[]),(12,4,113,[]),(12,5,225,[0,0,0,0,0,0,0,0]),(12,6,225,[0,0,0,0,0,0,0,0]),(13,0,125,[])] (by decide +kernel),
checkedPack [
(13,1,27602,[1613,29,0,0,661,101,0,11,1609,0,0,1993,0,0,0]),(13,2,3555,[31,41,0,11,0,31,0,29,241,0,31,0])] (by decide +kernel),
checkedPack [
(13,3,2409,[0,503,0,487,0,29,109,0,0,97,0,0]),(13,5,10580,[0,263,0,191,0,1019,661,0,41,223,83,0,29,109]),(14,0,51,[]),(14,2,57,[]),(14,3,41,[]),(14,4,47,[]),
(14,6,21,[]),(14,7,21,[]),(15,0,320,[0,0,0,0,0,0,0,0,0]),(15,1,39,[]),(15,2,107,[]),(15,3,263,[0,0,0,0,0,0,0,0,0]),
(15,4,113,[]),(15,5,205,[0,0,0,0,0,0,0,0]),(15,6,58,[]),(16,0,43,[]),(16,1,29,[]),(16,3,157,[0,0,0,0,0,0,0,0]),
(16,4,49,[]),(16,5,24,[])] (by decide +kernel),
checkedPack [
(16,6,61,[]),(17,0,904,[5,7,11,229,5,433,37,7,5,0]),(17,1,222,[0,0,0,0,0,0,0,0]),(17,3,161,[0,0,0,0,0,0,0,0]),(17,4,23,[]),(17,5,2777,[13,73,5,41,37,7,19,11,7,281,5,7]),
(17,6,21,[]),(18,0,43,[]),(18,3,29,[]),(18,4,51,[]),(18,5,59,[]),(18,6,37,[]),
(19,0,237,[0,0,0,0,0,0,0,0]),(19,1,222,[0,0,0,0,0,0,0,0]),(19,3,160,[0,0,0,0,0,0,0,0]),(19,4,209,[0,0,0,0,0,0,0,0]),(19,5,24,[]),(19,6,58,[]),
(20,0,47,[]),(20,1,29,[])] (by decide +kernel),
checkedPack [
(20,3,79,[]),(20,4,43,[]),(20,5,41,[]),(20,6,51,[]),(21,1,80,[]),(21,4,100,[]),
(21,5,99,[]),(21,6,44,[]),(22,1,39,[]),(22,4,47,[]),(22,5,43,[]),(22,6,67,[]),
(23,1,47,[]),(23,4,114,[]),(23,5,44,[]),(23,6,77,[]),(24,1,37,[]),(24,5,79,[]),
(25,1,69,[]),(26,1,39,[])] (by decide +kernel),
checkedPack [
(27,1,44,[]),(28,1,37,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled6_2 : ImpossibleSlice 6 2 :=
  solveGrid facts6_2 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts6_3 : List (SolvedCross 6 3) := [
groupProof (-3) 0x400000004000000000000010000004000000000010000100000000400180000000000 [
checkedPack [
(6,1,102,[]),(6,2,17,[]),(7,2,17,[]),(9,2,73,[]),(10,2,17,[]),(12,2,23,[]),
(13,2,17,[]),(15,2,25,[]),(16,2,17,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x10000000010000000040000000500000014000001400000700000700001c0001c00070007001c0000000000 [
checkedPack [
(6,0,7507,[7,181,13,5,157,31,7,5,103,7,23,5,7]),(6,1,13977,[7,23,13,5,61,29,7,5,31,7,173,5,7,31]),(6,2,3167,[5,13,127,31,5,71,109,7,5,127,7,23]),(7,0,5610,[5,0,0,229,5,41,11,607,5,0,691,0,61]),(7,1,771,[5,11,43,79,5,0,31,89,5,0]),(7,2,738,[89,149,5,41,31,0,0,163,0,31]),
(8,0,38,[]),(8,1,1181,[7,73,43,7,0,13,7,17,139,7,0]),(8,2,65,[]),(9,0,3666,[7,53,197,7,0,31,191,199,37,7,31,13]),(9,1,1773,[31,7,23,0,7,31,0,7,0,277,7]),(9,2,160,[0,0,0,0,0,0,0,0]),
(10,0,123,[]),(10,1,165,[0,0,0,0,0,0,0,0]),(10,2,63,[]),(11,0,795,[0,73,149,0,5,0,373,0,5,0]),(11,1,183,[0,0,0,0,0,0,0,0]),(11,2,348,[19,5,17,0,0,5,0,0,0]),
(12,0,26,[]),(12,1,63,[])] (by decide +kernel),
checkedPack [
(12,2,61,[]),(13,0,27,[]),(13,2,30,[]),(14,0,171,[0,0,0,0,0,0,0,0]),(14,2,48,[]),(15,0,123,[]),
(15,2,108,[]),(16,2,33,[]),(17,2,219,[0,0,0,0,0,0,0,0]),(18,2,47,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x180001800070007001c0000000000 [
checkedPack [
(6,0,33,[]),(6,1,214,[19,929,409,23,89,3191,0,0]),(6,2,41,[]),(7,0,612,[17,0,0,0,53,0,0,281,17,0]),(7,1,45,[]),(7,2,687,[43,313,181,31,13,139,0,0,31,0]),
(8,0,321,[23,0,0,0,19,43,67,0,0]),(8,1,36,[]),(8,2,39,[]),(9,1,25,[]),(9,2,51,[]),(10,1,42,[]),
(10,2,25,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x10000004000000000018000180000000600180000000000 [
checkedPack [
(6,1,74,[]),(6,2,92,[]),(7,1,18,[]),(7,2,17,[]),(9,1,23,[]),(9,2,60,[]),
(10,1,18,[]),(10,2,17,[]),(12,2,25,[]),(13,2,17,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x180001800070007001c0000000000 [
checkedPack [
(6,0,33,[]),(6,1,214,[19,929,409,23,89,3191,0,0]),(6,2,41,[]),(7,0,612,[17,0,0,0,53,0,0,281,17,0]),(7,1,45,[]),(7,2,687,[43,313,181,31,13,139,0,0,31,0]),
(8,0,321,[23,0,0,0,19,43,67,0,0]),(8,1,36,[]),(8,2,39,[]),(9,1,25,[]),(9,2,51,[]),(10,1,42,[]),
(10,2,25,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x10000000010000000040000000500000014000001400000700000700001c0001c00070007001c0000000000 [
checkedPack [
(6,0,7507,[7,181,13,5,157,31,7,5,103,7,23,5,7]),(6,1,13977,[7,23,13,5,61,29,7,5,31,7,173,5,7,31]),(6,2,3167,[5,13,127,31,5,71,109,7,5,127,7,23]),(7,0,5610,[5,0,0,229,5,41,11,607,5,0,691,0,61]),(7,1,771,[5,11,43,79,5,0,31,89,5,0]),(7,2,738,[89,149,5,41,31,0,0,163,0,31]),
(8,0,38,[]),(8,1,1181,[7,73,43,7,0,13,7,17,139,7,0]),(8,2,65,[]),(9,0,3666,[7,53,197,7,0,31,191,199,37,7,31,13]),(9,1,1773,[31,7,23,0,7,31,0,7,0,277,7]),(9,2,160,[0,0,0,0,0,0,0,0]),
(10,0,123,[]),(10,1,165,[0,0,0,0,0,0,0,0]),(10,2,63,[]),(11,0,795,[0,73,149,0,5,0,373,0,5,0]),(11,1,183,[0,0,0,0,0,0,0,0]),(11,2,348,[19,5,17,0,0,5,0,0,0]),
(12,0,26,[]),(12,1,63,[])] (by decide +kernel),
checkedPack [
(12,2,61,[]),(13,0,27,[]),(13,2,30,[]),(14,0,171,[0,0,0,0,0,0,0,0]),(14,2,48,[]),(15,0,123,[]),
(15,2,108,[]),(16,2,33,[]),(17,2,219,[0,0,0,0,0,0,0,0]),(18,2,47,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x400000004000000000000010000004000000000010000100000000400180000000000 [
checkedPack [
(6,1,102,[]),(6,2,17,[]),(7,2,17,[]),(9,2,73,[]),(10,2,17,[]),(12,2,23,[]),
(13,2,17,[]),(15,2,25,[]),(16,2,17,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled6_3 : ImpossibleSlice 6 3 :=
  solveGrid facts6_3 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts7_0 : List (SolvedCross 7 0) := [
groupProof (-3) 0x40000010000000000040000400011000000000000000000 [
checkedPack [
(8,0,0,[1,1]),(8,4,73,[]),(9,4,999,[0,167,23,19,0,17,37,257,67,0]),(10,4,181,[0,0,0,0,0,0,0,0]),(12,4,26,[]),(13,4,27,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x40000400018000800000000000000 [
checkedPack [
(7,3,18,[]),(8,3,981,[3,5,89,41,3,5,3,211,2797,5]),(8,4,150,[0,0,0,0,0,0,0,0]),(9,4,91,[]),(10,4,432,[37,73,0,0,149,19,139,239,0])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x80000000800000020000002000000800000000002000020000c000c00000000000000 [
checkedPack [
(7,2,691,[11,41,0,5,0,17,0,5,0,0]),(7,3,268175,[5,191,1427,971,5,353,29,821,5,59,23,107,17,809,11,173,5,1289,359]),(8,2,40,[]),(8,3,17,[]),(9,3,213,[0,0,0,0,0,0,0,0]),(10,3,60,[]),
(12,3,21,[]),(13,3,63,[]),(14,3,17,[]),(15,3,36,[]),(16,3,31,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x400000004000000100000010000004000000000010000100006000600000000000000 [
checkedPack [
(7,1,691,[11,41,0,5,0,17,0,5,0,0]),(7,2,268175,[5,191,1427,971,5,353,29,821,5,59,23,107,17,809,11,173,5,1289,359]),(8,1,40,[]),(8,2,17,[]),(9,2,213,[0,0,0,0,0,0,0,0]),(10,2,60,[]),
(12,2,21,[]),(13,2,63,[]),(14,2,17,[]),(15,2,36,[]),(16,2,31,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x10000100016000e00000000000000 [
checkedPack [
(7,1,18,[]),(7,2,1486545,[31,10159,11,17,311,31,13,12211,53,2399,31,17,11,571,71,31,19,239,13,17,31]),(7,3,1486545,[31,10159,11,17,311,31,13,12211,53,2399,31,17,11,571,71,31,19,239,13,17,31]),(8,1,981,[3,5,89,41,3,5,3,211,2797,5]),(8,2,150,[0,0,0,0,0,0,0,0]),(8,4,150,[0,0,0,0,0,0,0,0]),
(9,2,91,[]),(10,2,432,[37,73,0,0,149,19,139,239,0])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x800000200000000000800058001e000a00000000000000 [
checkedPack [
(7,1,44418,[3,17,3,29,97,31,3,1307,3,17,31,191,3,43,3,31]),(7,3,44418,[3,17,3,29,97,31,3,1307,3,17,31,191,3,43,3,31]),(8,1,73,[]),(8,2,12,[]),(8,3,12,[]),(8,4,73,[]),
(9,1,999,[0,167,23,19,0,17,37,257,67,0]),(9,2,936,[13,0,41,17,67,0,43,23,0,263]),(9,4,936,[13,0,41,17,67,0,43,23,0,263]),(10,1,181,[0,0,0,0,0,0,0,0]),(12,1,26,[]),(13,1,27,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled7_0 : ImpossibleSlice 7 0 :=
  solveGrid facts7_0 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts7_1 : List (SolvedCross 7 1) := [
groupProof (-3) 0x8000000000000000200000000000000000000000000000008000000000000008000000000000020000000000000200000000000008000000000002100000000000840000000000240000000002d0000000002d000000000e400000000f400000002d00000001d000000074000000f4000003d000001d00000340000340000d400054001f000d00000000000000 [
checkedPack [
(7,0,0,[1,1]),(7,2,30,[]),(7,3,12579,[3,17,3,31,181,149,3,311,3,17,101,83,3,31]),(8,0,0,[1,1]),(8,1,0,[1,1]),(8,2,201,[0,0,0,0,0,0,0,0]),
(8,3,573,[5,11,0,0,5,0,13,41,5,0]),(8,4,58,[]),(9,0,0,[1,1]),(9,2,693,[13,0,0,23,239,19,0,17,137,0]),(9,4,5394,[23,0,13,0,239,0,43,19,277,41,167,23,0]),(10,0,0,[1,1]),
(10,2,122,[]),(10,4,630,[3,131,3,0,101,17,3,173,3,0]),(10,5,620,[3,19,3,103,607,37,3,17,3,0]),(11,2,36,[]),(11,4,232,[0,0,0,0,0,0,0,0]),(11,5,58,[]),
(12,2,12058,[41,17,0,1283,263,1259,11,0,0,17,839,0,0,59]),(12,4,290,[0,0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(12,5,7927,[17,11,239,0,491,0,0,29,17,773,0,11,23]),(13,2,95,[]),(13,4,57,[]),(13,5,60,[]),(13,6,34,[]),(14,2,30,[]),
(14,4,94,[]),(14,5,39,[]),(14,6,18,[]),(14,7,46,[]),(15,2,61,[]),(15,4,44,[]),
(15,5,335,[0,0,0,0,0,0,0,0,0]),(15,6,18,[]),(15,7,146,[0,0,0,0,0,0,0,0]),(16,2,39,[]),(16,4,75,[]),(16,5,44,[]),
(16,6,34,[]),(17,2,39,[])] (by decide +kernel),
checkedPack [
(17,4,85,[]),(17,5,39,[]),(17,6,24,[]),(18,2,123,[]),(18,4,44,[]),(18,5,198,[0,0,0,0,0,0,0,0]),
(18,7,53,[]),(19,2,42,[]),(19,4,480,[0,0,0,0,0,0,0,0,0]),(19,5,44,[]),(19,6,52,[]),(19,7,81,[]),
(20,2,36,[]),(20,5,39,[]),(20,6,24,[]),(20,7,46,[]),(21,2,46,[]),(21,4,44,[]),
(21,5,49,[]),(21,7,44,[])] (by decide +kernel),
checkedPack [
(22,2,45,[]),(22,4,75,[]),(22,5,44,[]),(22,7,72,[]),(23,2,39,[]),(23,5,42,[]),
(24,2,46,[]),(24,7,44,[]),(25,2,131,[0,0,0,0,0,0,0,0]),(25,7,31,[]),(26,5,45,[]),(27,5,49,[]),
(28,5,53,[]),(29,5,75,[]),(30,5,49,[]),(32,5,60,[]),(33,5,58,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (-2) 0x2000000000000000080000000000000000000000000000002000000000000012000000000000048000000000000080000000000012000000000001000000000000480000000000680000000001a000000000020000000002c000000006c00000001e00000000f00000006c0000005c0000017000001f000003c00003c0000b0000700019000d00000000000000 [
checkedPack [
(7,0,0,[1,1]),(7,2,152845,[13,1033,239,277,31,1613,659,11,17,31,433,19,13,79,31,1019,17,11]),(7,3,61,[]),(8,0,0,[1,1]),(8,3,126,[]),(8,4,169,[0,0,0,0,0,0,0,0]),
(9,2,748,[103,13,0,0,0,191,229,0,73,0]),(9,3,311,[37,31,0,13,0,0,23,0,0]),(9,4,609,[0,0,0,0,11,23,0,0,13,0]),(10,2,381,[103,167,0,173,0,193,19,0,0]),(10,3,181,[0,0,0,0,0,0,0,0]),(10,5,100,[]),
(11,2,94,[]),(11,3,92,[]),(11,4,87,[]),(11,5,300,[3,67,3,0,0,0,0,0,0]),(12,2,37,[]),(12,3,87,[]),
(12,4,93,[]),(12,5,46,[])] (by decide +kernel),
checkedPack [
(13,2,96,[]),(13,3,929,[229,19,0,31,59,5,0,73,31,5]),(13,4,18,[]),(13,5,96,[]),(13,6,49,[]),(14,2,37,[]),
(14,3,92,[]),(14,4,90,[]),(14,6,131,[0,0,0,0,0,0,0,0]),(15,2,46,[]),(15,3,36,[]),(15,4,63,[]),
(15,6,57,[]),(16,2,90,[]),(16,3,97,[]),(16,5,84,[]),(16,6,34,[]),(17,2,45,[]),
(17,3,44,[]),(17,4,151,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(17,5,34,[]),(18,3,39,[]),(18,4,66,[]),(18,5,121,[]),(18,6,36,[]),(19,2,30,[]),
(19,3,44,[]),(19,5,89,[]),(19,6,187,[0,0,0,0,0,0,0,0]),(20,2,31,[]),(20,3,125,[]),(20,5,96,[]),
(21,3,46,[]),(22,3,165,[0,0,0,0,0,0,0,0]),(22,5,165,[0,0,0,0,0,0,0,0]),(22,6,29,[]),(23,3,44,[]),(23,5,57,[]),
(23,6,42,[]),(24,3,60,[])] (by decide +kernel),
checkedPack [
(24,6,36,[]),(25,6,29,[]),(26,3,180,[0,0,0,0,0,0,0,0]),(26,6,29,[]),(27,3,63,[]),(28,3,133,[0,0,0,0,0,0,0,0]),
(28,6,94,[]),(29,3,59,[]),(29,6,36,[]),(30,3,36,[]),(32,3,59,[]),(33,3,39,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (-1) 0x400000000010000000001000000000400000000000000003000000030000000c000000d00000140000240000d000040001c000c00000000000000 [
checkedPack [
(7,2,493334,[5,11,587,167,5,47,23,2423,5,59,1637,11,5,1091,383,251,41,23,263]),(7,3,24,[]),(8,2,42,[]),(8,3,31,[]),(8,4,34,[]),(9,4,514,[5,149,0,19,23,0,0,73,5,0]),
(10,2,19,[]),(10,4,66,[]),(10,5,19,[]),(11,2,29,[]),(11,5,425,[67,59,3,31,3,0,37,103,0]),(12,2,15,[]),
(12,4,31,[]),(13,2,96,[]),(13,4,144,[0,0,0,0,0,0,0,0]),(13,5,19,[]),(14,4,52,[]),(14,5,29,[]),
(15,4,34,[]),(15,5,15,[])] (by decide +kernel),
checkedPack [
(16,4,53,[]),(16,5,31,[]),(18,4,31,[]),(19,4,45,[]),(20,4,39,[]),(21,4,34,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x40000000000000004000000000000001000000000000001000000000000024000000000000200000000000009000000000000900000000000240000000000040000000000d0000000000c00000000034000000003600000000d80000000380000003e0000003a0000007800000f800003600002e0000f800078001e000e00000000000000 [
checkedPack [
(7,1,58,[]),(7,2,21842,[3,31,3,11,503,463,3,103,3,59,239,19,3,11,3]),(7,3,5799,[3,271,3,31,19,167,3,379,3,11,83,23,3]),(8,1,211,[0,0,0,0,0,0,0,0]),(8,2,2856,[17,11,107,67,0,317,43,41,17,0,29,11]),(8,3,429,[11,0,0,17,29,0,47,0,0]),
(8,4,34,[]),(9,1,669,[5,17,0,0,5,0,61,0,5,0]),(9,2,916,[5,0,0,0,227,47,0,0,5,41]),(9,3,216,[0,0,0,0,0,0,0,0]),(9,4,2551,[41,17,5,13,0,19,5,97,0,17,5,0]),(10,1,3217,[31,13,331,3,41,3,271,439,29,3,31,3]),
(10,2,60,[]),(10,3,11311,[241,3,11,117223,41,3,13,3,211,337,29,3,11,3]),(10,4,16834,[11,3,13,211,31,3,173,3,41,31,11,3,863,3,13]),(10,5,39,[]),(11,1,94,[]),(11,2,126,[]),
(11,3,117,[]),(11,5,171,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(12,1,100,[]),(12,2,1281,[137,13,0,0,61,0,113,0,43,0,0]),(12,4,3109,[197,0,0,0,13,67,157,0,43,0,53,0]),(12,5,514,[0,0,137,67,13,0,79,43,0,0]),(13,1,30,[]),(13,2,171,[0,0,0,0,0,0,0,0]),
(13,3,63,[]),(13,4,90,[]),(13,5,207,[0,0,0,0,0,0,0,0]),(14,1,31,[]),(14,2,36,[]),(14,3,120,[]),
(14,4,34,[]),(15,1,106,[]),(15,3,18,[]),(15,4,2959,[37,23,17,29,0,61,0,601,0,0,17,0]),(15,5,94,[]),(16,1,30,[]),
(16,2,44,[]),(16,3,37,[])] (by decide +kernel),
checkedPack [
(16,4,84,[]),(16,5,57,[]),(17,1,31,[]),(17,2,39,[]),(17,3,60,[]),(18,1,86,[]),
(18,2,46,[]),(18,4,594,[0,0,11,17,0,29,37,0,0,0]),(18,5,1279,[41,0,11,47,0,0,0,0,491,0,0]),(19,1,232,[0,0,0,0,0,0,0,0]),(19,2,59,[]),(19,4,46,[]),
(19,5,29,[]),(20,2,36,[]),(20,4,34,[]),(20,5,49,[]),(21,4,53,[]),(21,5,97,[]),
(22,2,44,[]),(22,4,49,[])] (by decide +kernel),
checkedPack [
(22,5,29,[]),(23,2,39,[]),(24,2,46,[]),(24,5,34,[]),(25,2,59,[]),(25,5,80,[]),
(26,2,36,[]),(26,5,36,[]),(27,5,34,[]),(28,2,44,[]),(28,5,29,[]),(29,2,39,[]),
(30,2,46,[]),(31,2,59,[]),(32,2,36,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (1) 0x8000000000000002000000000000000000000000000008000000000000000000000000000000000000000000000000000080000000000290000000000a4000000000200000000025000000000d0000000064000000074000000290000003900000010000009400000d00001c0000f400074001d000d00000000000000 [
checkedPack [
(7,0,691,[11,41,0,5,0,17,0,5,0,0]),(7,2,289220,[2411,5,107,23,401,227,11,29,113,5,491,41,53,5,17,1061,11,5,233]),(7,3,24399,[23,5,47,251,11,137,1367,83,41,5,317,23,179,5,11]),(8,0,1959,[0,3,37,3,0,491,0,3,0,3,41]),(8,2,1098,[3,53,3,23,0,0,3,0,3,37,0]),(8,3,1697,[3,0,79,0,3,139,3,37,23,113,3]),
(8,4,34,[]),(9,0,822,[0,17,5,0,73,0,5,19,109,17]),(9,2,118,[]),(9,3,39,[]),(9,4,15,[]),(10,0,3005,[31,83,0,197,0,31,11,0,0,211,31,61]),
(10,2,2091,[0,11,263,0,0,37,0,173,0,107,191,0]),(10,3,42,[]),(10,4,18,[]),(10,5,19,[]),(11,2,57,[]),(11,3,60,[]),
(11,4,69,[]),(12,0,30,[])] (by decide +kernel),
checkedPack [
(12,2,94,[]),(12,3,44,[]),(13,0,123,[]),(13,2,961,[17,421,0,0,0,43,29,467,17,0]),(13,5,392,[0,257,17,97,71,67,0,0,0]),(14,2,81,[]),
(15,0,39,[]),(15,3,96,[]),(15,4,18,[]),(15,5,52,[]),(16,0,42,[]),(16,3,75,[]),
(16,5,29,[]),(17,0,30,[]),(17,2,75,[]),(17,3,63,[]),(17,4,18,[]),(18,0,36,[]),
(18,3,42,[]),(18,4,24,[])] (by decide +kernel),
checkedPack [
(19,0,45,[]),(19,2,111,[]),(19,3,49,[]),(20,0,30,[]),(20,2,24,[]),(20,5,29,[]),
(21,3,45,[]),(22,0,46,[]),(22,3,53,[]),(22,5,29,[]),(23,0,36,[]),(23,3,39,[]),
(23,5,31,[]),(24,3,39,[]),(28,3,44,[]),(30,3,39,[]),(31,3,59,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (2) 0x400000000000000010000000000000001000000000000000400000000000000400000000000000000000000000010000000000000400000000000040000000000010000000000010000000000000000000000400000000032000000003200000000cc0000000cc0000002300000013000000dc00000d80000370000370000dc0006c001f000e00000000000000 [
checkedPack [
(7,1,29,[]),(7,2,53,[]),(7,3,75,[]),(8,0,358,[149,3,23,0,5,3,0,3,0]),(8,1,1882,[23,3,5,3,149,7129,5,3,367,3,5]),(8,2,42,[]),
(8,3,793,[5,3,37,3,5,419,107,3,5,3]),(8,4,169,[0,0,0,0,0,0,0,0]),(9,0,504,[0,11,149,83,0,0,43,0,23]),(9,1,406,[211,0,0,103,0,13,43,0,0]),(9,3,57,[]),(9,4,34,[]),
(10,0,24,[])] (by decide +kernel),
checkedPack [
(10,1,48119,[29,0,0,199,0,211,557,0,0,137,0,0,43,0,181,0])] (by decide +kernel),
checkedPack [
(10,2,9666,[367,0,19,0,0,0,947,31,59,0,37,461,31,617]),(10,4,29,[]),(10,5,100,[]),(11,0,52,[]),(11,1,135,[0,0,0,0,0,0,0,0]),(11,2,650,[29,5,3,23,3,5,79,113,3,0]),
(11,4,75,[]),(11,5,44,[]),(12,0,42,[]),(12,1,34,[]),(12,2,15,[]),(12,4,100,[]),
(12,5,18,[]),(13,1,29,[]),(13,2,59,[]),(13,4,471,[5,0,19,31,5,167,59,0,0]),(13,5,53,[]),(14,0,189,[0,0,0,0,0,0,0,0]),
(14,1,81,[]),(14,2,29,[])] (by decide +kernel),
checkedPack [
(14,4,61,[]),(14,5,125,[]),(15,0,72,[]),(15,1,31,[]),(15,4,34,[]),(16,0,30,[]),
(16,1,29,[]),(16,5,131,[0,0,0,0,0,0,0,0]),(17,0,96,[]),(17,1,45,[]),(17,4,30,[]),(17,5,80,[]),
(18,0,75,[]),(18,1,31,[]),(18,4,31,[]),(18,5,18,[]),(19,1,161,[0,0,0,0,0,0,0,0]),(19,4,44,[]),
(19,5,105,[]),(20,1,52,[])] (by decide +kernel),
checkedPack [
(20,4,52,[]),(20,5,29,[]),(21,4,34,[]),(23,4,30,[]),(24,4,31,[]),(25,4,44,[]),
(26,4,57,[]),(27,4,34,[]),(29,4,30,[]),(30,4,31,[]),(31,4,44,[]),(32,4,57,[]),
(33,4,34,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (3) 0x400000000000000004000000000000000100000000000000010000000000000000000000000000004000000000000010000000000000100000000000004000000000000400000000000000000000000100000000000400000000008800000000320000000033000000008c0000000440000003300000026000002dc00000dc0000370000110000fc0007c001f000f00000000000000 [
checkedPack [
(7,0,44418,[3,17,3,29,97,31,3,1307,3,17,31,191,3,43,3,31]),(7,1,120,[]),(7,2,42,[]),(7,3,19599,[3,29,17,101,3,673,3,43,28657,31,3,313,3,191,31]),(8,0,126,[]),(8,1,1639,[5,13,11,0,5,19,31,227,5,0,43]),
(8,2,15,[]),(8,3,948,[5,0,0,0,0,19,11,0,5,73]),(8,4,58,[]),(9,0,63,[]),(9,1,5581,[0,13,61,71,0,37,19,1049,43,113,0,0,0])] (by decide +kernel),
checkedPack [
(9,2,21453,[0,157,13,17,0,0,0,23,19,0,41,17,47,1531,13]),(9,3,66,[]),(9,4,11636,[61,71,397,0,67,17,13,0,43,157,19,109,613,17]),(10,0,30,[]),(10,1,369,[3,17,3307,47,3,0,3,0,0]),(10,2,159,[0,0,0,0,0,0,0,0]),
(10,3,238,[0,0,0,0,0,0,0,0]),(10,4,266,[0,0,0,0,0,0,0,0,0]),(10,5,620,[3,19,3,103,607,37,3,17,3,0]),(11,0,39,[]),(11,4,31,[]),(12,0,24,[])] (by decide +kernel),
checkedPack [
(12,1,89,[]),(12,2,63,[]),(12,4,3509,[11,0,191,659,257,29,89,59,41,521,11,0]),(12,5,3855,[0,17,0,53,173,0,659,41,137,17,227,11]),(13,0,165,[0,0,0,0,0,0,0,0]),(13,1,49,[]),
(13,2,29,[]),(13,4,31,[]),(13,5,29,[]),(14,0,42,[]),(14,1,34,[]),(14,2,15,[]),
(14,4,34,[]),(14,5,18,[]),(14,7,46,[]),(15,1,29,[]),(15,2,1702,[163,23,311,0,17,67,0,0,61,19,0]),(15,5,30,[]),
(16,0,85,[]),(16,1,58,[])] (by decide +kernel),
checkedPack [
(16,4,30,[]),(16,5,29,[]),(17,0,57,[]),(17,4,31,[]),(18,0,30,[]),(18,1,965,[0,5,73,281,107,37,0,0,443,0]),
(18,5,31,[]),(19,0,39,[]),(19,1,96,[]),(19,4,30,[]),(19,5,29,[]),(20,1,34,[]),
(20,4,31,[]),(20,5,18,[]),(21,1,29,[]),(21,5,31,[]),(22,4,30,[]),(23,4,31,[]),
(25,4,30,[]),(26,4,31,[])] (by decide +kernel),
checkedPack [
(27,4,114,[]),(28,4,46,[]),(29,4,34,[]),(31,4,30,[]),(32,4,31,[]),(33,4,44,[]),
(34,4,52,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel)))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled7_1 : ImpossibleSlice 7 1 :=
  solveGrid facts7_1 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts7_2 : List (SolvedCross 7 2) := [
groupProof (-3) 0x8000000000000c8000000000032000000000032000000000048000000000980000000036000000003600000000d80000000c80000001e0000002e000000f8000007800003600003a0000f800078001f000f00000000000000 [
checkedPack [
(7,0,0,[1,1]),(7,1,30,[]),(7,2,50,[]),(7,3,40673,[3,1097,3,17,29,107,3,109,3,31,313,17,3,457,3,199]),(8,0,0,[1,1]),(8,1,201,[0,0,0,0,0,0,0,0]),
(8,2,1883,[151,13,5,199,41,29,11,19,113,23,5]),(8,3,200,[0,0,0,0,0,0,0,0]),(8,4,60,[]),(9,1,693,[13,0,0,23,239,19,0,17,137,0]),(9,2,20102,[397,421,17,0,1549,23,1069,13,71,167,17,37,137,19,449]),(9,3,20,[]),
(9,4,611,[23,17,37,229,19,0,47,0,0,0]),(10,1,122,[]),(10,2,734,[131,3,53,3,37,17,29,3,89,0]),(10,3,795,[0,3,83,3,17,127,0,3,173,3]),(10,4,962,[3,0,0,0,3,0,3,53,491,19]),(10,5,85,[]),
(11,1,36,[]),(11,3,332,[43,0,0,5,0,103,0,0,0])] (by decide +kernel),
checkedPack [
(11,4,48,[]),(11,5,527,[59,61,0,5,251,47,73,5,0,0]),(12,1,12058,[41,17,0,1283,263,1259,11,0,0,17,839,0,0,59]),(12,2,30,[]),(12,4,227,[0,0,0,0,0,0,0,0]),(12,5,62,[]),
(13,1,95,[]),(13,2,202,[0,0,0,0,0,0,0,0]),(13,3,95,[]),(13,4,326,[0,0,0,0,0,0,0,0,0]),(14,1,30,[]),(14,2,67,[]),
(14,3,41,[]),(14,4,120,[]),(14,5,23,[]),(15,1,61,[]),(15,2,98,[]),(15,3,17,[]),
(15,5,46,[]),(16,1,39,[])] (by decide +kernel),
checkedPack [
(16,2,67,[]),(16,3,36,[]),(16,4,83,[]),(17,1,39,[]),(17,4,39,[]),(17,5,23,[]),
(18,1,123,[]),(18,2,46,[]),(18,4,226,[0,0,0,0,0,0,0,0]),(18,5,235,[0,0,0,0,0,0,0,0]),(19,1,42,[]),(19,2,47,[]),
(19,4,45,[]),(19,5,233,[0,0,0,0,0,0,0,0]),(20,1,36,[]),(20,2,73,[]),(20,4,42,[]),(20,5,98,[]),
(21,1,46,[]),(21,2,30,[])] (by decide +kernel),
checkedPack [
(21,5,611,[13,5,0,0,127,0,0,0,0,0]),(22,1,45,[]),(22,4,48,[]),(23,1,39,[]),(23,4,45,[]),(23,5,23,[]),
(24,1,46,[]),(24,4,56,[]),(24,5,150,[0,0,0,0,0,0,0,0]),(25,1,131,[0,0,0,0,0,0,0,0]),(25,4,47,[]),(25,5,56,[]),
(26,5,41,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (-2) 0x80000000020000000000000000080000000800000060000006000000800001a00006800068001a000a00000000000000 [
checkedPack [
(7,1,152845,[13,1033,239,277,31,1613,659,11,17,31,433,19,13,79,31,1019,17,11]),(7,3,100949,[31,17,11,211,13,31,37,439,53,17,31,19,11,239,73,31,13]),(8,1,182,[0,0,0,0,0,0,0,0]),(8,3,1005,[43,3,5,3,137,23,5,3,149,3]),(8,4,14,[]),(9,1,161,[0,0,0,0,0,0,0,0]),
(9,3,528,[13,179,43,0,103,0,37,11,0,0]),(9,4,14,[]),(10,1,176,[0,0,0,0,0,0,0,0]),(10,3,713,[239,31,157,0,0,0,31,19,59,0]),(10,4,6804,[181,31,0,229,0,29,31,19,139,0,37,31,401]),(11,1,50,[]),
(11,3,71,[]),(11,4,17,[]),(12,3,36,[]),(13,3,62,[]),(13,4,60,[]),(14,3,65,[]),
(14,4,247,[0,0,0,0,0,0,0,0]),(15,3,30,[])] (by decide +kernel),
checkedPack [
(16,3,407,[0,0,0,0,0,0,0,0,0]),(18,3,39,[]),(19,3,288,[0,0,0,0,0,0,0,0,0])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x4000000000001800000000000900000000004400000000060000000001b000000001b000000006400000002c000000030000001f00000078000006c00001d00001c00007c0007c001d000b00000000000000 [
checkedPack [
(7,0,691,[11,41,0,5,0,17,0,5,0,0]),(7,1,493334,[5,11,587,167,5,47,23,2423,5,59,1637,11,5,1091,383,251,41,23,263]),(7,3,252747,[5,17,53,761,5,233,677,107,5,17,11,41,5,47,2777,29,383,17]),(8,0,1959,[0,3,37,3,0,491,0,3,0,3,41]),(8,2,395,[3,19,3,101,773,0,3,47,0]),(8,3,5207,[41,0,3,23,3,19,10477,257,3,281,3,47,0]),
(8,4,790,[3,67,3,0,19,23,3,79,3,0]),(9,0,822,[0,17,5,0,73,0,5,19,109,17]),(9,1,47,[]),(9,2,20,[]),(9,3,866,[67,17,137,5,19,59,0,5,0,17]),(9,4,62,[]),
(10,0,3005,[31,83,0,197,0,31,11,0,0,211,31,61]),(10,1,262,[0,0,0,0,0,0,0,0,0]),(10,2,17,[]),(10,3,1507,[37,31,0,0,107,313,31,317,11,257,101]),(10,4,625,[29,37,31,11,181,0,191,31,101,0]),(11,2,387,[37,3,0,3,31,2003,79,0,0]),
(11,3,207,[0,0,0,0,0,0,0,0]),(11,4,50,[])] (by decide +kernel),
checkedPack [
(12,0,30,[]),(12,2,71,[]),(12,3,39,[]),(12,4,41,[]),(13,0,123,[]),(13,1,335,[0,0,0,0,0,0,0,0,0]),
(13,3,365,[17,311,0,61,0,0,0,0,0]),(13,4,175,[0,0,0,0,0,0,0,0]),(14,1,166,[0,0,0,0,0,0,0,0]),(14,2,36,[]),(14,3,39,[]),(14,4,122,[]),
(15,0,39,[]),(15,1,53,[]),(15,2,26,[]),(15,3,39,[]),(15,4,50,[]),(16,0,42,[]),
(16,1,45,[]),(17,0,30,[])] (by decide +kernel),
checkedPack [
(17,1,46,[]),(17,3,42,[]),(18,0,36,[]),(18,3,42,[]),(18,4,23,[]),(19,0,45,[]),
(19,1,45,[]),(19,3,42,[]),(19,4,41,[]),(20,0,30,[]),(20,1,46,[]),(20,3,39,[]),
(20,4,41,[]),(21,3,45,[]),(21,4,41,[]),(22,0,46,[]),(22,4,48,[]),(23,0,36,[]),
(23,3,42,[]),(24,3,47,[])] (by decide +kernel),
checkedPack [
(24,4,23,[]),(25,4,46,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x10000000000000400000000000040000000000010000000000006000000000058000000000580000000016000000001200000000580000000180000001e0000001e00000078000006800001600000e00007000078001e000a00000000000000 [
checkedPack [
(7,1,21842,[3,31,3,11,503,463,3,103,3,59,239,19,3,11,3]),(7,3,80,[]),(8,1,9873,[37,53,271,11,17,257,0,0,97,31,103,0,17,11]),(8,2,1337,[67,17,89,109,0,41,29,11,0,17,0]),(8,3,6992,[701,31,29,659,17,67,31,0,11,379,199,31,17]),(8,4,30,[]),
(9,1,47,[]),(9,2,902,[5,13,31,19,0,17,61,31,5,0]),(9,3,20,[]),(9,4,65,[]),(10,2,50,[]),(10,3,192,[0,0,0,0,0,0,0,0]),
(10,4,1926,[31,3,11,3,13,31,227,3,23,3,29]),(11,1,24,[]),(11,2,26,[]),(11,3,53,[]),(12,1,56,[]),(12,2,917,[0,53,0,0,0,83,0,13,0,29]),
(12,4,430,[79,227,67,0,47,0,0,0,0]),(13,1,1802,[12149,137,3,193,3,37,17,11,3,197,3])] (by decide +kernel),
checkedPack [
(13,3,95,[]),(13,4,26,[]),(14,1,105,[]),(14,2,74,[]),(14,3,50,[]),(14,4,207,[0,0,0,0,0,0,0,0]),
(15,1,196,[0,0,0,0,0,0,0,0]),(15,2,24,[]),(15,3,17,[]),(15,4,83,[]),(16,1,123,[]),(16,2,152,[0,0,0,0,0,0,0,0]),
(16,3,39,[]),(16,4,60,[]),(17,1,42,[]),(17,2,26,[]),(18,1,93,[]),(18,2,282,[0,0,0,0,0,0,0,0,0]),
(18,4,758,[29,31,0,223,0,41,11,17,0,0]),(19,1,108,[])] (by decide +kernel),
checkedPack [
(19,4,26,[]),(20,1,42,[]),(20,2,41,[]),(20,4,102,[]),(21,1,46,[]),(21,2,24,[]),
(21,4,791,[47,11,0,5,0,0,17,5,0,0]),(22,1,47,[]),(22,2,50,[]),(22,4,120,[]),(23,1,42,[]),(23,2,26,[]),
(24,4,46,[]),(25,4,26,[]),(26,4,45,[]),(27,4,46,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x800000000000000080000000000000020000000000000020000000000000080000000000000000000000000020000000000002000000000000800000000000800000000002000000000004000000000900000000090000000024000000064000000190000001100000044000006400000900001b00006c0006c001b000b00000000000000 [
checkedPack [
(7,0,268175,[5,191,1427,971,5,353,29,821,5,59,23,107,17,809,11,173,5,1289,359]),(7,1,289220,[2411,5,107,23,401,227,11,29,113,5,491,41,53,5,17,1061,11,5,233]),(7,3,113,[]),(8,0,603,[41,3,37,3,0,19,47,3,0,0]),(8,1,925,[3,37,3,41,109,23,3,19,3,0]),(8,3,156,[0,0,0,0,0,0,0,0]),
(8,4,790,[3,67,3,0,19,23,3,79,3,0]),(9,0,53,[]),(9,1,14,[]),(9,3,141,[0,0,0,0,0,0,0,0]),(9,4,17,[]),(10,0,1342,[31,11,313,41,0,31,157,0,127,109,31]),
(10,1,55,[]),(10,3,465,[0,0,11,0,61,41,0,157,0]),(10,4,230,[0,0,0,0,0,0,0,0]),(11,0,50,[]),(11,1,41,[]),(11,3,47,[]),
(11,4,22,[]),(12,0,30,[])] (by decide +kernel),
checkedPack [
(12,3,147,[0,0,0,0,0,0,0,0]),(13,0,332,[0,0,0,0,0,0,0,0,0]),(13,3,46,[]),(13,4,48,[]),(14,0,83,[]),(14,4,22,[]),
(15,0,39,[]),(15,4,17,[]),(16,0,156,[0,0,0,0,0,0,0,0]),(16,3,47,[]),(16,4,46,[]),(17,0,138,[0,0,0,0,0,0,0,0]),
(17,3,45,[]),(17,4,55,[]),(18,0,42,[]),(18,3,46,[]),(19,0,71,[]),(19,3,47,[]),
(20,0,50,[]),(20,3,36,[])] (by decide +kernel),
checkedPack [
(21,0,39,[]),(22,3,53,[]),(23,3,56,[]),(24,3,55,[]),(25,3,53,[]),(26,3,42,[]),
(28,3,56,[]),(29,3,45,[]),(30,3,45,[]),(31,3,46,[]),(32,3,47,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x800000000000000080000000000000000000000000000020000000000000000000000000000000000000000000000000000002000000000000800000000000800000000002000000000024000000000900000000090000000024000000064000000180000000900000064000002400000900000b00006800044001b000b00000000000000 [
checkedPack [
(7,0,1486545,[31,10159,11,17,311,31,13,12211,53,2399,31,17,11,571,71,31,19,239,13,17,31]),(7,1,53,[]),(7,3,7219446,[31,233,419,191,27653,31,71,2833,853,13,31,11,1193,37,17,31,3517,1493,857,53,31,11,17]),(8,0,42,[]),(8,1,9475,[3,5,3,127,439,5,3,41,3,5,127,211,3,5]),(8,3,8610,[5,3,149,107,5,3,281,3,5,31193,41,3,89,3]),
(8,4,14,[]),(9,0,900,[0,23,0,13,43,0,173,0,269,47]),(9,4,17,[]),(10,1,5208,[0,89,0,31,0,157,239,0,31,0,0,19,89]),(10,3,2376,[523,56983,59,113,37,56263,1009,53959,337,101,6491,7879]),(10,4,12245,[31,0,0,73,0,31,157,19,0,59,31,0,73,0]),
(11,0,30,[]),(11,1,211,[0,0,0,0,0,0,0,0]),(11,3,36,[]),(12,0,24,[]),(12,3,42,[])] (by decide +kernel),
checkedPack [
(13,0,285,[0,0,0,0,0,0,0,0,0]),(13,3,105,[]),(14,0,26,[]),(14,3,56,[]),(14,4,17,[]),(15,0,39,[]),
(15,3,36,[]),(16,3,1755,[5,11,47,113,5,59,71,587,5,173,0]),(16,4,17,[]),(17,0,48,[]),(17,3,42,[]),(17,4,55,[]),
(18,0,24,[]),(18,3,36,[]),(19,0,50,[]),(19,3,110,[]),(20,0,26,[]),(20,3,45,[]),
(21,0,39,[]),(21,3,42,[])] (by decide +kernel),
checkedPack [
(22,3,46,[]),(23,3,47,[]),(24,3,42,[]),(25,3,46,[]),(29,3,47,[]),(31,3,55,[]),
(32,3,36,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x1000000000000010000000000000400000000000040000000000016000000000006000000000058000000000580000000016000000001200000000580000000380000001e0000001e00000078000006800001600000e0000f000078001e000a00000000000000 [
checkedPack [
(7,1,42,[]),(7,3,160980,[17,947,1871,3,313,3,193,0,17,3,2351,3,97,283,227,3,17,3]),(8,1,48,[]),(8,2,335,[0,5,23,0,43,5,41,0,0]),(8,3,1073,[0,5,31,13,11,5,0,31,193,211,0]),(8,4,60,[]),
(9,1,106,[]),(9,2,5752,[23,239,0,617,0,137,0,0,37,13,0,19,0]),(9,3,20,[])] (by decide +kernel),
checkedPack [
(9,4,182180,[17,139,13,503,0,19,1217,37,47,23,61,2777,307,163,13,41,17,1933]),(10,2,347,[17,3,19,3,29,2851,0,0,0]),(10,3,215,[0,0,0,0,0,0,0,0]),(10,4,89,[]),(10,5,85,[]),(11,1,24,[]),
(11,2,107,[]),(11,3,575,[5,0,0,173,5,0,29,19,5,0]),(12,1,1594,[11,83,0,101,41,0,179,0,353,0,11]),(12,2,9953,[929,17,0,11,23,239,0,0,263,17,47,557,149,11])] (by decide +kernel),
checkedPack [
(12,4,13934,[23,1031,29,797,641,887,1091,11,503,0,227,23,0,0]),(13,1,332,[0,0,0,0,0,0,0,0,0]),(13,3,132,[0,0,0,0,0,0,0,0]),(13,4,26,[]),(14,1,231,[0,0,0,0,0,0,0,0]),(14,2,47,[]),
(14,3,56,[]),(14,4,93,[]),(15,1,254,[0,0,0,0,0,0,0,0]),(15,2,24,[]),(15,3,17,[]),(15,4,46,[]),
(16,1,86,[]),(16,2,50,[]),(16,3,101,[]),(16,4,80,[]),(17,1,102,[]),(17,2,26,[]),
(17,3,74,[]),(18,1,105,[])] (by decide +kernel),
checkedPack [
(18,2,74,[]),(18,4,176,[0,0,0,0,0,0,0,0]),(19,1,158,[0,0,0,0,0,0,0,0]),(19,4,26,[]),(20,1,57,[]),(20,2,41,[]),
(20,4,45,[]),(21,1,56,[]),(21,2,24,[]),(21,4,46,[]),(22,1,57,[]),(22,2,55,[]),
(22,4,189,[0,0,0,0,0,0,0,0]),(23,1,90,[]),(23,2,26,[]),(24,1,56,[]),(24,2,57,[]),(24,4,50,[]),
(25,4,26,[]),(26,4,45,[])] (by decide +kernel),
checkedPack [
(27,4,46,[]),(28,4,65,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled7_2 : ImpossibleSlice 7 2 :=
  solveGrid facts7_2 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts7_3 : List (SolvedCross 7 3) := [
groupProof (-3) 0x8000002000002000018000180006000600000000000000 [
checkedPack [
(7,1,12579,[3,17,3,31,181,149,3,311,3,17,101,83,3,31]),(7,2,40673,[3,1097,3,17,29,107,3,109,3,31,313,17,3,457,3,199]),(8,1,82,[]),(8,2,42,[]),(9,1,69,[]),(9,2,30008,[0,41,47,0,0,13,617,139,541,17,307,571,0,239,19]),
(10,1,438,[3,0,3,0,3823,0,3,29,0]),(10,2,54,[]),(11,1,28,[])] (by decide +kernel),
checkedPack [
(12,1,14741,[101,137,0,197,11,0,0,0,0,107,59,0,29,953]),(13,1,223,[0,0,0,0,0,0,0,0])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x400000000000010000000000001000000000000400000000000000000000001000000000010000000000400000000040000000014000000004000000050000000500000014000001800000700000300001c0001c0003000600000000000000 [
checkedPack [
(7,1,61,[]),(7,2,100949,[31,17,11,211,13,31,37,439,53,17,31,19,11,239,73,31,13]),(8,0,358,[149,3,23,0,5,3,0,3,0]),(8,1,5272,[5,3,109,3,5,23,79,3,5,3,131,12421,89]),(9,0,504,[0,11,149,83,0,0,43,0,23]),(9,1,25,[]),
(9,2,852,[0,0,0,0,229,11,23,73,0,0]),(10,0,24,[]),(10,1,510,[103,29,37,31,193,59,0,43,0]),(10,2,113,[]),(11,0,52,[]),(11,1,30,[]),
(12,0,42,[]),(12,1,25,[]),(12,2,111,[]),(13,1,119,[]),(13,2,1551,[97,5,0,239,71,5,59,23,0,5,0]),(14,0,189,[0,0,0,0,0,0,0,0]),
(14,2,48,[]),(15,0,72,[])] (by decide +kernel),
checkedPack [
(15,2,33,[]),(16,0,30,[]),(16,2,61,[]),(17,0,96,[]),(18,0,75,[]),(18,2,33,[]),
(19,2,88,[]),(20,2,54,[]),(21,2,39,[]),(22,2,44,[]),(24,2,33,[]),(25,2,88,[]),
(26,2,44,[]),(27,2,48,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x400000000010000000001000000000c00000000c00000001000000030000001c000001c0000030000070000140001c0007000700000000000000 [
checkedPack [
(7,0,268175,[5,191,1427,971,5,353,29,821,5,59,23,107,17,809,11,173,5,1289,359]),(7,1,24,[]),(7,2,252747,[5,17,53,761,5,233,677,107,5,17,11,41,5,47,2777,29,383,17]),(8,0,603,[41,3,37,3,0,19,47,3,0,0]),(8,1,487,[0,3,67,977,0,3,23,3,0]),(8,2,8533,[0,3,131,53,0,3,239,3,137,0,23,3,109,3]),
(9,0,53,[]),(9,1,48,[]),(9,2,85,[]),(10,0,1342,[31,11,313,41,0,31,157,0,127,109,31]),(10,2,26,[]),(11,0,50,[]),
(11,1,105,[]),(11,2,52,[]),(12,0,30,[]),(12,1,51,[]),(13,0,332,[0,0,0,0,0,0,0,0,0]),(13,1,54,[]),
(13,2,723,[17,0,479,43,71,0,29,0,17,0]),(14,0,83,[])] (by decide +kernel),
checkedPack [
(14,1,40,[]),(14,2,115,[]),(15,0,39,[]),(15,1,54,[]),(16,0,156,[0,0,0,0,0,0,0,0]),(17,0,138,[0,0,0,0,0,0,0,0]),
(17,1,25,[]),(18,0,42,[]),(18,1,57,[]),(19,0,71,[]),(20,0,50,[]),(21,0,39,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x10000000000004000000000000000000000010000000000100000000004000000000400000000100000000000000000400000004000000100000010000004000004000018000180004000600000000000000 [
checkedPack [
(7,1,5799,[3,271,3,31,19,167,3,379,3,11,83,23,3]),(7,2,80,[]),(8,2,30,[]),(9,1,468,[5,61,13,0,5,19,0,0,0]),(9,2,465,[5,41,0,0,5,17,47,0,0]),(10,1,135,[0,0,0,0,0,0,0,0]),
(10,2,4397,[127,29,3,23,3,11,31,127,3,13,3,31,83]),(11,2,42,[]),(12,2,265,[0,0,0,0,0,0,0,0,0]),(13,2,44,[]),(14,2,690,[5,173,13,167,5,0,0,29,5,0]),(15,2,123,[]),
(16,2,42,[]),(18,2,44,[]),(19,2,26,[]),(20,2,27,[]),(21,2,28,[]),(22,2,44,[]),
(24,2,50,[]),(25,2,26,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x10000000000004000000000004000000000010000000000000000000004000000000400000000100000000100000000400000000000000100000010000004000004000018000180006000600000000000000 [
checkedPack [
(7,1,24399,[23,5,47,251,11,137,1367,83,41,5,317,23,179,5,11]),(7,2,113,[]),(8,1,198,[0,0,0,0,0,0,0,0]),(8,2,26,[]),(9,1,25,[]),(9,2,123,[]),
(10,1,26,[]),(10,2,75,[]),(11,2,26,[]),(12,2,27,[]),(13,2,28,[]),(14,2,327,[0,0,0,0,0,0,0,0,0]),
(16,2,44,[]),(17,2,26,[]),(18,2,27,[]),(19,2,28,[]),(20,2,44,[]),(22,2,50,[]),
(23,2,26,[]),(24,2,27,[])] (by decide +kernel),
checkedPack [
(25,2,28,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x400000000010000000001000000000c00000000c00000002000000030000001c00000140000070000070000180000c0007000700000000000000 [
checkedPack [
(7,0,1486545,[31,10159,11,17,311,31,13,12211,53,2399,31,17,11,571,71,31,19,239,13,17,31]),(7,1,75,[]),(7,2,7219446,[31,233,419,191,27653,31,71,2833,853,13,31,11,1193,37,17,31,3517,1493,857,53,31,11,17]),(8,0,42,[]),(8,1,51,[]),(8,2,25,[]),
(9,0,900,[0,23,0,13,43,0,173,0,269,47]),(9,1,42,[]),(10,1,24,[]),(10,2,1967,[229,397,31,307,43,101,113,31,0,0,19]),(11,0,30,[]),(11,1,25,[]),
(11,2,28,[]),(12,0,24,[]),(12,1,48,[]),(12,2,22,[]),(13,0,285,[0,0,0,0,0,0,0,0,0]),(13,2,234,[0,0,0,0,0,0,0,0]),
(14,0,26,[]),(14,1,57,[])] (by decide +kernel),
checkedPack [
(14,2,24,[]),(15,0,39,[]),(15,1,72,[]),(16,1,75,[]),(17,0,48,[]),(17,1,40,[]),
(18,0,24,[]),(18,1,48,[]),(19,0,50,[]),(20,0,26,[]),(21,0,39,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x400000000000010000000000000000000000000400000000000400000000001000000000010000000000400000000050000000014000000014000000050000000400000014000001c00000700000700000c0001c0005000700000000000000 [
checkedPack [
(7,0,44418,[3,17,3,29,97,31,3,1307,3,17,31,191,3,43,3,31]),(7,1,19599,[3,29,17,101,3,673,3,43,28657,31,3,313,3,191,31]),(7,2,160980,[17,947,1871,3,313,3,193,0,17,3,2351,3,97,283,227,3,17,3]),(8,0,126,[]),(8,2,1496,[31,5,11,29,0,5,0,23,13,5,31]),(9,0,63,[]),
(9,1,51149,[113,13,23,181,17,61,139,71,41,397,47,19,17,13,1051,421]),(9,2,33,[]),(10,0,30,[]),(10,1,375,[3,83,17,0,3,29,3,0,0]),(11,0,39,[]),(11,1,76,[]),
(11,2,39,[]),(12,0,24,[]),(12,1,3941,[0,167,0,41,89,47,11,0,0,0,23,29]),(12,2,13672,[137,101,929,0,53,17,11,0,503,173,1217,113,557,17]),(13,0,165,[0,0,0,0,0,0,0,0]),(13,1,30,[])] (by decide +kernel),
checkedPack [
(13,2,95,[]),(14,0,42,[]),(14,2,33,[]),(15,2,107,[]),(16,0,85,[]),(16,2,44,[]),
(17,0,57,[]),(17,2,33,[]),(18,0,30,[]),(18,2,44,[]),(19,0,39,[]),(19,2,44,[]),
(20,2,39,[]),(21,2,171,[0,0,0,0,0,0,0,0]),(22,2,44,[]),(23,2,39,[]),(24,2,48,[]),(26,2,48,[]),
(27,2,51,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled7_3 : ImpossibleSlice 7 3 :=
  solveGrid facts7_3 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts8_0 : List (SolvedCross 8 0) := [
groupProof (-4) 0x20000000800000000000020000020000080000000002000000000000000000 [
checkedPack [
(8,1,0,[1,1]),(10,5,15,[]),(11,5,20,[]),(12,5,14,[]),(14,5,22,[]),(15,5,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x400000040000000000010000040000400010000000000000000000 [
checkedPack [
(8,4,489,[3,0,0,23,3,113,3,0,53]),(9,4,359,[13,5,31,19,0,5,0,0,0]),(10,4,39,[]),(11,4,30,[]),(13,4,54,[]),(14,4,13,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x40000400018000000000000000000 [
checkedPack [
(8,3,168,[0,0,0,0,0,0,0,0]),(8,4,19,[]),(9,4,42,[]),(10,4,11,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x20000000080000000800000020000002000000000000000002000020000c000000000000000000 [
checkedPack [
(8,2,695,[5,41,181,31,5,19,0,0,5,0]),(8,3,27,[]),(9,3,69,[]),(10,3,29,[]),(13,3,29,[]),(14,3,47,[]),
(15,3,74,[]),(16,3,47,[]),(17,3,21,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x100000000400000004000000100000010000000000000000010000100006000000000000000000 [
checkedPack [
(8,1,695,[5,41,181,31,5,19,0,0,5,0]),(8,2,27,[]),(9,2,69,[]),(10,2,29,[]),(13,2,29,[]),(14,2,47,[]),
(15,2,74,[]),(16,2,47,[]),(17,2,21,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x10000100016000000000000000000 [
checkedPack [
(8,1,168,[0,0,0,0,0,0,0,0]),(8,2,19,[]),(8,4,19,[]),(9,2,42,[]),(10,2,11,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x8000000800000000000200000800058001e000000000000000000 [
checkedPack [
(8,1,489,[3,0,0,23,3,113,3,0,53]),(8,2,77,[]),(8,3,77,[]),(8,4,489,[3,0,0,23,3,113,3,0,53]),(9,1,359,[13,5,31,19,0,5,0,0,0]),(9,2,244,[0,0,0,0,0,0,0,0]),
(9,4,244,[0,0,0,0,0,0,0,0]),(10,1,39,[]),(11,1,30,[]),(13,1,54,[]),(14,1,13,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x20000000800000000000020000020000d800030000a000000000000000000 [
checkedPack [
(8,1,44,[]),(8,3,44,[]),(9,2,13,[]),(9,3,13,[]),(10,1,15,[]),(10,2,11,[]),
(10,4,11,[]),(10,5,15,[]),(11,1,20,[]),(12,1,14,[]),(14,1,22,[]),(15,1,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled8_0 : ImpossibleSlice 8 0 :=
  solveGrid facts8_0 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts8_1 : List (SolvedCross 8 1) := [
groupProof (-4) 0x40000000000004000000000000000000000001200000000004800000000040000000001200000000120000000048000000008000000130000000300000008000000c000003900003900006c0006c001c000000000000000000 [
checkedPack [
(8,2,0,[1,1]),(8,3,44,[]),(8,4,67,[]),(9,0,0,[1,1]),(9,1,0,[1,1]),(9,3,1380,[11,0,0,17,107,0,0,97,0,67,11]),
(9,4,445,[0,0,17,29,31,0,0,97,0]),(10,0,0,[1,1]),(10,1,0,[1,1]),(10,3,105,[]),(10,4,126,[]),(11,0,0,[1,1]),
(11,3,801,[7,5,23,7,269,5,7,29,13,0]),(11,4,34,[]),(11,5,58,[]),(12,0,0,[1,1]),(12,3,48,[]),(12,4,184,[0,0,0,0,0,0,0,0]),
(12,5,97,[]),(13,4,442,[17,3,5,3,157,7,5,0,0])] (by decide +kernel),
checkedPack [
(13,5,50,[]),(14,5,1197,[0,0,17,19,37,13,0,43,0,0,0]),(15,4,106,[]),(15,5,439,[0,0,19,241,83,59,0,0,0]),(16,4,37,[]),(16,5,25,[]),
(16,8,22,[]),(17,5,40,[]),(18,5,27,[]),(18,8,22,[]),(19,5,41,[]),(19,8,34,[]),
(20,5,44,[]),(20,8,22,[]),(21,8,36,[]),(22,5,44,[]),(22,8,41,[]),(23,5,95,[]),
(23,8,623,[0,5,11,0,0,0,0,0,0,0]),(25,8,34,[])] (by decide +kernel),
checkedPack [
(26,8,41,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel)))),
groupProof (-3) 0x200000000000200000000000000000000008000000000240000000024000000011000000019000000084000000c40000019000001900000040000240000c400050000a000000000000000000 [
checkedPack [
(8,1,0,[1,1]),(8,3,90,[]),(9,2,6207,[89,31,0,0,367,17,31,5,73,41,0,5,13]),(9,4,2327,[73,0,5,59,13,61,5,139,47,73,5,0]),(10,0,0,[1,1]),(10,4,13,[]),
(10,5,40,[]),(11,2,48,[]),(11,5,45,[]),(12,2,25,[]),(13,2,97,[]),(13,5,51,[]),
(13,6,34,[]),(14,2,25,[]),(14,5,22,[]),(14,6,19,[]),(15,2,41,[]),(15,6,19,[]),
(15,7,22,[]),(16,2,25,[])] (by decide +kernel),
checkedPack [
(16,7,20,[]),(17,2,40,[]),(17,5,22,[]),(17,6,21,[]),(18,2,27,[]),(18,6,19,[]),
(19,2,45,[]),(19,5,36,[]),(20,2,48,[]),(20,5,22,[]),(21,5,50,[]),(23,5,40,[]),
(24,5,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x1000000000000001000000000000000000000000000040000000000001000000000000100000000000040000000000048000000000120000000000000000000048000000000800000001200000000200000004800000048000001a000001e00000580000280000e000060001d000000000000000000 [
checkedPack [
(8,0,0,[1,1]),(8,2,37,[]),(8,3,132832,[7,283,37,7,41,71,29,59,11,7,547,13,7,277,239,7,103,101]),(8,4,55,[]),(9,3,114,[]),(9,4,100,[]),
(10,3,850,[13,67,59,3,31,3,0,37,103,3]),(10,4,110,[]),(10,5,100,[]),(11,3,477,[0,0,73,157,0,137,13,0,0]),(11,5,161,[0,0,0,0,0,0,0,0]),(12,3,57,[]),
(12,4,403,[43,7,5,0,7,0,5,0,0]),(12,6,174,[0,0,0,0,0,0,0,0]),(13,3,96,[]),(13,4,912,[3,167,3,47,31,7,3,19,3,31]),(13,5,265,[0,0,0,0,0,0,0,0,0]),(13,6,55,[]),
(14,3,69,[]),(14,5,342,[0,0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(14,6,480,[5,17,0,71,5,47,11,0,0]),(15,3,72,[]),(15,6,57,[]),(16,3,36,[]),(16,6,99,[]),(17,3,72,[]),
(18,3,72,[]),(18,6,41,[]),(19,3,75,[]),(20,3,50,[]),(20,6,41,[]),(22,3,22,[]),
(22,6,41,[]),(23,3,115,[]),(23,6,27,[]),(24,6,45,[]),(25,6,57,[]),(26,6,45,[]),
(27,6,50,[]),(29,6,50,[])] (by decide +kernel),
checkedPack [
(30,6,27,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (-1) 0x800000080000020000020000040000400014000000000000000000 [
checkedPack [
(8,2,45,[]),(8,4,151,[0,0,0,0,0,0,0,0]),(9,4,10,[]),(10,4,51,[]),(11,5,114,[]),(12,5,19,[]),
(13,5,19,[]),(14,5,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x8000000000000020000000000000200000000000008000000000000800000000000000000000000000000000000900000000009000000000040000000024000000009000000000000000024000000240000009000000d000003c00003c0000e000070000c000000000000000000 [
checkedPack [
(8,2,1650,[7,23,3,7,3,59,7,11,3,7,3]),(8,3,1284,[7,31,3,7,3,11,7,19,3,7,3]),(9,2,5409,[7,13,373,127,103,47,7,5,71,7,127,5,7]),(9,3,13,[]),(9,4,137,[0,0,0,0,0,0,0,0]),(10,3,13,[]),
(10,4,391,[0,71,11,0,151,13,0,0,0]),(10,5,27,[]),(11,2,22,[]),(11,3,468,[7,5,3,7,3,5,7,239,0]),(11,4,44,[]),(11,5,162,[0,0,0,0,0,0,0,0]),
(12,2,422,[13,0,0,19,0,89,43,0,0]),(12,3,97,[]),(12,4,110,[]),(12,5,267,[0,0,0,0,0,0,0,0,0]),(13,2,612,[67,101,0,41,0,0,163,157,11,0]),(13,4,76,[]),
(13,5,104,[]),(14,2,75,[])] (by decide +kernel),
checkedPack [
(14,5,45,[]),(15,2,139,[0,0,0,0,0,0,0,0]),(15,5,220,[0,0,0,0,0,0,0,0]),(16,2,27,[]),(16,5,45,[]),(18,2,22,[]),
(18,5,50,[]),(19,2,36,[]),(19,5,27,[]),(20,2,100,[]),(21,2,69,[]),(21,5,41,[]),
(22,2,99,[]),(22,5,27,[]),(25,5,27,[]),(26,5,27,[]),(27,5,62,[]),(28,5,45,[]),
(29,5,45,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (1) 0x20000000000200000000000000000000800000000040000000040000001000000019000000a400000e400000900002900002400064001d000000000000000000 [
checkedPack [
(8,0,695,[5,41,181,31,5,19,0,0,5,0]),(8,2,1229,[5,0,31,19,5,61,0,31,5,103,0]),(8,3,928,[61,467,31,59,0,5,0,31,0,5]),(8,4,151,[0,0,0,0,0,0,0,0]),(9,0,48,[]),(9,3,252,[0,0,127,11,0,0,0,0]),
(9,4,94,[]),(10,0,27,[]),(10,3,250,[0,0,0,0,0,0,0,0]),(11,0,25,[]),(11,3,45,[]),(11,5,20,[]),
(12,0,45,[]),(12,3,66,[]),(13,0,27,[]),(13,3,57,[]),(13,4,106,[]),(13,5,22,[]),
(14,0,37,[]),(14,3,45,[])] (by decide +kernel),
checkedPack [
(14,5,20,[]),(15,0,144,[0,0,0,0,0,0,0,0]),(15,3,45,[]),(15,4,103,[]),(16,4,19,[]),(17,0,40,[]),
(18,0,41,[]),(19,3,22,[]),(21,3,51,[]),(22,3,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x200000000000200000000000800000000009000000000240000000004000000001000000009000000020000000000000009800000980000420000360000dc0007c001d000000000000000000 [
checkedPack [
(8,0,168,[0,0,0,0,0,0,0,0]),(8,2,75,[]),(8,3,24748,[7,59,73,7,41,103,127,11,191,7,13,73,7,127,29]),(8,4,55,[]),(9,0,48,[]),(9,1,442,[47,37,5,67,0,0,5,0,0]),
(9,2,271,[0,5,0,0,0,0,0,0,0]),(9,3,57,[]),(9,4,193,[0,0,0,0,0,0,0,0]),(10,0,174,[0,0,0,0,0,0,0,0]),(10,1,300,[3,127,13,0,3,113,0,0,0]),(10,2,143,[0,0,0,0,0,0,0,0]),
(10,4,505,[31,3,0,3,29,31,37,3,0]),(10,5,100,[]),(11,1,57,[]),(11,2,145,[0,0,0,0,0,0,0,0]),(11,4,220,[0,0,0,0,0,0,0,0]),(11,5,2515,[227,13,0,43,0,0,53,211,0,0,0,0]),
(12,1,58,[])] (by decide +kernel),
checkedPack [
(12,6,174,[0,0,0,0,0,0,0,0]),(13,1,94,[]),(13,2,44,[]),(13,5,148,[0,0,0,0,0,0,0,0]),(14,1,124,[]),(14,2,262,[0,0,0,0,0,0,0,0,0]),
(14,5,154,[0,0,0,0,0,0,0,0]),(16,5,62,[]),(17,2,307,[0,0,0,0,0,0,0,0,0]),(17,5,63,[]),(18,2,25,[]),(19,2,50,[]),
(20,2,27,[]),(20,5,348,[0,0,0,0,0,0,0,0,0]),(21,2,25,[]),(21,5,22,[]),(22,5,22,[]),(23,5,36,[]),
(24,5,58,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (3) 0x800000000000200000000000200000000000800000000000000000000200000000020000000008000000000000000024000000040000001000001900000320000360000d800058000d000000000000000000 [
checkedPack [
(8,0,489,[3,0,0,23,3,113,3,0,53]),(8,2,75,[]),(8,3,36,[]),(9,1,477,[83,0,73,5,0,13,89,5,0]),(9,2,864,[61,17,13,31,0,19,73,0,31,17]),(9,4,960,[167,131,5,0,0,19,5,0,0,59]),
(10,1,22,[]),(10,2,21,[]),(10,4,13,[]),(10,5,40,[]),(11,1,20,[]),(11,2,36,[]),
(11,4,94,[]),(11,5,72,[]),(12,1,20,[]),(12,4,75,[]),(12,5,20,[]),(13,2,58,[]),
(13,5,36,[]),(13,6,20,[])] (by decide +kernel),
checkedPack [
(14,2,25,[]),(15,2,124,[]),(16,2,27,[]),(16,5,20,[]),(18,5,20,[]),(19,5,27,[]),
(20,5,36,[]),(22,5,20,[]),(23,5,27,[]),(24,5,34,[]),(25,5,27,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x80000000000008000000000000000000000002400000000009000000000080000000002400000000240000000090000000010000001260000000600000190000015800003700002f00006c0005c001f000000000000000000 [
checkedPack [
(8,0,44,[]),(8,1,67,[]),(8,2,95490,[89,107,59,23,5,491,167,41,5,11,461,89,5,47,23,71,5]),(8,3,95490,[89,107,59,23,5,491,167,41,5,11,461,89,5,47,23,71,5]),(8,4,67,[]),(9,0,1380,[11,0,0,17,107,0,0,97,0,67,11]),
(9,1,445,[0,0,17,29,31,0,0,97,0]),(9,2,79,[]),(9,4,79,[]),(10,0,105,[]),(10,1,126,[]),(10,3,160,[0,0,0,0,0,0,0,0]),
(10,4,160,[0,0,0,0,0,0,0,0]),(11,0,801,[7,5,23,7,269,5,7,29,13,0]),(11,1,34,[]),(11,2,58,[]),(11,3,1461,[7,5,431,7,13,5,7,181,127,5,29]),(11,5,1461,[7,5,431,7,13,5,7,181,127,5,29]),
(12,0,48,[]),(12,1,184,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(12,2,97,[]),(12,4,412,[0,11,59,0,0,13,73,0,0]),(12,5,412,[0,11,59,0,0,13,73,0,0]),(13,1,442,[17,3,5,3,157,7,5,0,0]),(13,2,50,[]),(13,4,244,[0,0,0,0,0,0,0,0]),
(13,6,244,[0,0,0,0,0,0,0,0]),(14,2,1197,[0,0,17,19,37,13,0,43,0,0,0]),(14,5,44,[]),(14,6,44,[]),(15,1,106,[]),(15,2,439,[0,0,19,241,83,59,0,0,0]),
(16,1,37,[]),(16,2,25,[]),(16,5,22,[]),(16,8,22,[]),(17,2,40,[]),(18,2,27,[]),
(18,5,22,[]),(19,2,41,[])] (by decide +kernel),
checkedPack [
(19,5,34,[]),(20,2,44,[]),(20,5,22,[]),(21,5,36,[]),(22,2,44,[]),(22,5,41,[]),
(23,2,95,[]),(23,5,623,[0,5,11,0,0,0,0,0,0,0]),(25,5,34,[]),(26,5,41,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled8_1 : ImpossibleSlice 8 1 :=
  solveGrid facts8_1 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts8_2 : List (SolvedCross 8 2) := [
groupProof (-4) 0x2000000020000001e000001e00000580000380000a000064001b000000000000000000 [
checkedPack [
(8,0,0,[1,1]),(8,1,0,[1,1]),(8,3,95490,[89,107,59,23,5,491,167,41,5,11,461,89,5,47,23,71,5]),(8,4,19,[]),(9,0,0,[1,1]),(9,3,2856,[17,11,107,67,0,317,43,41,17,0,29,11]),
(9,4,1337,[67,17,89,109,0,41,29,11,0,17,0]),(10,3,1650,[7,23,3,7,3,59,7,11,3,7,3]),(10,5,597,[7,3,11,3,71,67,7,3,43,0]),(11,3,5196,[37,5,7,47,29,7,167,31,7,5,103,661,31]),(11,4,42,[]),(11,5,15,[]),
(12,3,87,[]),(12,4,19,[]),(12,6,15,[]),(13,3,216,[0,0,0,0,0,0,0,0]),(13,4,56,[]),(13,5,113,[]),
(13,6,19,[]),(14,3,26,[])] (by decide +kernel),
checkedPack [
(14,4,25,[]),(14,5,162,[0,0,0,0,0,0,0,0]),(14,6,19,[]),(15,5,15,[]),(16,5,182,[0,0,0,0,0,0,0,0])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x200000000020000000008000000008000000020000002200000088000000800003600003e0000b000058001d000000000000000000 [
checkedPack [
(8,0,0,[1,1]),(8,2,23,[]),(8,3,53,[]),(8,4,127,[]),(9,1,6207,[89,31,0,0,367,17,31,5,73,41,0,5,13]),(9,2,402,[0,73,61,5,0,0,17,5,0]),
(9,4,3113,[17,5,31,13,83,1553,19,31,17,5,59,41]),(10,2,95,[]),(10,3,87,[]),(10,5,59,[]),(11,1,48,[]),(11,2,26,[]),
(11,3,71,[]),(11,4,30,[]),(11,5,99,[]),(12,1,25,[]),(12,2,35,[]),(12,4,25,[]),
(12,5,17,[]),(13,1,97,[])] (by decide +kernel),
checkedPack [
(14,1,25,[]),(14,5,23,[]),(15,1,41,[]),(15,5,48,[]),(16,1,25,[]),(17,1,40,[]),
(18,1,27,[]),(19,1,45,[]),(20,1,48,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (-2) 0x1200001a00002800048001a000000000000000000 [
checkedPack [
(8,1,37,[]),(8,3,108,[]),(8,4,11,[]),(9,1,219,[0,0,0,0,0,0,0,0]),(9,4,15,[]),(10,1,19,[]),
(10,3,33,[]),(11,1,23,[]),(11,3,68,[]),(11,4,17,[]),(12,1,45,[]),(12,4,11,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x4000000004000000000000000100000044000004400000100001b00007c00054001b000000000000000000 [
checkedPack [
(8,0,695,[5,41,181,31,5,19,0,0,5,0]),(8,1,45,[]),(8,3,53,[]),(8,4,29,[]),(9,0,48,[]),(9,2,150,[0,0,0,0,0,0,0,0]),
(9,4,17,[]),(10,0,27,[]),(10,1,23,[]),(10,2,71,[]),(10,3,51,[]),(10,4,29,[]),
(11,0,25,[]),(11,1,105,[]),(11,3,37,[]),(11,4,17,[]),(12,0,45,[]),(13,0,27,[]),
(13,4,26,[]),(14,0,37,[])] (by decide +kernel),
checkedPack [
(14,4,41,[]),(15,0,144,[0,0,0,0,0,0,0,0]),(17,0,40,[]),(18,0,41,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x20000002000001e00001e00005800078000a000000000000000000 [
checkedPack [
(8,1,1650,[7,23,3,7,3,59,7,11,3,7,3]),(8,3,597,[7,3,11,3,71,67,7,3,43,0]),(9,1,5196,[37,5,7,47,29,7,167,31,7,5,103,661,31]),(9,2,42,[]),(9,3,15,[]),(9,4,4604,[5,229,7,71,5,7,23,101,7,47,37,7,5]),
(10,1,87,[]),(10,2,19,[]),(10,4,15,[]),(11,1,216,[0,0,0,0,0,0,0,0]),(11,2,56,[]),(11,3,113,[]),
(11,4,19,[]),(12,1,26,[]),(12,2,25,[]),(12,3,162,[0,0,0,0,0,0,0,0]),(12,4,19,[]),(13,3,15,[]),
(14,3,182,[0,0,0,0,0,0,0,0])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x40000000000000040000000000000100000000000001000000000000040000000000000000000000000000000000001000000000004000000000000000000001000000000100000000040000000060000000180000001800000060000006000000000001300002c0006c001b000000000000000000 [
checkedPack [
(8,0,27,[]),(8,1,1229,[5,0,31,19,5,61,0,31,5,103,0]),(8,3,45,[]),(8,4,29,[]),(9,0,135,[0,0,0,0,0,0,0,0]),(9,1,30,[]),
(9,3,26,[]),(9,4,63,[]),(10,0,17,[]),(10,1,15,[]),(10,3,27,[]),(11,0,33,[]),
(11,1,89,[]),(11,4,48,[]),(13,3,17,[]),(13,4,49,[]),(14,3,17,[]),(14,4,29,[]),
(15,3,78,[]),(15,4,33,[])] (by decide +kernel),
checkedPack [
(16,3,47,[]),(16,4,33,[]),(17,3,48,[]),(17,4,35,[]),(18,4,33,[]),(19,4,37,[]),
(20,4,35,[]),(22,4,37,[]),(23,4,29,[]),(26,4,29,[]),(27,4,29,[]),(28,4,49,[]),
(29,4,35,[]),(30,4,33,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x60000006000000000001a000008000000013000000000000000000 [
checkedPack [
(8,0,19,[]),(8,1,75,[]),(8,4,11,[]),(10,1,12,[]),(11,1,54,[]),(11,3,42,[]),
(11,4,78,[]),(13,3,17,[]),(13,4,15,[]),(14,3,17,[]),(14,4,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x100000000000000040000000000000040000000000000100000000000001000000000000000000000000000000000000001000000000001000000000000000000000040000000001000000000000000000060000000060000000180000001800000060000000000000300001b0000ec0004c001b000000000000000000 [
checkedPack [
(8,0,77,[]),(8,1,75,[]),(8,3,17,[]),(8,4,127,[]),(9,0,53,[]),(9,1,14435,[61,0,31,13,229,5,73,31,19,5,59,101,31,5]),
(9,4,48,[]),(10,0,115,[]),(10,1,15,[]),(10,3,27,[]),(10,4,63,[]),(10,5,59,[]),
(11,0,17,[]),(11,1,30,[]),(11,3,17,[]),(11,4,40,[]),(12,0,17,[]),(12,1,29,[]),
(14,3,17,[]),(14,4,29,[])] (by decide +kernel),
checkedPack [
(15,3,17,[]),(15,4,29,[]),(16,3,93,[]),(16,4,55,[]),(17,3,26,[]),(17,4,48,[]),
(18,3,27,[]),(18,4,33,[]),(20,4,35,[]),(21,4,29,[]),(23,4,37,[]),(24,4,29,[]),
(27,4,29,[]),(28,4,29,[]),(29,4,37,[]),(30,4,35,[]),(31,4,33,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x80000000800000078000007800005600003e0000a8000780016000000000000000000 [
checkedPack [
(8,1,95490,[89,107,59,23,5,491,167,41,5,11,461,89,5,47,23,71,5]),(8,2,19,[]),(8,4,19,[]),(9,1,2856,[17,11,107,67,0,317,43,41,17,0,29,11]),(9,2,1337,[67,17,89,109,0,41,29,11,0,17,0]),(9,3,30,[]),
(9,4,30,[]),(10,1,1650,[7,23,3,7,3,59,7,11,3,7,3]),(10,3,597,[7,3,11,3,71,67,7,3,43,0]),(10,5,597,[7,3,11,3,71,67,7,3,43,0]),(11,1,5196,[37,5,7,47,29,7,167,31,7,5,103,661,31]),(11,2,42,[]),
(11,3,15,[]),(11,4,4604,[5,229,7,71,5,7,23,101,7,47,37,7,5]),(11,5,4604,[5,229,7,71,5,7,23,101,7,47,37,7,5]),(12,1,87,[]),(12,2,19,[]),(12,4,15,[]),
(12,6,15,[]),(13,1,216,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(13,2,56,[]),(13,3,113,[]),(13,4,19,[]),(14,1,26,[]),(14,2,25,[]),(14,3,162,[0,0,0,0,0,0,0,0]),
(14,4,19,[]),(15,3,15,[]),(16,3,182,[0,0,0,0,0,0,0,0])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled8_2 : ImpossibleSlice 8 2 :=
  solveGrid facts8_2 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts8_3 : List (SolvedCross 8 3) := [
groupProof (-4) 0x400000030000003000000e00000e000038000380006000000000000000000 [
checkedPack [
(8,1,44,[]),(8,2,95490,[89,107,59,23,5,491,167,41,5,11,461,89,5,47,23,71,5]),(9,1,1380,[11,0,0,17,107,0,0,97,0,67,11]),(9,2,578,[89,0,0,41,31,0,17,11,47,0]),(9,3,3933,[29,0,0,0,31,17,11,179,53,31,499,37]),(10,1,105,[]),
(10,2,578,[7,19,3,7,3,79,7,11,3,0]),(10,3,1865,[3,239,7,11,3,7,3,31,7,19,3]),(11,1,801,[7,5,23,7,269,5,7,29,13,0]),(11,2,1345,[293,7,173,5,7,431,367,5,31,29,7]),(11,3,87,[]),(12,1,48,[]),
(12,2,23,[]),(12,3,90,[]),(13,2,56,[]),(13,3,458,[3,5,3,17,7,5,3,0,0]),(14,2,3405,[13,163,23,311,0,17,67,0,0,61,19,0]),(14,3,81,[]),
(15,2,38,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x100000000100000000400000004000000100000010000006000006000018000180006000000000000000000 [
checkedPack [
(8,1,90,[]),(8,2,53,[]),(9,1,189,[0,0,0,0,0,0,0,0]),(9,2,928,[61,467,31,59,0,5,0,31,0,5]),(10,1,102,[]),(10,2,23,[]),
(11,1,112,[]),(11,2,24,[]),(12,1,23,[]),(12,2,25,[]),(13,2,56,[]),(14,2,29,[]),
(15,2,39,[]),(16,2,29,[]),(17,2,45,[]),(18,2,31,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x8000001800000600000200001c0001c0007000000000000000000 [
checkedPack [
(8,0,168,[0,0,0,0,0,0,0,0]),(8,1,132832,[7,283,37,7,41,71,29,59,11,7,547,13,7,277,239,7,103,101]),(8,2,108,[]),(9,0,48,[]),(9,1,245,[5,41,67,0,0,0,0,0]),(9,2,423,[37,0,59,0,0,5,0,0,0]),
(10,0,174,[0,0,0,0,0,0,0,0]),(10,1,83,[]),(10,2,116,[]),(11,1,145,[0,0,0,0,0,0,0,0]),(12,1,23,[]),(12,2,87,[]),
(13,1,162,[0,0,0,0,0,0,0,0]),(13,2,23,[]),(14,1,125,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x400000010000000000000400000500001c0001c0005000000000000000000 [
checkedPack [
(8,0,27,[]),(8,2,53,[]),(9,0,135,[0,0,0,0,0,0,0,0]),(9,1,640,[67,47,7,0,31,7,11,23,7,0]),(9,2,452,[7,0,0,23,61,17,7,13,0]),(10,0,17,[]),
(10,1,12,[]),(10,2,51,[]),(11,0,33,[]),(11,2,28,[]),(12,2,29,[]),(14,2,25,[]),
(15,2,39,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x2000000000002000000000000000000000080000000002000000000200000000080000000080000000200000002000000080000018000006000002000018000180006000000000000000000 [
checkedPack [
(8,1,1284,[7,31,3,7,3,11,7,19,3,7,3]),(8,2,597,[7,3,11,3,71,67,7,3,43,0]),(9,1,25,[]),(9,2,387,[7,23,13,5,79,61,7,5,0]),(10,1,45,[]),(10,2,53,[]),
(11,1,87,[]),(12,1,28,[]),(12,2,90,[]),(13,1,29,[]),(13,2,14,[]),(14,1,594,[3,5,223,157,3,5,3,17,0,0]),
(15,1,853,[0,109,7,223,0,7,0,0,7,0]),(16,1,74,[]),(17,1,52,[]),(18,1,45,[]),(19,1,45,[]),(20,1,58,[]),
(21,1,59,[]),(23,1,25,[])] (by decide +kernel),
checkedPack [
(24,1,54,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x10000004000004000018000080006000000000000000000 [
checkedPack [
(8,1,928,[61,467,31,59,0,5,0,31,0,5]),(8,2,45,[]),(9,1,23,[]),(10,1,24,[]),(10,2,17,[]),(11,2,48,[]),
(12,2,105,[]),(13,2,56,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x2000000000002000000000008000000000080000000002000000000200000000080000000080000000200000000000000080000018000004000006000018000180002000000000000000000 [
checkedPack [
(8,1,24748,[7,59,73,7,41,103,127,11,191,7,13,73,7,127,29]),(9,1,654,[19,5,0,37,0,5,67,83,59,0]),(9,2,4037,[5,43,47,67,5,83,0,0,5,263,0,0]),(10,1,1485,[3,0,97,31,3,0,3,37,31,13,3]),(10,2,14,[]),(11,1,285,[0,0,0,0,0,0,0,0,0]),
(11,2,260,[0,0,0,0,0,0,0,0,0]),(12,2,29,[]),(13,1,25,[]),(13,2,240,[0,0,0,0,0,0,0,0]),(14,1,164,[0,0,0,0,0,0,0,0]),(16,1,25,[]),
(17,1,29,[]),(18,1,39,[]),(19,1,28,[]),(20,1,29,[]),(21,1,45,[]),(22,1,58,[]),
(23,1,59,[]),(24,1,45,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x400000010000000000000500000100001c0001c0007000000000000000000 [
checkedPack [
(8,0,77,[]),(8,1,36,[]),(8,2,17,[]),(9,0,53,[]),(9,1,1011,[41,5,59,13,0,5,17,0,0,5]),(9,2,615,[41,17,5,83,61,13,5,0,0,0]),
(10,0,115,[]),(10,1,24,[]),(10,2,329,[11,67,7,0,0,0,0,0,0]),(11,0,17,[]),(12,0,17,[]),(12,2,25,[]),
(14,2,17,[]),(15,2,28,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x200000018000001800000700000700001c0001c0003000000000000000000 [
checkedPack [
(8,0,44,[]),(8,1,95490,[89,107,59,23,5,491,167,41,5,11,461,89,5,47,23,71,5]),(9,0,1380,[11,0,0,17,107,0,0,97,0,67,11]),(9,1,578,[89,0,0,41,31,0,17,11,47,0]),(9,2,3933,[29,0,0,0,31,17,11,179,53,31,499,37]),(10,0,105,[]),
(10,1,578,[7,19,3,7,3,79,7,11,3,0]),(10,2,1865,[3,239,7,11,3,7,3,31,7,19,3]),(11,0,801,[7,5,23,7,269,5,7,29,13,0]),(11,1,1345,[293,7,173,5,7,431,367,5,31,29,7]),(11,2,87,[]),(12,0,48,[]),
(12,1,23,[]),(12,2,90,[]),(13,1,56,[]),(13,2,458,[3,5,3,17,7,5,3,0,0]),(14,1,3405,[13,163,23,311,0,17,67,0,0,61,19,0]),(14,2,81,[]),
(15,1,38,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled8_3 : ImpossibleSlice 8 3 :=
  solveGrid facts8_3 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts8_4 : List (SolvedCross 8 4) := [
groupProof (-4) 0x6000000000000000000 [
checkedPack [
(8,1,67,[]),(8,2,19,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x10000100005000000000000000000 [
checkedPack [
(8,0,489,[3,0,0,23,3,113,3,0,53]),(8,2,127,[]),(9,2,3076,[31,13,41,61,5,31,173,0,5,19,31,0]),(10,2,21,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x8000080007000000000000000000 [
checkedPack [
(8,0,19,[]),(8,1,55,[]),(8,2,11,[]),(9,1,76,[]),(10,1,26,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x4000000100000000000004000006000018000100006000000000000000000 [
checkedPack [
(8,1,151,[0,0,0,0,0,0,0,0]),(8,2,29,[]),(9,2,46,[]),(10,1,53,[]),(10,2,25,[]),(11,1,13,[]),
(11,2,26,[]),(12,2,27,[]),(14,2,29,[]),(15,2,30,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x18000180000000000000000000000 [
checkedPack [
(9,1,11,[]),(9,2,58,[]),(10,1,22,[]),(10,2,11,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x4000000100000000000004000006000018000100006000000000000000000 [
checkedPack [
(8,1,151,[0,0,0,0,0,0,0,0]),(8,2,29,[]),(9,2,46,[]),(10,1,53,[]),(10,2,25,[]),(11,1,13,[]),
(11,2,26,[]),(12,2,27,[]),(14,2,29,[]),(15,2,30,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x8000080007000000000000000000 [
checkedPack [
(8,0,19,[]),(8,1,55,[]),(8,2,11,[]),(9,1,76,[]),(10,1,26,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x10000100005000000000000000000 [
checkedPack [
(8,0,489,[3,0,0,23,3,113,3,0,53]),(8,2,127,[]),(9,2,3076,[31,13,41,61,5,31,173,0,5,19,31,0]),(10,2,21,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x6000000000000000000 [
checkedPack [
(8,1,67,[]),(8,2,19,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled8_4 : ImpossibleSlice 8 4 :=
  solveGrid facts8_4 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts9_0 : List (SolvedCross 9 0) := [
groupProof (-4) 0x2000000020000000000000080000020000020000084000000000000000000000000000 [
checkedPack [
(10,0,0,[1,1]),(10,5,57,[]),(11,5,60,[]),(12,5,49,[]),(13,5,108,[]),(15,5,71,[]),
(16,5,63,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x40000400000000000000000000000 [
checkedPack [
(9,4,14,[]),(10,4,21,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x40000400000000000000000000000 [
checkedPack [
(9,4,222,[0,0,0,0,0,0,0,0]),(10,4,48,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x8000020000200000000000000000000000 [
checkedPack [
(9,3,20,[]),(10,3,127,[]),(11,3,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x4000010000100000000000000000000000 [
checkedPack [
(9,2,20,[]),(10,2,127,[]),(11,2,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x10000100000000000000000000000 [
checkedPack [
(9,2,222,[0,0,0,0,0,0,0,0]),(10,2,48,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x8000580000000000000000000000 [
checkedPack [
(9,1,14,[]),(9,2,313,[0,5,7,23,13,5,0,0,0]),(9,4,313,[0,5,7,23,13,5,0,0,0]),(10,1,21,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x2000000020000000000000080000020000020000d8000780000000000000000000000 [
checkedPack [
(9,1,235,[0,0,0,0,0,0,0,0]),(9,2,33,[]),(9,3,33,[]),(9,4,235,[0,0,0,0,0,0,0,0]),(10,1,57,[]),(10,2,186,[0,0,0,0,0,0,0,0]),
(10,4,186,[0,0,0,0,0,0,0,0]),(10,5,57,[]),(11,1,60,[]),(12,1,49,[]),(13,1,108,[]),(15,1,71,[]),
(16,1,63,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled9_0 : ImpossibleSlice 9 0 :=
  solveGrid facts9_0 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts9_1 : List (SolvedCross 9 1) := [
groupProof (-4) 0x40000000040000000000000000200000008000000000000210000210000cc000440000000000000000000000 [
checkedPack [
(9,0,0,[1,1]),(9,4,22,[]),(10,0,0,[1,1]),(10,1,0,[1,1]),(10,4,73,[]),(10,5,20,[]),
(11,0,0,[1,1]),(11,5,71,[]),(12,0,0,[1,1]),(12,5,22,[]),(14,5,548,[0,0,103,83,283,0,0,0,0,0]),(15,5,44,[]),
(17,8,20,[]),(18,8,20,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (-3) 0x8000000000000800000000000800000000000a00000000000800000000028000000000a000000000a00000000280000000200000000e0000000600000008000001800000600000200000c0000440000000000000000000000 [
checkedPack [
(9,0,0,[1,1]),(9,4,10475,[37,5,7,61,13,5,71,127,7,5,631,7,373,877]),(10,4,2030,[11,7,59,31,7,23,251,7,31,47,7]),(10,5,211,[0,0,0,0,0,0,0,0]),(11,5,271,[0,0,0,0,0,0,0,0,0]),(12,5,2037,[7,0,241,7,13,41,7,233,43,7,61]),
(12,6,71,[]),(13,5,571,[53,5,11,0,0,5,113,41,0,0]),(13,6,163,[0,0,0,0,0,0,0,0]),(14,5,79,[]),(15,5,156,[0,0,0,0,0,0,0,0]),(15,6,61,[]),
(16,5,45,[]),(16,6,76,[]),(16,7,47,[]),(17,7,25,[]),(18,5,23,[]),(18,7,25,[]),
(19,5,109,[]),(19,7,112,[])] (by decide +kernel),
checkedPack [
(20,5,25,[]),(20,7,51,[]),(21,5,50,[]),(21,7,25,[]),(22,5,51,[]),(23,5,56,[]),
(23,7,47,[]),(24,7,47,[]),(25,5,23,[]),(26,5,45,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (-2) 0x20000000000200000000000000000000800000000200000000400000005800000068000000c00000160000068000030000060000600000000000000000000000 [
checkedPack [
(9,3,1581,[0,5,373,0,0,5,83,0,0,5,89]),(9,4,14,[]),(10,3,22,[]),(10,4,21,[]),(11,4,25,[]),(11,5,18,[]),
(12,3,30,[]),(12,5,22,[]),(12,6,174,[0,0,0,0,0,0,0,0]),(13,3,22,[]),(13,4,21,[]),(13,6,25,[]),
(14,4,25,[]),(14,5,18,[]),(15,3,30,[]),(15,5,22,[]),(15,6,30,[]),(16,3,22,[]),
(16,4,21,[]),(16,6,23,[])] (by decide +kernel),
checkedPack [
(17,4,25,[]),(18,3,30,[]),(19,3,22,[]),(21,3,30,[]),(22,3,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x200000008000000800000200000000000c0000400000000000000000000000 [
checkedPack [
(9,4,130,[0,0,0,0,0,0,0,0]),(10,4,11,[]),(10,5,56,[]),(12,5,14,[]),(13,5,20,[]),(14,5,14,[]),
(15,5,23,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x10000000000400000000040000000010000000010000000080000002c000000f000000f000003c000034000050000300000000000000000000000 [
checkedPack [
(9,2,226,[0,0,0,0,0,0,0,0]),(9,3,84,[]),(10,2,364,[17,31,29,83,0,43,31,0,0]),(10,4,244,[0,0,0,0,0,0,0,0]),(11,2,183,[0,0,0,0,0,0,0,0]),(11,4,18,[]),
(11,5,296,[127,19,0,0,0,0,0,0,0]),(12,2,30,[]),(12,3,1274,[17,5,137,0,131,179,0,11,17,5,0]),(12,4,463,[0,11,113,23,5,17,0,0,0]),(12,5,44,[]),(13,2,56,[]),
(13,3,47,[]),(13,4,51,[]),(13,5,218,[0,0,0,0,0,0,0,0]),(14,2,1853,[17,167,311,89,41,11,0,389,17,29,0]),(14,3,50,[]),(14,4,178,[0,0,0,0,0,0,0,0]),
(14,5,23,[]),(15,2,95,[])] (by decide +kernel),
checkedPack [
(15,3,539,[13,0,7,0,0,7,0,0,0,0]),(15,5,105,[]),(16,3,126,[]),(17,2,340,[0,0,0,0,0,0,0,0,0]),(18,2,22,[]),(19,2,23,[]),
(20,2,63,[]),(21,2,25,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x8000000000008000000000080000000000a000000000000000000020000000000000000002000000000000000280000006000000c0000028000018000080000200000000000000000000000 [
checkedPack [
(9,3,195,[0,0,0,0,0,0,0,0]),(10,5,56,[]),(11,3,23,[]),(11,4,124,[]),(12,3,36,[]),(12,5,25,[]),
(13,4,30,[]),(13,5,35,[]),(14,3,23,[]),(14,4,110,[]),(15,3,36,[]),(15,5,25,[]),
(17,3,23,[]),(19,5,35,[]),(21,3,23,[]),(21,5,25,[]),(22,5,35,[]),(23,3,23,[]),
(24,3,36,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x2000000020000000800000090000064000014000050000700000000000000000000000 [
checkedPack [
(9,2,401,[331,5,283,29,0,5,0,0,0]),(9,3,30,[]),(9,4,121,[]),(10,2,14,[]),(10,4,28,[]),(11,2,14,[]),
(11,4,106,[]),(12,2,95,[]),(12,5,20,[]),(12,6,174,[0,0,0,0,0,0,0,0]),(13,2,28,[]),(13,5,14,[]),
(14,5,14,[]),(15,5,20,[]),(16,5,68,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x4000000000000001000000000000001000000000000004000000000000000000000000009000000000000800000000000240000000000240000000000100000000009000000000040000000020000000009000000009000000024000000040000001000001980000770000370000fc000740000000000000000000000 [
checkedPack [
(9,0,14,[]),(9,2,6745,[7,23,239,7,5,269,7,71,5,7,53,31,5]),(9,3,160,[0,0,0,0,0,0,0,0]),(9,4,17466,[53,7,5,61,7,37,5,7,23,13,7,157,223,7,5]),(10,0,113,[]),(10,1,1250,[7,47,103,7,139,83,7,167,11,7,0]),
(10,2,151,[0,0,0,0,0,0,0,0]),(10,3,273,[7,0,31,0,0,0,0,0,0]),(10,4,125,[]),(10,5,211,[0,0,0,0,0,0,0,0]),(11,0,39,[]),(11,1,80,[]),
(11,2,58,[]),(11,4,18,[]),(11,5,221,[0,0,0,0,0,0,0,0]),(12,0,85,[]),(12,1,68,[]),(12,2,69,[]),
(12,4,18,[]),(12,5,35,[])] (by decide +kernel),
checkedPack [
(12,6,71,[]),(13,1,61,[]),(13,2,233,[0,0,0,0,0,0,0,0]),(13,5,148,[0,0,0,0,0,0,0,0]),(13,6,51,[]),(14,2,30,[]),
(15,2,47,[]),(16,2,50,[]),(16,5,22,[]),(17,2,81,[]),(17,5,22,[]),(18,2,44,[]),
(18,5,68,[]),(19,5,71,[]),(20,2,36,[]),(21,2,30,[]),(21,5,36,[]),(22,2,54,[]),
(23,2,47,[]),(23,5,154,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(24,2,50,[]),(24,5,22,[]),(25,5,71,[]),(26,2,50,[]),(26,5,78,[]),(28,2,44,[]),
(29,2,30,[]),(30,2,54,[]),(31,2,47,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (4) 0x40000000000000004000000000000000000000000000001000000000000004000000000000200000000000009000000000000100000000000200000000000240000000000100000000008000000000240000000004000000008000000009000000004000000800000019800001dc00003500002e0000fc000540000000000000000000000 [
checkedPack [
(9,0,235,[0,0,0,0,0,0,0,0]),(9,2,28,[]),(9,4,728,[7,0,0,7,17,0,7,109,0,0]),(10,0,22,[]),(10,1,18,[]),(10,2,95,[]),
(10,3,112,[]),(10,4,573,[7,197,0,7,0,0,0,0,0,0]),(10,5,20,[]),(11,1,98,[]),(11,2,1704,[5,0,13,0,5,137,421,19,5,71,0]),(11,3,14,[]),
(11,5,36,[]),(12,0,42,[]),(12,2,100,[]),(12,4,14,[]),(12,5,112,[]),(13,0,22,[]),
(13,1,18,[]),(13,2,56,[])] (by decide +kernel),
checkedPack [
(13,4,18,[]),(13,5,20,[]),(13,6,105,[]),(14,1,23,[]),(14,2,30,[]),(14,5,47,[]),
(14,6,20,[]),(15,7,18,[]),(16,2,44,[]),(17,2,30,[]),(17,5,22,[]),(18,5,22,[]),
(19,2,44,[]),(20,2,30,[]),(20,5,36,[]),(21,5,22,[]),(22,2,44,[]),(23,2,30,[]),
(23,5,36,[]),(24,5,22,[])] (by decide +kernel),
checkedPack [
(25,2,44,[]),(26,2,30,[]),(26,5,36,[]),(27,5,22,[]),(28,2,44,[]),(29,2,30,[]),
(31,2,44,[]),(32,2,30,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel)))
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled9_1 : ImpossibleSlice 9 1 :=
  solveGrid facts9_1 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts9_2 : List (SolvedCross 9 2) := [
groupProof (-4) 0x4000000000000001000000000000000000000000000004000000000000040000000000000800000000000180000000000040000000000020000000000180000000001000000000020000000006000000001000000000800000006000000048000000a000001800000480000280000c4000640000000000000000000000 [
checkedPack [
(9,0,0,[1,1]),(9,3,69,[]),(9,4,158,[0,0,0,0,0,0,0,0]),(10,0,0,[1,1]),(10,4,42,[]),(10,5,92,[]),
(11,3,20,[]),(11,5,33,[]),(12,3,54,[]),(12,6,30,[]),(13,5,168,[0,0,0,0,0,0,0,0]),(13,6,40,[]),
(14,3,20,[]),(14,5,123,[]),(15,3,168,[0,0,0,0,0,0,0,0]),(15,6,30,[]),(16,5,227,[0,0,0,0,0,0,0,0]),(16,6,46,[]),
(17,5,33,[]),(18,6,30,[])] (by decide +kernel),
checkedPack [
(19,5,57,[]),(19,6,40,[]),(20,5,33,[]),(21,6,30,[]),(22,5,47,[]),(22,6,40,[]),
(23,5,33,[]),(24,6,30,[]),(25,5,47,[]),(25,6,40,[]),(26,5,33,[]),(27,6,30,[]),
(28,6,40,[]),(30,6,30,[]),(31,6,40,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (-3) 0x400000000000001000000000000000000000000000c000000000000c00000000000100000000000300000000000c0000000000c00000000030000000002000000000c00000000400000001000000038000000e000000400000380000380000e0000600000000000000000000000 [
checkedPack [
(9,3,103,[]),(9,4,913,[61,7,13,31,7,5,29,7,31,5]),(10,3,22,[]),(10,4,28,[]),(10,5,89,[]),(11,3,47,[]),
(11,4,2033,[0,31,0,0,509,73,31,113,29,233,0]),(11,5,48,[]),(12,3,213,[0,0,0,0,0,0,0,0]),(12,4,595,[0,17,0,79,0,7,19,0,7,0]),(12,5,74,[]),(13,4,51,[]),
(14,3,72,[]),(14,4,40,[]),(14,5,62,[]),(15,3,46,[]),(15,4,33,[]),(15,5,120,[]),
(16,4,51,[]),(17,4,233,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(18,4,53,[]),(18,5,58,[]),(19,5,40,[]),(20,4,38,[]),(20,5,26,[]),(21,4,28,[]),
(21,5,26,[]),(22,4,40,[]),(22,5,43,[]),(23,4,53,[]),(23,5,40,[]),(24,4,42,[]),
(25,4,51,[]),(25,5,46,[]),(26,4,33,[]),(26,5,43,[]),(28,4,54,[]),(29,4,28,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x200000020000000000008000060000600000000000000000000000 [
checkedPack [
(9,3,6798,[0,283,5,0,0,0,5,0,523,19,0,0,0]),(9,4,22,[]),(10,3,33,[]),(10,4,28,[]),(11,3,22,[]),(13,3,36,[]),
(14,3,124,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x800000000000008000000000000000000000000060000000000018000000000000000000000060000000000600000000000000000001800000000600000000000000001800000018000000100000070000018000004000070000600000000000000000000000 [
checkedPack [
(9,3,216,[0,0,0,0,0,0,0,0]),(9,4,407,[11,37,233,0,13,17,0,0,0]),(10,2,20,[]),(10,3,124,[]),(10,4,48,[]),(11,2,22,[]),
(12,3,33,[]),(12,4,26,[]),(13,2,20,[]),(13,3,28,[]),(13,4,48,[]),(14,2,30,[]),
(15,3,33,[]),(15,4,26,[]),(16,3,28,[]),(16,4,51,[]),(18,3,33,[]),(18,4,26,[]),
(19,3,28,[]),(19,4,48,[])] (by decide +kernel),
checkedPack [
(21,3,33,[]),(21,4,26,[]),(22,3,28,[]),(22,4,48,[]),(24,3,33,[]),(24,4,26,[]),
(25,3,28,[]),(25,4,48,[]),(27,3,33,[]),(28,3,28,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x40000000000000100000000000001000000000000040000000000000000000000001800000000000800000000006000000000060000000001000000000180000000000000000060000000180000001800000060000006800001a00001a000068000680000000000000000000000 [
checkedPack [
(9,1,226,[0,0,0,0,0,0,0,0]),(9,3,4663,[11,0,7,0,0,7,47,23,7,103,11,7,31]),(9,4,6373,[11,31,467,0,7,167,31,7,23,79,7,31,19]),(10,1,230,[0,0,0,0,0,0,0,0]),(10,3,271,[0,0,0,0,0,0,0,0,0]),(10,4,6682,[109,0,181,163,107,0,349,17,0,0,0,83,29]),
(11,1,43,[]),(11,3,530,[7,17,0,7,19,0,7,29,0,0]),(11,4,506,[7,0,101,7,0,0,7,0,0]),(12,1,234,[0,0,0,0,0,0,0,0]),(12,3,91,[]),(12,4,48,[]),
(13,1,118,[]),(13,3,61,[])] (by decide +kernel),
checkedPack [
(13,4,51,[]),(14,3,33,[]),(14,4,172,[0,0,0,0,0,0,0,0]),(15,3,121,[]),(15,4,30,[]),(16,3,526,[11,0,7,307,59,7,83,0,0,0]),
(16,4,311,[0,0,0,0,0,0,0,0,0]),(17,3,36,[]),(17,4,85,[]),(19,3,125,[]),(19,4,89,[]),(20,4,85,[]),
(21,3,46,[]),(21,4,154,[0,0,0,0,0,0,0,0]),(22,3,47,[]),(22,4,30,[]),(23,3,62,[]),(24,3,43,[]),
(24,4,58,[]),(26,4,62,[])] (by decide +kernel),
checkedPack [
(27,4,30,[]),(28,4,62,[]),(29,4,30,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x200000020000008000009000064000440000000000000000000000 [
checkedPack [
(9,0,20,[]),(9,4,28,[]),(10,0,234,[0,0,0,0,0,0,0,0]),(10,3,30,[]),(10,4,13,[]),(11,0,33,[]),
(11,3,76,[]),(12,3,44,[]),(13,3,30,[]),(14,3,48,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x4000000000100000000000000000004000000004000000000000000900000024000000000000b0000030000400004c0000000000000000000000 [
checkedPack [
(9,0,222,[0,0,0,0,0,0,0,0]),(9,1,401,[331,5,283,29,0,5,0,0,0]),(9,4,1020,[229,23,5,0,19,0,5,0,97,29]),(10,4,33,[]),(11,0,26,[]),(11,1,307,[0,7,23,0,0,0,0,0,0]),
(12,0,30,[]),(12,1,62,[]),(12,3,33,[]),(14,0,26,[]),(14,3,20,[]),(15,0,30,[]),
(15,3,33,[]),(17,0,26,[]),(18,0,30,[]),(20,0,26,[]),(21,0,30,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x400000000004000000000100000000010000000004000000004000000080000000900000024000002c00000b0000130000cc0006c0000000000000000000000 [
checkedPack [
(9,0,313,[0,5,7,23,13,5,0,0,0]),(9,1,6745,[7,23,239,7,5,269,7,71,5,7,53,31,5]),(9,3,8415,[5,0,7,103,5,7,71,167,7,23,29,7,5,0]),(9,4,8733,[7,5,61,7,37,5,7,23,13,7,157,223,7,5]),(10,0,79,[]),(10,1,122,[]),
(10,4,109,[]),(10,5,89,[]),(11,0,59,[]),(11,1,125,[]),(11,4,69,[]),(12,0,60,[]),
(12,1,95,[]),(12,3,103,[]),(13,0,57,[]),(13,1,62,[]),(13,3,82,[]),(14,0,62,[]),
(14,3,920,[5,41,97,0,5,0,547,0,5,197]),(15,0,162,[0,0,0,0,0,0,0,0])] (by decide +kernel),
checkedPack [
(15,3,227,[0,0,0,0,0,0,0,0]),(16,3,33,[]),(17,0,38,[]),(18,0,38,[]),(19,0,67,[]),(20,0,26,[]),
(21,0,42,[]),(22,0,28,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x8000000080000002000000240000510000190000c40006c0000000000000000000000 [
checkedPack [
(9,0,33,[]),(9,1,28,[]),(9,3,186,[0,0,0,0,0,0,0,0]),(9,4,22,[]),(10,0,20,[]),(10,4,142,[0,0,0,0,0,0,0,0]),
(10,5,92,[]),(11,0,531,[0,5,239,0,0,5,13,0,0,0]),(11,3,36,[]),(11,4,43,[]),(12,0,48,[]),(12,4,13,[]),
(12,6,30,[]),(13,0,30,[]),(13,3,36,[]),(14,3,42,[]),(15,3,48,[]),(16,3,51,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled9_2 : ImpossibleSlice 9 2 :=
  solveGrid facts9_2 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts9_3 : List (SolvedCross 9 3) := [
groupProof (-4) 0x1000000400000c000030000300000000000000000000000 [
checkedPack [
(9,2,69,[]),(9,3,13,[]),(10,2,222,[0,0,0,0,0,0,0,0]),(10,3,321,[7,0,0,7,0,19,0,0,0]),(11,2,21,[]),(11,3,51,[]),
(12,2,78,[]),(13,2,69,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x10000100000000000000000000000 [
checkedPack [
(9,2,103,[]),(10,2,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x2000002000018000180000000000000000000000 [
checkedPack [
(9,1,1581,[0,5,373,0,0,5,83,0,0,5,89]),(9,2,6798,[0,283,5,0,0,0,5,0,523,19,0,0,0]),(10,1,48,[]),(10,2,321,[0,71,7,113,0,7,0,0,0]),(11,1,204,[0,0,0,0,0,0,0,0]),(12,1,81,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x1000014000140000000000000000000000 [
checkedPack [
(9,0,20,[]),(9,2,216,[0,0,0,0,0,0,0,0]),(10,0,234,[0,0,0,0,0,0,0,0]),(10,2,50,[]),(11,0,33,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x400000004000000000000018000006000000000018000180000000000000000000000 [
checkedPack [
(9,1,84,[]),(9,2,4663,[11,0,7,0,0,7,47,23,7,103,11,7,31]),(10,1,21,[]),(10,2,20,[]),(12,1,89,[]),(12,2,28,[]),
(13,1,21,[]),(13,2,20,[]),(15,2,28,[]),(16,2,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x10000006000006000018000080000000000000000000000 [
checkedPack [
(9,1,195,[0,0,0,0,0,0,0,0]),(10,1,246,[0,0,0,0,0,0,0,0]),(10,2,13,[]),(11,1,30,[]),(11,2,312,[13,263,5,0,0,0,0,0,0]),(12,1,102,[]),
(12,2,30,[]),(13,2,41,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x10000006000006000018000180000000000000000000000 [
checkedPack [
(9,1,30,[]),(9,2,13,[]),(10,1,245,[0,0,0,0,0,0,0,0]),(10,2,36,[]),(11,1,55,[]),(11,2,63,[]),
(12,1,58,[]),(12,2,28,[]),(13,2,59,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x400000004000000000000018000002000000000018000180000000000000000000000 [
checkedPack [
(9,1,160,[0,0,0,0,0,0,0,0]),(9,2,8415,[5,0,7,103,5,7,71,167,7,23,29,7,5,0]),(10,1,21,[]),(10,2,20,[]),(12,1,34,[]),(13,1,21,[]),
(13,2,20,[]),(15,2,28,[]),(16,2,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x4000001000005000014000140000000000000000000000 [
checkedPack [
(9,0,33,[]),(9,2,186,[0,0,0,0,0,0,0,0]),(10,0,20,[]),(10,2,63,[]),(11,0,531,[0,5,239,0,0,5,13,0,0,0]),(11,2,81,[]),
(12,0,48,[]),(13,0,30,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled9_3 : ImpossibleSlice 9 3 :=
  solveGrid facts9_3 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts9_4 : List (SolvedCross 9 4) := [
groupProof (-4) 0x4000006000018000180000000000000000000000 [
checkedPack [
(9,1,22,[]),(9,2,158,[0,0,0,0,0,0,0,0]),(10,1,70,[]),(10,2,77,[]),(11,1,24,[]),(11,2,53,[]),
(12,2,92,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x400000000001000000000010000000000400000000040000000010000000010000000040000000600000018000001800000700000700001c0001c0000000000000000000000 [
checkedPack [
(9,0,14,[]),(9,1,10475,[37,5,7,61,13,5,71,127,7,5,631,7,373,877]),(9,2,913,[61,7,13,31,7,5,29,7,31,5]),(10,0,113,[]),(10,1,22,[]),(10,2,235,[0,0,0,0,0,0,0,0]),
(11,0,39,[]),(11,1,694,[79,0,0,113,17,97,67,109,0,0]),(11,2,56,[]),(12,0,85,[]),(12,1,24,[]),(12,2,52,[]),
(13,1,59,[]),(13,2,507,[5,0,89,83,5,17,11,137,0]),(14,1,26,[]),(14,2,60,[]),(15,1,279,[0,0,0,0,0,0,0,0,0]),(15,2,39,[]),
(16,2,317,[0,0,0,0,0,0,0,0,0]),(17,2,122,[])] (by decide +kernel),
checkedPack [
(18,2,203,[0,0,0,0,0,0,0,0]),(19,2,234,[0,0,0,0,0,0,0,0]),(20,2,162,[0,0,0,0,0,0,0,0]),(21,2,95,[]),(22,2,60,[]),(23,2,63,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x400000000010000000000000000000400000000400000000000000050000001c0000008000005000007000008000140000000000000000000000 [
checkedPack [
(9,0,222,[0,0,0,0,0,0,0,0]),(9,2,22,[]),(10,1,168,[0,0,0,0,0,0,0,0]),(11,0,26,[]),(11,1,31,[]),(11,2,15,[]),
(12,0,30,[]),(12,2,22,[]),(13,1,60,[]),(14,0,26,[]),(14,1,31,[]),(14,2,15,[]),
(15,0,30,[]),(15,2,22,[]),(17,0,26,[]),(18,0,30,[]),(20,0,26,[]),(21,0,30,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x4000004000008000180000000000000000000000 [
checkedPack [
(9,1,130,[0,0,0,0,0,0,0,0]),(9,2,407,[11,37,233,0,13,17,0,0,0]),(10,1,31,[]),(11,2,57,[]),(12,2,38,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x100000000100000000000000004000000100000010000004000006000018000100000000000000000000000 [
checkedPack [
(9,2,6373,[11,31,467,0,7,167,31,7,23,79,7,31,19]),(10,1,57,[]),(10,2,250,[0,0,0,0,0,0,0,0]),(11,1,101,[]),(11,2,26,[]),(12,2,95,[]),
(13,2,28,[]),(14,2,727,[443,17,29,179,0,0,11,0,41,0]),(15,2,30,[]),(17,2,110,[]),(18,2,89,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x100000000100000000000000004000000100000000000004000006000008000100000000000000000000000 [
checkedPack [
(9,2,28,[]),(10,1,15,[]),(11,1,31,[]),(11,2,24,[]),(12,2,28,[]),(14,2,24,[]),
(15,2,28,[]),(17,2,24,[]),(18,2,28,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x4000004000018000180000000000000000000000 [
checkedPack [
(9,1,121,[]),(9,2,1020,[229,23,5,0,19,0,5,0,97,29]),(10,1,88,[]),(10,2,65,[]),(11,2,14,[]),(12,2,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x40000000000400000000010000000001000000000400000000400000000000000050000001c000001c00000700000700001c0001c0000000000000000000000 [
checkedPack [
(9,0,313,[0,5,7,23,13,5,0,0,0]),(9,1,17466,[53,7,5,61,7,37,5,7,23,13,7,157,223,7,5]),(9,2,8733,[7,5,61,7,37,5,7,23,13,7,157,223,7,5]),(10,0,79,[]),(10,1,39,[]),(10,2,866,[0,31,227,19,0,23,31,11,83,103]),
(11,0,59,[]),(11,1,89,[]),(11,2,115,[]),(12,0,60,[]),(12,1,31,[]),(12,2,60,[]),
(13,0,57,[]),(13,1,34,[]),(13,2,22,[]),(14,0,62,[]),(14,1,176,[0,0,0,0,0,0,0,0]),(14,2,97,[]),
(15,0,162,[0,0,0,0,0,0,0,0]),(15,2,24,[])] (by decide +kernel),
checkedPack [
(17,0,38,[]),(18,0,38,[]),(19,0,67,[]),(20,0,26,[]),(21,0,42,[]),(22,0,28,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x40000000000100000000000000000000040000000004000000000000000001000000004000000020000001800000140000030000060000140000c0000000000000000000000 [
checkedPack [
(9,0,235,[0,0,0,0,0,0,0,0]),(9,1,728,[7,0,0,7,17,0,7,109,0,0]),(10,0,22,[]),(10,2,122,[]),(11,1,22,[]),(11,2,24,[]),
(12,0,42,[]),(12,1,26,[]),(13,0,22,[]),(13,2,302,[0,0,0,0,0,0,0,0,0]),(14,1,22,[]),(14,2,24,[]),
(15,1,26,[]),(16,2,38,[]),(17,2,24,[]),(19,2,38,[]),(20,2,24,[]),(22,2,38,[]),
(23,2,24,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled9_4 : ImpossibleSlice 9 4 :=
  solveGrid facts9_4 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts10_0 : List (SolvedCross 10 0) := [
groupProof (-5) 0x8000000000000000000000000000 [
checkedPack [
(10,1,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x800000080000000000020000080000000000000000000000000000 [
checkedPack [
(10,5,165,[0,0,0,0,0,0,0,0]),(11,5,48,[]),(13,5,29,[]),(14,5,30,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x40000000000000000000000000000 [
checkedPack [
(10,4,39,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x40000000000000000000000000000 [
checkedPack [
(10,4,13,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x8000020000000000000000000000000000 [
checkedPack [
(10,3,49,[]),(11,3,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x4000010000000000000000000000000000 [
checkedPack [
(10,2,49,[]),(11,2,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x10000000000000000000000000000 [
checkedPack [
(10,2,13,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x8000000000000000000000000000 [
checkedPack [
(10,1,39,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x800000080000000000020000d8000000000000000000000000000 [
checkedPack [
(10,1,165,[0,0,0,0,0,0,0,0]),(10,2,13,[]),(10,4,13,[]),(10,5,165,[0,0,0,0,0,0,0,0]),(11,1,48,[]),(13,1,29,[]),
(14,1,30,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x36000078000000000000000000000000000 [
checkedPack [
(10,1,15,[]),(10,2,13,[]),(10,3,13,[]),(10,4,15,[]),(11,1,19,[]),(11,2,7,[]),
(11,4,7,[]),(11,5,19,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled10_0 : ImpossibleSlice 10 0 :=
  solveGrid facts10_0 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts10_1 : List (SolvedCross 10 1) := [
groupProof (-5) 0x80000000000008000000000000000000000002000000000008000000000080000000002400000000240000000004000000014000000060000000700000014000001c4000033000033000098000000000000000000000000000 [
checkedPack [
(10,1,0,[1,1]),(10,2,0,[1,1]),(10,5,18,[]),(11,0,0,[1,1]),(11,1,0,[1,1]),(11,4,48,[]),
(11,5,19,[]),(12,0,0,[1,1]),(12,1,0,[1,1]),(12,4,67,[]),(12,5,88,[]),(13,0,0,[1,1]),
(13,4,18,[]),(13,5,26,[]),(13,6,101,[]),(14,4,31,[]),(14,6,23,[]),(15,4,105,[]),
(15,5,136,[0,0,0,0,0,0,0,0]),(15,6,450,[37,179,0,97,19,0,0,0,0])] (by decide +kernel),
checkedPack [
(16,5,56,[]),(16,6,19,[]),(17,4,31,[]),(17,6,62,[]),(18,4,39,[]),(19,6,75,[]),
(19,9,23,[]),(20,6,23,[]),(20,9,22,[]),(21,9,23,[]),(22,9,22,[]),(23,9,23,[]),
(25,9,53,[]),(26,9,26,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 12 (by decide +kernel) (by decide +kernel))),
groupProof (-4) 0x4000000000040000000000000000000100000000000000000040000000120000000200000000000000800000010000200000c8000000000000000000000000000 [
checkedPack [
(10,1,0,[1,1]),(10,4,45,[]),(10,5,71,[]),(11,5,86,[]),(12,0,0,[1,1]),(13,5,81,[]),
(15,5,15,[]),(16,5,31,[]),(16,8,18,[]),(17,8,19,[]),(19,8,26,[]),(21,8,18,[]),
(22,8,19,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x8000000000000800000000000000000000000200000000000800000000008000000000600000000060000000020000000038000000060000000e00000030000001800000000000200000c4000000000000000000000000000 [
checkedPack [
(10,0,0,[1,1]),(10,4,51,[]),(10,5,26,[]),(11,5,54,[]),(13,5,23,[]),(13,6,18,[]),
(14,6,21,[]),(14,7,18,[]),(15,5,23,[]),(15,6,18,[]),(15,7,19,[]),(16,5,24,[]),
(16,6,21,[]),(17,5,39,[]),(17,6,24,[]),(17,7,19,[]),(18,7,22,[]),(19,5,23,[]),
(19,6,24,[]),(20,5,24,[])] (by decide +kernel),
checkedPack [
(20,6,23,[]),(21,5,51,[]),(22,5,26,[]),(23,5,39,[]),(25,5,23,[]),(26,5,24,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (-2) 0x280000000000a0000000000000000000028000000002800000000400000001e000000068000000380000016000001a00000100000380000e0000000000000000000000000000 [
checkedPack [
(10,3,57,[]),(10,4,18,[]),(10,5,51,[]),(11,3,52,[]),(11,4,43,[]),(11,5,78,[]),
(12,4,46,[]),(13,3,536,[11,17,443,0,0,31,41,0,0,0]),(13,5,54,[]),(13,6,52,[]),(14,3,23,[]),(14,4,22,[]),
(14,6,45,[]),(15,3,24,[]),(15,4,42,[]),(15,5,22,[]),(16,3,40,[]),(16,5,23,[]),
(16,6,23,[]),(17,3,26,[])] (by decide +kernel),
checkedPack [
(17,4,43,[]),(17,5,22,[]),(17,6,23,[]),(18,4,26,[]),(19,3,84,[]),(19,5,26,[]),
(20,3,23,[]),(20,5,27,[]),(22,3,52,[]),(22,5,23,[]),(23,3,23,[]),(23,5,51,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x2000000020000000800000080000000000020000040000000000000000000000000000 [
checkedPack [
(10,4,79,[]),(11,5,26,[]),(13,5,15,[]),(14,5,22,[]),(15,5,15,[]),(16,5,18,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x50000000000500000000014000000001400000000500000000200000002c0000003c000000f000000f0000034000000000070000000000000000000000000000 [
checkedPack [
(10,2,26,[]),(10,3,22,[]),(10,4,99,[]),(12,2,87,[]),(12,4,26,[]),(12,5,45,[]),
(13,2,23,[]),(13,3,88,[]),(13,4,27,[]),(13,5,23,[]),(14,2,24,[]),(14,3,18,[]),
(14,4,22,[]),(14,5,24,[]),(15,2,40,[]),(15,3,18,[]),(15,4,23,[]),(15,5,31,[]),
(16,2,26,[]),(16,3,84,[])] (by decide +kernel),
checkedPack [
(16,5,23,[]),(17,3,21,[]),(18,2,40,[]),(18,4,26,[]),(19,2,23,[]),(19,4,22,[]),
(20,2,24,[]),(20,4,22,[]),(21,2,40,[]),(21,4,23,[]),(22,2,26,[]),(22,4,42,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x80000000000080000000000000000000002000000000000000000000000000004000000006000000020000000380000002000000a0000008000018000000000000000000000000000000000 [
checkedPack [
(11,3,23,[]),(11,4,63,[]),(12,3,24,[]),(13,3,63,[]),(13,5,18,[]),(14,3,26,[]),
(15,3,57,[]),(15,4,18,[]),(15,5,19,[]),(16,5,18,[]),(17,3,23,[]),(17,4,18,[]),
(18,4,21,[]),(21,3,23,[]),(23,3,23,[]),(24,3,24,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x200000000020000000008000000008000000020000000000000001000000900000240000340000d0000000000000000000000000000 [
checkedPack [
(10,2,74,[]),(10,4,48,[]),(10,5,51,[]),(11,2,15,[]),(11,4,18,[]),(11,5,26,[]),
(12,2,15,[]),(12,5,18,[]),(13,2,31,[]),(13,5,19,[]),(14,2,23,[]),(16,5,56,[]),
(17,5,18,[]),(18,5,18,[]),(19,5,19,[]),(20,5,26,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x200000000000200000000000800000000008000000000000000000020000000001000000009000000025000000250000020c000019c0000320000370000d4000000000000000000000000000 [
checkedPack [
(10,0,39,[]),(10,2,63,[]),(10,4,15,[]),(10,5,26,[]),(11,0,40,[]),(11,1,19,[]),
(11,2,27,[]),(11,4,19,[]),(11,5,18,[]),(12,1,26,[]),(12,4,19,[]),(12,5,18,[]),
(13,0,145,[0,0,0,0,0,0,0,0]),(13,1,108,[]),(13,2,23,[]),(13,5,23,[]),(13,6,19,[]),(14,0,47,[]),
(14,1,22,[]),(14,7,18,[])] (by decide +kernel),
checkedPack [
(15,0,18,[]),(15,2,31,[]),(15,5,22,[]),(16,0,53,[]),(16,2,19,[]),(16,5,22,[]),
(17,2,27,[]),(17,5,23,[]),(18,2,19,[]),(19,5,23,[]),(21,5,45,[]),(22,5,22,[]),
(23,5,23,[]),(24,5,22,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (4) 0x800000000008000000000000000000020000000008000000000000000120000000a00000018400001440000300000050000f4000000000000000000000000000 [
checkedPack [
(10,0,165,[0,0,0,0,0,0,0,0]),(10,2,105,[]),(10,3,86,[]),(10,4,15,[]),(10,5,71,[]),(11,0,18,[]),
(11,2,12,[]),(12,4,15,[]),(12,5,40,[]),(13,0,31,[]),(13,4,18,[]),(13,6,18,[]),
(14,0,38,[]),(14,5,19,[]),(14,6,18,[]),(15,5,19,[]),(15,7,18,[]),(16,5,22,[]),
(16,8,18,[]),(18,5,22,[])] (by decide +kernel),
checkedPack [
(19,5,23,[]),(21,5,19,[]),(22,5,24,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x8000000000000800000000000000000000000200000000000800000000008000000000240000000024000000000400000049400000006000000670000015400000dc00002b00003f0000d8000000000000000000000000000 [
checkedPack [
(10,1,18,[]),(10,2,39,[]),(10,4,39,[]),(10,5,18,[]),(11,0,48,[]),(11,1,19,[]),
(11,2,131,[0,0,0,0,0,0,0,0]),(11,3,202,[0,0,0,0,0,0,0,0]),(11,4,202,[0,0,0,0,0,0,0,0]),(11,5,131,[0,0,0,0,0,0,0,0]),(12,0,67,[]),(12,1,88,[]),
(12,3,196,[0,0,0,0,0,0,0,0]),(12,5,196,[0,0,0,0,0,0,0,0]),(13,0,18,[]),(13,1,26,[]),(13,2,101,[]),(13,4,108,[]),
(13,5,108,[]),(14,0,31,[])] (by decide +kernel),
checkedPack [
(14,2,23,[]),(14,4,15,[]),(14,6,15,[]),(15,0,105,[]),(15,1,136,[0,0,0,0,0,0,0,0]),(15,2,450,[37,179,0,97,19,0,0,0,0]),
(15,5,23,[]),(15,6,23,[]),(16,1,56,[]),(16,2,19,[]),(17,0,31,[]),(17,2,62,[]),
(17,5,23,[]),(17,8,23,[]),(18,0,39,[]),(19,2,75,[]),(19,5,23,[]),(20,2,23,[]),
(20,5,22,[]),(21,5,23,[])] (by decide +kernel),
checkedPack [
(22,5,22,[]),(23,5,23,[]),(25,5,53,[]),(26,5,26,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled10_1 : ImpossibleSlice 10 1 :=
  solveGrid facts10_1 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts10_2 : List (SolvedCross 10 2) := [
groupProof (-5) 0x1000000001000000000000000048000001200000020000048000009000048000000000000000000000000000 [
checkedPack [
(10,1,0,[1,1]),(10,4,39,[]),(11,0,0,[1,1]),(11,3,14,[]),(12,3,21,[]),(12,6,33,[]),
(13,3,31,[]),(14,3,33,[]),(14,6,39,[]),(15,3,33,[]),(15,6,36,[]),(17,6,17,[]),
(18,6,33,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x8000000008000000048000000680000008000001a0000068000028000064000000000000000000000000000 [
checkedPack [
(10,0,0,[1,1]),(10,3,509,[61,0,0,181,47,13,0,67,0]),(10,4,21,[]),(11,3,26,[]),(11,5,479,[31,0,3,0,3,31,0,73,0]),(12,3,54,[]),
(12,5,221,[0,0,0,0,0,0,0,0]),(12,6,17,[]),(13,3,61,[]),(13,5,17,[]),(13,6,47,[]),(14,5,57,[]),
(15,3,54,[]),(15,5,50,[]),(15,6,81,[]),(16,3,75,[]),(16,6,21,[]),(17,5,39,[]),
(18,5,50,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x100000000000100000000000000000000004000000000000000000010000000004000000004000000018000000380000008000000600000300000180000e0000000000000000000000000000 [
checkedPack [
(10,3,21,[]),(10,4,29,[]),(10,5,19,[]),(11,3,26,[]),(11,4,48,[]),(12,4,25,[]),
(12,5,47,[]),(13,3,33,[]),(13,4,26,[]),(14,5,19,[]),(15,3,17,[]),(15,4,50,[]),
(15,5,49,[]),(16,3,33,[]),(16,4,29,[]),(17,4,48,[]),(18,4,25,[]),(19,4,26,[]),
(21,4,43,[]),(23,4,45,[])] (by decide +kernel),
checkedPack [
(24,4,25,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x8000000200000000000008000008000060000000000000000000000000000 [
checkedPack [
(10,3,133,[0,0,0,0,0,0,0,0]),(10,4,21,[]),(11,3,26,[]),(12,3,113,[]),(14,3,39,[]),(15,3,33,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x800000000002000000000000000000000800000000080000000000000000020000000080000000c00000070000006000000400001c000040000000000000000000000000000 [
checkedPack [
(10,4,35,[]),(11,2,21,[]),(11,3,87,[]),(11,4,19,[]),(12,2,23,[]),(13,3,54,[]),
(13,4,19,[]),(14,2,25,[]),(14,3,25,[]),(14,4,31,[]),(15,2,25,[]),(15,3,26,[]),
(16,3,25,[]),(17,3,26,[]),(19,3,45,[]),(20,3,29,[]),(22,3,25,[]),(23,3,26,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x80000000800000068000006800001200001a000008000000000000000000000000000 [
checkedPack [
(10,1,26,[]),(11,1,36,[]),(11,3,53,[]),(11,4,99,[]),(12,1,161,[0,0,0,0,0,0,0,0]),(12,4,25,[]),
(13,1,26,[]),(13,3,17,[]),(13,4,92,[]),(14,1,36,[]),(14,3,149,[0,0,0,0,0,0,0,0]),(14,4,17,[]),
(15,3,17,[]),(16,3,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x8000000200000020000009000009000044000000000000000000000000000 [
checkedPack [
(10,0,49,[]),(10,4,73,[]),(11,0,29,[]),(11,3,54,[]),(12,0,33,[]),(12,3,33,[]),
(13,3,17,[]),(14,3,17,[]),(15,3,36,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x80000000800000008000002800000000000200004c000000000000000000000000000 [
checkedPack [
(10,0,13,[]),(10,1,74,[]),(10,4,13,[]),(11,1,272,[0,0,0,0,0,0,0,0,0]),(13,1,102,[]),(13,3,208,[0,0,0,0,0,0,0,0]),
(14,1,19,[]),(15,3,21,[]),(16,3,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x80000000800000020000002000000a0000120000c8000000000000000000000000000 [
checkedPack [
(10,1,63,[]),(10,4,29,[]),(10,5,19,[]),(11,1,87,[]),(11,4,315,[0,0,23,31,0,0,0,0,0]),(12,1,57,[]),
(12,3,14,[]),(13,3,54,[]),(14,3,17,[]),(15,3,17,[]),(16,3,33,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x200000000200000000a0000000a00000008000002800005100003b00006c000000000000000000000000000 [
checkedPack [
(10,0,13,[]),(10,1,105,[]),(10,3,31,[]),(10,4,25,[]),(11,0,89,[]),(11,1,19,[]),
(11,3,20,[]),(11,4,19,[]),(11,5,65,[]),(12,0,17,[]),(12,4,13,[]),(12,6,17,[]),
(13,1,175,[0,0,0,0,0,0,0,0]),(13,3,99,[]),(14,1,74,[]),(15,1,26,[]),(15,3,21,[]),(16,1,88,[]),
(16,3,31,[]),(17,3,48,[])] (by decide +kernel),
checkedPack [
(18,3,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x200000000200000000000000009000000240000144000079000029000068000000000000000000000000000 [
checkedPack [
(10,1,39,[]),(10,3,81,[]),(10,4,81,[]),(11,0,14,[]),(11,3,195,[0,0,0,0,0,0,0,0]),(11,5,195,[0,0,0,0,0,0,0,0]),
(12,0,21,[]),(12,3,33,[]),(12,4,17,[]),(12,5,17,[]),(12,6,33,[]),(13,0,31,[]),
(13,4,231,[0,0,0,0,0,0,0,0]),(13,6,231,[0,0,0,0,0,0,0,0]),(14,0,33,[]),(14,3,39,[]),(15,0,33,[]),(15,3,36,[]),
(17,3,17,[]),(18,3,33,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled10_2 : ImpossibleSlice 10 2 :=
  solveGrid facts10_2 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts10_3 : List (SolvedCross 10 3) := [
groupProof (-5) 0x1000000014000000500000050000004000014000040000000000000000000000000000 [
checkedPack [
(10,4,81,[]),(11,2,14,[]),(11,4,472,[23,29,7,3,13,3,53,4339,0]),(12,2,21,[]),(13,2,31,[]),(13,4,50,[]),
(14,2,33,[]),(14,4,21,[]),(15,2,33,[]),(15,4,22,[]),(16,4,31,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x80000000800000010000003000000c00000c000030000000000000000000000000000 [
checkedPack [
(10,2,509,[61,0,0,181,47,13,0,67,0]),(10,3,21,[]),(11,2,22,[]),(11,3,45,[]),(12,2,22,[]),(12,3,81,[]),
(13,2,57,[]),(13,3,54,[]),(14,2,58,[]),(15,3,33,[]),(16,3,79,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x10000004000000000010000000000000000000000000000 [
checkedPack [
(10,2,21,[]),(12,2,27,[]),(13,2,50,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x4000000100000008000006000002000018000000000000000000000000000 [
checkedPack [
(10,1,57,[]),(10,2,133,[0,0,0,0,0,0,0,0]),(11,1,27,[]),(12,1,121,[]),(12,2,21,[]),(13,1,68,[]),
(14,2,29,[]),(15,2,33,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x100000010000001000005000014000000000000000000000000000 [
checkedPack [
(10,0,49,[]),(10,2,21,[]),(11,0,29,[]),(11,2,22,[]),(12,0,33,[]),(13,2,38,[]),
(14,2,33,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x18000006000000000018000000000000000000000000000 [
checkedPack [
(10,1,22,[]),(10,2,14,[]),(12,1,14,[]),(12,2,110,[]),(13,1,112,[]),(13,2,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x100000010000004000004000008000000000000000000000000000 [
checkedPack [
(10,1,22,[]),(11,2,29,[]),(12,2,27,[]),(13,2,31,[]),(14,2,29,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x10000004000004000010000000000000000000000000000 [
checkedPack [
(10,2,14,[]),(11,2,21,[]),(12,2,22,[]),(13,2,29,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x100000010000000000004000008000000000000000000000000000 [
checkedPack [
(10,1,12,[]),(11,2,57,[]),(13,2,62,[]),(14,2,33,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x180000018000006000006000018000000000000000000000000000 [
checkedPack [
(10,1,86,[]),(10,2,31,[]),(11,1,31,[]),(11,2,14,[]),(12,1,34,[]),(12,2,102,[]),
(13,1,37,[]),(13,2,63,[]),(14,1,30,[]),(14,2,29,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x400000005000000140000014000001000005000010000000000000000000000000000 [
checkedPack [
(10,2,81,[]),(11,0,14,[]),(11,2,472,[23,29,7,3,13,3,53,4339,0]),(12,0,21,[]),(13,0,31,[]),(13,2,50,[]),
(14,0,33,[]),(14,2,21,[]),(15,0,33,[]),(15,2,22,[]),(16,2,31,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled10_3 : ImpossibleSlice 10 3 :=
  solveGrid facts10_3 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts10_4 : List (SolvedCross 10 4) := [
groupProof (-5) 0x8000000008000000000000000200000018000001800000600000e000030000000000000000000000000000 [
checkedPack [
(10,2,39,[]),(10,3,81,[]),(11,1,48,[]),(11,2,790,[7,3,19,3,13,53,7,3,59,0]),(11,3,48,[]),(12,1,67,[]),
(12,2,25,[]),(13,1,18,[]),(13,2,455,[263,107,17,0,0,23,151,0,0]),(14,1,31,[]),(14,2,27,[]),(15,1,105,[]),
(17,1,31,[]),(18,1,39,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x2000002000018000000000000000000000000000 [
checkedPack [
(10,1,45,[]),(10,2,21,[]),(11,1,301,[137,0,23,0,0,0,0,0,0]),(12,1,25,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x10000000100000004000000c00000200000300001c000000000000000000000000000 [
checkedPack [
(10,0,39,[]),(10,1,51,[]),(10,2,29,[]),(11,0,40,[]),(11,1,91,[]),(12,1,25,[]),
(13,0,145,[0,0,0,0,0,0,0,0]),(13,1,72,[]),(14,0,47,[]),(15,0,18,[]),(16,0,53,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x200000008000000000000200000200001c000000000000000000000000000 [
checkedPack [
(10,0,13,[]),(10,1,18,[]),(10,2,21,[]),(11,1,196,[0,0,0,0,0,0,0,0]),(12,1,51,[]),(14,1,40,[]),
(15,1,27,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x400000004000000000000010000000000006000018000000000000000000000000000 [
checkedPack [
(10,1,79,[]),(10,2,35,[]),(11,1,13,[]),(11,2,29,[]),(13,2,31,[]),(15,2,33,[]),
(16,2,31,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x80000000080000000000000002000000080000008000006000006000008000000000000000000000000000 [
checkedPack [
(10,1,99,[]),(11,1,28,[]),(11,2,42,[]),(12,1,29,[]),(12,2,13,[]),(13,1,40,[]),
(14,1,73,[]),(15,1,42,[]),(17,1,67,[]),(18,1,48,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x100000010000000000006000018000000000000000000000000000 [
checkedPack [
(10,1,15,[]),(10,2,73,[]),(11,1,13,[]),(11,2,42,[]),(13,2,17,[]),(14,2,33,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x80000000080000000200000002000000080000008000006000006000018000000000000000000000000000 [
checkedPack [
(10,1,48,[]),(10,2,13,[]),(11,1,60,[]),(11,2,29,[]),(12,1,28,[]),(12,2,15,[]),
(13,1,29,[]),(14,1,67,[]),(15,1,28,[]),(16,1,29,[]),(17,1,42,[]),(18,1,40,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x400000004000000100000010000004000002000018000000000000000000000000000 [
checkedPack [
(10,1,15,[]),(10,2,29,[]),(11,1,28,[]),(12,2,29,[]),(13,2,143,[0,0,0,0,0,0,0,0]),(14,2,31,[]),
(15,2,39,[]),(16,2,29,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x2000000080000008000003000003000014000000000000000000000000000 [
checkedPack [
(10,0,13,[]),(10,2,25,[]),(11,0,89,[]),(11,1,90,[]),(12,0,17,[]),(12,1,48,[]),
(13,1,18,[]),(14,1,99,[]),(15,1,104,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x400000000400000000000000010000000c000000c000003000007000018000000000000000000000000000 [
checkedPack [
(10,1,39,[]),(10,2,81,[]),(11,0,48,[]),(11,1,790,[7,3,19,3,13,53,7,3,59,0]),(11,2,48,[]),(12,0,67,[]),
(12,1,25,[]),(13,0,18,[]),(13,1,455,[263,107,17,0,0,23,151,0,0]),(14,0,31,[]),(14,1,27,[]),(15,0,105,[]),
(17,0,31,[]),(18,0,39,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled10_4 : ImpossibleSlice 10 4 :=
  solveGrid facts10_4 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts10_5 : List (SolvedCross 10 5) := [
groupProof (-5) 0x2000002000008000000000000000000000000000 [
checkedPack [
(10,1,18,[]),(11,1,20,[]),(12,1,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x20000000008000000008000000020000000600000014000001c00000600000700000c000000000000000000000000000 [
checkedPack [
(10,0,165,[0,0,0,0,0,0,0,0]),(10,1,71,[]),(11,0,18,[]),(11,1,41,[]),(11,2,180,[0,0,0,0,0,0,0,0]),(12,1,23,[]),
(12,2,25,[]),(13,0,31,[]),(13,1,145,[0,0,0,0,0,0,0,0]),(13,2,17,[]),(14,0,38,[]),(14,2,120,[]),
(15,1,20,[]),(15,2,65,[]),(16,1,27,[]),(17,1,43,[]),(18,1,23,[]),(19,1,39,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x400000004000000100000010000002000006000018000000000000000000000000000 [
checkedPack [
(10,1,26,[]),(10,2,19,[]),(11,1,27,[]),(11,2,35,[]),(12,1,60,[]),(13,2,31,[]),
(14,2,23,[]),(15,2,33,[]),(16,2,19,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x2000008000000000000000000000000000 [
checkedPack [
(10,1,51,[]),(11,1,31,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x8000000000000000000000000000 [
checkedPack [
(10,1,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x2000008000000000000000000000000000 [
checkedPack [
(10,1,12,[]),(11,1,27,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x8000000000000000000000000000 [
checkedPack [
(10,1,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x2000008000000000000000000000000000 [
checkedPack [
(10,1,51,[]),(11,1,31,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x400000004000000100000010000002000006000018000000000000000000000000000 [
checkedPack [
(10,1,26,[]),(10,2,19,[]),(11,1,27,[]),(11,2,35,[]),(12,1,60,[]),(13,2,31,[]),
(14,2,23,[]),(15,2,33,[]),(16,2,19,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x20000000008000000008000000020000000600000014000001c00000600000700000c000000000000000000000000000 [
checkedPack [
(10,0,165,[0,0,0,0,0,0,0,0]),(10,1,71,[]),(11,0,18,[]),(11,1,41,[]),(11,2,180,[0,0,0,0,0,0,0,0]),(12,1,23,[]),
(12,2,25,[]),(13,0,31,[]),(13,1,145,[0,0,0,0,0,0,0,0]),(13,2,17,[]),(14,0,38,[]),(14,2,120,[]),
(15,1,20,[]),(15,2,65,[]),(16,1,27,[]),(17,1,43,[]),(18,1,23,[]),(19,1,39,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x2000002000008000000000000000000000000000 [
checkedPack [
(10,1,18,[]),(11,1,20,[]),(12,1,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled10_5 : ImpossibleSlice 10 5 :=
  solveGrid facts10_5 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts11_0 : List (SolvedCross 11 0) := [
groupProof (-5) 0x1000000000000000000000000000000000000000 [
checkedPack [
(12,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x20000000800000000000020000020000000000000000000000000000000000 [
checkedPack [
(11,5,60,[]),(12,5,14,[]),(14,5,31,[]),(15,5,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x8000000000000000000000000000000000 [
checkedPack [
(11,3,36,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x4000000000000000000000000000000000 [
checkedPack [
(11,2,36,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x2000000080000000000002000002000000000000000000000000000000000 [
checkedPack [
(11,1,60,[]),(12,1,14,[]),(14,1,31,[]),(15,1,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x36000000000000000000000000000000000 [
checkedPack [
(11,1,20,[]),(11,2,7,[]),(11,4,7,[]),(11,5,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled11_0 : ImpossibleSlice 11 0 :=
  solveGrid facts11_0 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts11_1 : List (SolvedCross 11 1) := [
groupProof (-5) 0x200000000000008000000000000000000000000240000000000060000000000880000000009000000000220000000024000000009800000001800000006000000060000001800000100000060000021000000000000000000000000000000000 [
checkedPack [
(11,0,0,[1,1]),(11,5,51,[]),(12,5,25,[]),(12,6,24,[]),(13,6,81,[]),(14,5,20,[]),
(14,6,56,[]),(15,5,25,[]),(15,6,27,[]),(16,5,31,[]),(16,6,46,[]),(17,5,23,[]),
(17,6,46,[]),(18,5,31,[]),(18,6,30,[]),(18,9,24,[]),(19,6,75,[]),(19,9,22,[]),
(20,5,20,[]),(20,9,22,[])] (by decide +kernel),
checkedPack [
(21,6,20,[]),(21,9,23,[]),(22,5,20,[]),(22,9,24,[]),(23,5,23,[]),(23,6,20,[]),
(24,6,36,[]),(24,9,27,[]),(26,9,22,[]),(27,9,23,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x4000000000000400000000000000000000000120000000000080000000004000000000120000000010000000004800000004800000002000000020000000800000000000021000021000000000000000000000000000000000 [
checkedPack [
(11,0,0,[1,1]),(11,5,607,[0,23,131,443,0,61,79,0,353,0]),(12,0,0,[1,1]),(12,5,22,[]),(14,5,24,[]),(15,5,25,[]),
(16,5,22,[]),(17,5,80,[]),(17,8,20,[]),(18,5,24,[]),(18,8,22,[]),(19,8,22,[]),
(20,5,41,[]),(20,8,27,[]),(21,8,25,[]),(22,5,22,[]),(23,5,36,[]),(23,8,20,[]),
(25,8,20,[]),(26,8,53,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x10000000010000000080000000c0000001800000180000000000020000000000000000000000000000000000 [
checkedPack [
(11,5,97,[]),(13,5,60,[]),(13,6,25,[]),(14,5,31,[]),(14,6,89,[]),(15,6,19,[]),
(15,7,27,[]),(16,7,19,[]),(17,6,24,[]),(18,6,19,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x1000000000000004000000000000000000000000001000000000000100000000000008000000000048000000000100000000001200000000048000000004000000001200000000200000000800000008000001a000001e0000058000028000000000000000000000000000000000 [
checkedPack [
(11,3,55,[]),(11,5,89,[]),(12,3,60,[]),(12,4,23,[]),(12,6,36,[]),(13,3,30,[]),
(13,4,31,[]),(13,5,23,[]),(13,6,85,[]),(14,3,120,[]),(14,5,24,[]),(14,6,60,[]),
(15,3,75,[]),(16,3,36,[]),(17,3,50,[]),(18,3,51,[]),(18,6,25,[]),(19,6,27,[]),
(20,3,43,[]),(20,6,27,[])] (by decide +kernel),
checkedPack [
(21,3,24,[]),(21,6,28,[]),(22,6,30,[]),(23,3,43,[]),(23,6,30,[]),(24,3,24,[]),
(25,6,25,[]),(26,6,58,[]),(28,6,25,[]),(29,6,36,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x800000080000020000020000000000000000000000000000000000 [
checkedPack [
(11,5,251,[0,0,0,0,0,0,0,0]),(12,5,19,[]),(13,5,22,[]),(14,5,23,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x20000000000000200000000000008000000000000800000000000200000000000040000000000100000000009000000000240000000004000000008000000009000000004000000240000009000000d000003c000038000000000000000000000000000000000 [
checkedPack [
(11,3,27,[]),(11,4,73,[]),(11,5,201,[0,0,0,0,0,0,0,0]),(12,2,153,[0,0,0,0,0,0,0,0]),(12,3,28,[]),(12,4,27,[]),
(12,5,258,[0,0,0,0,0,0,0,0,0]),(13,2,24,[]),(13,4,28,[]),(13,5,36,[]),(14,2,25,[]),(14,5,55,[]),
(15,2,75,[]),(15,5,59,[]),(16,2,27,[]),(17,2,43,[]),(17,5,25,[]),(18,5,41,[]),
(19,2,30,[]),(20,2,24,[])] (by decide +kernel),
checkedPack [
(20,5,25,[]),(21,2,25,[]),(21,5,41,[]),(22,2,48,[]),(23,2,27,[]),(24,5,25,[]),
(25,5,27,[]),(26,5,27,[]),(27,5,28,[]),(28,5,30,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x10000000100000008000000c0000008000028000000000000000000000000000000000 [
checkedPack [
(11,3,118,[]),(11,5,20,[]),(12,3,59,[]),(13,4,19,[]),(13,5,19,[]),(14,5,19,[]),
(15,4,91,[]),(16,4,19,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x20000000000020000000000080000000000900000000024000000000400000000100000000900000002000000000000000900000090000040000034000000000000000000000000000000000 [
checkedPack [
(11,2,49,[]),(11,4,19,[]),(11,5,61,[]),(12,6,36,[]),(13,2,58,[]),(13,5,20,[]),
(14,2,62,[]),(14,5,27,[]),(16,5,20,[]),(17,2,24,[]),(17,5,60,[]),(18,2,22,[]),
(19,2,22,[]),(20,2,24,[]),(20,5,20,[]),(21,2,24,[]),(21,5,22,[]),(22,5,22,[]),
(23,5,27,[]),(24,5,25,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x80000000000020000000000020000000000090000000000180000000026000000000600000000880000000100000002200000026000000180000198000036000036000000000000000000000000000000000 [
checkedPack [
(11,1,20,[]),(11,2,334,[5,3,31,17,5,3,0,0,0]),(11,4,101,[]),(11,5,84,[]),(12,1,181,[0,0,0,0,0,0,0,0]),(12,2,30,[]),
(12,4,34,[]),(12,5,19,[]),(13,1,25,[]),(13,2,24,[]),(13,5,145,[0,0,0,0,0,0,0,0]),(13,6,19,[]),
(14,1,23,[]),(14,2,36,[]),(15,1,41,[]),(15,2,152,[0,0,0,0,0,0,0,0]),(15,5,22,[]),(16,1,25,[]),
(16,5,23,[]),(17,2,20,[])] (by decide +kernel),
checkedPack [
(18,1,20,[]),(18,5,23,[]),(19,1,31,[]),(19,2,20,[]),(20,1,41,[]),(20,2,54,[]),
(20,5,22,[]),(21,1,23,[]),(21,2,24,[]),(22,2,54,[]),(22,5,22,[]),(23,5,23,[]),
(24,5,22,[]),(25,5,23,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x400000000010000000000000000000400000008400000021000000010000018400001c400003100002d000000000000000000000000000000000 [
checkedPack [
(11,0,60,[]),(11,2,20,[]),(11,3,98,[]),(11,5,370,[31079,6199,29,30491,29819,17,107,0,0]),(12,0,48,[]),(12,4,19,[]),
(12,5,10,[]),(13,0,51,[]),(13,4,19,[]),(13,5,20,[]),(13,6,34,[]),(14,0,28,[]),
(14,5,20,[]),(14,6,41,[]),(15,0,57,[]),(16,0,28,[]),(16,5,22,[]),(17,0,41,[]),
(17,5,22,[]),(18,0,30,[])] (by decide +kernel),
checkedPack [
(20,0,20,[]),(21,0,41,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x4000000000040000000000000000000100000008840000000840000000000000061000001c400000c000004d00003d000000000000000000000000000000000 [
checkedPack [
(11,0,20,[]),(11,2,70,[]),(11,3,23,[]),(11,4,97,[]),(11,5,1286,[0,0,17,0,0,23,449,139,0,13,0]),(12,0,36,[]),
(12,2,13,[]),(12,3,36,[]),(12,6,24,[]),(13,4,19,[]),(13,5,41,[]),(14,0,20,[]),
(14,4,19,[]),(14,5,22,[]),(14,6,48,[]),(15,0,36,[]),(15,5,20,[]),(15,6,23,[]),
(17,0,20,[]),(17,5,22,[])] (by decide +kernel),
checkedPack [
(18,0,28,[]),(18,5,22,[]),(18,9,24,[]),(19,0,28,[]),(21,0,20,[]),(22,0,28,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled11_1 : ImpossibleSlice 11 1 :=
  solveGrid facts11_1 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts11_2 : List (SolvedCross 11 2) := [
groupProof (-5) 0x800000008000001200000120000009000009000000000000000000000000000000000 [
checkedPack [
(11,0,0,[1,1]),(11,3,15,[]),(12,0,0,[1,1]),(12,3,27,[]),(13,3,38,[]),(13,6,20,[]),
(14,3,48,[]),(14,6,60,[]),(15,3,26,[]),(16,3,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x2000000028000000200000012000001a0000008000028000000000000000000000000000000000 [
checkedPack [
(11,3,51,[]),(11,5,51,[]),(12,3,27,[]),(13,3,28,[]),(13,5,51,[]),(13,6,24,[]),
(14,3,29,[]),(14,6,50,[]),(15,5,15,[]),(16,3,28,[]),(16,5,119,[]),(17,3,29,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x800000000800000000000000020000000000000080000030000038000000000000000000000000000000000 [
checkedPack [
(11,3,26,[]),(11,4,22,[]),(11,5,60,[]),(12,4,26,[]),(12,5,421,[0,79,0,13,0,0,0,0,0]),(13,5,26,[]),
(15,5,28,[]),(17,5,54,[]),(18,5,24,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x8000000000000000000000000000000000 [
checkedPack [
(11,3,27,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x400000001000000000000000400000040000000000018000000000000000000000000000000000 [
checkedPack [
(11,3,22,[]),(11,4,24,[]),(13,4,24,[]),(14,4,27,[]),(16,4,27,[]),(17,4,28,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x200000028000002800001a00001a000000000000000000000000000000000 [
checkedPack [
(11,1,22,[]),(11,3,15,[]),(11,4,154,[0,0,0,0,0,0,0,0]),(12,1,60,[]),(12,3,57,[]),(12,4,155,[0,0,0,0,0,0,0,0]),
(13,1,27,[]),(13,3,15,[]),(14,1,28,[]),(14,3,80,[]),(15,1,29,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x4000001000009000000000000000000000000000000000 [
checkedPack [
(11,0,36,[]),(11,3,150,[0,0,0,0,0,0,0,0]),(12,0,22,[]),(13,0,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x2000000000020000000000000000000080000000000000000000000000000000000800000008000002800000800000a000000000000000000000000000000000 [
checkedPack [
(11,1,49,[]),(11,3,22,[]),(12,3,48,[]),(13,1,15,[]),(13,3,96,[]),(14,1,35,[]),
(15,3,21,[]),(19,3,21,[]),(21,3,21,[]),(22,3,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x200000000800000008000000200000028000002000012000000000000000000000000000000000 [
checkedPack [
(11,1,334,[5,3,31,17,5,3,0,0,0]),(11,4,169,[0,0,0,0,0,0,0,0]),(12,1,20,[]),(13,1,21,[]),(13,3,15,[]),(14,3,20,[]),
(15,3,21,[]),(16,3,22,[]),(17,3,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x20000000020000000080000000800000008000002800001200003a000000000000000000000000000000000 [
checkedPack [
(11,1,20,[]),(11,3,15,[]),(11,4,729,[3221,17,59,60611,5449,11719,37,23,39779,0]),(11,5,404,[17,353,0,0,37,0,0,0,0]),(12,1,21,[]),(12,4,15,[]),
(13,1,154,[0,0,0,0,0,0,0,0]),(13,3,15,[]),(14,1,69,[]),(15,3,15,[]),(16,3,20,[]),(17,3,21,[]),
(18,3,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x20000000000008000000000000000000000020000000000200000000000000000000800000000200000000280000000a0000000800000028000016800003a00002a000000000000000000000000000000000 [
checkedPack [
(11,1,70,[]),(11,3,22,[]),(11,5,162,[0,0,0,0,0,0,0,0]),(12,1,74,[]),(12,3,198,[0,0,0,0,0,0,0,0]),(12,4,42,[]),
(12,5,57,[]),(13,1,80,[]),(13,3,100,[]),(13,4,26,[]),(13,6,81,[]),(14,1,102,[]),
(14,3,116,[]),(15,3,48,[]),(16,1,15,[]),(16,3,27,[]),(17,1,67,[]),(17,3,28,[]),
(18,3,46,[]),(19,3,111,[])] (by decide +kernel),
checkedPack [
(21,3,21,[]),(22,3,22,[]),(24,3,21,[]),(25,3,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled11_2 : ImpossibleSlice 11 2 :=
  solveGrid facts11_2 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts11_3 : List (SolvedCross 11 3) := [
groupProof (-5) 0x400000001400000004000000500000050000014000014000000000000000000000000000000000 [
checkedPack [
(11,2,15,[]),(11,4,22,[]),(12,2,27,[]),(12,4,23,[]),(13,2,38,[]),(13,4,51,[]),
(14,2,48,[]),(14,4,37,[]),(15,2,26,[]),(16,2,20,[]),(16,4,60,[]),(17,4,125,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x20000000080000000400000030000003000000c000004000000000000000000000000000000000 [
checkedPack [
(11,2,51,[]),(12,2,23,[]),(12,3,78,[]),(13,2,56,[]),(13,3,75,[]),(14,2,60,[]),
(14,3,30,[]),(15,2,26,[]),(16,3,53,[]),(17,3,36,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x100000010000000000004000000000000000000000000000000000 [
checkedPack [
(11,2,26,[]),(13,2,56,[]),(14,2,30,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x400000004000000080000018000002000006000000000000000000000000000000000 [
checkedPack [
(11,1,55,[]),(11,2,27,[]),(12,1,23,[]),(13,1,159,[0,0,0,0,0,0,0,0]),(13,2,22,[]),(14,1,312,[0,0,0,0,0,0,0,0,0]),
(15,2,48,[]),(16,2,26,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x4000000100000004000005000005000000000000000000000000000000000 [
checkedPack [
(11,0,36,[]),(11,2,22,[]),(12,0,22,[]),(12,2,23,[]),(13,0,20,[]),(14,2,37,[]),
(15,2,26,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x400000004000000080000018000004000002000000000000000000000000000000000 [
checkedPack [
(11,1,27,[]),(12,2,55,[]),(13,1,15,[]),(13,2,17,[]),(14,1,39,[]),(15,2,36,[]),
(16,2,17,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x400000004000000180000018000002000006000000000000000000000000000000000 [
checkedPack [
(11,1,118,[]),(11,2,150,[0,0,0,0,0,0,0,0]),(12,1,26,[]),(13,1,26,[]),(13,2,20,[]),(14,1,347,[0,0,0,0,0,0,0,0,0]),
(14,2,36,[]),(15,2,39,[]),(16,2,71,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x100000010000004000004000000000000000000000000000000000 [
checkedPack [
(11,2,22,[]),(12,2,30,[]),(13,2,17,[]),(14,2,36,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x100000010000000000004000000000000000000000000000000000 [
checkedPack [
(11,2,14,[]),(13,2,14,[]),(14,2,17,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x100000000400000006000000180000018000002000002000000000000000000000000000000000 [
checkedPack [
(11,1,98,[]),(12,1,20,[]),(13,1,60,[]),(13,2,20,[]),(14,1,55,[]),(14,2,36,[]),
(15,1,20,[]),(15,2,36,[]),(16,2,20,[]),(17,2,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x100000000100000000600000006000000080000018000006000006000000000000000000000000000000000 [
checkedPack [
(11,1,23,[]),(11,2,22,[]),(12,1,69,[]),(12,2,77,[]),(13,1,48,[]),(13,2,198,[0,0,0,0,0,0,0,0]),
(14,1,23,[]),(15,1,27,[]),(15,2,68,[]),(16,1,37,[]),(16,2,17,[]),(17,2,39,[]),
(18,2,41,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled11_3 : ImpossibleSlice 11 3 :=
  solveGrid facts11_3 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts11_4 : List (SolvedCross 11 4) := [
groupProof (-5) 0x8000000000008000000000020000000000200000000008000000000800000000200000000200000000800000008000000200000020000008000000000000000000000000000000000000000 [
checkedPack [
(12,3,24,[]),(13,3,24,[]),(14,3,25,[]),(15,3,50,[]),(16,3,52,[]),(17,3,127,[]),
(18,3,30,[]),(19,3,30,[]),(20,3,38,[]),(21,3,38,[]),(22,3,48,[]),(23,3,59,[]),
(24,3,43,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x4000000000010000000000000000000004000000000400000000100000000100000000400000004000000100000010000004000000000000000000000000000000000000000 [
checkedPack [
(12,2,52,[]),(13,2,24,[]),(14,2,25,[]),(15,2,38,[]),(16,2,38,[]),(17,2,43,[]),
(18,2,159,[0,0,0,0,0,0,0,0]),(19,2,30,[]),(20,2,43,[]),(22,2,38,[]),(23,2,24,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x100000000100000000000000004000000000000010000004000004000000000000000000000000000000000 [
checkedPack [
(11,2,24,[]),(12,2,25,[]),(13,2,22,[]),(15,2,24,[]),(17,2,43,[]),(18,2,19,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x4000000000400000000000000000100000000400000004000000180000018000004000006000000000000000000000000000000000 [
checkedPack [
(11,1,73,[]),(11,2,154,[0,0,0,0,0,0,0,0]),(12,2,76,[]),(13,1,25,[]),(13,2,24,[]),(14,1,38,[]),
(14,2,78,[]),(15,2,44,[]),(16,2,42,[]),(17,2,40,[]),(19,2,30,[]),(20,2,42,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x8000002000000000000000000000000000000000000000 [
checkedPack [
(12,1,31,[]),(13,1,18,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x8000002000002000000000000000000000000000000000 [
checkedPack [
(11,1,19,[]),(12,1,31,[]),(13,1,66,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x4000000000400000000100000000100000000400000000000000180000018000006000006000000000000000000000000000000000 [
checkedPack [
(11,1,101,[]),(11,2,169,[0,0,0,0,0,0,0,0]),(12,1,104,[]),(12,2,121,[]),(13,1,25,[]),(13,2,24,[]),
(14,1,38,[]),(14,2,99,[]),(16,2,42,[]),(17,2,40,[]),(18,2,44,[]),(19,2,30,[]),
(20,2,24,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x100000000100000000000000004000000000000010000004000004000000000000000000000000000000000 [
checkedPack [
(11,2,729,[3221,17,59,60611,5449,11719,37,23,39779,0]),(12,2,28,[]),(13,2,22,[]),(15,2,24,[]),(17,2,40,[]),(18,2,19,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x2000000000000000000000000000000000 [
checkedPack [
(11,1,97,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled11_4 : ImpossibleSlice 11 4 :=
  solveGrid facts11_4 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts11_5 : List (SolvedCross 11 5) := [
groupProof (-5) 0x8000002000002000000000000000000000000000000000 [
checkedPack [
(11,1,51,[]),(12,1,54,[]),(13,1,73,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x40000000001000000000000000000040000000040000000100000001000000040000014000005000007000000000000000000000000000000000 [
checkedPack [
(11,0,60,[]),(11,1,607,[0,23,131,443,0,61,79,0,353,0]),(11,2,51,[]),(12,0,48,[]),(12,2,30,[]),(13,0,51,[]),
(13,2,62,[]),(14,0,28,[]),(15,0,57,[]),(16,0,28,[]),(17,0,41,[]),(18,0,30,[]),
(20,0,20,[]),(21,0,41,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x2000000080000008000006000006000000000000000000000000000000000 [
checkedPack [
(11,1,97,[]),(11,2,60,[]),(12,1,219,[0,0,0,0,0,0,0,0]),(12,2,76,[]),(13,1,57,[]),(14,1,28,[]),
(15,1,36,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x2000000080000000000002000002000000000000000000000000000000000 [
checkedPack [
(11,1,89,[]),(12,1,48,[]),(14,1,35,[]),(15,1,42,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x2000000000000000000000000000000000 [
checkedPack [
(11,1,251,[0,0,0,0,0,0,0,0])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x2000002000000000000000000000000000000000 [
checkedPack [
(11,1,201,[0,0,0,0,0,0,0,0]),(12,1,74,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x2000002000000000000000000000000000000000 [
checkedPack [
(11,1,20,[]),(12,1,96,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x2000000000000000000000000000000000 [
checkedPack [
(11,1,61,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x2000000080000008000002000002000000000000000000000000000000000 [
checkedPack [
(11,1,84,[]),(12,1,379,[0,5,0,0,0,0,0,0,0]),(13,1,61,[]),(14,1,99,[]),(15,1,28,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x2000000080000008000006000006000000000000000000000000000000000 [
checkedPack [
(11,1,370,[31079,6199,29,30491,29819,17,107,0,0]),(11,2,404,[17,353,0,0,37,0,0,0,0]),(12,1,61,[]),(12,2,97,[]),(13,1,71,[]),(14,1,36,[]),
(15,1,36,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x4000000000040000000000000000000100000000040000000040000000000000001000000040000010000007000007000000000000000000000000000000000 [
checkedPack [
(11,0,20,[]),(11,1,1286,[0,0,17,0,0,23,449,139,0,13,0]),(11,2,162,[0,0,0,0,0,0,0,0]),(12,0,36,[]),(12,1,20,[]),(12,2,15,[]),
(13,2,58,[]),(14,0,20,[]),(15,0,36,[]),(17,0,20,[]),(18,0,28,[]),(19,0,28,[]),
(21,0,20,[]),(22,0,28,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled11_5 : ImpossibleSlice 11 5 :=
  solveGrid facts11_5 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts12_0 : List (SolvedCross 12 0) := [
groupProof (-6) 0x2000000000000000000000000000000000000000 [
checkedPack [
(12,1,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x2000000020000000000000080000020000000000000000000000000000000000000000 [
checkedPack [
(12,5,49,[]),(13,5,15,[]),(15,5,24,[]),(16,5,18,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x200000002000000000000008000002000000000000000000000000000000000000000 [
checkedPack [
(12,1,49,[]),(13,1,15,[]),(15,1,24,[]),(16,1,18,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x36000000000000000000000000000000000000000 [
checkedPack [
(12,1,10,[]),(12,2,7,[]),(12,4,7,[]),(12,5,10,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled12_0 : ImpossibleSlice 12 0 :=
  solveGrid facts12_0 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts12_1 : List (SolvedCross 12 1) := [
groupProof (-6) 0x10000008c0000084000004000000000000000000000000000000000000000 [
checkedPack [
(12,2,0,[1,1]),(13,0,0,[1,1]),(13,5,49,[]),(14,0,0,[1,1]),(14,1,0,[1,1]),(14,5,57,[]),
(15,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel)))),
groupProof (-5) 0x20000000000000200000000000000000000000000900000000000040000000000000000000000900000000008000000000000000000024000000001800000000800000004000000060000000000000100000060000000000000000000000000000000000000000 [
checkedPack [
(12,5,88,[]),(12,6,21,[]),(13,6,25,[]),(15,5,28,[]),(15,6,21,[]),(16,6,25,[]),
(17,5,24,[]),(18,5,28,[]),(18,6,21,[]),(19,6,25,[]),(19,9,23,[]),(21,9,23,[]),
(22,6,21,[]),(22,9,24,[]),(24,6,21,[]),(25,6,25,[]),(25,9,28,[]),(27,9,23,[]),
(28,9,24,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x4000000004000000000000000020000000800000000000021000000000000000000000000000000000000000 [
checkedPack [
(12,0,0,[1,1]),(12,5,25,[]),(14,5,14,[]),(15,5,59,[]),(17,8,14,[]),(18,8,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0xc0000000c0000000800000180000040000000000000000000000000000000000000000 [
checkedPack [
(12,6,29,[]),(13,5,280,[0,0,0,0,0,0,0,0,0]),(13,6,25,[]),(14,5,24,[]),(15,6,51,[]),(15,7,34,[]),
(16,6,23,[]),(16,7,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x200000000000080000000000000000000000200000000002000000000000000000008000000002000000000000000048000000480000008000001e0000058000000000000000000000000000000000000000 [
checkedPack [
(12,3,96,[]),(12,4,14,[]),(12,6,49,[]),(13,3,25,[]),(13,4,24,[]),(13,5,11,[]),
(13,6,25,[]),(14,5,24,[]),(15,3,39,[]),(15,6,53,[]),(16,3,25,[]),(16,6,25,[]),
(18,3,39,[]),(19,3,25,[]),(21,3,39,[]),(22,3,25,[]),(24,3,39,[]),(25,3,25,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x800000080000020000000000000000000000000000000000000000 [
checkedPack [
(12,5,14,[]),(13,5,29,[]),(14,5,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x40000000000040000000000100000000001000000000040000000000000000001000000001000000004000000240000009000000d000003c000000000000000000000000000000000000000 [
checkedPack [
(12,2,39,[]),(12,3,29,[]),(12,4,14,[]),(12,5,369,[43,7,23,11,7,0,0,0,0]),(13,2,31,[]),(13,4,90,[]),
(13,5,29,[]),(14,2,69,[]),(14,5,53,[]),(15,2,39,[]),(15,5,31,[]),(16,2,51,[]),
(17,2,168,[0,0,0,0,0,0,0,0]),(18,2,74,[]),(20,2,63,[]),(21,2,25,[]),(22,2,26,[]),(23,2,58,[]),
(24,2,28,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0xc000000c0000008000000000000000000000000000000000000000 [
checkedPack [
(12,3,24,[]),(13,4,51,[]),(13,5,14,[]),(14,4,25,[]),(14,5,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x2000000020000000800000090000064000000000000000000000000000000000000000 [
checkedPack [
(12,2,104,[]),(12,5,20,[]),(12,6,49,[]),(13,2,20,[]),(13,5,14,[]),(14,5,14,[]),
(15,5,20,[]),(16,5,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x800000000000080000000000020000000000024000000000010000000000900000000004000000002000000000100000000800000002600000026000000180000198000074000000000000000000000000000000000000000 [
checkedPack [
(12,2,21,[]),(12,4,11,[]),(12,5,20,[]),(12,6,29,[]),(13,1,102,[]),(13,2,199,[0,0,0,0,0,0,0,0]),
(13,5,335,[0,0,0,0,0,0,0,0,0]),(13,6,20,[]),(14,1,26,[]),(14,2,69,[]),(15,1,34,[]),(15,2,39,[]),
(15,5,23,[]),(16,1,28,[]),(16,2,25,[]),(16,5,24,[]),(17,5,23,[]),(18,2,21,[]),
(19,5,39,[]),(20,2,21,[])] (by decide +kernel),
checkedPack [
(21,2,39,[]),(21,5,23,[]),(22,2,25,[]),(23,2,44,[]),(23,5,23,[]),(24,5,24,[]),
(25,5,23,[]),(26,5,24,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x8000000020000000800000008000001c0000031000000000000000000000000000000000000000 [
checkedPack [
(12,0,49,[]),(12,4,14,[]),(12,5,10,[]),(13,4,21,[]),(13,5,110,[]),(13,6,25,[]),
(14,5,24,[]),(15,7,29,[]),(16,5,23,[]),(17,5,23,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x800000000800000000000000060000001c000000c000004c000000000000000000000000000000000000000 [
checkedPack [
(12,2,23,[]),(12,3,24,[]),(12,6,21,[]),(13,4,28,[]),(13,5,11,[]),(14,4,21,[]),
(14,5,20,[]),(14,6,11,[]),(15,5,20,[]),(15,6,23,[]),(17,5,11,[]),(18,5,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x22000000004800000000000000006000000050000000c400001b400003c000000000000000000000000000000000000000 [
checkedPack [
(12,2,49,[]),(12,3,1274,[17,5,137,0,131,179,0,11,17,5,0]),(12,4,1274,[17,5,137,0,131,179,0,11,17,5,0]),(12,5,49,[]),(13,0,49,[]),(13,2,83,[]),
(13,3,90,[]),(13,5,90,[]),(13,6,83,[]),(14,0,57,[]),(14,4,83,[]),(14,5,83,[]),
(15,4,131,[0,0,0,0,0,0,0,0]),(15,6,131,[0,0,0,0,0,0,0,0]),(16,5,23,[]),(16,6,23,[]),(18,5,25,[]),(18,8,25,[]),
(19,5,23,[]),(19,9,23,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled12_1 : ImpossibleSlice 12 1 :=
  solveGrid facts12_1 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts12_2 : List (SolvedCross 12 2) := [
groupProof (-6) 0x8000000000000200000000000000000000000008000000000008000000000020000000000000000000008000000000a00000000280000000000000000a0000000a0000002800000084000022000000000000000000000000000000000000000 [
checkedPack [
(12,1,0,[1,1]),(12,5,49,[]),(13,0,0,[1,1]),(13,5,89,[]),(14,5,27,[]),(14,7,41,[]),
(15,5,28,[]),(15,7,456,[11,7,0,71,7,0,0,0,0]),(16,5,253,[0,0,0,0,0,0,0,0]),(16,7,455,[0,7,0,29,7,0,0,0,0]),(18,5,27,[]),(18,7,22,[]),
(19,5,28,[]),(19,7,30,[]),(20,7,51,[]),(22,7,22,[]),(23,7,49,[]),(24,7,28,[]),
(26,7,22,[]),(27,7,38,[])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 6 (by decide +kernel) (by decide +kernel))),
groupProof (-5) 0x1000000100000001000000000000000000000000000000000000000 [
checkedPack [
(12,0,0,[1,1]),(13,6,54,[]),(14,6,57,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x800000000000080000000000008000000000028000000000000000000000200000000028000000002000000000200000000a00000002000000008000001a00000180000008000000000000000000000000000000000000000 [
checkedPack [
(12,3,29,[]),(13,5,28,[]),(13,6,13,[]),(14,3,23,[]),(14,5,30,[]),(14,6,13,[]),
(15,3,30,[]),(16,5,31,[]),(17,3,23,[]),(17,5,30,[]),(18,3,30,[]),(19,5,38,[]),
(20,3,23,[]),(20,5,30,[]),(21,3,30,[]),(23,3,23,[]),(23,5,30,[]),(24,3,30,[]),
(25,5,25,[]),(26,5,30,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x2000000000800000000000000002000000000000000800000080000030000000000000000000000000000000000000000 [
checkedPack [
(12,4,13,[]),(12,5,25,[]),(13,5,52,[]),(14,5,27,[]),(16,5,25,[]),(18,5,27,[]),
(19,5,28,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x400000000400000000000000010000000400000000000010000000000000000000000000000000000000000 [
checkedPack [
(12,4,35,[]),(14,4,25,[]),(15,4,29,[]),(17,4,25,[]),(18,4,29,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x8000000000008000000000028000000000280000000002000000000a0000000008000000028000000020000000a00000028000002800001a000000000000000000000000000000000000000 [
checkedPack [
(12,1,39,[]),(12,3,184,[0,0,0,0,0,0,0,0]),(12,4,13,[]),(13,1,72,[]),(13,3,38,[]),(14,1,38,[]),
(14,3,41,[]),(15,1,39,[]),(15,3,111,[]),(16,1,122,[]),(17,1,38,[]),(17,3,52,[]),
(18,1,39,[]),(19,1,90,[]),(19,3,25,[]),(20,1,57,[]),(21,1,61,[]),(21,3,25,[]),
(22,1,52,[]),(22,3,28,[])] (by decide +kernel),
checkedPack [
(23,3,25,[]),(24,3,28,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x8000000000020000000000000000000008000000000000000000000000000000000000800000002000000280000020000002000000000000000000000000000000000000000 [
checkedPack [
(12,1,104,[]),(13,3,22,[]),(14,1,19,[]),(14,3,29,[]),(15,1,35,[]),(16,3,22,[]),
(20,3,22,[]),(22,3,22,[]),(23,3,29,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x80000000800000028000002800000a000000000000000000000000000000000000000 [
checkedPack [
(12,1,21,[]),(12,3,15,[]),(13,1,407,[47,29,11,5,257,71,0,0,0]),(13,3,15,[]),(14,1,19,[]),(14,3,39,[]),
(15,3,21,[]),(16,3,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x20000018000000000000000000000000000000000000000 [
checkedPack [
(12,3,37,[]),(12,4,13,[]),(13,3,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x20000000020000000020000000a00000020000014800003a000000000000000000000000000000000000000 [
checkedPack [
(12,1,23,[]),(12,3,15,[]),(12,4,23,[]),(12,5,25,[]),(13,1,15,[]),(13,4,9,[]),
(13,6,37,[]),(14,3,23,[]),(15,1,23,[]),(15,3,15,[]),(16,1,15,[]),(17,3,23,[]),
(18,3,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x8000000000000200000000000000000000000008000000000008000000000020000000000000000000008000000000a00000000280000000000000000a0000000a0000036800001e800002a000000000000000000000000000000000000000 [
checkedPack [
(12,1,49,[]),(12,3,91,[]),(12,5,91,[]),(13,1,89,[]),(13,3,292,[0,0,0,0,0,0,0,0,0]),(13,4,19,[]),
(13,5,19,[]),(13,6,292,[0,0,0,0,0,0,0,0,0]),(14,1,27,[]),(14,3,41,[]),(14,4,19,[]),(14,6,19,[]),
(14,7,41,[]),(15,1,28,[]),(15,3,456,[11,7,0,71,7,0,0,0,0]),(16,1,253,[0,0,0,0,0,0,0,0]),(16,3,455,[0,7,0,29,7,0,0,0,0]),(18,1,27,[]),
(18,3,22,[]),(19,1,28,[])] (by decide +kernel),
checkedPack [
(19,3,30,[]),(20,3,51,[]),(22,3,22,[]),(23,3,49,[]),(24,3,28,[]),(26,3,22,[]),
(27,3,38,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled12_2 : ImpossibleSlice 12 2 :=
  solveGrid facts12_2 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts12_3 : List (SolvedCross 12 3) := [
groupProof (-6) 0xc00000000c00000000000000030000000c00000000000030000000000000000000000000000000000000000 [
checkedPack [
(12,4,1274,[17,5,137,0,131,179,0,11,17,5,0]),(12,5,91,[]),(14,4,28,[]),(14,5,57,[]),(15,4,29,[]),(15,5,184,[0,0,0,0,0,0,0,0]),
(17,4,28,[]),(17,5,30,[]),(18,4,29,[]),(18,5,93,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-5) 0x10000000000000000000000000000000000000000 [
checkedPack [
(12,4,23,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x10000004000000000000000000000000000000000000000 [
checkedPack [
(12,2,29,[]),(13,2,29,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x2000000000000000000000000000000000000000 [
checkedPack [
(12,1,96,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x6000000180000000000006000000000000000000000000000000000000000 [
checkedPack [
(12,1,29,[]),(12,2,184,[0,0,0,0,0,0,0,0]),(14,1,28,[]),(14,2,30,[]),(15,1,29,[]),(15,2,93,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x2000000000000000000000000000000000000000 [
checkedPack [
(12,1,24,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x10000004000000000000000000000000000000000000000 [
checkedPack [
(12,2,21,[]),(13,2,48,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x4000000100000000000004000000000000000000000000000000000000000 [
checkedPack [
(12,2,15,[]),(14,2,15,[]),(15,2,37,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x100000010000004000000000000000000000000000000000000000 [
checkedPack [
(12,2,37,[]),(13,2,24,[]),(14,2,78,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x80000008000006000000000000000000000000000000000000000 [
checkedPack [
(12,1,24,[]),(12,2,15,[]),(13,1,48,[]),(14,1,36,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x180000000180000000000000006000000180000000000006000000000000000000000000000000000000000 [
checkedPack [
(12,1,1274,[17,5,137,0,131,179,0,11,17,5,0]),(12,2,91,[]),(14,1,28,[]),(14,2,57,[]),(15,1,29,[]),(15,2,184,[0,0,0,0,0,0,0,0]),
(17,1,28,[]),(17,2,30,[]),(18,1,29,[]),(18,2,93,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled12_3 : ImpossibleSlice 12 3 :=
  solveGrid facts12_3 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts12_4 : List (SolvedCross 12 4) := [
groupProof (-6) 0x800000008000000200000020000008000000000000000000000000000000000000000 [
checkedPack [
(12,3,1274,[17,5,137,0,131,179,0,11,17,5,0]),(13,3,88,[]),(14,3,26,[]),(15,3,31,[]),(16,3,198,[0,0,0,0,0,0,0,0])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-5) 0x8000000200000000000008000000000000000000000000000000000000000 [
checkedPack [
(12,3,23,[]),(14,3,23,[]),(15,3,26,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x100000010000000000000000000000000000000000000000000000 [
checkedPack [
(13,2,54,[]),(14,2,31,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x80000008000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,63,[]),(14,1,26,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x4000000000000000000000000000000000000000 [
checkedPack [
(12,2,35,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x180000018000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,15,[]),(13,2,48,[]),(14,1,27,[]),(14,2,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x180000018000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,15,[]),(13,2,17,[]),(14,1,19,[]),(14,2,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x10000004000000000000000000000000000000000000000 [
checkedPack [
(12,2,23,[]),(13,2,38,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x200000002000000080000008000002000000000000000000000000000000000000000 [
checkedPack [
(12,1,1274,[17,5,137,0,131,179,0,11,17,5,0]),(13,1,88,[]),(14,1,26,[]),(15,1,31,[]),(16,1,198,[0,0,0,0,0,0,0,0])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled12_4 : ImpossibleSlice 12 4 :=
  solveGrid facts12_4 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts12_5 : List (SolvedCross 12 5) := [
groupProof (-6) 0x38000003800000c000000000000000000000000000000000000000 [
checkedPack [
(12,2,49,[]),(12,3,91,[]),(13,1,49,[]),(13,2,22,[]),(13,3,31,[]),(14,1,57,[]),
(14,2,95,[]),(14,3,25,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-5) 0x2000000000000000000000000000000000000000 [
checkedPack [
(12,1,88,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x10000007000000000000000000000000000000000000000 [
checkedPack [
(12,0,49,[]),(12,1,25,[]),(12,2,22,[]),(13,2,41,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x100000000100000000000000004000000100000010000004000000000000000000000000000000000000000 [
checkedPack [
(12,2,25,[]),(13,2,129,[0,0,0,0,0,0,0,0]),(14,2,31,[]),(15,2,47,[]),(17,2,40,[]),(18,2,31,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x2000000000000000000000000000000000000000 [
checkedPack [
(12,1,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x80000000080000000000000002000000080000008000002000000000000000000000000000000000000000 [
checkedPack [
(12,1,369,[43,7,23,11,7,0,0,0,0]),(13,1,78,[]),(14,1,57,[]),(15,1,36,[]),(17,1,19,[]),(18,1,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x80000000080000000000000002000000080000000000002000000000000000000000000000000000000000 [
checkedPack [
(12,1,20,[]),(14,1,19,[]),(15,1,20,[]),(17,1,19,[]),(18,1,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x2000000000000000000000000000000000000000 [
checkedPack [
(12,1,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x100000000100000000000000004000000100000000000004000000000000000000000000000000000000000 [
checkedPack [
(12,2,25,[]),(14,2,29,[]),(15,2,25,[]),(17,2,33,[]),(18,2,25,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x1c000001c000006000000000000000000000000000000000000000 [
checkedPack [
(12,1,49,[]),(12,2,91,[]),(13,0,49,[]),(13,1,22,[]),(13,2,31,[]),(14,0,57,[]),
(14,1,95,[]),(14,2,25,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled12_5 : ImpossibleSlice 12 5 :=
  solveGrid facts12_5 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts12_6 : List (SolvedCross 12 6) := [
groupProof (-5) 0x2000000000000000000000000000000000000000 [
checkedPack [
(12,1,21,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x8000002000000000000000000000000000000000000000 [
checkedPack [
(12,1,29,[]),(13,1,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x2000000000000000000000000000000000000000 [
checkedPack [
(12,1,49,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x2000000000000000000000000000000000000000 [
checkedPack [
(12,1,49,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x8000002000000000000000000000000000000000000000 [
checkedPack [
(12,1,29,[]),(13,1,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x2000000000000000000000000000000000000000 [
checkedPack [
(12,1,21,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled12_6 : ImpossibleSlice 12 6 :=
  solveGrid facts12_6 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts13_0 : List (SolvedCross 13 0) := [
groupProof (-6) 0x40000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x800000080000000000000000000000000000000000000000000000 [
checkedPack [
(13,5,57,[]),(14,5,27,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x80000008000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,57,[]),(14,1,27,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled13_0 : ImpossibleSlice 13 0 :=
  solveGrid facts13_0 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts13_1 : List (SolvedCross 13 1) := [
groupProof (-6) 0x21000000800000004000000000000000000000000000000000000000000000 [
checkedPack [
(13,0,0,[1,1]),(14,5,22,[]),(15,0,0,[1,1]),(15,5,34,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-5) 0x200000000020000000000000000000000000004000000040000000800000184000000000000000000000000000000000000000000000 [
checkedPack [
(13,0,0,[1,1]),(13,5,29,[]),(13,6,67,[]),(14,5,15,[]),(15,6,21,[]),(16,6,62,[]),
(19,9,35,[]),(20,9,24,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x4000000004000000000000000020000000800000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,5,12,[]),(15,5,15,[]),(17,8,29,[]),(18,8,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0xc0000000c0000000800000180000000000000000000000000000000000000000000000 [
checkedPack [
(13,5,29,[]),(13,6,63,[]),(14,5,12,[]),(15,6,18,[]),(15,7,22,[]),(16,6,34,[]),
(16,7,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x4000000040000000a000001e0000000000000000000000000000000000000000000000 [
checkedPack [
(13,3,125,[]),(13,4,15,[]),(13,5,11,[]),(13,6,100,[]),(14,3,26,[]),(14,5,15,[]),
(15,6,12,[]),(16,6,34,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x800000080000000000000000000000000000000000000000000000 [
checkedPack [
(13,5,15,[]),(14,5,18,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x200000008000000d0000000000000000000000000000000000000000000000 [
checkedPack [
(13,2,29,[]),(13,4,15,[]),(13,5,15,[]),(14,5,15,[]),(15,5,35,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0xc000000c0000000000000000000000000000000000000000000000 [
checkedPack [
(13,4,15,[]),(13,5,68,[]),(14,4,15,[]),(14,5,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x2000000020000000800000090000000000000000000000000000000000000000000000 [
checkedPack [
(13,2,35,[]),(13,5,18,[]),(14,5,15,[]),(15,5,15,[]),(16,5,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x800000000800000002000000020000000100000190000000000000000000000000000000000000000000000 [
checkedPack [
(13,2,29,[]),(13,5,29,[]),(13,6,25,[]),(14,2,21,[]),(15,5,49,[]),(16,5,26,[]),
(17,5,24,[]),(18,5,82,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x8000000020000000800000008000001c4000000000000000000000000000000000000000000000 [
checkedPack [
(13,0,57,[]),(13,4,15,[]),(13,5,22,[]),(13,6,40,[]),(14,5,81,[]),(15,7,18,[]),
(16,5,25,[]),(17,5,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x800000004800000000000000020000001c000000c0000000000000000000000000000000000000000000000 [
checkedPack [
(13,4,246,[0,0,0,0,0,0,0,0]),(13,5,11,[]),(14,4,21,[]),(14,5,54,[]),(14,6,11,[]),(15,5,24,[]),
(17,5,11,[]),(17,8,26,[]),(18,5,18,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x22000000004800000000000000006000000050000000c000001b0000000000000000000000000000000000000000000000 [
checkedPack [
(13,2,89,[]),(13,3,22,[]),(13,5,18,[]),(13,6,25,[]),(14,4,10,[]),(14,5,18,[]),
(15,4,21,[]),(15,6,18,[]),(16,5,11,[]),(16,6,24,[]),(18,5,11,[]),(18,8,25,[]),
(19,5,24,[]),(19,9,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled13_1 : ImpossibleSlice 13 1 :=
  solveGrid facts13_1 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts13_2 : List (SolvedCross 13 2) := [
groupProof (-6) 0x200000000000a000000000020000000000080000000008000000000200000000280000000280000000a0000000a0000002040000084000000000000000000000000000000000000000000000 [
checkedPack [
(13,0,0,[1,1]),(13,5,22,[]),(14,0,0,[1,1]),(14,7,24,[]),(15,5,28,[]),(15,7,22,[]),
(16,5,22,[]),(16,7,29,[]),(17,5,50,[]),(17,7,24,[]),(18,5,28,[]),(18,7,22,[]),
(19,5,28,[]),(20,7,24,[]),(21,5,31,[]),(22,7,29,[]),(23,5,29,[]),(23,7,30,[]),
(24,5,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-5) 0x1000000100000000000000000000000000000000000000000000000 [
checkedPack [
(13,6,20,[]),(14,6,56,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x20000000000008000000000000000000000020000000000200000000000000000000800000000a00000000a00000000800000028000001200000120000000000000000000000000000000000000000000000 [
checkedPack [
(13,3,30,[]),(13,6,24,[]),(14,3,31,[]),(14,6,11,[]),(15,3,98,[]),(15,5,31,[]),
(16,3,85,[]),(17,3,83,[]),(17,5,17,[]),(18,3,63,[]),(18,5,59,[]),(19,3,96,[]),
(21,3,24,[]),(22,3,56,[]),(24,3,24,[]),(25,3,42,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x20000000800000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,5,14,[]),(15,5,28,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x400000040000000000000000000000000000000000000000000000 [
checkedPack [
(13,4,26,[]),(14,4,41,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x2000000000008000000000080000000002000000000200000000080000000080000000a0000000a000000280000028000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,29,[]),(13,3,17,[]),(14,1,30,[]),(14,3,20,[]),(15,1,31,[]),(15,3,17,[]),
(16,1,29,[]),(16,3,20,[]),(17,1,30,[]),(18,1,31,[]),(19,1,41,[]),(20,1,42,[]),
(21,1,58,[]),(22,1,41,[]),(23,1,42,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x2000000000a00000000200000000080000000a00000000000000080000008000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,35,[]),(14,1,22,[]),(16,1,35,[]),(16,3,22,[]),(17,1,22,[]),(18,3,22,[]),
(19,1,41,[]),(19,3,22,[]),(20,1,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x80000000002000000000200000000080000000280000000a00000008000000280000028000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,29,[]),(13,3,38,[]),(14,1,30,[]),(14,3,17,[]),(15,3,17,[]),(16,1,29,[]),
(16,3,22,[]),(17,1,30,[]),(17,3,20,[]),(18,1,23,[]),(19,1,24,[]),(20,1,42,[]),
(21,1,45,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x20000000000000000000000000000000000000000000000 [
checkedPack [
(13,3,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x200000160000000000000000000000000000000000000000000000 [
checkedPack [
(13,3,40,[]),(13,4,9,[]),(13,6,311,[0,0,0,0,0,0,0,0,0]),(14,3,54,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x200000000000200000000000000000000008000000000a000000000a00000000080000000280000000a0000000a0000034800000e8000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,89,[]),(13,3,86,[]),(13,4,50,[]),(13,5,22,[]),(14,1,30,[]),(14,4,9,[]),
(14,6,11,[]),(14,7,24,[]),(15,1,58,[]),(15,3,17,[]),(16,1,29,[]),(16,3,63,[]),
(17,1,30,[]),(17,3,17,[]),(18,1,55,[]),(19,1,35,[]),(19,3,31,[]),(20,1,42,[]),
(20,3,20,[]),(21,1,44,[])] (by decide +kernel),
checkedPack [
(23,1,42,[]),(24,1,50,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled13_2 : ImpossibleSlice 13 2 :=
  solveGrid facts13_2 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts13_3 : List (SolvedCross 13 3) := [
groupProof (-6) 0x20000000008000000000000000020000000200000008000000c0000000000000000000000000000000000000000000000 [
checkedPack [
(13,4,58,[]),(13,5,17,[]),(14,5,24,[]),(15,5,31,[]),(16,5,45,[]),(18,5,40,[]),
(19,5,17,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x100000010000000000000000000000000000000000000000000000 [
checkedPack [
(13,2,30,[]),(14,2,30,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x8000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,125,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x400000004000000000000010000000000000000000000000000000000000000000000 [
checkedPack [
(13,2,17,[]),(15,2,81,[]),(16,2,17,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x100000010000000000000000000000000000000000000000000000 [
checkedPack [
(13,2,17,[]),(14,2,24,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x400000004000000000000010000000000000000000000000000000000000000000000 [
checkedPack [
(13,2,38,[]),(15,2,22,[]),(16,2,38,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x100000000400000004000000100000010000000000000000000000000000000000000000000000 [
checkedPack [
(13,2,22,[]),(14,2,38,[]),(15,2,36,[]),(16,2,115,[]),(17,2,38,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x400000004000000100000010000000000000000000000000000000000000000000000 [
checkedPack [
(13,2,40,[]),(14,2,17,[]),(15,2,22,[]),(16,2,17,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x18000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,22,[]),(13,2,86,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled13_3 : ImpossibleSlice 13 3 :=
  solveGrid facts13_3 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts13_4 : List (SolvedCross 13 4) := [
groupProof (-6) 0x200000000800000008000000200000020000000000000000000000000000000000000000000000 [
checkedPack [
(13,3,58,[]),(14,3,58,[]),(15,3,18,[]),(16,3,42,[]),(17,3,57,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x2000000080000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,43,[]),(15,1,27,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x400000004000000000000010000000000000000000000000000000000000000000000 [
checkedPack [
(13,2,26,[]),(15,2,24,[]),(16,2,19,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x2000000080000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,31,[]),(15,1,57,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x2000000080000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,19,[]),(15,1,42,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x2000000080000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,51,[]),(15,1,24,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x200000002000000080000008000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,246,[0,0,0,0,0,0,0,0]),(14,1,27,[]),(15,1,28,[]),(16,1,43,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x100000000100000000400000004000000000000010000000000000000000000000000000000000000000000 [
checkedPack [
(13,2,50,[]),(15,2,31,[]),(16,2,26,[]),(17,2,24,[]),(18,2,19,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled13_4 : ImpossibleSlice 13 4 :=
  solveGrid facts13_4 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts13_5 : List (SolvedCross 13 5) := [
groupProof (-6) 0x80000000a000000280000030000000000000000000000000000000000000000000000 [
checkedPack [
(13,2,22,[]),(13,3,17,[]),(14,1,22,[]),(14,3,63,[]),(15,1,34,[]),(15,3,17,[]),
(16,3,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-5) 0x8000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,29,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x4000000100000004000000000000000000000000000000000000000000000 [
checkedPack [
(13,0,57,[]),(14,2,77,[]),(15,2,44,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x2000000080000008000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,29,[]),(14,1,36,[]),(15,1,42,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x2000000080000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,19,[]),(15,1,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x2000000080000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,35,[]),(15,1,36,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0x80000008000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,68,[]),(14,1,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x80000008000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,18,[]),(14,1,19,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x2000000080000008000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,29,[]),(14,1,36,[]),(15,1,76,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x2000000080000008000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,22,[]),(14,1,19,[]),(15,1,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x200000002000000080000018000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,18,[]),(13,2,22,[]),(14,1,63,[]),(15,1,53,[]),(16,1,29,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled13_5 : ImpossibleSlice 13 5 :=
  solveGrid facts13_5 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts13_6 : List (SolvedCross 13 6) := [
groupProof (-5) 0x18000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,67,[]),(13,2,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x100000010000000000000000000000000000000000000000000000 [
checkedPack [
(13,2,24,[]),(14,2,25,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x80000000080000000000000002000000080000008000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,63,[]),(14,1,34,[]),(15,1,40,[]),(17,1,25,[]),(18,1,44,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x200000000080000000000000000200000002000000080000008000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,100,[]),(14,1,79,[]),(15,1,67,[]),(16,1,44,[]),(18,1,20,[]),(19,1,44,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x200000000080000000000000000200000002000000080000008000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,25,[]),(14,1,52,[]),(15,1,77,[]),(16,1,25,[]),(18,1,20,[]),(19,1,46,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x80000000080000000200000002000000080000008000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,40,[]),(14,1,30,[]),(15,1,34,[]),(16,1,44,[]),(17,1,25,[]),(18,1,34,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x100000010000000000000000000000000000000000000000000000 [
checkedPack [
(13,2,311,[0,0,0,0,0,0,0,0,0]),(14,2,24,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x80000018000000000000000000000000000000000000000000000 [
checkedPack [
(13,1,25,[]),(13,2,17,[]),(14,1,25,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled13_6 : ImpossibleSlice 13 6 :=
  solveGrid facts13_6 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts14_0 : List (SolvedCross 14 0) := [
groupProof (-7) 0x80000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x800000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,5,52,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x80000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,52,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled14_0 : ImpossibleSlice 14 0 :=
  solveGrid facts14_0 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts14_1 : List (SolvedCross 14 1) := [
groupProof (-7) 0x40000000300000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,0,0,[1,1]),(16,1,0,[1,1]),(17,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 12 (by decide +kernel) (by decide +kernel))),
groupProof (-6) 0x2000000020000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,5,23,[]),(16,5,35,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-5) 0x200000000020000000000000000000000000004000000040000000840000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,0,0,[1,1]),(14,5,30,[]),(15,6,12,[]),(16,6,31,[]),(19,9,27,[]),(20,9,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x4000000004000000000000000020000000800000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,5,12,[]),(15,5,25,[]),(17,8,23,[]),(18,8,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0xc0000000c0000000800000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,5,12,[]),(15,6,19,[]),(15,7,36,[]),(16,6,13,[]),(16,7,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x4000000040000000a00000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,3,103,[]),(14,5,27,[]),(15,6,12,[]),(16,6,28,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x800000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,5,30,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x20000000800000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,5,31,[]),(15,5,35,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (1) 0xc00000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,4,13,[]),(14,5,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x2000000020000000800000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,5,19,[]),(15,5,19,[]),(16,5,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x800000000800000002000000020000000100000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,2,31,[]),(15,5,170,[0,0,0,0,0,0,0,0]),(16,5,26,[]),(17,5,22,[]),(18,5,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x800000002000000080000000840000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,0,52,[]),(14,5,23,[]),(15,7,19,[]),(16,5,25,[]),(17,5,19,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x800000004800000000000000020000001c00000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,4,19,[]),(14,5,22,[]),(14,6,11,[]),(15,5,23,[]),(17,5,11,[]),(17,8,26,[]),
(18,5,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x22000000004800000000000000006000000050000000c00000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,4,10,[]),(14,5,19,[]),(15,4,11,[]),(15,6,19,[]),(16,5,11,[]),(16,6,19,[]),
(18,5,11,[]),(18,8,25,[]),(19,5,12,[]),(19,9,19,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (7) 0x220000000012000000000000000001800000005000000030000001b00000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,2,23,[]),(14,3,54,[]),(14,5,54,[]),(14,6,23,[]),(15,4,10,[]),(15,5,10,[]),
(16,4,19,[]),(16,6,19,[]),(17,5,11,[]),(17,6,11,[]),(19,5,11,[]),(19,8,11,[]),
(20,5,22,[]),(20,9,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled14_1 : ImpossibleSlice 14 1 :=
  solveGrid facts14_1 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts14_2 : List (SolvedCross 14 2) := [
groupProof (-7) 0x400000000004000000000040000000014000000000000000005000000010000000041000001080000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,0,[1,1]),(14,6,23,[]),(15,0,0,[1,1]),(15,6,24,[]),(16,8,27,[]),(17,6,68,[]),
(17,8,21,[]),(19,6,31,[]),(19,8,23,[]),(20,6,43,[]),(21,8,25,[]),(22,8,17,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-6) 0x20000000020000000000000000a0000000840000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,0,0,[1,1]),(14,5,29,[]),(15,5,30,[]),(15,7,60,[]),(17,7,30,[]),(18,7,31,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-5) 0x1000000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,6,21,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x2000000020000001200000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,3,31,[]),(14,6,11,[]),(15,5,15,[]),(16,5,63,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x20000000800000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,5,23,[]),(15,5,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x400000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,4,27,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x200000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,3,41,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x200000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,3,25,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x200000000200000000a0000000a000000280000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,31,[]),(14,3,17,[]),(15,1,23,[]),(15,3,17,[]),(16,1,21,[]),(16,3,25,[]),
(17,3,23,[]),(18,3,21,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x200000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,3,17,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x8000001600000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,3,29,[]),(14,4,9,[]),(14,6,11,[]),(15,3,21,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (7) 0x20000000000200000000002000000000a000000000000000002800000108000000da000001e80000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,23,[]),(14,3,33,[]),(14,4,27,[]),(14,5,27,[]),(14,6,33,[]),(15,1,24,[]),
(15,3,57,[]),(15,4,9,[]),(15,6,9,[]),(15,7,57,[]),(16,3,27,[]),(16,8,27,[]),
(17,1,68,[]),(17,3,21,[]),(19,1,31,[]),(19,3,23,[]),(20,1,43,[]),(21,3,25,[]),
(22,3,17,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled14_2 : ImpossibleSlice 14 2 :=
  solveGrid facts14_2 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts14_3 : List (SolvedCross 14 3) := [
groupProof (-7) 0x1800000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,5,54,[]),(14,6,33,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-6) 0x20000000000020000000000000000000000800000000000000000002000000000800000000800000002000000020000000800000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,5,119,[]),(15,5,94,[]),(16,5,31,[]),(17,5,47,[]),(18,5,31,[]),(19,5,82,[]),
(21,5,51,[]),(23,5,47,[]),(24,5,48,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x4000000100000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,2,31,[]),(15,2,26,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x80000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,103,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x100000000004000000000000000000100000000100000000000000004000000100000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,2,41,[]),(15,2,33,[]),(17,2,41,[]),(18,2,25,[]),(20,2,41,[]),(21,2,25,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x4000000100000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,2,25,[]),(15,2,25,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x100000000100000000000000004000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,2,41,[]),(17,2,20,[]),(18,2,25,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x4000000000400000000100000000100000000000000004000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,2,41,[]),(17,2,20,[]),(18,2,41,[]),(19,2,20,[]),(20,2,23,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x100000000100000000000000004000000100000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,2,29,[]),(15,2,56,[]),(17,2,26,[]),(18,2,31,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (7) 0x180000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,54,[]),(14,2,33,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled14_3 : ImpossibleSlice 14 3 :=
  solveGrid facts14_3 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts14_4 : List (SolvedCross 14 4) := [
groupProof (-7) 0x20000000000080000000000000000000020000000002000000000800000000800000002000000020000000800000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,5,27,[]),(15,5,28,[]),(16,5,25,[]),(17,5,147,[0,0,0,0,0,0,0,0]),(18,5,27,[]),(19,5,28,[]),
(20,5,33,[]),(22,5,31,[]),(23,5,44,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x4000000000400000000000000000100000000000000004000000100000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,2,27,[]),(15,2,28,[]),(17,2,33,[]),(19,2,22,[]),(20,2,33,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x80000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,19,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (7) 0x4000000000010000000000000000000004000000000400000000100000000100000000400000004000000100000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,2,27,[]),(15,2,28,[]),(16,2,25,[]),(17,2,147,[0,0,0,0,0,0,0,0]),(18,2,27,[]),(19,2,28,[]),
(20,2,33,[]),(22,2,31,[]),(23,2,44,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled14_4 : ImpossibleSlice 14 4 :=
  solveGrid facts14_4 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts14_5 : List (SolvedCross 14 5) := [
groupProof (-7) 0x400000001000000010000000600000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,3,54,[]),(14,4,27,[]),(15,4,129,[0,0,0,0,0,0,0,0]),(16,4,27,[]),(17,4,38,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-6) 0x200000002000000300000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,2,29,[]),(14,3,119,[]),(15,1,23,[]),(16,1,35,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-5) 0x80000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,30,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x40000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,0,52,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x4000000100000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,2,23,[]),(15,2,31,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x2000000080000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,27,[]),(15,1,24,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-1) 0x80000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,30,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x2000000080000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,31,[]),(15,1,63,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x80000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,19,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x2000000080000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,23,[]),(15,1,24,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x80000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x200000002000000080000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,19,[]),(15,1,24,[]),(16,1,24,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (7) 0x100000000400000004000000180000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,54,[]),(14,2,27,[]),(15,2,129,[0,0,0,0,0,0,0,0]),(16,2,27,[]),(17,2,38,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled14_5 : ImpossibleSlice 14 5 :=
  solveGrid facts14_5 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts14_6 : List (SolvedCross 14 6) := [
groupProof (-7) 0x8000000300000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,2,23,[]),(14,3,33,[]),(15,3,78,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-5) 0x100000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,2,21,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (7) 0x4000000180000000000000000000000000000000000000000000000000000 [
checkedPack [
(14,1,23,[]),(14,2,33,[]),(15,2,78,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled14_6 : ImpossibleSlice 14 6 :=
  solveGrid facts14_6 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts14_7 : List (SolvedCross 14 7) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled14_7 : ImpossibleSlice 14 7 :=
  solveGrid facts14_7 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts15_0 : List (SolvedCross 15 0) := [
groupProof (-7) 0x100000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled15_0 : ImpossibleSlice 15 0 :=
  solveGrid facts15_0 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts15_1 : List (SolvedCross 15 1) := [
groupProof (-7) 0x40000000000000001000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,0,0,[1,1]),(17,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-6) 0x1000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-5) 0x200000000020000000000000000000000000004000000040000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,6,12,[]),(16,6,13,[]),(19,9,28,[]),(20,9,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x4000000004000000000000000020000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,5,35,[]),(17,8,14,[]),(18,8,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0xc0000000c0000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,6,60,[]),(15,7,29,[]),(16,6,13,[]),(16,7,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x4000000040000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,6,12,[]),(16,6,28,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x20000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,5,48,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x2000000020000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,5,20,[]),(16,5,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x800000000800000002000000020000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,5,54,[]),(16,5,14,[]),(17,5,23,[]),(18,5,23,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x800000002000000080000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,7,29,[]),(16,5,20,[]),(17,5,24,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x800000004800000000000000020000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,5,20,[]),(17,5,11,[]),(17,8,14,[]),(18,5,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x22000000004800000000000000006000000050000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,4,11,[]),(15,6,92,[]),(16,5,11,[]),(16,6,20,[]),(18,5,11,[]),(18,8,27,[]),
(19,5,12,[]),(19,9,27,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (7) 0x220000000012000000000000000001800000005000000030000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,4,10,[]),(15,5,10,[]),(16,4,11,[]),(16,6,13,[]),(17,5,11,[]),(17,6,11,[]),
(19,5,11,[]),(19,8,11,[]),(20,5,12,[]),(20,9,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled15_1 : ImpossibleSlice 15 1 :=
  solveGrid facts15_1 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts15_2 : List (SolvedCross 15 2) := [
groupProof (-7) 0x100000000010000000000000000004000000004100000041000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,0,0,[1,1]),(15,6,24,[]),(16,0,0,[1,1]),(16,6,25,[]),(17,8,33,[]),(19,8,26,[]),
(20,8,33,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-6) 0x20000000020000000000000000a0000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,5,30,[]),(15,7,13,[]),(17,7,13,[]),(18,7,25,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x2000000020000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,5,22,[]),(16,5,41,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x20000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,5,30,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x800000008000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,3,38,[]),(16,3,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x8000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,3,84,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (7) 0x800000058000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,3,12,[]),(15,4,9,[]),(15,6,9,[]),(16,3,33,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled15_2 : ImpossibleSlice 15 2 :=
  solveGrid facts15_2 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts15_3 : List (SolvedCross 15 3) := [
groupProof (-6) 0x2000000020000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,5,63,[]),(16,5,17,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x100000000100000000000000004000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,2,38,[]),(17,2,21,[]),(18,2,21,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x100000000004000000000000000000100000000100000000000000004000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,2,84,[]),(17,2,21,[]),(18,2,46,[]),(20,2,21,[]),(21,2,46,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (7) 0x100000000400000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,2,17,[]),(17,2,57,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled15_3 : ImpossibleSlice 15 3 :=
  solveGrid facts15_3 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts15_4 : List (SolvedCross 15 4) := [
groupProof (-7) 0x20000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,5,50,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled15_4 : ImpossibleSlice 15 4 :=
  solveGrid facts15_4 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts15_5 : List (SolvedCross 15 5) := [
groupProof (-7) 0x400000000400000000000000010000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,4,50,[]),(17,4,28,[]),(18,4,35,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-6) 0x300000000c0000000c000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,2,30,[]),(15,3,63,[]),(16,2,35,[]),(16,3,22,[]),(17,2,105,[]),(17,3,71,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x400000006000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,1,35,[]),(15,2,22,[]),(16,2,38,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x400000004000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,2,30,[]),(16,2,72,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (0) 0x2000000000200000000000000000080000000200000002000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,1,48,[]),(16,1,35,[]),(17,1,47,[]),(19,1,46,[]),(20,1,47,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x2000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,1,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x2000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,1,54,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x2000000000200000000000000000080000000200000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,1,24,[]),(17,1,25,[]),(19,1,24,[]),(20,1,25,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled15_5 : ImpossibleSlice 15 5 :=
  solveGrid facts15_5 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts15_6 : List (SolvedCross 15 6) := [
groupProof (-7) 0x4000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,2,24,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0x80000000080000000000000002000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,1,60,[]),(17,1,19,[]),(18,1,40,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x80000000080000000000000002000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,1,92,[]),(17,1,19,[]),(18,1,27,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled15_6 : ImpossibleSlice 15 6 :=
  solveGrid facts15_6 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts15_7 : List (SolvedCross 15 7) := [
groupProof (-3) 0x80000000080000000000000002000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,1,29,[]),(17,1,19,[]),(18,1,27,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x80000000080000000000000002000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(15,1,29,[]),(17,1,19,[]),(18,1,27,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled15_7 : ImpossibleSlice 15 7 :=
  solveGrid facts15_7 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts16_0 : List (SolvedCross 16 0) := [
groupProof (-8) 0x200000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,1,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled16_0 : ImpossibleSlice 16 0 :=
  solveGrid facts16_0 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts16_1 : List (SolvedCross 16 1) := [
groupProof (-8) 0x1000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(18,0,0,[1,1]),(18,1,0,[1,1]),(19,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 12 (by decide +kernel) (by decide +kernel))),
groupProof (-6) 0x100000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-5) 0x200000000020000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,6,13,[]),(19,9,15,[]),(20,9,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x4000000004000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(17,8,14,[]),(18,8,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-3) 0xc000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,6,13,[]),(16,7,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x4000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,6,35,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x2000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,5,25,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x800000000800000002000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,5,14,[]),(17,5,15,[]),(18,5,24,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x800000002000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,5,176,[0,0,0,0,0,0,0,0]),(17,5,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x800000004800000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(17,5,11,[]),(17,8,14,[]),(18,5,18,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x22000000004800000000000000006000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,5,11,[]),(16,6,25,[]),(18,5,11,[]),(18,8,15,[]),(19,5,12,[]),(19,9,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (7) 0x220000000012000000000000000001800000005000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,4,11,[]),(16,6,13,[]),(17,5,11,[]),(17,6,11,[]),(19,5,11,[]),(19,8,11,[]),
(20,5,12,[]),(20,9,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (8) 0x8800000000120000000000000000001800000001400000003000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,4,10,[]),(16,5,10,[]),(17,4,11,[]),(17,6,11,[]),(18,5,11,[]),(18,6,11,[]),
(20,5,11,[]),(20,8,11,[]),(21,5,12,[]),(21,9,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled16_1 : ImpossibleSlice 16 1 :=
  solveGrid facts16_1 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts16_2 : List (SolvedCross 16 2) := [
groupProof (-8) 0x40000000200000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,1,0,[1,1]),(17,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-7) 0x100000000010000000000000000004000000004100000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,0,0,[1,1]),(16,6,39,[]),(17,8,14,[]),(19,8,14,[]),(20,8,17,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-6) 0x2000000002000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(17,7,13,[]),(18,7,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x2000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,5,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x800000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,3,25,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (7) 0x800000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,3,25,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (8) 0x420000000d800000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,3,12,[]),(16,4,9,[]),(16,6,9,[]),(16,7,12,[]),(17,3,74,[]),(17,8,74,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled16_2 : ImpossibleSlice 16 2 :=
  solveGrid facts16_2 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts16_3 : List (SolvedCross 16 3) := [
groupProof (-8) 0x2000000002000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(17,7,13,[]),(18,7,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-6) 0x2000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,5,62,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x4000000000010000000000000000000004000000000000000000000000000100000000400000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,2,25,[]),(17,2,27,[]),(20,2,27,[]),(22,2,25,[]),(23,2,27,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (7) 0x4000000000000100000000000000000000000004000000000004000000000010000000000000000000004000000000000000000100000000100000000400000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,2,25,[]),(17,2,33,[]),(18,2,27,[]),(20,2,33,[]),(22,2,25,[]),(23,2,36,[]),
(24,2,25,[]),(26,2,27,[]),(27,2,36,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (8) 0x100000000100000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(17,2,13,[]),(18,2,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled16_3 : ImpossibleSlice 16 3 :=
  solveGrid facts16_3 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts16_4 : List (SolvedCross 16 4) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled16_4 : ImpossibleSlice 16 4 :=
  solveGrid facts16_4 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts16_5 : List (SolvedCross 16 5) := [
groupProof (-6) 0x800000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,3,62,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (2) 0x2000000000200000000000000000080000000200000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,1,25,[]),(17,1,22,[]),(19,1,45,[]),(20,1,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x2000000000200000000080000000080000000200000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,1,176,[0,0,0,0,0,0,0,0]),(17,1,22,[]),(18,1,23,[]),(19,1,31,[]),(20,1,25,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled16_5 : ImpossibleSlice 16 5 :=
  solveGrid facts16_5 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts16_6 : List (SolvedCross 16 6) := [
groupProof (-7) 0x400000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,2,39,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-2) 0x200000000080000000000000000200000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,1,35,[]),(18,1,20,[]),(19,1,35,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x200000000080000000080000000200000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(16,1,25,[]),(17,1,28,[]),(18,1,23,[]),(19,1,24,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled16_6 : ImpossibleSlice 16 6 :=
  solveGrid facts16_6 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts16_7 : List (SolvedCross 16 7) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled16_7 : ImpossibleSlice 16 7 :=
  solveGrid facts16_7 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts16_8 : List (SolvedCross 16 8) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled16_8 : ImpossibleSlice 16 8 :=
  solveGrid facts16_8 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts17_0 : List (SolvedCross 17 0) := [
groupProof (-8) 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(18,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled17_0 : ImpossibleSlice 17 0 :=
  solveGrid facts17_0 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts17_1 : List (SolvedCross 17 1) := [
groupProof (-8) 0x100000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(17,0,0,[1,1]),(19,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-7) 0x40000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(17,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-5) 0x200000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(19,9,15,[]),(20,9,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x4000000004000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(17,8,14,[]),(18,8,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x800000000800000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(17,5,15,[]),(18,5,79,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (4) 0x800000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(17,5,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x800000004800000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(17,5,11,[]),(17,8,14,[]),(18,5,22,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x22000000004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(18,5,11,[]),(18,8,15,[]),(19,5,12,[]),(19,9,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (7) 0x220000000012000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(17,5,11,[]),(17,6,11,[]),(19,5,11,[]),(19,8,11,[]),(20,5,12,[]),(20,9,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (8) 0x8800000000120000000000000000001800000001400000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(17,4,11,[]),(17,6,11,[]),(18,5,11,[]),(18,6,11,[]),(20,5,11,[]),(20,8,11,[]),
(21,5,12,[]),(21,9,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled17_1 : ImpossibleSlice 17 1 :=
  solveGrid facts17_1 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts17_2 : List (SolvedCross 17 2) := [
groupProof (-8) 0x40000000040000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(17,0,0,[1,1]),(18,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-7) 0x100000000010000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(17,8,14,[]),(19,8,14,[]),(20,8,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-6) 0x2000000002000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(17,7,13,[]),(18,7,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (8) 0x4200000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(17,3,13,[]),(17,8,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled17_2 : ImpossibleSlice 17 2 :=
  solveGrid facts17_2 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts17_3 : List (SolvedCross 17 3) := [
groupProof (-8) 0x2000000002000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(17,7,13,[]),(18,7,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (8) 0x400000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(18,2,44,[]),(19,2,36,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled17_3 : ImpossibleSlice 17 3 :=
  solveGrid facts17_3 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts17_4 : List (SolvedCross 17 4) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled17_4 : ImpossibleSlice 17 4 :=
  solveGrid facts17_4 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts17_5 : List (SolvedCross 17 5) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled17_5 : ImpossibleSlice 17 5 :=
  solveGrid facts17_5 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts17_6 : List (SolvedCross 17 6) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled17_6 : ImpossibleSlice 17 6 :=
  solveGrid facts17_6 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts17_7 : List (SolvedCross 17 7) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled17_7 : ImpossibleSlice 17 7 :=
  solveGrid facts17_7 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts17_8 : List (SolvedCross 17 8) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled17_8 : ImpossibleSlice 17 8 :=
  solveGrid facts17_8 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts18_0 : List (SolvedCross 18 0) := [
groupProof (-9) 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(18,1,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled18_0 : ImpossibleSlice 18 0 :=
  solveGrid facts18_0 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts18_1 : List (SolvedCross 18 1) := [
groupProof (-9) 0x40000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(20,0,0,[1,1]),(20,1,0,[1,1]),(21,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 12 (by decide +kernel) (by decide +kernel))),
groupProof (-7) 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(18,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-5) 0x200000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(19,9,15,[]),(20,9,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-4) 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(18,8,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (3) 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(18,5,26,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(18,5,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x22000000004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(18,5,11,[]),(18,8,15,[]),(19,5,12,[]),(19,9,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (7) 0x220000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(19,5,11,[]),(19,8,11,[]),(20,5,12,[]),(20,9,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (8) 0x8800000000120000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(18,5,11,[]),(18,6,11,[]),(20,5,11,[]),(20,8,11,[]),(21,5,12,[]),(21,9,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (9) 0x880000000004800000000000000000006000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(18,4,11,[]),(18,6,11,[]),(19,5,11,[]),(19,6,11,[]),(21,5,11,[]),(21,8,11,[]),
(22,5,12,[]),(22,9,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled18_1 : ImpossibleSlice 18 1 :=
  solveGrid facts18_1 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts18_2 : List (SolvedCross 18 2) := [
groupProof (-9) 0x100000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(18,1,0,[1,1]),(19,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-8) 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(18,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-7) 0x100000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(19,8,14,[]),(20,8,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-6) 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(18,7,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (9) 0x4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(18,3,13,[]),(18,8,13,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled18_2 : ImpossibleSlice 18 2 :=
  solveGrid facts18_2 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts18_3 : List (SolvedCross 18 3) := [
groupProof (-9) 0x100000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(19,8,14,[]),(20,8,21,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-8) 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(18,7,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (9) 0x4000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(19,2,14,[]),(20,2,21,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled18_3 : ImpossibleSlice 18 3 :=
  solveGrid facts18_3 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts18_4 : List (SolvedCross 18 4) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled18_4 : ImpossibleSlice 18 4 :=
  solveGrid facts18_4 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts18_5 : List (SolvedCross 18 5) := [
groupProof (3) 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(18,1,26,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (5) 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(18,1,20,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled18_5 : ImpossibleSlice 18 5 :=
  solveGrid facts18_5 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts18_6 : List (SolvedCross 18 6) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled18_6 : ImpossibleSlice 18 6 :=
  solveGrid facts18_6 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts18_7 : List (SolvedCross 18 7) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled18_7 : ImpossibleSlice 18 7 :=
  solveGrid facts18_7 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts18_8 : List (SolvedCross 18 8) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled18_8 : ImpossibleSlice 18 8 :=
  solveGrid facts18_8 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts18_9 : List (SolvedCross 18 9) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled18_9 : ImpossibleSlice 18 9 :=
  solveGrid facts18_9 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts19_0 : List (SolvedCross 19 0) := [
groupProof (-9) 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(20,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled19_0 : ImpossibleSlice 19 0 :=
  solveGrid facts19_0 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts19_1 : List (SolvedCross 19 1) := [
groupProof (-9) 0x40000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(19,0,0,[1,1]),(21,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-8) 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(19,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-5) 0x200000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(19,9,15,[]),(20,9,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (6) 0x22000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(19,5,12,[]),(19,9,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (7) 0x220000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(19,5,11,[]),(19,8,11,[]),(20,5,12,[]),(20,9,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (8) 0x8800000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(20,5,11,[]),(20,8,11,[]),(21,5,12,[]),(21,9,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (9) 0x880000000004800000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(19,5,11,[]),(19,6,11,[]),(21,5,11,[]),(21,8,11,[]),(22,5,12,[]),(22,9,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled19_1 : ImpossibleSlice 19 1 :=
  solveGrid facts19_1 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts19_2 : List (SolvedCross 19 2) := [
groupProof (-9) 0x1000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(19,0,0,[1,1]),(20,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-7) 0x100000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(19,8,14,[]),(20,8,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled19_2 : ImpossibleSlice 19 2 :=
  solveGrid facts19_2 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts19_3 : List (SolvedCross 19 3) := [
groupProof (-9) 0x100000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(19,8,14,[]),(20,8,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled19_3 : ImpossibleSlice 19 3 :=
  solveGrid facts19_3 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts19_4 : List (SolvedCross 19 4) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled19_4 : ImpossibleSlice 19 4 :=
  solveGrid facts19_4 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts19_5 : List (SolvedCross 19 5) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled19_5 : ImpossibleSlice 19 5 :=
  solveGrid facts19_5 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts19_6 : List (SolvedCross 19 6) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled19_6 : ImpossibleSlice 19 6 :=
  solveGrid facts19_6 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts19_7 : List (SolvedCross 19 7) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled19_7 : ImpossibleSlice 19 7 :=
  solveGrid facts19_7 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts19_8 : List (SolvedCross 19 8) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled19_8 : ImpossibleSlice 19 8 :=
  solveGrid facts19_8 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts19_9 : List (SolvedCross 19 9) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled19_9 : ImpossibleSlice 19 9 :=
  solveGrid facts19_9 (splitAll 10 (by decide +kernel) (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts20_0 : List (SolvedCross 20 0) := [
groupProof (-10) 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(20,1,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled20_0 : ImpossibleSlice 20 0 :=
  solveGrid facts20_0 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts20_1 : List (SolvedCross 20 1) := [
groupProof (-10) 0x100000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(22,0,0,[1,1]),(22,1,0,[1,1]),(23,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 12 (by decide +kernel) (by decide +kernel))),
groupProof (-8) 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(20,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-5) 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(20,9,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (7) 0x220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(20,5,12,[]),(20,9,14,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (8) 0x8800000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(20,5,11,[]),(20,8,11,[]),(21,5,12,[]),(21,9,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (9) 0x880000000004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(21,5,11,[]),(21,8,11,[]),(22,5,12,[]),(22,9,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (10) 0x220000000000480000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(20,5,11,[]),(20,6,11,[]),(22,5,11,[]),(22,8,11,[]),(23,5,12,[]),(23,9,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled20_1 : ImpossibleSlice 20 1 :=
  solveGrid facts20_1 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts20_2 : List (SolvedCross 20 2) := [
groupProof (-10) 0x40000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(20,1,0,[1,1]),(21,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-9) 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(20,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-7) 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(20,8,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled20_2 : ImpossibleSlice 20 2 :=
  solveGrid facts20_2 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts20_3 : List (SolvedCross 20 3) := [
groupProof (-9) 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(20,8,15,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled20_3 : ImpossibleSlice 20 3 :=
  solveGrid facts20_3 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts20_4 : List (SolvedCross 20 4) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled20_4 : ImpossibleSlice 20 4 :=
  solveGrid facts20_4 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts20_5 : List (SolvedCross 20 5) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled20_5 : ImpossibleSlice 20 5 :=
  solveGrid facts20_5 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts20_6 : List (SolvedCross 20 6) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled20_6 : ImpossibleSlice 20 6 :=
  solveGrid facts20_6 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts20_7 : List (SolvedCross 20 7) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled20_7 : ImpossibleSlice 20 7 :=
  solveGrid facts20_7 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts20_8 : List (SolvedCross 20 8) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled20_8 : ImpossibleSlice 20 8 :=
  solveGrid facts20_8 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts20_9 : List (SolvedCross 20 9) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled20_9 : ImpossibleSlice 20 9 :=
  solveGrid facts20_9 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts20_10 : List (SolvedCross 20 10) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled20_10 : ImpossibleSlice 20 10 :=
  solveGrid facts20_10 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts21_0 : List (SolvedCross 21 0) := [
groupProof (-10) 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(22,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled21_0 : ImpossibleSlice 21 0 :=
  solveGrid facts21_0 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts21_1 : List (SolvedCross 21 1) := [
groupProof (-10) 0x1000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(21,0,0,[1,1]),(23,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-9) 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(21,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (8) 0x8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(21,5,12,[]),(21,9,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (9) 0x880000000004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(21,5,11,[]),(21,8,11,[]),(22,5,12,[]),(22,9,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (10) 0x220000000000480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(22,5,11,[]),(22,8,11,[]),(23,5,12,[]),(23,9,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled21_1 : ImpossibleSlice 21 1 :=
  solveGrid facts21_1 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts21_2 : List (SolvedCross 21 2) := [
groupProof (-10) 0x4000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(21,0,0,[1,1]),(22,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled21_2 : ImpossibleSlice 21 2 :=
  solveGrid facts21_2 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts21_3 : List (SolvedCross 21 3) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled21_3 : ImpossibleSlice 21 3 :=
  solveGrid facts21_3 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts21_4 : List (SolvedCross 21 4) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled21_4 : ImpossibleSlice 21 4 :=
  solveGrid facts21_4 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts21_5 : List (SolvedCross 21 5) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled21_5 : ImpossibleSlice 21 5 :=
  solveGrid facts21_5 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts21_6 : List (SolvedCross 21 6) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled21_6 : ImpossibleSlice 21 6 :=
  solveGrid facts21_6 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts21_7 : List (SolvedCross 21 7) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled21_7 : ImpossibleSlice 21 7 :=
  solveGrid facts21_7 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts21_8 : List (SolvedCross 21 8) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled21_8 : ImpossibleSlice 21 8 :=
  solveGrid facts21_8 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts21_9 : List (SolvedCross 21 9) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled21_9 : ImpossibleSlice 21 9 :=
  solveGrid facts21_9 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts21_10 : List (SolvedCross 21 10) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled21_10 : ImpossibleSlice 21 10 :=
  solveGrid facts21_10 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts22_0 : List (SolvedCross 22 0) := [
groupProof (-11) 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(22,1,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled22_0 : ImpossibleSlice 22 0 :=
  solveGrid facts22_0 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts22_1 : List (SolvedCross 22 1) := [
groupProof (-11) 0x4000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(24,0,0,[1,1]),(24,1,0,[1,1]),(25,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 12 (by decide +kernel) (by decide +kernel))),
groupProof (-9) 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(22,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (9) 0x880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(22,5,12,[]),(22,9,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (10) 0x220000000000480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(22,5,11,[]),(22,8,11,[]),(23,5,12,[]),(23,9,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (11) 0x220000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(23,5,11,[]),(23,8,11,[]),(24,5,12,[]),(24,9,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled22_1 : ImpossibleSlice 22 1 :=
  solveGrid facts22_1 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts22_2 : List (SolvedCross 22 2) := [
groupProof (-11) 0x1000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(22,1,0,[1,1]),(23,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-10) 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(22,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled22_2 : ImpossibleSlice 22 2 :=
  solveGrid facts22_2 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts22_3 : List (SolvedCross 22 3) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled22_3 : ImpossibleSlice 22 3 :=
  solveGrid facts22_3 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts22_4 : List (SolvedCross 22 4) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled22_4 : ImpossibleSlice 22 4 :=
  solveGrid facts22_4 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts22_5 : List (SolvedCross 22 5) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled22_5 : ImpossibleSlice 22 5 :=
  solveGrid facts22_5 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts22_6 : List (SolvedCross 22 6) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled22_6 : ImpossibleSlice 22 6 :=
  solveGrid facts22_6 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts22_7 : List (SolvedCross 22 7) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled22_7 : ImpossibleSlice 22 7 :=
  solveGrid facts22_7 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts22_8 : List (SolvedCross 22 8) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled22_8 : ImpossibleSlice 22 8 :=
  solveGrid facts22_8 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts22_9 : List (SolvedCross 22 9) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled22_9 : ImpossibleSlice 22 9 :=
  solveGrid facts22_9 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts22_10 : List (SolvedCross 22 10) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled22_10 : ImpossibleSlice 22 10 :=
  solveGrid facts22_10 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts22_11 : List (SolvedCross 22 11) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled22_11 : ImpossibleSlice 22 11 :=
  solveGrid facts22_11 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts23_0 : List (SolvedCross 23 0) := [
groupProof (-11) 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(24,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled23_0 : ImpossibleSlice 23 0 :=
  solveGrid facts23_0 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts23_1 : List (SolvedCross 23 1) := [
groupProof (-11) 0x4000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(23,0,0,[1,1]),(25,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-10) 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(23,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (10) 0x220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(23,5,12,[]),(23,9,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (11) 0x220000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(23,5,11,[]),(23,8,11,[]),(24,5,12,[]),(24,9,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled23_1 : ImpossibleSlice 23 1 :=
  solveGrid facts23_1 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts23_2 : List (SolvedCross 23 2) := [
groupProof (-11) 0x1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(23,0,0,[1,1]),(24,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled23_2 : ImpossibleSlice 23 2 :=
  solveGrid facts23_2 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts23_3 : List (SolvedCross 23 3) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled23_3 : ImpossibleSlice 23 3 :=
  solveGrid facts23_3 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts23_4 : List (SolvedCross 23 4) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled23_4 : ImpossibleSlice 23 4 :=
  solveGrid facts23_4 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts23_5 : List (SolvedCross 23 5) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled23_5 : ImpossibleSlice 23 5 :=
  solveGrid facts23_5 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts23_6 : List (SolvedCross 23 6) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled23_6 : ImpossibleSlice 23 6 :=
  solveGrid facts23_6 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts23_7 : List (SolvedCross 23 7) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled23_7 : ImpossibleSlice 23 7 :=
  solveGrid facts23_7 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts23_8 : List (SolvedCross 23 8) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled23_8 : ImpossibleSlice 23 8 :=
  solveGrid facts23_8 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts23_9 : List (SolvedCross 23 9) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled23_9 : ImpossibleSlice 23 9 :=
  solveGrid facts23_9 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts23_10 : List (SolvedCross 23 10) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled23_10 : ImpossibleSlice 23 10 :=
  solveGrid facts23_10 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts23_11 : List (SolvedCross 23 11) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled23_11 : ImpossibleSlice 23 11 :=
  solveGrid facts23_11 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts24_0 : List (SolvedCross 24 0) := [
groupProof (-12) 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(24,1,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled24_0 : ImpossibleSlice 24 0 :=
  solveGrid facts24_0 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts24_1 : List (SolvedCross 24 1) := [
groupProof (-12) 0x10000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(26,0,0,[1,1]),(26,1,0,[1,1]),(27,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (shapeFromParts (by decide +kernel) (splitAll 12 (by decide +kernel) (by decide +kernel))),
groupProof (-10) 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(24,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (11) 0x220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(24,5,12,[]),(24,9,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (12) 0x880000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(24,5,11,[]),(24,8,11,[]),(25,5,12,[]),(25,9,12,[])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled24_1 : ImpossibleSlice 24 1 :=
  solveGrid facts24_1 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts24_2 : List (SolvedCross 24 2) := [
groupProof (-12) 0x4000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(24,1,0,[1,1]),(25,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel),
groupProof (-11) 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [
checkedPack [
(24,0,0,[1,1])] (by decide +kernel)] (by decide +kernel) (by decide +kernel)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled24_2 : ImpossibleSlice 24 2 :=
  solveGrid facts24_2 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts24_3 : List (SolvedCross 24 3) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled24_3 : ImpossibleSlice 24 3 :=
  solveGrid facts24_3 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts24_4 : List (SolvedCross 24 4) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled24_4 : ImpossibleSlice 24 4 :=
  solveGrid facts24_4 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts24_5 : List (SolvedCross 24 5) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled24_5 : ImpossibleSlice 24 5 :=
  solveGrid facts24_5 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts24_6 : List (SolvedCross 24 6) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled24_6 : ImpossibleSlice 24 6 :=
  solveGrid facts24_6 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts24_7 : List (SolvedCross 24 7) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled24_7 : ImpossibleSlice 24 7 :=
  solveGrid facts24_7 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts24_8 : List (SolvedCross 24 8) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled24_8 : ImpossibleSlice 24 8 :=
  solveGrid facts24_8 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts24_9 : List (SolvedCross 24 9) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled24_9 : ImpossibleSlice 24 9 :=
  solveGrid facts24_9 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts24_10 : List (SolvedCross 24 10) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled24_10 : ImpossibleSlice 24 10 :=
  solveGrid facts24_10 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts24_11 : List (SolvedCross 24 11) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled24_11 : ImpossibleSlice 24 11 :=
  solveGrid facts24_11 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def facts24_12 : List (SolvedCross 24 12) := [

]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem ruled24_12 : ImpossibleSlice 24 12 :=
  solveGrid facts24_12 (splitAll 10 (by decide +kernel) (splitAll 10 (by decide +kernel) (by decide +kernel)))


theorem excluded1 (slope : ℕ) (bound : 2*slope ≤ 1) : ImpossibleSlice 1 slope := by
  have upper : slope ≤ 0 := by omega
  interval_cases slope
  · exact ruled1_0

theorem excluded2 (slope : ℕ) (bound : 2*slope ≤ 2) : ImpossibleSlice 2 slope := by
  have upper : slope ≤ 1 := by omega
  interval_cases slope
  · exact ruled2_0
  · exact ruled2_1

theorem excluded3 (slope : ℕ) (bound : 2*slope ≤ 3) : ImpossibleSlice 3 slope := by
  have upper : slope ≤ 1 := by omega
  interval_cases slope
  · exact ruled3_0
  · exact ruled3_1

theorem excluded4 (slope : ℕ) (bound : 2*slope ≤ 4) : ImpossibleSlice 4 slope := by
  have upper : slope ≤ 2 := by omega
  interval_cases slope
  · exact ruled4_0
  · exact ruled4_1
  · exact ruled4_2

theorem excluded5 (slope : ℕ) (bound : 2*slope ≤ 5) : ImpossibleSlice 5 slope := by
  have upper : slope ≤ 2 := by omega
  interval_cases slope
  · exact ruled5_0
  · exact ruled5_1
  · exact ruled5_2

theorem excluded6 (slope : ℕ) (bound : 2*slope ≤ 6) : ImpossibleSlice 6 slope := by
  have upper : slope ≤ 3 := by omega
  interval_cases slope
  · exact ruled6_0
  · exact ruled6_1
  · exact ruled6_2
  · exact ruled6_3

theorem excluded7 (slope : ℕ) (bound : 2*slope ≤ 7) : ImpossibleSlice 7 slope := by
  have upper : slope ≤ 3 := by omega
  interval_cases slope
  · exact ruled7_0
  · exact ruled7_1
  · exact ruled7_2
  · exact ruled7_3

theorem excluded8 (slope : ℕ) (bound : 2*slope ≤ 8) : ImpossibleSlice 8 slope := by
  have upper : slope ≤ 4 := by omega
  interval_cases slope
  · exact ruled8_0
  · exact ruled8_1
  · exact ruled8_2
  · exact ruled8_3
  · exact ruled8_4

theorem excluded9 (slope : ℕ) (bound : 2*slope ≤ 9) : ImpossibleSlice 9 slope := by
  have upper : slope ≤ 4 := by omega
  interval_cases slope
  · exact ruled9_0
  · exact ruled9_1
  · exact ruled9_2
  · exact ruled9_3
  · exact ruled9_4

theorem excluded10 (slope : ℕ) (bound : 2*slope ≤ 10) : ImpossibleSlice 10 slope := by
  have upper : slope ≤ 5 := by omega
  interval_cases slope
  · exact ruled10_0
  · exact ruled10_1
  · exact ruled10_2
  · exact ruled10_3
  · exact ruled10_4
  · exact ruled10_5

theorem excluded11 (slope : ℕ) (bound : 2*slope ≤ 11) : ImpossibleSlice 11 slope := by
  have upper : slope ≤ 5 := by omega
  interval_cases slope
  · exact ruled11_0
  · exact ruled11_1
  · exact ruled11_2
  · exact ruled11_3
  · exact ruled11_4
  · exact ruled11_5

theorem excluded12 (slope : ℕ) (bound : 2*slope ≤ 12) : ImpossibleSlice 12 slope := by
  have upper : slope ≤ 6 := by omega
  interval_cases slope
  · exact ruled12_0
  · exact ruled12_1
  · exact ruled12_2
  · exact ruled12_3
  · exact ruled12_4
  · exact ruled12_5
  · exact ruled12_6

theorem excluded13 (slope : ℕ) (bound : 2*slope ≤ 13) : ImpossibleSlice 13 slope := by
  have upper : slope ≤ 6 := by omega
  interval_cases slope
  · exact ruled13_0
  · exact ruled13_1
  · exact ruled13_2
  · exact ruled13_3
  · exact ruled13_4
  · exact ruled13_5
  · exact ruled13_6

theorem excluded14 (slope : ℕ) (bound : 2*slope ≤ 14) : ImpossibleSlice 14 slope := by
  have upper : slope ≤ 7 := by omega
  interval_cases slope
  · exact ruled14_0
  · exact ruled14_1
  · exact ruled14_2
  · exact ruled14_3
  · exact ruled14_4
  · exact ruled14_5
  · exact ruled14_6
  · exact ruled14_7

theorem excluded15 (slope : ℕ) (bound : 2*slope ≤ 15) : ImpossibleSlice 15 slope := by
  have upper : slope ≤ 7 := by omega
  interval_cases slope
  · exact ruled15_0
  · exact ruled15_1
  · exact ruled15_2
  · exact ruled15_3
  · exact ruled15_4
  · exact ruled15_5
  · exact ruled15_6
  · exact ruled15_7

theorem excluded16 (slope : ℕ) (bound : 2*slope ≤ 16) : ImpossibleSlice 16 slope := by
  have upper : slope ≤ 8 := by omega
  interval_cases slope
  · exact ruled16_0
  · exact ruled16_1
  · exact ruled16_2
  · exact ruled16_3
  · exact ruled16_4
  · exact ruled16_5
  · exact ruled16_6
  · exact ruled16_7
  · exact ruled16_8

theorem excluded17 (slope : ℕ) (bound : 2*slope ≤ 17) : ImpossibleSlice 17 slope := by
  have upper : slope ≤ 8 := by omega
  interval_cases slope
  · exact ruled17_0
  · exact ruled17_1
  · exact ruled17_2
  · exact ruled17_3
  · exact ruled17_4
  · exact ruled17_5
  · exact ruled17_6
  · exact ruled17_7
  · exact ruled17_8

theorem excluded18 (slope : ℕ) (bound : 2*slope ≤ 18) : ImpossibleSlice 18 slope := by
  have upper : slope ≤ 9 := by omega
  interval_cases slope
  · exact ruled18_0
  · exact ruled18_1
  · exact ruled18_2
  · exact ruled18_3
  · exact ruled18_4
  · exact ruled18_5
  · exact ruled18_6
  · exact ruled18_7
  · exact ruled18_8
  · exact ruled18_9

theorem excluded19 (slope : ℕ) (bound : 2*slope ≤ 19) : ImpossibleSlice 19 slope := by
  have upper : slope ≤ 9 := by omega
  interval_cases slope
  · exact ruled19_0
  · exact ruled19_1
  · exact ruled19_2
  · exact ruled19_3
  · exact ruled19_4
  · exact ruled19_5
  · exact ruled19_6
  · exact ruled19_7
  · exact ruled19_8
  · exact ruled19_9

theorem excluded20 (slope : ℕ) (bound : 2*slope ≤ 20) : ImpossibleSlice 20 slope := by
  have upper : slope ≤ 10 := by omega
  interval_cases slope
  · exact ruled20_0
  · exact ruled20_1
  · exact ruled20_2
  · exact ruled20_3
  · exact ruled20_4
  · exact ruled20_5
  · exact ruled20_6
  · exact ruled20_7
  · exact ruled20_8
  · exact ruled20_9
  · exact ruled20_10

theorem excluded21 (slope : ℕ) (bound : 2*slope ≤ 21) : ImpossibleSlice 21 slope := by
  have upper : slope ≤ 10 := by omega
  interval_cases slope
  · exact ruled21_0
  · exact ruled21_1
  · exact ruled21_2
  · exact ruled21_3
  · exact ruled21_4
  · exact ruled21_5
  · exact ruled21_6
  · exact ruled21_7
  · exact ruled21_8
  · exact ruled21_9
  · exact ruled21_10

theorem excluded22 (slope : ℕ) (bound : 2*slope ≤ 22) : ImpossibleSlice 22 slope := by
  have upper : slope ≤ 11 := by omega
  interval_cases slope
  · exact ruled22_0
  · exact ruled22_1
  · exact ruled22_2
  · exact ruled22_3
  · exact ruled22_4
  · exact ruled22_5
  · exact ruled22_6
  · exact ruled22_7
  · exact ruled22_8
  · exact ruled22_9
  · exact ruled22_10
  · exact ruled22_11

theorem excluded23 (slope : ℕ) (bound : 2*slope ≤ 23) : ImpossibleSlice 23 slope := by
  have upper : slope ≤ 11 := by omega
  interval_cases slope
  · exact ruled23_0
  · exact ruled23_1
  · exact ruled23_2
  · exact ruled23_3
  · exact ruled23_4
  · exact ruled23_5
  · exact ruled23_6
  · exact ruled23_7
  · exact ruled23_8
  · exact ruled23_9
  · exact ruled23_10
  · exact ruled23_11

theorem excluded24 (slope : ℕ) (bound : 2*slope ≤ 24) : ImpossibleSlice 24 slope := by
  have upper : slope ≤ 12 := by omega
  interval_cases slope
  · exact ruled24_0
  · exact ruled24_1
  · exact ruled24_2
  · exact ruled24_3
  · exact ruled24_4
  · exact ruled24_5
  · exact ruled24_6
  · exact ruled24_7
  · exact ruled24_8
  · exact ruled24_9
  · exact ruled24_10
  · exact ruled24_11
  · exact ruled24_12

theorem all_shapes (first slope : ℕ) (positive : 0 < first) (upper : first ≤ 24)
    (bound : 2*slope ≤ first) : ImpossibleSlice first slope := by
  interval_cases first
  · exact excluded1 slope bound
  · exact excluded2 slope bound
  · exact excluded3 slope bound
  · exact excluded4 slope bound
  · exact excluded5 slope bound
  · exact excluded6 slope bound
  · exact excluded7 slope bound
  · exact excluded8 slope bound
  · exact excluded9 slope bound
  · exact excluded10 slope bound
  · exact excluded11 slope bound
  · exact excluded12 slope bound
  · exact excluded13 slope bound
  · exact excluded14 slope bound
  · exact excluded15 slope bound
  · exact excluded16 slope bound
  · exact excluded17 slope bound
  · exact excluded18 slope bound
  · exact excluded19 slope bound
  · exact excluded20 slope bound
  · exact excluded21 slope bound
  · exact excluded22 slope bound
  · exact excluded23 slope bound
  · exact excluded24 slope bound

end QuadraticPowerDisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390459.main) :=
  QuadraticPowerDisproof.disprove_with QuadraticPowerDisproof.all_shapes
