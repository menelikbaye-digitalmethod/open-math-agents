import OMAReductions.R_oeis_a370394_R1

namespace OMA.R_oeis_a370394_R1_H2_R2

open OMA.S_oeis_a370394

def H1 : Prop := ∀ height unit divisions : ℕ, 3 ≤ height → Odd unit → ¬3 ∣ unit → 2 ≤ divisions → divisions < height →
  let start := 3 ^ height * unit
  let top := 5 ^ (height + 1) * unit + 1
  let trough := top / 3 ^ divisions
  (∀ index < divisions, Even (top / 3 ^ index)) → Odd trough → ¬3 ∣ trough →
  start ≤ trough → start ≤ (5 * trough + 1) / 9 → ∃ time : ℕ, f^[time] ((5 * trough + 1) / 9) < start

def H2 : Prop := ∀ height unit divisions nextHeight nextUnit : ℕ, 3 ≤ height → Odd unit → ¬3 ∣ unit →
  2 ≤ divisions → divisions < height → 0 < nextHeight → Odd nextUnit → ¬3 ∣ nextUnit →
  let start := 3 ^ height * unit
  let top := 5 ^ (height + 1) * unit + 1
  let trough := top / 3 ^ divisions
  (∀ index < divisions, Even (top / 3 ^ index)) → trough = 3 ^ nextHeight * nextUnit →
  start ≤ trough → start ≤ (5 ^ (nextHeight + 1) * nextUnit + 1) / 9 →
  ∃ time : ℕ, f^[time] ((5 ^ (nextHeight + 1) * nextUnit + 1) / 9) < start

theorem odd_step {value : ℕ} (odd : Odd value) : f value = 5 * value + 1 := by
  simp [f, Nat.odd_iff.mp odd]

theorem even_step {value : ℕ} (even : Even value) : f value = value / 3 := by
  simp [f, Nat.even_iff.mp even]

theorem two_at_triple {value : ℕ} (odd : Odd value) : f^[2] (3 * value) = 5 * value := by
  have residue := Nat.odd_iff.mp odd
  rw [show (2 : ℕ) = 1 + 1 by decide, Function.iterate_succ_apply, Function.iterate_one,
    odd_step ((show Odd (3 : ℕ) by decide).mul odd), even_step (Nat.even_iff.mpr (by omega))]
  omega

theorem rise (steps rest unit : ℕ) (odd : Odd unit) :
    f^[2 * steps] (3 ^ (rest + steps) * unit) = 3 ^ rest * (5 ^ steps * unit) := by
  induction steps generalizing unit with
  | zero => simp
  | succ steps induction =>
    have good : Odd (5 * unit) := (show Odd (5 : ℕ) by decide).mul odd
    have parity : Odd (3 ^ (rest + steps) * unit) := ((show Odd (3 : ℕ) by decide).pow).mul odd
    have shape : 3 ^ (rest + steps.succ) * unit = 3 * (3 ^ (rest + steps) * unit) := by rw [Nat.add_succ, pow_succ]; ac_rfl
    rw [show 2 * steps.succ = 2 * steps + 2 by omega, Function.iterate_add_apply, shape, two_at_triple parity,
      show 5 * (3 ^ (rest + steps) * unit) = 3 ^ (rest + steps) * (5 * unit) by ac_rfl, induction _ good, pow_succ]
    ac_rfl

theorem initial_growth {height unit time : ℕ} (odd : Odd unit) (within : time ≤ 2 * height) :
    3 ^ height * unit ≤ f^[time] (3 ^ height * unit) := by
  let block := time / 2
  let rest := height - block
  have split : rest + block = height := by dsimp [rest, block]; omega
  have peak : f^[2 * block] (3 ^ height * unit) = 3 ^ rest * (5 ^ block * unit) := split ▸ rise block rest unit odd
  have bound : 3 ^ height * unit ≤ 3 ^ rest * (5 ^ block * unit) := by
    calc
      3 ^ height * unit = 3 ^ rest * (3 ^ block * unit) := by rw [← split, pow_add, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right unit (Nat.pow_le_pow_left (by decide) block))
  by_cases pair : time = 2 * block
  · rw [pair, peak]; exact bound
  · have timeEq : time = (2 * block).succ := by dsimp [block] at *; omega
    have peakOdd : Odd (3 ^ rest * (5 ^ block * unit)) := ((show Odd (3 : ℕ) by decide).pow).mul (((show Odd (5 : ℕ) by decide).pow).mul odd)
    rw [timeEq, Function.iterate_succ_apply', peak, odd_step peakOdd]
    omega

theorem target_residue {height unit : ℕ} (large : 3 ≤ height) (odd : Odd unit) : (3 ^ height * unit) % 54 = 27 := by
  have split : height = 3 + (height - 3) := by omega
  have parity : Odd (3 ^ (height - 3) * unit) := ((show Odd (3 : ℕ) by decide).pow).mul odd
  obtain ⟨index, form⟩ := parity
  calc
    (3 ^ height * unit) % 54 = (27 * (3 ^ (height - 3) * unit)) % 54 := by
      conv_lhs => rw [split, pow_add, Nat.mul_assoc]
      norm_num
    _ = 27 := by rw [form]; omega

theorem no_uniform_bound (bound : ℕ) : ∃ number : ℕ, number % 54 = 27 ∧ ∀ time ≤ bound, number ≤ f^[time] number := by
  refine ⟨3 ^ (bound + 3) * 1, target_residue (by omega) (by decide), ?_⟩
  intro time within
  exact initial_growth (by decide) (by omega)

theorem word_even (digits : List ℕ) (legal : ∀ digit ∈ digits, digit = 0 ∨ digit = 2) : Even (Nat.ofDigits 3 digits) := by
  induction digits with
  | nil => decide
  | cons head tail induction =>
    have headLegal := legal head (by simp)
    have tailEven := induction (fun digit member => legal digit (by simp [member]))
    rw [Nat.ofDigits_cons]
    apply Even.add _ (tailEven.mul_left 3)
    rcases headLegal with rfl | rfl <;> decide

theorem even_word_run (digits : List ℕ) (tail : ℕ) (even : Even tail) (legal : ∀ digit ∈ digits, digit = 0 ∨ digit = 2) :
    f^[digits.length + 1] (Nat.ofDigits 3 digits + 3 ^ digits.length * tail) = tail / 3 := by
  induction digits with
  | nil => simpa using even_step even
  | cons head digits induction =>
    have headLegal := legal head (by simp)
    have tailLegal : ∀ digit ∈ digits, digit = 0 ∨ digit = 2 := fun digit member => legal digit (by simp [member])
    let next := Nat.ofDigits 3 digits + 3 ^ digits.length * tail
    have nextEven : Even next := (word_even _ tailLegal).add (even.mul_left _)
    have shape : Nat.ofDigits 3 (head :: digits) + 3 ^ (head :: digits).length * tail = head + 3 * next := by
      simp only [Nat.ofDigits_cons, List.length_cons, pow_succ, next]; ring
    have one : f (head + 3 * next) = next := by
      have headEven : Even head := by rcases headLegal with rfl | rfl <;> decide
      rw [even_step (headEven.add (nextEven.mul_left _))]
      omega
    rw [shape, List.length_cons, Function.iterate_succ_apply, one]
    exact induction tailLegal

theorem slope_gap (height : ℕ) (large : 3 ≤ height) : 5 ^ (height + 1) + 1 < 3 ^ height * 3 ^ height := by
  obtain ⟨extra, rfl⟩ : ∃ extra : ℕ, height = 3 + extra := ⟨height - 3, by omega⟩
  induction extra with
  | zero => decide
  | succ extra induction =>
    have lower := induction (by omega)
    rw [show 3 + extra.succ + 1 = (3 + extra + 1) + 1 by omega, pow_succ,
      show 3 + extra.succ = (3 + extra) + 1 by omega, pow_succ 3]
    nlinarith only [lower, Nat.zero_le (3 ^ (3 + extra) * 3 ^ (3 + extra))]

theorem word_descent {height unit : ℕ} (large : 3 ≤ height) (odd : Odd unit)
    (digits : List ℕ) (length : digits.length + 1 = height) (legal : ∀ digit ∈ digits, digit = 0 ∨ digit = 2)
    (residue : (5 ^ (height + 1) * unit + 1) % (3 ^ digits.length) = Nat.ofDigits 3 digits) :
    f^[3 * height + 1] (3 ^ height * unit) < 3 ^ height * unit := by
  let top := 5 ^ (height + 1) * unit + 1
  let tail := top / 3 ^ digits.length
  have decomposition : Nat.ofDigits 3 digits + 3 ^ digits.length * tail = top := by
    rw [← residue]; exact Nat.mod_add_div top _
  have oddProd : Odd (5 ^ (height + 1) * unit) := ((show Odd (5 : ℕ) by decide).pow).mul odd
  have topEven : Even top := by apply Nat.even_iff.mpr; have := Nat.odd_iff.mp oddProd; dsimp [top]; omega
  have lowerEven := word_even digits legal
  have tailEven : Even tail := by
    have both : Even (Nat.ofDigits 3 digits + 3 ^ digits.length * tail) := decomposition ▸ topEven
    have part : Even (3 ^ digits.length * tail) := by simpa [Nat.even_add, lowerEven] using both
    exact (Nat.even_mul.mp part).resolve_left (fun wrong => ((show Odd (3 : ℕ) by decide).pow).not_two_dvd_nat wrong.two_dvd)
  have start : f^[2 * height] (3 ^ height * unit) = 5 ^ height * unit := by simpa using rise height 0 unit odd
  have peakOdd : Odd (5 ^ height * unit) := ((show Odd (5 : ℕ) by decide).pow).mul odd
  have takeoff : f (5 ^ height * unit) = top := by rw [odd_step peakOdd]; dsimp [top]; rw [pow_succ]; ring
  have landed : f^[3 * height + 1] (3 ^ height * unit) = top / (3 ^ height) := by
    rw [show 3 * height + 1 = (digits.length + 1 + 1) + 2 * height by omega,
      Function.iterate_add_apply, start, Function.iterate_succ_apply, takeoff]
    conv_lhs => rw [← decomposition, even_word_run _ _ tailEven legal]
    dsimp only [tail]; rw [Nat.div_div_eq_div_mul, ← pow_succ, length]
  rw [landed, Nat.div_lt_iff_lt_mul (by positivity)]
  have positive : 0 < unit := by have := Nat.odd_iff.mp odd; omega
  have bound := Nat.mul_lt_mul_of_pos_right (slope_gap height large) positive
  dsimp [top]
  nlinarith only [bound, positive]

theorem lift_word {coeff modulus : ℕ} (positive : 0 < modulus) (coprime : coeff.Coprime modulus) (remainder bound : ℕ) :
    ∃ unit : ℕ, bound < unit ∧ coeff * unit + 1 ≡ remainder [MOD modulus] := by
  let : NeZero modulus := ⟨positive.ne'⟩
  let multiplier := ZMod.unitOfCoprime coeff coprime
  let root : ZMod modulus := ((remainder : ZMod modulus) - 1) * ((multiplier⁻¹ : (ZMod modulus)ˣ) : ZMod modulus)
  let unit := root.val + modulus * (bound + 1)
  have enough : bound + 1 ≤ modulus * (bound + 1) := by simpa using Nat.mul_le_mul_right (bound + 1) positive
  refine ⟨unit, by dsimp [unit]; omega, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  have rep : (unit : ZMod modulus) = root := by simp [unit]
  have inverse : (coeff : ZMod modulus) * ((multiplier⁻¹ : (ZMod modulus)ˣ) : ZMod modulus) = 1 := by
    change ((ZMod.unitOfCoprime coeff coprime : (ZMod modulus)ˣ) : ZMod modulus) * ((multiplier⁻¹ : (ZMod modulus)ˣ) : ZMod modulus) = 1
    simp [multiplier]
  push_cast
  rw [rep]
  dsimp only [root]
  rw [show (coeff : ZMod modulus) * (((remainder : ZMod modulus) - 1) * ((multiplier⁻¹ : (ZMod modulus)ˣ) : ZMod modulus)) =
      ((remainder : ZMod modulus) - 1) * ((coeff : ZMod modulus) * ((multiplier⁻¹ : (ZMod modulus)ˣ) : ZMod modulus)) by ac_rfl,
    inverse, mul_one, sub_add_cancel]

theorem realizes_every_word {height : ℕ} (large : 3 ≤ height) (digits : List ℕ)
    (length : digits.length + 1 = height) (legal : ∀ digit ∈ digits, digit = 0 ∨ digit = 2) (bound : ℕ) :
    ∃ unit : ℕ, bound < unit ∧ Odd unit ∧ ¬3 ∣ unit ∧ (3 ^ height * unit) % 54 = 27 ∧
      (5 ^ (height + 1) * unit + 1) % (3 ^ digits.length) = Nat.ofDigits 3 digits ∧
      f^[3 * height + 1] (3 ^ height * unit) < 3 ^ height * unit := by
  let modulus := 3 ^ digits.length
  let coeff := 5 ^ (height + 1)
  have coprime : coeff.Coprime (2 * modulus) := Nat.coprime_mul_iff_right.mpr
    ⟨(show Nat.Coprime 5 2 by decide).pow_left _, ((show Nat.Coprime 5 3 by decide).pow_left _).pow_right _⟩
  obtain ⟨unit, bigger, congruence⟩ := lift_word (modulus := 2 * modulus) (by dsimp [modulus]; positivity) coprime (Nat.ofDigits 3 digits) bound
  have two := congruence.of_dvd (Nat.dvd_mul_right 2 modulus)
  change (coeff * unit + 1) % 2 = Nat.ofDigits 3 digits % 2 at two
  have coeffOdd : coeff % 2 = 1 := Nat.odd_iff.mp (show Odd (5 : ℕ) by decide).pow
  rw [Nat.even_iff.mp (word_even digits legal), Nat.add_mod, Nat.mul_mod, coeffOdd, one_mul] at two
  have unitOdd : Odd unit := Nat.odd_iff.mpr (by omega)
  have fit : Nat.ofDigits 3 digits < modulus := Nat.ofDigits_lt_base_pow_length (by decide) (fun digit member => by rcases legal digit member with rfl | rfl <;> decide)
  have matching := congruence.of_dvd (Nat.dvd_mul_left modulus 2)
  change (coeff * unit + 1) % modulus = Nat.ofDigits 3 digits % modulus at matching
  rw [Nat.mod_eq_of_lt fit] at matching
  have nondivides : ¬3 ∣ unit := by
    intro divides
    have three : 3 ∣ modulus := dvd_pow_self 3 (by omega : digits.length ≠ 0)
    have last := congruence.of_dvd (three.trans (Nat.dvd_mul_left modulus 2))
    change (coeff * unit + 1) % 3 = Nat.ofDigits 3 digits % 3 at last
    have mult := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right divides coeff)
    rw [Nat.add_mod, mult] at last
    cases digits with
    | nil => simp at length; omega
    | cons head tail =>
      have hd := legal head (by simp)
      rw [Nat.ofDigits_cons, Nat.add_mul_mod_self_left] at last
      rcases hd with rfl | rfl <;> norm_num at last
  exact ⟨unit, bigger, unitOdd, nondivides, target_residue large unitOdd, matching, word_descent large unitOdd digits length legal matching⟩

theorem floor_chain {top length : ℕ} (even : ∀ index < length, Even (top / 3 ^ index)) {index : ℕ} (within : index ≤ length) :
    f^[index] top = top / 3 ^ index := by
  induction index with
  | zero => simp
  | succ index induction =>
    rw [Function.iterate_succ_apply', induction (by omega), even_step (even index (by omega)), Nat.div_div_eq_div_mul, ← pow_succ]

theorem division_decreases (top : ℕ) {index length : ℕ} (within : index ≤ length) : top / 3 ^ length ≤ top / 3 ^ index := by
  calc
    top / 3 ^ length = (top / 3 ^ index) / 3 ^ (length - index) := by rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le within]
    _ ≤ _ := Nat.div_le_self _ _

theorem accelerated_block {height unit divisions : ℕ} (odd : Odd unit)
    (even : ∀ index < divisions, Even ((5 ^ (height + 1) * unit + 1) / 3 ^ index)) :
    let start := 3 ^ height * unit
    let exit := (5 ^ (height + 1) * unit + 1) / 3 ^ divisions
    let duration := 2 * height + 1 + divisions
    f^[duration] start = exit ∧ ∀ time ≤ duration, min start exit ≤ f^[time] start := by
  let start := 3 ^ height * unit
  let top := 5 ^ (height + 1) * unit + 1
  have peak : f^[2 * height] start = 5 ^ height * unit := by simpa [start] using rise height 0 unit odd
  have topAt : f^[2 * height + 1] start = top := by
    rw [Function.iterate_succ_apply', peak, odd_step (((show Odd (5 : ℕ) by decide).pow).mul odd)]
    dsimp [top]; rw [pow_succ]; ring
  have part (index : ℕ) (inside : index ≤ divisions) : f^[2 * height + 1 + index] start = top / 3 ^ index := by
    rw [Nat.add_comm (2 * height + 1) index, Function.iterate_add_apply, topAt]
    exact floor_chain even inside
  refine ⟨part _ le_rfl, ?_⟩
  intro time within
  by_cases rising : time ≤ 2 * height
  · exact (min_le_left _ _).trans (initial_growth odd rising)
  · let index := time - (2 * height + 1)
    have value : time = 2 * height + 1 + index := by dsimp [index]; omega
    have inside : index ≤ divisions := by dsimp [index]; omega
    change min start (top / 3 ^ divisions) ≤ f^[time] start
    rw [value, part index inside]
    exact (min_le_right _ _).trans (division_decreases top inside)

theorem peak_coprime {height unit : ℕ} (good : ¬3 ∣ unit) : ¬3 ∣ 5 ^ height * unit := by
  intro divides
  rcases Nat.prime_three.dvd_mul.mp divides with part | part
  · exact (by decide : ¬3 ∣ 5) (Nat.prime_three.dvd_of_dvd_pow part)
  · exact good part

theorem first_two_even {peak : ℕ} (odd : Odd peak) (good : ¬3 ∣ peak) : ∀ index < 2, Even ((5 * peak + 1) / 3 ^ index) := by
  have parity := Nat.odd_iff.mp odd
  intro index inside
  interval_cases index <;> apply Nat.even_iff.mpr <;> norm_num <;> omega

theorem two_floors {height unit : ℕ} (odd : Odd unit) (good : ¬3 ∣ unit) :
    let start := 3 ^ height * unit
    let exit := (5 ^ (height + 1) * unit + 1) / 9
    f^[2 * height + 3] start = exit ∧ ∀ time ≤ 2 * height + 3, min start exit ≤ f^[time] start := by
  have parity : Odd (5 ^ height * unit) := ((show Odd (5 : ℕ) by decide).pow).mul odd
  apply accelerated_block (divisions := 2) odd
  simpa only [pow_succ, Nat.mul_comm (5 ^ height) 5, Nat.mul_assoc] using first_two_even parity (peak_coprime good)

theorem three_split {value : ℕ} (positive : 0 < value) : ∃ height unit : ℕ, value = 3 ^ height * unit ∧ ¬3 ∣ unit := by
  let height := padicValNat 3 value
  obtain ⟨unit, shape⟩ := (pow_padicValNat_dvd : 3 ^ height ∣ value)
  refine ⟨height, unit, shape, ?_⟩
  rintro ⟨rest, equality⟩
  apply pow_succ_padicValNat_not_dvd (p := 3) positive.ne'
  exact ⟨rest, by calc
    value = 3 ^ height * unit := shape
    _ = 3 ^ (height + 1) * rest := by rw [equality, pow_succ]; ac_rfl⟩

theorem target_shape {number : ℕ} (target : number % 54 = 27) :
    ∃ height unit : ℕ, 3 ≤ height ∧ Odd unit ∧ ¬3 ∣ unit ∧ number = 3 ^ height * unit := by
  obtain ⟨height, unit, shape, good⟩ := three_split (value := number) (by omega)
  have odd : Odd number := Nat.odd_iff.mpr (by omega)
  rw [shape] at odd
  have large : 3 ≤ height := by
    by_contra! small
    interval_cases height <;> norm_num at shape <;> omega
  exact ⟨height, unit, large, (Nat.odd_mul.mp odd).2, good, shape⟩

theorem follow {start exit bound duration : ℕ} (travel : f^[duration] start = exit) (later : ∃ time, f^[time] exit < bound) :
    ∃ time, f^[time] start < bound := by
  obtain ⟨time, low⟩ := later
  exact ⟨time + duration, by rw [Function.iterate_add_apply, travel]; exact low⟩

theorem skip_block {start exit bound duration : ℕ} (travel : f^[duration] start = exit ∧ ∀ time ≤ duration, min start exit ≤ f^[time] start)
    (above : bound ≤ start) (still : bound ≤ exit) : (∃ time, f^[time] start < bound) ↔ ∃ time, f^[time] exit < bound := by
  refine ⟨?_, follow travel.1⟩
  rintro ⟨time, below⟩
  have after : duration ≤ time := by
    by_contra! earlier
    exact (not_lt_of_ge ((le_min above still).trans (travel.2 time earlier.le))) below
  have form : time = (time - duration) + duration := by omega
  refine ⟨time - duration, ?_⟩
  conv at below => lhs; rw [form, Function.iterate_add_apply, travel.1]
  exact below

theorem main : H1 → H2 → OMA.R_oeis_a370394_R1.H2 := by
  classical
  intro plain next number target
  obtain ⟨height, unit, large, odd, good, rfl⟩ := target_shape target
  let start := 3 ^ height * unit
  let top := 5 ^ (height + 1) * unit + 1
  have unitPos : 0 < unit := by have := Nat.odd_iff.mp odd; omega
  have early : ∀ index < 2, Even (top / 3 ^ index) := by
    simpa only [top, pow_succ, Nat.mul_comm (5 ^ height) 5, Nat.mul_assoc] using
      first_two_even (((show Odd (5 : ℕ) by decide).pow).mul odd) (peak_coprime good : ¬3 ∣ 5 ^ height * unit)
  by_cases seen : ∃ index : ℕ, index < height ∧ Odd (top / 3 ^ index)
  · let index := Nat.find seen
    have picked : index < height ∧ Odd (top / 3 ^ index) := Nat.find_spec seen
    have even : ∀ smaller < index, Even (top / 3 ^ smaller) := by
      intro smaller inside
      apply Nat.not_odd_iff_even.mp
      exact fun parity => Nat.find_min seen inside ⟨inside.trans picked.1, parity⟩
    have atLeast : 2 ≤ index := by
      by_contra! small
      exact picked.2.not_two_dvd_nat (early index small).two_dvd
    let trough := top / 3 ^ index
    have travel := (accelerated_block (height := height) (divisions := index) odd even).1
    apply follow travel
    by_cases low : trough < start
    · exact ⟨0, by simpa using low⟩
    have troughOdd : Odd trough := picked.2
    by_cases goodNext : ¬3 ∣ trough
    · have further := (two_floors (height := 0) troughOdd goodNext).1
      simp only [pow_zero, one_mul, Nat.zero_add, Nat.mul_zero, pow_one] at further
      apply follow further
      by_cases exitLow : (5 * trough + 1) / 9 < start
      · exact ⟨0, by simpa using exitLow⟩
      · exact plain height unit index large odd good atLeast picked.1 even troughOdd goodNext (le_of_not_gt low) (le_of_not_gt exitLow)
    · have positive : 0 < trough := by have := Nat.odd_iff.mp troughOdd; omega
      obtain ⟨nextHeight, nextUnit, nextShape, nextGood⟩ := three_split positive
      have nextPositive : 0 < nextHeight := by
        by_contra! zero
        have eq : nextHeight = 0 := by omega
        rw [eq, pow_zero, one_mul] at nextShape
        exact goodNext (nextShape ▸ nextGood)
      have nextOdd : Odd nextUnit := (Nat.odd_mul.mp (nextShape ▸ troughOdd)).2
      have further := (two_floors (height := nextHeight) nextOdd nextGood).1
      rw [← nextShape] at further
      apply follow further
      by_cases exitLow : (5 ^ (nextHeight + 1) * nextUnit + 1) / 9 < start
      · exact ⟨0, by simpa using exitLow⟩
      · exact next height unit index nextHeight nextUnit large odd good atLeast picked.1 nextPositive nextOdd nextGood even nextShape
          (le_of_not_gt low) (le_of_not_gt exitLow)
  · have even : ∀ index < height, Even (top / 3 ^ index) := fun index inside => Nat.not_odd_iff_even.mp (fun oddAt => seen ⟨index, inside, oddAt⟩)
    have travel := (accelerated_block (height := height) (divisions := height) odd even).1
    refine ⟨2 * height + 1 + height, ?_⟩
    rw [travel, Nat.div_lt_iff_lt_mul (by positivity)]
    have bound := Nat.mul_lt_mul_of_pos_right (slope_gap height large) unitPos
    nlinarith only [bound, unitPos]

theorem reduction_iff : OMA.R_oeis_a370394_R1.H2 ↔ H1 ∧ H2 := by
  refine ⟨?_, fun both => main both.1 both.2⟩
  intro original
  constructor
  · dsimp only [H1]
    intro height unit divisions large odd _ _ _ even troughOdd troughGood above still
    have low := original (3 ^ height * unit) (target_residue large odd)
    have travel := accelerated_block (height := height) (divisions := divisions) odd even
    have after := (skip_block travel le_rfl above).mp low
    have further := two_floors (height := 0) troughOdd troughGood
    simp only [pow_zero, one_mul, Nat.zero_add, Nat.mul_zero, pow_one] at further
    exact (skip_block further above still).mp after
  · dsimp only [H2]
    intro height unit divisions nextHeight nextUnit large odd _ _ _ _ nextOdd nextGood even nextShape above still
    have low := original (3 ^ height * unit) (target_residue large odd)
    have travel := accelerated_block (height := height) (divisions := divisions) odd even
    have after := (skip_block travel le_rfl above).mp low
    have further := two_floors (height := nextHeight) nextOdd nextGood
    rw [← nextShape] at further
    exact (skip_block further above still).mp after

end OMA.R_oeis_a370394_R1_H2_R2
