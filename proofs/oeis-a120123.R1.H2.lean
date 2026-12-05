import OMAReductions.R_oeis_a120123_R1

-- Credit: @ordinarybob

namespace DigitProductBound

def phiBlock : ℕ → ℕ
  | 0 => 11426360659980638040511494390384334700832359424
  | 1 => 42828619281377273410285352955327013522365235208
  | 2 => 65684090082868452839650367317713585578054799376
  | 3 => 51422812523772833437539023817767101274674735120
  | 4 => 111358852864534904223914548038807461892630560800
  | 5 => 102826030243622471693551213634413589787433818144
  | 6 => 102817732787797817531785272280888862153107406880
  | 7 => 179883522150452009170311738838521603022143995952
  | 8 => 171367414172851918092952214791976700631144550464
  | 9 => 148542688574418411964875412582519875883220713520
  | 10 => 171348009958973909497581213066894998621340700736
  | 11 => 271277562092005018774587021094945359589424615504
  | 12 => 188539080553830961549695789258028657801276096576
  | 13 => 316949602577499576158698132289560773193508245600
  | 14 => 339818967825835978821046166523355124963091800160
  | 15 => 182863622579313245076947930680753636504575918144
  | 16 => 385457595342386588605144759210904954788206870656
  | 17 => 342706898027520790897114734554642125757305995392
  | 18 => 285658951138735176200329230947871686198401712224
  | 19 => 399774739125917691982159352149246748019944308880
  | 20 => 377025055328195041058781840230073497654334279808
  | 21 => 308453231035853955388650401586852803758428340320
  | 22 => 522540303316351625382851407983637177075881050272
  | 23 => 545473783159434722788636931477526258236384329904
  | 24 => 308562012513500960967233591367800210841336529024
  | 25 => 468321698300013263230210555280721762661519736992
  | 26 => 613950992641483384190120943466735250697407975616
  | 27 => 422775219190149185767664074747327579136991871120
  | 28 => 659556315973015841470234045142060025070049755328
  | 29 => 682556545626350163677974713032739273443780051168
  | 30 => 342841116308924806245567074503403930450101977216
  | 31 => 616750100999703230420516842840593086400717820144
  | 32 => 685444394218836013216223938423978356417965134080
  | 33 => 191954362734561214940899198694481979552
  | _ => 0

def phiValue (total : ℕ) : ℕ := phiBlock (total / 16) / 1024 ^ (total % 16) % 1024

def digitFit : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, number, product, total => number == 0 && product == 1 && total == 0
  | places + 1, number, product, total =>
    let digit := number % 10
    digit != 0 && product % digit == 0 && digit ≤ total &&
      digitFit places (number / 10) (product / digit) (total - digit)

def safe (width lower product total : ℕ) : Bool :=
  if product % 9 = 0 ∧ total % 9 ≠ 0 then true else
  let number := product * phiValue total
  if number ≤ 139968 ∨ number < lower ∨ number % 9 ≠ total % 9 then true else
    !(digitFit width number product total)

def scan (width lower : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, product, total => safe width lower product total
  | remaining + 1, least, product, total =>
    let places := remaining + 1
    let maxProduct := product * 9 ^ places
    let maxSum := total + 9 * places
    if maxProduct * maxSum < lower then true
    else if least = 9 then safe width lower maxProduct maxSum
    else (List.range (10 - least)).all fun offset =>
      let digit := least + offset
      scan width lower remaining digit (product * digit) (total + digit)

def widthCheck (tail : ℕ) : Bool := (List.range 9).all fun offset =>
  let least := offset + 1
  scan (tail + 1) (least * 10 ^ tail) tail least least least

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma checked_phi : ∀ index : Fin 541, phiValue index.val =
    (index.val / ∏ prime ∈ index.val.primeFactors, prime) *
      ∏ prime ∈ index.val.primeFactors, (prime - 1) := by decide +kernel

lemma phi_correct {total : ℕ} (bound : total ≤ 540) : phiValue total = total.totient :=
  (checked_phi ⟨total, by omega⟩).trans (Nat.totient_eq_div_primeFactors_mul total).symm

lemma upper_digits (items : List ℕ) (bounded : ∀ digit ∈ items, digit ≤ 9) :
    items.prod ≤ 9 ^ items.length ∧ items.sum ≤ 9 * items.length := by
  induction items with
  | nil => simp
  | cons digit rest induction =>
    obtain ⟨hp, hs⟩ := induction (fun value h => bounded value (List.mem_cons_of_mem _ h))
    have hd := bounded digit (by simp)
    simp only [List.prod_cons, List.sum_cons, List.length_cons, pow_succ']
    exact ⟨Nat.mul_le_mul hd hp, by omega⟩

lemma all_nines (items : List ℕ) (nines : ∀ digit ∈ items, digit = 9) :
    items.prod = 9 ^ items.length ∧ items.sum = 9 * items.length := by
  induction items with
  | nil => simp
  | cons digit rest induction =>
    obtain ⟨hp, hs⟩ := induction (fun value h => nines value (List.mem_cons_of_mem _ h))
    have hd := nines digit (by simp)
    constructor
    · simp only [List.prod_cons, List.length_cons, pow_succ', hd, hp]
    · simp only [List.sum_cons, List.length_cons, hd, hs]; omega

lemma lower_digits (least : ℕ) (items : List ℕ) (nonempty : items ≠ [])
    (minimum : ∀ digit ∈ items, least ≤ digit) : least * 10 ^ (items.length - 1) ≤ Nat.ofDigits 10 items := by
  induction items with
  | nil => contradiction
  | cons digit rest induction =>
    by_cases empty : rest = []
    · subst rest
      simpa using minimum digit (by simp)
    · have tail := induction empty (fun value h => minimum value (List.mem_cons_of_mem _ h))
      have positive : 0 < rest.length := List.length_pos_iff.mpr empty
      have exponent : (digit :: rest).length - 1 = (rest.length - 1) + 1 := by simp; omega
      calc
        least * 10 ^ ((digit :: rest).length - 1) = 10 * (least * 10 ^ (rest.length - 1)) := by
          rw [exponent, pow_succ]; ring
        _ ≤ 10 * Nat.ofDigits 10 rest := Nat.mul_le_mul_left 10 tail
        _ ≤ Nat.ofDigits 10 (digit :: rest) := by rw [Nat.ofDigits_cons]; omega

lemma barrier_increment (offset : ℕ) : 9 ^ (60 + offset) * (9 * (60 + offset + 1)) < 10 ^ (60 + offset) := by
  induction offset with
  | zero => decide +kernel
  | succ offset induction =>
    change 9 ^ ((60 + offset) + 1) * (9 * (60 + offset + 2)) < 10 ^ ((60 + offset) + 1)
    rw [pow_succ, pow_succ]
    calc
      9 ^ (60 + offset) * 9 * (9 * (60 + offset + 2)) =
          9 ^ (60 + offset) * (9 * (9 * (60 + offset + 2))) := by ring
      _ ≤ 9 ^ (60 + offset) * (10 * (9 * (60 + offset + 1))) := Nat.mul_le_mul_left _ (by omega)
      _ = 9 ^ (60 + offset) * (9 * (60 + offset + 1)) * 10 := by ring
      _ < 10 ^ (60 + offset) * 10 := Nat.mul_lt_mul_of_pos_right induction (by decide)

lemma cutoff {tail : ℕ} (h : 10 ^ tail ≤ 9 ^ tail * (9 * (tail + 1))) : tail < 60 := by
  by_contra! large
  have fails := barrier_increment (tail - 60)
  have equal : 60 + (tail - 60) = tail := by omega
  rw [equal] at fails
  omega

lemma digitFit_true (items : List ℕ) (digits : ∀ digit ∈ items, 0 < digit ∧ digit < 10) :
    digitFit items.length (Nat.ofDigits 10 items) items.prod items.sum = true := by
  induction items with
  | nil => rfl
  | cons digit rest induction =>
    obtain ⟨positive, small⟩ := digits digit (by simp)
    have tail := induction (fun value h => digits value (List.mem_cons_of_mem _ h))
    have modulus : (digit + 10 * Nat.ofDigits 10 rest) % 10 = digit := by omega
    have quotient : (digit + 10 * Nat.ofDigits 10 rest) / 10 = Nat.ofDigits 10 rest := by omega
    simp [digitFit, Nat.ofDigits_cons, modulus, quotient, Nat.ne_of_gt positive,
      Nat.mul_div_cancel_left _ positive, tail]

lemma large_candidate {width lower number product total : ℕ}
    (large : 139968 < number) (inside : lower ≤ number) (equation : number = product * phiValue total)
    (modulus : number % 9 = total % 9) (digits : digitFit width number product total = true) :
    safe width lower product total = false := by
  have allowed : ¬ (product % 9 = 0 ∧ total % 9 ≠ 0) := by
    rintro ⟨hp, hs⟩
    apply hs
    rw [← modulus, equation, Nat.mul_mod, hp]
    simp
  simp [safe, allowed, ← equation, not_le.mpr large, not_lt.mpr inside, modulus, digits]

lemma scan_hits {width lower wantedProduct wantedSum number : ℕ}
    (possible : lower ≤ number) (value : number = wantedProduct * phiValue wantedSum)
    (phiBound : phiValue wantedSum ≤ wantedSum) (bad : safe width lower wantedProduct wantedSum = false)
    (items : List ℕ) (least product total : ℕ) (sorted : items.Pairwise (· ≤ ·))
    (digits : ∀ digit ∈ items, least ≤ digit ∧ digit ≤ 9)
    (hp : product * items.prod = wantedProduct) (hs : total + items.sum = wantedSum)
    (accepted : scan width lower items.length least product total = true) : False := by
  induction items generalizing least product total with
  | nil =>
    simp only [List.prod_nil, mul_one] at hp
    simp only [List.sum_nil, add_zero] at hs
    change safe width lower product total = true at accepted
    rw [hp, hs, bad] at accepted
    contradiction
  | cons digit rest induction =>
    obtain ⟨pBound, sBound⟩ := upper_digits (digit :: rest) (fun entry h => (digits entry h).2)
    have bigProduct : wantedProduct ≤ product * 9 ^ (rest.length + 1) := by
      rw [← hp]; exact Nat.mul_le_mul_left product pBound
    have bigSum : wantedSum ≤ total + 9 * (rest.length + 1) := by
      rw [← hs]; exact Nat.add_le_add_left sBound total
    have feasible : ¬ product * 9 ^ (rest.length + 1) * (total + 9 * (rest.length + 1)) < lower := by
      apply not_lt.mpr
      rw [value] at possible
      exact possible.trans (Nat.mul_le_mul bigProduct (phiBound.trans bigSum))
    rw [List.length_cons, scan, if_neg feasible] at accepted
    by_cases top : least = 9
    · rw [if_pos top] at accepted
      obtain ⟨pExact, sExact⟩ := all_nines (digit :: rest) (fun entry member => by
        obtain ⟨lo, hi⟩ := digits entry member; omega)
      have finalProduct : product * 9 ^ (rest.length + 1) = wantedProduct := by
        simpa only [pExact, List.length_cons] using hp
      have finalSum : total + 9 * (rest.length + 1) = wantedSum := by
        simpa only [sExact, List.length_cons] using hs
      rw [finalProduct, finalSum, bad] at accepted
      contradiction
    · rw [if_neg top] at accepted
      obtain ⟨lo, hi⟩ := digits digit (by simp)
      have member : digit - least ∈ List.range (10 - least) := List.mem_range.mpr (by omega)
      have child := List.all_eq_true.mp accepted (digit - least) member
      have same : least + (digit - least) = digit := by omega
      rw [same] at child
      obtain ⟨first, ordered⟩ := List.pairwise_cons.mp sorted
      apply induction digit (product * digit) (total + digit) ordered
        (fun entry h => ⟨first entry h, (digits entry (List.mem_cons_of_mem _ h)).2⟩) _ _ child
      · simpa only [List.prod_cons, mul_assoc] using hp
      · simpa only [List.sum_cons, add_assoc] using hs

theorem all_fixed_points_bounded (checked : ∀ tail : ℕ, tail < 60 → widthCheck tail = true)
    (number : ℕ)
    (equation : number = (Nat.digits 10 number).prod * (Nat.digits 10 number).sum.totient) : number ≤ 139968 := by
  by_contra! large
  let digits := Nat.digits 10 number
  have reconstruct : Nat.ofDigits 10 digits = number := Nat.ofDigits_digits _ _
  have nonempty : digits ≠ [] := by
    intro empty
    rw [empty, Nat.ofDigits_nil] at reconstruct
    omega
  have nonzero : 0 ∉ digits := by
    intro contains
    have zero := List.prod_eq_zero_iff.mpr contains
    change number = digits.prod * digits.sum.totient at equation
    rw [zero, zero_mul] at equation
    omega
  have valid (digit : ℕ) (h : digit ∈ digits) : 0 < digit ∧ digit < 10 :=
    ⟨Nat.pos_of_ne_zero (fun equal => nonzero (equal ▸ h)), Nat.digits_lt_base (by decide) h⟩
  let ordered := digits.mergeSort (fun left right => decide (left ≤ right))
  have perm : ordered.Perm digits := List.mergeSort_perm _ _
  have order : ordered.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) digits
  cases shape : ordered with
  | nil =>
    rw [shape] at perm
    exact nonempty (List.length_eq_zero_iff.mp (by simpa using perm.length_eq.symm))
  | cons least rest =>
    rw [shape] at perm order
    have first := (List.pairwise_cons.mp order).1
    have leastMember : least ∈ digits := perm.mem_iff.mp (by simp)
    obtain ⟨leastPos, leastSmall⟩ := valid least leastMember
    have minimum (digit : ℕ) (h : digit ∈ digits) : least ≤ digit := by
      rcases List.mem_cons.mp (perm.mem_iff.mpr h) with equal | member
      · exact equal ▸ le_rfl
      · exact first digit member
    have size : digits.length = rest.length + 1 := perm.length_eq.symm
    have low : least * 10 ^ rest.length ≤ number := by
      have base := lower_digits least digits nonempty minimum
      simpa only [size, Nat.add_sub_cancel, reconstruct] using base
    have geometry := upper_digits rest (fun digit h =>
      Nat.le_of_lt_succ (valid digit (perm.mem_iff.mp (List.mem_cons_of_mem _ h))).2)
    have sumBound : digits.sum ≤ 9 * (rest.length + 1) := by
      simpa only [size] using (upper_digits digits (fun digit h => Nat.le_of_lt_succ (valid digit h).2)).2
    have productBound : digits.prod ≤ least * 9 ^ rest.length := by
      rw [← perm.prod_eq, List.prod_cons]; exact Nat.mul_le_mul_left least geometry.1
    change number = digits.prod * digits.sum.totient at equation
    have totalBound : number ≤ least * (9 ^ rest.length * (9 * (rest.length + 1))) := by
      rw [equation, ← mul_assoc]
      exact Nat.mul_le_mul productBound ((Nat.totient_le _).trans sumBound)
    have short := cutoff (Nat.le_of_mul_le_mul_left (low.trans totalBound) leastPos)
    have phi := phi_correct (show digits.sum ≤ 540 by omega)
    have value : number = digits.prod * phiValue digits.sum := by rw [phi]; exact equation
    have fit : digitFit (rest.length + 1) number digits.prod digits.sum = true := by
      simpa only [size, reconstruct] using digitFit_true digits valid
    have bad := large_candidate large low value (Nat.modEq_nine_digits_sum number) fit
    have certificate := checked rest.length short
    unfold widthCheck at certificate
    have chosen := List.all_eq_true.mp certificate (least - 1) (List.mem_range.mpr (by omega))
    have same : least - 1 + 1 = least := by omega
    rw [same] at chosen
    apply scan_hits low value (by rw [phi]; exact Nat.totient_le _) bad rest least least least
      (List.pairwise_cons.mp order).2 (fun digit member => ⟨first digit member,
        Nat.le_of_lt_succ (valid digit (perm.mem_iff.mp (List.mem_cons_of_mem _ member))).2⟩)
      perm.prod_eq perm.sum_eq chosen

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
lemma widths_verified (tail : ℕ) (short : tail < 60) : widthCheck tail = true := by
  interval_cases tail <;> decide +kernel

end DigitProductBound

theorem OMA.solution : OMA.R_oeis_a120123_R1.H2 := by
  intro number member
  obtain ⟨_, fixed⟩ := member
  exact DigitProductBound.all_fixed_points_bounded DigitProductBound.widths_verified number fixed
