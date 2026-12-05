import OMAReductions.R_oeis_a122537_R1

/-! A candidate square multiple can only lie between the previous term and the first
multiple above twice that term. Earlier pair sums in this range have either two zero
residues or one carry from complementary residues. Checking the preceding logarithmic
strip removes ordinary cases; a saturated strip is retained, not assumed impossible. -/

open OMA.S_oeis_a122537

namespace OMA.R_oeis_a122537_R1_H2_R1

def H1 : Prop := ∀ index : ℕ, 128 < index →
  let past := terms (index - 2)
  let head := past.headD 0
  let used := fun slot : ℕ => ∃ left ∈ past, ∃ right ∈ past, left ≤ right ∧
    ((left % index = 0 ∧ right % index = 0 ∧ left / index + right / index = slot) ∨
      (left % index + right % index = index ∧ left / index + right / index + 1 = slot))
  ∀ mult : ℕ, 0 < mult → head / index < index * mult → index * mult ≤ 2 * head / index + 1 →
    index * mult ≤ head / index + (index.log2 + 1) → ¬ used (index * mult) →
    ∃ slot, head / index < slot ∧ slot < index * mult ∧ ¬ used slot

def H2 : Prop := ∀ index : ℕ, 128 < index →
  let past := terms (index - 2)
  let head := past.headD 0
  let width := index.log2 + 1
  let used := fun slot : ℕ => ∃ left ∈ past, ∃ right ∈ past, left ≤ right ∧
    ((left % index = 0 ∧ right % index = 0 ∧ left / index + right / index = slot) ∨
      (left % index + right % index = index ∧ left / index + right / index + 1 = slot))
  ∀ mult : ℕ, 0 < mult → head / index + width < index * mult → index * mult ≤ 2 * head / index + 1 →
    ¬ used (index * mult) → (∀ slot, slot < index * mult → index * mult ≤ slot + width → used slot) →
    ∃ slot, head / index < slot ∧ slot + width < index * mult ∧ ¬ used slot

theorem nextSpec (index : ℕ) (pos : 0 < index) (past : List ℕ) (dom : ∀ val ∈ past, val ≤ past.headD 0) :
    past.headD 0 < OMA.S_oeis_a122537.next index past ∧ index ∣ OMA.S_oeis_a122537.next index past ∧
    (∀ left ∈ past, ∀ right ∈ past, OMA.S_oeis_a122537.next index past ≠ left + right) ∧
    OMA.S_oeis_a122537.next index past ≤ index * (2 * past.headD 0 / index + 1) := by
  let head := past.headD 0
  let cap := index * (2 * head / index + 1)
  have beyond : 2 * head < cap := by
    have rem := Nat.mod_lt (2 * head) pos
    have split := Nat.mod_add_div (2 * head) index
    dsimp [cap]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  let candidates := {val : ℕ | head < val ∧ index ∣ val ∧ ∀ left ∈ past, ∀ right ∈ past, val ≠ left + right}
  have feasible : cap ∈ candidates := by
    refine ⟨by omega, dvd_mul_right _ _, ?_⟩
    intro left hl right hr
    have hleft : left ≤ head := dom left hl
    have hright : right ≤ head := dom right hr
    omega
  have selected : sInf candidates ∈ candidates := Nat.sInf_mem ⟨cap, feasible⟩
  exact ⟨selected.1, selected.2.1, selected.2.2, Nat.sInf_le feasible⟩

theorem headDominates (length : ℕ) : ∀ val ∈ terms length, val ≤ (terms length).headD 0 := by
  induction length with
  | zero => simp [terms]
  | succ length ih =>
    obtain ⟨increases, _, _, _⟩ := nextSpec (length + 2) (by omega) (terms length) ih
    intro val mem
    rcases List.mem_cons.mp mem with eqn | old
    · exact eqn.le
    · exact (ih val old).trans increases.le

theorem selectedTerm {index : ℕ} (atLeast : 2 ≤ index) :
    a index = OMA.S_oeis_a122537.next index (terms (index - 2)) := by
  have indexEq : index - 1 = index - 2 + 1 := by omega
  simp [a, indexEq, terms, show index - 2 + 2 = index by omega]

theorem termsSucc (length : ℕ) : terms (length + 1) = a (length + 2) :: terms length := by
  rw [selectedTerm (by omega : 2 ≤ length + 2)]
  simp [terms]

theorem memHistory (length val : ℕ) : val ∈ terms length ↔ ∃ idx, 1 ≤ idx ∧ idx ≤ length + 1 ∧ a idx = val := by
  induction length with
  | zero =>
    constructor
    · intro mem
      have eqn : val = 1 := by simpa [terms] using mem
      exact ⟨1, le_rfl, le_rfl, by simp [a, terms, eqn]⟩
    · rintro ⟨idx, hlo, hhi, eqn⟩
      have : idx = 1 := by omega
      subst idx
      simpa [a, terms] using eqn.symm
  | succ length ih =>
    rw [termsSucc, List.mem_cons, ih]
    constructor
    · rintro (eqn | ⟨idx, hlo, hhi, eqn⟩)
      · exact ⟨length + 2, by omega, le_rfl, eqn.symm⟩
      · exact ⟨idx, hlo, by omega, eqn⟩
    · rintro ⟨idx, hlo, hhi, eqn⟩
      by_cases atEnd : idx = length + 2
      · exact .inl (atEnd ▸ eqn.symm)
      · exact .inr ⟨idx, hlo, by omega, eqn⟩

theorem splitCarry {index : ℕ} (pos : 0 < index) (left right slot : ℕ) :
    index * slot = left + right ↔
    ((left % index = 0 ∧ right % index = 0 ∧ left / index + right / index = slot) ∨
      (left % index + right % index = index ∧ left / index + right / index + 1 = slot)) := by
  have lrem := Nat.mod_lt left pos
  have rrem := Nat.mod_lt right pos
  have lsplit := Nat.mod_add_div left index
  have rsplit := Nat.mod_add_div right index
  constructor
  · intro eqn
    have rem : (left % index + right % index) % index = 0 := by rw [← Nat.add_mod, ← eqn]; simp
    by_cases below : left % index + right % index < index
    · rw [Nat.mod_eq_of_lt below] at rem
      have prodEq : index * (left / index + right / index) = index * slot := by rw [Nat.mul_add]; omega
      exact .inl ⟨by omega, by omega, Nat.eq_of_mul_eq_mul_left pos prodEq⟩
    · have quotient : (left % index + right % index) / index = 1 := by
        have low : 1 ≤ (left % index + right % index) / index := (Nat.le_div_iff_mul_le pos).mpr (by omega)
        have high : (left % index + right % index) / index < 2 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
        omega
      have parts := Nat.mod_add_div (left % index + right % index) index
      rw [rem, quotient, Nat.mul_one, Nat.zero_add] at parts
      have prodEq : index * (left / index + right / index + 1) = index * slot := by simp only [Nat.mul_add, Nat.mul_one]; omega
      exact .inr ⟨parts.symm, Nat.eq_of_mul_eq_mul_left pos prodEq⟩
  · rintro (⟨first, second, total⟩ | ⟨residue, total⟩)
    · rw [← total, Nat.mul_add]; omega
    · rw [← total]; simp only [Nat.mul_add, Nat.mul_one]; omega

theorem pairSpectrum {index : ℕ} (pos : 0 < index) (past : List ℕ) (slot : ℕ) :
    (∃ left ∈ past, ∃ right ∈ past, left ≤ right ∧
      ((left % index = 0 ∧ right % index = 0 ∧ left / index + right / index = slot) ∨
        (left % index + right % index = index ∧ left / index + right / index + 1 = slot))) ↔
    ∃ left ∈ past, ∃ right ∈ past, index * slot = left + right := by
  constructor
  · rintro ⟨left, hl, right, hr, _, eqn⟩
    exact ⟨left, hl, right, hr, (splitCarry pos left right slot).mpr eqn⟩
  · rintro ⟨left, hl, right, hr, eqn⟩
    rcases le_total left right with ordered | ordered
    · exact ⟨left, hl, right, hr, ordered, (splitCarry pos left right slot).mp eqn⟩
    · exact ⟨right, hr, left, hl, ordered, (splitCarry pos right left slot).mp (by simpa [Nat.add_comm] using eqn)⟩

theorem squareTest {index : ℕ} (large : 2 ≤ index) (used : ℕ → Prop)
    (correct : ∀ slot, used slot ↔ ∃ left ∈ terms (index - 2), ∃ right ∈ terms (index - 2), index * slot = left + right) :
    (¬ index ^ 2 ∣ a index) ↔
    let head := (terms (index - 2)).headD 0
    ∀ mult : ℕ, 0 < mult → head / index < index * mult → index * mult ≤ 2 * head / index + 1 →
      ¬ used (index * mult) → ∃ slot, head / index < slot ∧ slot < index * mult ∧ ¬ used slot := by
  let past := terms (index - 2)
  let head := past.headD 0
  have pos : 0 < index := by omega
  have spec := nextSpec index pos past (headDominates _)
  obtain ⟨increases, divides, safe, upper⟩ : head < a index ∧ index ∣ a index ∧
      (∀ left ∈ past, ∀ right ∈ past, a index ≠ left + right) ∧ a index ≤ index * (2 * head / index + 1) := by
    rw [selectedTerm large]; exact spec
  obtain ⟨chosen, hchosen⟩ := divides
  have advance : head / index < chosen := (Nat.div_lt_iff_lt_mul pos).mpr (by simpa [hchosen, Nat.mul_comm] using increases)
  have top : chosen ≤ 2 * head / index + 1 := by rw [hchosen] at upper; exact Nat.le_of_mul_le_mul_left upper pos
  have clearChosen : ¬ used chosen := by
    intro hit
    obtain ⟨left, hl, right, hr, sum⟩ := (correct chosen).mp hit
    exact safe left hl right hr (hchosen.trans sum)
  have least : ∀ slot, head / index < slot → ¬ used slot → chosen ≤ slot := by
    intro slot above clear
    have afterHead : head < index * slot := by simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul pos).mp above
    have eligible : index * slot ∈ {val : ℕ | head < val ∧ index ∣ val ∧ ∀ left ∈ past, ∀ right ∈ past, val ≠ left + right} :=
      ⟨afterHead, dvd_mul_right _ _, fun left hl right hr sum => clear ((correct slot).mpr ⟨left, hl, right, hr, sum⟩)⟩
    have minimum : a index ≤ index * slot := by rw [selectedTerm large]; exact Nat.sInf_le eligible
    rw [hchosen] at minimum
    exact Nat.le_of_mul_le_mul_left minimum pos
  change (¬ index ^ 2 ∣ a index) ↔ ∀ mult : ℕ, 0 < mult → head / index < index * mult →
    index * mult ≤ 2 * head / index + 1 → ¬ used (index * mult) →
      ∃ slot, head / index < slot ∧ slot < index * mult ∧ ¬ used slot
  constructor
  · intro nondiv mult _ above _ clear
    have below := least (index * mult) above clear
    have different : chosen ≠ index * mult := by
      intro eqn
      apply nondiv
      refine ⟨mult, ?_⟩
      rw [hchosen, eqn]; ring
    exact ⟨chosen, advance, lt_of_le_of_ne below different, clearChosen⟩
  · rintro escape ⟨mult, eqn⟩
    have same : chosen = index * mult := Nat.eq_of_mul_eq_mul_left pos (by rw [← hchosen, eqn]; ring)
    have positive : 0 < mult := by
      by_contra! nonpos
      have zero : mult = 0 := by omega
      rw [zero, Nat.mul_zero] at same
      exact Nat.not_lt_zero _ (same ▸ advance)
    obtain ⟨slot, above, below, clear⟩ := escape mult positive (same ▸ advance) (same ▸ top) (same ▸ clearChosen)
    have minValue := least slot above clear
    omega

theorem stripTest (index lower upper width : ℕ) (used : ℕ → Prop) :
    (∀ mult : ℕ, 0 < mult → lower < index * mult → index * mult ≤ upper → ¬ used (index * mult) →
      ∃ slot, lower < slot ∧ slot < index * mult ∧ ¬ used slot) ↔
    (∀ mult : ℕ, 0 < mult → lower < index * mult → index * mult ≤ upper → index * mult ≤ lower + width →
      ¬ used (index * mult) → ∃ slot, lower < slot ∧ slot < index * mult ∧ ¬ used slot) ∧
    (∀ mult : ℕ, 0 < mult → lower + width < index * mult → index * mult ≤ upper → ¬ used (index * mult) →
      (∀ slot, slot < index * mult → index * mult ≤ slot + width → used slot) →
      ∃ slot, lower < slot ∧ slot + width < index * mult ∧ ¬ used slot) := by
  classical
  constructor
  · intro escape
    refine ⟨fun mult pos above cap _ clear => escape mult pos above cap clear, ?_⟩
    intro mult pos far cap clear saturated
    obtain ⟨slot, above, below, free⟩ := escape mult pos (by omega) cap clear
    have outside : slot + width < index * mult := by
      by_contra! inside
      exact free (saturated slot below inside)
    exact ⟨slot, above, outside, free⟩
  · rintro ⟨near, far⟩ mult pos above cap clear
    by_cases short : index * mult ≤ lower + width
    · exact near mult pos above cap short clear
    · by_cases saturated : ∀ slot, slot < index * mult → index * mult ≤ slot + width → used slot
      · obtain ⟨slot, inside, below, free⟩ := far mult pos (by omega) cap clear saturated
        exact ⟨slot, inside, by omega, free⟩
      · push Not at saturated
        obtain ⟨slot, below, close, free⟩ := saturated
        exact ⟨slot, by omega, below, free⟩

theorem checkedRun (values : ℕ → ℕ) (limit : ℕ) (initial : values 1 = 1)
    (grow : ∀ idx, 2 ≤ idx → idx ≤ limit → values (idx - 1) < values idx ∧ values idx = idx * (values idx / idx))
    (free : ∀ idx left right, 2 ≤ idx → idx ≤ limit → 1 ≤ left → left < idx → 1 ≤ right → right < idx →
      values idx ≠ values left + values right)
    (rejections : ∀ idx slot, 2 ≤ idx → idx ≤ limit → values (idx - 1) / idx < slot → slot < values idx / idx →
      ∃ left right, 1 ≤ left ∧ left < idx ∧ 1 ≤ right ∧ right < idx ∧ idx * slot = values left + values right) :
    ∀ idx, 1 ≤ idx → idx ≤ limit → a idx = values idx := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    intro positive small
    by_cases one : idx = 1
    · subst idx; simpa [a, terms] using initial.symm
    have large : 2 ≤ idx := by omega
    let past := terms (idx - 2)
    have head : past.headD 0 = values (idx - 1) := by
      have prev := ih (idx - 1) (by omega) (by omega) (by omega)
      simpa only [a, show idx - 1 - 1 = idx - 2 by omega] using prev
    have history (val : ℕ) : val ∈ past ↔ ∃ loc, 1 ≤ loc ∧ loc < idx ∧ values loc = val := by
      rw [show past = terms (idx - 2) by rfl, memHistory]
      constructor
      · rintro ⟨loc, hlo, hhi, eqn⟩
        exact ⟨loc, hlo, by omega, (ih loc (by omega) hlo (by omega)).symm.trans eqn⟩
      · rintro ⟨loc, hlo, hhi, eqn⟩
        exact ⟨loc, hlo, by omega, (ih loc hhi hlo (by omega)).trans eqn⟩
    obtain ⟨increase, divides⟩ := grow idx large small
    rw [selectedTerm large]
    change sInf {val : ℕ | past.headD 0 < val ∧ idx ∣ val ∧ ∀ left ∈ past, ∀ right ∈ past, val ≠ left + right} = values idx
    apply IsLeast.csInf_eq
    constructor
    · refine ⟨head ▸ increase, ⟨values idx / idx, divides⟩, ?_⟩
      intro left hl right hr
      obtain ⟨first, hfirst, hfirstHi, rfl⟩ := (history left).mp hl
      obtain ⟨last, hlast, hlastHi, rfl⟩ := (history right).mp hr
      exact free idx first last large small hfirst hfirstHi hlast hlastHi
    · rintro other ⟨afterHead, ⟨slot, rfl⟩, safe⟩
      by_contra! below
      change past.headD 0 < idx * slot at afterHead
      rw [head] at afterHead
      have lo : values (idx - 1) / idx < slot := (Nat.div_lt_iff_lt_mul positive).mpr (by rw [Nat.mul_comm]; exact afterHead)
      have hi : slot < values idx / idx := (Nat.mul_lt_mul_left positive).mp (by simpa only [← divides] using below)
      obtain ⟨left, right, hl, hli, hr, hri, sum⟩ := rejections idx slot large small lo hi
      exact safe _ ((history _).mpr ⟨left, hl, hli, rfl⟩) _ ((history _).mpr ⟨right, hr, hri, rfl⟩) sum

theorem noShiftSum (bits left right : ℕ) (clear : (bits >>> left) &&& bits = 0)
    (tag : bits.testBit right = true) : bits.testBit (left + right) = false := by
  have equality := congrArg (fun word : ℕ => word.testBit right) clear
  simpa only [Nat.testBit_and, Nat.testBit_shiftRight, tag, Bool.and_true, Nat.zero_testBit] using equality

theorem noMirroredSum (bits mirror cap head target left right : ℕ) (headCap : head ≤ cap)
    (leftBound : left ≤ head) (rightBound : right ≤ head) (above : head ≤ target)
    (leftTag : bits.testBit left = true) (rightTag : mirror.testBit (cap - right) = true)
    (clear : (((bits % 2 ^ (head + 1)) >>> (target - head)) &&& (mirror >>> (cap - head))) = 0) :
    target ≠ left + right := by
  intro sum
  have forward : target - head + (head - right) = left := by omega
  have reverse : cap - head + (head - right) = cap - right := by omega
  have inside : left < head + 1 := by omega
  have equality := congrArg (fun word : ℕ => word.testBit (head - right)) clear
  simp [Nat.testBit_shiftRight, forward, reverse, inside, leftTag, rightTag] at equality

set_option maxRecDepth 14000 in
set_option maxHeartbeats 9000000 in
theorem finiteWindow (idx : ℕ) (pos : 1 ≤ idx) (small : idx ≤ 128) :
    (idx ^ 2 ∣ a idx ↔ idx ∈ ({1, 2, 4, 5, 10} : Finset ℕ)) ∧
    (20 < idx → ∃ offset : ℕ, 1 ≤ offset ∧ offset ≤ 3 ∧
      (terms (idx - 2)).headD 0 < idx * (idx - offset) ∧
      ∀ left ∈ terms (idx - 2), ∀ right ∈ terms (idx - 2), idx * (idx - offset) ≠ left + right) := by
  let table : Array (Array ℕ) := #[#[0,1,4,6,16,25,30,35,40,45,100,110,120,143,154,180],
    #[192,204,216,228,260,294,330,345,480,500,572,594,616,638,720,744],
    #[768,858,884,945,1008,1036,1102,1131,1160,1189,1218,1247,1320,1395,1426,1457],
    #[1584,1617,1700,1734,1872,1908,1944,1980,2128,2223,2610,2714,2760,2867,3038,3087],
    #[3200,3250,3366,3484,3536,3588,3640,3692,4104,4161,4292,4350,4560,4620,4758,4819],
    #[5200,5265,5412,5644,5712,5865,6020,6090,6160,6230,6300,6370,6440,6510,6580,6650],
    #[6816,6887,6958,7128,7200,7272,7548,7622,7696,7770,8056,8239,8424,8502,8690,8880],
    #[8960,9266,9348,9545,9628,9711,9794,9877,10320,10406,10492,10578,11036,11125,11214,11684],
    #[11776]]
  let bits : ℕ := 0x10000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000002000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000010000000000000000000004000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000004000000000000000000008000000000000000000010000000000000000000020000000000000000000000000000000000000000000000001000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000001000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000040000000000000000001000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000040000000000000000010000000000000000004000000000000000001000000000000000000000000000000000000000000000000000000000000000000001000000000000000001000000000000000001000000000000000000000000000000000000000000400000000000000000800000000000000001000000000000000000000000000000000000000004000000000000000010000000000000000040000000000000000100000000000000000400000000000000001000000000000000004000000000000000010000000000000000040000000000000000100000000000000000000000000000000000000200000000000000000000000000000000000001000000000000000010000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000200000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000040000000000000000000000000000000001000000000000001000000000000000000000000000000000000000000000000000040000000000000100000000000000000000000000000000200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000010000000000001000000000000100000000000010000000000000000000000000000040000000000000000000000000000400000000000100000000000000000000000000008000000000004000000000000000000000000000000000000000000800000000000000000000000001000000000004000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000010000000000000000000000000000000000001000000001000000001000000001000000000000000000000000000000000040000000100000000000000000000200000001000000000000000000000000000000020000000400000008000000000000000001000000000000000000800000040000002000000100000008000000400000000000000010000001000000000000000200000000000000100000040000000000000000000001000001000001000000000000000000004000010000040000100000000000000000100001000000000000000000000000000000000200040000000040000000100000001001001001001000000400800001004010000000000000210842010052
  let mirror : ℕ := 0x9401008421080000000000001004010000020040000010010010010010000000100000000400000000400080000000000000000000000000000000010000100000000000000000100000400001000004000000000000000000010000010000010000000000000000000000400000100000000000000080000000000000010000001000000000000000040000002000000100000008000000400000020000000000000000010000000000000000002000000040000000800000000000000000000000000000010000000080000000000000000000100000000400000000000000000000000000000000010000000010000000010000000010000000000000000000000000000000000001000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000004000000000010000000000000000000000000020000000000000000000000000000000000000000004000000000002000000000000000000000000000100000000000040000000000000000000000000000400000000000000000000000000001000000000000100000000000010000000000001000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000080000000000000000000000000000000100000000000000400000000000000000000000000000000000000000000000000010000000000000010000000000000000000000000000000000400000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000001000000000000000010000000000000000000000000000000000000080000000000000000000000000000000000000100000000000000000400000000000000001000000000000000004000000000000000010000000000000000040000000000000000100000000000000000400000000000000001000000000000000004000000000000000000000000000000000000000010000000000000000020000000000000000040000000000000000000000000000000000000000010000000000000000010000000000000000010000000000000000000000000000000000000000000000000000000000000000000010000000000000000004000000000000000001000000000000000000400000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000010000000000000000000400000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000010000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000010000000000000000000000000000000000000000000000000800000000000000000001000000000000000000002000000000000000000004000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000004000000000000000000001000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000008000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000001
  let blockers : Array (Array ℕ) := #[#[],
    #[],
    #[130],
    #[],
    #[260,390],
    #[262],
    #[],
    #[],
    #[],
    #[],
    #[650,652,654,912,1170],
    #[],
    #[],
    #[784],
    #[],
    #[1173],
    #[],
    #[],
    #[],
    #[],
    #[1560],
    #[1180],
    #[1820],
    #[],
    #[796,1952,1954,2212,2470],
    #[],
    #[1056,2344],
    #[],
    #[],
    #[],
    #[1959,2990],
    #[],
    #[],
    #[1835,2991],
    #[],
    #[2737],
    #[2225],
    #[],
    #[1969],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[3770],
    #[818],
    #[],
    #[],
    #[3132,1465],
    #[],
    #[2882],
    #[],
    #[4420,1598],
    #[],
    #[],
    #[],
    #[4680,4810],
    #[2761],
    #[4942,2120,5074,5332,5590,3409],
    #[1219],
    #[],
    #[5338],
    #[1866,2382],
    #[],
    #[4700],
    #[],
    #[1354],
    #[2901],
    #[],
    #[],
    #[],
    #[],
    #[2647,2520,3806,3549,4578],
    #[],
    #[5094],
    #[],
    #[4198,2138],
    #[],
    #[1624],
    #[],
    #[2657,5746,3172,3302],
    #[],
    #[3432],
    #[3948,6135],
    #[],
    #[5237],
    #[6267],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[4728],
    #[],
    #[],
    #[6403],
    #[],
    #[],
    #[2421,6020],
    #[],
    #[],
    #[],
    #[3455,2040],
    #[7950],
    #[2686],
    #[],
    #[4490],
    #[3075],
    #[],
    #[3720,6167],
    #[],
    #[6683],
    #[],
    #[],
    #[],
    #[],
    #[7840,9122,3470],
    #[],
    #[],
    #[],
    #[4889,5276,9131],
    #[],
    #[],
    #[6053,2448,7979],
    #[]]
  let retreats : Array (Array ℕ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,2,1,1,1,2,1,1,1,1,1,1],
    #[1,1,1,1,1,1,2,1,1,2,1,1,2,1,1,1],
    #[1,2,1,1,1,2,1,1,1,2,1,1,1,1,1,1],
    #[2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
    #[2,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1],
    #[2,1,1,1,3,1,1,1,1,2,2,1,1,1,1,1],
    #[1,1,1,1,2,2,1,1,3,1,1,1,1,1,1,1],
    #[1]]
  let values := fun loc : ℕ => (table[loc / 16]?.getD #[])[loc % 16]?.getD 0
  let witness := fun loc delta : ℕ => (blockers[loc]?.getD #[])[delta]?.getD 0
  let back := fun loc : ℕ => (retreats[loc / 16]?.getD #[])[loc % 16]?.getD 0
  have marked : ∀ loc : Fin 129, 0 < loc.val → bits.testBit (values loc.val) = true ∧
      mirror.testBit (11776 - values loc.val) = true ∧ values loc.val ≤ 11776 := by decide +kernel
  have clearRows : ∀ loc : Fin 129, 0 < loc.val → (bits >>> values loc.val) &&& bits = 0 := by decide +kernel
  have changes : ∀ loc : Fin 129, 2 ≤ loc.val → values (loc.val - 1) < values loc.val ∧
      values loc.val = loc.val * (values loc.val / loc.val) ∧
      values loc.val / loc.val ≤ values (loc.val - 1) / loc.val + 1 + 8 := by decide +kernel
  have decoded : ∀ (loc : Fin 129) (delta : Fin 8), 2 ≤ loc.val →
      let slot := values (loc.val - 1) / loc.val + 1 + delta.val
      slot < values loc.val / loc.val → let code := witness loc.val delta.val
      1 ≤ code / 129 ∧ code / 129 < loc.val ∧ 1 ≤ code % 129 ∧ code % 129 < loc.val ∧
        loc.val * slot = values (code / 129) + values (code % 129) := by decide +kernel
  have squareBits : ∀ loc : Fin 129, 0 < loc.val → (loc.val ^ 2 ∣ values loc.val ↔ loc.val ∈ ({1, 2, 4, 5, 10} : Finset ℕ)) := by decide +kernel
  have retreatBounds : ∀ loc : Fin 129, 20 < loc.val → 1 ≤ back loc.val ∧ back loc.val ≤ 3 ∧
      values (loc.val - 1) < loc.val * (loc.val - back loc.val) := by decide +kernel
  have retreatRows : ∀ loc : Fin 129, 20 < loc.val → let head := values (loc.val - 1)
      (((bits % 2 ^ (head + 1)) >>> (loc.val * (loc.val - back loc.val) - head)) &&&
        (mirror >>> (11776 - head))) = 0 := by decide +kernel
  have run : ∀ loc, 1 ≤ loc → loc ≤ 128 → a loc = values loc := by
    apply checkedRun values 128 (by decide)
    · intro loc hlo hhi
      have facts := changes ⟨loc, by omega⟩ hlo
      exact ⟨facts.1, facts.2.1⟩
    · intro loc left right hlo hhi lpos lhi rpos rhi eqn
      have hit := (marked ⟨loc, by omega⟩ (show 0 < loc by omega)).1
      change bits.testBit (values loc) = true at hit
      have row := noShiftSum bits (values left) (values right) (clearRows ⟨left, by omega⟩ lpos)
        (marked ⟨right, by omega⟩ rpos).1
      rw [← eqn, hit] at row
      contradiction
    · intro loc slot hlo hhi above below
      let first := values (loc - 1) / loc + 1
      let delta := slot - first
      have facts := (changes ⟨loc, by omega⟩ hlo).2.2
      change values loc / loc ≤ first + 8 at facts
      have firstLe : first ≤ slot := by dsimp [first]; omega
      have bound : delta < 8 := by dsimp [delta]; omega
      have eqn : first + delta = slot := by dsimp [delta]; omega
      have pair := decoded ⟨loc, by omega⟩ ⟨delta, bound⟩ hlo (by change first + delta < values loc / loc; omega)
      let code := witness loc delta
      refine ⟨code / 129, code % 129, pair.1, pair.2.1, pair.2.2.1, pair.2.2.2.1, ?_⟩
      rw [← eqn]
      exact pair.2.2.2.2
  constructor
  · rw [run idx pos small]
    exact squareBits ⟨idx, by omega⟩ pos
  · intro above
    have retreat := retreatBounds ⟨idx, by omega⟩ above
    have head : (terms (idx - 2)).headD 0 = values (idx - 1) := by
      simpa only [a, show idx - 1 - 1 = idx - 2 by omega] using run (idx - 1) (by omega) (by omega)
    refine ⟨back idx, retreat.1, retreat.2.1, head ▸ retreat.2.2, ?_⟩
    intro left hleft right hright sum
    obtain ⟨first, lf, uf, ef⟩ := (memHistory _ _).mp hleft
    obtain ⟨second, ls, us, es⟩ := (memHistory _ _).mp hright
    have leftEq := (run first lf (by omega)).symm.trans ef
    have rightEq := (run second ls (by omega)).symm.trans es
    have lhead := headDominates _ left hleft
    have rhead := headDominates _ right hright
    rw [head] at lhead rhead
    have ltag := (marked ⟨first, by omega⟩ lf).1
    have rtag := (marked ⟨second, by omega⟩ ls).2.1
    change bits.testBit (values first) = true at ltag
    change mirror.testBit (11776 - values second) = true at rtag
    rw [leftEq] at ltag
    rw [rightEq] at rtag
    have cap := (marked ⟨idx - 1, by omega⟩ (by dsimp; omega)).2.2
    exact noMirroredSum bits mirror 11776 (values (idx - 1)) (idx * (idx - back idx)) left right
      cap lhead rhead retreat.2.2.le ltag rtag (retreatRows ⟨idx, by omega⟩ above) sum

theorem localTest (index : ℕ) (large : 2 ≤ index) :
    let past := terms (index - 2)
    let head := past.headD 0
    let width := index.log2 + 1
    let used := fun slot : ℕ => ∃ left ∈ past, ∃ right ∈ past, left ≤ right ∧
      ((left % index = 0 ∧ right % index = 0 ∧ left / index + right / index = slot) ∨
        (left % index + right % index = index ∧ left / index + right / index + 1 = slot))
    (¬ index ^ 2 ∣ a index) ↔
    (∀ mult : ℕ, 0 < mult → head / index < index * mult → index * mult ≤ 2 * head / index + 1 →
      index * mult ≤ head / index + width → ¬ used (index * mult) → ∃ slot, head / index < slot ∧ slot < index * mult ∧ ¬ used slot) ∧
    (∀ mult : ℕ, 0 < mult → head / index + width < index * mult → index * mult ≤ 2 * head / index + 1 →
      ¬ used (index * mult) → (∀ slot, slot < index * mult → index * mult ≤ slot + width → used slot) →
      ∃ slot, head / index < slot ∧ slot + width < index * mult ∧ ¬ used slot) := by
  intro past head width used
  exact (squareTest large used (pairSpectrum (by omega) past)).trans (stripTest index _ _ width used)

theorem main : H1 → H2 → OMA.R_oeis_a122537_R1.H2 := by
  intro near far index above
  by_cases small : index ≤ 128
  · intro hit
    have bad := (finiteWindow index (by omega) small).1.mp hit
    simp only [Finset.mem_insert, Finset.mem_singleton] at bad
    omega
  · exact (localTest index (by omega)).mpr ⟨near index (by omega), far index (by omega)⟩

theorem necessary : OMA.R_oeis_a122537_R1.H2 → H1 ∧ H2 := by
  intro allSquares
  constructor <;> intro index above
  · exact ((localTest index (by omega)).mp (allSquares index (by omega))).1
  · exact ((localTest index (by omega)).mp (allSquares index (by omega))).2

theorem exactReduction : OMA.R_oeis_a122537_R1.H2 ↔ H1 ∧ H2 := ⟨necessary, fun both => main both.1 both.2⟩

end OMA.R_oeis_a122537_R1_H2_R1
