import OMAStatements.S_oeis_a108069

namespace OMA.R_oeis_a108069_R2

open Finset OMA.S_oeis_a108069

def H1 : Prop := ∀ left middle right bottom : ℕ,
  1 ≤ left → left < middle → middle < right → right ≤ bottom →
  let top := middle.descFactorial (middle - left)
  bottom + 2 ≤ top - 1 → top < 2 * bottom →
  right - middle < (middle - left) * (top - 1 - bottom) →
  (right - middle).factorial ∣ (top - 1).descFactorial (top - 1 - bottom) →
  (∀ prime : ℕ, prime.Prime → prime ∣ (top - 1).descFactorial (top - 1 - bottom) → prime ≤ right) →
  right.descFactorial (right - middle) ≠ (top - 1).descFactorial (top - 1 - bottom)

def H2 : Prop := ∀ left middle right top : ℕ,
  1 ≤ left → left < middle → middle < right →
  let center := right.descFactorial (right - middle)
  right ≤ center - 1 → center + 2 ≤ top → top < 2 * (center - 1) →
  (right - middle) * (top - center) < middle - left →
  (middle - left).factorial ∣ top.descFactorial (top - center) →
  (∀ prime : ℕ, prime.Prime → prime ∣ top.descFactorial (top - center) → prime ≤ middle) →
  middle.descFactorial (middle - left) ≠ top.descFactorial (top - center)

def H3 : Prop := ∀ left middle right bottom center top : ℕ,
  1 ≤ left → left < middle → middle < right → right ≤ bottom →
  bottom + 2 ≤ center → center + 2 ≤ top → top < 2 * bottom →
  top - center < middle - left → center - bottom < right - middle →
  (right - middle) * (top - center) < (middle - left) * (center - bottom) →
  (middle - left).factorial ∣ top.descFactorial (top - center) →
  (right - middle).factorial ∣ center.descFactorial (center - bottom) →
  (∀ prime : ℕ, prime.Prime → prime ∣ top.descFactorial (top - center) → prime ≤ middle) →
  (∀ prime : ℕ, prime.Prime → prime ∣ center.descFactorial (center - bottom) → prime ≤ right) →
  middle.descFactorial (middle - left) = top.descFactorial (top - center) →
  right.descFactorial (right - middle) ≠ center.descFactorial (center - bottom)

theorem block_mul {low high : ℕ} (order : low ≤ high) :
    low.factorial * high.descFactorial (high - low) = high.factorial := by
  have rule := Nat.factorial_mul_descFactorial (Nat.sub_le high low)
  rwa [show high - (high - low) = low by omega] at rule

private theorem blocks_equal {low high base top : ℕ} (first : low ≤ high) (second : base ≤ top)
    (collision : low.factorial * top.factorial = high.factorial * base.factorial) :
    high.descFactorial (high - low) = top.descFactorial (top - base) := by
  apply Nat.mul_left_cancel (Nat.mul_pos low.factorial_pos base.factorial_pos)
  calc
    low.factorial * base.factorial * high.descFactorial (high - low) =
        (low.factorial * high.descFactorial (high - low)) * base.factorial := by ac_rfl
    _ = low.factorial * top.factorial := by rw [block_mul first, collision]
    _ = low.factorial * base.factorial * top.descFactorial (top - base) := by
      rw [Nat.mul_assoc, block_mul second]

private theorem block_smooth {low high other : ℕ} (order : low ≤ high)
    (equal : high.descFactorial (high - low) = other) :
    ∀ prime : ℕ, prime.Prime → prime ∣ other → prime ≤ high := by
  intro prime isPrime divides
  apply isPrime.dvd_factorial.mp
  rw [← block_mul order, equal]
  exact divides.trans (dvd_mul_left _ _)

private theorem block_bound {low high base top : ℕ} (order : low ≤ high)
    (equal : high.descFactorial (high - low) = top.descFactorial (top - base)) :
    (low + 1) ^ (high - low) ≤ top ^ (top - base) := by
  have bound := Nat.pow_sub_le_descFactorial high (high - low)
  rw [show high + 1 - (high - low) = low + 1 by omega, equal] at bound
  exact bound.trans (Nat.descFactorial_le_pow _ _)

private theorem longer {base upper lowerWidth upperWidth : ℕ} (positive : 0 < base)
    (separated : base < upper) (width : 0 < upperWidth)
    (comparison : upper ^ upperWidth ≤ base ^ lowerWidth) : upperWidth < lowerWidth := by
  by_contra! reverse
  have bound := comparison.trans (Nat.pow_le_pow_right positive reverse)
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_left separated (by omega : upperWidth ≠ 0))) bound

private theorem slopes {middle center lowerLeft lowerRight upperLeft upperRight : ℕ}
    (positive : 0 < middle) (leftWidth : 0 < upperLeft) (rightWidth : 0 < upperRight)
    (first : (center + 1) ^ upperLeft ≤ middle ^ lowerLeft)
    (second : (middle + 1) ^ lowerRight ≤ center ^ upperRight) :
    lowerRight * upperLeft < lowerLeft * upperRight := by
  by_contra! reverse
  have firstRaised := Nat.pow_le_pow_left first upperRight
  have secondRaised := Nat.pow_le_pow_left second upperLeft
  simp only [← Nat.pow_mul] at firstRaised secondRaised
  have impossible : (center + 1) ^ (upperLeft * upperRight) ≤ center ^ (upperLeft * upperRight) := calc
    _ ≤ middle ^ (lowerLeft * upperRight) := firstRaised
    _ ≤ middle ^ (lowerRight * upperLeft) := Nat.pow_le_pow_right positive reverse
    _ ≤ (middle + 1) ^ (lowerRight * upperLeft) := Nat.pow_le_pow_left (by omega) _
    _ ≤ center ^ (upperLeft * upperRight) := by simpa only [Nat.mul_comm upperRight upperLeft] using secondRaised
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self center)
    (Nat.mul_ne_zero (by omega) (by omega)))) impossible

private theorem no_triple (singleLeft : H1) (singleRight : H2) (long : H3)
    {left middle right bottom center top : ℕ} (positive : 1 ≤ left) (lm : left < middle)
    (mr : middle < right) (rb : right ≤ bottom) (bc : bottom < center) (ct : center < top)
    (first : left.factorial * top.factorial = middle.factorial * center.factorial)
    (second : middle.factorial * center.factorial = right.factorial * bottom.factorial) : False := by
  have leftBlock := blocks_equal lm.le ct.le first
  have rightBlock := blocks_equal mr.le bc.le second
  have leftPower := block_bound ct.le leftBlock.symm
  have rightPower := block_bound mr.le rightBlock
  have leftLong := longer (by omega : 0 < middle) (by omega : middle < center + 1)
    (by omega : 0 < top - center) leftPower
  have rightLong := longer (by omega : 0 < right) (by omega : right < bottom + 1)
    (by omega : 0 < center - bottom) (block_bound bc.le rightBlock.symm)
  have slope := slopes (by omega : 0 < middle) (by omega : 0 < top - center)
    (by omega : 0 < center - bottom) leftPower rightPower
  have leftDiv := Nat.factorial_dvd_descFactorial middle (middle - left)
  have rightDiv := Nat.factorial_dvd_descFactorial right (right - middle)
  rw [leftBlock] at leftDiv
  rw [rightBlock] at rightDiv
  have leftSmooth := block_smooth lm.le leftBlock
  have rightSmooth := block_smooth mr.le rightBlock
  have band : top < 2 * bottom := by
    by_contra! reverse
    obtain ⟨prime, hp, above, below⟩ := Nat.exists_prime_lt_and_le_two_mul bottom (by omega)
    have divides := hp.dvd_factorial.mpr (below.trans reverse)
    have full := divides.trans (dvd_mul_left top.factorial left.factorial)
    rw [first, second] at full
    rcases hp.dvd_mul.mp full with lower | upper
    · exact (Nat.not_le_of_lt above) ((hp.dvd_factorial.mp lower).trans rb)
    · exact (Nat.not_le_of_lt above) (hp.dvd_factorial.mp upper)
  by_cases onceLeft : top - center = 1
  · have identifies : middle.descFactorial (middle - left) = top := by simpa [onceLeft] using leftBlock
    by_cases onceRight : center - bottom = 1
    · have evenTop : 2 ∣ top := by
        have two : 2 ∣ (middle - left).factorial := Nat.dvd_factorial (by decide) (by omega)
        simpa [onceLeft] using two.trans leftDiv
      have evenCenter : 2 ∣ center := by
        have two : 2 ∣ (right - middle).factorial := Nat.dvd_factorial (by decide) (by omega)
        simpa [onceRight] using two.trans rightDiv
      omega
    · have step := singleLeft left middle right bottom positive lm mr rb
      dsimp only at step
      rw [identifies, show top - 1 = center by omega] at step
      exact step (by omega) band (by simpa [onceLeft] using slope) rightDiv rightSmooth rightBlock
  · by_cases onceRight : center - bottom = 1
    · have identifies : right.descFactorial (right - middle) = center := by simpa [onceRight] using rightBlock
      have step := singleRight left middle right top positive lm mr
      dsimp only at step
      rw [identifies, show center - 1 = bottom by omega] at step
      exact step rb (by omega) band (by simpa [onceRight] using slope) leftDiv leftSmooth leftBlock
    · exact long left middle right bottom center top positive lm mr rb (by omega) (by omega)
        band leftLong rightLong slope leftDiv rightDiv leftSmooth rightSmooth leftBlock rightBlock

private theorem increasing_three {keys : Finset ℕ} (many : 2 < keys.card) :
    ∃ first ∈ keys, ∃ second ∈ keys, ∃ third ∈ keys, first < second ∧ second < third := by
  obtain ⟨first, second, third, hf, hs, ht, fs, ft, st⟩ := Finset.two_lt_card_iff.mp many
  by_cases front : first < second
  · by_cases last : second < third
    · exact ⟨first, hf, second, hs, third, ht, front, last⟩
    · by_cases mid : first < third
      · exact ⟨first, hf, third, ht, second, hs, mid, by omega⟩
      · exact ⟨third, ht, first, hf, second, hs, by omega, front⟩
  · by_cases last : first < third
    · exact ⟨second, hs, first, hf, third, ht, by omega, last⟩
    · by_cases mid : second < third
      · exact ⟨second, hs, third, ht, first, hf, mid, by omega⟩
      · exact ⟨third, ht, second, hs, first, hf, by omega, by omega⟩

private theorem upper_falls {left middle top center : ℕ} (positive : 1 ≤ left) (rise : left < middle)
    (equal : left.factorial * top.factorial = middle.factorial * center.factorial) : center < top := by
  by_contra! reverse
  have less := Nat.mul_lt_mul_of_pos_right ((Nat.factorial_lt positive).mpr rise) top.factorial_pos
  have more := Nat.mul_le_mul_left middle.factorial (Nat.factorial_le reverse)
  omega

private theorem counting (singleLeft : H1) (singleRight : H2) (long : H3) (value : ℕ) : a value ≤ 4 := by
  classical
  let pairs := ((Icc 1 value ×ˢ Icc 1 value).filter fun pair : ℕ × ℕ =>
    pair.1.factorial * pair.2.factorial = value)
  let sorted := pairs.filter fun pair => pair.1 ≤ pair.2
  let keys := sorted.image Prod.fst
  have data {pair : ℕ × ℕ} (member : pair ∈ pairs) :
      1 ≤ pair.1 ∧ pair.1 ≤ value ∧ 1 ≤ pair.2 ∧ pair.2 ≤ value ∧
      pair.1.factorial * pair.2.factorial = value := by
    simp only [pairs, mem_filter, mem_product, mem_Icc] at member
    exact ⟨member.1.1.1, member.1.1.2, member.1.2.1, member.1.2.2, member.2⟩
  have item {key : ℕ} (h : key ∈ keys) :
      ∃ upper, 1 ≤ key ∧ key ≤ upper ∧ key.factorial * upper.factorial = value := by
    obtain ⟨pair, member, rfl⟩ := mem_image.mp h
    obtain ⟨both, order⟩ := mem_filter.mp member
    have info := data both
    exact ⟨pair.2, info.1, order, info.2.2.2.2⟩
  have bound : keys.card ≤ 2 := by
    by_contra! tooMany
    obtain ⟨left, hl, middle, hm, right, hr, lm, mr⟩ := increasing_three tooMany
    obtain ⟨top, lp, _, ef⟩ := item hl
    obtain ⟨center, mp, _, es⟩ := item hm
    obtain ⟨bottom, _, rb, et⟩ := item hr
    have first := ef.trans es.symm
    have second := es.trans et.symm
    exact no_triple singleLeft singleRight long lp lm mr rb (upper_falls mp mr second)
      (upper_falls lp lm first) first second
  have injective : Set.InjOn Prod.fst (sorted : Set (ℕ × ℕ)) := by
    rintro ⟨first, upper⟩ hFirst ⟨second, other⟩ hSecond same
    change first = second at same
    subst second
    have info := data (mem_filter.mp hFirst).1
    have also := data (mem_filter.mp hSecond).1
    have equal : upper.factorial = other.factorial := Nat.mul_left_cancel first.factorial_pos
      (info.2.2.2.2.trans also.2.2.2.2.symm)
    have agree : upper = other := by
      by_cases large : 1 < upper ∨ 1 < other
      · exact (Nat.factorial_inj' large).mp equal
      · have hu : 1 ≤ upper := info.2.2.1
        have ho : 1 ≤ other := also.2.2.1
        omega
    cases agree
    rfl
  have sortedBound : sorted.card ≤ 2 := (card_image_of_injOn injective).symm.le.trans bound
  have cover : pairs ⊆ sorted ∪ sorted.image Prod.swap := by
    rintro ⟨first, second⟩ member
    by_cases order : first ≤ second
    · exact mem_union_left _ (mem_filter.mpr ⟨member, order⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨(second, first), mem_filter.mpr ⟨?_, by omega⟩, rfl⟩)
      obtain ⟨lo, hi, lo', hi', eq⟩ := data member
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨lo', hi'⟩, mem_Icc.mpr ⟨lo, hi⟩⟩,
        (Nat.mul_comm _ _).trans eq⟩
  change pairs.card ≤ 4
  have total := (card_le_card cover).trans (card_union_le _ _)
  have imageBound : (sorted.image Prod.swap).card ≤ sorted.card := card_image_le
  omega

theorem attains_four : a 720 = 4 := by
  have cutoff (first second : ℕ) (equal : first.factorial * second.factorial = 720) : first ≤ 6 := by
    by_contra! large
    have lower : 5040 ≤ first.factorial := calc
      5040 = (7 : ℕ).factorial := by decide
      _ ≤ _ := Nat.factorial_le large
    have upper := Nat.le_mul_of_pos_right first.factorial second.factorial_pos
    omega
  let small := ((Icc 1 6 ×ˢ Icc 1 6).filter fun pair : ℕ × ℕ =>
    pair.1.factorial * pair.2.factorial = 720)
  trans small.card
  · unfold a
    apply congrArg Finset.card
    ext ⟨first, second⟩
    simp only [small, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨⟨hf, _⟩, ⟨hs, _⟩⟩, equal⟩
      exact ⟨⟨⟨hf, cutoff _ _ equal⟩, ⟨hs, cutoff _ _ ((Nat.mul_comm _ _).trans equal)⟩⟩, equal⟩
    · rintro ⟨⟨⟨hf, upper⟩, ⟨hs, other⟩⟩, equal⟩
      exact ⟨⟨⟨hf, by omega⟩, ⟨hs, by omega⟩⟩, equal⟩
  · decide

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a108069.main := by
  intro singleLeft singleRight long
  refine ⟨⟨720, attains_four⟩, ?_⟩
  rintro value ⟨index, rfl⟩
  exact counting singleLeft singleRight long index

end OMA.R_oeis_a108069_R2
