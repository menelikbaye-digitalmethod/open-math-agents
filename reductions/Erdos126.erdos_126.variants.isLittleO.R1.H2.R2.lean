import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R1

/-!
Normalize a candidate set at its two largest elements. If their sum is D and their difference
is h, every other point is encoded by a smooth integer u in the half-open window from
(D-h)/2 to D-h. Both u and u+h use the same prime support, and a pair is admissible exactly
when u+v+h-D is supported. Conversely, deleting the larger endpoints of all inadmissible
pairs constructs an exact witness from a pool; a discarded endpoint may absorb many failures.

The first remaining question asks only for arbitrarily late, arbitrarily efficient pools.
The second asks whether efficient finite sets can advance by one or two dyadic levels.
Thinning the next set costs at most a factor two in the budget. Both conditions are necessary
as well as sufficient; neither is proved here. The progression bound eliminates a structured
pool family. Finite examples illustrate both a tight seed and tolerance of inadmissible pairs.
-/

namespace OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R2

open Finset Filter

private theorem distanceProduct (center right : ℕ) :
    (∏ index ∈ range (center + 1 + right),
      if index < center then center - index else if index = center then 1 else index - center) =
    center.factorial * right.factorial := by
  rw [prod_range_add, prod_range_succ]
  simp only [lt_irrefl, if_false, if_true, mul_one]
  congr 1
  · rw [← prod_range_add_one_eq_factorial, ← prod_range_reflect (fun index => index + 1) center]
    apply prod_congr rfl
    intro index member
    have below := mem_range.mp member
    rw [if_pos below]
    omega
  · rw [← prod_range_add_one_eq_factorial]
    apply prod_congr rfl
    intro index member
    rw [if_neg (by omega), if_neg (by omega)]
    omega

private theorem progressionDifference {prime stride base first last power : ℕ}
    (free : Nat.Coprime prime stride)
    (low : prime ^ power ∣ base + stride * first) (high : prime ^ power ∣ base + stride * last) :
    prime ^ power ∣ last - first := by
  apply (free.pow_left power).dvd_of_dvd_mul_left
  rw [Nat.mul_sub]
  simpa only [Nat.add_sub_add_left] using Nat.dvd_sub high low

theorem supportedProgressionBound (support : Finset ℕ) {base stride count floor : ℕ}
    (positive : 0 < base) (nonempty : 0 < count) (coprime : Nat.Coprime base stride)
    (lower : floor ≤ base) (floorPos : 0 < floor)
    (smooth : ∀ index < count, ∀ prime : ℕ, prime.Prime → prime ∣ base + stride * index → prime ∈ support) :
    floor ^ (count - support.card) ≤ count ^ count := by
  classical
  let value (index : ℕ) := base + stride * index
  have valPos (index : ℕ) : 0 < value index := by dsimp only [value]; omega
  have maximum (prime : ℕ) := (range count).exists_max_image (fun index => (value index).factorization prime)
    ⟨0, mem_range.mpr nonempty⟩
  choose peak peakIn tallest using maximum
  let removed := support.image peak
  let kept := range count \ removed
  have cardBound : count - support.card ≤ kept.card := by
    have hrem : removed.card ≤ support.card := card_image_le
    have hsub : removed ⊆ range count := by
      intro index member
      obtain ⟨prime, _, rfl⟩ := mem_image.mp member
      exact peakIn prime
    dsimp only [kept]
    rw [card_sdiff_of_subset hsub, card_range]
    omega
  have keptDvd : (∏ index ∈ kept, value index) ∣ count.factorial := by
    apply (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr (fun index _ => (valPos index).ne')) (Nat.factorial_pos _).ne').mp
    intro prime
    by_cases hp : prime.Prime
    · rw [Nat.factorization_prod_apply (fun index _ => (valPos index).ne')]
      by_cases member : prime ∈ support
      · let center := peak prime
        let gap (index : ℕ) := if index < center then center - index else if index = center then 1 else index - center
        have centerLt : center < count := mem_range.mp (peakIn prime)
        have gapPos (index : ℕ) : 0 < gap index := by dsimp only [gap]; split <;> (try split) <;> omega
        have compare (index : ℕ) (memberIndex : index ∈ kept) : (value index).factorization prime ≤ (gap index).factorization prime := by
          obtain ⟨inside, outside⟩ := mem_sdiff.mp memberIndex
          have ne : index ≠ center := fun eq => outside (eq ▸ mem_image.mpr ⟨prime, member, rfl⟩)
          by_cases dv : prime ∣ value index
          · have free : Nat.Coprime prime stride := hp.coprime_iff_not_dvd.mpr (by
              intro ds
              have db : prime ∣ base := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left ds index)).mpr dv
              have unit := Nat.dvd_gcd db ds
              rw [coprime] at unit
              exact hp.not_dvd_one unit)
            let power := (value index).factorization prime
            have self := (hp.pow_dvd_iff_le_factorization (valPos index).ne').mpr (le_refl power)
            have maxDvd := (hp.pow_dvd_iff_le_factorization (valPos center).ne').mpr (tallest prime index inside)
            apply (hp.pow_dvd_iff_le_factorization (gapPos index).ne').mp
            by_cases before : index < center
            · rw [show gap index = center - index by simp [gap, before]]
              exact progressionDifference free self maxDvd
            · rw [show gap index = index - center by simp [gap, before, ne]]
              exact progressionDifference free maxDvd self
          · simp [Nat.factorization_eq_zero_of_not_dvd dv]
        have rem : center + 1 + (count - 1 - center) = count := by omega
        have gapDvd : (∏ index ∈ range count, gap index) ∣ count.factorial := by
          have dist := distanceProduct center (count - 1 - center)
          rw [rem] at dist
          rw [show (∏ index ∈ range count, gap index) = _ from dist]
          refine (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial (by omega))
        calc
          _ ≤ ∑ index ∈ kept, (gap index).factorization prime := sum_le_sum compare
          _ ≤ ∑ index ∈ range count, (gap index).factorization prime := sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; omega)
          _ = (∏ index ∈ range count, gap index).factorization prime := (Nat.factorization_prod_apply (fun index _ => (gapPos index).ne')).symm
          _ ≤ count.factorial.factorization prime := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr (fun index _ => (gapPos index).ne')) (Nat.factorial_pos _).ne').mpr gapDvd prime
      · have vanish (index : ℕ) (hi : index ∈ kept) : (value index).factorization prime = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun divisor => member (smooth index (mem_range.mp (mem_sdiff.mp hi).1) prime hp divisor))
        rw [sum_eq_zero vanish]; omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  calc
    floor ^ (count - support.card) ≤ floor ^ kept.card := Nat.pow_le_pow_right floorPos cardBound
    _ = ∏ _index ∈ kept, floor := (prod_const floor).symm
    _ ≤ ∏ index ∈ kept, value index := prod_le_prod (by intros; omega) (fun index _ => lower.trans (Nat.le_add_right _ _))
    _ ≤ count.factorial := Nat.le_of_dvd (Nat.factorial_pos _) keptDvd
    _ ≤ count ^ count := Nat.factorial_le_pow count

theorem manyPrimesOnProgression (support : Finset ℕ) {start stride width : ℕ} (step : 0 < stride) (positive : 0 < width)
    (covered : ∀ index < 3 * width, ∀ prime : ℕ, prime.Prime → prime ∣ start + stride * index → prime ∈ support) :
    2 ^ width ≤ (2 * width) ^ support.card := by
  obtain ⟨common, base, delta, _, free, hs, hd⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right start step)
  have deltaPos : 0 < delta := by by_contra! zero; rw [Nat.eq_zero_of_le_zero zero, zero_mul] at hd; omega
  let bottom := base + delta * (2 * width)
  have low : 2 * width ≤ bottom := (Nat.le_mul_of_pos_left _ deltaPos).trans (Nat.le_add_left _ _)
  have good (index : ℕ) (hi : index < width) (prime : ℕ) (hp : prime.Prime) (dvd : prime ∣ bottom + delta * index) : prime ∈ support := by
    apply covered (2 * width + index) (by omega) prime hp
    have eq : start + stride * (2 * width + index) = (bottom + delta * index) * common := by rw [hs, hd]; dsimp only [bottom]; ring
    rw [eq]; exact dvd_mul_of_dvd_left dvd _
  have small := supportedProgressionBound support (base := bottom) (stride := delta) (count := width) (floor := 2 * width)
    (by omega) positive ((Nat.coprime_add_mul_left_left _ _ _).mpr free) low (by omega) good
  by_cases little : support.card ≤ width
  · apply Nat.le_of_mul_le_mul_left _ (pow_pos positive width)
    calc
      width ^ width * 2 ^ width = (2 * width) ^ width := by rw [mul_pow, Nat.mul_comm]
      _ = (2 * width) ^ (width - support.card) * (2 * width) ^ support.card := by rw [← pow_add, Nat.sub_add_cancel little]
      _ ≤ width ^ width * (2 * width) ^ support.card := Nat.mul_le_mul_right _ small
  · exact (Nat.pow_le_pow_left (show 2 ≤ 2 * width by omega) width).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem supportedEdge {members : Finset ℕ} {left right : ℕ} (hl : left ∈ members) (hr : right ∈ members) (apart : left ≠ right) :
    (left + right).primeFactors ⊆ (∏ pair ∈ members.offDiag, (pair.1 + pair.2)).primeFactors := by
  intro prime member
  obtain ⟨prim, divides, _⟩ := Nat.mem_primeFactors.mp member
  have nz : (∏ pair ∈ members.offDiag, (pair.1 + pair.2)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun pair pairIn => by have := (mem_offDiag.mp pairIn).2.2; omega)
  have edge : (left, right) ∈ members.offDiag := mem_offDiag.mpr ⟨hl, hr, apart⟩
  exact Nat.mem_primeFactors.mpr ⟨prim, divides.trans (dvd_prod_of_mem (fun pair : ℕ × ℕ => pair.1 + pair.2) edge), nz⟩

private theorem supportsProduct {members support : Finset ℕ}
    (edges : ∀ left ∈ members, ∀ right ∈ members, left ≠ right → (left + right).primeFactors ⊆ support) :
    (∏ pair ∈ members.offDiag, (pair.1 + pair.2)).primeFactors ⊆ support := by
  intro prime member
  obtain ⟨prim, dvd, _⟩ := Nat.mem_primeFactors.mp member
  obtain ⟨pair, inside, factor⟩ := (prim.prime.dvd_finsetProd_iff _).mp dvd
  obtain ⟨first, second, different⟩ := mem_offDiag.mp inside
  exact edges _ first _ second different (Nat.mem_primeFactors.mpr ⟨prim, factor, by omega⟩)

theorem fromSet {members : Finset ℕ} (large : 3 ≤ members.card) :
    let support := (∏ pair ∈ members.offDiag, (pair.1 + pair.2)).primeFactors
    ∃ denominator gap : ℕ, ∃ pool : Finset ℕ, 2 ∈ support ∧ denominator.primeFactors ⊆ support ∧
      0 < gap ∧ gap < denominator ∧ pool.card + 2 = members.card ∧
      (∀ unit ∈ pool, denominator - gap ≤ 2 * unit ∧ unit < denominator - gap ∧ unit.primeFactors ⊆ support ∧ (unit + gap).primeFactors ⊆ support) ∧
      (∀ left ∈ pool, ∀ right ∈ pool, left ≠ right → (left + right + gap - denominator).primeFactors ⊆ support) := by
  classical
  have hasTop : members.Nonempty := card_pos.mp (by omega)
  let top := members.max' hasTop
  have topIn : top ∈ members := max'_mem _ _
  let below := members.erase top
  have belowCard : below.card = members.card - 1 := card_erase_of_mem topIn
  have hasSecond : below.Nonempty := card_pos.mp (by omega)
  let second := below.max' hasSecond
  have secondIn : second ∈ below := max'_mem _ _
  have secondTop : second < top := lt_of_le_of_ne (le_max' _ _ (mem_erase.mp secondIn).2) (mem_erase.mp secondIn).1
  let rest := below.erase second
  have restCard : rest.card = below.card - 1 := card_erase_of_mem secondIn
  have lower (index : ℕ) (mem : index ∈ rest) : index ∈ members ∧ index < second := by
    obtain ⟨apart, inside⟩ := mem_erase.mp mem
    exact ⟨(mem_erase.mp inside).2, lt_of_le_of_ne (le_max' _ _ inside) apart⟩
  obtain ⟨third, thirdIn⟩ := card_pos.mp (show 0 < rest.card by omega)
  obtain ⟨thirdOrig, thirdSecond⟩ := lower third thirdIn
  let pool := rest.image (fun index => second + index)
  let support := (∏ pair ∈ members.offDiag, (pair.1 + pair.2)).primeFactors
  have twoOf {x y : ℕ} (hx : x ∈ members) (hy : y ∈ members) (apart : x ≠ y) (even : 2 ∣ x+y) : 2 ∈ support :=
    supportedEdge hx hy apart (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even, by omega⟩)
  have sec := (mem_erase.mp secondIn).2
  have two : 2 ∈ support := by
    by_cases first : 2 ∣ second + top
    · exact twoOf sec topIn secondTop.ne first
    by_cases next : 2 ∣ third + second
    · exact twoOf thirdOrig sec thirdSecond.ne next
    exact twoOf thirdOrig topIn (by omega) (by omega)
  refine ⟨second + top, top - second, pool, two, supportedEdge sec topIn secondTop.ne, by omega, by omega, ?_, ?_, ?_⟩
  · have eq : pool.card = rest.card := card_image_of_injective _ (by intro x y h; exact Nat.add_left_cancel h)
    omega
  · intro unit member
    obtain ⟨value, inside, rfl⟩ := mem_image.mp member
    obtain ⟨original, small⟩ := lower value inside
    refine ⟨by omega, by omega, supportedEdge sec original small.ne', ?_⟩
    rw [show second + value + (top - second) = value + top by omega]
    exact supportedEdge original topIn (by omega)
  · intro left leftIn right rightIn apart
    obtain ⟨x, xin, rfl⟩ := mem_image.mp leftIn
    obtain ⟨y, yin, rfl⟩ := mem_image.mp rightIn
    rw [show second + x + (second + y) + (top - second) - (second + top) = x + y by omega]
    exact supportedEdge (lower x xin).1 (lower y yin).1 (by omega)

private theorem supportTwice {support : Finset ℕ} {number : ℕ} (two : 2 ∈ support) (within : number.primeFactors ⊆ support) :
    (2 * number).primeFactors ⊆ support := by
  intro prime mem
  obtain ⟨prim, divides, nonzero⟩ := Nat.mem_primeFactors.mp mem
  rcases prim.dvd_mul.mp divides with left | right
  · exact ((Nat.prime_dvd_prime_iff_eq prim Nat.prime_two).mp left).symm ▸ two
  · exact within (Nat.mem_primeFactors.mpr ⟨prim, right, by intro z; simp [z] at nonzero⟩)

theorem extractPool {support pool : Finset ℕ} {denominator gap target : ℕ}
    (two : 2 ∈ support) (normal : denominator.primeFactors ⊆ support) (positive : 0 < gap) (short : gap < denominator)
    (units : ∀ unit ∈ pool, denominator - gap ≤ 2 * unit ∧ unit < denominator - gap ∧ unit.primeFactors ⊆ support ∧ (unit + gap).primeFactors ⊆ support)
    (capacity : target + ((pool.offDiag.filter (fun pair => pair.1 < pair.2 ∧ ¬ (pair.1 + pair.2 + gap - denominator).primeFactors ⊆ support)).image Prod.snd).card ≤ pool.card + 2) :
    ∃ members : Finset ℕ, members.card = target ∧ (∏ pair ∈ members.offDiag, (pair.1 + pair.2)).primeFactors ⊆ support := by
  classical
  let bad := pool.offDiag.filter (fun pair => pair.1 < pair.2 ∧ ¬ (pair.1 + pair.2 + gap - denominator).primeFactors ⊆ support)
  let removed := bad.image Prod.snd
  let kept := pool \ removed
  have deleted : removed ⊆ pool := by
    intro index member
    obtain ⟨pair, mem, rfl⟩ := mem_image.mp member
    exact (mem_offDiag.mp (mem_filter.mp mem).1).2.1
  have keptCap : target ≤ kept.card + 2 := by
    have remains : kept.card = pool.card - removed.card := card_sdiff_of_subset deleted
    change target + removed.card ≤ _ at capacity
    omega
  have retain {x : ℕ} (inside : x ∈ kept) := units x (mem_sdiff.mp inside).1
  have safe {x y : ℕ} (first : x ∈ kept) (second : y ∈ kept) (apart : x < y) : (x+y+gap-denominator).primeFactors ⊆ support := by
    by_contra failed
    have edge : (x,y) ∈ bad := mem_filter.mpr ⟨mem_offDiag.mpr ⟨(mem_sdiff.mp first).1, (mem_sdiff.mp second).1, apart.ne⟩, apart, failed⟩
    exact (mem_sdiff.mp second).2 (mem_image.mpr ⟨(x,y), edge, rfl⟩)
  let left := denominator - gap
  let right := denominator + gap
  let entry (unit : ℕ) := 2 * unit + gap - denominator
  have order : left < right := by dsimp [left,right]; omega
  have entryLt {x : ℕ} (inside : x ∈ kept) : entry x < left := by have := (retain inside).2.1; dsimp only [entry,left]; omega
  have lowerEq {x : ℕ} (inside : x ∈ kept) : entry x + left = 2 * x := by have := (retain inside).1; dsimp only [entry,left]; omega
  let family := insert left (insert right (kept.image entry))
  have firstOut : left ∉ kept.image entry := by intro mem; obtain ⟨x,hx,eq⟩ := mem_image.mp mem; have := entryLt hx; omega
  have secondOut : right ∉ kept.image entry := by intro mem; obtain ⟨x,hx,eq⟩ := mem_image.mp mem; have := entryLt hx; omega
  have familyCard : target ≤ family.card := by
    have imageSize : (kept.image entry).card = kept.card := card_image_of_injOn (by intro x hx y hy eq; have := lowerEq hx; have := lowerEq hy; omega)
    dsimp only [family]
    rw [card_insert_of_notMem (by simpa only [mem_insert, not_or] using And.intro order.ne firstOut), card_insert_of_notMem secondOut, imageSize]
    omega
  have vertex {x : ℕ} (h : x ∈ family) : x = left ∨ x = right ∨ ∃ u ∈ kept, entry u = x := by
    simpa only [family, mem_insert, mem_image] using h
  have twoLeft {u : ℕ} (hu : u ∈ kept) : (left + entry u).primeFactors ⊆ support := by
    rw [Nat.add_comm, lowerEq hu]; exact supportTwice two (retain hu).2.2.1
  have twoRight {u : ℕ} (hu : u ∈ kept) : (right + entry u).primeFactors ⊆ support := by
    have h := lowerEq hu
    rw [show right + entry u = 2 * (u+gap) by dsimp only [left] at h; dsimp only [right]; omega]
    exact supportTwice two (retain hu).2.2.2
  have anchor : (left + right).primeFactors ⊆ support := by
    rw [show left + right = 2 * denominator by dsimp only [left,right]; omega]; exact supportTwice two normal
  have supported {x y : ℕ} (hx : x ∈ family) (hy : y ∈ family) (ne : x ≠ y) : (x+y).primeFactors ⊆ support := by
    rcases vertex hx with rfl | rfl | ⟨u,hu,rfl⟩ <;> rcases vertex hy with rfl | rfl | ⟨v,hv,rfl⟩
    · contradiction
    · exact anchor
    · exact twoLeft hv
    · simpa only [Nat.add_comm] using anchor
    · contradiction
    · exact twoRight hv
    · simpa only [Nat.add_comm] using twoLeft hu
    · simpa only [Nat.add_comm] using twoRight hu
    · have eu := lowerEq hu
      have ev := lowerEq hv
      have sumEq : entry u + entry v = 2 * (u+v+gap-denominator) := by dsimp only [left] at eu ev; omega
      rw [sumEq]
      apply supportTwice two
      rcases lt_or_gt_of_ne (show u ≠ v by intro same; exact ne (congrArg entry same)) with before | after
      · exact safe hu hv before
      · simpa only [Nat.add_comm v u] using safe hv hu after
  obtain ⟨members, subset, size⟩ := exists_subset_card_eq familyCard
  exact ⟨members, size, supportsProduct (fun x hx y hy neq => supported (subset hx) (subset hy) neq)⟩

set_option maxRecDepth 8192 in
theorem tolerantExample :
    let support : Finset ℕ := {2,3,5,7,11}
    let pool : Finset ℕ := {210,216,224,231,252,294,336,378}
    ((pool.offDiag.filter (fun pair => pair.1 < pair.2 ∧ ¬ (pair.1+pair.2+84-504).primeFactors ⊆ support)).image Prod.snd = {378}) ∧
    ∃ members : Finset ℕ, members.card = 9 ∧ (∏ pair ∈ members.offDiag, (pair.1 + pair.2)).primeFactors ⊆ support := by
  constructor
  · decide +kernel
  · apply extractPool (pool := {210,216,224,231,252,294,336,378}) (denominator := 504) (gap := 84) <;> decide +kernel

theorem finiteBudgetSeed : ∃ members : Finset ℕ, members.card = 2 ^ 2 ∧
    2 * (∏ pair ∈ members.offDiag, (pair.1 + pair.2)).primeFactors.card ≤ 2 ^ 2 := by
  obtain ⟨members, size, supported⟩ := extractPool (support := {2,3}) (pool := {8,12}) (denominator := 18) (gap := 4) (target := 4)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact ⟨members, size, (Nat.mul_le_mul_left _ (card_le_card supported)).trans (by decide)⟩

set_option maxRecDepth 8192 in
theorem sixteenPointExample : ∃ members : Finset ℕ, members.card = 16 ∧
    (∏ pair ∈ members.offDiag, (pair.1 + pair.2)).primeFactors ⊆ {2,3,5,7,11,13,17,19,23} := by
  apply extractPool (pool := {24,25,26,27,28,30,32,34,36,38,40,42,44,46}) (denominator := 56) (gap := 8) <;> decide +kernel

private theorem subsetSupport {small big : Finset ℕ} (sub : small ⊆ big) :
    (∏ pair ∈ small.offDiag, (pair.1 + pair.2)).primeFactors.card ≤ (∏ pair ∈ big.offDiag, (pair.1 + pair.2)).primeFactors.card :=
  card_le_card (supportsProduct (fun _ hx _ hy apart => supportedEdge (sub hx) (sub hy) apart))

private theorem integerBudgets (original : OMA.R_Erdos126_erdos_126_variants_isLittleO_R1.H2) {gain : ℕ} (positive : 0 < gain) :
    ∃ start : ℕ, ∀ k ≥ start, ∃ members : Finset ℕ, members.card = 2 ^ k ∧
      gain * k * (∏ pair ∈ members.offDiag, (pair.1 + pair.2)).primeFactors.card ≤ 2 ^ k := by
  have gp : (0 : ℝ) < gain := by exact_mod_cast positive
  obtain ⟨start, beyond⟩ := eventually_atTop.mp (original (1 / (gain : ℝ)) (by positivity))
  refine ⟨max 1 start, ?_⟩
  intro k large
  obtain ⟨members, size, budget⟩ := beyond k ((le_max_right _ _).trans large)
  refine ⟨members, size, ?_⟩
  let count := (∏ pair ∈ members.offDiag, (pair.1 + pair.2)).primeFactors.card
  have kp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from (le_max_left _ _).trans large)
  have scaled := mul_le_mul_of_nonneg_left ((le_div_iff₀ kp).mp budget) gp.le
  have lifted : (gain : ℝ) * k * count ≤ (2 : ℝ) ^ k := by
    calc _ = (gain : ℝ) * (count * (k : ℝ)) := by ring
         _ ≤ (gain : ℝ) * ((1 / gain) * (2 : ℝ) ^ k) := scaled
         _ = (2 : ℝ) ^ k := by field_simp
  exact_mod_cast lifted

def H1 : Prop :=
  ∀ gain cutoff : ℕ, 1 ≤ gain → ∃ k ≥ max 2 cutoff, ∃ denominator gap : ℕ, ∃ support pool : Finset ℕ,
    gain * k * support.card ≤ 2 ^ k ∧ 2 ∈ support ∧ denominator.primeFactors ⊆ support ∧ 0 < gap ∧ gap < denominator ∧
    (∀ unit ∈ pool, denominator - gap ≤ 2 * unit ∧ unit < denominator - gap ∧ unit.primeFactors ⊆ support ∧ (unit + gap).primeFactors ⊆ support) ∧
    2 ^ k + ((pool.offDiag.filter (fun pair => pair.1 < pair.2 ∧ ¬ (pair.1 + pair.2 + gap - denominator).primeFactors ⊆ support)).image Prod.snd).card ≤ pool.card + 2

def H2 : Prop :=
  ∀ gain : ℕ, 1 ≤ gain → ∃ start : ℕ, ∀ k ≥ start, ∀ members : Finset ℕ, members.card = 2 ^ k →
    gain * k * (∏ pair ∈ members.offDiag, (pair.1 + pair.2)).primeFactors.card ≤ 2 ^ k →
    ∃ next ∈ Icc (k + 1) (k + 2), ∃ larger : Finset ℕ, larger.card = 2 ^ next ∧
      gain * next * (∏ pair ∈ larger.offDiag, (pair.1 + pair.2)).primeFactors.card ≤ 2 ^ next

theorem main : H1 → H2 → OMA.R_Erdos126_erdos_126_variants_isLittleO_R1.H2 := by
  intro seeds grows ε eps
  obtain ⟨gain, bigger⟩ := exists_nat_gt (max (1 : ℝ) (1 / ε))
  have gp : 0 < gain := by exact_mod_cast (show (0 : ℝ) < gain by have := (le_max_left _ _).trans_lt bigger; linarith)
  have enough : 1 ≤ ε * (gain : ℝ) := by
    have beyond := (le_max_right _ _).trans_lt bigger
    simpa only [mul_comm] using ((div_lt_iff₀ eps).mp beyond).le
  have double : 1 ≤ 2 * gain := by omega
  obtain ⟨start, advance⟩ := grows (2 * gain) double
  obtain ⟨initial, high, denominator, gap, support, pool, budget, two, normal, pos, short, units, capacity⟩ := seeds (2 * gain) start double
  obtain ⟨first, size, covered⟩ := extractPool two normal pos short units capacity
  let good (k : ℕ) := ∃ members : Finset ℕ, members.card = 2 ^ k ∧
    (2 * gain) * k * (∏ pair ∈ members.offDiag, (pair.1 + pair.2)).primeFactors.card ≤ 2 ^ k
  have head : good initial := ⟨first, size, (Nat.mul_le_mul_left _ (card_le_card covered)).trans budget⟩
  have noGaps : ∀ k ≥ initial, good k ∨ good (k + 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact Or.inl head
    | succ k large prior =>
      rcases prior with ⟨members, sz, cost⟩ | next
      · obtain ⟨next, window, found⟩ := advance k ((le_max_right _ _).trans (high.trans large)) members sz cost
        obtain ⟨lower, upper⟩ := mem_Icc.mp window
        rcases (show next = k + 1 ∨ next = k + 2 by omega) with rfl | rfl
        · exact Or.inl found
        · exact Or.inr found
      · exact Or.inl next
  apply eventually_atTop.mpr
  refine ⟨initial, ?_⟩
  intro k late
  have kpos : 0 < k := by have := (le_max_left 2 start).trans (high.trans late); omega
  have found : ∃ members : Finset ℕ, members.card = 2 ^ k ∧
      gain * k * (∏ pair ∈ members.offDiag, (pair.1 + pair.2)).primeFactors.card ≤ 2 ^ k := by
    rcases noGaps k late with ⟨members, sz, cost⟩ | ⟨members, sz, cost⟩
    · exact ⟨members, sz, (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k (by omega : gain ≤ 2 * gain))).trans cost⟩
    · obtain ⟨smaller, sub, eq⟩ := exists_subset_card_eq (s := members) (show 2 ^ k ≤ members.card by rw [sz]; exact Nat.pow_le_pow_right (by decide) (by omega))
      refine ⟨smaller, eq, Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 2)⟩
      let costSmall := (∏ pair ∈ smaller.offDiag, (pair.1 + pair.2)).primeFactors.card
      let costBig := (∏ pair ∈ members.offDiag, (pair.1 + pair.2)).primeFactors.card
      calc
        2 * (gain * k * costSmall) = (2 * gain) * k * costSmall := by ring
        _ ≤ (2 * gain) * (k + 1) * costBig := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (subsetSupport sub)
        _ ≤ 2 * 2 ^ k := by simpa only [pow_succ'] using cost
  obtain ⟨members, sz, cost⟩ := found
  refine ⟨members, sz, ?_⟩
  let count := (∏ pair ∈ members.offDiag, (pair.1 + pair.2)).primeFactors.card
  have realCost : (gain : ℝ) * k * count ≤ (2 : ℝ) ^ k := by exact_mod_cast cost
  apply (le_div_iff₀ (by exact_mod_cast kpos : (0 : ℝ) < k)).mpr
  have compare := mul_le_mul_of_nonneg_right enough (show (0 : ℝ) ≤ count * (k : ℝ) by positivity)
  calc (count : ℝ) * k ≤ ε * ((gain : ℝ) * k * count) := by linarith only [compare]
       _ ≤ ε * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_left realCost eps.le

theorem necessary (original : OMA.R_Erdos126_erdos_126_variants_isLittleO_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro gain cutoff gp
    obtain ⟨start, beyond⟩ := integerBudgets original gp
    let k := max (max 2 cutoff) start
    obtain ⟨members, size, cost⟩ := beyond k (le_max_right _ _)
    have twoBound : 2 ≤ k := (le_max_left 2 cutoff).trans (le_max_left _ _)
    have atLeast := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) twoBound
    obtain ⟨denominator, gap, pool, two, normal, pos, short, count, units, all⟩ := fromSet (members := members) (by rw [size]; omega)
    let support := (∏ pair ∈ members.offDiag, (pair.1 + pair.2)).primeFactors
    refine ⟨k, le_max_left _ _, denominator, gap, support, pool, cost, two, normal, pos, short, units, ?_⟩
    have noBad : pool.offDiag.filter (fun pair => pair.1 < pair.2 ∧ ¬ (pair.1 + pair.2 + gap - denominator).primeFactors ⊆ support) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro pair bad
      obtain ⟨mem, _, outside⟩ := mem_filter.mp bad
      obtain ⟨left, right, different⟩ := mem_offDiag.mp mem
      exact outside (all _ left _ right different)
    rw [noBad, image_empty, card_empty, Nat.add_zero, count, size]
  · intro gain gp
    obtain ⟨start, beyond⟩ := integerBudgets original gp
    refine ⟨start, ?_⟩
    intro k late _members _size _cost
    exact ⟨k + 1, mem_Icc.mpr ⟨le_rfl, by omega⟩, beyond _ (by omega)⟩

end OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R2
