import OMAStatements.S_oeis_a377285

namespace OMA.R_oeis_a377285_R1

open Finset PowerSeries OMA.S_oeis_a377285 Filter
open scoped PowerSeries.WithPiTopology Polynomial

def H1 : Prop := ∀ order start : ℕ, 12 < order →
  (∀ offset ≤ order, Odd (order.choose offset) →
    (24 * (start + offset) + 1).sqrt ^ 2 ≠ 24 * (start + offset) + 1) →
  ((1 - Polynomial.X : ℤ[X]) ^ order *
    ∏ part ∈ range (start + order), (1 + Polynomial.X ^ (part + 1))).coeff (start + order) ≠ 0

def H2 : Prop := ∀ order start : ℕ, 12 < order → 2 * start ≤ order * (3 * order - 1) →
  let hits := (range (order + 1)).filter fun offset => Odd (order.choose offset) ∧
    (24 * (start + offset) + 1).sqrt ^ 2 = 24 * (start + offset) + 1
  2 ≤ hits.card → Even hits.card →
  ((1 - Polynomial.X : ℤ[X]) ^ order *
    ∏ part ∈ range (start + order), (1 + Polynomial.X ^ (part + 1))).coeff (start + order) ≠ 0

theorem distinct_product (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    HasProd (fun part : ℕ => (1 + X ^ (part + 1) : R⟦X⟧)) (mk fun index => (q index : R)) := by
  simpa [sum_range_succ, Nat.Partition.countRestricted_two, q] using
    (Nat.Partition.hasProd_powerSeriesMk_card_countRestricted R (m := 2) (by decide))

theorem pentagonal_square (index : ℤ) :
    (6 * index - 1) ^ 2 = 24 * (pentagonal index : ℤ) + 1 := by
  nlinarith only [two_mul_natCast_pentagonal index]

theorem square_test (value : ℕ) :
    (24 * value + 1).sqrt ^ 2 = 24 * value + 1 ↔ value ∈ Set.range pentagonal := by
  constructor
  · intro square
    let root := (24 * value + 1).sqrt
    have rootSq : root ^ 2 = 24 * value + 1 := square
    have modSq : (root % 6) ^ 2 % 6 = 1 := by
      have same := (Nat.mod_modEq root 6).pow 2
      change (root % 6) ^ 2 % 6 = root ^ 2 % 6 at same
      rw [same, rootSq]
      omega
    have res : root % 6 = 1 ∨ root % 6 = 5 := by
      have bound := Nat.mod_lt root (by decide : 0 < 6)
      interval_cases residue : root % 6 <;> simp_all
    have getIndex (index : ℤ) (h : 6 * index - 1 = root ∨ 6 * index - 1 = -(root : ℤ)) :
        pentagonal index = value := by
      have eqRoot : (root : ℤ) ^ 2 = 24 * (value : ℤ) + 1 := by exact_mod_cast rootSq
      have eqPoint := pentagonal_square index
      rcases h with hp | hn
      · rw [hp, eqRoot] at eqPoint
        omega
      · rw [hn, neg_sq, eqRoot] at eqPoint
        omega
    rcases res with pos | neg
    · refine ⟨-((root / 6 : ℕ) : ℤ), getIndex _ (.inr ?_)⟩
      omega
    · refine ⟨((root / 6 : ℕ) : ℤ) + 1, getIndex _ (.inl ?_)⟩
      omega
  · rintro ⟨index, rfl⟩
    have absSq : ((6 * index - 1).natAbs : ℤ) ^ 2 = 24 * (pentagonal index : ℤ) + 1 := by
      rw [Int.natCast_natAbs, sq_abs, pentagonal_square]
    have natural : (6 * index - 1).natAbs ^ 2 = 24 * pentagonal index + 1 := by exact_mod_cast absSq
    rw [← natural]
    simp only [pow_two, Nat.sqrt_eq]

theorem parity_q (value : ℕ) : (q value : ZMod 2) =
    if (24 * value + 1).sqrt ^ 2 = 24 * value + 1 then 1 else 0 := by
  classical
  have prod : HasProd (fun part : ℕ => (1 - X ^ (part + 1) : (ZMod 2)⟦X⟧))
      (mk fun index => (q index : ZMod 2)) := by
    have minus (part : ℕ) : (1 - X ^ (part + 1) : (ZMod 2)⟦X⟧) = 1 + X ^ (part + 1) := by
      apply PowerSeries.ext
      intro degree
      rw [map_sub, map_add, CharTwo.sub_eq_add]
    simpa only [minus] using distinct_product (ZMod 2)
  have series := prod.unique (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow (ZMod 2))
  have valueEq := congrArg (coeff (R := ZMod 2) value) series
  rw [coeff_mk] at valueEq
  by_cases hit : value ∈ Set.range pentagonal
  · rw [if_pos ((square_test value).mpr hit), valueEq]
    obtain ⟨index, rfl⟩ := hit
    rw [coeff_pentagonalSeries_pentagonal]
    simp [Int.coe_negOnePow, CharTwo.neg_eq]
  · rw [if_neg (fun h => hit ((square_test value).mp h)), valueEq]
    exact coeff_pentagonalSeries_eq_zero _ hit

theorem difference_parity (order start : ℕ) :
    ((Δ^[order] (fun index => (q index : ℤ)) start : ℤ) : ZMod 2) =
      (((range (order + 1)).filter fun offset => Odd (order.choose offset) ∧
        (24 * (start + offset) + 1).sqrt ^ 2 = 24 * (start + offset) + 1).card : ZMod 2) := by
  change (((fwdDiff 1)^[order] (fun index => (q index : ℤ)) start : ℤ) : ZMod 2) = _
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one, Int.cast_sum, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, CharTwo.neg_eq, one_pow, one_mul, Int.cast_natCast]
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro offset membership
  rw [parity_q]
  by_cases parity : Odd (order.choose offset)
  · rw [parity.natCast_zmod_two]
    simp [parity]
  · rw [(ZMod.natCast_eq_zero_iff_even).mpr (Nat.not_odd_iff_even.mp parity)]
    simp [parity]

theorem collision_bound (order start left right : ℕ) (ordered : left < right) (bounded : right ≤ order)
    (first : start + left ∈ Set.range pentagonal) (second : start + right ∈ Set.range pentagonal) :
    2 * start ≤ order * (3 * order - 1) := by
  obtain ⟨leftIndex, leftEq⟩ := first
  obtain ⟨rightIndex, rightEq⟩ := second
  let low := |6 * leftIndex - 1|
  let high := |6 * rightIndex - 1|
  have lowSq : low ^ 2 = 24 * ((start : ℤ) + left) + 1 := by
    simp only [low, sq_abs, pentagonal_square, leftEq, Nat.cast_add]
  have highSq : high ^ 2 = 24 * ((start : ℤ) + right) + 1 := by
    simp only [high, sq_abs, pentagonal_square, rightEq, Nat.cast_add]
  have increasing : low < high := by
    by_contra! reversed
    have squares := sq_le_sq' (by dsimp [low, high]; linarith [abs_nonneg (6 * leftIndex - 1), abs_nonneg (6 * rightIndex - 1)]) reversed
    rw [lowSq, highSq] at squares
    omega
  have oddLow : Odd low := odd_abs.mpr ⟨3 * leftIndex - 1, by ring⟩
  have oddHigh : Odd high := odd_abs.mpr ⟨3 * rightIndex - 1, by ring⟩
  obtain ⟨lowHalf, lower⟩ := oddLow
  obtain ⟨highHalf, upper⟩ := oddHigh
  have gap : low + 2 ≤ high := by omega
  have positive : 0 ≤ low := abs_nonneg _
  have squareGap := mul_self_le_mul_self (by linarith : 0 ≤ low + 2) gap
  have boundZ : (right : ℤ) ≤ order := by exact_mod_cast bounded
  have upperRoot : low ≤ 6 * (order : ℤ) - 1 := by nlinarith
  have cap := mul_self_le_mul_self positive upperRoot
  have orderPos : 1 ≤ order := by omega
  zify [show 1 ≤ 3 * order by omega]
  nlinarith

theorem difference_coeff (order start : ℕ) :
    Δ^[order] (fun index => (q index : ℤ)) start =
    coeff (start + order) ((1 - X : ℤ⟦X⟧) ^ order * PowerSeries.mk (fun index => (q index : ℤ))) := by
  induction order generalizing start with
  | zero => simp
  | succ order ih =>
    rw [Function.iterate_succ_apply', Δ, ih, ih, pow_succ]
    have rearrange : (1 - X : ℤ⟦X⟧) ^ order * (1 - X) * PowerSeries.mk (fun index => (q index : ℤ)) =
        (1 - X) ^ order * PowerSeries.mk (fun index => (q index : ℤ)) -
        ((1 - X) ^ order * PowerSeries.mk (fun index => (q index : ℤ))) * X := by ring
    rw [rearrange, map_sub, show start + (order + 1) = (start + order) + 1 by omega]
    simpa only [pow_one, show start + 1 + order = start + order + 1 by omega] using
      congrArg (fun z : ℤ => coeff (start + order + 1) ((1 - X : ℤ⟦X⟧) ^ order * PowerSeries.mk (fun index => (q index : ℤ))) - z)
        (coeff_mul_X_pow ((1 - X : ℤ⟦X⟧) ^ order * PowerSeries.mk (fun index => (q index : ℤ))) 1 (start + order)).symm

theorem finite_coeff (order start : ℕ) :
    Δ^[order] (fun index => (q index : ℤ)) start =
    ((1 - Polynomial.X : ℤ[X]) ^ order *
        ∏ part ∈ range (start + order), (1 + Polynomial.X ^ (part + 1))).coeff (start + order) := by
  let degree := start + order
  let partialProduct (length : ℕ) : ℤ⟦X⟧ := (1 - X) ^ order * ∏ part ∈ range length, (1 + X ^ (part + 1))
  have stable : ∀ length ≥ degree, coeff degree (partialProduct length) = coeff degree (partialProduct degree) := by
    intro length bound
    induction length, bound using Nat.le_induction with
    | base => rfl
    | succ length bound ih =>
      have step : partialProduct (length + 1) = partialProduct length + partialProduct length * X ^ (length + 1) := by
        simp only [partialProduct, prod_range_succ]; ring
      rw [step, map_add, coeff_mul_X_pow', if_neg (by omega), add_zero, ih]
  have lim := ((distinct_product ℤ).tendsto_prod_nat.const_mul ((1 - X : ℤ⟦X⟧) ^ order))
  have limCoeff := (PowerSeries.WithPiTopology.continuous_coeff (R := ℤ) degree).continuousAt.tendsto.comp lim
  have eventual : ∀ᶠ length : ℕ in atTop, coeff degree (partialProduct length) = coeff degree (partialProduct degree) :=
    eventually_atTop.mpr ⟨degree, stable⟩
  have finite := tendsto_nhds_unique limCoeff (tendsto_nhds_of_eventually_eq eventual)
  rw [difference_coeff, ← Polynomial.coeff_coe]
  have productMap : ((∏ part ∈ range degree, (1 + Polynomial.X ^ (part + 1)) : ℤ[X]) : ℤ⟦X⟧) =
      ∏ part ∈ range degree, (1 + X ^ (part + 1)) := by
    calc
      _ = ∏ part ∈ range degree, Polynomial.coeToPowerSeries.ringHom (1 + Polynomial.X ^ (part + 1) : ℤ[X]) :=
        map_prod Polynomial.coeToPowerSeries.ringHom _ _
      _ = _ := by simp
  dsimp only [degree] at productMap
  rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_X, productMap]
  exact finite

theorem odd_at_distant_pentagonal (order start : ℕ) (distant : order * (3 * order - 1) < 2 * start)
    (point : start ∈ Set.range pentagonal) : Odd (Δ^[order] (fun index => (q index : ℤ)) start) := by
  let hits := (range (order + 1)).filter fun offset => Odd (order.choose offset) ∧
    (24 * (start + offset) + 1).sqrt ^ 2 = 24 * (start + offset) + 1
  have onlyZero : hits = {0} := by
    ext offset
    rw [mem_singleton]
    constructor
    · intro member
      obtain ⟨bound, _, hit⟩ := mem_filter.mp member
      by_contra ne
      have cap := collision_bound order start 0 offset (by omega) (by have := mem_range.mp bound; omega)
        (by simpa only [Nat.add_zero] using point) ((square_test _).mp hit)
      omega
    · rintro rfl
      apply mem_filter.mpr
      simpa using (square_test start).mpr point
  have parity := difference_parity order start
  change _ = (hits.card : ZMod 2) at parity
  rw [onlyZero, card_singleton, Nat.cast_one] at parity
  exact ZMod.intCast_eq_one_iff_odd.mp parity

theorem unbounded_odd_differences (order bound : ℕ) :
    ∃ start ≥ bound, Odd (Δ^[order] (fun index => (q index : ℤ)) start) := by
  let index := order * (3 * order - 1) + bound + 1
  have pos : 1 ≤ index := by dsimp [index]; omega
  have indexLe : index ≤ pentagonal (index : ℤ) := by
    have identity := two_mul_natCast_pentagonal (index : ℤ)
    have posZ : (1 : ℤ) ≤ index := by exact_mod_cast pos
    zify
    nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ index) (by omega : (0 : ℤ) ≤ (index : ℤ) - 1)]
  have indexDef : index = order * (3 * order - 1) + bound + 1 := rfl
  refine ⟨pentagonal (index : ℤ), ?_, odd_at_distant_pentagonal _ _ ?_ ⟨_,rfl⟩⟩ <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a377285.main := by
  intro empty collision order orderLarge start vanish
  let hits := (range (order + 1)).filter fun offset => Odd (order.choose offset) ∧
    (24 * (start + offset) + 1).sqrt ^ 2 = 24 * (start + offset) + 1
  have parity := difference_parity order start
  rw [vanish, Int.cast_zero] at parity
  have evenHits : Even hits.card := ZMod.natCast_eq_zero_iff_even.mp parity.symm
  have zeroCoeff := (finite_coeff order start).symm.trans vanish
  by_cases none : hits.card = 0
  · apply empty order start orderLarge _ zeroCoeff
    intro offset bound odd hit
    have member : offset ∈ hits := mem_filter.mpr ⟨mem_range.mpr (by omega), odd, hit⟩
    have pos := Finset.card_pos.mpr ⟨offset, member⟩
    omega
  · have atLeast : 2 ≤ hits.card := by obtain ⟨half, eq⟩ := evenHits; omega
    obtain ⟨left, hl, right, hr, diff⟩ := Finset.one_lt_card.mp atLeast
    obtain ⟨leftBound, _, leftSquare⟩ := mem_filter.mp hl
    obtain ⟨rightBound, _, rightSquare⟩ := mem_filter.mp hr
    have lBound := mem_range.mp leftBound
    have rBound := mem_range.mp rightBound
    have lPoint := (square_test _).mp leftSquare
    have rPoint := (square_test _).mp rightSquare
    have bound : 2 * start ≤ order * (3 * order - 1) := by
      rcases lt_or_gt_of_ne diff with ordered | reversed
      · exact collision_bound order start left right ordered (by omega) lPoint rPoint
      · exact collision_bound order start right left reversed (by omega) rPoint lPoint
    exact collision order start orderLarge bound atLeast evenHits zeroCoeff

end OMA.R_oeis_a377285_R1
