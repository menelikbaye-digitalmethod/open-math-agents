import OMAReductions.R_Erdos30_erdos_30_R3
import Mathlib

/-!
# The inverse Sidon ruler problem

Let `width k` be the least interval length that holds `k` marks of a Sidon ruler.
The two proposed estimates concern lengths, not capacities: doubling the rank costs at least
four times the width up to an error of order `k^(1+ε)`; adding `⌈k^ε⌉` marks costs at least
`k^(1+ε)` in width. These are hypotheses, not established estimates. Their combination gives
the required upper bound on the gain in capacity under doubling the square-root scale.

The unconditional `capacity_edge_bound` counts distinct positive differences in the two end
windows. It gives an elementary lower bound for width increments in `width_step_floor`.
Clipping the Bose rulers of the two adjacent power-of-two orders also proves the entire
exponent range `δ ≥ 1` at every scale `m ≥ 392`, with neither length hypothesis.
-/

namespace OMA.R_Erdos30_erdos_30_R3_H2_R2

open Filter
open OMA.R_Erdos30_erdos_30_R3 (h_mono card_le_h bose_sidon square_upper)

def H1 : Prop :=
  let width := fun marks : ℕ => sInf {size : ℕ | marks ≤ Erdos30.h size}
  ∀ exponent : ℝ, 0 < exponent → exponent ≤ 1 / 2 → ∃ cutoff : ℕ, ∀ marks ≥ cutoff,
    4 * (width marks : ℝ) ≤ width (2 * marks) + (marks : ℝ) ^ (1 + exponent)

def H2 : Prop :=
  let width := fun marks : ℕ => sInf {size : ℕ | marks ≤ Erdos30.h size}
  ∀ exponent : ℝ, 0 < exponent → exponent ≤ 1 / 2 → ∃ cutoff : ℕ, ∀ marks ≥ cutoff,
    (width marks : ℝ) + (marks : ℝ) ^ (1 + exponent) ≤
      width (marks + ⌈(marks : ℝ) ^ exponent⌉₊)

theorem enough_marks (marks : ℕ) : {size : ℕ | marks ≤ Erdos30.h size}.Nonempty := by
  let power := 2 ^ (marks + 1)
  have primePower : IsPrimePow power := (isPrimePow_nat_iff _).mpr
    ⟨2, marks + 1, Nat.prime_two, Nat.succ_pos _, rfl⟩
  refine ⟨power ^ 2 - 1, le_trans ?_ (bose_sidon primePower)⟩
  change marks ≤ 2 ^ (marks + 1)
  exact (Nat.le_succ marks).trans ((marks + 1).lt_two_pow_self.le)

theorem width_le_iff (marks size : ℕ) :
    sInf {length : ℕ | marks ≤ Erdos30.h length} ≤ size ↔ marks ≤ Erdos30.h size := by
  constructor
  · intro bound
    exact (Nat.sInf_mem (enough_marks marks) : marks ≤ Erdos30.h _).trans (h_mono bound)
  · intro fits; exact Nat.sInf_le (s := {length : ℕ | marks ≤ Erdos30.h length}) fits

private theorem extremal_ruler (size : ℕ) : ∃ ruler : Finset ℕ, ruler ⊆ Finset.Icc 1 size ∧
    IsSidon (ruler : Set ℕ) ∧ ruler.card = Erdos30.h size := by
  classical
  let choices := (Finset.Icc 1 size).powerset.filter fun ruler : Finset ℕ => IsSidon (ruler : Set ℕ)
  have inhabited : choices.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro mark member; simp at member
  obtain ⟨ruler, member, attained⟩ := Finset.exists_mem_eq_sup choices inhabited Finset.card
  obtain ⟨subset, sidon⟩ := Finset.mem_filter.mp member
  exact ⟨ruler, Finset.mem_powerset.mp subset, sidon, attained.symm⟩

private theorem translated_capacity (ruler : Finset ℕ) (origin width : ℕ)
    (sidon : IsSidon (ruler : Set ℕ)) (inside : ∀ mark ∈ ruler, origin < mark ∧ mark ≤ origin + width) :
    ruler.card ≤ Erdos30.h width := by
  let moved := ruler.image (fun mark => mark - origin)
  have injective : Set.InjOn (fun mark : ℕ => mark - origin) (ruler : Set ℕ) := by
    intro first hf second hs equal
    change first - origin = second - origin at equal
    have := inside first hf; have := inside second hs; omega
  have equal_card : moved.card = ruler.card := Finset.card_image_of_injOn injective
  rw [← equal_card]; apply card_le_h
  · intro first hf second hs third ht fourth hh equal
    obtain ⟨left, hl, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨right, hr, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨top, hp, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨bottom, hb, rfl⟩ := Finset.mem_image.mp hh
    have := inside left hl; have := inside right hr; have := inside top hp; have := inside bottom hb
    rcases sidon left hl right hr top hp bottom hb (by omega) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨congrArg (· - origin) h₁, congrArg (· - origin) h₂⟩
    · exact Or.inr ⟨congrArg (· - origin) h₁, congrArg (· - origin) h₂⟩
  · intro mark member
    obtain ⟨original, ho, rfl⟩ := Finset.mem_image.mp member
    have := inside original ho; apply Finset.mem_Icc.mpr; omega

theorem edge_pair_budget {ruler left right : Finset ℕ} {window : ℕ}
    (sidon : IsSidon (ruler : Set ℕ)) (left_in : left ⊆ ruler) (right_in : right ⊆ ruler)
    (disjoint : Disjoint left right)
    (short_left : ∀ first ∈ left, ∀ second ∈ left, first < second → second - first < window)
    (short_right : ∀ first ∈ right, ∀ second ∈ right, first < second → second - first < window) :
    left.card.choose 2 + right.card.choose 2 ≤ window - 1 := by
  let pairs := fun part : Finset ℕ => (part ×ˢ part).filter (fun pair => pair.1 < pair.2)
  have data (part : Finset ℕ) (pair : ℕ × ℕ) : pair ∈ pairs part ↔
      pair.1 ∈ part ∧ pair.2 ∈ part ∧ pair.1 < pair.2 := by simp [pairs, and_assoc]
  have apart : Disjoint (pairs left) (pairs right) := Finset.disjoint_left.mpr fun pair hl hr =>
    Finset.disjoint_left.mp disjoint ((data _ _).mp hl).1 ((data _ _).mp hr).1
  have endpoints (pair : ℕ × ℕ) (member : pair ∈ pairs left ∪ pairs right) :
      pair.1 ∈ ruler ∧ pair.2 ∈ ruler ∧ pair.1 < pair.2 ∧ pair.2 - pair.1 < window := by
    rcases Finset.mem_union.mp member with hl | hr
    · obtain ⟨first, second, order⟩ := (data _ _).mp hl
      exact ⟨left_in first, left_in second, order, short_left _ first _ second order⟩
    · obtain ⟨first, second, order⟩ := (data _ _).mp hr
      exact ⟨right_in first, right_in second, order, short_right _ first _ second order⟩
  let distance := fun pair : ℕ × ℕ => pair.2 - pair.1
  have maps : Set.MapsTo distance (↑(pairs left ∪ pairs right)) (↑(Finset.Ico 1 window)) := by
    intro pair member
    obtain ⟨_, _, order, bound⟩ := endpoints pair member
    exact Finset.mem_Ico.mpr ⟨by dsimp [distance]; omega, bound⟩
  have injective : Set.InjOn distance (↑(pairs left ∪ pairs right)) := by
    intro first hf second hs equal
    obtain ⟨fl, fr, fo, _⟩ := endpoints first hf
    obtain ⟨sl, sr, so, _⟩ := endpoints second hs
    obtain ⟨hr, hl⟩ := Finset.IsSidon.eq_of_tsub sidon fr fl sr sl fo so equal
    exact Prod.ext hl hr
  have count := Finset.card_le_card_of_injOn distance maps injective
  simpa only [Finset.card_union_of_disjoint apart, pairs, Finset.card_product_filter_lt,
    Nat.card_Ico] using count

theorem capacity_edge_bound (kept trim : ℕ) (within : trim ≤ kept) :
    2 * (Erdos30.h (kept + trim) - Erdos30.h kept).choose 2 ≤ trim - 1 := by
  obtain ⟨ruler, enclosed, sidon, attained⟩ := extremal_ruler (kept + trim)
  let left := ruler.filter (fun mark => mark ≤ trim)
  let right := ruler.filter (fun mark => kept < mark)
  have left_in : left ⊆ ruler := Finset.filter_subset _ _
  have right_in : right ⊆ ruler := Finset.filter_subset _ _
  have portion (test : ℕ → Prop) [DecidablePred test] : IsSidon (ruler.filter test : Set ℕ) := by
    intro first hf second hs third ht fourth hh
    exact sidon first (Finset.mem_filter.mp hf).1 second (Finset.mem_filter.mp hs).1
      third (Finset.mem_filter.mp ht).1 fourth (Finset.mem_filter.mp hh).1
  have clipped (origin : ℕ) (test : ℕ → Prop) [DecidablePred test]
      (inside : ∀ mark ∈ ruler, ¬ test mark → origin < mark ∧ mark ≤ origin + kept) :
      Erdos30.h (kept + trim) - Erdos30.h kept ≤ (ruler.filter test).card := by
    have other := translated_capacity (ruler.filter (fun mark => ¬test mark)) origin kept (portion _) (by
      intro mark hm; exact inside mark (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2)
    have partition := Finset.card_filter_add_card_filter_not (s := ruler) (p := test)
    omega
  have lost_left : Erdos30.h (kept + trim) - Erdos30.h kept ≤ left.card := clipped trim _ (by
    intro mark member outside; have := Finset.mem_Icc.mp (enclosed member); omega)
  have lost_right : Erdos30.h (kept + trim) - Erdos30.h kept ≤ right.card := clipped 0 _ (by
    intro mark member outside; have := Finset.mem_Icc.mp (enclosed member); omega)
  have apart : Disjoint left right := Finset.disjoint_left.mpr fun mark hl hr => by
    have := (Finset.mem_filter.mp hl).2; have := (Finset.mem_filter.mp hr).2; omega
  have count : left.card.choose 2 + right.card.choose 2 ≤ trim - 1 := edge_pair_budget sidon left_in right_in apart
    (by intro first hf second hs order; have := Finset.mem_Icc.mp (enclosed (left_in hf));
        have := (Finset.mem_filter.mp hs).2; omega)
    (by intro first hf second hs order; have := Finset.mem_Icc.mp (enclosed (right_in hs));
        have := (Finset.mem_filter.mp hf).2; omega)
  rw [two_mul]
  exact (Nat.add_le_add (Nat.choose_le_choose 2 lost_left) (Nat.choose_le_choose 2 lost_right)).trans count

theorem width_step_floor (marks step : ℕ) :
    let width := fun amount : ℕ => sInf {size : ℕ | amount ≤ Erdos30.h size}
    0 < width marks → 2 * (step + 1).choose 2 ≤ width (marks + step) - width marks ∨
      2 * (width marks - 1) < width (marks + step) := by
  intro width positive
  by_cases doubled : 2 * (width marks - 1) < width (marks + step)
  · exact Or.inr doubled
  apply Or.inl
  let kept := width marks - 1
  let trim := width (marks + step) - kept
  have contains : marks + step ≤ Erdos30.h (width (marks + step)) := (width_le_iff _ _).mp le_rfl
  have monotone : width marks ≤ width (marks + step) := (width_le_iff _ _).mpr (by omega)
  have small : Erdos30.h kept < marks := lt_of_not_ge fun holds => by
    have bound : width marks ≤ kept := (width_le_iff _ _).mpr holds
    dsimp [kept] at bound; omega
  have add : kept + trim = width (marks + step) := by dsimp [trim, kept]; omega
  have count := capacity_edge_bound kept trim (by dsimp [trim, kept]; omega)
  rw [add] at count
  have loss : step + 1 ≤ Erdos30.h (width (marks + step)) - Erdos30.h kept := by omega
  have bound := (Nat.mul_le_mul_left 2 (Nat.choose_le_choose 2 loss)).trans count
  have equal : trim - 1 = width (marks + step) - width marks := by dsimp [trim, kept]; omega
  simpa only [equal] using bound

theorem prime_power_clipping (scale power : ℕ) (primePower : IsPrimePow power) (above : scale ≤ power)
    (overlap : power ^ 2 - scale ^ 2 ≤ scale ^ 2) :
    2 * (power - Erdos30.h (scale ^ 2)).choose 2 ≤ power ^ 2 - scale ^ 2 - 1 := by
  have large : power ≤ Erdos30.h (power ^ 2) := (bose_sidon primePower).trans (h_mono (Nat.sub_le _ _))
  have ordered : scale ^ 2 ≤ power ^ 2 := Nat.pow_le_pow_left above _
  have edges := capacity_edge_bound (scale ^ 2) (power ^ 2 - scale ^ 2) overlap
  rw [Nat.add_sub_of_le ordered] at edges
  exact (Nat.mul_le_mul_left 2 (Nat.choose_le_choose 2 (Nat.sub_le_sub_right large _))).trans edges

theorem dyadic_density (scale : ℕ) (start : 2 ≤ scale) :
    scale ^ 2 ≤ 3 * (Erdos30.h (scale ^ 2) + 1) ^ 2 := by
  let power := 2 ^ Nat.log 2 scale
  have primePower : IsPrimePow power := (isPrimePow_nat_iff _).mpr
    ⟨2, Nat.log 2 scale, Nat.prime_two, Nat.log_pos (by decide) start, rfl⟩
  have nextPower : IsPrimePow (2 * power) := (isPrimePow_nat_iff _).mpr
    ⟨2, Nat.log 2 scale + 1, Nat.prime_two, Nat.succ_pos _, by simp [power, pow_succ, Nat.mul_comm]⟩
  have below : power ≤ scale := Nat.pow_le_of_le_log (by omega) le_rfl
  have strictAbove : scale < 2 * power := by
    simpa [power, pow_succ, Nat.mul_comm] using (Nat.lt_pow_succ_log_self (b := 2) (by decide) scale)
  have above := strictAbove.le
  let marks := Erdos30.h (scale ^ 2)
  have fits : power ≤ marks := (bose_sidon primePower).trans (h_mono
    ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left below 2)))
  change scale ^ 2 ≤ 3 * (marks + 1) ^ 2
  have ordered := Nat.pow_le_pow_left above 2
  have filled := Nat.pow_le_pow_left (show power ≤ marks + 1 by omega) 2
  let trim := (2 * power) ^ 2 - scale ^ 2
  have add : scale ^ 2 + trim = (2 * power) ^ 2 := Nat.add_sub_of_le ordered
  by_cases overlap : trim ≤ scale ^ 2
  · by_cases small : 2 * power ≤ marks + 1
    · have bound := Nat.pow_le_pow_left (above.trans small) 2; omega
    let lost := 2 * power - marks
    have count : 2 * lost.choose 2 ≤ trim - 1 := prime_power_clipping scale (2 * power) nextPower above overlap
    rw [Nat.choose_two_right, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self lost)] at count
    have price : (lost - 1) ^ 2 ≤ trim := by
      have bound := (Nat.mul_le_mul_right (lost - 1) (Nat.sub_le lost 1)).trans count
      rw [sq]; omega
    have decomp : lost - 1 + (marks + 1) = 2 * power := by dsimp [lost]; omega
    have cross := Nat.mul_le_mul_right (marks + 1) (by dsimp [lost]; omega : lost - 1 ≤ marks + 1)
    have expand : (lost - 1 + (marks + 1)) ^ 2 = (2 * power) ^ 2 :=
      congrArg (fun value : ℕ => value ^ 2) decomp
    nlinarith only [add, price, cross, expand]
  · have narrow : scale ^ 2 < trim := by omega
    nlinarith only [add, narrow, filled]

theorem all_scales_linear (scale : ℕ) (large : 392 ≤ scale) :
    (Erdos30.h ((2 * scale) ^ 2) : ℝ) ≤ 2 * Erdos30.h (scale ^ 2) + scale := by
  let marks : ℝ := Erdos30.h (scale ^ 2)
  have density : (scale : ℝ) ^ 2 ≤ 3 * (marks + 1) ^ 2 := by
    dsimp [marks]; exact_mod_cast dyadic_density scale (by omega)
  have nonneg : 0 ≤ marks := Nat.cast_nonneg _
  have lower : 4 * (scale : ℝ) ≤ 7 * (marks + 1) := by
    by_contra! contrary
    have squared := mul_self_lt_mul_self (by linarith : 0 ≤ 7 * (marks + 1)) contrary
    nlinarith only [squared, density, sq_nonneg (marks + 1)]
  have size : (392 : ℝ) ≤ scale := by exact_mod_cast large
  have root : Real.sqrt (2 * (scale : ℝ)) ≤ scale / 14 := Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [mul_nonneg (show 0 ≤ (scale : ℝ) - 392 by linarith) (Nat.cast_nonneg scale : (0 : ℝ) ≤ scale)]⟩
  have upper := square_upper (2 * scale)
  push_cast at upper
  change (Erdos30.h ((2 * scale) ^ 2) : ℝ) ≤ 2 * marks + scale
  linarith

theorem exponents_at_least_one (exponent : ℝ) (at_least_one : 1 ≤ exponent) (scale : ℕ) (large : 392 ≤ scale) :
    (Erdos30.h ((2 * scale) ^ 2) : ℝ) ≤ 2 * Erdos30.h (scale ^ 2) + (scale : ℝ) ^ exponent := by
  apply (all_scales_linear scale large).trans
  apply add_le_add le_rfl
  simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ scale by omega) : (1 : ℝ) ≤ scale) at_least_one

theorem transfer_at_rank (width : ℕ → ℕ)
    (inverse : ∀ marks size, width marks ≤ size ↔ marks ≤ Erdos30.h size)
    (scale marks extra : ℕ) (above : Erdos30.h (scale ^ 2) < marks)
    (separation : 4 * width marks ≤ width (2 * marks + extra)) :
    Erdos30.h ((2 * scale) ^ 2) < 2 * marks + extra := by
  have lower : scale ^ 2 < width marks := lt_of_not_ge fun small =>
    (not_le_of_gt above) ((inverse _ _).mp small)
  apply lt_of_not_ge
  intro large
  have upper := (inverse _ _).mpr large
  rw [mul_pow] at upper
  norm_num at upper
  omega

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R3.H2 := by
  intro doubling spacing delta positive
  let exponent := min (delta / 2) (1 / 2)
  have pos : 0 < exponent := lt_min (by positivity) (by norm_num)
  have half : exponent ≤ 1 / 2 := min_le_right _ _
  have gap : 0 < delta - exponent := by linarith [min_le_left (delta / 2) (1 / 2)]
  let width := fun marks : ℕ => sInf {size : ℕ | marks ≤ Erdos30.h size}
  obtain ⟨first, bound⟩ := doubling exponent pos half
  obtain ⟨second, increment⟩ := spacing exponent pos half
  have grows : Tendsto (fun scale : ℕ => (scale : ℝ) ^ (delta - exponent)) atTop atTop :=
    (tendsto_rpow_atTop gap).comp tendsto_natCast_atTop_atTop
  obtain ⟨third, absorb⟩ := eventually_atTop.mp (grows.eventually_ge_atTop (3 + (8 : ℝ) ^ exponent))
  refine ⟨max 1 (max third (width (max first second))), fun scale large => ?_⟩
  have one : 1 ≤ scale := by omega
  have threshold : width (max first second) ≤ scale ^ 2 :=
    (by omega : width (max first second) ≤ scale).trans (by simpa [sq] using Nat.le_mul_self scale)
  have fits := (width_le_iff _ _).mp threshold
  let marks := Erdos30.h (scale ^ 2) + 1
  have first_le : first ≤ marks := by dsimp [marks]; omega
  have second_le : second ≤ 2 * marks := by dsimp [marks]; omega
  have comparison := bound marks first_le
  have advance := increment (2 * marks) second_le
  let extra := ⌈((2 * marks : ℕ) : ℝ) ^ exponent⌉₊
  have power_le : (marks : ℝ) ^ (1 + exponent) ≤ ((2 * marks : ℕ) : ℝ) ^ (1 + exponent) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show marks ≤ 2 * marks by omega)) (by linarith)
  have sep : 4 * width marks ≤ width (2 * marks + extra) := by
    change 4 * (width marks : ℝ) ≤ (width (2 * marks) : ℝ) + (marks : ℝ) ^ (1 + exponent) at comparison
    change (width (2 * marks) : ℝ) + ((2 * marks : ℕ) : ℝ) ^ (1 + exponent) ≤ (width (2 * marks + extra) : ℝ) at advance
    exact_mod_cast (show 4 * (width marks : ℝ) ≤ (width (2 * marks + extra) : ℝ) by linarith)
  have short := transfer_at_rank width width_le_iff scale marks extra (Nat.lt_succ_self _) sep
  have shortR : (Erdos30.h ((2 * scale) ^ 2) : ℝ) < 2 * (marks : ℝ) + extra := by exact_mod_cast short
  have scaleOne : (1 : ℝ) ≤ scale := by exact_mod_cast one
  have root_le : Real.sqrt (scale : ℝ) ≤ scale := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg scale), Real.sqrt_nonneg (scale : ℝ),
      mul_nonneg (show 0 ≤ (scale : ℝ) - 1 by linarith) (Nat.cast_nonneg scale)]
  have marks_eq : (marks : ℝ) = Erdos30.h (scale ^ 2) + 1 := by simp [marks]
  have small : ((2 * marks : ℕ) : ℝ) ≤ 8 * scale := by push_cast; linarith [square_upper scale]
  have power := Real.rpow_le_rpow (by positivity : 0 ≤ ((2 * marks : ℕ) : ℝ)) small pos.le
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (Nat.cast_nonneg scale)] at power
  have ceil_bound : (extra : ℝ) < ((2 * marks : ℕ) : ℝ) ^ exponent + 1 :=
    Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity) _)
  have coef := mul_le_mul_of_nonneg_left (absorb scale (by omega)) (Real.rpow_nonneg (Nat.cast_nonneg scale) exponent)
  change (scale : ℝ) ^ exponent * (3 + (8 : ℝ) ^ exponent) ≤
    (scale : ℝ) ^ exponent * (scale : ℝ) ^ (delta - exponent) at coef
  rw [← Real.rpow_add (by linarith : (0 : ℝ) < scale), add_sub_cancel] at coef
  have baseline := Real.one_le_rpow scaleOne pos.le
  nlinarith

end OMA.R_Erdos30_erdos_30_R3_H2_R2
