import OMAStatements.S_oeis_a272860

namespace OMA.R_oeis_a272860_R1

open OMA.S_oeis_a272860
open scoped Nat.Prime

private theorem counting_envelope {value width : ℕ} (positive : 0 < value)
    (small : value < 2 ^ width) : value ≤ width * (π value + 1) := by
  have hlcm : Nat.lcmUpto value ≤ (2 ^ width) ^ (π value) := by
    rw [Nat.lcmUpto_eq_prod_pow_log, ← Nat.primesLE_card_eq_primeCounting, ← Finset.prod_const]
    exact Finset.prod_le_prod' fun prime _ => (Nat.pow_log_le_self prime positive.ne').trans small.le
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1
  calc 2 ^ value ≤ (value + 1) * Nat.lcmUpto value := Chebyshev.two_pow_le_mul_lcmUpto value
    _ ≤ 2 ^ width * (2 ^ width) ^ (π value) := Nat.mul_le_mul (by omega) hlcm
    _ = 2 ^ (width * (π value + 1)) := by rw [pow_mul, pow_succ']

private theorem counting_width {lower upper : ℕ} (ordered : lower ≤ upper) :
    π upper + lower ≤ π lower + upper := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le ordered
  change Nat.count Nat.Prime (lower + extra + 1) + lower ≤ Nat.count Nat.Prime (lower + 1) + _
  rw [show lower + extra + 1 = lower + 1 + extra by omega, Nat.count_add]
  have remaining := Nat.count_le (fun index => Nat.Prime (lower + 1 + index)) (n := extra)
  omega

private theorem rank_strict {lower upper : ℕ} (ordered : lower < upper) (prime : upper.Prime) :
    π lower < π upper := by
  exact (Nat.count_monotone Nat.Prime (show lower + 1 ≤ upper by omega)).trans_lt
    (Nat.count_lt_count_succ_iff.2 prime)

private theorem rank_positive {prime : ℕ} (hp : prime.Prime) : 0 < π prime := by
  by_contra! zero
  have := Nat.primeCounting_eq_zero_iff.mp (show π prime = 0 by omega)
  have := hp.two_le
  omega

private theorem collision_size {total first second left right : ℕ}
    (one : D total first second) (two : D total left right) (different : first < left) :
    total < (π left) ^ 2 * left := by
  obtain ⟨_, _, _, sum1, prod1⟩ := one
  obtain ⟨prime, _, _, sum2, prod2⟩ := two
  have strict := rank_strict different prime
  have ranked := Nat.mul_le_mul_right (π right) (show π first + 1 ≤ π left by omega)
  have distance := Nat.mul_le_mul_left (π first) (counting_width (show right ≤ second by omega))
  have balance := congrArg (fun value : ℕ => π first * value) (sum1.trans sum2.symm)
  change π first * (first + second) = π first * (left + right) at balance
  have budget : π right ≤ π first * left := by nlinarith only [ranked, distance, balance, prod1, prod2, Nat.zero_le (π first * first)]
  have smaller := budget.trans_lt ((Nat.mul_lt_mul_right prime.pos).2 strict)
  have scaled := (Nat.mul_lt_mul_left (rank_positive prime)).2 smaller
  nlinarith only [scaled, prod2]

private theorem dyadic_growth (level : ℕ) (large : 26 ≤ level) :
    80 * (level + 1) ^ 4 ≤ 2 ^ level := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le large
  induction extra with
  | zero => decide
  | succ extra previous =>
    have step : 80 * (26 + extra + 1 + 1) ^ 4 ≤ 2 * (80 * (26 + extra + 1) ^ 4) := by
      ring_nf
      omega
    calc 80 * (26 + (extra + 1) + 1) ^ 4 = 80 * (26 + extra + 1 + 1) ^ 4 := by ring
      _ ≤ 2 * (80 * (26 + extra + 1) ^ 4) := step
      _ ≤ 2 * 2 ^ (26 + extra) := Nat.mul_le_mul_left _ (previous (by omega))
      _ = 2 ^ (26 + (extra + 1)) := by rw [← Nat.add_assoc, pow_succ, mul_comm]

private theorem coarse_bound {total left right : ℕ} (pair : D total left right)
    (short : total < (π left) ^ 2 * left) : total < 2 ^ 26 := by
  obtain ⟨lp, rp, ordered, sum, prod⟩ := pair
  by_contra! large
  let level := Nat.log 2 total
  let width := level + 1
  have pos : total ≠ 0 := by omega
  have levelLarge : 26 ≤ level := (Nat.le_log_iff_pow_le (by decide : 1 < 2) pos).2 large
  have upper : total < 2 ^ width := Nat.lt_pow_succ_log_self (by decide) total
  have lower : 2 ^ level ≤ total := Nat.pow_log_le_self 2 pos
  have er := counting_envelope rp.pos (show right < 2 ^ width by omega)
  have el := counting_envelope lp.pos (show left < 2 ^ width by omega)
  have rankpos := rank_positive rp
  have factor := Nat.mul_le_mul_left width (show 1 ≤ π right by omega)
  have ranks : π left ≤ 4 * width := by
    by_contra! largeRank
    have tooLarge := (Nat.mul_lt_mul_right rankpos).2 largeRank
    nlinarith only [tooLarge, factor, er, ordered, sum, prod]
  have each : left ≤ 5 * width ^ 2 := by
    have bigger := Nat.mul_le_mul_left width (show π left + 1 ≤ 4 * width + 1 by omega)
    have atLeast : 1 ≤ width := Nat.succ_pos _
    have square := Nat.mul_le_mul_left width atLeast
    nlinarith only [el, bigger, square]
  have limit : (π left) ^ 2 * left ≤ (4 * width) ^ 2 * (5 * width ^ 2) := by gcongr
  have growth := dyadic_growth level levelLarge
  change 80 * width ^ 4 ≤ 2 ^ level at growth
  nlinarith only [short, limit, growth, lower]

private theorem rank_cut {value rank cutoff : ℕ} (small : π value ≤ rank)
    (table : rank < π cutoff) : value < cutoff := by
  by_contra! ordered
  have := Nat.monotone_primeCounting ordered
  omega

private theorem sharpen {total left right width : ℕ} (pair : D total left right)
    (upper : right < 2 ^ width) (room : left + width < π right) : π left ≤ width := by
  have estimate := counting_envelope pair.2.1.pos upper
  by_contra! large
  have scaled := Nat.mul_le_mul_right (π right) (show width + 1 ≤ π left by omega)
  obtain ⟨_, _, _, sum, prod⟩ := pair
  nlinarith only [scaled, estimate, room, sum, prod]

set_option maxRecDepth 4096 in
private theorem collision_small {total left right : ℕ} (pair : D total left right)
    (short : total < (π left) ^ 2 * left) : total < 16384 := by
  have coarse := coarse_bound pair short
  have ⟨_, rp, ordered, sum, prod⟩ := pair
  by_contra! lower
  have qr : right < 2 ^ 26 := by omega
  have estimate := counting_envelope rp.pos qr
  have many : 300 ≤ π right := by nlinarith only [lower, ordered, sum, estimate]
  have first : π left ≤ 52 := by
    by_contra! excessive
    have extend := Nat.mul_le_mul_right (π right) (show 53 ≤ π left by omega)
    nlinarith only [extend, sum, prod, ordered, estimate, many]
  have small241 := rank_cut first (show 52 < π 241 by decide)
  have second := sharpen pair qr (by omega)
  have small103 := rank_cut second (show 26 < π 103 by decide)
  have cap17 : total < 2 ^ 17 := by
    have bound : (π left) ^ 2 * left ≤ 26 ^ 2 * 103 := by gcongr
    omega
  have third := sharpen pair (show right < 2 ^ 17 by omega) (by omega)
  have small61 := rank_cut third (show 17 < π 61 by decide)
  have cap15 : total < 2 ^ 15 := by
    have bound : (π left) ^ 2 * left ≤ 17 ^ 2 * 61 := by gcongr
    omega
  have fourth := sharpen pair (show right < 2 ^ 15 by omega) (by omega)
  have small53 := rank_cut fourth (show 15 < π 53 by decide)
  have bound : (π left) ^ 2 * left ≤ 15 ^ 2 * 53 := by gcongr
  omega

theorem unique_large {total first second left right : ℕ} (large : 16384 ≤ total)
    (one : D total first second) (two : D total left right) : first = left ∧ second = right := by
  have eqFirst : first = left := by
    rcases lt_trichotomy first left with lt | eq | gt
    · exact False.elim ((collision_small two (collision_size one two lt)).not_ge large)
    · exact eq
    · exact False.elim ((collision_small one (collision_size two one gt)).not_ge large)
  have sum1 := one.2.2.2.1
  have sum2 := two.2.2.2.1
  exact ⟨eqFirst, by omega⟩

private theorem prime_cap {value rank cutoff : ℕ} (prime : value.Prime) (upper : π value ≤ rank)
    (enough : rank ≤ π cutoff) : value ≤ cutoff := by
  by_contra! contrary
  have := rank_strict contrary prime
  omega

private theorem coarse_rank {total left right width : ℕ} (pair : D total left right)
    (fit : right < 2 ^ width) (many : 2 * width < π right) : π left ≤ 2 * width := by
  obtain ⟨_, rp, order, sum, prod⟩ := pair
  have limit := counting_envelope rp.pos fit
  by_contra! extra
  have scaled := Nat.mul_le_mul_right (π right) (show 2 * width + 1 ≤ π left by omega)
  nlinarith only [limit, scaled, order, sum, prod, many]

private theorem refined_rank {total left right width cap : ℕ} (pair : D total left right)
    (fit : right < 2 ^ width) (room : left + width + width * π right < (cap + 1) * π right) : π left ≤ cap := by
  obtain ⟨_, rp, _, sum, prod⟩ := pair
  have limit := counting_envelope rp.pos fit
  by_contra! extra
  have scaled := Nat.mul_le_mul_right (π right) (show cap + 1 ≤ π left by omega)
  nlinarith only [limit, scaled, room, sum, prod]

set_option maxRecDepth 4096 in
private theorem prime_slopes {first left : ℕ} (fp : first.Prime) (lp : left.Prime)
    (order : first < left) (cap : left ≤ 43) : π first * (left - first) ≤ 66 * (π left - π first) := by
  let entry := fun rank : ℕ => ([0,2,3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ)[rank]?.getD 0
  have values : ∀ point : Fin 44, point.val.Prime → entry (π point.val) = point.val := by decide +kernel
  have slopes : ∀ low high : Fin 15, low.val < high.val →
      low.val * (entry high.val - entry low.val) ≤ 66 * (high.val - low.val) := by decide +kernel
  have count : π 43 < 15 := by decide
  have high := (Nat.monotone_primeCounting cap).trans_lt count
  have strict := rank_strict order lp
  have check := slopes ⟨π first, strict.trans high⟩ ⟨π left, high⟩ strict
  change π first * (entry (π left) - entry (π first)) ≤ 66 * (π left - π first) at check
  have actualFirst : entry (π first) = first := values ⟨first, by omega⟩ fp
  have actualLeft : entry (π left) = left := values ⟨left, by omega⟩ lp
  rwa [actualFirst, actualLeft] at check

set_option maxRecDepth 4096 in
private theorem collision_short {total first second left right : ℕ} (one : D total first second)
    (two : D total left right) (order : first < left) : total < 384 := by
  have small := collision_small two (collision_size one two order)
  have ⟨lp, rp, sorted, sum, prod⟩ := two
  have ⟨fp, _, _, sumFirst, prodFirst⟩ := one
  by_contra! lower
  have counted : 67 ≤ π 331 := by decide
  have bounds : left ≤ 43 ∧ 67 ≤ π right := by
    by_cases upper : 1024 ≤ total
    · have fit : right < 2 ^ 14 := by omega
      have many := counted.trans (Nat.monotone_primeCounting (show 331 ≤ right by omega))
      have hi := coarse_rank two fit (by omega)
      have cap := prime_cap lp hi (show 2 * 14 ≤ π 107 by decide)
      have mid : π left ≤ 15 := refined_rank two fit (by omega)
      have next := prime_cap lp mid (show 15 ≤ π 47 by decide)
      have low : π left ≤ 14 := refined_rank two fit (by omega)
      exact ⟨prime_cap lp low (by decide), many⟩
    · have fit : right < 2 ^ 10 := by omega
      have enough : 43 ≤ π 191 := by decide
      have many := enough.trans (Nat.monotone_primeCounting (show 191 ≤ right by omega))
      have hi := coarse_rank two fit (by omega)
      have cap := prime_cap lp hi (show 2 * 10 ≤ π 71 by decide)
      have mid : π left ≤ 11 := refined_rank two fit (by omega)
      have next := prime_cap lp mid (show 11 ≤ π 31 by decide)
      exact ⟨by omega, counted.trans (Nat.monotone_primeCounting (show 331 ≤ right by omega))⟩
  have slope := prime_slopes fp lp order bounds.1
  have width := counting_width (show right ≤ second by omega)
  have dist : π second - π right ≤ left - first := by omega
  have align : (π left - π first) * π right = π first * (π second - π right) := by
    rw [Nat.sub_mul, Nat.mul_sub, prodFirst, prod]
  have limit : (π left - π first) * π right ≤ (π left - π first) * 66 := by
    calc (π left - π first) * π right = π first * (π second - π right) := align
      _ ≤ π first * (left - first) := Nat.mul_le_mul_left _ dist
      _ ≤ 66 * (π left - π first) := slope
      _ = _ := Nat.mul_comm _ _
  have positive := Nat.sub_pos_of_lt (rank_strict order lp)
  have last := Nat.le_of_mul_le_mul_left limit positive
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem tiny_unique {total first second left right : ℕ} (small : total < 384)
    (one : D total first second) (two : D total left right) : first = left := by
  let predict := fun total : ℕ => if total ≤ 24 then 5 else 7
  let entry := fun rank : ℕ => ([0,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67] : List ℕ)[rank]?.getD 0
  have lookup : ∀ value : Fin 71, value.val.Prime → entry (π value.val) = value.val := by decide +kernel
  let accept := fun large rank index : ℕ =>
    let sum := index * rank
    decide (384 ≤ sum ∨ large < entry index ∨ entry index + large ≠ sum ∨ entry index = predict sum)
  let audit := fun fuel start before : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun _ _ => true) (fun _ rest cursor count => if cursor.Prime then
      ((List.range 20).all (accept cursor (count + 1))) &&
        rest (cursor + 1) (count + 1) else rest (cursor + 1) count) fuel start before
  have step (fuel start before : ℕ) : audit (fuel + 1) start before =
      if start.Prime then ((List.range 20).all (accept start (before + 1))) &&
        audit fuel (start + 1) (before + 1) else audit fuel (start + 1) before := rfl
  have block0 : audit 96 0 0 = true := by decide +kernel
  have block1 : audit 96 96 24 = true := by decide +kernel
  have block2 : audit 96 192 43 = true := by decide +kernel
  have block3 : audit 96 288 61 = true := by decide +kernel
  have analyse (lower higher : ℕ) (pair : D total lower higher) : lower = predict total := by
    obtain ⟨lp, hp, order, sumEq, prodEq⟩ := pair
    have rankBound : π lower < 20 := by
      by_contra! large
      have scaled := Nat.mul_le_mul large (large.trans (Nat.monotone_primeCounting order))
      omega
    have lowBound : lower < 71 := by
      by_contra! large
      have count : 20 ≤ π 71 := by decide
      exact (rankBound.not_ge (count.trans (Nat.monotone_primeCounting large)))
    have value := lookup ⟨lower, lowBound⟩ lp
    change entry (π lower) = lower at value
    have run (fuel start before : ℕ) (check : audit fuel start before = true)
        (base : before = Nat.primeCounting' start) (lo : start ≤ higher)
        (hi : higher < start + fuel) : lower = predict total := by
      induction fuel generalizing start before with
      | zero => omega
      | succ fuel previous =>
        rw [step] at check
        have advance : Nat.primeCounting' (start + 1) = Nat.primeCounting' start + if start.Prime then 1 else 0 :=
          Nat.count_succ Nat.Prime start
        by_cases prime : start.Prime
        · rw [if_pos prime, Bool.and_eq_true] at check
          rw [if_pos prime, ← base] at advance
          by_cases same : higher = start
          · subst higher
            have jrank : π start = before + 1 := advance
            have product : π lower * (before + 1) = total := jrank ▸ prodEq
            have flag := List.all_eq_true.mp check.1 (π lower) (List.mem_range.mpr rankBound)
            have certified : 384 ≤ π lower * (before + 1) ∨ start < entry (π lower) ∨
                entry (π lower) + start ≠ π lower * (before + 1) ∨
                entry (π lower) = predict (π lower * (before + 1)) := of_decide_eq_true flag
            rw [product, value] at certified
            exact certified.resolve_left small.not_ge |>.resolve_left order.not_gt |>.resolve_left (not_not_intro sumEq)
          · exact previous (start + 1) (before + 1) check.2 advance.symm (by omega) (by omega)
        · rw [if_neg prime] at check advance
          have distinct : start ≠ higher := fun equal => prime (equal ▸ hp)
          exact previous (start + 1) before check (by omega) (by omega) (by omega)
    by_cases low : higher < 96
    · exact run 96 0 0 block0 rfl (Nat.zero_le _) (by omega)
    by_cases mid : higher < 192
    · exact run 96 96 24 block1 (by decide) (by omega) (by omega)
    by_cases high : higher < 288
    · exact run 96 192 43 block2 (by decide) (by omega) (by omega)
    exact run 96 288 61 block3 (by decide) (by omega) (by omega)
  exact (analyse first second one).trans (analyse left right two).symm

theorem unique_decomposition {total first second left right : ℕ}
    (one : D total first second) (two : D total left right) : first = left ∧ second = right := by
  have eqFirst : first = left := by
    rcases lt_trichotomy first left with lt | eq | gt
    · exact tiny_unique (collision_short one two lt) one two
    · exact eq
    · exact tiny_unique (collision_short two one gt) one two
  have sum1 := one.2.2.2.1
  have sum2 := two.2.2.2.1
  exact ⟨eqFirst, by omega⟩

def H1 : Prop := ∀ bound : ℕ, ∃ total left right : ℕ, bound < total ∧ D total left right

def H2 : Prop := ∀ total first second left right : ℕ, total < 16384 →
  D total first second → D total left right → first = left

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a272860.main := by
  intro abundant _
  constructor
  · intro finite
    obtain ⟨limit, bounded⟩ := finite.bddAbove
    obtain ⟨total, left, right, beyond, pair⟩ := abundant limit
    exact beyond.not_ge (bounded (show total ∈ {value : ℕ | ∃ p q : ℕ, D value p q} from ⟨left, right, pair⟩))
  · intro total first second left right one two
    exact unique_decomposition one two

end OMA.R_oeis_a272860_R1
