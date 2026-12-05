import OMAStatements.S_oeis_a380317

-- uses note #474437

namespace OMA.R_oeis_a380317_R2

open OMA.S_oeis_a380317

theorem start_succ (seq : ℕ → ℕ) (run : ℕ) :
    runStart seq (run + 1) = runStart seq run + seq run := by
  simp [runStart, Finset.sum_range_succ]

theorem start_strict {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) : StrictMono (runStart seq) :=
  strictMono_nat_of_lt_succ fun run => by rw [start_succ]; have := valid.1 run; omega

theorem advance {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) (run count : ℕ) :
    runStart seq run + count ≤ runStart seq (run + count) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [show run + (count + 1) = (run + count) + 1 by omega, start_succ]
    have := valid.1 (run + count)
    omega

theorem index_le_start {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) (run : ℕ) :
    run ≤ runStart seq run := by simpa [runStart] using advance valid 0 run

theorem run_value {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) (run offset : ℕ)
    (inside : offset ≤ seq run) :
    (seq (runStart seq run + offset) : ℤ) = seq (runStart seq run) + (offset : ℤ) * firstDifference seq (runStart seq run) := by
  induction offset with
  | zero => simp
  | succ offset ih =>
    have step := (valid.2 run).1 offset (by omega)
    change (seq (runStart seq run + offset + 1) : ℤ) - seq (runStart seq run + offset) = _ at step
    have before := ih (by omega)
    push_cast
    rw [show runStart seq run + (offset + 1) = runStart seq run + offset + 1 by omega]
    linarith

theorem maximal_run_flat {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) {bound run : ℕ}
    (bounded : ∀ index, seq index ≤ bound) (maximal : seq run = bound) :
    firstDifference seq (runStart seq run) = 0 := by
  have span := run_value valid run bound (by omega)
  have beginLow : (1 : ℤ) ≤ seq (runStart seq run) := by exact_mod_cast valid.1 _
  have beginHigh : (seq (runStart seq run) : ℤ) ≤ bound := by exact_mod_cast bounded _
  have endLow : (1 : ℤ) ≤ seq (runStart seq run + bound) := by exact_mod_cast valid.1 _
  have endHigh : (seq (runStart seq run + bound) : ℤ) ≤ bound := by exact_mod_cast bounded _
  by_contra nonzero
  rcases lt_or_gt_of_ne nonzero with negative | positive
  · have product := mul_le_mul_of_nonneg_left (show firstDifference seq (runStart seq run) ≤ -1 by omega)
      (show 0 ≤ (bound : ℤ) by positivity)
    omega
  · have product := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ firstDifference seq (runStart seq run) by omega)
      (show 0 ≤ (bound : ℤ) by positivity)
    omega

theorem no_consecutive_maxima {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) {bound run : ℕ}
    (bounded : ∀ index, seq index ≤ bound) (maximal : seq run = bound) : seq (run+1) ≠ bound := by
  intro next
  exact (valid.2 run).2 ((maximal_run_flat valid bounded next).trans (maximal_run_flat valid bounded maximal).symm)

theorem covers {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) (index : ℕ) :
    ∃ run, runStart seq run ≤ index ∧ index < runStart seq (run+1) := by
  have existsAfter : ∃ run, index < runStart seq run :=
    ⟨index+1, (Nat.lt_succ_self index).trans_le (index_le_start valid _)⟩
  have after : index < runStart seq (Nat.find existsAfter) := Nat.find_spec existsAfter
  cases value : Nat.find existsAfter with
  | zero => rw [value] at after; simp [runStart] at after
  | succ run =>
    refine ⟨run, ?_, by simpa [value] using after⟩
    have notAfter := Nat.find_min existsAfter (show run < Nat.find existsAfter by omega)
    exact le_of_not_gt notAfter

theorem inside_difference {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) {run index : ℕ}
    (lower : runStart seq run ≤ index) (upper : index < runStart seq (run+1)) :
    firstDifference seq index = firstDifference seq (runStart seq run) := by
  rw [start_succ] at upper
  have equality := (valid.2 run).1 (index - runStart seq run) (by omega)
  simpa only [Nat.add_sub_of_le lower] using equality

theorem jump_at_start {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) {run : ℕ} (pos : 0 < run) :
    firstDifference seq (runStart seq run - 1) ≠ firstDifference seq (runStart seq run) := by
  cases run with
  | zero => omega
  | succ run =>
    have rise : runStart seq run < runStart seq (run+1) := start_strict valid (Nat.lt_succ_self run)
    have earlier := inside_difference (run := run) valid (by omega : runStart seq run ≤ runStart seq (run+1)-1)
      (by omega : runStart seq (run+1)-1 < runStart seq (run+1))
    exact fun equal => (valid.2 run).2 (equal.symm.trans earlier)

theorem start_at_jump {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) {index : ℕ}
    (jump : firstDifference seq (index-1) ≠ firstDifference seq index) :
    ∃ run, runStart seq run = index := by
  obtain ⟨run, lower, upper⟩ := covers valid index
  refine ⟨run, ?_⟩
  by_contra notEqual
  exact jump ((inside_difference valid (by omega : runStart seq run ≤ index-1) (by omega)).trans
    (inside_difference valid lower upper).symm)

theorem same_length {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) {first second : ℕ}
    (tail : ∀ offset, firstDifference seq (runStart seq first + offset) = firstDifference seq (runStart seq second + offset)) :
    seq first = seq second := by
  have noShort {left right : ℕ} (matched : ∀ offset, firstDifference seq (runStart seq left + offset) =
      firstDifference seq (runStart seq right + offset)) (short : seq left < seq right) : False := by
    have atZero : firstDifference seq (runStart seq left) = firstDifference seq (runStart seq right) := by simpa using matched 0
    apply (valid.2 left).2
    rw [start_succ]
    exact (matched (seq left)).trans (((valid.2 right).1 _ short).trans atZero.symm)
  exact le_antisymm (le_of_not_gt (noShort (fun offset => (tail offset).symm))) (le_of_not_gt (noShort tail))

theorem arbitrarily_many_long_runs {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) (threshold : ℕ) :
    ∃ run, threshold ≤ run ∧ 2 ≤ seq run := by
  by_contra! small
  have ones (index : ℕ) (late : threshold ≤ index) : seq index = 1 := by have := small index late; have := valid.1 index; omega
  have flat (index : ℕ) (late : threshold ≤ index) : firstDifference seq index = 0 := by
    simp [firstDifference, ones _ late, ones (index+1) (by omega)]
  exact (valid.2 threshold).2 ((flat _ ((by omega : threshold ≤ threshold+1).trans (index_le_start valid _))).trans
    (flat _ (index_le_start valid _)).symm)

theorem shorter_period {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) {period threshold : ℕ}
    (positive : 0 < period) (periodic : ∀ index, threshold ≤ index → seq (index+period) = seq index) :
    ∃ shorter, 0 < shorter ∧ shorter < period ∧ ∃ beginning, ∀ index, beginning ≤ index → seq (index+shorter) = seq index := by
  have diffPeriod (index : ℕ) (late : threshold ≤ index) : firstDifference seq (index+period) = firstDifference seq index := by
    unfold firstDifference
    rw [show index + period + 1 = (index + 1) + period by omega, periodic _ (by omega), periodic _ late]
  obtain ⟨first, late, long⟩ := arbitrarily_many_long_runs valid (threshold+1)
  have startLate := index_le_start valid first
  have jump := jump_at_start valid (by omega : 0 < first)
  have shifted : firstDifference seq (runStart seq first + period - 1) ≠ firstDifference seq (runStart seq first + period) := by
    rw [show runStart seq first + period - 1 = (runStart seq first - 1) + period by omega,
      diffPeriod _ (by omega), diffPeriod _ (by omega)]
    exact jump
  obtain ⟨second, begins⟩ := start_at_jump valid shifted
  have exceeds : first < second := by
    by_contra! reverse
    have := (start_strict valid).monotone reverse
    omega
  have saved := advance valid (first+1) (second-(first+1))
  rw [show first+1+(second-(first+1))=second by omega, start_succ] at saved
  have lengthEq {left right : ℕ} (lateLeft : threshold ≤ left)
      (starts : runStart seq right = runStart seq left + period) : seq left = seq right := by
    apply same_length valid
    intro offset
    have lower := index_le_start valid left
    rw [starts, show runStart seq left + period + offset = (runStart seq left + offset) + period by omega,
      diffPeriod _ (by omega)]
  have aligned (offset : ℕ) : runStart seq (second+offset) = runStart seq (first+offset) + period := by
    induction offset with
    | zero => simpa using begins
    | succ offset ih =>
      have equal := lengthEq (by omega : threshold ≤ first+offset) ih
      rw [show second+(offset+1)=(second+offset)+1 by omega, show first+(offset+1)=(first+offset)+1 by omega,
        start_succ, start_succ, ih, ← equal]
      omega
  refine ⟨second-first, by omega, by omega, first, ?_⟩
  intro index fromFirst
  have equal := lengthEq (by omega : threshold ≤ first+(index-first)) (aligned (index-first))
  simpa only [show first+(index-first)=index by omega, show second+(index-first)=index+(second-first) by omega] using equal.symm

theorem aperiodic {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) :
    ¬ ∃ period, 0 < period ∧ ∃ threshold, ∀ index, threshold ≤ index → seq (index+period) = seq index := by
  classical
  intro witness
  obtain ⟨positive, threshold, period⟩ := Nat.find_spec witness
  obtain ⟨shorter, above, below, tail⟩ := shorter_period valid positive period
  exact Nat.find_min witness below ⟨above, tail⟩


theorem optimal_exists : ∃ seq : ℕ → ℕ, HasOwnRunLengths seq ∧ seq 0 = 1 ∧
    (∀ run, firstDifference seq (runStart seq run) ≤ 1) ∧
    ∀ run candidate : ℕ,
      (0 < run → (candidate : ℤ) - seq (runStart seq run) ≠ firstDifference seq (runStart seq (run-1))) →
      1 ≤ (seq (runStart seq run) : ℤ) + (seq run : ℤ) * ((candidate : ℤ) - seq (runStart seq run)) →
      seq (runStart seq run + 1) ≤ candidate := by
  classical
  let legal (height width : ℕ) (previous : Option ℤ) (candidate : ℕ) : Prop :=
    previous ≠ some ((candidate : ℤ) - height) ∧ 1 ≤ (height : ℤ) + (width : ℤ) * ((candidate : ℤ) - height)
  have cheap (height width : ℕ) (previous : Option ℤ) (pos : 0 < height) :
      ∃ candidate ≤ height+1, legal height width previous candidate := by
    by_cases flat : previous = some 0
    · refine ⟨height+1, le_rfl, ?_⟩
      have step : ((height + 1 : ℕ) : ℤ) - height = 1 := by omega
      simp only [legal, flat, step, mul_one]
      exact ⟨by decide, by omega⟩
    · refine ⟨height, by omega, ?_⟩
      simp only [legal, sub_self, mul_zero, add_zero]
      exact ⟨flat, by exact_mod_cast pos⟩
  have available (height width : ℕ) (previous : Option ℤ) (pos : 0 < height) : ∃ candidate, legal height width previous candidate := by
    obtain ⟨candidate, _, ok⟩ := cheap height width previous pos
    exact ⟨candidate, ok⟩
  let best (height width : ℕ) (previous : Option ℤ) : ℕ :=
    if pos : 0 < height then Nat.find (available height width previous pos) else 0
  have bestGood {height width : ℕ} {previous : Option ℤ} (pos : 0 < height) :
      legal height width previous (best height width previous) := by
    simp only [best, dif_pos pos]
    exact Nat.find_spec _
  have bestMin {height width candidate : ℕ} {previous : Option ℤ} (pos : 0 < height)
      (good : legal height width previous candidate) : best height width previous ≤ candidate := by
    simp only [best, dif_pos pos]
    exact Nat.find_min' _ good
  have segment {height width offset : ℕ} {slope : ℤ} (pos : 0 < height)
      (endpoint : 1 ≤ (height : ℤ) + (width : ℤ)*slope) (inside : offset ≤ width) :
      1 ≤ (height : ℤ) + (offset : ℤ)*slope := by
    by_cases nonnegative : 0 ≤ slope
    · have product := mul_nonneg (Int.natCast_nonneg offset) nonnegative
      omega
    · have product := mul_le_mul_of_nonpos_right (show (offset : ℤ) ≤ width by exact_mod_cast inside) (by omega : slope ≤ 0)
      omega
  let update (run : ℕ) (state : ℕ × Option ℤ × (ℕ → ℕ)) : ℕ × Option ℤ × (ℕ → ℕ) :=
    let start := state.1
    let value := state.2.2
    let width := value run
    let height := value start
    let slope : ℤ := (best height width state.2.1 : ℤ) - height
    (start + width, some slope, fun index => if index ≤ start then value index else
      if index ≤ start+width then ((height : ℤ) + ((index-start : ℕ) : ℤ)*slope).toNat else 1)
  let states : ℕ → ℕ × Option ℤ × (ℕ → ℕ) := Nat.rec (motive := fun _ => ℕ × Option ℤ × (ℕ → ℕ)) (0, none, fun _ => 1) update
  let cut (run : ℕ) := (states run).1
  let prior (run : ℕ) := (states run).2.1
  let values (run : ℕ) := (states run).2.2
  let slope (run : ℕ) : ℤ := (best (values run (cut run)) (values run run) (prior run) : ℤ) - values run (cut run)
  have cutStep (run : ℕ) : cut (run+1) = cut run + values run run := rfl
  have priorStep (run : ℕ) : prior (run+1) = some (slope run) := rfl
  have updateValues (run index : ℕ) : values (run+1) index =
      if index ≤ cut run then values run index else if index ≤ cut run + values run run then
      ((values run (cut run) : ℤ) + ((index-cut run : ℕ) : ℤ) * slope run).toNat else 1 := rfl
  have positive (run index : ℕ) : 0 < values run index := by
    induction run generalizing index with
    | zero => exact Nat.zero_lt_one
    | succ run ih =>
      rw [updateValues]
      split_ifs with old inside
      · exact ih index
      · have startPos := ih (cut run)
        have lastPos := (bestGood (width := values run run) (previous := prior run) startPos).2
        have safe := segment (slope := slope run) startPos lastPos (by omega : index-cut run ≤ values run run)
        exact Int.lt_toNat.mpr (by omega)
      · decide
  have increasing : StrictMono cut := strictMono_nat_of_lt_succ fun run => by rw [cutStep]; have := positive run run; omega
  have late (run : ℕ) : run ≤ cut run := by
    induction run with
    | zero => omega
    | succ run ih => have rise : cut run < cut (run+1) := increasing (Nat.lt_succ_self run); omega
  have keep (run offset index : ℕ) (inside : index ≤ cut run) : values (run+offset) index = values run index := by
    induction offset with
    | zero => rfl
    | succ offset ih =>
      rw [show run+(offset+1)=(run+offset)+1 by omega, updateValues, if_pos (inside.trans (increasing.monotone (by omega : run ≤ run+offset)))]
      exact ih
  let seq (index : ℕ) := values index index
  have agrees (run index : ℕ) (inside : index ≤ cut run) : seq index = values run index := by
    by_cases after : run ≤ index
    · simpa only [show run+(index-run)=index by omega, seq] using keep run (index-run) index inside
    · simpa only [show index+(run-index)=run by omega, seq] using (keep index (run-index) index (late index)).symm
  have realCut (run : ℕ) : runStart seq run = cut run := by
    induction run with
    | zero => rfl
    | succ run ih => rw [start_succ, ih, cutStep]
  have cell (run offset : ℕ) (inside : offset ≤ values run run) :
      (seq (cut run + offset) : ℤ) = values run (cut run) + (offset : ℤ) * slope run := by
    by_cases none : offset=0
    · subst offset
      simp [agrees run (cut run) le_rfl]
    · have inNext : cut run + offset ≤ cut (run+1) := by rw [cutStep]; omega
      rw [agrees (run+1) _ inNext, updateValues, if_neg (by omega : ¬cut run+offset ≤ cut run),
        if_pos (by omega : cut run+offset ≤ cut run + values run run), Nat.add_sub_cancel_left]
      apply Int.toNat_of_nonneg
      exact le_trans (by decide : (0 : ℤ) ≤ 1) (segment (positive _ _) (bestGood (width := values run run) (previous := prior run) (positive run (cut run))).2 inside)
  have difference (run offset : ℕ) (inside : offset < values run run) :
      firstDifference seq (cut run + offset) = slope run := by
    unfold firstDifference
    rw [show cut run+offset+1=cut run+(offset+1) by omega, cell run (offset+1) (by omega), cell run offset inside.le]
    push_cast
    ring
  have firstSlope (run : ℕ) : firstDifference seq (cut run) = slope run := by simpa using difference run 0 (positive run run)
  have lastChoice (run : ℕ) : prior run ≠ some (slope run) := (bestGood (width := values run run) (previous := prior run) (positive run (cut run))).1
  have valid : HasOwnRunLengths seq := by
    refine ⟨fun index => positive index index, fun run => ⟨?_, ?_⟩⟩
    · intro offset inside
      rw [realCut, firstSlope, difference run offset inside]
    · rw [realCut (run+1), realCut run, firstSlope (run+1), firstSlope run]
      intro same
      exact lastChoice (run+1) (by rw [priorStep, same])
  refine ⟨seq, valid, rfl, ?_, ?_⟩
  · intro run
    rw [realCut, firstSlope]
    obtain ⟨candidate, nearby, good⟩ := cheap _ (values run run) (prior run) (positive run (cut run))
    have minimal := bestMin (positive run (cut run)) good
    dsimp only [slope]
    omega
  · intro run candidate distinct endpoint
    rw [realCut, agrees run (cut run) le_rfl] at endpoint
    have different : prior run ≠ some ((candidate : ℤ) - values run (cut run)) := by
      cases run with
      | zero => exact fun eq => nomatch eq
      | succ run =>
        have neq := distinct (by omega)
        rw [show run+1-1=run by omega, realCut, realCut, firstSlope, agrees (run+1) (cut (run+1)) le_rfl] at neq
        rw [priorStep]
        exact fun eq => neq (Option.some.inj eq).symm
    have minimal := bestMin (positive run (cut run)) (show legal (values run (cut run)) (values run run) (prior run) candidate from ⟨different, endpoint⟩)
    have next := cell run 1 (positive run run)
    dsimp only [slope] at next
    rw [realCut]
    omega


theorem lex_exists_with_rises : ∃ seq : ℕ → ℕ, IsA380317 seq ∧ seq 0 = 1 ∧ ∀ index, seq (index+1) ≤ seq index + 1 := by
  classical
  obtain ⟨seq, valid, initial, cap, minimal⟩ := optimal_exists
  refine ⟨seq, ⟨valid, ?_⟩, initial, ?_⟩
  · intro other otherValid
    by_cases identical : seq = other
    · exact Or.inl identical
    right
    have differs : ∃ index, seq index ≠ other index := Function.ne_iff.mp identical
    let spot := Nat.find differs
    have unequal : seq spot ≠ other spot := Nat.find_spec differs
    have before {index : ℕ} (early : index < spot) : seq index = other index := by
      by_contra mismatch
      exact Nat.find_min differs early mismatch
    refine ⟨spot, fun _ early => before early, ?_⟩
    by_cases zero : spot = 0
    · rw [zero, initial] at unequal ⊢
      have := otherValid.1 0
      omega
    obtain ⟨run, begins, ends⟩ := covers valid (spot-1)
    have afterRun := index_le_start valid run
    have earlyRun : run < spot := by omega
    have earlyStart : runStart seq run < spot := by omega
    have startup {index : ℕ} (early : index ≤ spot) : runStart seq index = runStart other index := by
      unfold runStart
      apply Finset.sum_congr rfl
      intro earlier member
      exact before ((Finset.mem_range.mp member).trans_le early)
    have align := startup (index := run) earlyRun.le
    have sizes := before earlyRun
    have base := before earlyStart
    rw [start_succ] at ends
    have stepSpot : spot = runStart seq run + 1 := by
      by_contra notFirst
      have interior : runStart seq run + 1 < spot := by omega
      have sameSlope : firstDifference seq (runStart seq run) = firstDifference other (runStart other run) := by
        simp only [firstDifference, ← align, before interior, base]
      have offset : spot-runStart seq run ≤ seq run := by omega
      have place : runStart seq run+(spot-runStart seq run)=spot := by omega
      have first := run_value valid run _ offset
      have second := run_value otherValid run (spot-runStart seq run) (sizes ▸ offset)
      rw [place, base, sameSlope] at first
      rw [← align, place] at second
      rw [← align] at first
      exact unequal (by exact_mod_cast first.trans second.symm)
    have newSlope : (other spot : ℤ) - seq (runStart seq run) = firstDifference other (runStart other run) := by
      rw [firstDifference, ← align, base, ← stepSpot]
    have previous : 0 < run → (other spot : ℤ) - seq (runStart seq run) ≠ firstDifference seq (runStart seq (run-1)) := by
      intro nonzero
      have oldAlign := startup (index := run-1) (by omega)
      have oldEarly := start_strict valid (by omega : run-1 < run)
      have priorSlope : firstDifference seq (runStart seq (run-1)) = firstDifference other (runStart other (run-1)) := by
        simp only [firstDifference, ← oldAlign, before (by omega : runStart seq (run-1)+1 < spot),
          before (by omega : runStart seq (run-1) < spot)]
      have distinct := (otherValid.2 (run-1)).2
      rw [show run-1+1=run by omega] at distinct
      exact fun equal => distinct (newSlope.symm.trans (equal.trans priorSlope))
    have endpoint : 1 ≤ (seq (runStart seq run) : ℤ) + (seq run : ℤ) * ((other spot : ℤ) - seq (runStart seq run)) := by
      rw [newSlope, base, sizes, align, ← run_value otherValid run (other run) le_rfl]
      exact_mod_cast otherValid.1 _
    have lower := minimal run (other spot) previous endpoint
    rw [← stepSpot] at lower
    exact lt_of_le_of_ne lower unequal
  · intro index
    obtain ⟨run, low, high⟩ := covers valid index
    have smaller := (inside_difference valid low high).le.trans (cap run)
    unfold firstDifference at smaller
    omega


theorem canonical_unique {seq other : ℕ → ℕ} (first : IsA380317 seq) (second : IsA380317 other) : seq = other := by
  rcases first.2 other second.1 with equal | ⟨left, earlierAt, smaller⟩
  · exact equal
  rcases second.2 seq first.1 with equal | ⟨right, common, larger⟩
  · exact equal.symm
  exfalso
  rcases lt_trichotomy left right with early | same | late
  · exact (Nat.ne_of_lt smaller) (common left early).symm
  · subst right; omega
  · exact (Nat.ne_of_lt larger) (earlierAt right late).symm

theorem canonical_unit_rises {seq : ℕ → ℕ} (canonical : IsA380317 seq) :
    seq 0 = 1 ∧ ∀ index, seq (index+1) ≤ seq index+1 := by
  obtain ⟨other, earliest, initial, steps⟩ := lex_exists_with_rises
  rw [canonical_unique canonical earliest]
  exact ⟨initial, steps⟩

theorem period_of_returns {seq : ℕ → ℕ} {cap width : ℕ} (bounded : ∀ index, seq index ≤ cap)
    (recurrent : ∀ floor : ℕ, ∃ index, floor ≤ index ∧ seq index = 1)
    (synchronize : ∀ left right : ℕ,
      (∀ offset ≤ width, seq (left+offset) = seq (right+offset)) → seq (left+width) = 1 →
      ∀ distance : ℕ, (∀ gap : ℕ, 0 < gap → gap < distance → seq (left+width+gap) ≠ 1) →
        seq (left+width+distance) = seq (right+width+distance)) :
    ∃ period, 0 < period ∧ ∃ threshold, ∀ index, threshold ≤ index → seq (index+period) = seq index := by
  classical
  choose visitAt afterFloor isOne using recurrent
  let visit : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (visitAt width) (fun _ last => visitAt (last+1))
  have increasing : StrictMono visit := strictMono_nat_of_lt_succ fun run =>
    (Nat.lt_succ_self (visit run)).trans_le (afterFloor (visit run+1))
  have wide (run : ℕ) : width ≤ visit run := (afterFloor width).trans (increasing.monotone (Nat.zero_le run))
  have hit (run : ℕ) : seq (visit run) = 1 := by cases run with
    | zero => exact isOne width
    | succ run => exact isOne (visit run+1)
  let code (run : ℕ) (offset : Fin (width+1)) : Fin (cap+1) :=
    ⟨seq (visit run-width+offset.val), Nat.lt_succ_of_le (bounded _)⟩
  obtain ⟨first, second, earlier, equal⟩ : ∃ first second : ℕ, first < second ∧ code first = code second := by
    obtain ⟨first, second, different, same⟩ := Finite.exists_ne_map_eq_of_infinite code
    rcases lt_or_gt_of_ne different with forward | backward
    · exact ⟨first, second, forward, same⟩
    · exact ⟨second, first, backward, same.symm⟩
  let left := visit first - width
  let right := visit second - width
  have separated : left < right := by
    have := increasing earlier
    have := wide first
    dsimp only [left, right]
    omega
  have sameWord (offset : ℕ) (within : offset ≤ width) : seq (left+offset) = seq (right+offset) :=
    congrArg Fin.val (congrFun equal ⟨offset, Nat.lt_succ_of_le within⟩)
  have firstHit : seq (left+width) = 1 := by
    dsimp only [left]
    rw [Nat.sub_add_cancel (wide first)]
    exact hit first
  have future (offset : ℕ) : seq (left+offset) = seq (right+offset) := by
    induction offset using Nat.strong_induction_on with
    | h offset ih =>
      by_cases near : offset ≤ width
      · exact sameWord _ near
      let returns := (Finset.Ico width offset).filter fun position => seq (left+position) = 1
      have initial : width ∈ returns := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, firstHit⟩
      have present : returns.Nonempty := ⟨width, initial⟩
      let anchor := returns.max' present
      have anchorMem : anchor ∈ returns := returns.max'_mem present
      obtain ⟨bounds, one⟩ := Finset.mem_filter.mp anchorMem
      obtain ⟨enough, earlierReturn⟩ := Finset.mem_Ico.mp bounds
      have equalWindow (step : ℕ) (short : step ≤ width) :
          seq (left+(anchor-width)+step) = seq (right+(anchor-width)+step) := by
        simp only [Nat.add_assoc]
        exact ih _ (by omega)
      have endWindow : left+(anchor-width)+width = left+anchor := by omega
      have beforeNext (gap : ℕ) (positive : 0 < gap) (early : gap < offset-anchor) :
          seq (left+(anchor-width)+width+gap) ≠ 1 := by
        intro again
        have current : anchor+gap ∈ returns := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          by simpa only [endWindow, Nat.add_assoc] using again⟩
        have latest : anchor+gap ≤ anchor := Finset.le_max' _ _ current
        omega
      have excursion := synchronize (left+(anchor-width)) (right+(anchor-width)) equalWindow
        (by rw [endWindow]; exact one) (offset-anchor) beforeNext
      simpa only [show left+(anchor-width)+width+(offset-anchor)=left+offset by omega,
        show right+(anchor-width)+width+(offset-anchor)=right+offset by omega] using excursion
  refine ⟨right-left, by omega, left, ?_⟩
  intro index late
  simpa only [show left+(index-left)=index by omega,
    show right+(index-left)=index+(right-left) by omega] using (future (index-left)).symm

theorem hits_every_height {seq : ℕ → ℕ} (initial : seq 0=1) (steps : ∀ index, seq (index+1) ≤ seq index+1)
    (unbounded : ∀ cap, ∃ index, cap < seq index) (height : ℕ) (positive : 0 < height) : ∃ index, seq index=height := by
  have reachable : ∃ index, height ≤ seq index := by obtain ⟨index, greater⟩ := unbounded height; exact ⟨index, greater.le⟩
  have reached : height ≤ seq (Nat.find reachable) := Nat.find_spec reachable
  refine ⟨Nat.find reachable, ?_⟩
  cases numeral : Nat.find reachable with
  | zero => rw [numeral, initial] at reached; rw [initial]; omega
  | succ previous =>
    have small := Nat.find_min reachable (show previous < Nat.find reachable by omega)
    have next := steps previous
    rw [numeral] at reached
    omega

def H1 : Prop := ∀ seq : ℕ → ℕ, IsA380317 seq →
  (∃ cap : ℕ, ∀ index, seq index ≤ cap) → ∀ floor : ℕ, ∃ index, floor ≤ index ∧ seq index = 1

def H2 : Prop := ∀ (seq : ℕ → ℕ) (cap : ℕ), IsA380317 seq →
  (∀ index, seq index ≤ cap) → (∀ index, seq index = cap → seq (index+1) ≠ cap) →
  ∃ width : ℕ, ∀ left right : ℕ,
    (∀ offset ≤ width, seq (left+offset) = seq (right+offset)) → seq (left+width) = 1 →
    ∀ distance : ℕ, (∀ gap : ℕ, 0 < gap → gap < distance → seq (left+width+gap) ≠ 1) →
      seq (left+width+distance) = seq (right+width+distance)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a380317.main := by
  intro returns synchronized
  obtain ⟨seq, canonical, initial, steps⟩ := lex_exists_with_rises
  refine ⟨seq, canonical, ?_⟩
  have unlimited (cap : ℕ) : ∃ index, cap < seq index := by
    by_contra! bounded
    have recurrent := returns seq canonical ⟨cap, bounded⟩
    obtain ⟨width, sync⟩ := synchronized seq cap canonical bounded
      (fun _ maximal => no_consecutive_maxima canonical.1 bounded maximal)
    exact aperiodic canonical.1 (period_of_returns bounded recurrent sync)
  exact hits_every_height initial steps unlimited

end OMA.R_oeis_a380317_R2
