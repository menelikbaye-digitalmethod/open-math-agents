-- Reduction for oeis-a131749 (semiprime Gilbreath leading terms).
-- Provenance: the R2 construction posted in this problem's brief as a DONE note of 2026-11-30T11:29Z.
-- H1/H2 are dyadic band conditions (rows of height <= width/2 are binary across overlapping half-width bands);
-- the seed (rows 2..64 leading entries, row 21 on columns 0..43) is proved in-file by kernel computation.
-- Re-verified with tools/oma.sh check (verdict accepted) before filing this reduction.
import OMAStatements.S_oeis_a131749

namespace OMA.R_oeis_a131749_R2

open OMA.S_oeis_a131749

def H1 : Prop :=
  ∀ power : ℕ, let width := 64 * 2 ^ power
    ∃ depth : ℕ, depth ≤ width / 2 ∧ ∀ column : ℕ, width ≤ column →
      column + depth ≤ 2 * width → table depth column ≤ 1

def H2 : Prop :=
  ∀ power : ℕ, let width := 64 * 2 ^ power
    ∃ depth : ℕ, depth ≤ width / 2 ∧ ∀ column : ℕ, width / 2 ≤ column →
      column + depth ≤ width + width / 2 → table depth column ≤ 1

theorem propagate {height left right : ℕ}
    (initial : ∀ column : ℕ, left ≤ column → column + height ≤ right → table height column ≤ 1)
    (later : ℕ) (order : height ≤ later) :
    ∀ column : ℕ, left ≤ column → column + later ≤ right → table later column ≤ 1 := by
  obtain ⟨steps, rfl⟩ := Nat.exists_eq_add_of_le order
  clear order
  induction steps with
  | zero => simpa using initial
  | succ steps previous =>
    intro column lower upper
    have adjacent := previous (column + 1) (by omega) (by omega)
    have here := previous column lower (by omega)
    change Nat.dist (table (height + steps) (column + 1)) (table (height + steps) column) ≤ 1
    unfold Nat.dist
    omega

theorem ancestral_path (steps column : ℕ) :
    ∃ track : ℕ → ℕ, track 0 = column ∧ ∀ time : ℕ, time < steps →
      (track (time + 1) = track time ∨ track (time + 1) = track time + 1) ∧
      table (steps + 1 - time) (track time) +
        min (table (steps - time) (track time)) (table (steps - time) (track time + 1)) =
        table (steps - time) (track (time + 1)) := by
  induction steps generalizing column with
  | zero => exact ⟨fun _ ↦ column, rfl, fun time impossible ↦ by omega⟩
  | succ steps previous =>
    let first := table (steps + 1) column
    let second := table (steps + 1) (column + 1)
    let chosen := if first ≤ second then column + 1 else column
    have moves : chosen = column ∨ chosen = column + 1 := by dsimp [chosen]; split <;> simp
    have pays : table (steps + 1 + 1) column + min first second = table (steps + 1) chosen := by
      change Nat.dist second first + min first second = table (steps + 1) chosen
      by_cases comparison : first ≤ second
      · rw [min_eq_left comparison, Nat.dist_eq_sub_of_le_right comparison]
        change second - first + first = table (steps + 1) (if first ≤ second then column + 1 else column)
        rw [if_pos comparison]
        exact Nat.sub_add_cancel comparison
      · have reverse : second ≤ first := by omega
        rw [min_eq_right reverse, Nat.dist_eq_sub_of_le reverse]
        change first - second + second = table (steps + 1) (if first ≤ second then column + 1 else column)
        rw [if_neg comparison]
        exact Nat.sub_add_cancel reverse
    obtain ⟨tail, origin, transitions⟩ := previous chosen
    let track : ℕ → ℕ := fun time ↦ match time with | 0 => column | earlier + 1 => tail earlier
    refine ⟨track, rfl, ?_⟩
    intro time within
    cases time with
    | zero => simpa [track, origin, first, second] using And.intro moves pays
    | succ time =>
      simpa only [track, Nat.succ_sub_succ_eq_sub] using transitions time (by omega)

theorem gap_budget (steps column : ℕ) :
    ∃ track : ℕ → ℕ, track 0 = column ∧
      (∀ time < steps, track (time + 1) = track time ∨ track (time + 1) = track time + 1) ∧
      table (steps + 1) column + (∑ time ∈ Finset.range steps,
        min (table (steps - time) (track time)) (table (steps - time) (track time + 1))) =
        table 1 (track steps) := by
  obtain ⟨track, origin, transitions⟩ := ancestral_path steps column
  let cost := fun time ↦ min (table (steps - time) (track time)) (table (steps - time) (track time + 1))
  have budget : ∀ length ≤ steps, table (steps + 1) column + (∑ time ∈ Finset.range length, cost time) =
      table (steps + 1 - length) (track length) := by
    intro length
    induction length with
    | zero => simp [origin]
    | succ length prior =>
      intro inside
      rw [Finset.sum_range_succ, ← Nat.add_assoc, prior (by omega)]
      simpa only [cost, Nat.succ_sub_succ_eq_sub] using (transitions length (by omega)).2
  exact ⟨track, origin, fun time within ↦ (transitions time within).1, by simpa [cost] using budget steps le_rfl⟩

set_option maxHeartbeats 5000000 in
theorem seed :
    (∀ row : ℕ, 2 ≤ row → row ≤ 64 → table row 0 ≤ 1) ∧
      ∀ column : ℕ, column + 21 ≤ 64 → table 21 column ≤ 1 := by
  let values : List ℕ := [4,6,9,10,14,15,21,22,25,26,33,34,35,38,39,46,49,51,55,57,58,
    62,65,69,74,77,82,85,86,87,91,93,94,95,106,111,115,118,119,121,122,123,129,133,
    134,141,142,143,145,146,155,158,159,161,166,169,177,178,183,185,187,194,201,202,203]
  let value := fun index : Fin 65 ↦ (values[index.val]?).getD 0
  let : DecidablePred IsSemiprime := fun number ↦ inferInstanceAs (Decidable (number.primeFactorsList.length = 2))
  have membership : ∀ number : Fin 204, IsSemiprime number.val ↔ number.val ∈ values := by
    dsimp only [IsSemiprime, values]
    decide +kernel
  have ranks : ∀ index : Fin 65, values[index.val]? = some (value index) ∧ value index < 204 ∧
      value index ∈ values ∧ Nat.count (· ∈ values) (value index) = index.val := by
    dsimp only [value, values]
    decide +kernel
  have counts : ∀ upper : ℕ, upper ≤ 204 → Nat.count IsSemiprime upper = Nat.count (· ∈ values) upper := by
    intro upper
    induction upper with
    | zero => simp
    | succ upper previous =>
      intro small
      rw [Nat.count_succ, Nat.count_succ, previous (by omega)]
      have iff := membership ⟨upper, by omega⟩
      change (IsSemiprime upper ↔ upper ∈ values) at iff
      by_cases hit : IsSemiprime upper
      · simp [hit, iff.mp hit]
      · have absent : upper ∉ values := fun member ↦ hit (iff.mpr member)
        simp [hit, absent]
  let delta := fun array : List ℕ ↦ List.zipWith Nat.dist array.tail array
  let rows := fun row : ℕ ↦ delta^[row] values
  have correct : ∀ row column : ℕ, row + column ≤ 64 → (rows row)[column]? = some (table row column) := by
    intro row
    induction row with
    | zero =>
      intro column small
      let index : Fin 65 := ⟨column, by omega⟩
      obtain ⟨lookup, below, member, rank⟩ := ranks index
      have isSemi : IsSemiprime (value index) := (membership ⟨value index, below⟩).mpr member
      have nth := Nat.nth_count (p := IsSemiprime) isSemi
      rw [counts _ (by omega), rank] at nth
      change values[column]? = some (Nat.nth IsSemiprime index.val)
      rw [nth]
      exact lookup
    | succ row previous =>
      intro column within
      change (delta^[row + 1] values)[column]? = some (Nat.dist (table row (column + 1)) (table row column))
      rw [Function.iterate_succ_apply']
      change (List.zipWith Nat.dist (rows row).tail (rows row))[column]? = _
      rw [List.getElem?_zipWith, List.getElem?_tail, previous (column + 1) (by omega), previous column (by omega)]
  have leadingData : ∀ row : Fin 21, 2 ≤ row.val → ((rows row.val)[0]?).getD 2 ≤ 1 := by
    dsimp only [rows, delta, values]
    decide +kernel
  have rowData : ∀ column : Fin 44, ((rows 21)[column.val]?).getD 2 ≤ 1 := by
    dsimp only [rows, delta, values]
    decide +kernel
  have at21 (column : ℕ) (within : column + 21 ≤ 64) : table 21 column ≤ 1 := by
    have datum := rowData ⟨column, by omega⟩
    change ((rows 21)[column]?).getD 2 ≤ 1 at datum
    simpa only [correct 21 column (by omega), Option.getD_some] using datum
  refine ⟨?_, at21⟩
  intro row lower upper
  by_cases early : row < 21
  · have datum := leadingData ⟨row, early⟩ lower
    change ((rows row)[0]?).getD 2 ≤ 1 at datum
    simpa only [correct row 0 (by omega), Option.getD_some] using datum
  · exact propagate (left := 0) (right := 64) (fun column _ within ↦ at21 column within) row (by omega) 0 le_rfl (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a131749.main := by
  intro aligned bridge
  let width := fun power : ℕ ↦ 64 * 2 ^ power
  have double (power : ℕ) : width (power + 1) = 2 * width power := by dsimp [width]; rw [pow_succ]; ring
  have even (power : ℕ) : 2 * (width power / 2) = width power := by dsimp [width]; omega
  have nonzero (power : ℕ) : 1 ≤ width power := by change 0 < 64 * 2 ^ power; positivity
  have initialBand : ∀ power : ℕ, ∃ depth : ℕ, depth ≤ width power / 2 ∧
      ∀ column : ℕ, column + depth ≤ width power → table depth column ≤ 1 := by
    intro power
    induction power with
    | zero => exact ⟨21, by decide, seed.2⟩
    | succ power earlier =>
      obtain ⟨old, oldLimit, oldRow⟩ := earlier
      obtain ⟨far, farLimit, farRow⟩ := aligned power
      obtain ⟨middle, middleLimit, middleRow⟩ := bridge power
      change far ≤ width power / 2 at farLimit
      change middle ≤ width power / 2 at middleLimit
      let depth := max old (max middle far)
      have oldLe : old ≤ depth := le_max_left _ _
      have midLe : middle ≤ depth := (le_max_left _ _).trans (le_max_right _ _)
      have farLe : far ≤ depth := (le_max_right _ _).trans (le_max_right _ _)
      have small : depth ≤ width power / 2 := max_le oldLimit (max_le middleLimit farLimit)
      have halved := even power
      refine ⟨depth, by rw [double]; omega, ?_⟩
      intro column inside
      rw [double] at inside
      by_cases near : column + depth ≤ width power
      · exact propagate (left := 0) (right := width power) (fun pos _ fits ↦ oldRow pos fits) depth oldLe column (by omega) near
      by_cases crossing : column + depth ≤ width power + width power / 2
      · exact propagate (left := width power / 2) (right := width power + width power / 2) middleRow depth midLe column (by omega) crossing
      · exact propagate (left := width power) (right := 2 * width power) farRow depth farLe column (by omega) inside
  have covered : ∀ power row : ℕ, 2 ≤ row → row ≤ width power → table row 0 ≤ 1 := by
    intro power
    induction power with
    | zero => exact seed.1
    | succ power previous =>
      intro row lower upper
      by_cases old : row ≤ width power
      · exact previous row lower old
      obtain ⟨depth, limit, safe⟩ := initialBand (power + 1)
      rw [double] at limit
      exact propagate (left := 0) (right := width (power + 1)) (fun column _ fits ↦ safe column fits) row (by omega) 0 le_rfl (by omega)
  have dominates : ∀ index : ℕ, index ≤ width index := by
    intro index
    induction index with
    | zero => exact Nat.zero_le _
    | succ index prior => rw [double]; have := nonzero index; omega
  intro row lower
  have result := covered row row (by omega) (dominates row)
  omega

end OMA.R_oeis_a131749_R2
