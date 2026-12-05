import OMAStatements.S_oeis_a089337

namespace OMA.R_oeis_a089337_R1

open OMA.S_oeis_a089337

private theorem following_term (index : ℕ) : a (index + 2) = next (hist index) := by
  simp [a, hist]

theorem pal_multiple_above {value : ℕ} (positive : 0 < value) (palindrome : isPal value)
    (bound : ℕ) : ∃ candidate : ℕ, bound < candidate ∧ value ∣ candidate ∧ isPal candidate := by
  let gap := (Nat.digits 10 bound).length + 1
  let shift := 10 ^ ((Nat.digits 10 value).length + gap)
  let candidate := value + shift * value
  have digits : Nat.digits 10 value ++ List.replicate gap 0 ++ Nat.digits 10 value =
      Nat.digits 10 candidate := Nat.digits_append_zeroes_append_digits (by decide) positive
  refine ⟨candidate, ?_, dvd_add dvd_rfl (dvd_mul_left value shift), ?_⟩
  · by_contra! smaller
    have length := Nat.le_length_digits_le 10 candidate bound smaller
    rw [← digits] at length
    simp only [List.length_append, List.length_replicate, gap] at length
    omega
  · unfold isPal at palindrome ⊢
    rw [← digits]
    simp [List.reverse_append, List.append_assoc, palindrome]

private theorem next_properties {current : ℕ} (tail : List ℕ) (positive : 0 < current)
    (palindrome : isPal current) : 0 < next (current :: tail) ∧ isPal (next (current :: tail)) ∧
      next (current :: tail) ∉ current :: tail := by
  classical
  let history := current :: tail
  let choices := current.divisors.filter (fun divisor => isPal divisor ∧ divisor ∉ history)
  change 0 < next history ∧ isPal (next history) ∧ next history ∉ history
  by_cases witness : choices.Nonempty
  · have chosen : next history = choices.min' witness := by
      change (if possible : choices.Nonempty then choices.min' possible else _) = _
      rw [dif_pos witness]
    have member := Finset.mem_filter.mp (choices.min'_mem witness)
    rw [chosen]
    exact ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors member.1) positive, member.2⟩
  · let options : Set ℕ := {candidate | current ∣ candidate ∧ 0 < candidate ∧ isPal candidate ∧ candidate ∉ history}
    let bound := history.toFinset.sup id
    obtain ⟨candidate, large, multiple, symmetric⟩ := pal_multiple_above positive palindrome bound
    have unused : candidate ∉ history := fun present =>
      (not_lt_of_ge (Finset.le_sup (f := id) (List.mem_toFinset.mpr present))) large
    have available : options.Nonempty := ⟨candidate, multiple, by omega, symmetric, unused⟩
    have chosen : next history = sInf options := by
      change (if possible : choices.Nonempty then choices.min' possible else _) = _
      rw [dif_neg witness]
    rw [chosen]
    exact (Nat.sInf_mem available).2

theorem term_properties (index : ℕ) : 0 < a (index + 1) ∧ isPal (a (index + 1)) ∧
    (hist index).Nodup := by
  induction index with
  | zero =>
    change 0 < 1 ∧ isPal 1 ∧ [1].Nodup
    exact ⟨by decide, by decide, by simp⟩
  | succ index inductionHyp =>
    cases history : hist index with
    | nil =>
      have positive := inductionHyp.1
      simp [a, history] at positive
    | cons current tail =>
      have head : a (index + 1) = current := by simp [a, history]
      have properties := next_properties tail (head ▸ inductionHyp.1) (head ▸ inductionHyp.2.1)
      change 0 < a (index + 2) ∧ isPal (a (index + 2)) ∧ (next (hist index) :: hist index).Nodup
      rw [following_term, history]
      exact ⟨properties.1, properties.2.1, List.nodup_cons.mpr ⟨properties.2.2, history ▸ inductionHyp.2.2⟩⟩

private theorem history_mono {value earlier later : ℕ} (order : earlier ≤ later)
    (member : value ∈ hist earlier) : value ∈ hist later := by
  induction later with
  | zero =>
    have equal : earlier = 0 := by omega
    simpa only [equal] using member
  | succ later inductionHyp =>
    by_cases equal : earlier = later + 1
    · simpa only [equal] using member
    · exact List.mem_cons_of_mem _ (inductionHyp (by omega))

private theorem term_of_member {value index : ℕ} (member : value ∈ hist index) :
    ∃ position : ℕ, 1 ≤ position ∧ a position = value := by
  induction index with
  | zero =>
    have equal : value = 1 := by simpa [hist] using member
    exact ⟨1, by decide, equal.symm⟩
  | succ index inductionHyp =>
    change value ∈ next (hist index) :: hist index at member
    rcases List.mem_cons.mp member with equal | earlier
    · exact ⟨index + 2, by omega, (following_term index).trans equal.symm⟩
    · exact inductionHyp earlier

private theorem bounded_history (bound : ℕ) : ∃ cutoff : ℕ, ∀ value ≤ bound,
    (∃ index : ℕ, value ∈ hist index) → value ∈ hist cutoff := by
  classical
  let firstSeen (value : ℕ) := if witness : ∃ index : ℕ, value ∈ hist index then Nat.find witness else 0
  refine ⟨(Finset.range (bound + 1)).sup firstSeen, ?_⟩
  intro value small witness
  have member : value ∈ hist (firstSeen value) := by
    simpa only [firstSeen, dif_pos witness] using Nat.find_spec witness
  exact history_mono (Finset.le_sup (Finset.mem_range.mpr (by omega : value < bound + 1))) member

theorem eventually_above (bound : ℕ) : ∃ cutoff : ℕ, ∀ index ≥ cutoff, bound < a (index + 2) := by
  obtain ⟨cutoff, cover⟩ := bounded_history bound
  refine ⟨cutoff, fun index after => ?_⟩
  by_contra! small
  have unique := (term_properties (index + 1)).2.2
  change (next (hist index) :: hist index).Nodup at unique
  have seen : a (index + 2) ∈ hist (index + 1) := by simp [following_term, hist]
  have old := history_mono after (cover _ small ⟨index + 1, seen⟩)
  rw [following_term] at old
  exact (List.nodup_cons.mp unique).1 old

private theorem divisor_choice {value index : ℕ} (palindrome : isPal value)
    (unused : value ∉ hist index) (positive : 0 < a (index + 1)) (multiple : value ∣ a (index + 1)) :
    a (index + 2) ≤ value ∧ a (index + 2) ∉ hist index := by
  have head : a (index + 1) = (hist index).headD 0 := by simp [a]
  cases history : hist index with
  | nil => simp [head, history] at positive
  | cons current tail =>
    have currentEq : a (index + 1) = current := by simp [head, history]
    have absent : value ∉ current :: tail := by simpa only [history] using unused
    let choices := current.divisors.filter (fun divisor => isPal divisor ∧ divisor ∉ current :: tail)
    have member : value ∈ choices := Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨currentEq ▸ multiple, Nat.ne_of_gt (currentEq ▸ positive)⟩, palindrome, absent⟩
    have nonempty : choices.Nonempty := ⟨value, member⟩
    have chosen : a (index + 2) = choices.min' nonempty := by
      rw [following_term, history]
      change (if witness : choices.Nonempty then choices.min' witness else _) = _
      rw [dif_pos nonempty]
    rw [chosen]
    exact ⟨choices.min'_le value member, (Finset.mem_filter.mp (choices.min'_mem nonempty)).2.2⟩

def H1 : Prop := ∀ value : ℕ, 0 < value → isPal value →
  ∃ index : ℕ, value ∣ a (index + 1)

def H2 : Prop := ∀ value index : ℕ, 0 < value → isPal value → value ∉ hist index →
  value ∣ a (index + 1) → a (index + 2) < value →
  ∃ later : ℕ, index < later ∧ value ∣ a (later + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a089337.main := by
  intro entry revisit value positive palindrome
  by_contra never
  have missing (index : ℕ) : value ∉ hist index := fun member => never (term_of_member member)
  have late : ∀ cutoff : ℕ, ∃ index : ℕ, cutoff ≤ index ∧ value ∣ a (index + 1) := by
    intro cutoff
    induction cutoff with
    | zero =>
      obtain ⟨index, divisible⟩ := entry value positive palindrome
      exact ⟨index, Nat.zero_le _, divisible⟩
    | succ cutoff inductionHyp =>
      obtain ⟨index, old, divisible⟩ := inductionHyp
      have small := (divisor_choice palindrome (missing index) (term_properties index).1 divisible).1
      have different : a (index + 2) ≠ value := fun equal => never ⟨index + 2, by omega, equal⟩
      obtain ⟨later, after, laterDiv⟩ := revisit value index positive palindrome (missing index) divisible (by omega)
      exact ⟨later, by omega, laterDiv⟩
  obtain ⟨cutoff, above⟩ := eventually_above value
  obtain ⟨index, after, divisible⟩ := late cutoff
  exact (not_lt_of_ge (divisor_choice palindrome (missing index) (term_properties index).1 divisible).1) (above index after)

end OMA.R_oeis_a089337_R1
