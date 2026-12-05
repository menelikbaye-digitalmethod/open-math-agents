import OMAReductions.R_oeis_a136863_R1_H1_R1

namespace OMA.R_oeis_a136863_R1_H1_R1_H1_R1

open OMA.S_oeis_a136863 OMA.R_oeis_a136863_R1

def H1 : Prop := ∀ root shift : ℕ, root % 100000 = 10771 → UsesDigits root →
    (root / 10 ^ shift = 100 ∨ root / 10 ^ shift = 107) →
    (∀ cut : ℕ, 5 ≤ cut → 10 ^ cut ≤ root → 10 ^ cut ≤ (root % 10 ^ cut) ^ 2) →
    ¬ UsesDigits (root ^ 2)

def H2 : Prop := ∀ root shift : ℕ, root % 100000 = 10771 → UsesDigits root →
    (root / 10 ^ shift = 414 ∨ root / 10 ^ shift = 417) →
    (∀ cut : ℕ, 5 ≤ cut → 10 ^ cut ≤ root → 10 ^ cut ≤ (root % 10 ^ cut) ^ 2) →
    ¬ UsesDigits (root ^ 2)

theorem suffix_digits {value : ℕ} (allowed : UsesDigits value) (cut : ℕ) :
    UsesDigits (value % 10 ^ cut) := by
  induction cut generalizing value with
  | zero => rw [pow_zero, Nat.mod_one]; simp [UsesDigits]
  | succ cut induction =>
    let part := value % 10 ^ (cut + 1)
    by_cases zero : part = 0
    · change UsesDigits part; simp [zero, UsesDigits]
    have upper : UsesDigits (part / 10) := by
      dsimp [part]; rw [pow_succ', Nat.mod_mul_right_div_self]
      exact induction (div_one_ok allowed)
    have unit : part % 10 = value % 10 := by
      dsimp [part]; rw [pow_succ']; exact Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)
    intro digit member
    change digit ∈ Nat.digits 10 part at member
    rw [Nat.digits_eq_cons_digits_div (by decide) zero, List.mem_cons] at member
    rcases member with same | high
    · rw [same, unit]; rcases last_ok allowed with eq | eq | eq | eq <;> simp [eq]
    · exact upper digit high

private theorem digit_ceiling {value : ℕ} (allowed : UsesDigits value) (places : ℕ)
    (fits : value < 10 ^ places) : 9 * value + 7 ≤ 7 * 10 ^ places := by
  induction places generalizing value with
  | zero => simp at fits; omega
  | succ places induction =>
    rw [pow_succ] at fits ⊢
    have shorter : value / 10 < 10 ^ places := (Nat.div_lt_iff_lt_mul (by decide)).mpr fits
    have upper := induction (div_one_ok allowed) shorter
    have unit := last_ok allowed
    omega

private theorem three_digit_place (value : ℕ) (large : 100 ≤ value) :
    ∃ shift : ℕ, 100 ≤ value / 10 ^ shift ∧ value / 10 ^ shift < 1000 := by
  induction value using Nat.strong_induction_on with
  | h value induction =>
    by_cases small : value < 1000
    · exact ⟨0, by simpa, by simpa⟩
    obtain ⟨shift, lower, upper⟩ := induction (value / 10) (by omega) (by omega)
    exact ⟨shift + 1, by rwa [pow_succ', ← Nat.div_div_eq_div_mul],
      by rwa [pow_succ', ← Nat.div_div_eq_div_mul]⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem leading_table : ∀ initial : Fin 1000, 100 ≤ initial.val → UsesDigits initial.val →
    let lower := initial.val ^ 2 / 100
    let upper := (9 * initial.val + 7) ^ 2 / 8100
    upper ≤ lower + 20 ∧ ∀ delta : Fin 21, lower + delta.val ≤ upper → UsesDigits (lower + delta.val) →
      initial.val = 100 ∨ initial.val = 107 ∨ initial.val = 414 ∨ initial.val = 417 := by
  let (value : ℕ) : Decidable (UsesDigits value) := by unfold UsesDigits; infer_instance
  decide

theorem leading_three {root : ℕ} (large : 100 ≤ root) (allowed : UsesDigits root)
    (square : UsesDigits (root ^ 2)) : ∃ shift : ℕ,
    root / 10 ^ shift = 100 ∨ root / 10 ^ shift = 107 ∨
      root / 10 ^ shift = 414 ∨ root / 10 ^ shift = 417 := by
  obtain ⟨shift, lower, upper⟩ := three_digit_place root large
  let scale := 10 ^ shift
  let initial := root / scale
  let sample := root ^ 2 / (scale ^ 2 * 100)
  have positive : 0 < scale := by dsimp [scale]; positivity
  have scaled_positive : 0 < scale ^ 2 * 100 := by positivity
  have low : initial * scale ≤ root := Nat.div_mul_le_self _ _
  have high : 9 * root ≤ (9 * initial + 7) * scale := by
    have tail := digit_ceiling (suffix_digits allowed shift) shift (Nat.mod_lt root positive)
    change 9 * (root % scale) + 7 ≤ 7 * scale at tail
    have parts : root = initial * scale + root % scale := by
      dsimp [initial]; exact (Nat.div_add_mod' root scale).symm
    calc
      9 * root = 9 * (initial * scale + root % scale) := congrArg (9 * ·) parts
      _ = 9 * (initial * scale) + 9 * (root % scale) := by ring
      _ ≤ 9 * (initial * scale) + 7 * scale := by omega
      _ = _ := by ring
  have sample_lower : initial ^ 2 / 100 ≤ sample := by
    apply (Nat.le_div_iff_mul_le scaled_positive).mpr
    calc
      initial ^ 2 / 100 * (scale ^ 2 * 100) = (initial ^ 2 / 100 * 100) * scale ^ 2 := by ring
      _ ≤ initial ^ 2 * scale ^ 2 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = (initial * scale) ^ 2 := by ring
      _ ≤ root ^ 2 := Nat.pow_le_pow_left low _
  have sample_upper : sample ≤ (9 * initial + 7) ^ 2 / 8100 := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    refine Nat.le_of_mul_le_mul_right (c := scale ^ 2) ?_ (by positivity)
    calc
      sample * 8100 * scale ^ 2 = 81 * (sample * (scale ^ 2 * 100)) := by ring
      _ ≤ 81 * root ^ 2 := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = (9 * root) ^ 2 := by ring
      _ ≤ ((9 * initial + 7) * scale) ^ 2 := Nat.pow_le_pow_left high _
      _ = _ := by ring
  have sample_ok : UsesDigits sample := by
    have power : 10 ^ (shift + shift + 2) = scale ^ 2 * 100 := by simp [scale, pow_add, pow_two]
    simpa only [power, sample] using div_ok square (shift + shift + 2)
  have table := leading_table ⟨initial, upper⟩ lower (div_ok allowed shift)
  have width := table.1
  change (9 * initial + 7) ^ 2 / 8100 ≤ initial ^ 2 / 100 + 20 at width
  let delta : Fin 21 := ⟨sample - initial ^ 2 / 100, by omega⟩
  have exact_sample : initial ^ 2 / 100 + delta.val = sample := by dsimp [delta]; omega
  exact ⟨shift, table.2 delta (by rwa [exact_sample]) (by rwa [exact_sample])⟩

theorem smaller_suffix {root cut : ℕ} (residue : root % 100000 = 10771)
    (allowed : UsesDigits root) (square : UsesDigits (root ^ 2))
    (enough : 5 ≤ cut) (nontrivial : 10 ^ cut ≤ root) (gap : (root % 10 ^ cut) ^ 2 < 10 ^ cut) :
    let tail := root % 10 ^ cut
    tail < root ∧ tail % 100000 = 10771 ∧ UsesDigits tail ∧ UsesDigits (tail ^ 2) := by
  let tail := root % 10 ^ cut
  have divisor : 100000 ∣ 10 ^ cut := by
    change 10 ^ 5 ∣ 10 ^ cut; exact pow_dvd_pow _ enough
  have agreement : tail ^ 2 = root ^ 2 % 10 ^ cut := by
    have eq := (Nat.mod_modEq root (10 ^ cut)).pow 2
    change tail ^ 2 % 10 ^ cut = root ^ 2 % 10 ^ cut at eq
    rwa [Nat.mod_eq_of_lt gap] at eq
  exact ⟨(Nat.mod_lt _ (by positivity)).trans_le nontrivial,
    (Nat.mod_mod_of_dvd _ divisor).trans residue, suffix_digits allowed cut,
    agreement ▸ suffix_digits square cut⟩

private theorem exclude_roots (low : H1) (high : H2) (root : ℕ) :
    root % 100000 = 10771 → UsesDigits root → ¬ UsesDigits (root ^ 2) := by
  induction root using Nat.strong_induction_on with
  | h root induction =>
    intro residue allowed square
    have dense (cut : ℕ) (enough : 5 ≤ cut) (nontrivial : 10 ^ cut ≤ root) :
        10 ^ cut ≤ (root % 10 ^ cut) ^ 2 := by
      by_contra! gap
      obtain ⟨smaller, same, tail_ok, tail_square⟩ := smaller_suffix residue allowed square enough nontrivial gap
      exact induction _ smaller same tail_ok tail_square
    obtain ⟨shift, first | second | third | fourth⟩ := leading_three (by omega) allowed square
    · exact low root shift residue allowed (Or.inl first) dense square
    · exact low root shift residue allowed (Or.inr second) dense square
    · exact high root shift residue allowed (Or.inl third) dense square
    · exact high root shift residue allowed (Or.inr fourth) dense square

theorem main : H1 → H2 → OMA.R_oeis_a136863_R1_H1_R1.H1 := by
  intro low high value large residue allowed
  let unit := 7 + 10 * value
  let root := 1 + 10 * unit
  change ¬ UsesDigits (2 * unit + 10 * unit ^ 2)
  intro output
  have unit_ok : UsesDigits unit := append_ok (Or.inr rfl) (by decide : 0 < 1) allowed
  have root_ok : UsesDigits root := append_ok (Or.inl rfl) (by decide : 0 < 1) unit_ok
  have square_eq : root ^ 2 = 1 + 10 * (2 * unit + 10 * unit ^ 2) := by dsimp [root]; ring
  apply exclude_roots low high root (by dsimp [root, unit]; omega) root_ok
  rw [square_eq]; exact append_ok (Or.inl rfl) (by decide : 0 < 1) output

theorem hypotheses_iff : (H1 ∧ H2) ↔ OMA.R_oeis_a136863_R1_H1_R1.H1 := by
  constructor
  · rintro ⟨low, high⟩; exact main low high
  · intro claim
    have exclude (root : ℕ) (residue : root % 100000 = 10771) (allowed : UsesDigits root)
        (square : UsesDigits (root ^ 2)) : False := by
      let value := root / 100
      let unit := 7 + 10 * value
      have form : root = 1 + 10 * unit := by dsimp [unit, value]; omega
      have value_ok : UsesDigits value := div_ok allowed 2
      have eq : root ^ 2 / 10 = 2 * unit + 10 * unit ^ 2 := by
        calc
          _ = (1 + 10 * unit) ^ 2 / 10 := congrArg (fun number : ℕ => number ^ 2 / 10) form
          _ = (1 + 10 * (2 * unit + 10 * unit ^ 2)) / 10 := by ring_nf
          _ = _ := by omega
      have word := div_one_ok square
      rw [eq] at word
      exact claim value (by dsimp [value]; omega) (by dsimp [value]; omega) value_ok word
    exact ⟨fun root _ residue allowed _ _ => exclude root residue allowed,
      fun root _ residue allowed _ _ => exclude root residue allowed⟩

end OMA.R_oeis_a136863_R1_H1_R1_H1_R1
