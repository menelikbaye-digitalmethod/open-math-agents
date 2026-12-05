import OMAStatements.S_oeis_a088719

namespace OMA.R_oeis_a088719_R1

def H1 : Prop := ∀ low mid high outer excess : ℕ,
  0 < low → low < mid → mid < high → high < outer → 0 < excess →
  mid + high = low + outer + 7 * excess →
  (∀ prime : ℕ, prime.Prime → ¬ (prime ∣ low ∧ prime ∣ mid ∧ prime ∣ high ∧ prime ∣ outer)) →
  (∀ prime : ℕ, prime.Prime → ¬ 7 ∣ prime - 1 →
    (low % prime = mid % prime ↔ outer % prime = high % prime) ∧
    (low % prime = high % prime ↔ outer % prime = mid % prime)) →
  ((low : ZMod 29) ^ 7 + (outer : ZMod 29) ^ 7 = 0) →
  ((mid : ZMod 29) ^ 7 + (high : ZMod 29) ^ 7 = 0) →
  low ^ 7 + outer ^ 7 ≠ mid ^ 7 + high ^ 7

def H2 : Prop := ∀ low mid high outer excess : ℕ,
  0 < low → low < mid → mid < high → high < outer → 0 < excess →
  mid + high = low + outer + 7 * excess →
  (∀ prime : ℕ, prime.Prime → ¬ (prime ∣ low ∧ prime ∣ mid ∧ prime ∣ high ∧ prime ∣ outer)) →
  (∀ prime : ℕ, prime.Prime → ¬ 7 ∣ prime - 1 →
    (low % prime = mid % prime ↔ outer % prime = high % prime) ∧
    (low % prime = high % prime ↔ outer % prime = mid % prime)) →
  ((low : ZMod 29) ^ 7 + (outer : ZMod 29) ^ 7 ≠ 0) →
  (((low : ZMod 29) ^ 7 = (mid : ZMod 29) ^ 7 ∧ (outer : ZMod 29) ^ 7 = (high : ZMod 29) ^ 7) ∨
   ((low : ZMod 29) ^ 7 = (high : ZMod 29) ^ 7 ∧ (outer : ZMod 29) ^ 7 = (mid : ZMod 29) ^ 7)) →
  low ^ 7 + outer ^ 7 ≠ mid ^ 7 + high ^ 7

theorem seventh_injective (prime : ℕ) [Fact prime.Prime] (good : ¬ 7 ∣ prime - 1) :
    Function.Injective (fun value : ZMod prime => value ^ 7) := by
  intro left right equal
  change left ^ 7 = right ^ 7 at equal
  by_cases rightZero : right = 0
  · subst right
    simpa using equal
  have leftNonzero : left ≠ 0 := by
    intro leftZero
    rw [leftZero, zero_pow (by decide : 7 ≠ 0)] at equal
    exact pow_ne_zero 7 rightZero equal.symm
  have seventh : (left / right) ^ 7 = 1 := by rw [div_pow, equal, div_self (pow_ne_zero 7 rightZero)]
  have period := ZMod.pow_card_sub_one_eq_one (div_ne_zero leftNonzero rightZero)
  have coprime : Nat.Coprime 7 (prime - 1) := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr good
  have order : orderOf (left / right) ∣ Nat.gcd 7 (prime - 1) := Nat.dvd_gcd
    (orderOf_dvd_iff_pow_eq_one.mpr seventh) (orderOf_dvd_iff_pow_eq_one.mpr period)
  rw [coprime.gcd_eq_one] at order
  exact (div_eq_one_iff_eq rightZero).mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp order))

theorem paired_residues {low mid high outer : ℕ}
    (equal : low ^ 7 + outer ^ 7 = mid ^ 7 + high ^ 7) (prime : ℕ)
    (primeProof : prime.Prime) (good : ¬ 7 ∣ prime - 1) :
    (low % prime = mid % prime ↔ outer % prime = high % prime) ∧
    (low % prime = high % prime ↔ outer % prime = mid % prime) := by
  let : Fact prime.Prime := ⟨primeProof⟩
  have fieldEqual := congrArg (fun total : ℕ => (total : ZMod prime)) equal
  push_cast at fieldEqual
  have translate (first second : ℕ) : first % prime = second % prime ↔
      (first : ZMod prime) = (second : ZMod prime) := (ZMod.natCast_eq_natCast_iff first second prime).symm
  rw [translate, translate, translate, translate]
  constructor <;> constructor <;> intro coincide <;> apply seventh_injective prime good <;>
    rw [coincide] at fieldEqual <;> linear_combination fieldEqual

theorem match_twenty_nine (left right first second : ZMod 29)
    (equal : left ^ 7 + right ^ 7 = first ^ 7 + second ^ 7)
    (nonzero : left ^ 7 + right ^ 7 ≠ 0) :
    (left ^ 7 = first ^ 7 ∧ right ^ 7 = second ^ 7) ∨
    (left ^ 7 = second ^ 7 ∧ right ^ 7 = first ^ 7) := by
  let residues : Fin 5 → ZMod 29 := ![0, 1, 12, 17, 28]
  have image : ∀ value : ZMod 29, ∃ index : Fin 5, value ^ 7 = residues index := by decide
  have table : ∀ low high inner upper : Fin 5,
      residues low + residues high = residues inner + residues upper →
      residues low + residues high ≠ 0 →
      (residues low = residues inner ∧ residues high = residues upper) ∨
      (residues low = residues upper ∧ residues high = residues inner) := by decide
  obtain ⟨low, lowEq⟩ := image left
  obtain ⟨high, highEq⟩ := image right
  obtain ⟨inner, innerEq⟩ := image first
  obtain ⟨upper, upperEq⟩ := image second
  rw [lowEq, highEq, innerEq, upperEq] at equal ⊢
  rw [lowEq, highEq] at nonzero
  exact table low high inner upper equal nonzero

theorem strict_increment {start later width : ℕ} (increases : start < later) (positive : 0 < width) :
    (start + width) ^ 7 + later ^ 7 < start ^ 7 + (later + width) ^ 7 := by
  obtain ⟨offset, laterEq⟩ : ∃ offset : ℕ, later = start + 1 + offset := ⟨later - (start + 1), by omega⟩
  obtain ⟨rest, widthEq⟩ : ∃ rest : ℕ, width = rest + 1 := ⟨width - 1, by omega⟩
  rw [laterEq, widthEq]
  ring_nf
  omega

theorem gap_excess {low mid high outer : ℕ} (first : low < mid) (middle : mid < high) (last : high < outer)
    (equal : low ^ 7 + outer ^ 7 = mid ^ 7 + high ^ 7) :
    ∃ excess : ℕ, 0 < excess ∧ mid + high = low + outer + 7 * excess := by
  let width := outer - high
  have outerEq : high + width = outer := by dsimp [width]; omega
  have increases := strict_increment (lt_trans first middle) (show 0 < width by dsimp [width]; omega)
  have size : low + outer < mid + high := by
    by_contra! reverse
    have bound := Nat.pow_le_pow_left (show mid ≤ low + width by omega) 7
    rw [outerEq, equal] at increases
    omega
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have fieldEqual : (low : ZMod 7) + (outer : ZMod 7) = (mid : ZMod 7) + (high : ZMod 7) := by
    simpa only [Nat.cast_add, Nat.cast_pow, ZMod.pow_card] using congrArg (fun total : ℕ => (total : ZMod 7)) equal
  have residues := (ZMod.natCast_eq_natCast_iff (low + outer) (mid + high) 7).mp
    (by push_cast; exact fieldEqual)
  change (low + outer) % 7 = (mid + high) % 7 at residues
  have divides : 7 ∣ mid + high - (low + outer) := by omega
  obtain ⟨excess, factor⟩ := divides
  exact ⟨excess, by omega, by omega⟩

theorem exclude_ordered (zeroCase : H1) (matchCase : H2) (outer : ℕ) :
    ∀ low mid high : ℕ, 0 < low → low < mid → mid < high → high < outer →
      low ^ 7 + outer ^ 7 ≠ mid ^ 7 + high ^ 7 := by
  induction outer using Nat.strong_induction_on with
  | h outer smaller =>
    intro low mid high positive first middle last equal
    by_cases primitive : ∀ prime : ℕ, prime.Prime → ¬ (prime ∣ low ∧ prime ∣ mid ∧ prime ∣ high ∧ prime ∣ outer)
    · obtain ⟨excess, excessPos, gapEq⟩ := gap_excess first middle last equal
      have fieldEqual := congrArg (fun total : ℕ => (total : ZMod 29)) equal
      push_cast at fieldEqual
      by_cases vanish : (low : ZMod 29) ^ 7 + (outer : ZMod 29) ^ 7 = 0
      · exact zeroCase low mid high outer excess positive first middle last excessPos gapEq primitive
          (paired_residues equal) vanish (fieldEqual.symm.trans vanish) equal
      · exact matchCase low mid high outer excess positive first middle last excessPos gapEq primitive
          (paired_residues equal) vanish (match_twenty_nine _ _ _ _ fieldEqual vanish) equal
    · push Not at primitive
      obtain ⟨prime, primeProof, ⟨reducedLow, lowEq⟩, ⟨reducedMid, midEq⟩,
        ⟨reducedHigh, highEq⟩, ⟨reducedOuter, outerEq⟩⟩ := primitive
      have pos := primeProof.pos
      rw [lowEq, midEq, highEq, outerEq] at equal
      simp only [mul_pow, ← Nat.mul_add] at equal
      have scaled := Nat.eq_of_mul_eq_mul_left (pow_pos pos 7) equal
      rw [lowEq] at positive first
      rw [midEq] at first middle
      rw [highEq] at middle last
      rw [outerEq] at last
      have lowPos : 0 < reducedLow := Nat.pos_of_mul_pos_left positive
      have first' := (Nat.mul_lt_mul_left pos).mp first
      have middle' := (Nat.mul_lt_mul_left pos).mp middle
      have last' := (Nat.mul_lt_mul_left pos).mp last
      have outerPos : 0 < reducedOuter := by omega
      have less : reducedOuter < outer := by
        rw [outerEq]
        simpa using Nat.mul_lt_mul_of_pos_right primeProof.one_lt outerPos
      exact smaller reducedOuter less reducedLow reducedMid reducedHigh lowPos first' middle' last' scaled

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088719.main := by
  intro zeroCase matchCase low outer mid high positive first midPos second equal
  rcases lt_trichotomy low mid with lt | same | gt
  · have nest : high < outer := by
      by_contra! contrary
      have small := Nat.pow_lt_pow_left lt (by decide : 7 ≠ 0)
      have large := Nat.pow_le_pow_left contrary 7
      omega
    exact (exclude_ordered zeroCase matchCase outer low mid high positive lt second nest equal).elim
  · subst mid
    exact ⟨rfl, (Nat.pow_left_inj (by decide : 7 ≠ 0)).mp (Nat.add_left_cancel equal)⟩
  · have nest : outer < high := by
      by_contra! contrary
      have small := Nat.pow_lt_pow_left gt (by decide : 7 ≠ 0)
      have large := Nat.pow_le_pow_left contrary 7
      omega
    exact (exclude_ordered zeroCase matchCase high mid low outer midPos gt first nest equal.symm).elim

end OMA.R_oeis_a088719_R1
