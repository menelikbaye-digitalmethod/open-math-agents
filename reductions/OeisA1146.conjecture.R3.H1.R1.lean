import OMAReductions.R_OeisA1146_conjecture_R3
import Mathlib.NumberTheory.Fermat

namespace OMA.R_OeisA1146_conjecture_R3_H1_R1

def H1 : Prop := ∀ candidate height level quotient : ℕ, 7 ≤ height → level < height →
  1 < candidate → 2 ^ height ∣ candidate → 255 ∣ candidate - 1 →
  candidate ^ 2 - 1 ∣ 2 ^ (2 ^ height) - 1 →
  (2 ^ (4 * height) + 1) * (candidate ^ 4 - 1) ≤ 2 ^ (2 ^ height) - 1 →
  (∃ digit : ℕ, 2 ≤ ((candidate - 1) / 3 / 4 ^ digit) % 4 ∨ 2 ≤ ((candidate + 1) / 4 ^ digit) % 4) →
  1 < quotient → 2 ^ (2 * height) ∣ quotient - 1 → 255 ∣ quotient - 1 →
  Nat.fermatNumber level = (candidate ^ 2 + 1) * quotient →
  ∃ exponent : ℕ, candidate = 2 ^ exponent

def H2 : Prop := ∀ candidate height level early late : ℕ, 7 ≤ height → level < height →
  1 < candidate → 2 ^ height ∣ candidate → 255 ∣ candidate - 1 →
  candidate ^ 2 - 1 ∣ 2 ^ (2 ^ height) - 1 →
  (2 ^ (4 * height) + 1) * (candidate ^ 4 - 1) ≤ 2 ^ (2 ^ height) - 1 →
  (∃ digit : ℕ, 2 ≤ ((candidate - 1) / 3 / 4 ^ digit) % 4 ∨ 2 ≤ ((candidate + 1) / 4 ^ digit) % 4) →
  1 < early → 1 < late → Nat.Coprime early late →
  early ∣ 2 ^ (2 ^ level) - 1 → late ∣ Nat.fermatNumber level →
  candidate ^ 2 + 1 = early * late → ∃ exponent : ℕ, candidate = 2 ^ exponent

lemma fermatPrefix (height : ℕ) :
    ∏ index ∈ Finset.range height, Nat.fermatNumber index = 2 ^ (2 ^ height) - 1 := by
  rw [Nat.prod_fermatNumber, Nat.fermatNumber]
  omega

lemma prefixSucc (height : ℕ) :
    2 ^ (2 ^ (height + 1)) - 1 = (2 ^ (2 ^ height) - 1) * Nat.fermatNumber height := by
  rw [← fermatPrefix (height + 1), Finset.prod_range_succ, fermatPrefix]

lemma productResidue (factors : List ℕ) (residues : ∀ prime ∈ factors, prime % 32 = 1) :
    factors.prod % 32 = 1 := by
  induction factors with
  | nil => decide
  | cons prime tail previous =>
    rw [List.prod_cons, Nat.mul_mod, residues prime (by simp), previous (by
      intro member belongs
      exact residues member (by simp [belongs]))]

lemma highFactorResidue {level divisor : ℕ} (high : 3 ≤ level)
    (divides : divisor ∣ Nat.fermatNumber level) : divisor % 32 = 1 := by
  have nonzero : divisor ≠ 0 := by
    intro equals
    rw [equals, zero_dvd_iff] at divides
    have := Nat.three_le_fermatNumber level
    omega
  rw [← Nat.prod_primeFactorsList nonzero]
  apply productResidue
  intro prime belongs
  obtain ⟨cofactor, expansion⟩ := Nat.fermat_primeFactors_one_lt level prime (by omega)
    (Nat.prime_of_mem_primeFactorsList belongs) (dvd_trans (Nat.dvd_of_mem_primeFactorsList belongs) divides)
  have block : 32 ∣ (2 : ℕ) ^ (level + 2) := pow_dvd_pow 2 (show 5 ≤ level + 2 by omega)
  obtain ⟨multiple, width⟩ := block
  rw [expansion, width, show cofactor * (32 * multiple) = 32 * (cofactor * multiple) by ring]
  omega

lemma exceptionalPart (extra divisor : ℕ) (divides : divisor ∣ 2 ^ (2 ^ (3 + extra)) - 1) :
    ∃ low : ℕ, low ∣ 255 ∧ low ∣ divisor ∧ divisor % 32 = low % 32 := by
  induction extra generalizing divisor with
  | zero => exact ⟨divisor, divides, dvd_rfl, rfl⟩
  | succ extra previous =>
    change divisor ∣ 2 ^ (2 ^ ((3 + extra) + 1)) - 1 at divides
    rw [prefixSucc] at divides
    obtain ⟨early, late, earlyDivides, lateDivides, product⟩ := exists_dvd_and_dvd_of_dvd_mul divides
    obtain ⟨low, small, inherited, residue⟩ := previous early earlyDivides
    refine ⟨low, small, ?_, ?_⟩
    · rw [product]
      exact dvd_trans inherited (dvd_mul_right early late)
    · rw [product, Nat.mul_mod, highFactorResidue (by omega) lateDivides, mul_one, Nat.mod_mod, residue]

lemma forcedDivisor {candidate height : ℕ} (positive : 1 < candidate) (high : 5 ≤ height)
    (multiple : 2 ^ height ∣ candidate) (offsetDivides : candidate - 1 ∣ 2 ^ (2 ^ height) - 1) :
    255 ∣ candidate - 1 := by
  have block : 32 ∣ candidate := dvd_trans (pow_dvd_pow 2 high) multiple
  have residue : (candidate - 1) % 32 = 31 := by omega
  obtain ⟨low, small, included, same⟩ := exceptionalPart (height - 3) (candidate - 1) (by
    simpa only [show 3 + (height - 3) = height by omega] using offsetDivides)
  have bound := Nat.le_of_dvd (show 0 < 255 by decide) small
  have lowResidue := same.symm.trans residue
  have form : low = 32 * (low / 32) + 31 := by omega
  have table : ∀ turn : Fin 8, 32 * turn.val + 31 ∣ 255 → 32 * turn.val + 31 = 255 := by decide
  have unique : low = 255 := form.trans (table ⟨low / 32, by omega⟩ (form ▸ small))
  simpa only [unique] using included

lemma smallHeights {candidate height : ℕ} (positive : 1 < candidate) (small : height ≤ 6)
    (multiple : 2 ^ height ∣ candidate) (divides : candidate ^ 4 - 1 ∣ 2 ^ (2 ^ height) - 1) :
    ∃ exponent : ℕ, candidate = 2 ^ exponent := by
  have nontrivial : 1 < (2 : ℕ) ^ (2 ^ height) := one_lt_pow₀ (by decide) (by positivity)
  have lower := Nat.le_of_dvd (show 0 < 2 ^ (2 ^ height) - 1 by omega) divides
  have cap : candidate ^ 4 ≤ 2 ^ (2 ^ height) := by omega
  by_cases tiny : height ≤ 4
  · have width : (2 : ℕ) ^ (2 ^ height) ≤ 65536 :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) tiny)
    have range : candidate < 17 := by
      by_contra! out
      have impossible := Nat.pow_le_pow_left out 4
      norm_num at impossible
      omega
    have table : ∀ level : Fin 5, ∀ value : Fin 17, 1 < value.val → 2 ^ level.val ∣ value.val →
        value.val ^ 4 - 1 ∣ 2 ^ (2 ^ level.val) - 1 → value.val = 16 := by decide
    exact ⟨4, table ⟨height, by omega⟩ ⟨candidate, range⟩ positive multiple divides⟩
  · have high : 5 ≤ height := by omega
    have forced := forcedDivisor positive high multiple (dvd_trans (Nat.sub_one_dvd_pow_sub_one candidate 4) divides)
    obtain ⟨factor, expansion⟩ := forced
    have residue := Nat.mod_eq_zero_of_dvd (dvd_trans (pow_dvd_pow 2 high) multiple)
    change candidate % 32 = 0 at residue
    have addIdentity : candidate + factor = 256 * factor + 1 := by omega
    have factorResidue : factor % 32 = 1 := by
      have equality := congrArg (fun value : ℕ => value % 32) addIdentity
      simpa [Nat.add_mod, Nat.mul_mod, residue] using equality
    have form : candidate = 8160 * (factor / 32) + 256 := by omega
    have width : (2 : ℕ) ^ (2 ^ height) ≤ 2 ^ 64 :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) small)
    have range : candidate < 65537 := by
      by_contra! out
      have impossible := Nat.pow_le_pow_left out 4
      norm_num at impossible width
      omega
    have table : ∀ level : Fin 7, ∀ turn : Fin 9, 5 ≤ level.val →
        2 ^ level.val ∣ 8160 * turn.val + 256 →
        (8160 * turn.val + 256) ^ 4 - 1 ∣ 2 ^ (2 ^ level.val) - 1 →
        8160 * turn.val + 256 = 256 ∨ 8160 * turn.val + 256 = 65536 := by decide
    have options := table ⟨height, by omega⟩ ⟨factor / 32, by omega⟩ high
      (form ▸ multiple) (form ▸ divides)
    change 8160 * (factor / 32) + 256 = 256 ∨ 8160 * (factor / 32) + 256 = 65536 at options
    rcases options with first | second
    · exact ⟨8, form.trans first⟩
    · exact ⟨16, form.trans second⟩

lemma supportSplit (height divisor : ℕ) (nontrivial : 1 < divisor)
    (divides : divisor ∣ 2 ^ (2 ^ height) - 1) :
    (∃ level < height, divisor ∣ Nat.fermatNumber level) ∨
    (∃ level < height, ∃ early late : ℕ, 1 < early ∧ 1 < late ∧
      early ∣ 2 ^ (2 ^ level) - 1 ∧ late ∣ Nat.fermatNumber level ∧ divisor = early * late) := by
  induction height with
  | zero =>
    have impossible : divisor ≤ 1 := Nat.le_of_dvd (by decide) divides
    omega
  | succ height previous =>
    rw [prefixSucc] at divides
    obtain ⟨early, late, earlyDivides, lateDivides, product⟩ := exists_dvd_and_dvd_of_dvd_mul divides
    by_cases lastTrivial : late = 1
    · have equals : divisor = early := by simpa [lastTrivial] using product
      rcases previous (equals ▸ earlyDivides) with ⟨level, below, included⟩ | ⟨level, below, witness⟩
      · exact Or.inl ⟨level, by omega, included⟩
      · exact Or.inr ⟨level, by omega, witness⟩
    · by_cases firstTrivial : early = 1
      · have equals : divisor = late := by simpa [firstTrivial] using product
        exact Or.inl ⟨height, by omega, equals ▸ lateDivides⟩
      · have nonzeroEarly : early ≠ 0 := by rintro rfl; simp_all
        have nonzeroLate : late ≠ 0 := by rintro rfl; simp_all
        exact Or.inr ⟨height, by omega, early, late, by omega, by omega, earlyDivides, lateDivides, product⟩

lemma splitCoprime {level early late : ℕ} (first : early ∣ 2 ^ (2 ^ level) - 1)
    (last : late ∣ Nat.fermatNumber level) : Nat.Coprime early late := by
  apply Nat.Coprime.of_dvd_left first
  apply Nat.Coprime.of_dvd_right last
  rw [← fermatPrefix, Nat.coprime_prod_left_iff]
  intro index inside
  exact Nat.coprime_fermatNumber_fermatNumber (Finset.mem_range.mp inside).ne

lemma minusSquare (value : ℕ) : value ^ 2 - 1 = (value - 1) * (value + 1) := by
  cases value with
  | zero => decide
  | succ previous =>
    simp only [Nat.add_sub_cancel]
    rw [show (previous + 1) ^ 2 = previous * (previous + 1 + 1) + 1 by ring]
    omega

lemma fullFermat {candidate level : ℕ} (positive : 1 < candidate)
    (equals : candidate ^ 2 + 1 = Nat.fermatNumber level) : ∃ exponent : ℕ, candidate = 2 ^ exponent := by
  cases level with
  | zero =>
    rw [Nat.fermatNumber_zero] at equals
    have minimum := Nat.pow_le_pow_left (show 2 ≤ candidate by omega) 2
    omega
  | succ previous =>
    have square : candidate ^ 2 = ((2 : ℕ) ^ (2 ^ previous)) ^ 2 := by
      simpa only [Nat.fermatNumber, pow_succ 2 previous, pow_mul, Nat.add_right_cancel_iff] using equals
    exact ⟨2 ^ previous, (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp square⟩

lemma minusOneMultiple {value modulus : ℕ} (residue : value % modulus = 1) : modulus ∣ value - 1 := by
  refine ⟨value / modulus, ?_⟩
  have decomposition := Nat.mod_add_div value modulus
  omega

lemma addOneResidue {value modulus : ℕ} (block : 1 < modulus) (divides : modulus ∣ value) :
    (value + 1) % modulus = 1 := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd divides, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt block]

lemma properGap {candidate height : ℕ} (high : 7 ≤ height) (positive : 1 < candidate)
    (multiple : 2 ^ height ∣ candidate) (divides : candidate ^ 4 - 1 ∣ 2 ^ (2 ^ height) - 1) :
    (∃ exponent : ℕ, candidate = 2 ^ exponent) ∨
      (2 ^ (4 * height) + 1) * (candidate ^ 4 - 1) ≤ 2 ^ (2 ^ height) - 1 := by
  obtain ⟨quotient, equation⟩ := divides
  have powerPositive : 0 < candidate ^ 4 := by positivity
  have totalPositive : 0 < (2 : ℕ) ^ (2 ^ height) := by positivity
  by_cases trivial : quotient = 1
  · rw [trivial, mul_one] at equation
    have equal : candidate ^ 4 = 2 ^ (2 ^ height) := by omega
    have factor := dvd_pow_self candidate (show 4 ≠ 0 by decide)
    rw [equal] at factor
    obtain ⟨exponent, _, isolation⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp factor
    exact Or.inl ⟨exponent, isolation⟩
  right
  have cap : candidate ^ 4 ≤ 2 ^ (2 ^ height) := by
    have comparison := Nat.le_of_dvd (show 0 < 2 ^ (2 ^ height) - 1 by
      have : 1 < (2 : ℕ) ^ (2 ^ height) := one_lt_pow₀ (by decide) (by positivity)
      omega) (show candidate ^ 4 - 1 ∣ 2 ^ (2 ^ height) - 1 from ⟨quotient, equation⟩)
    omega
  have bounded : (2 : ℕ) ^ (4 * height) ≤ 2 ^ (2 ^ height) := by
    rw [mul_comm 4 height, pow_mul]
    exact (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) multiple) 4).trans cap
  have totalBlock : 2 ^ (4 * height) ∣ (2 : ℕ) ^ (2 ^ height) :=
    pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp bounded)
  have candidateBlock : 2 ^ (4 * height) ∣ candidate ^ 4 := by
    simpa only [mul_comm 4 height, pow_mul] using pow_dvd_pow_of_dvd multiple 4
  have nontrivial : 1 < (2 : ℕ) ^ (4 * height) := one_lt_pow₀ (by decide) (by omega)
  have expanded : (candidate ^ 4 - 1) * quotient + quotient = candidate ^ 4 * quotient := by
    calc
      _ = (candidate ^ 4 - 1 + 1) * quotient := by ring
      _ = _ := by rw [Nat.sub_add_cancel powerPositive]
  have balance : 2 ^ (2 ^ height) + quotient = candidate ^ 4 * quotient + 1 := by omega
  have reduced := congrArg (fun value : ℕ => value % (2 ^ (4 * height))) balance
  change (2 ^ (2 ^ height) + quotient) % _ = _ at reduced
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd totalBlock, zero_add, Nat.mod_mod,
    addOneResidue nontrivial (dvd_trans candidateBlock (dvd_mul_right _ _))] at reduced
  have nonzero : quotient ≠ 0 := by intro zero; simp [zero] at reduced
  have width := Nat.le_of_dvd (show 0 < quotient - 1 by omega) (minusOneMultiple reduced)
  rw [equation, mul_comm (candidate ^ 4 - 1) quotient]
  exact Nat.mul_le_mul_right _ (by omega)

lemma singleResidues {candidate height level quotient : ℕ} (high : 7 ≤ height) (positive : 1 < candidate)
    (multiple : 2 ^ height ∣ candidate) (forced : 255 ∣ candidate - 1)
    (equation : Nat.fermatNumber level = (candidate ^ 2 + 1) * quotient) :
    2 ^ (2 * height) ∣ quotient - 1 ∧ 255 ∣ quotient - 1 := by
  have included : candidate ^ 2 + 1 ∣ Nat.fermatNumber level := ⟨quotient, equation⟩
  have upper := Nat.le_of_dvd (show 0 < Nat.fermatNumber level by have := Nat.three_le_fermatNumber level; omega) included
  have lower : 2 ^ height ≤ candidate := Nat.le_of_dvd (by omega) multiple
  have levelHigh : 3 ≤ level := by
    by_contra! low
    have limit : Nat.fermatNumber level ≤ 17 := Nat.fermatNumber_mono (show level ≤ 2 by omega)
    have impos := Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) high).trans lower) 2
    norm_num at impos
    omega
  have bounded : (2 : ℕ) ^ (2 * height) ≤ 2 ^ (2 ^ level) := by
    rw [mul_comm 2 height, pow_mul]
    apply (Nat.pow_le_pow_left lower 2).trans
    unfold Nat.fermatNumber at upper
    omega
  have totalBlock := pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp bounded)
  have candidateBlock : 2 ^ (2 * height) ∣ candidate ^ 2 := by
    simpa only [mul_comm 2 height, pow_mul] using pow_dvd_pow_of_dvd multiple 2
  have block : 1 < (2 : ℕ) ^ (2 * height) := one_lt_pow₀ (by decide) (by omega)
  have fermatResidue : Nat.fermatNumber level % (2 ^ (2 * height)) = 1 := addOneResidue block totalBlock
  rw [equation, Nat.mul_mod, addOneResidue block candidateBlock, one_mul, Nat.mod_mod] at fermatResidue
  refine ⟨minusOneMultiple fermatResidue, ?_⟩
  have smallFermat : Nat.fermatNumber level % 255 = 2 := by
    rw [Nat.fermatNumber, show level = 3 + (level - 3) by omega, pow_add, pow_mul]
    change (256 ^ (2 ^ (level - 3)) + 1) % 255 = 2
    have unit : Nat.ModEq 255 256 1 := by decide
    simpa [Nat.ModEq] using (unit.pow (2 ^ (level - 3))).add (Nat.ModEq.refl 1)
  have candidateResidue : Nat.ModEq 255 candidate 1 := by
    obtain ⟨factor, expansion⟩ := forced
    change candidate % 255 = 1
    rw [show candidate = 255 * factor + 1 by omega]
    omega
  have squareResidue : (candidate ^ 2 + 1) % 255 = 2 := by
    simpa [Nat.ModEq] using (candidateResidue.pow 2).add (Nat.ModEq.refl 1)
  rw [equation, Nat.mul_mod, squareResidue] at smallFermat
  have bound := Nat.mod_lt quotient (show 0 < 255 by decide)
  exact minusOneMultiple (by omega)

-- uses note #562999
lemma sparseTail {value : ℕ} (digits : ∀ place : ℕ, value / 4 ^ place % 4 ≤ 1) :
    (∀ place : ℕ, value / 4 / 4 ^ place % 4 ≤ 1) ∧ value % 4 ≤ 1 := by
  constructor
  · intro place
    simpa only [Nat.div_div_eq_div_mul, pow_succ'] using digits (place + 1)
  · simpa using digits 0

lemma sparseLow (value : ℕ) (digits : ∀ place : ℕ, value / 4 ^ place % 4 ≤ 1)
    (tripled : ∀ place : ℕ, (3 * value) / 4 ^ place % 4 ≤ 1) : value = 0 := by
  induction value using Nat.strong_induction_on with
  | h value previous =>
    by_cases zero : value = 0
    · exact zero
    obtain ⟨tail, unit⟩ := sparseTail digits
    obtain ⟨tripleTail, tripleUnit⟩ := sparseTail tripled
    have last : value % 4 = 0 := by omega
    have shift : (3 * value) / 4 = 3 * (value / 4) := by omega
    rw [shift] at tripleTail
    have smaller := previous (value / 4) (Nat.div_lt_self (by omega) (by decide)) tail tripleTail
    omega

lemma sparseRun (value : ℕ) (digits : ∀ place : ℕ, value / 4 ^ place % 4 ≤ 1)
    (tripled : ∀ place : ℕ, (3 * value + 1) / 4 ^ place % 4 ≤ 1) :
    ∃ power : ℕ, 3 * value + 1 = 4 ^ power := by
  induction value using Nat.strong_induction_on with
  | h value previous =>
    by_cases zero : value = 0
    · exact ⟨0, by simp [zero]⟩
    obtain ⟨tail, unit⟩ := sparseTail digits
    have scaled := (sparseTail tripled).1
    by_cases last : value % 4 = 0
    · rw [show (3 * value + 1) / 4 = 3 * (value / 4) by omega] at scaled
      have smaller := sparseLow (value / 4) tail scaled
      exact ⟨0, by omega⟩
    · rw [show (3 * value + 1) / 4 = 3 * (value / 4) + 1 by omega] at scaled
      obtain ⟨power, previousPower⟩ := previous (value / 4) (Nat.div_lt_self (by omega) (by decide)) tail scaled
      exact ⟨power + 1, by rw [pow_succ, ← previousPower]; omega⟩

lemma power_of_sparse_neighbours {value candidate : ℕ}
    (digits : ∀ place : ℕ, value / 4 ^ place % 4 ≤ 1) (form : candidate = 3 * value + 1)
    (neighbor : ∀ place : ℕ, (candidate + 1) / 4 ^ place % 4 ≤ 1) :
    ∃ exponent : ℕ, candidate = 2 ^ exponent := by
  obtain ⟨upperTail, upperUnit⟩ := sparseTail neighbor
  obtain ⟨lowerTail, lowerUnit⟩ := sparseTail digits
  have last : value % 4 = 1 := by omega
  rw [show (candidate + 1) / 4 = 3 * (value / 4) + 1 by omega] at upperTail
  obtain ⟨power, equality⟩ := sparseRun (value / 4) lowerTail upperTail
  exact ⟨2 * (power + 1), by rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide, pow_succ, ← equality]; omega⟩

theorem main : H1 → H2 → OMA.R_OeisA1146_conjecture_R3.H1 := by
  intro single mixed candidate height positive multiple divides
  by_cases small : height ≤ 6
  · exact smallHeights positive small multiple divides
  have high : 7 ≤ height := by omega
  rcases properGap high positive multiple divides with solved | gap
  · exact solved
  have forced := forcedDivisor positive (by omega : 5 ≤ height) multiple
    (dvd_trans (Nat.sub_one_dvd_pow_sub_one candidate 4) divides)
  by_cases obstruct : ∃ digit : ℕ, 2 ≤ ((candidate - 1) / 3 / 4 ^ digit) % 4 ∨
      2 ≤ ((candidate + 1) / 4 ^ digit) % 4
  swap
  · push_neg at obstruct
    have base : 3 ∣ candidate - 1 := dvd_trans (by decide : 3 ∣ 255) forced
    exact power_of_sparse_neighbours (fun place => by have := (obstruct place).1; omega)
      (show candidate = 3 * ((candidate - 1) / 3) + 1 by omega)
      (fun place => by have := (obstruct place).2; omega)
  have decomp : candidate ^ 4 - 1 = (candidate ^ 2 - 1) * (candidate ^ 2 + 1) := by
    rw [show candidate ^ 4 = (candidate ^ 2) ^ 2 by ring, minusSquare]
  rw [decomp] at divides
  have before := dvd_trans (dvd_mul_right (candidate ^ 2 - 1) (candidate ^ 2 + 1)) divides
  have after := dvd_trans (dvd_mul_left (candidate ^ 2 + 1) (candidate ^ 2 - 1)) divides
  have squarePositive : 0 < candidate ^ 2 := by positivity
  rcases supportSplit height (candidate ^ 2 + 1) (by omega) after with
    ⟨level, below, included⟩ | ⟨level, below, early, late, bothFirst, bothLast, first, last, product⟩
  · by_cases equal : candidate ^ 2 + 1 = Nat.fermatNumber level
    · exact fullFermat positive equal
    · obtain ⟨quotient, equation⟩ := included
      have nonzero : quotient ≠ 0 := by intro zero; simp [zero] at equation; have := Nat.three_le_fermatNumber level; omega
      have proper : quotient ≠ 1 := by intro one; apply equal; simpa [one] using equation.symm
      obtain ⟨powerBlock, oddBlock⟩ := singleResidues high positive multiple forced equation
      exact single candidate height level quotient high below positive multiple forced before gap obstruct (by omega)
        powerBlock oddBlock equation
  · exact mixed candidate height level early late high below positive multiple forced before gap obstruct bothFirst bothLast
      (splitCoprime first last) first last product

end OMA.R_OeisA1146_conjecture_R3_H1_R1
