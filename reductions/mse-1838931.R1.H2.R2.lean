import OMAReductions.R_mse_1838931_R1
import Mathlib.NumberTheory.Wilson

namespace OMA.R_mse_1838931_R1_H2_R2

def H1 : Prop := ∀ prime : ℕ, prime.Prime → 256 < prime → prime % 4 = 1 →
  (∀ index : ℕ, index.Prime → 2 < index → ¬ prime ∣ index.factorial + 1) →
  let half := (prime - 1) / 2
  ¬ half.Prime → ¬ (half.factorial % prime).Prime →
  (half.factorial : ZMod prime) ^ 2 = -1 →
  (¬ ∃ witness offset : ℕ, witness.Prime ∧ witness < prime ∧ 2 < offset ∧ offset ≤ 16 ∧
    (witness ≡ offset.factorial [MOD prime] ∨
      (witness : ZMod prime) * offset.factorial = (-1 : ZMod prime) ^ (offset + 1))) →
  ∃ witness offset : ℕ, witness.Prime ∧ witness < prime ∧ 16 < offset ∧ offset < half ∧
    (witness ≡ offset.factorial [MOD prime] ∨
      (witness : ZMod prime) * offset.factorial = (-1 : ZMod prime) ^ (offset + 1))

def H2 : Prop := ∀ prime : ℕ, prime.Prime → 256 < prime → prime % 4 = 3 →
  (∀ index : ℕ, index.Prime → 2 < index → ¬ prime ∣ index.factorial + 1) →
  let half := (prime - 1) / 2
  ¬ half.Prime → ¬ (prime - 2).Prime → (half.factorial : ZMod prime) = 1 →
  (¬ ∃ witness offset : ℕ, witness.Prime ∧ witness < prime ∧ 2 < offset ∧ offset ≤ 16 ∧
    (witness ≡ offset.factorial [MOD prime] ∨
      (witness : ZMod prime) * offset.factorial = (-1 : ZMod prime) ^ (offset + 1))) →
  ∃ witness offset : ℕ, witness.Prime ∧ witness < prime ∧ 16 < offset ∧ offset < half ∧
    (witness ≡ offset.factorial [MOD prime] ∨
      (witness : ZMod prime) * offset.factorial = (-1 : ZMod prime) ^ (offset + 1))

lemma reflection {prime : ℕ} (primality : prime.Prime) (offset : ℕ) (inside : offset < prime) :
    (offset.factorial : ZMod prime) * (prime - 1 - offset).factorial = (-1 : ZMod prime) ^ (offset + 1) := by
  letI : Fact prime.Prime := ⟨primality⟩
  induction offset with
  | zero => simpa using ZMod.wilsons_lemma prime
  | succ offset previous =>
    have prior := previous (by omega)
    let opposite := prime - 1 - (offset + 1)
    have form : prime - 1 - offset = opposite + 1 := by dsimp [opposite]; omega
    have sum : (offset + 1 : ℕ) + (opposite + 1) = prime := by dsimp [opposite]; omega
    have vanishes : ((offset + 1 : ℕ) : ZMod prime) + ((opposite + 1 : ℕ) : ZMod prime) = 0 := by
      rw [← Nat.cast_add, sum, ZMod.natCast_self]
    have negative : ((opposite + 1 : ℕ) : ZMod prime) = -((offset + 1 : ℕ) : ZMod prime) := by
      linear_combination vanishes
    rw [form, Nat.factorial_succ, Nat.cast_mul, negative] at prior
    change (((offset + 1).factorial : ℕ) : ZMod prime) * (opposite.factorial : ZMod prime) =
      (-1 : ZMod prime) ^ ((offset + 1) + 1)
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    linear_combination -prior

private theorem halfFacts {prime : ℕ} (primality : prime.Prime) (large : 5 < prime) :
    2 * ((prime - 1) / 2) = prime - 1 ∧ ((prime - 1) / 2) < prime := by
  obtain ⟨part, form⟩ := primality.odd_of_ne_two (by omega)
  omega

private theorem twiceHalf {prime : ℕ} (primality : prime.Prime) (large : 5 < prime) :
    (2 : ZMod prime) * (((prime - 1) / 2 : ℕ) : ZMod prime) = -1 := by
  have identity := (halfFacts primality large).1
  have equal : 2 * ((prime - 1) / 2) + 1 = prime := by omega
  have vanish : ((2 * ((prime - 1) / 2) + 1 : ℕ) : ZMod prime) = 0 := by rw [equal, ZMod.natCast_self]
  push_cast at vanish
  linear_combination vanish

private theorem residueFromProduct {prime witness offset : ℕ} (primality : prime.Prime)
    (inside : offset < prime) (equation : (witness : ZMod prime) * offset.factorial =
        (-1 : ZMod prime) ^ (offset + 1)) : witness ≡ (prime - 1 - offset).factorial [MOD prime] := by
  letI : Fact prime.Prime := ⟨primality⟩
  have unit : (offset.factorial : ZMod prime) ≠ 0 := by
    intro zero
    have divides := (ZMod.natCast_eq_zero_iff _ _).mp zero
    exact (not_le.mpr inside) (primality.dvd_factorial.mp divides)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  apply mul_right_cancel₀ unit
  calc
    _ = (-1 : ZMod prime) ^ (offset + 1) := equation
    _ = (offset.factorial : ZMod prime) * (prime - 1 - offset).factorial := (reflection primality offset inside).symm
    _ = _ := mul_comm _ _

private theorem finiteWitness : ∀ prime : Fin 257, prime.val.Prime → 5 < prime.val →
    ∃ index : Fin 25, 2 < index.val ∧ index.val < prime.val ∧ (index.val.factorial % prime.val).Prime := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_mse_1838931_R1.H2 := by
  intro lower upper prime primality large excludes
  by_cases small : prime ≤ 256
  · obtain ⟨index, low, high, status⟩ := finiteWitness ⟨prime, by omega⟩ primality large
    exact ⟨index.val.factorial % prime, index.val, status, Nat.mod_lt _ primality.pos, low, high, by simp [Nat.ModEq]⟩
  let half := (prime - 1) / 2
  have form : 2 * half = prime - 1 := (halfFacts primality large).1
  have halfLt : half < prime := (halfFacts primality large).2
  have twice : (2 : ZMod prime) * (half : ZMod prime) = -1 := twiceHalf primality large
  by_cases safe : half.Prime
  · have relation : (half : ZMod prime) * (2 : ℕ).factorial = (-1 : ZMod prime) ^ (2 + 1) := by
      have sign : (-1 : ZMod prime) ^ (2 + 1) = -1 := by norm_num
      rw [sign, show (2 : ℕ).factorial = 2 by decide]
      simpa only [Nat.cast_ofNat, mul_comm] using twice
    exact ⟨half, prime - 1 - 2, safe, halfLt, by omega, by omega, residueFromProduct primality (by omega) relation⟩
  by_cases middle : (half.factorial % prime).Prime
  · exact ⟨half.factorial % prime, half, middle, Nat.mod_lt _ primality.pos, by omega, halfLt, by simp [Nat.ModEq]⟩
  have equalHalf : prime - 1 - half = half := by omega
  have pair := reflection primality half halfLt
  rw [equalHalf] at pair
  have central : (half.factorial : ZMod prime) ^ 2 = (-1 : ZMod prime) ^ (half + 1) := by simpa only [pow_two] using pair
  have dispatch : (∃ witness offset : ℕ, witness.Prime ∧ witness < prime ∧ 2 < offset ∧ offset < half ∧
      (witness ≡ offset.factorial [MOD prime] ∨ (witness : ZMod prime) * offset.factorial = (-1 : ZMod prime) ^ (offset + 1))) →
      ∃ witness index : ℕ, witness.Prime ∧ witness < prime ∧ 2 < index ∧ index < prime ∧ witness ≡ index.factorial [MOD prime] := by
    rintro ⟨witness, offset, good, bound, low, below, direct | flipped⟩
    · exact ⟨witness, offset, good, bound, low, by omega, direct⟩
    · exact ⟨witness, prime - 1 - offset, good, bound, by omega, by omega, residueFromProduct primality (by omega) flipped⟩
  by_cases short : ∃ witness offset : ℕ, witness.Prime ∧ witness < prime ∧ 2 < offset ∧ offset ≤ 16 ∧
      (witness ≡ offset.factorial [MOD prime] ∨ (witness : ZMod prime) * offset.factorial = (-1 : ZMod prime) ^ (offset + 1))
  · obtain ⟨witness, offset, good, bound, low, top, either⟩ := short
    exact dispatch ⟨witness, offset, good, bound, low, by omega, either⟩
  have finish : (∃ witness offset : ℕ, witness.Prime ∧ witness < prime ∧ 16 < offset ∧ offset < half ∧
      (witness ≡ offset.factorial [MOD prime] ∨ (witness : ZMod prime) * offset.factorial = (-1 : ZMod prime) ^ (offset + 1))) →
      ∃ witness index : ℕ, witness.Prime ∧ witness < prime ∧ 2 < index ∧ index < prime ∧ witness ≡ index.factorial [MOD prime] := by
    rintro ⟨witness, offset, good, bound, low, top, either⟩
    exact dispatch ⟨witness, offset, good, bound, by omega, top, either⟩
  by_cases first : prime % 4 = 1
  · have oddPower : Odd (half + 1) := ⟨half / 2, by omega⟩
    rw [oddPower.neg_one_pow] at central
    exact finish (lower prime primality (by omega) first excludes safe middle central short)
  · letI : Fact prime.Prime := ⟨primality⟩
    have second : prime % 4 = 3 := by omega
    have evenPower : Even (half + 1) := ⟨(half + 1) / 2, by omega⟩
    rw [evenPower.neg_one_pow] at central
    have roots : (half.factorial : ZMod prime) = 1 ∨ (half.factorial : ZMod prime) = -1 := by
      have product : ((half.factorial : ZMod prime) - 1) * ((half.factorial : ZMod prime) + 1) = 0 := by
        linear_combination central
      rcases mul_eq_zero.mp product with positive | negative
      · exact Or.inl (by linear_combination positive)
      · exact Or.inr (by linear_combination negative)
    have halfPos : 0 < half := by omega
    have factor : (half : ZMod prime) * ((half - 1).factorial : ZMod prime) = half.factorial := by
      conv_rhs => rw [show half = (half - 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      rw [show half - 1 + 1 = half by omega]
    have previous : ((half - 1).factorial : ZMod prime) = -2 * (half.factorial : ZMod prime) := by
      linear_combination ((half - 1).factorial : ZMod prime) * twice - 2 * factor
    rcases roots with one | negative
    · by_cases twin : (prime - 2).Prime
      · have vanishes : ((prime - 2 : ℕ) : ZMod prime) + 2 = 0 := by
          rw [← Nat.cast_ofNat (R := ZMod prime) (n := 2), ← Nat.cast_add, show prime - 2 + 2 = prime by omega, ZMod.natCast_self]
        refine ⟨prime - 2, half - 1, twin, by omega, by omega, by omega, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
        rw [previous, one, mul_one]; linear_combination vanishes
      · exact finish (upper prime primality (by omega) second excludes safe twin one short)
    · refine ⟨2, half - 1, Nat.prime_two, by omega, by omega, by omega, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
      rw [previous, negative]; norm_num

end OMA.R_mse_1838931_R1_H2_R2
