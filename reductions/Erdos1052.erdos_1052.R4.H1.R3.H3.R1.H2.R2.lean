import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1

/-!
Each distinct odd prime divisor supplies an even factor in the unitary
divisor product. Meanwhile the final term of a chain of length k is one
modulo two to the k. This gives a local obstruction involving a single
simple prime divisor and the two-part of the unitary divisor sum.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H2_R2

-- Count even factors in the unitary divisor product over distinct odd primes.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p ∈ S, p ≠ 2 ∧ p ∈ n.primeFactors) → 2 ^ S.card ∣ 2 * n

-- Uniform local bound on the common two-part at a simple prime in class one.
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ p t : ℕ,
    n.factorization p = 1 → p % 3 = 1 →
    2 ^ t ∣ 2 * n → 2 ^ t ∣ p - 1 → t ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1.H2 := by
  rintro hcount ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro n hn b k hb chain
  let f := fun i : ℕ => 2 ^ i * (b - 1) + 1
  have mono : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro i
    dsimp [f]
    rw [pow_succ]
    have hpos : 0 < 2 ^ i * (b - 1) := Nat.mul_pos (by positivity) (by omega)
    nlinarith
  let S := (Finset.range k).image f
  have size : S.card = k := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ mono.injective, Finset.card_range]
  have members : ∀ p ∈ S, p ≠ 2 ∧ p ∈ n.primeFactors := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have hik := Finset.mem_range.mp hi
    obtain ⟨he, hr⟩ := chain i (by omega)
    change n.factorization (f i) = 1 at he
    change f i % 3 = 1 at hr
    refine ⟨by omega, ?_⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, he]
    decide
  have hd := hcount n hn S members
  rw [size] at hd
  obtain ⟨he, hr⟩ := chain k le_rfl
  apply hC n hn (f k) k he hr hd
  exact ⟨b - 1, by simp [f]⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H2_R2
