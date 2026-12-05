import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1

/-- Bound the number of occupied order classes among the divisors of twice the exponent
which do not divide the exponent itself. -/
def H1 : Prop := by
  classical
  exact ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → Odd (n.factorization 2) →
    ((2 * n.factorization 2).divisors.filter fun d =>
      ¬ d ∣ n.factorization 2 ∧ ∃ p ∈ n.primeFactors,
        (p % 24 = 1 ∨ p % 24 = 19) ∧ 19 ≤ p ∧ n.factorization p = 1 ∧
        orderOf (2 : ZMod p) = d).card ≤ B

/-- Bound the number of simple prime factors in a single such order class. -/
def H2 : Prop := by
  classical
  exact ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → Odd (n.factorization 2) →
    ∀ d : ℕ, d ∣ 2 * n.factorization 2 → ¬ d ∣ n.factorization 2 →
      (n.primeFactors.filter fun p =>
        (p % 24 = 1 ∨ p % 24 = 19) ∧ 19 ≤ p ∧ n.factorization p = 1 ∧
        orderOf (2 : ZMod p) = d).card ≤ M

lemma seed_order {p a : ℕ} (hp : 2 < p) (h : p ∣ 1 + 2 ^ a) :
    orderOf (2 : ZMod p) ∣ 2 * a ∧ ¬ orderOf (2 : ZMod p) ∣ a := by
  have hz := (ZMod.natCast_eq_zero_iff (1 + 2 ^ a) p).mpr h
  push_cast at hz
  have hneg : (2 : ZMod p) ^ a = -1 := by linear_combination hz
  constructor
  · rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, hneg]
    ring
  · intro hd
    have he := orderOf_dvd_iff_pow_eq_one.mp hd
    have ht : (2 : ZMod p) = 0 := by linear_combination hz - he
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using ht)
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hp) hdiv

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1.H3 := by
  classical
  rintro ⟨B, hb⟩ ⟨M, hm⟩
  refine ⟨M * B, fun n hn ha => ?_⟩
  have hB := hb n hn ha
  refine le_trans (Finset.card_le_mul_card_image_of_maps_to
    (f := fun p : ℕ => orderOf (2 : ZMod p)) ?_ M ?_) (Nat.mul_le_mul_left M hB)
  · intro p hp
    obtain ⟨hpn, hr, h19, hs, hseed⟩ := Finset.mem_filter.mp hp
    obtain ⟨hd, hnd⟩ := seed_order (by omega : 2 < p) hseed
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, by have := ha.pos; omega⟩,
      hnd, p, hpn, hr, h19, hs, rfl⟩
  · intro d hd
    obtain ⟨hdiv, hnd, _⟩ := Finset.mem_filter.mp hd
    apply le_trans (Finset.card_le_card ?_) (hm n hn ha d (Nat.mem_divisors.mp hdiv).1 hnd)
    intro p hp
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpn, hr, h19, hsimp, _⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hpn, hr, h19, hsimp, he⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1
