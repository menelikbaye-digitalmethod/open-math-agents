import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1

/-! Group the simple prime components by the multiplicative order of two. -/
namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1

-- Count the occupied orders among the divisors of twice the exponent.
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 2 → Even (n.factorization 2) →
    let a := n.factorization 2
    let P := n.primeFactors.filter (fun p => p % 12 = 1 ∧ n.factorization p = 1)
    ((P.image (fun p => orderOf (2 : ZMod p))).filter
      (fun d => d ∣ 2 * a ∧ ¬ d ∣ a)).card ≤ K

-- Bound the number of simple prime components realizing a single admissible order.
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 2 → Even (n.factorization 2) →
    ∀ d : ℕ, d ∣ 2 * n.factorization 2 → ¬ d ∣ n.factorization 2 →
    (n.primeFactors.filter (fun p => p % 12 = 1 ∧ n.factorization p = 1 ∧
      orderOf (2 : ZMod p) = d)).card ≤ M

lemma seed_order_iff {a p : ℕ} (hp : p.Prime) (hlarge : 2 < p) :
    p ∣ 1 + 2 ^ a ↔ orderOf (2 : ZMod p) ∣ 2 * a ∧ ¬ orderOf (2 : ZMod p) ∣ a := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
    orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one, Nat.mul_comm 2 a, pow_mul,
    sq_eq_one_iff]
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hlarge) hd
  constructor
  · intro h
    refine ⟨Or.inr (by linear_combination h), ?_⟩
    intro he
    rw [he] at h
    exact htwo (by linear_combination h)
  · rintro ⟨h | h, hn⟩
    · exact (hn h).elim
    · rw [h]; simp

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1.H2 := by
  rintro ⟨K, hK⟩ ⟨M, hM⟩
  refine ⟨M * K, fun n hn ha he => ?_⟩
  let P := n.primeFactors.filter (fun p => p % 12 = 1 ∧ n.factorization p = 1)
  let ord := fun p : ℕ => orderOf (2 : ZMod p)
  let D := (P.image ord).filter (fun d => d ∣ 2 * n.factorization 2 ∧ ¬ d ∣ n.factorization 2)
  apply le_trans _ (Nat.mul_le_mul_left M (show D.card ≤ K from hK n hn ha he))
  apply Finset.card_le_mul_card_image_of_maps_to (f := ord)
  · intro p hp
    obtain ⟨hpn, hmod, hlarge, hs, _, hd⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ord
      (show p ∈ P from Finset.mem_filter.mpr ⟨hpn, hmod, hs⟩),
      (seed_order_iff (Nat.prime_of_mem_primeFactors hpn) (by omega)).mp hd⟩
  · intro d hd
    obtain ⟨_, hdvd, hndvd⟩ := Finset.mem_filter.mp hd
    apply le_trans _ (hM n hn ha he d hdvd hndvd)
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp, hord⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpn, hmod, _, hs, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpn, hmod, hs, hord⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1
