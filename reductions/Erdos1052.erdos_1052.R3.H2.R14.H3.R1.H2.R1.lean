import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H2_R1

-- Fixed-component finiteness of Subbarao and Warren implies this bound.
def H1 : Prop :=
  ∀ k : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ k → padicValNat 2 n ≤ A

-- The largest prime admits a nontrivial odd order dividing the supplier exponent.
def H2 : Prop :=
  ∃ k : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → 3 ≤ r → r < P → Odd (n.factorization r) →
    let d := orderOf (-(r : ZMod P))
    1 < d → d ∣ n.factorization r → d ∣ P - 1 → n.primeFactors.card ≤ k

lemma supplier_order {P r e : ℕ} (hp : P.Prime) (hr : 0 < r) (hlt : r < P)
    (he : Odd e) (hd : P ∣ 1 + r ^ e) (hne : ¬ P ∣ 1 + r) :
    let d := orderOf (-(r : ZMod P))
    1 < d ∧ d ∣ e ∧ d ∣ P - 1 := by
  have : Fact P.Prime := ⟨hp⟩
  have hz : ((1 + r ^ e : ℕ) : ZMod P) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hz
  have hpow : (-(r : ZMod P)) ^ e = 1 := by
    rw [he.neg_pow]
    linear_combination -hz
  have hnonzero : (r : ZMod P) ≠ 0 := fun h =>
    hlt.not_ge (Nat.le_of_dvd hr ((ZMod.natCast_eq_zero_iff _ _).1 h))
  have hdiv := ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr hnonzero)
  have hpos := Nat.pos_of_dvd_of_pos hdiv (Nat.sub_pos_of_lt hp.one_lt)
  have hnotone : orderOf (-(r : ZMod P)) ≠ 1 := by
    intro h
    have hbase := pow_orderOf_eq_one (-(r : ZMod P))
    rw [h, pow_one] at hbase
    apply hne
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    linear_combination -hbase
  exact ⟨by omega, orderOf_dvd_iff_pow_eq_one.2 hpow, hdiv⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1.H2 := by
  intro h₁ h₂
  obtain ⟨k, hk⟩ := h₂
  obtain ⟨A, hA⟩ := h₁ k
  refine ⟨A, ?_⟩
  intro n P r hn a hP _ hmax hr hr3 hlt _ he hd hne _ _ _ _ _
  obtain ⟨hd₁, hde, hdP⟩ :=
    supplier_order (Nat.prime_of_mem_primeFactors hP) (by omega) hlt he hd hne
  exact hA n hn (hk n P r hn hP hmax hr hr3 hlt he hd₁ hde hdP)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H2_R1
