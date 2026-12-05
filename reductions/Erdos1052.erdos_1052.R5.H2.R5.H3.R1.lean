import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R5

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R5_H3_R1

-- Remove the full prime-power component from the unitary divisor sum.
def H1 : Prop :=
  ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n → P ∈ n.primeFactors →
    let x := P ^ n.factorization P
    let m := n / x
    (1 + x) * (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) = 2 * n

-- A cofactor of this special shape has unitary divisor sum only 2k below twice itself.
-- Since x is odd, the entire two-adic valuation comes from the cofactor.
def H2 : Prop :=
  ∃ A : ℕ, ∀ P e k : ℕ, P.Prime → P ≠ 2 → 0 < e → 0 < k →
    let x := P ^ e
    let m := k * (1 + x)
    ¬ P ∣ m →
    (∀ q ∈ m.primeFactors, q < P) →
    (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) = 2 * k * x →
    max A 1 < padicValNat 2 (m * x) → P ≤ 2 * padicValNat 2 (m * x)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R5.H3 := by
  intro hsum ⟨A, hbound⟩
  refine ⟨A, ?_⟩
  intro n P hn ha hP hodd hmax hdiv _
  let x := P ^ n.factorization P
  let m := n / x
  have hp := Nat.prime_of_mem_primeFactors hP
  have he := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hP)
  have hmx : m * x = n := Nat.div_mul_cancel (Nat.ordProj_dvd n P)
  have hfree : ¬ P ∣ m := Nat.not_dvd_ordCompl hp hn.2.ne'
  obtain ⟨k, hk⟩ := hdiv
  have hm : m = k * (1 + x) := hk.trans (Nat.mul_comm _ _)
  have hkpos : 0 < k := by
    by_contra! hz
    have : k = 0 := by omega
    simp [hm, this] at hmx
    exact hn.2.ne' hmx.symm
  have hsmall : ∀ q ∈ m.primeFactors, q < P := by
    intro q hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    have hqn : q ∣ n := hmx ▸ dvd_mul_of_dvd_left hd x
    have hle := hmax q (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hq, hqn, hn.2.ne'⟩)
    exact lt_of_le_of_ne hle (fun eq => hfree (eq ▸ hd))
  have hs := hsum n P hn hP
  change (1 + x) * _ = 2 * n at hs
  have hc : (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) = 2 * k * x := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 1 + x)
    calc
      _ = 2 * n := hs
      _ = (1 + x) * (2 * k * x) := by rw [← hmx, hm]; ring
  rw [← hmx] at ha ⊢
  rw [hm] at hfree hsmall hc ha ⊢
  exact hbound P _ k hp hodd he hkpos hfree hsmall hc ha

end OMA.R_Erdos1052_erdos_1052_R5_H2_R5_H3_R1
