import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1

/-! Cofactor sieve for the exceptional rows of the Erdős 396 progression. -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2

open Finset

private lemma locate_product {M t i : ℕ} (hi : i + 1 < M) :
    let x := M * (t + 1) - 1 - i
    x / M = t ∧ M - 1 - x % M = i := by
  have hr : M - 1 - i < M := by omega
  have hx : M * (t + 1) - 1 - i = M - 1 - i + M * t := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  dsimp only
  rw [hx, Nat.add_mul_div_left _ _ (by omega : 0 < M), Nat.div_eq_of_lt hr,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  omega

/-- Kummer's criterion applied to the cofactor. -/
def H1 : Prop :=
  ∀ q p : ℕ, p.Prime → p ∣ q.centralBinom →
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (q % p ^ j)

/-- Sieve in order of cofactor. For fixed q the primes to discard are read from
one binomial coefficient. Each product x = p*q hits at most one row, x/M,
and its distance from the end of that row determines the shift. Taking the
union after projection counts a row only once even if several shifts fail. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ,
      let hits := (Icc 1 (M * T / (B + 1))).biUnion fun q =>
        (((Ioc B ((M * T - 1) / q)).filter fun p =>
          let i := M - 1 - (p * q) % M
          p.Prime ∧ i ≤ k ∧ 2 * i < p ∧ ¬ p ∣ q.centralBinom).image
            fun p => p * q / M)
      hits.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro hcarry hsieve k
  obtain ⟨B, hB, hkB, h⟩ := hsieve k
  refine ⟨B, hB, hkB, fun M hM hsm => ?_⟩
  obtain ⟨T, hT⟩ := h M hM hsm
  extract_lets hits at hT
  refine ⟨T, hits, ?_, hT, ?_⟩
  · intro t ht
    obtain ⟨q, hq, hp⟩ := mem_biUnion.mp ht
    obtain ⟨p, hprime, heq⟩ := mem_image.mp hp
    rw [← heq]
    have hqpos := (mem_Icc.mp hq).1
    have hple := (mem_Ioc.mp (mem_filter.mp hprime).1).2
    have hprod := (Nat.le_div_iff_mul_le hqpos).mp hple
    have hTpos : 0 < T := by omega
    have hMT : 0 < M * T := Nat.mul_pos (by omega) hTpos
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < M)).mpr
    rw [Nat.mul_comm T M]
    omega
  · intro t ht hnot p hp hBp i hi hdvd
    by_cases hpi : p ≤ 2 * i
    · exact Or.inl hpi
    right
    let x := M * (t + 1) - 1 - i
    let q := x / p
    apply hcarry q p hp
    by_contra hbad
    apply hnot
    have hmul : p * q = x := Nat.mul_div_cancel' hdvd
    have hrow := locate_product (t := t) (show i + 1 < M by omega)
    change x / M = t ∧ M - 1 - x % M = i at hrow
    have hlo : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hhi := Nat.mul_le_mul_left M (show t + 1 ≤ T by omega)
    have hx : 0 < x ∧ x < M * T := by
      unfold x
      omega
    have hq : 0 < q := by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at hmul
      omega
    have hqle : q ≤ M * T / (B + 1) := by
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      calc
        q * (B + 1) ≤ q * p := Nat.mul_le_mul_left _ hBp
        _ = x := (Nat.mul_comm _ _).trans hmul
        _ ≤ M * T := hx.2.le
    apply mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨hq, hqle⟩, ?_⟩
    apply mem_image.mpr ⟨p, ?_, by rw [hmul, hrow.1]⟩
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨hBp, (Nat.le_div_iff_mul_le hq).mpr ?_⟩, ?_⟩
    · omega
    · dsimp only
      rw [hmul, hrow.2]
      exact ⟨hp, hi, by omega, hbad⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2
