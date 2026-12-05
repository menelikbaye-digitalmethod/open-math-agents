import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R2

/-! A prime cyclic counting criterion for the dyadic density bound. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R2_H1_R1

open Erdos142

/-- A dense subset of a large prime cycle has many progression parameters,
including the constant progressions. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ B : ℕ, ∀ d p : ℕ, (p + 1).Prime →
    2 ^ ((d + B) ^ B) ≤ p + 1 → ∀ A : Finset (ZMod (p + 1)), p + 1 < A.card * 2 ^ d →
    p + 1 < ((Finset.univ : Finset (ZMod (p + 1) × ZMod (p + 1))).filter
      (fun q => ∀ i : Fin k, q.1 + (i.val : ZMod (p + 1)) * q.2 ∈ A)).card

/-- Embed an extremal interval set in a prime cycle of size between twice
and four times the interval length. Its progression count is diagonal. -/
def H2 : Prop :=
  ∀ k N : ℕ, 3 ≤ k → 0 < N → ∃ p : ℕ, (p + 1).Prime ∧ 2 * N ≤ p + 1 ∧ p + 1 ≤ 4 * N ∧
    ∃ A : Finset (ZMod (p + 1)), A.card = r k N ∧
      ((Finset.univ : Finset (ZMod (p + 1) × ZMod (p + 1))).filter
        (fun q => ∀ i : Fin k, q.1 + (i.val : ZMod (p + 1)) * q.2 ∈ A)).card ≤ p + 1

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R2.H1 := by
  intro count embed k hk
  obtain ⟨B, hB⟩ := count k hk
  refine ⟨B + 2, fun d t ht => ?_⟩
  obtain ⟨p, hp, hlo, hhi, A, hcard, hcount⟩ := embed k (2 ^ t) hk (by positivity)
  by_contra! hd
  have hbase : d + 2 + B = d + (B + 2) := by omega
  have he : (d + 2 + B) ^ B ≤ t := by
    rw [hbase]
    exact le_trans (Nat.pow_le_pow_right (by omega) (by omega : B ≤ B + 2)) ht
  have hs : 2 ^ ((d + 2 + B) ^ B) ≤ p + 1 :=
    le_trans (Nat.pow_le_pow_right (by decide) he) (by omega)
  have ha : p + 1 < A.card * 2 ^ (d + 2) := by
    rw [hcard, pow_add, ← Nat.mul_assoc]
    norm_num
    omega
  exact (Nat.not_lt_of_ge hcount) (hB (d + 2) p hp hs A ha)

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R2_H1_R1
