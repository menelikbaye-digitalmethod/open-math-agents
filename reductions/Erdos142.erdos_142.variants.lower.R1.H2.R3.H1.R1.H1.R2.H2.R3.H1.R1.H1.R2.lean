import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R1
import Mathlib

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R1_H1_R2

def H1 : Prop :=
  ∀ (A : Finset ℕ) (r : ℕ), A.Nonempty →
    ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ r * A.card ^ 2 →
    ∃ s : ℕ, A.card ^ 2 ≤ r * ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card ^ 2

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N r s : ℕ, 2 ≤ r → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N : ℝ) → 2 * k < N →
      ∀ A : Finset ℕ, A ⊆ Finset.range N → A.Nonempty → N ≤ r * A.card →
        (∀ t M : ℕ, N ≤ 2 * r * M → r * (A ∩ Finset.Icc t (t + M)).card ≤ 2 * M) →
        ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ r * A.card ^ 2 →
        A.card ^ 2 ≤ r * ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card ^ 2 →
        A.card ^ 6 ≤ r *
          (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2 →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ i : Fin k, a + i.val * d ∈ A

theorem prove_H1 : H1 := by
  intro A r hne hsum
  classical
  let S : Finset ℕ := (A ×ˢ A).image (fun p => p.1 + p.2)
  have hS_ne : S.Nonempty := by
    rcases hne with ⟨a, ha⟩
    exact ⟨a + a, Finset.mem_image.mpr ⟨(a, a), Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩⟩
  have hsum_fib : ∑ s ∈ S, ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card = A.card ^ 2 := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.1 + p.2)
      (s := A ×ˢ A) (t := S) (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩),
      Finset.card_product, sq]
  have hex : ∃ s ∈ S, A.card ^ 2 ≤ S.card * ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card := by
    by_contra! h
    have hlt : ∑ s ∈ S, ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card * S.card <
        ∑ _s ∈ S, A.card ^ 2 := by
      refine Finset.sum_lt_sum_of_nonempty hS_ne (fun s hs => ?_)
      rw [mul_comm]
      exact h s hs
    have hsum_mul : ∑ s ∈ S, ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card * S.card =
        A.card ^ 2 * S.card := by
      rw [← Finset.sum_mul, hsum_fib]
    have hsum_const : ∑ _s ∈ S, A.card ^ 2 = S.card * A.card ^ 2 := by
      rw [Finset.sum_const, smul_eq_mul]
    linarith
  rcases hex with ⟨s, _hsS, hs⟩
  refine ⟨s, ?_⟩
  have hpos : 0 < A.card ^ 2 := pow_pos hne.card_pos 2
  have hsq : (A.card ^ 2) ^ 2 ≤
      r * A.card ^ 2 * ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card ^ 2 := by
    calc
      (A.card ^ 2) ^ 2 ≤ (S.card * ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card) ^ 2 :=
        Nat.pow_le_pow_left hs 2
      _ = S.card ^ 2 * ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card ^ 2 := by ring
      _ ≤ (r * A.card ^ 2) * ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card ^ 2 :=
        Nat.mul_le_mul_right _ hsum
  have hsq2 : A.card ^ 2 * A.card ^ 2 ≤
      A.card ^ 2 * (r * ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card ^ 2) := by
    calc
      A.card ^ 2 * A.card ^ 2 = (A.card ^ 2) ^ 2 := by ring
      _ ≤ r * A.card ^ 2 * ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card ^ 2 := hsq
      _ = A.card ^ 2 * (r * ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card ^ 2) := by ring
  exact Nat.le_of_mul_le_mul_left hsq2 hpos

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R1.H1 := by
  intro hH1 hH2 k hk
  rcases hH2 k hk with ⟨K, D, hK, hD, hstep⟩
  refine ⟨K, D, hK, hD, fun N r hr hlog h2k A hsub hne hcard hunif hsum hE => ?_⟩
  rcases hH1 A r hne hsum with ⟨s, hs⟩
  exact hstep N r s hr hlog h2k A hsub hne hcard hunif hsum hs hE

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R1_H1_R2
