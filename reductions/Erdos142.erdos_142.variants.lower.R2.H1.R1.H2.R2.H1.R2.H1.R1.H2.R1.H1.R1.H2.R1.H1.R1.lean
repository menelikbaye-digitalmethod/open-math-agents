import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ),
    N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    ∃ r : Fin 12, N < 12 * ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ p.2 % 12 = r.val)).card

def H2 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 ≤ N*A.card → N^3 < A.card^4 →
    (∃ r₀ : Fin 12, N < 12 * ((A ×ˢ Icc 1 N).filter
      (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A ∧ p.2 % 12 = r₀.val)).card) →
    ∃ m : ℕ, 16^m*A.card ≤ K*N ∧ ∃ s : Fin m → ℕ, (∀ i, 0 < s i) ∧
      ∀ P : Finset (Finset ℕ), (∀ X ∈ P, X ⊆ A ∧ ∃ a d : ℕ, 0 < d ∧ d^2 ≤ N ∧
        X = {a, a+d, a+2*d} ∧ ∀ i t, d ≠ (2*t+1)*s i ∧ 2*d ≠ (2*t+1)*s i) →
        (∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y) →
        4*(P.biUnion id).card ≤ A.card

theorem prove_H1 : H1 := by
  intro N A hlt
  let E : Finset (ℕ × ℕ) :=
    (A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)
  let fib : Fin 12 → Finset (ℕ × ℕ) := fun r => E.filter (fun p => p.2 % 12 = r.val)
  have hsum : ∑ r : Fin 12, (fib r).card = E.card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun p : ℕ × ℕ => (⟨p.2 % 12, Nat.mod_lt _ (by decide)⟩ : Fin 12))
      (s := E) (t := (Finset.univ : Finset (Fin 12))) (fun _ _ => Finset.mem_univ _)
    rw [h]
    refine Finset.sum_congr rfl (fun r _ => congrArg Finset.card ?_)
    ext p
    simp [fib, Fin.ext_iff]
  by_contra! hle
  have hsum_le : ∑ r : Fin 12, 12 * (fib r).card ≤ ∑ _r : Fin 12, N := by
    refine Finset.sum_le_sum (fun r _ => ?_)
    have hfib_eq : fib r = (A ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ p.2 % 12 = r.val) := by
      ext p
      simp [fib, E, and_assoc]
    rw [hfib_eq]
    exact hle r
  rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum_le
  change N < E.card at hlt
  omega

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro hH1 hH2
  rcases hH2 with ⟨K, hstep⟩
  refine ⟨K, fun N A hN hsub hfree hflat htrip hsum h4 => ?_⟩
  exact hstep N A hN hsub hfree hflat htrip hsum h4 (hH1 N A htrip)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
