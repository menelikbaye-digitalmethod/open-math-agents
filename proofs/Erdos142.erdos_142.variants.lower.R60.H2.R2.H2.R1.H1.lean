import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1

/-!
# Pigeonhole for a colouring of [1, N]

Step H1 of reduction R60.H2.R2.H2.R1 of Erdős 142 (reduction by @bennybuoy): for N > 0 and a
colouring of ℕ with q colours, some colour class c has N ≤ q · |{x ∈ [1, N] : colour x = c}|.
Elementary.

Proof. the colour classes partition [1, N], so their sizes add up to N; if q times each class were
below N, summing over the q colours would give q N < q N.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1.H1 := by
  intro N q hN color
  have hq : 0 < q := Fin.pos (color 0)
  by_contra hcon
  push Not at hcon
  have hcard : (Finset.Icc 1 N).card
      = ∑ c : Fin q, ((Finset.Icc 1 N).filter fun x => color x = c).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ _)
  have hlt : ∑ c : Fin q, q * ((Finset.Icc 1 N).filter fun x => color x = c).card
      < ∑ _c : Fin q, N :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hq⟩⟩) (fun c _ => hcon c)
  rw [← Finset.mul_sum, ← hcard, Nat.card_Icc, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hlt
  grind
