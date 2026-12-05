import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! OpenAI’s uniqueness argument for triangular integer slots, specialized to the periodized registry kernel by Thomas Fredrickson with Codex. R3 by @mucoucah. -/
open Real Set

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro d P φ hφ hsupport
  let res := fun (z : Fin d → ℤ) i => (z i : ℝ)-P i (fun j => z (j.castLE i.isLt.le))
  change (∑' z, φ (res z)) ∈ Icc 0 1
  by_cases hit : ∃ b, φ (res b) ≠ 0
  · obtain ⟨b,hb⟩ := hit
    have unique (c : Fin d → ℤ) (hc : φ (res c) ≠ 0) : c = b := by
      have hall (n : ℕ) : ∀ i : Fin d, i.val = n → c i = b i := by
        induction n using Nat.strong_induction_on with
        | h n ih =>
          intro i hi
          have hprefix : (fun j : Fin i.val => c (j.castLE i.isLt.le)) =
              (fun j => b (j.castLE i.isLt.le)) := by
            funext j
            exact ih j.val (hi ▸ j.isLt) _ rfl
          have heq : ((c i-b i : ℤ):ℝ) = res c i-res b i := by
            dsimp only [res]; rw [hprefix,Int.cast_sub]; ring
          have hgap : |((c i-b i:ℤ):ℝ)| < 1 := by
            rw [heq]
            exact (abs_sub _ _).trans_lt ((add_le_add (hsupport _ hc i) (hsupport _ hb i)).trans_lt (by norm_num))
          have hl : (-1:ℤ) < c i-b i := by exact_mod_cast (abs_lt.mp hgap).1
          have hr : c i-b i < (1:ℤ) := by exact_mod_cast (abs_lt.mp hgap).2
          omega
      exact funext fun i => hall i.val i rfl
    rw [tsum_eq_single b (fun c hc => by by_contra hz; exact hc (unique c hz))]
    exact hφ _
  · have zero : ∀ z, φ (res z) = 0 := by simpa using hit
    simp only [zero,tsum_zero]
    exact ⟨le_rfl,zero_le_one⟩
