import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2
import Mathlib

/-!
H1 is the finite colour-class sum bound: if every class of a q-colouring
of ZMod m has size at most D, then m<=q*D. H2 retains a cyclic density
bound for every progression length at least five. A colouring with no
monochromatic progression has progression-free colour classes. Sum their
density bounds using H1 and cancel the positive ambient prime to obtain
the Ramsey bound. The H1 proof reuses our four-term colour-class argument.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2

open Real Finset

def H1 : Prop :=
  ∀ (m q : ℕ) [NeZero m], ∀ g : ZMod m → ℕ, (∀ u, g u < q) → ∀ D : ℝ,
    (∀ t < q, (((Finset.univ.filter (fun u : ZMod m => g u = t)).card : ℕ) : ℝ) ≤ D) →
    (m : ℝ) ≤ (q : ℝ) * D

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ p : ℕ, p.Prime → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    (E.card : ℝ) ≤ C * (p : ℝ) / Real.exp (c * Real.log (p : ℝ) ^ ε)

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2.H2 := by
  classical
  intro hsum hbound k hk
  obtain ⟨C, c, ε, hC, hc, hε, hb⟩ := hbound k hk
  refine ⟨C, c, ε, hC, hc, hε, ?_⟩
  intro p q hp g hg hfree
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hclasses : ∀ t < q,
      (((Finset.univ.filter (fun u : ZMod p => g u = t)).card : ℕ) : ℝ) ≤
        C * (p : ℝ) / Real.exp (c * Real.log (p : ℝ) ^ ε) := by
    intro t ht
    apply hb p hp
    rintro ⟨a, d, hd, hm⟩
    have h0 : g a = t := by
      simpa using (Finset.mem_filter.mp (hm 0 (by omega))).2
    apply hfree
    exact ⟨a, d, hd, fun i hi => ((Finset.mem_filter.mp (hm i hi)).2).trans h0.symm⟩
  have hsize := hsum p q g hg _ hclasses
  have he : 0 < Real.exp (c * Real.log (p : ℝ) ^ ε) := Real.exp_pos _
  have hm : (p : ℝ) * Real.exp (c * Real.log (p : ℝ) ^ ε) ≤
      (q : ℝ) * (C * (p : ℝ)) := by
    apply (le_div_iff₀ he).mp
    simpa only [mul_div_assoc] using hsize
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  apply (mul_le_mul_iff_right₀ hpR).mp
  calc
    (p : ℝ) * Real.exp (c * Real.log (p : ℝ) ^ ε) ≤
        (q : ℝ) * (C * (p : ℝ)) := hm
    _ = (p : ℝ) * (C * (q : ℝ)) := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2
