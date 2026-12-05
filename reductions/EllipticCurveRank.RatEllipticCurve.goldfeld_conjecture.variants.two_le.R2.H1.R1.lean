import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R2
import Mathlib

open EllipticCurveRank Filter WeierstrassCurve
open scoped Topology Classical

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R2_H1_R1

-- goldfeld:Theorem 1.2 and Lemma 14.1: signed squarefree corank-0 count.
def H1 : Prop := ∀ E : RatEllipticCurve, Tendsto (fun H : ℕ ↦
    ({d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ (let W := E.quadraticTwist d
        Module.finrank ℤ W.Point + Nat.log 2 (Nat.card {x : W.tateShafarevich //
          (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : W.tateShafarevich, (2 ^ j : ℕ) • y = x})) = 0}.ncard : ℝ) /
    {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d}.ncard) atTop (𝓝 (1 / 2))

-- goldfeld:Theorem 1.2 and Lemma 14.1: signed squarefree corank-1 count.
def H2 : Prop := ∀ E : RatEllipticCurve, Tendsto (fun H : ℕ ↦
    ({d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ (let W := E.quadraticTwist d
        Module.finrank ℤ W.Point + Nat.log 2 (Nat.card {x : W.tateShafarevich //
          (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : W.tateShafarevich, (2 ^ j : ℕ) • y = x})) = 1}.ncard : ℝ) /
    {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d}.ncard) atTop (𝓝 (1 / 2))
theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R2.H1 := by
  intro h0 h1 E
  let c (d : ℤ) := let W := E.quadraticTwist d
    Module.finrank ℤ W.Point + Nat.log 2 (Nat.card {x : W.tateShafarevich //
      (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : W.tateShafarevich, (2 ^ j : ℕ) • y = x})
  let U (H : ℕ) := {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d}
  let A (r H : ℕ) := {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ c d = r}
  let N (H : ℕ) := {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ 2 ≤ E.twistRank d}
  have hf (H : ℕ) : (U H).Finite := (Set.finite_Icc (-(H:ℤ)) H).subset fun _ h ↦ abs_le.mp h.1.2
  have hc (d : ℤ) : E.twistRank d ≤ c d := Nat.le_add_right _ _
  have hcount (H : ℕ) : (N H).ncard + ((A 0 H).ncard + (A 1 H).ncard) ≤ (U H).ncard := by
    have a (r : ℕ) : A r H ⊆ U H := fun _ h ↦ ⟨h.1, h.2.1⟩
    have b : N H ⊆ U H := fun _ h ↦ ⟨h.1, h.2.1⟩
    have dis : Disjoint (A 0 H) (A 1 H) := Set.disjoint_left.mpr fun _ x y ↦ Nat.zero_ne_one (x.2.2.symm.trans y.2.2)
    have nd : Disjoint (N H) (A 0 H ∪ A 1 H) := by
      refine Set.disjoint_left.mpr ?_
      intro d hn ha
      have low := hn.2.2.trans (hc d)
      rcases ha with z | o
      · rw [z.2.2] at low
        omega
      · rw [o.2.2] at low
        omega
    rw [← Set.ncard_union_eq dis ((hf H).subset (a 0)) ((hf H).subset (a 1)),
      ← Set.ncard_union_eq nd ((hf H).subset b) ((hf H).subset (Set.union_subset (a 0) (a 1)))]
    exact Set.ncard_le_ncard (Set.union_subset b (Set.union_subset (a 0) (a 1))) (hf H)
  have hz : Tendsto (fun H : ℕ ↦ ((A 0 H).ncard : ℝ) / (U H).ncard) atTop (𝓝 (1/2)) := h0 E
  have ho : Tendsto (fun H : ℕ ↦ ((A 1 H).ncard : ℝ) / (U H).ncard) atTop (𝓝 (1/2)) := h1 E
  have upper : Tendsto (fun H : ℕ ↦ 1 - (((A 0 H).ncard : ℝ) / (U H).ncard + (A 1 H).ncard / (U H).ncard))
      atTop (𝓝 0) := by convert (tendsto_const_nhds (x := (1:ℝ))).sub (hz.add ho) using 1 <;> norm_num
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall fun H ↦ div_nonneg (Nat.cast_nonneg _) (by positivity)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with H hH
    have hOne : (1:ℤ) ∈ U H := ⟨⟨one_ne_zero, by simpa using (show (1:ℤ) ≤ H by exact_mod_cast hH)⟩, squarefree_one⟩
    have hp : (0:ℝ) < (U H).ncard := by exact_mod_cast (Set.ncard_pos (hf H)).mpr ⟨1,hOne⟩
    have hu : (U H).ncard ≤ 2*H :=
      (Set.ncard_le_ncard (fun _ h ↦ h.1 : U H ⊆ RatEllipticCurve.twistIndexLE H)
        (OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R2.index_finite H)).trans_eq (RatEllipticCurve.ncard_twistIndexLE H)
    change ((N H).ncard : ℝ) / (2*H) ≤ _
    apply le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp (by exact_mod_cast hu))
    rw [le_sub_iff_add_le, ← add_div, ← add_div, div_le_iff₀ hp, one_mul]
    exact_mod_cast hcount H

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R2_H1_R1
