import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R1
import Mathlib

/-!
H1 is the exact natural-ceiling criterion for a real lower bound on a
natural number. H2 uses the resulting integer threshold for the input
scale condition. Main applies H1 inside the original quantifiers and rules.
All other assumptions, constants, patch data, progression conditions and
gain conclusions are preserved. The polynomial-patch core remains open.
Original ceiling proof of weed1231 from PR 104909 reused with credit.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R1_H2_R2
open Real Filter MvPolynomial Set
open scoped NNReal BigOperators Topology Classical

def H1 : Prop :=
  ∀ (n : ℕ) (x : ℝ), x ≤ (n : ℝ) ↔ ⌈x⌉₊ ≤ n

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
  let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+1 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
  let rule := fun (x a b : ℝ) (D : ℕ) (pr : ℕ → Prop) =>
    ∀ (N : ℕ) (f : ℕ → ℝ), pr N → ⌈exp x⌉₊ ≤ N →
    (∀ i < N, f i ∈ Icc 0 1) →
    (¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < N ∧ f (u+j*v) ≠ 0) →
    a ≤ 𝔼 i : Fin N, f i.val → ∃ (d M u v : ℕ) (g : ℕ → ℝ),
      patch d (x-d) g ∧ d ≤ D ∧ 0 < v ∧ (∀ i < M, u+v*i < N) ∧
      exp (-x)*N ≤ M ∧ exp (-x) ≤ 𝔼 i : Fin M, (f (u+v*i.val)-b)*g i.val
  ∀ H > (1:ℝ), ∃ κ : ℝ, ∃ E : ℕ, 0 < κ ∧ κ < 1 ∧ 1 ≤ κ^2*H ∧ 2 ≤ E ∧
  ∀ (x a G : ℝ) (d : ℕ), 2 ≤ x → exp (-x) ≤ a → 1 < G → G^2*a ≤ 1 →
    rule x a (G*a) d Nat.Prime → rule x (G*a) (G^2*a) d Nat.Prime →
    rule ((2+x)^E) a (κ*G^2*a) ((k-1)*d) Nat.Prime

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R1.H2 := by
  intro rounding core
  unfold H1 at rounding
  unfold H2 at core
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R1.H2
  simpa only [← rounding] using core

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R1_H2_R2
