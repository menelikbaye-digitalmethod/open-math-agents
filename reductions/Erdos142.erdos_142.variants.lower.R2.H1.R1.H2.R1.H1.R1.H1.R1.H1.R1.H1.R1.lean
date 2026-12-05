import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @LordMike
-- Port of reductions/Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.lean by its author onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.

/-! OpenAI Progressions (3344da59991e), absolute CRT window and polynomial patch composition.
One-coordinate registry specialization by Thomas Fredrickson with Codex. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
open Real MvPolynomial Set
open scoped NNReal BigOperators

/-- A signed correlation with a polynomial patch localized by a representative window. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
  let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+2 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
  let window := fun (x : ℝ) (v : ℝ → ℝ) =>
    ∃ (c : ℝ) (L : ℝ≥0), (∀ t, 0 ≤ v t ∧ v t ≤ 1) ∧
      (∀ t, v t ≠ 0 → 0 < t ∧ t < 1 ∧ |t-c| < 1/4) ∧
      LipschitzWith L v ∧ (L:ℝ)+2 ≤ exp x
  ∃ (H : ℝ) (C : ℕ), 1 < H ∧ 1 ≤ C ∧ ∀ p ≥ (2:ℝ), ∀ a ≥ exp (-p),
    let x := (2+p)^C
    ∀ (N : ℕ) (f : ℕ → ℝ), N.Prime → exp x ≤ N →
      (∀ i < N, f i ∈ Icc 0 1) →
      (¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < N ∧ f (u+j*v) ≠ 0) →
      a ≤ 𝔼 i : Fin N, f i.val →
      ∃ (d : ℕ) (g : ℕ → ℝ) (v : ℝ → ℝ), d ≤ ⌊x⌋₊ ∧ patch d (x-d) g ∧ window x v ∧
        exp (-x) ≤ 𝔼 i : Fin N, (f i.val-H*a)*v ((i.val:ℝ)/N)*g i.val

/-- Encode the representative window as one extra triangular slot, with additive cost. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
  let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+2 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
  let window := fun (x : ℝ) (v : ℝ → ℝ) =>
    ∃ (c : ℝ) (L : ℝ≥0), (∀ t, 0 ≤ v t ∧ v t ≤ 1) ∧
      (∀ t, v t ≠ 0 → 0 < t ∧ t < 1 ∧ |t-c| < 1/4) ∧
      LipschitzWith L v ∧ (L:ℝ)+2 ≤ exp x
  ∀ (N d : ℕ) (x : ℝ) (g : ℕ → ℝ) (v : ℝ → ℝ), 0 < N →
    patch d (x-d) g → window x v → ∃ h : ℕ → ℝ,
      patch (1+d) ((2*x+1)-(1+d:ℕ)) h ∧ ∀ i < N, h i = v ((i:ℝ)/N)*g i

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro scored absorb k hk patch rule
  obtain ⟨H,C,hH,hC,windowed⟩ := scored k hk
  refine ⟨H,C+1,hH,by omega,?_⟩
  intro p hp a ha N f hprime hN hf hfree hmean
  let x := (2+p)^C
  let y := (2+p)^(C+1)
  have hx : 1 ≤ x := one_le_pow₀ (by linarith)
  have hxy : 2*x+1 ≤ y := by
    change 2*x+1 ≤ (2+p)^(C+1)
    rw [pow_succ]
    change 2*x+1 ≤ x*(2+p)
    nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ x by linarith)]
  obtain ⟨d,g,v,hd,hg,hv,hs⟩ := windowed p hp a ha N f hprime
    ((exp_le_exp.mpr (show x ≤ y by linarith)).trans hN) hf hfree hmean
  obtain ⟨h,hpatch,he⟩ := absorb k hk N d x g v hprime.pos hg hv
  obtain ⟨w,P,φ,L,hw,hwi,hP,hφ,hsup,hlip,hL,hv'⟩ := hpatch
  have hdim : (d:ℝ) ≤ x := (Nat.cast_le.mpr hd).trans (Nat.floor_le (by linarith))
  refine ⟨1+d,N,0,1,h,⟨w,P,φ,L,hw,hwi,hP,hφ,hsup,hlip,?_,hv'⟩,?_,by decide,?_,?_,?_⟩
  · exact (by linarith : (L:ℝ)+1 ≤ (L:ℝ)+2).trans (hL.trans (exp_le_exp.mpr (sub_le_sub_right hxy _)))
  · apply Nat.le_floor
    push_cast
    linarith
  · simpa
  · exact (mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (by linarith : -y ≤ 0)) (Nat.cast_nonneg N)).trans_eq (one_mul _)
  · apply ((exp_le_exp.mpr (by linarith : -y ≤ -x)).trans hs).trans_eq
    apply Finset.expect_congr rfl
    intro i _
    rw [he i.val i.isLt]
    simp only [one_mul,zero_add,mul_assoc]

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
