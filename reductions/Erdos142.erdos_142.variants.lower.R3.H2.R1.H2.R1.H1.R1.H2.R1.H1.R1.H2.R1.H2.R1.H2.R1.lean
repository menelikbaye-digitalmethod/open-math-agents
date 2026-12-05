import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Dense and low-mean cases for a scored positive-rank interval patch. The prime-block argument and underlying progression mathematics are due to OpenAI. Thomas Fredrickson with Codex supplied the port and registry specialization. -/
open Real MvPolynomial Set
open scoped NNReal BigOperators
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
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
  let ok := fun (N : ℕ) (f : ℕ → ℝ) =>
    (∀ i < N, f i ∈ Icc 0 1) ∧
    ¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < N ∧ f (u+j*v) ≠ 0
  let result := fun (N : ℕ) (f : ℕ → ℝ) (x b : ℝ) (D : ℕ) =>
    ∃ (d M u v : ℕ) (g : ℕ → ℝ), patch d (x-d) g ∧ d ≤ D ∧
      0 < v ∧ (∀ i < M, u+v*i < N) ∧ exp (-x)*N ≤ M ∧
      exp (-x) ≤ 𝔼 i : Fin M, (f (u+v*i.val)-b)*g i.val
  ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 → ∀ E : ℕ, 3 ≤ E →
  ∀ (x a b : ℝ) (D : ℕ), 2 ≤ x → exp (-x) ≤ a → a ≤ b → b ≤ 1 →
    (∀ N f, Nat.Prime N → exp x ≤ N → ok N f → a ≤ 𝔼 i : Fin N, f i.val →
      result N f x b D) →
    ∀ (N : ℕ) f, exp ((2+x)^E) ≤ N → ok N f → ∀ r g, 0 < r → patch r (x-r) g →
      exp (-x) ≤ 𝔼 i : Fin N, (f i.val-a)*g i.val →
      (∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp ((x+2)^2) ∧ ∃ v : ℕ → ℝ, (∀ j < q, v j ∈ Icc 0 1) ∧ (𝔼 i : Fin N, |g i.val-v (i.val%q)|) ≤ exp (-x)/8) →
      result N f ((2+x)^E) ((1-τ)^(k-1)*b) (D+(k-2)*r)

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
  let ok := fun (N : ℕ) (f : ℕ → ℝ) =>
    (∀ i < N, f i ∈ Icc 0 1) ∧
    ¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < N ∧ f (u+j*v) ≠ 0
  let result := fun (N : ℕ) (f : ℕ → ℝ) (x b : ℝ) (D : ℕ) =>
    ∃ (d M u v : ℕ) (g : ℕ → ℝ), patch d (x-d) g ∧ d ≤ D ∧
      0 < v ∧ (∀ i < M, u+v*i < N) ∧ exp (-x)*N ≤ M ∧
      exp (-x) ≤ 𝔼 i : Fin M, (f (u+v*i.val)-b)*g i.val
  ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 → ∃ E : ℕ, 3 ≤ E ∧
  ∀ (x a b : ℝ) (D : ℕ), 2 ≤ x → exp (-x) ≤ a → a ≤ b → b ≤ 1 →
    (∀ N f, Nat.Prime N → exp x ≤ N → ok N f → a ≤ 𝔼 i : Fin N, f i.val →
      result N f x b D) →
    ∀ (N : ℕ) f, exp ((2+x)^E) ≤ N → ok N f → ∀ r g, 0 < r → patch r (x-r) g →
      exp (-x) ≤ 𝔼 i : Fin N, (f i.val-a)*g i.val →
      ¬ (∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp ((x+2)^2) ∧ ∃ v : ℕ → ℝ, (∀ j < q, v j ∈ Icc 0 1) ∧ (𝔼 i : Fin N, |g i.val-v (i.val%q)|) ≤ exp (-x)/8) →
      exp (-x)/2 ≤ (𝔼 i : Fin N, (f i.val-(𝔼 j : Fin N, f j.val))*g i.val) →
  let μ := 𝔼 i : Fin N, f i.val
  let c := 𝔼 i : Fin N, (f i.val-μ)*g i.val
  ∀ t ∈ Ioc (0:ℝ) 1,
    c ≤ (𝔼 i : Fin N, if t ≤ g i.val then f i.val-μ else 0) →
    c ≤ (1-μ)*(𝔼 i : Fin N, if t ≤ g i.val then (1:ℝ) else 0) →
    c ≤ μ*(𝔼 i : Fin N, if t ≤ g i.val then (0:ℝ) else 1) →
      result N f ((2+x)^E) ((1-τ)^(k-1)*b) (D+(k-2)*r)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  intro periodic aperiodic k hk patch ok result τ hτ ht
  obtain ⟨E,hE,handle⟩ := aperiodic k hk τ hτ ht
  refine ⟨E,hE,?_⟩
  intro x a b D hx ha hab hb absolute N f hN hf r g hr hg score corr μ c t ht' hcut hin hout
  by_cases near : (∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp ((x+2)^2) ∧ ∃ v : ℕ → ℝ, (∀ j < q, v j ∈ Icc 0 1) ∧ (𝔼 i : Fin N, |g i.val-v (i.val%q)|) ≤ exp (-x)/8)
  · exact periodic k hk τ hτ ht E hE x a b D hx ha hab hb absolute N f hN hf r g hr hg score near
  · exact handle x a b D hx ha hab hb absolute N f hN hf r g hr hg score near corr
      t ht' hcut hin hout

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
