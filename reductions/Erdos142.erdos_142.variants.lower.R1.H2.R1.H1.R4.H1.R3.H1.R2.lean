import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H1_R3
import Mathlib
/-
CREDIT: the route and the mathematics are OpenAI's, openai/math @3344da59991ed94f9ba711217b29c1d760badfa6
(Apache-2.0), paper Quasipolynomial Bounds for Arithmetic Progressions (2026). H1 restates the
initial relative absolute rule (exists_initial_relative_absolute_rule) and H2 the uniform relative
lifting (RelativePatchPowerInductionRule), both specialised to prime boxes Fin n and Fin m. main
follows exists_subquadratic_patch_source_of_uniform_relative_lifting
(lean/OAI/Combinatorics/Progressions/Patches/UniformRelativePatchSource.lean and
RelativePatchAmplification.lean): amplify, iterate the low density rule, apply the lifting to the
constant patch on the interval. The glue was rewritten here without structures for Lean 4.33.1
(no code copied from other contestants). Statement of the target: @YevhenDiachenko0 (PR 36701).
Same statement as Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1, where this split is #50154. It competes with
the open R1 reduction of this node by @LordMike (#49052, a port of thomasfredrickson #43517) and splits differently.
-/

open Finset Real MvPolynomial
open scoped BigOperators NNReal

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H1_R3_H1_R2


/-- Initial absolute rule. -/
def H1 : Prop :=
  ∀ k n : ℕ, 4 ≤ k → 0 < n → ∃ C : ℕ, 2 ≤ C ∧ ∃ ξ : ℝ, 0 < ξ ∧ ∀ p a : ℝ, 2 ≤ p → exp (-p) ≤ a →
  ∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) →
  (∀ i, exp ((p + 2) ^ (C + 1)) ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ,
  (∀ x ∈ Fintype.piFinset fun i => Ico (0 : ℤ) (N i), f x ∈ Set.Icc 0 1) →
  (∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0) →
  a ≤ 𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)), f x →
  let c := (p + 2) ^ (C + 1)
  ∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ)
    (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-c) * N i ≤ l i) ∧
    (∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
    (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ ∧
    d ≤ ⌊(p + 2) ^ C⌋₊ ∧ d + log (1 + L) ≤ c ∧
    exp (-c) ≤ 𝔼 x : (i : Fin n) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - (1 + ξ) * a) *
      ∑' b : Fin d → ℤ, φ fun i => b i - aeval (Sum.elim (fun j => (x j : ℝ))
        fun j => (b (j.castLE i.2.le) : ℝ)) (P i)

/-- Uniform relative lifting. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ n > 0, ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 → ∃ E : ℕ, 2 ≤ E ∧
  let B := fun (m : ℕ) (N : Fin m → ℕ) => Fintype.piFinset fun i => Ico (0 : ℤ) (N i)
  let T := fun m d : ℕ => (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ
  let V := fun (m d : ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (t : Fin m → ℝ) =>
    ∑' b : Fin d → ℤ, φ fun i => b i - aeval (Sum.elim t fun j => (b (j.castLE i.2.le) : ℝ)) (P i)
  let G := fun (m d : ℕ) (w : Fin d → ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0) =>
    (∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
    (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ
  let F := fun (m : ℕ) (N : Fin m → ℕ) (f : (Fin m → ℤ) → ℝ) => (∀ x ∈ B m N, f x ∈ Set.Icc 0 1) ∧
    ∀ u v : Fin m → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0
  let S := fun (m : ℕ) (N : Fin m → ℕ) (f : (Fin m → ℤ) → ℝ) (Λ : ℝ) (D : ℕ) (c : ℝ) =>
    ∃ q > 0, ∃ (u l : Fin m → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
      (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-c) * N i ≤ l i) ∧ G m d w P φ L ∧ d ≤ D ∧
      d + log (1 + L) ≤ c ∧ exp (-c) ≤ 𝔼 x : (i : Fin m) → Fin (l i),
        (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) * V m d P φ fun i => ((x i : ℕ) : ℝ)
  ∀ (p a Λ : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 →
  (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) →
    (∀ i, exp p ≤ N i) → ∀ f, F n N f → a ≤ 𝔼 x ∈ B n N, f x → S n N f Λ D p) →
  ∀ m : ℕ, 0 < m → (m : ℝ) ≤ p → ∀ N : Fin m → ℕ, (∀ i, exp ((p + 2) ^ E) ≤ N i) → ∀ f, F m N f →
  ∀ d w P φ L, G m d w P φ L → d + log (1 + L) ≤ p →
  exp (-p) ≤ 𝔼 x ∈ B m N, (f x - a) * V m d P φ (fun i => (x i : ℝ)) →
  S m N f ((1 - τ) ^ (k - 1) * Λ) (D + (k - 2) * d) ((p + 2) ^ E)

theorem sc_mono {s m D D' : ℕ} {N₀ : Fin m → ℕ} {f₀ : (Fin m → ℤ) → ℝ} {Λ₀ c₀ c₁ : ℝ}
    (h : (∃ q₈ > 0, ∃ (u₈ l₈ : Fin m → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin m ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₀ i₈) ∧ (∀ i₈, exp (-c₀) * N₀ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ s) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ D ∧ d₈ + log (1 + L₈) ≤ c₀ ∧ exp (-c₀) ≤ 𝔼 x₈ : (i₈ : Fin m) → Fin (l₈ i₈), (f₀ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - Λ₀) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈)))) (hD : D ≤ D') (hc : c₀ ≤ c₁) : (∃ q₈ > 0, ∃ (u₈ l₈ : Fin m → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin m ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₀ i₈) ∧ (∀ i₈, exp (-c₁) * N₀ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ s) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ D' ∧ d₈ + log (1 + L₈) ≤ c₁ ∧ exp (-c₁) ≤ 𝔼 x₈ : (i₈ : Fin m) → Fin (l₈ i₈), (f₀ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - Λ₀) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈))) := by
  obtain ⟨q, hq, u, l, d, w, P, φ, L, h1, h2, hg, h3, h4, h5⟩ := h
  have he : exp (-c₁) ≤ exp (-c₀) := exp_le_exp.mpr (by linarith)
  exact ⟨q, hq, u, l, d, w, P, φ, L, h1, fun i => (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans (h2 i),
    hg, h3.trans hD, h4.trans hc, he.trans h5⟩

theorem abs_mono {k n D : ℕ} {p₀ p₁ a₀ Λ₀ : ℝ} (h : (∀ N₈ : Fin n → ℕ, (∀ i₇, (N₈ i₇).Prime) → N₈.Injective → (∀ i₇ j₇, N₈ i₇ ≤ 2 ^ (n + 1) * N₈ j₇) → (∀ i₇, exp p₀ ≤ N₈ i₇) → ∀ f₈ : (Fin n → ℤ) → ℝ, ((∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₈ ∈ Set.Icc 0 1) ∧ (∀ u₈ v₈ : Fin n → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < N₈ i₈)) ∨ f₈ (u₈ + (j₈ : ℤ) • v₈) = 0)) → a₀ ≤ 𝔼 x₇ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₇ → (∃ q₈ > 0, ∃ (u₈ l₈ : Fin n → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin n ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₈ i₈) ∧ (∀ i₈, exp (-p₀) * N₈ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ (k - 2)) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ D ∧ d₈ + log (1 + L₈) ≤ p₀ ∧ exp (-p₀) ≤ 𝔼 x₈ : (i₈ : Fin n) → Fin (l₈ i₈), (f₈ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - Λ₀) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈))))) (hp : p₀ ≤ p₁) :
    (∀ N₈ : Fin n → ℕ, (∀ i₇, (N₈ i₇).Prime) → N₈.Injective → (∀ i₇ j₇, N₈ i₇ ≤ 2 ^ (n + 1) * N₈ j₇) → (∀ i₇, exp p₁ ≤ N₈ i₇) → ∀ f₈ : (Fin n → ℤ) → ℝ, ((∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₈ ∈ Set.Icc 0 1) ∧ (∀ u₈ v₈ : Fin n → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < N₈ i₈)) ∨ f₈ (u₈ + (j₈ : ℤ) • v₈) = 0)) → a₀ ≤ 𝔼 x₇ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₇ → (∃ q₈ > 0, ∃ (u₈ l₈ : Fin n → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin n ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₈ i₈) ∧ (∀ i₈, exp (-p₁) * N₈ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ (k - 2)) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ D ∧ d₈ + log (1 + L₈) ≤ p₁ ∧ exp (-p₁) ≤ 𝔼 x₈ : (i₈ : Fin n) → Fin (l₈ i₈), (f₈ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - Λ₀) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈)))) := by
  intro N hpr hinj hrat hsz f hf hmean
  exact sc_mono (h N hpr hinj hrat (fun i => (exp_le_exp.mpr hp).trans (hsz i)) f hf hmean) le_rfl hp

theorem sc_comp {s m D r₀ : ℕ} {N₀ u₀ l₀ : Fin m → ℕ} {f₀ : (Fin m → ℤ) → ℝ} {Λ₀ c₀ c₁ : ℝ}
    (hr₀ : 0 < r₀) (hin : ∀ i j, j < l₀ i → u₀ i + r₀ * j < N₀ i) (hc₀ : 0 ≤ c₀)
    (hlen : ∀ i, exp (-c₀) * N₀ i ≤ l₀ i)
    (h : (∃ q₈ > 0, ∃ (u₈ l₈ : Fin m → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin m ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < l₀ i₈) ∧ (∀ i₈, exp (-c₁) * l₀ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ s) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ D ∧ d₈ + log (1 + L₈) ≤ c₁ ∧ exp (-c₁) ≤ 𝔼 x₈ : (i₈ : Fin m) → Fin (l₈ i₈), ((fun y => f₀ (fun i => (u₀ i : ℤ) + r₀ * y i)) (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - Λ₀) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈)))) :
    (∃ q₈ > 0, ∃ (u₈ l₈ : Fin m → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin m ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₀ i₈) ∧ (∀ i₈, exp (-(c₀ + c₁)) * N₀ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ s) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ D ∧ d₈ + log (1 + L₈) ≤ (c₀ + c₁) ∧ exp (-(c₀ + c₁)) ≤ 𝔼 x₈ : (i₈ : Fin m) → Fin (l₈ i₈), (f₀ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - Λ₀) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈))) := by
  obtain ⟨q, hq, u, l, d, w, P, φ, L, h1, h2, hg, h3, h4, h5⟩ := h
  refine ⟨r₀ * q, Nat.mul_pos hr₀ hq, fun i => u₀ i + r₀ * u i, l, d, w, P, φ, L, ?_, ?_, hg, h3,
    by linarith, ?_⟩
  · intro i j hj
    have := hin i (u i + q * j) (h1 i j hj)
    calc u₀ i + r₀ * u i + r₀ * q * j = u₀ i + r₀ * (u i + q * j) := by ring
      _ < N₀ i := this
  · intro i
    calc exp (-(c₀ + c₁)) * N₀ i = exp (-c₁) * (exp (-c₀) * N₀ i) := by
          rw [neg_add, exp_add]; ring
      _ ≤ exp (-c₁) * l₀ i := mul_le_mul_of_nonneg_left (hlen i) (exp_pos _).le
      _ ≤ l i := h2 i
  · refine (exp_le_exp.mpr (by linarith)).trans (h5.trans_eq ?_)
    refine Finset.expect_congr rfl fun x _ => ?_
    show (f₀ _ - Λ₀) * _ = (f₀ _ - Λ₀) * _
    congr 3
    funext i
    push_cast
    ring

theorem pull_icc {m r₀ : ℕ} {N₀ u₀ l₀ : Fin m → ℕ} {f₀ : (Fin m → ℤ) → ℝ}
    (hin : ∀ i j, j < l₀ i → u₀ i + r₀ * j < N₀ i) (hf : (∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin m => Finset.Ico (0 : ℤ) (N₀ i₈)), f₀ x₈ ∈ Set.Icc 0 1)) :
    (∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin m => Finset.Ico (0 : ℤ) (l₀ i₈)), (fun y => f₀ (fun i => (u₀ i : ℤ) + r₀ * y i)) x₈ ∈ Set.Icc 0 1) := by
  intro x hx
  apply hf
  simp only [Fintype.mem_piFinset, Finset.mem_Ico] at hx ⊢
  intro i
  obtain ⟨h0, h1⟩ := hx i
  have hn : (x i).toNat < l₀ i := by omega
  have := hin i _ hn
  have hc : ((u₀ i + r₀ * (x i).toNat : ℕ) : ℤ) < N₀ i := by exact_mod_cast this
  push_cast at hc
  rw [Int.toNat_of_nonneg h0] at hc
  exact ⟨by positivity, hc⟩

theorem pull_free {k m r₀ : ℕ} {N₀ u₀ l₀ : Fin m → ℕ} {f₀ : (Fin m → ℤ) → ℝ} (hr₀ : 0 < r₀)
    (hin : ∀ i j, j < l₀ i → u₀ i + r₀ * j < N₀ i) (hf : (∀ u₈ v₈ : Fin m → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < N₀ i₈)) ∨ f₀ (u₈ + (j₈ : ℤ) • v₈) = 0)) :
    (∀ u₈ v₈ : Fin m → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < l₀ i₈)) ∨ (fun y => f₀ (fun i => (u₀ i : ℤ) + r₀ * y i)) (u₈ + (j₈ : ℤ) • v₈) = 0) := by
  intro a v hv
  have hq0 : (r₀ : ℤ) ≠ 0 := by exact_mod_cast hr₀.ne'
  have hstep : (fun i => (r₀ : ℤ) * v i) ≠ 0 := by
    intro he; apply hv; funext i
    exact (mul_eq_zero.mp (congrFun he i)).resolve_left hq0
  obtain ⟨j, hj, hj'⟩ := hf (fun i => (u₀ i : ℤ) + r₀ * a i) _ hstep
  refine ⟨j, hj, ?_⟩
  rcases hj' with ⟨i, hi⟩ | hz
  · left
    have hr : (0:ℤ) ≤ r₀ := by positivity
    have hu : (0:ℤ) ≤ u₀ i := by positivity
    refine ⟨i, fun ⟨h0, h1⟩ => hi ⟨by nlinarith, ?_⟩⟩
    have hn : (a i + j * v i).toNat < l₀ i := by omega
    have := hin i _ hn
    have hc : ((u₀ i + r₀ * (a i + j * v i).toNat : ℕ) : ℤ) < N₀ i := by exact_mod_cast this
    push_cast at hc
    rw [Int.toNat_of_nonneg h0] at hc
    linarith
  · right
    rw [← hz]
    show f₀ _ = f₀ _
    congr 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem pull_score {m d r₀ : ℕ} {u₀ l₀ : Fin m → ℕ} {f₀ : (Fin m → ℤ) → ℝ} {a₀ : ℝ}
    {P₀ : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ} {φ₀ : (Fin d → ℝ) → ℝ} :
    𝔼 x ∈ (Fintype.piFinset fun i₈ : Fin m => Finset.Ico (0 : ℤ) (l₀ i₈)), ((fun y => f₀ (fun i => (u₀ i : ℤ) + r₀ * y i)) x - a₀) * (∑' b₈ : Fin d → ℤ, φ₀ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i => (x i : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₀ i₈)) =
    𝔼 x : (i : Fin m) → Fin (l₀ i), (f₀ (fun i => ((u₀ i + r₀ * (x i : ℕ) : ℕ) : ℤ)) - a₀) * (∑' b₈ : Fin d → ℤ, φ₀ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₀ i₈)) := by
  symm
  apply Finset.expect_bij (fun t _ i => ((t i : ℕ) : ℤ))
  · intro t _
    simp only [Fintype.mem_piFinset, Finset.mem_Ico]
    exact fun i => ⟨by positivity, by exact_mod_cast (t i).isLt⟩
  · intro t _
    push_cast
    rfl
  · intro t _ t' _ h
    funext i
    apply Fin.ext
    exact_mod_cast congrFun h i
  · intro x hx
    simp only [Fintype.mem_piFinset, Finset.mem_Ico] at hx
    refine ⟨fun i => ⟨(x i).toNat, by have := hx i; omega⟩, Finset.mem_univ _, ?_⟩
    funext i
    exact Int.toNat_of_nonneg (hx i).1

theorem amp {k n E D : ℕ} {τ x₀ H a₀ : ℝ} (hL : (∀ (p₈ a₈ Λ₈ : ℝ) (D₈ : ℕ), 2 ≤ p₈ → exp (-p₈) ≤ a₈ → a₈ ≤ Λ₈ → Λ₈ ≤ 1 → (∀ N₈ : Fin n → ℕ, (∀ i₇, (N₈ i₇).Prime) → N₈.Injective → (∀ i₇ j₇, N₈ i₇ ≤ 2 ^ (n + 1) * N₈ j₇) → (∀ i₇, exp p₈ ≤ N₈ i₇) → ∀ f₈ : (Fin n → ℤ) → ℝ, ((∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₈ ∈ Set.Icc 0 1) ∧ (∀ u₈ v₈ : Fin n → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < N₈ i₈)) ∨ f₈ (u₈ + (j₈ : ℤ) • v₈) = 0)) → a₈ ≤ 𝔼 x₇ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₇ → (∃ q₈ > 0, ∃ (u₈ l₈ : Fin n → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin n ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₈ i₈) ∧ (∀ i₈, exp (-p₈) * N₈ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ (k - 2)) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ D₈ ∧ d₈ + log (1 + L₈) ≤ p₈ ∧ exp (-p₈) ≤ 𝔼 x₈ : (i₈ : Fin n) → Fin (l₈ i₈), (f₈ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - Λ₈) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈)))) → ∀ m₉ : ℕ, 0 < m₉ → (m₉ : ℝ) ≤ p₈ → ∀ N₉ : Fin m₉ → ℕ, (∀ i₉, exp ((p₈ + 2) ^ E) ≤ N₉ i₉) → ∀ f₉ : (Fin m₉ → ℤ) → ℝ, ((∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin m₉ => Finset.Ico (0 : ℤ) (N₉ i₈)), f₉ x₈ ∈ Set.Icc 0 1) ∧ (∀ u₈ v₈ : Fin m₉ → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < N₉ i₈)) ∨ f₉ (u₈ + (j₈ : ℤ) • v₈) = 0)) → ∀ (d₉ : ℕ) (w₉ : Fin d₉ → ℕ) (P₉ : (i₉ : Fin d₉) → MvPolynomial (Fin m₉ ⊕ Fin i₉) ℝ) (φ₉ : (Fin d₉ → ℝ) → ℝ) (L₉ : ℝ≥0), ((∀ i₈, 1 ≤ w₉ i₈ ∧ w₉ i₈ ≤ (k - 2)) ∧ Monotone w₉ ∧ (∀ i₈, P₉ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₉ (j₈.castLE i₈.2.le)) ≤ w₉ i₈}) ∧ (∀ x₈, 0 ≤ φ₉ x₈ ∧ φ₉ x₈ ≤ 1) ∧ (∀ x₈, φ₉ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₉ φ₉) → d₉ + log (1 + L₉) ≤ p₈ → exp (-p₈) ≤ 𝔼 x₉ ∈ (Fintype.piFinset fun i₈ : Fin m₉ => Finset.Ico (0 : ℤ) (N₉ i₈)), (f₉ x₉ - a₈) * (∑' b₈ : Fin d₉ → ℤ, φ₉ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₉ => (x₉ i₉ : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₉ i₈)) → (∃ q₈ > 0, ∃ (u₈ l₈ : Fin m₉ → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin m₉ ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₉ i₈) ∧ (∀ i₈, exp (-((p₈ + 2) ^ E)) * N₉ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ (k - 2)) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ (D₈ + (k - 2) * d₉) ∧ d₈ + log (1 + L₈) ≤ ((p₈ + 2) ^ E) ∧ exp (-((p₈ + 2) ^ E)) ≤ 𝔼 x₈ : (i₈ : Fin m₉) → Fin (l₈ i₈), (f₉ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - ((1 - τ) ^ (k - 1) * Λ₈)) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈))))) (hx : 2 ≤ x₀) (hn : (n : ℝ) ≤ x₀)
    (hn0 : 0 < n) (hH : 1 ≤ H) (ha : exp (-x₀) ≤ a₀) (hraw : H * (H * a₀) ≤ 1)
    (h1 : (∀ N₈ : Fin n → ℕ, (∀ i₇, (N₈ i₇).Prime) → N₈.Injective → (∀ i₇ j₇, N₈ i₇ ≤ 2 ^ (n + 1) * N₈ j₇) → (∀ i₇, exp x₀ ≤ N₈ i₇) → ∀ f₈ : (Fin n → ℤ) → ℝ, ((∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₈ ∈ Set.Icc 0 1) ∧ (∀ u₈ v₈ : Fin n → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < N₈ i₈)) ∨ f₈ (u₈ + (j₈ : ℤ) • v₈) = 0)) → a₀ ≤ 𝔼 x₇ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₇ → (∃ q₈ > 0, ∃ (u₈ l₈ : Fin n → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin n ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₈ i₈) ∧ (∀ i₈, exp (-x₀) * N₈ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ (k - 2)) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ D ∧ d₈ + log (1 + L₈) ≤ x₀ ∧ exp (-x₀) ≤ 𝔼 x₈ : (i₈ : Fin n) → Fin (l₈ i₈), (f₈ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - (H * a₀)) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈))))) (h2 : (∀ N₈ : Fin n → ℕ, (∀ i₇, (N₈ i₇).Prime) → N₈.Injective → (∀ i₇ j₇, N₈ i₇ ≤ 2 ^ (n + 1) * N₈ j₇) → (∀ i₇, exp x₀ ≤ N₈ i₇) → ∀ f₈ : (Fin n → ℤ) → ℝ, ((∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₈ ∈ Set.Icc 0 1) ∧ (∀ u₈ v₈ : Fin n → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < N₈ i₈)) ∨ f₈ (u₈ + (j₈ : ℤ) • v₈) = 0)) → (H * a₀) ≤ 𝔼 x₇ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₇ → (∃ q₈ > 0, ∃ (u₈ l₈ : Fin n → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin n ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₈ i₈) ∧ (∀ i₈, exp (-x₀) * N₈ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ (k - 2)) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ D ∧ d₈ + log (1 + L₈) ≤ x₀ ∧ exp (-x₀) ≤ 𝔼 x₈ : (i₈ : Fin n) → Fin (l₈ i₈), (f₈ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - (H * (H * a₀))) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈))))) (hk : 2 ≤ k) :
    (∀ N₈ : Fin n → ℕ, (∀ i₇, (N₈ i₇).Prime) → N₈.Injective → (∀ i₇ j₇, N₈ i₇ ≤ 2 ^ (n + 1) * N₈ j₇) → (∀ i₇, exp (x₀ + (x₀ + 2) ^ E) ≤ N₈ i₇) → ∀ f₈ : (Fin n → ℤ) → ℝ, ((∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₈ ∈ Set.Icc 0 1) ∧ (∀ u₈ v₈ : Fin n → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < N₈ i₈)) ∨ f₈ (u₈ + (j₈ : ℤ) • v₈) = 0)) → a₀ ≤ 𝔼 x₇ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₇ → (∃ q₈ > 0, ∃ (u₈ l₈ : Fin n → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin n ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₈ i₈) ∧ (∀ i₈, exp (-(x₀ + (x₀ + 2) ^ E)) * N₈ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ (k - 2)) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ ((k - 1) * D) ∧ d₈ + log (1 + L₈) ≤ (x₀ + (x₀ + 2) ^ E) ∧ exp (-(x₀ + (x₀ + 2) ^ E)) ≤ 𝔼 x₈ : (i₈ : Fin n) → Fin (l₈ i₈), (f₈ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - ((1 - τ) ^ (k - 1) * H ^ 2 * a₀)) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈)))) := by
  intro N hpr hinj hrat hsz f hf hmean
  have hx0 : 0 ≤ x₀ := by linarith
  have hcost : 0 ≤ (x₀ + 2) ^ E := pow_nonneg (by linarith) _
  obtain ⟨q, hq, u, l, d, w, P, φ, L, hin, hlen, hg, hd, hc, hs⟩ :=
    h1 N hpr hinj hrat (fun i => (exp_le_exp.mpr (le_add_of_nonneg_right hcost)).trans (hsz i)) f hf hmean
  have hl' : ∀ i, exp ((x₀ + 2) ^ E) ≤ l i := by
    intro i
    calc exp ((x₀ + 2) ^ E) = exp (-x₀) * exp (x₀ + (x₀ + 2) ^ E) := by
          rw [← exp_add]; congr 1; ring
      _ ≤ exp (-x₀) * N i := mul_le_mul_of_nonneg_left (hsz i) (exp_pos _).le
      _ ≤ l i := hlen i
  have ha0 : 0 ≤ a₀ := (exp_pos _).le.trans ha
  have hab : a₀ ≤ H * a₀ := by nlinarith
  have hbb : H * a₀ ≤ H * (H * a₀) := mul_le_mul_of_nonneg_left hab (by linarith)
  have hnew := hL x₀ (H * a₀) (H * (H * a₀)) D hx (ha.trans hab) hbb hraw h2 n hn0 hn l hl'
    (fun y => f (fun i => (u i : ℤ) + q * y i)) ⟨pull_icc hin hf.1, pull_free hq hin hf.2⟩
    d w P φ L hg hc (hs.trans_eq pull_score.symm)
  have hcomp := sc_comp (f₀ := f) (Λ₀ := (1 - τ) ^ (k - 1) * (H * (H * a₀))) (c₁ := (x₀ + 2) ^ E)
    (D := D + (k - 2) * d) hq hin hx0 hlen hnew
  have e : (1 - τ) ^ (k - 1) * (H * (H * a₀)) = (1 - τ) ^ (k - 1) * H ^ 2 * a₀ := by ring
  rw [e] at hcomp
  refine sc_mono hcomp ?_ le_rfl
  have hk2 : k - 1 = (k - 2) + 1 := by omega
  rw [hk2]
  nlinarith [Nat.mul_le_mul_left (k - 2) hd]

theorem ld_amp {k n E D : ℕ} {τ p₁ x₀ H : ℝ} (hL : (∀ (p₈ a₈ Λ₈ : ℝ) (D₈ : ℕ), 2 ≤ p₈ → exp (-p₈) ≤ a₈ → a₈ ≤ Λ₈ → Λ₈ ≤ 1 → (∀ N₈ : Fin n → ℕ, (∀ i₇, (N₈ i₇).Prime) → N₈.Injective → (∀ i₇ j₇, N₈ i₇ ≤ 2 ^ (n + 1) * N₈ j₇) → (∀ i₇, exp p₈ ≤ N₈ i₇) → ∀ f₈ : (Fin n → ℤ) → ℝ, ((∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₈ ∈ Set.Icc 0 1) ∧ (∀ u₈ v₈ : Fin n → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < N₈ i₈)) ∨ f₈ (u₈ + (j₈ : ℤ) • v₈) = 0)) → a₈ ≤ 𝔼 x₇ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₇ → (∃ q₈ > 0, ∃ (u₈ l₈ : Fin n → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin n ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₈ i₈) ∧ (∀ i₈, exp (-p₈) * N₈ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ (k - 2)) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ D₈ ∧ d₈ + log (1 + L₈) ≤ p₈ ∧ exp (-p₈) ≤ 𝔼 x₈ : (i₈ : Fin n) → Fin (l₈ i₈), (f₈ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - Λ₈) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈)))) → ∀ m₉ : ℕ, 0 < m₉ → (m₉ : ℝ) ≤ p₈ → ∀ N₉ : Fin m₉ → ℕ, (∀ i₉, exp ((p₈ + 2) ^ E) ≤ N₉ i₉) → ∀ f₉ : (Fin m₉ → ℤ) → ℝ, ((∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin m₉ => Finset.Ico (0 : ℤ) (N₉ i₈)), f₉ x₈ ∈ Set.Icc 0 1) ∧ (∀ u₈ v₈ : Fin m₉ → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < N₉ i₈)) ∨ f₉ (u₈ + (j₈ : ℤ) • v₈) = 0)) → ∀ (d₉ : ℕ) (w₉ : Fin d₉ → ℕ) (P₉ : (i₉ : Fin d₉) → MvPolynomial (Fin m₉ ⊕ Fin i₉) ℝ) (φ₉ : (Fin d₉ → ℝ) → ℝ) (L₉ : ℝ≥0), ((∀ i₈, 1 ≤ w₉ i₈ ∧ w₉ i₈ ≤ (k - 2)) ∧ Monotone w₉ ∧ (∀ i₈, P₉ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₉ (j₈.castLE i₈.2.le)) ≤ w₉ i₈}) ∧ (∀ x₈, 0 ≤ φ₉ x₈ ∧ φ₉ x₈ ≤ 1) ∧ (∀ x₈, φ₉ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₉ φ₉) → d₉ + log (1 + L₉) ≤ p₈ → exp (-p₈) ≤ 𝔼 x₉ ∈ (Fintype.piFinset fun i₈ : Fin m₉ => Finset.Ico (0 : ℤ) (N₉ i₈)), (f₉ x₉ - a₈) * (∑' b₈ : Fin d₉ → ℤ, φ₉ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₉ => (x₉ i₉ : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₉ i₈)) → (∃ q₈ > 0, ∃ (u₈ l₈ : Fin m₉ → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin m₉ ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₉ i₈) ∧ (∀ i₈, exp (-((p₈ + 2) ^ E)) * N₉ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ (k - 2)) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ (D₈ + (k - 2) * d₉) ∧ d₈ + log (1 + L₈) ≤ ((p₈ + 2) ^ E) ∧ exp (-((p₈ + 2) ^ E)) ≤ 𝔼 x₈ : (i₈ : Fin m₉) → Fin (l₈ i₈), (f₉ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - ((1 - τ) ^ (k - 1) * Λ₈)) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈))))) (hprev : (∀ a : ℝ, exp (-p₁) ≤ a → 0 < a → H ^ 2 * a ≤ 1 → (∀ N₈ : Fin n → ℕ, (∀ i₇, (N₈ i₇).Prime) → N₈.Injective → (∀ i₇ j₇, N₈ i₇ ≤ 2 ^ (n + 1) * N₈ j₇) → (∀ i₇, exp x₀ ≤ N₈ i₇) → ∀ f₈ : (Fin n → ℤ) → ℝ, ((∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₈ ∈ Set.Icc 0 1) ∧ (∀ u₈ v₈ : Fin n → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < N₈ i₈)) ∨ f₈ (u₈ + (j₈ : ℤ) • v₈) = 0)) → a ≤ 𝔼 x₇ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₇ → (∃ q₈ > 0, ∃ (u₈ l₈ : Fin n → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin n ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₈ i₈) ∧ (∀ i₈, exp (-x₀) * N₈ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ (k - 2)) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ D ∧ d₈ + log (1 + L₈) ≤ x₀ ∧ exp (-x₀) ≤ 𝔼 x₈ : (i₈ : Fin n) → Fin (l₈ i₈), (f₈ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - (H * a)) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈))))))
    (hx : 2 ≤ x₀) (hn : (n : ℝ) ≤ x₀) (hn0 : 0 < n) (hpx : p₁ ≤ x₀) (hH : 1 < H)
    (hdis : 1 ≤ ((1 - τ) ^ (k - 1)) ^ 2 * H) (hk : 2 ≤ k) :
    (∀ a : ℝ, exp (-p₁) ≤ a → 0 < a → ((1 - τ) ^ (k - 1) * H ^ 2) ^ 2 * a ≤ 1 → (∀ N₈ : Fin n → ℕ, (∀ i₇, (N₈ i₇).Prime) → N₈.Injective → (∀ i₇ j₇, N₈ i₇ ≤ 2 ^ (n + 1) * N₈ j₇) → (∀ i₇, exp ((2 + x₀) ^ (E + 1)) ≤ N₈ i₇) → ∀ f₈ : (Fin n → ℤ) → ℝ, ((∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₈ ∈ Set.Icc 0 1) ∧ (∀ u₈ v₈ : Fin n → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < N₈ i₈)) ∨ f₈ (u₈ + (j₈ : ℤ) • v₈) = 0)) → a ≤ 𝔼 x₇ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₇ → (∃ q₈ > 0, ∃ (u₈ l₈ : Fin n → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin n ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₈ i₈) ∧ (∀ i₈, exp (-((2 + x₀) ^ (E + 1))) * N₈ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ (k - 2)) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ ((k - 1) * D) ∧ d₈ + log (1 + L₈) ≤ ((2 + x₀) ^ (E + 1)) ∧ exp (-((2 + x₀) ^ (E + 1))) ≤ 𝔼 x₈ : (i₈ : Fin n) → Fin (l₈ i₈), (f₈ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - (((1 - τ) ^ (k - 1) * H ^ 2) * a)) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈))))) := by
  intro a ha ha0 hlow
  set κ := (1 - τ) ^ (k - 1) with hκ
  have hH0 : 0 < H := by linarith
  have h3 : H ^ 3 * a ≤ 1 := by
    have : H ^ 3 * a ≤ (κ ^ 2 * H) * H ^ 3 * a := by
      have := mul_le_mul_of_nonneg_right hdis (by positivity : 0 ≤ H ^ 3 * a); nlinarith
    nlinarith
  have h2 : H ^ 2 * a ≤ 1 := by nlinarith [pow_le_pow_right₀ hH.le (by norm_num : 2 ≤ 3), mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH.le (by norm_num : 2 ≤ 3)) ha0.le]
  have hab : a ≤ H * a := by nlinarith
  have hA := amp hL hx hn hn0 hH.le ((exp_le_exp.mpr (neg_le_neg hpx)).trans ha) (by nlinarith)
    (hprev a ha ha0 h2) (hprev (H * a) (ha.trans hab) (by positivity) (by nlinarith)) hk
  have hroom : x₀ + (x₀ + 2) ^ E ≤ (2 + x₀) ^ (E + 1) := by
    have h1 : 1 ≤ (x₀ + 2) ^ E := one_le_pow₀ (by linarith)
    rw [pow_succ, add_comm 2 x₀]; nlinarith
  have e : κ * H ^ 2 * a = (κ * H ^ 2) * a := by ring
  intro N hpr hinj hrat hsz f hf hmean
  have := abs_mono hA hroom N hpr hinj hrat hsz f hf hmean
  rwa [e] at this

theorem ld_iter {k n E D₀ : ℕ} {τ p₁ x₀ H₀ : ℝ} (hL : (∀ (p₈ a₈ Λ₈ : ℝ) (D₈ : ℕ), 2 ≤ p₈ → exp (-p₈) ≤ a₈ → a₈ ≤ Λ₈ → Λ₈ ≤ 1 → (∀ N₈ : Fin n → ℕ, (∀ i₇, (N₈ i₇).Prime) → N₈.Injective → (∀ i₇ j₇, N₈ i₇ ≤ 2 ^ (n + 1) * N₈ j₇) → (∀ i₇, exp p₈ ≤ N₈ i₇) → ∀ f₈ : (Fin n → ℤ) → ℝ, ((∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₈ ∈ Set.Icc 0 1) ∧ (∀ u₈ v₈ : Fin n → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < N₈ i₈)) ∨ f₈ (u₈ + (j₈ : ℤ) • v₈) = 0)) → a₈ ≤ 𝔼 x₇ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₇ → (∃ q₈ > 0, ∃ (u₈ l₈ : Fin n → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin n ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₈ i₈) ∧ (∀ i₈, exp (-p₈) * N₈ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ (k - 2)) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ D₈ ∧ d₈ + log (1 + L₈) ≤ p₈ ∧ exp (-p₈) ≤ 𝔼 x₈ : (i₈ : Fin n) → Fin (l₈ i₈), (f₈ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - Λ₈) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈)))) → ∀ m₉ : ℕ, 0 < m₉ → (m₉ : ℝ) ≤ p₈ → ∀ N₉ : Fin m₉ → ℕ, (∀ i₉, exp ((p₈ + 2) ^ E) ≤ N₉ i₉) → ∀ f₉ : (Fin m₉ → ℤ) → ℝ, ((∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin m₉ => Finset.Ico (0 : ℤ) (N₉ i₈)), f₉ x₈ ∈ Set.Icc 0 1) ∧ (∀ u₈ v₈ : Fin m₉ → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < N₉ i₈)) ∨ f₉ (u₈ + (j₈ : ℤ) • v₈) = 0)) → ∀ (d₉ : ℕ) (w₉ : Fin d₉ → ℕ) (P₉ : (i₉ : Fin d₉) → MvPolynomial (Fin m₉ ⊕ Fin i₉) ℝ) (φ₉ : (Fin d₉ → ℝ) → ℝ) (L₉ : ℝ≥0), ((∀ i₈, 1 ≤ w₉ i₈ ∧ w₉ i₈ ≤ (k - 2)) ∧ Monotone w₉ ∧ (∀ i₈, P₉ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₉ (j₈.castLE i₈.2.le)) ≤ w₉ i₈}) ∧ (∀ x₈, 0 ≤ φ₉ x₈ ∧ φ₉ x₈ ≤ 1) ∧ (∀ x₈, φ₉ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₉ φ₉) → d₉ + log (1 + L₉) ≤ p₈ → exp (-p₈) ≤ 𝔼 x₉ ∈ (Fintype.piFinset fun i₈ : Fin m₉ => Finset.Ico (0 : ℤ) (N₉ i₈)), (f₉ x₉ - a₈) * (∑' b₈ : Fin d₉ → ℤ, φ₉ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₉ => (x₉ i₉ : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₉ i₈)) → (∃ q₈ > 0, ∃ (u₈ l₈ : Fin m₉ → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin m₉ ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₉ i₈) ∧ (∀ i₈, exp (-((p₈ + 2) ^ E)) * N₉ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ (k - 2)) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ (D₈ + (k - 2) * d₉) ∧ d₈ + log (1 + L₈) ≤ ((p₈ + 2) ^ E) ∧ exp (-((p₈ + 2) ^ E)) ≤ 𝔼 x₈ : (i₈ : Fin m₉) → Fin (l₈ i₈), (f₉ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - ((1 - τ) ^ (k - 1) * Λ₈)) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈))))) (h0 : (∀ a : ℝ, exp (-p₁) ≤ a → 0 < a → H₀ ^ 2 * a ≤ 1 → (∀ N₈ : Fin n → ℕ, (∀ i₇, (N₈ i₇).Prime) → N₈.Injective → (∀ i₇ j₇, N₈ i₇ ≤ 2 ^ (n + 1) * N₈ j₇) → (∀ i₇, exp x₀ ≤ N₈ i₇) → ∀ f₈ : (Fin n → ℤ) → ℝ, ((∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₈ ∈ Set.Icc 0 1) ∧ (∀ u₈ v₈ : Fin n → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < N₈ i₈)) ∨ f₈ (u₈ + (j₈ : ℤ) • v₈) = 0)) → a ≤ 𝔼 x₇ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₇ → (∃ q₈ > 0, ∃ (u₈ l₈ : Fin n → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin n ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₈ i₈) ∧ (∀ i₈, exp (-x₀) * N₈ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ (k - 2)) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ D₀ ∧ d₈ + log (1 + L₈) ≤ x₀ ∧ exp (-x₀) ≤ 𝔼 x₈ : (i₈ : Fin n) → Fin (l₈ i₈), (f₈ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - (H₀ * a)) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈))))))
    (hx : 2 ≤ x₀) (hn : (n : ℝ) ≤ x₀) (hn0 : 0 < n) (hpx : p₁ ≤ x₀) (hκ : 0 < (1 - τ) ^ (k - 1))
    (hκ1 : (1 - τ) ^ (k - 1) ≤ 1) (hH : 1 < (1 - τ) ^ (k - 1) * H₀)
    (hdis : 1 ≤ ((1 - τ) ^ (k - 1)) ^ 2 * H₀) (hk : 2 ≤ k) (j : ℕ) :
    H₀ ≤ (fun h => (1 - τ) ^ (k - 1) * h ^ 2)^[j] H₀ ∧ x₀ ≤ (fun y => (2 + y) ^ (E + 1))^[j] x₀ ∧
    (∀ a : ℝ, exp (-p₁) ≤ a → 0 < a → ((fun h => (1 - τ) ^ (k - 1) * h ^ 2)^[j] H₀) ^ 2 * a ≤ 1 → (∀ N₈ : Fin n → ℕ, (∀ i₇, (N₈ i₇).Prime) → N₈.Injective → (∀ i₇ j₇, N₈ i₇ ≤ 2 ^ (n + 1) * N₈ j₇) → (∀ i₇, exp ((fun y => (2 + y) ^ (E + 1))^[j] x₀) ≤ N₈ i₇) → ∀ f₈ : (Fin n → ℤ) → ℝ, ((∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₈ ∈ Set.Icc 0 1) ∧ (∀ u₈ v₈ : Fin n → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < N₈ i₈)) ∨ f₈ (u₈ + (j₈ : ℤ) • v₈) = 0)) → a ≤ 𝔼 x₇ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₇ → (∃ q₈ > 0, ∃ (u₈ l₈ : Fin n → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin n ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₈ i₈) ∧ (∀ i₈, exp (-((fun y => (2 + y) ^ (E + 1))^[j] x₀)) * N₈ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ (k - 2)) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ ((k - 1) ^ j * D₀) ∧ d₈ + log (1 + L₈) ≤ ((fun y => (2 + y) ^ (E + 1))^[j] x₀) ∧ exp (-((fun y => (2 + y) ^ (E + 1))^[j] x₀)) ≤ 𝔼 x₈ : (i₈ : Fin n) → Fin (l₈ i₈), (f₈ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - (((fun h => (1 - τ) ^ (k - 1) * h ^ 2)^[j] H₀) * a)) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈))))) := by
  have hH1 : 1 < H₀ := by nlinarith
  induction j with
  | zero => rw [pow_zero, one_mul]; exact ⟨le_rfl, le_rfl, h0⟩
  | succ j ih =>
    obtain ⟨hG, hR, hld⟩ := ih
    have hG1 : 1 < (fun h => (1 - τ) ^ (k - 1) * h ^ 2)^[j] H₀ := by linarith
    have hκG : 1 < (1 - τ) ^ (k - 1) * (fun h => (1 - τ) ^ (k - 1) * h ^ 2)^[j] H₀ := by nlinarith
    have hRx : 2 ≤ (fun y => (2 + y) ^ (E + 1))^[j] x₀ := by linarith
    have hstep := ld_amp hL hld hRx (hn.trans hR) hn0 (hpx.trans hR) hG1
      (by nlinarith [mul_le_mul_of_nonneg_left hG (by positivity : (0:ℝ) ≤ ((1 - τ) ^ (k - 1)) ^ 2)]) hk
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨?_, ?_, ?_⟩
    · show H₀ ≤ (1 - τ) ^ (k - 1) * ((fun h => (1 - τ) ^ (k - 1) * h ^ 2)^[j] H₀) ^ 2
      nlinarith
    · show x₀ ≤ (2 + (fun y => (2 + y) ^ (E + 1))^[j] x₀) ^ (E + 1)
      have : 2 + (fun y => (2 + y) ^ (E + 1))^[j] x₀ ≤ (2 + (fun y => (2 + y) ^ (E + 1))^[j] x₀) ^ (E + 1) :=
        le_self_pow₀ (by linarith) (by omega)
      linarith
    · have e : (k - 1) ^ (j + 1) * D₀ = (k - 1) * ((k - 1) ^ j * D₀) := by ring
      rw [e]
      exact hstep

theorem final_patch {k n E D : ℕ} {τ x₀ a₀ Λ₀ : ℝ} {N₀ : ℕ} {g : (Fin 1 → ℤ) → ℝ}
    (hL : (∀ (p₈ a₈ Λ₈ : ℝ) (D₈ : ℕ), 2 ≤ p₈ → exp (-p₈) ≤ a₈ → a₈ ≤ Λ₈ → Λ₈ ≤ 1 → (∀ N₈ : Fin n → ℕ, (∀ i₇, (N₈ i₇).Prime) → N₈.Injective → (∀ i₇ j₇, N₈ i₇ ≤ 2 ^ (n + 1) * N₈ j₇) → (∀ i₇, exp p₈ ≤ N₈ i₇) → ∀ f₈ : (Fin n → ℤ) → ℝ, ((∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₈ ∈ Set.Icc 0 1) ∧ (∀ u₈ v₈ : Fin n → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < N₈ i₈)) ∨ f₈ (u₈ + (j₈ : ℤ) • v₈) = 0)) → a₈ ≤ 𝔼 x₇ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₇ → (∃ q₈ > 0, ∃ (u₈ l₈ : Fin n → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin n ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₈ i₈) ∧ (∀ i₈, exp (-p₈) * N₈ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ (k - 2)) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ D₈ ∧ d₈ + log (1 + L₈) ≤ p₈ ∧ exp (-p₈) ≤ 𝔼 x₈ : (i₈ : Fin n) → Fin (l₈ i₈), (f₈ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - Λ₈) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈)))) → ∀ m₉ : ℕ, 0 < m₉ → (m₉ : ℝ) ≤ p₈ → ∀ N₉ : Fin m₉ → ℕ, (∀ i₉, exp ((p₈ + 2) ^ E) ≤ N₉ i₉) → ∀ f₉ : (Fin m₉ → ℤ) → ℝ, ((∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin m₉ => Finset.Ico (0 : ℤ) (N₉ i₈)), f₉ x₈ ∈ Set.Icc 0 1) ∧ (∀ u₈ v₈ : Fin m₉ → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < N₉ i₈)) ∨ f₉ (u₈ + (j₈ : ℤ) • v₈) = 0)) → ∀ (d₉ : ℕ) (w₉ : Fin d₉ → ℕ) (P₉ : (i₉ : Fin d₉) → MvPolynomial (Fin m₉ ⊕ Fin i₉) ℝ) (φ₉ : (Fin d₉ → ℝ) → ℝ) (L₉ : ℝ≥0), ((∀ i₈, 1 ≤ w₉ i₈ ∧ w₉ i₈ ≤ (k - 2)) ∧ Monotone w₉ ∧ (∀ i₈, P₉ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₉ (j₈.castLE i₈.2.le)) ≤ w₉ i₈}) ∧ (∀ x₈, 0 ≤ φ₉ x₈ ∧ φ₉ x₈ ≤ 1) ∧ (∀ x₈, φ₉ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₉ φ₉) → d₉ + log (1 + L₉) ≤ p₈ → exp (-p₈) ≤ 𝔼 x₉ ∈ (Fintype.piFinset fun i₈ : Fin m₉ => Finset.Ico (0 : ℤ) (N₉ i₈)), (f₉ x₉ - a₈) * (∑' b₈ : Fin d₉ → ℤ, φ₉ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₉ => (x₉ i₉ : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₉ i₈)) → (∃ q₈ > 0, ∃ (u₈ l₈ : Fin m₉ → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin m₉ ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₉ i₈) ∧ (∀ i₈, exp (-((p₈ + 2) ^ E)) * N₉ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ (k - 2)) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ (D₈ + (k - 2) * d₉) ∧ d₈ + log (1 + L₈) ≤ ((p₈ + 2) ^ E) ∧ exp (-((p₈ + 2) ^ E)) ≤ 𝔼 x₈ : (i₈ : Fin m₉) → Fin (l₈ i₈), (f₉ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - ((1 - τ) ^ (k - 1) * Λ₈)) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈))))) (hx : 2 ≤ x₀) (ha : exp (-x₀) ≤ a₀) (haΛ : a₀ ≤ Λ₀) (hΛ : Λ₀ ≤ 1)
    (hA : (∀ N₈ : Fin n → ℕ, (∀ i₇, (N₈ i₇).Prime) → N₈.Injective → (∀ i₇ j₇, N₈ i₇ ≤ 2 ^ (n + 1) * N₈ j₇) → (∀ i₇, exp x₀ ≤ N₈ i₇) → ∀ f₈ : (Fin n → ℤ) → ℝ, ((∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₈ ∈ Set.Icc 0 1) ∧ (∀ u₈ v₈ : Fin n → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < N₈ i₈)) ∨ f₈ (u₈ + (j₈ : ℤ) • v₈) = 0)) → a₀ ≤ 𝔼 x₇ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₇ → (∃ q₈ > 0, ∃ (u₈ l₈ : Fin n → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin n ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₈ i₈) ∧ (∀ i₈, exp (-x₀) * N₈ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ (k - 2)) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ D ∧ d₈ + log (1 + L₈) ≤ x₀ ∧ exp (-x₀) ≤ 𝔼 x₈ : (i₈ : Fin n) → Fin (l₈ i₈), (f₈ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - Λ₀) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈))))) (hN : exp ((x₀ + 2) ^ E) ≤ N₀) (hg : ((∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin 1 => Finset.Ico (0 : ℤ) ((fun _ => N₀) i₈)), g x₈ ∈ Set.Icc 0 1) ∧ (∀ u₈ v₈ : Fin 1 → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < (fun _ => N₀) i₈)) ∨ g (u₈ + (j₈ : ℤ) • v₈) = 0)))
    (hmean : 2 * a₀ ≤ 𝔼 x ∈ (Fintype.piFinset fun i₈ : Fin 1 => Finset.Ico (0 : ℤ) ((fun _ => N₀) i₈)), g x) :
    (∃ q₈ > 0, ∃ (u₈ l₈ : Fin 1 → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin 1 ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < (fun _ => N₀) i₈) ∧ (∀ i₈, exp (-((x₀ + 2) ^ E)) * (fun _ => N₀) i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ (k - 2)) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ D ∧ d₈ + log (1 + L₈) ≤ ((x₀ + 2) ^ E) ∧ exp (-((x₀ + 2) ^ E)) ≤ 𝔼 x₈ : (i₈ : Fin 1) → Fin (l₈ i₈), (g (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - ((1 - τ) ^ (k - 1) * Λ₀)) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈))) := by
  have hv : ∀ t : Fin 1 → ℝ, (∑' b₈ : Fin 0 → ℤ, (fun _ => (1 : ℝ)) fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim t fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (((fun i => i.elim0) : (i : Fin 0) → MvPolynomial (Fin 1 ⊕ Fin i) ℝ) i₈)) = 1 := by
    intro t
    rw [tsum_eq_single (fun i => i.elim0) (fun b' h => (h (Subsingleton.elim _ _)).elim)]
  have hne : ((Fintype.piFinset fun i₈ : Fin 1 => Finset.Ico (0 : ℤ) ((fun _ => N₀) i₈))).Nonempty := by
    refine ⟨0, ?_⟩
    simp only [Fintype.mem_piFinset, Finset.mem_Ico]
    intro i
    refine ⟨le_rfl, ?_⟩
    have : (0 : ℝ) < N₀ := (exp_pos _).trans_le hN
    show (0 : ℤ) < N₀
    exact_mod_cast this
  have hgood : ((∀ i₈, 1 ≤ (fun i : Fin 0 => (i.elim0 : ℕ)) i₈ ∧ (fun i : Fin 0 => (i.elim0 : ℕ)) i₈ ≤ (k - 2)) ∧ Monotone (fun i : Fin 0 => (i.elim0 : ℕ)) ∧ (∀ i₈, ((fun i => i.elim0) : (i : Fin 0) → MvPolynomial (Fin 1 ⊕ Fin i) ℝ) i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => (fun i : Fin 0 => (i.elim0 : ℕ)) (j₈.castLE i₈.2.le)) ≤ (fun i : Fin 0 => (i.elim0 : ℕ)) i₈}) ∧ (∀ x₈, 0 ≤ (fun _ : Fin 0 → ℝ => (1 : ℝ)) x₈ ∧ (fun _ : Fin 0 → ℝ => (1 : ℝ)) x₈ ≤ 1) ∧ (∀ x₈, (fun _ : Fin 0 → ℝ => (1 : ℝ)) x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith (0 : ℝ≥0) (fun _ : Fin 0 → ℝ => (1 : ℝ))) :=
    ⟨fun i => i.elim0, fun a => a.elim0, fun i => i.elim0, fun _ => ⟨zero_le_one, le_rfl⟩,
      fun _ _ i => i.elim0, LipschitzWith.const 1⟩
  have hsc : exp (-x₀) ≤ 𝔼 x ∈ (Fintype.piFinset fun i₈ : Fin 1 => Finset.Ico (0 : ℤ) ((fun _ => N₀) i₈)), (g x - a₀) * (∑' b₈ : Fin 0 → ℤ, (fun _ => (1 : ℝ)) fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i => (x i : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (((fun i => i.elim0) : (i : Fin 0) → MvPolynomial (Fin 1 ⊕ Fin i) ℝ) i₈)) := by
    have h1 : ∑' (_ : Fin 0 → ℤ), (1 : ℝ) = 1 :=
      tsum_eq_single (fun i => i.elim0) (fun b' h => (h (Subsingleton.elim _ _)).elim)
    simp only [h1, mul_one]
    rw [Finset.expect_sub_distrib, Finset.expect_const hne]
    linarith
  have h := hL x₀ a₀ Λ₀ D hx ha haΛ hΛ hA 1 one_pos (by norm_num; linarith) (fun _ => N₀) (fun _ => hN) g hg
    0 (fun i => (i.elim0 : ℕ)) ((fun i => i.elim0) : (i : Fin 0) → MvPolynomial (Fin 1 ⊕ Fin i) ℝ) (fun _ => (1 : ℝ)) 0 hgood (by simp; linarith) hsc
  have e : D + (k - 2) * 0 = D := by simp
  rw [e] at h
  exact h

theorem nat_pow_le_rpow {b p μ : ℝ} (hb : 1 < b) (hp : 1 ≤ p) (hμ : 0 ≤ μ) :
    b ^ ⌊μ * log p⌋₊ ≤ p ^ (μ * log b) := by
  have hb0 : 0 < b := by linarith
  have hl : 0 ≤ μ * log p := mul_nonneg hμ (log_nonneg hp)
  have hj := Nat.floor_le hl
  rw [← rpow_natCast, rpow_def_of_pos hb0, rpow_def_of_pos (by linarith)]
  apply exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_right hj (log_nonneg hb.le)
  nlinarith

theorem rpow_le_nat_pow {b p μ : ℝ} (hb : 1 < b) (hp : 1 ≤ p) (hμ : 0 ≤ μ) :
    p ^ (μ * log b) ≤ b * b ^ ⌊μ * log p⌋₊ := by
  have hb0 : 0 < b := by linarith
  have hj := Nat.lt_floor_add_one (μ * log p)
  have : b * b ^ ⌊μ * log p⌋₊ = b ^ ((⌊μ * log p⌋₊ + 1 : ℕ) : ℝ) := by
    rw [rpow_natCast, pow_succ]; ring
  rw [this, rpow_def_of_pos hb0, rpow_def_of_pos (by linarith)]
  apply exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_right hj.le (log_nonneg hb.le)
  push_cast
  nlinarith

theorem gain_closed {κ H₀ : ℝ} (j : ℕ) :
    κ * (fun h => κ * h ^ 2)^[j] H₀ = (κ * H₀) ^ (2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ 2 j, pow_mul, ← ih]
    ring

theorem gain_le {κ H₀ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hH : 0 ≤ H₀) (j : ℕ) :
    0 ≤ (fun h => κ * h ^ 2)^[j] H₀ ∧ (fun h => κ * h ^ 2)^[j] H₀ ≤ H₀ ^ (2 ^ j) := by
  induction j with
  | zero => simpa using hH
  | succ j ih =>
    obtain ⟨h0, h1⟩ := ih
    rw [Function.iterate_succ_apply', pow_succ 2 j, pow_mul]
    refine ⟨by positivity, ?_⟩
    calc κ * ((fun h => κ * h ^ 2)^[j] H₀) ^ 2 ≤ 1 * ((fun h => κ * h ^ 2)^[j] H₀) ^ 2 :=
          mul_le_mul_of_nonneg_right hκ1 (by positivity)
      _ ≤ (H₀ ^ 2 ^ j) ^ 2 := by rw [one_mul]; exact pow_le_pow_left₀ h0 h1 2

theorem res_log_le {E : ℕ} {x₀ : ℝ} (hx : 0 ≤ x₀) (j : ℕ) :
    0 ≤ (fun y => (2 + y) ^ (E + 1))^[j] x₀ ∧
    log (2 + (fun y => (2 + y) ^ (E + 1))^[j] x₀) ≤ ((E : ℝ) + 2) ^ j * log (2 + x₀) := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    obtain ⟨h0, h1⟩ := ih
    rw [Function.iterate_succ_apply']
    set R := (fun y => (2 + y) ^ (E + 1))^[j] x₀
    have hR2 : 2 ≤ 2 + R := by linarith
    have hpow : 2 + R ≤ (2 + R) ^ (E + 1) := le_self_pow₀ (by linarith) (by omega)
    refine ⟨by positivity, ?_⟩
    have hl2 : log 2 ≤ log (2 + R) := log_le_log (by norm_num) hR2
    have hlR : 0 ≤ log (2 + R) := le_trans (log_nonneg (by norm_num)) hl2
    calc log (2 + (2 + R) ^ (E + 1)) ≤ log (2 * (2 + R) ^ (E + 1)) :=
          log_le_log (by positivity) (by linarith)
      _ = log 2 + (E + 1) * log (2 + R) := by
          rw [log_mul (by norm_num) (by positivity), log_pow]; push_cast; ring
      _ ≤ ((E : ℝ) + 2) * log (2 + R) := by nlinarith
      _ ≤ ((E : ℝ) + 2) * (((E : ℝ) + 2) ^ j * log (2 + x₀)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((E : ℝ) + 2) ^ (j + 1) * log (2 + x₀) := by ring

theorem log_two_add_le {p : ℝ} (hp : 2 ≤ p) : log (2 + p) ≤ 8 * p ^ (1 / 4 : ℝ) := by
  have h1 := Real.log_le_rpow_div (x := 2 + p) (by linarith) (by norm_num : (0 : ℝ) < 1 / 4)
  have h2 : (2 + p) ^ (1 / 4 : ℝ) ≤ (2 * p) ^ (1 / 4 : ℝ) :=
    rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have h3 : (2 * p) ^ (1 / 4 : ℝ) = 2 ^ (1 / 4 : ℝ) * p ^ (1 / 4 : ℝ) :=
    mul_rpow (by norm_num) (by linarith)
  have h4 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := rpow_one 2
  have h5 : 0 ≤ p ^ (1 / 4 : ℝ) := rpow_nonneg (by linarith) _
  have : (2 + p) ^ (1 / 4 : ℝ) / (1 / 4) = 4 * (2 + p) ^ (1 / 4 : ℝ) := by ring
  rw [this] at h1
  nlinarith

theorem rename_mem {d : ℕ} {i : Fin d} (w : Fin d → ℕ) (Q : MvPolynomial (Fin 1 ⊕ Fin i) ℝ)
    (hQ : Q ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) :
    rename (Sum.map (fun _ : Fin 1 => ()) id) Q ∈ MvPolynomial.restrictSupport ℝ
      {m | Finsupp.weight (Sum.elim (fun _ : Unit ↦ (1 : ℕ))
        (fun j : Fin i.val ↦ w ⟨j.val, lt_trans j.isLt i.isLt⟩)) m ≤ w i} := by
  classical
  rw [mem_restrictSupport_iff] at hQ ⊢
  have hinj : Function.Injective (Sum.map (fun _ : Fin 1 => ()) (id : Fin i → Fin i)) :=
    Sum.map_injective.mpr ⟨fun a b _ => Subsingleton.elim a b, Function.injective_id⟩
  rw [support_rename_of_injective hinj]
  intro m hm
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hm
  obtain ⟨m0, hm0, rfl⟩ := hm
  have h := hQ hm0
  simp only [Set.mem_setOf_eq] at h ⊢
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
  rw [Finsupp.weight_apply] at h
  exact (Finsupp.sum_congr fun a _ => by rcases a with a | a <;> rfl).trans_le h

theorem aeval_rename1 {d : ℕ} {i : Fin d} (Q : MvPolynomial (Fin 1 ⊕ Fin i) ℝ) (t : ℝ) (g : Fin i → ℝ) :
    aeval (Sum.elim (fun _ : Unit => t) g) (rename (Sum.map (fun _ : Fin 1 => ()) id) Q) =
      aeval (Sum.elim (fun _ : Fin 1 => t) g) Q := by
  rw [aeval_rename]
  have : (Sum.elim (fun _ : Unit => t) g ∘ Sum.map (fun _ : Fin 1 => ()) id) = Sum.elim (fun _ : Fin 1 => t) g := by
    funext a; rcases a with a | a <;> rfl
  rw [this]

theorem exp_fin1 (l : Fin 1 → ℕ) (F : ℕ → ℝ) :
    𝔼 x : (i : Fin 1) → Fin (l i), F ((x 0 : ℕ)) = (∑ n ∈ Finset.range (l 0), F n) / (l 0 : ℝ) := by
  rw [Fintype.expect_equiv (Equiv.piUnique (fun i : Fin 1 => Fin (l i))) (fun x => F (x 0 : ℕ)) (fun y => F (y : ℕ)) (fun x => rfl)]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun n => F n)]
  rfl

theorem iv_mean {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) :
    𝔼 x ∈ (Fintype.piFinset fun i₈ : Fin 1 => Finset.Ico (0 : ℤ) ((fun _ => N) i₈)), (fun y : Fin 1 → ℤ => if (y 0).toNat + 1 ∈ S then (1 : ℝ) else 0) x =
      (S.card : ℝ) / N := by
  have hb : 𝔼 x ∈ (Fintype.piFinset fun i₈ : Fin 1 => Finset.Ico (0 : ℤ) ((fun _ => N) i₈)), (fun y : Fin 1 → ℤ => if (y 0).toNat + 1 ∈ S then (1 : ℝ) else 0) x =
      𝔼 n ∈ Finset.range N, (if n + 1 ∈ S then (1 : ℝ) else 0) := by
    symm
    refine Finset.expect_bij (fun (n : ℕ) _ => (fun _ : Fin 1 => (n : ℤ))) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_range] at hn ⊢
      exact fun _ => ⟨by positivity, by exact_mod_cast hn⟩
    · intro n _
      simp
    · intro a _ b _ h
      exact_mod_cast congrFun h 0
    · intro x hx
      simp only [Fintype.mem_piFinset, Finset.mem_Ico] at hx
      refine ⟨(x 0).toNat, ?_, ?_⟩
      · simp only [Finset.mem_range]; have := hx 0; omega
      · funext i
        have : i = 0 := Subsingleton.elim _ _
        subst this
        exact Int.toNat_of_nonneg (hx 0).1
  rw [hb, Finset.expect_eq_sum_div_card, Finset.card_range, Finset.sum_boole]
  congr 2
  try simp only [nsmul_eq_mul, mul_one]
  norm_cast
  apply Finset.card_nbij' (fun n => n + 1) (fun m => m - 1)
  · intro n hn
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_range] at hn
    exact hn.2
  · intro m hm
    have := hS hm
    simp only [Finset.mem_Icc] at this
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [Nat.sub_add_cancel this.1]; exact hm
  · intro n _; simp
  · intro m hm
    have := hS hm
    simp only [Finset.mem_Icc] at this
    simp only; omega

theorem iv_free {k N : ℕ} {S : Finset ℕ} (hk : 1 ≤ k)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    (∀ u₈ v₈ : Fin 1 → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < (fun _ => N) i₈)) ∨ (fun y : Fin 1 → ℤ => if (y 0).toNat + 1 ∈ S then (1 : ℝ) else 0) (u₈ + (j₈ : ℤ) • v₈) = 0) := by
  intro u v hv
  by_contra hcon
  push_neg at hcon
  have hv0 : v 0 ≠ 0 := by
    intro h; apply hv; funext i
    have : i = 0 := Subsingleton.elim _ _
    subst this; exact h
  have key : ∀ j < k, 0 ≤ u 0 + j * v 0 ∧ (u 0 + j * v 0).toNat + 1 ∈ S := by
    intro j hj
    obtain ⟨h1, h2⟩ := hcon j hj
    refine ⟨(h1 0).1, ?_⟩
    have h2' : ((u + (j : ℤ) • v) 0).toNat + 1 ∈ S := by
      by_contra hn; exact h2 (if_neg hn)
    simpa using h2'
  rcases lt_or_gt_of_ne hv0 with hneg | hpos
  · apply hfree
    refine ⟨(u 0 + ((k - 1 : ℕ) : ℤ) * v 0).toNat + 1, (-v 0).toNat, by omega, ?_⟩
    intro j hj
    obtain ⟨h0, hm⟩ := key (k - 1 - j) (by omega)
    obtain ⟨h0', _⟩ := key (k - 1) (by omega)
    convert hm using 1
    have hcast : (((k - 1 - j : ℕ)) : ℤ) = ((k - 1 : ℕ) : ℤ) - j := Nat.cast_sub (by omega)
    rw [hcast] at h0 ⊢
    have e1 : ((u 0 + ((k - 1 : ℕ) : ℤ) * v 0).toNat : ℤ) = u 0 + ((k - 1 : ℕ) : ℤ) * v 0 := Int.toNat_of_nonneg h0'
    have e2 : (((-v 0).toNat : ℕ) : ℤ) = -v 0 := Int.toNat_of_nonneg (by omega)
    have e3 : ((u 0 + (((k - 1 : ℕ) : ℤ) - j) * v 0).toNat : ℤ) = u 0 + (((k - 1 : ℕ) : ℤ) - j) * v 0 := Int.toNat_of_nonneg h0
    zify
    rw [e1, e2, e3]
    ring
  · apply hfree
    refine ⟨(u 0).toNat + 1, (v 0).toNat, by omega, ?_⟩
    intro j hj
    obtain ⟨h0, hm⟩ := key j hj
    obtain ⟨h00, _⟩ := key 0 (by omega)
    convert hm using 1
    simp only [Nat.cast_zero, zero_mul, add_zero] at h00
    zify
    rw [Int.toNat_of_nonneg h00, Int.toNat_of_nonneg hpos.le, Int.toNat_of_nonneg h0]
    ring

theorem discount (s : ℕ) {H : ℝ} (hH : 1 < H) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧ 0 < (1 - τ) ^ (s + 1) ∧ (1 - τ) ^ (s + 1) < 1 ∧
      1 < (1 - τ) ^ (s + 1) * H ∧ 1 ≤ ((1 - τ) ^ (s + 1)) ^ 2 * H := by
  have hH0 : 0 < H := by linarith
  have hn : (1 : ℝ) ≤ (s + 1 : ℕ) := by exact_mod_cast Nat.succ_pos s
  set τ := (H - 1) / (4 * (s + 1 : ℕ) * H) with hτ
  have ht : 0 < τ := div_pos (by linarith) (by positivity)
  have ht4 : τ ≤ 1 / 4 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (s + 1 : ℕ) * H)).mpr
    have hm := mul_le_mul_of_nonneg_right hn hH0.le
    nlinarith
  have ht1 : 0 < 1 - τ := by linarith
  set κ := (1 - τ) ^ (s + 1) with hκ
  have hk : 0 < κ := pow_pos ht1 _
  have hk1 : κ < 1 := pow_lt_one₀ ht1.le (by linarith) (by omega)
  have hbern := one_add_mul_le_pow (a := -τ) (by linarith : -2 ≤ -τ) (2 * (s + 1))
  have hpow : (1 + -τ) ^ (2 * (s + 1)) = κ ^ 2 := by
    rw [Nat.mul_comm, pow_mul, ← sub_eq_add_neg]
  rw [hpow] at hbern
  have heq : 4 * (s + 1 : ℕ) * H * τ = H - 1 := by
    rw [hτ]; field_simp
  have hmul := mul_le_mul_of_nonneg_right hbern hH0.le
  push_cast at hmul heq
  have hsq : 1 ≤ κ ^ 2 * H := by nlinarith
  have hkk : κ ^ 2 < κ := by nlinarith
  have hgain : 1 < κ * H := hsq.trans_lt (mul_lt_mul_of_pos_right hkk hH0)
  exact ⟨τ, ht, by linarith, hk, hk1, hgain, hsq⟩

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H1_R3.H1 := by
  intro hI hL k hk
  obtain ⟨n, hn, hLk⟩ := hL k hk
  obtain ⟨C, hC, ξ, hξ, hIk⟩ := hI k n hk hn
  obtain ⟨τ, hτ, hτh, hκ, hκ1, hκH, hκ2⟩ := discount (k - 2) (H := 1 + ξ) (by linarith)
  have hk1 : k - 2 + 1 = k - 1 := by omega
  rw [hk1] at hκ hκ1 hκH hκ2
  obtain ⟨E, hE, hLE⟩ := hLk τ hτ hτh
  have hLIFT : (∀ (p₈ a₈ Λ₈ : ℝ) (D₈ : ℕ), 2 ≤ p₈ → exp (-p₈) ≤ a₈ → a₈ ≤ Λ₈ → Λ₈ ≤ 1 → (∀ N₈ : Fin n → ℕ, (∀ i₇, (N₈ i₇).Prime) → N₈.Injective → (∀ i₇ j₇, N₈ i₇ ≤ 2 ^ (n + 1) * N₈ j₇) → (∀ i₇, exp p₈ ≤ N₈ i₇) → ∀ f₈ : (Fin n → ℤ) → ℝ, ((∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₈ ∈ Set.Icc 0 1) ∧ (∀ u₈ v₈ : Fin n → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < N₈ i₈)) ∨ f₈ (u₈ + (j₈ : ℤ) • v₈) = 0)) → a₈ ≤ 𝔼 x₇ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₇ → (∃ q₈ > 0, ∃ (u₈ l₈ : Fin n → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin n ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₈ i₈) ∧ (∀ i₈, exp (-p₈) * N₈ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ (k - 2)) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ D₈ ∧ d₈ + log (1 + L₈) ≤ p₈ ∧ exp (-p₈) ≤ 𝔼 x₈ : (i₈ : Fin n) → Fin (l₈ i₈), (f₈ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - Λ₈) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈)))) → ∀ m₉ : ℕ, 0 < m₉ → (m₉ : ℝ) ≤ p₈ → ∀ N₉ : Fin m₉ → ℕ, (∀ i₉, exp ((p₈ + 2) ^ E) ≤ N₉ i₉) → ∀ f₉ : (Fin m₉ → ℤ) → ℝ, ((∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin m₉ => Finset.Ico (0 : ℤ) (N₉ i₈)), f₉ x₈ ∈ Set.Icc 0 1) ∧ (∀ u₈ v₈ : Fin m₉ → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < N₉ i₈)) ∨ f₉ (u₈ + (j₈ : ℤ) • v₈) = 0)) → ∀ (d₉ : ℕ) (w₉ : Fin d₉ → ℕ) (P₉ : (i₉ : Fin d₉) → MvPolynomial (Fin m₉ ⊕ Fin i₉) ℝ) (φ₉ : (Fin d₉ → ℝ) → ℝ) (L₉ : ℝ≥0), ((∀ i₈, 1 ≤ w₉ i₈ ∧ w₉ i₈ ≤ (k - 2)) ∧ Monotone w₉ ∧ (∀ i₈, P₉ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₉ (j₈.castLE i₈.2.le)) ≤ w₉ i₈}) ∧ (∀ x₈, 0 ≤ φ₉ x₈ ∧ φ₉ x₈ ≤ 1) ∧ (∀ x₈, φ₉ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₉ φ₉) → d₉ + log (1 + L₉) ≤ p₈ → exp (-p₈) ≤ 𝔼 x₉ ∈ (Fintype.piFinset fun i₈ : Fin m₉ => Finset.Ico (0 : ℤ) (N₉ i₈)), (f₉ x₉ - a₈) * (∑' b₈ : Fin d₉ → ℤ, φ₉ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₉ => (x₉ i₉ : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₉ i₈)) → (∃ q₈ > 0, ∃ (u₈ l₈ : Fin m₉ → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin m₉ ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₉ i₈) ∧ (∀ i₈, exp (-((p₈ + 2) ^ E)) * N₉ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ (k - 2)) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ (D₈ + (k - 2) * d₉) ∧ d₈ + log (1 + L₈) ≤ ((p₈ + 2) ^ E) ∧ exp (-((p₈ + 2) ^ E)) ≤ 𝔼 x₈ : (i₈ : Fin m₉) → Fin (l₈ i₈), (f₉ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - ((1 - τ) ^ (k - 1) * Λ₈)) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈)))) := hLE
  have hE2 : (2 : ℝ) ≤ E := by exact_mod_cast hE
  have hlogE : 0 < log ((E : ℝ) + 2) := log_pos (by linarith)
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hlogE2 : log (2 : ℝ) ≤ log ((E : ℝ) + 2) := log_le_log (by norm_num) (by linarith)
  have hκH0 : 0 < log ((1 - τ) ^ (k - 1) * (1 + ξ)) := log_pos hκH
  have hH0 : 0 < log (1 + ξ) := log_pos (by linarith)
  set μ : ℝ := 1 / (4 * log ((E : ℝ) + 2)) with hμ
  have hμ0 : 0 < μ := by positivity
  have hμE : μ * log ((E : ℝ) + 2) = 1 / 4 := by rw [hμ]; field_simp
  set ν : ℝ := μ * log 2 with hν
  have hν0 : 0 < ν := by positivity
  have hν4 : ν ≤ 1 / 4 := by
    rw [hν, ← hμE]; exact mul_le_mul_of_nonneg_left hlogE2 hμ0.le
  have hk3 : (3 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    have : 3 ≤ k - 1 := by omega
    exact_mod_cast this
  have hlk : 0 ≤ log ((k - 1 : ℕ) : ℝ) := log_nonneg (by linarith)
  set A : ℝ := 4 * log 2 / log ((1 - τ) ^ (k - 1) * (1 + ξ)) with hA
  have hev : ∀ᶠ p : ℝ in Filter.atTop, 3 ≤ p ∧ (n : ℝ) ≤ p ∧ 2 * log (1 + ξ) ≤ p ^ (1 / 2 : ℝ) ∧
      A ≤ p ^ ν ∧ 8 * ((E : ℝ) * ((C : ℝ) + 2)) ≤ p ^ (1 / 4 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (3 : ℝ), Filter.eventually_ge_atTop (n : ℝ),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop (2 * log (1 + ξ)),
      (tendsto_rpow_atTop hν0).eventually_ge_atTop A,
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop (8 * ((E : ℝ) * ((C : ℝ) + 2)))]
      with p h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨p₀, hp₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨k - 2, ν, log ((1 - τ) ^ (k - 1) * (1 + ξ)) / 4, 1 + μ * log ((k - 1 : ℕ) : ℝ) + C,
    (E : ℝ) * ((C : ℝ) + 2), p₀, 0, hν0, by linarith, by positivity, by positivity, by positivity, ?_⟩
  intro N S p hN2 hS hcard hfree hp hpp hloglog
  obtain ⟨hp3, hpn, hpH, hpA, hpE⟩ := hp₀ p hpp
  -- density bookkeeping
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hS0 : (0 : ℝ) < S.card := by exact_mod_cast hcard
  have hpl : p = log (2 * (N : ℝ) / (S.card : ℝ)) := by
    rcases max_choice 2 (log (2 * (N : ℝ) / (S.card : ℝ))) with h | h
    · rw [h] at hp; linarith
    · rw [h] at hp; exact hp
  set a : ℝ := (S.card : ℝ) / N / 2 with ha
  have hexp : exp (-p) = a := by
    rw [hpl, exp_neg, exp_log (by positivity), ha]; field_simp
  have ha0 : 0 < a := by rw [← hexp]; exact exp_pos _
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  -- the iteration
  set x₀ : ℝ := (p + 2) ^ (C + 1) with hx₀
  have hx₀p : p + 2 ≤ x₀ := le_self_pow₀ (by linarith) (by omega)
  have hfam : (∀ a : ℝ, exp (-p) ≤ a → 0 < a → (1 + ξ) ^ 2 * a ≤ 1 → (∀ N₈ : Fin n → ℕ, (∀ i₇, (N₈ i₇).Prime) → N₈.Injective → (∀ i₇ j₇, N₈ i₇ ≤ 2 ^ (n + 1) * N₈ j₇) → (∀ i₇, exp x₀ ≤ N₈ i₇) → ∀ f₈ : (Fin n → ℤ) → ℝ, ((∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₈ ∈ Set.Icc 0 1) ∧ (∀ u₈ v₈ : Fin n → ℤ, v₈ ≠ 0 → ∃ j₈ < k, (∃ i₈, ¬ (0 ≤ u₈ i₈ + j₈ * v₈ i₈ ∧ u₈ i₈ + j₈ * v₈ i₈ < N₈ i₈)) ∨ f₈ (u₈ + (j₈ : ℤ) • v₈) = 0)) → a ≤ 𝔼 x₇ ∈ (Fintype.piFinset fun i₈ : Fin n => Finset.Ico (0 : ℤ) (N₈ i₈)), f₈ x₇ → (∃ q₈ > 0, ∃ (u₈ l₈ : Fin n → ℕ) (d₈ : ℕ) (w₈ : Fin d₈ → ℕ) (P₈ : (i₈ : Fin d₈) → MvPolynomial (Fin n ⊕ Fin i₈) ℝ) (φ₈ : (Fin d₈ → ℝ) → ℝ) (L₈ : ℝ≥0), (∀ i₈ j₈, j₈ < l₈ i₈ → u₈ i₈ + q₈ * j₈ < N₈ i₈) ∧ (∀ i₈, exp (-x₀) * N₈ i₈ ≤ l₈ i₈) ∧ ((∀ i₈, 1 ≤ w₈ i₈ ∧ w₈ i₈ ≤ (k - 2)) ∧ Monotone w₈ ∧ (∀ i₈, P₈ i₈ ∈ restrictSupport ℝ {m₈ | m₈.weight (Sum.elim 1 fun j₈ => w₈ (j₈.castLE i₈.2.le)) ≤ w₈ i₈}) ∧ (∀ x₈, 0 ≤ φ₈ x₈ ∧ φ₈ x₈ ≤ 1) ∧ (∀ x₈, φ₈ x₈ ≠ 0 → ∀ i₈, |x₈ i₈| ≤ 1 / 4) ∧ LipschitzWith L₈ φ₈) ∧ d₈ ≤ (⌊(p + 2) ^ C⌋₊) ∧ d₈ + log (1 + L₈) ≤ x₀ ∧ exp (-x₀) ≤ 𝔼 x₈ : (i₈ : Fin n) → Fin (l₈ i₈), (f₈ (fun i₈ => ((u₈ i₈ + q₈ * (x₈ i₈ : ℕ) : ℕ) : ℤ)) - ((1 + ξ) * a)) * (∑' b₈ : Fin d₈ → ℤ, φ₈ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i₈ => ((x₈ i₈ : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P₈ i₈))))) := by
    intro a' ha' _ _ N' hpr hinj hrat hsz f hf hmean
    obtain ⟨q, hq, u, l, d, w, P, φ, L, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
      hIk p a' (by linarith) ha' N' hpr hinj hrat hsz f hf.1 hf.2 hmean
    exact ⟨q, hq, u, l, d, w, P, φ, L, h1, h2, ⟨h3, h4, h5, h6, h7, h8⟩, h9, h10, h11⟩
  set j : ℕ := ⌊μ * log p⌋₊ with hj
  obtain ⟨hGge, hRge, hLDj⟩ := ld_iter hLIFT hfam (by linarith) (by linarith) hn (by linarith) hκ
    hκ1.le hκH hκ2 (by omega) j
  set G := (fun h => (1 - τ) ^ (k - 1) * h ^ 2)^[j] (1 + ξ) with hG
  set R := (fun y => (2 + y) ^ (E + 1))^[j] x₀ with hR
  have hG1 : 1 ≤ G := by linarith
  have h2j : (2 : ℝ) ^ j ≤ p ^ ν := nat_pow_le_rpow (by norm_num) hp1 hμ0.le
  have hEj : ((E : ℝ) + 2) ^ j ≤ p ^ (1 / 4 : ℝ) := by
    rw [← hμE]; exact nat_pow_le_rpow (by linarith) hp1 hμ0.le
  have hpν : p ^ ν ≤ p ^ (1 / 2 : ℝ) := rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hsq : p ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) = p := by
    rw [← rpow_add hp0]; norm_num
  -- threshold
  have hGle := (gain_le hκ hκ1.le (by linarith : (0 : ℝ) ≤ 1 + ξ) j).2
  have hlogG : log G ≤ p ^ ν * log (1 + ξ) := by
    calc log G ≤ log ((1 + ξ) ^ (2 ^ j)) := log_le_log (by linarith) hGle
      _ = (2 : ℝ) ^ j * log (1 + ξ) := by rw [log_pow]; push_cast; ring
      _ ≤ p ^ ν * log (1 + ξ) := mul_le_mul_of_nonneg_right h2j hH0.le
  have hthr : G ^ 2 * a ≤ 1 := by
    rw [← hexp]
    have h2 : 2 * log G ≤ p := by
      have : 2 * (p ^ ν * log (1 + ξ)) ≤ p := by
        have hq0 : 0 ≤ p ^ (1 / 2 : ℝ) := rpow_nonneg hp0.le _
        nlinarith [mul_le_mul_of_nonneg_right hpν hH0.le]
      linarith
    have hGe : G ^ 2 = exp (2 * log G) := by
      rw [show (2 : ℝ) * log G = log (G ^ 2) by rw [log_pow]; push_cast; ring, exp_log (by positivity)]
    rw [hGe, ← exp_add, exp_le_one_iff]
    linarith
  have hGa : G * a ≤ 1 := by nlinarith
  have hABS := hLDj a (by rw [hexp]) ha0 hthr
  -- size of the final cost
  set U : ℝ := (R + 2) ^ E with hU
  obtain ⟨hR0, hRlog⟩ := res_log_le (E := E) (by linarith : (0 : ℝ) ≤ x₀) j
  have hRp : p ≤ R := by linarith
  have hU1 : 1 ≤ U := one_le_pow₀ (by linarith)
  have hU0 : 0 < U := by linarith
  have hlx : log (2 + x₀) ≤ ((C : ℝ) + 2) * log (2 + p) := by
    have h5 : (2 : ℝ) + x₀ ≤ (p + 2) ^ (C + 2) := by
      rw [hx₀, pow_succ (p + 2) (C + 1)]
      have : 1 ≤ (p + 2) ^ (C + 1) := one_le_pow₀ (by linarith)
      nlinarith
    calc log (2 + x₀) ≤ log ((p + 2) ^ (C + 2)) := log_le_log (by positivity) h5
      _ = ((C : ℝ) + 2) * log (2 + p) := by rw [log_pow, add_comm p 2]; push_cast; ring
  have hlogU : log U ≤ (E : ℝ) * ((C : ℝ) + 2) * p ^ (1 / 4 : ℝ) * log (2 + p) := by
    have hl2p : 0 ≤ log (2 + p) := log_nonneg (by linarith)
    calc log U = (E : ℝ) * log (2 + R) := by rw [hU, log_pow, add_comm R 2]
      _ ≤ (E : ℝ) * (((E : ℝ) + 2) ^ j * log (2 + x₀)) := mul_le_mul_of_nonneg_left hRlog (by positivity)
      _ ≤ (E : ℝ) * (p ^ (1 / 4 : ℝ) * (((C : ℝ) + 2) * log (2 + p))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hEj hlx (log_nonneg (by linarith)) (rpow_nonneg hp0.le _)
      _ = (E : ℝ) * ((C : ℝ) + 2) * p ^ (1 / 4 : ℝ) * log (2 + p) := by ring
  have hlogN : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hUN : U ≤ log N := by
    have h8 := log_two_add_le (by linarith : (2 : ℝ) ≤ p)
    have hq4 : 0 ≤ p ^ (1 / 4 : ℝ) := rpow_nonneg hp0.le _
    have h34 : p ^ (1 / 4 : ℝ) * p ^ (1 / 4 : ℝ) * p ^ (1 / 4 : ℝ) ≤ p ^ (1 - ν / 2) := by
      rw [← rpow_add hp0, ← rpow_add hp0]
      exact rpow_le_rpow_of_exponent_le hp1 (by linarith)
    have hb : log U ≤ p ^ (1 - ν / 2) := by
      have hEC : 0 ≤ (E : ℝ) * ((C : ℝ) + 2) := by positivity
      calc log U ≤ (E : ℝ) * ((C : ℝ) + 2) * p ^ (1 / 4 : ℝ) * log (2 + p) := hlogU
        _ ≤ (E : ℝ) * ((C : ℝ) + 2) * p ^ (1 / 4 : ℝ) * (8 * p ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left h8 (by positivity)
        _ = (8 * ((E : ℝ) * ((C : ℝ) + 2))) * p ^ (1 / 4 : ℝ) * p ^ (1 / 4 : ℝ) := by ring
        _ ≤ p ^ (1 / 4 : ℝ) * p ^ (1 / 4 : ℝ) * p ^ (1 / 4 : ℝ) := by
            have := mul_le_mul_of_nonneg_right hpE (mul_nonneg hq4 hq4); nlinarith
        _ ≤ p ^ (1 - ν / 2) := h34
    have : log U ≤ log (log N) := by linarith
    exact (log_le_log_iff hU0 hlogN).mp this
  have hNU : exp ((R + 2) ^ E) ≤ N := by
    calc exp ((R + 2) ^ E) = exp U := rfl
      _ ≤ exp (log N) := exp_le_exp.mpr hUN
      _ = N := exp_log hN0
  -- the indicator on the shifted interval
  have hmean := iv_mean hS
  have hgF := iv_free (N := N) (by omega : 1 ≤ k) hfree
  have hgI : (∀ x₈ ∈ (Fintype.piFinset fun i₈ : Fin 1 => Finset.Ico (0 : ℤ) ((fun _ => N) i₈)), (fun y : Fin 1 → ℤ => if (y 0).toNat + 1 ∈ S then (1 : ℝ) else 0) x₈ ∈ Set.Icc 0 1) := by
    intro x _
    simp only [Set.mem_Icc]
    split_ifs <;> norm_num
  have hfin := final_patch (N₀ := N) hLIFT (by linarith : (2 : ℝ) ≤ R)
    ((exp_le_exp.mpr (by linarith : -R ≤ -p)).trans_eq hexp) (by nlinarith) hGa hABS hNU ⟨hgI, hgF⟩
    (by rw [hmean, ha]; linarith)
  obtain ⟨q, hq, u, l, d, w, P, φ, L, hin, hlen, ⟨hw, hmono, hsupp, hφ, hφs, hlip⟩, hd, hc, hs⟩ := hfin
  have hl0 : 0 < (l 0 : ℝ) := lt_of_lt_of_le (by positivity) (hlen 0)
  have hGk : 0 < (1 - τ) ^ (k - 1) * G := mul_pos hκ (by linarith)
  refine ⟨d, l 0, u 0 + 1, q, U, (1 - τ) ^ (k - 1) * G / 2, w,
    fun i => rename (Sum.map (fun _ : Fin 1 => ()) id) (P i), φ, L, hw, hmono,
    fun i => rename_mem w (P i) (hsupp i), hφ, hφs, hlip, hq, ?_, hU1, ?_, ?_, ?_, hlogU,
    div_pos hGk two_pos, ?_, ?_⟩
  · intro n' hn'
    have := hin 0 n' hn'
    dsimp only at this
    simp only [Finset.mem_Icc]
    omega
  · calc log (N : ℝ) - U = log (exp (-U) * N) := by
          rw [log_mul (exp_pos _).ne' hN0.ne', log_exp]; ring
      _ ≤ log (l 0 : ℝ) := log_le_log (by positivity) (hlen 0)
  · have h1 : log (1 + (L : ℝ)) ≤ U := by
      have := Nat.cast_nonneg (α := ℝ) d; linarith
    calc (L : ℝ) + 1 = exp (log (1 + (L : ℝ))) := by rw [exp_log (by positivity)]; ring
      _ ≤ exp U := exp_le_exp.mpr h1
  · -- rank
    have hfl : (⌊(p + 2) ^ C⌋₊ : ℝ) ≤ (p + 2) ^ C := Nat.floor_le (by positivity)
    have hdD : (d : ℝ) ≤ ((k - 1 : ℕ) : ℝ) ^ j * (p + 2) ^ C := by
      have : (d : ℝ) ≤ (((k - 1) ^ j * ⌊(p + 2) ^ C⌋₊ : ℕ) : ℝ) := by exact_mod_cast hd
      push_cast at this
      exact this.trans (mul_le_mul_of_nonneg_left hfl (by positivity))
    have hQ1 : 1 ≤ ((k - 1 : ℕ) : ℝ) ^ j * (p + 2) ^ C :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
    have hjle : (j : ℝ) ≤ μ * log p := Nat.floor_le (mul_nonneg hμ0.le (log_nonneg hp1))
    have hlp : log p ≤ log (2 + p) := log_le_log hp0 (by linarith)
    have hl2 : log 2 ≤ log (2 + p) := log_le_log (by norm_num) (by linarith)
    have hl2p : 0 ≤ log (2 + p) := log_nonneg (by linarith)
    calc log ((d : ℝ) + 1) ≤ log (2 * (((k - 1 : ℕ) : ℝ) ^ j * (p + 2) ^ C)) :=
          log_le_log (by positivity) (by linarith)
      _ = log 2 + j * log ((k - 1 : ℕ) : ℝ) + C * log (2 + p) := by
          rw [log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity),
            log_pow, log_pow, add_comm p 2]; ring
      _ ≤ log (2 + p) + (μ * log (2 + p)) * log ((k - 1 : ℕ) : ℝ) + C * log (2 + p) := by
          have := mul_le_mul_of_nonneg_right (hjle.trans (mul_le_mul_of_nonneg_left hlp hμ0.le)) hlk
          linarith
      _ = (1 + μ * log ((k - 1 : ℕ) : ℝ) + C) * log (2 + p) := by ring
  · -- gain
    have hcl := gain_closed (κ := (1 - τ) ^ (k - 1)) (H₀ := 1 + ξ) j
    rw [← hG] at hcl
    have hpj := rpow_le_nat_pow (b := 2) (p := p) (μ := μ) (by norm_num) hp1 hμ0.le
    rw [← hν, ← hj] at hpj
    have hAle : 4 * log 2 ≤ p ^ ν * log ((1 - τ) ^ (k - 1) * (1 + ξ)) := by
      rw [hA, div_le_iff₀ hκH0] at hpA; linarith
    rw [log_div hGk.ne' two_ne_zero, hcl, log_pow]
    push_cast
    nlinarith
  · -- score
    have hx0 : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim _ _
    have hconv : 𝔼 x : (i : Fin 1) → Fin (l i),
        ((fun y : Fin 1 → ℤ => if (y 0).toNat + 1 ∈ S then (1 : ℝ) else 0)
            (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - (1 - τ) ^ (k - 1) * (G * a)) *
          (∑' b₈ : Fin d → ℤ, φ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun i => ((x i : ℕ) : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P i₈)) =
        𝔼 x : (i : Fin 1) → Fin (l i), (fun n : ℕ =>
          ((if u 0 + 1 + q * n ∈ S then (1 : ℝ) else 0) - (1 - τ) ^ (k - 1) * G / 2 * ((S.card : ℝ) / (N : ℝ))) *
          (∑' b₈ : Fin d → ℤ, φ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun _ : Fin 1 => (n : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P i₈))) ((x 0 : ℕ)) := by
      refine Finset.expect_congr rfl (fun x _ => ?_)
      have e1 : (fun i : Fin 1 => ((x i : ℕ) : ℝ)) = (fun _ : Fin 1 => ((x 0 : ℕ) : ℝ)) := by
        funext i; rw [hx0 i]
      rw [e1]
      congr 1
      have e2 : u 0 + q * (x 0 : ℕ) + 1 = u 0 + 1 + q * (x 0 : ℕ) := by ring
      simp only [Int.toNat_natCast, e2]
      congr 1
      rw [ha]; ring
    have hs2 := hs.trans_eq (hconv.trans (exp_fin1 l (fun n : ℕ =>
          ((if u 0 + 1 + q * n ∈ S then (1 : ℝ) else 0) - (1 - τ) ^ (k - 1) * G / 2 * ((S.card : ℝ) / (N : ℝ))) *
          (∑' b₈ : Fin d → ℤ, φ fun i₈ => (b₈ i₈ : ℝ) - aeval (Sum.elim (fun _ : Fin 1 => (n : ℝ)) fun j₈ => (b₈ (j₈.castLE i₈.2.le) : ℝ)) (P i₈)))))
    simp only [aeval_rename1]
    exact hs2

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H1_R3_H1_R2
