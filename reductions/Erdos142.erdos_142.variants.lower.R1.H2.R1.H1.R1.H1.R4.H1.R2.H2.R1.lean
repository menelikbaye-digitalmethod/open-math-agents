import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R4_H1_R2
import Mathlib

-- Credit: @LordMike
-- Port of reductions/Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R4.H2.R1.lean by its author onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H1.R4.H1.R2.H2.

/-! # The uniform relative lifting from its scalar base and its positive-rank successor

ported from openai/math (Apache-2.0), lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean
(exists_manuscriptRelativePatchPower) and Estimates/RelativePatchPositivePowerInduction.lean
(exists_relativePatchPowerInductionRule_of_fin_base_positive_successors).

The target is the uniform relative lifting, step H2 of reduction R1.H2.R1.H1.R3.H1.R4 of
Erdős 142 (by @mucoucah), whose vocabulary (B, T, V, G, F, S) is kept here. The library proves
the lifting at the box dimension n = (s+1)(s+3), s = k - 2, by induction over the number t of
distinct weights of the input patch:

H1 (scalar base, VectorPolynomial.exists_relativePatch_scalarBase_fin_power): the rule for
patches with no weight at all, with discount (1 - τ).
H2 (positive-rank successor, exists_relativePatchFinPositivePower_of_prepared with
exists_preparedRelativePatchPowerPassage): the rule for patches with at most t distinct weights
gives the rule for nonempty patches with at most t + 1 distinct weights, with one more factor
(1 - τ).

The induction over t is proved here: a patch of rank zero falls back to the previous stage, a
patch of positive rank uses the successor, and the two cost exponents are merged by monotonicity
of the slice conclusion. A patch with weights in [1, k - 2] has at most k - 2 distinct weights. -/

open Finset Real MvPolynomial
open scoped BigOperators NNReal

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R4_H1_R2_H2_R1

/-- Scalar base: the relative rule for patches of rank zero. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → let n := (k-1)*(k+1)
  ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 → ∃ E : ℕ, 2 ≤ E ∧
  let B := fun (m : ℕ) (N : Fin m → ℕ) => Fintype.piFinset fun i => Ico (0:ℤ) (N i)
  let T := fun m d : ℕ => (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ
  let V := fun (m d : ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (t : Fin m → ℝ) => ∑' b : Fin d → ℤ, φ fun i => b i - aeval (Sum.elim t fun j => (b (j.castLE i.2.le) : ℝ)) (P i)
  let G := fun (m d : ℕ) (w : Fin d → ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0) => (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧ LipschitzWith L φ
  let F := fun (m : ℕ) (N : Fin m → ℕ) (f : (Fin m → ℤ) → ℝ) => (∀ x ∈ B m N, f x ∈ Set.Icc 0 1) ∧ ∀ u v : Fin m → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i+j*v i ∧ u i+j*v i < N i)) ∨ f (u + (j : ℤ) • v) = 0
  let S := fun (m : ℕ) (N : Fin m → ℕ) (f : (Fin m → ℤ) → ℝ) (Λ : ℝ) (D : ℕ) (c : ℝ) => ∃ q > 0, ∃ (u l : Fin m → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i+q*j < N i) ∧ (∀ i, exp (-c)*N i ≤ l i) ∧ G m d w P φ L ∧ d ≤ D ∧ d+log (1+L) ≤ c ∧ exp (-c) ≤ 𝔼 x : (i : Fin m) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) * V m d P φ fun i => ((x i : ℕ) : ℝ)
  ∀ (p a Λ : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 → (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2^(n+1) * N j) → (∀ i, exp p ≤ N i) → ∀ f, F n N f → a ≤ 𝔼 x ∈ B n N, f x → S n N f Λ D p) → ∀ m : ℕ, 0 < m → (m : ℝ) ≤ p → ∀ N : Fin m → ℕ, (∀ i, exp ((p+2)^E) ≤ N i) → ∀ f, F m N f → ∀ d w P φ L, G m d w P φ L → d+log (1+L) ≤ p → (univ.image w).card ≤ 0 → exp (-p) ≤ 𝔼 x ∈ B m N, (f x - a) * V m d P φ (fun i => (x i : ℝ)) → S m N f ((1 - τ) * Λ) (D + (k-2)*d) ((p+2)^E)

/-- Positive-rank successor: one more distinct weight. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → let n := (k-1)*(k+1)
  ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
  let B := fun (m : ℕ) (N : Fin m → ℕ) => Fintype.piFinset fun i => Ico (0:ℤ) (N i)
  let T := fun m d : ℕ => (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ
  let V := fun (m d : ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (t : Fin m → ℝ) => ∑' b : Fin d → ℤ, φ fun i => b i - aeval (Sum.elim t fun j => (b (j.castLE i.2.le) : ℝ)) (P i)
  let G := fun (m d : ℕ) (w : Fin d → ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0) => (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧ Monotone w ∧ (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧ LipschitzWith L φ
  let F := fun (m : ℕ) (N : Fin m → ℕ) (f : (Fin m → ℤ) → ℝ) => (∀ x ∈ B m N, f x ∈ Set.Icc 0 1) ∧ ∀ u v : Fin m → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i+j*v i ∧ u i+j*v i < N i)) ∨ f (u + (j : ℤ) • v) = 0
  let S := fun (m : ℕ) (N : Fin m → ℕ) (f : (Fin m → ℤ) → ℝ) (Λ : ℝ) (D : ℕ) (c : ℝ) => ∃ q > 0, ∃ (u l : Fin m → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ i j, j < l i → u i+q*j < N i) ∧ (∀ i, exp (-c)*N i ≤ l i) ∧ G m d w P φ L ∧ d ≤ D ∧ d+log (1+L) ≤ c ∧ exp (-c) ≤ 𝔼 x : (i : Fin m) → Fin (l i), (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) * V m d P φ fun i => ((x i : ℕ) : ℝ)
  let R := fun (t E : ℕ) (c : Prop) => ∀ (p a Λ : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 → (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2^(n+1) * N j) → (∀ i, exp p ≤ N i) → ∀ f, F n N f → a ≤ 𝔼 x ∈ B n N, f x → S n N f Λ D p) → ∀ m : ℕ, 0 < m → (m : ℝ) ≤ p → ∀ N : Fin m → ℕ, (∀ i, exp ((p+2)^E) ≤ N i) → ∀ f, F m N f → ∀ d w P φ L, (c → 0 < d) → G m d w P φ L → d+log (1+L) ≤ p → (univ.image w).card ≤ t → exp (-p) ≤ 𝔼 x ∈ B m N, (f x - a) * V m d P φ (fun i => (x i : ℝ)) → S m N f ((1 - τ) ^ (t+1) * Λ) (D + (k-2)*d) ((p+2)^E)
  ∀ t : ℕ, t < k-2 → ∀ E : ℕ, 2 ≤ E → R t E False → ∃ E' : ℕ, 2 ≤ E' ∧ R (t+1) E' True

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R4_H1_R2.H2 := by
  intro base succ k hk
  refine ⟨(k-1)*(k+1), Nat.mul_pos (by omega) (by omega), ?_⟩
  intro τ hτ hhalf
  have hb := base k hk τ hτ hhalf
  have hs := succ k hk τ hτ hhalf
  let n := (k-1)*(k+1)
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
  let R := fun (t E : ℕ) (c : Prop) => ∀ (p a Λ : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 → (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2^(n+1) * N j) → (∀ i, exp p ≤ N i) → ∀ f, F n N f → a ≤ 𝔼 x ∈ B n N, f x → S n N f Λ D p) → ∀ m : ℕ, 0 < m → (m : ℝ) ≤ p → ∀ N : Fin m → ℕ, (∀ i, exp ((p+2)^E) ≤ N i) → ∀ f, F m N f → ∀ d w P φ L, (c → 0 < d) → G m d w P φ L → d+log (1+L) ≤ p → (univ.image w).card ≤ t → exp (-p) ≤ 𝔼 x ∈ B m N, (f x - a) * V m d P φ (fun i => (x i : ℝ)) → S m N f ((1 - τ) ^ (t+1) * Λ) (D + (k-2)*d) ((p+2)^E)
  have hs' : ∀ t : ℕ, t < k-2 → ∀ E : ℕ, 2 ≤ E → R t E False → ∃ E' : ℕ, 2 ≤ E' ∧ R (t+1) E' True := hs
  have hb' : ∃ E : ℕ, 2 ≤ E ∧ R 0 E False := by
    obtain ⟨E, hE, h⟩ := hb
    refine ⟨E, hE, ?_⟩
    intro p a Λ D hp ha haΛ hΛ habs m hm hmp N hN f hF d w P φ L _ hG hc hcard hsc
    have h0 := h p a Λ D hp ha haΛ hΛ habs m hm hmp N hN f hF d w P φ L hG hc hcard hsc
    simpa only [zero_add, pow_one] using h0
  have Smono : ∀ {m : ℕ} (N : Fin m → ℕ) (f : (Fin m → ℤ) → ℝ) (Λ Λ' : ℝ) (D : ℕ) (c c' : ℝ),
      S m N f Λ D c → Λ' ≤ Λ → c ≤ c' → S m N f Λ' D c' := by
    intro m N f Λ Λ' D c c' h hΛ hcc
    obtain ⟨q, hq, u, l, d, w, P, φ, L, hin, hlen, hG, hd, hc, hsc⟩ := h
    have hV : ∀ t, 0 ≤ V m d P φ t := fun t => tsum_nonneg fun b => (hG.2.2.2.1 _).1
    have hexp : exp (-c') ≤ exp (-c) := exp_le_exp.mpr (by linarith)
    refine ⟨q, hq, u, l, d, w, P, φ, L, hin,
      fun i => le_trans (mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg _)) (hlen i), hG, hd,
      hc.trans hcc, ?_⟩
    exact hexp.trans (hsc.trans (Finset.expect_le_expect fun x _ =>
      mul_le_mul_of_nonneg_right (by linarith) (hV _)))
  have key : ∀ t : ℕ, t ≤ k-2 → ∃ E : ℕ, 2 ≤ E ∧ R t E False := by
    intro t
    induction t with
    | zero => exact fun _ => hb'
    | succ t ih =>
      intro ht
      obtain ⟨E, hE, hR⟩ := ih (by omega)
      obtain ⟨E', hE', hR'⟩ := hs' t (by omega) E hE hR
      refine ⟨max E E', le_max_of_le_left hE, ?_⟩
      intro p a Λ D hp ha haΛ hΛ habs m hm hmp N hN f hF d w P φ L _ hG hc hcard hsc
      have hbase : (1 : ℝ) ≤ p + 2 := by linarith
      have hc1 : (p + 2) ^ E ≤ (p + 2) ^ max E E' := pow_le_pow_right₀ hbase (le_max_left _ _)
      have hc2 : (p + 2) ^ E' ≤ (p + 2) ^ max E E' := pow_le_pow_right₀ hbase (le_max_right _ _)
      by_cases hd : d = 0
      · subst hd
        have hq := hR p a Λ D hp ha haΛ hΛ habs m hm hmp N
          (fun i => le_trans (exp_le_exp.mpr hc1) (hN i)) f hF 0 w P φ L (fun h => h.elim) hG hc
          (by simp) hsc
        have hΛ0 : 0 ≤ Λ := le_trans (le_trans (exp_pos _).le ha) haΛ
        have h1τ : 0 ≤ 1 - τ := by linarith
        have htarget : (1 - τ) ^ (t + 1 + 1) * Λ ≤ (1 - τ) ^ (t + 1) * Λ := by
          apply mul_le_mul_of_nonneg_right _ hΛ0
          exact pow_le_pow_of_le_one h1τ (by linarith) (by omega)
        exact Smono N f _ _ _ _ _ hq htarget hc1
      · have hq := hR' p a Λ D hp ha haΛ hΛ habs m hm hmp N
          (fun i => le_trans (exp_le_exp.mpr hc2) (hN i)) f hF d w P φ L
          (fun _ => Nat.pos_of_ne_zero hd) hG hc hcard hsc
        exact Smono N f _ _ _ _ _ hq le_rfl hc2
  obtain ⟨E, hE, hR⟩ := key (k-2) le_rfl
  refine ⟨E, hE, ?_⟩
  intro B' T' V' G' F' S' p a Λ D hp ha haΛ hΛ habs m hm hmp N hN f hF d w P φ L hG hc hsc
  have hG1 : ∀ i, 1 ≤ w i ∧ w i ≤ k-2 := hG.1
  have hcard : (univ.image w).card ≤ k-2 := by
    refine (Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ => Finset.mem_Icc.mpr (hG1 i))).trans ?_
    simp
  have h0 := hR p a Λ D hp ha haΛ hΛ habs m hm hmp N hN f hF d w P φ L (fun h => h.elim) hG hc hcard hsc
  have e : k - 2 + 1 = k - 1 := by omega
  rw [e] at h0
  exact h0

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R4_H1_R2_H2_R1
