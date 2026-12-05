import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2
import Mathlib

/-!
# Sign-Uniform Bipartite Core and Additive Logarithmic Coboundary Reduction

We reduce first-coefficient multiplicative monodromy balancing on a dense 3-colored
collinear triple family to additive logarithmic coboundary extraction on a sign-uniform
minimum-degree bipartite core:

1. H1 extracts a sign-uniform dense subfamily in which every surviving triple has linear
   left degree and linear right degree in the bipartite endpoint graph.
2. H2 extracts a dense subfamily carrying an additive real potential for the logarithm
   of the absolute value of the first barycentric coefficient.
3. The glue discharges the sign cocycle via the 3-coloring and converts the additive
   logarithmic potential into a unit-valued potential, proving trivial walk monodromy.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Sign-uniform minimum-degree bipartite core extraction for any dense family of triples
equipped with nonzero real weights. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (T₀ : Finset (S × S × S)) (a : (S × S × S) → ℝˣ) (ρ₀ : ℝ),
    0 < ρ₀ → ρ₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
    ∃ T₁ ⊆ T₀, (ρ₀ / 4) * (S.card : ℝ) ^ 2 ≤ T₁.card ∧
      ((∀ e ∈ T₁, 0 < (a e : ℝ)) ∨ (∀ e ∈ T₁, (a e : ℝ) < 0)) ∧
      (∀ e ∈ T₁, (ρ₀ / 8) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.1 = e.1)).card : ℝ) ∧
        (ρ₀ / 8) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.2.2 = e.2.2)).card : ℝ))

/-- Additive logarithmic coboundary extraction on a dense sign-uniform minimum-degree
bipartite core of 3-colored collinear triples on distinct four-point lines. -/
def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (T₁ : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ),
      (ExplicitDisjoint T₁ ∧
        (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        (∃ c : ℝ² → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
        (∀ e ∈ T₁, (a e : ℝ) + (b e : ℝ) = 1 ∧
          (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) →
      μ * (S.card : ℝ) ^ 2 ≤ T₁.card →
      ((∀ e ∈ T₁, 0 < (a e : ℝ)) ∨ (∀ e ∈ T₁, (a e : ℝ) < 0)) →
      (∀ e ∈ T₁, (μ / 2) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.1 = e.1)).card : ℝ) ∧
        (μ / 2) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.2.2 = e.2.2)).card : ℝ)) →
      ∃ T ⊆ T₁, ρ * (S.card : ℝ) ^ 2 ≤ T.card ∧
        ∃ ψ : ℝ² → ℝ, ∀ e ∈ T, Real.log |(a e : ℝ)| = ψ (e.1 : ℝ²) - ψ (e.2.2 : ℝ²)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2.H2 := by
  intro hcore hlog ρ₀ hρ₀
  obtain ⟨ρ, hρ, N, hN⟩ := hlog (ρ₀ / 4) (by linarith)
  refine ⟨ρ, hρ, N, ?_⟩
  intro S hS hcap T₀ a b hmark hcard
  obtain ⟨hED, hInj, hPts, ⟨c, hc⟩, hBary⟩ := hmark
  obtain ⟨T₁, hT₁sub, hT₁card, hsign, hdeg⟩ := hcore S T₀ a ρ₀ hρ₀ hcard
  have hED₁ : ExplicitDisjoint T₁ :=
    ⟨fun _ _ _ _ h₁ h₂ => hED.inj₀ (hT₁sub h₁) (hT₁sub h₂),
     fun _ _ _ _ h₁ h₂ => hED.inj₁ (hT₁sub h₁) (hT₁sub h₂),
     fun _ _ _ _ h₁ h₂ => hED.inj₂ (hT₁sub h₁) (hT₁sub h₂)⟩
  have hmark₁ : ExplicitDisjoint T₁ ∧
      (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
      (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
      (∃ c : ℝ² → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
      (∀ e ∈ T₁, (a e : ℝ) + (b e : ℝ) = 1 ∧
        (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²)) :=
    ⟨hED₁, hInj.mono (Finset.coe_subset.mpr hT₁sub), fun e he => hPts e (hT₁sub he),
     ⟨c, fun e he => hc e (hT₁sub he)⟩, fun e he => hBary e (hT₁sub he)⟩
  have hdeg₁ : ∀ e ∈ T₁,
      ((ρ₀ / 4) / 2) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.1 = e.1)).card : ℝ) ∧
      ((ρ₀ / 4) / 2) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.2.2 = e.2.2)).card : ℝ) := by
    intro e he
    obtain ⟨hL, hR⟩ := hdeg e he
    exact ⟨by linarith, by linarith⟩
  obtain ⟨T, hTsub, hTcard, ψ, hψ⟩ := hN S hS hcap T₁ a b hmark₁ hT₁card hsign hdeg₁
  refine ⟨T, hTsub.trans hT₁sub, hTcard, ?_⟩
  have hdiv : ∀ u v : ℝˣ, u / v * v = u := fun u v => by simp [div_eq_mul_inv]
  have hφ : ∃ φ : ℝ² → ℝˣ, ∀ e ∈ T, a e = φ (e.1 : ℝ²) / φ (e.2.2 : ℝ²) := by
    rcases hsign with hpos | hneg
    · refine ⟨fun x => Units.mk0 (Real.exp (ψ x)) (Real.exp_ne_zero _), ?_⟩
      intro e he
      have hpa : 0 < (a e : ℝ) := hpos e (hTsub he)
      have hlog_e : Real.log (a e : ℝ) = ψ (e.1 : ℝ²) - ψ (e.2.2 : ℝ²) := by
        simpa only [abs_of_pos hpa] using hψ e he
      dsimp only
      apply mul_right_cancel (b := Units.mk0 (Real.exp (ψ (e.2.2 : ℝ²))) (Real.exp_ne_zero _))
      rw [hdiv]
      apply Units.ext
      simp only [Units.val_mul, Units.val_mk0]
      rw [← Real.exp_log hpa, ← Real.exp_add, hlog_e, sub_add_cancel]
    · refine ⟨fun x => if c x = 0
        then Units.mk0 (-Real.exp (ψ x)) (neg_ne_zero.mpr (Real.exp_ne_zero _))
        else Units.mk0 (Real.exp (ψ x)) (Real.exp_ne_zero _), ?_⟩
      intro e he
      have hna : (a e : ℝ) < 0 := hneg e (hTsub he)
      have hna' : 0 < -(a e : ℝ) := neg_pos.mpr hna
      have hlog_e : Real.log (-(a e : ℝ)) = ψ (e.1 : ℝ²) - ψ (e.2.2 : ℝ²) := by
        simpa only [abs_of_neg hna] using hψ e he
      have hc0 : c (e.1 : ℝ²) = 0 := (hc e (hT₁sub (hTsub he))).1
      have hc2 : c (e.2.2 : ℝ²) ≠ 0 := by
        rw [(hc e (hT₁sub (hTsub he))).2.2]
        decide
      dsimp only
      simp only [hc0, hc2, ↓reduceIte]
      apply mul_right_cancel (b := Units.mk0 (Real.exp (ψ (e.2.2 : ℝ²))) (Real.exp_ne_zero _))
      rw [hdiv]
      apply Units.ext
      simp only [Units.val_mul, Units.val_mk0]
      have ha_eq : (a e : ℝ) = -Real.exp (ψ (e.1 : ℝ²) - ψ (e.2.2 : ℝ²)) := by
        rw [← hlog_e, Real.exp_log hna', neg_neg]
      rw [ha_eq, neg_mul, ← Real.exp_add, sub_add_cancel]
  obtain ⟨φ, hφ⟩ := hφ
  have hinv : ∀ p q : ℝ² × ℝˣ,
      Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
        ∃ e ∈ T, (e.2.2 : ℝ²) = p.1 ∧ (e.1 : ℝ²) = q.1 ∧ a e = q.2 / p.2) p q →
      p.2 / φ p.1 = q.2 / φ q.1 := by
    intro p q hr
    induction hr with
    | rel p q h =>
      obtain ⟨e, he, hp, hq, ha⟩ := h
      have h1 : a e = φ q.1 / φ p.1 := by
        rw [← hp, ← hq]
        exact hφ e he
      have h2 : q.2 / p.2 = φ q.1 / φ p.1 := ha.symm.trans h1
      calc
        p.2 / φ p.1 = (φ q.1 / φ p.1) * (p.2 / φ q.1) := by
          simp only [div_eq_mul_inv]
          rw [mul_comm (φ q.1), mul_comm p.2, mul_assoc, ← mul_assoc (φ q.1)]
          simp [mul_comm]
        _ = (q.2 / p.2) * (p.2 / φ q.1) := by rw [← h2]
        _ = q.2 / φ q.1 := by
          simp only [div_eq_mul_inv]
          rw [mul_assoc, ← mul_assoc p.2⁻¹]
          simp
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  intro x i j h
  have hi : i / φ x = j / φ x := hinv (x, i) (x, j) h
  exact mul_right_cancel (by simpa only [div_eq_mul_inv] using hi)

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3
