import FormalConjectures.Wikipedia.SidorenkoConjecture

-- Problem: Sidorenko's conjecture (1993) — complete bipartite graphs, graphon form (shorter proof)
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/SidorenkoConjecture.lean:133 (declaration SidorenkoConjecture.sidorenko_completeBipartiteGraph_graphon)
-- Credit: @mariabitsch, proof written by Claude Opus 5.5 (first solve: @TheWaler)

/-!
# Sidorenko's inequality for `K_{A,B}` in a graphon

`L` is Jensen's inequality for `t ↦ t ^ k` on a product of probability spaces:
`(∫∫ h) ^ k ≤ ∫ x, (∫ y, h (x, y)) ^ k` for measurable `h` with values in `[0, 1]`.

The edges of `K_{A,B}` are `s(inl a, inr b)`, so there are `|A| |B|` of them and
`t(K_{A,B}, W) = ∫ x, F x ^ |B|` with `F x = ∫ u, ∏ a, W (x a, u)`. Writing
`G u = ∫ v, W (v, u)`, Fubini gives `∫ F = ∫ G ^ |A|` and `p = ∫ G`. Then `L` twice:
`p ^ (|A| |B|) = (p ^ |A|) ^ |B| ≤ (∫ G ^ |A|) ^ |B| = (∫ F) ^ |B| ≤ ∫ F ^ |B|`.
-/

open MeasureTheory Finset SimpleGraph LimitObjects Fintype

namespace OMA.Sid

lemma L {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {h : X × Y → ℝ} (hm : Measurable h)
    (h0 : ∀ p, 0 ≤ h p) (h1 : ∀ p, h p ≤ 1) (k : ℕ) :
    (∫ x, ∫ y, h (x, y) ∂ν ∂μ) ^ k ≤ ∫ x, (∫ y, h (x, y) ∂ν) ^ k ∂μ := by
  have F0 x : 0 ≤ ∫ y, h (x, y) ∂ν := integral_nonneg fun y => h0 _
  have F1 x : ∫ y, h (x, y) ∂ν ≤ 1 := (integral_mono (.of_mem_Icc 0 1 (hm.comp measurable_prodMk_left).aemeasurable (ae_of_all _ fun y => ⟨h0 _, h1 _⟩)) (integrable_const 1) fun y => h1 _).trans (by simp)
  have Fm : Measurable fun x => ∫ y, h (x, y) ∂ν := hm.stronglyMeasurable.integral_prod_right'.measurable
  exact (convexOn_pow k).map_integral_le (continuous_pow k).continuousOn isClosed_Ici (ae_of_all _ F0)
    (.of_mem_Icc 0 1 Fm.aemeasurable (ae_of_all _ fun x => ⟨F0 x, F1 x⟩))
    (.of_mem_Icc 0 1 (Fm.pow_const k).aemeasurable (ae_of_all _ fun x => ⟨pow_nonneg (F0 x) k, pow_le_one₀ (F0 x) (F1 x)⟩))

end OMA.Sid

open OMA.Sid in
theorem OMA.solution : type_of% @SidorenkoConjecture.sidorenko_completeBipartiteGraph_graphon := by
  intro A B _ _ _ _ W
  have w0 p : 0 ≤ (W p : ℝ) := (W p).2.1
  have w1 p : (W p : ℝ) ≤ 1 := (W p).2.2
  have wm := W.measurable
  have hi : Function.Injective fun p : A × B => (s(Sum.inl p.1, Sum.inr p.2) : Sym2 (A ⊕ B)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h; simpa [Sym2.eq_iff] using h
  have hE : ∀ {_ : Fintype (completeBipartiteGraph A B).edgeSet}, (completeBipartiteGraph A B).edgeFinset = univ.image fun p : A × B => s(Sum.inl p.1, Sum.inr p.2) :=
    coe_injective (by simpa using edgeSet_completeBipartiteGraph)
  have hm : Measurable fun p : (A → UnitInterval) × UnitInterval => ∏ a, (W (p.1 a, p.2) : ℝ) := by fun_prop
  rw [graphonHomDensity, graphonEdgeDensity, hE, card_image_of_injective _ hi, card_univ, card_prod, pow_mul]
  simp only [graphonHomIntegrand, hE, prod_image fun p _ q _ h => hi h]
  rw [← (measurePreserving_sumPiEquivProdPi_symm fun _ => volume).integral_comp']
  simp only [Graphon.evalEdge, Sym2.lift_mk, Fintype.prod_prod_type_right]
  have P0 (x : A → UnitInterval) u : 0 ≤ ∏ a : A, (W (x a, u) : ℝ) := prod_nonneg fun _ _ => w0 _
  have P1 (x : A → UnitInterval) u : ∏ a : A, (W (x a, u) : ℝ) ≤ 1 := prod_le_one (fun _ _ => w0 _) fun _ _ => w1 _
  calc _ ≤ (∫ x : A → UnitInterval, ∫ u, ∏ a, (W (x a, u) : ℝ)) ^ card B := by
        refine pow_le_pow_left₀ (pow_nonneg (integral_nonneg w0) _) ?_ _
        rw [integral_prod_symm _ (.of_mem_Icc 0 1 (by fun_prop) (ae_of_all _ fun p => ⟨w0 p, w1 p⟩)),
          integral_integral_swap (f := fun (x : A → UnitInterval) u => ∏ a, (W (x a, u) : ℝ)) (.of_mem_Icc 0 1 hm.aemeasurable (ae_of_all _ fun p => ⟨P0 p.1 p.2, P1 p.1 p.2⟩))]
        exact (L (h := fun q => (W q.swap : ℝ)) (by fun_prop) (fun _ => w0 _) (fun _ => w1 _) _).trans_eq
          (integral_congr_ae (ae_of_all _ fun u => (integral_fintype_prod_eq_pow (fun v => (W (v, u) : ℝ))).symm))
    _ ≤ _ := L hm (fun _ => P0 _ _) (fun _ => P1 _ _) _
    _ = _ := by
        rw [integral_prod _ (.of_mem_Icc 0 1 (by fun_prop) (ae_of_all _ fun x => ⟨prod_nonneg fun _ _ => P0 _ _, prod_le_one (fun _ _ => P0 _ _) fun _ _ => P1 _ _⟩))]
        exact integral_congr_ae (ae_of_all _ fun x => (integral_fintype_prod_eq_pow _).symm)
