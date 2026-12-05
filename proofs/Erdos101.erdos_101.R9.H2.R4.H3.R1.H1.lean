import OMAReductions.R_Erdos101_erdos_101_R9_H2_R4_H3_R1
import Mathlib
namespace OMAProof79870H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R9_H2_R4_H3_R1.H1 := by
  intro V W hV0 hVprop hcap hW hWprop
  classical
  have hpv : ∀ v ∈ V, (Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X +
      Polynomial.C (v 2) * Polynomial.X ^ 2 : Polynomial ℝ) ≠ 0 := by
    intro v hv h
    apply hV0 v hv
    have h0 := congrArg (fun p => Polynomial.coeff p 0) h
    have h1 := congrArg (fun p => Polynomial.coeff p 1) h
    have h2 := congrArg (fun p => Polynomial.coeff p 2) h
    simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at h0 h1 h2
    funext i; fin_cases i <;> simp [h0, h1, h2]
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    (V.biUnion (fun v => (Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X +
      Polynomial.C (v 2) * Polynomial.X ^ 2 : Polynomial ℝ).roots.toFinset) ∪
     W.image (fun w => w 1 / w 0))
  obtain ⟨A, hAd⟩ : ∃ A : (Fin 3 → ℝ) → ℝ, ∀ v, A v = v 0 + t * v 1 + t ^ 2 * v 2 :=
    ⟨_, fun _ => rfl⟩
  have hA : ∀ v ∈ V, A v ≠ 0 := by
    intro v hv h
    apply ht
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hpv v hv), Polynomial.IsRoot.def]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    rw [hAd] at h
    linear_combination h
  have hab : ∀ w ∈ W, w 1 - t * w 0 ≠ 0 ∨ w 2 - t ^ 2 * w 0 ≠ 0 := by
    intro w hw
    by_contra hcon
    push_neg at hcon
    obtain ⟨e0, e1⟩ := hcon
    by_cases hw00 : w 0 = 0
    · apply (hW w hw).1
      rw [hw00] at e0 e1
      funext i; fin_cases i
      · exact hw00
      · show w 1 = 0; linarith
      · show w 2 = 0; linarith
    · apply ht
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hw, ?_⟩)
      field_simp
      linarith
  have chart : ∀ u ∈ V, ∀ v ∈ V, u 1 / A u = v 1 / A v → u 2 / A u = v 2 / A v → u = v := by
    intro u hu v hv h0 h1
    rw [div_eq_div_iff (hA u hu) (hA v hv)] at h0 h1
    by_contra hne
    apply hVprop u hu v hv hne (A u / A v)
    have hAv := hA v hv
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hAv]
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [hAd, hAd] at *
      linear_combination (-t) * h0 + (-t ^ 2) * h1
    · simp only [Fin.mk_one]; linear_combination h0
    · show u 2 * A v = A u * v 2; linear_combination h1
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
    (((V ×ˢ V).filter (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        p.1 2 / A p.1 ≠ p.2 2 / A p.2)).image
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        -(p.1 1 / A p.1 - p.2 1 / A p.2) / (p.1 2 / A p.1 - p.2 2 / A p.2)) ∪
     (W.filter (fun w => w 1 - t * w 0 ≠ 0)).image
      (fun w => (w 2 - t ^ 2 * w 0) / (w 1 - t * w 0)))
  have hd : ∀ w ∈ W, (w 2 - t ^ 2 * w 0) - (w 1 - t * w 0) * s ≠ 0 := by
    intro w hw h
    by_cases ha : w 1 - t * w 0 = 0
    · rw [ha, zero_mul, sub_zero] at h
      exact ((hab w hw).resolve_left (not_not.mpr ha)) h
    · apply hs
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, ha⟩, ?_⟩)
      rw [div_eq_iff ha]; linarith
  let F : (Fin 3 → ℝ) → ℝ × ℝ := fun v => (v 1 / A v + s * (v 2 / A v), v 2 / A v)
  let G : (Fin 3 → ℝ) → ℝ × ℝ := fun w =>
    (-(w 1 - t * w 0) / ((w 2 - t ^ 2 * w 0) - (w 1 - t * w 0) * s),
     -(w 0) / ((w 2 - t ^ 2 * w 0) - (w 1 - t * w 0) * s))
  have injF : Set.InjOn F (V : Set (Fin 3 → ℝ)) := by
    intro u hu v hv he
    simp only [F, Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    rw [h2] at h1
    exact chart u hu v hv (by linarith) h2
  have hinc : ∀ w ∈ W, ∀ v ∈ V,
      ((F v).2 = (G w).1 * (F v).1 + (G w).2 ↔ w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) := by
    intro w hw v hv
    have hAv := hA v hv
    have hdw := hd w hw
    have e : (G w).1 * (F v).1 + (G w).2 - (F v).2 = -(w 0 * v 0 + w 1 * v 1 + w 2 * v 2) /
        (A v * ((w 2 - t ^ 2 * w 0) - (w 1 - t * w 0) * s)) := by
      simp only [F, G]
      field_simp
      simp only [hAd]
      ring
    have hden : A v * ((w 2 - t ^ 2 * w 0) - (w 1 - t * w 0) * s) ≠ 0 := mul_ne_zero hAv hdw
    constructor
    · intro h
      have h0 : -(w 0 * v 0 + w 1 * v 1 + w 2 * v 2) /
          (A v * ((w 2 - t ^ 2 * w 0) - (w 1 - t * w 0) * s)) = 0 := by rw [← e]; linarith
      rcases div_eq_zero_iff.mp h0 with h1 | h1
      · linarith
      · exact absurd h1 hden
    · intro h
      have h0 : (G w).1 * (F v).1 + (G w).2 - (F v).2 = 0 := by rw [e, h]; simp
      linarith
  have injG : Set.InjOn G (W : Set (Fin 3 → ℝ)) := by
    intro w hw w' hw' he
    simp only [G, Prod.mk.injEq] at he
    have hdw := hd w hw
    have hdw' := hd w' hw'
    obtain ⟨e1, e2⟩ := he
    rw [neg_div, neg_div, neg_inj, div_eq_div_iff hdw hdw'] at e1 e2
    by_contra hne
    apply hWprop w hw w' hw' hne (((w 2 - t ^ 2 * w 0) - (w 1 - t * w 0) * s) /
      ((w' 2 - t ^ 2 * w' 0) - (w' 1 - t * w' 0) * s))
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hdw']
    fin_cases i
    · show w 0 * _ = _ * w' 0; linear_combination e2
    · show w 1 * _ = _ * w' 1; linear_combination e1 + t * e2
    · show w 2 * _ = _ * w' 2; linear_combination s * e1 + t ^ 2 * e2
  have hfst : Set.InjOn Prod.fst ((V.image F : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
    intro p hp q hq he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
    simp only [F] at he
    by_cases hy : v 2 / A v = u 2 / A u
    · simp only [F, Prod.mk.injEq]
      exact ⟨he, hy⟩
    · exfalso; apply hs
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(v, u), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hv, hu⟩, hy⟩, ?_⟩)
      show -(v 1 / A v - u 1 / A u) / (v 2 / A v - u 2 / A u) = s
      rw [div_eq_iff (sub_ne_zero.mpr hy)]
      linarith
  have hcap' : ∀ m b : ℝ, ((V.image F).filter (fun p => p.2 = m * p.1 + b)).card ≤ 4 := by
    intro m b
    have hw0 : (![b, m + t * b, (m * s - 1) + t ^ 2 * b] : Fin 3 → ℝ) ≠ 0 := by
      intro h
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      have e2 := congrFun h 2
      simp at e0 e1 e2
      rw [e0] at e1 e2
      simp at e1
      rw [e1] at e2
      simp at e2
    rw [Finset.filter_image]
    refine Finset.card_image_le.trans ((Finset.card_le_card ?_).trans (hcap _ hw0))
    intro v hv
    obtain ⟨hvV, hvL⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨hvV, ?_⟩
    have hAv := hA v hvV
    have e : (F v).2 - (m * (F v).1 + b) = -(b * v 0 + (m + t * b) * v 1 +
        ((m * s - 1) + t ^ 2 * b) * v 2) / A v := by
      simp only [F]
      field_simp
      simp only [hAd]
      ring
    have h0 : -(b * v 0 + (m + t * b) * v 1 + ((m * s - 1) + t ^ 2 * b) * v 2) / A v = 0 := by
      rw [← e]; linarith
    rcases div_eq_zero_iff.mp h0 with h1 | h1
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      linarith
    · exact absurd h1 hAv
  have hcnt : ∀ w ∈ W, (V.image F).filter (fun p => p.2 = (G w).1 * p.1 + (G w).2) =
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).image F := by
    intro w hw
    ext p
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, h⟩
      exact ⟨v, ⟨hv, (hinc w hw v hv).mp h⟩, rfl⟩
    · rintro ⟨v, ⟨hv, h⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, (hinc w hw v hv).mpr h⟩
  refine ⟨V.image F, W.image G, Finset.card_image_of_injOn injF, Finset.card_image_of_injOn injG,
    hfst, hcap', ?_⟩
  intro l hl
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hl
  rw [hcnt w hw, Finset.card_image_of_injOn (injF.mono (fun v hv => (Finset.mem_filter.mp hv).1))]
  exact (hW w hw).2

end OMAProof79870H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R4_H3_R1.H1 := OMAProof79870H1.main
