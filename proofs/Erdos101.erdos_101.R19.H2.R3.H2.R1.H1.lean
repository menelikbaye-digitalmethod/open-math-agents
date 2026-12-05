import OMAReductions.R_Erdos101_erdos_101_R19_H2_R3_H2_R1

namespace OMA.S101tc

/-- One peeling comparison: if removing the vertex selected by `p` does not increase the
potential, then the vertex has degree at least `τ`. -/
lemma deg_step {ι : Type*} (R R0 : Finset ι) (p : ι → Prop) [DecidablePred p] (τ : ℝ)
    (k k0 : ℕ)
    (hR0 : R0 = R.filter (fun t => ¬ p t)) (hk : k0 + 1 = k)
    (hmax : (R0.card : ℝ) - τ * (k0 : ℝ) ≤ (R.card : ℝ) - τ * (k : ℝ)) :
    τ ≤ ((R.filter p).card : ℝ) := by
  have h1 : (R.filter p).card + (R.filter (fun t => ¬ p t)).card = R.card :=
    Finset.card_filter_add_card_filter_not (s := R) p
  have h2 : ((R.filter p).card : ℝ) + (R0.card : ℝ) = (R.card : ℝ) := by
    rw [hR0]; exact_mod_cast h1
  have h3 : (k : ℝ) = (k0 : ℝ) + 1 := by rw [← hk]; push_cast; ring
  rw [h3] at hmax
  linarith

/-- Minimum-degree core of a tripartite 3-graph via a potential maximiser. -/
lemma core {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Finset α) (B : Finset β) (C : Finset γ) (T : Finset (α × β × γ)) (τ : ℝ) (hτ : 0 ≤ τ)
    (hT : T ⊆ A ×ˢ B ×ˢ C) :
    ∃ (A' : Finset α) (B' : Finset β) (C' : Finset γ) (T' : Finset (α × β × γ)),
      A' ⊆ A ∧ B' ⊆ B ∧ C' ⊆ C ∧ T' ⊆ T ∧ T' ⊆ A' ×ˢ B' ×ˢ C' ∧
      (T.card : ℝ) - τ * ((A.card + B.card + C.card : ℕ) : ℝ) ≤ T'.card ∧
      (∀ a ∈ A', τ ≤ (T'.filter (fun t => t.1 = a)).card) ∧
      (∀ b ∈ B', τ ≤ (T'.filter (fun t => t.2.1 = b)).card) ∧
      (∀ x ∈ C', τ ≤ (T'.filter (fun t => t.2.2 = x)).card) := by
  have hfull : (A, B, C) ∈ A.powerset ×ˢ B.powerset ×ˢ C.powerset :=
    Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl A),
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl B),
        Finset.mem_powerset.mpr (Finset.Subset.refl C)⟩⟩
  have hne : (A.powerset ×ˢ B.powerset ×ˢ C.powerset).Nonempty := ⟨(A, B, C), hfull⟩
  obtain ⟨⟨A', B', C'⟩, hX, hmax⟩ :=
    Finset.exists_max_image (A.powerset ×ˢ B.powerset ×ˢ C.powerset)
      (fun X : Finset α × Finset β × Finset γ =>
        (((T.filter (fun t => t.1 ∈ X.1 ∧ t.2.1 ∈ X.2.1 ∧ t.2.2 ∈ X.2.2)).card : ℝ)
          - τ * ((X.1.card + X.2.1.card + X.2.2.card : ℕ) : ℝ))) hne
  obtain ⟨hA', hBC'⟩ := Finset.mem_product.mp hX
  obtain ⟨hB', hC'⟩ := Finset.mem_product.mp hBC'
  have hA'A : A' ⊆ A := Finset.mem_powerset.mp hA'
  have hB'B : B' ⊆ B := Finset.mem_powerset.mp hB'
  have hC'C : C' ⊆ C := Finset.mem_powerset.mp hC'
  refine ⟨A', B', C', T.filter (fun t => t.1 ∈ A' ∧ t.2.1 ∈ B' ∧ t.2.2 ∈ C'),
    hA'A, hB'B, hC'C, Finset.filter_subset _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_product.mpr ⟨h1, Finset.mem_product.mpr ⟨h2, h3⟩⟩
  · have h : (((T.filter (fun t => t.1 ∈ A ∧ t.2.1 ∈ B ∧ t.2.2 ∈ C)).card : ℝ)
          - τ * ((A.card + B.card + C.card : ℕ) : ℝ))
        ≤ (((T.filter (fun t => t.1 ∈ A' ∧ t.2.1 ∈ B' ∧ t.2.2 ∈ C')).card : ℝ)
          - τ * ((A'.card + B'.card + C'.card : ℕ) : ℝ)) :=
      hmax (A, B, C) hfull
    have hres : T.filter (fun t => t.1 ∈ A ∧ t.2.1 ∈ B ∧ t.2.2 ∈ C) = T := by
      apply Finset.filter_true_of_mem
      intro t ht
      obtain ⟨h1, h23⟩ := Finset.mem_product.mp (hT ht)
      obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23
      exact ⟨h1, h2, h3⟩
    rw [hres] at h
    have hnn : 0 ≤ τ * ((A'.card + B'.card + C'.card : ℕ) : ℝ) :=
      mul_nonneg hτ (Nat.cast_nonneg _)
    linarith
  · intro a ha
    have h : (((T.filter (fun t => t.1 ∈ A'.erase a ∧ t.2.1 ∈ B' ∧ t.2.2 ∈ C')).card : ℝ)
          - τ * (((A'.erase a).card + B'.card + C'.card : ℕ) : ℝ))
        ≤ (((T.filter (fun t => t.1 ∈ A' ∧ t.2.1 ∈ B' ∧ t.2.2 ∈ C')).card : ℝ)
          - τ * ((A'.card + B'.card + C'.card : ℕ) : ℝ)) :=
      hmax (A'.erase a, B', C') (Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset a A').trans hA'A),
          Finset.mem_product.mpr ⟨hB', hC'⟩⟩)
    refine deg_step _ _ (fun t : α × β × γ => t.1 = a) τ _ _ ?_ ?_ h
    · ext t
      simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
      tauto
    · rw [Finset.card_erase_of_mem ha]
      have hpos := Finset.card_pos.mpr ⟨a, ha⟩
      omega
  · intro b hb
    have h : (((T.filter (fun t => t.1 ∈ A' ∧ t.2.1 ∈ B'.erase b ∧ t.2.2 ∈ C')).card : ℝ)
          - τ * ((A'.card + (B'.erase b).card + C'.card : ℕ) : ℝ))
        ≤ (((T.filter (fun t => t.1 ∈ A' ∧ t.2.1 ∈ B' ∧ t.2.2 ∈ C')).card : ℝ)
          - τ * ((A'.card + B'.card + C'.card : ℕ) : ℝ)) :=
      hmax (A', B'.erase b, C') (Finset.mem_product.mpr
        ⟨hA', Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr ((Finset.erase_subset b B').trans hB'B), hC'⟩⟩)
    refine deg_step _ _ (fun t : α × β × γ => t.2.1 = b) τ _ _ ?_ ?_ h
    · ext t
      simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
      tauto
    · rw [Finset.card_erase_of_mem hb]
      have hpos := Finset.card_pos.mpr ⟨b, hb⟩
      omega
  · intro x hx
    have h : (((T.filter (fun t => t.1 ∈ A' ∧ t.2.1 ∈ B' ∧ t.2.2 ∈ C'.erase x)).card : ℝ)
          - τ * ((A'.card + B'.card + (C'.erase x).card : ℕ) : ℝ))
        ≤ (((T.filter (fun t => t.1 ∈ A' ∧ t.2.1 ∈ B' ∧ t.2.2 ∈ C')).card : ℝ)
          - τ * ((A'.card + B'.card + C'.card : ℕ) : ℝ)) :=
      hmax (A', B', C'.erase x) (Finset.mem_product.mpr
        ⟨hA', Finset.mem_product.mpr
          ⟨hB', Finset.mem_powerset.mpr ((Finset.erase_subset x C').trans hC'C)⟩⟩)
    refine deg_step _ _ (fun t : α × β × γ => t.2.2 = x) τ _ _ ?_ ?_ h
    · ext t
      simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
      tauto
    · rw [Finset.card_erase_of_mem hx]
      have hpos := Finset.card_pos.mpr ⟨x, hx⟩
      omega

end OMA.S101tc

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R3_H2_R1.H1 := by
  classical
  intro ρ hρ A B C T hT hcard
  have hN : (0 : ℝ) ≤ ((A.card + B.card + C.card : ℕ) : ℝ) := Nat.cast_nonneg _
  have hτ : 0 ≤ (ρ / 2) * ((A.card + B.card + C.card : ℕ) : ℝ) ^ 2 := by positivity
  obtain ⟨A', B', C', T', hA, hB, hC, hTT, hTp, hsz, hdA, hdB, hdC⟩ :=
    OMA.S101tc.core A B C T _ hτ hT
  refine ⟨A', B', C', T', hA, hB, hC, hTT, hTp, ?_, ?_, ?_, ?_⟩
  · have hcube : (ρ / 2) * ((A.card + B.card + C.card : ℕ) : ℝ) ^ 2
        * ((A.card + B.card + C.card : ℕ) : ℝ)
        = (ρ / 2) * ((A.card + B.card + C.card : ℕ) : ℝ) ^ 3 := by ring
    linarith
  · intro a ha
    convert hdA a ha
  · intro b hb
    convert hdB b hb
  · intro x hx
    convert hdC x hx
