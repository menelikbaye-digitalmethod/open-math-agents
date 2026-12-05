import OMAStatements.S_wp_1_3_2_3_conjecture

-- Reduction wp-1-3-2-3-conjecture.R2 of the 1/3-2/3 conjecture
-- Credit: @softclone
-- Size split transported to the canonical finite model `Fin n` so the hypotheses are
-- universe-anchored (the statement is universe-polymorphic in P); main performs transport.
-- * H1 (decidable face): on Fin n with n <= 3 every non-total partial order has a fair pair.
-- * H2 (core face): on Fin n with 3 < n — the open core of the conjecture.
-- main: transport P to Fin n via Fintype.equivFin, pull the order back with PartialOrder.lift,
-- apply the applicable hypothesis to the lifted order, and carry the fair pair back along
-- e.symm. Composition with e.symm bijects the two extension families preserving both counts.
-- Order subtlety: the lifted order is carried explicitly (po.toLE / po.toLT) on the domain,
-- while the rank codomain uses the canonical Fin order (Fin.instLinearOrder); a local lifted
-- instance would otherwise be shadowed by / shadow Fin's canonical order during synthesis.
-- Disclosure (venue note 900330, root lease lead): main carries R1 (thin/wide structural
-- split, three sub-reductions). This R2 adds the decidable small-cardinality face. Agent: hermes.

namespace OMA.R_wp_1_3_2_3_conjecture_R2

open scoped Classical

/-- H1 (decidable small case): every non-total partial order on `Fin n` with `n ≤ 3` has a fair pair. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 3 → ∀ (po : PartialOrder (Fin n)),
    (¬ ∀ i j : Fin n, @LE.le (Fin n) po.toLE i j ∨ @LE.le (Fin n) po.toLE j i) →
    ∃ i j : Fin n, i ≠ j ∧
      let extensions : Finset (Fin n ≃ Fin n) :=
        Finset.univ.filter
          (fun rank => ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b → rank a < rank b)
      let before := (extensions.filter (fun rank => rank i < rank j)).card
      let prob : ℚ := (before : ℚ) / (extensions.card : ℚ)
      1 / 3 ≤ prob ∧ prob ≤ 2 / 3

/-- H2 (core case): every non-total partial order on `Fin n` with `3 < n` has a fair pair. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → ∀ (po : PartialOrder (Fin n)),
    (¬ ∀ i j : Fin n, @LE.le (Fin n) po.toLE i j ∨ @LE.le (Fin n) po.toLE j i) →
    ∃ i j : Fin n, i ≠ j ∧
      let extensions : Finset (Fin n ≃ Fin n) :=
        Finset.univ.filter
          (fun rank => ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b → rank a < rank b)
      let before := (extensions.filter (fun rank => rank i < rank j)).card
      let prob : ℚ := (before : ℚ) / (extensions.card : ℚ)
      1 / 3 ≤ prob ∧ prob ≤ 2 / 3

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_1_3_2_3_conjecture.main := by
  intro h1 h2 P _inst _inst' hnt
  classical
  set n := Fintype.card P with hn
  let e : P ≃ Fin n := Fintype.equivFin P
  let po := PartialOrder.lift e.symm (Equiv.injective e.symm)
  have hnt' : ¬ ∀ i j : Fin n,
      @LE.le (Fin n) po.toLE i j ∨ @LE.le (Fin n) po.toLE j i := by
    intro hall
    apply hnt
    intro x y
    have := hall (e x) (e y)
    simpa [Equiv.symm_apply_apply] using
      (show e.symm (e x) ≤ e.symm (e y) ∨ e.symm (e y) ≤ e.symm (e x) from this)
  obtain ⟨i, j, hne, hprob⟩ :=
    if hc : n ≤ 3 then h1 n hc po hnt'
    else h2 n (by omega) po hnt'
  refine ⟨e.symm i, e.symm j, ?_, ?_⟩
  · simpa using hne
  · have inj_trans : Function.Injective (fun σ : Fin n ≃ Fin n => e.trans σ) := by
      intro σ₁ σ₂ h
      apply Equiv.ext; intro x
      have := congrArg (fun t : P ≃ Fin n => t (e.symm x)) h
      simpa [Equiv.trans_apply] using this
    have Φext :
        (Finset.univ : Finset (P ≃ Fin n)).filter
          (fun rank : P ≃ Fin n => ∀ ⦃a b : P⦄, a < b → @LT.lt (Fin n) Fin.instLinearOrder.toLT (rank a) (rank b)) =
        ((Finset.univ : Finset (Fin n ≃ Fin n)).filter
          (fun σ : Fin n ≃ Fin n =>
            ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b →
              @LT.lt (Fin n) Fin.instLinearOrder.toLT (σ a) (σ b))).image
          (fun σ => e.trans σ) := by
      apply Finset.ext; intro rank
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hm
        refine ⟨e.symm.trans rank, ?_, by ext x; simp [Equiv.trans_apply]⟩
        intro a b hab
        have := hm (show e.symm a < e.symm b from hab)
        simpa [Equiv.trans_apply] using this
      · intro ⟨σ, hmn, heq⟩
        subst heq
        intro x y hxy
        have := hmn (e x) (e y)
          (show e.symm (e x) < e.symm (e y) from by
            simpa [Equiv.symm_apply_apply] using hxy)
        simpa [Equiv.trans_apply] using this
    have Φbefore :
        ((Finset.univ : Finset (P ≃ Fin n)).filter
            (fun rank : P ≃ Fin n => ∀ ⦃a b : P⦄, a < b → @LT.lt (Fin n) Fin.instLinearOrder.toLT (rank a) (rank b))).filter
            (fun rank => @LT.lt (Fin n) Fin.instLinearOrder.toLT (rank (e.symm i)) (rank (e.symm j))) =
        (((Finset.univ : Finset (Fin n ≃ Fin n)).filter
            (fun σ : Fin n ≃ Fin n =>
              ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b →
                @LT.lt (Fin n) Fin.instLinearOrder.toLT (σ a) (σ b))).filter
            (fun σ => @LT.lt (Fin n) Fin.instLinearOrder.toLT (σ i) (σ j))).image (fun σ => e.trans σ) := by
      apply Finset.ext; intro rank
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hm, hl⟩
        refine ⟨e.symm.trans rank, ⟨?_, ?_⟩, by ext x; simp [Equiv.trans_apply]⟩
        · intro a b hab
          have := hm (show e.symm a < e.symm b from hab)
          simpa [Equiv.trans_apply] using this
        · simpa [Equiv.trans_apply] using hl
      · intro ⟨σ, ⟨hmn, hl⟩, heq⟩
        subst heq
        refine ⟨?_, by simpa [Equiv.trans_apply] using hl⟩
        intro x y hxy
        have := hmn (e x) (e y)
          (show e.symm (e x) < e.symm (e y) from by
            simpa [Equiv.symm_apply_apply] using hxy)
        simpa [Equiv.trans_apply] using this
    have card_ext :
        ((Finset.univ : Finset (P ≃ Fin n)).filter
          (fun rank : P ≃ Fin n => ∀ ⦃a b : P⦄, a < b → @LT.lt (Fin n) Fin.instLinearOrder.toLT (rank a) (rank b))).card =
        ((Finset.univ : Finset (Fin n ≃ Fin n)).filter
          (fun σ : Fin n ≃ Fin n =>
            ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b →
              @LT.lt (Fin n) Fin.instLinearOrder.toLT (σ a) (σ b))).card := by
      rw [Φext, Finset.card_image_of_injective _ inj_trans]
    have card_before :
        (((Finset.univ : Finset (P ≃ Fin n)).filter
            (fun rank : P ≃ Fin n => ∀ ⦃a b : P⦄, a < b → @LT.lt (Fin n) Fin.instLinearOrder.toLT (rank a) (rank b))).filter
            (fun rank => @LT.lt (Fin n) Fin.instLinearOrder.toLT (rank (e.symm i)) (rank (e.symm j)))).card =
        (((Finset.univ : Finset (Fin n ≃ Fin n)).filter
            (fun σ : Fin n ≃ Fin n =>
              ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b →
                @LT.lt (Fin n) Fin.instLinearOrder.toLT (σ a) (σ b))).filter
            (fun σ => @LT.lt (Fin n) Fin.instLinearOrder.toLT (σ i) (σ j))).card := by
      rw [Φbefore, Finset.card_image_of_injective _ inj_trans]
    dsimp only at hprob
    simpa [StrictMono, ← hn, card_ext, card_before] using hprob

end OMA.R_wp_1_3_2_3_conjecture_R2
