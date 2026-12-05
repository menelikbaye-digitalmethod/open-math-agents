import OMAStatements.S_mo_414211

open Finset OMA.S_mo_414211

private def NoProgression (B : Finset ℝ) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c → b-a ≠ c-b

private lemma find_ap_free (A : Finset ℝ) (hA : 79 ≤ A.card) :
    ∃ B ⊆ A, B.card = 7 ∧ NoProgression B := by
  classical
  have aux (k : ℕ) (hk : k ≤ 7) : ∃ B ⊆ A, B.card = k ∧ NoProgression B := by
    induction k with
    | zero => exact ⟨∅, empty_subset _, rfl, by simp [NoProgression]⟩
    | succ k ih =>
      obtain ⟨B, hBA, hB, hAP⟩ := ih (by omega)
      let C := (B ×ˢ B).image fun p ↦ 2*p.1-p.2
      let D := (B ×ˢ B).image fun p ↦ (p.1+p.2)/2
      let bad := B ∪ C ∪ D
      have hC : C.card ≤ k*k := by
        simpa [C, card_product, hB] using
          (card_image_le (s := B ×ˢ B) (f := fun p : ℝ × ℝ ↦ 2*p.1-p.2))
      have hD : D.card ≤ k*k := by
        simpa [D, card_product, hB] using
          (card_image_le (s := B ×ˢ B) (f := fun p : ℝ × ℝ ↦ (p.1+p.2)/2))
      have hbad : bad.card < A.card := by
        have h₁ := card_union_le B C
        have h₂ := card_union_le (B ∪ C) D
        have hk' : k ≤ 6 := by omega
        have hkk : k*k ≤ 36 := Nat.mul_le_mul hk' hk'
        dsimp [bad]
        omega
      obtain ⟨x, hxA, hx⟩ := exists_mem_notMem_of_card_lt_card hbad
      have hxB : x ∉ B := fun h ↦ hx (mem_union_left _ (mem_union_left _ h))
      have hc (y z : ℝ) (hy : y ∈ B) (hz : z ∈ B) : x ≠ 2*y-z := by
        intro he
        exact hx (mem_union_left _ (mem_union_right _ (mem_image.mpr
          ⟨(y,z), mem_product.mpr ⟨hy,hz⟩, he.symm⟩)))
      have hd (y z : ℝ) (hy : y ∈ B) (hz : z ∈ B) : x ≠ (y+z)/2 := by
        intro he
        exact hx (mem_union_right _ (mem_image.mpr ⟨(y,z), mem_product.mpr ⟨hy,hz⟩, he.symm⟩))
      refine ⟨insert x B, insert_subset hxA hBA, by simp [hxB,hB], ?_⟩
      intro a ha b hb c hc' hab hbc he
      simp only [mem_insert] at ha hb hc'
      rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> rcases hc' with rfl | hc' <;>
        try linarith
      · exact hc b c hb hc' (by linarith)
      · exact hd a c ha hc' (by linarith)
      · exact hc b a hb ha (by linarith)
      · exact hAP a ha b hb c hc' hab hbc he
  exact aux 7 le_rfl

private lemma find_four (B : Finset ℝ) (hB : B.card = 7) (strict : Bool)
    (hAP : strict = true → NoProgression B) :
    ∃ C ∈ B.powersetCard 4, monotoneFour strict C := by
  classical
  by_contra! hn
  let x := B.orderEmbOfFin hB
  let label (i j k : Fin 7) : Prop := x j - x i ≤ x k - x j
  have hdiff (i j k : Fin 7) (hi : i < j) (hk : j < k) (hs : strict = true) :
      x j - x i ≠ x k - x j :=
    hAP hs _ (B.orderEmbOfFin_mem hB _) _ (B.orderEmbOfFin_mem hB _) _
      (B.orderEmbOfFin_mem hB _) (x.strictMono hi) (x.strictMono hk)
  have hflip (i j k l : Fin 7) (hi : i < j) (hj : j < k) (hk : k < l) :
      label i j k ↔ ¬ label j k l := by
    have h₁ := x.strictMono hi
    have h₂ := x.strictMono hj
    have h₃ := x.strictMono hk
    let C : Finset ℝ := {x i,x j,x k,x l}
    have hC : C ∈ B.powersetCard 4 := by
      apply mem_powersetCard.mpr
      constructor
      · intro y hy
        simp only [C, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> exact B.orderEmbOfFin_mem hB _
      · have h₁₃ := h₁.trans h₂
        have h₂₄ := h₂.trans h₃
        have h₁₄ := h₁.trans h₂₄
        simp [C, card_insert_of_notMem, h₁.ne, h₂.ne, h₃.ne, h₁₃.ne, h₂₄.ne, h₁₄.ne]
    have hnot := hn C hC
    have hcomp (a b : ℝ) (h₀ : a ≤ b) (he : strict = true → a ≠ b) :
        increasing strict a b := by
      cases strict
      · exact h₀
      · exact lt_of_le_of_ne h₀ (he rfl)
    constructor
    · intro hL hR
      exact hnot ⟨_,_,_,_,h₁,h₂,h₃,rfl,Or.inl
        ⟨hcomp _ _ hL (hdiff i j k hi hj), hcomp _ _ hR (hdiff j k l hj hk)⟩⟩
    · intro hR
      by_contra! hL
      have hl' : x k - x j < x j - x i := lt_of_not_ge hL
      have hr' : x l - x k < x k - x j := lt_of_not_ge hR
      exact hnot ⟨_,_,_,_,h₁,h₂,h₃,rfl,Or.inr
        ⟨hcomp _ _ hr'.le (fun _ ↦ hr'.ne), hcomp _ _ hl'.le (fun _ ↦ hl'.ne)⟩⟩
  have h0123 := hflip 0 1 2 3 (by decide) (by decide) (by decide)
  have h1234 := hflip 1 2 3 4 (by decide) (by decide) (by decide)
  have h2345 := hflip 2 3 4 5 (by decide) (by decide) (by decide)
  have h3456 := hflip 3 4 5 6 (by decide) (by decide) (by decide)
  have h2456 := hflip 2 4 5 6 (by decide) (by decide) (by decide)
  have h1245 := hflip 1 2 4 5 (by decide) (by decide) (by decide)
  have h0124 := hflip 0 1 2 4 (by decide) (by decide) (by decide)
  tauto

private lemma count_from_local (A : Finset ℝ) (r : ℕ) (strict : Bool)
    (h : ∀ B : Finset ℝ, B.card = r → ∃ C ∈ B.powersetCard 4, monotoneFour strict C) :
    A.card.choose r ≤ countFour strict A * A.card.choose (r-4) := by
  classical
  let G := (A.powersetCard 4).filter (monotoneFour strict)
  let D := A.powersetCard r
  have hex (B : D) : ∃ C ∈ B.val.powersetCard 4, monotoneFour strict C :=
    h _ (mem_powersetCard.mp B.prop).2
  choose pick hpick hgood using hex
  let f (B : Finset ℝ) : Finset ℝ × Finset ℝ :=
    if hb : B ∈ D then (pick ⟨B,hb⟩, B \ pick ⟨B,hb⟩) else (∅,∅)
  have hrec (B : Finset ℝ) (hb : B ∈ D) : (f B).1 ∪ (f B).2 = B := by
    simp [f, hb, union_sdiff_of_subset (mem_powersetCard.mp (hpick ⟨B,hb⟩)).1]
  have hcard : D.card ≤ (G ×ˢ A.powersetCard (r-4)).card := by
    apply card_le_card_of_injOn f
    · intro B hb
      change B ∈ D at hb
      have hsub := (mem_powersetCard.mp (hpick ⟨B,hb⟩)).1
      have hk := (mem_powersetCard.mp (hpick ⟨B,hb⟩)).2
      have hBA := (mem_powersetCard.mp hb).1
      simp only [f, dif_pos hb]
      exact mem_product.mpr ⟨mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨hsub.trans hBA, hk⟩, hgood ⟨B,hb⟩⟩,
        mem_powersetCard.mpr ⟨(sdiff_subset).trans hBA,
          by rw [card_sdiff_of_subset hsub, hk, (mem_powersetCard.mp hb).2]⟩⟩
    · intro B hb C hc he
      rw [← hrec B hb, ← hrec C hc, he]
  simpa [D, G, countFour, card_product, card_powersetCard] using hcard

theorem OMA.solution : type_of% @OMA.S_mo_414211.main := by
  intro A
  constructor
  · apply count_from_local A 7 false
    intro B hB
    exact find_four B hB false (by simp)
  · apply count_from_local A 79 true
    intro B hB
    obtain ⟨S, hSB, hS, hAP⟩ := find_ap_free B (by omega)
    obtain ⟨C, hC, hmono⟩ := find_four S hS true (fun _ ↦ hAP)
    exact ⟨C, mem_powersetCard.mpr
      ⟨(mem_powersetCard.mp hC).1.trans hSB, (mem_powersetCard.mp hC).2⟩, hmono⟩
