import FormalConjectures.Wikipedia.UnionClosed

-- Reduction UnionClosed.union_closed.variants.cardinality_even_of_union_closed_tight.R2 of Union-closed sets conjecture — cardinality even of union closed tight
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R2

-- Adding the missing empty row would leave every frequency strictly below half.
def H1 : Prop := ∀ A : Finset (Finset ℕ), A.Nonempty →
  (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) →
  (∀ i, 2 * (A.filter (fun X => i ∈ X)).card ≤ A.card) →
  (∃ i, 2 * (A.filter (fun X => i ∈ X)).card = A.card) → ∅ ∈ A

-- A missing intersection in a family containing the empty row forces a strict majority
-- whenever a coordinate is already known to occur in exactly half the rows.
def H2 : Prop := ∀ A : Finset (Finset ℕ), ∅ ∈ A →
  (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) →
  (∃ i, 2 * (A.filter (fun X => i ∈ X)).card = A.card) →
  (∃ X ∈ A, ∃ Y ∈ A, X ∩ Y ∉ A) →
  ∃ i, A.card < 2 * (A.filter (fun X => i ∈ X)).card

-- Adapted from @ivillar's relabeling in the merged R1 for this problem.
theorem relabel_tight_nat {n : Type*} [DecidableEq n] (A : Finset (Finset n))
    (hne0 : A ≠ ∅)
    (huc : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)
    (hgr : IsGreatest (Set.range (fun i : n => ((A.filter (fun X => i ∈ X)).card : ℚ)))
        ((1 / 2 : ℚ) * A.card)) :
    ∃ B : Finset (Finset ℕ), B.card = A.card ∧ B ≠ ∅ ∧ B ≠ {∅} ∧
      (∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B) ∧
      (∀ j : ℕ, 2 * (B.filter (fun X => j ∈ X)).card ≤ B.card) ∧
      (∃ j : ℕ, 2 * (B.filter (fun X => j ∈ X)).card = B.card) := by
  classical
  -- the tightness hypothesis in natural-number form
  have hle : ∀ i : n, 2 * (A.filter (fun X => i ∈ X)).card ≤ A.card := by
    intro i
    have h := hgr.2 ⟨i, rfl⟩
    have h' : (2 * ((A.filter (fun X => i ∈ X)).card : ℚ)) ≤ (A.card : ℚ) := by linarith
    exact_mod_cast h'
  obtain ⟨i0, hi0⟩ := hgr.1
  have heq : 2 * (A.filter (fun X => i0 ∈ X)).card = A.card := by
    have h' : (2 * ((A.filter (fun X => i0 ∈ X)).card : ℚ)) = (A.card : ℚ) := by
      simp only at hi0
      linarith
    exact_mod_cast h'
  have hApos : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne0)
  -- relabel the ground set by natural numbers
  obtain ⟨U, hU⟩ : ∃ U : Finset n, U = A.biUnion id := ⟨_, rfl⟩
  have hsub : ∀ X ∈ A, X ⊆ U := by
    intro X hX
    rw [hU]
    exact Finset.subset_biUnion_of_mem id hX
  obtain ⟨g, hg⟩ : ∃ g : n → ℕ, g = fun x => U.toList.idxOf x := ⟨_, rfl⟩
  have ginj : ∀ x ∈ U, ∀ y ∈ U, g x = g y → x = y := by
    intro x hx y _ hxy
    rw [hg] at hxy
    exact (List.idxOf_inj (Finset.mem_toList.mpr hx)).mp hxy
  have memimg : ∀ X ∈ A, ∀ x ∈ U, (g x ∈ X.image g ↔ x ∈ X) := by
    intro X hX x hx
    constructor
    · intro h
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h
      have : y = x := ginj y (hsub X hX hy) x hx hyx
      rw [← this]
      exact hy
    · exact Finset.mem_image_of_mem g
  have imginj : Set.InjOn (fun X : Finset n => X.image g) (A : Set (Finset n)) := by
    intro X hX Y hY hXY
    have hXY' : X.image g = Y.image g := hXY
    ext x
    constructor
    · intro hx
      have hxU := hsub X hX hx
      have : g x ∈ Y.image g := hXY' ▸ Finset.mem_image_of_mem g hx
      exact (memimg Y hY x hxU).mp this
    · intro hx
      have hxU := hsub Y hY hx
      have : g x ∈ X.image g := hXY' ▸ Finset.mem_image_of_mem g hx
      exact (memimg X hX x hxU).mp this
  obtain ⟨A', hA'⟩ : ∃ A' : Finset (Finset ℕ), A' = A.image (fun X => X.image g) := ⟨_, rfl⟩
  have cardA' : A'.card = A.card := by
    rw [hA']
    exact Finset.card_image_of_injOn imginj
  have freq : ∀ x ∈ U, (A'.filter (fun X' => g x ∈ X')).card = (A.filter (fun X => x ∈ X)).card := by
    intro x hx
    have h1' : A'.filter (fun X' => g x ∈ X') =
        (A.filter (fun X => x ∈ X)).image (fun X => X.image g) := by
      rw [hA']
      ext X'
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨X, hX, rfl⟩, hmem⟩
        exact ⟨X, ⟨hX, (memimg X hX x hx).mp hmem⟩, rfl⟩
      · rintro ⟨X, ⟨hX, hxX⟩, rfl⟩
        exact ⟨⟨X, hX, rfl⟩, Finset.mem_image_of_mem g hxX⟩
    rw [h1']
    apply Finset.card_image_of_injOn
    intro X hX Y hY hXY
    exact imginj (Finset.mem_filter.mp (Finset.mem_coe.mp hX)).1
      (Finset.mem_filter.mp (Finset.mem_coe.mp hY)).1 hXY
  have hle' : ∀ j : ℕ, 2 * (A'.filter (fun X' => j ∈ X')).card ≤ A'.card := by
    intro j
    by_cases hj : ∃ x ∈ U, g x = j
    · obtain ⟨x, hx, rfl⟩ := hj
      rw [freq x hx, cardA']
      exact hle x
    · have hempty : A'.filter (fun X' => j ∈ X') = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro X' hX' hjX'
        rw [hA'] at hX'
        obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
        obtain ⟨y, hy, hyj⟩ := Finset.mem_image.mp hjX'
        exact hj ⟨y, hsub X hX hy, hyj⟩
      rw [hempty, Finset.card_empty]
      omega
  have hi0U : i0 ∈ U := by
    by_contra hnot
    have hempty : A.filter (fun X => i0 ∈ X) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro X hX hiX
      exact hnot (hsub X hX hiX)
    rw [hempty, Finset.card_empty] at heq
    omega
  have hex' : ∃ j : ℕ, 2 * (A'.filter (fun X' => j ∈ X')).card = A'.card :=
    ⟨g i0, by rw [freq i0 hi0U, cardA']; exact heq⟩
  have hne0' : A' ≠ ∅ := by
    intro h
    rw [h, Finset.card_empty] at cardA'
    omega
  have hne1' : A' ≠ {∅} := by
    rintro rfl
    obtain ⟨j, hj⟩ := hex'
    simpa using hj
  have huc' : ∀ X ∈ A', ∀ Y ∈ A', X ∪ Y ∈ A' := by
    intro X' hX' Y' hY'
    rw [hA'] at hX' hY' ⊢
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hY'
    rw [← Finset.image_union]
    exact Finset.mem_image_of_mem _ (huc X hX Y hY)
  exact ⟨A', cardA', hne0', hne1', huc', hle', hex'⟩

-- Row-pair counting follows pair_rows in the merged reduction
-- UnionClosed.union_closed.variants.cardinality_even_of_union_closed_tight.R1.H2.R1.
-- Minimal nonempty intersections below produce the block and force the pairing.
theorem biclosed_power (N : ℕ) : ∀ (A : Finset (Finset ℕ)), A.card = N → A.Nonempty →
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) → (∀ X ∈ A, ∀ Y ∈ A, X ∩ Y ∈ A) →
    (∀ i : ℕ, 2 * (A.filter (fun X => i ∈ X)).card ≤ A.card) → ∃ k : ℕ, A.card = 2 ^ k := by
  classical
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro A hN ha hu hi hle
    by_cases hex : (A.filter (fun S => S.Nonempty)).Nonempty
    · obtain ⟨S,hSf,hmin⟩ := Finset.exists_min_image _ Finset.card hex
      obtain ⟨hS,hs⟩ := Finset.mem_filter.mp hSf
      obtain ⟨k,hk⟩ := hs
      have atom (X : Finset ℕ) (hX : X ∈ A) (hne : (S ∩ X).Nonempty) : S ⊆ X := by
        have hm := hmin (S ∩ X) (Finset.mem_filter.mpr ⟨hi S hS X hX,hne⟩)
        have he := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : S ∩ X ⊆ S) hm
        exact he ▸ Finset.inter_subset_right
      let B := A.filter (fun X => k ∉ X)
      let C := A.filter (fun X => k ∈ X)
      have hsep (X : Finset ℕ) (hX : X ∈ B) (j : ℕ) (hj : j ∈ S) : j ∉ X := by
        intro h
        obtain ⟨hx,hkX⟩ := Finset.mem_filter.mp hX
        exact hkX (atom X hx ⟨j, Finset.mem_inter.mpr ⟨hj,h⟩⟩ hk)
      have hinj : Set.InjOn (fun X : Finset ℕ => X ∪ S) (B : Set (Finset ℕ)) := by
        intro X hX Y hY h
        change X ∪ S = Y ∪ S at h
        ext j
        by_cases hj : j ∈ S
        · simp [hsep X hX j hj,hsep Y hY j hj]
        · simpa [hj] using (show j ∈ X ∪ S ↔ j ∈ Y ∪ S by rw [h])
      have hsub : B.image (fun X => X ∪ S) ⊆ C := by
        intro T hT
        obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hT
        exact Finset.mem_filter.mpr ⟨hu X (Finset.mem_filter.mp hX).1 S hS,Finset.mem_union_right _ hk⟩
      have hBC : B.card = C.card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_image_of_injOn hinj] at h1
        have h2 := hle k
        have h3 := Finset.card_filter_add_card_filter_not (s := A) (fun X => k ∈ X)
        change C.card + B.card = A.card at h3
        change 2 * C.card ≤ A.card at h2
        omega
      have hC : B.image (fun X => X ∪ S) = C := Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_image_of_injOn hinj,hBC])
      have hsplit : A.card = 2 * B.card := by
        have h := Finset.card_filter_add_card_filter_not (s := A) (fun X => k ∈ X)
        change C.card + B.card = A.card at h
        omega
      have hBpos : 0 < B.card := by have := Finset.card_pos.mpr ha; omega
      have hcount (P : Finset ℕ → Prop) [DecidablePred P] :
          (A.filter P).card = (B.filter P).card + (B.filter (fun X => P (X ∪ S))).card := by
        have hd : Disjoint B C := by
          apply Finset.disjoint_left.mpr
          intro X hX hY
          exact (Finset.mem_filter.mp hX).2 (Finset.mem_filter.mp hY).2
        have hA : A = B ∪ C := by ext X; simp [B,C]; tauto
        calc
          (A.filter P).card = ((B.filter P) ∪ (C.filter P)).card := by conv_lhs => rw [hA,Finset.filter_union]
          _ = (B.filter P).card + (C.filter P).card :=
            Finset.card_union_of_disjoint (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          _ = _ := by
            rw [← hC,Finset.filter_image,Finset.card_image_of_injOn (hinj.mono (by intro X hX; exact (Finset.mem_filter.mp hX).1))]
      have hBu : ∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B := by
        intro X hX Y hY
        obtain ⟨hx,hkX⟩ := Finset.mem_filter.mp hX
        obtain ⟨hy,hkY⟩ := Finset.mem_filter.mp hY
        exact Finset.mem_filter.mpr ⟨hu X hx Y hy, by simp [hkX,hkY]⟩
      have hBi : ∀ X ∈ B, ∀ Y ∈ B, X ∩ Y ∈ B := by
        intro X hX Y hY
        obtain ⟨hx,hkX⟩ := Finset.mem_filter.mp hX
        obtain ⟨hy,_⟩ := Finset.mem_filter.mp hY
        exact Finset.mem_filter.mpr ⟨hi X hx Y hy, by simp [hkX]⟩
      have hBle (j : ℕ) : 2 * (B.filter (fun X => j ∈ X)).card ≤ B.card := by
        by_cases hj : j ∈ S
        · have he : B.filter (fun X => j ∈ X) = ∅ := Finset.filter_eq_empty_iff.mpr
              (fun X hX => hsep X hX j hj)
          simp [he]
        · have h := hcount (fun X => j ∈ X)
          simp only [Finset.mem_union, hj, or_false] at h
          have := hle j
          omega
      obtain ⟨e,he⟩ := ih B.card (by omega) B rfl (Finset.card_pos.mp hBpos) hBu hBi hBle
      exact ⟨e+1, by rw [hsplit,he,pow_succ,Nat.mul_comm]⟩
    · have hall (X : Finset ℕ) (hx : X ∈ A) : X = ∅ := by
        by_contra h
        exact hex ⟨X, Finset.mem_filter.mpr ⟨hx,Finset.nonempty_iff_ne_empty.mpr h⟩⟩
      obtain ⟨X,hX⟩ := ha
      have heq : A = {∅} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hall X hX ▸ hX,hall⟩
      exact ⟨0, by simp [heq]⟩

theorem main : H1 → H2 → type_of% @UnionClosed.union_closed.variants.cardinality_even_of_union_closed_tight := by
  classical
  intro h₁ h₂ n _ A _ _ hA hu ht
  obtain ⟨B, hcard, hne, _, hUnion, hcap, hhalf⟩ := relabel_tight_nat A hA hu ht
  have hB := Finset.nonempty_iff_ne_empty.mpr hne
  have hempty := h₁ B hB hUnion hcap hhalf
  have hInter : ∀ X ∈ B, ∀ Y ∈ B, X ∩ Y ∈ B := by
    intro X hX Y hY
    by_contra hmissing
    obtain ⟨i, hmajority⟩ := h₂ B hempty hUnion hhalf ⟨X, hX, Y, hY, hmissing⟩
    exact (Nat.not_lt_of_ge (hcap i)) hmajority
  rw [← hcard]
  exact biclosed_power B.card B rfl hB hUnion hInter hcap

end OMA.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R2
