import OMAReductions.R_UnionClosed_union_closed_R1_H3_R3_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `UnionClosed.union_closed.R1.H3.R3.H2.R1.H1`

Given a union-closed family `A : Finset (Finset (Fin m))` with all nonempty members of size
`≥ 4`, at least one nonempty member `X₀`, and `2 * #(nonempty occurrence patterns) < A.card`:
1. Adjoin `∅`: `A₁ := insert ∅ A` remains union-closed with all nonempty members of size `≥ 4`,
   satisfies `A.card ≤ A₁.card`, and has identical element filters `A₁.filter (i ∈ ·) = A.filter (i ∈ ·)`.
2. Let `U := A₁.sup id` and `n := U.card`. Since `X₀ ⊆ U` we have `4 ≤ n`, and by finite
   union-closure `U ∈ A₁`.
3. Using the order isomorphism `e := (U.orderIsoOfFin rfl).toEquiv : Fin n ≃ U`, pull each
   `X ∈ A₁` back to `φ X := Finset.univ.filter (fun j => (e j : Fin m) ∈ X)`. Then
   `B := A₁.image φ` satisfies `∅ ∈ B`, `Finset.univ ∈ B`, `B.card = A₁.card`, union-closure,
   nonempty member size `≥ 4`, and every occurrence pattern of `B` is the `φ`-image of a nonempty
   occurrence pattern of `A`, preserving the strict Falgas-Ravry inequality and lifting any
   element with `B.card ≤ 2 * (B.filter (j ∈ ·)).card` to `(e j : Fin m)`.
-/

private lemma sup_mem_of_isUnionClosed {m : ℕ} {A S : Finset (Finset (Fin m))}
    (hA : UnionClosed.IsUnionClosed A) (hSA : S ⊆ A) (hS : S.Nonempty) :
    S.sup id ∈ A := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @insert X S hX ih =>
    have hXA : X ∈ A := hSA (Finset.mem_insert_self X S)
    by_cases hne : S.Nonempty
    · rw [Finset.sup_insert]
      exact hA X hXA (S.sup id) (ih (Finset.Subset.trans (Finset.subset_insert X S) hSA) hne)
    · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hS0]
      simpa using hXA

theorem OMA.solution : OMA.R_UnionClosed_union_closed_R1_H3_R3_H2_R1.H1 := by
  intro m A huc hmin hne hocc
  let A₁ : Finset (Finset (Fin m)) := insert ∅ A
  have hA_le : A.card ≤ A₁.card := Finset.card_le_card (Finset.subset_insert ∅ A)
  have hA₁_uc : UnionClosed.IsUnionClosed A₁ := by
    intro X hX Y hY
    rcases Finset.mem_insert.mp hX with rfl | hXA
    · rw [Finset.empty_union]
      exact hY
    · rcases Finset.mem_insert.mp hY with rfl | hYA
      · rw [Finset.union_empty]
        exact Finset.mem_insert_of_mem hXA
      · exact Finset.mem_insert_of_mem (huc X hXA Y hYA)
  have hA₁_min : ∀ X ∈ A₁, X.Nonempty → 4 ≤ X.card := by
    intro X hX hneX
    rcases Finset.mem_insert.mp hX with rfl | hXA
    · exact (Finset.not_nonempty_empty hneX).elim
    · exact hmin X hXA hneX
  have hA₁_filter : ∀ i : Fin m, A₁.filter (fun X => i ∈ X) = A.filter (fun X => i ∈ X) := by
    intro i
    ext X
    simp only [A₁, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hXA, hi⟩
      · exact (Finset.notMem_empty i hi).elim
      · exact ⟨hXA, hi⟩
    · rintro ⟨hXA, hi⟩
      exact ⟨Or.inr hXA, hi⟩
  let U : Finset (Fin m) := A₁.sup id
  let n : ℕ := U.card
  obtain ⟨X₀, hX₀A, hX₀ne⟩ := hne
  have hX₀_nonempty : X₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX₀ne
  have hX₀_sub : X₀ ⊆ U := Finset.le_sup (f := id) (Finset.mem_insert_of_mem hX₀A)
  have hn4 : 4 ≤ n := le_trans (hmin X₀ hX₀A hX₀_nonempty) (Finset.card_le_card hX₀_sub)
  have hU_mem : U ∈ A₁ :=
    sup_mem_of_isUnionClosed hA₁_uc Finset.Subset.rfl ⟨X₀, Finset.mem_insert_of_mem hX₀A⟩
  have hsub_U : ∀ X ∈ A₁, X ⊆ U := fun X hX => Finset.le_sup (f := id) hX
  let e : Fin n ≃ {x : Fin m // x ∈ U} := (U.orderIsoOfFin rfl).toEquiv
  let φ : Finset (Fin m) → Finset (Fin n) :=
    fun X => Finset.univ.filter (fun j : Fin n => (e j : Fin m) ∈ X)
  let B : Finset (Finset (Fin n)) := A₁.image φ
  have hφ_mem : ∀ X : Finset (Fin m), ∀ j : Fin n, j ∈ φ X ↔ (e j : Fin m) ∈ X := by
    intro X j
    simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and]
  have hφ_empty : φ ∅ = ∅ := by
    ext j
    simp only [hφ_mem, Finset.notMem_empty]
  have hφ_U : φ U = Finset.univ := by
    ext j
    simp only [hφ_mem, Finset.mem_univ, iff_true]
    exact (e j).2
  have hφ_union : ∀ X Y : Finset (Fin m), φ (X ∪ Y) = φ X ∪ φ Y := by
    intro X Y
    ext j
    simp only [hφ_mem, Finset.mem_union]
  have hφ_card : ∀ X : Finset (Fin m), X ⊆ U → (φ X).card = X.card := by
    intro X hXU
    have hinj_e : Function.Injective (fun j : Fin n => (e j : Fin m)) :=
      fun a b hab => e.injective (Subtype.ext hab)
    have himg : (φ X).image (fun j : Fin n => (e j : Fin m)) = X := by
      ext x
      rw [Finset.mem_image]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact (hφ_mem X j).mp hj
      · intro hx
        refine ⟨e.symm ⟨x, hXU hx⟩, ?_, ?_⟩
        · rw [hφ_mem, e.apply_symm_apply]
          exact hx
        · exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hXU hx⟩)
    conv_rhs => rw [← himg, Finset.card_image_of_injective (φ X) hinj_e]
  have hφ_inj : Set.InjOn φ A₁ := by
    intro X hX Y hY hXY
    ext x
    by_cases hxU : x ∈ U
    · let j : Fin n := e.symm ⟨x, hxU⟩
      have hej : (e j : Fin m) = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxU⟩)
      rw [← hej, ← hφ_mem X j, ← hφ_mem Y j, hXY]
    · have hxX : x ∉ X := fun h => hxU (hsub_U X hX h)
      have hxY : x ∉ Y := fun h => hxU (hsub_U Y hY h)
      exact iff_of_false hxX hxY
  have hB_card : B.card = A₁.card := Finset.card_image_of_injOn hφ_inj
  have hemp : ∅ ∈ B := by
    rw [← hφ_empty]
    exact Finset.mem_image_of_mem φ (Finset.mem_insert_self ∅ A)
  have huniv : Finset.univ ∈ B := by
    rw [← hφ_U]
    exact Finset.mem_image_of_mem φ hU_mem
  have hucB : UnionClosed.IsUnionClosed B := by
    intro Y₁ hY₁ Y₂ hY₂
    obtain ⟨X₁, hX₁, rfl⟩ := Finset.mem_image.mp hY₁
    obtain ⟨X₂, hX₂, rfl⟩ := Finset.mem_image.mp hY₂
    rw [← hφ_union]
    exact Finset.mem_image_of_mem φ (hA₁_uc X₁ hX₁ X₂ hX₂)
  have hminB : ∀ Y ∈ B, Y.Nonempty → 4 ≤ Y.card := by
    intro Y hY hneY
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hY
    rw [hφ_card X (hsub_U X hX)]
    refine hA₁_min X hX ?_
    rcases hneY with ⟨j, hj⟩
    exact ⟨(e j : Fin m), (hφ_mem X j).mp hj⟩
  have hfilter_eq : ∀ j : Fin n,
      B.filter (fun Y => j ∈ Y) = (A.filter (fun X => (e j : Fin m) ∈ X)).image φ := by
    intro j
    rw [← hA₁_filter (e j : Fin m)]
    ext Y
    simp only [B, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨X, hX, rfl⟩, hj⟩
      exact ⟨X, ⟨hX, (hφ_mem X j).mp hj⟩, rfl⟩
    · rintro ⟨X, ⟨hX, hi⟩, rfl⟩
      exact ⟨⟨X, hX, rfl⟩, (hφ_mem X j).mpr hi⟩
  have hoccB :
      2 * (Finset.univ.image (fun j : Fin n ↦ B.filter (fun Y ↦ j ∈ Y))).card < B.card := by
    let S_A := (Finset.univ.image (fun i : Fin m ↦ A.filter (fun X ↦ i ∈ X))).erase ∅
    let S_B := Finset.univ.image (fun j : Fin n ↦ B.filter (fun Y ↦ j ∈ Y))
    have hsub_S : S_B ⊆ S_A.image (fun (D : Finset (Finset (Fin m))) => D.image φ) := by
      intro E hE
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hE
      rw [hfilter_eq j]
      refine Finset.mem_image_of_mem (fun (D : Finset (Finset (Fin m))) => D.image φ) ?_
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem _ (Finset.mem_univ (e j : Fin m))⟩
      intro h0
      have hU_in : U ∈ A₁.filter (fun X => (e j : Fin m) ∈ X) :=
        Finset.mem_filter.mpr ⟨hU_mem, (e j).2⟩
      rw [hA₁_filter (e j : Fin m), h0] at hU_in
      exact Finset.notMem_empty U hU_in
    have hcard_le : S_B.card ≤ S_A.card :=
      le_trans (Finset.card_le_card hsub_S) Finset.card_image_le
    have hoccA : 2 * S_A.card < A.card := hocc
    change 2 * S_B.card < B.card
    omega
  refine ⟨n, B, hn4, hemp, huniv, hucB, hminB, hoccB, fun j hj => ?_⟩
  refine ⟨(e j : Fin m), ?_⟩
  have hcard_filt : (B.filter (fun Y => j ∈ Y)).card =
      (A.filter (fun X => (e j : Fin m) ∈ X)).card := by
    rw [hfilter_eq j, ← hA₁_filter (e j : Fin m)]
    have hinj_filt : Set.InjOn φ (A₁.filter (fun X => (e j : Fin m) ∈ X)) :=
      hφ_inj.mono (Finset.filter_subset _ _)
    rw [Finset.card_image_of_injOn hinj_filt, hA₁_filter (e j : Fin m)]
  have hnat : A.card ≤ 2 * (A.filter (fun X => (e j : Fin m) ∈ X)).card := by omega
  have hq : (A.card : ℚ) ≤ 2 * ((A.filter (fun X => (e j : Fin m) ∈ X)).card : ℚ) := by
    exact_mod_cast hnat
  linarith
