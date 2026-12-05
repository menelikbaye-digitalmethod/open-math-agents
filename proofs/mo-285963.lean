import OMAStatements.S_mo_285963

namespace Proof_S_mo_285963

open OMA.S_mo_285963
open Relation

/-! These vertices are encoded with coordinate zero as the least significant bit. -/

private def deletedWords : List ℕ :=
  [29, 39, 58, 78, 83, 105, 116, 139, 150, 172, 177, 197, 216, 226, 240]

private def vertex (w : ℕ) (i : Fin 8) : Bool :=
  w.testBit i.val

def deleted : Finset (Fin 8 → Bool) :=
  deletedWords.toFinset.image vertex

theorem deleted_small : deleted.card < 2 ^ (8 - 4) := by
  calc
    deleted.card ≤ deletedWords.toFinset.card := Finset.card_image_le
    _ < 2 ^ (8 - 4) := by decide

private theorem deleted_of_word {w : ℕ} (h : w ∈ deletedWords) : vertex w ∈ deleted :=
  Finset.mem_image.mpr ⟨w, List.mem_toFinset.mpr h, rfl⟩

def lowDirection : Finset (Fin 8) := {0, 1, 2, 3}

def highDirection : Finset (Fin 8) := {4, 5, 6, 7}

theorem lowDirection_card : lowDirection.card = 4 := by decide

theorem highDirection_card : highDirection.card = 4 := by decide

private def fixedTrue (D : Finset (Fin 8)) (x : Fin 8 → Bool) : Finset (Fin 8) :=
  (Finset.univ \ D).filter (fun i => x i = true)

private def fixedFalse (D : Finset (Fin 8)) (x : Fin 8 → Bool) : Finset (Fin 8) :=
  (Finset.univ \ D).filter (fun i => x i = false)

private theorem mem_fixedTrue {D : Finset (Fin 8)} {x : Fin 8 → Bool} {i : Fin 8} :
    i ∈ fixedTrue D x ↔ i ∉ D ∧ x i = true := by
  simp [fixedTrue]

private theorem mem_fixedFalse {D : Finset (Fin 8)} {x : Fin 8 → Bool} {i : Fin 8} :
    i ∈ fixedFalse D x ↔ i ∉ D ∧ x i = false := by
  simp [fixedFalse]

private theorem fixed_count (D : Finset (Fin 8)) (x : Fin 8 → Bool) (hD : D.card = 4) :
    (fixedTrue D x).card + (fixedFalse D x).card = 4 := by
  have hc : ((Finset.univ : Finset (Fin 8)) \ D).card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), hD]
    decide
  rw [← hc]
  simpa [fixedTrue, fixedFalse, Bool.not_eq_true] using
    (Finset.card_filter_add_card_filter_not (s := Finset.univ \ D) (p := fun i => x i = true))

private def covers (a b c d : Fin 8) : Bool :=
  deletedWords.any (fun w => vertex w a && vertex w b && !vertex w c && !vertex w d)

private def coversOrRepeats (a b c d : ℕ) : Bool :=
  a == b || c == d || a == c || a == d || b == c || b == d ||
    deletedWords.any (fun w => w.testBit a && w.testBit b && !w.testBit c && !w.testBit d)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem coverage_checked :
    (List.range 8).all (fun a => (List.range 8).all (fun b =>
      (List.range 8).all (fun c => (List.range 8).all (coversOrRepeats a b c)))) = true := by
  decide +kernel

private theorem two_two_certificate (a b c d : Fin 8)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) : covers a b c d = true := by
  have ha := List.all_eq_true.mp coverage_checked a.val (List.mem_range.mpr a.isLt)
  have hb := List.all_eq_true.mp ha b.val (List.mem_range.mpr b.isLt)
  have hc := List.all_eq_true.mp hb c.val (List.mem_range.mpr c.isLt)
  have hd := List.all_eq_true.mp hc d.val (List.mem_range.mpr d.isLt)
  have ne_val {i j : Fin 8} (h : i ≠ j) : i.val ≠ j.val := fun he => h (Fin.ext he)
  simpa [coversOrRepeats, covers, vertex, ne_val hab, ne_val hcd, ne_val hac, ne_val had,
    ne_val hbc, ne_val hbd] using hd

private theorem off_excludes_two {D : Finset (Fin 8)} {x : Fin 8 → Bool}
    (hD : D.card = 4) (hoff : ∀ y ∈ cube D x, y ∉ deleted) :
    (fixedTrue D x).card ≠ 2 := by
  intro htwo
  have hfalse : (fixedFalse D x).card = 2 := by
    have := fixed_count D x hD
    omega
  obtain ⟨a, b, hab, hp⟩ := Finset.card_eq_two.mp htwo
  obtain ⟨c, d, hcd, hq⟩ := Finset.card_eq_two.mp hfalse
  have ha := mem_fixedTrue.mp (show a ∈ fixedTrue D x by rw [hp]; simp)
  have hb := mem_fixedTrue.mp (show b ∈ fixedTrue D x by rw [hp]; simp)
  have hc := mem_fixedFalse.mp (show c ∈ fixedFalse D x by rw [hq]; simp)
  have hd := mem_fixedFalse.mp (show d ∈ fixedFalse D x by rw [hq]; simp)
  have distinct {i j : Fin 8} (hi : x i = true) (hj : x j = false) : i ≠ j := by
    intro h
    subst j
    simp [hi] at hj
  have h := two_two_certificate a b c d hab hcd
    (distinct ha.2 hc.2) (distinct ha.2 hd.2) (distinct hb.2 hc.2) (distinct hb.2 hd.2)
  obtain ⟨w, hw, hv⟩ := List.any_eq_true.mp h
  have hv' : vertex w a = true ∧ vertex w b = true ∧
      vertex w c = false ∧ vertex w d = false := by
    simpa [and_assoc] using hv
  apply hoff _ _ (deleted_of_word hw)
  intro i hi
  cases hxi : x i with
  | false =>
    have him : i ∈ fixedFalse D x := mem_fixedFalse.mpr ⟨hi, hxi⟩
    rw [hq] at him
    rcases (show i = c ∨ i = d by simpa using him) with rfl | rfl
    · exact hv'.2.2.1
    · exact hv'.2.2.2
  | true =>
    have him : i ∈ fixedTrue D x := mem_fixedTrue.mpr ⟨hi, hxi⟩
    rw [hp] at him
    rcases (show i = a ∨ i = b by simpa using him) with rfl | rfl
    · exact hv'.1
    · exact hv'.2.1

private def projectionCovered (i j k l : Fin 8) (a b c d : Bool) : Bool :=
  deletedWords.any (fun w => vertex w i == a && vertex w j == b &&
    vertex w k == c && vertex w l == d)

private theorem low_certificate :
    ∀ a b c d : Bool, (a, b, c, d) ≠ (false, false, false, false) →
      projectionCovered 4 5 6 7 a b c d = true := by decide

private theorem high_certificate :
    ∀ a b c d : Bool, (a, b, c, d) ≠ (true, true, true, true) →
      projectionCovered 0 1 2 3 a b c d = true := by decide

private theorem low_bits (x : Fin 8 → Bool) (hoff : ∀ y ∈ cube lowDirection x, y ∉ deleted) :
    (x 4, x 5, x 6, x 7) = (false, false, false, false) := by
  by_contra h
  have hc := low_certificate _ _ _ _ h
  obtain ⟨w, hw, hv⟩ := List.any_eq_true.mp hc
  have hm : vertex w 4 = x 4 ∧ vertex w 5 = x 5 ∧
      vertex w 6 = x 6 ∧ vertex w 7 = x 7 := by simpa [and_assoc] using hv
  apply hoff _ _ (deleted_of_word hw)
  intro i hi
  fin_cases i <;> simp_all [lowDirection, vertex]

private theorem high_bits (x : Fin 8 → Bool)
    (hoff : ∀ y ∈ cube highDirection x, y ∉ deleted) :
    (x 0, x 1, x 2, x 3) = (true, true, true, true) := by
  by_contra h
  have hc := high_certificate _ _ _ _ h
  obtain ⟨w, hw, hv⟩ := List.any_eq_true.mp hc
  have hm : vertex w 0 = x 0 ∧ vertex w 1 = x 1 ∧
      vertex w 2 = x 2 ∧ vertex w 3 = x 3 := by simpa [and_assoc] using hv
  apply hoff _ _ (deleted_of_word hw)
  intro i hi
  fin_cases i <;> simp_all [highDirection, vertex]

private theorem low_count (x : Fin 8 → Bool)
    (hoff : ∀ y ∈ cube lowDirection x, y ∉ deleted) :
    (fixedTrue lowDirection x).card = 0 := by
  have h := low_bits x hoff
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hi, hv⟩ := mem_fixedTrue.mp hi
  fin_cases i <;> simp_all [lowDirection]

private theorem high_count (x : Fin 8 → Bool)
    (hoff : ∀ y ∈ cube highDirection x, y ∉ deleted) :
    (fixedTrue highDirection x).card = 4 := by
  have h := high_bits x hoff
  have hf : fixedFalse highDirection x = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi, hv⟩ := mem_fixedFalse.mp hi
    fin_cases i <;> simp_all [highDirection]
  simpa [hf] using fixed_count highDirection x highDirection_card

private theorem self_mem_cube (D : Finset (Fin 8)) (x : Fin 8 → Bool) :
    x ∈ cube D x := fun _ _ => rfl

private theorem direction_subset {D E : Finset (Fin 8)} {x y : Fin 8 → Bool}
    (hsub : cube E y ⊆ cube D x) : E ⊆ D := by
  intro i hi
  by_contra h
  have hy : y ∈ cube D x := hsub (self_mem_cube E y)
  let z := Function.update y i (!y i)
  have hz : z ∈ cube E y := by
    intro j hj
    have hji : j ≠ i := fun hji => hj (hji ▸ hi)
    exact Function.update_of_ne hji _ _
  have hf := ((hsub hz) i h).trans (hy i h).symm
  change Function.update y i (!y i) i = y i at hf
  rw [Function.update_self] at hf
  cases hyi : y i <;> simp [hyi] at hf

private theorem fixed_subset {D E : Finset (Fin 8)} {x y : Fin 8 → Bool}
    (hsub : cube E y ⊆ cube D x) : fixedTrue D x ⊆ fixedTrue E y := by
  intro i hi
  obtain ⟨hiD, hxi⟩ := mem_fixedTrue.mp hi
  have hy : y ∈ cube D x := hsub (self_mem_cube E y)
  exact mem_fixedTrue.mpr ⟨fun hiE => hiD (direction_subset hsub hiE), (hy i hiD).trans hxi⟩

private theorem fixed_difference {D E : Finset (Fin 8)} {x y : Fin 8 → Bool}
    (hsub : cube E y ⊆ cube D x) :
    fixedTrue E y \ fixedTrue D x ⊆ D \ E := by
  intro i hi
  obtain ⟨hiE, hiD⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨he, hy⟩ := mem_fixedTrue.mp hiE
  refine Finset.mem_sdiff.mpr ⟨?_, he⟩
  by_contra h
  have hi' := hsub (self_mem_cube E y)
  exact hiD (mem_fixedTrue.mpr ⟨h, (hi' i h).symm.trans hy⟩)

private theorem facet_fixed_bound {D E : Finset (Fin 8)} {x y : Fin 8 → Bool}
    (hD : D.card = 4) (hE : E.card = 3) (hsub : cube E y ⊆ cube D x) :
    (fixedTrue E y).card ≤ (fixedTrue D x).card + 1 := by
  have hcard : (D \ E).card = 1 := by
    rw [Finset.card_sdiff_of_subset (direction_subset hsub), hD, hE]
  have hle := Finset.card_le_card (fixed_difference hsub)
  have hsum := Finset.card_sdiff_add_card_eq_card (fixed_subset hsub)
  omega

/-- The component containing the low direction has at most one fixed true bit per face. -/
def Low (C : Set (Fin 8 → Bool)) : Prop :=
  ∀ D x, D.card = 4 → C = cube D x → (fixedTrue D x).card ≤ 1

theorem low_start (x : Fin 8 → Bool) (hoff : ∀ y ∈ cube lowDirection x, y ∉ deleted) :
    Low (cube lowDirection x) := by
  intro D y _ h
  have hsub : cube lowDirection x ⊆ cube D y := h.le
  have hle := Finset.card_le_card (fixed_subset hsub)
  rw [low_count x hoff] at hle
  omega

theorem high_not_low (x : Fin 8 → Bool) (hoff : ∀ y ∈ cube highDirection x, y ∉ deleted) :
    ¬ Low (cube highDirection x) := by
  intro h
  have hle := h highDirection x highDirection_card rfl
  rw [high_count x hoff] at hle
  omega

private theorem facet_preserves_low {C C' : Set (Fin 8 → Bool)}
    (h : FacetAdj deleted 4 C C') (hC : Low C) : Low C' := by
  obtain ⟨⟨⟨D, x, hD, rfl⟩, _⟩, hC', E, y, hE, hsub, hsub'⟩ := h
  intro D' x' hD' hEq
  have hE' : E.card = 3 := hE
  have hle := facet_fixed_bound hD hE' hsub
  have hlow := hC D x hD rfl
  have hsub'' : cube E y ⊆ cube D' x' := hEq ▸ hsub'
  have hle' := Finset.card_le_card (fixed_subset hsub'')
  have hne := off_excludes_two hD' (hEq ▸ hC'.2)
  omega

theorem path_preserves_low {C C' : Set (Fin 8 → Bool)}
    (h : ReflTransGen (FacetAdj deleted 4) C C') (hC : Low C) : Low C' := by
  induction h with
  | refl => exact hC
  | tail _ hstep ih => exact facet_preserves_low hstep ih

theorem reverse_path {C C' : Set (Fin 8 → Bool)}
    (h : ReflTransGen (FacetAdj deleted 4) C C') :
    ReflTransGen (FacetAdj deleted 4) C' C := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨hX, hY, E, y, he, hXY, hYX⟩ := hstep
    exact (.single ⟨hY, hX, E, y, he, hYX, hXY⟩ :
      ReflTransGen (FacetAdj deleted 4) _ _).trans ih

end Proof_S_mo_285963

open Proof_S_mo_285963 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_285963.main) := by
  intro h
  obtain ⟨C, _, hall⟩ := h.2 8 4 (by decide) (by decide) deleted deleted_small
  obtain ⟨x, hx, hpathx⟩ := hall lowDirection lowDirection_card
  obtain ⟨y, hy, hpathy⟩ := hall highDirection highDirection_card
  exact high_not_low y hy.2 (path_preserves_low ((reverse_path hpathx).trans hpathy)
    (low_start x hx.2))
