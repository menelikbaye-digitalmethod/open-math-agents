import OMAStatements.S_mo_480354
import Mathlib

open CategoryTheory CategoryTheory.Limits

private lemma colim_eq {J : Type*} [Category J] [IsFiltered J] (F : J ⥤ TopCat) [HasColimit F]
    [PreservesColimit F (forget TopCat)] {i j : J} (x : F.obj i) (y : F.obj j) :
    colimit.ι F i x = colimit.ι F j y ↔ ∃ (k : J) (f : i ⟶ k) (g : j ⟶ k), F.map f x = F.map g y :=
  Types.FilteredColimit.isColimit_eq_iff (F ⋙ forget TopCat)
    (isColimitOfPreserves (forget TopCat) (colimit.isColimit F))

theorem OMA.solution : type_of% @OMA.S_mo_480354.main := by
  refine ⟨fun J _ _ F hO i U hU => (TopCat.colimit_isOpen_iff F _).2 fun j => ?_, ?_⟩
  · convert isOpen_iUnion fun k => isOpen_iUnion fun (f : i ⟶ k) => isOpen_iUnion fun (g : j ⟶ k) =>
      (hO f _ hU).preimage (F.map g).hom.continuous using 1
    ext x; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, colim_eq]
    exact ⟨fun ⟨y, hy, k, f, g, h⟩ => ⟨k, f, g, y, hy, h⟩, fun ⟨k, f, g, y, hy, h⟩ => ⟨y, hy, k, f, g, h⟩⟩
  · let G : ℕ ⥤ TopCat.{0} :=
      { obj := fun _ => TopCat.of ℕ∞
        map := fun {i j} _ => TopCat.ofHom ⟨fun x => x - (j - i : ℕ),
          continuous_id.enatSub continuous_const fun _ => .inr (ENat.natCast_ne_top _)⟩
        map_id := fun i => by ext x; simp
        map_comp := fun {i j k} f g => by
          ext x; change x - ((k - i : ℕ) : ℕ∞) = x - ((j - i : ℕ) : ℕ∞) - ((k - j : ℕ) : ℕ∞)
          have := leOfHom f; have := leOfHom g
          rw [tsub_tsub, ← Nat.cast_add, show j - i + (k - j) = k - i by omega] }
    refine ⟨G, fun _ => inferInstance, fun _ => inferInstance,
      fun _ _ f _ hs => (hs.isCompact.image (G.map f).hom.continuous).isClosed, fun hC => ?_⟩
    obtain ⟨_, rfl, hxt⟩ := ((hC _ isClosed_singleton).preimage (colimit.ι G 0).hom.continuous).mem_of_tendsto
      ENat.tendsto_natCast_nhds_top (.of_forall fun n =>
        ⟨0, rfl, (colim_eq G 0 (n : ℕ∞)).2 ⟨n, homOfLE n.zero_le, homOfLE n.zero_le, by simp [G]⟩⟩)
    obtain ⟨_, _, _, he⟩ := (colim_eq G 0 ⊤).1 hxt
    simp [G, ENat.top_sub_natCast] at he
