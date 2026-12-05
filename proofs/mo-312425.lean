import OMAStatements.S_mo_312425

open CategoryTheory

universe u

private def conv {X Y : RelCat.{u}} (R : X ⟶ Y) : Y ⟶ X := RelCat.Hom.ofRel R.rel.inv
private def gr {X Y : RelCat.{u}} (f : X → Y) : X ⟶ Y := RelCat.Hom.ofRel f.graph

private lemma map_gr (F : RelCat.{u} ⥤ RelCat.{u})
    (hm : ∀ {X Y : RelCat.{u}} {R S : X ⟶ Y}, R.rel ⊆ S.rel → (F.map R).rel ⊆ (F.map S).rel)
    {A B : RelCat.{u}} (f : A → B) : F.map (conv (gr f)) = conv (F.map (gr f)) := by
  have hu : (𝟙 (F.obj A) : F.obj A ⟶ F.obj A).rel ⊆ (F.map (gr f) ≫ F.map (conv (gr f))).rel := by
    simpa only [F.map_id, F.map_comp] using hm (R := 𝟙 A) (S := gr f ≫ conv (gr f)) (by rintro ⟨x, _⟩ rfl; exact ⟨f x, rfl, rfl⟩)
  have hc : (F.map (conv (gr f)) ≫ F.map (gr f)).rel ⊆ (𝟙 (F.obj B) : F.obj B ⟶ F.obj B).rel := by
    simpa only [F.map_id, F.map_comp] using hm (R := conv (gr f) ≫ gr f) (S := 𝟙 B)
      fun ⟨_, _⟩ ⟨_, (h1 : f _ = _), (h2 : f _ = _)⟩ => h1.symm.trans h2
  apply RelCat.Hom.ext; ext ⟨y, x⟩
  change (y, x) ∈ (F.map (conv (gr f))).rel ↔ (x, y) ∈ (F.map (gr f)).rel
  obtain ⟨z, hxz, hzx⟩ := hu (show (x, x) ∈ (𝟙 (F.obj A) : F.obj A ⟶ F.obj A).rel from rfl)
  exact ⟨fun hyx => by have e := @hc (y, z) ⟨x, hyx, hxz⟩; change y = z at e; exact e.symm ▸ hxz,
    fun hxy => by have e := @hc (z, y) ⟨x, hzx, hxy⟩; change z = y at e; exact e ▸ hzx⟩

private lemma pres_conv (F : RelCat.{u} ⥤ RelCat.{u})
    (hm : ∀ {X Y : RelCat.{u}} {R S : X ⟶ Y}, R.rel ⊆ S.rel → (F.map R).rel ⊆ (F.map S).rel)
    {X Y : RelCat.{u}} (R : X ⟶ Y) : F.map (conv R) = conv (F.map R) := by
  let E : RelCat.{u} := {e : X × Y // e ∈ R.rel}
  have hf : R = conv (gr fun e : E => e.1.1) ≫ gr fun e : E => e.1.2 := by
    apply RelCat.Hom.ext; ext ⟨x, y⟩
    exact ⟨fun h => ⟨⟨(x, y), h⟩, rfl, rfl⟩, fun ⟨⟨⟨_, _⟩, h⟩, (rfl : _ = x), (rfl : _ = y)⟩ => h⟩
  have hcc {A B C : RelCat.{u}} (S : A ⟶ B) (T : B ⟶ C) : conv (S ≫ T) = conv T ≫ conv S := by
    apply RelCat.Hom.ext; exact SetRel.inv_comp S.rel T.rel
  have hci {A B : RelCat.{u}} (S : A ⟶ B) : conv (conv S) = S := by apply RelCat.Hom.ext; rfl
  rw [hf, hcc, hci, F.map_comp, F.map_comp, map_gr F hm, map_gr F hm, hcc, hci]

theorem OMA.solution : type_of% @OMA.S_mo_312425.main := fun F hm _ _ R => pres_conv F hm R
