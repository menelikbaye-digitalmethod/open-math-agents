import OMAStatements.S_mo_443929
import Mathlib
open CategoryTheory OMA.S_mo_443929
private abbrev I := SimplexCategory.mk 1
private def R : CR where
 obj a := RingCat.of ((a ⟶ I) → ℤ)
 map f := RingCat.ofHom (RingHom.pi fun g => Pi.evalRingHom (fun _ => ℤ) (f ≫ g))
 map_id := by intro a; apply RingCat.hom_ext; apply RingHom.ext; intro x; funext g; change x (_ ≫ g) = x g; simp
 map_comp := by intro a b c f g; apply RingCat.hom_ext; apply RingHom.ext; intro x; funext h; change x ((f ≫ g) ≫ h) = x (f ≫ g ≫ h); simp
private def x : Tot R 0 := ⟨fun _ g => (g.toOrderHom 0).val, by
 intro a b f
 funext g
 change (((f ≫ g).toOrderHom 0).val : ℤ) = (g.toOrderHom 0).val
 have h : f.toOrderHom 0 = 0 := by apply Fin.ext; have := (f.toOrderHom 0).isLt; have := b.property; simp at *; omega
 simp [SimplexCategory.comp_toOrderHom,h]⟩
private abbrev Z := SimplexCategory.mk 0
private def v (k : Fin 2) : Z ⟶ I := SimplexCategory.Hom.mk (OrderHom.const _ k)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443929.main) := by
 intro H
 obtain ⟨p,h⟩ := H R
 let t := p 0 1 x 1
 have eqn := h 0 1 x 1 Z (by decide) (by decide)
 have hv (k : Fin 2) := congrFun (t.property ⟨Z,by decide⟩ ⟨I,by decide⟩ (v k)) (𝟙 I)
 have val (k : Fin 2) := congrFun eqn (v k)
 have E (k : Fin 2) : (k.val : ℤ) = t.val ⟨I,by decide⟩ (𝟙 I) := by
  have A := hv k
  change t.val ⟨Z,_⟩ (v k ≫ 𝟙 I) = _ at A
  rw [Category.comp_id] at A
  have B := val k
  change t.val ⟨Z,_⟩ (v k) = (k.val : ℤ) * 1 at B
  simpa [B] using A
 have := (E 0).trans (E 1).symm
 norm_num at this
