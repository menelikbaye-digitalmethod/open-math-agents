import OMAStatements.S_mo_314411
import Mathlib

open OMA.S_mo_314411

private theorem twist {G : Type*} [Group G] {u v q s t : G}
    (rel : u * v = q * (v * u)) (hs : ∀ x, Commute s x)
    (hq : ∀ x, Commute q x) (ht : Commute u t) :
    (s * u) * (t * v) = q * ((t * v) * (s * u)) := by
  calc
    (s * u) * (t * v) = s * ((u * t) * v) := by simp only [mul_assoc]
    _ = (s * t) * (u * v) := by rw [ht.eq]; simp only [mul_assoc]
    _ = (s * t) * (q * (v * u)) := by rw [rel]
    _ = q * ((s * t) * (v * u)) := by rw [← mul_assoc, (hq (s * t)).symm.eq, mul_assoc]
    _ = q * (s * ((t * v) * u)) := by simp only [mul_assoc]
    _ = q * ((t * v) * (s * u)) := by rw [← mul_assoc s, (hs (t*v)).eq, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_314411.main := by
  intro A _ q a U V rel universal
  let s := scalarUnitary A a
  have central (b : unitary ℂ) (x : unitary A) : Commute (scalarUnitary A b) x := by
    apply Subtype.ext
    exact Algebra.commutes (b : ℂ) (x : A)
  have hs : ∀ x, Commute s x := central a
  obtain ⟨f, ⟨hfU, hfV⟩, -⟩ := universal (s * U) (U * V)
    (twist rel hs (central q) (Commute.refl U))
  have hinv : ∀ x : unitary A, Commute s⁻¹ x := fun x => (hs x).inv_left
  obtain ⟨g, ⟨hgU, hgV⟩, -⟩ := universal (s⁻¹ * U) ((s * U⁻¹) * V)
    (twist rel hinv (central q) (((hs U).symm).mul_right (Commute.refl U).inv_right))
  obtain ⟨h, _, hu⟩ := universal U V rel
  have hom_ext (k : A →⋆ₐ[ℂ] A) (hU : k (U : A) = (U : A))
      (hV : k (V : A) = (V : A)) : k = StarAlgHom.id ℂ A :=
    (hu k ⟨hU, hV⟩).trans (hu _ ⟨rfl, rfl⟩).symm
  let lift (k : A →⋆ₐ[ℂ] A) := Unitary.map (StarMonoidHom.ofClass k)
  have lift_scalar (k : A →⋆ₐ[ℂ] A) (b : unitary ℂ) : lift k (scalarUnitary A b) = scalarUnitary A b := by
    apply Subtype.ext
    exact k.commutes (b : ℂ)
  have lift_inv (k : A →⋆ₐ[ℂ] A) (x : unitary A) : lift k x⁻¹ = (lift k x)⁻¹ := by
    change lift k (star x) = star (lift k x)
    exact map_star _ _
  have fU : lift f U = s * U := Subtype.ext hfU
  have fV : lift f V = U * V := Subtype.ext hfV
  have gU : lift g U = s⁻¹ * U := Subtype.ext hgU
  have gV : lift g V = (s * U⁻¹) * V := Subtype.ext hgV
  have fS : lift f s = s := lift_scalar f a
  have gS : lift g s = s := lift_scalar g a
  have hgf : g.comp f = StarAlgHom.id ℂ A := by
    apply hom_ext
    · change ((lift g (lift f U) : unitary A) : A) = _
      congr 1
      rw [fU, map_mul, gS, gU]
      group
    · change ((lift g (lift f V) : unitary A) : A) = _
      congr 1
      rw [fV, map_mul, gU, gV]
      calc
        _ = ((s⁻¹ * (U * s)) * U⁻¹) * V := by simp only [mul_assoc]
        _ = V := by rw [← (hs U).eq]; group
  have hfg : f.comp g = StarAlgHom.id ℂ A := by
    apply hom_ext
    · change ((lift f (lift g U) : unitary A) : A) = _
      congr 1
      rw [gU, map_mul, lift_inv, fS, fU]
      group
    · change ((lift f (lift g V) : unitary A) : A) = _
      congr 1
      rw [gV, map_mul, map_mul, fS, lift_inv, fU, fV, (hs U).eq]
      group
  exact ⟨StarAlgEquiv.ofStarAlgHom f g hgf hfg, hfU, hfV⟩
