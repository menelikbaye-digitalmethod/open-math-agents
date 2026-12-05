import OMAStatements.S_mo_432164
import Mathlib

-- Credit: @pmcao
open OMA.S_mo_432164 Polynomial

private theorem image_bounds (P : ℤ[X]) (m p : ℕ) [NeZero m] [NeZero p] :
    (imageSet P m).card ≤ (imageSet P (m * p)).card ∧
    (imageSet P (m * p)).card ≤ p * (imageSet P m).card := by
  classical
  let f := ZMod.castHom (dvd_mul_right m p) (ZMod m)
  have commute (x : ZMod (m*p)) :
      f (P.eval₂ (Int.castRingHom _) x) = P.eval₂ (Int.castRingHom _) (f x) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    exact Subsingleton.elim _ _
  have eq_img : (imageSet P (m*p)).image f = imageSet P m := by
    simp only [imageSet, Finset.image_image]
    rw [show f ∘ _ = P.eval₂ (Int.castRingHom (ZMod m)) ∘ f from funext commute,
      ← Finset.image_image, Finset.image_univ_of_surjective (ZMod.castHom_surjective _)]
  constructor
  · rw [← eq_img]
    exact Finset.card_image_le
  · let encode (x : ZMod (m*p)) := (x.val / m, f x)
    calc
      _ ≤ ((Finset.range p) ×ˢ imageSet P m).card := by
        apply Finset.card_le_card_of_injOn encode
        · intro x hx
          apply Finset.mem_product.mpr
          refine ⟨Finset.mem_range.mpr ?_, ?_⟩
          · apply (Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr
            simpa [Nat.mul_comm] using x.val_lt
          · rw [← eq_img]
            exact Finset.mem_image_of_mem f hx
        · intro x _ y _ he
          have hq : x.val / m = y.val / m := congrArg Prod.fst he
          have hr : x.val % m = y.val % m := by
            have hs : (f x).val = (f y).val := congrArg ZMod.val (congrArg Prod.snd he)
            simpa only [f, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast] using hs
          apply ZMod.val_injective
          rw [← Nat.mod_add_div x.val m, ← Nat.mod_add_div y.val m, hq, hr]
      _ = _ := by simp

theorem OMA.solution : type_of% @OMA.S_mo_432164.main := by
  refine ⟨image_bounds, 1 + 2 * X^3, 2, 2, Nat.prime_two, by decide, ?_⟩
  simp only [unitsInImage, imageSet, Polynomial.eval₂_add, Polynomial.eval₂_one,
    Polynomial.eval₂_mul, Polynomial.eval₂_ofNat, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  decide
