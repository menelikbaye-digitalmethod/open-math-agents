import Mathlib

/-! # Signs in dg Yoneda embedding: proof of existence of Dwyer–Kan model structure on dgcat
https://mathoverflow.net/questions/415844
-/
namespace OMA.S_mo_415844

/-- The graded composition data of a dg category (the differential is irrelevant to
composition preservation). Integers index the cohomological degrees. -/
structure GradedComposition (R : Type*) [CommRing R] (O : Type*)
    (H : O → O → ℤ → Type*) [∀ X Y n, AddCommGroup (H X Y n)]
    [∀ X Y n, Module R (H X Y n)] where
  id : ∀ X, H X X 0
  comp : ∀ {X Y Z p q}, H Y Z p →ₗ[R] H X Y q →ₗ[R] H X Z (p + q)
  assoc : ∀ {W X Y Z p q r} (h : H Y Z p) (g : H X Y q) (f : H W X r),
    HEq (comp (comp h g) f) (comp h (comp g f))
  id_comp : ∀ {X Y p} (f : H X Y p), HEq (comp (id Y) f) f
  comp_id : ∀ {X Y p} (f : H X Y p), HEq (comp f (id X)) f

/-- The component at `W`, on degree `r` elements, of the representable Yoneda map. -/
def yoneda {R : Type*} [CommRing R] {O : Type*} {H : O → O → ℤ → Type*}
    [∀ X Y n, AddCommGroup (H X Y n)] [∀ X Y n, Module R (H X Y n)]
    (C : GradedComposition R O H) {X Y : O} {p : ℤ} (f : H X Y p) (W : O) (r : ℤ) :
    H W X r →ₗ[R] H W Y (p + r) := C.comp f

theorem main :
    (∀ {R : Type} [CommRing R] {O : Type} {H : O → O → ℤ → Type}
      [∀ X Y n, AddCommGroup (H X Y n)] [∀ X Y n, Module R (H X Y n)]
      (C : GradedComposition R O H) {X Y Z W : O} {p q r : ℤ}
      (g : H Y Z p) (f : H X Y q) (a : H W X r),
      HEq (yoneda C (C.comp g f) W r a)
        (yoneda C g W (q + r) (yoneda C f W r a))) ∧
    ¬ (∀ {R : Type} [CommRing R] {O : Type} {H : O → O → ℤ → Type}
      [∀ X Y n, AddCommGroup (H X Y n)] [∀ X Y n, Module R (H X Y n)]
      (C : GradedComposition R O H) {X Y W : O} {r : ℤ}
      (g : H X Y 0) (f : H X X (-1)) (a : H W X r),
      HEq (yoneda C (C.comp g f) W r a)
        (-(yoneda C g W (-1 + r) (yoneda C f W r a)))) := by sorry
end OMA.S_mo_415844
