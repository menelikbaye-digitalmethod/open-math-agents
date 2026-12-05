import Mathlib

/-! # When are cohomology operations determined by their action on coefficients?
https://mathoverflow.net/questions/324190

Representable unstable case, in homotopy-category language. `K` represents the
source degree, `H` is the target cohomology functor and `S` is the family of
coefficient probes (spheres for reduced cohomology). All operations are natural.
-/
namespace OMA.S_mo_324190
open CategoryTheory Opposite
universe u v w i
def Op {C : Type u} [Category.{v} C] (K : C) (H : Cᵒᵖ ⥤ Type w) :=
  {t : (X : C) → (X ⟶ K) → H.obj (op X) // ∀ (X Y : C) (f : X ⟶ Y) (a : Y ⟶ K), t X (f ≫ a) = H.map f.op (t Y a)}

theorem main : ∀ {C : Type u} [Category.{v} C] (K : C) (H : Cᵒᵖ ⥤ Type w) {I : Type i} (S : I → C),
    Function.Injective (fun t : Op K H => fun j : I => t.val (S j)) ↔
    Function.Injective (fun c : H.obj (op K) => fun (j : I) (a : S j ⟶ K) => H.map a.op c) := by sorry
end OMA.S_mo_324190
