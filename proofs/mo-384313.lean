import OMAStatements.S_mo_384313
import Mathlib

open CategoryTheory Simplicial OMA.S_mo_384313

theorem OMA.solution : type_of% @OMA.S_mo_384313.main := by
  let b (X : SSet) (n : ℕ) : FreeMonoid (Cells X (n + 1)) →* FreeMonoid (Cells X n) :=
    FreeMonoid.lift fun x => FreeMonoid.ofList (List.ofFn fun i : Fin (n + 2) => X.δ i x)
  have hb (X : SSet) (n : ℕ) (x : Cells X (n + 1)) :
      b X n (FreeMonoid.of x) = FreeMonoid.ofList (List.ofFn fun i : Fin (n + 2) => X.δ i x) := by
    simp [b]
  refine ⟨b, ?_, ?_, ?_⟩
  · intro X n w
    induction w using FreeMonoid.inductionOn with
    | one => simp
    | of x => simp [hb]
    | mul x y hx hy => simp [hx, hy]
  · intro X Y f n
    ext x
    simp only [MonoidHom.comp_apply, FreeMonoid.map_of, hb]
    apply FreeMonoid.toList.injective
    simp only [FreeMonoid.toList_map, FreeMonoid.toList_ofList, List.map_ofFn]
    congr 1
    funext i
    exact ConcreteCategory.congr_hom (SimplicialObject.δ_naturality f i) x
  · intro X x i j h
    have hlen := congrArg (fun w => (FreeMonoid.toList w).length) h
    simp only [FreeMonoid.map_of, hb, FreeMonoid.toList_map,
      FreeMonoid.toList_ofList, List.length_map, List.length_ofFn] at hlen
    omega
