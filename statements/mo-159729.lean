import Mathlib

/-!
# Does the diagonal join functor preserve inner anodyne maps?

Source: https://mathoverflow.net/questions/159729

Question (title: Prove the functor `[n] -> [n] * [n]` preserves inner anodyne). Let
`f : Δ → Δ` be the functor `[n] ↦ [n] ⋆ [n] = [2n+1]`. Extend `f` cocontinuously to a functor
`f_! : SSet → SSet` (that is, the left adjoint of the functor `f^*`). Does `f_!` send (inner)
anodyne maps to (inner) anodyne maps?

## Conventions

* `SimplexCategory` is the category `Δ` of the ordinals `⦋n⦌ = {0 < 1 < ... < n}` (`n ≥ 0`) and
  monotone maps. Simplicial sets are `SSet.{0} = Δᵒᵖ ⥤ Type`.
* `joinDiag : Δ ⥤ Δ` is the functor `f`. On objects it sends `⦋n⦌` to `⦋2n+1⦌`, the join
  `⦋n⦌ ⋆ ⦋n⦌` in which the first copy of `⦋n⦌` is `0, ..., n` and the second copy is
  `n+1, ..., 2n+1`. On a morphism `α : ⦋m⦌ ⟶ ⦋n⦌` it is `α ⋆ α : ⦋2m+1⦌ ⟶ ⦋2n+1⦌`, that is
  `i ↦ α i` for `i ≤ m` and `i ↦ n + 1 + α (i - (m + 1))` for `i > m` (the join of `⦋n⦌` with
  itself, not the twisted arrow variant `⦋n⦌ᵒᵖ ⋆ ⦋n⦌`). The natural number subtraction
  `i - (m + 1)` is only used when `i ≥ m + 1`, so it is exact and no junk value occurs. The
  `example`s below check `joinDiag` on two faces and one degeneracy.
* `f_!` is `joinDiag.op.lan`, the left Kan extension functor along
  `joinDiag.op : Δᵒᵖ ⥤ Δᵒᵖ`. It is the left adjoint of `f^*`, the precomposition with
  `joinDiag.op` (so that `(f^* X)ₙ = X_{2n+1}`), by `Functor.lanAdjunction`; it is cocontinuous
  and satisfies `f_! Δ[n] ≅ Δ[2n+1]`.
* Inner anodyne means Mathlib's `SSet.innerAnodyneExtensions`: the morphisms of simplicial sets
  with the left lifting property against all inner fibrations (equivalently, the saturation of
  the inner horn inclusions `Λ[n, i] ⟶ Δ[n]`, `0 < i < n`).
* The question body writes `(inner) anodyne`. Its title asks about *inner* anodyne maps, and that is
  the claim formalized here: for every inner anodyne morphism `g` of simplicial sets, `f_! g` is
  inner anodyne. (The variant for plain, Kan, anodyne maps is not part of this statement.)
-/

open CategoryTheory Simplicial

namespace OMA.S_mo_159729

/-- The underlying function of `α ⋆ α : ⦋2m+1⦌ ⟶ ⦋2n+1⦌` for a map `α : ⦋m⦌ → ⦋n⦌`:
`i ↦ α i` for `i ≤ m` and `i ↦ n + 1 + α (i - (m + 1))` for `i > m`. -/
def joinFun {m n : ℕ} (α : Fin (m + 1) → Fin (n + 1)) (i : Fin (2 * m + 1 + 1)) :
    Fin (2 * n + 1 + 1) :=
  if h : i.val < m + 1 then
    ⟨(α ⟨i.val, h⟩).val, by have := (α ⟨i.val, h⟩).isLt; omega⟩
  else
    ⟨n + 1 + (α ⟨i.val - (m + 1), by have := i.isLt; omega⟩).val, by
      have := (α ⟨i.val - (m + 1), by have := i.isLt; omega⟩).isLt; omega⟩

/-- The monotone map `α ⋆ α : ⦋2m+1⦌ ⟶ ⦋2n+1⦌` induced by a monotone map `α : ⦋m⦌ ⟶ ⦋n⦌`. -/
def joinMap {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) :
    Fin (2 * m + 1 + 1) →o Fin (2 * n + 1 + 1) where
  toFun := joinFun α
  monotone' := by
    intro i j hij
    have hij' : i.val ≤ j.val := hij
    have hi := i.isLt
    have hj := j.isLt
    have ep : ∀ (k : Fin (2 * m + 1 + 1)) (hk : k.val < m + 1),
        (joinFun α k).val = (α ⟨k.val, hk⟩).val := by
      intro k hk
      simp only [joinFun, dif_pos hk]
    have en : ∀ (k : Fin (2 * m + 1 + 1)) (hk : ¬ k.val < m + 1) (hk' : k.val - (m + 1) < m + 1),
        (joinFun α k).val = n + 1 + (α ⟨k.val - (m + 1), hk'⟩).val := by
      intro k hk hk'
      simp only [joinFun, dif_neg hk]
    rw [Fin.le_def]
    by_cases h1 : i.val < m + 1
    · by_cases h2 : j.val < m + 1
      · rw [ep i h1, ep j h2]
        exact α.monotone (show (⟨i.val, h1⟩ : Fin (m + 1)) ≤ ⟨j.val, h2⟩ from hij')
      · rw [ep i h1, en j h2 (by omega)]
        have := (α ⟨i.val, h1⟩).isLt
        omega
    · have h2 : ¬ j.val < m + 1 := by omega
      rw [en i h1 (by omega), en j h2 (by omega)]
      have := α.monotone (show (⟨i.val - (m + 1), by omega⟩ : Fin (m + 1)) ≤
        ⟨j.val - (m + 1), by omega⟩ from by simp only [Fin.mk_le_mk]; omega)
      have := Fin.le_def.mp this
      omega

/-- The functor `f : Δ → Δ`, `⦋n⦌ ↦ ⦋n⦌ ⋆ ⦋n⦌ = ⦋2n+1⦌`, `α ↦ α ⋆ α`. -/
def joinDiag : SimplexCategory ⥤ SimplexCategory where
  obj n := ⦋2 * n.len + 1⦌
  map α := SimplexCategory.Hom.mk (joinMap α.toOrderHom)
  map_id n := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    apply Fin.ext
    have hi : i.val < 2 * n.len + 1 + 1 := i.isLt
    show (joinFun (fun x : Fin (n.len + 1) => x) i).val = i.val
    by_cases h : i.val < n.len + 1
    · simp only [joinFun, dif_pos h]
    · have h' : i.val - (n.len + 1) < n.len + 1 := by omega
      simp only [joinFun, dif_neg h]
      omega
  map_comp {a b c} f g := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    apply Fin.ext
    have hi : i.val < 2 * a.len + 1 + 1 := i.isLt
    have ep : ∀ {m n : ℕ} (γ : Fin (m + 1) → Fin (n + 1)) (k : Fin (2 * m + 1 + 1))
        (hk : k.val < m + 1), (joinFun γ k).val = (γ ⟨k.val, hk⟩).val := by
      intro m n γ k hk
      simp only [joinFun, dif_pos hk]
    have en : ∀ {m n : ℕ} (γ : Fin (m + 1) → Fin (n + 1)) (k : Fin (2 * m + 1 + 1))
        (hk : ¬ k.val < m + 1) (hk' : k.val - (m + 1) < m + 1),
        (joinFun γ k).val = n + 1 + (γ ⟨k.val - (m + 1), hk'⟩).val := by
      intro m n γ k hk hk'
      simp only [joinFun, dif_neg hk]
    show (joinFun (g.toOrderHom ∘ f.toOrderHom) i).val =
      (joinFun g.toOrderHom (joinFun f.toOrderHom i)).val
    by_cases h1 : i.val < a.len + 1
    · have hb := (f.toOrderHom ⟨i.val, h1⟩).isLt
      have hj : (joinFun f.toOrderHom i).val < b.len + 1 := by
        rw [ep f.toOrderHom i h1]; exact hb
      have e : (⟨(joinFun f.toOrderHom i).val, hj⟩ : Fin (b.len + 1)) =
          f.toOrderHom ⟨i.val, h1⟩ := Fin.ext (ep f.toOrderHom i h1)
      rw [ep (g.toOrderHom ∘ f.toOrderHom) i h1, ep g.toOrderHom (joinFun f.toOrderHom i) hj, e]
      rfl
    · have h1' : i.val - (a.len + 1) < a.len + 1 := by omega
      have hb := (f.toOrderHom ⟨i.val - (a.len + 1), h1'⟩).isLt
      have hj : ¬ (joinFun f.toOrderHom i).val < b.len + 1 := by
        rw [en f.toOrderHom i h1 h1']; omega
      have hj' : (joinFun f.toOrderHom i).val - (b.len + 1) < b.len + 1 := by
        rw [en f.toOrderHom i h1 h1']; omega
      have e : (⟨(joinFun f.toOrderHom i).val - (b.len + 1), hj'⟩ : Fin (b.len + 1)) =
          f.toOrderHom ⟨i.val - (a.len + 1), h1'⟩ :=
        Fin.ext (show (joinFun f.toOrderHom i).val - (b.len + 1) =
            (f.toOrderHom ⟨i.val - (a.len + 1), h1'⟩).val by
          rw [en f.toOrderHom i h1 h1']; omega)
      rw [en (g.toOrderHom ∘ f.toOrderHom) i h1 h1',
        en g.toOrderHom (joinFun f.toOrderHom i) hj hj', e]
      rfl

/-- Controls: the images under `f` of the faces `δ 2, δ 0 : ⦋1⦌ ⟶ ⦋2⦌` and of the degeneracy
`σ 0 : ⦋1⦌ ⟶ ⦋0⦌` are the monotone maps `⦋3⦌ ⟶ ⦋5⦌` with values `0, 1, 3, 4`, resp. `1, 2, 4, 5`,
and `⦋3⦌ ⟶ ⦋1⦌` with values `0, 0, 1, 1`. -/
example : ∀ j : Fin 4, ((joinDiag.map (SimplexCategory.δ (2 : Fin 3))).toOrderHom j).val =
    ![0, 1, 3, 4] j := by decide

example : ∀ j : Fin 4, ((joinDiag.map (SimplexCategory.δ (0 : Fin 3))).toOrderHom j).val =
    ![1, 2, 4, 5] j := by decide

example : ∀ j : Fin 4, ((joinDiag.map (SimplexCategory.σ (0 : Fin 1))).toOrderHom j).val =
    ![0, 0, 1, 1] j := by decide

theorem main : ∀ {X Y : SSet.{0}} (g : X ⟶ Y), SSet.innerAnodyneExtensions g →
    SSet.innerAnodyneExtensions ((joinDiag.op.lan : SSet.{0} ⥤ SSet.{0}).map g) := by
  sorry

end OMA.S_mo_159729
