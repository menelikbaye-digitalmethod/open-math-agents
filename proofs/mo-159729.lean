import OMAStatements.S_mo_159729

/-!
Disproof of `OMA.S_mo_159729.main`.

The horn inclusion `Λ[2, 1] ⟶ Δ[2]` is inner anodyne. If `f_!` preserved inner anodyne maps,
then `f_! Λ[2, 1].ι` would have the left lifting property against `nerve P ⟶ pt`, where `P` is the
diamond poset `a < b, c < d` (the nerve of a category is a quasicategory, so this map is an inner
fibration). By the adjunction `f_! ⊣ f^*`, the horn inclusion `Λ[2, 1].ι` would then have the
lifting property against `f^* (nerve P) ⟶ pt`.

We write down a horn `Λ[2, 1] ⟶ f^* (nerve P)`: its two edges are the 3-simplices `(a, a, c, d)`
and `(a, b, d, d)` of `nerve P` (a 1-simplex of `f^* X` is a 3-simplex of `X`), glued along the
vertex `(a, d)`. A filler is a 2-simplex of `f^* (nerve P)`, that is a 5-simplex of `nerve P`,
whose faces `{0, 1, 3, 4}` and `{1, 2, 4, 5}` are these two edges. It would be forced to be
`(a, a, b, c, d, d)`, which is not monotone since `b ≤ c` fails in `P`.
-/

open CategoryTheory Simplicial SSet Limits

namespace OMA.P_mo_159729

open OMA.S_mo_159729

/-- The diamond poset `a < b, c < d`, as the poset of subsets of `{0, 1}`:
`a = ∅`, `b = {0}`, `c = {1}`, `d = {0, 1}`. -/
abbrev P : Type := Finset (Fin 2)

/-- The functor `f^*`: precomposition with `joinDiag.op`. -/
abbrev Fs : SSet.{0} ⥤ SSet.{0} :=
  (Functor.whiskeringLeft SimplexCategoryᵒᵖ SimplexCategoryᵒᵖ Type).obj joinDiag.op

/-- The simplicial set `f^* (nerve P)`. -/
abbrev LX : SSet.{0} := Fs.obj (nerve P)

/-- The 3-simplex `(a, a, c, d)` of the nerve, a 1-simplex of `f^* (nerve P)`. -/
def xa : ComposableArrows P 3 :=
  (show Monotone ![(∅ : P), ∅, {1}, {0, 1}] from
    Fin.monotone_iff_le_succ.mpr (by decide)).functor

/-- The 3-simplex `(a, b, d, d)` of the nerve, a 1-simplex of `f^* (nerve P)`. -/
def xb : ComposableArrows P 3 :=
  (show Monotone ![(∅ : P), {0}, {0, 1}, {0, 1}] from
    Fin.monotone_iff_le_succ.mpr (by decide)).functor

/-- The first edge of the horn. -/
def a1 : Δ[1] ⟶ LX := yonedaEquiv.symm (xa : LX.obj (Opposite.op ⦋1⦌))

/-- The second edge of the horn. -/
def b1 : Δ[1] ⟶ LX := yonedaEquiv.symm (xb : LX.obj (Opposite.op ⦋1⦌))

/-- The end of the first edge is the start of the second one. -/
theorem hab : stdSimplex.δ 0 ≫ a1 = stdSimplex.δ 1 ≫ b1 := by
  have h0 : stdSimplex.δ 0 ≫ a1 =
      SSet.yonedaEquiv.symm (LX.δ (n := 0) 0 (xa : LX.obj (Opposite.op ⦋1⦌))) :=
    stdSimplex.δ_comp_yonedaEquiv_symm (X := LX) (n := 0) (xa : LX.obj (Opposite.op ⦋1⦌)) 0
  have h1 : stdSimplex.δ 1 ≫ b1 =
      SSet.yonedaEquiv.symm (LX.δ (n := 0) 1 (xb : LX.obj (Opposite.op ⦋1⦌))) :=
    stdSimplex.δ_comp_yonedaEquiv_symm (X := LX) (n := 0) (xb : LX.obj (Opposite.op ⦋1⦌)) 1
  have h2 : LX.δ (n := 0) 0 (xa : LX.obj (Opposite.op ⦋1⦌)) =
      LX.δ (n := 0) 1 (xb : LX.obj (Opposite.op ⦋1⦌)) := by
    apply nerve.ext_of_isThin (C := P)
    funext j
    fin_cases j <;> rfl
  rw [h0, h1, h2]

/-- No monotone 5-simplex has vertex 2 equal to `b` and vertex 3 equal to `c`. -/
theorem final (y : ComposableArrows P 5) (hb : y.obj 2 = ({0} : P)) (hc : y.obj 3 = ({1} : P)) :
    False := by
  have hle : y.obj 2 ≤ y.obj 3 := leOfHom (y.map (homOfLE (by decide : (2 : Fin 6) ≤ 3)))
  rw [hb, hc] at hle
  exact absurd hle (by decide)

end OMA.P_mo_159729

open OMA.S_mo_159729 OMA.P_mo_159729

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159729.main) := by
  intro h
  have h1 : SSet.innerAnodyneExtensions
      ((joinDiag.op.lan : SSet.{0} ⥤ SSet.{0}).map Λ[2, 1].ι) :=
    h _ (SSet.innerAnodyneExtensions.horn_ι (by decide) (by decide))
  have h2 : HasLiftingProperty ((joinDiag.op.lan : SSet.{0} ⥤ SSet.{0}).map Λ[2, 1].ι)
      (terminal.from (nerve P)) :=
    h1 _ (mem_innerFibrations _)
  have h3 : HasLiftingProperty Λ[2, 1].ι (Fs.map (terminal.from (nerve P))) :=
    ((joinDiag.op.lanAdjunction (Type)).hasLiftingProperty_iff Λ[2, 1].ι
      (terminal.from (nerve P))).mp h2
  have hT : IsTerminal (Fs.obj (⊤_ SSet.{0})) :=
    terminalIsTerminal.isTerminalObj Fs (⊤_ SSet.{0})
  have sq : CommSq (horn₂₁.isPushout.desc a1 b1 hab) Λ[2, 1].ι
      (Fs.map (terminal.from (nerve P))) (hT.from Δ[2]) :=
    ⟨hT.hom_ext _ _⟩
  have := h3.sq_hasLift sq
  have hl := sq.fac_left
  set l := sq.lift with hldef
  have e1 : stdSimplex.δ 2 ≫ l = a1 := by
    rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, hl]
    exact horn₂₁.isPushout.inl_desc a1 b1 hab
  have e2 : stdSimplex.δ 0 ≫ l = b1 := by
    rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, hl]
    exact horn₂₁.isPushout.inr_desc a1 b1 hab
  have e1' : LX.δ (n := 1) 2 (yonedaEquiv l : LX.obj (Opposite.op ⦋2⦌)) =
      (xa : LX.obj (Opposite.op ⦋1⦌)) :=
    (stdSimplex.yonedaEquiv_δ_comp l 2).symm.trans
      ((congrArg yonedaEquiv e1).trans (Equiv.apply_symm_apply _ _))
  have e2' : LX.δ (n := 1) 0 (yonedaEquiv l : LX.obj (Opposite.op ⦋2⦌)) =
      (xb : LX.obj (Opposite.op ⦋1⦌)) :=
    (stdSimplex.yonedaEquiv_δ_comp l 0).symm.trans
      ((congrArg yonedaEquiv e2).trans (Equiv.apply_symm_apply _ _))
  have hc : (yonedaEquiv l : ComposableArrows P 5).obj 3 = ({1} : P) :=
    congrArg (fun z : ComposableArrows P 3 => z.obj 2) e1'
  have hb : (yonedaEquiv l : ComposableArrows P 5).obj 2 = ({0} : P) :=
    congrArg (fun z : ComposableArrows P 3 => z.obj 1) e2'
  exact final _ hb hc
