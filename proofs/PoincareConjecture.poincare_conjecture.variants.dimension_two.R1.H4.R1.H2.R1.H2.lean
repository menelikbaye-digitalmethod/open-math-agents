import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R1_H2_R1
import Mathlib

/-!
The quotient admits a cover by the punctured polygon and its open face. Radial
homotopies identify the punctured polygon with a bouquet and the overlap with
a circle. The inclusion of the overlap reads the signed edges in order.

Path subdivision and local path transport are from the merged proof
`PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R1.H4.R1.H1.R1.H1.R1.H1`.
That proof credits PoincareLib (commit `62db01af9388dc1d9b56b66d6674f4c09b2318a2`,
copyright 2026 PoincareLib contributors, Apache-2.0) and Mapher.
-/
section

/- Adapted from Mapher `PoincareMT/Proofs/M54/Mathlib/PathSubdivision.lean` at
`0c5d5c4e1ecbc12703b1994e226df1b15d2e8d39`. -/

/-
# Path subdivision for open covers

The subdivision step in Hatcher's proof of van Kampen (Theorem 1.20,
pp. 43-46), used for Morgan--Tian Proposition 15.3 (pp. 357-358).
The paths have arbitrary endpoints; each small segment is subordinate to
one open set, and the segment classes compose to the original class.
-/


open Set
open scoped unitInterval

namespace Path

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- The straight path between two parameters, used in the subdivision
argument of Hatcher Theorem 1.20, pp. 43-46. -/
private def parameterSegment (a b : unitInterval) : Path a b where
  toFun := Icc.convexComb a b
  continuous_toFun := Icc.continuous_convexComb a b
  source' := Icc.convexComb_zero a b
  target' := Icc.convexComb_one a b

/-- Evaluation of the affinely reparametrized subpath in Hatcher
Theorem 1.20, pp. 43-46. -/
@[simp] private theorem subpath_apply (p : Path x y) (a b t : unitInterval) :
    p.subpath a b t = p (Icc.convexComb a b t) := rfl

/-- A subpath follows only the corresponding closed parameter interval,
as used in Hatcher Theorem 1.20, pp. 43-46. -/
private theorem subpath_mem (p : Path x y) {a b : unitInterval} (hab : a ≤ b)
    {s : Set X} (h : MapsTo p (Icc a b) s) (t : unitInterval) :
    p.subpath a b t ∈ s :=
  h ⟨Icc.le_convexComb hab t, Icc.convexComb_le hab t⟩

/-- Adjacent subpaths compose up to endpoint-fixed homotopy, the basic
subdivision identity in Hatcher Theorem 1.20 (pp. 43-46). -/
private theorem subpath_trans (p : Path x y) (a b c : unitInterval) :
    ((p.subpath a b).trans (p.subpath b c)).Homotopic (p.subpath a c) :=
  ⟨Path.Homotopy.subpathTransSubpath p a b c⟩

/-- Paths subordinate to an open cover generate all homotopy classes of
paths. This is the subdivision part of Hatcher Theorem 1.20 (pp. 43-46). -/
private theorem homotopicQuotient_induction_of_open_cover
    {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = univ)
    (P : ∀ {a b : X}, Homotopic.Quotient a b → Prop)
    (hrefl : ∀ a, P (Homotopic.Quotient.refl a))
    (htrans : ∀ {a b c} (p : Homotopic.Quotient a b)
      (q : Homotopic.Quotient b c), P p → P q → P (p.trans q))
    (hlocal : ∀ {a b} (p : Path a b) (i : ι),
      (∀ t, p t ∈ U i) → P (Homotopic.Quotient.mk p))
    {a b : X} (q : Homotopic.Quotient a b) : P q := by
  induction q using Homotopic.Quotient.ind with
  | mk p =>
    obtain ⟨t, ht0, hmono, ⟨n, hn⟩, hsub⟩ :=
      exists_monotone_Icc_subset_open_cover_unitInterval
        (fun i => (hU i).preimage p.continuous) (by
          intro t _
          have : p t ∈ ⋃ i, U i := hcover.symm ▸ mem_univ _
          simpa only [mem_iUnion, mem_preimage] using this)
    have hpref (k : ℕ) : P (Homotopic.Quotient.mk (p.subpath (t 0) (t k))) := by
      induction k with
      | zero => simpa using hrefl (p (t 0))
      | succ k ih =>
        obtain ⟨i, hi⟩ := hsub k
        have hseg := hlocal (p.subpath (t k) (t (k + 1))) i
          (p.subpath_mem (hmono (Nat.le_succ k)) hi)
        have hcomp := htrans _ _ ih hseg
        rw [← Homotopic.Quotient.mk_trans,
          Homotopic.Quotient.eq.mpr (p.subpath_trans (t 0) (t k) (t (k + 1)))] at hcomp
        exact hcomp
    have h := hpref n
    rw [ht0, hn n le_rfl] at h
    have hcast : ∀ {x y x' y' : X} (p : Path x y)
        (hx : x' = x) (hy : y' = y), P (Homotopic.Quotient.mk p) →
          P (Homotopic.Quotient.mk (p.cast hx hy)) := by
      intro x y x' y' p hx hy
      subst x'
      subst y'
      exact id
    simpa using hcast _ p.source.symm p.target.symm h

end Path

end

section

/- Adapted from Mapher `PoincareMT/Proofs/M54/Mathlib/LocalPathTransport.lean` at
`0c5d5c4e1ecbc12703b1994e226df1b15d2e8d39`. -/

/-
# Coherent local transport on paths

Hatcher's van Kampen proof (Theorem 1.20, pp. 43-46) evaluates small path
segments in a target group. The local condition is that the two routes
around each supported square have the same value. Degenerate squares give
the subdivision identity. This is used for Morgan--Tian Proposition 15.3.
-/


open Set
open scoped unitInterval

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- Affine restriction to a parameter interval in Hatcher's van Kampen
subdivision, Theorem 1.20 (pp. 43-46). -/
private def intervalSubpath (p : C(unitInterval, X)) (a b : unitInterval) : C(unitInterval, X) :=
  p.comp (Path.parameterSegment a b).toContinuousMap

/-- Evaluation of an affine parameter restriction (Hatcher
Theorem 1.20 construction, pp. 43-46). -/
@[simp] private theorem intervalSubpath_apply (p : C(unitInterval, X)) (a b t : unitInterval) :
    p.intervalSubpath a b t = p (Icc.convexComb a b t) := rfl

/-- Restricting to the whole unit interval changes nothing
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
@[simp] private theorem intervalSubpath_zero_one (p : C(unitInterval, X)) :
    p.intervalSubpath 0 1 = p := by
  ext t
  simp

/-- A degenerate restriction is a constant path
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
@[simp] private theorem intervalSubpath_self (p : C(unitInterval, X)) (a : unitInterval) :
    p.intervalSubpath a a = .const _ (p a) := by
  ext t
  simp

/-- A horizontal edge of a parameterized square
(Hatcher Theorem 1.20, pp. 45-46). -/
private def horizontalPath (H : C(unitInterval × unitInterval, X)) (t : unitInterval) :
    C(unitInterval, X) := H.comp ⟨fun s => (s, t), by fun_prop⟩

/-- A vertical edge of a parameterized square
(Hatcher Theorem 1.20, pp. 45-46). -/
private def verticalPath (H : C(unitInterval × unitInterval, X)) (s : unitInterval) :
    C(unitInterval, X) := H.comp ⟨fun t => (s, t), by fun_prop⟩

/-- Evaluation of a horizontal edge (Hatcher Theorem 1.20 construction,
pp. 45-46). -/
@[simp] private theorem horizontalPath_apply (H : C(unitInterval × unitInterval, X))
    (s t : unitInterval) : H.horizontalPath t s = H (s, t) := rfl

/-- Evaluation of a vertical edge (Hatcher Theorem 1.20 construction,
pp. 45-46). -/
@[simp] private theorem verticalPath_apply (H : C(unitInterval × unitInterval, X))
    (s t : unitInterval) : H.verticalPath s t = H (s, t) := rfl

/-- Restrict a square to a rectangle by affine coordinates
(Hatcher Theorem 1.20, pp. 45-46). -/
private def rectangleRestrict (H : C(unitInterval × unitInterval, X))
    (a b c d : unitInterval) : C(unitInterval × unitInterval, X) :=
  H.comp ⟨fun z => (Icc.convexComb a b z.1, Icc.convexComb c d z.2),
    ((Icc.continuous_convexComb a b).comp continuous_fst).prodMk
      ((Icc.continuous_convexComb c d).comp continuous_snd)⟩

/-- Evaluation of a rectangular restriction
(Hatcher Theorem 1.20 construction, pp. 45-46). -/
@[simp] private theorem rectangleRestrict_apply (H : C(unitInterval × unitInterval, X))
    (a b c d : unitInterval) (z : unitInterval × unitInterval) :
    H.rectangleRestrict a b c d z =
      H (Icc.convexComb a b z.1, Icc.convexComb c d z.2) := rfl

/-- The bottom edge of a rectangular restriction
(Hatcher Theorem 1.20 construction, pp. 45-46). -/
@[simp] private theorem rectangleRestrict_bottom (H : C(unitInterval × unitInterval, X))
    (a b c d : unitInterval) :
    (H.rectangleRestrict a b c d).horizontalPath 0 =
      (H.horizontalPath c).intervalSubpath a b := by
  ext t
  simp

/-- The top edge of a rectangular restriction
(Hatcher Theorem 1.20 construction, pp. 45-46). -/
@[simp] private theorem rectangleRestrict_top (H : C(unitInterval × unitInterval, X))
    (a b c d : unitInterval) :
    (H.rectangleRestrict a b c d).horizontalPath 1 =
      (H.horizontalPath d).intervalSubpath a b := by
  ext t
  simp

/-- The left edge of a rectangular restriction
(Hatcher Theorem 1.20 construction, pp. 45-46). -/
@[simp] private theorem rectangleRestrict_left (H : C(unitInterval × unitInterval, X))
    (a b c d : unitInterval) :
    (H.rectangleRestrict a b c d).verticalPath 0 =
      (H.verticalPath a).intervalSubpath c d := by
  ext t
  simp

/-- The right edge of a rectangular restriction
(Hatcher Theorem 1.20 construction, pp. 45-46). -/
@[simp] private theorem rectangleRestrict_right (H : C(unitInterval × unitInterval, X))
    (a b c d : unitInterval) :
    (H.rectangleRestrict a b c d).verticalPath 1 =
      (H.verticalPath b).intervalSubpath c d := by
  ext t
  simp

end ContinuousMap

/-- Local group-valued transport for Hatcher's rectangle proof of
van Kampen (Theorem 1.20, pp. 43-46). Values on paths not contained in any
cover member are irrelevant; global transport is constructed by subdivision. -/
private structure LocalPathTransport {X ι : Type*} [TopologicalSpace X]
    (U : ι → Set X) (G : Type*) [Monoid G] where
  /-- Values of small paths, with arbitrary values allowed on other paths
  (Hatcher Theorem 1.20 construction, pp. 43-46). -/
  value : C(unitInterval, X) → G
  /-- Constant paths have trivial transport
  (Hatcher Theorem 1.20 construction, pp. 43-46). -/
  map_const : ∀ x, value (.const _ x) = 1
  /-- Transport commutes around every square supported in one cover member
  (Hatcher Theorem 1.20 construction, pp. 43-46). -/
  square : ∀ (H : C(unitInterval × unitInterval, X)) (i : ι),
    (∀ z, H z ∈ U i) →
      value (H.horizontalPath 0) * value (H.verticalPath 1) =
        value (H.verticalPath 0) * value (H.horizontalPath 1)

namespace LocalPathTransport

variable {X ι G : Type*} [TopologicalSpace X] {U : ι → Set X} [Monoid G]

private theorem convexComb_mem {a b x y : unitInterval}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (t : unitInterval) :
    Icc.convexComb x y t ∈ Icc a b := by
  rcases le_total x y with h | h
  · exact ⟨hx.1.trans (Icc.le_convexComb h t), (Icc.convexComb_le h t).trans hy.2⟩
  · rw [← Icc.convexComb_symm y x]
    exact ⟨hy.1.trans (Icc.le_convexComb h _), (Icc.convexComb_le h _).trans hx.2⟩

/-- A degenerate square proves the ordered subdivision identity for a
supported interval (Hatcher Theorem 1.20, pp. 43-46). -/
private theorem interval_mul (L : LocalPathTransport U G) (p : C(unitInterval, X))
    {a b c : unitInterval} (hab : a ≤ b) (hbc : b ≤ c) (i : ι)
    (hp : MapsTo p (Icc a c) (U i)) :
    L.value (p.intervalSubpath a b) * L.value (p.intervalSubpath b c) =
      L.value (p.intervalSubpath a c) := by
  let H : C(unitInterval × unitInterval, X) :=
    p.comp ⟨fun z => Icc.convexComb (Icc.convexComb a b z.1)
      (Icc.convexComb a c z.1) z.2,
      Icc.continuous_convexComb_prod.comp
        (((Icc.continuous_convexComb a b).comp continuous_fst).prodMk
          (((Icc.continuous_convexComb a c).comp continuous_fst).prodMk continuous_snd))⟩
  have h := L.square H i (fun z => hp (convexComb_mem
    ⟨Icc.le_convexComb hab z.1, (Icc.convexComb_le hab z.1).trans hbc⟩
    ⟨Icc.le_convexComb (hab.trans hbc) z.1, Icc.convexComb_le (hab.trans hbc) z.1⟩ z.2))
  have hbottom : H.horizontalPath 0 = p.intervalSubpath a b := by ext t; simp [H]
  have hright : H.verticalPath 1 = p.intervalSubpath b c := by ext t; simp [H]
  have hleft : H.verticalPath 0 = .const _ (p a) := by ext t; simp [H]
  have htop : H.horizontalPath 1 = p.intervalSubpath a c := by ext t; simp [H]
  simpa only [hbottom, hright, hleft, htop, L.map_const, one_mul] using h

end LocalPathTransport

end

section

/- Adapted from Mapher `PoincareMT/Proofs/M54/Mathlib/BasedPathTransport.lean` at
`0c5d5c4e1ecbc12703b1994e226df1b15d2e8d39`. -/

/-
# Based transport of arbitrary path classes

The auxiliary basepoint paths in Hatcher's van Kampen proof (Theorem 1.20,
pp. 43-46) assign a based loop to each path. Components not containing the
chosen basepoint have trivial transport. This permits disconnected open
sets in the connected-sum argument of Morgan--Tian Proposition 15.3.
-/


open Set
open scoped unitInterval

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- An interval map viewed as a path between its endpoints, for the
construction in Hatcher Theorem 1.20, pp. 43-46. -/
private def toPath (p : C(unitInterval, X)) : Path (p 0) (p 1) where
  toContinuousMap := p
  source' := rfl
  target' := rfl

end ContinuousMap

namespace Path.Homotopic.Quotient

variable {X : Type*} [TopologicalSpace X] (b : X)
    (tails : ∀ x : X, Joined b x → Path.Homotopic.Quotient b x)

/-- Join a path to the basepoint using chosen tails. Paths in other
components receive value one (Hatcher Theorem 1.20, pp. 43-46). -/
private noncomputable def basedTransport {x y : X} (p : Path.Homotopic.Quotient x y) :
    (FundamentalGroup X b)ᵐᵒᵖ := by
  classical
  exact if hx : Joined b x then
    MulOpposite.op ((tails x hx).trans (p.trans (tails y (hx.trans ⟨p.out⟩)).symm))
  else 1

/-- The formula for based transport on the basepoint component
(Hatcher Theorem 1.20, pp. 43-46). -/
private theorem basedTransport_of_joined {x y : X} (p : Path.Homotopic.Quotient x y)
    (hx : Joined b x) (hy : Joined b y) :
    basedTransport b tails p =
      MulOpposite.op ((tails x hx).trans (p.trans (tails y hy).symm)) := by
  simp only [basedTransport, dif_pos hx]

/-- Transport is trivial on the other path components, in the retraction
construction of Hatcher Theorem 1.20, pp. 43-46. -/
private theorem basedTransport_of_not_joined {x y : X} (p : Path.Homotopic.Quotient x y)
    (hx : ¬ Joined b x) : basedTransport b tails p = 1 := by
  simp only [basedTransport, dif_neg hx]

/-- Changing only the endpoint expressions leaves based transport unchanged
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
@[simp] private theorem basedTransport_cast {x y x' y' : X}
    (p : Path.Homotopic.Quotient x y) (hx : x' = x) (hy : y' = y) :
    basedTransport b tails (p.cast hx hy) = basedTransport b tails p := by
  subst x'
  subst y'
  rw [cast_rfl_rfl]

/-- A constant path has trivial based transport
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
@[simp] private theorem basedTransport_refl (x : X) :
    basedTransport b tails (refl x) = 1 := by
  classical
  by_cases hx : Joined b x
  · rw [basedTransport_of_joined b tails _ hx hx]
    simp only [refl_trans, trans_symm]
    rfl
  · exact basedTransport_of_not_joined b tails _ hx

private theorem symm_trans_cancel {x y z : X} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) : p.symm.trans (p.trans q) = q := by
  rw [← trans_assoc, symm_trans, refl_trans]

/-- The intermediate basepoint paths cancel in a composition, the
algebraic step of Hatcher Theorem 1.20 (pp. 43-46). -/
private theorem basedTransport_trans {x y z : X}
    (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    basedTransport b tails (p.trans q) = basedTransport b tails p * basedTransport b tails q := by
  classical
  by_cases hx : Joined b x
  · have hy : Joined b y := hx.trans ⟨p.out⟩
    have hz : Joined b z := hy.trans ⟨q.out⟩
    rw [basedTransport_of_joined b tails _ hx hz,
      basedTransport_of_joined b tails _ hx hy,
      basedTransport_of_joined b tails _ hy hz]
    apply MulOpposite.unop_injective
    change (tails x hx).trans ((p.trans q).trans (tails z hz).symm) =
      ((tails x hx).trans (p.trans (tails y hy).symm)).trans
        ((tails y hy).trans (q.trans (tails z hz).symm))
    simp only [trans_assoc, symm_trans_cancel]
  · have hy : ¬ Joined b y := fun hy => hx (hy.trans ⟨p.out.symm⟩)
    rw [basedTransport_of_not_joined b tails _ hx,
      basedTransport_of_not_joined b tails _ hx,
      basedTransport_of_not_joined b tails _ hy, one_mul]

end Path.Homotopic.Quotient

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- The two routes around a square are homotopic with endpoints fixed,
as in Hatcher's rectangle argument (Theorem 1.20, pp. 45-46). -/
private theorem square_boundary_homotopic (H : C(unitInterval × unitInterval, X)) :
    ((H.horizontalPath 0).toPath.trans (H.verticalPath 1).toPath).Homotopic
      ((H.verticalPath 0).toPath.trans (H.horizontalPath 1).toPath) := by
  let : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let bottom : Path ((0, 0) : unitInterval × unitInterval) (1, 0) :=
    Path.id.prod (Path.refl 0)
  let right : Path ((1, 0) : unitInterval × unitInterval) (1, 1) :=
    (Path.refl 1).prod Path.id
  let left : Path ((0, 0) : unitInterval × unitInterval) (0, 1) :=
    (Path.refl 0).prod Path.id
  let top : Path ((0, 1) : unitInterval × unitInterval) (1, 1) :=
    Path.id.prod (Path.refl 1)
  have hb : bottom.map H.continuous = (H.horizontalPath 0).toPath := by ext t; rfl
  have hr : right.map H.continuous = (H.verticalPath 1).toPath := by ext t; rfl
  have hl : left.map H.continuous = (H.verticalPath 0).toPath := by ext t; rfl
  have ht : top.map H.continuous = (H.horizontalPath 1).toPath := by ext t; rfl
  obtain ⟨K⟩ := SimplyConnectedSpace.paths_homotopic (bottom.trans right) (left.trans top)
  have h : ((bottom.trans right).map H.continuous).Homotopic
      ((left.trans top).map H.continuous) := ⟨K.map H⟩
  with_unfolding_all simpa only [Path.map_trans, hb, hr, hl, ht, horizontalPath_apply, verticalPath_apply] using h

end ContinuousMap

namespace Path.Homotopic.Quotient

variable {X : Type*} [TopologicalSpace X] (b : X)
    (tails : ∀ x : X, Joined b x → Path.Homotopic.Quotient b x)

/-- Transport of an interval map by adjoining the chosen basepoint paths
(Hatcher Theorem 1.20, pp. 43-46). -/
private noncomputable def basedContinuousTransport (p : C(unitInterval, X)) :
    (FundamentalGroup X b)ᵐᵒᵖ := basedTransport b tails (mk p.toPath)

/-- The continuous-map and path-class descriptions of based transport agree
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
@[simp] private theorem basedContinuousTransport_path {x y : X} (p : Path x y) :
    basedContinuousTransport b tails p.toContinuousMap = basedTransport b tails (mk p) := by
  have hp : p.toContinuousMap.toPath = p.cast p.source p.target := by ext t; rfl
  rw [basedContinuousTransport, hp, mk_cast, basedTransport_cast]

/-- A constant interval map has trivial based transport
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
@[simp] private theorem basedContinuousTransport_const (x : X) :
    basedContinuousTransport b tails (.const _ x) = 1 :=
  basedTransport_refl b tails x

/-- Based path transport commutes around all squares (Hatcher Theorem 1.20,
pp. 45-46), even when the ambient space is disconnected. -/
private theorem basedContinuousTransport_square (H : C(unitInterval × unitInterval, X)) :
    basedContinuousTransport b tails (H.horizontalPath 0) *
        basedContinuousTransport b tails (H.verticalPath 1) =
      basedContinuousTransport b tails (H.verticalPath 0) *
        basedContinuousTransport b tails (H.horizontalPath 1) := by
  unfold basedContinuousTransport
  let p : Path (H (0,0)) (H (1,0)) := (H.horizontalPath 0).toPath
  let q : Path (H (1,0)) (H (1,1)) := (H.verticalPath 1).toPath
  let r : Path (H (0,0)) (H (0,1)) := (H.verticalPath 0).toPath
  let s : Path (H (0,1)) (H (1,1)) := (H.horizontalPath 1).toPath
  have mid : (mk p).trans (mk q) = (mk r).trans (mk s) := by
    rw [← mk_trans, ← mk_trans]
    exact eq.mpr H.square_boundary_homotopic
  exact (basedTransport_trans b tails (mk p) (mk q)).symm.trans
    ((congrArg (basedTransport b tails) mid).trans (basedTransport_trans b tails (mk r) (mk s)))

end Path.Homotopic.Quotient

end

section

/- Adapted from Mapher `PoincareMT/Proofs/M54/Mathlib/DyadicSubdivision.lean` at
`0c5d5c4e1ecbc12703b1994e226df1b15d2e8d39`. -/

/-
# Nested subdivisions of paths and homotopies

The compactness subdivision in Hatcher Theorem 1.20 (pp. 43-46), used for
Morgan--Tian Proposition 15.3 (pp. 357-358). Dyadic meshes provide common
refinements while preserving the order of noncommutative path products.
-/


open Set Metric
open scoped unitInterval

namespace unitInterval

/-- The clipped dyadic mesh, for the rectangle proof of van Kampen in
Hatcher Theorem 1.20 (pp. 43-46). -/
private noncomputable def dyadicPoint (n k : ℕ) : unitInterval :=
  projIcc 0 1 zero_le_one ((k : ℝ) * (1 / 2 : ℝ) ^ n)

private theorem dyadic_scale (n : ℕ) :
    ((2 ^ n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n = 1 := by
  push_cast
  rw [← mul_pow]
  norm_num

/-- Before the last mesh point, clipping has no effect (the mesh for
Hatcher Theorem 1.20, pp. 43-46). -/
private theorem dyadicPoint_coe (n k : ℕ) (hk : k ≤ 2 ^ n) :
    (dyadicPoint n k : ℝ) = (k : ℝ) * (1 / 2 : ℝ) ^ n := by
  have hlo : 0 ≤ (k : ℝ) * (1 / 2 : ℝ) ^ n := by positivity
  have hhi : (k : ℝ) * (1 / 2 : ℝ) ^ n ≤ 1 := by
    calc
      _ ≤ ((2 ^ n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
      _ = 1 := dyadic_scale n
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hlo, hhi⟩)

/-- The mesh starts at zero (Hatcher Theorem 1.20 construction,
pp. 43-46). -/
@[simp] private theorem dyadicPoint_zero (n : ℕ) : dyadicPoint n 0 = 0 := by
  apply Subtype.ext
  rw [dyadicPoint_coe n 0 (Nat.zero_le _)]
  simp

/-- The last point of the mesh is one (Hatcher Theorem 1.20 construction,
pp. 43-46). -/
@[simp] private theorem dyadicPoint_last (n : ℕ) : dyadicPoint n (2 ^ n) = 1 := by
  apply Subtype.ext
  rw [dyadicPoint_coe n (2 ^ n) le_rfl]
  exact dyadic_scale n

/-- Mesh points are monotone, including the clipped tail
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
private theorem dyadicPoint_mono (n : ℕ) : Monotone (dyadicPoint n) := by
  intro i j hij
  apply monotone_projIcc _
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by positivity)

/-- Every second point of the refined mesh is an old mesh point
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
@[simp] private theorem dyadicPoint_even (n k : ℕ) :
    dyadicPoint (n + 1) (2 * k) = dyadicPoint n k := by
  unfold dyadicPoint
  congr 1
  push_cast
  rw [pow_succ]
  ring

/-- Each dyadic cell has diameter at most its mesh size
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
private theorem dyadicPoint_dist_le {n k : ℕ} (hk : k < 2 ^ n)
    {x : unitInterval} (hx : x ∈ Icc (dyadicPoint n k) (dyadicPoint n (k + 1))) :
    dist x (dyadicPoint n k) ≤ (1 / 2 : ℝ) ^ n := by
  have hlo : (dyadicPoint n k : ℝ) ≤ (x : ℝ) := hx.1
  rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  have hhi : (x : ℝ) ≤ (dyadicPoint n (k + 1) : ℝ) := hx.2
  rw [dyadicPoint_coe n k hk.le,
    dyadicPoint_coe n (k + 1) (by omega)] at *
  push_cast at hhi
  nlinarith

/-- Every open cover of the interval admits a subordinate dyadic mesh,
the compactness step in Hatcher Theorem 1.20 (pp. 43-46). -/
private theorem exists_dyadic_subordinate {ι : Type*} (U : ι → Set unitInterval)
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i) :
    ∃ n : ℕ, ∀ k < 2 ^ n, ∃ i,
      Icc (dyadicPoint n k) (dyadicPoint n (k + 1)) ⊆ U i := by
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hcover
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨n, fun k hk => ?_⟩
  obtain ⟨i, hi⟩ := hball (dyadicPoint n k) (mem_univ _)
  exact ⟨i, fun x hx => hi (mem_ball.mpr ((dyadicPoint_dist_le hk hx).trans_lt hn))⟩

/-- Every open cover of a square admits a subordinate dyadic grid,
as in Hatcher's van Kampen homotopy argument (Theorem 1.20, pp. 45-46). -/
private theorem exists_dyadic_square_subordinate {ι : Type*}
    (U : ι → Set (unitInterval × unitInterval))
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i) :
    ∃ n : ℕ, ∀ k < 2 ^ n, ∀ l < 2 ^ n, ∃ i,
      Icc (dyadicPoint n k) (dyadicPoint n (k + 1)) ×ˢ
        Icc (dyadicPoint n l) (dyadicPoint n (l + 1)) ⊆ U i := by
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hcover
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨n, fun k hk l hl => ?_⟩
  obtain ⟨i, hi⟩ := hball (dyadicPoint n k, dyadicPoint n l) (mem_univ _)
  refine ⟨i, fun x hx => hi (mem_ball.mpr ?_)⟩
  rw [Prod.dist_eq]
  exact (max_le (dyadicPoint_dist_le hk hx.1)
    (dyadicPoint_dist_le hl hx.2)).trans_lt hn

/-- A refined dyadic cell lies in the old cell with half its index
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
private theorem dyadic_cell_subset (n k : ℕ) :
    Icc (dyadicPoint (n + 1) k) (dyadicPoint (n + 1) (k + 1)) ⊆
      Icc (dyadicPoint n (k / 2)) (dyadicPoint n (k / 2 + 1)) := by
  rw [← dyadicPoint_even n (k / 2), ← dyadicPoint_even n (k / 2 + 1)]
  exact Icc_subset_Icc ((dyadicPoint_mono _ ) (by omega))
    ((dyadicPoint_mono _) (by omega))

end unitInterval

end

section

/- Adapted from Mapher `PoincareMT/Proofs/M54/Mathlib/GridProduct.lean` at
`0c5d5c4e1ecbc12703b1994e226df1b15d2e8d39`. -/

/-
# Ordered products around a rectangular grid

The algebraic rectangle argument in Hatcher Theorem 1.20 (pp. 45-46),
used for Morgan--Tian Proposition 15.3. If each cell commutes, the outer
rectangle commutes. Products retain their order; a monoid suffices.
-/


namespace List

variable {M : Type*} [Monoid M]

/-- Group adjacent pairs in an ordered finite product, as required by
dyadic refinement in the proof of Hatcher Theorem 1.20 (pp. 43-46). -/
private theorem prod_range_pairs (f : ℕ → M) (n : ℕ) :
    ((range (2 * n)).map f).prod =
      ((range n).map (fun i => f (2 * i) * f (2 * i + 1))).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      prod_range_succ, prod_range_succ, ih, prod_range_succ, mul_assoc]

/-- Commuting cells imply a commuting horizontal strip. This is the
one-row case of Hatcher's rectangle argument (Theorem 1.20, pp. 45-46). -/
private theorem prod_range_strip (h v : ℕ → ℕ → M) (n j : ℕ)
    (hc : ∀ i < n, h i j * v (i + 1) j = v i j * h i (j + 1)) :
    ((range n).map (fun i => h i j)).prod * v n j =
      v 0 j * ((range n).map (fun i => h i (j + 1))).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, mul_assoc, hc n (by omega), ← mul_assoc,
      ih (fun i hi => hc i (by omega)), mul_assoc, ← prod_range_succ]

/-- Commuting cells imply a commuting outer rectangle, with all boundary
products in their original order (Hatcher Theorem 1.20, pp. 45-46). -/
private theorem prod_range_grid (h v : ℕ → ℕ → M) (n m : ℕ)
    (hc : ∀ i < n, ∀ j < m,
      h i j * v (i + 1) j = v i j * h i (j + 1)) :
    ((range n).map (fun i => h i 0)).prod *
        ((range m).map (fun j => v n j)).prod =
      ((range m).map (fun j => v 0 j)).prod *
        ((range n).map (fun i => h i m)).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ← mul_assoc,
      ih (fun i hi j hj => hc i hi j (by omega)), mul_assoc,
      prod_range_strip h v n m (fun i hi => hc i hi m (by omega)),
      ← mul_assoc, ← prod_range_succ]

end List

end

section

/- Adapted from Mapher `PoincareMT/Proofs/M54/Mathlib/PathTransportExtension.lean` at
`0c5d5c4e1ecbc12703b1994e226df1b15d2e8d39`. -/

/-
# Extending local path transport

Dyadic subdivision extends coherent local path values to arbitrary paths.
The value is unchanged by refinement, and the small-square identities imply
the global square identity. This is Hatcher Theorem 1.20 (pp. 43-46), in
the form used for the group retractions of Morgan--Tian Proposition 15.3.
-/


open Set unitInterval

namespace LocalPathTransport

variable {X ι G : Type*} [TopologicalSpace X] {U : ι → Set X} [Monoid G]

/-- Every cell of a dyadic path partition lies in a member of the cover,
as in Hatcher Theorem 1.20 (pp. 43-46). -/
private def Subordinate (U : ι → Set X) (p : C(unitInterval, X)) (n : ℕ) : Prop :=
  ∀ k < 2 ^ n, ∃ i, MapsTo p (Icc (dyadicPoint n k) (dyadicPoint n (k + 1))) (U i)

/-- Subordination is preserved by binary refinement, as used in
Hatcher Theorem 1.20, pp. 43-46. -/
private theorem Subordinate.succ {p : C(unitInterval, X)} {n : ℕ} (h : Subordinate U p n) :
    Subordinate U p (n + 1) := by
  intro k hk
  have hk' : k / 2 < 2 ^ n := by
    rw [pow_succ] at hk
    omega
  obtain ⟨i, hi⟩ := h (k / 2) hk'
  exact ⟨i, hi.mono_left (dyadic_cell_subset n k)⟩

/-- Every later dyadic refinement remains subordinate, as used in
Hatcher Theorem 1.20, pp. 43-46. -/
private theorem Subordinate.mono {p : C(unitInterval, X)} {n m : ℕ}
    (h : Subordinate U p n) (hnm : n ≤ m) : Subordinate U p m := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact ih.succ

/-- The ordered product of local values over one dyadic partition
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
private noncomputable def dyadicValue (L : LocalPathTransport U G) (p : C(unitInterval, X)) (n : ℕ) : G :=
  ((List.range (2 ^ n)).map (fun k =>
    L.value (p.intervalSubpath (dyadicPoint n k) (dyadicPoint n (k + 1))))).prod

/-- Splitting every small segment in two preserves its ordered product
(Hatcher Theorem 1.20, pp. 43-46). -/
private theorem dyadicValue_succ (L : LocalPathTransport U G) (p : C(unitInterval, X))
    {n : ℕ} (h : Subordinate U p n) : L.dyadicValue p (n + 1) = L.dyadicValue p n := by
  unfold dyadicValue
  rw [show 2 ^ (n + 1) = 2 * 2 ^ n by omega, List.prod_range_pairs]
  congr 1
  apply List.map_congr_left
  intro k hk
  obtain ⟨i, hi⟩ := h k (List.mem_range.mp hk)
  have hleft : dyadicPoint n k ≤ dyadicPoint (n + 1) (2 * k + 1) := by
    rw [← dyadicPoint_even n k]
    exact dyadicPoint_mono _ (by omega)
  have hright : dyadicPoint (n + 1) (2 * k + 1) ≤ dyadicPoint n (k + 1) := by
    rw [← dyadicPoint_even n (k + 1)]
    exact dyadicPoint_mono _ (by omega)
  simpa only [dyadicPoint_even, show 2 * k + 1 + 1 = 2 * (k + 1) by omega] using
    L.interval_mul p hleft hright i hi

/-- The dyadic product stabilizes after any subordinate partition
(Hatcher Theorem 1.20, pp. 43-46). -/
private theorem dyadicValue_stable (L : LocalPathTransport U G) (p : C(unitInterval, X))
    {n m : ℕ} (h : Subordinate U p n) (hnm : n ≤ m) :
    L.dyadicValue p m = L.dyadicValue p n := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih => exact (L.dyadicValue_succ p (h.mono hnm)).trans ih

/-- Compactness produces a subordinate dyadic path partition
(Hatcher Theorem 1.20, pp. 43-46). -/
private theorem exists_subordinate (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i)
    (p : C(unitInterval, X)) : ∃ n, Subordinate U p n := by
  apply exists_dyadic_subordinate (fun i => p ⁻¹' U i)
    (fun i => (hU i).preimage p.continuous)
  intro t _
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_univ (p t)))
  exact mem_iUnion.mpr ⟨i, hi⟩

/-- Extend local path transport using any sufficiently fine dyadic mesh,
as in the rectangle proof of Hatcher Theorem 1.20 (pp. 43-46). -/
private noncomputable def extend (L : LocalPathTransport U G)
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i)
    (p : C(unitInterval, X)) : G :=
  L.dyadicValue p (Classical.choose (exists_subordinate hU hcover p))

/-- Every subordinate partition computes the same extended path value
(Hatcher Theorem 1.20, pp. 43-46). -/
private theorem extend_eq_dyadicValue (L : LocalPathTransport U G)
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i)
    (p : C(unitInterval, X)) {n : ℕ} (h : Subordinate U p n) :
    L.extend hU hcover p = L.dyadicValue p n := by
  let m := Classical.choose (exists_subordinate hU hcover p)
  have hm : Subordinate U p m := Classical.choose_spec (exists_subordinate hU hcover p)
  exact (L.dyadicValue_stable p hm (le_max_left m n)).symm.trans
    (L.dyadicValue_stable p h (le_max_right m n))

/-- The extension agrees with the given value on a supported path
(Hatcher Theorem 1.20, pp. 43-46). -/
private theorem extend_eq_local (L : LocalPathTransport U G)
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i)
    (p : C(unitInterval, X)) (i : ι) (hp : ∀ t, p t ∈ U i) :
    L.extend hU hcover p = L.value p := by
  have h : Subordinate U p 0 := fun _ _ => ⟨i, fun t _ => hp t⟩
  rw [L.extend_eq_dyadicValue hU hcover p h]
  have hlast : dyadicPoint 0 1 = 1 := dyadicPoint_last 0
  simp [dyadicValue, hlast]

/-- Extended transport still sends every constant path to the identity
(Hatcher Theorem 1.20 construction, pp. 43-46). -/
private theorem extend_const (L : LocalPathTransport U G)
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i) (x : X) :
    L.extend hU hcover (.const _ x) = 1 := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_univ x))
  rw [L.extend_eq_local hU hcover (.const _ x) i (fun _ => hi), L.map_const]

private theorem horizontal_subordinate
    (H : C(unitInterval × unitInterval, X)) (n : ℕ)
    (hgrid : ∀ k < 2 ^ n, ∀ l < 2 ^ n, ∃ i,
      MapsTo H (Icc (dyadicPoint n k) (dyadicPoint n (k + 1)) ×ˢ
        Icc (dyadicPoint n l) (dyadicPoint n (l + 1))) (U i))
    (j : ℕ) (hj : j ≤ 2 ^ n) :
    Subordinate U (H.horizontalPath (dyadicPoint n j)) n := by
  have hpos : 0 < 2 ^ n := by positivity
  let l := min j (2 ^ n - 1)
  have hl : l < 2 ^ n := by dsimp [l]; omega
  have hlj : l ≤ j := min_le_left _ _
  have hjl : j ≤ l + 1 := by dsimp [l]; omega
  intro k hk
  obtain ⟨i, hi⟩ := hgrid k hk l hl
  exact ⟨i, fun t ht => hi ⟨ht, dyadicPoint_mono n hlj, dyadicPoint_mono n hjl⟩⟩

private theorem vertical_subordinate
    (H : C(unitInterval × unitInterval, X)) (n : ℕ)
    (hgrid : ∀ k < 2 ^ n, ∀ l < 2 ^ n, ∃ i,
      MapsTo H (Icc (dyadicPoint n k) (dyadicPoint n (k + 1)) ×ˢ
        Icc (dyadicPoint n l) (dyadicPoint n (l + 1))) (U i))
    (j : ℕ) (hj : j ≤ 2 ^ n) :
    Subordinate U (H.verticalPath (dyadicPoint n j)) n := by
  have hpos : 0 < 2 ^ n := by positivity
  let k := min j (2 ^ n - 1)
  have hk : k < 2 ^ n := by dsimp [k]; omega
  have hkj : k ≤ j := min_le_left _ _
  have hjk : j ≤ k + 1 := by dsimp [k]; omega
  intro l hl
  obtain ⟨i, hi⟩ := hgrid k hk l hl
  exact ⟨i, fun t ht => hi ⟨⟨dyadicPoint_mono n hkj, dyadicPoint_mono n hjk⟩, ht⟩⟩

/-- Extended transport commutes around every square. The proof multiplies
the local cell identities, as in Hatcher Theorem 1.20 (pp. 45-46). -/
private theorem extend_square (L : LocalPathTransport U G)
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i)
    (H : C(unitInterval × unitInterval, X)) :
    L.extend hU hcover (H.horizontalPath 0) * L.extend hU hcover (H.verticalPath 1) =
      L.extend hU hcover (H.verticalPath 0) * L.extend hU hcover (H.horizontalPath 1) := by
  obtain ⟨n, hn⟩ := exists_dyadic_square_subordinate (fun i => H ⁻¹' U i)
    (fun i => (hU i).preimage H.continuous) (by
      intro t _
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_univ (H t)))
      exact mem_iUnion.mpr ⟨i, hi⟩)
  let h := fun k l => L.value ((H.horizontalPath (dyadicPoint n l)).intervalSubpath
    (dyadicPoint n k) (dyadicPoint n (k + 1)))
  let v := fun k l => L.value ((H.verticalPath (dyadicPoint n k)).intervalSubpath
    (dyadicPoint n l) (dyadicPoint n (l + 1)))
  have hc : ∀ k < 2 ^ n, ∀ l < 2 ^ n,
      h k l * v (k + 1) l = v k l * h k (l + 1) := by
    intro k hk l hl
    obtain ⟨i, hi⟩ := hn k hk l hl
    have hs := L.square (H.rectangleRestrict (dyadicPoint n k) (dyadicPoint n (k + 1))
      (dyadicPoint n l) (dyadicPoint n (l + 1))) i (fun z => hi
        ⟨⟨Icc.le_convexComb (dyadicPoint_mono n (Nat.le_succ k)) z.1,
          Icc.convexComb_le (dyadicPoint_mono n (Nat.le_succ k)) z.1⟩,
         ⟨Icc.le_convexComb (dyadicPoint_mono n (Nat.le_succ l)) z.2,
          Icc.convexComb_le (dyadicPoint_mono n (Nat.le_succ l)) z.2⟩⟩)
    simpa [h, v] using hs
  have hb : Subordinate U (H.horizontalPath 0) n := by
    simpa using horizontal_subordinate (U := U) H n hn 0 (Nat.zero_le _)
  have ht : Subordinate U (H.horizontalPath 1) n := by
    simpa using horizontal_subordinate (U := U) H n hn (2 ^ n) le_rfl
  have hl : Subordinate U (H.verticalPath 0) n := by
    simpa using vertical_subordinate (U := U) H n hn 0 (Nat.zero_le _)
  have hr : Subordinate U (H.verticalPath 1) n := by
    simpa using vertical_subordinate (U := U) H n hn (2 ^ n) le_rfl
  rw [L.extend_eq_dyadicValue hU hcover _ hb, L.extend_eq_dyadicValue hU hcover _ hr,
    L.extend_eq_dyadicValue hU hcover _ hl, L.extend_eq_dyadicValue hU hcover _ ht]
  simpa [dyadicValue, h, v] using List.prod_range_grid h v (2 ^ n) (2 ^ n) hc

end LocalPathTransport

end

section

/- Adapted from Mapher `PoincareMT/Proofs/M54/Mathlib/PathTransportFundamentalGroup.lean` at
`0c5d5c4e1ecbc12703b1994e226df1b15d2e8d39`. -/

/-
# Fundamental-group maps from coherent path transport

The rectangle construction of Hatcher Theorem 1.20 (pp. 43-46) descends to
endpoint-fixed homotopy classes and preserves multiplication. Mathlib's
fundamental-group multiplication reverses path concatenation; opposite
monoids record this convention explicitly. Used for MT Proposition 15.3.
-/


open Set
open scoped unitInterval

namespace LocalPathTransport

variable {X ι G : Type*} [TopologicalSpace X] {U : ι → Set X} [Monoid G]

/-- The extended path values satisfy the transport laws on the whole space
(Hatcher Theorem 1.20, pp. 43-46). -/
private noncomputable def global (L : LocalPathTransport U G)
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i) :
    LocalPathTransport (fun _ : Unit => (univ : Set X)) G where
  value := L.extend hU hcover
  map_const := L.extend_const hU hcover
  square H _ _ := L.extend_square hU hcover H

variable (L : LocalPathTransport (fun _ : Unit => (univ : Set X)) G)

/-- Global transport is invariant under homotopies fixing both endpoints
(Hatcher Theorem 1.20, pp. 45-46). -/
private theorem value_homotopic {x y : X} {p q : Path x y} (hpq : p.Homotopic q) :
    L.value p.toContinuousMap = L.value q.toContinuousMap := by
  obtain ⟨H⟩ := hpq
  let S : C(unitInterval × unitInterval, X) :=
    ⟨fun z => H (z.2, z.1), H.continuous.comp continuous_swap⟩
  have hb : S.horizontalPath 0 = p.toContinuousMap := by ext t; simp [S]
  have ht : S.horizontalPath 1 = q.toContinuousMap := by ext t; simp [S]
  have hl : S.verticalPath 0 = .const _ x := by ext t; simp [S]
  have hr : S.verticalPath 1 = .const _ y := by ext t; simp [S]
  have h := L.square S () (fun _ => mem_univ _)
  simpa only [hb, ht, hl, hr, L.map_const, mul_one, one_mul] using h

/-- Global transport takes concatenation to the ordered product of the
two path values (Hatcher Theorem 1.20, pp. 43-46). -/
private theorem value_trans {x y z : X} (p : Path x y) (q : Path y z) :
    L.value (p.trans q).toContinuousMap =
      L.value p.toContinuousMap * L.value q.toContinuousMap := by
  let half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hleft : (p.trans q).toContinuousMap.intervalSubpath 0 half = p.toContinuousMap := by
    ext t
    change (p.trans q) (Icc.convexComb 0 half t) = p t
    calc
      _ = (p.trans q).extend (Icc.convexComb 0 half t) :=
        ((p.trans q).extend_extends' _).symm
      _ = p.extend (2 * (Icc.convexComb 0 half t : ℝ)) :=
        p.extend_trans_of_le_half q (by
          change (1 - (t : ℝ)) * 0 + (t : ℝ) * (1 / 2) ≤ 1 / 2
          linarith [t.2.2])
      _ = p.extend t := by congr 1; simp [Icc.coe_convexComb, half]; ring
      _ = p t := p.extend_extends' t
  have hright : (p.trans q).toContinuousMap.intervalSubpath half 1 = q.toContinuousMap := by
    ext t
    change (p.trans q) (Icc.convexComb half 1 t) = q t
    calc
      _ = (p.trans q).extend (Icc.convexComb half 1 t) :=
        ((p.trans q).extend_extends' _).symm
      _ = q.extend (2 * (Icc.convexComb half 1 t : ℝ) - 1) :=
        p.extend_trans_of_half_le q (by
          change 1 / 2 ≤ (1 - (t : ℝ)) * (1 / 2) + (t : ℝ) * 1
          linarith [t.2.1])
      _ = q.extend t := by congr 1; simp [Icc.coe_convexComb, half]; ring
      _ = q t := q.extend_extends' t
  have h := L.interval_mul (p.trans q).toContinuousMap
    (a := 0) (b := half) (c := 1)
    (by change (0 : ℝ) ≤ 1 / 2; norm_num)
    (by change (1 / 2 : ℝ) ≤ 1; norm_num) () (fun _ _ => mem_univ _)
  simpa only [hleft, hright, ContinuousMap.intervalSubpath_zero_one] using h.symm


end LocalPathTransport

end

section

/- Adapted from Mapher `PoincareMT/Proofs/M54/Mathlib/VanKampenLocal.lean` at
`0c5d5c4e1ecbc12703b1994e226df1b15d2e8d39`. -/

open Set
open scoped unitInterval

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Restrict a continuous map to a subset containing its image, as used
in Hatcher Theorem 1.20, pp. 43-46. -/
private def restrictRange (p : C(X, Y)) (U : Set Y) (hp : ∀ x, p x ∈ U) : C(X, U) :=
  ⟨fun x => ⟨p x, hp x⟩, p.continuous.subtype_mk hp⟩

/-- Evaluation of a range restriction, as used in Hatcher
Theorem 1.20, pp. 43-46. -/
@[simp] private theorem restrictRange_apply (p : C(X, Y)) (U : Set Y)
    (hp : ∀ x, p x ∈ U) (x : X) : (p.restrictRange U hp x).1 = p x := rfl

end ContinuousMap

end

open Set
open scoped unitInterval

namespace PolygonPresentation

open Topology
open scoped ContinuousMap
open Path.Homotopic.Quotient

noncomputable section

/-- Multiplication follows the order of path concatenation. -/
private abbrev ForwardGroup (X : Type*) [TopologicalSpace X] (b : X) :=
  (FundamentalGroup X b)ᵐᵒᵖ

private abbrev incl {X : Type*} [TopologicalSpace X] (s : Set X) : C(s, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private def descend {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {q : A → B} (hq : IsQuotientMap q)
    (f : C(A, C)) (hf : ∀ a b, q a = q b → f a = f b) : C(B, C) :=
  ⟨fun b => f (hq.surjective b).choose, hq.continuous_iff.mpr (by
    convert f.continuous using 1
    funext a
    exact hf _ _ (hq.surjective (q a)).choose_spec)⟩

@[simp] private theorem descend_apply {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {q : A → B} (hq : IsQuotientMap q)
    (f : C(A, C)) (hf : ∀ a b, q a = q b → f a = f b) (a : A) :
    descend hq f hf (q a) = f a :=
  hf _ _ (hq.surjective (q a)).choose_spec

private def forwardMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {b : X} {c : Y} (h : f b = c) : ForwardGroup X b →* ForwardGroup Y c :=
  (FundamentalGroup.mapOfEq f h).op

private theorem forwardMap_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {b : X} {c : Y} (h : f b = c) (p : Path b b) :
    forwardMap f h (MulOpposite.op (mk p)) =
      MulOpposite.op (mk ((p.map f.continuous).cast h.symm h.symm)) := by
  simp [forwardMap, FundamentalGroup.mapOfEq_apply, ← mk_map]

private def forwardHom {X G : Type*} [TopologicalSpace X] [Monoid G]
    (L : LocalPathTransport (fun _ : Unit => (univ : Set X)) G) (x : X) : ForwardGroup X x →* G where
  toFun p := Quotient.lift (fun q : Path x x => L.value q.toContinuousMap)
    (fun _ _ h => L.value_homotopic h) p.unop
  map_one' := L.map_const x
  map_mul' p q := by
    obtain ⟨p, hp⟩ := Quotient.exists_rep p.unop
    obtain ⟨q, hq⟩ := Quotient.exists_rep q.unop
    cases MulOpposite.unop_injective hp.symm
    cases MulOpposite.unop_injective hq.symm
    exact L.value_trans p q

@[simp] private theorem forwardHom_apply {X G : Type*} [TopologicalSpace X] [Monoid G]
    (L : LocalPathTransport (fun _ : Unit => (univ : Set X)) G) {x : X} (p : Path x x) :
    forwardHom L x (MulOpposite.op (mk p)) = L.value p.toContinuousMap := rfl

private theorem refl_symm' {X : Type*} [TopologicalSpace X] (x : X) :
    (refl x).symm = refl x := rfl

private theorem subgroup_of_local {X : Type*} [TopologicalSpace X]
    {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcov : (⋃ i, U i) = univ)
    {b : X} (tails : ∀ x, Joined b x → Path.Homotopic.Quotient b x)
    (hb : tails b (Joined.refl b) = refl b) (H : Subgroup (ForwardGroup X b))
    (h : ∀ {a c} (p : Path a c) (i : ι), (∀ t, p t ∈ U i) →
      basedTransport b tails (mk p) ∈ H) : H = ⊤ := by
  apply top_unique
  intro p _
  have mem := Path.homotopicQuotient_induction_of_open_cover U hU hcov
    (fun {_ _} q => basedTransport b tails q ∈ H)
    (fun x => by simp)
    (fun p q hp hq => by rw [basedTransport_trans]; exact H.mul_mem hp hq)
    h p.unop
  simpa only [basedTransport_of_joined b tails p.unop (Joined.refl b) (Joined.refl b),
    hb, refl_symm', trans_refl, refl_trans, MulOpposite.op_unop] using mem

private abbrev twoSets {X : Type*} (U V : Set X) : Bool → Set X
  | false => U
  | true => V

private theorem twoSets_open {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (i : Bool) : IsOpen (twoSets U V i) := by
  cases i <;> assumption

private theorem twoSets_union {X : Type*} (U V : Set X) : (⋃ i, twoSets U V i) = U ∪ V := by
  ext x
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩

private def includeLeft {X : Type*} [TopologicalSpace X] (U V : Set X) : C((U ∩ V : Set X), U) :=
  ⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩

private def includeRight {X : Type*} [TopologicalSpace X] (U V : Set X) : C((U ∩ V : Set X), V) :=
  ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩

private theorem extend_hom {X G : Type*} [TopologicalSpace X] [Monoid G]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ)
    {b : U} (tails : ∀ x, Joined b x → Path.Homotopic.Quotient b x)
    (hb : tails b (Joined.refl b) = refl b)
    (φ : ForwardGroup U b →* G)
    (hcompat : ∀ (p : C(I, U)), (∀ t, (p t).1 ∈ V) →
      φ (basedContinuousTransport b tails p) = 1) :
    ∃ F : ForwardGroup X b.val →* G, F.comp (forwardMap (incl U) rfl) = φ := by
  classical
  let val (p : C(I, X)) : G :=
    if hp : ∀ t, p t ∈ U then φ (basedContinuousTransport b tails (p.restrictRange U hp))
    else 1
  have hfirst (p : C(I, X)) (hp : ∀ t, p t ∈ U) :
      val p = φ (basedContinuousTransport b tails (p.restrictRange U hp)) := dif_pos hp
  have hsecond (p : C(I, X)) (hp : ∀ t, p t ∈ V) : val p = 1 := by
    by_cases h : ∀ t, p t ∈ U
    · rw [hfirst p h]
      exact hcompat _ hp
    · exact dif_neg h
  let L : LocalPathTransport (twoSets U V) G :=
    ⟨val, fun x => by
      by_cases hx : x ∈ U
      · rw [hfirst _ (fun _ => hx)]
        change φ (basedContinuousTransport b tails (.const I (⟨x, hx⟩ : U))) = 1
        rw [basedContinuousTransport_const, map_one]
      · exact dif_neg (fun h => hx (h 0)), fun H i hH => by
      cases i with
      | false =>
        have h : ∀ z, H z ∈ U := hH
        rw [hfirst _ (fun t => h (t, 0)), hfirst _ (fun t => h (1, t)),
          hfirst _ (fun t => h (0, t)), hfirst _ (fun t => h (t, 1)), ← map_mul, ← map_mul]
        exact congrArg φ (basedContinuousTransport_square b tails (H.restrictRange U h))
      | true =>
        have h : ∀ z, H z ∈ V := hH
        rw [hsecond _ (fun t => h (t, 0)), hsecond _ (fun t => h (1, t)),
          hsecond _ (fun t => h (0, t)), hsecond _ (fun t => h (t, 1))]⟩
  let hcover : univ ⊆ ⋃ i, twoSets U V i := (by rw [twoSets_union, hcov])
  refine ⟨forwardHom (L.global (twoSets_open hU hV) hcover) b.val, ?_⟩
  ext q
  obtain ⟨p, hp⟩ := Quotient.exists_rep q.unop
  change mk p = q.unop at hp
  rw [← MulOpposite.op_unop q, ← hp, MonoidHom.comp_apply, forwardMap_apply, forwardHom_apply]
  change L.extend (twoSets_open hU hV) hcover _ = _
  rw [L.extend_eq_local (twoSets_open hU hV) hcover _ false (fun t => (p t).2)]
  change val _ = _
  rw [hfirst _ (fun t => (p t).2)]
  have he : (((p.map (incl U).continuous).cast rfl rfl).toContinuousMap.restrictRange U
      (fun t => (p t).2)) = p.toContinuousMap := by ext t; rfl
  rw [he, basedContinuousTransport_path,
    basedTransport_of_joined b tails _ (Joined.refl b) (Joined.refl b), hb]
  simp only [refl_symm', trans_refl, refl_trans]

private def descendInterval {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {q : A → B} (hq : IsQuotientMap q)
    (f : C(A × I, C)) (hf : ∀ a b, q a = q b → ∀ t, f (a, t) = f (b, t)) :
    C(B × I, C) :=
  (descend hq f.curry (fun a b hab => ContinuousMap.ext (hf a b hab))).uncurry

@[simp] private theorem descendInterval_apply {A B C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] {q : A → B} (hq : IsQuotientMap q)
    (f : C(A × I, C)) (hf : ∀ a b, q a = q b → ∀ t, f (a, t) = f (b, t))
    (a : A) (t : I) : descendInterval hq f hf (q a, t) = f (a, t) := by
  simp [descendInterval, ContinuousMap.uncurry_apply, ContinuousMap.curry_apply]

private abbrev Disk := ↥(Metric.closedBall (0 : ℂ) 1)

private def circle (n : ℕ) (s : ℝ) : Circle := Circle.exp (2 * Real.pi * (s / n))

private theorem circle_cont (n : ℕ) : Continuous (circle n) :=
  Circle.exp.continuous.comp (continuous_const.mul (continuous_id.div_const _))

@[simp] private theorem circle_zero (n : ℕ) : circle n 0 = 1 := by simp [circle]

@[simp] private theorem circle_end {n : ℕ} (hn : 0 < n) : circle n n = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp [circle, hn']

private theorem circle_eq {n : ℕ} (hn : 0 < n) {s t : ℝ} (h : circle n s = circle n t) :
    ∃ m : ℤ, s = t + (m : ℝ) * n := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have hn' : 0 < (n : ℝ) := by positivity
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨m, ?_⟩
  have he : (2 * Real.pi) * ((t + (m : ℝ) * n) / n) =
      2 * Real.pi * (t / n) + (m : ℝ) * (2 * Real.pi) := by
    field_simp
  exact (div_left_inj' (ne_of_gt hn')).mp (mul_left_cancel₀ hp (hm.trans he.symm))

private theorem circle_repr {n : ℕ} (hn : 0 < n) (z : Circle) :
    ∃ (i : Fin n) (t : I), circle n ((i : ℕ) + (t : ℝ)) = z := by
  let a := Complex.arg (z : ℂ)
  let b := if a < 0 then a + 2 * Real.pi else a
  have ha₁ : -Real.pi < a := Complex.neg_pi_lt_arg _
  have ha₂ : a ≤ Real.pi := Complex.arg_le_pi _
  have hb : 0 ≤ b ∧ b < 2 * Real.pi := by
    dsimp [b]
    split <;> constructor <;> linarith [Real.pi_pos]
  have hbe : Circle.exp b = z := by
    dsimp [b]
    split
    · rw [Circle.periodic_exp a, Circle.exp_arg]
    · exact Circle.exp_arg _
  let s := b / (2 * Real.pi) * n
  have hp : 0 < 2 * Real.pi := by positivity
  have hn' : 0 < (n : ℝ) := by positivity
  have hs₀ : 0 ≤ s := by exact mul_nonneg (div_nonneg hb.1 hp.le) hn'.le
  have hs₁ : s < n := by
    exact (mul_lt_iff_lt_one_left hn').2 ((div_lt_one hp).2 hb.2)
  have hi : ⌊s⌋₊ < n := (Nat.floor_lt hs₀).2 hs₁
  refine ⟨⟨⌊s⌋₊, hi⟩, ⟨s - ⌊s⌋₊, sub_nonneg.mpr (Nat.floor_le hs₀), ?_⟩, ?_⟩
  · linarith [Nat.lt_floor_add_one s]
  · change Circle.exp (2 * Real.pi * ((↑⌊s⌋₊ + (s - ↑⌊s⌋₊)) / n)) = z
    rw [show (↑⌊s⌋₊ + (s - ↑⌊s⌋₊) : ℝ) = s by ring]
    convert hbe using 2
    dsimp [s]
    field_simp

private def edgeCircle (n : ℕ) : C(Fin n × I, Circle) :=
  ⟨fun x => circle n ((x.1 : ℕ) + (x.2 : ℝ)),
    (circle_cont n).comp
      ((continuous_of_discreteTopology (f := fun i : Fin n => (i.val : ℝ))).comp continuous_fst |>.add
        (continuous_subtype_val.comp continuous_snd))⟩

private theorem edgeCircle_quotient {n : ℕ} (hn : 0 < n) : IsQuotientMap (edgeCircle n) :=
  (edgeCircle n).continuous.isClosedMap.isQuotientMap (edgeCircle n).continuous (fun z => by
    obtain ⟨i, t, ht⟩ := circle_repr hn z
    exact ⟨(i,t), ht⟩)

private abbrev endpoint (t : I) : Prop := t = 0 ∨ t = 1

private theorem endpoint_iff (t : I) : ¬ endpoint t ↔ 0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
  rw [endpoint, not_or]
  constructor
  · rintro ⟨h₀,h₁⟩
    exact ⟨lt_of_le_of_ne t.2.1 (fun h => h₀ (Subtype.ext h.symm)),
      lt_of_le_of_ne t.2.2 (fun h => h₁ (Subtype.ext h))⟩
  · rintro ⟨h₀,h₁⟩
    exact ⟨fun h => by subst t; simp at h₀, fun h => by subst t; simp at h₁⟩

private def wedgeSetoid (k : ℕ) : Setoid (Fin k × I) where
  r x y := x = y ∨ endpoint x.2 ∧ endpoint y.2
  iseqv := ⟨fun _ => Or.inl rfl, fun h => h.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ And.symm),
    fun h j => by
      rcases h with rfl | ⟨hx,hy⟩
      · exact j
      rcases j with rfl | ⟨_,hz⟩
      · exact Or.inr ⟨hx,hy⟩
      exact Or.inr ⟨hx,hz⟩⟩

private abbrev Wedge (k : ℕ) := Quotient (wedgeSetoid k)

private abbrev wedgePoint {k : ℕ} (i : Fin k) (t : I) : Wedge k := @Quotient.mk' _ (wedgeSetoid k) (i,t)

private theorem wedgePoint_eq {k : ℕ} {i j : Fin k} {s t : I} :
    wedgePoint i s = wedgePoint j t ↔ (i = j ∧ s = t) ∨ endpoint s ∧ endpoint t := by
  rw [wedgePoint, wedgePoint, Quotient.eq']
  change ((i,s) = (j,t) ∨ _) ↔ _
  rw [Prod.mk.injEq]

private def vertex {k : ℕ} (i₀ : Fin k) : Wedge k := wedgePoint i₀ 0

private theorem wedgePoint_vertex {k : ℕ} (i₀ : Fin k) {i : Fin k} {t : I}
    (h : endpoint t) : wedgePoint i t = vertex i₀ :=
  wedgePoint_eq.mpr (Or.inr ⟨h,Or.inl rfl⟩)

private def orient (b : Bool) (t : I) : I := if b then t else σ t

@[simp] private theorem orient_invol (b : Bool) (t : I) : orient b (orient b t) = t := by
  cases b <;> simp [orient]

private theorem orient_cont (b : Bool) : Continuous (orient b) := by
  cases b
  · exact unitInterval.continuous_symm
  · exact continuous_id

private theorem orient_endpoint (b : Bool) (t : I) : endpoint (orient b t) ↔ endpoint t := by
  cases b <;> simp [orient, endpoint, unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm]

private theorem edgeCircle_eq {n : ℕ} (hn : 0 < n) {i j : Fin n} {s t : I}
    (h : edgeCircle n (i,s) = edgeCircle n (j,t)) :
    (i = j ∧ s = t) ∨ endpoint s ∧ endpoint t := by
  obtain ⟨m, hm⟩ := circle_eq hn h
  change (i.val : ℝ) + (s : ℝ) = j.val + (t : ℝ) + (m : ℝ) * n at hm
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hi₀ : 0 ≤ (i.val : ℝ) := by positivity
  have hj₀ : 0 ≤ (j.val : ℝ) := by positivity
  have hn' : 0 < (n : ℝ) := by positivity
  by_cases hm₀ : m = 0
  · simp [hm₀] at hm
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have hlt' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
      exact Or.inr ⟨Or.inr (Subtype.ext (by change _ = (1 : ℝ); linarith [s.2.2,t.2.1])),
        Or.inl (Subtype.ext (by change _ = (0 : ℝ); linarith [s.2.2,t.2.1]))⟩
    · have hh : i = j := Fin.ext heq
      subst j
      exact Or.inl ⟨rfl, Subtype.ext (by linarith)⟩
    · have hgt' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hgt
      exact Or.inr ⟨Or.inl (Subtype.ext (by change _ = (0 : ℝ); linarith [s.2.1,t.2.2])),
        Or.inr (Subtype.ext (by change _ = (1 : ℝ); linarith [s.2.1,t.2.2]))⟩
  · rcases lt_or_gt_of_ne hm₀ with hm₁ | hm₁
    · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      have hmn : (m : ℝ) * n ≤ -1 * n := mul_le_mul_of_nonneg_right hm' hn'.le
      exact Or.inr ⟨Or.inl (Subtype.ext (by change _ = (0 : ℝ); linarith [s.2.1,t.2.2])),
        Or.inr (Subtype.ext (by change _ = (1 : ℝ); linarith [s.2.1,t.2.2]))⟩
    · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have hmn : (1 : ℝ) * n ≤ (m : ℝ) * n := mul_le_mul_of_nonneg_right hm' hn'.le
      exact Or.inr ⟨Or.inr (Subtype.ext (by change _ = (1 : ℝ); linarith [s.2.2,t.2.1])),
        Or.inl (Subtype.ext (by change _ = (0 : ℝ); linarith [s.2.2,t.2.1]))⟩

private def attach {k : ℕ} (w : List (Fin k × Bool)) (hn : 0 < w.length) : C(Circle, Wedge k) :=
  descend (edgeCircle_quotient hn)
    ⟨fun x => wedgePoint (w.get x.1).1 (orient (w.get x.1).2 x.2),
      (@continuous_quotient_mk' _ _ (wedgeSetoid k)).comp (continuous_prod_of_discrete_left.mpr
        (fun i => by
          change Continuous (fun t => ((w.get i).1, orient (w.get i).2 t))
          exact continuous_const.prodMk (orient_cont (w.get i).2)))⟩ (by
      rintro ⟨i,s⟩ ⟨j,t⟩ h
      rcases edgeCircle_eq hn h with ⟨rfl,rfl⟩ | ⟨hs,ht⟩
      · rfl
      · exact wedgePoint_eq.mpr (Or.inr ⟨(orient_endpoint _ _).mpr hs, (orient_endpoint _ _).mpr ht⟩))

@[simp] private theorem attach_arc {k : ℕ} (w : List (Fin k × Bool)) (hn : 0 < w.length)
    (i : Fin w.length) (t : I) :
    attach w hn (edgeCircle w.length (i,t)) = wedgePoint (w.get i).1 (orient (w.get i).2 t) :=
  by unfold attach; rw [descend_apply]; rfl

private abbrev wedgeQuot {k : ℕ} (x : Fin k × I) : Wedge k := wedgePoint x.1 x.2

private theorem wedgeQuot_isQuotient {k : ℕ} : IsQuotientMap (@wedgeQuot k) :=
  @isQuotientMap_quotient_mk' _ _ (wedgeSetoid k)

private theorem wedgePoint_cont {k : ℕ} (i : Fin k) : Continuous (wedgePoint i) :=
  wedgeQuot_isQuotient.continuous.comp (continuous_const.prodMk continuous_id)

private def half : I := ⟨1/2, by norm_num⟩

private theorem half_interior : ¬ endpoint half := (endpoint_iff _).mpr (by
  change (0 : ℝ) < 1 / 2 ∧ 1 / 2 < 1
  norm_num)

private def star (k : ℕ) : Set (Wedge k) := (range fun i => wedgePoint i half)ᶜ

@[simp] private theorem wedgePoint_star {k : ℕ} (i : Fin k) (t : I) :
    wedgePoint i t ∈ star k ↔ t ≠ half := by
  constructor
  · intro h eq
    exact h ⟨i, eq.symm ▸ rfl⟩
  · rintro ht ⟨j,hj⟩
    exact (wedgePoint_eq.mp hj).elim (fun h => ht h.2.symm) (fun h => half_interior h.1)

private theorem star_open (k : ℕ) : IsOpen (star k) := by
  apply wedgeQuot_isQuotient.isOpen_preimage.mp
  convert (isClosed_singleton (X := I) (x := half)).isOpen_compl.preimage continuous_snd using 1
  ext ⟨i,t⟩
  exact wedgePoint_star i t

private abbrev EdgeInterval := ↥(Ioo (0 : ℝ) 1)

private abbrev edgeTime (t : EdgeInterval) : I := ⟨t.val,t.2.1.le,t.2.2.le⟩

private def edge (i : Fin k) : Set (Wedge k) := range fun t : EdgeInterval => wedgePoint i (edgeTime t)

@[simp] private theorem wedgePoint_edge {k : ℕ} (i j : Fin k) (t : I) :
    wedgePoint j t ∈ edge i ↔ j = i ∧ ¬ endpoint t := by
  constructor
  · rintro ⟨s,h⟩
    have hs := (endpoint_iff (edgeTime s)).mpr s.2
    rcases wedgePoint_eq.mp h with ⟨rfl,rfl⟩ | he
    · exact ⟨rfl,hs⟩
    · exact (hs he.1).elim
  · rintro ⟨rfl,ht⟩
    exact ⟨⟨t.val,(endpoint_iff _).mp ht⟩,rfl⟩

private theorem edge_open {k : ℕ} (i : Fin k) : IsOpen (edge i) := by
  apply wedgeQuot_isQuotient.isOpen_preimage.mp
  convert (isOpen_discrete ({i} : Set (Fin k))).prod
    ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage (continuous_subtype_val : Continuous ((↑) : I → ℝ))) using 1
  ext ⟨j,t⟩
  change wedgePoint j t ∈ edge i ↔ j ∈ ({i} : Set (Fin k)) ∧ (t : ℝ) ∈ Ioo 0 1
  rw [wedgePoint_edge,endpoint_iff,mem_singleton_iff]
  rfl

private def edgeChart {k : ℕ} (i : Fin k) : C(edge i, EdgeInterval) :=
  let q := (edge i).restrictPreimage (@wedgeQuot k)
  descend (wedgeQuot_isQuotient.restrictPreimage_isOpen (edge_open i))
    ⟨fun x => ⟨x.val.2.val, (endpoint_iff _).mp ((wedgePoint_edge i _ _).mp x.2).2⟩,
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩ (by
      intro a b hab
      have h := wedgePoint_eq.mp (congrArg Subtype.val hab)
      rcases h with ⟨_,het⟩ | he
      · apply Subtype.ext
        exact congrArg (fun t : I => (t : ℝ)) het
      · exact (((wedgePoint_edge i _ _).mp a.2).2 he.1).elim)

@[simp] private theorem edgeChart_val {k : ℕ} (i : Fin k) (t : I)
    (ht : wedgePoint i t ∈ edge i) :
    (edgeChart i ⟨wedgePoint i t,ht⟩).val = (t : ℝ) := by
  unfold edgeChart
  rw [show (⟨wedgePoint i t,ht⟩ : edge i) =
    (edge i).restrictPreimage wedgeQuot (⟨(i,t),ht⟩ : {x : Fin k × I // wedgeQuot x ∈ edge i}) from rfl,
    descend_apply]
  rfl

private theorem edgeChart_right {k : ℕ} (i : Fin k) (x : edge i) :
    wedgePoint i (edgeTime (edgeChart i x)) = x.val := by
  rcases x with ⟨_,⟨t,rfl⟩⟩
  congr 1
  apply Subtype.ext
  exact edgeChart_val i _ _

private def wedgeCover (k : ℕ) : Option (Fin k) → Set (Wedge k)
  | none => star k
  | some i => edge i

private theorem wedgeCover_open (k : ℕ) (i : Option (Fin k)) : IsOpen (wedgeCover k i) := by
  cases i with
  | none => exact star_open k
  | some i => exact edge_open i

private theorem wedgeCover_covers (k : ℕ) : (⋃ i, wedgeCover k i) = univ := by
  apply eq_univ_of_univ_subset
  rintro x -
  obtain ⟨⟨i,t⟩,rfl⟩ := wedgeQuot_isQuotient.surjective x
  by_cases ht : t = half
  · subst t
    exact mem_iUnion.mpr ⟨some i,(wedgePoint_edge i i half).mpr ⟨rfl,half_interior⟩⟩
  · exact mem_iUnion.mpr ⟨none,(wedgePoint_star i t).mpr ht⟩

private def wedgeLoop {k : ℕ} (i₀ i : Fin k) : Path (vertex i₀) (vertex i₀) where
  toFun := wedgePoint i
  continuous_toFun := wedgePoint_cont i
  source' := wedgePoint_vertex i₀ (Or.inl rfl)
  target' := wedgePoint_vertex i₀ (Or.inr rfl)

private theorem segment_eq {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y)
    (a b c : I) : (mk (p.subpath a b)).trans (mk (p.subpath b c)) = mk (p.subpath a c) := by
  rw [← mk_trans]
  exact Path.Homotopic.Quotient.eq.mpr (p.subpath_trans a b c)

private theorem convexComb_between {a b : I} (t : I) :
    min a b ≤ Icc.convexComb a b t ∧ Icc.convexComb a b t ≤ max a b := by
  rcases le_total a b with h | h
  · simpa only [min_eq_left h,max_eq_right h] using
      ⟨Icc.le_convexComb h t,Icc.convexComb_le h t⟩
  · rw [← Icc.convexComb_symm b a, min_eq_right h, max_eq_left h]
    exact ⟨Icc.le_convexComb h _,Icc.convexComb_le h _⟩

private theorem comb_self (a t : I) : Icc.convexComb a a t = a := by
  apply Subtype.ext
  rw [Icc.coe_convexComb]
  ring

private def starEnd (t : I) : I := if t < half then 0 else 1

private theorem starTraverse {t : I} (ht : t ≠ half) (u : I) :
    Icc.convexComb (starEnd t) t u ≠ half := by
  by_cases h : t < half
  · have hh : (0 : I) ≤ t := t.2.1
    rw [starEnd, if_pos h]
    exact ne_of_lt ((Icc.convexComb_le hh u).trans_lt h)
  · have hh : t ≤ (1 : I) := t.2.2
    rw [starEnd, if_neg h, ← Icc.convexComb_symm t 1]
    exact ne_of_gt ((lt_of_le_of_ne (le_of_not_gt h) (Ne.symm ht)).trans_le
      (Icc.le_convexComb hh _))

private theorem starEnd_endpoint (t : I) : endpoint (starEnd t) := by
  unfold starEnd
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem starEnd_of_endpoint {t : I} (h : endpoint t) : starEnd t = t := by
  rcases h with rfl | rfl
  · exact if_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  · exact if_neg (show ¬ (1 : ℝ) < 1 / 2 by norm_num)

private def starContract {k : ℕ} : C(↥(star k) × I, ↥(star k)) :=
  descendInterval (q := (star k).restrictPreimage (@wedgeQuot k))
    (wedgeQuot_isQuotient.restrictPreimage_isOpen (star_open k))
    ⟨fun z => (⟨wedgePoint z.1.val.1 (Icc.convexComb (starEnd z.1.val.2) z.1.val.2 z.2),
      (wedgePoint_star _ _).mpr (starTraverse ((wedgePoint_star _ _).mp z.1.2) _)⟩ : ↥(star k)), by
      apply Continuous.subtype_mk
      change Continuous (wedgeQuot ∘ fun z : {p : Fin k × I // wedgeQuot p ∈ star k} × I =>
        (z.1.val.1, Icc.convexComb (starEnd z.1.val.2) z.1.val.2 z.2))
      apply wedgeQuot_isQuotient.continuous.comp
      refine (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk ?_
      let A := {p : Fin k × I // wedgeQuot p ∈ star k} × I
      have hcont : Continuous (fun z : A => if z.1.val.2 < half then
          Icc.convexComb 0 z.1.val.2 z.2 else Icc.convexComb 1 z.1.val.2 z.2) := by
        apply Continuous.if (p := fun z : {p : Fin k × I // wedgeQuot p ∈ star k} × I =>
          z.1.val.2 < half)
        · let f : {p : Fin k × I // wedgeQuot p ∈ star k} × I → I := fun z => z.1.val.2
          have hf : Continuous f := continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
          have hpre : IsClopen {z | f z < half} := by
            refine ⟨?_, isOpen_lt hf continuous_const⟩
            convert isClosed_le hf continuous_const using 1
            ext z
            exact lt_iff_le_and_ne.trans (and_iff_left ((wedgePoint_star _ _).mp z.1.2))
          rw [hpre.frontier_eq]
          exact fun _ h => h.elim
        · exact Icc.continuous_convexComb_prod.comp (continuous_const.prodMk
            ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))
        · exact Icc.continuous_convexComb_prod.comp (continuous_const.prodMk
            ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))
      convert hcont using 1
      funext z
      unfold starEnd
      split <;> rfl⟩ (by
      intro a b h t
      rcases wedgePoint_eq.mp (congrArg Subtype.val h) with ⟨h₁,h₂⟩ | ⟨ha,hb⟩
      · have : a = b := Subtype.ext (Prod.ext h₁ h₂)
        subst b
        rfl
      · apply Subtype.ext
        change wedgePoint a.val.1 _ = wedgePoint b.val.1 _
        rw [starEnd_of_endpoint ha, starEnd_of_endpoint hb, comb_self, comb_self]
        exact wedgePoint_eq.mpr (Or.inr ⟨ha,hb⟩))

private theorem starContract_val {k : ℕ} (i : Fin k) (t : I) (h : wedgePoint i t ∈ star k) (u : I) :
    ((starContract (⟨wedgePoint i t,h⟩,u)).val : Wedge k) =
      wedgePoint i (Icc.convexComb (starEnd t) t u) := by
  unfold starContract
  rw [show (⟨wedgePoint i t,h⟩ : star k) =
    (star k).restrictPreimage wedgeQuot (⟨(i,t),h⟩ : {x : Fin k × I // wedgeQuot x ∈ star k}) from rfl,
    descendInterval_apply]
  rfl

private theorem vertex_star {k : ℕ} (i₀ : Fin k) : vertex i₀ ∈ star k :=
  (wedgePoint_star _ _).mpr (fun h => half_interior (Or.inl h.symm))

private theorem star_contractible {k : ℕ} (i₀ : Fin k) : ContractibleSpace (star k : Set (Wedge k)) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨⟨vertex i₀,vertex_star i₀⟩, ⟨?_⟩⟩
  refine ContinuousMap.Homotopy.symm
    ⟨starContract.comp (⟨Prod.swap, continuous_swap⟩ : C(I × ↥(star k), ↥(star k) × I)), ?_, ?_⟩
  all_goals
    rintro ⟨x,hx⟩
    obtain ⟨⟨i,t⟩,rfl⟩ := wedgeQuot_isQuotient.surjective x
    apply Subtype.ext
    change (starContract (⟨wedgePoint i t,hx⟩,_)).val = _
    rw [starContract_val]
  · simpa only [Icc.convexComb_zero, ContinuousMap.const_apply] using wedgePoint_vertex i₀ (starEnd_endpoint t)
  · rw [Icc.convexComb_one]
    rfl

private def gauge {k : ℕ} (i : Fin k) (t : ℝ) : FreeGroup (Fin k) :=
  if t < 1/2 then 1 else FreeGroup.of i

private theorem gauge_const {k : ℕ} (i : Fin k) (f : C(I, ℝ))
    (hf : ∀ t, f t ≠ 1/2) : gauge i (f 0) = gauge i (f 1) := by
  unfold gauge
  split <;> split <;> try rfl
  · rename_i h₀ h₁
    obtain ⟨t,ht⟩ := intermediate_value_univ 0 1 f.continuous
      (show (1 / 2 : ℝ) ∈ Icc (f 0) (f 1) from ⟨h₀.le,le_of_not_gt h₁⟩)
    exact (hf t ht).elim
  · rename_i h₀ h₁
    obtain ⟨t,ht⟩ := intermediate_value_univ 1 0 f.continuous
      (show (1 / 2 : ℝ) ∈ Icc (f 1) (f 0) from ⟨h₁.le,le_of_not_gt h₀⟩)
    exact (hf t ht).elim

private theorem edge_unique {k : ℕ} {i j : Fin k} {x : Wedge k}
    (hi : x ∈ edge i) (hj : x ∈ edge j) : i = j := by
  rcases hi with ⟨t,rfl⟩
  exact ((wedgePoint_edge _ _ _).mp hj).1

private def coord {k : ℕ} (i : Fin k) : C(edge i, ℝ) :=
  (⟨Subtype.val,continuous_subtype_val⟩ : C(EdgeInterval, ℝ)).comp (edgeChart i)

/-- Transport is trivial in the star. In an open edge it measures the change
in the generator value assigned to either side of the midpoint. -/
private def wedgeVal {k : ℕ} (p : C(I, Wedge k)) : FreeGroup (Fin k) := by
  classical
  exact if ∀ t, p t ∈ star k then 1
    else if h : ∃ i, ∀ t, p t ∈ edge i then
      (gauge h.choose (coord h.choose ⟨p 0,h.choose_spec 0⟩))⁻¹ *
        gauge h.choose (coord h.choose ⟨p 1,h.choose_spec 1⟩)
    else 1

private theorem wedgeVal_star {k : ℕ} (p : C(I, Wedge k)) (hp : ∀ t, p t ∈ star k) :
    wedgeVal p = 1 := if_pos hp

private theorem wedgeVal_edge {k : ℕ} (i : Fin k) (p : C(I, Wedge k))
    (hp : ∀ t, p t ∈ edge i) :
    wedgeVal p = (gauge i (coord i ⟨p 0,hp 0⟩))⁻¹ * gauge i (coord i ⟨p 1,hp 1⟩) := by
  classical
  by_cases hs : ∀ t, p t ∈ star k
  · rw [wedgeVal_star p hs]
    let f := (coord i).comp (p.restrictRange (edge i) hp)
    have hhalf (t : I) : f t ≠ 1/2 := by
      intro h
      have h' : edgeTime (edgeChart i ⟨p t,hp t⟩) = half := Subtype.ext h
      have h'' := edgeChart_right i ⟨p t,hp t⟩
      rw [h'] at h''
      exact ((wedgePoint_star i half).mp (h'' ▸ hs t)) rfl
    change 1 = (gauge i (f 0))⁻¹ * gauge i (f 1)
    rw [gauge_const i f hhalf, inv_mul_cancel]
  · have h : ∃ j, ∀ t, p t ∈ edge j := ⟨i,hp⟩
    have he := edge_unique (h.choose_spec 0) (hp 0)
    simp only [wedgeVal, if_neg hs, dif_pos h]
    cases he
    rfl

private def wedgeTransport (k : ℕ) : LocalPathTransport (wedgeCover k) (FreeGroup (Fin k)) where
  value := wedgeVal
  map_const x := by
    have h := mem_iUnion.mp (show x ∈ ⋃ i, wedgeCover k i by rw [wedgeCover_covers]; trivial)
    obtain ⟨i,hi⟩ := h
    cases i with
    | none => exact wedgeVal_star _ (fun _ => hi)
    | some j =>
      rw [wedgeVal_edge j _ (fun _ => hi)]
      exact inv_mul_cancel _
  square H i hi := by
    cases i with
    | none =>
      rw [wedgeVal_star _ (fun t => hi (t,0)), wedgeVal_star _ (fun t => hi (1,t)),
        wedgeVal_star _ (fun t => hi (0,t)), wedgeVal_star _ (fun t => hi (t,1))]
    | some j =>
      rw [wedgeVal_edge j _ (fun t => hi (t,0)), wedgeVal_edge j _ (fun t => hi (1,t)),
        wedgeVal_edge j _ (fun t => hi (0,t)), wedgeVal_edge j _ (fun t => hi (t,1))]
      simp only [ContinuousMap.horizontalPath_apply, ContinuousMap.verticalPath_apply]
      group

private def wedgeGlobal (k : ℕ) :=
  (wedgeTransport k).global (wedgeCover_open k) (wedgeCover_covers k ▸ subset_rfl)

private theorem wedgeGlobal_eq {k : ℕ} (p : C(I, Wedge k)) (i : Option (Fin k))
    (hp : ∀ t, p t ∈ wedgeCover k i) : (wedgeGlobal k).value p = wedgeVal p :=
  (wedgeTransport k).extend_eq_local (wedgeCover_open k) (wedgeCover_covers k ▸ subset_rfl) p i hp

private def readWedge {k : ℕ} (i₀ : Fin k) : ForwardGroup (Wedge k) (vertex i₀) →* FreeGroup (Fin k) :=
  forwardHom (wedgeGlobal k) (vertex i₀)

private theorem readWedge_loop {k : ℕ} (i₀ i : Fin k) :
    readWedge i₀ (MulOpposite.op (mk (wedgeLoop i₀ i))) = FreeGroup.of i := by
  let a : I := ⟨1/4,by norm_num⟩
  let c : I := ⟨3/4,by norm_num⟩
  let p := (wedgeLoop i₀ i).toContinuousMap
  let L := wedgeGlobal k
  change L.value p = _
  have ha : (0 : I) ≤ a := by change (0 : ℝ) ≤ 1/4; norm_num
  have hc : c ≤ (1 : I) := by change (3/4 : ℝ) ≤ 1; norm_num
  have hac : a ≤ c := by change (1/4 : ℝ) ≤ 3/4; norm_num
  have ha' : a < half := by change (1/4 : ℝ) < 1/2; norm_num
  have hc' : half < c := by change (1/2 : ℝ) < 3/4; norm_num
  have h₀ (t : I) : p.intervalSubpath 0 a t ∈ wedgeCover k none := by
    change wedgePoint i (Icc.convexComb 0 a t) ∈ star k
    exact (wedgePoint_star _ _).mpr (ne_of_lt ((Icc.convexComb_le ha t).trans_lt ha'))
  have h₁ (t : I) : p.intervalSubpath a c t ∈ wedgeCover k (some i) := by
    apply (wedgePoint_edge _ _ _).mpr
    refine ⟨rfl,(endpoint_iff _).mpr ⟨?_,?_⟩⟩
    · exact lt_of_lt_of_le (show (0 : ℝ) < 1/4 by norm_num) (Icc.le_convexComb hac t)
    · exact lt_of_le_of_lt (Icc.convexComb_le hac t) (show (3/4 : ℝ) < 1 by norm_num)
  have h₂ (t : I) : p.intervalSubpath c 1 t ∈ wedgeCover k none := by
    change wedgePoint i (Icc.convexComb c 1 t) ∈ star k
    exact (wedgePoint_star _ _).mpr (ne_of_gt (hc'.trans_le (Icc.le_convexComb hc t)))
  rw [← p.intervalSubpath_zero_one, ← L.interval_mul p (a := 0) (b := c) (c := 1)
    (ha.trans hac) hc () (fun _ _ => mem_univ _),
    ← L.interval_mul p ha hac () (fun _ _ => mem_univ _)]
  rw [wedgeGlobal_eq _ _ h₀, wedgeGlobal_eq _ _ h₁, wedgeGlobal_eq _ _ h₂,
    wedgeVal_star _ h₀, wedgeVal_star _ h₂, wedgeVal_edge _ _ h₁, one_mul, mul_one]
  have hchart (t : I) (h : wedgePoint i t ∈ edge i) :
      coord i ⟨wedgePoint i t,h⟩ = (t : ℝ) := edgeChart_val _ _ _
  have hpa : p.intervalSubpath a c 0 = wedgePoint i a := by simp [p]; rfl
  have hpc : p.intervalSubpath a c 1 = wedgePoint i c := by simp [p]; rfl
  have hleft : coord i ⟨p.intervalSubpath a c 0,h₁ 0⟩ = (a : ℝ) := by
    exact (congrArg (coord i) (Subtype.ext hpa)).trans (hchart a (hpa ▸ h₁ 0))
  have hright : coord i ⟨p.intervalSubpath a c 1,h₁ 1⟩ = (c : ℝ) := by
    exact (congrArg (coord i) (Subtype.ext hpc)).trans (hchart c (hpc ▸ h₁ 1))
  rw [hleft,hright]
  norm_num [gauge,a,c]

private def restrictPath {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b)
    (s : Set X) (h : ∀ t, p t ∈ s) :
    Path (⟨a,p.source ▸ h 0⟩ : s) (⟨b,p.target ▸ h 1⟩ : s) :=
  ⟨p.toContinuousMap.restrictRange s h, Subtype.ext p.source, Subtype.ext p.target⟩

private theorem restrictPath_map {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b)
    (s : Set X) (h : ∀ t, p t ∈ s) : (restrictPath p s h).map (incl s).continuous = p := by
  ext t
  rfl

private theorem homotopic_in {X : Type*} [TopologicalSpace X] {a b : X} {p q : Path a b}
    (s : Set X) [SimplyConnectedSpace s]
    (hp : ∀ t, p t ∈ s) (hq : ∀ t, q t ∈ s) : p.Homotopic q := by
  simpa only [restrictPath_map] using
    (SimplyConnectedSpace.paths_homotopic (restrictPath p s hp) (restrictPath q s hq)).map (incl s)

private def edgeHomeo {k : ℕ} (i : Fin k) : EdgeInterval ≃ₜ edge i where
  toFun t := ⟨wedgePoint i (edgeTime t),⟨t,rfl⟩⟩
  invFun := edgeChart i
  left_inv t := Subtype.ext (edgeChart_val i (edgeTime t) _)
  right_inv x := Subtype.ext (edgeChart_right i x)
  continuous_toFun := ((wedgePoint_cont i).comp
    (continuous_subtype_val.subtype_mk (p := fun x : ℝ => x ∈ Icc 0 1) _)).subtype_mk _
  continuous_invFun := (edgeChart i).continuous

private theorem edge_simplyConnected {k : ℕ} (i : Fin k) : SimplyConnectedSpace (edge i) := by
  let : ContractibleSpace EdgeInterval :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1/2, by norm_num⟩
  exact (edgeHomeo i).symm.toHomotopyEquiv.simplyConnectedSpace

private def tailOnEdge {k : ℕ} (i₀ i : Fin k) (t : I) : Path (vertex i₀) (wedgePoint i t) :=
  ((wedgeLoop i₀ i).subpath (starEnd t) t).cast
    (wedgePoint_vertex i₀ (starEnd_endpoint t)).symm rfl

private def wedgeTail {k : ℕ} (i₀ : Fin k) (x : Wedge k) : Path (vertex i₀) x :=
  let p := (wedgeQuot_isQuotient.surjective x).choose
  (tailOnEdge i₀ p.1 p.2).cast rfl (wedgeQuot_isQuotient.surjective x).choose_spec.symm

private theorem wedgeTail_point {k : ℕ} (i₀ i : Fin k) (s : I) :
    wedgeTail i₀ (wedgePoint i s) = tailOnEdge i₀ i s := by
  unfold wedgeTail
  let p := (wedgeQuot_isQuotient.surjective (wedgePoint i s)).choose
  have hp : wedgePoint p.1 p.2 = wedgePoint i s :=
    (wedgeQuot_isQuotient.surjective (wedgePoint i s)).choose_spec
  rcases wedgePoint_eq.mp hp with ⟨hi,hs⟩ | ⟨ht,hu⟩
  · ext t
    change wedgePoint p.1 (Icc.convexComb (starEnd p.2) p.2 t) =
      wedgePoint i (Icc.convexComb (starEnd s) s t)
    rw [hi,hs]
  · ext t
    change wedgePoint p.1 (Icc.convexComb (starEnd p.2) p.2 t) =
      wedgePoint i (Icc.convexComb (starEnd s) s t)
    rw [starEnd_of_endpoint ht, starEnd_of_endpoint hu, comb_self, comb_self]
    exact hp

private theorem wedgeTail_vertex {k : ℕ} (i₀ : Fin k) :
    wedgeTail i₀ (vertex i₀) = Path.refl (vertex i₀) := by
  change wedgeTail i₀ (wedgePoint i₀ 0) = _
  rw [wedgeTail_point]
  ext t
  change wedgePoint i₀ (Icc.convexComb (starEnd 0) 0 t) = wedgePoint i₀ 0
  rw [starEnd_of_endpoint (Or.inl rfl), comb_self]

private theorem wedgeTail_star {k : ℕ} {i₀ : Fin k} {x : Wedge k} (hx : x ∈ star k) :
    ∀ t, wedgeTail i₀ x t ∈ star k := by
  obtain ⟨⟨i,s⟩,rfl⟩ := wedgeQuot_isQuotient.surjective x
  rw [wedgeTail_point]
  intro t
  exact (wedgePoint_star _ _).mpr (starTraverse ((wedgePoint_star _ _).mp hx) t)

private theorem class_cast_trans {X : Type*} [TopologicalSpace X] {a b c a' b' c' : X}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c)
    (ha : a' = a) (hb : b' = b) (hc : c' = c) :
    (p.cast ha hb).trans (q.cast hb hc) = (p.trans q).cast ha hc := by
  cases ha; cases hb; cases hc; simp

private def loopsHom {k : ℕ} (i₀ : Fin k) : FreeGroup (Fin k) →* ForwardGroup (Wedge k) (vertex i₀) :=
  FreeGroup.lift fun i => MulOpposite.op (mk (wedgeLoop i₀ i))

private theorem loopsHom_surjective {k : ℕ} (i₀ : Fin k) : Function.Surjective (loopsHom i₀) := by
  apply MonoidHom.range_eq_top.mp
  apply subgroup_of_local (wedgeCover k) (wedgeCover_open k) (wedgeCover_covers k)
    (fun x _ => mk (wedgeTail i₀ x)) (by rw [wedgeTail_vertex, mk_refl])
  intro a c p i hp
  rw [basedTransport_of_joined _ _ _ ⟨wedgeTail i₀ a⟩ ⟨wedgeTail i₀ c⟩]
  change MulOpposite.op ((mk (wedgeTail i₀ a)).trans
    ((mk p).trans (mk (wedgeTail i₀ c)).symm)) ∈ (loopsHom i₀).range
  cases i with
  | none =>
    have ha : a ∈ star k := p.source ▸ hp 0
    have hc : c ∈ star k := p.target ▸ hp 1
    let : ContractibleSpace (star k : Set (Wedge k)) := star_contractible i₀
    rw [← mk_symm, ← mk_trans, ← mk_trans]
    have h := homotopic_in (star k) (p := (wedgeTail i₀ a).trans (p.trans (wedgeTail i₀ c).symm))
      (q := Path.refl (vertex i₀))
      (fun t => by
        simp only [Path.trans_apply, Path.symm_apply]
        split
        · exact wedgeTail_star ha _
        · split
          · exact hp _
          · exact wedgeTail_star hc _)
      (fun _ => vertex_star i₀)
    rw [Path.Homotopic.Quotient.eq.mpr h]
    exact (loopsHom i₀).range.one_mem
  | some i =>
    have ha : a ∈ edge i := p.source ▸ hp 0
    have hc : c ∈ edge i := p.target ▸ hp 1
    rcases ha with ⟨a,rfl⟩
    rcases hc with ⟨c,rfl⟩
    let u : Path (vertex i₀) (vertex i₀) := wedgeLoop i₀ i
    let s := starEnd (edgeTime a)
    let t := starEnd (edgeTime c)
    have hs : vertex i₀ = u s := (wedgePoint_vertex i₀ (starEnd_endpoint _)).symm
    have ht : vertex i₀ = u t := (wedgePoint_vertex i₀ (starEnd_endpoint _)).symm
    let : SimplyConnectedSpace (edge i) := edge_simplyConnected i
    have hsub : mk p = mk (u.subpath (edgeTime a) (edgeTime c)) := by
      apply Path.Homotopic.Quotient.eq.mpr
      refine homotopic_in (edge i) hp (fun v => ?_)
      apply (wedgePoint_edge _ _ _).mpr
      refine ⟨rfl,(endpoint_iff _).mpr ⟨?_,?_⟩⟩
      have h := convexComb_between (a := edgeTime a) (b := edgeTime c) v
      · exact lt_of_lt_of_le (lt_min a.2.1 c.2.1) h.1
      · exact lt_of_le_of_lt (convexComb_between
          (a := edgeTime a) (b := edgeTime c) v).2 (max_lt a.2.2 c.2.2)
    rw [wedgeTail_point, wedgeTail_point, hsub]
    change MulOpposite.op
      (((mk (u.subpath s (edgeTime a))).cast hs rfl).trans
        ((mk (u.subpath (edgeTime a) (edgeTime c))).trans
          (mk (((u.subpath t (edgeTime c)).cast ht rfl).symm)))) ∈ _
    rw [← Path.cast_symm, Path.symm_subpath, mk_cast]
    have hcomp := class_cast_trans (mk (u.subpath (edgeTime a) (edgeTime c)))
      (mk (u.subpath (edgeTime c) t)) rfl rfl ht
    rw [cast_rfl_rfl, segment_eq] at hcomp
    rw [hcomp, class_cast_trans, segment_eq]
    change MulOpposite.op ((mk (u.subpath s t)).cast hs ht) ∈ (loopsHom i₀).range
    have hgen : MulOpposite.op (mk u) ∈ (loopsHom i₀).range :=
      ⟨FreeGroup.of i, FreeGroup.lift_apply_of⟩
    have hst (v w : I) (hv : endpoint v) (hw : endpoint w) :
        MulOpposite.op ((mk (u.subpath v w)).cast
          (wedgePoint_vertex i₀ hv).symm (wedgePoint_vertex i₀ hw).symm) ∈ (loopsHom i₀).range := by
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      · have hpath : ((u.subpath 0 0).cast u.source.symm u.source.symm) = Path.refl (vertex i₀) := by
          ext v; simp
        change MulOpposite.op (mk ((u.subpath 0 0).cast u.source.symm u.source.symm)) ∈ _
        rw [hpath]
        exact (loopsHom i₀).range.one_mem
      · have hpath : ((u.subpath 0 1).cast u.source.symm u.target.symm) = u := by ext v; simp
        change MulOpposite.op (mk ((u.subpath 0 1).cast u.source.symm u.target.symm)) ∈ _
        rw [hpath]
        exact hgen
      · have hpath : ((u.subpath 1 0).cast u.target.symm u.source.symm) = u.symm := by
          rw [← Path.symm_subpath]
          ext v
          simp [Path.symm_apply]
        change MulOpposite.op (mk ((u.subpath 1 0).cast u.target.symm u.source.symm)) ∈ _
        rw [hpath]
        rw [mk_symm]
        exact (loopsHom i₀).range.inv_mem hgen
      · have hpath : ((u.subpath 1 1).cast u.target.symm u.target.symm) = Path.refl (vertex i₀) := by
          ext v; simp
        change MulOpposite.op (mk ((u.subpath 1 1).cast u.target.symm u.target.symm)) ∈ _
        rw [hpath]
        exact (loopsHom i₀).range.one_mem
    exact hst s t (starEnd_endpoint _) (starEnd_endpoint _)

private def wedgeEquiv {k : ℕ} (i₀ : Fin k) : FreeGroup (Fin k) ≃* ForwardGroup (Wedge k) (vertex i₀) :=
  MulEquiv.ofBijective (loopsHom i₀) ⟨(show Function.LeftInverse (readWedge i₀) (loopsHom i₀) from by
    have h : (readWedge i₀).comp (loopsHom i₀) = MonoidHom.id _ := by
      apply FreeGroup.ext_hom
      intro i
      simpa only [MonoidHom.comp_apply, loopsHom, FreeGroup.lift_apply_of, MonoidHom.id_apply] using
        readWedge_loop i₀ i
    exact DFunLike.congr_fun h).injective, loopsHom_surjective i₀⟩

private theorem attach_quotient {k : ℕ} (w : List (Fin k × Bool)) (hn : 0 < w.length)
    (hw : ∀ g : Fin k, ∃ e ∈ w, e.1 = g) : IsQuotientMap (attach w hn) := by
  let e : C(Fin w.length × I, Fin k × I) :=
    ⟨fun x => ((w.get x.1).1, orient (w.get x.1).2 x.2),
      continuous_prod_of_discrete_left.mpr (fun i => by
        change Continuous (fun t => ((w.get i).1, orient (w.get i).2 t))
        exact continuous_const.prodMk (orient_cont (w.get i).2))⟩
  have he : IsQuotientMap e := e.continuous.isClosedMap.isQuotientMap e.continuous (by
    rintro ⟨g,t⟩
    obtain ⟨z,hz,hg⟩ := hw g
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hz
    refine ⟨(i,orient (w.get i).2 t),?_⟩
    change ((w.get i).1, orient (w.get i).2 (orient (w.get i).2 t)) = (g,t)
    rw [orient_invol,hi,hg])
  apply (edgeCircle_quotient hn).of_comp_isQuotientMap
  have hh : (attach w hn : Circle → Wedge k) ∘ edgeCircle w.length = wedgeQuot ∘ e := by
    funext x
    rcases x with ⟨i,t⟩
    exact attach_arc w hn i t
  rw [hh]
  exact wedgeQuot_isQuotient.comp he

private def polarPoint (r : I) (z : Circle) : Disk :=
  ⟨(r : ℝ) • (z : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg r.2.1]
    exact r.2.2⟩

private def polar : C(I × Circle, Disk) :=
  ⟨fun p => polarPoint p.1 p.2,
    ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

@[simp] private theorem polar_norm (r : I) (z : Circle) :
    ‖(polarPoint r z : ℂ)‖ = (r : ℝ) := by
  simp [polarPoint, Circle.norm_coe, Real.norm_of_nonneg r.2.1]

private theorem polar_unique {r s : I} {z z' : Circle} (h : polarPoint r z = polarPoint s z')
    (hr : 0 < (r : ℝ)) : r = s ∧ z = z' := by
  have hnorm := congrArg (fun x : Disk => ‖(x : ℂ)‖) h
  simp only [polar_norm] at hnorm
  have eq : r = s := Subtype.ext hnorm
  subst s
  refine ⟨rfl, Subtype.ext ?_⟩
  exact smul_right_injective ℂ (ne_of_gt hr) (congrArg Subtype.val h)

private abbrev boundary (z : Circle) : Disk := polarPoint 1 z

@[simp] private theorem boundary_val (z : Circle) : (boundary z : ℂ) = (z : ℂ) := by
  change (1 : ℝ) • (z : ℂ) = _
  simp

private theorem polar_quotient : IsQuotientMap polar :=
  polar.continuous.isClosedMap.isQuotientMap polar.continuous (fun x => by
    let r : I := ⟨‖(x : ℂ)‖,norm_nonneg _,by have hx := x.2; rwa [Metric.mem_closedBall, dist_zero_right] at hx⟩
    by_cases h : (x : ℂ) = 0
    · refine ⟨(0,1),Subtype.ext ?_⟩
      simp [polar, polarPoint, h]
    · have hnorm : ‖(x : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr h
      let z : Circle := ⟨(‖(x : ℂ)‖⁻¹ : ℝ) • (x : ℂ), by
        change (‖(x : ℂ)‖⁻¹ : ℝ) • (x : ℂ) ∈ Metric.sphere 0 1
        rw [mem_sphere_zero_iff_norm]
        rw [norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hnorm]⟩
      refine ⟨(r,z), Subtype.ext ?_⟩
      change ‖(x : ℂ)‖ • (‖(x : ℂ)‖⁻¹ • (x : ℂ)) = _
      rw [smul_smul, mul_inv_cancel₀ hnorm, one_smul])

private abbrev EdgeRel {k : ℕ} (w : List (Fin k × Bool)) (x y : Disk) :=
  x = y ∨
    ∃ (i j : ℕ) (hi : i < w.length) (hj : j < w.length) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
      (w.get ⟨i, hi⟩).1 = (w.get ⟨j, hj⟩).1 ∧
      (x : ℂ) = Complex.exp ((2 * Real.pi * (((i : ℝ) + t) / w.length) : ℝ) * Complex.I) ∧
      (y : ℂ) = Complex.exp ((2 * Real.pi * (((j : ℝ) +
        (if (w.get ⟨i, hi⟩).2 = (w.get ⟨j, hj⟩).2 then t else 1 - t)) / w.length) : ℝ) *
          Complex.I)

private abbrev VertexRel {k : ℕ} (w : List (Fin k × Bool)) {Y : Type*} (q : Disk → Y) :=
  ∀ (i : ℕ) (x y : Disk), i ≤ w.length →
    (x : ℂ) = Complex.exp ((2 * Real.pi * ((i : ℝ) / w.length) : ℝ) * Complex.I) →
    (y : ℂ) = 1 → q x = q y

private theorem orient_pair (a b : Bool) (t : I) :
    (orient b (orient a t) : ℝ) = if a = b then (t : ℝ) else 1 - (t : ℝ) := by
  cases a <;> cases b <;> simp [orient]

private theorem edgeRel_iff {k : ℕ} (w : List (Fin k × Bool)) (x y : Disk) :
    EdgeRel w x y ↔ x = y ∨ ∃ (i j : Fin w.length) (t : I),
      (w.get i).1 = (w.get j).1 ∧ x = boundary (edgeCircle w.length (i,t)) ∧
      y = boundary (edgeCircle w.length (j,orient (w.get j).2 (orient (w.get i).2 t))) := by
  apply or_congr_right
  constructor
  · rintro ⟨i,j,hi,hj,t,ht₀,ht₁,hg,hx,hy⟩
    refine ⟨⟨i,hi⟩,⟨j,hj⟩,⟨t,ht₀,ht₁⟩,hg,Subtype.ext ?_,Subtype.ext ?_⟩
    · simpa only [boundary_val,Circle.coe_exp,edgeCircle,circle,ContinuousMap.coe_mk] using hx
    · simpa only [boundary_val,Circle.coe_exp,edgeCircle,circle,ContinuousMap.coe_mk,orient_pair] using hy
  · rintro ⟨i,j,t,hg,rfl,rfl⟩
    exact ⟨i,j,i.isLt,j.isLt,t.val,t.2.1,t.2.2,hg,by simp [circle,edgeCircle,Circle.coe_exp],by
      simp only [boundary_val,Circle.coe_exp,edgeCircle,circle,ContinuousMap.coe_mk,orient_pair]⟩

private theorem rel_fibers {k : ℕ} (w : List (Fin k × Bool)) (hn : 0 < w.length)
    {x y : Disk} (h : Relation.EqvGen (EdgeRel w) x y) :
    x = y ∨ ∃ z z' : Circle, x = boundary z ∧ y = boundary z' ∧ attach w hn z = attach w hn z' := by
  induction h with
  | rel x y h =>
    rcases (edgeRel_iff w x y).mp h with h | ⟨i,j,t,hg,rfl,rfl⟩
    · exact Or.inl h
    · refine Or.inr ⟨_,_,rfl,rfl,?_⟩
      rw [attach_arc, attach_arc, orient_invol,hg]
  | refl x => exact Or.inl rfl
  | symm x y _ ih =>
    rcases ih with rfl | ⟨z,z',rfl,rfl,he⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨z',z,rfl,rfl,he.symm⟩
  | trans x y z _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | ⟨a,b,rfl,rfl,hab⟩
    · exact ih₂
    rcases ih₂ with h | ⟨c,d,hbc,rfl,hcd⟩
    · exact h ▸ Or.inr ⟨a,b,rfl,rfl,hab⟩
    have h : b = c := Subtype.ext (by simpa using congrArg (fun x : Disk => (x : ℂ)) hbc)
    subst c
    exact Or.inr ⟨a,d,rfl,rfl,hab.trans hcd⟩

private theorem vertex_arc {k : ℕ} (w : List (Fin k × Bool)) {Y : Type*} (q : Disk → Y)
    (hvertex : VertexRel w q) (i : Fin w.length) (t : I) (ht : endpoint t) :
    q (boundary (edgeCircle w.length (i,t))) = q (boundary 1) := by
  rcases ht with rfl | rfl
  · apply hvertex i.val _ _ i.isLt.le
    · simp [edgeCircle,circle]
    · simp
  · apply hvertex (i.val + 1) _ _ i.isLt
    · simp [edgeCircle,circle]
    · simp

private theorem attach_fiber {k : ℕ} (w : List (Fin k × Bool)) (hn : 0 < w.length)
    {Y : Type*} (q : Disk → Y) (hrel : ∀ x y, q x = q y ↔ Relation.EqvGen (EdgeRel w) x y)
    (hvertex : VertexRel w q) {z z' : Circle} (h : attach w hn z = attach w hn z') :
    q (boundary z) = q (boundary z') := by
  obtain ⟨i,t,ht⟩ := circle_repr hn z
  obtain ⟨j,u,hu⟩ := circle_repr hn z'
  change edgeCircle w.length (i,t) = z at ht
  change edgeCircle w.length (j,u) = z' at hu
  subst z
  subst z'
  simp only [attach_arc,wedgePoint_eq] at h
  rcases h with ⟨hg,ht⟩ | ⟨ht,hu⟩
  · apply (hrel _ _).mpr
    apply Relation.EqvGen.rel
    apply (edgeRel_iff w _ _).mpr
    refine Or.inr ⟨i,j,t,hg,rfl,?_⟩
    rw [ht,orient_invol]
  · exact (vertex_arc w q hvertex i t ((orient_endpoint _ _).mp ht)).trans
      (vertex_arc w q hvertex j u ((orient_endpoint _ _).mp hu)).symm

private theorem radius_compatible {k : ℕ} (w : List (Fin k × Bool)) (hn : 0 < w.length)
    {Y : Type*} {q : Disk → Y} (hrel : ∀ x y, q x = q y ↔ Relation.EqvGen (EdgeRel w) x y)
    {x y : Disk} (h : q x = q y) : ‖(x : ℂ)‖ = ‖(y : ℂ)‖ := by
  rcases rel_fibers w hn ((hrel _ _).mp h) with rfl | ⟨z,z',rfl,rfl,_⟩
  · rfl
  · simp [Circle.norm_coe]

private structure Polygon {Y : Type*} [TopologicalSpace Y] {k : ℕ} (w : List (Fin k × Bool)) where
  index : Fin k
  positive : 0 < w.length
  occurs : ∀ i : Fin k, ∃ e ∈ w, e.1 = i
  q : C(Disk, Y)
  quotient : IsQuotientMap q
  fibers : ∀ x y, q x = q y ↔ Relation.EqvGen (EdgeRel w) x y
  vertices : VertexRel w q

section Geometry

variable {Y : Type*} [TopologicalSpace Y] {k : ℕ} {w : List (Fin k × Bool)} (P : Polygon (Y := Y) w)

private def Polygon.radius : C(Y, ℝ) :=
  descend P.quotient ⟨fun x => ‖(x : ℂ)‖,continuous_subtype_val.norm⟩
    (fun _ _ => radius_compatible w P.positive P.fibers)

@[simp] private theorem Polygon.radius_polar (r : I) (z : Circle) :
    P.radius (P.q (polarPoint r z)) = (r : ℝ) := by
  unfold Polygon.radius
  rw [descend_apply]
  exact polar_norm r z

private abbrev Polygon.region (R : Set ℝ) := P.radius ⁻¹' R

private theorem Polygon.region_open {R : Set ℝ} (hR : IsOpen R) : IsOpen (P.region R) :=
  hR.preimage P.radius.continuous

private abbrev Polygon.polarQ (R : Set ℝ) :=
  (P.region R).restrictPreimage (P.q ∘ polar)

private theorem Polygon.polarQuot {R : Set ℝ} (hR : IsOpen R) : IsQuotientMap (P.polarQ R) :=
  (P.quotient.comp polar_quotient).restrictPreimage_isOpen (P.region_open hR)

private theorem Polygon.repr_region {R : Set ℝ} (hR : IsOpen R) (y : P.region R) :
    ∃ (r : I) (z : Circle) (_hr : (r : ℝ) ∈ R), y.val = P.q (polarPoint r z) := by
  obtain ⟨⟨⟨r,z⟩,hr⟩, hy⟩ := (P.polarQuot hR).surjective y
  exact ⟨r,z,by simpa only [mem_preimage,Function.comp_apply, show polar (r,z) = polarPoint r z from rfl,
    P.radius_polar] using hr,(congrArg Subtype.val hy).symm⟩

private abbrev Polygon.at (R : Set ℝ) (r : I) (z : Circle) (hr : (r : ℝ) ∈ R) : P.region R :=
  ⟨P.q (polarPoint r z),by change P.radius (P.q (polarPoint r z)) ∈ R; rw [P.radius_polar]; exact hr⟩

private theorem Polygon.polar_eq_cases {r s : I} {z z' : Circle}
    (h : P.q (polarPoint r z) = P.q (polarPoint s z')) :
    r = s ∧ (r = 0 ∨ z = z' ∨ (r = 1 ∧ attach w P.positive z = attach w P.positive z')) := by
  have hre : r = s := Subtype.ext (by
    simpa only [P.radius_polar] using congrArg P.radius h)
  subst s
  refine ⟨rfl,?_⟩
  rcases rel_fibers w P.positive ((P.fibers _ _).mp h) with he | ⟨a,b,ha,hb,hab⟩
  · by_cases hr : r = 0
    · exact Or.inl hr
    · exact Or.inr (Or.inl (polar_unique he (lt_of_le_of_ne r.2.1
        (fun h => hr (Subtype.ext h.symm)))).2)
  · have hr : r = 1 := Subtype.ext (by
      simpa only [polar_norm] using congrArg (fun x : Disk => ‖(x : ℂ)‖) ha)
    subst r
    have hz : z = a := (polar_unique ha (by exact zero_lt_one)).2
    have hz' : z' = b := (polar_unique hb (by exact zero_lt_one)).2
    exact Or.inr (Or.inr ⟨rfl,hz ▸ hz' ▸ hab⟩)

private def Polygon.radial {R : Set ℝ} (hR : IsOpen R) (f : C(I × I, I))
    (hf : ∀ r : I, (r : ℝ) ∈ R → ∀ t : I, (f (r,t) : ℝ) ∈ R)
    (h0 : (0 : ℝ) ∈ R → ∀ t : I, f (0,t) = 0)
    (h1 : (1 : ℝ) ∈ R → ∀ t : I, f (1,t) = 1) : C(↥(P.region R) × I, ↥(P.region R)) :=
  descendInterval (q := P.polarQ R) (P.polarQuot hR)
    ⟨fun x => P.at R (f (x.1.val.1,x.2)) x.1.val.2
        (hf _ (by simpa only [mem_preimage, Function.comp_apply, show polar x.1.val =
          polarPoint x.1.val.1 x.1.val.2 from rfl, P.radius_polar] using x.1.2) _),
      by
        apply Continuous.subtype_mk
        exact P.q.continuous.comp (polar.continuous.comp
          ((f.continuous.comp ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
            continuous_snd)).prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))))⟩
    (by
      rintro ⟨⟨r,z⟩,hr⟩ ⟨⟨s,z'⟩,hs⟩ h t
      obtain ⟨rfl,he⟩ := P.polar_eq_cases (congrArg Subtype.val h)
      have hr' : ↑r ∈ R := by
        simpa only [mem_preimage, Function.comp_apply, show polar (r,z) = polarPoint r z from rfl,
          P.radius_polar] using hr
      apply Subtype.ext
      change P.q (polarPoint (f (r,t)) z) = P.q (polarPoint (f (r,t)) z')
      rcases he with rfl | rfl | ⟨rfl,he⟩
      · rw [h0 hr']
        congr 1
        apply Subtype.ext
        change (0 : ℝ) • (z : ℂ) = (0 : ℝ) • (z' : ℂ)
        simp
      · rfl
      · rw [h1 hr']
        exact attach_fiber w P.positive P.q P.fibers P.vertices he)

private theorem Polygon.radial_at {R : Set ℝ} (hR : IsOpen R) (f : C(I × I, I)) (hf h0 h1)
    (r : I) (z : Circle) (hr : (r : ℝ) ∈ R) (t : I) :
    P.radial hR f hf h0 h1 (P.at R r z hr,t) = P.at R (f (r,t)) z (hf r hr t) := by
  unfold Polygon.radial
  let x : {x : I × Circle // (P.q ∘ polar) x ∈ P.region R} := ⟨(r,z),(P.at R r z hr).2⟩
  change descendInterval (P.polarQuot hR) _ _ (P.polarQ R x,t) = _
  rw [descendInterval_apply]
  rfl

private abbrev outerR : Set ℝ := Ioi 0
private abbrev innerR : Set ℝ := Iio 1
private abbrev overlapR : Set ℝ := Ioo 0 1

private abbrev Polygon.U := P.region outerR
private abbrev Polygon.V := P.region innerR
private abbrev Polygon.W := P.region overlapR

private theorem Polygon.cover : P.U ∪ P.V = univ := by
  apply eq_univ_of_univ_subset
  intro x _
  exact (lt_or_ge 0 (P.radius x)).imp_right (fun h => h.trans_lt zero_lt_one)

private theorem attach_one {k : ℕ} (w : List (Fin k × Bool)) (hn : 0 < w.length) (i₀ : Fin k) :
    attach w hn 1 = vertex i₀ := by
  let i : Fin w.length := ⟨0, hn⟩
  have h : edgeCircle w.length (i,0) = 1 := by
    simp [edgeCircle,i,circle]
  rw [← h,attach_arc]
  exact wedgePoint_vertex _ ((orient_endpoint _ _).mpr (Or.inl rfl))

private def Polygon.toWedge : C(P.U, Wedge k) :=
  descend (q := P.polarQ outerR) (P.polarQuot isOpen_Ioi)
    ((attach w P.positive).comp ⟨fun x => x.val.2,continuous_snd.comp continuous_subtype_val⟩)
    (by
      rintro ⟨⟨r,z⟩,hr⟩ ⟨⟨s,z'⟩,hs⟩ he
      have hr' : 0 < (r : ℝ) := by
        change 0 < P.radius (P.q (polarPoint r z)) at hr
        rwa [P.radius_polar] at hr
      obtain ⟨_,he⟩ := P.polar_eq_cases (congrArg Subtype.val he)
      rcases he with rfl | rfl | ⟨_,he⟩
      · exact (lt_irrefl (0 : ℝ) hr').elim
      · rfl
      · exact he)

@[simp] private theorem Polygon.toWedge_at (r : I) (z : Circle) (hr : 0 < (r : ℝ)) :
    P.toWedge (P.at outerR r z hr) = attach w P.positive z := by
  unfold Polygon.toWedge
  let x : {x : I × Circle // (P.q ∘ polar) x ∈ P.U} := ⟨(r,z),(P.at outerR r z hr).2⟩
  change descend (P.polarQuot isOpen_Ioi) _ _ (P.polarQ outerR x) = _
  rw [descend_apply]
  rfl

private def Polygon.fromWedge : C(Wedge k, P.U) :=
  descend (attach_quotient w P.positive P.occurs)
    ⟨fun z => P.at outerR 1 z (show (0 : ℝ) < 1 from zero_lt_one),
      (P.q.continuous.comp (polar.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
    (fun _ _ h => Subtype.ext (attach_fiber w P.positive P.q P.fibers P.vertices h))

@[simp] private theorem Polygon.fromWedge_at (z : Circle) :
    P.fromWedge (attach w P.positive z) = P.at outerR 1 z (show (0 : ℝ) < 1 from zero_lt_one) := by
  unfold Polygon.fromWedge
  rw [descend_apply]
  rfl

private def radiusLerp (v : I) : C(I × I, I) :=
  ⟨fun x => Icc.convexComb x.1 v x.2, by
    exact Icc.continuous_convexComb_prod.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩

@[simp] private theorem radiusLerp_zero (v r : I) : radiusLerp v (r,0) = r := Icc.convexComb_zero _ _
@[simp] private theorem radiusLerp_one (v r : I) : radiusLerp v (r,1) = v := Icc.convexComb_one _ _
@[simp] private theorem radiusLerp_diag (v t : I) : radiusLerp v (v,t) = v := comb_self _ _

private def Polygon.wedgeEquiv : P.U ≃ₕ Wedge k where
  toFun := P.toWedge
  invFun := P.fromWedge
  left_inv := by
    let H := P.radial (R := outerR) isOpen_Ioi (radiusLerp 1) (fun r hr t => by
      change 0 < (Icc.convexComb r 1 t : ℝ)
      exact hr.trans_le (Icc.le_convexComb (show r ≤ (1 : I) from r.2.2) t))
      (fun h => (lt_irrefl (0 : ℝ) h).elim) (fun _ => radiusLerp_diag 1)
    refine ⟨ContinuousMap.Homotopy.symm
      ⟨H.comp ⟨Prod.swap,continuous_swap⟩, ?_, ?_⟩⟩
    · intro x
      obtain ⟨r,z,hr,hx⟩ := P.repr_region isOpen_Ioi x
      have ex : x = P.at outerR r z hr := Subtype.ext hx
      rw [ex]
      change H (P.at outerR r z hr,0) = _
      simp [H,Polygon.radial_at]
    · intro x
      obtain ⟨r,z,hr,hx⟩ := P.repr_region isOpen_Ioi x
      have ex : x = P.at outerR r z hr := Subtype.ext hx
      rw [ex]
      change H (P.at outerR r z hr,1) = P.fromWedge (P.toWedge (P.at outerR r z hr))
      simp [H,Polygon.radial_at, P.toWedge_at r z hr]
  right_inv := by
    have h : P.toWedge.comp P.fromWedge = ContinuousMap.id _ := by
      ext b
      obtain ⟨z,rfl⟩ := (attach_quotient w P.positive P.occurs).surjective b
      change P.toWedge (P.fromWedge (attach w P.positive z)) = _
      rw [P.fromWedge_at,P.toWedge_at]
      rfl
    rw [h]

private theorem Polygon.inner_contractible : ContractibleSpace P.V := by
  let H := P.radial (R := innerR) isOpen_Iio (radiusLerp 0) (fun r hr t => by
    change (Icc.convexComb r 0 t : ℝ) < 1
    rw [← Icc.convexComb_symm 0 r]
    have h : (Icc.convexComb 0 r (σ t) : ℝ) ≤ (r : ℝ) :=
      Icc.convexComb_le (show (0 : I) ≤ r from r.2.1) (σ t)
    exact h.trans_lt hr)
    (fun _ => radiusLerp_diag 0) (fun h => (lt_irrefl (1 : ℝ) h).elim)
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨P.at innerR 0 1 (show (0 : ℝ) < 1 from zero_lt_one),⟨⟨H.comp ⟨Prod.swap,continuous_swap⟩,?_,?_⟩⟩⟩
  · intro x
    obtain ⟨r,z,hr,hx⟩ := P.repr_region isOpen_Iio x
    rw [show x = P.at innerR r z hr from Subtype.ext hx]
    change H (P.at innerR r z hr,0) = _
    simp [H,Polygon.radial_at]
  · intro x
    obtain ⟨r,z,hr,hx⟩ := P.repr_region isOpen_Iio x
    rw [show x = P.at innerR r z hr from Subtype.ext hx]
    change H (P.at innerR r z hr,1) = P.at innerR 0 1 (show (0 : ℝ) < 1 from zero_lt_one)
    rw [show H (P.at innerR r z hr,1) = P.at innerR 0 z (show (0 : ℝ) < 1 from zero_lt_one) by
      simp [H,Polygon.radial_at]]
    apply Subtype.ext
    change P.q (polarPoint 0 z) = P.q (polarPoint 0 1)
    apply congrArg P.q
    apply Subtype.ext
    change (0 : ℝ) • (z : ℂ) = (0 : ℝ) • (1 : Circle).val
    simp

private def Polygon.angle : C(P.W, Circle) :=
  descend (q := P.polarQ overlapR) (P.polarQuot isOpen_Ioo)
    ⟨fun x => x.val.2,continuous_snd.comp continuous_subtype_val⟩ (by
      rintro ⟨⟨r,z⟩,hr⟩ ⟨⟨s,z'⟩,hs⟩ he
      change (P.radius (P.q (polarPoint r z))) ∈ overlapR at hr
      rw [P.radius_polar] at hr
      obtain ⟨_,he⟩ := P.polar_eq_cases (congrArg Subtype.val he)
      rcases he with rfl | rfl | ⟨rfl,_⟩
      · exact (lt_irrefl (0 : ℝ) hr.1).elim
      · rfl
      · exact (lt_irrefl (1 : ℝ) hr.2).elim)

@[simp] private theorem Polygon.angle_at (r : I) (z : Circle) (hr : (r : ℝ) ∈ overlapR) :
    P.angle (P.at overlapR r z hr) = z := by
  unfold Polygon.angle
  let x : {x : I × Circle // (P.q ∘ polar) x ∈ P.W} := ⟨(r,z),(P.at overlapR r z hr).2⟩
  change descend (P.polarQuot isOpen_Ioo) _ _ (P.polarQ overlapR x) = _
  rw [descend_apply]
  rfl

private theorem half_overlap : (half : ℝ) ∈ overlapR := (endpoint_iff half).mp half_interior

private def Polygon.halfCircle : C(Circle, P.W) :=
  ⟨fun z => P.at overlapR half z half_overlap,
    (P.q.continuous.comp (polar.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩

private def Polygon.annulusEquiv : P.W ≃ₕ Circle where
  toFun := P.angle
  invFun := P.halfCircle
  left_inv := by
    let H := P.radial (R := overlapR) isOpen_Ioo (radiusLerp half) (fun r hr t => by
      have h := convexComb_between (a := r) (b := half) t
      change (Icc.convexComb r half t : ℝ) ∈ overlapR
      change (0 : ℝ) < (Icc.convexComb r half t : ℝ) ∧ (Icc.convexComb r half t : ℝ) < 1
      have h₀ : (0 : I) < min r half := lt_min (show (0 : I) < r from hr.1) half_overlap.1
      have h₁ : max r half < (1 : I) := max_lt (show r < (1 : I) from hr.2) half_overlap.2
      exact ⟨h₀.trans_le h.1,h.2.trans_lt h₁⟩)
      (fun h => (lt_irrefl (0 : ℝ) h.1).elim) (fun h => (lt_irrefl (1 : ℝ) h.2).elim)
    refine ⟨ContinuousMap.Homotopy.symm
      ⟨H.comp ⟨Prod.swap,continuous_swap⟩, ?_, ?_⟩⟩
    · intro x
      obtain ⟨r,z,hr,hx⟩ := P.repr_region isOpen_Ioo x
      rw [show x = P.at overlapR r z hr from Subtype.ext hx]
      change H (P.at overlapR r z hr,0) = _
      simp [H,Polygon.radial_at]
    · intro x
      obtain ⟨r,z,hr,hx⟩ := P.repr_region isOpen_Ioo x
      rw [show x = P.at overlapR r z hr from Subtype.ext hx]
      change H (P.at overlapR r z hr,1) = P.at overlapR half (P.angle (P.at overlapR r z hr)) half_overlap
      simp [H,Polygon.radial_at]
  right_inv := by
    have h : P.angle.comp P.halfCircle = ContinuousMap.id _ := by
      apply ContinuousMap.ext
      intro z
      change P.angle (P.at overlapR half z half_overlap) = z
      exact P.angle_at half z half_overlap
    rw [h]

end Geometry
private def circleLoop : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * Real.pi * (t : ℝ))
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)
  source' := by simp
  target' := by simp

private def timeAt (n i : ℕ) (hi : i ≤ n) : I :=
  ⟨(i : ℝ) / n,by positivity,by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (div_le_one (by positivity)).mpr (by exact_mod_cast hi)⟩

private theorem timeAt_zero (n : ℕ) : timeAt n 0 (Nat.zero_le n) = 0 := by
  apply Subtype.ext
  norm_num [timeAt]

private theorem timeAt_end {n : ℕ} (hn : 0 < n) : timeAt n n le_rfl = 1 := by
  apply Subtype.ext
  exact div_self (by positivity)

private def boundaryWalk {k : ℕ} (w : List (Fin k × Bool)) (hn : 0 < w.length) :
    Path (attach w hn 1) (attach w hn 1) := circleLoop.map (attach w hn).continuous

private theorem walk_arc {k : ℕ} (w : List (Fin k × Bool)) (hn : 0 < w.length)
    (i : Fin w.length) (t : I) :
    (boundaryWalk w hn).subpath (timeAt w.length i.val i.isLt.le)
      (timeAt w.length (i.val+1) i.isLt) t =
    wedgePoint (w.get i).1 (orient (w.get i).2 t) := by
  have he : circleLoop (Icc.convexComb (timeAt w.length i.val i.isLt.le)
        (timeAt w.length (i.val+1) i.isLt) t) = edgeCircle w.length (i,t) := by
    change Circle.exp (2 * Real.pi * (Icc.convexComb _ _ t : ℝ)) =
      circle w.length ((i.val : ℝ) + (t : ℝ))
    unfold circle
    congr 2
    rw [Icc.coe_convexComb]
    change (1 - (t : ℝ)) * ((i.val : ℝ) / w.length) +
      (t : ℝ) * ((↑(i.val + 1) : ℝ) / w.length) = _
    push_cast
    ring
  change attach w hn (circleLoop (Icc.convexComb _ _ t)) = _
  rw [he,attach_arc]

private theorem walk_vertex {k : ℕ} (w : List (Fin k × Bool)) (hn : 0 < w.length)
    (i₀ : Fin k) (m : ℕ) (hm : m ≤ w.length) :
    vertex i₀ = boundaryWalk w hn (timeAt w.length m hm) := by
  rcases hm.lt_or_eq with h | rfl
  · have he := walk_arc w hn ⟨m,h⟩ 0
    rw [Path.subpath_apply, Icc.convexComb_zero] at he
    rw [he]
    exact (wedgePoint_vertex _ ((orient_endpoint _ _).mpr (Or.inl rfl))).symm
  · rw [timeAt_end hn,(boundaryWalk w hn).target,attach_one]

/-- Subdivision at the polygon vertices reads the successive prefixes of the word. -/
private theorem word_read {k : ℕ} (w : List (Fin k × Bool)) (hn : 0 < w.length) (i₀ : Fin k) :
    readWedge i₀ (forwardMap (attach w hn) (attach_one w hn i₀)
      (MulOpposite.op (mk circleLoop))) = FreeGroup.mk w := by
  let p := boundaryWalk w hn
  let v (i : ℕ) (hi : i ≤ w.length) := walk_vertex w hn i₀ i hi
  let walkPrefix (m : ℕ) (hm : m ≤ w.length) : ForwardGroup (Wedge k) (vertex i₀) :=
    MulOpposite.op ((mk (p.subpath (timeAt w.length 0 (Nat.zero_le _)) (timeAt w.length m hm))).cast
      (v 0 (Nat.zero_le _)) (v m hm))
  have hprefix (m : ℕ) (hm : m ≤ w.length) :
      readWedge i₀ (walkPrefix m hm) = FreeGroup.mk (w.take m) := by
    induction m with
    | zero =>
      have he : walkPrefix 0 hm = 1 := by
        change MulOpposite.op (mk ((p.subpath (timeAt w.length 0 hm) (timeAt w.length 0 hm)).cast
          (v 0 hm) (v 0 hm))) = _
        rw [Path.subpath_self]
        congr 2
        ext t
        exact (v 0 hm).symm
      rw [he,map_one,List.take_zero]
      exact FreeGroup.one_eq_mk
    | succ m ih =>
      let i : Fin w.length := ⟨m,hm⟩
      have hm' : m ≤ w.length := (Nat.le_succ m).trans hm
      let S : Path (vertex i₀) (vertex i₀) :=
        (p.subpath (timeAt w.length m hm') (timeAt w.length (m+1) hm)).cast
          (v m hm') (v (m+1) hm)
      let s : ForwardGroup (Wedge k) (vertex i₀) := MulOpposite.op (mk S)
      have hs : walkPrefix (m+1) hm = walkPrefix m hm' * s := by
        apply MulOpposite.unop_injective
        simp only [MulOpposite.unop_mul, FundamentalGroup.mul_def]
        unfold walkPrefix s S
        simp only [MulOpposite.unop_op]
        rw [mk_cast,class_cast_trans,segment_eq]
      have hletter : readWedge i₀ s = FreeGroup.mk [w.get i] := by
        rcases he : w.get i with ⟨g,b⟩
        cases b
        · have e : S = (wedgeLoop i₀ g).symm := by
            ext t
            change (p.subpath (timeAt w.length m hm') (timeAt w.length (m+1) hm)) t =
              wedgePoint g (σ t)
            simpa only [he,orient,if_false,Bool.false_eq_true] using walk_arc w hn i t
          have e' : s = (MulOpposite.op (mk (wedgeLoop i₀ g)) : ForwardGroup (Wedge k) (vertex i₀))⁻¹ := by
            change MulOpposite.op (mk S) = _
            rw [e]
            rfl
          rw [e',map_inv,readWedge_loop]
          rfl
        · have e : S = wedgeLoop i₀ g := by
            ext t
            change (p.subpath (timeAt w.length m hm') (timeAt w.length (m+1) hm)) t =
              wedgePoint g t
            simpa only [he,orient,if_true] using walk_arc w hn i t
          unfold s
          rw [e,readWedge_loop]
          rfl
      rw [hs,map_mul,ih hm',hletter,FreeGroup.mul_mk]
      congr 1
      exact List.take_concat_get' w m hm
  rw [forwardMap_apply]
  have hlast : walkPrefix w.length le_rfl = MulOpposite.op
      (mk (p.cast (attach_one w hn i₀).symm (attach_one w hn i₀).symm)) := by
    change MulOpposite.op (mk
      ((p.subpath (timeAt w.length 0 _) (timeAt w.length w.length _)).cast _ _)) = _
    congr 2
    ext t
    change p (Icc.convexComb (timeAt w.length 0 _) (timeAt w.length w.length _) t) = p t
    rw [timeAt_zero,timeAt_end hn]
    simp
  change readWedge i₀ (MulOpposite.op (mk (p.cast _ _))) = _
  rw [← hlast,hprefix,List.take_length]

private theorem circle_cyclic (u : ForwardGroup Circle (1 : Circle)) :
    ∃ z : ℤ, u = (MulOpposite.op (mk circleLoop) : ForwardGroup Circle 1) ^ z := by
  let C := Circle.isAddQuotientCoveringMap_exp
  let e : Circle.exp ⁻¹' ({1} : Set Circle) := ⟨0,Circle.exp_zero⟩
  let g : AddSubgroup.zmultiples (2 * Real.pi) :=
    ⟨2 * Real.pi, AddSubgroup.mem_zmultiples_iff.mpr ⟨1,one_zsmul _⟩⟩
  let F : ForwardGroup Circle (1 : Circle) ≃* Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)) :=
    (C.fundamentalGroupEquiv e).op.trans (MulEquiv.opOp _).symm
  have hloop : F (MulOpposite.op (mk circleLoop)) = Multiplicative.ofAdd g := by
    apply MulOpposite.op_injective
    change C.fundamentalGroupToMulOpposite e (mk circleLoop) = MulOpposite.op (Multiplicative.ofAdd g)
    rw [C.fundamentalGroupToMulOpposite_apply_eq_Iff]
    let p : Path (0 : ℝ) (2 * Real.pi) :=
      ⟨⟨fun t => 2 * Real.pi * (t : ℝ), continuous_const.mul continuous_subtype_val⟩,
        by simp, by simp⟩
    let e' : Circle.exp ⁻¹' ({1} : Set Circle) := ⟨2 * Real.pi,Circle.exp_two_pi⟩
    have hm : (mk p).map ⟨Circle.exp,C.continuous⟩ = (mk circleLoop).cast e.2 e'.2 := by
      exact congrArg mk (Path.ext (by rfl))
    have hh := C.isCoveringMap.monodromy_eq_of_map_eq (γ := mk circleLoop) (ex := e) (ey := e') (mk p) hm
    exact (add_zero (2 * Real.pi)).trans (congrArg Subtype.val hh).symm
  let a := Multiplicative.toAdd (F u)
  obtain ⟨z,hz⟩ := AddSubgroup.mem_zmultiples_iff.mp a.2
  refine ⟨z,F.injective ?_⟩
  rw [map_zpow,hloop]
  change a = z • g
  exact Subtype.ext hz.symm

private theorem forwardMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X,Y)) (g : C(Y,Z)) {x : X} {y : Y} {z : Z}
    (hf : f x = y) (hg : g y = z) :
    (forwardMap g hg).comp (forwardMap f hf) =
      forwardMap (g.comp f) ((congrArg g hf).trans hg) := by
  subst y
  subst z
  ext u
  obtain ⟨p,hp⟩ := Quotient.exists_rep u.unop
  change mk p = u.unop at hp
  rw [← MulOpposite.op_unop u,← hp,MonoidHom.comp_apply,forwardMap_apply,forwardMap_apply,forwardMap_apply]
  congr 2

private theorem forwardMap_pointwise {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X,Y)} {x : X} {y : Y} (hf : f x = y) (hg : g x = y) (h : ∀ a, f a = g a) :
    forwardMap f hf = forwardMap g hg := by
  have he : f = g := ContinuousMap.ext h
  subst g
  rfl

private theorem forwardMap_bijective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) {b : X} {c : Y} (h : e.toFun b = c) :
    Function.Bijective (forwardMap e.toFun h) := by
  subst c
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  have hf : Function.Bijective (E.functor.map (X := FundamentalGroupoid.mk b)
      (Y := FundamentalGroupoid.mk b)) := ⟨E.functor.map_injective,E.functor.map_surjective⟩
  have hmap : forwardMap e.toFun rfl = (FundamentalGroup.map e.toFun b).op := by
    ext x
    change MulOpposite.op (FundamentalGroup.mapOfEq e.toFun rfl x.unop) = _
    rw [FundamentalGroup.mapOfEq_apply,cast_rfl_rfl]
    rfl
  rw [hmap]
  exact ⟨fun a b eq => MulOpposite.unop_injective (hf.1 (MulOpposite.op_injective eq)), fun y => by
    obtain ⟨x,hx⟩ := hf.2 y.unop
    exact ⟨MulOpposite.op x,congrArg MulOpposite.op hx⟩⟩

private theorem pathConnected_via {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace Y] (e : X ≃ₕ Y) : PathConnectedSpace X := by
  let H := e.left_inv.some
  let p := PathConnectedSpace.somePath (X := Y)
  refine ⟨⟨e.invFun (Classical.choice inferInstance)⟩, fun x y => ⟨?_⟩⟩
  exact (H.evalAt x).symm.trans (((p (e.toFun x) (e.toFun y)).map e.invFun.continuous).trans (H.evalAt y))

private def rootedPath {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (b x : X) : Path b x := by
  classical
  exact if h : x = b then (Path.refl b).cast rfl h else PathConnectedSpace.somePath b x

@[simp] private theorem rootedPath_base {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (b : X) :
    rootedPath b b = Path.refl b := by simp [rootedPath]

section Cover

variable {X : Type*} [TopologicalSpace X] {U V : Set X} [PathConnectedSpace U]
  [SimplyConnectedSpace V] [PathConnectedSpace (U ∩ V : Set X)] (b : (U ∩ V : Set X))

private abbrev leftBase := includeLeft U V b
private abbrev rightBase := includeRight U V b

private def leftTail (x : U) : Path (leftBase b) x := by
  classical
  exact if hx : x.val ∈ V then
    (rootedPath b (⟨x.val,x.2,hx⟩ : (U ∩ V : Set X))).map (includeLeft U V).continuous
  else rootedPath (leftBase b) x

omit [SimplyConnectedSpace V] in
private theorem leftTail_base : leftTail b (leftBase b) = Path.refl (leftBase b) := by
  have he : leftTail b (leftBase b) = (rootedPath b b).map (includeLeft U V).continuous :=
    dif_pos b.2.2
  rw [he]
  rw [rootedPath_base]
  rfl

private def ambientTail (hc : U ∪ V = univ) (x : X) : Path b.val x := by
  classical
  exact if hx : x ∈ U then (leftTail b (⟨x,hx⟩ : U)).map (incl U).continuous
  else (rootedPath (rightBase b) (⟨x,(show x ∈ U ∪ V by rw [hc]; trivial).resolve_left hx⟩ : V)).map
    (incl V).continuous

private theorem ambientTail_left (hc : U ∪ V = univ) {x : X} (hx : x ∈ U) :
    ambientTail b hc x = (leftTail b (⟨x,hx⟩ : U)).map (incl U).continuous := dif_pos hx

private theorem ambientTail_right_mem (hc : U ∪ V = univ) {x : X} (hx : x ∈ V) (t : I) :
    ambientTail b hc x t ∈ V := by
  classical
  by_cases h : x ∈ U
  · rw [ambientTail_left b hc h]
    change (leftTail b (⟨x,h⟩ : U) t).val ∈ V
    have he : leftTail b (⟨x,h⟩ : U) = (rootedPath b ⟨x,h,hx⟩).map
      (includeLeft U V).continuous := dif_pos hx
    rw [he]
    exact (rootedPath b ⟨x,h,hx⟩ t).2.2
  · have he : ambientTail b hc x = (rootedPath (rightBase b) ⟨x,hx⟩).map
      (incl V).continuous := dif_neg h
    rw [he]
    exact (rootedPath (rightBase b) ⟨x,hx⟩ t).2

private theorem inclusion_surjective (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = univ) :
    Function.Surjective (forwardMap (incl U) (show (incl U) (leftBase b) = b.val from rfl)) := by
  apply MonoidHom.range_eq_top.mp
  apply subgroup_of_local (twoSets U V) (twoSets_open hU hV) ((twoSets_union U V).trans hc)
    (fun x _ => mk (ambientTail b hc x))
  · rw [ambientTail_left b hc b.2.1]
    change mk ((leftTail b (leftBase b)).map (incl U).continuous) = _
    rw [leftTail_base]
    rfl
  intro a c p i hp
  let L : Path b.val b.val := (ambientTail b hc a).trans (p.trans (ambientTail b hc c).symm)
  rw [basedTransport_of_joined _ _ _ ⟨ambientTail b hc a⟩ ⟨ambientTail b hc c⟩]
  change MulOpposite.op (mk L) ∈ _
  cases i with
  | false =>
    have ha : a ∈ U := p.source ▸ hp 0
    have hc' : c ∈ U := p.target ▸ hp 1
    let l : Path (leftBase b) (leftBase b) :=
      (leftTail b ⟨a,ha⟩).trans ((restrictPath p U hp).trans (leftTail b ⟨c,hc'⟩).symm)
    refine ⟨MulOpposite.op (mk l),?_⟩
    rw [forwardMap_apply]
    congr 2
    unfold l L
    rw [ambientTail_left b hc ha,ambientTail_left b hc hc',Path.map_trans,Path.map_trans,
      ← Path.map_symm,restrictPath_map]
    rfl
  | true =>
    have ha : a ∈ V := p.source ▸ hp 0
    have hc' : c ∈ V := p.target ▸ hp 1
    have hh := homotopic_in V (p := L) (q := Path.refl b.val) (by
      intro t
      simp only [L,Path.trans_apply,Path.symm_apply]
      split
      · exact ambientTail_right_mem b hc ha _
      · split
        · exact hp _
        · exact ambientTail_right_mem b hc hc' _) (fun _ => b.2.2)
    rw [Path.Homotopic.Quotient.eq.mpr hh]
    change (1 : ForwardGroup X b.val) ∈ (forwardMap (incl U)
      (show (incl U) (leftBase b) = b.val from rfl)).range
    exact Subgroup.one_mem _

omit [SimplyConnectedSpace V] in
private theorem extend_from_overlap {G : Type*} [Monoid G] (hU : IsOpen U) (hV : IsOpen V)
    (hc : U ∪ V = univ) (φ : ForwardGroup U (leftBase b) →* G)
    (hφ : ∀ q : ForwardGroup (U ∩ V : Set X) b, φ (forwardMap (includeLeft U V) rfl q) = 1) :
    ∃ F : ForwardGroup X b.val →* G,
      F.comp (forwardMap (incl U) (show (incl U) (leftBase b) = b.val from rfl)) = φ := by
  apply extend_hom hU hV hc (fun x _ => mk (leftTail b x)) (by rw [leftTail_base, mk_refl]) φ
  intro p hp
  change φ (basedTransport (leftBase b) (fun x _ => mk (leftTail b x)) (mk p.toPath)) = 1
  rw [basedTransport_of_joined _ _ _ ⟨leftTail b (p 0)⟩ ⟨leftTail b (p 1)⟩]
  let pW : C(I, (U ∩ V : Set X)) :=
    ⟨fun t => ⟨(p t).val,(p t).2,hp t⟩,(continuous_subtype_val.comp p.continuous).subtype_mk _⟩
  let l := (rootedPath b (pW 0)).trans (pW.toPath.trans (rootedPath b (pW 1)).symm)
  have he : (l.map (includeLeft U V).continuous) =
      (leftTail b (p 0)).trans (p.toPath.trans (leftTail b (p 1)).symm) := by
    unfold l
    rw [Path.map_trans,Path.map_trans,← Path.map_symm]
    have h₀ : leftTail b (p 0) = (rootedPath b (pW 0)).map (includeLeft U V).continuous :=
      dif_pos (hp 0)
    have h₁ : leftTail b (p 1) = (rootedPath b (pW 1)).map (includeLeft U V).continuous :=
      dif_pos (hp 1)
    rw [h₀,h₁]
    rfl
  have hf := hφ (MulOpposite.op (mk l))
  rw [forwardMap_apply] at hf
  change φ (MulOpposite.op (mk (l.map (includeLeft U V).continuous))) = 1 at hf
  rwa [he,mk_trans,mk_trans,mk_symm] at hf

omit [PathConnectedSpace U] [PathConnectedSpace (U ∩ V : Set X)] in
private theorem overlap_killed (u : ForwardGroup (U ∩ V : Set X) b) :
    forwardMap (incl U) (show (incl U) (leftBase b) = b.val from rfl)
      (forwardMap (includeLeft U V) rfl u) = 1 := by
  let A := forwardMap (includeLeft U V) (show includeLeft U V b = leftBase b from rfl)
  let B := forwardMap (includeRight U V) (show includeRight U V b = rightBase b from rfl)
  let L := forwardMap (incl U) (show (incl U) (leftBase b) = b.val from rfl)
  let R := forwardMap (incl V) (show (incl V) (rightBase b) = b.val from rfl)
  have h : L.comp A = R.comp B := by
    unfold L A R B
    rw [forwardMap_comp,forwardMap_comp]
    exact forwardMap_pointwise _ _ (fun _ => rfl)
  change L (A u) = 1
  rw [← MonoidHom.comp_apply,h,MonoidHom.comp_apply]
  have e : B u = 1 := MulOpposite.unop_injective
    (Subsingleton.elim (α := Path.Homotopic.Quotient (rightBase b) (rightBase b)) _ _)
  rw [e,map_one]

end Cover

/-- The simply connected member of the cover kills the overlap generator.
Path transport extends the quotient map across that member. -/
private theorem present_of_cover {X α : Type*} [TopologicalSpace X] {U V : Set X}
    [PathConnectedSpace U] [SimplyConnectedSpace V] [PathConnectedSpace (U ∩ V : Set X)]
    (b : (U ∩ V : Set X)) (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = univ)
    (A : ForwardGroup U (leftBase b) ≃* FreeGroup α)
    (gen : ForwardGroup (U ∩ V : Set X) b) (hgen : ∀ u, ∃ z : ℤ, u = gen ^ z)
    (r : FreeGroup α) (hr : A (forwardMap (includeLeft U V) rfl gen) = r) :
    Nonempty (ForwardGroup X b.val ≃* PresentedGroup ({r} : Set (FreeGroup α))) := by
  let L := forwardMap (incl U) (show (incl U) (leftBase b) = b.val from rfl)
  let W := forwardMap (includeLeft U V) (show includeLeft U V b = leftBase b from rfl)
  let R : Set (FreeGroup α) := {r}
  let toX := L.comp A.symm.toMonoidHom
  have hn : Subgroup.normalClosure R ≤ toX.ker := by
    apply Subgroup.normalClosure_le_normal
    intro x hx
    have e : x = r := hx
    subst x
    apply MonoidHom.mem_ker.mpr
    change L (A.symm r) = 1
    rw [← hr,MulEquiv.symm_apply_apply]
    exact overlap_killed b gen
  let f : PresentedGroup R →* ForwardGroup X b.val := QuotientGroup.lift _ toX hn
  have hf (x : FreeGroup α) : f (PresentedGroup.mk R x) = toX x :=
    QuotientGroup.lift_mk' _ _ x
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨y,hy⟩ := inclusion_surjective b hU hV hc x
    refine ⟨PresentedGroup.mk R (A y),?_⟩
    rw [hf]
    change L (A.symm (A y)) = x
    rwa [MulEquiv.symm_apply_apply]
  let φ := (PresentedGroup.mk R).comp A.toMonoidHom
  have hw (u : ForwardGroup (U ∩ V : Set X) b) : φ (W u) = 1 := by
    obtain ⟨z,rfl⟩ := hgen u
    rw [map_zpow,map_zpow]
    have he : φ (W gen) = 1 := by
      change PresentedGroup.mk R (A (W gen)) = 1
      rw [hr]
      exact PresentedGroup.mk_eq_one_iff.mpr (Subgroup.subset_normalClosure (show r ∈ R from rfl))
    rw [he,one_zpow]
  obtain ⟨F,hF⟩ := extend_from_overlap b hU hV hc φ hw
  have hinv : Function.LeftInverse F f := by
    intro x
    obtain ⟨y,rfl⟩ := PresentedGroup.mk_surjective R x
    rw [hf]
    change (F.comp L) (A.symm y) = PresentedGroup.mk R y
    rw [hF]
    change PresentedGroup.mk R (A (A.symm y)) = _
    rw [MulEquiv.apply_symm_apply]
  exact ⟨(MulEquiv.ofBijective f ⟨hinv.injective,hsurj⟩).symm⟩

private theorem readWedge_inv {k : ℕ} (i₀ : Fin k) (p : ForwardGroup (Wedge k) (vertex i₀)) :
    (wedgeEquiv i₀).symm p = readWedge i₀ p := by
  obtain ⟨u,rfl⟩ := loopsHom_surjective i₀ p
  have he : (readWedge i₀).comp (loopsHom i₀) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    simpa only [MonoidHom.comp_apply, loopsHom, FreeGroup.lift_apply_of, MonoidHom.id_apply] using
      readWedge_loop i₀ i
  exact ((wedgeEquiv i₀).symm_apply_apply u).trans (DFunLike.congr_fun he u).symm

section Conclusion

variable {Y : Type*} [TopologicalSpace Y] {k : ℕ} {w : List (Fin k × Bool)} (P : Polygon (Y := Y) w)

private theorem polygon_result (x₀ : Disk) (hx₀ : (x₀ : ℂ) = 1) :
    Nonempty (FundamentalGroup Y (P.q x₀) ≃* PresentedGroup ({FreeGroup.mk w} : Set (FreeGroup (Fin k)))) := by
  let B : C(Circle, (P.U ∩ P.V : Set Y)) := P.halfCircle
  let b : (P.U ∩ P.V : Set Y) := B 1
  let : ContractibleSpace P.V := P.inner_contractible
  let : PathConnectedSpace (Wedge k) :=
    ⟨⟨vertex P.index⟩,fun x y => ⟨(wedgeTail P.index x).symm.trans (wedgeTail P.index y)⟩⟩
  let : PathConnectedSpace P.U := pathConnected_via P.wedgeEquiv
  let : PathConnectedSpace (P.U ∩ P.V : Set Y) := pathConnected_via P.annulusEquiv
  let J := forwardMap B (show B 1 = b from rfl)
  have hJ : Function.Surjective J :=
    (forwardMap_bijective P.annulusEquiv.symm (show P.halfCircle 1 = b from rfl)).2
  let gen := J (MulOpposite.op (mk circleLoop))
  have hgen : ∀ u : ForwardGroup (P.U ∩ P.V : Set Y) b, ∃ z : ℤ, u = gen ^ z := by
    intro u
    obtain ⟨v,rfl⟩ := hJ u
    obtain ⟨z,hz⟩ := circle_cyclic v
    exact ⟨z,(congrArg J hz).trans (map_zpow J _ _)⟩
  have hto : P.toWedge (leftBase b) = vertex P.index :=
    (P.toWedge_at half 1 half_overlap.1).trans (attach_one w P.positive P.index)
  let E := MulEquiv.ofBijective (forwardMap P.toWedge hto)
    (forwardMap_bijective P.wedgeEquiv hto)
  let A := E.trans (wedgeEquiv P.index).symm
  have hread : A (forwardMap (includeLeft P.U P.V) rfl gen) = FreeGroup.mk w := by
    change (wedgeEquiv P.index).symm
      (((forwardMap P.toWedge hto).comp
        ((forwardMap (includeLeft P.U P.V) (show includeLeft P.U P.V b = leftBase b from rfl)).comp J))
        (MulOpposite.op (mk circleLoop))) = _
    unfold J
    rw [forwardMap_comp,forwardMap_comp,readWedge_inv]
    have he : ∀ z, (P.toWedge.comp ((includeLeft P.U P.V).comp B)) z =
        attach w P.positive z := fun z => P.toWedge_at half z half_overlap.1
    rw [forwardMap_pointwise _ (attach_one w P.positive P.index) he]
    exact word_read w P.positive P.index
  obtain ⟨e⟩ := present_of_cover b (P.region_open isOpen_Ioi) (P.region_open isOpen_Iio)
    P.cover A gen hgen (FreeGroup.mk w) hread
  let p : Path (P.q x₀) b.val :=
    ⟨⟨fun t => P.q (polarPoint (Icc.convexComb 1 half t) 1),by
      exact P.q.continuous.comp (polar.continuous.comp ((Icc.continuous_convexComb 1 half).prodMk
        continuous_const))⟩,
      by change P.q (polarPoint (Icc.convexComb 1 half 0) 1) = P.q x₀
         rw [Icc.convexComb_zero]
         exact congrArg P.q (Subtype.ext ((boundary_val 1).trans hx₀.symm)),
      by change P.q (polarPoint (Icc.convexComb 1 half 1) 1) = b.val
         rw [Icc.convexComb_one]
         rfl⟩
  exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPath p).trans
    ((MulEquiv.inv' (FundamentalGroup Y b.val)).trans e)⟩

end Conclusion
end
end PolygonPresentation

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R1_H2_R1.H2 := by
  intro Y _ k w hk hw q hq hquot hrel hvertex x₀ hx₀
  let i : Fin k := ⟨0,hk⟩
  have hn : 0 < w.length := by
    obtain ⟨e,he,_⟩ := hw i
    obtain ⟨j,_⟩ := List.mem_iff_get.mp he
    exact Nat.zero_lt_of_lt j.isLt
  exact PolygonPresentation.polygon_result ⟨i,hn,hw,⟨q,hq⟩,hquot,hrel,hvertex⟩ x₀ hx₀

