import OMAStatements.S_mo_511793
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
The translation lattice acts on the integer line with infinite cyclic stabilizers.
It includes isometrically in the Cayley graph of its order-three affine extension for
the generating sets used below, and every vertex is within one edge of the lattice.
Two affine rotations generate the extension. Their cubes and the cube of their product
are trivial. The median of three vertices gives the fixed-point argument for actions
of the extension on arbitrary trees.
-/

namespace OMA.Mo511793Proof

open SimpleGraph

section Tree
variable {V : Type} {T : SimpleGraph V}

private theorem walk_eq (hT : T.IsTree) {x y : V} {p q : T.Walk x y}
    (hp : p.IsPath) (hq : q.IsPath) : p = q :=
  congrArg Subtype.val ((hT.isAcyclic.subsingleton_path x y).elim ⟨p, hp⟩ ⟨q, hq⟩)

private theorem path_length (hT : T.IsTree) {x y : V} {p : T.Walk x y}
    (hp : p.IsPath) : p.length = T.dist x y := by
  obtain ⟨q, hq, hlen⟩ := hT.connected.exists_path_of_dist x y
  rw [walk_eq hT hp hq, hlen]

private theorem median_paths (hT : T.IsTree) {x y z : V} (p : T.Walk x y)
    (hp : p.IsPath) (q : T.Walk x z) (hq : q.IsPath) :
    ∃ m, m ∈ p.support ∧ m ∈ q.support ∧
      ∃ r : T.Walk y z, r.IsPath ∧ m ∈ r.support := by
  classical
  induction p with
  | nil =>
    exact ⟨_, by simp, q.start_mem_support, q, hq, q.start_mem_support⟩
  | @cons x a y ha p ih =>
    cases q with
    | nil =>
      exact ⟨_, (Walk.cons ha p).start_mem_support, by simp,
        (Walk.cons ha p).reverse, hp.reverse, (Walk.cons ha p).reverse.end_mem_support⟩
    | @cons _ b _ hb q =>
      obtain ⟨hp', hxp⟩ := (Walk.cons_isPath_iff ha p).mp hp
      obtain ⟨hq', hxq⟩ := (Walk.cons_isPath_iff hb q).mp hq
      by_cases hab : a = b
      · subst b
        obtain ⟨m, hm, hm', r, hr, hr'⟩ := ih hp' q hq'
        exact ⟨m, List.mem_cons_of_mem _ hm, List.mem_cons_of_mem _ hm', r, hr, hr'⟩
      · have hd : p.support.Disjoint q.support := by
          intro w hwp hwq
          have he := walk_eq hT ((hp'.takeUntil hwp).cons
            (fun hh => hxp (p.support_takeUntil_subset_support hwp hh)) (h := ha))
            ((hq'.takeUntil hwq).cons
              (fun hh => hxq (q.support_takeUntil_subset_support hwq hh)) (h := hb))
          apply hab
          simpa using congrArg (fun r : T.Walk x w => r.getVert 1) he
        let r := (Walk.cons ha p).reverse.append (Walk.cons hb q)
        refine ⟨x, (Walk.cons ha p).start_mem_support, (Walk.cons hb q).start_mem_support,
          r, ?_, (Walk.mem_support_append_iff _ _).2 (Or.inl (Walk.end_mem_support _))⟩
        rw [Walk.isPath_def]
        change (((Walk.cons ha p).reverse.append (Walk.cons hb q)).support).Nodup
        rw [Walk.support_append, Walk.support_reverse]
        change ((x :: p.support).reverse ++ q.support).Nodup
        apply List.nodup_append'.2
        refine ⟨?_, hq'.support_nodup, ?_⟩
        · simpa only [List.nodup_reverse, Walk.support_cons] using hp.support_nodup
        · intro w hw hw'
          rw [List.mem_reverse, List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact hxq hw'
          · exact hd hw hw'

private def Between (T : SimpleGraph V) (x m y : V) : Prop :=
  T.dist x m + T.dist m y = T.dist x y

private theorem between_mem (hT : T.IsTree) {x y m : V} {p : T.Walk x y} (hp : p.IsPath) :
    Between T x m y ↔ m ∈ p.support := by
  constructor
  · intro h
    obtain ⟨l, _, hlen⟩ := hT.connected.exists_path_of_dist x m
    obtain ⟨r, _, hrlen⟩ := hT.connected.exists_path_of_dist m y
    have hlen' : (l.append r).length = T.dist x y := by
      rw [Walk.length_append, hlen, hrlen]
      exact h
    rw [← walk_eq hT ((l.append r).isPath_of_length_eq_dist hlen') hp]
    exact (Walk.mem_support_append_iff _ _).2 (Or.inl l.end_mem_support)
  · intro hm
    obtain ⟨l, r, hl, hr, he⟩ := hp.mem_support_iff_exists_append.mp hm
    unfold Between
    rw [← path_length hT hl, ← path_length hT hr, ← path_length hT hp, he, Walk.length_append]

private theorem between_symm {x m y : V} : Between T x m y ↔ Between T y m x := by
  unfold Between
  rw [SimpleGraph.dist_comm (G := T) (u := y) (v := m), SimpleGraph.dist_comm (G := T) (u := m) (v := x), SimpleGraph.dist_comm (G := T) (u := y) (v := x), Nat.add_comm]

private theorem between_eq (hT : T.IsTree) {x y m n : V}
    (hm : Between T x m y) (hn : Between T x n y) (he : T.dist x m = T.dist x n) : m = n := by
  classical
  obtain ⟨p, hp, _⟩ := hT.connected.exists_path_of_dist x y
  have hm' := (between_mem hT hp).1 hm
  have hn' := (between_mem hT hp).1 hn
  have hd : (p.takeUntil m hm').length = (p.takeUntil n hn').length := by
    rw [path_length hT (hp.takeUntil hm'), path_length hT (hp.takeUntil hn'), he]
  rw [← p.getVert_length_takeUntil hm', ← p.getVert_length_takeUntil hn', hd]

private def IsMedian (T : SimpleGraph V) (x y z m : V) : Prop :=
  Between T x m y ∧ Between T y m z ∧ Between T z m x

private theorem median_exists (hT : T.IsTree) (x y z : V) : ∃ m, IsMedian T x y z m := by
  obtain ⟨p, hp, _⟩ := hT.connected.exists_path_of_dist x y
  obtain ⟨q, hq, _⟩ := hT.connected.exists_path_of_dist x z
  obtain ⟨m, hmp, hmq, r, hr, hmr⟩ := median_paths hT p hp q hq
  exact ⟨m, (between_mem hT hp).2 hmp, (between_mem hT hr).2 hmr,
    between_symm.1 ((between_mem hT hq).2 hmq)⟩

private theorem median_eq (hT : T.IsTree) {x y z z' m n : V}
    (hm : IsMedian T x y z m) (hn : IsMedian T x y z' n)
    (hx : T.dist x z = T.dist x z') (hy : T.dist y z = T.dist y z') : m = n := by
  obtain ⟨hm₁, hm₂, hm₃⟩ := hm
  obtain ⟨hn₁, hn₂, hn₃⟩ := hn
  apply between_eq hT hm₁ hn₁
  have hm₃' := between_symm.1 hm₃
  have hn₃' := between_symm.1 hn₃
  unfold Between at hm₁ hm₂ hm₃' hn₁ hn₂ hn₃'
  rw [SimpleGraph.dist_comm (G := T) (u := m) (v := y)] at hm₁
  rw [SimpleGraph.dist_comm (G := T) (u := n) (v := y)] at hn₁
  omega

private theorem graphIso_dist (hT : T.IsTree) (f : T ≃g T) (x y : V) :
    T.dist (f x) (f y) = T.dist x y := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x y
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist (f x) (f y)
  apply le_antisymm
  · simpa [Walk.length_map, hp] using T.dist_le (p.map f.toHom)
  · simpa [Walk.length_map, hq] using T.dist_le (q.map f.symm.toHom)

private theorem median_map (hT : T.IsTree) (f : T ≃g T) {x y z m : V}
    (hm : IsMedian T x y z m) : IsMedian T (f x) (f y) (f z) (f m) := by
  simpa only [IsMedian, Between, graphIso_dist hT f] using hm

private theorem eval_mul (a b : T ≃g T) (v : V) : (a * b) v = a (b v) := rfl

private theorem cube_fixes (hT : T.IsTree) (a : T ≃g T) (ha : a ^ 3 = 1) :
    ∃ v, a v = v := by
  obtain ⟨v⟩ := hT.connected.nonempty
  obtain ⟨m, hm⟩ := median_exists hT v (a v) (a (a v))
  have hv : a (a (a v)) = v := by
    have h := congrArg (fun f : T ≃g T => f v) ha
    change (a ^ 3) v = v at h
    simpa only [pow_succ', pow_zero, mul_one, eval_mul] using h
  have hm' := median_map hT a hm
  rw [hv] at hm'
  exact ⟨m, median_eq hT ⟨hm'.2.2, hm'.1, hm'.2.1⟩ hm rfl rfl⟩

private theorem pair_fixes (hT : T.IsTree) (a b : T ≃g T)
    (ha : a ^ 3 = 1) (hb : b ^ 3 = 1) (hab : (a * b) ^ 3 = 1) :
    ∃ v, a v = v ∧ b v = v := by
  obtain ⟨x, hx⟩ := cube_fixes hT a ha
  obtain ⟨y, hy⟩ := cube_fixes hT b hb
  obtain ⟨z, hz⟩ := cube_fixes hT (a * b) hab
  change a (b z) = z at hz
  obtain ⟨m, hm⟩ := median_exists hT x y z
  obtain ⟨n, hn⟩ := median_exists hT x y (b z)
  have hdx : T.dist x z = T.dist x (b z) := by
    have h := graphIso_dist hT a x (b z)
    rwa [hx, hz] at h
  have hdy : T.dist y z = T.dist y (b z) := by
    have h := graphIso_dist hT b y z
    rw [hy] at h
    exact h.symm
  have hmn : m = n := median_eq hT hm hn hdx hdy
  subst n
  refine ⟨m, ?_, ?_⟩
  · have hline : Between T x (a m) z := by
      have h := (median_map hT a hn).2.2
      rw [hx, hz] at h
      exact between_symm.1 h
    have hd : T.dist x (a m) = T.dist x m := by
      simpa only [hx] using graphIso_dist hT a x m
    exact between_eq hT hline (between_symm.1 hm.2.2) hd
  · have hline : Between T y (b m) (b z) := by
      have h := (median_map hT b hm).2.1
      rwa [hy] at h
    have hd : T.dist y (b m) = T.dist y m := by
      simpa only [hy] using graphIso_dist hT b y m
    exact between_eq hT hline hn.2.1 hd

end Tree


open Monoid

private theorem fp_semidirect {N Q : Type} [Group N] [Group Q]
    [Group.IsFinitelyPresented N] [Group.IsFinitelyPresented Q]
    (φ : Q →* MulAut N) {S : Set N} {U : Set Q}
    (hS : S.Finite) (hU : U.Finite)
    (hSc : Subgroup.closure S = ⊤) (hUc : Subgroup.closure U = ⊤) :
    Group.IsFinitelyPresented (N ⋊[φ] Q) := by
  let P := Coprod N Q
  let i : N →* P := Coprod.inl
  let j : Q →* P := Coprod.inr
  let R := (fun p : N × Q => j p.2 * i p.1 * (j p.2)⁻¹ * (i (φ p.2 p.1))⁻¹) '' (S ×ˢ U)
  let K := Subgroup.normalClosure R
  let π : P →* P ⧸ K := QuotientGroup.mk' K
  let F : P →* N ⋊[φ] Q := Coprod.lift SemidirectProduct.inl SemidirectProduct.inr
  have hKF : K ≤ F.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨⟨n,q⟩, _, rfl⟩
    change F (j q * i n * (j q)⁻¹ * (i (φ q n))⁻¹) = 1
    simp only [map_mul, map_inv]
    change (SemidirectProduct.inr q * SemidirectProduct.inl n *
      (SemidirectProduct.inr q)⁻¹ : N ⋊[φ] Q) * (SemidirectProduct.inl (φ q n))⁻¹ = 1
    rw [← (SemidirectProduct.inr : Q →* N ⋊[φ] Q).map_inv q,
      ← SemidirectProduct.inl_aut, mul_inv_cancel]
  let F' : P ⧸ K →* N ⋊[φ] Q := QuotientGroup.lift K F hKF
  let f := π.comp i
  let g := π.comp j
  have hgen (q : Q) (hq : q ∈ U) :
      f.comp (φ q).toMonoidHom = (MulAut.conj (g q)).toMonoidHom.comp f := by
    apply MonoidHom.eq_of_eqOn_dense hSc
    intro n hn
    change π (i (φ q n)) = π (j q) * π (i n) * (π (j q))⁻¹
    have hm : j q * i n * (j q)⁻¹ * (i (φ q n))⁻¹ ∈ K :=
      Subgroup.subset_normalClosure ⟨(n,q), ⟨hn,hq⟩, rfl⟩
    have hz := (QuotientGroup.eq_one_iff _).2 hm
    change π (j q * i n * (j q)⁻¹ * (i (φ q n))⁻¹) = 1 at hz
    simp only [map_mul, map_inv] at hz
    exact (mul_inv_eq_one.mp hz).symm
  have hc (q : Q) :
      f.comp (φ q).toMonoidHom = (MulAut.conj (g q)).toMonoidHom.comp f := by
    have hq : q ∈ Subgroup.closure U := hUc.symm ▸ Subgroup.mem_top q
    induction hq using Subgroup.closure_induction with
    | mem q hq => exact hgen q hq
    | one =>
      ext n
      simp
    | mul a b _ _ ha hb =>
      have ha' (n : N) : f (φ a n) = g a * f n * (g a)⁻¹ := DFunLike.congr_fun ha n
      have hb' (n : N) : f (φ b n) = g b * f n * (g b)⁻¹ := DFunLike.congr_fun hb n
      ext n
      change f (φ (a * b) n) = g (a * b) * f n * (g (a * b))⁻¹
      rw [map_mul, MulAut.mul_apply, ha', hb', map_mul, mul_inv_rev]
      simp only [mul_assoc]
    | inv a _ ha =>
      have ha' (n : N) : f (φ a n) = g a * f n * (g a)⁻¹ := DFunLike.congr_fun ha n
      ext n
      change f (φ a⁻¹ n) = g a⁻¹ * f n * (g a⁻¹)⁻¹
      have he := ha' (φ a⁻¹ n)
      have he' : φ a (φ a⁻¹ n) = n := by
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        rfl
      rw [he'] at he
      have he'' := congrArg (fun t => (g a)⁻¹ * t * g a) he
      simp only [g.map_inv]
      calc
        _ = (g a)⁻¹ * f n * g a := by simpa [mul_assoc] using he''.symm
        _ = _ := by rw [inv_inv]
  let B := SemidirectProduct.lift f g hc
  have hBπ : B.comp F = π := by
    apply Coprod.hom_ext <;> ext x <;>
      simp [B, F, f, g, i, j]
  have hB : Function.LeftInverse B F' := by
    intro x
    obtain ⟨p, rfl⟩ := (QuotientGroup.mk'_surjective K) x
    exact DFunLike.congr_fun hBπ p
  have hF : Function.Surjective F' := by
    intro x
    refine ⟨π (i x.left * j x.right), ?_⟩
    change F (i x.left * j x.right) = x
    rw [F.map_mul]
    exact SemidirectProduct.inl_left_mul_inr_right x
  let _ : Group.IsFinitelyPresented (P ⧸ K) :=
    Group.IsFinitelyPresented.quotient K ⟨R, (hS.prod hU).image _, rfl⟩
  exact Group.IsFinitelyPresented.equiv (MulEquiv.ofBijective F' ⟨hB.injective, hF⟩)

private abbrev Z := Multiplicative ℤ
private abbrev Lattice := Multiplicative (ℤ × ℤ)
private abbrev C3 := Multiplicative (ZMod 3)
private def e₁ : Lattice := Multiplicative.ofAdd (1, 0)
private def e₂ : Lattice := Multiplicative.ofAdd (0, 1)
private def r₃ : C3 := Multiplicative.ofAdd 1

private theorem lattice_word (x : Lattice) : e₁ ^ x.toAdd.1 * e₂ ^ x.toAdd.2 = x := by
  apply Multiplicative.toAdd.injective
  change x.toAdd.1 • ((1, 0) : ℤ × ℤ) + x.toAdd.2 • ((0, 1) : ℤ × ℤ) = x.toAdd
  ext <;> simp

private theorem lattice_closure :
    Subgroup.closure ({e₁, e₂} : Set Lattice) = ⊤ := by
  apply top_unique
  intro x _
  rw [← lattice_word x]
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
    (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)

private theorem z_closure :
    Subgroup.closure ({Multiplicative.ofAdd (1 : ℤ)} : Set Z) = ⊤ := by
  apply top_unique
  intro x _
  have he : (Multiplicative.ofAdd (1 : ℤ)) ^ x.toAdd = x := by
    apply Multiplicative.toAdd.injective
    change x.toAdd • (1 : ℤ) = x.toAdd
    simp
  rw [← he]
  exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _

private theorem lattice_fp : Group.IsFinitelyPresented Lattice := by
  let e : (Z × Z) ≃* Lattice :=
    { toFun := fun p => Multiplicative.ofAdd (p.1.toAdd, p.2.toAdd)
      invFun := fun p => (Multiplicative.ofAdd p.toAdd.1, Multiplicative.ofAdd p.toAdd.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let _ : Group.IsFinitelyPresented (Z ⋊[(1 : Z →* MulAut Z)] Z) :=
    fp_semidirect 1 (Set.finite_singleton _) (Set.finite_singleton _) z_closure z_closure
  exact Group.IsFinitelyPresented.equiv (SemidirectProduct.mulEquivProd.trans e)

private def rotate : MulAut Lattice where
  toFun x := Multiplicative.ofAdd (-x.toAdd.2, x.toAdd.1 - x.toAdd.2)
  invFun x := Multiplicative.ofAdd (x.toAdd.2 - x.toAdd.1, -x.toAdd.1)
  left_inv x := by
    apply Multiplicative.toAdd.injective
    change ((x.toAdd.1 - x.toAdd.2) - -x.toAdd.2, - -x.toAdd.2) = x.toAdd
    ext <;> simp
  right_inv x := by
    apply Multiplicative.toAdd.injective
    change (- -x.toAdd.1, (x.toAdd.2 - x.toAdd.1) - -x.toAdd.1) = x.toAdd
    ext <;> simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    change (-(x.toAdd.2 + y.toAdd.2), x.toAdd.1 + y.toAdd.1 - (x.toAdd.2 + y.toAdd.2)) =
      (-x.toAdd.2, x.toAdd.1 - x.toAdd.2) + (-y.toAdd.2, y.toAdd.1 - y.toAdd.2)
    ext <;> simp <;> ring

private theorem rotate_cube : rotate ^ 3 = 1 := by
  apply MulEquiv.ext
  intro x
  have h : rotate (rotate (rotate x)) = x := by
    apply Multiplicative.toAdd.injective
    change (-(-x.toAdd.2 - (x.toAdd.1 - x.toAdd.2)),
      -(x.toAdd.1 - x.toAdd.2) - (-x.toAdd.2 - (x.toAdd.1 - x.toAdd.2))) = x.toAdd
    apply Prod.ext
    · change -(-x.toAdd.2 - (x.toAdd.1 - x.toAdd.2)) = x.toAdd.1
      ring
    · change -(x.toAdd.1 - x.toAdd.2) -
        (-x.toAdd.2 - (x.toAdd.1 - x.toAdd.2)) = x.toAdd.2
      ring
  change (rotate ^ 3) x = x
  simpa only [pow_succ', pow_zero, mul_one, MulAut.mul_apply] using h

private def rotAction : C3 →* MulAut Lattice :=
  (ZMod.lift 3 ⟨zmultiplesHom (Additive (MulAut Lattice)) (Additive.ofMul rotate),
    by exact congrArg Additive.ofMul (show rotate ^ (3 : ℤ) = 1 by
         exact (zpow_natCast rotate 3).trans rotate_cube)⟩).toMultiplicative

private theorem rotAction_r₃ : rotAction r₃ = rotate := by
  unfold rotAction r₃
  change Additive.toMul (ZMod.lift 3 _ (1 : ZMod 3)) = rotate
  rw [← Int.cast_one (R := ZMod 3), ZMod.lift_coe]
  simp

private abbrev Triangle := Lattice ⋊[rotAction] C3

private theorem triangle_fp : Group.IsFinitelyPresented Triangle := by
  let _ := lattice_fp
  exact fp_semidirect rotAction (by exact (Set.finite_singleton e₂).insert e₁)
    (Set.toFinite _) lattice_closure (Subgroup.closure_univ)

private def a : Triangle := SemidirectProduct.inr r₃
private def b : Triangle := SemidirectProduct.inl e₁ * a

private theorem r₃_cube : r₃ ^ 3 = 1 := by decide

private theorem affine_cube (x : Lattice) :
    ((⟨x, r₃⟩ : Triangle) ^ 3) = 1 := by
  apply SemidirectProduct.ext
  · simp only [pow_succ, pow_zero, one_mul, SemidirectProduct.mul_left,
      SemidirectProduct.mul_right, SemidirectProduct.one_left]
    change (x * rotAction r₃ x) * rotAction (r₃ * r₃) x = 1
    rw [map_mul, rotAction_r₃, MulAut.mul_apply]
    apply Multiplicative.toAdd.injective
    change (x.toAdd + (-x.toAdd.2, x.toAdd.1 - x.toAdd.2)) +
      (-(x.toAdd.1 - x.toAdd.2), -x.toAdd.2 - (x.toAdd.1 - x.toAdd.2)) = (0, 0)
    ext <;> simp <;> ring
  · simpa only [pow_succ, pow_zero, one_mul, SemidirectProduct.mul_right,
      SemidirectProduct.one_right] using r₃_cube

private theorem a_cube : a ^ 3 = 1 := affine_cube 1

private theorem b_cube : b ^ 3 = 1 := by
  simpa [b, a, ← SemidirectProduct.mk_eq_inl_mul_inr] using affine_cube e₁

private theorem ab_cube : (a * b) ^ 3 = 1 := by
  let t : Triangle := (a * b)⁻¹
  have ht : t.right = r₃ := by decide
  have h : t ^ 3 = 1 := by
    obtain ⟨x, q⟩ := t
    change q = r₃ at ht
    subst q
    exact affine_cube x
  exact inv_eq_one.mp ((inv_pow (a * b) 3).symm ▸ h)

private theorem a_b_closure : Subgroup.closure ({a, b} : Set Triangle) = ⊤ := by
  let K := Subgroup.closure ({a, b} : Set Triangle)
  have ha : a ∈ K := Subgroup.subset_closure (by simp)
  have hb : b ∈ K := Subgroup.subset_closure (by simp)
  have hx : (SemidirectProduct.inl e₁ : Triangle) ∈ K := by
    simpa [b, mul_assoc] using K.mul_mem hb (K.inv_mem ha)
  have hy : (SemidirectProduct.inl e₂ : Triangle) ∈ K := by
    have hrot : rotAction r₃ e₁ = e₂ := by rw [rotAction_r₃]; rfl
    rw [← hrot, SemidirectProduct.inl_aut]
    exact K.mul_mem (K.mul_mem ha hx) (K.inv_mem ha)
  apply top_unique
  intro x _
  change x ∈ K
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  apply K.mul_mem
  · have hl := lattice_word x.left
    have hword : (SemidirectProduct.inl (e₁ ^ x.left.toAdd.1 * e₂ ^ x.left.toAdd.2) : Triangle) ∈ K := by
      rw [map_mul, map_zpow, map_zpow]
      exact K.mul_mem (K.zpow_mem hx _) (K.zpow_mem hy _)
    rwa [hl] at hword
  · have hq : ∃ n : ℕ, x.right = r₃ ^ n := by
      have h : ∀ q : ZMod 3, ∃ n : Fin 3, q = n.val • (1 : ZMod 3) := by decide
      obtain ⟨n, hn⟩ := h x.right.toAdd
      exact ⟨n, Multiplicative.toAdd.injective hn⟩
    obtain ⟨n, hn⟩ := hq
    rw [hn, map_pow]
    exact K.pow_mem ha n


open OMA.S_mo_511793 SimpleGraph
open scoped Pointwise

private def line : SimpleGraph ℤ where
  Adj x y := y = x + 1 ∨ x = y + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro x h; omega⟩

private theorem line_tree : line.IsTree := by
  classical
  have up (x : ℤ) (n : ℕ) : line.Reachable x (x + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply ih.trans
      apply Adj.reachable
      left
      omega
  constructor
  · refine ⟨fun x y => ?_⟩
    by_cases h : x ≤ y
    · have he : x + ((y - x).toNat : ℤ) = y := by omega
      exact he ▸ up x (y - x).toNat
    · have he : y + ((x - y).toNat : ℤ) = x := by omega
      exact (he ▸ up y (x - y).toNat).symm
  · intro v p hp
    let s := p.support.toFinset
    have hs : s.Nonempty := ⟨v, by simp [s]⟩
    let m := s.max' hs
    have hm : m ∈ p.support := by simpa [s] using s.max'_mem hs
    let q := p.rotate m hm
    have hq : q.IsCycle := hp.rotate hm
    have hmax (x : ℤ) (hx : x ∈ q.support) : x ≤ m := by
      apply Finset.le_max'
      simpa [s, q] using hx
    have hsnd := hmax q.snd (q.getVert_mem_support 1)
    have hpen := hmax q.penultimate (q.getVert_mem_support (q.length - 1))
    have ht₁ := q.adj_snd hq.not_nil
    have ht₂ := q.adj_penultimate hq.not_nil
    change q.snd = m + 1 ∨ m = q.snd + 1 at ht₁
    change m = q.penultimate + 1 ∨ q.penultimate = m + 1 at ht₂
    exact hq.snd_ne_penultimate (by omega)

private def translation (k : ℤ) : line ≃g line where
  toEquiv :=
    { toFun := fun x => k + x
      invFun := fun x => x - k
      left_inv := by intro x; change k + x - k = x; omega
      right_inv := by intro x; change k + (x - k) = x; omega }
  map_rel_iff' := by
    intro x y
    change (k + y = k + x + 1 ∨ k + x = k + y + 1) ↔
      (y = x + 1 ∨ x = y + 1)
    omega

private def latticeLine : Lattice →* (line ≃g line) where
  toFun g := translation g.toAdd.1
  map_one' := by ext x; change 0 + x = x; omega
  map_mul' g h := by
    ext x
    change (g.toAdd.1 + h.toAdd.1) + x = g.toAdd.1 + (h.toAdd.1 + x)
    omega

private theorem edge_fixes_iff (g : Lattice) (x y : ℤ) :
    g ∈ edgeStabilizer latticeLine x y ↔ g.toAdd.1 = 0 := by
  change (g.toAdd.1 + x = x ∧ g.toAdd.1 + y = y) ↔ g.toAdd.1 = 0
  omega

private def edgeEquiv (x y : ℤ) : Z ≃* edgeStabilizer latticeLine x y where
  toFun n := ⟨Multiplicative.ofAdd (0, n.toAdd), (edge_fixes_iff _ x y).2 rfl⟩
  invFun g := Multiplicative.ofAdd g.val.toAdd.2
  left_inv _ := rfl
  right_inv g := by
    apply Subtype.ext
    apply Multiplicative.toAdd.injective
    exact Prod.ext ((edge_fixes_iff _ x y).1 g.property).symm rfl
  map_mul' a b := by
    apply Subtype.ext
    apply Multiplicative.toAdd.injective
    change (0, a.toAdd + b.toAdd) = ((0, a.toAdd) : ℤ × ℤ) + (0, b.toAdd)
    simp

private theorem amenable_of_int_equiv {D : Type} [Group D] (e : Z ≃* D) : Amenable D := by
  classical
  intro K ε hε
  let E : ℤ ≃ D := Multiplicative.ofAdd.trans e.toEquiv
  let k (g : D) : ℤ := (e.symm g).toAdd
  let B : ℕ := K.sup (fun g => (k g).natAbs)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 : ℝ) ((4 * (B : ℝ)) / ε))
  have hpos : (0 : ℤ) < (n : ℤ) := by
    have h₁ : (1 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
    exact_mod_cast (show (0 : ℝ) < n by linarith)
  let F := (Finset.Ico (0 : ℤ) (n : ℤ)).map E.toEmbedding
  let U := Finset.Ico (-(B : ℤ)) (B : ℤ) ∪
    Finset.Ico ((n : ℤ) - B) ((n : ℤ) + B)
  have memMap (s : Finset ℤ) (t : D) : t ∈ s.map E.toEmbedding ↔ k t ∈ s := Finset.mem_map_equiv
  have memF (t : D) : t ∈ F ↔ 0 ≤ k t ∧ k t < (n : ℤ) := by
    change t ∈ (Finset.Ico (0 : ℤ) (n : ℤ)).map E.toEmbedding ↔ _
    rw [memMap, Finset.mem_Ico]
  have hcard : F.card = n := by simp [F, Int.card_Ico]
  refine ⟨F, Finset.card_pos.mp (by rw [hcard]; omega), ?_⟩
  intro g hg
  have hkg : (k g).natAbs ≤ B := Finset.le_sup (f := fun t => (k t).natAbs) hg
  have hminus (t : D) : k (g⁻¹ * t) = k t - k g := by
    simp [k, sub_eq_add_neg, add_comm]
  have memTrans (t : D) : t ∈ g • F ↔ 0 ≤ k t - k g ∧ k t - k g < (n : ℤ) := by
    rw [← Finset.inv_smul_mem_iff, show g⁻¹ • t = g⁻¹ * t from rfl, memF, hminus]
  have hs : ((g • F) \ F) ∪ (F \ (g • F)) ⊆ U.map E.toEmbedding := by
    intro t ht
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff, memF, memTrans] at ht
    rw [memMap]
    change k t ∈ Finset.Ico (-(B : ℤ)) (B : ℤ) ∪
      Finset.Ico ((n : ℤ) - B) ((n : ℤ) + B)
    rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
    omega
  have hu : U.card ≤ 4 * B := by
    have h := Finset.card_union_le (Finset.Ico (-(B : ℤ)) (B : ℤ))
      (Finset.Ico ((n : ℤ) - B) ((n : ℤ) + B))
    simp only [Int.card_Ico] at h
    exact h.trans (by omega)
  have hd : (((g • F) \ F) ∪ (F \ (g • F))).card ≤ 4 * B := by
    simpa using (Finset.card_le_card hs).trans (by simpa using hu)
  have he : (4 * (B : ℝ)) < (n : ℝ) * ε :=
    (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  rw [hcard]
  have hd' : (((((g • F) \ F) ∪ (F \ (g • F))).card) : ℝ) ≤ 4 * (B : ℝ) := by
    exact_mod_cast hd
  exact hd'.trans (by linarith [he])

private theorem lattice_splits : SplitsOverAmenable Lattice := by
  refine ⟨ℤ, line, latticeLine, line_tree, ?_, ?_, ?_⟩
  · intro g v w hvw hv hw
    change w = v + 1 ∨ v = w + 1 at hvw
    change g.toAdd.1 + v = w at hv
    change g.toAdd.1 + w = v at hw
    omega
  · rintro ⟨v, hv⟩
    have h := hv e₁
    change 1 + v = v at h
    omega
  · intro v w _
    exact amenable_of_int_equiv (edgeEquiv v w)

private theorem triangle_no_split : ¬ SplitsOverAmenable Triangle := by
  rintro ⟨V, T, ρ, hT, _, hnf, _⟩
  apply hnf
  obtain ⟨v, ha, hb⟩ := pair_fixes hT (ρ a) (ρ b)
    (by rw [← map_pow, a_cube, map_one])
    (by rw [← map_pow, b_cube, map_one])
    (by rw [← map_mul, ← map_pow, ab_cube, map_one])
  refine ⟨v, ?_⟩
  intro g
  have hg : g ∈ Subgroup.closure ({a, b} : Set Triangle) :=
    a_b_closure.symm ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul, eval_mul, hy, hx]
  | inv x _ hx =>
    apply (ρ x).injective
    rw [← eval_mul, ← map_mul, mul_inv_cancel, map_one, hx]
    rfl

private theorem cayley_connected {G : Type} [Group G] {S : Set G}
    (hgen : Subgroup.closure S = ⊤) : (SimpleGraph.mulCayley S).Connected := by
  let X := SimpleGraph.mulCayley S
  let L (a : G) : X →g X :=
    ⟨fun x => a * x, fun h => SimpleGraph.mulCayley_adj_mul_iff_right.2 h⟩
  have hr : ∀ x, X.Reachable 1 x := by
    intro x
    have hx : x ∈ Subgroup.closure S := hgen.symm ▸ Subgroup.mem_top x
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      by_cases he : x = 1
      · simp [he]
      · apply Adj.reachable
        exact (SimpleGraph.mulCayley_adj' S 1 x).2
          ⟨Ne.symm he, x, hx, Or.inl (one_mul x)⟩
    | one => rfl
    | mul a b _ _ ha hb =>
      exact ha.trans (by simpa [L] using hb.map (L a))
    | inv a _ ha =>
      simpa [L] using ha.symm.map (L a⁻¹)
  exact ⟨fun x y => (hr x).symm.trans (hr y)⟩

private theorem dist_le_of_adj_or_eq {V W : Type} {X : SimpleGraph V} {Y : SimpleGraph W}
    (hY : Y.Connected) (f : V → W)
    (hf : ∀ x y, X.Adj x y → Y.Adj (f x) (f y) ∨ f x = f y)
    {x y : V} (hxy : X.Reachable x y) :
    Y.dist (f x) (f y) ≤ X.dist x y := by
  obtain ⟨p, hp⟩ := hxy.exists_walk_length_eq_dist
  rw [← hp]
  clear hp hxy
  induction p with
  | nil => simp
  | @cons x z y h p ih =>
    have hd : Y.dist (f x) (f z) ≤ 1 := by
      rcases hf x z h with ha | he
      · exact le_of_eq (SimpleGraph.dist_eq_one_iff_adj.2 ha)
      · simp [he]
    have ht := hY.dist_triangle (u := f x) (v := f z) (w := f y)
    change Y.dist (f x) (f y) ≤ p.length + 1
    omega

private theorem lattice_triangle_qi : QuasiIsometric Lattice Triangle := by
  classical
  let S : Finset Lattice := (Finset.univ.product ({e₁, e₂} : Finset Lattice)).image
    (fun p : C3 × Lattice => rotAction p.1 p.2)
  have S_mem {x : Lattice} : x ∈ S ↔ ∃ q : C3, ∃ e ∈ ({e₁, e₂} : Finset Lattice),
      rotAction q e = x := by
    simp [S, Finset.mem_image, Prod.exists]
  let i : Lattice →* Triangle := SemidirectProduct.inl
  let j : C3 →* Triangle := SemidirectProduct.inr
  let U := S.image i ∪ Finset.univ.image j
  let X := SimpleGraph.mulCayley (S : Set Lattice)
  let Y := SimpleGraph.mulCayley (U : Set Triangle)
  have hX : X.Connected := by
    apply cayley_connected
    apply top_unique
    rw [← lattice_closure]
    apply Subgroup.closure_mono
    intro x hx
    exact S_mem.2 ⟨1, x, by simpa using hx, by simp⟩
  have hstable (q : C3) {s : Lattice} (hs : s ∈ S) : rotAction q s ∈ S := by
    obtain ⟨r, e, he, rfl⟩ := S_mem.1 hs
    exact S_mem.2 ⟨q * r, e, he, by rw [map_mul, MulAut.mul_apply]⟩
  let ι : X →g Y := by
    refine ⟨i, ?_⟩
    intro x y h
    rcases (SimpleGraph.mulCayley_adj' _ _ _).1 h with ⟨hne, s, hs, hxy⟩
    apply (SimpleGraph.mulCayley_adj' _ _ _).2
    refine ⟨fun he => hne (SemidirectProduct.inl_injective he), i s, ?_, ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem i hs)
    · rcases hxy with hxy | hxy
      · exact Or.inl (by rw [← map_mul, hxy])
      · exact Or.inr (by rw [← map_mul, ← hxy])
  have near (x : Triangle) : Y.Adj (i x.left) x ∨ i x.left = x := by
    by_cases h : i x.left = x
    · exact Or.inr h
    · exact Or.inl ((SimpleGraph.mulCayley_adj' _ _ _).2
        ⟨h, j x.right, Finset.mem_union_right _ (Finset.mem_image_of_mem j (Finset.mem_univ _)),
          Or.inl (SemidirectProduct.inl_left_mul_inr_right x)⟩)
  have reach (x : Triangle) : Y.Reachable (i x.left) x :=
    (near x).elim Adj.reachable (fun h => by rw [h])
  have hY : Y.Connected :=
    ⟨fun x y => (reach x).symm.trans (((hX x.left y.left).map ι).trans (reach y))⟩
  have step (x y : Triangle) (h : Y.Adj x y) :
      X.Adj x.left y.left ∨ x.left = y.left := by
    have forward (u v : Triangle) (t : Triangle) (ht : t ∈ U) (he : u * t = v) :
        X.Adj u.left v.left ∨ u.left = v.left := by
      rcases Finset.mem_union.1 ht with ht | ht
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
        by_cases hsame : u.left = v.left
        · exact Or.inr hsame
        · apply Or.inl
          apply (SimpleGraph.mulCayley_adj' _ _ _).2
          exact ⟨hsame, rotAction u.right s, hstable u.right hs,
            Or.inl (congrArg SemidirectProduct.left he)⟩
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 ht
        have hleft := congrArg SemidirectProduct.left he
        exact Or.inr (by simpa [j] using hleft)
    obtain ⟨_, t, ht, he | he⟩ := (SimpleGraph.mulCayley_adj' _ _ _).1 h
    · exact forward x y t ht he
    · exact (forward y x t ht he.symm).elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
  refine ⟨S, U, hX, hY, i, 1, 1, le_rfl, ?_, ?_⟩
  · intro x y
    have hi := dist_le_of_adj_or_eq hY ι (fun _ _ h => Or.inl (ι.map_adj h)) (hX x y)
    have hp := dist_le_of_adj_or_eq hX SemidirectProduct.left step (hY (i x) (i y))
    change Y.dist (i x) (i y) ≤ X.dist x y at hi
    change X.dist x y ≤ Y.dist (i x) (i y) at hp
    change Y.dist (i x) (i y) ≤ 1 * X.dist x y + 1 ∧
      X.dist x y ≤ 1 * Y.dist (i x) (i y) + 1
    omega
  · intro x
    refine ⟨x.left, ?_⟩
    rcases near x with h | h
    · exact le_of_eq (SimpleGraph.dist_eq_one_iff_adj.2 h)
    · simp [h]

end OMA.Mo511793Proof

open OMA.Mo511793Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511793.main) := by
  intro h
  exact triangle_no_split ((h Lattice Triangle lattice_fp triangle_fp lattice_triangle_qi).1
    lattice_splits)
