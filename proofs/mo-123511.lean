import OMAStatements.S_mo_123511
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.RepresentationTheory.Maschke

open scoped BigOperators MonoidAlgebra Matrix

open Equiv Equiv.Perm Function

namespace OMA.S_mo_123511

/- Extend the prescribed arrows one at a time. Each cycle has at most one
   point outside the assigned domain. -/
private theorem extendInjections {D X : Type*} [Fintype D] [Finite X]
    (x y : D ↪ X) :
    ∃ p : Perm X, (∀ j, p (x j) = y j) ∧
      ∀ u v, u ∉ Set.range x → v ∉ Set.range x → p.SameCycle u v → u = v := by
  classical
  suffices aux : ∀ s : Finset D, ∃ p : Perm X, (∀ j ∈ s, p (x j) = y j) ∧
      ∀ u v, u ∉ x '' (↑s : Set D) → v ∉ x '' (↑s : Set D) → p.SameCycle u v → u = v by
    simpa using aux Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, by simp, fun _ _ _ _ h => sameCycle_one.mp h⟩
  | @insert j s hj ih =>
    obtain ⟨p, hp, hcycle⟩ := ih
    let a := x j
    let c := p.symm (y j)
    have ha : a ∉ x '' (↑s : Set D) := by
      rintro ⟨d, hd, h⟩
      exact hj (x.injective h ▸ hd)
    have hc : c ∉ x '' (↑s : Set D) := by
      rintro ⟨d, hd, h⟩
      have hdj : d = j := y.injective (by rw [← hp d hd, h]; simp [c])
      exact hj (hdj ▸ hd)
    let q := p * Equiv.swap a c
    refine ⟨q, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · simp [q, a, c]
      · have hda : x d ≠ a := fun h => ha ⟨d, hd, h⟩
        have hdc : x d ≠ c := fun h => hc ⟨d, hd, h⟩
        simpa [q, Equiv.swap_apply_of_ne_of_ne hda hdc] using hp d hd
    · intro u v hu hv huv
      have huold : u ∉ x '' (↑s : Set D) := by
        rintro ⟨d, hd, h⟩
        exact hu ⟨d, Finset.mem_insert_of_mem hd, h⟩
      have hvold : v ∉ x '' (↑s : Set D) := by
        rintro ⟨d, hd, h⟩
        exact hv ⟨d, Finset.mem_insert_of_mem hd, h⟩
      have hua : u ≠ a := fun h => hu ⟨j, Finset.mem_insert_self j s, h.symm⟩
      have hva : v ≠ a := fun h => hv ⟨j, Finset.mem_insert_self j s, h.symm⟩
      let C (z : X) := p.SameCycle u z ∨
        (p.SameCycle u a ∨ p.SameCycle u c) ∧ (p.SameCycle a z ∨ p.SameCycle c z)
      have step (z : X) (hz : C z) : C (q z) := by
        change C (p (Equiv.swap a c z))
        simp only [C, sameCycle_apply_right]
        by_cases hza : z = a
        · subst z
          simp only [Equiv.swap_apply_left]
          exact Or.inr ⟨hz.elim Or.inl And.left, Or.inr (SameCycle.refl _ _)⟩
        by_cases hzc : z = c
        · subst z
          simp only [Equiv.swap_apply_right]
          exact Or.inr ⟨hz.elim Or.inr And.left, Or.inl (SameCycle.refl _ _)⟩
        rw [Equiv.swap_apply_of_ne_of_ne hza hzc]
        exact hz
      obtain ⟨m, hm⟩ := huv.exists_nat_pow_eq
      have reach (l : ℕ) : C ((q ^ l) u) := by
        induction l with
        | zero => simpa using (show C u from Or.inl (SameCycle.refl _ _))
        | succ l ih => simpa [pow_succ'] using step _ ih
      have h : C v := hm ▸ reach m
      rcases h with huv | ⟨hu', hv'⟩
      · exact hcycle u v huold hvold huv
      · have huc : u = c := hu'.elim (fun h => (hua (hcycle u a huold ha h)).elim)
            (hcycle u c huold hc)
        have hcv : c = v := hv'.elim (fun h => (hva (hcycle a v ha hvold h).symm).elim)
            (hcycle c v hc hvold)
        exact huc.trans hcv

/- Reverse each cycle about an anchor. A cycle meeting the complement uses
   its unique point in the complement as the anchor. -/
private theorem cycleReversal {X : Type*} (p : Perm X) (S : Set X)
    (hS : ∀ u v, u ∉ S → v ∉ S → p.SameCycle u v → u = v) :
    ∃ r : Perm X, Function.Involutive r ∧ (∀ u ∉ S, r u = u) ∧
      ∀ u, r (p u) = p.symm (r u) := by
  classical
  let rel : Setoid X := ⟨p.SameCycle, SameCycle.equivalence p⟩
  let cl (u : X) : Quotient rel := Quotient.mk rel u
  have cl_eq {u v : X} : cl u = cl v ↔ p.SameCycle u v := Quotient.eq
  let anchor (q : Quotient rel) : X :=
    if h : ∃ u ∉ S, cl u = q then h.choose else q.out
  have hanchor (q : Quotient rel) : cl (anchor q) = q := by
    unfold anchor
    split
    · exact ‹∃ u ∉ S, cl u = q›.choose_spec.2
    · exact Quotient.out_eq q
  have hfix (u : X) (hu : u ∉ S) : anchor (cl u) = u := by
    unfold anchor
    have h : ∃ v ∉ S, cl v = cl u := ⟨u, hu, rfl⟩
    rw [dif_pos h]
    exact hS _ _ h.choose_spec.1 hu (cl_eq.mp h.choose_spec.2)
  have hex (u : X) : ∃ z : ℤ, (p ^ z) (anchor (cl u)) = u :=
    cl_eq.mp (hanchor _)
  let rev (u : X) := (p ^ (-(hex u).choose)) (anchor (cl u))
  have same {a : X} {j l : ℤ} (h : (p ^ j) a = (p ^ l) a) :
      (p ^ (-j)) a = (p ^ (-l)) a := by
    apply (p ^ (j + l)).injective
    change ((p ^ (j + l)) * (p ^ (-j))) a = ((p ^ (j + l)) * (p ^ (-l))) a
    rw [← zpow_add, ← zpow_add, show j + l + -j = l by omega,
      show j + l + -l = j by omega]
    exact h.symm
  have rev_iter (q : Quotient rel) (z : ℤ) :
      rev ((p ^ z) (anchor q)) = (p ^ (-z)) (anchor q) := by
    let u := (p ^ z) (anchor q)
    have hu : cl u = q := by
      apply Eq.trans _ (hanchor q)
      apply cl_eq.mpr
      exact ⟨-z, by
        change ((p ^ (-z)) * (p ^ z)) (anchor q) = anchor q
        simp⟩
    let j : ℤ := (hex u).choose
    have he' : (p ^ j) (anchor (cl u)) = u := (hex u).choose_spec
    have hb : anchor (cl u) = anchor q := congrArg anchor hu
    have he : (p ^ j) (anchor q) = (p ^ z) (anchor q) :=
      (congrArg (p ^ j) hb.symm).trans he'
    change (p ^ (-j)) (anchor (cl u)) = _
    exact (congrArg (p ^ (-j)) hb).trans (same he)
  have hrevinv : Function.Involutive rev := by
    intro u
    conv_lhs => arg 1; rw [show rev u = (p ^ (-(hex u).choose)) (anchor (cl u)) from rfl]
    rw [rev_iter, neg_neg, (hex u).choose_spec]
  refine ⟨Function.Involutive.toPerm rev hrevinv, hrevinv, ?_, ?_⟩
  · intro u hu
    change rev u = u
    simpa [hfix u hu] using rev_iter (cl u) 0
  · intro u
    change rev (p u) = p.symm (rev u)
    let z := (hex u).choose
    have hz : (p ^ z) (anchor (cl u)) = u := (hex u).choose_spec
    have hl : p u = (p ^ (1 + z)) (anchor (cl u)) := by
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hz]
    conv_lhs => rw [hl, rev_iter]
    change (p ^ (-(1 + z))) (anchor (cl u)) = (p⁻¹ * p ^ (-z)) (anchor (cl u))
    rw [← zpow_neg_one, ← zpow_add, show -(1 + z) = -1 + -z by omega]

private theorem swapInjections {D X : Type*} [Fintype D] [Finite X] (x y : D ↪ X) :
    ∃ (p : Perm X) (s : Perm D), (∀ j, p (x j) = y (s j)) ∧ (∀ j, p (y j) = x (s j)) := by
  classical
  obtain ⟨t, ht, htc⟩ := extendInjections x y
  obtain ⟨r, hri, hrf, hrt⟩ := cycleReversal t (Set.range x) htc
  have hrange (j : D) : r (x j) ∈ Set.range x := by
    by_contra h
    have h' := hrf _ h
    rw [hri (x j)] at h'
    exact h ⟨j, h'⟩
  let f (j : D) := (hrange j).choose
  have hf (j : D) : x (f j) = r (x j) := (hrange j).choose_spec
  have hfi : Function.Involutive f := fun j => x.injective (by rw [hf, hf, hri])
  refine ⟨t * r, Function.Involutive.toPerm f hfi, ?_, ?_⟩
  · intro j
    change t (r (x j)) = y (f j)
    rw [← hf, ht]
  · intro j
    change t (r (y j)) = x (f j)
    rw [← ht, hrt, apply_symm_apply, hf]

open Representation Module
noncomputable section

private abbrev delta {X : Type*} [DecidableEq X] (x : X) : X → ℂ := Pi.single x 1

private lemma smul_at {n k : ℕ} (g : Symmetry n k) (x : Tuple n k) (j : Fin k) :
    (g • x) j = g.1 (x (g.2.symm j)) := rfl

private lemma relatedSymm {n k i : ℕ} {x y : Tuple n k} :
    Related i x y ↔ Related i y x := by
  unfold Related
  simp only [ne_comm (a := x _) (b := y _)]
  constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, fun a b e => (h' b a e.symm).symm⟩

private lemma relatedAction {n k i : ℕ} (g : Symmetry n k) (x y : Tuple n k) :
    Related i (g • x) (g • y) ↔ Related i x y := by
  classical
  have hc : (Finset.univ.filter (fun j => (g • x) j ≠ (g • y) j)).card =
      (Finset.univ.filter (fun j => x j ≠ y j)).card := by
    apply Finset.card_bij (fun j _ => g.2.symm j)
    · intro j hj
      simpa [smul_at, Equiv.apply_eq_iff_eq] using hj
    · intro j _ l _ h
      exact g.2.symm.injective h
    · intro j hj
      refine ⟨g.2 j, ?_, by simp⟩
      simpa [smul_at, Equiv.apply_eq_iff_eq] using hj
  unfold Related
  rw [hc]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h a b hab
    exact g.2.injective (h (g.2 a) (g.2 b) (by simpa [smul_at] using congrArg g.1 hab))
  · intro h a b hab
    exact g.2.symm.injective (h _ _ (g.1.injective (by simpa only [smul_at] using hab)))

private lemma perm_apply {n k : ℕ} (g : Symmetry n k) (v : Tuple n k → ℂ) (x : Tuple n k) :
    tupleRepresentation n k g v x = v (g⁻¹ • x) := rfl

private lemma perm_delta {n k : ℕ} (g : Symmetry n k) (x : Tuple n k) :
    tupleRepresentation n k g (delta x) = delta (g • x) := by
  ext y
  rw [perm_apply]
  have h : g⁻¹ • y = x ↔ y = g • x := by
    constructor
    · intro h
      rw [← h, smul_inv_smul]
    · rintro rfl
      exact inv_smul_smul g x
  simp [delta, Pi.single_apply, h]

open Classical in
private lemma adjacency_delta {n k : ℕ} (i : ℕ) (x : Tuple n k) :
    (adjacency i).mulVecLin (delta x) =
      ∑ y ∈ Finset.univ.filter (fun y => Related i x y), delta y := by
  ext y
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, Finset.sum_apply, Finset.sum_filter]
  rw [Finset.sum_eq_single y]
  · simp [adjacency, delta, relatedSymm (x := y) (y := x)]
  · intro j _ hj
    simp [delta, hj]
  · simp

private noncomputable def adjacencyMap {n k : ℕ} (i : ℕ) :
    IntertwiningMap (tupleRepresentation n k) (tupleRepresentation n k) where
  toLinearMap := (adjacency i).mulVecLin
  isIntertwining' g := by
    classical
    apply (Pi.basisFun ℂ (Tuple n k)).ext
    intro x
    rw [Pi.basisFun_apply]
    change (adjacency i).mulVecLin (tupleRepresentation n k g (delta x)) =
      tupleRepresentation n k g ((adjacency i).mulVecLin (delta x))
    rw [perm_delta]
    funext y
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, perm_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    change (if Related i y (g • x) then 1 else 0) =
      (if Related i (g⁻¹ • y) x then 1 else 0)
    rw [← relatedAction g (g⁻¹ • y) x, smul_inv_smul]

private lemma exists_move {n k : ℕ} (b x : Tuple n k) :
    ∃ g : Symmetry n k, g • b = x := by
  obtain ⟨p, hp, -⟩ := extendInjections b x
  exact ⟨(p, 1), Function.Embedding.ext fun j => hp j⟩

private lemma exists_swap {n k : ℕ} (x y : Tuple n k) :
    ∃ g : Symmetry n k, g • x = y ∧ g • y = x := by
  obtain ⟨p, s, hpx, hpy⟩ := swapInjections x y
  refine ⟨(p, s), Function.Embedding.ext fun j => ?_, Function.Embedding.ext fun j => ?_⟩
  · change p (x (s.symm j)) = y j
    simp [hpx]
  · change p (y (s.symm j)) = x j
    simp [hpy]

/- Simultaneously exchanging the two tuples makes every equivariant matrix
   symmetric. Applying this to a product gives commutativity. -/
private lemma equivariantTranspose {n k : ℕ}
    (f : IntertwiningMap (tupleRepresentation n k) (tupleRepresentation n k)) :
    (LinearMap.toMatrixAlgEquiv' f.toLinearMap)ᵀ =
      LinearMap.toMatrixAlgEquiv' f.toLinearMap := by
  ext x y
  obtain ⟨g, hx, hy⟩ := exists_swap x y
  have hh := congrFun (IntertwiningMap.isIntertwining _ _ f g (delta x)) x
  have hgy : g⁻¹ • x = y := by rw [← hy, inv_smul_smul]
  change f (tupleRepresentation n k g (delta x)) x =
      tupleRepresentation n k g (f (delta x)) x at hh
  rw [perm_delta, perm_apply, hx, hgy] at hh
  rw [Matrix.transpose_apply, LinearMap.toMatrixAlgEquiv'_apply, LinearMap.toMatrixAlgEquiv'_apply]
  change f (delta x) y = f (delta y) x
  exact hh.symm

private lemma equivariantComm {n k : ℕ}
    (f g : IntertwiningMap (tupleRepresentation n k) (tupleRepresentation n k)) :
    f * g = g * f := by
  apply IntertwiningMap.toLinearMap_injective
  apply (LinearMap.toMatrixAlgEquiv' (n := Tuple n k) (R := ℂ)).injective
  change LinearMap.toMatrixAlgEquiv' (f * g).toLinearMap =
    LinearMap.toMatrixAlgEquiv' (g * f).toLinearMap
  rw [← equivariantTranspose (f * g)]
  simp only [IntertwiningMap.coe_mul, map_mul, Matrix.transpose_mul, equivariantTranspose]

private abbrev π (n k : ℕ) := tupleRepresentation n k
private abbrev H {n k : ℕ} (b : Tuple n k) := MulAction.stabilizer (Symmetry n k) b

private abbrev rep {n k : ℕ} (W : FDRep ℂ (Symmetry n k)) :
    Representation ℂ (Symmetry n k) W := W.ρ

private abbrev stabilizerRep {n k : ℕ} (b : Tuple n k) (W : FDRep ℂ (Symmetry n k)) :
    Representation ℂ (H b) W := (rep W).comp (H b).subtype

private noncomputable def moves {n k : ℕ} (b x : Tuple n k) : Symmetry n k :=
  (exists_move b x).choose

private lemma moves_smul {n k : ℕ} (b x : Tuple n k) : moves b x • b = x :=
  (exists_move b x).choose_spec

/- Each fiber of the orbit map is a left coset of the stabilizer. -/
private noncomputable def actionEquiv {n k : ℕ} (b : Tuple n k) :
    Symmetry n k ≃ Tuple n k × H b where
  toFun g := (g • b, ⟨(moves b (g • b))⁻¹ * g, by
    rw [MulAction.mem_stabilizer_iff, mul_smul]
    exact (congrArg ((moves b (g • b))⁻¹ • ·) (moves_smul b (g • b)).symm).trans
      (inv_smul_smul _ _)⟩)
  invFun x := moves b x.1 * x.2.val
  left_inv g := by simp
  right_inv := by
    rintro ⟨x, h⟩
    have hh : h.val • b = b := h.property
    have hfirst : (moves b x * h.val) • b = x := by rw [mul_smul, hh, moves_smul]
    apply Prod.ext
    · exact hfirst
    · apply Subtype.ext
      change (moves b ((moves b x * h.val) • b))⁻¹ * (moves b x * h.val) = h.val
      rw [hfirst, inv_mul_cancel_left]

/- Extend a stabilizer-fixed vector equivariantly from the delta function at
   the base tuple to the whole permutation module. -/
private noncomputable def fromInvariant {n k : ℕ} (b : Tuple n k)
    (W : FDRep ℂ (Symmetry n k)) (w : (stabilizerRep b W).invariants) :
    IntertwiningMap (π n k) (rep W) where
  toLinearMap := Fintype.linearCombination ℂ (fun x => (rep W) (moves b x) w.val)
  isIntertwining' g := by
    classical
    apply (Pi.basisFun ℂ (Tuple n k)).ext
    intro x
    simp only [LinearMap.comp_apply, Pi.basisFun_apply, perm_delta,
      Fintype.linearCombination_apply_single, one_smul]
    let h : H b := ⟨(moves b (g • x))⁻¹ * (g * moves b x), by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, moves_smul]
      exact (congrArg ((moves b (g • x))⁻¹ • ·) (moves_smul b (g • x)).symm).trans
        (inv_smul_smul _ _)⟩
    have hh : (rep W) h.val w.val = w.val := w.property h
    have hg : moves b (g • x) * h.val = g * moves b x := by
      change moves b (g • x) * ((moves b (g • x))⁻¹ * (g * moves b x)) = _
      rw [mul_inv_cancel_left]
    rw [← Module.End.mul_apply, ← map_mul, ← hg, map_mul, Module.End.mul_apply, hh]

private lemma eval_invariant {n k : ℕ} (b : Tuple n k)
    {W : FDRep ℂ (Symmetry n k)} (f : IntertwiningMap (π n k) (rep W)) :
    f (delta b) ∈ (stabilizerRep b W).invariants := by
  intro h
  have hh : h.val • b = b := h.property
  change (rep W) h.val (f (delta b)) = f (delta b)
  rw [← f.isIntertwining, perm_delta, hh]

private lemma fromInvariant_eval {n k : ℕ} (b : Tuple n k)
    (W : FDRep ℂ (Symmetry n k)) (w : (stabilizerRep b W).invariants) :
    fromInvariant b W w (delta b) = w.val := by
  classical
  have hm : moves b b • b = b := moves_smul b b
  simpa only [fromInvariant, IntertwiningMap.coe_mk, delta,
    Fintype.linearCombination_apply_single, one_smul] using
    (show (rep W) (moves b b) w.val = w.val from w.property ⟨moves b b, hm⟩)

private lemma eval_ne_zero {n k : ℕ} (b : Tuple n k)
    {W : FDRep ℂ (Symmetry n k)} (f : IntertwiningMap (π n k) (rep W)) (hf : f ≠ 0) :
    f (delta b) ≠ 0 := by
  intro hb
  apply hf
  apply IntertwiningMap.ext
  apply (Pi.basisFun ℂ (Tuple n k)).ext
  intro x
  rw [Pi.basisFun_apply]
  change f (delta x) = 0
  rw [← moves_smul b x, ← perm_delta, f.isIntertwining, hb, map_zero]

private lemma splitMono {n k : ℕ} {W : FDRep ℂ (Symmetry n k)}
    (f : IntertwiningMap (rep W) (π n k)) (hf : Injective f) :
    ∃ q : IntertwiningMap (π n k) (rep W), ∀ w, q (f w) = w := by
  let e := IntertwiningMap.equivLinearMapAsModule (rep W) (π n k)
  let e' := IntertwiningMap.equivLinearMapAsModule (π n k) (rep W)
  obtain ⟨q, hq⟩ := MonoidAlgebra.exists_leftInverse_of_injective (e f)
    (LinearMap.ker_eq_bot.mpr hf)
  exact ⟨e'.symm q, fun w => DFunLike.congr_fun hq w⟩

private lemma splitEpi {n k : ℕ} {W : FDRep ℂ (Symmetry n k)}
    (q : IntertwiningMap (π n k) (rep W)) (hq : Surjective q) :
    ∃ f : IntertwiningMap (rep W) (π n k), ∀ w, q (f w) = w := by
  let e := IntertwiningMap.equivLinearMapAsModule (π n k) (rep W)
  let e' := IntertwiningMap.equivLinearMapAsModule (rep W) (π n k)
  obtain ⟨f, hf⟩ := IsSemisimpleModule.lifting_property (e q) hq LinearMap.id
  exact ⟨e'.symm f, fun w => DFunLike.congr_fun hf w⟩

private lemma schurScalar {n k : ℕ} {W : FDRep ℂ (Symmetry n k)} [IsIrreducible (rep W)]
    (T : IntertwiningMap (rep W) (rep W)) : ∃ c : ℂ, ∀ w, T w = c • w := by
  obtain ⟨c, hc⟩ :=
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := (rep W))).2 T
  exact ⟨c, fun w => (DFunLike.congr_fun hc w).symm⟩

/- A splitting and commutativity reduce comparisons of quotient maps to
   Schur’s lemma on the irreducible target. -/
private lemma quotientScalar {n k : ℕ} {W : FDRep ℂ (Symmetry n k)} [IsIrreducible (rep W)]
    (q : IntertwiningMap (π n k) (rep W)) (f : IntertwiningMap (rep W) (π n k))
    (h : ∀ w, q (f w) = w) (q' : IntertwiningMap (π n k) (rep W)) :
    ∃ c : ℂ, ∀ u, q' u = c • q u := by
  obtain ⟨c, hc⟩ := schurScalar (q'.comp f)
  refine ⟨c, fun u => ?_⟩
  have eq := DFunLike.congr_fun (equivariantComm (f.comp q) (f.comp q')) u
  change f (q (f (q' u))) = f (q' (f (q u))) at eq
  rw [h] at eq
  exact ((show LeftInverse q f from h).injective eq).trans (hc (q u))

private lemma invariantFinrank {n k : ℕ} (b : Tuple n k)
    {W : FDRep ℂ (Symmetry n k)} [IsIrreducible (rep W)]
    (q : IntertwiningMap (π n k) (rep W)) (hq : q ≠ 0)
    (f : IntertwiningMap (rep W) (π n k)) (h : ∀ w, q (f w) = w) :
    Module.finrank ℂ (stabilizerRep b W).invariants = 1 := by
  let v : (stabilizerRep b W).invariants := ⟨q (delta b), eval_invariant b q⟩
  have hv : v ≠ 0 := fun e => eval_ne_zero b q hq (congrArg Subtype.val e)
  apply (finrank_eq_one_iff_of_nonzero' v hv).2
  intro w
  obtain ⟨c, hc⟩ := quotientScalar q f h (fromInvariant b W w)
  refine ⟨c, Subtype.ext ?_⟩
  exact (hc (delta b)).symm.trans (fromInvariant_eval b W w)

open Classical in
private lemma stabilizer_trace {n k : ℕ} (b : Tuple n k)
    (W : FDRep ℂ (Symmetry n k)) :
    (Fintype.card (H b) : ℂ)⁻¹ * stabilizerSum b W =
      Module.finrank ℂ (stabilizerRep b W).invariants := by
  let : Invertible (Nat.card (H b) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩))
  rw [Fintype.card_eq_nat_card]
  exact (stabilizerRep b W).card_inv_mul_sum_char_eq_finrank

private lemma occurrence {n k : ℕ} (b : Tuple n k)
    (W : FDRep ℂ (Symmetry n k)) [IsIrreducible (rep W)] :
    (∃ f : IntertwiningMap (rep W) (π n k), f ≠ 0) ↔ stabilizerSum b W ≠ 0 := by
  have : Nontrivial W := by
    let := IsSimpleModule.nontrivial (ℂ[Symmetry n k]) (rep W).asModule
    exact (rep W).asModuleEquiv.symm.toEquiv.nontrivial
  constructor
  · rintro ⟨f, hf⟩ hzero
    obtain ⟨q, hq⟩ := splitMono f ((IsIrreducible.injective_or_eq_zero f).resolve_right hf)
    have q_ne : q ≠ 0 := by
      intro hq0
      obtain ⟨w, hw0⟩ := exists_ne (0 : W)
      exact hw0 (by simpa [hq0] using (hq w).symm)
    simpa [hzero, invariantFinrank b q q_ne f hq] using stabilizer_trace b W
  · intro hsum
    have hc : (Fintype.card (H b) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hr : Module.finrank ℂ (stabilizerRep b W).invariants ≠ 0 := by
      intro hz
      have he := stabilizer_trace b W
      rw [hz, Nat.cast_zero] at he
      exact (mul_ne_zero (inv_ne_zero hc) hsum) he
    have : Nontrivial (stabilizerRep b W).invariants :=
      Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero hr)
    obtain ⟨w, hw0⟩ := exists_ne (0 : (stabilizerRep b W).invariants)
    let q := fromInvariant b W w
    have q_ne : q ≠ 0 := by
      intro hq0
      apply hw0
      apply Subtype.ext
      simpa [← fromInvariant_eval b W w, q] using
        (DFunLike.congr_fun hq0 (delta b))
    obtain ⟨f, hf⟩ := splitEpi q ((IsIrreducible.surjective_or_eq_zero (ρ := (rep W)) q).resolve_right q_ne)
    refine ⟨f, fun hf0 => ?_⟩
    obtain ⟨v, hv0⟩ := exists_ne (0 : W)
    exact hv0 (by simpa [hf0, IntertwiningMap.coe_zero] using (hf v).symm)

open Classical in
private lemma sum_action_fibers {n k i : ℕ} (b : Tuple n k)
    (W : FDRep ℂ (Symmetry n k)) (w : W) :
    (∑ g ∈ Finset.univ.filter (fun g : Symmetry n k => Related i b (g • b)), (rep W) g w) =
      ∑ x ∈ Finset.univ.filter (Related i b), ∑ h : H b, (rep W) (moves b x * h.val) w := by
  classical
  simp only [Finset.sum_filter]
  rw [← (actionEquiv b).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  have he (h : H b) : (actionEquiv b).symm (x, h) • b = x := by
    change (moves b x * h.val) • b = x
    rw [mul_smul, show h.val • b = b from h.property, moves_smul]
  simp only [he]
  split <;> simp_all [actionEquiv]

/- The group sum acts as the eigenvalue times the stabilizer projection.
   Taking its trace gives the character sum. -/
private lemma spectralScalar {n k i : ℕ} (b : Tuple n k)
    (W : FDRep ℂ (Symmetry n k)) [IsIrreducible (rep W)]
    (f : IntertwiningMap (rep W) (π n k)) (hf : f ≠ 0) (w : W) :
    (adjacency i).mulVecLin (f w) = eigenvalue i b W • f w := by
  classical
  let A := adjacencyMap (n := n) (k := k) i
  obtain ⟨q, h⟩ := splitMono f ((IsIrreducible.injective_or_eq_zero f).resolve_right hf)
  have q_ne : q ≠ 0 := by
    intro hq
    have : Nontrivial W := by
      let := IsSimpleModule.nontrivial (ℂ[Symmetry n k]) (rep W).asModule
      exact (rep W).asModuleEquiv.symm.toEquiv.nontrivial
    obtain ⟨v, hv⟩ := exists_ne (0 : W)
    exact hv (by simpa [hq, IntertwiningMap.coe_zero] using (h v).symm)
  obtain ⟨z, hz⟩ := quotientScalar q f h (q.comp A)
  have hA (v : W) : A (f v) = z • f v := by
    have eq := DFunLike.congr_fun (equivariantComm A (f.comp q)) (f v)
    change A (f (q (f v))) = f (q (A (f v))) at eq
    rw [h] at eq
    calc
      A (f v) = f (q (A (f v))) := eq
      _ = f (z • v) := by rw [show q (A (f v)) = z • q (f v) from hz (f v), h]
      _ = z • f v := f.toLinearMap.map_smul _ _
  let ψ := stabilizerRep b W
  let : Invertible (Fintype.card (H b) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let P := ψ.averageMap
  let T : Module.End ℂ W := (Fintype.card (H b) : ℂ)⁻¹ •
      ∑ g ∈ Finset.univ.filter (fun g : Symmetry n k => Related i b (g • b)), (rep W) g
  have P_apply (v : W) :
      P v = (Fintype.card (H b) : ℂ)⁻¹ • ∑ h : H b, (rep W) h.val v := by
    simp [P, ψ, Representation.averageMap, GroupAlgebra.average, invOf_eq_inv,
      LinearMap.sum_apply]
  have hT : T = z • P := by
    ext v
    let u : ψ.invariants := ⟨P v, ψ.averageMap_invariant v⟩
    let q' := fromInvariant b W u
    obtain ⟨c, hc⟩ := quotientScalar q f h q'
    have hq' : q' (A (delta b)) = z • u.val := by
      rw [hc, show q (A (delta b)) = z • q (delta b) from hz (delta b), smul_comm,
        ← hc, fromInvariant_eval]
    calc
      T v = ∑ x ∈ Finset.univ.filter (Related i b), (rep W) (moves b x) (P v) := by
        simp only [T, LinearMap.smul_apply, LinearMap.sum_apply]
        rw [sum_action_fibers b W v]
        simp only [P_apply, map_smul, map_sum, map_mul, Module.End.mul_apply, Finset.smul_sum]
      _ = q' (A (delta b)) := by
        rw [show A (delta b) = _ from adjacency_delta i b]
        simp [q', fromInvariant, delta, Fintype.linearCombination_apply_single,
          IntertwiningMap.coe_mk, map_sum, u]
      _ = (z • P) v := hq'
  have htrace : eigenvalue i b W = LinearMap.trace ℂ W T := by
    simp [eigenvalue, T, FDRep.character]
  have hformula : eigenvalue i b W = z := by
    rw [htrace, hT, map_smul, (ψ.isProj_averageMap).trace,
      invariantFinrank b q q_ne f h]
    simp
  rw [hformula]
  exact hA w

private lemma irreducibleInEigenspace {n k i : ℕ} (z : ℂ)
    (hz : Module.End.HasEigenvalue (adjacency (n := n) (k := k) i).mulVecLin z) :
    ∃ (W : FDRep ℂ (Symmetry n k)), IsIrreducible (rep W) ∧
      ∃ (f : IntertwiningMap (rep W) (π n k)) (w : W),
        f w ≠ 0 ∧ (adjacency i).mulVecLin (f w) = z • f w := by
  classical
  let A := adjacencyMap (n := n) (k := k) i
  let E : Subrepresentation (π n k) :=
    ⟨Module.End.eigenspace A.toLinearMap z, fun g v hv => by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      rw [show A.toLinearMap (π n k g v) = π n k g (A.toLinearMap v) from
        IntertwiningMap.isIntertwining _ _ A g v, hv, map_smul]⟩
  have hE : E.asSubmodule ≠ ⊥ := by
    intro he
    apply hz
    ext v
    change v ∈ E.asSubmodule ↔ v = 0
    rw [he]
    exact Submodule.mem_bot ℂ[Symmetry n k] (M := (π n k).asModule)
  obtain ⟨L, hLE, hL⟩ :=
    (IsSemisimpleModule.eq_bot_or_exists_simple_le E.asSubmodule).resolve_left hE
  let R := ℂ[Symmetry n k]
  let T := Subrepresentation.ofSubmodule' (ρ := π n k) L
  let σ := T.toRepresentation
  let W : FDRep ℂ (Symmetry n k) := FDRep.of σ
  let f : IntertwiningMap (rep W) (π n k) :=
    ⟨T.toSubmodule.subtype, fun _ => rfl⟩
  let j := IntertwiningMap.equivLinearMapAsModule (rep W) (π n k) f
  let j' : (rep W).asModule →ₗ[R] L :=
    j.codRestrict L fun w => w.property
  have hj' : Bijective j' := by
    constructor
    · intro x y hxy
      exact Subtype.ext (congrArg Subtype.val hxy)
    · intro w
      exact ⟨⟨w.val, w.property⟩, rfl⟩
  let := hL
  have : IsSimpleModule R (rep W).asModule := by
    rw [isSimpleModule_iff]
    let e := Submodule.orderIsoMapComapOfBijective j' hj'
    exact e.isSimpleOrder_iff.mpr ((isSimpleModule_iff R L).mp hL)
  have hW : IsIrreducible (rep W) := (irreducible_iff_isSimpleModule_asModule _).mpr inferInstance
  let := IsSimpleModule.nontrivial R (rep W).asModule
  let : Nontrivial W := (rep W).asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  refine ⟨W, hW, f, w, ?_, ?_⟩
  · exact fun h => hw (Subtype.ext h)
  · apply Module.End.mem_eigenspace_iff.mp
    exact hLE w.property

end
end OMA.S_mo_123511

open OMA.S_mo_123511 Representation in
theorem OMA.solution : type_of% @OMA.S_mo_123511.main := by
  intro n k hk hkn i hi b
  refine ⟨occurrence b, fun W _ f w => ?_, fun z => ⟨?_, ?_⟩⟩
  · by_cases hf : f = 0
    · simp [hf, IntertwiningMap.coe_zero]
    · exact spectralScalar b W f hf w
  · intro hz
    obtain ⟨W, hW, f, w, hw, he⟩ := irreducibleInEigenspace z hz
    let := hW
    have hf : f ≠ 0 := by
      intro h
      exact hw (by simp [h, IntertwiningMap.coe_zero])
    refine ⟨W, hW, (occurrence b W).mp ⟨f, hf⟩, ?_⟩
    exact (smul_left_injective ℂ hw) (he.symm.trans (spectralScalar b W f hf w))
  · rintro ⟨W, hW, hsum, rfl⟩
    let := hW
    obtain ⟨f, hf⟩ := (occurrence b W).mpr hsum
    have : Nontrivial W := by
      let := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (Symmetry n k)) (rep W).asModule
      exact (rep W).asModuleEquiv.symm.toEquiv.nontrivial
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := f w)
    refine ⟨Module.End.mem_eigenspace_iff.mpr (spectralScalar b W f hf w), ?_⟩
    intro h
    exact hw ((IsIrreducible.injective_or_eq_zero f).resolve_right hf
      (h.trans f.toLinearMap.map_zero.symm))
