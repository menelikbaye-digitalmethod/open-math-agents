import OMAStatements.S_mo_350656
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel

namespace OMA.S_mo_350656

open Function

private theorem toAdd_injective {A : Type*} : Injective (@Multiplicative.toAdd A) :=
  fun _ _ h => h

private theorem lifts_mk {I J : Type*} (M : CoxeterMatrix I) (N : CoxeterMatrix J)
    (f : N.Group →* M.Group) (w : J → FreeGroup I) (i : J → I)
    (h : ∀ j, f (N.simple j) =
      PresentedGroup.mk M.relationsSet (substitution w i (FreeGroup.of j))) :
    f.comp (PresentedGroup.mk N.relationsSet) =
      (PresentedGroup.mk M.relationsSet).comp (substitution w i) := by
  ext j
  exact h j

private theorem mk_conjugates {I : Type*} (M : CoxeterMatrix I) (t : M.Group) :
    M.toCoxeterSystem.IsReflection t ↔
      ∃ (v : FreeGroup I) (a : I), t = wordReflection M v a := by
  constructor
  · rintro ⟨u, a, rfl⟩
    obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective M.relationsSet u
    exact ⟨v, a, by simp [wordReflection]; rfl⟩
  · rintro ⟨v, a, rfl⟩
    exact ⟨PresentedGroup.mk M.relationsSet v, a, by simp [wordReflection]; rfl⟩

private theorem generated_by_reflections {I J : Type*} (M : CoxeterMatrix I)
    (N : CoxeterMatrix J) (H : Subgroup M.Group) (e : N.Group ≃* H)
    (he : ∀ j, M.toCoxeterSystem.IsReflection (e (N.simple j) : M.Group)) :
    Subgroup.closure {t | t ∈ H ∧ M.toCoxeterSystem.IsReflection t} = H := by
  let f := H.subtype.comp e.toMonoidHom
  have hgen : Subgroup.closure (Set.range (fun j => f (N.simple j))) = H := by
    change Subgroup.closure (Set.range (f ∘ N.toCoxeterSystem.simple)) = H
    rw [Set.range_comp, ← MonoidHom.map_closure, N.toCoxeterSystem.subgroup_closure_range_simple]
    rw [← MonoidHom.range_eq_map]
    ext t
    constructor
    · rintro ⟨x, rfl⟩
      exact (e x).property
    · intro ht
      exact ⟨e.symm ⟨t, ht⟩, by simp [f]⟩
  apply le_antisymm
  · exact (Subgroup.closure_le H).mpr fun _ ht => ht.1
  · have hle : Subgroup.closure (Set.range (fun j => f (N.simple j))) ≤
        Subgroup.closure {t : M.Group | t ∈ H ∧ M.toCoxeterSystem.IsReflection t} :=
      Subgroup.closure_mono (by rintro _ ⟨j, rfl⟩; exact ⟨(e (N.simple j)).property, he j⟩)
    exact hgen ▸ hle

private theorem word_canonical_iff {I J : Type*} (M : CoxeterMatrix I)
    (H : Subgroup M.Group) (sub : FreeGroup J →* FreeGroup I)
    (hm : ∀ x : M.Group, (∃ z, PresentedGroup.mk M.relationsSet (sub z) = x) ↔ x ∈ H)
    (v : FreeGroup I) (a : I) :
    WordCanonical M sub v a ↔ wordReflection M v a ∈ canonical M H := by
  unfold WordCanonical
  dsimp only
  constructor
  · rintro ⟨hr, h⟩
    refine ⟨(hm _).mp hr, (mk_conjugates M _).mpr ⟨v, a, rfl⟩, ?_⟩
    intro t ht ht'
    obtain ⟨v', a', rfl⟩ := (mk_conjugates M _).mp ht'.1
    exact h v' a' ((hm _).mpr ht) ht'.2
  · intro hr
    refine ⟨(hm _).mpr hr.1, ?_⟩
    intro v' a' ht hl
    exact hr.2.2 _ ((hm _).mp ht) ⟨(mk_conjugates M _).mpr ⟨v', a', rfl⟩, hl⟩

private theorem word_recognition {I J : Type*} (M : CoxeterMatrix I)
    (N : CoxeterMatrix J) : HasReflectionSubgroup M N ↔ WordCriterion M N := by
  classical
  let mk := PresentedGroup.mk M.relationsSet
  let mkN := PresentedGroup.mk N.relationsSet
  constructor
  · rintro ⟨H, e, he, _⟩
    let f := H.subtype.comp e.toMonoidHom
    have hf : Injective f := H.subtype_injective.comp e.injective
    have hw (j : J) : ∃ (v : FreeGroup I) (a : I), f (N.simple j) = wordReflection M v a := by
      apply (mk_conjugates M _).mp
      have hj : (e (N.simple j) : M.Group) ∈ canonical M H := he ▸ ⟨j, rfl⟩
      exact hj.2.1
    choose w i hi using hw
    let sub := substitution w i
    have heval (z : FreeGroup J) : f (mkN z) = mk (sub z) := by
      have hh := lifts_mk M N f w i
        (by intro j; rw [hi j]; simp [wordReflection, substitution]; rfl)
      exact DFunLike.congr_fun hh z
    have hmem (x : M.Group) : (∃ z, mk (sub z) = x) ↔ x ∈ H := by
      constructor
      · rintro ⟨z, hz⟩
        rw [← hz, ← heval]
        exact (e (mkN z)).property
      · intro hx
        obtain ⟨z, hz⟩ := PresentedGroup.mk_surjective N.relationsSet (e.symm ⟨x, hx⟩)
        exact ⟨z, by rw [← heval, hz]; simp [f]; rfl⟩
    refine ⟨w, i, ?_, ?_⟩
    · ext z
      change z ∈ Subgroup.normalClosure N.relationsSet ↔
        sub z ∈ Subgroup.normalClosure M.relationsSet
      rw [← PresentedGroup.mk_eq_one_iff (rels := N.relationsSet),
        ← PresentedGroup.mk_eq_one_iff (rels := M.relationsSet)]
      change mkN z = 1 ↔ mk (sub z) = 1
      rw [← heval]
      constructor
      · intro hz
        exact hz ▸ map_one f
      · intro hz
        exact hf (hz.trans (map_one f).symm)
    · intro v a
      change (∃ j, mk (sub (FreeGroup.of j)) = wordReflection M v a) ↔ WordCanonical M sub v a
      simp only [← heval, word_canonical_iff M H sub hmem]
      exact Set.ext_iff.mp he _
  · rintro ⟨w, i, hker, hcan⟩
    let sub := substitution w i
    have hk (z : FreeGroup J) : mkN z = 1 ↔ mk (sub z) = 1 := by
      change PresentedGroup.mk N.relationsSet z = 1 ↔
        PresentedGroup.mk M.relationsSet (sub z) = 1
      rw [PresentedGroup.mk_eq_one_iff, PresentedGroup.mk_eq_one_iff]
      exact SetLike.ext_iff.mp hker z
    have hle : Subgroup.normalClosure N.relationsSet ≤ (mk.comp sub).ker := by
      intro z hz
      exact (hk z).mp (PresentedGroup.mk_eq_one_iff.mpr hz)
    let f : N.Group →* M.Group := QuotientGroup.lift _ (mk.comp sub) hle
    have hf : Injective f := by
      apply (injective_iff_map_eq_one f).mpr
      intro x hx
      obtain ⟨z, rfl⟩ := PresentedGroup.mk_surjective N.relationsSet x
      exact (hk z).mpr hx
    let H := f.range
    let e : N.Group ≃* H := MonoidHom.ofInjective hf
    have hmem (x : M.Group) : (∃ z, mk (sub z) = x) ↔ x ∈ H := by
      constructor
      · rintro ⟨z, hz⟩
        exact ⟨mkN z, hz⟩
      · rintro ⟨x, rfl⟩
        obtain ⟨z, rfl⟩ := PresentedGroup.mk_surjective N.relationsSet x
        exact ⟨z, rfl⟩
    have hreflect (j : J) :
        (e (N.simple j) : M.Group) = wordReflection M (w j) (i j) := by
      change mk (sub (FreeGroup.of j)) = _
      simp [sub, substitution, wordReflection]; rfl
    refine ⟨H, e, ?_, generated_by_reflections M N H e fun j =>
      (mk_conjugates M _).mpr ⟨w j, i j, hreflect j⟩⟩
    ext t
    constructor
    · rintro ⟨j, rfl⟩
      change (e (N.simple j) : M.Group) ∈ canonical M H
      rw [hreflect j]
      exact (word_canonical_iff M H sub hmem _ _).mp
        ((hcan (w j) (i j)).mp ⟨j, hreflect j⟩)
    · intro ht
      obtain ⟨v, a, rfl⟩ := (mk_conjugates M _).mp ht.2.1
      exact (hcan v a).mpr ((word_canonical_iff M H sub hmem _ _).mpr ht)

-- The reflection sequence of a word can be recorded modulo two in a
-- semidirect product. This gives the shortening test used below.
section Inversions

variable {W : Type*} [Group W]

private abbrev Signs (W : Type*) := Multiplicative (W → ZMod 2)

private def signAction (W : Type*) [Group W] : W →* MulAut (Signs W) where
  toFun w :=
    { toFun := fun f => Multiplicative.ofAdd (fun x => f.toAdd (w⁻¹ * x * w))
      invFun := fun f => Multiplicative.ofAdd (fun x => f.toAdd (w * x * w⁻¹))
      left_inv := by intro f; ext x; simp [mul_assoc]
      right_inv := by intro f; ext x; simp [mul_assoc]
      map_mul' := by intros; rfl }
  map_one' := by ext f x; simp
  map_mul' := by intros; ext f x; simp [mul_assoc]

private noncomputable def sign (r : W) : Signs W := by
  classical
  exact Multiplicative.ofAdd fun x => if x = r then 1 else 0

private theorem signAction_sign (g r : W) :
    signAction W g (sign r) = sign (g * r * g⁻¹) := by
  classical
  apply toAdd_injective
  funext x
  change (if g⁻¹ * x * g = r then (1 : ZMod 2) else 0) =
    (if x = g * r * g⁻¹ then 1 else 0)
  have h : g⁻¹ * x * g = r ↔ x = g * r * g⁻¹ := by
    constructor <;> intro h
    · rw [← h]
      group
    · rw [h]
      group
  rw [h]

private abbrev Signed (W : Type*) [Group W] := SemidirectProduct (Signs W) W (signAction W)

private noncomputable def signedLetter (r : W) : Signed W :=
  ⟨sign r, r⟩

private theorem conjugate_steps (s t : W) (hs : s * s = 1) (ht : t * t = 1)
    (i : ℕ) :
    (s * t) ^ i * s * ((s * t) ^ i)⁻¹ = (s * t) ^ (i + i) * s ∧
    (s * t) ^ i * s * t * s⁻¹ * ((s * t) ^ i)⁻¹ =
      (s * t) ^ (i + i + 1) * s := by
  have hs' : s⁻¹ = s := (eq_inv_of_mul_eq_one_right hs).symm
  have ht' : t⁻¹ = t := (eq_inv_of_mul_eq_one_right ht).symm
  have hinv : s * (s * t)⁻¹ * s⁻¹ = s * t := by
    rw [mul_inv_rev, hs', ht', mul_assoc, mul_assoc t, hs, mul_one]
  have hp : s * ((s * t) ^ i)⁻¹ = (s * t) ^ i * s := by
    calc
      _ = (s * ((s * t) ^ i)⁻¹ * s⁻¹) * s := by group
      _ = (s * t) ^ i * s := by
        rw [← inv_pow, ← conj_pow, hinv]
  constructor
  · rw [mul_assoc, hp, ← mul_assoc, ← pow_add]
  · rw [hs', show (s * t) ^ i * s * t * s * ((s * t) ^ i)⁻¹ =
      ((s * t) ^ i * (s * t)) * (s * ((s * t) ^ i)⁻¹) by simp only [mul_assoc]]
    rw [hp, ← mul_assoc, ← pow_succ, ← pow_add]
    congr 2
    omega

private theorem signed_pair_pow (s t : W) (hs : s * s = 1) (ht : t * t = 1)
    (m : ℕ) (hm : (s * t) ^ m = 1) :
    (signedLetter s * signedLetter t) ^ m = 1 := by
  classical
  let a := signedLetter s * signedLetter t
  have hr (k : ℕ) : (a ^ k).right = (s * t) ^ k :=
    map_pow (SemidirectProduct.rightHom (φ := signAction W)) a k
  have hleft (k : ℕ) (x : W) : (a ^ k).left.toAdd x =
      ∑ j ∈ Finset.range (k + k), (if x = (s * t) ^ j * s then 1 else 0 : ZMod 2) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      change ((a ^ k).left * signAction W (a ^ k).right (a.left)).toAdd x = _
      rw [hr]
      change (a ^ k).left.toAdd x +
        (signAction W ((s * t) ^ k) (sign s * signAction W s (sign t))).toAdd x = _
      rw [map_mul, signAction_sign, signAction_sign, signAction_sign]
      have hsStep := conjugate_steps s t hs ht k
      rw [hsStep.1, ← mul_assoc, ← mul_assoc ((s * t) ^ k) s t, hsStep.2]
      change (a ^ k).left.toAdd x +
        ((if x = (s * t) ^ (k + k) * s then 1 else 0) +
          (if x = (s * t) ^ (k + k + 1) * s then 1 else 0)) = _
      rw [ih, show k + 1 + (k + 1) = (k + k + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_assoc]
      exact (add_assoc _ _ _).symm
  apply SemidirectProduct.ext
  · apply toAdd_injective
    funext x
    rw [hleft, Finset.sum_range_add]
    simp only [pow_add, hm, one_mul, SemidirectProduct.one_left]
    change ∑ j ∈ Finset.range m, (if x = (s * t) ^ j * s then 1 else 0 : ZMod 2) +
      ∑ j ∈ Finset.range m, (if x = (s * t) ^ j * s then 1 else 0 : ZMod 2) = 0
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  · exact (hr m).trans hm

variable {I : Type*} {M : CoxeterMatrix I}

private noncomputable def signedHom (cs : CoxeterSystem M W) : W →* Signed W :=
  cs.lift ⟨fun i => signedLetter (cs.simple i), fun i j =>
    signed_pair_pow _ _ (cs.simple_mul_simple_self i) (cs.simple_mul_simple_self j)
      _ (cs.simple_mul_simple_pow i j)⟩

private theorem signedHom_simple (cs : CoxeterSystem M W) (i : I) :
    signedHom cs (cs.simple i) = signedLetter (cs.simple i) :=
  cs.lift_apply_simple _ i

private theorem signedHom_right (cs : CoxeterSystem M W) (w : W) :
    (signedHom cs w).right = w := by
  change ((SemidirectProduct.rightHom (φ := signAction W)).comp (signedHom cs)) w = _
  rw [show (SemidirectProduct.rightHom (φ := signAction W)).comp (signedHom cs) =
      MonoidHom.id W by
    apply cs.ext_simple
    intro i
    simp [signedHom_simple, signedLetter]]
  rfl

private def reflectionSequence (cs : CoxeterSystem M W) : List I → List W
  | [] => []
  | i :: w => cs.simple i ::
      (reflectionSequence cs w).map (fun t => cs.simple i * t * cs.simple i)

private theorem signedHom_support (cs : CoxeterSystem M W) (w : List I) (t : W)
    (ht : t ∉ reflectionSequence cs w) : (signedHom cs (cs.wordProd w)).left.toAdd t = 0 := by
  classical
  induction w generalizing t with
  | nil => simp
  | cons i w ih =>
    simp only [reflectionSequence, List.mem_cons, List.mem_map, not_or] at ht
    rw [cs.wordProd_cons, map_mul, signedHom_simple]
    change (if t = cs.simple i then 1 else 0 : ZMod 2) +
      (signedHom cs (cs.wordProd w)).left.toAdd ((cs.simple i)⁻¹ * t * cs.simple i) = 0
    rw [if_neg ht.1, zero_add]
    apply ih
    rw [cs.inv_simple]
    intro h
    apply ht.2
    refine ⟨_, h, ?_⟩
    simp [mul_assoc]

private theorem deletion_of_mem (cs : CoxeterSystem M W) (w : List I) (t : W)
    (ht : t ∈ reflectionSequence cs w) :
    ∃ v : List I, v.length + 1 = w.length ∧ cs.wordProd v = t * cs.wordProd w := by
  induction w generalizing t with
  | nil => exact (List.not_mem_nil ht).elim
  | cons i w ih =>
    simp only [reflectionSequence, List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | ⟨r, hr, rfl⟩
    · refine ⟨w, rfl, ?_⟩
      rw [cs.wordProd_cons]
      simp
    · obtain ⟨v, hv, hp⟩ := ih r hr
      refine ⟨i :: v, by simp; omega, ?_⟩
      simp only [cs.wordProd_cons, hp, mul_assoc, cs.simple_mul_simple_cancel_left]

private theorem signedHom_reflection (cs : CoxeterSystem M W) (t : W)
    (ht : cs.IsReflection t) : (signedHom cs t).left.toAdd t = 1 := by
  classical
  obtain ⟨w, i, rfl⟩ := ht
  let g := signedHom cs w
  let s := cs.simple i
  have hg : g.right = w := signedHom_right cs w
  rw [map_mul, map_mul, map_inv, signedHom_simple]
  change ((g * signedLetter s * g⁻¹).left.toAdd (w * s * w⁻¹)) = 1
  simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
    SemidirectProduct.mul_right, hg, signedLetter]
  rw [signAction_sign, ← MulAut.mul_apply, ← map_mul]
  have hfix : ((w * s) * w⁻¹)⁻¹ * (w * s * w⁻¹) * ((w * s) * w⁻¹) =
      w * s * w⁻¹ := by group
  change (g.left * sign (w * s * w⁻¹) *
    signAction W ((w * s) * w⁻¹) g.left⁻¹).toAdd (w * s * w⁻¹) = 1
  change g.left.toAdd (w * s * w⁻¹) + (if w * s * w⁻¹ = w * s * w⁻¹ then 1 else 0) +
    (-g.left.toAdd (((w * s) * w⁻¹)⁻¹ * (w * s * w⁻¹) * ((w * s) * w⁻¹))) = 1
  rw [if_pos rfl, hfix]
  abel

private theorem inversion_mem (cs : CoxeterSystem M W) (w : List I) (t : W)
    (ht : cs.IsLeftInversion (cs.wordProd w) t) :
    t ∈ reflectionSequence cs w := by
  classical
  by_contra hnot
  obtain ⟨v, hv, hv'⟩ := cs.exists_isReduced (t * cs.wordProd w)
  have hlength : v.length < cs.length (cs.wordProd w) := by
    rw [← hv.eq, ← hv']
    exact ht.2
  have hval : (signedHom cs (cs.wordProd v)).left.toAdd t = 1 := by
    rw [← hv', map_mul]
    change (signedHom cs t).left.toAdd t +
      (signedHom cs (cs.wordProd w)).left.toAdd
        ((signedHom cs t).right⁻¹ * t * (signedHom cs t).right) = 1
    rw [signedHom_right, inv_mul_cancel, one_mul, signedHom_support cs w t hnot, add_zero]
    exact signedHom_reflection cs t ht.1
  by_cases htv : t ∈ reflectionSequence cs v
  · obtain ⟨u, hl, hu⟩ := deletion_of_mem cs v t htv
    rw [← hv', ← mul_assoc, ht.1.mul_self, one_mul] at hu
    have hbound := cs.length_wordProd_le u
    rw [hu] at hbound
    omega
  · rw [signedHom_support cs v t htv] at hval
    exact zero_ne_one hval

end Inversions

section Halving

private abbrev Two := Multiplicative (ZMod 2)

private def flip : Two := Multiplicative.ofAdd 1

private theorem flip_ne_one : flip ≠ 1 := by decide

@[simp] private theorem flip_mul_flip : flip * flip = 1 := by decide

@[simp] private theorem flip_inv : flip⁻¹ = flip :=
  (eq_inv_of_mul_eq_one_right flip_mul_flip).symm

private theorem one_or_flip (q : Two) : q = 1 ∨ q = flip := by
  have h := (show Fin 2 from q.toAdd).isLt
  have hv : (show Fin 2 from q.toAdd).val = 0 ∨ (show Fin 2 from q.toAdd).val = 1 := by omega
  exact hv.imp (fun h => toAdd_injective (Fin.ext h))
    (fun h => toAdd_injective (Fin.ext h))

private def byFlip {G : Type*} [Group G] (x : G) (hx : x * x = 1) : Two →* G where
  toFun q := if q = 1 then 1 else x
  map_one' := if_pos rfl
  map_mul' q r := by
    rcases one_or_flip q with rfl | rfl <;> rcases one_or_flip r with rfl | rfl <;>
      simp [flip_ne_one, hx]

@[simp] private theorem byFlip_flip {G : Type*} [Group G] (x : G) (hx : x * x = 1) :
    byFlip x hx flip = x := by
  change (if flip = 1 then 1 else x) = x
  exact if_neg flip_ne_one

private def twin {I : Type*} [DecidableEq I] (a : I) : Equiv.Perm (Option I) :=
  Equiv.swap none (some a)

@[simp] private theorem twin_none {I : Type*} [DecidableEq I] (a : I) :
    twin a none = some a := Equiv.swap_apply_left _ _

@[simp] private theorem twin_some_self {I : Type*} [DecidableEq I] (a : I) :
    twin a (some a) = none := Equiv.swap_apply_right _ _

private theorem twin_some {I : Type*} [DecidableEq I] {a i : I} (h : i ≠ a) :
    twin a (some i) = some i := Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using h)

private theorem twin_involutive {I : Type*} [DecidableEq I] (a : I) :
    Involutive (twin a) := (Equiv.swap none (some a)).symm_apply_apply

private theorem twin_preserves {I : Type*} [DecidableEq I] (M : CoxeterMatrix (Option I))
    (a : I) (k : ℕ) (hk : k ≠ 1) (i j : Option I) :
    half M a k hk (twin a i) (twin a j) = half M a k hk i j := by
  cases i with
  | none =>
    cases j with
    | none => simp
    | some j =>
      by_cases hj : j = a
      · subst j
        simp [half]
      · simp [half, twin_some hj, hj]
  | some i =>
    cases j with
    | none =>
      by_cases hi : i = a
      · subst i
        simp [half]
      · simp [half, twin_some hi, hi, M.symmetric (some i) (some a)]
    | some j =>
      by_cases hi : i = a
      · subst i
        by_cases hj : j = a
        · subst j
          simp
        · simp [half, twin_some hj, hj]
      · by_cases hj : j = a
        · subst j
          simp [half, twin_some hi, hi, M.symmetric (some i) (some a)]
        · simp [twin_some hi, twin_some hj]

variable {I : Type*} [DecidableEq I] (M : CoxeterMatrix (Option I))
  (a : I) (k : ℕ) (hk : k ≠ 1)

private def twinHom : (half M a k hk).Group →* (half M a k hk).Group :=
  (half M a k hk).toCoxeterSystem.lift ⟨fun i => (half M a k hk).toCoxeterSystem.simple (twin a i), fun i j => by
    rw [← twin_preserves M a k hk i j]
    exact (half M a k hk).toCoxeterSystem.simple_mul_simple_pow _ _⟩

@[simp] private theorem twinHom_simple (i : Option I) :
    twinHom M a k hk ((half M a k hk).toCoxeterSystem.simple i) = (half M a k hk).toCoxeterSystem.simple (twin a i) := (half M a k hk).toCoxeterSystem.lift_apply_simple _ _

private theorem twinHom_sq : (twinHom M a k hk).comp (twinHom M a k hk) =
    MonoidHom.id _ := by
  apply (half M a k hk).toCoxeterSystem.ext_simple
  intro i
  change twinHom M a k hk (twinHom M a k hk ((half M a k hk).toCoxeterSystem.simple i)) = _
  rw [twinHom_simple, twinHom_simple, twin_involutive a i]
  rfl

private def twinAut : MulAut (half M a k hk).Group :=
  { twinHom M a k hk with
    invFun := twinHom M a k hk
    left_inv := DFunLike.congr_fun (twinHom_sq M a k hk)
    right_inv := DFunLike.congr_fun (twinHom_sq M a k hk) }

@[simp] private theorem twinAut_simple (i : Option I) :
    twinAut M a k hk ((half M a k hk).toCoxeterSystem.simple i) = (half M a k hk).toCoxeterSystem.simple (twin a i) := twinHom_simple M a k hk i

private theorem twinAut_mul_self : twinAut M a k hk * twinAut M a k hk = 1 := by
  ext x
  exact DFunLike.congr_fun (twinHom_sq M a k hk) x

private def twinAction : Two →* MulAut (half M a k hk).Group :=
  byFlip (twinAut M a k hk) (twinAut_mul_self M a k hk)

@[simp] private theorem twinAction_flip :
    twinAction M a k hk flip = twinAut M a k hk := byFlip_flip _ _

private def intoSemidirect : Option I → (SemidirectProduct (half M a k hk).Group Two (twinAction M a k hk))
  | none => SemidirectProduct.inr flip
  | some i => SemidirectProduct.inl ((half M a k hk).toCoxeterSystem.simple (some i))

private theorem commute_of_square {G : Type*} [Group G] {x y : G}
    (hx : x * x = 1) (hy : y * y = 1) (h : (x * y) ^ 2 = 1) : Commute x y := by
  show x * y = y * x
  calc
    x * y = (x * y)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [pow_two] using h)
    _ = y * x := by rw [mul_inv_rev, ← eq_inv_of_mul_eq_one_right hx,
      ← eq_inv_of_mul_eq_one_right hy]

omit [DecidableEq I] in
private theorem commute_simple (i : I) (h : M none (some i) = 2) :
    Commute (M.toCoxeterSystem.simple none) (M.toCoxeterSystem.simple (some i)) := by
  have hp := M.toCoxeterSystem.simple_mul_simple_pow none (some i)
  rw [h] at hp
  exact commute_of_square (M.toCoxeterSystem.simple_mul_simple_self _)
    (M.toCoxeterSystem.simple_mul_simple_self _) hp

private theorem rev_pow_eq_one {G : Type*} [Group G] (x y : G) (n : ℕ)
    (h : (x * y) ^ n = 1) : (y * x) ^ n = 1 := by
  have hconj : y * (x * y) * y⁻¹ = y * x := by group
  rw [← hconj, conj_pow, h]
  simp

variable (hm : M none (some a) = 2 * k)
  (hc : ∀ i, i ≠ a → M none (some i) = 2)

include hm hc in
private theorem liftable_into : M.IsLiftable (intoSemidirect M a k hk) := by
  have hpair (i : I) :
      (intoSemidirect M a k hk none * intoSemidirect M a k hk (some i)) ^ 2 =
        SemidirectProduct.inl ((half M a k hk).toCoxeterSystem.simple (twin a (some i)) * (half M a k hk).toCoxeterSystem.simple (some i)) := by
    rw [pow_two]
    apply SemidirectProduct.ext
    · change ((1 : (half M a k hk).Group) * twinAction M a k hk flip ((half M a k hk).toCoxeterSystem.simple (some i))) *
        twinAction M a k hk (flip * 1)
          ((1 : (half M a k hk).Group) * twinAction M a k hk flip ((half M a k hk).toCoxeterSystem.simple (some i))) = _
      simp only [one_mul, mul_one, twinAction_flip, twinAut_simple,
        SemidirectProduct.left_inl]
      rw [twin_involutive a (some i)]
    · change (flip * 1) * (flip * 1) = 1
      simp
  have hpairs (i : I) :
      (intoSemidirect M a k hk none * intoSemidirect M a k hk (some i)) ^
        M none (some i) = 1 := by
    by_cases hi : i = a
    · subst i
      rw [hm, pow_mul, hpair, twin_some_self]
      have hN := (half M a k hk).toCoxeterSystem.simple_mul_simple_pow none (some a)
      change ((half M a k hk).toCoxeterSystem.simple none * (half M a k hk).toCoxeterSystem.simple (some a)) ^ (if a = a then k else M (some a) (some a)) = 1 at hN
      simp only [if_true] at hN
      rw [← map_pow, hN, map_one]
    · rw [hc i hi, hpair, twin_some hi, (half M a k hk).toCoxeterSystem.simple_mul_simple_self, map_one]
  intro i j
  cases i with
  | none =>
    cases j with
    | none =>
      simp only [M.diagonal, pow_one]
      change SemidirectProduct.inr (φ := twinAction M a k hk) flip *
        SemidirectProduct.inr flip = 1
      rw [← map_mul, flip_mul_flip, map_one]
    | some j => exact hpairs j
  | some i =>
    cases j with
    | none =>
      rw [M.symmetric (some i) none]
      exact rev_pow_eq_one _ _ _ (hpairs i)
    | some j =>
      change (SemidirectProduct.inl (φ := twinAction M a k hk) ((half M a k hk).toCoxeterSystem.simple (some i)) *
        SemidirectProduct.inl ((half M a k hk).toCoxeterSystem.simple (some j))) ^ M (some i) (some j) = 1
      rw [← map_mul, ← map_pow]
      exact congrArg SemidirectProduct.inl ((half M a k hk).toCoxeterSystem.simple_mul_simple_pow _ _)

private def toSemidirect : M.Group →* (SemidirectProduct (half M a k hk).Group Two (twinAction M a k hk)) :=
  M.toCoxeterSystem.lift ⟨intoSemidirect M a k hk, liftable_into M a k hk hm hc⟩

@[simp] private theorem toSemidirect_simple (i : Option I) :
    toSemidirect M a k hk hm hc (M.toCoxeterSystem.simple i) = intoSemidirect M a k hk i :=
  M.toCoxeterSystem.lift_apply_simple _ _

private def halvedLetter : Option I → M.Group
  | none => M.toCoxeterSystem.simple none * M.toCoxeterSystem.simple (some a) * M.toCoxeterSystem.simple none
  | some i => M.toCoxeterSystem.simple (some i)

omit [DecidableEq I] in
private theorem halvedLetter_reflection (i : Option I) :
    M.toCoxeterSystem.IsReflection (halvedLetter M a i) := by
  cases i with
  | none => exact ⟨M.toCoxeterSystem.simple none, some a, by rw [M.toCoxeterSystem.inv_simple]; rfl⟩
  | some i => exact M.toCoxeterSystem.isReflection_simple (some i)

include hm hc in
private theorem liftable_halved : (half M a k hk).IsLiftable (halvedLetter M a) := by
  have hpairs (i : I) :
      (halvedLetter M a none * halvedLetter M a (some i)) ^ (half M a k hk) none (some i) = 1 := by
    by_cases hi : i = a
    · subst i
      change (M.toCoxeterSystem.simple none * M.toCoxeterSystem.simple (some a) * M.toCoxeterSystem.simple none * M.toCoxeterSystem.simple (some a)) ^
        (if a = a then k else M (some a) (some a)) = 1
      simp only [if_true]
      rw [mul_assoc (M.toCoxeterSystem.simple none * M.toCoxeterSystem.simple (some a)), ← pow_two, ← pow_mul, ← hm]
      exact M.toCoxeterSystem.simple_mul_simple_pow _ _
    · have he := (commute_simple M i (hc i hi)).eq
      change (M.toCoxeterSystem.simple none * M.toCoxeterSystem.simple (some a) * M.toCoxeterSystem.simple none * M.toCoxeterSystem.simple (some i)) ^
        (if i = a then k else M (some a) (some i)) = 1
      rw [if_neg hi, mul_assoc (M.toCoxeterSystem.simple none * M.toCoxeterSystem.simple (some a)), he, ← mul_assoc,
        mul_assoc (M.toCoxeterSystem.simple none) (M.toCoxeterSystem.simple (some a))]
      have he' : M.toCoxeterSystem.simple none =
          (M.toCoxeterSystem.simple none)⁻¹ := (M.toCoxeterSystem.inv_simple none).symm
      nth_rw 2 [he']
      rw [conj_pow, M.toCoxeterSystem.simple_mul_simple_pow, mul_one, mul_inv_cancel]
  intro i j
  cases i with
  | none =>
    cases j with
    | none =>
      rw [(half M a k hk).diagonal, pow_one]
      exact (halvedLetter_reflection M a none).mul_self
    | some j => exact hpairs j
  | some i =>
    cases j with
    | none =>
      rw [(half M a k hk).symmetric (some i) none]
      exact rev_pow_eq_one _ _ _ (hpairs i)
    | some j => exact M.toCoxeterSystem.simple_mul_simple_pow _ _

private def embedHalf : (half M a k hk).Group →* M.Group :=
  (half M a k hk).toCoxeterSystem.lift ⟨halvedLetter M a, liftable_halved M a k hk hm hc⟩

@[simp] private theorem embedHalf_simple (i : Option I) :
    embedHalf M a k hk hm hc ((half M a k hk).toCoxeterSystem.simple i) = halvedLetter M a i :=
  (half M a k hk).toCoxeterSystem.lift_apply_simple _ _

private theorem semidirect_embed :
    (toSemidirect M a k hk hm hc).comp (embedHalf M a k hk hm hc) =
      SemidirectProduct.inl := by
  apply (half M a k hk).toCoxeterSystem.ext_simple
  intro i
  cases i with
  | none =>
    simp only [MonoidHom.comp_apply, embedHalf_simple, halvedLetter, map_mul, toSemidirect_simple,
      intoSemidirect]
    nth_rw 2 [← flip_inv]
    rw [← SemidirectProduct.inl_aut, twinAction_flip, twinAut_simple, twin_some_self]
  | some i =>
    simp only [MonoidHom.comp_apply, embedHalf_simple, halvedLetter, toSemidirect_simple,
      intoSemidirect]

private theorem embedHalf_injective : Injective (embedHalf M a k hk hm hc) := by
  intro x y h
  apply (SemidirectProduct.inl_injective (φ := twinAction M a k hk))
  have hh := DFunLike.congr_fun (semidirect_embed M a k hk hm hc)
  exact (hh x).symm.trans ((congrArg (toSemidirect M a k hk hm hc) h).trans (hh y))

private def leafParity : M.Group →* Two :=
  (SemidirectProduct.rightHom (φ := twinAction M a k hk)).comp (toSemidirect M a k hk hm hc)

@[simp] private theorem leafParity_none : leafParity M a k hk hm hc (M.toCoxeterSystem.simple none) = flip := by
  simp only [leafParity, MonoidHom.comp_apply, toSemidirect_simple, intoSemidirect,
    SemidirectProduct.rightHom_eq_right, SemidirectProduct.right_inr]

@[simp] private theorem leafParity_some (i : I) : leafParity M a k hk hm hc (M.toCoxeterSystem.simple (some i)) = 1 := by
  simp only [leafParity, MonoidHom.comp_apply, toSemidirect_simple, intoSemidirect,
    SemidirectProduct.rightHom_eq_right, SemidirectProduct.right_inl]

private theorem range_parity_one {x : M.Group} (h : x ∈ (embedHalf M a k hk hm hc).range) :
    leafParity M a k hk hm hc x = 1 := by
  obtain ⟨z, rfl⟩ := h
  change (SemidirectProduct.rightHom (φ := twinAction M a k hk))
    (((toSemidirect M a k hk hm hc).comp (embedHalf M a k hk hm hc)) z) = 1
  rw [semidirect_embed, SemidirectProduct.rightHom_inl]


private theorem halvedLetter_mem (i : Option I) :
    halvedLetter M a i ∈ (embedHalf M a k hk hm hc).range :=
  ⟨(half M a k hk).toCoxeterSystem.simple i, embedHalf_simple M a k hk hm hc i⟩

private theorem halvedLetter_canonical (i : Option I) :
    halvedLetter M a i ∈ canonical M (embedHalf M a k hk hm hc).range := by
  refine ⟨halvedLetter_mem M a k hk hm hc i, halvedLetter_reflection M a i, ?_⟩
  intro t ht hinv
  cases i with
  | some i =>
    change M.toCoxeterSystem.IsLeftInversion (M.toCoxeterSystem.simple (some i)) t at hinv
    have hlt := hinv.2
    rw [M.toCoxeterSystem.length_simple] at hlt
    exact eq_inv_of_mul_eq_one_left (M.toCoxeterSystem.length_eq_zero_iff.mp
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt))) |>.trans
      (M.toCoxeterSystem.inv_simple _)
  | none =>
    have hmem := inversion_mem M.toCoxeterSystem [none, some a, none] t
      (by simpa [CoxeterSystem.wordProd_cons, halvedLetter, mul_assoc] using hinv)
    simp only [reflectionSequence, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h
    · have hp := range_parity_one M a k hk hm hc ht
      rw [h, leafParity_none] at hp
      exact (flip_ne_one hp).elim
    · exact h
    · have hp := range_parity_one M a k hk hm hc ht
      rw [h] at hp
      simp only [map_mul, leafParity_none, leafParity_some, one_mul, mul_one,
        flip_mul_flip] at hp
      exact (flip_ne_one hp).elim

private theorem canonical_is_halvedLetter {r : M.Group}
    (hr : r ∈ canonical M (embedHalf M a k hk hm hc).range) :
    ∃ i, halvedLetter M a i = r := by
  obtain ⟨w, hw, hprod⟩ := M.toCoxeterSystem.exists_isReduced r
  have htest (i : Option I) (v : List (Option I))
      (hv : halvedLetter M a i * r = M.toCoxeterSystem.wordProd v)
      (hl : v.length < w.length) : halvedLetter M a i = r := by
    apply hr.2.2 _ (halvedLetter_mem M a k hk hm hc i)
    refine ⟨halvedLetter_reflection M a i, ?_⟩
    rw [hv, hprod, hw.eq]
    exact (M.toCoxeterSystem.length_wordProd_le v).trans_lt hl
  cases w with
  | nil =>
    have hodd := hr.2.1.odd_length
    rw [hprod, hw.eq] at hodd
    simp at hodd
  | cons first rest =>
    cases first with
    | some i =>
      refine ⟨some i, htest _ rest ?_ (by simp)⟩
      rw [hprod, M.toCoxeterSystem.wordProd_cons]
      exact M.toCoxeterSystem.simple_mul_simple_cancel_left _
    | none =>
      cases rest with
      | nil =>
        have hp := range_parity_one M a k hk hm hc hr.1
        rw [hprod, M.toCoxeterSystem.wordProd_singleton, leafParity_none] at hp
        exact (flip_ne_one hp).elim
      | cons next rest =>
        cases next with
        | none =>
          have hs : r = M.toCoxeterSystem.wordProd rest := by
            rw [hprod, M.toCoxeterSystem.wordProd_cons, M.toCoxeterSystem.wordProd_cons,
              M.toCoxeterSystem.simple_mul_simple_cancel_left]
          have hb := M.toCoxeterSystem.length_wordProd_le rest
          rw [← hs, hprod, hw.eq] at hb
          simp at hb
        | some j =>
          by_cases hj : j = a
          · subst j
            refine ⟨none, htest _ (none :: rest) ?_ (by simp)⟩
            rw [hprod]
            simp only [CoxeterSystem.wordProd_cons, halvedLetter, mul_assoc,
              M.toCoxeterSystem.simple_mul_simple_cancel_left]
          · refine ⟨some j, htest _ (none :: rest) ?_ (by simp)⟩
            have hh := (commute_simple M j (hc j hj)).eq.symm
            rw [hprod]
            simp only [CoxeterSystem.wordProd_cons, halvedLetter, ← mul_assoc, hh,
              M.toCoxeterSystem.simple_mul_simple_cancel_right]

include hm hc in
private theorem halving :
    HasReflectionSubgroup M (half M a k hk) := by
  let H := (embedHalf M a k hk hm hc).range
  let e : (half M a k hk).Group ≃* H := MonoidHom.ofInjective (embedHalf_injective M a k hk hm hc)
  have hs (i : Option I) : (e ((half M a k hk).simple i) : M.Group) = halvedLetter M a i :=
    embedHalf_simple M a k hk hm hc i
  refine ⟨H, e, ?_, generated_by_reflections M (half M a k hk) H e ?_⟩
  · ext r
    constructor
    · rintro ⟨i, rfl⟩
      change (e ((half M a k hk).simple i) : M.Group) ∈ canonical M H
      rw [hs i]
      exact halvedLetter_canonical M a k hk hm hc i
    · intro hr
      obtain ⟨i, hi⟩ := canonical_is_halvedLetter M a k hk hm hc hr
      exact ⟨i, (hs i).trans hi⟩
  · intro i
    rw [hs]
    exact halvedLetter_reflection M a i

end Halving

private theorem typeB_leaf (n : ℕ) (j : Fin (n + 1)) :
    typeB n none (some j) = if j = Fin.last n then 4 else 2 := by
  have hj := j.isLt
  simp only [typeB, CoxeterMatrix.reindex_apply,
    finSuccEquivLast_symm_none, finSuccEquivLast_symm_some, CoxeterMatrix.B, Matrix.of_apply,
    Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
  split <;> try omega
  split <;> rename_i h
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega), if_neg (by omega)]

private theorem typeB_ordinary (n : ℕ) (i j : Fin (n + 1)) :
    typeB n (some i) (some j) = CoxeterMatrix.A (n + 1) i j := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [typeB, CoxeterMatrix.reindex_apply, finSuccEquivLast_symm_some,
    CoxeterMatrix.B, CoxeterMatrix.A, Matrix.of_apply,
    Fin.ext_iff, Fin.val_castSucc]
  split
  · rfl
  · rw [if_neg (by omega)]

private theorem typeD_is_half (n : ℕ) :
    half (typeB n) (Fin.last n) 2 (by decide) = typeD n := by
  apply CoxeterMatrix.ext
  ext i j
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      change (if j = Fin.last n then 2 else typeB n (some (Fin.last n)) (some j)) =
        (if j.val + 1 = n then 3 else 2)
      rw [typeB_ordinary]
      have hj := j.isLt
      simp only [CoxeterMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_last]
      split <;> rename_i h
      · rw [if_neg (by omega)]
      · have hrev : ¬ n + 1 = j.val := by omega
        have hne : ¬ n = j.val := fun h' => h h'.symm
        simp only [if_neg hne, hrev, or_false]
  | some i =>
    cases j with
    | none =>
      change (if i = Fin.last n then 2 else typeB n (some (Fin.last n)) (some i)) =
        (if i.val + 1 = n then 3 else 2)
      rw [typeB_ordinary]
      have hi := i.isLt
      simp only [CoxeterMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_last]
      split <;> rename_i h
      · rw [if_neg (by omega)]
      · have hrev : ¬ n + 1 = i.val := by omega
        have hne : ¬ n = i.val := fun h' => h h'.symm
        simp only [if_neg hne, hrev, or_false]
    | some j => exact typeB_ordinary n i j

private theorem D_in_B (n : ℕ) : HasReflectionSubgroup (typeB n) (typeD n) := by
  rw [← typeD_is_half]
  apply halving
  · rw [typeB_leaf, if_pos rfl]
  · intro i hi
    rw [typeB_leaf, if_neg hi]

end OMA.S_mo_350656

theorem OMA.solution : type_of% @OMA.S_mo_350656.main := by
  exact ⟨fun _ _ => OMA.S_mo_350656.word_recognition,
    fun _ _ => OMA.S_mo_350656.halving, OMA.S_mo_350656.D_in_B⟩
