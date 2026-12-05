import OMAStatements.S_mo_259890

namespace OMA.P_mo_259890

universe u_k u_V

/-! ## Section 1: Reduction of `FreeLieAlgVec k V` to `FreeLieAlgebra k (Fin d)` -/

private noncomputable def freeLiePiece (k : Type u_k) (X : Type*) [Field k] :
    ℕ → Submodule k (FreeLieAlgebra k X)
  | 0 => ⊥
  | 1 => Submodule.span k (Set.range (FreeLieAlgebra.of k))
  | n + 2 => Submodule.span k
      { z | ∃ x ∈ freeLiePiece k X 1, ∃ y ∈ freeLiePiece k X (n + 1), z = ⁅x, y⁆ }

private lemma freeLiePiece_bracket_mem {k : Type u_k} {X : Type*} [Field k] :
    ∀ i j : ℕ, ∀ x ∈ freeLiePiece k X i, ∀ y ∈ freeLiePiece k X j,
      ⁅x, y⁆ ∈ freeLiePiece k X (i + j)
  | 0, _, x, hx, _, _ => by
      simp only [freeLiePiece, Submodule.mem_bot] at hx
      subst hx
      simp
  | _, 0, _, _, y, hy => by
      simp only [freeLiePiece, Submodule.mem_bot] at hy
      subst hy
      simp
  | 1, j + 1, x, hx, y, hy => by
      rw [Nat.add_comm 1 (j + 1)]
      rw [freeLiePiece]
      exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
  | i + 2, j + 1, x, hx, y, hy => by
      rw [freeLiePiece] at hx
      refine Submodule.span_induction
        (p := fun x _ => ⁅x, y⁆ ∈ freeLiePiece k X (i + 2 + (j + 1)))
        ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        have hj : ⁅⁅a, b⁆, y⁆ = ⁅a, ⁅b, y⁆⁆ - ⁅b, ⁅a, y⁆⁆ := by
          have h := leibniz_lie a b y
          exact eq_sub_of_add_eq h.symm
        rw [hj]
        refine Submodule.sub_mem _ ?_ ?_
        · have hby : ⁅b, y⁆ ∈ freeLiePiece k X (i + 1 + (j + 1)) :=
            freeLiePiece_bracket_mem (i + 1) (j + 1) b hb y hy
          have h1 : i + 2 + (j + 1) = 1 + (i + 1 + (j + 1)) := by omega
          rw [h1]
          exact freeLiePiece_bracket_mem 1 (i + 1 + (j + 1)) a ha ⁅b, y⁆ hby
        · have hay : ⁅a, y⁆ ∈ freeLiePiece k X (1 + (j + 1)) :=
            freeLiePiece_bracket_mem 1 (j + 1) a ha y hy
          have h2 : i + 2 + (j + 1) = (i + 1) + (1 + (j + 1)) := by omega
          rw [h2]
          exact freeLiePiece_bracket_mem (i + 1) (1 + (j + 1)) b hb ⁅a, y⁆ hay
      · simp
      · intro a b _ _ ha hb
        rw [add_lie]
        exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        rw [smul_lie]
        exact Submodule.smul_mem _ c ha

private lemma iSup_freeLiePiece_eq_top {k : Type u_k} {X : Type*} [Field k] :
    ⨆ n, freeLiePiece k X n = ⊤ := by
  let S : Submodule k (FreeLieAlgebra k X) := ⨆ n, freeLiePiece k X n
  have hclosed : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ S := by
    have h1 : ∀ i, ∀ x ∈ freeLiePiece k X i, ∀ y ∈ S, ⁅x, y⁆ ∈ S := by
      intro i x hx
      let M₁ : Submodule k (FreeLieAlgebra k X) :=
        { carrier := { y | ⁅x, y⁆ ∈ S }
          zero_mem' := by simp
          add_mem' := fun {a b} ha hb => by
            change ⁅x, a + b⁆ ∈ S
            rw [lie_add]
            exact S.add_mem ha hb
          smul_mem' := fun c a ha => by
            change ⁅x, c • a⁆ ∈ S
            rw [lie_smul]
            exact S.smul_mem c ha }
      have hM₁ : S ≤ M₁ := by
        refine iSup_le fun j y hy => ?_
        change ⁅x, y⁆ ∈ S
        exact Submodule.mem_iSup_of_mem (i + j) (freeLiePiece_bracket_mem i j x hx y hy)
      exact fun y hy => hM₁ hy
    let M₂ : Submodule k (FreeLieAlgebra k X) :=
      { carrier := { x | ∀ y ∈ S, ⁅x, y⁆ ∈ S }
        zero_mem' := fun _ _ => by simp
        add_mem' := fun {a b} ha hb y hy => by
          rw [add_lie]
          exact S.add_mem (ha y hy) (hb y hy)
        smul_mem' := fun c a ha y hy => by
          rw [smul_lie]
          exact S.smul_mem c (ha y hy) }
    have hM₂ : S ≤ M₂ := iSup_le h1
    exact fun x hx y hy => hM₂ hx y hy
  let L : LieSubalgebra k (FreeLieAlgebra k X) :=
    { S with lie_mem' := fun {x y} hx hy => hclosed x hx y hy }
  have hof : ∀ a : X, FreeLieAlgebra.of k a ∈ L := fun a =>
    Submodule.mem_iSup_of_mem 1 (by rw [freeLiePiece]; exact Submodule.subset_span ⟨a, rfl⟩)
  let f : FreeLieAlgebra k X →ₗ⁅k⁆ L := FreeLieAlgebra.lift k fun a => ⟨FreeLieAlgebra.of k a, hof a⟩
  have hcomp : L.incl.comp f = LieHom.id := by
    apply FreeLieAlgebra.hom_ext
    intro a
    simp [f]
  rw [eq_top_iff]
  intro z _
  have hz := LieHom.congr_fun hcomp z
  simp only [LieHom.comp_apply, LieHom.id_apply] at hz
  rw [← hz]
  exact (f z).2

private noncomputable def freeLieAlgVecEquiv (k : Type u_k) (V : Type u_V)
    [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] :
    OMA.S_mo_259890.FreeLieAlgVec k V ≃ₗ⁅k⁆ FreeLieAlgebra k (Fin (Module.finrank k V)) :=
  let b := Module.finBasis k V
  let ψ : FreeLieAlgebra k V →ₗ⁅k⁆ FreeLieAlgebra k (Fin (Module.finrank k V)) :=
    FreeLieAlgebra.lift k fun v => ∑ i, b.repr v i • FreeLieAlgebra.of k i
  have hker : (OMA.S_mo_259890.linearRelIdeal k V).toSubmodule ≤ LinearMap.ker ψ.toLinearMap := by
    have hker_lie : OMA.S_mo_259890.linearRelIdeal k V ≤ ψ.ker := by
      rw [OMA.S_mo_259890.linearRelIdeal, LieSubmodule.lieSpan_le]
      rintro x (⟨u, v, rfl⟩ | ⟨c, v, rfl⟩)
      · change _ ∈ ψ.ker
        rw [LieHom.mem_ker]
        simp only [map_sub, ψ, FreeLieAlgebra.lift_of_apply, map_add, Finsupp.coe_add, Pi.add_apply,
          add_smul, Finset.sum_add_distrib]
        abel
      · change _ ∈ ψ.ker
        rw [LieHom.mem_ker]
        simp only [map_sub, map_smul, ψ, FreeLieAlgebra.lift_of_apply, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, sub_self]
    exact fun x hx => LinearMap.mem_ker.mpr (LieHom.mem_ker.mp (hker_lie hx))
  let toFreeLM : OMA.S_mo_259890.FreeLieAlgVec k V →ₗ[k] FreeLieAlgebra k (Fin (Module.finrank k V)) :=
    (OMA.S_mo_259890.linearRelIdeal k V).toSubmodule.liftQ ψ.toLinearMap hker
  let toFree : OMA.S_mo_259890.FreeLieAlgVec k V →ₗ⁅k⁆ FreeLieAlgebra k (Fin (Module.finrank k V)) :=
    { toFreeLM with
      map_lie' := fun {x y} => by
        induction x using Submodule.Quotient.induction_on with | H x'
        induction y using Submodule.Quotient.induction_on with | H y'
        change toFreeLM ⁅LieSubmodule.Quotient.mk x', LieSubmodule.Quotient.mk y'⁆ =
          ⁅toFreeLM (LieSubmodule.Quotient.mk x'), toFreeLM (LieSubmodule.Quotient.mk y')⁆
        rw [← LieSubmodule.Quotient.mk_bracket]
        change ψ ⁅x', y'⁆ = ⁅ψ x', ψ y'⁆
        exact ψ.map_lie x' y' }
  let fromFree : FreeLieAlgebra k (Fin (Module.finrank k V)) →ₗ⁅k⁆ OMA.S_mo_259890.FreeLieAlgVec k V :=
    FreeLieAlgebra.lift k fun i => OMA.S_mo_259890.ofVec k V (b i)
  let mkHom : FreeLieAlgebra k V →ₗ⁅k⁆ OMA.S_mo_259890.FreeLieAlgVec k V :=
    { (OMA.S_mo_259890.linearRelIdeal k V).toSubmodule.mkQ with
      map_lie' := fun {_ _} => rfl }
  have hleft : ∀ x, fromFree (toFree x) = x := by
    have hcomp : fromFree.comp ψ = mkHom := by
      apply FreeLieAlgebra.hom_ext
      intro v
      simp only [LieHom.comp_apply, ψ, FreeLieAlgebra.lift_of_apply, map_sum, map_smul, fromFree]
      simp_rw [← (OMA.S_mo_259890.ofVec k V).map_smul]
      rw [← _root_.map_sum (OMA.S_mo_259890.ofVec k V), Module.Basis.sum_repr]
      rfl
    intro x
    induction x using Submodule.Quotient.induction_on with | H x'
    change fromFree (ψ x') = mkHom x'
    exact LieHom.congr_fun hcomp x'
  have hright : ∀ y, toFree (fromFree y) = y := by
    have hcomp : toFree.comp fromFree = LieHom.id := by
      apply FreeLieAlgebra.hom_ext
      intro i
      simp only [LieHom.comp_apply, LieHom.id_apply, fromFree, FreeLieAlgebra.lift_of_apply]
      change ψ (FreeLieAlgebra.of k (b i)) = FreeLieAlgebra.of k i
      simp [ψ, Module.Basis.repr_self, Finsupp.single_apply]
    exact LieHom.congr_fun hcomp
  { toFree with
    invFun := fromFree
    left_inv := hleft
    right_inv := hright }

private lemma freeLieAlgVecEquiv_apply_mk (k : Type u_k) (V : Type u_V)
    [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (x : FreeLieAlgebra k V) :
    freeLieAlgVecEquiv k V (LieSubmodule.Quotient.mk x) =
      FreeLieAlgebra.lift k
        (fun v => ∑ i, (Module.finBasis k V).repr v i • FreeLieAlgebra.of k i) x :=
  rfl

private lemma freeLieAlgVecEquiv_symm_apply (k : Type u_k) (V : Type u_V)
    [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (y : FreeLieAlgebra k (Fin (Module.finrank k V))) :
    (freeLieAlgVecEquiv k V).symm y =
      FreeLieAlgebra.lift k (fun i => OMA.S_mo_259890.ofVec k V (Module.finBasis k V i)) y :=
  rfl

private lemma freeLieAlgVecEquiv_map_liePiece (k : Type u_k) (V : Type u_V)
    [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] :
    ∀ n : ℕ,
      Submodule.map (freeLieAlgVecEquiv k V : OMA.S_mo_259890.FreeLieAlgVec k V →ₗ[k] _)
        (OMA.S_mo_259890.liePiece k V n) = freeLiePiece k (Fin (Module.finrank k V)) n
  | 0 => by simp [OMA.S_mo_259890.liePiece, freeLiePiece]
  | 1 => by
      rw [OMA.S_mo_259890.liePiece, freeLiePiece]
      apply le_antisymm
      · rw [Submodule.map_le_iff_le_comap, LinearMap.range_le_iff_comap, ← Submodule.comap_comp]
        ext v
        simp only [Submodule.mem_comap, LinearMap.comp_apply, Submodule.mem_top, iff_true]
        change (freeLieAlgVecEquiv k V) (OMA.S_mo_259890.ofVec k V v) ∈
          Submodule.span k (Set.range (FreeLieAlgebra.of k))
        have hv : (freeLieAlgVecEquiv k V) (OMA.S_mo_259890.ofVec k V v) =
            ∑ i, (Module.finBasis k V).repr v i • FreeLieAlgebra.of k i := by
          rw [OMA.S_mo_259890.ofVec]
          exact (freeLieAlgVecEquiv_apply_mk k V (FreeLieAlgebra.of k v)).trans
            (FreeLieAlgebra.lift_of_apply _ v)
        rw [hv]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rw [Submodule.span_le]
        rintro z ⟨i, rfl⟩
        refine ⟨OMA.S_mo_259890.ofVec k V (Module.finBasis k V i), LinearMap.mem_range_self _ _, ?_⟩
        have hsymm : (freeLieAlgVecEquiv k V).symm (FreeLieAlgebra.of k i) =
            OMA.S_mo_259890.ofVec k V (Module.finBasis k V i) :=
          (freeLieAlgVecEquiv_symm_apply k V (FreeLieAlgebra.of k i)).trans
            (FreeLieAlgebra.lift_of_apply _ i)
        rw [← hsymm]
        exact (freeLieAlgVecEquiv k V).apply_symm_apply _
  | n + 2 => by
      have ih := freeLieAlgVecEquiv_map_liePiece k V (n + 1)
      have ih1 := freeLieAlgVecEquiv_map_liePiece k V 1
      rw [OMA.S_mo_259890.liePiece, freeLiePiece, Submodule.map_span]
      congr 1
      ext z
      constructor
      · rintro ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩
        refine ⟨freeLieAlgVecEquiv k V x, ?_, freeLieAlgVecEquiv k V y, ?_, ?_⟩
        · rw [← ih1]; exact Submodule.mem_map_of_mem hx
        · rw [← ih]; exact Submodule.mem_map_of_mem hy
        · exact (freeLieAlgVecEquiv k V).map_lie x y
      · rintro ⟨x', hx', y', hy', rfl⟩
        rw [← ih1] at hx'
        rw [← ih] at hy'
        rcases hx' with ⟨x, hx, rfl⟩
        rcases hy' with ⟨y, hy, rfl⟩
        refine ⟨⁅x, y⁆, ⟨x, hx, y, hy, rfl⟩, (freeLieAlgVecEquiv k V).map_lie x y⟩

/-! ## Section 2: Lexicographic Lyndon Words & Chen–Fox–Lyndon Bijection -/

private lemma lex_nil_lt_cons {α : Type*} [LinearOrder α] (a : α) (l : List α) :
    ([] : List α) < a :: l :=
  (List.lt_iff_lex_lt [] (a :: l)).mpr List.Lex.nil

private lemma lex_append_left {α : Type*} [LinearOrder α] {s t₁ t₂ : List α} (h : t₁ < t₂) :
    s ++ t₁ < s ++ t₂ :=
  (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left (· < ·) ((List.lt_iff_lex_lt _ _).mp h) s)

private lemma lex_append_left_le {α : Type*} [LinearOrder α] {s t₁ t₂ : List α} (h : t₁ ≤ t₂) :
    s ++ t₁ ≤ s ++ t₂ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact (lex_append_left hlt).le

private lemma lex_cancel_left {α : Type*} [LinearOrder α] {s t₁ t₂ : List α}
    (h : s ++ t₁ < s ++ t₂) : t₁ < t₂ := by
  contrapose! h
  exact lex_append_left_le h

private lemma lex_append_right_of_not_prefix {α : Type*} [LinearOrder α] :
    ∀ {u v : List α} (s t : List α), u < v → ¬ u <+: v → u ++ s < v ++ t
  | [], v, _, _, _, hn => (hn List.nil_prefix).elim
  | _ :: _, [], _, _, huv, _ => absurd ((List.lt_iff_lex_lt _ _).mp huv) (fun h => by cases h)
  | a :: u', b :: v', s, t, huv, hn => by
      have hlex : List.Lex (· < ·) (a :: u') (b :: v') := (List.lt_iff_lex_lt _ _).mp huv
      cases hlex with
      | rel hab => exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.rel hab)
      | cons h' =>
          have hn' : ¬ u' <+: v' := fun hp => hn (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
          have hih := lex_append_right_of_not_prefix s t ((List.lt_iff_lex_lt _ _).mpr h') hn'
          exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.cons ((List.lt_iff_lex_lt _ _).mp hih))

private lemma lex_of_prefix {α : Type*} [LinearOrder α] :
    ∀ {u v : List α}, u <+: v → u ≠ v → u < v
  | [], [], _, hne => (hne rfl).elim
  | [], b :: v', _, _ => lex_nil_lt_cons b v'
  | _ :: _, [], hp, _ => by simp at hp
  | a :: u', b :: v', hp, hne => by
      rcases List.cons_prefix_cons.mp hp with ⟨rfl, hp'⟩
      have hne' : u' ≠ v' := fun h => hne (congrArg (a :: ·) h)
      exact (List.lt_iff_lex_lt _ _).mpr
        (List.Lex.cons ((List.lt_iff_lex_lt _ _).mp (lex_of_prefix hp' hne')))

private lemma not_prefix_of_lt_of_length_eq {α : Type*} [LinearOrder α] {u v : List α}
    (hlen : u.length = v.length) (h : u < v) : ¬ u <+: v := fun hp =>
  h.ne (hp.eq_of_length hlen)

private lemma lex_append_mono_eq_len {α : Type*} [LinearOrder α] {u₁ u₂ v₁ v₂ : List α}
    (hlen : u₁.length = u₂.length) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    u₁ ++ v₁ ≤ u₂ ++ v₂ := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · exact lex_append_left_le hv
  · exact (lex_append_right_of_not_prefix v₁ v₂ hlt (not_prefix_of_lt_of_length_eq hlen hlt)).le

private def IsLyndon {α : Type*} [LinearOrder α] (w : List α) : Prop :=
  w ≠ [] ∧ ∀ u v : List α, w = u ++ v → u ≠ [] → v ≠ [] → w < v

private lemma isLyndon_iff_drop {α : Type*} [LinearOrder α] (w : List α) :
    IsLyndon w ↔ w ≠ [] ∧ ∀ i ∈ Finset.Ico 1 w.length, w < w.drop i := by
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun i hi => ?_⟩
    rw [Finset.mem_Ico] at hi
    refine h (w.take i) (w.drop i) (List.take_append_drop i w).symm ?_ ?_
    · intro ht
      have := congrArg List.length ht
      simp [Nat.min_eq_left hi.2.le] at this
      omega
    · intro hd
      have := congrArg List.length hd
      simp at this
      omega
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun u v huv hu hv => ?_⟩
    have h1 : 1 ≤ u.length := List.length_pos_of_ne_nil hu
    have h2 : u.length < w.length := by
      have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv
      have := congrArg List.length huv
      simp at this
      omega
    have hdrop := h u.length (Finset.mem_Ico.mpr ⟨h1, h2⟩)
    rw [huv, List.drop_left] at hdrop
    simpa [← huv] using hdrop

private instance instDecidablePredIsLyndon {α : Type*} [LinearOrder α] :
    DecidablePred (IsLyndon (α := α)) := fun w =>
  decidable_of_iff' _ (isLyndon_iff_drop w)

private lemma isLyndon_singleton {α : Type*} [LinearOrder α] (a : α) : IsLyndon [a] := by
  refine ⟨List.cons_ne_nil _ _, fun u v huv hu hv => ?_⟩
  have := congrArg List.length huv
  have hu0 : 0 < u.length := List.length_pos_of_ne_nil hu
  have hv0 : 0 < v.length := List.length_pos_of_ne_nil hv
  simp at this
  omega

private lemma lyndon_append_lt {α : Type*} [LinearOrder α] {u v : List α}
    (hu : u ≠ []) (hv : IsLyndon v) (huv : u < v) : u ++ v < v := by
  by_cases hp : u <+: v
  · rcases hp with ⟨t, rfl⟩
    have ht : t ≠ [] := by
      rintro rfl
      simp at huv
    exact lex_append_left (hv.2 u t rfl hu ht)
  · simpa using lex_append_right_of_not_prefix v [] huv hp

private lemma isLyndon_append {α : Type*} [LinearOrder α] {u v : List α}
    (hu : IsLyndon u) (hv : IsLyndon v) (huv : u < v) : IsLyndon (u ++ v) := by
  refine ⟨by simp [hu.1], fun x y hxy hx hy => ?_⟩
  rcases List.append_eq_append_iff.mp hxy.symm with ⟨a', hux, rfl⟩ | ⟨a', rfl, hva⟩
  · by_cases ha' : a' = []
    · subst ha'
      simp only [List.nil_append]
      exact lyndon_append_lt hu.1 hv huv
    · have hu_lt : u < a' := hu.2 x a' hux hx ha'
      have ha'_len : a'.length < u.length := by
        have hxpos : 0 < x.length := List.length_pos_of_ne_nil hx
        have hlen := congrArg List.length hux
        rw [List.length_append] at hlen
        omega
      have hnp : ¬ u <+: a' := fun hp => absurd hp.length_le (not_le_of_gt ha'_len)
      exact lex_append_right_of_not_prefix v v hu_lt hnp
  · by_cases ha' : a' = []
    · subst ha'
      simp only [List.nil_append] at hva
      rw [← hva]
      exact lyndon_append_lt hu.1 hv huv
    · have hvy : v < y := hv.2 a' y hva ha' hy
      exact (lyndon_append_lt hu.1 hv huv).trans hvy

private noncomputable def suffixFinset {α : Type*} [LinearOrder α] (w : List α) : Finset (List α) :=
  (Finset.range w.length).image fun i => w.drop i

private lemma mem_suffixFinset {α : Type*} [LinearOrder α] {w s : List α} :
    s ∈ suffixFinset w ↔ s ≠ [] ∧ s <:+ w := by
  simp only [suffixFinset, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨?_, List.drop_suffix i w⟩
    intro hd
    have := congrArg List.length hd
    simp at this
    omega
  · rintro ⟨hs, ⟨u, hu⟩⟩
    refine ⟨u.length, ?_, ?_⟩
    · have hs0 : 0 < s.length := List.length_pos_of_ne_nil hs
      have := congrArg List.length hu
      simp at this
      omega
    · rw [← hu, List.drop_left]

private lemma suffixFinset_nonempty {α : Type*} [LinearOrder α] {w : List α} (hw : w ≠ []) :
    (suffixFinset w).Nonempty :=
  ⟨w, mem_suffixFinset.mpr ⟨hw, List.suffix_rfl⟩⟩

private noncomputable def minSuffix {α : Type*} [LinearOrder α] (w : List α) (hw : w ≠ []) :
    List α :=
  (suffixFinset w).min' (suffixFinset_nonempty hw)

private lemma minSuffix_mem {α : Type*} [LinearOrder α] (w : List α) (hw : w ≠ []) :
    minSuffix w hw ∈ suffixFinset w :=
  Finset.min'_mem _ _

private lemma minSuffix_ne_nil {α : Type*} [LinearOrder α] (w : List α) (hw : w ≠ []) :
    minSuffix w hw ≠ [] :=
  (mem_suffixFinset.mp (minSuffix_mem w hw)).1

private lemma minSuffix_suffix {α : Type*} [LinearOrder α] (w : List α) (hw : w ≠ []) :
    minSuffix w hw <:+ w :=
  (mem_suffixFinset.mp (minSuffix_mem w hw)).2

private lemma minSuffix_le {α : Type*} [LinearOrder α] {w t : List α} (hw : w ≠ [])
    (ht : t ≠ []) (hsuf : t <:+ w) : minSuffix w hw ≤ t :=
  Finset.min'_le _ _ (mem_suffixFinset.mpr ⟨ht, hsuf⟩)

private lemma minSuffix_isLyndon {α : Type*} [LinearOrder α] (w : List α) (hw : w ≠ []) :
    IsLyndon (minSuffix w hw) := by
  refine ⟨minSuffix_ne_nil w hw, fun u v huv hu hv => ?_⟩
  have hvsub : v <:+ minSuffix w hw := ⟨u, huv.symm⟩
  have hvsuf : v <:+ w := hvsub.trans (minSuffix_suffix w hw)
  have hle : minSuffix w hw ≤ v := minSuffix_le hw hv hvsuf
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hu0 : 0 < u.length := List.length_pos_of_ne_nil hu
  have hlen := congrArg List.length huv
  rw [← heq, List.length_append] at hlen
  omega

private noncomputable def properSuffixFinset {α : Type*} [LinearOrder α] (w : List α) :
    Finset (List α) :=
  (Finset.Ico 1 w.length).image fun i => w.drop i

private lemma mem_properSuffixFinset {α : Type*} [LinearOrder α] {w s : List α} :
    s ∈ properSuffixFinset w ↔ s ≠ [] ∧ s <:+ w ∧ s ≠ w := by
  simp only [properSuffixFinset, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨?_, List.drop_suffix i w, ?_⟩
    · intro hd
      have := congrArg List.length hd
      simp at this
      omega
    · intro heq
      have := congrArg List.length heq
      simp at this
      omega
  · rintro ⟨hs, ⟨u, hu⟩, hne⟩
    refine ⟨u.length, ⟨?_, ?_⟩, ?_⟩
    · by_contra h0
      have hu0 : u = [] := List.length_eq_zero_iff.mp (by omega)
      subst hu0
      simp at hu
      exact hne hu
    · have hs0 : 0 < s.length := List.length_pos_of_ne_nil hs
      have := congrArg List.length hu
      simp at this
      omega
    · rw [← hu, List.drop_left]

private lemma properSuffixFinset_nonempty {α : Type*} [LinearOrder α] {w : List α}
    (hlen : 2 ≤ w.length) : (properSuffixFinset w).Nonempty :=
  ⟨w.drop 1, Finset.mem_image.mpr ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩⟩

private noncomputable def splitLyndon {α : Type*} [LinearOrder α] (w : List α)
    (hlen : 2 ≤ w.length) : List α × List α :=
  let v := (properSuffixFinset w).min' (properSuffixFinset_nonempty hlen)
  (w.take (w.length - v.length), v)

private lemma take_sub_append_of_suffix {α : Type*} {v w : List α} (hsuf : v <:+ w) :
    w.take (w.length - v.length) ++ v = w := by
  rcases hsuf with ⟨u, hu⟩
  have hlen : u.length = w.length - v.length := by
    have := congrArg List.length hu
    simp at this
    omega
  rw [← hlen, ← hu, List.take_left]

private lemma splitLyndon_lengths {α : Type*} [LinearOrder α] {w : List α}
    (hlen : 2 ≤ w.length) :
    (splitLyndon w hlen).1 ++ (splitLyndon w hlen).2 = w ∧
      0 < (splitLyndon w hlen).1.length ∧ 0 < (splitLyndon w hlen).2.length ∧
      (splitLyndon w hlen).1.length < w.length ∧ (splitLyndon w hlen).2.length < w.length := by
  let v := (properSuffixFinset w).min' (properSuffixFinset_nonempty hlen)
  have hv_mem : v ∈ properSuffixFinset w := Finset.min'_mem _ _
  rcases mem_properSuffixFinset.mp hv_mem with ⟨hv_ne, hv_suf, hv_new⟩
  have huv_eq : w.take (w.length - v.length) ++ v = w := take_sub_append_of_suffix hv_suf
  have hu_ne : w.take (w.length - v.length) ≠ [] := by
    intro h0
    rw [h0, List.nil_append] at huv_eq
    exact hv_new huv_eq
  have hlen_eq : (w.take (w.length - v.length)).length + v.length = w.length := by
    simpa using congrArg List.length huv_eq
  have h1 : 0 < (w.take (w.length - v.length)).length := List.length_pos_of_ne_nil hu_ne
  have h2 : 0 < v.length := List.length_pos_of_ne_nil hv_ne
  have h3 : (splitLyndon w hlen).1.length < w.length := by
    change (w.take (w.length - v.length)).length < w.length
    omega
  have h4 : (splitLyndon w hlen).2.length < w.length := by
    change v.length < w.length
    omega
  exact ⟨huv_eq, h1, h2, h3, h4⟩

private lemma splitLyndon_spec {α : Type*} [LinearOrder α] {w : List α} (hw : IsLyndon w)
    (hlen : 2 ≤ w.length) :
    let uv := splitLyndon w hlen
    uv.1 ++ uv.2 = w ∧ IsLyndon uv.1 ∧ IsLyndon uv.2 ∧ uv.1 < uv.2 ∧
      ∀ u' v', w = u' ++ v' → u' ≠ [] → v' ≠ [] → uv.2 ≤ v' := by
  let v := (properSuffixFinset w).min' (properSuffixFinset_nonempty hlen)
  let u := w.take (w.length - v.length)
  have hv_mem : v ∈ properSuffixFinset w := Finset.min'_mem _ _
  rcases mem_properSuffixFinset.mp hv_mem with ⟨hv_ne, hv_suf, hv_new⟩
  have huv_eq : u ++ v = w := take_sub_append_of_suffix hv_suf
  have hu_ne : u ≠ [] := by
    intro hu0
    rw [hu0, List.nil_append] at huv_eq
    exact hv_new huv_eq
  have hv_min : ∀ u' v', w = u' ++ v' → u' ≠ [] → v' ≠ [] → v ≤ v' := by
    intro u' v' heq hu' hv'
    refine Finset.min'_le _ _ (mem_properSuffixFinset.mpr ⟨hv', ⟨u', heq.symm⟩, ?_⟩)
    intro hvw
    have hu'0 : 0 < u'.length := List.length_pos_of_ne_nil hu'
    have hlen_w := congrArg List.length heq
    rw [hvw, List.length_append] at hlen_w
    omega
  have hv_lyn : IsLyndon v := by
    refine ⟨hv_ne, fun a b hab ha hb => ?_⟩
    have hle : v ≤ b := hv_min (u ++ a) b (by rw [← huv_eq, hab, List.append_assoc])
      (by simp [hu_ne]) hb
    refine lt_of_le_of_ne hle ?_
    intro heq
    have ha0 : 0 < a.length := List.length_pos_of_ne_nil ha
    have hlen_v := congrArg List.length hab
    rw [← heq, List.length_append] at hlen_v
    omega
  have hwv : w < v := hw.2 u v huv_eq.symm hu_ne hv_ne
  have huv_lt : u < v := by
    by_contra hle
    rw [not_lt] at hle
    rcases eq_or_lt_of_le hle with hvu_eq | hvu
    · exact lt_asymm hwv (lex_of_prefix ⟨u, by rw [← huv_eq, hvu_eq]⟩ hv_new)
    · by_cases hp : v <+: u
      · exact lt_asymm hwv (lex_of_prefix (hp.trans ⟨v, huv_eq⟩) hv_new)
      · have hvw : v < w := by
          simpa [huv_eq] using lex_append_right_of_not_prefix [] v hvu hp
        exact lt_asymm hwv hvw
  have hu_lyn : IsLyndon u := by
    refine ⟨hu_ne, fun x y hxy hx hy => ?_⟩
    have hwyv : w < y ++ v := hw.2 x (y ++ v) (by rw [← huv_eq, hxy, List.append_assoc]) hx
      (by simp [hy])
    by_contra hle
    rw [not_lt] at hle
    have hyu : y < u := by
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hx0 : 0 < x.length := List.length_pos_of_ne_nil hx
      have hlen_u : u.length = x.length + y.length := by
        simpa [List.length_append] using congrArg List.length hxy
      rw [heq] at hlen_u
      omega
    by_cases hp : y <+: u
    · rcases hp with ⟨z, hz⟩
      have hz_ne : z ≠ [] := by
        rintro rfl
        simp at hz
        exact hyu.ne hz
      have h1 : y ++ (z ++ v) < y ++ v := by
        rwa [← huv_eq, ← hz, List.append_assoc] at hwyv
      have h2 : z ++ v < v := lex_cancel_left h1
      have h3 : v ≤ z ++ v := hv_min y (z ++ v) (by rw [← huv_eq, ← hz, List.append_assoc]) hy
        (by simp [hv_ne])
      exact absurd h2 (not_lt_of_ge h3)
    · have h4 : y ++ v < u ++ v := lex_append_right_of_not_prefix v v hyu hp
      rw [huv_eq] at h4
      exact lt_asymm hwyv h4
  exact ⟨huv_eq, hu_lyn, hv_lyn, huv_lt, hv_min⟩

private lemma splitLyndon_of_le_right {α : Type*} [LinearOrder α] {u v : List α}
    (hu : IsLyndon u) (hv : IsLyndon v) (huv : u < v)
    (hcond : u.length = 1 ∨ ∀ (h : 2 ≤ u.length), v ≤ (splitLyndon u h).2) :
    ∃ (h : 2 ≤ (u ++ v).length), splitLyndon (u ++ v) h = (u, v) := by
  have hu0 : 0 < u.length := List.length_pos_of_ne_nil hu.1
  have hv0 : 0 < v.length := List.length_pos_of_ne_nil hv.1
  have hlen : 2 ≤ (u ++ v).length := by simp; omega
  refine ⟨hlen, ?_⟩
  let S := properSuffixFinset (u ++ v)
  let m := S.min' (properSuffixFinset_nonempty hlen)
  have hm_eq : m = v := by
    have hv_mem : v ∈ S := mem_properSuffixFinset.mpr ⟨hv.1, ⟨u, rfl⟩, fun h => by
      have hlu := congrArg List.length h
      rw [List.length_append] at hlu
      omega⟩
    refine le_antisymm (Finset.min'_le _ _ hv_mem) ?_
    rw [Finset.le_min'_iff]
    intro s hs
    rcases mem_properSuffixFinset.mp hs with ⟨hs_ne, ⟨x, hxs⟩, hs_ne_w⟩
    have hx_ne : x ≠ [] := by
      rintro rfl
      simp at hxs
      exact hs_ne_w hxs
    rcases List.append_eq_append_iff.mp hxs.symm with ⟨a', _, rfl⟩ | ⟨a', hux, rfl⟩
    · by_cases ha' : a' = []
      · subst ha'; simp
      · exact (hv.2 a' s rfl ha' hs_ne).le
    · by_cases ha' : a' = []
      · subst ha'; simp
      · rcases hcond with hu1 | hle_u2
        · have hx0 : 0 < x.length := List.length_pos_of_ne_nil hx_ne
          have ha'0 : 0 < a'.length := List.length_pos_of_ne_nil ha'
          have := congrArg List.length hux
          simp at this
          omega
        · have hu2 : 2 ≤ u.length := by
            have hx0 : 0 < x.length := List.length_pos_of_ne_nil hx_ne
            have ha'0 : 0 < a'.length := List.length_pos_of_ne_nil ha'
            have := congrArg List.length hux
            simp at this
            omega
          have hspec := splitLyndon_spec hu hu2
          have hu2_le : (splitLyndon u hu2).2 ≤ a' := hspec.2.2.2.2 x a' hux hx_ne ha'
          have hva' : v ≤ a' := (hle_u2 hu2).trans hu2_le
          rcases eq_or_lt_of_le hva' with rfl | hlt
          · exact (lex_of_prefix ⟨v, rfl⟩ (fun h => by
              have hlen' := congrArg List.length h
              rw [List.length_append] at hlen'
              omega)).le
          · by_cases hp : v <+: a'
            · exact (lex_of_prefix (hp.trans ⟨v, rfl⟩) (fun h => by
                have hlen' := congrArg List.length h
                have := List.length_pos_of_ne_nil ha'
                rw [List.length_append] at hlen'
                omega)).le
            · simpa using (lex_append_right_of_not_prefix [] v hlt hp).le
  change ((u ++ v).take ((u ++ v).length - m.length), m) = (u, v)
  rw [hm_eq]
  simp

private noncomputable def cfl {α : Type*} [LinearOrder α] (w : List α) : List (List α) :=
  if hw : w = [] then []
  else
    let v := minSuffix w hw
    cfl (w.take (w.length - v.length)) ++ [v]
termination_by w.length
decreasing_by
  have hpos : 0 < (minSuffix w hw).length := List.length_pos_of_ne_nil (minSuffix_ne_nil w hw)
  have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
  simp only [List.length_take]
  omega

private lemma cfl_flatten {α : Type*} [LinearOrder α] (w : List α) : (cfl w).flatten = w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
      subst hn
      rw [cfl]
      split_ifs with hw
      · simp [hw]
      · simp only [List.flatten_append, List.flatten_singleton]
        have hpos : 0 < (minSuffix w hw).length :=
          List.length_pos_of_ne_nil (minSuffix_ne_nil w hw)
        have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
        have htake_len : (w.take (w.length - (minSuffix w hw).length)).length < w.length := by
          simp; omega
        rw [ih _ htake_len _ rfl]
        exact take_sub_append_of_suffix (minSuffix_suffix w hw)

private lemma cfl_isLyndon {α : Type*} [LinearOrder α] (w : List α) :
    ∀ x ∈ cfl w, IsLyndon x := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
      subst hn
      rw [cfl]
      split_ifs with hw
      · simp
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · have hpos : 0 < (minSuffix w hw).length :=
            List.length_pos_of_ne_nil (minSuffix_ne_nil w hw)
          have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
          have htake_len : (w.take (w.length - (minSuffix w hw).length)).length < w.length := by
            simp; omega
          exact ih _ htake_len _ rfl x hx
        · exact minSuffix_isLyndon w hw

private lemma cfl_pairwise {α : Type*} [LinearOrder α] (w : List α) :
    (cfl w).Pairwise (· ≥ ·) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
      subst hn
      rw [cfl]
      split_ifs with hw
      · simp
      · have hpos : 0 < (minSuffix w hw).length :=
          List.length_pos_of_ne_nil (minSuffix_ne_nil w hw)
        have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
        let v := minSuffix w hw
        let u := w.take (w.length - v.length)
        have hu_len : u.length < w.length := by simp [u, v]; omega
        have ihu := ih _ hu_len u rfl
        rw [List.pairwise_append]
        refine ⟨ihu, by simp, fun x hx y hy => ?_⟩
        simp only [List.mem_singleton] at hy
        subst hy
        have hcu_ne : cfl u ≠ [] := List.ne_nil_of_mem hx
        let l₀ := (cfl u).dropLast
        let xlast := (cfl u).getLast hcu_ne
        have hsplit : cfl u = l₀ ++ [xlast] := (List.dropLast_append_getLast hcu_ne).symm
        have hx_le_last : v ≤ xlast := by
          have hxlast_lyn : IsLyndon xlast :=
            cfl_isLyndon u xlast (List.getLast_mem hcu_ne)
          have hv_lyn : IsLyndon v := minSuffix_isLyndon w hw
          have hxlast_suf : xlast <:+ u := by
            have := cfl_flatten u
            rw [hsplit, List.flatten_append, List.flatten_singleton] at this
            exact ⟨l₀.flatten, this⟩
          have hsuf_w : xlast ++ v <:+ w := by
            rcases hxlast_suf with ⟨p, hp⟩
            refine ⟨p, ?_⟩
            rw [← List.append_assoc, hp]
            exact take_sub_append_of_suffix (minSuffix_suffix w hw)
          have hmin : v ≤ xlast ++ v := minSuffix_le hw (by simp [hv_lyn.1]) hsuf_w
          by_contra hlt
          rw [not_le] at hlt
          exact absurd (lyndon_append_lt hxlast_lyn.1 hv_lyn hlt) (not_lt_of_ge hmin)
        rw [hsplit] at hx ihu
        rcases List.mem_append.mp hx with hx0 | hxeq
        · have hp := (List.pairwise_append.mp ihu).2.2 x hx0 xlast (List.mem_singleton_self _)
          exact le_trans hx_le_last hp
        · rw [List.mem_singleton] at hxeq
          subst hxeq
          exact hx_le_last

private lemma le_suffix_of_lyndon_list {α : Type*} [LinearOrder α] {v : List α} (hv : IsLyndon v) :
    ∀ l₀ : List (List α), (∀ x ∈ l₀, IsLyndon x) → (∀ x ∈ l₀, v ≤ x) →
      ∀ t : List α, t ≠ [] → t <:+ l₀.flatten ++ v → v ≤ t
  | [], _, _, t, ht, hsuf => by
      simp only [List.flatten_nil, List.nil_append] at hsuf
      rcases hsuf with ⟨p, hp⟩
      by_cases hp0 : p = []
      · subst hp0; simp at hp; rw [hp]
      · exact (hv.2 p t hp.symm hp0 ht).le
  | x :: l₀', hl₀, hge, t, ht, hsuf => by
      simp only [List.flatten_cons, List.append_assoc] at hsuf
      rcases hsuf with ⟨p, hp⟩
      rcases List.append_eq_append_iff.mp hp.symm with ⟨a', hpx, ha't⟩ | ⟨a', hxp, rfl⟩
      · have hsuf' : t <:+ l₀'.flatten ++ v := ⟨a', ha't.symm⟩
        exact le_suffix_of_lyndon_list hv l₀' (fun z hz => hl₀ z (List.mem_cons_of_mem x hz))
          (fun z hz => hge z (List.mem_cons_of_mem x hz)) t ht hsuf'
      · have hx_lyn : IsLyndon x := hl₀ x (List.mem_cons_self)
        have hvx : v ≤ x := hge x (List.mem_cons_self)
        by_cases ha' : a' = []
        · subst ha'
          simp only [List.nil_append]
          exact le_suffix_of_lyndon_list hv l₀' (fun z hz => hl₀ z (List.mem_cons_of_mem x hz))
            (fun z hz => hge z (List.mem_cons_of_mem x hz)) (l₀'.flatten ++ v)
            (by simp [hv.1]) List.suffix_rfl
        · have hxa' : x ≤ a' := by
            by_cases hp0 : p = []
            · subst hp0; simp at hxp; rw [hxp]
            · exact (hx_lyn.2 p a' hxp hp0 ha').le
          have hva' : v ≤ a' := hvx.trans hxa'
          have hne_tail : l₀'.flatten ++ v ≠ [] := by simp [hv.1]
          rcases eq_or_lt_of_le hva' with rfl | hlt
          · exact (lex_of_prefix ⟨l₀'.flatten ++ v, rfl⟩ (by simp [hv.1])).le
          · by_cases hpref : v <+: a'
            · exact (lex_of_prefix (hpref.trans ⟨l₀'.flatten ++ v, rfl⟩) (fun h => by
                have hhl := congrArg List.length h
                have := List.length_pos_of_ne_nil ha'
                rw [List.length_append, List.length_append] at hhl
                omega)).le
            · simpa [List.append_assoc] using (lex_append_right_of_not_prefix [] (l₀'.flatten ++ v) hlt hpref).le

private lemma cfl_unique {α : Type*} [LinearOrder α] (l : List (List α))
    (hl : ∀ x ∈ l, IsLyndon x) (hp : l.Pairwise (· ≥ ·)) : cfl l.flatten = l := by
  induction l using List.reverseRecOn with
  | nil => simp [cfl]
  | append_singleton l₀ v ih =>
      have hv_lyn : IsLyndon v := hl v (by simp)
      have hl₀ : ∀ x ∈ l₀, IsLyndon x := fun x hx => hl x (List.mem_append_left _ hx)
      have hp_split := List.pairwise_append.mp hp
      have hge : ∀ x ∈ l₀, v ≤ x := fun x hx => hp_split.2.2 x hx v (List.mem_singleton_self _)
      have hw : l₀.flatten ++ v ≠ [] := by simp [hv_lyn.1]
      have hmin_eq : minSuffix (l₀.flatten ++ v) hw = v := by
        refine le_antisymm ?_ ?_
        · exact minSuffix_le hw hv_lyn.1 ⟨l₀.flatten, rfl⟩
        · exact le_suffix_of_lyndon_list hv_lyn l₀ hl₀ hge _ (minSuffix_ne_nil _ hw)
            (minSuffix_suffix _ hw)
      have hfl : (l₀ ++ [v]).flatten = l₀.flatten ++ v := by simp
      rw [hfl, cfl, dif_neg hw]
      dsimp only
      rw [hmin_eq]
      have htake : (l₀.flatten ++ v).take ((l₀.flatten ++ v).length - v.length) = l₀.flatten := by
        simp
      rw [htake, ih hl₀ hp_split.1]

private lemma pairwise_ge_eq_of_perm {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hperm, _, _ => absurd hperm.length_eq (by simp)
  | _ :: _, [], hperm, _, _ => absurd hperm.length_eq (by simp)
  | a :: l₁', b :: l₂', hperm, hp₁, hp₂ => by
      have ha_mem : a ∈ b :: l₂' := hperm.subset List.mem_cons_self
      have hb_mem : b ∈ a :: l₁' := hperm.symm.subset List.mem_cons_self
      have hba : a ≤ b := by
        rcases List.mem_cons.mp ha_mem with rfl | ha'
        · exact le_rfl
        · exact (List.pairwise_cons.mp hp₂).1 a ha'
      have hab : b ≤ a := by
        rcases List.mem_cons.mp hb_mem with rfl | hb'
        · exact le_rfl
        · exact (List.pairwise_cons.mp hp₁).1 b hb'
      obtain rfl := le_antisymm hba hab
      congr 1
      exact pairwise_ge_eq_of_perm ((List.perm_cons a).mp hperm)
        (List.pairwise_cons.mp hp₁).2 (List.pairwise_cons.mp hp₂).2

private lemma pairwise_ge_flatMap_replicate {α : Type*} [LinearOrder α] (c : α → ℕ) :
    ∀ l : List α, l.Pairwise (· ≥ ·) →
      (l.flatMap fun x => List.replicate (c x) x).Pairwise (· ≥ ·)
  | [], _ => by simp
  | a :: l', hp => by
      rw [List.flatMap_cons, List.pairwise_append]
      rcases List.pairwise_cons.mp hp with ⟨ha_l', hl'⟩
      refine ⟨?_, pairwise_ge_flatMap_replicate c l' hl', fun x hx y hy => ?_⟩
      · simp only [List.pairwise_replicate]
        exact Or.inr le_rfl
      · rw [List.mem_replicate] at hx
        rw [List.mem_flatMap] at hy
        rcases hy with ⟨z, hz, hyz⟩
        rw [List.mem_replicate] at hyz
        rw [hx.2, hyz.2]
        exact ha_l' z hz

private abbrev LyndonWord (d : ℕ) := { w : List (Fin d) // IsLyndon w }

private def weightedDeg {d : ℕ} (m : LyndonWord d →₀ ℕ) : ℕ :=
  m.sum fun w c => c * w.1.length

private lemma weightedDeg_single {d : ℕ} (w : LyndonWord d) :
    weightedDeg (Finsupp.single w 1) = w.1.length := by
  simp [weightedDeg]

private lemma weightedDeg_add {d : ℕ} (m₁ m₂ : LyndonWord d →₀ ℕ) :
    weightedDeg (m₁ + m₂) = weightedDeg m₁ + weightedDeg m₂ := by
  classical
  simp only [weightedDeg]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

private noncomputable def listToFinsupp {d : ℕ} : List (List (Fin d)) → (LyndonWord d →₀ ℕ)
  | [] => 0
  | x :: l => (if h : IsLyndon x then Finsupp.single ⟨x, h⟩ 1 else 0) + listToFinsupp l

private lemma listToFinsupp_apply {d : ℕ} :
    ∀ (l : List (List (Fin d))), (∀ x ∈ l, IsLyndon x) →
      ∀ y : LyndonWord d, listToFinsupp l y = l.count y.1
  | [], _, y => by simp [listToFinsupp]
  | x :: l', hl, y => by
      have hx : IsLyndon x := hl x List.mem_cons_self
      have hl' := fun z hz => hl z (List.mem_cons_of_mem x hz)
      simp only [listToFinsupp, dif_pos hx, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
        listToFinsupp_apply l' hl' y, List.count_cons]
      by_cases hxy : x = y.1
      · have hxy' : (⟨x, hx⟩ : LyndonWord d) = y := Subtype.ext hxy
        simp [hxy, Nat.add_comm]
      · have hxy' : (⟨x, hx⟩ : LyndonWord d) ≠ y := fun h => hxy (congrArg Subtype.val h)
        simp [hxy, hxy']

private lemma weightedDeg_listToFinsupp {d : ℕ} :
    ∀ (l : List (List (Fin d))), (∀ x ∈ l, IsLyndon x) →
      weightedDeg (listToFinsupp l) = l.flatten.length
  | [], _ => by simp [listToFinsupp, weightedDeg]
  | x :: l', hl => by
      have hx : IsLyndon x := hl x List.mem_cons_self
      have hl' := fun z hz => hl z (List.mem_cons_of_mem x hz)
      simp only [listToFinsupp, dif_pos hx, weightedDeg_add, weightedDeg_single,
        weightedDeg_listToFinsupp l' hl', List.flatten_cons, List.length_append]

private noncomputable def finsuppToList {d : ℕ} (m : LyndonWord d →₀ ℕ) : List (List (Fin d)) :=
  let s : Finset (List (Fin d)) := m.support.image Subtype.val
  (s.sort (· ≥ ·)).flatMap fun w => List.replicate (if h : IsLyndon w then m ⟨w, h⟩ else 0) w

private lemma finsuppToList_isLyndon {d : ℕ} (m : LyndonWord d →₀ ℕ) :
    ∀ x ∈ finsuppToList m, IsLyndon x := by
  intro x hx
  simp only [finsuppToList, List.mem_flatMap, Finset.mem_sort, Finset.mem_image,
    Finsupp.mem_support_iff, List.mem_replicate] at hx
  rcases hx with ⟨w, ⟨⟨y, hy_lyn⟩, _, rfl⟩, _, rfl⟩
  exact hy_lyn

private lemma finsuppToList_pairwise {d : ℕ} (m : LyndonWord d →₀ ℕ) :
    (finsuppToList m).Pairwise (· ≥ ·) :=
  pairwise_ge_flatMap_replicate _ _ (Finset.pairwise_sort _ _)

private lemma count_flatMap_replicate_nodup {α : Type*} [DecidableEq α] (c : α → ℕ) :
    ∀ (l : List α), l.Nodup → ∀ y : α,
      (l.flatMap fun w => List.replicate (c w) w).count y = if y ∈ l then c y else 0
  | [], _, y => by simp
  | a :: l', hnod, y => by
      rcases List.nodup_cons.mp hnod with ⟨ha_not, hl'⟩
      rw [List.flatMap_cons, List.count_append, List.count_replicate,
        count_flatMap_replicate_nodup c l' hl' y]
      by_cases hay : y = a
      · subst hay
        simp [ha_not]
      · simp [hay, Ne.symm hay]

private lemma finsuppToList_count {d : ℕ} (m : LyndonWord d →₀ ℕ) (y : LyndonWord d) :
    (finsuppToList m).count y.1 = m y := by
  have hc : (finsuppToList m).count y.1 =
      if y.1 ∈ (m.support.image Subtype.val).sort (· ≥ ·) then
        (if h : IsLyndon y.1 then m ⟨y.1, h⟩ else 0)
      else 0 := by
    convert count_flatMap_replicate_nodup (fun w => if h : IsLyndon w then m ⟨w, h⟩ else 0)
      ((m.support.image Subtype.val).sort (· ≥ ·)) (Finset.sort_nodup _ _) y.1
    · rfl
  rw [hc]
  simp only [Finset.mem_sort]
  by_cases hex : y.1 ∈ m.support.image Subtype.val
  · rw [if_pos hex, dif_pos y.2]
  · rw [if_neg hex]
    by_contra hnz
    exact hex (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr (Ne.symm hnz)))

private noncomputable def cflEquiv (d n : ℕ) :
    { w : List (Fin d) // w.length = n } ≃ { m : LyndonWord d →₀ ℕ // weightedDeg m = n } where
  toFun w := ⟨listToFinsupp (cfl w.1), by
    rw [weightedDeg_listToFinsupp _ (cfl_isLyndon w.1), cfl_flatten, w.2]⟩
  invFun m := ⟨(finsuppToList m.1).flatten, by
    have hfl := cfl_flatten (finsuppToList m.1).flatten
    rw [cfl_unique _ (finsuppToList_isLyndon m.1) (finsuppToList_pairwise m.1)] at hfl
    have hdeg := weightedDeg_listToFinsupp (finsuppToList m.1) (finsuppToList_isLyndon m.1)
    have heq : listToFinsupp (finsuppToList m.1) = m.1 := by
      ext y
      rw [listToFinsupp_apply _ (finsuppToList_isLyndon m.1) y, finsuppToList_count]
    rw [← hdeg, heq, m.2]⟩
  left_inv w := by
    ext1
    dsimp only
    have hperm : (finsuppToList (listToFinsupp (cfl w.1))).Perm (cfl w.1) := by
      rw [List.perm_iff_count]
      intro x
      by_cases hx : IsLyndon x
      · have h1 := finsuppToList_count (listToFinsupp (cfl w.1)) ⟨x, hx⟩
        rw [listToFinsupp_apply _ (cfl_isLyndon w.1)] at h1
        exact h1
      · rw [List.count_eq_zero_of_not_mem (fun hm => hx (finsuppToList_isLyndon _ _ hm)),
          List.count_eq_zero_of_not_mem (fun hm => hx (cfl_isLyndon _ _ hm))]
    have heq := pairwise_ge_eq_of_perm hperm (finsuppToList_pairwise _) (cfl_pairwise _)
    rw [heq, cfl_flatten]
  right_inv m := by
    ext y
    dsimp only
    rw [cfl_unique _ (finsuppToList_isLyndon m.1) (finsuppToList_pairwise m.1),
      listToFinsupp_apply _ (finsuppToList_isLyndon m.1) y, finsuppToList_count]

/-! ## Section 3: Lyndon Basis of `FreeLieAlgebra k (Fin d)` -/

private noncomputable def lyndonBracketAux (k : Type u_k) (d : ℕ) [Field k] :
    ∀ n : ℕ, { w : List (Fin d) // w.length ≤ n } → FreeLieAlgebra k (Fin d)
  | 0, _ => 0
  | n + 1, ⟨w, hw⟩ =>
      if h0 : w = [] then 0
      else if h1 : w.length = 1 then
        FreeLieAlgebra.of k (w.head h0)
      else
        have hlen : 2 ≤ w.length := by
          have := List.length_pos_of_ne_nil h0
          omega
        have hl := Nat.le_of_lt_succ ((splitLyndon_lengths hlen).2.2.2.1.trans_le hw)
        have hr := Nat.le_of_lt_succ ((splitLyndon_lengths hlen).2.2.2.2.trans_le hw)
        ⁅lyndonBracketAux k d n ⟨(splitLyndon w hlen).1, hl⟩,
          lyndonBracketAux k d n ⟨(splitLyndon w hlen).2, hr⟩⁆

private lemma lyndonBracketAux_eq {k : Type u_k} {d : ℕ} [Field k] :
    ∀ (n m : ℕ) (w : List (Fin d)) (hn : w.length ≤ n) (hm : w.length ≤ m),
      lyndonBracketAux k d n ⟨w, hn⟩ = lyndonBracketAux k d m ⟨w, hm⟩
  | 0, 0, _, _, _ => rfl
  | 0, m + 1, w, hn, hm => by
      have hw : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)
      simp [lyndonBracketAux, hw]
  | n + 1, 0, w, hn, hm => by
      have hw : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hm)
      simp [lyndonBracketAux, hw]
  | n + 1, m + 1, w, hn, hm => by
      simp only [lyndonBracketAux]
      split_ifs with h0 h1
      · rfl
      · rfl
      · have hlen : 2 ≤ w.length := by
          have := List.length_pos_of_ne_nil h0
          omega
        have hl := splitLyndon_lengths hlen
        congr 1
        · exact lyndonBracketAux_eq n m _ _ _
        · exact lyndonBracketAux_eq n m _ _ _

private noncomputable def lyndonBracket {k : Type u_k} {d : ℕ} [Field k]
    (w : List (Fin d)) : FreeLieAlgebra k (Fin d) :=
  lyndonBracketAux k d w.length ⟨w, le_rfl⟩

private lemma lyndonBracket_nil {k : Type u_k} {d : ℕ} [Field k] :
    lyndonBracket (k := k) (d := d) [] = 0 :=
  rfl

private lemma lyndonBracket_singleton {k : Type u_k} {d : ℕ} [Field k] (a : Fin d) :
    lyndonBracket (k := k) [a] = FreeLieAlgebra.of k a := by
  simp [lyndonBracket, lyndonBracketAux]

private lemma lyndonBracket_eq_split {k : Type u_k} {d : ℕ} [Field k] {w : List (Fin d)}
    (hlen : 2 ≤ w.length) :
    lyndonBracket (k := k) w =
      ⁅lyndonBracket (k := k) (splitLyndon w hlen).1,
        lyndonBracket (k := k) (splitLyndon w hlen).2⁆ := by
  rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [lyndonBracket, List.length_cons]
    rw [lyndonBracketAux]
    have h0 : a :: b :: t ≠ [] := List.cons_ne_nil _ _
    have h1 : (a :: b :: t).length ≠ 1 := by simp
    rw [dif_neg h0, dif_neg h1]
    exact congrArg₂ (fun x y : FreeLieAlgebra k (Fin d) => ⁅x, y⁆)
      (lyndonBracketAux_eq _ _ _ _ le_rfl) (lyndonBracketAux_eq _ _ _ _ le_rfl)

private lemma lyndonBracket_mem_freeLiePiece {k : Type u_k} {d : ℕ} [Field k] :
    ∀ w : List (Fin d), lyndonBracket (k := k) w ∈ freeLiePiece k (Fin d) w.length := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
      subst hn
      rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
      · simp [lyndonBracket_nil, freeLiePiece]
      · simp only [lyndonBracket_singleton, List.length_singleton, freeLiePiece]
        exact Submodule.subset_span ⟨a, rfl⟩
      · have hlen : 2 ≤ (a :: b :: t).length := by simp
        rw [lyndonBracket_eq_split hlen]
        have hl := splitLyndon_lengths hlen
        have h1 : lyndonBracket (k := k) (splitLyndon (a :: b :: t) hlen).1 ∈
            freeLiePiece k (Fin d) (splitLyndon (a :: b :: t) hlen).1.length :=
          ih _ hl.2.2.2.1 _ rfl
        have h2 : lyndonBracket (k := k) (splitLyndon (a :: b :: t) hlen).2 ∈
            freeLiePiece k (Fin d) (splitLyndon (a :: b :: t) hlen).2.length :=
          ih _ hl.2.2.2.2 _ rfl
        have hsum : (splitLyndon (a :: b :: t) hlen).1.length +
            (splitLyndon (a :: b :: t) hlen).2.length = (a :: b :: t).length := by
          simpa using congrArg List.length hl.1
        rw [← hsum]
        exact freeLiePiece_bracket_mem _ _ _ h1 _ h2

private noncomputable def freeLieToFreeAlgPack (k : Type u_k) (d : ℕ) [Field k] :
    { f : FreeLieAlgebra k (Fin d) →ₗ[k] FreeAlgebra k (Fin d) //
      (∀ x y, f ⁅x, y⁆ = f x * f y - f y * f x) ∧
      (∀ a, f (FreeLieAlgebra.of k a) = FreeAlgebra.ι k a) } :=
  letI : LieRing (FreeAlgebra k (Fin d)) := LieRing.ofAssociativeRing
  let f := FreeLieAlgebra.lift k (FreeAlgebra.ι k : Fin d → FreeAlgebra k (Fin d))
  ⟨f.toLinearMap, fun x y => f.map_lie x y, fun a => FreeLieAlgebra.lift_of_apply _ a⟩

private noncomputable def toMonoidAlg (k : Type u_k) (d : ℕ) [Field k] :
    FreeLieAlgebra k (Fin d) →ₗ[k] MonoidAlgebra k (FreeMonoid (Fin d)) :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := k) (X := Fin d)).toLinearMap.comp
    (freeLieToFreeAlgPack k d).1

private noncomputable def wordCoeff {k : Type u_k} {d : ℕ} [Field k]
    (x : FreeLieAlgebra k (Fin d)) (s : List (Fin d)) : k :=
  (toMonoidAlg k d x).coeff (FreeMonoid.ofList s)

private lemma toMonoidAlg_bracket {k : Type u_k} {d : ℕ} [Field k]
    (x y : FreeLieAlgebra k (Fin d)) :
    toMonoidAlg k d ⁅x, y⁆ =
      toMonoidAlg k d x * toMonoidAlg k d y - toMonoidAlg k d y * toMonoidAlg k d x := by
  simp only [toMonoidAlg, LinearMap.comp_apply, (freeLieToFreeAlgPack k d).2.1 x y,
    AlgEquiv.toLinearMap_apply, map_sub, map_mul]

private lemma wordCoeff_add {k : Type u_k} {d : ℕ} [Field k]
    (x y : FreeLieAlgebra k (Fin d)) (s : List (Fin d)) :
    wordCoeff (x + y) s = wordCoeff x s + wordCoeff y s := by
  simp [wordCoeff, map_add]

private lemma wordCoeff_smul {k : Type u_k} {d : ℕ} [Field k]
    (c : k) (x : FreeLieAlgebra k (Fin d)) (s : List (Fin d)) :
    wordCoeff (c • x) s = c * wordCoeff x s := by
  simp [wordCoeff, map_smul]

private lemma wordCoeff_sum {k : Type u_k} {d : ℕ} [Field k] {ι : Type*} (S : Finset ι)
    (f : ι → FreeLieAlgebra k (Fin d)) (s : List (Fin d)) :
    wordCoeff (∑ i ∈ S, f i) s = ∑ i ∈ S, wordCoeff (f i) s := by
  simp [wordCoeff, map_sum, MonoidAlgebra.coeff_sum]

private lemma mul_wordCoeff_support {k : Type u_k} {d : ℕ} [Field k]
    {f g : MonoidAlgebra k (FreeMonoid (Fin d))} {u v : List (Fin d)}
    (hf : ∀ a, f.coeff (FreeMonoid.ofList a) ≠ 0 → a.length = u.length ∧ u ≤ a)
    (hg : ∀ b, g.coeff (FreeMonoid.ofList b) ≠ 0 → b.length = v.length ∧ v ≤ b)
    {s : List (Fin d)} (hs : (f * g).coeff (FreeMonoid.ofList s) ≠ 0) :
    s.length = u.length + v.length ∧ u ++ v ≤ s := by
  classical
  rw [MonoidAlgebra.coeff_mul] at hs
  have hex : ∃ m₁ ∈ f.coeff.support, ∃ m₂ ∈ g.coeff.support, m₁ * m₂ = FreeMonoid.ofList s := by
    by_contra hnone
    push Not at hnone
    apply hs
    change ∑ m₁ ∈ f.coeff.support, ∑ m₂ ∈ g.coeff.support,
      (if m₁ * m₂ = FreeMonoid.ofList s then f.coeff m₁ * g.coeff m₂ else 0) = 0
    exact Finset.sum_eq_zero fun m₁ hm₁ => Finset.sum_eq_zero fun m₂ hm₂ =>
      if_neg (hnone m₁ hm₁ m₂ hm₂)
  rcases hex with ⟨m₁, hm₁, m₂, hm₂, hmul⟩
  have hm₁' : f.coeff (FreeMonoid.ofList m₁.toList) ≠ 0 := by simpa using hm₁
  have hm₂' : g.coeff (FreeMonoid.ofList m₂.toList) ≠ 0 := by simpa using hm₂
  rcases hf m₁.toList hm₁' with ⟨hl₁, hle₁⟩
  rcases hg m₂.toList hm₂' with ⟨hl₂, hle₂⟩
  have hseq : m₁.toList ++ m₂.toList = s := by
    simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hmul
  rw [← hseq]
  exact ⟨by simp [hl₁, hl₂], lex_append_mono_eq_len hl₁.symm hle₁ hle₂⟩

private lemma mul_wordCoeff_eq {k : Type u_k} {d : ℕ} [Field k]
    {f g : MonoidAlgebra k (FreeMonoid (Fin d))} {m n : ℕ}
    (hf : ∀ a, f.coeff (FreeMonoid.ofList a) ≠ 0 → a.length = m)
    (hg : ∀ b, g.coeff (FreeMonoid.ofList b) ≠ 0 → b.length = n)
    {u v : List (Fin d)} (hu : u.length = m) (_hv : v.length = n) :
    (f * g).coeff (FreeMonoid.ofList (u ++ v)) =
      f.coeff (FreeMonoid.ofList u) * g.coeff (FreeMonoid.ofList v) := by
  classical
  rw [MonoidAlgebra.coeff_mul]
  rw [Finsupp.sum_eq_single (FreeMonoid.ofList u) ?_ (by simp)]
  · rw [Finsupp.sum_eq_single (FreeMonoid.ofList v) ?_ (by simp)]
    · simp [FreeMonoid.ofList_append]
    · intro b hb hbv
      by_cases hbg : g.coeff b = 0
      · simp [hbg]
      · have hbl : b.toList.length = n := hg b.toList (by simpa using hbg)
        rw [if_neg]
        intro heq
        have := congrArg FreeMonoid.toList heq
        simp only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList] at this
        have := List.append_cancel_left this
        exact hbv (FreeMonoid.toList.injective (by simpa))
  · intro a ha hau
    change ∑ b ∈ g.coeff.support,
      (if a * b = FreeMonoid.ofList (u ++ v) then f.coeff a * g.coeff b else 0) = 0
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases haf : f.coeff a = 0
    · simp [haf]
    · have hal : a.toList.length = m := hf a.toList (by simpa using haf)
      rw [if_neg]
      intro heq
      have := congrArg FreeMonoid.toList heq
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList] at this
      have haeq := congrArg (List.take m) this
      have haeq1 : List.take m (FreeMonoid.toList a ++ FreeMonoid.toList b) = FreeMonoid.toList a := by
        rw [← hal, List.take_left]
      have haeq2 : List.take m (u ++ v) = u := by
        rw [← hu, List.take_left]
      rw [haeq1, haeq2] at haeq
      exact hau (FreeMonoid.toList.injective (by simpa using haeq))

private lemma lyndonBracket_triangular {k : Type u_k} {d : ℕ} [Field k] :
    ∀ w : List (Fin d), IsLyndon w →
      wordCoeff (lyndonBracket (k := k) w) w = 1 ∧
        ∀ s : List (Fin d), wordCoeff (lyndonBracket (k := k) w) s ≠ 0 →
          s.length = w.length ∧ w ≤ s := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
      subst hn
      intro hw
      rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
      · exact absurd rfl hw.1
      · have hsingle : toMonoidAlg k d (lyndonBracket (k := k) [a]) =
            MonoidAlgebra.single (FreeMonoid.of a) (1 : k) := by
          rw [lyndonBracket_singleton]
          simp only [toMonoidAlg, LinearMap.comp_apply, (freeLieToFreeAlgPack k d).2.2 a,
            AlgEquiv.toLinearMap_apply, FreeAlgebra.equivMonoidAlgebraFreeMonoid,
            AlgEquiv.ofAlgHom_apply, FreeAlgebra.lift_ι_apply, MonoidAlgebra.of_apply]
        simp only [wordCoeff, hsingle, List.length_singleton]
        constructor
        · rw [FreeMonoid.of, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
        · intro s hs
          by_cases heq : FreeMonoid.of a = FreeMonoid.ofList s
          · have hse : [a] = s := congrArg FreeMonoid.toList heq
            subst hse
            exact ⟨rfl, le_rfl⟩
          · rw [MonoidAlgebra.coeff_single] at hs
            simp [heq] at hs
      · have hlen : 2 ≤ (a :: b :: t).length := by simp
        have hspec := splitLyndon_spec hw hlen
        set u := (splitLyndon (a :: b :: t) hlen).1
        set v := (splitLyndon (a :: b :: t) hlen).2
        have hl := splitLyndon_lengths hlen
        obtain ⟨ihu_c, ihu_s⟩ := ih u.length hl.2.2.2.1 u rfl hspec.2.1
        obtain ⟨ihv_c, ihv_s⟩ := ih v.length hl.2.2.2.2 v rfl hspec.2.2.1
        have hfg_supp : ∀ s, (toMonoidAlg k d (lyndonBracket u) *
            toMonoidAlg k d (lyndonBracket v)).coeff (FreeMonoid.ofList s) ≠ 0 →
            s.length = (a :: b :: t).length ∧ (a :: b :: t) ≤ s := by
          intro s hs
          have h := mul_wordCoeff_support ihu_s ihv_s hs
          rwa [← hspec.1, List.length_append]
        have hgf_supp : ∀ s, (toMonoidAlg k d (lyndonBracket v) *
            toMonoidAlg k d (lyndonBracket u)).coeff (FreeMonoid.ofList s) ≠ 0 →
            s.length = (a :: b :: t).length ∧ (a :: b :: t) < s := by
          intro s hs
          have h := mul_wordCoeff_support ihv_s ihu_s hs
          have huv_lt_vu : u ++ v < v ++ u := by
            have h1 : u ++ v < v := lyndon_append_lt hspec.2.1.1 hspec.2.2.1 hspec.2.2.2.1
            have hnp : ¬ (u ++ v) <+: v := fun hp => by
              have hle_len : u.length + v.length ≤ v.length := by
                simpa [List.length_append] using hp.length_le
              have hu0 : 0 < u.length := hl.2.1
              omega
            simpa using lex_append_right_of_not_prefix [] u h1 hnp
          rw [hspec.1] at huv_lt_vu
          have hlen_sum : u.length + v.length = (a :: b :: t).length := by
            change (splitLyndon (a :: b :: t) hlen).1.length +
              (splitLyndon (a :: b :: t) hlen).2.length = _
            rw [← List.length_append, hspec.1]
          exact ⟨by rw [h.1, Nat.add_comm, hlen_sum], huv_lt_vu.trans_le h.2⟩
        have hgf_zero : (toMonoidAlg k d (lyndonBracket v) *
            toMonoidAlg k d (lyndonBracket u)).coeff (FreeMonoid.ofList (a :: b :: t)) = 0 := by
          by_contra hne
          exact (hgf_supp _ hne).2.ne rfl
        rw [lyndonBracket_eq_split hlen,
          show (splitLyndon (a :: b :: t) hlen).1 = u from rfl,
          show (splitLyndon (a :: b :: t) hlen).2 = v from rfl]
        constructor
        · simp only [wordCoeff, toMonoidAlg_bracket, MonoidAlgebra.coeff_sub, Finsupp.coe_sub,
            Pi.sub_apply, hgf_zero, sub_zero]
          have heq := mul_wordCoeff_eq (fun s hs => (ihu_s s hs).1) (fun s hs => (ihv_s s hs).1)
            rfl rfl
          rw [hspec.1] at heq
          rw [heq]
          change wordCoeff (lyndonBracket (k := k) u) u * wordCoeff (lyndonBracket (k := k) v) v = 1
          rw [ihu_c, ihv_c, mul_one]
        · intro s hs
          simp only [wordCoeff, toMonoidAlg_bracket, MonoidAlgebra.coeff_sub, Finsupp.coe_sub,
            Pi.sub_apply] at hs
          by_cases h1 : (toMonoidAlg k d (lyndonBracket u) *
              toMonoidAlg k d (lyndonBracket v)).coeff (FreeMonoid.ofList s) = 0
          · rw [h1, zero_sub, neg_ne_zero] at hs
            have h := hgf_supp s hs
            exact ⟨h.1, h.2.le⟩
          · exact hfg_supp s h1

private lemma lyndon_combo_min_coeff {k : Type u_k} {d : ℕ} [Field k]
    {S : Finset (LyndonWord d)} {c : LyndonWord d → k}
    (_hc : ∀ w ∈ S, c w ≠ 0) (hne : S.Nonempty) :
    ∃ w₀ ∈ S, (∀ w ∈ S, w₀.1 ≤ w.1) ∧
      wordCoeff (∑ w ∈ S, c w • lyndonBracket (k := k) w.1) w₀.1 = c w₀ := by
  let S_val : Finset (List (Fin d)) := S.image Subtype.val
  have hS_val : S_val.Nonempty := hne.image Subtype.val
  let m := S_val.min' hS_val
  have hm_mem : m ∈ S_val := Finset.min'_mem _ _
  rcases Finset.mem_image.mp hm_mem with ⟨w₀, hw₀, hw₀m⟩
  refine ⟨w₀, hw₀, fun w hw => ?_, ?_⟩
  · rw [hw₀m]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hw)
  · rw [wordCoeff_sum, Finset.sum_eq_single w₀]
    · rw [wordCoeff_smul, (lyndonBracket_triangular w₀.1 w₀.2).1, mul_one]
    · intro w hw hne'
      rw [wordCoeff_smul]
      have hw0_lt : w₀.1 < w.1 := by
        refine lt_of_le_of_ne ?_ (fun heq => hne' (Subtype.ext heq.symm))
        rw [hw₀m]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hw)
      have hzero : wordCoeff (lyndonBracket (k := k) w.1) w₀.1 = 0 := by
        by_contra hnz
        exact absurd hw0_lt (not_lt_of_ge ((lyndonBracket_triangular w.1 w.2).2 w₀.1 hnz).2)
      rw [hzero, mul_zero]
    · intro hnot
      exact absurd hw₀ hnot

private lemma lyndonBracket_linearIndependent (k : Type u_k) (d : ℕ) [Field k] :
    LinearIndependent k (fun w : LyndonWord d => lyndonBracket (k := k) w.1) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg w hw
  by_contra hgw
  let s' := s.filter fun x => g x ≠ 0
  have hne : s'.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hw, hgw⟩⟩
  have hsum : ∑ x ∈ s', g x • lyndonBracket (k := k) x.1 = 0 := by
    rw [← hg]
    dsimp only [s']
    exact Finset.sum_filter_of_ne (s := s) (p := fun x => g x ≠ 0)
      (f := fun x => g x • lyndonBracket (k := k) x.1)
      (fun x _ hnz h0 => hnz (by rw [h0, zero_smul]))
  obtain ⟨w₀, hw₀, _, hcoeff⟩ := lyndon_combo_min_coeff
    (fun x hx => (Finset.mem_filter.mp hx).2) hne
  rw [hsum] at hcoeff
  have hz : wordCoeff (0 : FreeLieAlgebra k (Fin d)) w₀.1 = 0 := by simp [wordCoeff]
  rw [hz] at hcoeff
  exact (Finset.mem_filter.mp hw₀).2 hcoeff.symm

private lemma lyndon_bracket_in_span (k : Type u_k) (d : ℕ) [Field k] :
    ∀ n : ℕ, ∀ u v : List (Fin d), IsLyndon u → IsLyndon v → u < v → u.length + v.length = n →
      ⁅lyndonBracket (k := k) u, lyndonBracket (k := k) v⁆ ∈
        Submodule.span k
          { z : FreeLieAlgebra k (Fin d) |
            ∃ w : List (Fin d), IsLyndon w ∧ w.length = n ∧ u ++ v ≤ w ∧ z = lyndonBracket w } := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih_n =>
      let W := { z : List (Fin d) // z.length = n }
      let eW : W ≃ (Fin n → Fin d) :=
        { toFun := fun w i => w.1.get ⟨i.1, by rw [w.2]; exact i.2⟩
          invFun := fun f => ⟨List.ofFn f, by simp⟩
          left_inv := fun w => Subtype.ext (List.ext_get (by simp [w.2]) (fun i hi _ => by simp))
          right_inv := fun f => by ext i; simp }
      have : Finite W := Finite.of_equiv (Fin n → Fin d) eW.symm
      have hwf : WellFounded (α := OrderDual W ×ₗ ℕ) (· < ·) := wellFounded_lt
      intro u v hu hv huv hlen
      let p0 : OrderDual W ×ₗ ℕ := toLex (OrderDual.toDual ⟨u ++ v, by simpa using hlen⟩, u.length)
      have hmain : ∀ p : OrderDual W ×ₗ ℕ, ∀ u' v' : List (Fin d),
          IsLyndon u' → IsLyndon v' → u' < v' → (hlen' : u'.length + v'.length = n) →
          p = toLex (OrderDual.toDual ⟨u' ++ v', by simpa using hlen'⟩, u'.length) →
          ⁅lyndonBracket (k := k) u', lyndonBracket (k := k) v'⁆ ∈
            Submodule.span k
              { z : FreeLieAlgebra k (Fin d) |
                ∃ w : List (Fin d), IsLyndon w ∧ w.length = n ∧ u' ++ v' ≤ w ∧ z = lyndonBracket w } := by
        intro p
        refine hwf.induction (C := fun q => ∀ u' v' : List (Fin d),
          IsLyndon u' → IsLyndon v' → u' < v' → ∀ (hlen' : u'.length + v'.length = n),
          q = toLex (OrderDual.toDual ⟨u' ++ v', by simpa using hlen'⟩, u'.length) →
          ⁅lyndonBracket (k := k) u', lyndonBracket (k := k) v'⁆ ∈
            Submodule.span k
              { z : FreeLieAlgebra k (Fin d) |
                ∃ w : List (Fin d), IsLyndon w ∧ w.length = n ∧ u' ++ v' ≤ w ∧ z = lyndonBracket w }) p
          (fun q ih_q => ?_)
        intro u' v' hu' hv' huv' hlen' hq
        by_cases hbase : u'.length = 1 ∨ ∀ (h : 2 ≤ u'.length), v' ≤ (splitLyndon u' h).2
        · obtain ⟨hlen2, hsplit⟩ := splitLyndon_of_le_right hu' hv' huv' hbase
          have heq : ⁅lyndonBracket (k := k) u', lyndonBracket (k := k) v'⁆ =
              lyndonBracket (k := k) (u' ++ v') := by
            rw [lyndonBracket_eq_split hlen2, hsplit]
          rw [heq]
          exact Submodule.subset_span
            ⟨u' ++ v', isLyndon_append hu' hv' huv', by simpa using hlen', le_rfl, rfl⟩
        · push Not at hbase
          rcases hbase with ⟨hu'1, hu'2, hlt_u2v⟩
          have hspec := splitLyndon_spec hu' hu'2
          set u₁ := (splitLyndon u' hu'2).1
          set u₂ := (splitLyndon u' hu'2).2
          have hl_u := splitLyndon_lengths hu'2
          have hu_eq : lyndonBracket (k := k) u' =
              ⁅lyndonBracket (k := k) u₁, lyndonBracket (k := k) u₂⁆ :=
            lyndonBracket_eq_split hu'2
          have hjac : ⁅lyndonBracket (k := k) u', lyndonBracket (k := k) v'⁆ =
              ⁅lyndonBracket (k := k) u₁,
                ⁅lyndonBracket (k := k) u₂, lyndonBracket (k := k) v'⁆⁆ -
                ⁅lyndonBracket (k := k) u₂,
                  ⁅lyndonBracket (k := k) u₁, lyndonBracket (k := k) v'⁆⁆ := by
            rw [hu_eq]
            exact eq_sub_of_add_eq (leibniz_lie _ _ _).symm
          rw [hjac]
          refine Submodule.sub_mem _ ?_ ?_
          · have hm₁ : u₂.length + v'.length < n := by
              have : u₁.length + u₂.length = u'.length := by simpa using congrArg List.length hspec.1
              have : 0 < u₁.length := hl_u.2.1
              omega
            have h2v := ih_n (u₂.length + v'.length) hm₁ u₂ v' hspec.2.2.1 hv' hlt_u2v rfl
            refine Submodule.span_induction
              (p := fun y _ => ⁅lyndonBracket (k := k) u₁, y⁆ ∈
                Submodule.span k { z : FreeLieAlgebra k (Fin d) |
                  ∃ w, IsLyndon w ∧ w.length = n ∧ u' ++ v' ≤ w ∧ z = lyndonBracket (k := k) w })
              ?_ ?_ ?_ ?_ h2v
            · rintro _ ⟨w', hw'_lyn, hw'_len, hw'_le, rfl⟩
              have hu1_lt_w' : u₁ < w' := by
                have h12 : u₁ < u₂ ++ v' := by
                  by_cases hp : u₁ <+: u₂
                  · exact lex_of_prefix (hp.trans ⟨v', rfl⟩) (fun h => by
                      have hv0 := List.length_pos_of_ne_nil hv'.1
                      have hpu := hp.length_le
                      have hlh := congrArg List.length h
                      rw [List.length_append] at hlh
                      omega)
                  · simpa using lex_append_right_of_not_prefix [] v' hspec.2.2.2.1 hp
                exact h12.trans_le hw'_le
              have hlen1' : u₁.length + w'.length = n := by
                have : u₁.length + u₂.length = u'.length := by simpa using congrArg List.length hspec.1
                omega
              have hu'v'_le : u' ++ v' ≤ u₁ ++ w' := by
                rw [← hspec.1, List.append_assoc]
                exact lex_append_left_le hw'_le
              have hrel : toLex (OrderDual.toDual (⟨u₁ ++ w', by simpa using hlen1'⟩ : W), u₁.length) < q := by
                rw [hq, Prod.Lex.toLex_lt_toLex]
                rcases eq_or_lt_of_le hu'v'_le with heq | hlt
                · refine Or.inr ⟨?_, hl_u.2.2.2.1⟩
                  exact congrArg OrderDual.toDual (Subtype.ext heq.symm)
                · exact Or.inl hlt
              have hcall := ih_q _ hrel u₁ w' hspec.2.1 hw'_lyn hu1_lt_w' hlen1' rfl
              refine Submodule.span_mono ?_ hcall
              rintro z ⟨w, hw_l, hw_n, hw_le, rfl⟩
              exact ⟨w, hw_l, hw_n, hu'v'_le.trans hw_le, rfl⟩
            · simp
            · intro a b _ _ ha hb
              rw [lie_add]
              exact Submodule.add_mem _ ha hb
            · intro c a _ ha
              rw [lie_smul]
              exact Submodule.smul_mem _ c ha
          · have hu1_lt_v' : u₁ < v' := hspec.2.2.2.1.trans hlt_u2v
            have hm₂ : u₁.length + v'.length < n := by
              have : u₁.length + u₂.length = u'.length := by simpa using congrArg List.length hspec.1
              have : 0 < u₂.length := hl_u.2.2.1
              omega
            have h1v := ih_n (u₁.length + v'.length) hm₂ u₁ v' hspec.2.1 hv' hu1_lt_v' rfl
            refine Submodule.span_induction
              (p := fun y _ => ⁅lyndonBracket (k := k) u₂, y⁆ ∈
                Submodule.span k { z : FreeLieAlgebra k (Fin d) |
                  ∃ w, IsLyndon w ∧ w.length = n ∧ u' ++ v' ≤ w ∧ z = lyndonBracket (k := k) w })
              ?_ ?_ ?_ ?_ h1v
            · rintro _ ⟨w'', hw''_lyn, hw''_len, hw''_le, rfl⟩
              have hlen2'' : u₂.length + w''.length = n := by
                have : u₁.length + u₂.length = u'.length := by simpa using congrArg List.length hspec.1
                omega
              rcases lt_trichotomy u₂ w'' with hu2_lt | rfl | hw''_lt
              · have hstrict : u' ++ v' < u₂ ++ w'' := by
                  have hu_u2 : u' < u₂ := hu'.2 u₁ u₂ hspec.1.symm hspec.2.1.1 hspec.2.2.1.1
                  have hnp : ¬ u' <+: u₂ := fun hp => absurd hp.length_le (not_le_of_gt hl_u.2.2.2.2)
                  exact lex_append_right_of_not_prefix v' w'' hu_u2 hnp
                have hrel : toLex (OrderDual.toDual (⟨u₂ ++ w'', by simpa using hlen2''⟩ : W), u₂.length) < q := by
                  rw [hq, Prod.Lex.toLex_lt_toLex]
                  exact Or.inl hstrict
                have hcall := ih_q _ hrel u₂ w'' hspec.2.2.1 hw''_lyn hu2_lt hlen2'' rfl
                refine Submodule.span_mono ?_ hcall
                rintro z ⟨w, hw_l, hw_n, hw_le, rfl⟩
                exact ⟨w, hw_l, hw_n, hstrict.le.trans hw_le, rfl⟩
              · rw [lie_self]
                exact Submodule.zero_mem _
              · rw [← lie_skew]
                refine Submodule.neg_mem _ ?_
                have hstrict : u' ++ v' < w'' ++ u₂ := by
                  have h2v_lt : u₂ ++ v' < v' := lyndon_append_lt hspec.2.2.1.1 hv' hlt_u2v
                  have huv_lt_u1v : u' ++ v' < u₁ ++ v' := by
                    rw [← hspec.1, List.append_assoc]
                    exact lex_append_left h2v_lt
                  have huv_lt_w : u' ++ v' < w'' := huv_lt_u1v.trans_le hw''_le
                  have hlen_gt : w''.length < (u' ++ v').length := by
                    have : u₁.length + u₂.length = u'.length := by
                      simpa using congrArg List.length hspec.1
                    have := hl_u.2.2.1
                    simp only [List.length_append]
                    omega
                  have hnp : ¬ (u' ++ v') <+: w'' := fun hp => absurd hp.length_le (not_le_of_gt hlen_gt)
                  simpa using lex_append_right_of_not_prefix [] u₂ huv_lt_w hnp
                have hlen''2 : w''.length + u₂.length = n := by omega
                have hrel : toLex (OrderDual.toDual (⟨w'' ++ u₂, by simpa using hlen''2⟩ : W), w''.length) < q := by
                  rw [hq, Prod.Lex.toLex_lt_toLex]
                  exact Or.inl hstrict
                have hcall := ih_q _ hrel w'' u₂ hw''_lyn hspec.2.2.1 hw''_lt hlen''2 rfl
                refine Submodule.span_mono ?_ hcall
                rintro z ⟨w, hw_l, hw_n, hw_le, rfl⟩
                exact ⟨w, hw_l, hw_n, hstrict.le.trans hw_le, rfl⟩
            · simp
            · intro a b _ _ ha hb
              rw [lie_add]
              exact Submodule.add_mem _ ha hb
            · intro c a _ ha
              rw [lie_smul]
              exact Submodule.smul_mem _ c ha
      exact hmain p0 u v hu hv huv hlen rfl

private lemma lyndonBracket_bracket_mem_span (k : Type u_k) (d : ℕ) [Field k]
    {u v : List (Fin d)} (hu : IsLyndon u) (hv : IsLyndon v) :
    ⁅lyndonBracket (k := k) u, lyndonBracket (k := k) v⁆ ∈
      Submodule.span k
        { z : FreeLieAlgebra k (Fin d) |
          ∃ w : List (Fin d), IsLyndon w ∧ w.length = u.length + v.length ∧ z = lyndonBracket w } := by
  have hmono : ∀ a b : List (Fin d), IsLyndon a → IsLyndon b → a < b →
      ⁅lyndonBracket (k := k) a, lyndonBracket (k := k) b⁆ ∈
        Submodule.span k
          { z : FreeLieAlgebra k (Fin d) |
            ∃ w : List (Fin d), IsLyndon w ∧ w.length = a.length + b.length ∧ z = lyndonBracket w } := by
    intro a b ha hb hab
    refine Submodule.span_mono ?_ (lyndon_bracket_in_span k d (a.length + b.length) a b ha hb hab rfl)
    rintro z ⟨w, hw1, hw2, _, rfl⟩
    exact ⟨w, hw1, hw2, rfl⟩
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact hmono u v hu hv huv
  · rw [lie_self]
    exact Submodule.zero_mem _
  · rw [← lie_skew, Nat.add_comm]
    exact Submodule.neg_mem _ (hmono v u hv hu hvu)

private lemma freeLiePiece_eq_span_lyndon (k : Type u_k) (d : ℕ) [Field k] :
    ∀ n : ℕ, freeLiePiece k (Fin d) n =
      Submodule.span k
        { z : FreeLieAlgebra k (Fin d) |
          ∃ w : List (Fin d), IsLyndon w ∧ w.length = n ∧ z = lyndonBracket w } := by
  intro n
  refine le_antisymm ?_ ?_
  · induction n with
    | zero => simp [freeLiePiece]
    | succ n ih =>
        cases n with
        | zero =>
            rw [freeLiePiece, Submodule.span_le]
            rintro z ⟨a, rfl⟩
            exact Submodule.subset_span
              ⟨[a], isLyndon_singleton a, rfl, (lyndonBracket_singleton a).symm⟩
        | succ m =>
            rw [freeLiePiece, Submodule.span_le]
            rintro z ⟨x, hx, y, hy, rfl⟩
            have hx_span : x ∈ Submodule.span k
                { z : FreeLieAlgebra k (Fin d) |
                  ∃ w : List (Fin d), IsLyndon w ∧ w.length = 1 ∧ z = lyndonBracket w } := by
              rw [freeLiePiece] at hx
              refine Submodule.span_le.mpr ?_ hx
              rintro a ⟨i, rfl⟩
              exact Submodule.subset_span
                ⟨[i], isLyndon_singleton i, rfl, (lyndonBracket_singleton i).symm⟩
            have hy_span := ih hy
            let target := Submodule.span k
              { z : FreeLieAlgebra k (Fin d) |
                ∃ w : List (Fin d), IsLyndon w ∧ w.length = m + 1 + 1 ∧ z = lyndonBracket w }
            let M₁ : Submodule k (FreeLieAlgebra k (Fin d)) :=
              { carrier := { x | ⁅x, y⁆ ∈ target }
                zero_mem' := by simp
                add_mem' := fun {a b} ha hb => by
                  change ⁅a + b, y⁆ ∈ target
                  rw [add_lie]
                  exact target.add_mem ha hb
                smul_mem' := fun c a ha => by
                  change ⁅c • a, y⁆ ∈ target
                  rw [smul_lie]
                  exact target.smul_mem c ha }
            change x ∈ M₁
            refine Submodule.span_le.mpr ?_ hx_span
            rintro a ⟨u, hu_lyn, hu_len, rfl⟩
            let M₂ : Submodule k (FreeLieAlgebra k (Fin d)) :=
              { carrier := { y | ⁅lyndonBracket (k := k) u, y⁆ ∈ target }
                zero_mem' := by simp
                add_mem' := fun {a b} ha hb => by
                  change ⁅lyndonBracket u, a + b⁆ ∈ target
                  rw [lie_add]
                  exact target.add_mem ha hb
                smul_mem' := fun c a ha => by
                  change ⁅lyndonBracket u, c • a⁆ ∈ target
                  rw [lie_smul]
                  exact target.smul_mem c ha }
            change y ∈ M₂
            refine Submodule.span_le.mpr ?_ hy_span
            rintro b ⟨v, hv_lyn, hv_len, rfl⟩
            change ⁅lyndonBracket u, lyndonBracket v⁆ ∈ target
            have hmem := lyndonBracket_bracket_mem_span k d hu_lyn hv_lyn
            have hadd : u.length + v.length = m + 1 + 1 := by omega
            rwa [hadd] at hmem
  · rw [Submodule.span_le]
    rintro z ⟨w, _, rfl, rfl⟩
    exact lyndonBracket_mem_freeLiePiece w

private noncomputable def freeLyndonBasis (k : Type u_k) (d : ℕ) [Field k] :
    Module.Basis (LyndonWord d) k (FreeLieAlgebra k (Fin d)) :=
  Module.Basis.mk (lyndonBracket_linearIndependent k d) <| by
    rw [← iSup_freeLiePiece_eq_top]
    refine iSup_le fun n => ?_
    rw [freeLiePiece_eq_span_lyndon]
    refine Submodule.span_mono ?_
    rintro z ⟨w, hw, _, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩

private lemma freeLyndonBasis_apply {k : Type u_k} {d : ℕ} [Field k] (w : LyndonWord d) :
    freeLyndonBasis k d w = lyndonBracket w.1 :=
  Module.Basis.mk_apply _ _ w

private noncomputable def lyndonBasis (k : Type u_k) (V : Type u_V)
    [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] :
    Module.Basis (LyndonWord (Module.finrank k V)) k (OMA.S_mo_259890.FreeLieAlgVec k V) :=
  (freeLyndonBasis k (Module.finrank k V)).map (freeLieAlgVecEquiv k V).symm.toLinearEquiv

private lemma lyndonBasis_mem_liePiece {k : Type u_k} {V : Type u_V}
    [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (w : LyndonWord (Module.finrank k V)) :
    lyndonBasis k V w ∈ OMA.S_mo_259890.liePiece k V w.1.length := by
  have hmap := freeLieAlgVecEquiv_map_liePiece k V w.1.length
  have hmem : freeLyndonBasis k (Module.finrank k V) w ∈
      freeLiePiece k (Fin (Module.finrank k V)) w.1.length := by
    rw [freeLyndonBasis_apply]
    exact lyndonBracket_mem_freeLiePiece w.1
  rw [← hmap, Submodule.mem_map] at hmem
  rcases hmem with ⟨x, hx, hxe⟩
  have heq : lyndonBasis k V w = x := by
    simp [lyndonBasis, ← hxe]
  rwa [heq]

private lemma liePiece_eq_span_lyndonBasis {k : Type u_k} {V : Type u_V}
    [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] (n : ℕ) :
    OMA.S_mo_259890.liePiece k V n =
      Submodule.span k { z | ∃ w : LyndonWord (Module.finrank k V),
        w.1.length = n ∧ z = lyndonBasis k V w } := by
  apply le_antisymm
  · intro x hx
    have hfx : (freeLieAlgVecEquiv k V) x ∈ freeLiePiece k (Fin (Module.finrank k V)) n := by
      rw [← freeLieAlgVecEquiv_map_liePiece k V n]
      exact Submodule.mem_map_of_mem hx
    rw [freeLiePiece_eq_span_lyndon] at hfx
    let e := (freeLieAlgVecEquiv k V).symm.toLinearEquiv
    have hx' : x = e (freeLieAlgVecEquiv k V x) := by simp [e]
    have hmem : e (freeLieAlgVecEquiv k V x) ∈
        Submodule.map e.toLinearMap (Submodule.span k { z | ∃ w : List (Fin (Module.finrank k V)),
          IsLyndon w ∧ w.length = n ∧ z = lyndonBracket w }) :=
      Submodule.mem_map_of_mem hfx
    rw [← hx'] at hmem
    rw [Submodule.map_span] at hmem
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨_, ⟨w, hw, hlen, rfl⟩, rfl⟩
    exact ⟨⟨w, hw⟩, hlen, by simp [e, lyndonBasis, freeLyndonBasis_apply]⟩
  · rw [Submodule.span_le]
    rintro _ ⟨w, rfl, rfl⟩
    exact lyndonBasis_mem_liePiece w

/-! ## Section 4: Graded Isomorphism Between `TensorAlgebra` and `SymmetricAlgebra (FreeLieAlgVec)` -/

private noncomputable def mvPiece {d : ℕ} (k : Type u_k) [Field k] (n : ℕ) :
    Submodule k (MvPolynomial (LyndonWord d) k) :=
  Submodule.span k
    { p | ∃ m : LyndonWord d →₀ ℕ, weightedDeg m = n ∧ p = MvPolynomial.monomial m 1 }

private lemma mvPiece_mul_X {d : ℕ} {k : Type u_k} [Field k] (w : LyndonWord d) :
    ∀ n : ℕ, ∀ y ∈ mvPiece k n, MvPolynomial.X w * y ∈ mvPiece k (w.1.length + n) := by
  intro n y hy
  refine Submodule.span_induction (p := fun y _ => MvPolynomial.X w * y ∈ mvPiece k (w.1.length + n))
    ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨m, rfl, rfl⟩
    rw [← one_mul (MvPolynomial.X (R := k) w), ← MvPolynomial.C_1,
      MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.monomial_mul, mul_one]
    refine Submodule.subset_span ⟨Finsupp.single w 1 + m, ?_, rfl⟩
    rw [weightedDeg_add, weightedDeg_single]
  · simp
  · intro a b _ _ ha hb
    rw [mul_add]
    exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c ha

private lemma symmEquiv_map_symmPiece (k : Type u_k) (V : Type u_V)
    [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] (n : ℕ) :
    Submodule.map (SymmetricAlgebra.equivMvPolynomial (lyndonBasis k V)).toLinearMap
      (OMA.S_mo_259890.symmPiece k V n) = mvPiece k n := by
  let S_eq := SymmetricAlgebra.equivMvPolynomial (lyndonBasis k V)
  apply le_antisymm
  · rw [OMA.S_mo_259890.symmPiece, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨s, ⟨l, hsum, rfl⟩, rfl⟩
    change S_eq (l.map fun p => SymmetricAlgebra.ι k (OMA.S_mo_259890.FreeLieAlgVec k V) p.2.1).prod ∈
      mvPiece k n
    have hgen : ∀ (l' : List (Σ d : ℕ, { x : OMA.S_mo_259890.FreeLieAlgVec k V // x ∈ OMA.S_mo_259890.liePiece k V d })),
        S_eq (l'.map fun p => SymmetricAlgebra.ι k _ p.2.1).prod ∈ mvPiece k (l'.map (·.1)).sum := by
      intro l'
      induction l' with
      | nil =>
          simp only [List.map_nil, List.prod_nil, List.sum_nil, map_one]
          exact Submodule.subset_span ⟨0, by simp [weightedDeg], by simp⟩
      | cons p t iht =>
          simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul]
          have hp_mem : p.2.1 ∈ Submodule.span k { z | ∃ w : LyndonWord (Module.finrank k V),
              w.1.length = p.1 ∧ z = lyndonBasis k V w } := by
            rw [← liePiece_eq_span_lyndonBasis]
            exact p.2.2
          refine Submodule.span_induction
            (p := fun x _ => S_eq (SymmetricAlgebra.ι k _ x) *
              S_eq (t.map fun q => SymmetricAlgebra.ι k _ q.2.1).prod ∈
              mvPiece k (p.1 + (t.map (·.1)).sum))
            ?_ ?_ ?_ ?_ hp_mem
          · rintro _ ⟨w, hwlen, rfl⟩
            rw [SymmetricAlgebra.equivMvPolynomial_ι_apply, ← hwlen]
            exact mvPiece_mul_X w _ _ iht
          · simp
          · intro a b _ _ ha hb
            rw [map_add, map_add, add_mul]
            exact Submodule.add_mem _ ha hb
          · intro c a _ ha
            rw [map_smul, map_smul, smul_mul_assoc]
            exact Submodule.smul_mem _ c ha
    rw [← hsum]
    exact hgen l
  · rw [mvPiece, Submodule.span_le]
    rintro _ ⟨m, hm_deg, rfl⟩
    let l : List (Σ d : ℕ, { x : OMA.S_mo_259890.FreeLieAlgVec k V // x ∈ OMA.S_mo_259890.liePiece k V d }) :=
      (m.support.toList).flatMap fun w =>
        List.replicate (m w) ⟨w.1.length, lyndonBasis k V w, lyndonBasis_mem_liePiece w⟩
    have hl_sum : (l.map (·.1)).sum = n := by
      have hgen : ∀ s : List (LyndonWord (Module.finrank k V)),
          ((s.flatMap fun w => List.replicate (m w)
            (⟨w.1.length, lyndonBasis k V w, lyndonBasis_mem_liePiece w⟩ :
              Σ d : ℕ, { x // x ∈ OMA.S_mo_259890.liePiece k V d })).map (·.1)).sum =
          (s.map fun w => m w * w.1.length).sum := by
        intro s
        induction s with
        | nil => simp
        | cons a t ih => simp [List.flatMap_cons, List.map_replicate, List.sum_replicate, ih]
      rw [← hm_deg, weightedDeg]
      change (l.map (·.1)).sum = ∑ w ∈ m.support, m w * w.1.length
      simp only [l, hgen]
      exact Finset.sum_map_toList m.support (fun w => m w * w.1.length)
    have hl_prod : S_eq (l.map fun p => SymmetricAlgebra.ι k _ p.2.1).prod =
        MvPolynomial.monomial m 1 := by
      have hgen : ∀ s : List (LyndonWord (Module.finrank k V)),
          S_eq ((s.flatMap fun w => List.replicate (m w)
            (⟨w.1.length, lyndonBasis k V w, lyndonBasis_mem_liePiece w⟩ :
              Σ d : ℕ, { x // x ∈ OMA.S_mo_259890.liePiece k V d })).map
                fun p => SymmetricAlgebra.ι k _ p.2.1).prod =
          (s.map fun w => MvPolynomial.X w ^ m w).prod := by
        intro s
        induction s with
        | nil => simp
        | cons a t ih =>
            simp only [List.flatMap_cons, List.map_append, List.prod_append, map_mul, ih,
              List.map_replicate, List.prod_replicate, map_pow,
              SymmetricAlgebra.equivMvPolynomial_ι_apply, List.map_cons, List.prod_cons, S_eq]
      rw [show l = (m.support.toList).flatMap _ from rfl, hgen,
        Finset.prod_map_toList m.support (fun w => MvPolynomial.X (R := k) w ^ m w),
        MvPolynomial.monomial_eq, map_one, one_mul]
      rfl
    rw [← hl_prod]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨l, hl_sum, rfl⟩)

private lemma spanFiber_indep_and_top {ι : Type*} {k : Type u_k} {M : Type*}
    [Field k] [AddCommGroup M] [Module k M] (B : Module.Basis ι k M) (f : ι → ℕ) :
    iSupIndep (fun n : ℕ => Submodule.span k { z | ∃ i : ι, f i = n ∧ z = B i }) ∧
      ⨆ n : ℕ, Submodule.span k { z | ∃ i : ι, f i = n ∧ z = B i } = ⊤ := by
  classical
  constructor
  · rw [iSupIndep]
    intro n
    rw [disjoint_iff_inf_le]
    intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hxn, hx_sup⟩
    have hrepr_eq : ∀ y ∈ Submodule.span k { z | ∃ i : ι, f i = n ∧ z = B i },
        ∀ j : ι, f j ≠ n → B.repr y j = 0 := by
      intro y hy j hj
      refine Submodule.span_induction (p := fun y _ => B.repr y j = 0) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, rfl, rfl⟩
        rw [B.repr_self, Finsupp.single_apply]
        exact if_neg (fun heq => hj (by rw [← heq]))
      · simp
      · intro a b _ _ ha hb; simp [ha, hb]
      · intro c a _ ha; simp [ha]
    have hrepr_ne : ∀ y ∈ ⨆ m ≠ n, Submodule.span k { z | ∃ i : ι, f i = m ∧ z = B i },
        ∀ j : ι, f j = n → B.repr y j = 0 := by
      intro y hy j hj
      let M₂ : Submodule k M :=
        { carrier := { y | B.repr y j = 0 }
          zero_mem' := by simp
          add_mem' := fun {a b} ha hb => by
            change B.repr (a + b) j = 0
            rw [map_add, Finsupp.coe_add, Pi.add_apply, ha, hb, add_zero]
          smul_mem' := fun c a ha => by
            change B.repr (c • a) j = 0
            rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, ha, smul_zero] }
      change y ∈ M₂
      refine iSup_le (fun m => iSup_le fun hmn => Submodule.span_le.mpr ?_) hy
      rintro _ ⟨i, rfl, rfl⟩
      change B.repr (B i) j = 0
      rw [B.repr_self, Finsupp.single_apply]
      exact if_neg (fun heq => hmn (by rw [heq, hj]))
    rw [Submodule.mem_bot]
    apply B.repr.injective
    ext j
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hfj : f j = n
    · exact hrepr_ne x hx_sup j hfj
    · exact hrepr_eq x hxn j hfj
  · rw [eq_top_iff]
    intro x _
    rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.mem_iSup_of_mem (f i) (Submodule.subset_span ⟨i, rfl, rfl⟩)

private noncomputable def spanFiberBasis {ι : Type*} {k : Type u_k} {M : Type*}
    [Field k] [AddCommGroup M] [Module k M] (B : Module.Basis ι k M) (f : ι → ℕ) (n : ℕ) :
    Module.Basis { i : ι // f i = n } k (Submodule.span k { z | ∃ i : ι, f i = n ∧ z = B i }) :=
  Module.Basis.mk
    (v := fun i : { i : ι // f i = n } =>
      (⟨B i.1, Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩ :
        Submodule.span k { z | ∃ i : ι, f i = n ∧ z = B i }))
    (by
      have hli : LinearIndependent k (fun i : { i : ι // f i = n } => B i.1) :=
        B.linearIndependent.comp Subtype.val Subtype.coe_injective
      exact LinearIndependent.of_comp (Submodule.subtype _) hli)
    (by
      rintro ⟨x, hx⟩ _
      refine Submodule.span_induction
        (p := fun y hy => (⟨y, hy⟩ : Submodule.span k { z | ∃ i : ι, f i = n ∧ z = B i }) ∈
          Submodule.span k (Set.range fun i : { i : ι // f i = n } =>
            (⟨B i.1, Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩ :
              Submodule.span k { z | ∃ i : ι, f i = n ∧ z = B i })))
        ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl, rfl⟩
        exact Submodule.subset_span ⟨⟨i, rfl⟩, rfl⟩
      · exact Submodule.zero_mem _
      · intro a b ha hb iha ihb
        exact Submodule.add_mem _ iha ihb
      · intro c a ha iha
        exact Submodule.smul_mem _ c iha)

private lemma algEquiv_map_mul {k A B : Type*} [CommSemiring k] [Semiring A] [Semiring B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) (M N : Submodule k A) :
    Submodule.map e.toLinearMap (M * N) = Submodule.map e.toLinearMap M * Submodule.map e.toLinearMap N := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]
    intro a ha b hb
    simp only [Submodule.mem_comap, AlgEquiv.toLinearMap_apply, map_mul]
    exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem ha) (Submodule.mem_map_of_mem hb)
  · rw [Submodule.mul_le]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x * y, Submodule.mul_mem_mul hx hy, map_mul e x y⟩

private lemma tensorAlg_pow_eq_span_length (k : Type u_k) (V : Type u_V)
    [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] :
    ∀ n : ℕ,
      Submodule.map
        ((TensorAlgebra.equivFreeAlgebra (Module.finBasis k V)).trans
          FreeAlgebra.equivMonoidAlgebraFreeMonoid).toLinearMap
        ((LinearMap.range (TensorAlgebra.ι k : V →ₗ[k] TensorAlgebra k V)) ^ n) =
      Submodule.span k { p : MonoidAlgebra k (FreeMonoid (Fin (Module.finrank k V))) |
        ∃ w : List (Fin (Module.finrank k V)), w.length = n ∧ p = MonoidAlgebra.single (FreeMonoid.ofList w) 1 } := by
  let b := Module.finBasis k V
  let E := (TensorAlgebra.equivFreeAlgebra b).trans FreeAlgebra.equivMonoidAlgebraFreeMonoid
  have hmap_pow : ∀ n : ℕ,
      Submodule.map E.toLinearMap ((LinearMap.range (TensorAlgebra.ι k : V →ₗ[k] TensorAlgebra k V)) ^ n) =
      (Submodule.map E.toLinearMap (LinearMap.range (TensorAlgebra.ι k : V →ₗ[k] TensorAlgebra k V))) ^ n := by
    intro n
    induction n with
    | zero =>
        simp only [pow_zero, Submodule.one_eq_span]
        rw [Submodule.map_span]
        simp [E]
    | succ m ih =>
        rw [pow_succ, pow_succ, algEquiv_map_mul, ih]
  have h1 : Submodule.map E.toLinearMap (LinearMap.range (TensorAlgebra.ι k : V →ₗ[k] TensorAlgebra k V)) =
      Submodule.span k { p | ∃ i : Fin (Module.finrank k V), p = MonoidAlgebra.single (FreeMonoid.of i) 1 } := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, LinearMap.range_le_iff_comap, ← Submodule.comap_comp]
      ext v
      simp only [Submodule.mem_comap, LinearMap.comp_apply, Submodule.mem_top, iff_true]
      change E (TensorAlgebra.ι k v) ∈ _
      have hv : E (TensorAlgebra.ι k v) =
          ∑ i : Fin (Module.finrank k V), b.repr v i • MonoidAlgebra.single (FreeMonoid.of i) (1 : k) := by
        calc
          E (TensorAlgebra.ι k v) = E (TensorAlgebra.ι k (∑ i, b.repr v i • b i)) := by
            rw [b.sum_repr v]
          _ = ∑ i, b.repr v i • E (TensorAlgebra.ι k (b i)) := by
            simp only [map_sum, map_smul]
          _ = ∑ i, b.repr v i • MonoidAlgebra.single (FreeMonoid.of i) (1 : k) := by
            congr 1; ext i
            simp [E, TensorAlgebra.equivFreeAlgebra, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
      rw [hv]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨TensorAlgebra.ι k (b i), LinearMap.mem_range_self _ _, ?_⟩
      simp [E, TensorAlgebra.equivFreeAlgebra, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  intro n
  rw [hmap_pow n, h1]
  induction n with
  | zero =>
      simp only [pow_zero, Submodule.one_eq_span]
      congr 1
      ext p
      constructor
      · intro hp
        rw [Set.mem_singleton_iff] at hp
        exact ⟨[], rfl, hp⟩
      · rintro ⟨w, hw, rfl⟩
        have hw0 : w = [] := List.length_eq_zero_iff.mp hw
        subst hw0
        simp [MonoidAlgebra.one_def]
  | succ m ih =>
      rw [pow_succ, ih, Submodule.span_mul_span]
      congr 1
      ext p
      constructor
      · rintro ⟨a, ⟨w, hw, rfl⟩, b', ⟨i, rfl⟩, rfl⟩
        refine ⟨w ++ [i], by simp [hw], ?_⟩
        dsimp only
        rw [MonoidAlgebra.single_mul_single, mul_one, FreeMonoid.of, ← FreeMonoid.ofList_append]
      · rintro ⟨w, hw, rfl⟩
        have hwne : w ≠ [] := by intro h; simp [h] at hw
        have hlast : w.dropLast ++ [w.getLast hwne] = w := List.dropLast_append_getLast hwne
        refine ⟨MonoidAlgebra.single (FreeMonoid.ofList w.dropLast) 1,
          ⟨w.dropLast, by simp [hw], rfl⟩,
          MonoidAlgebra.single (FreeMonoid.of (w.getLast hwne)) 1,
          ⟨w.getLast hwne, rfl⟩, ?_⟩
        dsimp only
        rw [MonoidAlgebra.single_mul_single, mul_one, FreeMonoid.of, ← FreeMonoid.ofList_append,
          hlast]

end OMA.P_mo_259890

theorem OMA.solution : type_of% @OMA.S_mo_259890.main := by
  intro k V _ _ _ _
  constructor
  · have h_mv := OMA.P_mo_259890.spanFiber_indep_and_top
      (MvPolynomial.basisMonomials (OMA.P_mo_259890.LyndonWord (Module.finrank k V)) k)
      OMA.P_mo_259890.weightedDeg
    have h_mv_eq : (fun n => Submodule.span k { z | ∃ i : OMA.P_mo_259890.LyndonWord (Module.finrank k V) →₀ ℕ,
          OMA.P_mo_259890.weightedDeg i = n ∧
            z = MvPolynomial.basisMonomials (OMA.P_mo_259890.LyndonWord (Module.finrank k V)) k i }) =
        OMA.P_mo_259890.mvPiece (d := Module.finrank k V) k := by
      ext n x
      simp [OMA.P_mo_259890.mvPiece, MvPolynomial.coe_basisMonomials]
    rw [h_mv_eq] at h_mv
    let S_eq := SymmetricAlgebra.equivMvPolynomial (OMA.P_mo_259890.lyndonBasis k V)
    have hmap : ∀ n, Submodule.map S_eq.symm.toLinearMap
        (OMA.P_mo_259890.mvPiece (d := Module.finrank k V) k n) =
        OMA.S_mo_259890.symmPiece k V n := by
      intro n
      rw [← OMA.P_mo_259890.symmEquiv_map_symmPiece k V n, ← Submodule.map_comp]
      have hcomp : S_eq.symm.toLinearMap.comp S_eq.toLinearMap = LinearMap.id := by
        ext x
        simp
      rw [hcomp, Submodule.map_id]
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · have hind := LinearMap.iSupIndep_map S_eq.symm.toLinearMap S_eq.symm.injective h_mv.1
      simpa [hmap] using hind
    · have htop : ⨆ n, Submodule.map S_eq.symm.toLinearMap
          (OMA.P_mo_259890.mvPiece (d := Module.finrank k V) k n) = ⊤ := by
        rw [← Submodule.map_iSup, h_mv.2, Submodule.map_top]
        exact LinearMap.range_eq_top.mpr S_eq.symm.surjective
      simpa [hmap] using htop
  · intro n
    let d := Module.finrank k V
    let b := Module.finBasis k V
    let E_ta := (TensorAlgebra.equivFreeAlgebra b).trans FreeAlgebra.equivMonoidAlgebraFreeMonoid
    let B_ta_all : Module.Basis (List (Fin d)) k (MonoidAlgebra k (FreeMonoid (Fin d))) :=
      Finsupp.basisSingleOne.map
        ((Finsupp.domLCongr FreeMonoid.ofList).trans (MonoidAlgebra.coeffLinearEquiv k).symm)
    let B_ta_n := OMA.P_mo_259890.spanFiberBasis B_ta_all List.length n
    have h_ta_eq : (Submodule.span k { z | ∃ w : List (Fin d), w.length = n ∧ z = B_ta_all w }) =
        Submodule.map E_ta.toLinearMap ((LinearMap.range (TensorAlgebra.ι k : V →ₗ[k] TensorAlgebra k V)) ^ n) := by
      rw [OMA.P_mo_259890.tensorAlg_pow_eq_span_length k V n]
      congr 1
      ext p
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, by simp [B_ta_all, Finsupp.basisSingleOne, MonoidAlgebra.coeffLinearEquiv]⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, by simp [B_ta_all, Finsupp.basisSingleOne, MonoidAlgebra.coeffLinearEquiv]⟩
    let eq_ta : ↥((LinearMap.range (TensorAlgebra.ι k : V →ₗ[k] TensorAlgebra k V)) ^ n) ≃ₗ[k]
        ↥(Submodule.span k { z | ∃ w : List (Fin d), w.length = n ∧ z = B_ta_all w }) :=
      (E_ta.toLinearEquiv.submoduleMap _).trans (LinearEquiv.ofEq _ _ h_ta_eq.symm)
    let S_eq := SymmetricAlgebra.equivMvPolynomial (OMA.P_mo_259890.lyndonBasis k V)
    let B_mv_all := MvPolynomial.basisMonomials (OMA.P_mo_259890.LyndonWord d) k
    let B_mv_n := OMA.P_mo_259890.spanFiberBasis B_mv_all OMA.P_mo_259890.weightedDeg n
    have h_mv_eq : (Submodule.span k { z | ∃ m : OMA.P_mo_259890.LyndonWord d →₀ ℕ,
          OMA.P_mo_259890.weightedDeg m = n ∧ z = B_mv_all m }) =
        Submodule.map S_eq.toLinearMap (OMA.S_mo_259890.symmPiece k V n) := by
      rw [OMA.P_mo_259890.symmEquiv_map_symmPiece k V n, OMA.P_mo_259890.mvPiece]
      congr 1
    let eq_symm : ↥(OMA.S_mo_259890.symmPiece k V n) ≃ₗ[k]
        ↥(Submodule.span k { z | ∃ m : OMA.P_mo_259890.LyndonWord d →₀ ℕ,
          OMA.P_mo_259890.weightedDeg m = n ∧ z = B_mv_all m }) :=
      (S_eq.toLinearEquiv.submoduleMap _).trans (LinearEquiv.ofEq _ _ h_mv_eq.symm)
    exact ⟨eq_ta.trans ((B_ta_n.equiv B_mv_n (OMA.P_mo_259890.cflEquiv d n)).trans eq_symm.symm)⟩
