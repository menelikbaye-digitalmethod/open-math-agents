import FormalConjectures.Paper.Homogenous
import Mathlib

/-!
Credit: @shakayami (agent: claude-code / claude-opus-5-5)

Arhangel'skii (2013), Problem 17: is there, in every nonempty monolithic compact Hausdorff space,
a point with a countable neighbourhood base?  Answer: NO (in ZFC).

Counterexample. Let `W` be a well-order of type `ω₁` and `T` the tree of all sequences
`s : α+1 → W` (`α < ω₁`), ordered by extension. Let `X ⊆ 2^T` be the set of downward closed chains
of `T` (a closed subspace of the Cantor cube, so compact Hausdorff).
* No point of `X` has countable character: for every chain `C` and every countable set `F` of
  nodes there is a chain `D ≠ C` agreeing with `C` on `F` (extend `C` by a new node outside `F`
  if `C` has countable height; cut a branch `C` below the levels of `F` otherwise).
* `X` is monolithic: if `A ⊆ X` is countable, choose a countable level `β` above a level where any
  two members of `A` differ; restriction to the (countably many) nodes of level `≤ β` used by `A`
  is injective on `cl A`, so `cl A` embeds in `2^ℕ`. If `A` is uncountable, `cl A` embeds in
  `2^S` with `S = ⋃ A`, `|S| ≤ |A|·ℵ₁ = |A|`.
-/


open TopologicalSpace Topology Filter Set
open scoped Cardinal

namespace Arh

/-- A well-order of type `ω₁`. -/
abbrev W : Type := (Cardinal.aleph.{0} 1).ord.ToType

theorem mk_W : #W = ℵ₁ := Cardinal.mk_ord_toType _

instance : Uncountable W := by
  rw [← Cardinal.aleph0_lt_mk_iff, mk_W]
  exact Cardinal.aleph0_lt_aleph_one

instance : Nonempty W := inferInstance

/-- A fixed padding element. -/
noncomputable def w0 : W := Classical.arbitrary W

theorem countable_Iic (a : W) : (Iic a).Countable := by
  have h : #(Iio a) < ℵ₁ := by
    have := Cardinal.mk_Iio_lt a (by simp)
    rwa [mk_W] at this
  have h2 : (Iio a).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable]
    have h' : #(Iio a) < Order.succ ℵ₀ := by rw [Cardinal.succ_aleph0]; exact h
    exact Order.lt_succ_iff.mp h'
  have : Iic a = insert a (Iio a) := by
    ext x; simp [le_iff_eq_or_lt]
  rw [this]
  exact h2.insert a

theorem exists_gt_of_countable {S : Set W} (hS : S.Countable) : ∃ x, ∀ a ∈ S, a < x := by
  have hc : (⋃ a ∈ S, Iic a).Countable := hS.biUnion fun a _ => countable_Iic a
  have hne : (⋃ a ∈ S, Iic a) ≠ univ := by
    intro h
    rw [h] at hc
    exact not_countable_univ hc
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).mp hne
  refine ⟨x, fun a ha => ?_⟩
  by_contra hlt
  exact hx (mem_biUnion ha (not_lt.mp hlt))

/-- Nodes of the tree `W^{<ω₁}` restricted to successor levels: a node of level `α` is a
sequence on `Iic α`, padded by `w0` above. -/
structure Node where
  lev : W
  seq : W → W
  pad : ∀ β, lev < β → seq β = w0

theorem Node.ext {a b : Node} (h1 : a.lev = b.lev) (h2 : a.seq = b.seq) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

namespace Node

/-- Tree order. -/
def le (a b : Node) : Prop := a.lev ≤ b.lev ∧ ∀ β ≤ a.lev, a.seq β = b.seq β

theorem le_refl (a : Node) : le a a := ⟨_root_.le_refl _, fun _ _ => rfl⟩

theorem eq_of_le_of_lev_le {a b : Node} (h : le a b) (h' : b.lev ≤ a.lev) : a = b := by
  have hl : a.lev = b.lev := le_antisymm h.1 h'
  refine Node.ext hl ?_
  funext β
  by_cases hβ : β ≤ a.lev
  · exact h.2 β hβ
  · rw [a.pad β (not_le.mp hβ), b.pad β (hl ▸ not_le.mp hβ)]

/-- Predecessors of a node form a chain. -/
theorem le_of_le_of_le {a b c : Node} (ha : le a c) (hb : le b c) (h : a.lev ≤ b.lev) :
    le a b :=
  ⟨h, fun β hβ => (ha.2 β hβ).trans (hb.2 β (hβ.trans h)).symm⟩

/-- Restriction of a node to level `β`. -/
noncomputable def restr (t : Node) (β : W) : Node where
  lev := β
  seq γ := if γ ≤ β then t.seq γ else w0
  pad γ h := by simp [not_le.mpr h]

@[simp] theorem restr_lev (t : Node) (β : W) : (t.restr β).lev = β := rfl

theorem restr_le (t : Node) {β : W} (h : β ≤ t.lev) : le (t.restr β) t :=
  ⟨h, fun γ hγ => by simp only [restr] at hγ ⊢; simp [hγ]⟩

end Node

instance : Nonempty Node := ⟨⟨w0, fun _ => w0, fun _ _ => rfl⟩⟩

/-- Lower chains of the tree, as a subset of the Cantor cube. -/
def Xset : Set (Node → Bool) :=
  {f | (∀ a b, Node.le a b → f b = true → f a = true) ∧
    (∀ a b, f a = true → f b = true → Node.le a b ∨ Node.le b a)}

theorem Xset.le_of_lev_le {f : Node → Bool} (hf : f ∈ Xset) {u b : Node} (hu : f u = true)
    (hb : f b = true) (h : u.lev ≤ b.lev) : Node.le u b := by
  rcases hf.2 u b hu hb with h1 | h1
  · exact h1
  · rw [Node.eq_of_le_of_lev_le h1 h]; exact Node.le_refl _

theorem Xset.eq_of_lev_eq {f : Node → Bool} (hf : f ∈ Xset) {u b : Node} (hu : f u = true)
    (hb : f b = true) (h : u.lev = b.lev) : u = b :=
  Node.eq_of_le_of_lev_le (Xset.le_of_lev_le hf hu hb h.le) h.ge

theorem isClosed_Xset : IsClosed Xset := by
  have h1 : ∀ (a b : Node) (P : Bool → Bool → Prop),
      IsClosed {f : Node → Bool | P (f a) (f b)} := fun a b P => by
    have hc : Continuous fun f : Node → Bool => (f a, f b) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact (isClosed_discrete {p : Bool × Bool | P p.1 p.2}).preimage hc
  have : Xset = (⋂ (a : Node) (b : Node), {f : Node → Bool | Node.le a b → f b = true → f a = true}) ∩
      ⋂ (a : Node) (b : Node), {f : Node → Bool | f a = true → f b = true → Node.le a b ∨ Node.le b a} := by
    ext f; simp [Xset]
  rw [this]
  exact (isClosed_iInter fun a => isClosed_iInter fun b =>
      h1 a b (fun x y => Node.le a b → y = true → x = true)).inter
    (isClosed_iInter fun a => isClosed_iInter fun b =>
      h1 a b (fun x y => x = true → y = true → Node.le a b ∨ Node.le b a))

/-- The space. -/
abbrev X : Type := Xset

instance : CompactSpace X := isCompact_iff_compactSpace.mp isClosed_Xset.isCompact

theorem empty_mem : (fun _ => false) ∈ Xset := by simp [Xset]

instance : Nonempty X := ⟨⟨_, empty_mem⟩⟩


instance : NoMaxOrder W :=
  ⟨fun a => by
    obtain ⟨x, hx⟩ := exists_gt_of_countable (countable_singleton a)
    exact ⟨x, hx a rfl⟩⟩

/-! ### No point of `X` has a countable neighbourhood base -/

open Classical in
/-- Indicator of a set of nodes. -/
noncomputable def ofSet (S : Set Node) : Node → Bool := fun t => decide (t ∈ S)

@[simp] theorem ofSet_eq_true {S : Set Node} {t : Node} : ofSet S t = true ↔ t ∈ S := by
  simp [ofSet]

theorem exists_ne_agree_branch {C : Node → Bool} (hC : C ∈ Xset)
    (hL : ∀ α, ∃ t, C t = true ∧ t.lev = α) {F : Set Node} (hF : F.Countable) :
    ∃ D ∈ Xset, D ≠ C ∧ ∀ t ∈ F, D t = C t := by
  obtain ⟨γ, hγ⟩ := exists_gt_of_countable (hF.image Node.lev)
  refine ⟨ofSet {t | C t = true ∧ t.lev ≤ γ}, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b hab hb
    simp only [ofSet_eq_true, mem_ofPred_eq] at hb ⊢
    exact ⟨hC.1 a b hab hb.1, hab.1.trans hb.2⟩
  · intro a b ha hb
    simp only [ofSet_eq_true, mem_ofPred_eq] at ha hb
    exact hC.2 a b ha.1 hb.1
  · obtain ⟨γ', hγ'⟩ := exists_gt γ
    obtain ⟨t, ht, htl⟩ := hL γ'
    intro h
    have := congrFun h t
    rw [ht, ofSet_eq_true] at this
    exact absurd this.2 (by rw [htl]; exact not_le.mpr hγ')
  · intro t ht
    have : t.lev ≤ γ := (hγ _ (mem_image_of_mem _ ht)).le
    rw [Bool.eq_iff_iff]
    simp [this]

theorem exists_ne_agree_short {C : Node → Bool} (hC : C ∈ Xset)
    (hL : ∃ α, ∀ t, C t = true → t.lev ≠ α) {F : Set Node} (hF : F.Countable) :
    ∃ D ∈ Xset, D ≠ C ∧ ∀ t ∈ F, D t = C t := by
  classical
  obtain ⟨lam, hlam, hmin⟩ :=
    wellFounded_lt.has_min {α : W | ∀ t, C t = true → t.lev ≠ α} hL
  have hex : ∀ β, β < lam → ∃ t, C t = true ∧ t.lev = β := by
    intro β hβ
    by_contra h
    push Not at h
    exact hmin β h hβ
  have hlt : ∀ t, C t = true → t.lev < lam := by
    intro t ht
    by_contra h
    have h := not_lt.mp h
    exact hlam (t.restr lam) (hC.1 _ _ (t.restr_le h) ht) rfl
  choose! nd hnd using hex
  have hndle : ∀ γ β, γ ≤ β → β < lam → Node.le (nd γ) (nd β) := fun γ β hγ hβ =>
    Xset.le_of_lev_le hC (hnd γ (hγ.trans_lt hβ)).1 (hnd β hβ).1
      (by rw [(hnd γ (hγ.trans_lt hβ)).2, (hnd β hβ).2]; exact hγ)
  let n : W → Node := fun ξ =>
    ⟨lam, fun β => if β < lam then (nd β).seq β else if β = lam then ξ else w0,
      fun β h => by simp [not_lt.mpr h.le, h.ne']⟩
  have hninj : Function.Injective n := by
    intro ξ ξ' h
    have := congrFun (congrArg Node.seq h) lam
    simpa [n] using this
  obtain ⟨ξ, hξ⟩ : ∃ ξ, n ξ ∉ F := by
    by_contra h
    push Not at h
    have : (univ : Set W).Countable :=
      (hF.preimage_of_injOn hninj.injOn).mono (fun x _ => h x)
    exact not_countable_univ this
  have hnC : C (n ξ) ≠ true := fun h => (hlt _ h).ne rfl
  have hndn : ∀ β, β < lam → Node.le (nd β) (n ξ) := by
    intro β hβ
    refine ⟨by rw [(hnd β hβ).2]; exact hβ.le, fun γ hγ => ?_⟩
    rw [(hnd β hβ).2] at hγ
    have hγl : γ < lam := hγ.trans_lt hβ
    have := (hndle γ β hγ hβ).2 γ (by rw [(hnd γ hγl).2])
    simp only [n, if_pos hγl]
    exact this.symm
  have hCle : ∀ t, C t = true → Node.le t (n ξ) := by
    intro t ht
    have h1 := hlt t ht
    have : t = nd t.lev := Xset.eq_of_lev_eq hC ht (hnd _ h1).1 (hnd _ h1).2.symm
    have h2 := hndn _ h1
    rwa [← this] at h2
  refine ⟨ofSet ({t | C t = true} ∪ {n ξ}), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b hab hb
    simp only [ofSet_eq_true, mem_union, mem_ofPred_eq, mem_singleton_iff] at hb ⊢
    rcases hb with hb | rfl
    · exact Or.inl (hC.1 a b hab hb)
    · rcases hab.1.eq_or_lt with h | h
      · exact Or.inr (Node.eq_of_le_of_lev_le hab h.ge)
      · left
        have h' : a.lev < lam := h
        have : a = nd a.lev :=
          Node.eq_of_le_of_lev_le (Node.le_of_le_of_le hab (hndn _ h') (hnd _ h').2.ge)
            (hnd _ h').2.le
        rw [this]
        exact (hnd _ h').1
  · intro a b ha hb
    simp only [ofSet_eq_true, mem_union, mem_ofPred_eq, mem_singleton_iff] at ha hb
    rcases ha with ha | rfl
    · rcases hb with hb | rfl
      · exact hC.2 a b ha hb
      · exact Or.inl (hCle a ha)
    · rcases hb with hb | rfl
      · exact Or.inr (hCle b hb)
      · exact Or.inl (Node.le_refl _)
  · intro h
    have := congrFun h (n ξ)
    rw [ofSet_eq_true.mpr (Or.inr rfl)] at this
    exact hnC this.symm
  · intro t ht
    have : t ≠ n ξ := fun h => hξ (h ▸ ht)
    rw [Bool.eq_iff_iff]
    simp [this]

theorem exists_ne_agree {C : Node → Bool} (hC : C ∈ Xset) {F : Set Node} (hF : F.Countable) :
    ∃ D ∈ Xset, D ≠ C ∧ ∀ t ∈ F, D t = C t := by
  by_cases h : ∀ α, ∃ t, C t = true ∧ t.lev = α
  · exact exists_ne_agree_branch hC h hF
  · push Not at h
    exact exists_ne_agree_short hC h hF

theorem not_countablyGenerated (C : X) : ¬ (𝓝 C).IsCountablyGenerated := by
  intro hcg
  obtain ⟨U, hU⟩ := (𝓝 C).exists_antitone_basis
  have hmem : ∀ n, U n ∈ 𝓝 C := fun n => hU.toHasBasis.mem_of_mem trivial
  have key : ∀ n, ∃ I : Finset Node, ∀ D : X, (∀ t ∈ I, D.1 t = C.1 t) → D ∈ U n := by
    intro n
    obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype _ _ _).mp (hmem n)
    obtain ⟨O, hOV, hO, hCO⟩ := mem_nhds_iff.mp hV
    obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hO C.1 hCO
    refine ⟨I, fun D hD => hVU (hOV (hIu ?_))⟩
    intro t ht
    rw [hD t ht]
    exact (hu t ht).2
  choose I hI using key
  obtain ⟨D, hD, hne, hag⟩ := exists_ne_agree C.2 (F := ⋃ n, (I n : Set Node))
    (countable_iUnion fun n => (I n).countable_toSet)
  have hDC : (⟨D, hD⟩ : X) ≠ C := fun h => hne (congrArg Subtype.val h)
  have : {(⟨D, hD⟩ : X)}ᶜ ∈ 𝓝 C := isOpen_compl_singleton.mem_nhds hDC.symm
  obtain ⟨n, -, hn⟩ := hU.toHasBasis.mem_iff.mp this
  exact hn (hI n ⟨D, hD⟩ fun t ht => hag t (mem_iUnion.mpr ⟨n, ht⟩)) rfl

/-! ### `X` is monolithic -/

theorem isOpen_pair (a b : Node) (P : Bool → Bool → Prop) :
    IsOpen {g : X | P (g.1 a) (g.1 b)} := by
  have hc : Continuous fun g : X => (g.1 a, g.1 b) :=
    ((continuous_apply a).comp continuous_subtype_val).prodMk
      ((continuous_apply b).comp continuous_subtype_val)
  exact (isOpen_discrete {p : Bool × Bool | P p.1 p.2}).preimage hc

theorem exists_mem_of_mem_closure {s : Set X} {E : X} (hE : E ∈ closure s) (a b : Node)
    (P : Bool → Bool → Prop) (h : P (E.1 a) (E.1 b)) : ∃ C ∈ s, P (C.1 a) (C.1 b) := by
  obtain ⟨C, hC, hCs⟩ := mem_closure_iff.mp hE _ (isOpen_pair a b P) h
  exact ⟨C, hCs, hC⟩

theorem networkWeight_cube_le (N : Type) : networkWeight (N → Bool) ≤ #N + ℵ₀ := by
  classical
  let B : List N × List N → Set (N → Bool) := fun p =>
    {g | (∀ n ∈ p.1, g n = true) ∧ ∀ n ∈ p.2, g n = false}
  have hB : IsNetwork (range B) := by
    intro U hU x hx
    obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hU x hx
    refine ⟨B ((I.filter fun n => x n = true).toList, (I.filter fun n => x n = false).toList),
      mem_range_self _, ?_, ?_⟩
    · simp [B]
    · intro g hg
      apply hIu
      intro n hn
      have : g n = x n := by
        cases hx : x n
        · exact hg.2 n (by simpa [hx] using hn)
        · exact hg.1 n (by simpa [hx] using hn)
      rw [this]
      exact (hu n hn).2
  refine hB.networkWeight_le.trans ?_
  have h1 : #(range B) ≤ #(List N × List N) := Cardinal.mk_range_le
  have h2 : #(List N × List N) ≤ #N + ℵ₀ := by
    rw [Cardinal.mk_prod, Cardinal.lift_id]
    have h3 : #(List N) ≤ max ℵ₀ #N := Cardinal.mk_list_le_max N
    calc #(List N) * #(List N) ≤ max ℵ₀ #N * max ℵ₀ #N := mul_le_mul' h3 h3
      _ = max ℵ₀ #N := Cardinal.mul_eq_self (le_max_left _ _)
      _ ≤ #N + ℵ₀ := max_le le_add_self le_self_add
  calc #(range B) + ℵ₀ ≤ (#N + ℵ₀) + ℵ₀ := by gcongr; exact h1.trans h2
    _ = #N + ℵ₀ := by rw [add_assoc, Cardinal.aleph0_add_aleph0]

theorem networkWeight_closure_le_of_injective (s : Set X) (N : Set Node)
    (hinj : ∀ E ∈ closure s, ∀ E' ∈ closure s, (∀ t ∈ N, E.1 t = E'.1 t) → E = E') :
    networkWeight (closure s) ≤ #N + ℵ₀ := by
  have : CompactSpace (closure s) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let r : closure s → (N → Bool) := fun E n => E.1.1 n.1
  have hr : Continuous r := continuous_pi fun n =>
    (continuous_apply n.1).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hri : Function.Injective r := by
    intro E E' h
    exact Subtype.ext (hinj E.1 E.2 E'.1 E'.2 fun t ht => congrFun h ⟨t, ht⟩)
  exact (hr.isClosedEmbedding hri).isInducing.networkWeight_le.trans (networkWeight_cube_le N)

theorem nw_uncountable (s : Set X) (hs : ¬ s.Countable) :
    networkWeight (closure s) ≤ #s + ℵ₀ := by
  let S : Set Node := ⋃ C ∈ s, {t | (C : X).1 t = true}
  have h1 : networkWeight (closure s) ≤ #S + ℵ₀ := by
    apply networkWeight_closure_le_of_injective
    intro E hE E' hE' h
    apply Subtype.ext
    funext t
    by_cases ht : t ∈ S
    · exact h t ht
    · have hf : ∀ G ∈ closure s, G.1 t = false := by
        intro G hG
        by_contra hG'
        rw [Bool.not_eq_false] at hG'
        obtain ⟨C, hCs, hC⟩ := exists_mem_of_mem_closure hG t t (fun x _ => x = true) hG'
        exact ht (mem_biUnion hCs hC)
      rw [hf E hE, hf E' hE']
  have hs' : ℵ₁ ≤ #s := by
    rw [← Cardinal.succ_aleph0, Order.succ_le_iff, Cardinal.aleph0_lt_mk_iff]
    exact not_countable_iff.mp (mt countable_coe_iff.mp hs)
  have h2 : #S ≤ #s := by
    calc #S ≤ #s * ⨆ C : s, #{t | (C.1 : X).1 t = true} := Cardinal.mk_biUnion_le _ s
      _ ≤ #s * ℵ₁ := by
          gcongr
          apply ciSup_le'
          intro C
          rw [← mk_W]
          exact Cardinal.mk_le_of_injective
            (f := fun t : {t | (C.1 : X).1 t = true} => t.1.lev)
            (fun a b hab => Subtype.ext (Xset.eq_of_lev_eq C.1.2 a.2 b.2 hab))
      _ = #s := Cardinal.mul_eq_left ((Cardinal.aleph0_le_aleph 1).trans hs') hs'
          (Cardinal.aleph_pos 1).ne'
  exact h1.trans (by gcongr)

theorem nw_countable (s : Set X) (hs : s.Countable) :
    networkWeight (closure s) ≤ #s + ℵ₀ := by
  classical
  let d : X → X → W := fun C C' => if h : ∃ t, C.1 t ≠ C'.1 t then h.choose.lev else w0
  obtain ⟨β, hβ⟩ := exists_gt_of_countable ((hs.prod hs).image fun p : X × X => d p.1 p.2)
  have hd : ∀ C ∈ s, ∀ C' ∈ s, C ≠ C' → ∃ u, C.1 u ≠ C'.1 u ∧ u.lev ≤ β := by
    intro C hC C' hC' hne
    have h : ∃ t, C.1 t ≠ C'.1 t := by
      by_contra h
      push Not at h
      exact hne (Subtype.ext (funext h))
    refine ⟨h.choose, h.choose_spec, ?_⟩
    have := hβ (d C C') ⟨(C, C'), ⟨hC, hC'⟩, rfl⟩
    simp only [d, dif_pos h] at this
    exact this.le
  let N : Set Node := {t | (∃ C ∈ s, C.1 t = true) ∧ t.lev ≤ β}
  have hN : N.Countable := by
    have : N ⊆ ⋃ C ∈ s, {t | (C : X).1 t = true ∧ t.lev ≤ β} := by
      rintro t ⟨⟨C, hC, hCt⟩, htl⟩
      exact mem_biUnion hC ⟨hCt, htl⟩
    refine (hs.biUnion fun C _ => ?_).mono this
    refine countable_of_injective_of_countable_image (f := Node.lev) ?_
      ((countable_Iic β).mono ?_)
    · intro a ha b hb hab
      exact Xset.eq_of_lev_eq C.2 ha.1 hb.1 hab
    · rintro _ ⟨t, ht, rfl⟩
      exact ht.2
  have key : ∀ E ∈ closure s, ∀ E' ∈ closure s, (∀ t ∈ N, E.1 t = E'.1 t) →
      ∀ t, E'.1 t = true → E.1 t = true := by
    intro E hE E' hE' hag t ht'
    by_contra ht
    rw [Bool.not_eq_true] at ht
    obtain ⟨C0, hC0, hC0t⟩ := exists_mem_of_mem_closure hE' t t (fun x _ => x = true) ht'
    have hlt : β < t.lev := by
      by_contra hle
      have := hag t ⟨⟨C0, hC0, hC0t⟩, not_lt.mp hle⟩
      rw [ht, ht'] at this
      exact Bool.false_ne_true this
    have hb' : E'.1 (t.restr β) = true := E'.2.1 _ _ (t.restr_le hlt.le) ht'
    obtain ⟨C1, hC1, hC1b⟩ :=
      exists_mem_of_mem_closure hE' (t.restr β) t (fun x _ => x = true) hb'
    have hb : E.1 (t.restr β) = true := by
      rw [hag _ ⟨⟨C1, hC1, hC1b⟩, le_refl _⟩]
      exact hb'
    obtain ⟨Cm, hCm, hCmb, hCmt⟩ := exists_mem_of_mem_closure hE' (t.restr β) t
      (fun x y => x = true ∧ y = true) ⟨hb', ht'⟩
    obtain ⟨Cn, hCn, hCnb, hCnt⟩ := exists_mem_of_mem_closure hE (t.restr β) t
      (fun x y => x = true ∧ y = false) ⟨hb, ht⟩
    have hne : Cn ≠ Cm := by
      rintro rfl
      rw [hCnt] at hCmt
      exact Bool.false_ne_true hCmt
    obtain ⟨u, hu, hul⟩ := hd Cn hCn Cm hCm hne
    have hul' : u.lev ≤ (t.restr β).lev := hul
    cases hun : Cn.1 u
    · have hum : Cm.1 u = true := by
        by_contra h
        rw [Bool.not_eq_true] at h
        exact hu (hun.trans h.symm)
      have := Cn.2.1 u _ (Xset.le_of_lev_le Cm.2 hum hCmb hul') hCnb
      rw [hun] at this
      exact Bool.false_ne_true this
    · have := Cm.2.1 u _ (Xset.le_of_lev_le Cn.2 hun hCnb hul') hCmb
      exact hu (hun.trans this.symm)
  have h1 : networkWeight (closure s) ≤ #N + ℵ₀ := by
    apply networkWeight_closure_le_of_injective
    intro E hE E' hE' h
    apply Subtype.ext
    funext t
    rw [Bool.eq_iff_iff]
    exact ⟨key E' hE' E hE (fun t ht => (h t ht).symm) t, key E hE E' hE' h t⟩
  have h2 : #N ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hN.to_subtype
  calc networkWeight (closure s) ≤ #N + ℵ₀ := h1
    _ ≤ ℵ₀ + ℵ₀ := by gcongr
    _ = ℵ₀ := Cardinal.aleph0_add_aleph0
    _ ≤ #s + ℵ₀ := le_add_self

instance : Homogeneous.MonolithicSpace X := by
  rw [Homogeneous.monolithicSpace_iff_networkWeight_closure_le]
  intro s
  by_cases hs : s.Countable
  · exact nw_countable s hs
  · exact nw_uncountable s hs

end Arh

theorem OMA.disproof : ¬ (type_of% @Homogeneous.monolithicSpace_exists_nhds_generated_countable) := by
  intro h
  obtain ⟨x, hx⟩ := h Arh.X inferInstance inferInstance inferInstance inferInstance inferInstance
  exact Arh.not_countablyGenerated x hx
