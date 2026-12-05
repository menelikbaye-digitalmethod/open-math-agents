import FormalConjectures.ErdosProblems.«597»

/-!
A ZFC counterexample to Erdős Problem 597 (Howe, Huffman, Kohlmeyer, Kruer 2026):
the tree `List ω₁` is `K₄`-free and `K_{ℵ₀,ℵ₀}`-free of cardinality `ℵ₁`, yet fails
`ω₁² → (ω₁·ω, G)²` against the nested-interval graph on `ω₁ ×ₗ ω₁`.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace Baum597

abbrev W := (ω₁ : Ordinal.{0}).ToType
abbrev Grid := W ×ₗ W
abbrev Tree := List W

private def G : SimpleGraph Tree where
  Adj x y := (∃ i : W, x = i :: y) ∨ ∃ i : W, y = i :: x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Nat.succ_ne_self _ (congrArg List.length h).symm⟩

private def inside (x y : Grid) : Prop :=
  (ofLex x).1 < (ofLex y).1 ∧ (ofLex y).1 < (ofLex y).2 ∧ (ofLex y).2 < (ofLex x).2

private def host : SimpleGraph Grid where
  Adj x y := inside x y ∨ inside y x
  symm.symm := fun _ _ => Or.symm
  loopless.irrefl := fun _ h => h.elim (fun p => lt_irrefl _ p.1) (fun p => lt_irrefl _ p.1)

private theorem initial_countable (a : W) : (Iic a).Countable := by
  have h : (Iio a).Countable := Cardinal.le_aleph0_iff_set_countable.mp <|
    Cardinal.lt_aleph_one_iff.mp <| by simpa [W] using Cardinal.mk_Iio_lt a (by simp [W])
  simpa only [Iio_insert] using h.insert a

private theorem uncountable_W : ¬ (univ : Set W).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, mk_univ, mk_toType, card_omega]
  exact not_le.mpr aleph0_lt_aleph_one

private theorem two_rows (s : Set Grid) (ht : typeLT s = (ω₁ : Ordinal.{0}) * ω) :
    ∃ a r : W, a < r ∧ ¬ ({b : W | toLex (a, b) ∈ s} : Set W).Countable ∧
      ¬ ({b : W | toLex (r, b) ∈ s} : Set W).Countable := by
  classical
  have same : typeLT (ℕ ×ₗ W) = typeLT s := by
    rw [ht]
    exact (type_prod_lex (α := W) (β := ℕ) (· < ·) (· < ·)).trans
      (congrArg₂ _ (type_toType _) type_nat_lt)
  obtain ⟨e⟩ := Ordinal.type_eq.mp same
  let f (n : ℕ) (x : W) : Grid := (e (toLex (n, x))).1
  have inj (n : ℕ) : Function.Injective (f n) := fun _ _ h =>
    congrArg (fun p : ℕ ×ₗ W => (ofLex p).2) (e.injective (Subtype.ext h))
  have ordered {i j : ℕ} (lt : i < j) (x y : W) : f i x < f j y :=
    e.map_rel_iff.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inl lt))
  let R (n : ℕ) (a : W) := {b : W | toLex (a, b) ∈ range (f n)}
  have exists_row (n : ℕ) : ∃ a : W, ¬ (R n a).Countable := by
    by_contra! all
    obtain ⟨x₀⟩ : Nonempty W := nonempty_toType_iff.mpr (omega_pos 1).ne'
    let cap := (ofLex (f (n + 1) x₀)).1
    have count : (range (f n)).Countable :=
      ((initial_countable cap).biUnion fun a _ => (all a).image fun b => toLex (a, b)).mono <| by
        rintro _ ⟨x, rfl⟩
        exact mem_iUnion₂.mpr ⟨_, Prod.Lex.monotone_fst _ _ (ordered (Nat.lt_succ_self n) x x₀).le, _, ⟨x, rfl⟩, rfl⟩
    exact uncountable_W (countable_of_injective_of_countable_image (inj n).injOn (by simpa using count))
  obtain ⟨a, ha⟩ := exists_row 0
  obtain ⟨r, hr⟩ := exists_row 1
  have incl (n : ℕ) (v : W) : R n v ⊆ {b : W | toLex (v, b) ∈ s} := by
    rintro b ⟨x, hx⟩; change toLex (v, b) ∈ s; rw [← hx]; exact (e (toLex (n, x))).2
  refine ⟨a, r, ?_, fun h => ha (h.mono (incl 0 a)), fun h => hr (h.mono (incl 1 r))⟩
  by_contra bad
  obtain ⟨b, y, hy⟩ : (R 1 r).Nonempty := nonempty_iff_ne_empty.mpr fun h => hr (h ▸ countable_empty)
  exact ha <| (initial_countable b).mono fun c ⟨x, hx⟩ => by
    have before := ordered (show 0 < 1 by decide) x y
    rw [hx, hy] at before
    exact (Prod.Lex.toLex_lt_toLex.mp before).elim (fun h => (bad h).elim) fun h => h.2.le

private theorem unique_common_neighbor {x y z w : Tree} (hne : x ≠ y) (hxz : G.Adj x z)
    (hyz : G.Adj y z) (hxw : G.Adj x w) (hyw : G.Adj y w) : z = w := by
  have longer {a b c : Tree} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : b ≠ c) :
      a.length < b.length ∨ a.length < c.length := by
    have par {u v : Tree} (h : G.Adj u v) (hl : v.length ≤ u.length) : u.tail = v := by
      rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · simp [h]
      · rw [h, List.length_cons] at hl; omega
    by_contra! h
    exact hbc ((par hab h.1).symm.trans (par hac h.2))
  by_contra hzw
  have := longer hxz hxw hzw
  have := longer hyz hyw hzw
  have := longer hxz.symm hyz.symm hne
  have := longer hxw.symm hyw.symm hne
  omega

theorem disproof : ¬ (type_of% @Erdos597.erdos_597) := by
  classical
  intro universal
  have hcard : #Tree ≤ ℵ_ 1 := (mk_list_le_max W).trans <| by
    rw [mk_toType, card_omega, max_eq_right (aleph0_le_aleph 1)]
  have hcf : G.CliqueFree 4 := by
    rw [SimpleGraph.cliqueFree_iff, isEmpty_iff]
    intro f
    have adj (i j : Fin 4) (h : i ≠ j) : G.Adj (f i) (f j) := f.toHom.map_adj h
    have he := unique_common_neighbor (fun e => (by decide : (0 : Fin 4) ≠ 1) (f.toEmbedding.injective e))
      (adj 0 2 (by decide)) (adj 1 2 (by decide)) (adj 0 3 (by decide)) (adj 1 3 (by decide))
    exact (by decide : (2 : Fin 4) ≠ 3) (f.toEmbedding.injective he)
  have hrect : ¬ ∃ A B : Set Tree, Disjoint A B ∧ A.Infinite ∧ B.Infinite ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
    rintro ⟨A, B, _, ha, hb, hcross⟩
    obtain ⟨x, hx⟩ := ha.nonempty
    obtain ⟨y, hy, hyx⟩ := ha.exists_notMem_finset {x}
    obtain ⟨z, hz⟩ := hb.nonempty
    obtain ⟨w, hw, hwz⟩ := hb.exists_notMem_finset {z}
    exact hwz (Finset.mem_singleton.mpr (unique_common_neighbor (by simpa using hyx)
      (hcross y hy w hw) (hcross x hx w hw) (hcross y hy z hz) (hcross x hx z hz)))
  have ht : typeLT Grid = typeLT ((ω₁ ^ (2 : ℕ) : Ordinal.{0}).ToType) := by
    change type (Prod.Lex (α := W) (β := W) (· < ·) (· < ·)) = _
    rw [type_prod_lex, type_toType, type_toType]; simp [pow_two]
  obtain ⟨e⟩ := Ordinal.type_eq.mp ht
  let blue := host.comap e.symm
  rcases universal Tree G hcard hcf hrect blueᶜ blue isCompl_compl.symm with ⟨s, hs, htype⟩ | ⟨f, hf, hmap⟩
  · let g : s → Grid := fun x => e.symm x.1
    have hg : StrictMono g := fun _ _ h => e.symm.map_rel_iff.mpr h
    obtain ⟨a, r, har, ha, hr⟩ := two_rows (range g)
      ((hg.orderIso g).toRelIsoLT.ordinalType_congr.symm.trans htype)
    have unb {X : Set W} (hX : ¬ X.Countable) (u : W) : ∃ b ∈ X, u < b := by
      by_contra! h; exact hX ((initial_countable u).mono h)
    obtain ⟨v, ⟨y, hy⟩, hrv⟩ := unb hr r
    obtain ⟨b, ⟨x, hx⟩, hvb⟩ := unb ha v
    have edge : host.Adj (toLex (a, b)) (toLex (r, v)) := Or.inl ⟨har, hrv, hvb⟩
    have hne : x.1 ≠ y.1 := fun h => edge.ne (by rw [← hx, ← hy]; exact congrArg e.symm h)
    exact ((blue.compl_adj _ _).mp (hs x.2 y.2 hne)).2 (by simpa [blue, g, hx, hy] using edge)
  · let g := e.symm ∘ f
    let row (t : Tree) := (ofLex (g t)).1
    let t := Function.argmin row
    let b := (ofLex (g t)).2
    have hc : (toLex '' ((Iic b) ×ˢ (Iic b))).Countable :=
      ((initial_countable b).prod (initial_countable b)).image toLex
    refine uncountable_W ((hc.preimage ((e.symm.injective.comp hf).comp
      (fun _ _ eq => (List.cons.inj eq).1 : Function.Injective (· :: t)))).mono fun a _ => ?_)
    rcases hmap t (a :: t) (Or.inr ⟨a, rfl⟩) with h | h
    · exact ⟨ofLex (g (a :: t)), ⟨(h.2.1.trans h.2.2).le, h.2.2.le⟩, rfl⟩
    · exact (Function.not_lt_argmin row (a :: t) h.1).elim

end Baum597

theorem OMA.disproof : ¬ (type_of% @Erdos597.erdos_597) := Baum597.disproof
