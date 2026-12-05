import OMAReductions.R_Erdos713_erdos_713_parts_i_R3
import Mathlib

/-!
# Extremal power laws for disconnected forbidden graphs

For a disjoint sum of two graphs without isolated vertices the extremal number
lies between the larger component extremal number and that maximum plus a
linear error. The upper bound removes the vertices of one copy and counts the
edges lost. In a cyclic graph at least one summand contains a cycle. Induction
transfers positive superlinear power laws through the maximum, using the forest
bound from the parent reduction for acyclic summands.
-/

open Finset

namespace SimpleGraph

theorem max_extremalNumber_le_sum {α β : Type*} (A : SimpleGraph α) (B : SimpleGraph β)
    (n : ℕ) :
    max (extremalNumber n A) (extremalNumber n B) ≤ extremalNumber n (A ⊕g B) := by
  apply max_le
  · exact IsContained.extremalNumber_le ⟨(Embedding.sumInl (G := A) (H := B)).toCopy⟩
  · exact IsContained.extremalNumber_le ⟨(Embedding.sumInr (G := A) (H := B)).toCopy⟩

open Classical in
theorem card_edgeFinset_le_card_induce_compl_add {V : Type*} [Fintype V]
    (G : SimpleGraph V) (s : Finset V) :
    G.edgeFinset.card ≤ (G.induce (↑(sᶜ) : Set V)).edgeFinset.card + s.card * Fintype.card V := by
  let kept := G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ sᶜ)
  let removed := s.biUnion (fun v ↦ G.incidenceFinset v)
  have hcover : G.edgeFinset ⊆ kept ∪ removed := by
    intro e he
    by_cases h : e.toFinset ⊆ sᶜ
    · exact mem_union_left _ (mem_filter.mpr ⟨he, h⟩)
    · rw [Finset.subset_iff] at h
      push Not at h
      obtain ⟨v, hv, hvs⟩ := h
      apply mem_union_right _
      refine mem_biUnion.mpr ⟨v, by simpa using hvs, ?_⟩
      unfold incidenceFinset
      apply Set.mem_toFinset.mpr
      exact ⟨mem_edgeFinset.mp he, by simpa using hv⟩
  have hremoved : removed.card ≤ s.card * Fintype.card V := by
    calc
      removed.card ≤ ∑ v ∈ s, (G.incidenceFinset v).card := card_biUnion_le
      _ ≤ ∑ _v ∈ s, Fintype.card V := by
        apply sum_le_sum
        intro v _
        rw [card_incidenceFinset_eq_degree]
        exact (G.degree_lt_card_verts v).le
      _ = s.card * Fintype.card V := by simp
  rw [← G.card_filter_edgeFinset_toFinset_subset (sᶜ)]
  exact (card_le_card hcover).trans ((card_union_le kept removed).trans (Nat.add_le_add_left hremoved _))

theorem sum_isContained_of_disjoint {α β V : Type*} {A : SimpleGraph α}
    {B : SimpleGraph β} {G : SimpleGraph V} (f : Copy A G) (g : Copy B G)
    (h : ∀ a b, f a ≠ g b) : A ⊕g B ⊑ G := by
  refine ⟨⟨⟨Sum.elim f g, ?_⟩, ?_⟩⟩
  · rintro (a | b) (a' | b') hab
    · exact f.toHom.map_adj hab
    · simp at hab
    · simp at hab
    · exact g.toHom.map_adj hab
  · rintro (a | b) (a' | b') hab
    · exact congrArg Sum.inl (f.injective hab)
    · exact (h a b' hab).elim
    · exact (h a' b hab.symm).elim
    · exact congrArg Sum.inr (g.injective hab)

open Classical in
theorem extremalNumber_sum_le_sub {α β : Type*} [Fintype α]
    (A : SimpleGraph α) (B : SimpleGraph β) (n : ℕ) :
    extremalNumber n (A ⊕g B) ≤
      max (extremalNumber n A) (extremalNumber (n - Fintype.card α) B +
        Fintype.card α * n) := by
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  intro G _ hfree
  by_cases ha : A.Free G
  · exact (card_edgeFinset_le_extremalNumber ha).trans (le_max_left _ _)
  · change ¬ ¬ (A ⊑ G) at ha
    obtain ⟨f⟩ := not_not.mp ha
    let s : Finset (Fin n) := univ.map f.toEmbedding
    have hcard : s.card = Fintype.card α := by simp [s]
    have hsize : Fintype.card (↑(sᶜ) : Set (Fin n)) =
        Fintype.card (Fin n) - Fintype.card α := by
      change Fintype.card ↥(sᶜ : Finset (Fin n)) = _
      rw [Fintype.card_coe, Finset.card_compl, hcard]
    have hb : B.Free (G.induce (↑(sᶜ) : Set (Fin n))) := by
      rintro ⟨g⟩
      apply hfree
      refine sum_isContained_of_disjoint f ((Copy.induce G _).comp g) fun a b hab ↦ ?_
      have hmem : (g b : Fin n) ∈ s := by
        change f a = (g b : Fin n) at hab
        rw [← hab]
        exact mem_map.mpr ⟨a, mem_univ _, rfl⟩
      exact (Finset.mem_compl.mp (g b).property) hmem
    have hcount := card_edgeFinset_le_extremalNumber hb
    rw [hsize] at hcount
    apply le_max_of_le_right
    have hsum := card_edgeFinset_le_card_induce_compl_add G s
    rw [hcard] at hsum
    refine le_trans ?_ (Nat.add_le_add_right hcount (Fintype.card α * Fintype.card (Fin n)))
    convert hsum using 2 <;> congr!

open Classical in
theorem extremalNumber_le_of_le_of_forall_adj {β : Type*} (B : SimpleGraph β)
    (hB : ∀ b, ∃ b', B.Adj b b') {m n : ℕ} (hmn : m ≤ n) :
    extremalNumber m B ≤ extremalNumber n B := by
  let i : Fin m ↪ Fin n := ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩
  rw [← Fintype.card_fin m, extremalNumber_le_iff]
  intro G _ hfree
  have hmap : B.Free (G.map i) := by
    rintro ⟨g⟩
    have hrange (b : β) : ∃ x, i x = g b := by
      obtain ⟨b', hb'⟩ := hB b
      obtain ⟨x, _, _, hx, _⟩ := (map_adj i G _ _).mp (g.toHom.map_adj hb')
      exact ⟨x, hx⟩
    choose f hf using hrange
    apply hfree
    refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
    · intro b b' h
      obtain ⟨x, y, hxy, hx, hy⟩ := (map_adj i G _ _).mp (g.toHom.map_adj h)
      have hx' : x = f b := i.injective (hx.trans (hf b).symm)
      have hy' : y = f b' := i.injective (hy.trans (hf b').symm)
      simpa [hx', hy'] using hxy
    · intro b b' h
      exact g.injective ((hf b).symm.trans ((congrArg i h).trans (hf b')))
  have hcount := card_edgeFinset_le_extremalNumber hmap
  rw [Fintype.card_fin] at hcount
  have hcard : (G.map i).edgeFinset.card = G.edgeFinset.card := by
    convert card_edgeFinset_map i G using 2
    congr!
  rw [← hcard]
  exact hcount

theorem extremalNumber_sum_le {α β : Type*} [Fintype α] (A : SimpleGraph α)
    (B : SimpleGraph β) (hB : ∀ b, ∃ b', B.Adj b b') (n : ℕ) :
    extremalNumber n (A ⊕g B) ≤
      max (extremalNumber n A) (extremalNumber n B) + Fintype.card α * n := by
  refine (extremalNumber_sum_le_sub A B n).trans (max_le ?_ ?_)
  · exact (le_max_left _ _).trans (Nat.le_add_right _ _)
  · exact Nat.add_le_add_right
      ((extremalNumber_le_of_le_of_forall_adj B hB (Nat.sub_le n _)).trans (le_max_right _ _)) _

end SimpleGraph

namespace SimpleGraph

open Classical in
theorem exists_sum_iso_of_not_connected_of_forall_adj {q : ℕ} (G : SimpleGraph (Fin q))
    [Nonempty (Fin q)] (hconn : ¬ G.Connected) (hnbr : ∀ x, ∃ y, G.Adj x y) :
    ∃ a b : ℕ, 0 < a ∧ a < q ∧ 0 < b ∧ b < q ∧
      ∃ (A : SimpleGraph (Fin a)) (B : SimpleGraph (Fin b)),
        Nonempty ((A ⊕g B) ≃g G) ∧
          (∀ x, ∃ y, A.Adj x y) ∧ (∀ x, ∃ y, B.Adj x y) ∧
          (G.IsBipartite → A.IsBipartite ∧ B.IsBipartite) := by
  let v : Fin q := Classical.choice inferInstance
  let s : Set (Fin q) := {w | G.Reachable v w}
  have hv : v ∈ s := Reachable.rfl
  have hw : ∃ w, w ∉ s := by
    by_contra! h
    exact hconn (G.connected_iff_exists_forall_reachable.mpr ⟨v, h⟩)
  obtain ⟨w, hw⟩ := hw
  have hclosed {x y : Fin q} (h : G.Adj x y) (hx : x ∈ s) : y ∈ s :=
    Reachable.trans hx h.reachable
  let e : G.induce s ⊕g G.induce sᶜ ≃g G :=
    { toEquiv := Equiv.Set.sumCompl s
      map_rel_iff' := by
        rintro (x | x) (y | y)
        · rfl
        · simp only [Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr, SimpleGraph.sum]
          exact ⟨fun h ↦ (y.property (hclosed h x.property)).elim, fun h ↦ by cases h⟩
        · simp only [Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr, SimpleGraph.sum]
          exact ⟨fun h ↦ (x.property (hclosed h.symm y.property)).elim, fun h ↦ by cases h⟩
        · rfl }
  have hleft : ∀ x : s, ∃ y : s, (G.induce s).Adj x y := by
    intro x
    obtain ⟨y, h⟩ := hnbr x
    exact ⟨⟨y, hclosed h x.property⟩, h⟩
  have hright : ∀ x : (sᶜ : Set (Fin q)), ∃ y : (sᶜ : Set (Fin q)), (G.induce sᶜ).Adj x y := by
    intro x
    obtain ⟨y, h⟩ := hnbr x
    exact ⟨⟨y, fun hy ↦ x.property (hclosed h.symm hy)⟩, h⟩
  let a := Fintype.card s
  let b := Fintype.card (sᶜ : Set (Fin q))
  let ea := Fintype.equivFin s
  let eb := Fintype.equivFin (sᶜ : Set (Fin q))
  let A : SimpleGraph (Fin a) := (G.induce s).map ea
  let B : SimpleGraph (Fin b) := (G.induce sᶜ).map eb
  let ia : G.induce s ≃g A := Iso.map ea _
  let ib : G.induce sᶜ ≃g B := Iso.map eb _
  let i : A ⊕g B ≃g G := e.comp (ia.symm.sumCongr ib.symm)
  refine ⟨a, b, ?_, ?_, ?_, ?_, A, B, ⟨i⟩, ?_, ?_, ?_⟩
  · exact Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
  · change Fintype.card s < q
    simpa only [Fintype.card_fin] using (Fintype.card_subtype_lt (p := (· ∈ s)) hw)
  · exact Fintype.card_pos_iff.mpr ⟨⟨w, hw⟩⟩
  · change Fintype.card (sᶜ : Set (Fin q)) < q
    simpa only [Fintype.card_fin] using (Fintype.card_subtype_lt (p := (· ∈ (sᶜ : Set (Fin q))))
      (fun h ↦ h hv))
  · intro x
    obtain ⟨y, h⟩ := hleft (ia.symm x)
    exact ⟨ia y, by simpa using ia.toHom.map_adj h⟩
  · intro x
    obtain ⟨y, h⟩ := hright (ib.symm x)
    exact ⟨ib y, by simpa using ib.toHom.map_adj h⟩
  · intro hbip
    have hs : (A ⊕g B).IsBipartite := Colorable.of_hom i.toHom hbip
    exact ⟨Colorable.of_sum_left hs, Colorable.of_sum_right hs⟩

end SimpleGraph

namespace SimpleGraph

private theorem IsAcyclic.of_cycle_supported_in_range
    {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (f : H ↪g G) (hH : H.IsAcyclic) {v : V} (p : G.Walk v v)
    (hp : ∀ x ∈ p.support, x ∈ Set.range f) : ¬p.IsCycle := by
  intro hc
  apply f.isoInduceRange.isAcyclic_iff.mp hH (p.induce (Set.range f) hp)
  exact Walk.IsCycle.of_map (f := (Embedding.induce (Set.range f)).toHom)
    (by
      rw [Walk.map_induce]
      exact hc)

/-- Disjoint sums of acyclic graphs are acyclic. -/
theorem IsAcyclic.sum {U V : Type*} {A : SimpleGraph U} {B : SimpleGraph V}
    (hA : A.IsAcyclic) (hB : B.IsAcyclic) : (A ⊕g B).IsAcyclic := by
  classical
  rintro (u | v) p
  · apply hA.of_cycle_supported_in_range (f := Embedding.sumInl) p
    rintro (x | y) hy
    · exact ⟨x, rfl⟩
    · exact (not_reachable_sum_inl_inr u y (p.takeUntil (.inr y) hy).reachable).elim
  · apply hB.of_cycle_supported_in_range (f := Embedding.sumInr) p
    rintro (x | y) hx
    · exact (not_reachable_sum_inl_inr x v (p.takeUntil (.inl x) hx).reachable.symm).elim
    · exact ⟨y, rfl⟩

/-- A graph isomorphic to a disjoint sum of acyclic graphs is acyclic. -/
theorem isAcyclic_of_nonempty_sum_iso {U V W : Type*}
    {A : SimpleGraph U} {B : SimpleGraph V} {G : SimpleGraph W}
    (hA : A.IsAcyclic) (hB : B.IsAcyclic) (h : Nonempty ((A ⊕g B) ≃g G)) :
    G.IsAcyclic := by
  obtain ⟨e⟩ := h
  exact e.isAcyclic_iff.mp (hA.sum hB)

end SimpleGraph

open Filter
open scoped Topology

namespace Erdos713

private theorem eventually_natCast_pos :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact_mod_cast hn

private theorem tendsto_rescale_of_lt {f : ℕ → ℝ} {a b c : ℝ}
    (hf : Tendsto (fun n => f n / (n : ℝ) ^ a) atTop (𝓝 c)) (hab : a < b) :
    Tendsto (fun n => f n / (n : ℝ) ^ b) atTop (𝓝 0) := by
  have scale := (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have product := hf.mul scale
  rw [mul_zero] at product
  refine product.congr' ?_
  filter_upwards [eventually_natCast_pos] with n hn
  change f n / (n : ℝ) ^ a * (n : ℝ) ^ (-(b - a)) = _
  rw [show -(b - a) = a - b by ring, Real.rpow_sub hn]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hn a)]

private theorem tendsto_linear_normalized {a : ℝ} (ha : 1 < a) (C : ℝ) :
    Tendsto (fun n : ℕ => (C * n) / (n : ℝ) ^ a) atTop (𝓝 0) := by
  apply tendsto_rescale_of_lt (a := 1) (c := C) _ ha
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_natCast_pos] with n hn
  simp [ne_of_gt hn]

/-- A positive superlinear power law for a lower bound transfers across an eventually
linear additive gap. -/
theorem tendsto_of_linear_gap {base h : ℕ → ℝ} {a c C : ℝ}
    (ha : 1 < a)
    (hbase : Tendsto (fun n => base n / (n : ℝ) ^ a) atTop (𝓝 c))
    (hlower : ∀ᶠ n in atTop, base n ≤ h n)
    (hupper : ∀ᶠ n in atTop, h n ≤ base n + C * n) :
    Tendsto (fun n => h n / (n : ℝ) ^ a) atTop (𝓝 c) := by
  have upper := hbase.add (tendsto_linear_normalized ha C)
  rw [add_zero] at upper
  refine hbase.squeeze' upper ?_ ?_
  · filter_upwards [hlower, eventually_natCast_pos] with n hle hn
    exact div_le_div_of_nonneg_right hle (Real.rpow_nonneg hn.le _)
  · filter_upwards [hupper, eventually_natCast_pos] with n hle hn
    rw [← add_div]
    exact div_le_div_of_nonneg_right hle (Real.rpow_nonneg hn.le _)

private theorem tendsto_max_normalized {f g : ℕ → ℝ} {a c d : ℝ}
    (hf : Tendsto (fun n => f n / (n : ℝ) ^ a) atTop (𝓝 c))
    (hg : Tendsto (fun n => g n / (n : ℝ) ^ a) atTop (𝓝 d)) :
    Tendsto (fun n => max (f n) (g n) / (n : ℝ) ^ a) atTop (𝓝 (max c d)) := by
  refine (hf.max hg).congr' ?_
  filter_upwards [eventually_natCast_pos] with n hn
  change max (f n / (n : ℝ) ^ a) (g n / (n : ℝ) ^ a) = _
  simp only [div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr (Real.rpow_nonneg hn.le _))]

/-- The largest exponent governs a maximum up to linear error. At a tie, the
larger limiting coefficient governs. -/
theorem tendsto_of_max_linear_gap {f g h : ℕ → ℝ} {a b c d C : ℝ}
    (hf : Tendsto (fun n => f n / (n : ℝ) ^ a) atTop (𝓝 c))
    (hg : Tendsto (fun n => g n / (n : ℝ) ^ b) atTop (𝓝 d))
    (hc : 0 < c) (hd : 0 < d) (hab : 1 < max a b)
    (hlower : ∀ᶠ n in atTop, max (f n) (g n) ≤ h n)
    (hupper : ∀ᶠ n in atTop, h n ≤ max (f n) (g n) + C * n) :
    let coefficient := if a < b then d else if b < a then c else max c d
    0 < coefficient ∧ Tendsto (fun n => h n / (n : ℝ) ^ max a b) atTop (𝓝 coefficient) := by
  dsimp only
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · simp only [hlt, if_true, max_eq_right hlt.le] at hab ⊢
    refine ⟨hd, tendsto_of_linear_gap hab ?_ hlower hupper⟩
    simpa only [max_eq_right hd.le] using
      tendsto_max_normalized (tendsto_rescale_of_lt hf hlt) hg
  · simp only [lt_irrefl, if_false, max_self] at hab ⊢
    exact ⟨lt_of_lt_of_le hc (le_max_left _ _),
      tendsto_of_linear_gap hab (tendsto_max_normalized hf hg) hlower hupper⟩
  · simp only [not_lt_of_gt hgt, hgt, if_false, if_true, max_eq_left hgt.le] at hab ⊢
    refine ⟨hc, tendsto_of_linear_gap hab ?_ hlower hupper⟩
    simpa only [max_eq_left hc.le] using
      tendsto_max_normalized hf (tendsto_rescale_of_lt hg hgt)


end Erdos713

open Filter
open scoped Topology
namespace Erdos713
theorem tendsto_of_linear_other_component {f g h : ℕ → ℝ}
    {B C a c : ℝ} (hg : ∀ᶠ n in atTop, 0 ≤ g n)
    (hf : ∀ᶠ n in atTop, f n ≤ B * n) (hB : 0 ≤ B) (ha : 1 < a)
    (hpower : Tendsto (fun n => g n / (n : ℝ) ^ a) atTop (𝓝 c))
    (hlower : ∀ᶠ n in atTop, max (f n) (g n) ≤ h n)
    (hupper : ∀ᶠ n in atTop, h n ≤ max (f n) (g n) + C * n) :
    Tendsto (fun n => h n / (n : ℝ) ^ a) atTop (𝓝 c) := by
  apply tendsto_of_linear_gap (C := B + C) ha hpower
  · filter_upwards [hlower] with n hn
    exact (le_max_right _ _).trans hn
  · filter_upwards [hf, hg, hupper] with n hfn hgn hhn
    have hBn : 0 ≤ B * (n : ℝ) := mul_nonneg hB (Nat.cast_nonneg n)
    have hmax : max (f n) (g n) ≤ g n + B * n :=
      max_le (hfn.trans (le_add_of_nonneg_left hgn)) (le_add_of_nonneg_right hBn)
    calc
      h n ≤ max (f n) (g n) + C * n := hhn
      _ ≤ (g n + B * n) + C * n := add_le_add hmax le_rfl
      _ = g n + (B + C) * n := by ring

theorem one_lt_exponent_of_tendsto_div_atTop {f : ℕ → ℝ} {a c : ℝ}
    (hdiv : Tendsto (fun n => f n / (n : ℝ)) atTop atTop)
    (hpower : Tendsto (fun n => f n / (n : ℝ) ^ a) atTop (𝓝 c)) :
    1 < a := by
  by_contra! ha
  have hn : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have hlarge : ∀ᶠ n : ℕ in atTop, max 0 (c + 1) ≤ f n / (n : ℝ) :=
    hdiv.eventually_ge_atTop _
  have hsmall : ∀ᶠ n : ℕ in atTop, f n / (n : ℝ) ^ a < c + 1 :=
    hpower.eventually_lt_const (lt_add_of_pos_right c zero_lt_one)
  have hfalse : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hn, hlarge, hsmall] with n hn hnlarge hnsmall
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hnpos : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
    have hf : 0 ≤ f n := by
      have hnonneg : 0 ≤ f n / (n : ℝ) := (le_max_left _ _).trans hnlarge
      simpa only [zero_mul] using (le_div_iff₀ hnpos).mp hnonneg
    have hden : (n : ℝ) ^ a ≤ (n : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 ha
    have hle : f n / (n : ℝ) ≤ f n / (n : ℝ) ^ a :=
      div_le_div_of_nonneg_left hf (Real.rpow_pos_of_pos hnpos a) hden
    exact (not_lt_of_ge ((le_max_right _ _).trans (hnlarge.trans hle))) hnsmall
  obtain ⟨_, hbad⟩ := hfalse.exists
  exact hbad

end Erdos713

namespace OMA.R_Erdos713_erdos_713_parts_i_R3_H3_R1

open SimpleGraph Filter
open scoped Topology

/-- Superlinear growth of the extremal number for connected cyclic bipartite graphs. -/
def H1 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → G.Connected → ¬ G.IsAcyclic →
    Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / n) atTop atTop

/-- A connected bipartite forbidden graph with superlinear extremal number
has a positive power-law leading term. -/
def H2 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → G.Connected →
    Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / n) atTop atTop →
    ∃ a c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / (n : ℝ)^a) atTop (𝓝 c)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_i_R3.H3 := by
  intro hdiv hfit
  have transfer (q : ℕ) (G : SimpleGraph (Fin q)) (hb : G.IsBipartite)
      (hv : ∀ x, ∃ y, G.Adj x y) (hcyc : ¬ G.IsAcyclic) :
      ∃ a c : ℝ, 1 < a ∧ 0 < c ∧
        Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / (n : ℝ)^a) atTop (𝓝 c) := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      by_cases hconn : G.Connected
      · have hd := hdiv q G hb hconn hcyc
        obtain ⟨a, c, hc, hlim⟩ := hfit q G hb hconn hd
        exact ⟨a, c, Erdos713.one_lt_exponent_of_tendsto_div_atTop hd hlim, hc, hlim⟩
      have hq : 0 < q := by
        by_contra! h
        obtain rfl : q = 0 := by omega
        apply hcyc
        intro v
        exact Fin.elim0 v
      have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
      obtain ⟨i, j, _, hi, _, hj, A, B, ⟨e⟩, ha, hB, hbi⟩ :=
        exists_sum_iso_of_not_connected_of_forall_adj G hconn hv
      obtain ⟨hba, hbb⟩ := hbi hb
      have heq (n : ℕ) : extremalNumber n (A ⊕g B) = extremalNumber n G :=
        le_antisymm (IsContained.extremalNumber_le ⟨e.toEmbedding.toCopy⟩)
          (IsContained.extremalNumber_le ⟨e.symm.toEmbedding.toCopy⟩)
      let f := fun n : ℕ => (extremalNumber n A : ℝ)
      let g := fun n : ℕ => (extremalNumber n B : ℝ)
      let u := fun n : ℕ => (extremalNumber n G : ℝ)
      have low : ∀ᶠ n in atTop, max (f n) (g n) ≤ u n := by
        apply Eventually.of_forall
        intro n
        dsimp only [f,g,u]
        rw [← heq]
        exact_mod_cast max_extremalNumber_le_sum A B n
      have high : ∀ᶠ n : ℕ in atTop, u n ≤ max (f n) (g n) + (i : ℝ) * n := by
        apply Eventually.of_forall
        intro n
        dsimp only [f,g,u]
        rw [← heq]
        exact_mod_cast (by simpa using extremalNumber_sum_le A B hB n :
          extremalNumber n (A ⊕g B) ≤ max (extremalNumber n A) (extremalNumber n B) + i * n)
      by_cases ac : A.IsAcyclic
      · have bc : ¬ B.IsAcyclic := fun h => hcyc (e.isAcyclic_iff.mp (ac.sum h))
        obtain ⟨b, d, hb', hd, hbfit⟩ := ih j hj B hbb hB bc
        have fa : ∀ᶠ n : ℕ in atTop, f n ≤ (i : ℝ) * n :=
          Eventually.of_forall fun n => by
            dsimp only [f]
            exact_mod_cast OMA.R_Erdos713_erdos_713_parts_i_R3.forest_extremal_upper A ac n
        exact ⟨b, d, hb', hd, Erdos713.tendsto_of_linear_other_component
          (Eventually.of_forall fun n => Nat.cast_nonneg (extremalNumber n B)) fa
          (Nat.cast_nonneg i) hb' hbfit low high⟩
      obtain ⟨a, c, ha', hc, hafit⟩ := ih i hi A hba ha ac
      by_cases bc : B.IsAcyclic
      · have fb : ∀ᶠ n : ℕ in atTop, g n ≤ (j : ℝ) * n :=
          Eventually.of_forall fun n => by
            dsimp only [g]
            exact_mod_cast OMA.R_Erdos713_erdos_713_parts_i_R3.forest_extremal_upper B bc n
        have lo : ∀ᶠ n in atTop, max (g n) (f n) ≤ u n := by simpa only [max_comm] using low
        have up : ∀ᶠ n : ℕ in atTop, u n ≤ max (g n) (f n) + (i : ℝ)*n := by
          simpa only [max_comm] using high
        exact ⟨a, c, ha', hc, Erdos713.tendsto_of_linear_other_component
          (Eventually.of_forall fun n => Nat.cast_nonneg (extremalNumber n A)) fb
          (Nat.cast_nonneg j) ha' hafit lo up⟩
      obtain ⟨b, d, _, hd, hbfit⟩ := ih j hj B hbb hB bc
      have hab := ha'.trans_le (le_max_left a b)
      obtain ⟨hpos, hlim⟩ := Erdos713.tendsto_of_max_linear_gap hafit hbfit hc hd hab low high
      exact ⟨max a b, _, hab, hpos, hlim⟩
  intro q G hb _ hn _ hcyc _
  have hv (v : Fin q) : ∃ w, G.Adj v w := by
    simpa only [IsIsolated, not_forall, not_not] using hn v
  obtain ⟨a, c, _, hc, hlim⟩ := transfer q G hb hv hcyc
  exact ⟨a, c, hc, hlim⟩

end OMA.R_Erdos713_erdos_713_parts_i_R3_H3_R1
