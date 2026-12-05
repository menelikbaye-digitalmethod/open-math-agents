import OMAReductions.R_opg_double_critical_graph_conjecture_R1


namespace DoubleCriticalResearch

open SimpleGraph

/-- A coloring represented by a total function, with constraints only on a vertex set. -/
def ProperOn {V : Type*} {k : ℕ} (G : SimpleGraph V) (S : Set V) (f : V → Fin k) : Prop :=
  ∀ ⦃u v⦄, u ∈ S → v ∈ S → G.Adj u v → f u ≠ f v

theorem properOn_univ_colorable {V : Type*} {G : SimpleGraph V} {k : ℕ} {f : V → Fin k}
    (hf : ProperOn G Set.univ f) : G.Colorable k :=
  ⟨Coloring.mk f (fun h => hf (Set.mem_univ _) (Set.mem_univ _) h)⟩

theorem no_smaller_coloring {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : G.chromaticNumber = ((k + 2 : ℕ) : ℕ∞)) :
    ∀ f : V → Fin (k+1), ¬ ProperOn G Set.univ f := by
  intro f hf
  have hle := (properOn_univ_colorable hf).chromaticNumber_le
  rw [h] at hle
  exact (by omega : ¬ k+2 ≤ k+1) (ENat.natCast_le_natCast.mp hle)

theorem exists_edge_of_no_coloring {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (noColor : ∀ f : V → Fin (k+1), ¬ ProperOn G Set.univ f) :
    ∃ u v, G.Adj u v := by
  by_contra! h
  apply noColor (fun _ => Fin.last k)
  intro u v _ _ ha
  exact (h u v ha).elim

theorem deletion_coloring {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 0 < k) {u v : V}
    (hχ : G.chromaticNumber = ((k+2 : ℕ) : ℕ∞))
    (hdel : (G.induce ({u,v} : Set V)ᶜ).chromaticNumber + 2 = G.chromaticNumber) :
    ∃ f : V → Fin k, ProperOn G ({u,v} : Set V)ᶜ f := by
  classical
  let S := ({u,v} : Set V)ᶜ
  let H := G.induce S
  have htop : (2 : ℕ∞) ≠ ⊤ := by norm_num
  have hle : H.chromaticNumber + 2 ≤ (k : ℕ∞)+2 := by
    change (G.induce ({u,v} : Set V)ᶜ).chromaticNumber + 2 ≤ (k : ℕ∞) + 2
    rw [hdel, hχ]
    simp
  have hsmall := (ENat.add_le_add_iff_right htop).mp hle
  obtain ⟨g⟩ := H.chromaticNumber_le_iff_colorable.mp hsmall
  let f (w : V) : Fin k := if h : w ∈ S then g ⟨w,h⟩ else ⟨0,hk⟩
  refine ⟨f, ?_⟩
  change ProperOn G S f
  intro a b ha hb hab
  simpa only [f, dif_pos ha, dif_pos hb] using g.valid (show H.Adj ⟨a,ha⟩ ⟨b,hb⟩ from hab)

/-- Every color in a coloring after deleting an edge occurs on a common neighbor. -/
theorem common_colors {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (noColor : ∀ f : V → Fin (k+1), ¬ ProperOn G Set.univ f)
    {x y : V} {f : V → Fin k} (hxy : G.Adj x y)
    (hf : ProperOn G ({x,y} : Set V)ᶜ f) (i : Fin k) :
    ∃ w, G.Adj x w ∧ G.Adj y w ∧ f w = i := by
  classical
  by_contra hmissing
  let move (w : V) : Prop := G.Adj x w ∧ f w = i
  let g (w : V) : Fin (k+1) :=
    if w = x then (i.castSucc)
    else if w = y then Fin.last k
    else if move w then Fin.last k
    else (f w).castSucc
  have gx : g x = i.castSucc := by simp [g]
  have gy : g y = Fin.last k := by simp [g, hxy.ne']
  have correctX {w : V} (hxw : G.Adj x w) : g x ≠ g w := by
    rw [gx]
    by_cases hw : w = y
    · subst w
      rw [gy]
      exact Fin.castSucc_ne_last _
    have hwx : w ≠ x := hxw.ne'
    by_cases hc : f w = i
    · have hm : move w := ⟨hxw, hc⟩
      simpa only [g, if_neg hwx, if_neg hw, if_pos hm] using Fin.castSucc_ne_last i
    · have hm : ¬ move w := fun he => hc he.2
      have hn : i ≠ f w := fun he => hc he.symm
      simp [g, hwx, hw, hm, hn]
  have correctY {w : V} (hyw : G.Adj y w) : g y ≠ g w := by
    by_cases hw : w = x
    · subst w
      exact (correctX hxy).symm
    have hwy : w ≠ y := hyw.ne'
    have hm : ¬ move w := fun he => hmissing ⟨w, he.1, hyw, he.2⟩
    rw [gy]
    simpa only [g, if_neg hw, if_neg hwy, if_neg hm] using (Fin.castSucc_ne_last (f w)).symm
  apply noColor g
  intro a b _ _ hab
  by_cases hax : a = x
  · exact hax ▸ correctX (hax ▸ hab)
  by_cases hay : a = y
  · exact hay ▸ correctY (hay ▸ hab)
  by_cases hbx : b = x
  · exact hbx ▸ (correctX (hbx ▸ hab.symm)).symm
  by_cases hby : b = y
  · exact hby ▸ (correctY (hby ▸ hab.symm)).symm
  have ha : a ∈ ({x,y} : Set V)ᶜ := by simp [hax, hay]
  have hb : b ∈ ({x,y} : Set V)ᶜ := by simp [hbx, hby]
  have hneq := hf ha hb hab
  by_cases ham : move a
  · by_cases hbm : move b
    · exact (hneq (ham.2.trans hbm.2.symm)).elim
    · simpa only [g, if_neg hax, if_neg hay, if_neg hbx, if_neg hby, if_pos ham,
        if_neg hbm] using (Fin.castSucc_ne_last (f b)).symm
  · by_cases hbm : move b
    · simpa only [g, if_neg hax, if_neg hay, if_neg hbx, if_neg hby, if_neg ham,
        if_pos hbm] using Fin.castSucc_ne_last (f a)
    · simp [g, hax, hay, hbx, hby, ham, hbm, hneq]

end DoubleCriticalResearch


namespace DoubleCriticalResearch

open SimpleGraph

private theorem clique_card_le_of_properOn {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {T : Finset V} {D : Set V} {f : V → Fin k} (hf : ProperOn G D f)
    (hclique : G.IsClique (T : Set V)) (hsub : (T : Set V) ⊆ D) : T.card ≤ k := by
  classical
  have hinjective : Function.Injective (fun x : T => f x) := by
    intro x y heq
    apply Subtype.ext
    by_contra hne
    exact hf (hsub x.property) (hsub y.property) (hclique x.property y.property hne) heq
  simpa using Fintype.card_le_of_injective _ hinjective

/-- An almost-spanning clique in color count forces completeness. The deletion
colorings first make its outside independent. Each outside vertex then sees
the clique, and its edge into the clique has a common neighbor of every color. -/
theorem eq_top_of_almost_clique {V : Type*} {k : ℕ} (G : SimpleGraph V)
    (hconn : G.Connected)
    (hdeleted : ∀ {u v}, G.Adj u v → ∃ f : V → Fin k, ProperOn G ({u, v} : Set V)ᶜ f)
    (hcommon : ∀ {u v} {f : V → Fin k}, G.Adj u v → ProperOn G ({u, v} : Set V)ᶜ f →
      ∀ i : Fin k, ∃ w, G.Adj u w ∧ G.Adj v w ∧ f w = i)
    (S : Finset V) (hclique : G.IsClique (S : Set V)) (hcard : S.card = k + 1) : G = ⊤ := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have outside_independent {x y : V} (hx : x ∉ S) (hy : y ∉ S) : ¬ G.Adj x y := by
    intro hxy
    obtain ⟨f, hf⟩ := hdeleted hxy
    have hsub : (S : Set V) ⊆ ({x, y} : Set V)ᶜ := by
      intro w hw
      have hwx : w ≠ x := fun h => hx (h ▸ hw)
      have hwy : w ≠ y := fun h => hy (h ▸ hw)
      simp [hwx, hwy]
    have hbound := clique_card_le_of_properOn hf hclique hsub
    omega
  have outside_complete {x : V} (hx : x ∉ S) : ∀ s ∈ S, G.Adj x s := by
    have hxv : x ≠ v := fun h => hx (h.symm ▸ hv)
    obtain ⟨walk⟩ := hconn.preconnected x v
    let y := walk.snd
    have hxy : G.Adj x y := walk.adj_snd (SimpleGraph.Walk.not_nil_of_ne hxv)
    have hy : y ∈ S := by
      by_contra hy
      exact outside_independent hx hy hxy
    obtain ⟨f, hf⟩ := hdeleted hxy
    choose neighbor hnx hny hcolor using hcommon hxy hf
    let T := (S.erase y).filter (G.Adj x)
    let witness (i : Fin k) : T :=
      ⟨neighbor i, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(hny i).ne.symm, by
        by_contra hni
        exact outside_independent hx hni (hnx i)⟩, hnx i⟩⟩
    have hinjective : Function.Injective witness := by
      intro i j heq
      have hvalues : f (neighbor i) = f (neighbor j) := congrArg (fun w : T => f w) heq
      simpa only [hcolor] using hvalues
    have hmany : k ≤ T.card := by
      simpa using Fintype.card_le_of_injective _ hinjective
    have hT : T = S.erase y := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
      rw [Finset.card_erase_of_mem hy, hcard]
      omega)
    intro s hs
    by_cases hsy : s = y
    · simpa [hsy] using hxy
    · have hm : s ∈ T := hT.symm ▸ Finset.mem_erase.mpr ⟨hsy, hs⟩
      exact (Finset.mem_filter.mp hm).2
  have outside_unique {x y : V} (hx : x ∉ S) (hy : y ∉ S) (hne : x ≠ y) : False := by
    obtain ⟨f, hf⟩ := hdeleted (outside_complete hx v hv)
    let T := insert y (S.erase v)
    have herase : G.IsClique (S.erase v : Set V) := by
      intro a ha b hb hne
      exact hclique (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hne
    have hTc : G.IsClique (T : Set V) := by
      change G.IsClique (((insert y (S.erase v)) : Finset V) : Set V)
      rw [Finset.coe_insert]
      exact herase.insert (fun z hz _ => outside_complete hy z (Finset.mem_of_mem_erase hz))
    have hsub : (T : Set V) ⊆ ({x, v} : Set V)ᶜ := by
      intro z hz
      change z ∈ insert y (S.erase v) at hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · have hzv : z ≠ v := fun h => hy (h.symm ▸ hv)
        simp [hne.symm, hzv]
      · have hzx : z ≠ x := fun h => hx (h ▸ Finset.mem_of_mem_erase hz)
        simp [hzx, (Finset.mem_erase.mp hz).1]
    have hTcard : T.card = k + 1 := by
      change (insert y (S.erase v)).card = k + 1
      rw [Finset.card_insert_of_notMem (fun h => hy (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hv, hcard]
      omega
    have hbound := clique_card_le_of_properOn hf hTc hsub
    omega
  ext a b
  rw [SimpleGraph.top_adj]
  refine ⟨SimpleGraph.Adj.ne, ?_⟩
  intro hne
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · exact hclique ha hb hne
  · exact (outside_complete hb a ha).symm
  · exact outside_complete ha b hb
  · exact (outside_unique ha hb hne).elim

/-- With two remaining colors, an edge and a common neighbor form the
three-vertex clique needed for completion. -/
theorem eq_top_of_edge_two {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (hdeleted : ∀ {u v}, G.Adj u v → ∃ f : V → Fin 2, ProperOn G ({u, v} : Set V)ᶜ f)
    (hcommon : ∀ {u v} {f : V → Fin 2}, G.Adj u v → ProperOn G ({u, v} : Set V)ᶜ f →
      ∀ i : Fin 2, ∃ w, G.Adj u w ∧ G.Adj v w ∧ f w = i)
    {u v : V} (huv : G.Adj u v) : G = ⊤ := by
  classical
  obtain ⟨f, hf⟩ := hdeleted huv
  obtain ⟨w, huw, hvw, _⟩ := hcommon huv hf 0
  apply eq_top_of_almost_clique G hconn hdeleted hcommon ({u, v, w} : Finset V)
  · simp only [Finset.coe_insert, Finset.coe_singleton]
    refine (isClique_pair.mpr (fun _ => hvw)).insert ?_
    intro b hb _
    rcases Set.mem_insert_iff.mp hb with rfl | hb
    · exact huv
    · have heq := Set.mem_singleton_iff.mp hb
      simpa [heq] using huw
  · simp [huv.ne, huw.ne, hvw.ne]

end DoubleCriticalResearch


namespace DoubleCriticalResearch

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! The maximal uniquely three-colorable prefix argument is due to
Michael Stiebitz, *K₅ is the only double-critical 5-chromatic graph*,
Discrete Mathematics 64 (1987), 91–93, Proposition 2.2,
https://doi.org/10.1016/0012-365X(87)90242-1. -/

private def prefixVertices (f : ℕ → V) (n : ℕ) : Set V :=
  {v | ∃ i < n, f i = v}

private theorem prefixVertices_mono (f : ℕ → V) {i j : ℕ} (h : i ≤ j) :
    prefixVertices f i ⊆ prefixVertices f j := by
  rintro v ⟨k, hk, rfl⟩
  exact ⟨k, hk.trans_le h, rfl⟩

private theorem prefix_proper_restrict {k : ℕ} {S T : Set V} {f : V → Fin k}
    (h : S ⊆ T) (hf : ProperOn G T f) : ProperOn G S f := by
  intro u v hu hv hadj
  exact hf (h hu) (h hv) hadj

/-- Only the equality relation of colors matters for uniqueness. -/
private def UniqueThree (G : SimpleGraph V) (S : Set V) : Prop :=
  (∃ c : V → Fin 3, ProperOn G S c) ∧
  ∀ c d : V → Fin 3, ProperOn G S c → ProperOn G S d →
    ∀ ⦃u v⦄, u ∈ S → v ∈ S → (c u = c v ↔ d u = d v)

private theorem third_color :
    ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b →
      (c = d ↔ d ≠ a ∧ d ≠ b) := by decide

private theorem uniqueThree_insert {S : Set V} {x y u : V}
    (hS : UniqueThree G S) (hx : x ∈ S) (hy : y ∈ S)
    (hxy : G.Adj x y) (hxu : G.Adj x u) (hyu : G.Adj y u)
    (colorable : ∃ c : V → Fin 3, ProperOn G (insert u S) c) :
    UniqueThree G (insert u S) := by
  refine ⟨colorable, ?_⟩
  intro c d hc hd a b ha hb
  have restrict (e : V → Fin 3) (he : ProperOn G (insert u S) e) :
      ProperOn G S e :=
    prefix_proper_restrict (fun _ hz => Set.mem_insert_of_mem _ hz) he
  have eqColors := hS.2 c d (restrict c hc) (restrict d hd)
  have forced (e : V → Fin 3) (he : ProperOn G (insert u S) e) (z : V) :
      e u = e z ↔ e z ≠ e x ∧ e z ≠ e y := by
    have hxin := Set.mem_insert_of_mem u hx
    have hyin := Set.mem_insert_of_mem u hy
    have huin : u ∈ insert u S := Set.mem_insert u S
    exact third_color (e x) (e y) (e u) (e z)
      (he hxin hyin hxy) (he huin hxin hxu.symm) (he huin hyin hyu.symm)
  have sameAsNew {z : V} (hz : z ∈ S) : c u = c z ↔ d u = d z := by
    rw [forced c hc z, forced d hd z]
    exact and_congr (not_congr (eqColors hz hx)) (not_congr (eqColors hz hy))
  rcases Set.mem_insert_iff.mp ha with rfl | haOld
  · rcases Set.mem_insert_iff.mp hb with rfl | hbOld
    · simp
    · exact sameAsNew hbOld
  · rcases Set.mem_insert_iff.mp hb with rfl | hbOld
    · exact eq_comm.trans ((sameAsNew haOld).trans eq_comm)
    · exact eqColors haOld hbOld

/-- Each prefix is uniquely three-colorable, and every vertex after the first
has an edge to an earlier vertex. -/
private def PrefixChain (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ f : ℕ → V, Set.InjOn f (Set.Iio r) ∧
    (∀ i ≤ r, UniqueThree G (prefixVertices f i)) ∧
    ∀ j < r, 0 < j → ∃ i < j, G.Adj (f i) (f j)

private theorem uniqueThree_of_small_clique {f : ℕ → V} {r : ℕ} (hr : r ≤ 3)
    (hClique : (prefixVertices f r).Pairwise G.Adj) :
    UniqueThree G (prefixVertices f r) := by
  classical
  let col (v : V) : Fin 3 :=
    if hv : v ∈ prefixVertices f r then ⟨hv.choose, hv.choose_spec.1.trans_le hr⟩ else 0
  refine ⟨⟨col, ?_⟩, ?_⟩
  · intro u v hu hv hadj heq
    have hidx : hu.choose = hv.choose := by
      simpa only [col, dif_pos hu, dif_pos hv] using congrArg Fin.val heq
    have hvertex : u = v := by
      calc
        u = f hu.choose := hu.choose_spec.2.symm
        _ = f hv.choose := congrArg f hidx
        _ = v := hv.choose_spec.2
    exact hadj.ne hvertex
  · intro a b ha hb u v hu hv
    by_cases h : u = v
    · subst v
      simp
    · have hadj := hClique hu hv h
      exact iff_of_false (ha hu hv hadj) (hb hu hv hadj)

private theorem triangle_chain {x y z : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    PrefixChain G 3 := by
  let f (i : ℕ) := if i = 0 then x else if i = 1 then y else z
  have hxyne := hxy.ne
  have hxzne := hxz.ne
  have hyzne := hyz.ne
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i hi j hj heq
    change i < 3 at hi
    change j < 3 at hj
    interval_cases i <;> interval_cases j <;> simp_all [f]
  · intro r hr
    apply uniqueThree_of_small_clique hr
    rintro u ⟨i, hi, rfl⟩ v ⟨j, hj, rfl⟩ hne
    have hi3 : i < 3 := hi.trans_le hr
    have hj3 : j < 3 := hj.trans_le hr
    have hyx := hxy.symm
    have hzx := hxz.symm
    have hzy := hyz.symm
    interval_cases i <;> interval_cases j <;> simp_all [f]
  · intro j hj hjpos
    refine ⟨0, hjpos, ?_⟩
    interval_cases j <;> simp_all [f]

private theorem prefixChain_bound [Fintype V] {r : ℕ} (hr : PrefixChain G r) :
    r ≤ Fintype.card V := by
  obtain ⟨f, hinj, _, _⟩ := hr
  let e : Fin r ↪ V :=
    ⟨fun i => f i, fun {i j} hij => Fin.ext (hinj i.isLt j.isLt hij)⟩
  simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding e

private theorem extend_prefix {f : ℕ → V} {r : ℕ} {x u : V}
    (hinj : Set.InjOn f (Set.Iio r))
    (hunique : ∀ i ≤ r, UniqueThree G (prefixVertices f i))
    (hconn : ∀ j < r, 0 < j → ∃ i < j, G.Adj (f i) (f j))
    (hu : u ∉ prefixVertices f r)
    (hx : x ∈ prefixVertices f r) (hxu : G.Adj x u)
    (hext : UniqueThree G (insert u (prefixVertices f r))) :
    PrefixChain G (r + 1) := by
  classical
  let g := Function.update f r u
  have old {i : ℕ} (hi : i < r) : g i = f i :=
    Function.update_of_ne hi.ne _ _
  have new : g r = u := Function.update_self _ _ _
  have hbefore {t : ℕ} (ht : t ≤ r) : prefixVertices g t = prefixVertices f t := by
    ext v
    constructor <;> rintro ⟨i, hi, h⟩
    · exact ⟨i, hi, (old (hi.trans_le ht)).symm.trans h⟩
    · exact ⟨i, hi, (old (hi.trans_le ht)).trans h⟩
  have hafter : prefixVertices g (r + 1) = insert u (prefixVertices f r) := by
    ext v
    constructor
    · rintro ⟨i, hi, h⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi'
      · exact Set.mem_insert_iff.mpr (Or.inl (new.symm.trans h).symm)
      · exact Set.mem_insert_of_mem _ ⟨i, hi', (old hi').symm.trans h⟩
    · intro hv
      rcases Set.mem_insert_iff.mp hv with rfl | ⟨i, hi, h⟩
      · exact ⟨r, Nat.lt_succ_self r, new⟩
      · exact ⟨i, hi.trans (Nat.lt_succ_self r), (old hi).trans h⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i hi j hj heq
    change i < r + 1 at hi
    change j < r + 1 at hj
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi'
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
      · rfl
      · exact (hu ⟨j, hj', (old hj').symm.trans (heq.symm.trans new)⟩).elim
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
      · exact (hu ⟨i, hi', (old hi').symm.trans (heq.trans new)⟩).elim
      · exact hinj hi' hj' ((old hi').symm.trans (heq.trans (old hj')))
  · intro i hi
    rcases eq_or_lt_of_le hi with rfl | hi'
    · rw [hafter]
      exact hext
    · rw [hbefore (Nat.le_of_lt_succ hi')]
      exact hunique _ (Nat.le_of_lt_succ hi')
  · intro j hj hjpos
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
    · obtain ⟨i, hi, rfl⟩ := hx
      refine ⟨i, hi, ?_⟩
      rw [old hi, new]
      exact hxu
    · obtain ⟨i, hi, hadj⟩ := hconn j hj' hjpos
      exact ⟨i, hi, by simpa only [old (hi.trans hj'), old hj'] using hadj⟩

private theorem outside_edge {S : Set V} {d : V → Fin 3} (hd : ProperOn G S d)
    (noFour : ∀ f : V → Fin 4, ¬ ProperOn G Set.univ f) :
    ∃ a b, a ∉ S ∧ b ∉ S ∧ G.Adj a b := by
  classical
  by_contra h
  let col (v : V) : Fin 4 := if v ∈ S then (d v).castSucc else Fin.last 3
  apply noFour col
  intro a b _ _ hab
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · intro he
    exact hd ha hb hab (Fin.castSucc_injective 3 (by simpa [col, ha, hb] using he))
  · simpa [col, ha, hb] using Fin.castSucc_ne_last (d a)
  · simpa [col, ha, hb] using (Fin.castSucc_ne_last (d b)).symm
  · exact (h ⟨a, b, ha, hb, hab⟩).elim

private theorem four_clique {x y u v : V}
    (hxy : G.Adj x y) (hxu : G.Adj x u) (hxv : G.Adj x v)
    (hyu : G.Adj y u) (hyv : G.Adj y v) (huv : G.Adj u v) :
    ∃ S : Finset V, G.IsClique S ∧ S.card = 4 := by
  classical
  have hyx := hxy.symm
  have hux := hxu.symm
  have hvx := hxv.symm
  have huy := hyu.symm
  have hvy := hyv.symm
  have hvu := huv.symm
  refine ⟨{x, y, u, v}, ?_, ?_⟩
  · intro a ha b hb hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first | assumption | exact (hne rfl).elim
  · have hxnot : x ∉ ({y, u, v} : Finset V) := by
      simp [hxy.ne, hxu.ne, hxv.ne]
    have hynot : y ∉ ({u, v} : Finset V) := by simp [hyu.ne, hyv.ne]
    have hunot : u ∉ ({v} : Finset V) := by simp [huv.ne]
    rw [Finset.card_insert_of_notMem hxnot, Finset.card_insert_of_notMem hynot,
      Finset.card_insert_of_notMem hunot, Finset.card_singleton]

/-- Stiebitz's clique step for a double-critical graph of chromatic number five. -/
theorem exists_clique_four [Fintype V] (G : SimpleGraph V)
    (hasEdge : ∃ u v, G.Adj u v)
    (noFour : ∀ f : V → Fin 4, ¬ ProperOn G Set.univ f)
    (deleted : ∀ {u v}, G.Adj u v → ∃ f : V → Fin 3, ProperOn G ({u, v} : Set V)ᶜ f)
    (common : ∀ {u v} {f : V → Fin 3}, G.Adj u v →
      ProperOn G ({u, v} : Set V)ᶜ f →
      ∀ i : Fin 3, ∃ w, G.Adj u w ∧ G.Adj v w ∧ f w = i) :
    ∃ S : Finset V, G.IsClique S ∧ S.card = 4 := by
  classical
  obtain ⟨a, b, hab⟩ := hasEdge
  obtain ⟨color, hcolor⟩ := deleted hab
  obtain ⟨c, hac, hbc, _⟩ := common hab hcolor 0
  have hstart : PrefixChain G 3 := triangle_chain hab hac hbc
  let r := Nat.findGreatest (PrefixChain G) (Fintype.card V)
  have hr : 3 ≤ r :=
    Nat.le_findGreatest (P := PrefixChain G) (prefixChain_bound hstart) hstart
  have hchain : PrefixChain G r :=
    Nat.findGreatest_spec (P := PrefixChain G) (prefixChain_bound hstart) hstart
  obtain ⟨f, hinj, hunique, hconn⟩ := hchain
  let S := prefixVertices f r
  let n := r - 1
  let y := f n
  have hn : n + 1 = r := by dsimp [n]; omega
  obtain ⟨i, hi, hadj⟩ := hconn n (by omega) (by omega)
  let earlierNeighbor (k : ℕ) : Prop := k < n ∧ G.Adj (f k) y
  let j := Nat.findGreatest earlierNeighbor n
  have hj : j < n ∧ G.Adj (f j) y :=
    Nat.findGreatest_spec (P := earlierNeighbor) hi.le ⟨hi, hadj⟩
  let x := f j
  have hxy : G.Adj x y := hj.2
  have hjr : j < r := by omega
  have hnr : n < r := by omega
  have hx : x ∈ S := ⟨j, hjr, rfl⟩
  have hy : y ∈ S := ⟨n, hnr, rfl⟩
  have earlier {w : V} (hw : w ∈ S) (hxw : G.Adj x w) (hyw : G.Adj y w) :
      w ∈ prefixVertices f j := by
    obtain ⟨k, hk, rfl⟩ := hw
    have hkn : k ≠ n := by
      intro e
      subst k
      exact hyw.ne rfl
    have hk' : k < n := by omega
    have hkj : k ≤ j :=
      Nat.le_findGreatest (P := earlierNeighbor) hk'.le ⟨hk', hyw.symm⟩
    have hkne : k ≠ j := by
      intro e
      subst k
      exact hxw.ne rfl
    exact ⟨k, lt_of_le_of_ne hkj hkne, rfl⟩
  have exclude : prefixVertices f j ⊆ ({x, y} : Set V)ᶜ := by
    rintro w ⟨k, hk, rfl⟩
    have hkr : k < r := hk.trans hjr
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun e => hk.ne (hinj hkr hjr e),
      fun e => (hk.trans hj.1).ne (hinj hkr hnr e)⟩
  obtain ⟨col, hcol⟩ := deleted hxy
  obtain ⟨d, hd⟩ := (hunique r le_rfl).1
  have internal_same {u v : V} (hu : u ∈ S) (hv : v ∈ S)
      (hxu : G.Adj x u) (hyu : G.Adj y u) (hxv : G.Adj x v) (hyv : G.Adj y v) :
      col u = col v := by
    have hduv := (third_color (d x) (d y) (d u) (d v)
      (hd hx hy hxy) (hd hu hx hxu.symm) (hd hu hy hyu.symm)).2
      ⟨hd hv hx hxv.symm, hd hv hy hyv.symm⟩
    exact ((hunique j hjr.le).2 col d (prefix_proper_restrict exclude hcol)
      (prefix_proper_restrict (prefixVertices_mono f hjr.le) hd)
      (earlier hu hxu hyu) (earlier hv hxv hyv)).2 hduv
  obtain ⟨w0, hx0, hy0, hc0⟩ := common hxy hcol 0
  obtain ⟨w1, hx1, hy1, hc1⟩ := common hxy hcol 1
  obtain ⟨w2, hx2, hy2, hc2⟩ := common hxy hcol 2
  have different {u v : V} {i j : Fin 3} (hu : col u = i) (hv : col v = j)
      (hij : i ≠ j) : u ≠ v :=
    fun he => hij (hu.symm.trans ((congrArg col he).trans hv))
  have hext : ∃ u v, u ∉ S ∧ v ∉ S ∧ u ≠ v ∧
      G.Adj x u ∧ G.Adj y u ∧ G.Adj x v ∧ G.Adj y v := by
    by_cases h0 : w0 ∈ S
    · have h1 : w1 ∉ S := fun hw =>
        (by decide : (0 : Fin 3) ≠ 1) (hc0.symm.trans
          ((internal_same h0 hw hx0 hy0 hx1 hy1).trans hc1))
      have h2 : w2 ∉ S := fun hw =>
        (by decide : (0 : Fin 3) ≠ 2) (hc0.symm.trans
          ((internal_same h0 hw hx0 hy0 hx2 hy2).trans hc2))
      exact ⟨w1, w2, h1, h2, different hc1 hc2 (by decide), hx1, hy1, hx2, hy2⟩
    · by_cases h1 : w1 ∈ S
      · have h2 : w2 ∉ S := fun hw =>
          (by decide : (1 : Fin 3) ≠ 2) (hc1.symm.trans
            ((internal_same h1 hw hx1 hy1 hx2 hy2).trans hc2))
        exact ⟨w0, w2, h0, h2, different hc0 hc2 (by decide), hx0, hy0, hx2, hy2⟩
      · exact ⟨w0, w1, h0, h1, different hc0 hc1 (by decide), hx0, hy0, hx1, hy1⟩
  obtain ⟨u, v, hu, hv, hne, hxu, hyu, hxv, hyv⟩ := hext
  have noExtension {w : V} (hw : w ∉ S) (hxw : G.Adj x w) (hyw : G.Adj y w) :
      ¬ ∃ e : V → Fin 3, ProperOn G (insert w S) e := by
    intro he
    have hnext : PrefixChain G (r + 1) :=
      extend_prefix hinj hunique hconn hw hx hxw
        (uniqueThree_insert (hunique r le_rfl) hx hy hxy hxw hyw he)
    have hle : r + 1 ≤ r :=
      Nat.le_findGreatest (P := PrefixChain G) (prefixChain_bound hnext) hnext
    omega
  obtain ⟨s, t, hs, ht, hst⟩ := outside_edge hd noFour
  have belongs {w : V} (hw : w ∉ S) (hxw : G.Adj x w) (hyw : G.Adj y w) :
      w = s ∨ w = t := by
    by_contra! hnw
    obtain ⟨e, he⟩ := deleted hst
    apply noExtension hw hxw hyw
    refine ⟨e, prefix_proper_restrict ?_ he⟩
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hzin
    · simp [hnw.1, hnw.2]
    · have hzs : z ≠ s := fun heq => hs (heq ▸ hzin)
      have hzt : z ≠ t := fun heq => ht (heq ▸ hzin)
      simp [hzs, hzt]
  have huv : G.Adj u v := by
    rcases belongs hu hxu hyu with he | he <;>
      rcases belongs hv hxv hyv with he' | he'
    · exact (hne (he.trans he'.symm)).elim
    · simpa only [he, he'] using hst
    · simpa only [he, he'] using hst.symm
    · exact (hne (he.trans he'.symm)).elim
  exact four_clique hxy hxu hxv hyu hyv huv

end DoubleCriticalResearch


open DoubleCriticalResearch

/-- The color-four case and Stiebitz's color-five case
(Discrete Mathematics 64 (1987), 91–93). -/
theorem OMA.solution : OMA.R_opg_double_critical_graph_conjecture_R1.H2 := by
  intro V _ G critical hfour hfive
  have hfinite : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (by norm_num : (5 : ℕ∞) ≠ ⊤) hfive
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfinite
  have hn4 : 4 ≤ n := by rw [← hn] at hfour; exact_mod_cast hfour
  have hn5 : n ≤ 5 := by rw [← hn] at hfive; exact_mod_cast hfive
  have deletion {k : ℕ} (hk : 0 < k) (hχ : G.chromaticNumber = ((k+2 : ℕ) : ℕ∞))
      {u v : V} (huv : G.Adj u v) : ∃ f : V → Fin k, ProperOn G ({u,v} : Set V)ᶜ f :=
    deletion_coloring hk hχ (critical.2 _ _ huv)
  rcases (by omega : n = 4 ∨ n = 5) with rfl | rfl
  · have hχ : G.chromaticNumber = ((2+2 : ℕ) : ℕ∞) := hn.symm
    have noThree := no_smaller_coloring hχ
    obtain ⟨x, y, hxy⟩ := exists_edge_of_no_coloring G noThree
    exact eq_top_of_edge_two G critical.1 (deletion (by decide) hχ) (common_colors G noThree) hxy
  · have hχ : G.chromaticNumber = ((3+2 : ℕ) : ℕ∞) := hn.symm
    have noFour := no_smaller_coloring hχ
    have deleted := @deletion 3 (by decide) hχ
    have common {u v : V} {f : V → Fin 3} (h : G.Adj u v)
        (hf : ProperOn G ({u,v} : Set V)ᶜ f) (i : Fin 3) :
        ∃ w, G.Adj u w ∧ G.Adj v w ∧ f w = i :=
      common_colors G noFour h hf i
    obtain ⟨S, hclique, hcard⟩ :=
      exists_clique_four G (exists_edge_of_no_coloring G noFour) noFour deleted common
    exact eq_top_of_almost_clique G critical.1 deleted common S hclique hcard
