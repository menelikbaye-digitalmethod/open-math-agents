import FormalConjectures.ErdosProblems.«766»
import Mathlib.Combinatorics.SimpleGraph.Extremal.ErdosStoneSimonovits

/-! Edge-deletion criteria for strict steps of the minimum extremal number. -/

open SimpleGraph
open scoped SimpleGraph

namespace Erdos766Minimum

private theorem from_edges {V : Type*} {s : Set (Sym2 V)}
    (hs : s ⊆ (⊤ : SimpleGraph V).edgeSet) : (fromEdgeSet s).edgeSet = s := by
  rw [edgeSet_fromEdgeSet, sdiff_eq_left]
  exact Set.disjoint_left.2 fun _ he hd => (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet (hs he) hd

/-- Weak monotonicity holds even at unattainable edge counts, where the
minimum takes its specified value of infinity. -/
theorem minExtremalNumber_mono (n k : ℕ) :
    Monotone (Erdos766.minExtremalNumber n k) := by
  intro l l' hll'
  apply le_iInf₂
  intro F hF
  obtain ⟨s, hs, hcard⟩ := Set.exists_subset_card_eq (hF ▸ hll')
  have htop : s ⊆ (⊤ : SimpleGraph (Fin k)).edgeSet := hs.trans (edgeSet_mono le_top)
  have he : (fromEdgeSet s).edgeSet = s := from_edges htop
  have hsub : fromEdgeSet s ≤ F := by rwa [← edgeSet_subset_edgeSet, he]
  exact (Erdos766.minExtremalNumber_le n (fromEdgeSet s) (he.symm ▸ hcard)).trans
    (by exact_mod_cast (IsContained.of_le hsub).extremalNumber_le (n := n))

/-- A graph avoiding every one-edge deletion of a forbidden graph can have
any one missing edge added and still avoid the forbidden graph. -/
theorem extremalNumber_gt_of_all_deletions_free {n k : ℕ}
    (hkn : k ≤ n) (F : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n))
    (e₀ : F.edgeSet)
    (hfree : ∀ e : F.edgeSet, (F.deleteEdges {e.val}).Free G) :
    G.edgeSet.ncard < extremalNumber n F := by
  classical
  have htop : G ≠ ⊤ := by
    intro h
    exact hfree e₀ (h ▸ (isContained_top_iff.mpr ⟨Fin.castLEEmb hkn⟩))
  have hnot : ¬ (⊤ : SimpleGraph (Fin n)).edgeSet ⊆ G.edgeSet := by
    intro h
    exact htop (top_le_iff.mp (edgeSet_subset_edgeSet.mp h))
  obtain ⟨a,ha,hag⟩ := Set.not_subset.mp hnot
  have hs : insert a G.edgeSet ⊆ (⊤ : SimpleGraph (Fin n)).edgeSet :=
    Set.insert_subset ha (edgeSet_mono le_top)
  let X := fromEdgeSet (insert a G.edgeSet)
  have hX : X.edgeSet = insert a G.edgeSet := from_edges hs
  have hXfree : F.Free X := by
    intro hcopy
    obtain ⟨f, hf⟩ := isContained_iff_exists_le_comap.mp hcopy
    have hmaps (e : Sym2 (Fin k)) (he : e ∈ F.edgeSet) :
        f.sym2Map e ∈ insert a G.edgeSet := by
      rw [← hX]
      induction e using Sym2.ind with
      | _ u v => exact hf he
    have hdel (e : F.edgeSet)
        (hchoose : ∀ d ∈ F.edgeSet, f.sym2Map d = a → d = e.val) : False := by
      apply hfree e
      apply isContained_iff_exists_le_comap.mpr
      refine ⟨f, edgeSet_subset_edgeSet.mp ?_⟩
      rw [edgeSet_deleteEdges]
      rintro d ⟨hd, hne⟩
      have hg : f.sym2Map d ∈ G.edgeSet :=
        (Set.mem_insert_iff.mp (hmaps d hd)).resolve_left
          (fun he => hne ((Set.mem_singleton_iff).mpr (hchoose d hd he)))
      induction d using Sym2.ind with
      | _ u v => exact hg
    by_cases he : ∃ d ∈ F.edgeSet, f.sym2Map d = a
    · obtain ⟨d,hd,hda⟩ := he
      exact hdel ⟨d,hd⟩ (fun v _ hv => f.sym2Map.injective (hv.trans hda.symm))
    · exact hdel e₀ (fun d hd hda => (he ⟨d,hd,hda⟩).elim)
  have hx := card_edgeFinset_le_extremalNumber hXfree
  rw [Fintype.card_fin, ← Set.ncard_coe_finset, coe_edgeFinset, hX,
    Set.ncard_insert_of_notMem hag] at hx
  omega

/-- If the graph attaining the upper minimum has a deletion contained in all
its other deletions, then the adjacent comparison is strict. An edge-transitive
minimizer is a particular case. -/
theorem minExtremalNumber_lt_of_deletion_contained {n k l : ℕ} (hkn : k ≤ n) (hl : 0 < l)
    (F : SimpleGraph (Fin k)) (hF : F.edgeSet.ncard = l+1)
    (hmin : Erdos766.minExtremalNumber n k (l+1) = (extremalNumber n F : ℕ∞))
    (e₀ : F.edgeSet)
    (hdel : ∀ e : F.edgeSet, F.deleteEdges {e₀.val} ⊑ F.deleteEdges {e.val}) :
    Erdos766.minExtremalNumber n k l < Erdos766.minExtremalNumber n k (l+1) := by
  classical
  let D := F.deleteEdges {e₀.val}
  have hD : D.edgeSet.ncard = l := by
    dsimp [D]
    rw [edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem e₀.property, hF]
    omega
  have hDne : D ≠ ⊥ := by
    intro h
    simp [h] at hD
    omega
  obtain ⟨G, hdec, hmax⟩ := exists_isExtremal_free (V := Fin n) hDne
  let : DecidableRel G.Adj := hdec
  have hG : G.edgeSet.ncard = extremalNumber n D := by
    simpa [← Set.ncard_coe_finset] using (isExtremal_free_iff.mp hmax).2
  have havoid (e : F.edgeSet) : (F.deleteEdges {e.val}).Free G :=
    fun h => hmax.prop ((hdel e).trans h)
  have hgap := extremalNumber_gt_of_all_deletions_free hkn F G e₀ havoid
  rw [hG] at hgap
  rw [hmin]
  exact (Erdos766.minExtremalNumber_le n D hD).trans_lt (by exact_mod_cast hgap)


end Erdos766Minimum

/- A uniform separation of bipartite forbidden graphs from nonbipartite ones. -/

open Filter SimpleGraph Fintype
open scoped SimpleGraph

namespace Erdos766Minimum

private theorem extremalNumber_le_sq {W : Type*} (H : SimpleGraph W) (n : ℕ) :
    extremalNumber n H ≤ n^2 := by
  classical
  rw [← card_fin n, extremalNumber_le_iff]
  intro G _ hG
  have h := G.card_edgeFinset_le_card_choose_two
  rw [card_fin] at h
  simpa using h.trans (Nat.choose_le_pow n 2)

private theorem edgeFinset_ge_of_minDegree (n : ℕ) (G : SimpleGraph (Fin (n+1)))
    [DecidableRel G.Adj] (v : Fin (n+1)) :
    G.degree v ≤ G.edgeFinset.card := by
  simpa [card_incidenceFinset_eq_degree] using
    Finset.card_le_card (G.incidenceFinset_subset v)

theorem eventually_small_complete_bipartite_extremal (t : ℕ) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, extremalNumber n (completeEquipartiteGraph 2 t) < n^2/4 := by
  classical
  let H := completeEquipartiteGraph 2 t
  have hH : H ≠ ⊥ := by
    let a : Fin t := ⟨0,ht⟩
    have he : H.Adj (0,a) (1,a) := by change (0 : Fin 2) ≠ 1; decide
    intro h
    simp [h] at he
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_completeEquipartiteGraph_isContained_of_minDegree (ε := 1/8)
      (by norm_num) 1 t)
  have hb (n : ℕ) : 8 * extremalNumber n H ≤ n^2 + 8*N^2 := by
    induction n with
    | zero =>
      have h := extremalNumber_le_sq H 0
      omega
    | succ m ih =>
      by_cases hlarge : N ≤ m+1
      · obtain ⟨G,hdec,hmax⟩ := exists_isExtremal_free (V := Fin (m+1)) hH
        let : DecidableRel G.Adj := hdec
        have hG : G.edgeFinset.card = extremalNumber (m+1) H := by
          simpa using card_edgeFinset_of_isExtremal_free hmax
        have hdeg : (G.minDegree : ℝ) < (1/8:ℝ) * (m+1) := by
          by_contra! h
          apply hmax.prop
          exact hN (m+1) hlarge (G := G) (by norm_num; exact h)
        obtain ⟨v,hv⟩ := G.exists_minimal_degree_vertex
        have hd : 8 * G.degree v ≤ m+1 := by
          have hh : (8:ℝ) * G.minDegree < ((m+1 : ℕ) : ℝ) := by push_cast; linarith
          have hh' : 8*G.minDegree < m+1 := by exact_mod_cast hh
          omega
        have hdelete := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hmax.prop v
        rw [card_edgeFinset_deleteIncidenceSet, Fintype.card_fin, Nat.add_sub_cancel] at hdelete
        have hdegEdge := edgeFinset_ge_of_minDegree m G v
        have hstep : extremalNumber (m+1) H ≤ extremalNumber m H + G.degree v := by omega
        have hquad : m^2 + (m+1) ≤ (m+1)^2 := by nlinarith
        omega
      · have h := extremalNumber_le_sq H (m+1)
        have hn' : (m+1)^2 ≤ N^2 := Nat.pow_le_pow_left (by omega) _
        omega
  filter_upwards [eventually_ge_atTop (8*N^2+8)] with n hn
  have hq : 8*N^2+8 ≤ n^2 := by
    have hn' : n ≤ n^2 := by
      cases n <;> simp [pow_two]
    exact hn.trans hn'
  change extremalNumber n H < n^2/4
  have hb' := hb n
  have hd := Nat.mod_lt (n^2) (by decide : 0 < 4)
  have hm := Nat.mod_add_div (n^2) 4
  omega

/-- A bipartite graph on `k` vertices embeds in the complete bipartite graph
with `k` vertices in each part. -/
theorem bipartite_isContained_equipartite {k : ℕ} {F : SimpleGraph (Fin k)}
    (hF : F.IsBipartite) : F ⊑ completeEquipartiteGraph 2 k := by
  obtain ⟨c⟩ := hF
  refine ⟨⟨⟨fun v => (c v,v), ?_⟩, fun _ _ he => congrArg Prod.snd he⟩⟩
  intro u v huv
  exact c.valid huv

theorem eventually_bipartite_extremal_lt_quarter (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ F : SimpleGraph (Fin k), F.IsBipartite →
      extremalNumber n F < n^2/4 := by
  filter_upwards [eventually_small_complete_bipartite_extremal k hk] with n hn F hF
  exact (bipartite_isContained_equipartite hF).extremalNumber_le.trans_lt hn

end Erdos766Minimum

/- Balanced bipartite witnesses and maximum-size bipartite forbidden graphs. -/

open Filter SimpleGraph Fintype
open scoped SimpleGraph

namespace Erdos766Minimum

theorem completeBipartite_edge_count (A B : Type*) [Fintype A] [Fintype B] :
    (completeBipartiteGraph A B).edgeSet.ncard = card A * card B := by
  have h := congrArg ENat.toNat (encard_edgeSet_completeBipartiteGraph (W₁ := A) (W₂ := B))
  simpa [← Set.ncard_def] using h

theorem completeBipartite_isBipartite (A B : Type*) :
    (completeBipartiteGraph A B).IsBipartite := by
  refine ⟨Coloring.mk (fun v => v.elim (fun _ => 0) (fun _ => 1)) ?_⟩
  rintro (a|b) (c|d) h <;> simp_all

private theorem balanced_product (n : ℕ) : (n/2)*(n-n/2) = n^2/4 := by
  let q := n/2
  have h : n = 2*q + n%2 := by dsimp [q]; omega
  have hd : n%2 = 0 ∨ n%2 = 1 := by omega
  rcases hd with h0 | h1
  · have ht : n = 2*q := by omega
    have ht' : n-n/2 = q := by omega
    have hs : n^2 = q*q*4 := by rw [ht]; ring
    calc
      (n/2)*(n-n/2) = q*q := by rw [ht']
      _ = n^2/4 := by rw [hs]; omega
  · have ht : n = 2*q+1 := by omega
    have ht' : n-n/2 = q+1 := by omega
    have hs : n^2 = (q*(q+1))*4+1 := by rw [ht]; ring
    calc
      (n/2)*(n-n/2) = q*(q+1) := by rw [ht']
      _ = n^2/4 := by rw [hs]; omega

private theorem iso_ncard_edgeSet {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard :=
  Nat.card_congr e.mapEdgeSet

/-- A balanced complete bipartite graph has the prescribed maximum number
of edges on its order. -/
private theorem exists_balanced_bipartite (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = n^2/4 ∧ G.IsBipartite := by
  let K := completeBipartiteGraph (Fin (n/2)) (Fin (n-n/2))
  let e : Fin (n/2) ⊕ Fin (n-n/2) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega))
  let G := K.map e
  let ei : K ≃g G := Iso.map e K
  refine ⟨G,?_,?_⟩
  · have hc := completeBipartite_edge_count (Fin (n/2)) (Fin (n-n/2))
    change K.edgeSet.ncard = _ at hc
    rw [iso_ncard_edgeSet ei,card_fin,card_fin] at hc
    exact hc.trans (balanced_product n)
  · obtain ⟨c⟩ := completeBipartite_isBipartite (Fin (n/2)) (Fin (n-n/2))
    exact ⟨c.comp ei.symm.toHom⟩

theorem nonbipartite_extremal_ge_quarter {k : ℕ} {F : SimpleGraph (Fin k)}
    (hF : ¬F.IsBipartite) (n : ℕ) : n^2/4 ≤ extremalNumber n F := by
  classical
  obtain ⟨G,hcard,hG⟩ := exists_balanced_bipartite n
  have hfree : F.Free G := by
    rintro ⟨f⟩
    obtain ⟨c⟩ := hG
    exact hF ⟨c.comp f.toHom⟩
  have h := card_edgeFinset_le_extremalNumber hfree
  simpa [← Set.ncard_coe_finset, hcard] using h

private theorem edge_restriction {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (hl : l ≤ G.edgeSet.ncard) : ∃ H ≤ G, H.edgeSet.ncard = l := by
  obtain ⟨s,hs,hc⟩ := Set.exists_subset_card_eq hl
  have he : (fromEdgeSet s).edgeSet = s := by
    rw [edgeSet_fromEdgeSet, sdiff_eq_left]
    exact Set.disjoint_left.mpr fun e he hd => G.not_isDiag_of_mem_edgeSet (hs he) hd
  exact ⟨fromEdgeSet s, by rwa [← edgeSet_subset_edgeSet,he], he.symm ▸ hc⟩

theorem exists_bipartite_of_edge_count_le {k l : ℕ} (hl : l ≤ k^2/4) :
    ∃ B : SimpleGraph (Fin k), B.edgeSet.ncard = l ∧ B.IsBipartite := by
  obtain ⟨G,hG,hbip⟩ := exists_balanced_bipartite k
  obtain ⟨B,hB,he⟩ := edge_restriction (G := G) (l := l) (hG.symm ▸ hl)
  exact ⟨B,he,Colorable.mono_left hB hbip⟩

theorem exists_minimizer {n k l : ℕ} (hex : ∃ F : SimpleGraph (Fin k), F.edgeSet.ncard = l) :
    ∃ F : SimpleGraph (Fin k), F.edgeSet.ncard = l ∧
      Erdos766.minExtremalNumber n k l = (extremalNumber n F : ℕ∞) := by
  classical
  let P (m : ℕ) := ∃ F : SimpleGraph (Fin k), F.edgeSet.ncard = l ∧ extremalNumber n F = m
  have hP : ∃ m, P m := by
    obtain ⟨F,hF⟩ := hex
    exact ⟨_,F,hF,rfl⟩
  obtain ⟨F,hF,hmin⟩ := Nat.find_spec hP
  refine ⟨F,hF,le_antisymm (Erdos766.minExtremalNumber_le n F hF) ?_⟩
  refine le_iInf₂ fun G hG => ?_
  exact_mod_cast hmin.symm ▸ Nat.find_min' hP (show P (extremalNumber n G) from ⟨G,hG,rfl⟩)

/-- At every edge count up to the balanced bipartite maximum, every
minimizer is bipartite once the host order is sufficiently large. The
threshold is uniform over the edge count. -/
theorem eventually_minimizer_bipartite (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ l ≤ k^2/4, ∀ F : SimpleGraph (Fin k),
      Erdos766.minExtremalNumber n k l = (extremalNumber n F : ℕ∞) → F.IsBipartite := by
  filter_upwards [eventually_bipartite_extremal_lt_quarter k hk] with n hn l hl F hm
  obtain ⟨B,he,hBip⟩ := exists_bipartite_of_edge_count_le hl
  by_contra! hF
  have hleft : extremalNumber n F ≤ extremalNumber n B := by
    have hb := Erdos766.minExtremalNumber_le n B he
    rw [hm] at hb
    exact_mod_cast hb
  have hq := nonbipartite_extremal_ge_quarter hF n
  exact (not_lt_of_ge (hq.trans hleft)) (hn B hBip)

/-- A bipartite graph at the maximum allowed edge count has all edges
between its two colour classes. -/
theorem bipartite_full_at_max {k : ℕ} (F : SimpleGraph (Fin k))
    (c : F.Coloring (Fin 2)) (hF : F.edgeSet.ncard = k^2/4) :
    ∀ u v, F.Adj u v ↔ c u ≠ c v := by
  classical
  let S : Set (Fin k) := {v | c v = 0}
  let P : SimpleGraph (Fin k) := (⊤ : SimpleGraph (Fin 2)).comap c
  let e : S ⊕ (Sᶜ : Set (Fin k)) ≃ Fin k := Equiv.Set.sumCompl S
  have hc_left (v : S) : c v = 0 := v.property
  have hc_right (v : (Sᶜ : Set (Fin k))) : c v = 1 := by
    have hne : c v ≠ 0 := v.property
    rcases Fin.eq_zero_or_eq_succ (c v) with h | ⟨a,h⟩
    · exact (hne h).elim
    · have : a = 0 := Subsingleton.elim _ _
      subst a
      exact h
  let ei : completeBipartiteGraph S (Sᶜ : Set (Fin k)) ≃g P :=
    { toEquiv := e
      map_rel_iff' := by
        rintro (u|u) (v|v) <;> change (c u.val ≠ c v.val) ↔ _
        · rw [hc_left u,hc_left v]; simp
        · rw [hc_left u,hc_right v]; simp
        · rw [hc_right u,hc_left v]; simp
        · rw [hc_right u,hc_right v]; simp }
  have hle : F ≤ P := fun u v h => c.valid h
  have hcount : P.edgeSet.ncard = card S * card (Sᶜ : Set (Fin k)) :=
    (iso_ncard_edgeSet ei).symm.trans (completeBipartite_edge_count _ _)
  have hsum : card S + card (Sᶜ : Set (Fin k)) = k := by
    simpa only [card_sum,card_fin] using card_congr e
  have hbound : P.edgeSet.ncard ≤ k^2/4 := by
    rw [hcount,Nat.le_div_iff_mul_le (by decide : 0 < 4)]
    have hsum' : (card S : ℤ) + (card (Sᶜ : Set (Fin k)) : ℤ) = k := by exact_mod_cast hsum
    have hq : (card S : ℤ) * (card (Sᶜ : Set (Fin k)) : ℤ) * 4 ≤ (k : ℤ)^2 := by
      rw [← hsum']
      nlinarith [sq_nonneg ((card S : ℤ) - (card (Sᶜ : Set (Fin k)) : ℤ))]
    exact_mod_cast hq
  have hEq : F = P := edgeSet_injective
    (Set.eq_of_subset_of_ncard_le (edgeSet_mono hle) (hF.symm ▸ hbound))
  intro u v
  exact (congrArg (fun G : SimpleGraph (Fin k) => G.Adj u v) hEq).to_iff

private theorem swap_preserves_colour {V C : Type*} [DecidableEq V] (c : V → C)
    {a b : V} (hab : c a = c b) (w : V) : c (Equiv.swap a b w) = c w := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> first | rfl | assumption | exact hab.symm

/-- All single-edge deletions in a complete bipartite graph of two colour
classes contain one another. -/
theorem full_bipartite_deletions_contained {k : ℕ} (F : SimpleGraph (Fin k))
    (c : Fin k → Fin 2) (hf : ∀ u v, F.Adj u v ↔ c u ≠ c v)
    (e₀ e : F.edgeSet) : F.deleteEdges {e₀.val} ⊑ F.deleteEdges {e.val} := by
  classical
  have oriented (d : F.edgeSet) : ∃ a b : Fin k, (d : Sym2 (Fin k)) = s(a,b) ∧ c a = 0 ∧ c b = 1 := by
    have hd : ∃ a b : Fin k, (d : Sym2 (Fin k)) = s(a,b) :=
      Sym2.inductionOn (d : Sym2 (Fin k)) fun a b => ⟨a,b,rfl⟩
    obtain ⟨a,b,hd⟩ := hd
    have hab : c a ≠ c b := (hf a b).mp (F.mem_edgeSet.mp (hd ▸ d.property))
    have hcases : (c a = 0 ∧ c b = 1) ∨ (c b = 0 ∧ c a = 1) := by
      generalize c a = ca at hab ⊢
      generalize c b = cb at hab ⊢
      fin_cases ca <;> fin_cases cb <;> simp_all
    rcases hcases with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact ⟨a,b,hd,ha,hb⟩
    · exact ⟨b,a,hd.trans (Sym2.eq_swap ..),ha,hb⟩
  obtain ⟨a,b,he₀,ha,hb⟩ := oriented e₀
  obtain ⟨u,v,he,hu,hv⟩ := oriented e
  let σ := (Equiv.swap a u).trans (Equiv.swap b v)
  have hab : a ≠ b := fun h => by rw [h,hb] at ha; contradiction
  have hav : a ≠ v := fun h => by rw [h,hv] at ha; contradiction
  have hub : u ≠ b := fun h => by rw [h,hb] at hu; contradiction
  have huv : u ≠ v := fun h => by rw [h,hv] at hu; contradiction
  have hσa : σ a = u := by simp [σ, Equiv.swap_apply_of_ne_of_ne hub huv]
  have hσb : σ b = v := by simp [σ, Equiv.swap_apply_of_ne_of_ne hab.symm hub.symm]
  have hσ (w : Fin k) : c (σ w) = c w :=
    (swap_preserves_colour c (hb.trans hv.symm) _).trans
      (swap_preserves_colour c (ha.trans hu.symm) _)
  have hmap : σ.toEmbedding.sym2Map e₀.val = e.val := by
    rw [he₀,he]
    change s(σ a,σ b) = s(u,v)
    rw [hσa,hσb]
  refine ⟨⟨⟨σ, ?_⟩,σ.injective⟩⟩
  intro p q hadj
  rw [deleteEdges_adj] at hadj ⊢
  refine ⟨(hf _ _).mpr (by rw [hσ,hσ]; exact (hf _ _).mp hadj.1), ?_⟩
  intro hbad
  apply hadj.2
  apply Set.mem_singleton_iff.mpr
  apply σ.toEmbedding.sym2Map.injective
  rw [hmap]
  exact Set.mem_singleton_iff.mp hbad

/-- The last adjacent comparison in #766 is strictly increasing for all
sufficiently large hosts whenever the two levels belong to the interval. -/
theorem eventually_strict_final_step (k : ℕ) (l : ℕ) (hl : k < l) (hend : l+1 = k^2/4) :
    ∀ᶠ n : ℕ in atTop,
      Erdos766.minExtremalNumber n k l < Erdos766.minExtremalNumber n k (l+1) := by
  have hk : 0 < k := by
    by_contra! hn
    have hk' : k = 0 := by omega
    simp [hk'] at hend
  filter_upwards [eventually_minimizer_bipartite k hk, eventually_ge_atTop k] with n hb hn
  obtain ⟨B,hB,_⟩ := exists_bipartite_of_edge_count_le (k := k) hend.le
  obtain ⟨F,hF,hm⟩ := exists_minimizer (n := n) ⟨B,hB⟩
  obtain ⟨c⟩ := hb (l+1) hend.le F hm
  have hc := bipartite_full_at_max F c (hF.trans hend)
  have hne : 0 < F.edgeSet.ncard := by omega
  obtain ⟨e₀,he₀⟩ := Set.nonempty_of_ncard_ne_zero hne.ne'
  exact minExtremalNumber_lt_of_deletion_contained hn (by omega) F hF hm ⟨e₀,he₀⟩
    (fun e => full_bipartite_deletions_contained F c hc _ e)

end Erdos766Minimum

/- Exact reduction to interior adjacent comparisons between bipartite graphs. -/

open Filter SimpleGraph

namespace Erdos766Minimum

theorem interiorBipartiteStrictness_implies_target
    (h : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, k < l → l+1 < k^2/4 →
      ∃ A : SimpleGraph (Fin k), A.edgeSet.ncard = l ∧ A.IsBipartite ∧
        ∀ B : SimpleGraph (Fin k), B.edgeSet.ncard = l+1 → B.IsBipartite →
          extremalNumber n A < extremalNumber n B) :
    type_of% @Erdos766.erdos_766.variants.minExtremalNumber_strictMonoOn := by
  intro k
  by_cases hk : k = 0
  · subst k
    exact Filter.Eventually.of_forall (by simp [StrictMonoOn])
  have hend : ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, k < l → l+1 = k^2/4 →
      Erdos766.minExtremalNumber n k l < Erdos766.minExtremalNumber n k (l+1) := by
    by_cases htop : k < k^2/4-1
    · have he : (k^2/4-1)+1 = k^2/4 := by omega
      filter_upwards [eventually_strict_final_step k _ htop he] with n hn l hl hle
      have : l = k^2/4-1 := by omega
      subst l
      exact hn
    · exact Filter.Eventually.of_forall fun n l hl hle => False.elim (htop (by omega))
  filter_upwards [h k, eventually_minimizer_bipartite k (Nat.pos_of_ne_zero hk), hend] with n hi hb he
  apply strictMonoOn_of_lt_succ Set.ordConnected_Ioc
  intro l _ hl hu
  rw [Set.mem_Ioc] at hl hu
  change k < l+1 ∧ l+1 ≤ k^2/4 at hu
  change Erdos766.minExtremalNumber n k l < Erdos766.minExtremalNumber n k (l+1)
  by_cases hm : l+1 = k^2/4
  · exact he l hl.1 hm
  · obtain ⟨b,hb',_⟩ := exists_bipartite_of_edge_count_le (k := k) hu.2
    obtain ⟨B,hB,hBmin⟩ := exists_minimizer (n := n) ⟨b,hb'⟩
    obtain ⟨A,hA,_,hstrict⟩ := hi l hl.1 (by omega)
    have hBip := hb (l+1) hu.2 B hBmin
    rw [hBmin]
    exact (Erdos766.minExtremalNumber_le n A hA).trans_lt (by exact_mod_cast hstrict B hB hBip)

end Erdos766Minimum

namespace OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R2

open Filter SimpleGraph
open scoped SimpleGraph

/-- Interior adjacent comparisons for sparse bipartite forbidden graphs. -/
def H1 : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, k < l → l+1 < k^2/4 → l+1 ≤ 2*k-3 →
    ∃ A : SimpleGraph (Fin k), A.edgeSet.ncard = l ∧ A.IsBipartite ∧
      ∀ B : SimpleGraph (Fin k), B.edgeSet.ncard = l+1 → B.IsBipartite →
        extremalNumber n A < extremalNumber n B

/-- Interior adjacent comparisons above the sparse range. -/
def H2 : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, k < l → l+1 < k^2/4 → 2*k-3 < l+1 →
    ∃ A : SimpleGraph (Fin k), A.edgeSet.ncard = l ∧ A.IsBipartite ∧
      ∀ B : SimpleGraph (Fin k), B.edgeSet.ncard = l+1 → B.IsBipartite →
        extremalNumber n A < extremalNumber n B

theorem main : H1 → H2 →
    type_of% @Erdos766.erdos_766.variants.minExtremalNumber_strictMonoOn := by
  intro h1 h2
  apply Erdos766Minimum.interiorBipartiteStrictness_implies_target
  intro k
  filter_upwards [h1 k,h2 k] with n hs hd l hl hu
  by_cases h : l+1 ≤ 2*k-3
  · exact hs l hl hu h
  · exact hd l hl hu (Nat.lt_of_not_ge h)

end OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R2
