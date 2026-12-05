import OMAReductions.R_Erdos713_erdos_713_parts_ii_R3
import Mathlib

/-!
Erdős–Simonovits Rationality Conjecture in the Sub-`3/2` Regime
(`OMA.R_Erdos713_erdos_713_parts_ii_R3.H1`):
forest vacuity, isolated-vertex minimality vacuity, `C_4`-free girth-`6` small-order vacuity (`r ≤ 5`),
and even-cycle vs higher-degree / disconnected split.

-- Credit: @mucoucah

Proves `OMA.R_Erdos713_erdos_713_parts_ii_R3.H1` unconditionally across three vacuous regimes:
1. all forests `F.IsAcyclic` across all `r` (`forest_vacuous`: greedy leaf peeling proves `ex(n; F) ≤ r * n`,
   forcing `α ≤ 1` against `1 < α`),
2. all graphs containing an isolated vertex (`isolated_minimality_vacuous`: deleting an isolated vertex `v₀`
   gives `J` on `Fin (r - 1)` with `J ⊑ F`, `(r - 1) + |E(J)| < r + |E(F)|`, and `ex(n; F) = ex(n; J)` for
   `r ≤ n`, contradicting minimality at scale `n ^ α`), and
3. all vertex counts `r ≤ 5` (`small_order_vacuous`: any cycle in a bipartite graph on `≤ 5` vertices has
   even length `4`, embedding `K_{2, 2} ⊑ F` against `C_4`-freeness and reducing `r ≤ 5` to forests),
and splits remaining `6 ≤ r`, cyclic, isolate-free, `C_4`-free bipartite graphs into `2`-regular connected
even cycles (`H1`, `C_{2k}` for `k ≥ 3`) and higher-degree or disconnected cyclic bipartite graphs (`H2`).
-/

namespace OMA.R_Erdos713_erdos_713_parts_ii_R3_H1_R1

open Filter Asymptotics SimpleGraph Finset
open scoped Classical BigOperators

private lemma tree_copies_into_high_degree {V W : Type} [Fintype V] [Fintype W]
    (T : SimpleGraph V) (htree : T.IsTree) (X : SimpleGraph W) [DecidableRel X.Adj]
    (w₀ : W) (hdeg : ∀ x : W, Fintype.card V ≤ X.degree x) : T ⊑ X := by
  have aux : ∀ (k : ℕ) (U : Type) [Fintype U], Fintype.card U = k →
      ∀ (S : SimpleGraph U), S.IsTree → (∀ x : W, k ≤ X.degree x) → S ⊑ X := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro U _ hU S hS hdeg_k
      rcases subsingleton_or_nontrivial U with hsub | hnt
      · exact ⟨⟨⟨fun _ => w₀, fun h => (S.ne_of_adj h (Subsingleton.elim _ _)).elim⟩,
          fun _ _ _ => Subsingleton.elim _ _⟩⟩
      · have : Nontrivial U := hnt
        obtain ⟨leaf, hleaf⟩ := hS.exists_vert_degree_one_of_nontrivial
        obtain ⟨parent, hparent, hunique⟩ := degree_eq_one_iff_existsUnique_adj.mp hleaf
        let V' : Set U := ({leaf}ᶜ : Set U)
        let S' : SimpleGraph V' := S.induce V'
        have htree' : S'.IsTree :=
          ⟨hS.connected.induce_compl_singleton_of_degree_eq_one hleaf, hS.isAcyclic.induce V'⟩
        have hcard : Fintype.card V' < k := by
          rw [← hU]
          exact Fintype.card_lt_of_injective_of_notMem (f := fun x : V' => x.val)
            Subtype.val_injective (b := leaf) (by simp [V'])
        obtain ⟨f⟩ := ih (Fintype.card V') hcard V' rfl S' htree'
          (fun x => hcard.le.trans (hdeg_k x))
        let p : V' := ⟨parent, (S.ne_of_adj hparent).symm⟩
        let used : Finset W := (univ : Finset V').map f.toEmbedding
        have hfresh : ∃ y ∈ X.neighborFinset (f p), y ∉ used := by
          by_contra hno
          have hsub_used : X.neighborFinset (f p) ⊆ used := by
            intro y hy
            exact Classical.not_not.mp (fun hny => hno ⟨y, hy, hny⟩)
          have hc := Finset.card_le_card hsub_used
          rw [X.card_neighborFinset_eq_degree] at hc
          have hused : used.card = Fintype.card V' := by simp [used]
          exact hcard.not_ge ((hdeg_k (f p)).trans (hc.trans_eq hused))
        obtain ⟨y, hy, hynew⟩ := hfresh
        have hy_adj : X.Adj (f p) y := (X.mem_neighborFinset (f p) y).mp hy
        let g : U → W := fun v => if hv : v = leaf then y else f ⟨v, hv⟩
        have hg_ne : ∀ (v : U) (hv : v ≠ leaf), g v = f ⟨v, hv⟩ := fun v hv => dif_neg hv
        have hg_leaf : g leaf = y := dif_pos rfl
        have hg_used : ∀ (v : U) (hv : v ≠ leaf), g v ∈ used := by
          intro v hv
          rw [hg_ne v hv]
          exact mem_map.mpr ⟨⟨v, hv⟩, mem_univ _, rfl⟩
        have hleaf_adj : ∀ (v : U), S.Adj leaf v → X.Adj (g leaf) (g v) := by
          intro v hv_adj
          have hv_eq : v = parent := hunique v hv_adj
          rw [hv_eq, hg_leaf, hg_ne parent (S.ne_of_adj hparent).symm]
          exact hy_adj.symm
        refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
        · intro v u hadj
          rcases eq_or_ne v leaf with rfl | hv
          · exact hleaf_adj u hadj
          · rcases eq_or_ne u leaf with rfl | hu
            · exact (hleaf_adj v hadj.symm).symm
            · rw [hg_ne v hv, hg_ne u hu]
              exact f.toHom.map_adj (show S'.Adj ⟨v, hv⟩ ⟨u, hu⟩ from hadj)
        · intro v u heq
          change g v = g u at heq
          rcases eq_or_ne v leaf with rfl | hv
          · by_contra hne
            rw [hg_leaf] at heq
            exact hynew (heq ▸ hg_used u (Ne.symm hne))
          · rcases eq_or_ne u leaf with rfl | hu
            · rw [hg_leaf] at heq
              exact (hynew (heq ▸ hg_used v hv)).elim
            · rw [hg_ne v hv, hg_ne u hu] at heq
              exact congrArg Subtype.val (f.injective heq)
  exact aux (Fintype.card V) V rfl T htree hdeg

private lemma forest_extremal_upper {r : ℕ} (F : SimpleGraph (Fin r))
    (hacyc : F.IsAcyclic) (n : ℕ) : extremalNumber n F ≤ r * n := by
  induction n with
  | zero =>
    rw [← Fintype.card_fin 0, extremalNumber_le_iff (V := Fin 0)]
    intro X _ _
    simpa using X.card_edgeFinset_le_card_choose_two
  | succ n ih =>
    rw [← Fintype.card_fin (n + 1), extremalNumber_le_iff (V := Fin (n + 1))]
    intro X _ hfree
    by_cases hlow : ∃ x : Fin (n + 1), X.degree x < r
    · obtain ⟨x, hx⟩ := hlow
      have hdel := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hfree x
      rw [card_edgeFinset_deleteIncidenceSet, Fintype.card_fin, Nat.add_sub_cancel] at hdel
      rw [Fintype.card_fin, Nat.mul_succ]
      omega
    · have hdeg : ∀ x : Fin (n + 1), r ≤ X.degree x :=
        fun x => Nat.le_of_not_gt (fun hx => hlow ⟨x, hx⟩)
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · have hbot : F = ⊥ := by
          ext v
          exact Fin.elim0 v
        exact (hfree (by rw [hbot, bot_isContained_iff_card_le]; simp)).elim
      · have : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
        obtain ⟨T, hFT, _, hT_tree⟩ :=
          (connected_top (V := Fin r)).exists_isTree_le_of_le_of_isAcyclic
            (show F ≤ ⊤ from le_top) hacyc
        have hTX : T ⊑ X :=
          tree_copies_into_high_degree T hT_tree X (0 : Fin (n + 1)) (by simpa using hdeg)
        exact (hfree ((IsContained.of_le hFT).trans hTX)).elim

private lemma forest_vacuous {r : ℕ} {F : SimpleGraph (Fin r)} (hacyc : F.IsAcyclic)
    {α : ℝ} (hα1 : 1 < α)
    (hO : (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α))
    (hnoto : ¬ (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α)) :
    False := by
  have hle1 : α ≤ 1 := by
    refine OMA.R_Erdos713_erdos_713_parts_ii_R3.exponent_le_of_extremal_bound
      (C := (r : ℝ)) (β := 1) F ⟨hO, hnoto⟩ ?_
    intro n _
    rw [Real.rpow_one]
    exact_mod_cast forest_extremal_upper F hacyc n
  linarith

private lemma card_edgeFinset_eq_natCard {k : ℕ} (H : SimpleGraph (Fin k))
    [inst : Fintype H.edgeSet] :
    (@SimpleGraph.edgeFinset (Fin k) H inst).card = Nat.card H.edgeSet := by
  rw [Nat.card_eq_fintype_card, @SimpleGraph.edgeFinset_card (Fin k) H inst]

private lemma isolated_minimality_vacuous {r : ℕ} {F : SimpleGraph (Fin r)}
    {v₀ : Fin r} (hv₀ : F.IsIsolated v₀) {α : ℝ}
    (hnoto : ¬ (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α))
    (hminimal : ∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F →
      s + J.edgeFinset.card < r + F.edgeFinset.card →
      (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α)) :
    False := by
  rcases r with _ | m
  · exact Fin.elim0 v₀
  · let emb : Fin m → Fin (m + 1) := fun i =>
      if i.val < v₀.val then ⟨i.val, by have := i.isLt; omega⟩
      else ⟨i.val + 1, by have := i.isLt; omega⟩
    let idx : ∀ (u : Fin (m + 1)), u ≠ v₀ → Fin m := fun u hu =>
      if hlt : u.val < v₀.val then ⟨u.val, by have := v₀.isLt; omega⟩
      else ⟨u.val - 1, by
        have := u.isLt
        have hne_val : u.val ≠ v₀.val := fun h => hu (Fin.ext h)
        omega⟩
    have hemb_idx : ∀ (u : Fin (m + 1)) (hu : u ≠ v₀), emb (idx u hu) = u := by
      intro u hu
      have hne_val : u.val ≠ v₀.val := fun h => hu (Fin.ext h)
      dsimp only [emb, idx]
      by_cases hlt : u.val < v₀.val
      · rw [dif_pos hlt, if_pos hlt]
      · rw [dif_neg hlt]
        dsimp only
        rw [if_neg (by omega)]
        apply Fin.ext
        dsimp only
        omega
    have hemb_inj : Function.Injective emb := by
      intro i j hij
      have hval := congrArg Fin.val hij
      dsimp only [emb] at hval
      by_cases hi : i.val < v₀.val <;> by_cases hj : j.val < v₀.val
      · rw [if_pos hi, if_pos hj] at hval
        exact Fin.ext hval
      · rw [if_pos hi, if_neg hj] at hval
        change i.val = j.val + 1 at hval
        omega
      · rw [if_neg hi, if_pos hj] at hval
        change i.val + 1 = j.val at hval
        omega
      · rw [if_neg hi, if_neg hj] at hval
        change i.val + 1 = j.val + 1 at hval
        exact Fin.ext (by omega)
    let J : SimpleGraph (Fin m) := F.comap emb
    let cJF : Copy J F := ⟨⟨emb, fun h => h⟩, hemb_inj⟩
    have hJF : J ⊑ F := ⟨cJF⟩
    have hedge_le : Nat.card J.edgeSet ≤ Nat.card F.edgeSet := by
      rw [← card_edgeFinset_eq_natCard J, ← card_edgeFinset_eq_natCard F]
      have hsub : J.edgeFinset.map cJF.toEmbedding.sym2Map ⊆ F.edgeFinset := by
        intro e he
        rcases Finset.mem_map.mp he with ⟨a, ha, rfl⟩
        induction a using Sym2.inductionOn with
        | hf i j =>
          have hij : J.Adj i j := by simpa using ha
          exact F.mem_edgeFinset.mpr hij
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_map] at hle
    have hjo : (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) := by
      refine hminimal m J hJF ?_
      rw [card_edgeFinset_eq_natCard, card_edgeFinset_eq_natCard]
      omega
    have hv₀_no : ∀ w : Fin (m + 1), ¬ F.Adj v₀ w :=
      fun w hw => (F.mem_support_iff_not_isIsolated.mp ⟨w, hw⟩) hv₀
    have hex_eq : ∀ n : ℕ, m + 1 ≤ n → extremalNumber n F = extremalNumber n J := by
      intro n hn
      have hfree_iff : ∀ X : SimpleGraph (Fin n), F.Free X ↔ J.Free X := by
        intro X
        refine ⟨fun hFX hJX => hFX ?_, fun hJX hFX => hJX (hJF.trans hFX)⟩
        rcases hJX with ⟨cJX⟩
        let used : Finset (Fin n) := Finset.univ.map cJX.toEmbedding
        have hused_card : used.card = m := by
          rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
        have hnot_univ : ¬ (Finset.univ : Finset (Fin n)) ⊆ used := by
          intro hsub
          have hle := Finset.card_le_card hsub
          rw [Finset.card_univ, Fintype.card_fin, hused_card] at hle
          omega
        obtain ⟨z₀, hz₀_not⟩ := not_forall.mp hnot_univ
        rcases Classical.not_imp.mp hz₀_not with ⟨_, hz₀_unused⟩
        let g : Fin (m + 1) → Fin n := fun u =>
          if hu : u = v₀ then z₀ else cJX (idx u hu)
        refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
        · intro u w hadj
          have hu : u ≠ v₀ := fun h => hv₀_no w (h ▸ hadj)
          have hw : w ≠ v₀ := fun h => hv₀_no u (h ▸ hadj.symm)
          dsimp only [g]
          rw [dif_neg hu, dif_neg hw]
          apply cJX.toHom.map_adj
          change F.Adj (emb (idx u hu)) (emb (idx w hw))
          rwa [hemb_idx u hu, hemb_idx w hw]
        · intro u w heq
          change g u = g w at heq
          dsimp only [g] at heq
          by_cases hu : u = v₀ <;> by_cases hw : w = v₀
          · exact hu.trans hw.symm
          · rw [dif_pos hu, dif_neg hw] at heq
            exact (hz₀_unused (Finset.mem_map.mpr ⟨idx w hw, Finset.mem_univ _, heq.symm⟩)).elim
          · rw [dif_neg hu, dif_pos hw] at heq
            exact (hz₀_unused (Finset.mem_map.mpr ⟨idx u hu, Finset.mem_univ _, heq⟩)).elim
          · rw [dif_neg hu, dif_neg hw] at heq
            have hidx_eq := cJX.injective heq
            have hemb_eq := congrArg emb hidx_eq
            rwa [hemb_idx u hu, hemb_idx w hw] at hemb_eq
      have hfilt : (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun X => F.Free X) =
          Finset.univ.filter (fun X => J.Free X) := by
        ext X
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hfree_iff X
      unfold extremalNumber
      rw [hfilt]
    have hfo : (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) := by
      refine hjo.congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop (m + 1)] with n hn
      exact_mod_cast (hex_eq n hn).symm
    exact hnoto hfo

private lemma walk_two_coloring_parity {r : ℕ} {F : SimpleGraph (Fin r)}
    (col : F.Coloring (Fin 2)) {x y : Fin r} (p : F.Walk x y) :
    ((col x).val + p.length) % 2 = (col y).val := by
  have hmod0 : ∀ a : Fin r, ((col a).val + 0) % 2 = (col a).val := by
    intro a
    have ha : (col a).val < 2 := (col a).isLt
    omega
  have hstep : ∀ {a b : Fin r}, F.Adj a b → (col a).val + (col b).val = 1 := by
    intro a b hadj
    have hne : (col a).val ≠ (col b).val := fun h => col.valid hadj (Fin.ext h)
    have ha : (col a).val < 2 := (col a).isLt
    have hb : (col b).val < 2 := (col b).isLt
    omega
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.length_nil]
    exact hmod0 _
  | cons hadj p' ih =>
    have hs := hstep hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma isAcyclic_of_le_five_c4_free {r : ℕ} (hr : r ≤ 5) {F : SimpleGraph (Fin r)}
    (hbip : F.IsBipartite) (hnoC4 : ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ F) :
    F.IsAcyclic := by
  intro v w hw
  obtain ⟨col⟩ := hbip
  have hge3 : 3 ≤ w.length := hw.three_le_length
  have hnodup_card : w.support.tail.toFinset.card = w.support.tail.length :=
    List.toFinset_card_of_nodup hw.support_nodup
  have hle_univ : w.support.tail.toFinset.card ≤ r := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ w.support.tail.toFinset
  have htail_len : w.support.tail.length = w.length := by
    rw [List.length_tail, w.length_support]
    omega
  have hpar := walk_two_coloring_parity col w
  have hv2 : (col v).val < 2 := (col v).isLt
  have hlen4 : w.length = 4 := by omega
  have hnodup := hw.support_nodup
  rcases w with _ | @⟨_, x₁, _, h01, w₁⟩
  · simp at hlen4
  · rcases w₁ with _ | @⟨_, x₂, _, h12, w₂⟩
    · simp at hlen4
    · rcases w₂ with _ | @⟨_, x₃, _, h23, w₃⟩
      · simp at hlen4
      · rcases w₃ with _ | @⟨_, x₄, _, h34, w₄⟩
        · simp at hlen4
        · rcases w₄ with _ | ⟨_, _⟩
          · dsimp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.tail_cons] at hnodup
            rcases List.nodup_cons.mp hnodup with ⟨hx₁_not, hnodup2⟩
            rcases List.nodup_cons.mp hnodup2 with ⟨hx₂_not, hnodup3⟩
            rcases List.nodup_cons.mp hnodup3 with ⟨hx₃_not, _⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁_not hx₂_not hx₃_not
            have h12_ne : x₁ ≠ x₂ := fun h => hx₁_not (Or.inl h)
            have h13_ne : x₁ ≠ x₃ := fun h => hx₁_not (Or.inr (Or.inl h))
            have h1v_ne : x₁ ≠ v := fun h => hx₁_not (Or.inr (Or.inr h))
            have h23_ne : x₂ ≠ x₃ := fun h => hx₂_not (Or.inl h)
            have h2v_ne : x₂ ≠ v := fun h => hx₂_not (Or.inr h)
            have h3v_ne : x₃ ≠ v := hx₃_not
            let φ : Fin 2 ⊕ Fin 2 → Fin r :=
              Sum.elim (fun i => if i = 0 then v else x₂) (fun j => if j = 0 then x₁ else x₃)
            have hφ_inj : Function.Injective φ := by
              rintro (i | i) (j | j) heq
              · dsimp only [φ, Sum.elim_inl] at heq
                by_cases hi : i = 0 <;> by_cases hj : j = 0
                · exact congrArg Sum.inl (hi.trans hj.symm)
                · rw [if_pos hi, if_neg hj] at heq
                  exact (h2v_ne heq.symm).elim
                · rw [if_neg hi, if_pos hj] at heq
                  exact (h2v_ne heq).elim
                · exact congrArg Sum.inl
                    ((Fin.eq_one_of_ne_zero i hi).trans (Fin.eq_one_of_ne_zero j hj).symm)
              · dsimp only [φ, Sum.elim_inl, Sum.elim_inr] at heq
                by_cases hi : i = 0 <;> by_cases hj : j = 0
                · rw [if_pos hi, if_pos hj] at heq
                  exact (h1v_ne heq.symm).elim
                · rw [if_pos hi, if_neg hj] at heq
                  exact (h3v_ne heq.symm).elim
                · rw [if_neg hi, if_pos hj] at heq
                  exact (h12_ne heq.symm).elim
                · rw [if_neg hi, if_neg hj] at heq
                  exact (h23_ne heq).elim
              · dsimp only [φ, Sum.elim_inl, Sum.elim_inr] at heq
                by_cases hi : i = 0 <;> by_cases hj : j = 0
                · rw [if_pos hi, if_pos hj] at heq
                  exact (h1v_ne heq).elim
                · rw [if_pos hi, if_neg hj] at heq
                  exact (h12_ne heq).elim
                · rw [if_neg hi, if_pos hj] at heq
                  exact (h3v_ne heq).elim
                · rw [if_neg hi, if_neg hj] at heq
                  exact (h23_ne heq.symm).elim
              · dsimp only [φ, Sum.elim_inr] at heq
                by_cases hi : i = 0 <;> by_cases hj : j = 0
                · exact congrArg Sum.inr (hi.trans hj.symm)
                · rw [if_pos hi, if_neg hj] at heq
                  exact (h13_ne heq).elim
                · rw [if_neg hi, if_pos hj] at heq
                  exact (h13_ne heq.symm).elim
                · exact congrArg Sum.inr
                    ((Fin.eq_one_of_ne_zero i hi).trans (Fin.eq_one_of_ne_zero j hj).symm)
            refine hnoC4 ⟨⟨⟨φ, ?_⟩, hφ_inj⟩⟩
            intro p q hadj
            rcases p with i | i <;> rcases q with j | j
            · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
            · dsimp only [φ, Sum.elim_inl, Sum.elim_inr]
              by_cases hi : i = 0 <;> by_cases hj : j = 0
              · rw [if_pos hi, if_pos hj]; exact h01
              · rw [if_pos hi, if_neg hj]; exact h34.symm
              · rw [if_neg hi, if_pos hj]; exact h12.symm
              · rw [if_neg hi, if_neg hj]; exact h23
            · dsimp only [φ, Sum.elim_inl, Sum.elim_inr]
              by_cases hi : i = 0 <;> by_cases hj : j = 0
              · rw [if_pos hi, if_pos hj]; exact h01.symm
              · rw [if_pos hi, if_neg hj]; exact h12
              · rw [if_neg hi, if_pos hj]; exact h34
              · rw [if_neg hi, if_neg hj]; exact h23.symm
            · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
          · simp [SimpleGraph.Walk.length_cons] at hlen4

/-- Erdős–Simonovits rationality conjecture for `2`-regular connected even cycles `C_{2k}` (`6 ≤ r`, `1 < α < 3 / 2`). -/
def H1 : Prop :=
  ∀ (r : ℕ) (F : SimpleGraph (Fin r)), 6 ≤ r → F.IsBipartite →
    ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ F →
    ¬ F.IsAcyclic → (∀ v, ¬ F.IsIsolated v) →
    F.Connected →
    (∀ v : Fin r, ¬ ∃ a b c : Fin r, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ F.Adj v a ∧ F.Adj v b ∧ F.Adj v c) →
    ∀ α : ℝ, 1 < α → α < 3 / 2 →
      (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      ¬ (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F →
        s + J.edgeFinset.card < r + F.edgeFinset.card →
        (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α)) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F → 2 ≤ J.edgeFinset.card →
        (2 : ℝ) - ((s - 2 : ℕ) : ℝ) / ((J.edgeFinset.card - 1 : ℕ) : ℝ) < α) →
      (∀ (R : Finset (Fin r)) (t : ℕ), 0 < t →
        (∀ ⦃u v⦄, F.Adj u v → (u ∈ R ↔ v ∉ R)) →
        ∀ E : Finset {v : Fin r // v ∉ R}, E.card ≤ t →
          (∀ v ∉ E, F.degree v.val ≤ t) → α < 2 - 1 / (t : ℝ)) →
      α ∈ Set.range ((↑) : ℚ → ℝ)

/-- Erdős–Simonovits rationality conjecture for higher-degree (`Δ(F) ≥ 3`) or disconnected `C_4`-free cyclic bipartite graphs (`6 ≤ r`, `1 < α < 3 / 2`). -/
def H2 : Prop :=
  ∀ (r : ℕ) (F : SimpleGraph (Fin r)), 6 ≤ r → F.IsBipartite →
    ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ F →
    ¬ F.IsAcyclic → (∀ v, ¬ F.IsIsolated v) →
    ¬ (F.Connected ∧
      ∀ v : Fin r, ¬ ∃ a b c : Fin r, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ F.Adj v a ∧ F.Adj v b ∧ F.Adj v c) →
    ∀ α : ℝ, 1 < α → α < 3 / 2 →
      (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      ¬ (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F →
        s + J.edgeFinset.card < r + F.edgeFinset.card →
        (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α)) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F → 2 ≤ J.edgeFinset.card →
        (2 : ℝ) - ((s - 2 : ℕ) : ℝ) / ((J.edgeFinset.card - 1 : ℕ) : ℝ) < α) →
      (∀ (R : Finset (Fin r)) (t : ℕ), 0 < t →
        (∀ ⦃u v⦄, F.Adj u v → (u ∈ R ↔ v ∉ R)) →
        ∀ E : Finset {v : Fin r // v ∉ R}, E.card ≤ t →
          (∀ v ∉ E, F.degree v.val ≤ t) → α < 2 - 1 / (t : ℝ)) →
      α ∈ Set.range ((↑) : ℚ → ℝ)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_ii_R3.H1 := by
  intro h1 h2 r F hbip hnoC4 α hα1 hα32 hO hnoto hmin hdel hdrc
  by_cases hacyc : F.IsAcyclic
  · exact (forest_vacuous hacyc hα1 hO hnoto).elim
  · by_cases hiso_ex : ∃ v₀ : Fin r, F.IsIsolated v₀
    · obtain ⟨v₀, hv₀⟩ := hiso_ex
      exact (isolated_minimality_vacuous hv₀ hnoto hmin).elim
    · have hiso : ∀ v : Fin r, ¬ F.IsIsolated v := fun v hv => hiso_ex ⟨v, hv⟩
      have hr6 : 6 ≤ r := by
        by_contra hlt6
        exact hacyc (isAcyclic_of_le_five_c4_free (by omega) hbip hnoC4)
      by_cases heven_cyc : F.Connected ∧
          ∀ v : Fin r, ¬ ∃ a b c : Fin r,
            a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ F.Adj v a ∧ F.Adj v b ∧ F.Adj v c
      · exact h1 r F hr6 hbip hnoC4 hacyc hiso heven_cyc.1 heven_cyc.2 α hα1 hα32 hO hnoto
          hmin hdel hdrc
      · exact h2 r F hr6 hbip hnoC4 hacyc hiso heven_cyc α hα1 hα32 hO hnoto hmin hdel hdrc

end OMA.R_Erdos713_erdos_713_parts_ii_R3_H1_R1
