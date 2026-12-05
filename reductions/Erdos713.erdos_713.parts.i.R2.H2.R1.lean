import OMAReductions.R_Erdos713_erdos_713_parts_i_R2
import Mathlib

/-!
Erdős–Simonovits Extremal Asymptotics for Disconnected Isolate-Free Bipartite Graphs
(`OMA.R_Erdos713_erdos_713_parts_i_R2.H2`):
`q ≤ 3` vacuity, `q = 4` reduction to `1`-regular matchings, Erdős–Gallai linear asymptotic theorem
`ex(n; m K₂) / n → m - 1` across all `m ≥ 2`, and disconnected forest vs cyclic split.

-- Credit: @mucoucah

Proves `OMA.R_Erdos713_erdos_713_parts_i_R2.H2` unconditionally for:
1. all vertex counts `q ≤ 3` (`disconnected_no_isolated_four_le`: any disconnected isolate-free graph with at
   least two edges has `4 ≤ q`),
2. all `1`-regular matchings (`Δ(G) ≤ 1`, i.e. `∀ v, ¬ ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b`) across arbitrary
   `q = 2 * m` (`m ≥ 2`), by proving `(m - 1) * (n - (m - 1)) ≤ ex(n; G) ≤ (m - 1) * n + 2 * m ^ 3` and
   squeezing `ex(n; G) / n → m - 1 > 0` (contradicting the non-existence of a positive linear limit), and
3. `q = 4` (`four_vert_max_deg_one`: every disconnected isolate-free graph on `Fin 4` has `Δ(G) ≤ 1`),
and splits remaining `5 ≤ q` graphs with maximum degree `≥ 2` into disconnected forests (`H1`, `G.IsAcyclic`)
and disconnected cyclic bipartite graphs (`H2`, `¬ G.IsAcyclic`).
-/

namespace OMA.R_Erdos713_erdos_713_parts_i_R2_H2_R1

open Filter SimpleGraph Finset
open scoped Topology Sym2

private lemma not_two_le_card_sym2_fin0 {s : Finset (Sym2 (Fin 0))} (h : 2 ≤ s.card) : False := by
  have hs : s = ∅ := by
    ext e
    exact ⟨fun _ => Sym2.inductionOn e (fun a _ => Fin.elim0 a),
      fun h0 => (Finset.notMem_empty e h0).elim⟩
  rw [hs, Finset.card_empty] at h
  omega

private lemma disconnected_no_isolated_four_le {q : ℕ} (hq_pos : 0 < q)
    {G : SimpleGraph (Fin q)} (hiso : ∀ v, ¬ G.IsIsolated v)
    (hnot_conn : ¬ G.Connected) : 4 ≤ q := by
  let v₀ : Fin q := ⟨0, hq_pos⟩
  have : Nonempty (Fin q) := ⟨v₀⟩
  obtain ⟨w₀, hvw₀⟩ : ∃ w, G.Adj v₀ w :=
    (G.mem_support_iff_not_isIsolated).mpr (hiso v₀)
  have hex_not_reach : ∃ u₀ : Fin q, ¬ G.Reachable v₀ u₀ := by
    by_contra h_all
    refine hnot_conn ⟨fun x y => ?_⟩
    have hx : G.Reachable v₀ x := Classical.not_not.mp (fun hnx => h_all ⟨x, hnx⟩)
    have hy : G.Reachable v₀ y := Classical.not_not.mp (fun hny => h_all ⟨y, hny⟩)
    exact hx.symm.trans hy
  obtain ⟨u₀, hnot_reach⟩ := hex_not_reach
  obtain ⟨z₀, huz₀⟩ : ∃ z, G.Adj u₀ z :=
    (G.mem_support_iff_not_isIsolated).mpr (hiso u₀)
  have hvw_ne : v₀ ≠ w₀ := G.ne_of_adj hvw₀
  have huz_ne : u₀ ≠ z₀ := G.ne_of_adj huz₀
  have hvu_ne : v₀ ≠ u₀ := fun h => hnot_reach (h ▸ SimpleGraph.Reachable.refl v₀)
  have hwu_ne : w₀ ≠ u₀ := fun h => hnot_reach (h ▸ hvw₀.reachable)
  have hvz_ne : v₀ ≠ z₀ := by
    intro h
    rw [← h] at huz₀
    exact hnot_reach huz₀.symm.reachable
  have hwz_ne : w₀ ≠ z₀ := by
    intro h
    rw [← h] at huz₀
    exact hnot_reach (hvw₀.reachable.trans huz₀.symm.reachable)
  let S : Finset (Fin q) := {v₀, w₀, u₀, z₀}
  have hv_not : v₀ ∉ ({w₀, u₀, z₀} : Finset (Fin q)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact hvw_ne h
    · exact hvu_ne h
    · exact hvz_ne h
  have hw_not : w₀ ∉ ({u₀, z₀} : Finset (Fin q)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact hwu_ne h
    · exact hwz_ne h
  have hu_not : u₀ ∉ ({z₀} : Finset (Fin q)) := by
    simp only [Finset.mem_singleton]
    exact huz_ne
  have hS_card : S.card = 4 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_insert_of_notMem hw_not,
      Finset.card_insert_of_notMem hu_not, Finset.card_singleton]
  have hle : S.card ≤ q := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ S
  omega

private lemma four_vert_max_deg_one {G : SimpleGraph (Fin 4)}
    (hiso : ∀ v, ¬ G.IsIsolated v) (hnot_conn : ¬ G.Connected) :
    ∀ v : Fin 4, ¬ ∃ a b : Fin 4, a ≠ b ∧ G.Adj v a ∧ G.Adj v b := by
  rintro v ⟨a, b, hab, hva, hvb⟩
  have hva_ne : v ≠ a := G.ne_of_adj hva
  have hvb_ne : v ≠ b := G.ne_of_adj hvb
  let T : Finset (Fin 4) := {v, a, b}
  have hv_not : v ∉ ({a, b} : Finset (Fin 4)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact hva_ne h
    · exact hvb_ne h
  have ha_not : a ∉ ({b} : Finset (Fin 4)) := by
    simp only [Finset.mem_singleton]
    exact hab
  have hT_card : T.card = 3 := by
    dsimp only [T]
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_insert_of_notMem ha_not,
      Finset.card_singleton]
  have hT_reach : ∀ x ∈ T, G.Reachable v x := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hxv | hxa | hxb
    · rw [hxv]
    · rw [hxa]
      exact hva.reachable
    · rw [hxb]
      exact hvb.reachable
  have hall_reach : ∀ u : Fin 4, G.Reachable v u := by
    intro u
    by_cases huT : u ∈ T
    · exact hT_reach u huT
    · obtain ⟨z, huz⟩ : ∃ z, G.Adj u z :=
        (G.mem_support_iff_not_isIsolated).mpr (hiso u)
      have huz_ne : u ≠ z := G.ne_of_adj huz
      have hzT : z ∈ T := by
        by_contra hz_not
        have hu_not_zT : u ∉ insert z T := by
          simp only [Finset.mem_insert]
          rintro (h | h)
          · exact huz_ne h
          · exact huT h
        have h5 : (insert u (insert z T)).card = 5 := by
          rw [Finset.card_insert_of_notMem hu_not_zT, Finset.card_insert_of_notMem hz_not, hT_card]
        have hle4 : (insert u (insert z T)).card ≤ 4 := by
          simpa only [Fintype.card_fin] using Finset.card_le_univ (insert u (insert z T))
        omega
      exact (hT_reach z hzT).trans huz.symm.reachable
  exact hnot_conn ⟨fun x y => (hall_reach x).symm.trans (hall_reach y)⟩

private lemma one_regular_matching_iff {q : ℕ} (hq4 : 4 ≤ q) {G : SimpleGraph (Fin q)}
    (hiso : ∀ v, ¬ G.IsIsolated v)
    (hdeg1 : ∀ v : Fin q, ¬ ∃ a b : Fin q, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) :
    ∃ m : ℕ, 2 ≤ m ∧ 2 * m = q ∧
      ∀ {W : Type} (X : SimpleGraph W),
        (G ⊑ X ↔ ∃ f : Fin m × Bool ↪ W, ∀ i : Fin m, X.Adj (f (i, false)) (f (i, true))) := by
  classical
  let partner : Fin q → Fin q :=
    fun v => Classical.choose ((G.mem_support_iff_not_isIsolated).mpr (hiso v))
  have hpart_adj : ∀ v : Fin q, G.Adj v (partner v) :=
    fun v => Classical.choose_spec ((G.mem_support_iff_not_isIsolated).mpr (hiso v))
  have hpart_uniq : ∀ {v w : Fin q}, G.Adj v w → w = partner v := by
    intro v w hadj
    by_contra hne
    exact hdeg1 v ⟨w, partner v, hne, hadj, hpart_adj v⟩
  have hpart_inv : ∀ v : Fin q, partner (partner v) = v :=
    fun v => (hpart_uniq (hpart_adj v).symm).symm
  have hpart_ne : ∀ v : Fin q, v ≠ partner v :=
    fun v => G.ne_of_adj (hpart_adj v)
  let L : Finset (Fin q) := Finset.univ.filter (fun v => v < partner v)
  let R : Finset (Fin q) := Finset.univ.filter (fun v => partner v < v)
  have hdisj : Disjoint L R :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => lt_asymm h1 h2)
  have hunion : L ∪ R = Finset.univ := by
    ext v
    simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => lt_or_gt_of_ne (hpart_ne v)⟩
  have hLR_card : L.card = R.card := by
    refine Finset.card_bij (fun v _ => partner v) ?_ ?_ ?_
    · intro v hv
      have hlt : v < partner v := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rwa [hpart_inv]
    · intro u _ v _ huv
      have h2 := congrArg partner huv
      rwa [hpart_inv, hpart_inv] at h2
    · intro w hw
      have hlt : partner w < w := (Finset.mem_filter.mp hw).2
      refine ⟨partner w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hpart_inv w⟩
      rwa [hpart_inv]
  have hsum_LR : L.card + R.card = q := by
    have hu := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hu
    omega
  let m : ℕ := Fintype.card L
  have hm_eq : m = L.card := Fintype.card_coe L
  have h2m : 2 * m = q := by omega
  have hm2 : 2 ≤ m := by omega
  let eL : Fin m ≃ L := (Fintype.equivFin L).symm
  let e_fun : Fin m × Bool → Fin q :=
    fun p => bif p.2 then partner (eL p.1).val else (eL p.1).val
  have he_inj : Function.Injective e_fun := by
    rintro ⟨i, b₁⟩ ⟨j, b₂⟩ heq
    cases b₁ <;> cases b₂
    · dsimp only [e_fun, cond] at heq
      exact Prod.ext (eL.injective (Subtype.ext heq)) rfl
    · dsimp only [e_fun, cond] at heq
      have hiL : (eL i).val < partner (eL i).val := (Finset.mem_filter.mp (eL i).property).2
      have hjL : (eL j).val < partner (eL j).val := (Finset.mem_filter.mp (eL j).property).2
      rw [heq, hpart_inv] at hiL
      exact (lt_asymm hiL hjL).elim
    · dsimp only [e_fun, cond] at heq
      have hiL : (eL i).val < partner (eL i).val := (Finset.mem_filter.mp (eL i).property).2
      have hjL : (eL j).val < partner (eL j).val := (Finset.mem_filter.mp (eL j).property).2
      rw [← heq, hpart_inv] at hjL
      exact (lt_asymm hiL hjL).elim
    · dsimp only [e_fun, cond] at heq
      have heq' := congrArg partner heq
      rw [hpart_inv, hpart_inv] at heq'
      exact Prod.ext (eL.injective (Subtype.ext heq')) rfl
  have hcard_prod : Fintype.card (Fin m × Bool) = Fintype.card (Fin q) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]
    omega
  let e : Fin m × Bool ≃ Fin q :=
    Equiv.ofBijective e_fun ((Fintype.bijective_iff_injective_and_card e_fun).mpr ⟨he_inj, hcard_prod⟩)
  have he_adj : ∀ i : Fin m, G.Adj (e (i, false)) (e (i, true)) :=
    fun i => hpart_adj (eL i).val
  have he_part : ∀ p : Fin m × Bool, partner (e p) = e (p.1, !p.2) := by
    rintro ⟨i, b⟩
    cases b
    · rfl
    · exact hpart_inv (eL i).val
  refine ⟨m, hm2, h2m, fun {W} X => ⟨?_, ?_⟩⟩
  · rintro ⟨c⟩
    exact ⟨e.toEmbedding.trans c.toEmbedding, fun i => c.toHom.map_adj (he_adj i)⟩
  · rintro ⟨f, hf⟩
    refine ⟨⟨⟨fun u => f (e.symm u), ?_⟩, (e.symm.toEmbedding.trans f).injective⟩⟩
    intro u v hadj
    have hv_eq : v = partner u := hpart_uniq hadj
    let p₁ : Fin m × Bool := e.symm u
    have hu_p : u = e p₁ := (e.apply_symm_apply u).symm
    have hv_p : v = e (p₁.1, !p₁.2) := by
      rw [hv_eq, hu_p, he_part p₁]
    rw [hv_p, e.symm_apply_apply]
    change X.Adj (f p₁) (f (p₁.1, !p₁.2))
    rcases p₁ with ⟨i, b⟩
    cases b
    · exact hf i
    · exact (hf i).symm

private lemma extend_matching_by_edge {V : Type} {X : SimpleGraph V} {t : ℕ}
    {u v : V} (huv : X.Adj u v)
    (f₀ : Fin t × Bool ↪ V)
    (h_adj : ∀ i : Fin t, X.Adj (f₀ (i, false)) (f₀ (i, true)))
    (h_not_u : ∀ p : Fin t × Bool, f₀ p ≠ u)
    (h_not_v : ∀ p : Fin t × Bool, f₀ p ≠ v) :
    ∃ f : Fin (t + 1) × Bool ↪ V, ∀ i : Fin (t + 1), X.Adj (f (i, false)) (f (i, true)) := by
  have hne_uv : u ≠ v := X.ne_of_adj huv
  let fn : Fin (t + 1) × Bool → V := fun p =>
    if h : p.1.val < t then f₀ (⟨p.1.val, h⟩, p.2) else bif p.2 then v else u
  have hfn_inj : Function.Injective fn := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ heq
    dsimp only [fn] at heq
    by_cases h1 : i₁.val < t <;> by_cases h2 : i₂.val < t
    · rw [dif_pos h1, dif_pos h2] at heq
      have hinj := f₀.injective heq
      rcases Prod.mk.inj hinj with ⟨hi, hb⟩
      exact Prod.ext (Fin.ext (congrArg (Fin.val : Fin t → ℕ) hi)) hb
    · rw [dif_pos h1, dif_neg h2] at heq
      cases b₂
      · exact (h_not_u _ heq).elim
      · exact (h_not_v _ heq).elim
    · rw [dif_neg h1, dif_pos h2] at heq
      cases b₁
      · exact (h_not_u _ heq.symm).elim
      · exact (h_not_v _ heq.symm).elim
    · rw [dif_neg h1, dif_neg h2] at heq
      have hi_eq : i₁ = i₂ := Fin.ext (by omega)
      cases b₁ <;> cases b₂
      · exact Prod.ext hi_eq rfl
      · exact (hne_uv heq).elim
      · exact (hne_uv heq.symm).elim
      · exact Prod.ext hi_eq rfl
  refine ⟨⟨fn, hfn_inj⟩, fun i => ?_⟩
  change X.Adj (fn (i, false)) (fn (i, true))
  dsimp only [fn]
  by_cases hi : i.val < t
  · rw [dif_pos hi, dif_pos hi]
    exact h_adj ⟨i.val, hi⟩
  · rw [dif_neg hi, dif_neg hi]
    exact huv

private lemma bounded_deg_matching_free (D : ℕ) :
    ∀ (t : ℕ), 1 ≤ t →
      ∀ (V : Type) [Fintype V] (X : SimpleGraph V) [DecidableRel X.Adj],
        (∀ x : V, X.degree x ≤ D) →
        (¬ ∃ f : Fin t × Bool ↪ V, ∀ i : Fin t, X.Adj (f (i, false)) (f (i, true))) →
        ∑ x : V, X.degree x ≤ (t - 1) * (4 * D) := by
  intro t
  induction t with
  | zero =>
    intro ht
    omega
  | succ t ih =>
    intro _ V _ X _ hdeg hno
    classical
    by_cases hall0 : ∀ x : V, X.degree x = 0
    · simp only [hall0, Finset.sum_const_zero, zero_le]
    · obtain ⟨u, hu_ne0⟩ := not_forall.mp hall0
      have hu_pos : 0 < (X.neighborFinset u).card := by
        rw [X.card_neighborFinset_eq_degree]
        omega
      obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hu_pos
      have huv : X.Adj u v := (X.mem_neighborFinset u v).mp hv_mem
      have hne_uv : u ≠ v := X.ne_of_adj huv
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · exfalso
        refine hno (extend_matching_by_edge huv
          ⟨fun p => Fin.elim0 p.1, fun p _ _ => Fin.elim0 p.1⟩
          (fun i => Fin.elim0 i) (fun p => Fin.elim0 p.1) (fun p => Fin.elim0 p.1))
      · let V'' : Type := {x : V // x ≠ u ∧ x ≠ v}
        let X'' : SimpleGraph V'' := X.induce {x : V | x ≠ u ∧ x ≠ v}
        have hdeg'' : ∀ x'' : V'', X''.degree x'' ≤ D := by
          intro x''
          have hsub : (X''.neighborFinset x'').image Subtype.val ⊆ X.neighborFinset x''.val := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨y'', hy'', rfl⟩
            exact (X.mem_neighborFinset x''.val y''.val).mpr
              ((X''.mem_neighborFinset x'' y'').mp hy'')
          have hcard_img : ((X''.neighborFinset x'').image Subtype.val).card = X''.degree x'' := by
            rw [Finset.card_image_of_injective _ Subtype.val_injective,
              X''.card_neighborFinset_eq_degree]
          have hle := Finset.card_le_card hsub
          rw [hcard_img, X.card_neighborFinset_eq_degree] at hle
          exact hle.trans (hdeg x''.val)
        have hno'' : ¬ ∃ f'' : Fin t × Bool ↪ V'',
            ∀ i : Fin t, X''.Adj (f'' (i, false)) (f'' (i, true)) := by
          rintro ⟨f'', hf''⟩
          refine hno (extend_matching_by_edge huv
            (f''.trans ⟨Subtype.val, Subtype.val_injective⟩)
            (fun i => hf'' i)
            (fun p => (f'' p).property.1)
            (fun p => (f'' p).property.2))
        have hih := ih ht_pos V'' X'' hdeg'' hno''
        let S_uv : Finset V := (Finset.univ.erase u).erase v
        have hv_in_eu : v ∈ Finset.univ.erase u :=
          Finset.mem_erase.mpr ⟨hne_uv.symm, Finset.mem_univ v⟩
        have hsplit_univ : ∑ x : V, X.degree x =
            X.degree u + X.degree v + ∑ x ∈ S_uv, X.degree x := by
          have h1 : ∑ x ∈ (Finset.univ : Finset V), X.degree x =
              X.degree u + ∑ x ∈ Finset.univ.erase u, X.degree x := by
            conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ u)]
            rw [Finset.sum_insert (Finset.notMem_erase u Finset.univ)]
          have h2 : ∑ x ∈ Finset.univ.erase u, X.degree x =
              X.degree v + ∑ x ∈ S_uv, X.degree x := by
            dsimp only [S_uv]
            conv_lhs => rw [← Finset.insert_erase hv_in_eu]
            rw [Finset.sum_insert (Finset.notMem_erase v (Finset.univ.erase u))]
          omega
        have hbij_deg : ∑ x'' : V'', X.degree x''.val = ∑ x ∈ S_uv, X.degree x := by
          refine Finset.sum_bij (fun (x'' : V'') _ => x''.val) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro x'' _
            exact Finset.mem_erase.mpr
              ⟨x''.property.2, Finset.mem_erase.mpr ⟨x''.property.1, Finset.mem_univ x''.val⟩⟩
          · intro a _ b _ h
            exact Subtype.ext h
          · intro x hx
            rcases Finset.mem_erase.mp hx with ⟨hxv, hxu_mem⟩
            rcases Finset.mem_erase.mp hxu_mem with ⟨hxu, _⟩
            exact ⟨⟨x, hxu, hxv⟩, Finset.mem_univ _, rfl⟩
        have hpt : ∀ x'' : V'', X.degree x''.val ≤
            X''.degree x'' + (if X.Adj u x''.val then 1 else 0) +
              (if X.Adj v x''.val then 1 else 0) := by
          intro x''
          let N₀ : Finset V := X.neighborFinset x''.val
          let N_uv : Finset V := N₀.filter (fun y => y = u ∨ y = v)
          let N_rem : Finset V := N₀.filter (fun y => ¬ (y = u ∨ y = v))
          have hdisj_N : Disjoint N_uv N_rem :=
            Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
          have hunion_N : N_uv ∪ N_rem = N₀ := by
            ext y
            simp only [N_uv, N_rem, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun h => h.elim And.left And.left,
              fun hy => (em (y = u ∨ y = v)).elim
                (fun h => Or.inl ⟨hy, h⟩) (fun h => Or.inr ⟨hy, h⟩)⟩
          have hN_part : N_uv.card + N_rem.card = X.degree x''.val := by
            rw [← Finset.card_union_of_disjoint hdisj_N, hunion_N,
              X.card_neighborFinset_eq_degree]
          have hrem_le : N_rem.card ≤ X''.degree x'' := by
            rw [← X''.card_neighborFinset_eq_degree]
            have hrem_img : N_rem ⊆ (X''.neighborFinset x'').image Subtype.val := by
              intro y hy
              rcases Finset.mem_filter.mp hy with ⟨hyN₀, hnot_uv⟩
              rcases not_or.mp hnot_uv with ⟨hyu, hyv⟩
              have hadj : X''.Adj x'' ⟨y, hyu, hyv⟩ := (X.mem_neighborFinset x''.val y).mp hyN₀
              exact Finset.mem_image.mpr
                ⟨⟨y, hyu, hyv⟩, (X''.mem_neighborFinset x'' ⟨y, hyu, hyv⟩).mpr hadj, rfl⟩
            have hle := Finset.card_le_card hrem_img
            rwa [Finset.card_image_of_injective _ Subtype.val_injective] at hle
          have huv_le : N_uv.card ≤
              (if X.Adj u x''.val then 1 else 0) + (if X.Adj v x''.val then 1 else 0) := by
            let Cu : Finset V := if X.Adj u x''.val then {u} else ∅
            let Cv : Finset V := if X.Adj v x''.val then {v} else ∅
            have hsub_uv : N_uv ⊆ Cu ∪ Cv := by
              intro y hy
              rcases Finset.mem_filter.mp hy with ⟨hyN₀, huv_or⟩
              have hadj_yx : X.Adj y x''.val := ((X.mem_neighborFinset x''.val y).mp hyN₀).symm
              rcases huv_or with rfl | rfl
              · refine Finset.mem_union_left Cv ?_
                dsimp only [Cu]
                rw [if_pos hadj_yx]
                exact Finset.mem_singleton_self y
              · refine Finset.mem_union_right Cu ?_
                dsimp only [Cv]
                rw [if_pos hadj_yx]
                exact Finset.mem_singleton_self y
            have hc1 : N_uv.card ≤ (Cu ∪ Cv).card := Finset.card_le_card hsub_uv
            have hc2 : (Cu ∪ Cv).card ≤ Cu.card + Cv.card := Finset.card_union_le Cu Cv
            have hCu : Cu.card = if X.Adj u x''.val then 1 else 0 := by
              dsimp only [Cu]
              split_ifs <;> simp
            have hCv : Cv.card = if X.Adj v x''.val then 1 else 0 := by
              dsimp only [Cv]
              split_ifs <;> simp
            omega
          omega
        have hind_le : ∀ w : V, ∑ x'' : V'', (if X.Adj w x''.val then 1 else 0) ≤ D := by
          intro w
          have hbij_w : ∑ x'' : V'', (if X.Adj w x''.val then 1 else 0) =
              ∑ x ∈ S_uv, (if X.Adj w x then 1 else 0) := by
            refine Finset.sum_bij (fun (x'' : V'') _ => x''.val) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro x'' _
              exact Finset.mem_erase.mpr
                ⟨x''.property.2, Finset.mem_erase.mpr ⟨x''.property.1, Finset.mem_univ x''.val⟩⟩
            · intro a _ b _ h
              exact Subtype.ext h
            · intro x hx
              rcases Finset.mem_erase.mp hx with ⟨hxv, hxu_mem⟩
              rcases Finset.mem_erase.mp hxu_mem with ⟨hxu, _⟩
              exact ⟨⟨x, hxu, hxv⟩, Finset.mem_univ _, rfl⟩
          have hle_univ : ∑ x ∈ S_uv, (if X.Adj w x then 1 else 0) ≤
              ∑ x ∈ (Finset.univ : Finset V), (if X.Adj w x then 1 else 0) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ S_uv)
          have huniv_eq : ∑ x ∈ (Finset.univ : Finset V), (if X.Adj w x then 1 else 0) =
              X.degree w := by
            rw [Finset.sum_boole, Nat.cast_id, ← X.card_neighborFinset_eq_degree]
            congr 1
            ext x
            simp [SimpleGraph.mem_neighborFinset]
          have hdw := hdeg w
          omega
        have hsum_pt : ∑ x'' : V'', X.degree x''.val ≤
            (∑ x'' : V'', X''.degree x'') +
              (∑ x'' : V'', (if X.Adj u x''.val then 1 else 0)) +
              (∑ x'' : V'', (if X.Adj v x''.val then 1 else 0)) := by
          have hs := Finset.sum_le_sum (fun x'' (_ : x'' ∈ Finset.univ) => hpt x'')
          simpa only [Finset.sum_add_distrib] using hs
        have hdu := hdeg u
        have hdv := hdeg v
        have hiu := hind_le u
        have hiv := hind_le v
        have hmul_step : (t - 1) * (4 * D) + 4 * D = t * (4 * D) := by
          calc
            (t - 1) * (4 * D) + 4 * D = (t - 1 + 1) * (4 * D) := by ring
            _ = t * (4 * D) := by rw [Nat.sub_add_cancel ht_pos]
        simp only [Nat.add_sub_cancel]
        omega

private lemma matching_free_deg_sum_upper :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ (V : Type) [Fintype V] (X : SimpleGraph V) [DecidableRel X.Adj],
        (¬ ∃ f : Fin m × Bool ↪ V, ∀ i : Fin m, X.Adj (f (i, false)) (f (i, true))) →
        ∑ x : V, X.degree x ≤ 2 * (m - 1) * Fintype.card V + 4 * m ^ 3 := by
  intro m
  induction m with
  | zero =>
    intro hm
    omega
  | succ m ih =>
    intro _ V _ X _ hno
    classical
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have h0 := bounded_deg_matching_free 0 1 (by omega) V X (by
        intro x
        by_contra hpos
        have hcard_pos : 0 < (X.neighborFinset x).card := by
          rw [X.card_neighborFinset_eq_degree]
          omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard_pos
        exact hno (extend_matching_by_edge ((X.mem_neighborFinset x y).mp hy)
          ⟨fun p => Fin.elim0 p.1, fun p _ _ => Fin.elim0 p.1⟩
          (fun i => Fin.elim0 i) (fun p => Fin.elim0 p.1) (fun p => Fin.elim0 p.1))) hno
      omega
    · by_cases hhigh : ∃ r : V, 2 * m + 1 ≤ X.degree r
      · obtain ⟨r, hr_deg⟩ := hhigh
        let V' : Type := {x : V // x ≠ r}
        let X' : SimpleGraph V' := X.induce {x : V | x ≠ r}
        have hno' : ¬ ∃ f' : Fin m × Bool ↪ V',
            ∀ i : Fin m, X'.Adj (f' (i, false)) (f' (i, true)) := by
          rintro ⟨f', hf'⟩
          let U : Finset V := Finset.univ.image (fun p : Fin m × Bool => (f' p).val)
          have hU_card : U.card ≤ 2 * m := by
            dsimp only [U]
            have hle := Finset.card_image_le (s := (Finset.univ : Finset (Fin m × Bool)))
              (f := fun p => (f' p).val)
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hle
            omega
          have hnot_sub : ¬ X.neighborFinset r ⊆ U := by
            intro hsub
            have hle := Finset.card_le_card hsub
            rw [X.card_neighborFinset_eq_degree] at hle
            omega
          obtain ⟨s, hs_not⟩ := not_forall.mp hnot_sub
          rcases Classical.not_imp.mp hs_not with ⟨hs_nr, hs_not_U⟩
          have hrs : X.Adj r s := (X.mem_neighborFinset r s).mp hs_nr
          refine hno (extend_matching_by_edge hrs
            (f'.trans ⟨Subtype.val, Subtype.val_injective⟩)
            (fun i => hf' i)
            (fun p => (f' p).property)
            (fun p hs_eq => hs_not_U (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hs_eq⟩)))
        have hih := ih hm_pos V' X' hno'
        have hsplit : ∑ x ∈ (Finset.univ : Finset V), X.degree x =
            X.degree r + ∑ x ∈ Finset.univ.erase r, X.degree x := by
          conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ r)]
          rw [Finset.sum_insert (Finset.notMem_erase r Finset.univ)]
        have hbij : ∑ x' : V', X.degree x'.val = ∑ x ∈ Finset.univ.erase r, X.degree x := by
          refine Finset.sum_bij (fun (x' : V') _ => x'.val) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro x' _
            exact Finset.mem_erase.mpr ⟨x'.property, Finset.mem_univ x'.val⟩
          · intro a _ b _ h
            exact Subtype.ext h
          · intro x hx
            exact ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩
        have hcard_V' : Fintype.card V' + 1 = Fintype.card V := by
          have hc : Fintype.card V' = (Finset.univ.erase r).card := by
            rw [← Finset.card_univ]
            refine Finset.card_bij (fun (x' : V') _ => x'.val) ?_ ?_ ?_
            · intro x' _
              exact Finset.mem_erase.mpr ⟨x'.property, Finset.mem_univ x'.val⟩
            · intro a _ b _ h
              exact Subtype.ext h
            · intro x hx
              exact ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩
          have her := Finset.card_erase_add_one (Finset.mem_univ r)
          rw [Finset.card_univ] at her
          omega
        have hr_le : X.degree r ≤ Fintype.card V' := by
          rw [← X.card_neighborFinset_eq_degree]
          have hsub : X.neighborFinset r ⊆ Finset.univ.erase r := by
            intro y hy
            exact Finset.mem_erase.mpr
              ⟨((X.ne_of_adj ((X.mem_neighborFinset r y).mp hy))).symm, Finset.mem_univ y⟩
          have hle := Finset.card_le_card hsub
          have her := Finset.card_erase_add_one (Finset.mem_univ r)
          rw [Finset.card_univ] at her
          omega
        have hpt : ∀ x' : V', X.degree x'.val ≤ X'.degree x' + 1 := by
          intro x'
          rw [← X.card_neighborFinset_eq_degree, ← X'.card_neighborFinset_eq_degree]
          let S : Finset V := insert r ((X'.neighborFinset x').image Subtype.val)
          have hsub : X.neighborFinset x'.val ⊆ S := by
            intro y hy
            have hadj : X.Adj x'.val y := (X.mem_neighborFinset x'.val y).mp hy
            by_cases hyr : y = r
            · rw [hyr]
              exact Finset.mem_insert_self r _
            · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨⟨y, hyr⟩, (X'.mem_neighborFinset x' ⟨y, hyr⟩).mpr hadj, rfl⟩)
          have hc1 : (X.neighborFinset x'.val).card ≤ S.card := Finset.card_le_card hsub
          have hc2 : S.card ≤ ((X'.neighborFinset x').image Subtype.val).card + 1 :=
            Finset.card_insert_le r _
          rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc2
          omega
        have hsum_pt : ∑ x' : V', X.degree x'.val ≤ (∑ x' : V', X'.degree x') + Fintype.card V' := by
          have hs := Finset.sum_le_sum (fun x' (_ : x' ∈ Finset.univ) => hpt x')
          simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
            mul_one] using hs
        have hcube : 4 * m ^ 3 ≤ 4 * (m + 1) ^ 3 := by
          have hexp : 4 * (m + 1) ^ 3 = 4 * m ^ 3 + 12 * m ^ 2 + 12 * m + 4 := by ring
          rw [hexp]
          omega
        have hlin : 2 * Fintype.card V' + 2 * (m - 1) * Fintype.card V' ≤ 2 * m * Fintype.card V := by
          have hm1 : 2 + 2 * (m - 1) = 2 * m := by omega
          calc
            2 * Fintype.card V' + 2 * (m - 1) * Fintype.card V'
                = (2 + 2 * (m - 1)) * Fintype.card V' := by ring
            _ = 2 * m * Fintype.card V' := by rw [hm1]
            _ ≤ 2 * m * Fintype.card V := Nat.mul_le_mul_left (2 * m) (by omega)
        simp only [Nat.add_sub_cancel]
        omega
      · have hdeg_le : ∀ x : V, X.degree x ≤ 2 * m := by
          intro x
          by_contra hgt
          exact hhigh ⟨x, by omega⟩
        have hb := bounded_deg_matching_free (2 * m) (m + 1) (by omega) V X hdeg_le hno
        have hpow_le : m * (4 * (2 * m)) ≤ 4 * (m + 1) ^ 3 := by
          have hlhs : m * (4 * (2 * m)) = 8 * m ^ 2 := by ring
          have hexp : 4 * (m + 1) ^ 3 = 4 * m ^ 3 + 12 * m ^ 2 + 12 * m + 4 := by ring
          rw [hlhs, hexp]
          omega
        simp only [Nat.add_sub_cancel] at hb ⊢
        omega

private lemma matching_extremal_lower {q m n : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    {G : SimpleGraph (Fin q)}
    (hiff : ∀ {W : Type} (X : SimpleGraph W),
      (G ⊑ X ↔ ∃ f : Fin m × Bool ↪ W, ∀ i : Fin m, X.Adj (f (i, false)) (f (i, true)))) :
    (m - 1) * (n - (m - 1)) ≤ extremalNumber n G := by
  classical
  let s : ℕ := m - 1
  let X_lo : SimpleGraph (Fin n) :=
    { Adj := fun x y => (x.val < s ∧ s ≤ y.val) ∨ (y.val < s ∧ s ≤ x.val)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩ }
  have hfree : G.Free X_lo := by
    intro hcont
    obtain ⟨f, hf⟩ := (hiff X_lo).mp hcont
    let pickB : Fin m → Bool := fun i => if (f (i, false)).val < s then false else true
    have hlt_s : ∀ i : Fin m, (f (i, pickB i)).val < s := by
      intro i
      dsimp only [pickB]
      by_cases h0 : (f (i, false)).val < s
      · rw [if_pos h0]
        exact h0
      · rw [if_neg h0]
        rcases hf i with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (h0 h1).elim
        · exact h1
    let g : Fin m → Fin s := fun i => ⟨(f (i, pickB i)).val, hlt_s i⟩
    have hg_inj : Function.Injective g := by
      intro i j hij
      have hval : (f (i, pickB i)).val = (f (j, pickB j)).val :=
        congrArg (Fin.val : Fin s → ℕ) hij
      have hfeq : f (i, pickB i) = f (j, pickB j) := Fin.ext hval
      exact (Prod.mk.inj (f.injective hfeq)).1
    have hcard_le := Fintype.card_le_of_injective g hg_inj
    rw [Fintype.card_fin, Fintype.card_fin] at hcard_le
    omega
  let A : Finset (Fin n) := Finset.univ.filter (fun x => x.val < s)
  let B : Finset (Fin n) := Finset.univ.filter (fun x => ¬ x.val < s)
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion : A ∪ B = Finset.univ := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => em (x.val < s)⟩
  have hA_card : A.card = s := by
    let emb : Fin s ↪ Fin n :=
      ⟨fun j => ⟨j.val, by have := j.isLt; omega⟩,
        fun j₁ j₂ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)⟩
    have hA_eq : A = (Finset.univ : Finset (Fin s)).map emb := by
      ext x
      simp only [A, emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hx => ⟨⟨x.val, hx⟩, Fin.ext rfl⟩,
        fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt⟩
    rw [hA_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hB_card : B.card = n - s := by
    have hu := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hA_card] at hu
    omega
  have hdegA : ∀ x ∈ A, n - s ≤ X_lo.degree x := by
    intro x hx
    have hxs : x.val < s := (Finset.mem_filter.mp hx).2
    rw [← X_lo.card_neighborFinset_eq_degree]
    conv_lhs => rw [← hB_card]
    refine Finset.card_le_card (fun y hy => ?_)
    have hys : ¬ y.val < s := (Finset.mem_filter.mp hy).2
    exact (X_lo.mem_neighborFinset x y).mpr (Or.inl ⟨hxs, by omega⟩)
  have hdegB : ∀ y ∈ B, s ≤ X_lo.degree y := by
    intro y hy
    have hys : ¬ y.val < s := (Finset.mem_filter.mp hy).2
    rw [← X_lo.card_neighborFinset_eq_degree]
    conv_lhs => rw [← hA_card]
    refine Finset.card_le_card (fun x hx => ?_)
    have hxs : x.val < s := (Finset.mem_filter.mp hx).2
    exact (X_lo.mem_neighborFinset y x).mpr (Or.inr ⟨hxs, by omega⟩)
  have hsumA : s * (n - s) ≤ ∑ x ∈ A, X_lo.degree x := by
    calc
      s * (n - s) = ∑ _ ∈ A, (n - s) := by rw [Finset.sum_const, smul_eq_mul, hA_card]
      _ ≤ ∑ x ∈ A, X_lo.degree x := Finset.sum_le_sum hdegA
  have hsumB : (n - s) * s ≤ ∑ y ∈ B, X_lo.degree y := by
    calc
      (n - s) * s = ∑ _ ∈ B, s := by rw [Finset.sum_const, smul_eq_mul, hB_card]
      _ ≤ ∑ y ∈ B, X_lo.degree y := Finset.sum_le_sum hdegB
  have hhandshake : ∑ x : Fin n, X_lo.degree x = 2 * X_lo.edgeFinset.card :=
    X_lo.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ x : Fin n, X_lo.degree x =
      (∑ x ∈ A, X_lo.degree x) + (∑ y ∈ B, X_lo.degree y) := by
    rw [← hunion, Finset.sum_union hdisj]
  have hedge_lo : s * (n - s) ≤ X_lo.edgeFinset.card := by
    have hcomm : (n - s) * s = s * (n - s) := Nat.mul_comm (n - s) s
    omega
  have hex := card_edgeFinset_le_extremalNumber hfree
  rw [Fintype.card_fin] at hex
  exact hedge_lo.trans hex

private lemma one_regular_linear_limit_false {q : ℕ} (hq4 : 4 ≤ q)
    {G : SimpleGraph (Fin q)} (hiso : ∀ v, ¬ G.IsIsolated v)
    (hdeg1 : ∀ v : Fin q, ¬ ∃ a b : Fin q, a ≠ b ∧ G.Adj v a ∧ G.Adj v b)
    (hnolin : ¬ ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / n) atTop (𝓝 c)) : False := by
  obtain ⟨m, hm2, _, hiff⟩ := one_regular_matching_iff hq4 hiso hdeg1
  have hex_upper : ∀ n : ℕ, extremalNumber n G ≤ (m - 1) * n + 2 * m ^ 3 := by
    intro n
    rw [← Fintype.card_fin n, extremalNumber_le_iff (V := Fin n)]
    intro X _ hfree
    have hno_match : ¬ ∃ f : Fin m × Bool ↪ Fin n,
        ∀ i : Fin m, X.Adj (f (i, false)) (f (i, true)) :=
      fun hex => hfree ((hiff X).mpr hex)
    have hdeg_sum := matching_free_deg_sum_upper m (by omega) (Fin n) X hno_match
    rw [X.sum_degrees_eq_twice_card_edges, Fintype.card_fin] at hdeg_sum
    rw [Fintype.card_fin]
    have h2mul : 2 * (m - 1) * n = 2 * ((m - 1) * n) := by ring
    omega
  let c₀ : ℝ := ((m - 1 : ℕ) : ℝ)
  have hc₀_pos : 0 < c₀ := Nat.cast_pos.mpr (by omega)
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  let lo : ℕ → ℝ := fun n => c₀ - c₀ ^ 2 * (n : ℝ)⁻¹
  let hi : ℕ → ℝ := fun n => c₀ + (2 * (m : ℝ) ^ 3) * (n : ℝ)⁻¹
  have hlo_lim : Tendsto lo atTop (𝓝 c₀) := by
    simpa only [lo, mul_zero, sub_zero] using tendsto_const_nhds.sub (hinv.const_mul (c₀ ^ 2))
  have hhi_lim : Tendsto hi atTop (𝓝 c₀) := by
    simpa only [hi, mul_zero, add_zero] using
      tendsto_const_nhds.add (hinv.const_mul (2 * (m : ℝ) ^ 3))
  have hlo_ev : lo ≤ᶠ[atTop] (fun n : ℕ => (extremalNumber n G : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop m] with n hnm
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnat_lo := matching_extremal_lower hm2 hnm hiff
    have hreal_lo : c₀ * ((n : ℝ) - c₀) ≤ (extremalNumber n G : ℝ) := by
      have hm1_le : m - 1 ≤ n := by omega
      have hcast : (((m - 1) * (n - (m - 1)) : ℕ) : ℝ) = c₀ * ((n : ℝ) - c₀) := by
        dsimp only [c₀]
        rw [Nat.cast_mul, Nat.cast_sub hm1_le]
      rw [← hcast]
      exact_mod_cast hnat_lo
    have hdiv_lo : (c₀ * ((n : ℝ) - c₀)) / (n : ℝ) ≤ (extremalNumber n G : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right hreal_lo hnpos.le
    have hlo_eq : lo n = (c₀ * ((n : ℝ) - c₀)) / (n : ℝ) := by
      dsimp only [lo]
      field_simp [hnpos.ne']
    rwa [← hlo_eq] at hdiv_lo
  have hhi_ev : (fun n : ℕ => (extremalNumber n G : ℝ) / (n : ℝ)) ≤ᶠ[atTop] hi := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hnat_hi := hex_upper n
    have hreal_hi : (extremalNumber n G : ℝ) ≤ c₀ * (n : ℝ) + 2 * (m : ℝ) ^ 3 := by
      dsimp only [c₀]
      exact_mod_cast hnat_hi
    have hdiv_hi : (extremalNumber n G : ℝ) / (n : ℝ) ≤
        (c₀ * (n : ℝ) + 2 * (m : ℝ) ^ 3) / (n : ℝ) :=
      div_le_div_of_nonneg_right hreal_hi hnpos.le
    have hhi_eq : hi n = (c₀ * (n : ℝ) + 2 * (m : ℝ) ^ 3) / (n : ℝ) := by
      dsimp only [hi]
      field_simp [hnpos.ne']
    rwa [← hhi_eq] at hdiv_hi
  have hlim : Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / (n : ℝ)) atTop (𝓝 c₀) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim hlo_ev hhi_ev
  exact hnolin ⟨c₀, hc₀_pos, hlim⟩

/-- Power-law extremal limit for disconnected isolate-free forests of order `5 ≤ q` and maximum degree `≥ 2`. -/
def H1 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)),
    5 ≤ q → G.IsBipartite → (∃ v a b : Fin q, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ v, ¬ G.IsIsolated v) → ¬ G.Connected → G.IsAcyclic →
    (¬ ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / n) atTop (𝓝 c)) →
    ∃ α c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / (n : ℝ) ^ α) atTop (𝓝 c)

/-- Power-law extremal limit for disconnected isolate-free cyclic bipartite graphs of order `5 ≤ q` and maximum degree `≥ 2`. -/
def H2 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)),
    5 ≤ q → G.IsBipartite → (∃ v a b : Fin q, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ v, ¬ G.IsIsolated v) → ¬ G.Connected → ¬ G.IsAcyclic →
    (¬ ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / n) atTop (𝓝 c)) →
    ∃ α c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / (n : ℝ) ^ α) atTop (𝓝 c)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_i_R2.H2 := by
  intro h1 h2 q G hbip hedges hiso hnot_conn hnolin
  classical
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · exact (not_two_le_card_sym2_fin0 hedges).elim
    · exact hpos
  have hq4 : 4 ≤ q := disconnected_no_isolated_four_le hq_pos hiso hnot_conn
  by_cases hdeg2 : ∃ v a b : Fin q, a ≠ b ∧ G.Adj v a ∧ G.Adj v b
  · rcases eq_or_lt_of_le hq4 with rfl | hq5
    · exfalso
      obtain ⟨v, hex⟩ := hdeg2
      exact four_vert_max_deg_one hiso hnot_conn v hex
    · by_cases hacyc : G.IsAcyclic
      · exact h1 q G hq5 hbip hdeg2 hiso hnot_conn hacyc hnolin
      · exact h2 q G hq5 hbip hdeg2 hiso hnot_conn hacyc hnolin
  · exfalso
    have hdeg1 : ∀ v : Fin q, ¬ ∃ a b : Fin q, a ≠ b ∧ G.Adj v a ∧ G.Adj v b :=
      fun v hex => hdeg2 ⟨v, hex⟩
    exact one_regular_linear_limit_false hq4 hiso hdeg1 hnolin

end OMA.R_Erdos713_erdos_713_parts_i_R2_H2_R1
