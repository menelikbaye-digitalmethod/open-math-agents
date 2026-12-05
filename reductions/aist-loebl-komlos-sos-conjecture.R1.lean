import OMAStatements.S_aist_loebl_komlos_sos_conjecture

/-!
Reduction R1 for the Loebl-Komlós-Sós conjecture (`aist-loebl-komlos-sos-conjecture`).

In `main`, we prove:
* reduction to connected graphs `G.Connected` (by averaging the `k`-degree condition over
  connected components of `G`);
* elimination of `n ≤ k` (every vertex has degree `< n ≤ k`, so no high-degree vertices exist);
* all trees on `k ≤ 3` edges (`k = 0, 1, 2, 3`, decomposing `4`-vertex trees into `K_{1,3}` and `P_4`);
* the spanning-tree case `k = n - 1` (`n = k + 1`, using 2-colorability of `T` and universality of
  vertices of degree `n - 1`).

This splits the remaining cases (`4 ≤ k`, `k + 2 ≤ n`, `G.Connected`) into three subgoals:
* `H1`: dense / Loebl regime (`4 ≤ k`, `k + 2 ≤ n ≤ 2 * k`);
* `H2`: bounded small trees (`4 ≤ k ≤ 7`, `2 * k < n`);
* `H3`: open sparse core (`8 ≤ k`, `2 * k < n`).
-/

namespace OMA.R_aist_loebl_komlos_sos_conjecture_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (n k : ℕ), 4 ≤ k → k + 2 ≤ n → n ≤ 2 * k →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → Nonempty (T.Copy G)

def H2 : Prop :=
  ∀ (n k : ℕ), 4 ≤ k → k ≤ 7 → 2 * k < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → Nonempty (T.Copy G)

def H3 : Prop :=
  ∀ (n k : ℕ), 8 ≤ k → 2 * k < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → Nonempty (T.Copy G)

lemma lks_degree_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    G.degree v < n := by
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
    intro w hw
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm,
      Finset.mem_univ w⟩
  have hle : G.degree v ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hle
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
  omega

lemma lks_k_lt_n {n k : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card) :
    k + 1 ≤ n := by
  by_contra hlt
  have hnk : n ≤ k := by omega
  have hempty : (Finset.univ.filter fun v : Fin n => k ≤ G.degree v) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro v _
    have := lks_degree_lt G v
    omega
  rw [hempty, Finset.card_empty] at hS
  omega

lemma lks_exists_high_deg {n k : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card) :
    ∃ v : Fin n, k ≤ G.degree v := by
  have hne : (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    rw [hem, Finset.card_empty] at hS
    omega
  obtain ⟨v, hv⟩ := hne
  exact ⟨v, (Finset.mem_filter.mp hv).2⟩

lemma lks_reduce_connected {n k : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card) :
    ∃ (m : ℕ) (hm : 1 ≤ m) (G' : SimpleGraph (Fin m)) (_ : DecidableRel G'.Adj),
      G'.Connected ∧
      m ≤ 2 * (Finset.univ.filter fun v : Fin m => k ≤ G'.degree v).card ∧
      Nonempty (G'.Copy G) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  have hS_le : n ≤ 2 * S.card := by convert hS
  have hsum_univ :
      ∑ c : G.ConnectedComponent,
        (Finset.univ.filter fun v : Fin n => G.connectedComponentMk v = c).card = n := by
    have h1 := Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ G.connectedComponentMk
    simpa [Finset.card_univ, Fintype.card_fin] using h1
  have hsum_S :
      ∑ c : G.ConnectedComponent,
        (S.filter fun v : Fin n => G.connectedComponentMk v = c).card = S.card := by
    have h1 := Finset.sum_card_fiberwise_eq_card_filter S Finset.univ G.connectedComponentMk
    simpa using h1
  have hex_c : ∃ c : G.ConnectedComponent,
      (Finset.univ.filter fun v : Fin n => G.connectedComponentMk v = c).card ≤
        2 * (S.filter fun v : Fin n => G.connectedComponentMk v = c).card := by
    by_contra hno
    push Not at hno
    have hlt_sum :
        ∑ c : G.ConnectedComponent,
          2 * (S.filter fun v : Fin n => G.connectedComponentMk v = c).card <
        ∑ c : G.ConnectedComponent,
          (Finset.univ.filter fun v : Fin n => G.connectedComponentMk v = c).card := by
      have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk ⟨0, hn⟩⟩
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => hno c
    rw [← Finset.mul_sum, hsum_S, hsum_univ] at hlt_sum
    omega
  rcases hex_c with ⟨c₀, hc₀⟩
  let m : ℕ := Fintype.card c₀.supp
  let e : c₀.supp ≃ Fin m := Fintype.equivFin c₀.supp
  let G' : SimpleGraph (Fin m) := c₀.toSimpleGraph.comap e.symm
  have hm1 : 1 ≤ m := by
    obtain ⟨v₀, hv₀⟩ := c₀.nonempty_supp
    exact Fintype.card_pos_iff.mpr ⟨⟨v₀, hv₀⟩⟩
  let heIso : c₀.toSimpleGraph ≃g G' :=
    ⟨e, fun {u v} => by simp [G', Equiv.symm_apply_apply]⟩
  have hm_ne : Nonempty (Fin m) := ⟨⟨0, hm1⟩⟩
  have hconn' : G'.Connected := by
    refine Connected.mk fun x y => ?_
    have hreach := c₀.connected_toSimpleGraph (e.symm x) (e.symm y)
    let hhom : c₀.toSimpleGraph →g G' :=
      ⟨e, fun {u v} h => by simpa [G', Equiv.symm_apply_apply] using h⟩
    have hmapped := hreach.map hhom
    dsimp only [hhom] at hmapped
    change G'.Reachable (e (e.symm x)) (e (e.symm y)) at hmapped
    rwa [e.apply_symm_apply, e.apply_symm_apply] at hmapped
  have hdeg_supp : ∀ v : c₀.supp, c₀.toSimpleGraph.degree v = G.degree v.1 := by
    intro v
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset] at hw ⊢
      exact hw
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro w hw
      rw [mem_neighborFinset] at hw
      have hwc : w ∈ c₀.supp := by
        rw [ConnectedComponent.mem_supp_iff]
        have hvc : G.connectedComponentMk v.1 = c₀ := (ConnectedComponent.mem_supp_iff _ _).mp v.2
        rw [← hvc]
        exact (ConnectedComponent.sound hw.reachable).symm
      refine ⟨⟨w, hwc⟩, ?_, rfl⟩
      rw [mem_neighborFinset]
      exact hw
  have hdeg' : ∀ u : Fin m, G'.degree u = G.degree (e.symm u).1 := by
    intro u
    have h1 : G'.degree u = c₀.toSimpleGraph.degree (e.symm u) := by
      refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
      · intro w hw
        rw [mem_neighborFinset] at hw ⊢
        exact hw
      · intro a _ b _ hab
        exact e.symm.injective hab
      · intro w hw
        rw [mem_neighborFinset] at hw
        refine ⟨e w, ?_, e.symm_apply_apply w⟩
        rw [mem_neighborFinset]
        simpa [G', Equiv.symm_apply_apply] using hw
    rw [h1, hdeg_supp]
  have hm_card :
      m = (Finset.univ.filter fun v : Fin n => G.connectedComponentMk v = c₀).card := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr ?_
    refine ⟨fun v => ⟨v.1, (ConnectedComponent.mem_supp_iff _ _).mp v.2⟩,
      fun v => ⟨v.1, (ConnectedComponent.mem_supp_iff _ _).mpr v.2⟩,
      fun v => rfl, fun v => rfl⟩
  have hS'_card :
      (Finset.univ.filter fun u : Fin m => k ≤ G'.degree u).card =
        (S.filter fun v : Fin n => G.connectedComponentMk v = c₀).card := by
    refine Finset.card_bij (fun u _ => (e.symm u).1) ?_ ?_ ?_
    · intro u hu
      have hku : k ≤ G.degree (e.symm u).1 := by
        rw [← hdeg']
        exact (Finset.mem_filter.mp hu).2
      have hcu : G.connectedComponentMk (e.symm u).1 = c₀ :=
        (ConnectedComponent.mem_supp_iff _ _).mp (e.symm u).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hku⟩, hcu⟩
    · intro a _ b _ hab
      exact e.symm.injective (Subtype.ext hab)
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvS, hvc⟩
      have hv_deg : k ≤ G.degree v := (Finset.mem_filter.mp hvS).2
      have hv_supp : v ∈ c₀.supp := (ConnectedComponent.mem_supp_iff _ _).mpr hvc
      refine ⟨e ⟨v, hv_supp⟩, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hdeg', e.symm_apply_apply]
      exact hv_deg
  have hS' : m ≤ 2 * (Finset.univ.filter fun u : Fin m => k ≤ G'.degree u).card := by
    calc
      m = (Finset.univ.filter fun v : Fin n => G.connectedComponentMk v = c₀).card := hm_card
      _ ≤ 2 * (S.filter fun v : Fin n => G.connectedComponentMk v = c₀).card := hc₀
      _ = 2 * (Finset.univ.filter fun u : Fin m => k ≤ G'.degree u).card := by rw [hS'_card]
  have hcopy : Copy G' G :=
    (c₀.toSimpleGraph_hom.toCopy Subtype.val_injective).comp heIso.symm.toCopy
  exact ⟨m, hm1, G', inferInstance, hconn', hS', ⟨hcopy⟩⟩

lemma lks_zero {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (T : SimpleGraph (Fin 1)) : Nonempty (T.Copy G) := by
  refine ⟨⟨⟨fun _ => ⟨0, hn⟩, ?_⟩, ?_⟩⟩
  · intro a b hab
    exfalso
    exact T.ne_of_adj hab (Subsingleton.elim a b)
  · intro a b _
    exact Subsingleton.elim a b

lemma lks_one {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => 1 ≤ G.degree v).card)
    (T : SimpleGraph (Fin 2)) : Nonempty (T.Copy G) := by
  obtain ⟨v, hv⟩ := lks_exists_high_deg hn G hS
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hv
  have hne : (G.neighborFinset v).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, hu⟩ := hne
  have huv : G.Adj v u := (G.mem_neighborFinset v u).mp hu
  have hne_uv : v ≠ u := G.ne_of_adj huv
  let f : Fin 2 → Fin n := fun i => if i = 0 then v else u
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro a b hab
    have hne_ab : a ≠ b := T.ne_of_adj hab
    fin_cases a <;> fin_cases b <;> simp_all [f, huv.symm]
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f, hne_uv.symm]

lemma lks_two {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => 2 ≤ G.degree v).card)
    (T : SimpleGraph (Fin 3)) (hT : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  have hedge : T.edgeFinset.card + 1 = 3 := by
    simpa [Fintype.card_fin] using hT.card_edgeFinset
  have hsum_deg : ∑ x : Fin 3, T.degree x = 4 := by
    rw [T.sum_degrees_eq_twice_card_edges]
    omega
  have hdeg_pos : ∀ x : Fin 3, 1 ≤ T.degree x := by
    intro x
    have hne : ∃ y : Fin 3, y ≠ x := by
      fin_cases x
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    obtain ⟨y, hy⟩ := hne
    obtain ⟨p⟩ := hT.connected x y
    have hnil : ¬ p.Nil := Walk.not_nil_of_ne hy.symm
    have hadj := p.adj_snd hnil
    exact Finset.card_pos.mpr ⟨p.snd, (T.mem_neighborFinset x _).mpr hadj⟩
  have hcenter : ∃ r : Fin 3, T.degree r = 2 := by
    by_contra hno
    have hle1 : ∀ x : Fin 3, T.degree x ≤ 1 := by
      intro x
      have hlt : T.degree x ≤ 2 := by
        have hsub : T.neighborFinset x ⊆ Finset.univ.erase x := fun y hy =>
          Finset.mem_erase.mpr ⟨(T.ne_of_adj ((T.mem_neighborFinset x y).mp hy)).symm,
            Finset.mem_univ y⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at hcard
        exact hcard
      have : T.degree x ≠ 2 := fun h2 => hno ⟨x, h2⟩
      omega
    have hsum_le : ∑ x : Fin 3, T.degree x ≤ 3 := by
      calc
        ∑ x : Fin 3, T.degree x ≤ ∑ _x : Fin 3, 1 := Finset.sum_le_sum fun x _ => hle1 x
        _ = 3 := by simp
    omega
  obtain ⟨r, hr⟩ := hcenter
  have hother_deg : ∀ x : Fin 3, x ≠ r → T.degree x = 1 := by
    intro x hxr
    have hsum3 : T.degree 0 + T.degree 1 + T.degree 2 = 4 := by
      simpa [Fin.sum_univ_three, add_assoc] using hsum_deg
    have h0 := hdeg_pos 0
    have h1 := hdeg_pos 1
    have h2 := hdeg_pos 2
    fin_cases r <;> fin_cases x <;> simp at hxr hr ⊢ <;> omega
  have hno_edge : ∀ a b : Fin 3, a ≠ r → b ≠ r → ¬ T.Adj a b := by
    intro a b har hbr hab
    have hr_adj_a : T.Adj r a := by
      have hsub : T.neighborFinset r = Finset.univ.erase r := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro y hy
          exact Finset.mem_erase.mpr ⟨(T.ne_of_adj ((T.mem_neighborFinset r y).mp hy)).symm,
            Finset.mem_univ y⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin,
            SimpleGraph.card_neighborFinset_eq_degree]
          omega
      have ha_mem : a ∈ T.neighborFinset r := by
        rw [hsub]
        exact Finset.mem_erase.mpr ⟨har, Finset.mem_univ a⟩
      exact (T.mem_neighborFinset r a).mp ha_mem
    have hda : T.degree a = 1 := hother_deg a har
    have hne_rb' : r ≠ b := hbr.symm
    have hcard_a : 2 ≤ T.degree a := by
      have hsub : ({r, b} : Finset (Fin 3)) ⊆ T.neighborFinset a := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (T.mem_neighborFinset a z).mpr hr_adj_a.symm
        · exact (T.mem_neighborFinset a z).mpr hab
      have h2 : ({r, b} : Finset (Fin 3)).card = 2 := Finset.card_pair hne_rb'
      rw [← h2]
      exact Finset.card_le_card hsub
    omega
  obtain ⟨v, hv⟩ := lks_exists_high_deg hn G hS
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hv
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
  obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hu₁]
    omega : 0 < ((G.neighborFinset v).erase u₁).card)
  have hu₂_mem : u₂ ∈ G.neighborFinset v := (Finset.mem_erase.mp hu₂).2
  have hu₁₂ : u₁ ≠ u₂ := (Finset.mem_erase.mp hu₂).1.symm
  have hadj1 : G.Adj v u₁ := (G.mem_neighborFinset v u₁).mp hu₁
  have hadj2 : G.Adj v u₂ := (G.mem_neighborFinset v u₂).mp hu₂_mem
  have hv1 : v ≠ u₁ := G.ne_of_adj hadj1
  have hv2 : v ≠ u₂ := G.ne_of_adj hadj2
  let e_rem : {x : Fin 3 // x ≠ r} ≃ Fin 2 :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype]
      have hflt : (Finset.univ.filter fun x : Fin 3 => x ≠ r) = Finset.univ.erase r := by
        ext x
        simp [Finset.mem_erase, ne_comm]
      rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin])
  let f : Fin 3 → Fin n := fun x =>
    if hx : x = r then v else if e_rem ⟨x, hx⟩ = 0 then u₁ else u₂
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha : a = r
    · by_cases hb : b = r
      · exact ha.trans hb.symm
      · exfalso
        simp only [f, dif_pos ha, dif_neg hb] at hab
        split_ifs at hab
        · exact hv1 hab
        · exact hv2 hab
    · by_cases hb : b = r
      · exfalso
        simp only [f, dif_neg ha, dif_pos hb] at hab
        split_ifs at hab
        · exact hv1.symm hab
        · exact hv2.symm hab
      · simp only [f, dif_neg ha, dif_neg hb] at hab
        split_ifs at hab with h1 h2 h2
        · exact congrArg Subtype.val (e_rem.injective (h1.trans h2.symm))
        · exact False.elim (hu₁₂ hab)
        · exact False.elim (hu₁₂.symm hab)
        · have he1 : e_rem ⟨a, ha⟩ = 1 := by
            refine Fin.ext ?_
            have hlt := (e_rem ⟨a, ha⟩).isLt
            have hne0 : (e_rem ⟨a, ha⟩).val ≠ 0 := fun hv => h1 (Fin.ext hv)
            omega
          have he2 : e_rem ⟨b, hb⟩ = 1 := by
            refine Fin.ext ?_
            have hlt := (e_rem ⟨b, hb⟩).isLt
            have hne0 : (e_rem ⟨b, hb⟩).val ≠ 0 := fun hv => h2 (Fin.ext hv)
            omega
          exact congrArg Subtype.val (e_rem.injective (he1.trans he2.symm))
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro a b hab
  by_cases ha : a = r
  · have hb : b ≠ r := fun h => T.ne_of_adj hab (ha.trans h.symm)
    simp only [f, dif_pos ha, dif_neg hb]
    split_ifs
    · exact hadj1
    · exact hadj2
  · by_cases hb : b = r
    · simp only [f, dif_neg ha, dif_pos hb]
      split_ifs
      · exact hadj1.symm
      · exact hadj2.symm
    · exfalso
      exact hno_edge a b ha hb hab

lemma lks_star {n k : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) [DecidableRel T.Adj] (hT : T.IsTree)
    (r : Fin (k + 1)) (hr : T.degree r = k) : Nonempty (T.Copy G) := by
  have hedge : T.edgeFinset.card + 1 = k + 1 := by
    simpa [Fintype.card_fin] using hT.card_edgeFinset
  have hsum_deg : ∑ x : Fin (k + 1), T.degree x = 2 * k := by
    rw [T.sum_degrees_eq_twice_card_edges]
    omega
  have hdeg_pos : ∀ x : Fin (k + 1), 1 ≤ k → 1 ≤ T.degree x := by
    intro x hk1
    have hne : ∃ y : Fin (k + 1), y ≠ x := by
      rcases eq_or_ne x 0 with rfl | hx0
      · exact ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
      · exact ⟨0, hx0.symm⟩
    obtain ⟨y, hy⟩ := hne
    obtain ⟨p⟩ := hT.connected x y
    have hnil : ¬ p.Nil := Walk.not_nil_of_ne hy.symm
    exact Finset.card_pos.mpr ⟨p.snd, (T.mem_neighborFinset x _).mpr (p.adj_snd hnil)⟩
  have hno_edge : ∀ a b : Fin (k + 1), a ≠ r → b ≠ r → ¬ T.Adj a b := by
    intro a b har hbr hab
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have h0 : k = 0 := by omega
      have ha0 : a.val = 0 := by have := a.isLt; omega
      have hr0 : r.val = 0 := by have := r.isLt; omega
      exact har (Fin.ext (ha0.trans hr0.symm))
    have hr_adj_a : T.Adj r a := by
      have hsub : T.neighborFinset r = Finset.univ.erase r := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro y hy
          exact Finset.mem_erase.mpr ⟨(T.ne_of_adj ((T.mem_neighborFinset r y).mp hy)).symm,
            Finset.mem_univ y⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin,
            SimpleGraph.card_neighborFinset_eq_degree]
          omega
      have ha_mem : a ∈ T.neighborFinset r := by
        rw [hsub]
        exact Finset.mem_erase.mpr ⟨har, Finset.mem_univ a⟩
      exact (T.mem_neighborFinset r a).mp ha_mem
    have hda_ge2 : 2 ≤ T.degree a := by
      have hsub : ({r, b} : Finset (Fin (k + 1))) ⊆ T.neighborFinset a := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (T.mem_neighborFinset a z).mpr hr_adj_a.symm
        · exact (T.mem_neighborFinset a z).mpr hab
      have h2 : ({r, b} : Finset (Fin (k + 1))).card = 2 := Finset.card_pair hbr.symm
      rw [← h2]
      exact Finset.card_le_card hsub
    have hsplit :
        ∑ x : Fin (k + 1), T.degree x =
          T.degree r + ∑ x ∈ Finset.univ.erase r, T.degree x :=
      (Finset.add_sum_erase Finset.univ (fun x => T.degree x) (Finset.mem_univ r)).symm
    have hsum_rest :
        2 + ∑ x ∈ (Finset.univ.erase r).erase a, 1 ≤
          ∑ x ∈ Finset.univ.erase r, T.degree x := by
      have ha_erase : a ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨har, Finset.mem_univ a⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase r) (fun x => T.degree x) ha_erase]
      refine add_le_add hda_ge2 (Finset.sum_le_sum fun x _ => ?_)
      exact hdeg_pos x hk1
    have hcard_rest : ((Finset.univ.erase r).erase a).card = k - 1 := by
      have ha_erase : a ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨har, Finset.mem_univ a⟩
      rw [Finset.card_erase_of_mem ha_erase, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, Fintype.card_fin]
      omega
    rw [Finset.sum_const, smul_eq_mul, hcard_rest] at hsum_rest
    omega
  obtain ⟨v, hv⟩ := lks_exists_high_deg hn G hS
  have hcard_T : Fintype.card {x : Fin (k + 1) // x ≠ r} = k := by
    rw [Fintype.card_subtype]
    have hflt : (Finset.univ.filter fun x : Fin (k + 1) => x ≠ r) = Finset.univ.erase r := by
      ext x
      simp [Finset.mem_erase, ne_comm]
    rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    omega
  let eT : {x : Fin (k + 1) // x ≠ r} ≃ Fin k := Fintype.equivOfCardEq (by simp [hcard_T])
  let eN : Fin (Fintype.card ↥(G.neighborFinset v)) ≃ ↥(G.neighborFinset v) :=
    (Fintype.equivFin ↥(G.neighborFinset v)).symm
  have hv' : k ≤ Fintype.card ↥(G.neighborFinset v) := by
    rw [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree]
    exact hv
  let f : Fin (k + 1) → Fin n := fun x =>
    if hx : x = r then v else (eN (Fin.castLE hv' (eT ⟨x, hx⟩))).1
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha : a = r
    · by_cases hb : b = r
      · exact ha.trans hb.symm
      · exfalso
        simp only [f, dif_pos ha, dif_neg hb] at hab
        have hadj : G.Adj v (eN (Fin.castLE hv' (eT ⟨b, hb⟩))).1 :=
          (G.mem_neighborFinset v _).mp (eN (Fin.castLE hv' (eT ⟨b, hb⟩))).2
        exact (G.ne_of_adj hadj) hab
    · by_cases hb : b = r
      · exfalso
        simp only [f, dif_neg ha, dif_pos hb] at hab
        have hadj : G.Adj v (eN (Fin.castLE hv' (eT ⟨a, ha⟩))).1 :=
          (G.mem_neighborFinset v _).mp (eN (Fin.castLE hv' (eT ⟨a, ha⟩))).2
        exact (G.ne_of_adj hadj).symm hab
      · simp only [f, dif_neg ha, dif_neg hb] at hab
        have h1 : eN (Fin.castLE hv' (eT ⟨a, ha⟩)) = eN (Fin.castLE hv' (eT ⟨b, hb⟩)) :=
          Subtype.ext hab
        have h2 : Fin.castLE hv' (eT ⟨a, ha⟩) = Fin.castLE hv' (eT ⟨b, hb⟩) := eN.injective h1
        have h3 : eT ⟨a, ha⟩ = eT ⟨b, hb⟩ := Fin.ext (by simpa using congrArg Fin.val h2)
        exact congrArg Subtype.val (eT.injective h3)
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro a b hab
  by_cases ha : a = r
  · have hb : b ≠ r := fun h => T.ne_of_adj hab (ha.trans h.symm)
    simp only [f, dif_pos ha, dif_neg hb]
    exact (G.mem_neighborFinset v _).mp (eN (Fin.castLE hv' (eT ⟨b, hb⟩))).2
  · by_cases hb : b = r
    · simp only [f, dif_neg ha, dif_pos hb]
      exact ((G.mem_neighborFinset v _).mp (eN (Fin.castLE hv' (eT ⟨a, ha⟩))).2).symm
    · exfalso
      exact hno_edge a b ha hb hab

lemma lks_three {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => 3 ≤ G.degree v).card)
    (T : SimpleGraph (Fin 4)) (hT : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  by_cases hstar : ∃ r : Fin 4, T.degree r = 3
  · rcases hstar with ⟨r, hr⟩
    exact lks_star hn G hS T hT r hr
  · have hedge : T.edgeFinset.card + 1 = 4 := by
      simpa [Fintype.card_fin] using hT.card_edgeFinset
    have hsum_deg : ∑ x : Fin 4, T.degree x = 6 := by
      rw [T.sum_degrees_eq_twice_card_edges]
      omega
    have hdeg_le2 : ∀ x : Fin 4, T.degree x ≤ 2 := by
      intro x
      have hlt4 : T.degree x < 4 := lks_degree_lt T x
      have hne3 : T.degree x ≠ 3 := fun h => hstar ⟨x, h⟩
      omega
    have hdeg_pos : ∀ x : Fin 4, 1 ≤ T.degree x := by
      intro x
      have hne : ∃ y : Fin 4, y ≠ x := by
        fin_cases x <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩;
          exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
      obtain ⟨y, hy⟩ := hne
      obtain ⟨p⟩ := hT.connected x y
      have hnil : ¬ p.Nil := Walk.not_nil_of_ne hy.symm
      exact Finset.card_pos.mpr ⟨p.snd, (T.mem_neighborFinset x _).mpr (p.adj_snd hnil)⟩
    have hp4 : ∃ a b c d : Fin 4,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        ∀ x y : Fin 4, T.Adj x y →
          ((x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨
           (x = b ∧ y = c) ∨ (x = c ∧ y = b) ∨
           (x = c ∧ y = d) ∨ (x = d ∧ y = c)) := by
      have hex2 : ∃ b c : Fin 4, b ≠ c ∧ T.Adj b c ∧ T.degree b = 2 ∧ T.degree c = 2 := by
        have hcnt2 : (Finset.univ.filter fun x : Fin 4 => T.degree x = 2).card = 2 := by
          let S₂ : Finset (Fin 4) := Finset.univ.filter fun x : Fin 4 => T.degree x = 2
          let S₁ : Finset (Fin 4) := Finset.univ.filter fun x : Fin 4 => T.degree x = 1
          have hdisj : Disjoint S₂ S₁ := by
            rw [Finset.disjoint_left]
            intro x hx2 hx1
            have h2 := (Finset.mem_filter.mp hx2).2
            have h1 := (Finset.mem_filter.mp hx1).2
            omega
          have hunion : S₂ ∪ S₁ = Finset.univ := by
            ext x
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
              S₂, S₁]
            have := hdeg_pos x
            have := hdeg_le2 x
            omega
          have hcard_sum : S₂.card + S₁.card = 4 := by
            rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
          have hdeg_split :
              ∑ x : Fin 4, T.degree x = 2 * S₂.card + S₁.card := by
            calc
              ∑ x : Fin 4, T.degree x = ∑ x ∈ S₂ ∪ S₁, T.degree x := by rw [hunion]
              _ = ∑ x ∈ S₂, T.degree x + ∑ x ∈ S₁, T.degree x :=
                Finset.sum_union hdisj
              _ = ∑ _x ∈ S₂, 2 + ∑ _x ∈ S₁, 1 := by
                congr 1
                · exact Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
                · exact Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
              _ = 2 * S₂.card + S₁.card := by simp [mul_comm]
          change S₂.card = 2
          omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega :
          0 < (Finset.univ.filter fun x : Fin 4 => T.degree x = 2).card)
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hb]
          omega : 0 < ((Finset.univ.filter fun x : Fin 4 => T.degree x = 2).erase b).card)
        have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
        have hc' := (Finset.mem_erase.mp hc).2
        have hdb : T.degree b = 2 := (Finset.mem_filter.mp hb).2
        have hdc : T.degree c = 2 := (Finset.mem_filter.mp hc').2
        have hdb_nf : (T.neighborFinset b).card = 2 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          exact hdb
        have hdc_nf : (T.neighborFinset c).card = 2 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          exact hdc
        have hadj_bc : T.Adj b c := by
          by_contra hnad
          have hdeg_sum_bc :
              (T.neighborFinset b ∪ T.neighborFinset c).card ≤ 2 := by
            have hsub : T.neighborFinset b ∪ T.neighborFinset c ⊆ (Finset.univ \ {b, c}) := by
              intro z hz
              simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                Finset.mem_singleton, true_and, not_or]
              rcases Finset.mem_union.mp hz with hzb | hzc
              · have hbz := (T.mem_neighborFinset b z).mp hzb
                exact ⟨(T.ne_of_adj hbz).symm, fun hzc => hnad (hzc ▸ hbz)⟩
              · have hcz := (T.mem_neighborFinset c z).mp hzc
                exact ⟨fun hzb => hnad (hzb ▸ hcz.symm), (T.ne_of_adj hcz).symm⟩
            have hcard_sdiff : (Finset.univ \ ({b, c} : Finset (Fin 4))).card = 2 := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
                Finset.card_pair hbc]
            exact (Finset.card_le_card hsub).trans hcard_sdiff.le
          have hdisj_or :
              (T.neighborFinset b ∩ T.neighborFinset c).Nonempty := by
            have := Finset.card_union_add_card_inter (T.neighborFinset b) (T.neighborFinset c)
            have : 2 ≤ (T.neighborFinset b ∩ T.neighborFinset c).card := by omega
            exact Finset.card_pos.mp (by omega)
          obtain ⟨z, hz⟩ := hdisj_or
          have hzb : T.Adj b z := (T.mem_neighborFinset b z).mp (Finset.mem_inter.mp hz).1
          have hzc : T.Adj c z := (T.mem_neighborFinset c z).mp (Finset.mem_inter.mp hz).2
          have hnei_eq : T.neighborFinset b = T.neighborFinset c := by
            have hsz := hdeg_sum_bc
            have h1 : T.neighborFinset b ⊆ T.neighborFinset b ∪ T.neighborFinset c :=
              Finset.subset_union_left
            have h2 : T.neighborFinset c ⊆ T.neighborFinset b ∪ T.neighborFinset c :=
              Finset.subset_union_right
            have e1 : T.neighborFinset b = T.neighborFinset b ∪ T.neighborFinset c :=
              Finset.eq_of_subset_of_card_le h1 (by omega)
            have e2 : T.neighborFinset c = T.neighborFinset b ∪ T.neighborFinset c :=
              Finset.eq_of_subset_of_card_le h2 (by omega)
            exact e1.trans e2.symm
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hz).1]
            omega : 0 < ((T.neighborFinset b).erase z).card)
          have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
          have hwb : T.Adj b w := (T.mem_neighborFinset b w).mp (Finset.mem_erase.mp hw).2
          have hwc : T.Adj c w :=
            (T.mem_neighborFinset c w).mp (hnei_eq ▸ (Finset.mem_erase.mp hw).2)
          let q : T.Walk z b :=
            Walk.cons hzc.symm (Walk.cons hwc (Walk.cons hwb.symm Walk.nil))
          have hnzb : b ≠ z := T.ne_of_adj hzb
          have hnzc : z ≠ c := (T.ne_of_adj hzc).symm
          have hncw : c ≠ w := T.ne_of_adj hwc
          have hnwb : w ≠ b := (T.ne_of_adj hwb).symm
          have hq_path : q.IsPath := by
            rw [Walk.isPath_def]
            simp [q, hnzc, hwz.symm, hnzb.symm, hncw, hbc.symm, hnwb]
          have hnotmem : s(b, z) ∉ q.edges := by
            simp [q, hnzb, hbc, hnwb.symm, hwz.symm]
          exact hT.isAcyclic _ ((Walk.cons_isCycle_iff q hzb).mpr ⟨hq_path, hnotmem⟩)
        exact ⟨b, c, hbc, hadj_bc, hdb, hdc⟩
      rcases hex2 with ⟨b, c, hbc, hadj_bc, hdb, hdc⟩
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by
        have hc_mem : c ∈ T.neighborFinset b := (T.mem_neighborFinset b c).mpr hadj_bc
        rw [Finset.card_erase_of_mem hc_mem, SimpleGraph.card_neighborFinset_eq_degree, hdb]
        decide : 0 < ((T.neighborFinset b).erase c).card)
      obtain ⟨d, hd⟩ := Finset.card_pos.mp (by
        have hb_mem : b ∈ T.neighborFinset c := (T.mem_neighborFinset c b).mpr hadj_bc.symm
        rw [Finset.card_erase_of_mem hb_mem, SimpleGraph.card_neighborFinset_eq_degree, hdc]
        decide : 0 < ((T.neighborFinset c).erase b).card)
      have hac : a ≠ c := (Finset.mem_erase.mp ha).1
      have hdb' : d ≠ b := (Finset.mem_erase.mp hd).1
      have hab_T : T.Adj b a := (T.mem_neighborFinset b a).mp (Finset.mem_erase.mp ha).2
      have hcd_T : T.Adj c d := (T.mem_neighborFinset c d).mp (Finset.mem_erase.mp hd).2
      have hab : a ≠ b := (T.ne_of_adj hab_T).symm
      have hcd : c ≠ d := T.ne_of_adj hcd_T
      have had : a ≠ d := by
        intro heq
        subst heq
        let q : T.Walk c b := Walk.cons hcd_T (Walk.cons hab_T.symm Walk.nil)
        have hq_path : q.IsPath := by
          rw [Walk.isPath_def]
          simp [q, hcd, hbc.symm, hab]
        have hnotmem : s(b, c) ∉ q.edges := by
          simp [q, hbc, hab.symm, hcd]
        exact hT.isAcyclic _ ((Walk.cons_isCycle_iff q hadj_bc).mpr ⟨hq_path, hnotmem⟩)
      have huni : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hdb'.symm]),
          Finset.card_pair hcd, Fintype.card_fin]
      have hdeg_sum4 : T.degree a + T.degree b + T.degree c + T.degree d = 6 := by
        have hsum_set :
            ∑ x ∈ ({a, b, c, d} : Finset (Fin 4)), T.degree x =
              T.degree a + T.degree b + T.degree c + T.degree d := by
          rw [Finset.sum_insert (by simp [hab, hac, had]),
            Finset.sum_insert (by simp [hbc, hdb'.symm]),
            Finset.sum_pair hcd]
          ring
        rw [← hsum_set, huni]
        exact hsum_deg
      have hda : T.degree a = 1 := by
        have := hdeg_pos a; have := hdeg_pos d; omega
      have hdd : T.degree d = 1 := by
        have := hdeg_pos a; have := hdeg_pos d; omega
      refine ⟨a, b, c, d, hab, hac, had, hbc, hdb'.symm, hcd, ?_⟩
      intro x y hxy
      have huniq_a : ∀ w, T.Adj a w → w = b := fun w hw => by
        by_contra hwb
        have hsub : ({b, w} : Finset (Fin 4)) ⊆ T.neighborFinset a := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzw
          · exact (T.mem_neighborFinset a z).mpr hab_T.symm
          · rw [Finset.mem_singleton.mp hzw]
            exact (T.mem_neighborFinset a w).mpr hw
        have h2 : 2 ≤ T.degree a := (Finset.card_pair (Ne.symm hwb)).symm.le.trans
          (Finset.card_le_card hsub)
        omega
      have huniq_d : ∀ w, T.Adj d w → w = c := fun w hw => by
        by_contra hwc
        have hsub : ({c, w} : Finset (Fin 4)) ⊆ T.neighborFinset d := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzw
          · exact (T.mem_neighborFinset d z).mpr hcd_T.symm
          · rw [Finset.mem_singleton.mp hzw]
            exact (T.mem_neighborFinset d w).mpr hw
        have h2 : 2 ≤ T.degree d := (Finset.card_pair (Ne.symm hwc)).symm.le.trans
          (Finset.card_le_card hsub)
        omega
      have hmem_nb : ∀ w, T.Adj b w → w = a ∨ w = c := fun w hw => by
        have heq : T.neighborFinset b = {a, c} := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_ |>.symm
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzc
            · exact (T.mem_neighborFinset b z).mpr hab_T
            · rw [Finset.mem_singleton.mp hzc]
              exact (T.mem_neighborFinset b c).mpr hadj_bc
          · rw [Finset.card_pair hac, SimpleGraph.card_neighborFinset_eq_degree, hdb]
        have hw_mem : w ∈ ({a, c} : Finset (Fin 4)) := by
          rw [← heq]
          exact (T.mem_neighborFinset b w).mpr hw
        simpa using hw_mem
      have hmem_nc : ∀ w, T.Adj c w → w = b ∨ w = d := fun w hw => by
        have heq : T.neighborFinset c = {b, d} := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_ |>.symm
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzd
            · exact (T.mem_neighborFinset c z).mpr hadj_bc.symm
            · rw [Finset.mem_singleton.mp hzd]
              exact (T.mem_neighborFinset c d).mpr hcd_T
          · rw [Finset.card_pair hdb'.symm, SimpleGraph.card_neighborFinset_eq_degree, hdc]
        have hw_mem : w ∈ ({b, d} : Finset (Fin 4)) := by
          rw [← heq]
          exact (T.mem_neighborFinset c w).mpr hw
        simpa using hw_mem
      have hx_all : x = a ∨ x = b ∨ x = c ∨ x = d := by
        have hxmem : x ∈ ({a, b, c, d} : Finset (Fin 4)) := by
          rw [huni]
          exact Finset.mem_univ x
        simpa [Finset.mem_insert, Finset.mem_singleton] using hxmem
      rcases hx_all with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, huniq_a y hxy⟩
      · rcases hmem_nb y hxy with rfl | rfl
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · rcases hmem_nc y hxy with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, huniq_d y hxy⟩))))
    rcases hp4 with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hT_edges⟩
    let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n => 3 ≤ G.degree v
    have hS' : n ≤ 2 * S.card := hS
    have hP4 : ∃ u₀ u₁ u₂ u₃ : Fin n,
        u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₀ ≠ u₃ ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
        G.Adj u₀ u₁ ∧ G.Adj u₁ u₂ ∧ G.Adj u₂ u₃ := by
      by_cases hS_adj : ∃ s₁ ∈ S, ∃ s₂ ∈ S, G.Adj s₁ s₂
      · rcases hS_adj with ⟨s₁, hs₁, s₂, hs₂, hs₁₂⟩
        have hd₁ : 3 ≤ (G.neighborFinset s₁).card := (Finset.mem_filter.mp hs₁).2
        have hd₂ : 3 ≤ (G.neighborFinset s₂).card := (Finset.mem_filter.mp hs₂).2
        have hs₂_nb : s₂ ∈ G.neighborFinset s₁ := (G.mem_neighborFinset s₁ s₂).mpr hs₁₂
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hs₂_nb]; omega :
          0 < ((G.neighborFinset s₁).erase s₂).card)
        have hu₀_ne2 : u₀ ≠ s₂ := (Finset.mem_erase.mp hu₀).1
        have hu₀1 : G.Adj s₁ u₀ := (G.mem_neighborFinset s₁ u₀).mp (Finset.mem_erase.mp hu₀).2
        have hu₀_ne1 : u₀ ≠ s₁ := (G.ne_of_adj hu₀1).symm
        have hs₁_nb : s₁ ∈ G.neighborFinset s₂ := (G.mem_neighborFinset s₂ s₁).mpr hs₁₂.symm
        have hrem_card : 1 ≤ (((G.neighborFinset s₂).erase s₁).erase u₀).card := by
          have h1 : ((G.neighborFinset s₂).erase s₁).card = (G.neighborFinset s₂).card - 1 :=
            Finset.card_erase_of_mem hs₁_nb
          have h2 : ((G.neighborFinset s₂).erase s₁).card - 1 ≤
              (((G.neighborFinset s₂).erase s₁).erase u₀).card :=
            Finset.pred_card_le_card_erase
          omega
        obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp hrem_card
        have hu₃_ne0 : u₃ ≠ u₀ := (Finset.mem_erase.mp hu₃).1
        have hu₃' := (Finset.mem_erase.mp hu₃).2
        have hu₃_ne1 : u₃ ≠ s₁ := (Finset.mem_erase.mp hu₃').1
        have hu₃2 : G.Adj s₂ u₃ := (G.mem_neighborFinset s₂ u₃).mp (Finset.mem_erase.mp hu₃').2
        have hu₃_ne2 : u₃ ≠ s₂ := (G.ne_of_adj hu₃2).symm
        exact ⟨u₀, s₁, s₂, u₃, hu₀_ne1, hu₀_ne2, hu₃_ne0.symm, G.ne_of_adj hs₁₂,
          hu₃_ne1.symm, hu₃_ne2.symm, hu₀1.symm, hs₁₂, hu₃2⟩
      · push Not at hS_adj
        have hS_pos : 1 ≤ S.card := by omega
        have hbip :
            ∃ t₁ : Fin n, t₁ ∉ S ∧
              2 ≤ (S.filter fun s => G.Adj s t₁).card := by
          by_contra hnone
          push Not at hnone
          have hle1 : ∀ t ∈ (Finset.univ \ S), (S.filter fun s => G.Adj s t).card ≤ 1 := by
            intro t ht
            have := hnone t (Finset.mem_sdiff.mp ht).2
            omega
          let E_ST := (S ×ˢ (Finset.univ \ S)).filter fun p : Fin n × Fin n => G.Adj p.1 p.2
          have hlo : 3 * S.card ≤ E_ST.card := by
            have hbi :
                ∑ s ∈ S, ((Finset.univ \ S).filter fun t => G.Adj s t).card = E_ST.card := by
              rw [Finset.card_filter, Finset.sum_product]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.card_filter]
            have hdeg_le : ∀ s ∈ S, 3 ≤ ((Finset.univ \ S).filter fun t => G.Adj s t).card := by
              intro s hs
              have hsub : G.neighborFinset s ⊆ (Finset.univ \ S).filter fun t => G.Adj s t := by
                intro t ht
                have hst : G.Adj s t := (G.mem_neighborFinset s t).mp ht
                have ht_notS : t ∉ S := fun htS => hS_adj s hs t htS hst
                exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht_notS⟩, hst⟩
              have hd : 3 ≤ G.degree s := (Finset.mem_filter.mp hs).2
              exact hd.trans (Finset.card_le_card hsub)
            calc
              3 * S.card = ∑ _s ∈ S, 3 := by simp [mul_comm]
              _ ≤ ∑ s ∈ S, ((Finset.univ \ S).filter fun t => G.Adj s t).card :=
                Finset.sum_le_sum hdeg_le
              _ = E_ST.card := hbi
          have hhi : E_ST.card ≤ (Finset.univ \ S).card := by
            have hbi :
                ∑ t ∈ (Finset.univ \ S), (S.filter fun s => G.Adj s t).card = E_ST.card := by
              rw [Finset.card_filter, Finset.sum_product_right]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.card_filter]
            calc
              E_ST.card = ∑ t ∈ (Finset.univ \ S), (S.filter fun s => G.Adj s t).card := hbi.symm
              _ ≤ ∑ _t ∈ (Finset.univ \ S), 1 := Finset.sum_le_sum hle1
              _ = (Finset.univ \ S).card := by simp
          have hc_sdiff : (Finset.univ \ S).card = n - S.card := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          omega
        rcases hbip with ⟨t₁, ht₁_notS, ht₁_cnt⟩
        obtain ⟨s₁, hs₁⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter fun s => G.Adj s t₁).card)
        obtain ⟨s₂, hs₂⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hs₁]; omega :
          0 < ((S.filter fun s => G.Adj s t₁).erase s₁).card)
        have hs₁S : s₁ ∈ S := (Finset.mem_filter.mp hs₁).1
        have hs₁_adj : G.Adj s₁ t₁ := (Finset.mem_filter.mp hs₁).2
        have hs₂_ne : s₂ ≠ s₁ := (Finset.mem_erase.mp hs₂).1
        have hs₂' := (Finset.mem_erase.mp hs₂).2
        have hs₂S : s₂ ∈ S := (Finset.mem_filter.mp hs₂').1
        have hs₂_adj : G.Adj s₂ t₁ := (Finset.mem_filter.mp hs₂').2
        have hd₂ : 3 ≤ (G.neighborFinset s₂).card := (Finset.mem_filter.mp hs₂S).2
        have ht₁_nb : t₁ ∈ G.neighborFinset s₂ := (G.mem_neighborFinset s₂ t₁).mpr hs₂_adj
        obtain ⟨t₂, ht₂⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem ht₁_nb]; omega :
          0 < ((G.neighborFinset s₂).erase t₁).card)
        have ht₂_ne1 : t₂ ≠ t₁ := (Finset.mem_erase.mp ht₂).1
        have ht₂_adj : G.Adj s₂ t₂ := (G.mem_neighborFinset s₂ t₂).mp (Finset.mem_erase.mp ht₂).2
        have ht₂_notS : t₂ ∉ S := fun ht₂S => hS_adj s₂ hs₂S t₂ ht₂S ht₂_adj
        exact ⟨s₁, t₁, s₂, t₂,
          G.ne_of_adj hs₁_adj, hs₂_ne.symm, fun h => ht₂_notS (h ▸ hs₁S),
          (G.ne_of_adj hs₂_adj).symm, ht₂_ne1.symm, G.ne_of_adj ht₂_adj,
          hs₁_adj, hs₂_adj.symm, ht₂_adj⟩
    rcases hP4 with ⟨u₀, u₁, u₂, u₃, h01, h02, h03, h12, h13, h23, he01, he12, he23⟩
    let f : Fin 4 → Fin n := fun x =>
      if x = a then u₀ else if x = b then u₁ else if x = c then u₂ else u₃
    have hf_inj : Function.Injective f := by
      have ha : f a = u₀ := by simp [f]
      have hb : f b = u₁ := by simp [f, hab.symm]
      have hc : f c = u₂ := by simp [f, hac.symm, hbc.symm]
      have hd : f d = u₃ := by simp [f, had.symm, hbd.symm, hcd.symm]
      have huni4 : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]),
          Finset.card_pair hcd, Fintype.card_fin]
      have hx_all : ∀ z : Fin 4, z = a ∨ z = b ∨ z = c ∨ z = d := fun z => by
        have hzmem : z ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huni4]; exact Finset.mem_univ z
        simpa [Finset.mem_insert, Finset.mem_singleton] using hzmem
      intro x y hxy
      rcases hx_all x with hx | hx | hx | hx <;> rcases hx_all y with hy | hy | hy | hy
      · rw [hx, hy]
      · exfalso; rw [hx, hy, ha, hb] at hxy; exact h01 hxy
      · exfalso; rw [hx, hy, ha, hc] at hxy; exact h02 hxy
      · exfalso; rw [hx, hy, ha, hd] at hxy; exact h03 hxy
      · exfalso; rw [hx, hy, hb, ha] at hxy; exact h01 hxy.symm
      · rw [hx, hy]
      · exfalso; rw [hx, hy, hb, hc] at hxy; exact h12 hxy
      · exfalso; rw [hx, hy, hb, hd] at hxy; exact h13 hxy
      · exfalso; rw [hx, hy, hc, ha] at hxy; exact h02 hxy.symm
      · exfalso; rw [hx, hy, hc, hb] at hxy; exact h12 hxy.symm
      · rw [hx, hy]
      · exfalso; rw [hx, hy, hc, hd] at hxy; exact h23 hxy
      · exfalso; rw [hx, hy, hd, ha] at hxy; exact h03 hxy.symm
      · exfalso; rw [hx, hy, hd, hb] at hxy; exact h13 hxy.symm
      · exfalso; rw [hx, hy, hd, hc] at hxy; exact h23 hxy.symm
      · rw [hx, hy]
    refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
    · intro x y hxy
      rcases hT_edges x y hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [f, hab.symm, he01]
      · simp [f, hab.symm, he01.symm]
      · simp [f, hab.symm, hbc.symm, hac.symm, he12]
      · simp [f, hab.symm, hbc.symm, hac.symm, he12.symm]
      · simp [f, hac.symm, hbc.symm, had.symm, hbd.symm, hcd.symm, he23]
      · simp [f, hac.symm, hbc.symm, had.symm, hbd.symm, hcd.symm, he23.symm]

lemma lks_spanning {n k : ℕ} (hn : n = k + 1) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  have hS_card : k + 1 ≤ 2 * S.card := by
    rw [← hn]
    exact hS
  have huniv : ∀ v ∈ S, ∀ w : Fin n, w ≠ v → G.Adj v w := by
    intro v hv w hwv
    have hdv : k ≤ G.degree v := (Finset.mem_filter.mp hv).2
    change k ≤ (G.neighborFinset v).card at hdv
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun u hu =>
      Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v u).mp hu)).symm, Finset.mem_univ u⟩
    have heq : G.neighborFinset v = Finset.univ.erase v := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      omega
    have hw_mem : w ∈ G.neighborFinset v := by
      rw [heq]
      exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩
    exact (G.mem_neighborFinset v w).mp hw_mem
  let col : T.Coloring (Fin 2) := hT.coloringTwo
  let A : Finset (Fin (k + 1)) := Finset.univ.filter fun x => col x = 0
  let B : Finset (Fin (k + 1)) := Finset.univ.filter fun x => col x = 1
  have hAB_sum : A.card + B.card = k + 1 := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      have h0 : col x = 0 := (Finset.mem_filter.mp hxA).2
      have h1 : col x = 1 := (Finset.mem_filter.mp hxB).2
      exact absurd (h0.symm.trans h1) (by decide)
    have hunion : A ∪ B = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
      have hx2 := (col x).isLt
      have : (col x).val = 0 ∨ (col x).val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hmin : ∃ P : Finset (Fin (k + 1)), P.card ≤ S.card ∧
      (∀ x y : Fin (k + 1), T.Adj x y → x ∈ P ∨ y ∈ P) := by
    by_cases hAB : A.card ≤ B.card
    · refine ⟨A, by omega, fun x y hxy => ?_⟩
      have hne : col x ≠ col y := col.valid hxy
      have hx2 := (col x).isLt
      have hy2 := (col y).isLt
      have hne_val : (col x).val ≠ (col y).val := fun h => hne (Fin.ext h)
      have hx_or : (col x).val = 0 ∨ (col y).val = 0 := by omega
      rcases hx_or with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, Fin.ext h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ y, Fin.ext h⟩)
    · refine ⟨B, by omega, fun x y hxy => ?_⟩
      have hne : col x ≠ col y := col.valid hxy
      have hx2 := (col x).isLt
      have hy2 := (col y).isLt
      have hne_val : (col x).val ≠ (col y).val := fun h => hne (Fin.ext h)
      have hx_or : (col x).val = 1 ∨ (col y).val = 1 := by omega
      rcases hx_or with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, Fin.ext h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ y, Fin.ext h⟩)
  rcases hmin with ⟨P, hPS, hP_cover⟩
  let eP : P ≃ Fin (Fintype.card ↥P) := Fintype.equivFin P
  let eS : Fin (Fintype.card ↥S) ≃ S := (Fintype.equivFin S).symm
  have hPS' : Fintype.card ↥P ≤ Fintype.card ↥S := by
    simpa only [Fintype.card_coe] using hPS
  let g : P → S := fun x => eS (Fin.castLE hPS' (eP x))
  have hg_inj : Function.Injective g := by
    intro a b hab
    have h1 := eS.injective hab
    have h2 : eP a = eP b := Fin.ext (by simpa using congrArg Fin.val h1)
    exact eP.injective h2
  let img : Finset (Fin n) := P.attach.image fun x => (g x).1
  have himg_sub : img ⊆ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    exact (g x).2
  have himg_card : img.card = P.card := by
    dsimp only [img]
    rw [Finset.card_image_of_injective _ (fun a b hab => hg_inj (Subtype.ext hab)),
      Finset.card_attach]
  have hcompl_card : Fintype.card (↥(Finset.univ \ P)) = Fintype.card (↥(Finset.univ \ img)) := by
    simp only [Fintype.card_coe]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, himg_card, hn]
  let hrem : ↥(Finset.univ \ P) ≃ ↥(Finset.univ \ img) := Fintype.equivOfCardEq hcompl_card
  let f : Fin (k + 1) → Fin n := fun x =>
    if hx : x ∈ P then (g ⟨x, hx⟩).1
    else (hrem ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x ∈ P <;> by_cases hy : y ∈ P
    · simp only [f, dif_pos hx, dif_pos hy] at hxy
      exact congrArg Subtype.val (hg_inj (Subtype.ext hxy))
    · exfalso
      simp only [f, dif_pos hx, dif_neg hy] at hxy
      have h1 : (g ⟨x, hx⟩).1 ∈ img :=
        Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
      have h2 := (Finset.mem_sdiff.mp
        (hrem ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).2).2
      exact h2 (by rw [← hxy]; exact h1)
    · exfalso
      simp only [f, dif_neg hx, dif_pos hy] at hxy
      have h1 : (g ⟨y, hy⟩).1 ∈ img :=
        Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩
      have h2 := (Finset.mem_sdiff.mp
        (hrem ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).2).2
      exact h2 (by rw [hxy]; exact h1)
    · simp only [f, dif_neg hx, dif_neg hy] at hxy
      have h1 := hrem.injective (Subtype.ext hxy)
      exact congrArg Subtype.val h1
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro x y hxy
  have hne : f x ≠ f y := fun h => T.ne_of_adj hxy (hf_inj h)
  rcases hP_cover x y hxy with hxP | hyP
  · have hfxS : f x ∈ S := by
      simp only [f, dif_pos hxP]
      exact (g ⟨x, hxP⟩).2
    exact huniv (f x) hfxS (f y) hne.symm
  · have hfyS : f y ∈ S := by
      simp only [f, dif_pos hyP]
      exact (g ⟨y, hyP⟩).2
    exact (huniv (f y) hfyS (f x) hne).symm

theorem main : H1 → H2 → H3 → type_of% @OMA.S_aist_loebl_komlos_sos_conjecture.main := by
  intro h1 h2 h3 n k hn G _ hS T hT
  obtain ⟨m, hm1, G', _, hconn', hS', ⟨hcopy⟩⟩ := lks_reduce_connected hn G hS
  suffices hsub : Nonempty (T.Copy G') by
    rcases hsub with ⟨c⟩
    exact ⟨hcopy.comp c⟩
  have hk_lt : k + 1 ≤ m := lks_k_lt_n hm1 G' hS'
  by_cases hk0 : k = 0
  · subst hk0
    exact lks_zero hm1 G' T
  · by_cases hk1 : k = 1
    · subst hk1
      exact lks_one hm1 G' hS' T
    · by_cases hk2 : k = 2
      · subst hk2
        exact lks_two hm1 G' hS' T hT
      · by_cases hk3 : k = 3
        · subst hk3
          exact lks_three hm1 G' hS' T hT
        · have hk4 : 4 ≤ k := by omega
          by_cases hspan : m = k + 1
          · exact lks_spanning hspan (by omega) G' hS' T hT
          · have hm_ge : k + 2 ≤ m := by omega
            by_cases hdense : m ≤ 2 * k
            · exact h1 m k hk4 hm_ge hdense G' hconn' hS' T hT
            · have hsparse : 2 * k < m := by omega
              by_cases hk7 : k ≤ 7
              · exact h2 m k hk4 hk7 hsparse G' hconn' hS' T hT
              · have hk8 : 8 ≤ k := by omega
                exact h3 m k hk8 hsparse G' hconn' hS' T hT

end OMA.R_aist_loebl_komlos_sos_conjecture_R1
