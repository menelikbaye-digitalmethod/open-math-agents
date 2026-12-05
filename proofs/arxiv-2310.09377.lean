import OMAStatements.S_arxiv_2310_09377

namespace OMA.P_arxiv_2310_09377.Lower

open OMA.S_arxiv_2310_09377 SimpleGraph
open Classical

def IsValidEdges (E : Finset (Sym2 ℕ)) : Prop :=
  ∀ e ∈ E, ¬ e.IsDiag

def IsF4Free (E : Finset (Sym2 ℕ)) : Prop :=
  ¬ HasPath (edgeFinsetToGraph E) 4 ∧ (edgeFinsetToGraph E).IsAcyclic

lemma hasPath_mono {E₁ E₂ : Finset (Sym2 ℕ)} (h : E₁ ⊆ E₂) {k : ℕ}
    (hp : HasPath (edgeFinsetToGraph E₁) k) : HasPath (edgeFinsetToGraph E₂) k := by
  rcases hp with ⟨f, hinj, hadj⟩
  refine ⟨f, hinj, fun i hi => ?_⟩
  have ha := hadj i hi
  exact ⟨ha.1, h ha.2⟩

lemma edgeFinsetToGraph_le_of_subset {E₁ E₂ : Finset (Sym2 ℕ)} (h : E₁ ⊆ E₂) :
    edgeFinsetToGraph E₁ ≤ edgeFinsetToGraph E₂ :=
  fun _ _ ha => ⟨ha.1, h ha.2⟩

lemma isAcyclic_anti {G₁ G₂ : SimpleGraph ℕ} (hle : G₁ ≤ G₂) (hacy : G₂.IsAcyclic) :
    G₁.IsAcyclic := by
  intro u p hp
  exact hacy (p.map (Hom.ofLE hle)) (hp.map (f := Hom.ofLE hle) (fun _ _ h => h))

lemma isF4Free_anti {E₁ E₂ : Finset (Sym2 ℕ)} (h : E₁ ⊆ E₂) (hf : IsF4Free E₂) :
    IsF4Free E₁ :=
  ⟨fun hp => hf.1 (hasPath_mono h hp),
   isAcyclic_anti (edgeFinsetToGraph_le_of_subset h) hf.2⟩

lemma builderWinsIn_blocking :
    ∀ (t : ℕ) (n : ℕ) (R B : Finset (Sym2 ℕ)),
      IsValidEdges R → IsValidEdges B → Disjoint R B → IsF4Free R →
      (∀ e ∈ B, ¬ IsF4Free (insert e R)) →
      BuilderWinsIn 4 n R B t →
      ∃ R' B', R ⊆ R' ∧ B ⊆ B' ∧ IsValidEdges R' ∧ IsValidEdges B' ∧
        Disjoint R' B' ∧ IsF4Free R' ∧ HasPath (edgeFinsetToGraph B') n ∧
        (∀ e ∈ B', ¬ IsF4Free (insert e R')) ∧ R'.card + B'.card ≤ R.card + B.card + t := by
  intro t
  induction t with
  | zero =>
    intro n R B hvr hvb hdisj hfree hforce hw
    rcases hw with hr | hb
    · exact False.elim (hfree.1 hr)
    · exact ⟨R, B, Finset.Subset.rfl, Finset.Subset.rfl, hvr, hvb, hdisj, hfree, hb, hforce,
        by omega⟩
  | succ t ih =>
    intro n R B hvr hvb hdisj hfree hforce hw
    rcases hw with hr | hb | ⟨e, hnd, heR, heB, hwR, hwB⟩
    · exact False.elim (hfree.1 hr)
    · exact ⟨R, B, Finset.Subset.rfl, Finset.Subset.rfl, hvr, hvb, hdisj, hfree, hb, hforce,
        by omega⟩
    · by_cases hfree' : IsF4Free (insert e R)
      · have hvr' : IsValidEdges (insert e R) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hnd
          · exact hvr x hx
        have hdisj' : Disjoint (insert e R) B :=
          Finset.disjoint_insert_left.mpr ⟨heB, hdisj⟩
        have hforce' : ∀ b ∈ B, ¬ IsF4Free (insert b (insert e R)) := by
          intro b hb hcon
          exact hforce b hb
            (isF4Free_anti (Finset.insert_subset_insert b (Finset.subset_insert e R)) hcon)
        rcases ih n (insert e R) B hvr' hvb hdisj' hfree' hforce' hwR with
          ⟨R', B', hRR', hBB', hvR', hvB', hd', hf', hb', hfo', hcard⟩
        have hcardR : (insert e R).card = R.card + 1 := Finset.card_insert_of_notMem heR
        exact ⟨R', B', (Finset.subset_insert e R).trans hRR', hBB', hvR', hvB', hd', hf', hb',
          hfo', by omega⟩
      · have hvb' : IsValidEdges (insert e B) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hnd
          · exact hvb x hx
        have hdisj' : Disjoint R (insert e B) :=
          Finset.disjoint_insert_right.mpr ⟨heR, hdisj⟩
        have hforce' : ∀ b ∈ insert e B, ¬ IsF4Free (insert b R) := by
          intro b hb
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact hfree'
          · exact hforce b hb
        rcases ih n R (insert e B) hvr hvb' hdisj' hfree hforce' hwB with
          ⟨R', B', hRR', hBB', hvR', hvB', hd', hf', hb', hfo', hcard⟩
        have hcardB : (insert e B).card = B.card + 1 := Finset.card_insert_of_notMem heB
        exact ⟨R', B', hRR', (Finset.subset_insert e B).trans hBB', hvR', hvB', hd', hf', hb',
          hfo', by omega⟩

lemma no_c3_of_isF4Free {E : Finset (Sym2 ℕ)} (hf : IsF4Free E) {a b c : ℕ}
    (hab : (edgeFinsetToGraph E).Adj a b) (hbc : (edgeFinsetToGraph E).Adj b c)
    (hca : (edgeFinsetToGraph E).Adj c a) : False := by
  let p : (edgeFinsetToGraph E).Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))
  have hnodup : p.support.tail.Nodup := by
    simp [p, hbc.ne, hca.ne, hab.ne.symm]
  have hedg : p.edges.Nodup := by
    simp only [p, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, and_true]
    refine ⟨?_, ?_, not_false⟩
    · rintro (h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hab.ne h1
      · exact hca.ne h1.symm
      · exact hab.ne h2.symm
      · exact hbc.ne h2
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hbc.ne h1
      · exact hab.ne h1.symm
  have hcyc : p.IsCycle := ⟨⟨⟨hedg⟩, by simp [p]⟩, hnodup⟩
  exact hf.2 p hcyc

lemma no_p4_of_isF4Free {E : Finset (Sym2 ℕ)} (hf : IsF4Free E) {a b c d : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : (edgeFinsetToGraph E).Adj a b) (e2 : (edgeFinsetToGraph E).Adj b c)
    (e3 : (edgeFinsetToGraph E).Adj c d) : False := by
  apply hf.1
  let f : Fin 4 → ℕ := ![a, b, c, d]
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first | exact absurd hij hab | exact absurd hij hac | exact absurd hij had |
      exact absurd hij hbc | exact absurd hij hbd | exact absurd hij hcd |
      exact absurd hij hab.symm | exact absurd hij hac.symm | exact absurd hij had.symm |
      exact absurd hij hbc.symm | exact absurd hij hbd.symm | exact absurd hij hcd.symm
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact e1
    · exact e2
    · exact e3

noncomputable def verts (E : Finset (Sym2 ℕ)) : Finset ℕ :=
  E.biUnion Sym2.toFinset

lemma mem_verts_iff {E : Finset (Sym2 ℕ)} {u : ℕ} :
    u ∈ verts E ↔ ∃ e ∈ E, u ∈ e := by
  simp [verts]

lemma adj_mem_verts {E : Finset (Sym2 ℕ)} {u v : ℕ} (h : (edgeFinsetToGraph E).Adj u v) :
    u ∈ verts E ∧ v ∈ verts E := by
  rw [mem_verts_iff, mem_verts_iff]
  exact ⟨⟨s(u, v), h.2, Sym2.mem_mk_left u v⟩, ⟨s(u, v), h.2, Sym2.mem_mk_right u v⟩⟩

noncomputable def deg (E : Finset (Sym2 ℕ)) (v : ℕ) : ℕ :=
  ((verts E).filter (fun u => (edgeFinsetToGraph E).Adj v u)).card

lemma deg_ge_one_of_mem_verts {E : Finset (Sym2 ℕ)} (hv : IsValidEdges E) {v : ℕ}
    (hm : v ∈ verts E) : 1 ≤ deg E v := by
  rw [mem_verts_iff] at hm
  rcases hm with ⟨e, he, hve⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := fun h => hv s(x, y) he (by simp [h])
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · have hadj : (edgeFinsetToGraph E).Adj v y := ⟨hxy, he⟩
      exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨(adj_mem_verts hadj).2, hadj⟩⟩
    · have hadj : (edgeFinsetToGraph E).Adj v x := ⟨hxy.symm, by rw [Sym2.eq_swap]; exact he⟩
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨(adj_mem_verts hadj).2, hadj⟩⟩

noncomputable def Xset (E : Finset (Sym2 ℕ)) : Finset ℕ :=
  (verts E).filter (fun x =>
    ∃ y z, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      (edgeFinsetToGraph E).Adj x y ∧ (edgeFinsetToGraph E).Adj y z)

lemma deg_eq_one_of_mem_X {E : Finset (Sym2 ℕ)} (hv : IsValidEdges E) (hf : IsF4Free E)
    {x : ℕ} (hx : x ∈ Xset E) : deg E x = 1 := by
  rw [Xset, Finset.mem_filter] at hx
  rcases hx with ⟨hxv, y, z, hxy, hyz, hxz, exy, eyz⟩
  have hge := deg_ge_one_of_mem_verts hv hxv
  by_contra hne
  have h2 : 2 ≤ deg E x := by omega
  have hy_mem : y ∈ (verts E).filter (fun u => (edgeFinsetToGraph E).Adj x u) :=
    Finset.mem_filter.mpr ⟨(adj_mem_verts exy).2, exy⟩
  have hrest : 0 < (((verts E).filter (fun u => (edgeFinsetToGraph E).Adj x u)).erase y).card := by
    rw [Finset.card_erase_of_mem hy_mem]
    change 0 < deg E x - 1
    omega
  rcases Finset.card_pos.mp hrest with ⟨w, hw⟩
  rw [Finset.mem_erase, Finset.mem_filter] at hw
  rcases hw with ⟨hwy, _, exw⟩
  by_cases hwz : w = z
  · subst hwz
    exact no_c3_of_isF4Free hf exy eyz exw.symm
  · exact no_p4_of_isF4Free hf exw.symm.ne hwy hwz hxy hxz hyz exw.symm exy eyz

lemma no_adj_ge2 {E : Finset (Sym2 ℕ)} (hf : IsF4Free E) {u v : ℕ}
    (huv : (edgeFinsetToGraph E).Adj u v) (hu : 2 ≤ deg E u) (hv2 : 2 ≤ deg E v) : False := by
  have hv_mem : v ∈ (verts E).filter (fun w => (edgeFinsetToGraph E).Adj u w) :=
    Finset.mem_filter.mpr ⟨(adj_mem_verts huv).2, huv⟩
  have hu_mem : u ∈ (verts E).filter (fun w => (edgeFinsetToGraph E).Adj v w) :=
    Finset.mem_filter.mpr ⟨(adj_mem_verts huv).1, huv.symm⟩
  have hu_rest : 0 < (((verts E).filter (fun w => (edgeFinsetToGraph E).Adj u w)).erase v).card := by
    rw [Finset.card_erase_of_mem hv_mem]
    change 0 < deg E u - 1
    omega
  have hv_rest : 0 < (((verts E).filter (fun w => (edgeFinsetToGraph E).Adj v w)).erase u).card := by
    rw [Finset.card_erase_of_mem hu_mem]
    change 0 < deg E v - 1
    omega
  rcases Finset.card_pos.mp hu_rest with ⟨u', hu'⟩
  rcases Finset.card_pos.mp hv_rest with ⟨v', hv'⟩
  rw [Finset.mem_erase, Finset.mem_filter] at hu' hv'
  rcases hu' with ⟨hu'v, _, euu'⟩
  rcases hv' with ⟨hv'u, _, evv'⟩
  by_cases heq : u' = v'
  · subst heq
    exact no_c3_of_isF4Free hf huv evv' euu'.symm
  · exact no_p4_of_isF4Free hf euu'.symm.ne hu'v heq huv.ne hv'u.symm evv'.ne euu'.symm huv evv'

lemma sum_deg_eq_sum_card_filter {E : Finset (Sym2 ℕ)} (hv : IsValidEdges E)
    (A : Finset ℕ) (_hA : A ⊆ verts E) :
    ∑ v ∈ A, deg E v = ∑ e ∈ E, (A.filter (fun v => v ∈ e)).card := by
  have h1 : ∀ v ∈ A, deg E v = (E.filter (fun e => v ∈ e)).card := by
    intro v _
    unfold deg
    refine Finset.card_bij (fun u _ => s(v, u)) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨hu.2.2, Sym2.mem_mk_left v u⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      rw [Finset.mem_filter] at hu₁ hu₂
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exact False.elim (hu₁.2.ne h2.symm)
    · intro e he
      rw [Finset.mem_filter] at he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := fun h => hv s(x, y) he.1 (by simp [h])
        rcases Sym2.mem_iff.mp he.2 with rfl | rfl
        · have hadj : (edgeFinsetToGraph E).Adj v y := ⟨hxy, he.1⟩
          exact ⟨y, Finset.mem_filter.mpr ⟨(adj_mem_verts hadj).2, hadj⟩, rfl⟩
        · have hadj : (edgeFinsetToGraph E).Adj v x := ⟨hxy.symm, by rw [Sym2.eq_swap]; exact he.1⟩
          exact ⟨x, Finset.mem_filter.mpr ⟨(adj_mem_verts hadj).2, hadj⟩, Sym2.eq_swap⟩
  rw [Finset.sum_congr rfl h1]
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

lemma bound_verts_plus_X {E : Finset (Sym2 ℕ)} (hv : IsValidEdges E) (hf : IsF4Free E) :
    2 * ((verts E).card + (Xset E).card) ≤ 5 * E.card := by
  set V := verts E
  set V1 := V.filter (fun v => deg E v = 1)
  set Vge2 := V.filter (fun v => 2 ≤ deg E v)
  set E2 := E.filter (fun e => ∃ u ∈ e, 2 ≤ deg E u)
  set E1 := E.filter (fun e => ∀ u ∈ e, deg E u = 1)
  have hV_split : V.card = V1.card + Vge2.card := by
    have hd : Disjoint V1 Vge2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hu : V1 ∪ Vge2 = V := by
      ext v
      simp only [V1, Vge2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hmem
        have hge := deg_ge_one_of_mem_verts hv hmem
        by_cases h1 : deg E v = 1
        · exact Or.inl ⟨hmem, h1⟩
        · exact Or.inr ⟨hmem, by omega⟩
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hE_disj : Disjoint E1 E2 := by
    rw [Finset.disjoint_filter]
    rintro e _ h1 ⟨u, hu, h2⟩
    have := h1 u hu
    omega
  have hE_union : E1 ∪ E2 = E := by
    ext e
    simp only [E1, E2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro he
      by_cases h : ∃ u ∈ e, 2 ≤ deg E u
      · exact Or.inr ⟨he, h⟩
      · push Not at h
        refine Or.inl ⟨he, fun u hu => ?_⟩
        have hum : u ∈ V := mem_verts_iff.mpr ⟨e, he, hu⟩
        have hge := deg_ge_one_of_mem_verts hv hum
        have hlt := h u hu
        omega
  have hE_split : E.card = E1.card + E2.card := by
    rw [← hE_union, Finset.card_union_of_disjoint hE_disj]
  have hsum_E : ∀ g : Sym2 ℕ → ℕ, ∑ e ∈ E, g e = ∑ e ∈ E1, g e + ∑ e ∈ E2, g e := fun g => by
    rw [← hE_union, Finset.sum_union hE_disj]
  have hE2_ends : ∀ e ∈ E2, (Vge2.filter (· ∈ e)).card = 1 ∧ (V1.filter (· ∈ e)).card = 1 := by
    intro e he
    rw [Finset.mem_filter] at he
    rcases he with ⟨heE, u, hue, hdu⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := fun h => hv s(x, y) heE (by simp [h])
      have hadj : (edgeFinsetToGraph E).Adj x y := ⟨hxy, heE⟩
      have hxm : x ∈ V := mem_verts_iff.mpr ⟨s(x, y), heE, Sym2.mem_mk_left x y⟩
      have hym : y ∈ V := mem_verts_iff.mpr ⟨s(x, y), heE, Sym2.mem_mk_right x y⟩
      rcases Sym2.mem_iff.mp hue with rfl | rfl
      · have hdy : ¬ 2 ≤ deg E y := fun h => no_adj_ge2 hf hadj hdu h
        have hdy1 : deg E y = 1 := by have := deg_ge_one_of_mem_verts hv hym; omega
        have sge2 : Vge2.filter (· ∈ s(u, y)) = {u} := by
          ext v; simp only [Vge2, Finset.mem_filter, Finset.mem_singleton, Sym2.mem_iff]; constructor
          · rintro ⟨⟨_, hv2⟩, rfl | rfl⟩ <;> [rfl; contradiction]
          · rintro rfl; exact ⟨⟨hxm, hdu⟩, Or.inl rfl⟩
        have s1 : V1.filter (· ∈ s(u, y)) = {y} := by
          ext v; simp only [V1, Finset.mem_filter, Finset.mem_singleton, Sym2.mem_iff]; constructor
          · rintro ⟨⟨_, hv1⟩, rfl | rfl⟩ <;> [omega; rfl]
          · rintro rfl; exact ⟨⟨hym, hdy1⟩, Or.inr rfl⟩
        rw [sge2, s1, Finset.card_singleton, Finset.card_singleton]; exact ⟨rfl, rfl⟩
      · have hdx : ¬ 2 ≤ deg E x := fun h => no_adj_ge2 hf hadj.symm hdu h
        have hdx1 : deg E x = 1 := by have := deg_ge_one_of_mem_verts hv hxm; omega
        have sge2 : Vge2.filter (· ∈ s(x, u)) = {u} := by
          ext v; simp only [Vge2, Finset.mem_filter, Finset.mem_singleton, Sym2.mem_iff]; constructor
          · rintro ⟨⟨_, hv2⟩, rfl | rfl⟩ <;> [contradiction; rfl]
          · rintro rfl; exact ⟨⟨hym, hdu⟩, Or.inr rfl⟩
        have s1 : V1.filter (· ∈ s(x, u)) = {x} := by
          ext v; simp only [V1, Finset.mem_filter, Finset.mem_singleton, Sym2.mem_iff]; constructor
          · rintro ⟨⟨_, hv1⟩, rfl | rfl⟩ <;> [rfl; omega]
          · rintro rfl; exact ⟨⟨hxm, hdx1⟩, Or.inl rfl⟩
        rw [sge2, s1, Finset.card_singleton, Finset.card_singleton]; exact ⟨rfl, rfl⟩
  have hE1_ends : ∀ e ∈ E1, (Vge2.filter (· ∈ e)).card = 0 ∧ (V1.filter (· ∈ e)).card = 2 := by
    intro e he
    rw [Finset.mem_filter] at he
    rcases he with ⟨heE, hall⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := fun h => hv s(x, y) heE (by simp [h])
      have hxm : x ∈ V := mem_verts_iff.mpr ⟨s(x, y), heE, Sym2.mem_mk_left x y⟩
      have hym : y ∈ V := mem_verts_iff.mpr ⟨s(x, y), heE, Sym2.mem_mk_right x y⟩
      have sge2 : Vge2.filter (· ∈ s(x, y)) = ∅ := by
        ext v; simp only [Vge2, Finset.mem_filter, Finset.notMem_empty, iff_false, Sym2.mem_iff]
        rintro ⟨⟨_, hv2⟩, hmem⟩
        have h1 : deg E v = 1 := hall v (by rcases hmem with rfl | rfl <;> simp)
        omega
      have s1 : V1.filter (· ∈ s(x, y)) = {x, y} := by
        ext v; simp only [V1, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.mem_iff]
        constructor
        · intro h; exact h.2
        · rintro (rfl | rfl)
          · exact ⟨⟨hxm, hall _ (by simp)⟩, Or.inl rfl⟩
          · exact ⟨⟨hym, hall _ (by simp)⟩, Or.inr rfl⟩
      rw [sge2, s1, Finset.card_empty, Finset.card_pair hxy]; exact ⟨rfl, rfl⟩
  have hV1_sum : V1.card = 2 * E1.card + E2.card := by
    have hs1 : V1.card = ∑ v ∈ V1, deg E v := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun v hv1 => (Finset.mem_filter.mp hv1).2.symm
    rw [hs1, sum_deg_eq_sum_card_filter hv V1 (Finset.filter_subset _ _), hsum_E]
    rw [Finset.sum_congr rfl (fun e he => (hE1_ends e he).2)]
    rw [Finset.sum_congr rfl (fun e he => (hE2_ends e he).2)]
    simp only [Finset.sum_const, smul_eq_mul]
    ring
  have hVge2_sum : 2 * Vge2.card ≤ E2.card := by
    have hs2 : 2 * Vge2.card ≤ ∑ v ∈ Vge2, deg E v := by
      calc 2 * Vge2.card = ∑ _v ∈ Vge2, 2 := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ Vge2, deg E v := Finset.sum_le_sum fun v hv2 => (Finset.mem_filter.mp hv2).2
    rw [sum_deg_eq_sum_card_filter hv Vge2 (Finset.filter_subset _ _), hsum_E] at hs2
    rw [Finset.sum_congr rfl (fun e he => (hE1_ends e he).1)] at hs2
    rw [Finset.sum_congr rfl (fun e he => (hE2_ends e he).1)] at hs2
    simpa [Finset.sum_const] using hs2
  have hX_le : (Xset E).card ≤ E2.card := by
    have hsX : (Xset E).card = ∑ x ∈ Xset E, deg E x := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun x hx => (deg_eq_one_of_mem_X hv hf hx).symm
    rw [hsX, sum_deg_eq_sum_card_filter hv (Xset E) (Finset.filter_subset _ _), hsum_E]
    have hE1X : ∀ e ∈ E1, (Xset E |>.filter (· ∈ e)).card = 0 := by
      intro e he
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hxe
      rw [Xset, Finset.mem_filter] at hx
      rw [Finset.mem_filter] at he
      rcases hx with ⟨_, y, z, hxy, hyz, hxz, exy, eyz⟩
      have hadj2 : ∀ w, (edgeFinsetToGraph E).Adj x w → 2 ≤ deg E w := by
        intro w exw
        have hwy : w = y := by
          by_contra hne
          have hw_mem : w ∈ V.filter (fun u => (edgeFinsetToGraph E).Adj x u) :=
            Finset.mem_filter.mpr ⟨(adj_mem_verts exw).2, exw⟩
          have hy_mem : y ∈ V.filter (fun u => (edgeFinsetToGraph E).Adj x u) :=
            Finset.mem_filter.mpr ⟨(adj_mem_verts exy).2, exy⟩
          have hcard := Finset.card_le_card
            (Finset.insert_subset_iff.mpr ⟨hw_mem, Finset.singleton_subset_iff.mpr hy_mem⟩)
          rw [Finset.card_pair hne] at hcard
          change 2 ≤ deg E x at hcard
          have hx1 := deg_eq_one_of_mem_X hv hf (by
            rw [Xset, Finset.mem_filter]
            exact ⟨(adj_mem_verts exy).1, y, z, hxy, hyz, hxz, exy, eyz⟩)
          omega
        subst hwy
        have hx_mem : x ∈ V.filter (fun u => (edgeFinsetToGraph E).Adj w u) :=
          Finset.mem_filter.mpr ⟨(adj_mem_verts exy).1, exy.symm⟩
        have hz_mem : z ∈ V.filter (fun u => (edgeFinsetToGraph E).Adj w u) :=
          Finset.mem_filter.mpr ⟨(adj_mem_verts eyz).2, eyz⟩
        have hcard := Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨hx_mem, Finset.singleton_subset_iff.mpr hz_mem⟩)
        rw [Finset.card_pair hxz] at hcard
        exact hcard
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := fun h => hv s(a, b) he.1 (by simp [h])
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · have := hadj2 b ⟨hab, he.1⟩
          have := he.2 b (Sym2.mem_mk_right x b)
          omega
        · have := hadj2 a ⟨hab.symm, by rw [Sym2.eq_swap]; exact he.1⟩
          have := he.2 a (Sym2.mem_mk_left a x)
          omega
    have hE2X : ∀ e ∈ E2, (Xset E |>.filter (· ∈ e)).card ≤ 1 := by
      intro e he
      have hs : (Xset E |>.filter (· ∈ e)) ⊆ (V1.filter (· ∈ e)) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        have hxV : x ∈ V := (Finset.mem_filter.mp (by rw [Xset] at hx; exact hx.1)).1
        exact ⟨Finset.mem_filter.mpr ⟨hxV, deg_eq_one_of_mem_X hv hf hx.1⟩, hx.2⟩
      exact (Finset.card_le_card hs).trans_eq (hE2_ends e he).2
    calc ∑ e ∈ E1, (Xset E |>.filter (· ∈ e)).card + ∑ e ∈ E2, (Xset E |>.filter (· ∈ e)).card
        = 0 + ∑ e ∈ E2, (Xset E |>.filter (· ∈ e)).card := by
            rw [Finset.sum_congr rfl hE1X]; simp
      _ = ∑ e ∈ E2, (Xset E |>.filter (· ∈ e)).card := zero_add _
      _ ≤ ∑ _e ∈ E2, 1 := Finset.sum_le_sum hE2X
      _ = E2.card := by simp
  change 2 * (V.card + (Xset E).card) ≤ 5 * E.card
  omega

def walkDropFresh {E : Finset (Sym2 ℕ)} {u v : ℕ} :
    ∀ {a b : ℕ} (p : (edgeFinsetToGraph (insert s(u, v) E)).Walk a b),
      v ∉ p.support → (edgeFinsetToGraph E).Walk a b
  | _, _, .nil, _ => .nil
  | a, _, @Walk.cons _ _ _ c _ h q, hv =>
    let hc : v ≠ c := fun hvc =>
      hv (List.Mem.tail _ (Eq.subst (motive := fun z => z ∈ q.support) hvc.symm (Walk.start_mem_support q)))
    let h' : (edgeFinsetToGraph E).Adj a c := by
      refine ⟨h.1, ?_⟩
      rcases Finset.mem_insert.mp h.2 with heq | heE
      · have hmem : v ∈ s(a, c) := heq ▸ Sym2.mem_mk_right u v
        rcases Sym2.mem_iff.mp hmem with rfl | rfl
        · exact False.elim (hv (List.Mem.head _))
        · exact False.elim (hc rfl)
      · exact heE
    Walk.cons h' (walkDropFresh q fun hq => hv (List.Mem.tail _ hq))

lemma walkDropFresh_support {E : Finset (Sym2 ℕ)} {u v : ℕ} :
    ∀ {a b : ℕ} (p : (edgeFinsetToGraph (insert s(u, v) E)).Walk a b) (hv : v ∉ p.support),
      (walkDropFresh p hv).support = p.support
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hv => by
    unfold walkDropFresh
    exact congrArg (_ :: ·) (walkDropFresh_support q _)

lemma walkDropFresh_edges {E : Finset (Sym2 ℕ)} {u v : ℕ} :
    ∀ {a b : ℕ} (p : (edgeFinsetToGraph (insert s(u, v) E)).Walk a b) (hv : v ∉ p.support),
      (walkDropFresh p hv).edges = p.edges
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hv => by
    unfold walkDropFresh
    exact congrArg (_ :: ·) (walkDropFresh_edges q _)

lemma last_adj_of_length_pos {G : SimpleGraph ℕ} :
    ∀ {a b : ℕ} (r : G.Walk a b), 0 < r.length → ∃ y, G.Adj b y ∧ s(b, y) ∈ r.edges
  | _, _, .nil, hl => by simp at hl
  | a, _, .cons h .nil, _ => ⟨a, h.symm, by simp [Sym2.eq_swap]⟩
  | _, _, .cons _ (.cons h2 q), _ =>
    let ⟨y, hy, hm⟩ := last_adj_of_length_pos (.cons h2 q) (by simp)
    ⟨y, hy, List.Mem.tail _ hm⟩

lemma isCycle_two_neighbors {G : SimpleGraph ℕ} {v : ℕ} :
    ∀ (q : G.Walk v v), q.IsCycle → ∃ x y, x ≠ y ∧ G.Adj v x ∧ G.Adj v y
  | .nil, hq => absurd rfl hq.ne_nil
  | .cons (v := x) hadj r, hq => by
    have hlen : 3 ≤ (Walk.cons hadj r).length := hq.three_le_length
    have hnd : (Walk.cons hadj r).edges.Nodup := hq.edges_nodup
    rw [Walk.edges_cons, List.nodup_cons] at hnd
    have hrlen : 0 < r.length := by simp only [Walk.length_cons] at hlen; omega
    rcases last_adj_of_length_pos r hrlen with ⟨y, hlast, hmem⟩
    refine ⟨x, y, fun heq => ?_, hadj, hlast⟩
    rw [← heq] at hmem
    exact hnd.1 hmem

lemma isAcyclic_insert_fresh {E : Finset (Sym2 ℕ)}
    (hacy : (edgeFinsetToGraph E).IsAcyclic) {u v : ℕ} (hv_fresh : v ∉ verts E) :
    (edgeFinsetToGraph (insert s(u, v) E)).IsAcyclic := by
  intro w p hp
  by_cases hvm : v ∈ p.support
  · rcases isCycle_two_neighbors (p.rotate v hvm) (hp.rotate hvm) with ⟨x₁, x₂, hne, ex₁, ex₂⟩
    have hx₁ : x₁ = u := by
      rcases Finset.mem_insert.mp ex₁.2 with heq | heE
      · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact False.elim (ex₁.ne h2.symm)
        · exact h2
      · exact False.elim (hv_fresh (mem_verts_iff.mpr ⟨s(v, x₁), heE, Sym2.mem_mk_left v x₁⟩))
    have hx₂ : x₂ = u := by
      rcases Finset.mem_insert.mp ex₂.2 with heq | heE
      · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact False.elim (ex₂.ne h2.symm)
        · exact h2
      · exact False.elim (hv_fresh (mem_verts_iff.mpr ⟨s(v, x₂), heE, Sym2.mem_mk_left v x₂⟩))
    exact hne (hx₁.trans hx₂.symm)
  · have hcyc' : (walkDropFresh p hvm).IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · rw [walkDropFresh_edges]; exact hp.edges_nodup
      · cases p with
        | nil => exact absurd rfl hp.ne_nil
        | cons h q => intro heq; cases heq
      · rw [walkDropFresh_support]; exact hp.support_nodup
    exact hacy (walkDropFresh p hvm) hcyc'

lemma adj_insert_fresh_eq {E : Finset (Sym2 ℕ)} {u v w : ℕ} (hv_fresh : v ∉ verts E)
    (h : (edgeFinsetToGraph (insert s(u, v) E)).Adj v w) : w = u := by
  rcases Finset.mem_insert.mp h.2 with heq | heE
  · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact False.elim (h.ne h2.symm)
    · exact h2
  · exact False.elim (hv_fresh (mem_verts_iff.mpr ⟨s(v, w), heE, Sym2.mem_mk_left v w⟩))

lemma mem_verts_of_forceable_aux {E : Finset (Sym2 ℕ)} (hf : IsF4Free E) {u v : ℕ}
    (hforce : ¬ IsF4Free (insert s(u, v) E))
    (huX : u ∉ Xset E) : v ∈ verts E := by
  by_contra hvf
  have hacy' := isAcyclic_insert_fresh hf.2 (u := u) hvf
  have hp4 : HasPath (edgeFinsetToGraph (insert s(u, v) E)) 4 := by
    by_contra hnp
    exact hforce ⟨hnp, hacy'⟩
  rcases hp4 with ⟨f, hinj, hadj⟩
  have hn4 : ¬ ∀ k : Fin 4, f k ≠ v := by
    intro hall
    apply hf.1
    refine ⟨f, hinj, fun i hi => ?_⟩
    have ha := hadj i hi
    refine ⟨ha.1, ?_⟩
    rcases Finset.mem_insert.mp ha.2 with heq | heE
    · have hmem : v ∈ s(f ⟨i, Nat.lt_of_succ_lt hi⟩, f ⟨i + 1, hi⟩) :=
        heq ▸ Sym2.mem_mk_right u v
      rcases Sym2.mem_iff.mp hmem with h1 | h2
      · exact False.elim (hall _ h1.symm)
      · exact False.elim (hall _ h2.symm)
    · exact heE
  push Not at hn4
  rcases hn4 with ⟨k, hkv⟩
  have hEdgeInE : ∀ i : ℕ, (hi : i + 1 < 4) →
      i ≠ k.val → i + 1 ≠ k.val →
      (edgeFinsetToGraph E).Adj (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩) := by
    intro i hi h1 h2
    have ha := hadj i hi
    refine ⟨ha.1, ?_⟩
    rcases Finset.mem_insert.mp ha.2 with heq | heE
    · have hmem : v ∈ s(f ⟨i, Nat.lt_of_succ_lt hi⟩, f ⟨i + 1, hi⟩) :=
        heq ▸ Sym2.mem_mk_right u v
      rcases Sym2.mem_iff.mp hmem with hfa | hfb
      · exact False.elim (h1 (congrArg Fin.val (hinj (hfa.symm.trans hkv.symm : f ⟨i, _⟩ = f k))))
      · exact False.elim (h2 (congrArg Fin.val (hinj (hfb.symm.trans hkv.symm : f ⟨i + 1, hi⟩ = f k))))
    · exact heE
  fin_cases k
  · have ha01 : (edgeFinsetToGraph (insert s(u, v) E)).Adj (f 0) (f 1) := hadj 0 (by omega)
    change f 0 = v at hkv
    rw [hkv] at ha01
    have hf1 : f 1 = u := adj_insert_fresh_eq hvf ha01
    have ha12 := hEdgeInE 1 (by omega) (by decide) (by decide)
    have ha23 := hEdgeInE 2 (by omega) (by decide) (by decide)
    apply huX
    rw [Xset, Finset.mem_filter, ← hf1]
    exact ⟨(adj_mem_verts ha12).1, f 2, f 3, fun h => absurd (hinj h) (by decide),
      fun h => absurd (hinj h) (by decide), fun h => absurd (hinj h) (by decide), ha12, ha23⟩
  · have ha10 : (edgeFinsetToGraph (insert s(u, v) E)).Adj (f 1) (f 0) := (hadj 0 (by omega)).symm
    have ha12 : (edgeFinsetToGraph (insert s(u, v) E)).Adj (f 1) (f 2) := hadj 1 (by omega)
    change f 1 = v at hkv
    rw [hkv] at ha10 ha12
    have hf0 : f 0 = u := adj_insert_fresh_eq hvf ha10
    have hf2 : f 2 = u := adj_insert_fresh_eq hvf ha12
    exact absurd (hinj (hf0.trans hf2.symm)) (by decide)
  · have ha21 : (edgeFinsetToGraph (insert s(u, v) E)).Adj (f 2) (f 1) := (hadj 1 (by omega)).symm
    have ha23 : (edgeFinsetToGraph (insert s(u, v) E)).Adj (f 2) (f 3) := hadj 2 (by omega)
    change f 2 = v at hkv
    rw [hkv] at ha21 ha23
    have hf1 : f 1 = u := adj_insert_fresh_eq hvf ha21
    have hf3 : f 3 = u := adj_insert_fresh_eq hvf ha23
    exact absurd (hinj (hf1.trans hf3.symm)) (by decide)
  · have ha32 : (edgeFinsetToGraph (insert s(u, v) E)).Adj (f 3) (f 2) := (hadj 2 (by omega)).symm
    change f 3 = v at hkv
    rw [hkv] at ha32
    have hf2 : f 2 = u := adj_insert_fresh_eq hvf ha32
    have ha12 := hEdgeInE 1 (by omega) (by decide) (by decide)
    have ha01 := hEdgeInE 0 (by omega) (by decide) (by decide)
    apply huX
    rw [Xset, Finset.mem_filter, ← hf2]
    exact ⟨(adj_mem_verts ha12).2, f 1, f 0, fun h => absurd (hinj h) (by decide),
      fun h => absurd (hinj h) (by decide), fun h => absurd (hinj h) (by decide), ha12.symm, ha01.symm⟩

lemma path_edge_lower_bound {R' B' : Finset (Sym2 ℕ)} {n : ℕ} (hn : 4 ≤ n)
    (hvR : IsValidEdges R') (hfR : IsF4Free R')
    (hB : HasPath (edgeFinsetToGraph B') n)
    (hforce : ∀ e ∈ B', ¬ IsF4Free (insert e R')) :
    n - 1 ≤ B'.card ∧ 2 * n ≤ 5 * R'.card := by
  rcases hB with ⟨f, hinj, hadj⟩
  set I := Finset.range (n - 1)
  have hB_card : n - 1 ≤ B'.card := by
    rw [← Finset.card_range (n - 1)]
    refine Finset.card_le_card_of_injOn
      (fun i => if hi : i + 1 < n then s(f ⟨i, Nat.lt_of_succ_lt hi⟩, f ⟨i + 1, hi⟩) else s(0, 0))
      ?_ ?_
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_range] at hi
      have hi1 : i + 1 < n := by omega
      simp only [hi1, ↓reduceDIte]
      exact (hadj i hi1).2
    · intro i hi j hj heq
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      have hi1 : i + 1 < n := by omega
      have hj1 : j + 1 < n := by omega
      simp only [hi1, hj1, ↓reduceDIte] at heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact congrArg Fin.val (hinj h1)
      · have h1' : i = j + 1 := congrArg Fin.val (hinj h1)
        have h2' : i + 1 = j := congrArg Fin.val (hinj h2)
        omega
  set V := verts R'
  set X := Xset R'
  set Y := V \ X
  have hXV : X ⊆ V := Finset.filter_subset _ _
  set IX := I.filter (fun i =>
    ∃ hi : i + 1 < n, f ⟨i, Nat.lt_of_succ_lt hi⟩ ∈ X ∨ f ⟨i + 1, hi⟩ ∈ X)
  set IY := I \ IX
  have hI_split : I.card = IX.card + IY.card := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
      (fun i => ∃ hi : i + 1 < n, f ⟨i, Nat.lt_of_succ_lt hi⟩ ∈ X ∨ f ⟨i + 1, hi⟩ ∈ X) I)
    change IY.card + IX.card = I.card at this
    omega
  set SX := (Finset.range n).filter (fun k => ∃ hk : k < n, f ⟨k, hk⟩ ∈ X)
  have hSX_card : SX.card ≤ X.card := by
    refine Finset.card_le_card_of_injOn (fun k => if hk : k < n then f ⟨k, hk⟩ else 0) ?_ ?_
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      rcases hk with ⟨hk1, _, hfx⟩
      simpa [hk1] using hfx
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      simp only [hk₁.1, ↓reduceDIte, hk₂.1] at heq
      exact congrArg Fin.val (hinj heq)
  have hIX_card : IX.card ≤ 2 * X.card := by
    have hsub : IX ⊆ SX ∪ SX.image (fun k => k - 1) := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rcases hi with ⟨hi1, hi2, hfx | hfx1⟩
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hfx⟩)
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i + 1, ?_, by omega⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi2, hi2, hfx1⟩
    calc IX.card ≤ (SX ∪ SX.image (fun k => k - 1)).card := Finset.card_le_card hsub
      _ ≤ SX.card + (SX.image (fun k => k - 1)).card := Finset.card_union_le _ _
      _ ≤ SX.card + SX.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ 2 * X.card := by omega
  have hIY_ends : ∀ i ∈ IY, ∃ hi : i + 1 < n,
      f ⟨i, Nat.lt_of_succ_lt hi⟩ ∈ Y ∧ f ⟨i + 1, hi⟩ ∈ Y := by
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at hi
    rcases hi with ⟨hi_lt, hnot⟩
    have hi1 : i + 1 < n := by omega
    have hniX : f ⟨i, Nat.lt_of_succ_lt hi1⟩ ∉ X := fun hc => hnot ⟨hi_lt, hi1, Or.inl hc⟩
    have hni1X : f ⟨i + 1, hi1⟩ ∉ X := fun hc => hnot ⟨hi_lt, hi1, Or.inr hc⟩
    have ha := hadj i hi1
    have hf1 : f ⟨i + 1, hi1⟩ ∈ V :=
      mem_verts_of_forceable_aux hfR (hforce _ ha.2) hniX
    have hf0 : f ⟨i, Nat.lt_of_succ_lt hi1⟩ ∈ V := by
      have heq : s(f ⟨i + 1, hi1⟩, f ⟨i, Nat.lt_of_succ_lt hi1⟩) =
          s(f ⟨i, Nat.lt_of_succ_lt hi1⟩, f ⟨i + 1, hi1⟩) := Sym2.eq_swap
      exact mem_verts_of_forceable_aux hfR (by rw [heq]; exact hforce _ ha.2) hni1X
    exact ⟨hi1, Finset.mem_sdiff.mpr ⟨hf0, hniX⟩, Finset.mem_sdiff.mpr ⟨hf1, hni1X⟩⟩
  set SY := (Finset.range n).filter (fun k => ∃ hk : k < n, f ⟨k, hk⟩ ∈ Y)
  have hSY_card : SY.card ≤ Y.card := by
    refine Finset.card_le_card_of_injOn (fun k => if hk : k < n then f ⟨k, hk⟩ else 0) ?_ ?_
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      rcases hk with ⟨hk1, _, hfy⟩
      simpa [hk1] using hfy
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      simp only [hk₁.1, ↓reduceDIte, hk₂.1] at heq
      exact congrArg Fin.val (hinj heq)
  have hIY_bound : IY.card + 1 ≤ Y.card := by
    by_cases hIY : IY = ∅
    · rw [hIY, Finset.card_empty]
      have hX_ne : X.Nonempty := by
        by_contra hXe
        rw [Finset.not_nonempty_iff_eq_empty] at hXe
        have hIX_e : IX = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          rintro i hi
          rw [Finset.mem_filter] at hi
          rcases hi with ⟨_, _, hfx | hfx⟩ <;> simp [hXe] at hfx
        have hI_card : I.card = n - 1 := Finset.card_range (n - 1)
        rw [hIX_e, hIY, Finset.card_empty] at hI_split
        omega
      rcases hX_ne with ⟨x, hx⟩
      rw [show X = Xset R' from rfl, Xset, Finset.mem_filter] at hx
      rcases hx with ⟨_, y, z, hxy, hyz, hxz, exy, eyz⟩
      have hyV : y ∈ V := (adj_mem_verts exy).2
      have hy_ge2 : 2 ≤ deg R' y := by
        have hx_m : x ∈ V.filter (fun u => (edgeFinsetToGraph R').Adj y u) :=
          Finset.mem_filter.mpr ⟨(adj_mem_verts exy).1, exy.symm⟩
        have hz_m : z ∈ V.filter (fun u => (edgeFinsetToGraph R').Adj y u) :=
          Finset.mem_filter.mpr ⟨(adj_mem_verts eyz).2, eyz⟩
        have hcard := Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨hx_m, Finset.singleton_subset_iff.mpr hz_m⟩)
        rwa [Finset.card_pair hxz] at hcard
      have hy_notX : y ∉ X := fun hyX => by
        have := deg_eq_one_of_mem_X hvR hfR hyX
        omega
      exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hyV, hy_notX⟩⟩)
    · rcases Finset.nonempty_iff_ne_empty.mpr hIY with hne
      let i₀ := IY.min' hne
      have hi₀_mem : i₀ ∈ IY := Finset.min'_mem IY hne
      have hi₀_SY : i₀ ∈ SY := by
        rcases hIY_ends i₀ hi₀_mem with ⟨hi1, hy0, _⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hy0⟩
      have himg_SY : IY.image (· + 1) ⊆ SY := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
        rcases hIY_ends i hi with ⟨hi1, _, hy1⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi1, hi1, hy1⟩
      have hdisj : i₀ ∉ IY.image (· + 1) := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨i, hi, heq⟩
        have hle : i₀ ≤ i := Finset.min'_le IY i hi
        omega
      have hcard_ins : (insert i₀ (IY.image (· + 1))).card = IY.card + 1 := by
        rw [Finset.card_insert_of_notMem hdisj, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
      rw [← hcard_ins]
      exact (Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hi₀_SY, himg_SY⟩)).trans hSY_card
  have hVY : V.card = X.card + Y.card := by
    rw [← Finset.card_sdiff_add_card_eq_card hXV, add_comm]
  have hI_card : I.card = n - 1 := Finset.card_range (n - 1)
  have hbound := bound_verts_plus_X hvR hfR
  dsimp only [V, X] at *
  omega

theorem lower_bound : ∀ n t : ℕ, 4 ≤ n → BuilderWinsIn 4 n ∅ ∅ t →
    Nat.ceil ((7 * (n : ℚ)) / 5) - 1 ≤ t := by
  intro n t hn hw
  have hfree0 : IsF4Free ∅ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨f, _, hadj⟩
      have h0 : 0 + 1 < 4 := by omega
      have hm := (hadj 0 h0).2
      simp at hm
    · intro w p hp
      cases p with
      | nil => exact absurd rfl hp.ne_nil
      | cons hadj _ =>
        have hm := hadj.2
        simp at hm
  rcases builderWinsIn_blocking t n ∅ ∅ (fun _ h => by simp at h)
      (fun _ h => by simp at h) (Finset.disjoint_empty_left ∅) hfree0
      (fun _ h => by simp at h) hw with
    ⟨R', B', _, _, hvR', _, _, hfR', hB', hfo', hcard⟩
  rcases path_edge_lower_bound hn hvR' hfR' hB' hfo' with ⟨hB_le, hR_le⟩
  have hcard0 : R'.card + B'.card ≤ t := by simpa using hcard
  have h5t : 7 * n - 5 ≤ 5 * t := by omega
  have hceil : Nat.ceil ((7 * (n : ℚ)) / 5) = (7 * n + 4) / 5 := by
    rw [Nat.ceil_eq_iff (by omega)]
    have h1 : 5 * ((7 * n + 4) / 5) < 7 * n + 5 := by omega
    have h2 : 7 * n ≤ 5 * ((7 * n + 4) / 5) := by omega
    have hpos : 1 ≤ (7 * n + 4) / 5 := by omega
    have h1q : (5 : ℚ) * ((7 * n + 4) / 5 : ℕ) < 7 * (n : ℚ) + 5 := by exact_mod_cast h1
    have h2q : 7 * (n : ℚ) ≤ (5 : ℚ) * ((7 * n + 4) / 5 : ℕ) := by exact_mod_cast h2
    constructor
    · rw [Nat.cast_sub hpos]
      linarith
    · linarith
  rw [hceil]
  omega

end OMA.P_arxiv_2310_09377.Lower


namespace OMA.P_arxiv_2310_09377.Upper

open OMA.S_arxiv_2310_09377 SimpleGraph
open Classical

def supp (R B : Finset (Sym2 ℕ)) : Finset ℕ :=
  (R ∪ B).biUnion Sym2.toFinset

def fresh (R B : Finset (Sym2 ℕ)) : ℕ :=
  (supp R B).sup id + 1

lemma fresh_add_notMem_supp (R B : Finset (Sym2 ℕ)) (k : ℕ) :
    fresh R B + k ∉ supp R B := by
  intro hm
  have hle : fresh R B + k ≤ (supp R B).sup id := Finset.le_sup (f := id) hm
  simp only [fresh] at hle
  omega

lemma edge_fresh_props {R B : Finset (Sym2 ℕ)} {u v : ℕ}
    (huv : u ≠ v) (hv : v ∉ supp R B) :
    ¬ s(u, v).IsDiag ∧ s(u, v) ∉ R ∧ s(u, v) ∉ B := by
  refine ⟨Sym2.mk_isDiag_iff.not.mpr huv, ?_, ?_⟩
  · intro hm
    exact hv (Finset.mem_biUnion.mpr ⟨s(u, v), Finset.mem_union_left B hm,
      Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v)⟩)
  · intro hm
    exact hv (Finset.mem_biUnion.mpr ⟨s(u, v), Finset.mem_union_right R hm,
      Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v)⟩)

lemma mem_supp_of_mem_R {R B : Finset (Sym2 ℕ)} {e : Sym2 ℕ} (he : e ∈ R) {v : ℕ}
    (hv : v ∈ e) : v ∈ supp R B :=
  Finset.mem_biUnion.mpr ⟨e, Finset.mem_union_left B he, Sym2.mem_toFinset.mpr hv⟩

lemma mem_supp_of_mem_B {R B : Finset (Sym2 ℕ)} {e : Sym2 ℕ} (he : e ∈ B) {v : ℕ}
    (hv : v ∈ e) : v ∈ supp R B :=
  Finset.mem_biUnion.mpr ⟨e, Finset.mem_union_right R he, Sym2.mem_toFinset.mpr hv⟩

lemma builderWinsIn_mono :
    ∀ {k n : ℕ} {R B : Finset (Sym2 ℕ)} {t₁ t₂ : ℕ},
      t₁ ≤ t₂ → BuilderWinsIn k n R B t₁ → BuilderWinsIn k n R B t₂
  | _, _, _, _, 0, 0, _, h => h
  | _, _, _, _, 0, _ + 1, _, h => by
    rcases h with hr | hb
    · exact Or.inl hr
    · exact Or.inr (Or.inl hb)
  | _, _, _, _, _ + 1, 0, hle, _ => by omega
  | _, _, _, _, _ + 1, _ + 1, hle, h => by
    rcases h with hr | hb | ⟨e, hnd, heR, heB, hwR, hwB⟩
    · exact Or.inl hr
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr ⟨e, hnd, heR, heB,
        builderWinsIn_mono (Nat.le_of_succ_le_succ hle) hwR,
        builderWinsIn_mono (Nat.le_of_succ_le_succ hle) hwB⟩)

lemma win_of_red4 {n : ℕ} {R B : Finset (Sym2 ℕ)} {t : ℕ}
    (h : HasPath (edgeFinsetToGraph R) 4) : BuilderWinsIn 4 n R B t := by
  cases t with
  | zero => exact Or.inl h
  | succ _ => exact Or.inl h

lemma win_of_blueN {n : ℕ} {R B : Finset (Sym2 ℕ)} {t : ℕ}
    (h : HasPath (edgeFinsetToGraph B) n) : BuilderWinsIn 4 n R B t := by
  cases t with
  | zero => exact Or.inr h
  | succ _ => exact Or.inr (Or.inl h)

def Forces (n bound : ℕ) (Post : Finset (Sym2 ℕ) → Finset (Sym2 ℕ) → Prop)
    (R B : Finset (Sym2 ℕ)) : Prop :=
  (∀ R' B', Post R' B' → BuilderWinsIn 4 n R' B' (bound - (R'.card + B'.card))) →
  BuilderWinsIn 4 n R B (bound - (R.card + B.card))

lemma Forces.pure {n bound : ℕ} {P : Finset (Sym2 ℕ) → Finset (Sym2 ℕ) → Prop}
    {R B : Finset (Sym2 ℕ)} (hp : P R B) : Forces n bound P R B :=
  fun k => k R B hp

lemma Forces.bind {n bound : ℕ} {P Q : Finset (Sym2 ℕ) → Finset (Sym2 ℕ) → Prop}
    {R B : Finset (Sym2 ℕ)} (h1 : Forces n bound P R B)
    (h2 : ∀ R' B', P R' B' → Forces n bound Q R' B') : Forces n bound Q R B :=
  fun k => h1 fun R' B' hp => h2 R' B' hp k

lemma Forces.mono {n bound : ℕ} {P Q : Finset (Sym2 ℕ) → Finset (Sym2 ℕ) → Prop}
    {R B : Finset (Sym2 ℕ)} (h : ∀ R' B', P R' B' → Q R' B')
    (h1 : Forces n bound P R B) : Forces n bound Q R B :=
  fun k => h1 fun R' B' hp => k R' B' (h R' B' hp)

lemma Forces.winR {n bound : ℕ} {P : Finset (Sym2 ℕ) → Finset (Sym2 ℕ) → Prop}
    {R B : Finset (Sym2 ℕ)} (h : HasPath (edgeFinsetToGraph R) 4) : Forces n bound P R B :=
  fun _ => win_of_red4 h

lemma Forces.winB {n bound : ℕ} {P : Finset (Sym2 ℕ) → Finset (Sym2 ℕ) → Prop}
    {R B : Finset (Sym2 ℕ)} (h : HasPath (edgeFinsetToGraph B) n) : Forces n bound P R B :=
  fun _ => win_of_blueN h

lemma Forces.step {n bound : ℕ} {P : Finset (Sym2 ℕ) → Finset (Sym2 ℕ) → Prop}
    {R B : Finset (Sym2 ℕ)} {e : Sym2 ℕ}
    (hnd : ¬ e.IsDiag) (heR : e ∉ R) (heB : e ∉ B) (hlt : R.card + B.card < bound)
    (hR : Forces n bound P (insert e R) B)
    (hB : Forces n bound P R (insert e B)) : Forces n bound P R B := by
  intro k
  have hdiff : bound - (R.card + B.card) = bound - (R.card + B.card + 1) + 1 := by omega
  rw [hdiff]
  refine Or.inr (Or.inr ⟨e, hnd, heR, heB, ?_, ?_⟩)
  · have hR' := hR k
    have hc : (insert e R).card + B.card = R.card + B.card + 1 := by
      rw [Finset.card_insert_of_notMem heR]; omega
    rwa [hc] at hR'
  · have hB' := hB k
    have hc : R.card + (insert e B).card = R.card + B.card + 1 := by
      rw [Finset.card_insert_of_notMem heB]; omega
    rwa [hc] at hB'

lemma hasPath4_of_vertices {E : Finset (Sym2 ℕ)} {a b c d : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : s(a, b) ∈ E) (e2 : s(b, c) ∈ E) (e3 : s(c, d) ∈ E) :
    HasPath (edgeFinsetToGraph E) 4 := by
  let f : Fin 4 → ℕ := ![a, b, c, d]
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first | exact absurd hij hab | exact absurd hij hac | exact absurd hij had |
      exact absurd hij hbc | exact absurd hij hbd | exact absurd hij hcd |
      exact absurd hij hab.symm | exact absurd hij hac.symm | exact absurd hij had.symm |
      exact absurd hij hbc.symm | exact absurd hij hbd.symm | exact absurd hij hcd.symm
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact ⟨hab, e1⟩
    · exact ⟨hbc, e2⟩
    · exact ⟨hcd, e3⟩

lemma Forces.forceBlue2End {n bound : ℕ} {P : Finset (Sym2 ℕ) → Finset (Sym2 ℕ) → Prop}
    {R B : Finset (Sym2 ℕ)} {u v a b : ℕ}
    (huv : u ≠ v) (heR : s(u, v) ∉ R) (heB : s(u, v) ∉ B) (hlt : R.card + B.card < bound)
    (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) (hab : a ≠ b)
    (hr1 : s(u, a) ∈ R) (hr2 : s(a, b) ∈ R)
    (hB : Forces n bound P R (insert s(u, v) B)) : Forces n bound P R B :=
  Forces.step (Sym2.mk_isDiag_iff.not.mpr huv) heR heB hlt
    (Forces.winR (hasPath4_of_vertices huv.symm hav.symm hbv.symm hau.symm hbu.symm hab
      (by rw [show s(v, u) = s(u, v) from Sym2.eq_swap]; exact Finset.mem_insert_self s(u, v) R)
      (Finset.mem_insert_of_mem hr1) (Finset.mem_insert_of_mem hr2)))
    hB

lemma Forces.forceBlue1Ends {n bound : ℕ} {P : Finset (Sym2 ℕ) → Finset (Sym2 ℕ) → Prop}
    {R B : Finset (Sym2 ℕ)} {u v a b : ℕ}
    (huv : u ≠ v) (heR : s(u, v) ∉ R) (heB : s(u, v) ∉ B) (hlt : R.card + B.card < bound)
    (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) (hab : a ≠ b)
    (hr1 : s(a, u) ∈ R) (hr2 : s(v, b) ∈ R)
    (hB : Forces n bound P R (insert s(u, v) B)) : Forces n bound P R B :=
  Forces.step (Sym2.mk_isDiag_iff.not.mpr huv) heR heB hlt
    (Forces.winR (hasPath4_of_vertices hau hav hab huv hbu.symm hbv.symm
      (Finset.mem_insert_of_mem hr1)
      (Finset.mem_insert_self s(u, v) R)
      (Finset.mem_insert_of_mem hr2)))
    hB

def pathEdges : List ℕ → Finset (Sym2 ℕ)
  | [] => ∅
  | [_] => ∅
  | u :: v :: t => insert s(u, v) (pathEdges (v :: t))

lemma pathEdges_card_le : ∀ (L : List ℕ), (pathEdges L).card ≤ L.length - 1
  | [] => by simp [pathEdges]
  | [_] => by simp [pathEdges]
  | u :: v :: t => by
    simp only [pathEdges, List.length_cons]
    have ih := pathEdges_card_le (v :: t)
    simp only [List.length_cons] at ih
    exact Finset.card_insert_le _ _ |>.trans (by omega)

lemma mem_pathEdges_mem {L : List ℕ} {e : Sym2 ℕ} (he : e ∈ pathEdges L) {x : ℕ}
    (hx : x ∈ e) : x ∈ L := by
  induction L with
  | nil => simp [pathEdges] at he
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdges] at he
    | cons b t2 =>
      simp only [pathEdges, Finset.mem_insert] at he
      rcases he with rfl | ht
      · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
      · exact List.mem_cons_of_mem a (ih ht)

lemma pathEdges_reverse : ∀ (L : List ℕ), pathEdges L.reverse = pathEdges L := by
  intro L
  suffices h : ∀ (L : List ℕ) (x : ℕ), pathEdges (L ++ [x]) =
      match L.getLast? with
      | none => ∅
      | some w => insert s(w, x) (pathEdges L) by
    induction L with
    | nil => rfl
    | cons a t ih =>
      cases t with
      | nil => simp [pathEdges]
      | cons b t2 =>
        rw [List.reverse_cons, h (b :: t2).reverse a]
        have hlast : (b :: t2).reverse.getLast? = some b := by
          rw [List.getLast?_reverse]; rfl
        rw [hlast, ih]
        simp [pathEdges, Sym2.eq_swap]
  intro L x
  induction L with
  | nil => simp [pathEdges]
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdges]
    | cons b t2 =>
      simp only [List.cons_append, pathEdges, List.getLast?_cons_cons] at ih ⊢
      rw [ih]
      cases hgl : (b :: t2).getLast? with
      | none => simp [List.getLast?_eq_none_iff] at hgl
      | some w => exact Finset.insert_comm _ _ _

lemma pathEdges_append :
    ∀ (L₁ L₂ : List ℕ) (h1 : L₁ ≠ []) (h2 : L₂ ≠ []),
      pathEdges (L₁ ++ L₂) = insert s(L₁.getLast h1, L₂.head h2) (pathEdges L₁ ∪ pathEdges L₂)
  | [], _, h1, _ => absurd rfl h1
  | [a], b :: t2, _, _ => by simp [pathEdges]
  | a :: c :: t1, L₂, _, h2 => by
    have ih := pathEdges_append (c :: t1) L₂ (List.cons_ne_nil _ _) h2
    simp only [List.cons_append, pathEdges] at ih ⊢
    rw [ih]
    have hgl : (a :: c :: t1).getLast (List.cons_ne_nil _ _) =
        (c :: t1).getLast (List.cons_ne_nil _ _) := rfl
    rw [hgl, Finset.insert_union, Finset.insert_comm]

lemma mem_pathEdges_get : ∀ (L : List ℕ) (i : ℕ) (hi1 : i < L.length) (hi2 : i + 1 < L.length),
    s(L[i]'hi1, L[i + 1]'hi2) ∈ pathEdges L
  | [], _, hi1, _ => by simp at hi1
  | [_], _, _, hi2 => by simp at hi2
  | _ :: b :: t2, 0, _, _ => by simp [pathEdges]
  | _ :: b :: t2, k + 1, hi1, hi2 => by
    simp only [pathEdges, Finset.mem_insert]
    exact Or.inr (mem_pathEdges_get (b :: t2) k (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2))

lemma hasPath_of_list {B : Finset (Sym2 ℕ)} {n : ℕ} (L : List ℕ) (hnd : L.Nodup)
    (hle : n ≤ L.length) (hsub : pathEdges L ⊆ B) : HasPath (edgeFinsetToGraph B) n := by
  let f : Fin n → ℕ := fun i => L[i.val]'(by omega)
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (congrArg (Fin.val : Fin L.length → ℕ) ((List.Nodup.get_inj_iff hnd).mp hij))
  · intro i hi
    have hi1 : i < L.length := by omega
    have hi2 : i + 1 < L.length := by omega
    have hne : L[i]'hi1 ≠ L[i + 1]'hi2 := fun heq => by
      have hidx := congrArg Fin.val (hnd.get_inj_iff.mp heq)
      dsimp at hidx
      omega
    exact ⟨hne, hsub (mem_pathEdges_get L i hi1 hi2)⟩

lemma win_n4 : BuilderWinsIn 4 4 ∅ ∅ 5 := by
  have h01 : s(0, 1) ∉ (∅ : Finset (Sym2 ℕ)) := by simp
  have hf : Forces 4 5 (fun _ B => HasPath (edgeFinsetToGraph B) 4) ∅ ∅ := by
    refine Forces.step (e := s(0, 1)) (by decide) h01 h01 (by simp) ?_ ?_
    · refine Forces.step (e := s(0, 2)) (by decide) (by simp) (by simp) (by simp) ?_ ?_
      · refine Forces.forceBlue2End (u := 1) (v := 3) (a := 0) (b := 2)
          (by decide) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by simp) (by simp) ?_
        refine Forces.forceBlue2End (u := 1) (v := 4) (a := 0) (b := 2)
          (by decide) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by simp) (by simp) ?_
        refine Forces.forceBlue2End (u := 2) (v := 3) (a := 0) (b := 1)
          (by decide) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by simp) (by simp) ?_
        exact Forces.winB (hasPath_of_list [4, 1, 3, 2] (by decide) (by decide)
          (by intro e he; simp [pathEdges] at he ⊢; rcases he with rfl | rfl | rfl <;> simp [Sym2.eq_swap]))
      · refine Forces.step (e := s(0, 3)) (by decide) (by simp) (by simp) (by simp) ?_ ?_
        · refine Forces.forceBlue2End (u := 1) (v := 2) (a := 0) (b := 3)
            (by decide) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by simp) (by simp) ?_
          refine Forces.forceBlue2End (u := 1) (v := 4) (a := 0) (b := 3)
            (by decide) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by simp) (by simp) ?_
          exact Forces.winB (hasPath_of_list [4, 1, 2, 0] (by decide) (by decide)
            (by intro e he; simp [pathEdges] at he ⊢; rcases he with rfl | rfl | rfl <;> simp [Sym2.eq_swap]))
        · refine Forces.step (e := s(1, 2)) (by decide) (by simp) (by simp) (by simp) ?_ ?_
          · refine Forces.forceBlue2End (u := 2) (v := 4) (a := 1) (b := 0)
              (by decide) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by simp) (by simp) ?_
            exact Forces.winB (hasPath_of_list [4, 2, 0, 3] (by decide) (by decide)
              (by intro e he; simp [pathEdges] at he ⊢; rcases he with rfl | rfl | rfl <;> simp [Sym2.eq_swap]))
          · exact Forces.winB (hasPath_of_list [1, 2, 0, 3] (by decide) (by decide)
              (by intro e he; simp [pathEdges] at he ⊢; rcases he with rfl | rfl | rfl <;> simp [Sym2.eq_swap]))
    · refine Forces.step (e := s(0, 2)) (by decide) (by simp) (by simp) (by simp) ?_ ?_
      · refine Forces.step (e := s(0, 3)) (by decide) (by simp) (by simp) (by simp) ?_ ?_
        · refine Forces.forceBlue2End (u := 2) (v := 1) (a := 0) (b := 3)
            (by decide) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by simp) (by simp) ?_
          refine Forces.forceBlue2End (u := 2) (v := 4) (a := 0) (b := 3)
            (by decide) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by simp) (by simp) ?_
          exact Forces.winB (hasPath_of_list [4, 2, 1, 0] (by decide) (by decide)
            (by intro e he; simp [pathEdges] at he ⊢; rcases he with rfl | rfl | rfl <;> simp [Sym2.eq_swap]))
        · refine Forces.step (e := s(1, 2)) (by decide) (by simp) (by simp) (by simp) ?_ ?_
          · refine Forces.forceBlue2End (u := 1) (v := 4) (a := 2) (b := 0)
              (by decide) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by simp) (by simp) ?_
            exact Forces.winB (hasPath_of_list [4, 1, 0, 3] (by decide) (by decide)
              (by intro e he; simp [pathEdges] at he ⊢; rcases he with rfl | rfl | rfl <;> simp [Sym2.eq_swap]))
          · exact Forces.winB (hasPath_of_list [2, 1, 0, 3] (by decide) (by decide)
              (by intro e he; simp [pathEdges] at he ⊢; rcases he with rfl | rfl | rfl <;> simp [Sym2.eq_swap]))
      · refine Forces.step (e := s(1, 3)) (by decide) (by simp) (by simp) (by simp) ?_ ?_
        · refine Forces.step (e := s(1, 4)) (by decide) (by simp) (by simp) (by simp) ?_ ?_
          · refine Forces.forceBlue2End (u := 3) (v := 2) (a := 1) (b := 4)
              (by decide) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by simp) (by simp) ?_
            exact Forces.winB (hasPath_of_list [3, 2, 0, 1] (by decide) (by decide)
              (by intro e he; simp [pathEdges] at he ⊢; rcases he with rfl | rfl | rfl <;> simp [Sym2.eq_swap]))
          · exact Forces.winB (hasPath_of_list [4, 1, 0, 2] (by decide) (by decide)
              (by intro e he; simp [pathEdges] at he ⊢; rcases he with rfl | rfl | rfl <;> simp [Sym2.eq_swap]))
        · exact Forces.winB (hasPath_of_list [3, 1, 0, 2] (by decide) (by decide)
            (by intro e he; simp [pathEdges] at he ⊢; rcases he with rfl | rfl | rfl <;> simp [Sym2.eq_swap]))
  exact hf fun _ _ hb => win_of_blueN hb

def ceil25 (k : ℕ) : ℕ := (2 * k + 4) / 5

lemma ceil25_add_of_dvd {a b : ℕ} (h : 5 ∣ a ∨ 5 ∣ b) :
    ceil25 (a + b) = ceil25 a + ceil25 b := by
  rcases h with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> simp only [ceil25] <;> omega

lemma ceil25_mono {a b : ℕ} (h : a ≤ b) : ceil25 a ≤ ceil25 b := by
  simp only [ceil25]; omega

lemma ceil25_zero : ceil25 0 = 0 := by decide

lemma ceil25_five : ceil25 5 = 2 := by decide

lemma bound_eq_sub_add_ceil25 {n : ℕ} (hn : 1 ≤ n) :
    (7 * n + 4) / 5 - 1 = n - 1 + ceil25 n := by
  simp only [ceil25]; omega

def vertsOf (E : Finset (Sym2 ℕ)) : Finset ℕ :=
  E.biUnion Sym2.toFinset

lemma mem_vertsOf {E : Finset (Sym2 ℕ)} {e : Sym2 ℕ} (he : e ∈ E) {v : ℕ} (hv : v ∈ e) :
    v ∈ vertsOf E :=
  Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hv⟩

lemma vertsOf_union (E₁ E₂ : Finset (Sym2 ℕ)) :
    vertsOf (E₁ ∪ E₂) = vertsOf E₁ ∪ vertsOf E₂ := by
  ext v; simp only [vertsOf, Finset.mem_biUnion, Finset.mem_union]; constructor
  · rintro ⟨e, h1 | h2, hv⟩ <;> [left; right] <;> exact ⟨e, ‹_›, hv⟩
  · rintro (⟨e, he, hv⟩ | ⟨e, he, hv⟩) <;> exact ⟨e, by simp [he], hv⟩

lemma vertsOf_insert (e : Sym2 ℕ) (E : Finset (Sym2 ℕ)) :
    vertsOf (insert e E) = e.toFinset ∪ vertsOf E := by
  rw [vertsOf, vertsOf, Finset.biUnion_insert]

lemma vertsOf_pathEdges (L : List ℕ) : vertsOf (pathEdges L) ⊆ L.toFinset := by
  intro x hx
  rw [vertsOf, Finset.mem_biUnion] at hx
  rcases hx with ⟨e, he, hxe⟩
  exact List.mem_toFinset.mpr (mem_pathEdges_mem he (Sym2.mem_toFinset.mp hxe))

lemma head!_eq_head {L : List ℕ} (hne : L ≠ []) : L.head! = L.head hne := by
  cases L with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

lemma getLast!_eq_getLast {L : List ℕ} (hne : L ≠ []) : L.getLast! = L.getLast hne := by
  cases L with
  | nil => exact absurd rfl hne
  | cons a t => simp [List.getLast!]

lemma head!_mem_of_ne_nil {L : List ℕ} (hne : L ≠ []) : L.head! ∈ L := by
  rw [head!_eq_head hne]; exact List.head_mem hne

lemma getLast!_mem_of_ne_nil {L : List ℕ} (hne : L ≠ []) : L.getLast! ∈ L := by
  rw [getLast!_eq_getLast hne]; exact List.getLast_mem hne

lemma reverse_head!_eq_getLast! {L : List ℕ} (hne : L ≠ []) : L.reverse.head! = L.getLast! := by
  rw [head!_eq_head (List.reverse_ne_nil_iff.mpr hne), getLast!_eq_getLast hne, List.head_reverse]

lemma reverse_getLast!_eq_head! {L : List ℕ} (hne : L ≠ []) : L.reverse.getLast! = L.head! := by
  rw [getLast!_eq_getLast (List.reverse_ne_nil_iff.mpr hne), head!_eq_head hne, List.getLast_reverse]

lemma head!_ne_getLast!_of_nodup {L : List ℕ} (hnd : L.Nodup) (hle : 2 ≤ L.length) :
    L.head! ≠ L.getLast! := by
  cases L with
  | nil => simp at hle
  | cons a t =>
    cases t with
    | nil => simp at hle
    | cons b t2 =>
      rw [head!_eq_head (List.cons_ne_nil _ _), getLast!_eq_getLast (List.cons_ne_nil _ _)]
      simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b t2)]
      have hmem : (b :: t2).getLast (List.cons_ne_nil b t2) ∈ b :: t2 :=
        List.getLast_mem (List.cons_ne_nil b t2)
      rw [List.nodup_cons] at hnd
      intro heq
      rw [heq] at hnd
      exact hnd.1 hmem

lemma pathEdges_append_bang {L₁ L₂ : List ℕ} (h1 : L₁ ≠ []) (h2 : L₂ ≠ []) :
    pathEdges (L₁ ++ L₂) = insert s(L₁.getLast!, L₂.head!) (pathEdges L₁ ∪ pathEdges L₂) := by
  rw [getLast!_eq_getLast h1, head!_eq_head h2]
  exact pathEdges_append L₁ L₂ h1 h2

lemma append_head! {L₁ L₂ : List ℕ} (h1 : L₁ ≠ []) : (L₁ ++ L₂).head! = L₁.head! := by
  cases L₁ with
  | nil => exact absurd rfl h1
  | cons a t => simp

lemma append_getLast! {L₁ L₂ : List ℕ} (h2 : L₂ ≠ []) : (L₁ ++ L₂).getLast! = L₂.getLast! := by
  rw [getLast!_eq_getLast (List.append_ne_nil_of_right_ne_nil L₁ h2), getLast!_eq_getLast h2]
  exact List.getLast_append_right h2

structure G1Data where
  verts : List ℕ
  r1 : ℕ
  r2 : ℕ

structure G2Data where
  bluePath : List ℕ
  u2 : ℕ
  z2 : ℕ

structure GoodData where
  g0 : List ℕ
  g1 : Option G1Data
  g2 : Option G2Data
  limb : Option (Fin 5 → ℕ)
  R0 : Finset (Sym2 ℕ)
  R12 : Finset (Sym2 ℕ)

def GoodData.V0 (s : GoodData) : Finset ℕ := s.g0.toFinset

def GoodData.V1 (s : GoodData) : Finset ℕ := s.g1.elim ∅ (fun d => d.verts.toFinset)

def GoodData.V2 (s : GoodData) : Finset ℕ :=
  s.g2.elim ∅ (fun d => insert d.u2 d.bluePath.toFinset)

def GoodData.VL (s : GoodData) : Finset ℕ :=
  s.limb.elim ∅ (fun x => Finset.univ.image x)

def GoodData.U0 (s : GoodData) : Finset ℕ := s.V0 ∪ vertsOf s.R0

def GoodData.U12 (s : GoodData) : Finset ℕ := s.V1 ∪ s.V2 ∪ vertsOf s.R12

def GoodData.ess (s : GoodData) : ℕ :=
  s.V0.card + s.V1.card + s.V2.card + s.VL.card

def GoodData.B0 (s : GoodData) : Finset (Sym2 ℕ) := pathEdges s.g0

def GoodData.B1 (s : GoodData) : Finset (Sym2 ℕ) :=
  s.g1.elim ∅ (fun d => pathEdges d.verts)

def GoodData.B2 (s : GoodData) : Finset (Sym2 ℕ) :=
  s.g2.elim ∅ (fun d => pathEdges d.bluePath)

def GoodData.BL (s : GoodData) : Finset (Sym2 ℕ) :=
  s.limb.elim ∅ (fun x => {s(x 0, x 1), s(x 1, x 4), s(x 2, x 3)})

def GoodData.RL (s : GoodData) : Finset (Sym2 ℕ) :=
  s.limb.elim ∅ (fun x => {s(x 1, x 2)})

def GoodData.vertsAll (s : GoodData) : Finset ℕ := s.U0 ∪ s.U12 ∪ s.VL

structure GoodInv (R B : Finset (Sym2 ℕ)) (s : GoodData) : Prop where
  g0_nodup : s.g0.Nodup
  g1_inv : ∀ d1, s.g1 = some d1 →
    d1.verts ≠ [] ∧ d1.verts.Nodup ∧ d1.r1 ≠ d1.verts.head! ∧ d1.r2 ≠ d1.verts.getLast! ∧
      s(d1.verts.head!, d1.r1) ∈ s.R12 ∧ s(d1.verts.getLast!, d1.r2) ∈ s.R12
  g2_inv : ∀ d2, s.g2 = some d2 →
    2 ≤ d2.bluePath.length ∧ d2.bluePath.Nodup ∧ d2.u2 ∉ d2.bluePath ∧
      d2.z2 ≠ d2.bluePath.getLast! ∧ d2.z2 ≠ d2.u2 ∧
      s(d2.bluePath.getLast!, d2.u2) ∈ s.R12 ∧ s(d2.u2, d2.z2) ∈ s.R12
  limb_inv : ∀ x, s.limb = some x → Function.Injective x
  no_singleton_g1 : s.g2 = none → ∀ d1, s.g1 = some d1 → 2 ≤ d1.verts.length
  g12_disj : ∀ d1, s.g1 = some d1 → ∀ d2, s.g2 = some d2 →
    s(d1.verts.head!, d2.bluePath.getLast!) ∉ s.R12 ∧
    s(d1.verts.head!, d2.u2) ∉ s.R12 ∧
    s(d1.verts.getLast!, d2.bluePath.getLast!) ∉ s.R12 ∧
    s(d1.verts.getLast!, d2.u2) ∉ s.R12
  disj_0_12 : Disjoint s.U0 s.U12
  disj_0_L : Disjoint s.U0 s.VL
  disj_12_L : Disjoint s.U12 s.VL
  disj_V1_V2 : Disjoint s.V1 s.V2
  R0_valid : ∀ e ∈ s.R0, ¬ e.IsDiag
  R12_valid : ∀ e ∈ s.R12, ¬ e.IsDiag
  R_eq : R = s.R0 ∪ s.R12 ∪ s.RL
  B_eq : B = s.B0 ∪ s.B1 ∪ s.B2 ∪ s.BL
  r0_card : if s.g0 = [] then s.R0 = ∅ else s.R0.card ≤ ceil25 s.g0.length - 1
  r12_card : s.R12.card ≤ ceil25 (s.V1.card + s.V2.card)
  div_cond : 5 ∣ s.V0.card ∨ 5 ∣ (s.V1.card + s.V2.card)

def IsVeryGoodInv (R B : Finset (Sym2 ℕ)) (s : GoodData) : Prop :=
  GoodInv R B s ∧ 5 ∣ s.V0.card ∧ 5 ∣ (s.V1.card + s.V2.card)

lemma supp_subset_vertsAll {R B : Finset (Sym2 ℕ)} {s : GoodData} (h : GoodInv R B s) :
    supp R B ⊆ s.vertsAll := by
  intro v hv
  rw [supp, Finset.mem_biUnion] at hv
  rcases hv with ⟨e, he, hve⟩
  have hve' := Sym2.mem_toFinset.mp hve
  rw [GoodData.vertsAll, Finset.mem_union, Finset.mem_union]
  rcases Finset.mem_union.mp he with heR | heB
  · rw [h.R_eq] at heR
    rcases Finset.mem_union.mp heR with he012 | heL
    · rcases Finset.mem_union.mp he012 with he0 | he12
      · exact Or.inl (Or.inl (Finset.mem_union_right _ (mem_vertsOf he0 hve')))
      · exact Or.inl (Or.inr (Finset.mem_union_right _ (mem_vertsOf he12 hve')))
    · cases hlimb : s.limb with
      | none => simp [GoodData.RL, hlimb] at heL
      | some x =>
        simp only [GoodData.RL, hlimb, Option.elim_some, Finset.mem_singleton] at heL
        subst heL
        rcases Sym2.mem_iff.mp hve' with rfl | rfl
        · exact Or.inr (by simp [GoodData.VL, hlimb])
        · exact Or.inr (by simp [GoodData.VL, hlimb])
  · rw [h.B_eq] at heB
    rcases Finset.mem_union.mp heB with he012 | heL
    · rcases Finset.mem_union.mp he012 with he01 | he2
      · rcases Finset.mem_union.mp he01 with he0 | he1
        · exact Or.inl (Or.inl (Finset.mem_union_left _
            (List.mem_toFinset.mpr (mem_pathEdges_mem he0 hve'))))
        · cases hg1 : s.g1 with
          | none => simp [GoodData.B1, hg1] at he1
          | some d1 =>
            simp only [GoodData.B1, hg1, Option.elim_some] at he1
            exact Or.inl (Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _
              (by simp only [GoodData.V1, hg1, Option.elim_some]; exact List.mem_toFinset.mpr (mem_pathEdges_mem he1 hve')))))
      · cases hg2 : s.g2 with
        | none => simp [GoodData.B2, hg2] at he2
        | some d2 =>
          simp only [GoodData.B2, hg2, Option.elim_some] at he2
          exact Or.inl (Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _
            (by simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (mem_pathEdges_mem he2 hve'))))))
    · cases hlimb : s.limb with
      | none => simp [GoodData.BL, hlimb] at heL
      | some x =>
        simp only [GoodData.BL, hlimb, Option.elim_some, Finset.mem_insert, Finset.mem_singleton] at heL
        rcases heL with rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp hve' with rfl | rfl <;>
          exact Or.inr (by simp [GoodData.VL, hlimb])

lemma GoodInv.V0_card {R B : Finset (Sym2 ℕ)} {s : GoodData} (h : GoodInv R B s) :
    s.V0.card = s.g0.length :=
  List.toFinset_card_of_nodup h.g0_nodup

lemma GoodInv.V1_card {R B : Finset (Sym2 ℕ)} {s : GoodData} (h : GoodInv R B s) :
    s.V1.card = s.g1.elim 0 (fun d => d.verts.length) := by
  cases hg1 : s.g1 with
  | none => simp [GoodData.V1, hg1]
  | some d1 =>
    simp only [GoodData.V1, hg1, Option.elim_some]
    exact List.toFinset_card_of_nodup (h.g1_inv d1 hg1).2.1

lemma GoodInv.V2_card {R B : Finset (Sym2 ℕ)} {s : GoodData} (h : GoodInv R B s) :
    s.V2.card = s.g2.elim 0 (fun d => d.bluePath.length + 1) := by
  cases hg2 : s.g2 with
  | none => simp [GoodData.V2, hg2]
  | some d2 =>
    have hi := h.g2_inv d2 hg2
    simp only [GoodData.V2, hg2, Option.elim_some]
    rw [Finset.card_insert_of_notMem (by simp [hi.2.2.1]), List.toFinset_card_of_nodup hi.2.1]

lemma GoodInv.VL_card {R B : Finset (Sym2 ℕ)} {s : GoodData} (h : GoodInv R B s) :
    s.VL.card = s.limb.elim 0 (fun _ => 5) := by
  cases hl : s.limb with
  | none => simp [GoodData.VL, hl]
  | some x =>
    simp only [GoodData.VL, hl, Option.elim_some]
    rw [Finset.card_image_of_injective _ (h.limb_inv x hl), Finset.card_fin]

lemma GoodInv.R_card_le {R B : Finset (Sym2 ℕ)} {s : GoodData} (h : GoodInv R B s) :
    R.card ≤ ceil25 s.ess := by
  have hsub : R.card ≤ s.R0.card + s.R12.card + s.RL.card := by
    rw [h.R_eq]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hRL : s.RL.card ≤ if s.limb.isSome then 1 else 0 := by
    cases hl : s.limb with
    | none => simp [GoodData.RL, hl]
    | some x => simp [GoodData.RL, hl]
  have hr0 : s.R0.card ≤ ceil25 s.V0.card := by
    have hr := h.r0_card
    by_cases hg0 : s.g0 = []
    · rw [if_pos hg0] at hr; simp [hr]
    · rw [if_neg hg0] at hr; rw [h.V0_card]; omega
  have h012 : s.R0.card + s.R12.card ≤ ceil25 (s.V0.card + (s.V1.card + s.V2.card)) := by
    rw [ceil25_add_of_dvd h.div_cond]
    exact Nat.add_le_add hr0 h.r12_card
  have hVL := h.VL_card
  cases hl : s.limb with
  | none =>
    simp only [hl, Option.elim_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hVL hRL
    rw [GoodData.ess, hVL, add_zero, add_assoc]
    omega
  | some x =>
    simp only [hl, Option.elim_some, Option.isSome_some, ↓reduceIte] at hVL hRL
    have hL5 : ceil25 (s.V0.card + (s.V1.card + s.V2.card) + 5) =
        ceil25 (s.V0.card + (s.V1.card + s.V2.card)) + 2 := by
      rw [ceil25_add_of_dvd (Or.inr (by decide)), ceil25_five]
    rw [GoodData.ess, hVL, add_assoc s.V0.card s.V1.card s.V2.card]
    omega

lemma GoodInv.B_card_le {R B : Finset (Sym2 ℕ)} {s : GoodData} (h : GoodInv R B s) :
    B.card ≤ (s.V0.card - 1) + (s.V1.card - 1) + (s.V2.card - 2) + s.limb.elim 0 (fun _ => 3) := by
  have hsub : B.card ≤ s.B0.card + s.B1.card + s.B2.card + s.BL.card := by
    rw [h.B_eq]
    have c1 := Finset.card_union_le (s.B0 ∪ s.B1 ∪ s.B2) s.BL
    have c2 := Finset.card_union_le (s.B0 ∪ s.B1) s.B2
    have c3 := Finset.card_union_le s.B0 s.B1
    omega
  have hB0 : s.B0.card ≤ s.V0.card - 1 := by
    rw [h.V0_card]
    exact pathEdges_card_le s.g0
  have hB1 : s.B1.card ≤ s.V1.card - 1 := by
    cases hg1 : s.g1 with
    | none => simp [GoodData.B1, GoodData.V1, hg1]
    | some d1 =>
      simp only [GoodData.B1, hg1, Option.elim_some]
      rw [h.V1_card]; simp only [hg1, Option.elim_some]
      exact pathEdges_card_le d1.verts
  have hB2 : s.B2.card ≤ s.V2.card - 2 := by
    cases hg2 : s.g2 with
    | none => simp [GoodData.B2, GoodData.V2, hg2]
    | some d2 =>
      simp only [GoodData.B2, hg2, Option.elim_some]
      rw [h.V2_card]; simp only [hg2, Option.elim_some]
      exact (pathEdges_card_le d2.bluePath).trans (by omega)
  have hBL : s.BL.card ≤ s.limb.elim 0 (fun _ => 3) := by
    cases hl : s.limb with
    | none => simp [GoodData.BL, hl]
    | some x =>
      simp only [GoodData.BL, hl, Option.elim_some]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
  omega

lemma GoodInv.card_le {R B : Finset (Sym2 ℕ)} {s : GoodData} (h : GoodInv R B s) :
    (s.ess = 0 → R.card + B.card = 0) ∧
    (1 ≤ s.ess → R.card + B.card ≤ s.ess - 1 + ceil25 s.ess) ∧
    (s.g0 ≠ [] → R.card + B.card ≤ s.ess - 2 + ceil25 s.ess) := by
  have hR := h.R_card_le
  have hB := h.B_card_le
  have hV0 := h.V0_card
  have hV1 := h.V1_card
  have hV2 := h.V2_card
  have hVL := h.VL_card
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hz : s.V0.card = 0 ∧ s.V1.card = 0 ∧ s.V2.card = 0 ∧ s.VL.card = 0 := by
      simp only [GoodData.ess] at h0; omega
    have hr0 : R.card ≤ 0 := by
      have := hR; rw [h0, ceil25_zero] at this; exact this
    have hlim0 : s.limb = none := by
      cases hl : s.limb with
      | none => rfl
      | some _ => simp [hl] at hVL; omega
    have hb0 : B.card ≤ 0 := by
      rw [hlim0, Option.elim_none, hz.1, hz.2.1, hz.2.2.1] at hB
      simpa using hB
    omega
  · intro h1
    have hV1_ne : s.g1 = none → s.V1.card = 0 := fun hg => by simp [GoodData.V1, hg]
    have hV2_ne : s.g2 = none → s.V2.card = 0 := fun hg => by simp [GoodData.V2, hg]
    have hB_tight : B.card ≤ s.ess - 1 := by
      have hsub1 : (s.V0.card - 1) + (s.V1.card - 1) + (s.V2.card - 2) +
          s.limb.elim 0 (fun _ => 3) ≤ s.ess - 1 := by
        simp only [GoodData.ess]
        cases hl : s.limb with
        | none =>
          simp only [hl, Option.elim_none] at hVL ⊢
          rw [hVL]
          by_cases h0 : s.V0.card = 0 <;> by_cases h1c : s.V1.card = 0 <;> by_cases h2c : s.V2.card = 0 <;> omega
        | some _ =>
          simp only [hl, Option.elim_some] at hVL ⊢
          rw [hVL]
          omega
      omega
    omega
  · intro hg0_ne
    have hV0_pos : 1 ≤ s.V0.card := by
      rw [hV0]
      exact List.length_pos_of_ne_nil hg0_ne
    have hR0 : s.R0.card ≤ ceil25 s.V0.card - 1 := by
      have hr := h.r0_card; rw [if_neg hg0_ne, ← hV0] at hr; exact hr
    have hR0_pos : 1 ≤ ceil25 s.V0.card := by simp only [ceil25]; omega
    have hsub : R.card ≤ s.R0.card + s.R12.card + s.RL.card := by
      rw [h.R_eq]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hRL : s.RL.card ≤ s.limb.elim 0 (fun _ => 1) := by
      cases hl : s.limb with | none => simp [GoodData.RL, hl] | some _ => simp [GoodData.RL, hl]
    have h012 : s.R0.card + s.R12.card ≤ ceil25 (s.V0.card + (s.V1.card + s.V2.card)) - 1 := by
      rw [ceil25_add_of_dvd h.div_cond]
      have := h.r12_card
      omega
    cases hl : s.limb with
    | none =>
      simp only [hl, Option.elim_none] at hVL hRL hB
      have h1_ess : 1 ≤ s.ess := by rw [GoodData.ess]; omega
      have h012_pos : 1 ≤ ceil25 (s.V0.card + (s.V1.card + s.V2.card)) := by
        simp only [ceil25]; omega
      have hceil_ess : 1 ≤ ceil25 s.ess := by simp only [ceil25]; omega
      have hR_tight : R.card ≤ ceil25 s.ess - 1 := by
        rw [GoodData.ess, hVL, add_zero, add_assoc]; omega
      have hB_tight : B.card ≤ s.ess - 1 := by
        rw [GoodData.ess, hVL]
        by_cases h1c : s.V1.card = 0 <;> by_cases h2c : s.V2.card = 0 <;> omega
      omega
    | some _ =>
      simp only [hl, Option.elim_some] at hVL hRL hB
      have h012_pos : 1 ≤ ceil25 (s.V0.card + (s.V1.card + s.V2.card)) := by
        simp only [ceil25]; omega
      have hL5 : ceil25 (s.V0.card + (s.V1.card + s.V2.card) + 5) =
          ceil25 (s.V0.card + (s.V1.card + s.V2.card)) + 2 := by
        rw [ceil25_add_of_dvd (Or.inr (by decide)), ceil25_five]
      have hceil_ess : ceil25 s.ess = ceil25 (s.V0.card + (s.V1.card + s.V2.card)) + 2 := by
        rw [GoodData.ess, hVL, ← hL5]; congr 1; omega
      have hR_tight : R.card ≤ ceil25 s.ess - 2 := by omega
      have hB_tight : B.card ≤ s.ess - 2 := by
        rw [GoodData.ess, hVL]; omega
      omega

private lemma finset_insert_union_rearrange {α : Type*} [DecidableEq α] (x : α)
    (A B1 B1' C D : Finset α) :
    insert x ((A ∪ B1 ∪ C ∪ D) ∪ B1') = A ∪ insert x (B1' ∪ B1) ∪ C ∪ D := by
  ext e; simp only [Finset.mem_insert, Finset.mem_union]; tauto

private lemma finset_u12_rearrange {α : Type*} [DecidableEq α]
    (V1 V1' V2 R12 R1' : Finset α) :
    (V1 ∪ V1') ∪ V2 ∪ (R12 ∪ R1') = (V1 ∪ V2 ∪ R12) ∪ (V1' ∪ R1') := by
  ext x; simp only [Finset.mem_union]; tauto

lemma GoodInv.B_card_le_of_g2 {R B : Finset (Sym2 ℕ)} {s : GoodData} {d2 : G2Data}
    (h : GoodInv R B s) (hg2 : s.g2 = some d2) : B.card ≤ s.ess - 2 := by
  have hB := h.B_card_le
  have hV2 : 3 ≤ s.V2.card := by
    rw [h.V2_card, hg2]; simp only [Option.elim_some]; have := (h.g2_inv d2 hg2).1; omega
  have hVL := h.VL_card
  cases hl : s.limb with
  | none =>
    simp only [hl, Option.elim_none] at hVL hB
    simp only [GoodData.ess, hVL]; omega
  | some _ =>
    simp only [hl, Option.elim_some] at hVL hB
    simp only [GoodData.ess, hVL]; omega

lemma GoodInv.g0_length_ge_five {R B : Finset (Sym2 ℕ)} {s : GoodData}
    (hVG : IsVeryGoodInv R B s) (hg0 : s.g0 ≠ []) : 5 ≤ s.g0.length := by
  have h5 := hVG.2.1
  rw [hVG.1.V0_card] at h5
  have hpos := List.length_pos_of_ne_nil hg0
  rcases h5 with ⟨q, hq⟩
  omega

private lemma cons_getLast! {α : Type*} [Inhabited α] (x : α) {L : List α} (h : L ≠ []) :
    (x :: L).getLast! = L.getLast! := by
  cases L with
  | nil => exact absurd rfl h
  | cons a t => simp [List.getLast!]

private lemma finset_u12_g12_rearrange {α : Type*} [DecidableEq α]
    (x : α) (V1 V2 B2' R12 R2' : Finset α) :
    (insert x V1) ∪ (V2 ∪ B2') ∪ (R12 ∪ R2') = (V1 ∪ V2 ∪ R12) ∪ (insert x B2' ∪ R2') := by
  ext v; simp only [Finset.mem_union, Finset.mem_insert]; tauto

private lemma finset_ins_union_list {α : Type*} [DecidableEq α] (u : α) (A B : Finset α) :
    insert u (A ∪ B) = insert u B ∪ A := by
  ext v; simp only [Finset.mem_insert, Finset.mem_union]; tauto

private lemma finset_u4_rearrange {α : Type*} [DecidableEq α] (A B C D : Finset α) :
    (A ∪ B ∪ C) ∪ D = A ∪ (B ∪ D) ∪ C := by
  ext x; simp only [Finset.mem_union]; tauto

private lemma finset_b_rearrange_g2 {α : Type*} [DecidableEq α] (x : α)
    (A B1 B2 B2' BL : Finset α) :
    insert x ((A ∪ B1 ∪ B2 ∪ BL) ∪ B2') = A ∪ B1 ∪ insert x (B2' ∪ B2) ∪ BL := by
  ext e; simp only [Finset.mem_insert, Finset.mem_union]; tauto

private lemma finset_b_rearrange_g12 {α : Type*} [DecidableEq α] (x y : α)
    (A B1 B2 B2' BL : Finset α) :
    insert x (insert y ((A ∪ B1 ∪ B2 ∪ BL) ∪ B2')) = A ∪ insert x B1 ∪ insert y (B2' ∪ B2) ∪ BL := by
  ext e; simp only [Finset.mem_insert, Finset.mem_union]; tauto

private lemma finset_b_rearrange_g0 {α : Type*} [DecidableEq α] (x : α)
    (B0 B1 B2 BL B0' : Finset α) :
    insert x ((B0 ∪ B1 ∪ B2 ∪ BL) ∪ B0') = insert x (B0' ∪ B0) ∪ B1 ∪ B2 ∪ BL := by
  ext e; simp only [Finset.mem_insert, Finset.mem_union]; tauto

private lemma finset_r_del_g0 {α : Type*} [DecidableEq α] (R0 R12 RL R0' : Finset α)
    (e1 e2 : α) :
    insert e1 (insert e2 ((R0 ∪ R12 ∪ RL) ∪ R0')) = (R12 ∪ RL) ∪ insert e1 (insert e2 (R0 ∪ R0')) := by
  ext e; simp only [Finset.mem_insert, Finset.mem_union]; tauto

private lemma finset_r1_del_g0 {α : Type*} [DecidableEq α] (R0 R12 RL R0' : Finset α)
    (e1 : α) :
    insert e1 ((R0 ∪ R12 ∪ RL) ∪ R0') = (R12 ∪ RL) ∪ insert e1 (R0 ∪ R0') := by
  ext e; simp only [Finset.mem_insert, Finset.mem_union]; tauto

private lemma finset_b1_del_g0 {α : Type*} [DecidableEq α] (x : α)
    (B0 B1 B2 BL B0' : Finset α) :
    insert x ((B0 ∪ B1 ∪ B2 ∪ BL) ∪ B0') = (B1 ∪ B2 ∪ BL) ∪ insert x (B0' ∪ B0) := by
  ext e; simp only [Finset.mem_insert, Finset.mem_union]; tauto

lemma glue_simple1_none {n bound : ℕ} :
    ∀ (R B R_H B_H : Finset (Sym2 ℕ)) (s : GoodData) (d1' : G1Data) (R1' : Finset (Sym2 ℕ)),
      IsVeryGoodInv R_H B_H s → s.g1 = none →
      d1'.verts ≠ [] → d1'.verts.Nodup → 2 ≤ d1'.verts.length →
      d1'.r1 ≠ d1'.verts.head! → d1'.r2 ≠ d1'.verts.getLast! →
      s(d1'.verts.head!, d1'.r1) ∈ R1' → s(d1'.verts.getLast!, d1'.r2) ∈ R1' →
      (∀ e ∈ R1', ¬ e.IsDiag) →
      R1'.card ≤ ceil25 d1'.verts.length →
      Disjoint s.vertsAll (d1'.verts.toFinset ∪ vertsOf R1') →
      R = R_H ∪ R1' → B = B_H ∪ pathEdges d1'.verts →
      Forces n bound (fun R2 B2 => ∃ s2, GoodInv R2 B2 s2 ∧ s2.ess = s.ess + d1'.verts.length ∧ s2.g1.isSome) R B := by
  intro R B R_H B_H s d1' R1' hVG hg1 hne hnd hlen2 hr1 hr2 hmem1 hmem2 hvR1 hcR1 hdisj hR hB
  have hG := hVG.1
  have h5_0 := hVG.2.1
  have h5_12 := hVG.2.2
  have h_U_disj : ∀ (X : Finset ℕ), X ⊆ s.vertsAll → Disjoint X (d1'.verts.toFinset ∪ vertsOf R1') :=
    fun X hX => Finset.disjoint_of_subset_left hX hdisj
  have hd1'_V1 : d1'.verts.toFinset ⊆ d1'.verts.toFinset ∪ vertsOf R1' := Finset.subset_union_left
  have hd1'_R1 : vertsOf R1' ⊆ d1'.verts.toFinset ∪ vertsOf R1' := Finset.subset_union_right
  let s1 : GoodData := { s with g1 := some d1', R12 := s.R12 ∪ R1' }
  refine Forces.pure ⟨s1, ?_, ?_, rfl⟩
  · have hU12_eq : s1.U12 = s.U12 ∪ (d1'.verts.toFinset ∪ vertsOf R1') := by
      simp only [s1, GoodData.U12, GoodData.V1, GoodData.V2, hg1, Option.elim_none, Option.elim_some,
        vertsOf_union, Finset.empty_union]
      ext v; simp only [Finset.mem_union]; tauto
    have hdisj_U12 := h_U_disj s.U12 (fun v hv => by simp [GoodData.vertsAll, hv])
    have hdisj_U0 := h_U_disj s.U0 (fun v hv => by simp [GoodData.vertsAll, hv])
    have hdisj_VL := h_U_disj s.VL (fun v hv => by simp [GoodData.vertsAll, hv])
    have hV2_s : s.V2 ⊆ s.U12 := fun v hv => Finset.mem_union_left _ (Finset.mem_union_right _ hv)
    refine
      { g0_nodup := hG.g0_nodup
        g1_inv := fun d heq => by
          injection heq with hd; subst hd
          exact ⟨hne, hnd, hr1, hr2, Finset.mem_union_right _ hmem1, Finset.mem_union_right _ hmem2⟩
        g2_inv := fun d2 h2 => by
          have hi := hG.g2_inv d2 h2
          exact ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1,
            Finset.mem_union_left _ hi.2.2.2.2.2.1, Finset.mem_union_left _ hi.2.2.2.2.2.2⟩
        limb_inv := hG.limb_inv
        no_singleton_g1 := fun _ d heq => by injection heq with hd; subst hd; exact hlen2
        g12_disj := fun d1 h1 d2 h2 => by
          injection h1 with hd; subst hd
          have h2i := hG.g2_inv d2 h2
          have h2ne : d2.bluePath ≠ [] := fun heq => by have := h2i.1; simp [heq] at this
          have hw2_mem : d2.bluePath.getLast! ∈ s.V2 := by
            change d2.bluePath.getLast! ∈ s.g2.elim ∅ (fun d => insert d.u2 d.bluePath.toFinset)
            rw [h2]; simp only [Option.elim_some]
            exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (getLast!_mem_of_ne_nil h2ne))
          have hu2_mem : d2.u2 ∈ s.V2 := by
            change d2.u2 ∈ s.g2.elim ∅ (fun d => insert d.u2 d.bluePath.toFinset)
            rw [h2]; simp only [Option.elim_some]; exact Finset.mem_insert_self _ _
          have hhead_mem : d1'.verts.head! ∈ d1'.verts.toFinset ∪ vertsOf R1' :=
            hd1'_V1 (List.mem_toFinset.mpr (head!_mem_of_ne_nil hne))
          have hlast_mem : d1'.verts.getLast! ∈ d1'.verts.toFinset ∪ vertsOf R1' :=
            hd1'_V1 (List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hne))
          have hnot_mem : ∀ a b, a ∈ d1'.verts.toFinset ∪ vertsOf R1' → b ∈ s.U12 → s(a, b) ∉ s.R12 ∪ R1' := by
            intro a b ha hb hm
            rcases Finset.mem_union.mp hm with hmS | hm1
            · exact Finset.disjoint_left.mp hdisj_U12 (Finset.mem_union_right _ (mem_vertsOf hmS (Sym2.mem_mk_left a b))) ha
            · exact Finset.disjoint_left.mp hdisj_U12 hb (hd1'_R1 (mem_vertsOf hm1 (Sym2.mem_mk_right a b)))
          exact ⟨hnot_mem _ _ hhead_mem (hV2_s hw2_mem),
                 hnot_mem _ _ hhead_mem (hV2_s hu2_mem),
                 hnot_mem _ _ hlast_mem (hV2_s hw2_mem),
                 hnot_mem _ _ hlast_mem (hV2_s hu2_mem)⟩
        disj_0_12 := by rw [hU12_eq]; exact Finset.disjoint_union_right.mpr ⟨hG.disj_0_12, hdisj_U0⟩
        disj_0_L := hG.disj_0_L
        disj_12_L := by rw [hU12_eq]; exact Finset.disjoint_union_left.mpr ⟨hG.disj_12_L, hdisj_VL.symm⟩
        disj_V1_V2 := by
          change Disjoint d1'.verts.toFinset s.V2
          exact hdisj_U12.symm.mono hd1'_V1 hV2_s
        R0_valid := hG.R0_valid
        R12_valid := fun e he => by
          rcases Finset.mem_union.mp he with hs | h1
          · exact hG.R12_valid e hs
          · exact hvR1 e h1
        R_eq := by rw [hR, hG.R_eq]; exact finset_u4_rearrange s.R0 s.R12 s.RL R1'
        B_eq := by
          rw [hB, hG.B_eq]
          have hB1 : s1.B1 = pathEdges d1'.verts := rfl
          have hsB1 : s.B1 = ∅ := by simp [GoodData.B1, hg1]
          change ((s.B0 ∪ s.B1 ∪ s.B2 ∪ s.BL) ∪ pathEdges d1'.verts) = s.B0 ∪ s1.B1 ∪ s.B2 ∪ s.BL
          rw [hB1, hsB1]
          ext e; simp only [Finset.mem_union, Finset.notMem_empty]; tauto
        r0_card := hG.r0_card
        r12_card := by
          have hcV : s1.V1.card + s1.V2.card = s.V1.card + s.V2.card + d1'.verts.length := by
            have hsV1 : s.V1 = ∅ := by simp [GoodData.V1, hg1]
            change d1'.verts.toFinset.card + s.V2.card = _
            rw [hsV1, Finset.card_empty, List.toFinset_card_of_nodup hnd]; omega
          change (s.R12 ∪ R1').card ≤ ceil25 (s1.V1.card + s1.V2.card)
          rw [hcV, ceil25_add_of_dvd (Or.inl h5_12)]
          exact (Finset.card_union_le _ _).trans (Nat.add_le_add hG.r12_card hcR1)
        div_cond := Or.inl h5_0 }
  · have hsV1 : s.V1 = ∅ := by simp [GoodData.V1, hg1]
    change s.V0.card + d1'.verts.toFinset.card + s.V2.card + s.VL.card =
      s.V0.card + s.V1.card + s.V2.card + s.VL.card + d1'.verts.length
    rw [hsV1, Finset.card_empty, List.toFinset_card_of_nodup hnd]; omega

lemma glue_simple1_some {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) :
    ∀ (R B R_H B_H : Finset (Sym2 ℕ)) (s : GoodData) (d1 d1' : G1Data) (R1' : Finset (Sym2 ℕ)),
      IsVeryGoodInv R_H B_H s → s.g1 = some d1 →
      d1'.verts ≠ [] → d1'.verts.Nodup → 2 ≤ d1'.verts.length →
      d1'.r1 ≠ d1'.verts.head! → d1'.r2 ≠ d1'.verts.getLast! →
      s(d1'.verts.head!, d1'.r1) ∈ R1' → s(d1'.verts.getLast!, d1'.r2) ∈ R1' →
      (∀ e ∈ R1', ¬ e.IsDiag) →
      R1'.card ≤ ceil25 d1'.verts.length →
      Disjoint s.vertsAll (d1'.verts.toFinset ∪ vertsOf R1') →
      R = R_H ∪ R1' → B = B_H ∪ pathEdges d1'.verts →
      s.ess + d1'.verts.length ≤ n →
      Forces n bound (fun R2 B2 => ∃ s2, GoodInv R2 B2 s2 ∧ s2.ess = s.ess + d1'.verts.length ∧ s2.g1.isSome) R B := by
  intro R B R_H B_H s d1 d1' R1' hVG hg1 hne hnd hlen2 hr1 hr2 hmem1 hmem2 hvR1 hcR1 hdisj hR hB hle
  have hG := hVG.1
  have h5_0 := hVG.2.1
  have h5_12 := hVG.2.2
  have h5_ess : 5 ∣ s.ess := by
    rw [GoodData.ess, hG.VL_card]
    cases hl : s.limb with
    | none => simp only [Option.elim_none, add_zero, add_assoc]; exact Nat.dvd_add h5_0 h5_12
    | some _ =>
      simp only [Option.elim_some]
      rw [add_assoc s.V0.card s.V1.card s.V2.card]
      exact Nat.dvd_add (Nat.dvd_add h5_0 h5_12) ⟨1, rfl⟩
  have h_U_disj : ∀ (X : Finset ℕ), X ⊆ s.vertsAll → Disjoint X (d1'.verts.toFinset ∪ vertsOf R1') :=
    fun X hX => Finset.disjoint_of_subset_left hX hdisj
  have hd1'_V1 : d1'.verts.toFinset ⊆ d1'.verts.toFinset ∪ vertsOf R1' := Finset.subset_union_left
  have hd1'_R1 : vertsOf R1' ⊆ d1'.verts.toFinset ∪ vertsOf R1' := Finset.subset_union_right
  have hd1 := hG.g1_inv d1 hg1
  let u := d1'.verts.head!
  let v := d1.verts.head!
  have hu_mem : u ∈ d1'.verts.toFinset ∪ vertsOf R1' :=
    hd1'_V1 (List.mem_toFinset.mpr (head!_mem_of_ne_nil hne))
  have hr1'_mem : d1'.r1 ∈ d1'.verts.toFinset ∪ vertsOf R1' :=
    hd1'_R1 (mem_vertsOf hmem1 (Sym2.mem_mk_right u d1'.r1))
  have hv_mem : v ∈ s.vertsAll :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (by simp only [GoodData.V1, hg1, Option.elim_some]; exact List.mem_toFinset.mpr (head!_mem_of_ne_nil hd1.1)))))
  have hr1_mem : d1.r1 ∈ s.vertsAll :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (mem_vertsOf hd1.2.2.2.2.1 (Sym2.mem_mk_right v d1.r1))))
  have huv : u ≠ v := fun heq => Finset.disjoint_left.mp hdisj hv_mem (heq ▸ hu_mem)
  have hau : d1'.r1 ≠ u := hr1
  have hav : d1'.r1 ≠ v := fun heq => Finset.disjoint_left.mp hdisj hv_mem (heq ▸ hr1'_mem)
  have hbu : d1.r1 ≠ u := fun heq => Finset.disjoint_left.mp hdisj hr1_mem (heq ▸ hu_mem)
  have hbv : d1.r1 ≠ v := hd1.2.2.1
  have hab : d1'.r1 ≠ d1.r1 := fun heq => Finset.disjoint_left.mp hdisj hr1_mem (heq ▸ hr1'_mem)
  have hnotR : s(u, v) ∉ R := by
    intro hm
    rw [hR] at hm
    rcases Finset.mem_union.mp hm with hmH | hm1
    · exact Finset.disjoint_left.mp hdisj (supp_subset_vertsAll hG (mem_supp_of_mem_R hmH (Sym2.mem_mk_left u v))) hu_mem
    · exact Finset.disjoint_left.mp hdisj hv_mem (hd1'_R1 (mem_vertsOf hm1 (Sym2.mem_mk_right u v)))
  have hnotB : s(u, v) ∉ B := by
    intro hm
    rw [hB] at hm
    rcases Finset.mem_union.mp hm with hmH | hm1
    · exact Finset.disjoint_left.mp hdisj (supp_subset_vertsAll hG (mem_supp_of_mem_B hmH (Sym2.mem_mk_left u v))) hu_mem
    · exact Finset.disjoint_left.mp hdisj hv_mem (hd1'_V1 (List.mem_toFinset.mpr (mem_pathEdges_mem hm1 (Sym2.mem_mk_right u v))))
  have hlt : R.card + B.card < bound := by
    have h1_ess : 1 ≤ s.ess := by
      have hv1p : 1 ≤ s.V1.card := by
        rw [hG.V1_card]; simp only [hg1, Option.elim_some]; exact List.length_pos_of_ne_nil hd1.1
      simp only [GoodData.ess]; omega
    have hG_card := hG.card_le.2.1 h1_ess
    have hB1' : (pathEdges d1'.verts).card ≤ d1'.verts.length - 1 := pathEdges_card_le d1'.verts
    have hR_le : R.card ≤ R_H.card + R1'.card := by rw [hR]; exact Finset.card_union_le _ _
    have hB_le : B.card ≤ B_H.card + (pathEdges d1'.verts).card := by rw [hB]; exact Finset.card_union_le _ _
    have hc25 := ceil25_mono hle
    rw [ceil25_add_of_dvd (Or.inl h5_ess)] at hc25
    rw [hb]
    omega
  refine Forces.forceBlue1Ends huv hnotR hnotB hlt hau hav hbu hbv hab
    (by rw [hR, Sym2.eq_swap]; exact Finset.mem_union_right _ hmem1)
    (by rw [hR]; exact Finset.mem_union_left _ (by rw [hG.R_eq]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hd1.2.2.2.2.1))) ?_
  let P_new := d1'.verts.reverse ++ d1.verts
  have hP_ne : P_new ≠ [] := List.append_ne_nil_of_right_ne_nil _ hd1.1
  have hP_nd : P_new.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr hnd, hd1.2.1, ?_⟩
    intro x hx1 y hy2 heq
    subst heq
    have hx1' : x ∈ d1'.verts.toFinset ∪ vertsOf R1' := hd1'_V1 (List.mem_toFinset.mpr (List.mem_reverse.mp hx1))
    have hy2' : x ∈ s.vertsAll := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (by simp only [GoodData.V1, hg1, Option.elim_some]; exact List.mem_toFinset.mpr hy2))))
    exact Finset.disjoint_left.mp hdisj hy2' hx1'
  have hP_len : 2 ≤ P_new.length := by
    simp only [P_new, List.length_append, List.length_reverse]
    omega
  have hP_head : P_new.head! = d1'.verts.getLast! := by
    rw [append_head! (List.reverse_ne_nil_iff.mpr hne), reverse_head!_eq_getLast! hne]
  have hP_last : P_new.getLast! = d1.verts.getLast! := append_getLast! hd1.1
  have hP_edges : pathEdges P_new = insert s(u, v) (pathEdges d1'.verts ∪ pathEdges d1.verts) := by
    rw [pathEdges_append_bang (List.reverse_ne_nil_iff.mpr hne) hd1.1, reverse_getLast!_eq_head! hne, pathEdges_reverse]
  let d1_new : G1Data := ⟨P_new, d1'.r2, d1.r2⟩
  let s2 : GoodData := { s with g1 := some d1_new, R12 := s.R12 ∪ R1' }
  have hB_goal : insert s(u, v) B = s2.B0 ∪ s2.B1 ∪ s2.B2 ∪ s2.BL := by
    rw [hB, hG.B_eq]
    change insert s(u, v) ((s.B0 ∪ s.B1 ∪ s.B2 ∪ s.BL) ∪ pathEdges d1'.verts) =
      s.B0 ∪ pathEdges P_new ∪ s.B2 ∪ s.BL
    rw [hP_edges, show s.B1 = pathEdges d1.verts by simp [GoodData.B1, hg1]]
    exact finset_insert_union_rearrange s(u, v) s.B0 (pathEdges d1.verts) (pathEdges d1'.verts) s.B2 s.BL
  have hV1_new : s2.V1 = s.V1 ∪ d1'.verts.toFinset := by
    have h1 : s2.V1 = P_new.toFinset := rfl
    have h2 : s.V1 = d1.verts.toFinset := by simp [GoodData.V1, hg1]
    rw [h1, h2]
    simp only [P_new, List.toFinset_append, List.toFinset_reverse, Finset.union_comm]
  have hU12_new : s2.U12 = s.U12 ∪ (d1'.verts.toFinset ∪ vertsOf R1') := by
    have h1 : s2.U12 = s2.V1 ∪ s.V2 ∪ vertsOf (s.R12 ∪ R1') := rfl
    rw [h1, hV1_new, vertsOf_union]
    exact finset_u12_rearrange s.V1 d1'.verts.toFinset s.V2 (vertsOf s.R12) (vertsOf R1')
  have hdisj_U12 := h_U_disj s.U12 (fun x hx => by simp [GoodData.vertsAll, hx])
  have hdisj_U0 := h_U_disj s.U0 (fun x hx => by simp [GoodData.vertsAll, hx])
  have hdisj_VL := h_U_disj s.VL (fun x hx => by simp [GoodData.vertsAll, hx])
  have hV2_s : s.V2 ⊆ s.U12 := fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have hdV1 : Disjoint s.V1 d1'.verts.toFinset :=
    hdisj_U12.mono (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)) hd1'_V1
  have hR_goal : R = s2.R0 ∪ s2.R12 ∪ s2.RL := by
    rw [hR, hG.R_eq]
    exact finset_u4_rearrange s.R0 s.R12 s.RL R1'
  refine Forces.pure ⟨s2, ?_, ?_, rfl⟩
  · refine
      { g0_nodup := hG.g0_nodup
        g1_inv := fun d heq => by
          injection heq with hd; subst hd
          refine ⟨hP_ne, hP_nd, ?_, ?_, ?_, ?_⟩
          · rw [hP_head]; exact hr2
          · rw [hP_last]; exact hd1.2.2.2.1
          · rw [hP_head]; exact Finset.mem_union_right _ hmem2
          · rw [hP_last]; exact Finset.mem_union_left _ hd1.2.2.2.2.2
        g2_inv := fun d2 h2 => by
          have hi := hG.g2_inv d2 h2
          exact ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1,
            Finset.mem_union_left _ hi.2.2.2.2.2.1, Finset.mem_union_left _ hi.2.2.2.2.2.2⟩
        limb_inv := hG.limb_inv
        no_singleton_g1 := fun _ d heq => by injection heq with hd; subst hd; exact hP_len
        g12_disj := fun d' h1' d2 h2' => by
          injection h1' with hd; subst hd
          have hold := hG.g12_disj d1 hg1 d2 h2'
          have h2i := hG.g2_inv d2 h2'
          have h2ne : d2.bluePath ≠ [] := fun heq => by have := h2i.1; simp [heq] at this
          have hw2_mem : d2.bluePath.getLast! ∈ s.V2 := by
            change d2.bluePath.getLast! ∈ s.g2.elim ∅ (fun d => insert d.u2 d.bluePath.toFinset)
            rw [h2']; simp only [Option.elim_some]
            exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (getLast!_mem_of_ne_nil h2ne))
          have hu2_mem : d2.u2 ∈ s.V2 := by
            change d2.u2 ∈ s.g2.elim ∅ (fun d => insert d.u2 d.bluePath.toFinset)
            rw [h2']; simp only [Option.elim_some]; exact Finset.mem_insert_self _ _
          have hlast'_mem : d1'.verts.getLast! ∈ d1'.verts.toFinset ∪ vertsOf R1' :=
            hd1'_V1 (List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hne))
          have hnot_mem : ∀ a b, a ∈ d1'.verts.toFinset ∪ vertsOf R1' → b ∈ s.U12 → s(a, b) ∉ s.R12 ∪ R1' := by
            intro a b ha hb hm
            rcases Finset.mem_union.mp hm with hmS | hm1
            · exact Finset.disjoint_left.mp hdisj_U12 (Finset.mem_union_right _ (mem_vertsOf hmS (Sym2.mem_mk_left a b))) ha
            · exact Finset.disjoint_left.mp hdisj_U12 hb (hd1'_R1 (mem_vertsOf hm1 (Sym2.mem_mk_right a b)))
          have hnot_old : ∀ a b, a ∈ s.U12 → b ∈ s.U12 → s(a, b) ∉ s.R12 → s(a, b) ∉ s.R12 ∪ R1' := by
            intro a b ha _ hn hm
            rcases Finset.mem_union.mp hm with hmS | hm1
            · exact hn hmS
            · exact Finset.disjoint_left.mp hdisj_U12 ha (hd1'_R1 (mem_vertsOf hm1 (Sym2.mem_mk_left a b)))
          have hd1_last_mem : d1.verts.getLast! ∈ s.U12 :=
            Finset.mem_union_left _ (Finset.mem_union_left _ (by
              simp only [GoodData.V1, hg1, Option.elim_some]; exact List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hd1.1)))
          rw [hP_head, hP_last]
          exact ⟨hnot_mem _ _ hlast'_mem (hV2_s hw2_mem),
                 hnot_mem _ _ hlast'_mem (hV2_s hu2_mem),
                 hnot_old _ _ hd1_last_mem (hV2_s hw2_mem) hold.2.2.1,
                 hnot_old _ _ hd1_last_mem (hV2_s hu2_mem) hold.2.2.2⟩
        disj_0_12 := by rw [hU12_new]; exact Finset.disjoint_union_right.mpr ⟨hG.disj_0_12, hdisj_U0⟩
        disj_0_L := hG.disj_0_L
        disj_12_L := by rw [hU12_new]; exact Finset.disjoint_union_left.mpr ⟨hG.disj_12_L, hdisj_VL.symm⟩
        disj_V1_V2 := by
          rw [hV1_new]
          exact Finset.disjoint_union_left.mpr ⟨hG.disj_V1_V2, hdisj_U12.symm.mono hd1'_V1 hV2_s⟩
        R0_valid := hG.R0_valid
        R12_valid := fun e he => by
          rcases Finset.mem_union.mp he with hs | h1
          · exact hG.R12_valid e hs
          · exact hvR1 e h1
        R_eq := hR_goal
        B_eq := hB_goal
        r0_card := hG.r0_card
        r12_card := by
          have hcV : s2.V1.card + s2.V2.card = s.V1.card + s.V2.card + d1'.verts.length := by
            change s2.V1.card + s.V2.card = _
            rw [hV1_new, Finset.card_union_of_disjoint hdV1, List.toFinset_card_of_nodup hnd]; omega
          rw [hcV, ceil25_add_of_dvd (Or.inl h5_12)]
          exact (Finset.card_union_le _ _).trans (Nat.add_le_add hG.r12_card hcR1)
        div_cond := Or.inl h5_0 }
  · simp only [s2, GoodData.ess, hV1_new, Finset.card_union_of_disjoint hdV1, List.toFinset_card_of_nodup hnd]
    change (s.V0.card + (s.V1.card + d1'.verts.length) + s.V2.card + s.VL.card) =
      (s.V0.card + s.V1.card + s.V2.card + s.VL.card) + d1'.verts.length
    omega

lemma glue_simple1 {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) :
    ∀ (R B R_H B_H : Finset (Sym2 ℕ)) (s : GoodData) (d1' : G1Data) (R1' : Finset (Sym2 ℕ)),
      IsVeryGoodInv R_H B_H s →
      d1'.verts ≠ [] → d1'.verts.Nodup → 2 ≤ d1'.verts.length →
      d1'.r1 ≠ d1'.verts.head! → d1'.r2 ≠ d1'.verts.getLast! →
      s(d1'.verts.head!, d1'.r1) ∈ R1' → s(d1'.verts.getLast!, d1'.r2) ∈ R1' →
      (∀ e ∈ R1', ¬ e.IsDiag) →
      R1'.card ≤ ceil25 d1'.verts.length →
      Disjoint s.vertsAll (d1'.verts.toFinset ∪ vertsOf R1') →
      R = R_H ∪ R1' → B = B_H ∪ pathEdges d1'.verts →
      s.ess + d1'.verts.length ≤ n →
      Forces n bound (fun R2 B2 => ∃ s2, GoodInv R2 B2 s2 ∧ s2.ess = s.ess + d1'.verts.length ∧ s2.g1.isSome) R B := by
  intro R B R_H B_H s d1' R1' hVG hne hnd hlen2 hr1 hr2 hmem1 hmem2 hvR1 hcR1 hdisj hR hB hle
  cases hg1 : s.g1 with
  | none => exact glue_simple1_none R B R_H B_H s d1' R1' hVG hg1 hne hnd hlen2 hr1 hr2 hmem1 hmem2 hvR1 hcR1 hdisj hR hB
  | some d1 => exact glue_simple1_some hb R B R_H B_H s d1 d1' R1' hVG hg1 hne hnd hlen2 hr1 hr2 hmem1 hmem2 hvR1 hcR1 hdisj hR hB hle

lemma glue_simple2_none {n bound : ℕ} :
    ∀ (R B R_H B_H : Finset (Sym2 ℕ)) (s : GoodData) (d2' : G2Data) (R2' : Finset (Sym2 ℕ)),
      IsVeryGoodInv R_H B_H s → s.g2 = none →
      2 ≤ d2'.bluePath.length → d2'.bluePath.Nodup → d2'.u2 ∉ d2'.bluePath →
      d2'.z2 ≠ d2'.bluePath.getLast! → d2'.z2 ≠ d2'.u2 →
      s(d2'.bluePath.getLast!, d2'.u2) ∈ R2' → s(d2'.u2, d2'.z2) ∈ R2' →
      (∀ e ∈ R2', ¬ e.IsDiag) →
      R2'.card ≤ ceil25 (d2'.bluePath.length + 1) →
      Disjoint s.vertsAll (insert d2'.u2 d2'.bluePath.toFinset ∪ vertsOf R2') →
      R = R_H ∪ R2' → B = B_H ∪ pathEdges d2'.bluePath →
      Forces n bound (fun R2 B2 => ∃ s2, GoodInv R2 B2 s2 ∧
        s2.ess = s.ess + (d2'.bluePath.length + 1) ∧
        s2.g0 = s.g0 ∧ s2.g1 = s.g1 ∧ s2.limb = s.limb ∧ s2.g2 = some d2') R B := by
  intro R B R_H B_H s d2' R2' hVG hg2 hlen hnd hu2 hz1 hz2 hmem1 hmem2 hvR2 hcR2 hdisj hR hB
  have hG := hVG.1
  have h5_0 := hVG.2.1
  have h5_12 := hVG.2.2
  let V2' := insert d2'.u2 d2'.bluePath.toFinset
  have h_U_disj : ∀ (X : Finset ℕ), X ⊆ s.vertsAll → Disjoint X (V2' ∪ vertsOf R2') :=
    fun X hX => Finset.disjoint_of_subset_left hX hdisj
  have hd2'_V2 : V2' ⊆ V2' ∪ vertsOf R2' := Finset.subset_union_left
  have hd2'_R2 : vertsOf R2' ⊆ V2' ∪ vertsOf R2' := Finset.subset_union_right
  have hne : d2'.bluePath ≠ [] := fun heq => by simp [heq] at hlen
  let s1 : GoodData := { s with g2 := some d2', R12 := s.R12 ∪ R2' }
  have hU12_eq : s1.U12 = s.U12 ∪ (V2' ∪ vertsOf R2') := by
    have h1 : s1.U12 = s.V1 ∪ V2' ∪ vertsOf (s.R12 ∪ R2') := rfl
    have h2 : s.U12 = s.V1 ∪ ∅ ∪ vertsOf s.R12 := by simp [GoodData.U12, GoodData.V2, hg2]
    rw [h1, h2, vertsOf_union]
    ext v; simp only [Finset.mem_union, Finset.notMem_empty]; tauto
  have hdisj_U12 := h_U_disj s.U12 (fun v hv => by simp [GoodData.vertsAll, hv])
  have hdisj_U0 := h_U_disj s.U0 (fun v hv => by simp [GoodData.vertsAll, hv])
  have hdisj_VL := h_U_disj s.VL (fun v hv => by simp [GoodData.vertsAll, hv])
  have hV1_s : s.V1 ⊆ s.U12 := fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ hv)
  refine Forces.pure ⟨s1, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · refine
      { g0_nodup := hG.g0_nodup
        g1_inv := fun d1 h1 => by
          have hi := hG.g1_inv d1 h1
          exact ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1,
            Finset.mem_union_left _ hi.2.2.2.2.1, Finset.mem_union_left _ hi.2.2.2.2.2⟩
        g2_inv := fun d heq => by
          injection heq with hd; subst hd
          exact ⟨hlen, hnd, hu2, hz1, hz2, Finset.mem_union_right _ hmem1, Finset.mem_union_right _ hmem2⟩
        limb_inv := hG.limb_inv
        no_singleton_g1 := fun hnone => by simp [s1] at hnone
        g12_disj := fun d1 h1 d2 h2 => by
          injection h2 with hd; subst hd
          have h1i := hG.g1_inv d1 h1
          have hhead_mem : d1.verts.head! ∈ s.V1 := by
            change d1.verts.head! ∈ s.g1.elim ∅ (fun d => d.verts.toFinset)
            rw [h1]; simp only [Option.elim_some]; exact List.mem_toFinset.mpr (head!_mem_of_ne_nil h1i.1)
          have hlast_mem : d1.verts.getLast! ∈ s.V1 := by
            change d1.verts.getLast! ∈ s.g1.elim ∅ (fun d => d.verts.toFinset)
            rw [h1]; simp only [Option.elim_some]; exact List.mem_toFinset.mpr (getLast!_mem_of_ne_nil h1i.1)
          have hw2_mem : d2'.bluePath.getLast! ∈ V2' ∪ vertsOf R2' :=
            hd2'_V2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hne)))
          have hu2_mem : d2'.u2 ∈ V2' ∪ vertsOf R2' :=
            hd2'_V2 (Finset.mem_insert_self _ _)
          have hnot_mem : ∀ a b, a ∈ s.U12 → b ∈ V2' ∪ vertsOf R2' → s(a, b) ∉ s.R12 ∪ R2' := by
            intro a b ha hb hm
            rcases Finset.mem_union.mp hm with hmS | hm2
            · exact Finset.disjoint_left.mp hdisj_U12 (Finset.mem_union_right _ (mem_vertsOf hmS (Sym2.mem_mk_right a b))) hb
            · exact Finset.disjoint_left.mp hdisj_U12 ha (hd2'_R2 (mem_vertsOf hm2 (Sym2.mem_mk_left a b)))
          exact ⟨hnot_mem _ _ (hV1_s hhead_mem) hw2_mem,
                 hnot_mem _ _ (hV1_s hhead_mem) hu2_mem,
                 hnot_mem _ _ (hV1_s hlast_mem) hw2_mem,
                 hnot_mem _ _ (hV1_s hlast_mem) hu2_mem⟩
        disj_0_12 := by rw [hU12_eq]; exact Finset.disjoint_union_right.mpr ⟨hG.disj_0_12, hdisj_U0⟩
        disj_0_L := hG.disj_0_L
        disj_12_L := by rw [hU12_eq]; exact Finset.disjoint_union_left.mpr ⟨hG.disj_12_L, hdisj_VL.symm⟩
        disj_V1_V2 := by
          change Disjoint s.V1 V2'
          exact hdisj_U12.mono hV1_s hd2'_V2
        R0_valid := hG.R0_valid
        R12_valid := fun e he => by
          rcases Finset.mem_union.mp he with hs | h2
          · exact hG.R12_valid e hs
          · exact hvR2 e h2
        R_eq := by rw [hR, hG.R_eq]; exact finset_u4_rearrange s.R0 s.R12 s.RL R2'
        B_eq := by
          rw [hB, hG.B_eq]
          have hB2 : s1.B2 = pathEdges d2'.bluePath := rfl
          have hsB2 : s.B2 = ∅ := by simp [GoodData.B2, hg2]
          change ((s.B0 ∪ s.B1 ∪ s.B2 ∪ s.BL) ∪ pathEdges d2'.bluePath) = s.B0 ∪ s.B1 ∪ s1.B2 ∪ s.BL
          rw [hB2, hsB2]
          ext e; simp only [Finset.mem_union, Finset.notMem_empty]; tauto
        r0_card := hG.r0_card
        r12_card := by
          have hcV : s1.V1.card + s1.V2.card = s.V1.card + s.V2.card + (d2'.bluePath.length + 1) := by
            have hsV2 : s.V2 = ∅ := by simp [GoodData.V2, hg2]
            have hV2c : s1.V2.card = d2'.bluePath.length + 1 := by
              change V2'.card = _
              rw [Finset.card_insert_of_notMem (by simp [hu2]), List.toFinset_card_of_nodup hnd]
            change s.V1.card + s1.V2.card = _
            rw [hsV2, Finset.card_empty, hV2c]; omega
          change (s.R12 ∪ R2').card ≤ ceil25 (s1.V1.card + s1.V2.card)
          rw [hcV, ceil25_add_of_dvd (Or.inl h5_12)]
          exact (Finset.card_union_le _ _).trans (Nat.add_le_add hG.r12_card hcR2)
        div_cond := Or.inl h5_0 }
  · have hsV2 : s.V2 = ∅ := by simp [GoodData.V2, hg2]
    have hV2c : s1.V2.card = d2'.bluePath.length + 1 := by
      change V2'.card = _
      rw [Finset.card_insert_of_notMem (by simp [hu2]), List.toFinset_card_of_nodup hnd]
    change s.V0.card + s.V1.card + s1.V2.card + s.VL.card =
      s.V0.card + s.V1.card + s.V2.card + s.VL.card + (d2'.bluePath.length + 1)
    rw [hsV2, Finset.card_empty, hV2c]; omega

lemma glue_simple2_some_g1_none {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) :
    ∀ (R B R_H B_H : Finset (Sym2 ℕ)) (s : GoodData) (d2 d2' : G2Data) (R2' : Finset (Sym2 ℕ)),
      IsVeryGoodInv R_H B_H s → s.g2 = some d2 → s.g1 = none →
      2 ≤ d2'.bluePath.length → d2'.bluePath.Nodup → d2'.u2 ∉ d2'.bluePath →
      d2'.z2 ≠ d2'.bluePath.getLast! → d2'.z2 ≠ d2'.u2 →
      s(d2'.bluePath.getLast!, d2'.u2) ∈ R2' → s(d2'.u2, d2'.z2) ∈ R2' →
      (∀ e ∈ R2', ¬ e.IsDiag) →
      R2'.card ≤ ceil25 (d2'.bluePath.length + 1) →
      Disjoint s.vertsAll (insert d2'.u2 d2'.bluePath.toFinset ∪ vertsOf R2') →
      R = R_H ∪ R2' → B = B_H ∪ pathEdges d2'.bluePath →
      s.ess + (d2'.bluePath.length + 1) ≤ n →
      Forces n bound (fun R2 B2 => ∃ s2, GoodInv R2 B2 s2 ∧
        s2.ess = s.ess + (d2'.bluePath.length + 1) ∧ s2.g1.isSome) R B := by
  intro R B R_H B_H s d2 d2' R2' hVG hg2 hg1 hlen hnd hu2 hz1 hz2 hmem1 hmem2 hvR2 hcR2 hdisj hR hB hle
  have hG := hVG.1
  have h5_0 := hVG.2.1
  have h5_12 := hVG.2.2
  have h5_ess : 5 ∣ s.ess := by
    rw [GoodData.ess, hG.VL_card]
    cases hl : s.limb with
    | none => simp only [Option.elim_none, add_zero, add_assoc]; exact Nat.dvd_add h5_0 h5_12
    | some _ =>
      simp only [Option.elim_some]
      rw [add_assoc s.V0.card s.V1.card s.V2.card]
      exact Nat.dvd_add (Nat.dvd_add h5_0 h5_12) ⟨1, rfl⟩
  let V2' := insert d2'.u2 d2'.bluePath.toFinset
  have h_U_disj : ∀ (X : Finset ℕ), X ⊆ s.vertsAll → Disjoint X (V2' ∪ vertsOf R2') :=
    fun X hX => Finset.disjoint_of_subset_left hX hdisj
  have hd2'_V2 : V2' ⊆ V2' ∪ vertsOf R2' := Finset.subset_union_left
  have hd2'_R2 : vertsOf R2' ⊆ V2' ∪ vertsOf R2' := Finset.subset_union_right
  have hne' : d2'.bluePath ≠ [] := fun heq => by simp [heq] at hlen
  have hd2 := hG.g2_inv d2 hg2
  have hne : d2.bluePath ≠ [] := fun heq => by have := hd2.1; simp [heq] at this
  let z := d2'.bluePath.getLast!
  let x := d2'.u2
  let u2' := d2.bluePath.head!
  have hz_mem : z ∈ V2' ∪ vertsOf R2' :=
    hd2'_V2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hne')))
  have hx_mem : x ∈ V2' ∪ vertsOf R2' := hd2'_V2 (Finset.mem_insert_self _ _)
  have hz2'_mem : d2'.z2 ∈ V2' ∪ vertsOf R2' :=
    hd2'_R2 (mem_vertsOf hmem2 (Sym2.mem_mk_right x d2'.z2))
  have hu2'_mem : u2' ∈ s.vertsAll :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (by
        simp only [GoodData.V2, hg2, Option.elim_some]
        exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (head!_mem_of_ne_nil hne))))))
  have hzu2' : z ≠ u2' := fun heq => Finset.disjoint_left.mp hdisj hu2'_mem (heq ▸ hz_mem)
  have hxz : x ≠ z := fun heq => hu2 (by dsimp only [x] at heq; rw [heq]; exact getLast!_mem_of_ne_nil hne')
  have hxu2' : x ≠ u2' := fun heq => Finset.disjoint_left.mp hdisj hu2'_mem (heq ▸ hx_mem)
  have hz2'z : d2'.z2 ≠ z := hz1
  have hz2'u2' : d2'.z2 ≠ u2' := fun heq => Finset.disjoint_left.mp hdisj hu2'_mem (heq ▸ hz2'_mem)
  have hxz2' : x ≠ d2'.z2 := hz2.symm
  have hnotR1 : s(z, u2') ∉ R := by
    intro hm; rw [hR] at hm
    rcases Finset.mem_union.mp hm with hmH | hm2
    · exact Finset.disjoint_left.mp hdisj (supp_subset_vertsAll hG (mem_supp_of_mem_R hmH (Sym2.mem_mk_left z u2'))) hz_mem
    · exact Finset.disjoint_left.mp hdisj hu2'_mem (hd2'_R2 (mem_vertsOf hm2 (Sym2.mem_mk_right z u2')))
  have hnotB1 : s(z, u2') ∉ B := by
    intro hm; rw [hB] at hm
    rcases Finset.mem_union.mp hm with hmH | hm2
    · exact Finset.disjoint_left.mp hdisj (supp_subset_vertsAll hG (mem_supp_of_mem_B hmH (Sym2.mem_mk_left z u2'))) hz_mem
    · exact Finset.disjoint_left.mp hdisj hu2'_mem (hd2'_V2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (mem_pathEdges_mem hm2 (Sym2.mem_mk_right z u2')))))
  have hcard_base : R.card + B.card < bound := by
    have hR_H := hG.R_card_le
    have hB_H := hG.B_card_le_of_g2 hg2
    have h3_ess : 3 ≤ s.ess := by
      rw [GoodData.ess, hG.V2_card, hg2]; simp only [Option.elim_some]; have := hd2.1; omega
    have hB2' : (pathEdges d2'.bluePath).card ≤ d2'.bluePath.length - 1 := pathEdges_card_le d2'.bluePath
    have hR_le : R.card ≤ R_H.card + R2'.card := by rw [hR]; exact Finset.card_union_le _ _
    have hB_le : B.card ≤ B_H.card + (pathEdges d2'.bluePath).card := by rw [hB]; exact Finset.card_union_le _ _
    have hc25 := ceil25_mono hle
    rw [ceil25_add_of_dvd (Or.inl h5_ess)] at hc25
    rw [hb]; omega
  refine Forces.forceBlue2End hzu2' hnotR1 hnotB1 hcard_base hxz hxu2' hz2'z hz2'u2' hxz2'
    (by rw [hR]; exact Finset.mem_union_right _ hmem1) (by rw [hR]; exact Finset.mem_union_right _ hmem2) ?_
  let P2_new := d2'.bluePath ++ d2.bluePath
  have hP2_len : 2 ≤ P2_new.length := by simp only [P2_new, List.length_append]; omega
  have hP2_nd : P2_new.Nodup := by
    refine List.nodup_append.mpr ⟨hnd, hd2.2.1, ?_⟩
    intro a ha b hb heq; subst heq
    have ha' : a ∈ V2' ∪ vertsOf R2' := hd2'_V2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr ha))
    have hb' : a ∈ s.vertsAll := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (by simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hb)))))
    exact Finset.disjoint_left.mp hdisj hb' ha'
  have hu2_nmem : d2.u2 ∉ P2_new := by
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · have ha' : d2.u2 ∈ V2' ∪ vertsOf R2' := hd2'_V2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h1))
      have hb' : d2.u2 ∈ s.vertsAll := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (by simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_self _ _))))
      exact Finset.disjoint_left.mp hdisj hb' ha'
    · exact hd2.2.2.1 h2
  have hP2_last : P2_new.getLast! = d2.bluePath.getLast! := append_getLast! hne
  have hP2_edges : pathEdges P2_new = insert s(z, u2') (pathEdges d2'.bluePath ∪ pathEdges d2.bluePath) :=
    pathEdges_append_bang hne' hne
  let d2_new : G2Data := ⟨P2_new, d2.u2, d2.z2⟩
  have hdisj_U12 := h_U_disj s.U12 (fun v hv => by simp [GoodData.vertsAll, hv])
  have hdisj_U0 := h_U_disj s.U0 (fun v hv => by simp [GoodData.vertsAll, hv])
  have hdisj_VL := h_U_disj s.VL (fun v hv => by simp [GoodData.vertsAll, hv])
  have hV1_s : s.V1 ⊆ s.U12 := fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ hv)
  have hV2_s : s.V2 ⊆ s.U12 := fun v hv => Finset.mem_union_left _ (Finset.mem_union_right _ hv)
  have hdV2 : Disjoint s.V2 d2'.bluePath.toFinset :=
    hdisj_U12.mono hV2_s (fun v hv => hd2'_V2 (Finset.mem_insert_of_mem hv))
  let d1_new : G1Data := ⟨[x], z, d2'.z2⟩
  let s2 : GoodData := { s with g1 := some d1_new, g2 := some d2_new, R12 := s.R12 ∪ R2' }
  have hV1_new : s2.V1 = {x} := rfl
  have hV2_new : s2.V2 = s.V2 ∪ d2'.bluePath.toFinset := by
    have h1 : s2.V2 = insert d2.u2 P2_new.toFinset := rfl
    have h2 : s.V2 = insert d2.u2 d2.bluePath.toFinset := by simp [GoodData.V2, hg2]
    rw [h1, h2]; simp only [P2_new, List.toFinset_append]
    ext v; simp only [Finset.mem_insert, Finset.mem_union]; tauto
  have hU12_new : s2.U12 = s.U12 ∪ (V2' ∪ vertsOf R2') := by
    have h1 : s2.U12 = s2.V1 ∪ s2.V2 ∪ vertsOf (s.R12 ∪ R2') := rfl
    have hsV1 : s.V1 = ∅ := by simp [GoodData.V1, hg1]
    rw [h1, hV1_new, hV2_new, vertsOf_union]
    have h2 : s.U12 = ∅ ∪ s.V2 ∪ vertsOf s.R12 := by rw [← hsV1]; rfl
    rw [h2]
    change ({x} ∪ (s.V2 ∪ d2'.bluePath.toFinset) ∪ (vertsOf s.R12 ∪ vertsOf R2')) =
      (∅ ∪ s.V2 ∪ vertsOf s.R12) ∪ (insert x d2'.bluePath.toFinset ∪ vertsOf R2')
    ext v; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, Finset.notMem_empty]; tauto
  have hB_goal : insert s(z, u2') B = s2.B0 ∪ s2.B1 ∪ s2.B2 ∪ s2.BL := by
    rw [hB, hG.B_eq]
    have hB1 : s2.B1 = ∅ := rfl
    have hsB1 : s.B1 = ∅ := by simp [GoodData.B1, hg1]
    have hB2 : s2.B2 = pathEdges P2_new := rfl
    have hsB2 : s.B2 = pathEdges d2.bluePath := by simp [GoodData.B2, hg2]
    change insert s(z, u2') ((s.B0 ∪ s.B1 ∪ s.B2 ∪ s.BL) ∪ pathEdges d2'.bluePath) =
      s.B0 ∪ s2.B1 ∪ s2.B2 ∪ s.BL
    rw [hB1, hsB1, hB2, hsB2, hP2_edges]
    exact finset_b_rearrange_g2 s(z, u2') s.B0 ∅ (pathEdges d2.bluePath) (pathEdges d2'.bluePath) s.BL
  refine Forces.pure ⟨s2, ?_, ?_, rfl⟩
  · refine
      { g0_nodup := hG.g0_nodup
        g1_inv := fun d heq => by
          injection heq with hd; subst hd
          refine ⟨List.cons_ne_nil _ _, List.nodup_singleton x, hxz.symm, hz2, ?_, ?_⟩
          · exact Finset.mem_union_right _ (by rw [Sym2.eq_swap]; exact hmem1)
          · exact Finset.mem_union_right _ hmem2
        g2_inv := fun d heq => by
          injection heq with hd; subst hd
          refine ⟨hP2_len, hP2_nd, hu2_nmem, ?_, hd2.2.2.2.2.1, ?_, ?_⟩
          · rw [hP2_last]; exact hd2.2.2.2.1
          · rw [hP2_last]; exact Finset.mem_union_left _ hd2.2.2.2.2.2.1
          · exact Finset.mem_union_left _ hd2.2.2.2.2.2.2
        limb_inv := hG.limb_inv
        no_singleton_g1 := fun hnone => by simp [s2] at hnone
        g12_disj := fun d1 h1 d2'' h2'' => by
          injection h1 with hd1; subst hd1
          injection h2'' with hd2''; subst hd2''
          have hw2_mem : d2.bluePath.getLast! ∈ s.V2 := by
            change d2.bluePath.getLast! ∈ s.g2.elim ∅ (fun d => insert d.u2 d.bluePath.toFinset)
            rw [hg2]; simp only [Option.elim_some]
            exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hne))
          have hu2_mem : d2.u2 ∈ s.V2 := by
            change d2.u2 ∈ s.g2.elim ∅ (fun d => insert d.u2 d.bluePath.toFinset)
            rw [hg2]; simp only [Option.elim_some]; exact Finset.mem_insert_self _ _
          have hnot_mem : ∀ b, b ∈ s.U12 → s(x, b) ∉ s.R12 ∪ R2' := by
            intro b hb hm
            rcases Finset.mem_union.mp hm with hmS | hm2
            · exact Finset.disjoint_left.mp hdisj_U12 (Finset.mem_union_right _ (mem_vertsOf hmS (Sym2.mem_mk_left x b))) hx_mem
            · exact Finset.disjoint_left.mp hdisj_U12 hb (hd2'_R2 (mem_vertsOf hm2 (Sym2.mem_mk_right x b)))
          change s(([x] : List ℕ).head!, d2_new.bluePath.getLast!) ∉ _ ∧
            s(([x] : List ℕ).head!, d2_new.u2) ∉ _ ∧
            s(([x] : List ℕ).getLast!, d2_new.bluePath.getLast!) ∉ _ ∧
            s(([x] : List ℕ).getLast!, d2_new.u2) ∉ _
          have hgl1 : ([x] : List ℕ).getLast! = x := rfl
          have hhd1 : ([x] : List ℕ).head! = x := rfl
          have hlast2 : d2_new.bluePath.getLast! = d2.bluePath.getLast! := hP2_last
          rw [hgl1, hhd1, hlast2]
          exact ⟨hnot_mem _ (hV2_s hw2_mem), hnot_mem _ (hV2_s hu2_mem),
                 hnot_mem _ (hV2_s hw2_mem), hnot_mem _ (hV2_s hu2_mem)⟩
        disj_0_12 := by rw [hU12_new]; exact Finset.disjoint_union_right.mpr ⟨hG.disj_0_12, hdisj_U0⟩
        disj_0_L := hG.disj_0_L
        disj_12_L := by rw [hU12_new]; exact Finset.disjoint_union_left.mpr ⟨hG.disj_12_L, hdisj_VL.symm⟩
        disj_V1_V2 := by
          rw [hV1_new, hV2_new, Finset.disjoint_singleton_left, Finset.mem_union]
          rintro (hxS | hxB)
          · exact Finset.disjoint_left.mp hdisj_U12 (hV2_s hxS) hx_mem
          · exact hu2 (List.mem_toFinset.mp hxB)
        R0_valid := hG.R0_valid
        R12_valid := fun e he => by
          rcases Finset.mem_union.mp he with hs | h2
          · exact hG.R12_valid e hs
          · exact hvR2 e h2
        R_eq := by rw [hR, hG.R_eq]; exact finset_u4_rearrange s.R0 s.R12 s.RL R2'
        B_eq := hB_goal
        r0_card := hG.r0_card
        r12_card := by
          have hsV1 : s.V1 = ∅ := by simp [GoodData.V1, hg1]
          have hcV : s2.V1.card + s2.V2.card = s.V1.card + s.V2.card + (d2'.bluePath.length + 1) := by
            rw [hV1_new, hV2_new, hsV1, Finset.card_empty, Finset.card_singleton,
                Finset.card_union_of_disjoint hdV2, List.toFinset_card_of_nodup hnd]; omega
          change (s.R12 ∪ R2').card ≤ ceil25 (s2.V1.card + s2.V2.card)
          rw [hcV, ceil25_add_of_dvd (Or.inl h5_12)]
          exact (Finset.card_union_le _ _).trans (Nat.add_le_add hG.r12_card hcR2)
        div_cond := Or.inl h5_0 }
  · have hsV1 : s.V1 = ∅ := by simp [GoodData.V1, hg1]
    simp only [s2, GoodData.ess]
    rw [hV1_new, hV2_new, hsV1, Finset.card_empty, Finset.card_singleton,
        Finset.card_union_of_disjoint hdV2, List.toFinset_card_of_nodup hnd]
    change s.V0.card + 1 + (s.V2.card + d2'.bluePath.length) + s.VL.card =
      s.V0.card + 0 + s.V2.card + s.VL.card + (d2'.bluePath.length + 1)
    omega

private lemma glue_simple2_some_card_bound {n bound : ℕ} (hb : bound = n - 1 + ceil25 n)
    {R B R_H B_H : Finset (Sym2 ℕ)} {s : GoodData} {d2 d2' : G2Data} {R2' : Finset (Sym2 ℕ)}
    (hG : GoodInv R_H B_H s) (hg2 : s.g2 = some d2) (h5_ess : 5 ∣ s.ess)
    (hcR2 : R2'.card ≤ ceil25 (d2'.bluePath.length + 1))
    (hR : R = R_H ∪ R2') (hB : B = B_H ∪ pathEdges d2'.bluePath)
    (hle : s.ess + (d2'.bluePath.length + 1) ≤ n) :
    R.card + B.card + 1 < bound := by
  have hd2 := hG.g2_inv d2 hg2
  have hR_H := hG.R_card_le
  have hB_H := hG.B_card_le_of_g2 hg2
  have h3_ess : 3 ≤ s.ess := by
    rw [GoodData.ess, hG.V2_card, hg2]; simp only [Option.elim_some]; have := hd2.1; omega
  have hB2' : (pathEdges d2'.bluePath).card ≤ d2'.bluePath.length - 1 := pathEdges_card_le d2'.bluePath
  have hR_le : R.card ≤ R_H.card + R2'.card := by rw [hR]; exact Finset.card_union_le _ _
  have hB_le : B.card ≤ B_H.card + (pathEdges d2'.bluePath).card := by rw [hB]; exact Finset.card_union_le _ _
  have hc25 := ceil25_mono hle
  rw [ceil25_add_of_dvd (Or.inl h5_ess)] at hc25
  rw [hb]; omega

lemma glue_simple2_some_g1_some {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) :
    ∀ (R B R_H B_H : Finset (Sym2 ℕ)) (s : GoodData) (d1 : G1Data) (d2 d2' : G2Data) (R2' : Finset (Sym2 ℕ)),
      IsVeryGoodInv R_H B_H s → s.g2 = some d2 → s.g1 = some d1 →
      2 ≤ d2'.bluePath.length → d2'.bluePath.Nodup → d2'.u2 ∉ d2'.bluePath →
      d2'.z2 ≠ d2'.bluePath.getLast! → d2'.z2 ≠ d2'.u2 →
      s(d2'.bluePath.getLast!, d2'.u2) ∈ R2' → s(d2'.u2, d2'.z2) ∈ R2' →
      (∀ e ∈ R2', ¬ e.IsDiag) →
      R2'.card ≤ ceil25 (d2'.bluePath.length + 1) →
      Disjoint s.vertsAll (insert d2'.u2 d2'.bluePath.toFinset ∪ vertsOf R2') →
      R = R_H ∪ R2' → B = B_H ∪ pathEdges d2'.bluePath →
      s.ess + (d2'.bluePath.length + 1) ≤ n →
      Forces n bound (fun R2 B2 => ∃ s2, GoodInv R2 B2 s2 ∧
        s2.ess = s.ess + (d2'.bluePath.length + 1) ∧ s2.g1.isSome) R B := by
  intro R B R_H B_H s d1 d2 d2' R2' hVG hg2 hg1 hlen hnd hu2 hz1 hz2 hmem1 hmem2 hvR2 hcR2 hdisj hR hB hle
  have hG := hVG.1
  have h5_0 := hVG.2.1
  have h5_12 := hVG.2.2
  have h5_ess : 5 ∣ s.ess := by
    rw [GoodData.ess, hG.VL_card]
    cases hl : s.limb with
    | none => simp only [Option.elim_none, add_zero, add_assoc]; exact Nat.dvd_add h5_0 h5_12
    | some _ =>
      simp only [Option.elim_some]
      rw [add_assoc s.V0.card s.V1.card s.V2.card]
      exact Nat.dvd_add (Nat.dvd_add h5_0 h5_12) ⟨1, rfl⟩
  let V2' := insert d2'.u2 d2'.bluePath.toFinset
  have h_U_disj : ∀ (X : Finset ℕ), X ⊆ s.vertsAll → Disjoint X (V2' ∪ vertsOf R2') :=
    fun X hX => Finset.disjoint_of_subset_left hX hdisj
  have hd2'_V2 : V2' ⊆ V2' ∪ vertsOf R2' := Finset.subset_union_left
  have hd2'_R2 : vertsOf R2' ⊆ V2' ∪ vertsOf R2' := Finset.subset_union_right
  have hne' : d2'.bluePath ≠ [] := fun heq => by simp [heq] at hlen
  have hd2 := hG.g2_inv d2 hg2
  have hd1 := hG.g1_inv d1 hg1
  have hne : d2.bluePath ≠ [] := fun heq => by have := hd2.1; simp [heq] at this
  let z := d2'.bluePath.getLast!
  let x := d2'.u2
  let u2' := d2.bluePath.head!
  have hz_mem : z ∈ V2' ∪ vertsOf R2' :=
    hd2'_V2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hne')))
  have hx_mem : x ∈ V2' ∪ vertsOf R2' := hd2'_V2 (Finset.mem_insert_self _ _)
  have hz2'_mem : d2'.z2 ∈ V2' ∪ vertsOf R2' :=
    hd2'_R2 (mem_vertsOf hmem2 (Sym2.mem_mk_right x d2'.z2))
  have hu2'_mem : u2' ∈ s.vertsAll :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (by
        simp only [GoodData.V2, hg2, Option.elim_some]
        exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (head!_mem_of_ne_nil hne))))))
  have hzu2' : z ≠ u2' := fun heq => Finset.disjoint_left.mp hdisj hu2'_mem (heq ▸ hz_mem)
  have hxz : x ≠ z := fun heq => hu2 (by dsimp only [x] at heq; rw [heq]; exact getLast!_mem_of_ne_nil hne')
  have hxu2' : x ≠ u2' := fun heq => Finset.disjoint_left.mp hdisj hu2'_mem (heq ▸ hx_mem)
  have hz2'z : d2'.z2 ≠ z := hz1
  have hz2'u2' : d2'.z2 ≠ u2' := fun heq => Finset.disjoint_left.mp hdisj hu2'_mem (heq ▸ hz2'_mem)
  have hxz2' : x ≠ d2'.z2 := hz2.symm
  have hnotR1 : s(z, u2') ∉ R := by
    intro hm; rw [hR] at hm
    rcases Finset.mem_union.mp hm with hmH | hm2
    · exact Finset.disjoint_left.mp hdisj (supp_subset_vertsAll hG (mem_supp_of_mem_R hmH (Sym2.mem_mk_left z u2'))) hz_mem
    · exact Finset.disjoint_left.mp hdisj hu2'_mem (hd2'_R2 (mem_vertsOf hm2 (Sym2.mem_mk_right z u2')))
  have hnotB1 : s(z, u2') ∉ B := by
    intro hm; rw [hB] at hm
    rcases Finset.mem_union.mp hm with hmH | hm2
    · exact Finset.disjoint_left.mp hdisj (supp_subset_vertsAll hG (mem_supp_of_mem_B hmH (Sym2.mem_mk_left z u2'))) hz_mem
    · exact Finset.disjoint_left.mp hdisj hu2'_mem (hd2'_V2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (mem_pathEdges_mem hm2 (Sym2.mem_mk_right z u2')))))
  have hcard_base : R.card + B.card + 1 < bound :=
    glue_simple2_some_card_bound hb hG hg2 h5_ess hcR2 hR hB hle
  refine Forces.forceBlue2End hzu2' hnotR1 hnotB1 (by omega) hxz hxu2' hz2'z hz2'u2' hxz2'
    (by rw [hR]; exact Finset.mem_union_right _ hmem1) (by rw [hR]; exact Finset.mem_union_right _ hmem2) ?_
  let P2_new := d2'.bluePath ++ d2.bluePath
  have hP2_len : 2 ≤ P2_new.length := by simp only [P2_new, List.length_append]; omega
  have hP2_nd : P2_new.Nodup := by
    refine List.nodup_append.mpr ⟨hnd, hd2.2.1, ?_⟩
    intro a ha b hb heq; subst heq
    have ha' : a ∈ V2' ∪ vertsOf R2' := hd2'_V2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr ha))
    have hb' : a ∈ s.vertsAll := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (by simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hb)))))
    exact Finset.disjoint_left.mp hdisj hb' ha'
  have hu2_nmem : d2.u2 ∉ P2_new := by
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · have ha' : d2.u2 ∈ V2' ∪ vertsOf R2' := hd2'_V2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h1))
      have hb' : d2.u2 ∈ s.vertsAll := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (by simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_self _ _))))
      exact Finset.disjoint_left.mp hdisj hb' ha'
    · exact hd2.2.2.1 h2
  have hP2_last : P2_new.getLast! = d2.bluePath.getLast! := append_getLast! hne
  have hP2_edges : pathEdges P2_new = insert s(z, u2') (pathEdges d2'.bluePath ∪ pathEdges d2.bluePath) :=
    pathEdges_append_bang hne' hne
  let d2_new : G2Data := ⟨P2_new, d2.u2, d2.z2⟩
  have hdisj_U12 := h_U_disj s.U12 (fun v hv => by simp [GoodData.vertsAll, hv])
  have hdisj_U0 := h_U_disj s.U0 (fun v hv => by simp [GoodData.vertsAll, hv])
  have hdisj_VL := h_U_disj s.VL (fun v hv => by simp [GoodData.vertsAll, hv])
  have hV1_s : s.V1 ⊆ s.U12 := fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ hv)
  have hV2_s : s.V2 ⊆ s.U12 := fun v hv => Finset.mem_union_left _ (Finset.mem_union_right _ hv)
  have hdV2 : Disjoint s.V2 d2'.bluePath.toFinset :=
    hdisj_U12.mono hV2_s (fun v hv => hd2'_V2 (Finset.mem_insert_of_mem hv))
  let v1 := d1.verts.head!
  have hv1_mem : v1 ∈ s.vertsAll :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (by simp only [GoodData.V1, hg1, Option.elim_some]; exact List.mem_toFinset.mpr (head!_mem_of_ne_nil hd1.1)))))
  have hr1_mem : d1.r1 ∈ s.vertsAll :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (mem_vertsOf hd1.2.2.2.2.1 (Sym2.mem_mk_right v1 d1.r1))))
  have hxv1 : x ≠ v1 := fun heq => Finset.disjoint_left.mp hdisj hv1_mem (heq ▸ hx_mem)
  have hzv1 : z ≠ v1 := fun heq => Finset.disjoint_left.mp hdisj hv1_mem (heq ▸ hz_mem)
  have hr1x : d1.r1 ≠ x := fun heq => Finset.disjoint_left.mp hdisj hr1_mem (heq ▸ hx_mem)
  have hr1v1 : d1.r1 ≠ v1 := hd1.2.2.1
  have hzr1 : z ≠ d1.r1 := fun heq => Finset.disjoint_left.mp hdisj hr1_mem (heq ▸ hz_mem)
  have hnotR2 : s(x, v1) ∉ R := by
    intro hm; rw [hR] at hm
    rcases Finset.mem_union.mp hm with hmH | hm2
    · exact Finset.disjoint_left.mp hdisj (supp_subset_vertsAll hG (mem_supp_of_mem_R hmH (Sym2.mem_mk_left x v1))) hx_mem
    · exact Finset.disjoint_left.mp hdisj hv1_mem (hd2'_R2 (mem_vertsOf hm2 (Sym2.mem_mk_right x v1)))
  have hnotB2 : s(x, v1) ∉ insert s(z, u2') B := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hmB
    · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxz h1
      · exact hxu2' h1
    · rw [hB] at hmB
      rcases Finset.mem_union.mp hmB with hmH | hm2
      · exact Finset.disjoint_left.mp hdisj (supp_subset_vertsAll hG (mem_supp_of_mem_B hmH (Sym2.mem_mk_left x v1))) hx_mem
      · exact Finset.disjoint_left.mp hdisj hv1_mem (hd2'_V2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (mem_pathEdges_mem hm2 (Sym2.mem_mk_right x v1)))))
  have hcard_ins : R.card + (insert s(z, u2') B).card < bound := by
    rw [Finset.card_insert_of_notMem hnotB1]; exact hcard_base
  refine Forces.forceBlue1Ends hxv1 hnotR2 hnotB2 hcard_ins hxz.symm hzv1 hr1x hr1v1 hzr1
    (by rw [hR]; exact Finset.mem_union_right _ hmem1)
    (by rw [hR]; exact Finset.mem_union_left _ (by rw [hG.R_eq]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hd1.2.2.2.2.1))) ?_
  let P1_new := x :: d1.verts
  let d1_new : G1Data := ⟨P1_new, d2'.z2, d1.r2⟩
  let s2 : GoodData := { s with g1 := some d1_new, g2 := some d2_new, R12 := s.R12 ∪ R2' }
  have hP1_nd : P1_new.Nodup := List.nodup_cons.mpr ⟨fun hm =>
    Finset.disjoint_left.mp hdisj_U12 (hV1_s (by simp only [GoodData.V1, hg1, Option.elim_some]; exact List.mem_toFinset.mpr hm)) hx_mem, hd1.2.1⟩
  have hV1_new : s2.V1 = insert x s.V1 := by
    have h1 : s2.V1 = P1_new.toFinset := rfl
    have h2 : s.V1 = d1.verts.toFinset := by simp [GoodData.V1, hg1]
    rw [h1, h2]; simp [P1_new]
  have hV2_new : s2.V2 = s.V2 ∪ d2'.bluePath.toFinset := by
    have h1 : s2.V2 = insert d2.u2 P2_new.toFinset := rfl
    have h2 : s.V2 = insert d2.u2 d2.bluePath.toFinset := by simp [GoodData.V2, hg2]
    rw [h1, h2]; simp only [P2_new, List.toFinset_append]
    exact finset_ins_union_list d2.u2 d2'.bluePath.toFinset d2.bluePath.toFinset
  have hU12_new : s2.U12 = s.U12 ∪ (V2' ∪ vertsOf R2') := by
    have h1 : s2.U12 = s2.V1 ∪ s2.V2 ∪ vertsOf (s.R12 ∪ R2') := rfl
    rw [h1, hV1_new, hV2_new, vertsOf_union]
    exact finset_u12_g12_rearrange x s.V1 s.V2 d2'.bluePath.toFinset (vertsOf s.R12) (vertsOf R2')
  have hdV1x : x ∉ s.V1 := fun hm => Finset.disjoint_left.mp hdisj_U12 (hV1_s hm) hx_mem
  have hB_goal : insert s(x, v1) (insert s(z, u2') B) = s2.B0 ∪ s2.B1 ∪ s2.B2 ∪ s2.BL := by
    rw [hB, hG.B_eq]
    have hB1 : s2.B1 = insert s(x, v1) (pathEdges d1.verts) := by
      change pathEdges (x :: d1.verts) = _
      cases hdt : d1.verts with
      | nil => exact absurd hdt hd1.1
      | cons a t => simp [pathEdges, v1, hdt]
    have hsB1 : s.B1 = pathEdges d1.verts := by simp [GoodData.B1, hg1]
    have hB2 : s2.B2 = pathEdges P2_new := rfl
    have hsB2 : s.B2 = pathEdges d2.bluePath := by simp [GoodData.B2, hg2]
    change insert s(x, v1) (insert s(z, u2') ((s.B0 ∪ s.B1 ∪ s.B2 ∪ s.BL) ∪ pathEdges d2'.bluePath)) =
      s.B0 ∪ s2.B1 ∪ s2.B2 ∪ s.BL
    rw [hB1, hsB1, hB2, hsB2, hP2_edges]
    exact finset_b_rearrange_g12 s(x, v1) s(z, u2') s.B0 (pathEdges d1.verts)
      (pathEdges d2.bluePath) (pathEdges d2'.bluePath) s.BL
  refine Forces.pure ⟨s2, ?_, ?_, rfl⟩
  · refine
      { g0_nodup := hG.g0_nodup
        g1_inv := fun d heq => by
          injection heq with hd; subst hd
          refine ⟨by simp [P1_new], hP1_nd, hz2, ?_, ?_, ?_⟩
          · rw [show P1_new.getLast! = d1.verts.getLast! from cons_getLast! x hd1.1]; exact hd1.2.2.2.1
          · exact Finset.mem_union_right _ hmem2
          · rw [show P1_new.getLast! = d1.verts.getLast! from cons_getLast! x hd1.1]; exact Finset.mem_union_left _ hd1.2.2.2.2.2
        g2_inv := fun d heq => by
          injection heq with hd; subst hd
          refine ⟨hP2_len, hP2_nd, hu2_nmem, ?_, hd2.2.2.2.2.1, ?_, ?_⟩
          · rw [hP2_last]; exact hd2.2.2.2.1
          · rw [hP2_last]; exact Finset.mem_union_left _ hd2.2.2.2.2.2.1
          · exact Finset.mem_union_left _ hd2.2.2.2.2.2.2
        limb_inv := hG.limb_inv
        no_singleton_g1 := fun hnone => by simp [s2] at hnone
        g12_disj := fun d1' h1' d2'' h2'' => by
          injection h1' with hd1'; subst hd1'
          injection h2'' with hd2''; subst hd2''
          have hold := hG.g12_disj d1 hg1 d2 hg2
          have hw2_mem : d2.bluePath.getLast! ∈ s.V2 := by
            change d2.bluePath.getLast! ∈ s.g2.elim ∅ (fun d => insert d.u2 d.bluePath.toFinset)
            rw [hg2]; simp only [Option.elim_some]
            exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hne))
          have hu2_mem : d2.u2 ∈ s.V2 := by
            change d2.u2 ∈ s.g2.elim ∅ (fun d => insert d.u2 d.bluePath.toFinset)
            rw [hg2]; simp only [Option.elim_some]; exact Finset.mem_insert_self _ _
          have hnot_mem : ∀ b, b ∈ s.U12 → s(x, b) ∉ s.R12 ∪ R2' := by
            intro b hb hm
            rcases Finset.mem_union.mp hm with hmS | hm2
            · exact Finset.disjoint_left.mp hdisj_U12 (Finset.mem_union_right _ (mem_vertsOf hmS (Sym2.mem_mk_left x b))) hx_mem
            · exact Finset.disjoint_left.mp hdisj_U12 hb (hd2'_R2 (mem_vertsOf hm2 (Sym2.mem_mk_right x b)))
          have hnot_old : ∀ a b, a ∈ s.U12 → b ∈ s.U12 → s(a, b) ∉ s.R12 → s(a, b) ∉ s.R12 ∪ R2' := by
            intro a b ha _ hn hm
            rcases Finset.mem_union.mp hm with hmS | hm2
            · exact hn hmS
            · exact Finset.disjoint_left.mp hdisj_U12 ha (hd2'_R2 (mem_vertsOf hm2 (Sym2.mem_mk_left a b)))
          have hd1_last_mem : d1.verts.getLast! ∈ s.U12 :=
            hV1_s (by simp only [GoodData.V1, hg1, Option.elim_some]; exact List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hd1.1))
          change s(P1_new.head!, d2_new.bluePath.getLast!) ∉ _ ∧
            s(P1_new.head!, d2_new.u2) ∉ _ ∧
            s(P1_new.getLast!, d2_new.bluePath.getLast!) ∉ _ ∧
            s(P1_new.getLast!, d2_new.u2) ∉ _
          have hhd1 : P1_new.head! = x := rfl
          have hgl1 : P1_new.getLast! = d1.verts.getLast! := cons_getLast! x hd1.1
          have hgl2 : d2_new.bluePath.getLast! = d2.bluePath.getLast! := hP2_last
          rw [hhd1, hgl1, hgl2]
          exact ⟨hnot_mem _ (hV2_s hw2_mem), hnot_mem _ (hV2_s hu2_mem),
                 hnot_old _ _ hd1_last_mem (hV2_s hw2_mem) hold.2.2.1,
                 hnot_old _ _ hd1_last_mem (hV2_s hu2_mem) hold.2.2.2⟩
        disj_0_12 := by rw [hU12_new]; exact Finset.disjoint_union_right.mpr ⟨hG.disj_0_12, hdisj_U0⟩
        disj_0_L := hG.disj_0_L
        disj_12_L := by rw [hU12_new]; exact Finset.disjoint_union_left.mpr ⟨hG.disj_12_L, hdisj_VL.symm⟩
        disj_V1_V2 := by
          rw [hV1_new, hV2_new, Finset.disjoint_insert_left, Finset.mem_union]
          refine ⟨?_, Finset.disjoint_union_right.mpr ⟨hG.disj_V1_V2, hdisj_U12.mono hV1_s (fun v hv => hd2'_V2 (Finset.mem_insert_of_mem hv))⟩⟩
          rintro (hxS | hxB)
          · exact Finset.disjoint_left.mp hdisj_U12 (hV2_s hxS) hx_mem
          · exact hu2 (List.mem_toFinset.mp hxB)
        R0_valid := hG.R0_valid
        R12_valid := fun e he => by
          rcases Finset.mem_union.mp he with hs | h2
          · exact hG.R12_valid e hs
          · exact hvR2 e h2
        R_eq := by rw [hR, hG.R_eq]; exact finset_u4_rearrange s.R0 s.R12 s.RL R2'
        B_eq := hB_goal
        r0_card := hG.r0_card
        r12_card := by
          have hcV : s2.V1.card + s2.V2.card = s.V1.card + s.V2.card + (d2'.bluePath.length + 1) := by
            rw [hV1_new, hV2_new, Finset.card_insert_of_notMem hdV1x,
                Finset.card_union_of_disjoint hdV2, List.toFinset_card_of_nodup hnd]; omega
          change (s.R12 ∪ R2').card ≤ ceil25 (s2.V1.card + s2.V2.card)
          rw [hcV, ceil25_add_of_dvd (Or.inl h5_12)]
          exact (Finset.card_union_le _ _).trans (Nat.add_le_add hG.r12_card hcR2)
        div_cond := Or.inl h5_0 }
  · have h0 : s2.V0.card = s.V0.card := rfl
    have hL : s2.VL.card = s.VL.card := rfl
    change s2.V0.card + s2.V1.card + s2.V2.card + s2.VL.card =
      s.V0.card + s.V1.card + s.V2.card + s.VL.card + (d2'.bluePath.length + 1)
    rw [h0, hL, hV1_new, hV2_new, Finset.card_insert_of_notMem hdV1x,
        Finset.card_union_of_disjoint hdV2, List.toFinset_card_of_nodup hnd]
    omega

lemma glue_simple2 {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) :
    ∀ (R B R_H B_H : Finset (Sym2 ℕ)) (s : GoodData) (d2' : G2Data) (R2' : Finset (Sym2 ℕ)),
      IsVeryGoodInv R_H B_H s →
      2 ≤ d2'.bluePath.length → d2'.bluePath.Nodup → d2'.u2 ∉ d2'.bluePath →
      d2'.z2 ≠ d2'.bluePath.getLast! → d2'.z2 ≠ d2'.u2 →
      s(d2'.bluePath.getLast!, d2'.u2) ∈ R2' → s(d2'.u2, d2'.z2) ∈ R2' →
      (∀ e ∈ R2', ¬ e.IsDiag) →
      R2'.card ≤ ceil25 (d2'.bluePath.length + 1) →
      Disjoint s.vertsAll (insert d2'.u2 d2'.bluePath.toFinset ∪ vertsOf R2') →
      R = R_H ∪ R2' → B = B_H ∪ pathEdges d2'.bluePath →
      s.ess + (d2'.bluePath.length + 1) ≤ n →
      Forces n bound (fun R2 B2 => ∃ s2, GoodInv R2 B2 s2 ∧
        s2.ess = s.ess + (d2'.bluePath.length + 1) ∧
        (s.g2 = none → s2.g0 = s.g0 ∧ s2.g1 = s.g1 ∧ s2.limb = s.limb ∧ s2.g2 = some d2') ∧
        (s.g2.isSome → s2.g1.isSome)) R B := by
  intro R B R_H B_H s d2' R2' hVG hlen hnd hu2 hz1 hz2 hmem1 hmem2 hvR2 hcR2 hdisj hR hB hle
  cases hg2 : s.g2 with
  | none =>
    exact (glue_simple2_none R B R_H B_H s d2' R2' hVG hg2 hlen hnd hu2 hz1 hz2 hmem1 hmem2 hvR2 hcR2 hdisj hR hB).mono
      (fun _ _ ⟨s2, hs2, hess, hg0, hg1, hlimb, hg2'⟩ =>
        ⟨s2, hs2, hess, fun _ => ⟨hg0, hg1, hlimb, hg2'⟩, fun h => by simp at h⟩)
  | some d2 =>
    cases hg1 : s.g1 with
    | none =>
      exact (glue_simple2_some_g1_none hb R B R_H B_H s d2 d2' R2' hVG hg2 hg1 hlen hnd hu2 hz1 hz2 hmem1 hmem2 hvR2 hcR2 hdisj hR hB hle).mono
        (fun _ _ ⟨s2, hs2, hess, hg1'⟩ => ⟨s2, hs2, hess, fun h => by simp at h, fun _ => hg1'⟩)
    | some d1 =>
      exact (glue_simple2_some_g1_some hb R B R_H B_H s d1 d2 d2' R2' hVG hg2 hg1 hlen hnd hu2 hz1 hz2 hmem1 hmem2 hvR2 hcR2 hdisj hR hB hle).mono
        (fun _ _ ⟨s2, hs2, hess, hg1'⟩ => ⟨s2, hs2, hess, fun h => by simp at h, fun _ => hg1'⟩)

lemma isVeryGoodInv_del_g0 {R_H B_H : Finset (Sym2 ℕ)} {s : GoodData}
    (hVG : IsVeryGoodInv R_H B_H s) :
    let s_del : GoodData := { s with g0 := [], R0 := ∅ }
    IsVeryGoodInv (s.R12 ∪ s.RL) (s.B1 ∪ s.B2 ∪ s.BL) s_del ∧
    s_del.ess + s.V0.card = s.ess ∧
    Disjoint s_del.vertsAll s.U0 := by
  have hG := hVG.1
  have h5_12 := hVG.2.2
  dsimp only
  refine ⟨⟨?_, ?_, h5_12⟩, ?_, ?_⟩
  · refine
      { g0_nodup := List.nodup_nil
        g1_inv := hG.g1_inv
        g2_inv := hG.g2_inv
        limb_inv := hG.limb_inv
        no_singleton_g1 := hG.no_singleton_g1
        g12_disj := hG.g12_disj
        disj_0_12 := by simp [GoodData.U0, GoodData.V0, vertsOf]
        disj_0_L := by simp [GoodData.U0, GoodData.V0, vertsOf]
        disj_12_L := hG.disj_12_L
        disj_V1_V2 := hG.disj_V1_V2
        R0_valid := fun _ h => by simp at h
        R12_valid := hG.R12_valid
        R_eq := by
          change s.R12 ∪ s.RL = ∅ ∪ s.R12 ∪ s.RL
          rw [Finset.empty_union]
        B_eq := by
          change s.B1 ∪ s.B2 ∪ s.BL = pathEdges [] ∪ s.B1 ∪ s.B2 ∪ s.BL
          simp [pathEdges]
        r0_card := by simp
        r12_card := hG.r12_card
        div_cond := Or.inr h5_12 }
  · simp [GoodData.V0]
  · simp only [GoodData.ess, GoodData.V0, List.toFinset_nil, Finset.card_empty, zero_add]
    change s.V1.card + s.V2.card + s.VL.card + s.V0.card =
      s.V0.card + s.V1.card + s.V2.card + s.VL.card
    omega
  · have hU0_del : ({ s with g0 := [], R0 := ∅ } : GoodData).U0 = ∅ := by
      simp [GoodData.U0, GoodData.V0, vertsOf]
    change Disjoint (({ s with g0 := [], R0 := ∅ } : GoodData).U0 ∪ s.U12 ∪ s.VL) s.U0
    rw [hU0_del, Finset.empty_union]
    exact Finset.disjoint_union_left.mpr ⟨hG.disj_0_12.symm, hG.disj_0_L.symm⟩

lemma glue_simple0_none {n bound : ℕ} :
    ∀ (R B R_H B_H : Finset (Sym2 ℕ)) (s : GoodData) (g0' : List ℕ) (R0' : Finset (Sym2 ℕ)),
      IsVeryGoodInv R_H B_H s → s.g0 = [] →
      g0' ≠ [] → g0'.Nodup →
      (∀ e ∈ R0', ¬ e.IsDiag) →
      R0'.card ≤ ceil25 g0'.length - 1 →
      Disjoint s.vertsAll (g0'.toFinset ∪ vertsOf R0') →
      R = R_H ∪ R0' → B = B_H ∪ pathEdges g0' →
      Forces n bound (fun R2 B2 => ∃ s2, GoodInv R2 B2 s2 ∧
        s2.ess = s.ess + g0'.length ∧ s2.g0 ≠ []) R B := by
  intro R B R_H B_H s g0' R0' hVG hg0 hne hnd hvR0 hcR0 hdisj hR hB
  have hG := hVG.1
  have h5_12 := hVG.2.2
  have hsR0 : s.R0 = ∅ := by have hr := hG.r0_card; rw [if_pos hg0] at hr; exact hr
  have hsB0 : s.B0 = ∅ := by simp [GoodData.B0, hg0, pathEdges]
  have hsV0 : s.V0 = ∅ := by simp [GoodData.V0, hg0]
  have h_U_disj : ∀ (X : Finset ℕ), X ⊆ s.vertsAll → Disjoint X (g0'.toFinset ∪ vertsOf R0') :=
    fun X hX => Finset.disjoint_of_subset_left hX hdisj
  have hdisj_U12 := h_U_disj s.U12 (fun v hv => by simp [GoodData.vertsAll, hv])
  have hdisj_VL := h_U_disj s.VL (fun v hv => by simp [GoodData.vertsAll, hv])
  let s1 : GoodData := { s with g0 := g0', R0 := R0' }
  refine Forces.pure ⟨s1, ?_, ?_, hne⟩
  · refine
      { g0_nodup := hnd
        g1_inv := hG.g1_inv
        g2_inv := hG.g2_inv
        limb_inv := hG.limb_inv
        no_singleton_g1 := hG.no_singleton_g1
        g12_disj := hG.g12_disj
        disj_0_12 := by change Disjoint (g0'.toFinset ∪ vertsOf R0') s.U12; exact hdisj_U12.symm
        disj_0_L := by change Disjoint (g0'.toFinset ∪ vertsOf R0') s.VL; exact hdisj_VL.symm
        disj_12_L := hG.disj_12_L
        disj_V1_V2 := hG.disj_V1_V2
        R0_valid := hvR0
        R12_valid := hG.R12_valid
        R_eq := by
          rw [hR, hG.R_eq, hsR0, Finset.empty_union]
          change _ = R0' ∪ s.R12 ∪ s.RL
          ext e; simp only [Finset.mem_union]; tauto
        B_eq := by
          rw [hB, hG.B_eq, hsB0, Finset.empty_union]
          change _ = pathEdges g0' ∪ s.B1 ∪ s.B2 ∪ s.BL
          ext e; simp only [Finset.mem_union]; tauto
        r0_card := by simp [s1, hne, hcR0]
        r12_card := hG.r12_card
        div_cond := Or.inr h5_12 }
  · change g0'.toFinset.card + s.V1.card + s.V2.card + s.VL.card =
      s.V0.card + s.V1.card + s.V2.card + s.VL.card + g0'.length
    rw [hsV0, Finset.card_empty, List.toFinset_card_of_nodup hnd]; omega

lemma glue_simple0_some_red_red {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) :
    ∀ (R B R_H B_H : Finset (Sym2 ℕ)) (s : GoodData) (g0' : List ℕ) (R0' : Finset (Sym2 ℕ)),
      IsVeryGoodInv R_H B_H s → s.g0 ≠ [] →
      g0' ≠ [] → g0'.Nodup →
      (∀ e ∈ R0', ¬ e.IsDiag) →
      R0'.card ≤ ceil25 g0'.length - 1 →
      Disjoint s.vertsAll (g0'.toFinset ∪ vertsOf R0') →
      R = R_H ∪ R0' → B = B_H ∪ pathEdges g0' →
      s.ess + g0'.length ≤ n →
      R.card + B.card + 2 < bound →
      s(g0'.head!, s.g0.head!) ∉ R →
      s(g0'.getLast!, s.g0.getLast!) ∉ insert s(g0'.head!, s.g0.head!) R →
      Forces n bound (fun R2 B2 => ∃ s2, GoodInv R2 B2 s2 ∧
        s2.ess = s.ess + g0'.length ∧
        (2 ≤ g0'.length → s2.g0 ≠ [] ∨ s2.g1.isSome ∨ s2.limb.isSome) ∧
        (s2.g0 ≠ [] ∨ s2.g1.isSome ∨ s2.limb.isSome ∨
          (∃ d2, s2.g2 = some d2 ∧ d2.z2 = d2.bluePath.head!)))
        (insert s(g0'.getLast!, s.g0.getLast!) (insert s(g0'.head!, s.g0.head!) R)) B := by
  intro R B R_H B_H s g0' R0' hVG hg0 hne hnd hvR0 hcR0 hdisj hR hB hle hcard_base hnotR1 hnotR2
  have hG := hVG.1
  have h5_0 := hVG.2.1
  have hg0_len5 : 5 ≤ s.g0.length := GoodInv.g0_length_ge_five hVG hg0
  have hg0'_V : g0'.toFinset ⊆ g0'.toFinset ∪ vertsOf R0' := Finset.subset_union_left
  have hg0'_R : vertsOf R0' ⊆ g0'.toFinset ∪ vertsOf R0' := Finset.subset_union_right
  let x := g0'.head!
  let y := g0'.getLast!
  let u0 := s.g0.head!
  let u0' := s.g0.getLast!
  have hx_mem : x ∈ g0'.toFinset ∪ vertsOf R0' := hg0'_V (List.mem_toFinset.mpr (head!_mem_of_ne_nil hne))
  have hy_mem : y ∈ g0'.toFinset ∪ vertsOf R0' := hg0'_V (List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hne))
  have hu0_mem : u0 ∈ s.vertsAll :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (List.mem_toFinset.mpr (head!_mem_of_ne_nil hg0))))
  have hu0'_mem : u0' ∈ s.vertsAll :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hg0))))
  have hxu0 : x ≠ u0 := fun heq => Finset.disjoint_left.mp hdisj hu0_mem (heq ▸ hx_mem)
  have hyu0' : y ≠ u0' := fun heq => Finset.disjoint_left.mp hdisj hu0'_mem (heq ▸ hy_mem)
  have hyu0 : y ≠ u0 := fun heq => Finset.disjoint_left.mp hdisj hu0_mem (heq ▸ hy_mem)
  have hxu0' : x ≠ u0' := fun heq => Finset.disjoint_left.mp hdisj hu0'_mem (heq ▸ hx_mem)
  have hu0_ne : u0 ≠ u0' := head!_ne_getLast!_of_nodup hG.g0_nodup (by omega)
  have hdel := isVeryGoodInv_del_g0 hVG
  let s_del : GoodData := { s with g0 := [], R0 := ∅ }
  have hVG_del : IsVeryGoodInv (s.R12 ∪ s.RL) (s.B1 ∪ s.B2 ∪ s.BL) s_del := hdel.1
  have hdisj_del : Disjoint s_del.vertsAll (s.U0 ∪ (g0'.toFinset ∪ vertsOf R0')) :=
    Finset.disjoint_union_right.mpr ⟨hdel.2.2,
      Finset.disjoint_of_subset_left (by
        have hsd : s_del.vertsAll = s.U12 ∪ s.VL := by
          change s_del.U0 ∪ s_del.U12 ∪ s_del.VL = s.U12 ∪ s.VL
          have h0 : s_del.U0 = ∅ := by simp [s_del, GoodData.U0, GoodData.V0, vertsOf]
          have h12 : s_del.U12 = s.U12 := rfl
          have hL : s_del.VL = s.VL := rfl
          rw [h0, h12, hL, Finset.empty_union]
        rw [hsd]; exact Finset.union_subset (fun v hv => by simp [GoodData.vertsAll, hv])
          (fun v hv => by simp [GoodData.vertsAll, hv])) hdisj⟩
  have hR0_del : s.R0.card ≤ ceil25 s.g0.length - 1 := by
    have hr := hG.r0_card; rw [if_neg hg0] at hr; exact hr
  have hc_0_pos : 1 ≤ ceil25 s.g0.length := by simp only [ceil25]; omega
  have hc_0'_pos : 1 ≤ ceil25 g0'.length := by
    have := List.length_pos_of_ne_nil hne; simp only [ceil25]; omega
  have hR0_sum : s.R0.card + R0'.card ≤ ceil25 (g0'.length + s.g0.length) - 2 := by
    rw [ceil25_add_of_dvd (Or.inr (by rw [← hG.V0_card]; exact h5_0))]; omega
  have hcard_r2 : (insert s(y, u0') (insert s(x, u0) R)).card + B.card < bound := by
    rw [Finset.card_insert_of_notMem hnotR2, Finset.card_insert_of_notMem hnotR1]; omega
  by_cases hlen2 : 2 ≤ g0'.length
  · have hxy : x ≠ y := head!_ne_getLast!_of_nodup hnd hlen2
    have hnotR3 : s(y, u0) ∉ insert s(y, u0') (insert s(x, u0) R) := by
      intro hm
      rcases Finset.mem_insert.mp hm with heq | hm1
      · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hu0_ne h2
        · exact hyu0' h1
      · rcases Finset.mem_insert.mp hm1 with heq | hmR
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hxy h1.symm
          · exact hyu0 h1
        · rw [hR] at hmR
          rcases Finset.mem_union.mp hmR with hmH | hm0
          · exact Finset.disjoint_left.mp hdisj (supp_subset_vertsAll hG (mem_supp_of_mem_R hmH (Sym2.mem_mk_left y u0))) hy_mem
          · exact Finset.disjoint_left.mp hdisj hu0_mem (hg0'_R (mem_vertsOf hm0 (Sym2.mem_mk_right y u0)))
    have hnotB3 : s(y, u0) ∉ B := by
      intro hm; rw [hB] at hm
      rcases Finset.mem_union.mp hm with hmH | hm0
      · exact Finset.disjoint_left.mp hdisj (supp_subset_vertsAll hG (mem_supp_of_mem_B hmH (Sym2.mem_mk_left y u0))) hy_mem
      · exact Finset.disjoint_left.mp hdisj hu0_mem (hg0'_V (List.mem_toFinset.mpr (mem_pathEdges_mem hm0 (Sym2.mem_mk_right y u0))))
    refine Forces.forceBlue1Ends hyu0 hnotR3 hnotB3 hcard_r2 hyu0'.symm hu0_ne.symm hxy hxu0 hxu0'.symm
      (by rw [show s(u0', y) = s(y, u0') from Sym2.eq_swap]; exact Finset.mem_insert_self _ _)
      (by rw [show s(u0, x) = s(x, u0) from Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) ?_
    let P1 := g0' ++ s.g0
    let d1' : G1Data := ⟨P1, u0, y⟩
    let R1' := insert s(y, u0') (insert s(x, u0) (s.R0 ∪ R0'))
    have hP1_ne : P1 ≠ [] := List.append_ne_nil_of_left_ne_nil hne _
    have hP1_nd : P1.Nodup := List.nodup_append.mpr ⟨hnd, hG.g0_nodup, fun a ha b hb heq => by
      subst heq
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hb))))
        (hg0'_V (List.mem_toFinset.mpr ha))⟩
    have hP1_len : 2 ≤ P1.length := by simp only [P1, List.length_append]; omega
    have hP1_head : P1.head! = x := append_head! hne
    have hP1_last : P1.getLast! = u0' := append_getLast! hg0
    have hR1'_valid : ∀ e ∈ R1', ¬ e.IsDiag := fun e he => by
      rcases Finset.mem_insert.mp he with rfl | he1
      · exact Sym2.mk_isDiag_iff.not.mpr hyu0'
      · rcases Finset.mem_insert.mp he1 with rfl | he2
        · exact Sym2.mk_isDiag_iff.not.mpr hxu0
        · rcases Finset.mem_union.mp he2 with hS | h0
          · exact hG.R0_valid e hS
          · exact hvR0 e h0
    have hR1'_card : R1'.card ≤ ceil25 P1.length := by
      simp only [P1, List.length_append]
      dsimp only [R1']
      have hv2 : 2 ≤ ceil25 (g0'.length + s.g0.length) := by simp only [ceil25]; omega
      have c1 := Finset.card_insert_le s(y, u0') (insert s(x, u0) (s.R0 ∪ R0'))
      have c2 := Finset.card_insert_le s(x, u0) (s.R0 ∪ R0')
      have c3 := Finset.card_union_le s.R0 R0'
      omega
    have hV_sub : P1.toFinset ∪ vertsOf R1' ⊆ s.U0 ∪ (g0'.toFinset ∪ vertsOf R0') := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvP | hvR
      · rcases List.mem_append.mp (List.mem_toFinset.mp hvP) with h1 | h2
        · exact Finset.mem_union_right _ (hg0'_V (List.mem_toFinset.mpr h1))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr h2))
      · dsimp only [R1'] at hvR; rw [vertsOf_insert, vertsOf_insert, vertsOf_union] at hvR
        rcases Finset.mem_union.mp hvR with h1 | h2
        · rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp h1) with rfl | rfl
          · exact Finset.mem_union_right _ hy_mem
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hg0)))
        · rcases Finset.mem_union.mp h2 with h3 | h4
          · rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp h3) with rfl | rfl
            · exact Finset.mem_union_right _ hx_mem
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (head!_mem_of_ne_nil hg0)))
          · rcases Finset.mem_union.mp h4 with h5 | h6
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ h5)
            · exact Finset.mem_union_right _ (hg0'_R h6)
    have hR_arg : insert s(y, u0') (insert s(x, u0) R) = (s.R12 ∪ s.RL) ∪ R1' := by
      rw [hR, hG.R_eq]
      exact finset_r_del_g0 s.R0 s.R12 s.RL R0' s(y, u0') s(x, u0)
    have hB_arg : insert s(y, u0) B = (s.B1 ∪ s.B2 ∪ s.BL) ∪ pathEdges P1 := by
      rw [hB, hG.B_eq, pathEdges_append_bang hne hg0]
      exact finset_b1_del_g0 s(y, u0) s.B0 s.B1 s.B2 s.BL (pathEdges g0')
    have hess_eq : s_del.ess + s.g0.length = s.ess := by
      rw [← hG.V0_card]; exact hdel.2.1
    have h_glue := glue_simple1 hb (insert s(y, u0') (insert s(x, u0) R)) (insert s(y, u0) B)
      (s.R12 ∪ s.RL) (s.B1 ∪ s.B2 ∪ s.BL) s_del d1' R1' hVG_del hP1_ne hP1_nd hP1_len
      (by rw [hP1_head]; exact hxu0.symm) (by rw [hP1_last]; exact hyu0')
      (by rw [hP1_head]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (by rw [hP1_last, Sym2.eq_swap]; exact Finset.mem_insert_self _ _)
      hR1'_valid hR1'_card (Finset.disjoint_of_subset_right hV_sub hdisj_del) hR_arg hB_arg
      (by show s_del.ess + (g0' ++ s.g0).length ≤ n; rw [List.length_append]; omega)
    exact h_glue.mono (fun _ _ ⟨s2, hs2, hess, hg1s⟩ => by
      dsimp only [d1', P1] at hess; rw [List.length_append] at hess
      exact ⟨s2, hs2, by omega, fun _ => Or.inr (Or.inl hg1s), Or.inr (Or.inl hg1s)⟩)
  · have hg0'_1 : g0'.length = 1 := by have := List.length_pos_of_ne_nil hne; omega
    have hy_eq_x : y = x := by
      cases g0' with
      | nil => exact absurd rfl hne
      | cons a t => cases t with | nil => rfl | cons _ _ => simp at hg0'_1
    let d2' : G2Data := ⟨s.g0, x, u0⟩
    let R2' := insert s(x, u0') (insert s(x, u0) (s.R0 ∪ R0'))
    have hR2'_valid : ∀ e ∈ R2', ¬ e.IsDiag := fun e he => by
      rcases Finset.mem_insert.mp he with rfl | he1
      · exact Sym2.mk_isDiag_iff.not.mpr hxu0'
      · rcases Finset.mem_insert.mp he1 with rfl | he2
        · exact Sym2.mk_isDiag_iff.not.mpr hxu0
        · rcases Finset.mem_union.mp he2 with hS | h0
          · exact hG.R0_valid e hS
          · exact hvR0 e h0
    have hR2'_card : R2'.card ≤ ceil25 (s.g0.length + 1) := by
      dsimp only [R2']
      have hm2 : 2 ≤ ceil25 (s.g0.length + 1) := by simp only [ceil25]; omega
      have c1 := Finset.card_insert_le s(x, u0') (insert s(x, u0) (s.R0 ∪ R0'))
      have c2 := Finset.card_insert_le s(x, u0) (s.R0 ∪ R0')
      have c3 := Finset.card_union_le s.R0 R0'
      have hsum1 : g0'.length + s.g0.length = s.g0.length + 1 := by omega
      rw [hsum1] at hR0_sum
      omega
    have hx_nmem_sg0 : x ∉ s.g0 := fun hm =>
      Finset.disjoint_left.mp hdisj
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hm)))) hx_mem
    have hV_sub : insert x s.g0.toFinset ∪ vertsOf R2' ⊆ s.U0 ∪ (g0'.toFinset ∪ vertsOf R0') := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvP | hvR
      · rcases Finset.mem_insert.mp hvP with rfl | h2
        · exact Finset.mem_union_right _ hx_mem
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h2)
      · dsimp only [R2'] at hvR; rw [vertsOf_insert, vertsOf_insert, vertsOf_union] at hvR
        rcases Finset.mem_union.mp hvR with h1 | h2
        · rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp h1) with rfl | rfl
          · exact Finset.mem_union_right _ hx_mem
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hg0)))
        · rcases Finset.mem_union.mp h2 with h3 | h4
          · rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp h3) with rfl | rfl
            · exact Finset.mem_union_right _ hx_mem
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (head!_mem_of_ne_nil hg0)))
          · rcases Finset.mem_union.mp h4 with h5 | h6
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ h5)
            · exact Finset.mem_union_right _ (hg0'_R h6)
    have hB_g0' : pathEdges g0' = ∅ := by
      cases g0' with
      | nil => exact absurd rfl hne
      | cons a t => cases t with | nil => rfl | cons _ _ => simp at hg0'_1
    have hR_arg : insert s(y, u0') (insert s(x, u0) R) = (s.R12 ∪ s.RL) ∪ R2' := by
      rw [hR, hG.R_eq, hy_eq_x]
      exact finset_r_del_g0 s.R0 s.R12 s.RL R0' s(x, u0') s(x, u0)
    have hB_arg : B = (s.B1 ∪ s.B2 ∪ s.BL) ∪ pathEdges s.g0 := by
      rw [hB, hG.B_eq, hB_g0', Finset.union_empty]
      change (s.B0 ∪ s.B1 ∪ s.B2 ∪ s.BL) = (s.B1 ∪ s.B2 ∪ s.BL) ∪ s.B0
      ext e; simp only [Finset.mem_union]; tauto
    have hess_eq : s_del.ess + s.g0.length = s.ess := by
      rw [← hG.V0_card]; exact hdel.2.1
    have h_glue := glue_simple2 hb (insert s(y, u0') (insert s(x, u0) R)) B
      (s.R12 ∪ s.RL) (s.B1 ∪ s.B2 ∪ s.BL) s_del d2' R2' hVG_del
      (show 2 ≤ s.g0.length by omega) hG.g0_nodup hx_nmem_sg0
      hu0_ne hxu0.symm
      (by change s(u0', x) ∈ R2'; rw [show s(u0', x) = s(x, u0') from Sym2.eq_swap]; exact Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      hR2'_valid hR2'_card (Finset.disjoint_of_subset_right hV_sub hdisj_del) hR_arg hB_arg
      (by show s_del.ess + (s.g0.length + 1) ≤ n; omega)
    exact h_glue.mono (fun _ _ ⟨s2, hs2, hess, hnone, hsome⟩ => by
      refine ⟨s2, hs2, ?_, fun h2 => absurd h2 hlen2, ?_⟩
      · have hss : s2.ess = s_del.ess + (s.g0.length + 1) := hess
        omega
      · cases hsg2 : s_del.g2 with
        | none => exact Or.inr (Or.inr (Or.inr ⟨d2', (hnone hsg2).2.2.2, rfl⟩))
        | some _ => exact Or.inr (Or.inl (hsome (by simp [hsg2]))))

lemma glue_simple0_some_red_blue {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) :
    ∀ (R B R_H B_H : Finset (Sym2 ℕ)) (s : GoodData) (g0' : List ℕ) (R0' : Finset (Sym2 ℕ)),
      IsVeryGoodInv R_H B_H s → s.g0 ≠ [] →
      g0' ≠ [] → g0'.Nodup →
      (∀ e ∈ R0', ¬ e.IsDiag) →
      R0'.card ≤ ceil25 g0'.length - 1 →
      Disjoint s.vertsAll (g0'.toFinset ∪ vertsOf R0') →
      R = R_H ∪ R0' → B = B_H ∪ pathEdges g0' →
      s.ess + g0'.length ≤ n →
      Forces n bound (fun R2 B2 => ∃ s2, GoodInv R2 B2 s2 ∧
        s2.ess = s.ess + g0'.length ∧
        (2 ≤ g0'.length → s2.g0 ≠ [] ∨ s2.g1.isSome ∨ s2.limb.isSome) ∧
        (s2.g0 ≠ [] ∨ s2.g1.isSome ∨ s2.limb.isSome ∨
          (∃ d2, s2.g2 = some d2 ∧ d2.z2 = d2.bluePath.head!)))
        (insert s(g0'.head!, s.g0.head!) R) (insert s(g0'.getLast!, s.g0.getLast!) B) := by
  intro R B R_H B_H s g0' R0' hVG hg0 hne hnd hvR0 hcR0 hdisj hR hB hle
  have hG := hVG.1
  have h5_0 := hVG.2.1
  have hg0_len5 : 5 ≤ s.g0.length := GoodInv.g0_length_ge_five hVG hg0
  have hg0'_V : g0'.toFinset ⊆ g0'.toFinset ∪ vertsOf R0' := Finset.subset_union_left
  have hg0'_R : vertsOf R0' ⊆ g0'.toFinset ∪ vertsOf R0' := Finset.subset_union_right
  let x := g0'.head!
  let y := g0'.getLast!
  let u0 := s.g0.head!
  let u0' := s.g0.getLast!
  have hx_mem : x ∈ g0'.toFinset ∪ vertsOf R0' := hg0'_V (List.mem_toFinset.mpr (head!_mem_of_ne_nil hne))
  have hu0_mem : u0 ∈ s.vertsAll :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (head!_mem_of_ne_nil hg0))))
  have hxu0 : x ≠ u0 := fun heq => Finset.disjoint_left.mp hdisj hu0_mem (heq ▸ hx_mem)
  have hdel := isVeryGoodInv_del_g0 hVG
  let s_del : GoodData := { s with g0 := [], R0 := ∅ }
  have hVG_del : IsVeryGoodInv (s.R12 ∪ s.RL) (s.B1 ∪ s.B2 ∪ s.BL) s_del := hdel.1
  have hdisj_del : Disjoint s_del.vertsAll (s.U0 ∪ (g0'.toFinset ∪ vertsOf R0')) :=
    Finset.disjoint_union_right.mpr ⟨hdel.2.2,
      Finset.disjoint_of_subset_left (by
        have hsd : s_del.vertsAll = s.U12 ∪ s.VL := by
          change s_del.U0 ∪ s_del.U12 ∪ s_del.VL = s.U12 ∪ s.VL
          have h0 : s_del.U0 = ∅ := by simp [s_del, GoodData.U0, GoodData.V0, vertsOf]
          have h12 : s_del.U12 = s.U12 := rfl
          have hL : s_del.VL = s.VL := rfl
          rw [h0, h12, hL, Finset.empty_union]
        rw [hsd]; exact Finset.union_subset (fun v hv => by simp [GoodData.vertsAll, hv])
          (fun v hv => by simp [GoodData.vertsAll, hv])) hdisj⟩
  have hR0_del : s.R0.card ≤ ceil25 s.g0.length - 1 := by
    have hr := hG.r0_card; rw [if_neg hg0] at hr; exact hr
  have hc_0_pos : 1 ≤ ceil25 s.g0.length := by simp only [ceil25]; omega
  have hc_0'_pos : 1 ≤ ceil25 g0'.length := by
    have := List.length_pos_of_ne_nil hne; simp only [ceil25]; omega
  have hR0_sum : s.R0.card + R0'.card ≤ ceil25 (g0'.length + s.g0.length) - 2 := by
    rw [ceil25_add_of_dvd (Or.inr (by rw [← hG.V0_card]; exact h5_0))]; omega
  let P1 := g0' ++ s.g0.reverse
  let d1' : G1Data := ⟨P1, u0, x⟩
  let R1' := insert s(x, u0) (s.R0 ∪ R0')
  have hP1_ne : P1 ≠ [] := List.append_ne_nil_of_left_ne_nil hne _
  have hP1_nd : P1.Nodup := List.nodup_append.mpr ⟨hnd, List.nodup_reverse.mpr hG.g0_nodup, fun a ha b hb heq => by
    subst heq
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_reverse.mp hb)))))
      (hg0'_V (List.mem_toFinset.mpr ha))⟩
  have hP1_len : 2 ≤ P1.length := by simp only [P1, List.length_append, List.length_reverse]; omega
  have hP1_head : P1.head! = x := append_head! hne
  have hP1_last : P1.getLast! = u0 := by
    rw [append_getLast! (List.reverse_ne_nil_iff.mpr hg0), reverse_getLast!_eq_head! hg0]
  have hR1'_valid : ∀ e ∈ R1', ¬ e.IsDiag := fun e he => by
    rcases Finset.mem_insert.mp he with rfl | he2
    · exact Sym2.mk_isDiag_iff.not.mpr hxu0
    · rcases Finset.mem_union.mp he2 with hS | h0
      · exact hG.R0_valid e hS
      · exact hvR0 e h0
  have hR1'_card : R1'.card ≤ ceil25 P1.length := by
    simp only [P1, List.length_append, List.length_reverse]
    dsimp only [R1']
    have hv2 : 2 ≤ ceil25 (g0'.length + s.g0.length) := by simp only [ceil25]; omega
    have c2 := Finset.card_insert_le s(x, u0) (s.R0 ∪ R0')
    have c3 := Finset.card_union_le s.R0 R0'
    omega
  have hV_sub : P1.toFinset ∪ vertsOf R1' ⊆ s.U0 ∪ (g0'.toFinset ∪ vertsOf R0') := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvP | hvR
    · rcases List.mem_append.mp (List.mem_toFinset.mp hvP) with h1 | h2
      · exact Finset.mem_union_right _ (hg0'_V (List.mem_toFinset.mpr h1))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_reverse.mp h2)))
    · dsimp only [R1'] at hvR; rw [vertsOf_insert, vertsOf_union] at hvR
      rcases Finset.mem_union.mp hvR with h1 | h2
      · rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp h1) with rfl | rfl
        · exact Finset.mem_union_right _ hx_mem
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (head!_mem_of_ne_nil hg0)))
      · rcases Finset.mem_union.mp h2 with h5 | h6
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h5)
        · exact Finset.mem_union_right _ (hg0'_R h6)
  have hR_arg : insert s(x, u0) R = (s.R12 ∪ s.RL) ∪ R1' := by
    rw [hR, hG.R_eq]
    exact finset_r1_del_g0 s.R0 s.R12 s.RL R0' s(x, u0)
  have hB_arg : insert s(y, u0') B = (s.B1 ∪ s.B2 ∪ s.BL) ∪ pathEdges P1 := by
    rw [hB, hG.B_eq, pathEdges_append_bang hne (List.reverse_ne_nil_iff.mpr hg0),
        reverse_head!_eq_getLast! hg0, pathEdges_reverse]
    exact finset_b1_del_g0 s(y, u0') s.B0 s.B1 s.B2 s.BL (pathEdges g0')
  have hess_eq : s_del.ess + s.g0.length = s.ess := by
    rw [← hG.V0_card]; exact hdel.2.1
  have h_glue := glue_simple1 hb (insert s(x, u0) R) (insert s(y, u0') B)
    (s.R12 ∪ s.RL) (s.B1 ∪ s.B2 ∪ s.BL) s_del d1' R1' hVG_del hP1_ne hP1_nd hP1_len
    (by rw [hP1_head]; exact hxu0.symm) (by rw [hP1_last]; exact hxu0)
    (by rw [hP1_head]; exact Finset.mem_insert_self _ _)
    (by rw [hP1_last, Sym2.eq_swap]; exact Finset.mem_insert_self _ _)
    hR1'_valid hR1'_card (Finset.disjoint_of_subset_right hV_sub hdisj_del) hR_arg hB_arg
    (by show s_del.ess + (g0' ++ s.g0.reverse).length ≤ n
        rw [List.length_append, List.length_reverse]; omega)
  exact h_glue.mono (fun _ _ ⟨s2, hs2, hess, hg1s⟩ => by
    dsimp only [d1', P1] at hess; rw [List.length_append, List.length_reverse] at hess
    exact ⟨s2, hs2, by omega, fun _ => Or.inr (Or.inl hg1s), Or.inr (Or.inl hg1s)⟩)

lemma glue_simple0_some {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) :
    ∀ (R B R_H B_H : Finset (Sym2 ℕ)) (s : GoodData) (g0' : List ℕ) (R0' : Finset (Sym2 ℕ)),
      IsVeryGoodInv R_H B_H s → s.g0 ≠ [] →
      g0' ≠ [] → g0'.Nodup →
      (∀ e ∈ R0', ¬ e.IsDiag) →
      R0'.card ≤ ceil25 g0'.length - 1 →
      Disjoint s.vertsAll (g0'.toFinset ∪ vertsOf R0') →
      R = R_H ∪ R0' → B = B_H ∪ pathEdges g0' →
      s.ess + g0'.length ≤ n →
      Forces n bound (fun R2 B2 => ∃ s2, GoodInv R2 B2 s2 ∧
        s2.ess = s.ess + g0'.length ∧
        (2 ≤ g0'.length → s2.g0 ≠ [] ∨ s2.g1.isSome ∨ s2.limb.isSome) ∧
        (s2.g0 ≠ [] ∨ s2.g1.isSome ∨ s2.limb.isSome ∨
          (∃ d2, s2.g2 = some d2 ∧ d2.z2 = d2.bluePath.head!))) R B := by
  intro R B R_H B_H s g0' R0' hVG hg0 hne hnd hvR0 hcR0 hdisj hR hB hle
  have hG := hVG.1
  have h5_0 := hVG.2.1
  have h5_12 := hVG.2.2
  have hg0_len5 : 5 ≤ s.g0.length := GoodInv.g0_length_ge_five hVG hg0
  have h_U_disj : ∀ (X : Finset ℕ), X ⊆ s.vertsAll → Disjoint X (g0'.toFinset ∪ vertsOf R0') :=
    fun X hX => Finset.disjoint_of_subset_left hX hdisj
  have hg0'_V : g0'.toFinset ⊆ g0'.toFinset ∪ vertsOf R0' := Finset.subset_union_left
  have hg0'_R : vertsOf R0' ⊆ g0'.toFinset ∪ vertsOf R0' := Finset.subset_union_right
  let x := g0'.head!
  let y := g0'.getLast!
  let u0 := s.g0.head!
  let u0' := s.g0.getLast!
  have hx_mem : x ∈ g0'.toFinset ∪ vertsOf R0' := hg0'_V (List.mem_toFinset.mpr (head!_mem_of_ne_nil hne))
  have hy_mem : y ∈ g0'.toFinset ∪ vertsOf R0' := hg0'_V (List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hne))
  have hu0_mem : u0 ∈ s.vertsAll :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (List.mem_toFinset.mpr (head!_mem_of_ne_nil hg0))))
  have hu0'_mem : u0' ∈ s.vertsAll :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hg0))))
  have hxu0 : x ≠ u0 := fun heq => Finset.disjoint_left.mp hdisj hu0_mem (heq ▸ hx_mem)
  have hyu0' : y ≠ u0' := fun heq => Finset.disjoint_left.mp hdisj hu0'_mem (heq ▸ hy_mem)
  have hyu0 : y ≠ u0 := fun heq => Finset.disjoint_left.mp hdisj hu0_mem (heq ▸ hy_mem)
  have hu0_ne : u0 ≠ u0' := head!_ne_getLast!_of_nodup hG.g0_nodup (by omega)
  have hnotR1 : s(x, u0) ∉ R := by
    intro hm; rw [hR] at hm
    rcases Finset.mem_union.mp hm with hmH | hm0
    · exact Finset.disjoint_left.mp hdisj (supp_subset_vertsAll hG (mem_supp_of_mem_R hmH (Sym2.mem_mk_left x u0))) hx_mem
    · exact Finset.disjoint_left.mp hdisj hu0_mem (hg0'_R (mem_vertsOf hm0 (Sym2.mem_mk_right x u0)))
  have hnotB1 : s(x, u0) ∉ B := by
    intro hm; rw [hB] at hm
    rcases Finset.mem_union.mp hm with hmH | hm0
    · exact Finset.disjoint_left.mp hdisj (supp_subset_vertsAll hG (mem_supp_of_mem_B hmH (Sym2.mem_mk_left x u0))) hx_mem
    · exact Finset.disjoint_left.mp hdisj hu0_mem (hg0'_V (List.mem_toFinset.mpr (mem_pathEdges_mem hm0 (Sym2.mem_mk_right x u0))))
  have h5_ess : 5 ∣ s.ess := by
    rw [GoodData.ess, hG.VL_card]
    cases hl : s.limb with
    | none => simp only [Option.elim_none, add_zero, add_assoc]; exact Nat.dvd_add h5_0 h5_12
    | some _ =>
      simp only [Option.elim_some]
      rw [add_assoc s.V0.card s.V1.card s.V2.card]
      exact Nat.dvd_add (Nat.dvd_add h5_0 h5_12) ⟨1, rfl⟩
  have hcard_base : R.card + B.card + 2 < bound := by
    have hG_card := hG.card_le.2.2 hg0
    have h5_ess_pos : 5 ≤ s.ess := by rw [GoodData.ess, hG.V0_card]; omega
    have hg0'_pos : 1 ≤ g0'.length := List.length_pos_of_ne_nil hne
    have hc_pos : 1 ≤ ceil25 g0'.length := by simp only [ceil25]; omega
    have hB0' : (pathEdges g0').card ≤ g0'.length - 1 := pathEdges_card_le g0'
    have hR_le : R.card ≤ R_H.card + R0'.card := by rw [hR]; exact Finset.card_union_le _ _
    have hB_le : B.card ≤ B_H.card + (pathEdges g0').card := by rw [hB]; exact Finset.card_union_le _ _
    have hc25 := ceil25_mono hle
    rw [ceil25_add_of_dvd (Or.inl h5_ess)] at hc25
    rw [hb]; omega
  refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hxu0) hnotR1 hnotB1 (by omega) ?_ ?_
  · have hnotR2 : s(y, u0') ∉ insert s(x, u0) R := by
      intro hm
      rcases Finset.mem_insert.mp hm with heq | hmR
      · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hu0_ne h2.symm
        · exact hyu0 h1
      · rw [hR] at hmR
        rcases Finset.mem_union.mp hmR with hmH | hm0
        · exact Finset.disjoint_left.mp hdisj (supp_subset_vertsAll hG (mem_supp_of_mem_R hmH (Sym2.mem_mk_left y u0'))) hy_mem
        · exact Finset.disjoint_left.mp hdisj hu0'_mem (hg0'_R (mem_vertsOf hm0 (Sym2.mem_mk_right y u0')))
    have hnotB2 : s(y, u0') ∉ B := by
      intro hm; rw [hB] at hm
      rcases Finset.mem_union.mp hm with hmH | hm0
      · exact Finset.disjoint_left.mp hdisj (supp_subset_vertsAll hG (mem_supp_of_mem_B hmH (Sym2.mem_mk_left y u0'))) hy_mem
      · exact Finset.disjoint_left.mp hdisj hu0'_mem (hg0'_V (List.mem_toFinset.mpr (mem_pathEdges_mem hm0 (Sym2.mem_mk_right y u0'))))
    have hcard_r1 : (insert s(x, u0) R).card + B.card < bound := by
      rw [Finset.card_insert_of_notMem hnotR1]; omega
    refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hyu0') hnotR2 hnotB2 hcard_r1 ?_ ?_
    · exact glue_simple0_some_red_red hb R B R_H B_H s g0' R0' hVG hg0 hne hnd hvR0 hcR0 hdisj hR hB hle hcard_base hnotR1 hnotR2
    · exact glue_simple0_some_red_blue hb R B R_H B_H s g0' R0' hVG hg0 hne hnd hvR0 hcR0 hdisj hR hB hle
  · let g0_new := g0'.reverse ++ s.g0
    have hg0_nd : g0_new.Nodup := List.nodup_append.mpr ⟨List.nodup_reverse.mpr hnd, hG.g0_nodup, fun a ha b hb heq => by
      subst heq
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hb))))
        (hg0'_V (List.mem_toFinset.mpr (List.mem_reverse.mp ha)))⟩
    have hg0_ne : g0_new ≠ [] := List.append_ne_nil_of_right_ne_nil _ hg0
    let s1 : GoodData := { s with g0 := g0_new, R0 := s.R0 ∪ R0' }
    have hV0_new : s1.V0 = s.V0 ∪ g0'.toFinset := by
      have h1 : s1.V0 = g0_new.toFinset := rfl
      have h2 : s.V0 = s.g0.toFinset := rfl
      rw [h1, h2]; simp only [g0_new, List.toFinset_append, List.toFinset_reverse, Finset.union_comm]
    have hU0_new : s1.U0 = s.U0 ∪ (g0'.toFinset ∪ vertsOf R0') := by
      have h1 : s1.U0 = s1.V0 ∪ vertsOf (s.R0 ∪ R0') := rfl
      rw [h1, hV0_new, vertsOf_union]
      change (s.V0 ∪ g0'.toFinset) ∪ (vertsOf s.R0 ∪ vertsOf R0') =
        (s.V0 ∪ vertsOf s.R0) ∪ (g0'.toFinset ∪ vertsOf R0')
      ext v; simp only [Finset.mem_union]; tauto
    have hdisj_U12 := h_U_disj s.U12 (fun v hv => by simp [GoodData.vertsAll, hv])
    have hdisj_VL := h_U_disj s.VL (fun v hv => by simp [GoodData.vertsAll, hv])
    have hdV0 : Disjoint s.V0 g0'.toFinset :=
      hdisj.mono (fun v hv => by simp [GoodData.vertsAll, GoodData.U0, hv]) hg0'_V
    refine Forces.pure ⟨s1, ?_, ?_, fun _ => Or.inl hg0_ne, Or.inl hg0_ne⟩
    · refine
        { g0_nodup := hg0_nd
          g1_inv := hG.g1_inv
          g2_inv := hG.g2_inv
          limb_inv := hG.limb_inv
          no_singleton_g1 := hG.no_singleton_g1
          g12_disj := hG.g12_disj
          disj_0_12 := by rw [hU0_new]; exact Finset.disjoint_union_left.mpr ⟨hG.disj_0_12, hdisj_U12.symm⟩
          disj_0_L := by rw [hU0_new]; exact Finset.disjoint_union_left.mpr ⟨hG.disj_0_L, hdisj_VL.symm⟩
          disj_12_L := hG.disj_12_L
          disj_V1_V2 := hG.disj_V1_V2
          R0_valid := fun e he => by rcases Finset.mem_union.mp he with h1 | h2 <;> [exact hG.R0_valid e h1; exact hvR0 e h2]
          R12_valid := hG.R12_valid
          R_eq := by
            rw [hR, hG.R_eq]
            change (s.R0 ∪ s.R12 ∪ s.RL) ∪ R0' = (s.R0 ∪ R0') ∪ s.R12 ∪ s.RL
            ext e; simp only [Finset.mem_union]; tauto
          B_eq := by
            rw [hB, hG.B_eq]
            have hB0 : s1.B0 = insert s(x, u0) (pathEdges g0' ∪ s.B0) := by
              change pathEdges (g0'.reverse ++ s.g0) = _
              rw [pathEdges_append_bang (List.reverse_ne_nil_iff.mpr hne) hg0,
                  reverse_getLast!_eq_head! hne, pathEdges_reverse]; rfl
            change insert s(x, u0) ((s.B0 ∪ s.B1 ∪ s.B2 ∪ s.BL) ∪ pathEdges g0') =
              s1.B0 ∪ s.B1 ∪ s.B2 ∪ s.BL
            rw [hB0]; exact finset_b_rearrange_g0 s(x, u0) s.B0 s.B1 s.B2 s.BL (pathEdges g0')
          r0_card := by
            rw [if_neg hg0_ne]
            change (s.R0 ∪ R0').card ≤ ceil25 (g0'.reverse ++ s.g0).length - 1
            have hr := hG.r0_card; rw [if_neg hg0] at hr
            have hc_len : (g0'.reverse ++ s.g0).length = g0'.length + s.g0.length := by simp
            have hc1 : 1 ≤ ceil25 g0'.length := by have := List.length_pos_of_ne_nil hne; simp only [ceil25]; omega
            have hc2 : 1 ≤ ceil25 s.g0.length := by simp only [ceil25]; omega
            have h5g : 5 ∣ s.g0.length := by rw [← hG.V0_card]; exact h5_0
            rw [hc_len, ceil25_add_of_dvd (Or.inr h5g)]
            exact (Finset.card_union_le _ _).trans (by omega)
          r12_card := hG.r12_card
          div_cond := Or.inr h5_12 }
    · simp only [s1, GoodData.ess, hV0_new, Finset.card_union_of_disjoint hdV0, List.toFinset_card_of_nodup hnd]
      change s.V0.card + g0'.length + s.V1.card + s.V2.card + s.VL.card =
        s.V0.card + s.V1.card + s.V2.card + s.VL.card + g0'.length
      omega

lemma glue_simple0 {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) :
    ∀ (R B R_H B_H : Finset (Sym2 ℕ)) (s : GoodData) (g0' : List ℕ) (R0' : Finset (Sym2 ℕ)),
      IsVeryGoodInv R_H B_H s →
      g0' ≠ [] → g0'.Nodup →
      (∀ e ∈ R0', ¬ e.IsDiag) →
      R0'.card ≤ ceil25 g0'.length - 1 →
      Disjoint s.vertsAll (g0'.toFinset ∪ vertsOf R0') →
      R = R_H ∪ R0' → B = B_H ∪ pathEdges g0' →
      s.ess + g0'.length ≤ n →
      Forces n bound (fun R2 B2 => ∃ s2, GoodInv R2 B2 s2 ∧
        s2.ess = s.ess + g0'.length ∧
        (2 ≤ g0'.length → s2.g0 ≠ [] ∨ s2.g1.isSome ∨ s2.limb.isSome) ∧
        (s2.g0 ≠ [] ∨ s2.g1.isSome ∨ s2.limb.isSome ∨
          (∃ d2, s2.g2 = some d2 ∧ d2.z2 = d2.bluePath.head!))) R B := by
  intro R B R_H B_H s g0' R0' hVG hne hnd hvR0 hcR0 hdisj hR hB hle
  by_cases hg0 : s.g0 = []
  · exact (glue_simple0_none R B R_H B_H s g0' R0' hVG hg0 hne hnd hvR0 hcR0 hdisj hR hB).mono
      (fun _ _ ⟨s2, hs2, hess, hg0ne⟩ => ⟨s2, hs2, hess, fun _ => Or.inl hg0ne, Or.inl hg0ne⟩)
  · exact glue_simple0_some hb R B R_H B_H s g0' R0' hVG hg0 hne hnd hvR0 hcR0 hdisj hR hB hle

/-! ### Stage 1: Building a very good graph of size divisible by 5 -/

def freshS (s : GoodData) : ℕ := s.vertsAll.sup id + 1

lemma freshS_add_notMem_vertsAll (s : GoodData) (k : ℕ) : freshS s + k ∉ s.vertsAll := by
  intro hm
  have hle : freshS s + k ≤ s.vertsAll.sup id := Finset.le_sup (f := id) hm
  simp only [freshS] at hle
  omega

lemma freshS_add_notMem_supp {R B : Finset (Sym2 ℕ)} {s : GoodData} (h : GoodInv R B s) (k : ℕ) :
    freshS s + k ∉ supp R B :=
  fun hm => freshS_add_notMem_vertsAll s k (supp_subset_vertsAll h hm)

def IsVeryGoodAndReady (R B : Finset (Sym2 ℕ)) (s : GoodData) : Prop :=
  IsVeryGoodInv R B s ∧ (10 ≤ s.ess → s.g0 ≠ [] ∨ s.g1.isSome ∨ s.limb.isSome)

lemma isVeryGoodInv_of_goodInv_dvd5 {R B : Finset (Sym2 ℕ)} {s : GoodData}
    (hG : GoodInv R B s) (hdvd : 5 ∣ s.ess) : IsVeryGoodInv R B s := by
  refine ⟨hG, ?_⟩
  have hVL : 5 ∣ s.VL.card := by
    rw [hG.VL_card]; cases s.limb <;> simp
  have hess : s.ess = s.V0.card + (s.V1.card + s.V2.card) + s.VL.card := by
    simp only [GoodData.ess]; omega
  have h012 : 5 ∣ s.V0.card + (s.V1.card + s.V2.card) :=
    (Nat.dvd_add_left hVL).mp (hess ▸ hdvd)
  rcases hG.div_cond with h0 | h12
  · exact ⟨h0, (Nat.dvd_add_right h0).mp h012⟩
  · exact ⟨(Nat.dvd_add_left h12).mp h012, h12⟩

lemma GoodInv.card_le_of_limb {R B : Finset (Sym2 ℕ)} {s : GoodData} {x : Fin 5 → ℕ}
    (hVG : IsVeryGoodInv R B s) (hl : s.limb = some x) :
    R.card + B.card ≤ s.ess - 3 + ceil25 s.ess := by
  have hG := hVG.1
  have hR_sub : R.card ≤ s.R0.card + s.R12.card + s.RL.card := by
    rw [hG.R_eq]; exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hRL : s.RL.card ≤ 1 := by simp [GoodData.RL, hl]
  have hr0 : s.R0.card ≤ ceil25 s.V0.card := by
    have hr := hG.r0_card
    by_cases hg0 : s.g0 = []
    · rw [if_pos hg0] at hr; simp [hr]
    · rw [if_neg hg0] at hr; rw [hG.V0_card]; omega
  have h012 : s.R0.card + s.R12.card ≤ ceil25 (s.V0.card + (s.V1.card + s.V2.card)) := by
    rw [ceil25_add_of_dvd hG.div_cond]; exact Nat.add_le_add hr0 hG.r12_card
  have hVL : s.VL.card = 5 := by rw [hG.VL_card, hl]; rfl
  have hL5 : ceil25 (s.V0.card + (s.V1.card + s.V2.card) + 5) =
      ceil25 (s.V0.card + (s.V1.card + s.V2.card)) + 2 := by
    rw [ceil25_add_of_dvd (Or.inr (by decide)), ceil25_five]
  have hceil_ess : ceil25 s.ess = ceil25 (s.V0.card + (s.V1.card + s.V2.card)) + 2 := by
    rw [GoodData.ess, hVL, ← hL5]; congr 1; omega
  have hB := hG.B_card_le
  simp only [hl, Option.elim_some] at hB
  simp only [GoodData.ess, hVL] at hceil_ess ⊢
  omega

lemma isVeryGoodInv_del_limb {R_H B_H : Finset (Sym2 ℕ)} {s : GoodData} {x : Fin 5 → ℕ}
    (hVG : IsVeryGoodInv R_H B_H s) (hl : s.limb = some x) :
    let s_del : GoodData := { s with limb := none }
    IsVeryGoodInv (s.R0 ∪ s.R12) (s.B0 ∪ s.B1 ∪ s.B2) s_del ∧
    s_del.ess + 5 = s.ess ∧
    Disjoint s_del.vertsAll s.VL := by
  have hG := hVG.1
  have h5_0 := hVG.2.1
  have h5_12 := hVG.2.2
  have hVL : s.VL.card = 5 := by rw [hG.VL_card, hl]; rfl
  dsimp only
  refine ⟨⟨?_, h5_0, h5_12⟩, ?_, ?_⟩
  · refine
      { g0_nodup := hG.g0_nodup
        g1_inv := hG.g1_inv
        g2_inv := hG.g2_inv
        limb_inv := fun _ h => by simp at h
        no_singleton_g1 := hG.no_singleton_g1
        g12_disj := hG.g12_disj
        disj_0_12 := hG.disj_0_12
        disj_0_L := by simp [GoodData.VL]
        disj_12_L := by simp [GoodData.VL]
        disj_V1_V2 := hG.disj_V1_V2
        R0_valid := hG.R0_valid
        R12_valid := hG.R12_valid
        R_eq := by
          change s.R0 ∪ s.R12 = s.R0 ∪ s.R12 ∪ ∅
          rw [Finset.union_empty]
        B_eq := by
          change s.B0 ∪ s.B1 ∪ s.B2 = s.B0 ∪ s.B1 ∪ s.B2 ∪ ∅
          rw [Finset.union_empty]
        r0_card := hG.r0_card
        r12_card := hG.r12_card
        div_cond := hG.div_cond }
  · have hVL0 : ({ s with limb := none } : GoodData).VL = ∅ := rfl
    simp only [GoodData.ess]
    change s.V0.card + s.V1.card + s.V2.card + ({ s with limb := none } : GoodData).VL.card + 5 =
      s.V0.card + s.V1.card + s.V2.card + s.VL.card
    rw [hVL0, Finset.card_empty, hVL]
  · have hVL0 : ({ s with limb := none } : GoodData).VL = ∅ := rfl
    change Disjoint (s.U0 ∪ s.U12 ∪ ({ s with limb := none } : GoodData).VL) s.VL
    rw [hVL0, Finset.union_empty]
    exact Finset.disjoint_union_left.mpr ⟨hG.disj_0_L, hG.disj_12_L⟩

private lemma good_step_headroom {n bound : ℕ} (hb : bound = n - 1 + ceil25 n)
    {R_H B_H : Finset (Sym2 ℕ)} {s : GoodData}
    (hVG : IsVeryGoodInv R_H B_H s) (hle : s.ess + 5 ≤ n) :
    R_H.card + B_H.card + 5 < bound := by
  have hG := hVG.1
  have h5_0 := hVG.2.1
  have h5_12 := hVG.2.2
  have h5_ess : 5 ∣ s.ess := by
    rw [GoodData.ess, hG.VL_card]
    cases hl : s.limb with
    | none => simp only [Option.elim_none, add_zero, add_assoc]; exact Nat.dvd_add h5_0 h5_12
    | some _ =>
      simp only [Option.elim_some]; rw [add_assoc s.V0.card s.V1.card s.V2.card]
      exact Nat.dvd_add (Nat.dvd_add h5_0 h5_12) ⟨1, rfl⟩
  by_cases h0 : s.ess = 0
  · have hc0 := hG.card_le.1 h0
    have h5n : 5 ≤ n := by omega
    have hcn : 2 ≤ ceil25 n := by simp only [ceil25]; omega
    rw [hb]; omega
  · have h1 : 1 ≤ s.ess := Nat.pos_of_ne_zero h0
    have hc1 := hG.card_le.2.1 h1
    have h5n : s.ess + 5 ≤ n := hle
    have hce := ceil25_mono h5n
    rw [ceil25_add_of_dvd (Or.inl h5_ess), ceil25_five] at hce
    rw [hb]; omega

private lemma good_ready_of_glue {R_H B_H R' B' : Finset (Sym2 ℕ)} {s s' : GoodData}
    (hReady : IsVeryGoodAndReady R_H B_H s)
    (hG' : GoodInv R' B' s') (hess : s'.ess = s.ess + 5)
    (hkeep : 10 ≤ s'.ess → s'.g0 ≠ [] ∨ s'.g1.isSome ∨ s'.limb.isSome) :
    IsVeryGoodAndReady R' B' s' := by
  have h5_ess : 5 ∣ s.ess := by
    rw [GoodData.ess, hReady.1.1.VL_card]
    cases hl : s.limb with
    | none => simp only [Option.elim_none, add_zero, add_assoc]; exact Nat.dvd_add hReady.1.2.1 hReady.1.2.2
    | some _ =>
      simp only [Option.elim_some]; rw [add_assoc s.V0.card s.V1.card s.V2.card]
      exact Nat.dvd_add (Nat.dvd_add hReady.1.2.1 hReady.1.2.2) ⟨1, rfl⟩
  have hdvd : 5 ∣ s'.ess := by rw [hess]; exact Nat.dvd_add h5_ess ⟨1, rfl⟩
  exact ⟨isVeryGoodInv_of_goodInv_dvd5 hG' hdvd, hkeep⟩

private lemma ready_after_glue2 {R_H B_H R' B' : Finset (Sym2 ℕ)} {s s' : GoodData}
    {d2' : G2Data}
    (hReady : IsVeryGoodAndReady R_H B_H s)
    (hG' : GoodInv R' B' s') (hess : s'.ess = s.ess + 5)
    (hnone : s.g2 = none → s'.g0 = s.g0 ∧ s'.g1 = s.g1 ∧ s'.limb = s.limb ∧ s'.g2 = some d2')
    (hsome : s.g2.isSome → s'.g1.isSome) :
    IsVeryGoodAndReady R' B' s' := by
  refine good_ready_of_glue hReady hG' hess (fun h10 => ?_)
  cases hg2 : s.g2 with
  | none =>
    rcases hnone hg2 with ⟨hg0, hg1, hlimb, _⟩
    have h5s : 5 ≤ s.ess := by omega
    by_cases h0 : s.g0 = []
    · by_cases h1 : s.g1.isSome
      · exact Or.inr (Or.inl (by rw [hg1]; exact h1))
      · by_cases hl : s.limb.isSome
        · exact Or.inr (Or.inr (by rw [hlimb]; exact hl))
        · exfalso
          have hV0 : s.V0.card = 0 := by simp [GoodData.V0, h0]
          have hV1 : s.V1.card = 0 := by
            cases hsg1 : s.g1 with | none => simp [GoodData.V1, hsg1] | some _ => simp [hsg1] at h1
          have hV2 : s.V2.card = 0 := by simp [GoodData.V2, hg2]
          have hVL : s.VL.card = 0 := by
            cases hsl : s.limb with | none => simp [GoodData.VL, hsl] | some _ => simp [hsl] at hl
          simp only [GoodData.ess] at h5s; omega
    · exact Or.inl (by rw [hg0]; exact h0)
  | some _ => exact Or.inr (Or.inl (hsome (by simp [hg2])))

private lemma notMem_of_five_fresh {s : GoodData} {v1 v2 v3 v4 v5 : ℕ}
    (hv1 : v1 ∉ s.vertsAll) (hv2 : v2 ∉ s.vertsAll) (hv3 : v3 ∉ s.vertsAll)
    (hv4 : v4 ∉ s.vertsAll) (hv5 : v5 ∉ s.vertsAll)
    {S : Finset ℕ} (hS : S ⊆ ({v1, v2, v3, v4, v5} : Finset ℕ)) :
    Disjoint s.vertsAll S := by
  rw [Finset.disjoint_left]
  intro w hw hmem
  have hm := hS hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> [exact hv1 hw; exact hv2 hw; exact hv3 hw; exact hv4 hw; exact hv5 hw]

private lemma fresh_edge_notMem_R {R R_H B_H : Finset (Sym2 ℕ)} {s : GoodData} {E : Finset (Sym2 ℕ)}
    (hG : GoodInv R_H B_H s) (hR : R = R_H ∪ E) {u v : ℕ}
    (hu : u ∉ s.vertsAll) (hE : s(u, v) ∉ E) : s(u, v) ∉ R := by
  intro hm; rw [hR] at hm
  rcases Finset.mem_union.mp hm with hmH | hmE
  · exact hu (supp_subset_vertsAll hG (mem_supp_of_mem_R hmH (Sym2.mem_mk_left u v)))
  · exact hE hmE

private lemma fresh_edge_notMem_B {B R_H B_H : Finset (Sym2 ℕ)} {s : GoodData} {E : Finset (Sym2 ℕ)}
    (hG : GoodInv R_H B_H s) (hB : B = B_H ∪ E) {u v : ℕ}
    (hu : u ∉ s.vertsAll) (hE : s(u, v) ∉ E) : s(u, v) ∉ B := by
  intro hm; rw [hB] at hm
  rcases Finset.mem_union.mp hm with hmH | hmE
  · exact hu (supp_subset_vertsAll hG (mem_supp_of_mem_B hmH (Sym2.mem_mk_left u v)))
  · exact hE hmE

private lemma finset3_swap_ends {α : Type*} [DecidableEq α] (a b c : α) :
    insert a (insert b ({c} : Finset α)) = insert c (insert b ({a} : Finset α)) := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset4_rev {α : Type*} [DecidableEq α] (a b c d : α) :
    insert a (insert b (insert c ({d} : Finset α))) = insert d (insert c (insert b ({a} : Finset α))) := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset4_3120 {α : Type*} [DecidableEq α] (a b c d : α) :
    insert a (insert b (insert c ({d} : Finset α))) = insert d (insert a (insert c ({b} : Finset α))) := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma vertsOf_pair_subset {a b c d : ℕ} {S : Finset ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    vertsOf {s(a, b), s(c, d)} ⊆ S := by
  intro w hw
  rw [vertsOf, Finset.mem_biUnion] at hw
  rcases hw with ⟨e, he, hwe⟩
  have hwe' := Sym2.mem_toFinset.mp hwe
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> rcases Sym2.mem_iff.mp hwe' with rfl | rfl <;> assumption

private lemma good_finish_brrb {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) :
    ∀ (R B R_H B_H : Finset (Sym2 ℕ)) (s : GoodData) (v1 v2 v3 v4 v5 : ℕ),
      IsVeryGoodAndReady R_H B_H s →
      v1 ∉ s.vertsAll → v2 ∉ s.vertsAll → v3 ∉ s.vertsAll → v4 ∉ s.vertsAll → v5 ∉ s.vertsAll →
      v1 ≠ v2 → v1 ≠ v3 → v1 ≠ v4 → v1 ≠ v5 →
      v2 ≠ v3 → v2 ≠ v4 → v2 ≠ v5 →
      v3 ≠ v4 → v3 ≠ v5 → v4 ≠ v5 →
      R = R_H ∪ {s(v2, v3), s(v3, v4)} →
      B = B_H ∪ {s(v1, v2), s(v4, v5)} →
      R.card + B.card < bound →
      s.ess + 5 ≤ n →
      Forces n bound (fun R' B' => ∃ s', IsVeryGoodAndReady R' B' s' ∧ s'.ess = s.ess + 5) R B := by
  intro R B R_H B_H s v1 v2 v3 v4 v5 hReady hv1 hv2 hv3 hv4 hv5
    h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 hR hB hlt hle
  have hG := hReady.1.1
  have hnotR : s(v4, v1) ∉ R :=
    fresh_edge_notMem_R hG hR hv4 (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
  have hnotB : s(v4, v1) ∉ B :=
    fresh_edge_notMem_B hG hB hv4 (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
  refine Forces.forceBlue2End h14.symm hnotR hnotB hlt h34 h13.symm h24 h12.symm h23.symm
    (by rw [hR, Sym2.eq_swap (a := v4) (b := v3)]; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    (by rw [hR, Sym2.eq_swap (a := v3) (b := v2)]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)) ?_
  let d2' : G2Data := ⟨[v5, v4, v1, v2], v3, v4⟩
  let R2' : Finset (Sym2 ℕ) := {s(v2, v3), s(v3, v4)}
  have hnd : ([v5, v4, v1, v2] : List ℕ).Nodup := by
    simp [h45.symm, h15.symm, h25.symm, h14.symm, h24.symm, h12]
  have hu2 : v3 ∉ ([v5, v4, v1, v2] : List ℕ) := by simp [h35, h34, h13.symm, h23.symm]
  have hR2'_valid : ∀ e ∈ R2', ¬ e.IsDiag := fun e he => by
    simp only [R2', Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Sym2.mk_isDiag_iff.not.mpr h23
    · exact Sym2.mk_isDiag_iff.not.mpr h34
  have hR2'_card : R2'.card ≤ ceil25 (([v5, v4, v1, v2] : List ℕ).length + 1) := by
    have hcard : R2'.card ≤ 2 := (Finset.card_insert_le s(v2, v3) {s(v3, v4)}).trans (by simp)
    have hlen : ([v5, v4, v1, v2] : List ℕ).length = 4 := rfl
    have hc5 : ceil25 (4 + 1) = 2 := by decide
    rw [hlen]; omega
  have hdisj : Disjoint s.vertsAll (insert d2'.u2 d2'.bluePath.toFinset ∪ vertsOf R2') := by
    refine notMem_of_five_fresh hv1 hv2 hv3 hv4 hv5 (Finset.union_subset ?_ ?_)
    · intro w hw
      simp only [d2', Finset.mem_insert, List.toFinset_cons, List.toFinset_nil] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · exact vertsOf_pair_subset (by simp) (by simp) (by simp) (by simp)
  have hB_eq : insert s(v4, v1) B = B_H ∪ pathEdges d2'.bluePath := by
    change insert s(v4, v1) B = B_H ∪ insert s(v5, v4) (insert s(v4, v1) {s(v1, v2)})
    rw [hB, Sym2.eq_swap (a := v5) (b := v4), Sym2.eq_swap (a := v4) (b := v1), ← Finset.union_insert]
    congr 1
    rw [finset3_swap_ends s(v1, v4) s(v1, v2) s(v4, v5)]
    congr 1
    exact Finset.insert_comm s(v1, v2) s(v1, v4) ∅
  have h_glue := glue_simple2 hb R (insert s(v4, v1) B) R_H B_H s d2' R2' hReady.1
    (by simp [d2']) hnd hu2 h24.symm h34.symm
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    hR2'_valid hR2'_card hdisj hR hB_eq hle
  exact h_glue.mono (fun _ _ ⟨s', hs', hess, hnone, hsome⟩ =>
    ⟨s', ready_after_glue2 hReady hs' hess hnone hsome, hess⟩)

private lemma good_finish_bbrb {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) :
    ∀ (R B R_H B_H : Finset (Sym2 ℕ)) (s : GoodData) (v1 v2 v3 v4 v5 : ℕ),
      IsVeryGoodAndReady R_H B_H s →
      v1 ∉ s.vertsAll → v2 ∉ s.vertsAll → v3 ∉ s.vertsAll → v4 ∉ s.vertsAll → v5 ∉ s.vertsAll →
      v1 ≠ v2 → v1 ≠ v3 → v1 ≠ v4 → v1 ≠ v5 →
      v2 ≠ v3 → v2 ≠ v4 → v2 ≠ v5 →
      v3 ≠ v4 → v3 ≠ v5 → v4 ≠ v5 →
      R = R_H ∪ {s(v3, v4)} →
      B = B_H ∪ {s(v1, v2), s(v2, v3), s(v4, v5)} →
      R.card + B.card + 1 < bound →
      s.ess + 5 ≤ n →
      Forces n bound (fun R' B' => ∃ s', IsVeryGoodAndReady R' B' s' ∧ s'.ess = s.ess + 5) R B := by
  intro R B R_H B_H s v1 v2 v3 v4 v5 hReady hv1 hv2 hv3 hv4 hv5
    h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 hR hB hlt hle
  have hG := hReady.1.1
  have hnotR1 : s(v1, v5) ∉ R :=
    fresh_edge_notMem_R hG hR hv1 (by simp only [Finset.mem_singleton, Sym2.eq_iff]; omega)
  have hnotB1 : s(v1, v5) ∉ B :=
    fresh_edge_notMem_B hG hB hv1 (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
  refine Forces.step (Sym2.mk_isDiag_iff.not.mpr h15) hnotR1 hnotB1 (by omega) ?_ ?_
  · have hnotR2 : s(v3, v5) ∉ insert s(v1, v5) R :=
      fresh_edge_notMem_R hG (by rw [hR, Finset.union_insert] : insert s(v1, v5) R = R_H ∪ {s(v1, v5), s(v3, v4)}) hv3
        (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
    have hnotB2 : s(v3, v5) ∉ B :=
      fresh_edge_notMem_B hG hB hv3 (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
    have hlt2 : (insert s(v1, v5) R).card + B.card < bound := by
      rw [Finset.card_insert_of_notMem hnotR1]; omega
    refine Forces.forceBlue1Ends h35 hnotR2 hnotB2 hlt2 h34.symm h45 h13 h15 h14.symm
      (Finset.mem_insert_of_mem (by rw [hR, Sym2.eq_swap (a := v4) (b := v3)]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)))
      (by rw [Sym2.eq_swap (a := v5) (b := v1)]; exact Finset.mem_insert_self _ _) ?_
    let d1' : G1Data := ⟨[v4, v5, v3, v2, v1], v3, v5⟩
    let R1' : Finset (Sym2 ℕ) := {s(v1, v5), s(v3, v4)}
    have hnd : ([v4, v5, v3, v2, v1] : List ℕ).Nodup := by
      simp [h45, h34.symm, h24.symm, h14.symm, h35.symm, h25.symm, h15.symm, h23.symm, h13.symm, h12.symm]
    have hR1'_valid : ∀ e ∈ R1', ¬ e.IsDiag := fun e he => by
      simp only [R1', Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> exact Sym2.mk_isDiag_iff.not.mpr (by assumption)
    have hR1'_card : R1'.card ≤ ceil25 ([v4, v5, v3, v2, v1] : List ℕ).length := by
      have hcard : R1'.card ≤ 2 := (Finset.card_insert_le s(v1, v5) {s(v3, v4)}).trans (by simp)
      have hlen : ([v4, v5, v3, v2, v1] : List ℕ).length = 5 := rfl
      have hc5 : ceil25 5 = 2 := by decide
      rw [hlen]; omega
    have hdisj : Disjoint s.vertsAll (d1'.verts.toFinset ∪ vertsOf R1') := by
      refine notMem_of_five_fresh hv1 hv2 hv3 hv4 hv5 (Finset.union_subset ?_ ?_)
      · intro w hw; simp only [d1', List.toFinset_cons, List.toFinset_nil, Finset.mem_insert] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · exact vertsOf_pair_subset (by simp) (by simp) (by simp) (by simp)
    have hR_eq : insert s(v1, v5) R = R_H ∪ R1' := by
      rw [hR, ← Finset.union_insert]
    have hB_eq : insert s(v3, v5) B = B_H ∪ pathEdges d1'.verts := by
      change insert s(v3, v5) B = B_H ∪ insert s(v4, v5) (insert s(v5, v3) (insert s(v3, v2) {s(v2, v1)}))
      rw [hB, Sym2.eq_swap (a := v5) (b := v3), Sym2.eq_swap (a := v3) (b := v2), Sym2.eq_swap (a := v2) (b := v1),
          ← Finset.union_insert]
      congr 1
      exact finset4_3120 s(v3, v5) s(v1, v2) s(v2, v3) s(v4, v5)
    have h_glue := glue_simple1 hb (insert s(v1, v5) R) (insert s(v3, v5) B) R_H B_H s d1' R1'
      hReady.1 (by simp [d1']) hnd (by simp [d1']) h34 h15.symm
      (by change s(v4, v3) ∈ R1'; rw [Sym2.eq_swap (a := v4) (b := v3)]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (by change s(v1, v5) ∈ R1'; exact Finset.mem_insert_self _ _)
      hR1'_valid hR1'_card hdisj hR_eq hB_eq hle
    exact h_glue.mono (fun _ _ ⟨s', hs', hess, hg1⟩ =>
      ⟨s', good_ready_of_glue hReady hs' hess (fun _ => Or.inr (Or.inl hg1)), hess⟩)
  · let d1' : G1Data := ⟨[v4, v5, v1, v2, v3], v3, v4⟩
    let R1' : Finset (Sym2 ℕ) := {s(v3, v4)}
    have hnd : ([v4, v5, v1, v2, v3] : List ℕ).Nodup := by
      simp [h45, h14.symm, h24.symm, h34.symm, h15.symm, h25.symm, h35.symm, h12, h13, h23]
    have hR1'_valid : ∀ e ∈ R1', ¬ e.IsDiag := fun e he => by
      simp only [R1', Finset.mem_singleton] at he; subst he; exact Sym2.mk_isDiag_iff.not.mpr h34
    have hR1'_card : R1'.card ≤ ceil25 ([v4, v5, v1, v2, v3] : List ℕ).length := by
      simp [R1', ceil25]
    have hdisj : Disjoint s.vertsAll (d1'.verts.toFinset ∪ vertsOf R1') := by
      refine notMem_of_five_fresh hv1 hv2 hv3 hv4 hv5 (Finset.union_subset ?_ ?_)
      · intro w hw; simp only [d1', List.toFinset_cons, List.toFinset_nil, Finset.mem_insert] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · intro w hw; rw [vertsOf, Finset.mem_biUnion] at hw
        rcases hw with ⟨e, he, hwe⟩
        have hwe' := Sym2.mem_toFinset.mp hwe
        simp only [R1', Finset.mem_singleton] at he; subst he
        rcases Sym2.mem_iff.mp hwe' with rfl | rfl <;> simp
    have hB_eq : insert s(v1, v5) B = B_H ∪ pathEdges d1'.verts := by
      change insert s(v1, v5) B = B_H ∪ insert s(v4, v5) (insert s(v5, v1) (insert s(v1, v2) {s(v2, v3)}))
      rw [hB, Sym2.eq_swap (a := v5) (b := v1), ← Finset.union_insert]
      congr 1
      rw [finset4_3120 s(v1, v5) s(v1, v2) s(v2, v3) s(v4, v5)]
      congr 2
      exact Finset.insert_comm s(v2, v3) s(v1, v2) ∅
    have h_glue := glue_simple1 hb R (insert s(v1, v5) B) R_H B_H s d1' R1'
      hReady.1 (by simp [d1']) hnd (by simp [d1']) h34 h34.symm
      (by change s(v4, v3) ∈ R1'; rw [Sym2.eq_swap (a := v4) (b := v3)]; exact Finset.mem_singleton_self _)
      (by change s(v3, v4) ∈ R1'; exact Finset.mem_singleton_self _)
      hR1'_valid hR1'_card hdisj hR hB_eq hle
    exact h_glue.mono (fun _ _ ⟨s', hs', hess, hg1⟩ =>
      ⟨s', good_ready_of_glue hReady hs' hess (fun _ => Or.inr (Or.inl hg1)), hess⟩)

private lemma good_finish_bbbr {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) :
    ∀ (R B R_H B_H : Finset (Sym2 ℕ)) (s : GoodData) (v1 v2 v3 v4 v5 : ℕ),
      IsVeryGoodAndReady R_H B_H s →
      v1 ∉ s.vertsAll → v2 ∉ s.vertsAll → v3 ∉ s.vertsAll → v4 ∉ s.vertsAll → v5 ∉ s.vertsAll →
      v1 ≠ v2 → v1 ≠ v3 → v1 ≠ v4 → v1 ≠ v5 →
      v2 ≠ v3 → v2 ≠ v4 → v2 ≠ v5 →
      v3 ≠ v4 → v3 ≠ v5 → v4 ≠ v5 →
      R = R_H ∪ {s(v4, v5)} →
      B = B_H ∪ {s(v1, v2), s(v2, v3), s(v3, v4)} →
      R.card + B.card < bound →
      s.ess + 5 ≤ n →
      Forces n bound (fun R' B' => ∃ s', IsVeryGoodAndReady R' B' s' ∧ s'.ess = s.ess + 5) R B := by
  intro R B R_H B_H s v1 v2 v3 v4 v5 hReady hv1 hv2 hv3 hv4 hv5
    h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 hR hB hlt hle
  have hG := hReady.1.1
  have hnotR1 : s(v1, v5) ∉ R := fresh_edge_notMem_R hG hR hv1 (by simp only [Finset.mem_singleton, Sym2.eq_iff]; omega)
  have hnotB1 : s(v1, v5) ∉ B := fresh_edge_notMem_B hG hB hv1 (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
  refine Forces.step (Sym2.mk_isDiag_iff.not.mpr h15) hnotR1 hnotB1 hlt ?_ ?_
  · let d2' : G2Data := ⟨[v1, v2, v3, v4], v5, v1⟩
    let R2' : Finset (Sym2 ℕ) := {s(v1, v5), s(v4, v5)}
    have hnd : ([v1, v2, v3, v4] : List ℕ).Nodup := by simp [h12, h13, h14, h23, h24, h34]
    have hu2 : v5 ∉ ([v1, v2, v3, v4] : List ℕ) := by simp [h15.symm, h25.symm, h35.symm, h45.symm]
    have hR2'_valid : ∀ e ∈ R2', ¬ e.IsDiag := fun e he => by
      simp only [R2', Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> exact Sym2.mk_isDiag_iff.not.mpr (by assumption)
    have hR2'_card : R2'.card ≤ ceil25 (([v1, v2, v3, v4] : List ℕ).length + 1) := by
      have hcard : R2'.card ≤ 2 := (Finset.card_insert_le s(v1, v5) {s(v4, v5)}).trans (by simp)
      have hlen : ([v1, v2, v3, v4] : List ℕ).length = 4 := rfl
      have hc5 : ceil25 (4 + 1) = 2 := by decide
      rw [hlen]; omega
    have hdisj : Disjoint s.vertsAll (insert d2'.u2 d2'.bluePath.toFinset ∪ vertsOf R2') := by
      refine notMem_of_five_fresh hv1 hv2 hv3 hv4 hv5 (Finset.union_subset ?_ ?_)
      · intro w hw; simp only [d2', Finset.mem_insert, List.toFinset_cons, List.toFinset_nil] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · exact vertsOf_pair_subset (by simp) (by simp) (by simp) (by simp)
    have hR_eq : insert s(v1, v5) R = R_H ∪ R2' := by
      rw [hR, ← Finset.union_insert]
    have hB_eq : B = B_H ∪ pathEdges d2'.bluePath := by
      rw [hB]
      change B_H ∪ {s(v1, v2), s(v2, v3), s(v3, v4)} =
        B_H ∪ insert s(v1, v2) (insert s(v2, v3) {s(v3, v4)})
      rfl
    have h_glue := glue_simple2 hb (insert s(v1, v5) R) B R_H B_H s d2' R2' hReady.1
      (by simp [d2']) hnd hu2 h14 h15
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (by change s(v5, v1) ∈ R2'; rw [Sym2.eq_swap (a := v5) (b := v1)]; exact Finset.mem_insert_self _ _)
      hR2'_valid hR2'_card hdisj hR_eq hB_eq hle
    exact h_glue.mono (fun _ _ ⟨s', hs', hess, hnone, hsome⟩ =>
      ⟨s', ready_after_glue2 hReady hs' hess hnone hsome, hess⟩)
  · let d1' : G1Data := ⟨[v4, v3, v2, v1, v5], v5, v4⟩
    let R1' : Finset (Sym2 ℕ) := {s(v4, v5)}
    have hnd : ([v4, v3, v2, v1, v5] : List ℕ).Nodup := by
      simp [h34.symm, h24.symm, h14.symm, h45, h23.symm, h13.symm, h35, h12.symm, h25, h15]
    have hR1'_valid : ∀ e ∈ R1', ¬ e.IsDiag := fun e he => by
      simp only [R1', Finset.mem_singleton] at he; subst he; exact Sym2.mk_isDiag_iff.not.mpr h45
    have hR1'_card : R1'.card ≤ ceil25 ([v4, v3, v2, v1, v5] : List ℕ).length := by
      simp [R1', ceil25]
    have hdisj : Disjoint s.vertsAll (d1'.verts.toFinset ∪ vertsOf R1') := by
      refine notMem_of_five_fresh hv1 hv2 hv3 hv4 hv5 (Finset.union_subset ?_ ?_)
      · intro w hw; simp only [d1', List.toFinset_cons, List.toFinset_nil, Finset.mem_insert] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · intro w hw; rw [vertsOf, Finset.mem_biUnion] at hw
        rcases hw with ⟨e, he, hwe⟩
        have hwe' := Sym2.mem_toFinset.mp hwe
        simp only [R1', Finset.mem_singleton] at he; subst he
        rcases Sym2.mem_iff.mp hwe' with rfl | rfl <;> simp
    have hB_eq : insert s(v1, v5) B = B_H ∪ pathEdges d1'.verts := by
      change insert s(v1, v5) B = B_H ∪ insert s(v4, v3) (insert s(v3, v2) (insert s(v2, v1) {s(v1, v5)}))
      rw [hB, Sym2.eq_swap (a := v4) (b := v3), Sym2.eq_swap (a := v3) (b := v2), Sym2.eq_swap (a := v2) (b := v1),
          ← Finset.union_insert]
      congr 1
      exact finset4_rev s(v1, v5) s(v1, v2) s(v2, v3) s(v3, v4)
    have h_glue := glue_simple1 hb R (insert s(v1, v5) B) R_H B_H s d1' R1'
      hReady.1 (by simp [d1']) hnd (by simp [d1']) h45.symm h45
      (by change s(v4, v5) ∈ R1'; exact Finset.mem_singleton_self _)
      (by change s(v5, v4) ∈ R1'; rw [Sym2.eq_swap (a := v5) (b := v4)]; exact Finset.mem_singleton_self _)
      hR1'_valid hR1'_card hdisj hR hB_eq hle
    exact h_glue.mono (fun _ _ ⟨s', hs', hess, hg1⟩ =>
      ⟨s', good_ready_of_glue hReady hs' hess (fun _ => Or.inr (Or.inl hg1)), hess⟩)

private lemma good_case_blue_red_nolimb {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) :
    ∀ (R B R_H B_H : Finset (Sym2 ℕ)) (s : GoodData) (a b c x y : ℕ),
      IsVeryGoodAndReady R_H B_H s → s.limb = none →
      a ∉ s.vertsAll → b ∉ s.vertsAll → c ∉ s.vertsAll → x ∉ s.vertsAll → y ∉ s.vertsAll →
      a ≠ b → a ≠ c → a ≠ x → a ≠ y →
      b ≠ c → b ≠ x → b ≠ y →
      c ≠ x → c ≠ y → x ≠ y →
      R = R_H ∪ {s(b, c)} → B = B_H ∪ {s(a, b)} →
      R.card + B.card + 3 < bound →
      s.ess + 5 ≤ n →
      Forces n bound (fun R' B' => ∃ s', IsVeryGoodAndReady R' B' s' ∧ s'.ess = s.ess + 5) R B := by
  intro R B R_H B_H s a b c x y hReady hl ha hb_v hc hx hy
    hab hac hax hay hbc hbx hby hcx hcy hxy hR hB hlt hle
  have hG := hReady.1.1
  have h5_0 := hReady.1.2.1
  have h5_12 := hReady.1.2.2
  have hnotR_cx : s(c, x) ∉ R :=
    fresh_edge_notMem_R hG hR hc (by simp only [Finset.mem_singleton, Sym2.eq_iff]; omega)
  have hnotB_cx : s(c, x) ∉ B :=
    fresh_edge_notMem_B hG hB hc (by simp only [Finset.mem_singleton, Sym2.eq_iff]; omega)
  refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hcx) hnotR_cx hnotB_cx (by omega) ?_ ?_
  · have hR1 : insert s(c, x) R = R_H ∪ {s(c, x), s(b, c)} := by rw [hR, Finset.union_insert]
    have hnotR_xy : s(x, y) ∉ insert s(c, x) R :=
      fresh_edge_notMem_R hG hR1 hx (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
    have hnotB_xy : s(x, y) ∉ B :=
      fresh_edge_notMem_B hG hB hx (by simp only [Finset.mem_singleton, Sym2.eq_iff]; omega)
    have hlt_xy : (insert s(c, x) R).card + B.card < bound := by
      rw [Finset.card_insert_of_notMem hnotR_cx]; omega
    refine Forces.forceBlue2End hxy hnotR_xy hnotB_xy hlt_xy hcx hcy hbx hby hbc.symm
      (by rw [hR1, Sym2.eq_swap (a := x) (b := c)]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _))
      (by rw [hR1, Sym2.eq_swap (a := c) (b := b)]; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) ?_
    have hB1 : insert s(x, y) B = B_H ∪ {s(x, y), s(a, b)} := by rw [hB, Finset.union_insert]
    have hnotR_xa : s(x, a) ∉ insert s(c, x) R :=
      fresh_edge_notMem_R hG hR1 hx (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
    have hnotB_xa : s(x, a) ∉ insert s(x, y) B :=
      fresh_edge_notMem_B hG hB1 hx (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
    have hlt_xa : (insert s(c, x) R).card + (insert s(x, y) B).card < bound := by
      rw [Finset.card_insert_of_notMem hnotR_cx, Finset.card_insert_of_notMem hnotB_xy]; omega
    refine Forces.forceBlue2End hax.symm hnotR_xa hnotB_xa hlt_xa hcx hac.symm hbx hab.symm hbc.symm
      (by rw [hR1, Sym2.eq_swap (a := x) (b := c)]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _))
      (by rw [hR1, Sym2.eq_swap (a := c) (b := b)]; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) ?_
    let d2' : G2Data := ⟨[y, x, a, b], c, x⟩
    let R2' : Finset (Sym2 ℕ) := {s(c, x), s(b, c)}
    have hnd : ([y, x, a, b] : List ℕ).Nodup := by
      simp [hxy.symm, hay.symm, hby.symm, hax.symm, hbx.symm, hab]
    have hu2 : c ∉ ([y, x, a, b] : List ℕ) := by simp [hcy, hcx, hac.symm, hbc.symm]
    have hR2'_valid : ∀ e ∈ R2', ¬ e.IsDiag := fun e he => by
      simp only [R2', Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> exact Sym2.mk_isDiag_iff.not.mpr (by assumption)
    have hR2'_card : R2'.card ≤ ceil25 (([y, x, a, b] : List ℕ).length + 1) := by
      have hcard : R2'.card ≤ 2 := (Finset.card_insert_le s(c, x) {s(b, c)}).trans (by simp)
      have hlen : ([y, x, a, b] : List ℕ).length = 4 := rfl
      have hc5 : ceil25 (4 + 1) = 2 := by decide
      rw [hlen]; omega
    have hdisj : Disjoint s.vertsAll (insert d2'.u2 d2'.bluePath.toFinset ∪ vertsOf R2') := by
      refine notMem_of_five_fresh ha hb_v hc hx hy (Finset.union_subset ?_ ?_)
      · intro w hw; simp only [d2', Finset.mem_insert, List.toFinset_cons, List.toFinset_nil] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · exact vertsOf_pair_subset (by simp) (by simp) (by simp) (by simp)
    have hB_eq : insert s(x, a) (insert s(x, y) B) = B_H ∪ pathEdges d2'.bluePath := by
      change insert s(x, a) (insert s(x, y) B) = B_H ∪ insert s(y, x) (insert s(x, a) {s(a, b)})
      rw [hB, Sym2.eq_swap (a := y) (b := x), ← Finset.union_insert, ← Finset.union_insert]
      congr 1
      exact Finset.insert_comm s(x, a) s(x, y) {s(a, b)}
    have h_glue := glue_simple2 hb (insert s(c, x) R) (insert s(x, a) (insert s(x, y) B))
      R_H B_H s d2' R2' hReady.1 (by simp [d2']) hnd hu2 hbx.symm hcx.symm
      (by change s(b, c) ∈ R2'; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (by change s(c, x) ∈ R2'; exact Finset.mem_insert_self _ _)
      hR2'_valid hR2'_card hdisj hR1 hB_eq hle
    exact h_glue.mono (fun _ _ ⟨s', hs', hess, hnone, hsome⟩ =>
      ⟨s', ready_after_glue2 hReady hs' hess hnone hsome, hess⟩)
  · have hB1 : insert s(c, x) B = B_H ∪ {s(c, x), s(a, b)} := by rw [hB, ← Finset.union_insert]
    have hnotR_by : s(b, y) ∉ R :=
      fresh_edge_notMem_R hG hR hb_v (by simp only [Finset.mem_singleton, Sym2.eq_iff]; omega)
    have hnotB_by : s(b, y) ∉ insert s(c, x) B :=
      fresh_edge_notMem_B hG hB1 hb_v (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
    have hlt_by : R.card + (insert s(c, x) B).card + 1 < bound := by
      rw [Finset.card_insert_of_notMem hnotB_cx]; omega
    refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hby) hnotR_by hnotB_by (by omega) ?_ ?_
    · have hR1 : insert s(b, y) R = R_H ∪ {s(b, y), s(b, c)} := by rw [hR, ← Finset.union_insert]
      have hnotR_ca : s(c, a) ∉ insert s(b, y) R :=
        fresh_edge_notMem_R hG hR1 hc (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
      have hnotB_ca : s(c, a) ∉ insert s(c, x) B :=
        fresh_edge_notMem_B hG hB1 hc (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
      have hlt_ca : (insert s(b, y) R).card + (insert s(c, x) B).card < bound := by
        rw [Finset.card_insert_of_notMem hnotR_by, Finset.card_insert_of_notMem hnotB_cx]; omega
      refine Forces.forceBlue2End hac.symm hnotR_ca hnotB_ca hlt_ca hbc hab.symm hcy.symm hay.symm hby
        (by rw [hR1, Sym2.eq_swap (a := c) (b := b)]; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        (by rw [hR1]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)) ?_
      have hB2 : insert s(c, a) (insert s(c, x) B) = B_H ∪ {s(c, a), s(c, x), s(a, b)} := by
        rw [hB1, ← Finset.union_insert]
      have hnotR_yx : s(y, x) ∉ insert s(b, y) R :=
        fresh_edge_notMem_R hG hR1 hy (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
      have hnotB_yx : s(y, x) ∉ insert s(c, a) (insert s(c, x) B) :=
        fresh_edge_notMem_B hG hB2 hy (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
      have hlt_yx : (insert s(b, y) R).card + (insert s(c, a) (insert s(c, x) B)).card < bound := by
        rw [Finset.card_insert_of_notMem hnotR_by, Finset.card_insert_of_notMem hnotB_ca,
            Finset.card_insert_of_notMem hnotB_cx]; omega
      refine Forces.forceBlue2End hxy.symm hnotR_yx hnotB_yx hlt_yx hby hbx hcy hcx hbc
        (by rw [hR1, Sym2.eq_swap (a := y) (b := b)]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _))
        (by rw [hR1]; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) ?_
      let d1' : G1Data := ⟨[y, x, c, a, b], b, c⟩
      let R1' : Finset (Sym2 ℕ) := {s(b, y), s(b, c)}
      have hnd : ([y, x, c, a, b] : List ℕ).Nodup := by
        simp [hxy.symm, hcy.symm, hay.symm, hby.symm, hcx.symm, hax.symm, hbx.symm, hac.symm, hbc.symm, hab]
      have hR1'_valid : ∀ e ∈ R1', ¬ e.IsDiag := fun e he => by
        simp only [R1', Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> exact Sym2.mk_isDiag_iff.not.mpr (by assumption)
      have hR1'_card : R1'.card ≤ ceil25 ([y, x, c, a, b] : List ℕ).length := by
        have hcard : R1'.card ≤ 2 := (Finset.card_insert_le s(b, y) {s(b, c)}).trans (by simp)
        have hlen : ([y, x, c, a, b] : List ℕ).length = 5 := rfl
        have hc5 : ceil25 5 = 2 := by decide
        rw [hlen]; omega
      have hdisj : Disjoint s.vertsAll (d1'.verts.toFinset ∪ vertsOf R1') := by
        refine notMem_of_five_fresh ha hb_v hc hx hy (Finset.union_subset ?_ ?_)
        · intro w hw
          simp only [d1', List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp
        · exact vertsOf_pair_subset (by simp) (by simp) (by simp) (by simp)
      have hB_eq : insert s(y, x) (insert s(c, a) (insert s(c, x) B)) = B_H ∪ pathEdges d1'.verts := by
        change insert s(y, x) (insert s(c, a) (insert s(c, x) B)) =
          B_H ∪ insert s(y, x) (insert s(x, c) (insert s(c, a) {s(a, b)}))
        rw [hB, Sym2.eq_swap (a := x) (b := c), ← Finset.union_insert, ← Finset.union_insert, ← Finset.union_insert]
        congr 1
        congr 1
        exact Finset.insert_comm s(c, a) s(c, x) {s(a, b)}
      have h_glue := glue_simple1 hb (insert s(b, y) R) (insert s(y, x) (insert s(c, a) (insert s(c, x) B)))
        R_H B_H s d1' R1' hReady.1 (by simp [d1']) hnd (by simp [d1']) hby hbc.symm
        (by change s(y, b) ∈ R1'; rw [Sym2.eq_swap (a := y) (b := b)]; exact Finset.mem_insert_self _ _)
        (by change s(b, c) ∈ R1'; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        hR1'_valid hR1'_card hdisj hR1 hB_eq hle
      exact h_glue.mono (fun _ _ ⟨s', hs', hess, hg1⟩ =>
        ⟨s', good_ready_of_glue hReady hs' hess (fun _ => Or.inr (Or.inl hg1)), hess⟩)
    · let xfn : Fin 5 → ℕ := ![a, b, c, x, y]
      have hxfn_inj : Function.Injective xfn := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [xfn] at hij ⊢
        all_goals first | exact absurd hij hab | exact absurd hij hac | exact absurd hij hax | exact absurd hij hay |
          exact absurd hij hbc | exact absurd hij hbx | exact absurd hij hby |
          exact absurd hij hcx | exact absurd hij hcy | exact absurd hij hxy |
          exact absurd hij hab.symm | exact absurd hij hac.symm | exact absurd hij hax.symm | exact absurd hij hay.symm |
          exact absurd hij hbc.symm | exact absurd hij hbx.symm | exact absurd hij hby.symm |
          exact absurd hij hcx.symm | exact absurd hij hcy.symm | exact absurd hij hxy.symm
      let s1 : GoodData := { s with limb := some xfn }
      have hVL1 : s1.VL = {a, b, c, x, y} := by
        change Finset.univ.image xfn = _
        refine Finset.Subset.antisymm (fun w hw => ?_) (fun w hw => ?_)
        · rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
          fin_cases i <;> simp [xfn]
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl
          · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
          · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
          · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
          · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
          · exact Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩
      have hdisj_VL : Disjoint s.U0 s1.VL ∧ Disjoint s.U12 s1.VL := by
        rw [hVL1]
        exact ⟨(notMem_of_five_fresh ha hb_v hc hx hy (fun _ h => h)).mono_left (fun _ h => by simp [GoodData.vertsAll, h]),
               (notMem_of_five_fresh ha hb_v hc hx hy (fun _ h => h)).mono_left (fun _ h => by simp [GoodData.vertsAll, h])⟩
      have hVL0 : s.VL = ∅ := by simp [GoodData.VL, hl]
      have hRL0 : s.RL = ∅ := by simp [GoodData.RL, hl]
      have hBL0 : s.BL = ∅ := by simp [GoodData.BL, hl]
      refine Forces.pure ⟨s1, ?_, ?_⟩
      · refine ⟨⟨?_, h5_0, h5_12⟩, fun _ => Or.inr (Or.inr rfl)⟩
        refine
          { g0_nodup := hG.g0_nodup
            g1_inv := hG.g1_inv
            g2_inv := hG.g2_inv
            limb_inv := fun _ heq => by injection heq with h; subst h; exact hxfn_inj
            no_singleton_g1 := hG.no_singleton_g1
            g12_disj := hG.g12_disj
            disj_0_12 := hG.disj_0_12
            disj_0_L := hdisj_VL.1
            disj_12_L := hdisj_VL.2
            disj_V1_V2 := hG.disj_V1_V2
            R0_valid := hG.R0_valid
            R12_valid := hG.R12_valid
            R_eq := by
              rw [hR, hG.R_eq, hRL0, Finset.union_empty]
              have hRL1 : s1.RL = {s(b, c)} := rfl
              change (s.R0 ∪ s.R12) ∪ {s(b, c)} = s.R0 ∪ s.R12 ∪ s1.RL
              rw [hRL1]
            B_eq := by
              rw [hB1, hG.B_eq, hBL0, Finset.union_empty]
              have hBL1 : s1.BL = {s(a, b), s(b, y), s(c, x)} := rfl
              change insert s(b, y) ((s.B0 ∪ s.B1 ∪ s.B2) ∪ {s(c, x), s(a, b)}) =
                s.B0 ∪ s.B1 ∪ s.B2 ∪ s1.BL
              rw [hBL1, ← Finset.union_insert]
              congr 1
              rw [finset3_swap_ends s(b, y) s(c, x) s(a, b)]
              congr 1
              exact Finset.insert_comm s(c, x) s(b, y) ∅
            r0_card := hG.r0_card
            r12_card := hG.r12_card
            div_cond := hG.div_cond }
      · simp only [s1, GoodData.ess, hVL1, hVL0, Finset.card_empty]
        have hc5 : ({a, b, c, x, y} : Finset ℕ).card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hac, hax, hay]),
              Finset.card_insert_of_notMem (by simp [hbc, hbx, hby]),
              Finset.card_insert_of_notMem (by simp [hcx, hcy]),
              Finset.card_insert_of_notMem (by simp [hxy]),
              Finset.card_singleton]
        change s.V0.card + s.V1.card + s.V2.card + ({a, b, c, x, y} : Finset ℕ).card =
          s.V0.card + s.V1.card + s.V2.card + 0 + 5
        rw [hc5]

private lemma finset9_limb {α : Type*} [DecidableEq α] (e1 e2 e3 e4 e5 e6 e7 e8 e9 : α) :
    insert e2 (insert e9 (insert e8 (insert e6 (insert e5 (insert e1 (insert e4 (insert e3 ({e7} : Finset α)))))))) =
      insert e1 (insert e2 (insert e3 (insert e4 (insert e5 (insert e6 (insert e7 (insert e8 ({e9} : Finset α)))))))) := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma good_case_blue_red_limb_replace_steps {n bound : ℕ} (hb : bound = n - 1 + ceil25 n)
    {R B R_H B_H : Finset (Sym2 ℕ)} {s : GoodData} {limbFn : Fin 5 → ℕ} {a b c x y : ℕ}
    (hReady : IsVeryGoodAndReady R_H B_H s) (hl : s.limb = some limbFn)
    (ha : a ∉ s.vertsAll) (hb_v : b ∉ s.vertsAll) (hc : c ∉ s.vertsAll)
    (hx : x ∉ s.vertsAll) (hy : y ∉ s.vertsAll)
    (hab : a ≠ b) (hac : a ≠ c) (hax : a ≠ x) (hay : a ≠ y)
    (hbc : b ≠ c) (hbx : b ≠ x) (hby : b ≠ y)
    (hcx : c ≠ x) (hcy : c ≠ y) (hxy : x ≠ y)
    (hR : R = R_H ∪ {s(x, a), s(x, y), s(b, c)}) (hB : B = B_H ∪ {s(a, b)})
    (hlt : R.card + B.card + 4 < bound)
    {P : Finset (Sym2 ℕ) → Finset (Sym2 ℕ) → Prop}
    (hcont : ∀ B', B' = insert s(a, limbFn 4) (insert s(c, x) (insert s(c, limbFn 2)
      (insert s(y, limbFn 3) (insert s(y, limbFn 0) B)))) → Forces n bound P R B') :
    Forces n bound P R B := by
  have hG := hReady.1.1
  have hinj := hG.limb_inv limbFn hl
  let w1 := limbFn 0; let u1 := limbFn 1; let u2 := limbFn 2; let w3 := limbFn 3; let w2 := limbFn 4
  have h_in_VL : ∀ i : Fin 5, limbFn i ∈ s.vertsAll := fun i =>
    Finset.mem_union_right _ (by simp only [GoodData.VL, hl, Option.elim_some]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hneL : ∀ i j : Fin 5, i ≠ j → limbFn i ≠ limbFn j := fun i j hij h => hij (hinj h)
  have hw1w3 := hneL 0 3 (by decide)
  have hu1u2 := hneL 1 2 (by decide)
  have hfa : ∀ i : Fin 5, a ≠ limbFn i := fun i h => ha (h ▸ h_in_VL i)
  have hfb : ∀ i : Fin 5, b ≠ limbFn i := fun i h => hb_v (h ▸ h_in_VL i)
  have hfc : ∀ i : Fin 5, c ≠ limbFn i := fun i h => hc (h ▸ h_in_VL i)
  have hfx : ∀ i : Fin 5, x ≠ limbFn i := fun i h => hx (h ▸ h_in_VL i)
  have hfy : ∀ i : Fin 5, y ≠ limbFn i := fun i h => hy (h ▸ h_in_VL i)
  have hdel := isVeryGoodInv_del_limb hReady.1 hl
  let s_del : GoodData := { s with limb := none }
  have hsub_del : s_del.vertsAll ⊆ s.vertsAll := fun v hv => by
    have h1 : s_del.U0 = s.U0 := rfl
    have h2 : s_del.U12 = s.U12 := rfl
    have h3 : s_del.VL = ∅ := rfl
    change v ∈ s_del.U0 ∪ s_del.U12 ∪ s_del.VL at hv
    rw [h1, h2, h3, Finset.union_empty] at hv
    exact Finset.mem_union_left _ hv
  have hR_H_split : R_H = (s.R0 ∪ s.R12) ∪ {s(u1, u2)} := by
    rw [hG.R_eq]; simp [GoodData.RL, hl, u1, u2]
  have hB_H_split : B_H = (s.B0 ∪ s.B1 ∪ s.B2) ∪ {s(w1, u1), s(u1, w2), s(u2, w3)} := by
    rw [hG.B_eq]; simp [GoodData.BL, hl, w1, u1, u2, w3, w2]
  have hR_full : R = (s.R0 ∪ s.R12) ∪ {s(u1, u2), s(x, a), s(x, y), s(b, c)} := by
    rw [hR, hR_H_split, Finset.union_assoc]
    congr 1
  have hB_full : B = (s.B0 ∪ s.B1 ∪ s.B2) ∪ {s(a, b), s(w1, u1), s(u1, w2), s(u2, w3)} := by
    rw [hB, hB_H_split, Finset.union_assoc]
    congr 1
    rw [Finset.union_singleton]
  have hnotR_cross : ∀ {p q : ℕ}, p ∉ s.vertsAll → q ∈ s.vertsAll → s(p, q) ∉ R := by
    intro p q hp hq hm; rw [hR_full] at hm
    rcases Finset.mem_union.mp hm with hmS | hmE
    · exact hp (hsub_del (supp_subset_vertsAll hdel.1.1 (mem_supp_of_mem_R hmS (Sym2.mem_mk_left p q))))
    · rcases Finset.mem_insert.mp hmE with heq | hmE1
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hp (h1 ▸ h_in_VL 1)
        · exact hp (h1 ▸ h_in_VL 2)
      · have hq_fresh : q ∉ ({x, a, y, b, c} : Finset ℕ) := by
          intro hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
          rcases hqm with rfl | rfl | rfl | rfl | rfl <;> contradiction
        rcases Finset.mem_insert.mp hmE1 with heq | hmE2
        · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact hq_fresh (by simp [h2])
        · rcases Finset.mem_insert.mp hmE2 with heq | hmE3
          · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact hq_fresh (by simp [h2])
          · rw [Finset.mem_singleton] at hmE3
            rcases Sym2.eq_iff.mp hmE3 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact hq_fresh (by simp [h2])
  have hnotB_cross : ∀ {p q : ℕ}, p ∉ s.vertsAll → q ∈ s.vertsAll → s(p, q) ∉ B := by
    intro p q hp hq hm; rw [hB_full] at hm
    rcases Finset.mem_union.mp hm with hmS | hmE
    · exact hp (hsub_del (supp_subset_vertsAll hdel.1.1 (mem_supp_of_mem_B hmS (Sym2.mem_mk_left p q))))
    · rcases Finset.mem_insert.mp hmE with heq | hmE1
      · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hb_v (h2 ▸ hq)
        · exact ha (h2 ▸ hq)
      · rcases Finset.mem_insert.mp hmE1 with heq | hmE2
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hp (h1 ▸ h_in_VL 0)
          · exact hp (h1 ▸ h_in_VL 1)
        · rcases Finset.mem_insert.mp hmE2 with heq | hmE3
          · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hp (h1 ▸ h_in_VL 1)
            · exact hp (h1 ▸ h_in_VL 4)
          · rw [Finset.mem_singleton] at hmE3
            rcases Sym2.eq_iff.mp hmE3 with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hp (h1 ▸ h_in_VL 2)
            · exact hp (h1 ▸ h_in_VL 3)
  have hnotR1 : s(y, w1) ∉ R := hnotR_cross hy (h_in_VL 0)
  have hnotB1 : s(y, w1) ∉ B := hnotB_cross hy (h_in_VL 0)
  refine Forces.forceBlue2End (hfy 0) hnotR1 hnotB1 (by omega) hxy (hfx 0) hay (hfa 0) hax.symm
    (by rw [hR, Sym2.eq_swap (a := y) (b := x)]; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    (by rw [hR]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)) ?_
  have hnotR2 : s(y, w3) ∉ R := hnotR_cross hy (h_in_VL 3)
  have hnotB2 : s(y, w3) ∉ insert s(y, w1) B := by
    intro hm; rcases Finset.mem_insert.mp hm with heq | hmB
    · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hw1w3 h2.symm
      · exact hfy 0 h1
    · exact hnotB_cross hy (h_in_VL 3) hmB
  have hlt2 : R.card + (insert s(y, w1) B).card < bound := by
    rw [Finset.card_insert_of_notMem hnotB1]; omega
  refine Forces.forceBlue2End (hfy 3) hnotR2 hnotB2 hlt2 hxy (hfx 3) hay (hfa 3) hax.symm
    (by rw [hR, Sym2.eq_swap (a := y) (b := x)]; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    (by rw [hR]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)) ?_
  have hnotR3 : s(c, u2) ∉ R := hnotR_cross hc (h_in_VL 2)
  have hnotB3 : s(c, u2) ∉ insert s(y, w3) (insert s(y, w1) B) := by
    intro hm; rcases Finset.mem_insert.mp hm with heq | hm1
    · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hcy h1
      · exact hfc 3 h1
    · rcases Finset.mem_insert.mp hm1 with heq | hmB
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hcy h1
        · exact hfc 0 h1
      · exact hnotB_cross hc (h_in_VL 2) hmB
  have hlt3 : R.card + (insert s(y, w3) (insert s(y, w1) B)).card < bound := by
    rw [Finset.card_insert_of_notMem hnotB2, Finset.card_insert_of_notMem hnotB1]; omega
  refine Forces.forceBlue1Ends (hfc 2) hnotR3 hnotB3 hlt3 hbc (hfb 2) (hfc 1).symm hu1u2 (hfb 1)
    (by rw [hR]; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    (by rw [hR_full, Sym2.eq_swap (a := u2) (b := u1)]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)) ?_
  have hnotR4 : s(c, x) ∉ R := by
    intro hm; rw [hR_full] at hm
    rcases Finset.mem_union.mp hm with hmS | hmE
    · exact hc (hsub_del (supp_subset_vertsAll hdel.1.1 (mem_supp_of_mem_R hmS (Sym2.mem_mk_left c x))))
    · rcases Finset.mem_insert.mp hmE with heq | hmE1
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hfc 1 h1; exact hfc 2 h1]
      · rcases Finset.mem_insert.mp hmE1 with heq | hmE2
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hcx h1; exact hac h1.symm]
        · rcases Finset.mem_insert.mp hmE2 with heq | hmE3
          · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hcx h1; exact hcy h1]
          · rw [Finset.mem_singleton] at hmE3
            rcases Sym2.eq_iff.mp hmE3 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hbc h1.symm; exact hbx h2.symm]
  have hnotB4 : s(c, x) ∉ insert s(c, u2) (insert s(y, w3) (insert s(y, w1) B)) := by
    intro hm; rcases Finset.mem_insert.mp hm with heq | hm1
    · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hfx 2 h2
      · exact hfc 2 h1
    · rcases Finset.mem_insert.mp hm1 with heq | hm2
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hcy h1
        · exact hfc 3 h1
      · rcases Finset.mem_insert.mp hm2 with heq | hmB
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hcy h1
          · exact hfc 0 h1
        · rw [hB_full] at hmB
          rcases Finset.mem_union.mp hmB with hmS | hmE
          · exact hc (hsub_del (supp_subset_vertsAll hdel.1.1 (mem_supp_of_mem_B hmS (Sym2.mem_mk_left c x))))
          · rcases Finset.mem_insert.mp hmE with heq | hmE1
            · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hac h1.symm; exact hbc h1.symm]
            · rcases Finset.mem_insert.mp hmE1 with heq | hmE2
              · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hfc 0 h1; exact hfc 1 h1]
              · rcases Finset.mem_insert.mp hmE2 with heq | hmE3
                · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hfc 1 h1; exact hfc 4 h1]
                · rw [Finset.mem_singleton] at hmE3
                  rcases Sym2.eq_iff.mp hmE3 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hfc 2 h1; exact hfc 3 h1]
  have hlt4 : R.card + (insert s(c, u2) (insert s(y, w3) (insert s(y, w1) B))).card < bound := by
    rw [Finset.card_insert_of_notMem hnotB3, Finset.card_insert_of_notMem hnotB2,
        Finset.card_insert_of_notMem hnotB1]; omega
  refine Forces.forceBlue1Ends hcx hnotR4 hnotB4 hlt4 hbc hbx hac hax hab.symm
    (by rw [hR]; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    (by rw [hR]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)) ?_
  have hnotR5 : s(a, w2) ∉ R := hnotR_cross ha (h_in_VL 4)
  have hnotB5 : s(a, w2) ∉ insert s(c, x) (insert s(c, u2) (insert s(y, w3) (insert s(y, w1) B))) := by
    intro hm; rcases Finset.mem_insert.mp hm with heq | hm1
    · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hac h1
      · exact hax h1
    · rcases Finset.mem_insert.mp hm1 with heq | hm2
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hac h1
        · exact hfa 2 h1
      · rcases Finset.mem_insert.mp hm2 with heq | hm3
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hay h1
          · exact hfa 3 h1
        · rcases Finset.mem_insert.mp hm3 with heq | hmB
          · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hay h1
            · exact hfa 0 h1
          · exact hnotB_cross ha (h_in_VL 4) hmB
  have hlt5 : R.card + (insert s(c, x) (insert s(c, u2) (insert s(y, w3) (insert s(y, w1) B)))).card < bound := by
    rw [Finset.card_insert_of_notMem hnotB4, Finset.card_insert_of_notMem hnotB3,
        Finset.card_insert_of_notMem hnotB2, Finset.card_insert_of_notMem hnotB1]; omega
  refine Forces.forceBlue2End (hfa 4) hnotR5 hnotB5 hlt5 hax.symm (hfx 4) hay.symm (hfy 4) hxy
    (by rw [hR, Sym2.eq_swap (a := a) (b := x)]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    (by rw [hR]; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) ?_
  exact hcont _ rfl

private lemma good_case_blue_red_limb_replace {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) :
    ∀ (R B R_H B_H : Finset (Sym2 ℕ)) (s : GoodData) (limbFn : Fin 5 → ℕ) (a b c x y : ℕ),
      IsVeryGoodAndReady R_H B_H s → s.limb = some limbFn →
      a ∉ s.vertsAll → b ∉ s.vertsAll → c ∉ s.vertsAll → x ∉ s.vertsAll → y ∉ s.vertsAll →
      a ≠ b → a ≠ c → a ≠ x → a ≠ y →
      b ≠ c → b ≠ x → b ≠ y →
      c ≠ x → c ≠ y → x ≠ y →
      R = R_H ∪ {s(x, a), s(x, y), s(b, c)} →
      B = B_H ∪ {s(a, b)} →
      R.card + B.card + 4 < bound →
      s.ess + 5 ≤ n →
      Forces n bound (fun R' B' => ∃ s', IsVeryGoodAndReady R' B' s' ∧ s'.ess = s.ess + 5) R B := by
  intro R B R_H B_H s limbFn a b c x y hReady hl ha hb_v hc hx hy
    hab hac hax hay hbc hbx hby hcx hcy hxy hR hB hlt hle
  refine good_case_blue_red_limb_replace_steps hb hReady hl ha hb_v hc hx hy
    hab hac hax hay hbc hbx hby hcx hcy hxy hR hB hlt (fun B' hB' => ?_)
  subst hB'
  have hG := hReady.1.1
  have hinj := hG.limb_inv limbFn hl
  let w1 := limbFn 0; let u1 := limbFn 1; let u2 := limbFn 2; let w3 := limbFn 3; let w2 := limbFn 4
  have h_in_VL : ∀ i : Fin 5, limbFn i ∈ s.vertsAll := fun i =>
    Finset.mem_union_right _ (by simp only [GoodData.VL, hl, Option.elim_some]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hneL : ∀ i j : Fin 5, i ≠ j → limbFn i ≠ limbFn j := fun i j hij h => hij (hinj h)
  have hw1u1 := hneL 0 1 (by decide); have hw1u2 := hneL 0 2 (by decide); have hw1w3 := hneL 0 3 (by decide); have hw1w2 := hneL 0 4 (by decide)
  have hu1u2 := hneL 1 2 (by decide); have hu1w3 := hneL 1 3 (by decide); have hu1w2 := hneL 1 4 (by decide)
  have hu2w3 := hneL 2 3 (by decide); have hu2w2 := hneL 2 4 (by decide); have hw3w2 := hneL 3 4 (by decide)
  have hfa : ∀ i : Fin 5, a ≠ limbFn i := fun i h => ha (h ▸ h_in_VL i)
  have hfb : ∀ i : Fin 5, b ≠ limbFn i := fun i h => hb_v (h ▸ h_in_VL i)
  have hfc : ∀ i : Fin 5, c ≠ limbFn i := fun i h => hc (h ▸ h_in_VL i)
  have hfx : ∀ i : Fin 5, x ≠ limbFn i := fun i h => hx (h ▸ h_in_VL i)
  have hfy : ∀ i : Fin 5, y ≠ limbFn i := fun i h => hy (h ▸ h_in_VL i)
  have hdel := isVeryGoodInv_del_limb hReady.1 hl
  let s_del : GoodData := { s with limb := none }
  have hsub_del : s_del.vertsAll ⊆ s.vertsAll := fun v hv => by
    have h1 : s_del.U0 = s.U0 := rfl
    have h2 : s_del.U12 = s.U12 := rfl
    have h3 : s_del.VL = ∅ := rfl
    change v ∈ s_del.U0 ∪ s_del.U12 ∪ s_del.VL at hv
    rw [h1, h2, h3, Finset.union_empty] at hv
    exact Finset.mem_union_left _ hv
  have hR_H_split : R_H = (s.R0 ∪ s.R12) ∪ {s(u1, u2)} := by
    rw [hG.R_eq]; simp [GoodData.RL, hl, u1, u2]
  have hB_H_split : B_H = (s.B0 ∪ s.B1 ∪ s.B2) ∪ {s(w1, u1), s(u1, w2), s(u2, w3)} := by
    rw [hG.B_eq]; simp [GoodData.BL, hl, w1, u1, u2, w3, w2]
  have hR_full : R = (s.R0 ∪ s.R12) ∪ {s(u1, u2), s(x, a), s(x, y), s(b, c)} := by
    rw [hR, hR_H_split, Finset.union_assoc]
    congr 1
  have hB_full : B = (s.B0 ∪ s.B1 ∪ s.B2) ∪ {s(a, b), s(w1, u1), s(u1, w2), s(u2, w3)} := by
    rw [hB, hB_H_split, Finset.union_assoc]
    congr 1
    rw [Finset.union_singleton]
  have hdisj_del_VL : ∀ v ∈ s_del.vertsAll, v ∉ ({w1, u1, u2, w3, w2} : Finset ℕ) := by
    intro v hv hm
    have hvL : v ∈ s.VL := by
      simp only [GoodData.VL, hl, Option.elim_some]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact Finset.disjoint_left.mp hdel.2.2 hv hvL
  let P1 : List ℕ := [b, a, w2, u1, w1, y, w3, u2, c, x]
  let d1' : G1Data := ⟨P1, c, a⟩
  let R1' : Finset (Sym2 ℕ) := {s(u1, u2), s(x, a), s(x, y), s(b, c)}
  have hP1_nd : P1.Nodup := by
    simp only [P1, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or]
    refine ⟨⟨hab.symm, hfb 4, hfb 1, hfb 0, hby, hfb 3, hfb 2, hbc, hbx⟩,
      ⟨hfa 4, hfa 1, hfa 0, hay, hfa 3, hfa 2, hac, hax⟩,
      ⟨hu1w2.symm, hw1w2.symm, (hfy 4).symm, hw3w2.symm, hu2w2.symm, (hfc 4).symm, (hfx 4).symm⟩,
      ⟨hw1u1.symm, (hfy 1).symm, hu1w3, hu1u2, (hfc 1).symm, (hfx 1).symm⟩,
      ⟨(hfy 0).symm, hw1w3, hw1u2, (hfc 0).symm, (hfx 0).symm⟩,
      ⟨hfy 3, hfy 2, hcy.symm, hxy.symm⟩,
      ⟨hu2w3.symm, (hfc 3).symm, (hfx 3).symm⟩,
      ⟨(hfc 2).symm, (hfx 2).symm⟩, hcx, not_false, trivial⟩
  have hR1'_valid : ∀ e ∈ R1', ¬ e.IsDiag := fun e he => by
    simp only [R1', Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact Sym2.mk_isDiag_iff.not.mpr hu1u2
    · exact Sym2.mk_isDiag_iff.not.mpr hax.symm
    · exact Sym2.mk_isDiag_iff.not.mpr hxy
    · exact Sym2.mk_isDiag_iff.not.mpr hbc
  have hR1'_card : R1'.card ≤ ceil25 P1.length := by
    have c1 : R1'.card ≤ ({s(x, a), s(x, y), s(b, c)} : Finset (Sym2 ℕ)).card + 1 := Finset.card_insert_le _ _
    have c2 : ({s(x, a), s(x, y), s(b, c)} : Finset (Sym2 ℕ)).card ≤ ({s(x, y), s(b, c)} : Finset (Sym2 ℕ)).card + 1 := Finset.card_insert_le _ _
    have c3 : ({s(x, y), s(b, c)} : Finset (Sym2 ℕ)).card ≤ ({s(b, c)} : Finset (Sym2 ℕ)).card + 1 := Finset.card_insert_le _ _
    have c4 : ({s(b, c)} : Finset (Sym2 ℕ)).card = 1 := Finset.card_singleton _
    have hlen : P1.length = 10 := rfl
    have hc10 : ceil25 10 = 4 := by decide
    rw [hlen]; omega
  have hdisj_del : Disjoint s_del.vertsAll (P1.toFinset ∪ vertsOf R1') := by
    rw [Finset.disjoint_left]
    intro v hv hm
    have hv' : v ∈ s.vertsAll := hsub_del hv
    rcases Finset.mem_union.mp hm with hvP | hvR
    · simp only [P1, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hvP
      rcases hvP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hb_v hv'
      · exact ha hv'
      · exact hdisj_del_VL _ hv (by simp [w2])
      · exact hdisj_del_VL _ hv (by simp [u1])
      · exact hdisj_del_VL _ hv (by simp [w1])
      · exact hy hv'
      · exact hdisj_del_VL _ hv (by simp [w3])
      · exact hdisj_del_VL _ hv (by simp [u2])
      · exact hc hv'
      · exact hx hv'
    · rw [vertsOf, Finset.mem_biUnion] at hvR
      rcases hvR with ⟨e, he, hve⟩
      have hve' := Sym2.mem_toFinset.mp hve
      simp only [R1', Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp hve' with rfl | rfl
      · exact hdisj_del_VL _ hv (by simp [u1])
      · exact hdisj_del_VL _ hv (by simp [u2])
      · exact hx hv'
      · exact ha hv'
      · exact hx hv'
      · exact hy hv'
      · exact hb_v hv'
      · exact hc hv'
  have hB_eq : insert s(a, w2) (insert s(c, x) (insert s(c, u2) (insert s(y, w3) (insert s(y, w1) B)))) =
      (s.B0 ∪ s.B1 ∪ s.B2) ∪ pathEdges P1 := by
    change insert s(a, w2) (insert s(c, x) (insert s(c, u2) (insert s(y, w3) (insert s(y, w1) B)))) =
      (s.B0 ∪ s.B1 ∪ s.B2) ∪ insert s(b, a) (insert s(a, w2) (insert s(w2, u1) (insert s(u1, w1)
        (insert s(w1, y) (insert s(y, w3) (insert s(w3, u2) (insert s(u2, c) {s(c, x)})))))))
    rw [hB_full, Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := w2) (b := u1),
        Sym2.eq_swap (a := u1) (b := w1), Sym2.eq_swap (a := w1) (b := y),
        Sym2.eq_swap (a := w3) (b := u2), Sym2.eq_swap (a := u2) (b := c),
        ← Finset.union_insert, ← Finset.union_insert, ← Finset.union_insert,
        ← Finset.union_insert, ← Finset.union_insert]
    congr 1
    exact finset9_limb s(a, b) s(a, w2) s(u1, w2) s(w1, u1) s(y, w1) s(y, w3) s(u2, w3) s(c, u2) s(c, x)
  have hss : s_del.ess + 5 = s.ess := hdel.2.1
  have hlen10 : d1'.verts.length = 10 := rfl
  have h_glue := glue_simple1 hb R (insert s(a, w2) (insert s(c, x) (insert s(c, u2) (insert s(y, w3) (insert s(y, w1) B)))))
    (s.R0 ∪ s.R12) (s.B0 ∪ s.B1 ∪ s.B2) s_del d1' R1' hdel.1 (by simp [d1', P1]) hP1_nd (by simp [d1', P1])
    hbc.symm hax
    (by change s(b, c) ∈ R1'; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    (by change s(x, a) ∈ R1'; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    hR1'_valid hR1'_card hdisj_del hR_full hB_eq (by change s_del.ess + 10 ≤ n; omega)
  exact h_glue.mono (fun _ _ ⟨s', hs', hess, hg1⟩ =>
    ⟨s', good_ready_of_glue hReady hs' (by rw [hlen10] at hess; omega)
      (fun _ => Or.inr (Or.inl hg1)), by rw [hlen10] at hess; omega⟩)

private lemma good_case_blue_red_limb {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) :
    ∀ (R B R_H B_H : Finset (Sym2 ℕ)) (s : GoodData) (limbFn : Fin 5 → ℕ) (a b c x y : ℕ),
      IsVeryGoodAndReady R_H B_H s → s.limb = some limbFn →
      a ∉ s.vertsAll → b ∉ s.vertsAll → c ∉ s.vertsAll → x ∉ s.vertsAll → y ∉ s.vertsAll →
      a ≠ b → a ≠ c → a ≠ x → a ≠ y →
      b ≠ c → b ≠ x → b ≠ y →
      c ≠ x → c ≠ y → x ≠ y →
      R = R_H ∪ {s(b, c)} → B = B_H ∪ {s(a, b)} →
      R.card + B.card + 6 < bound →
      s.ess + 5 ≤ n →
      Forces n bound (fun R' B' => ∃ s', IsVeryGoodAndReady R' B' s' ∧ s'.ess = s.ess + 5) R B := by
  intro R B R_H B_H s limbFn a b c x y hReady hl ha hb_v hc hx hy
    hab hac hax hay hbc hbx hby hcx hcy hxy hR hB hlt hle
  have hG := hReady.1.1
  have hnotR_xy : s(x, y) ∉ R := fresh_edge_notMem_R hG hR hx (by simp only [Finset.mem_singleton, Sym2.eq_iff]; omega)
  have hnotB_xy : s(x, y) ∉ B := fresh_edge_notMem_B hG hB hx (by simp only [Finset.mem_singleton, Sym2.eq_iff]; omega)
  refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hxy) hnotR_xy hnotB_xy (by omega) ?_ ?_
  · have hR1 : insert s(x, y) R = R_H ∪ {s(x, y), s(b, c)} := by rw [hR, Finset.union_insert]
    have hnotR_ax : s(a, x) ∉ insert s(x, y) R :=
      fresh_edge_notMem_R hG hR1 ha (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
    have hnotB_ax : s(a, x) ∉ B :=
      fresh_edge_notMem_B hG hB ha (by simp only [Finset.mem_singleton, Sym2.eq_iff]; omega)
    have hlt_ax : (insert s(x, y) R).card + B.card + 5 < bound := by
      rw [Finset.card_insert_of_notMem hnotR_xy]; omega
    refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hax) hnotR_ax hnotB_ax (by omega) ?_ ?_
    · have hR2 : insert s(a, x) (insert s(x, y) R) = R_H ∪ {s(x, a), s(x, y), s(b, c)} := by
        rw [Sym2.eq_swap (a := a) (b := x), hR1, ← Finset.union_insert]
      have hlt2 : (insert s(a, x) (insert s(x, y) R)).card + B.card + 4 < bound := by
        rw [Finset.card_insert_of_notMem hnotR_ax]; omega
      exact good_case_blue_red_limb_replace hb (insert s(a, x) (insert s(x, y) R)) B R_H B_H s limbFn a b c x y
        hReady hl ha hb_v hc hx hy hab hac hax hay hbc hbx hby hcx hcy hxy hR2 hB hlt2 hle
    · have hB1 : insert s(a, x) B = B_H ∪ {s(a, x), s(a, b)} := by rw [hB, Finset.union_insert]
      have hnotR_by : s(b, y) ∉ insert s(x, y) R :=
        fresh_edge_notMem_R hG hR1 hb_v (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
      have hnotB_by : s(b, y) ∉ insert s(a, x) B :=
        fresh_edge_notMem_B hG hB1 hb_v (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
      have hlt_by : (insert s(x, y) R).card + (insert s(a, x) B).card < bound := by
        rw [Finset.card_insert_of_notMem hnotB_ax]; omega
      refine Forces.forceBlue1Ends hby hnotR_by hnotB_by hlt_by hbc.symm hcy hbx.symm hxy hcx
        (Finset.mem_insert_of_mem (by rw [hR, Sym2.eq_swap (a := c) (b := b)]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)))
        (by rw [Sym2.eq_swap (a := y) (b := x)]; exact Finset.mem_insert_self _ _) ?_
      have hB2 : insert s(b, y) (insert s(a, x) B) = B_H ∪ {s(b, y), s(a, x), s(a, b)} := by
        rw [hB1, ← Finset.union_insert]
      have hnotR_cy : s(c, y) ∉ insert s(x, y) R :=
        fresh_edge_notMem_R hG hR1 hc (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
      have hnotB_cy : s(c, y) ∉ insert s(b, y) (insert s(a, x) B) :=
        fresh_edge_notMem_B hG hB2 hc (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
      have hlt_cy : (insert s(x, y) R).card + (insert s(b, y) (insert s(a, x) B)).card < bound := by
        rw [Finset.card_insert_of_notMem hnotB_by, Finset.card_insert_of_notMem hnotB_ax]; omega
      refine Forces.forceBlue1Ends hcy hnotR_cy hnotB_cy hlt_cy hbc hby hcx.symm hxy hbx
        (Finset.mem_insert_of_mem (by rw [hR]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)))
        (by rw [Sym2.eq_swap (a := y) (b := x)]; exact Finset.mem_insert_self _ _) ?_
      let d1' : G1Data := ⟨[x, a, b, y, c], y, b⟩
      let R1' : Finset (Sym2 ℕ) := {s(x, y), s(b, c)}
      have hnd : ([x, a, b, y, c] : List ℕ).Nodup := by
        simp [hax.symm, hbx.symm, hxy, hcx.symm, hab, hay, hac, hby, hbc, hcy.symm]
      have hR1'_valid : ∀ e ∈ R1', ¬ e.IsDiag := fun e he => by
        simp only [R1', Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> exact Sym2.mk_isDiag_iff.not.mpr (by assumption)
      have hR1'_card : R1'.card ≤ ceil25 ([x, a, b, y, c] : List ℕ).length := by
        have hcard : R1'.card ≤ 2 := (Finset.card_insert_le s(x, y) {s(b, c)}).trans (by simp)
        have hlen : ([x, a, b, y, c] : List ℕ).length = 5 := rfl
        have hc5 : ceil25 5 = 2 := by decide
        rw [hlen]; omega
      have hdisj : Disjoint s.vertsAll (d1'.verts.toFinset ∪ vertsOf R1') := by
        refine notMem_of_five_fresh ha hb_v hc hx hy (Finset.union_subset ?_ ?_)
        · intro w hw
          simp only [d1', List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp
        · exact vertsOf_pair_subset (by simp) (by simp) (by simp) (by simp)
      have hB_eq : insert s(c, y) (insert s(b, y) (insert s(a, x) B)) = B_H ∪ pathEdges d1'.verts := by
        change insert s(c, y) (insert s(b, y) (insert s(a, x) B)) =
          B_H ∪ insert s(x, a) (insert s(a, b) (insert s(b, y) {s(y, c)}))
        rw [hB, Sym2.eq_swap (a := x) (b := a), Sym2.eq_swap (a := y) (b := c),
            ← Finset.union_insert, ← Finset.union_insert, ← Finset.union_insert]
        congr 1
        rw [finset4_rev s(c, y) s(b, y) s(a, x) s(a, b), Finset.insert_comm s(a, b) s(a, x)]
      have h_glue := glue_simple1 hb (insert s(x, y) R) (insert s(c, y) (insert s(b, y) (insert s(a, x) B)))
        R_H B_H s d1' R1' hReady.1 (by simp [d1']) hnd (by simp [d1']) hxy.symm hbc
        (by change s(x, y) ∈ R1'; exact Finset.mem_insert_self _ _)
        (by change s(c, b) ∈ R1'; rw [Sym2.eq_swap (a := c) (b := b)]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        hR1'_valid hR1'_card hdisj hR1 hB_eq hle
      exact h_glue.mono (fun _ _ ⟨s', hs', hess, hg1⟩ =>
        ⟨s', good_ready_of_glue hReady hs' hess (fun _ => Or.inr (Or.inl hg1)), hess⟩)
  · have hB1 : insert s(x, y) B = B_H ∪ {s(x, y), s(a, b)} := by rw [hB, ← Finset.union_insert]
    have hnotR_cx : s(c, x) ∉ R :=
      fresh_edge_notMem_R hG hR hc (by simp only [Finset.mem_singleton, Sym2.eq_iff]; omega)
    have hnotB_cx : s(c, x) ∉ insert s(x, y) B :=
      fresh_edge_notMem_B hG hB1 hc (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
    have hlt_cx : R.card + (insert s(x, y) B).card + 2 < bound := by
      rw [Finset.card_insert_of_notMem hnotB_xy]; omega
    refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hcx) hnotR_cx hnotB_cx (by omega) ?_ ?_
    · have hR1 : insert s(c, x) R = R_H ∪ {s(b, c), s(c, x)} := by
        rw [hR, ← Finset.union_insert]
        congr 1
        exact Finset.insert_comm s(c, x) s(b, c) ∅
      have hB2 : insert s(x, y) B = B_H ∪ {s(a, b), s(x, y)} := by
        rw [hB1]
        congr 1
        exact Finset.insert_comm s(x, y) s(a, b) ∅
      have hlt2 : (insert s(c, x) R).card + (insert s(x, y) B).card < bound := by
        rw [Finset.card_insert_of_notMem hnotR_cx]; omega
      exact good_finish_brrb hb (insert s(c, x) R) (insert s(x, y) B) R_H B_H s a b c x y hReady
        ha hb_v hc hx hy hab hac hax hay hbc hbx hby hcx hcy hxy hR1 hB2 hlt2 hle
    · have hB2 : insert s(c, x) (insert s(x, y) B) = B_H ∪ {s(y, x), s(x, c), s(b, a)} := by
        rw [hB1, Sym2.eq_swap (a := x) (b := y), Sym2.eq_swap (a := c) (b := x), Sym2.eq_swap (a := a) (b := b),
            ← Finset.union_insert]
        congr 1
        exact Finset.insert_comm s(x, c) s(y, x) {s(b, a)}
      have hR1 : R = R_H ∪ {s(c, b)} := by rw [hR, Sym2.eq_swap (a := b) (b := c)]
      have hlt2 : R.card + (insert s(c, x) (insert s(x, y) B)).card + 1 < bound := by
        rw [Finset.card_insert_of_notMem hnotB_cx]; omega
      exact good_finish_bbrb hb R (insert s(c, x) (insert s(x, y) B)) R_H B_H s y x c b a hReady
        hy hx hc hb_v ha hxy.symm hcy.symm hby.symm hay.symm hcx.symm hbx.symm hax.symm hbc.symm hac.symm hab.symm
        hR1 hB2 hlt2 hle

private lemma good_case_blue_red {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) :
    ∀ (R B R_H B_H : Finset (Sym2 ℕ)) (s : GoodData) (a b c x y : ℕ),
      IsVeryGoodAndReady R_H B_H s →
      a ∉ s.vertsAll → b ∉ s.vertsAll → c ∉ s.vertsAll → x ∉ s.vertsAll → y ∉ s.vertsAll →
      a ≠ b → a ≠ c → a ≠ x → a ≠ y →
      b ≠ c → b ≠ x → b ≠ y →
      c ≠ x → c ≠ y → x ≠ y →
      R = R_H ∪ {s(b, c)} → B = B_H ∪ {s(a, b)} →
      R_H.card + B_H.card + 5 < bound →
      s.ess + 5 ≤ n →
      Forces n bound (fun R' B' => ∃ s', IsVeryGoodAndReady R' B' s' ∧ s'.ess = s.ess + 5) R B := by
  intro R B R_H B_H s a b c x y hReady ha hb_v hc hx hy
    hab hac hax hay hbc hbx hby hcx hcy hxy hR hB hltH hle
  have hR_le : R.card ≤ R_H.card + 1 := by
    rw [hR]; exact (Finset.card_union_le _ _).trans (by simp)
  have hB_le : B.card ≤ B_H.card + 1 := by
    rw [hB]; exact (Finset.card_union_le _ _).trans (by simp)
  cases hl : s.limb with
  | none =>
    exact good_case_blue_red_nolimb hb R B R_H B_H s a b c x y hReady hl ha hb_v hc hx hy
      hab hac hax hay hbc hbx hby hcx hcy hxy hR hB (by omega) hle
  | some limbFn =>
    have h5_ess : 5 ∣ s.ess := by
      rw [GoodData.ess, hReady.1.1.VL_card, hl]; simp only [Option.elim_some]
      rw [add_assoc s.V0.card s.V1.card s.V2.card]
      exact Nat.dvd_add (Nat.dvd_add hReady.1.2.1 hReady.1.2.2) ⟨1, rfl⟩
    have hVL5 : 5 ≤ s.ess := by
      rw [GoodData.ess, hReady.1.1.VL_card, hl]; simp only [Option.elim_some]; omega
    have hc_limb := GoodInv.card_le_of_limb hReady.1 hl
    have hce := ceil25_mono hle
    rw [ceil25_add_of_dvd (Or.inl h5_ess), ceil25_five] at hce
    have hlt_limb : R.card + B.card + 6 < bound := by rw [hb]; omega
    exact good_case_blue_red_limb hb R B R_H B_H s limbFn a b c x y hReady hl ha hb_v hc hx hy
      hab hac hax hay hbc hbx hby hcx hcy hxy hR hB hlt_limb hle

private lemma good_case_red_red {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) :
    ∀ (R B R_H B_H : Finset (Sym2 ℕ)) (s : GoodData) (a b c x y : ℕ),
      IsVeryGoodAndReady R_H B_H s →
      a ∉ s.vertsAll → b ∉ s.vertsAll → c ∉ s.vertsAll → x ∉ s.vertsAll → y ∉ s.vertsAll →
      a ≠ b → a ≠ c → a ≠ x → a ≠ y →
      b ≠ c → b ≠ x → b ≠ y →
      c ≠ x → c ≠ y → x ≠ y →
      R = R_H ∪ {s(a, b), s(b, c)} → B = B_H →
      R_H.card + B_H.card + 5 < bound →
      s.ess + 5 ≤ n →
      Forces n bound (fun R' B' => ∃ s', IsVeryGoodAndReady R' B' s' ∧ s'.ess = s.ess + 5) R B := by
  intro R B R_H B_H s a b c x y hReady ha hb_v hc hx hy
    hab hac hax hay hbc hbx hby hcx hcy hxy hR hB hltH hle
  have hG := hReady.1.1
  have hR_le : R.card ≤ R_H.card + 2 := by
    rw [hR]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ((Finset.card_insert_le _ _).trans (by simp)) _)
  have hB_le : B.card = B_H.card := by rw [hB]
  have hnotR1 : s(a, x) ∉ R := fresh_edge_notMem_R hG hR ha (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
  have hnotB1 : s(a, x) ∉ B := fresh_edge_notMem_B hG (by rw [hB, Finset.union_empty]) ha (by simp)
  refine Forces.forceBlue2End hax hnotR1 hnotB1 (by omega) hab.symm hbx hac.symm hcx hbc
    (by rw [hR]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    (by rw [hR]; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) ?_
  have hB1 : insert s(a, x) B = B_H ∪ {s(x, a)} := by rw [hB, Sym2.eq_swap (a := a) (b := x), Finset.union_singleton]
  have hnotR2 : s(c, y) ∉ R := fresh_edge_notMem_R hG hR hc (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
  have hnotB2 : s(c, y) ∉ insert s(a, x) B := fresh_edge_notMem_B hG hB1 hc (by simp only [Finset.mem_singleton, Sym2.eq_iff]; omega)
  have hlt2 : R.card + (insert s(a, x) B).card + 1 < bound := by
    rw [Finset.card_insert_of_notMem hnotB1]; omega
  refine Forces.forceBlue2End hcy hnotR2 hnotB2 (by omega) hbc hby hac hay hab.symm
    (by rw [hR, Sym2.eq_swap (a := c) (b := b)]; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    (by rw [hR, Sym2.eq_swap (a := b) (b := a)]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)) ?_
  have hB2 : insert s(c, y) (insert s(a, x) B) = B_H ∪ {s(x, a), s(c, y)} := by
    rw [hB, Sym2.eq_swap (a := a) (b := x)]
    ext e; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; tauto
  have hlt3 : R.card + (insert s(c, y) (insert s(a, x) B)).card < bound := by
    rw [Finset.card_insert_of_notMem hnotB2, Finset.card_insert_of_notMem hnotB1]; omega
  exact good_finish_brrb hb R (insert s(c, y) (insert s(a, x) B)) R_H B_H s x a b c y hReady
    hx ha hb_v hc hy hax.symm hbx.symm hcx.symm hxy hab hac hay hbc hby hcy hR hB2 hlt3 hle

private lemma good_case_blue_blue {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) :
    ∀ (R B R_H B_H : Finset (Sym2 ℕ)) (s : GoodData) (a b c x y : ℕ),
      IsVeryGoodAndReady R_H B_H s →
      a ∉ s.vertsAll → b ∉ s.vertsAll → c ∉ s.vertsAll → x ∉ s.vertsAll → y ∉ s.vertsAll →
      a ≠ b → a ≠ c → a ≠ x → a ≠ y →
      b ≠ c → b ≠ x → b ≠ y →
      c ≠ x → c ≠ y → x ≠ y →
      R = R_H → B = B_H ∪ {s(a, b), s(b, c)} →
      R_H.card + B_H.card + 5 < bound →
      s.ess + 5 ≤ n →
      Forces n bound (fun R' B' => ∃ s', IsVeryGoodAndReady R' B' s' ∧ s'.ess = s.ess + 5) R B := by
  intro R B R_H B_H s a b c x y hReady ha hb_v hc hx hy
    hab hac hax hay hbc hbx hby hcx hcy hxy hR hB hltH hle
  have hG := hReady.1.1
  have hB_le : B.card ≤ B_H.card + 2 := by
    rw [hB]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ((Finset.card_insert_le _ _).trans (by simp)) _)
  have hR_le : R.card = R_H.card := by rw [hR]
  have hnotR_cx : s(c, x) ∉ R := fresh_edge_notMem_R hG (by rw [hR, Finset.union_empty]) hc (by simp)
  have hnotB_cx : s(c, x) ∉ B := fresh_edge_notMem_B hG hB hc (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
  refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hcx) hnotR_cx hnotB_cx (by omega) ?_ ?_
  · -- s(c, x) red: play s(x, y)
    have hR1 : insert s(c, x) R = R_H ∪ {s(c, x)} := by rw [hR, Finset.union_singleton]
    have hnotR_xy : s(x, y) ∉ insert s(c, x) R :=
      fresh_edge_notMem_R hG hR1 hx (by simp only [Finset.mem_singleton, Sym2.eq_iff]; omega)
    have hnotB_xy : s(x, y) ∉ B :=
      fresh_edge_notMem_B hG hB hx (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
    have hlt_xy : (insert s(c, x) R).card + B.card + 2 < bound := by
      rw [Finset.card_insert_of_notMem hnotR_cx]; omega
    refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hxy) hnotR_xy hnotB_xy (by omega) ?_ ?_
    · -- s(x, y) red: force s(a, y) blue -> G2 [c, b, a, y], u2 = x, z2 = c
      have hR2 : insert s(x, y) (insert s(c, x) R) = R_H ∪ {s(x, y), s(c, x)} := by
        rw [hR1, ← Finset.union_insert]
      have hnotR_ay : s(y, a) ∉ insert s(x, y) (insert s(c, x) R) :=
        fresh_edge_notMem_R hG hR2 hy (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
      have hnotB_ay : s(y, a) ∉ B :=
        fresh_edge_notMem_B hG hB hy (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
      have hlt_ay : (insert s(x, y) (insert s(c, x) R)).card + B.card < bound := by
        rw [Finset.card_insert_of_notMem hnotR_xy, Finset.card_insert_of_notMem hnotR_cx]; omega
      refine Forces.forceBlue2End hay.symm hnotR_ay hnotB_ay hlt_ay hxy hax.symm hcy hac.symm hcx.symm
        (by rw [hR2, Sym2.eq_swap (a := y) (b := x)]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _))
        (by rw [hR2, Sym2.eq_swap (a := x) (b := c)]; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) ?_
      let d2' : G2Data := ⟨[c, b, a, y], x, c⟩
      let R2' : Finset (Sym2 ℕ) := {s(x, y), s(c, x)}
      have hnd : ([c, b, a, y] : List ℕ).Nodup := by
        simp [hbc.symm, hac.symm, hcy, hab.symm, hby, hay]
      have hu2 : x ∉ ([c, b, a, y] : List ℕ) := by simp [hcx.symm, hbx.symm, hax.symm, hxy]
      have hR2'_valid : ∀ e ∈ R2', ¬ e.IsDiag := fun e he => by
        simp only [R2', Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> exact Sym2.mk_isDiag_iff.not.mpr (by assumption)
      have hR2'_card : R2'.card ≤ ceil25 (([c, b, a, y] : List ℕ).length + 1) := by
        have hcard : R2'.card ≤ 2 := (Finset.card_insert_le s(x, y) {s(c, x)}).trans (by simp)
        have hlen : ([c, b, a, y] : List ℕ).length = 4 := rfl
        have hc5 : ceil25 (4 + 1) = 2 := by decide
        rw [hlen]; omega
      have hdisj : Disjoint s.vertsAll (insert d2'.u2 d2'.bluePath.toFinset ∪ vertsOf R2') := by
        refine notMem_of_five_fresh ha hb_v hc hx hy (Finset.union_subset ?_ ?_)
        · intro w hw; simp only [d2', Finset.mem_insert, List.toFinset_cons, List.toFinset_nil] at hw
          simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · exact vertsOf_pair_subset (by simp) (by simp) (by simp) (by simp)
      have hB_eq : insert s(y, a) B = B_H ∪ pathEdges d2'.bluePath := by
        change insert s(y, a) B = B_H ∪ insert s(c, b) (insert s(b, a) {s(a, y)})
        rw [hB, Sym2.eq_swap (a := y) (b := a), Sym2.eq_swap (a := c) (b := b), Sym2.eq_swap (a := b) (b := a),
            ← Finset.union_insert]
        congr 1
        exact finset3_swap_ends s(a, y) s(a, b) s(b, c)
      have h_glue := glue_simple2 hb (insert s(x, y) (insert s(c, x) R)) (insert s(y, a) B) R_H B_H s d2' R2'
        hReady.1 (by simp [d2']) hnd hu2 hcy hcx
        (by change s(y, x) ∈ R2'; rw [Sym2.eq_swap (a := y) (b := x)]; exact Finset.mem_insert_self _ _)
        (by change s(x, c) ∈ R2'; rw [Sym2.eq_swap (a := x) (b := c)]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        hR2'_valid hR2'_card hdisj hR2 hB_eq hle
      exact h_glue.mono (fun _ _ ⟨s', hs', hess, hnone, hsome⟩ =>
        ⟨s', ready_after_glue2 hReady hs' hess hnone hsome, hess⟩)
    · -- s(x, y) blue: bbrb (a, b, c, x, y)
      have hB1 : insert s(x, y) B = B_H ∪ {s(a, b), s(b, c), s(x, y)} := by
        rw [hB, ← Finset.union_insert]
        congr 1
        exact (finset3_swap_ends s(x, y) s(a, b) s(b, c)).trans (Finset.insert_comm s(b, c) s(a, b) {s(x, y)})
      have hlt2 : (insert s(c, x) R).card + (insert s(x, y) B).card + 1 < bound := by
        rw [Finset.card_insert_of_notMem hnotR_cx, Finset.card_insert_of_notMem hnotB_xy]; omega
      exact good_finish_bbrb hb (insert s(c, x) R) (insert s(x, y) B) R_H B_H s a b c x y hReady
        ha hb_v hc hx hy hab hac hax hay hbc hbx hby hcx hcy hxy hR1 hB1 hlt2 hle
  · -- s(c, x) blue: play s(x, y)
    have hB1 : insert s(c, x) B = B_H ∪ {s(a, b), s(b, c), s(c, x)} := by
      rw [hB, ← Finset.union_insert]
      congr 1
      exact (finset3_swap_ends s(c, x) s(a, b) s(b, c)).trans (Finset.insert_comm s(b, c) s(a, b) {s(c, x)})
    have hnotR_xy : s(x, y) ∉ R := fresh_edge_notMem_R hG (by rw [hR, Finset.union_empty]) hx (by simp)
    have hnotB_xy : s(x, y) ∉ insert s(c, x) B :=
      fresh_edge_notMem_B hG hB1 hx (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; omega)
    have hlt_xy : R.card + (insert s(c, x) B).card + 1 < bound := by
      rw [Finset.card_insert_of_notMem hnotB_cx]; omega
    refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hxy) hnotR_xy hnotB_xy (by omega) ?_ ?_
    · -- s(x, y) red: bbbr (a, b, c, x, y)
      have hR1 : insert s(x, y) R = R_H ∪ {s(x, y)} := by rw [hR, Finset.union_singleton]
      have hlt2 : (insert s(x, y) R).card + (insert s(c, x) B).card < bound := by
        rw [Finset.card_insert_of_notMem hnotR_xy, Finset.card_insert_of_notMem hnotB_cx]; omega
      exact good_finish_bbbr hb (insert s(x, y) R) (insert s(c, x) B) R_H B_H s a b c x y hReady
        ha hb_v hc hx hy hab hac hax hay hbc hbx hby hcx hcy hxy hR1 hB1 hlt2 hle
    · -- s(x, y) blue: G0 [a, b, c, x, y]
      let g0' : List ℕ := [a, b, c, x, y]
      have hnd : g0'.Nodup := by simp [g0', hab, hac, hax, hay, hbc, hbx, hby, hcx, hcy, hxy]
      have hdisj : Disjoint s.vertsAll (g0'.toFinset ∪ vertsOf ∅) := by
        refine notMem_of_five_fresh ha hb_v hc hx hy ?_
        intro w hw
        simp only [g0', vertsOf, Finset.biUnion_empty, Finset.union_empty, List.mem_toFinset,
          List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp
      have hB2 : insert s(x, y) (insert s(c, x) B) = B_H ∪ pathEdges g0' := by
        change insert s(x, y) (insert s(c, x) B) = B_H ∪ insert s(a, b) (insert s(b, c) (insert s(c, x) {s(x, y)}))
        rw [hB, ← Finset.union_insert, ← Finset.union_insert]
        congr 1
        rw [finset4_rev s(x, y) s(c, x) s(a, b) s(b, c), Finset.insert_comm s(b, c) s(a, b)]
      have h_glue := glue_simple0 hb R (insert s(x, y) (insert s(c, x) B)) R_H B_H s g0' ∅ hReady.1
        (by simp [g0']) hnd (fun _ h => by simp at h) (by simp [g0', ceil25])
        hdisj (by rw [hR, Finset.union_empty]) hB2 hle
      exact h_glue.mono (fun _ _ ⟨s', hs', hess, hge2, _⟩ =>
        ⟨s', good_ready_of_glue hReady hs' hess (fun _ => hge2 (by simp [g0'])), hess⟩)

lemma good_step {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) :
    ∀ (R B : Finset (Sym2 ℕ)) (s : GoodData),
      IsVeryGoodAndReady R B s → s.ess + 5 ≤ n →
      Forces n bound (fun R' B' => ∃ s', IsVeryGoodAndReady R' B' s' ∧ s'.ess = s.ess + 5) R B := by
  intro R B s hReady hle
  have hVG := hReady.1
  have hG := hVG.1
  have hlt := good_step_headroom hb hVG hle
  let f := freshS s
  let a := f; let b := f + 1; let c := f + 2; let x := f + 3; let y := f + 4
  have ha : a ∉ s.vertsAll := freshS_add_notMem_vertsAll s 0
  have hb_v : b ∉ s.vertsAll := freshS_add_notMem_vertsAll s 1
  have hc : c ∉ s.vertsAll := freshS_add_notMem_vertsAll s 2
  have hx : x ∉ s.vertsAll := freshS_add_notMem_vertsAll s 3
  have hy : y ∉ s.vertsAll := freshS_add_notMem_vertsAll s 4
  have hab : a ≠ b := by omega
  have hac : a ≠ c := by omega
  have hax : a ≠ x := by omega
  have hay : a ≠ y := by omega
  have hbc : b ≠ c := by omega
  have hbx : b ≠ x := by omega
  have hby : b ≠ y := by omega
  have hcx : c ≠ x := by omega
  have hcy : c ≠ y := by omega
  have hxy : x ≠ y := by omega
  have hnotR1 : s(a, b) ∉ R := fresh_edge_notMem_R hG (Finset.union_empty R).symm ha (by simp)
  have hnotB1 : s(a, b) ∉ B := fresh_edge_notMem_B hG (Finset.union_empty B).symm ha (by simp)
  refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hab) hnotR1 hnotB1 (by omega) ?_ ?_
  · -- s(a, b) red: play s(b, c)
    have hR1 : insert s(a, b) R = R ∪ {s(a, b)} := by rw [Finset.union_singleton]
    have hnotR2 : s(b, c) ∉ insert s(a, b) R := fresh_edge_notMem_R hG hR1 hb_v (by simp only [Finset.mem_singleton, Sym2.eq_iff]; omega)
    have hnotB2 : s(b, c) ∉ B := fresh_edge_notMem_B hG (Finset.union_empty B).symm hb_v (by simp)
    have hlt2 : (insert s(a, b) R).card + B.card < bound := by rw [Finset.card_insert_of_notMem hnotR1]; omega
    refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hbc) hnotR2 hnotB2 hlt2 ?_ ?_
    · have hR2 : insert s(b, c) (insert s(a, b) R) = R ∪ {s(a, b), s(b, c)} := by
        rw [hR1, ← Finset.union_insert]
        congr 1
        exact Finset.insert_comm s(b, c) s(a, b) ∅
      exact good_case_red_red hb (insert s(b, c) (insert s(a, b) R)) B R B s a b c x y hReady
        ha hb_v hc hx hy hab hac hax hay hbc hbx hby hcx hcy hxy hR2 rfl hlt hle
    · have hR1' : insert s(a, b) R = R ∪ {s(b, a)} := by rw [Sym2.eq_swap (a := a) (b := b), Finset.union_singleton]
      have hB1' : insert s(b, c) B = B ∪ {s(c, b)} := by rw [Sym2.eq_swap (a := b) (b := c), Finset.union_singleton]
      exact good_case_blue_red hb (insert s(a, b) R) (insert s(b, c) B) R B s c b a x y hReady
        hc hb_v ha hx hy hbc.symm hac.symm hcx hcy hab.symm hbx hby hax hay hxy hR1' hB1' hlt hle
  · -- s(a, b) blue: play s(b, c)
    have hB1 : insert s(a, b) B = B ∪ {s(a, b)} := by rw [Finset.union_singleton]
    have hnotR2 : s(b, c) ∉ R := fresh_edge_notMem_R hG (Finset.union_empty R).symm hb_v (by simp)
    have hnotB2 : s(b, c) ∉ insert s(a, b) B := fresh_edge_notMem_B hG hB1 hb_v (by simp only [Finset.mem_singleton, Sym2.eq_iff]; omega)
    have hlt2 : R.card + (insert s(a, b) B).card < bound := by rw [Finset.card_insert_of_notMem hnotB1]; omega
    refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hbc) hnotR2 hnotB2 hlt2 ?_ ?_
    · have hR1' : insert s(b, c) R = R ∪ {s(b, c)} := by rw [Finset.union_singleton]
      exact good_case_blue_red hb (insert s(b, c) R) (insert s(a, b) B) R B s a b c x y hReady
        ha hb_v hc hx hy hab hac hax hay hbc hbx hby hcx hcy hxy hR1' hB1 hlt hle
    · have hB2 : insert s(b, c) (insert s(a, b) B) = B ∪ {s(a, b), s(b, c)} := by
        rw [hB1, ← Finset.union_insert]
        congr 1
        exact Finset.insert_comm s(b, c) s(a, b) ∅
      exact good_case_blue_blue hb R (insert s(b, c) (insert s(a, b) B)) R B s a b c x y hReady
        ha hb_v hc hx hy hab hac hax hay hbc hbx hby hcx hcy hxy rfl hB2 hlt hle

lemma good_prefix {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) :
    ∀ k : ℕ, 5 * k ≤ n →
      Forces n bound (fun R B => ∃ s, IsVeryGoodAndReady R B s ∧ s.ess = 5 * k) ∅ ∅ := by
  intro k
  induction k with
  | zero =>
    intro _
    let s0 : GoodData := ⟨[], none, none, none, ∅, ∅⟩
    have hV0 : s0.V0 = ∅ := rfl
    have hV1 : s0.V1 = ∅ := rfl
    have hV2 : s0.V2 = ∅ := rfl
    have hVL : s0.VL = ∅ := rfl
    have hess0 : s0.ess = 0 := by simp [GoodData.ess, hV0, hV1, hV2, hVL]
    refine Forces.pure ⟨s0, ⟨⟨?_, by simp [hV0], by simp [hV1, hV2]⟩, fun h => by omega⟩, by simpa using hess0⟩
    exact
      { g0_nodup := List.nodup_nil
        g1_inv := fun _ h => by simp [s0] at h
        g2_inv := fun _ h => by simp [s0] at h
        limb_inv := fun _ h => by simp [s0] at h
        no_singleton_g1 := fun _ _ h => by simp [s0] at h
        g12_disj := fun _ h => by simp [s0] at h
        disj_0_12 := by simp [GoodData.U0, hV0, vertsOf, s0]
        disj_0_L := by simp [GoodData.U0, hV0, hVL, vertsOf, s0]
        disj_12_L := by simp [hVL]
        disj_V1_V2 := by simp [hV1]
        R0_valid := fun _ h => by simp [s0] at h
        R12_valid := fun _ h => by simp [s0] at h
        R_eq := by simp [GoodData.RL, s0]
        B_eq := by simp [GoodData.B0, GoodData.B1, GoodData.B2, GoodData.BL, s0]; rfl
        r0_card := by simp [s0]
        r12_card := by simp [hV1, hV2, ceil25, s0]
        div_cond := Or.inl (by simp [hV0]) }
  | succ k ih =>
    intro hle
    refine (ih (by omega)).bind (fun R B ⟨s, hReady, hess⟩ => ?_)
    exact (good_step hb R B s hReady (by omega)).mono (fun R' B' ⟨s', hReady', hess'⟩ =>
      ⟨s', hReady', by omega⟩)

/-! ### Stage 3: Extracting a blue `P_n` from a good graph -/

def Stage3Ready (s : GoodData) : Prop :=
  s.g0 ≠ [] ∨ s.g1.isSome ∨ s.limb.isSome ∨ s.ess = 5 ∨
    (∃ d2, s.g2 = some d2 ∧ d2.z2 = d2.bluePath.head!)

private lemma stage3_edge_notMem_of_disj {s : GoodData} {R B R12L B12L : Finset (Sym2 ℕ)}
    (hG : GoodInv R B s)
    (hR12L : vertsOf R12L ⊆ s.U12 ∪ s.VL) (hB12L : vertsOf B12L ⊆ s.U12 ∪ s.VL)
    {u v : ℕ} (hu : u ∈ s.U12 ∪ s.VL) (hv : v ∈ s.U0) :
    s(u, v) ∉ s.R0 ∪ R12L ∧ s(u, v) ∉ s.B0 ∪ B12L := by
  have hdisj : Disjoint (s.U12 ∪ s.VL) s.U0 :=
    Finset.disjoint_union_left.mpr ⟨hG.disj_0_12.symm, hG.disj_0_L.symm⟩
  have hnotU0 : u ∉ s.U0 := fun hm => Finset.disjoint_left.mp hdisj hu hm
  have hnot12L : v ∉ s.U12 ∪ s.VL := fun hm => Finset.disjoint_left.mp hdisj hm hv
  have hR0 : vertsOf s.R0 ⊆ s.U0 := fun _ hw => Finset.mem_union_right _ hw
  constructor
  · intro hm; rcases Finset.mem_union.mp hm with hm0 | hm1
    · exact hnotU0 (hR0 (mem_vertsOf hm0 (Sym2.mem_mk_left u v)))
    · exact hnot12L (hR12L (mem_vertsOf hm1 (Sym2.mem_mk_right u v)))
  · intro hm; rcases Finset.mem_union.mp hm with hm0 | hm1
    · exact hnotU0 (Finset.mem_union_left _ (List.mem_toFinset.mpr (mem_pathEdges_mem hm0 (Sym2.mem_mk_left u v))))
    · exact hnot12L (hB12L (mem_vertsOf hm1 (Sym2.mem_mk_right u v)))

private lemma stage3_vertsOf_R12_RL {R B : Finset (Sym2 ℕ)} {s : GoodData} (_hG : GoodInv R B s) :
    vertsOf (s.R12 ∪ s.RL) ⊆ s.U12 ∪ s.VL := by
  intro v hv
  rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
  have hve' := Sym2.mem_toFinset.mp hve
  rcases Finset.mem_union.mp he with he12 | heL
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_vertsOf he12 hve'))
  · cases hl : s.limb with
    | none => simp [GoodData.RL, hl] at heL
    | some x =>
      simp only [GoodData.RL, hl, Option.elim_some, Finset.mem_singleton] at heL
      subst heL
      rcases Sym2.mem_iff.mp hve' with rfl | rfl <;> exact Finset.mem_union_right _ (by simp [GoodData.VL, hl])

private lemma stage3_vertsOf_B1_B2_BL {R B : Finset (Sym2 ℕ)} {s : GoodData} (_hG : GoodInv R B s) :
    vertsOf (s.B1 ∪ s.B2 ∪ s.BL) ⊆ s.U12 ∪ s.VL := by
  intro v hv
  rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
  have hve' := Sym2.mem_toFinset.mp hve
  rcases Finset.mem_union.mp he with he12 | heL
  · rcases Finset.mem_union.mp he12 with he1 | he2
    · cases hg1 : s.g1 with
      | none => simp [GoodData.B1, hg1] at he1
      | some d1 =>
        simp only [GoodData.B1, hg1, Option.elim_some] at he1
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (by simp only [GoodData.V1, hg1, Option.elim_some]; exact List.mem_toFinset.mpr (mem_pathEdges_mem he1 hve'))))
    · cases hg2 : s.g2 with
      | none => simp [GoodData.B2, hg2] at he2
      | some d2 =>
        simp only [GoodData.B2, hg2, Option.elim_some] at he2
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (by simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (mem_pathEdges_mem he2 hve')))))
  · cases hl : s.limb with
    | none => simp [GoodData.BL, hl] at heL
    | some x =>
      simp only [GoodData.BL, hl, Option.elim_some, Finset.mem_insert, Finset.mem_singleton] at heL
      rcases heL with rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp hve' with rfl | rfl <;>
        exact Finset.mem_union_right _ (by simp [GoodData.VL, hl])

private lemma nat_add_lt_of_le_pred {a b c n : ℕ} (hn : 2 ≤ n) (ha : a ≤ c) (hb : b ≤ n - 2) :
    a + b < n - 1 + c := by omega

private lemma nat_sub2_add1_le {c : ℕ} (hc : 2 ≤ c) : c - 2 + 1 ≤ c - 1 := by omega

private lemma nat_sub3_add1_le {c : ℕ} (hc : 3 ≤ c) : c - 3 + 1 ≤ c - 2 := by omega

private lemma nat_sub1_add_le {a b : ℕ} (ha : 1 ≤ a) : a - 1 + b ≤ a + b - 1 := by omega

private lemma stage3_R_card_limb_none {R B : Finset (Sym2 ℕ)} {s : GoodData}
    (hG : GoodInv R B s) (hl : s.limb = none) :
    R.card ≤ if s.g0 = [] then ceil25 s.ess else ceil25 s.ess - 1 := by
  by_cases hg0 : s.g0 = []
  · rw [if_pos hg0]; exact hG.R_card_le
  · rw [if_neg hg0]
    have hsub : R.card ≤ s.R0.card + s.R12.card := by
      rw [hG.R_eq, show s.RL = ∅ by simp [GoodData.RL, hl], Finset.union_empty]
      exact Finset.card_union_le _ _
    have hr0 := hG.r0_card; rw [if_neg hg0] at hr0
    have h1 : 1 ≤ ceil25 s.V0.card := by
      have hp : 1 ≤ s.g0.length := List.length_pos_of_ne_nil hg0
      rw [hG.V0_card]; simp only [ceil25]; omega
    have h012 : s.R0.card + s.R12.card ≤ ceil25 (s.V0.card + (s.V1.card + s.V2.card)) - 1 := by
      rw [ceil25_add_of_dvd hG.div_cond]
      have hr0' : s.R0.card ≤ ceil25 s.V0.card - 1 := by rw [hG.V0_card]; exact hr0
      exact (Nat.add_le_add hr0' hG.r12_card).trans (nat_sub1_add_le h1)
    have hVL0 : s.VL.card = 0 := by rw [hG.VL_card, hl]; rfl
    have hess : s.ess = s.V0.card + (s.V1.card + s.V2.card) := by
      simp only [GoodData.ess, hVL0]; omega
    rw [hess]; omega

private lemma list_head!_ne_getLast! {L : List ℕ} (hnd : L.Nodup) (hl : 2 ≤ L.length) :
    L.head! ≠ L.getLast! := by
  rcases L with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at hl
  · simp at hl
  · have hnd' := List.nodup_cons.mp hnd
    intro heq
    have hgl : (a :: b :: t).getLast! = (b :: t).getLast! := rfl
    simp only [List.head!_cons, hgl] at heq
    exact hnd'.1 (heq ▸ getLast!_mem_of_ne_nil (List.cons_ne_nil b t))

private lemma stage3_connect_g0 {n bound : ℕ} (hb : bound = n - 1 + ceil25 n)
    {R_H B_H R B : Finset (Sym2 ℕ)} {s : GoodData} {R12L B12L : Finset (Sym2 ℕ)}
    (hG : GoodInv R_H B_H s) (hg0 : s.g0 ≠ [])
    (hR : R = s.R0 ∪ R12L) (hB : B = s.B0 ∪ B12L)
    (hR12L : vertsOf R12L ⊆ s.U12 ∪ s.VL) (hB12L : vertsOf B12L ⊆ s.U12 ∪ s.VL)
    (hRc : R.card ≤ ceil25 n - 1) (hBc : B.card ≤ n - 2)
    (D : List ℕ) (hD_len : 2 ≤ D.length) (hD_nd : D.Nodup) (hD_V : D.toFinset ⊆ s.U12 ∪ s.VL)
    (hD_E : pathEdges D ⊆ B) (hD_n : D.length + s.g0.length = n)
    (r : ℕ) (hr_V : r ∈ s.U12 ∪ s.VL) (hr_ne : r ≠ D.getLast!) (hr_mem : s(D.getLast!, r) ∈ R) :
    Forces n bound (fun _ B' => HasPath (edgeFinsetToGraph B') n) R B := by
  have hD_ne : D ≠ [] := fun h => by simp [h] at hD_len
  have hdisj_U : Disjoint (s.U12 ∪ s.VL) s.U0 :=
    Finset.disjoint_union_left.mpr ⟨hG.disj_0_12.symm, hG.disj_0_L.symm⟩
  let x := D.getLast!
  let x' := D.head!
  let u0 := s.g0.head!
  have hx_V : x ∈ s.U12 ∪ s.VL := hD_V (List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hD_ne))
  have hx'_V : x' ∈ s.U12 ∪ s.VL := hD_V (List.mem_toFinset.mpr (head!_mem_of_ne_nil hD_ne))
  have hu0_U : u0 ∈ s.U0 := Finset.mem_union_left _ (List.mem_toFinset.mpr (head!_mem_of_ne_nil hg0))
  have hxx' : x' ≠ x := list_head!_ne_getLast! hD_nd hD_len
  have hxu0 : x ≠ u0 := fun h => Finset.disjoint_left.mp hdisj_U hx_V (h ▸ hu0_U)
  have hx'u0 : x' ≠ u0 := fun h => Finset.disjoint_left.mp hdisj_U hx'_V (h ▸ hu0_U)
  have hru0 : r ≠ u0 := fun h => Finset.disjoint_left.mp hdisj_U hr_V (h ▸ hu0_U)
  have hnot1 : s(x, u0) ∉ R ∧ s(x, u0) ∉ B := by
    rw [hR, hB]; exact stage3_edge_notMem_of_disj hG hR12L hB12L hx_V hu0_U
  have hc0 : R.card + B.card < bound := by
    have hn3 : 3 ≤ n := by have := List.length_pos_of_ne_nil hg0; omega
    have hc1 : 1 ≤ ceil25 n := by simp only [ceil25]; omega
    rw [hb]; omega
  refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hxu0) hnot1.1 hnot1.2 hc0 ?_ ?_
  · have hc1 : (insert s(x, u0) R).card + B.card < bound := by
      rw [Finset.card_insert_of_notMem hnot1.1]
      have hn3 : 3 ≤ n := by have := List.length_pos_of_ne_nil hg0; omega
      have hcn : 1 ≤ ceil25 n := by simp only [ceil25]; omega
      rw [hb]; omega
    have hx'_all : x' ∈ s.vertsAll := by
      rcases Finset.mem_union.mp hx'_V with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
      · exact Finset.mem_union_right _ h2
    have hx_all : x ∈ s.vertsAll := by
      rcases Finset.mem_union.mp hx_V with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
      · exact Finset.mem_union_right _ h2
    have hu0_all : u0 ∈ s.vertsAll := Finset.mem_union_left _ (Finset.mem_union_left _ hu0_U)
    by_cases hrx' : r = x'
    · by_cases hg01 : s.g0.length = 1
      · let w := freshS s
        have hw_all : w ∉ s.vertsAll := freshS_add_notMem_vertsAll s 0
        have hwR : ∀ e ∈ insert s(x, u0) R, w ∉ e := by
          intro e he hw
          rcases Finset.mem_insert.mp he with rfl | heR
          · rcases Sym2.mem_iff.mp hw with hwx | hwu
            · exact hw_all (hwx ▸ hx_all)
            · exact hw_all (hwu ▸ hu0_all)
          · rw [hR] at heR
            rcases Finset.mem_union.mp heR with hm0 | hm1
            · exact hw_all (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_vertsOf hm0 hw))))
            · exact hw_all (by
                rcases Finset.mem_union.mp (hR12L (mem_vertsOf hm1 hw)) with h1 | h2
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
                · exact Finset.mem_union_right _ h2)
        have hwB : ∀ e ∈ B, w ∉ e := by
          intro e he hw; rw [hB] at he
          rcases Finset.mem_union.mp he with hm0 | hm1
          · exact hw_all (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (List.mem_toFinset.mpr (mem_pathEdges_mem hm0 hw)))))
          · exact hw_all (by
              rcases Finset.mem_union.mp (hB12L (mem_vertsOf hm1 hw)) with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
              · exact Finset.mem_union_right _ h2)
        have hx'w : x' ≠ w := fun h => hw_all (h ▸ hx'_all)
        have hxw : x ≠ w := fun h => hw_all (h ▸ hx_all)
        have hu0w : u0 ≠ w := fun h => hw_all (h ▸ hu0_all)
        have hnotR_w : s(x', w) ∉ insert s(x, u0) R := fun hm => hwR _ hm (Sym2.mem_mk_right x' w)
        have hnotB_w : s(x', w) ∉ B := fun hm => hwB _ hm (Sym2.mem_mk_right x' w)
        have hrx_mem : s(x', x) ∈ insert s(x, u0) R := by
          refine Finset.mem_insert_of_mem ?_
          change s(x', D.getLast!) ∈ R
          rw [← hrx', Sym2.eq_swap]; exact hr_mem
        refine Forces.forceBlue2End hx'w hnotR_w hnotB_w hc1 hxx'.symm hxw hx'u0.symm hu0w hxu0
          hrx_mem (Finset.mem_insert_self s(x, u0) R) ?_
        have hw_D : w ∉ D := fun hm => hw_all (by
          rcases Finset.mem_union.mp (hD_V (List.mem_toFinset.mpr hm)) with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
          · exact Finset.mem_union_right _ h2)
        refine Forces.winB (hasPath_of_list (w :: D) (List.nodup_cons.mpr ⟨hw_D, hD_nd⟩) (by simp; omega) ?_)
        intro e he
        rcases D with _ | ⟨a, t⟩
        · exact absurd rfl hD_ne
        · simp only [pathEdges, Finset.mem_insert] at he ⊢
          rcases he with rfl | ht
          · left; exact Sym2.eq_swap
          · right; exact hD_E ht
      · let u0' := s.g0.getLast!
        have hu0'_U : u0' ∈ s.U0 := Finset.mem_union_left _ (List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hg0))
        have hu0u0' : u0 ≠ u0' := list_head!_ne_getLast! hG.g0_nodup (by have := List.length_pos_of_ne_nil hg0; omega)
        have hx'u0' : x' ≠ u0' := fun h => Finset.disjoint_left.mp hdisj_U hx'_V (h ▸ hu0'_U)
        have hxu0' : x ≠ u0' := fun h => Finset.disjoint_left.mp hdisj_U hx_V (h ▸ hu0'_U)
        have hnot2 : s(x', u0') ∉ R ∧ s(x', u0') ∉ B := by
          rw [hR, hB]; exact stage3_edge_notMem_of_disj hG hR12L hB12L hx'_V hu0'_U
        have hnotR2 : s(x', u0') ∉ insert s(x, u0) R := by
          intro hm; rcases Finset.mem_insert.mp hm with heq | hmR
          · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hu0u0' h2.symm
            · exact hx'u0 h1
          · exact hnot2.1 hmR
        have hrx_mem : s(x', x) ∈ insert s(x, u0) R := by
          refine Finset.mem_insert_of_mem ?_
          change s(x', D.getLast!) ∈ R
          rw [← hrx', Sym2.eq_swap]; exact hr_mem
        refine Forces.forceBlue2End hx'u0' hnotR2 hnot2.2 hc1 hxx'.symm hxu0' hx'u0.symm hu0u0' hxu0
          hrx_mem (Finset.mem_insert_self s(x, u0) R) ?_
        have hnd_all : (D.reverse ++ s.g0.reverse).Nodup := by
          refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr hD_nd, List.nodup_reverse.mpr hG.g0_nodup, ?_⟩
          intro a ha b hb heq; subst heq
          exact Finset.disjoint_left.mp hdisj_U (hD_V (List.mem_toFinset.mpr (List.mem_reverse.mp ha)))
            (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_reverse.mp hb)))
        refine Forces.winB (hasPath_of_list (D.reverse ++ s.g0.reverse) hnd_all (by simp; omega) ?_)
        rw [pathEdges_append_bang (List.reverse_ne_nil_iff.mpr hD_ne) (List.reverse_ne_nil_iff.mpr hg0),
            reverse_getLast!_eq_head! hD_ne, reverse_head!_eq_getLast! hg0, pathEdges_reverse, pathEdges_reverse]
        refine Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _, Finset.union_subset ?_ ?_⟩
        · exact hD_E.trans (Finset.subset_insert _ _)
        · intro e he; exact Finset.mem_insert_of_mem (by rw [hB]; exact Finset.mem_union_left _ he)
    · have hnot2 : s(x', u0) ∉ R ∧ s(x', u0) ∉ B := by
        rw [hR, hB]; exact stage3_edge_notMem_of_disj hG hR12L hB12L hx'_V hu0_U
      have hnotR2 : s(u0, x') ∉ insert s(x, u0) R := by
        rw [Sym2.eq_swap (a := u0) (b := x')]
        intro hm; rcases Finset.mem_insert.mp hm with heq | hmR
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hxx' h1
          · exact hx'u0 h1
        · exact hnot2.1 hmR
      have hnotB2 : s(u0, x') ∉ B := by rw [Sym2.eq_swap]; exact hnot2.2
      refine Forces.forceBlue2End hx'u0.symm hnotR2 hnotB2 hc1 hxu0 hxx'.symm hru0 hrx' hr_ne.symm
        (by rw [Sym2.eq_swap (a := u0) (b := x)]; exact Finset.mem_insert_self s(x, u0) R)
        (Finset.mem_insert_of_mem hr_mem) ?_
      have hnd_all : (D.reverse ++ s.g0).Nodup := by
        refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr hD_nd, hG.g0_nodup, ?_⟩
        intro a ha b hb heq; subst heq
        exact Finset.disjoint_left.mp hdisj_U (hD_V (List.mem_toFinset.mpr (List.mem_reverse.mp ha)))
          (Finset.mem_union_left _ (List.mem_toFinset.mpr hb))
      refine Forces.winB (hasPath_of_list (D.reverse ++ s.g0) hnd_all (by simp; omega) ?_)
      rw [pathEdges_append_bang (List.reverse_ne_nil_iff.mpr hD_ne) hg0,
          reverse_getLast!_eq_head! hD_ne, pathEdges_reverse, Sym2.eq_swap (a := x') (b := u0)]
      refine Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _, Finset.union_subset ?_ ?_⟩
      · exact hD_E.trans (Finset.subset_insert _ _)
      · intro e he; exact Finset.mem_insert_of_mem (by rw [hB]; exact Finset.mem_union_left _ he)
  · have hnd_all : (D ++ s.g0).Nodup := by
      refine List.nodup_append.mpr ⟨hD_nd, hG.g0_nodup, ?_⟩
      intro a ha b hb heq; subst heq
      exact Finset.disjoint_left.mp hdisj_U (hD_V (List.mem_toFinset.mpr ha))
        (Finset.mem_union_left _ (List.mem_toFinset.mpr hb))
    refine Forces.winB (hasPath_of_list (D ++ s.g0) hnd_all (by simp; omega) ?_)
    rw [pathEdges_append_bang hD_ne hg0]
    refine Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _, Finset.union_subset ?_ ?_⟩
    · exact hD_E.trans (Finset.subset_insert _ _)
    · intro e he; exact Finset.mem_insert_of_mem (by rw [hB]; exact Finset.mem_union_left _ he)

private lemma stage3_resolve_limb {n bound : ℕ} (hb : bound = n - 1 + ceil25 n)
    {R B : Finset (Sym2 ℕ)} {s : GoodData} {x : Fin 5 → ℕ}
    (hG : GoodInv R B s) (hl : s.limb = some x) (hess : s.ess = n) :
    Forces n bound (fun R' B' => ∃ R12L B12L PL rL,
      R' = s.R0 ∪ R12L ∧ B' = s.B0 ∪ B12L ∧
      (s.R12 ∪ s.RL) ⊆ R12L ∧ vertsOf R12L ⊆ s.U12 ∪ s.VL ∧
      (∀ e ∈ R12L, e ∈ s.R12 ∪ s.RL ∨ (∀ v ∈ e, v ∈ s.VL)) ∧
      (s.B1 ∪ s.B2 ∪ s.BL) ⊆ B12L ∧ vertsOf B12L ⊆ s.U12 ∪ s.VL ∧
      (∀ e ∈ B12L, e ∈ (s.B1 ∪ s.B2 ∪ s.BL) ∨ (∀ v ∈ e, v ∈ s.VL)) ∧
      R'.card ≤ (if s.g0 = [] then ceil25 n else ceil25 n - 1) ∧
      B'.card ≤ (s.V0.card - 1) + (s.V1.card - 1) + (s.V2.card - 2) + 4 ∧
      PL.length = 5 ∧ PL.Nodup ∧ PL.toFinset = s.VL ∧ PL.head! = x 0 ∧
      pathEdges PL ⊆ B' ∧ rL ∈ s.VL ∧ rL ≠ PL.getLast! ∧ rL ≠ x 0 ∧
      s(PL.getLast!, rL) ∈ R') R B := by
  have hinj := hG.limb_inv x hl
  let w1 := x 0; let u1 := x 1; let u2 := x 2; let w3 := x 3; let w2 := x 4
  have hneL : ∀ i j : Fin 5, i ≠ j → x i ≠ x j := fun i j hij h => hij (hinj h)
  have h_in_VL : ∀ i : Fin 5, x i ∈ s.VL := fun i => by
    simp only [GoodData.VL, hl, Option.elim_some]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hdisj_0L := hG.disj_0_L
  have hdisj_12L := hG.disj_12_L
  have hw1u1 := hneL 0 1 (by decide); have hw1u2 := hneL 0 2 (by decide); have hw1w3 := hneL 0 3 (by decide); have hw1w2 := hneL 0 4 (by decide)
  have hu1u2 := hneL 1 2 (by decide); have hu1w3 := hneL 1 3 (by decide); have hu1w2 := hneL 1 4 (by decide)
  have hu2w3 := hneL 2 3 (by decide); have hu2w2 := hneL 2 4 (by decide); have hw3w2 := hneL 3 4 (by decide)
  have hRL_eq : s.RL = {s(u1, u2)} := by simp [GoodData.RL, hl, u1, u2]
  have hBL_eq : s.BL = {s(w1, u1), s(u1, w2), s(u2, w3)} := by simp [GoodData.BL, hl, w1, u1, u2, w3, w2]
  have hnot_in_R012 : ∀ {p q : ℕ}, p ∈ s.VL → s(p, q) ∉ s.R0 ∪ s.R12 := by
    intro p q hp hm
    rcases Finset.mem_union.mp hm with hm0 | hm12
    · exact Finset.disjoint_left.mp hdisj_0L (Finset.mem_union_right _ (mem_vertsOf hm0 (Sym2.mem_mk_left p q))) hp
    · exact Finset.disjoint_left.mp hdisj_12L (Finset.mem_union_right _ (mem_vertsOf hm12 (Sym2.mem_mk_left p q))) hp
  have hnot_in_B012 : ∀ {p q : ℕ}, p ∈ s.VL → s(p, q) ∉ s.B0 ∪ s.B1 ∪ s.B2 := by
    intro p q hp hm
    rcases Finset.mem_union.mp hm with hm01 | hm2
    · rcases Finset.mem_union.mp hm01 with hm0 | hm1
      · exact Finset.disjoint_left.mp hdisj_0L (Finset.mem_union_left _
          (List.mem_toFinset.mpr (mem_pathEdges_mem hm0 (Sym2.mem_mk_left p q)))) hp
      · cases hg1 : s.g1 with
        | none => simp [GoodData.B1, hg1] at hm1
        | some d1 =>
          simp only [GoodData.B1, hg1, Option.elim_some] at hm1
          exact Finset.disjoint_left.mp hdisj_12L (Finset.mem_union_left _ (Finset.mem_union_left _
            (by simp only [GoodData.V1, hg1, Option.elim_some]; exact List.mem_toFinset.mpr (mem_pathEdges_mem hm1 (Sym2.mem_mk_left p q))))) hp
    · cases hg2 : s.g2 with
      | none => simp [GoodData.B2, hg2] at hm2
      | some d2 =>
        simp only [GoodData.B2, hg2, Option.elim_some] at hm2
        exact Finset.disjoint_left.mp hdisj_12L (Finset.mem_union_left _ (Finset.mem_union_right _
          (by simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (mem_pathEdges_mem hm2 (Sym2.mem_mk_left p q)))))) hp
  have hnotR1 : s(w3, w2) ∉ R := by
    rw [hG.R_eq]; intro hm
    rcases Finset.mem_union.mp hm with hm012 | hmL
    · exact hnot_in_R012 (h_in_VL 3) hm012
    · rw [hRL_eq, Finset.mem_singleton] at hmL
      rcases Sym2.eq_iff.mp hmL with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hu1w3.symm h1; exact hu2w3.symm h1]
  have hnotB1 : s(w3, w2) ∉ B := by
    rw [hG.B_eq]; intro hm
    rcases Finset.mem_union.mp hm with hm012 | hmL
    · exact hnot_in_B012 (h_in_VL 3) hm012
    · rw [hBL_eq] at hmL; simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmL
      rcases hmL with (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨_, h2⟩ | ⟨_, h2⟩)
      · exact hw1w3.symm h1
      · exact hu1w3.symm h1
      · exact hu1w3.symm h1
      · exact hw3w2 h1
      · exact hw3w2.symm h2
      · exact hu2w2.symm h2
  have hn5 : 5 ≤ n := by
    have hVL5 : s.VL.card = 5 := by rw [hG.VL_card, hl]; rfl
    rw [← hess, GoodData.ess, hVL5]; omega
  have hcn2 : 2 ≤ ceil25 n := by simp only [ceil25]; omega
  have h012_R : s.R0.card + s.R12.card ≤ ceil25 n - (if s.g0 = [] then 2 else 3) := by
    have hr0 : s.R0.card ≤ ceil25 s.V0.card - (if s.g0 = [] then 0 else 1) := by
      have hr := hG.r0_card
      by_cases hg0 : s.g0 = []
      · rw [if_pos hg0] at hr ⊢; simp [hr]
      · rw [if_neg hg0] at hr ⊢; rw [hG.V0_card]; exact hr
    have hc1 : s.g0 ≠ [] → 1 ≤ ceil25 s.V0.card := fun hg0 => by
      have := List.length_pos_of_ne_nil hg0
      rw [hG.V0_card]; simp only [ceil25]; omega
    have hVL5 : s.VL.card = 5 := by rw [hG.VL_card, hl]; rfl
    have hc_sum : ceil25 (s.V0.card + (s.V1.card + s.V2.card)) + 2 = ceil25 n := by
      rw [← hess, GoodData.ess, hVL5]
      have : s.V0.card + s.V1.card + s.V2.card + 5 = (s.V0.card + (s.V1.card + s.V2.card)) + 5 := by omega
      rw [this, ceil25_add_of_dvd (Or.inr ⟨1, rfl⟩), ceil25_five]
    rw [ceil25_add_of_dvd hG.div_cond] at hc_sum
    have hr12 := hG.r12_card
    by_cases hg0 : s.g0 = []
    · rw [if_pos hg0] at hr0 ⊢; omega
    · rw [if_neg hg0] at hr0 ⊢; have := hc1 hg0; omega
  have hR_le_base : R.card ≤ (if s.g0 = [] then ceil25 n - 1 else ceil25 n - 2) := by
    have hsub : R.card ≤ s.R0.card + s.R12.card + s.RL.card := by
      rw [hG.R_eq]; exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hRLc : s.RL.card ≤ 1 := by rw [hRL_eq]; exact Finset.card_singleton _ |>.le
    by_cases hg0 : s.g0 = []
    · rw [if_pos hg0] at h012_R ⊢
      exact hsub.trans ((Nat.add_le_add h012_R hRLc).trans (nat_sub2_add1_le hcn2))
    · rw [if_neg hg0] at h012_R ⊢
      have hVL5 : s.VL.card = 5 := by rw [hG.VL_card, hl]; rfl
      have hn6 : 6 ≤ n := by
        have := List.length_pos_of_ne_nil hg0; rw [← hG.V0_card] at this
        rw [← hess, GoodData.ess, hVL5]; omega
      have hcn3 : 3 ≤ ceil25 n := by simp only [ceil25]; omega
      exact hsub.trans ((Nat.add_le_add h012_R hRLc).trans (nat_sub3_add1_le hcn3))
  have hB_le_base : B.card ≤ (s.V0.card - 1) + (s.V1.card - 1) + (s.V2.card - 2) + 3 := by
    have := hG.B_card_le; simp only [hl, Option.elim_some] at this; exact this
  have hB_le_n2 : B.card ≤ n - 2 := by
    have hVL5 : s.VL.card = 5 := by rw [hG.VL_card, hl]; rfl
    rw [← hess, GoodData.ess, hVL5] at *; omega
  have hR_le_n1 : R.card ≤ ceil25 n - 1 := by
    by_cases hg0 : s.g0 = []
    · rw [if_pos hg0] at hR_le_base; exact hR_le_base
    · rw [if_neg hg0] at hR_le_base; exact hR_le_base.trans (Nat.sub_le_sub_left (by decide) _)
  have hlt1 : R.card + B.card < bound := by
    rw [hb]; exact nat_add_lt_of_le_pred (by omega) (hR_le_n1.trans (Nat.sub_le _ _)) hB_le_n2
  refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hw3w2) hnotR1 hnotB1 hlt1 ?_ ?_
  · have hnotR2 : s(w2, u2) ∉ insert s(w3, w2) R := by
      intro hm; rcases Finset.mem_insert.mp hm with heq | hmR
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hw3w2 h1.symm
        · exact hu2w3 h2
      · rw [hG.R_eq] at hmR
        rcases Finset.mem_union.mp hmR with hm012 | hmL
        · exact hnot_in_R012 (h_in_VL 4) hm012
        · rw [hRL_eq, Finset.mem_singleton] at hmL
          rcases Sym2.eq_iff.mp hmL with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hu1w2.symm h1; exact hu2w2.symm h1]
    have hnotB2 : s(w2, u2) ∉ B := by
      rw [hG.B_eq]; intro hm
      rcases Finset.mem_union.mp hm with hm012 | hmL
      · exact hnot_in_B012 (h_in_VL 4) hm012
      · rw [hBL_eq] at hmL; simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmL
        rcases hmL with (⟨_, h2⟩ | ⟨_, h2⟩) | (⟨_, h2⟩ | ⟨h1, h2⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hu1u2 h2.symm
        · exact hw1u2 h2.symm
        · exact hu2w2 h2
        · exact hu1u2 h2.symm
        · exact hu2w2 h1.symm
        · exact hw3w2.symm h1
    have hR_ins1 : (insert s(w3, w2) R).card ≤ ceil25 n := by
      rw [Finset.card_insert_of_notMem hnotR1]
      exact (Nat.add_le_add_right hR_le_n1 1).trans (Nat.sub_add_cancel (by omega : 1 ≤ ceil25 n)).le
    have hlt2 : (insert s(w3, w2) R).card + B.card < bound := by
      rw [hb]; exact nat_add_lt_of_le_pred (by omega) hR_ins1 hB_le_n2
    refine Forces.forceBlue1Ends hu2w2.symm hnotR2 hnotB2 hlt2 hw3w2 hu2w3.symm hu1w2 hu1u2 hu1w3.symm
      (by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (by rw [hG.R_eq, hRL_eq, Sym2.eq_swap]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _))) ?_
    refine Forces.pure ⟨insert s(w3, w2) (s.R12 ∪ s.RL), insert s(w2, u2) (s.B1 ∪ s.B2 ∪ s.BL),
      [w1, u1, w2, u2, w3], w2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, rfl, ?_, h_in_VL 4, hw3w2.symm, hw1w2.symm, ?_⟩
    · rw [hG.R_eq, Finset.union_assoc, Finset.union_insert]
    · rw [hG.B_eq, Finset.union_insert]; simp only [Finset.union_assoc]; rfl
    · exact fun _ h => Finset.mem_insert_of_mem h
    · intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
      rcases Finset.mem_insert.mp he with rfl | he12L
      · rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hve) with rfl | rfl
        · exact Finset.mem_union_right _ (h_in_VL 3)
        · exact Finset.mem_union_right _ (h_in_VL 4)
      · exact stage3_vertsOf_R12_RL hG (Finset.mem_biUnion.mpr ⟨e, he12L, hve⟩)
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he12L
      · right; intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> [exact h_in_VL 3; exact h_in_VL 4]
      · exact Or.inl he12L
    · exact fun _ h => Finset.mem_insert_of_mem h
    · intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
      rcases Finset.mem_insert.mp he with rfl | he12L
      · rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hve) with rfl | rfl
        · exact Finset.mem_union_right _ (h_in_VL 4)
        · exact Finset.mem_union_right _ (h_in_VL 2)
      · exact stage3_vertsOf_B1_B2_BL hG (Finset.mem_biUnion.mpr ⟨e, he12L, hve⟩)
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he12L
      · right; intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> [exact h_in_VL 4; exact h_in_VL 2]
      · exact Or.inl he12L
    · rw [Finset.card_insert_of_notMem hnotR1]
      by_cases hg0 : s.g0 = []
      · rw [if_pos hg0] at hR_le_base ⊢; omega
      · rw [if_neg hg0] at hR_le_base ⊢; omega
    · rw [Finset.card_insert_of_notMem hnotB2]; omega
    · dsimp only [w1, u1, u2, w3, w2]
      simp [hw1u1, hw1w2, hw1u2, hw1w3, hu1w2, hu1u2, hu1w3, hu2w2.symm, hw3w2.symm, hu2w3]
    · ext v; simp only [GoodData.VL, hl, Option.elim_some, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [w1, u1, u2, w3, w2]
    · intro e he
      simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (by rw [hG.B_eq, hBL_eq]; simp)
      · exact Finset.mem_insert_of_mem (by rw [hG.B_eq, hBL_eq]; simp)
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (by rw [hG.B_eq, hBL_eq]; rw [Sym2.eq_swap (a := u2) (b := w3)]; simp)
    · exact Finset.mem_insert_self _ _
  · refine Forces.pure ⟨s.R12 ∪ s.RL, insert s(w3, w2) (s.B1 ∪ s.B2 ∪ s.BL),
      [w1, u1, w2, w3, u2], u1, ?_, ?_, le_rfl, stage3_vertsOf_R12_RL hG, fun _ h => Or.inl h,
      fun _ h => Finset.mem_insert_of_mem h, ?_, ?_, ?_, ?_, rfl, ?_, ?_, rfl, ?_, h_in_VL 1, hu1u2, hw1u1.symm, ?_⟩
    · rw [← Finset.union_assoc, hG.R_eq]
    · rw [hG.B_eq, Finset.union_insert]; simp only [Finset.union_assoc]; rfl
    · intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
      rcases Finset.mem_insert.mp he with rfl | he12L
      · rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hve) with rfl | rfl
        · exact Finset.mem_union_right _ (h_in_VL 3)
        · exact Finset.mem_union_right _ (h_in_VL 4)
      · exact stage3_vertsOf_B1_B2_BL hG (Finset.mem_biUnion.mpr ⟨e, he12L, hve⟩)
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he12L
      · right; intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> [exact h_in_VL 3; exact h_in_VL 4]
      · exact Or.inl he12L
    · by_cases hg0 : s.g0 = []
      · rw [if_pos hg0] at hR_le_base ⊢; omega
      · rw [if_neg hg0] at hR_le_base ⊢; omega
    · rw [Finset.card_insert_of_notMem hnotB1]; omega
    · dsimp only [w1, u1, u2, w3, w2]
      simp [hw1u1, hw1w2, hw1w3, hw1u2, hu1w2, hu1w3, hu1u2, hw3w2.symm, hu2w2.symm, hu2w3.symm]
    · ext v; simp only [GoodData.VL, hl, Option.elim_some, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨2, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [w1, u1, u2, w3, w2]
    · intro e he
      simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (by rw [hG.B_eq, hBL_eq]; simp)
      · exact Finset.mem_insert_of_mem (by rw [hG.B_eq, hBL_eq]; simp)
      · exact by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (by rw [hG.B_eq, hBL_eq]; rw [Sym2.eq_swap (a := w3) (b := u2)]; simp)
    · rw [hG.R_eq]; change s(u2, u1) ∈ s.R0 ∪ s.R12 ∪ s.RL
      rw [hRL_eq, Sym2.eq_swap (a := u2) (b := u1)]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

private lemma stage3_g2_only {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) (hn : 5 ≤ n)
    {R B : Finset (Sym2 ℕ)} {s : GoodData} {d2 : G2Data}
    (hG : GoodInv R B s) (hg1 : s.g1 = none) (hl : s.limb = none) (hg2 : s.g2 = some d2)
    (hess : s.ess = n) (hready : Stage3Ready s) :
    Forces n bound (fun _ B' => HasPath (edgeFinsetToGraph B') n) R B := by
  have hd2 := hG.g2_inv d2 hg2
  have hRc := stage3_R_card_limb_none hG hl
  have hB_le : B.card ≤ (s.V0.card - 1) + (s.V2.card - 2) := by
    have hB := hG.B_card_le
    have hV1 : s.V1.card = 0 := by rw [hG.V1_card, hg1]; rfl
    simp only [hl, Option.elim_none, hV1] at hB; omega
  have hV10 : s.V1 = ∅ := by simp [GoodData.V1, hg1]
  have hVL0 : s.VL = ∅ := by simp [GoodData.VL, hl]
  have hV2_card : s.V2.card = d2.bluePath.length + 1 := by rw [hG.V2_card, hg2]; rfl
  have hne2 : d2.bluePath ≠ [] := fun h => by have := hd2.1; simp [h] at this
  have hRL0 : s.RL = ∅ := by simp [GoodData.RL, hl]
  have hB10 : s.B1 = ∅ := by simp [GoodData.B1, hg1]
  have hBL0 : s.BL = ∅ := by simp [GoodData.BL, hl]
  have hR_eq : R = s.R0 ∪ s.R12 := by rw [hG.R_eq, hRL0, Finset.union_empty]
  have hB_eq : B = s.B0 ∪ s.B2 := by rw [hG.B_eq, hB10, hBL0, Finset.union_empty, Finset.union_empty]
  let last2 := d2.bluePath.getLast!
  have hlast2_V2 : last2 ∈ s.V2 := by
    simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hne2))
  have hu2_V2 : d2.u2 ∈ s.V2 := by
    simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_self _ _
  have hlast2_U12 : last2 ∈ s.U12 := Finset.mem_union_left _ (Finset.mem_union_right _ hlast2_V2)
  have hu2_U12 : d2.u2 ∈ s.U12 := Finset.mem_union_left _ (Finset.mem_union_right _ hu2_V2)
  have hR_sub : vertsOf s.R12 ⊆ s.U12 ∪ s.VL := fun _ hv => Finset.mem_union_left _ (Finset.mem_union_right _ hv)
  have hB_sub : vertsOf s.B2 ⊆ s.U12 ∪ s.VL := fun _ hv => by
    rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
    simp only [GoodData.B2, hg2, Option.elim_some] at he
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (by simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (mem_pathEdges_mem he (Sym2.mem_toFinset.mp hve))))))
  by_cases hg0 : s.g0 = []
  · have hV00 : s.V0.card = 0 := by rw [hG.V0_card, hg0]; rfl
    have hV1c : s.V1.card = 0 := by simp [hV10]
    have hVLc : s.VL.card = 0 := by simp [hVL0]
    have hV2_n : s.V2.card = n := by rw [← hess, GoodData.ess, hV00, hV1c, hVLc]; omega
    rw [if_pos hg0, hess] at hRc
    have hlt : R.card + B.card < bound := by rw [hb]; omega
    let w := freshS s
    have hw_not : w ∉ supp R B := freshS_add_notMem_supp hG 0
    have hw_all : w ∉ s.vertsAll := freshS_add_notMem_vertsAll s 0
    have hw_nP : w ∉ d2.bluePath := fun hm => hw_all (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hm))))))
    have hlast2_w : last2 ≠ w := fun h => hw_all (h ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hlast2_U12))
    have hu2_w : d2.u2 ≠ w := fun h => hw_all (h ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hu2_U12))
    have hz2_all : d2.z2 ∈ s.vertsAll := Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (mem_vertsOf hd2.2.2.2.2.2.2 (Sym2.mem_mk_right d2.u2 d2.z2))))
    have hz2_w : d2.z2 ≠ w := fun h => hw_all (h ▸ hz2_all)
    have hnotR_w : s(last2, w) ∉ R := fun hm => hw_not (mem_supp_of_mem_R hm (Sym2.mem_mk_right last2 w))
    have hnotB_w : s(last2, w) ∉ B := fun hm => hw_not (mem_supp_of_mem_B hm (Sym2.mem_mk_right last2 w))
    rcases hready with hg0' | hg1' | hl' | hess5 | ⟨d2', hg2', hz2eq⟩
    · exact absurd hg0 hg0'
    · simp [hg1] at hg1'
    · simp [hl] at hl'
    · refine Forces.forceBlue2End hlast2_w hnotR_w hnotB_w hlt
        (fun h => hd2.2.2.1 (by change d2.u2 = d2.bluePath.getLast! at h; rw [h]; exact getLast!_mem_of_ne_nil hne2))
        hu2_w hd2.2.2.2.1 hz2_w hd2.2.2.2.2.1.symm
        (by rw [hR_eq]; exact Finset.mem_union_right _ hd2.2.2.2.2.2.1)
        (by rw [hR_eq]; exact Finset.mem_union_right _ hd2.2.2.2.2.2.2) ?_
      refine Forces.winB (hasPath_of_list (d2.bluePath ++ [w]) (List.nodup_append.mpr ⟨hd2.2.1, List.nodup_singleton w, fun a ha b hb heq => by
        simp at hb; subst hb heq; exact hw_nP ha⟩) (by simp; omega) ?_)
      rw [pathEdges_append_bang hne2 (List.cons_ne_nil w [])]
      refine Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _, Finset.union_subset ?_ (by simp [pathEdges])⟩
      intro e he; exact Finset.mem_insert_of_mem (by rw [hB_eq]; exact Finset.mem_union_right _ (by simp [GoodData.B2, hg2, he]))
    · rw [hg2] at hg2'; cases hg2'
      let head2 := d2.bluePath.head!
      have hhead_last : head2 ≠ last2 := list_head!_ne_getLast! hd2.2.1 hd2.1
      have hhead_u2 : d2.u2 ≠ head2 := fun h => hd2.2.2.1 (by change d2.u2 = d2.bluePath.head! at h; rw [h]; exact head!_mem_of_ne_nil hne2)
      have hhead_V2 : head2 ∈ s.V2 := by
        simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (head!_mem_of_ne_nil hne2))
      have hhead_w : head2 ≠ w := fun h => hw_all (h ▸ Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ hhead_V2))))
      have hnotR_hw : s(head2, w) ∉ R := fun hm => hw_not (mem_supp_of_mem_R hm (Sym2.mem_mk_right head2 w))
      have hnotB_hw : s(head2, w) ∉ B := fun hm => hw_not (mem_supp_of_mem_B hm (Sym2.mem_mk_right head2 w))
      have hr1_h : s(head2, d2.u2) ∈ R := by
        change s(d2.bluePath.head!, d2.u2) ∈ R
        rw [← hz2eq, Sym2.eq_swap, hR_eq]; exact Finset.mem_union_right _ hd2.2.2.2.2.2.2
      have hr2_h : s(d2.u2, last2) ∈ R := by
        rw [Sym2.eq_swap, hR_eq]; exact Finset.mem_union_right _ hd2.2.2.2.2.2.1
      refine Forces.forceBlue2End hhead_w hnotR_hw hnotB_hw hlt hhead_u2 hu2_w hhead_last.symm hlast2_w
        (fun h => hd2.2.2.1 (by change d2.u2 = d2.bluePath.getLast! at h; rw [h]; exact getLast!_mem_of_ne_nil hne2)) hr1_h hr2_h ?_
      refine Forces.winB (hasPath_of_list (w :: d2.bluePath) (List.nodup_cons.mpr ⟨hw_nP, hd2.2.1⟩) (by simp; omega) ?_)
      rcases hbp : d2.bluePath with _ | ⟨a, t⟩
      · exact absurd hbp hne2
      · have ha_eq : a = head2 := by simp [head2, hbp]
        intro e he; simp only [pathEdges, Finset.mem_insert] at he ⊢
        rcases he with rfl | ht
        · left; rw [ha_eq]; exact Sym2.eq_swap
        · right; rw [hB_eq]; exact Finset.mem_union_right _ (by simp [GoodData.B2, hg2, hbp]; exact ht)
  · have hV1c : s.V1.card = 0 := by simp [hV10]
    have hVLc : s.VL.card = 0 := by simp [hVL0]
    have hV0c : s.V0.card = s.g0.length := hG.V0_card
    have h_sum : s.g0.length + d2.bluePath.length + 1 = n := by
      rw [← hess, GoodData.ess, hV0c, hV1c, hVLc, hV2_card]; omega
    rw [if_neg hg0, hess] at hRc
    have hcn1 : 1 ≤ ceil25 n := by simp only [ceil25]; omega
    have hlt1 : R.card + B.card < bound := by rw [hb]; omega
    let u0 := s.g0.head!
    let u0' := s.g0.getLast!
    have hu0_U : u0 ∈ s.U0 := Finset.mem_union_left _ (List.mem_toFinset.mpr (head!_mem_of_ne_nil hg0))
    have hu0'_U : u0' ∈ s.U0 := Finset.mem_union_left _ (List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hg0))
    have hdisj_U := hG.disj_0_12
    have hlast_u0 : last2 ≠ u0 := fun h => Finset.disjoint_left.mp hdisj_U hu0_U (h ▸ hlast2_U12)
    have hu2_u0 : d2.u2 ≠ u0 := fun h => Finset.disjoint_left.mp hdisj_U hu0_U (h ▸ hu2_U12)
    have hz2_U12 : d2.z2 ∈ s.U12 := Finset.mem_union_right _ (mem_vertsOf hd2.2.2.2.2.2.2 (Sym2.mem_mk_right d2.u2 d2.z2))
    have hz2_u0 : d2.z2 ≠ u0 := fun h => Finset.disjoint_left.mp hdisj_U hu0_U (h ▸ hz2_U12)
    have hnot1 : s(last2, u0) ∉ R ∧ s(last2, u0) ∉ B := by
      rw [hR_eq, hB_eq]
      exact stage3_edge_notMem_of_disj hG hR_sub hB_sub (Finset.mem_union_left _ hlast2_U12) hu0_U
    refine Forces.forceBlue2End hlast_u0 hnot1.1 hnot1.2 hlt1
      (fun h => hd2.2.2.1 (by change d2.u2 = d2.bluePath.getLast! at h; rw [h]; exact getLast!_mem_of_ne_nil hne2))
      hu2_u0 hd2.2.2.2.1 hz2_u0 hd2.2.2.2.2.1.symm
      (by rw [hR_eq]; exact Finset.mem_union_right _ hd2.2.2.2.2.2.1)
      (by rw [hR_eq]; exact Finset.mem_union_right _ hd2.2.2.2.2.2.2) ?_
    have hu0'_u2 : u0' ≠ d2.u2 := fun h => Finset.disjoint_left.mp hdisj_U hu0'_U (h ▸ hu2_U12)
    have hnot2 : s(u0', d2.u2) ∉ R ∧ s(u0', d2.u2) ∉ B := by
      rw [Sym2.eq_swap, hR_eq, hB_eq]
      exact stage3_edge_notMem_of_disj hG hR_sub hB_sub (Finset.mem_union_left _ hu2_U12) hu0'_U
    have hnotB2 : s(u0', d2.u2) ∉ insert s(last2, u0) B := by
      intro hm; rcases Finset.mem_insert.mp hm with heq | hmB
      · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hu2_u0 h2
        · exact hd2.2.2.1 (by change d2.u2 = d2.bluePath.getLast! at h2; rw [h2]; exact getLast!_mem_of_ne_nil hne2)
      · exact hnot2.2 hmB
    have hlt2 : R.card + (insert s(last2, u0) B).card < bound := by
      rw [Finset.card_insert_of_notMem hnot1.2, hb]; omega
    refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hu0'_u2) hnot2.1 hnotB2 hlt2 ?_ ?_
    · let w := freshS s
      have hw_all : w ∉ s.vertsAll := freshS_add_notMem_vertsAll s 0
      have hw_nR : w ∉ supp R B := freshS_add_notMem_supp hG 0
      have hu0'_all : u0' ∈ s.vertsAll := Finset.mem_union_left _ (Finset.mem_union_left _ hu0'_U)
      have hu2_all : d2.u2 ∈ s.vertsAll := Finset.mem_union_left _ (Finset.mem_union_right _ hu2_U12)
      have hlast_all : last2 ∈ s.vertsAll := Finset.mem_union_left _ (Finset.mem_union_right _ hlast2_U12)
      have hu0'w : u0' ≠ w := fun h => hw_all (h ▸ hu0'_all)
      have hu2w : d2.u2 ≠ w := fun h => hw_all (h ▸ hu2_all)
      have hlastw : last2 ≠ w := fun h => hw_all (h ▸ hlast_all)
      have hu0'last : d2.bluePath.getLast! ≠ u0' := fun h => Finset.disjoint_left.mp hdisj_U hu0'_U (h ▸ hlast2_U12)
      have hnotR_w : s(u0', w) ∉ insert s(u0', d2.u2) R := by
        intro hm; rcases Finset.mem_insert.mp hm with heq | hmR
        · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hu2w h2.symm
          · exact hu0'_u2 h1
        · exact hw_nR (mem_supp_of_mem_R hmR (Sym2.mem_mk_right u0' w))
      have hnotB_w : s(u0', w) ∉ insert s(last2, u0) B := by
        intro hm; rcases Finset.mem_insert.mp hm with heq | hmB
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hu0'last h1.symm
          · exact hlastw h2.symm
        · exact hw_nR (mem_supp_of_mem_B hmB (Sym2.mem_mk_right u0' w))
      have hR1c : (insert s(u0', d2.u2) R).card ≤ ceil25 n := by
        rw [Finset.card_insert_of_notMem hnot2.1]; omega
      have hB1c : (insert s(last2, u0) B).card ≤ n - 2 := by
        rw [Finset.card_insert_of_notMem hnot1.2]
        rw [hV0c, hV2_card] at hB_le
        have hg0p : 1 ≤ s.g0.length := List.length_pos_of_ne_nil hg0
        have hd2p : 2 ≤ d2.bluePath.length := hd2.1
        omega
      have hlt3 : (insert s(u0', d2.u2) R).card + (insert s(last2, u0) B).card < bound := by
        rw [hb]; exact nat_add_lt_of_le_pred (by omega) hR1c hB1c
      refine Forces.forceBlue2End hu0'w hnotR_w hnotB_w hlt3 hu0'_u2.symm hu2w hu0'last hlastw
        (fun h => hd2.2.2.1 (h ▸ getLast!_mem_of_ne_nil hne2))
        (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (by rw [hR_eq, Sym2.eq_swap (a := d2.u2) (b := last2)]; exact Finset.mem_union_right _ hd2.2.2.2.2.2.1)) ?_
      have hnd_all : (d2.bluePath ++ s.g0 ++ [w]).Nodup := by
        refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hd2.2.1, hG.g0_nodup, fun a ha b hb heq => by
          subst heq
          exact Finset.disjoint_left.mp hdisj_U (Finset.mem_union_left _ (List.mem_toFinset.mpr hb))
            (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr ha))))⟩,
          List.nodup_singleton w, fun a ha b hb heq => by
            simp at hb; subst hb heq
            rcases List.mem_append.mp ha with h1 | h2
            · exact hw_all (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (by simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr h1))))))
            · exact hw_all (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr h2))))⟩
      refine Forces.winB (hasPath_of_list (d2.bluePath ++ s.g0 ++ [w]) hnd_all (by simp; omega) ?_)
      rw [pathEdges_append_bang (List.append_ne_nil_of_right_ne_nil _ hg0) (List.cons_ne_nil w []),
          append_getLast! hg0, pathEdges_append_bang hne2 hg0]
      simp only [pathEdges, Finset.union_empty]
      refine Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _, Finset.insert_subset_iff.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Finset.union_subset ?_ ?_⟩⟩
      · intro e he; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by rw [hB_eq]; exact Finset.mem_union_right _ (by simp [GoodData.B2, hg2, he])))
      · intro e he; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by rw [hB_eq]; exact Finset.mem_union_left _ he))
    · have hnd_all : (d2.bluePath ++ s.g0 ++ [d2.u2]).Nodup := by
        refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hd2.2.1, hG.g0_nodup, fun a ha b hb heq => by
          subst heq
          exact Finset.disjoint_left.mp hdisj_U (Finset.mem_union_left _ (List.mem_toFinset.mpr hb))
            (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr ha))))⟩,
          List.nodup_singleton d2.u2, fun a ha b hb heq => by
            simp at hb; subst hb heq
            rcases List.mem_append.mp ha with h1 | h2
            · exact hd2.2.2.1 h1
            · exact Finset.disjoint_left.mp hdisj_U (Finset.mem_union_left _ (List.mem_toFinset.mpr h2)) hu2_U12⟩
      refine Forces.winB (hasPath_of_list (d2.bluePath ++ s.g0 ++ [d2.u2]) hnd_all (by simp; omega) ?_)
      rw [pathEdges_append_bang (List.append_ne_nil_of_right_ne_nil _ hg0) (List.cons_ne_nil d2.u2 []),
          append_getLast! hg0, pathEdges_append_bang hne2 hg0]
      simp only [pathEdges, Finset.union_empty]
      refine Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _, Finset.insert_subset_iff.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Finset.union_subset ?_ ?_⟩⟩
      · intro e he; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by rw [hB_eq]; exact Finset.mem_union_right _ (by simp [GoodData.B2, hg2, he])))
      · intro e he; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by rw [hB_eq]; exact Finset.mem_union_left _ he))

private lemma stage3_after_F1 {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) (hn : 5 ≤ n)
    {R_H B_H R B : Finset (Sym2 ℕ)} {s : GoodData} {R12L B12L : Finset (Sym2 ℕ)}
    (hG : GoodInv R_H B_H s)
    (hR : R = s.R0 ∪ R12L) (hB : B = s.B0 ∪ B12L)
    (hR12_sub : s.R12 ⊆ R12L) (hB2_sub : s.B2 ⊆ B12L) (hR12L : vertsOf R12L ⊆ s.U12 ∪ s.VL)
    (hB12L : vertsOf B12L ⊆ s.U12 ∪ s.VL)
    (hR12L_diff : ∀ e ∈ R12L, e ∈ s.R12 ∪ s.RL ∨ (∀ v ∈ e, v ∈ s.VL))
    (hB12L_diff : ∀ e ∈ B12L, e ∈ (s.B1 ∪ s.B2 ∪ s.BL) ∨ (∀ v ∈ e, v ∈ s.V1 ∪ s.VL))
    (hRc : R.card ≤ if s.g0 = [] then ceil25 n else ceil25 n - 1)
    (hBc : B.card ≤ (s.V0.card - 1) + ((s.V1.card + s.VL.card) - 1) + (s.V2.card - 2))
    (P1 : List ℕ) (r1 : ℕ) (hP1_ne : P1 ≠ []) (hP1_nd : P1.Nodup)
    (hP1_V : P1.toFinset = s.V1 ∪ s.VL) (hP1_E : pathEdges P1 ⊆ B)
    (hr1_V : r1 ∈ s.U12 ∪ s.VL) (hr1_ne : r1 ≠ P1.getLast!) (hr1_mem : s(P1.getLast!, r1) ∈ R)
    (hg1_match : ∀ d1, s.g1 = some d1 → P1.getLast! = d1.verts.getLast! ∧ r1 = d1.r2)
    (hno_g1 : s.g1 = none → P1.head! ∈ s.VL ∧ P1.getLast! ∈ s.VL ∧ r1 ∈ s.VL)
    (hg2_none_len : s.g2 = none → 2 ≤ P1.length)
    (hL_head : s.limb.isSome → P1.head! ∈ s.VL)
    (hL_none : s.limb = none → ∀ d1, s.g1 = some d1 → P1 = d1.verts)
    (hess : s.ess = n) :
    Forces n bound (fun _ B' => HasPath (edgeFinsetToGraph B') n) R B := by
  have hP1_len_card : P1.length = s.V1.card + s.VL.card := by
    rw [← List.toFinset_card_of_nodup hP1_nd, hP1_V, Finset.card_union_of_disjoint]
    exact hG.disj_12_L.mono (Finset.subset_union_left.trans Finset.subset_union_left) le_rfl
  have hdisj_0 : Disjoint (s.U12 ∪ s.VL) s.U0 :=
    Finset.disjoint_union_left.mpr ⟨hG.disj_0_12.symm, hG.disj_0_L.symm⟩
  have hdisj_V1L_V2 : Disjoint (s.V1 ∪ s.VL) s.V2 := by
    refine Finset.disjoint_union_left.mpr ⟨hG.disj_V1_V2, ?_⟩
    exact hG.disj_12_L.symm.mono le_rfl (Finset.subset_union_right.trans Finset.subset_union_left)
  cases hg2 : s.g2 with
  | none =>
    have hV20 : s.V2.card = 0 := by simp [GoodData.V2, hg2]
    by_cases hg0 : s.g0 = []
    · have hV00 : s.V0.card = 0 := by rw [hG.V0_card, hg0]; rfl
      have hlen_n : P1.length = n := by rw [hP1_len_card, ← hess, GoodData.ess, hV00, hV20]; omega
      exact Forces.winB (hasPath_of_list P1 hP1_nd (by omega) hP1_E)
    · rw [if_neg hg0] at hRc
      have hV0c : s.V0.card = s.g0.length := hG.V0_card
      have hP1_n : P1.length + s.g0.length = n := by
        rw [hP1_len_card, ← hV0c, ← hess, GoodData.ess, hV20]; omega
      have hB_n2 : B.card ≤ n - 2 := by
        have h1 : 1 ≤ s.V0.card := by rw [hV0c]; exact List.length_pos_of_ne_nil hg0
        have h2 : 1 ≤ s.V1.card + s.VL.card := by have := List.length_pos_of_ne_nil hP1_ne; omega
        have hn_eq : s.V0.card + (s.V1.card + s.VL.card) = n := by
          rw [← hess, GoodData.ess, hV20]; omega
        rw [hV20] at hBc; omega
      exact stage3_connect_g0 hb hG hg0 hR hB hR12L hB12L hRc hB_n2 P1 (hg2_none_len hg2) hP1_nd
        (hP1_V ▸ Finset.union_subset (fun _ hv => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv))) Finset.subset_union_right)
        hP1_E hP1_n r1 hr1_V hr1_ne hr1_mem
  | some d2 =>
    have hd2 := hG.g2_inv d2 hg2
    have hne2 : d2.bluePath ≠ [] := fun h => by have := hd2.1; simp [h] at this
    have hV2_card : s.V2.card = d2.bluePath.length + 1 := by rw [hG.V2_card, hg2]; rfl
    let v1 := P1.getLast!
    let v0 := P1.head!
    let u2 := d2.u2
    let z2 := d2.z2
    let last2 := d2.bluePath.getLast!
    have hv1_V1L : v1 ∈ s.V1 ∪ s.VL := by rw [← hP1_V]; exact List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hP1_ne)
    have hv0_V1L : v0 ∈ s.V1 ∪ s.VL := by rw [← hP1_V]; exact List.mem_toFinset.mpr (head!_mem_of_ne_nil hP1_ne)
    have hu2_V2 : u2 ∈ s.V2 := by simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_self _ _
    have hlast2_V2 : last2 ∈ s.V2 := by
      simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hne2))
    have hv1_u2 : v1 ≠ u2 := fun h => Finset.disjoint_left.mp hdisj_V1L_V2 hv1_V1L (h ▸ hu2_V2)
    have hlast2_v0 : last2 ≠ v0 := fun h => Finset.disjoint_left.mp hdisj_V1L_V2 hv0_V1L (h ▸ hlast2_V2)
    have hv1_not_U0 : v1 ∉ s.U0 := fun h => Finset.disjoint_left.mp hdisj_0 (Finset.union_subset (fun _ hv => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv))) Finset.subset_union_right hv1_V1L) h
    have hv0_not_U0 : v0 ∉ s.U0 := fun h => Finset.disjoint_left.mp hdisj_0 (Finset.union_subset (fun _ hv => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv))) Finset.subset_union_right hv0_V1L) h
    have hu2_not_U0 : u2 ∉ s.U0 := fun h => Finset.disjoint_left.mp hG.disj_0_12 h (Finset.mem_union_left _ (Finset.mem_union_right _ hu2_V2))
    have hlast2_not_U0 : last2 ∉ s.U0 := fun h => Finset.disjoint_left.mp hG.disj_0_12 h (Finset.mem_union_left _ (Finset.mem_union_right _ hlast2_V2))
    have hu2_not_VL : u2 ∉ s.VL := fun h => Finset.disjoint_left.mp hG.disj_12_L (Finset.mem_union_left _ (Finset.mem_union_right _ hu2_V2)) h
    have hlast2_not_VL : last2 ∉ s.VL := fun h => Finset.disjoint_left.mp hG.disj_12_L (Finset.mem_union_left _ (Finset.mem_union_right _ hlast2_V2)) h
    have hnot_in_R0B0 : ∀ {p q : ℕ}, p ∉ s.U0 → s(p, q) ∉ s.R0 ∧ s(p, q) ∉ s.B0 := by
      intro p q hp
      constructor
      · intro hm; exact hp (Finset.mem_union_right _ (mem_vertsOf hm (Sym2.mem_mk_left p q)))
      · intro hm; exact hp (Finset.mem_union_left _ (List.mem_toFinset.mpr (mem_pathEdges_mem hm (Sym2.mem_mk_left p q))))
    have hnot_in_RLBL : ∀ {p q : ℕ}, p ∉ s.VL → s(p, q) ∉ s.RL ∧ s(p, q) ∉ s.BL := by
      intro p q hp; constructor
      · intro hm; cases hlimb : s.limb with
        | none => simp [GoodData.RL, hlimb] at hm
        | some x =>
          simp only [GoodData.RL, hlimb, Option.elim_some, Finset.mem_singleton] at hm
          exact hp (by
            have hmem : p ∈ s(x 1, x 2) := hm ▸ Sym2.mem_mk_left p q
            rw [GoodData.VL, hlimb]; simp only [Option.elim_some]
            rcases Sym2.mem_iff.mp hmem with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · intro hm; cases hlimb : s.limb with
        | none => simp [GoodData.BL, hlimb] at hm
        | some x =>
          have hmem_L : p ∈ s.VL := by
            have hSub : ∀ e ∈ s.BL, p ∈ e → p ∈ s.VL := by
              intro e he hpe
              simp only [GoodData.BL, hlimb, Option.elim_some, Finset.mem_insert, Finset.mem_singleton] at he
              simp only [GoodData.VL, hlimb, Option.elim_some]
              rcases he with rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp hpe with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            exact hSub _ hm (Sym2.mem_mk_left p q)
          exact hp hmem_L
    have hv1u2_notR12 : s(v1, u2) ∉ s.R12 := by
      cases hg1 : s.g1 with
      | none =>
        have hvl := (hno_g1 hg1).2.1
        intro hm; exact hu2_not_VL (by
          have : v1 ∈ s.U12 := Finset.mem_union_right _ (mem_vertsOf hm (Sym2.mem_mk_left v1 u2))
          exact absurd this (fun h => Finset.disjoint_left.mp hG.disj_12_L h hvl))
      | some d1 =>
        have hm1 := (hg1_match d1 hg1).1
        change s(P1.getLast!, u2) ∉ s.R12
        rw [hm1]; exact (hG.g12_disj d1 hg1 d2 hg2).2.2.2
    have hnotR_v1u2 : s(v1, u2) ∉ R := by
      rw [hR]; intro hm; rcases Finset.mem_union.mp hm with hm0 | hm1
      · exact (hnot_in_R0B0 hu2_not_U0).1 (by rwa [Sym2.eq_swap])
      · rcases hR12L_diff _ hm1 with h12L | hVL
        · rcases Finset.mem_union.mp h12L with h12 | hL
          · exact hv1u2_notR12 h12
          · exact (hnot_in_RLBL hu2_not_VL).1 (by rwa [Sym2.eq_swap])
        · exact hu2_not_VL (hVL u2 (Sym2.mem_mk_right v1 u2))
    have hnotB_v1u2 : s(v1, u2) ∉ B := by
      rw [hB]; intro hm; rcases Finset.mem_union.mp hm with hm0 | hm1
      · exact (hnot_in_R0B0 hu2_not_U0).2 (by rwa [Sym2.eq_swap])
      · rcases hB12L_diff _ hm1 with h12L | hV1L
        · rcases Finset.mem_union.mp h12L with h12 | hL
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · cases hg1 : s.g1 with
              | none => simp [GoodData.B1, hg1] at h1
              | some d1 =>
                simp only [GoodData.B1, hg1, Option.elim_some] at h1
                have hu2_V1 : u2 ∈ s.V1 := by
                  simp only [GoodData.V1, hg1, Option.elim_some]; exact List.mem_toFinset.mpr (mem_pathEdges_mem h1 (Sym2.mem_mk_right v1 u2))
                exact Finset.disjoint_left.mp hG.disj_V1_V2 hu2_V1 hu2_V2
            · simp only [GoodData.B2, hg2, Option.elim_some] at h2
              exact hd2.2.2.1 (mem_pathEdges_mem h2 (Sym2.mem_mk_right v1 u2))
          · exact (hnot_in_RLBL hu2_not_VL).2 (by rwa [Sym2.eq_swap])
        · exact Finset.disjoint_left.mp hdisj_V1L_V2 (hV1L u2 (Sym2.mem_mk_right v1 u2)) hu2_V2
    have hr1_u2 : r1 ≠ u2 := fun heq => by
      have : s(v1, u2) ∈ R := heq ▸ hr1_mem
      exact hnotR_v1u2 this
    have hz2_v1 : z2 ≠ v1 := fun heq => by
      have hm12 : s(v1, u2) ∈ s.R12 := by rw [← heq, Sym2.eq_swap]; exact hd2.2.2.2.2.2.2
      exact hv1u2_notR12 hm12
    have hlast2v0_notR12 : s(last2, v0) ∉ s.R12 := by
      cases hl : s.limb with
      | none =>
        cases hg1 : s.g1 with
        | none =>
          have hvl := (hno_g1 hg1).1
          intro hm; exact hlast2_not_VL (by
            have : v0 ∈ s.U12 := Finset.mem_union_right _ (mem_vertsOf hm (Sym2.mem_mk_right last2 v0))
            exact absurd this (fun h => Finset.disjoint_left.mp hG.disj_12_L h hvl))
        | some d1 =>
          have hp := hL_none hl d1 hg1
          have hv0e : v0 = d1.verts.head! := by simp [v0, hp]
          rw [hv0e, Sym2.eq_swap]
          exact (hG.g12_disj d1 hg1 d2 hg2).1
      | some x =>
        have hvl := hL_head (by simp [hl])
        intro hm; exact hlast2_not_VL (by
          have : v0 ∈ s.U12 := Finset.mem_union_right _ (mem_vertsOf hm (Sym2.mem_mk_right last2 v0))
          exact absurd this (fun h => Finset.disjoint_left.mp hG.disj_12_L h hvl))
    have hnotR_l2v0 : s(last2, v0) ∉ R := by
      rw [hR]; intro hm; rcases Finset.mem_union.mp hm with hm0 | hm1
      · exact (hnot_in_R0B0 hlast2_not_U0).1 hm0
      · rcases hR12L_diff _ hm1 with h12L | hVL
        · rcases Finset.mem_union.mp h12L with h12 | hL
          · exact hlast2v0_notR12 h12
          · exact (hnot_in_RLBL hlast2_not_VL).1 hL
        · exact hlast2_not_VL (hVL last2 (Sym2.mem_mk_left last2 v0))
    have hnotB_l2v0 : s(last2, v0) ∉ insert s(v1, u2) B := by
      intro hm; rcases Finset.mem_insert.mp hm with heq | hmB
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd (h1 ▸ hlast2_V2) (fun hh => Finset.disjoint_left.mp hdisj_V1L_V2 hv1_V1L hh)
        · exact hd2.2.2.1 (by change last2 = d2.u2 at h1; rw [← h1]; exact getLast!_mem_of_ne_nil hne2)
      · rw [hB] at hmB; rcases Finset.mem_union.mp hmB with hm0 | hm1
        · exact (hnot_in_R0B0 hlast2_not_U0).2 hm0
        · rcases hB12L_diff _ hm1 with h12L | hV1L
          · rcases Finset.mem_union.mp h12L with h12 | hL
            · rcases Finset.mem_union.mp h12 with h1 | h2
              · cases hg1 : s.g1 with
                | none => simp [GoodData.B1, hg1] at h1
                | some d1 =>
                  simp only [GoodData.B1, hg1, Option.elim_some] at h1
                  have hlV1 : last2 ∈ s.V1 := by
                    simp only [GoodData.V1, hg1, Option.elim_some]; exact List.mem_toFinset.mpr (mem_pathEdges_mem h1 (Sym2.mem_mk_left last2 v0))
                  exact Finset.disjoint_left.mp hG.disj_V1_V2 hlV1 hlast2_V2
              · simp only [GoodData.B2, hg2, Option.elim_some] at h2
                have hv0V2 : v0 ∈ s.V2 := by
                  simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (mem_pathEdges_mem h2 (Sym2.mem_mk_right last2 v0)))
                exact Finset.disjoint_left.mp hdisj_V1L_V2 hv0_V1L hv0V2
            · exact (hnot_in_RLBL hlast2_not_VL).2 hL
          · exact Finset.disjoint_left.mp hdisj_V1L_V2 (hV1L last2 (Sym2.mem_mk_left last2 v0)) hlast2_V2
    have hV2_ge3 : 3 ≤ s.V2.card := by rw [hV2_card]; have := hd2.1; omega
    have hV1L_ge1 : 1 ≤ s.V1.card + s.VL.card := by have := List.length_pos_of_ne_nil hP1_ne; omega
    have h_ess_eq : n = s.V0.card + s.V1.card + s.V2.card + s.VL.card := by rw [← hess, GoodData.ess]
    have hB_n3 : B.card ≤ n - 3 := by omega
    have hR_le_n : R.card ≤ ceil25 n := by
      by_cases hg0 : s.g0 = []
      · rw [if_pos hg0] at hRc; exact hRc
      · rw [if_neg hg0] at hRc; omega
    have hlt1 : R.card + B.card < bound := by
      rw [hb]; exact nat_add_lt_of_le_pred (by omega) hR_le_n (by omega)
    have hB_ins_n2 : (insert s(v1, u2) B).card ≤ n - 2 := by
      rw [Finset.card_insert_of_notMem hnotB_v1u2]; omega
    have hlt2 : R.card + (insert s(v1, u2) B).card < bound := by
      rw [hb]; exact nat_add_lt_of_le_pred (by omega) hR_le_n hB_ins_n2
    by_cases hr1z2 : r1 = z2
    · have hv1_l2 : v1 ≠ last2 := fun h => Finset.disjoint_left.mp hdisj_V1L_V2 hv1_V1L (h ▸ hlast2_V2)
      have hz2_l2 : z2 ≠ last2 := hd2.2.2.2.1
      have hu2_l2 : u2 ≠ last2 := fun h => hd2.2.2.1 (by change d2.u2 = d2.bluePath.getLast! at h; rw [h]; exact getLast!_mem_of_ne_nil hne2)
      have hr1_l2 : r1 ≠ last2 := hr1z2 ▸ hz2_l2
      refine Forces.winR (hasPath4_of_vertices hr1_ne.symm hv1_u2 hv1_l2 hr1_u2 hr1_l2 hu2_l2
        hr1_mem
        (by change s(r1, d2.u2) ∈ R; rw [hr1z2, Sym2.eq_swap, hR]; exact Finset.mem_union_right _ (hR12_sub hd2.2.2.2.2.2.2))
        (by rw [Sym2.eq_swap, hR]; exact Finset.mem_union_right _ (hR12_sub hd2.2.2.2.2.2.1)))
    · refine Forces.forceBlue1Ends hv1_u2 hnotR_v1u2 hnotB_v1u2 hlt1 hr1_ne hr1_u2 hz2_v1 hd2.2.2.2.2.1 hr1z2
        (by rw [Sym2.eq_swap]; exact hr1_mem)
        (by rw [hR]; exact Finset.mem_union_right _ (hR12_sub hd2.2.2.2.2.2.2)) ?_
      have hz2_v0 : z2 ≠ v0 := by
        intro heq
        cases hl : s.limb with
        | none =>
          cases hg1 : s.g1 with
          | none =>
            have hvl := (hno_g1 hg1).1
            exact Finset.disjoint_left.mp hG.disj_12_L
              (Finset.mem_union_right _ (mem_vertsOf hd2.2.2.2.2.2.2 (Sym2.mem_mk_right u2 z2))) (heq ▸ hvl)
          | some d1 =>
            have hp := hL_none hl d1 hg1
            have hv0e : v0 = d1.verts.head! := by simp [v0, hp]
            have hm12 : s(d1.verts.head!, u2) ∈ s.R12 := by
              rw [← hv0e, ← heq, Sym2.eq_swap]; exact hd2.2.2.2.2.2.2
            exact (hG.g12_disj d1 hg1 d2 hg2).2.1 hm12
        | some x =>
          have hvl := hL_head (by simp [hl])
          exact Finset.disjoint_left.mp hG.disj_12_L
            (Finset.mem_union_right _ (mem_vertsOf hd2.2.2.2.2.2.2 (Sym2.mem_mk_right u2 z2))) (heq ▸ hvl)
      refine Forces.forceBlue2End hlast2_v0 hnotR_l2v0 hnotB_l2v0 hlt2
        (fun h => hd2.2.2.1 (by change d2.u2 = d2.bluePath.getLast! at h; rw [h]; exact getLast!_mem_of_ne_nil hne2))
        (fun h => Finset.disjoint_left.mp hdisj_V1L_V2 hv0_V1L (h ▸ hu2_V2))
        hd2.2.2.2.1 hz2_v0 hd2.2.2.2.2.1.symm
        (by rw [hR]; exact Finset.mem_union_right _ (hR12_sub hd2.2.2.2.2.2.1))
        (by rw [hR]; exact Finset.mem_union_right _ (hR12_sub hd2.2.2.2.2.2.2)) ?_
      let D := d2.bluePath ++ P1 ++ [u2]
      have hD_nd : D.Nodup := by
        refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hd2.2.1, hP1_nd, fun a ha b hb heq => by
          subst heq
          exact Finset.disjoint_left.mp hdisj_V1L_V2 (hP1_V ▸ List.mem_toFinset.mpr hb)
            (by simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr ha))⟩,
          List.nodup_singleton u2, fun a ha b hb heq => by
            simp at hb; subst hb heq
            rcases List.mem_append.mp ha with h1 | h2
            · exact hd2.2.2.1 h1
            · exact Finset.disjoint_left.mp hdisj_V1L_V2 (hP1_V ▸ List.mem_toFinset.mpr h2) hu2_V2⟩
      have hD_len_eq : D.length = s.V2.card + s.V1.card + s.VL.card := by
        simp only [D, List.length_append, List.length_cons, List.length_nil]
        rw [hV2_card, hP1_len_card]; omega
      have hD_E : pathEdges D ⊆ insert s(last2, v0) (insert s(v1, u2) B) := by
        rw [show D = d2.bluePath ++ P1 ++ [u2] from rfl,
            pathEdges_append_bang (List.append_ne_nil_of_right_ne_nil _ hP1_ne) (List.cons_ne_nil u2 []),
            append_getLast! hP1_ne, pathEdges_append_bang hne2 hP1_ne]
        simp only [pathEdges, Finset.union_empty]
        refine Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _, Finset.union_subset ?_ ?_⟩⟩
        · intro e he; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by rw [hB]; exact Finset.mem_union_right _ (hB2_sub (by simp [GoodData.B2, hg2, he]))))
        · exact hP1_E.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
      by_cases hg0 : s.g0 = []
      · have hV00 : s.V0.card = 0 := by rw [hG.V0_card, hg0]; rfl
        have hlen_n : D.length = n := by rw [hD_len_eq, ← hess, GoodData.ess, hV00]; omega
        exact Forces.winB (hasPath_of_list D hD_nd (by omega) hD_E)
      · rw [if_neg hg0] at hRc
        have hV0c : s.V0.card = s.g0.length := hG.V0_card
        have hD_n : D.length + s.g0.length = n := by rw [hD_len_eq, ← hV0c, ← hess, GoodData.ess]; omega
        have hB_n2 : (insert s(last2, v0) (insert s(v1, u2) B)).card ≤ n - 2 := by
          rw [Finset.card_insert_of_notMem hnotB_l2v0, Finset.card_insert_of_notMem hnotB_v1u2, ← hess, GoodData.ess] at *
          have := List.length_pos_of_ne_nil hg0; omega
        have hD_V : D.toFinset ⊆ s.U12 ∪ s.VL := by
          intro w hw
          simp only [D, List.mem_toFinset, List.mem_append, List.mem_singleton] at hw
          rcases hw with (h1 | h2) | rfl
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (by simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr h1))))
          · exact Finset.union_subset (fun _ hv => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv))) Finset.subset_union_right (hP1_V ▸ List.mem_toFinset.mpr h2)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hu2_V2))
        have hB12L_sub : vertsOf (insert s(last2, v0) (insert s(v1, u2) B12L)) ⊆ s.U12 ∪ s.VL := by
          intro w hw
          rcases Finset.mem_biUnion.mp hw with ⟨e, he, hwe⟩
          have hwe' := Sym2.mem_toFinset.mp hwe
          rcases Finset.mem_insert.mp he with rfl | he1
          · rcases Sym2.mem_iff.mp hwe' with rfl | rfl
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hlast2_V2))
            · exact Finset.union_subset (fun _ hv => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv))) Finset.subset_union_right hv0_V1L
          · rcases Finset.mem_insert.mp he1 with rfl | heB
            · rcases Sym2.mem_iff.mp hwe' with rfl | rfl
              · exact Finset.union_subset (fun _ hv => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv))) Finset.subset_union_right hv1_V1L
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hu2_V2))
            · exact hB12L (mem_vertsOf heB hwe')
        exact stage3_connect_g0 hb hG hg0 hR (by
            rw [hB, ← Finset.union_insert, ← Finset.union_insert])
          hR12L hB12L_sub hRc hB_n2 D (by omega) hD_nd hD_V hD_E hD_n z2
          (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_vertsOf hd2.2.2.2.2.2.2 (Sym2.mem_mk_right u2 z2))))
          (by simpa [D, append_getLast!] using hd2.2.2.2.2.1)
          (by change s((d2.bluePath ++ P1 ++ [u2]).getLast!, z2) ∈ R
              have hgl : (d2.bluePath ++ P1 ++ [u2]).getLast! = u2 := by rw [append_getLast! (List.cons_ne_nil u2 [])]; rfl
              rw [hgl, hR]; exact Finset.mem_union_right _ (hR12_sub hd2.2.2.2.2.2.2))

lemma stage3_of_good {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) (hn : 5 ≤ n) :
    ∀ R B s, GoodInv R B s → s.ess = n → Stage3Ready s →
      Forces n bound (fun _ B' => HasPath (edgeFinsetToGraph B') n) R B := by
  intro R B s hG hess hready
  cases hl : s.limb with
  | some x =>
    refine (stage3_resolve_limb hb hG hl hess).bind (fun R1 B1 ⟨R12L, B12L, PL, rL,
      hR1, hB1, hR12L_sup, hR12L_V, hR12L_diff, hB12L_sup, hB12L_V, hB12L_diff, hRc1, hBc1,
      hPL_len, hPL_nd, hPL_V, hPL_head, hPL_E, hrL_VL, hrL_ne, hrL_ne0, hrL_mem⟩ => ?_)
    have hPL_ne : PL ≠ [] := fun h => by simp [h] at hPL_len
    have hVL5 : s.VL.card = 5 := by rw [hG.VL_card, hl]; rfl
    have hR12_sub : s.R12 ⊆ R12L := fun _ h => hR12L_sup (Finset.mem_union_left _ h)
    have hB2_sub : s.B2 ⊆ B12L := fun _ h => hB12L_sup (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    cases hg1 : s.g1 with
    | none =>
      have hV10 : s.V1 = ∅ := by simp [GoodData.V1, hg1]
      have hV1c : s.V1.card = 0 := by simp [hV10]
      exact stage3_after_F1 hb hn hG hR1 hB1 hR12_sub hB2_sub hR12L_V hB12L_V hR12L_diff
        (fun e he => by rcases hB12L_diff e he with h1 | h2; exact Or.inl h1; exact Or.inr (fun v hv => Finset.mem_union_right _ (h2 v hv)))
        hRc1 (by omega) PL rL hPL_ne hPL_nd
        (by rw [hV10, Finset.empty_union]; exact hPL_V) hPL_E (Finset.mem_union_right _ hrL_VL) hrL_ne hrL_mem
        (fun _ h => by simp [hg1] at h)
        (fun _ => ⟨hPL_head ▸ by simp [GoodData.VL, hl], hPL_V ▸ List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hPL_ne), hrL_VL⟩)
        (fun _ => by omega)
        (fun _ => hPL_head ▸ by simp [GoodData.VL, hl])
        (fun h => by simp [hl] at h) hess
    | some d1 =>
      have hd1 := hG.g1_inv d1 hg1
      let eL := PL.getLast!
      let v1 := d1.verts.head!
      have heL_VL : eL ∈ s.VL := hPL_V ▸ List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hPL_ne)
      have hv1_V1 : v1 ∈ s.V1 := by simp only [GoodData.V1, hg1, Option.elim_some]; exact List.mem_toFinset.mpr (head!_mem_of_ne_nil hd1.1)
      have hv1_U12 : v1 ∈ s.U12 := Finset.mem_union_left _ (Finset.mem_union_left _ hv1_V1)
      have hr1_U12 : d1.r1 ∈ s.U12 := Finset.mem_union_right _ (mem_vertsOf hd1.2.2.2.2.1 (Sym2.mem_mk_right _ _))
      have heL_v1 : eL ≠ v1 := fun h => Finset.disjoint_left.mp hG.disj_12_L hv1_U12 (h ▸ heL_VL)
      have hrL_v1 : rL ≠ v1 := fun h => Finset.disjoint_left.mp hG.disj_12_L hv1_U12 (h ▸ hrL_VL)
      have hr1_eL : d1.r1 ≠ eL := fun h => Finset.disjoint_left.mp hG.disj_12_L hr1_U12 (h ▸ heL_VL)
      have hrL_r1 : rL ≠ d1.r1 := fun h => Finset.disjoint_left.mp hG.disj_12_L hr1_U12 (h ▸ hrL_VL)
      have hdisj_0L := hG.disj_0_L
      have hnotR_ev : s(eL, v1) ∉ R1 := by
        rw [hR1]; intro hm; rcases Finset.mem_union.mp hm with hm0 | hm1
        · exact Finset.disjoint_left.mp hdisj_0L (Finset.mem_union_right _ (mem_vertsOf hm0 (Sym2.mem_mk_left eL v1))) heL_VL
        · rcases hR12L_diff _ hm1 with h12L | hVL
          · rcases Finset.mem_union.mp h12L with h12 | hL
            · exact Finset.disjoint_left.mp hG.disj_12_L (Finset.mem_union_right _ (mem_vertsOf h12 (Sym2.mem_mk_left eL v1))) heL_VL
            · simp only [GoodData.RL, hl, Option.elim_some, Finset.mem_singleton] at hL
              exact Finset.disjoint_left.mp hG.disj_12_L hv1_U12 (by
                rw [GoodData.VL, hl]; simp only [Option.elim_some]
                rcases Sym2.mem_iff.mp (hL ▸ Sym2.mem_mk_right eL v1) with hq | hq <;> rw [hq] <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
          · exact Finset.disjoint_left.mp hG.disj_12_L hv1_U12 (hVL v1 (Sym2.mem_mk_right eL v1))
      have hnotB_ev : s(eL, v1) ∉ B1 := by
        rw [hB1]; intro hm; rcases Finset.mem_union.mp hm with hm0 | hm1
        · exact Finset.disjoint_left.mp hdisj_0L (Finset.mem_union_left _ (List.mem_toFinset.mpr (mem_pathEdges_mem hm0 (Sym2.mem_mk_left eL v1)))) heL_VL
        · rcases hB12L_diff _ hm1 with h12L | hVL
          · rcases Finset.mem_union.mp h12L with h12 | hL
            · rcases Finset.mem_union.mp h12 with h1 | h2
              · simp only [GoodData.B1, hg1, Option.elim_some] at h1
                exact Finset.disjoint_left.mp hG.disj_12_L (Finset.mem_union_left _ (Finset.mem_union_left _
                  (by simp only [GoodData.V1, hg1, Option.elim_some]; exact List.mem_toFinset.mpr (mem_pathEdges_mem h1 (Sym2.mem_mk_left eL v1))))) heL_VL
              · cases hg2 : s.g2 with
                | none => simp [GoodData.B2, hg2] at h2
                | some d2 =>
                  simp only [GoodData.B2, hg2, Option.elim_some] at h2
                  exact Finset.disjoint_left.mp hG.disj_12_L (Finset.mem_union_left _ (Finset.mem_union_right _
                    (by simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (mem_pathEdges_mem h2 (Sym2.mem_mk_left eL v1)))))) heL_VL
            · simp only [GoodData.BL, hl, Option.elim_some, Finset.mem_insert, Finset.mem_singleton] at hL
              exact Finset.disjoint_left.mp hG.disj_12_L hv1_U12 (by
                rw [GoodData.VL, hl]; simp only [Option.elim_some]
                rcases hL with heq | heq | heq <;> rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_right eL v1) with hq | hq <;> rw [hq] <;>
                  exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
          · exact Finset.disjoint_left.mp hG.disj_12_L hv1_U12 (hVL v1 (Sym2.mem_mk_right eL v1))
      have hV1_ge1 : 1 ≤ s.V1.card := by rw [hG.V1_card, hg1]; exact List.length_pos_of_ne_nil hd1.1
      have hB_le_n2 : B1.card ≤ n - 2 := by rw [← hess, GoodData.ess, hVL5] at *; omega
      have hR_le_n : R1.card ≤ ceil25 n := by
        by_cases hg0 : s.g0 = []
        · rw [if_pos hg0] at hRc1; exact hRc1
        · rw [if_neg hg0] at hRc1; omega
      have hlt : R1.card + B1.card < bound := by
        rw [hb]; exact nat_add_lt_of_le_pred (by omega) hR_le_n hB_le_n2
      refine Forces.forceBlue1Ends heL_v1 hnotR_ev hnotB_ev hlt hrL_ne hrL_v1 hr1_eL hd1.2.2.1 hrL_r1
        (by rw [Sym2.eq_swap]; exact hrL_mem)
        (by rw [hR1]; exact Finset.mem_union_right _ (hR12_sub hd1.2.2.2.2.1)) ?_
      let P1 := PL ++ d1.verts
      have hP1_ne : P1 ≠ [] := List.append_ne_nil_of_left_ne_nil hPL_ne d1.verts
      have hP1_nd : P1.Nodup := List.nodup_append.mpr ⟨hPL_nd, hd1.2.1, fun a ha b hb heq => by
        subst heq
        exact Finset.disjoint_left.mp hG.disj_12_L (Finset.mem_union_left _ (Finset.mem_union_left _
          (by simp only [GoodData.V1, hg1, Option.elim_some]; exact List.mem_toFinset.mpr hb))) (hPL_V ▸ List.mem_toFinset.mpr ha)⟩
      have hP1_V : P1.toFinset = s.V1 ∪ s.VL := by
        simp only [P1, List.toFinset_append, hPL_V, GoodData.V1, hg1, Option.elim_some, Finset.union_comm]
      have hP1_E : pathEdges P1 ⊆ insert s(eL, v1) B1 := by
        rw [show P1 = PL ++ d1.verts from rfl, pathEdges_append_bang hPL_ne hd1.1]
        refine Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _, Finset.union_subset
          (hPL_E.trans (Finset.subset_insert _ _)) (fun e he => Finset.mem_insert_of_mem (by
            rw [hB1]; exact Finset.mem_union_right _ (hB12L_sup (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [GoodData.B1, hg1, he]))))))⟩
      have hB12L'_V : vertsOf (insert s(eL, v1) B12L) ⊆ s.U12 ∪ s.VL := by
        intro w hw; rcases Finset.mem_biUnion.mp hw with ⟨e, he, hwe⟩
        rcases Finset.mem_insert.mp he with rfl | heB
        · rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hwe) with rfl | rfl
          · exact Finset.mem_union_right _ heL_VL
          · exact Finset.mem_union_left _ hv1_U12
        · exact hB12L_V (mem_vertsOf heB (Sym2.mem_toFinset.mp hwe))
      have hB12L'_diff : ∀ e ∈ insert s(eL, v1) B12L, e ∈ (s.B1 ∪ s.B2 ∪ s.BL) ∨ (∀ v ∈ e, v ∈ s.V1 ∪ s.VL) := by
        intro e he; rcases Finset.mem_insert.mp he with rfl | heB
        · right; intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact Finset.mem_union_right _ heL_VL
          · exact Finset.mem_union_left _ hv1_V1
        · rcases hB12L_diff e heB with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (fun v hv => Finset.mem_union_right _ (h2 v hv))
      exact stage3_after_F1 hb hn hG hR1 (by rw [hB1, ← Finset.union_insert]) hR12_sub
        (hB2_sub.trans (Finset.subset_insert _ _)) hR12L_V hB12L'_V hR12L_diff hB12L'_diff hRc1
        (by rw [Finset.card_insert_of_notMem hnotB_ev]; rw [hVL5]; omega)
        P1 d1.r2 hP1_ne hP1_nd hP1_V hP1_E
        (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_vertsOf hd1.2.2.2.2.2 (Sym2.mem_mk_right _ _))))
        (by rw [append_getLast! hd1.1]; exact hd1.2.2.2.1)
        (by rw [append_getLast! hd1.1, hR1]; exact Finset.mem_union_right _ (hR12_sub hd1.2.2.2.2.2))
        (fun d1' hg1' => by rw [hg1] at hg1'; cases hg1'; exact ⟨append_getLast! hd1.1, rfl⟩)
        (fun h => by simp [hg1] at h)
        (fun _ => by simp only [P1, List.length_append]; omega)
        (fun _ => by rw [append_head! hPL_ne, hPL_head, GoodData.VL, hl]; simp only [Option.elim_some]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
        (fun h => by simp [hl] at h) hess
  | none =>
    cases hg1 : s.g1 with
    | some d1 =>
      have hd1 := hG.g1_inv d1 hg1
      have hRc := stage3_R_card_limb_none hG hl
      have hBc : B.card ≤ (s.V0.card - 1) + ((s.V1.card + s.VL.card) - 1) + (s.V2.card - 2) := by
        have hB := hG.B_card_le
        have hVL0 : s.VL.card = 0 := by rw [hG.VL_card, hl]; rfl
        simp only [hl, Option.elim_none, hVL0] at hB ⊢; omega
      have hRL0 : s.RL = ∅ := by simp [GoodData.RL, hl]
      have hBL0 : s.BL = ∅ := by simp [GoodData.BL, hl]
      have hVL0 : s.VL = ∅ := by simp [GoodData.VL, hl]
      have hR_eq : R = s.R0 ∪ s.R12 := by rw [hG.R_eq, hRL0, Finset.union_empty]
      have hB_eq : B = s.B0 ∪ (s.B1 ∪ s.B2) := by
        rw [hG.B_eq, hBL0, Finset.union_empty, Finset.union_assoc]
      exact stage3_after_F1 hb hn hG hR_eq hB_eq le_rfl Finset.subset_union_right
        (fun _ hv => (stage3_vertsOf_R12_RL hG) (Finset.mem_biUnion.mpr (by
          rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩; exact ⟨e, Finset.mem_union_left _ he, hve⟩)))
        (fun _ hv => (stage3_vertsOf_B1_B2_BL hG) (Finset.mem_biUnion.mpr (by
          rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩; exact ⟨e, Finset.mem_union_left _ he, hve⟩)))
        (fun e he => Or.inl (Finset.mem_union_left _ he))
        (fun e he => Or.inl (Finset.mem_union_left _ he))
        (hess ▸ hRc) hBc d1.verts d1.r2 hd1.1 hd1.2.1
        (by simp [GoodData.V1, hg1, hVL0])
        (by rw [hB_eq]; intro e he; exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [GoodData.B1, hg1, he])))
        (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_vertsOf hd1.2.2.2.2.2 (Sym2.mem_mk_right _ _))))
        hd1.2.2.2.1
        (by rw [hR_eq]; exact Finset.mem_union_right _ hd1.2.2.2.2.2)
        (fun d1' hg1' => by rw [hg1] at hg1'; cases hg1'; exact ⟨rfl, rfl⟩)
        (fun h => by simp [hg1] at h)
        (fun hg2 => hG.no_singleton_g1 hg2 d1 hg1)
        (fun h => by simp [hl] at h)
        (fun _ d1' hg1' => by rw [hg1] at hg1'; cases hg1'; rfl)
        hess
    | none =>
      cases hg2 : s.g2 with
      | some d2 => exact stage3_g2_only hb hn hG hg1 hl hg2 hess hready
      | none =>
        have hV10 : s.V1.card = 0 := by simp [GoodData.V1, hg1]
        have hV20 : s.V2.card = 0 := by simp [GoodData.V2, hg2]
        have hVL0 : s.VL.card = 0 := by simp [GoodData.VL, hl]
        have hg0_len : s.g0.length = n := by
          rw [← hG.V0_card, ← hess, GoodData.ess, hV10, hV20, hVL0]; omega
        refine Forces.winB (hasPath_of_list s.g0 hG.g0_nodup (by omega) ?_)
        intro e he; rw [hG.B_eq]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ he))

/-! ### Small base case n = 7 -/

private lemma card_insert_le_of_le {α : Type*} [DecidableEq α] (a : α) {s : Finset α} {k : ℕ}
    (h : s.card ≤ k) : (insert a s).card ≤ k + 1 :=
  (Finset.card_insert_le a s).trans (Nat.succ_le_succ h)

private lemma c0 : (∅ : Finset (Sym2 ℕ)).card ≤ 0 := Finset.card_empty.le
private lemma ci {a : Sym2 ℕ} {s : Finset (Sym2 ℕ)} {k : ℕ} (h : s.card ≤ k) :
    (insert a s).card ≤ k + 1 := card_insert_le_of_le a h
private lemma clt {R B : Finset (Sym2 ℕ)} {k1 k2 : ℕ} (h1 : R.card ≤ k1)
    (h2 : B.card ≤ k2) (hlt : k1 + k2 < 9) : R.card + B.card < 9 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add h1 h2) hlt

lemma win_n7 : BuilderWinsIn 4 7 ∅ ∅ 9 := by
  have hf : Forces 7 9 (fun _ B => HasPath (edgeFinsetToGraph B) 7) ∅ ∅ := by
    refine Forces.step (e := s(0, 1)) (by decide) (by decide) (by decide) (clt c0 c0 (by decide)) ?_ ?_
    · refine Forces.step (e := s(0, 2)) (by decide) (by decide) (by decide) (clt (ci c0) c0 (by decide)) ?_ ?_
      · refine Forces.forceBlue2End (u := 1) (v := 3) (a := 0) (b := 2) (by decide) (by decide) (by decide) (clt (ci (ci c0)) c0 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
        refine Forces.forceBlue2End (u := 1) (v := 4) (a := 0) (b := 2) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci c0) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
        refine Forces.forceBlue2End (u := 2) (v := 3) (a := 0) (b := 1) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci c0)) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
        refine Forces.forceBlue2End (u := 2) (v := 5) (a := 0) (b := 1) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci c0))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
        refine Forces.step (e := s(0, 6)) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci c0)))) (by decide)) ?_ ?_
        · refine Forces.forceBlue2End (u := 6) (v := 4) (a := 0) (b := 1) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci c0)))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
          refine Forces.forceBlue2End (u := 6) (v := 7) (a := 0) (b := 1) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
          exact Forces.winB (hasPath_of_list [5, 2, 3, 1, 4, 6, 7] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
        · refine Forces.step (e := s(0, 4)) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci c0))))) (by decide)) ?_ ?_
          · refine Forces.forceBlue2End (u := 4) (v := 6) (a := 0) (b := 1) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
            exact Forces.winB (hasPath_of_list [0, 6, 4, 1, 3, 2, 5] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
          · exact Forces.winB (hasPath_of_list [5, 2, 3, 1, 4, 0, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
      · refine Forces.step (e := s(0, 3)) (by decide) (by decide) (by decide) (clt (ci c0) (ci c0) (by decide)) ?_ ?_
        · refine Forces.forceBlue2End (u := 1) (v := 2) (a := 0) (b := 3) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci c0) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
          refine Forces.forceBlue2End (u := 1) (v := 4) (a := 0) (b := 3) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci c0)) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
          refine Forces.forceBlue2End (u := 3) (v := 4) (a := 0) (b := 1) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci c0))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
          refine Forces.forceBlue2End (u := 3) (v := 5) (a := 0) (b := 1) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci c0)))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
          refine Forces.step (e := s(0, 5)) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci c0))))) (by decide)) ?_ ?_
          · refine Forces.forceBlue2End (u := 5) (v := 6) (a := 0) (b := 1) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
            exact Forces.winB (hasPath_of_list [0, 2, 1, 4, 3, 5, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
          · refine Forces.forceBlue2End (u := 1) (v := 6) (a := 0) (b := 3) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
            exact Forces.winB (hasPath_of_list [2, 0, 5, 3, 4, 1, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
        · refine Forces.step (e := s(1, 4)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci c0)) (by decide)) ?_ ?_
          · refine Forces.forceBlue2End (u := 4) (v := 2) (a := 1) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci c0)) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
            refine Forces.forceBlue2End (u := 4) (v := 5) (a := 1) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci c0))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
            refine Forces.step (e := s(1, 6)) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci c0)))) (by decide)) ?_ ?_
            · refine Forces.forceBlue2End (u := 6) (v := 3) (a := 1) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci c0)))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
              refine Forces.forceBlue2End (u := 6) (v := 7) (a := 1) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
              exact Forces.winB (hasPath_of_list [5, 4, 2, 0, 3, 6, 7] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
            · refine Forces.step (e := s(1, 3)) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci c0))))) (by decide)) ?_ ?_
              · refine Forces.forceBlue2End (u := 3) (v := 6) (a := 1) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                exact Forces.winB (hasPath_of_list [1, 6, 3, 0, 2, 4, 5] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
              · exact Forces.winB (hasPath_of_list [5, 4, 2, 0, 3, 1, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
          · refine Forces.step (e := s(1, 2)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci (ci c0))) (by decide)) ?_ ?_
            · refine Forces.forceBlue2End (u := 2) (v := 4) (a := 1) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci c0))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
              refine Forces.step (e := s(1, 5)) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci c0)))) (by decide)) ?_ ?_
              · refine Forces.forceBlue2End (u := 5) (v := 3) (a := 1) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci c0)))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                refine Forces.forceBlue2End (u := 5) (v := 6) (a := 1) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                exact Forces.winB (hasPath_of_list [1, 4, 2, 0, 3, 5, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
              · refine Forces.forceBlue2End (u := 0) (v := 5) (a := 1) (b := 2) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                refine Forces.forceBlue2End (u := 2) (v := 6) (a := 1) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                exact Forces.winB (hasPath_of_list [3, 0, 5, 1, 4, 2, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
            · refine Forces.step (e := s(3, 5)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci (ci (ci c0)))) (by decide)) ?_ ?_
              · refine Forces.step (e := s(3, 6)) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci c0)))) (by decide)) ?_ ?_
                · refine Forces.forceBlue2End (u := 5) (v := 4) (a := 3) (b := 6) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci c0)))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                  refine Forces.forceBlue2End (u := 5) (v := 7) (a := 3) (b := 6) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                  exact Forces.winB (hasPath_of_list [3, 0, 2, 1, 4, 5, 7] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                · refine Forces.step (e := s(2, 4)) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci c0))))) (by decide)) ?_ ?_
                  · refine Forces.forceBlue1Ends (u := 4) (v := 5) (a := 2) (b := 3) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                    exact Forces.winB (hasPath_of_list [5, 4, 1, 2, 0, 3, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                  · refine Forces.forceBlue1Ends (u := 1) (v := 5) (a := 0) (b := 3) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                    exact Forces.winB (hasPath_of_list [5, 1, 4, 2, 0, 3, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
              · refine Forces.step (e := s(2, 4)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci (ci (ci (ci c0))))) (by decide)) ?_ ?_
                · refine Forces.step (e := s(2, 6)) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci c0))))) (by decide)) ?_ ?_
                  · refine Forces.forceBlue2End (u := 4) (v := 7) (a := 2) (b := 6) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                    exact Forces.winB (hasPath_of_list [5, 3, 0, 2, 1, 4, 7] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                  · refine Forces.forceBlue1Ends (u := 0) (v := 4) (a := 1) (b := 2) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                    exact Forces.winB (hasPath_of_list [5, 3, 0, 4, 1, 2, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                · refine Forces.step (e := s(1, 6)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) ?_ ?_
                  · refine Forces.forceBlue2End (u := 6) (v := 4) (a := 1) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                    exact Forces.winB (hasPath_of_list [5, 3, 0, 2, 1, 4, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                  · exact Forces.winB (hasPath_of_list [5, 3, 0, 2, 4, 1, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
    · refine Forces.step (e := s(0, 2)) (by decide) (by decide) (by decide) (clt c0 (ci c0) (by decide)) ?_ ?_
      · refine Forces.step (e := s(0, 3)) (by decide) (by decide) (by decide) (clt (ci c0) (ci c0) (by decide)) ?_ ?_
        · refine Forces.forceBlue2End (u := 2) (v := 1) (a := 0) (b := 3) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci c0) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
          refine Forces.forceBlue2End (u := 2) (v := 4) (a := 0) (b := 3) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci c0)) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
          refine Forces.forceBlue2End (u := 3) (v := 4) (a := 0) (b := 2) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci c0))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
          refine Forces.forceBlue2End (u := 3) (v := 5) (a := 0) (b := 2) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci c0)))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
          refine Forces.step (e := s(0, 5)) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci c0))))) (by decide)) ?_ ?_
          · refine Forces.forceBlue2End (u := 5) (v := 6) (a := 0) (b := 2) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
            exact Forces.winB (hasPath_of_list [0, 1, 2, 4, 3, 5, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
          · refine Forces.forceBlue2End (u := 2) (v := 6) (a := 0) (b := 3) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
            exact Forces.winB (hasPath_of_list [1, 0, 5, 3, 4, 2, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
        · refine Forces.step (e := s(1, 4)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci c0)) (by decide)) ?_ ?_
          · refine Forces.forceBlue1Ends (u := 2) (v := 1) (a := 0) (b := 4) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci c0)) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
            refine Forces.step (e := s(2, 5)) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci c0))) (by decide)) ?_ ?_
            · refine Forces.forceBlue1Ends (u := 2) (v := 4) (a := 0) (b := 1) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci c0))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
              refine Forces.forceBlue2End (u := 5) (v := 3) (a := 2) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci c0)))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
              refine Forces.forceBlue2End (u := 5) (v := 6) (a := 2) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
              exact Forces.winB (hasPath_of_list [4, 2, 1, 0, 3, 5, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
            · refine Forces.step (e := s(3, 6)) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci c0)))) (by decide)) ?_ ?_
              · refine Forces.forceBlue1Ends (u := 4) (v := 3) (a := 1) (b := 6) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci c0)))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                refine Forces.forceBlue1Ends (u := 4) (v := 6) (a := 1) (b := 3) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                exact Forces.winB (hasPath_of_list [5, 2, 1, 0, 3, 4, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
              · refine Forces.step (e := s(1, 5)) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci c0))))) (by decide)) ?_ ?_
                · refine Forces.forceBlue2End (u := 4) (v := 6) (a := 1) (b := 5) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                  exact Forces.winB (hasPath_of_list [4, 6, 3, 0, 1, 2, 5] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                · refine Forces.forceBlue1Ends (u := 2) (v := 4) (a := 0) (b := 1) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                  exact Forces.winB (hasPath_of_list [4, 2, 5, 1, 0, 3, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
          · refine Forces.step (e := s(1, 3)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci (ci c0))) (by decide)) ?_ ?_
            · refine Forces.step (e := s(2, 5)) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci c0))) (by decide)) ?_ ?_
              · refine Forces.forceBlue1Ends (u := 2) (v := 3) (a := 0) (b := 1) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci c0))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                refine Forces.forceBlue2End (u := 5) (v := 4) (a := 2) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci c0)))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                refine Forces.forceBlue2End (u := 5) (v := 6) (a := 2) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                exact Forces.winB (hasPath_of_list [2, 3, 0, 1, 4, 5, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
              · refine Forces.step (e := s(2, 4)) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci c0)))) (by decide)) ?_ ?_
                · refine Forces.forceBlue1Ends (u := 2) (v := 3) (a := 0) (b := 1) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci c0)))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                  refine Forces.forceBlue2End (u := 4) (v := 6) (a := 2) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                  exact Forces.winB (hasPath_of_list [5, 2, 3, 0, 1, 4, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                · refine Forces.step (e := s(3, 6)) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci c0))))) (by decide)) ?_ ?_
                  · refine Forces.forceBlue2End (u := 6) (v := 5) (a := 3) (b := 1) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                    exact Forces.winB (hasPath_of_list [3, 0, 1, 4, 2, 5, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                  · exact Forces.winB (hasPath_of_list [5, 2, 4, 1, 0, 3, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
            · refine Forces.step (e := s(0, 5)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci (ci (ci c0)))) (by decide)) ?_ ?_
              · refine Forces.forceBlue2End (u := 2) (v := 3) (a := 0) (b := 5) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci c0)))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                refine Forces.forceBlue2End (u := 2) (v := 6) (a := 0) (b := 5) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                refine Forces.forceBlue2End (u := 5) (v := 4) (a := 0) (b := 2) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                exact Forces.winB (hasPath_of_list [5, 4, 1, 0, 3, 2, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
              · refine Forces.step (e := s(2, 6)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci (ci (ci (ci c0))))) (by decide)) ?_ ?_
                · refine Forces.forceBlue2End (u := 6) (v := 4) (a := 2) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                  refine Forces.forceBlue2End (u := 6) (v := 7) (a := 2) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                  exact Forces.winB (hasPath_of_list [5, 0, 3, 1, 4, 6, 7] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                · refine Forces.step (e := s(2, 4)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) ?_ ?_
                  · refine Forces.forceBlue2End (u := 4) (v := 6) (a := 2) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                    exact Forces.winB (hasPath_of_list [2, 6, 4, 1, 3, 0, 5] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                  · exact Forces.winB (hasPath_of_list [5, 0, 3, 1, 4, 2, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
      · refine Forces.step (e := s(0, 3)) (by decide) (by decide) (by decide) (clt c0 (ci (ci c0)) (by decide)) ?_ ?_
        · refine Forces.step (e := s(1, 4)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci c0)) (by decide)) ?_ ?_
          · refine Forces.forceBlue1Ends (u := 3) (v := 1) (a := 0) (b := 4) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci c0)) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
            refine Forces.step (e := s(3, 5)) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci c0))) (by decide)) ?_ ?_
            · refine Forces.forceBlue2End (u := 5) (v := 2) (a := 3) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci c0))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
              refine Forces.forceBlue1Ends (u := 3) (v := 4) (a := 0) (b := 1) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci c0)))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
              refine Forces.forceBlue2End (u := 5) (v := 6) (a := 3) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
              exact Forces.winB (hasPath_of_list [4, 3, 1, 0, 2, 5, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
            · refine Forces.step (e := s(2, 6)) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci c0)))) (by decide)) ?_ ?_
              · refine Forces.forceBlue1Ends (u := 4) (v := 2) (a := 1) (b := 6) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci c0)))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                refine Forces.forceBlue1Ends (u := 4) (v := 6) (a := 1) (b := 2) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                exact Forces.winB (hasPath_of_list [5, 3, 1, 0, 2, 4, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
              · refine Forces.step (e := s(1, 5)) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci c0))))) (by decide)) ?_ ?_
                · refine Forces.forceBlue2End (u := 4) (v := 6) (a := 1) (b := 5) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                  exact Forces.winB (hasPath_of_list [4, 6, 2, 0, 1, 3, 5] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                · refine Forces.forceBlue1Ends (u := 3) (v := 4) (a := 0) (b := 1) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                  exact Forces.winB (hasPath_of_list [4, 3, 5, 1, 0, 2, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
          · refine Forces.step (e := s(1, 2)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci (ci c0))) (by decide)) ?_ ?_
            · refine Forces.step (e := s(2, 5)) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci c0))) (by decide)) ?_ ?_
              · refine Forces.forceBlue1Ends (u := 3) (v := 2) (a := 0) (b := 1) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci c0))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                refine Forces.forceBlue1Ends (u := 3) (v := 5) (a := 0) (b := 2) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci c0)))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                refine Forces.forceBlue2End (u := 5) (v := 6) (a := 2) (b := 1) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                exact Forces.winB (hasPath_of_list [4, 1, 0, 2, 3, 5, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
              · refine Forces.step (e := s(3, 6)) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci c0)))) (by decide)) ?_ ?_
                · refine Forces.forceBlue2End (u := 6) (v := 4) (a := 3) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci c0)))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                  refine Forces.forceBlue2End (u := 6) (v := 7) (a := 3) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                  exact Forces.winB (hasPath_of_list [5, 2, 0, 1, 4, 6, 7] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                · refine Forces.step (e := s(0, 4)) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci c0))))) (by decide)) ?_ ?_
                  · refine Forces.forceBlue2End (u := 3) (v := 5) (a := 0) (b := 4) (by decide) (by decide) (by decide) (clt (ci (ci (ci c0))) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                    exact Forces.winB (hasPath_of_list [4, 1, 0, 2, 5, 3, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                  · refine Forces.forceBlue1Ends (u := 3) (v := 1) (a := 0) (b := 2) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                    exact Forces.winB (hasPath_of_list [5, 2, 0, 4, 1, 3, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
            · refine Forces.step (e := s(0, 5)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci (ci (ci c0)))) (by decide)) ?_ ?_
              · refine Forces.forceBlue2End (u := 3) (v := 2) (a := 0) (b := 5) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci c0)))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                refine Forces.forceBlue2End (u := 3) (v := 6) (a := 0) (b := 5) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                refine Forces.forceBlue2End (u := 5) (v := 4) (a := 0) (b := 3) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                exact Forces.winB (hasPath_of_list [5, 4, 1, 0, 2, 3, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
              · refine Forces.step (e := s(3, 6)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci (ci (ci (ci c0))))) (by decide)) ?_ ?_
                · refine Forces.forceBlue2End (u := 6) (v := 4) (a := 3) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                  refine Forces.forceBlue2End (u := 6) (v := 7) (a := 3) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                  exact Forces.winB (hasPath_of_list [5, 0, 2, 1, 4, 6, 7] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                · refine Forces.step (e := s(3, 4)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) ?_ ?_
                  · refine Forces.forceBlue2End (u := 4) (v := 6) (a := 3) (b := 0) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                    exact Forces.winB (hasPath_of_list [3, 6, 4, 1, 2, 0, 5] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                  · exact Forces.winB (hasPath_of_list [5, 0, 2, 1, 4, 3, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
        · refine Forces.step (e := s(1, 4)) (by decide) (by decide) (by decide) (clt c0 (ci (ci (ci c0))) (by decide)) ?_ ?_
          · refine Forces.step (e := s(1, 2)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci (ci c0))) (by decide)) ?_ ?_
            · refine Forces.forceBlue2End (u := 2) (v := 3) (a := 1) (b := 4) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci c0))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
              refine Forces.forceBlue2End (u := 2) (v := 5) (a := 1) (b := 4) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci c0)))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
              refine Forces.forceBlue2End (u := 4) (v := 5) (a := 1) (b := 2) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
              refine Forces.forceBlue2End (u := 4) (v := 6) (a := 1) (b := 2) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
              exact Forces.winB (hasPath_of_list [1, 0, 3, 2, 5, 4, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
            · refine Forces.step (e := s(1, 5)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci (ci (ci c0)))) (by decide)) ?_ ?_
              · refine Forces.forceBlue2End (u := 4) (v := 2) (a := 1) (b := 5) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci c0)))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                refine Forces.forceBlue2End (u := 5) (v := 3) (a := 1) (b := 4) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                refine Forces.forceBlue2End (u := 4) (v := 6) (a := 1) (b := 5) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                exact Forces.winB (hasPath_of_list [5, 3, 0, 1, 2, 4, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
              · refine Forces.step (e := s(3, 6)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci (ci (ci (ci c0))))) (by decide)) ?_ ?_
                · refine Forces.forceBlue1Ends (u := 4) (v := 3) (a := 1) (b := 6) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                  refine Forces.forceBlue1Ends (u := 4) (v := 6) (a := 1) (b := 3) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                  exact Forces.winB (hasPath_of_list [5, 1, 2, 0, 3, 4, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                · refine Forces.step (e := s(4, 5)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) ?_ ?_
                  · refine Forces.forceBlue2End (u := 5) (v := 7) (a := 4) (b := 1) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                    exact Forces.winB (hasPath_of_list [6, 3, 0, 2, 1, 5, 7] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                  · exact Forces.winB (hasPath_of_list [4, 5, 1, 2, 0, 3, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
          · refine Forces.step (e := s(1, 5)) (by decide) (by decide) (by decide) (clt c0 (ci (ci (ci (ci c0)))) (by decide)) ?_ ?_
            · refine Forces.step (e := s(1, 2)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci (ci (ci c0)))) (by decide)) ?_ ?_
              · refine Forces.forceBlue2End (u := 2) (v := 3) (a := 1) (b := 5) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci c0)))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                refine Forces.forceBlue2End (u := 2) (v := 6) (a := 1) (b := 5) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                refine Forces.forceBlue2End (u := 5) (v := 4) (a := 1) (b := 2) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                exact Forces.winB (hasPath_of_list [5, 4, 1, 0, 3, 2, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
              · refine Forces.step (e := s(3, 6)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci (ci (ci (ci c0))))) (by decide)) ?_ ?_
                · refine Forces.forceBlue1Ends (u := 5) (v := 3) (a := 1) (b := 6) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                  refine Forces.forceBlue1Ends (u := 5) (v := 6) (a := 1) (b := 3) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                  exact Forces.winB (hasPath_of_list [4, 1, 2, 0, 3, 5, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                · refine Forces.step (e := s(4, 5)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) ?_ ?_
                  · refine Forces.forceBlue2End (u := 4) (v := 7) (a := 5) (b := 1) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                    exact Forces.winB (hasPath_of_list [6, 3, 0, 2, 1, 4, 7] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                  · exact Forces.winB (hasPath_of_list [5, 4, 1, 2, 0, 3, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
            · refine Forces.step (e := s(2, 4)) (by decide) (by decide) (by decide) (clt c0 (ci (ci (ci (ci (ci c0))))) (by decide)) ?_ ?_
              · refine Forces.step (e := s(2, 5)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci (ci (ci (ci c0))))) (by decide)) ?_ ?_
                · refine Forces.forceBlue2End (u := 4) (v := 3) (a := 2) (b := 5) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci c0))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                  refine Forces.forceBlue2End (u := 5) (v := 6) (a := 2) (b := 4) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                  exact Forces.winB (hasPath_of_list [2, 0, 3, 4, 1, 5, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                · refine Forces.step (e := s(3, 6)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) ?_ ?_
                  · refine Forces.forceBlue1Ends (u := 4) (v := 6) (a := 2) (b := 3) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                    exact Forces.winB (hasPath_of_list [3, 0, 2, 5, 1, 4, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                  · exact Forces.winB (hasPath_of_list [4, 1, 5, 2, 0, 3, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
              · refine Forces.step (e := s(3, 6)) (by decide) (by decide) (by decide) (clt c0 (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) ?_ ?_
                · refine Forces.step (e := s(3, 7)) (by decide) (by decide) (by decide) (clt (ci c0) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) ?_ ?_
                  · refine Forces.forceBlue2End (u := 6) (v := 5) (a := 3) (b := 7) (by decide) (by decide) (by decide) (clt (ci (ci c0)) (ci (ci (ci (ci (ci (ci c0)))))) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
                    exact Forces.winB (hasPath_of_list [3, 0, 2, 4, 1, 5, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                  · exact Forces.winB (hasPath_of_list [5, 1, 4, 2, 0, 3, 7] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                · exact Forces.winB (hasPath_of_list [5, 1, 4, 2, 0, 3, 6] (by decide) (by decide) (by intro e he; simp only [pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  exact hf fun _ _ hb => win_of_blueN hb

/-! ### Stage 2: Gluing remainder r ∈ {0, 1, 2, 3, 4} onto a very good graph -/

private lemma stage2_r0 {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) (hn : 5 ≤ n)
    {R_H B_H : Finset (Sym2 ℕ)} {s : GoodData}
    (hReady : IsVeryGoodAndReady R_H B_H s) (hess : s.ess = n) :
    Forces n bound (fun _ B' => HasPath (edgeFinsetToGraph B') n) R_H B_H := by
  have hs3 : Stage3Ready s := by
    by_cases h5 : s.ess = 5
    · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
    · have h5e : 5 ∣ s.ess := by
        have hVL : 5 ∣ s.VL.card := by rw [hReady.1.1.VL_card]; cases s.limb <;> simp
        rw [GoodData.ess]
        have := hReady.1.2.1; have := hReady.1.2.2
        omega
      have h10 : 10 ≤ s.ess := by
        rcases h5e with ⟨k, hk⟩
        have : k ≠ 0 := fun h => by subst h; simp at hk; omega
        have : k ≠ 1 := fun h => by subst h; simp at hk; exact h5 hk
        omega
      rcases hReady.2 h10 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
  exact stage3_of_good hb hn R_H B_H s hReady.1.1 hess hs3

private lemma stage2_r1 {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) (hn : 5 ≤ n)
    {R_H B_H : Finset (Sym2 ℕ)} {s : GoodData}
    (hReady : IsVeryGoodAndReady R_H B_H s) (hess : s.ess + 1 = n) :
    Forces n bound (fun _ B' => HasPath (edgeFinsetToGraph B') n) R_H B_H := by
  let a := freshS s
  have ha : a ∉ s.vertsAll := freshS_add_notMem_vertsAll s 0
  have hdisj : Disjoint s.vertsAll (([a] : List ℕ).toFinset ∪ vertsOf (∅ : Finset (Sym2 ℕ))) := by
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, vertsOf, Finset.biUnion_empty,
      Finset.union_empty, Finset.disjoint_singleton_right]
    exact ha
  have hgl := glue_simple0 hb R_H B_H R_H B_H s [a] ∅ hReady.1 (by simp) (by simp)
    (fun _ h => by simp at h) (by simp [ceil25]) hdisj (by simp) (by simp [pathEdges]) (by simp; omega)
  refine hgl.bind (fun R' B' ⟨s', hs', hess', _, hs3⟩ => ?_)
  have hs3' : Stage3Ready s' := by
    rcases hs3 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  exact stage3_of_good hb hn R' B' s' hs' (by simp at hess'; omega) hs3'

private lemma notMem_of_four_fresh {s : GoodData} {v1 v2 v3 v4 : ℕ}
    (hv1 : v1 ∉ s.vertsAll) (hv2 : v2 ∉ s.vertsAll)
    (hv3 : v3 ∉ s.vertsAll) (hv4 : v4 ∉ s.vertsAll)
    {S : Finset ℕ} (hS : S ⊆ ({v1, v2, v3, v4} : Finset ℕ)) :
    Disjoint s.vertsAll S := by
  rw [Finset.disjoint_left]
  intro w hw hmem
  have hm := hS hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact hv1 hw
  · exact hv2 hw
  · exact hv3 hw
  · exact hv4 hw

private lemma sym2_notMem_singleton {p q r t : ℕ}
    (h1 : p ≠ r ∨ q ≠ t) (h2 : p ≠ t ∨ q ≠ r) :
    s(p, q) ∉ ({s(r, t)} : Finset (Sym2 ℕ)) := by
  simp only [Finset.mem_singleton, Sym2.eq_iff]
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · rcases h1 with h | h <;> exact h rfl
  · rcases h2 with h | h <;> exact h rfl

private lemma sym2_notMem_pair {p q r1 t1 r2 t2 : ℕ}
    (h1 : p ≠ r1 ∨ q ≠ t1) (h2 : p ≠ t1 ∨ q ≠ r1)
    (h3 : p ≠ r2 ∨ q ≠ t2) (h4 : p ≠ t2 ∨ q ≠ r2) :
    s(p, q) ∉ ({s(r1, t1), s(r2, t2)} : Finset (Sym2 ℕ)) := by
  intro hm
  rcases Finset.mem_insert.mp hm with heq | hmem
  · exact sym2_notMem_singleton h1 h2 (Finset.mem_singleton.mpr heq)
  · exact sym2_notMem_singleton h3 h4 hmem

private lemma stage2_r3 {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) (hn : 5 ≤ n)
    {R_H B_H : Finset (Sym2 ℕ)} {s : GoodData}
    (hReady : IsVeryGoodAndReady R_H B_H s) (h5_m : 5 ∣ s.ess) (hm5 : 5 ≤ s.ess) (hess : s.ess + 3 = n) :
    Forces n bound (fun _ B' => HasPath (edgeFinsetToGraph B') n) R_H B_H := by
  have hG := hReady.1.1
  let a := freshS s; let b := freshS s + 1; let c := freshS s + 2; let x := freshS s + 3
  have ha := freshS_add_notMem_vertsAll s 0
  have hb_v := freshS_add_notMem_vertsAll s 1
  have hc := freshS_add_notMem_vertsAll s 2
  have hx := freshS_add_notMem_vertsAll s 3
  have hab : a ≠ b := by simp only [a, b]; omega
  have hac : a ≠ c := by simp only [a, c]; omega
  have hax : a ≠ x := by simp only [a, x]; omega
  have hbc : b ≠ c := by simp only [b, c]; omega
  have hbx : b ≠ x := by simp only [b, x]; omega
  have hcx : c ≠ x := by simp only [c, x]; omega
  have ha4 : a ∈ ({a, b, c, x} : Finset ℕ) := Finset.mem_insert_self _ _
  have hb4 : b ∈ ({a, b, c, x} : Finset ℕ) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hc4 : c ∈ ({a, b, c, x} : Finset ℕ) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hx4 : x ∈ ({a, b, c, x} : Finset ℕ) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have fin4_R2 : ∀ {p q r t : ℕ}, p ∈ ({a, b, c, x} : Finset ℕ) → q ∈ ({a, b, c, x} : Finset ℕ) →
      r ∈ ({a, b, c, x} : Finset ℕ) → t ∈ ({a, b, c, x} : Finset ℕ) →
      vertsOf ({s(p, q), s(r, t)} : Finset (Sym2 ℕ)) ⊆ {a, b, c, x} :=
    fun hp hq hr ht => vertsOf_pair_subset hp hq hr ht
  have fin4_R1 : ∀ {p q : ℕ}, p ∈ ({a, b, c, x} : Finset ℕ) → q ∈ ({a, b, c, x} : Finset ℕ) →
      vertsOf ({s(p, q)} : Finset (Sym2 ℕ)) ⊆ {a, b, c, x} :=
    fun hp hq w hw => by
      rw [vertsOf, Finset.mem_biUnion] at hw
      rcases hw with ⟨e, he, hwe⟩
      rw [Finset.mem_singleton] at he; subst he
      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hwe) with rfl | rfl <;> assumption
  have hhead : R_H.card + B_H.card + 4 < bound := by
    have hcard := hG.card_le.2.1 (by omega)
    rcases h5_m with ⟨k, hk⟩
    have hce1 : ceil25 s.ess = 2 * k := by rw [hk]; simp only [ceil25]; omega
    have hce2 : ceil25 n = 2 * k + 2 := by rw [← hess, hk]; simp only [ceil25]; omega
    rw [hb]; omega
  have hnotR_ab : s(a, b) ∉ R_H := fresh_edge_notMem_R hG (Finset.union_empty R_H).symm ha (by simp)
  have hnotB_ab : s(a, b) ∉ B_H := fresh_edge_notMem_B hG (Finset.union_empty B_H).symm ha (by simp)
  refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hab) hnotR_ab hnotB_ab (by omega) ?_ ?_
  · have hR1 : insert s(a, b) R_H = R_H ∪ {s(a, b)} := by rw [← Finset.union_singleton, Finset.union_comm]
    have hB0 : B_H = B_H ∪ ∅ := (Finset.union_empty B_H).symm
    have hnotR_bc : s(b, c) ∉ insert s(a, b) R_H :=
      fresh_edge_notMem_R hG hR1 hb_v (sym2_notMem_singleton (Or.inr hbc.symm) (Or.inr hac.symm))
    have hnotB_bc : s(b, c) ∉ B_H := fresh_edge_notMem_B hG hB0 hb_v (by simp)
    refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hbc) hnotR_bc hnotB_bc (by rw [Finset.card_insert_of_notMem hnotR_ab]; omega) ?_ ?_
    · have hR2 : insert s(b, c) (insert s(a, b) R_H) = R_H ∪ {s(b, c), s(a, b)} := by rw [hR1, ← Finset.union_insert]
      have hnotR_ax : s(a, x) ∉ insert s(b, c) (insert s(a, b) R_H) :=
        fresh_edge_notMem_R hG hR2 ha (sym2_notMem_pair (Or.inl hab) (Or.inl hac) (Or.inr hbx.symm) (Or.inr hax.symm))
      have hnotB_ax : s(a, x) ∉ B_H := fresh_edge_notMem_B hG hB0 ha (by simp)
      refine Forces.forceBlue2End hax hnotR_ax hnotB_ax (by rw [Finset.card_insert_of_notMem hnotR_bc, Finset.card_insert_of_notMem hnotR_ab]; omega)
        hab.symm hbx hac.symm hcx hbc
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (Finset.mem_insert_self _ _) ?_
      have hB1 : insert s(a, x) B_H = B_H ∪ {s(a, x)} := by rw [← Finset.union_singleton, Finset.union_comm]
      have hnotR_cx : s(c, x) ∉ insert s(b, c) (insert s(a, b) R_H) :=
        fresh_edge_notMem_R hG hR2 hc (sym2_notMem_pair (Or.inl hbc.symm) (Or.inr hbx.symm) (Or.inl hac.symm) (Or.inl hbc.symm))
      have hnotB_cx : s(c, x) ∉ insert s(a, x) B_H :=
        fresh_edge_notMem_B hG hB1 hc (sym2_notMem_singleton (Or.inl hac.symm) (Or.inl hcx))
      refine Forces.forceBlue2End hcx hnotR_cx hnotB_cx
        (by rw [Finset.card_insert_of_notMem hnotR_bc, Finset.card_insert_of_notMem hnotR_ab, Finset.card_insert_of_notMem hnotB_ax]; omega)
        hbc hbx hac hax hab.symm
        (by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _)) ?_
      let d1' : G1Data := ⟨[a, x, c], b, b⟩
      let R1' : Finset (Sym2 ℕ) := {s(b, c), s(a, b)}
      have hnd : ([a, x, c] : List ℕ).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or, not_false_iff, and_true]
        exact ⟨⟨hax, hac⟩, hcx.symm⟩
      have hR1'_valid : ∀ e ∈ R1', ¬ e.IsDiag := fun e he => by
        simp only [R1', Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> exact Sym2.mk_isDiag_iff.not.mpr (by assumption)
      have hR1'_card : R1'.card ≤ ceil25 ([a, x, c] : List ℕ).length := by
        have hc2 : R1'.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
        have hc3 : ceil25 3 = 2 := by decide
        have hl3 : ([a, x, c] : List ℕ).length = 3 := rfl
        rw [hl3, hc3]; exact hc2
      have hdisj : Disjoint s.vertsAll (d1'.verts.toFinset ∪ vertsOf R1') := by
        refine notMem_of_four_fresh ha hb_v hc hx (Finset.union_subset ?_ (fin4_R2 hb4 hc4 ha4 hb4))
        intro w hw
        simp only [d1', List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> [exact ha4; exact hx4; exact hc4]
      have hB_eq : insert s(c, x) (insert s(a, x) B_H) = B_H ∪ pathEdges d1'.verts := by
        change insert s(c, x) (insert s(a, x) B_H) = B_H ∪ insert s(a, x) {s(x, c)}
        rw [Sym2.eq_swap (a := x) (b := c), Finset.union_insert, Finset.union_singleton, Finset.insert_comm]
      refine (glue_simple1 hb (insert s(b, c) (insert s(a, b) R_H)) (insert s(c, x) (insert s(a, x) B_H))
        R_H B_H s d1' R1' hReady.1 (by simp [d1']) hnd (by simp [d1']) hab.symm hbc ?_ ?_
        hR1'_valid hR1'_card hdisj hR2 hB_eq (by simp [d1']; omega)).bind (fun R' B' ⟨s', hs', hess', hg1⟩ => ?_)
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _
      · exact stage3_of_good hb hn R' B' s' hs' (by simp [d1'] at hess'; omega) (Or.inr (Or.inl hg1))
    · have hB1 : insert s(b, c) B_H = B_H ∪ {s(b, c)} := by rw [← Finset.union_singleton, Finset.union_comm]
      have hnotR_ac : s(a, c) ∉ insert s(a, b) R_H :=
        fresh_edge_notMem_R hG hR1 ha (sym2_notMem_singleton (Or.inr hbc.symm) (Or.inl hab))
      have hnotB_ac : s(a, c) ∉ insert s(b, c) B_H :=
        fresh_edge_notMem_B hG hB1 ha (sym2_notMem_singleton (Or.inl hab) (Or.inl hac))
      refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hac) hnotR_ac hnotB_ac
        (by rw [Finset.card_insert_of_notMem hnotR_ab, Finset.card_insert_of_notMem hnotB_bc]; omega) ?_ ?_
      · let d2' : G2Data := ⟨[b, c], a, b⟩
        let R2' : Finset (Sym2 ℕ) := {s(a, c), s(a, b)}
        have hR2 : insert s(a, c) (insert s(a, b) R_H) = R_H ∪ R2' := by rw [hR1, ← Finset.union_insert]
        have hnd : ([b, c] : List ℕ).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_iff, and_true]; exact hbc
        have hR2'_valid : ∀ e ∈ R2', ¬ e.IsDiag := fun e he => by
          simp only [R2', Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> exact Sym2.mk_isDiag_iff.not.mpr (by assumption)
        have hR2'_card : R2'.card ≤ ceil25 (([b, c] : List ℕ).length + 1) := by
          have hc2 : R2'.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
          have hc3 : ceil25 3 = 2 := by decide
          have hl3 : ([b, c] : List ℕ).length + 1 = 3 := rfl
          rw [hl3, hc3]; exact hc2
        have hdisj : Disjoint s.vertsAll (insert d2'.u2 d2'.bluePath.toFinset ∪ vertsOf R2') := by
          refine notMem_of_four_fresh ha hb_v hc hx (Finset.union_subset ?_ (fin4_R2 ha4 hc4 ha4 hb4))
          intro w hw
          simp only [d2', Finset.mem_insert, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl <;> [exact ha4; exact hb4; exact hc4]
        refine (glue_simple2 hb (insert s(a, c) (insert s(a, b) R_H)) (insert s(b, c) B_H) R_H B_H s d2' R2'
          hReady.1 (by simp [d2']) hnd (by simp [d2', hab, hac]) hbc hab.symm
          ?_ ?_ hR2'_valid hR2'_card hdisj hR2 (by rw [hB1]; rfl) (by simp [d2']; omega)).bind
          (fun R' B' ⟨s', hs', hess', hnone, hsome⟩ => ?_)
        · change s(c, a) ∈ R2'; rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _
        · change s(a, b) ∈ R2'; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · have hs3' : Stage3Ready s' := by
            cases hg2s : s.g2 with
            | none =>
              rcases hnone hg2s with ⟨_, _, _, hg2'⟩
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d2', hg2', rfl⟩)))
            | some _ => exact Or.inr (Or.inl (hsome (by simp [hg2s])))
          exact stage3_of_good hb hn R' B' s' hs' (by simp [d2'] at hess'; omega) hs3'
      · let d1' : G1Data := ⟨[a, c, b], b, a⟩
        let R1' : Finset (Sym2 ℕ) := {s(a, b)}
        have hnd : ([a, c, b] : List ℕ).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or, not_false_iff, and_true]
          exact ⟨⟨hac, hab⟩, hbc.symm⟩
        have hR1'_card : R1'.card ≤ ceil25 ([a, c, b] : List ℕ).length := by
          have : R1'.card = 1 := Finset.card_singleton _
          have hc3 : ceil25 3 = 2 := by decide
          have hl3 : ([a, c, b] : List ℕ).length = 3 := rfl
          rw [hl3, hc3]; omega
        have hdisj : Disjoint s.vertsAll (d1'.verts.toFinset ∪ vertsOf R1') := by
          refine notMem_of_four_fresh ha hb_v hc hx (Finset.union_subset ?_ (fin4_R1 ha4 hb4))
          intro w hw
          simp only [d1', List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl <;> [exact ha4; exact hc4; exact hb4]
        have hB_eq : insert s(a, c) (insert s(b, c) B_H) = B_H ∪ pathEdges d1'.verts := by
          change insert s(a, c) (insert s(b, c) B_H) = B_H ∪ insert s(a, c) {s(c, b)}
          rw [Sym2.eq_swap (a := c) (b := b), Finset.union_insert, Finset.union_singleton]
        refine (glue_simple1 hb (insert s(a, b) R_H) (insert s(a, c) (insert s(b, c) B_H)) R_H B_H s d1' R1'
          hReady.1 (by simp [d1']) hnd (by simp [d1']) hab.symm hab
          (by change s(a, b) ∈ R1'; exact Finset.mem_singleton_self _)
          (by change s(b, a) ∈ R1'; rw [Sym2.eq_swap]; exact Finset.mem_singleton_self _)
          (fun e he => by simp only [R1', Finset.mem_singleton] at he; subst he; exact Sym2.mk_isDiag_iff.not.mpr hab)
          hR1'_card hdisj hR1 hB_eq (by simp [d1']; omega)).bind (fun R' B' ⟨s', hs', hess', hg1⟩ => ?_)
        exact stage3_of_good hb hn R' B' s' hs' (by simp [d1'] at hess'; omega) (Or.inr (Or.inl hg1))
  · have hR0 : R_H = R_H ∪ ∅ := (Finset.union_empty R_H).symm
    have hB1 : insert s(a, b) B_H = B_H ∪ {s(a, b)} := by rw [← Finset.union_singleton, Finset.union_comm]
    have hnotR_bc : s(b, c) ∉ R_H := fresh_edge_notMem_R hG hR0 hb_v (by simp)
    have hnotB_bc : s(b, c) ∉ insert s(a, b) B_H :=
      fresh_edge_notMem_B hG hB1 hb_v (sym2_notMem_singleton (Or.inr hbc.symm) (Or.inr hac.symm))
    refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hbc) hnotR_bc hnotB_bc (by rw [Finset.card_insert_of_notMem hnotB_ab]; omega) ?_ ?_
    · have hR1 : insert s(b, c) R_H = R_H ∪ {s(b, c)} := by rw [← Finset.union_singleton, Finset.union_comm]
      have hnotR_ac : s(a, c) ∉ insert s(b, c) R_H :=
        fresh_edge_notMem_R hG hR1 ha (sym2_notMem_singleton (Or.inl hab) (Or.inl hac))
      have hnotB_ac : s(a, c) ∉ insert s(a, b) B_H :=
        fresh_edge_notMem_B hG hB1 ha (sym2_notMem_singleton (Or.inr hbc.symm) (Or.inl hab))
      refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hac) hnotR_ac hnotB_ac
        (by rw [Finset.card_insert_of_notMem hnotR_bc, Finset.card_insert_of_notMem hnotB_ab]; omega) ?_ ?_
      · let d2' : G2Data := ⟨[a, b], c, a⟩
        let R2' : Finset (Sym2 ℕ) := {s(a, c), s(b, c)}
        have hR2 : insert s(a, c) (insert s(b, c) R_H) = R_H ∪ R2' := by rw [hR1, ← Finset.union_insert]
        have hnd : ([a, b] : List ℕ).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_iff, and_true]; exact hab
        have hR2'_valid : ∀ e ∈ R2', ¬ e.IsDiag := fun e he => by
          simp only [R2', Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> exact Sym2.mk_isDiag_iff.not.mpr (by assumption)
        have hR2'_card : R2'.card ≤ ceil25 (([a, b] : List ℕ).length + 1) := by
          have hc2 : R2'.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
          have hc3 : ceil25 3 = 2 := by decide
          have hl3 : ([a, b] : List ℕ).length + 1 = 3 := rfl
          rw [hl3, hc3]; exact hc2
        have hdisj : Disjoint s.vertsAll (insert d2'.u2 d2'.bluePath.toFinset ∪ vertsOf R2') := by
          refine notMem_of_four_fresh ha hb_v hc hx (Finset.union_subset ?_ (fin4_R2 ha4 hc4 hb4 hc4))
          intro w hw
          simp only [d2', Finset.mem_insert, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl <;> [exact hc4; exact ha4; exact hb4]
        refine (glue_simple2 hb (insert s(a, c) (insert s(b, c) R_H)) (insert s(a, b) B_H) R_H B_H s d2' R2'
          hReady.1 (by simp [d2']) hnd (by simp [d2', hac.symm, hbc.symm]) hab hac
          (by change s(b, c) ∈ R2'; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (by change s(c, a) ∈ R2'; rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _)
          hR2'_valid hR2'_card hdisj hR2 (by rw [hB1]; rfl) (by simp [d2']; omega)).bind
          (fun R' B' ⟨s', hs', hess', hnone, hsome⟩ => ?_)
        have hs3' : Stage3Ready s' := by
          cases hg2s : s.g2 with
          | none =>
            rcases hnone hg2s with ⟨_, _, _, hg2'⟩
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d2', hg2', rfl⟩)))
          | some _ => exact Or.inr (Or.inl (hsome (by simp [hg2s])))
        exact stage3_of_good hb hn R' B' s' hs' (by simp [d2'] at hess'; omega) hs3'
      · let d1' : G1Data := ⟨[b, a, c], c, b⟩
        let R1' : Finset (Sym2 ℕ) := {s(b, c)}
        have hnd : ([b, a, c] : List ℕ).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or, not_false_iff, and_true]
          exact ⟨⟨hab.symm, hbc⟩, hac⟩
        have hR1'_card : R1'.card ≤ ceil25 ([b, a, c] : List ℕ).length := by
          have : R1'.card = 1 := Finset.card_singleton _
          have hc3 : ceil25 3 = 2 := by decide
          have hl3 : ([b, a, c] : List ℕ).length = 3 := rfl
          rw [hl3, hc3]; omega
        have hdisj : Disjoint s.vertsAll (d1'.verts.toFinset ∪ vertsOf R1') := by
          refine notMem_of_four_fresh ha hb_v hc hx (Finset.union_subset ?_ (fin4_R1 hb4 hc4))
          intro w hw
          simp only [d1', List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl <;> [exact hb4; exact ha4; exact hc4]
        have hB_eq : insert s(a, c) (insert s(a, b) B_H) = B_H ∪ pathEdges d1'.verts := by
          change insert s(a, c) (insert s(a, b) B_H) = B_H ∪ insert s(b, a) {s(a, c)}
          rw [Sym2.eq_swap (a := b) (b := a), Finset.union_insert, Finset.union_singleton, Finset.insert_comm]
        refine (glue_simple1 hb (insert s(b, c) R_H) (insert s(a, c) (insert s(a, b) B_H)) R_H B_H s d1' R1'
          hReady.1 (by simp [d1']) hnd (by simp [d1']) hbc.symm hbc
          (by change s(b, c) ∈ R1'; exact Finset.mem_singleton_self _)
          (by change s(c, b) ∈ R1'; rw [Sym2.eq_swap]; exact Finset.mem_singleton_self _)
          (fun e he => by simp only [R1', Finset.mem_singleton] at he; subst he; exact Sym2.mk_isDiag_iff.not.mpr hbc)
          hR1'_card hdisj hR1 hB_eq (by simp [d1']; omega)).bind (fun R' B' ⟨s', hs', hess', hg1⟩ => ?_)
        exact stage3_of_good hb hn R' B' s' hs' (by simp [d1'] at hess'; omega) (Or.inr (Or.inl hg1))
    · have hdisj : Disjoint s.vertsAll (([a, b, c] : List ℕ).toFinset ∪ vertsOf (∅ : Finset (Sym2 ℕ))) := by
        refine notMem_of_four_fresh ha hb_v hc hx (Finset.union_subset ?_ (fun w hw => by simp [vertsOf] at hw))
        intro w hw
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> [exact ha4; exact hb4; exact hc4]
      have hB_eq : insert s(b, c) (insert s(a, b) B_H) = B_H ∪ pathEdges [a, b, c] := by
        change insert s(b, c) (insert s(a, b) B_H) = B_H ∪ insert s(a, b) {s(b, c)}
        rw [Finset.union_insert, Finset.union_singleton, Finset.insert_comm]
      refine (glue_simple0 hb R_H (insert s(b, c) (insert s(a, b) B_H)) R_H B_H s [a, b, c] ∅
        hReady.1 (by simp) (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or, not_false_iff, and_true]
          exact ⟨⟨hab, hac⟩, hbc⟩)
        (fun _ h => by simp at h) (by simp [ceil25])
        hdisj (Finset.union_empty R_H).symm hB_eq (by simp; omega)).bind (fun R' B' ⟨s', hs', hess', _, hs3⟩ => ?_)
      have hs3' : Stage3Ready s' := by
        rcases hs3 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      exact stage3_of_good hb hn R' B' s' hs' (by simp at hess'; omega) hs3'

private lemma stage2_r4_g1 {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) (hn : 5 ≤ n)
    {R B R_H B_H : Finset (Sym2 ℕ)} {s : GoodData} {a b c d : ℕ}
    (hReady : IsVeryGoodAndReady R_H B_H s) (hess : s.ess + 4 = n)
    (ha : a ∉ s.vertsAll) (hb_v : b ∉ s.vertsAll) (hc : c ∉ s.vertsAll) (hd : d ∉ s.vertsAll)
    (d1' : G1Data) (R1' : Finset (Sym2 ℕ))
    (h4 : d1'.verts.length = 4) (hnd : d1'.verts.Nodup)
    (hr1 : d1'.r1 ≠ d1'.verts.head!) (hr2 : d1'.r2 ≠ d1'.verts.getLast!)
    (hm1 : s(d1'.verts.head!, d1'.r1) ∈ R1') (hm2 : s(d1'.verts.getLast!, d1'.r2) ∈ R1')
    (hsubV : d1'.verts.toFinset ⊆ ({a, b, c, d} : Finset ℕ))
    (hsubR : vertsOf R1' ⊆ ({a, b, c, d} : Finset ℕ))
    (hvR : ∀ e ∈ R1', ¬ e.IsDiag) (hcR : R1'.card ≤ 2)
    (hR : R = R_H ∪ R1') (hB : B = B_H ∪ pathEdges d1'.verts) :
    Forces n bound (fun _ B' => HasPath (edgeFinsetToGraph B') n) R B := by
  have hne : d1'.verts ≠ [] := fun h => by simp [h] at h4
  have hc4 : R1'.card ≤ ceil25 d1'.verts.length := by
    have hce4 : ceil25 4 = 2 := by decide
    rw [h4, hce4]; exact hcR
  have hdisj : Disjoint s.vertsAll (d1'.verts.toFinset ∪ vertsOf R1') :=
    notMem_of_four_fresh ha hb_v hc hd (Finset.union_subset hsubV hsubR)
  exact (glue_simple1 hb R B R_H B_H s d1' R1' hReady.1 hne hnd (by omega) hr1 hr2 hm1 hm2
    hvR hc4 hdisj hR hB (by omega)).bind (fun R' B' ⟨s', hs', hess', hg1⟩ =>
      stage3_of_good hb hn R' B' s' hs' (by omega) (Or.inr (Or.inl hg1)))

private lemma stage2_r4_g2 {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) (hn : 5 ≤ n)
    {R B R_H B_H : Finset (Sym2 ℕ)} {s : GoodData} {a b c d : ℕ}
    (hReady : IsVeryGoodAndReady R_H B_H s) (hess : s.ess + 4 = n)
    (ha : a ∉ s.vertsAll) (hb_v : b ∉ s.vertsAll) (hc : c ∉ s.vertsAll) (hd : d ∉ s.vertsAll)
    (d2' : G2Data) (R2' : Finset (Sym2 ℕ))
    (h3 : d2'.bluePath.length = 3) (hnd : d2'.bluePath.Nodup) (hu2 : d2'.u2 ∉ d2'.bluePath)
    (hz1 : d2'.z2 ≠ d2'.bluePath.getLast!) (hz2 : d2'.z2 ≠ d2'.u2) (hzh : d2'.z2 = d2'.bluePath.head!)
    (hm1 : s(d2'.bluePath.getLast!, d2'.u2) ∈ R2') (hm2 : s(d2'.u2, d2'.z2) ∈ R2')
    (hsubV : insert d2'.u2 d2'.bluePath.toFinset ⊆ ({a, b, c, d} : Finset ℕ))
    (hsubR : vertsOf R2' ⊆ ({a, b, c, d} : Finset ℕ))
    (hvR : ∀ e ∈ R2', ¬ e.IsDiag) (hcR : R2'.card ≤ 2)
    (hR : R = R_H ∪ R2') (hB : B = B_H ∪ pathEdges d2'.bluePath) :
    Forces n bound (fun _ B' => HasPath (edgeFinsetToGraph B') n) R B := by
  have hc4 : R2'.card ≤ ceil25 (d2'.bluePath.length + 1) := by
    have hce4 : ceil25 4 = 2 := by decide
    rw [h3, hce4]; exact hcR
  have hdisj : Disjoint s.vertsAll (insert d2'.u2 d2'.bluePath.toFinset ∪ vertsOf R2') :=
    notMem_of_four_fresh ha hb_v hc hd (Finset.union_subset hsubV hsubR)
  refine (glue_simple2 hb R B R_H B_H s d2' R2' hReady.1 (by omega) hnd hu2 hz1 hz2 hm1 hm2
    hvR hc4 hdisj hR hB (by omega)).bind (fun R' B' ⟨s', hs', hess', hnone, hsome⟩ => ?_)
  have hs3' : Stage3Ready s' := by
    cases hg2s : s.g2 with
    | none =>
      rcases hnone hg2s with ⟨_, _, _, hg2'⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d2', hg2', hzh⟩)))
    | some _ => exact Or.inr (Or.inl (hsome (by simp [hg2s])))
  exact stage3_of_good hb hn R' B' s' hs' (by omega) hs3'

private lemma stage2_r4 {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) (hn : 5 ≤ n)
    {R_H B_H : Finset (Sym2 ℕ)} {s : GoodData}
    (hReady : IsVeryGoodAndReady R_H B_H s) (h5_m : 5 ∣ s.ess) (hm5 : 5 ≤ s.ess) (hess : s.ess + 4 = n) :
    Forces n bound (fun _ B' => HasPath (edgeFinsetToGraph B') n) R_H B_H := by
  have hG := hReady.1.1
  let a := freshS s; let b := freshS s + 1; let c := freshS s + 2; let d := freshS s + 3
  have ha := freshS_add_notMem_vertsAll s 0
  have hb_v := freshS_add_notMem_vertsAll s 1
  have hc := freshS_add_notMem_vertsAll s 2
  have hd := freshS_add_notMem_vertsAll s 3
  have hab : a ≠ b := by simp only [a, b]; omega
  have hac : a ≠ c := by simp only [a, c]; omega
  have had : a ≠ d := by simp only [a, d]; omega
  have hbc : b ≠ c := by simp only [b, c]; omega
  have hbd : b ≠ d := by simp only [b, d]; omega
  have hcd : c ≠ d := by simp only [c, d]; omega
  have ha4 : a ∈ ({a, b, c, d} : Finset ℕ) := Finset.mem_insert_self _ _
  have hb4 : b ∈ ({a, b, c, d} : Finset ℕ) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hc4 : c ∈ ({a, b, c, d} : Finset ℕ) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hd4 : d ∈ ({a, b, c, d} : Finset ℕ) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hhead : R_H.card + B_H.card + 5 < bound := by
    have hcard := hG.card_le.2.1 (by omega)
    rcases h5_m with ⟨k, hk⟩
    have hce1 : ceil25 s.ess = 2 * k := by rw [hk]; simp only [ceil25]; omega
    have hce2 : ceil25 n = 2 * k + 2 := by rw [← hess, hk]; simp only [ceil25]; omega
    rw [hb]; omega
  have hR0 : R_H = R_H ∪ ∅ := (Finset.union_empty R_H).symm
  have hB0 : B_H = B_H ∪ ∅ := (Finset.union_empty B_H).symm
  have hnotR_ab : s(a, b) ∉ R_H := fresh_edge_notMem_R hG hR0 ha (by simp)
  have hnotB_ab : s(a, b) ∉ B_H := fresh_edge_notMem_B hG hB0 ha (by simp)
  have fin4_R2 : ∀ {p q r t : ℕ}, p ∈ ({a, b, c, d} : Finset ℕ) → q ∈ ({a, b, c, d} : Finset ℕ) →
      r ∈ ({a, b, c, d} : Finset ℕ) → t ∈ ({a, b, c, d} : Finset ℕ) →
      vertsOf ({s(p, q), s(r, t)} : Finset (Sym2 ℕ)) ⊆ {a, b, c, d} :=
    fun hp hq hr ht => vertsOf_pair_subset hp hq hr ht
  have fin4_R1 : ∀ {p q : ℕ}, p ∈ ({a, b, c, d} : Finset ℕ) → q ∈ ({a, b, c, d} : Finset ℕ) →
      vertsOf ({s(p, q)} : Finset (Sym2 ℕ)) ⊆ {a, b, c, d} :=
    fun hp hq w hw => by
      rw [vertsOf, Finset.mem_biUnion] at hw
      rcases hw with ⟨e, he, hwe⟩
      rw [Finset.mem_singleton] at he; subst he
      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hwe) with rfl | rfl <;> assumption
  refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hab) hnotR_ab hnotB_ab (by omega) ?_ ?_
  · have hR1 : insert s(a, b) R_H = R_H ∪ {s(a, b)} := by rw [← Finset.union_singleton, Finset.union_comm]
    have hnotR_bc : s(b, c) ∉ insert s(a, b) R_H :=
      fresh_edge_notMem_R hG hR1 hb_v (sym2_notMem_singleton (Or.inr hbc.symm) (Or.inr hac.symm))
    have hnotB_bc : s(b, c) ∉ B_H := fresh_edge_notMem_B hG hB0 hb_v (by simp)
    refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hbc) hnotR_bc hnotB_bc
      (by rw [Finset.card_insert_of_notMem hnotR_ab]; omega) ?_ ?_
    · have hR2 : insert s(b, c) (insert s(a, b) R_H) = R_H ∪ {s(b, c), s(a, b)} := by rw [hR1, ← Finset.union_insert]
      have hnotR_cd : s(c, d) ∉ insert s(b, c) (insert s(a, b) R_H) :=
        fresh_edge_notMem_R hG hR2 hc (sym2_notMem_pair (Or.inl hbc.symm) (Or.inr hbd.symm) (Or.inl hac.symm) (Or.inl hbc.symm))
      have hnotB_cd : s(c, d) ∉ B_H := fresh_edge_notMem_B hG hB0 hc (by simp)
      refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hcd) hnotR_cd hnotB_cd
        (by rw [Finset.card_insert_of_notMem hnotR_bc, Finset.card_insert_of_notMem hnotR_ab]; omega) ?_ ?_
      · exact Forces.winR (hasPath4_of_vertices hab hac had hbc hbd hcd
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          (Finset.mem_insert_self _ _))
      · have hB1 : insert s(c, d) B_H = B_H ∪ {s(c, d)} := by rw [← Finset.union_singleton, Finset.union_comm]
        have hnotR_ad : s(a, d) ∉ insert s(b, c) (insert s(a, b) R_H) :=
          fresh_edge_notMem_R hG hR2 ha (sym2_notMem_pair (Or.inl hab) (Or.inl hac) (Or.inr hbd.symm) (Or.inr had.symm))
        have hnotB_ad : s(a, d) ∉ insert s(c, d) B_H :=
          fresh_edge_notMem_B hG hB1 ha (sym2_notMem_singleton (Or.inl hac) (Or.inl had))
        refine Forces.step (Sym2.mk_isDiag_iff.not.mpr had) hnotR_ad hnotB_ad
          (by rw [Finset.card_insert_of_notMem hnotR_bc, Finset.card_insert_of_notMem hnotR_ab,
                  Finset.card_insert_of_notMem hnotB_cd]; omega) ?_ ?_
        · exact Forces.winR (hasPath4_of_vertices had.symm hbd.symm hcd.symm hab hac hbc
            (by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
        · refine stage2_r4_g2 hb hn hReady hess ha hb_v hc hd ⟨[c, d, a], b, c⟩ {s(a, b), s(b, c)}
            rfl (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or, not_false_iff, and_true]; exact ⟨⟨hcd, hac.symm⟩, had.symm⟩)
            (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h | h | h) <;> [exact hbc h; exact hbd h; exact hab h.symm])
            hac.symm hbc.symm rfl
            (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            (by intro w hw; simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl | rfl | rfl <;> [exact hb4; exact hc4; exact hd4; exact ha4])
            (fin4_R2 ha4 hb4 hb4 hc4)
            (fun e he => by simp only [Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl <;> exact Sym2.mk_isDiag_iff.not.mpr (by assumption))
            ((Finset.card_insert_le _ _).trans (by simp))
            (by rw [hR1, ← Finset.union_insert]; congr 1; exact Finset.pair_comm _ _)
            (by rw [hB1, ← Finset.union_insert]; simp only [pathEdges, insert_empty_eq]
                rw [Sym2.eq_swap (a := d) (b := a)]; congr 1; exact Finset.pair_comm _ _)
    · have hB1 : insert s(b, c) B_H = B_H ∪ {s(b, c)} := by rw [← Finset.union_singleton, Finset.union_comm]
      have hnotR_cd : s(c, d) ∉ insert s(a, b) R_H :=
        fresh_edge_notMem_R hG hR1 hc (sym2_notMem_singleton (Or.inl hac.symm) (Or.inl hbc.symm))
      have hnotB_cd : s(c, d) ∉ insert s(b, c) B_H :=
        fresh_edge_notMem_B hG hB1 hc (sym2_notMem_singleton (Or.inl hbc.symm) (Or.inr hbd.symm))
      refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hcd) hnotR_cd hnotB_cd
        (by rw [Finset.card_insert_of_notMem hnotR_ab, Finset.card_insert_of_notMem hnotB_bc]; omega) ?_ ?_
      · have hR2 : insert s(c, d) (insert s(a, b) R_H) = R_H ∪ {s(c, d), s(a, b)} := by rw [hR1, ← Finset.union_insert]
        have hnotR_ad : s(a, d) ∉ insert s(c, d) (insert s(a, b) R_H) :=
          fresh_edge_notMem_R hG hR2 ha (sym2_notMem_pair (Or.inl hac) (Or.inl had) (Or.inr hbd.symm) (Or.inr had.symm))
        have hnotB_ad : s(a, d) ∉ insert s(b, c) B_H :=
          fresh_edge_notMem_B hG hB1 ha (sym2_notMem_singleton (Or.inl hab) (Or.inl hac))
        refine Forces.step (Sym2.mk_isDiag_iff.not.mpr had) hnotR_ad hnotB_ad
          (by rw [Finset.card_insert_of_notMem hnotR_cd, Finset.card_insert_of_notMem hnotR_ab,
                  Finset.card_insert_of_notMem hnotB_bc]; omega) ?_ ?_
        · exact Forces.winR (hasPath4_of_vertices hab.symm hbd hbc had hac hcd.symm
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _)))
            (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem (by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _)))
        · have hnotR_ac : s(a, c) ∉ insert s(c, d) (insert s(a, b) R_H) :=
            fresh_edge_notMem_R hG hR2 ha (sym2_notMem_pair (Or.inl hac) (Or.inl had) (Or.inr hbc.symm) (Or.inl hab))
          have hB2 : insert s(a, d) (insert s(b, c) B_H) = B_H ∪ {s(a, d), s(b, c)} := by rw [hB1, ← Finset.union_insert]
          have hnotB_ac : s(a, c) ∉ insert s(a, d) (insert s(b, c) B_H) :=
            fresh_edge_notMem_B hG hB2 ha (sym2_notMem_pair (Or.inr hcd) (Or.inl had) (Or.inl hab) (Or.inl hac))
          refine Forces.forceBlue1Ends hac hnotR_ac hnotB_ac
            (by rw [Finset.card_insert_of_notMem hnotR_cd, Finset.card_insert_of_notMem hnotR_ab,
                    Finset.card_insert_of_notMem hnotB_ad, Finset.card_insert_of_notMem hnotB_bc]; omega)
            hab.symm hbc had.symm hcd.symm hbd
            (Finset.mem_insert_of_mem (by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _))
            (Finset.mem_insert_self _ _) ?_
          refine stage2_r4_g1 hb hn hReady hess ha hb_v hc hd ⟨[b, c, a, d], a, c⟩ {s(c, d), s(a, b)}
            rfl (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or, not_false_iff, and_true]; exact ⟨⟨hbc, hab.symm, hbd⟩, ⟨hac.symm, hcd⟩, had⟩)
            hab hcd
            (by change s(b, a) ∈ {s(c, d), s(a, b)}; rw [Sym2.eq_swap (a := b) (b := a)]
                exact Finset.mem_insert_of_mem (Finset.mem_singleton_self s(a, b)))
            (by change s(d, c) ∈ _; rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _)
            (by intro w hw; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl | rfl | rfl <;> [exact hb4; exact hc4; exact ha4; exact hd4])
            (fin4_R2 hc4 hd4 ha4 hb4)
            (fun e he => by simp only [Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl <;> exact Sym2.mk_isDiag_iff.not.mpr (by assumption))
            ((Finset.card_insert_le _ _).trans (by simp))
            hR2
            (by rw [hB2, ← Finset.union_insert]; simp only [pathEdges, insert_empty_eq]
                rw [Sym2.eq_swap (a := c) (b := a)]; congr 1
                rw [Finset.pair_comm s(a, d) s(b, c), Finset.insert_comm s(a, c) s(b, c)])
      · have hB2 : insert s(c, d) (insert s(b, c) B_H) = B_H ∪ {s(c, d), s(b, c)} := by rw [hB1, ← Finset.union_insert]
        have hnotR_ad : s(a, d) ∉ insert s(a, b) R_H :=
          fresh_edge_notMem_R hG hR1 ha (sym2_notMem_singleton (Or.inr hbd.symm) (Or.inl hab))
        have hnotB_ad : s(a, d) ∉ insert s(c, d) (insert s(b, c) B_H) :=
          fresh_edge_notMem_B hG hB2 ha (sym2_notMem_pair (Or.inl hac) (Or.inl had) (Or.inl hab) (Or.inl hac))
        refine Forces.step (Sym2.mk_isDiag_iff.not.mpr had) hnotR_ad hnotB_ad
          (by rw [Finset.card_insert_of_notMem hnotR_ab, Finset.card_insert_of_notMem hnotB_cd,
                  Finset.card_insert_of_notMem hnotB_bc]; omega) ?_ ?_
        · refine stage2_r4_g2 hb hn hReady hess ha hb_v hc hd ⟨[b, c, d], a, b⟩ {s(a, d), s(a, b)}
            rfl (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or, not_false_iff, and_true]; exact ⟨⟨hbc, hbd⟩, hcd⟩)
            (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h | h | h) <;> [exact hab h; exact hac h; exact had h])
            hbd hab.symm rfl
            (by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            (by intro w hw; simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl | rfl | rfl <;> [exact ha4; exact hb4; exact hc4; exact hd4])
            (fin4_R2 ha4 hd4 ha4 hb4)
            (fun e he => by simp only [Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl <;> exact Sym2.mk_isDiag_iff.not.mpr (by assumption))
            ((Finset.card_insert_le _ _).trans (by simp))
            (by rw [hR1, Finset.union_insert])
            (by rw [hB2]; simp only [pathEdges, insert_empty_eq]; congr 1; exact Finset.pair_comm _ _)
        · refine stage2_r4_g1 hb hn hReady hess ha hb_v hc hd ⟨[b, c, d, a], a, b⟩ {s(a, b)}
            rfl (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or, not_false_iff, and_true]; exact ⟨⟨hbc, hbd, hab.symm⟩, ⟨hcd, hac.symm⟩, had.symm⟩)
            hab hab.symm
            (by change s(b, a) ∈ _; rw [Sym2.eq_swap]; exact Finset.mem_singleton_self _)
            (by change s(a, b) ∈ _; exact Finset.mem_singleton_self _)
            (by intro w hw; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl | rfl | rfl <;> [exact hb4; exact hc4; exact hd4; exact ha4])
            (fin4_R1 ha4 hb4)
            (fun e he => by simp only [Finset.mem_singleton] at he; subst he; exact Sym2.mk_isDiag_iff.not.mpr hab)
            (by simp) hR1
            (by rw [hB2, ← Finset.union_insert]; simp only [pathEdges, insert_empty_eq]; congr 1
                rw [Sym2.eq_swap (a := d) (b := a), finset3_swap_ends s(a, d) s(c, d) s(b, c)])
  · have hB1 : insert s(a, b) B_H = B_H ∪ {s(a, b)} := by rw [← Finset.union_singleton, Finset.union_comm]
    have hnotR_bc : s(b, c) ∉ R_H := fresh_edge_notMem_R hG hR0 hb_v (by simp)
    have hnotB_bc : s(b, c) ∉ insert s(a, b) B_H :=
      fresh_edge_notMem_B hG hB1 hb_v (sym2_notMem_singleton (Or.inr hbc.symm) (Or.inr hac.symm))
    refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hbc) hnotR_bc hnotB_bc
      (by rw [Finset.card_insert_of_notMem hnotB_ab]; omega) ?_ ?_
    · have hR1 : insert s(b, c) R_H = R_H ∪ {s(b, c)} := by rw [← Finset.union_singleton, Finset.union_comm]
      have hnotR_cd : s(c, d) ∉ insert s(b, c) R_H :=
        fresh_edge_notMem_R hG hR1 hc (sym2_notMem_singleton (Or.inl hbc.symm) (Or.inr hbd.symm))
      have hnotB_cd : s(c, d) ∉ insert s(a, b) B_H :=
        fresh_edge_notMem_B hG hB1 hc (sym2_notMem_singleton (Or.inl hac.symm) (Or.inl hbc.symm))
      refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hcd) hnotR_cd hnotB_cd
        (by rw [Finset.card_insert_of_notMem hnotR_bc, Finset.card_insert_of_notMem hnotB_ab]; omega) ?_ ?_
      · have hR2 : insert s(c, d) (insert s(b, c) R_H) = R_H ∪ {s(c, d), s(b, c)} := by rw [hR1, ← Finset.union_insert]
        have hnotR_ad : s(a, d) ∉ insert s(c, d) (insert s(b, c) R_H) :=
          fresh_edge_notMem_R hG hR2 ha (sym2_notMem_pair (Or.inl hac) (Or.inl had) (Or.inl hab) (Or.inl hac))
        have hnotB_ad : s(a, d) ∉ insert s(a, b) B_H :=
          fresh_edge_notMem_B hG hB1 ha (sym2_notMem_singleton (Or.inr hbd.symm) (Or.inl hab))
        refine Forces.step (Sym2.mk_isDiag_iff.not.mpr had) hnotR_ad hnotB_ad
          (by rw [Finset.card_insert_of_notMem hnotR_cd, Finset.card_insert_of_notMem hnotR_bc,
                  Finset.card_insert_of_notMem hnotB_ab]; omega) ?_ ?_
        · exact Forces.winR (hasPath4_of_vertices had hac hab hcd.symm hbd.symm hbc.symm
            (Finset.mem_insert_self _ _)
            (by rw [Sym2.eq_swap (a := d) (b := c)]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _))))
        · refine stage2_r4_g2 hb hn hReady hess ha hb_v hc hd ⟨[d, a, b], c, d⟩ {s(c, d), s(b, c)}
            rfl (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or, not_false_iff, and_true]; exact ⟨⟨had.symm, hbd.symm⟩, hab⟩)
            (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h | h | h) <;> [exact hcd.symm h.symm; exact hac h.symm; exact hbc h.symm])
            hbd.symm hcd.symm rfl
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _)
            (by intro w hw; simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl | rfl | rfl <;> [exact hc4; exact hd4; exact ha4; exact hb4])
            (fin4_R2 hc4 hd4 hb4 hc4)
            (fun e he => by simp only [Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl <;> exact Sym2.mk_isDiag_iff.not.mpr (by assumption))
            ((Finset.card_insert_le _ _).trans (by simp))
            hR2
            (by rw [hB1]; change insert s(a, d) (B_H ∪ {s(a, b)}) = B_H ∪ insert s(d, a) {s(a, b)}
                rw [Sym2.eq_swap (a := d) (b := a), Finset.union_insert, Finset.union_singleton])
      · have hB2 : insert s(c, d) (insert s(a, b) B_H) = B_H ∪ {s(c, d), s(a, b)} := by rw [hB1, ← Finset.union_insert]
        have hnotR_ad : s(a, d) ∉ insert s(b, c) R_H :=
          fresh_edge_notMem_R hG hR1 ha (sym2_notMem_singleton (Or.inl hab) (Or.inl hac))
        have hnotB_ad : s(a, d) ∉ insert s(c, d) (insert s(a, b) B_H) :=
          fresh_edge_notMem_B hG hB2 ha (sym2_notMem_pair (Or.inl hac) (Or.inl had) (Or.inr hbd.symm) (Or.inr had.symm))
        refine Forces.step (Sym2.mk_isDiag_iff.not.mpr had) hnotR_ad hnotB_ad
          (by rw [Finset.card_insert_of_notMem hnotR_bc, Finset.card_insert_of_notMem hnotB_cd,
                  Finset.card_insert_of_notMem hnotB_ab]; omega) ?_ ?_
        · have hR2 : insert s(a, d) (insert s(b, c) R_H) = R_H ∪ {s(a, d), s(b, c)} := by rw [hR1, ← Finset.union_insert]
          have hnotR_bd : s(b, d) ∉ insert s(a, d) (insert s(b, c) R_H) :=
            fresh_edge_notMem_R hG hR2 hb_v (sym2_notMem_pair (Or.inl hab.symm) (Or.inl hbd) (Or.inr hcd.symm) (Or.inl hbc))
          have hnotB_bd : s(b, d) ∉ insert s(c, d) (insert s(a, b) B_H) :=
            fresh_edge_notMem_B hG hB2 hb_v (sym2_notMem_pair (Or.inl hbc) (Or.inl hbd) (Or.inl hab.symm) (Or.inr had.symm))
          refine Forces.forceBlue1Ends hbd hnotR_bd hnotB_bd
            (by rw [Finset.card_insert_of_notMem hnotR_ad, Finset.card_insert_of_notMem hnotR_bc,
                    Finset.card_insert_of_notMem hnotB_cd, Finset.card_insert_of_notMem hnotB_ab]; omega)
            hbc.symm hcd hab had hac.symm
            (Finset.mem_insert_of_mem (by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _))
            (by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _) ?_
          refine stage2_r4_g1 hb hn hReady hess ha hb_v hc hd ⟨[a, b, d, c], d, b⟩ {s(a, d), s(b, c)}
            rfl (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or, not_false_iff, and_true]; exact ⟨⟨hab, had, hac⟩, ⟨hbd, hbc⟩, hcd.symm⟩)
            had.symm hbc
            (Finset.mem_insert_self _ _)
            (by change s(c, b) ∈ {s(a, d), s(b, c)}; rw [Sym2.eq_swap (a := c) (b := b)]
                exact Finset.mem_insert_of_mem (Finset.mem_singleton_self s(b, c)))
            (by intro w hw; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl | rfl | rfl <;> [exact ha4; exact hb4; exact hd4; exact hc4])
            (fin4_R2 ha4 hd4 hb4 hc4)
            (fun e he => by simp only [Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl <;> exact Sym2.mk_isDiag_iff.not.mpr (by assumption))
            ((Finset.card_insert_le _ _).trans (by simp))
            hR2
            (by rw [hB2, ← Finset.union_insert]; simp only [pathEdges, insert_empty_eq]; congr 1
                rw [Sym2.eq_swap (a := d) (b := c), Finset.pair_comm s(c, d) s(a, b),
                  Finset.insert_comm s(b, d) s(a, b)])
        · refine stage2_r4_g1 hb hn hReady hess ha hb_v hc hd ⟨[c, d, a, b], b, c⟩ {s(b, c)}
            rfl (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or, not_false_iff, and_true]; exact ⟨⟨hcd, hac.symm, hbc.symm⟩, ⟨had.symm, hbd.symm⟩, hab⟩)
            hbc hbc.symm
            (by rw [Sym2.eq_swap]; exact Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
            (by intro w hw; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl | rfl | rfl <;> [exact hc4; exact hd4; exact ha4; exact hb4])
            (fin4_R1 hb4 hc4)
            (fun e he => by simp only [Finset.mem_singleton] at he; subst he; exact Sym2.mk_isDiag_iff.not.mpr hbc)
            (by simp) hR1
            (by rw [hB2, ← Finset.union_insert]; simp only [pathEdges, insert_empty_eq]; congr 1
                rw [Sym2.eq_swap (a := d) (b := a)]; exact Finset.insert_comm s(a, d) s(c, d) {s(a, b)})
    · have hB2 : insert s(b, c) (insert s(a, b) B_H) = B_H ∪ {s(b, c), s(a, b)} := by rw [hB1, ← Finset.union_insert]
      have hnotR_cd : s(c, d) ∉ R_H := fresh_edge_notMem_R hG hR0 hc (by simp)
      have hnotB_cd : s(c, d) ∉ insert s(b, c) (insert s(a, b) B_H) :=
        fresh_edge_notMem_B hG hB2 hc (sym2_notMem_pair (Or.inl hbc.symm) (Or.inr hbd.symm) (Or.inl hac.symm) (Or.inl hbc.symm))
      refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hcd) hnotR_cd hnotB_cd
        (by rw [Finset.card_insert_of_notMem hnotB_bc, Finset.card_insert_of_notMem hnotB_ab]; omega) ?_ ?_
      · have hR1 : insert s(c, d) R_H = R_H ∪ {s(c, d)} := by rw [← Finset.union_singleton, Finset.union_comm]
        have hnotR_ad : s(a, d) ∉ insert s(c, d) R_H :=
          fresh_edge_notMem_R hG hR1 ha (sym2_notMem_singleton (Or.inl hac) (Or.inl had))
        have hnotB_ad : s(a, d) ∉ insert s(b, c) (insert s(a, b) B_H) :=
          fresh_edge_notMem_B hG hB2 ha (sym2_notMem_pair (Or.inl hab) (Or.inl hac) (Or.inr hbd.symm) (Or.inr had.symm))
        refine Forces.step (Sym2.mk_isDiag_iff.not.mpr had) hnotR_ad hnotB_ad
          (by rw [Finset.card_insert_of_notMem hnotR_cd, Finset.card_insert_of_notMem hnotB_bc,
                  Finset.card_insert_of_notMem hnotB_ab]; omega) ?_ ?_
        · refine stage2_r4_g2 hb hn hReady hess ha hb_v hc hd ⟨[a, b, c], d, a⟩ {s(a, d), s(c, d)}
            rfl (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or, not_false_iff, and_true]; exact ⟨⟨hab, hac⟩, hbc⟩)
            (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h | h | h) <;> [exact had.symm h; exact hbd.symm h; exact hcd.symm h])
            hac had rfl
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _)
            (by intro w hw; simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl | rfl | rfl <;> [exact hd4; exact ha4; exact hb4; exact hc4])
            (fin4_R2 ha4 hd4 hc4 hd4)
            (fun e he => by simp only [Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl <;> exact Sym2.mk_isDiag_iff.not.mpr (by assumption))
            ((Finset.card_insert_le _ _).trans (by simp))
            (by rw [hR1, Finset.union_insert])
            (by rw [hB2]; simp only [pathEdges, insert_empty_eq]; congr 1; exact Finset.pair_comm _ _)
        · refine stage2_r4_g1 hb hn hReady hess ha hb_v hc hd ⟨[d, a, b, c], c, d⟩ {s(c, d)}
            rfl (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or, not_false_iff, and_true]; exact ⟨⟨had.symm, hbd.symm, hcd.symm⟩, ⟨hab, hac⟩, hbc⟩)
            hcd hcd.symm
            (by change s(d, c) ∈ _; rw [Sym2.eq_swap]; exact Finset.mem_singleton_self _)
            (by change s(c, d) ∈ _; exact Finset.mem_singleton_self _)
            (by intro w hw; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl | rfl | rfl <;> [exact hd4; exact ha4; exact hb4; exact hc4])
            (fin4_R1 hc4 hd4)
            (fun e he => by simp only [Finset.mem_singleton] at he; subst he; exact Sym2.mk_isDiag_iff.not.mpr hcd)
            (by simp) hR1
            (by rw [hB2, ← Finset.union_insert]; simp only [pathEdges, insert_empty_eq]; congr 1
                rw [Sym2.eq_swap (a := d) (b := a)]
                exact congrArg (insert s(a, d)) (Finset.pair_comm _ _))
      · have hdisj : Disjoint s.vertsAll (([a, b, c, d] : List ℕ).toFinset ∪ vertsOf (∅ : Finset (Sym2 ℕ))) := by
          refine notMem_of_four_fresh ha hb_v hc hd (Finset.union_subset ?_ (fun w hw => by simp [vertsOf] at hw))
          intro w hw
          simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> [exact ha4; exact hb4; exact hc4; exact hd4]
        have hB_eq : insert s(c, d) (insert s(b, c) (insert s(a, b) B_H)) = B_H ∪ pathEdges [a, b, c, d] := by
          simp only [pathEdges, insert_empty_eq]
          rw [Finset.union_insert, Finset.union_insert, Finset.union_singleton,
            Finset.insert_comm s(b, c) s(a, b), Finset.insert_comm s(c, d) s(a, b), Finset.insert_comm s(c, d) s(b, c)]
        refine (glue_simple0 hb R_H (insert s(c, d) (insert s(b, c) (insert s(a, b) B_H))) R_H B_H s [a, b, c, d] ∅
          hReady.1 (by simp) (by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or, not_false_iff, and_true]
            exact ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩)
          (fun _ h => by simp at h) (by simp [ceil25])
          hdisj hR0 hB_eq (by simp; omega)).bind (fun R' B' ⟨s', hs', hess', _, hs3⟩ => ?_)
        have hs3' : Stage3Ready s' := by
          rcases hs3 with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        exact stage3_of_good hb hn R' B' s' hs' (by simp at hess'; omega) hs3'

private lemma stage2_r2_exc_g0 {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) (hn : 5 ≤ n)
    {R_H B_H : Finset (Sym2 ℕ)} {s : GoodData} {a b : ℕ}
    (hReady : IsVeryGoodAndReady R_H B_H s) (h5_m : 5 ∣ s.ess) (hess : s.ess + 2 = n)
    (ha : a ∉ s.vertsAll) (hb_v : b ∉ s.vertsAll) (hab : a ≠ b)
    (hnotR_ab : s(a, b) ∉ R_H) (hnotB_ab : s(a, b) ∉ B_H) (hg0 : s.g0 ≠ []) :
    Forces n bound (fun _ B' => HasPath (edgeFinsetToGraph B') n) (insert s(a, b) R_H) B_H := by
  have hG := hReady.1.1
  have hce_n : ceil25 n = ceil25 s.ess + 1 := by
    rcases h5_m with ⟨k, hk⟩
    rw [← hess, hk]; simp only [ceil25]; omega
  rcases isVeryGoodInv_del_g0 hReady.1 with ⟨hVG_del, _, hdisj_del⟩
  have hV0_5 : 5 ≤ s.V0.card := by
    have hne0 : s.V0.card ≠ 0 := by rw [hG.V0_card]; exact (List.length_pos_of_ne_nil hg0).ne'
    rcases hReady.1.2.1 with ⟨k, hk⟩
    omega
  have hlen0 : 5 ≤ s.g0.length := by rw [← hG.V0_card]; exact hV0_5
  let u0 := s.g0.head!
  let u0' := s.g0.getLast!
  have hu0_ne_u0' : u0 ≠ u0' := head!_ne_getLast!_of_nodup hG.g0_nodup (by omega)
  have hu0_V0 : u0 ∈ s.V0 := by rw [GoodData.V0, List.mem_toFinset]; exact head!_mem_of_ne_nil hg0
  have hu0'_V0 : u0' ∈ s.V0 := by rw [GoodData.V0, List.mem_toFinset]; exact getLast!_mem_of_ne_nil hg0
  have hu0_U0 : u0 ∈ s.U0 := Finset.mem_union_left _ hu0_V0
  have hu0'_U0 : u0' ∈ s.U0 := Finset.mem_union_left _ hu0'_V0
  have hu0_all : u0 ∈ s.vertsAll := Finset.mem_union_left _ (Finset.mem_union_left _ hu0_U0)
  have hu0'_all : u0' ∈ s.vertsAll := Finset.mem_union_left _ (Finset.mem_union_left _ hu0'_U0)
  have hau0 : a ≠ u0 := fun h => ha (h ▸ hu0_all)
  have hbu0 : b ≠ u0 := fun h => hb_v (h ▸ hu0_all)
  have hau0' : a ≠ u0' := fun h => ha (h ▸ hu0'_all)
  have hbu0' : b ≠ u0' := fun h => hb_v (h ▸ hu0'_all)
  have hhead : (insert s(a, b) R_H).card + B_H.card + 1 < bound := by
    have hcard := hG.card_le.2.2 hg0
    have hr : (insert s(a, b) R_H).card = R_H.card + 1 := Finset.card_insert_of_notMem hnotR_ab
    rw [hb, hce_n]; omega
  have hR1 : insert s(a, b) R_H = R_H ∪ {s(a, b)} := by rw [← Finset.union_singleton, Finset.union_comm]
  have hB0 : B_H = B_H ∪ ∅ := (Finset.union_empty B_H).symm
  have hnotR_u0a : s(u0, a) ∉ insert s(a, b) R_H := by
    rw [Sym2.eq_swap (a := u0) (b := a)]
    exact fresh_edge_notMem_R hG hR1 ha (sym2_notMem_singleton (Or.inr hbu0.symm) (Or.inl hab))
  have hnotB_u0a : s(u0, a) ∉ B_H := by
    rw [Sym2.eq_swap (a := u0) (b := a)]; exact fresh_edge_notMem_B hG hB0 ha (by simp)
  have hR0_card : s.R0.card ≤ ceil25 s.V0.card - 1 := by
    have hr := hG.r0_card
    rw [if_neg hg0, ← hG.V0_card] at hr; exact hr
  have hce_V0_2 : ceil25 (s.V0.card + 2) = ceil25 s.V0.card + 1 := by
    rcases hReady.1.2.1 with ⟨k, hk⟩; rw [hk]; simp only [ceil25]; omega
  have hce_V0_pos : 1 ≤ ceil25 s.V0.card := by
    rcases hReady.1.2.1 with ⟨k, hk⟩; rw [hk]; simp only [ceil25]; omega
  have hR0_valid : ∀ e ∈ s.R0, ¬ e.IsDiag := hG.R0_valid
  have hR_del_eq : R_H = (s.R12 ∪ s.RL) ∪ s.R0 := by
    rw [hG.R_eq, Finset.union_assoc, Finset.union_comm s.R0 (s.R12 ∪ s.RL)]
  have hB_del_eq : B_H = (s.B1 ∪ s.B2 ∪ s.BL) ∪ s.B0 := by rw [hG.B_eq]; ac_rfl
  have hdel_sub : ∀ w ∈ ({ s with g0 := [], R0 := ∅ } : GoodData).vertsAll, w ∈ s.vertsAll := by
    intro w hw
    simp only [GoodData.vertsAll, GoodData.U0, GoodData.V0, vertsOf, Finset.mem_union,
      List.toFinset_nil, Finset.biUnion_empty, Finset.empty_union] at hw
    rcases hw with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _ h
  refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hau0.symm) hnotR_u0a hnotB_u0a (by omega) ?_ ?_
  · have hR2 : insert s(u0, a) (insert s(a, b) R_H) = R_H ∪ {s(u0, a), s(a, b)} := by rw [hR1, ← Finset.union_insert]
    have hnotR_bu0' : s(b, u0') ∉ insert s(u0, a) (insert s(a, b) R_H) :=
      fresh_edge_notMem_R hG hR2 hb_v (sym2_notMem_pair (Or.inl hbu0) (Or.inl hab.symm) (Or.inl hab.symm) (Or.inr hau0'.symm))
    have hnotB_bu0' : s(b, u0') ∉ B_H := fresh_edge_notMem_B hG hB0 hb_v (by simp)
    refine Forces.forceBlue2End hbu0' hnotR_bu0' hnotB_bu0'
      (by rw [Finset.card_insert_of_notMem hnotR_u0a]; omega)
      hab hau0' hbu0.symm hu0_ne_u0' hau0
      (Finset.mem_insert_of_mem (by rw [Sym2.eq_swap (a := b) (b := a)]; exact Finset.mem_insert_self _ _))
      (by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _) ?_
    let d2' : G2Data := ⟨b :: s.g0.reverse, a, b⟩
    let R2' : Finset (Sym2 ℕ) := insert s(u0, a) (insert s(a, b) s.R0)
    have hnd2 : d2'.bluePath.Nodup := by
      refine List.nodup_cons.mpr ⟨fun hm => hb_v (by
        rw [List.mem_reverse] at hm
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hm)))),
        List.nodup_reverse.mpr hG.g0_nodup⟩
    have hlast2 : d2'.bluePath.getLast! = u0 := by
      simp only [d2']
      rw [getLast!_eq_getLast (List.cons_ne_nil _ _), List.getLast_cons (List.reverse_ne_nil_iff.mpr hg0),
        ← getLast!_eq_getLast (List.reverse_ne_nil_iff.mpr hg0)]
      exact reverse_getLast!_eq_head! hg0
    have hu2_2 : d2'.u2 ∉ d2'.bluePath := by
      simp only [d2', List.mem_cons, List.mem_reverse]
      rintro (rfl | hm)
      · exact hab rfl
      · exact ha (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hm))))
    have hR2'_valid : ∀ e ∈ R2', ¬ e.IsDiag := fun e he => by
      simp only [R2', Finset.mem_insert] at he
      rcases he with rfl | rfl | he
      · exact Sym2.mk_isDiag_iff.not.mpr hau0.symm
      · exact Sym2.mk_isDiag_iff.not.mpr hab
      · exact hR0_valid e he
    have hR2'_card : R2'.card ≤ ceil25 (d2'.bluePath.length + 1) := by
      have h1 : R2'.card ≤ s.R0.card + 2 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
      have hlen_eq : d2'.bluePath.length + 1 = s.V0.card + 2 := by
        simp only [d2', List.length_cons, List.length_reverse, hG.V0_card]
      rw [hlen_eq, hce_V0_2]; omega
    have hdisj2 : Disjoint { s with g0 := [], R0 := ∅ }.vertsAll (insert d2'.u2 d2'.bluePath.toFinset ∪ vertsOf R2') := by
      refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
      · rw [Finset.disjoint_left]; intro w hw hm
        simp only [d2', Finset.mem_insert, List.mem_toFinset, List.mem_cons, List.mem_reverse] at hm
        rcases hm with rfl | rfl | hm
        · exact ha (hdel_sub _ hw)
        · exact hb_v (hdel_sub _ hw)
        · exact Finset.disjoint_left.mp hdisj_del hw (Finset.mem_union_left _ (List.mem_toFinset.mpr hm))
      · rw [Finset.disjoint_left]; intro w hw hm
        rw [vertsOf, Finset.mem_biUnion] at hm
        rcases hm with ⟨e, he, hwe⟩
        have hwe' := Sym2.mem_toFinset.mp hwe
        simp only [R2', Finset.mem_insert] at he
        rcases he with rfl | rfl | he
        · rcases Sym2.mem_iff.mp hwe' with rfl | rfl
          · exact Finset.disjoint_left.mp hdisj_del hw hu0_U0
          · exact ha (hdel_sub _ hw)
        · rcases Sym2.mem_iff.mp hwe' with rfl | rfl
          · exact ha (hdel_sub _ hw)
          · exact hb_v (hdel_sub _ hw)
        · exact Finset.disjoint_left.mp hdisj_del hw (Finset.mem_union_right _ (mem_vertsOf he hwe'))
    have hR2_eq : insert s(u0, a) (insert s(a, b) R_H) = (s.R12 ∪ s.RL) ∪ R2' := by
      rw [hR_del_eq, ← Finset.union_insert, ← Finset.union_insert]
    have hB2_eq : insert s(b, u0') B_H = (s.B1 ∪ s.B2 ∪ s.BL) ∪ pathEdges d2'.bluePath := by
      have hpe : pathEdges d2'.bluePath = insert s(b, u0') s.B0 := by
        simp only [d2']
        rw [← List.singleton_append, pathEdges_append_bang (by simp) (List.reverse_ne_nil_iff.mpr hg0)]
        rw [reverse_head!_eq_getLast! hg0, pathEdges_reverse]
        simp only [pathEdges, Finset.empty_union, GoodData.B0]
        rfl
      rw [hB_del_eq, hpe, Finset.union_insert]
    have hV0c := hG.V0_card
    refine (glue_simple2 hb (insert s(u0, a) (insert s(a, b) R_H)) (insert s(b, u0') B_H)
      (s.R12 ∪ s.RL) (s.B1 ∪ s.B2 ∪ s.BL) { s with g0 := [], R0 := ∅ } d2' R2'
      hVG_del (by simp [d2']; omega) hnd2 hu2_2 (by rw [hlast2]; exact hbu0) hab.symm
      (by rw [hlast2]; exact Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      hR2'_valid hR2'_card hdisj2 hR2_eq hB2_eq
      (by simp only [d2', List.length_cons, List.length_reverse]; omega)).bind
      (fun R' B' ⟨s', hs', hess', hnone, hsome⟩ => ?_)
    have hs3' : Stage3Ready s' := by
      cases hg2s : s.g2 with
      | none =>
        rcases hnone hg2s with ⟨_, _, _, hg2'⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d2', hg2', rfl⟩)))
      | some _ => exact Or.inr (Or.inl (hsome (by simp [hg2s])))
    exact stage3_of_good hb hn R' B' s' hs'
      (by simp only [d2', List.length_cons, List.length_reverse] at hess'; omega) hs3'
  · have hB1 : insert s(u0, a) B_H = B_H ∪ {s(u0, a)} := by rw [← Finset.union_singleton, Finset.union_comm]
    have hnotR_u0'b : s(u0', b) ∉ insert s(a, b) R_H := by
      rw [Sym2.eq_swap (a := u0') (b := b)]
      exact fresh_edge_notMem_R hG hR1 hb_v (sym2_notMem_singleton (Or.inl hab.symm) (Or.inr hau0'.symm))
    have hnotB_u0'b : s(u0', b) ∉ insert s(u0, a) B_H := by
      rw [Sym2.eq_swap (a := u0') (b := b)]
      exact fresh_edge_notMem_B hG hB1 hb_v (sym2_notMem_singleton (Or.inl hbu0) (Or.inl hab.symm))
    refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hbu0'.symm) hnotR_u0'b hnotB_u0'b
      (by rw [Finset.card_insert_of_notMem hnotB_u0a]; omega) ?_ ?_
    · let d2' : G2Data := ⟨a :: s.g0, b, a⟩
      let R2' : Finset (Sym2 ℕ) := insert s(u0', b) (insert s(a, b) s.R0)
      have hnd2 : d2'.bluePath.Nodup := List.nodup_cons.mpr ⟨fun hm =>
        ha (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hm)))),
        hG.g0_nodup⟩
      have hlast2 : d2'.bluePath.getLast! = u0' := by
        simp only [d2']
        rw [getLast!_eq_getLast (List.cons_ne_nil _ _), List.getLast_cons hg0, ← getLast!_eq_getLast hg0]
      have hu2_2 : d2'.u2 ∉ d2'.bluePath := by
        simp only [d2', List.mem_cons]
        rintro (rfl | hm)
        · exact hab.symm rfl
        · exact hb_v (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hm))))
      have hR2'_valid : ∀ e ∈ R2', ¬ e.IsDiag := fun e he => by
        simp only [R2', Finset.mem_insert] at he
        rcases he with rfl | rfl | he
        · exact Sym2.mk_isDiag_iff.not.mpr hbu0'.symm
        · exact Sym2.mk_isDiag_iff.not.mpr hab
        · exact hR0_valid e he
      have hR2'_card : R2'.card ≤ ceil25 (d2'.bluePath.length + 1) := by
        have h1 : R2'.card ≤ s.R0.card + 2 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
        have hlen_eq : d2'.bluePath.length + 1 = s.V0.card + 2 := by
          simp only [d2', List.length_cons, hG.V0_card]
        rw [hlen_eq, hce_V0_2]; omega
      have hdisj2 : Disjoint { s with g0 := [], R0 := ∅ }.vertsAll (insert d2'.u2 d2'.bluePath.toFinset ∪ vertsOf R2') := by
        refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
        · rw [Finset.disjoint_left]; intro w hw hm
          simp only [d2', Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hm
          rcases hm with rfl | rfl | hm
          · exact hb_v (hdel_sub _ hw)
          · exact ha (hdel_sub _ hw)
          · exact Finset.disjoint_left.mp hdisj_del hw (Finset.mem_union_left _ (List.mem_toFinset.mpr hm))
        · rw [Finset.disjoint_left]; intro w hw hm
          rw [vertsOf, Finset.mem_biUnion] at hm
          rcases hm with ⟨e, he, hwe⟩
          have hwe' := Sym2.mem_toFinset.mp hwe
          simp only [R2', Finset.mem_insert] at he
          rcases he with rfl | rfl | he
          · rcases Sym2.mem_iff.mp hwe' with rfl | rfl
            · exact Finset.disjoint_left.mp hdisj_del hw hu0'_U0
            · exact hb_v (hdel_sub _ hw)
          · rcases Sym2.mem_iff.mp hwe' with rfl | rfl
            · exact ha (hdel_sub _ hw)
            · exact hb_v (hdel_sub _ hw)
          · exact Finset.disjoint_left.mp hdisj_del hw (Finset.mem_union_right _ (mem_vertsOf he hwe'))
      have hR2_eq : insert s(u0', b) (insert s(a, b) R_H) = (s.R12 ∪ s.RL) ∪ R2' := by
        rw [hR_del_eq, ← Finset.union_insert, ← Finset.union_insert]
      have hB2_eq : insert s(u0, a) B_H = (s.B1 ∪ s.B2 ∪ s.BL) ∪ pathEdges d2'.bluePath := by
        have hpe : pathEdges d2'.bluePath = insert s(u0, a) s.B0 := by
          simp only [d2']
          rw [← List.singleton_append, pathEdges_append_bang (by simp) hg0]
          simp only [pathEdges, Finset.empty_union, GoodData.B0, u0]
          rw [show ([a] : List ℕ).getLast! = a from rfl, Sym2.eq_swap (a := a) (b := s.g0.head!)]
        rw [hB_del_eq, hpe, Finset.union_insert]
      have hV0c := hG.V0_card
      refine (glue_simple2 hb (insert s(u0', b) (insert s(a, b) R_H)) (insert s(u0, a) B_H)
        (s.R12 ∪ s.RL) (s.B1 ∪ s.B2 ∪ s.BL) { s with g0 := [], R0 := ∅ } d2' R2'
        hVG_del (by simp [d2']; omega) hnd2 hu2_2 (by rw [hlast2]; exact hau0') hab
        (by rw [hlast2]; exact Finset.mem_insert_self _ _)
        (by rw [Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        hR2'_valid hR2'_card hdisj2 hR2_eq hB2_eq
        (by simp only [d2', List.length_cons]; omega)).bind
        (fun R' B' ⟨s', hs', hess', hnone, hsome⟩ => ?_)
      have hs3' : Stage3Ready s' := by
        cases hg2s : s.g2 with
        | none =>
          rcases hnone hg2s with ⟨_, _, _, hg2'⟩
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d2', hg2', rfl⟩)))
        | some _ => exact Or.inr (Or.inl (hsome (by simp [hg2s])))
      exact stage3_of_good hb hn R' B' s' hs'
        (by simp only [d2', List.length_cons] at hess'; omega) hs3'
    · let d1' : G1Data := ⟨a :: s.g0 ++ [b], b, a⟩
      let R1' : Finset (Sym2 ℕ) := insert s(a, b) s.R0
      have hnd1 : d1'.verts.Nodup := by
        have hnd_mid : (a :: s.g0).Nodup := List.nodup_cons.mpr ⟨fun hm =>
          ha (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hm)))),
          hG.g0_nodup⟩
        refine List.nodup_append.mpr ⟨hnd_mid, List.nodup_singleton b, ?_⟩
        intro z hz1 z' hz2 heq; subst heq
        simp only [List.mem_singleton] at hz2; subst hz2
        simp only [List.mem_cons] at hz1
        rcases hz1 with rfl | hm
        · exact hab rfl
        · exact hb_v (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hm))))
      have hhead1 : d1'.verts.head! = a := rfl
      have hlast1 : d1'.verts.getLast! = b := by
        simp only [d1']
        rw [append_getLast! (List.cons_ne_nil _ _)]
        rfl
      have hR1'_valid : ∀ e ∈ R1', ¬ e.IsDiag := fun e he => by
        simp only [R1', Finset.mem_insert] at he
        rcases he with rfl | he
        · exact Sym2.mk_isDiag_iff.not.mpr hab
        · exact hR0_valid e he
      have hR1'_card : R1'.card ≤ ceil25 d1'.verts.length := by
        have h1 : R1'.card ≤ s.R0.card + 1 := Finset.card_insert_le s(a, b) s.R0
        have hlen_eq : d1'.verts.length = s.V0.card + 2 := by
          simp only [d1', List.length_append, List.length_cons, List.length_nil, hG.V0_card]
        rw [hlen_eq, hce_V0_2]; omega
      have hdisj1 : Disjoint { s with g0 := [], R0 := ∅ }.vertsAll (d1'.verts.toFinset ∪ vertsOf R1') := by
        refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
        · rw [Finset.disjoint_left]; intro w hw hm
          simp only [d1', List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with (rfl | hm) | rfl
          · exact ha (hdel_sub _ hw)
          · exact Finset.disjoint_left.mp hdisj_del hw (Finset.mem_union_left _ (List.mem_toFinset.mpr hm))
          · exact hb_v (hdel_sub _ hw)
        · rw [Finset.disjoint_left]; intro w hw hm
          rw [vertsOf, Finset.mem_biUnion] at hm
          rcases hm with ⟨e, he, hwe⟩
          have hwe' := Sym2.mem_toFinset.mp hwe
          simp only [R1', Finset.mem_insert] at he
          rcases he with rfl | he
          · rcases Sym2.mem_iff.mp hwe' with rfl | rfl
            · exact ha (hdel_sub _ hw)
            · exact hb_v (hdel_sub _ hw)
          · exact Finset.disjoint_left.mp hdisj_del hw (Finset.mem_union_right _ (mem_vertsOf he hwe'))
      have hR1_eq : insert s(a, b) R_H = (s.R12 ∪ s.RL) ∪ R1' := by
        rw [hR_del_eq, ← Finset.union_insert]
      have hB1_eq : insert s(u0', b) (insert s(u0, a) B_H) = (s.B1 ∪ s.B2 ∪ s.BL) ∪ pathEdges d1'.verts := by
        have hpe : pathEdges d1'.verts = insert s(u0', b) (insert s(u0, a) s.B0) := by
          simp only [d1']
          rw [pathEdges_append_bang (by simp) (by simp)]
          have hl_mid : (a :: s.g0).getLast! = u0' := by
            rw [getLast!_eq_getLast (List.cons_ne_nil _ _), List.getLast_cons hg0, ← getLast!_eq_getLast hg0]
          rw [hl_mid, show ([b] : List ℕ).head! = b from rfl]
          rw [← List.singleton_append, pathEdges_append_bang (by simp) hg0]
          simp only [pathEdges, Finset.empty_union, Finset.union_empty, GoodData.B0, u0]
          rw [show ([a] : List ℕ).getLast! = a from rfl, Sym2.eq_swap (a := a) (b := s.g0.head!)]
        rw [hB_del_eq, hpe, Finset.union_insert, Finset.union_insert]
      have hV0c := hG.V0_card
      refine (glue_simple1 hb (insert s(a, b) R_H) (insert s(u0', b) (insert s(u0, a) B_H))
        (s.R12 ∪ s.RL) (s.B1 ∪ s.B2 ∪ s.BL) { s with g0 := [], R0 := ∅ } d1' R1'
        hVG_del (by simp [d1']) hnd1 (by simp [d1'])
        (by rw [hhead1]; exact hab.symm) (by rw [hlast1]; exact hab)
        (by rw [hhead1]; exact Finset.mem_insert_self _ _)
        (by rw [hlast1, Sym2.eq_swap]; exact Finset.mem_insert_self _ _)
        hR1'_valid hR1'_card hdisj1 hR1_eq hB1_eq
        (by simp only [d1', List.length_append, List.length_cons, List.length_nil]; omega)).bind
        (fun R' B' ⟨s', hs', hess', hg1⟩ => ?_)
      exact stage3_of_good hb hn R' B' s' hs'
        (by simp only [d1', List.length_append, List.length_cons, List.length_nil] at hess'; omega)
        (Or.inr (Or.inl hg1))

private lemma stage2_r2_exc_g1 {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) (hn : 5 ≤ n)
    {R_H B_H : Finset (Sym2 ℕ)} {s : GoodData} {a b : ℕ}
    (hReady : IsVeryGoodAndReady R_H B_H s) (h5_m : 5 ∣ s.ess) (hm10 : 10 ≤ s.ess) (hess : s.ess + 2 = n)
    (ha : a ∉ s.vertsAll) (hb_v : b ∉ s.vertsAll) (hab : a ≠ b)
    (hnotR_ab : s(a, b) ∉ R_H) (hnotB_ab : s(a, b) ∉ B_H)
    (hg0 : s.g0 = []) {d1 : G1Data} (hg1 : s.g1 = some d1) :
    Forces n bound (fun _ B' => HasPath (edgeFinsetToGraph B') n) (insert s(a, b) R_H) B_H := by
  have hG := hReady.1.1
  have hce_n : ceil25 n = ceil25 s.ess + 1 := by
    rcases h5_m with ⟨k, hk⟩
    rw [← hess, hk]; simp only [ceil25]; omega
  have hV0_empty : s.V0 = ∅ := by simp [GoodData.V0, hg0]
  have hR0_empty : s.R0 = ∅ := by have hr := hG.r0_card; rw [if_pos hg0] at hr; exact hr
  have hB0_empty : s.B0 = ∅ := by simp [GoodData.B0, hg0, pathEdges]
  rcases hG.g1_inv d1 hg1 with ⟨hne1, hnd1, hr1, hr2, hm1, hm2⟩
  let v1 := d1.verts.head!
  let v2 := d1.verts.getLast!
  have hv1_V1 : v1 ∈ s.V1 := by simp only [GoodData.V1, hg1, Option.elim_some, List.mem_toFinset]; exact head!_mem_of_ne_nil hne1
  have hv2_V1 : v2 ∈ s.V1 := by simp only [GoodData.V1, hg1, Option.elim_some, List.mem_toFinset]; exact getLast!_mem_of_ne_nil hne1
  have hv1_all : v1 ∈ s.vertsAll := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv1_V1)))
  have hv2_all : v2 ∈ s.vertsAll := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv2_V1)))
  have hr1_all : d1.r1 ∈ s.vertsAll := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ (mem_vertsOf hm1 (Sym2.mem_mk_right _ _))))
  have hr2_all : d1.r2 ∈ s.vertsAll := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ (mem_vertsOf hm2 (Sym2.mem_mk_right _ _))))
  have hv1a : v1 ≠ a := fun h => ha (h ▸ hv1_all)
  have hv2b : v2 ≠ b := fun h => hb_v (h ▸ hv2_all)
  have hr1a : d1.r1 ≠ a := fun h => ha (h ▸ hr1_all)
  have hr2b : d1.r2 ≠ b := fun h => hb_v (h ▸ hr2_all)
  have hba_v1 : b ≠ v1 := fun h => hb_v (h ▸ hv1_all)
  have hab_v2 : a ≠ v2 := fun h => ha (h ▸ hv2_all)
  have hr1b : d1.r1 ≠ b := fun h => hb_v (h ▸ hr1_all)
  have hr2a : d1.r2 ≠ a := fun h => ha (h ▸ hr2_all)
  have hcard_le1 := hG.card_le.2.1 (Nat.le_trans (by decide : 1 ≤ 10) hm10)
  have hr_ins : (insert s(a, b) R_H).card = R_H.card + 1 := Finset.card_insert_of_notMem hnotR_ab
  have hhead : (insert s(a, b) R_H).card + B_H.card + 1 < bound := by rw [hb, hce_n]; omega
  have hR1 : insert s(a, b) R_H = R_H ∪ {s(a, b)} := by rw [← Finset.union_singleton, Finset.union_comm]
  have hB0 : B_H = B_H ∪ ∅ := (Finset.union_empty B_H).symm
  have hnotR_v1a : s(v1, a) ∉ insert s(a, b) R_H := by
    rw [Sym2.eq_swap (a := v1) (b := a)]
    exact fresh_edge_notMem_R hG hR1 ha (sym2_notMem_singleton (Or.inr hba_v1.symm) (Or.inl hab))
  have hnotB_v1a : s(v1, a) ∉ B_H := by
    rw [Sym2.eq_swap (a := v1) (b := a)]; exact fresh_edge_notMem_B hG hB0 ha (by simp)
  refine Forces.forceBlue1Ends hv1a hnotR_v1a hnotB_v1a (by omega)
    hr1 hr1a hba_v1 hab.symm hr1b
    (Finset.mem_insert_of_mem (by rw [hG.R_eq, Sym2.eq_swap]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hm1)))
    (by rw [Sym2.eq_swap (a := a) (b := b)]; exact Finset.mem_insert_self _ _) ?_
  have hB1 : insert s(v1, a) B_H = B_H ∪ {s(v1, a)} := by rw [← Finset.union_singleton, Finset.union_comm]
  have hnotR_v2b : s(v2, b) ∉ insert s(a, b) R_H := by
    rw [Sym2.eq_swap (a := v2) (b := b)]
    exact fresh_edge_notMem_R hG hR1 hb_v (sym2_notMem_singleton (Or.inl hab.symm) (Or.inr hab_v2.symm))
  have hnotB_v2b : s(v2, b) ∉ insert s(v1, a) B_H := by
    rw [Sym2.eq_swap (a := v2) (b := b)]
    exact fresh_edge_notMem_B hG hB1 hb_v (sym2_notMem_singleton (Or.inl hba_v1) (Or.inl hab.symm))
  refine Forces.forceBlue1Ends hv2b hnotR_v2b hnotB_v2b
    (by rw [Finset.card_insert_of_notMem hnotB_v1a]; omega)
    hr2 hr2b hab_v2 hab hr2a
    (Finset.mem_insert_of_mem (by rw [hG.R_eq, Sym2.eq_swap]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hm2)))
    (by rw [Sym2.eq_swap (a := b) (b := a)]; exact Finset.mem_insert_self _ _) ?_
  let d1' : G1Data := ⟨a :: d1.verts ++ [b], b, a⟩
  let s' : GoodData := { s with g1 := some d1', R12 := insert s(a, b) s.R12 }
  have hnd1' : d1'.verts.Nodup := by
    have hnd_mid : (a :: d1.verts).Nodup := List.nodup_cons.mpr ⟨fun hm =>
      ha (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (by simp only [GoodData.V1, hg1, Option.elim_some, List.mem_toFinset]; exact hm))))), hnd1⟩
    refine List.nodup_append.mpr ⟨hnd_mid, List.nodup_singleton b, ?_⟩
    intro z hz1 z' hz2 heq; subst heq
    simp only [List.mem_singleton] at hz2; subst hz2
    simp only [List.mem_cons] at hz1
    rcases hz1 with rfl | hm
    · exact hab rfl
    · exact hb_v (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (by simp only [GoodData.V1, hg1, Option.elim_some, List.mem_toFinset]; exact hm)))))
  have hV1'_eq : s'.V1 = insert a (insert b s.V1) := by
    simp only [s', d1', GoodData.V1, hg1, Option.elim_some, List.toFinset_append, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq, Finset.union_singleton]
    exact Finset.insert_comm _ _ _
  have hU12'_eq : s'.U12 = insert a (insert b s.U12) := by
    rw [GoodData.U12, GoodData.U12, hV1'_eq]
    dsimp only [s']
    rw [vertsOf_insert]
    ext z; simp only [Finset.mem_union, Finset.mem_insert, Sym2.mem_toFinset, Sym2.mem_iff]
    constructor
    · rintro (((rfl | rfl | h) | h) | ((rfl | rfl) | h))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr h))
    · rintro (rfl | rfl | ((h | h) | h))
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  have hB1'_eq : pathEdges d1'.verts = insert s(v2, b) (insert s(v1, a) (pathEdges d1.verts)) := by
    simp only [d1']
    rw [pathEdges_append_bang (by simp) (by simp)]
    have hl_mid : (a :: d1.verts).getLast! = v2 := by
      rw [getLast!_eq_getLast (List.cons_ne_nil _ _), List.getLast_cons hne1, ← getLast!_eq_getLast hne1]
    rw [hl_mid, show ([b] : List ℕ).head! = b from rfl]
    rw [← List.singleton_append, pathEdges_append_bang (by simp) hne1]
    simp only [pathEdges, Finset.empty_union, Finset.union_empty, v1]
    rw [show ([a] : List ℕ).getLast! = a from rfl, Sym2.eq_swap (a := a) (b := d1.verts.head!)]
  have hdisj_ab_V1 : a ∉ s.V1 ∧ b ∉ s.V1 :=
    ⟨fun h => ha (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))),
     fun h => hb_v (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))))⟩
  have hV1'_card : s'.V1.card = s.V1.card + 2 := by
    rw [hV1'_eq, Finset.card_insert_of_notMem (by simp [hab, hdisj_ab_V1.1]),
      Finset.card_insert_of_notMem hdisj_ab_V1.2]
  have hs' : GoodInv (insert s(a, b) R_H) (insert s(v2, b) (insert s(v1, a) B_H)) s' :=
    { g0_nodup := hG.g0_nodup
      g1_inv := fun d heq => by
        simp only [s', Option.some.injEq] at heq; subst heq
        refine ⟨by simp [d1'], hnd1', hab.symm, ?_, Finset.mem_insert_self _ _, ?_⟩
        · rw [show d1'.verts.getLast! = b from by simp only [d1']; rw [append_getLast! (List.cons_ne_nil _ _)]; rfl]; exact hab
        · rw [show d1'.verts.getLast! = b from by simp only [d1']; rw [append_getLast! (List.cons_ne_nil _ _)]; rfl, Sym2.eq_swap]
          exact Finset.mem_insert_self _ _
      g2_inv := fun d2 hd2 => let h := hG.g2_inv d2 hd2
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
          Finset.mem_insert_of_mem h.2.2.2.2.2.1, Finset.mem_insert_of_mem h.2.2.2.2.2.2⟩
      limb_inv := hG.limb_inv
      no_singleton_g1 := fun _ d heq => by
        simp only [s', Option.some.injEq] at heq; subst heq
        simp only [d1', List.length_append, List.length_cons, List.length_nil]; omega
      g12_disj := fun d1_ heq1 d2 heq2 => by
        simp only [s', Option.some.injEq] at heq1; subst heq1
        have heq2' : s.g2 = some d2 := heq2
        have hd2 := hG.g2_inv d2 heq2'
        have hlast_all : d2.bluePath.getLast! ∈ s.vertsAll :=
          Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (by simp only [GoodData.V2, heq2', Option.elim_some]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (getLast!_mem_of_ne_nil (by have := hd2.1; exact List.ne_nil_of_length_pos (by omega))))))))
        have hu2_all : d2.u2 ∈ s.vertsAll :=
          Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (by simp only [GoodData.V2, heq2', Option.elim_some]; exact Finset.mem_insert_self _ _))))
        have ha_last : a ≠ d2.bluePath.getLast! := fun h => ha (h ▸ hlast_all)
        have ha_u2 : a ≠ d2.u2 := fun h => ha (h ▸ hu2_all)
        have hb_last : b ≠ d2.bluePath.getLast! := fun h => hb_v (h ▸ hlast_all)
        have hb_u2 : b ≠ d2.u2 := fun h => hb_v (h ▸ hu2_all)
        have hR12_sub : ∀ e ∈ s.R12, ∀ v ∈ e, v ∈ s.vertsAll := fun e he v hv =>
          Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ (mem_vertsOf he hv)))
        have hnot_s : ∀ v, v ∈ s.vertsAll → s(a, v) ∉ s.R12 ∧ s(b, v) ∉ s.R12 := fun v _ =>
          ⟨fun hm => ha (hR12_sub _ hm a (Sym2.mem_mk_left _ _)),
           fun hm => hb_v (hR12_sub _ hm b (Sym2.mem_mk_left _ _))⟩
        rw [show d1'.verts.head! = a from rfl,
          show d1'.verts.getLast! = b from by simp only [d1']; rw [append_getLast! (List.cons_ne_nil _ _)]; rfl]
        simp only [s', Finset.mem_insert]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro (h | hm)
          · exact sym2_notMem_singleton (Or.inr hb_last.symm) (Or.inl hab) (Finset.mem_singleton.mpr h)
          · exact (hnot_s _ hlast_all).1 hm
        · rintro (h | hm)
          · exact sym2_notMem_singleton (Or.inr hb_u2.symm) (Or.inl hab) (Finset.mem_singleton.mpr h)
          · exact (hnot_s _ hu2_all).1 hm
        · rintro (h | hm)
          · exact sym2_notMem_singleton (Or.inl hab.symm) (Or.inr ha_last.symm) (Finset.mem_singleton.mpr h)
          · exact (hnot_s _ hlast_all).2 hm
        · rintro (h | hm)
          · exact sym2_notMem_singleton (Or.inl hab.symm) (Or.inr ha_u2.symm) (Finset.mem_singleton.mpr h)
          · exact (hnot_s _ hu2_all).2 hm
      disj_0_12 := by simp only [s', GoodData.U0, GoodData.V0, hg0, hR0_empty, List.toFinset_nil, vertsOf, Finset.biUnion_empty, Finset.union_self, Finset.disjoint_empty_left]
      disj_0_L := hG.disj_0_L
      disj_12_L := by
        rw [hU12'_eq]
        refine Finset.disjoint_insert_left.mpr ⟨fun h => ha (Finset.mem_union_right _ h),
          Finset.disjoint_insert_left.mpr ⟨fun h => hb_v (Finset.mem_union_right _ h), hG.disj_12_L⟩⟩
      disj_V1_V2 := by
        rw [hV1'_eq]
        refine Finset.disjoint_insert_left.mpr ⟨fun h => ha (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))),
          Finset.disjoint_insert_left.mpr ⟨fun h => hb_v (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))), hG.disj_V1_V2⟩⟩
      R0_valid := hG.R0_valid
      R12_valid := fun e he => by
        simp only [s', Finset.mem_insert] at he
        rcases he with rfl | he
        · exact Sym2.mk_isDiag_iff.not.mpr hab
        · exact hG.R12_valid e he
      R_eq := by
        simp only [s', GoodData.RL]
        rw [hG.R_eq, hR0_empty, Finset.empty_union, Finset.empty_union, Finset.insert_union]
        simp only [GoodData.RL]
      B_eq := by
        simp only [s', GoodData.B1, Option.elim_some, GoodData.B2, GoodData.BL, GoodData.B0, hg0,
          pathEdges, Finset.empty_union]
        rw [hB1'_eq, hG.B_eq, hB0_empty, Finset.empty_union]
        simp only [GoodData.B1, hg1, Option.elim_some, GoodData.B2, GoodData.BL]
        rw [Finset.insert_union, Finset.insert_union, Finset.insert_union, Finset.insert_union]
      r0_card := hG.r0_card
      r12_card := by
        have hce_12 : ceil25 (s.V1.card + 2 + s.V2.card) = ceil25 (s.V1.card + s.V2.card) + 1 := by
          rcases hReady.1.2.2 with ⟨k, hk⟩
          have : s.V1.card + 2 + s.V2.card = 5 * k + 2 := by omega
          rw [this, hk]; simp only [ceil25]; omega
        change (insert s(a, b) s.R12).card ≤ ceil25 (s'.V1.card + s.V2.card)
        rw [hV1'_card, show s.V1.card + 2 + s.V2.card = s.V1.card + 2 + s.V2.card from rfl, hce_12]
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hG.r12_card)
      div_cond := Or.inl (by simp [s', GoodData.V0, hg0]) }
  have hess' : s'.ess = n := by
    simp only [GoodData.ess] at hess ⊢
    change s.V0.card + s'.V1.card + s.V2.card + s.VL.card = n
    omega
  exact stage3_of_good hb hn _ _ s' hs' hess' (Or.inr (Or.inl rfl))

private lemma stage2_r2_exc_g2_limb {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) (_ : 5 ≤ n)
    {R_H B_H : Finset (Sym2 ℕ)} {s : GoodData} {a b : ℕ}
    (hReady : IsVeryGoodAndReady R_H B_H s) (h5_m : 5 ∣ s.ess) (hm10 : 10 ≤ s.ess) (hess : s.ess + 2 = n)
    (ha : a ∉ s.vertsAll) (hb_v : b ∉ s.vertsAll) (hab : a ≠ b)
    (hnotR_ab : s(a, b) ∉ R_H) (hnotB_ab : s(a, b) ∉ B_H)
    (hg0 : s.g0 = []) (hg1 : s.g1 = none) :
    Forces n bound (fun _ B' => HasPath (edgeFinsetToGraph B') n) (insert s(a, b) R_H) B_H := by
  have hG := hReady.1.1
  have hce_n : ceil25 n = ceil25 s.ess + 1 := by
    rcases h5_m with ⟨k, hk⟩
    rw [← hess, hk]; simp only [ceil25]; omega
  have hV0_empty : s.V0 = ∅ := by simp [GoodData.V0, hg0]
  have hR0_empty : s.R0 = ∅ := by have hr := hG.r0_card; rw [if_pos hg0] at hr; exact hr
  have hB0_empty : s.B0 = ∅ := by simp [GoodData.B0, hg0, pathEdges]
  have hV1_empty : s.V1 = ∅ := by simp [GoodData.V1, hg1]
  have hB1_empty : s.B1 = ∅ := by simp [GoodData.B1, hg1]
  rcases hReady.2 hm10 with hg0' | hg1' | hl'
  · exact absurd hg0 hg0'
  · simp [hg1] at hg1'
  · cases hl : s.limb with
    | none => simp [hl] at hl'
    | some x =>
      have hVL5 : s.VL.card = 5 := by rw [hG.VL_card, hl]; rfl
      have hess_V2 : s.V2.card + 5 = s.ess := by
        simp only [GoodData.ess, hV0_empty, hV1_empty, hVL5, Finset.card_empty, zero_add] at hess ⊢
      cases hg2 : s.g2 with
      | none =>
        have hV20 : s.V2 = ∅ := by simp [GoodData.V2, hg2]
        rw [hV20, Finset.card_empty] at hess_V2; omega
      | some d2 =>
        rcases hG.g2_inv d2 hg2 with ⟨hlen2, hnd2, hu2_2, hz1, hz2, hm1, hm2⟩
        have hce_ess_ge : 4 ≤ ceil25 s.ess := by
          rcases h5_m with ⟨k, hk⟩; rw [hk] at hm10 ⊢; simp only [ceil25]; omega
        have hR_H_le : R_H.card ≤ ceil25 s.ess - 1 := by
          have hsub : R_H.card ≤ s.R0.card + s.R12.card + s.RL.card := by
            rw [hG.R_eq]
            exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
          have hr0c : s.R0.card = 0 := by rw [hR0_empty, Finset.card_empty]
          have hr12c : s.R12.card ≤ ceil25 s.V2.card := by
            have := hG.r12_card; rwa [hV1_empty, Finset.card_empty, zero_add] at this
          have hrlc : s.RL.card ≤ 1 := by simp [GoodData.RL, hl]
          have hce_add : ceil25 (s.V2.card + 5) = ceil25 s.V2.card + 2 := by
            rw [ceil25_add_of_dvd (Or.inr (by decide)), ceil25_five]
          rw [hess_V2] at hce_add
          omega
        have hB_H_le : B_H.card ≤ s.ess - 4 := by
          have hB := hG.B_card_le
          rw [hV0_empty, hV1_empty, hl] at hB
          simp only [Finset.card_empty, Option.elim_some] at hB
          omega
        have hr_ins : (insert s(a, b) R_H).card = R_H.card + 1 := Finset.card_insert_of_notMem hnotR_ab
        have hhead : (insert s(a, b) R_H).card + B_H.card + 5 < bound := by
          rw [hb, hce_n]; omega
        let w2 := d2.bluePath.getLast!
        let u2 := d2.u2
        let z2 := d2.z2
        have hne2 : d2.bluePath ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hw2_V2 : w2 ∈ s.V2 := by
          simp only [GoodData.V2, hg2, Option.elim_some]
          exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (getLast!_mem_of_ne_nil hne2))
        have hu2_V2 : u2 ∈ s.V2 := by simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_self _ _
        have hz2_all : z2 ∈ s.vertsAll :=
          Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ (mem_vertsOf hm2 (Sym2.mem_mk_right _ _))))
        have hw2_all : w2 ∈ s.vertsAll :=
          Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ hw2_V2)))
        have hu2_all : u2 ∈ s.vertsAll :=
          Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ hu2_V2)))
        have hw2_mem : w2 ∈ d2.bluePath := getLast!_mem_of_ne_nil hne2
        have hw2_ne_u2 : w2 ≠ u2 := fun h => hu2_2 (by change u2 ∈ d2.bluePath; rw [← h]; exact hw2_mem)
        have hw2a : w2 ≠ a := fun h => ha (h ▸ hw2_all)
        have hw2b : w2 ≠ b := fun h => hb_v (h ▸ hw2_all)
        have hu2a : u2 ≠ a := fun h => ha (h ▸ hu2_all)
        have hu2b : u2 ≠ b := fun h => hb_v (h ▸ hu2_all)
        have hz2a : z2 ≠ a := fun h => ha (h ▸ hz2_all)
        have hz2b : z2 ≠ b := fun h => hb_v (h ▸ hz2_all)
        have hR1 : insert s(a, b) R_H = R_H ∪ {s(a, b)} := by rw [← Finset.union_singleton, Finset.union_comm]
        have hB0 : B_H = B_H ∪ ∅ := (Finset.union_empty B_H).symm
        have hnotR_w2a : s(w2, a) ∉ insert s(a, b) R_H := by
          rw [Sym2.eq_swap (a := w2) (b := a)]
          exact fresh_edge_notMem_R hG hR1 ha (sym2_notMem_singleton (Or.inr hw2b) (Or.inl hab))
        have hnotB_w2a : s(w2, a) ∉ B_H := by
          rw [Sym2.eq_swap (a := w2) (b := a)]; exact fresh_edge_notMem_B hG hB0 ha (by simp)
        refine Forces.forceBlue2End hw2a hnotR_w2a hnotB_w2a (by omega)
          hw2_ne_u2.symm hu2a hz1 hz2a hz2.symm
          (Finset.mem_insert_of_mem (by rw [hG.R_eq]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hm1)))
          (Finset.mem_insert_of_mem (by rw [hG.R_eq]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hm2))) ?_
        have hB1 : insert s(w2, a) B_H = B_H ∪ {s(w2, a)} := by rw [← Finset.union_singleton, Finset.union_comm]
        have hnotR_au2 : s(a, u2) ∉ insert s(a, b) R_H :=
          fresh_edge_notMem_R hG hR1 ha (sym2_notMem_singleton (Or.inr hu2b) (Or.inl hab))
        have hnotB_au2 : s(a, u2) ∉ insert s(w2, a) B_H :=
          fresh_edge_notMem_B hG hB1 ha (sym2_notMem_singleton (Or.inl hw2a.symm) (Or.inr hw2_ne_u2.symm))
        refine Forces.forceBlue1Ends hu2a.symm hnotR_au2 hnotB_au2
          (by rw [Finset.card_insert_of_notMem hnotB_w2a]; omega)
          hab.symm hu2b.symm hz2a hz2 hz2b.symm
          (by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (by rw [hG.R_eq]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hm2))) ?_
        have hB2 : insert s(a, u2) (insert s(w2, a) B_H) = B_H ∪ {s(a, u2), s(w2, a)} := by rw [hB1, ← Finset.union_insert]
        have hnotR_u2b : s(u2, b) ∉ insert s(a, b) R_H := by
          rw [Sym2.eq_swap (a := u2) (b := b)]
          exact fresh_edge_notMem_R hG hR1 hb_v (sym2_notMem_singleton (Or.inl hab.symm) (Or.inr hu2a))
        have hnotB_u2b : s(u2, b) ∉ insert s(a, u2) (insert s(w2, a) B_H) := by
          rw [Sym2.eq_swap (a := u2) (b := b)]
          exact fresh_edge_notMem_B hG hB2 hb_v (sym2_notMem_pair (Or.inl hab.symm) (Or.inr hu2a) (Or.inl hw2b.symm) (Or.inl hab.symm))
        refine Forces.forceBlue1Ends hu2b hnotR_u2b hnotB_u2b
          (by rw [Finset.card_insert_of_notMem hnotB_au2, Finset.card_insert_of_notMem hnotB_w2a]; omega)
          hz2 hz2b hu2a.symm hab hz2a
          (Finset.mem_insert_of_mem (by rw [hG.R_eq, Sym2.eq_swap]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hm2)))
          (by rw [Sym2.eq_swap (a := b) (b := a)]; exact Finset.mem_insert_self _ _) ?_
        let F := d2.bluePath ++ [a, u2, b]
        have hF_ne : F ≠ [] := by simp [F]
        have hF_nd : F.Nodup := by
          refine List.nodup_append.mpr ⟨hnd2, ?_, ?_⟩
          · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
              not_or, not_false_iff, and_true]
            exact ⟨⟨hu2a.symm, hab⟩, hu2b⟩
          · intro z hz1 z' hz2 heq; subst heq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz2
            have hz1_all : z ∈ s.vertsAll :=
              Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (by simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hz1)))))
            rcases hz2 with rfl | rfl | rfl
            · exact ha hz1_all
            · exact hu2_2 hz1
            · exact hb_v hz1_all
        have hF_len : F.length = s.V2.card + 2 := by
          have hV2c : s.V2.card = d2.bluePath.length + 1 := by rw [hG.V2_card, hg2]; rfl
          simp only [F, List.length_append, List.length_cons, List.length_nil]
          omega
        have hF_last : F.getLast! = b := by simp only [F]; rw [append_getLast! (by simp)]; rfl
        have hF_V : ∀ z ∈ F, z ∈ s.V2 ∨ z = a ∨ z = b := by
          intro z hz
          simp only [F, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with hz | rfl | rfl | rfl
          · exact Or.inl (by simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hz))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (by simp only [GoodData.V2, hg2, Option.elim_some]; exact Finset.mem_insert_self _ _)
          · exact Or.inr (Or.inr rfl)
        have hF_E : pathEdges F ⊆ insert s(u2, b) (insert s(a, u2) (insert s(w2, a) B_H)) := by
          have hpeF : pathEdges F = insert s(w2, a) (pathEdges d2.bluePath ∪ {s(a, u2), s(u2, b)}) := by
            simp only [F]
            rw [pathEdges_append_bang hne2 (by simp)]
            simp only [pathEdges, List.head!_cons, insert_empty_eq, w2]
          rw [hpeF]
          intro e he
          rcases Finset.mem_insert.mp he with rfl | heU
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · rcases Finset.mem_union.mp heU with he2 | he3
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (by rw [hG.B_eq]; exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (by simp only [GoodData.B2, hg2, Option.elim_some]; exact he2)))))
            · simp only [Finset.mem_insert, Finset.mem_singleton] at he3
              rcases he3 with rfl | rfl
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              · exact Finset.mem_insert_self _ _
        have hinj := hG.limb_inv x hl
        have hneL : ∀ i j : Fin 5, i ≠ j → x i ≠ x j := fun i j hij h => hij (hinj h)
        have hx_VL : ∀ i : Fin 5, x i ∈ s.VL := fun i => by
          simp only [GoodData.VL, hl, Option.elim_some]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        have hx_all : ∀ i : Fin 5, x i ∈ s.vertsAll := fun i => Finset.mem_union_right _ (hx_VL i)
        have hRL_12 : s(x 1, x 2) ∈ R_H := by
          rw [hG.R_eq]; exact Finset.mem_union_right _ (by simp [GoodData.RL, hl])
        have hBL_mem : s(x 0, x 1) ∈ B_H ∧ s(x 1, x 4) ∈ B_H ∧ s(x 2, x 3) ∈ B_H := by
          have hBL : s.BL ⊆ B_H := by rw [hG.B_eq]; exact Finset.subset_union_right
          simp only [GoodData.BL, hl, Option.elim_some] at hBL
          exact ⟨hBL (Finset.mem_insert_self _ _),
            hBL (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
            hBL (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
        have hnot_12_R : ∀ {i j : Fin 5}, (i ≠ 1 ∨ j ≠ 2) → (i ≠ 2 ∨ j ≠ 1) →
            s(x i, x j) ∉ insert s(a, b) R_H := by
          intro i j hp1 hp2 hm
          rcases Finset.mem_insert.mp hm with heq | hmH
          · rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left (x i) (x j)) with h | h <;> [exact ha (h ▸ hx_all i); exact hb_v (h ▸ hx_all i)]
          · rw [hG.R_eq] at hmH
            rcases Finset.mem_union.mp hmH with hm012 | hmL
            · rcases Finset.mem_union.mp hm012 with hm0 | hm12
              · rw [hR0_empty] at hm0; simp at hm0
              · exact Finset.disjoint_left.mp hG.disj_12_L (Finset.mem_union_right _ (mem_vertsOf hm12 (Sym2.mem_mk_left _ _))) (hx_VL i)
            · simp only [GoodData.RL, hl, Option.elim_some, Finset.mem_singleton, Sym2.eq_iff] at hmL
              rcases hmL with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rcases hp1 with h | h <;> [exact h (hinj h1); exact h (hinj h2)]
              · rcases hp2 with h | h <;> [exact h (hinj h1); exact h (hinj h2)]
        have hnot_L_B3 : ∀ {i j : Fin 5},
            (i ≠ 0 ∨ j ≠ 1) → (i ≠ 1 ∨ j ≠ 0) →
            (i ≠ 1 ∨ j ≠ 4) → (i ≠ 4 ∨ j ≠ 1) →
            (i ≠ 2 ∨ j ≠ 3) → (i ≠ 3 ∨ j ≠ 2) →
            s(x i, x j) ∉ insert s(u2, b) (insert s(a, u2) (insert s(w2, a) B_H)) := by
          intro i j hp01 hp10 hp14 hp41 hp23 hp32 hm
          simp only [Finset.mem_insert] at hm
          rcases hm with heq | heq | heq | hmH
          · rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left (x i) (x j)) with h | h
            · exact Finset.disjoint_left.mp hG.disj_12_L (Finset.mem_union_left _ (Finset.mem_union_right _ hu2_V2)) (h ▸ hx_VL i)
            · exact hb_v (h ▸ hx_all i)
          · rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left (x i) (x j)) with h | h
            · exact ha (h ▸ hx_all i)
            · exact Finset.disjoint_left.mp hG.disj_12_L (Finset.mem_union_left _ (Finset.mem_union_right _ hu2_V2)) (h ▸ hx_VL i)
          · rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left (x i) (x j)) with h | h
            · exact Finset.disjoint_left.mp hG.disj_12_L (Finset.mem_union_left _ (Finset.mem_union_right _ hw2_V2)) (h ▸ hx_VL i)
            · exact ha (h ▸ hx_all i)
          · rw [hG.B_eq] at hmH
            rcases Finset.mem_union.mp hmH with hm012 | hmL
            · rcases Finset.mem_union.mp hm012 with hm01 | hm2
              · rcases Finset.mem_union.mp hm01 with hm0 | hm1
                · rw [hB0_empty] at hm0; simp at hm0
                · rw [hB1_empty] at hm1; simp at hm1
              · have hsub2 : vertsOf s.B2 ⊆ s.V2 := by
                  simp only [GoodData.B2, hg2, Option.elim_some]
                  intro w hw; rw [vertsOf, Finset.mem_biUnion] at hw
                  rcases hw with ⟨e, he, hwe⟩
                  simp only [GoodData.V2, hg2, Option.elim_some]
                  exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (mem_pathEdges_mem he (Sym2.mem_toFinset.mp hwe)))
                exact Finset.disjoint_left.mp hG.disj_12_L
                  (Finset.mem_union_left _ (Finset.mem_union_right _ (hsub2 (mem_vertsOf hm2 (Sym2.mem_mk_left _ _)))))
                  (hx_VL i)
            · simp only [GoodData.BL, hl, Option.elim_some, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmL
              rcases hmL with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · rcases hp01 with h | h <;> [exact h (hinj h1); exact h (hinj h2)]
              · rcases hp10 with h | h <;> [exact h (hinj h1); exact h (hinj h2)]
              · rcases hp14 with h | h <;> [exact h (hinj h1); exact h (hinj h2)]
              · rcases hp41 with h | h <;> [exact h (hinj h1); exact h (hinj h2)]
              · rcases hp23 with h | h <;> [exact h (hinj h1); exact h (hinj h2)]
              · rcases hp32 with h | h <;> [exact h (hinj h1); exact h (hinj h2)]
        have hnotR_34 : s(x 3, x 4) ∉ insert s(a, b) R_H := hnot_12_R (by decide) (by decide)
        have hnotB_34 : s(x 3, x 4) ∉ insert s(u2, b) (insert s(a, u2) (insert s(w2, a) B_H)) :=
          hnot_L_B3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hb_not_VL : b ∉ s.VL := fun h => hb_v (Finset.mem_union_right _ h)
        have hnot_b_R : ∀ i : Fin 5, s(b, x i) ∉ insert s(a, b) R_H := fun i hm => by
          rcases Finset.mem_insert.mp hm with heq | hmH
          · rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_right b (x i)) with h | h
            · exact ha (h ▸ hx_all i)
            · exact hb_v (h ▸ hx_all i)
          · exact hb_not_VL (by
              rw [hG.R_eq] at hmH
              rcases Finset.mem_union.mp hmH with hm012 | hmL
              · rcases Finset.mem_union.mp hm012 with hm0 | hm12
                · rw [hR0_empty] at hm0; simp at hm0
                · exact False.elim (hb_v (Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_union_right _ (mem_vertsOf hm12 (Sym2.mem_mk_left _ _))))))
              · simp only [GoodData.RL, hl, Option.elim_some, Finset.mem_singleton] at hmL
                rcases Sym2.mem_iff.mp (hmL ▸ Sym2.mem_mk_left b (x i)) with h | h
                · exact h ▸ hx_VL 1
                · exact h ▸ hx_VL 2)
        have hnot_b_B3 : ∀ i : Fin 5, s(b, x i) ∉ insert s(u2, b) (insert s(a, u2) (insert s(w2, a) B_H)) := fun i hm => by
          simp only [Finset.mem_insert] at hm
          rcases hm with heq | heq | heq | hmH
          · rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_right b (x i)) with h | h
            · exact Finset.disjoint_left.mp hG.disj_12_L (Finset.mem_union_left _ (Finset.mem_union_right _ hu2_V2)) (h ▸ hx_VL i)
            · exact hb_v (h ▸ hx_all i)
          · rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_right b (x i)) with h | h
            · exact ha (h ▸ hx_all i)
            · exact Finset.disjoint_left.mp hG.disj_12_L (Finset.mem_union_left _ (Finset.mem_union_right _ hu2_V2)) (h ▸ hx_VL i)
          · rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left b (x i)) with h | h
            · exact hb_v (h ▸ hw2_all)
            · exact hab h.symm
          · exact hb_v (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (by rw [hG.B_eq] at hmH
                  rcases Finset.mem_union.mp hmH with hm012 | hmL
                  · rcases Finset.mem_union.mp hm012 with hm01 | hm2
                    · rcases Finset.mem_union.mp hm01 with hm0 | hm1
                      · rw [hB0_empty] at hm0; simp at hm0
                      · rw [hB1_empty] at hm1; simp at hm1
                    · simp only [GoodData.B2, hg2, Option.elim_some] at hm2
                      rw [GoodData.V2, hg2, Option.elim_some]
                      exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (mem_pathEdges_mem hm2 (Sym2.mem_mk_left _ _)))
                  · simp only [GoodData.BL, hl, Option.elim_some, Finset.mem_insert, Finset.mem_singleton] at hmL
                    exfalso; apply hb_not_VL
                    rcases hmL with h | h | h <;> rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left b (x i)) with rfl | rfl <;> exact hx_VL _)))))
        refine Forces.step (Sym2.mk_isDiag_iff.not.mpr (hneL 3 4 (by decide))) hnotR_34 hnotB_34
          (by rw [Finset.card_insert_of_notMem hnotB_u2b, Finset.card_insert_of_notMem hnotB_au2,
                  Finset.card_insert_of_notMem hnotB_w2a]; omega) ?_ ?_
        · have hnotR_42 : s(x 4, x 2) ∉ insert s(x 3, x 4) (insert s(a, b) R_H) := fun hm => by
            rcases Finset.mem_insert.mp hm with heq | hm1
            · simp only [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact absurd (hinj h1) (by decide)
              · exact absurd (hinj h2) (by decide)
            · exact hnot_12_R (by decide) (by decide) hm1
          have hnotB_42 : s(x 4, x 2) ∉ insert s(u2, b) (insert s(a, u2) (insert s(w2, a) B_H)) :=
            hnot_L_B3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          refine Forces.forceBlue1Ends (hneL 4 2 (by decide)) hnotR_42 hnotB_42
            (by rw [Finset.card_insert_of_notMem hnotR_34, Finset.card_insert_of_notMem hnotB_u2b,
                    Finset.card_insert_of_notMem hnotB_au2, Finset.card_insert_of_notMem hnotB_w2a]; omega)
            (hneL 3 4 (by decide)) (hneL 3 2 (by decide)) (hneL 1 4 (by decide)) (hneL 1 2 (by decide)) (hneL 3 1 (by decide))
            (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by rw [Sym2.eq_swap]; exact hRL_12))) ?_
          have hnotR_b3 : s(b, x 3) ∉ insert s(x 3, x 4) (insert s(a, b) R_H) := fun hm => by
            rcases Finset.mem_insert.mp hm with heq | hm1
            · rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left b (x 3)) with h | h
              · exact hb_not_VL (h ▸ hx_VL 3)
              · exact hb_not_VL (h ▸ hx_VL 4)
            · exact hnot_b_R 3 hm1
          have hnotB_b3 : s(b, x 3) ∉ insert s(x 4, x 2) (insert s(u2, b) (insert s(a, u2) (insert s(w2, a) B_H))) := fun hm => by
            rcases Finset.mem_insert.mp hm with heq | hm1
            · rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left b (x 3)) with h | h
              · exact hb_not_VL (h ▸ hx_VL 4)
              · exact hb_not_VL (h ▸ hx_VL 2)
            · exact hnot_b_B3 3 hm1
          refine Forces.forceBlue1Ends (show b ≠ x 3 from fun h => hb_not_VL (h ▸ hx_VL 3)) hnotR_b3 hnotB_b3
            (by rw [Finset.card_insert_of_notMem hnotR_34, Finset.card_insert_of_notMem hnotB_42,
                    Finset.card_insert_of_notMem hnotB_u2b, Finset.card_insert_of_notMem hnotB_au2,
                    Finset.card_insert_of_notMem hnotB_w2a]; omega)
            hab (fun h => ha (h ▸ hx_all 3)) (fun h => hb_not_VL (h ▸ hx_VL 4)) (hneL 4 3 (by decide))
            (fun h => ha (h ▸ hx_all 4))
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            (Finset.mem_insert_self _ _) ?_
          let PL : List ℕ := [x 0, x 1, x 4, x 2, x 3]
          refine Forces.winB (hasPath_of_list (F ++ PL.reverse) ?_ ?_ ?_)
          · refine List.nodup_append.mpr ⟨hF_nd, List.nodup_reverse.mpr ?_, ?_⟩
            · simp only [PL, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
                not_or, not_false_iff, and_true]
              refine ⟨⟨hneL 0 1 (by decide), hneL 0 4 (by decide), hneL 0 2 (by decide), hneL 0 3 (by decide)⟩,
                ⟨hneL 1 4 (by decide), hneL 1 2 (by decide), hneL 1 3 (by decide)⟩,
                ⟨hneL 4 2 (by decide), hneL 4 3 (by decide)⟩, hneL 2 3 (by decide)⟩
            · intro z hz1 z' hz2 heq; subst heq
              rw [List.mem_reverse] at hz2
              have hzVL : z ∈ s.VL := by
                simp only [PL, List.mem_cons, List.not_mem_nil, or_false] at hz2
                rcases hz2 with rfl | rfl | rfl | rfl | rfl <;> exact hx_VL _
              rcases hF_V z hz1 with hzV2 | rfl | rfl
              · exact Finset.disjoint_left.mp hG.disj_12_L (Finset.mem_union_left _ (Finset.mem_union_right _ hzV2)) hzVL
              · exact ha (Finset.mem_union_right _ hzVL)
              · exact hb_not_VL hzVL
          · simp only [List.length_append, List.length_reverse, hF_len, PL, List.length_cons, List.length_nil]
            omega
          · rw [pathEdges_append_bang hF_ne (by simp [PL]), hF_last]
            have hrhead : PL.reverse.head! = x 3 := rfl
            rw [hrhead, pathEdges_reverse]
            intro e he
            rcases Finset.mem_insert.mp he with rfl | heU
            · exact Finset.mem_insert_self _ _
            · rcases Finset.mem_union.mp heU with heF | heL
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hF_E heF))
              · simp only [PL, pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at heL
                rcases heL with rfl | rfl | rfl | rfl
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hBL_mem.1))))
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hBL_mem.2.1))))
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hBL_mem.2.2))))
        · have hnotR_b2 : s(b, x 2) ∉ insert s(a, b) R_H := hnot_b_R 2
          have hnotB_b2 : s(b, x 2) ∉ insert s(x 3, x 4) (insert s(u2, b) (insert s(a, u2) (insert s(w2, a) B_H))) := fun hm => by
            rcases Finset.mem_insert.mp hm with heq | hm1
            · rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left b (x 2)) with h | h
              · exact hb_not_VL (h ▸ hx_VL 3)
              · exact hb_not_VL (h ▸ hx_VL 4)
            · exact hnot_b_B3 2 hm1
          refine Forces.forceBlue1Ends (show b ≠ x 2 from fun h => hb_not_VL (h ▸ hx_VL 2)) hnotR_b2 hnotB_b2
            (by rw [Finset.card_insert_of_notMem hnotB_34, Finset.card_insert_of_notMem hnotB_u2b,
                    Finset.card_insert_of_notMem hnotB_au2, Finset.card_insert_of_notMem hnotB_w2a]; omega)
            hab (fun h => ha (h ▸ hx_all 2)) (fun h => hb_not_VL (h ▸ hx_VL 1)) (hneL 1 2 (by decide))
            (fun h => ha (h ▸ hx_all 1))
            (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem (by rw [Sym2.eq_swap]; exact hRL_12)) ?_
          let PL : List ℕ := [x 0, x 1, x 4, x 3, x 2]
          refine Forces.winB (hasPath_of_list (F ++ PL.reverse) ?_ ?_ ?_)
          · refine List.nodup_append.mpr ⟨hF_nd, List.nodup_reverse.mpr ?_, ?_⟩
            · simp only [PL, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
                not_or, not_false_iff, and_true]
              refine ⟨⟨hneL 0 1 (by decide), hneL 0 4 (by decide), hneL 0 3 (by decide), hneL 0 2 (by decide)⟩,
                ⟨hneL 1 4 (by decide), hneL 1 3 (by decide), hneL 1 2 (by decide)⟩,
                ⟨hneL 4 3 (by decide), hneL 4 2 (by decide)⟩, hneL 3 2 (by decide)⟩
            · intro z hz1 z' hz2 heq; subst heq
              rw [List.mem_reverse] at hz2
              have hzVL : z ∈ s.VL := by
                simp only [PL, List.mem_cons, List.not_mem_nil, or_false] at hz2
                rcases hz2 with rfl | rfl | rfl | rfl | rfl <;> exact hx_VL _
              rcases hF_V z hz1 with hzV2 | rfl | rfl
              · exact Finset.disjoint_left.mp hG.disj_12_L (Finset.mem_union_left _ (Finset.mem_union_right _ hzV2)) hzVL
              · exact ha (Finset.mem_union_right _ hzVL)
              · exact hb_not_VL hzVL
          · simp only [List.length_append, List.length_reverse, hF_len, PL, List.length_cons, List.length_nil]
            omega
          · rw [pathEdges_append_bang hF_ne (by simp [PL]), hF_last]
            have hrhead : PL.reverse.head! = x 2 := rfl
            rw [hrhead, pathEdges_reverse]
            intro e he
            rcases Finset.mem_insert.mp he with rfl | heU
            · exact Finset.mem_insert_self _ _
            · rcases Finset.mem_union.mp heU with heF | heL
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hF_E heF))
              · simp only [PL, pathEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at heL
                rcases heL with rfl | rfl | rfl | rfl
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hBL_mem.1))))
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hBL_mem.2.1))))
                · exact Finset.mem_insert_of_mem (by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _)
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by rw [Sym2.eq_swap]; exact hBL_mem.2.2)))))

private lemma stage2_r2_exceptional {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) (hn : 5 ≤ n)
    {R_H B_H : Finset (Sym2 ℕ)} {s : GoodData} {a b : ℕ}
    (hReady : IsVeryGoodAndReady R_H B_H s) (h5_m : 5 ∣ s.ess) (hm10 : 10 ≤ s.ess) (hess : s.ess + 2 = n)
    (ha : a ∉ s.vertsAll) (hb_v : b ∉ s.vertsAll) (hab : a ≠ b)
    (hnotR_ab : s(a, b) ∉ R_H) (hnotB_ab : s(a, b) ∉ B_H) :
    Forces n bound (fun _ B' => HasPath (edgeFinsetToGraph B') n) (insert s(a, b) R_H) B_H := by
  by_cases hg0 : s.g0 = []
  · cases hg1 : s.g1 with
    | some d1 => exact stage2_r2_exc_g1 hb hn hReady h5_m hm10 hess ha hb_v hab hnotR_ab hnotB_ab hg0 hg1
    | none => exact stage2_r2_exc_g2_limb hb hn hReady h5_m hm10 hess ha hb_v hab hnotR_ab hnotB_ab hg0 hg1
  · exact stage2_r2_exc_g0 hb hn hReady h5_m hess ha hb_v hab hnotR_ab hnotB_ab hg0

private lemma stage2_r2 {n bound : ℕ} (hb : bound = n - 1 + ceil25 n) (hn : 5 ≤ n)
    {R_H B_H : Finset (Sym2 ℕ)} {s : GoodData}
    (hReady : IsVeryGoodAndReady R_H B_H s) (h5_m : 5 ∣ s.ess) (hm10 : 10 ≤ s.ess) (hess : s.ess + 2 = n) :
    Forces n bound (fun _ B' => HasPath (edgeFinsetToGraph B') n) R_H B_H := by
  have hG := hReady.1.1
  let a := freshS s; let b := freshS s + 1
  have ha := freshS_add_notMem_vertsAll s 0
  have hb_v := freshS_add_notMem_vertsAll s 1
  have hab : a ≠ b := by simp only [a, b]; omega
  have hce_n : ceil25 n = ceil25 s.ess + 1 := by
    rcases h5_m with ⟨k, hk⟩
    rw [← hess, hk]; simp only [ceil25]; omega
  have hhead : R_H.card + B_H.card < bound := by
    have hcard := hG.card_le.2.1 (by omega)
    rw [hb, hce_n]; omega
  have hR0 : R_H = R_H ∪ ∅ := (Finset.union_empty R_H).symm
  have hB0 : B_H = B_H ∪ ∅ := (Finset.union_empty B_H).symm
  have hnotR_ab : s(a, b) ∉ R_H := fresh_edge_notMem_R hG hR0 ha (by simp)
  have hnotB_ab : s(a, b) ∉ B_H := fresh_edge_notMem_B hG hB0 ha (by simp)
  refine Forces.step (Sym2.mk_isDiag_iff.not.mpr hab) hnotR_ab hnotB_ab hhead ?_ ?_
  · exact stage2_r2_exceptional hb hn hReady h5_m hm10 hess ha hb_v hab hnotR_ab hnotB_ab
  · have hdisj : Disjoint s.vertsAll (([a, b] : List ℕ).toFinset ∪ vertsOf (∅ : Finset (Sym2 ℕ))) := by
      refine notMem_of_four_fresh ha hb_v ha ha (Finset.union_subset ?_ (fun w hw => by simp [vertsOf] at hw))
      intro w hw
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> [exact Finset.mem_insert_self _ _; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)]
    have hB_eq : insert s(a, b) B_H = B_H ∪ pathEdges [a, b] := by
      simp only [pathEdges, insert_empty_eq, Finset.union_singleton]
    refine (glue_simple0 hb R_H (insert s(a, b) B_H) R_H B_H s [a, b] ∅
      hReady.1 (by simp) (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_iff, and_true]; exact hab)
      (fun _ h => by simp at h) (by simp [ceil25])
      hdisj hR0 hB_eq (by simp; omega)).bind (fun R' B' ⟨s', hs', hess', _, hs3⟩ => ?_)
    have hs3' : Stage3Ready s' := by
      rcases hs3 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    exact stage3_of_good hb hn R' B' s' hs' (by simp at hess'; omega) hs3'

theorem upper_bound : ∀ n : ℕ, 4 ≤ n → BuilderWinsIn 4 n ∅ ∅ ((7 * n + 4) / 5 - 1) := by
  intro n hn
  by_cases h4 : n = 4
  · subst h4; exact win_n4
  by_cases h7 : n = 7
  · subst h7; exact win_n7
  have hn5 : 5 ≤ n := by omega
  let bound := (7 * n + 4) / 5 - 1
  have hb : bound = n - 1 + ceil25 n := bound_eq_sub_add_ceil25 (by omega)
  have hgp := good_prefix hb (n / 5) (by omega)
  have hf : Forces n bound (fun _ B' => HasPath (edgeFinsetToGraph B') n) ∅ ∅ := by
    refine hgp.bind (fun R_H B_H ⟨s, hReady, hess⟩ => ?_)
    have h5_m : 5 ∣ s.ess := ⟨n / 5, hess⟩
    have hmod : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hmod with h0 | h1 | h2 | h3 | h4m
    · exact stage2_r0 hb hn5 hReady (by omega)
    · exact stage2_r1 hb hn5 hReady (by omega)
    · have hm10 : 10 ≤ s.ess := by omega
      exact stage2_r2 hb hn5 hReady h5_m hm10 (by omega)
    · have hm5 : 5 ≤ s.ess := by omega
      exact stage2_r3 hb hn5 hReady h5_m hm5 (by omega)
    · have hm5 : 5 ≤ s.ess := by omega
      exact stage2_r4 hb hn5 hReady h5_m hm5 (by omega)
  simpa [bound] using hf (fun _ _ hbp => win_of_blueN hbp)

end OMA.P_arxiv_2310_09377.Upper

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_09377.main := by
  intro n hn
  have hceil : Nat.ceil ((7 * (n : ℚ)) / 5) = (7 * n + 4) / 5 := by
    rw [Nat.ceil_eq_iff (by omega)]
    have h1 : 5 * ((7 * n + 4) / 5) < 7 * n + 5 := by omega
    have h2 : 7 * n ≤ 5 * ((7 * n + 4) / 5) := by omega
    have hpos : 1 ≤ (7 * n + 4) / 5 := by omega
    have h1q : (5 : ℚ) * ((7 * n + 4) / 5 : ℕ) < 7 * (n : ℚ) + 5 := by exact_mod_cast h1
    have h2q : 7 * (n : ℚ) ≤ (5 : ℚ) * ((7 * n + 4) / 5 : ℕ) := by exact_mod_cast h2
    constructor
    · rw [Nat.cast_sub hpos]
      linarith
    · linarith
  have hup := OMA.P_arxiv_2310_09377.Upper.upper_bound n hn
  rw [OMA.S_arxiv_2310_09377.onlineSizeRamseyPath]
  refine Nat.le_antisymm ?_ ?_
  · rw [hceil]
    exact Nat.sInf_le hup
  · exact le_csInf ⟨_, hup⟩ (fun t ht => OMA.P_arxiv_2310_09377.Lower.lower_bound n t hn ht)
