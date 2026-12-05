import OMAStatements.S_mo_147407

namespace Keusch123

open SimpleGraph Finset

section BasicHelpers

/-- Weighted degree of vertex `v` under edge weighting `w`. -/
def wDeg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) (v : V) : ℕ :=
  ∑ x ∈ G.neighborFinset v, w s(v, x)

/-- `w` is a proper 1-2-3 edge weighting of `G`. -/
def IsProper123 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) : Prop :=
  (∀ e ∈ G.edgeSet, w e = 1 ∨ w e = 2 ∨ w e = 3) ∧
  (∀ u v, G.Adj u v → wDeg G w u ≠ wDeg G w v)

/-- Bipartite subgraph of `G` consisting of edges crossing between `R` and `Rᶜ`. -/
def bipGraph {V : Type} [DecidableEq V] (G : SimpleGraph V) (R : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (u ∈ R ↔ v ∉ R)
  symm := ⟨fun _ _ ⟨h, hb⟩ => ⟨h.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => G.loopless.irrefl _ h⟩

instance {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) :
    DecidableRel (bipGraph G R).Adj := fun u v => by
  unfold bipGraph
  infer_instance

/-- An edge weighting defined from a symmetric function on pairs. -/
def sym2OfFn {V : Type} (f : V → V → ℕ) (hsym : ∀ u v, f u v = f v u) : Sym2 V → ℕ :=
  Sym2.lift ⟨f, hsym⟩

@[simp]
lemma sym2OfFn_mk {V : Type} (f : V → V → ℕ) (hsym : ∀ u v, f u v = f v u) (u v : V) :
    sym2OfFn f hsym s(u, v) = f u v := rfl

/-- If `G` is connected and `U` is a proper nonempty subset of `V`, some edge crosses from `U` to `Uᶜ`. -/
lemma exists_edge_crossing {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {U : Finset V}
    (hne : U.Nonempty) (hnot : U ≠ Finset.univ) :
    ∃ u ∈ U, ∃ v ∉ U, G.Adj u v := by
  obtain ⟨a, ha⟩ := hne
  have hex : ∃ b : V, b ∉ U := by
    by_contra hall
    push Not at hall
    exact hnot (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨b, hb⟩ := hex
  obtain ⟨p⟩ := hconn.preconnected a b
  have hwalk : ∀ {x y : V} (q : G.Walk x y), x ∈ U → y ∉ U → ∃ u ∈ U, ∃ v ∉ U, G.Adj u v := by
    intro x y q
    induction q with
    | nil => intro hx hy; exact absurd hx hy
    | @cons x y z hxy q ih =>
      intro hx hz
      by_cases hy : y ∈ U
      · exact ih hy hz
      · exact ⟨x, hx, y, hy, hxy⟩
  exact hwalk p ha hb

/-- Lifting a walk in `G` to a connected component induced subgraph. -/
def lift_walk_to_comp {V : Type} {G : SimpleGraph V} (c : G.ConnectedComponent) :
    ∀ {x y : V} (q : G.Walk x y) (hx : G.connectedComponentMk x = c),
      (G.induce {v : V | G.connectedComponentMk v = c}).Walk
        ⟨x, hx⟩ ⟨y, (ConnectedComponent.sound q.reachable).symm.trans hx⟩
  | _, _, Walk.nil, _ => Walk.nil
  | _, _, Walk.cons hxy q, hx =>
      Walk.cons (show (G.induce {v : V | G.connectedComponentMk v = c}).Adj ⟨_, hx⟩ ⟨_, _⟩ from hxy)
        (lift_walk_to_comp c q ((ConnectedComponent.sound (Adj.reachable hxy)).symm.trans hx))

/-- Reduction from general graphs without `K_2` components to connected graphs with `|V| ≥ 3`. -/
lemma exists_123_of_connected
    (hconn : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.Connected → 3 ≤ Fintype.card W → ∃ w : Sym2 W → ℕ, IsProper123 H w)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnoK2 : ∀ u v, G.Adj u v → ¬ (G.degree u = 1 ∧ G.degree v = 1)) :
    ∃ w : Sym2 V → ℕ, IsProper123 G w := by
  classical
  have hcomp : ∀ c : G.ConnectedComponent,
      ∃ wc : Sym2 {v : V // G.connectedComponentMk v = c} → ℕ,
        IsProper123 (G.induce {v : V | G.connectedComponentMk v = c}) wc := by
    intro c
    let W := {v : V // G.connectedComponentMk v = c}
    let H : SimpleGraph W := G.induce {v : V | G.connectedComponentMk v = c}
    by_cases hcard : 3 ≤ Fintype.card W
    · have hHconn : H.Connected := by
        obtain ⟨u0, hu0⟩ := c.nonempty_supp
        refine { nonempty := ⟨⟨u0, hu0⟩⟩, preconnected := fun a b => ?_ }
        obtain ⟨p⟩ := ConnectedComponent.exact (a.2.trans b.2.symm)
        have hq := lift_walk_to_comp c p a.2
        have hbeq : (⟨b.1, (ConnectedComponent.sound p.reachable).symm.trans a.2⟩ : W) = b :=
          Subtype.ext rfl
        rw [hbeq] at hq
        exact ⟨hq⟩
      exact hconn W H hHconn hcard
    · refine ⟨fun _ => 1, fun _ _ => Or.inl rfl, fun a b hab => ?_⟩
      exfalso
      have hne : a ≠ b := H.ne_of_adj hab
      have hge2 : 2 ≤ Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨a, b, hne⟩
      have hcard2 : Fintype.card W = 2 := by omega
      have huniv : (Finset.univ : Finset W) = {a, b} := by
        symm
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_pair hne, Finset.card_univ, hcard2]
      have hnb_a : G.neighborFinset a.1 = {b.1} := by
        ext x
        simp only [mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro hax
          have hx : G.connectedComponentMk x = c :=
            (ConnectedComponent.sound (Adj.reachable hax)).symm.trans a.2
          have hmem : (⟨x, hx⟩ : W) ∈ ({a, b} : Finset W) := by
            rw [← huniv]; exact Finset.mem_univ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with heq | heq
          · have hxa : x = a.1 := congrArg Subtype.val heq
            exact absurd (hxa ▸ hax) (G.loopless.irrefl _)
          · exact congrArg Subtype.val heq
        · rintro rfl; exact hab
      have hnb_b : G.neighborFinset b.1 = {a.1} := by
        ext x
        simp only [mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro hbx
          have hx : G.connectedComponentMk x = c :=
            (ConnectedComponent.sound (Adj.reachable hbx)).symm.trans b.2
          have hmem : (⟨x, hx⟩ : W) ∈ ({a, b} : Finset W) := by
            rw [← huniv]; exact Finset.mem_univ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with heq | heq
          · exact congrArg Subtype.val heq
          · have hxb : x = b.1 := congrArg Subtype.val heq
            exact absurd (hxb ▸ hbx) (G.loopless.irrefl _)
        · rintro rfl; exact hab.symm
      have hda : G.degree a.1 = 1 := by rw [← G.card_neighborFinset_eq_degree, hnb_a]; simp
      have hdb : G.degree b.1 = 1 := by rw [← G.card_neighborFinset_eq_degree, hnb_b]; simp
      exact hnoK2 a.1 b.1 hab ⟨hda, hdb⟩
  choose wc hwc using hcomp
  let f : V → V → ℕ := fun u v =>
    if h : G.connectedComponentMk u = G.connectedComponentMk v then
      wc (G.connectedComponentMk u) s(⟨u, rfl⟩, ⟨v, h.symm⟩)
    else 1
  have hfsym : ∀ u v, f u v = f v u := by
    intro u v
    dsimp only [f]
    by_cases h : G.connectedComponentMk u = G.connectedComponentMk v
    · have h' : G.connectedComponentMk v = G.connectedComponentMk u := h.symm
      rw [dif_pos h, dif_pos h']
      have haux : ∀ (c1 c2 : G.ConnectedComponent) (_ : c1 = c2)
          (hu1 : G.connectedComponentMk u = c1) (hv1 : G.connectedComponentMk v = c1)
          (hv2 : G.connectedComponentMk v = c2) (hu2 : G.connectedComponentMk u = c2),
          wc c1 s(⟨u, hu1⟩, ⟨v, hv1⟩) = wc c2 s(⟨v, hv2⟩, ⟨u, hu2⟩) := by
        rintro c _ rfl _ _ _ _
        rw [Sym2.eq_swap]
      exact haux _ _ h rfl h.symm rfl h
    · have h' : G.connectedComponentMk v ≠ G.connectedComponentMk u := fun e => h e.symm
      rw [dif_neg h, dif_neg h']
  let w : Sym2 V → ℕ := sym2OfFn f hfsym
  refine ⟨w, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp he
      have hmk : G.connectedComponentMk u = G.connectedComponentMk v :=
        ConnectedComponent.sound (Adj.reachable huv)
      change f u v = 1 ∨ f u v = 2 ∨ f u v = 3
      dsimp only [f]
      rw [dif_pos hmk]
      exact (hwc (G.connectedComponentMk u)).1 s(⟨u, rfl⟩, ⟨v, hmk.symm⟩) huv
  · intro u v huv
    have hmk : G.connectedComponentMk u = G.connectedComponentMk v :=
      ConnectedComponent.sound (Adj.reachable huv)
    have hwDeg_eq : ∀ (c : G.ConnectedComponent) (a : {x : V // G.connectedComponentMk x = c}),
        wDeg G w a.1 = wDeg (G.induce {x : V | G.connectedComponentMk x = c}) (wc c) a := by
      intro c a
      unfold wDeg
      let H := G.induce {x : V | G.connectedComponentMk x = c}
      refine Finset.sum_bij (fun x hx => ⟨x, (ConnectedComponent.sound (Adj.reachable ((G.mem_neighborFinset _ _).mp hx))).symm.trans a.2⟩)
        ?_ ?_ ?_ ?_
      · intro x hx
        exact (H.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hx)
      · intro x₁ _ x₂ _ h
        exact congrArg Subtype.val h
      · intro b hb
        refine ⟨b.1, (G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hb), Subtype.ext rfl⟩
      · intro x hx
        have hax : G.Adj a.1 x := (G.mem_neighborFinset _ _).mp hx
        have hmk' : G.connectedComponentMk a.1 = G.connectedComponentMk x :=
          ConnectedComponent.sound (Adj.reachable hax)
        change f a.1 x = wc c s(a, _)
        dsimp only [f]
        rw [dif_pos hmk']
        rcases a with ⟨a1, ha1⟩
        cases ha1
        rfl
    rw [hwDeg_eq (G.connectedComponentMk u) ⟨u, rfl⟩,
        hwDeg_eq (G.connectedComponentMk u) ⟨v, hmk.symm⟩]
    exact (hwc (G.connectedComponentMk u)).2 ⟨u, rfl⟩ ⟨v, hmk.symm⟩ huv

end BasicHelpers

/-! ### Section 2: Lemma 1 (Alternating independent set with connected bipartite subgraph) -/

section LemmaDivide

/-- Existence of an independent set `R` alternating along a path `p` with `bipGraph G R` connected. -/
lemma lemma_divide {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (p : List V) (hp_ne : p ≠ []) (hp_nd : p.Nodup)
    (hp_adj : ∀ i (hi : i + 1 < p.length), G.Adj p[i] p[i + 1])
    (hp_par : ∀ i j (hi : i < p.length) (hj : j < p.length), G.Adj p[i] p[j] → i % 2 ≠ j % 2)
    (startInR : Bool) :
    ∃ R : Finset V,
      (∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v) ∧
      (bipGraph G R).Connected ∧
      (∀ i (hi : i < p.length), p[i] ∈ R ↔ (if startInR then i % 2 = 0 else i % 2 = 1)) := by
  classical
  let wantR : ℕ → Prop := fun i => if startInR then i % 2 = 0 else i % 2 = 1
  -- Invariant on `(U, R)`
  let Inv (U R : Finset V) : Prop :=
    R ⊆ U ∧ U.Nonempty ∧
    (∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v) ∧
    ((bipGraph G R).induce (U : Set V)).Connected ∧
    (∀ i (hi : i < p.length), p[i] ∈ U ∧ (p[i] ∈ R ↔ wantR i))
  -- Build initial `(U0, R0)` from `p`
  let U0 : Finset V := p.toFinset
  let R0 : Finset V := U0.filter (fun v => ∃ i : ℕ, ∃ hi : i < p.length, p[i] = v ∧ wantR i)
  have hInv0 : Inv U0 R0 := by
    have hR0U0 : R0 ⊆ U0 := Finset.filter_subset _ _
    have hU0ne : U0.Nonempty := by
      have hlen : 0 < p.length := List.length_pos_iff.mpr hp_ne
      exact ⟨p[0], List.mem_toFinset.mpr (List.getElem_mem hlen)⟩
    have hmem_p : ∀ i (hi : i < p.length), p[i] ∈ U0 ∧ (p[i] ∈ R0 ↔ wantR i) := by
      intro i hi
      have hiu : p[i] ∈ U0 := List.mem_toFinset.mpr (List.getElem_mem hi)
      refine ⟨hiu, ?_⟩
      simp only [R0, Finset.mem_filter, hiu, true_and]
      constructor
      · rintro ⟨j, hj, heq, hw⟩
        have hij : j = i := (List.Nodup.getElem_inj_iff hp_nd).mp heq
        exact hij ▸ hw
      · intro hw; exact ⟨i, hi, rfl, hw⟩
    have hind0 : ∀ u ∈ R0, ∀ v ∈ R0, ¬ G.Adj u v := by
      intro u hu v hv hadj
      simp only [R0, Finset.mem_filter] at hu hv
      obtain ⟨_, i, hi, rfl, hwi⟩ := hu
      obtain ⟨_, j, hj, rfl, hwj⟩ := hv
      have hne := hp_par i j hi hj hadj
      dsimp only [wantR] at hwi hwj
      cases startInR <;> simp at hwi hwj <;> omega
    have hconn0 : ((bipGraph G R0).induce (U0 : Set V)).Connected := by
      have hlen : 0 < p.length := List.length_pos_iff.mpr hp_ne
      let B0 := (bipGraph G R0).induce (U0 : Set V)
      have hreach0 : ∀ i (hi : i < p.length), B0.Reachable ⟨p[0], (hmem_p 0 hlen).1⟩ ⟨p[i], (hmem_p i hi).1⟩ := by
        intro i
        induction i with
        | zero => intro _; exact Reachable.refl _
        | succ i ih =>
          intro hi
          have hi' : i < p.length := by omega
          have hstep : B0.Adj ⟨p[i], (hmem_p i hi').1⟩ ⟨p[i + 1], (hmem_p (i + 1) hi).1⟩ := by
            refine ⟨hp_adj i hi, ?_⟩
            change p[i] ∈ R0 ↔ p[i + 1] ∉ R0
            rw [(hmem_p i hi').2, (hmem_p (i + 1) hi).2]
            dsimp only [wantR]
            cases startInR <;> simp <;> omega
          exact (ih hi').trans (Adj.reachable hstep)
      refine { nonempty := ⟨⟨p[0], (hmem_p 0 hlen).1⟩⟩, preconnected := fun a b => ?_ }
      obtain ⟨ia, hia, haeq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp a.2)
      obtain ⟨ib, hib, hbeq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp b.2)
      have ha' : (⟨p[ia], (hmem_p ia hia).1⟩ : {v // v ∈ (U0 : Set V)}) = a := Subtype.ext haeq
      have hb' : (⟨p[ib], (hmem_p ib hib).1⟩ : {v // v ∈ (U0 : Set V)}) = b := Subtype.ext hbeq
      exact (ha' ▸ hreach0 ia hia).symm.trans (hb' ▸ hreach0 ib hib)
    exact ⟨hR0U0, hU0ne, hind0, hconn0, hmem_p⟩
  -- Extend `(U, R)` to `U = Finset.univ` by induction on `Fintype.card V - U.card`
  have hext : ∀ k : ℕ, ∀ U R : Finset V, Fintype.card V - U.card = k → Inv U R →
      ∃ R' : Finset V, Inv Finset.univ R' := by
    intro k
    induction k with
    | zero =>
      intro U R hk hInv
      have hcard : U.card = Fintype.card V := by
        have hle : U.card ≤ Fintype.card V := Finset.card_le_univ U
        omega
      have huniv : U = Finset.univ := Finset.eq_univ_of_card U hcard
      subst huniv
      exact ⟨R, hInv⟩
    | succ k ih =>
      intro U R hk hInv
      obtain ⟨hRU, hUne, hind, hBconn, hmp⟩ := hInv
      have hnot : U ≠ Finset.univ := by
        intro heq
        rw [heq, Finset.card_univ] at hk
        omega
      obtain ⟨u, hu, y, hy, huy⟩ := exists_edge_crossing hconn hUne hnot
      let U' := insert y U
      have hU'card : Fintype.card V - U'.card = k := by
        rw [Finset.card_insert_of_notMem hy]
        have hle : U.card + 1 ≤ Fintype.card V := by
          have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hnot)
          rw [Finset.card_univ] at this
          omega
        omega
      have hInv_step : ∀ (R' : Finset V),
          R' ⊆ U' →
          (∀ a ∈ U, a ∈ R' ↔ a ∈ R) →
          (∀ a ∈ R', ∀ b ∈ R', ¬ G.Adj a b) →
          (∃ x ∈ U, (bipGraph G R').Adj x y) →
          Inv U' R' := by
        intro R' hR'U' hagree hind' ⟨x, hxU, hxy_bip⟩
        have hB'conn : ((bipGraph G R').induce (U' : Set V)).Connected := by
          let B' := (bipGraph G R').induce (U' : Set V)
          have hlift : ∀ a b : {v // v ∈ (U : Set V)},
              ((bipGraph G R).induce (U : Set V)).Reachable a b →
              B'.Reachable ⟨a.1, Finset.mem_insert_of_mem a.2⟩ ⟨b.1, Finset.mem_insert_of_mem b.2⟩ := by
            intro a b hr
            obtain ⟨q⟩ := hr
            refine ⟨?_⟩
            induction q with
            | nil => exact Walk.nil
            | @cons a1 a2 a3 h12 _ ihq =>
              have h12' : B'.Adj ⟨a1.1, Finset.mem_insert_of_mem a1.2⟩
                  ⟨a2.1, Finset.mem_insert_of_mem a2.2⟩ := by
                refine ⟨h12.1, ?_⟩
                change a1.1 ∈ R' ↔ a2.1 ∉ R'
                rw [hagree a1.1 a1.2, hagree a2.1 a2.2]
                exact h12.2
              exact Walk.cons h12' ihq
          have hy_reach : B'.Reachable ⟨x, Finset.mem_insert_of_mem hxU⟩ ⟨y, Finset.mem_insert_self y U⟩ :=
            Adj.reachable hxy_bip
          refine { nonempty := ⟨⟨x, Finset.mem_insert_of_mem hxU⟩⟩, preconnected := fun a b => ?_ }
          have htoX : ∀ z : {v // v ∈ (U' : Set V)},
              B'.Reachable ⟨x, Finset.mem_insert_of_mem hxU⟩ z := by
            intro z
            have hz := Finset.mem_insert.mp z.2
            rcases hz with hzy | hzU
            · have : z = ⟨y, Finset.mem_insert_self y U⟩ := Subtype.ext hzy
              rw [this]; exact hy_reach
            · exact hlift ⟨x, hxU⟩ ⟨z.1, hzU⟩ (hBconn.preconnected ⟨x, hxU⟩ ⟨z.1, hzU⟩)
          exact (htoX a).symm.trans (htoX b)
        refine ⟨hR'U', ⟨y, Finset.mem_insert_self y U⟩, hind', hB'conn, ?_⟩
        intro i hi
        refine ⟨Finset.mem_insert_of_mem (hmp i hi).1, ?_⟩
        rw [hagree p[i] (hmp i hi).1]
        exact (hmp i hi).2
      by_cases hexR : ∃ r ∈ R, G.Adj r y
      · obtain ⟨r, hrR, hry⟩ := hexR
        have hInv' : Inv U' R :=
          hInv_step R (hRU.trans (Finset.subset_insert y U)) (fun _ _ => Iff.rfl) hind
            ⟨r, hRU hrR, hry, by simp [hrR, show y ∉ R from fun h => hy (hRU h)]⟩
        exact ih U' R hU'card hInv'
      · push Not at hexR
        let R' := insert y R
        have huNotR : u ∉ R := fun huR => hexR u huR huy
        have hind' : ∀ a ∈ R', ∀ b ∈ R', ¬ G.Adj a b := by
          intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | haR <;>
          rcases Finset.mem_insert.mp hb with rfl | hbR
          · exact G.loopless.irrefl _ hab
          · exact hexR b hbR hab.symm
          · exact hexR a haR hab
          · exact hind a haR b hbR hab
        have hagree : ∀ a ∈ U, a ∈ R' ↔ a ∈ R := by
          intro a ha
          simp only [R', Finset.mem_insert]
          exact ⟨fun h => h.resolve_left (fun e => hy (e ▸ ha)), Or.inr⟩
        have hInv' : Inv U' R' :=
          hInv_step R' (Finset.insert_subset_insert y hRU) hagree hind'
            ⟨u, hu, huy, by
              have huNotR' : u ∉ R' := by rwa [hagree u hu]
              simp [huNotR', show y ∈ R' from Finset.mem_insert_self y R]⟩
        exact ih U' R' hU'card hInv'
  obtain ⟨R, _, _, hind, hBconn, hmp⟩ := hext (Fintype.card V - U0.card) U0 R0 rfl hInv0
  have hBconn' : (bipGraph G R).Connected := by
    let U : Set V := ((Finset.univ : Finset V) : Set V)
    obtain ⟨⟨a0, _⟩⟩ := hBconn.nonempty
    refine { nonempty := ⟨a0⟩, preconnected := fun a b => ?_ }
    obtain ⟨q⟩ := hBconn.preconnected ⟨a, Finset.mem_univ a⟩ ⟨b, Finset.mem_univ b⟩
    have hproj : ∀ {x y : U},
        ((bipGraph G R).induce U).Walk x y → (bipGraph G R).Walk x.1 y.1 := by
      intro x y w
      induction w with
      | nil => exact Walk.nil
      | @cons _ _ _ h _ ihw => exact Walk.cons h ihw
    exact ⟨hproj q⟩
  exact ⟨R, hind, hBconn', fun i hi => (hmp i hi).2⟩

end LemmaDivide

/-! ### Section 3: Skew-symmetric cut flow (Lemma 2) and Lemma 3 (`lemma_weighting`) -/

section LemmaFlowAndWeighting

/-- Number of ordered cut pairs `(u, v)` with `u ∈ S`, `v ∉ S`, `G.Adj u v`. -/
def cutSize {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2)).card

/-- A maximum cut of `G` exists. -/
lemma exists_max_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ S : Finset V, ∀ S' : Finset V, cutSize G S' ≤ cutSize G S := by
  obtain ⟨S, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V)) (cutSize G)
    ⟨∅, Finset.mem_univ _⟩
  exact ⟨S, fun S' => hmax S' (Finset.mem_univ S')⟩

/-- Flipping a maximum cut `S` on any subset `A` gives the cut-capacity inequality across `(A, Aᶜ)`. -/
lemma max_cut_crossing_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (hmax : ∀ S' : Finset V, cutSize G S' ≤ cutSize G S) (A : Finset V) :
    (Finset.univ.filter (fun p : V × V =>
      p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∈ S))).card ≤
    (Finset.univ.filter (fun p : V × V =>
      p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∉ S))).card := by
  classical
  let S' : Finset V := symmDiff S A
  have hS' : ∀ v : V, v ∈ S' ↔ (v ∈ S ↔ v ∉ A) := by
    intro v
    simp only [S', Finset.mem_symmDiff]
    tauto
  -- Count ordered edges `(u, v)` crossing `S` vs `S'`: `2 * cutSize G T = #{(u, v) | G.Adj u v ∧ (u ∈ T ↔ v ∉ T)}`
  have htwice : ∀ T : Finset V,
      2 * cutSize G T = (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ (p.1 ∈ T ↔ p.2 ∉ T))).card := by
    intro T
    let P1 := Finset.univ.filter (fun p : V × V => p.1 ∈ T ∧ p.2 ∉ T ∧ G.Adj p.1 p.2)
    let P2 := Finset.univ.filter (fun p : V × V => p.1 ∉ T ∧ p.2 ∈ T ∧ G.Adj p.1 p.2)
    have hdisj : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [P1, P2, Finset.mem_filter] at h1 h2
      exact h2.2.1 h1.2.1
    have hunion : P1 ∪ P2 = Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ (p.1 ∈ T ↔ p.2 ∉ T)) := by
      ext p
      simp only [P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hcard2 : P2.card = P1.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [P1, P2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
      · intro p1 _ p2 _ h
        ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
      · intro q hq
        simp only [P1, P2, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact ⟨(q.2, q.1), ⟨hq.2.1, hq.1, hq.2.2.symm⟩, rfl⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard2]
    change 2 * P1.card = P1.card + P1.card
    omega
  -- Split `(u, v)` into same-side of `A` (unchanged) and opposite-side of `A` (flipped)
  let Same (T : Finset V) := Finset.univ.filter (fun p : V × V =>
    G.Adj p.1 p.2 ∧ (p.1 ∈ A ↔ p.2 ∈ A) ∧ (p.1 ∈ T ↔ p.2 ∉ T))
  let CrossA (T : Finset V) := Finset.univ.filter (fun p : V × V =>
    p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2 ∧ (p.1 ∈ T ↔ p.2 ∉ T))
  let CrossB (T : Finset V) := Finset.univ.filter (fun p : V × V =>
    p.1 ∉ A ∧ p.2 ∈ A ∧ G.Adj p.1 p.2 ∧ (p.1 ∈ T ↔ p.2 ∉ T))
  have hsplit : ∀ T : Finset V,
      2 * cutSize G T = (Same T).card + 2 * (CrossA T).card := by
    intro T
    rw [htwice T]
    have hdisj1 : Disjoint (Same T) (CrossA T ∪ CrossB T) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Same, CrossA, CrossB, Finset.mem_union, Finset.mem_filter] at h1 h2
      tauto
    have hdisj2 : Disjoint (CrossA T) (CrossB T) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [CrossA, CrossB, Finset.mem_filter] at h1 h2
      exact h2.2.1 h1.2.1
    have hunion : Same T ∪ (CrossA T ∪ CrossB T) =
        Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ (p.1 ∈ T ↔ p.2 ∉ T)) := by
      ext p
      simp only [Same, CrossA, CrossB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hCB : (CrossB T).card = (CrossA T).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [CrossA, CrossB, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.2.1, hp.1, hp.2.2.1.symm, by tauto⟩
      · intro p1 _ p2 _ h
        ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
      · intro q hq
        simp only [CrossA, CrossB, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact ⟨(q.2, q.1), ⟨hq.2.1, hq.1, hq.2.2.1.symm, by tauto⟩, rfl⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2, hCB]
    omega
  have hSameEq : Same S' = Same S := by
    ext p
    simp only [Same, Finset.mem_filter, Finset.mem_univ, true_and, hS']
    tauto
  have hCrossEq : CrossA S' = Finset.univ.filter (fun p : V × V =>
      p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∈ S)) := by
    ext p
    simp only [CrossA, Finset.mem_filter, Finset.mem_univ, true_and, hS']
    tauto
  have hle := hmax S'
  have hs1 := hsplit S
  have hs2 := hsplit S'
  rw [hSameEq, hCrossEq] at hs2
  dsimp only [CrossA] at hs1
  omega

/-- Valid skew-symmetric integer flow on cut edges `E(S, Sᶜ)` with capacity `1`. -/
def ValidFlow {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (f : V → V → ℤ) : Prop :=
  (∀ u v, f u v = - f v u) ∧
  (∀ u v, (G.Adj u v ∧ (u ∈ S ↔ v ∉ S) → -1 ≤ f u v ∧ f u v ≤ 1) ∧
          (¬ (G.Adj u v ∧ (u ∈ S ↔ v ∉ S)) → f u v = 0))

/-- Skew-symmetric sum over any subset `A` is zero. -/
lemma sum_skew_zero {V : Type} [DecidableEq V] {f : V → V → ℤ}
    (hskew : ∀ u v, f u v = - f v u) (A : Finset V) :
    ∑ u ∈ A, ∑ v ∈ A, f u v = 0 := by
  have h1 : ∑ u ∈ A, ∑ v ∈ A, f u v = - ∑ u ∈ A, ∑ v ∈ A, f u v := by
    calc ∑ u ∈ A, ∑ v ∈ A, f u v
        = ∑ v ∈ A, ∑ u ∈ A, f u v := Finset.sum_comm
      _ = ∑ v ∈ A, ∑ u ∈ A, (- f v u) := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => hskew u v
      _ = - ∑ v ∈ A, ∑ u ∈ A, f v u := by simp [Finset.sum_neg_distrib]
  omega

/-- Existence of a simple directed path in a relation from a reachable vertex. -/
lemma exists_nodup_dir_path {V : Type} [DecidableEq V] {R : V → V → Prop} {a b : V}
    (hr : Relation.ReflTransGen R a b) :
    ∃ L : List V, L ≠ [] ∧ L.Nodup ∧ L.head? = some a ∧ L.getLast? = some b ∧
      ∀ i (hi : i + 1 < L.length), R L[i] L[i + 1] := by
  classical
  -- First build any list path from `ReflTransGen`
  have hany : ∃ L : List V, L ≠ [] ∧ L.head? = some a ∧ L.getLast? = some b ∧
      ∀ i (hi : i + 1 < L.length), R L[i] L[i + 1] := by
    induction hr with
    | refl =>
      exact ⟨[a], by simp, rfl, rfl, fun i hi => by simp at hi⟩
    | @tail c d _ hcd ih =>
      obtain ⟨L, hne, hhead, hlast, hstep⟩ := ih
      refine ⟨L ++ [d], by simp, ?_, ?_, ?_⟩
      · cases L with
        | nil => exact absurd rfl hne
        | cons x xs => simpa using hhead
      · simp
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < L.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
          exact hstep i hlt
        · have heq : i + 1 = L.length := by omega
          have hiL : i < L.length := by omega
          rw [List.getElem_append_left hiL, List.getElem_append_right (by omega)]
          have h0 : i + 1 - L.length = 0 := by omega
          simp only [h0, List.getElem_singleton]
          have hlast_eq : L[i] = c := by
            have := List.getLast?_eq_some_getLast hne
            rw [hlast] at this
            have hlast_val : L.getLast hne = c := Option.some.inj this.symm
            rw [← hlast_val, List.getLast_eq_getElem]
            congr 1; omega
          rw [hlast_eq]
          exact hcd
  -- Take a shortest such list using `Nat.find`
  let P : ℕ → Prop := fun len => ∃ L : List V, L.length = len ∧ L ≠ [] ∧ L.head? = some a ∧
    L.getLast? = some b ∧ ∀ i (hi : i + 1 < L.length), R L[i] L[i + 1]
  have hexP : ∃ len, P len := by
    obtain ⟨L, h1, h2, h3, h4⟩ := hany
    exact ⟨L.length, L, rfl, h1, h2, h3, h4⟩
  obtain ⟨L, hlen, hne, hhead, hlast, hstep⟩ := Nat.find_spec hexP
  refine ⟨L, hne, ?_, hhead, hlast, hstep⟩
  -- Prove `L.Nodup`: if `L[i] = L[j]` with `i < j`, drop the loop `(i, j]` to get a shorter path
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  apply Fin.ext
  dsimp only at heq ⊢
  by_contra hne_ij
  wlog hij : i < j generalizing i j
  · exact this j hj i hi heq.symm (Ne.symm hne_ij) (by omega)
  let L' : List V := L.take (i + 1) ++ L.drop (j + 1)
  have hL'len : L'.length < L.length := by
    simp only [L', List.length_append, List.length_take, List.length_drop]
    omega
  have hL'ne : L' ≠ [] := by
    intro h
    have : L'.length = 0 := by rw [h]; rfl
    simp only [L', List.length_append, List.length_take, List.length_drop] at this
    omega
  have hL'head : L'.head? = some a := by
    have h0 : 0 < (L.take (i + 1)).length := by simp; omega
    have : L'[0]'(by simp [L']; omega) = L[0]'(by omega) := by
      rw [List.getElem_append_left h0, List.getElem_take]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [L']; omega), this]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhead
    exact hhead
  have hL'last : L'.getLast? = some b := by
    by_cases hjlast : j + 1 = L.length
    · have hdrop : L.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
      have hL'eq : L' = L.take (i + 1) := by simp [L', hdrop]
      rw [hL'eq, List.getLast?_eq_some_getLast (by simp; omega), List.getLast_eq_getElem]
      have hidx : (L.take (i + 1)).length - 1 = i := by simp; omega
      simp only [hidx, List.getElem_take]
      rw [heq]
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem] at hlast
      have hget : L[j] = L[L.length - 1]'(by omega) := by congr 1; omega
      rw [hget]
      exact hlast
    · have hdrop_ne : L.drop (j + 1) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      rw [List.getLast?_append_of_ne_nil _ hdrop_ne, List.getLast?_drop, if_neg (by omega)]
      exact hlast
  have hL'step : ∀ k (hk : k + 1 < L'.length), R L'[k] L'[k + 1] := by
    intro k hk
    have htake : (L.take (i + 1)).length = i + 1 := by simp; omega
    by_cases hk1 : k + 1 < i + 1
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_take, List.getElem_take]
      exact hstep k (by omega)
    · by_cases hk2 : k = i
      · subst k
        rw [List.getElem_append_left (by omega), List.getElem_take,
            List.getElem_append_right (by omega), List.getElem_drop]
        have hidx : j + 1 + (i + 1 - (L.take (i + 1)).length) = j + 1 := by omega
        have hget : L[j + 1 + (i + 1 - (L.take (i + 1)).length)]'(by
            simp only [L', List.length_append, List.length_take, List.length_drop] at hk; omega) =
            L[j + 1]'(by
            simp only [L', List.length_append, List.length_take, List.length_drop] at hk; omega) := by
          congr 1
        rw [hget, heq]
        exact hstep j (by simp only [L', List.length_append, List.length_take, List.length_drop] at hk; omega)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
            List.getElem_drop, List.getElem_drop]
        have hidx1 : j + 1 + (k + 1 - (L.take (i + 1)).length) =
            j + 1 + (k - (L.take (i + 1)).length) + 1 := by omega
        have hget : L[j + 1 + (k + 1 - (L.take (i + 1)).length)]'(by
            simp only [L', List.length_append, List.length_take, List.length_drop] at hk; omega) =
            L[j + 1 + (k - (L.take (i + 1)).length) + 1]'(by
            simp only [L', List.length_append, List.length_take, List.length_drop] at hk; omega) := by
          congr 1
        rw [hget]
        exact hstep _ (by simp only [L', List.length_append, List.length_take, List.length_drop] at hk; omega)
  exact Nat.find_min hexP (hlen ▸ hL'len) ⟨L', rfl, hL'ne, hL'head, hL'last, hL'step⟩

/-- Lemma 2 (Skew-symmetric cut-flow formulation): given a maximum cut `S` and an orientation `dir`
of a subset of `E(S) ∪ E(Sᶜ)`, there exists a skew-symmetric integer flow `f` on `E(S, Sᶜ)` with
capacity `1` matching the net demand `out_dir - in_dir` at every vertex. -/
lemma exists_cut_flow {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (hmax : ∀ S' : Finset V, cutSize G S' ≤ cutSize G S)
    (dir : V → V → Bool)
    (hdir_edge : ∀ u v, dir u v = true → G.Adj u v ∧ (u ∈ S ↔ v ∈ S)) :
    ∃ f : V → V → ℤ, ValidFlow G S f ∧
      ∀ v : V, ∑ w : V, f v w =
        ((Finset.univ.filter (fun w => dir v w = true)).card : ℤ) -
        ((Finset.univ.filter (fun w => dir w v = true)).card : ℤ) := by
  classical
  let dem : V → ℤ := fun v =>
    ((Finset.univ.filter (fun w => dir v w = true)).card : ℤ) -
    ((Finset.univ.filter (fun w => dir w v = true)).card : ℤ)
  let ex (f : V → V → ℤ) (v : V) : ℤ := dem v - ∑ w : V, f v w
  let phi (f : V → V → ℤ) : ℕ := ∑ v : V, (ex f v).natAbs
  have hsum_dem : ∑ v : V, dem v = 0 := by
    have h1 : ∀ v : V, ((Finset.univ.filter (fun w => dir v w = true)).card : ℤ) =
        ∑ w : V, if dir v w = true then (1 : ℤ) else 0 := by
      intro v; simp [Finset.sum_boole]
    have h2 : ∀ v : V, ((Finset.univ.filter (fun w => dir w v = true)).card : ℤ) =
        ∑ w : V, if dir w v = true then (1 : ℤ) else 0 := by
      intro v; simp [Finset.sum_boole]
    simp only [dem, Finset.sum_sub_distrib, h1, h2]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun v w => if dir w v = true then (1 : ℤ) else 0)]
    exact sub_self _
  have hsum_ex : ∀ f, ValidFlow G S f → ∑ v : V, ex f v = 0 := by
    intro f hf
    simp only [ex, Finset.sum_sub_distrib, hsum_dem]
    rw [show (∑ x : V, ∑ w : V, f x w) = 0 from sum_skew_zero hf.1 Finset.univ, sub_zero]
  -- Pick a valid flow minimizing `phi f`
  let Q : ℕ → Prop := fun m => ∃ f : V → V → ℤ, ValidFlow G S f ∧ phi f = m
  have hexQ : ∃ m, Q m :=
    ⟨phi (fun _ _ => 0), fun _ _ => 0, ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ => by dsimp; omega, fun _ => rfl⟩⟩, rfl⟩
  obtain ⟨f, hf, hphi_eq⟩ := Nat.find_spec hexQ
  have hphi_min : ∀ f', ValidFlow G S f' → phi f ≤ phi f' := by
    intro f' hf'
    rw [hphi_eq]
    exact Nat.find_min' hexQ ⟨f', hf', rfl⟩
  -- If `phi f = 0`, we are done!
  by_cases hzero : phi f = 0
  · refine ⟨f, hf, fun v => ?_⟩
    have hv0 : (ex f v).natAbs = 0 :=
      (Finset.sum_eq_zero_iff.mp hzero) v (Finset.mem_univ v)
    have hex0 : ex f v = 0 := Int.natAbs_eq_zero.mp hv0
    dsimp only [ex, dem] at hex0
    omega
  -- Otherwise `phi f > 0`: derive contradiction via residual reachability
  · exfalso
    have hex_pos : ∃ v0 : V, 0 < ex f v0 := by
      by_contra hall
      push Not at hall
      have hall0 : ∀ v : V, ex f v = 0 := by
        intro v
        have hsum0 := hsum_ex f hf
        have hle := hall v
        by_contra hne
        have hlt : ex f v < 0 := lt_of_le_of_ne hle hne
        have hsum_lt : ∑ u : V, ex f u < 0 :=
          Finset.sum_lt_sum (fun u _ => hall u) ⟨v, Finset.mem_univ v, hlt⟩ |> fun h => by simpa using h
        omega
      apply hzero
      apply Finset.sum_eq_zero
      intro v _
      simp [hall0 v]
    obtain ⟨v0, hv0⟩ := hex_pos
    let Res : V → V → Prop := fun u w => G.Adj u w ∧ (u ∈ S ↔ w ∉ S) ∧ f u w < 1
    let A : Finset V := Finset.univ.filter (fun w => ∃ s : V, 0 < ex f s ∧ Relation.ReflTransGen Res s w)
    by_cases hneg : ∃ t ∈ A, ex f t < 0
    · -- Augment along a simple residual path `L` from some `s` with `ex f s > 0` to `t` with `ex f t < 0`
      obtain ⟨t, htA, htex⟩ := hneg
      obtain ⟨_, s, hsex, hreach⟩ := Finset.mem_filter.mp htA
      obtain ⟨L, hLne, hLnd, hLhead, hLlast, hLstep⟩ := exists_nodup_dir_path hreach
      -- Push +1 along each directed edge `(L[i], L[i+1])`
      let hasArc (u v : V) : Prop :=
        ∃ i, ∃ hi : i + 1 < L.length, L[i] = u ∧ L[i + 1] = v
      have hno_both : ∀ u v, ¬ (hasArc u v ∧ hasArc v u) := by
        rintro u v ⟨⟨i, hi, rfl, rfl⟩, ⟨j, hj, h1, h2⟩⟩
        have hj1 : j = i + 1 := by
          have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hLnd)
            (a₁ := ⟨j, by omega⟩) (a₂ := ⟨i + 1, hi⟩) h1)
          simpa using h
        have hj2 : j + 1 = i := by
          have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hLnd)
            (a₁ := ⟨j + 1, hj⟩) (a₂ := ⟨i, by omega⟩) h2)
          simpa using h
        omega
      let delta (u v : V) : ℤ :=
        if hasArc u v then 1 else if hasArc v u then -1 else 0
      let f' (u v : V) : ℤ := f u v + delta u v
      have hf'_valid : ValidFlow G S f' := by
        constructor
        · intro u v
          dsimp only [f', delta]
          have hskew := hf.1 u v
          by_cases h1 : hasArc u v
          · have h2 : ¬ hasArc v u := fun h => hno_both u v ⟨h1, h⟩
            simp [h1, h2, hskew]; omega
          · by_cases h2 : hasArc v u
            · simp [h1, h2, hskew]; omega
            · simp [h1, h2, hskew]
        · intro u v
          have hcap := hf.2 u v
          dsimp only [f', delta]
          constructor
          · intro hcond
            have hb := hcap.1 hcond
            by_cases h1 : hasArc u v
            · obtain ⟨i, hi, h1a, h1b⟩ := h1
              have hres := hLstep i hi
              rw [h1a, h1b] at hres
              rw [if_pos ⟨i, hi, h1a, h1b⟩]
              have := hres.2.2
              omega
            · by_cases h2 : hasArc v u
              · obtain ⟨i, hi, h1a, h1b⟩ := h2
                have hres := hLstep i hi
                rw [h1a, h1b] at hres
                rw [if_neg h1, if_pos ⟨i, hi, h1a, h1b⟩]
                have hskew := hf.1 u v
                have := hres.2.2
                omega
              · rw [if_neg h1, if_neg h2, add_zero]
                exact hb
          · intro hncond
            have hz := hcap.2 hncond
            have h1 : ¬ hasArc u v := by
              rintro ⟨i, hi, h1a, h1b⟩
              have hres := hLstep i hi
              rw [h1a, h1b] at hres
              exact hncond ⟨hres.1, hres.2.1⟩
            have h2 : ¬ hasArc v u := by
              rintro ⟨i, hi, h1a, h1b⟩
              have hres := hLstep i hi
              rw [h1a, h1b] at hres
              exact hncond ⟨hres.1.symm, by tauto⟩
            rw [if_neg h1, if_neg h2, hz, add_zero]
      -- Compute `∑ w, delta v w` for every vertex `v`
      have hsum_delta : ∀ v : V,
          ∑ w : V, delta v w = (if v = s then 1 else 0) - (if v = t then 1 else 0) := by
        intro v
        have hst : s ≠ t := fun h => by rw [h] at hsex; omega
        -- `delta v w = 1` iff `v = L[i]` and `w = L[i+1]`; `-1` iff `w = L[i]` and `v = L[i+1]`
        have hsplit : ∑ w : V, delta v w =
            (∑ w : V, if hasArc v w then (1 : ℤ) else 0) -
            (∑ w : V, if hasArc w v then (1 : ℤ) else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          dsimp only [delta]
          by_cases h1 : hasArc v w
          · have h2 : ¬ hasArc w v := fun h => hno_both v w ⟨h1, h⟩
            simp [h1, h2]
          · by_cases h2 : hasArc w v <;> simp [h1, h2]
        rw [hsplit]
        have hout : (∑ w : V, if hasArc v w then (1 : ℤ) else 0) =
            if ∃ i, ∃ _ : i + 1 < L.length, L[i] = v then 1 else 0 := by
          by_cases hex : ∃ i, ∃ _ : i + 1 < L.length, L[i] = v
          · obtain ⟨i, hi, hLi⟩ := hex
            rw [if_pos ⟨i, hi, hLi⟩]
            rw [Finset.sum_eq_single L[i + 1]]
            · simp [show hasArc v L[i + 1] from ⟨i, hi, hLi, rfl⟩]
            · intro w _ hne
              rw [if_neg]
              rintro ⟨j, hj, hLj, rfl⟩
              have hij : j = i := by
                have := (List.nodup_iff_injective_getElem.mp hLnd) (a₁ := ⟨j, by omega⟩) (a₂ := ⟨i, by omega⟩) (hLj.trans hLi.symm)
                exact congrArg Fin.val this
              subst hij
              exact hne rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg hex]
            apply Finset.sum_eq_zero
            intro w _
            rw [if_neg]
            rintro ⟨i, hi, hLi, _⟩
            exact hex ⟨i, hi, hLi⟩
        have hin : (∑ w : V, if hasArc w v then (1 : ℤ) else 0) =
            if ∃ i, ∃ _ : i + 1 < L.length, L[i + 1] = v then 1 else 0 := by
          by_cases hex : ∃ i, ∃ _ : i + 1 < L.length, L[i + 1] = v
          · obtain ⟨i, hi, hLi⟩ := hex
            rw [if_pos ⟨i, hi, hLi⟩]
            rw [Finset.sum_eq_single L[i]]
            · simp [show hasArc L[i] v from ⟨i, hi, rfl, hLi⟩]
            · intro w _ hne
              rw [if_neg]
              rintro ⟨j, hj, rfl, hLj⟩
              have hij : j = i := by
                have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hLnd)
                  (a₁ := ⟨j + 1, hj⟩) (a₂ := ⟨i + 1, hi⟩) (hLj.trans hLi.symm))
                dsimp only at h
                omega
              subst hij
              exact hne rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg hex]
            apply Finset.sum_eq_zero
            intro w _
            rw [if_neg]
            rintro ⟨i, hi, _, hLi⟩
            exact hex ⟨i, hi, hLi⟩
        rw [hout, hin]
        have hlen_pos : 0 < L.length := List.length_pos_iff.mpr hLne
        have hL0 : L[0] = s := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen_pos] at hLhead
          exact Option.some.inj hLhead
        have hLlast_eq : L[L.length - 1] = t := by
          rw [List.getLast?_eq_some_getLast hLne, List.getLast_eq_getElem] at hLlast
          exact Option.some.inj hLlast
        have hlen2 : 2 ≤ L.length := by
          by_contra hlt
          have h1 : L.length = 1 := by omega
          have : s = t := by rw [← hL0, ← hLlast_eq]; congr 1; omega
          exact hst this
        by_cases hmem : v ∈ L
        · obtain ⟨k, hk, hLk⟩ := List.mem_iff_getElem.mp hmem
          have h1 : (∃ i, ∃ _ : i + 1 < L.length, L[i] = v) ↔ k + 1 < L.length := by
            constructor
            · rintro ⟨i, hi, hLi⟩
              have : i = k := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hLnd)
                (a₁ := ⟨i, by omega⟩) (a₂ := ⟨k, hk⟩) (hLi.trans hLk.symm))
              omega
            · intro h; exact ⟨k, h, hLk⟩
          have h2 : (∃ i, ∃ _ : i + 1 < L.length, L[i + 1] = v) ↔ 0 < k := by
            constructor
            · rintro ⟨i, hi, hLi⟩
              have : i + 1 = k := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hLnd)
                (a₁ := ⟨i + 1, hi⟩) (a₂ := ⟨k, hk⟩) (hLi.trans hLk.symm))
              omega
            · intro h; exact ⟨k - 1, by omega, by simpa [show k - 1 + 1 = k by omega] using hLk⟩
          have hvs : v = s ↔ k = 0 := by
            constructor
            · intro e
              have := (List.nodup_iff_injective_getElem.mp hLnd)
                (a₁ := ⟨k, hk⟩) (a₂ := ⟨0, hlen_pos⟩) (hLk.trans (e.trans hL0.symm))
              exact congrArg Fin.val this
            · intro e; subst e; exact hLk.symm.trans hL0
          have hvt : v = t ↔ k = L.length - 1 := by
            constructor
            · intro e
              have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hLnd)
                (a₁ := ⟨k, hk⟩) (a₂ := ⟨L.length - 1, by omega⟩) (hLk.trans (e.trans hLlast_eq.symm)))
              simpa using h
            · intro e; subst e; exact hLk.symm.trans hLlast_eq
          by_cases hk0 : k = 0
          · subst hk0
            have hlt1 : 0 + 1 < L.length := by omega
            have hne_last : ¬ (0 = L.length - 1) := by omega
            simp [h1, h2, hvs, hvt, hlt1, hne_last]
          · by_cases hkl : k = L.length - 1
            · subst hkl
              have h1f : ¬ (L.length - 1 + 1 < L.length) := by omega
              have h2t : 0 < L.length - 1 := by omega
              simp [h1, h2, hvs, hvt, hk0, h1f, h2t]
            · have hk1 : k + 1 < L.length := by omega
              have hk2 : 0 < k := by omega
              simp [h1, h2, hvs, hvt, hk0, hkl, hk1, hk2]
        · have h1 : ¬ (∃ i, ∃ _ : i + 1 < L.length, L[i] = v) := by
            rintro ⟨i, hi, hLi⟩; exact hmem (hLi ▸ List.getElem_mem (by omega))
          have h2 : ¬ (∃ i, ∃ _ : i + 1 < L.length, L[i + 1] = v) := by
            rintro ⟨i, hi, hLi⟩; exact hmem (hLi ▸ List.getElem_mem hi)
          have hvs : v ≠ s := fun e => hmem (e ▸ hL0 ▸ List.getElem_mem hlen_pos)
          have hvt : v ≠ t := fun e => hmem (e ▸ hLlast_eq ▸ List.getElem_mem (by omega))
          simp [h1, h2, hvs, hvt]
      -- Show `phi f' < phi f`, contradiction!
      have hex_f' : ∀ v : V, ex f' v = ex f v - (if v = s then 1 else 0) + (if v = t then 1 else 0) := by
        intro v
        dsimp only [ex, f']
        rw [Finset.sum_add_distrib, hsum_delta v]
        omega
      have hst : s ≠ t := fun h => by rw [h] at hsex; omega
      have hlt : phi f' < phi f := by
        apply Finset.sum_lt_sum
        · intro v _
          rw [hex_f' v]
          by_cases hvs : v = s
          · subst hvs; simp [hst]; omega
          · by_cases hvt : v = t
            · subst hvt; simp [hvs]; omega
            · simp [hvs, hvt]
        · refine ⟨s, Finset.mem_univ s, ?_⟩
          rw [hex_f' s]
          simp [hst]
          omega
      exact not_lt_of_ge (hphi_min f' hf'_valid) hlt
    · -- No vertex in `A` has `ex f t < 0`; compare cut flow vs `max_cut_crossing_le`!
      push Not at hneg
      have hv0A : v0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ v0, v0, hv0, Relation.ReflTransGen.refl⟩
      have hsum_pos : 0 < ∑ u ∈ A, ex f u := by
        have := Finset.sum_lt_sum (s := A) (f := fun _ => (0 : ℤ)) (g := ex f)
          (fun u hu => hneg u hu) ⟨v0, hv0A, hv0⟩
        simpa using this
      -- 1) Compute `∑ u ∈ A, ∑ w : V, f u w`
      have hflow_A : ∑ u ∈ A, ∑ w : V, f u w =
          ((Finset.univ.filter (fun p : V × V =>
            p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∉ S))).card : ℤ) := by
        have hsplit : ∀ u ∈ A, ∑ w : V, f u w = (∑ w ∈ A, f u w) + (∑ w ∈ Aᶜ, f u w) := by
          intro u _
          rw [Finset.sum_add_sum_compl]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, sum_skew_zero hf.1 A, zero_add]
        -- For `u ∈ A`, `w ∉ A`: if cut edge then `f u w = 1` (else `w ∈ A`!), otherwise `f u w = 0`
        have hpair : ∑ u ∈ A, ∑ w ∈ Aᶜ, f u w =
            ∑ p : V × V, if p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∉ S) then (1 : ℤ) else 0 := by
          rw [Fintype.sum_prod_type]
          rw [← Finset.sum_subset (Finset.subset_univ A) (by
            intro u _ huA
            apply Finset.sum_eq_zero; intro w _; simp [huA])]
          refine Finset.sum_congr rfl fun u huA => ?_
          rw [← Finset.sum_subset (Finset.subset_univ Aᶜ) (by
            intro w _ hw
            have hwA : w ∈ A := by simpa using hw
            simp [hwA])]
          refine Finset.sum_congr rfl fun w hwAc => ?_
          have hwA : w ∉ A := Finset.mem_compl.mp hwAc
          have hcap := hf.2 u w
          by_cases hcut : G.Adj u w ∧ (u ∈ S ↔ w ∉ S)
          · have hb := hcap.1 hcut
            rw [if_pos ⟨huA, hwA, hcut.1, hcut.2⟩]
            by_contra hne1
            have hlt1 : f u w < 1 := by omega
            have hres : Res u w := ⟨hcut.1, hcut.2, hlt1⟩
            obtain ⟨_, s0, hs0, hr0⟩ := Finset.mem_filter.mp huA
            exact hwA (Finset.mem_filter.mpr ⟨Finset.mem_univ w, s0, hs0, hr0.tail hres⟩)
          · have hz := hcap.2 hcut
            have hcond : ¬ (u ∈ A ∧ w ∉ A ∧ G.Adj u w ∧ (u ∈ S ↔ w ∉ S)) := by tauto
            simp [hcond, hz]
        rw [hpair]
        simp [Finset.sum_boole]
      -- 2) Upper bound `∑ u ∈ A, dem u`
      have hdem_A : ∑ u ∈ A, dem u ≤
          ((Finset.univ.filter (fun p : V × V =>
            p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∈ S))).card : ℤ) := by
        let d (u w : V) : ℤ := (if dir u w = true then 1 else 0) - (if dir w u = true then 1 else 0)
        have hdem_eq : ∀ u : V, dem u = ∑ w : V, d u w := by
          intro u
          simp only [dem, d, Finset.sum_sub_distrib, Finset.sum_boole]
        have hd_skew : ∀ u w, d u w = - d w u := by intro u w; dsimp only [d]; omega
        simp_rw [hdem_eq]
        have hsplit : ∀ u ∈ A, ∑ w : V, d u w = (∑ w ∈ A, d u w) + (∑ w ∈ Aᶜ, d u w) := by
          intro u _; rw [Finset.sum_add_sum_compl]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, sum_skew_zero hd_skew A, zero_add]
        have hrhs : ((Finset.univ.filter (fun p : V × V =>
            p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∈ S))).card : ℤ) =
            ∑ u ∈ A, ∑ w ∈ Aᶜ, if G.Adj u w ∧ (u ∈ S ↔ w ∈ S) then (1 : ℤ) else 0 := by
          rw [← Finset.sum_boole]
          rw [Fintype.sum_prod_type]
          rw [← Finset.sum_subset (Finset.subset_univ A) (by
            intro u _ huA; apply Finset.sum_eq_zero; intro w _; simp [huA])]
          refine Finset.sum_congr rfl fun u huA => ?_
          rw [← Finset.sum_subset (Finset.subset_univ Aᶜ) (by
            intro w _ hw; have hwA : w ∈ A := by simpa using hw
            simp [hwA])]
          refine Finset.sum_congr rfl fun w hwAc => ?_
          have hwA : w ∉ A := Finset.mem_compl.mp hwAc
          simp [huA, hwA]
        rw [hrhs]
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => ?_
        dsimp only [d]
        by_cases hduw : dir u w = true
        · have he := hdir_edge u w hduw
          rw [if_pos hduw, if_pos he]
          split_ifs <;> omega
        · rw [if_neg hduw]
          split_ifs <;> omega
      -- 3) Combine with `max_cut_crossing_le`
      have hcut_le : ((Finset.univ.filter (fun p : V × V =>
            p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∈ S))).card : ℤ) ≤
          ((Finset.univ.filter (fun p : V × V =>
            p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∉ S))).card : ℤ) := by
        exact_mod_cast max_cut_crossing_le G hmax A
      have hsum_ex_A : ∑ u ∈ A, ex f u = (∑ u ∈ A, dem u) - (∑ u ∈ A, ∑ w : V, f u w) := by
        simp [ex, Finset.sum_sub_distrib]
      omega

/-- Helper: pick a subset of size `m` from a finset of size `≥ m`. -/
lemma exists_subset_card_eq {α : Type*} {s : Finset α} {m : ℕ} (hm : m ≤ s.card) :
    ∃ t ⊆ s, t.card = m :=
  Finset.exists_subset_card_eq hm

/-- Lemma 3 (`lemma:weighting` in Keusch 2023): given any graph `G` and even function `h : V → ℕ`,
there exist a `{1,2,3}`-weighting `ω` of `G` and an odd function `f : V → ℤ` properly coloring `G`
such that `|wDeg G ω v + h v - f v| = 1` for every `v`. -/
lemma lemma_weighting {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : V → ℕ) (heven : ∀ v, Even (h v)) :
    ∃ (w : Sym2 V → ℕ) (f : V → ℤ),
      (∀ e ∈ G.edgeSet, w e = 1 ∨ w e = 2 ∨ w e = 3) ∧
      (∀ v, Odd (f v)) ∧
      (∀ u v, G.Adj u v → f u ≠ f v) ∧
      (∀ v, |(wDeg G w v : ℤ) + (h v : ℤ) - f v| = 1) := by
  classical
  obtain ⟨S, hSmax⟩ := exists_max_cut G
  let n := Fintype.card V
  let ord : V ≃ Fin n := Fintype.equivFin V
  let s (v : V) : ℤ := (h v : ℤ) + 2 * (G.degree v : ℤ)
  have hs_even : ∀ v, Even (s v) := by
    intro v
    obtain ⟨k, hk⟩ := heven v
    refine ⟨(k : ℤ) + (G.degree v : ℤ), ?_⟩
    dsimp only [s]
    omega
  -- Back-neighbors on the same side of the cut `S`
  let backNb (v : V) : Finset V :=
    (G.neighborFinset v).filter (fun u => ord u < ord v ∧ (u ∈ S ↔ v ∈ S))
  -- Step 1: Greedy choice of `f : V → ℤ` in order `0, 1, ..., n-1`
  have hf_prefix : ∀ m : ℕ, m ≤ n →
      ∃ f : V → ℤ,
        (∀ v, (ord v).val < m →
          (f v % 4 = if v ∈ S then 1 else 3) ∧
          |f v - s v| ≤ 2 * ((backNb v).card : ℤ) + 1 ∧
          ∀ u ∈ backNb v, f v ≠ f u) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun _ => 1, fun _ h => by omega⟩
    | succ m ih =>
      intro hmn
      obtain ⟨f0, hf0⟩ := ih (by omega)
      let v0 : V := ord.symm ⟨m, by omega⟩
      have hord_v0 : (ord v0).val = m := by simp [v0]
      let k := (backNb v0).card
      let lo : ℤ := s v0 - 2 * (k : ℤ) - 1
      let want : ℤ := if v0 ∈ S then 1 else 3
      let start : ℤ := if lo % 4 = want then lo else lo + 2
      let cands : Finset ℤ := (Finset.range (k + 1)).image (fun j : ℕ => start + 4 * (j : ℤ))
      have hcands_card : cands.card = k + 1 := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_range (k + 1)
        · intro a b hab; dsimp only at hab; omega
      have hforb_card : ((backNb v0).image f0).card ≤ k :=
        Finset.card_image_le
      have hdiff_ne : (cands \ (backNb v0).image f0).Nonempty := by
        apply Finset.card_pos.mp
        have := Finset.card_sdiff_add_card_inter cands ((backNb v0).image f0)
        have hinter : (cands ∩ (backNb v0).image f0).card ≤ ((backNb v0).image f0).card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨y, hy⟩ := hdiff_ne
      obtain ⟨hy_cand, hy_not⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy_cand
      have hjlt : j ≤ k := by rw [Finset.mem_range] at hj; omega
      have hlo_odd : lo % 4 = 1 ∨ lo % 4 = 3 := by
        obtain ⟨r, hr⟩ := hs_even v0
        dsimp only [lo]
        omega
      have hwant : want = 1 ∨ want = 3 := by dsimp only [want]; split_ifs <;> simp
      have hstart_mod : start % 4 = want := by
        dsimp only [start]
        split_ifs <;> omega
      have hval_mod : (start + 4 * (j : ℤ)) % 4 = want := by omega
      have hval_abs : |(start + 4 * (j : ℤ)) - s v0| ≤ 2 * (k : ℤ) + 1 := by
        dsimp only [start, lo]
        split_ifs <;> rw [abs_le] <;> constructor <;> omega
      let f1 : V → ℤ := fun v => if v = v0 then start + 4 * (j : ℤ) else f0 v
      refine ⟨f1, fun v hv => ?_⟩
      by_cases hvv0 : v = v0
      · subst hvv0
        refine ⟨?_, ?_, ?_⟩
        · simp only [f1, ↓reduceIte]; exact hval_mod
        · simp only [f1, ↓reduceIte]; exact hval_abs
        · intro u hu
          have huv0 : u ≠ v0 := by
            have := (Finset.mem_filter.mp hu).2.1
            intro e; subst e; exact lt_irrefl _ this
          simp only [f1, ↓reduceIte, huv0]
          intro heq
          apply hy_not
          exact Finset.mem_image.mpr ⟨u, hu, heq.symm⟩
      · have hvlt : (ord v).val < m := by
          have hne : (ord v).val ≠ m := by
            intro e
            apply hvv0
            apply ord.injective
            apply Fin.ext
            rw [e, hord_v0]
          omega
        have hprev := hf0 v hvlt
        have hne_back : ∀ u ∈ backNb v, u ≠ v0 := by
          intro u hu e
          subst e
          have := (Finset.mem_filter.mp hu).2.1
          have : (ord v0).val < (ord v).val := this
          omega
        refine ⟨by simpa [f1, hvv0] using hprev.1, by simpa [f1, hvv0] using hprev.2.1, ?_⟩
        intro u hu
        simp only [f1, hvv0, hne_back u hu, ↓reduceIte]
        exact hprev.2.2 u hu
  obtain ⟨f, hf⟩ := hf_prefix n (le_refl n)
  have hf_all : ∀ v, (f v % 4 = if v ∈ S then 1 else 3) ∧
      |f v - s v| ≤ 2 * ((backNb v).card : ℤ) + 1 ∧
      ∀ u ∈ backNb v, f v ≠ f u := fun v => hf v (ord v).isLt
  have hf_odd : ∀ v, Odd (f v) := by
    intro v
    have hm := (hf_all v).1
    refine ⟨f v / 2, ?_⟩
    split_ifs at hm <;> omega
  have hf_proper : ∀ u v, G.Adj u v → f u ≠ f v := by
    intro u v huv
    by_cases hsame : (u ∈ S ↔ v ∈ S)
    · have hne : ord u ≠ ord v := fun e => G.ne_of_adj huv (ord.injective e)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Ne.symm ((hf_all v).2.2 u (Finset.mem_filter.mpr
          ⟨(G.mem_neighborFinset v u).mpr huv.symm, hlt, hsame⟩))
      · exact (hf_all u).2.2 v (Finset.mem_filter.mpr
          ⟨(G.mem_neighborFinset u v).mpr huv, hgt, hsame.symm⟩)
    · have hm1 := (hf_all u).1
      have hm2 := (hf_all v).1
      intro heq
      rw [heq] at hm1
      by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S <;> simp [huS, hvS] at hsame hm1 hm2 <;> omega
  -- Step 2: Define `g : V → ℤ` and pick subsets `P v ⊆ backNb v` of size `|g v|`
  let g (v : V) : ℤ := if s v < f v then (f v - s v - 1) / 2 else (f v - s v + 1) / 2
  have hg_spec : ∀ v, |2 * g v + s v - f v| = 1 ∧ (g v).natAbs ≤ (backNb v).card := by
    intro v
    have habs := (hf_all v).2.1
    rw [abs_le] at habs
    obtain ⟨r, hr⟩ := hs_even v
    obtain ⟨q, hq⟩ := hf_odd v
    dsimp only [g]
    split_ifs with hlt
    · constructor
      · rw [abs_eq (by omega)]; right; omega
      · omega
    · constructor
      · rw [abs_eq (by omega)]; left; omega
      · omega
  have hP_ex : ∀ v, ∃ Pv : Finset V, Pv ⊆ backNb v ∧ Pv.card = (g v).natAbs :=
    fun v => exists_subset_card_eq (hg_spec v).2
  choose P hPsub hPcard using hP_ex
  -- Step 3: Build `dir` on `E(S) ∪ E(Sᶜ)` and initial weights `w0` on `E(S) ∪ E(Sᶜ)`
  let dir (u v : V) : Bool :=
    if v ∈ P u then
      if u ∈ S then decide (0 < g u) else decide (g u < 0)
    else if u ∈ P v then
      if v ∈ S then decide (g v < 0) else decide (0 < g v)
    else false
  have hP_lt : ∀ {u v : V}, v ∈ P u → ord v < ord u ∧ G.Adj u v ∧ (v ∈ S ↔ u ∈ S) := by
    intro u v hv
    have hm := Finset.mem_filter.mp (hPsub u hv)
    exact ⟨hm.2.1, (G.mem_neighborFinset u v).mp hm.1, hm.2.2⟩
  have hP_asym : ∀ {u v : V}, v ∈ P u → u ∉ P v := by
    intro u v h1 h2
    exact lt_asymm (hP_lt h1).1 (hP_lt h2).1
  have hdir_edge : ∀ u v, dir u v = true → G.Adj u v ∧ (u ∈ S ↔ v ∈ S) := by
    intro u v h
    dsimp only [dir] at h
    split_ifs at h with h1 _ h2
    · exact ⟨(hP_lt h1).2.1, (hP_lt h1).2.2.symm⟩
    · exact ⟨(hP_lt h1).2.1, (hP_lt h1).2.2.symm⟩
    · exact ⟨(hP_lt h2).2.1.symm, (hP_lt h2).2.2⟩
    · exact ⟨(hP_lt h2).2.1.symm, (hP_lt h2).2.2⟩
  -- Step 4: Obtain cut flow `fl` from Lemma 2
  obtain ⟨fl, hfl_valid, hfl_sum⟩ := exists_cut_flow G hSmax dir hdir_edge
  -- Step 5: Define final symmetric weighting `w` in `{1, 2, 3}`
  let wfn (u v : V) : ℕ :=
    if G.Adj u v ∧ (u ∈ S ↔ v ∉ S) then
      (if u ∈ S then (2 + fl u v).toNat else (2 + fl v u).toNat)
    else if v ∈ P u then
      if 0 < g u then 3 else 1
    else if u ∈ P v then
      if 0 < g v then 3 else 1
    else 2
  have hwfn_sym : ∀ u v, wfn u v = wfn v u := by
    intro u v
    dsimp only [wfn]
    by_cases hcut : G.Adj u v ∧ (u ∈ S ↔ v ∉ S)
    · have hcut' : G.Adj v u ∧ (v ∈ S ↔ u ∉ S) := ⟨hcut.1.symm, by tauto⟩
      rw [if_pos hcut, if_pos hcut']
      by_cases huS : u ∈ S
      · have hvS : v ∉ S := hcut.2.mp huS
        rw [if_pos huS, if_neg hvS]
      · have hvS : v ∈ S := by tauto
        rw [if_neg huS, if_pos hvS]
    · have hcut' : ¬ (G.Adj v u ∧ (v ∈ S ↔ u ∉ S)) := fun h => hcut ⟨h.1.symm, by tauto⟩
      rw [if_neg hcut, if_neg hcut']
      by_cases h1 : v ∈ P u
      · have h2 : u ∉ P v := hP_asym h1
        rw [if_pos h1, if_neg h2, if_pos h1]
      · by_cases h2 : u ∈ P v
        · rw [if_neg h1, if_pos h2, if_pos h2]
        · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]
  let w : Sym2 V → ℕ := sym2OfFn wfn hwfn_sym
  refine ⟨w, f, ?_, hf_odd, hf_proper, ?_⟩
  · -- All weights in `{1, 2, 3}`
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      change wfn u v = 1 ∨ wfn u v = 2 ∨ wfn u v = 3
      dsimp only [wfn]
      by_cases hcut : G.Adj u v ∧ (u ∈ S ↔ v ∉ S)
      · rw [if_pos hcut]
        have hc1 := (hfl_valid.2 u v).1 hcut
        have hcut' : G.Adj v u ∧ (v ∈ S ↔ u ∉ S) := ⟨hcut.1.symm, by tauto⟩
        have hc2 := (hfl_valid.2 v u).1 hcut'
        split_ifs <;> omega
      · rw [if_neg hcut]
        split_ifs <;> simp
  · -- Verify `|(wDeg G w v : ℤ) + h v - f v| = 1`
    intro v
    -- Compute `(wDeg G w v : ℤ) - 2 * G.degree v = 2 * g v`
    have hwdeg_eq : (wDeg G w v : ℤ) = 2 * (G.degree v : ℤ) + 2 * g v := by
      have hdiff : (wDeg G w v : ℤ) - 2 * (G.degree v : ℤ) =
          ∑ u ∈ G.neighborFinset v, ((wfn v u : ℤ) - 2) := by
        unfold wDeg
        rw [← G.card_neighborFinset_eq_degree, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        simp [w, mul_comm]
      suffices hsum_val : ∑ u ∈ G.neighborFinset v, ((wfn v u : ℤ) - 2) = 2 * g v by omega
      -- Split `wfn v u - 2` into cut part (flow) and same-side part (`P v` and `v ∈ P u`)
      have hterm : ∀ u ∈ G.neighborFinset v,
          ((wfn v u : ℤ) - 2) =
            (if v ∈ S then fl v u else fl u v) +
            (if u ∈ P v then (if 0 < g v then 1 else -1) else 0) +
            (if v ∈ P u then (if 0 < g u then 1 else -1) else 0) := by
        intro u hu
        have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
        by_cases hcut : v ∈ S ↔ u ∉ S
        · have hc : G.Adj v u ∧ (v ∈ S ↔ u ∉ S) := ⟨hvu, hcut⟩
          have hc' : G.Adj u v ∧ (u ∈ S ↔ v ∉ S) := ⟨hvu.symm, by tauto⟩
          have h1 : u ∉ P v := fun hp => by have := (hP_lt hp).2.2; tauto
          have h2 : v ∉ P u := fun hp => by have := (hP_lt hp).2.2; tauto
          have hb1 := (hfl_valid.2 v u).1 hc
          have hb2 := (hfl_valid.2 u v).1 hc'
          dsimp only [wfn]
          rw [if_pos hc, if_neg h1, if_neg h2, add_zero, add_zero]
          split_ifs <;> omega
        · have hnc : ¬ (G.Adj v u ∧ (v ∈ S ↔ u ∉ S)) := fun h => hcut h.2
          have hnc' : ¬ (G.Adj u v ∧ (u ∈ S ↔ v ∉ S)) := fun h => hcut (by tauto)
          have hfl1 := (hfl_valid.2 v u).2 hnc
          have hfl2 := (hfl_valid.2 u v).2 hnc'
          dsimp only [wfn]
          rw [if_neg hnc, hfl1, hfl2, ite_self, zero_add]
          by_cases h1 : u ∈ P v
          · have h2 : v ∉ P u := hP_asym h1
            rw [if_pos h1, if_pos h1, if_neg h2, add_zero]
            split_ifs <;> omega
          · by_cases h2 : v ∈ P u
            · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, zero_add]
              split_ifs <;> omega
            · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
              norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
      -- Compute the flow sum over `G.neighborFinset v` (equals sum over `Finset.univ` since `fl = 0` on non-edges)
      have hfl_nb : ∑ u ∈ G.neighborFinset v, (if v ∈ S then fl v u else fl u v) =
          if v ∈ S then ∑ u : V, fl v u else - ∑ u : V, fl v u := by
        have hzero_out : ∀ u : V, u ∉ G.neighborFinset v → fl v u = 0 := by
          intro u hu
          have hna : ¬ G.Adj v u := fun h => hu ((G.mem_neighborFinset v u).mpr h)
          exact (hfl_valid.2 v u).2 (fun h => hna h.1)
        have hsum_univ : ∑ u ∈ G.neighborFinset v, fl v u = ∑ u : V, fl v u := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro u _ hu; exact hzero_out u hu
        by_cases hvS : v ∈ S
        · simp only [hvS, ↓reduceIte]; exact hsum_univ
        · simp only [hvS, ↓reduceIte]
          have hneg : ∀ u : V, fl u v = - fl v u := fun u => hfl_valid.1 u v
          simp_rw [hneg, Finset.sum_neg_distrib, hsum_univ]
      rw [hfl_nb, hfl_sum v]
      -- Now express `((filter (dir v u)).card - (filter (dir u v)).card)` as a sum over `G.neighborFinset v`!
      have hdir_sum :
          (if v ∈ S then
            ((Finset.univ.filter (fun w => dir v w = true)).card : ℤ) -
            ((Finset.univ.filter (fun w => dir w v = true)).card : ℤ)
          else
            -(((Finset.univ.filter (fun w => dir v w = true)).card : ℤ) -
              ((Finset.univ.filter (fun w => dir w v = true)).card : ℤ))) =
          ∑ u ∈ G.neighborFinset v,
            ((if u ∈ P v then (if 0 < g v then (1 : ℤ) else -1) else 0) -
             (if v ∈ P u then (if 0 < g u then (1 : ℤ) else -1) else 0)) := by
        have h1 : ((Finset.univ.filter (fun u => dir v u = true)).card : ℤ) -
            ((Finset.univ.filter (fun u => dir u v = true)).card : ℤ) =
            ∑ u ∈ G.neighborFinset v,
              ((if dir v u = true then (1 : ℤ) else 0) - (if dir u v = true then (1 : ℤ) else 0)) := by
          simp only [← Finset.sum_boole, ← Finset.sum_sub_distrib]
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro u _ hu
          have hna : ¬ G.Adj v u := fun h => hu ((G.mem_neighborFinset v u).mpr h)
          have hd1 : dir v u ≠ true := fun h => hna (hdir_edge v u h).1
          have hd2 : dir u v ≠ true := fun h => hna (hdir_edge u v h).1.symm
          simp [hd1, hd2]
        rw [h1]
        by_cases hvS : v ∈ S
        · simp only [hvS, ↓reduceIte]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases h1p : u ∈ P v
          · have h2p : v ∉ P u := hP_asym h1p
            have hgne : g v ≠ 0 := by
              intro h0
              have hc := hPcard v
              rw [h0] at hc
              exact Finset.notMem_empty u (Finset.card_eq_zero.mp hc ▸ h1p)
            dsimp only [dir]
            simp only [h1p, h2p, hvS, ↓reduceIte]
            by_cases hgp : 0 < g v
            · have hgn : ¬ g v < 0 := by omega
              simp [hgp, hgn]
            · have hgn : g v < 0 := by omega
              simp [hgp, hgn]
          · by_cases h2p : v ∈ P u
            · have huS : u ∈ S := (hP_lt h2p).2.2.mp hvS
              have hgne : g u ≠ 0 := by
                intro h0
                have hc := hPcard u
                rw [h0] at hc
                exact Finset.notMem_empty v (Finset.card_eq_zero.mp hc ▸ h2p)
              dsimp only [dir]
              simp only [h1p, h2p, huS, ↓reduceIte]
              by_cases hgp : 0 < g u
              · have hgn : ¬ g u < 0 := by omega
                simp [hgp, hgn]
              · have hgn : g u < 0 := by omega
                simp [hgp, hgn]
            · dsimp only [dir]; simp [h1p, h2p]
        · simp only [hvS, ↓reduceIte, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases h1p : u ∈ P v
          · have h2p : v ∉ P u := hP_asym h1p
            have hgne : g v ≠ 0 := by
              intro h0
              have hc := hPcard v
              rw [h0] at hc
              exact Finset.notMem_empty u (Finset.card_eq_zero.mp hc ▸ h1p)
            dsimp only [dir]
            simp only [h1p, h2p, hvS, ↓reduceIte]
            by_cases hgp : 0 < g v
            · have hgn : ¬ g v < 0 := by omega
              simp [hgp, hgn]
            · have hgn : g v < 0 := by omega
              simp [hgp, hgn]
          · by_cases h2p : v ∈ P u
            · have huS : u ∉ S := fun h => hvS ((hP_lt h2p).2.2.mpr h)
              have hgne : g u ≠ 0 := by
                intro h0
                have hc := hPcard u
                rw [h0] at hc
                exact Finset.notMem_empty v (Finset.card_eq_zero.mp hc ▸ h2p)
              dsimp only [dir]
              simp only [h1p, h2p, huS, ↓reduceIte]
              by_cases hgp : 0 < g u
              · have hgn : ¬ g u < 0 := by omega
                simp [hgp, hgn]
              · have hgn : g u < 0 := by omega
                simp [hgp, hgn]
            · dsimp only [dir]; simp [h1p, h2p]
      rw [hdir_sum, Finset.sum_sub_distrib]
      have hPv_sub : P v ⊆ G.neighborFinset v := fun u hu =>
        (G.mem_neighborFinset v u).mpr (hP_lt hu).2.1
      have hPv_sum : ∑ u ∈ G.neighborFinset v, (if u ∈ P v then (if 0 < g v then (1 : ℤ) else -1) else 0) = g v := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hPv_sub,
            Finset.sum_const, nsmul_eq_mul, hPcard v]
        split_ifs with hgp
        · omega
        · omega
      omega
    have := (hg_spec v).1
    dsimp only [s] at this
    rw [hwdeg_eq]
    simpa [add_assoc, add_comm, add_left_comm] using this

end LemmaFlowAndWeighting

/-! ### Section 4: T-joins and Lemma 4 (`lemma_edgesbetween`) -/

section LemmaEdgesBetween

/-- Existence of a T-join (symmetric boolean edge subset) with odd degree precisely on `Vo`. -/
lemma exists_tjoin {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (Vo : Finset V) (heven : Even Vo.card) :
    ∃ E : V → V → Bool,
      (∀ u v, E u v = E v u) ∧
      (∀ u v, E u v = true → G.Adj u v) ∧
      (∀ v : V, Odd (Finset.univ.filter (fun u => E v u = true)).card ↔ v ∈ Vo) := by
  classical
  obtain ⟨k, hk⟩ := heven
  have hrec : ∀ m : ℕ, ∀ S : Finset V, S.card = 2 * m →
      ∃ E : V → V → Bool,
        (∀ u v, E u v = E v u) ∧
        (∀ u v, E u v = true → G.Adj u v) ∧
        (∀ v : V, Odd (Finset.univ.filter (fun u => E v u = true)).card ↔ v ∈ S) := by
    intro m
    induction m with
    | zero =>
      intro S hS
      have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hSe
      refine ⟨fun _ _ => false, fun _ _ => rfl, fun _ _ h => Bool.noConfusion h, fun v => ?_⟩
      simp
    | succ m ih =>
      intro S hS
      have hge2 : 1 < S.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hge2
      let S' : Finset V := (S.erase a).erase b
      have hS'card : S'.card = 2 * m := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
            Finset.card_erase_of_mem ha]
        omega
      obtain ⟨E0, hE0sym, hE0adj, hE0odd⟩ := ih S' hS'card
      -- Take a simple `G`-path `L` from `a` to `b`
      have hreach : Relation.ReflTransGen G.Adj a b := by
        obtain ⟨q⟩ := hconn.preconnected a b
        have hw : ∀ {u v : V}, G.Walk u v → Relation.ReflTransGen G.Adj u v := by
          intro u v w
          induction w with
          | nil => exact Relation.ReflTransGen.refl
          | @cons x y z hxy _ ihw => exact Relation.ReflTransGen.head hxy ihw
        exact hw q
      obtain ⟨L, hLne, hLnd, hLhead, hLlast, hLstep⟩ := exists_nodup_dir_path hreach
      let Ep (u v : V) : Bool :=
        decide (∃ i : ℕ, ∃ hi : i + 1 < L.length, (L[i] = u ∧ L[i + 1] = v) ∨ (L[i] = v ∧ L[i + 1] = u))
      have hEpsym : ∀ u v, Ep u v = Ep v u := by
        intro u v; dsimp only [Ep]; simp only [decide_eq_decide]; constructor <;>
        · rintro ⟨i, hi, h | h⟩; exact ⟨i, hi, Or.inr h⟩; exact ⟨i, hi, Or.inl h⟩
      have hEpadj : ∀ u v, Ep u v = true → G.Adj u v := by
        intro u v h
        simp only [Ep, decide_eq_true_eq] at h
        obtain ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
        · exact hLstep i hi
        · exact (hLstep i hi).symm
      have hlen_pos : 0 < L.length := List.length_pos_iff.mpr hLne
      have hL0 : L[0] = a := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen_pos] at hLhead
        exact Option.some.inj hLhead
      have hLlast_eq : L[L.length - 1] = b := by
        rw [List.getLast?_eq_some_getLast hLne, List.getLast_eq_getElem] at hLlast
        exact Option.some.inj hLlast
      have hlen2 : 2 ≤ L.length := by
        by_contra hlt
        have h1 : L.length = 1 := by omega
        have : a = b := by rw [← hL0, ← hLlast_eq]; congr 1; omega
        exact hab this
      have hEpodd : ∀ v : V, Odd (Finset.univ.filter (fun u => Ep v u = true)).card ↔ (v = a ∨ v = b) := by
        intro v
        by_cases hmem : v ∈ L
        · obtain ⟨k, hk, hLk⟩ := List.mem_iff_getElem.mp hmem
          have hnb : ∀ u : V, Ep v u = true ↔
              (∃ h1 : k + 1 < L.length, u = L[k + 1]) ∨ (∃ h2 : 0 < k, u = L[k - 1]) := by
            intro u
            simp only [Ep, decide_eq_true_eq]
            constructor
            · rintro ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · have hik : i = k := by
                  have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hLnd)
                    (a₁ := ⟨i, by omega⟩) (a₂ := ⟨k, hk⟩) (h1.trans hLk.symm))
                  simpa using h
                subst hik; exact Or.inl ⟨hi, h2.symm⟩
              · have hik : i + 1 = k := by
                  have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hLnd)
                    (a₁ := ⟨i + 1, hi⟩) (a₂ := ⟨k, hk⟩) (h2.trans hLk.symm))
                  simpa using h
                have hi_eq : i = k - 1 := by omega
                have h2k : 0 < k := by omega
                refine Or.inr ⟨h2k, ?_⟩
                rw [← h1]; congr 1
            · rintro (⟨h1, rfl⟩ | ⟨h2, rfl⟩)
              · exact ⟨k, h1, Or.inl ⟨hLk, rfl⟩⟩
              · exact ⟨k - 1, by omega, Or.inr ⟨rfl, by simpa [show k - 1 + 1 = k by omega] using hLk⟩⟩
          by_cases hk0 : k = 0
          · subst hk0
            have hva : v = a := hLk.symm.trans hL0
            have hset : Finset.univ.filter (fun u => Ep v u = true) = {L[1]'(by omega)} := by
              ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hnb u]
              constructor
              · rintro (⟨_, rfl⟩ | ⟨h2, _⟩); rfl; omega
              · rintro rfl; exact Or.inl ⟨by omega, rfl⟩
            rw [hset, Finset.card_singleton]
            simp [hva]
          · by_cases hkl : k = L.length - 1
            · subst hkl
              have hvb : v = b := hLk.symm.trans hLlast_eq
              have hset : Finset.univ.filter (fun u => Ep v u = true) = {L[L.length - 2]'(by omega)} := by
                ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hnb u]
                constructor
                · rintro (⟨h1, _⟩ | ⟨_, rfl⟩)
                  · omega
                  · congr 1
                · rintro rfl; exact Or.inr ⟨by omega, by congr 1⟩
              rw [hset, Finset.card_singleton]
              simp [hvb]
            · have hva : v ≠ a := by
                intro e
                have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hLnd)
                  (a₁ := ⟨k, hk⟩) (a₂ := ⟨0, hlen_pos⟩) (hLk.trans (e.trans hL0.symm)))
                exact hk0 (by simpa using h)
              have hvb : v ≠ b := by
                intro e
                have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hLnd)
                  (a₁ := ⟨k, hk⟩) (a₂ := ⟨L.length - 1, by omega⟩) (hLk.trans (e.trans hLlast_eq.symm)))
                exact hkl (by simpa using h)
              have hset : Finset.univ.filter (fun u => Ep v u = true) =
                  {L[k + 1]'(by omega), L[k - 1]'(by omega)} := by
                ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, hnb u]
                constructor
                · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩); exact Or.inl rfl; exact Or.inr rfl
                · rintro (rfl | rfl); exact Or.inl ⟨by omega, rfl⟩; exact Or.inr ⟨by omega, rfl⟩
              have hne_nb : L[k + 1]'(by omega) ≠ L[k - 1]'(by omega) := by
                intro e
                have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hLnd)
                  (a₁ := ⟨k + 1, by omega⟩) (a₂ := ⟨k - 1, by omega⟩) e)
                dsimp only at h; omega
              rw [hset, Finset.card_pair hne_nb]
              simp [hva, hvb]
        · have hva : v ≠ a := fun e => hmem (e ▸ hL0 ▸ List.getElem_mem hlen_pos)
          have hvb : v ≠ b := fun e => hmem (e ▸ hLlast_eq ▸ List.getElem_mem (by omega))
          have hset : Finset.univ.filter (fun u => Ep v u = true) = ∅ := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro h
            simp only [Ep, decide_eq_true_eq] at h
            obtain ⟨i, hi, ⟨h1, _⟩ | ⟨_, h2⟩⟩ := h
            · exact hmem (h1 ▸ List.getElem_mem (by omega))
            · exact hmem (h2 ▸ List.getElem_mem hi)
          rw [hset, Finset.card_empty]
          simp [hva, hvb]
      -- Take symmetric difference `E u v := xor (E0 u v) (Ep u v)`
      let E (u v : V) : Bool := xor (E0 u v) (Ep u v)
      refine ⟨E, ?_, ?_, ?_⟩
      · intro u v; dsimp only [E]; rw [hE0sym, hEpsym]
      · intro u v h
        dsimp only [E] at h
        cases h1 : E0 u v <;> cases h2 : Ep u v <;> simp [h1, h2] at h
        · exact hEpadj u v h2
        · exact hE0adj u v h1
      · intro v
        let A0 := Finset.univ.filter (fun u => E0 v u = true)
        let Ap := Finset.univ.filter (fun u => Ep v u = true)
        have hsd : Finset.univ.filter (fun u => E v u = true) = symmDiff A0 Ap := by
          ext u
          simp only [E, A0, Ap, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
          cases E0 v u <;> cases Ep v u <;> decide
        have hcard_sd : (symmDiff A0 Ap).card + 2 * (A0 ∩ Ap).card = A0.card + Ap.card := by
          have h1 := Finset.card_sdiff_add_card_inter A0 Ap
          have h2 := Finset.card_sdiff_add_card_inter Ap A0
          have hdisj : Disjoint (A0 \ Ap) (Ap \ A0) := disjoint_sdiff_sdiff
          rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint hdisj]
          rw [Finset.inter_comm] at h2
          omega
        rw [hsd]
        have hpar : Odd (symmDiff A0 Ap).card ↔ ¬ (Odd A0.card ↔ Odd Ap.card) := by
          rw [Nat.odd_iff, Nat.odd_iff, Nat.odd_iff]; omega
        rw [hpar, hE0odd v, hEpodd v]
        simp only [S', Finset.mem_erase]
        by_cases hva : v = a
        · subst hva; simp [ha, hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hb, hva]
          · simp [hva, hvb]
  exact hrec k Vo (by omega)

/-- Helper: select a subset `A ⊆ S` of size `t` with optional forced-in / forced-out elements. -/
lemma exists_subset_avoiding {α : Type*} [DecidableEq α] {S : Finset α} {t : ℕ}
    (u : α) (ht : t ≤ (S.erase u).card) :
    ∃ A ⊆ S, A.card = t ∧ u ∉ A := by
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq ht
  exact ⟨A, hAsub.trans (Finset.erase_subset u S), hAcard, fun hm => (Finset.mem_erase.mp (hAsub hm)).1 rfl⟩

lemma exists_subset_containing {α : Type*} [DecidableEq α] {S : Finset α} {t : ℕ}
    (u : α) (hu : u ∈ S) (ht1 : 1 ≤ t) (ht2 : t ≤ S.card) :
    ∃ A ⊆ S, A.card = t ∧ u ∈ A := by
  have hle : t - 1 ≤ (S.erase u).card := by rw [Finset.card_erase_of_mem hu]; omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hle
  have huB : u ∉ B := fun hm => (Finset.mem_erase.mp (hBsub hm)).1 rfl
  refine ⟨insert u B, Finset.insert_subset hu (hBsub.trans (Finset.erase_subset u S)), ?_, Finset.mem_insert_self u B⟩
  rw [Finset.card_insert_of_notMem huB, hBcard]; omega

lemma exists_subset_containing_avoiding {α : Type*} [DecidableEq α] {S : Finset α} {t : ℕ}
    (u₁ u₂ : α) (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S) (hne : u₁ ≠ u₂)
    (ht1 : 1 ≤ t) (ht2 : t + 1 ≤ S.card) :
    ∃ A ⊆ S, A.card = t ∧ u₁ ∈ A ∧ u₂ ∉ A := by
  have hle : t - 1 ≤ ((S.erase u₁).erase u₂).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hu₂⟩),
        Finset.card_erase_of_mem hu₁]
    omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hle
  have hu1B : u₁ ∉ B := fun hm => (Finset.mem_erase.mp (Finset.mem_erase.mp (hBsub hm)).2).1 rfl
  have hu2B : u₂ ∉ B := fun hm => (Finset.mem_erase.mp (hBsub hm)).1 rfl
  refine ⟨insert u₁ B, Finset.insert_subset hu₁ (hBsub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))),
    ?_, Finset.mem_insert_self u₁ B, ?_⟩
  · rw [Finset.card_insert_of_notMem hu1B, hBcard]; omega
  · simp [hne.symm, hu2B]

/-- Helper for `lemma_edgesbetween`: choose subset `Av ⊆ No v` of size `t v` satisfying path constraints. -/
lemma exists_A_for_vertex {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (α : V → ℤ)
    (hα : ∀ v ∉ R, α v = 2 * (G.degree v : ℤ) - 1 ∨ α v = 2 * (G.degree v : ℤ) ∨
                   α v = 2 * (G.degree v : ℤ) + 1)
    (No : V → Finset V) (t : V → ℕ)
    (ht_eq : ∀ v ∉ R, 2 * (G.degree v : ℤ) + 2 * (t v : ℤ) - ((No v).card : ℤ) = α v)
    (ht_le : ∀ v ∉ R, t v ≤ (No v).card)
    (p : List V) (v : V) :
    ∃ Av : Finset V,
      (v ∉ R → Av ⊆ No v ∧ Av.card = t v ∧
        (∀ (hlen : 3 ≤ p.length) (hp_nd : p.Nodup),
          (v = p[0] → (α v = 2 * (G.degree v : ℤ) + 1 → p[1] ∈ No v → p[1] ∈ Av) ∧
                      (α v ≠ 2 * (G.degree v : ℤ) + 1 → p[1] ∉ Av)) ∧
          (v = p[p.length - 1] →
            (α v = 2 * (G.degree v : ℤ) + 1 → p[p.length - 2] ∈ No v → p[p.length - 2] ∈ Av) ∧
            (α v ≠ 2 * (G.degree v : ℤ) + 1 → p[p.length - 2] ∉ Av)) ∧
          (∀ i (h1 : 0 < i) (h2 : i + 1 < p.length), v = p[i] →
            p[i - 1] ∈ No v → p[i + 1] ∈ No v →
            (p[i - 1] ∈ Av ∧ p[i + 1] ∉ Av) ∨ (p[i - 1] ∉ Av ∧ p[i + 1] ∈ Av)))) := by
  classical
  by_cases hvR : v ∈ R
  · exact ⟨∅, fun h => absurd hvR h⟩
  · by_cases hplen : 3 ≤ p.length ∧ p.Nodup
    · obtain ⟨hlen, hp_nd⟩ := hplen
      have hne_ends : p[0] ≠ p[p.length - 1] := by
        intro e
        have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hp_nd)
          (a₁ := ⟨0, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩) e)
        dsimp only at h; omega
      by_cases hv0 : v = p[0]
      · have hv_not_end : v ≠ p[p.length - 1] := hv0 ▸ hne_ends
        have hv_not_mid : ∀ i (h1 : 0 < i) (h2 : i + 1 < p.length), v ≠ p[i] := by
          intro i h1 h2 e
          have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hp_nd)
            (a₁ := ⟨0, by omega⟩) (a₂ := ⟨i, by omega⟩) (hv0.symm.trans e))
          dsimp only at h; omega
        by_cases hmem1 : p[1] ∈ No v
        · by_cases hplus : α v = 2 * (G.degree v : ℤ) + 1
          · have ht1 : 1 ≤ t v := by
              have hc : 1 ≤ (No v).card := Finset.card_pos.mpr ⟨p[1], hmem1⟩
              have := ht_eq v hvR; omega
            obtain ⟨Av, hsub, hcard, hin⟩ := exists_subset_containing p[1] hmem1 ht1 (ht_le v hvR)
            refine ⟨Av, fun _ => ⟨hsub, hcard, fun _ _ => ⟨?_, ?_, ?_⟩⟩⟩
            · intro _; exact ⟨fun _ _ => hin, fun h => absurd hplus h⟩
            · intro h; exact absurd h hv_not_end
            · intro i h1 h2 h; exact absurd h (hv_not_mid i h1 h2)
          · have htle : t v ≤ ((No v).erase p[1]).card := by
              rw [Finset.card_erase_of_mem hmem1]
              have hc : 1 ≤ (No v).card := Finset.card_pos.mpr ⟨p[1], hmem1⟩
              have := ht_eq v hvR
              rcases hα v hvR with h1 | h2 | h3 <;> omega
            obtain ⟨Av, hsub, hcard, hout⟩ := exists_subset_avoiding p[1] htle
            refine ⟨Av, fun _ => ⟨hsub, hcard, fun _ _ => ⟨?_, ?_, ?_⟩⟩⟩
            · intro _; exact ⟨fun h => absurd h hplus, fun _ => hout⟩
            · intro h; exact absurd h hv_not_end
            · intro i h1 h2 h; exact absurd h (hv_not_mid i h1 h2)
        · obtain ⟨Av, hsub, hcard⟩ := Finset.exists_subset_card_eq (ht_le v hvR)
          refine ⟨Av, fun _ => ⟨hsub, hcard, fun _ _ => ⟨?_, ?_, ?_⟩⟩⟩
          · intro _; exact ⟨fun _ hm => absurd hm hmem1, fun _ hm => hmem1 (hsub hm)⟩
          · intro h; exact absurd h hv_not_end
          · intro i h1 h2 h; exact absurd h (hv_not_mid i h1 h2)
      · by_cases hvend : v = p[p.length - 1]
        · have hv_not_mid : ∀ i (h1 : 0 < i) (h2 : i + 1 < p.length), v ≠ p[i] := by
            intro i h1 h2 e
            have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hp_nd)
              (a₁ := ⟨p.length - 1, by omega⟩) (a₂ := ⟨i, by omega⟩) (hvend.symm.trans e))
            dsimp only at h; omega
          by_cases hmem2 : p[p.length - 2] ∈ No v
          · by_cases hplus : α v = 2 * (G.degree v : ℤ) + 1
            · have ht1 : 1 ≤ t v := by
                have hc : 1 ≤ (No v).card := Finset.card_pos.mpr ⟨p[p.length - 2], hmem2⟩
                have := ht_eq v hvR; omega
              obtain ⟨Av, hsub, hcard, hin⟩ := exists_subset_containing p[p.length - 2] hmem2 ht1 (ht_le v hvR)
              refine ⟨Av, fun _ => ⟨hsub, hcard, fun _ _ => ⟨?_, ?_, ?_⟩⟩⟩
              · intro h; exact absurd h hv0
              · intro _; exact ⟨fun _ _ => hin, fun h => absurd hplus h⟩
              · intro i h1 h2 h; exact absurd h (hv_not_mid i h1 h2)
            · have htle : t v ≤ ((No v).erase p[p.length - 2]).card := by
                rw [Finset.card_erase_of_mem hmem2]
                have hc : 1 ≤ (No v).card := Finset.card_pos.mpr ⟨p[p.length - 2], hmem2⟩
                have := ht_eq v hvR
                rcases hα v hvR with h1 | h2 | h3 <;> omega
              obtain ⟨Av, hsub, hcard, hout⟩ := exists_subset_avoiding p[p.length - 2] htle
              refine ⟨Av, fun _ => ⟨hsub, hcard, fun _ _ => ⟨?_, ?_, ?_⟩⟩⟩
              · intro h; exact absurd h hv0
              · intro _; exact ⟨fun h => absurd h hplus, fun _ => hout⟩
              · intro i h1 h2 h; exact absurd h (hv_not_mid i h1 h2)
          · obtain ⟨Av, hsub, hcard⟩ := Finset.exists_subset_card_eq (ht_le v hvR)
            refine ⟨Av, fun _ => ⟨hsub, hcard, fun _ _ => ⟨?_, ?_, ?_⟩⟩⟩
            · intro h; exact absurd h hv0
            · intro _; exact ⟨fun _ hm => absurd hm hmem2, fun _ hm => hmem2 (hsub hm)⟩
            · intro i h1 h2 h; exact absurd h (hv_not_mid i h1 h2)
        · by_cases hmid : ∃ i : ℕ, ∃ h1 : 0 < i, ∃ h2 : i + 1 < p.length, v = p[i]
          · obtain ⟨i0, h10, h20, hvi0⟩ := hmid
            have hi_uniq : ∀ i (h1 : 0 < i) (h2 : i + 1 < p.length), v = p[i] → i = i0 := by
              intro i h1 h2 e
              have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hp_nd)
                (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i0, by omega⟩) (e.symm.trans hvi0))
              simpa using h
            by_cases hboth : p[i0 - 1] ∈ No v ∧ p[i0 + 1] ∈ No v
            · have hne12 : p[i0 - 1]'(by omega) ≠ p[i0 + 1]'(by omega) := by
                intro e
                have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hp_nd)
                  (a₁ := ⟨i0 - 1, by omega⟩) (a₂ := ⟨i0 + 1, by omega⟩) e)
                dsimp only at h; omega
              have hcard2 : 2 ≤ (No v).card :=
                Finset.one_lt_card.mpr ⟨_, hboth.1, _, hboth.2, hne12⟩
              have ht1 : 1 ≤ t v := by
                have := ht_eq v hvR; rcases hα v hvR with h1 | h2 | h3 <;> omega
              have ht2 : t v + 1 ≤ (No v).card := by
                have := ht_eq v hvR; rcases hα v hvR with h1 | h2 | h3 <;> omega
              obtain ⟨Av, hsub, hcard, hin1, hout2⟩ :=
                exists_subset_containing_avoiding p[i0 - 1] p[i0 + 1] hboth.1 hboth.2 hne12 ht1 ht2
              refine ⟨Av, fun _ => ⟨hsub, hcard, fun _ _ => ⟨?_, ?_, ?_⟩⟩⟩
              · intro h; exact absurd h hv0
              · intro h; exact absurd h hvend
              · intro i h1 h2 heq _ _
                have := hi_uniq i h1 h2 heq
                subst this
                exact Or.inl ⟨hin1, hout2⟩
            · obtain ⟨Av, hsub, hcard⟩ := Finset.exists_subset_card_eq (ht_le v hvR)
              refine ⟨Av, fun _ => ⟨hsub, hcard, fun _ _ => ⟨?_, ?_, ?_⟩⟩⟩
              · intro h; exact absurd h hv0
              · intro h; exact absurd h hvend
              · intro i h1 h2 heq hm1 hm2
                have := hi_uniq i h1 h2 heq
                subst this
                exact absurd ⟨hm1, hm2⟩ hboth
          · obtain ⟨Av, hsub, hcard⟩ := Finset.exists_subset_card_eq (ht_le v hvR)
            refine ⟨Av, fun _ => ⟨hsub, hcard, fun _ _ => ⟨?_, ?_, ?_⟩⟩⟩
            · intro h; exact absurd h hv0
            · intro h; exact absurd h hvend
            · intro i h1 h2 heq; exact absurd ⟨i, h1, h2, heq⟩ hmid
    · obtain ⟨Av, hsub, hcard⟩ := Finset.exists_subset_card_eq (ht_le v hvR)
      refine ⟨Av, fun _ => ⟨hsub, hcard, fun hlen hp_nd => absurd ⟨hlen, hp_nd⟩ hplen⟩⟩

/-- Symmetric bipartite edge weighting defined from a T-join `E` and subset family `A`. -/
def mkBipWeight {V : Type} [DecidableEq V] (R : Finset V) (E : V → V → Bool) (A : V → Finset V) :
    Sym2 V → ℕ :=
  let wfn (u v : V) : ℕ :=
    if u ∉ R ∧ v ∈ R then
      if E u v = true then (if v ∈ A u then 3 else 1) else 2
    else if v ∉ R ∧ u ∈ R then
      if E v u = true then (if u ∈ A v then 3 else 1) else 2
    else 2
  sym2OfFn wfn (fun u v => by dsimp only [wfn]; by_cases hu : u ∈ R <;> by_cases hv : v ∈ R <;> simp [hu, hv])

lemma mkBipWeight_cross {V : Type} [DecidableEq V] (R : Finset V) (E : V → V → Bool) (A : V → Finset V)
    {u v : V} (hu : u ∉ R) (hv : v ∈ R) :
    mkBipWeight R E A s(u, v) = if E u v = true then (if v ∈ A u then 3 else 1) else 2 := by
  change (if u ∉ R ∧ v ∈ R then _ else _) = _
  rw [if_pos ⟨hu, hv⟩]

lemma mkBipWeight_val {V : Type} [DecidableEq V] (R : Finset V) (E : V → V → Bool) (A : V → Finset V)
    (e : Sym2 V) : mkBipWeight R E A e = 1 ∨ mkBipWeight R E A e = 2 ∨ mkBipWeight R E A e = 3 := by
  induction e using Sym2.ind with
  | _ u v =>
    unfold mkBipWeight
    rw [sym2OfFn_mk]
    split_ifs <;> simp

/-- Path properties `(iv)-(vi)` of `mkBipWeight` for `lemma_edgesbetween`. -/
lemma mkBipWeight_path_props {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (hbip : ∀ u v, G.Adj u v → (u ∈ R ↔ v ∉ R))
    (α : V → ℤ) (E : V → V → Bool) (A : V → Finset V) (p : List V)
    (hA : ∀ v ∉ R,
      ∀ (hlen : 3 ≤ p.length) (hp_nd : p.Nodup),
        (v = p[0] → (α v = 2 * (G.degree v : ℤ) + 1 → p[1] ∈ Finset.univ.filter (fun u => E v u = true) → p[1] ∈ A v) ∧
                    (α v ≠ 2 * (G.degree v : ℤ) + 1 → p[1] ∉ A v)) ∧
        (v = p[p.length - 1] →
          (α v = 2 * (G.degree v : ℤ) + 1 → p[p.length - 2] ∈ Finset.univ.filter (fun u => E v u = true) → p[p.length - 2] ∈ A v) ∧
          (α v ≠ 2 * (G.degree v : ℤ) + 1 → p[p.length - 2] ∉ A v)) ∧
        (∀ i (h1 : 0 < i) (h2 : i + 1 < p.length), v = p[i] →
          p[i - 1] ∈ Finset.univ.filter (fun u => E v u = true) →
          p[i + 1] ∈ Finset.univ.filter (fun u => E v u = true) →
          (p[i - 1] ∈ A v ∧ p[i + 1] ∉ A v) ∨ (p[i - 1] ∉ A v ∧ p[i + 1] ∈ A v)))
    (hlen : 3 ≤ p.length) (hp_nd : p.Nodup)
    (hp_adj : ∀ i (hi : i + 1 < p.length), G.Adj p[i] p[i + 1])
    (hp0 : p[0]'(by omega) ∉ R) (hpend : p[p.length - 1]'(by omega) ∉ R) :
    let w := mkBipWeight R E A
    ((α p[0] = 2 * (G.degree p[0] : ℤ) + 1 → w s(p[0], p[1]) ≠ 1) ∧
     (α p[0] ≠ 2 * (G.degree p[0] : ℤ) + 1 → w s(p[0], p[1]) ≠ 3)) ∧
    (∀ i (h1 : 0 < i) (h2 : i + 1 < p.length), p[i] ∉ R →
      w s(p[i - 1], p[i]) + w s(p[i], p[i + 1]) = 3 ∨
      w s(p[i - 1], p[i]) + w s(p[i], p[i + 1]) = 4 ∨
      w s(p[i - 1], p[i]) + w s(p[i], p[i + 1]) = 5) ∧
    ((α p[p.length - 1] = 2 * (G.degree p[p.length - 1] : ℤ) + 1 → w s(p[p.length - 2], p[p.length - 1]) ≠ 1) ∧
     (α p[p.length - 1] ≠ 2 * (G.degree p[p.length - 1] : ℤ) + 1 → w s(p[p.length - 2], p[p.length - 1]) ≠ 3)) := by
  have hp1R : p[1] ∈ R := by
    by_contra h; exact hp0 ((hbip p[0] p[1] (hp_adj 0 (by omega))).mpr h)
  have hpm2R : p[p.length - 2] ∈ R := by
    have hadj := hp_adj (p.length - 2) (by omega)
    have hpeq : p[p.length - 2 + 1]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
    rw [hpeq] at hadj
    exact (hbip p[p.length - 2] p[p.length - 1] hadj).mpr hpend
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h0, _, _⟩ := hA p[0] hp0 hlen hp_nd
    obtain ⟨h0in, h0out⟩ := h0 rfl
    rw [mkBipWeight_cross R E A hp0 hp1R]
    constructor
    · intro hplus
      by_cases hE : E p[0] p[1] = true
      · have hm : p[1] ∈ Finset.univ.filter (fun u => E p[0] u = true) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩
        rw [if_pos hE, if_pos (h0in hplus hm)]; decide
      · rw [if_neg hE]; decide
    · intro hne
      by_cases hE : E p[0] p[1] = true
      · rw [if_pos hE, if_neg (h0out hne)]; decide
      · rw [if_neg hE]; decide
  · intro i h1 h2 hpiR
    obtain ⟨_, _, hmid⟩ := hA p[i] hpiR hlen hp_nd
    have hadj_prev : G.Adj p[i - 1] p[i] := by
      have hpeq : p[i - 1 + 1]'(by omega) = p[i]'(by omega) := by congr 1; omega
      rw [← hpeq]; exact hp_adj (i - 1) (by omega)
    have hadj_next : G.Adj p[i] p[i + 1] := hp_adj i h2
    have hp_prevR : p[i - 1] ∈ R := (hbip _ _ hadj_prev).mpr hpiR
    have hp_nextR : p[i + 1] ∈ R := by
      by_contra h; exact hpiR ((hbip _ _ hadj_next).mpr h)
    rw [Sym2.eq_swap (a := p[i - 1]) (b := p[i]),
        mkBipWeight_cross R E A hpiR hp_prevR, mkBipWeight_cross R E A hpiR hp_nextR]
    by_cases hE1 : E p[i] p[i - 1] = true <;> by_cases hE2 : E p[i] p[i + 1] = true
    · have hm1 : p[i - 1] ∈ Finset.univ.filter (fun u => E p[i] u = true) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE1⟩
      have hm2 : p[i + 1] ∈ Finset.univ.filter (fun u => E p[i] u = true) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE2⟩
      rw [if_pos hE1, if_pos hE2]
      rcases hmid i h1 h2 rfl hm1 hm2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [if_pos ha, if_neg hb]; decide
      · rw [if_neg ha, if_pos hb]; decide
    · rw [if_pos hE1, if_neg hE2]; split_ifs <;> decide
    · rw [if_neg hE1, if_pos hE2]; split_ifs <;> decide
    · rw [if_neg hE1, if_neg hE2]; decide
  · obtain ⟨_, he, _⟩ := hA p[p.length - 1] hpend hlen hp_nd
    obtain ⟨he_in, he_out⟩ := he rfl
    rw [Sym2.eq_swap (a := p[p.length - 2]) (b := p[p.length - 1]), mkBipWeight_cross R E A hpend hpm2R]
    constructor
    · intro hplus
      by_cases hE : E p[p.length - 1] p[p.length - 2] = true
      · have hm : p[p.length - 2] ∈ Finset.univ.filter (fun u => E p[p.length - 1] u = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩
        rw [if_pos hE, if_pos (he_in hplus hm)]; decide
      · rw [if_neg hE]; decide
    · intro hne
      by_cases hE : E p[p.length - 1] p[p.length - 2] = true
      · rw [if_pos hE, if_neg (he_out hne)]; decide
      · rw [if_neg hE]; decide

/-- Lemma 4 (`lemma:edgesbetween` in Keusch 2023): bipartite edge weighting matching `α` on `Rᶜ`,
prescribed parities `R'` on `R`, and path properties `(iv)-(vi)` on an optional simple path `p`. -/
lemma lemma_edgesbetween {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (hconn : G.Connected)
    (hbip : ∀ u v, G.Adj u v → (u ∈ R ↔ v ∉ R))
    (α : V → ℤ)
    (hα : ∀ v ∉ R, α v = 2 * (G.degree v : ℤ) - 1 ∨ α v = 2 * (G.degree v : ℤ) ∨
                   α v = 2 * (G.degree v : ℤ) + 1)
    (R' : Finset V) (hR'sub : R' ⊆ R)
    (hpar : Even ((R'.card : ℤ) + ∑ v ∈ Rᶜ, α v))
    (p : List V)
    (hp : p = [] ∨ (∃ (h3 : 3 ≤ p.length), p.Nodup ∧
      (∀ i (hi : i + 1 < p.length), G.Adj p[i] p[i + 1]) ∧
      p[0]'(by omega) ∉ R ∧ p[p.length - 1]'(by omega) ∉ R)) :
    ∃ w : Sym2 V → ℕ,
      (∀ e ∈ G.edgeSet, w e = 1 ∨ w e = 2 ∨ w e = 3) ∧
      (∀ v ∈ R, Odd (wDeg G w v) ↔ v ∈ R') ∧
      (∀ v ∉ R, (wDeg G w v : ℤ) = α v) ∧
      (∀ (hlen : 3 ≤ p.length),
        ((α p[0] = 2 * (G.degree p[0] : ℤ) + 1 → w s(p[0], p[1]) ≠ 1) ∧
         (α p[0] ≠ 2 * (G.degree p[0] : ℤ) + 1 → w s(p[0], p[1]) ≠ 3)) ∧
        (∀ i (h1 : 0 < i) (h2 : i + 1 < p.length), p[i] ∉ R →
          w s(p[i - 1], p[i]) + w s(p[i], p[i + 1]) = 3 ∨
          w s(p[i - 1], p[i]) + w s(p[i], p[i + 1]) = 4 ∨
          w s(p[i - 1], p[i]) + w s(p[i], p[i + 1]) = 5) ∧
        ((α p[p.length - 1] = 2 * (G.degree p[p.length - 1] : ℤ) + 1 → w s(p[p.length - 2], p[p.length - 1]) ≠ 1) ∧
         (α p[p.length - 1] ≠ 2 * (G.degree p[p.length - 1] : ℤ) + 1 → w s(p[p.length - 2], p[p.length - 1]) ≠ 3))) := by
  classical
  let Bo : Finset V := Rᶜ.filter (fun v => Odd (α v))
  let Vo : Finset V := R' ∪ Bo
  have hdisj : Disjoint R' Bo := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp hv2).1) (hR'sub hv1)
  have hVo_even : Even Vo.card := by
    rw [Finset.card_union_of_disjoint hdisj]
    have hsum_mod : (∑ v ∈ Rᶜ, α v) % 2 = (Bo.card : ℤ) % 2 := by
      have h1 : (∑ v ∈ Rᶜ, α v) % 2 = (∑ v ∈ Rᶜ, (α v % 2)) % 2 := by
        rw [Finset.sum_int_mod]
      rw [h1]
      have h2 : ∑ v ∈ Rᶜ, (α v % 2) = (Bo.card : ℤ) := by
        have hterm : ∀ v ∈ Rᶜ, α v % 2 = if Odd (α v) then (1 : ℤ) else 0 := by
          intro v _
          by_cases ho : Odd (α v)
          · obtain ⟨q, hq⟩ := ho; rw [if_pos ⟨q, hq⟩]; omega
          · rw [if_neg ho]
            have he : Even (α v) := Int.even_or_odd (α v) |>.resolve_right ho
            obtain ⟨q, hq⟩ := he; omega
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
        simp [Bo]
      rw [h2]
    obtain ⟨q, hq⟩ := hpar
    rw [Nat.even_iff]
    omega
  obtain ⟨E, hEsym, hEadj, hEodd⟩ := exists_tjoin G hconn Vo hVo_even
  let No (v : V) : Finset V := Finset.univ.filter (fun u => E v u = true)
  have hNo_sub : ∀ v, No v ⊆ G.neighborFinset v := fun v u hu =>
    (G.mem_neighborFinset v u).mpr (hEadj v u (Finset.mem_filter.mp hu).2)
  have hNo_odd : ∀ v ∉ R, Odd (No v).card ↔ Odd (α v) := by
    intro v hv
    rw [hEodd v]
    simp only [Vo, Bo, Finset.mem_union, Finset.mem_filter, Finset.mem_compl, hv, not_false_eq_true, true_and]
    exact ⟨fun h => h.resolve_left (fun h' => hv (hR'sub h')), Or.inr⟩
  -- Target number `t v` of weight-3 edges among `No v` for `v ∉ R`
  let t (v : V) : ℕ :=
    if α v = 2 * (G.degree v : ℤ) - 1 then ((No v).card - 1) / 2
    else if α v = 2 * (G.degree v : ℤ) + 1 then ((No v).card + 1) / 2
    else (No v).card / 2
  have ht_eq : ∀ v ∉ R, 2 * (G.degree v : ℤ) + 2 * (t v : ℤ) - ((No v).card : ℤ) = α v := by
    intro v hv
    have ho := hNo_odd v hv
    rcases hα v hv with h1 | h2 | h3
    · have hodd : Odd (No v).card := ho.mpr ⟨G.degree v - 1, by omega⟩
      obtain ⟨q, hq⟩ := hodd
      dsimp only [t]; rw [if_pos h1]; omega
    · have hev : ¬ Odd (No v).card := by
        intro h; obtain ⟨q, hq⟩ := ho.mp h; omega
      have hne1 : α v ≠ 2 * (G.degree v : ℤ) - 1 := by omega
      have hne3 : α v ≠ 2 * (G.degree v : ℤ) + 1 := by omega
      dsimp only [t]; rw [if_neg hne1, if_neg hne3]
      rw [Nat.not_odd_iff_even] at hev; obtain ⟨q, hq⟩ := hev; omega
    · have hodd : Odd (No v).card := ho.mpr ⟨G.degree v, by omega⟩
      obtain ⟨q, hq⟩ := hodd
      have hne1 : α v ≠ 2 * (G.degree v : ℤ) - 1 := by omega
      dsimp only [t]; rw [if_neg hne1, if_pos h3]; omega
  have ht_le : ∀ v ∉ R, t v ≤ (No v).card := by
    intro v hv
    have := ht_eq v hv
    have hle := hα v hv
    omega
  -- Choose `A v ⊆ No v` of size `t v` respecting path constraints when `3 ≤ p.length`
  obtain ⟨A, hA⟩ := Classical.axiomOfChoice (fun v => exists_A_for_vertex G R α hα No t ht_eq ht_le p v)
  let w : Sym2 V → ℕ := mkBipWeight R E A
  refine ⟨w, fun e _ => mkBipWeight_val R E A e, ?_, ?_, ?_⟩
  · -- Parity on `R`
    intro v hvR
    have hmod : wDeg G w v % 2 = (No v).card % 2 := by
      unfold wDeg
      have hterm : ∀ u ∈ G.neighborFinset v, w s(v, u) % 2 = if E v u = true then 1 else 0 := by
        intro u hu
        have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
        have huR : u ∉ R := (hbip v u hvu).mp hvR
        rw [Sym2.eq_swap]
        dsimp only [w]
        rw [mkBipWeight_cross R E A huR hvR, hEsym u v]
        split_ifs <;> decide
      rw [Finset.sum_nat_mod, Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfeq : (G.neighborFinset v).filter (fun u => E v u = true) = No v := by
        ext u
        simp only [No, Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset]
        exact ⟨fun h => h.2, fun h => ⟨hEadj v u h, h⟩⟩
      rw [hfeq, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Nat.odd_iff, hmod, ← Nat.odd_iff, hEodd v]
    simp only [Vo, Bo, Finset.mem_union, Finset.mem_filter, Finset.mem_compl, hvR, not_true_eq_false, false_and, or_false]
  · -- Exact weighted degree `α v` on `Rᶜ`
    intro v hvR
    obtain ⟨hAsub, hAcard, _⟩ := hA v hvR
    have hdiff : (wDeg G w v : ℤ) - 2 * (G.degree v : ℤ) =
        ∑ u ∈ G.neighborFinset v, ((w s(v, u) : ℤ) - 2) := by
      unfold wDeg
      rw [← G.card_neighborFinset_eq_degree, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      simp [mul_comm]
    have hterm : ∀ u ∈ G.neighborFinset v,
        ((w s(v, u) : ℤ) - 2) = (if u ∈ A v then (1 : ℤ) else 0) -
          (if u ∈ No v \ A v then (1 : ℤ) else 0) := by
      intro u hu
      have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
      have huR : u ∈ R := by by_contra h; exact hvR ((hbip v u hvu).mpr h)
      dsimp only [w]
      rw [mkBipWeight_cross R E A hvR huR]
      by_cases hE : E v u = true
      · have huNo : u ∈ No v := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hE⟩
        rw [if_pos hE]
        by_cases huA : u ∈ A v
        · simp [huA, Finset.mem_sdiff]
        · simp [huA, huNo, Finset.mem_sdiff]
      · have huNo : u ∉ No v := fun hm => hE (Finset.mem_filter.mp hm).2
        have huA : u ∉ A v := fun hm => huNo (hAsub hm)
        rw [if_neg hE]
        simp [huA, huNo, Finset.mem_sdiff]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at hdiff
    have hf1 : (G.neighborFinset v).filter (fun u => u ∈ A v) = A v := by
      ext u; simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hNo_sub v (hAsub h), h⟩⟩
    have hf2 : (G.neighborFinset v).filter (fun u => u ∈ No v \ A v) = No v \ A v := by
      ext u; simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hNo_sub v (Finset.mem_sdiff.mp h).1, h⟩⟩
    rw [hf1, hf2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at hdiff
    have hsdiff_card : (No v \ A v).card + (A v).card = (No v).card :=
      Finset.card_sdiff_add_card_eq_card hAsub
    have hteq := ht_eq v hvR
    rw [hAcard] at hdiff hsdiff_card
    omega
  · -- Path properties `(iv)-(vi)`
    intro hlen
    rcases hp with rfl | ⟨_, hp_nd, hp_adj, hp0, hpend⟩
    · simp at hlen
    exact mkBipWeight_path_props G R hbip α E A p (fun v hv => (hA v hv).2.2) hlen hp_nd hp_adj hp0 hpend

end LemmaEdgesBetween

/-! ### Section 5: The three base lemmas (`basicsituation`, `remainingvertex`, `rearranging`) -/

section BaseLemmas

/-- A good `R`-`B`-partition of `G` (where `B = Rᶜ`): `R` is independent, `bipGraph G R` is
connected, and `|B|` is even. -/
def GoodPartition {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (R : Finset V) : Prop :=
  (∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v) ∧
  (bipGraph G R).Connected ∧
  Even (Rᶜ : Finset V).card

/-- Helper: splitting `wDeg G w v` over edges inside `B` vs crossing to `Bᶜ`. -/
lemma wDeg_split {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) (B : Finset V) (v : V) :
    wDeg G w v =
      (∑ u ∈ (G.neighborFinset v).filter (· ∈ B), w s(v, u)) +
      (∑ u ∈ (G.neighborFinset v).filter (· ∉ B), w s(v, u)) := by
  unfold wDeg
  exact (Finset.sum_filter_add_sum_filter_not (G.neighborFinset v) (· ∈ B) (fun u => w s(v, u))).symm

/-- Lemma 5 (`lemma:basicsituation` in Keusch 2023). -/
lemma lemma_basicsituation {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (hgood : GoodPartition G R) :
    ∃ w : Sym2 V → ℕ, IsProper123 G w ∧ ∀ v : V, Even (wDeg G w v) ↔ v ∈ R := by
  classical
  obtain ⟨hRind, hBconn, hBeven⟩ := hgood
  let B : Finset V := Rᶜ
  let GB : SimpleGraph {v : V // v ∈ B} := G.induce (B : Set V)
  let h : {v : V // v ∈ B} → ℕ := fun v => 2 * ((bipGraph G R).degree v.1)
  have heven : ∀ v : {v : V // v ∈ B}, Even (h v) := fun v => ⟨(bipGraph G R).degree v.1, by dsimp [h]; omega⟩
  obtain ⟨w1, f, hw1_val, hf_odd, hf_prop, hdiff⟩ := lemma_weighting GB h heven
  let wDegB (v : {v : V // v ∈ B}) : ℕ := wDeg GB w1 v
  let α : V → ℤ := fun v =>
    if hv : v ∈ B then f ⟨v, hv⟩ - (wDegB ⟨v, hv⟩ : ℤ) else 0
  have hα_range : ∀ v ∉ R,
      α v = 2 * ((bipGraph G R).degree v : ℤ) - 1 ∨
      α v = 2 * ((bipGraph G R).degree v : ℤ) ∨
      α v = 2 * ((bipGraph G R).degree v : ℤ) + 1 := by
    intro v hvR
    have hvB : v ∈ B := Finset.mem_compl.mpr hvR
    have hd := hdiff ⟨v, hvB⟩
    dsimp only [α, wDegB, h] at hd ⊢
    rw [dif_pos hvB]
    rw [abs_eq (by omega)] at hd
    rcases hd with hd | hd
    · left; omega
    · right; right; omega
  have hα_odd : ∀ v ∈ B, Odd (α v) := by
    intro v hvB
    have hd := hdiff ⟨v, hvB⟩
    dsimp only [α, wDegB, h] at hd ⊢
    rw [dif_pos hvB]
    rw [abs_eq (by omega)] at hd
    rcases hd with hd | hd
    · exact ⟨((bipGraph G R).degree v : ℤ) - 1, by omega⟩
    · exact ⟨((bipGraph G R).degree v : ℤ), by omega⟩
  have hpar : Even (((∅ : Finset V).card : ℤ) + ∑ v ∈ Rᶜ, α v) := by
    simp only [Finset.card_empty, Nat.cast_zero, zero_add]
    have hmod : (∑ v ∈ Rᶜ, α v) % 2 = ((Rᶜ : Finset V).card : ℤ) % 2 := by
      rw [Finset.sum_int_mod]
      have hterm : ∀ v ∈ Rᶜ, α v % 2 = 1 := by
        intro v hv
        obtain ⟨q, hq⟩ := hα_odd v hv
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    obtain ⟨q, hq⟩ := hBeven
    exact ⟨(∑ v ∈ Rᶜ, α v) / 2, by omega⟩
  obtain ⟨w2, hw2_val, hw2_R, hw2_B, _⟩ :=
    lemma_edgesbetween (bipGraph G R) R hBconn (fun _ _ hab => hab.2) α hα_range ∅
      (Finset.empty_subset R) hpar [] (Or.inl rfl)
  -- Combine `w1` on `E(B)` and `w2` on `E(R, B)`
  let wfn (u v : V) : ℕ :=
    if h : u ∈ B ∧ v ∈ B then w1 s(⟨u, h.1⟩, ⟨v, h.2⟩) else w2 s(u, v)
  have hwfn_sym : ∀ u v, wfn u v = wfn v u := by
    intro u v
    dsimp only [wfn]
    by_cases h : u ∈ B ∧ v ∈ B
    · have h' : v ∈ B ∧ u ∈ B := ⟨h.2, h.1⟩
      rw [dif_pos h, dif_pos h', Sym2.eq_swap]
    · have h' : ¬ (v ∈ B ∧ u ∈ B) := fun e => h ⟨e.2, e.1⟩
      rw [dif_neg h, dif_neg h', Sym2.eq_swap]
  let w : Sym2 V → ℕ := sym2OfFn wfn hwfn_sym
  -- Compute `wDeg G w v` on `R` and on `B`
  have hwDeg_R : ∀ v ∈ R, wDeg G w v = wDeg (bipGraph G R) w2 v := by
    intro v hvR
    have hvB : v ∉ B := by simpa [B] using hvR
    unfold wDeg
    have hnb : G.neighborFinset v = (bipGraph G R).neighborFinset v := by
      ext u
      rw [mem_neighborFinset, mem_neighborFinset]
      dsimp only [bipGraph]
      exact ⟨fun huv => ⟨huv, ⟨fun _ huR => hRind v hvR u huR huv, fun _ => hvR⟩⟩, fun h => h.1⟩
    rw [hnb]
    refine Finset.sum_congr rfl fun u _ => ?_
    change wfn v u = w2 s(v, u)
    dsimp only [wfn]
    rw [dif_neg (fun h => hvB h.1)]
  have hwDeg_B : ∀ (v : {v : V // v ∈ B}), (wDeg G w v.1 : ℤ) = f v := by
    rintro ⟨v, hvB⟩
    have hvR : v ∉ R := Finset.mem_compl.mp hvB
    rw [wDeg_split G w B v]
    have hpartB : ∑ u ∈ (G.neighborFinset v).filter (· ∈ B), w s(v, u) = wDeg GB w1 ⟨v, hvB⟩ := by
      unfold wDeg
      refine Finset.sum_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).2⟩) ?_ ?_ ?_ ?_
      · intro u hu
        exact (GB.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hu).1)
      · intro u1 _ u2 _ h; exact congrArg Subtype.val h
      · intro b hb
        exact ⟨b.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((GB.mem_neighborFinset _ _).mp hb), b.2⟩, Subtype.ext rfl⟩
      · intro u hu
        have huB : u ∈ B := (Finset.mem_filter.mp hu).2
        change wfn v u = w1 s(⟨v, hvB⟩, ⟨u, huB⟩)
        dsimp only [wfn]
        rw [dif_pos ⟨hvB, huB⟩]
    have hpartR : ∑ u ∈ (G.neighborFinset v).filter (· ∉ B), w s(v, u) = wDeg (bipGraph G R) w2 v := by
      unfold wDeg
      have hfeq : (G.neighborFinset v).filter (· ∉ B) = (bipGraph G R).neighborFinset v := by
        ext u
        rw [Finset.mem_filter, mem_neighborFinset, mem_neighborFinset]
        dsimp only [bipGraph, B]
        simp only [Finset.mem_compl, not_not]
        exact ⟨fun ⟨huv, huR⟩ => ⟨huv, by tauto⟩, fun ⟨huv, hb⟩ => ⟨huv, by tauto⟩⟩
      rw [hfeq]
      refine Finset.sum_congr rfl fun u hu => ?_
      have huR : u ∈ R := by
        have := ((bipGraph G R).mem_neighborFinset v u).mp hu
        dsimp only [bipGraph] at this
        tauto
      have huB : u ∉ B := by simpa [B] using huR
      change wfn v u = w2 s(v, u)
      dsimp only [wfn]
      rw [dif_neg (fun h => huB h.2)]
    rw [hpartB, hpartR, Nat.cast_add, hw2_B v hvR]
    dsimp only [α, wDegB]
    rw [dif_pos hvB]
    omega
  have heven_iff : ∀ v : V, Even (wDeg G w v) ↔ v ∈ R := by
    intro v
    by_cases hvR : v ∈ R
    · simp only [hvR, iff_true]
      rw [hwDeg_R v hvR, ← Nat.not_odd_iff_even, hw2_R v hvR]
      exact Finset.notMem_empty v
    · simp only [hvR, iff_false]
      have hvB : v ∈ B := Finset.mem_compl.mpr hvR
      have hfv : (wDeg G w v : ℤ) = f ⟨v, hvB⟩ := hwDeg_B ⟨v, hvB⟩
      obtain ⟨q, hq⟩ := hf_odd ⟨v, hvB⟩
      intro ⟨r, hr⟩
      rw [← hfv] at hq
      omega
  refine ⟨w, ⟨?_, ?_⟩, heven_iff⟩
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp he
      change wfn u v = 1 ∨ wfn u v = 2 ∨ wfn u v = 3
      dsimp only [wfn]
      by_cases h : u ∈ B ∧ v ∈ B
      · rw [dif_pos h]; exact hw1_val s(⟨u, h.1⟩, ⟨v, h.2⟩) huv
      · rw [dif_neg h]
        have hbip_uv : (bipGraph G R).Adj u v := by
          refine ⟨huv, ?_⟩
          by_cases huR : u ∈ R
          · have hvR : v ∉ R := fun hv => hRind u huR v hv huv
            tauto
          · have hvR : v ∈ R := by
              by_contra hv; exact h ⟨Finset.mem_compl.mpr huR, Finset.mem_compl.mpr hv⟩
            tauto
        exact hw2_val s(u, v) hbip_uv
  · intro u v huv heq
    by_cases huR : u ∈ R
    · have hvR : v ∉ R := fun hv => hRind u huR v hv huv
      have he1 : Even (wDeg G w u) := (heven_iff u).mpr huR
      have he2 : ¬ Even (wDeg G w v) := fun h => hvR ((heven_iff v).mp h)
      exact he2 (heq ▸ he1)
    · by_cases hvR : v ∈ R
      · have he1 : ¬ Even (wDeg G w u) := fun h => huR ((heven_iff u).mp h)
        have he2 : Even (wDeg G w v) := (heven_iff v).mpr hvR
        exact he1 (heq.symm ▸ he2)
      · have huB : u ∈ B := Finset.mem_compl.mpr huR
        have hvB : v ∈ B := Finset.mem_compl.mpr hvR
        have hfu := hwDeg_B ⟨u, huB⟩
        have hfv := hwDeg_B ⟨v, hvB⟩
        have hfeq : f ⟨u, huB⟩ = f ⟨v, hvB⟩ := by rw [← hfu, ← hfv, heq]
        exact hf_prop ⟨u, huB⟩ ⟨v, hvB⟩ huv hfeq

/-- Normalized reweighting lemma for `lemma_remainingvertex`: given `k ≥ 2` integers `a : Fin k → ℤ`,
there exists a subset `I ⊆ Fin k` such that shifting `a i` by `+1` for `i ∈ I` makes every entry
different from `|I|`. -/
lemma reweight_subset {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℤ) :
    ∃ I : Finset (Fin k), ∀ i : Fin k,
      (I.card : ℤ) ≠ a i + if i ∈ I then 1 else 0 := by
  classical
  -- Sort `Fin k` by `a`: find an equivalence `e : Fin k ≃ Fin k` with `a (e i)` monotone!
  have hsort : ∃ e : Fin k ≃ Fin k, Monotone (fun i => a (e i)) := by
    let l : List (Fin k) := (Finset.univ : Finset (Fin k)).toList.mergeSort (fun x y => decide (a x ≤ a y))
    have hperm : l.Perm (Finset.univ : Finset (Fin k)).toList := List.mergeSort_perm _ _
    have hnd : l.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
    have hlen : l.length = k := by
      rw [hperm.length_eq, Finset.length_toList, Finset.card_fin]
    have hpair : l.Pairwise (fun x y => decide (a x ≤ a y) = true) :=
      List.pairwise_mergeSort (le := fun x y => decide (a x ≤ a y))
        (by intro x y z h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
        (by intro x y; by_cases h : a x ≤ a y; simp [h]; simp [h]; omega) _
    let f : Fin k → Fin k := fun i => l[i.val]'(by omega)
    have hfinj : Function.Injective f := by
      intro i j hij
      apply Fin.ext
      have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hij)
      simpa using h
    let e : Fin k ≃ Fin k := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hfinj)
    refine ⟨e, fun i j hij => ?_⟩
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_refl _
    · have h := (List.pairwise_iff_getElem.mp hpair) i.val j.val (by omega) (by omega) hlt
      simpa [e, f] using h
  obtain ⟨e, hmono⟩ := hsort
  let b : Fin k → ℤ := fun i => a (e i)
  suffices hgoal : ∃ J : Finset (Fin k), ∀ i : Fin k, (J.card : ℤ) ≠ b i + if i ∈ J then 1 else 0 by
    obtain ⟨J, hJ⟩ := hgoal
    refine ⟨J.image e, fun i => ?_⟩
    rw [Finset.card_image_of_injective J e.injective]
    have h := hJ (e.symm i)
    have hmem : i ∈ J.image e ↔ e.symm i ∈ J := by
      simp only [Finset.mem_image]
      exact ⟨fun ⟨j, hj, heq⟩ => by rw [← heq]; simpa using hj, fun hj => ⟨e.symm i, hj, e.apply_symm_apply i⟩⟩
    simpa [b, hmem] using h
  -- Check if `0` appears among `b i`
  by_cases h0 : ∃ i : Fin k, b i = 0
  · -- Find smallest `x ≥ 1` not in `image b univ`
    have hex_miss : ∃ x : ℕ, 1 ≤ x ∧ ∀ i : Fin k, b i ≠ (x : ℤ) := by
      let S : Finset ℤ := Finset.univ.image b
      let T : Finset ℤ := (Finset.Icc 1 k).image (fun m : ℕ => (m : ℤ))
      have hTcard : T.card = k := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]; omega
      have h0S : (0 : ℤ) ∈ S := by
        obtain ⟨i0, hi0⟩ := h0; exact Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, hi0⟩
      have h0notT : (0 : ℤ) ∉ T := by
        simp only [T, Finset.mem_image, Finset.mem_Icc]
        rintro ⟨m, ⟨hm1, _⟩, hm0⟩; omega
      have hne : (T \ S).Nonempty := by
        apply Finset.card_pos.mp
        have hScard : S.card ≤ k := (Finset.card_image_le).trans (by simp)
        have hsub : T ∩ S ⊆ S.erase 0 := fun z hz =>
          Finset.mem_erase.mpr ⟨fun e => h0notT (e ▸ (Finset.mem_inter.mp hz).1), (Finset.mem_inter.mp hz).2⟩
        have hinter : (T ∩ S).card ≤ k - 1 := by
          calc (T ∩ S).card ≤ (S.erase 0).card := Finset.card_le_card hsub
            _ = S.card - 1 := Finset.card_erase_of_mem h0S
            _ ≤ k - 1 := by omega
        have := Finset.card_sdiff_add_card_inter T S
        omega
      obtain ⟨z, hz⟩ := hne
      obtain ⟨hzT, hzS⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hzT
      exact ⟨m, (Finset.mem_Icc.mp hm).1, fun i hi => hzS (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)⟩
    let x := Nat.find hex_miss
    have hx_spec : 1 ≤ x ∧ ∀ i : Fin k, b i ≠ (x : ℤ) := Nat.find_spec hex_miss
    have hx_min : ∀ m : ℕ, 1 ≤ m → m < x → ∃ i : Fin k, b i = (m : ℤ) := by
      intro m hm1 hmx
      by_contra hno; push Not at hno
      exact Nat.find_min hex_miss hmx ⟨hm1, hno⟩
    -- Notice `x ≤ k` because `0, 1, ..., x-1` all appear in `b`
    have hx_le : x ≤ k := by
      have hinj : (Finset.range x).card ≤ (Finset.univ.image b).card := by
        apply Finset.card_le_card_of_injOn (fun m : ℕ => (m : ℤ))
        · intro m hm
          rw [Finset.mem_coe, Finset.mem_range] at hm
          by_cases hm0 : m = 0
          · subst hm0; obtain ⟨i0, hi0⟩ := h0; exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, hi0⟩)
          · obtain ⟨im, him⟩ := hx_min m (by omega) hm
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨im, Finset.mem_univ _, him⟩)
        · intro a _ c _ h; exact Nat.cast_injective h
      have hle : (Finset.univ.image b).card ≤ k := Finset.card_image_le.trans (by simp)
      rw [Finset.card_range] at hinj
      omega
    -- Let `c` be the number of indices `i` with `b i < x`
    let LtSet : Finset (Fin k) := Finset.univ.filter (fun i => b i < (x : ℤ))
    by_cases hcase1 : LtSet.card ≤ k - x
    · -- Take `J` = largest `x` indices `{i : k - x ≤ i.val}`
      let J : Finset (Fin k) := Finset.univ.filter (fun i => k - x ≤ i.val)
      have hJcard : J.card = x := by
        have hbij : J.card = (Finset.Ico (k - x) k).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_Ico, J, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact ⟨hi, i.isLt⟩
          · intro i1 _ i2 _ h; exact Fin.ext h
          · intro m hm; simp only [Finset.mem_Ico] at hm
            exact ⟨⟨m, hm.2⟩, by simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]; exact hm.1, rfl⟩
        rw [hbij, Nat.card_Ico]; omega
      refine ⟨J, fun i => ?_⟩
      rw [hJcard]
      by_cases hiJ : i ∈ J
      · rw [if_pos hiJ]
        -- Since `i ∈ J`, `i.val ≥ k - x ≥ LtSet.card`, so `b i ≥ x` (else every `j ≤ i` is in `LtSet`, giving `≥ i.val + 1 > LtSet.card`)
        have hbi_ge : (x : ℤ) ≤ b i := by
          by_contra hlt
          push Not at hlt
          have hsub : Finset.univ.filter (fun j : Fin k => j.val ≤ i.val) ⊆ LtSet := by
            intro j hj
            have hji : j ≤ i := (Finset.mem_filter.mp hj).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (hmono hji) hlt⟩
          have hc : (Finset.univ.filter (fun j : Fin k => j.val ≤ i.val)).card = i.val + 1 := by
            have hbij : (Finset.univ.filter (fun j : Fin k => j.val ≤ i.val)).card = (Finset.range (i.val + 1)).card := by
              refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
              · intro j hj; simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
              · intro j1 _ j2 _ h; exact Fin.ext h
              · intro m hm; rw [Finset.mem_range] at hm
                exact ⟨⟨m, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
            rw [hbij, Finset.card_range]
          have hle := Finset.card_le_card hsub
          have hi_ge : k - x ≤ i.val := (Finset.mem_filter.mp hiJ).2
          omega
        omega
      · rw [if_neg hiJ, add_zero]
        exact Ne.symm (hx_spec.2 i)
    · by_cases hcase2 : x < k
      · -- Take `J` = largest `x + 1` indices `{i : k - x - 1 ≤ i.val}`
        let J : Finset (Fin k) := Finset.univ.filter (fun i => k - x - 1 ≤ i.val)
        have hJcard : J.card = x + 1 := by
          have hbij : J.card = (Finset.Ico (k - x - 1) k).card := by
            refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_Ico, J, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact ⟨hi, i.isLt⟩
            · intro i1 _ i2 _ h; exact Fin.ext h
            · intro m hm; simp only [Finset.mem_Ico] at hm
              exact ⟨⟨m, hm.2⟩, by simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]; exact hm.1, rfl⟩
          rw [hbij, Nat.card_Ico]; omega
        refine ⟨J, fun i => ?_⟩
        rw [hJcard]
        by_cases hiJ : i ∈ J
        · rw [if_pos hiJ]
          intro heq
          have : b i = (x : ℤ) := by omega
          exact hx_spec.2 i this
        · rw [if_neg hiJ, add_zero]
          -- `i.val < k - x - 1 < LtSet.card`, so `b i < x`!
          have hbi_lt : b i < (x : ℤ) := by
            by_contra hge
            push Not at hge
            have hsub : LtSet ⊆ Finset.univ.filter (fun j : Fin k => j.val < i.val) := by
              intro j hj
              have hbj : b j < (x : ℤ) := (Finset.mem_filter.mp hj).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              by_contra hji
              have hle : i ≤ j := by simp only [Fin.le_def]; omega
              have hmb : b i ≤ b j := hmono hle
              omega
            have hc : (Finset.univ.filter (fun j : Fin k => j.val < i.val)).card = i.val := by
              have hbij : (Finset.univ.filter (fun j : Fin k => j.val < i.val)).card = (Finset.range i.val).card := by
                refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
                · intro j hj; simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
                · intro j1 _ j2 _ h; exact Fin.ext h
                · intro m hm; rw [Finset.mem_range] at hm
                  exact ⟨⟨m, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hm, rfl⟩
              rw [hbij, Finset.card_range]
            have hle := Finset.card_le_card hsub
            have hi_lt : i.val < k - x - 1 := by
              simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hiJ
              exact hiJ
            omega
          omega
      · -- Case 3: `x = k`, so `b i = i.val` for all `i : Fin k`! Take `J = {⟨1, by omega⟩}`!
        have hxk : x = k := by omega
        have hbi_eq : ∀ i : Fin k, b i = (i.val : ℤ) := by
          -- The image of `b` contains `{0, ..., k-1}` of size `k`, so `b` is a bijection `Fin k → {0, ..., k-1}`
          -- and being monotone forces `b i = i.val`!
          have hsub : (Finset.range k).image (fun m : ℕ => (m : ℤ)) ⊆ Finset.univ.image b := by
            intro z hz
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
            rw [Finset.mem_range] at hm
            by_cases hm0 : m = 0
            · subst hm0; obtain ⟨i0, hi0⟩ := h0; exact Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, hi0⟩
            · obtain ⟨im, him⟩ := hx_min m (by omega) (by omega)
              exact Finset.mem_image.mpr ⟨im, Finset.mem_univ _, him⟩
          have heq_img : Finset.univ.image b = (Finset.range k).image (fun m : ℕ => (m : ℤ)) := by
            symm
            apply Finset.eq_of_subset_of_card_le hsub
            rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
            exact Finset.card_image_le.trans (by simp)
          have hbinj : Function.Injective b := by
            have hcard : (Finset.univ.image b).card = (Finset.univ : Finset (Fin k)).card := by
              rw [heq_img, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, Finset.card_fin]
            intro u v huv
            exact Finset.injOn_of_card_image_eq hcard (Finset.mem_univ u) (Finset.mem_univ v) huv
          have hstrict : StrictMono b := hmono.strictMono_of_injective hbinj
          have hmem_range : ∀ i : Fin k, 0 ≤ b i ∧ b i < (k : ℤ) := by
            intro i
            have hm : b i ∈ (Finset.range k).image (fun m : ℕ => (m : ℤ)) := by
              rw [← heq_img]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
            obtain ⟨m, hmr, hmeq⟩ := Finset.mem_image.mp hm
            rw [Finset.mem_range] at hmr
            omega
          have hge : ∀ i : Fin k, (i.val : ℤ) ≤ b i := by
            intro ⟨m, hm⟩
            induction m with
            | zero => exact (hmem_range ⟨0, hm⟩).1
            | succ m ih =>
              have hlt := hstrict (show (⟨m, by omega⟩ : Fin k) < ⟨m + 1, hm⟩ from by simp [Fin.lt_def])
              have hprev := ih (by omega)
              simp only at hprev ⊢
              omega
          have hle : ∀ i : Fin k, b i ≤ (i.val : ℤ) := by
            intro ⟨m, hm⟩
            have hrec : ∀ d : ℕ, ∀ j : Fin k, k - 1 - j.val = d → b j ≤ (j.val : ℤ) := by
              intro d
              induction d with
              | zero => intro j hj; have := (hmem_range j).2; omega
              | succ d ih =>
                intro j hj
                have hj1 : j.val + 1 < k := by omega
                have hlt := hstrict (show j < ⟨j.val + 1, hj1⟩ from by simp [Fin.lt_def])
                have hnext := ih ⟨j.val + 1, hj1⟩ (by simp; omega)
                simp only at hnext
                omega
            exact hrec (k - 1 - m) ⟨m, hm⟩ (by simp)
          intro i; exact le_antisymm (hle i) (hge i)
        let i1 : Fin k := ⟨1, by omega⟩
        refine ⟨{i1}, fun i => ?_⟩
        rw [Finset.card_singleton, hbi_eq i]
        by_cases h : i = i1
        · subst h; simp [i1]
        · have hne : i.val ≠ 1 := fun e => h (Fin.ext e)
          simp [h]; omega
  · -- `0` does not appear in `b`: take `J = ∅`
    push Not at h0
    refine ⟨∅, fun i => ?_⟩
    simp [Ne.symm (h0 i)]

/-- Lemma 6 (`lemma:remainingvertex` in Keusch 2023). -/
lemma lemma_remainingvertex {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (v0 : V) (R : Finset V) (hv0R : v0 ∉ R)
    (hgood : GoodPartition (G.induce {v : V | v ≠ v0})
      ((Finset.univ : Finset {v : V // v ≠ v0}).filter (fun v => v.1 ∈ R)))
    (hdegR : 2 ≤ ((G.neighborFinset v0).filter (· ∈ R)).card)
    (heven_or_B : Even ((G.neighborFinset v0).filter (· ∈ R)).card ∨
                  ∃ u ∈ G.neighborFinset v0, u ∉ R) :
    ∃ w : Sym2 V → ℕ, IsProper123 G w := by
  classical
  let V' := {v : V // v ≠ v0}
  let G' : SimpleGraph V' := G.induce {v : V | v ≠ v0}
  let Rv : Finset V' := Finset.univ.filter (fun v => v.1 ∈ R)
  let Bv : Finset V' := Rvᶜ
  let B : Finset V := Finset.univ.filter (fun v => v ≠ v0 ∧ v ∉ R)
  obtain ⟨hRind, hBconn, hBeven⟩ := hgood
  have hBv_mem : ∀ v : V', v ∈ Bv ↔ v.1 ∈ B := by
    intro v; simp [Bv, Rv, B, v.2]
  have hR_ind_V : ∀ u ∈ R, ∀ w ∈ R, ¬ G.Adj u w := by
    intro u hu w hw hadj
    have hu0 : u ≠ v0 := fun e => hv0R (e ▸ hu)
    have hw0 : w ≠ v0 := fun e => hv0R (e ▸ hw)
    exact hRind ⟨u, hu0⟩ (by simp [hu]) ⟨w, hw0⟩ (by simp [hw]) hadj
  -- Step 1: Apply `lemma_weighting` to `G[B]` with `h(v) = 2 * |N_G(v) \ B|`
  let GB : SimpleGraph {v : V // v ∈ B} := G.induce (B : Set V)
  let degOut (v : V) : ℕ := ((G.neighborFinset v).filter (· ∉ B)).card
  let degR (v : V) : ℕ := ((G.neighborFinset v).filter (· ∈ R)).card
  have hdegOut_eq : ∀ v ∈ B, degOut v = degR v + if G.Adj v v0 then 1 else 0 := by
    intro v hvB
    have hdisj : Disjoint ((G.neighborFinset v).filter (· ∈ R))
        ((G.neighborFinset v).filter (· = v0)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have h1 := (Finset.mem_filter.mp hu1).2
      have h2 := (Finset.mem_filter.mp hu2).2
      exact hv0R (h2 ▸ h1)
    have hunion : (G.neighborFinset v).filter (· ∉ B) =
        (G.neighborFinset v).filter (· ∈ R) ∪ (G.neighborFinset v).filter (· = v0) := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, B, Finset.mem_univ, true_and, not_and, not_not]
      constructor
      · intro ⟨hnb, hnotB⟩
        by_cases hu0 : u = v0
        · exact Or.inr ⟨hnb, hu0⟩
        · exact Or.inl ⟨hnb, hnotB hu0⟩
      · rintro (⟨hnb, huR⟩ | ⟨hnb, rfl⟩)
        · exact ⟨hnb, fun _ => huR⟩
        · exact ⟨hnb, fun h => absurd rfl h⟩
    have hv0card : ((G.neighborFinset v).filter (· = v0)).card = if G.Adj v v0 then 1 else 0 := by
      by_cases hadj : G.Adj v v0
      · rw [if_pos hadj]
        have hEq : (G.neighborFinset v).filter (· = v0) = {v0} := by
          ext u; simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hadj, h⟩⟩
        rw [hEq, Finset.card_singleton]
      · rw [if_neg hadj]
        have hEq : (G.neighborFinset v).filter (· = v0) = ∅ := by
          ext u; simp only [Finset.mem_filter, mem_neighborFinset, Finset.notMem_empty, iff_false]
          rintro ⟨h1, rfl⟩; exact hadj h1
        rw [hEq, Finset.card_empty]
    dsimp only [degOut, degR]
    rw [hunion, Finset.card_union_of_disjoint hdisj, hv0card]
  have hdegR_bip : ∀ v : V', v ∈ Bv → (bipGraph G' Rv).degree v = degR v.1 := by
    intro v hvBv
    have hvB : v.1 ∈ B := (hBv_mem v).mp hvBv
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    dsimp only [degR]
    refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
    · intro u hu
      have hadj := ((bipGraph G' Rv).mem_neighborFinset v u).mp hu
      dsimp only [bipGraph] at hadj
      have huR : u.1 ∈ R := by
        have hvnot : v ∉ Rv := Finset.mem_compl.mp hvBv
        have huRv : u ∈ Rv := by tauto
        exact (Finset.mem_filter.mp huRv).2
      exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.1, huR⟩
    · intro u1 _ u2 _ h; exact Subtype.ext h
    · intro u hu
      have ⟨hnb, huR⟩ := Finset.mem_filter.mp hu
      have hu0 : u ≠ v0 := fun e => hv0R (e ▸ huR)
      refine ⟨⟨u, hu0⟩, ?_, rfl⟩
      rw [mem_neighborFinset]
      refine ⟨(G.mem_neighborFinset _ _).mp hnb, ?_⟩
      have hvnot : v ∉ Rv := Finset.mem_compl.mp hvBv
      have huRv : (⟨u, hu0⟩ : V') ∈ Rv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huR⟩
      tauto
  let h : {v : V // v ∈ B} → ℕ := fun v => 2 * degOut v.1
  obtain ⟨w1, f, hw1_val, hf_odd, hf_prop, hdiff⟩ :=
    lemma_weighting GB h (fun v => ⟨degOut v.1, by dsimp [h]; omega⟩)
  -- Step 2: Define `R'`, optional `u0 ∈ N(v0) ∩ B`, and `α` on `Bv`
  let R'v : Finset V' := Rv.filter (fun v => G.Adj v0 v.1)
  have hR'v_card : R'v.card = degR v0 := by
    dsimp only [R'v, degR]
    refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
    · intro u hu
      have ⟨huRv, hadj⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, (Finset.mem_filter.mp huRv).2⟩
    · intro u1 _ u2 _ h; exact Subtype.ext h
    · intro u hu
      have ⟨hnb, huR⟩ := Finset.mem_filter.mp hu
      have hu0 : u ≠ v0 := fun e => hv0R (e ▸ huR)
      exact ⟨⟨u, hu0⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huR⟩,
        (G.mem_neighborFinset _ _).mp hnb⟩, rfl⟩
  have hu0_ex : ¬ Even (degR v0) → ∃ u0 : V', u0 ∈ Bv ∧ G.Adj v0 u0.1 := by
    intro hodd
    rcases heven_or_B with hev | ⟨u, hunb, huR⟩
    · exact absurd hev hodd
    · have hu0 : u ≠ v0 := G.ne_of_adj ((G.mem_neighborFinset _ _).mp hunb) |>.symm
      exact ⟨⟨u, hu0⟩, (hBv_mem ⟨u, hu0⟩).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0, huR⟩),
        (G.mem_neighborFinset _ _).mp hunb⟩
  let optU0 : Option V' := if h : Even (degR v0) then none else some (hu0_ex h).choose
  let α : V' → ℤ := fun v =>
    if hv : v ∈ Bv then
      let hvB : v.1 ∈ B := (hBv_mem v).mp hv
      if optU0 = some v then 2 * ((bipGraph G' Rv).degree v : ℤ)
      else if G.Adj v0 v.1 then f ⟨v.1, hvB⟩ - (wDeg GB w1 ⟨v.1, hvB⟩ : ℤ) - 2
      else f ⟨v.1, hvB⟩ - (wDeg GB w1 ⟨v.1, hvB⟩ : ℤ)
    else 0
  have hα_range : ∀ v ∉ Rv,
      α v = 2 * ((bipGraph G' Rv).degree v : ℤ) - 1 ∨
      α v = 2 * ((bipGraph G' Rv).degree v : ℤ) ∨
      α v = 2 * ((bipGraph G' Rv).degree v : ℤ) + 1 := by
    intro v hvRv
    have hvBv : v ∈ Bv := Finset.mem_compl.mpr hvRv
    have hvB : v.1 ∈ B := (hBv_mem v).mp hvBv
    have hd := hdiff ⟨v.1, hvB⟩
    have hdo := hdegOut_eq v.1 hvB
    have hdr := hdegR_bip v hvBv
    dsimp only [α]
    rw [dif_pos hvBv]
    by_cases hopt : optU0 = some v
    · rw [if_pos hopt]; exact Or.inr (Or.inl rfl)
    · rw [if_neg hopt]
      rw [abs_eq (by omega)] at hd
      by_cases hadj : G.Adj v0 v.1
      · have hadj' : G.Adj v.1 v0 := hadj.symm
        rw [if_pos hadj]
        rw [if_pos hadj'] at hdo
        dsimp only [h] at hd
        rcases hd with hd | hd
        · left; omega
        · right; right; omega
      · have hadj' : ¬ G.Adj v.1 v0 := fun e => hadj e.symm
        rw [if_neg hadj]
        rw [if_neg hadj'] at hdo
        dsimp only [h] at hd
        rcases hd with hd | hd
        · left; omega
        · right; right; omega
  have hpar : Even ((R'v.card : ℤ) + ∑ v ∈ Rvᶜ, α v) := by
    -- Compute `α v % 2` for each `v ∈ Bv = Rvᶜ`: it is `0` iff `optU0 = some v`, else `1`!
    have hmod_term : ∀ v ∈ Bv, α v % 2 = if optU0 = some v then 0 else 1 := by
      intro v hvBv
      have hvB : v.1 ∈ B := (hBv_mem v).mp hvBv
      have hd := hdiff ⟨v.1, hvB⟩
      have hdo := hdegOut_eq v.1 hvB
      have hdr := hdegR_bip v hvBv
      dsimp only [α]
      rw [dif_pos hvBv]
      by_cases hopt : optU0 = some v
      · rw [if_pos hopt, if_pos hopt]; omega
      · rw [if_neg hopt, if_neg hopt]
        rw [abs_eq (by omega)] at hd
        dsimp only [h] at hd
        split_ifs <;> rcases hd with hd | hd <;> omega
    have hsum_mod : (∑ v ∈ Bv, α v) % 2 =
        ((Bv.card : ℤ) - (if Even (degR v0) then 0 else 1)) % 2 := by
      rw [Finset.sum_int_mod, Finset.sum_congr rfl hmod_term]
      by_cases hev : Even (degR v0)
      · have hopt_none : optU0 = none := dif_pos hev
        simp only [hopt_none, hev, ↓reduceIte, sub_zero]
        simp
      · let u0 := (hu0_ex hev).choose
        have hu0_spec : u0 ∈ Bv ∧ G.Adj v0 u0.1 := (hu0_ex hev).choose_spec
        have hopt_some : optU0 = some u0 := dif_neg hev
        simp only [hopt_some, hev, ↓reduceIte, Option.some.injEq]
        have hsum_eq : ∑ v ∈ Bv, (if u0 = v then (0 : ℤ) else 1) = (Bv.card : ℤ) - 1 := by
          have h1 : ∑ v ∈ Bv, (if u0 = v then (0 : ℤ) else 1) =
              ∑ v ∈ Bv, ((1 : ℤ) - if u0 = v then 1 else 0) :=
            Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
          rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          have h2 : ∑ v ∈ Bv, (if u0 = v then (1 : ℤ) else 0) = 1 := by
            rw [Finset.sum_eq_single u0]
            · simp
            · intro v _ hne; simp [hne.symm]
            · intro h; exact absurd hu0_spec.1 h
          rw [h2]
        rw [hsum_eq]
    change Even ((R'v.card : ℤ) + ∑ v ∈ Bv, α v)
    have hBv_even : Even Bv.card := hBeven
    obtain ⟨qB, hqB⟩ := hBv_even
    rw [hR'v_card]
    have htotal_mod : ((degR v0 : ℤ) + ∑ v ∈ Bv, α v) % 2 = 0 := by
      have h1 : ((degR v0 : ℤ) + ∑ v ∈ Bv, α v) % 2 =
          ((degR v0 : ℤ) + ((Bv.card : ℤ) - (if Even (degR v0) then 0 else 1))) % 2 := by
        omega
      rw [h1]
      by_cases hev : Even (degR v0)
      · obtain ⟨qR, hqR⟩ := hev; rw [if_pos ⟨qR, hqR⟩]; omega
      · rw [if_neg hev]; rw [Nat.not_even_iff_odd] at hev; obtain ⟨qR, hqR⟩ := hev; omega
    exact ⟨((degR v0 : ℤ) + ∑ v ∈ Bv, α v) / 2, by omega⟩
  obtain ⟨w2, hw2_val, hw2_R, hw2_B, _⟩ :=
    lemma_edgesbetween (bipGraph G' Rv) Rv hBconn (fun _ _ hab => hab.2) α hα_range R'v
      (Finset.filter_subset _ _) hpar [] (Or.inl rfl)
  -- Step 3: Base weighting `w3_base` on edges incident to `v0` (1 to `R`, 1/3 to `u0`, 2 to rest of `B`)
  let w_u0 (v : V') : ℕ :=
    if hv : v ∈ Bv then
      (f ⟨v.1, (hBv_mem v).mp hv⟩ - (wDeg GB w1 ⟨v.1, (hBv_mem v).mp hv⟩ : ℤ) - α v).toNat
    else 2
  have hw_u0_odd : ∀ (hev : ¬ Even (degR v0)),
      let u0 := (hu0_ex hev).choose
      w_u0 u0 = 1 ∨ w_u0 u0 = 3 := by
    intro hev u0
    have hu0_spec : u0 ∈ Bv ∧ G.Adj v0 u0.1 := (hu0_ex hev).choose_spec
    have hu0B : u0.1 ∈ B := (hBv_mem u0).mp hu0_spec.1
    have hd := hdiff ⟨u0.1, hu0B⟩
    have hdo := hdegOut_eq u0.1 hu0B
    have hdr := hdegR_bip u0 hu0_spec.1
    have hopt : optU0 = some u0 := dif_neg hev
    dsimp only [w_u0, α]
    rw [dif_pos hu0_spec.1, dif_pos hu0_spec.1, if_pos hopt]
    rw [if_pos hu0_spec.2.symm] at hdo
    rw [abs_eq (by omega)] at hd
    dsimp only [h] at hd
    rcases hd with hd | hd <;> [left; right] <;> omega
  -- Helper: build `wI` parameterized by a subset `I ⊆ N_R(v0)` of edges receiving weight 3 instead of 1
  let wfnI (I : Finset V) (u v : V) : ℕ :=
    if h1 : u = v0 then
      if v ∈ R then (if v ∈ I then 3 else 1)
      else if hv : v ≠ v0 then (if optU0 = some ⟨v, hv⟩ then w_u0 ⟨v, hv⟩ else 2)
      else 2
    else if h2 : v = v0 then
      if u ∈ R then (if u ∈ I then 3 else 1)
      else if hu : u ≠ v0 then (if optU0 = some ⟨u, hu⟩ then w_u0 ⟨u, hu⟩ else 2)
      else 2
    else if hB : u ∈ B ∧ v ∈ B then
      w1 s(⟨u, hB.1⟩, ⟨v, hB.2⟩)
    else
      w2 s(⟨u, h1⟩, ⟨v, h2⟩)
  have hwfnI_sym : ∀ I u v, wfnI I u v = wfnI I v u := by
    intro I u v
    dsimp only [wfnI]
    by_cases h1 : u = v0
    · by_cases h2 : v = v0
      · subst h1; subst h2; simp
      · rw [dif_pos h1, dif_neg h2, dif_pos h1]
    · by_cases h2 : v = v0
      · rw [dif_neg h1, dif_pos h2, dif_pos h2]
      · rw [dif_neg h1, dif_neg h2, dif_neg h2, dif_neg h1]
        by_cases hB : u ∈ B ∧ v ∈ B
        · have hB' : v ∈ B ∧ u ∈ B := ⟨hB.2, hB.1⟩
          rw [dif_pos hB, dif_pos hB', Sym2.eq_swap]
        · have hB' : ¬ (v ∈ B ∧ u ∈ B) := fun e => hB ⟨e.2, e.1⟩
          rw [dif_neg hB, dif_neg hB', Sym2.eq_swap]
  let wI (I : Finset V) : Sym2 V → ℕ := sym2OfFn (wfnI I) (hwfnI_sym I)
  -- For ANY `I`: weights are in `{1, 2, 3}`, `wDeg G (wI I) v = f v` on `B`, and `Even (wDeg G (wI I) v)` on `R` and at `v0`!
  have hwI_val : ∀ I e, e ∈ G.edgeSet → wI I e = 1 ∨ wI I e = 2 ∨ wI I e = 3 := by
    intro I e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp he
      change wfnI I u v = 1 ∨ wfnI I u v = 2 ∨ wfnI I u v = 3
      dsimp only [wfnI]
      by_cases h1 : u = v0
      · rw [dif_pos h1]
        by_cases hvR : v ∈ R
        · rw [if_pos hvR]; split_ifs <;> simp
        · rw [if_neg hvR]
          have hv0 : v ≠ v0 := (h1 ▸ G.ne_of_adj huv).symm
          rw [dif_pos hv0]
          by_cases hopt : optU0 = some ⟨v, hv0⟩
          · rw [if_pos hopt]
            by_cases hev : Even (degR v0)
            · have : optU0 = none := dif_pos hev; rw [this] at hopt; cases hopt
            · have hopt' : optU0 = some (hu0_ex hev).choose := dif_neg hev
              have heq : (⟨v, hv0⟩ : V') = (hu0_ex hev).choose := Option.some.inj (hopt.symm.trans hopt')
              rw [heq]; rcases hw_u0_odd hev with h | h <;> simp [h]
          · rw [if_neg hopt]; simp
      · by_cases h2 : v = v0
        · rw [dif_neg h1, dif_pos h2]
          by_cases huR : u ∈ R
          · rw [if_pos huR]; split_ifs <;> simp
          · rw [if_neg huR, dif_pos h1]
            by_cases hopt : optU0 = some ⟨u, h1⟩
            · rw [if_pos hopt]
              by_cases hev : Even (degR v0)
              · have : optU0 = none := dif_pos hev; rw [this] at hopt; cases hopt
              · have hopt' : optU0 = some (hu0_ex hev).choose := dif_neg hev
                have heq : (⟨u, h1⟩ : V') = (hu0_ex hev).choose := Option.some.inj (hopt.symm.trans hopt')
                rw [heq]; rcases hw_u0_odd hev with h | h <;> simp [h]
            · rw [if_neg hopt]; simp
        · rw [dif_neg h1, dif_neg h2]
          by_cases hB : u ∈ B ∧ v ∈ B
          · rw [dif_pos hB]; exact hw1_val s(⟨u, hB.1⟩, ⟨v, hB.2⟩) huv
          · rw [dif_neg hB]
            have hbip_uv : (bipGraph G' Rv).Adj ⟨u, h1⟩ ⟨v, h2⟩ := by
              refine ⟨huv, ?_⟩
              simp only [Rv, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases huR : u ∈ R
              · exact ⟨fun _ hvR => hR_ind_V u huR v hvR huv, fun _ => huR⟩
              · have hvR : v ∈ R := by
                  by_contra hvR
                  exact hB ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, huR⟩,
                            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hvR⟩⟩
                tauto
            exact hw2_val s(⟨u, h1⟩, ⟨v, h2⟩) hbip_uv
  have hwI_B : ∀ I (v : {v : V // v ∈ B}), (wDeg G (wI I) v.1 : ℤ) = f v := by
    intro I v
    have hv0 : v.1 ≠ v0 := (Finset.mem_filter.mp v.2).2.1
    have hvR : v.1 ∉ R := (Finset.mem_filter.mp v.2).2.2
    have hvBv : (⟨v.1, hv0⟩ : V') ∈ Bv := (hBv_mem ⟨v.1, hv0⟩).mpr v.2
    -- Split `G.neighborFinset v.1` into `B`, `R`, and `{v0}` (if adjacent)
    have hsplit : wDeg G (wI I) v.1 =
        (∑ u ∈ (G.neighborFinset v.1).filter (· ∈ B), wI I s(v.1, u)) +
        (∑ u ∈ (G.neighborFinset v.1).filter (· ∈ R), wI I s(v.1, u)) +
        (if G.Adj v0 v.1 then wI I s(v.1, v0) else 0) := by
      rw [wDeg_split G (wI I) B v.1, add_assoc]
      congr 1
      have hdisj : Disjoint ((G.neighborFinset v.1).filter (· ∈ R))
          ((G.neighborFinset v.1).filter (· = v0)) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        exact hv0R ((Finset.mem_filter.mp h2).2 ▸ (Finset.mem_filter.mp h1).2)
      have hunion : (G.neighborFinset v.1).filter (· ∉ B) =
          (G.neighborFinset v.1).filter (· ∈ R) ∪ (G.neighborFinset v.1).filter (· = v0) := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter, B, Finset.mem_univ, true_and, not_and, not_not]
        constructor
        · intro ⟨h1, h2⟩; by_cases hu0 : u = v0; exact Or.inr ⟨h1, hu0⟩; exact Or.inl ⟨h1, h2 hu0⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, rfl⟩); exact ⟨h1, fun _ => h2⟩; exact ⟨h1, fun h => absurd rfl h⟩
      rw [hunion, Finset.sum_union hdisj]
      congr 1
      by_cases hadj : G.Adj v0 v.1
      · rw [if_pos hadj]
        have hEq : (G.neighborFinset v.1).filter (· = v0) = {v0} := by
          ext u; simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hadj.symm, h⟩⟩
        rw [hEq, Finset.sum_singleton]
      · rw [if_neg hadj]
        have hEq : (G.neighborFinset v.1).filter (· = v0) = ∅ := by
          ext u; simp only [Finset.mem_filter, mem_neighborFinset, Finset.notMem_empty, iff_false]
          rintro ⟨h1, rfl⟩; exact hadj h1.symm
        rw [hEq, Finset.sum_empty]
    have hpartB : ∑ u ∈ (G.neighborFinset v.1).filter (· ∈ B), wI I s(v.1, u) = wDeg GB w1 v := by
      unfold wDeg
      refine Finset.sum_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).2⟩) ?_ ?_ ?_ ?_
      · intro u hu; exact (GB.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hu).1)
      · intro u1 _ u2 _ h; exact congrArg Subtype.val h
      · intro b hb; exact ⟨b.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((GB.mem_neighborFinset _ _).mp hb), b.2⟩, Subtype.ext rfl⟩
      · intro u hu
        have huB : u ∈ B := (Finset.mem_filter.mp hu).2
        have hu0 : u ≠ v0 := (Finset.mem_filter.mp huB).2.1
        change wfnI I v.1 u = w1 s(v, ⟨u, huB⟩)
        dsimp only [wfnI]; rw [dif_neg hv0, dif_neg hu0, dif_pos ⟨v.2, huB⟩]
    have hpartR : ∑ u ∈ (G.neighborFinset v.1).filter (· ∈ R), wI I s(v.1, u) = wDeg (bipGraph G' Rv) w2 ⟨v.1, hv0⟩ := by
      unfold wDeg
      refine Finset.sum_bij (fun u hu => ⟨u, fun e => hv0R (e ▸ (Finset.mem_filter.mp hu).2)⟩) ?_ ?_ ?_ ?_
      · intro u hu
        have ⟨hnb, huR⟩ := Finset.mem_filter.mp hu
        rw [mem_neighborFinset]; refine ⟨(G.mem_neighborFinset _ _).mp hnb, ?_⟩
        simp [Rv, hvR, huR]
      · intro u1 _ u2 _ h; exact congrArg Subtype.val h
      · intro b hb
        have ⟨hadj, hbip_b⟩ := ((bipGraph G' Rv).mem_neighborFinset _ _).mp hb
        have hbR : b.1 ∈ R := by
          have : (⟨v.1, hv0⟩ : V') ∉ Rv := by simp [Rv, hvR]
          have : b ∈ Rv := by tauto
          exact (Finset.mem_filter.mp this).2
        exact ⟨b.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, hbR⟩, Subtype.ext rfl⟩
      · intro u hu
        have huR : u ∈ R := (Finset.mem_filter.mp hu).2
        have hu0 : u ≠ v0 := fun e => hv0R (e ▸ huR)
        have huB : u ∉ B := fun h => (Finset.mem_filter.mp h).2.2 huR
        change wfnI I v.1 u = w2 s(⟨v.1, hv0⟩, ⟨u, hu0⟩)
        dsimp only [wfnI]; rw [dif_neg hv0, dif_neg hu0, dif_neg (fun h => huB h.2)]
    rw [hsplit, hpartB, hpartR, Nat.cast_add, Nat.cast_add, hw2_B ⟨v.1, hv0⟩ (by simp [Rv, hvR])]
    have hveq : (⟨v.1, v.2⟩ : {x : V // x ∈ B}) = v := Subtype.eta v v.2
    dsimp only [α]
    rw [dif_pos hvBv]
    by_cases hopt : optU0 = some ⟨v.1, hv0⟩
    · have hadj : G.Adj v0 v.1 := by
        by_cases hev : Even (degR v0)
        · have : optU0 = none := dif_pos hev; rw [this] at hopt; cases hopt
        · have hopt' : optU0 = some (hu0_ex hev).choose := dif_neg hev
          have heq : (⟨v.1, hv0⟩ : V') = (hu0_ex hev).choose := Option.some.inj (hopt.symm.trans hopt')
          have hval : v.1 = (hu0_ex hev).choose.1 := congrArg Subtype.val heq
          rw [hval]; exact (hu0_ex hev).choose_spec.2
      rw [if_pos hopt, if_pos hadj]
      change (wDeg GB w1 v : ℤ) + 2 * ((bipGraph G' Rv).degree ⟨v.1, hv0⟩ : ℤ) + (wfnI I v.1 v0 : ℤ) = f v
      dsimp only [wfnI]
      rw [dif_neg hv0, dif_pos rfl, if_neg hvR, dif_pos hv0, if_pos hopt]
      have hwu : w_u0 ⟨v.1, hv0⟩ = 1 ∨ w_u0 ⟨v.1, hv0⟩ = 3 := by
        by_cases hev : Even (degR v0)
        · have : optU0 = none := dif_pos hev; rw [this] at hopt; cases hopt
        · have hopt' : optU0 = some (hu0_ex hev).choose := dif_neg hev
          have heq : (⟨v.1, hv0⟩ : V') = (hu0_ex hev).choose := Option.some.inj (hopt.symm.trans hopt')
          rw [heq]; exact hw_u0_odd hev
      dsimp only [w_u0, α] at hwu ⊢
      rw [dif_pos hvBv, dif_pos hvBv, if_pos hopt, hveq] at hwu ⊢
      omega
    · rw [if_neg hopt, hveq]
      by_cases hadj : G.Adj v0 v.1
      · rw [if_pos hadj, if_pos hadj]
        change (wDeg GB w1 v : ℤ) + (f v - (wDeg GB w1 v : ℤ) - 2) + (wfnI I v.1 v0 : ℤ) = f v
        dsimp only [wfnI]
        rw [dif_neg hv0, dif_pos rfl, if_neg hvR, dif_pos hv0, if_neg hopt]
        omega
      · rw [if_neg hadj, if_neg hadj]
        omega
  -- Compute `wDeg G (wI I) u` on `R` relative to `I = ∅`
  have hwI_R_eq : ∀ I u, u ∈ R →
      wDeg G (wI I) u = wDeg G (wI ∅) u + if G.Adj v0 u ∧ u ∈ I then 2 else 0 := by
    intro I u huR
    have hu0 : u ≠ v0 := fun e => hv0R (e ▸ huR)
    unfold wDeg
    have hterm : ∀ x ∈ G.neighborFinset u,
        wI I s(u, x) = wI ∅ s(u, x) + if x = v0 ∧ u ∈ I then 2 else 0 := by
      intro x _
      change wfnI I u x = wfnI ∅ u x + _
      dsimp only [wfnI]
      by_cases hx0 : x = v0
      · rw [hx0, dif_neg hu0, dif_pos rfl, dif_neg hu0, dif_pos rfl, if_pos huR, if_pos huR]
        simp only [Finset.notMem_empty, ↓reduceIte, true_and]
        by_cases huI : u ∈ I <;> simp [huI]
      · rw [dif_neg hu0, dif_neg hx0, dif_neg hu0, dif_neg hx0]; simp [hx0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    by_cases hcond : G.Adj v0 u ∧ u ∈ I
    · rw [if_pos hcond, Finset.sum_eq_single v0]
      · simp [hcond.2]
      · intro x _ hxne; simp [hxne]
      · intro h; exact absurd ((G.mem_neighborFinset u v0).mpr hcond.1.symm) h
    · rw [if_neg hcond]
      apply Finset.sum_eq_zero
      intro x hx
      by_cases hx0 : x = v0
      · rw [hx0] at hx ⊢
        have hadj : G.Adj v0 u := ((G.mem_neighborFinset u v0).mp hx).symm
        have huI : u ∉ I := fun h => hcond ⟨hadj, h⟩
        simp [huI]
      · simp [hx0]
  have hwI_R_even : ∀ I u, u ∈ R → Even (wDeg G (wI I) u) := by
    intro I u huR
    rw [hwI_R_eq I u huR]
    suffices h0 : Even (wDeg G (wI ∅) u) by
      obtain ⟨q, hq⟩ := h0; split_ifs; exact ⟨q + 1, by omega⟩; exact ⟨q, hq⟩
    have hu0 : u ≠ v0 := fun e => hv0R (e ▸ huR)
    have hsplit : wDeg G (wI ∅) u = wDeg (bipGraph G' Rv) w2 ⟨u, hu0⟩ + if G.Adj v0 u then 1 else 0 := by
      unfold wDeg
      have hnb_split : G.neighborFinset u =
          ((G.neighborFinset u).filter (· ≠ v0)) ∪ ((G.neighborFinset u).filter (· = v0)) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint ((G.neighborFinset u).filter (· ≠ v0)) ((G.neighborFinset u).filter (· = v0)) := by
        rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [hnb_split, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
        · intro x hx
          have ⟨hnb, hx0⟩ := Finset.mem_filter.mp hx
          have hux : G.Adj u x := (G.mem_neighborFinset _ _).mp hnb
          have hxR : x ∉ R := fun h => hR_ind_V u huR x h hux
          rw [mem_neighborFinset]; refine ⟨hux, ?_⟩; simp [Rv, huR, hxR]
        · intro x1 _ x2 _ h; exact congrArg Subtype.val h
        · intro b hb
          have ⟨hadj, _⟩ := ((bipGraph G' Rv).mem_neighborFinset _ _).mp hb
          exact ⟨b.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, b.2⟩, Subtype.ext rfl⟩
        · intro x hx
          have hx0 : x ≠ v0 := (Finset.mem_filter.mp hx).2
          have huB : u ∉ B := fun h => (Finset.mem_filter.mp h).2.2 huR
          change wfnI ∅ u x = w2 s(⟨u, hu0⟩, ⟨x, hx0⟩)
          dsimp only [wfnI]; rw [dif_neg hu0, dif_neg hx0, dif_neg (fun h => huB h.1)]
      · by_cases hadj : G.Adj v0 u
        · rw [if_pos hadj]
          have hEq : (G.neighborFinset u).filter (· = v0) = {v0} := by
            ext x; simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hadj.symm, h⟩⟩
          rw [hEq, Finset.sum_singleton]
          change wfnI ∅ u v0 = 1
          dsimp only [wfnI]; rw [dif_neg hu0, dif_pos rfl, if_pos huR]; simp
        · rw [if_neg hadj]
          have hEq : (G.neighborFinset u).filter (· = v0) = ∅ := by
            ext x; simp only [Finset.mem_filter, mem_neighborFinset, Finset.notMem_empty, iff_false]
            rintro ⟨h1, rfl⟩; exact hadj h1.symm
          rw [hEq, Finset.sum_empty]
    rw [hsplit]
    have hodd_iff := hw2_R ⟨u, hu0⟩ (by simp [Rv, huR])
    by_cases hadj : G.Adj v0 u
    · have hm : (⟨u, hu0⟩ : V') ∈ R'v := Finset.mem_filter.mpr ⟨by simp [Rv, huR], hadj⟩
      obtain ⟨q, hq⟩ := hodd_iff.mpr hm
      rw [if_pos hadj]; exact ⟨q + 1, by omega⟩
    · have hm : (⟨u, hu0⟩ : V') ∉ R'v := fun h => hadj (Finset.mem_filter.mp h).2
      have hne : ¬ Odd (wDeg (bipGraph G' Rv) w2 ⟨u, hu0⟩) := fun h => hm (hodd_iff.mp h)
      rw [Nat.not_odd_iff_even] at hne; rw [if_neg hadj, add_zero]; exact hne
  -- Compute `wDeg G (wI I) v0` for `I ⊆ N_R(v0)`
  let NR : Finset V := (G.neighborFinset v0).filter (· ∈ R)
  have hwI_v0_eq : ∀ I ⊆ NR, wDeg G (wI I) v0 = wDeg G (wI ∅) v0 + 2 * I.card := by
    intro I hIsub
    unfold wDeg
    have hterm : ∀ x ∈ G.neighborFinset v0,
        wI I s(v0, x) = wI ∅ s(v0, x) + if x ∈ I then 2 else 0 := by
      intro x hx
      change wfnI I v0 x = wfnI ∅ v0 x + _
      dsimp only [wfnI]
      rw [dif_pos rfl, dif_pos rfl]
      by_cases hxR : x ∈ R
      · rw [if_pos hxR, if_pos hxR]; simp only [Finset.notMem_empty, ↓reduceIte]
        by_cases hxI : x ∈ I <;> simp [hxI]
      · have hxnotI : x ∉ I := fun hm => hxR (Finset.mem_filter.mp (hIsub hm)).2
        rw [if_neg hxR, if_neg hxR, if_neg hxnotI, add_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_filter]
    have hf : (G.neighborFinset v0).filter (· ∈ I) = I := by
      ext x; simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp (hIsub h)).1, h⟩⟩
    rw [hf, Finset.sum_const, smul_eq_mul, mul_comm]
  have hwI_v0_even : Even (wDeg G (wI ∅) v0) := by
    unfold wDeg
    have hsplit := (Finset.sum_filter_add_sum_filter_not (G.neighborFinset v0) (· ∈ R)
      (fun x => wI ∅ s(v0, x))).symm
    rw [hsplit]
    have hsumR : ∑ x ∈ (G.neighborFinset v0).filter (· ∈ R), wI ∅ s(v0, x) = degR v0 := by
      have ht : ∀ x ∈ (G.neighborFinset v0).filter (· ∈ R), wI ∅ s(v0, x) = 1 := by
        intro x hx; change wfnI ∅ v0 x = 1; dsimp only [wfnI]
        rw [dif_pos rfl, if_pos (Finset.mem_filter.mp hx).2]; simp
      rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsumR]
    by_cases hev : Even (degR v0)
    · have hopt_none : optU0 = none := dif_pos hev
      have hsumB : Even (∑ x ∈ (G.neighborFinset v0).filter (· ∉ R), wI ∅ s(v0, x)) := by
        have ht : ∀ x ∈ (G.neighborFinset v0).filter (· ∉ R), wI ∅ s(v0, x) = 2 := by
          intro x hx; change wfnI ∅ v0 x = 2; dsimp only [wfnI]
          rw [dif_pos rfl, if_neg (Finset.mem_filter.mp hx).2]
          split_ifs with hx0 hopt
          · rw [hopt_none] at hopt; cases hopt
          · rfl
          · rfl
        rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul]
        exact ⟨((G.neighborFinset v0).filter (· ∉ R)).card, by omega⟩
      exact hev.add hsumB
    · let u0 := (hu0_ex hev).choose
      have hu0_spec : u0 ∈ Bv ∧ G.Adj v0 u0.1 := (hu0_ex hev).choose_spec
      have hopt_some : optU0 = some u0 := dif_neg hev
      have hu0_mem : u0.1 ∈ (G.neighborFinset v0).filter (· ∉ R) :=
        Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hu0_spec.2,
          (Finset.mem_filter.mp ((hBv_mem u0).mp hu0_spec.1)).2.2⟩
      have hsumB_odd : Odd (∑ x ∈ (G.neighborFinset v0).filter (· ∉ R), wI ∅ s(v0, x)) := by
        rw [← Finset.add_sum_erase _ _ hu0_mem]
        have h1 : Odd (wI ∅ s(v0, u0.1)) := by
          change Odd (wfnI ∅ v0 u0.1); dsimp only [wfnI]
          rw [dif_pos rfl, if_neg (Finset.mem_filter.mp hu0_mem).2, dif_pos u0.2, if_pos hopt_some]
          rcases hw_u0_odd hev with h | h <;> rw [h]
          · exact ⟨0, by omega⟩
          · exact ⟨1, by omega⟩
        have h2 : Even (∑ x ∈ ((G.neighborFinset v0).filter (· ∉ R)).erase u0.1, wI ∅ s(v0, x)) := by
          have ht : ∀ x ∈ ((G.neighborFinset v0).filter (· ∉ R)).erase u0.1, wI ∅ s(v0, x) = 2 := by
            intro x hx
            have ⟨hxne, hxmem⟩ := Finset.mem_erase.mp hx
            change wfnI ∅ v0 x = 2; dsimp only [wfnI]
            rw [dif_pos rfl, if_neg (Finset.mem_filter.mp hxmem).2]
            split_ifs with hx0 hopt
            · rw [hopt_some] at hopt
              exact absurd (congrArg Subtype.val (Option.some.inj hopt.symm)) hxne
            · rfl
            · rfl
          rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul]
          exact ⟨(((G.neighborFinset v0).filter (· ∉ R)).erase u0.1).card, by omega⟩
        obtain ⟨q1, hq1⟩ := h1; obtain ⟨q2, hq2⟩ := h2
        exact ⟨q1 + q2, by omega⟩
      rw [Nat.not_even_iff_odd] at hev
      obtain ⟨q1, hq1⟩ := hev; obtain ⟨q2, hq2⟩ := hsumB_odd
      exact ⟨q1 + q2 + 1, by omega⟩
  -- Step 4: Apply `reweight_subset` to resolve any conflicts between `v0` and `NR`!
  let k := NR.card
  let eNR : Fin k ≃ {x : V // x ∈ NR} := (Fintype.equivFinOfCardEq (Fintype.card_coe NR)).symm
  let a : Fin k → ℤ := fun i =>
    ((wDeg G (wI ∅) (eNR i).1 : ℤ) - (wDeg G (wI ∅) v0 : ℤ)) / 2
  obtain ⟨J, hJ⟩ := reweight_subset hdegR a
  let I : Finset V := J.image (fun i => (eNR i).1)
  have hIsub : I ⊆ NR := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (eNR i).2
  have hIcard : I.card = J.card := by
    rw [Finset.card_image_of_injective]
    intro i j h; exact eNR.injective (Subtype.ext h)
  refine ⟨wI I, hwI_val I, fun u v huv heq => ?_⟩
  -- Check all pairs of adjacent vertices `(u, v)`
  by_cases huB : u ∈ B
  · by_cases hvB : v ∈ B
    · have h1 := hwI_B I ⟨u, huB⟩
      have h2 := hwI_B I ⟨v, hvB⟩
      exact hf_prop ⟨u, huB⟩ ⟨v, hvB⟩ huv (by rw [← h1, ← h2, heq])
    · -- `u ∈ B` has odd weighted degree, `v ∈ R ∪ {v0}` has even weighted degree!
      have hu_odd : Odd (wDeg G (wI I) u) := by
        have h1 : (wDeg G (wI I) u : ℤ) = f ⟨u, huB⟩ := hwI_B I ⟨u, huB⟩
        obtain ⟨q, hq⟩ := hf_odd ⟨u, huB⟩
        rw [← h1] at hq
        rw [Nat.odd_iff]; omega
      have hv_even : Even (wDeg G (wI I) v) := by
        by_cases hv0 : v = v0
        · rw [hv0, hwI_v0_eq I hIsub]
          obtain ⟨q, hq⟩ := hwI_v0_even; exact ⟨q + I.card, by omega⟩
        · have hvR : v ∈ R := by
            by_contra hvR; exact hvB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0, hvR⟩)
          exact hwI_R_even I v hvR
      obtain ⟨q1, hq1⟩ := hu_odd; obtain ⟨q2, hq2⟩ := hv_even; omega
  · by_cases hvB : v ∈ B
    · have hv_odd : Odd (wDeg G (wI I) v) := by
        have h1 : (wDeg G (wI I) v : ℤ) = f ⟨v, hvB⟩ := hwI_B I ⟨v, hvB⟩
        obtain ⟨q, hq⟩ := hf_odd ⟨v, hvB⟩
        rw [← h1] at hq
        rw [Nat.odd_iff]; omega
      have hu_even : Even (wDeg G (wI I) u) := by
        by_cases hu0 : u = v0
        · rw [hu0, hwI_v0_eq I hIsub]
          obtain ⟨q, hq⟩ := hwI_v0_even; exact ⟨q + I.card, by omega⟩
        · have huR : u ∈ R := by
            by_contra huR; exact huB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0, huR⟩)
          exact hwI_R_even I u huR
      obtain ⟨q1, hq1⟩ := hv_odd; obtain ⟨q2, hq2⟩ := hu_even; omega
    · -- Neither `u` nor `v` is in `B`, so both are in `R ∪ {v0}`. Since `R` is independent, one is `v0` and the other is in `NR`!
      have hpair : (u = v0 ∧ v ∈ NR) ∨ (v = v0 ∧ u ∈ NR) := by
        by_cases hu0 : u = v0
        · have hv0 : v ≠ v0 := hu0 ▸ (G.ne_of_adj huv).symm
          have hvR : v ∈ R := by by_contra hvR; exact hvB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0, hvR⟩)
          exact Or.inl ⟨hu0, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hu0 ▸ huv), hvR⟩⟩
        · have huR : u ∈ R := by by_contra huR; exact huB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0, huR⟩)
          by_cases hv0 : v = v0
          · exact Or.inr ⟨hv0, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hv0 ▸ huv.symm), huR⟩⟩
          · have hvR : v ∈ R := by by_contra hvR; exact hvB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0, hvR⟩)
            exact absurd huv (hR_ind_V u huR v hvR)
      have hcheck : ∀ x ∈ NR, wDeg G (wI I) v0 ≠ wDeg G (wI I) x := by
        intro x hxNR hEq
        let i := eNR.symm ⟨x, hxNR⟩
        have hix : (eNR i).1 = x := by simp [i]
        have hxR : x ∈ R := (Finset.mem_filter.mp hxNR).2
        have hxadj : G.Adj v0 x := (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hxNR).1
        have hmem_iff : x ∈ I ↔ i ∈ J := by
          simp only [I, Finset.mem_image]
          constructor
          · rintro ⟨j, hj, he⟩
            have hje : j = i := eNR.injective (Subtype.ext (he.trans hix.symm))
            exact hje ▸ hj
          · intro hi; exact ⟨i, hi, hix⟩
        rw [hwI_v0_eq I hIsub, hwI_R_eq I x hxR, hIcard] at hEq
        have hev0 := hwI_v0_even
        have hevx := hwI_R_even ∅ x hxR
        obtain ⟨q0, hq0⟩ := hev0
        obtain ⟨qx, hqx⟩ := hevx
        have hJi := hJ i
        dsimp only [a] at hJi
        rw [hix] at hJi
        by_cases hiJ : i ∈ J
        · have hxI : x ∈ I := hmem_iff.mpr hiJ
          rw [if_pos ⟨hxadj, hxI⟩] at hEq
          rw [if_pos hiJ] at hJi
          omega
        · have hxI : x ∉ I := fun h => hiJ (hmem_iff.mp h)
          rw [if_neg (fun h => hxI h.2)] at hEq
          rw [if_neg hiJ] at hJi
          omega
      rcases hpair with ⟨rfl, hvNR⟩ | ⟨rfl, huNR⟩
      · exact hcheck v hvNR heq
      · exact hcheck u huNR heq.symm

end BaseLemmas

section LemmaRearranging

/-- Helper for `rearranging_shift`: compute the sum of shifts incident to any vertex `x ≠ v0`. -/
lemma rearranging_shift_sum_other {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (v0 : V) (R : Finset V) (q : List V)
    (hq_len : 3 ≤ q.length) (hq_nd : q.Nodup)
    (hq_nev0 : ∀ x ∈ q, x ≠ v0)
    (hq_adj : ∀ i (hi : i + 1 < q.length), G.Adj q[i] q[i + 1] ∧ (q[i] ∈ R ↔ q[i + 1] ∉ R))
    (hq_par : ∀ i (hi : i < q.length), q[i] ∉ R ↔ i % 2 = 0)
    (hq_len_odd : (q.length - 1) % 2 = 0)
    (hq0_adj : G.Adj v0 (q[0]'(by omega))) (hqend_adj : G.Adj v0 (q[q.length - 1]'(by omega)))
    (δEnd : ℤ) (hδEnd_pm : δEnd = 1 ∨ δEnd = -1)
    (midSign : ∀ i, 0 < i → i + 1 < q.length → ℤ)
    (hmid_pm : ∀ i (hi1 : 0 < i) (hi2 : i + 1 < q.length), midSign i hi1 hi2 = 1 ∨ midSign i hi1 hi2 = -1)
    (shift : V → V → ℤ)
    (hshift_end : ∀ u v, ((u = v0 ∧ (v = q[0]'(by omega) ∨ v = q[q.length - 1]'(by omega))) ∨
                          (v = v0 ∧ (u = q[0]'(by omega) ∨ u = q[q.length - 1]'(by omega)))) → shift u v = δEnd)
    (hshift_path_uniq : ∀ u v j (hj : j + 1 < q.length),
      (q[j] = u ∧ q[j + 1] = v) ∨ (q[j] = v ∧ q[j + 1] = u) →
      shift u v = if h0 : j = 0 then -δEnd
                  else if h2 : j + 2 = q.length then -δEnd
                  else if j % 2 = 0 then -midSign j (by omega) hj
                  else midSign (j + 1) (by omega) (by omega))
    (hshift_zero : ∀ u v,
      ¬ ((u = v0 ∧ (v = q[0]'(by omega) ∨ v = q[q.length - 1]'(by omega))) ∨
         (v = v0 ∧ (u = q[0]'(by omega) ∨ u = q[q.length - 1]'(by omega)))) →
      ¬ (∃ j : ℕ, ∃ hj : j + 1 < q.length, (q[j] = u ∧ q[j + 1] = v) ∨ (q[j] = v ∧ q[j + 1] = u)) →
      shift u v = 0) :
    ∀ x : V, x ≠ v0 →
      (x ∉ q → ∑ y ∈ G.neighborFinset x, shift x y = 0) ∧
      (x ∉ R → ∑ y ∈ G.neighborFinset x, shift x y = 0) ∧
      (x ∈ R → Even (∑ y ∈ G.neighborFinset x, shift x y)) := by
  classical
  let v1 : V := q[0]'(by omega)
  let vk : V := q[q.length - 1]'(by omega)
  let δPath (j : ℕ) (hj : j + 1 < q.length) : ℤ :=
    if h0 : j = 0 then -δEnd
    else if h2 : j + 2 = q.length then -δEnd
    else if j % 2 = 0 then -midSign j (by omega) hj
    else midSign (j + 1) (by omega) (by omega)
  intro x hx0
  by_cases hxq : x ∈ q
  · obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.mp hxq
    have hnb_zero : ∀ y ∈ G.neighborFinset x,
        y ≠ v0 → (∀ h1 : 0 < i, y ≠ q[i - 1]) → (∀ h2 : i + 1 < q.length, y ≠ q[i + 1]) →
        shift x y = 0 := by
      intro y _ hyv0 hyprev hynext
      have h1 : ¬ ((x = v0 ∧ (y = v1 ∨ y = vk)) ∨ (y = v0 ∧ (x = v1 ∨ x = vk))) := by
        rintro (⟨e, _⟩ | ⟨e, _⟩); exact hx0 e; exact hyv0 e
      have h2 : ¬ ∃ j : ℕ, ∃ hj : j + 1 < q.length, (q[j] = x ∧ q[j + 1] = y) ∨ (q[j] = y ∧ q[j + 1] = x) := by
        rintro ⟨j, hj, ⟨hja, hjb⟩ | ⟨hja, hjb⟩⟩
        · have hji : j = i := by
            have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq_nd)
              (a₁ := ⟨j, by omega⟩) (a₂ := ⟨i, hi⟩) (hja.trans hqi.symm))
            simpa using h
          subst hji; exact hynext hj hjb.symm
        · have hji : j + 1 = i := by
            have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq_nd)
              (a₁ := ⟨j + 1, hj⟩) (a₂ := ⟨i, hi⟩) (hjb.trans hqi.symm))
            simpa using h
          have hjeq : j = i - 1 := by omega
          apply hyprev (by omega)
          rw [← hja]; congr 1
      exact hshift_zero x y h1 h2
    by_cases hi0 : i = 0
    · subst hi0
      have hxv1 : x = v1 := hqi.symm
      have hv0_ne_q1 : v0 ≠ q[1]'(by omega) := (hq_nev0 _ (List.getElem_mem (by omega))).symm
      have hsum0 : ∑ y ∈ G.neighborFinset x, shift x y = 0 := by
        have hsub : ({v0, q[1]'(by omega)} : Finset V) ⊆ G.neighborFinset x := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rw [mem_neighborFinset, hxv1]
          rcases hy with rfl | rfl; exact hq0_adj.symm; exact (hq_adj 0 (by omega)).1
        rw [← Finset.sum_subset hsub (fun y hy hnot => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact hnb_zero y hy hnot.1 (fun h => by omega) (fun _ => hnot.2))]
        rw [Finset.sum_pair hv0_ne_q1]
        have hs1 : shift x v0 = δEnd := hshift_end x v0 (Or.inr ⟨rfl, Or.inl hxv1⟩)
        have hs2 : shift x (q[1]'(by omega)) = -δEnd := by
          rw [hshift_path_uniq x (q[1]'(by omega)) 0 (by omega) (Or.inl ⟨hqi, rfl⟩), dif_pos rfl]
        rw [hs1, hs2]; omega
      exact ⟨fun h => absurd hxq h, fun _ => hsum0, fun _ => by rw [hsum0]; exact ⟨0, rfl⟩⟩
    · by_cases hil : i = q.length - 1
      · subst hil
        have hxvk : x = vk := hqi.symm
        have hv0_ne_qm2 : v0 ≠ q[q.length - 2]'(by omega) := (hq_nev0 _ (List.getElem_mem (by omega))).symm
        have hsum0 : ∑ y ∈ G.neighborFinset x, shift x y = 0 := by
          have hsub : ({v0, q[q.length - 2]'(by omega)} : Finset V) ⊆ G.neighborFinset x := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rw [mem_neighborFinset, hxvk]
            rcases hy with rfl | rfl
            · exact hqend_adj.symm
            · dsimp only [vk]
              have hpeq : q[q.length - 2 + 1]'(by omega) = q[q.length - 1]'(by omega) := by congr 1; omega
              rw [← hpeq]; exact (hq_adj (q.length - 2) (by omega)).1.symm
          rw [← Finset.sum_subset hsub (fun y hy hnot => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            exact hnb_zero y hy hnot.1 (fun _ => hnot.2) (fun h => by omega))]
          rw [Finset.sum_pair hv0_ne_qm2]
          have hs1 : shift x v0 = δEnd := hshift_end x v0 (Or.inr ⟨rfl, Or.inr hxvk⟩)
          have hs2 : shift x (q[q.length - 2]'(by omega)) = -δEnd := by
            have hpeq : q[q.length - 2 + 1]'(by omega) = q[q.length - 1]'(by omega) := by congr 1; omega
            rw [hshift_path_uniq x (q[q.length - 2]'(by omega)) (q.length - 2) (by omega)
              (Or.inr ⟨rfl, hpeq.trans hqi⟩)]
            split_ifs <;> omega
          rw [hs1, hs2]; omega
        exact ⟨fun h => absurd hxq h, fun _ => hsum0, fun _ => by rw [hsum0]; exact ⟨0, rfl⟩⟩
      · have hx_ne_v1 : x ≠ v1 := by
          intro e
          have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq_nd)
            (a₁ := ⟨i, hi⟩) (a₂ := ⟨0, by omega⟩) (hqi.trans e))
          exact hi0 (by simpa using h)
        have hx_ne_vk : x ≠ vk := by
          intro e
          have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq_nd)
            (a₁ := ⟨i, hi⟩) (a₂ := ⟨q.length - 1, by omega⟩) (hqi.trans e))
          exact hil (by simpa using h)
        have hsh_v0_zero : shift x v0 = 0 := by
          have h1 : ¬ ((x = v0 ∧ (v0 = v1 ∨ v0 = vk)) ∨ (v0 = v0 ∧ (x = v1 ∨ x = vk))) := by
            rintro (⟨e, _⟩ | ⟨_, e | e⟩); exact hx0 e; exact hx_ne_v1 e; exact hx_ne_vk e
          have h2 : ¬ ∃ j : ℕ, ∃ hj : j + 1 < q.length, (q[j] = x ∧ q[j + 1] = v0) ∨ (q[j] = v0 ∧ q[j + 1] = x) := by
            rintro ⟨j, hj, ⟨_, h⟩ | ⟨h, _⟩⟩
            · exact hq_nev0 _ (List.getElem_mem hj) h
            · exact hq_nev0 _ (List.getElem_mem (by omega)) h
          exact hshift_zero x v0 h1 h2
        have hne_pn : q[i - 1]'(by omega) ≠ q[i + 1]'(by omega) := by
          intro e
          have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq_nd)
            (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨i + 1, by omega⟩) e)
          dsimp only at h; omega
        have hsub : ({q[i - 1]'(by omega), q[i + 1]'(by omega)} : Finset V) ⊆ G.neighborFinset x := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rw [mem_neighborFinset, ← hqi]
          rcases hy with rfl | rfl
          · have hpeq : q[i - 1 + 1]'(by omega) = q[i]'(by omega) := by congr 1; omega
            rw [← hpeq]; exact (hq_adj (i - 1) (by omega)).1.symm
          · exact (hq_adj i (by omega)).1
        have hsum_pair : ∑ y ∈ G.neighborFinset x, shift x y =
            δPath (i - 1) (by omega) + δPath i (by omega) := by
          rw [← Finset.sum_subset hsub (fun y hy hnot => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            by_cases hyv0 : y = v0
            · rw [hyv0]; exact hsh_v0_zero
            · exact hnb_zero y hy hyv0 (fun _ => hnot.1) (fun _ => hnot.2))]
          rw [Finset.sum_pair hne_pn]
          have hpeq : q[i - 1 + 1]'(by omega) = q[i]'(by omega) := by congr 1; omega
          have h1 : shift x (q[i - 1]'(by omega)) = δPath (i - 1) (by omega) :=
            hshift_path_uniq x _ (i - 1) (by omega) (Or.inr ⟨rfl, hpeq.trans hqi⟩)
          have h2 : shift x (q[i + 1]'(by omega)) = δPath i (by omega) :=
            hshift_path_uniq x _ i (by omega) (Or.inl ⟨hqi, rfl⟩)
          rw [h1, h2]
        refine ⟨fun h => absurd hxq h, ?_, ?_⟩
        · intro hx_notR
          have hiev : i % 2 = 0 := (hq_par i hi).mp (hqi.symm ▸ hx_notR)
          rw [hsum_pair]
          have hi_ge2 : 2 ≤ i := by omega
          have hi_le : i + 2 < q.length := by omega
          have h1 : δPath (i - 1) (by omega) = midSign i (by omega) (by omega) := by
            dsimp only [δPath]
            have ha : i - 1 ≠ 0 := by omega
            have hb : i - 1 + 2 ≠ q.length := by omega
            have hc : (i - 1) % 2 ≠ 0 := by omega
            rw [dif_neg ha, dif_neg hb, if_neg hc]
            congr 1; omega
          have h2 : δPath i (by omega) = -midSign i (by omega) (by omega) := by
            dsimp only [δPath]
            have ha : i ≠ 0 := by omega
            have hb : i + 2 ≠ q.length := by omega
            rw [dif_neg ha, dif_neg hb, if_pos hiev]
          rw [h1, h2]; omega
        · intro _
          rw [hsum_pair]
          have hpm : ∀ k (hk : k + 1 < q.length), δPath k hk = 1 ∨ δPath k hk = -1 := by
            intro k hk
            dsimp only [δPath]
            split_ifs
            · rcases hδEnd_pm with h | h <;> omega
            · rcases hδEnd_pm with h | h <;> omega
            · rcases hmid_pm k (by omega) hk with h | h <;> omega
            · rcases hmid_pm (k + 1) (by omega) (by omega) with h | h <;> omega
          rcases hpm (i - 1) (by omega) with h1 | h1 <;> rcases hpm i (by omega) with h2 | h2 <;> rw [h1, h2]
          · exact ⟨1, by omega⟩
          · exact ⟨0, by omega⟩
          · exact ⟨0, by omega⟩
          · exact ⟨-1, by omega⟩
  · have hsum0 : ∑ y ∈ G.neighborFinset x, shift x y = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      have h1 : ¬ ((x = v0 ∧ (y = v1 ∨ y = vk)) ∨ (y = v0 ∧ (x = v1 ∨ x = vk))) := by
        have hv1 : x ≠ v1 := fun e => hxq (e ▸ List.getElem_mem (by omega))
        have hvk : x ≠ vk := fun e => hxq (e ▸ List.getElem_mem (by omega))
        rintro (⟨e, _⟩ | ⟨_, e | e⟩); exact hx0 e; exact hv1 e; exact hvk e
      have h2 : ¬ ∃ j : ℕ, ∃ hj : j + 1 < q.length, (q[j] = x ∧ q[j + 1] = y) ∨ (q[j] = y ∧ q[j + 1] = x) := by
        rintro ⟨j, hj, ⟨h, _⟩ | ⟨_, h⟩⟩
        · exact hxq (h ▸ List.getElem_mem (by omega))
        · exact hxq (h ▸ List.getElem_mem hj)
      exact hshift_zero x y h1 h2
    exact ⟨fun _ => hsum0, fun _ => hsum0, fun _ => by rw [hsum0]; exact ⟨0, rfl⟩⟩

/-- Step 4 of `lemma_rearranging`: shift weights by `±1` along the alternating cycle
`v0 - q[0] - ... - q[len-1] - v0` to resolve a conflict `wDeg G w0 v0 = wDeg G w0 u0`. -/
lemma rearranging_shift {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (v0 u0 : V) (R : Finset V) (hv0R : v0 ∉ R) (hu0R : u0 ∈ R)
    (q : List V)
    (hq_len : 3 ≤ q.length) (hq_nd : q.Nodup)
    (hq_nev0 : ∀ x ∈ q, x ≠ v0) (hq_neu0 : ∀ x ∈ q, x ≠ u0)
    (hq_adj : ∀ i (hi : i + 1 < q.length), G.Adj q[i] q[i + 1] ∧ (q[i] ∈ R ↔ q[i + 1] ∉ R))
    (hq0_notR : q[0]'(by omega) ∉ R) (hqend_notR : q[q.length - 1]'(by omega) ∉ R)
    (hq0_adj : G.Adj v0 (q[0]'(by omega))) (hqend_adj : G.Adj v0 (q[q.length - 1]'(by omega)))
    (w0 : Sym2 V → ℕ)
    (hw0_val : ∀ e ∈ G.edgeSet, w0 e = 1 ∨ w0 e = 2 ∨ w0 e = 3)
    (hw0_R_even : ∀ u ∈ R, Even (wDeg G w0 u))
    (hw0_v0_even : Even (wDeg G w0 v0))
    (hconf : wDeg G w0 v0 = wDeg G w0 u0)
    (δEnd : ℤ) (hδEnd_pm : δEnd = 1 ∨ δEnd = -1)
    (hδEnd_v1 : 1 ≤ (w0 s(v0, q[0]'(by omega)) : ℤ) + δEnd ∧ (w0 s(v0, q[0]'(by omega)) : ℤ) + δEnd ≤ 3)
    (hδEnd_vk : 1 ≤ (w0 s(v0, q[q.length - 1]'(by omega)) : ℤ) + δEnd ∧ (w0 s(v0, q[q.length - 1]'(by omega)) : ℤ) + δEnd ≤ 3)
    (hδEnd_start : 1 ≤ (w0 s(q[0]'(by omega), q[1]'(by omega)) : ℤ) - δEnd ∧ (w0 s(q[0]'(by omega), q[1]'(by omega)) : ℤ) - δEnd ≤ 3)
    (hδEnd_end : 1 ≤ (w0 s(q[q.length - 2]'(by omega), q[q.length - 1]'(by omega)) : ℤ) - δEnd ∧ (w0 s(q[q.length - 2]'(by omega), q[q.length - 1]'(by omega)) : ℤ) - δEnd ≤ 3)
    (hmid_sum : ∀ m (hm1 : 0 < m) (hm2 : m + 1 < q.length), q[m] ∉ R →
      w0 s(q[m - 1], q[m]) + w0 s(q[m], q[m + 1]) = 3 ∨
      w0 s(q[m - 1], q[m]) + w0 s(q[m], q[m + 1]) = 4 ∨
      w0 s(q[m - 1], q[m]) + w0 s(q[m], q[m + 1]) = 5) :
    ∃ w' : Sym2 V → ℕ,
      (∀ e ∈ G.edgeSet, w' e = 1 ∨ w' e = 2 ∨ w' e = 3) ∧
      (∀ v : V, v ≠ v0 → v ∉ R → wDeg G w' v = wDeg G w0 v) ∧
      (∀ u ∈ R, Even (wDeg G w' u)) ∧
      Even (wDeg G w' v0) ∧
      wDeg G w' v0 ≠ wDeg G w' u0 := by
  classical
  have hu0_ne_v0 : u0 ≠ v0 := fun e => hv0R (e ▸ hu0R)
  have hq_par : ∀ i (hi : i < q.length), q[i] ∉ R ↔ i % 2 = 0 := by
    intro i
    induction i with
    | zero => intro _; simp [hq0_notR]
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hadj := (hq_adj i hi).2
      constructor <;> intro h
      · have h1 : q[i] ∈ R := hadj.mpr h
        have h2 : i % 2 ≠ 0 := fun e => (hprev.mpr e) h1
        omega
      · intro hR
        have h1 : q[i] ∉ R := fun h0 => hadj.mp h0 hR
        have h2 : i % 2 = 0 := hprev.mp h1
        omega
  have hq_len_odd : (q.length - 1) % 2 = 0 := (hq_par (q.length - 1) (by omega)).mp hqend_notR
  let v1 : V := q[0]'(by omega)
  let vk : V := q[q.length - 1]'(by omega)
  have hv1_ne_vk : v1 ≠ vk := by
    intro e
    have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq_nd)
      (a₁ := ⟨0, by omega⟩) (a₂ := ⟨q.length - 1, by omega⟩) e)
    dsimp only at h; omega
  let midSign (i : ℕ) (hi1 : 0 < i) (hi2 : i + 1 < q.length) : ℤ :=
    if w0 s(q[i - 1], q[i]) < 3 ∧ 1 < w0 s(q[i], q[i + 1]) then 1 else -1
  let δPath (j : ℕ) (hj : j + 1 < q.length) : ℤ :=
    if h0 : j = 0 then -δEnd
    else if h2 : j + 2 = q.length then -δEnd
    else if j % 2 = 0 then -midSign j (by omega) hj
    else midSign (j + 1) (by omega) (by omega)
  have hshift_ex : ∃ shift : V → V → ℤ,
      (∀ u v, ((u = v0 ∧ (v = v1 ∨ v = vk)) ∨ (v = v0 ∧ (u = v1 ∨ u = vk))) → shift u v = δEnd) ∧
      (∀ u v j (hj : j + 1 < q.length), (q[j] = u ∧ q[j + 1] = v) ∨ (q[j] = v ∧ q[j + 1] = u) → shift u v = δPath j hj) ∧
      (∀ u v, ¬ ((u = v0 ∧ (v = v1 ∨ v = vk)) ∨ (v = v0 ∧ (u = v1 ∨ u = vk))) →
              ¬ (∃ j : ℕ, ∃ hj : j + 1 < q.length, (q[j] = u ∧ q[j + 1] = v) ∨ (q[j] = v ∧ q[j + 1] = u)) →
              shift u v = 0) ∧
      (∀ u v, shift u v = shift v u) := by
    let shift0 (u v : V) : ℤ :=
      if (u = v0 ∧ (v = v1 ∨ v = vk)) ∨ (v = v0 ∧ (u = v1 ∨ u = vk)) then δEnd
      else if h : ∃ j : ℕ, ∃ hj : j + 1 < q.length, (q[j] = u ∧ q[j + 1] = v) ∨ (q[j] = v ∧ q[j + 1] = u) then
        δPath h.choose h.choose_spec.choose
      else 0
    have hpath_uniq : ∀ (u v : V) (j : ℕ) (hj : j + 1 < q.length),
        (q[j] = u ∧ q[j + 1] = v) ∨ (q[j] = v ∧ q[j + 1] = u) →
        shift0 u v = δPath j hj := by
      intro u v j hj hpair
      have hnotv0 : ¬ ((u = v0 ∧ (v = v1 ∨ v = vk)) ∨ (v = v0 ∧ (u = v1 ∨ u = vk))) := by
        have hjlt : j < q.length := by omega
        have h1 : q[j]'hjlt ≠ v0 := hq_nev0 _ (List.getElem_mem hjlt)
        have h2 : q[j + 1]'hj ≠ v0 := hq_nev0 _ (List.getElem_mem hj)
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rintro (⟨e, _⟩ | ⟨e, _⟩); exact h1 e; exact h2 e
        · rintro (⟨e, _⟩ | ⟨e, _⟩); exact h2 e; exact h1 e
      have hex : ∃ i : ℕ, ∃ hi : i + 1 < q.length, (q[i] = u ∧ q[i + 1] = v) ∨ (q[i] = v ∧ q[i + 1] = u) :=
        ⟨j, hj, hpair⟩
      dsimp only [shift0]
      rw [if_neg hnotv0, dif_pos hex]
      have hjeq : hex.choose = j := by
        let i := hex.choose
        have hi := hex.choose_spec.choose
        have hpi := hex.choose_spec.choose_spec
        rcases hpair with ⟨hu, hv⟩ | ⟨hv, hu⟩ <;> rcases hpi with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩
        · have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq_nd)
            (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) (hi1.trans hu.symm))
          simpa using h
        · have h1 := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq_nd)
            (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j + 1, hj⟩) (hi1.trans hv.symm))
          have h2 := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq_nd)
            (a₁ := ⟨i + 1, hi⟩) (a₂ := ⟨j, by omega⟩) (hi2.trans hu.symm))
          dsimp only at h1 h2; omega
        · have h1 := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq_nd)
            (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j + 1, hj⟩) (hi1.trans hu.symm))
          have h2 := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq_nd)
            (a₁ := ⟨i + 1, hi⟩) (a₂ := ⟨j, by omega⟩) (hi2.trans hv.symm))
          dsimp only at h1 h2; omega
        · have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq_nd)
            (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) (hi1.trans hv.symm))
          simpa using h
      congr 1
    refine ⟨shift0, fun u v h => by dsimp only [shift0]; rw [if_pos h], hpath_uniq,
      fun u v h1 h2 => by dsimp only [shift0]; rw [if_neg h1, dif_neg h2], fun u v => ?_⟩
    by_cases h1 : (u = v0 ∧ (v = v1 ∨ v = vk)) ∨ (v = v0 ∧ (u = v1 ∨ u = vk))
    · have h2 : (v = v0 ∧ (u = v1 ∨ u = vk)) ∨ (u = v0 ∧ (v = v1 ∨ v = vk)) := Or.symm h1
      dsimp only [shift0]; rw [if_pos h1, if_pos h2]
    · by_cases hp : ∃ j : ℕ, ∃ hj : j + 1 < q.length, (q[j] = u ∧ q[j + 1] = v) ∨ (q[j] = v ∧ q[j + 1] = u)
      · obtain ⟨j, hj, hpair⟩ := hp
        rw [hpath_uniq u v j hj hpair, hpath_uniq v u j hj (Or.symm hpair)]
      · have h2 : ¬ ((v = v0 ∧ (u = v1 ∨ u = vk)) ∨ (u = v0 ∧ (v = v1 ∨ v = vk))) := fun h => h1 (Or.symm h)
        have hp2 : ¬ ∃ j : ℕ, ∃ hj : j + 1 < q.length, (q[j] = v ∧ q[j + 1] = u) ∨ (q[j] = u ∧ q[j + 1] = v) := by
          rintro ⟨j, hj, h⟩; exact hp ⟨j, hj, Or.symm h⟩
        dsimp only [shift0]; rw [if_neg h1, dif_neg hp, if_neg h2, dif_neg hp2]
  obtain ⟨shift, hshift_end, hshift_path_uniq, hshift_zero, hshift_sym⟩ := hshift_ex
  let wfn1 (u v : V) : ℕ := ((w0 s(u, v) : ℤ) + shift u v).toNat
  have hwfn1_sym : ∀ u v, wfn1 u v = wfn1 v u := by
    intro u v; dsimp only [wfn1]; rw [Sym2.eq_swap, hshift_sym]
  let w' : Sym2 V → ℕ := sym2OfFn wfn1 hwfn1_sym
  have hw'_in_range : ∀ u v, G.Adj u v →
      1 ≤ (w0 s(u, v) : ℤ) + shift u v ∧ (w0 s(u, v) : ℤ) + shift u v ≤ 3 := by
    intro u v huv
    have hw0_uv := hw0_val s(u, v) huv
    by_cases hend : (u = v0 ∧ (v = v1 ∨ v = vk)) ∨ (v = v0 ∧ (u = v1 ∨ u = vk))
    · rw [hshift_end u v hend]
      rcases hend with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
      · exact hδEnd_v1
      · exact hδEnd_vk
      · rw [Sym2.eq_swap]; exact hδEnd_v1
      · rw [Sym2.eq_swap]; exact hδEnd_vk
    · by_cases hpath : ∃ j : ℕ, ∃ hj : j + 1 < q.length, (q[j] = u ∧ q[j + 1] = v) ∨ (q[j] = v ∧ q[j + 1] = u)
      · obtain ⟨j, hj, hpair⟩ := hpath
        rw [hshift_path_uniq u v j hj hpair]
        have hw0_qj : w0 s(u, v) = w0 s(q[j], q[j + 1]) := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; rw [Sym2.eq_swap]
        rw [hw0_qj]
        by_cases hj0 : j = 0
        · subst hj0
          have hδ : δPath 0 hj = -δEnd := by dsimp only [δPath]; rw [dif_pos rfl]
          have h01 : q[0 + 1]'(by omega) = q[1]'(by omega) := rfl
          rw [hδ, h01]; have := hδEnd_start; omega
        · by_cases hjl : j + 2 = q.length
          · have hδ : δPath j hj = -δEnd := by dsimp only [δPath]; rw [dif_neg hj0, dif_pos hjl]
            rw [hδ]
            have h1 : q[j] = q[q.length - 2]'(by omega) := by congr 1; omega
            have h2 : q[j + 1] = q[q.length - 1]'(by omega) := by congr 1; omega
            rw [h1, h2]; have := hδEnd_end; omega
          · by_cases hjev : j % 2 = 0
            · have hδ : δPath j hj = -midSign j (by omega) hj := by
                dsimp only [δPath]; rw [dif_neg hj0, dif_neg hjl, if_pos hjev]
              rw [hδ]
              have hsum := hmid_sum j (by omega) hj ((hq_par j (by omega)).mpr hjev)
              have hadj_prev : G.Adj q[j - 1] q[j] := by
                have hpeq : q[j - 1 + 1]'(by omega) = q[j]'(by omega) := by congr 1; omega
                rw [← hpeq]; exact (hq_adj (j - 1) (by omega)).1
              have hval_prev := hw0_val s(q[j - 1], q[j]) hadj_prev
              have hval_curr := hw0_qj ▸ hw0_uv
              dsimp only [midSign]
              split_ifs <;> rcases hsum with hs | hs | hs <;> omega
            · have hj1ev : (j + 1) % 2 = 0 := by omega
              have hj2lt : j + 2 < q.length := by omega
              have hδ : δPath j hj = midSign (j + 1) (by omega) hj2lt := by
                dsimp only [δPath]; rw [dif_neg hj0, dif_neg hjl, if_neg hjev]
              rw [hδ]
              have hsum := hmid_sum (j + 1) (by omega) hj2lt ((hq_par (j + 1) (by omega)).mpr hj1ev)
              have hval_curr := hw0_qj ▸ hw0_uv
              have hval_next := hw0_val s(q[j + 1], q[j + 2]) (hq_adj (j + 1) hj2lt).1
              have hpeq : q[j + 1 - 1]'(by omega) = q[j]'(by omega) := rfl
              dsimp only [midSign]
              rw [hpeq] at hsum ⊢
              split_ifs <;> rcases hsum with hs | hs | hs <;> omega
      · rw [hshift_zero u v hend hpath, add_zero]; rcases hw0_uv with h | h | h <;> omega
  have hwDeg_diff : ∀ x : V,
      (wDeg G w' x : ℤ) = (wDeg G w0 x : ℤ) + ∑ y ∈ G.neighborFinset x, shift x y := by
    intro x
    unfold wDeg
    rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hr := hw'_in_range x y ((G.mem_neighborFinset _ _).mp hy)
    change ((((w0 s(x, y) : ℤ) + shift x y).toNat : ℕ) : ℤ) = _
    omega
  have hsh_v0 : ∑ y ∈ G.neighborFinset v0, shift v0 y = 2 * δEnd := by
    have hterm : ∀ y ∈ G.neighborFinset v0, shift v0 y = if y = v1 ∨ y = vk then δEnd else 0 := by
      intro y _
      by_cases hy : y = v1 ∨ y = vk
      · rw [if_pos hy]; exact hshift_end v0 y (Or.inl ⟨rfl, hy⟩)
      · rw [if_neg hy]
        have h1 : ¬ ((v0 = v0 ∧ (y = v1 ∨ y = vk)) ∨ (y = v0 ∧ (v0 = v1 ∨ v0 = vk))) := by
          have hv1ne : v0 ≠ v1 := (hq_nev0 _ (List.getElem_mem (by omega))).symm
          have hvkne : v0 ≠ vk := (hq_nev0 _ (List.getElem_mem (by omega))).symm
          rintro (⟨_, h⟩ | ⟨_, h | h⟩)
          · exact hy h
          · exact hv1ne h
          · exact hvkne h
        have h2 : ¬ ∃ j : ℕ, ∃ hj : j + 1 < q.length, (q[j] = v0 ∧ q[j + 1] = y) ∨ (q[j] = y ∧ q[j + 1] = v0) := by
          rintro ⟨j, hj, ⟨hj0, _⟩ | ⟨_, hj1⟩⟩
          · exact hq_nev0 _ (List.getElem_mem (by omega)) hj0
          · exact hq_nev0 _ (List.getElem_mem hj) hj1
        exact hshift_zero v0 y h1 h2
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hf : (G.neighborFinset v0).filter (fun y => y = v1 ∨ y = vk) = {v1, vk} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> exact (G.mem_neighborFinset _ _).mpr ‹_›, h⟩⟩
    rw [hf, Finset.sum_const, nsmul_eq_mul, Finset.card_pair hv1_ne_vk]; ring
  have hsh_other := rearranging_shift_sum_other G v0 R q hq_len hq_nd hq_nev0 hq_adj hq_par
    hq_len_odd hq0_adj hqend_adj δEnd hδEnd_pm midSign (fun i hi1 hi2 => by dsimp only [midSign]; split_ifs <;> simp)
    shift hshift_end hshift_path_uniq hshift_zero
  refine ⟨w', ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hr := hw'_in_range u v (G.mem_edgeSet.mp he)
      have hval : w' s(u, v) = ((w0 s(u, v) : ℤ) + shift u v).toNat := rfl
      rw [hval]
      omega
  · intro v hv0 hvR
    have h1 := hwDeg_diff v
    rw [(hsh_other v hv0).2.1 hvR, add_zero] at h1
    omega
  · intro u huR
    have hu0 : u ≠ v0 := fun e => hv0R (e ▸ huR)
    have hdiff_u := hwDeg_diff u
    obtain ⟨r1, hr1⟩ := hw0_R_even u huR
    obtain ⟨r2, hr2⟩ := (hsh_other u hu0).2.2 huR
    rw [Nat.even_iff]; omega
  · have hdiff_v0 := hwDeg_diff v0
    rw [hsh_v0] at hdiff_v0
    obtain ⟨r, hr⟩ := hw0_v0_even
    rw [Nat.even_iff]; omega
  · have h1 := hwDeg_diff v0
    have h2 := hwDeg_diff u0
    have hu0_notq : u0 ∉ q := fun h => hq_neu0 u0 h rfl
    rw [hsh_v0] at h1
    rw [(hsh_other u0 hu0_ne_v0).1 hu0_notq, add_zero] at h2
    rcases hδEnd_pm with h | h <;> omega

/-- Helper for `lemma_rearranging`: assemble `w0` from `w1`, `w2v0`, `w3` and verify its properties. -/
lemma rearranging_build_w0 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (v0 u0 v1 : V) (R : Finset V) (hv0R : v0 ∉ R) (hu0R : u0 ∈ R)
    (hR_ind_V : ∀ u ∈ R, ∀ w ∈ R, ¬ G.Adj u w)
    (hNR : (G.neighborFinset v0).filter (· ∈ R) = {u0})
    (hv1_notR : v1 ∉ R) (hv1_adj : G.Adj v0 v1)
    (isCaseB : Bool)
    (w1 : Sym2 {v : V // v ∈ Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R)} → ℕ)
    (f : {v : V // v ∈ Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R)} → ℤ)
    (hw1_val : ∀ e ∈ (G.induce (Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R) : Set V)).edgeSet,
      w1 e = 1 ∨ w1 e = 2 ∨ w1 e = 3)
    (w3 : Sym2 {v : V // v ≠ v0} → ℕ)
    (hw3_val : ∀ e ∈ (bipGraph (G.induce {v : V | v ≠ v0})
      (Finset.univ.filter (fun v : {x : V // x ≠ v0} => v.1 ∈ R))).edgeSet,
      w3 e = 1 ∨ w3 e = 2 ∨ w3 e = 3)
    (hw3_R : ∀ v ∈ Finset.univ.filter (fun x : {x : V // x ≠ v0} => x.1 ∈ R),
      Odd (wDeg (bipGraph (G.induce {x : V | x ≠ v0}) (Finset.univ.filter (fun x : {x : V // x ≠ v0} => x.1 ∈ R))) w3 v) ↔
      v ∈ (if isCaseB = true then ({⟨u0, fun e => hv0R (e ▸ hu0R)⟩} : Finset {x : V // x ≠ v0}) else ∅))
    (hw3_B : ∀ v ∉ Finset.univ.filter (fun x : {x : V // x ≠ v0} => x.1 ∈ R),
      (wDeg (bipGraph (G.induce {x : V | x ≠ v0}) (Finset.univ.filter (fun x : {x : V // x ≠ v0} => x.1 ∈ R))) w3 v : ℤ) =
      let B := Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R)
      let w2v0 (x : V) : ℕ := if isCaseB = true then (if x = u0 ∨ x = v1 then 3 else 2) else 2
      if hv : v ∈ (Finset.univ.filter (fun x : {x : V // x ≠ v0} => x.1 ∈ R))ᶜ then
        let hvB : v.1 ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2, by simpa using hv⟩
        if G.Adj v0 v.1 then f ⟨v.1, hvB⟩ - (wDeg (G.induce (B : Set V)) w1 ⟨v.1, hvB⟩ : ℤ) - (w2v0 v.1 : ℤ)
        else f ⟨v.1, hvB⟩ - (wDeg (G.induce (B : Set V)) w1 ⟨v.1, hvB⟩ : ℤ)
      else 0) :
    let B := Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R)
    let w2v0 (x : V) : ℕ := if isCaseB = true then (if x = u0 ∨ x = v1 then 3 else 2) else 2
    ∃ w0 : Sym2 V → ℕ,
      (∀ x : V, w0 s(v0, x) = w2v0 x) ∧
      (∀ (u v : V) (hu : u ∈ B) (hv : v ∈ B), w0 s(u, v) = w1 s(⟨u, hu⟩, ⟨v, hv⟩)) ∧
      (∀ (u v : V) (hu : u ≠ v0) (hv : v ≠ v0), ¬ (u ∈ B ∧ v ∈ B) → w0 s(u, v) = w3 s(⟨u, hu⟩, ⟨v, hv⟩)) ∧
      (∀ e ∈ G.edgeSet, w0 e = 1 ∨ w0 e = 2 ∨ w0 e = 3) ∧
      (∀ (v : {v : V // v ∈ B}), (wDeg G w0 v.1 : ℤ) = f v) ∧
      (∀ u ∈ R, Even (wDeg G w0 u)) ∧
      Even (wDeg G w0 v0) := by
  let V' := {v : V // v ≠ v0}
  let G' : SimpleGraph V' := G.induce {v : V | v ≠ v0}
  let Rv : Finset V' := Finset.univ.filter (fun v => v.1 ∈ R)
  let Bv : Finset V' := Rvᶜ
  let B : Finset V := Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R)
  let w2v0 (x : V) : ℕ := if isCaseB = true then (if x = u0 ∨ x = v1 then 3 else 2) else 2
  let R'v : Finset V' := if isCaseB = true then {⟨u0, fun e => hv0R (e ▸ hu0R)⟩} else ∅
  have hu0_adj_v0 : G.Adj v0 u0 := by
    have : u0 ∈ (G.neighborFinset v0).filter (· ∈ R) := by rw [hNR]; simp
    exact (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp this).1
  have hw0_ex : ∃ w0 : Sym2 V → ℕ,
      (∀ x : V, w0 s(v0, x) = w2v0 x) ∧
      (∀ (u v : V) (hu : u ∈ B) (hv : v ∈ B), w0 s(u, v) = w1 s(⟨u, hu⟩, ⟨v, hv⟩)) ∧
      (∀ (u v : V) (hu : u ≠ v0) (hv : v ≠ v0), ¬ (u ∈ B ∧ v ∈ B) → w0 s(u, v) = w3 s(⟨u, hu⟩, ⟨v, hv⟩)) := by
    let wfn0 (u v : V) : ℕ :=
      if h1 : u = v0 then w2v0 v
      else if h2 : v = v0 then w2v0 u
      else if hB : u ∈ B ∧ v ∈ B then w1 s(⟨u, hB.1⟩, ⟨v, hB.2⟩)
      else w3 s(⟨u, h1⟩, ⟨v, h2⟩)
    have hwfn0_sym : ∀ u v, wfn0 u v = wfn0 v u := by
      intro u v; dsimp only [wfn0]
      by_cases h1 : u = v0
      · by_cases h2 : v = v0; rw [h1, h2]; rw [dif_pos h1, dif_neg h2, dif_pos h1]
      · by_cases h2 : v = v0; rw [dif_neg h1, dif_pos h2, dif_pos h2]
        rw [dif_neg h1, dif_neg h2, dif_neg h2, dif_neg h1]
        by_cases hB : u ∈ B ∧ v ∈ B
        · have hB' : v ∈ B ∧ u ∈ B := ⟨hB.2, hB.1⟩; rw [dif_pos hB, dif_pos hB', Sym2.eq_swap]
        · have hB' : ¬ (v ∈ B ∧ u ∈ B) := fun e => hB ⟨e.2, e.1⟩; rw [dif_neg hB, dif_neg hB', Sym2.eq_swap]
    refine ⟨sym2OfFn wfn0 hwfn0_sym, ?_, ?_, ?_⟩
    · intro x; change wfn0 v0 x = _; dsimp only [wfn0]; rw [dif_pos rfl]
    · intro u v hu hv
      have h1 : u ≠ v0 := (Finset.mem_filter.mp hu).2.1
      have h2 : v ≠ v0 := (Finset.mem_filter.mp hv).2.1
      change wfn0 u v = _; dsimp only [wfn0]; rw [dif_neg h1, dif_neg h2, dif_pos ⟨hu, hv⟩]
    · intro u v hu hv hnotB
      change wfn0 u v = _; dsimp only [wfn0]; rw [dif_neg hu, dif_neg hv, dif_neg hnotB]
  obtain ⟨w0, hw0_v0, hw0_BB, hw0_bip⟩ := hw0_ex
  refine ⟨w0, hw0_v0, hw0_BB, hw0_bip, ?_, ?_, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp he
      by_cases h1 : u = v0
      · rw [h1, hw0_v0]; dsimp only [w2v0]; split_ifs <;> simp
      · by_cases h2 : v = v0
        · rw [Sym2.eq_swap, h2, hw0_v0]; dsimp only [w2v0]; split_ifs <;> simp
        · by_cases hB : u ∈ B ∧ v ∈ B
          · rw [hw0_BB u v hB.1 hB.2]; exact hw1_val s(⟨u, hB.1⟩, ⟨v, hB.2⟩) huv
          · rw [hw0_bip u v h1 h2 hB]
            have hbip_uv : (bipGraph G' Rv).Adj ⟨u, h1⟩ ⟨v, h2⟩ := by
              refine ⟨huv, ?_⟩
              simp only [Rv, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases huR : u ∈ R
              · exact ⟨fun _ hvR => hR_ind_V u huR v hvR huv, fun _ => huR⟩
              · have hvR : v ∈ R := by
                  by_contra hvR
                  exact hB ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, huR⟩,
                            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hvR⟩⟩
                exact ⟨fun h => absurd h huR, fun h => absurd hvR h⟩
            exact hw3_val s(⟨u, h1⟩, ⟨v, h2⟩) hbip_uv
  · rintro ⟨v, hvB⟩
    have hv0 : v ≠ v0 := (Finset.mem_filter.mp hvB).2.1
    have hvR : v ∉ R := (Finset.mem_filter.mp hvB).2.2
    have hvBv : (⟨v, hv0⟩ : V') ∈ Bv := by simp [Bv, Rv, hvR]
    have hsplit : wDeg G w0 v =
        (∑ u ∈ (G.neighborFinset v).filter (· ∈ B), w0 s(v, u)) +
        (∑ u ∈ (G.neighborFinset v).filter (· ∈ R), w0 s(v, u)) +
        (if G.Adj v0 v then w2v0 v else 0) := by
      rw [wDeg_split G w0 B v, add_assoc]
      congr 1
      have hdisj : Disjoint ((G.neighborFinset v).filter (· ∈ R))
          ((G.neighborFinset v).filter (· = v0)) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        exact hv0R ((Finset.mem_filter.mp h2).2 ▸ (Finset.mem_filter.mp h1).2)
      have hunion : (G.neighborFinset v).filter (· ∉ B) =
          (G.neighborFinset v).filter (· ∈ R) ∪ (G.neighborFinset v).filter (· = v0) := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter, B, Finset.mem_univ, true_and, not_and, not_not]
        constructor
        · intro ⟨h1, h2⟩; by_cases hu0 : u = v0; exact Or.inr ⟨h1, hu0⟩; exact Or.inl ⟨h1, h2 hu0⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, rfl⟩); exact ⟨h1, fun _ => h2⟩; exact ⟨h1, fun h => absurd rfl h⟩
      rw [hunion, Finset.sum_union hdisj]
      congr 1
      by_cases hadj : G.Adj v0 v
      · rw [if_pos hadj]
        have hEq : (G.neighborFinset v).filter (· = v0) = {v0} := by
          ext u; simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hadj.symm, h⟩⟩
        rw [hEq, Finset.sum_singleton, Sym2.eq_swap, hw0_v0]
      · rw [if_neg hadj]
        have hEq : (G.neighborFinset v).filter (· = v0) = ∅ := by
          ext u; simp only [Finset.mem_filter, mem_neighborFinset, Finset.notMem_empty, iff_false]
          rintro ⟨h1, rfl⟩; exact hadj h1.symm
        rw [hEq, Finset.sum_empty]
    have hpartB : ∑ u ∈ (G.neighborFinset v).filter (· ∈ B), w0 s(v, u) =
        wDeg (G.induce (Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R) : Set V)) w1 ⟨v, hvB⟩ := by
      unfold wDeg
      refine Finset.sum_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).2⟩) ?_ ?_ ?_ ?_
      · intro u hu; exact ((G.induce _).mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hu).1)
      · intro u1 _ u2 _ h; exact congrArg Subtype.val h
      · intro b hb; exact ⟨b.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (((G.induce _).mem_neighborFinset _ _).mp hb), b.2⟩, Subtype.ext rfl⟩
      · intro u hu; exact hw0_BB v u hvB (Finset.mem_filter.mp hu).2
    have hpartR : ∑ u ∈ (G.neighborFinset v).filter (· ∈ R), w0 s(v, u) =
        wDeg (bipGraph (G.induce {x : V | x ≠ v0}) (Finset.univ.filter (fun x : {x : V // x ≠ v0} => x.1 ∈ R))) w3 ⟨v, hv0⟩ := by
      unfold wDeg
      refine Finset.sum_bij (fun u hu => ⟨u, fun e => hv0R (e ▸ (Finset.mem_filter.mp hu).2)⟩) ?_ ?_ ?_ ?_
      · intro u hu
        have ⟨hnb, huR⟩ := Finset.mem_filter.mp hu
        rw [mem_neighborFinset]; refine ⟨(G.mem_neighborFinset _ _).mp hnb, ?_⟩
        simp [hvR, huR]
      · intro u1 _ u2 _ h; exact congrArg Subtype.val h
      · intro b hb
        have hbip := ((bipGraph (G.induce {x : V | x ≠ v0}) (Finset.univ.filter (fun x : {x : V // x ≠ v0} => x.1 ∈ R))).mem_neighborFinset _ _).mp hb
        dsimp only [bipGraph] at hbip
        obtain ⟨hadj, hbip_b⟩ := hbip
        have hbR : b.1 ∈ R := by
          have hvn : (⟨v, hv0⟩ : V') ∉ Finset.univ.filter (fun x : {x : V // x ≠ v0} => x.1 ∈ R) := by simp [hvR]
          have hbRv : b ∈ Finset.univ.filter (fun x : {x : V // x ≠ v0} => x.1 ∈ R) := by
            by_contra hbn; exact hvn (hbip_b.mpr hbn)
          exact (Finset.mem_filter.mp hbRv).2
        exact ⟨b.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, hbR⟩, Subtype.ext rfl⟩
      · intro u hu
        have huR : u ∈ R := (Finset.mem_filter.mp hu).2
        have hu0 : u ≠ v0 := fun e => hv0R (e ▸ huR)
        have huB : u ∉ B := fun h => (Finset.mem_filter.mp h).2.2 huR
        exact hw0_bip v u hv0 hu0 (fun h => huB h.2)
    rw [hsplit, hpartB, hpartR, Nat.cast_add, Nat.cast_add, hw3_B ⟨v, hv0⟩ (by simp [hvR])]
    dsimp only [w2v0]
    rw [dif_pos hvBv]
    by_cases hadj : G.Adj v0 v
    · rw [if_pos hadj, if_pos hadj]; omega
    · rw [if_neg hadj, if_neg hadj]; omega
  · intro u huR
    have hu0 : u ≠ v0 := fun e => hv0R (e ▸ huR)
    have hsplit : wDeg G w0 u =
        wDeg (bipGraph (G.induce {x : V | x ≠ v0}) (Finset.univ.filter (fun x : {x : V // x ≠ v0} => x.1 ∈ R))) w3 ⟨u, hu0⟩ +
        if G.Adj v0 u then w2v0 u else 0 := by
      unfold wDeg
      have hnb_split : G.neighborFinset u =
          ((G.neighborFinset u).filter (· ≠ v0)) ∪ ((G.neighborFinset u).filter (· = v0)) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => by by_cases hx : x = v0; exact Or.inr ⟨h, hx⟩; exact Or.inl ⟨h, hx⟩,
               fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
      have hdisj : Disjoint ((G.neighborFinset u).filter (· ≠ v0)) ((G.neighborFinset u).filter (· = v0)) := by
        rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [hnb_split, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
        · intro x hx
          have ⟨hnb, _⟩ := Finset.mem_filter.mp hx
          have hux : G.Adj u x := (G.mem_neighborFinset _ _).mp hnb
          have hxR : x ∉ R := fun h => hR_ind_V u huR x h hux
          rw [mem_neighborFinset]; refine ⟨hux, ?_⟩; simp [huR, hxR]
        · intro x1 _ x2 _ h; exact congrArg Subtype.val h
        · intro b hb
          have ⟨hadj, _⟩ := ((bipGraph (G.induce {x : V | x ≠ v0}) (Finset.univ.filter (fun x : {x : V // x ≠ v0} => x.1 ∈ R))).mem_neighborFinset _ _).mp hb
          exact ⟨b.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, b.2⟩, Subtype.ext rfl⟩
        · intro x hx
          have hx0 : x ≠ v0 := (Finset.mem_filter.mp hx).2
          have huB : u ∉ B := fun h => (Finset.mem_filter.mp h).2.2 huR
          exact hw0_bip u x hu0 hx0 (fun h => huB h.1)
      · by_cases hadj : G.Adj v0 u
        · rw [if_pos hadj]
          have hEq : (G.neighborFinset u).filter (· = v0) = {v0} := by
            ext x; simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hadj.symm, h⟩⟩
          rw [hEq, Finset.sum_singleton, Sym2.eq_swap, hw0_v0]
        · rw [if_neg hadj]
          have hEq : (G.neighborFinset u).filter (· = v0) = ∅ := by
            ext x; simp only [Finset.mem_filter, mem_neighborFinset, Finset.notMem_empty, iff_false]
            rintro ⟨h1, rfl⟩; exact hadj h1.symm
          rw [hEq, Finset.sum_empty]
    rw [hsplit]
    have hodd_iff := hw3_R ⟨u, hu0⟩ (by simp [huR])
    by_cases hadj : G.Adj v0 u
    · have hu_eq : u = u0 := by
        have hm : u ∈ (G.neighborFinset v0).filter (· ∈ R) :=
          Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, huR⟩
        rw [hNR, Finset.mem_singleton] at hm; exact hm
      rw [if_pos hadj]
      by_cases hcb : isCaseB = true
      · have hm : (⟨u, hu0⟩ : V') ∈ R'v := by simp [R'v, hcb, hu_eq]
        obtain ⟨r, hr⟩ := hodd_iff.mpr hm
        dsimp only [w2v0]; rw [if_pos hcb, if_pos (Or.inl hu_eq)]
        exact ⟨r + 2, by omega⟩
      · have hm : (⟨u, hu0⟩ : V') ∉ R'v := by simp [R'v, hcb]
        have hev : Even (wDeg (bipGraph (G.induce {x : V | x ≠ v0}) (Finset.univ.filter (fun x : {x : V // x ≠ v0} => x.1 ∈ R))) w3 ⟨u, hu0⟩) :=
          Nat.not_odd_iff_even.mp (fun h => hm (hodd_iff.mp h))
        obtain ⟨r, hr⟩ := hev
        dsimp only [w2v0]; rw [if_neg hcb]
        exact ⟨r + 1, by omega⟩
    · have hu_ne : u ≠ u0 := fun e => hadj (e ▸ hu0_adj_v0)
      have hm : (⟨u, hu0⟩ : V') ∉ R'v := by
        dsimp only [R'v]; split_ifs <;> simp [hu_ne]
      have hev : Even (wDeg (bipGraph (G.induce {x : V | x ≠ v0}) (Finset.univ.filter (fun x : {x : V // x ≠ v0} => x.1 ∈ R))) w3 ⟨u, hu0⟩) :=
        Nat.not_odd_iff_even.mp (fun h => hm (hodd_iff.mp h))
      rw [if_neg hadj, add_zero]; exact hev
  · unfold wDeg
    have hterm : ∀ x ∈ G.neighborFinset v0, w0 s(v0, x) = w2v0 x := fun x _ => hw0_v0 x
    rw [Finset.sum_congr rfl hterm]
    by_cases hcb : isCaseB = true
    · have hu0_mem : u0 ∈ G.neighborFinset v0 := (G.mem_neighborFinset _ _).mpr hu0_adj_v0
      have hv1_mem : v1 ∈ G.neighborFinset v0 := (G.mem_neighborFinset _ _).mpr hv1_adj
      have hne : u0 ≠ v1 := fun e => hv1_notR (e ▸ hu0R)
      have hsum : ∑ x ∈ G.neighborFinset v0, w2v0 x =
          ∑ x ∈ G.neighborFinset v0, (2 + if x = u0 ∨ x = v1 then 1 else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [w2v0]; rw [if_pos hcb]; split_ifs <;> omega
      rw [hsum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.sum_filter]
      have hf : (G.neighborFinset v0).filter (fun x => x = u0 ∨ x = v1) = {u0, v1} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
      rw [hf, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_pair hne]
      exact ⟨(G.neighborFinset v0).card + 1, by omega⟩
    · have ht : ∀ x ∈ G.neighborFinset v0, w2v0 x = 2 := by
        intro x _; dsimp only [w2v0]; rw [if_neg hcb]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul]
      exact ⟨(G.neighborFinset v0).card, by omega⟩

/-- Helper for `lemma_rearranging`: verifying properness from `B`, `R`, `v0`, and `u0` conditions. -/
lemma rearranging_finish {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (v0 u0 : V) (R : Finset V) (hR_ind_V : ∀ u ∈ R, ∀ w ∈ R, ¬ G.Adj u w)
    (hNR : (G.neighborFinset v0).filter (· ∈ R) = {u0})
    (f : {v : V // v ∈ Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R)} → ℤ)
    (hf_odd : ∀ v, Odd (f v))
    (hf_prop : ∀ u v, (G.induce (Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R) : Set V)).Adj u v → f u ≠ f v)
    (w : Sym2 V → ℕ)
    (hval : ∀ e ∈ G.edgeSet, w e = 1 ∨ w e = 2 ∨ w e = 3)
    (hB_eq : ∀ v : {v : V // v ∈ Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R)}, (wDeg G w v.1 : ℤ) = f v)
    (hR_ev : ∀ u ∈ R, Even (wDeg G w u))
    (hv0_ev : Even (wDeg G w v0))
    (hne_u0 : wDeg G w v0 ≠ wDeg G w u0) :
    IsProper123 G w := by
  let B : Finset V := Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R)
  refine ⟨hval, fun u v huv heq => ?_⟩
  by_cases huB : u ∈ B
  · by_cases hvB : v ∈ B
    · exact hf_prop ⟨u, huB⟩ ⟨v, hvB⟩ huv (by
        have h1 : (wDeg G w u : ℤ) = f ⟨u, huB⟩ := hB_eq ⟨u, huB⟩
        have h2 : (wDeg G w v : ℤ) = f ⟨v, hvB⟩ := hB_eq ⟨v, hvB⟩
        rw [← h1, ← h2, heq])
    · have hu_odd : Odd (wDeg G w u) := by
        have h1 : (wDeg G w u : ℤ) = f ⟨u, huB⟩ := hB_eq ⟨u, huB⟩
        obtain ⟨r, hr⟩ := hf_odd ⟨u, huB⟩; rw [← h1] at hr; rw [Nat.odd_iff]; omega
      have hv_ev : Even (wDeg G w v) := by
        by_cases hv0 : v = v0
        · rw [hv0]; exact hv0_ev
        · have hvR : v ∈ R := by by_contra h; exact hvB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0, h⟩)
          exact hR_ev v hvR
      obtain ⟨r1, hr1⟩ := hu_odd; obtain ⟨r2, hr2⟩ := hv_ev; omega
  · by_cases hvB : v ∈ B
    · have hv_odd : Odd (wDeg G w v) := by
        have h1 : (wDeg G w v : ℤ) = f ⟨v, hvB⟩ := hB_eq ⟨v, hvB⟩
        obtain ⟨r, hr⟩ := hf_odd ⟨v, hvB⟩; rw [← h1] at hr; rw [Nat.odd_iff]; omega
      have hu_ev : Even (wDeg G w u) := by
        by_cases hu0 : u = v0
        · rw [hu0]; exact hv0_ev
        · have huR : u ∈ R := by by_contra h; exact huB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0, h⟩)
          exact hR_ev u huR
      obtain ⟨r1, hr1⟩ := hv_odd; obtain ⟨r2, hr2⟩ := hu_ev; omega
    · by_cases hu0 : u = v0
      · have hv0 : v ≠ v0 := hu0 ▸ (G.ne_of_adj huv).symm
        have hvR : v ∈ R := by by_contra h; exact hvB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0, h⟩)
        have hvu0 : v = u0 := by
          have hm : v ∈ (G.neighborFinset v0).filter (· ∈ R) :=
            Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hu0 ▸ huv), hvR⟩
          rw [hNR, Finset.mem_singleton] at hm; exact hm
        exact hne_u0 (hu0 ▸ hvu0 ▸ heq)
      · have huR : u ∈ R := by by_contra h; exact huB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0, h⟩)
        by_cases hv0 : v = v0
        · have huu0 : u = u0 := by
            have hm : u ∈ (G.neighborFinset v0).filter (· ∈ R) :=
              Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hv0 ▸ huv.symm), huR⟩
            rw [hNR, Finset.mem_singleton] at hm; exact hm
          exact hne_u0 (hv0 ▸ huu0 ▸ heq.symm)
        · have hvR : v ∈ R := by by_contra h; exact hvB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0, h⟩)
          exact absurd huv (hR_ind_V u huR v hvR)

/-- Phase 1 of ordered Lemma 7: build the bipartite weighting `w3` on `bipGraph G' Rv`
along with its endpoint/midpoint properties directly phrased in terms of `isCaseB` and `β0`. -/
lemma rearranging_step1 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (v0 u0 : V) (R : Finset V) (hv0R : v0 ∉ R) (hu0R : u0 ∈ R)
    (hBconn : (bipGraph (G.induce {x : V | x ≠ v0})
      (Finset.univ.filter (fun x : {x : V // x ≠ v0} => x.1 ∈ R))).Connected)
    (hBeven : Even ((Finset.univ.filter (fun x : {x : V // x ≠ v0} => x.1 ∈ R))ᶜ : Finset {x : V // x ≠ v0}).card)
    (hdegOut_eq : ∀ v ∈ Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R),
      ((G.neighborFinset v).filter (· ∉ Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R))).card =
      ((G.neighborFinset v).filter (· ∈ R)).card + if G.Adj v v0 then 1 else 0)
    (hdegR_bip : ∀ v ∈ (Finset.univ.filter (fun x : {x : V // x ≠ v0} => x.1 ∈ R))ᶜ,
      (bipGraph (G.induce {x : V | x ≠ v0}) (Finset.univ.filter (fun x : {x : V // x ≠ v0} => x.1 ∈ R))).degree v =
      ((G.neighborFinset v.1).filter (· ∈ R)).card)
    (w1 : Sym2 {v : V // v ∈ Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R)} → ℕ)
    (f : {v : V // v ∈ Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R)} → ℤ)
    (hdiff : ∀ v : {v : V // v ∈ Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R)},
      |(wDeg (G.induce (Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R) : Set V)) w1 v : ℤ) +
        ((2 * ((G.neighborFinset v.1).filter (· ∉ Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R))).card : ℕ) : ℤ) - f v| = 1)
    (q : List V)
    (hq_len : 3 ≤ q.length) (hq_nd : q.Nodup)
    (hq_nev0 : ∀ x ∈ q, x ≠ v0)
    (hq_adj : ∀ i (hi : i + 1 < q.length), G.Adj q[i] q[i + 1] ∧ (q[i] ∈ R ↔ q[i + 1] ∉ R))
    (hq0_notR : q[0]'(by omega) ∉ R) (hqend_notR : q[q.length - 1]'(by omega) ∉ R)
    (hq0_adj : G.Adj v0 (q[0]'(by omega))) (hqend_adj : G.Adj v0 (q[q.length - 1]'(by omega)))
    (hq_ord :
      let B := Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R)
      let β (v : {v : V // v ∈ B}) : ℤ :=
        f v - (wDeg (G.induce (B : Set V)) w1 v : ℤ) - 2 * (((G.neighborFinset v.1).filter (· ∈ R)).card : ℤ)
      ¬ (β ⟨q[0]'(by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_nev0 _ (List.getElem_mem (by omega)), hq0_notR⟩⟩ = 1 ∧
         β ⟨q[q.length - 1]'(by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_nev0 _ (List.getElem_mem (by omega)), hqend_notR⟩⟩ = 3)) :
    let V' := {x : V // x ≠ v0}
    let G' : SimpleGraph V' := G.induce {x : V | x ≠ v0}
    let Rv : Finset V' := Finset.univ.filter (fun x => x.1 ∈ R)
    let B : Finset V := Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R)
    ∃ (isCaseB : Bool) (isβ3 : Bool) (w3 : Sym2 V' → ℕ),
      (∀ e ∈ (bipGraph G' Rv).edgeSet, w3 e = 1 ∨ w3 e = 2 ∨ w3 e = 3) ∧
      (∀ v ∈ Rv, Odd (wDeg (bipGraph G' Rv) w3 v) ↔ (isCaseB = true ∧ v.1 = u0)) ∧
      (∀ v : {v : V // v ∈ B},
        (wDeg (bipGraph G' Rv) w3 ⟨v.1, (Finset.mem_filter.mp v.2).2.1⟩ : ℤ) =
          if G.Adj v0 v.1 then
            f v - (wDeg (G.induce (B : Set V)) w1 v : ℤ) -
              ((if isCaseB = true then (if v.1 = u0 ∨ v.1 = q[0]'(by omega) then 3 else 2) else 2 : ℕ) : ℤ)
          else f v - (wDeg (G.induce (B : Set V)) w1 v : ℤ)) ∧
      ((isCaseB = false ∧ isβ3 = true →
          w3 s(⟨q[0]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩,
               ⟨q[1]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩) ≠ 1) ∧
       (¬ (isCaseB = false ∧ isβ3 = true) →
          w3 s(⟨q[0]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩,
               ⟨q[1]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩) ≠ 3)) ∧
      (∀ m (hm1 : 0 < m) (hm2 : m + 1 < q.length), q[m] ∉ R →
        w3 s(⟨q[m - 1]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩,
             ⟨q[m]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩) +
        w3 s(⟨q[m]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩,
             ⟨q[m + 1]'hm2, hq_nev0 _ (List.getElem_mem hm2)⟩) = 3 ∨
        w3 s(⟨q[m - 1]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩,
             ⟨q[m]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩) +
        w3 s(⟨q[m]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩,
             ⟨q[m + 1]'hm2, hq_nev0 _ (List.getElem_mem hm2)⟩) = 4 ∨
        w3 s(⟨q[m - 1]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩,
             ⟨q[m]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩) +
        w3 s(⟨q[m]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩,
             ⟨q[m + 1]'hm2, hq_nev0 _ (List.getElem_mem hm2)⟩) = 5) ∧
      ((isCaseB = false ∧ isβ3 = true →
          w3 s(⟨q[q.length - 2]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩,
               ⟨q[q.length - 1]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩) ≠ 1) ∧
       (¬ (isCaseB = false ∧ isβ3 = true) →
          w3 s(⟨q[q.length - 2]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩,
               ⟨q[q.length - 1]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩) ≠ 3)) := by
  let V' := {x : V // x ≠ v0}
  let G' : SimpleGraph V' := G.induce {x : V | x ≠ v0}
  let Rv : Finset V' := Finset.univ.filter (fun x => x.1 ∈ R)
  let Bv : Finset V' := Rvᶜ
  let B : Finset V := Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R)
  let GB : SimpleGraph {v : V // v ∈ B} := G.induce (B : Set V)
  let degR (v : V) : ℕ := ((G.neighborFinset v).filter (· ∈ R)).card
  let β (v : {v : V // v ∈ B}) : ℤ := f v - (wDeg GB w1 v : ℤ) - 2 * (degR v.1 : ℤ)
  have hBv_mem : ∀ v : V', v ∈ Bv ↔ v.1 ∈ B := by intro v; simp [Bv, Rv, B, v.2]
  have hu0_ne_v0 : u0 ≠ v0 := fun e => hv0R (e ▸ hu0R)
  have hβ_val : ∀ v : {v : V // v ∈ B}, G.Adj v0 v.1 → β v = 1 ∨ β v = 3 := by
    intro v hadj
    have hd := hdiff v
    have hdo := hdegOut_eq v.1 v.2
    rw [if_pos hadj.symm] at hdo
    rw [abs_eq (by omega)] at hd
    dsimp only [β, degR, GB, B]
    rcases hd with hd | hd <;> [left; right] <;> omega
  let v1 : V := q[0]'(by omega)
  let vk : V := q[q.length - 1]'(by omega)
  have hv1B : v1 ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_nev0 _ (List.getElem_mem (by omega)), hq0_notR⟩
  have hvkB : vk ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_nev0 _ (List.getElem_mem (by omega)), hqend_notR⟩
  have hv1_ne_vk : v1 ≠ vk := by
    intro e
    have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq_nd)
      (a₁ := ⟨0, by omega⟩) (a₂ := ⟨q.length - 1, by omega⟩) e)
    dsimp only at h; omega
  let isCaseB : Bool := decide (β ⟨v1, hv1B⟩ ≠ β ⟨vk, hvkB⟩)
  let isβ3 : Bool := decide (β ⟨v1, hv1B⟩ = 3)
  have hcaseB_spec : isCaseB = true → β ⟨v1, hv1B⟩ = 3 ∧ β ⟨vk, hvkB⟩ = 1 := by
    intro hcb
    simp only [isCaseB, decide_eq_true_eq] at hcb
    rcases hβ_val ⟨v1, hv1B⟩ hq0_adj with h1 | h1 <;>
    rcases hβ_val ⟨vk, hvkB⟩ hqend_adj with h2 | h2
    · exact absurd (h1.trans h2.symm) hcb
    · exact absurd ⟨h1, h2⟩ hq_ord
    · exact ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hcb
  let R'v : Finset V' := if isCaseB = true then ({⟨u0, hu0_ne_v0⟩} : Finset V') else ∅
  have hR'v_sub : R'v ⊆ Rv := by
    intro x hx; dsimp only [R'v] at hx
    split_ifs at hx
    · simp only [Finset.mem_singleton] at hx; subst hx; simp [Rv, hu0R]
    · cases hx
  let w2v0 (x : V) : ℕ :=
    if isCaseB = true then (if x = u0 ∨ x = v1 then 3 else 2) else 2
  let α : V' → ℤ := fun v =>
    if hv : v ∈ Bv then
      let hvB : v.1 ∈ B := (hBv_mem v).mp hv
      if G.Adj v0 v.1 then f ⟨v.1, hvB⟩ - (wDeg GB w1 ⟨v.1, hvB⟩ : ℤ) - (w2v0 v.1 : ℤ)
      else f ⟨v.1, hvB⟩ - (wDeg GB w1 ⟨v.1, hvB⟩ : ℤ)
    else 0
  have hα_range : ∀ v ∉ Rv,
      α v = 2 * ((bipGraph G' Rv).degree v : ℤ) - 1 ∨
      α v = 2 * ((bipGraph G' Rv).degree v : ℤ) ∨
      α v = 2 * ((bipGraph G' Rv).degree v : ℤ) + 1 := by
    intro v hvRv
    have hvBv : v ∈ Bv := Finset.mem_compl.mpr hvRv
    have hvB : v.1 ∈ B := (hBv_mem v).mp hvBv
    have hd := hdiff ⟨v.1, hvB⟩
    have hdo := hdegOut_eq v.1 hvB
    have hdr : (bipGraph G' Rv).degree v = ((G.neighborFinset v.1).filter (· ∈ R)).card := hdegR_bip v hvBv
    rw [hdr]
    dsimp only [α]
    rw [dif_pos hvBv]
    by_cases hadj : G.Adj v0 v.1
    · rw [if_pos hadj]
      rw [if_pos hadj.symm] at hdo
      rw [abs_eq (by omega)] at hd
      dsimp only [w2v0, GB, B] at hd ⊢
      by_cases hcb : isCaseB = true
      · rw [if_pos hcb]
        have hne_u0 : v.1 ≠ u0 := fun e => (Finset.mem_filter.mp hvB).2.2 (e ▸ hu0R)
        by_cases hv1 : v.1 = v1
        · have hv_eq : (⟨v.1, hvB⟩ : {x // x ∈ B}) = ⟨v1, hv1B⟩ := Subtype.ext hv1
          have hβ3 : β ⟨v.1, hvB⟩ = 3 := hv_eq ▸ (hcaseB_spec hcb).1
          dsimp only [β, GB, B, degR] at hβ3
          rw [if_pos (Or.inr hv1)]; right; left; omega
        · rw [if_neg (fun h => h.elim hne_u0 hv1)]
          rcases hd with hd | hd
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inr (by omega))
      · rw [if_neg hcb]
        rcases hd with hd | hd
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (by omega))
    · rw [if_neg hadj]
      rw [if_neg (fun e => hadj e.symm)] at hdo
      rw [abs_eq (by omega)] at hd
      dsimp only [GB, B] at hd ⊢
      rcases hd with hd | hd
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (by omega))
  have hpar : Even ((R'v.card : ℤ) + ∑ v ∈ Rvᶜ, α v) := by
    have hv1_ne_v0 : v1 ≠ v0 := hq_nev0 _ (List.getElem_mem (by omega))
    let v1' : V' := ⟨v1, hv1_ne_v0⟩
    have hv1'_Bv : v1' ∈ Bv := (hBv_mem v1').mpr hv1B
    have hmod_term : ∀ v ∈ Bv, α v % 2 = if isCaseB = true ∧ v = v1' then 0 else 1 := by
      intro v hvBv
      have hvB : v.1 ∈ B := (hBv_mem v).mp hvBv
      have hd := hdiff ⟨v.1, hvB⟩
      have hne_u0 : v.1 ≠ u0 := fun e => (Finset.mem_filter.mp hvB).2.2 (e ▸ hu0R)
      dsimp only [α, w2v0, GB, B]
      rw [dif_pos hvBv]
      rw [abs_eq (by omega)] at hd
      by_cases hadj : G.Adj v0 v.1
      · rw [if_pos hadj]
        by_cases hcb : isCaseB = true
        · rw [if_pos hcb]
          by_cases hvv1 : v = v1'
          · have h1eq : v.1 = v1 := congrArg Subtype.val hvv1
            rw [if_pos (Or.inr h1eq), if_pos ⟨hcb, hvv1⟩]
            rcases hd with hd | hd <;> omega
          · have h1ne : v.1 ≠ v1 := fun e => hvv1 (Subtype.ext e)
            rw [if_neg (fun h => h.elim hne_u0 h1ne), if_neg (fun h => hvv1 h.2)]
            rcases hd with hd | hd <;> omega
        · rw [if_neg hcb, if_neg (fun h => hcb h.1)]
          rcases hd with hd | hd <;> omega
      · rw [if_neg hadj]
        have hvv1 : v ≠ v1' := fun e => hadj (e ▸ hq0_adj)
        rw [if_neg (fun h => hvv1 h.2)]
        rcases hd with hd | hd <;> omega
    change Even ((R'v.card : ℤ) + ∑ v ∈ Bv, α v)
    obtain ⟨qB, hqB⟩ := hBeven
    have hBv_eq : Bv.card = qB + qB := hqB
    have hsum_mod : (∑ v ∈ Bv, α v) % 2 = ((Bv.card : ℤ) - if isCaseB = true then 1 else 0) % 2 := by
      rw [Finset.sum_int_mod, Finset.sum_congr rfl hmod_term]
      by_cases hcb : isCaseB = true
      · simp only [hcb, true_and, ↓reduceIte]
        have h1 : ∑ v ∈ Bv, (if v = v1' then (0 : ℤ) else 1) = (Bv.card : ℤ) - 1 := by
          have hs : ∑ v ∈ Bv, (if v = v1' then (0 : ℤ) else 1) =
              ∑ v ∈ Bv, ((1 : ℤ) - if v = v1' then 1 else 0) :=
            Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
          rw [hs, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          have h2 : ∑ v ∈ Bv, (if v = v1' then (1 : ℤ) else 0) = 1 := by
            rw [Finset.sum_eq_single v1']; simp; (intro v _ hne; simp [hne]); (intro h; exact absurd hv1'_Bv h)
          rw [h2]
        rw [h1]
      · simp [hcb]
    have hR'card : (R'v.card : ℤ) = if isCaseB = true then 1 else 0 := by
      dsimp only [R'v]; split_ifs <;> simp
    have htot : ((R'v.card : ℤ) + ∑ v ∈ Bv, α v) % 2 = 0 := by
      rw [hR'card]; split_ifs at hsum_mod ⊢ <;> omega
    exact ⟨((R'v.card : ℤ) + ∑ v ∈ Bv, α v) / 2, by omega⟩
  let qv : List V' := q.attach.map (fun x => ⟨x.1, hq_nev0 x.1 x.2⟩)
  have hqv_len : qv.length = q.length := by simp [qv]
  have hqv_get : ∀ i (hi : i < qv.length), qv[i] = ⟨q[i]'(hqv_len ▸ hi), hq_nev0 _ (List.getElem_mem (hqv_len ▸ hi))⟩ := by
    intro i hi; apply Subtype.ext; simp [qv]
  have hqv_nd : qv.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    apply Fin.ext
    have hval : q[i]'(hqv_len ▸ hi) = q[j]'(hqv_len ▸ hj) := by
      have := congrArg Subtype.val heq
      simpa [hqv_get] using this
    have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq_nd)
      (a₁ := ⟨i, hqv_len ▸ hi⟩) (a₂ := ⟨j, hqv_len ▸ hj⟩) hval)
    simpa using h
  have hqv_spec : ∃ (h3 : 3 ≤ qv.length), qv.Nodup ∧
      (∀ i (hi : i + 1 < qv.length), (bipGraph G' Rv).Adj qv[i] qv[i + 1]) ∧
      qv[0]'(by omega) ∉ Rv ∧ qv[qv.length - 1]'(by omega) ∉ Rv := by
    refine ⟨by omega, hqv_nd, ?_, ?_, ?_⟩
    · intro i hi
      have h1 := hq_adj i (by omega)
      refine ⟨?_, ?_⟩
      · change G.Adj (qv[i]).1 (qv[i + 1]).1
        rw [hqv_get i (by omega), hqv_get (i + 1) hi]; exact h1.1
      · simp only [Rv, Finset.mem_filter, Finset.mem_univ, true_and, hqv_get]
        exact h1.2
    · simp only [Rv, Finset.mem_filter, Finset.mem_univ, true_and, hqv_get]; exact hq0_notR
    · simp only [Rv, Finset.mem_filter, Finset.mem_univ, true_and, hqv_get]
      have hidx : qv.length - 1 = q.length - 1 := by omega
      simpa [hidx] using hqend_notR
  obtain ⟨w3, hw3_val, hw3_R, hw3_B, hw3_path⟩ :=
    lemma_edgesbetween (bipGraph G' Rv) Rv hBconn (fun _ _ hab => hab.2) α hα_range R'v hR'v_sub hpar qv (Or.inr hqv_spec)
  obtain ⟨hw3_start, hw3_mid, hw3_end⟩ := hw3_path (by omega)
  have hα0 : α (qv[0]'(by omega)) = 2 * ((bipGraph G' Rv).degree (qv[0]'(by omega)) : ℤ) + 1 ↔
      (isCaseB = false ∧ isβ3 = true) := by
    have hqv0_eq : (qv[0]'(by omega)).1 = v1 := by rw [hqv_get]
    have hqv0_Bv : qv[0]'(by omega) ∈ Bv := (hBv_mem _).mpr (hqv0_eq ▸ hv1B)
    have hdr : (bipGraph G' Rv).degree (qv[0]'(by omega)) = ((G.neighborFinset (qv[0]'(by omega)).1).filter (· ∈ R)).card :=
      hdegR_bip (qv[0]'(by omega)) hqv0_Bv
    rw [hdr]
    dsimp only [α, isβ3, w2v0, GB, B]
    rw [dif_pos hqv0_Bv, if_pos (hqv0_eq ▸ hq0_adj)]
    have hsub : (⟨(qv[0]'(by omega)).1, (hBv_mem _).mp hqv0_Bv⟩ : {x // x ∈ B}) = ⟨v1, hv1B⟩ := Subtype.ext hqv0_eq
    rw [hsub, hqv0_eq]
    by_cases hcb : isCaseB = true
    · have hβ3 := (hcaseB_spec hcb).1; dsimp only [β, degR, GB, B] at hβ3
      simp only [hcb, Bool.true_eq_false, false_and, ↓reduceIte, or_true, iff_false]; omega
    · simp only [Bool.not_eq_true] at hcb
      simp only [hcb, true_and, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      dsimp only [β, degR, GB, B]; omega
  have hαend : α (qv[qv.length - 1]'(by omega)) = 2 * ((bipGraph G' Rv).degree (qv[qv.length - 1]'(by omega)) : ℤ) + 1 ↔
      (isCaseB = false ∧ isβ3 = true) := by
    have hqve_eq : (qv[qv.length - 1]'(by omega)).1 = vk := by
      rw [hqv_get]; dsimp only [vk]; congr 1; omega
    have hqve_Bv : qv[qv.length - 1]'(by omega) ∈ Bv := (hBv_mem _).mpr (hqve_eq ▸ hvkB)
    have hdr : (bipGraph G' Rv).degree (qv[qv.length - 1]'(by omega)) = ((G.neighborFinset (qv[qv.length - 1]'(by omega)).1).filter (· ∈ R)).card :=
      hdegR_bip (qv[qv.length - 1]'(by omega)) hqve_Bv
    rw [hdr]
    have hvk_ne_u0 : vk ≠ u0 := fun e => by dsimp only [vk] at e; exact hqend_notR (e ▸ hu0R)
    dsimp only [α, isβ3, w2v0, GB, B]
    rw [dif_pos hqve_Bv, if_pos (hqve_eq ▸ hqend_adj)]
    have hsub : (⟨(qv[qv.length - 1]'(by omega)).1, (hBv_mem _).mp hqve_Bv⟩ : {x // x ∈ B}) = ⟨vk, hvkB⟩ := Subtype.ext hqve_eq
    rw [hsub, hqve_eq]
    by_cases hcb : isCaseB = true
    · have hβ1 := (hcaseB_spec hcb).2; dsimp only [β, degR, GB, B] at hβ1
      simp only [hcb, Bool.true_eq_false, false_and, ↓reduceIte, hvk_ne_u0, hv1_ne_vk.symm, or_self, iff_false]; omega
    · simp only [Bool.not_eq_true] at hcb
      have heqβ : β ⟨v1, hv1B⟩ = β ⟨vk, hvkB⟩ := by
        simp only [isCaseB, decide_eq_false_iff_not, not_not] at hcb; exact hcb
      simp only [hcb, true_and, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      dsimp only [β, degR, GB, B] at heqβ ⊢; omega
  refine ⟨isCaseB, isβ3, w3, hw3_val, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [hw3_R v hv]
    dsimp only [R'v]
    by_cases hcb : isCaseB = true
    · rw [if_pos hcb]; simp only [Finset.mem_singleton, hcb, true_and]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    · rw [if_neg hcb]; simp [hcb]
  · intro v
    have hvnot : (⟨v.1, (Finset.mem_filter.mp v.2).2.1⟩ : V') ∉ Rv := by
      simp [Rv, (Finset.mem_filter.mp v.2).2.2]
    have hvBv : (⟨v.1, (Finset.mem_filter.mp v.2).2.1⟩ : V') ∈ Bv := Finset.mem_compl.mpr hvnot
    rw [hw3_B _ hvnot]
    dsimp only [α, w2v0, GB, B]
    rw [dif_pos hvBv]
  · have hq0 := hqv_get 0 (by omega)
    have hq1 := hqv_get 1 (by omega)
    rw [← hq0, ← hq1]
    exact ⟨fun h => hw3_start.1 (hα0.mpr h), fun h => hw3_start.2 (fun h' => h (hα0.mp h'))⟩
  · intro m hm1 hm2 hqm
    have hqm_notRv : qv[m]'(by omega) ∉ Rv := by
      simp only [Rv, Finset.mem_filter, Finset.mem_univ, true_and, hqv_get]; exact hqm
    have h := hw3_mid m hm1 (by omega) hqm_notRv
    rw [← hqv_get (m - 1) (by omega), ← hqv_get m (by omega), ← hqv_get (m + 1) (by omega)]
    exact h
  · have hq2 : qv[qv.length - 2]'(by omega) = ⟨q[q.length - 2]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩ := by
      rw [hqv_get]; apply Subtype.ext; dsimp only; congr 1; omega
    have hq3 : qv[qv.length - 1]'(by omega) = ⟨q[q.length - 1]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩ := by
      rw [hqv_get]; apply Subtype.ext; dsimp only; congr 1; omega
    rw [← hq2, ← hq3]
    exact ⟨fun h => hw3_end.1 (hαend.mpr h), fun h => hw3_end.2 (fun h' => h (hαend.mp h'))⟩

/-- Ordered core of Lemma 7 (`lemma:rearranging`): assumes `¬ (β q[0] = 1 ∧ β q[last] = 3)`. -/
lemma rearranging_ordered {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (v0 u0 : V) (R : Finset V) (hv0R : v0 ∉ R) (hu0R : u0 ∈ R)
    (hR_ind_V : ∀ u ∈ R, ∀ w ∈ R, ¬ G.Adj u w)
    (hBconn : (bipGraph (G.induce {x : V | x ≠ v0})
      (Finset.univ.filter (fun x : {x : V // x ≠ v0} => x.1 ∈ R))).Connected)
    (hBeven : Even ((Finset.univ.filter (fun x : {x : V // x ≠ v0} => x.1 ∈ R))ᶜ : Finset {x : V // x ≠ v0}).card)
    (hNR : (G.neighborFinset v0).filter (· ∈ R) = {u0})
    (hdegOut_eq : ∀ v ∈ Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R),
      ((G.neighborFinset v).filter (· ∉ Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R))).card =
      ((G.neighborFinset v).filter (· ∈ R)).card + if G.Adj v v0 then 1 else 0)
    (hdegR_bip : ∀ v ∈ (Finset.univ.filter (fun x : {x : V // x ≠ v0} => x.1 ∈ R))ᶜ,
      (bipGraph (G.induce {x : V | x ≠ v0}) (Finset.univ.filter (fun x : {x : V // x ≠ v0} => x.1 ∈ R))).degree v =
      ((G.neighborFinset v.1).filter (· ∈ R)).card)
    (w1 : Sym2 {v : V // v ∈ Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R)} → ℕ)
    (f : {v : V // v ∈ Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R)} → ℤ)
    (hw1_val : ∀ e ∈ (G.induce (Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R) : Set V)).edgeSet,
      w1 e = 1 ∨ w1 e = 2 ∨ w1 e = 3)
    (hf_odd : ∀ v, Odd (f v))
    (hf_prop : ∀ u v, (G.induce (Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R) : Set V)).Adj u v → f u ≠ f v)
    (hdiff : ∀ v : {v : V // v ∈ Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R)},
      |(wDeg (G.induce (Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R) : Set V)) w1 v : ℤ) +
        ((2 * ((G.neighborFinset v.1).filter (· ∉ Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R))).card : ℕ) : ℤ) - f v| = 1)
    (q : List V)
    (hq_len : 3 ≤ q.length) (hq_nd : q.Nodup)
    (hq_nev0 : ∀ x ∈ q, x ≠ v0) (hq_neu0 : ∀ x ∈ q, x ≠ u0)
    (hq_adj : ∀ i (hi : i + 1 < q.length), G.Adj q[i] q[i + 1] ∧ (q[i] ∈ R ↔ q[i + 1] ∉ R))
    (hq0_notR : q[0]'(by omega) ∉ R) (hqend_notR : q[q.length - 1]'(by omega) ∉ R)
    (hq0_adj : G.Adj v0 (q[0]'(by omega))) (hqend_adj : G.Adj v0 (q[q.length - 1]'(by omega)))
    (hq_ord :
      let B := Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R)
      let β (v : {v : V // v ∈ B}) : ℤ :=
        f v - (wDeg (G.induce (B : Set V)) w1 v : ℤ) - 2 * (((G.neighborFinset v.1).filter (· ∈ R)).card : ℤ)
      ¬ (β ⟨q[0]'(by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_nev0 _ (List.getElem_mem (by omega)), hq0_notR⟩⟩ = 1 ∧
         β ⟨q[q.length - 1]'(by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_nev0 _ (List.getElem_mem (by omega)), hqend_notR⟩⟩ = 3)) :
    ∃ w : Sym2 V → ℕ, IsProper123 G w := by
  obtain ⟨isCaseB, isβ3, w3, hw3_val, hw3_R, hw3_B, hw3_start, hw3_mid, hw3_end⟩ :=
    rearranging_step1 G v0 u0 R hv0R hu0R hBconn hBeven hdegOut_eq hdegR_bip w1 f hdiff
      q hq_len hq_nd hq_nev0 hq_adj hq0_notR hqend_notR hq0_adj hqend_adj hq_ord
  let v1 : V := q[0]'(by omega)
  let vk : V := q[q.length - 1]'(by omega)
  let B : Finset V := Finset.univ.filter (fun x => x ≠ v0 ∧ x ∉ R)
  obtain ⟨w0, hw0_v0, hw0_BB, hw0_bip, hw0_val, hw0_B, hw0_R_even, hw0_v0_even⟩ :=
    rearranging_build_w0 G v0 u0 v1 R hv0R hu0R hR_ind_V hNR hq0_notR hq0_adj isCaseB
      w1 f hw1_val w3 hw3_val (fun v hv => by
        rw [hw3_R v hv]
        split_ifs with hcb
        · simp [hcb, Subtype.ext_iff]
        · simp [hcb]) (fun v hv => by
        dsimp only
        have hvBv : v ∈ (Finset.univ.filter (fun x : {x : V // x ≠ v0} => x.1 ∈ R))ᶜ := Finset.mem_compl.mpr hv
        rw [dif_pos hvBv]
        have hvB : v.1 ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2, fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
        exact hw3_B ⟨v.1, hvB⟩)
  by_cases hconf : wDeg G w0 v0 = wDeg G w0 u0
  swap
  · exact ⟨w0, rearranging_finish G v0 u0 R hR_ind_V hNR f hf_odd hf_prop w0 hw0_val hw0_B hw0_R_even hw0_v0_even hconf⟩
  let δEnd : ℤ := if isCaseB = false ∧ isβ3 = true then 1 else -1
  have hδEnd_pm : δEnd = 1 ∨ δEnd = -1 := by dsimp only [δEnd]; split_ifs <;> simp
  have hw0_w3 : ∀ k (hk : k + 1 < q.length),
      w0 s(q[k], q[k + 1]) = w3 s(⟨q[k], hq_nev0 _ (List.getElem_mem (by omega))⟩,
                                   ⟨q[k + 1], hq_nev0 _ (List.getElem_mem hk)⟩) := by
    intro k hk
    have h1 : q[k] ≠ v0 := hq_nev0 _ (List.getElem_mem (by omega))
    have h2 : q[k + 1] ≠ v0 := hq_nev0 _ (List.getElem_mem hk)
    have hnotB : ¬ (q[k] ∈ B ∧ q[k + 1] ∈ B) := by
      rintro ⟨hb1, hb2⟩
      exact (Finset.mem_filter.mp hb1).2.2 ((hq_adj k hk).2.mpr (Finset.mem_filter.mp hb2).2.2)
    exact hw0_bip q[k] q[k + 1] h1 h2 hnotB
  have hδEnd_v1 : 1 ≤ (w0 s(v0, q[0]'(by omega)) : ℤ) + δEnd ∧ (w0 s(v0, q[0]'(by omega)) : ℤ) + δEnd ≤ 3 := by
    change 1 ≤ (w0 s(v0, v1) : ℤ) + δEnd ∧ (w0 s(v0, v1) : ℤ) + δEnd ≤ 3
    rw [hw0_v0 v1]; dsimp only [δEnd]
    by_cases hcb : isCaseB = true
    · simp only [hcb, Bool.true_eq_false, false_and, ↓reduceIte, or_true]; omega
    · simp only [Bool.not_eq_true] at hcb; simp only [hcb, true_and, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  have hδEnd_vk : 1 ≤ (w0 s(v0, q[q.length - 1]'(by omega)) : ℤ) + δEnd ∧ (w0 s(v0, q[q.length - 1]'(by omega)) : ℤ) + δEnd ≤ 3 := by
    change 1 ≤ (w0 s(v0, vk) : ℤ) + δEnd ∧ (w0 s(v0, vk) : ℤ) + δEnd ≤ 3
    rw [hw0_v0 vk]; dsimp only [δEnd]
    by_cases hcb : isCaseB = true
    · simp only [hcb, Bool.true_eq_false, false_and, ↓reduceIte]; split_ifs <;> omega
    · simp only [Bool.not_eq_true] at hcb; simp only [hcb, true_and, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  have hδEnd_start : 1 ≤ (w0 s(q[0]'(by omega), q[1]'(by omega)) : ℤ) - δEnd ∧ (w0 s(q[0]'(by omega), q[1]'(by omega)) : ℤ) - δEnd ≤ 3 := by
    have hv01 := hw0_val s(q[0]'(by omega), q[1]'(by omega)) (hq_adj 0 (by omega)).1
    have hw_eq : w0 s(q[0]'(by omega), q[1]'(by omega)) =
        w3 s(⟨q[0]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩,
             ⟨q[1]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩) := hw0_w3 0 (by omega)
    rw [hw_eq] at hv01 ⊢
    dsimp only [δEnd]
    by_cases h3 : isCaseB = false ∧ isβ3 = true
    · rw [if_pos h3]; have := hw3_start.1 h3; rcases hv01 with hv | hv | hv <;> omega
    · rw [if_neg h3]; have := hw3_start.2 h3; rcases hv01 with hv | hv | hv <;> omega
  have hδEnd_end : 1 ≤ (w0 s(q[q.length - 2]'(by omega), q[q.length - 1]'(by omega)) : ℤ) - δEnd ∧ (w0 s(q[q.length - 2]'(by omega), q[q.length - 1]'(by omega)) : ℤ) - δEnd ≤ 3 := by
    have hpeq : q[q.length - 2 + 1]'(by omega) = q[q.length - 1]'(by omega) := by congr 1; omega
    have hadj_e : G.Adj (q[q.length - 2]'(by omega)) (q[q.length - 1]'(by omega)) := by
      rw [← hpeq]; exact (hq_adj (q.length - 2) (by omega)).1
    have hv01 := hw0_val s(q[q.length - 2]'(by omega), q[q.length - 1]'(by omega)) hadj_e
    have hw_eq : w0 s(q[q.length - 2]'(by omega), q[q.length - 1]'(by omega)) =
        w3 s(⟨q[q.length - 2]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩,
             ⟨q[q.length - 1]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩) := by
      have h1 := hw0_w3 (q.length - 2) (by omega)
      have hsub : (⟨q[q.length - 2 + 1]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩ : {x : V // x ≠ v0}) =
          ⟨q[q.length - 1]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩ := Subtype.ext hpeq
      rw [hsub] at h1
      rw [hpeq] at h1
      exact h1
    rw [hw_eq] at hv01 ⊢
    dsimp only [δEnd]
    by_cases h3 : isCaseB = false ∧ isβ3 = true
    · rw [if_pos h3]; have := hw3_end.1 h3; rcases hv01 with hv | hv | hv <;> omega
    · rw [if_neg h3]; have := hw3_end.2 h3; rcases hv01 with hv | hv | hv <;> omega
  have hmid_sum : ∀ m (hm1 : 0 < m) (hm2 : m + 1 < q.length), q[m] ∉ R →
      w0 s(q[m - 1], q[m]) + w0 s(q[m], q[m + 1]) = 3 ∨
      w0 s(q[m - 1], q[m]) + w0 s(q[m], q[m + 1]) = 4 ∨
      w0 s(q[m - 1], q[m]) + w0 s(q[m], q[m + 1]) = 5 := by
    intro m hm1 hm2 hqm_notR
    have hpeq : q[m - 1 + 1]'(by omega) = q[m]'(by omega) := by congr 1; omega
    have he1 : w0 s(q[m - 1], q[m]) =
        w3 s(⟨q[m - 1]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩,
             ⟨q[m]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩) := by
      have h1 := hw0_w3 (m - 1) (by omega)
      have hsub : (⟨q[m - 1 + 1]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩ : {x : V // x ≠ v0}) =
          ⟨q[m]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩ := Subtype.ext hpeq
      rw [hsub] at h1
      rw [hpeq] at h1
      exact h1
    have he2 : w0 s(q[m], q[m + 1]) =
        w3 s(⟨q[m]'(by omega), hq_nev0 _ (List.getElem_mem (by omega))⟩,
             ⟨q[m + 1]'hm2, hq_nev0 _ (List.getElem_mem hm2)⟩) := hw0_w3 m hm2
    rw [he1, he2]
    exact hw3_mid m hm1 hm2 hqm_notR
  obtain ⟨w', hw'_val, hw'_B, hw'_R, hw'_v0, hw'_ne⟩ :=
    rearranging_shift G v0 u0 R hv0R hu0R q hq_len hq_nd hq_nev0 hq_neu0 hq_adj hq0_notR hqend_notR
      hq0_adj hqend_adj w0 hw0_val hw0_R_even hw0_v0_even hconf δEnd hδEnd_pm hδEnd_v1 hδEnd_vk
      hδEnd_start hδEnd_end hmid_sum
  refine ⟨w', rearranging_finish G v0 u0 R hR_ind_V hNR f hf_odd hf_prop w' hw'_val (fun v => ?_) hw'_R hw'_v0 hw'_ne⟩
  have h1 := hw'_B v.1 (Finset.mem_filter.mp v.2).2.1 (Finset.mem_filter.mp v.2).2.2
  rw [h1]; exact hw0_B v

/-- Lemma 7 (`lemma:rearranging` in Keusch 2023). -/
lemma lemma_rearranging {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (v0 u0 : V) (R : Finset V) (hv0R : v0 ∉ R) (hu0R : u0 ∈ R)
    (hgood : GoodPartition (G.induce {v : V | v ≠ v0})
      ((Finset.univ : Finset {v : V // v ≠ v0}).filter (fun v => v.1 ∈ R)))
    (hNR : (G.neighborFinset v0).filter (· ∈ R) = {u0})
    (p : List V)
    (hp_len : 3 ≤ p.length) (hp_nd : p.Nodup)
    (hp_nev0 : ∀ x ∈ p, x ≠ v0) (hp_neu0 : ∀ x ∈ p, x ≠ u0)
    (hp_adj : ∀ i (hi : i + 1 < p.length), G.Adj p[i] p[i + 1] ∧ (p[i] ∈ R ↔ p[i + 1] ∉ R))
    (hp0_notR : p[0]'(by omega) ∉ R) (hpend_notR : p[p.length - 1]'(by omega) ∉ R)
    (hp0_adj : G.Adj v0 (p[0]'(by omega))) (hpend_adj : G.Adj v0 (p[p.length - 1]'(by omega))) :
    ∃ w : Sym2 V → ℕ, IsProper123 G w := by
  let V' := {v : V // v ≠ v0}
  let G' : SimpleGraph V' := G.induce {v : V | v ≠ v0}
  let Rv : Finset V' := Finset.univ.filter (fun v => v.1 ∈ R)
  let Bv : Finset V' := Rvᶜ
  let B : Finset V := Finset.univ.filter (fun v => v ≠ v0 ∧ v ∉ R)
  obtain ⟨hRind, hBconn, hBeven⟩ := hgood
  have hR_ind_V : ∀ u ∈ R, ∀ w ∈ R, ¬ G.Adj u w := by
    intro u hu w hw hadj
    exact hRind ⟨u, fun e => hv0R (e ▸ hu)⟩ (by simp [hu]) ⟨w, fun e => hv0R (e ▸ hw)⟩ (by simp [hw]) hadj
  let GB : SimpleGraph {v : V // v ∈ B} := G.induce (B : Set V)
  let degOut (v : V) : ℕ := ((G.neighborFinset v).filter (· ∉ B)).card
  let degR (v : V) : ℕ := ((G.neighborFinset v).filter (· ∈ R)).card
  have hdegOut_eq : ∀ v ∈ B, degOut v = degR v + if G.Adj v v0 then 1 else 0 := by
    intro v _
    have hdisj : Disjoint ((G.neighborFinset v).filter (· ∈ R))
        ((G.neighborFinset v).filter (· = v0)) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact hv0R ((Finset.mem_filter.mp h2).2 ▸ (Finset.mem_filter.mp h1).2)
    have hunion : (G.neighborFinset v).filter (· ∉ B) =
        (G.neighborFinset v).filter (· ∈ R) ∪ (G.neighborFinset v).filter (· = v0) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, B, Finset.mem_univ, true_and, not_and, not_not]
      constructor
      · intro ⟨hnb, hnotB⟩; by_cases hu0 : u = v0; exact Or.inr ⟨hnb, hu0⟩; exact Or.inl ⟨hnb, hnotB hu0⟩
      · rintro (⟨hnb, huR⟩ | ⟨hnb, rfl⟩); exact ⟨hnb, fun _ => huR⟩; exact ⟨hnb, fun h => absurd rfl h⟩
    have hv0card : ((G.neighborFinset v).filter (· = v0)).card = if G.Adj v v0 then 1 else 0 := by
      by_cases hadj : G.Adj v v0
      · rw [if_pos hadj]
        have hEq : (G.neighborFinset v).filter (· = v0) = {v0} := by
          ext u; simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hadj, h⟩⟩
        rw [hEq, Finset.card_singleton]
      · rw [if_neg hadj]
        have hEq : (G.neighborFinset v).filter (· = v0) = ∅ := by
          ext u; simp only [Finset.mem_filter, mem_neighborFinset, Finset.notMem_empty, iff_false]
          rintro ⟨h1, rfl⟩; exact hadj h1
        rw [hEq, Finset.card_empty]
    dsimp only [degOut, degR]
    rw [hunion, Finset.card_union_of_disjoint hdisj, hv0card]
  have hdegR_bip : ∀ v ∈ Bv, (bipGraph G' Rv).degree v = degR v.1 := by
    intro v hvBv
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    dsimp only [degR]
    refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
    · intro u hu
      have hadj := ((bipGraph G' Rv).mem_neighborFinset v u).mp hu
      dsimp only [bipGraph] at hadj
      have hvnot : v ∉ Rv := Finset.mem_compl.mp hvBv
      have huRv : u ∈ Rv := by by_contra h; exact hvnot (hadj.2.mpr h)
      exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.1, (Finset.mem_filter.mp huRv).2⟩
    · intro u1 _ u2 _ h; exact Subtype.ext h
    · intro u hu
      have ⟨hnb, huR⟩ := Finset.mem_filter.mp hu
      have hu0 : u ≠ v0 := fun e => hv0R (e ▸ huR)
      refine ⟨⟨u, hu0⟩, ?_, rfl⟩
      rw [mem_neighborFinset]; refine ⟨(G.mem_neighborFinset _ _).mp hnb, ?_⟩
      have hvnot : v ∉ Rv := Finset.mem_compl.mp hvBv
      have huRv : (⟨u, hu0⟩ : V') ∈ Rv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huR⟩
      exact ⟨fun h => absurd h hvnot, fun h => absurd huRv h⟩
  let h : {v : V // v ∈ B} → ℕ := fun v => 2 * degOut v.1
  obtain ⟨w1, f, hw1_val, hf_odd, hf_prop, hdiff⟩ :=
    lemma_weighting GB h (fun v => ⟨degOut v.1, by dsimp [h]; omega⟩)
  let β (v : {v : V // v ∈ B}) : ℤ := f v - (wDeg GB w1 v : ℤ) - 2 * (degR v.1 : ℤ)
  have hp0B : p[0]'(by omega) ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_nev0 _ (List.getElem_mem (by omega)), hp0_notR⟩
  have hpeB : p[p.length - 1]'(by omega) ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_nev0 _ (List.getElem_mem (by omega)), hpend_notR⟩
  by_cases hrev : β ⟨p[0]'(by omega), hp0B⟩ = 1 ∧ β ⟨p[p.length - 1]'(by omega), hpeB⟩ = 3
  · let q := p.reverse
    have hq_len : 3 ≤ q.length := by simp [q]; omega
    have hq0_eq : q[0]'(by omega) = p[p.length - 1]'(by omega) := by simp [q, List.getElem_reverse]
    have hqe_eq : q[q.length - 1]'(by omega) = p[0]'(by omega) := by simp [q, List.getElem_reverse]
    refine rearranging_ordered G v0 u0 R hv0R hu0R hR_ind_V hBconn hBeven hNR hdegOut_eq hdegR_bip
      w1 f hw1_val hf_odd hf_prop hdiff q hq_len (List.nodup_reverse.mpr hp_nd)
      (fun x hx => hp_nev0 x (List.mem_reverse.mp hx))
      (fun x hx => hp_neu0 x (List.mem_reverse.mp hx))
      (fun i hi => by
        have hi' : i + 1 < p.length := by simp [q] at hi; omega
        simp only [q, List.getElem_reverse]
        have hj : p.length - 1 - (i + 1) + 1 = p.length - 1 - i := by omega
        have hadj := hp_adj (p.length - 1 - (i + 1)) (by omega)
        have hpeq : p[p.length - 1 - (i + 1) + 1]'(by omega) = p[p.length - 1 - i]'(by omega) := by congr 1
        rw [hpeq] at hadj
        exact ⟨hadj.1.symm, ⟨fun h1 h2 => hadj.2.mp h2 h1, fun h1 => by by_contra h2; exact h1 (hadj.2.mpr h2)⟩⟩)
      (hq0_eq ▸ hpend_notR) (hqe_eq ▸ hp0_notR) (hq0_eq ▸ hpend_adj) (hqe_eq ▸ hp0_adj) ?_
    dsimp only
    rintro ⟨h1, _⟩
    have hq0_mem : q[0]'(by omega) ∈ q := List.getElem_mem (by omega)
    have hq0B : q[0]'(by omega) ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hp_nev0 _ (List.mem_reverse.mp hq0_mem), hq0_eq ▸ hpend_notR⟩
    have h3 : β ⟨q[0]'(by omega), hq0B⟩ = 3 := by
      have hsub : (⟨q[0]'(by omega), hq0B⟩ : {v // v ∈ B}) = ⟨p[p.length - 1]'(by omega), hpeB⟩ := Subtype.ext hq0_eq
      rw [hsub]; exact hrev.2
    have h1' : β ⟨q[0]'(by omega), hq0B⟩ = 1 := h1
    rw [h1'] at h3
    omega
  · exact rearranging_ordered G v0 u0 R hv0R hu0R hR_ind_V hBconn hBeven hNR hdegOut_eq hdegR_bip
      w1 f hw1_val hf_odd hf_prop hdiff p hp_len hp_nd hp_nev0 hp_neu0 hp_adj hp0_notR hpend_notR
      hp0_adj hpend_adj hrev

end LemmaRearranging

/-! ### Section 6: Rooted spanning trees, Subcase O6b tree path lemma, and Lemma 8 (`lemma_blocks`) -/

section RootedTreesAndBlocks

/-- A rooted spanning tree of `G` at root `r`, represented by `(par, dep)`. -/
def IsRootedTree {V : Type} (G : SimpleGraph V) (r : V) (par : V → V) (dep : V → ℕ) : Prop :=
  dep r = 0 ∧ par r = r ∧ ∀ v : V, v ≠ r → G.Adj v (par v) ∧ dep v = dep (par v) + 1

/-- Ancestry in `(par, dep)`: `u` is an ancestor of `v` iff walking via `par` from `v` hits `u`. -/
def IsAnc {V : Type} (r : V) (par : V → V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b => b ≠ r ∧ par b = a) u v

lemma isAnc_dep_le {V : Type} {G : SimpleGraph V} {r : V} {par : V → V} {dep : V → ℕ}
    (ht : IsRootedTree G r par dep) {u v : V} (h : IsAnc r par u v) :
    dep u ≤ dep v := by
  induction h with
  | refl => exact le_refl _
  | @tail b c _ hbc ih =>
    have := (ht.2.2 c hbc.1).2
    rw [hbc.2] at this
    omega

lemma isAnc_eq_of_dep_eq {V : Type} {G : SimpleGraph V} {r : V} {par : V → V} {dep : V → ℕ}
    (ht : IsRootedTree G r par dep) {u v : V} (h : IsAnc r par u v) (hdep : dep u = dep v) :
    u = v := by
  cases h with
  | refl => rfl
  | tail h1 hbc =>
    have hle := isAnc_dep_le ht h1
    have := (ht.2.2 v hbc.1).2
    rw [hbc.2] at this
    omega

lemma isAnc_root {V : Type} {G : SimpleGraph V} {r : V} {par : V → V} {dep : V → ℕ}
    (ht : IsRootedTree G r par dep) : ∀ v : V, IsAnc r par r v := by
  have hrec : ∀ d : ℕ, ∀ v : V, dep v = d → IsAnc r par r v := by
    intro d
    induction d with
    | zero =>
      intro v hv
      by_cases hvr : v = r
      · subst hvr; exact Relation.ReflTransGen.refl
      · have := (ht.2.2 v hvr).2; omega
    | succ d ih =>
      intro v hv
      have hvr : v ≠ r := fun e => by rw [e, ht.1] at hv; omega
      have hp := (ht.2.2 v hvr).2
      exact (ih (par v) (by omega)).tail ⟨hvr, rfl⟩
  intro v; exact hrec (dep v) v rfl

lemma isAnc_step_iff {V : Type} {G : SimpleGraph V} {r : V} {par : V → V} {dep : V → ℕ}
    (_ht : IsRootedTree G r par dep) {w v : V} (hvr : v ≠ r) (hvw : v ≠ w) :
    IsAnc r par w v ↔ IsAnc r par w (par v) := by
  constructor
  · intro h
    cases h with
    | refl => exact absurd rfl hvw
    | tail h1 hbc =>
      rw [hbc.2]; exact h1
  · intro h; exact h.tail ⟨hvr, rfl⟩

/-- Bound `dep v < Fintype.card V` in any rooted spanning tree. -/
lemma rootedTree_dep_lt {V : Type} [Fintype V] {G : SimpleGraph V} {r : V}
    {par : V → V} {dep : V → ℕ} (ht : IsRootedTree G r par dep) (v : V) :
    dep v < Fintype.card V := by
  classical
  have hchain : ∀ k : ℕ, ∀ x : V, k ≤ dep x → dep (par^[k] x) = dep x - k := by
    intro k
    induction k with
    | zero => intro x _; simp
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      have hxk : dep (par^[k] x) = dep x - k := ih x (by omega)
      have hne : par^[k] x ≠ r := fun e => by rw [e, ht.1] at hxk; omega
      have := (ht.2.2 (par^[k] x) hne).2
      omega
  have hinj : Function.Injective (fun i : Fin (dep v + 1) => par^[i.val] v) := by
    intro i j hij
    apply Fin.ext
    have h1 := hchain i.val v (by omega)
    have h2 := hchain j.val v (by omega)
    dsimp only at hij
    rw [hij] at h1
    omega
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hle
  omega

/-- Every connected graph has a rooted spanning tree extending a given simple path `p` starting at `r`. -/
lemma exists_rooted_tree_extending_path {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (p : List V) (hp_ne : p ≠ []) (hp_nd : p.Nodup)
    (hp_adj : ∀ i (hi : i + 1 < p.length), G.Adj p[i] p[i + 1]) :
    let r := p[0]'(List.length_pos_iff.mpr hp_ne)
    ∃ (par : V → V) (dep : V → ℕ),
      IsRootedTree G r par dep ∧
      (∀ i (hi : i + 1 < p.length), par p[i + 1] = p[i]) ∧
      (∀ i (hi : i < p.length), dep p[i] = i) := by
  classical
  have hlen : 0 < p.length := List.length_pos_iff.mpr hp_ne
  let r : V := p[0]
  let Inv (U : Finset V) (par : V → V) (dep : V → ℕ) : Prop :=
    r ∈ U ∧ dep r = 0 ∧ par r = r ∧
    (∀ v ∈ U, v ≠ r → par v ∈ U ∧ G.Adj v (par v) ∧ dep v = dep (par v) + 1) ∧
    (∀ i (hi : i < p.length), p[i] ∈ U ∧ dep p[i] = i) ∧
    (∀ i (hi : i + 1 < p.length), par p[i + 1] = p[i])
  let U0 : Finset V := p.toFinset
  let par0 : V → V := fun v =>
    if h : ∃ i : ℕ, ∃ hi : i + 1 < p.length, p[i + 1] = v then p[h.choose]'(by have := h.choose_spec.choose; omega) else r
  let dep0 : V → ℕ := fun v =>
    if h : ∃ i : ℕ, ∃ hi : i < p.length, p[i] = v then h.choose else 0
  have hdep0_p : ∀ i (hi : i < p.length), dep0 p[i] = i := by
    intro i hi
    have hex : ∃ j : ℕ, ∃ hj : j < p.length, p[j] = p[i] := ⟨i, hi, rfl⟩
    dsimp only [dep0]; rw [dif_pos hex]
    have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hp_nd)
      (a₁ := ⟨hex.choose, hex.choose_spec.choose⟩) (a₂ := ⟨i, hi⟩) hex.choose_spec.choose_spec)
    simpa using h
  have hpar0_p : ∀ i (hi : i + 1 < p.length), par0 p[i + 1] = p[i] := by
    intro i hi
    have hex : ∃ j : ℕ, ∃ hj : j + 1 < p.length, p[j + 1] = p[i + 1] := ⟨i, hi, rfl⟩
    dsimp only [par0]; rw [dif_pos hex]
    have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hp_nd)
      (a₁ := ⟨hex.choose + 1, hex.choose_spec.choose⟩) (a₂ := ⟨i + 1, hi⟩) hex.choose_spec.choose_spec)
    dsimp only at h
    congr 1; omega
  have hInv0 : Inv U0 par0 dep0 := by
    refine ⟨List.mem_toFinset.mpr (List.getElem_mem hlen), hdep0_p 0 hlen, ?_, ?_, ?_, hpar0_p⟩
    · dsimp only [par0]
      have hno : ¬ ∃ i : ℕ, ∃ hi : i + 1 < p.length, p[i + 1] = r := by
        rintro ⟨i, hi, heq⟩
        have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hp_nd)
          (a₁ := ⟨i + 1, hi⟩) (a₂ := ⟨0, hlen⟩) heq)
        dsimp only at h; omega
      rw [dif_neg hno]
    · intro v hvU hvr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hvU)
      have hi0 : 0 < i := by
        by_contra h0
        have heq : i = 0 := by omega
        apply hvr; simp [heq, r]
      have hidx : i - 1 + 1 = i := by omega
      have hpeq : par0 p[i] = p[i - 1]'(by omega) := by
        simpa [hidx] using hpar0_p (i - 1) (by omega)
      rw [hpeq, hdep0_p i hi, hdep0_p (i - 1) (by omega)]
      refine ⟨List.mem_toFinset.mpr (List.getElem_mem (by omega)), ?_, by omega⟩
      have := (hp_adj (i - 1) (by omega)).symm
      simpa [hidx] using this
    · intro i hi; exact ⟨List.mem_toFinset.mpr (List.getElem_mem hi), hdep0_p i hi⟩
  have hext : ∀ k : ℕ, ∀ U par dep, Fintype.card V - U.card = k → Inv U par dep →
      ∃ par' dep', Inv Finset.univ par' dep' := by
    intro k
    induction k with
    | zero =>
      intro U par dep hk hInv
      have hcard : U.card = Fintype.card V := by have := Finset.card_le_univ U; omega
      rw [Finset.eq_univ_of_card U hcard] at hInv
      exact ⟨par, dep, hInv⟩
    | succ k ih =>
      intro U par dep hk hInv
      obtain ⟨hrU, hdepr, hparr, hstep, hpU, hppar⟩ := hInv
      have hnot : U ≠ Finset.univ := by intro e; rw [e, Finset.card_univ] at hk; omega
      obtain ⟨u, huU, y, hyU, huy⟩ := exists_edge_crossing hconn ⟨r, hrU⟩ hnot
      let U' := insert y U
      have hyr : y ≠ r := fun e => hyU (e ▸ hrU)
      let par' := fun v => if v = y then u else par v
      let dep' := fun v => if v = y then dep u + 1 else dep v
      have hU'card : Fintype.card V - U'.card = k := by
        rw [Finset.card_insert_of_notMem hyU]
        have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hnot)
        rw [Finset.card_univ] at this; omega
      refine ih U' par' dep' hU'card ⟨Finset.mem_insert_of_mem hrU, by simp [dep', hyr.symm, hdepr],
        by simp [par', hyr.symm, hparr], ?_, ?_, ?_⟩
      · intro v hvU' hvr
        rcases Finset.mem_insert.mp hvU' with hvy | hvU
        · have huy_ne : u ≠ y := fun e => hyU (e ▸ huU)
          rw [hvy]
          simp only [par', dep', ↓reduceIte, huy_ne]
          exact ⟨Finset.mem_insert_of_mem huU, huy.symm, trivial⟩
        · have hvy : v ≠ y := fun e => hyU (e ▸ hvU)
          have hst := hstep v hvU hvr
          have hpy : par v ≠ y := fun e => hyU (e ▸ hst.1)
          simp only [par', dep', hvy, hpy, ↓reduceIte]
          exact ⟨Finset.mem_insert_of_mem hst.1, hst.2.1, hst.2.2⟩
      · intro i hi
        have hpiU := (hpU i hi).1
        have hpi_ne : p[i] ≠ y := fun e => hyU (e ▸ hpiU)
        exact ⟨Finset.mem_insert_of_mem hpiU, by simp [dep', hpi_ne, (hpU i hi).2]⟩
      · intro i hi
        have hpiU := (hpU (i + 1) hi).1
        have hpi_ne : p[i + 1] ≠ y := fun e => hyU (e ▸ hpiU)
        simp [par', hpi_ne, hppar i hi]
  obtain ⟨par, dep, _, hdepr, hparr, hstep, hpU, hppar⟩ :=
    hext (Fintype.card V - U0.card) U0 par0 dep0 rfl hInv0
  exact ⟨par, dep, ⟨hdepr, hparr, fun v hvr => (hstep v (Finset.mem_univ v) hvr).2⟩, hppar, fun i hi => (hpU i hi).2⟩

/-- Path reachability up a rooted tree avoiding a vertex `b` when `¬ IsAnc r par b v`. -/
lemma reach_root_avoiding {V : Type} {G : SimpleGraph V} {r : V} {par : V → V} {dep : V → ℕ}
    (ht : IsRootedTree G r par dep) (b : V) :
    ∀ v : V, ¬ IsAnc r par b v →
      Relation.ReflTransGen (fun x y => G.Adj x y ∧ x ≠ b ∧ y ≠ b) v r := by
  have hrec : ∀ d : ℕ, ∀ v : V, dep v = d → ¬ IsAnc r par b v →
      Relation.ReflTransGen (fun x y => G.Adj x y ∧ x ≠ b ∧ y ≠ b) v r := by
    intro d
    induction d with
    | zero =>
      intro v hv _
      by_cases hvr : v = r
      · subst hvr; exact Relation.ReflTransGen.refl
      · have := (ht.2.2 v hvr).2; omega
    | succ d ih =>
      intro v hv hnot
      have hvr : v ≠ r := fun e => by rw [e, ht.1] at hv; omega
      have hvb : v ≠ b := fun e => hnot (e ▸ Relation.ReflTransGen.refl)
      have hnot_p : ¬ IsAnc r par b (par v) := fun h => hnot (h.tail ⟨hvr, rfl⟩)
      have hpb : par v ≠ b := fun e => hnot_p (e ▸ Relation.ReflTransGen.refl)
      have hst := ht.2.2 v hvr
      exact Relation.ReflTransGen.head ⟨hst.1, hvb, hpb⟩ (ih (par v) (by omega) hnot_p)
  intro v hnot; exact hrec (dep v) v rfl hnot

/-- Tree path dichotomy for Subcase O6b: given a simple path `p` from `zx` to `zy` in connected `H`,
and two distinct vertices `a, b ∉ p`, either there is a simple `zx`-`b` path avoiding `a`, or a
simple `zy`-`a` path avoiding `b`. -/
lemma exists_tree_avoiding_path {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected)
    (p : List V) (hp_ne : p ≠ []) (hp_nd : p.Nodup)
    (hp_adj : ∀ i (hi : i + 1 < p.length), H.Adj p[i] p[i + 1])
    (a b : V) (hab : a ≠ b) (ha : a ∉ p) (hb : b ∉ p) :
    let zx := p[0]'(List.length_pos_iff.mpr hp_ne)
    let zy := p[p.length - 1]'(by have := List.length_pos_iff.mpr hp_ne; omega)
    (∃ q : List V, q ≠ [] ∧ q.Nodup ∧ q.head? = some zx ∧ q.getLast? = some b ∧
      (∀ x ∈ q, x ≠ a) ∧ ∀ i (hi : i + 1 < q.length), H.Adj q[i] q[i + 1]) ∨
    (∃ q : List V, q ≠ [] ∧ q.Nodup ∧ q.head? = some zy ∧ q.getLast? = some a ∧
      (∀ x ∈ q, x ≠ b) ∧ ∀ i (hi : i + 1 < q.length), H.Adj q[i] q[i + 1]) := by
  classical
  have hlen : 0 < p.length := List.length_pos_iff.mpr hp_ne
  let zx := p[0]
  let zy := p[p.length - 1]
  obtain ⟨par, dep, ht, hpar_p, hdep_p⟩ := exists_rooted_tree_extending_path H hconn p hp_ne hp_nd hp_adj
  -- Check that every ancestor of `zy` belongs to `p`!
  have hanc_zy : ∀ u, IsAnc zx par u zy → u ∈ p := by
    have hrec : ∀ k : ℕ, (hk : k < p.length) → ∀ u, IsAnc zx par u p[k] → u ∈ p := by
      intro k
      induction k with
      | zero =>
        intro hk u hu
        have hle := isAnc_dep_le ht hu
        rw [hdep_p 0 hk] at hle
        have h0 : dep u = 0 := by omega
        have heq := isAnc_eq_of_dep_eq ht hu (by rw [h0, hdep_p 0 hk])
        rw [heq]; exact List.getElem_mem hk
      | succ k ih =>
        intro hk u hu
        by_cases heq : u = p[k + 1]
        · rw [heq]; exact List.getElem_mem hk
        · have hne_r : p[k + 1] ≠ zx := by
            intro e
            have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hp_nd)
              (a₁ := ⟨k + 1, hk⟩) (a₂ := ⟨0, hlen⟩) e)
            dsimp only at h; omega
          have h1 := (isAnc_step_iff ht hne_r (Ne.symm heq)).mp hu
          rw [hpar_p k hk] at h1
          exact ih (by omega) u h1
    exact hrec (p.length - 1) (by omega)
  have hsym_reach : ∀ (forb x y : V),
      Relation.ReflTransGen (fun u v => H.Adj u v ∧ u ≠ forb ∧ v ≠ forb) x y →
      Relation.ReflTransGen (fun u v => H.Adj u v ∧ u ≠ forb ∧ v ≠ forb) y x := by
    intro forb x y hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih => exact Relation.ReflTransGen.head ⟨huv.1.symm, huv.2.2, huv.2.1⟩ ih
  by_cases hanc_ab : IsAnc zx par a b
  · -- `a` is a proper ancestor of `b`, so `dep a < dep b`, hence `¬ IsAnc zx par b a` and `¬ IsAnc zx par b zy`!
    right
    have hlt : dep a < dep b := by
      have hle := isAnc_dep_le ht hanc_ab
      have hne : dep a ≠ dep b := fun e => hab (isAnc_eq_of_dep_eq ht hanc_ab e)
      omega
    have hnot_ba : ¬ IsAnc zx par b a := fun h => by have := isAnc_dep_le ht h; omega
    have hnot_bzy : ¬ IsAnc zx par b zy := fun h => hb (hanc_zy b h)
    have hr1 := reach_root_avoiding ht b zy hnot_bzy
    have hr2 := hsym_reach b a zx (reach_root_avoiding ht b a hnot_ba)
    have hr := hr1.trans hr2
    obtain ⟨q, hqne, hqnd, hqhead, hqlast, hqstep⟩ := exists_nodup_dir_path hr
    refine ⟨q, hqne, hqnd, hqhead, hqlast, ?_, fun i hi => (hqstep i hi).1⟩
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases h1 : i + 1 < q.length
    · exact (hqstep i h1).2.1
    · by_cases h0 : 0 < i
      · have := (hqstep (i - 1) (by omega)).2.2
        simpa [show i - 1 + 1 = i by omega] using this
      · have hi0 : i = 0 := by omega
        subst hi0
        have hq0 : q[0] = zy := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at hqhead
          exact Option.some.inj hqhead
        rw [hq0]; exact fun e => hb (e ▸ List.getElem_mem (by omega))
  · -- `¬ IsAnc zx par a b`, so `b` reaches `zx` avoiding `a`!
    left
    have hr := hsym_reach a b zx (reach_root_avoiding ht a b hanc_ab)
    obtain ⟨q, hqne, hqnd, hqhead, hqlast, hqstep⟩ := exists_nodup_dir_path hr
    refine ⟨q, hqne, hqnd, hqhead, hqlast, ?_, fun i hi => (hqstep i hi).1⟩
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases h1 : i + 1 < q.length
    · exact (hqstep i h1).2.1
    · by_cases h0 : 0 < i
      · have := (hqstep (i - 1) (by omega)).2.2
        simpa [show i - 1 + 1 = i by omega] using this
      · have hi0 : i = 0 := by omega
        subst hi0
        have hq0 : q[0] = zx := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at hqhead
          exact Option.some.inj hqhead
        rw [hq0]; exact fun e => ha (e ▸ List.getElem_mem hlen)

/-- Lemma 8 (`lemma:blocks` in Keusch 2023): in a connected graph with minimum degree ≥ 2,
there exist adjacent vertices `x, y` whose removal leaves a connected graph. -/
lemma lemma_blocks {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hmin : ∀ v : V, 2 ≤ G.degree v) :
    ∃ x y : V, G.Adj x y ∧ (G.induce {v : V | v ≠ x ∧ v ≠ y}).Connected := by
  classical
  obtain ⟨r⟩ := hconn.nonempty
  -- Start with any rooted spanning tree at `r`, then maximize `∑ v, dep v`!
  have hex_tree : ∃ (par : V → V) (dep : V → ℕ), IsRootedTree G r par dep := by
    obtain ⟨par, dep, ht, _, _⟩ := exists_rooted_tree_extending_path G hconn [r] (by simp) (by simp) (by intro i hi; simp at hi)
    exact ⟨par, dep, ht⟩
  let M : ℕ := Fintype.card V * Fintype.card V
  have hsum_lt : ∀ par dep, IsRootedTree G r par dep → ∑ v : V, dep v < M := by
    intro par dep ht
    have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    calc ∑ v : V, dep v < ∑ _v : V, Fintype.card V :=
          Finset.sum_lt_sum (fun v _ => (rootedTree_dep_lt ht v).le) ⟨r, Finset.mem_univ r, rootedTree_dep_lt ht r⟩
      _ = M := by simp [M]
  -- Minimize `M - ∑ v, dep v` using `Nat.find`
  let Q : ℕ → Prop := fun k => ∃ par dep, IsRootedTree G r par dep ∧ M - ∑ v : V, dep v = k
  have hexQ : ∃ k, Q k := by
    obtain ⟨par, dep, ht⟩ := hex_tree
    exact ⟨M - ∑ v : V, dep v, par, dep, ht, rfl⟩
  obtain ⟨par, dep, ht, hmin_eq⟩ := Nat.find_spec hexQ
  have hmax_sum : ∀ par' dep', IsRootedTree G r par' dep' → ∑ v : V, dep' v ≤ ∑ v : V, dep v := by
    intro par' dep' ht'
    have h1 : M - ∑ v : V, dep v ≤ M - ∑ v : V, dep' v := by
      rw [hmin_eq]; exact Nat.find_min' hexQ ⟨par', dep', ht', rfl⟩
    have h2 := hsum_lt par dep ht
    have h3 := hsum_lt par' dep' ht'
    omega
  -- Key DFS property: `par` has NO cross edges!
  have hno_cross : ∀ u w : V, G.Adj u w → IsAnc r par u w ∨ IsAnc r par w u := by
    intro u w huw
    by_contra hnot
    push Not at hnot
    obtain ⟨hnuw, hnwu⟩ := hnot
    wlog hle : dep w ≤ dep u generalizing u w
    · exact this w u huw.symm hnwu hnuw (by omega)
    have hwr : w ≠ r := fun e => hnwu (e ▸ isAnc_root ht u)
    let shift : ℕ := dep u + 1 - dep w
    let par' (v : V) : V := if v = w then u else par v
    let dep' (v : V) : ℕ := if IsAnc r par w v then dep v + shift else dep v
    have ht' : IsRootedTree G r par' dep' := by
      have hnot_wr : ¬ IsAnc r par w r := fun h => by
        have h1 := isAnc_dep_le ht h
        have h2 := (ht.2.2 w hwr).2
        rw [ht.1] at h1; omega
      refine ⟨by simp [dep', hnot_wr, ht.1], by simp [par', hwr.symm, ht.2.1], ?_⟩
      intro v hvr
      by_cases hvw : v = w
      · subst hvw
        have hrefl : IsAnc r par v v := Relation.ReflTransGen.refl
        simp only [par', dep', ↓reduceIte, hrefl, hnwu]
        exact ⟨huw.symm, by dsimp only [shift]; omega⟩
      · have hiff := isAnc_step_iff ht hvr hvw
        have hst := ht.2.2 v hvr
        simp only [par', dep', hvw, ↓reduceIte, hiff]
        split_ifs
        · exact ⟨hst.1, by omega⟩
        · exact ⟨hst.1, hst.2⟩
    have hlt_sum : ∑ v : V, dep v < ∑ v : V, dep' v := by
      apply Finset.sum_lt_sum
      · intro v _; dsimp only [dep']; split_ifs <;> omega
      · refine ⟨w, Finset.mem_univ w, ?_⟩
        have hrefl : IsAnc r par w w := Relation.ReflTransGen.refl
        dsimp only [dep', shift]
        rw [if_pos hrefl]
        omega
    exact not_lt_of_ge (hmax_sum par' dep' ht') hlt_sum
  -- Pick `x` maximizing `dep x`, and `y := par x`
  obtain ⟨x, _, hxmax⟩ := Finset.exists_max_image (Finset.univ : Finset V) dep ⟨r, Finset.mem_univ r⟩
  have hx_ge : ∀ v : V, dep v ≤ dep x := fun v => hxmax v (Finset.mem_univ v)
  have hdepx_ge2 : 2 ≤ dep x := by
    by_contra hlt
    have hlt2 : dep x ≤ 1 := by omega
    -- First show `dep x ≥ 1` (since `deg r ≥ 2`, there is `z ≠ r` with `dep z ≥ 1`)
    have hne_r : ∃ z : V, z ≠ r := by
      have hr2 := hmin r
      rw [← G.card_neighborFinset_eq_degree] at hr2
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset r).card)
      exact ⟨z, (G.ne_of_adj ((G.mem_neighborFinset _ _).mp hz)).symm⟩
    obtain ⟨z0, hz0⟩ := hne_r
    have hz0_dep : 1 ≤ dep z0 := by have := (ht.2.2 z0 hz0).2; omega
    have hdepx1 : dep x = 1 := by have := hx_ge z0; omega
    have hxr : x ≠ r := fun e => by rw [e, ht.1] at hdepx1; omega
    -- Since `deg x ≥ 2`, `x` has a neighbor `w ≠ r`
    have hx2 := hmin x
    rw [← G.card_neighborFinset_eq_degree] at hx2
    have hne_nb : ((G.neighborFinset x).erase r).Nonempty := by
      apply Finset.card_pos.mp
      have := Finset.card_erase_le (s := G.neighborFinset x) (a := r)
      have := Finset.pred_card_le_card_erase (s := G.neighborFinset x) (a := r)
      omega
    obtain ⟨w, hw⟩ := hne_nb
    have ⟨hwr, hwnb⟩ := Finset.mem_erase.mp hw
    have hxw : G.Adj x w := (G.mem_neighborFinset _ _).mp hwnb
    have hwx : w ≠ x := (G.ne_of_adj hxw).symm
    have hdepw1 : dep w = 1 := by
      have h1 := (ht.2.2 w hwr).2
      have h2 := hx_ge w
      omega
    rcases hno_cross x w hxw with h1 | h2
    · exact hwx (isAnc_eq_of_dep_eq ht h1 (by omega)).symm
    · exact hwx (isAnc_eq_of_dep_eq ht h2 (by omega))
  let y : V := par x
  have hxr : x ≠ r := fun e => by rw [e, ht.1] at hdepx_ge2; omega
  have hxy : G.Adj x y := (ht.2.2 x hxr).1
  have hdepy : dep x = dep y + 1 := (ht.2.2 x hxr).2
  have hyr : y ≠ r := fun e => by rw [e, ht.1] at hdepy; omega
  refine ⟨x, y, hxy, ?_⟩
  let H := G.induce {v : V | v ≠ x ∧ v ≠ y}
  have hrH : r ∈ {v : V | v ≠ x ∧ v ≠ y} := ⟨hxr.symm, hyr.symm⟩
  -- Every vertex `z ∉ {x, y}` with `¬ IsAnc r par y z` reaches `r` in `H` via `par`!
  have hreach_not_sub : ∀ z : V, (hz : z ≠ x ∧ z ≠ y) → ¬ IsAnc r par y z →
      H.Reachable ⟨z, hz⟩ ⟨r, hrH⟩ := by
    have hrec : ∀ d : ℕ, ∀ z : V, dep z = d → (hz : z ≠ x ∧ z ≠ y) → ¬ IsAnc r par y z →
        H.Reachable ⟨z, hz⟩ ⟨r, hrH⟩ := by
      intro d
      induction d with
      | zero =>
        intro z hdz hz _
        by_cases hzr : z = r
        · have : (⟨z, hz⟩ : {v : V // v ≠ x ∧ v ≠ y}) = ⟨r, hrH⟩ := Subtype.ext hzr
          rw [this]
        · have := (ht.2.2 z hzr).2; omega
      | succ d ih =>
        intro z hdz hz hnot
        have hzr : z ≠ r := fun e => by rw [e, ht.1] at hdz; omega
        have hst := ht.2.2 z hzr
        have hnot_p : ¬ IsAnc r par y (par z) := fun h => hnot (h.tail ⟨hzr, rfl⟩)
        have hpx : par z ≠ x := fun e => by
          have := hx_ge z; rw [e] at hst; omega
        have hpy : par z ≠ y := fun e => hnot_p (e ▸ Relation.ReflTransGen.refl)
        have hstepH : H.Adj ⟨z, hz⟩ ⟨par z, ⟨hpx, hpy⟩⟩ := hst.1
        exact (Adj.reachable hstepH).trans (ih (par z) (by omega) ⟨hpx, hpy⟩ hnot_p)
    intro z hz hnot; exact hrec (dep z) z rfl hz hnot
  refine { nonempty := ⟨⟨r, hrH⟩⟩, preconnected := fun a b => ?_ }
  have htoR : ∀ z : {v : V // v ≠ x ∧ v ≠ y}, H.Reachable z ⟨r, hrH⟩ := by
    intro z
    by_cases hsub : IsAnc r par y z.1
    · -- `z.1` is a proper descendant of `y`, so `dep z.1 = dep x`, `par z.1 = y`, and any neighbor `w ≠ y` of `z.1` is a proper ancestor of `y`!
      have hzr : z.1 ≠ r := fun e => by
        have := isAnc_dep_le ht (e ▸ hsub); rw [ht.1] at this; omega
      have hdepz_gt : dep y < dep z.1 := by
        have hle := isAnc_dep_le ht hsub
        have hne : dep y ≠ dep z.1 := fun e => z.2.2 (isAnc_eq_of_dep_eq ht hsub e).symm
        omega
      have hdepz : dep z.1 = dep x := by have := hx_ge z.1; omega
      have hparz : par z.1 = y := by
        have h1 := (isAnc_step_iff ht hzr z.2.2).mp hsub
        have h2 := (ht.2.2 z.1 hzr).2
        exact (isAnc_eq_of_dep_eq ht h1 (by omega)).symm
      have hz2 := hmin z.1
      rw [← G.card_neighborFinset_eq_degree] at hz2
      have hne_nb : ((G.neighborFinset z.1).erase y).Nonempty := by
        apply Finset.card_pos.mp
        have := Finset.pred_card_le_card_erase (s := G.neighborFinset z.1) (a := y)
        omega
      obtain ⟨w, hw⟩ := hne_nb
      have ⟨hwy, hwnb⟩ := Finset.mem_erase.mp hw
      have hzw : G.Adj z.1 w := (G.mem_neighborFinset _ _).mp hwnb
      have hwz : w ≠ z.1 := (G.ne_of_adj hzw).symm
      have hanc_wz : IsAnc r par w z.1 := by
        rcases hno_cross z.1 w hzw with h1 | h2
        · exfalso
          have hle := isAnc_dep_le ht h1
          have hle2 := hx_ge w
          exact hwz (isAnc_eq_of_dep_eq ht h1 (by omega)).symm
        · exact h2
      have hanc_wy : IsAnc r par w y := by
        have := (isAnc_step_iff ht hzr hwz.symm).mp hanc_wz
        rwa [hparz] at this
      have hdepw_lt : dep w < dep y := by
        have hle := isAnc_dep_le ht hanc_wy
        have hne : dep w ≠ dep y := fun e => hwy (isAnc_eq_of_dep_eq ht hanc_wy e)
        omega
      have hwx : w ≠ x := fun e => by rw [e] at hdepw_lt; omega
      have hnot_yw : ¬ IsAnc r par y w := fun h => by have := isAnc_dep_le ht h; omega
      have hstepH : H.Adj z ⟨w, ⟨hwx, hwy⟩⟩ := hzw
      exact (Adj.reachable hstepH).trans (hreach_not_sub w ⟨hwx, hwy⟩ hnot_yw)
    · exact hreach_not_sub z.1 z.2 hsub
  exact (htoR a).trans (htoR b).symm

end RootedTreesAndBlocks

section FinalProofHelpers

/-- Lift connectivity of a bipartite graph `bipGraph HU RU` to `bipGraph H R` via any map
`f : U → W` preserving `bipGraph`-adjacency, provided every vertex of `W` can reach `f u`
for some `u : U`. -/
lemma bipGraph_connected_of_map {U W : Type} [DecidableEq U] [DecidableEq W]
    (HU : SimpleGraph U) (RU : Finset U) (H : SimpleGraph W) (R : Finset W)
    (f : U → W)
    (hconnU : (bipGraph HU RU).Connected)
    (hmap : ∀ u1 u2 : U, (bipGraph HU RU).Adj u1 u2 → (bipGraph H R).Adj (f u1) (f u2))
    (hreach : ∀ w : W, ∃ u : U, (bipGraph H R).Reachable w (f u)) :
    (bipGraph H R).Connected := by
  obtain ⟨u0⟩ := hconnU.nonempty
  have hproj : ∀ {x y : U}, (bipGraph HU RU).Walk x y → (bipGraph H R).Walk (f x) (f y) := by
    intro x y w
    induction w with
    | nil => exact Walk.nil
    | @cons a b c hab _ ih => exact Walk.cons (hmap a b hab) ih
  refine { nonempty := ⟨f u0⟩, preconnected := fun a b => ?_ }
  obtain ⟨ua, hua⟩ := hreach a
  obtain ⟨ub, hub⟩ := hreach b
  obtain ⟨q⟩ := hconnU.preconnected ua ub
  exact hua.trans ((Walk.reachable (hproj q)).trans hub.symm)

/-- A simple path in a connected graph `H` between nonempty sets `A` and `B` of minimum length:
it is nodup, chordless (so any adjacent pair has opposite index parity), has no element of `A`
after index `0`, and has no element of `B` before the last index. -/
lemma exists_shortest_path_between {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hconn : H.Connected)
    (A B : Set W) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ p : List W, ∃ (hpne : p ≠ []), p.Nodup ∧
      p[0]'(List.length_pos_iff.mpr hpne) ∈ A ∧
      p[p.length - 1]'(by have := List.length_pos_iff.mpr hpne; omega) ∈ B ∧
      (∀ i (hi : i + 1 < p.length), H.Adj p[i] p[i + 1]) ∧
      (∀ i j (hi : i < p.length) (hj : j < p.length), H.Adj p[i] p[j] → i % 2 ≠ j % 2) ∧
      (∀ i (hi : i < p.length), 0 < i → p[i] ∉ A) ∧
      (∀ i (hi : i + 1 < p.length), p[i] ∉ B) := by
  classical
  let Valid (p : List W) : Prop :=
    ∃ (hne : p ≠ []),
      p[0]'(List.length_pos_iff.mpr hne) ∈ A ∧
      p[p.length - 1]'(by have := List.length_pos_iff.mpr hne; omega) ∈ B ∧
      ∀ i (hi : i + 1 < p.length), H.Adj p[i] p[i + 1]
  have hex : ∃ n : ℕ, ∃ p : List W, Valid p ∧ p.length = n := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    have hreach : Relation.ReflTransGen H.Adj a b := by
      have hw : ∀ {u v : W}, H.Walk u v → Relation.ReflTransGen H.Adj u v := by
        intro u v w
        induction w with
        | nil => exact Relation.ReflTransGen.refl
        | @cons u1 v1 z1 huv _ ih => exact Relation.ReflTransGen.head huv ih
      obtain ⟨w⟩ := hconn.preconnected a b
      exact hw w
    obtain ⟨p, hpne, _, hphead, hplast, hpadj⟩ := exists_nodup_dir_path hreach
    have hlen : 0 < p.length := List.length_pos_iff.mpr hpne
    have hp0 : p[0] = a := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen] at hphead
      exact Option.some.inj hphead
    have hpe : p[p.length - 1] = b := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hplast
      exact Option.some.inj hplast
    exact ⟨p.length, p, ⟨hpne, hp0 ▸ ha, hpe ▸ hb, hpadj⟩, rfl⟩
  let n0 := Nat.find hex
  obtain ⟨p, ⟨hpne, hp0, hpe, hpadj⟩, hplen⟩ := Nat.find_spec hex
  have hmin : ∀ q : List W, Valid q → p.length ≤ q.length := by
    intro q hq
    rw [hplen]
    exact Nat.find_min' hex ⟨q, hq, rfl⟩
  have hlen : 0 < p.length := List.length_pos_iff.mpr hpne
  have hnd : p.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp only at hij
    apply Fin.ext; dsimp only
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j hj i hi hij.symm (by omega) (by omega)
    let q : List W := p.take (i + 1) ++ p.drop (j + 1)
    have hqlen : q.length = (i + 1) + (p.length - (j + 1)) := by
      simp [q, List.length_take, List.length_drop]; omega
    have hqne : q ≠ [] := by intro e; rw [e] at hqlen; simp at hqlen; omega
    have hq0 : q[0]'(by omega) = p[0] := by
      dsimp only [q]
      rw [List.getElem_append_left (by simp; omega), List.getElem_take]
    have hqe : q[q.length - 1]'(by omega) = p[p.length - 1] := by
      dsimp only [q]
      by_cases hje : j + 1 = p.length
      · have hqeq : q = p.take (i + 1) := by simp [q, hje]
        have hlen1 : q.length - 1 = i := by omega
        rw [List.getElem_append_left (by simp; omega), List.getElem_take]
        have h1 : p[q.length - 1]'(by omega) = p[i] := by congr 1
        rw [h1, hij]; congr 1; omega
      · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
        congr 1; simp; omega
    have hqadj : ∀ k (hk : k + 1 < q.length), H.Adj q[k] q[k + 1] := by
      intro k hk
      dsimp only [q]
      by_cases hk1 : k + 1 < i + 1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_take, List.getElem_take]
        exact hpadj k (by omega)
      · by_cases hk2 : k < i + 1
        · have hki : k = i := by omega
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
              List.getElem_take, List.getElem_drop]
          have hleft : p[k]'(by omega) = p[j] := by subst hki; exact hij
          have hright : p[j + 1 + (k + 1 - (p.take (i + 1)).length)]'(by simp; omega) = p[j + 1]'(by omega) := by
            congr 1; simp; omega
          rw [hleft, hright]; exact hpadj j (by omega)
        · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega),
              List.getElem_drop, List.getElem_drop]
          have hright : p[j + 1 + (k + 1 - (p.take (i + 1)).length)]'(by simp; omega) =
              p[(j + 1 + (k - (p.take (i + 1)).length)) + 1]'(by simp; omega) := by
            congr 1; simp; omega
          rw [hright]
          exact hpadj (j + 1 + (k - (p.take (i + 1)).length)) (by simp; omega)
    have hle := hmin q ⟨hqne, hq0 ▸ hp0, hqe ▸ hpe, hqadj⟩
    omega
  have hchord : ∀ i j (hi : i < p.length) (hj : j < p.length), H.Adj p[i] p[j] → i % 2 ≠ j % 2 := by
    intro i j hi hj hadj
    wlog hlt : i < j generalizing i j
    · by_cases heq : i = j
      · subst heq; exact absurd hadj (H.loopless.irrefl _)
      · exact (this j i hj hi hadj.symm (by omega)).symm
    by_cases h1 : i + 1 = j
    · omega
    · exfalso
      let q : List W := p.take (i + 1) ++ p.drop j
      have hqlen : q.length = (i + 1) + (p.length - j) := by
        simp [q, List.length_take, List.length_drop]; omega
      have hqne : q ≠ [] := by intro e; rw [e] at hqlen; simp at hqlen; omega
      have hq0 : q[0]'(by omega) = p[0] := by
        dsimp only [q]; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      have hqe : q[q.length - 1]'(by omega) = p[p.length - 1] := by
        dsimp only [q]; rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
        congr 1; simp; omega
      have hqadj : ∀ k (hk : k + 1 < q.length), H.Adj q[k] q[k + 1] := by
        intro k hk
        dsimp only [q]
        by_cases hk1 : k + 1 < i + 1
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
              List.getElem_take, List.getElem_take]
          exact hpadj k (by omega)
        · by_cases hk2 : k < i + 1
          · have hki : k = i := by omega
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
                List.getElem_take, List.getElem_drop]
            have hleft : p[k]'(by omega) = p[i] := by congr 1
            have hright : p[j + (k + 1 - (p.take (i + 1)).length)]'(by simp; omega) = p[j] := by
              congr 1; simp; omega
            rw [hleft, hright]; exact hadj
          · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega),
                List.getElem_drop, List.getElem_drop]
            have hright : p[j + (k + 1 - (p.take (i + 1)).length)]'(by simp; omega) =
                p[(j + (k - (p.take (i + 1)).length)) + 1]'(by simp; omega) := by
              congr 1; simp; omega
            rw [hright]
            exact hpadj (j + (k - (p.take (i + 1)).length)) (by simp; omega)
      have hle := hmin q ⟨hqne, hq0 ▸ hp0, hqe ▸ hpe, hqadj⟩
      omega
  have hnoA : ∀ i (hi : i < p.length), 0 < i → p[i] ∉ A := by
    intro i hi hi0 hmem
    let q : List W := p.drop i
    have hqlen : q.length = p.length - i := List.length_drop
    have hqne : q ≠ [] := by intro e; rw [e] at hqlen; simp at hqlen; omega
    have hq0 : q[0]'(by omega) = p[i] := by simp [q]
    have hqe : q[q.length - 1]'(by omega) = p[p.length - 1] := by
      simp only [q, List.getElem_drop, List.length_drop]; congr 1; omega
    have hqadj : ∀ k (hk : k + 1 < q.length), H.Adj q[k] q[k + 1] := by
      intro k hk; simp only [q, List.getElem_drop]
      have hm : i + (k + 1) = (i + k) + 1 := by omega
      simpa [hm] using hpadj (i + k) (by omega)
    have hle := hmin q ⟨hqne, hq0 ▸ hmem, hqe ▸ hpe, hqadj⟩
    omega
  have hnoB : ∀ i (hi : i + 1 < p.length), p[i] ∉ B := by
    intro i hi hmem
    let q : List W := p.take (i + 1)
    have hqlen : q.length = i + 1 := by simp [q]; omega
    have hqne : q ≠ [] := by intro e; rw [e] at hqlen; simp at hqlen
    have hq0 : q[0]'(by omega) = p[0] := by simp [q]
    have hqe : q[q.length - 1]'(by omega) = p[i] := by
      simp only [q, List.getElem_take, List.length_take]; congr 1; omega
    have hqadj : ∀ k (hk : k + 1 < q.length), H.Adj q[k] q[k + 1] := by
      intro k hk; simp only [q, List.getElem_take]; exact hpadj k (by omega)
    have hle := hmin q ⟨hqne, hq0 ▸ hp0, hqe ▸ hmem, hqadj⟩
    omega
  exact ⟨p, hpne, hnd, hp0, hpe, hpadj, hchord, hnoA, hnoB⟩

/-- Helper: cardinality of complement when lifting `R''` from `V \ {x}` to `V`. -/
lemma card_compl_lift_one {V : Type} [Fintype V] [DecidableEq V]
    (x : V) (R'' : Finset {v : V // v ≠ x}) (R : Finset V)
    (hagree : ∀ v : {v : V // v ≠ x}, v.1 ∈ R ↔ v ∈ R'') :
    (Rᶜ : Finset V).card = (R''ᶜ : Finset {v : V // v ≠ x}).card + if x ∈ R then 0 else 1 := by
  classical
  have hsplit : (Rᶜ : Finset V) =
      ((Rᶜ : Finset V).filter (· ≠ x)) ∪ ((Rᶜ : Finset V).filter (· = x)) := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint ((Rᶜ : Finset V).filter (· ≠ x)) ((Rᶜ : Finset V).filter (· = x)) := by
    rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
    · intro v hv
      have ⟨hvR, hvx⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_compl.mpr fun h => (Finset.mem_compl.mp hvR) ((hagree ⟨v, hvx⟩).mpr h)
    · intro v1 _ v2 _ h; exact congrArg Subtype.val h
    · intro b hb
      exact ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr fun h =>
        (Finset.mem_compl.mp hb) ((hagree b).mp h), b.2⟩, Subtype.ext rfl⟩
  · by_cases hx : x ∈ R
    · rw [if_pos hx]
      have hEq : (Rᶜ : Finset V).filter (· = x) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_compl, Finset.notMem_empty, iff_false]
        rintro ⟨hv, rfl⟩; exact hv hx
      rw [hEq, Finset.card_empty]
    · rw [if_neg hx]
      have hEq : (Rᶜ : Finset V).filter (· = x) = {x} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩
      rw [hEq, Finset.card_singleton]

/-- Helper: cardinality of complement when lifting `R''` from `V \ {x, y}` to `V`. -/
lemma card_compl_lift_two {V : Type} [Fintype V] [DecidableEq V]
    (x y : V) (hxy : x ≠ y) (R'' : Finset {v : V // v ≠ x ∧ v ≠ y}) (R : Finset V)
    (hagree : ∀ v : {v : V // v ≠ x ∧ v ≠ y}, v.1 ∈ R ↔ v ∈ R'') :
    (Rᶜ : Finset V).card =
      (R''ᶜ : Finset {v : V // v ≠ x ∧ v ≠ y}).card +
      (if x ∈ R then 0 else 1) + (if y ∈ R then 0 else 1) := by
  classical
  let R1 : Finset {v : V // v ≠ x} := Finset.univ.filter (fun v => v.1 ∈ R)
  have h1 := card_compl_lift_one x R1 R (fun v => by simp [R1])
  let y1 : {v : V // v ≠ x} := ⟨y, hxy.symm⟩
  let R2 : Finset {u : {v : V // v ≠ x} // u ≠ y1} :=
    Finset.univ.filter (fun u => (⟨u.1.1, ⟨u.1.2, fun e => u.2 (Subtype.ext e)⟩⟩ : {v : V // v ≠ x ∧ v ≠ y}) ∈ R'')
  have h2 := card_compl_lift_one y1 R2 R1 (fun u => by
    simp only [R1, R2, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hagree ⟨u.1.1, ⟨u.1.2, fun e => u.2 (Subtype.ext e)⟩⟩)
  have hR2card : (R2ᶜ : Finset {u : {v : V // v ≠ x} // u ≠ y1}).card =
      (R''ᶜ : Finset {v : V // v ≠ x ∧ v ≠ y}).card := by
    refine Finset.card_bij (fun u _ => ⟨u.1.1, ⟨u.1.2, fun e => u.2 (Subtype.ext e)⟩⟩) ?_ ?_ ?_
    · intro u hu; simp only [R2, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu
    · intro u1 _ u2 _ h
      exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    · intro b hb
      refine ⟨⟨⟨b.1, b.2.1⟩, fun e => b.2.2 (congrArg Subtype.val e)⟩, ?_, Subtype.ext rfl⟩
      simp only [R2, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact hb
  have hy1_mem : y1 ∈ R1 ↔ y ∈ R := by simp [R1, y1]
  rw [h1, h2, hR2card]
  simp only [hy1_mem]; omega

/-- Helper: cardinality of complement when lifting `R''` from `V \ {x, y}` to `V \ {v0}` where `{v0, w} = {x, y}`. -/
lemma card_compl_lift_sub {V : Type} [Fintype V] [DecidableEq V]
    (v0 w : V) (hne : v0 ≠ w)
    (R'' : Finset {v : V // v ≠ v0 ∧ v ≠ w}) (R : Finset V)
    (hagree : ∀ v : {v : V // v ≠ v0 ∧ v ≠ w}, v.1 ∈ R ↔ v ∈ R'') :
    ((Finset.univ.filter (fun v : {u : V // u ≠ v0} => v.1 ∈ R))ᶜ : Finset {u : V // u ≠ v0}).card =
      (R''ᶜ : Finset {v : V // v ≠ v0 ∧ v ≠ w}).card + if w ∈ R then 0 else 1 := by
  classical
  let w1 : {u : V // u ≠ v0} := ⟨w, hne.symm⟩
  let R1 : Finset {u : V // u ≠ v0} := Finset.univ.filter (fun u => u.1 ∈ R)
  let R2 : Finset {u : {a : V // a ≠ v0} // u ≠ w1} :=
    Finset.univ.filter (fun u => (⟨u.1.1, ⟨u.1.2, fun e => u.2 (Subtype.ext e)⟩⟩ : {v : V // v ≠ v0 ∧ v ≠ w}) ∈ R'')
  have h1 := card_compl_lift_one w1 R2 R1 (fun u => by
    simp only [R1, R2, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hagree ⟨u.1.1, ⟨u.1.2, fun e => u.2 (Subtype.ext e)⟩⟩)
  have hR2card : (R2ᶜ : Finset {u : {a : V // a ≠ v0} // u ≠ w1}).card =
      (R''ᶜ : Finset {v : V // v ≠ v0 ∧ v ≠ w}).card := by
    refine Finset.card_bij (fun u _ => ⟨u.1.1, ⟨u.1.2, fun e => u.2 (Subtype.ext e)⟩⟩) ?_ ?_ ?_
    · intro u hu; simp only [R2, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu
    · intro u1 _ u2 _ h
      exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    · intro b hb
      refine ⟨⟨⟨b.1, b.2.1⟩, fun e => b.2.2 (congrArg Subtype.val e)⟩, ?_, Subtype.ext rfl⟩
      simp only [R2, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact hb
  have hw1 : w1 ∈ R1 ↔ w ∈ R := by simp [R1, w1]
  rw [h1, hR2card]; simp only [hw1]

/-- Helper: removing a degree-1 vertex preserves connectivity in a graph with `|V| ≥ 3`. -/
lemma connected_induce_ne_deg_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : 3 ≤ Fintype.card V) (x : V) (hdeg : G.degree x = 1) :
    (G.induce {v : V | v ≠ x}).Connected := by
  classical
  have hne_V : ∃ v : V, v ≠ x := by
    have : 1 < Fintype.card V := by omega
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp this
    by_cases hax : a = x
    · exact ⟨b, fun e => hab (hax.trans e.symm)⟩
    · exact ⟨a, hax⟩
  obtain ⟨v0, hv0⟩ := hne_V
  have huniq : ∀ a b : V, G.Adj x a → G.Adj x b → a = b := by
    intro a b ha hb
    have hcard1 : (G.neighborFinset x).card = 1 := by rwa [G.card_neighborFinset_eq_degree]
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
    have ha' : a ∈ ({y} : Finset V) := hy ▸ (G.mem_neighborFinset x a).mpr ha
    have hb' : b ∈ ({y} : Finset V) := hy ▸ (G.mem_neighborFinset x b).mpr hb
    exact (Finset.mem_singleton.mp ha').trans (Finset.mem_singleton.mp hb').symm
  refine { nonempty := ⟨⟨v0, hv0⟩⟩, preconnected := fun a b => ?_ }
  have hreach : Relation.ReflTransGen G.Adj a.1 b.1 := by
    have hw : ∀ {u v : V}, G.Walk u v → Relation.ReflTransGen G.Adj u v := by
      intro u v w
      induction w with
      | nil => exact Relation.ReflTransGen.refl
      | @cons u1 v1 z1 huv _ ih => exact Relation.ReflTransGen.head huv ih
    obtain ⟨w⟩ := hconn.preconnected a.1 b.1
    exact hw w
  obtain ⟨p, hpne, hpnd, hphead, hplast, hpadj⟩ := exists_nodup_dir_path hreach
  have hlen : 0 < p.length := List.length_pos_iff.mpr hpne
  have hp0 : p[0] = a.1 := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen] at hphead
    exact Option.some.inj hphead
  have hpe : p[p.length - 1] = b.1 := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hplast
    exact Option.some.inj hplast
  have hnox : ∀ i (hi : i < p.length), p[i] ≠ x := by
    intro i hi hxi
    by_cases hi0 : i = 0
    · subst hi0; exact a.2 (hp0.symm.trans hxi)
    · by_cases hie : i = p.length - 1
      · subst hie; exact b.2 (hpe.symm.trans hxi)
      · have h1 : G.Adj x p[i - 1] := by
          have := (hpadj (i - 1) (by omega)).symm
          simpa [show i - 1 + 1 = i by omega, hxi] using this
        have h2 : G.Adj x p[i + 1] := by
          have := hpadj i (by omega)
          simpa [hxi] using this
        have heq := huniq _ _ h1 h2
        have hinj := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hpnd)
          (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨i + 1, by omega⟩) heq)
        dsimp only at hinj; omega
  have hwalk : ∀ k (hk : k < p.length),
      (G.induce {v : V | v ≠ x}).Reachable a ⟨p[k], hnox k hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have : (⟨p[0], hnox 0 hk⟩ : {v : V // v ≠ x}) = a := Subtype.ext hp0
      rw [this]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hstep : (G.induce {v : V | v ≠ x}).Adj ⟨p[k], hnox k (by omega)⟩ ⟨p[k + 1], hnox (k + 1) hk⟩ :=
        hpadj k hk
      exact hprev.trans (Adj.reachable hstep)
  have hfin := hwalk (p.length - 1) (by omega)
  have hbeq : (⟨p[p.length - 1], hnox (p.length - 1) (by omega)⟩ : {v : V // v ≠ x}) = b := Subtype.ext hpe
  rwa [hbeq] at hfin

/-- Case A: `G` has a vertex of degree 1. -/
lemma case_deg_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : 3 ≤ Fintype.card V) (x : V) (hdeg : G.degree x = 1) :
    ∃ w : Sym2 V → ℕ, IsProper123 G w := by
  classical
  have hnb1 : (G.neighborFinset x).card = 1 := by rwa [G.card_neighborFinset_eq_degree]
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hnb1
  have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp (by rw [hy_eq]; simp)
  have hyx : y ≠ x := (G.ne_of_adj hxy).symm
  let V' := {v : V // v ≠ x}
  let G' : SimpleGraph V' := G.induce {v : V | v ≠ x}
  have hG'conn : G'.Connected := connected_induce_ne_deg_one G hconn hcard x hdeg
  obtain ⟨R', hR'ind, hB'conn, hR'p⟩ :=
    lemma_divide G' hG'conn [⟨y, hyx⟩] (by simp) (by simp)
      (by intro i hi; simp at hi) (by intro i j hi hj hadj; simp at hi hj; subst hi; subst hj; exact absurd hadj (G'.loopless.irrefl _)) true
  have hyR' : (⟨y, hyx⟩ : V') ∈ R' := by simpa using (hR'p 0 (by simp)).mpr rfl
  by_cases hBeven : Even (R'ᶜ : Finset V').card
  · -- Subcase A2: `|B'|` is even; apply `lemma_basicsituation` to `G'` and set `w(x, y) = 2`!
    obtain ⟨w', hw'_prop, hw'_even⟩ := lemma_basicsituation G' R' ⟨hR'ind, hB'conn, hBeven⟩
    let wfn (u v : V) : ℕ :=
      if hu : u = x then 2
      else if hv : v = x then 2
      else w' s(⟨u, hu⟩, ⟨v, hv⟩)
    have hwfn_sym : ∀ u v, wfn u v = wfn v u := by
      intro u v; dsimp only [wfn]
      by_cases hu : u = x <;> by_cases hv : v = x
      · rw [dif_pos hu, dif_pos hv]
      · rw [dif_pos hu, dif_neg hv, dif_pos hu]
      · rw [dif_neg hu, dif_pos hv, dif_pos hv]
      · rw [dif_neg hu, dif_neg hv, dif_neg hv, dif_neg hu, Sym2.eq_swap]
    let w : Sym2 V → ℕ := sym2OfFn wfn hwfn_sym
    have hw_val : ∀ e ∈ G.edgeSet, w e = 1 ∨ w e = 2 ∨ w e = 3 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := G.mem_edgeSet.mp he
        change wfn u v = 1 ∨ wfn u v = 2 ∨ wfn u v = 3
        dsimp only [wfn]
        by_cases hu : u = x
        · rw [dif_pos hu]; exact Or.inr (Or.inl rfl)
        · by_cases hv : v = x
          · rw [dif_neg hu, dif_pos hv]; exact Or.inr (Or.inl rfl)
          · rw [dif_neg hu, dif_neg hv]; exact hw'_prop.1 s(⟨u, hu⟩, ⟨v, hv⟩) huv
    have hwDeg_x : wDeg G w x = 2 := by
      unfold wDeg; rw [hy_eq, Finset.sum_singleton]
      change wfn x y = 2; dsimp only [wfn]; rw [dif_pos rfl]
    have hwDeg_ne : ∀ (u : V'), wDeg G w u.1 = wDeg G' w' u + if u.1 = y then 2 else 0 := by
      intro u
      unfold wDeg
      have hsplit : G.neighborFinset u.1 =
          ((G.neighborFinset u.1).filter (· ≠ x)) ∪ ((G.neighborFinset u.1).filter (· = x)) := by
        ext z; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint ((G.neighborFinset u.1).filter (· ≠ x)) ((G.neighborFinset u.1).filter (· = x)) := by
        rw [Finset.disjoint_left]; intro z h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [hsplit, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_bij (fun z hz => ⟨z, (Finset.mem_filter.mp hz).2⟩) ?_ ?_ ?_ ?_
        · intro z hz; exact (G'.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hz).1)
        · intro z1 _ z2 _ h; exact congrArg Subtype.val h
        · intro b hb; exact ⟨b.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G'.mem_neighborFinset _ _).mp hb), b.2⟩, Subtype.ext rfl⟩
        · intro z hz
          have hzx : z ≠ x := (Finset.mem_filter.mp hz).2
          change wfn u.1 z = w' s(u, ⟨z, hzx⟩)
          dsimp only [wfn]; rw [dif_neg u.2, dif_neg hzx]
      · by_cases huy : u.1 = y
        · rw [if_pos huy]
          have hEq : (G.neighborFinset u.1).filter (· = x) = {x} := by
            ext z; simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨by subst h; rw [huy]; exact hxy.symm, h⟩⟩
          rw [hEq, Finset.sum_singleton]
          change wfn u.1 x = 2; dsimp only [wfn]; rw [dif_neg u.2, dif_pos rfl]
        · rw [if_neg huy]
          have hEq : (G.neighborFinset u.1).filter (· = x) = ∅ := by
            ext z; simp only [Finset.mem_filter, mem_neighborFinset, Finset.notMem_empty, iff_false]
            rintro ⟨hnb, hzx⟩
            rw [hzx] at hnb
            have : u.1 ∈ ({y} : Finset V) := hy_eq ▸ (G.mem_neighborFinset x u.1).mpr hnb.symm
            exact huy (Finset.mem_singleton.mp this)
          rw [hEq, Finset.sum_empty]
    -- `wDeg G' w' ⟨y, hyx⟩ ≥ 1` because `|V'| ≥ 2` and `G'` is connected
    have hwDeg_y_pos : 1 ≤ wDeg G' w' ⟨y, hyx⟩ := by
      have hcardV' : 2 ≤ Fintype.card V' := by
        have h1 : Fintype.card V' = Fintype.card V - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        omega
      obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V')
      have hne_y : ∃ z : V', z ≠ ⟨y, hyx⟩ := by
        by_cases ha : a = ⟨y, hyx⟩; exact ⟨b, fun e => hab (ha.trans e.symm)⟩; exact ⟨a, ha⟩
      obtain ⟨z, hz⟩ := hne_y
      obtain ⟨p⟩ := hG'conn.preconnected ⟨y, hyx⟩ z
      cases p with
      | nil => exact absurd rfl hz
      | @cons _ u _ hyu _ =>
        have hu_mem : u ∈ G'.neighborFinset ⟨y, hyx⟩ := (G'.mem_neighborFinset _ _).mpr hyu
        have hpos : 1 ≤ w' s(⟨y, hyx⟩, u) := by
          rcases hw'_prop.1 s(⟨y, hyx⟩, u) hyu with h1 | h2 | h3 <;> omega
        unfold wDeg
        exact hpos.trans (Finset.single_le_sum (f := fun t => w' s(⟨y, hyx⟩, t)) (fun _ _ => Nat.zero_le _) hu_mem)
    refine ⟨w, hw_val, fun u v huv => ?_⟩
    by_cases hux : u = x
    · subst hux
      have hvy : v = y := Finset.mem_singleton.mp (hy_eq ▸ (G.mem_neighborFinset u v).mpr huv)
      subst hvy
      rw [hwDeg_x, hwDeg_ne ⟨v, hyx⟩, if_pos rfl]; omega
    · by_cases hvx : v = x
      · subst hvx
        have huy : u = y := Finset.mem_singleton.mp (hy_eq ▸ (G.mem_neighborFinset v u).mpr huv.symm)
        subst huy
        rw [hwDeg_x, hwDeg_ne ⟨u, hyx⟩, if_pos rfl]; omega
      · rw [hwDeg_ne ⟨u, hux⟩, hwDeg_ne ⟨v, hvx⟩]
        by_cases huy : u = y
        · have hvy : v ≠ y := fun e => (G.ne_of_adj huv) (huy.trans e.symm)
          rw [if_pos huy, if_neg hvy, add_zero]
          have huR : (⟨u, hux⟩ : V') ∈ R' := by
            have : (⟨u, hux⟩ : V') = ⟨y, hyx⟩ := Subtype.ext huy; rwa [this]
          have hvR : (⟨v, hvx⟩ : V') ∉ R' := fun h => hR'ind ⟨u, hux⟩ huR ⟨v, hvx⟩ h huv
          obtain ⟨r1, hr1⟩ := (hw'_even ⟨u, hux⟩).mpr huR
          have hv_odd : ¬ Even (wDeg G' w' ⟨v, hvx⟩) := fun h => hvR ((hw'_even ⟨v, hvx⟩).mp h)
          rw [Nat.not_even_iff_odd] at hv_odd; obtain ⟨r2, hr2⟩ := hv_odd; omega
        · by_cases hvy : v = y
          · rw [if_neg huy, if_pos hvy, add_zero]
            have hvR : (⟨v, hvx⟩ : V') ∈ R' := by
              have : (⟨v, hvx⟩ : V') = ⟨y, hyx⟩ := Subtype.ext hvy; rwa [this]
            have huR : (⟨u, hux⟩ : V') ∉ R' := fun h => hR'ind ⟨v, hvx⟩ hvR ⟨u, hux⟩ h huv.symm
            obtain ⟨r1, hr1⟩ := (hw'_even ⟨v, hvx⟩).mpr hvR
            have hu_odd : ¬ Even (wDeg G' w' ⟨u, hux⟩) := fun h => huR ((hw'_even ⟨u, hux⟩).mp h)
            rw [Nat.not_even_iff_odd] at hu_odd; obtain ⟨r2, hr2⟩ := hu_odd; omega
          · rw [if_neg huy, if_neg hvy, add_zero, add_zero]
            exact hw'_prop.2 ⟨u, hux⟩ ⟨v, hvx⟩ huv
  · -- Subcase A1: `|B'|` is odd; lift `R'` to `V` (putting `x` in `B`) and apply `lemma_basicsituation`!
    let R : Finset V := Finset.univ.filter (fun v => ∃ h : v ≠ x, (⟨v, h⟩ : V') ∈ R')
    have hxR : x ∉ R := by simp [R]
    have hagree : ∀ v : V', v.1 ∈ R ↔ v ∈ R' := by
      intro v; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨v.2, h⟩⟩
    have hRind : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v := by
      intro u hu v hv huv
      obtain ⟨hux, hu'⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨hvx, hv'⟩ := (Finset.mem_filter.mp hv).2
      exact hR'ind ⟨u, hux⟩ hu' ⟨v, hvx⟩ hv' huv
    have hRconn : (bipGraph G R).Connected := by
      refine bipGraph_connected_of_map G' R' G R Subtype.val hB'conn
        (fun u1 u2 h => ⟨h.1, by rw [hagree u1, hagree u2]; exact h.2⟩) ?_
      intro w
      by_cases hwx : w = x
      · subst hwx
        have hyR : y ∈ R := (hagree ⟨y, hyx⟩).mpr hyR'
        exact ⟨⟨y, hyx⟩, Adj.reachable ⟨hxy, ⟨fun h => absurd h hxR, fun h => absurd hyR h⟩⟩⟩
      · exact ⟨⟨w, hwx⟩, Reachable.refl _⟩
    have hBeven' : Even (Rᶜ : Finset V).card := by
      rw [card_compl_lift_one x R' R hagree, if_neg hxR]
      rw [Nat.not_even_iff_odd] at hBeven
      obtain ⟨k, hk⟩ := hBeven
      exact ⟨k + 1, by omega⟩
    obtain ⟨w, hw, _⟩ := lemma_basicsituation G R ⟨hRind, hRconn, hBeven'⟩
    exact ⟨w, hw⟩

/-- Subcase B1d of Case B1: `deg x = deg y = 2`, `|B''|` odd, `zx, zy ∈ R''`. -/
lemma case_deg2_deg2_B1d {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y zx zy : V) (hxy : G.Adj x y) (hxzx : G.Adj x zx) (hyzy : G.Adj y zy)
    (hzx_x : zx ≠ x) (hzx_y : zx ≠ y) (hzy_x : zy ≠ x) (hzy_y : zy ≠ y)
    (hnb_x : G.neighborFinset x = {y, zx}) (hnb_y : G.neighborFinset y = {x, zy})
    (R'' : Finset {v : V // v ≠ x ∧ v ≠ y})
    (hR''ind : ∀ u ∈ R'', ∀ v ∈ R'', ¬ (G.induce {v : V | v ≠ x ∧ v ≠ y}).Adj u v)
    (hB''conn : (bipGraph (G.induce {v : V | v ≠ x ∧ v ≠ y}) R'').Connected)
    (hBodd : Odd (R''ᶜ : Finset {v : V // v ≠ x ∧ v ≠ y}).card)
    (hzxR'' : (⟨zx, ⟨hzx_x, hzx_y⟩⟩ : {v : V // v ≠ x ∧ v ≠ y}) ∈ R'')
    (hzyR'' : (⟨zy, ⟨hzy_x, hzy_y⟩⟩ : {v : V // v ≠ x ∧ v ≠ y}) ∈ R'') :
    ∃ w : Sym2 V → ℕ, IsProper123 G w := by
  classical
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  let V'' := {v : V // v ≠ x ∧ v ≠ y}
  let G'' : SimpleGraph V'' := G.induce {v : V | v ≠ x ∧ v ≠ y}
  let zxv : V'' := ⟨zx, ⟨hzx_x, hzx_y⟩⟩
  let zyv : V'' := ⟨zy, ⟨hzy_x, hzy_y⟩⟩
  let Gtilde : SimpleGraph (Option V'') := {
    Adj := fun a b => match a, b with
      | some u, some v => G''.Adj u v
      | none, some v => v = zxv
      | some u, none => u = zxv
      | none, none => False
    symm := ⟨fun a b h => by
      cases a <;> cases b <;> simp only at h ⊢
      · exact h
      · exact h
      · exact h.symm⟩
    loopless := ⟨fun a h => by cases a <;> simp only at h; exact G''.loopless.irrefl _ h⟩
  }
  let Rtilde : Finset (Option V'') := Finset.univ.filter (fun o => ∃ u ∈ R'', o = some u)
  have hRtilde_some : ∀ u : V'', some u ∈ Rtilde ↔ u ∈ R'' := by
    intro u; simp only [Rtilde, Finset.mem_filter, Finset.mem_univ, true_and, Option.some.injEq]
    exact ⟨fun ⟨v, hv, e⟩ => e ▸ hv, fun h => ⟨u, h, rfl⟩⟩
  have hRtilde_none : (none : Option V'') ∉ Rtilde := by simp [Rtilde]
  have hgood_t : GoodPartition Gtilde Rtilde := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb hab
      cases a with
      | none => exact hRtilde_none ha
      | some u =>
        cases b with
        | none => exact hRtilde_none hb
        | some v => exact hR''ind u ((hRtilde_some u).mp ha) v ((hRtilde_some v).mp hb) hab
    · refine bipGraph_connected_of_map G'' R'' Gtilde Rtilde Option.some hB''conn
        (fun u1 u2 h => ⟨h.1, by rw [hRtilde_some, hRtilde_some]; exact h.2⟩) ?_
      intro o
      cases o with
      | none =>
        exact ⟨zxv, Adj.reachable ⟨rfl, ⟨fun h => absurd h hRtilde_none,
          fun h => absurd ((hRtilde_some zxv).mpr hzxR'') h⟩⟩⟩
      | some u => exact ⟨u, Reachable.refl _⟩
    · have hcard_c : (Rtildeᶜ : Finset (Option V'')).card = (R''ᶜ : Finset V'').card + 1 := by
        have h1 : (Rtildeᶜ : Finset (Option V'')) = insert none ((R''ᶜ : Finset V'').image some) := by
          ext o; cases o <;> simp [hRtilde_none, hRtilde_some]
        rw [h1, Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (Option.some_injective _)]
      rw [hcard_c]
      obtain ⟨k, hk⟩ := hBodd; exact ⟨k + 1, by omega⟩
  obtain ⟨wt, hwt_prop, hwt_even⟩ := lemma_basicsituation Gtilde Rtilde hgood_t
  have hwt_none_deg : wDeg Gtilde wt none = wt s(none, some zxv) := by
    unfold wDeg
    have hnb : Gtilde.neighborFinset none = {some zxv} := by ext o; cases o <;> simp [Gtilde]
    rw [hnb, Finset.sum_singleton]
  have hwt_none_odd : Odd (wt s(none, some zxv)) := by
    rw [← hwt_none_deg, ← Nat.not_even_iff_odd]
    intro h; exact hRtilde_none ((hwt_even none).mp h)
  let Szx : ℕ := ∑ u ∈ G''.neighborFinset zxv, wt s(some zxv, some u)
  have hwt_zx_eq : wDeg Gtilde wt (some zxv) = Szx + wt s(none, some zxv) := by
    unfold wDeg
    have hnb : Gtilde.neighborFinset (some zxv) = insert none ((G''.neighborFinset zxv).image some) := by
      ext o; cases o <;> simp [Gtilde]
    rw [hnb, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h),
        Sym2.eq_swap, add_comm]
  have hSzx_odd : Odd Szx := by
    obtain ⟨r1, hr1⟩ := (hwt_even (some zxv)).mpr ((hRtilde_some zxv).mpr hzxR'')
    obtain ⟨r2, hr2⟩ := hwt_none_odd
    rw [hwt_zx_eq] at hr1
    rw [Nat.odd_iff]; omega
  let val_xy : ℕ := if Szx + 1 + (if zx = zy then 2 else 0) = 2 then 3 else 1
  let optLift (u : V) : Option V'' := if h : u ≠ x ∧ u ≠ y then some ⟨u, h⟩ else none
  let w (e : Sym2 V) : ℕ :=
    if e = s(x, y) then val_xy
    else if e = s(x, zx) then 1
    else if e = s(y, zy) then 2
    else wt (e.map optLift)
  have hw_xy : w s(x, y) = val_xy := by simp [w]
  have hw_xzx : w s(x, zx) = 1 := by simp [w, hzx_y, hxy_ne]
  have hw_yzy : w s(y, zy) = 2 := by simp [w, hzy_x, hxy_ne.symm]
  have hw_V'' : ∀ (u z : V''), w s(u.1, z.1) = wt s(some u, some z) := by
    intro u z
    dsimp only [w]
    rw [if_neg (by simp [u.2.1, u.2.2, z.2.1, z.2.2]),
        if_neg (by simp [u.2.1, z.2.1]),
        if_neg (by simp [u.2.2, z.2.2])]
    simp [optLift, u.2, z.2]
  have hw_val : ∀ e ∈ G.edgeSet, w e = 1 ∨ w e = 2 ∨ w e = 3 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp he
      by_cases h1 : s(u, v) = s(x, y)
      · rw [h1, hw_xy]; dsimp only [val_xy]; split_ifs <;> simp
      · by_cases h2 : s(u, v) = s(x, zx)
        · rw [h2, hw_xzx]; exact Or.inl rfl
        · by_cases h3 : s(u, v) = s(y, zy)
          · rw [h3, hw_yzy]; exact Or.inr (Or.inl rfl)
          · have hux : u ≠ x := by
              intro e; subst e
              have hm : v ∈ ({y, zx} : Finset V) := hnb_x ▸ (G.mem_neighborFinset u v).mpr huv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl; exact h1 rfl; exact h2 rfl
            have huy : u ≠ y := by
              intro e; subst e
              have hm : v ∈ ({x, zy} : Finset V) := hnb_y ▸ (G.mem_neighborFinset u v).mpr huv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl; exact h1 Sym2.eq_swap; exact h3 rfl
            have hvx : v ≠ x := by
              intro e; subst e
              have hm : u ∈ ({y, zx} : Finset V) := hnb_x ▸ (G.mem_neighborFinset v u).mpr huv.symm
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl; exact h1 Sym2.eq_swap; exact h2 Sym2.eq_swap
            have hvy : v ≠ y := by
              intro e; subst e
              have hm : u ∈ ({x, zy} : Finset V) := hnb_y ▸ (G.mem_neighborFinset v u).mpr huv.symm
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl; exact h1 rfl; exact h3 Sym2.eq_swap
            rw [hw_V'' ⟨u, ⟨hux, huy⟩⟩ ⟨v, ⟨hvx, hvy⟩⟩]
            exact hwt_prop.1 s(some ⟨u, ⟨hux, huy⟩⟩, some ⟨v, ⟨hvx, hvy⟩⟩) huv
  have hwDeg_x : wDeg G w x = val_xy + 1 := by
    unfold wDeg; rw [hnb_x, Finset.sum_pair hzx_y.symm, hw_xy, hw_xzx]
  have hwDeg_y : wDeg G w y = val_xy + 2 := by
    unfold wDeg; rw [hnb_y, Finset.sum_pair hzy_x.symm, Sym2.eq_swap, hw_xy, hw_yzy]
  have hwDeg_V'' : ∀ (u : V''), wDeg G w u.1 =
      (∑ z ∈ G''.neighborFinset u, wt s(some u, some z)) +
      (if u.1 = zx then 1 else 0) + (if u.1 = zy then 2 else 0) := by
    intro u
    unfold wDeg
    have hnb_split : G.neighborFinset u.1 =
        ((G.neighborFinset u.1).filter (fun z => z ≠ x ∧ z ≠ y)) ∪
        ((G.neighborFinset u.1).filter (· = x)) ∪
        ((G.neighborFinset u.1).filter (· = y)) := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        by_cases hzx' : z = x; exact Or.inl (Or.inr ⟨h, hzx'⟩)
        by_cases hzy' : z = y; exact Or.inr ⟨h, hzy'⟩
        exact Or.inl (Or.inl ⟨h, hzx', hzy'⟩)
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint ((G.neighborFinset u.1).filter (fun z => z ≠ x ∧ z ≠ y))
        ((G.neighborFinset u.1).filter (· = x)) := by
      rw [Finset.disjoint_left]; intro z h1 h2; exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2
    have hd2 : Disjoint (((G.neighborFinset u.1).filter (fun z => z ≠ x ∧ z ≠ y)) ∪
        ((G.neighborFinset u.1).filter (· = x))) ((G.neighborFinset u.1).filter (· = y)) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      have hzy1 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h1a | h1b
      · exact (Finset.mem_filter.mp h1a).2.2 hzy1
      · exact hxy_ne ((Finset.mem_filter.mp h1b).2.symm.trans hzy1)
    rw [hnb_split, Finset.sum_union hd2, Finset.sum_union hd1]
    congr 1
    · congr 1
      · refine Finset.sum_bij (fun z hz => ⟨z, (Finset.mem_filter.mp hz).2⟩) ?_ ?_ ?_ ?_
        · intro z hz; exact (G''.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hz).1)
        · intro z1 _ z2 _ h; exact congrArg Subtype.val h
        · intro b hb; exact ⟨b.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G''.mem_neighborFinset _ _).mp hb), b.2⟩, Subtype.ext rfl⟩
        · intro z hz; exact hw_V'' u ⟨z, (Finset.mem_filter.mp hz).2⟩
      · by_cases hux : u.1 = zx
        · rw [if_pos hux]
          have hEq : (G.neighborFinset u.1).filter (· = x) = {x} := by
            ext z; simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨by rw [h, hux]; exact hxzx.symm, h⟩⟩
          rw [hEq, Finset.sum_singleton, hux, Sym2.eq_swap, hw_xzx]
        · rw [if_neg hux]
          have hEq : (G.neighborFinset u.1).filter (· = x) = ∅ := by
            ext z; simp only [Finset.mem_filter, mem_neighborFinset, Finset.notMem_empty, iff_false]
            rintro ⟨hnb, hzx'⟩
            rw [hzx'] at hnb
            have hm : u.1 ∈ ({y, zx} : Finset V) := hnb_x ▸ (G.mem_neighborFinset x u.1).mpr hnb.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2; exact u.2.2 h1; exact hux h2
          rw [hEq, Finset.sum_empty]
    · by_cases huy : u.1 = zy
      · rw [if_pos huy]
        have hEq : (G.neighborFinset u.1).filter (· = y) = {y} := by
          ext z; simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨by rw [h, huy]; exact hyzy.symm, h⟩⟩
        rw [hEq, Finset.sum_singleton, huy, Sym2.eq_swap, hw_yzy]
      · rw [if_neg huy]
        have hEq : (G.neighborFinset u.1).filter (· = y) = ∅ := by
          ext z; simp only [Finset.mem_filter, mem_neighborFinset, Finset.notMem_empty, iff_false]
          rintro ⟨hnb, hzy'⟩
          rw [hzy'] at hnb
          have hm : u.1 ∈ ({x, zy} : Finset V) := hnb_y ▸ (G.mem_neighborFinset y u.1).mpr hnb.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2; exact u.2.1 h1; exact huy h2
        rw [hEq, Finset.sum_empty]
  have hwt_ne_zx : ∀ (u : V''), u ≠ zxv → wDeg Gtilde wt (some u) = ∑ z ∈ G''.neighborFinset u, wt s(some u, some z) := by
    intro u hu; unfold wDeg
    have hnb : Gtilde.neighborFinset (some u) = (G''.neighborFinset u).image some := by
      ext o; cases o <;> simp [Gtilde, hu]
    rw [hnb, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  have hwDeg_even_V'' : ∀ (u : V''), Even (wDeg G w u.1) ↔ u ∈ R'' := by
    intro u
    rw [hwDeg_V'' u]
    by_cases huzx : u = zxv
    · subst huzx
      simp only [zxv, ↓reduceIte, hzxR'', iff_true]
      obtain ⟨r, hr⟩ := hSzx_odd
      change Even (Szx + 1 + if zx = zy then 2 else 0)
      split_ifs <;> [exact ⟨r + 2, by omega⟩; exact ⟨r + 1, by omega⟩]
    · have hne1 : u.1 ≠ zx := fun e => huzx (Subtype.ext e)
      rw [if_neg hne1, add_zero, ← hwt_ne_zx u huzx]
      have hiff := hwt_even (some u)
      rw [hRtilde_some] at hiff
      split_ifs
      · rw [← hiff]; exact ⟨fun ⟨k, hk⟩ => ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ => ⟨k + 1, by omega⟩⟩
      · rw [add_zero]; exact hiff
  have hwDeg_x_even : Even (wDeg G w x) := by
    rw [hwDeg_x]; dsimp only [val_xy]
    by_cases hc : Szx + 1 + (if zx = zy then 2 else 0) = 2
    · rw [if_pos hc]; exact ⟨2, by omega⟩
    · rw [if_neg hc]; exact ⟨1, by omega⟩
  have hwDeg_y_odd : Odd (wDeg G w y) := by
    rw [hwDeg_y]; dsimp only [val_xy]
    by_cases hc : Szx + 1 + (if zx = zy then 2 else 0) = 2
    · rw [if_pos hc]; exact ⟨2, by omega⟩
    · rw [if_neg hc]; exact ⟨1, by omega⟩
  have hwDeg_zx_ne_x : wDeg G w x ≠ wDeg G w zx := by
    have hzx_eq_deg : wDeg G w zx = Szx + 1 + if zx = zy then 2 else 0 := by
      have h := hwDeg_V'' zxv; dsimp only [zxv] at h; rw [if_pos rfl] at h; exact h
    rw [hwDeg_x, hzx_eq_deg]; dsimp only [val_xy]; split_ifs <;> omega
  refine ⟨w, hw_val, fun u v huv => ?_⟩
  by_cases hux : u = x
  · subst hux
    have hm : v ∈ ({y, zx} : Finset V) := hnb_x ▸ (G.mem_neighborFinset u v).mpr huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · obtain ⟨r1, hr1⟩ := hwDeg_x_even; obtain ⟨r2, hr2⟩ := hwDeg_y_odd; omega
    · exact hwDeg_zx_ne_x
  · by_cases hvx : v = x
    · subst hvx
      have hm : u ∈ ({y, zx} : Finset V) := hnb_x ▸ (G.mem_neighborFinset v u).mpr huv.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · obtain ⟨r1, hr1⟩ := hwDeg_x_even; obtain ⟨r2, hr2⟩ := hwDeg_y_odd; omega
      · exact hwDeg_zx_ne_x.symm
    · by_cases huy : u = y
      · subst huy
        have hm : v ∈ ({x, zy} : Finset V) := hnb_y ▸ (G.mem_neighborFinset u v).mpr huv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | hvzy
        · exact absurd rfl hvx
        · rw [hvzy]
          have hv_ev : Even (wDeg G w zy) := (hwDeg_even_V'' zyv).mpr hzyR''
          obtain ⟨r1, hr1⟩ := hwDeg_y_odd; obtain ⟨r2, hr2⟩ := hv_ev; omega
      · by_cases hvy : v = y
        · subst hvy
          have hm : u ∈ ({x, zy} : Finset V) := hnb_y ▸ (G.mem_neighborFinset v u).mpr huv.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | huzy
          · exact absurd rfl hux
          · rw [huzy]
            have hu_ev : Even (wDeg G w zy) := (hwDeg_even_V'' zyv).mpr hzyR''
            obtain ⟨r1, hr1⟩ := hwDeg_y_odd; obtain ⟨r2, hr2⟩ := hu_ev; omega
        · let uv : V'' := ⟨u, ⟨hux, huy⟩⟩
          let vv : V'' := ⟨v, ⟨hvx, hvy⟩⟩
          by_cases huR : uv ∈ R''
          · have hvR : vv ∉ R'' := fun h => hR''ind uv huR vv h huv
            obtain ⟨r1, hr1⟩ := (hwDeg_even_V'' uv).mpr huR
            have hv_odd : Odd (wDeg G w v) := Nat.not_even_iff_odd.mp fun h => hvR ((hwDeg_even_V'' vv).mp h)
            obtain ⟨r2, hr2⟩ := hv_odd
            dsimp only [uv] at hr1; omega
          · by_cases hvR : vv ∈ R''
            · obtain ⟨r1, hr1⟩ := (hwDeg_even_V'' vv).mpr hvR
              have hu_odd : Odd (wDeg G w u) := Nat.not_even_iff_odd.mp fun h => huR ((hwDeg_even_V'' uv).mp h)
              obtain ⟨r2, hr2⟩ := hu_odd
              dsimp only [vv] at hr1; omega
            · have hu_nezx : u ≠ zx := fun e => huR (by have : uv = zxv := Subtype.ext e; rwa [this])
              have hu_nezy : u ≠ zy := fun e => huR (by have : uv = zyv := Subtype.ext e; rwa [this])
              have hv_nezx : v ≠ zx := fun e => hvR (by have : vv = zxv := Subtype.ext e; rwa [this])
              have hv_nezy : v ≠ zy := fun e => hvR (by have : vv = zyv := Subtype.ext e; rwa [this])
              have hu_eq : wDeg G w u = wDeg Gtilde wt (some uv) := by
                rw [hwDeg_V'' uv, if_neg hu_nezx, if_neg hu_nezy, add_zero, add_zero,
                    hwt_ne_zx uv (fun e => hu_nezx (congrArg Subtype.val e))]
              have hv_eq : wDeg G w v = wDeg Gtilde wt (some vv) := by
                rw [hwDeg_V'' vv, if_neg hv_nezx, if_neg hv_nezy, add_zero, add_zero,
                    hwt_ne_zx vv (fun e => hv_nezx (congrArg Subtype.val e))]
              rw [hu_eq, hv_eq]
              exact hwt_prop.2 (some uv) (some vv) huv

/-- Case B1: `deg x = deg y = 2`, `G.Adj x y`, `G[V \ {x, y}]` connected. -/
lemma case_deg2_deg2 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (hxy : G.Adj x y)
    (hG''conn : (G.induce {v : V | v ≠ x ∧ v ≠ y}).Connected)
    (hdx : G.degree x = 2) (hdy : G.degree y = 2) :
    ∃ w : Sym2 V → ℕ, IsProper123 G w := by
  classical
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hcard_x : ((G.neighborFinset x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x y).mpr hxy), G.card_neighborFinset_eq_degree, hdx]
  obtain ⟨zx, hzx_eq⟩ := Finset.card_eq_one.mp hcard_x
  have hcard_y : ((G.neighborFinset y).erase x).card = 1 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset y x).mpr hxy.symm), G.card_neighborFinset_eq_degree, hdy]
  obtain ⟨zy, hzy_eq⟩ := Finset.card_eq_one.mp hcard_y
  have hzx_mem : zx ∈ (G.neighborFinset x).erase y := by rw [hzx_eq]; simp
  have hzy_mem : zy ∈ (G.neighborFinset y).erase x := by rw [hzy_eq]; simp
  have hzx_y : zx ≠ y := (Finset.mem_erase.mp hzx_mem).1
  have hxzx : G.Adj x zx := (G.mem_neighborFinset x zx).mp (Finset.mem_erase.mp hzx_mem).2
  have hzx_x : zx ≠ x := (G.ne_of_adj hxzx).symm
  have hzy_x : zy ≠ x := (Finset.mem_erase.mp hzy_mem).1
  have hyzy : G.Adj y zy := (G.mem_neighborFinset y zy).mp (Finset.mem_erase.mp hzy_mem).2
  have hzy_y : zy ≠ y := (G.ne_of_adj hyzy).symm
  have hnb_x : G.neighborFinset x = {y, zx} := by
    ext u
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hu
      by_cases huy : u = y; exact Or.inl huy
      exact Or.inr (Finset.mem_singleton.mp (hzx_eq ▸ Finset.mem_erase.mpr ⟨huy, hu⟩))
    · rintro (rfl | rfl)
      · exact (G.mem_neighborFinset _ _).mpr hxy
      · exact (G.mem_neighborFinset _ _).mpr hxzx
  have hnb_y : G.neighborFinset y = {x, zy} := by
    ext u
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hu
      by_cases hux : u = x; exact Or.inl hux
      exact Or.inr (Finset.mem_singleton.mp (hzy_eq ▸ Finset.mem_erase.mpr ⟨hux, hu⟩))
    · rintro (rfl | rfl)
      · exact (G.mem_neighborFinset _ _).mpr hxy.symm
      · exact (G.mem_neighborFinset _ _).mpr hyzy
  let V'' := {v : V // v ≠ x ∧ v ≠ y}
  let G'' : SimpleGraph V'' := G.induce {v : V | v ≠ x ∧ v ≠ y}
  let zxv : V'' := ⟨zx, ⟨hzx_x, hzx_y⟩⟩
  let zyv : V'' := ⟨zy, ⟨hzy_x, hzy_y⟩⟩
  obtain ⟨R'', hR''ind, hB''conn, hR''p⟩ :=
    lemma_divide G'' hG''conn [zxv] (by simp) (by simp)
      (by intro i hi; simp at hi) (by intro i j hi hj hadj; simp at hi hj; subst hi; subst hj; exact absurd hadj (G''.loopless.irrefl _)) true
  have hzxR'' : zxv ∈ R'' := by simpa using (hR''p 0 (by simp)).mpr rfl
  let R0 : Finset V := Finset.univ.filter (fun v => ∃ h : v ≠ x ∧ v ≠ y, (⟨v, h⟩ : V'') ∈ R'')
  have hR0_agree : ∀ v : V'', v.1 ∈ R0 ↔ v ∈ R'' := by
    intro v; simp only [R0, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨v.2, h⟩⟩
  have hxR0 : x ∉ R0 := by simp [R0]
  have hyR0 : y ∉ R0 := by simp [R0]
  have hzxR0 : zx ∈ R0 := (hR0_agree zxv).mpr hzxR''
  by_cases hBeven : Even (R''ᶜ : Finset V'').card
  · by_cases hzyR : zy ∈ R0
    · -- B1a: `|B''|` even, `zy ∈ R0` → put `x, y ∈ B`, apply `lemma_basicsituation`
      have hRind : ∀ u ∈ R0, ∀ v ∈ R0, ¬ G.Adj u v := by
        intro u hu v hv huv
        obtain ⟨hu', huR⟩ := (Finset.mem_filter.mp hu).2
        obtain ⟨hv', hvR⟩ := (Finset.mem_filter.mp hv).2
        exact hR''ind ⟨u, hu'⟩ huR ⟨v, hv'⟩ hvR huv
      have hRconn : (bipGraph G R0).Connected := by
        refine bipGraph_connected_of_map G'' R'' G R0 Subtype.val hB''conn
          (fun u1 u2 h => ⟨h.1, by rw [hR0_agree, hR0_agree]; exact h.2⟩) ?_
        intro w
        by_cases hwx : w = x
        · subst hwx
          exact ⟨zxv, Adj.reachable ⟨hxzx, ⟨fun h => absurd h hxR0, fun h => absurd hzxR0 h⟩⟩⟩
        · by_cases hwy : w = y
          · subst hwy
            exact ⟨zyv, Adj.reachable ⟨hyzy, ⟨fun h => absurd h hyR0, fun h => absurd hzyR h⟩⟩⟩
          · exact ⟨⟨w, ⟨hwx, hwy⟩⟩, Reachable.refl _⟩
      have hBeven' : Even (R0ᶜ : Finset V).card := by
        rw [card_compl_lift_two x y hxy_ne R'' R0 hR0_agree, if_neg hxR0, if_neg hyR0]
        obtain ⟨k, hk⟩ := hBeven; exact ⟨k + 1, by omega⟩
      obtain ⟨w, hw, _⟩ := lemma_basicsituation G R0 ⟨hRind, hRconn, hBeven'⟩
      exact ⟨w, hw⟩
    · -- B1b: `|B''|` even, `zy ∉ R0` → put `y ∈ R`, `v0 := x`, apply `lemma_remainingvertex`
      let R : Finset V := insert y R0
      have hxR : x ∉ R := by simp [R, hxy_ne, hxR0]
      have hyR : y ∈ R := Finset.mem_insert_self y R0
      have hR_agree : ∀ v : V'', v.1 ∈ R ↔ v ∈ R'' := by
        intro v; simp only [R, Finset.mem_insert, v.2.2, false_or]; exact hR0_agree v
      let V1 := {v : V // v ≠ x}
      let G1 := G.induce {v : V | v ≠ x}
      let R1 : Finset V1 := Finset.univ.filter (fun v => v.1 ∈ R)
      have hgood1 : GoodPartition G1 R1 := by
        refine ⟨?_, ?_, ?_⟩
        · intro u hu v hv huv
          have huR : u.1 ∈ R := (Finset.mem_filter.mp hu).2
          have hvR : v.1 ∈ R := (Finset.mem_filter.mp hv).2
          rcases Finset.mem_insert.mp huR with huy | huR0
          · rcases Finset.mem_insert.mp hvR with hvy | hvR0
            · have h1 : G.Adj u.1 v.1 := huv
              rw [huy, hvy] at h1; exact G.loopless.irrefl y h1
            · have hv_nb : v.1 ∈ ({x, zy} : Finset V) := hnb_y ▸ (G.mem_neighborFinset y v.1).mpr (huy ▸ huv)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv_nb
              rcases hv_nb with h1 | h2
              · exact v.2 h1
              · exact hzyR (h2 ▸ hvR0)
          · rcases Finset.mem_insert.mp hvR with hvy | hvR0
            · have hu_nb : u.1 ∈ ({x, zy} : Finset V) := hnb_y ▸ (G.mem_neighborFinset y u.1).mpr (hvy ▸ huv.symm)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu_nb
              rcases hu_nb with h1 | h2
              · exact u.2 h1
              · exact hzyR (h2 ▸ huR0)
            · obtain ⟨hu', hu''⟩ := (Finset.mem_filter.mp huR0).2
              obtain ⟨hv', hv''⟩ := (Finset.mem_filter.mp hvR0).2
              exact hR''ind ⟨u.1, hu'⟩ hu'' ⟨v.1, hv'⟩ hv'' huv
        · refine bipGraph_connected_of_map G'' R'' G1 R1 (fun u => ⟨u.1, u.2.1⟩) hB''conn
            (fun u1 u2 h => ⟨h.1, by simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and, hR_agree]; exact h.2⟩) ?_
          intro w
          by_cases hwy : w.1 = y
          · refine ⟨zyv, Adj.reachable ⟨by change G.Adj w.1 zy; rwa [hwy], ?_⟩⟩
            simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and, hwy, hyR, true_iff, zyv]
            simp [R, hzy_y, hzyR]
          · exact ⟨⟨w.1, ⟨w.2, hwy⟩⟩, Reachable.refl _⟩
        · have hEq : (R1ᶜ : Finset V1).card = (R''ᶜ : Finset V'').card + if y ∈ R then 0 else 1 :=
            card_compl_lift_sub x y hxy_ne R'' R hR_agree
          rw [hEq, if_pos hyR, add_zero]; exact hBeven
      have hNR : (G.neighborFinset x).filter (· ∈ R) = {y, zx} := by
        rw [hnb_x]; ext u
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl; exact hyR; exact Finset.mem_insert_of_mem hzxR0⟩⟩
      have hcard_NR : ((G.neighborFinset x).filter (· ∈ R)).card = 2 := by
        rw [hNR, Finset.card_pair hzx_y.symm]
      exact lemma_remainingvertex G x R hxR hgood1 (by omega) (Or.inl ⟨1, by omega⟩)
  · rw [Nat.not_even_iff_odd] at hBeven
    by_cases hzyR : zy ∈ R0
    · exact case_deg2_deg2_B1d G x y zx zy hxy hxzx hyzy hzx_x hzx_y hzy_x hzy_y hnb_x hnb_y
        R'' hR''ind hB''conn hBeven hzxR'' ((hR0_agree zyv).mp hzyR)
    · -- B1c: `|B''|` odd, `zy ∉ R0` → put `y ∈ R`, `x ∈ B`, apply `lemma_basicsituation`
      let R : Finset V := insert y R0
      have hxR : x ∉ R := by simp [R, hxy_ne, hxR0]
      have hyR : y ∈ R := Finset.mem_insert_self y R0
      have hR_agree : ∀ v : V'', v.1 ∈ R ↔ v ∈ R'' := by
        intro v; simp only [R, Finset.mem_insert, v.2.2, false_or]; exact hR0_agree v
      have hRind : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v := by
        intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | hu0
        · rcases Finset.mem_insert.mp hv with rfl | hv0
          · exact G.loopless.irrefl _ huv
          · have hm : v ∈ ({x, zy} : Finset V) := hnb_y ▸ (G.mem_neighborFinset u v).mpr huv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl; exact hxR0 hv0; exact hzyR hv0
        · rcases Finset.mem_insert.mp hv with rfl | hv0
          · have hm : u ∈ ({x, zy} : Finset V) := hnb_y ▸ (G.mem_neighborFinset v u).mpr huv.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl; exact hxR0 hu0; exact hzyR hu0
          · obtain ⟨hu', hu''⟩ := (Finset.mem_filter.mp hu0).2
            obtain ⟨hv', hv''⟩ := (Finset.mem_filter.mp hv0).2
            exact hR''ind ⟨u, hu'⟩ hu'' ⟨v, hv'⟩ hv'' huv
      have hRconn : (bipGraph G R).Connected := by
        refine bipGraph_connected_of_map G'' R'' G R Subtype.val hB''conn
          (fun u1 u2 h => ⟨h.1, by rw [hR_agree, hR_agree]; exact h.2⟩) ?_
        intro w
        by_cases hwx : w = x
        · subst hwx
          have hzxR : zx ∈ R := Finset.mem_insert_of_mem hzxR0
          exact ⟨zxv, Adj.reachable ⟨hxzx, ⟨fun h => absurd h hxR, fun h => absurd hzxR h⟩⟩⟩
        · by_cases hwy : w = y
          · subst hwy
            have hzy_notR : zy ∉ R := by simp [R, hzy_y, hzyR]
            exact ⟨zyv, Adj.reachable ⟨hyzy, ⟨fun _ => hzy_notR, fun _ => hyR⟩⟩⟩
          · exact ⟨⟨w, ⟨hwx, hwy⟩⟩, Reachable.refl _⟩
      have hBeven' : Even (Rᶜ : Finset V).card := by
        rw [card_compl_lift_two x y hxy_ne R'' R hR_agree, if_neg hxR, if_pos hyR]
        obtain ⟨k, hk⟩ := hBeven; exact ⟨k + 1, by omega⟩
      obtain ⟨w, hw, _⟩ := lemma_basicsituation G R ⟨hRind, hRconn, hBeven'⟩
      exact ⟨w, hw⟩

/-- Subcase O5: `|B''|` odd, `deg_R(x) = deg_R(y) = 1` with joint neighbor `q ∈ R0`, and `zx ∈ N(x) ∩ B0`. -/
lemma case_O5 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y q zx : V) (hxy : G.Adj x y)
    (R'' : Finset {v : V // v ≠ x ∧ v ≠ y})
    (hR''ind : ∀ u ∈ R'', ∀ v ∈ R'', ¬ (G.induce {v : V | v ≠ x ∧ v ≠ y}).Adj u v)
    (hB''conn : (bipGraph (G.induce {v : V | v ≠ x ∧ v ≠ y}) R'').Connected)
    (hBodd : Odd (R''ᶜ : Finset {v : V // v ≠ x ∧ v ≠ y}).card)
    (R0 : Finset V) (hR0_agree : ∀ v : {v : V // v ≠ x ∧ v ≠ y}, v.1 ∈ R0 ↔ v ∈ R'')
    (hxR0 : x ∉ R0) (hyR0 : y ∉ R0)
    (hqR0 : q ∈ R0) (hNRx : (G.neighborFinset x).filter (· ∈ R0) = {q})
    (hNRy : (G.neighborFinset y).filter (· ∈ R0) = {q})
    (hzx_ne : zx ≠ x ∧ zx ≠ y) (hxzx : G.Adj x zx) (hzx_notR : zx ∉ R0) :
    ∃ w : Sym2 V → ℕ, IsProper123 G w := by
  classical
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hxq : G.Adj x q := (G.mem_neighborFinset x q).mp (Finset.mem_filter.mp (by rw [hNRx]; simp)).1
  have hyq : G.Adj y q := (G.mem_neighborFinset y q).mp (Finset.mem_filter.mp (by rw [hNRy]; simp)).1
  have hqx : q ≠ x := (G.ne_of_adj hxq).symm
  have hqy : q ≠ y := (G.ne_of_adj hyq).symm
  have hzxq : zx ≠ q := fun e => hzx_notR (e ▸ hqR0)
  let V'' := {v : V // v ≠ x ∧ v ≠ y}
  let G'' := G.induce {v : V | v ≠ x ∧ v ≠ y}
  -- Auxiliary graph `Gtilde` on `Option V`: delete `{x, y}` and `{x, q}`, add `{none, y}`
  let Gtilde : SimpleGraph (Option V) := {
    Adj := fun a b => match a, b with
      | some u, some v => G.Adj u v ∧ s(u, v) ≠ s(x, y) ∧ s(u, v) ≠ s(x, q)
      | none, some v => v = y
      | some u, none => u = y
      | none, none => False
    symm := ⟨fun a b h => by
      cases a <;> cases b <;> simp only at h ⊢
      · exact h
      · exact h
      · exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2.1, by rw [Sym2.eq_swap]; exact h.2.2⟩⟩
    loopless := ⟨fun a h => by cases a <;> simp only at h; exact G.loopless.irrefl _ h.1⟩
  }
  let RG : Finset V := insert x R0
  let Rtilde : Finset (Option V) := insert none (RG.image some)
  have hRt_none : (none : Option V) ∈ Rtilde := Finset.mem_insert_self _ _
  have hRt_some : ∀ v : V, some v ∈ Rtilde ↔ v ∈ RG := by intro v; simp [Rtilde]
  have hyRG : y ∉ RG := by simp [RG, hxy_ne.symm, hyR0]
  have hgood_t : GoodPartition Gtilde Rtilde := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb hab
      cases a with
      | none =>
        cases b with
        | none => exact hab
        | some v =>
          have hvy : v = y := hab
          rw [hvy] at hb; exact hyRG ((hRt_some y).mp hb)
      | some u =>
        cases b with
        | none =>
          have huy : u = y := hab
          rw [huy] at ha; exact hyRG ((hRt_some y).mp ha)
        | some v =>
          have huRG := (hRt_some u).mp ha
          have hvRG := (hRt_some v).mp hb
          rcases Finset.mem_insert.mp huRG with rfl | hu0
          · rcases Finset.mem_insert.mp hvRG with rfl | hv0
            · exact G.loopless.irrefl _ hab.1
            · have hvq : v = q := Finset.mem_singleton.mp
                (hNRx ▸ Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u v).mpr hab.1, hv0⟩)
              exact hab.2.2 (by rw [hvq])
          · rcases Finset.mem_insert.mp hvRG with rfl | hv0
            · have huq : u = q := Finset.mem_singleton.mp
                (hNRx ▸ Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr hab.1.symm, hu0⟩)
              exact hab.2.2 (by rw [huq, Sym2.eq_swap])
            · have hux : u ≠ x := fun e => hxR0 (e ▸ hu0)
              have huy : u ≠ y := fun e => hyR0 (e ▸ hu0)
              have hvx : v ≠ x := fun e => hxR0 (e ▸ hv0)
              have hvy : v ≠ y := fun e => hyR0 (e ▸ hv0)
              exact hR''ind ⟨u, ⟨hux, huy⟩⟩ ((hR0_agree ⟨u, ⟨hux, huy⟩⟩).mp hu0)
                ⟨v, ⟨hvx, hvy⟩⟩ ((hR0_agree ⟨v, ⟨hvx, hvy⟩⟩).mp hv0) hab.1
    · refine bipGraph_connected_of_map G'' R'' Gtilde Rtilde (fun u => some u.1) hB''conn
        (fun u1 u2 h => ⟨⟨h.1, by simp [u1.2.1, u2.2.1], by simp [u1.2.1, u2.2.1]⟩,
          by simp only [hRt_some, RG, Finset.mem_insert, u1.2.1, u2.2.1, false_or, hR0_agree]; exact h.2⟩) ?_
      intro o
      cases o with
      | none =>
        have h1 : (bipGraph Gtilde Rtilde).Adj none (some y) := ⟨rfl, by simp [hRt_none, hRt_some, hyRG]⟩
        have h2 : (bipGraph Gtilde Rtilde).Adj (some y) (some q) :=
          ⟨⟨hyq, by simp [hxy_ne.symm, hqx], by simp [hxy_ne.symm, hqx]⟩,
           by simp [hRt_some, hyRG, RG, hqR0]⟩
        exact ⟨⟨q, ⟨hqx, hqy⟩⟩, (Adj.reachable h1).trans (Adj.reachable h2)⟩
      | some v =>
        by_cases hvx : v = x
        · subst hvx
          have h1 : (bipGraph Gtilde Rtilde).Adj (some v) (some zx) :=
            ⟨⟨hxzx, by simp [hzx_ne.2, hxy_ne], by simp [hzxq, hqx.symm]⟩,
             by simp only [hRt_some, RG, Finset.mem_insert, true_or, true_iff, not_or]; exact ⟨hzx_ne.1, hzx_notR⟩⟩
          exact ⟨⟨zx, hzx_ne⟩, Adj.reachable h1⟩
        · by_cases hvy : v = y
          · subst hvy
            have h1 : (bipGraph Gtilde Rtilde).Adj (some v) (some q) :=
              ⟨⟨hyq, by simp [hxy_ne.symm, hqx], by simp [hxy_ne.symm, hqx]⟩,
               by simp [hRt_some, hyRG, RG, hqR0]⟩
            exact ⟨⟨q, ⟨hqx, hqy⟩⟩, Adj.reachable h1⟩
          · exact ⟨⟨v, ⟨hvx, hvy⟩⟩, Reachable.refl _⟩
    · have hcard_c : (Rtildeᶜ : Finset (Option V)).card = (RGᶜ : Finset V).card := by
        have hEq : (Rtildeᶜ : Finset (Option V)) = (RGᶜ : Finset V).image some := by
          ext o; cases o <;> simp [hRt_none, hRt_some]
        rw [hEq, Finset.card_image_of_injective _ (Option.some_injective _)]
      rw [hcard_c, card_compl_lift_two x y hxy_ne R'' RG (fun v => by simp [RG, v.2.1, hR0_agree]),
          if_pos (Finset.mem_insert_self x R0), if_neg hyRG]
      obtain ⟨k, hk⟩ := hBodd; exact ⟨k + 1, by omega⟩
  obtain ⟨wt, hwt_prop, hwt_even⟩ := lemma_basicsituation Gtilde Rtilde hgood_t
  have hwt_none : wt s(none, some y) = 2 := by
    have hdeg_none : wDeg Gtilde wt none = wt s(none, some y) := by
      unfold wDeg
      have hnb : Gtilde.neighborFinset none = {some y} := by ext o; cases o <;> simp [Gtilde]
      rw [hnb, Finset.sum_singleton]
    have hev : Even (wt s(none, some y)) := hdeg_none ▸ (hwt_even none).mpr hRt_none
    rcases hwt_prop.1 s(none, some y) rfl with h1 | h2 | h3
    · rw [h1] at hev; obtain ⟨r, hr⟩ := hev; omega
    · exact h2
    · rw [h3] at hev; obtain ⟨r, hr⟩ := hev; omega
  let mkW (a b c : ℕ) (e : Sym2 V) : ℕ :=
    if e = s(x, y) then a
    else if e = s(x, q) then b
    else if e = s(y, q) then c
    else wt (e.map some)
  let μ : ℕ := wt s(some y, some q)
  have hμ_val : μ = 1 ∨ μ = 2 ∨ μ = 3 :=
    hwt_prop.1 s(some y, some q) ⟨hyq, by simp [hxy_ne.symm, hqx], by simp [hxy_ne.symm, hqx]⟩
  have hmkW_deg_other : ∀ a b c v, v ≠ x → v ≠ y → v ≠ q → wDeg G (mkW a b c) v = wDeg Gtilde wt (some v) := by
    intro a b c v hvx hvy hvq
    unfold wDeg
    have hnb : Gtilde.neighborFinset (some v) = (G.neighborFinset v).image some := by
      ext o; cases o
      · simp [Gtilde, hvy]
      · rename_i u
        simp only [mem_neighborFinset, Finset.mem_image, Option.some.injEq, exists_eq_right, Gtilde]
        exact ⟨fun h => h.1, fun h => ⟨h, by simp [hvx, hvy], by simp [hvx, hvq]⟩⟩
    rw [hnb, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [mkW, hvx, hvy, hvq]
  have hmkW_deg_x : ∀ a b c, wDeg G (mkW a b c) x = wDeg Gtilde wt (some x) + a + b := by
    intro a b c
    unfold wDeg
    have hnb : G.neighborFinset x = insert y (insert q ((G.neighborFinset x).filter (fun u => u ≠ y ∧ u ≠ q))) := by
      ext u; simp only [Finset.mem_insert, Finset.mem_filter, mem_neighborFinset]
      constructor
      · intro h; by_cases h1 : u = y; exact Or.inl h1; by_cases h2 : u = q; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr ⟨h, h1, h2⟩)
      · rintro (rfl | rfl | ⟨h, _, _⟩); exact hxy; exact hxq; exact h
    have hnb_t : Gtilde.neighborFinset (some x) = ((G.neighborFinset x).filter (fun u => u ≠ y ∧ u ≠ q)).image some := by
      ext o; cases o
      · simp [Gtilde, hxy_ne]
      · rename_i u
        simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_filter, Option.some.injEq, exists_eq_right, Gtilde]
        exact ⟨fun ⟨h, h1, h2⟩ => ⟨h, fun e => h1 (by rw [e]), fun e => h2 (by rw [e])⟩,
               fun ⟨h, h1, h2⟩ => ⟨h, by simp [h1, hxy_ne], by simp [h2, hqx.symm]⟩⟩
    rw [hnb, Finset.sum_insert (by simp [hqy.symm]), Finset.sum_insert (by simp),
        hnb_t, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    have hrest : ∑ u ∈ (G.neighborFinset x).filter (fun u => u ≠ y ∧ u ≠ q), mkW a b c s(x, u) =
        ∑ u ∈ (G.neighborFinset x).filter (fun u => u ≠ y ∧ u ≠ q), wt s(some x, some u) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have ⟨_, huy, huq⟩ := Finset.mem_filter.mp hu
      simp [mkW, huy, huq, hxy_ne, hqx.symm]
    have h1 : mkW a b c s(x, y) = a := by simp [mkW]
    have h2 : mkW a b c s(x, q) = b := by simp [mkW, hqy, hxy_ne]
    rw [h1, h2, hrest]; omega
  have hmkW_deg_y : ∀ a b c, wDeg G (mkW a b c) y + 2 + μ = wDeg Gtilde wt (some y) + a + c := by
    intro a b c
    unfold wDeg
    have hnb : G.neighborFinset y = insert x (insert q ((G.neighborFinset y).filter (fun u => u ≠ x ∧ u ≠ q))) := by
      ext u; simp only [Finset.mem_insert, Finset.mem_filter, mem_neighborFinset]
      constructor
      · intro h; by_cases h1 : u = x; exact Or.inl h1; by_cases h2 : u = q; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr ⟨h, h1, h2⟩)
      · rintro (rfl | rfl | ⟨h, _, _⟩); exact hxy.symm; exact hyq; exact h
    have hnb_t : Gtilde.neighborFinset (some y) =
        insert none (insert (some q) (((G.neighborFinset y).filter (fun u => u ≠ x ∧ u ≠ q)).image some)) := by
      ext o; cases o
      · simp [Gtilde]
      · rename_i u
        simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Option.some.injEq, reduceCtorEq, false_or, exists_eq_right, Gtilde]
        constructor
        · intro ⟨h, h1, _⟩
          by_cases hq : u = q; exact Or.inl hq
          exact Or.inr ⟨h, fun e => h1 (by rw [e, Sym2.eq_swap]), hq⟩
        · rintro (rfl | ⟨h, h1, _⟩)
          · exact ⟨hyq, by simp [hxy_ne.symm, hqx], by simp [hxy_ne.symm, hqx]⟩
          · exact ⟨h, by simp [h1, hxy_ne.symm], by simp [h1, hxy_ne.symm]⟩
    rw [hnb, Finset.sum_insert (by simp [hqx.symm]), Finset.sum_insert (by simp),
        hnb_t, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    have hrest : ∑ u ∈ (G.neighborFinset y).filter (fun u => u ≠ x ∧ u ≠ q), mkW a b c s(y, u) =
        ∑ u ∈ (G.neighborFinset y).filter (fun u => u ≠ x ∧ u ≠ q), wt s(some y, some u) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have ⟨_, hux, huq⟩ := Finset.mem_filter.mp hu
      simp [mkW, hux, huq, hxy_ne.symm, hqy.symm]
    have h1 : mkW a b c s(y, x) = a := by simp [mkW, Sym2.eq_swap]
    have h2 : mkW a b c s(y, q) = c := by simp [mkW, hxy_ne.symm, hqx]
    have hnone_eq : wt s(some y, none) = 2 := by rw [Sym2.eq_swap]; exact hwt_none
    rw [h1, h2, hrest, hnone_eq]; dsimp only [μ]; omega
  have hmkW_deg_q : ∀ a b c, wDeg G (mkW a b c) q + μ = wDeg Gtilde wt (some q) + b + c := by
    intro a b c
    unfold wDeg
    have hnb : G.neighborFinset q = insert x (insert y ((G.neighborFinset q).filter (fun u => u ≠ x ∧ u ≠ y))) := by
      ext u; simp only [Finset.mem_insert, Finset.mem_filter, mem_neighborFinset]
      constructor
      · intro h; by_cases h1 : u = x; exact Or.inl h1; by_cases h2 : u = y; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr ⟨h, h1, h2⟩)
      · rintro (rfl | rfl | ⟨h, _, _⟩); exact hxq.symm; exact hyq.symm; exact h
    have hnb_t : Gtilde.neighborFinset (some q) =
        insert (some y) (((G.neighborFinset q).filter (fun u => u ≠ x ∧ u ≠ y)).image some) := by
      ext o; cases o
      · simp [Gtilde, hqy]
      · rename_i u
        simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Option.some.injEq, exists_eq_right, Gtilde]
        constructor
        · intro ⟨h, _, h2⟩
          by_cases hy1 : u = y; exact Or.inl hy1
          exact Or.inr ⟨h, fun e => h2 (by rw [e, Sym2.eq_swap]), hy1⟩
        · rintro (rfl | ⟨h, h1, _⟩)
          · exact ⟨hyq.symm, by simp [hqx, hxy_ne.symm], by simp [hqx, hxy_ne.symm]⟩
          · exact ⟨h, by simp [hqx, hqy], by simp [hqx, h1]⟩
    rw [hnb, Finset.sum_insert (by simp [hxy_ne]), Finset.sum_insert (by simp),
        hnb_t, Finset.sum_insert (by simp),
        Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    have hrest : ∑ u ∈ (G.neighborFinset q).filter (fun u => u ≠ x ∧ u ≠ y), mkW a b c s(q, u) =
        ∑ u ∈ (G.neighborFinset q).filter (fun u => u ≠ x ∧ u ≠ y), wt s(some q, some u) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have ⟨_, hux, huy⟩ := Finset.mem_filter.mp hu
      simp [mkW, hux, huy, hqx, hqy]
    have h1 : mkW a b c s(q, x) = b := by simp [mkW, hqx, hqy]
    have h2 : mkW a b c s(q, y) = c := by simp [mkW, hqx, hxy_ne.symm]
    have hμsym : wt s(some q, some y) = μ := by dsimp only [μ]; rw [Sym2.eq_swap]
    rw [h1, h2, hrest, hμsym]; omega
  have hvalid : ∀ a b c : ℕ,
      (a = 1 ∨ a = 2 ∨ a = 3) → (b = 1 ∨ b = 2 ∨ b = 3) → (c = 1 ∨ c = 2 ∨ c = 3) →
      a + c = 2 + μ → b + c = 2 + μ → Even (a + b) →
      wDeg Gtilde wt (some x) + a + b ≠ wDeg Gtilde wt (some q) + 2 →
      IsProper123 G (mkW a b c) := by
    intro a b c ha hb hc hac hbc hab_ev hne_xq
    have hw_val : ∀ e ∈ G.edgeSet, mkW a b c e = 1 ∨ mkW a b c e = 2 ∨ mkW a b c e = 3 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := G.mem_edgeSet.mp he
        dsimp only [mkW]
        split_ifs with h1 h2 h3
        · exact ha
        · exact hb
        · exact hc
        · exact hwt_prop.1 s(some u, some v) ⟨huv, h1, h2⟩
    have hdeg_y : wDeg G (mkW a b c) y = wDeg Gtilde wt (some y) := by have := hmkW_deg_y a b c; omega
    have hdeg_q : wDeg G (mkW a b c) q = wDeg Gtilde wt (some q) + 2 := by have := hmkW_deg_q a b c; omega
    have hdeg_x : wDeg G (mkW a b c) x = wDeg Gtilde wt (some x) + a + b := hmkW_deg_x a b c
    have hev_iff : ∀ v : V, Even (wDeg G (mkW a b c) v) ↔ v ∈ RG := by
      intro v
      by_cases hvx : v = x
      · subst hvx; rw [hdeg_x]; simp only [RG, Finset.mem_insert, true_or, iff_true]
        obtain ⟨r1, hr1⟩ := (hwt_even (some v)).mpr ((hRt_some v).mpr (Finset.mem_insert_self _ _))
        obtain ⟨r2, hr2⟩ := hab_ev; exact ⟨r1 + r2, by omega⟩
      · by_cases hvy : v = y
        · subst hvy; rw [hdeg_y, hwt_even (some v), hRt_some]
        · by_cases hvq : v = q
          · subst hvq; rw [hdeg_q]; simp only [RG, Finset.mem_insert, hqR0, or_true, iff_true]
            obtain ⟨r1, hr1⟩ := (hwt_even (some v)).mpr ((hRt_some v).mpr (Finset.mem_insert_of_mem hqR0))
            exact ⟨r1 + 1, by omega⟩
          · rw [hmkW_deg_other a b c v hvx hvy hvq, hwt_even (some v), hRt_some]
    refine ⟨hw_val, fun u v huv => ?_⟩
    by_cases huRG : u ∈ RG
    · by_cases hvRG : v ∈ RG
      · rcases Finset.mem_insert.mp huRG with rfl | hu0
        · rcases Finset.mem_insert.mp hvRG with rfl | hv0
          · exact absurd huv (G.loopless.irrefl _)
          · have hvq : v = q := Finset.mem_singleton.mp
              (hNRx ▸ Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hv0⟩)
            subst hvq; rw [hdeg_x, hdeg_q]; exact hne_xq
        · rcases Finset.mem_insert.mp hvRG with rfl | hv0
          · have huq : u = q := Finset.mem_singleton.mp
              (hNRx ▸ Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr huv.symm, hu0⟩)
            subst huq; rw [hdeg_x, hdeg_q]; exact hne_xq.symm
          · have hux : u ≠ x := fun e => hxR0 (e ▸ hu0); have huy : u ≠ y := fun e => hyR0 (e ▸ hu0)
            have hvx : v ≠ x := fun e => hxR0 (e ▸ hv0); have hvy : v ≠ y := fun e => hyR0 (e ▸ hv0)
            exact absurd huv (hR''ind ⟨u, ⟨hux, huy⟩⟩ ((hR0_agree _).mp hu0) ⟨v, ⟨hvx, hvy⟩⟩ ((hR0_agree _).mp hv0))
      · obtain ⟨r1, hr1⟩ := (hev_iff u).mpr huRG
        have hv_odd : Odd (wDeg G (mkW a b c) v) := Nat.not_even_iff_odd.mp fun h => hvRG ((hev_iff v).mp h)
        obtain ⟨r2, hr2⟩ := hv_odd; omega
    · by_cases hvRG : v ∈ RG
      · obtain ⟨r1, hr1⟩ := (hev_iff v).mpr hvRG
        have hu_odd : Odd (wDeg G (mkW a b c) u) := Nat.not_even_iff_odd.mp fun h => huRG ((hev_iff u).mp h)
        obtain ⟨r2, hr2⟩ := hu_odd; omega
      · have hux : u ≠ x := fun e => huRG (e ▸ Finset.mem_insert_self _ _)
        have hvx : v ≠ x := fun e => hvRG (e ▸ Finset.mem_insert_self _ _)
        have huq : u ≠ q := fun e => huRG (e ▸ Finset.mem_insert_of_mem hqR0)
        have hvq : v ≠ q := fun e => hvRG (e ▸ Finset.mem_insert_of_mem hqR0)
        have hu_eq : wDeg G (mkW a b c) u = wDeg Gtilde wt (some u) := by
          by_cases huy : u = y; subst huy; exact hdeg_y; exact hmkW_deg_other a b c u hux huy huq
        have hv_eq : wDeg G (mkW a b c) v = wDeg Gtilde wt (some v) := by
          by_cases hvy : v = y; subst hvy; exact hdeg_y; exact hmkW_deg_other a b c v hvx hvy hvq
        rw [hu_eq, hv_eq]
        exact hwt_prop.2 (some u) (some v) ⟨huv, by simp [hux, hvx], by simp [hux, hvx]⟩
  by_cases hconf : wDeg Gtilde wt (some x) + 2 + 2 = wDeg Gtilde wt (some q) + 2
  · rcases hμ_val with hμ1 | hμ2 | hμ3
    · exact ⟨mkW 1 1 2, hvalid 1 1 2 (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl))
        (by omega) (by omega) ⟨1, by omega⟩ (by omega)⟩
    · exact ⟨mkW 1 1 3, hvalid 1 1 3 (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inr rfl))
        (by omega) (by omega) ⟨1, by omega⟩ (by omega)⟩
    · exact ⟨mkW 3 3 2, hvalid 3 3 2 (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
        (by omega) (by omega) ⟨3, by omega⟩ (by omega)⟩
  · exact ⟨mkW 2 2 μ, hvalid 2 2 μ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) hμ_val
      (by omega) (by omega) ⟨2, by omega⟩ hconf⟩

/-- Subcase E6: `|B''|` even, `deg_R(x) = 0`, `deg_B(y) = 0`, `Odd (G.degree y)`. -/
lemma case_E6 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (hxy : G.Adj x y) (hdy_ge2 : 2 ≤ G.degree y) (hdy_odd : Odd (G.degree y))
    (R'' : Finset {v : V // v ≠ x ∧ v ≠ y})
    (hR''ind : ∀ u ∈ R'', ∀ v ∈ R'', ¬ (G.induce {v : V | v ≠ x ∧ v ≠ y}).Adj u v)
    (hB''conn : (bipGraph (G.induce {v : V | v ≠ x ∧ v ≠ y}) R'').Connected)
    (hBeven : Even (R''ᶜ : Finset {v : V // v ≠ x ∧ v ≠ y}).card)
    (R0 : Finset V) (hR0_agree : ∀ v : {v : V // v ≠ x ∧ v ≠ y}, v.1 ∈ R0 ↔ v ∈ R'')
    (hxR0 : x ∉ R0) (hyR0 : y ∉ R0)
    (hNRx_empty : (G.neighborFinset x).filter (· ∈ R0) = ∅)
    (hNBy_empty : (G.neighborFinset y).filter (fun u => u ≠ x ∧ u ∉ R0) = ∅) :
    ∃ w : Sym2 V → ℕ, IsProper123 G w := by
  classical
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hdy_ge3 : 3 ≤ G.degree y := by obtain ⟨k, hk⟩ := hdy_odd; omega
  have hny_sub : (G.neighborFinset y).erase x ⊆ R0 := by
    intro u hu
    have ⟨hux, hnb⟩ := Finset.mem_erase.mp hu
    by_contra huR
    have : u ∈ (G.neighborFinset y).filter (fun z => z ≠ x ∧ z ∉ R0) :=
      Finset.mem_filter.mpr ⟨hnb, hux, huR⟩
    rw [hNBy_empty] at this; exact Finset.notMem_empty u this
  have hny_card : 2 ≤ ((G.neighborFinset y).erase x).card := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset y x).mpr hxy.symm), G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨zy, hzy_m, zy2, hzy2_m, hzy_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset y).erase x).card)
  have hzyR : zy ∈ R0 := hny_sub hzy_m
  have hzy2R : zy2 ∈ R0 := hny_sub hzy2_m
  have hzy_x : zy ≠ x := (Finset.mem_erase.mp hzy_m).1
  have hyzy : G.Adj y zy := (G.mem_neighborFinset y zy).mp (Finset.mem_erase.mp hzy_m).2
  have hzy_y : zy ≠ y := (G.ne_of_adj hyzy).symm
  have hzy2_x : zy2 ≠ x := (Finset.mem_erase.mp hzy2_m).1
  have hyzy2 : G.Adj y zy2 := (G.mem_neighborFinset y zy2).mp (Finset.mem_erase.mp hzy2_m).2
  have hzy2_y : zy2 ≠ y := (G.ne_of_adj hyzy2).symm
  have hnot_xzy : ¬ G.Adj x zy := by
    intro h
    have hm : zy ∈ (G.neighborFinset x).filter (· ∈ R0) :=
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x zy).mpr h, hzyR⟩
    rw [hNRx_empty] at hm; exact Finset.notMem_empty zy hm
  let V'' := {v : V // v ≠ x ∧ v ≠ y}
  let G'' := G.induce {v : V | v ≠ x ∧ v ≠ y}
  -- Auxiliary graph `Gtilde` on `V`: remove `{x, y}` and `{y, zy}`, add `{x, zy}`!
  let Gtilde : SimpleGraph V := {
    Adj := fun u v =>
      (G.Adj u v ∧ s(u, v) ≠ s(x, y) ∧ s(u, v) ≠ s(y, zy)) ∨ s(u, v) = s(x, zy)
    symm := ⟨fun u v h => by
      rcases h with ⟨h1, h2, h3⟩ | h4
      · exact Or.inl ⟨h1.symm, by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩
      · exact Or.inr (by rwa [Sym2.eq_swap])⟩
    loopless := ⟨fun u h => by
      rcases h with ⟨h1, _, _⟩ | h4
      · exact G.loopless.irrefl u h1
      · rcases Sym2.eq_iff.mp h4 with ⟨rfl, h2⟩ | ⟨h1, rfl⟩
        · exact hzy_x h2.symm
        · exact hzy_x h1.symm⟩
  }
  have hgood_t : GoodPartition Gtilde R0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu v hv hab
      have hux : u ≠ x := fun e => hxR0 (e ▸ hu); have huy : u ≠ y := fun e => hyR0 (e ▸ hu)
      have hvx : v ≠ x := fun e => hxR0 (e ▸ hv); have hvy : v ≠ y := fun e => hyR0 (e ▸ hv)
      rcases hab with ⟨h1, _, _⟩ | h4
      · exact hR''ind ⟨u, ⟨hux, huy⟩⟩ ((hR0_agree _).mp hu) ⟨v, ⟨hvx, hvy⟩⟩ ((hR0_agree _).mp hv) h1
      · rcases Sym2.eq_iff.mp h4 with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hxR0 hu
        · exact hxR0 hv
    · refine bipGraph_connected_of_map G'' R'' Gtilde R0 Subtype.val hB''conn
        (fun u1 u2 h => ⟨Or.inl ⟨h.1, by simp [u1.2.1, u2.2.1], by simp [u1.2.2, u2.2.2]⟩,
          by rw [hR0_agree, hR0_agree]; exact h.2⟩) ?_
      intro w
      by_cases hwx : w = x
      · subst hwx
        exact ⟨⟨zy, ⟨hzy_x, hzy_y⟩⟩, Adj.reachable ⟨Or.inr rfl, ⟨fun h => absurd h hxR0, fun h => absurd hzyR h⟩⟩⟩
      · by_cases hwy : w = y
        · subst hwy
          exact ⟨⟨zy2, ⟨hzy2_x, hzy2_y⟩⟩, Adj.reachable ⟨Or.inl ⟨hyzy2,
            by simp [hxy_ne.symm, hzy2_x], by simp [hzy_ne.symm, hzy2_y]⟩,
            ⟨fun h => absurd h hyR0, fun h => absurd hzy2R h⟩⟩⟩
        · exact ⟨⟨w, ⟨hwx, hwy⟩⟩, Reachable.refl _⟩
    · rw [card_compl_lift_two x y hxy_ne R'' R0 hR0_agree, if_neg hxR0, if_neg hyR0]
      obtain ⟨k, hk⟩ := hBeven; exact ⟨k + 1, by omega⟩
  obtain ⟨wt, hwt_prop, hwt_even⟩ := lemma_basicsituation Gtilde R0 hgood_t
  have hy_odd_t : Odd (wDeg Gtilde wt y) := Nat.not_even_iff_odd.mp fun h => hyR0 ((hwt_even y).mp h)
  have hex_q : ∃ q ∈ Gtilde.neighborFinset y, Odd (wt s(y, q)) := by
    by_contra hall
    push Not at hall
    have hev_sum : Even (∑ u ∈ Gtilde.neighborFinset y, wt s(y, u)) := by
      have hmod : (∑ u ∈ Gtilde.neighborFinset y, wt s(y, u)) % 2 = 0 := by
        rw [Finset.sum_nat_mod]
        have h0 : ∀ u ∈ Gtilde.neighborFinset y, wt s(y, u) % 2 = 0 := by
          intro u hu
          have hev := Nat.not_odd_iff_even.mp (hall u hu)
          obtain ⟨r, hr⟩ := hev; omega
        rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]; rfl
      exact Nat.even_iff.mpr hmod
    obtain ⟨r1, hr1⟩ := hy_odd_t; obtain ⟨r2, hr2⟩ := hev_sum; unfold wDeg at hr1; omega
  obtain ⟨q, hq_nbt, hq_odd⟩ := hex_q
  have hq_adjt : Gtilde.Adj y q := (Gtilde.mem_neighborFinset y q).mp hq_nbt
  have hq_prop : G.Adj y q ∧ q ≠ x ∧ q ≠ zy := by
    rcases hq_adjt with ⟨h1, h2, h3⟩ | h4
    · exact ⟨h1, fun e => h2 (by rw [e, Sym2.eq_swap]), fun e => h3 (by rw [e])⟩
    · rcases Sym2.eq_iff.mp h4 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 hxy_ne.symm
      · exact absurd h1 hzy_y.symm
  have hqR0 : q ∈ R0 := hny_sub (Finset.mem_erase.mpr ⟨hq_prop.2.1, (G.mem_neighborFinset y q).mpr hq_prop.1⟩)
  have hqy : q ≠ y := (G.ne_of_adj hq_prop.1).symm
  have hq_val : wt s(y, q) = 1 ∨ wt s(y, q) = 3 := by
    rcases hwt_prop.1 s(y, q) hq_adjt with h1 | h2 | h3
    · exact Or.inl h1
    · obtain ⟨r, hr⟩ := hq_odd; omega
    · exact Or.inr h3
  let μ : ℕ := wt s(x, zy)
  have hμ_val : μ = 1 ∨ μ = 2 ∨ μ = 3 := hwt_prop.1 s(x, zy) (Or.inr rfl)
  let mkW (c : ℕ) (e : Sym2 V) : ℕ :=
    if e = s(x, y) then μ
    else if e = s(y, zy) then μ
    else if e = s(y, q) then c
    else wt e
  have hmkW_other : ∀ c v, v ≠ x → v ≠ y → v ≠ zy → v ≠ q → wDeg G (mkW c) v = wDeg Gtilde wt v := by
    intro c v hvx hvy hvzy hvq
    unfold wDeg
    have hnb : G.neighborFinset v = Gtilde.neighborFinset v := by
      ext u; simp only [mem_neighborFinset, Gtilde]
      constructor
      · intro h; exact Or.inl ⟨h, by simp [hvx, hvy], by simp [hvy, hvzy]⟩
      · rintro (⟨h, _, _⟩ | h4); exact h
        rcases Sym2.eq_iff.mp h4 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hvx
        · exact absurd h1 hvzy
    rw [hnb]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [mkW, hvx, hvy, hvzy, hvq]
  have hmkW_x : ∀ c, wDeg G (mkW c) x = wDeg Gtilde wt x := by
    intro c; unfold wDeg
    have hnb1 : G.neighborFinset x = insert y ((G.neighborFinset x).erase y) :=
      (Finset.insert_erase ((G.mem_neighborFinset x y).mpr hxy)).symm
    have hnb2 : Gtilde.neighborFinset x = insert zy ((G.neighborFinset x).erase y) := by
      ext u; simp only [Finset.mem_insert, Finset.mem_erase, mem_neighborFinset, Gtilde]
      constructor
      · rintro (⟨h1, h2, _⟩ | h4)
        · exact Or.inr ⟨fun e => h2 (by rw [e]), h1⟩
        · rcases Sym2.eq_iff.mp h4 with ⟨_, rfl⟩ | ⟨h1, _⟩
          · exact Or.inl rfl
          · exact absurd h1 hzy_x.symm
      · rintro (rfl | ⟨huy, h1⟩)
        · exact Or.inr rfl
        · exact Or.inl ⟨h1, by simp [huy, hxy_ne], by simp [huy, hxy_ne]⟩
    have hzy_not : zy ∉ (G.neighborFinset x).erase y := by
      intro h; exact hnot_xzy ((G.mem_neighborFinset x zy).mp (Finset.mem_erase.mp h).2)
    rw [hnb1, Finset.sum_insert (Finset.notMem_erase _ _), hnb2, Finset.sum_insert hzy_not]
    have h1 : mkW c s(x, y) = μ := by simp [mkW]
    rw [h1]; congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    have huy := (Finset.mem_erase.mp hu).1
    simp [mkW, huy, hxy_ne]
  have hmkW_zy : ∀ c, wDeg G (mkW c) zy = wDeg Gtilde wt zy := by
    intro c; unfold wDeg
    have hnb1 : G.neighborFinset zy = insert y ((G.neighborFinset zy).erase y) :=
      (Finset.insert_erase ((G.mem_neighborFinset zy y).mpr hyzy.symm)).symm
    have hnb2 : Gtilde.neighborFinset zy = insert x ((G.neighborFinset zy).erase y) := by
      ext u; simp only [Finset.mem_insert, Finset.mem_erase, mem_neighborFinset, Gtilde]
      constructor
      · rintro (⟨h1, _, h3⟩ | h4)
        · exact Or.inr ⟨fun e => h3 (by rw [e, Sym2.eq_swap]), h1⟩
        · rcases Sym2.eq_iff.mp h4 with ⟨h1, _⟩ | ⟨_, rfl⟩
          · exact absurd h1 hzy_x
          · exact Or.inl rfl
      · rintro (rfl | ⟨huy, h1⟩)
        · exact Or.inr Sym2.eq_swap
        · exact Or.inl ⟨h1, by simp [hzy_x, hzy_y], by simp [huy, hzy_y]⟩
    have hx_not : x ∉ (G.neighborFinset zy).erase y := by
      intro h; exact hnot_xzy ((G.mem_neighborFinset zy x).mp (Finset.mem_erase.mp h).2).symm
    rw [hnb1, Finset.sum_insert (Finset.notMem_erase _ _), hnb2, Finset.sum_insert hx_not]
    have h1 : mkW c s(zy, y) = μ := by simp [mkW, hzy_x, hxy_ne.symm]
    have h2 : wt s(zy, x) = μ := by dsimp only [μ]; rw [Sym2.eq_swap]
    rw [h1, h2]; congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    have huy := (Finset.mem_erase.mp hu).1
    simp [mkW, huy, hzy_x, hzy_y]
  have hmkW_q : ∀ c, wDeg G (mkW c) q + wt s(y, q) = wDeg Gtilde wt q + c := by
    intro c; unfold wDeg
    have hnb : G.neighborFinset q = Gtilde.neighborFinset q := by
      ext u; simp only [mem_neighborFinset, Gtilde]
      have h1 := hq_prop.2.1; have h2 := hq_prop.2.2
      constructor
      · intro h; exact Or.inl ⟨h, by simp [h1, hqy], by simp [h2, hqy]⟩
      · rintro (⟨h, _, _⟩ | h4); exact h
        rcases Sym2.eq_iff.mp h4 with ⟨ha, _⟩ | ⟨ha, _⟩
        · exact absurd ha h1
        · exact absurd ha h2
    rw [hnb]
    have hy_mem : y ∈ Gtilde.neighborFinset q := (Gtilde.mem_neighborFinset q y).mpr hq_adjt.symm
    rw [← Finset.insert_erase hy_mem, Finset.sum_insert (Finset.notMem_erase _ _), Finset.sum_insert (Finset.notMem_erase _ _)]
    have h1 : mkW c s(q, y) = c := by
      have h1a := hq_prop.2.1; have h2a := hq_prop.2.2
      simp [mkW, h1a, h2a, hxy_ne.symm, hqy]
    have hrest : ∑ u ∈ (Gtilde.neighborFinset q).erase y, mkW c s(q, u) =
        ∑ u ∈ (Gtilde.neighborFinset q).erase y, wt s(q, u) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have huy := (Finset.mem_erase.mp hu).1
      have h1a := hq_prop.2.1; have h2a := hq_prop.2.2
      simp [mkW, huy, h1a, h2a, hqy]
    have hsym : wt s(q, y) = wt s(y, q) := by rw [Sym2.eq_swap]
    rw [h1, hrest, hsym]; omega
  have hmkW_y : ∀ c, wDeg G (mkW c) y + wt s(y, q) = wDeg Gtilde wt y + 2 * μ + c := by
    intro c; unfold wDeg
    have hnb1 : G.neighborFinset y = insert x (insert zy (insert q ((Gtilde.neighborFinset y).erase q))) := by
      ext u; simp only [Finset.mem_insert, Finset.mem_erase, mem_neighborFinset, Gtilde]
      constructor
      · intro h
        by_cases h1 : u = x; exact Or.inl h1
        by_cases h2 : u = zy; exact Or.inr (Or.inl h2)
        by_cases h3 : u = q; exact Or.inr (Or.inr (Or.inl h3))
        exact Or.inr (Or.inr (Or.inr ⟨h3, Or.inl ⟨h, by simp [h1, hxy_ne.symm], by simp [h2, hzy_y.symm]⟩⟩))
      · rintro (rfl | rfl | rfl | ⟨_, h⟩)
        · exact hxy.symm
        · exact hyzy
        · exact hq_prop.1
        · rcases h with ⟨h1, _, _⟩ | h4
          · exact h1
          · rcases Sym2.eq_iff.mp h4 with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1 hxy_ne.symm
            · exact absurd h1 hzy_y.symm
    have hnb2 : Gtilde.neighborFinset y = insert q ((Gtilde.neighborFinset y).erase q) :=
      (Finset.insert_erase hq_nbt).symm
    have hx_not : x ∉ Gtilde.neighborFinset y := by
      intro h; rcases (Gtilde.mem_neighborFinset y x).mp h with ⟨_, h2, _⟩ | h4
      · exact h2 Sym2.eq_swap
      · rcases Sym2.eq_iff.mp h4 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hxy_ne.symm h1
        · exact hzy_y.symm h1
    have hzy_not : zy ∉ Gtilde.neighborFinset y := by
      intro h; rcases (Gtilde.mem_neighborFinset y zy).mp h with ⟨_, _, h3⟩ | h4
      · exact h3 rfl
      · rcases Sym2.eq_iff.mp h4 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hxy_ne.symm h1
        · exact hzy_y.symm h1
    have hsum_t : ∑ u ∈ Gtilde.neighborFinset y, wt s(y, u) =
        wt s(y, q) + ∑ u ∈ (Gtilde.neighborFinset y).erase q, wt s(y, u) := by
      conv_lhs => rw [hnb2]
      exact Finset.sum_insert (Finset.notMem_erase _ _)
    rw [hnb1, Finset.sum_insert (by simp [hzy_x.symm, hq_prop.2.1.symm, hx_not]),
        Finset.sum_insert (by simp [hq_prop.2.2.symm, hzy_not]),
        Finset.sum_insert (Finset.notMem_erase _ _), hsum_t]
    have h1 : mkW c s(y, x) = μ := by simp [mkW, Sym2.eq_swap]
    have h2 : mkW c s(y, zy) = μ := by simp [mkW, hxy_ne.symm, hzy_x]
    have h3 : mkW c s(y, q) = c := by
      have h1a := hq_prop.2.1; have h2a := hq_prop.2.2
      simp [mkW, h1a, h2a, hxy_ne.symm, hzy_y.symm]
    have hrest : ∑ u ∈ (Gtilde.neighborFinset y).erase q, mkW c s(y, u) =
        ∑ u ∈ (Gtilde.neighborFinset y).erase q, wt s(y, u) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have huq := (Finset.mem_erase.mp hu).1
      have hut := (Finset.mem_erase.mp hu).2
      have hux : u ≠ x := fun e => hx_not (e ▸ hut)
      have huzy : u ≠ zy := fun e => hzy_not (e ▸ hut)
      simp [mkW, hux, huzy, huq, hxy_ne.symm, hzy_y.symm, hqy.symm]
    rw [h1, h2, h3, hrest]; omega
  let c : ℕ := if wDeg Gtilde wt y + 2 * μ = wDeg Gtilde wt x then 4 - wt s(y, q) else wt s(y, q)
  have hc_odd : c = 1 ∨ c = 3 := by
    dsimp only [c]; split_ifs <;> rcases hq_val with h | h <;> omega
  have hne_xy : wDeg G (mkW c) y ≠ wDeg G (mkW c) x := by
    have h1 := hmkW_y c; have h2 := hmkW_x c
    by_cases heq : wDeg Gtilde wt y + 2 * μ = wDeg Gtilde wt x
    · have hc : c = 4 - wt s(y, q) := if_pos heq
      rcases hq_val with h | h <;> omega
    · have hc : c = wt s(y, q) := if_neg heq
      rcases hq_val with h | h <;> omega
  have hev_iff : ∀ v : V, Even (wDeg G (mkW c) v) ↔ v ∈ R0 := by
    intro v
    by_cases hvx : v = x
    · subst hvx; rw [hmkW_x c, hwt_even]
    · by_cases hvy : v = y
      · subst hvy; have h1 := hmkW_y c
        simp only [hyR0, iff_false]
        intro ⟨r, hr⟩; obtain ⟨r1, hr1⟩ := hy_odd_t
        rcases hq_val with h | h <;> rcases hc_odd with hc1 | hc1 <;> omega
      · by_cases hvzy : v = zy
        · subst hvzy; rw [hmkW_zy c, hwt_even]
        · by_cases hvq : v = q
          · subst hvq; have h1 := hmkW_q c
            simp only [hqR0, iff_true]
            obtain ⟨r1, hr1⟩ := (hwt_even v).mpr hqR0
            rcases hq_val with h | h <;> rcases hc_odd with hc1 | hc1 <;> [exact ⟨r1, by omega⟩; exact ⟨r1 + 1, by omega⟩; exact ⟨r1 - 1, by omega⟩; exact ⟨r1, by omega⟩]
          · rw [hmkW_other c v hvx hvy hvzy hvq, hwt_even]
  refine ⟨mkW c, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp he
      dsimp only [mkW]
      split_ifs with h1 h2 h3
      · exact hμ_val
      · exact hμ_val
      · rcases hc_odd with hc1 | hc1; exact Or.inl hc1; exact Or.inr (Or.inr hc1)
      · exact hwt_prop.1 s(u, v) (Or.inl ⟨huv, h1, h2⟩)
  · intro u v huv
    by_cases huR : u ∈ R0
    · by_cases hvR : v ∈ R0
      · have hux : u ≠ x := fun e => hxR0 (e ▸ huR); have huy : u ≠ y := fun e => hyR0 (e ▸ huR)
        have hvx : v ≠ x := fun e => hxR0 (e ▸ hvR); have hvy : v ≠ y := fun e => hyR0 (e ▸ hvR)
        exact absurd huv (hR''ind ⟨u, ⟨hux, huy⟩⟩ ((hR0_agree _).mp huR) ⟨v, ⟨hvx, hvy⟩⟩ ((hR0_agree _).mp hvR))
      · obtain ⟨r1, hr1⟩ := (hev_iff u).mpr huR
        have hv_odd := Nat.not_even_iff_odd.mp fun h => hvR ((hev_iff v).mp h)
        obtain ⟨r2, hr2⟩ := hv_odd; omega
    · by_cases hvR : v ∈ R0
      · obtain ⟨r1, hr1⟩ := (hev_iff v).mpr hvR
        have hu_odd := Nat.not_even_iff_odd.mp fun h => huR ((hev_iff u).mp h)
        obtain ⟨r2, hr2⟩ := hu_odd; omega
      · have huzy : u ≠ zy := fun e => huR (e ▸ hzyR)
        have hvzy : v ≠ zy := fun e => hvR (e ▸ hzyR)
        have huq : u ≠ q := fun e => huR (e ▸ hqR0)
        have hvq : v ≠ q := fun e => hvR (e ▸ hqR0)
        by_cases huy : u = y
        · subst huy
          have hvx : v = x := by
            by_contra hvx
            have hm : v ∈ (G.neighborFinset u).filter (fun z => z ≠ x ∧ z ∉ R0) :=
              Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hvx, hvR⟩
            rw [hNBy_empty] at hm; exact Finset.notMem_empty v hm
          subst hvx; exact hne_xy
        · by_cases hvy : v = y
          · subst hvy
            have hux : u = x := by
              by_contra hux
              have hm : u ∈ (G.neighborFinset v).filter (fun z => z ≠ x ∧ z ∉ R0) :=
                Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr huv.symm, hux, huR⟩
              rw [hNBy_empty] at hm; exact Finset.notMem_empty u hm
            subst hux; exact hne_xy.symm
          · have hu_eq : wDeg G (mkW c) u = wDeg Gtilde wt u := by
              by_cases hux : u = x; subst hux; exact hmkW_x c; exact hmkW_other c u hux huy huzy huq
            have hv_eq : wDeg G (mkW c) v = wDeg Gtilde wt v := by
              by_cases hvx : v = x; subst hvx; exact hmkW_x c; exact hmkW_other c v hvx hvy hvzy hvq
            rw [hu_eq, hv_eq]
            exact hwt_prop.2 u v (Or.inl ⟨huv, by simp [huy, hvy], by simp [huy, hvy]⟩)

/-- Helper for Case B2: build `GoodPartition (G.induce {v | v ≠ v0}) R1` when `{v0, w} = {x, y}`
and `R` extends `R''`. -/
lemma mk_good_sub_B2 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (hxy_ne : x ≠ y)
    (R'' : Finset {v : V // v ≠ x ∧ v ≠ y})
    (hB''conn : (bipGraph (G.induce {v : V | v ≠ x ∧ v ≠ y}) R'').Connected)
    (v0 w : V) (hv0w : (v0 = x ∧ w = y) ∨ (v0 = y ∧ w = x))
    (R : Finset V)
    (hRag : ∀ v : {v : V // v ≠ x ∧ v ≠ y}, v.1 ∈ R ↔ v ∈ R'')
    (hRind_sub : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v)
    (hw_conn : ∃ u : {v : V // v ≠ x ∧ v ≠ y}, G.Adj w u.1 ∧ (w ∈ R ↔ u.1 ∉ R))
    (hpar_sub : Even ((R''ᶜ : Finset {v : V // v ≠ x ∧ v ≠ y}).card + if w ∈ R then 0 else 1)) :
    GoodPartition (G.induce {v : V | v ≠ v0})
      (Finset.univ.filter (fun v : {u : V // u ≠ v0} => v.1 ∈ R)) := by
  classical
  have hne : v0 ≠ w := by rcases hv0w with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy_ne; exact hxy_ne.symm
  let V'' := {v : V // v ≠ x ∧ v ≠ y}
  let G'' : SimpleGraph V'' := G.induce {v : V | v ≠ x ∧ v ≠ y}
  let V1 := {u : V // u ≠ v0}
  let G1 := G.induce {u : V | u ≠ v0}
  let R1 : Finset V1 := Finset.univ.filter (fun u => u.1 ∈ R)
  have hliftV : ∀ u : V'', u.1 ≠ v0 := fun u => by
    rcases hv0w with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact u.2.1; exact u.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv huv
    exact hRind_sub u.1 (Finset.mem_filter.mp hu).2 v.1 (Finset.mem_filter.mp hv).2 huv
  · refine bipGraph_connected_of_map G'' R'' G1 R1 (fun u => ⟨u.1, hliftV u⟩) hB''conn
      (fun u1 u2 h => ⟨h.1, by simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and, hRag]; exact h.2⟩) ?_
    intro z
    by_cases hzw : z.1 = w
    · obtain ⟨u, hwu, hbip⟩ := hw_conn
      refine ⟨u, Adj.reachable ⟨by change G.Adj z.1 u.1; rwa [hzw], ?_⟩⟩
      simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and, hzw]; exact hbip
    · exact ⟨⟨z.1, by rcases hv0w with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨z.2, hzw⟩; exact ⟨hzw, z.2⟩⟩, Reachable.refl _⟩
  · let R''_sw : Finset {v : V // v ≠ v0 ∧ v ≠ w} :=
      Finset.univ.filter (fun v => (⟨v.1, by rcases hv0w with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact v.2; exact ⟨v.2.2, v.2.1⟩⟩ : V'') ∈ R'')
    have hcard_eq : (R''_swᶜ : Finset {v : V // v ≠ v0 ∧ v ≠ w}).card = (R''ᶜ : Finset V'').card := by
      refine Finset.card_bij (fun v _ => ⟨v.1, by rcases hv0w with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact v.2; exact ⟨v.2.2, v.2.1⟩⟩) ?_ ?_ ?_
      · intro v hv; simp only [R''_sw, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv
      · intro v1 _ v2 _ h
        exact Subtype.ext (Subtype.mk.inj h)
      · intro b hb
        refine ⟨⟨b.1, by rcases hv0w with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact b.2; exact ⟨b.2.2, b.2.1⟩⟩, ?_, Subtype.ext rfl⟩
        simp only [R''_sw, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb
    have h1 : (R1ᶜ : Finset V1).card = (R''_swᶜ : Finset {v : V // v ≠ v0 ∧ v ≠ w}).card + if w ∈ R then 0 else 1 :=
      card_compl_lift_sub v0 w hne R''_sw R (fun v => by
        simp only [R''_sw, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hRag ⟨v.1, by rcases hv0w with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact v.2; exact ⟨v.2.2, v.2.1⟩⟩)
    change Even (R1ᶜ : Finset V1).card
    rw [h1, hcard_eq]; exact hpar_sub

/-- Helper for Case B2: build `GoodPartition G R` directly when `R` extends `R''`. -/
lemma mk_good_full_B2 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (hxy_ne : x ≠ y)
    (R'' : Finset {v : V // v ≠ x ∧ v ≠ y})
    (hB''conn : (bipGraph (G.induce {v : V | v ≠ x ∧ v ≠ y}) R'').Connected)
    (R : Finset V)
    (hRag : ∀ v : {v : V // v ≠ x ∧ v ≠ y}, v.1 ∈ R ↔ v ∈ R'')
    (hRind : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v)
    (hreach_xy : (∃ u : {v : V // v ≠ x ∧ v ≠ y}, (bipGraph G R).Reachable x u.1) ∧
                 (∃ u : {v : V // v ≠ x ∧ v ≠ y}, (bipGraph G R).Reachable y u.1))
    (hpar_full : Even ((R''ᶜ : Finset {v : V // v ≠ x ∧ v ≠ y}).card + (if x ∈ R then 0 else 1) + (if y ∈ R then 0 else 1))) :
    GoodPartition G R := by
  refine ⟨hRind, ?_, ?_⟩
  · refine bipGraph_connected_of_map (G.induce {v : V | v ≠ x ∧ v ≠ y}) R'' G R Subtype.val hB''conn
      (fun u1 u2 h => ⟨h.1, by rw [hRag u1, hRag u2]; exact h.2⟩) ?_
    intro w
    by_cases hwx : w = x; subst hwx; exact hreach_xy.1
    by_cases hwy : w = y; subst hwy; exact hreach_xy.2
    exact ⟨⟨w, ⟨hwx, hwy⟩⟩, Reachable.refl _⟩
  · rw [card_compl_lift_two x y hxy_ne R'' R hRag]; exact hpar_full

/-- Case B2, Even `|B''|` (Subcases E1..E6). -/
lemma case_deg_ge3_even {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (hxy : G.Adj x y) (hdx : 3 ≤ G.degree x) (hdy : 2 ≤ G.degree y)
    (R'' : Finset {v : V // v ≠ x ∧ v ≠ y})
    (hR''ind : ∀ u ∈ R'', ∀ v ∈ R'', ¬ (G.induce {v : V | v ≠ x ∧ v ≠ y}).Adj u v)
    (hB''conn : (bipGraph (G.induce {v : V | v ≠ x ∧ v ≠ y}) R'').Connected)
    (hBeven : Even (R''ᶜ : Finset {v : V // v ≠ x ∧ v ≠ y}).card)
    (R0 : Finset V) (hR0_agree : ∀ v : {v : V // v ≠ x ∧ v ≠ y}, v.1 ∈ R0 ↔ v ∈ R'')
    (hxR0 : x ∉ R0) (hyR0 : y ∉ R0)
    (hR0_ind : ∀ u ∈ R0, ∀ v ∈ R0, ¬ G.Adj u v)
    (zxv zyv : {v : V // v ≠ x ∧ v ≠ y})
    (hxzx : G.Adj x zxv.1) (hyzy : G.Adj y zyv.1)
    (hzx_notR'' : zxv ∉ R'') (hzx_notR0 : zxv.1 ∉ R0) :
    ∃ w : Sym2 V → ℕ, IsProper123 G w := by
  classical
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  let V'' := {v : V // v ≠ x ∧ v ≠ y}
  let G'' : SimpleGraph V'' := G.induce {v : V | v ≠ x ∧ v ≠ y}
  let NRx := (G.neighborFinset x).filter (· ∈ R0)
  let NRy := (G.neighborFinset y).filter (· ∈ R0)
  by_cases hNRx_pos : 1 ≤ NRx.card
  · by_cases hNRy_pos : 1 ≤ NRy.card
    · -- E1: `deg_R(x) ≥ 1`, `deg_R(y) ≥ 1` → put `x, y ∈ B`, `lemma_basicsituation`
      obtain ⟨ux, hux⟩ := Finset.card_pos.mp (by omega : 0 < NRx.card)
      obtain ⟨uy, huy⟩ := Finset.card_pos.mp (by omega : 0 < NRy.card)
      have ⟨hux_nb, huxR⟩ := Finset.mem_filter.mp hux
      have ⟨huy_nb, huyR⟩ := Finset.mem_filter.mp huy
      have hux' : ux ≠ x ∧ ux ≠ y := ⟨fun e => hxR0 (e ▸ huxR), fun e => hyR0 (e ▸ huxR)⟩
      have huy' : uy ≠ x ∧ uy ≠ y := ⟨fun e => hxR0 (e ▸ huyR), fun e => hyR0 (e ▸ huyR)⟩
      have hgood := mk_good_full_B2 G x y hxy_ne R'' hB''conn R0 hR0_agree hR0_ind
        ⟨⟨⟨ux, hux'⟩, Adj.reachable ⟨(G.mem_neighborFinset _ _).mp hux_nb, ⟨fun h => absurd h hxR0, fun h => absurd huxR h⟩⟩⟩,
         ⟨⟨uy, huy'⟩, Adj.reachable ⟨(G.mem_neighborFinset _ _).mp huy_nb, ⟨fun h => absurd h hyR0, fun h => absurd huyR h⟩⟩⟩⟩
        (by rw [if_neg hxR0, if_neg hyR0]; obtain ⟨k, hk⟩ := hBeven; exact ⟨k + 1, by omega⟩)
      obtain ⟨w, hw, _⟩ := lemma_basicsituation G R0 hgood
      exact ⟨w, hw⟩
    · -- E2: `deg_R(x) ≥ 1`, `deg_R(y) = 0` → put `y ∈ R`, `v0 := x`, `lemma_remainingvertex`
      have hNRy0 : NRy = ∅ := Finset.card_eq_zero.mp (by omega)
      let R := insert y R0
      have hxR : x ∉ R := by simp [R, hxy_ne, hxR0]
      have hyR : y ∈ R := Finset.mem_insert_self y R0
      have hRind : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v := by
        intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | hu0
        · rcases Finset.mem_insert.mp hv with rfl | hv0
          · exact G.loopless.irrefl _ huv
          · have hm : v ∈ NRy := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hv0⟩
            rw [hNRy0] at hm; exact Finset.notMem_empty v hm
        · rcases Finset.mem_insert.mp hv with rfl | hv0
          · have hm : u ∈ NRy := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr huv.symm, hu0⟩
            rw [hNRy0] at hm; exact Finset.notMem_empty u hm
          · exact hR0_ind u hu0 v hv0 huv
      have hzy_notR : zyv.1 ∉ R := by
        simp only [R, Finset.mem_insert, zyv.2.2, false_or]
        intro h
        have hm : zyv.1 ∈ NRy := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset y zyv.1).mpr hyzy, h⟩
        rw [hNRy0] at hm; exact Finset.notMem_empty _ hm
      have hgood1 := mk_good_sub_B2 G x y hxy_ne R'' hB''conn x y (Or.inl ⟨rfl, rfl⟩) R
        (fun v => by simp [R, v.2.2, hR0_agree]) hRind
        ⟨zyv, hyzy, ⟨fun _ => hzy_notR, fun _ => hyR⟩⟩ (by rw [if_pos hyR, add_zero]; exact hBeven)
      have hdegR_x : 2 ≤ ((G.neighborFinset x).filter (· ∈ R)).card := by
        have hEq : (G.neighborFinset x).filter (· ∈ R) = insert y NRx := by
          ext u; simp only [Finset.mem_filter, Finset.mem_insert, NRx, R, mem_neighborFinset]
          exact ⟨fun ⟨h1, h2⟩ => by rcases h2 with rfl | h0; exact Or.inl rfl; exact Or.inr ⟨h1, h0⟩,
                 fun h => by rcases h with rfl | ⟨h1, h0⟩; exact ⟨hxy, Or.inl rfl⟩; exact ⟨h1, Or.inr h0⟩⟩
        have hy_not : y ∉ NRx := fun h => hyR0 (Finset.mem_filter.mp h).2
        rw [hEq, Finset.card_insert_of_notMem hy_not]; omega
      have hB_x : ∃ u ∈ G.neighborFinset x, u ∉ R :=
        ⟨zxv.1, (G.mem_neighborFinset x zxv.1).mpr hxzx, by simp only [R, Finset.mem_insert, not_or]; exact ⟨zxv.2.2, hzx_notR0⟩⟩
      exact lemma_remainingvertex G x R hxR hgood1 hdegR_x (Or.inr hB_x)
  · -- `deg_R(x) = 0`!
    have hNRx0 : NRx = ∅ := Finset.card_eq_zero.mp (by omega)
    by_cases hNRy_pos : 1 ≤ NRy.card
    · let R := insert x R0
      have hyR : y ∉ R := by simp [R, hxy_ne.symm, hyR0]
      have hxR : x ∈ R := Finset.mem_insert_self x R0
      have hRind : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v := by
        intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | hu0
        · rcases Finset.mem_insert.mp hv with rfl | hv0
          · exact G.loopless.irrefl _ huv
          · have hm : v ∈ NRx := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hv0⟩
            rw [hNRx0] at hm; exact Finset.notMem_empty v hm
        · rcases Finset.mem_insert.mp hv with rfl | hv0
          · have hm : u ∈ NRx := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr huv.symm, hu0⟩
            rw [hNRx0] at hm; exact Finset.notMem_empty u hm
          · exact hR0_ind u hu0 v hv0 huv
      have hzx_notR : zxv.1 ∉ R := by
        simp only [R, Finset.mem_insert, not_or]; exact ⟨zxv.2.1, hzx_notR0⟩
      have hgood1 := mk_good_sub_B2 G x y hxy_ne R'' hB''conn y x (Or.inr ⟨rfl, rfl⟩) R
        (fun v => by simp [R, v.2.1, hR0_agree]) hRind
        ⟨zxv, hxzx, ⟨fun _ => hzx_notR, fun _ => hxR⟩⟩ (by rw [if_pos hxR, add_zero]; exact hBeven)
      have hdegR_y_eq : ((G.neighborFinset y).filter (· ∈ R)).card = NRy.card + 1 := by
        have hEq : (G.neighborFinset y).filter (· ∈ R) = insert x NRy := by
          ext u; simp only [Finset.mem_filter, Finset.mem_insert, NRy, R, mem_neighborFinset]
          exact ⟨fun ⟨h1, h2⟩ => by rcases h2 with rfl | h0; exact Or.inl rfl; exact Or.inr ⟨h1, h0⟩,
                 fun h => by rcases h with rfl | ⟨h1, h0⟩; exact ⟨hxy.symm, Or.inl rfl⟩; exact ⟨h1, Or.inr h0⟩⟩
        have hx_not : x ∉ NRy := fun h => hxR0 (Finset.mem_filter.mp h).2
        rw [hEq, Finset.card_insert_of_notMem hx_not]
      by_cases hNBy : ((G.neighborFinset y).filter (fun u => u ≠ x ∧ u ∉ R0)).Nonempty
      · -- E4: `deg_R(x) = 0`, `deg_R(y) ≥ 1`, `deg_B(y) ≥ 1`
        obtain ⟨u, hu⟩ := hNBy
        have ⟨hnb, hux, huR0⟩ := Finset.mem_filter.mp hu
        exact lemma_remainingvertex G y R hyR hgood1 (by omega)
          (Or.inr ⟨u, hnb, by simp [R, hux, huR0]⟩)
      · rw [Finset.not_nonempty_iff_eq_empty] at hNBy
        by_cases hdy_ev : Even (G.degree y)
        · -- E5: `deg_R(x) = 0`, `deg_B(y) = 0`, `Even (G.degree y)`
          have hall_R : (G.neighborFinset y).filter (· ∈ R) = G.neighborFinset y := by
            ext u; simp only [Finset.mem_filter, and_iff_left_iff_imp]
            intro hnb
            by_cases hux : u = x; subst hux; exact hxR
            by_contra huR
            have huR0 : u ∉ R0 := fun h => huR (Finset.mem_insert_of_mem h)
            have hm : u ∈ (G.neighborFinset y).filter (fun z => z ≠ x ∧ z ∉ R0) :=
              Finset.mem_filter.mpr ⟨hnb, hux, huR0⟩
            rw [hNBy] at hm; exact Finset.notMem_empty u hm
          have hcard_eq : ((G.neighborFinset y).filter (· ∈ R)).card = G.degree y := by
            rw [hall_R, G.card_neighborFinset_eq_degree]
          exact lemma_remainingvertex G y R hyR hgood1 (by omega) (Or.inl (hcard_eq ▸ hdy_ev))
        · -- E6: `deg_R(x) = 0`, `deg_B(y) = 0`, `Odd (G.degree y)`
          exact case_E6 G x y hxy hdy (Nat.not_even_iff_odd.mp hdy_ev) R'' hR''ind hB''conn hBeven
            R0 hR0_agree hxR0 hyR0 hNRx0 hNBy
    · -- E3: `deg_R(x) = 0`, `deg_R(y) = 0` → `lemma_rearranging`
      have hNRy0 : NRy = ∅ := Finset.card_eq_zero.mp (by omega)
      let R := insert y R0
      have hxR : x ∉ R := by simp [R, hxy_ne, hxR0]
      have hyR : y ∈ R := Finset.mem_insert_self y R0
      have hRind : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v := by
        intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | hu0
        · rcases Finset.mem_insert.mp hv with rfl | hv0
          · exact G.loopless.irrefl _ huv
          · have hm : v ∈ NRy := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hv0⟩
            rw [hNRy0] at hm; exact Finset.notMem_empty v hm
        · rcases Finset.mem_insert.mp hv with rfl | hv0
          · have hm : u ∈ NRy := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr huv.symm, hu0⟩
            rw [hNRy0] at hm; exact Finset.notMem_empty u hm
          · exact hR0_ind u hu0 v hv0 huv
      have hzy_notR : zyv.1 ∉ R := by
        simp only [R, Finset.mem_insert, zyv.2.2, false_or]
        intro h; have hm : zyv.1 ∈ NRy := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset y zyv.1).mpr hyzy, h⟩
        rw [hNRy0] at hm; exact Finset.notMem_empty _ hm
      have hgood1 := mk_good_sub_B2 G x y hxy_ne R'' hB''conn x y (Or.inl ⟨rfl, rfl⟩) R
        (fun v => by simp [R, v.2.2, hR0_agree]) hRind
        ⟨zyv, hyzy, ⟨fun _ => hzy_notR, fun _ => hyR⟩⟩ (by rw [if_pos hyR, add_zero]; exact hBeven)
      have hNR_eq : (G.neighborFinset x).filter (· ∈ R) = {y} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_singleton, R, Finset.mem_insert, mem_neighborFinset]
        constructor
        · rintro ⟨h1, rfl | h0⟩; rfl
          have hm : u ∈ NRx := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x u).mpr h1, h0⟩
          exact absurd hm (by rw [hNRx0]; exact Finset.notMem_empty u)
        · rintro rfl; exact ⟨hxy, Or.inl rfl⟩
      have hcard_x2 : (((G.neighborFinset x).erase y).erase zxv.1).card ≥ 1 := by
        have h1 := Finset.card_erase_of_mem ((G.mem_neighborFinset x y).mpr hxy)
        have hzx_in : zxv.1 ∈ (G.neighborFinset x).erase y :=
          Finset.mem_erase.mpr ⟨zxv.2.2, (G.mem_neighborFinset x zxv.1).mpr hxzx⟩
        have h2 := Finset.card_erase_of_mem hzx_in
        rw [G.card_neighborFinset_eq_degree] at h1; omega
      obtain ⟨zx2, hzx2_m⟩ := Finset.card_pos.mp (by omega : 0 < (((G.neighborFinset x).erase y).erase zxv.1).card)
      have ⟨hzx2_ne, hzx2_m1⟩ := Finset.mem_erase.mp hzx2_m
      have ⟨hzx2_y, hzx2_nb⟩ := Finset.mem_erase.mp hzx2_m1
      have hxzx2 : G.Adj x zx2 := (G.mem_neighborFinset x zx2).mp hzx2_nb
      have hzx2_x : zx2 ≠ x := (G.ne_of_adj hxzx2).symm
      let zx2v : V'' := ⟨zx2, ⟨hzx2_x, hzx2_y⟩⟩
      have hzx2_notR0 : zx2 ∉ R0 := by
        intro h; have hm : zx2 ∈ NRx := Finset.mem_filter.mpr ⟨hzx2_nb, h⟩
        rw [hNRx0] at hm; exact Finset.notMem_empty zx2 hm
      have hzx2_notR'' : zx2v ∉ R'' := fun h => hzx2_notR0 ((hR0_agree zx2v).mpr h)
      have hreach_q : Relation.ReflTransGen (bipGraph G'' R'').Adj zxv zx2v := by
        have hw : ∀ {u v : V''}, (bipGraph G'' R'').Walk u v → Relation.ReflTransGen (bipGraph G'' R'').Adj u v := by
          intro u v w
          induction w with
          | nil => exact Relation.ReflTransGen.refl
          | @cons a b c hab _ ih => exact Relation.ReflTransGen.head hab ih
        obtain ⟨w⟩ := hB''conn.preconnected zxv zx2v
        exact hw w
      obtain ⟨qv, hqne, hqnd, hqhead, hqlast, hqstep⟩ := exists_nodup_dir_path hreach_q
      have hqlen_pos : 0 < qv.length := List.length_pos_iff.mpr hqne
      have hq0 : qv[0] = zxv := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hqlen_pos] at hqhead; exact Option.some.inj hqhead
      have hqe : qv[qv.length - 1] = zx2v := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hqlast; exact Option.some.inj hqlast
      have hqlen_ge3 : 3 ≤ qv.length := by
        by_contra hlt
        have hle2 : qv.length ≤ 2 := by omega
        by_cases h1 : qv.length = 1
        · have : zxv = zx2v := hq0.symm.trans (by simpa [h1] using hqe)
          exact hzx2_ne (congrArg Subtype.val this).symm
        · have h2 : qv.length = 2 := by omega
          have hadj := hqstep 0 (by omega)
          have h0eq : qv[0]'(by omega) = zxv := hq0
          have h1eq : qv[1]'(by omega) = zx2v := by simpa [h2] using hqe
          rw [h0eq, h1eq] at hadj
          exact hzx_notR'' (hadj.2.mpr hzx2_notR'')
      let q : List V := qv.map Subtype.val
      have hq_len : q.length = qv.length := by simp [q]
      have hq_nd : q.Nodup := List.Nodup.map Subtype.val_injective hqnd
      have hq_get : ∀ i (hi : i < q.length), q[i] = (qv[i]'(hq_len ▸ hi)).1 := fun i hi => by simp [q]
      refine lemma_rearranging G x y R hxR hyR hgood1 hNR_eq q (by omega) hq_nd
        (fun v hv => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv; exact u.2.1)
        (fun v hv => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv; exact u.2.2)
        (fun i hi => by
          have hs := hqstep i (by omega)
          rw [hq_get i (by omega), hq_get (i + 1) hi]
          refine ⟨hs.1, ?_⟩
          simp only [R, Finset.mem_insert, (qv[i]'(by omega)).2.2, (qv[i + 1]'(by omega)).2.2, false_or, hR0_agree]
          exact hs.2)
        (by rw [hq_get 0 (by omega), hq0]; simp only [R, Finset.mem_insert, not_or]; exact ⟨zxv.2.2, hzx_notR0⟩)
        (by rw [hq_get (q.length - 1) (by omega)]; have : q.length - 1 = qv.length - 1 := by omega
            simp only [this, hqe, R, Finset.mem_insert, not_or]; exact ⟨hzx2_y, hzx2_notR0⟩)
        (by rw [hq_get 0 (by omega), hq0]; exact hxzx)
        (by rw [hq_get (q.length - 1) (by omega)]; have : q.length - 1 = qv.length - 1 := by omega
            simp only [this, hqe]; exact hxzx2)

/-- Case B2, Odd `|B''|` (Subcases O1..O6). -/
lemma case_deg_ge3_odd {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (hxy : G.Adj x y)
    (p : List {v : V // v ≠ x ∧ v ≠ y}) (hpne : p ≠ []) (hpnd : p.Nodup)
    (hpadj : ∀ i (hi : i + 1 < p.length), (G.induce {v : V | v ≠ x ∧ v ≠ y}).Adj p[i] p[i + 1])
    (hpnoA : ∀ i (hi : i < p.length), 0 < i → ¬ G.Adj x (p[i]).1)
    (hpnoB : ∀ i (hi : i + 1 < p.length), ¬ G.Adj y (p[i]).1)
    (R'' : Finset {v : V // v ≠ x ∧ v ≠ y})
    (hR''ind : ∀ u ∈ R'', ∀ v ∈ R'', ¬ (G.induce {v : V | v ≠ x ∧ v ≠ y}).Adj u v)
    (hB''conn : (bipGraph (G.induce {v : V | v ≠ x ∧ v ≠ y}) R'').Connected)
    (hR''p : ∀ i (hi : i < p.length), p[i] ∈ R'' ↔ i % 2 = 1)
    (hBodd : Odd (R''ᶜ : Finset {v : V // v ≠ x ∧ v ≠ y}).card)
    (R0 : Finset V) (hR0_agree : ∀ v : {v : V // v ≠ x ∧ v ≠ y}, v.1 ∈ R0 ↔ v ∈ R'')
    (hxR0 : x ∉ R0) (hyR0 : y ∉ R0)
    (hR0_ind : ∀ u ∈ R0, ∀ v ∈ R0, ¬ G.Adj u v)
    (hxzx : G.Adj x (p[0]'(List.length_pos_iff.mpr hpne)).1)
    (hyzy : G.Adj y (p[p.length - 1]'(by have := List.length_pos_iff.mpr hpne; omega)).1) :
    ∃ w : Sym2 V → ℕ, IsProper123 G w := by
  classical
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hplen : 0 < p.length := List.length_pos_iff.mpr hpne
  let V'' := {v : V // v ≠ x ∧ v ≠ y}
  let G'' : SimpleGraph V'' := G.induce {v : V | v ≠ x ∧ v ≠ y}
  let zxv : V'' := p[0]
  let zyv : V'' := p[p.length - 1]
  have hzx_notR'' : zxv ∉ R'' := by
    have := hR''p 0 hplen; simp only [Nat.zero_mod, zero_ne_one, iff_false] at this; exact this
  have hzx_notR0 : zxv.1 ∉ R0 := fun h => hzx_notR'' ((hR0_agree zxv).mp h)
  let NRx := (G.neighborFinset x).filter (· ∈ R0)
  let NRy := (G.neighborFinset y).filter (· ∈ R0)
  by_cases hNRx0 : NRx.card = 0
  · -- O1: `deg_R(x) = 0` → `x ∈ R`, `y ∈ B`, `lemma_basicsituation`
    have hNRx_e : NRx = ∅ := Finset.card_eq_zero.mp hNRx0
    let R := insert x R0
    have hxR : x ∈ R := Finset.mem_insert_self x R0
    have hyR : y ∉ R := by simp [R, hxy_ne.symm, hyR0]
    have hRind : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v := by
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | hu0
      · rcases Finset.mem_insert.mp hv with rfl | hv0
        · exact G.loopless.irrefl _ huv
        · have hm : v ∈ NRx := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hv0⟩
          rw [hNRx_e] at hm; exact Finset.notMem_empty v hm
      · rcases Finset.mem_insert.mp hv with rfl | hv0
        · have hm : u ∈ NRx := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr huv.symm, hu0⟩
          rw [hNRx_e] at hm; exact Finset.notMem_empty u hm
        · exact hR0_ind u hu0 v hv0 huv
    have hx_to_zx : (bipGraph G R).Adj x zxv.1 :=
      ⟨hxzx, by simp only [R, Finset.mem_insert, true_or, true_iff, not_or]; exact ⟨zxv.2.1, hzx_notR0⟩⟩
    have hy_to_x : (bipGraph G R).Adj y x := ⟨hxy.symm, ⟨fun h => absurd h hyR, fun h => absurd hxR h⟩⟩
    have hgood := mk_good_full_B2 G x y hxy_ne R'' hB''conn R (fun v => by simp [R, v.2.1, hR0_agree]) hRind
      ⟨⟨zxv, Adj.reachable hx_to_zx⟩, ⟨zxv, (Adj.reachable hy_to_x).trans (Adj.reachable hx_to_zx)⟩⟩
      (by rw [if_pos hxR, if_neg hyR]; obtain ⟨k, hk⟩ := hBodd; exact ⟨k + 1, by omega⟩)
    obtain ⟨w, hw, _⟩ := lemma_basicsituation G R hgood
    exact ⟨w, hw⟩
  · by_cases hNRy0 : NRy.card = 0
    · -- O2: `deg_R(y) = 0`, `deg_R(x) ≥ 1` → `y ∈ R`, `x ∈ B`, `lemma_basicsituation`
      have hNRy_e : NRy = ∅ := Finset.card_eq_zero.mp hNRy0
      let R := insert y R0
      have hxR : x ∉ R := by simp [R, hxy_ne, hxR0]
      have hyR : y ∈ R := Finset.mem_insert_self y R0
      have hRind : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v := by
        intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | hu0
        · rcases Finset.mem_insert.mp hv with rfl | hv0
          · exact G.loopless.irrefl _ huv
          · have hm : v ∈ NRy := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hv0⟩
            rw [hNRy_e] at hm; exact Finset.notMem_empty v hm
        · rcases Finset.mem_insert.mp hv with rfl | hv0
          · have hm : u ∈ NRy := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr huv.symm, hu0⟩
            rw [hNRy_e] at hm; exact Finset.notMem_empty u hm
          · exact hR0_ind u hu0 v hv0 huv
      have hzy_notR : zyv.1 ∉ R := by
        simp only [R, Finset.mem_insert, zyv.2.2, false_or]
        intro h; have hm : zyv.1 ∈ NRy := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset y zyv.1).mpr hyzy, h⟩
        rw [hNRy_e] at hm; exact Finset.notMem_empty _ hm
      have hy_to_zy : (bipGraph G R).Adj y zyv.1 := ⟨hyzy, ⟨fun _ => hzy_notR, fun _ => hyR⟩⟩
      have hx_to_y : (bipGraph G R).Adj x y := ⟨hxy, ⟨fun h => absurd h hxR, fun h => absurd hyR h⟩⟩
      have hgood := mk_good_full_B2 G x y hxy_ne R'' hB''conn R (fun v => by simp [R, v.2.2, hR0_agree]) hRind
        ⟨⟨zyv, (Adj.reachable hx_to_y).trans (Adj.reachable hy_to_zy)⟩, ⟨zyv, Adj.reachable hy_to_zy⟩⟩
        (by rw [if_neg hxR, if_pos hyR]; obtain ⟨k, hk⟩ := hBodd; exact ⟨k + 1, by omega⟩)
      obtain ⟨w, hw, _⟩ := lemma_basicsituation G R hgood
      exact ⟨w, hw⟩
    · -- Both `NRx.card ≥ 1` and `NRy.card ≥ 1`!
      obtain ⟨ux, hux⟩ := Finset.card_pos.mp (by omega : 0 < NRx.card)
      obtain ⟨uy, huy⟩ := Finset.card_pos.mp (by omega : 0 < NRy.card)
      have ⟨hux_nb, huxR⟩ := Finset.mem_filter.mp hux
      have ⟨huy_nb, huyR⟩ := Finset.mem_filter.mp huy
      have hux' : ux ≠ x ∧ ux ≠ y := ⟨fun e => hxR0 (e ▸ huxR), fun e => hyR0 (e ▸ huxR)⟩
      have huy' : uy ≠ x ∧ uy ≠ y := ⟨fun e => hxR0 (e ▸ huyR), fun e => hyR0 (e ▸ huyR)⟩
      by_cases hNRx2 : 2 ≤ NRx.card
      · -- O3: `deg_R(x) ≥ 2`, `deg_R(y) ≥ 1`
        have hgood1 := mk_good_sub_B2 G x y hxy_ne R'' hB''conn x y (Or.inl ⟨rfl, rfl⟩) R0 hR0_agree hR0_ind
          ⟨⟨uy, huy'⟩, (G.mem_neighborFinset _ _).mp huy_nb, ⟨fun h => absurd h hyR0, fun h => absurd huyR h⟩⟩
          (by rw [if_neg hyR0]; obtain ⟨k, hk⟩ := hBodd; exact ⟨k + 1, by omega⟩)
        exact lemma_remainingvertex G x R0 hxR0 hgood1 hNRx2
          (Or.inr ⟨y, (G.mem_neighborFinset x y).mpr hxy, hyR0⟩)
      · by_cases hNRy2 : 2 ≤ NRy.card
        · -- O4: `deg_R(y) ≥ 2`, `deg_R(x) ≥ 1`
          have hgood1 := mk_good_sub_B2 G x y hxy_ne R'' hB''conn y x (Or.inr ⟨rfl, rfl⟩) R0 hR0_agree hR0_ind
            ⟨⟨ux, hux'⟩, (G.mem_neighborFinset _ _).mp hux_nb, ⟨fun h => absurd h hxR0, fun h => absurd huxR h⟩⟩
            (by rw [if_neg hxR0]; obtain ⟨k, hk⟩ := hBodd; exact ⟨k + 1, by omega⟩)
          exact lemma_remainingvertex G y R0 hyR0 hgood1 hNRy2
            (Or.inr ⟨x, (G.mem_neighborFinset y x).mpr hxy.symm, hxR0⟩)
        · -- `NRx.card = 1` and `NRy.card = 1`!
          have hNRx1 : NRx.card = 1 := by omega
          have hNRy1 : NRy.card = 1 := by omega
          obtain ⟨zx', hzx'_eq⟩ := Finset.card_eq_one.mp hNRx1
          obtain ⟨zy', hzy'_eq⟩ := Finset.card_eq_one.mp hNRy1
          have hzx'_mem : zx' ∈ NRx := by rw [hzx'_eq]; simp
          have hzy'_mem : zy' ∈ NRy := by rw [hzy'_eq]; simp
          have ⟨hzx'_nb, hzx'R⟩ := Finset.mem_filter.mp hzx'_mem
          have ⟨hzy'_nb, hzy'R⟩ := Finset.mem_filter.mp hzy'_mem
          have hxzx' : G.Adj x zx' := (G.mem_neighborFinset x zx').mp hzx'_nb
          have hyzy' : G.Adj y zy' := (G.mem_neighborFinset y zy').mp hzy'_nb
          have hzx'_V'' : zx' ≠ x ∧ zx' ≠ y := ⟨fun e => hxR0 (e ▸ hzx'R), fun e => hyR0 (e ▸ hzx'R)⟩
          have hzy'_V'' : zy' ≠ x ∧ zy' ≠ y := ⟨fun e => hxR0 (e ▸ hzy'R), fun e => hyR0 (e ▸ hzy'R)⟩
          let zx'v : V'' := ⟨zx', hzx'_V''⟩
          let zy'v : V'' := ⟨zy', hzy'_V''⟩
          by_cases hjoint : zx' = zy'
          · -- O5: joint neighbor `q = zx' = zy' ∈ R0`!
            subst hjoint
            exact case_O5 G x y zx' zxv.1 hxy R'' hR''ind hB''conn hBodd R0 hR0_agree
              hxR0 hyR0 hzx'R hzx'_eq hzy'_eq zxv.2 hxzx hzx_notR0
          · -- O6: `zx' ≠ zy'`!
            have hzx'_notp : zx'v ∉ p := by
              intro hmem
              obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
              by_cases hi0 : i = 0
              · subst hi0; exact hzx_notR'' (by change p[0] ∈ R''; rw [heq]; exact (hR0_agree zx'v).mp hzx'R)
              · exact hpnoA i hi (by omega) (heq ▸ hxzx')
            have hp_bip : ∀ i (hi : i + 1 < p.length), (bipGraph G'' R'').Adj p[i] p[i + 1] := by
              intro i hi
              refine ⟨hpadj i hi, ?_⟩
              rw [hR''p i (by omega), hR''p (i + 1) hi]; constructor <;> intro h <;> omega
            by_cases hzyR : zyv ∈ R''
            · -- O6a: `zyv ∈ R''`, path `p ++ [y]` → `lemma_rearranging`
              have hgood1 := mk_good_sub_B2 G x y hxy_ne R'' hB''conn x y (Or.inl ⟨rfl, rfl⟩) R0 hR0_agree hR0_ind
                ⟨zy'v, hyzy', ⟨fun h => absurd h hyR0, fun h => absurd hzy'R h⟩⟩
                (by rw [if_neg hyR0]; obtain ⟨k, hk⟩ := hBodd; exact ⟨k + 1, by omega⟩)
              have hp_len2 : 2 ≤ p.length := by
                by_contra hlt
                have h1 : p.length = 1 := by omega
                have : zxv = zyv := by dsimp only [zxv, zyv]; congr 1; omega
                exact hzx_notR'' (this ▸ hzyR)
              let q : List V := p.map Subtype.val ++ [y]
              have hq_len : q.length = p.length + 1 := by simp [q]
              have hq_nd : q.Nodup := by
                rw [List.nodup_append]
                refine ⟨List.Nodup.map Subtype.val_injective hpnd, List.nodup_singleton y, ?_⟩
                intro a ha b hb; rw [List.mem_singleton.mp hb]
                obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha; exact u.2.2
              have hq_get_l : ∀ i (hi : i < p.length), q[i]'(by omega) = (p[i]).1 := by
                intro i hi; dsimp only [q]; rw [List.getElem_append_left (by simp; omega)]; simp
              have hq_get_last : q[q.length - 1]'(by omega) = y := by
                dsimp only [q]; rw [List.getElem_append_right (by simp)]; simp
              refine lemma_rearranging G x zx' R0 hxR0 hzx'R hgood1 hzx'_eq q (by omega) hq_nd
                (fun v hv => by
                  rcases List.mem_append.mp hv with hm | hm
                  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm; exact u.2.1
                  · rw [List.mem_singleton.mp hm]; exact hxy_ne.symm)
                (fun v hv => by
                  rcases List.mem_append.mp hv with hm | hm
                  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
                    exact fun e => hzx'_notp (by have : u = zx'v := Subtype.ext e; rwa [← this])
                  · rw [List.mem_singleton.mp hm]; exact hzx'_V''.2.symm)
                (fun i hi => by
                  by_cases hip : i + 1 < p.length
                  · rw [hq_get_l i (by omega), hq_get_l (i + 1) hip]
                    have hb := hp_bip i hip
                    exact ⟨hb.1, by simp only [hR0_agree]; exact hb.2⟩
                  · have hie : i = p.length - 1 := by omega
                    have hi1 : i + 1 = q.length - 1 := by omega
                    rw [hq_get_l i (by omega)]
                    have hlast' : q[i + 1]'hi = y := by simpa [hi1] using hq_get_last
                    rw [hlast']
                    have hpi : (p[i]'(by omega)) = zyv := by dsimp only [zyv]; congr 1
                    rw [hpi]
                    have hzyR0 : zyv.1 ∈ R0 := (hR0_agree zyv).mpr hzyR
                    exact ⟨hyzy.symm, ⟨fun _ => hyR0, fun _ => hzyR0⟩⟩)
                (by rw [hq_get_l 0 hplen]; exact hzx_notR0)
                (by rw [hq_get_last]; exact hyR0)
                (by rw [hq_get_l 0 hplen]; exact hxzx)
                (by rw [hq_get_last]; exact hxy)
            · -- O6b: `zyv ∉ R''` → apply `exists_tree_avoiding_path`!
              have hzy'_notp : zy'v ∉ p := by
                intro hmem
                obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
                by_cases hie : i + 1 < p.length
                · exact hpnoB i hie (heq ▸ hyzy')
                · have : i = p.length - 1 := by omega
                  have : zyv = zy'v := by dsimp only [zyv]; simpa [this] using heq
                  exact hzyR (this ▸ (hR0_agree zy'v).mp hzy'R)
              have hne_ab : zx'v ≠ zy'v := fun e => hjoint (congrArg Subtype.val e)
              rcases exists_tree_avoiding_path (bipGraph G'' R'') hB''conn p hpne hpnd hp_bip
                  zx'v zy'v hne_ab hzx'_notp hzy'_notp with
                ⟨qv, hqne, hqnd, hqhead, hqlast, hqnoa, hqstep⟩ |
                ⟨qv, hqne, hqnd, hqhead, hqlast, hqnob, hqstep⟩
              · -- Outcome 1: `qv` from `zxv` to `zy'v` avoiding `zx'v` → append `y`
                have hqlen_pos : 0 < qv.length := List.length_pos_iff.mpr hqne
                have hq0 : qv[0] = zxv := by
                  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hqlen_pos] at hqhead; exact Option.some.inj hqhead
                have hqe : qv[qv.length - 1] = zy'v := by
                  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hqlast; exact Option.some.inj hqlast
                have hqlen_ge2 : 2 ≤ qv.length := by
                  by_contra hlt
                  have h1 : qv.length = 1 := by omega
                  have : zxv = zy'v := hq0.symm.trans (by simpa [h1] using hqe)
                  exact hzx_notR'' (this ▸ (hR0_agree zy'v).mp hzy'R)
                have hgood1 := mk_good_sub_B2 G x y hxy_ne R'' hB''conn x y (Or.inl ⟨rfl, rfl⟩) R0 hR0_agree hR0_ind
                  ⟨zy'v, hyzy', ⟨fun h => absurd h hyR0, fun h => absurd hzy'R h⟩⟩
                  (by rw [if_neg hyR0]; obtain ⟨k, hk⟩ := hBodd; exact ⟨k + 1, by omega⟩)
                let q : List V := qv.map Subtype.val ++ [y]
                have hq_len : q.length = qv.length + 1 := by simp [q]
                have hq_nd : q.Nodup := by
                  rw [List.nodup_append]
                  refine ⟨List.Nodup.map Subtype.val_injective hqnd, List.nodup_singleton y, ?_⟩
                  intro a ha b hb; rw [List.mem_singleton.mp hb]
                  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha; exact u.2.2
                have hq_get_l : ∀ i (hi : i < qv.length), q[i]'(by omega) = (qv[i]).1 := by
                  intro i hi; dsimp only [q]; rw [List.getElem_append_left (by simp; omega)]; simp
                have hq_get_last : q[q.length - 1]'(by omega) = y := by
                  dsimp only [q]; rw [List.getElem_append_right (by simp)]; simp
                refine lemma_rearranging G x zx' R0 hxR0 hzx'R hgood1 hzx'_eq q (by omega) hq_nd
                  (fun v hv => by
                    rcases List.mem_append.mp hv with hm | hm
                    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm; exact u.2.1
                    · rw [List.mem_singleton.mp hm]; exact hxy_ne.symm)
                  (fun v hv => by
                    rcases List.mem_append.mp hv with hm | hm
                    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm; exact fun e => hqnoa u hu (Subtype.ext e)
                    · rw [List.mem_singleton.mp hm]; exact hzx'_V''.2.symm)
                  (fun i hi => by
                    by_cases hiq : i + 1 < qv.length
                    · rw [hq_get_l i (by omega), hq_get_l (i + 1) hiq]
                      have hb := hqstep i hiq
                      exact ⟨hb.1, by simp only [hR0_agree]; exact hb.2⟩
                    · have hie : i = qv.length - 1 := by omega
                      have hi1 : i + 1 = q.length - 1 := by omega
                      rw [hq_get_l i (by omega)]
                      have hlast' : q[i + 1]'hi = y := by simpa [hi1] using hq_get_last
                      rw [hlast']
                      have hqi : qv[i]'(by omega) = zy'v := by simpa [hie] using hqe
                      rw [hqi]
                      exact ⟨hyzy'.symm, ⟨fun _ => hyR0, fun _ => hzy'R⟩⟩)
                  (by rw [hq_get_l 0 hqlen_pos, hq0]; exact hzx_notR0)
                  (by rw [hq_get_last]; exact hyR0)
                  (by rw [hq_get_l 0 hqlen_pos, hq0]; exact hxzx)
                  (by rw [hq_get_last]; exact hxy)
              · -- Outcome 2: `qv` from `zyv` to `zx'v` avoiding `zy'v` → append `x`
                have hqlen_pos : 0 < qv.length := List.length_pos_iff.mpr hqne
                have hq0 : qv[0] = zyv := by
                  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hqlen_pos] at hqhead; exact Option.some.inj hqhead
                have hqe : qv[qv.length - 1] = zx'v := by
                  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hqlast; exact Option.some.inj hqlast
                have hqlen_ge2 : 2 ≤ qv.length := by
                  by_contra hlt
                  have h1 : qv.length = 1 := by omega
                  have : zyv = zx'v := hq0.symm.trans (by simpa [h1] using hqe)
                  exact hzyR (this ▸ (hR0_agree zx'v).mp hzx'R)
                have hgood1 := mk_good_sub_B2 G x y hxy_ne R'' hB''conn y x (Or.inr ⟨rfl, rfl⟩) R0 hR0_agree hR0_ind
                  ⟨zx'v, hxzx', ⟨fun h => absurd h hxR0, fun h => absurd hzx'R h⟩⟩
                  (by rw [if_neg hxR0]; obtain ⟨k, hk⟩ := hBodd; exact ⟨k + 1, by omega⟩)
                let q : List V := qv.map Subtype.val ++ [x]
                have hq_len : q.length = qv.length + 1 := by simp [q]
                have hq_nd : q.Nodup := by
                  rw [List.nodup_append]
                  refine ⟨List.Nodup.map Subtype.val_injective hqnd, List.nodup_singleton x, ?_⟩
                  intro a ha b hb; rw [List.mem_singleton.mp hb]
                  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha; exact u.2.1
                have hq_get_l : ∀ i (hi : i < qv.length), q[i]'(by omega) = (qv[i]).1 := by
                  intro i hi; dsimp only [q]; rw [List.getElem_append_left (by simp; omega)]; simp
                have hq_get_last : q[q.length - 1]'(by omega) = x := by
                  dsimp only [q]; rw [List.getElem_append_right (by simp)]; simp
                refine lemma_rearranging G y zy' R0 hyR0 hzy'R hgood1 hzy'_eq q (by omega) hq_nd
                  (fun v hv => by
                    rcases List.mem_append.mp hv with hm | hm
                    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm; exact u.2.2
                    · rw [List.mem_singleton.mp hm]; exact hxy_ne)
                  (fun v hv => by
                    rcases List.mem_append.mp hv with hm | hm
                    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm; exact fun e => hqnob u hu (Subtype.ext e)
                    · rw [List.mem_singleton.mp hm]; exact hzy'_V''.1.symm)
                  (fun i hi => by
                    by_cases hiq : i + 1 < qv.length
                    · rw [hq_get_l i (by omega), hq_get_l (i + 1) hiq]
                      have hb := hqstep i hiq
                      exact ⟨hb.1, by simp only [hR0_agree]; exact hb.2⟩
                    · have hie : i = qv.length - 1 := by omega
                      have hi1 : i + 1 = q.length - 1 := by omega
                      rw [hq_get_l i (by omega)]
                      have hlast' : q[i + 1]'hi = x := by simpa [hi1] using hq_get_last
                      rw [hlast']
                      have hqi : qv[i]'(by omega) = zx'v := by simpa [hie] using hqe
                      rw [hqi]
                      exact ⟨hxzx'.symm, ⟨fun _ => hxR0, fun _ => hzx'R⟩⟩)
                  (by rw [hq_get_l 0 hqlen_pos, hq0]; exact fun h => hzyR ((hR0_agree zyv).mp h))
                  (by rw [hq_get_last]; exact hxR0)
                  (by rw [hq_get_l 0 hqlen_pos, hq0]; exact hyzy)
                  (by rw [hq_get_last]; exact hxy.symm)

/-- Case B2: `G.Adj x y`, `G[V \ {x, y}]` connected, `3 ≤ G.degree x`, `2 ≤ G.degree y`. -/
lemma case_deg_ge3 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (hxy : G.Adj x y)
    (hG''conn : (G.induce {v : V | v ≠ x ∧ v ≠ y}).Connected)
    (hdx : 3 ≤ G.degree x) (hdy : 2 ≤ G.degree y) :
    ∃ w : Sym2 V → ℕ, IsProper123 G w := by
  classical
  let V'' := {v : V // v ≠ x ∧ v ≠ y}
  let G'' : SimpleGraph V'' := G.induce {v : V | v ≠ x ∧ v ≠ y}
  let Nx : Set V'' := {u : V'' | G.Adj x u.1}
  let Ny : Set V'' := {u : V'' | G.Adj y u.1}
  have hNx_ne : Nx.Nonempty := by
    have hc : 2 ≤ ((G.neighborFinset x).erase y).card := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x y).mpr hxy), G.card_neighborFinset_eq_degree]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset x).erase y).card)
    have ⟨huy, hnb⟩ := Finset.mem_erase.mp hu
    have hxu := (G.mem_neighborFinset x u).mp hnb
    exact ⟨⟨u, ⟨(G.ne_of_adj hxu).symm, huy⟩⟩, hxu⟩
  have hNy_ne : Ny.Nonempty := by
    have hc : 1 ≤ ((G.neighborFinset y).erase x).card := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset y x).mpr hxy.symm), G.card_neighborFinset_eq_degree]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset y).erase x).card)
    have ⟨hux, hnb⟩ := Finset.mem_erase.mp hu
    have hyu := (G.mem_neighborFinset y u).mp hnb
    exact ⟨⟨u, ⟨hux, (G.ne_of_adj hyu).symm⟩⟩, hyu⟩
  obtain ⟨p, hpne, hpnd, hp0_Nx, hpe_Ny, hpadj, hpchord, hpnoA, hpnoB⟩ :=
    exists_shortest_path_between G'' hG''conn Nx Ny hNx_ne hNy_ne
  have hplen : 0 < p.length := List.length_pos_iff.mpr hpne
  obtain ⟨R'', hR''ind, hB''conn, hR''p⟩ := lemma_divide G'' hG''conn p hpne hpnd hpadj hpchord false
  have hR''p' : ∀ i (hi : i < p.length), p[i] ∈ R'' ↔ i % 2 = 1 := by
    intro i hi; simpa using hR''p i hi
  let R0 : Finset V := Finset.univ.filter (fun v => ∃ h : v ≠ x ∧ v ≠ y, (⟨v, h⟩ : V'') ∈ R'')
  have hR0_agree : ∀ v : V'', v.1 ∈ R0 ↔ v ∈ R'' := by
    intro v; simp only [R0, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨v.2, h⟩⟩
  have hxR0 : x ∉ R0 := by simp [R0]
  have hyR0 : y ∉ R0 := by simp [R0]
  have hR0_ind : ∀ u ∈ R0, ∀ v ∈ R0, ¬ G.Adj u v := by
    intro u hu v hv huv
    obtain ⟨hu', hu''⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hv', hv''⟩ := (Finset.mem_filter.mp hv).2
    exact hR''ind ⟨u, hu'⟩ hu'' ⟨v, hv'⟩ hv'' huv
  let zxv : V'' := p[0]
  let zyv : V'' := p[p.length - 1]
  have hzx_notR'' : zxv ∉ R'' := by
    have := hR''p' 0 hplen; simp only [Nat.zero_mod, zero_ne_one, iff_false] at this; exact this
  have hzx_notR0 : zxv.1 ∉ R0 := fun h => hzx_notR'' ((hR0_agree zxv).mp h)
  by_cases hBeven : Even (R''ᶜ : Finset V'').card
  · exact case_deg_ge3_even G x y hxy hdx hdy R'' hR''ind hB''conn hBeven
      R0 hR0_agree hxR0 hyR0 hR0_ind zxv zyv hp0_Nx hpe_Ny hzx_notR'' hzx_notR0
  · exact case_deg_ge3_odd G x y hxy p hpne hpnd hpadj hpnoA hpnoB
      R'' hR''ind hB''conn hR''p' (Nat.not_even_iff_odd.mp hBeven)
      R0 hR0_agree hxR0 hyR0 hR0_ind hp0_Nx hpe_Ny

/-- Theorem 1 (Keusch 2023): Every connected finite graph on at least 3 vertices has a proper
`{1, 2, 3}` edge weighting. -/
lemma exists_123_connected (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    ∃ w : Sym2 V → ℕ, IsProper123 G w := by
  classical
  by_cases hdeg1 : ∃ x : V, G.degree x = 1
  · obtain ⟨x, hx⟩ := hdeg1
    exact case_deg_one G hconn hcard x hx
  · push Not at hdeg1
    have hmin : ∀ v : V, 2 ≤ G.degree v := by
      intro v
      have hne : ∃ u : V, u ≠ v := by
        obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
        by_cases ha : a = v; exact ⟨b, fun e => hab (ha.trans e.symm)⟩; exact ⟨a, ha⟩
      obtain ⟨u, hu⟩ := hne
      obtain ⟨p⟩ := hconn.preconnected v u
      have hpos : 1 ≤ G.degree v := by
        cases p with
        | nil => exact absurd rfl hu
        | @cons _ z _ hvz _ =>
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨z, (G.mem_neighborFinset v z).mpr hvz⟩
      have hne1 := hdeg1 v
      omega
    obtain ⟨x, y, hxy, hG''conn⟩ := lemma_blocks G hconn hmin
    by_cases h22 : G.degree x = 2 ∧ G.degree y = 2
    · exact case_deg2_deg2 G x y hxy hG''conn h22.1 h22.2
    · by_cases hx3 : 3 ≤ G.degree x
      · exact case_deg_ge3 G x y hxy hG''conn hx3 (hmin y)
      · have hy3 : 3 ≤ G.degree y := by have := hmin x; have := hmin y; omega
        have hswap : (G.induce {v : V | v ≠ y ∧ v ≠ x}).Connected := by
          have hEq : {v : V | v ≠ y ∧ v ≠ x} = {v : V | v ≠ x ∧ v ≠ y} := by
            ext v; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
          rw [hEq]; exact hG''conn
        exact case_deg_ge3 G y x hxy.symm hswap hy3 (hmin x)

end FinalProofHelpers

end Keusch123

theorem OMA.solution : type_of% @OMA.S_mo_147407.main := by
  intro V _ _ G _ hnoK2
  obtain ⟨w, hw1, hw2⟩ := Keusch123.exists_123_of_connected Keusch123.exists_123_connected G hnoK2
  exact ⟨1, 2, 3, w, hw1, hw2⟩
