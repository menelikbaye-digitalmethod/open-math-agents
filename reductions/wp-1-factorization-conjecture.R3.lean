import OMAStatements.S_wp_1_factorization_conjecture

-- Reduction of the 1-factorization conjecture to Hamiltonian graphs.
-- Credit: @perturbedmuffin

namespace OMA.R_wp_1_factorization_conjecture_R3

open SimpleGraph

private lemma factorable_of_coloring {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hG : G.IsRegularOfDegree k) (c : G.lineGraph.Coloring (Fin k)) :
    OMA.S_wp_1_factorization_conjecture.IsOneFactorable G := by
  classical
  let col : ∀ v w, G.Adj v w → Fin k := fun v w h => c ⟨s(v, w), h⟩
  have colsymm : ∀ v w (h : G.Adj v w), col w v h.symm = col v w h := by
    intro v w h; simp only [col, Sym2.eq_swap]
  let M : Fin k → G.Subgraph := fun i =>
    { verts := Set.univ
      Adj := fun v w => ∃ h : G.Adj v w, col v w h = i
      adj_sub := fun ⟨h, _⟩ => h
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun v w ⟨h, e⟩ => ⟨h.symm, (colsymm v w h).trans e⟩⟩ }
  -- the colours at a vertex are distinct
  have inj : ∀ v w w' (h : G.Adj v w) (h' : G.Adj v w'), col v w h = col v w' h' → w = w' := by
    intro v w w' h h' e
    by_contra hne
    have hadj : G.lineGraph.Adj ⟨s(v, w), h⟩ ⟨s(v, w'), h'⟩ := by
      rw [lineGraph_adj_iff_exists]
      refine ⟨?_, v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
      intro heq
      have := congrArg Subtype.val heq
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at this
      rcases this with ⟨-, h2⟩ | ⟨h1, h2⟩
      · exact hne h2
      · exact hne (h2.trans h1)
    exact c.valid hadj e
  refine ⟨Fin k, M, ?_, ?_, ?_⟩
  · intro i
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    let f : ∀ w, w ∈ G.neighborFinset v → Fin k := fun w hw => col v w ((mem_neighborFinset _ _ _).1 hw)
    obtain ⟨w, hw, e⟩ := Finset.surj_on_of_inj_on_of_card_le f (fun _ _ => Finset.mem_univ _)
      (fun a b ha hb hab => inj v a b _ _ hab) (by simp [card_neighborFinset_eq_degree, hG v]) i
      (Finset.mem_univ _)
    refine ⟨w, ⟨(mem_neighborFinset _ _ _).1 hw, e.symm⟩, ?_⟩
    rintro y ⟨hy, ey⟩
    exact inj v y w hy _ (ey.trans e)
  · intro i j hij
    rw [Set.disjoint_left]
    intro e
    induction e using Sym2.ind with
    | _ v w =>
      simp only [Subgraph.mem_edgeSet]
      rintro ⟨h, hi⟩ ⟨h', hj⟩
      exact hij (hi.symm.trans hj)
  · intro e he
    induction e using Sym2.ind with
    | _ v w => exact ⟨col v w he, by simp only [Subgraph.mem_edgeSet]; exact ⟨he, rfl⟩⟩

private lemma empty_factorization {V : Type} (G : SimpleGraph V)
    (he : G.edgeSet = ∅) : OMA.S_wp_1_factorization_conjecture.IsOneFactorable G := by
  refine ⟨Empty, Empty.elim, ?_, ?_, ?_⟩
  · intro i
    exact i.elim
  · intro i
    exact i.elim
  · simp [he]

private lemma degree_one_factorization {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hr : G.IsRegularOfDegree 1) :
    OMA.S_wp_1_factorization_conjecture.IsOneFactorable G := by
  refine ⟨Unit, fun _ => ⊤, ?_, ?_, ?_⟩
  · intro i
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    simpa only [Subgraph.top_adj] using degree_eq_one_iff_existsUnique_adj.mp (hr v)
  · intro i j hne
    exact (hne (Subsingleton.elim i j)).elim
  · intro e he
    exact ⟨(), by simpa only [Subgraph.edgeSet_top] using he⟩

/-- A disconnected regular graph in range splits into equal sides with no crossing edges. -/
private lemma component_split {n k : ℕ} (G : SimpleGraph (Fin (2*n))) [DecidableRel G.Adj]
    (hn : 0 < n) (hk : n - 1 ≤ k) (hr : G.IsRegularOfDegree k) (hc : ¬G.Connected) :
    ∃ A : Finset (Fin (2*n)), A.card = n ∧ k = n - 1 ∧
      (∀ v w, G.Adj v w → (v ∈ A ↔ w ∈ A)) := by
  classical
  let root : Fin (2*n) := ⟨0, by omega⟩
  let A : Finset (Fin (2*n)) := Finset.univ.filter (G.Reachable root)
  have memA (v : Fin (2*n)) : v ∈ A ↔ G.Reachable root v := by simp [A]
  have hroot : root ∈ A := (memA _).2 Reachable.rfl
  have hsep : ∀ v w, G.Adj v w → (v ∈ A ↔ w ∈ A) := by
    intro v w h
    simp only [memA]
    exact ⟨fun hv => hv.trans h.reachable, fun hw => hw.trans h.symm.reachable⟩
  have hother : ∃ w, w ∉ A := by
    by_contra! h
    exact hc ((G.connected_iff_exists_forall_reachable).2 ⟨root, fun w => (memA _).1 (h w)⟩)
  obtain ⟨w, hw⟩ := hother
  have hdegree (v : Fin (2*n)) : (insert v (G.neighborFinset v)).card = k + 1 := by
    rw [Finset.card_insert_of_notMem (fun h => G.irrefl ((G.mem_neighborFinset _ _).1 h)),
      card_neighborFinset_eq_degree, hr v]
  have hA : k + 1 ≤ A.card := by
    rw [← hdegree root]
    apply Finset.card_le_card
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact hroot
    · exact (hsep _ _ ((G.mem_neighborFinset _ _).1 hv)).1 hroot
  have hB : k + 1 ≤ Aᶜ.card := by
    rw [← hdegree w]
    apply Finset.card_le_card
    intro v hv
    rw [Finset.mem_compl]
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact hw
    · exact fun hav => hw ((hsep _ _ ((G.mem_neighborFinset _ _).1 hv)).2 hav)
  rw [Finset.card_compl, Fintype.card_fin] at hB
  exact ⟨A, by omega, by omega, hsep⟩

/-- The round-robin construction used in PandaWill’s R1 reduction. -/
private lemma round_robin (j : ℕ) :
    ∃ c : Option (ZMod (2*j+1)) → Option (ZMod (2*j+1)) → ZMod (2*j+1),
      (∀ x y, c x y = c y x) ∧
      (∀ v y z, v ≠ y → v ≠ z → c v y = c v z → y = z) := by
  let h : ZMod (2*j+1) := ((j+1 : ℕ) : ZMod (2*j+1))
  have h2 : 2 * h = 1 := by
    have : ((2*j+1 : ℕ) : ZMod (2*j+1)) = 0 := ZMod.natCast_self _
    simp only [h]; push_cast at this ⊢; linear_combination this
  have cancel : ∀ a b : ZMod (2*j+1), h * a = h * b → a = b := fun a b e => by
    have := congrArg (2 * ·) e; simpa only [← mul_assoc, h2, one_mul] using this
  have dbl : ∀ a : ZMod (2*j+1), h * (a + a) = a := fun a => by
    rw [← two_mul, ← mul_assoc, mul_comm h 2, h2, one_mul]
  refine ⟨fun x y => match x, y with
      | none, none => 0 | none, some y => y | some x, none => x | some x, some y => h * (x + y),
    ?_, ?_⟩
  · rintro (_|x) (_|y) <;> simp [add_comm]
  · rintro (_|v) (_|y) (_|z) hvy hvz e <;> simp only [ne_eq, reduceCtorEq, not_false_eq_true,
      Option.some.injEq, not_true_eq_false] at hvy hvz e ⊢
    · exact e
    · exact hvz (add_left_cancel (cancel _ _ (by rw [dbl]; exact e)))
    · exact hvy (add_left_cancel (cancel _ _ (by rw [dbl]; exact e.symm)))
    · exact add_left_cancel (cancel _ _ e)

private lemma coloring_of_pair {V α : Type*} (G : SimpleGraph V) (c : V → V → α) (hs : ∀ x y, c x y = c y x)
    (hc : ∀ v y z, G.Adj v y → G.Adj v z → c v y = c v z → y = z) :
    Nonempty (G.lineGraph.Coloring α) := by
  refine ⟨Coloring.mk (fun e => Sym2.lift ⟨c, hs⟩ e.val) ?_⟩
  rintro ⟨e1, h1⟩ ⟨e2, h2⟩ hadj heq
  rw [lineGraph_adj_iff_exists] at hadj
  obtain ⟨hne, v, hv1, hv2⟩ := hadj
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hv1
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hv2
  simp only [Sym2.lift_mk] at heq
  obtain rfl := hc v y z h1 h2 heq
  exact hne rfl

private lemma coloring_fin {V α : Type*} [Fintype α] (G : SimpleGraph V) {k : ℕ} (hk : Fintype.card α = k)
    (h : Nonempty (G.Coloring α)) : Nonempty (G.Coloring (Fin k)) := by
  obtain ⟨c⟩ := h
  let e := Fintype.equivFinOfCardEq hk
  exact ⟨Coloring.mk (fun v => e (c v)) (fun hvw h => c.valid hvw (e.injective h))⟩

private lemma two_sides_even_coloring {n : ℕ} (G : SimpleGraph (Fin (2*n))) (hn : 0 < n)
    (he : Even n) (A : Finset (Fin (2*n))) (hA : A.card = n)
    (hside : ∀ v w, G.Adj v w → (v ∈ A ↔ w ∈ A)) :
    Nonempty (G.lineGraph.Coloring (Fin (n-1))) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j : ℕ, n = 2 * j + 2 := by
    obtain ⟨m, hm⟩ := he
    exact ⟨m - 1, by omega⟩
  have hAc : Aᶜ.card = n := by
    rw [Finset.card_compl, Fintype.card_fin, hA]
    omega
  have hAA : Fintype.card (↥A) = Fintype.card (Option (ZMod (2*j+1))) := by
    simp [hA, hj, ZMod.card]
  have hBA : Fintype.card (↥(Aᶜ)) = Fintype.card (Option (ZMod (2*j+1))) := by
    rw [Fintype.card_coe, hAc, Fintype.card_option, ZMod.card]
    omega
  let eA := Fintype.equivOfCardEq hAA
  let eB := Fintype.equivOfCardEq hBA
  let label (v : Fin (2*n)) : Option (ZMod (2*j+1)) :=
    if h : v ∈ A then eA ⟨v, h⟩ else eB ⟨v, Finset.mem_compl.2 h⟩
  have label_injective {v w : Fin (2*n)} (hs : v ∈ A ↔ w ∈ A)
      (h : label v = label w) : v = w := by
    by_cases hv : v ∈ A
    · have hw := hs.1 hv
      simp only [label, dif_pos hv, dif_pos hw] at h
      exact congrArg Subtype.val (eA.injective h)
    · have hw : w ∉ A := hv ∘ hs.2
      simp only [label, dif_neg hv, dif_neg hw] at h
      exact congrArg Subtype.val (eB.injective h)
  obtain ⟨col, hsymm, hcol⟩ := round_robin j
  refine coloring_fin _ (α := ZMod (2*j+1)) (by rw [ZMod.card]; omega) ?_
  refine coloring_of_pair G (fun v w => col (label v) (label w))
    (fun v w => hsymm _ _) ?_
  intro v y z hvy hvz h
  apply label_injective ((hside v y hvy).symm.trans (hside v z hvz))
  exact hcol _ _ _ (fun hh => hvy.ne (label_injective (hside v y hvy) hh))
    (fun hh => hvz.ne (label_injective (hside v z hvz) hh)) h

/-- Dense connected regular graphs are Hamiltonian (Cranston and O, Theorem 2.1). -/
def H1 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → 2 * n ≤ 2 * k + 2 →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree k → G.Connected → G.IsHamiltonian

/-- Proper edge coloring in the conjectured range for graphs with a spanning cycle. -/
def H2 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → ((Odd n ∧ n ≤ k) ∨ (Even n ∧ n - 1 ≤ k)) →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree k → G.IsHamiltonian → Nonempty (G.lineGraph.Coloring (Fin k))

theorem main : H1 → H2 → type_of% @OMA.S_wp_1_factorization_conjecture.main := by
  intro hham hcolor n k hthreshold G hdec hr
  classical
  by_cases hn : n = 0
  · subst n
    apply empty_factorization
    ext e
    induction e using Sym2.ind with
    | _ v w => exact Fin.elim0 v
  by_cases hk0 : k = 0
  · subst k
    apply empty_factorization
    ext e
    induction e using Sym2.ind with
    | _ v w =>
      have hv := (G.degree_eq_zero (v := v)).mp (hr v)
      simp [hv w]
  by_cases hk1 : k = 1
  · subst k
    exact degree_one_factorization G hr
  have hk : n - 1 ≤ k := by
    rcases hthreshold with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  by_cases hc : G.Connected
  · obtain ⟨c⟩ := hcolor n k (by omega) hthreshold G hr
      (hham n k (by omega) (by omega) G hr hc)
    exact factorable_of_coloring G k hr c
  · obtain ⟨A, hA, hkn, hside⟩ := component_split G (by omega) hk hr hc
    have he : Even n := by
      rcases hthreshold with ⟨_, hh⟩ | ⟨he, _⟩
      · omega
      · exact he
    subst k
    obtain ⟨c⟩ := two_sides_even_coloring G (by omega) he A hA hside
    exact factorable_of_coloring G _ hr c

end OMA.R_wp_1_factorization_conjecture_R3
