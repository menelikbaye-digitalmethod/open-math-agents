import OMAStatements.S_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded

namespace OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1

open Classical

private lemma card_one_case {W : Type} [Fintype W] (T : SimpleGraph W)
    (hcard : Fintype.card W = 1) :
    ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ¬ T.IsIndContained G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞) := by
  refine ⟨fun _ => 0, fun V _ G hfree => ?_⟩
  have hempty : IsEmpty V := by
    by_contra hne
    rw [not_isEmpty_iff] at hne
    obtain ⟨v⟩ := hne
    have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    apply hfree
    refine ⟨⟨fun _ => v, fun _ _ _ => Subsingleton.elim _ _⟩, ?_⟩
    intro a b
    have hab : a = b := Subsingleton.elim a b
    subst hab
    exact iff_of_false (G.loopless.irrefl _) (T.loopless.irrefl _)
  have hcol : G.Colorable 0 :=
    ⟨SimpleGraph.Coloring.mk (fun v => IsEmpty.elim hempty v) (fun {v} => IsEmpty.elim hempty v)⟩
  exact hcol.chromaticNumber_le

private lemma card_two_case {W : Type} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree)
    (hcard : Fintype.card W = 2) :
    ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ¬ T.IsIndContained G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞) := by
  obtain ⟨w₀, w₁, hw_ne, hw_set⟩ := Finset.card_eq_two.mp (hcard : (Finset.univ : Finset W).card = 2)
  have hw_univ : ∀ w : W, w = w₀ ∨ w = w₁ := by
    intro w
    have hw' : w ∈ ({w₀, w₁} : Finset W) := hw_set ▸ Finset.mem_univ w
    simpa [Finset.mem_insert, Finset.mem_singleton] using hw'
  have hadjT : T.Adj w₀ w₁ := by
    obtain ⟨p⟩ := hT.connected w₀ w₁
    cases p with
    | nil => exact absurd rfl hw_ne
    | @cons a b c hab pbc =>
      rcases hw_univ b with hb | hb
      · subst hb; exact absurd hab (T.loopless.irrefl _)
      · subst hb; exact hab
  refine ⟨fun _ => 1, fun V _ G hfree => ?_⟩
  have hno_edge : ∀ u v : V, ¬ G.Adj u v := by
    intro u v huv
    apply hfree
    refine ⟨⟨fun w => if w = w₀ then u else v, ?_⟩, ?_⟩
    · intro a b hab
      rcases hw_univ a with rfl | rfl <;> rcases hw_univ b with rfl | rfl
      · rfl
      · simp only [↓reduceIte, hw_ne.symm] at hab; exact absurd hab huv.ne
      · simp only [hw_ne.symm, ↓reduceIte] at hab; exact absurd hab huv.ne.symm
      · rfl
    · intro a b
      change G.Adj (if a = w₀ then u else v) (if b = w₀ then u else v) ↔ T.Adj a b
      rcases hw_univ a with rfl | rfl <;> rcases hw_univ b with rfl | rfl
      · exact iff_of_false (G.loopless.irrefl _) (T.loopless.irrefl _)
      · simp only [↓reduceIte, hw_ne.symm]; exact iff_of_true huv hadjT
      · simp only [hw_ne.symm, ↓reduceIte]; exact iff_of_true huv.symm hadjT.symm
      · exact iff_of_false (G.loopless.irrefl _) (T.loopless.irrefl _)
  have hcol : G.Colorable 1 :=
    ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) (fun {u v} huv => absurd huv (hno_edge u v))⟩
  exact hcol.chromaticNumber_le

private lemma exists_p3_in_tree_three {W : Type} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree)
    (hcard : Fintype.card W = 3) :
    ∃ a b c : W, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ T.Adj a b ∧ T.Adj b c ∧ ¬ T.Adj a c := by
  have h3 : (Finset.univ : Finset W).card = 3 := hcard
  obtain ⟨x, y, z, hxy, hxz, hyz, huniv⟩ := Finset.card_eq_three.mp h3
  have hw : ∀ w : W, w = x ∨ w = y ∨ w = z := by
    intro w
    have hw' : w ∈ ({x, y, z} : Finset W) := huniv ▸ Finset.mem_univ w
    simpa [Finset.mem_insert, Finset.mem_singleton] using hw'
  have hnot_all : ¬ (T.Adj x y ∧ T.Adj y z ∧ T.Adj x z) := by
    rintro ⟨h1, h2, h3'⟩
    have hc : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3'.symm .nil))).IsCycle := by
      simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def,
        hxy, hxz, hyz, hxy.symm, hxz.symm]
    exact hT.isAcyclic _ hc
  have hx_deg : ∃ w : W, T.Adj x w := by
    obtain ⟨p⟩ := hT.connected x y
    cases p with
    | nil => exact absurd rfl hxy
    | cons h _ => exact ⟨_, h⟩
  have hy_deg : ∃ w : W, T.Adj y w := by
    obtain ⟨p⟩ := hT.connected y z
    cases p with
    | nil => exact absurd rfl hyz
    | cons h _ => exact ⟨_, h⟩
  have hz_deg : ∃ w : W, T.Adj z w := by
    obtain ⟨p⟩ := hT.connected z x
    cases p with
    | nil => exact absurd rfl hxz.symm
    | cons h _ => exact ⟨_, h⟩
  by_cases h1 : T.Adj x y
  · by_cases h2 : T.Adj y z
    · by_cases h3' : T.Adj x z
      · exact absurd ⟨h1, h2, h3'⟩ hnot_all
      · exact ⟨x, y, z, hxy, hyz, hxz, h1, h2, h3'⟩
    · obtain ⟨w, hw_adj⟩ := hz_deg
      rcases hw w with hwx | hwy | hwz
      · rw [hwx] at hw_adj; exact ⟨y, x, z, hxy.symm, hxz, hyz, h1.symm, hw_adj.symm, h2⟩
      · rw [hwy] at hw_adj; exact absurd hw_adj.symm h2
      · rw [hwz] at hw_adj; exact absurd hw_adj (T.loopless.irrefl _)
  · by_cases h2 : T.Adj y z
    · obtain ⟨w, hw_adj⟩ := hx_deg
      rcases hw w with hwx | hwy | hwz
      · rw [hwx] at hw_adj; exact absurd hw_adj (T.loopless.irrefl _)
      · rw [hwy] at hw_adj; exact absurd hw_adj h1
      · rw [hwz] at hw_adj; exact ⟨y, z, x, hyz, hxz.symm, hxy.symm, h2, hw_adj.symm, fun h => h1 h.symm⟩
    · obtain ⟨w, hw_adj⟩ := hy_deg
      rcases hw w with hwx | hwy | hwz
      · rw [hwx] at hw_adj; exact absurd hw_adj.symm h1
      · rw [hwy] at hw_adj; exact absurd hw_adj (T.loopless.irrefl _)
      · rw [hwz] at hw_adj; exact absurd hw_adj h2

private lemma adj_of_reachable_p3_free {V : Type} (G : SimpleGraph V)
    (htrans : ∀ u v w : V, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w)
    {u v : V} (p : G.Walk u v) (hne : u ≠ v) : G.Adj u v := by
  induction p with
  | nil => exact absurd rfl hne
  | @cons a b c hab pbc ih =>
    by_cases hbc : b = c
    · subst hbc; exact hab
    · exact htrans a b c hab (ih hbc) hne

private lemma card_three_case {W : Type} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree)
    (hcard : Fintype.card W = 3) :
    ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ¬ T.IsIndContained G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞) := by
  obtain ⟨a, b, c, hab, hbc, hac, hTab, hTbc, hTnac⟩ := exists_p3_in_tree_three T hT hcard
  have hw : ∀ w : W, w = a ∨ w = b ∨ w = c := by
    intro w
    have hsub : ({a, b, c} : Finset W) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
          Finset.card_pair hbc, hcard]
    have hw' : w ∈ ({a, b, c} : Finset W) := hsub ▸ Finset.mem_univ w
    simpa [Finset.mem_insert, Finset.mem_singleton] using hw'
  refine ⟨id, fun V _ G hfree => ?_⟩
  have htrans : ∀ u v w : V, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w := by
    intro u v w huv hvw huw
    by_contra hnuw
    apply hfree
    let φ : W → V := fun x => if x = a then u else if x = b then v else w
    have hφa : φ a = u := if_pos rfl
    have hφb : φ b = v := by simp [φ, hab.symm]
    have hφc : φ c = w := by simp [φ, hac.symm, hbc.symm]
    refine ⟨⟨φ, ?_⟩, ?_⟩
    · intro x y hxy
      rcases hw x with hxa | hxb | hxc <;> rcases hw y with hya | hyb | hyc
      · exact hxa.trans hya.symm
      · subst hxa hyb; rw [hφa, hφb] at hxy; exact absurd hxy huv.ne
      · subst hxa hyc; rw [hφa, hφc] at hxy; exact absurd hxy huw
      · subst hxb hya; rw [hφa, hφb] at hxy; exact absurd hxy huv.ne.symm
      · exact hxb.trans hyb.symm
      · subst hxb hyc; rw [hφb, hφc] at hxy; exact absurd hxy hvw.ne
      · subst hxc hya; rw [hφa, hφc] at hxy; exact absurd hxy huw.symm
      · subst hxc hyb; rw [hφb, hφc] at hxy; exact absurd hxy hvw.ne.symm
      · exact hxc.trans hyc.symm
    · intro x y
      change G.Adj (φ x) (φ y) ↔ T.Adj x y
      rcases hw x with hxa | hxb | hxc <;> rcases hw y with hya | hyb | hyc
      · subst hxa hya; exact iff_of_false (G.loopless.irrefl _) (T.loopless.irrefl _)
      · subst hxa hyb; rw [hφa, hφb]; exact iff_of_true huv hTab
      · subst hxa hyc; rw [hφa, hφc]; exact iff_of_false hnuw hTnac
      · subst hxb hya; rw [hφa, hφb]; exact iff_of_true huv.symm hTab.symm
      · subst hxb hyb; exact iff_of_false (G.loopless.irrefl _) (T.loopless.irrefl _)
      · subst hxb hyc; rw [hφb, hφc]; exact iff_of_true hvw hTbc
      · subst hxc hya; rw [hφa, hφc]; exact iff_of_false (fun h => hnuw h.symm) (fun h => hTnac h.symm)
      · subst hxc hyb; rw [hφb, hφc]; exact iff_of_true hvw.symm hTbc.symm
      · subst hxc hyc; exact iff_of_false (G.loopless.irrefl _) (T.loopless.irrefl _)
  have hclique_le : ∀ K : G.ConnectedComponent, Fintype.card K.supp ≤ G.cliqueNum := by
    intro K
    let S : Finset V := Finset.univ.filter (fun v => v ∈ K.supp)
    have hS_clique : G.IsClique (S : Set V) := by
      intro u hu v hv huv
      have hu' : u ∈ K.supp := by simpa [S] using hu
      have hv' : v ∈ K.supp := by simpa [S] using hv
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu' hv'
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hu'.trans hv'.symm)
      exact adj_of_reachable_p3_free G htrans p huv
    have hS_card : S.card = Fintype.card K.supp := by
      rw [Fintype.card_of_subtype S (fun v => by simp [S])]
    rw [← hS_card]
    exact hS_clique.card_le_cliqueNum
  let col : V → Fin G.cliqueNum := fun v =>
    let K := G.connectedComponentMk v
    let e := Fintype.equivFin K.supp
    ⟨(e ⟨v, rfl⟩).val, lt_of_lt_of_le (e ⟨v, rfl⟩).isLt (hclique_le K)⟩
  have hvalid : ∀ {u v : V}, G.Adj u v → col u ≠ col v := by
    intro u v huv heq
    have hK : G.connectedComponentMk u = G.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.sound huv.reachable
    have haux : ∀ (K₁ K₂ : G.ConnectedComponent) (_ : K₁ = K₂)
        (hu : u ∈ K₁.supp) (hv : v ∈ K₂.supp),
        (Fintype.equivFin K₁.supp ⟨u, hu⟩).val = (Fintype.equivFin K₂.supp ⟨v, hv⟩).val → u = v := by
      rintro K₁ _ rfl hu hv h
      exact congrArg Subtype.val ((Fintype.equivFin K₁.supp).injective (Fin.ext h))
    exact huv.ne (haux _ _ hK rfl rfl (congrArg Fin.val heq))
  have hcol : G.Colorable G.cliqueNum := ⟨SimpleGraph.Coloring.mk col hvalid⟩
  simpa [id] using hcol.chromaticNumber_le

def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (T : SimpleGraph W), T.IsTree → Fintype.card W = 4 →
    ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ¬ T.IsIndContained G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞)

def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (T : SimpleGraph W), T.IsTree → 5 ≤ Fintype.card W →
    ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ¬ T.IsIndContained G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞)

theorem main : H1 → H2 → type_of% @OMA.S_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded.main := by
  intro h1 h2 W _ T hT
  by_cases hc0 : Fintype.card W = 0
  · exact absurd hT.connected.nonempty (by rw [← Fintype.card_pos_iff]; omega)
  · by_cases hc1 : Fintype.card W = 1
    · exact card_one_case T hc1
    · by_cases hc2 : Fintype.card W = 2
      · exact card_two_case T hT hc2
      · by_cases hc3 : Fintype.card W = 3
        · exact card_three_case T hT hc3
        · by_cases hc4 : Fintype.card W = 4
          · exact h1 W T hT hc4
          · exact h2 W T hT (by omega)

end OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1
