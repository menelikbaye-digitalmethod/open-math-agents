import OMAStatements.S_opg_complete_bipartite_subgraphs_of_perfect_graphs

open Finset SimpleGraph
open scoped Classical

namespace PerfectBicliqueProof

open OMA.S_opg_complete_bipartite_subgraphs_of_perfect_graphs

/-!
## Section 1: Basic Definitions and Odd Holes / Odd Antiholes in Perfect Graphs
-/

/-- An induced cycle of length `l` in a simple graph `G`. -/
def HasInducedCycle {V : Type*} (G : SimpleGraph V) (l : ℕ) : Prop :=
  ∃ f : Fin l → V, Function.Injective f ∧
    ∀ i j : Fin l, G.Adj (f i) (f j) ↔ ((i.1 + 1) % l = j.1 ∨ (j.1 + 1) % l = i.1)

lemma hasInducedCycle_of_induce {V : Type*} {G : SimpleGraph V} {S : Set V} {l : ℕ}
    (h : HasInducedCycle (G.induce S) l) : HasInducedCycle G l := by
  rcases h with ⟨f, hf, hadj⟩
  refine ⟨fun i => (f i).1, fun i j hij => hf (Subtype.ext hij), fun i j => ?_⟩
  exact hadj i j

private lemma mod_succ_eq {l : ℕ} (a : Fin l) :
    (a.1 + 1) % l = if a.1 + 1 = l then 0 else a.1 + 1 := by
  have ha := a.2
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Three vertices in a cycle of length `l ≥ 5` cannot form a triangle. -/
private lemma cycle_no_triangle {l : ℕ} (hl : 5 ≤ l) (a b c : Fin l)
    (hab : (a.1 + 1) % l = b.1 ∨ (b.1 + 1) % l = a.1)
    (hbc : (b.1 + 1) % l = c.1 ∨ (c.1 + 1) % l = b.1)
    (hca : (c.1 + 1) % l = a.1 ∨ (a.1 + 1) % l = c.1) : False := by
  have ha := a.2
  have hb := b.2
  have hc := c.2
  rw [mod_succ_eq a, mod_succ_eq b] at hab
  rw [mod_succ_eq b, mod_succ_eq c] at hbc
  rw [mod_succ_eq c, mod_succ_eq a] at hca
  split_ifs at hab hbc hca <;> omega

/-- Every clique in an induced cycle of length `l ≥ 5` has cardinality at most `2`. -/
private lemma cycle_clique_card_le_two {V : Type*} {G : SimpleGraph V} {l : ℕ} (hl : 5 ≤ l)
    {f : Fin l → V}
    (hadj : ∀ i j : Fin l, G.Adj (f i) (f j) ↔ ((i.1 + 1) % l = j.1 ∨ (j.1 + 1) % l = i.1))
    (t : Finset (Fin l)) (ht : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → G.Adj (f i) (f j)) :
    t.card ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h
  exact cycle_no_triangle hl a b c
    ((hadj a b).mp (ht a ha b hb hab))
    ((hadj b c).mp (ht b hb c hc hbc))
    ((hadj c a).mp (ht c hc a ha hac.symm))

/-- A perfect graph has no induced odd hole of length `2 * k + 1` for `k ≥ 2`. -/
lemma isPerfect_no_odd_hole {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hP : IsPerfect G) {k : ℕ} (hk : 2 ≤ k) : ¬ HasInducedCycle G (2 * k + 1) := by
  rintro ⟨f, hf, hadj⟩
  have hl5 : 5 ≤ 2 * k + 1 := by omega
  let S : Set V := Set.range f
  have hperf := hP S
  -- Step 1: cliqueNum (G.induce S) ≤ 2
  have hω : (G.induce S).cliqueNum ≤ 2 := by
    obtain ⟨t, ht_clq, ht_card⟩ := (G.induce S).exists_isNClique_cliqueNum
    rw [← ht_card]
    let pre : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun i => (⟨f i, ⟨i, rfl⟩⟩ : S) ∈ t)
    have hcard_eq : t.card = pre.card := by
      refine Finset.card_bij (fun x _ => (x.2).choose) ?_ ?_ ?_
      · intro x hx
        simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsub : (⟨f (x.2).choose, ⟨(x.2).choose, rfl⟩⟩ : S) = x := Subtype.ext (x.2).choose_spec
        rwa [hsub]
      · intro x _ y _ hxy
        apply Subtype.ext
        rw [← (x.2).choose_spec, ← (y.2).choose_spec, hxy]
      · intro i hi
        simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨⟨f i, ⟨i, rfl⟩⟩, hi, ?_⟩
        exact hf ((⟨f i, ⟨i, rfl⟩⟩ : S).2.choose_spec)
    rw [hcard_eq]
    refine cycle_clique_card_le_two hl5 hadj pre ?_
    intro i hi j hj hij
    simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hne : (⟨f i, ⟨i, rfl⟩⟩ : S) ≠ ⟨f j, ⟨j, rfl⟩⟩ := fun h => hij (hf (congrArg Subtype.val h))
    exact ht_clq hi hj hne
  -- Step 2: 3 ≤ (G.induce S).chromaticNumber
  have hχ : ((3 : ℕ) : ℕ∞) ≤ (G.induce S).chromaticNumber := by
    rw [SimpleGraph.le_chromaticNumber_iff_coloring]
    intro m col
    by_contra hm
    push Not at hm
    have hcol_adj : ∀ i j : Fin (2 * k + 1), ((i.1 + 1) % (2 * k + 1) = j.1) →
        col ⟨f i, ⟨i, rfl⟩⟩ ≠ col ⟨f j, ⟨j, rfl⟩⟩ := by
      intro i j hij
      apply col.valid
      exact (hadj i j).mpr (Or.inl hij)
    have hm_pos : 0 < m := by
      have := (col ⟨f ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩⟩).2
      omega
    have hne01 : col ⟨f ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩⟩ ≠
        col ⟨f ⟨1, by omega⟩, ⟨⟨1, by omega⟩, rfl⟩⟩ :=
      hcol_adj ⟨0, by omega⟩ ⟨1, by omega⟩ (by show (0 + 1) % (2 * k + 1) = 1; exact Nat.mod_eq_of_lt (by omega))
    have hm_eq2 : m = 2 := by
      by_contra hm1
      have : m = 1 := by omega
      subst this
      exact hne01 (Subsingleton.elim _ _)
    let c0 := col ⟨f ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩⟩
    have hpar : ∀ j : ℕ, (hj : j < 2 * k + 1) →
        (Even j → col ⟨f ⟨j, hj⟩, ⟨⟨j, hj⟩, rfl⟩⟩ = c0) ∧
        (Odd j → col ⟨f ⟨j, hj⟩, ⟨⟨j, hj⟩, rfl⟩⟩ ≠ c0) := by
      intro j
      induction j with
      | zero =>
        intro hj
        exact ⟨fun _ => rfl, fun h => by simp at h⟩
      | succ j ih =>
        intro hj
        have hj' : j < 2 * k + 1 := by omega
        obtain ⟨ihE, ihO⟩ := ih hj'
        have hstep : col ⟨f ⟨j, hj'⟩, ⟨⟨j, hj'⟩, rfl⟩⟩ ≠
            col ⟨f ⟨j + 1, hj⟩, ⟨⟨j + 1, hj⟩, rfl⟩⟩ :=
          hcol_adj ⟨j, hj'⟩ ⟨j + 1, hj⟩ (Nat.mod_eq_of_lt hj)
        constructor
        · intro hE
          have hO : Odd j := by
            rcases hE with ⟨r, hr⟩
            exact ⟨r - 1, by omega⟩
          have hj_ne : col ⟨f ⟨j, hj'⟩, ⟨⟨j, hj'⟩, rfl⟩⟩ ≠ c0 := ihO hO
          have h1 := (col ⟨f ⟨j, hj'⟩, ⟨⟨j, hj'⟩, rfl⟩⟩).2
          have h2 := (col ⟨f ⟨j + 1, hj⟩, ⟨⟨j + 1, hj⟩, rfl⟩⟩).2
          have h3 := c0.2
          apply Fin.ext
          have hv1 : (col ⟨f ⟨j, hj'⟩, ⟨⟨j, hj'⟩, rfl⟩⟩).1 ≠ c0.1 :=
            fun h => hj_ne (Fin.ext h)
          have hv2 : (col ⟨f ⟨j, hj'⟩, ⟨⟨j, hj'⟩, rfl⟩⟩).1 ≠
              (col ⟨f ⟨j + 1, hj⟩, ⟨⟨j + 1, hj⟩, rfl⟩⟩).1 :=
            fun h => hstep (Fin.ext h)
          omega
        · intro hO
          have hE : Even j := by
            rcases hO with ⟨r, hr⟩
            exact ⟨r, by omega⟩
          rw [← ihE hE]
          exact hstep.symm
    have h2k_eq : col ⟨f ⟨2 * k, by omega⟩, ⟨⟨2 * k, by omega⟩, rfl⟩⟩ = c0 :=
      (hpar (2 * k) (by omega)).1 ⟨k, by omega⟩
    have hwrap : col ⟨f ⟨2 * k, by omega⟩, ⟨⟨2 * k, by omega⟩, rfl⟩⟩ ≠ c0 :=
      hcol_adj ⟨2 * k, by omega⟩ ⟨0, by omega⟩ (Nat.mod_self (2 * k + 1))
    exact hwrap h2k_eq
  rw [hperf] at hχ
  have hχ' : 3 ≤ (G.induce S).cliqueNum := Nat.cast_le.mp hχ
  omega

/-- A perfect graph has no induced odd antihole of length `2 * k + 1` for `k ≥ 2`. -/
lemma isPerfect_no_odd_antihole {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hP : IsPerfect G) {k : ℕ} (hk : 2 ≤ k) : ¬ HasInducedCycle Gᶜ (2 * k + 1) := by
  rintro ⟨f, hf, hadj⟩
  have hl5 : 5 ≤ 2 * k + 1 := by omega
  let S : Set V := Set.range f
  have hperf := hP S
  -- Step 1: cliqueNum (G.induce S) ≤ k
  have hω : (G.induce S).cliqueNum ≤ k := by
    obtain ⟨t, ht_clq, ht_card⟩ := (G.induce S).exists_isNClique_cliqueNum
    rw [← ht_card]
    let I : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun i => (⟨f i, ⟨i, rfl⟩⟩ : S) ∈ t)
    have hcard_eq : t.card = I.card := by
      refine Finset.card_bij (fun x _ => (x.2).choose) ?_ ?_ ?_
      · intro x hx
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsub : (⟨f (x.2).choose, ⟨(x.2).choose, rfl⟩⟩ : S) = x := Subtype.ext (x.2).choose_spec
        rwa [hsub]
      · intro x _ y _ hxy
        apply Subtype.ext
        rw [← (x.2).choose_spec, ← (y.2).choose_spec, hxy]
      · intro i hi
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨⟨f i, ⟨i, rfl⟩⟩, hi, hf ((⟨f i, ⟨i, rfl⟩⟩ : S).2.choose_spec)⟩
    rw [hcard_eq]
    let sh : Fin (2 * k + 1) ↪ Fin (2 * k + 1) :=
      ⟨fun i => ⟨(i.1 + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩, by
        intro i j hij
        have hval : (i.1 + 1) % (2 * k + 1) = (j.1 + 1) % (2 * k + 1) := congrArg Fin.val hij
        rw [mod_succ_eq i, mod_succ_eq j] at hval
        apply Fin.ext
        have hi := i.2
        have hj := j.2
        split_ifs at hval <;> omega⟩
    have hdisj : Disjoint I (I.map sh) := by
      rw [Finset.disjoint_left]
      intro j hjI hjS
      rw [Finset.mem_map] at hjS
      rcases hjS with ⟨i, hiI, rfl⟩
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hjI hiI
      have hne : i ≠ sh i := by
        intro heq
        have hv : i.1 = (i.1 + 1) % (2 * k + 1) := congrArg Fin.val heq
        rw [mod_succ_eq i] at hv
        have hi := i.2
        split_ifs at hv <;> omega
      have hneS : (⟨f i, ⟨i, rfl⟩⟩ : S) ≠ ⟨f (sh i), ⟨sh i, rfl⟩⟩ :=
        fun h => hne (hf (congrArg Subtype.val h))
      have hadjG : G.Adj (f i) (f (sh i)) := ht_clq hiI hjI hneS
      have hadjGc : Gᶜ.Adj (f i) (f (sh i)) := (hadj i (sh i)).mpr (Or.inl rfl)
      exact hadjGc.2 hadjG
    have hunion : (I ∪ I.map sh).card ≤ 2 * k + 1 := by
      calc (I ∪ I.map sh).card ≤ (Finset.univ : Finset (Fin (2 * k + 1))).card :=
            Finset.card_le_univ _
        _ = 2 * k + 1 := Finset.card_fin (2 * k + 1)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map] at hunion
    omega
  -- Step 2: k + 1 ≤ (G.induce S).chromaticNumber
  have hχ : ((k + 1 : ℕ) : ℕ∞) ≤ (G.induce S).chromaticNumber := by
    rw [SimpleGraph.le_chromaticNumber_iff_coloring]
    intro m col
    by_contra hm
    push Not at hm
    have hclass : ∀ c : Fin m,
        (Finset.univ.filter (fun i : Fin (2 * k + 1) => col ⟨f i, ⟨i, rfl⟩⟩ = c)).card ≤ 2 := by
      intro c
      refine cycle_clique_card_le_two hl5 hadj _ ?_
      intro i hi j hj hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      refine ⟨fun h => hij (hf h), fun hadjG => ?_⟩
      have hne : col ⟨f i, ⟨i, rfl⟩⟩ ≠ col ⟨f j, ⟨j, rfl⟩⟩ := col.valid hadjG
      exact hne (hi.trans hj.symm)
    have hsum : 2 * k + 1 ≤ 2 * m := by
      have hpart : 2 * k + 1 = ∑ c : Fin m,
          (Finset.univ.filter (fun i : Fin (2 * k + 1) => col ⟨f i, ⟨i, rfl⟩⟩ = c)).card := by
        rw [← Finset.card_biUnion]
        · have : Finset.univ.biUnion
              (fun c : Fin m =>
                Finset.univ.filter (fun i : Fin (2 * k + 1) => col ⟨f i, ⟨i, rfl⟩⟩ = c)) =
              (Finset.univ : Finset (Fin (2 * k + 1))) := by
            ext i
            simp
          rw [this, Finset.card_fin]
        · intro c₁ _ c₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro i h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
      calc 2 * k + 1 = ∑ c : Fin m,
            (Finset.univ.filter (fun i : Fin (2 * k + 1) => col ⟨f i, ⟨i, rfl⟩⟩ = c)).card := hpart
        _ ≤ ∑ _c : Fin m, 2 := Finset.sum_le_sum (fun c _ => hclass c)
        _ = 2 * m := by simp [mul_comm]
    omega
  rw [hperf] at hχ
  have hχ' : k + 1 ≤ (G.induce S).cliqueNum := Nat.cast_le.mp hχ
  omega

/-!
## Section 2: Sparsity, Coherence, and Rodl's Theorem for C5-Free Graphs
-/

/-- A graph is `η`-sparse if every vertex has degree strictly less than `η * |V|`. -/
def IsSparse {V : Type*} [Fintype V] (G : SimpleGraph V) (η : ℝ) : Prop :=
  ∀ v : V, ((Finset.univ.filter (G.Adj v)).card : ℝ) < η * Fintype.card V

/-- A graph is `(α, β)`-coherent if it has no disjoint anticomplete pair of sizes `≥ α` and `≥ β`. -/
def IsCoherent {V : Type*} [Fintype V] (G : SimpleGraph V) (α β : ℝ) : Prop :=
  ∀ A B : Finset V, Disjoint A B → (∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) →
    (A.card : ℝ) < α ∨ (B.card : ℝ) < β

lemma isSparse_mono {V : Type*} [Fintype V] {G : SimpleGraph V} {η₁ η₂ : ℝ}
    (h : η₁ ≤ η₂) (hG : IsSparse G η₁) : IsSparse G η₂ := by
  intro v
  exact (hG v).trans_le (by gcongr)

/-- Two-color Ramsey theorem with the binomial bound `C(a + b - 2, a - 1)`. -/
private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop) :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint, Finset.filter_union_filter_not_eq]
  rw [Finset.disjoint_left]
  intro x h1 h2
  exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

private lemma edgeDensity_cast {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    (G.edgeDensity A B : ℝ) = ((G.interedges A B).card : ℝ) / ((A.card : ℝ) * (B.card : ℝ)) := by
  simp [SimpleGraph.edgeDensity, Rel.edgeDensity, SimpleGraph.interedges]

private lemma ramsey_two_color {α : Type*} (R : α → α → Prop)
    (hR : ∀ x y, R x y → R y x) :
    ∀ n a b : ℕ, a + b = n → 1 ≤ a → 1 ≤ b →
      ∀ S : Finset α, Nat.choose (a + b - 2) (a - 1) ≤ S.card →
        (∃ A ⊆ S, A.card = a ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → R x y) ∨
        (∃ B ⊆ S, B.card = b ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ R x y) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hab ha hb S hS
    by_cases ha1 : a = 1
    · subst ha1
      have hpos : 0 < S.card := by
        have hc : Nat.choose (1 + b - 2) 0 = 1 := Nat.choose_zero_right _
        rw [Nat.sub_self, hc] at hS
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      left
      refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, Finset.card_singleton x, ?_⟩
      intro u hu v hv huv
      simp only [Finset.mem_singleton] at hu hv
      exact (huv (hu.trans hv.symm)).elim
    · by_cases hb1 : b = 1
      · subst hb1
        have hpos : 0 < S.card := by
          have hc : Nat.choose (a + 1 - 2) (a - 1) = 1 := by
            have : a + 1 - 2 = a - 1 := by omega
            rw [this, Nat.choose_self]
          rw [hc] at hS
          omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        right
        refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, Finset.card_singleton x, ?_⟩
        intro u hu v hv huv
        simp only [Finset.mem_singleton] at hu hv
        exact (huv (hu.trans hv.symm)).elim
      · have ha2 : 2 ≤ a := by omega
        have hb2 : 2 ≤ b := by omega
        have hchoose : Nat.choose (a + b - 2) (a - 1) =
            Nat.choose (a + b - 3) (a - 2) + Nat.choose (a + b - 3) (a - 1) := by
          have h1 : a + b - 2 = (a + b - 3) + 1 := by omega
          have h2 : a - 1 = (a - 2) + 1 := by omega
          rw [h1, h2, Nat.choose_succ_succ]
        have hpos_c1 : 0 < Nat.choose (a + b - 3) (a - 2) :=
          Nat.choose_pos (by omega)
        have hpos_S : 0 < S.card := by omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos_S
        let S' := S.erase x
        let S₁ := S'.filter (R x)
        let S₂ := S'.filter (fun y => ¬ R x y)
        have hcard_S' : S'.card = S.card - 1 := Finset.card_erase_of_mem hx
        have hsplit : S₁.card + S₂.card = S'.card :=
          card_filter_add_card_filter_not S' (R x)
        have hcase : Nat.choose ((a - 1) + b - 2) ((a - 1) - 1) ≤ S₁.card ∨
            Nat.choose (a + (b - 1) - 2) (a - 1) ≤ S₂.card := by
          have e1 : (a - 1) + b - 2 = a + b - 3 := by omega
          have e2 : (a - 1) - 1 = a - 2 := by omega
          have e3 : a + (b - 1) - 2 = a + b - 3 := by omega
          rw [e1, e2, e3]
          omega
        rcases hcase with h1 | h2
        · rcases ih (n - 1) (by omega) (a - 1) b (by omega) (by omega) hb S₁ h1 with
              ⟨A, hAS₁, hAc, hAR⟩ | ⟨B, hBS₁, hBc, hBR⟩
          · left
            have hxA : x ∉ A := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hAS₁ h)).1).1 rfl
            refine ⟨insert x A, ?_, ?_, ?_⟩
            · intro u hu
              rcases Finset.mem_insert.mp hu with rfl | huA
              · exact hx
              · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hAS₁ huA)).1
            · rw [Finset.card_insert_of_notMem hxA, hAc]; omega
            · intro u hu v hv huv
              rcases Finset.mem_insert.mp hu with rfl | huA <;>
                rcases Finset.mem_insert.mp hv with rfl | hvA
              · exact (huv rfl).elim
              · exact (Finset.mem_filter.mp (hAS₁ hvA)).2
              · exact hR _ _ (Finset.mem_filter.mp (hAS₁ huA)).2
              · exact hAR u huA v hvA huv
          · right
            exact ⟨B, fun u hu => Finset.mem_of_mem_erase (Finset.mem_filter.mp (hBS₁ hu)).1, hBc, hBR⟩
        · rcases ih (n - 1) (by omega) a (b - 1) (by omega) ha (by omega) S₂ h2 with
              ⟨A, hAS₂, hAc, hAR⟩ | ⟨B, hBS₂, hBc, hBR⟩
          · left
            exact ⟨A, fun u hu => Finset.mem_of_mem_erase (Finset.mem_filter.mp (hAS₂ hu)).1, hAc, hAR⟩
          · right
            have hxB : x ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hBS₂ h)).1).1 rfl
            refine ⟨insert x B, ?_, ?_, ?_⟩
            · intro u hu
              rcases Finset.mem_insert.mp hu with rfl | huB
              · exact hx
              · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hBS₂ huB)).1
            · rw [Finset.card_insert_of_notMem hxB, hBc]; omega
            · intro u hu v hv huv
              rcases Finset.mem_insert.mp hu with rfl | huB <;>
                rcases Finset.mem_insert.mp hv with rfl | hvB
              · exact (huv rfl).elim
              · exact (Finset.mem_filter.mp (hBS₂ hvB)).2
              · intro hvu; exact (Finset.mem_filter.mp (hBS₂ huB)).2 (hR _ _ hvu)
              · exact hBR u huB v hvB huv

/-- Extract `M₀` pairwise `ε`-uniform parts from an `ε`-uniform partition. -/
private lemma exists_uniform_clique {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) {ε : ℝ} (hε : 0 < ε)
    (hU : P.IsUniform G ε) (M₀ : ℕ) (hM : 4 * M₀ ≤ P.parts.card)
    (hεM : 8 * (M₀ : ℝ) * ε < 1) :
    ∃ S ⊆ P.parts, S.card = M₀ ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.IsUniform ε u v := by
  let m := P.parts.card
  let badNbr (u : Finset V) : Finset (Finset V) :=
    P.parts.filter (fun v => v ≠ u ∧ ¬ G.IsUniform ε u v)
  -- Sum of bad degrees equals cardinality of P.nonUniforms G ε
  have hsum_bad : ∑ u ∈ P.parts, (badNbr u).card = (P.nonUniforms G ε).card := by
    have hbi : P.nonUniforms G ε = P.parts.biUnion
        (fun u => (badNbr u).map ⟨(u, ·), Prod.mk_right_injective u⟩) := by
      ext ⟨u, v⟩
      simp only [Finpartition.mk_mem_nonUniforms, Finset.mem_biUnion, Finset.mem_map,
        Function.Embedding.coeFn_mk, Prod.mk.injEq, badNbr, Finset.mem_filter]
      constructor
      · rintro ⟨hu, hv, huv, hnu⟩
        exact ⟨u, hu, v, ⟨hv, huv.symm, hnu⟩, rfl, rfl⟩
      · rintro ⟨u', hu', v', ⟨hv', hvu', hnu'⟩, rfl, rfl⟩
        exact ⟨hu', hv', hvu'.symm, hnu'⟩
    rw [hbi, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro u _
      exact (Finset.card_map _).symm
    · intro u₁ _ u₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      rw [Finset.mem_map] at h1 h2
      rcases h1 with ⟨_, _, h1eq⟩
      rcases h2 with ⟨_, _, h2eq⟩
      have heq1 : u₁ = a := congrArg Prod.fst h1eq
      have heq2 : u₂ = a := congrArg Prod.fst h2eq
      exact hne (heq1.trans heq2.symm)
  have hsum_le : (∑ u ∈ P.parts, ((badNbr u).card : ℝ)) ≤ (m : ℝ) * (m : ℝ) * ε := by
    have h1 : (∑ u ∈ P.parts, ((badNbr u).card : ℝ)) = ((P.nonUniforms G ε).card : ℝ) := by
      rw [← Nat.cast_sum, hsum_bad]
    rw [h1]
    have h2 : ((P.nonUniforms G ε).card : ℝ) ≤ ((m * (m - 1) : ℕ) : ℝ) * ε := hU
    have h3 : ((m * (m - 1) : ℕ) : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
      rw [Nat.cast_mul]
      gcongr
      exact Nat.cast_le.mpr (Nat.sub_le m 1)
    exact h2.trans (mul_le_mul_of_nonneg_right h3 hε.le)
  -- Filter to parts with bad degree < 2 * m * ε
  let Good := P.parts.filter (fun u => ((badNbr u).card : ℝ) < 2 * (m : ℝ) * ε)
  let Bad := P.parts.filter (fun u => ¬ ((badNbr u).card : ℝ) < 2 * (m : ℝ) * ε)
  have hBad_card : (Bad.card : ℝ) ≤ (m : ℝ) / 2 := by
    by_cases hm0 : m = 0
    · have : Bad = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        have : u ∈ P.parts := (Finset.mem_filter.mp hu).1
        have : 0 < P.parts.card := Finset.card_pos.mpr ⟨u, this⟩
        omega
      simp [this, hm0]
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hmarkov : (Bad.card : ℝ) * (2 * (m : ℝ) * ε) ≤
          ∑ u ∈ Bad, ((badNbr u).card : ℝ) := by
        calc (Bad.card : ℝ) * (2 * (m : ℝ) * ε)
            = ∑ _u ∈ Bad, (2 * (m : ℝ) * ε) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ u ∈ Bad, ((badNbr u).card : ℝ) := by
            apply Finset.sum_le_sum
            intro u hu
            have hnot := (Finset.mem_filter.mp hu).2
            linarith
      have hsub : ∑ u ∈ Bad, ((badNbr u).card : ℝ) ≤ ∑ u ∈ P.parts, ((badNbr u).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.cast_nonneg _)
      have hprod : (Bad.card : ℝ) * (2 * (m : ℝ) * ε) ≤ (m : ℝ) * (m : ℝ) * ε :=
        hmarkov.trans (hsub.trans hsum_le)
      have hpos_fac : 0 < 2 * (m : ℝ) * ε := by positivity
      nlinarith
  have hGood_card : (m : ℝ) / 2 ≤ Good.card := by
    have hsplit : Good.card + Bad.card = m := card_filter_add_card_filter_not P.parts _
    have hsplitR : (Good.card : ℝ) + (Bad.card : ℝ) = (m : ℝ) := by exact_mod_cast hsplit
    linarith
  -- Greedily pick k parts from Good pairwise ε-uniform
  suffices hgreed : ∀ k ≤ M₀, ∃ S ⊆ Good, S.card = k ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.IsUniform ε u v by
    obtain ⟨S, hSG, hSc, hSU⟩ := hgreed M₀ le_rfl
    exact ⟨S, hSG.trans (Finset.filter_subset _ _), hSc, hSU⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨∅, Finset.empty_subset _, Finset.card_empty, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨S, hSG, hSc, hSU⟩ := ih (by omega)
    let Forb := S ∪ S.biUnion badNbr
    have hForb_lt : (Forb.card : ℝ) < Good.card := by
      have h1 : Forb.card ≤ S.card + (S.biUnion badNbr).card := Finset.card_union_le _ _
      have h2 : (S.biUnion badNbr).card ≤ ∑ u ∈ S, (badNbr u).card := Finset.card_biUnion_le
      have h3 : (∑ u ∈ S, ((badNbr u).card : ℝ)) ≤ (k : ℝ) * (2 * (m : ℝ) * ε) := by
        calc ∑ u ∈ S, ((badNbr u).card : ℝ)
            ≤ ∑ _u ∈ S, (2 * (m : ℝ) * ε) := by
              apply Finset.sum_le_sum
              intro u hu
              exact le_of_lt (Finset.mem_filter.mp (hSG hu)).2
          _ = (S.card : ℝ) * (2 * (m : ℝ) * ε) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = (k : ℝ) * (2 * (m : ℝ) * ε) := by rw [hSc]
      have hForb_le : (Forb.card : ℝ) ≤ (k : ℝ) + (k : ℝ) * (2 * (m : ℝ) * ε) := by
        have h12 : Forb.card ≤ k + ∑ u ∈ S, (badNbr u).card := by omega
        have h12R : (Forb.card : ℝ) ≤ (k : ℝ) + ∑ u ∈ S, ((badNbr u).card : ℝ) := by
          exact_mod_cast h12
        linarith
      have hk_lt : (k : ℝ) < M₀ := Nat.cast_lt.mpr (by omega)
      have hM_le : 4 * (M₀ : ℝ) ≤ m := by exact_mod_cast hM
      have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h1_bound : (k : ℝ) < (m : ℝ) / 4 := by linarith
      have h2_bound : (k : ℝ) * (2 * (m : ℝ) * ε) ≤ (m : ℝ) / 4 := by
        have hkm : (k : ℝ) ≤ (M₀ : ℝ) := le_of_lt hk_lt
        have h2mε_nonneg : 0 ≤ 2 * (m : ℝ) * ε := by positivity
        calc (k : ℝ) * (2 * (m : ℝ) * ε)
            ≤ (M₀ : ℝ) * (2 * (m : ℝ) * ε) := mul_le_mul_of_nonneg_right hkm h2mε_nonneg
          _ = (m : ℝ) * (2 * (M₀ : ℝ) * ε) := by ring
          _ ≤ (m : ℝ) * (1 / 4) := by
            apply mul_le_mul_of_nonneg_left (by linarith) hm_nonneg
          _ = (m : ℝ) / 4 := by ring
      linarith
    have hdiff_pos : 0 < (Good \ Forb).card := by
      by_contra h0
      have hle : Good.card ≤ Forb.card := by
        have := Finset.card_sdiff_add_card_inter Good Forb
        have hinter : (Good ∩ Forb).card ≤ Forb.card := Finset.card_le_card Finset.inter_subset_right
        omega
      have hleR : (Good.card : ℝ) ≤ Forb.card := Nat.cast_le.mpr hle
      linarith
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hdiff_pos
    rw [Finset.mem_sdiff] at hw
    rcases hw with ⟨hwG, hwF⟩
    have hwS : w ∉ S := fun h => hwF (Finset.mem_union_left _ h)
    refine ⟨insert w S, Finset.insert_subset hwG hSG, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hwS, hSc]
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | huS <;>
        rcases Finset.mem_insert.mp hv with rfl | hvS
      · exact (huv rfl).elim
      · apply SimpleGraph.IsUniform.symm
        by_contra hnu
        apply hwF
        apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        exact ⟨v, hvS, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hwG).1, huv, hnu⟩⟩
      · by_contra hnu
        apply hwF
        apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        exact ⟨u, huS, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hwG).1, huv.symm, hnu⟩⟩
      · exact hSU u huS v hvS huv

/-- Counting interedges by summing degrees from the left side. -/
private lemma card_interedges_eq_sum {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    (G.interedges A B).card = ∑ a ∈ A, (B.filter (G.Adj a)).card := by
  change (Rel.interedges G.Adj A B).card = _
  rw [Rel.interedges_eq_biUnion, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro a _
    exact Finset.card_map _
  · intro a₁ _ a₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    rw [Finset.mem_map] at h1 h2
    rcases h1 with ⟨_, _, h1e⟩
    rcases h2 with ⟨_, _, h2e⟩
    exact hne ((congrArg Prod.fst h1e).trans (congrArg Prod.fst h2e).symm)

/-- In an `ε`-uniform pair `(A, B)`, fewer than `ε |A|` vertices in `A` have low degree into `B'`. -/
private lemma regularity_bad_deg_lt {V : Type*} (G : SimpleGraph V) {ε : ℝ}
    {A B B' : Finset V} (hU : G.IsUniform ε A B) (hA_pos : 0 < A.card) (hB' : B' ⊆ B)
    (hB'_card : (B.card : ℝ) * ε ≤ B'.card) (hB'_pos : 0 < B'.card) :
    ((A.filter (fun a => ((B'.filter (G.Adj a)).card : ℝ) <
      ((G.edgeDensity A B : ℝ) - ε) * B'.card)).card : ℝ) < A.card * ε := by
  let A' := A.filter (fun a => ((B'.filter (G.Adj a)).card : ℝ) <
    ((G.edgeDensity A B : ℝ) - ε) * B'.card)
  by_contra h
  push Not at h
  have hε_pos : 0 < ε := hU.pos
  have hA'_pos : (0 : ℝ) < A'.card := by
    have : (0 : ℝ) < A.card * ε := by positivity
    linarith
  have hA'_ne : A'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hA'_pos)
  have hB'_posR : (0 : ℝ) < B'.card := Nat.cast_pos.mpr hB'_pos
  have hspec := hU (Finset.filter_subset _ _) hB' h hB'_card
  have hsum : ((G.interedges A' B').card : ℝ) <
      (A'.card : ℝ) * (((G.edgeDensity A B : ℝ) - ε) * B'.card) := by
    rw [card_interedges_eq_sum, Nat.cast_sum]
    calc ∑ a ∈ A', ((B'.filter (G.Adj a)).card : ℝ)
        < ∑ _a ∈ A', (((G.edgeDensity A B : ℝ) - ε) * B'.card) := by
          apply Finset.sum_lt_sum_of_nonempty hA'_ne
          intro a ha
          exact (Finset.mem_filter.mp ha).2
      _ = (A'.card : ℝ) * (((G.edgeDensity A B : ℝ) - ε) * B'.card) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hdens : (G.edgeDensity A' B' : ℝ) =
      ((G.interedges A' B').card : ℝ) / ((A'.card : ℝ) * (B'.card : ℝ)) :=
    edgeDensity_cast G A' B'
  have hlt : (G.edgeDensity A' B' : ℝ) < (G.edgeDensity A B : ℝ) - ε := by
    rw [hdens, div_lt_iff₀ (mul_pos hA'_pos hB'_posR)]
    linarith
  have habs := abs_lt.mp hspec
  linarith

/-- In an `ε`-uniform pair `(A, B)`, fewer than `ε |A|` vertices in `A` have few non-neighbors in `B'`. -/
private lemma regularity_bad_nondeg_lt {V : Type*} (G : SimpleGraph V) {ε : ℝ}
    {A B B' : Finset V} (hU : G.IsUniform ε A B) (hA_pos : 0 < A.card) (hB' : B' ⊆ B)
    (hB'_card : (B.card : ℝ) * ε ≤ B'.card) (hB'_pos : 0 < B'.card) :
    ((A.filter (fun a => ((B'.filter (fun b => ¬ G.Adj a b)).card : ℝ) <
      (1 - (G.edgeDensity A B : ℝ) - ε) * B'.card)).card : ℝ) < A.card * ε := by
  let A' := A.filter (fun a => ((B'.filter (fun b => ¬ G.Adj a b)).card : ℝ) <
    (1 - (G.edgeDensity A B : ℝ) - ε) * B'.card)
  by_contra h
  push Not at h
  have hε_pos : 0 < ε := hU.pos
  have hA'_pos : (0 : ℝ) < A'.card := by
    have : (0 : ℝ) < A.card * ε := by positivity
    linarith
  have hA'_ne : A'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hA'_pos)
  have hB'_posR : (0 : ℝ) < B'.card := Nat.cast_pos.mpr hB'_pos
  have hspec := hU (Finset.filter_subset _ _) hB' h hB'_card
  have hsum : (A'.card : ℝ) * (((G.edgeDensity A B : ℝ) + ε) * B'.card) <
      ((G.interedges A' B').card : ℝ) := by
    rw [card_interedges_eq_sum, Nat.cast_sum]
    calc (A'.card : ℝ) * (((G.edgeDensity A B : ℝ) + ε) * B'.card)
        = ∑ _a ∈ A', (((G.edgeDensity A B : ℝ) + ε) * B'.card) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ a ∈ A', ((B'.filter (G.Adj a)).card : ℝ) := by
          apply Finset.sum_lt_sum_of_nonempty hA'_ne
          intro a ha
          have hbad := (Finset.mem_filter.mp ha).2
          have hsplit : (B'.filter (G.Adj a)).card + (B'.filter (fun b => ¬ G.Adj a b)).card =
              B'.card := card_filter_add_card_filter_not B' (G.Adj a)
          have hsplitR : ((B'.filter (G.Adj a)).card : ℝ) +
              ((B'.filter (fun b => ¬ G.Adj a b)).card : ℝ) = (B'.card : ℝ) := by
            exact_mod_cast hsplit
          linarith
  have hdens : (G.edgeDensity A' B' : ℝ) =
      ((G.interedges A' B').card : ℝ) / ((A'.card : ℝ) * (B'.card : ℝ)) :=
    edgeDensity_cast G A' B'
  have hgt : (G.edgeDensity A B : ℝ) + ε < (G.edgeDensity A' B' : ℝ) := by
    rw [hdens, lt_div_iff₀ (mul_pos hA'_pos hB'_posR)]
    linarith
  have habs := abs_lt.mp hspec
  linarith

/-- Five pairwise disjoint, pairwise `ε`-uniform nonempty sets with mixed densities contain an induced `C_5`. -/
private lemma embed_C5 {V : Type*} (G : SimpleGraph V) {ε p : ℝ} (hε : 0 < ε) (hp : p ≤ 1 / 2)
    (hq_pos : 0 < p - ε) (hεq : 4 * ε < (p - ε) ^ 3)
    (U : Fin 5 → Finset V)
    (hdisj : Pairwise fun i j => Disjoint (U i) (U j))
    (hne : ∀ i, 0 < (U i).card)
    (hunif : ∀ i j : Fin 5, i ≠ j → G.IsUniform ε (U i) (U j))
    (hdens : ∀ i j : Fin 5, i ≠ j → p ≤ (G.edgeDensity (U i) (U j) : ℝ) ∧
      (G.edgeDensity (U i) (U j) : ℝ) ≤ 1 - p) :
    HasInducedCycle G 5 := by
  set q := p - ε
  have hq_lt1 : q < 1 := by linarith
  have hq3_le_q2 : q ^ 3 ≤ q ^ 2 := by nlinarith
  have hq2_le_q : q ^ 2 ≤ q := by nlinarith
  have hq_le1 : q ≤ 1 := le_of_lt hq_lt1
  have hε_lt_q3 : ε < q ^ 3 := by linarith
  have hε_lt_q2 : ε < q ^ 2 := hε_lt_q3.trans_le hq3_le_q2
  have hε_lt_q : ε < q := hε_lt_q2.trans_le hq2_le_q
  -- Helper: given A' ⊆ U i, B' ⊆ U j (i ≠ j), bound bad vertices for edge or non-edge
  have hgood_edge : ∀ (i j : Fin 5) (_ : i ≠ j) (B' : Finset V),
      B' ⊆ U j → ((U j).card : ℝ) * ε ≤ B'.card → 0 < B'.card →
      (((U i).filter (fun a => ((B'.filter (G.Adj a)).card : ℝ) < q * B'.card)).card : ℝ) <
        (U i).card * ε := by
    intro i j hij B' hB' hBc hBp
    have hd := (hdens i j hij).1
    have hsub : (U i).filter (fun a => ((B'.filter (G.Adj a)).card : ℝ) < q * B'.card) ⊆
        (U i).filter (fun a => ((B'.filter (G.Adj a)).card : ℝ) <
          ((G.edgeDensity (U i) (U j) : ℝ) - ε) * B'.card) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨ha.1, ha.2.trans_le ?_⟩
      gcongr
      linarith
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans_lt
      (regularity_bad_deg_lt G (hunif i j hij) (hne i) hB' hBc hBp)
  have hgood_nonedge : ∀ (i j : Fin 5) (_ : i ≠ j) (B' : Finset V),
      B' ⊆ U j → ((U j).card : ℝ) * ε ≤ B'.card → 0 < B'.card →
      (((U i).filter (fun a => ((B'.filter (fun b => ¬ G.Adj a b)).card : ℝ) < q * B'.card)).card : ℝ) <
        (U i).card * ε := by
    intro i j hij B' hB' hBc hBp
    have hd := (hdens i j hij).2
    have hsub : (U i).filter (fun a => ((B'.filter (fun b => ¬ G.Adj a b)).card : ℝ) < q * B'.card) ⊆
        (U i).filter (fun a => ((B'.filter (fun b => ¬ G.Adj a b)).card : ℝ) <
          (1 - (G.edgeDensity (U i) (U j) : ℝ) - ε) * B'.card) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨ha.1, ha.2.trans_le ?_⟩
      gcongr
      linarith
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans_lt
      (regularity_bad_nondeg_lt G (hunif i j hij) (hne i) hB' hBc hBp)
  -- Helper: if S and bads have sum of cards < S.card, there exists v ∈ S outside all bads
  have hpick : ∀ {S B₁ B₂ B₃ B₄ : Finset V},
      ((B₁.card : ℝ) + B₂.card + B₃.card + B₄.card < S.card) →
      ∃ v ∈ S, v ∉ B₁ ∧ v ∉ B₂ ∧ v ∉ B₃ ∧ v ∉ B₄ := by
    intro S B₁ B₂ B₃ B₄ hlt
    have hBad : (((B₁ ∪ B₂ ∪ B₃ ∪ B₄).card : ℝ)) < S.card := by
      have h1 : (B₁ ∪ B₂ ∪ B₃ ∪ B₄).card ≤ B₁.card + B₂.card + B₃.card + B₄.card := by
        have := Finset.card_union_le (B₁ ∪ B₂ ∪ B₃) B₄
        have := Finset.card_union_le (B₁ ∪ B₂) B₃
        have := Finset.card_union_le B₁ B₂
        omega
      have h1R : ((B₁ ∪ B₂ ∪ B₃ ∪ B₄).card : ℝ) ≤ (B₁.card : ℝ) + B₂.card + B₃.card + B₄.card := by
        exact_mod_cast h1
      linarith
    have hpos : 0 < (S \ (B₁ ∪ B₂ ∪ B₃ ∪ B₄)).card := by
      by_contra h0
      have hle : S.card ≤ (B₁ ∪ B₂ ∪ B₃ ∪ B₄).card := by
        have := Finset.card_sdiff_add_card_inter S (B₁ ∪ B₂ ∪ B₃ ∪ B₄)
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := B₁ ∪ B₂ ∪ B₃ ∪ B₄))
        omega
      have hleR : (S.card : ℝ) ≤ (B₁ ∪ B₂ ∪ B₃ ∪ B₄).card := Nat.cast_le.mpr hle
      linarith
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_sdiff] at hv
    refine ⟨v, hv.1, fun h => hv.2 ?_, fun h => hv.2 ?_, fun h => hv.2 ?_, fun h => hv.2 ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _ h
  -- Step 1: pick v₀ ∈ U 0 (adj to 1,4; nonadj to 2,3)
  have hUε : ∀ i : Fin 5, ((U i).card : ℝ) * ε ≤ (U i).card := fun i => by
    have : ε ≤ 1 := le_of_lt (hε_lt_q.trans hq_lt1)
    nlinarith [Nat.cast_nonneg (α := ℝ) (U i).card]
  let B01 := (U 0).filter (fun a => (((U 1).filter (G.Adj a)).card : ℝ) < q * (U 1).card)
  let B02 := (U 0).filter (fun a => (((U 2).filter (fun b => ¬ G.Adj a b)).card : ℝ) < q * (U 2).card)
  let B03 := (U 0).filter (fun a => (((U 3).filter (fun b => ¬ G.Adj a b)).card : ℝ) < q * (U 3).card)
  let B04 := (U 0).filter (fun a => (((U 4).filter (G.Adj a)).card : ℝ) < q * (U 4).card)
  have hb01 : (B01.card : ℝ) < (U 0).card * ε :=
    hgood_edge 0 1 (by decide) (U 1) (Subset.refl _) (hUε 1) (hne 1)
  have hb02 : (B02.card : ℝ) < (U 0).card * ε :=
    hgood_nonedge 0 2 (by decide) (U 2) (Subset.refl _) (hUε 2) (hne 2)
  have hb03 : (B03.card : ℝ) < (U 0).card * ε :=
    hgood_nonedge 0 3 (by decide) (U 3) (Subset.refl _) (hUε 3) (hne 3)
  have hb04 : (B04.card : ℝ) < (U 0).card * ε :=
    hgood_edge 0 4 (by decide) (U 4) (Subset.refl _) (hUε 4) (hne 4)
  have hsum0 : (B01.card : ℝ) + B02.card + B03.card + B04.card < (U 0).card := by
    have hU0_pos : (0 : ℝ) < (U 0).card := Nat.cast_pos.mpr (hne 0)
    have h4ε : 4 * ε < 1 := by linarith [hq3_le_q2, hq2_le_q, hq_lt1]
    nlinarith
  obtain ⟨v₀, hv₀, h01, h02, h03, h04⟩ := hpick hsum0
  simp only [B01, B02, B03, B04, Finset.mem_filter, hv₀, true_and, not_lt] at h01 h02 h03 h04
  let W₁ := (U 1).filter (G.Adj v₀)
  let W₂ := (U 2).filter (fun b => ¬ G.Adj v₀ b)
  let W₃ := (U 3).filter (fun b => ¬ G.Adj v₀ b)
  let W₄ := (U 4).filter (G.Adj v₀)
  have hW₁_sub : W₁ ⊆ U 1 := Finset.filter_subset _ _
  have hW₂_sub : W₂ ⊆ U 2 := Finset.filter_subset _ _
  have hW₃_sub : W₃ ⊆ U 3 := Finset.filter_subset _ _
  have hW₄_sub : W₄ ⊆ U 4 := Finset.filter_subset _ _
  have hW₂_pos : 0 < W₂.card := Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hq_pos (Nat.cast_pos.mpr (hne 2))) h02)
  have hW₃_pos : 0 < W₃.card := Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hq_pos (Nat.cast_pos.mpr (hne 3))) h03)
  have hW₄_pos : 0 < W₄.card := Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hq_pos (Nat.cast_pos.mpr (hne 4))) h04)
  have hW₂_ε : ((U 2).card : ℝ) * ε ≤ W₂.card := by
    calc ((U 2).card : ℝ) * ε ≤ ((U 2).card : ℝ) * q :=
          mul_le_mul_of_nonneg_left (le_of_lt hε_lt_q) (Nat.cast_nonneg _)
      _ = q * (U 2).card := mul_comm _ _
      _ ≤ W₂.card := h02
  have hW₃_ε : ((U 3).card : ℝ) * ε ≤ W₃.card := by
    calc ((U 3).card : ℝ) * ε ≤ ((U 3).card : ℝ) * q :=
          mul_le_mul_of_nonneg_left (le_of_lt hε_lt_q) (Nat.cast_nonneg _)
      _ = q * (U 3).card := mul_comm _ _
      _ ≤ W₃.card := h03
  have hW₄_ε : ((U 4).card : ℝ) * ε ≤ W₄.card := by
    calc ((U 4).card : ℝ) * ε ≤ ((U 4).card : ℝ) * q :=
          mul_le_mul_of_nonneg_left (le_of_lt hε_lt_q) (Nat.cast_nonneg _)
      _ = q * (U 4).card := mul_comm _ _
      _ ≤ W₄.card := h04
  -- Step 2: pick v₁ ∈ W₁ (adj to W₂; nonadj to W₃, W₄)
  let B12 := (U 1).filter (fun a => ((W₂.filter (G.Adj a)).card : ℝ) < q * W₂.card)
  let B13 := (U 1).filter (fun a => ((W₃.filter (fun b => ¬ G.Adj a b)).card : ℝ) < q * W₃.card)
  let B14 := (U 1).filter (fun a => ((W₄.filter (fun b => ¬ G.Adj a b)).card : ℝ) < q * W₄.card)
  have hb12 : (B12.card : ℝ) < (U 1).card * ε :=
    hgood_edge 1 2 (by decide) W₂ hW₂_sub hW₂_ε hW₂_pos
  have hb13 : (B13.card : ℝ) < (U 1).card * ε :=
    hgood_nonedge 1 3 (by decide) W₃ hW₃_sub hW₃_ε hW₃_pos
  have hb14 : (B14.card : ℝ) < (U 1).card * ε :=
    hgood_nonedge 1 4 (by decide) W₄ hW₄_sub hW₄_ε hW₄_pos
  have hsum1 : (B12.card : ℝ) + B13.card + B14.card + ((∅ : Finset V).card : ℝ) < W₁.card := by
    have hU1_pos : (0 : ℝ) < (U 1).card := Nat.cast_pos.mpr (hne 1)
    have h3ε : 3 * ε < q := by linarith [hq3_le_q2, hq2_le_q]
    have h3m : (U 1).card * (3 * ε) < (U 1).card * q := mul_lt_mul_of_pos_left h3ε hU1_pos
    simp only [Finset.card_empty, Nat.cast_zero, add_zero]
    linarith
  obtain ⟨v₁, hv₁, h12, h13, h14, _⟩ := hpick hsum1
  have hv₁U : v₁ ∈ U 1 := hW₁_sub hv₁
  simp only [B12, B13, B14, Finset.mem_filter, hv₁U, true_and, not_lt] at h12 h13 h14
  let X₂ := W₂.filter (G.Adj v₁)
  let X₃ := W₃.filter (fun b => ¬ G.Adj v₁ b)
  let X₄ := W₄.filter (fun b => ¬ G.Adj v₁ b)
  have hX₂_card : q ^ 2 * (U 2).card ≤ X₂.card := by
    calc q ^ 2 * (U 2).card = q * (q * (U 2).card) := by ring
      _ ≤ q * W₂.card := mul_le_mul_of_nonneg_left h02 hq_pos.le
      _ ≤ X₂.card := h12
  have hX₃_card : q ^ 2 * (U 3).card ≤ X₃.card := by
    calc q ^ 2 * (U 3).card = q * (q * (U 3).card) := by ring
      _ ≤ q * W₃.card := mul_le_mul_of_nonneg_left h03 hq_pos.le
      _ ≤ X₃.card := h13
  have hX₄_card : q ^ 2 * (U 4).card ≤ X₄.card := by
    calc q ^ 2 * (U 4).card = q * (q * (U 4).card) := by ring
      _ ≤ q * W₄.card := mul_le_mul_of_nonneg_left h04 hq_pos.le
      _ ≤ X₄.card := h14
  have hX₃_sub : X₃ ⊆ U 3 := (Finset.filter_subset _ _).trans hW₃_sub
  have hX₄_sub : X₄ ⊆ U 4 := (Finset.filter_subset _ _).trans hW₄_sub
  have hX₃_pos : 0 < X₃.card := Nat.cast_pos.mp
    (lt_of_lt_of_le (mul_pos (pow_pos hq_pos 2) (Nat.cast_pos.mpr (hne 3))) hX₃_card)
  have hX₄_pos : 0 < X₄.card := Nat.cast_pos.mp
    (lt_of_lt_of_le (mul_pos (pow_pos hq_pos 2) (Nat.cast_pos.mpr (hne 4))) hX₄_card)
  have hX₃_ε : ((U 3).card : ℝ) * ε ≤ X₃.card := by
    calc ((U 3).card : ℝ) * ε ≤ ((U 3).card : ℝ) * q ^ 2 :=
          mul_le_mul_of_nonneg_left (le_of_lt hε_lt_q2) (Nat.cast_nonneg _)
      _ = q ^ 2 * (U 3).card := mul_comm _ _
      _ ≤ X₃.card := hX₃_card
  have hX₄_ε : ((U 4).card : ℝ) * ε ≤ X₄.card := by
    calc ((U 4).card : ℝ) * ε ≤ ((U 4).card : ℝ) * q ^ 2 :=
          mul_le_mul_of_nonneg_left (le_of_lt hε_lt_q2) (Nat.cast_nonneg _)
      _ = q ^ 2 * (U 4).card := mul_comm _ _
      _ ≤ X₄.card := hX₄_card
  -- Step 3: pick v₂ ∈ X₂ (adj to X₃; nonadj to X₄)
  let B23 := (U 2).filter (fun a => ((X₃.filter (G.Adj a)).card : ℝ) < q * X₃.card)
  let B24 := (U 2).filter (fun a => ((X₄.filter (fun b => ¬ G.Adj a b)).card : ℝ) < q * X₄.card)
  have hb23 : (B23.card : ℝ) < (U 2).card * ε :=
    hgood_edge 2 3 (by decide) X₃ hX₃_sub hX₃_ε hX₃_pos
  have hb24 : (B24.card : ℝ) < (U 2).card * ε :=
    hgood_nonedge 2 4 (by decide) X₄ hX₄_sub hX₄_ε hX₄_pos
  have hsum2 : (B23.card : ℝ) + B24.card + ((∅ : Finset V).card : ℝ) + ((∅ : Finset V).card : ℝ) < X₂.card := by
    have hU2_pos : (0 : ℝ) < (U 2).card := Nat.cast_pos.mpr (hne 2)
    have h2ε : 2 * ε < q ^ 2 := by linarith [hq3_le_q2]
    have h2m : (U 2).card * (2 * ε) < (U 2).card * q ^ 2 := mul_lt_mul_of_pos_left h2ε hU2_pos
    simp only [Finset.card_empty, Nat.cast_zero, add_zero]
    linarith
  obtain ⟨v₂, hv₂, h23, h24, _, _⟩ := hpick hsum2
  have hv₂U : v₂ ∈ U 2 := hW₂_sub (Finset.filter_subset _ _ hv₂)
  simp only [B23, B24, Finset.mem_filter, hv₂U, true_and, not_lt] at h23 h24
  let Y₃ := X₃.filter (G.Adj v₂)
  let Y₄ := X₄.filter (fun b => ¬ G.Adj v₂ b)
  have hY₃_card : q ^ 3 * (U 3).card ≤ Y₃.card := by
    calc q ^ 3 * (U 3).card = q * (q ^ 2 * (U 3).card) := by ring
      _ ≤ q * X₃.card := mul_le_mul_of_nonneg_left hX₃_card hq_pos.le
      _ ≤ Y₃.card := h23
  have hY₄_card : q ^ 3 * (U 4).card ≤ Y₄.card := by
    calc q ^ 3 * (U 4).card = q * (q ^ 2 * (U 4).card) := by ring
      _ ≤ q * X₄.card := mul_le_mul_of_nonneg_left hX₄_card hq_pos.le
      _ ≤ Y₄.card := h24
  have hY₄_sub : Y₄ ⊆ U 4 := (Finset.filter_subset _ _).trans hX₄_sub
  have hY₄_pos : 0 < Y₄.card := Nat.cast_pos.mp
    (lt_of_lt_of_le (mul_pos (pow_pos hq_pos 3) (Nat.cast_pos.mpr (hne 4))) hY₄_card)
  have hY₄_ε : ((U 4).card : ℝ) * ε ≤ Y₄.card := by
    calc ((U 4).card : ℝ) * ε ≤ ((U 4).card : ℝ) * q ^ 3 :=
          mul_le_mul_of_nonneg_left (le_of_lt hε_lt_q3) (Nat.cast_nonneg _)
      _ = q ^ 3 * (U 4).card := mul_comm _ _
      _ ≤ Y₄.card := hY₄_card
  -- Step 4: pick v₃ ∈ Y₃ (adj to Y₄)
  let B34 := (U 3).filter (fun a => ((Y₄.filter (G.Adj a)).card : ℝ) < q * Y₄.card)
  have hb34 : (B34.card : ℝ) < (U 3).card * ε :=
    hgood_edge 3 4 (by decide) Y₄ hY₄_sub hY₄_ε hY₄_pos
  have hsum3 : (B34.card : ℝ) + ((∅ : Finset V).card : ℝ) +
      ((∅ : Finset V).card : ℝ) + ((∅ : Finset V).card : ℝ) < Y₃.card := by
    have hU3_pos : (0 : ℝ) < (U 3).card := Nat.cast_pos.mpr (hne 3)
    have h1m : (U 3).card * ε < (U 3).card * q ^ 3 := mul_lt_mul_of_pos_left hε_lt_q3 hU3_pos
    simp only [Finset.card_empty, Nat.cast_zero, add_zero]
    linarith
  obtain ⟨v₃, hv₃, h34, _, _, _⟩ := hpick hsum3
  have hv₃U : v₃ ∈ U 3 := hX₃_sub (Finset.filter_subset _ _ hv₃)
  simp only [B34, Finset.mem_filter, hv₃U, true_and, not_lt] at h34
  let Z₄ := Y₄.filter (G.Adj v₃)
  have hZ₄_pos : 0 < Z₄.card := Nat.cast_pos.mp
    (lt_of_lt_of_le (mul_pos hq_pos (Nat.cast_pos.mpr hY₄_pos)) h34)
  obtain ⟨v₄, hv₄⟩ := Finset.card_pos.mp hZ₄_pos
  -- Collect all 10 edge/non-edge facts
  have hv₄U : v₄ ∈ U 4 := hY₄_sub (Finset.filter_subset _ _ hv₄)
  have e01 : G.Adj v₀ v₁ := (Finset.mem_filter.mp hv₁).2
  have e12 : G.Adj v₁ v₂ := (Finset.mem_filter.mp hv₂).2
  have n02 : ¬ G.Adj v₀ v₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).2
  have e23 : G.Adj v₂ v₃ := (Finset.mem_filter.mp hv₃).2
  have n13 : ¬ G.Adj v₁ v₃ := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₃).1).2
  have n03 : ¬ G.Adj v₀ v₃ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv₃).1).1).2
  have e34 : G.Adj v₃ v₄ := (Finset.mem_filter.mp hv₄).2
  have n24 : ¬ G.Adj v₂ v₄ := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₄).1).2
  have n14 : ¬ G.Adj v₁ v₄ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv₄).1).1).2
  have e04 : G.Adj v₀ v₄ :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv₄).1).1).1).2
  have n20 : ¬ G.Adj v₂ v₀ := fun h => n02 h.symm
  have n30 : ¬ G.Adj v₃ v₀ := fun h => n03 h.symm
  have n31 : ¬ G.Adj v₃ v₁ := fun h => n13 h.symm
  have n41 : ¬ G.Adj v₄ v₁ := fun h => n14 h.symm
  have n42 : ¬ G.Adj v₄ v₂ := fun h => n24 h.symm
  let f : Fin 5 → V := ![v₀, v₁, v₂, v₃, v₄]
  have hf_mem : ∀ i : Fin 5, f i ∈ U i := by
    intro i; fin_cases i <;> simpa [f]
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    by_contra hne_ij
    exact Finset.disjoint_left.mp (hdisj hne_ij) (hf_mem i) (hij ▸ hf_mem j)
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, e01, e01.symm, e12, e12.symm, e23, e23.symm, e34, e34.symm, e04, e04.symm,
        n02, n20, n03, n30, n13, n31, n14, n41, n24, n42]

/-- If `U` has average internal degree at most `(η / 4) * |U|`, then some `X ⊆ U` with `|X| ≥ |U|/2`
induces an `η`-sparse subgraph. -/
private lemma sparse_subset_of_low_edges {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {η : ℝ} (hη : 0 < η)
    (U : Finset V) (hU : 0 < U.card)
    (hsum : (∑ v ∈ U, ((U.filter (G.Adj v)).card : ℝ)) ≤ (η / 4) * (U.card : ℝ) ^ 2) :
    ∃ X ⊆ U, (U.card : ℝ) / 2 ≤ X.card ∧ IsSparse (G.induce (X : Set V)) η := by
  let X := U.filter (fun v => ((U.filter (G.Adj v)).card : ℝ) < (η / 2) * U.card)
  let B := U.filter (fun v => ¬ ((U.filter (G.Adj v)).card : ℝ) < (η / 2) * U.card)
  have hB : (B.card : ℝ) ≤ (U.card : ℝ) / 2 := by
    have hmarkov : (B.card : ℝ) * ((η / 2) * U.card) ≤
        ∑ v ∈ B, ((U.filter (G.Adj v)).card : ℝ) := by
      calc (B.card : ℝ) * ((η / 2) * U.card)
          = ∑ _v ∈ B, ((η / 2) * U.card) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ B, ((U.filter (G.Adj v)).card : ℝ) := by
          apply Finset.sum_le_sum
          intro v hv
          have := (Finset.mem_filter.mp hv).2
          linarith
    have hsub : ∑ v ∈ B, ((U.filter (G.Adj v)).card : ℝ) ≤
        ∑ v ∈ U, ((U.filter (G.Adj v)).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Nat.cast_nonneg _)
    have hUpos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hU
    have hfac : 0 < (η / 2) * U.card := by positivity
    nlinarith
  have hX : (U.card : ℝ) / 2 ≤ X.card := by
    have hsplit : X.card + B.card = U.card := card_filter_add_card_filter_not U _
    have hsplitR : (X.card : ℝ) + (B.card : ℝ) = (U.card : ℝ) := by exact_mod_cast hsplit
    linarith
  refine ⟨X, Finset.filter_subset _ _, hX, ?_⟩
  intro ⟨v, hvX⟩
  have hcard_eq : Fintype.card (X : Set V) = X.card := Fintype.card_coe X
  rw [hcard_eq]
  have hdeg_le : (Finset.univ.filter ((G.induce (X : Set V)).Adj ⟨v, hvX⟩)).card ≤
      (U.filter (G.Adj v)).card := by
    refine Finset.card_le_card_of_injOn (fun w => w.1) ?_ ?_
    · intro w hw
      rw [Finset.mem_coe, Finset.mem_filter] at hw
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.filter_subset _ _ w.2, hw.2⟩
    · intro w₁ _ w₂ _ heq
      exact Subtype.ext heq
  have hdeg_lt : ((U.filter (G.Adj v)).card : ℝ) < (η / 2) * U.card :=
    (Finset.mem_filter.mp hvX).2
  have hdeg_leR : ((Finset.univ.filter ((G.induce (X : Set V)).Adj ⟨v, hvX⟩)).card : ℝ) ≤
      ((U.filter (G.Adj v)).card : ℝ) := Nat.cast_le.mpr hdeg_le
  have hhalf : (η / 2) * (U.card : ℝ) ≤ η * (X.card : ℝ) := by nlinarith
  have hlt : ((Finset.univ.filter ((G.induce (X : Set V)).Adj ⟨v, hvX⟩)).card : ℝ) <
      η * (X.card : ℝ) := hdeg_leR.trans_lt (hdeg_lt.trans_le hhalf)
  convert hlt using 2
  congr 1
  ext w
  simp

/-- Sum of internal degrees over a disjoint union of `t` parts of sizes in `{s, s + 1}` with
pairwise densities `< η / 8`. -/
private lemma union_low_edges_of_sparse_parts {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {η : ℝ} (hη : 0 < η)
    (T : Finset (Finset V)) (s : ℕ) (hs : 3 ≤ s)
    (ht : 16 / η ≤ T.card)
    (hdisj : (T : Set (Finset V)).PairwiseDisjoint id)
    (hsize : ∀ u ∈ T, s ≤ u.card ∧ u.card ≤ s + 1)
    (hdens : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → (G.edgeDensity u v : ℝ) < η / 8) :
    (∑ v ∈ T.biUnion id, (((T.biUnion id).filter (G.Adj v)).card : ℝ)) ≤
      (η / 4) * ((T.biUnion id).card : ℝ) ^ 2 := by
  let U := T.biUnion id
  have hU_card : U.card = ∑ u ∈ T, u.card := Finset.card_biUnion hdisj
  have hsum_eq : ∑ v ∈ U, (U.filter (G.Adj v)).card =
      ∑ u ∈ T, ∑ w ∈ T, (G.interedges u w).card := by
    rw [Finset.sum_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro u hu
    calc ∑ v ∈ u, (U.filter (G.Adj v)).card
        = ∑ v ∈ u, ∑ w ∈ T, (w.filter (G.Adj v)).card := by
          apply Finset.sum_congr rfl
          intro v _
          have hfil : U.filter (G.Adj v) = T.biUnion (fun w => w.filter (G.Adj v)) := by
            ext x
            simp only [U, Finset.mem_filter, Finset.mem_biUnion, id_eq]
            constructor
            · rintro ⟨⟨w, hwT, hxw⟩, hadj⟩; exact ⟨w, hwT, hxw, hadj⟩
            · rintro ⟨w, hwT, hxw, hadj⟩; exact ⟨⟨w, hwT, hxw⟩, hadj⟩
          rw [hfil, Finset.card_biUnion]
          intro w₁ hw₁ w₂ hw₂ hne
          exact (hdisj hw₁ hw₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      _ = ∑ w ∈ T, ∑ v ∈ u, (w.filter (G.Adj v)).card := Finset.sum_comm
      _ = ∑ w ∈ T, (G.interedges u w).card := by
          apply Finset.sum_congr rfl
          intro w _
          rw [card_interedges_eq_sum]
  rw [← Nat.cast_sum, hsum_eq]
  push_cast
  -- Bound each (u, w) term: if u = w then ≤ u.card^2; if u ≠ w then ≤ (η/8) * u.card * w.card
  have hterm : ∀ u ∈ T, ∑ w ∈ T, ((G.interedges u w).card : ℝ) ≤
      (u.card : ℝ) ^ 2 + ∑ w ∈ T, (η / 8) * (u.card : ℝ) * (w.card : ℝ) := by
    intro u hu
    have hsplit : ∑ w ∈ T, ((G.interedges u w).card : ℝ) =
        ((G.interedges u u).card : ℝ) + ∑ w ∈ T.erase u, ((G.interedges u w).card : ℝ) := by
      rw [← Finset.add_sum_erase _ _ hu]
    rw [hsplit]
    have hdiag : ((G.interedges u u).card : ℝ) ≤ (u.card : ℝ) ^ 2 := by
      have hle : (G.interedges u u).card ≤ u.card * u.card := by
        calc (G.interedges u u).card ≤ (u ×ˢ u).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = u.card * u.card := Finset.card_product u u
      have hleR : ((G.interedges u u).card : ℝ) ≤ (u.card : ℝ) * (u.card : ℝ) := by exact_mod_cast hle
      linarith [sq (u.card : ℝ)]
    have hoff : ∑ w ∈ T.erase u, ((G.interedges u w).card : ℝ) ≤
        ∑ w ∈ T, (η / 8) * (u.card : ℝ) * (w.card : ℝ) := by
      calc ∑ w ∈ T.erase u, ((G.interedges u w).card : ℝ)
          ≤ ∑ w ∈ T.erase u, (η / 8) * (u.card : ℝ) * (w.card : ℝ) := by
            apply Finset.sum_le_sum
            intro w hw
            have hwT : w ∈ T := Finset.mem_of_mem_erase hw
            have hne : u ≠ w := (Finset.ne_of_mem_erase hw).symm
            have hlt := hdens u hu w hwT hne
            have hupos : (0 : ℝ) < u.card := Nat.cast_pos.mpr (by have := (hsize u hu).1; omega)
            have hwpos : (0 : ℝ) < w.card := Nat.cast_pos.mpr (by have := (hsize w hwT).1; omega)
            have hdens_eq : (G.edgeDensity u w : ℝ) =
                ((G.interedges u w).card : ℝ) / ((u.card : ℝ) * (w.card : ℝ)) :=
              edgeDensity_cast G u w
            rw [hdens_eq, div_lt_iff₀ (mul_pos hupos hwpos)] at hlt
            linarith
        _ ≤ ∑ w ∈ T, (η / 8) * (u.card : ℝ) * (w.card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset u T) (fun _ _ _ => by positivity)
    linarith
  have hstep1 : ∑ u ∈ T, ∑ w ∈ T, ((G.interedges u w).card : ℝ) ≤
      (∑ u ∈ T, (u.card : ℝ) ^ 2) + (η / 8) * (U.card : ℝ) ^ 2 := by
    calc ∑ u ∈ T, ∑ w ∈ T, ((G.interedges u w).card : ℝ)
        ≤ ∑ u ∈ T, ((u.card : ℝ) ^ 2 + ∑ w ∈ T, (η / 8) * (u.card : ℝ) * (w.card : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (∑ u ∈ T, (u.card : ℝ) ^ 2) +
            ∑ u ∈ T, ∑ w ∈ T, (η / 8) * (u.card : ℝ) * (w.card : ℝ) := Finset.sum_add_distrib
      _ = (∑ u ∈ T, (u.card : ℝ) ^ 2) + (η / 8) * (U.card : ℝ) ^ 2 := by
          congr 1
          have hfact : ∑ u ∈ T, ∑ w ∈ T, (η / 8) * (u.card : ℝ) * (w.card : ℝ) =
              (η / 8) * (∑ u ∈ T, (u.card : ℝ)) * (∑ w ∈ T, (w.card : ℝ)) := by
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
          rw [hfact, hU_card, Nat.cast_sum, sq]
          ring
  -- Bound ∑ u ∈ T, u.card^2 ≤ (η / 8) * U.card^2
  have hdiag_tot : ∑ u ∈ T, (u.card : ℝ) ^ 2 ≤ (η / 8) * (U.card : ℝ) ^ 2 := by
    have hT_pos : (0 : ℝ) < T.card := by
      have : (0 : ℝ) < 16 / η := by positivity
      linarith
    have hsR : (3 : ℝ) ≤ s := by exact_mod_cast hs
    have hsq_le : ∀ u ∈ T, (u.card : ℝ) ^ 2 ≤ 2 * (s : ℝ) ^ 2 := by
      intro u hu
      have hle : (u.card : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast (hsize u hu).2
      have h0 : (0 : ℝ) ≤ u.card := Nat.cast_nonneg _
      nlinarith
    have hsum_sq : ∑ u ∈ T, (u.card : ℝ) ^ 2 ≤ (T.card : ℝ) * (2 * (s : ℝ) ^ 2) := by
      calc ∑ u ∈ T, (u.card : ℝ) ^ 2
          ≤ ∑ _u ∈ T, (2 * (s : ℝ) ^ 2) := Finset.sum_le_sum hsq_le
        _ = (T.card : ℝ) * (2 * (s : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hU_ge : (T.card : ℝ) * (s : ℝ) ≤ U.card := by
      rw [hU_card, Nat.cast_sum]
      calc (T.card : ℝ) * (s : ℝ) = ∑ _u ∈ T, (s : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ T, (u.card : ℝ) := Finset.sum_le_sum (fun u hu => by exact_mod_cast (hsize u hu).1)
    have hηT : 16 ≤ η * (T.card : ℝ) := by
      have := (div_le_iff₀ hη).mp ht
      linarith
    have hs2 : (0 : ℝ) ≤ (s : ℝ) ^ 2 := sq_nonneg _
    have hTs_nn : (0 : ℝ) ≤ (T.card : ℝ) * (s : ℝ) := mul_nonneg (le_of_lt hT_pos) (Nat.cast_nonneg _)
    have hU2 : ((T.card : ℝ) * (s : ℝ)) ^ 2 ≤ (U.card : ℝ) ^ 2 := by nlinarith
    calc ∑ u ∈ T, (u.card : ℝ) ^ 2
        ≤ (T.card : ℝ) * (2 * (s : ℝ) ^ 2) := hsum_sq
      _ ≤ (η / 8) * ((T.card : ℝ) * (s : ℝ)) ^ 2 := by nlinarith
      _ ≤ (η / 8) * (U.card : ℝ) ^ 2 := by nlinarith
  linarith

/-- Rodl's Theorem for `C_5`-free graphs (derived via Mathlib's `szemeredi_regularity`). -/
theorem rodl_C5_free (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      N₀ ≤ Fintype.card V → ¬ HasInducedCycle G 5 →
        ∃ X : Finset V, δ * (Fintype.card V : ℝ) ≤ X.card ∧
          (IsSparse (G.induce (X : Set V)) η ∨ IsSparse (Gᶜ.induce (X : Set V)) η) := by
  let η' := min η 1
  have hη'_pos : 0 < η' := lt_min hη zero_lt_one
  have hη'_le1 : η' ≤ 1 := min_le_right η 1
  have hη'_le : η' ≤ η := min_le_left η 1
  let t : ℕ := Nat.ceil (16 / η') + 1
  have ht_ge : 16 / η' ≤ (t : ℝ) := by
    have : 16 / η' ≤ (Nat.ceil (16 / η') : ℝ) := Nat.le_ceil _
    push_cast [t]; linarith
  have ht_pos : 1 ≤ t := by omega
  let R₂ : ℕ := Nat.choose (2 * t - 2) (t - 1)
  have hR₂_pos : 1 ≤ R₂ := Nat.choose_pos (by omega)
  let M₀ : ℕ := Nat.choose (5 + R₂ - 2) 4
  have hM₀_pos : 1 ≤ M₀ := Nat.choose_pos (by omega)
  let p : ℝ := η' / 8
  have hp_pos : 0 < p := by positivity
  have hp_le : p ≤ 1 / 2 := by dsimp [p]; linarith
  let ε : ℝ := min (1 / (9 * (M₀ : ℝ))) (min (p / 2) ((p / 2) ^ 3 / 5))
  have hε_pos : 0 < ε := by
    have hM₀R : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM₀_pos
    apply lt_min (by positivity)
    apply lt_min (by positivity) (by positivity)
  have hεM : 8 * (M₀ : ℝ) * ε < 1 := by
    have h1 : ε ≤ 1 / (9 * (M₀ : ℝ)) := min_le_left _ _
    have hM₀R : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM₀_pos
    have h2 : 9 * (M₀ : ℝ) * ε ≤ 1 := by
      rwa [le_div_iff₀ (by positivity), mul_comm] at h1
    nlinarith
  have hε_le_p2 : ε ≤ p / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hq_ge : p / 2 ≤ p - ε := by linarith
  have hq_pos : 0 < p - ε := by linarith
  have hεq : 4 * ε < (p - ε) ^ 3 := by
    have h1 : ε ≤ (p / 2) ^ 3 / 5 := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (p / 2) ^ 3 ≤ (p - ε) ^ 3 := by gcongr
    have h3 : 0 < (p / 2) ^ 3 := by positivity
    linarith
  let l : ℕ := 4 * M₀
  let M : ℕ := SzemerediRegularity.bound ε l
  have hlM : l ≤ M := (SzemerediRegularity.le_initialBound ε l).trans
    (SzemerediRegularity.initialBound_le_bound ε l)
  have hM_pos : 1 ≤ M := by omega
  let δ : ℝ := (t : ℝ) / (4 * (M : ℝ))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, 4 * M, ?_⟩
  intro V _ G hcard hnoC5
  have hl_le : l ≤ Fintype.card V := by omega
  obtain ⟨P, hPeq, hlP, hPM, hPunif⟩ := szemeredi_regularity G hε_pos hl_le
  obtain ⟨S, hSP, hScard, hSunif⟩ := exists_uniform_clique G P hε_pos hPunif M₀ hlP hεM
  -- Average part size s = card V / P.parts.card ≥ 4
  let m := P.parts.card
  let s := Fintype.card V / m
  have hm_pos : 0 < m := by omega
  have hs_ge4 : 4 ≤ s := by
    have : 4 * m ≤ Fintype.card V := by
      have : m ≤ M := hPM
      omega
    exact (Nat.le_div_iff_mul_le hm_pos).mpr this
  have hsize : ∀ u ∈ P.parts, s ≤ u.card ∧ u.card ≤ s + 1 := by
    intro u hu
    have h1 := hPeq.average_le_card_part hu
    have h2 := hPeq.card_part_le_average_add_one hu
    simpa [s, m, Finset.card_univ] using And.intro h1 h2
  -- First Ramsey on S (size M₀ = C(5 + R₂ - 2, 4)) with Mixed = (p ≤ density ≤ 1 - p)
  let Mixed (u v : Finset V) : Prop :=
    p ≤ (G.edgeDensity u v : ℝ) ∧ (G.edgeDensity u v : ℝ) ≤ 1 - p
  have hMixed_symm : ∀ u v, Mixed u v → Mixed v u := by
    intro u v ⟨h1, h2⟩
    rw [SimpleGraph.edgeDensity_comm] at h1 h2
    exact ⟨h1, h2⟩
  have hR1 := ramsey_two_color Mixed hMixed_symm (5 + R₂) 5 R₂ rfl (by omega) hR₂_pos S
    (by rw [hScard])
  rcases hR1 with ⟨A, hAS, hAcard, hAmix⟩ | ⟨B, hBS, hBcard, hBnomix⟩
  · -- 5 pairwise uniform mixed parts give an induced C_5, contradiction!
    exfalso
    apply hnoC5
    let e := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hAcard] : Fintype.card A = 5)).symm
    let U : Fin 5 → Finset V := fun i => (e i).1
    have hU_mem : ∀ i, U i ∈ S := fun i => hAS (e i).2
    have hU_inj : Function.Injective U := fun i j hij => e.injective (Subtype.ext hij)
    refine embed_C5 G hε_pos hp_le hq_pos hεq U ?_ ?_ ?_ ?_
    · intro i j hij
      exact P.supIndep.pairwiseDisjoint (hSP (hU_mem i)) (hSP (hU_mem j)) (fun h => hij (hU_inj h))
    · intro i
      have := (hsize (U i) (hSP (hU_mem i))).1
      omega
    · intro i j hij
      exact hSunif (U i) (hU_mem i) (U j) (hU_mem j) (fun h => hij (hU_inj h))
    · intro i j hij
      exact hAmix (U i) (e i).2 (U j) (e j).2 (fun h => hij (hU_inj h))
  · -- Second Ramsey on B (size R₂ = C(2t - 2, t - 1)) with Sparse = (density < p)
    let SparsePair (u v : Finset V) : Prop := (G.edgeDensity u v : ℝ) < p
    have hSparse_symm : ∀ u v, SparsePair u v → SparsePair v u := by
      intro u v h
      dsimp [SparsePair] at h ⊢
      rwa [SimpleGraph.edgeDensity_comm] at h
    have hR2 := ramsey_two_color SparsePair hSparse_symm (2 * t) t t (by omega) ht_pos ht_pos B
      (by
        have h2t : t + t - 2 = 2 * t - 2 := by omega
        rw [h2t, hBcard])
    -- Lower bound on |T.biUnion id| for any T ⊆ P.parts with T.card = t
    have hU_lb : ∀ T ⊆ P.parts, T.card = t →
        2 * δ * (Fintype.card V : ℝ) ≤ ((T.biUnion id).card : ℝ) := by
      intro T hTP hTc
      have hdisj : (T : Set (Finset V)).PairwiseDisjoint id :=
        P.supIndep.pairwiseDisjoint.subset hTP
      have hcard_bi : (T.biUnion id).card = ∑ u ∈ T, u.card := Finset.card_biUnion hdisj
      have hge_ts : t * s ≤ (T.biUnion id).card := by
        rw [hcard_bi]
        calc t * s = ∑ _u ∈ T, s := by rw [Finset.sum_const, smul_eq_mul, hTc]
          _ ≤ ∑ u ∈ T, u.card := Finset.sum_le_sum (fun u hu => (hsize u (hTP hu)).1)
      have hn_le : Fintype.card V ≤ 2 * m * s := by
        have hdiv : m * s + Fintype.card V % m = Fintype.card V := Nat.div_add_mod (Fintype.card V) m
        have hmod : Fintype.card V % m < m := Nat.mod_lt _ hm_pos
        have : m * s + m ≤ 2 * m * s := by
          have : 1 ≤ s := by omega
          nlinarith
        omega
      have hgeR : (t : ℝ) * (s : ℝ) ≤ ((T.biUnion id).card : ℝ) := by exact_mod_cast hge_ts
      have hnR : (Fintype.card V : ℝ) ≤ 2 * (M : ℝ) * (s : ℝ) := by
        have hmM : m ≤ M := hPM
        have : Fintype.card V ≤ 2 * M * s := by nlinarith
        exact_mod_cast this
      have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
      have : 2 * δ * (Fintype.card V : ℝ) = ((t : ℝ) / (2 * (M : ℝ))) * (Fintype.card V : ℝ) := by
        simp only [δ]; ring
      rw [this]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    rcases hR2 with ⟨T, hTB, hTc, hTsparse⟩ | ⟨T, hTB, hTc, hTdense⟩
    · -- All pairs in T have G-density < p = η' / 8
      have hTP : T ⊆ P.parts := hTB.trans (hBS.trans hSP)
      have hdisj : (T : Set (Finset V)).PairwiseDisjoint id :=
        P.supIndep.pairwiseDisjoint.subset hTP
      have hUpos : 0 < (T.biUnion id).card := by
        have h2 := hU_lb T hTP hTc
        have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
        exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) h2)
      have hlow := union_low_edges_of_sparse_parts G hη'_pos T s (by omega) (hTc ▸ ht_ge) hdisj
        (fun u hu => hsize u (hTP hu)) hTsparse
      obtain ⟨X, _, hXcard, hXsp⟩ := sparse_subset_of_low_edges G hη'_pos (T.biUnion id) hUpos hlow
      have hU2 := hU_lb T hTP hTc
      exact ⟨X, by linarith, Or.inl (isSparse_mono hη'_le hXsp)⟩
    · -- All pairs in T have G-density > 1 - p, hence Gᶜ-density < p = η' / 8
      have hTP : T ⊆ P.parts := hTB.trans (hBS.trans hSP)
      have hdisj : (T : Set (Finset V)).PairwiseDisjoint id :=
        P.supIndep.pairwiseDisjoint.subset hTP
      have hTcompl : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → (Gᶜ.edgeDensity u v : ℝ) < η' / 8 := by
        intro u hu v hv huv
        have hnot_sp : ¬ (G.edgeDensity u v : ℝ) < p := hTdense u hu v hv huv
        have hnot_mix : ¬ Mixed u v := hBnomix u (hTB hu) v (hTB hv) huv
        have hgt : 1 - p < (G.edgeDensity u v : ℝ) := by
          by_contra hle
          push Not at hle
          exact hnot_mix ⟨not_lt.mp hnot_sp, hle⟩
        have hduv : Disjoint u v := hdisj hu hv huv
        have hinter_compl : Gᶜ.interedges u v = Rel.interedges (fun x y => ¬ G.Adj x y) u v := by
          ext ⟨x, y⟩
          simp only [SimpleGraph.interedges, Rel.mem_interedges_iff, SimpleGraph.compl_adj]
          constructor
          · rintro ⟨hx, hy, _, hna⟩; exact ⟨hx, hy, hna⟩
          · rintro ⟨hx, hy, hna⟩
            exact ⟨hx, hy, fun heq => Finset.disjoint_left.mp hduv hx (heq ▸ hy), hna⟩
        have hsum_inter : (G.interedges u v).card + (Gᶜ.interedges u v).card = u.card * v.card := by
          rw [hinter_compl]
          exact Rel.card_interedges_add_card_interedges_compl G.Adj u v
        have hupos : (0 : ℝ) < u.card := Nat.cast_pos.mpr (by have := (hsize u (hTP hu)).1; omega)
        have hvpos : (0 : ℝ) < v.card := Nat.cast_pos.mpr (by have := (hsize v (hTP hv)).1; omega)
        have hdG : (G.edgeDensity u v : ℝ) =
            ((G.interedges u v).card : ℝ) / ((u.card : ℝ) * (v.card : ℝ)) :=
          edgeDensity_cast G u v
        have hdGc : (Gᶜ.edgeDensity u v : ℝ) =
            ((Gᶜ.interedges u v).card : ℝ) / ((u.card : ℝ) * (v.card : ℝ)) :=
          edgeDensity_cast Gᶜ u v
        have hsumR : ((G.interedges u v).card : ℝ) + ((Gᶜ.interedges u v).card : ℝ) =
            (u.card : ℝ) * (v.card : ℝ) := by exact_mod_cast hsum_inter
        have hadd1 : (G.edgeDensity u v : ℝ) + (Gᶜ.edgeDensity u v : ℝ) = 1 := by
          rw [hdG, hdGc, ← add_div, hsumR, div_self (ne_of_gt (mul_pos hupos hvpos))]
        dsimp [p] at hgt
        linarith
      have hUpos : 0 < (T.biUnion id).card := by
        have h2 := hU_lb T hTP hTc
        have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
        exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) h2)
      have hlow := union_low_edges_of_sparse_parts Gᶜ hη'_pos T s (by omega) (hTc ▸ ht_ge) hdisj
        (fun u hu => hsize u (hTP hu)) hTcompl
      obtain ⟨X, _, hXcard, hXsp⟩ := sparse_subset_of_low_edges Gᶜ hη'_pos (T.biUnion id) hUpos hlow
      have hU2 := hU_lb T hTP hTc
      exact ⟨X, by linarith, Or.inr (isSparse_mono hη'_le hXsp)⟩

/-!
## Section 3: Levellings and the Pathfinder Lemma
-/

private lemma isSparse_deg_subset {V : Type*} [Fintype V] {G : SimpleGraph V} {η : ℝ}
    (hsp : IsSparse G η) (S : Finset V) (v : V) :
    ((S.filter (G.Adj v)).card : ℝ) < η * Fintype.card V := by
  have hle : (S.filter (G.Adj v)).card ≤ (Finset.univ.filter (G.Adj v)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
  exact (Nat.cast_le.mpr hle).trans_lt (hsp v)

/-- Minimal subset of `U` covering at least `t` vertices of `W` covers `< t + η |V|` vertices. -/
private lemma exists_minimal_cover {V : Type*} [Fintype V] {G : SimpleGraph V} {η : ℝ}
    (hsp : IsSparse G η) (U W : Finset V) {t : ℝ} (ht : 0 < t)
    (hcov : t ≤ ((W.filter (fun w => ∃ u ∈ U, G.Adj u w)).card : ℝ)) :
    ∃ U' ⊆ U, t ≤ ((W.filter (fun w => ∃ u ∈ U', G.Adj u w)).card : ℝ) ∧
      ((W.filter (fun w => ∃ u ∈ U', G.Adj u w)).card : ℝ) < t + η * Fintype.card V := by
  let cov (S : Finset V) : Finset V := W.filter (fun w => ∃ u ∈ S, G.Adj u w)
  have hex : ∃ n : ℕ, ∃ U' ⊆ U, U'.card = n ∧ t ≤ ((cov U').card : ℝ) :=
    ⟨U.card, U, Subset.refl _, rfl, hcov⟩
  let n0 := Nat.find hex
  obtain ⟨U', hU'U, hU'c, hU'cov⟩ := Nat.find_spec hex
  have hU'ne : U'.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    have : cov ∅ = ∅ := by simp [cov]
    rw [this, Finset.card_empty, Nat.cast_zero] at hU'cov
    linarith
  obtain ⟨u, hu⟩ := hU'ne
  let U'' := U'.erase u
  have hU''lt : U''.card < n0 := by
    rw [Finset.card_erase_of_mem hu, hU'c]
    have : 0 < U'.card := Finset.card_pos.mpr ⟨u, hu⟩
    omega
  have hU''cov : ((cov U'').card : ℝ) < t := by
    by_contra hge
    push Not at hge
    exact Nat.find_min hex hU''lt ⟨U'', (Finset.erase_subset u U').trans hU'U, rfl, hge⟩
  have hsub : cov U' ⊆ cov U'' ∪ W.filter (G.Adj u) := by
    intro w hw
    simp only [cov, Finset.mem_filter] at hw
    rcases hw with ⟨hwW, x, hxU', hxw⟩
    by_cases hxu : x = u
    · subst hxu
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwW, hxw⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hwW, x, Finset.mem_erase.mpr ⟨hxu, hxU'⟩, hxw⟩)
  have hcard_le : (cov U').card ≤ (cov U'').card + (W.filter (G.Adj u)).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcard_leR : ((cov U').card : ℝ) ≤ ((cov U'').card : ℝ) + ((W.filter (G.Adj u)).card : ℝ) := by
    exact_mod_cast hcard_le
  have hdeg : ((W.filter (G.Adj u)).card : ℝ) < η * Fintype.card V := isSparse_deg_subset hsp W u
  exact ⟨U', hU'U, hU'cov, by linarith⟩

/-- A levelling of height `s` in `G`: disjoint levels `L 0, ..., L s` with `L 0 = {apex}`,
each level covering the next, and non-adjacent levels anticomplete. -/
structure Levelling {V : Type*} (G : SimpleGraph V) (s : ℕ) where
  L : Fin (s + 1) → Finset V
  apex : V
  L_zero : L 0 = {apex}
  disj : Pairwise fun i j => Disjoint (L i) (L j)
  covers : ∀ i : Fin s, ∀ v ∈ L i.succ, ∃ u ∈ L i.castSucc, G.Adj u v
  anti : ∀ i j : Fin (s + 1), i.1 + 2 ≤ j.1 → ∀ u ∈ L i, ∀ v ∈ L j, ¬ G.Adj u v

noncomputable def Levelling.heart {V : Type*} {G : SimpleGraph V} {s : ℕ} (ℒ : Levelling G s) : Finset V :=
  Finset.univ.biUnion (fun i : Fin s => ℒ.L i.castSucc)

noncomputable def Levelling.verts {V : Type*} {G : SimpleGraph V} {s : ℕ} (ℒ : Levelling G s) : Finset V :=
  Finset.univ.biUnion ℒ.L

def Levelling.base {V : Type*} {G : SimpleGraph V} {s : ℕ} (ℒ : Levelling G s) : Finset V :=
  ℒ.L (Fin.last s)

private lemma Levelling.anti_symm {V : Type*} {G : SimpleGraph V} {s : ℕ} (ℒ : Levelling G s)
    {i j : Fin (s + 1)} (hij : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1)
    {u v : V} (hu : u ∈ ℒ.L i) (hv : v ∈ ℒ.L j) : ¬ G.Adj u v := by
  rcases hij with h | h
  · exact ℒ.anti i j h u hu v hv
  · intro hadj; exact ℒ.anti j i h v hv u hu hadj.symm

/-- Every vertex in level `h` of a levelling is joined to the apex by a vertical path of length `h`. -/
private lemma Levelling.vertical_path {V : Type*} {G : SimpleGraph V} {s : ℕ} (ℒ : Levelling G s) :
    ∀ h : ℕ, (hh : h ≤ s) → ∀ v ∈ ℒ.L ⟨h, by omega⟩,
      ∃ q : Fin (h + 1) → V,
        q 0 = ℒ.apex ∧
        q (Fin.last h) = v ∧
        (∀ i : Fin (h + 1), q i ∈ ℒ.L ⟨i.1, by omega⟩) ∧
        (∀ i : Fin h, G.Adj (q i.castSucc) (q i.succ)) := by
  intro h
  induction h with
  | zero =>
    intro hh v hv
    have hv' : v = ℒ.apex := by
      have : v ∈ ℒ.L 0 := hv
      rw [ℒ.L_zero, Finset.mem_singleton] at this
      exact this
    refine ⟨fun _ => ℒ.apex, rfl, hv'.symm, ?_, fun i => Fin.elim0 i⟩
    intro i
    have hi : i.1 = 0 := by omega
    have hfin : (⟨i.1, by omega⟩ : Fin (s + 1)) = ⟨0, by omega⟩ := Fin.ext hi
    rw [hfin, hv'.symm]
    exact hv
  | succ h ih =>
    intro hh v hv
    obtain ⟨u, hu, huv⟩ := ℒ.covers ⟨h, by omega⟩ v hv
    obtain ⟨q, hq0, hqlast, hqmem, hqadj⟩ := ih (by omega) u hu
    let q' : Fin (h + 2) → V := fun i =>
      if hi : i.1 < h + 1 then q ⟨i.1, hi⟩ else v
    refine ⟨q', ?_, ?_, ?_, ?_⟩
    · simp [q', hq0]
    · simp [q']
    · intro i
      by_cases hi : i.1 < h + 1
      · simp only [q', dif_pos hi]
        exact hqmem ⟨i.1, hi⟩
      · simp only [q', dif_neg hi]
        have hi_eq : i.1 = h + 1 := by omega
        convert hv using 2
        exact Fin.ext hi_eq
    · intro i
      by_cases hi : i.1 < h
      · have h1 : i.castSucc.1 < h + 1 := by simp; omega
        have h2 : i.succ.1 < h + 1 := by simp; omega
        simp only [q', dif_pos h1, dif_pos h2]
        exact hqadj ⟨i.1, hi⟩
      · have hi_eq : i.1 = h := by omega
        have h1 : i.castSucc.1 < h + 1 := by simp; omega
        have h2 : ¬ i.succ.1 < h + 1 := by simp; omega
        simp only [q', dif_pos h1, dif_neg h2]
        have heq : (⟨i.castSucc.1, h1⟩ : Fin (h + 1)) = Fin.last h := Fin.ext (by simp [hi_eq])
        rw [heq, hqlast]
        exact huv

/-- Lemma 3.1 (integer-exponent version): bounded sequence of naturals admits a `ρ`-flat window. -/
private lemma repeat_lemma {ρ : ℝ} (hρ : 1 ≤ ρ) {m k K : ℕ}
    (hm : 1 ≤ m) (_hk : 0 < k) (hK : (m + 1) * k < K)
    (f : ℕ → ℕ) (hf : ∀ i < K, (f i : ℝ) ≤ ρ ^ m) :
    ∃ i < K - k, ∀ j, i ≤ j → j ≤ i + k → (f j : ℝ) ≤ ρ * (f i : ℝ) := by
  by_contra h
  push Not at h
  have hstep : ∀ i < K - k, ∃ j, i < j ∧ j ≤ i + k ∧ ρ * (f i : ℝ) < (f j : ℝ) := by
    intro i hi
    obtain ⟨j, hij, hjik, hlt⟩ := h i hi
    have hne : i ≠ j := by
      rintro rfl
      have : (f i : ℝ) ≤ ρ * (f i : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) (f i)]
      linarith
    exact ⟨j, by omega, hjik, hlt⟩
  let nxt (i : ℕ) : ℕ := if hi : i < K - k then (hstep i hi).choose else i
  let x : ℕ → ℕ := Nat.rec 0 (fun _ prev => nxt prev)
  have hex_stop : ∃ t, K - k ≤ x t := by
    by_contra hno
    push Not at hno
    have hinc : ∀ s, s ≤ x s := by
      intro s
      induction s with
      | zero => exact Nat.zero_le _
      | succ s ih =>
        have hlt : x s < K - k := hno s
        have hgt : x s < nxt (x s) := by
          simp only [nxt, dif_pos hlt]
          exact (hstep (x s) hlt).choose_spec.1
        change s + 1 ≤ nxt (x s)
        omega
    have := hinc (K - k)
    have := hno (K - k)
    omega
  let t := @Nat.find (fun s => K - k ≤ x s) (Classical.decPred _) hex_stop
  have hxt_ge : K - k ≤ x t := @Nat.find_spec (fun s => K - k ≤ x s) (Classical.decPred _) hex_stop
  have hx_lt : ∀ s < t, x s < K - k := fun s hs => by
    have := @Nat.find_min (fun s => K - k ≤ x s) (Classical.decPred _) hex_stop s hs
    omega
  have hx_step_le : ∀ s < t, x (s + 1) ≤ x s + k := by
    intro s hs
    have hlt := hx_lt s hs
    change nxt (x s) ≤ x s + k
    simp only [nxt, dif_pos hlt]
    exact (hstep (x s) hlt).choose_spec.2.1
  have hx_step_val : ∀ s < t, ρ * (f (x s) : ℝ) < (f (x (s + 1)) : ℝ) := by
    intro s hs
    have hlt := hx_lt s hs
    change ρ * (f (x s) : ℝ) < (f (nxt (x s)) : ℝ)
    simp only [nxt, dif_pos hlt]
    exact (hstep (x s) hlt).choose_spec.2.2
  have hx_mul : ∀ s ≤ t, x s ≤ s * k := by
    intro s
    induction s with
    | zero => intro _; exact Nat.zero_le _
    | succ s ih =>
      intro hs
      have h1 := ih (by omega)
      have h2 := hx_step_le s (by omega)
      nlinarith
  have ht_ge : m + 1 ≤ t := by
    have h1 := hx_mul t le_rfl
    have hmk : (m + 1) * k = m * k + k := by ring
    have h2 : m * k < K - k := by omega
    have h3 : m * k < t * k := lt_of_lt_of_le h2 (hxt_ge.trans h1)
    have : m < t := Nat.lt_of_mul_lt_mul_right h3
    omega
  have hxt_lt : x t < K := by
    have h1 := hx_step_le (t - 1) (by omega)
    have h2 := hx_lt (t - 1) (by omega)
    have heq : t - 1 + 1 = t := by omega
    rw [heq] at h1
    omega
  have hf1_ge : 1 ≤ f (x 1) := by
    have h1 := hx_step_val 0 (by omega)
    have h0 : (0 : ℝ) ≤ ρ * (f (x 0) : ℝ) := by positivity
    have hpos : (0 : ℝ) < (f (x 1) : ℝ) := lt_of_le_of_lt h0 h1
    exact Nat.pos_of_ne_zero (by intro hz; rw [hz, Nat.cast_zero] at hpos; linarith)
  have hf_pow : ∀ s, 2 ≤ s → s ≤ t → ρ ^ (s - 1) < (f (x s) : ℝ) := by
    intro s hs2
    induction s with
    | zero => omega
    | succ s ih =>
      intro hst
      rw [Nat.add_sub_cancel]
      by_cases hs1 : s = 1
      · subst hs1
        have h1 := hx_step_val 1 (by omega)
        have h2 : (1 : ℝ) ≤ (f (x 1) : ℝ) := by exact_mod_cast hf1_ge
        have : ρ ^ 1 ≤ ρ * (f (x 1) : ℝ) := by
          rw [pow_one]; nlinarith
        linarith
      · have ih' := ih (by omega) (by omega)
        have h1 := hx_step_val s (by omega)
        have hpow : ρ ^ s = ρ * ρ ^ (s - 1) := by
          have : s = (s - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        have hmul : ρ * ρ ^ (s - 1) < ρ * (f (x s) : ℝ) :=
          mul_lt_mul_of_pos_left ih' (by linarith)
        linarith
  have hcontra := hf_pow t (by omega) le_rfl
  have hpow_le : ρ ^ m ≤ ρ ^ (t - 1) := pow_le_pow_right₀ hρ (by omega)
  have hupper := hf (x t) hxt_lt
  linarith

private def kVal (r l : ℕ) : ℕ := r ^ l - 1

private lemma kVal_pos {r l : ℕ} (hr : 2 ≤ r) (hl : 1 ≤ l) : 0 < kVal r l := by
  have : 2 ≤ r ^ l := by
    calc 2 ≤ r := hr
      _ = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ l := Nat.pow_le_pow_right (by omega) hl
  simp only [kVal]
  omega

private lemma kVal_succ_sub_gt {m l : ℕ} (hm : 2 ≤ m) (_hl : 1 ≤ l) :
    (m + 1) * kVal (m + 2) l < kVal (m + 2) (l + 1) := by
  simp only [kVal]
  have h1 : 1 ≤ (m + 2) ^ l := Nat.one_le_pow l (m + 2) (by omega)
  have h2 : (m + 2) ^ (l + 1) = (m + 2) * (m + 2) ^ l := by rw [pow_succ']
  have h3 : (m + 1) * ((m + 2) ^ l - 1) + (m + 1) = (m + 1) * (m + 2) ^ l := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel h1]
  have h4 : (m + 2) * (m + 2) ^ l = (m + 1) * (m + 2) ^ l + (m + 2) ^ l := by ring
  omega

/-- Lemma 3.2 (`findpath`): either find an induced path of length `l` stepping forward through
`B 0, ..., B (K - 1)` from `B₀`, or bound `|B₀|` and partition `B₀` into `C_i` leaving large
non-neighborhoods in each window `B_i, ..., B_{i+k}`. -/
private lemma findpath {V : Type*} [Fintype V] (G : SimpleGraph V)
    {m : ℕ} (hm : 2 ≤ m) {η : ℝ} (hη : 0 < η)
    (hsp : IsSparse G η)
    (hcoh : IsCoherent G (η * (Fintype.card V : ℝ) ^ (1 - 1 / (m : ℝ))) (η * Fintype.card V))
    (hn2 : 2 ≤ Fintype.card V) :
    ∀ l : ℕ, 1 ≤ l →
      ∀ (B₀ : Finset V) (B : Fin (kVal (m + 2) l) → Finset V),
        (∀ j, Disjoint B₀ (B j)) →
        (Pairwise fun j₁ j₂ => Disjoint (B j₁) (B j₂)) →
        (∀ j, ((m + 2 : ℝ) ^ (2 * l)) * η * Fintype.card V ≤ (B j).card) →
        (∃ (p : Fin (l + 1) → V) (t : Fin l → Fin (kVal (m + 2) l)),
            StrictMono t ∧ p 0 ∈ B₀ ∧
            (∀ i : Fin l, p i.succ ∈ B (t i)) ∧
            (∀ i j : Fin (l + 1), G.Adj (p i) (p j) ↔ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1))) ∨
        ((B₀.card : ℝ) ≤ (kVal (m + 2) l : ℝ) * η * (Fintype.card V : ℝ) ^ (1 - 1 / (m : ℝ)) ∧
          ∃ C : Fin (kVal (m + 2) l - kVal (m + 2) (l - 1)) → Finset V,
            (∀ i, C i ⊆ B₀) ∧
            (B₀ ⊆ Finset.univ.biUnion C) ∧
            (∀ (i : Fin (kVal (m + 2) l - kVal (m + 2) (l - 1))) (j : Fin (kVal (m + 2) l)),
              i.1 ≤ j.1 → j.1 ≤ i.1 + kVal (m + 2) (l - 1) →
              ((m + 2 : ℝ) ^ (2 * (l - 1))) * η * Fintype.card V ≤
                ((B j).filter (fun v => ∀ u ∈ C i, ¬ G.Adj u v)).card)) := by
  let r : ℕ := m + 2
  have hr4 : 4 ≤ r := by omega
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  let c : ℝ := 1 / (m : ℝ)
  have hm_posR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let ρ : ℝ := (n : ℝ) ^ c
  have hρ_ge1 : 1 ≤ ρ := Real.one_le_rpow hn_ge1 (by positivity)
  have hρ_pos : 0 < ρ := by linarith
  have hρ_pow : ρ ^ m = (n : ℝ) := by
    dsimp [ρ, c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
    have hcm : 1 / (m : ℝ) * (m : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hm_posR)
    rw [hcm, Real.rpow_one]
  have hρ_div : (n : ℝ) / ρ = (n : ℝ) ^ (1 - c) := by
    dsimp [ρ]
    rw [Real.rpow_sub hn_pos, Real.rpow_one]
  intro l
  induction l with
  | zero => intro hl; omega
  | succ l' ih =>
    intro _ B₀ B hdisj0 hdisjB hBsize
    by_cases hl'0 : l' = 0
    · -- Base case l = 1
      subst hl'0
      by_cases hedge : ∃ u ∈ B₀, ∃ j : Fin (kVal r 1), ∃ v ∈ B j, G.Adj u v
      · left
        rcases hedge with ⟨u, hu, j, v, hv, huv⟩
        refine ⟨![u, v], fun _ => j, fun a b hab => by omega, hu, ?_, ?_⟩
        · intro i
          have hi : i = 0 := Fin.ext (by omega)
          subst hi
          exact hv
        · intro a b
          fin_cases a <;> fin_cases b <;> simp [huv, huv.symm]
      · right
        push Not at hedge
        have hK1_pos : 0 < kVal r 1 := kVal_pos (by omega) le_rfl
        have hK1_ge1 : (1 : ℝ) ≤ (kVal r 1 : ℝ) := by exact_mod_cast hK1_pos
        have hB0_anti : ∀ x ∈ B₀, ∀ y ∈ B ⟨0, hK1_pos⟩, ¬ G.Adj x y :=
          fun x hx y hy => hedge x hx ⟨0, hK1_pos⟩ y hy
        have hB1_big : η * n ≤ ((B ⟨0, hK1_pos⟩).card : ℝ) := by
          have h1 := hBsize ⟨0, hK1_pos⟩
          have hr2 : (1 : ℝ) ≤ ((m + 2 : ℝ) ^ (2 * 1)) := by
            have : (1 : ℝ) ≤ (m + 2 : ℝ) := by linarith
            exact one_le_pow₀ this
          have hηn : 0 ≤ η * n := by positivity
          have : 1 * (η * n) ≤ ((m + 2 : ℝ) ^ (2 * 1)) * (η * n) :=
            mul_le_mul_of_nonneg_right hr2 hηn
          linarith
        have hB0_lt : (B₀.card : ℝ) < η * (n : ℝ) ^ (1 - c) := by
          rcases hcoh B₀ (B ⟨0, hK1_pos⟩) (hdisj0 ⟨0, hK1_pos⟩) hB0_anti with h1 | h2
          · exact h1
          · linarith
        refine ⟨?_, fun _ => B₀, fun _ => Subset.refl _, ?_, ?_⟩
        · have hfac : 0 ≤ η * (n : ℝ) ^ (1 - c) := by positivity
          have : 1 * (η * (n : ℝ) ^ (1 - c)) ≤ (kVal r 1 : ℝ) * (η * (n : ℝ) ^ (1 - c)) :=
            mul_le_mul_of_nonneg_right hK1_ge1 hfac
          linarith
        · intro v hv
          rw [Finset.mem_biUnion]
          have hsub_pos : 0 < kVal r 1 - kVal r 0 := by simp [kVal]; omega
          exact ⟨⟨0, hsub_pos⟩, Finset.mem_univ _, hv⟩
        · intro i j hij hjle
          have hfil : (B j).filter (fun v => ∀ u ∈ B₀, ¬ G.Adj u v) = B j := by
            rw [Finset.filter_eq_self]
            intro v hv u hu
            exact hedge u hu j v hv
          rw [hfil]
          have h1 := hBsize j
          have hr2 : (1 : ℝ) ≤ ((m + 2 : ℝ) ^ (2 * 1)) := by
            have : (1 : ℝ) ≤ (m + 2 : ℝ) := by linarith
            exact one_le_pow₀ this
          have hηn : 0 ≤ η * n := by positivity
          have : 1 * (η * n) ≤ ((m + 2 : ℝ) ^ (2 * 1)) * (η * n) :=
            mul_le_mul_of_nonneg_right hr2 hηn
          simp only [Nat.add_sub_cancel, mul_zero, pow_zero, one_mul]
          linarith
    · -- Inductive step: l = l' + 1 with l' ≥ 1
      have hl'1 : 1 ≤ l' := by omega
      let K := kVal r (l' + 1)
      let k := kVal r l'
      have hk_pos : 0 < k := kVal_pos (by omega) hl'1
      have hK_gt : (m + 1) * k < K := kVal_succ_sub_gt hm hl'1
      have hKk_pos : 0 < K - k := by
        have : k ≤ (m + 1) * k := Nat.le_mul_of_pos_left k (by omega)
        omega
      let vs : List V := B₀.toList
      let q : ℕ := vs.length
      have hvs_mem : ∀ v, v ∈ vs ↔ v ∈ B₀ := fun v => Finset.mem_toList
      -- Helper step existence (Prop, so Lean never unfolds it during reduction)
      have hex_step : ∀ (A_cur : Fin (K - k) → Fin K → Finset V) (h : ℕ) (hh : h < q),
          let Atot_cur : Finset V :=
            Finset.univ.biUnion (fun i : Fin (K - k) => Finset.univ.biUnion (fun j : Fin K => A_cur i j))
          let X : Fin K → Finset V := fun j => (B j \ Atot_cur).filter (G.Adj vs[h])
          ∃ t : Fin (K - k), ∀ j : Fin K, t.1 ≤ j.1 → j.1 ≤ t.1 + k →
            ((X j).card : ℝ) ≤ ρ * ((X ⟨t.1, by omega⟩).card : ℝ) := by
        intro A_cur h hh
        set Atot_cur : Finset V :=
          Finset.univ.biUnion (fun i : Fin (K - k) => Finset.univ.biUnion (fun j : Fin K => A_cur i j))
        set X : Fin K → Finset V := fun j => (B j \ Atot_cur).filter (G.Adj vs[h])
        let f : ℕ → ℕ := fun j => if hj : j < K then (X ⟨j, hj⟩).card else 0
        have hf : ∀ j < K, (f j : ℝ) ≤ ρ ^ m := by
          intro j hj
          simp only [f, dif_pos hj]
          rw [hρ_pow]
          exact Nat.cast_le.mpr (Finset.card_le_univ _)
        obtain ⟨tval, htlt, htspec⟩ := repeat_lemma hρ_ge1 (by omega) hk_pos hK_gt f hf
        refine ⟨⟨tval, htlt⟩, fun j htj hjtk => ?_⟩
        have h1 := htspec j.1 htj hjtk
        have htK : tval < K := by omega
        simp only [f, dif_pos j.2, dif_pos htK] at h1
        exact h1
      -- Iterative greedy type assignment and set accumulation over h = 0, ..., q
      let stepFn : ℕ → (Fin (K - k) → Fin K → Finset V) × (ℕ → Fin (K - k)) →
          (Fin (K - k) → Fin K → Finset V) × (ℕ → Fin (K - k)) := fun h st =>
        if hh : h < q then
          let Atot_cur : Finset V :=
            Finset.univ.biUnion (fun i : Fin (K - k) => Finset.univ.biUnion (fun j : Fin K => st.1 i j))
          let X : Fin K → Finset V := fun j => (B j \ Atot_cur).filter (G.Adj vs[h])
          let t : Fin (K - k) := (hex_step st.1 h hh).choose
          (fun i j => if i = t ∧ i.1 ≤ j.1 ∧ j.1 ≤ i.1 + k then st.1 i j ∪ X j else st.1 i j,
           fun h' => if h' = h then t else st.2 h')
        else st
      let St : ℕ → (Fin (K - k) → Fin K → Finset V) × (ℕ → Fin (K - k)) :=
        Nat.rec (fun _ _ => ∅, fun _ => ⟨0, hKk_pos⟩) stepFn
      let A (h : ℕ) := (St h).1
      let ty (h : ℕ) := (St h).2
      let Atot (h : ℕ) : Finset V :=
        Finset.univ.biUnion (fun i : Fin (K - k) => Finset.univ.biUnion (fun j : Fin K => A h i j))
      -- Helper lemma unpacking St (h + 1) when h < q
      have hSt_succ : ∀ (h : ℕ) (hh : h < q),
          let X : Fin K → Finset V := fun j => (B j \ Atot h).filter (G.Adj vs[h])
          ∃ t : Fin (K - k),
            (∀ j : Fin K, t.1 ≤ j.1 → j.1 ≤ t.1 + k →
              ((X j).card : ℝ) ≤ ρ * ((X ⟨t.1, by omega⟩).card : ℝ)) ∧
            (∀ i j, A (h + 1) i j =
              if i = t ∧ i.1 ≤ j.1 ∧ j.1 ≤ i.1 + k then A h i j ∪ X j else A h i j) ∧
            (∀ h', ty (h + 1) h' = if h' = h then t else ty h h') := by
        intro h hh
        have hstep_eq : St (h + 1) = stepFn h (St h) := rfl
        refine ⟨(hex_step (A h) h hh).choose, (hex_step (A h) h hh).choose_spec, ?_, ?_⟩
        · intro i j
          change (St (h + 1)).1 i j = _
          rw [hstep_eq]
          simp only [stepFn, dif_pos hh]
          rfl
        · intro h'
          change (St (h + 1)).2 h' = _
          rw [hstep_eq]
          simp only [stepFn, dif_pos hh]
          rfl
      -- Invariant 1: ty stabilizes for h' < h
      have hty_stable : ∀ h₁ h₂ h', h' < h₁ → h₁ ≤ h₂ → h₂ ≤ q → ty h₂ h' = ty h₁ h' := by
        intro h₁ h₂ h' hh' h12
        induction h₂ with
        | zero => omega
        | succ h₂ ih =>
          intro hq2
          by_cases heq : h₁ = h₂ + 1
          · subst heq; rfl
          · obtain ⟨t, _, _, hty_eq⟩ := hSt_succ h₂ (by omega)
            rw [hty_eq h', if_neg (by omega)]
            exact ih (by omega) (by omega)
      -- Invariant 2: A h i j ⊆ B j and empty outside i ≤ j ≤ i + k
      have hA_sub : ∀ h ≤ q, ∀ i j, A h i j ⊆ B j ∧ (¬ (i.1 ≤ j.1 ∧ j.1 ≤ i.1 + k) → A h i j = ∅) := by
        intro h
        induction h with
        | zero =>
          intro _ i j
          exact ⟨Finset.empty_subset _, fun _ => rfl⟩
        | succ h ih =>
          intro hq1 i j
          obtain ⟨t, _, hA_eq, _⟩ := hSt_succ h (by omega)
          obtain ⟨ihsub, ihempty⟩ := ih (by omega) i j
          rw [hA_eq i j]
          split_ifs with hc
          · refine ⟨Finset.union_subset ihsub ?_, fun hnot => (hnot ⟨hc.2.1, hc.2.2⟩).elim⟩
            exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
          · exact ⟨ihsub, ihempty⟩
      -- Invariant 3: Atot is monotone
      have hAtot_mono : ∀ h₁ h₂, h₁ ≤ h₂ → h₂ ≤ q → Atot h₁ ⊆ Atot h₂ := by
        intro h₁ h₂ h12
        induction h₂ with
        | zero =>
          intro _; have : h₁ = 0 := by omega
          subst this; exact Subset.refl _
        | succ h₂ ih =>
          intro hq2
          by_cases heq : h₁ = h₂ + 1
          · subst heq; exact Subset.refl _
          · refine (ih (by omega) (by omega)).trans ?_
            obtain ⟨t, _, hA_eq, _⟩ := hSt_succ h₂ (by omega)
            intro x hx
            simp only [Atot, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx ⊢
            rcases hx with ⟨i, j, hxij⟩
            refine ⟨i, j, ?_⟩
            rw [hA_eq i j]
            split_ifs
            · exact Finset.mem_union_left _ hxij
            · exact hxij
      -- Invariant 4 (Claim 1): (A h i j).card ≤ ρ * (A h i ⟨i.1, _⟩).card
      have hA_ratio : ∀ h ≤ q, ∀ (i : Fin (K - k)) (j : Fin K),
          ((A h i j).card : ℝ) ≤ ρ * ((A h i ⟨i.1, by omega⟩).card : ℝ) := by
        intro h
        induction h with
        | zero =>
          intro _ i j
          simp [A, St]
        | succ h ih =>
          intro hq1 i j
          obtain ⟨t, ht_rat, hA_eq, _⟩ := hSt_succ h (by omega)
          have hprev := ih (by omega) i j
          rw [hA_eq i j, hA_eq i ⟨i.1, by omega⟩]
          by_cases hit : i = t
          · subst hit
            have hiK : i.1 < K := by have := i.2; omega
            have hself : i = i ∧ i.1 ≤ i.1 ∧ i.1 ≤ i.1 + k := ⟨rfl, le_rfl, Nat.le_add_right _ _⟩
            rw [if_pos hself]
            split_ifs with hc
            · have hdisj1 : Disjoint (A h i j) ((B j \ Atot h).filter (G.Adj vs[h])) := by
                rw [Finset.disjoint_left]
                intro x hx1 hx2
                have hxAtot : x ∈ Atot h := by
                  simp only [Atot, Finset.mem_biUnion, Finset.mem_univ, true_and]
                  exact ⟨i, j, hx1⟩
                exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2 hxAtot
              have hdisj2 : Disjoint (A h i ⟨i.1, hiK⟩)
                  ((B ⟨i.1, hiK⟩ \ Atot h).filter (G.Adj vs[h])) := by
                rw [Finset.disjoint_left]
                intro x hx1 hx2
                have hxAtot : x ∈ Atot h := by
                  simp only [Atot, Finset.mem_biUnion, Finset.mem_univ, true_and]
                  exact ⟨i, ⟨i.1, hiK⟩, hx1⟩
                exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2 hxAtot
              rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2]
              push_cast
              have hrat := ht_rat j hc.2.1 hc.2.2
              linarith
            · have hle : ((A h i ⟨i.1, hiK⟩).card : ℝ) ≤
                  (((A h i ⟨i.1, hiK⟩ ∪
                    (B ⟨i.1, hiK⟩ \ Atot h).filter (G.Adj vs[h])).card : ℕ) : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_left)
              nlinarith
          · rw [if_neg (fun hc => hit hc.1), if_neg (fun hc => hit hc.1)]
            exact hprev
      -- Invariant 5 (Claim 2): if h' < h, ty h h' = i, i ≤ j ≤ i + k, x ∈ B j, G.Adj vs[h'] x → x ∈ Atot h
      have hA_cover : ∀ (h : ℕ) (hhq : h ≤ q) (h' : ℕ) (hh' : h' < h) (j : Fin K) (x : V),
          (ty h h').1 ≤ j.1 → j.1 ≤ (ty h h').1 + k → x ∈ B j → G.Adj (vs[h']'(by omega)) x →
          x ∈ Atot h := by
        intro h
        induction h with
        | zero => intro _ _ hh'; omega
        | succ h ih =>
          intro hq1 h' hh' j x htj hjtk hxB hadj
          by_cases hlt : h' < h
          · have htyeq : ty (h + 1) h' = ty h h' := hty_stable h (h + 1) h' hlt (by omega) hq1
            rw [htyeq] at htj hjtk
            exact hAtot_mono h (h + 1) (by omega) hq1 (ih (by omega) h' hlt j x htj hjtk hxB hadj)
          · have heq : h' = h := by omega
            subst h'
            by_cases hxold : x ∈ Atot h
            · exact hAtot_mono h (h + 1) (by omega) hq1 hxold
            · obtain ⟨t, _, hA_eq, hty_eq⟩ := hSt_succ h (by omega)
              have htyh : ty (h + 1) h = t := by rw [hty_eq h, if_pos rfl]
              rw [htyh] at htj hjtk
              simp only [Atot, Finset.mem_biUnion, Finset.mem_univ, true_and]
              refine ⟨t, j, ?_⟩
              rw [hA_eq t j, if_pos ⟨rfl, htj, hjtk⟩]
              exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxB, hxold⟩, hadj⟩)
      -- Invariant 6: every x ∈ A h i j has a neighbor vs[h'] with h' < h and ty h h' = i
      have hA_nbr : ∀ (h : ℕ) (hhq : h ≤ q) (i : Fin (K - k)) (j : Fin K) (x : V),
          x ∈ A h i j → ∃ (h' : ℕ) (hh' : h' < h), ty h h' = i ∧ G.Adj (vs[h']'(by omega)) x := by
        intro h
        induction h with
        | zero => intro _ _ _ _ hx; simp [A, St] at hx
        | succ h ih =>
          intro hq1 i j x hx
          obtain ⟨t, _, hA_eq, hty_eq⟩ := hSt_succ h (by omega)
          rw [hA_eq i j] at hx
          split_ifs at hx with hc
          · rcases Finset.mem_union.mp hx with hxold | hxnew
            · obtain ⟨h', hh', hty', hadj⟩ := ih (by omega) i j x hxold
              refine ⟨h', by omega, ?_, hadj⟩
              rw [hty_eq h', if_neg (by omega), hty']
            · refine ⟨h, by omega, ?_, (Finset.mem_filter.mp hxnew).2⟩
              rw [hty_eq h, if_pos rfl, hc.1]
          · obtain ⟨h', hh', hty', hadj⟩ := ih (by omega) i j x hx
            refine ⟨h', by omega, ?_, hadj⟩
            rw [hty_eq h', if_neg (by omega), hty']
      -- Invariant 7: step card bound
      have hA_step_card : ∀ (h : ℕ), h < q → ∀ i j,
          ((A (h + 1) i j).card : ℝ) < ((A h i j).card : ℝ) + η * n := by
        intro h hh i j
        obtain ⟨t, _, hA_eq, _⟩ := hSt_succ h hh
        rw [hA_eq i j]
        split_ifs with hc
        · have hle : (A h i j ∪ (B j \ Atot h).filter (G.Adj vs[h])).card ≤
              (A h i j).card + ((B j \ Atot h).filter (G.Adj vs[h])).card := Finset.card_union_le _ _
          have hleR : ((A h i j ∪ (B j \ Atot h).filter (G.Adj vs[h])).card : ℝ) ≤
              ((A h i j).card : ℝ) + (((B j \ Atot h).filter (G.Adj vs[h])).card : ℝ) := by
            exact_mod_cast hle
          have hdeg := isSparse_deg_subset hsp (B j \ Atot h) vs[h]
          linarith
        · have : 0 < η * n := by positivity
          linarith
      -- Bound on |Atot h ∩ B j| when all |A h i j| ≤ M
      have hAtot_inter_le : ∀ h ≤ q, ∀ M : ℝ, 0 ≤ M →
          (∀ i j, ((A h i j).card : ℝ) ≤ M) →
          ∀ j : Fin K, (((Atot h ∩ B j).card : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) * M := by
        intro h hhq M hM hbound j
        let Ij : Finset (Fin (K - k)) := Finset.univ.filter (fun i => i.1 ≤ j.1 ∧ j.1 ≤ i.1 + k)
        have hsub : Atot h ∩ B j ⊆ Ij.biUnion (fun i => A h i j) := by
          intro x hx
          rw [Finset.mem_inter] at hx
          rcases hx with ⟨hxAtot, hxBj⟩
          simp only [Atot, Finset.mem_biUnion, Finset.mem_univ, true_and] at hxAtot
          rcases hxAtot with ⟨i, j', hxij'⟩
          have hj'eq : j' = j := by
            by_contra hne
            have hxBj' : x ∈ B j' := (hA_sub h hhq i j').1 hxij'
            exact Finset.disjoint_left.mp (hdisjB hne) hxBj' hxBj
          subst j'
          have hrange : i.1 ≤ j.1 ∧ j.1 ≤ i.1 + k := by
            by_contra hnot
            rw [(hA_sub h hhq i j).2 hnot] at hxij'
            exact Finset.notMem_empty x hxij'
          rw [Finset.mem_biUnion]
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrange⟩, hxij'⟩
        have hIj_card : Ij.card ≤ k + 1 := by
          let emb : Fin (K - k) → ℕ := fun i => j.1 - i.1
          have hinj : Set.InjOn emb Ij := by
            intro a ha b hb hab
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            apply Fin.ext
            dsimp [emb] at hab
            omega
          have himg : ∀ i ∈ Ij, emb i ∈ Finset.range (k + 1) := by
            intro i hi
            have hi' := (Finset.mem_filter.mp hi).2
            rw [Finset.mem_range]
            dsimp [emb]
            omega
          calc Ij.card ≤ (Finset.range (k + 1)).card :=
                Finset.card_le_card_of_injOn emb himg hinj
            _ = k + 1 := Finset.card_range (k + 1)
        have hle1 : (Atot h ∩ B j).card ≤ ∑ i ∈ Ij, (A h i j).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        have hle1R : ((Atot h ∩ B j).card : ℝ) ≤ ∑ i ∈ Ij, ((A h i j).card : ℝ) := by
          exact_mod_cast hle1
        calc ((Atot h ∩ B j).card : ℝ)
            ≤ ∑ i ∈ Ij, ((A h i j).card : ℝ) := hle1R
          _ ≤ ∑ _i ∈ Ij, M := Finset.sum_le_sum (fun i _ => hbound i j)
          _ = (Ij.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((k + 1 : ℕ) : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hIj_card) hM
      -- Algebraic gap: r^(2*(l'+1)) - r^(2*l') ≥ (k + 1)^2
      have hgap : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + 2 : ℝ) ^ (2 * (l' + 1))) - ((m + 2 : ℝ) ^ (2 * l')) := by
        have hk1 : (k + 1 : ℕ) = r ^ l' := by
          have : 1 ≤ r ^ l' := Nat.one_le_pow l' r (by omega)
          simp only [k, kVal]; omega
        have hk1R : ((k + 1 : ℕ) : ℝ) = (m + 2 : ℝ) ^ l' := by
          rw [hk1]; push_cast [r]; rfl
        rw [hk1R]
        have hpow1 : ((m + 2 : ℝ) ^ l') ^ 2 = (m + 2 : ℝ) ^ (2 * l') := by
          rw [← pow_mul, mul_comm]
        have hpow2 : (m + 2 : ℝ) ^ (2 * (l' + 1)) = (m + 2 : ℝ) ^ 2 * (m + 2 : ℝ) ^ (2 * l') := by
          rw [← pow_add]; congr 1; omega
        rw [hpow1, hpow2]
        have hge2 : (2 : ℝ) ≤ (m + 2 : ℝ) ^ 2 := by
          have : (4 : ℝ) ≤ (m + 2 : ℝ) := by exact_mod_cast hr4
          nlinarith
        have hposp : (0 : ℝ) ≤ (m + 2 : ℝ) ^ (2 * l') := by positivity
        nlinarith
      -- Split on Claim (3): does some |A h i j| exceed k * η * n?
      by_cases hex_big : ∃ h ≤ q, ∃ (i : Fin (K - k)) (j : Fin K),
          (k : ℝ) * η * n < ((A h i j).card : ℝ)
      · -- Case 2: take minimum h such that some |A h i j| > k * η * n
        left
        let h := Nat.find hex_big
        have hh_spec : h ≤ q ∧ ∃ (i : Fin (K - k)) (j : Fin K), (k : ℝ) * η * n < ((A h i j).card : ℝ) :=
          Nat.find_spec hex_big
        have hhq : h ≤ q := hh_spec.1
        obtain ⟨i, j, hbig⟩ := hh_spec.2
        have hh_pos : 0 < h := by
          by_contra h0
          have h0' : h = 0 := by omega
          rw [h0'] at hbig
          have hA0 : A 0 i j = ∅ := rfl
          rw [hA0, Finset.card_empty, Nat.cast_zero] at hbig
          have : (0 : ℝ) ≤ (k : ℝ) * η * n := by positivity
          linarith
        have hprev_le : ∀ i' j', ((A (h - 1) i' j').card : ℝ) ≤ (k : ℝ) * η * n := by
          intro i' j'
          by_contra hgt
          push Not at hgt
          exact Nat.find_min hex_big (by omega : h - 1 < h) ⟨by omega, i', j', hgt⟩
        have hcur_le : ∀ i' j', ((A h i' j').card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * η * n := by
          intro i' j'
          have h1 := hA_step_card (h - 1) (by omega) i' j'
          have h2 := hprev_le i' j'
          have heq : h - 1 + 1 = h := by omega
          rw [heq] at h1
          push_cast
          linarith
        have hAtot_le : ∀ j' : Fin K, (((Atot h ∩ B j').card : ℝ)) ≤
            ((k + 1 : ℕ) : ℝ) ^ 2 * η * n := by
          intro j'
          have h1 := hAtot_inter_le h hhq (((k + 1 : ℕ) : ℝ) * η * n) (by positivity) hcur_le j'
          linarith [sq ((k + 1 : ℕ) : ℝ)]
        -- By Claim (1), |A h i i| > k * η * n^(1 - c)
        have hAii_big : (k : ℝ) * η * (n : ℝ) ^ (1 - c) < ((A h i ⟨i.1, by omega⟩).card : ℝ) := by
          have hrat := hA_ratio h hhq i j
          have hdiv : ((k : ℝ) * η * n) / ρ < ((A h i ⟨i.1, by omega⟩).card : ℝ) := by
            rw [div_lt_iff₀ hρ_pos]
            linarith
          have heq : ((k : ℝ) * η * n) / ρ = (k : ℝ) * η * (n : ℝ) ^ (1 - c) := by
            rw [mul_div_assoc, hρ_div]
          linarith
        -- Define D = vertices vs[h'] with h' < h and ty h h' = i
        let D : Finset V := B₀.filter (fun v => ∃ (h' : ℕ) (hh' : h' < h),
          vs[h']'(by omega) = v ∧ ty h h' = i)
        -- Define D_sub : Fin k → Finset V for indices i + 1, ..., i + k
        have hiK : i.1 < K := by have := i.2; omega
        have hiu_lt : ∀ u : Fin k, i.1 + 1 + u.1 < K := fun u => by
          have := i.2; have := u.2; omega
        let Dsub : Fin k → Finset V := fun u =>
          (B ⟨i.1 + 1 + u.1, hiu_lt u⟩).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
        -- Show B (i + 1 + u) \ Atot h ⊆ Dsub u
        have hDsub_size : ∀ u : Fin k,
            ((m + 2 : ℝ) ^ (2 * l')) * η * n ≤ ((Dsub u).card : ℝ) := by
          intro u
          let ju : Fin K := ⟨i.1 + 1 + u.1, hiu_lt u⟩
          have hsub : B ju \ Atot h ⊆ Dsub u := by
            intro x hx
            rw [Finset.mem_sdiff] at hx
            rw [Finset.mem_filter]
            refine ⟨hx.1, fun w hw hadj => ?_⟩
            obtain ⟨_, h', hh', rfl, hty'⟩ := Finset.mem_filter.mp hw
            have hmem := hA_cover h hhq h' hh' ju x (by rw [hty']; dsimp [ju]; omega)
              (by rw [hty']; dsimp [ju]; have := u.2; omega) hx.1 hadj
            exact hx.2 hmem
          have hsdiff : (B ju \ Atot h).card + (Atot h ∩ B ju).card = (B ju).card := by
            rw [Finset.inter_comm]
            exact Finset.card_sdiff_add_card_inter (B ju) (Atot h)
          have hsdiffR : ((B ju \ Atot h).card : ℝ) + ((Atot h ∩ B ju).card : ℝ) = ((B ju).card : ℝ) := by
            exact_mod_cast hsdiff
          have hBj := hBsize ju
          have hAt := hAtot_le ju
          have hleD : ((B ju \ Atot h).card : ℝ) ≤ ((Dsub u).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
          have hgap_mul : ((k + 1 : ℕ) : ℝ) ^ 2 * (η * n) ≤
              (((m + 2 : ℝ) ^ (2 * (l' + 1))) - ((m + 2 : ℝ) ^ (2 * l'))) * (η * n) :=
            mul_le_mul_of_nonneg_right hgap (by positivity)
          linarith
        -- Apply IH to l' with B₀' = A h i i and B' = Dsub
        have hdisj_Aii : ∀ u : Fin k, Disjoint (A h i ⟨i.1, hiK⟩) (Dsub u) := by
          intro u
          have hdj : Disjoint (B ⟨i.1, hiK⟩) (B ⟨i.1 + 1 + u.1, hiu_lt u⟩) := by
            apply hdisjB
            intro heq
            have : i.1 = i.1 + 1 + u.1 := congrArg Fin.val heq
            omega
          exact hdj.mono (hA_sub h hhq i ⟨i.1, hiK⟩).1 (Finset.filter_subset _ _)
        have hdisj_Dsub : Pairwise fun u₁ u₂ : Fin k => Disjoint (Dsub u₁) (Dsub u₂) := by
          intro u₁ u₂ hne
          have hdj : Disjoint (B ⟨i.1 + 1 + u₁.1, hiu_lt u₁⟩) (B ⟨i.1 + 1 + u₂.1, hiu_lt u₂⟩) := by
            apply hdisjB
            intro heq
            have : i.1 + 1 + u₁.1 = i.1 + 1 + u₂.1 := congrArg Fin.val heq
            exact hne (Fin.ext (by omega))
          exact hdj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        rcases ih hl'1 (A h i ⟨i.1, hiK⟩) Dsub hdisj_Aii hdisj_Dsub hDsub_size with
            ⟨p', t', ht'mono, hp'0, hp'mem, hp'adj⟩ | ⟨hAii_le, _⟩
        · -- Extend induced path p' by prepending p₀ ∈ D adjacent to p' 0 ∈ A h i i
          obtain ⟨h', hh', hty', hadj0⟩ := hA_nbr h hhq i ⟨i.1, hiK⟩ (p' 0) hp'0
          let p₀ := vs[h']'(by omega)
          have hp₀_B0 : p₀ ∈ B₀ := (hvs_mem p₀).mp (List.getElem_mem _)
          have hp₀_D : p₀ ∈ D := Finset.mem_filter.mpr ⟨hp₀_B0, h', hh', rfl, hty'⟩
          let p : Fin (l' + 2) → V := Fin.cons p₀ p'
          let t : Fin (l' + 1) → Fin K :=
            Fin.cons ⟨i.1, hiK⟩ (fun u : Fin l' => ⟨i.1 + 1 + (t' u).1, hiu_lt (t' u)⟩)
          refine ⟨p, t, ?_, hp₀_B0, ?_, ?_⟩
          · intro a b
            refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro hab
            · exact (lt_irrefl _ hab).elim
            · simp only [t, Fin.cons_zero, Fin.cons_succ]
              show i.1 < i.1 + 1 + (t' b').1; omega
            · exfalso; exact Nat.not_lt_zero _ hab
            · simp only [t, Fin.cons_succ]
              have ha'b' : a' < b' := Fin.succ_lt_succ_iff.mp hab
              have hlt' : (t' a').1 < (t' b').1 := ht'mono ha'b'
              show i.1 + 1 + (t' a').1 < i.1 + 1 + (t' b').1; omega
          · intro a
            refine Fin.cases ?_ (fun a' => ?_) a
            · simp only [p, t, Fin.cons_succ, Fin.cons_zero]
              exact (hA_sub h hhq i ⟨i.1, hiK⟩).1 hp'0
            · simp only [p, t, Fin.cons_succ]
              exact (Finset.mem_filter.mp (hp'mem a')).1
          · intro a b
            refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
            · simp [p]
            · simp only [p, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
              by_cases hb'0 : b' = 0
              · subst hb'0
                simp only [Fin.val_zero, zero_add, true_or, iff_true]
                exact hadj0
              · have hno : ¬ G.Adj p₀ (p' b') := by
                  have hb'pos : 0 < b'.1 := Nat.pos_of_ne_zero (fun h => hb'0 (Fin.ext h))
                  have hmem := hp'mem ⟨b'.1 - 1, by omega⟩
                  have hsucc : (⟨b'.1 - 1, by omega⟩ : Fin l').succ = b' := Fin.ext (by simp; omega)
                  rw [hsucc] at hmem
                  exact (Finset.mem_filter.mp hmem).2 p₀ hp₀_D
                have hb'ne : b'.1 ≠ 0 := fun h => hb'0 (Fin.ext h)
                simp only [hno, false_iff]
                omega
            · simp only [p, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
              by_cases ha'0 : a' = 0
              · subst ha'0
                simp only [Fin.val_zero, zero_add, or_true, iff_true]
                exact hadj0.symm
              · have hno : ¬ G.Adj (p' a') p₀ := by
                  have ha'pos : 0 < a'.1 := Nat.pos_of_ne_zero (fun h => ha'0 (Fin.ext h))
                  have hmem := hp'mem ⟨a'.1 - 1, by omega⟩
                  have hsucc : (⟨a'.1 - 1, by omega⟩ : Fin l').succ = a' := Fin.ext (by simp; omega)
                  rw [hsucc] at hmem
                  exact fun hadj => (Finset.mem_filter.mp hmem).2 p₀ hp₀_D hadj.symm
                have ha'ne : a'.1 ≠ 0 := fun h => ha'0 (Fin.ext h)
                simp only [hno, false_iff]
                omega
            · simp only [p, Fin.cons_succ, Fin.val_succ]
              rw [hp'adj a' b']
              omega
        · -- Outcome 2 of IH contradicts |A h i i| > k * η * n^(1 - c)
          exfalso
          dsimp [k, r, n, c] at hAii_big
          linarith
      · -- Case 1: for all i, j, |A q i j| ≤ k * η * n → Outcome 2 holds!
        right
        push Not at hex_big
        have hq_le : ∀ i j, ((A q i j).card : ℝ) ≤ (k : ℝ) * η * n := hex_big q le_rfl
        have hAtot_le : ∀ j : Fin K, (((Atot q ∩ B j).card : ℝ)) ≤
            ((k + 1 : ℕ) : ℝ) * ((k : ℝ) * η * n) :=
          hAtot_inter_le q le_rfl ((k : ℝ) * η * n) (by positivity) hq_le
        let C : Fin (K - k) → Finset V := fun i =>
          B₀.filter (fun v => ∃ (h' : ℕ) (hh' : h' < q), vs[h'] = v ∧ ty q h' = i)
        have hC_sub : ∀ i, C i ⊆ B₀ := fun _ => Finset.filter_subset _ _
        have hC_union : B₀ ⊆ Finset.univ.biUnion C := by
          intro v hv
          have hvlist : v ∈ vs := (hvs_mem v).mpr hv
          obtain ⟨h', hh', hget⟩ := List.getElem_of_mem hvlist
          rw [Finset.mem_biUnion]
          exact ⟨ty q h', Finset.mem_univ _, Finset.mem_filter.mpr ⟨hv, h', hh', hget, rfl⟩⟩
        have hBj_sdiff : ∀ j : Fin K,
            ((m + 2 : ℝ) ^ (2 * l')) * η * n ≤ ((B j \ Atot q).card : ℝ) := by
          intro j
          have hsdiff : (B j \ Atot q).card + (Atot q ∩ B j).card = (B j).card := by
            rw [Finset.inter_comm]
            exact Finset.card_sdiff_add_card_inter (B j) (Atot q)
          have hsdiffR : ((B j \ Atot q).card : ℝ) + ((Atot q ∩ B j).card : ℝ) = ((B j).card : ℝ) := by
            exact_mod_cast hsdiff
          have hBj := hBsize j
          have hAt := hAtot_le j
          have hkk1 : ((k + 1 : ℕ) : ℝ) * (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
          have hgap_mul : ((k + 1 : ℕ) : ℝ) * (k : ℝ) * (η * n) ≤
              (((m + 2 : ℝ) ^ (2 * (l' + 1))) - ((m + 2 : ℝ) ^ (2 * l'))) * (η * n) :=
            mul_le_mul_of_nonneg_right (hkk1.trans hgap) (by positivity)
          linarith
        have hC_anti : ∀ (i : Fin (K - k)) (j : Fin K), i.1 ≤ j.1 → j.1 ≤ i.1 + k →
            ∀ u ∈ C i, ∀ x ∈ B j \ Atot q, ¬ G.Adj u x := by
          intro i j hij hjik u hu x hx hadj
          obtain ⟨_, h', hh', rfl, hty'⟩ := Finset.mem_filter.mp hu
          rw [Finset.mem_sdiff] at hx
          exact hx.2 (hA_cover q le_rfl h' hh' j x (by rw [hty']; exact hij)
            (by rw [hty']; exact hjik) hx.1 hadj)
        have hCi_lt : ∀ i : Fin (K - k), ((C i).card : ℝ) < η * (n : ℝ) ^ (1 - c) := by
          intro i
          let ji : Fin K := ⟨i.1, by omega⟩
          have hdisj_i : Disjoint (C i) (B ji \ Atot q) :=
            (hdisj0 ji).mono (hC_sub i) Finset.sdiff_subset
          have hanti_i := hC_anti i ji le_rfl (Nat.le_add_right _ _)
          have hbig_i : η * n ≤ ((B ji \ Atot q).card : ℝ) := by
            have h1 := hBj_sdiff ji
            have hrp : (1 : ℝ) ≤ (m + 2 : ℝ) ^ (2 * l') := one_le_pow₀ (by linarith)
            have : 1 * (η * n) ≤ ((m + 2 : ℝ) ^ (2 * l')) * (η * n) :=
              mul_le_mul_of_nonneg_right hrp (by positivity)
            linarith
          rcases hcoh (C i) (B ji \ Atot q) hdisj_i hanti_i with h1 | h2
          · exact h1
          · linarith
        have hB0_le : (B₀.card : ℝ) ≤ (K : ℝ) * η * (n : ℝ) ^ (1 - c) := by
          have h1 : B₀.card ≤ ∑ i : Fin (K - k), (C i).card :=
            (Finset.card_le_card hC_union).trans Finset.card_biUnion_le
          have h1R : (B₀.card : ℝ) ≤ ∑ i : Fin (K - k), ((C i).card : ℝ) := by exact_mod_cast h1
          have h2 : ∑ i : Fin (K - k), ((C i).card : ℝ) ≤
              ((K - k : ℕ) : ℝ) * (η * (n : ℝ) ^ (1 - c)) := by
            calc ∑ i : Fin (K - k), ((C i).card : ℝ)
                ≤ ∑ _i : Fin (K - k), (η * (n : ℝ) ^ (1 - c)) :=
                  Finset.sum_le_sum (fun i _ => le_of_lt (hCi_lt i))
              _ = ((K - k : ℕ) : ℝ) * (η * (n : ℝ) ^ (1 - c)) := by
                  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          have hKk_le : ((K - k : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.sub_le K k)
          have hfac : 0 ≤ η * (n : ℝ) ^ (1 - c) := by positivity
          have h3 : ((K - k : ℕ) : ℝ) * (η * (n : ℝ) ^ (1 - c)) ≤ (K : ℝ) * (η * (n : ℝ) ^ (1 - c)) :=
            mul_le_mul_of_nonneg_right hKk_le hfac
          linarith
        refine ⟨hB0_le, C, hC_sub, hC_union, ?_⟩
        intro i j hij hjik
        have hsub : B j \ Atot q ⊆ (B j).filter (fun v => ∀ u ∈ C i, ¬ G.Adj u v) := by
          intro x hx
          rw [Finset.mem_filter]
          exact ⟨(Finset.mem_sdiff.mp hx).1, fun u hu => hC_anti i j hij hjik u hu x hx⟩
        have hle : ((B j \ Atot q).card : ℝ) ≤
            (((B j).filter (fun v => ∀ u ∈ C i, ¬ G.Adj u v)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
        have h1 := hBj_sdiff j
        simp only [Nat.add_sub_cancel]
        linarith

/-- Helper: product of `kVal r u` for `u` in `l .. l + d`. -/
private def kProd (r l d : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (d + 1), kVal r (l + i)

private lemma kProd_zero (r l : ℕ) : kProd r l 0 = kVal r l := by
  simp [kProd]

private lemma kProd_succ (r l d : ℕ) : kProd r l (d + 1) = kProd r l d * kVal r (l + d + 1) := by
  rw [kProd, kProd, Finset.prod_range_succ]
  simp [add_assoc]

private lemma kProd_ge_last {r l d : ℕ} (hr : 2 ≤ r) (hl : 1 ≤ l) :
    kVal r (l + d) ≤ kProd r l d := by
  cases d with
  | zero => simp [kProd]
  | succ d =>
    rw [kProd_succ]
    have hpos : 1 ≤ kProd r l d := by
      simp only [kProd]
      apply Finset.one_le_prod'
      intro i _
      exact kVal_pos hr (by omega)
    have : 1 * kVal r (l + d + 1) ≤ kProd r l d * kVal r (l + d + 1) :=
      Nat.mul_le_mul_right _ hpos
    simpa [add_assoc] using this

private lemma kProd_le_pow {r l d : ℕ} (hr : 1 ≤ r) : kProd r l d ≤ r ^ ((d + 1) * (l + d)) := by
  have h1 : kProd r l d ≤ ∏ _i ∈ Finset.range (d + 1), r ^ (l + d) := by
    simp only [kProd]
    apply Finset.prod_le_prod'
    intro i hi
    rw [Finset.mem_range] at hi
    calc kVal r (l + i) ≤ r ^ (l + i) := Nat.sub_le _ _
      _ ≤ r ^ (l + d) := Nat.pow_le_pow_right hr (by omega)
  rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm] at h1
  exact h1

/-- Lemma 3.3 (`getpath`, common-apex case): given two disjoint-except-apex levellings with
`H₁ \ {a}` anticomplete to `V(ℒ₂) \ {a}` and linear bases, produces an induced cycle of length
`l + s + t`. -/
private lemma getpath_common_apex {V : Type*} [Fintype V] (G : SimpleGraph V)
    {m : ℕ} (hm : 2 ≤ m) {η d : ℝ} (hη : 0 < η) (_hd : 0 < d)
    (hsp : IsSparse G η)
    (hcoh : IsCoherent G (η * (Fintype.card V : ℝ) ^ (1 - 1 / (m : ℝ))) (η * Fintype.card V))
    (hn2 : 2 ≤ Fintype.card V)
    {l s t : ℕ} (hl : 1 ≤ l) (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hηd : ((m + 2 : ℝ) ^ ((t + 1) * (l + t))) * η < d)
    (ℒ₁ : Levelling G s) (ℒ₂ : Levelling G t)
    (hapex : ℒ₁.apex = ℒ₂.apex)
    (hdisj_verts : ∀ x ∈ ℒ₁.verts, x ∈ ℒ₂.verts → x = ℒ₁.apex)
    (hanti_H1 : ∀ x ∈ ℒ₁.heart, x ≠ ℒ₁.apex → ∀ y ∈ ℒ₂.verts, y ≠ ℒ₂.apex → ¬ G.Adj x y)
    (hB1 : d * Fintype.card V ≤ (ℒ₁.base).card)
    (hB2 : d * Fintype.card V ≤ (ℒ₂.base).card) :
    HasInducedCycle G (l + s + t) := by
  let r : ℕ := m + 2
  let n : ℕ := Fintype.card V
  let c : ℝ := 1 / (m : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  let K₀ := kVal r (l + t)
  have hK₀_pos : 0 < K₀ := kVal_pos (by omega) (by omega)
  let d₀ : ℝ := ((m + 2 : ℝ) ^ (2 * (l + t))) * η
  have hd₀_pos : 0 < d₀ := by positivity
  -- Key numerical bound: K₀ * (d₀ + η) ≤ d
  have hK₀_bound : (K₀ : ℝ) * (d₀ + η) < d := by
    have h1 : (K₀ : ℝ) * ((m + 2 : ℝ) ^ (2 * (l + t)) + 1) ≤ (m + 2 : ℝ) ^ (3 * (l + t)) := by
      have hK_le : (K₀ : ℝ) ≤ (m + 2 : ℝ) ^ (l + t) - 1 := by
        have hpow : (1 : ℕ) ≤ r ^ (l + t) := Nat.one_le_pow (l + t) r (by omega)
        have hcast : ((r ^ (l + t) - 1 : ℕ) : ℝ) = ((r ^ (l + t) : ℕ) : ℝ) - ((1 : ℕ) : ℝ) :=
          Nat.cast_sub hpow
        have hcast' : (K₀ : ℝ) = ((r ^ (l + t) : ℕ) : ℝ) - 1 := by
          simpa [K₀, kVal] using hcast
        rw [hcast']; push_cast [r]; rfl
      have hpow_ge : (1 : ℝ) ≤ (m + 2 : ℝ) ^ (l + t) := one_le_pow₀ (by linarith)
      have hpow_2 : (m + 2 : ℝ) ^ (2 * (l + t)) = ((m + 2 : ℝ) ^ (l + t)) ^ 2 := by
        rw [← pow_mul, mul_comm]
      have hpow_3 : (m + 2 : ℝ) ^ (3 * (l + t)) = ((m + 2 : ℝ) ^ (l + t)) ^ 3 := by
        rw [← pow_mul, mul_comm]
      rw [hpow_2, hpow_3]
      nlinarith [sq_nonneg ((m + 2 : ℝ) ^ (l + t))]
    have h2 : (m + 2 : ℝ) ^ (3 * (l + t)) ≤ (m + 2 : ℝ) ^ ((t + 1) * (l + t)) :=
      pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right (l + t) (by omega))
    have h3 : (K₀ : ℝ) * (d₀ + η) = (K₀ : ℝ) * ((m + 2 : ℝ) ^ (2 * (l + t)) + 1) * η := by
      dsimp [d₀]; ring
    rw [h3]
    have := mul_le_mul_of_nonneg_right (h1.trans h2) hη.le
    linarith
  -- Step 1: inductively carve pairwise disjoint D 0, ..., D (K₀ - 1) ⊆ ℒ₁.base covered by nested Z 0 ⊆ ... ⊆ Z (K₀ - 1) ⊆ L_{s-1}
  let penult : Finset V := ℒ₁.L ⟨s - 1, by omega⟩
  have hpenult_cov : ∀ w ∈ ℒ₁.base, ∃ u ∈ penult, G.Adj u w := by
    intro w hw
    have hcov := ℒ₁.covers ⟨s - 1, by omega⟩ w
    have hsucc : (⟨s - 1, by omega⟩ : Fin s).succ = Fin.last s := Fin.ext (by simp; omega)
    rw [hsucc] at hcov
    exact hcov hw
  have hbuild_D : ∀ k ≤ K₀, ∃ (Z : Fin k → Finset V) (D : Fin k → Finset V),
      (∀ i, Z i ⊆ penult) ∧
      (∀ i j : Fin k, i.1 ≤ j.1 → Z i ⊆ Z j) ∧
      (∀ i, D i ⊆ ℒ₁.base) ∧
      (Pairwise fun i j => Disjoint (D i) (D j)) ∧
      (∀ i, d₀ * n ≤ (D i).card ∧ ((D i).card : ℝ) < (d₀ + η) * n) ∧
      (∀ i, ∀ w ∈ D i, ∃ u ∈ Z i, G.Adj u w) ∧
      (∀ i j : Fin k, i.1 < j.1 → ∀ u ∈ Z i, ∀ w ∈ D j, ¬ G.Adj u w) ∧
      (∀ i, ∀ u ∈ Z i, ∀ w ∈ ℒ₁.base \ Finset.univ.biUnion D, ¬ G.Adj u w) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      obtain ⟨Z, D, hZp, hZmono, hDb, hDdisj, hDcard, hDcov, hDanti, hDout⟩ := ih (by omega)
      let Dunion : Finset V := Finset.univ.biUnion D
      let W : Finset V := ℒ₁.base \ Dunion
      let Zprev : Finset V := if hk0 : 0 < k then Z ⟨k - 1, by omega⟩ else ∅
      have hZprev_sub : Zprev ⊆ penult := by
        dsimp [Zprev]; split_ifs
        · exact hZp _
        · exact Finset.empty_subset _
      have hZprev_anti : ∀ u ∈ Zprev, ∀ w ∈ W, ¬ G.Adj u w := by
        intro u hu w hw
        dsimp [Zprev] at hu
        split_ifs at hu with hk0
        · exact hDout ⟨k - 1, by omega⟩ u hu w hw
        · exact (Finset.notMem_empty u hu).elim
      have hW_size : d₀ * n ≤ (W.card : ℝ) := by
        have hDunion_le : (Dunion.card : ℝ) ≤ (k : ℝ) * ((d₀ + η) * n) := by
          have h1 : Dunion.card ≤ ∑ i : Fin k, (D i).card := Finset.card_biUnion_le
          have h1R : (Dunion.card : ℝ) ≤ ∑ i : Fin k, ((D i).card : ℝ) := by exact_mod_cast h1
          calc (Dunion.card : ℝ) ≤ ∑ i : Fin k, ((D i).card : ℝ) := h1R
            _ ≤ ∑ _i : Fin k, ((d₀ + η) * n) :=
                Finset.sum_le_sum (fun i _ => le_of_lt (hDcard i).2)
            _ = (k : ℝ) * ((d₀ + η) * n) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hDunion_sub : Dunion ⊆ ℒ₁.base := by
          intro x hx
          rw [Finset.mem_biUnion] at hx
          rcases hx with ⟨i, _, hxi⟩
          exact hDb i hxi
        have hW_eq : W.card + Dunion.card = (ℒ₁.base).card :=
          Finset.card_sdiff_add_card_eq_card hDunion_sub
        have hW_eqR : (W.card : ℝ) + (Dunion.card : ℝ) = ((ℒ₁.base).card : ℝ) := by
          exact_mod_cast hW_eq
        have hk_le : (k : ℝ) + 1 ≤ (K₀ : ℝ) := by exact_mod_cast hk
        have hfac : 0 < (d₀ + η) * n := by positivity
        have hstep : (k : ℝ) * ((d₀ + η) * n) + d₀ * n ≤ (K₀ : ℝ) * ((d₀ + η) * n) := by
          nlinarith [mul_pos hη hn_pos]
        have hK0n : (K₀ : ℝ) * ((d₀ + η) * n) < d * n := by
          have := mul_lt_mul_of_pos_right hK₀_bound hn_pos
          linarith
        linarith
      have hW_cov : W.filter (fun w => ∃ u ∈ penult \ Zprev, G.Adj u w) = W := by
        rw [Finset.filter_eq_self]
        intro w hw
        obtain ⟨u, hup, huw⟩ := hpenult_cov w (Finset.mem_sdiff.mp hw).1
        refine ⟨u, Finset.mem_sdiff.mpr ⟨hup, fun huz => hZprev_anti u huz w hw huw⟩, huw⟩
      obtain ⟨U', hU'sub, hU'ge, hU'lt⟩ := exists_minimal_cover hsp (penult \ Zprev) W
        (mul_pos hd₀_pos hn_pos) (by rw [hW_cov]; exact hW_size)
      let Dnew : Finset V := W.filter (fun w => ∃ u ∈ U', G.Adj u w)
      let Znew : Finset V := Zprev ∪ U'
      let Z' : Fin (k + 1) → Finset V := Fin.snoc Z Znew
      let D' : Fin (k + 1) → Finset V := Fin.snoc D Dnew
      have hZ'_cast : ∀ i : Fin k, Z' i.castSucc = Z i := fun i => by simp [Z']
      have hZ'_last : Z' (Fin.last k) = Znew := by simp [Z']
      have hD'_cast : ∀ i : Fin k, D' i.castSucc = D i := fun i => by simp [D']
      have hD'_last : D' (Fin.last k) = Dnew := by simp [D']
      have hZ_sub_Zprev : ∀ i : Fin k, Z i ⊆ Zprev := by
        intro i
        have hi := i.2
        have hk0 : 0 < k := by omega
        simp only [Zprev, dif_pos hk0]
        exact hZmono i ⟨k - 1, by omega⟩ (by dsimp; omega)
      have hDnew_disj : ∀ i : Fin k, Disjoint (D i) Dnew := by
        intro i
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        have hwW : w ∈ W := (Finset.mem_filter.mp hw2).1
        exact (Finset.mem_sdiff.mp hwW).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hw1⟩)
      have hDunion'_eq : Finset.univ.biUnion D' = Dunion ∪ Dnew := by
        ext w
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Dunion]
        constructor
        · rintro ⟨i, hwi⟩
          refine Fin.lastCases ?_ (fun i' => ?_) i hwi
          · intro h; rw [hD'_last] at h; exact Or.inr h
          · intro h; rw [hD'_cast] at h; exact Or.inl ⟨i', h⟩
        · rintro (⟨i', h⟩ | h)
          · exact ⟨i'.castSucc, by rw [hD'_cast]; exact h⟩
          · exact ⟨Fin.last k, by rw [hD'_last]; exact h⟩
      refine ⟨Z', D', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · rw [hZ'_last]
          exact Finset.union_subset hZprev_sub (hU'sub.trans Finset.sdiff_subset)
        · rw [hZ'_cast]; exact hZp i'
      · intro i j hij
        refine Fin.lastCases ?_ (fun i' => ?_) i hij <;> refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _; exact Subset.refl _
        · intro h; exfalso; simp at h; omega
        · intro _; rw [hZ'_cast, hZ'_last]; exact (hZ_sub_Zprev i').trans Finset.subset_union_left
        · intro h; rw [hZ'_cast, hZ'_cast]; exact hZmono i' j' h
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · rw [hD'_last]; exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
        · rw [hD'_cast]; exact hDb i'
      · intro i j hne
        refine Fin.lastCases ?_ (fun i' => ?_) i hne <;> refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro h; exact (h rfl).elim
        · intro _; rw [hD'_last, hD'_cast]; exact (hDnew_disj j').symm
        · intro _; rw [hD'_cast, hD'_last]; exact hDnew_disj i'
        · intro h; rw [hD'_cast, hD'_cast]
          exact hDdisj (fun heq => h (congrArg Fin.castSucc heq))
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · rw [hD'_last]
          exact ⟨hU'ge, by linarith⟩
        · rw [hD'_cast]; exact hDcard i'
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · rw [hD'_last, hZ'_last]
          intro w hw
          obtain ⟨u, huU', huw⟩ := (Finset.mem_filter.mp hw).2
          exact ⟨u, Finset.mem_union_right _ huU', huw⟩
        · rw [hD'_cast, hZ'_cast]; exact hDcov i'
      · intro i j hij
        refine Fin.lastCases ?_ (fun i' => ?_) i hij <;> refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro h; exfalso; simp at h
        · intro h; exfalso; simp at h; omega
        · intro _ u hu w hw
          rw [hZ'_cast] at hu
          rw [hD'_last] at hw
          exact hDout i' u hu w (Finset.mem_filter.mp hw).1
        · intro h
          rw [hZ'_cast, hD'_cast]
          exact hDanti i' j' h
      · intro i u hu w hw
        rw [hDunion'_eq] at hw
        have hwW : w ∈ W := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1,
          fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ h)⟩
        have hwNotNew : w ∉ Dnew := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ h)
        refine Fin.lastCases ?_ (fun i' => ?_) i hu
        · intro hu'
          rw [hZ'_last] at hu'
          rcases Finset.mem_union.mp hu' with huz | huU'
          · exact hZprev_anti u huz w hwW
          · intro hadj
            exact hwNotNew (Finset.mem_filter.mpr ⟨hwW, u, huU', hadj⟩)
        · intro hu'
          rw [hZ'_cast] at hu'
          exact hDout i' u hu' w hwW
  obtain ⟨Zraw, Draw, hZp, _, hDb, hDdisj, hDcard, hDcov, hDanti, _⟩ := hbuild_D K₀ le_rfl
  -- Reverse indexing: Drev j = Draw (K₀ - 1 - j), Zrev j = Zraw (K₀ - 1 - j)
  let Drev : Fin K₀ → Finset V := fun j => Draw ⟨K₀ - 1 - j.1, by omega⟩
  let Zrev : Fin K₀ → Finset V := fun j => Zraw ⟨K₀ - 1 - j.1, by omega⟩
  have hDrev_disj : Pairwise fun j₁ j₂ : Fin K₀ => Disjoint (Drev j₁) (Drev j₂) := by
    intro j₁ j₂ hne
    apply hDdisj
    intro heq
    have hv : K₀ - 1 - j₁.1 = K₀ - 1 - j₂.1 := congrArg Fin.val heq
    exact hne (Fin.ext (by omega))
  have hZrev_anti : ∀ j₁ j₂ : Fin K₀, j₁.1 < j₂.1 → ∀ u ∈ Zrev j₂, ∀ w ∈ Drev j₁, ¬ G.Adj u w := by
    intro j₁ j₂ hlt u hu w hw
    exact hDanti ⟨K₀ - 1 - j₂.1, by omega⟩ ⟨K₀ - 1 - j₁.1, by omega⟩ (by dsimp; omega) u hu w hw
  -- Step 2: h-good sub-levellings of ℒ₂
  let IsGood (h : ℕ) : Prop :=
    ∃ (hh : h ≤ t) (Q : Fin (t + 1) → Finset V),
      Q 0 = {ℒ₂.apex} ∧
      (∀ i, Q i ⊆ ℒ₂.L i) ∧
      (∀ i : Fin t, ∀ v ∈ Q i.succ, ∃ u ∈ Q i.castSucc, G.Adj u v) ∧
      (kProd r l (t - h) : ℝ) * η * (n : ℝ) ^ (1 - c) < ((Q (Fin.last t)).card : ℝ) ∧
      ∃ (g : ℕ) (hg : g + kVal r (l + t - h) ≤ K₀),
        ∃ F : Fin (kVal r (l + t - h)) → Finset V,
          (∀ j, F j ⊆ Drev ⟨g + j.1, by have := j.2; omega⟩) ∧
          (∀ j, ((m + 2 : ℝ) ^ (2 * (l + t - h))) * η * n ≤ (F j).card) ∧
          (∀ (i : Fin (t + 1)), i.1 < h → ∀ u ∈ Q i, ∀ j, ∀ v ∈ F j, ¬ G.Adj u v)
  have hgood0 : IsGood 0 := by
    refine ⟨Nat.zero_le t, ℒ₂.L, ℒ₂.L_zero, fun _ => Subset.refl _, ℒ₂.covers, ?_,
      0, by simp [K₀], Drev, fun j => by simp [Drev], ?_, fun i hi => by omega⟩
    · have hkp : (kProd r l t : ℝ) ≤ (m + 2 : ℝ) ^ ((t + 1) * (l + t)) := by
        have h1 : kProd r l t ≤ r ^ ((t + 1) * (l + t)) := kProd_le_pow (by omega)
        exact_mod_cast h1
      have hnp : (n : ℝ) ^ (1 - c) ≤ (n : ℝ) := by
        have hc0 : 0 ≤ c := by positivity
        calc (n : ℝ) ^ (1 - c) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
          _ = n := Real.rpow_one _
      have h1 : (kProd r l t : ℝ) * η < d := by
        have := mul_le_mul_of_nonneg_right hkp hη.le
        linarith
      have h2 : (kProd r l t : ℝ) * η * (n : ℝ) ^ (1 - c) ≤ (kProd r l t : ℝ) * η * n :=
        mul_le_mul_of_nonneg_left hnp (by positivity)
      have h3 : (kProd r l t : ℝ) * η * n < d * n := mul_lt_mul_of_pos_right h1 hn_pos
      have hB2' : d * n ≤ ((ℒ₂.L (Fin.last t)).card : ℝ) := hB2
      simp only [Nat.sub_zero]
      linarith
    · intro j
      have h1 := (hDcard ⟨K₀ - 1 - j.1, by omega⟩).1
      simpa [Drev, d₀] using h1
  -- Pick maximum h ≤ t with IsGood h (use obtain so h is opaque and never unfolded!)
  have hex_max_h : ∃ h, IsGood h ∧ ∀ h' ≤ t, IsGood h' → h' ≤ h := by
    let goodSet : Finset ℕ := (Finset.range (t + 1)).filter IsGood
    have hgoodSet_ne : goodSet.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgood0⟩⟩
    exact ⟨goodSet.max' hgoodSet_ne,
      (Finset.mem_filter.mp (Finset.max'_mem goodSet hgoodSet_ne)).2,
      fun h' hh' hg' => Finset.le_max' goodSet h'
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hg'⟩)⟩
  obtain ⟨h, hh_good, hh_max⟩ := hex_max_h
  obtain ⟨hh_le, Q, hQ0, hQsub, hQcov, hQt_big, g, hg_le, F, hFsub, hFsize, hFanti⟩ := hh_good
  let l' := l + t - h
  have hl'1 : 1 ≤ l' := by omega
  let K' := kVal r l'
  have hg_le' : g + K' ≤ K₀ := hg_le
  -- Apply findpath to B₀ = Q h and B = F
  have hdisj0F : ∀ j : Fin K', Disjoint (Q ⟨h, by omega⟩) (F j) := by
    intro j
    rw [Finset.disjoint_left]
    intro x hxQ hxF
    have hx2 : x ∈ ℒ₂.verts := Finset.mem_biUnion.mpr ⟨⟨h, by omega⟩, Finset.mem_univ _, hQsub _ hxQ⟩
    have hxbase : x ∈ ℒ₁.base := hDb _ (hFsub j hxF)
    have hx1 : x ∈ ℒ₁.verts := Finset.mem_biUnion.mpr ⟨Fin.last s, Finset.mem_univ _, hxbase⟩
    have hxa : x = ℒ₁.apex := hdisj_verts x hx1 hx2
    have hxa0 : x ∈ ℒ₁.L 0 := by rw [ℒ₁.L_zero, Finset.mem_singleton]; exact hxa
    exact Finset.disjoint_left.mp (ℒ₁.disj (show (0 : Fin (s + 1)) ≠ Fin.last s by
      intro heq; have := congrArg Fin.val heq; simp at this; omega)) hxa0 hxbase
  have hdisjF : Pairwise fun j₁ j₂ : Fin K' => Disjoint (F j₁) (F j₂) := by
    intro j₁ j₂ hne
    have hj1 : g + j₁.1 < K₀ := by have := j₁.2; omega
    have hj2 : g + j₂.1 < K₀ := by have := j₂.2; omega
    have hdisj_rev : Disjoint (Drev ⟨g + j₁.1, hj1⟩) (Drev ⟨g + j₂.1, hj2⟩) := by
      apply hDrev_disj
      intro heq
      have hv : g + j₁.1 = g + j₂.1 := congrArg Fin.val heq
      exact hne (Fin.ext (by omega))
    exact hdisj_rev.mono (hFsub j₁) (hFsub j₂)
  rcases findpath G hm hη hsp hcoh hn2 l' hl'1 (Q ⟨h, by omega⟩) F hdisj0F hdisjF hFsize with
      ⟨p, ts, hts_mono, hp0, hpmem, hpadj⟩ | ⟨hQh_le, C, hCsub, hCunion, hCanti⟩
  · -- Outcome 1: construct an induced cycle of length l + s + t!
    -- First, h ≥ 1 because p 0 ∈ Q h is adjacent to p 1 ∈ F (ts 0) ⊆ ℒ₁.base, whereas ℒ₁.apex is anticomplete to ℒ₁.base (s ≥ 2)
    have hh_pos : 1 ≤ h := by
      by_contra h0
      have h0' : h = 0 := by omega
      have hp0_a : p 0 = ℒ₁.apex := by
        have h1 : p 0 ∈ Q 0 := by convert hp0 using 2; exact Fin.ext h0'.symm
        rw [hQ0, Finset.mem_singleton] at h1
        exact h1.trans hapex.symm
      have hp0_L0 : p 0 ∈ ℒ₁.L 0 := by rw [ℒ₁.L_zero, Finset.mem_singleton]; exact hp0_a
      have hp1_base : p ⟨1, by omega⟩ ∈ ℒ₁.base := by
        have h1 := hpmem ⟨0, by omega⟩
        have hsucc : (⟨0, by omega⟩ : Fin l').succ = ⟨1, by omega⟩ := Fin.ext rfl
        rw [hsucc] at h1
        exact hDb _ (hFsub _ h1)
      have hadj01 : G.Adj (p 0) (p ⟨1, by omega⟩) := (hpadj 0 ⟨1, by omega⟩).mpr (Or.inl rfl)
      exact ℒ₁.anti 0 (Fin.last s) (by simp; omega) (p 0) hp0_L0 (p ⟨1, by omega⟩) hp1_base hadj01
    -- Build Levelling from Q to extract vertical path q : Fin (h + 1) → V from apex to p 0
    let ℒQ : Levelling G t :=
      { L := Q
        apex := ℒ₂.apex
        L_zero := hQ0
        disj := fun i j hij => (ℒ₂.disj hij).mono (hQsub i) (hQsub j)
        covers := hQcov
        anti := fun i j hij u hu v hv => ℒ₂.anti i j hij u (hQsub i hu) v (hQsub j hv) }
    obtain ⟨qpath, hq0, hqlast, hqmem, hqadj⟩ := ℒQ.vertical_path h hh_le (p 0) hp0
    -- Pick v ∈ Zrev (g + ts (last)) ⊆ penult adjacent to p (Fin.last l')
    have hts_lt_K₀ : ∀ u : Fin l', g + (ts u).1 < K₀ := fun u => by
      have h1 : (ts u).1 < K' := (ts u).2
      omega
    let last_i : Fin l' := ⟨l' - 1, by omega⟩
    have hplast_succ : last_i.succ = Fin.last l' := Fin.ext (by simp [last_i]; omega)
    have hplast_Drev : p (Fin.last l') ∈ Drev ⟨g + (ts last_i).1, hts_lt_K₀ last_i⟩ := by
      have h1 := hpmem last_i
      rw [hplast_succ] at h1
      exact hFsub (ts last_i) h1
    obtain ⟨v, hvZ, hplast_v⟩ := hDcov ⟨K₀ - 1 - (g + (ts last_i).1), by
      have := hts_lt_K₀ last_i; omega⟩
      (p (Fin.last l')) hplast_Drev
    have hv_penult : v ∈ ℒ₁.L ⟨s - 1, by omega⟩ := hZp _ hvZ
    obtain ⟨rpath, hr0, hrlast, hrmem, hradj⟩ := ℒ₁.vertical_path (s - 1) (by omega) v hv_penult
    -- Glue qpath (0..h), p (1..l'), rpath reversed (s-1..1) into cyc : Fin (l + s + t) → V
    let N := l + s + t
    have hN_eq : h + l' + s = N := by dsimp [l', N]; omega
    let cyc : Fin N → V := fun i =>
      if h1 : i.1 ≤ h then qpath ⟨i.1, by omega⟩
      else if h2 : i.1 ≤ h + l' then p ⟨i.1 - h, by omega⟩
      else rpath ⟨N - i.1, by omega⟩
    -- Helper: membership of each region
    have hcyc_reg0 : cyc ⟨0, by omega⟩ = ℒ₁.apex := by
      simp only [cyc, Nat.zero_le, ↓reduceDIte]
      exact hq0.trans hapex.symm
    have hcyc_in_Q : ∀ i : Fin N, (hi : i.1 ≤ h) → cyc i ∈ Q ⟨i.1, by omega⟩ := by
      intro i hi
      simp only [cyc, dif_pos hi]
      exact hqmem ⟨i.1, by omega⟩
    have hcyc_in_L2 : ∀ i : Fin N, (hi : i.1 ≤ h) → cyc i ∈ ℒ₂.L ⟨i.1, by omega⟩ :=
      fun i hi => hQsub _ (hcyc_in_Q i hi)
    have hcyc_in_F : ∀ i : Fin N, (h1 : h < i.1) → (h2 : i.1 ≤ h + l') →
        cyc i ∈ F (ts ⟨i.1 - h - 1, by omega⟩) := by
      intro i h1 h2
      simp only [cyc, dif_neg (by omega : ¬ i.1 ≤ h), dif_pos h2]
      have hsucc : (⟨i.1 - h - 1, by omega⟩ : Fin l').succ = ⟨i.1 - h, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [← hsucc]
      exact hpmem ⟨i.1 - h - 1, by omega⟩
    have hcyc_in_base : ∀ i : Fin N, h < i.1 → i.1 ≤ h + l' → cyc i ∈ ℒ₁.base :=
      fun i h1 h2 => hDb _ (hFsub _ (hcyc_in_F i h1 h2))
    have hcyc_in_L1 : ∀ i : Fin N, (h2 : h + l' < i.1) → cyc i ∈ ℒ₁.L ⟨N - i.1, by omega⟩ := by
      intro i h2
      simp only [cyc, dif_neg (by omega : ¬ i.1 ≤ h), dif_neg (by omega : ¬ i.1 ≤ h + l')]
      exact hrmem ⟨N - i.1, by omega⟩
    have hcyc_in_H1 : ∀ i : Fin N, h + l' < i.1 → cyc i ∈ ℒ₁.heart ∧ cyc i ≠ ℒ₁.apex := by
      intro i h2
      have hm1 := hcyc_in_L1 i h2
      have hlt_s : N - i.1 < s := by omega
      have hpos_r : 0 < N - i.1 := by omega
      refine ⟨Finset.mem_biUnion.mpr ⟨⟨N - i.1, hlt_s⟩, Finset.mem_univ _, hm1⟩, fun heq => ?_⟩
      have h0 : cyc i ∈ ℒ₁.L 0 := by rw [ℒ₁.L_zero, Finset.mem_singleton]; exact heq
      exact Finset.disjoint_left.mp (ℒ₁.disj (show (0 : Fin (s + 1)) ≠ ⟨N - i.1, by omega⟩ by
        intro h; have := congrArg Fin.val h; simp at this; omega)) h0 hm1
    have hcyc_in_V2_ne : ∀ i : Fin N, 0 < i.1 → i.1 ≤ h → cyc i ∈ ℒ₂.verts ∧ cyc i ≠ ℒ₂.apex := by
      intro i hpos hi
      have hm2 := hcyc_in_L2 i hi
      refine ⟨Finset.mem_biUnion.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, hm2⟩, fun heq => ?_⟩
      have h0 : cyc i ∈ ℒ₂.L 0 := by rw [ℒ₂.L_zero, Finset.mem_singleton]; exact heq
      exact Finset.disjoint_left.mp (ℒ₂.disj (show (0 : Fin (t + 1)) ≠ ⟨i.1, by omega⟩ by
        intro h; have := congrArg Fin.val h; simp at this; omega)) h0 hm2
    -- Prove cyc is injective
    have hcyc_inj : Function.Injective cyc := by
      suffices hlt : ∀ i j : Fin N, i.1 < j.1 → cyc i ≠ cyc j by
        intro i j hij
        rcases lt_trichotomy i.1 j.1 with h1 | h1 | h1
        · exact (hlt i j h1 hij).elim
        · exact Fin.ext h1
        · exact (hlt j i h1 hij.symm).elim
      intro i j hij heq
      by_cases hi1 : i.1 ≤ h
      · by_cases hj1 : j.1 ≤ h
        · exact Finset.disjoint_left.mp (ℒ₂.disj (show (⟨i.1, by omega⟩ : Fin (t + 1)) ≠ ⟨j.1, by omega⟩ by
            intro h; have := congrArg Fin.val h; simp at this; omega))
            (hcyc_in_L2 i hi1) (heq ▸ hcyc_in_L2 j hj1)
        · by_cases hj2 : j.1 ≤ h + l'
          · have hi2 : cyc i ∈ ℒ₂.verts := Finset.mem_biUnion.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, hcyc_in_L2 i hi1⟩
            have hj_base : cyc j ∈ ℒ₁.base := hcyc_in_base j (by omega) hj2
            have hj1v : cyc j ∈ ℒ₁.verts := Finset.mem_biUnion.mpr ⟨Fin.last s, Finset.mem_univ _, hj_base⟩
            have hxa : cyc j = ℒ₁.apex := hdisj_verts (cyc j) hj1v (heq ▸ hi2)
            have h0 : cyc j ∈ ℒ₁.L 0 := by rw [ℒ₁.L_zero, Finset.mem_singleton]; exact hxa
            exact Finset.disjoint_left.mp (ℒ₁.disj (show (0 : Fin (s + 1)) ≠ Fin.last s by
              intro h; have := congrArg Fin.val h; simp at this; omega)) h0 hj_base
          · have hi2 : cyc i ∈ ℒ₂.verts := Finset.mem_biUnion.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, hcyc_in_L2 i hi1⟩
            have hj1v : cyc j ∈ ℒ₁.verts := Finset.mem_biUnion.mpr ⟨⟨N - j.1, by omega⟩, Finset.mem_univ _, hcyc_in_L1 j (by omega)⟩
            have hxa : cyc j = ℒ₁.apex := hdisj_verts (cyc j) hj1v (heq ▸ hi2)
            exact (hcyc_in_H1 j (by omega)).2 hxa
      · by_cases hi2 : i.1 ≤ h + l'
        · by_cases hj2 : j.1 ≤ h + l'
          · have hF1 := hcyc_in_F i (by omega) hi2
            have hF2 := hcyc_in_F j (by omega) hj2
            have hne_ts : ts ⟨i.1 - h - 1, by omega⟩ ≠ ts ⟨j.1 - h - 1, by omega⟩ :=
              ne_of_lt (hts_mono (show (⟨i.1 - h - 1, by omega⟩ : Fin l') < ⟨j.1 - h - 1, by omega⟩ by
                show i.1 - h - 1 < j.1 - h - 1; omega))
            exact Finset.disjoint_left.mp (hdisjF hne_ts) hF1 (heq ▸ hF2)
          · have hi_base : cyc i ∈ ℒ₁.base := hcyc_in_base i (by omega) hi2
            have hj_L1 := hcyc_in_L1 j (by omega)
            exact Finset.disjoint_left.mp (ℒ₁.disj (show Fin.last s ≠ (⟨N - j.1, by omega⟩ : Fin (s + 1)) by
              intro h; have := congrArg Fin.val h; simp at this; omega)) hi_base (heq ▸ hj_L1)
        · have hi_L1 := hcyc_in_L1 i (by omega)
          have hj_L1 := hcyc_in_L1 j (by omega)
          exact Finset.disjoint_left.mp (ℒ₁.disj (show (⟨N - i.1, by omega⟩ : Fin (s + 1)) ≠ ⟨N - j.1, by omega⟩ by
            intro h; have := congrArg Fin.val h; simp at this; omega)) hi_L1 (heq ▸ hj_L1)
    -- Prove exact cycle adjacency for i.1 < j.1 (then deduce for all i, j by symmetry)
    have hcyc_adj_lt : ∀ i j : Fin N, i.1 < j.1 →
        (G.Adj (cyc i) (cyc j) ↔ (i.1 + 1 = j.1 ∨ (i.1 = 0 ∧ j.1 = N - 1))) := by
      intro i j hij
      by_cases hi1 : i.1 ≤ h
      · by_cases hj1 : j.1 ≤ h
        · -- Both in Q (0..h)
          have hnotwrap : ¬ (i.1 = 0 ∧ j.1 = N - 1) := by omega
          simp only [hnotwrap, or_false]
          by_cases hconsec : i.1 + 1 = j.1
          · simp only [hconsec, iff_true]
            simp only [cyc, dif_pos hi1, dif_pos hj1]
            have h1 := hqadj ⟨i.1, by omega⟩
            convert h1 using 2 <;> exact Fin.ext (by simp [hconsec])
          · simp only [hconsec, iff_false]
            exact ℒ₂.anti ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (by simp; omega)
              (cyc i) (hcyc_in_L2 i hi1) (cyc j) (hcyc_in_L2 j hj1)
        · by_cases hj2 : j.1 ≤ h + l'
          · -- i ∈ Q (0..h), j ∈ p (h+1..h+l')
            have hnotwrap : ¬ (i.1 = 0 ∧ j.1 = N - 1) := by omega
            simp only [hnotwrap, or_false]
            by_cases hih : i.1 = h
            · -- cyc i = p 0, cyc j = p (j - h)
              have hci : cyc i = p 0 := by
                simp only [cyc, dif_pos hi1]
                have heq : (⟨i.1, by omega⟩ : Fin (h + 1)) = Fin.last h := Fin.ext (by simp [hih])
                rw [heq, hqlast]
              have hcj : cyc j = p ⟨j.1 - h, by omega⟩ := by
                simp only [cyc, dif_neg hj1, dif_pos hj2]
              rw [hci, hcj, hpadj 0 ⟨j.1 - h, by omega⟩]
              simp only [Fin.val_zero]
              omega
            · -- i < h: Q i is anticomplete to F (ts _)
              have hno : ¬ G.Adj (cyc i) (cyc j) :=
                hFanti ⟨i.1, by omega⟩ (by simp; omega) (cyc i) (hcyc_in_Q i hi1)
                  (ts ⟨j.1 - h - 1, by omega⟩) (cyc j) (hcyc_in_F j (by omega) hj2)
              simp only [hno, false_iff]
              omega
          · -- i ∈ Q (0..h), j ∈ rpath (h+l'+1..N-1)
            have hnotconsec : ¬ (i.1 + 1 = j.1) := by omega
            simp only [hnotconsec, false_or]
            by_cases hi0 : i.1 = 0
            · -- cyc i = apex = rpath 0, cyc j = rpath (N - j)
              have hci : cyc i = rpath 0 := by
                have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
                rw [hi_eq, hcyc_reg0, hr0]
              by_cases hjlast : j.1 = N - 1
              · simp only [hi0, hjlast, and_self, iff_true]
                rw [hci]
                simp only [cyc, dif_neg hj1, dif_neg hj2]
                have h01 := hradj ⟨0, by omega⟩
                have heq0 : (0 : Fin (s - 1 + 1)) = (⟨0, by omega⟩ : Fin (s - 1)).castSucc := rfl
                have heq1 : (⟨N - j.1, by omega⟩ : Fin (s - 1 + 1)) = (⟨0, by omega⟩ : Fin (s - 1)).succ :=
                  Fin.ext (by simp; omega)
                rw [heq0, heq1]
                exact h01
              · simp only [hi0, hjlast, and_false, iff_false]
                have hci0 : cyc i ∈ ℒ₁.L 0 := by rw [ℒ₁.L_zero, Finset.mem_singleton, hci, hr0]
                exact ℒ₁.anti 0 ⟨N - j.1, by omega⟩ (by simp; omega)
                  (cyc i) hci0 (cyc j) (hcyc_in_L1 j (by omega))
            · -- 0 < i ≤ h: cyc i ∈ ℒ₂.verts \ {apex}, cyc j ∈ ℒ₁.heart \ {apex}, anticomplete!
              have hno : ¬ G.Adj (cyc i) (cyc j) := by
                intro hadj
                have ⟨h2v, h2ne⟩ := hcyc_in_V2_ne i (by omega) hi1
                have ⟨h1h, h1ne⟩ := hcyc_in_H1 j (by omega)
                exact hanti_H1 (cyc j) h1h h1ne (cyc i) h2v h2ne hadj.symm
              simp only [hno, hi0, false_and]
      · by_cases hi2 : i.1 ≤ h + l'
        · by_cases hj2 : j.1 ≤ h + l'
          · -- Both in p (h+1..h+l')
            have hnotwrap : ¬ (i.1 = 0 ∧ j.1 = N - 1) := by omega
            simp only [hnotwrap, or_false]
            simp only [cyc, dif_neg hi1, dif_pos hi2, dif_neg (by omega : ¬ j.1 ≤ h), dif_pos hj2]
            rw [hpadj ⟨i.1 - h, by omega⟩ ⟨j.1 - h, by omega⟩]
            simp only
            omega
          · -- i ∈ p (h+1..h+l'), j ∈ rpath (h+l'+1..N-1)
            have hnotwrap : ¬ (i.1 = 0 ∧ j.1 = N - 1) := by omega
            simp only [hnotwrap, or_false]
            by_cases hjfirst : j.1 = h + l' + 1
            · -- cyc j = rpath (s - 1) = v ∈ Zrev (g + ts last)
              have hcj : cyc j = v := by
                simp only [cyc, dif_neg (by omega : ¬ j.1 ≤ h), dif_neg hj2]
                have heq : (⟨N - j.1, by omega⟩ : Fin (s - 1 + 1)) = Fin.last (s - 1) :=
                  Fin.ext (by simp [Fin.last]; omega)
                rw [heq, hrlast]
              by_cases hilast : i.1 = h + l'
              · have hconsec : i.1 + 1 = j.1 := by omega
                simp only [hconsec, iff_true]
                have hci : cyc i = p (Fin.last l') := by
                  simp only [cyc, dif_neg hi1, dif_pos hi2]
                  congr 1; exact Fin.ext (by simp; omega)
                rw [hci, hcj]
                exact hplast_v.symm
              · have hnotconsec : ¬ (i.1 + 1 = j.1) := by omega
                simp only [hnotconsec, iff_false]
                rw [hcj]
                have hiD : cyc i ∈ Drev ⟨g + (ts ⟨i.1 - h - 1, by omega⟩).1,
                    hts_lt_K₀ ⟨i.1 - h - 1, by omega⟩⟩ :=
                  hFsub _ (hcyc_in_F i (by omega) hi2)
                have hts_lt : (ts ⟨i.1 - h - 1, by omega⟩).1 < (ts last_i).1 :=
                  hts_mono (show (⟨i.1 - h - 1, by omega⟩ : Fin l') < last_i by
                    show i.1 - h - 1 < l' - 1; omega)
                intro hadj
                exact hZrev_anti ⟨g + (ts ⟨i.1 - h - 1, by omega⟩).1,
                    hts_lt_K₀ ⟨i.1 - h - 1, by omega⟩⟩
                  ⟨g + (ts last_i).1, hts_lt_K₀ last_i⟩ (by dsimp; omega) v hvZ (cyc i) hiD hadj.symm
            · -- j > h + l' + 1, so N - j ≤ s - 2, anticomplete to ℒ₁.base = ℒ₁.L s!
              have hnotconsec : ¬ (i.1 + 1 = j.1) := by omega
              simp only [hnotconsec, iff_false]
              intro hadj
              exact ℒ₁.anti ⟨N - j.1, by omega⟩ (Fin.last s) (by simp; omega)
                (cyc j) (hcyc_in_L1 j (by omega)) (cyc i) (hcyc_in_base i (by omega) hi2) hadj.symm
        · -- Both in rpath (h+l'+1..N-1)
          have hnotwrap : ¬ (i.1 = 0 ∧ j.1 = N - 1) := by omega
          simp only [hnotwrap, or_false]
          by_cases hconsec : i.1 + 1 = j.1
          · simp only [hconsec, iff_true]
            simp only [cyc, dif_neg hi1, dif_neg hi2,
              dif_neg (by omega : ¬ j.1 ≤ h), dif_neg (by omega : ¬ j.1 ≤ h + l')]
            have h1 := hradj ⟨N - j.1, by omega⟩
            have heq1 : (⟨N - j.1, by omega⟩ : Fin (s - 1 + 1)) = (⟨N - j.1, by omega⟩ : Fin (s - 1)).castSucc := rfl
            have heq2 : (⟨N - i.1, by omega⟩ : Fin (s - 1 + 1)) = (⟨N - j.1, by omega⟩ : Fin (s - 1)).succ :=
              Fin.ext (by simp; omega)
            rw [heq1, heq2]
            exact h1.symm
          · simp only [hconsec, iff_false]
            intro hadj
            exact ℒ₁.anti ⟨N - j.1, by omega⟩ ⟨N - i.1, by omega⟩ (by simp; omega)
              (cyc j) (hcyc_in_L1 j (by omega)) (cyc i) (hcyc_in_L1 i (by omega)) hadj.symm
    refine ⟨cyc, hcyc_inj, ?_⟩
    intro i j
    rw [mod_succ_eq i, mod_succ_eq j]
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · rw [hcyc_adj_lt i j hlt]
      have hi := i.2; have hj := j.2
      split_ifs <;> omega
    · have hij : i = j := Fin.ext heq
      subst hij
      have hi := i.2
      simp only [SimpleGraph.irrefl, false_iff]
      split_ifs <;> omega
    · rw [adj_comm, hcyc_adj_lt j i hgt]
      have hi := i.2; have hj := j.2
      split_ifs <;> omega
  · -- Outcome 2: contradict maximality of h by producing an (h + 1)-good sub-levelling!
    exfalso
    -- Show h < t
    have hh_lt : h < t := by
      by_contra hge
      have hht : h = t := by omega
      have hQeq : Q ⟨h, by omega⟩ = Q (Fin.last t) := by congr 1; exact Fin.ext (by simp [hht])
      rw [hQeq] at hQh_le
      have hkeq : kProd r l (t - h) = kVal r l' := by
        have hth : t - h = 0 := by omega
        have hl'eq : l' = l := by omega
        rw [hth, hl'eq, kProd_zero]
      rw [hkeq] at hQt_big
      linarith
    let k' := kVal r (l' - 1)
    have hl'2 : 2 ≤ l' := by omega
    have hK'k'_pos : 0 < K' - k' := by
      have hgt : (m + 1) * k' < K' := by
        have h1 := kVal_succ_sub_gt hm (show 1 ≤ l' - 1 by omega)
        have h2 : l' - 1 + 1 = l' := by omega
        rw [h2] at h1
        exact h1
      have hle : k' ≤ (m + 1) * k' := Nat.le_mul_of_pos_left k' (by omega)
      omega
    -- Propagate each C i downwards through levels h, h+1, ..., t of Q
    let propStep (S : Finset V) : ℕ → Finset V :=
      Nat.rec S (fun d prev =>
        if hd' : h + d + 1 ≤ t then
          (Q ⟨h + d + 1, by omega⟩).filter (fun w => ∃ x ∈ prev, G.Adj x w)
        else ∅)
    have hprop_sub : ∀ (S : Finset V), S ⊆ Q ⟨h, by omega⟩ →
        ∀ d, (hd' : h + d ≤ t) → propStep S d ⊆ Q ⟨h + d, by omega⟩ := by
      intro S hS d
      induction d with
      | zero => intro _; exact hS
      | succ d ih =>
        intro hd'
        have hstep : propStep S (d + 1) =
            (Q ⟨h + d + 1, by omega⟩).filter (fun w => ∃ x ∈ propStep S d, G.Adj x w) := by
          change (if hd'' : h + d + 1 ≤ t then
            (Q ⟨h + d + 1, by omega⟩).filter (fun w => ∃ x ∈ propStep S d, G.Adj x w) else ∅) = _
          rw [dif_pos (by omega)]
        rw [hstep]
        have hfin : (⟨h + d + 1, by omega⟩ : Fin (t + 1)) = ⟨h + (d + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin]
        exact Finset.filter_subset _ _
    have hprop_union : ∀ d, (hd' : h + d ≤ t) →
        Q ⟨h + d, by omega⟩ ⊆ Finset.univ.biUnion (fun i : Fin (K' - k') => propStep (C i) d) := by
      intro d
      induction d with
      | zero => intro _; exact hCunion
      | succ d ih =>
        intro hd' w hw
        obtain ⟨x, hxQ, hxw⟩ := hQcov ⟨h + d, by omega⟩ w hw
        have hxU := ih (by omega) hxQ
        rw [Finset.mem_biUnion] at hxU ⊢
        rcases hxU with ⟨i, _, hxi⟩
        refine ⟨i, Finset.mem_univ _, ?_⟩
        have hstep : propStep (C i) (d + 1) =
            (Q ⟨h + d + 1, by omega⟩).filter (fun w => ∃ x ∈ propStep (C i) d, G.Adj x w) := by
          change (if hd'' : h + d + 1 ≤ t then
            (Q ⟨h + d + 1, by omega⟩).filter (fun w => ∃ x ∈ propStep (C i) d, G.Adj x w) else ∅) = _
          rw [dif_pos (by omega)]
        rw [hstep, Finset.mem_filter]
        exact ⟨hw, x, hxi, hxw⟩
    -- Pigeonhole at level t (d = t - h): pick i₀ with |propStep (C i₀) (t - h)| > kProd r l (t - (h + 1)) * η * n^(1-c)
    have hQt_sub : Q (Fin.last t) ⊆
        Finset.univ.biUnion (fun i : Fin (K' - k') => propStep (C i) (t - h)) := by
      have h1 := hprop_union (t - h) (by omega)
      convert h1 using 2
      exact Fin.ext (by simp; omega)
    have hex_i : ∃ i : Fin (K' - k'),
        (kProd r l (t - (h + 1)) : ℝ) * η * (n : ℝ) ^ (1 - c) <
          ((propStep (C i) (t - h)).card : ℝ) := by
      by_contra hno
      push Not at hno
      have hsum_le : ((Q (Fin.last t)).card : ℝ) ≤
          ((K' - k' : ℕ) : ℝ) * ((kProd r l (t - (h + 1)) : ℝ) * η * (n : ℝ) ^ (1 - c)) := by
        have h1 : (Q (Fin.last t)).card ≤ ∑ i : Fin (K' - k'), (propStep (C i) (t - h)).card :=
          (Finset.card_le_card hQt_sub).trans Finset.card_biUnion_le
        have h1R : ((Q (Fin.last t)).card : ℝ) ≤
            ∑ i : Fin (K' - k'), ((propStep (C i) (t - h)).card : ℝ) := by exact_mod_cast h1
        calc ((Q (Fin.last t)).card : ℝ)
            ≤ ∑ i : Fin (K' - k'), ((propStep (C i) (t - h)).card : ℝ) := h1R
          _ ≤ ∑ _i : Fin (K' - k'), ((kProd r l (t - (h + 1)) : ℝ) * η * (n : ℝ) ^ (1 - c)) :=
              Finset.sum_le_sum (fun i _ => hno i)
          _ = ((K' - k' : ℕ) : ℝ) * ((kProd r l (t - (h + 1)) : ℝ) * η * (n : ℝ) ^ (1 - c)) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hprod_eq : kProd r l (t - h) = kProd r l (t - (h + 1)) * K' := by
        have hth : t - h = (t - (h + 1)) + 1 := by omega
        have hl'eq : l + (t - (h + 1)) + 1 = l' := by omega
        rw [hth, kProd_succ, hl'eq]
      have hprod_eqR : (kProd r l (t - h) : ℝ) = (K' : ℝ) * (kProd r l (t - (h + 1)) : ℝ) := by
        rw [hprod_eq, Nat.cast_mul, mul_comm]
      have hKk_le : ((K' - k' : ℕ) : ℝ) ≤ (K' : ℝ) := Nat.cast_le.mpr (Nat.sub_le K' k')
      have hfac : 0 ≤ (kProd r l (t - (h + 1)) : ℝ) * η * (n : ℝ) ^ (1 - c) := by positivity
      have hle2 : ((K' - k' : ℕ) : ℝ) * ((kProd r l (t - (h + 1)) : ℝ) * η * (n : ℝ) ^ (1 - c)) ≤
          (K' : ℝ) * ((kProd r l (t - (h + 1)) : ℝ) * η * (n : ℝ) ^ (1 - c)) :=
        mul_le_mul_of_nonneg_right hKk_le hfac
      have hmul_eq : (K' : ℝ) * ((kProd r l (t - (h + 1)) : ℝ) * η * (n : ℝ) ^ (1 - c)) =
          (kProd r l (t - h) : ℝ) * η * (n : ℝ) ^ (1 - c) := by
        rw [hprod_eqR]; ring
      linarith
    obtain ⟨i₀, hi₀_big⟩ := hex_i
    -- Build the (h + 1)-good sub-levelling Q'
    let Q' : Fin (t + 1) → Finset V := fun u =>
      if hu : u.1 < h then Q u else propStep (C i₀) (u.1 - h)
    have hk'_eq : kVal r (l + t - (h + 1)) = k' := congrArg (kVal r) (by omega)
    have hg_i0_le : g + i₀.1 + kVal r (l + t - (h + 1)) ≤ K₀ := by
      have hi0 : i₀.1 < K' - k' := i₀.2
      rw [hk'_eq]
      omega
    have hi0_u_lt : ∀ u : Fin (kVal r (l + t - (h + 1))), i₀.1 + u.1 < K' := fun u => by
      have hu : u.1 < k' := hk'_eq ▸ u.2
      have hi0 : i₀.1 < K' - k' := i₀.2
      omega
    have hQ'_good : IsGood (h + 1) := by
      refine ⟨by omega, Q', ?_, ?_, ?_, ?_, g + i₀.1, hg_i0_le,
        fun u : Fin (kVal r (l + t - (h + 1))) =>
          (F ⟨i₀.1 + u.1, hi0_u_lt u⟩).filter (fun v => ∀ x ∈ C i₀, ¬ G.Adj x v), ?_, ?_, ?_⟩
      · by_cases hh0 : 0 < h
        · simp [Q', hh0, hQ0]
        · have hh_eq : h = 0 := by omega
          have hCi₀_ne : (C i₀).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hprop_emp : ∀ d, propStep ∅ d = ∅ := by
              intro d; induction d with
              | zero => rfl
              | succ d ih =>
                have hstep : propStep ∅ (d + 1) =
                    if hd'' : h + d + 1 ≤ t then
                      (Q ⟨h + d + 1, by omega⟩).filter (fun w => ∃ x ∈ propStep ∅ d, G.Adj x w)
                    else ∅ := rfl
                rw [hstep, ih]
                split_ifs <;> simp
            rw [hemp, hprop_emp] at hi₀_big
            simp only [Finset.card_empty, Nat.cast_zero] at hi₀_big
            have hnn : (0 : ℝ) ≤ (kProd r l (t - (h + 1)) : ℝ) * η * (n : ℝ) ^ (1 - c) :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hη.le) (Real.rpow_nonneg hn_pos.le _)
            linarith
          have hsub0 : C i₀ ⊆ {ℒ₂.apex} := by
            have := hCsub i₀
            have h0eq : Q ⟨h, by omega⟩ = {ℒ₂.apex} := by
              rw [← hQ0]; congr 1; exact Fin.ext (by simp [hh_eq])
            rwa [h0eq] at this
          have hCi₀_eq : C i₀ = {ℒ₂.apex} :=
            (Finset.subset_singleton_iff.mp hsub0).resolve_left (Finset.nonempty_iff_ne_empty.mp hCi₀_ne)
          simp [Q', hh0, propStep, hCi₀_eq]
      · intro u
        by_cases hu : u.1 < h
        · simp only [Q', dif_pos hu]; exact hQsub u
        · simp only [Q', dif_neg hu]
          have h1 := hprop_sub (C i₀) (hCsub i₀) (u.1 - h) (by omega)
          have heq : (⟨h + (u.1 - h), by omega⟩ : Fin (t + 1)) = u := Fin.ext (by simp; omega)
          rw [heq] at h1
          exact h1.trans (hQsub u)
      · intro u w hw
        by_cases hu : u.1 + 1 < h
        · simp only [Q', Fin.val_succ, dif_pos hu] at hw
          simp only [Q', Fin.val_castSucc, dif_pos (by omega : u.1 < h)]
          exact hQcov u w hw
        · by_cases huh : u.1 < h
          · -- u.1 + 1 = h
            have hueq : u.1 + 1 = h := by omega
            simp only [Q', Fin.val_succ, dif_neg hu] at hw
            have hwC : w ∈ C i₀ := by
              have : u.1 + 1 - h = 0 := by omega
              rw [this] at hw; exact hw
            have hwQ : w ∈ Q u.succ := by
              have := hCsub i₀ hwC
              convert this using 2; exact Fin.ext (by simp [hueq])
            simp only [Q', Fin.val_castSucc, dif_pos huh]
            exact hQcov u w hwQ
          · -- h ≤ u.1
            simp only [Q', Fin.val_succ, dif_neg hu] at hw
            simp only [Q', Fin.val_castSucc, dif_neg huh]
            have hstep_eq : u.1 + 1 - h = (u.1 - h) + 1 := by omega
            rw [hstep_eq] at hw
            have hstep_unfold : propStep (C i₀) ((u.1 - h) + 1) =
                (Q ⟨h + (u.1 - h) + 1, by omega⟩).filter
                  (fun w => ∃ x ∈ propStep (C i₀) (u.1 - h), G.Adj x w) := by
              change (if hd'' : h + (u.1 - h) + 1 ≤ t then
                (Q ⟨h + (u.1 - h) + 1, by omega⟩).filter
                  (fun w => ∃ x ∈ propStep (C i₀) (u.1 - h), G.Adj x w) else ∅) = _
              rw [dif_pos (by omega)]
            rw [hstep_unfold, Finset.mem_filter] at hw
            exact hw.2
      · simp only [Q', Fin.val_last, dif_neg (by omega : ¬ t < h)]
        exact hi₀_big
      · intro u
        refine (Finset.filter_subset _ _).trans ?_
        have h1 := hFsub ⟨i₀.1 + u.1, hi0_u_lt u⟩
        have hfin : (⟨g + (i₀.1 + u.1), by have := hi0_u_lt u; omega⟩ : Fin K₀) =
            ⟨g + i₀.1 + u.1, by have := hi0_u_lt u; omega⟩ := Fin.ext (by dsimp; omega)
        rwa [hfin] at h1
      · intro u
        have heq_l : l + t - (h + 1) = l' - 1 := by omega
        have hu_lt : u.1 < k' := hk'_eq ▸ u.2
        have h1 := hCanti i₀ ⟨i₀.1 + u.1, hi0_u_lt u⟩ (by dsimp; omega)
          (by dsimp; exact Nat.add_le_add_left (le_of_lt hu_lt) i₀.1)
        have hpow_eq : ((m + 2 : ℝ) ^ (2 * (l + t - (h + 1)))) = ((m + 2 : ℝ) ^ (2 * (l' - 1))) := by
          rw [heq_l]
        rw [hpow_eq]
        exact h1
      · intro u hu x hx j v hv
        rw [Finset.mem_filter] at hv
        by_cases huh : u.1 < h
        · simp only [Q', dif_pos huh] at hx
          exact hFanti u huh x hx _ v hv.1
        · have hueq : u.1 = h := by omega
          simp only [Q', dif_neg huh] at hx
          have hxC : x ∈ C i₀ := by
            have : u.1 - h = 0 := by omega
            rw [this] at hx; exact hx
          exact hv.2 x hxC
    have hle_h := hh_max (h + 1) (by omega) hQ'_good
    omega

/-- Lemma 3.4 (`getpath2`, common-apex case): bases may overlap, and edges from `H₁ \ {a}`
to `V(ℒ₂) \ {a}` may go from the penultimate level of `ℒ₁` to `ℒ₂.base`. -/
private lemma getpath2_common_apex {V : Type*} [Fintype V] (G : SimpleGraph V)
    {m : ℕ} (hm : 2 ≤ m) {η d : ℝ} (hη : 0 < η) (hd : 0 < d)
    (hsp : IsSparse G η)
    (hcoh : IsCoherent G (η * (Fintype.card V : ℝ) ^ (1 - 1 / (m : ℝ))) (η * Fintype.card V))
    (hn2 : 2 ≤ Fintype.card V)
    {l s t : ℕ} (hl : 1 ≤ l) (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hηd : ((m + 2 : ℝ) ^ ((t + 1) * (l + t))) * η < d / 3)
    (ℒ₁ : Levelling G s) (ℒ₂ : Levelling G t)
    (hapex : ℒ₁.apex = ℒ₂.apex)
    (hdisj_hearts : ∀ x ∈ ℒ₁.heart, x ∈ ℒ₂.heart → x = ℒ₁.apex)
    (hdisj_H1_B2 : Disjoint ℒ₁.heart ℒ₂.base)
    (hdisj_H2_B1 : Disjoint ℒ₂.heart ℒ₁.base)
    (hanti_hearts : ∀ x ∈ ℒ₁.heart, x ≠ ℒ₁.apex → ∀ y ∈ ℒ₂.heart, y ≠ ℒ₂.apex → ¬ G.Adj x y)
    (hanti_early : ∀ i : Fin (s + 1), i.1 + 2 ≤ s → ∀ x ∈ ℒ₁.L i, ∀ y ∈ ℒ₂.base, ¬ G.Adj x y)
    (hB1 : d * Fintype.card V ≤ (ℒ₁.base).card)
    (hB2 : d * Fintype.card V ≤ (ℒ₂.base).card) :
    HasInducedCycle G (l + s + t) := by
  let d' : ℝ := d / 3
  have hd'_pos : 0 < d' := by positivity
  have hη_lt_d' : η < d' := by
    have hpow : (1 : ℝ) ≤ (m + 2 : ℝ) ^ ((t + 1) * (l + t)) := one_le_pow₀ (by linarith)
    dsimp [d']
    nlinarith
  let penult : Finset V := ℒ₁.L ⟨s - 1, by omega⟩
  have hcov_union : d' * Fintype.card V ≤
      (((ℒ₁.base ∪ ℒ₂.base).filter (fun w => ∃ u ∈ penult, G.Adj u w)).card : ℝ) := by
    have hsub : ℒ₁.base ⊆ (ℒ₁.base ∪ ℒ₂.base).filter (fun w => ∃ u ∈ penult, G.Adj u w) := by
      intro w hw
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_union_left _ hw, ?_⟩
      have hcov := ℒ₁.covers ⟨s - 1, by omega⟩ w
      have hsucc : (⟨s - 1, by omega⟩ : Fin s).succ = Fin.last s := Fin.ext (by simp; omega)
      rw [hsucc] at hcov
      exact hcov hw
    have hle : ((ℒ₁.base).card : ℝ) ≤
        (((ℒ₁.base ∪ ℒ₂.base).filter (fun w => ∃ u ∈ penult, G.Adj u w)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hn_nn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    dsimp [d']
    nlinarith
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  obtain ⟨L'pen, hL'pen_sub, hL'base_ge, hL'base_lt⟩ :=
    exists_minimal_cover hsp penult (ℒ₁.base ∪ ℒ₂.base) (mul_pos hd'_pos hn_pos) hcov_union
  let L'base : Finset V := (ℒ₁.base ∪ ℒ₂.base).filter (fun w => ∃ u ∈ L'pen, G.Adj u w)
  have hL'base_le2 : (L'base.card : ℝ) ≤ 2 * d' * Fintype.card V := by
    have : η * Fintype.card V < d' * Fintype.card V := mul_lt_mul_of_pos_right hη_lt_d' hn_pos
    linarith
  -- Construct ℒ₁' = (L₀, ..., L_{s-2}, L'pen, L'base) and ℒ₂' = (M₀, ..., M_{t-1}, M_t \ L'base)
  let L1' : Fin (s + 1) → Finset V := fun i =>
    if i.1 = s then L'base else if i.1 = s - 1 then L'pen else ℒ₁.L i
  have hL1'_sub_H1 : ∀ i : Fin s, L1' i.castSucc ⊆ ℒ₁.L i.castSucc := by
    intro i
    dsimp [L1']
    rw [if_neg (by omega)]
    split_ifs with h
    · have heq : i.castSucc = ⟨s - 1, by omega⟩ := Fin.ext (by simp [h])
      rw [heq]; exact hL'pen_sub
    · exact Subset.refl _
  have hL'base_disj_H1 : Disjoint L'base ℒ₁.heart := by
    rw [Finset.disjoint_left]
    intro x hxB hxH
    have hxU : x ∈ ℒ₁.base ∪ ℒ₂.base := (Finset.mem_filter.mp hxB).1
    rcases Finset.mem_union.mp hxU with hxB1 | hxB2
    · rw [Levelling.heart, Finset.mem_biUnion] at hxH
      rcases hxH with ⟨i, _, hxi⟩
      exact Finset.disjoint_left.mp (ℒ₁.disj (show i.castSucc ≠ Fin.last s by
        intro h; have := congrArg Fin.val h; simp at this; omega)) hxi hxB1
    · exact Finset.disjoint_left.mp hdisj_H1_B2 hxH hxB2
  let ℒ₁' : Levelling G s :=
    { L := L1'
      apex := ℒ₁.apex
      L_zero := by simp [L1', show (0 : ℕ) ≠ s by omega, show (0 : ℕ) ≠ s - 1 by omega, ℒ₁.L_zero]
      disj := by
        intro i j hne
        by_cases his : i.1 = s
        · have hne_val : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
          have hjs : j.1 < s := by have := j.2; omega
          have h1 : L1' i = L'base := by simp [L1', his]
          have h2 : L1' j ⊆ ℒ₁.heart := by
            intro x hx
            rw [Levelling.heart, Finset.mem_biUnion]
            exact ⟨⟨j.1, hjs⟩, Finset.mem_univ _, hL1'_sub_H1 ⟨j.1, hjs⟩ hx⟩
          rw [h1]; exact hL'base_disj_H1.mono_right h2
        · by_cases hjs : j.1 = s
          · have his' : i.1 < s := by omega
            have h1 : L1' j = L'base := by simp [L1', hjs]
            have h2 : L1' i ⊆ ℒ₁.heart := by
              intro x hx
              rw [Levelling.heart, Finset.mem_biUnion]
              exact ⟨⟨i.1, his'⟩, Finset.mem_univ _, hL1'_sub_H1 ⟨i.1, his'⟩ hx⟩
            rw [h1]; exact hL'base_disj_H1.symm.mono_left h2
          · have his' : i.1 < s := by omega
            have hjs' : j.1 < s := by omega
            exact (ℒ₁.disj hne).mono (hL1'_sub_H1 ⟨i.1, his'⟩) (hL1'_sub_H1 ⟨j.1, hjs'⟩)
      covers := by
        intro i v hv
        by_cases his : i.1 + 1 = s
        · have h1 : L1' i.succ = L'base := by simp [L1', his]
          have h2 : L1' i.castSucc = L'pen := by
            simp [L1', show i.1 = s - 1 by omega, show s - 1 ≠ s by omega]
          rw [h1] at hv; rw [h2]
          exact (Finset.mem_filter.mp hv).2
        · have h1 : L1' i.succ ⊆ ℒ₁.L i.succ := hL1'_sub_H1 ⟨i.1 + 1, by omega⟩
          have h2 : L1' i.castSucc = ℒ₁.L i.castSucc := by
            simp [L1', show i.1 ≠ s by omega, show i.1 ≠ s - 1 by omega]
          rw [h2]
          exact ℒ₁.covers i v (h1 hv)
      anti := by
        intro i j hij u hu v hv
        by_cases hjs : j.1 = s
        · have hi_early : i.1 + 2 ≤ s := by omega
          have hu1 : u ∈ ℒ₁.L i := hL1'_sub_H1 ⟨i.1, by omega⟩ hu
          have hvU : v ∈ ℒ₁.base ∪ ℒ₂.base := by
            simp only [L1', if_pos hjs] at hv
            exact (Finset.mem_filter.mp hv).1
          rcases Finset.mem_union.mp hvU with hv1 | hv2
          · exact ℒ₁.anti i (Fin.last s) (by simp; omega) u hu1 v hv1
          · exact hanti_early i hi_early u hu1 v hv2
        · have hu1 : u ∈ ℒ₁.L i := hL1'_sub_H1 ⟨i.1, by omega⟩ hu
          have hv1 : v ∈ ℒ₁.L j := hL1'_sub_H1 ⟨j.1, by omega⟩ hv
          exact ℒ₁.anti i j hij u hu1 v hv1 }
  let L2' : Fin (t + 1) → Finset V := fun i =>
    if i.1 = t then ℒ₂.base \ L'base else ℒ₂.L i
  have hL2'_sub : ∀ i, L2' i ⊆ ℒ₂.L i := by
    intro i; dsimp [L2']; split_ifs with h
    · have heq : i = Fin.last t := Fin.ext (by simp [h])
      rw [heq]; exact Finset.sdiff_subset
    · exact Subset.refl _
  let ℒ₂' : Levelling G t :=
    { L := L2'
      apex := ℒ₂.apex
      L_zero := by simp [L2', show (0 : ℕ) ≠ t by omega, ℒ₂.L_zero]
      disj := fun i j hne => (ℒ₂.disj hne).mono (hL2'_sub i) (hL2'_sub j)
      covers := by
        intro i v hv
        have h1 : L2' i.castSucc = ℒ₂.L i.castSucc := by simp [L2', show i.1 ≠ t by omega]
        rw [h1]
        exact ℒ₂.covers i v (hL2'_sub i.succ hv)
      anti := fun i j hij u hu v hv => ℒ₂.anti i j hij u (hL2'_sub i hu) v (hL2'_sub j hv) }
  have hB1' : d' * Fintype.card V ≤ (ℒ₁'.base).card := by
    have : ℒ₁'.base = L'base := by simp [Levelling.base, ℒ₁', L1']
    rw [this]; exact hL'base_ge
  have hB2' : d' * Fintype.card V ≤ (ℒ₂'.base).card := by
    have : ℒ₂'.base = ℒ₂.base \ L'base := by simp [Levelling.base, ℒ₂', L2']
    rw [this]
    have hsdiff : (ℒ₂.base \ L'base).card + (ℒ₂.base ∩ L'base).card = (ℒ₂.base).card :=
      Finset.card_sdiff_add_card_inter _ _
    have hinter : (ℒ₂.base ∩ L'base).card ≤ L'base.card := Finset.card_le_card Finset.inter_subset_right
    have hsdiffR : ((ℒ₂.base \ L'base).card : ℝ) + ((ℒ₂.base ∩ L'base).card : ℝ) = ((ℒ₂.base).card : ℝ) := by
      exact_mod_cast hsdiff
    have hinterR : ((ℒ₂.base ∩ L'base).card : ℝ) ≤ (L'base.card : ℝ) := Nat.cast_le.mpr hinter
    dsimp [d'] at hL'base_le2 ⊢
    linarith
  have hH1'_sub : ℒ₁'.heart ⊆ ℒ₁.heart := by
    intro x hx
    rw [Levelling.heart, Finset.mem_biUnion] at hx ⊢
    rcases hx with ⟨i, _, hxi⟩
    exact ⟨i, Finset.mem_univ _, hL1'_sub_H1 i hxi⟩
  have hH2'_eq : ℒ₂'.heart = ℒ₂.heart := by
    ext x
    simp only [Levelling.heart, Finset.mem_biUnion, Finset.mem_univ, true_and, ℒ₂', L2']
    constructor <;> rintro ⟨i, hxi⟩
    · rw [if_neg (by simp; omega)] at hxi; exact ⟨i, hxi⟩
    · exact ⟨i, by rw [if_neg (by simp; omega)]; exact hxi⟩
  refine getpath_common_apex G hm hη hd'_pos hsp hcoh hn2 hl hs ht hηd ℒ₁' ℒ₂' hapex ?_ ?_ hB1' hB2'
  · -- V(ℒ₁') ∩ V(ℒ₂') ⊆ {apex}
    intro x hx1 hx2
    rw [Levelling.verts, Finset.mem_biUnion] at hx1 hx2
    rcases hx1 with ⟨i, _, hxi⟩
    rcases hx2 with ⟨j, _, hxj⟩
    by_cases his : i.1 = s
    · have hxB : x ∈ L'base := by simpa [ℒ₁', L1', his] using hxi
      by_cases hjt : j.1 = t
      · simp only [ℒ₂', L2', if_pos hjt, Finset.mem_sdiff] at hxj
        exact (hxj.2 hxB).elim
      · have hxH2 : x ∈ ℒ₂.heart := by
          rw [Levelling.heart, Finset.mem_biUnion]
          exact ⟨⟨j.1, by omega⟩, Finset.mem_univ _, hL2'_sub j hxj⟩
        have hxU : x ∈ ℒ₁.base ∪ ℒ₂.base := (Finset.mem_filter.mp hxB).1
        rcases Finset.mem_union.mp hxU with hxB1 | hxB2
        · exact (Finset.disjoint_left.mp hdisj_H2_B1 hxH2 hxB1).elim
        · rw [Levelling.heart, Finset.mem_biUnion] at hxH2
          rcases hxH2 with ⟨j', _, hxj'⟩
          exact (Finset.disjoint_left.mp (ℒ₂.disj (show j'.castSucc ≠ Fin.last t by
            intro h; have := congrArg Fin.val h; simp at this; omega)) hxj' hxB2).elim
    · have hxH1 : x ∈ ℒ₁.heart := by
        rw [Levelling.heart, Finset.mem_biUnion]
        exact ⟨⟨i.1, by omega⟩, Finset.mem_univ _, hL1'_sub_H1 ⟨i.1, by omega⟩ hxi⟩
      by_cases hjt : j.1 = t
      · have hxB2 : x ∈ ℒ₂.base := (Finset.mem_sdiff.mp (by simpa [ℒ₂', L2', hjt] using hxj)).1
        exact (Finset.disjoint_left.mp hdisj_H1_B2 hxH1 hxB2).elim
      · have hxH2 : x ∈ ℒ₂.heart := by
          rw [Levelling.heart, Finset.mem_biUnion]
          exact ⟨⟨j.1, by omega⟩, Finset.mem_univ _, hL2'_sub j hxj⟩
        exact hdisj_hearts x hxH1 hxH2
  · -- H₁' \ {a} anticomplete to V(ℒ₂') \ {a}
    intro x hxH1' hxne y hyV2' hyne hadj
    rw [Levelling.verts, Finset.mem_biUnion] at hyV2'
    rcases hyV2' with ⟨j, _, hyj⟩
    by_cases hjt : j.1 = t
    · simp only [ℒ₂', L2', if_pos hjt, Finset.mem_sdiff] at hyj
      rw [Levelling.heart, Finset.mem_biUnion] at hxH1'
      rcases hxH1' with ⟨i, _, hxi⟩
      by_cases hipen : i.1 = s - 1
      · have hxpen : x ∈ L'pen := by
          simpa [ℒ₁', L1', hipen, show s - 1 ≠ s by omega] using hxi
        exact hyj.2 (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hyj.1, x, hxpen, hadj⟩)
      · have hxi1 : x ∈ ℒ₁.L i.castSucc := hL1'_sub_H1 i hxi
        exact hanti_early i.castSucc (by simp; omega) x hxi1 y hyj.1 hadj
    · have hyH2 : y ∈ ℒ₂.heart := by
        rw [Levelling.heart, Finset.mem_biUnion]
        exact ⟨⟨j.1, by omega⟩, Finset.mem_univ _, hL2'_sub j hyj⟩
      exact hanti_hearts x (hH1'_sub hxH1') hxne y hyH2 hyne hadj

/-!
## Section 4: Expansion, 2-Multicoverings, Pair of Levellings, and Main Theorem
-/

private noncomputable def closedNbrIn {V : Type*} (G : SimpleGraph V) (W S : Finset V) : Finset V :=
  W.filter (fun v => v ∈ S ∨ ∃ u ∈ S, G.Adj u v)

private noncomputable def bfsBall {V : Type*} (G : SimpleGraph V) (W : Finset V) (u : V) :
    ℕ → Finset V :=
  Nat.rec {u} (fun _ prev => closedNbrIn G W prev)

private noncomputable def bfsShell {V : Type*} (G : SimpleGraph V) (W : Finset V) (u : V) (i : ℕ) :
    Finset V :=
  if i = 0 then {u} else bfsBall G W u i \ bfsBall G W u (i - 1)

private lemma closedNbrIn_subset {V : Type*} (G : SimpleGraph V) (W S : Finset V) :
    closedNbrIn G W S ⊆ W :=
  Finset.filter_subset _ _

private lemma mem_closedNbrIn {V : Type*} (G : SimpleGraph V) (W S : Finset V) (v : V) :
    v ∈ closedNbrIn G W S ↔ v ∈ W ∧ (v ∈ S ∨ ∃ u ∈ S, G.Adj u v) := by
  rw [closedNbrIn, Finset.mem_filter]

private lemma subset_closedNbrIn {V : Type*} (G : SimpleGraph V) {W S : Finset V} (h : S ⊆ W) :
    S ⊆ closedNbrIn G W S := fun _ hx => Finset.mem_filter.mpr ⟨h hx, Or.inl hx⟩

private lemma closedNbrIn_mono {V : Type*} (G : SimpleGraph V) {W₁ W₂ S₁ S₂ : Finset V}
    (hW : W₁ ⊆ W₂) (hS : S₁ ⊆ S₂) : closedNbrIn G W₁ S₁ ⊆ closedNbrIn G W₂ S₂ := by
  intro v hv
  rw [closedNbrIn, Finset.mem_filter] at hv ⊢
  refine ⟨hW hv.1, ?_⟩
  rcases hv.2 with hvS | ⟨u, huS, huv⟩
  · exact Or.inl (hS hvS)
  · exact Or.inr ⟨u, hS huS, huv⟩

private lemma bfsBall_subset {V : Type*} (G : SimpleGraph V) {W : Finset V} {u : V} (hu : u ∈ W) :
    ∀ d, bfsBall G W u d ⊆ W := by
  intro d
  cases d with
  | zero => exact Finset.singleton_subset_iff.mpr hu
  | succ d => exact closedNbrIn_subset G W _

private lemma bfsBall_mono_step {V : Type*} (G : SimpleGraph V) {W : Finset V} {u : V} (hu : u ∈ W)
    (d : ℕ) : bfsBall G W u d ⊆ bfsBall G W u (d + 1) :=
  subset_closedNbrIn G (bfsBall_subset G hu d)

private lemma bfsBall_mono {V : Type*} (G : SimpleGraph V) {W : Finset V} {u : V} (hu : u ∈ W)
    {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : bfsBall G W u d₁ ⊆ bfsBall G W u d₂ := by
  induction d₂ with
  | zero =>
    have : d₁ = 0 := by omega
    subst this; exact Subset.refl _
  | succ d₂ ih =>
    by_cases heq : d₁ = d₂ + 1
    · subst heq; exact Subset.refl _
    · exact (ih (by omega)).trans (bfsBall_mono_step G hu d₂)

private lemma bfsBall_mono_set {V : Type*} (G : SimpleGraph V) {W₁ W₂ : Finset V} (hW : W₁ ⊆ W₂)
    (u : V) : ∀ d, bfsBall G W₁ u d ⊆ bfsBall G W₂ u d := by
  intro d
  induction d with
  | zero => exact Subset.refl _
  | succ d ih => exact closedNbrIn_mono G hW ih

private lemma bfsBall_trans {V : Type*} (G : SimpleGraph V) {W : Finset V} {a b : V}
    (_ha : a ∈ W) (_hb : b ∈ W) (d₁ d₂ : ℕ) (h1 : b ∈ bfsBall G W a d₁) :
    ∀ v ∈ bfsBall G W b d₂, v ∈ bfsBall G W a (d₁ + d₂) := by
  induction d₂ with
  | zero =>
    intro v hv
    have hv' : v = b := Finset.mem_singleton.mp hv
    subst hv'; exact h1
  | succ d₂ ih =>
    intro v hv
    change v ∈ closedNbrIn G W (bfsBall G W b d₂) at hv
    rw [closedNbrIn, Finset.mem_filter] at hv
    have heq : d₁ + (d₂ + 1) = (d₁ + d₂) + 1 := by omega
    rw [heq]
    change v ∈ closedNbrIn G W (bfsBall G W a (d₁ + d₂))
    rw [closedNbrIn, Finset.mem_filter]
    refine ⟨hv.1, ?_⟩
    rcases hv.2 with hvB | ⟨x, hxB, hxv⟩
    · exact Or.inl (ih v hvB)
    · exact Or.inr ⟨x, ih x hxB, hxv⟩

private lemma bfsBall_symm {V : Type*} (G : SimpleGraph V) {W : Finset V} :
    ∀ d (a b : V), a ∈ W → b ∈ W → b ∈ bfsBall G W a d → a ∈ bfsBall G W b d := by
  intro d
  induction d with
  | zero =>
    intro a b _ _ h
    have heq : b = a := Finset.mem_singleton.mp h
    subst b; exact Finset.mem_singleton_self a
  | succ d ih =>
    intro a b ha hb h
    change b ∈ closedNbrIn G W (bfsBall G W a d) at h
    rw [closedNbrIn, Finset.mem_filter] at h
    rcases h.2 with hb_prev | ⟨x, hx_prev, hxb⟩
    · exact bfsBall_mono_step G hb d (ih a b ha hb hb_prev)
    · have hxW : x ∈ W := bfsBall_subset G ha d hx_prev
      have hax : a ∈ bfsBall G W x d := ih a x ha hxW hx_prev
      have hxb1 : x ∈ bfsBall G W b 1 := by
        change x ∈ closedNbrIn G W {b}
        rw [closedNbrIn, Finset.mem_filter]
        exact ⟨hxW, Or.inr ⟨b, Finset.mem_singleton_self b, hxb.symm⟩⟩
      have h1d : 1 + d = d + 1 := by omega
      rw [← h1d]
      exact bfsBall_trans G hb hxW 1 d hxb1 a hax

private lemma bfsShell_subset_ball {V : Type*} (G : SimpleGraph V) (W : Finset V) (u : V) (i : ℕ) :
    bfsShell G W u i ⊆ bfsBall G W u i := by
  dsimp [bfsShell]
  split_ifs with h
  · subst h; exact Subset.refl _
  · exact Finset.sdiff_subset

private lemma bfsShell_disjoint {V : Type*} (G : SimpleGraph V) {W : Finset V} {u : V} (hu : u ∈ W)
    {i j : ℕ} (hij : i < j) : Disjoint (bfsShell G W u i) (bfsShell G W u j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  have hxiB : x ∈ bfsBall G W u i := bfsShell_subset_ball G W u i hxi
  have hxiB' : x ∈ bfsBall G W u (j - 1) := bfsBall_mono G hu (by omega) hxiB
  have hjne : j ≠ 0 := by omega
  simp only [bfsShell, if_neg hjne, Finset.mem_sdiff] at hxj
  exact hxj.2 hxiB'

private lemma bfsShell_covers {V : Type*} (G : SimpleGraph V) {W : Finset V} {u : V} (_hu : u ∈ W)
    (i : ℕ) : ∀ v ∈ bfsShell G W u (i + 1), ∃ x ∈ bfsShell G W u i, G.Adj x v := by
  intro v hv
  simp only [bfsShell, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel, Finset.mem_sdiff] at hv
  rcases hv with ⟨hv_in, hv_not⟩
  change v ∈ closedNbrIn G W (bfsBall G W u i) at hv_in
  rw [closedNbrIn, Finset.mem_filter] at hv_in
  rcases hv_in.2 with hvB | ⟨x, hxB, hxv⟩
  · exact (hv_not hvB).elim
  · refine ⟨x, ?_, hxv⟩
    by_cases hi0 : i = 0
    · subst hi0; exact hxB
    · simp only [bfsShell, if_neg hi0, Finset.mem_sdiff]
      refine ⟨hxB, fun hx_prev => hv_not ?_⟩
      have heq : (i - 1) + 1 = i := by omega
      rw [← heq]
      change v ∈ closedNbrIn G W (bfsBall G W u (i - 1))
      exact Finset.mem_filter.mpr ⟨hv_in.1, Or.inr ⟨x, hx_prev, hxv⟩⟩

private lemma bfsShell_anti {V : Type*} (G : SimpleGraph V) {W : Finset V} {u : V} (hu : u ∈ W)
    {i j : ℕ} (hij : i + 2 ≤ j) :
    ∀ x ∈ bfsShell G W u i, ∀ y ∈ bfsShell G W u j, ¬ G.Adj x y := by
  intro x hx y hy hxy
  have hxB : x ∈ bfsBall G W u i := bfsShell_subset_ball G W u i hx
  have hyW : y ∈ W := bfsBall_subset G hu j (bfsShell_subset_ball G W u j hy)
  have hy_in : y ∈ bfsBall G W u (i + 1) := by
    change y ∈ closedNbrIn G W (bfsBall G W u i)
    exact Finset.mem_filter.mpr ⟨hyW, Or.inr ⟨x, hxB, hxy⟩⟩
  have hy_prev : y ∈ bfsBall G W u (j - 1) := bfsBall_mono G hu (by omega) hy_in
  have hjne : j ≠ 0 := by omega
  simp only [bfsShell, if_neg hjne, Finset.mem_sdiff] at hy
  exact hy.2 hy_prev

private lemma biUnion_bfsShell_eq_ball {V : Type*} (G : SimpleGraph V) {W : Finset V} {u : V}
    (hu : u ∈ W) : ∀ k, (Finset.range (k + 1)).biUnion (bfsShell G W u) = bfsBall G W u k := by
  intro k
  induction k with
  | zero => simp [bfsShell, bfsBall]
  | succ k ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih]
    ext x
    simp only [Finset.mem_union, bfsShell, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, Nat.add_sub_cancel, Finset.mem_sdiff]
    constructor
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · exact bfsBall_mono_step G hu k h2
    · intro hx
      by_cases hk : x ∈ bfsBall G W u k
      · exact Or.inr hk
      · exact Or.inl ⟨hx, hk⟩

/-- Lemma 2.1 (`big`): a sparse, coherent graph on `n ≥ 2` vertices has `n > 1 / η`. -/
private lemma big_of_sparse_coherent {V : Type*} [Fintype V] {G : SimpleGraph V}
    {m : ℕ} (hm : 2 ≤ m) {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (hsp : IsSparse G η)
    (hcoh : IsCoherent G (η * (Fintype.card V : ℝ) ^ (1 - 1 / (m : ℝ))) (η * Fintype.card V))
    (hn2 : 2 ≤ Fintype.card V) :
    1 < η * (Fintype.card V : ℝ) := by
  have _ := hη2
  by_contra hle
  push Not at hle
  let n : ℕ := Fintype.card V
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hpow_le : (n : ℝ) ^ (1 - 1 / (m : ℝ)) ≤ n := by
    have hc0 : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
    calc (n : ℝ) ^ (1 - 1 / (m : ℝ)) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      _ = n := Real.rpow_one _
  have hηpow : η * (n : ℝ) ^ (1 - 1 / (m : ℝ)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hpow_le hη.le
    linarith
  by_cases hnonadj : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v
  · rcases hnonadj with ⟨u, v, huv, hna⟩
    have hdisj : Disjoint ({u} : Finset V) {v} := Finset.disjoint_singleton.mpr huv
    have hanti : ∀ x ∈ ({u} : Finset V), ∀ y ∈ ({v} : Finset V), ¬ G.Adj x y := by
      intro x hx y hy
      rw [Finset.mem_singleton] at hx hy
      subst hx; subst hy; exact hna
    rcases hcoh {u} {v} hdisj hanti with h1 | h2
    · simp only [Finset.card_singleton, Nat.cast_one] at h1; linarith
    · simp only [Finset.card_singleton, Nat.cast_one] at h2; linarith
  · push Not at hnonadj
    obtain ⟨u⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hfil : Finset.univ.filter (G.Adj u) = Finset.univ.erase u := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h => (G.ne_of_adj h).symm, fun h => hnonadj u w h.symm⟩
    have hdeg : (Finset.univ.filter (G.Adj u)).card = n - 1 := by
      rw [hfil, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    have hspu := hsp u
    rw [hdeg] at hspu
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have h1 : 1 ≤ n := by omega
      simpa using (Nat.cast_sub h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - (1 : ℕ))
    rw [hsub] at hspu
    nlinarith

/-- Lemma 4.1 (`makeexpanding`): deleting a small set `Y` leaves an `n^(1/m)`-expanding graph. -/
private lemma makeexpanding {V : Type*} [Fintype V] (G : SimpleGraph V)
    {m : ℕ} (_hm : 2 ≤ m) (hn2 : 2 ≤ Fintype.card V)
    (hcoh : IsCoherent G ((Fintype.card V : ℝ) ^ (1 - 1 / (m : ℝ)) / 4) ((Fintype.card V : ℝ) / 4)) :
    ∃ Y : Finset V, (Y.card : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - 1 / (m : ℝ)) / 4 ∧
      ∀ X ⊆ Finset.univ \ Y,
        min ((Fintype.card V : ℝ) ^ (1 / (m : ℝ)) * (X.card : ℝ))
            (((Finset.univ \ Y).card : ℝ) / 2) ≤
          ((closedNbrIn G (Finset.univ \ Y) X).card : ℝ) := by
  let n : ℕ := Fintype.card V
  let c : ℝ := 1 / (m : ℝ)
  let α : ℝ := (n : ℝ) ^ (1 - c) / 4
  let τ : ℝ := (n : ℝ) ^ c
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hτα : τ * α = (n : ℝ) / 4 := by
    dsimp [τ, α]
    have hmul : (n : ℝ) ^ c * (n : ℝ) ^ (1 - c) = n := by
      rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_one]
    calc (n : ℝ) ^ c * ((n : ℝ) ^ (1 - c) / 4)
        = ((n : ℝ) ^ c * (n : ℝ) ^ (1 - c)) / 4 := by ring
      _ = (n : ℝ) / 4 := by rw [hmul]
  -- Pick Y of maximum cardinality such that |Y| ≤ α and |N[Y]| ≤ τ * |Y|
  let good (Y : Finset V) : Prop :=
    (Y.card : ℝ) ≤ α ∧ ((closedNbrIn G Finset.univ Y).card : ℝ) ≤ τ * (Y.card : ℝ)
  have hex_good : ∃ k, ∃ Y : Finset V, Y.card = k ∧ good Y := by
    refine ⟨0, ∅, Finset.card_empty, ?_, ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero]; dsimp [α]; positivity
    · have : closedNbrIn G Finset.univ (∅ : Finset V) = ∅ := by simp [closedNbrIn]
      rw [this]; simp
  let goodSizes : Finset ℕ := (Finset.range (n + 1)).filter (fun k => ∃ Y : Finset V, Y.card = k ∧ good Y)
  have hgs_ne : goodSizes.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ∅, Finset.card_empty, ?_, ?_⟩⟩
    · simp only [Finset.card_empty, Nat.cast_zero]; dsimp [α]; positivity
    · have : closedNbrIn G Finset.univ (∅ : Finset V) = ∅ := by simp [closedNbrIn]
      rw [this]; simp
  obtain ⟨Y, hY_good, hY_max⟩ : ∃ Y : Finset V, good Y ∧ ∀ Z : Finset V, good Z → Z.card ≤ Y.card := by
    let kmax := goodSizes.max' hgs_ne
    have hkmem := Finset.max'_mem goodSizes hgs_ne
    obtain ⟨Y, hYc, hYg⟩ := (Finset.mem_filter.mp hkmem).2
    refine ⟨Y, hYg, fun Z hZg => ?_⟩
    rw [hYc]
    exact Finset.le_max' goodSizes Z.card
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.card_le_univ Z; omega), Z, rfl, hZg⟩)
  refine ⟨Y, hY_good.1, ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨X, hXW, hXlt⟩
  let W : Finset V := Finset.univ \ Y
  have hXlt_tau : ((closedNbrIn G W X).card : ℝ) < τ * (X.card : ℝ) := (lt_min_iff.mp hXlt).1
  have hXlt_half : ((closedNbrIn G W X).card : ℝ) < (W.card : ℝ) / 2 := (lt_min_iff.mp hXlt).2
  have hX_ne : X.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero] at hXlt_tau
    have : (0 : ℝ) ≤ ((closedNbrIn G W ∅).card : ℝ) := Nat.cast_nonneg _
    linarith
  have hdisjXY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro x hxX hxY
    exact (Finset.mem_sdiff.mp (hXW hxX)).2 hxY
  have hN_union : closedNbrIn G Finset.univ (X ∪ Y) ⊆
      closedNbrIn G Finset.univ Y ∪ closedNbrIn G W X := by
    intro v hv
    rw [closedNbrIn, Finset.mem_filter] at hv
    by_cases hvY : v ∈ Y
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hvY⟩)
    · have hvW : v ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvY⟩
      rcases hv.2 with hvXY | ⟨u, huXY, huv⟩
      · rcases Finset.mem_union.mp hvXY with hvX | hvY'
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvW, Or.inl hvX⟩)
        · exact (hvY hvY').elim
      · rcases Finset.mem_union.mp huXY with huX | huY
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvW, Or.inr ⟨u, huX, huv⟩⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨u, huY, huv⟩⟩)
  have hN_card_le : ((closedNbrIn G Finset.univ (X ∪ Y)).card : ℝ) ≤
      ((closedNbrIn G Finset.univ Y).card : ℝ) + ((closedNbrIn G W X).card : ℝ) := by
    have h1 : (closedNbrIn G Finset.univ (X ∪ Y)).card ≤
        (closedNbrIn G Finset.univ Y).card + (closedNbrIn G W X).card :=
      (Finset.card_le_card hN_union).trans (Finset.card_union_le _ _)
    exact_mod_cast h1
  have hN_le_tau : ((closedNbrIn G Finset.univ (X ∪ Y)).card : ℝ) ≤ τ * ((X ∪ Y).card : ℝ) := by
    rw [Finset.card_union_of_disjoint hdisjXY, Nat.cast_add]
    have := hY_good.2
    linarith
  have hXY_gt : α < ((X ∪ Y).card : ℝ) := by
    by_contra hle
    push Not at hle
    have hle_max := hY_max (X ∪ Y) ⟨hle, hN_le_tau⟩
    rw [Finset.card_union_of_disjoint hdisjXY] at hle_max
    have hXpos : 0 < X.card := Finset.card_pos.mpr hX_ne
    omega
  have hNY_le : ((closedNbrIn G Finset.univ Y).card : ℝ) ≤ (n : ℝ) / 4 := by
    have hτ_nn : 0 ≤ τ := by positivity
    have h1 : τ * (Y.card : ℝ) ≤ τ * α := mul_le_mul_of_nonneg_left hY_good.1 hτ_nn
    linarith [hY_good.2, hτα]
  have hW_le : (W.card : ℝ) ≤ n := Nat.cast_le.mpr (Finset.card_le_univ W)
  have hN_lt_34 : ((closedNbrIn G Finset.univ (X ∪ Y)).card : ℝ) < 3 * (n : ℝ) / 4 := by
    linarith
  let U : Finset V := Finset.univ \ closedNbrIn G Finset.univ (X ∪ Y)
  have hU_gt : (n : ℝ) / 4 < (U.card : ℝ) := by
    have h1 : U.card + (closedNbrIn G Finset.univ (X ∪ Y)).card = n :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
    have h1R : (U.card : ℝ) + ((closedNbrIn G Finset.univ (X ∪ Y)).card : ℝ) = n := by
      exact_mod_cast h1
    linarith
  have hdisj_U : Disjoint (X ∪ Y) U := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hx1⟩)
  have hanti_U : ∀ x ∈ X ∪ Y, ∀ y ∈ U, ¬ G.Adj x y := by
    intro x hx y hy hadj
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨x, hx, hadj⟩⟩)
  rcases hcoh (X ∪ Y) U hdisj_U hanti_U with h1 | h2
  · dsimp [α, n, c] at hXY_gt; linarith
  · dsimp [n] at hU_gt; linarith

/-- Lemma 4.2 (`smallrad`): a coherent graph on `n ≥ 17` vertices has a BFS levelling of height
`1 ≤ k ≤ m` with base `≥ n / 4` and heart `≤ n / 2`. -/
private lemma smallrad {V : Type*} [Fintype V] (G : SimpleGraph V)
    {m : ℕ} (hm : 2 ≤ m) (hn17 : 17 ≤ Fintype.card V)
    (hcoh : IsCoherent G ((Fintype.card V : ℝ) ^ (1 - 1 / (m : ℝ)) / 4) ((Fintype.card V : ℝ) / 4)) :
    ∃ (u : V) (k : ℕ), 1 ≤ k ∧ k ≤ m ∧
      (Fintype.card V : ℝ) / 4 ≤ ((bfsShell G Finset.univ u k).card : ℝ) ∧
      ((bfsBall G Finset.univ u (k - 1)).card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
  let n : ℕ := Fintype.card V
  let c : ℝ := 1 / (m : ℝ)
  let τ : ℝ := (n : ℝ) ^ c
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hτ_gt1 : 1 < τ := Real.one_lt_rpow hn_gt1 (by positivity)
  have hpow_le_n : (n : ℝ) ^ (1 - c) ≤ n := by
    have hc0 : 0 ≤ c := by positivity
    calc (n : ℝ) ^ (1 - c) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt hn_gt1) (by linarith)
      _ = n := Real.rpow_one _
  -- Check 4 < n^(1 - c) since n ≥ 17 and 1 - c ≥ 1/2
  have hpow_gt4 : (4 : ℝ) < (n : ℝ) ^ (1 - c) := by
    have hc_le : c ≤ 1 / 2 := by
      dsimp [c]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hsqrt : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ (1 - c) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hn_gt1) (by linarith)
    have h4lt : (4 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : (4 : ℝ) ^ (2 : ℕ) < ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hn_pos.le]
        norm_num
        have : (17 : ℝ) ≤ n := by exact_mod_cast hn17
        linarith
      nlinarith [Real.rpow_nonneg hn_pos.le ((1 : ℝ) / 2)]
    linarith
  obtain ⟨Y, hY_le, hW_exp⟩ := makeexpanding G hm (by omega) hcoh
  let W : Finset V := Finset.univ \ Y
  have hW_ge : 3 * (n : ℝ) / 4 ≤ W.card := by
    have h1 : W.card + Y.card = n := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Y)
    have h1R : (W.card : ℝ) + (Y.card : ℝ) = n := by exact_mod_cast h1
    have hY_le' : (Y.card : ℝ) ≤ (n : ℝ) ^ (1 - c) / 4 := hY_le
    linarith
  have hW_posR : (0 : ℝ) < W.card := by linarith
  have hW_ne : W.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hW_posR)
  obtain ⟨u, huW⟩ := hW_ne
  let M (i : ℕ) : Finset V := bfsBall G Finset.univ u i
  let L (i : ℕ) : Finset V := bfsShell G Finset.univ u i
  -- Expansion step on M i ∩ W
  have hMW_step : ∀ i, min (τ * ((M i ∩ W).card : ℝ)) ((W.card : ℝ) / 2) ≤
      ((M (i + 1) ∩ W).card : ℝ) := by
    intro i
    have hsub : closedNbrIn G W (M i ∩ W) ⊆ M (i + 1) ∩ W := by
      intro v hv
      rw [closedNbrIn, Finset.mem_filter] at hv
      rw [Finset.mem_inter]
      refine ⟨?_, hv.1⟩
      change v ∈ closedNbrIn G Finset.univ (M i)
      rw [closedNbrIn, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hv.2 with hvM | ⟨x, hxM, hxv⟩
      · exact Or.inl (Finset.mem_inter.mp hvM).1
      · exact Or.inr ⟨x, (Finset.mem_inter.mp hxM).1, hxv⟩
    exact (hW_exp (M i ∩ W) Finset.inter_subset_right).trans
      (Nat.cast_le.mpr (Finset.card_le_card hsub))
  -- There exists j such that |M j| ≥ n^(1 - c) / 4
  have hex_j : ∃ j, (n : ℝ) ^ (1 - c) / 4 ≤ ((M j).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hinc : ∀ i, i + 1 ≤ (M i ∩ W).card := by
      intro i
      induction i with
      | zero =>
        have : u ∈ M 0 ∩ W := Finset.mem_inter.mpr ⟨Finset.mem_singleton_self u, huW⟩
        exact Finset.card_pos.mpr ⟨u, this⟩
      | succ i ih =>
        have hstep := hMW_step i
        have hlt_half : ((M (i + 1) ∩ W).card : ℝ) < (W.card : ℝ) / 2 := by
          have hle1 : ((M (i + 1) ∩ W).card : ℝ) ≤ ((M (i + 1)).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
          have hlt2 := hno (i + 1)
          linarith
        have hgt : ((M i ∩ W).card : ℝ) < ((M (i + 1) ∩ W).card : ℝ) := by
          have hpos : (0 : ℝ) < ((M i ∩ W).card : ℝ) := Nat.cast_pos.mpr (by omega)
          have htau : ((M i ∩ W).card : ℝ) < τ * ((M i ∩ W).card : ℝ) := by nlinarith
          have hmin : τ * ((M i ∩ W).card : ℝ) ≤ ((M (i + 1) ∩ W).card : ℝ) := by
            rcases min_cases (τ * ((M i ∩ W).card : ℝ)) ((W.card : ℝ) / 2) with ⟨heq, _⟩ | ⟨heq, _⟩
            · linarith
            · linarith
          linarith
        have hgtN : (M i ∩ W).card < (M (i + 1) ∩ W).card := Nat.cast_lt.mp hgt
        omega
    have h1 := hinc n
    have h2 : (M n ∩ W).card ≤ n := Finset.card_le_univ _
    omega
  -- Pick minimum j with |M j| ≥ n^(1 - c) / 4
  let j := Nat.find hex_j
  have hj_ge : (n : ℝ) ^ (1 - c) / 4 ≤ ((M j).card : ℝ) := Nat.find_spec hex_j
  have hj_min : ∀ i < j, ((M i).card : ℝ) < (n : ℝ) ^ (1 - c) / 4 := fun i hi =>
    not_le.mp (Nat.find_min hex_j hi)
  have hj_pos : 1 ≤ j := by
    by_contra h0
    have h0' : j = 0 := by omega
    have hM0 : (M 0).card = 1 := Finset.card_singleton u
    rw [h0', hM0, Nat.cast_one] at hj_ge
    linarith
  -- Show |M i ∩ W| ≥ τ^i for all i < j, hence j < m (i.e. j ≤ m - 1)
  have hMW_pow : ∀ i < j, τ ^ i ≤ ((M i ∩ W).card : ℝ) := by
    intro i
    induction i with
    | zero =>
      intro _
      have : 1 ≤ (M 0 ∩ W).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self u, huW⟩⟩
      simpa using (Nat.cast_le (α := ℝ)).mpr this
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      have hstep := hMW_step i
      have hlt_half : ((M (i + 1) ∩ W).card : ℝ) < (W.card : ℝ) / 2 := by
        have hle1 : ((M (i + 1) ∩ W).card : ℝ) ≤ ((M (i + 1)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
        have hlt2 := hj_min (i + 1) hi
        linarith
      have hge_tau : τ * ((M i ∩ W).card : ℝ) ≤ ((M (i + 1) ∩ W).card : ℝ) := by
        rcases min_cases (τ * ((M i ∩ W).card : ℝ)) ((W.card : ℝ) / 2) with ⟨heq, _⟩ | ⟨heq, _⟩
        · linarith
        · linarith
      calc τ ^ (i + 1) = τ * τ ^ i := by rw [pow_succ']
        _ ≤ τ * ((M i ∩ W).card : ℝ) := mul_le_mul_of_nonneg_left ih' (by positivity)
        _ ≤ ((M (i + 1) ∩ W).card : ℝ) := hge_tau
  have hj_lt_m : j < m := by
    have h1 := hMW_pow (j - 1) (by omega)
    have h2 : ((M (j - 1) ∩ W).card : ℝ) ≤ ((M (j - 1)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
    have h3 := hj_min (j - 1) (by omega)
    have hlt_pow : (n : ℝ) ^ (((j - 1 : ℕ) : ℝ) * c) < (n : ℝ) ^ (1 - c) := by
      have hpow_eq : τ ^ (j - 1) = (n : ℝ) ^ (((j - 1 : ℕ) : ℝ) * c) := by
        dsimp [τ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, mul_comm]
      have hpos4 : (n : ℝ) ^ (1 - c) / 4 < (n : ℝ) ^ (1 - c) := by
        have : 0 < (n : ℝ) ^ (1 - c) := Real.rpow_pos_of_pos hn_pos _
        linarith
      linarith
    have hexp : ((j - 1 : ℕ) : ℝ) * c < 1 - c :=
      (Real.rpow_lt_rpow_left_iff hn_gt1).mp hlt_pow
    have hm_posR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hmul : ((j - 1 : ℕ) : ℝ) + 1 < (m : ℝ) := by
      dsimp [c] at hexp
      have hmul' := mul_lt_mul_of_pos_right hexp hm_posR
      field_simp at hmul'
      linarith
    have hjR : (j : ℝ) < (m : ℝ) := by
      have : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
        rw [Nat.cast_sub hj_pos, Nat.cast_one]; ring
      linarith
    exact Nat.cast_lt.mp hjR
  -- Show |L j| + |L (j + 1)| ≥ n / 2, so some k ∈ {j, j + 1} (≤ m) has |L k| ≥ n / 4
  have hMj1_big : 3 * (n : ℝ) / 4 < ((M (j + 1)).card : ℝ) := by
    let U := Finset.univ \ M (j + 1)
    have hdisj : Disjoint (M j) U :=
      Finset.disjoint_sdiff.mono_left (bfsBall_mono_step G (Finset.mem_univ u) j)
    have hanti : ∀ x ∈ M j, ∀ y ∈ U, ¬ G.Adj x y := by
      intro x hx y hy hadj
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨x, hx, hadj⟩⟩)
    have hU_lt : (U.card : ℝ) < (n : ℝ) / 4 := by
      rcases hcoh (M j) U hdisj hanti with h1 | h2
      · linarith
      · exact h2
    have hsplit : U.card + (M (j + 1)).card = n :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
    have hsplitR : (U.card : ℝ) + ((M (j + 1)).card : ℝ) = n := by exact_mod_cast hsplit
    linarith
  have hex_k : ∃ k, 1 ≤ k ∧ k ≤ m ∧ (n : ℝ) / 4 ≤ ((L k).card : ℝ) := by
    have hMj_prev_lt : ((M (j - 1)).card : ℝ) < (n : ℝ) / 4 := by
      have := hj_min (j - 1) (by omega); linarith
    have hsub1 : M (j - 1) ⊆ M j := bfsBall_mono G (Finset.mem_univ u) (by omega)
    have hsub2 : M j ⊆ M (j + 1) := bfsBall_mono_step G (Finset.mem_univ u) j
    have hLj_eq : (L j).card + (M (j - 1)).card = (M j).card := by
      simp only [L, bfsShell, if_neg (by omega : j ≠ 0)]
      exact Finset.card_sdiff_add_card_eq_card hsub1
    have hLj1_eq : (L (j + 1)).card + (M j).card = (M (j + 1)).card := by
      simp only [L, bfsShell, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      exact Finset.card_sdiff_add_card_eq_card hsub2
    have hsumR : ((L j).card : ℝ) + ((L (j + 1)).card : ℝ) =
        ((M (j + 1)).card : ℝ) - ((M (j - 1)).card : ℝ) := by
      have hnat : (L j).card + (L (j + 1)).card + (M (j - 1)).card = (M (j + 1)).card := by omega
      have hnatR : ((L j).card : ℝ) + ((L (j + 1)).card : ℝ) + ((M (j - 1)).card : ℝ) =
          ((M (j + 1)).card : ℝ) := by exact_mod_cast hnat
      linarith
    by_cases h1 : (n : ℝ) / 4 ≤ ((L j).card : ℝ)
    · exact ⟨j, hj_pos, by omega, h1⟩
    · exact ⟨j + 1, by omega, by omega, by linarith⟩
  -- Pick minimum k ≥ 1 with |L k| ≥ n / 4
  have hex_k' : ∃ k, 1 ≤ k ∧ (n : ℝ) / 4 ≤ ((L k).card : ℝ) := by
    rcases hex_k with ⟨k, hk1, _, hLk⟩; exact ⟨k, hk1, hLk⟩
  let k := Nat.find hex_k'
  have hk_spec := Nat.find_spec hex_k'
  have hk1 : 1 ≤ k := hk_spec.1
  have hLk_ge : (n : ℝ) / 4 ≤ ((L k).card : ℝ) := hk_spec.2
  have hk_le_m : k ≤ m := by
    rcases hex_k with ⟨k0, hk01, hk0m, hLk0⟩
    exact (Nat.find_min' hex_k' ⟨hk01, hLk0⟩).trans hk0m
  refine ⟨u, k, hk1, hk_le_m, hLk_ge, ?_⟩
  by_cases hk_eq1 : k = 1
  · rw [hk_eq1]
    have : (M 0).card = 1 := Finset.card_singleton u
    rw [show 1 - 1 = 0 by omega, this, Nat.cast_one]
    have : (17 : ℝ) ≤ n := by exact_mod_cast hn17
    linarith
  · have hk2 : 2 ≤ k := by omega
    have hLk_prev : ((L (k - 1)).card : ℝ) < (n : ℝ) / 4 := by
      by_contra hge
      push Not at hge
      exact Nat.find_min hex_k' (by omega : k - 1 < k) ⟨by omega, hge⟩
    have hMk2_lt : ((M (k - 2)).card : ℝ) < (n : ℝ) ^ (1 - c) / 4 := by
      have hdisj : Disjoint (M (k - 2)) (L k) := by
        rw [Finset.disjoint_left]
        intro x hxM hxL
        simp only [L, bfsShell, if_neg (by omega : k ≠ 0), Finset.mem_sdiff] at hxL
        exact hxL.2 (bfsBall_mono G (Finset.mem_univ u) (by omega) hxM)
      have hanti : ∀ x ∈ M (k - 2), ∀ y ∈ L k, ¬ G.Adj x y := by
        intro x hxM y hyL hxy
        simp only [L, bfsShell, if_neg (by omega : k ≠ 0), Finset.mem_sdiff] at hyL
        have hy_in : y ∈ M ((k - 2) + 1) := by
          change y ∈ closedNbrIn G Finset.univ (M (k - 2))
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨x, hxM, hxy⟩⟩
        exact hyL.2 (bfsBall_mono G (Finset.mem_univ u) (by omega) hy_in)
      rcases hcoh (M (k - 2)) (L k) hdisj hanti with h1 | h2
      · exact h1
      · linarith
    have hsub : M (k - 2) ⊆ M (k - 1) := bfsBall_mono G (Finset.mem_univ u) (by omega)
    have hsplit : (L (k - 1)).card + (M (k - 2)).card = (M (k - 1)).card := by
      have hsubeq : k - 1 - 1 = k - 2 := by omega
      simp only [L, bfsShell, if_neg (by omega : k - 1 ≠ 0), hsubeq]
      exact Finset.card_sdiff_add_card_eq_card hsub
    have hsplitR : ((L (k - 1)).card : ℝ) + ((M (k - 2)).card : ℝ) = ((M (k - 1)).card : ℝ) := by
      exact_mod_cast hsplit
    linarith

/-- Simplified Section 5: directly construct a 2-multicovering `(H₁, H₂, B)` with disjoint
anticomplete hearts of radius `≤ m - 1` and `≤ m`, and common base `|B| ≥ n / 16`. -/
private lemma exists_multicovering2 {V : Type*} [Fintype V] (G : SimpleGraph V)
    {m : ℕ} (hm : 2 ≤ m) {η : ℝ} (hη : 0 < η) (hη140 : η ≤ 1 / 140)
    (hsp : IsSparse G η)
    (hcoh : IsCoherent G (η * (Fintype.card V : ℝ) ^ (1 - 1 / (m : ℝ))) (η * Fintype.card V))
    (hn2 : 2 ≤ Fintype.card V) :
    ∃ (u₁ u₂ : V) (H₁ H₂ B : Finset V),
      Disjoint H₁ H₂ ∧ Disjoint H₁ B ∧ Disjoint H₂ B ∧
      (∀ x ∈ H₁, ∀ y ∈ H₂, ¬ G.Adj x y) ∧
      u₁ ∈ H₁ ∧ (∀ v ∈ H₁, v ∈ bfsBall G H₁ u₁ (m - 1)) ∧
      u₂ ∈ H₂ ∧ (∀ v ∈ H₂, v ∈ bfsBall G H₂ u₂ m) ∧
      (∀ v ∈ B, ∃ x ∈ H₁, G.Adj x v) ∧ (∀ v ∈ B, ∃ x ∈ H₂, G.Adj x v) ∧
      (Fintype.card V : ℝ) / 16 ≤ B.card := by
  let n : ℕ := Fintype.card V
  let c : ℝ := 1 / (m : ℝ)
  have hbig : 1 < η * (n : ℝ) := big_of_sparse_coherent hm hη (by linarith) hsp hcoh hn2
  have hn140 : 140 ≤ n := by
    have : (140 : ℝ) < n := by nlinarith
    have : 140 < n := Nat.cast_lt.mp this
    omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpow_le_n : (n : ℝ) ^ (1 - c) ≤ n := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hc0 : 0 ≤ c := by positivity
    calc (n : ℝ) ^ (1 - c) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = n := Real.rpow_one _
  have hηn_le : η * (n : ℝ) ≤ (n : ℝ) / 140 := by nlinarith
  have hcoh14 : IsCoherent G ((n : ℝ) ^ (1 - c) / 4) ((n : ℝ) / 4) := by
    intro A B hdisj hanti
    rcases hcoh A B hdisj hanti with h1 | h2
    · left
      have : η * (n : ℝ) ^ (1 - c) ≤ (n : ℝ) ^ (1 - c) / 4 := by
        have hnn : 0 ≤ (n : ℝ) ^ (1 - c) := Real.rpow_nonneg hn_pos.le _
        nlinarith
      linarith
    · right
      have h2' : (B.card : ℝ) < η * (n : ℝ) := h2
      linarith
  -- First smallrad on G
  obtain ⟨u₁, k₁, hk1_pos, hk1_le, hLk1_ge, hMk1_le⟩ := smallrad G hm (by omega) hcoh14
  -- Note k₁ ≥ 2 because η < 1/4
  have hk1_ge2 : 2 ≤ k₁ := by
    by_contra hlt
    have hk1_eq : k₁ = 1 := by omega
    have hsub : bfsShell G Finset.univ u₁ 1 ⊆ Finset.univ.filter (G.Adj u₁) := by
      intro w hw
      obtain ⟨x, hx, hxw⟩ := bfsShell_covers G (Finset.mem_univ u₁) 0 w hw
      have hxu : x = u₁ := Finset.mem_singleton.mp hx
      subst hxu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩
    have hcard_le : ((bfsShell G Finset.univ u₁ 1).card : ℝ) ≤
        ((Finset.univ.filter (G.Adj u₁)).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hspu : ((Finset.univ.filter (G.Adj u₁)).card : ℝ) < η * (n : ℝ) := hsp u₁
    have hLk1' : (n : ℝ) / 4 ≤ ((bfsShell G Finset.univ u₁ 1).card : ℝ) := by
      rw [hk1_eq] at hLk1_ge; exact hLk1_ge
    linarith
  -- Minimize penultimate shell covering ≥ n / 4 vertices of shell k₁
  obtain ⟨L'pen, hL'pen_sub, hB1_ge, hB1_lt⟩ := exists_minimal_cover hsp
    (bfsShell G Finset.univ u₁ (k₁ - 1)) (bfsShell G Finset.univ u₁ k₁)
    (by positivity : (0 : ℝ) < (n : ℝ) / 4) (by
      refine hLk1_ge.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
      intro w hw
      rw [Finset.mem_filter]
      refine ⟨hw, ?_⟩
      have heq : (k₁ - 1) + 1 = k₁ := by omega
      rw [← heq] at hw
      exact bfsShell_covers G (Finset.mem_univ u₁) (k₁ - 1) w hw)
  let B₁ : Finset V := (bfsShell G Finset.univ u₁ k₁).filter (fun w => ∃ u ∈ L'pen, G.Adj u w)
  let H₁ : Finset V := bfsBall G Finset.univ u₁ (k₁ - 2) ∪ L'pen
  have hH1_sub_ball : H₁ ⊆ bfsBall G Finset.univ u₁ (k₁ - 1) := by
    apply Finset.union_subset
    · exact bfsBall_mono G (Finset.mem_univ u₁) (by omega)
    · exact hL'pen_sub.trans (bfsShell_subset_ball G Finset.univ u₁ (k₁ - 1))
  have hu1_H1 : u₁ ∈ H₁ := Finset.mem_union_left _
    (bfsBall_mono G (Finset.mem_univ u₁) (Nat.zero_le _) (Finset.mem_singleton_self u₁))
  -- Check radius of H₁ from u₁ inside G[H₁] is ≤ k₁ - 1 ≤ m - 1
  have hH1_rad : ∀ v ∈ H₁, v ∈ bfsBall G H₁ u₁ (m - 1) := by
    have hball_eq : ∀ d ≤ k₁ - 2, bfsBall G Finset.univ u₁ d ⊆ bfsBall G H₁ u₁ d := by
      intro d
      induction d with
      | zero => intro _; exact Subset.refl _
      | succ d ih =>
        intro hd v hv
        have hvH1 : v ∈ H₁ := Finset.mem_union_left _
          (bfsBall_mono G (Finset.mem_univ u₁) (by omega) hv)
        change v ∈ closedNbrIn G Finset.univ (bfsBall G Finset.univ u₁ d) at hv
        rw [closedNbrIn, Finset.mem_filter] at hv
        change v ∈ closedNbrIn G H₁ (bfsBall G H₁ u₁ d)
        rw [closedNbrIn, Finset.mem_filter]
        refine ⟨hvH1, ?_⟩
        rcases hv.2 with hvB | ⟨x, hxB, hxv⟩
        · exact Or.inl (ih (by omega) hvB)
        · exact Or.inr ⟨x, ih (by omega) hxB, hxv⟩
    intro v hv
    refine bfsBall_mono G hu1_H1 (show k₁ - 1 ≤ m - 1 by omega) ?_
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact bfsBall_mono G hu1_H1 (by omega) (hball_eq (k₁ - 2) le_rfl hv1)
    · have hcov := bfsShell_covers G (Finset.mem_univ u₁) (k₁ - 2) v
        (by rw [show (k₁ - 2) + 1 = k₁ - 1 by omega]; exact hL'pen_sub hv2)
      rcases hcov with ⟨x, hxsh, hxv⟩
      have hxB : x ∈ bfsBall G H₁ u₁ (k₁ - 2) :=
        hball_eq (k₁ - 2) le_rfl (bfsShell_subset_ball G Finset.univ u₁ (k₁ - 2) hxsh)
      rw [show k₁ - 1 = (k₁ - 2) + 1 by omega]
      change v ∈ closedNbrIn G H₁ (bfsBall G H₁ u₁ (k₁ - 2))
      exact Finset.mem_filter.mpr ⟨hv, Or.inr ⟨x, hxB, hxv⟩⟩
  -- Define W = univ \ (bfsBall u₁ (k₁ - 1) ∪ B₁): disjoint from H₁ ∪ B₁, anticomplete to H₁, |W| ≥ n / 8
  let W : Finset V := Finset.univ \ (bfsBall G Finset.univ u₁ (k₁ - 1) ∪ B₁)
  have hW_size : (n : ℝ) / 8 ≤ W.card := by
    have hU_le : (bfsBall G Finset.univ u₁ (k₁ - 1) ∪ B₁).card ≤
        (bfsBall G Finset.univ u₁ (k₁ - 1)).card + B₁.card := Finset.card_union_le _ _
    have hU_leR : ((bfsBall G Finset.univ u₁ (k₁ - 1) ∪ B₁).card : ℝ) ≤
        ((bfsBall G Finset.univ u₁ (k₁ - 1)).card : ℝ) + (B₁.card : ℝ) := by exact_mod_cast hU_le
    have hsplit : W.card + (bfsBall G Finset.univ u₁ (k₁ - 1) ∪ B₁).card = n :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
    have hsplitR : (W.card : ℝ) + ((bfsBall G Finset.univ u₁ (k₁ - 1) ∪ B₁).card : ℝ) = n := by
      exact_mod_cast hsplit
    have hB1_lt' : (B₁.card : ℝ) < (n : ℝ) / 4 + η * (n : ℝ) := hB1_lt
    have hMk1_le' : ((bfsBall G Finset.univ u₁ (k₁ - 1)).card : ℝ) ≤ (n : ℝ) / 2 := hMk1_le
    linarith
  have hW_ge17 : 17 ≤ W.card := by
    have h1 : (17 : ℝ) < W.card := by
      have : (140 : ℝ) ≤ n := by exact_mod_cast hn140
      linarith
    exact le_of_lt (Nat.cast_lt.mp h1)
  have hW_disj_H1 : Disjoint H₁ W := by
    rw [Finset.disjoint_left]
    intro x hxH hxW
    exact (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_left _ (hH1_sub_ball hxH))
  have hW_disj_B1 : Disjoint B₁ W := by
    rw [Finset.disjoint_left]
    intro x hxB hxW
    exact (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_right _ hxB)
  have hH1_disj_B1 : Disjoint H₁ B₁ := by
    rw [Finset.disjoint_left]
    intro x hxH hxB
    have hxB_sh : x ∈ bfsShell G Finset.univ u₁ k₁ := (Finset.mem_filter.mp hxB).1
    simp only [bfsShell, if_neg (by omega : k₁ ≠ 0), Finset.mem_sdiff] at hxB_sh
    exact hxB_sh.2 (hH1_sub_ball hxH)
  have hH1_anti_W : ∀ x ∈ H₁, ∀ w ∈ W, ¬ G.Adj x w := by
    intro x hxH w hwW hxw
    have hwNot : w ∉ bfsBall G Finset.univ u₁ (k₁ - 1) ∪ B₁ := (Finset.mem_sdiff.mp hwW).2
    rcases Finset.mem_union.mp hxH with hx1 | hx2
    · have hw_in : w ∈ bfsBall G Finset.univ u₁ (k₁ - 1) := by
        rw [show k₁ - 1 = (k₁ - 2) + 1 by omega]
        change w ∈ closedNbrIn G Finset.univ (bfsBall G Finset.univ u₁ (k₁ - 2))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨x, hx1, hxw⟩⟩
      exact hwNot (Finset.mem_union_left _ hw_in)
    · have hw_in : w ∈ bfsBall G Finset.univ u₁ k₁ := by
        rw [show k₁ = (k₁ - 1) + 1 by omega]
        change w ∈ closedNbrIn G Finset.univ (bfsBall G Finset.univ u₁ (k₁ - 1))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Or.inr ⟨x, bfsShell_subset_ball G Finset.univ u₁ (k₁ - 1) (hL'pen_sub hx2), hxw⟩⟩
      have hw_not_prev : w ∉ bfsBall G Finset.univ u₁ (k₁ - 1) :=
        fun h => hwNot (Finset.mem_union_left _ h)
      have hw_sh : w ∈ bfsShell G Finset.univ u₁ k₁ := by
        simp only [bfsShell, if_neg (by omega : k₁ ≠ 0), Finset.mem_sdiff]
        exact ⟨hw_in, hw_not_prev⟩
      exact hwNot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw_sh, x, hx2, hxw⟩))
  -- Apply smallrad to G[W]
  have hcardW : Fintype.card (W : Set V) = W.card := Fintype.card_coe W
  have hcohW : IsCoherent (G.induce (W : Set V))
      ((Fintype.card (W : Set V) : ℝ) ^ (1 - c) / 4) ((Fintype.card (W : Set V) : ℝ) / 4) := by
    intro A B hdisj hanti
    rw [hcardW]
    let A' := A.map ⟨Subtype.val, Subtype.val_injective⟩
    let B' := B.map ⟨Subtype.val, Subtype.val_injective⟩
    have hdisj' : Disjoint A' B' := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rw [Finset.mem_map] at hxA hxB
      rcases hxA with ⟨a, ha, rfl⟩
      rcases hxB with ⟨b, hb, hba⟩
      exact Finset.disjoint_left.mp hdisj ha (Subtype.ext hba ▸ hb)
    have hanti' : ∀ x ∈ A', ∀ y ∈ B', ¬ G.Adj x y := by
      intro x hxA y hyB
      rw [Finset.mem_map] at hxA hyB
      rcases hxA with ⟨a, ha, rfl⟩
      rcases hyB with ⟨b, hb, rfl⟩
      exact hanti a ha b hb
    have hW_pos : (0 : ℝ) < W.card := Nat.cast_pos.mpr (by omega)
    have hc_le1 : c ≤ 1 := by
      dsimp [c]
      rw [div_le_one (by positivity)]
      exact_mod_cast (by omega : 1 ≤ m)
    have hc0 : 0 ≤ c := by positivity
    have hpowW : (n : ℝ) ^ (1 - c) ≤ 8 * (W.card : ℝ) ^ (1 - c) := by
      have h1 : ((n : ℝ) / 8) ^ (1 - c) ≤ (W.card : ℝ) ^ (1 - c) :=
        Real.rpow_le_rpow (by positivity) hW_size (by linarith)
      rw [Real.div_rpow hn_pos.le (by norm_num)] at h1
      have h8pow : (8 : ℝ) ^ (1 - c) ≤ 8 := by
        calc (8 : ℝ) ^ (1 - c) ≤ (8 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 8 := Real.rpow_one _
      have h2 : (n : ℝ) ^ (1 - c) ≤ (W.card : ℝ) ^ (1 - c) * (8 : ℝ) ^ (1 - c) :=
        (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mp h1
      have h3 : (W.card : ℝ) ^ (1 - c) * (8 : ℝ) ^ (1 - c) ≤ 8 * (W.card : ℝ) ^ (1 - c) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right h8pow (Real.rpow_nonneg hW_pos.le _)
      linarith
    rcases hcoh A' B' hdisj' hanti' with h1 | h2
    · left
      rw [Finset.card_map] at h1
      have : η * (n : ℝ) ^ (1 - c) ≤ (W.card : ℝ) ^ (1 - c) / 4 := by
        have h1' : η * (n : ℝ) ^ (1 - c) ≤ η * (8 * (W.card : ℝ) ^ (1 - c)) :=
          mul_le_mul_of_nonneg_left hpowW hη.le
        have h2' : η * (8 * (W.card : ℝ) ^ (1 - c)) ≤ (W.card : ℝ) ^ (1 - c) / 4 := by
          have hnn : 0 ≤ (W.card : ℝ) ^ (1 - c) := Real.rpow_nonneg hW_pos.le _
          nlinarith
        linarith
      linarith
    · right
      rw [Finset.card_map] at h2
      have h2' : (B.card : ℝ) < η * (n : ℝ) := h2
      linarith
  obtain ⟨u₂w, k₂, hk2_pos, hk2_le, hLk2_ge, _⟩ :=
    smallrad (G.induce (W : Set V)) hm (by rw [hcardW]; exact hW_ge17) hcohW
  let embW : (W : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let H₂ : Finset V := (bfsBall (G.induce (W : Set V)) Finset.univ u₂w (k₂ - 1)).map embW
  let B₂ : Finset V := (bfsShell (G.induce (W : Set V)) Finset.univ u₂w k₂).map embW
  let u₂ : V := u₂w.1
  have hH2_sub_W : H₂ ⊆ W := by
    intro x hx; rw [Finset.mem_map] at hx; rcases hx with ⟨y, _, rfl⟩; exact y.2
  have hB2_sub_W : B₂ ⊆ W := by
    intro x hx; rw [Finset.mem_map] at hx; rcases hx with ⟨y, _, rfl⟩; exact y.2
  have hH2_disj_B2 : Disjoint H₂ B₂ := by
    rw [Finset.disjoint_left]
    intro x hxH hxB
    rw [Finset.mem_map] at hxH hxB
    rcases hxH with ⟨y, hy, rfl⟩
    rcases hxB with ⟨z, hz, hzy⟩
    have hzeq : z = y := Subtype.ext hzy
    subst hzeq
    simp only [bfsShell, if_neg (by omega : k₂ ≠ 0), Finset.mem_sdiff] at hz
    exact hz.2 hy
  have hB2_ge : (n : ℝ) / 32 ≤ B₂.card := by
    rw [Finset.card_map]
    rw [hcardW] at hLk2_ge
    linarith
  have hu2_H2 : u₂ ∈ H₂ := Finset.mem_map.mpr
    ⟨u₂w, bfsBall_mono (G.induce (W : Set V)) (Finset.mem_univ u₂w) (Nat.zero_le _)
      (Finset.mem_singleton_self u₂w), rfl⟩
  -- Every v ∈ H₂ is in bfsBall G H₂ u₂ (k₂ - 1) ⊆ bfsBall G H₂ u₂ (m - 1)
  have hH2_rad : ∀ v ∈ H₂, v ∈ bfsBall G H₂ u₂ (m - 1) := by
    have hlift : ∀ d ≤ k₂ - 1,
        (bfsBall (G.induce (W : Set V)) Finset.univ u₂w d).map embW ⊆ bfsBall G H₂ u₂ d := by
      intro d
      induction d with
      | zero =>
        intro _ v hv
        simp only [bfsBall] at hv
        exact hv
      | succ d ih =>
        intro hd v hv
        rw [Finset.mem_map] at hv
        rcases hv with ⟨y, hy, rfl⟩
        have hvH2 : y.1 ∈ H₂ := Finset.mem_map.mpr
          ⟨y, bfsBall_mono (G.induce (W : Set V)) (Finset.mem_univ u₂w) (by omega) hy, rfl⟩
        have hy' := (mem_closedNbrIn (G.induce (W : Set V)) Finset.univ
          (bfsBall (G.induce (W : Set V)) Finset.univ u₂w d) y).mp hy
        change y.1 ∈ closedNbrIn G H₂ (bfsBall G H₂ u₂ d)
        rw [mem_closedNbrIn]
        refine ⟨hvH2, ?_⟩
        rcases hy'.2 with hyB | ⟨x, hxB, hxy⟩
        · exact Or.inl (ih (by omega) (Finset.mem_map.mpr ⟨y, hyB, rfl⟩))
        · exact Or.inr ⟨x.1, ih (by omega) (Finset.mem_map.mpr ⟨x, hxB, rfl⟩), hxy⟩
    intro v hv
    exact bfsBall_mono G hu2_H2 (by omega) (hlift (k₂ - 1) le_rfl hv)
  have hH2_cov_B2 : ∀ v ∈ B₂, ∃ x ∈ H₂, G.Adj x v := by
    intro v hv
    rw [Finset.mem_map] at hv
    rcases hv with ⟨y, hy, rfl⟩
    have heq : (k₂ - 1) + 1 = k₂ := by omega
    rw [← heq] at hy
    obtain ⟨x, hx, hxy⟩ := bfsShell_covers (G.induce (W : Set V)) (Finset.mem_univ u₂w) (k₂ - 1) y hy
    exact ⟨x.1, Finset.mem_map.mpr ⟨x, bfsShell_subset_ball _ _ _ _ hx, rfl⟩, hxy⟩
  -- Split B₁ into vertices with a neighbor in H₂ vs without
  let B1_hit : Finset V := B₁.filter (fun v => ∃ x ∈ H₂, G.Adj x v)
  let B1_miss : Finset V := B₁.filter (fun v => ¬ ∃ x ∈ H₂, G.Adj x v)
  have hB1_split : (B1_hit.card : ℝ) + (B1_miss.card : ℝ) = (B₁.card : ℝ) := by
    have hdisj_hm : Disjoint B1_hit B1_miss := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_filter.mp hv2).2 (Finset.mem_filter.mp hv1).2
    have hunion_hm : B1_hit ∪ B1_miss = B₁ := by
      ext v
      simp only [Finset.mem_union, B1_hit, B1_miss, Finset.mem_filter]
      by_cases h : ∃ x ∈ H₂, G.Adj x v
      · simp [h]
      · simp [h]
    have hcard_hm : B1_hit.card + B1_miss.card = B₁.card := by
      rw [← Finset.card_union_of_disjoint hdisj_hm, hunion_hm]
    exact_mod_cast hcard_hm
  by_cases hhit : (n : ℝ) / 8 ≤ B1_hit.card
  · -- Case A: H₁ and H₂ both cover B1_hit (size ≥ n / 8 ≥ n / 16)!
    refine ⟨u₁, u₂, H₁, H₂, B1_hit,
      hW_disj_H1.mono_right hH2_sub_W,
      hH1_disj_B1.mono_right (Finset.filter_subset _ _),
      (hW_disj_B1.symm.mono hH2_sub_W (Finset.filter_subset _ _)),
      fun x hx y hy => hH1_anti_W x hx y (hH2_sub_W hy),
      hu1_H1, hH1_rad, hu2_H2,
      fun v hv => bfsBall_mono G hu2_H2 (by omega) (hH2_rad v hv),
      fun v hv => ?_,
      fun v hv => (Finset.mem_filter.mp hv).2,
      by linarith⟩
    obtain ⟨x, hxL, hxv⟩ := (Finset.mem_filter.mp (Finset.filter_subset _ _ hv)).2
    exact ⟨x, Finset.mem_union_right _ hxL, hxv⟩
  · -- Case B: |B1_miss| ≥ n / 8; extend H₂ to H₂ ∪ B₂ and restrict to Y = neighbors of B₂ in B1_miss!
    have hmiss_ge : (n : ℝ) / 8 ≤ B1_miss.card := by
      have hB1_ge' : (n : ℝ) / 4 ≤ (B₁.card : ℝ) := hB1_ge
      linarith
    let Y : Finset V := B1_miss.filter (fun v => ∃ x ∈ B₂, G.Adj x v)
    have hrem_lt : ((B1_miss \ Y).card : ℝ) < (n : ℝ) / 16 := by
      have hdisj : Disjoint (B1_miss \ Y) B₂ :=
        (hW_disj_B1.mono (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) hB2_sub_W)
      have hanti : ∀ x ∈ B1_miss \ Y, ∀ y ∈ B₂, ¬ G.Adj x y := by
        intro x hx y hy hxy
        rw [Finset.mem_sdiff] at hx
        exact hx.2 (Finset.mem_filter.mpr ⟨hx.1, y, hy, hxy.symm⟩)
      rcases hcoh (B1_miss \ Y) B₂ hdisj hanti with h1 | h2
      · have h1' : ((B1_miss \ Y).card : ℝ) < η * (n : ℝ) ^ (1 - c) := h1
        have hle : η * (n : ℝ) ^ (1 - c) ≤ η * (n : ℝ) := mul_le_mul_of_nonneg_left hpow_le_n hη.le
        linarith
      · have h2' : (B₂.card : ℝ) < η * (n : ℝ) := h2
        linarith
    have hY_ge : (n : ℝ) / 16 ≤ Y.card := by
      have hsplit : (B1_miss \ Y).card + Y.card = B1_miss.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      have hsplitR : ((B1_miss \ Y).card : ℝ) + (Y.card : ℝ) = (B1_miss.card : ℝ) := by
        exact_mod_cast hsplit
      linarith
    have hH2B2_sub_W : H₂ ∪ B₂ ⊆ W := Finset.union_subset hH2_sub_W hB2_sub_W
    have hY_sub_B1 : Y ⊆ B₁ := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    refine ⟨u₁, u₂, H₁, H₂ ∪ B₂, Y,
      hW_disj_H1.mono_right hH2B2_sub_W,
      hH1_disj_B1.mono_right hY_sub_B1,
      hW_disj_B1.symm.mono hH2B2_sub_W hY_sub_B1,
      fun x hx y hy => hH1_anti_W x hx y (hH2B2_sub_W hy),
      hu1_H1, hH1_rad,
      Finset.mem_union_left _ hu2_H2, ?_,
      fun v hv => ?_,
      fun v hv => ?_,
      hY_ge⟩
    · intro v hv
      have hu2_in : u₂ ∈ H₂ ∪ B₂ := Finset.mem_union_left _ hu2_H2
      rcases Finset.mem_union.mp hv with hvH2 | hvB2
      · exact bfsBall_mono G hu2_in (by omega)
          (bfsBall_mono_set G Finset.subset_union_left u₂ (m - 1) (hH2_rad v hvH2))
      · obtain ⟨x, hxH2, hxv⟩ := hH2_cov_B2 v hvB2
        have hxB : x ∈ bfsBall G (H₂ ∪ B₂) u₂ (m - 1) :=
          bfsBall_mono_set G Finset.subset_union_left u₂ (m - 1) (hH2_rad x hxH2)
        rw [show m = (m - 1) + 1 by omega]
        change v ∈ closedNbrIn G (H₂ ∪ B₂) (bfsBall G (H₂ ∪ B₂) u₂ (m - 1))
        exact Finset.mem_filter.mpr ⟨hv, Or.inr ⟨x, hxB, hxv⟩⟩
    · obtain ⟨x, hxL, hxv⟩ := (Finset.mem_filter.mp (hY_sub_B1 hv)).2
      exact ⟨x, Finset.mem_union_right _ hxL, hxv⟩
    · obtain ⟨x, hxB2, hxv⟩ := (Finset.mem_filter.mp hv).2
      exact ⟨x, Finset.mem_union_right _ hxB2, hxv⟩

/-- Simplified Section 6: convert a 2-multicovering into a pair of common-apex levellings
ready for `getpath2_common_apex`. -/
private lemma exists_pair_levellings {V : Type*} [Fintype V] (G : SimpleGraph V)
    {m : ℕ} (hm : 2 ≤ m) {η : ℝ} (hη : 0 < η) (hη140 : η ≤ 1 / 140)
    (hηd : η < 1 / (64 * (m : ℝ) * (2 * (m : ℝ) + 2)))
    (hsp : IsSparse G η)
    (hcoh : IsCoherent G (η * (Fintype.card V : ℝ) ^ (1 - 1 / (m : ℝ))) (η * Fintype.card V))
    (hn2 : 2 ≤ Fintype.card V) :
    let d : ℝ := 1 / (64 * (m : ℝ) * (2 * (m : ℝ) + 2))
    ∃ (s t : ℕ) (ℒ₁ : Levelling G s) (ℒ₂ : Levelling G t),
      2 ≤ s ∧ s ≤ 2 * m ∧ 2 ≤ t ∧ t ≤ 2 * m + 2 ∧
      ℒ₁.apex = ℒ₂.apex ∧
      (∀ x ∈ ℒ₁.heart, x ∈ ℒ₂.heart → x = ℒ₁.apex) ∧
      Disjoint ℒ₁.heart ℒ₂.base ∧ Disjoint ℒ₂.heart ℒ₁.base ∧
      (∀ x ∈ ℒ₁.heart, x ≠ ℒ₁.apex → ∀ y ∈ ℒ₂.heart, y ≠ ℒ₂.apex → ¬ G.Adj x y) ∧
      (∀ i : Fin (s + 1), i.1 + 2 ≤ s → ∀ x ∈ ℒ₁.L i, ∀ y ∈ ℒ₂.base, ¬ G.Adj x y) ∧
      d * Fintype.card V ≤ (ℒ₁.base).card ∧ d * Fintype.card V ≤ (ℒ₂.base).card := by
  let n : ℕ := Fintype.card V
  let d : ℝ := 1 / (64 * (m : ℝ) * (2 * (m : ℝ) + 2))
  have hbig : 1 < η * (n : ℝ) := big_of_sparse_coherent hm hη (by linarith) hsp hcoh hn2
  have hn140 : 140 ≤ n := by
    have : (140 : ℝ) < n := by nlinarith
    have : 140 < n := Nat.cast_lt.mp this
    omega
  obtain ⟨u₁, u₂, H₁, H₂, B, hdisj12, hdisj1B, hdisj2B, hanti12, hu1, hrad1, hu2, hrad2,
    hcov1, hcov2, hBge⟩ := exists_multicovering2 G hm hη hη140 hsp hcoh hn2
  have hB_posR : (0 : ℝ) < B.card := by
    have h140 : (140 : ℝ) ≤ n := by exact_mod_cast hn140
    have hBge' : (n : ℝ) / 16 ≤ B.card := hBge
    linarith
  have hBne : B.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hB_posR)
  obtain ⟨a, haB⟩ := hBne
  let B₀ : Finset V := B.erase a
  have hB0_ge : (n : ℝ) / 32 ≤ B₀.card := by
    have h1 : B₀.card + 1 = B.card := by
      rw [Finset.card_erase_of_mem haB]
      have : 1 ≤ B.card := Finset.card_pos.mpr ⟨a, haB⟩
      omega
    have h1R : (B₀.card : ℝ) + 1 = (B.card : ℝ) := by exact_mod_cast h1
    have h140 : (140 : ℝ) ≤ n := by exact_mod_cast hn140
    have hBge' : (n : ℝ) / 16 ≤ B.card := hBge
    linarith
  let H1' : Finset V := insert a H₁
  let H2' : Finset V := insert a H₂
  have haH1' : a ∈ H1' := Finset.mem_insert_self a H₁
  have haH2' : a ∈ H2' := Finset.mem_insert_self a H₂
  have hH1'_rad : ∀ v ∈ H1', v ∈ bfsBall G H1' a (2 * m - 1) := by
    obtain ⟨x₁, hx1, hxa1⟩ := hcov1 a haB
    have hx1_in : x₁ ∈ H1' := Finset.mem_insert_of_mem hx1
    have hu1_in : u₁ ∈ H1' := Finset.mem_insert_of_mem hu1
    have hx1_1 : x₁ ∈ bfsBall G H1' a 1 := by
      change x₁ ∈ closedNbrIn G H1' {a}
      exact Finset.mem_filter.mpr ⟨hx1_in, Or.inr ⟨a, Finset.mem_singleton_self a, hxa1.symm⟩⟩
    have hu1_x1 : u₁ ∈ bfsBall G H1' x₁ (m - 1) :=
      bfsBall_mono_set G (Finset.subset_insert a H₁) x₁ (m - 1)
        (bfsBall_symm G (m - 1) u₁ x₁ hu1 hx1 (hrad1 x₁ hx1))
    have hu1_a : u₁ ∈ bfsBall G H1' a m := by
      have := bfsBall_trans G haH1' hx1_in 1 (m - 1) hx1_1 u₁ hu1_x1
      rwa [show 1 + (m - 1) = m by omega] at this
    intro v hv
    rcases Finset.mem_insert.mp hv with hv_eq | hvH1
    · rw [hv_eq]
      exact bfsBall_mono G haH1' (Nat.zero_le _) (Finset.mem_singleton_self a)
    · have hv_u1 : v ∈ bfsBall G H1' u₁ (m - 1) :=
        bfsBall_mono_set G (Finset.subset_insert a H₁) u₁ (m - 1) (hrad1 v hvH1)
      have := bfsBall_trans G haH1' hu1_in m (m - 1) hu1_a v hv_u1
      rwa [show m + (m - 1) = 2 * m - 1 by omega] at this
  have hH2'_rad : ∀ v ∈ H2', v ∈ bfsBall G H2' a (2 * m + 1) := by
    obtain ⟨x₂, hx2, hxa2⟩ := hcov2 a haB
    have hx2_in : x₂ ∈ H2' := Finset.mem_insert_of_mem hx2
    have hu2_in : u₂ ∈ H2' := Finset.mem_insert_of_mem hu2
    have hx2_1 : x₂ ∈ bfsBall G H2' a 1 := by
      change x₂ ∈ closedNbrIn G H2' {a}
      exact Finset.mem_filter.mpr ⟨hx2_in, Or.inr ⟨a, Finset.mem_singleton_self a, hxa2.symm⟩⟩
    have hu2_x2 : u₂ ∈ bfsBall G H2' x₂ m :=
      bfsBall_mono_set G (Finset.subset_insert a H₂) x₂ m
        (bfsBall_symm G m u₂ x₂ hu2 hx2 (hrad2 x₂ hx2))
    have hu2_a : u₂ ∈ bfsBall G H2' a (1 + m) :=
      bfsBall_trans G haH2' hx2_in 1 m hx2_1 u₂ hu2_x2
    intro v hv
    rcases Finset.mem_insert.mp hv with hv_eq | hvH2
    · rw [hv_eq]
      exact bfsBall_mono G haH2' (Nat.zero_le _) (Finset.mem_singleton_self a)
    · have hv_u2 : v ∈ bfsBall G H2' u₂ m :=
        bfsBall_mono_set G (Finset.subset_insert a H₂) u₂ m (hrad2 v hvH2)
      have := bfsBall_trans G haH2' hu2_in (1 + m) m hu2_a v hv_u2
      rwa [show 1 + m + m = 2 * m + 1 by omega] at this
  -- First pigeonhole: partition B₀ by minimum shell index in H1' (0..2*m-1)
  let P1 (k : Fin (2 * m)) : Finset V :=
    B₀.filter (fun v => (∃ x ∈ bfsShell G H1' a k.1, G.Adj x v) ∧
      ∀ j < k.1, ∀ x ∈ bfsShell G H1' a j, ¬ G.Adj x v)
  have hB0_cov1 : B₀ ⊆ Finset.univ.biUnion P1 := by
    intro v hv
    have hex : ∃ j, ∃ x ∈ bfsShell G H1' a j, G.Adj x v := by
      obtain ⟨x, hxH1, hxv⟩ := hcov1 v (Finset.mem_of_mem_erase hv)
      have hxB : x ∈ bfsBall G H1' a (2 * m - 1) := hH1'_rad x (Finset.mem_insert_of_mem hxH1)
      rw [← biUnion_bfsShell_eq_ball G haH1' (2 * m - 1), Finset.mem_biUnion] at hxB
      rcases hxB with ⟨j, _, hxj⟩
      exact ⟨j, x, hxj, hxv⟩
    let j0 := Nat.find hex
    have hj0_spec := Nat.find_spec hex
    have hj0_lt : j0 < 2 * m := by
      obtain ⟨x, hxH1, hxv⟩ := hcov1 v (Finset.mem_of_mem_erase hv)
      have hxB : x ∈ bfsBall G H1' a (2 * m - 1) := hH1'_rad x (Finset.mem_insert_of_mem hxH1)
      rw [← biUnion_bfsShell_eq_ball G haH1' (2 * m - 1), Finset.mem_biUnion] at hxB
      rcases hxB with ⟨j, hjr, hxj⟩
      rw [Finset.mem_range] at hjr
      have hle := Nat.find_min' hex ⟨x, hxj, hxv⟩
      omega
    rw [Finset.mem_biUnion]
    refine ⟨⟨j0, hj0_lt⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hv, hj0_spec, fun j hj x hxj hxv => ?_⟩⟩
    exact Nat.find_min hex hj ⟨x, hxj, hxv⟩
  have hex_k1 : ∃ k₁ : Fin (2 * m), (n : ℝ) / (64 * (m : ℝ)) ≤ ((P1 k₁).card : ℝ) := by
    by_contra hno
    push Not at hno
    have h1 : B₀.card ≤ ∑ k : Fin (2 * m), (P1 k).card :=
      (Finset.card_le_card hB0_cov1).trans Finset.card_biUnion_le
    have h1R : (B₀.card : ℝ) ≤ ∑ k : Fin (2 * m), ((P1 k).card : ℝ) := by exact_mod_cast h1
    have h2 : ∑ k : Fin (2 * m), ((P1 k).card : ℝ) < ((2 * m : ℕ) : ℝ) * ((n : ℝ) / (64 * (m : ℝ))) := by
      calc ∑ k : Fin (2 * m), ((P1 k).card : ℝ)
          < ∑ _k : Fin (2 * m), ((n : ℝ) / (64 * (m : ℝ))) := by
            apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
            intro k _; exact hno k
        _ = ((2 * m : ℕ) : ℝ) * ((n : ℝ) / (64 * (m : ℝ))) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hm_posR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have heq : ((2 * m : ℕ) : ℝ) * ((n : ℝ) / (64 * (m : ℝ))) = (n : ℝ) / 32 := by
      push_cast; field_simp; ring
    linarith
  obtain ⟨k₁, hk1_ge⟩ := hex_k1
  -- Second pigeonhole: partition B₀' = P1 k₁ by minimum shell index in H2' (0..2*m+1)
  let B₀' : Finset V := P1 k₁
  let P2 (k : Fin (2 * m + 2)) : Finset V :=
    B₀'.filter (fun v => (∃ x ∈ bfsShell G H2' a k.1, G.Adj x v) ∧
      ∀ j < k.1, ∀ x ∈ bfsShell G H2' a j, ¬ G.Adj x v)
  have hB0'_cov2 : B₀' ⊆ Finset.univ.biUnion P2 := by
    intro v hv
    have hvB : v ∈ B := Finset.mem_of_mem_erase (Finset.filter_subset _ _ hv)
    have hex : ∃ j, ∃ x ∈ bfsShell G H2' a j, G.Adj x v := by
      obtain ⟨x, hxH2, hxv⟩ := hcov2 v hvB
      have hxB : x ∈ bfsBall G H2' a (2 * m + 1) := hH2'_rad x (Finset.mem_insert_of_mem hxH2)
      rw [← biUnion_bfsShell_eq_ball G haH2' (2 * m + 1), Finset.mem_biUnion] at hxB
      rcases hxB with ⟨j, _, hxj⟩
      exact ⟨j, x, hxj, hxv⟩
    let j0 := Nat.find hex
    have hj0_spec := Nat.find_spec hex
    have hj0_lt : j0 < 2 * m + 2 := by
      obtain ⟨x, hxH2, hxv⟩ := hcov2 v hvB
      have hxB : x ∈ bfsBall G H2' a (2 * m + 1) := hH2'_rad x (Finset.mem_insert_of_mem hxH2)
      rw [← biUnion_bfsShell_eq_ball G haH2' (2 * m + 1), Finset.mem_biUnion] at hxB
      rcases hxB with ⟨j, hjr, hxj⟩
      rw [Finset.mem_range] at hjr
      have hle := Nat.find_min' hex ⟨x, hxj, hxv⟩
      omega
    rw [Finset.mem_biUnion]
    refine ⟨⟨j0, hj0_lt⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hv, hj0_spec, fun j hj x hxj hxv => ?_⟩⟩
    exact Nat.find_min hex hj ⟨x, hxj, hxv⟩
  have hex_k2 : ∃ k₂ : Fin (2 * m + 2), d * (n : ℝ) ≤ ((P2 k₂).card : ℝ) := by
    by_contra hno
    push Not at hno
    have h1 : B₀'.card ≤ ∑ k : Fin (2 * m + 2), (P2 k).card :=
      (Finset.card_le_card hB0'_cov2).trans Finset.card_biUnion_le
    have h1R : (B₀'.card : ℝ) ≤ ∑ k : Fin (2 * m + 2), ((P2 k).card : ℝ) := by exact_mod_cast h1
    have h2 : ∑ k : Fin (2 * m + 2), ((P2 k).card : ℝ) < ((2 * m + 2 : ℕ) : ℝ) * (d * (n : ℝ)) := by
      calc ∑ k : Fin (2 * m + 2), ((P2 k).card : ℝ)
          < ∑ _k : Fin (2 * m + 2), (d * (n : ℝ)) := by
            apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
            intro k _; exact hno k
        _ = ((2 * m + 2 : ℕ) : ℝ) * (d * (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hm_posR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have h2m2 : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
    have heq : ((2 * m + 2 : ℕ) : ℝ) * (d * (n : ℝ)) = (n : ℝ) / (64 * (m : ℝ)) := by
      dsimp [d]; push_cast; field_simp
    linarith
  obtain ⟨k₂, hk2_ge⟩ := hex_k2
  -- Check k₁ ≥ 1 and k₂ ≥ 1 (otherwise base ⊆ N(a), impossible by η-sparsity)
  have hB1_ge_d : d * (n : ℝ) ≤ ((P1 k₁).card : ℝ) := by
    have hm_posR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hle : d * (n : ℝ) ≤ (n : ℝ) / (64 * (m : ℝ)) := by
      dsimp [d]
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : (0 : ℝ) ≤ (n : ℝ) * (64 * (m : ℝ)) := by positivity
      have h1 : (1 : ℝ) ≤ 2 * (m : ℝ) + 2 := by linarith
      nlinarith
    linarith
  have hk1_pos : 1 ≤ k₁.1 := by
    by_contra h0
    have h0' : k₁.1 = 0 := by omega
    have hsub : P1 k₁ ⊆ Finset.univ.filter (G.Adj a) := by
      intro v hv
      obtain ⟨x, hx, hxv⟩ := (Finset.mem_filter.mp hv).2.1
      rw [h0'] at hx
      have hxa : x = a := Finset.mem_singleton.mp hx
      subst hxa
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩
    have hle : ((P1 k₁).card : ℝ) ≤ ((Finset.univ.filter (G.Adj a)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hspa := hsp a
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have : η * (n : ℝ) < d * (n : ℝ) := mul_lt_mul_of_pos_right hηd hn_pos
    linarith
  have hk2_pos : 1 ≤ k₂.1 := by
    by_contra h0
    have h0' : k₂.1 = 0 := by omega
    have hsub : P2 k₂ ⊆ Finset.univ.filter (G.Adj a) := by
      intro v hv
      obtain ⟨x, hx, hxv⟩ := (Finset.mem_filter.mp hv).2.1
      rw [h0'] at hx
      have hxa : x = a := Finset.mem_singleton.mp hx
      subst hxa
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩
    have hle : ((P2 k₂).card : ℝ) ≤ ((Finset.univ.filter (G.Adj a)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hspa := hsp a
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have : η * (n : ℝ) < d * (n : ℝ) := mul_lt_mul_of_pos_right hηd hn_pos
    linarith
  -- Construct levellings ℒ₁ (height s = k₁ + 1) and ℒ₂ (height t = k₂ + 1)
  let s := k₁.1 + 1
  let t := k₂.1 + 1
  have hH1'_disj_B0 : Disjoint H1' B₀ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx0
    rcases Finset.mem_insert.mp hx1 with rfl | hxH1
    · exact (Finset.mem_erase.mp hx0).1 rfl
    · exact Finset.disjoint_left.mp hdisj1B hxH1 (Finset.mem_of_mem_erase hx0)
  have hH2'_disj_B0 : Disjoint H2' B₀ := by
    rw [Finset.disjoint_left]
    intro x hx2 hx0
    rcases Finset.mem_insert.mp hx2 with rfl | hxH2
    · exact (Finset.mem_erase.mp hx0).1 rfl
    · exact Finset.disjoint_left.mp hdisj2B hxH2 (Finset.mem_of_mem_erase hx0)
  let ℒ₁ : Levelling G s :=
    { L := fun i => if i.1 = s then P1 k₁ else bfsShell G H1' a i.1
      apex := a
      L_zero := by simp [s, bfsShell]
      disj := by
        intro i j hne
        by_cases his : i.1 = s
        · have hjs : j.1 < s := by have := j.2; have : i.1 ≠ j.1 := fun h => hne (Fin.ext h); omega
          simp only [if_pos his, if_neg (by omega : j.1 ≠ s)]
          exact (hH1'_disj_B0.mono (bfsShell_subset_ball G H1' a j.1 |>.trans (bfsBall_subset G haH1' _))
            (Finset.filter_subset _ _)).symm
        · by_cases hjs : j.1 = s
          · simp only [if_neg his, if_pos hjs]
            exact hH1'_disj_B0.mono (bfsShell_subset_ball G H1' a i.1 |>.trans (bfsBall_subset G haH1' _))
              (Finset.filter_subset _ _)
          · simp only [if_neg his, if_neg hjs]
            rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
            · exact bfsShell_disjoint G haH1' hlt
            · exact (bfsShell_disjoint G haH1' hgt).symm
      covers := by
        intro i v hv
        by_cases his : i.1 + 1 = s
        · simp only [Fin.val_succ, if_pos his] at hv
          simp only [Fin.val_castSucc, if_neg (by omega : i.1 ≠ s)]
          have hik : i.1 = k₁.1 := by omega
          rw [hik]
          exact (Finset.mem_filter.mp hv).2.1
        · simp only [Fin.val_succ, if_neg his] at hv
          simp only [Fin.val_castSucc, if_neg (by omega : i.1 ≠ s)]
          exact bfsShell_covers G haH1' i.1 v hv
      anti := by
        intro i j hij u hu v hv
        simp only [if_neg (by omega : i.1 ≠ s)] at hu
        by_cases hjs : j.1 = s
        · simp only [if_pos hjs] at hv
          exact (Finset.mem_filter.mp hv).2.2 i.1 (by omega) u hu
        · simp only [if_neg hjs] at hv
          exact bfsShell_anti G haH1' hij u hu v hv }
  let ℒ₂ : Levelling G t :=
    { L := fun i => if i.1 = t then P2 k₂ else bfsShell G H2' a i.1
      apex := a
      L_zero := by simp [t, bfsShell]
      disj := by
        intro i j hne
        by_cases hit : i.1 = t
        · have hjt : j.1 < t := by have := j.2; have : i.1 ≠ j.1 := fun h => hne (Fin.ext h); omega
          simp only [if_pos hit, if_neg (by omega : j.1 ≠ t)]
          exact (hH2'_disj_B0.mono (bfsShell_subset_ball G H2' a j.1 |>.trans (bfsBall_subset G haH2' _))
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).symm
        · by_cases hjt : j.1 = t
          · simp only [if_neg hit, if_pos hjt]
            exact hH2'_disj_B0.mono (bfsShell_subset_ball G H2' a i.1 |>.trans (bfsBall_subset G haH2' _))
              ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
          · simp only [if_neg hit, if_neg hjt]
            rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
            · exact bfsShell_disjoint G haH2' hlt
            · exact (bfsShell_disjoint G haH2' hgt).symm
      covers := by
        intro i v hv
        by_cases hit : i.1 + 1 = t
        · simp only [Fin.val_succ, if_pos hit] at hv
          simp only [Fin.val_castSucc, if_neg (by omega : i.1 ≠ t)]
          have hik : i.1 = k₂.1 := by omega
          rw [hik]
          exact (Finset.mem_filter.mp hv).2.1
        · simp only [Fin.val_succ, if_neg hit] at hv
          simp only [Fin.val_castSucc, if_neg (by omega : i.1 ≠ t)]
          exact bfsShell_covers G haH2' i.1 v hv
      anti := by
        intro i j hij u hu v hv
        simp only [if_neg (by omega : i.1 ≠ t)] at hu
        by_cases hjt : j.1 = t
        · simp only [if_pos hjt] at hv
          exact (Finset.mem_filter.mp hv).2.2 i.1 (by omega) u hu
        · simp only [if_neg hjt] at hv
          exact bfsShell_anti G haH2' hij u hu v hv }
  have hH1_heart_sub : ℒ₁.heart ⊆ H1' := by
    intro x hx
    rw [Levelling.heart, Finset.mem_biUnion] at hx
    rcases hx with ⟨i, _, hxi⟩
    simp only [ℒ₁, Fin.val_castSucc, if_neg (by omega : i.1 ≠ s)] at hxi
    exact bfsBall_subset G haH1' i.1 (bfsShell_subset_ball G H1' a i.1 hxi)
  have hH2_heart_sub : ℒ₂.heart ⊆ H2' := by
    intro x hx
    rw [Levelling.heart, Finset.mem_biUnion] at hx
    rcases hx with ⟨i, _, hxi⟩
    simp only [ℒ₂, Fin.val_castSucc, if_neg (by omega : i.1 ≠ t)] at hxi
    exact bfsBall_subset G haH2' i.1 (bfsShell_subset_ball G H2' a i.1 hxi)
  have hB1_eq : ℒ₁.base = P1 k₁ := by simp [Levelling.base, ℒ₁]
  have hB2_eq : ℒ₂.base = P2 k₂ := by simp [Levelling.base, ℒ₂]
  refine ⟨s, t, ℒ₁, ℒ₂, by omega, by have := k₁.2; omega, by omega, by have := k₂.2; omega,
    rfl, ?_, ?_, ?_, ?_, ?_, by rw [hB1_eq]; exact hB1_ge_d, by rw [hB2_eq]; exact hk2_ge⟩
  · intro x hx1 hx2
    have h1 := hH1_heart_sub hx1
    have h2 := hH2_heart_sub hx2
    rcases Finset.mem_insert.mp h1 with rfl | hxH1
    · rfl
    · rcases Finset.mem_insert.mp h2 with rfl | hxH2
      · rfl
      · exact (Finset.disjoint_left.mp hdisj12 hxH1 hxH2).elim
  · rw [hB2_eq]
    exact hH1'_disj_B0.mono hH1_heart_sub ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  · rw [hB1_eq]
    exact hH2'_disj_B0.mono hH2_heart_sub (Finset.filter_subset _ _)
  · intro x hx1 hxne y hx2 hyne
    have h1 := (Finset.mem_insert.mp (hH1_heart_sub hx1)).resolve_left hxne
    have h2 := (Finset.mem_insert.mp (hH2_heart_sub hx2)).resolve_left hyne
    exact hanti12 x h1 y h2
  · intro i hi x hx y hy
    simp only [ℒ₁, if_neg (by omega : i.1 ≠ s)] at hx
    rw [hB2_eq] at hy
    have hy1 : y ∈ P1 k₁ := (Finset.filter_subset _ _) hy
    exact (Finset.mem_filter.mp hy1).2.2 i.1 (by omega) x hx

/-- Main sparse theorem: every sufficiently sparse and coherent graph on `≥ 2` vertices contains
an induced odd hole of length `4 * m + 3`. -/
theorem sparse_coherent_has_odd_hole {m : ℕ} (hm : 2 ≤ m) :
    ∃ η : ℝ, 0 < η ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      2 ≤ Fintype.card V → IsSparse G η →
      IsCoherent G (η * (Fintype.card V : ℝ) ^ (1 - 1 / (m : ℝ))) (η * Fintype.card V) →
        HasInducedCycle G (4 * m + 3) := by
  let d : ℝ := 1 / (64 * (m : ℝ) * (2 * (m : ℝ) + 2))
  have hd_pos : 0 < d := by positivity
  let B : ℝ := (m + 2 : ℝ) ^ ((2 * m + 3) * (4 * m + 3))
  have hB_ge1 : 1 ≤ B := one_le_pow₀ (by linarith)
  let η : ℝ := min (1 / 140) (d / (4 * B))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη140 : η ≤ 1 / 140 := min_le_left _ _
  have hηB : η ≤ d / (4 * B) := min_le_right _ _
  have hηd : η < d := by
    have : d / (4 * B) < d := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  refine ⟨η, hη_pos, ?_⟩
  intro V _ G hn2 hsp hcoh
  obtain ⟨s, t, ℒ₁, ℒ₂, hs2, hsm, ht2, htm, hapex, hdisjH, hdisj12, hdisj21,
    hantiH, hantiE, hB1, hB2⟩ := exists_pair_levellings G hm hη_pos hη140 hηd hsp hcoh hn2
  let l : ℕ := 4 * m + 3 - (s + t)
  have hl1 : 1 ≤ l := by omega
  have hlen : l + s + t = 4 * m + 3 := by omega
  have hpow_le : (m + 2 : ℝ) ^ ((t + 1) * (l + t)) ≤ B := by
    have hexp : (t + 1) * (l + t) ≤ (2 * m + 3) * (4 * m + 3) :=
      Nat.mul_le_mul (by omega) (by omega)
    exact pow_le_pow_right₀ (by linarith) hexp
  have hηd3 : ((m + 2 : ℝ) ^ ((t + 1) * (l + t))) * η < d / 3 := by
    have h1 : ((m + 2 : ℝ) ^ ((t + 1) * (l + t))) * η ≤ B * (d / (4 * B)) :=
      mul_le_mul hpow_le hηB hη_pos.le (by positivity)
    have h2 : B * (d / (4 * B)) = d / 4 := by
      have hBne : B ≠ 0 := by linarith
      field_simp
    linarith
  have hcyc := getpath2_common_apex G hm hη_pos hd_pos hsp hcoh hn2 hl1 hs2 ht2 hηd3
    ℒ₁ ℒ₂ hapex hdisjH hdisj12 hdisj21 hantiH hantiE hB1 hB2
  rwa [hlen] at hcyc

end PerfectBicliqueProof

open OMA.S_opg_complete_bipartite_subgraphs_of_perfect_graphs
open PerfectBicliqueProof

theorem OMA.solution :
    type_of% @OMA.S_opg_complete_bipartite_subgraphs_of_perfect_graphs.main := by
  intro ε hε
  -- Choose integer m ≥ 2 with 1 / m ≤ ε / 2
  let m : ℕ := Nat.ceil (2 / ε) + 2
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hc_le : 1 / (m : ℝ) ≤ ε / 2 := by
    have hceil : 2 / ε ≤ (m : ℝ) := by
      have := Nat.le_ceil (2 / ε)
      push_cast [m]; linarith
    rw [div_le_div_iff₀ hm_pos (by norm_num)]
    have := (div_le_iff₀ hε).mp hceil
    linarith
  -- Obtain η from sparse_coherent_has_odd_hole and (δ, N₀) from rodl_C5_free
  obtain ⟨η, hη_pos, hsparse_hole⟩ := sparse_coherent_has_odd_hole hm2
  obtain ⟨δ, hδ_pos, N₀, hrodl⟩ := rodl_C5_free η hη_pos
  -- Choose N large enough that δ * n ≥ 2 and η * (δ * n)^(1 - 1/m) ≥ n^(1 - ε)
  let c : ℝ := 1 / (m : ℝ)
  have hc_lt1 : c < 1 := by
    dsimp [c]; rw [div_lt_one hm_pos]; exact_mod_cast (by omega : 1 < m)
  let C : ℝ := 1 / (η * δ ^ (1 - c))
  have hC_pos : 0 < C := by
    have : 0 < δ ^ (1 - c) := Real.rpow_pos_of_pos hδ_pos _
    positivity
  let N₁ : ℕ := Nat.ceil (2 / δ) + 1
  let N₂ : ℕ := Nat.ceil (C ^ (2 / ε)) + 1
  let N : ℕ := max N₀ (max N₁ N₂)
  refine ⟨N, ?_⟩
  intro V _ G hN hP
  let n : ℕ := Fintype.card V
  have hn_ge_N0 : N₀ ≤ n := (le_max_left _ _).trans hN
  have hn_ge_N1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hn_ge_N2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hn_pos : (0 : ℝ) < n := by
    have hN1_pos : 1 ≤ N₁ := by omega
    exact Nat.cast_pos.mpr (by omega)
  have hδn_ge2 : (2 : ℝ) ≤ δ * (n : ℝ) := by
    have h1 : 2 / δ ≤ (n : ℝ) := by
      have := Nat.le_ceil (2 / δ)
      have hle : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr hn_ge_N1
      push_cast [N₁] at hle; linarith
    exact (div_le_iff₀ hδ_pos).mp h1 |> fun h => by linarith
  have hnoC5 : ¬ HasInducedCycle G 5 := isPerfect_no_odd_hole hP (by omega : 2 ≤ 2)
  obtain ⟨X, hXcard, hXsp⟩ := hrodl V G hn_ge_N0 hnoC5
  have hXge2 : 2 ≤ X.card := by
    have : (2 : ℝ) ≤ X.card := by linarith
    exact Nat.cast_le.mp this
  have hcardX : Fintype.card (X : Set V) = X.card := Fintype.card_coe X
  -- Key size comparison: n^(1 - ε) ≤ η * |X|^(1 - c) and n^(1 - ε) ≤ η * |X|
  have hbound_pow : (n : ℝ) ^ (1 - ε) ≤ η * ((X.card : ℝ) ^ (1 - c)) := by
    have h1 : C ^ (2 / ε) ≤ (n : ℝ) := by
      have := Nat.le_ceil (C ^ (2 / ε))
      have hle : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr hn_ge_N2
      push_cast [N₂] at hle; linarith
    have h2 : C ≤ (n : ℝ) ^ (ε / 2) := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hC_pos.le _) h1 (by positivity : 0 ≤ ε / 2)
      rw [← Real.rpow_mul hC_pos.le] at hpow
      have hmul : 2 / ε * (ε / 2) = 1 := by field_simp
      rw [hmul, Real.rpow_one] at hpow
      exact hpow
    have h3 : 1 ≤ η * δ ^ (1 - c) * (n : ℝ) ^ (ε / 2) := by
      have hfac_pos : 0 < η * δ ^ (1 - c) := mul_pos hη_pos (Real.rpow_pos_of_pos hδ_pos _)
      have hmul := mul_le_mul_of_nonneg_left h2 hfac_pos.le
      dsimp [C] at hmul
      rw [mul_one_div_cancel (ne_of_gt hfac_pos)] at hmul
      linarith
    have h4 : (n : ℝ) ^ (1 - ε) ≤ η * (δ * (n : ℝ)) ^ (1 - c) := by
      have hsplit : (n : ℝ) ^ (1 - c) = (n : ℝ) ^ (1 - ε) * (n : ℝ) ^ (ε - c) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have h5 : (n : ℝ) ^ (ε / 2) ≤ (n : ℝ) ^ (ε - c) := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp [c]; linarith)
      rw [Real.mul_rpow hδ_pos.le hn_pos.le, hsplit]
      have h6 : 1 ≤ η * δ ^ (1 - c) * (n : ℝ) ^ (ε - c) := by
        have hfac_pos : 0 < η * δ ^ (1 - c) := mul_pos hη_pos (Real.rpow_pos_of_pos hδ_pos _)
        have := mul_le_mul_of_nonneg_left h5 hfac_pos.le
        linarith
      have h7 := mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hn_pos.le (1 - ε))
      linarith
    have h5 : (δ * (n : ℝ)) ^ (1 - c) ≤ (X.card : ℝ) ^ (1 - c) :=
      Real.rpow_le_rpow (by positivity) hXcard (by linarith)
    have h6 := mul_le_mul_of_nonneg_left h5 hη_pos.le
    linarith
  have hbound_lin : (n : ℝ) ^ (1 - ε) ≤ η * (X.card : ℝ) := by
    have hX1 : (1 : ℝ) ≤ X.card := by exact_mod_cast (by omega : 1 ≤ X.card)
    have hc0 : 0 ≤ c := by positivity
    have hpow_le : (X.card : ℝ) ^ (1 - c) ≤ (X.card : ℝ) := by
      calc (X.card : ℝ) ^ (1 - c) ≤ (X.card : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        _ = X.card := Real.rpow_one _
    have := mul_le_mul_of_nonneg_left hpow_le hη_pos.le
    linarith
  let embX : (X : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  rcases hXsp with hspG | hspGc
  · -- Case 1: G[X] is η-sparse → must fail coherence → large biclique in Gᶜ
    right
    have hnot_coh : ¬ IsCoherent (G.induce (X : Set V))
        (η * (Fintype.card (X : Set V) : ℝ) ^ (1 - c)) (η * Fintype.card (X : Set V)) := by
      intro hcoh
      have hcyc := hsparse_hole (X : Set V) (G.induce (X : Set V)) (by rw [hcardX]; exact hXge2)
        hspG hcoh
      have hcycG : HasInducedCycle G (2 * (2 * m + 1) + 1) := by
        rw [show 2 * (2 * m + 1) + 1 = 4 * m + 3 by omega]
        exact hasInducedCycle_of_induce hcyc
      exact isPerfect_no_odd_hole hP (by omega : 2 ≤ 2 * m + 1) hcycG
    unfold IsCoherent at hnot_coh
    push Not at hnot_coh
    rcases hnot_coh with ⟨A, B, hdisj, hanti, hA, hB⟩
    rw [hcardX] at hA hB
    refine ⟨A.map embX, B.map embX, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxA hxB
      rw [Finset.mem_map] at hxA hxB
      rcases hxA with ⟨a, ha, rfl⟩
      rcases hxB with ⟨b, hb, hba⟩
      exact Finset.disjoint_left.mp hdisj ha (Subtype.ext hba ▸ hb)
    · rw [Finset.card_map]; exact hbound_pow.trans hA
    · rw [Finset.card_map]; exact hbound_lin.trans hB
    · intro x hxA y hyB
      rw [Finset.mem_map] at hxA hyB
      rcases hxA with ⟨a, ha, rfl⟩
      rcases hyB with ⟨b, hb, rfl⟩
      refine ⟨fun heq => Finset.disjoint_left.mp hdisj ha (Subtype.ext heq.symm ▸ hb), ?_⟩
      exact hanti a ha b hb
  · -- Case 2: Gᶜ[X] is η-sparse → must fail coherence → large biclique in G
    left
    have hnot_coh : ¬ IsCoherent (Gᶜ.induce (X : Set V))
        (η * (Fintype.card (X : Set V) : ℝ) ^ (1 - c)) (η * Fintype.card (X : Set V)) := by
      intro hcoh
      have hcyc := hsparse_hole (X : Set V) (Gᶜ.induce (X : Set V)) (by rw [hcardX]; exact hXge2)
        hspGc hcoh
      have hcycGc : HasInducedCycle Gᶜ (2 * (2 * m + 1) + 1) := by
        rw [show 2 * (2 * m + 1) + 1 = 4 * m + 3 by omega]
        exact hasInducedCycle_of_induce hcyc
      exact isPerfect_no_odd_antihole hP (by omega : 2 ≤ 2 * m + 1) hcycGc
    unfold IsCoherent at hnot_coh
    push Not at hnot_coh
    rcases hnot_coh with ⟨A, B, hdisj, hanti, hA, hB⟩
    rw [hcardX] at hA hB
    refine ⟨A.map embX, B.map embX, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxA hxB
      rw [Finset.mem_map] at hxA hxB
      rcases hxA with ⟨a, ha, rfl⟩
      rcases hxB with ⟨b, hb, hba⟩
      exact Finset.disjoint_left.mp hdisj ha (Subtype.ext hba ▸ hb)
    · rw [Finset.card_map]; exact hbound_pow.trans hA
    · rw [Finset.card_map]; exact hbound_lin.trans hB
    · intro x hxA y hyB
      rw [Finset.mem_map] at hxA hyB
      rcases hxA with ⟨a, ha, rfl⟩
      rcases hyB with ⟨b, hb, rfl⟩
      have hne : a.1 ≠ b.1 := fun heq =>
        Finset.disjoint_left.mp hdisj ha (Subtype.ext heq.symm ▸ hb)
      have hna : ¬ Gᶜ.Adj a.1 b.1 := hanti a ha b hb
      rw [SimpleGraph.compl_adj] at hna
      by_contra hnotG
      exact hna ⟨hne, hnotG⟩
