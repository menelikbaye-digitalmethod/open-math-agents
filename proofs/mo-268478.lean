import OMAStatements.S_mo_268478

namespace MO268478Proof

open SimpleGraph OMA.S_mo_268478

private lemma le_cliqueNum_of_isNClique {n k : ℕ} {G : SimpleGraph (Fin n)}
    {s : Finset (Fin n)} (hs : G.IsNClique k s) : k ≤ G.cliqueNum := by
  unfold SimpleGraph.cliqueNum
  refine le_csSup ?_ ⟨s, hs⟩
  refine ⟨n, ?_⟩
  rintro m ⟨t, ht⟩
  rw [← ht.card_eq]
  exact (Finset.card_le_univ t).trans (by simp)

private lemma cliqueNum_pos {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    1 ≤ G.cliqueNum := by
  refine le_cliqueNum_of_isNClique (s := {⟨0, hn⟩}) ?_
  rw [SimpleGraph.isNClique_iff]
  exact ⟨by simp [SimpleGraph.isClique_iff], by simp⟩

private lemma top_cliqueNum (k : ℕ) : (⊤ : SimpleGraph (Fin k)).cliqueNum = k := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (⊤ : SimpleGraph (Fin k)).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    exact (Finset.card_le_univ s).trans (by simp)
  · refine le_cliqueNum_of_isNClique (s := Finset.univ) ?_
    rw [SimpleGraph.isNClique_iff]
    refine ⟨?_, by simp⟩
    intro u _ v _ huv
    exact huv

private lemma univ_isMaxCliqueTransversal {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    IsMaxCliqueTransversal G Finset.univ := by
  intro s hs
  have hpos : 0 < s.card := by
    rw [hs.card_eq]
    exact lt_of_lt_of_le Nat.zero_lt_one (cliqueNum_pos hn G)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  exact ⟨v, Finset.mem_univ v, hv⟩

private lemma qa_le {V : Type*} (G : SimpleGraph V) (T A : Finset V)
    (hT : IsMaxCliqueTransversal G T) (hAT : A ⊆ T) (hA : G.IsIndepSet (A : Set V)) :
    qa G ≤ T.card - A.card :=
  Nat.sInf_le ⟨T, A, hT, hAT, hA, rfl⟩

private lemma le_qa {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (m : ℕ)
    (hm : ∀ T A : Finset (Fin n),
      IsMaxCliqueTransversal G T → A ⊆ T → G.IsIndepSet (A : Set (Fin n)) →
      m ≤ T.card - A.card) :
    m ≤ qa G := by
  apply le_csInf
  · refine ⟨n, Finset.univ, ∅, univ_isMaxCliqueTransversal hn G, Finset.empty_subset _, ?_, by simp⟩
    simp [SimpleGraph.IsIndepSet]
  · rintro _ ⟨T, A, hT, hAT, hA, rfl⟩
    exact hm T A hT hAT hA

private lemma q_bounds {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    0 ≤ q G ∧ q G < 1 := by
  constructor
  · unfold q
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · unfold q
    have hqa : qa G ≤ n - 1 := by
      have h1 := qa_le G Finset.univ ({⟨0, hn⟩} : Finset (Fin n))
        (univ_isMaxCliqueTransversal hn G) (Finset.subset_univ _)
        (by simp [SimpleGraph.IsIndepSet])
      simpa using h1
    have hlt : (qa G : ℝ) < (n : ℝ) := by
      exact_mod_cast (lt_of_le_of_lt hqa (Nat.sub_lt hn Nat.zero_lt_one))
    exact (div_lt_one (Nat.cast_pos.mpr hn)).mpr hlt

private def qSet (k : ℕ) : Set ℝ :=
  { r : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n ∧ G.cliqueNum = k ∧ r = q G }

private lemma qSet_nonempty {k : ℕ} (hk : 1 ≤ k) : (qSet k).Nonempty :=
  ⟨q (⊤ : SimpleGraph (Fin k)), k, ⊤, by omega, top_cliqueNum k, rfl⟩

private lemma qSet_bddAbove (k : ℕ) : BddAbove (qSet k) := by
  refine ⟨1, ?_⟩
  rintro r ⟨n, G, hn, _, rfl⟩
  exact (q_bounds hn G).2.le

private lemma qSup_bounds (k : ℕ) (hk : 1 ≤ k) : 0 ≤ qSup k ∧ qSup k ≤ 1 := by
  change 0 ≤ sSup (qSet k) ∧ sSup (qSet k) ≤ 1
  constructor
  · have hmem : q (⊤ : SimpleGraph (Fin k)) ∈ qSet k := ⟨k, ⊤, by omega, top_cliqueNum k, rfl⟩
    exact le_trans (q_bounds (by omega) (⊤ : SimpleGraph (Fin k))).1
      (le_csSup (qSet_bddAbove k) hmem)
  · refine csSup_le (qSet_nonempty hk) ?_
    rintro r ⟨n, G, hn, _, rfl⟩
    exact (q_bounds hn G).2.le

private lemma qSup_one : qSup 1 = 0 := by
  apply le_antisymm _ (qSup_bounds 1 le_rfl).1
  change sSup (qSet 1) ≤ 0
  refine csSup_le (qSet_nonempty le_rfl) ?_
  rintro r ⟨n, G, hn, hcn, rfl⟩
  have hind : G.IsIndepSet ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
    intro u _ v _ huv hadj
    have h2 : G.IsNClique 2 ({u, v} : Finset (Fin n)) := by
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, Finset.card_pair huv⟩
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hadj
      · exact (G.adj_comm _ _).mpr hadj
      · exact absurd rfl hxy
    have hle := le_cliqueNum_of_isNClique h2
    omega
  have hqa0 : qa G = 0 := by
    have hle := qa_le G Finset.univ Finset.univ (univ_isMaxCliqueTransversal hn G)
      (Finset.Subset.refl _) (by simpa using hind)
    simp at hle
    exact hle
  simp [q, hqa0]

private lemma triangleFree_lower_bound {n s : ℕ} (G : SimpleGraph (Fin n))
    (htri : ∀ t : Finset (Fin n), ¬ G.IsNClique 3 t)
    (hind : ∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) → I.card < s)
    (hs : 2 * s ≤ n) (hs_pos : 0 < s) :
    0 < n ∧ G.cliqueNum = 2 ∧ 1 - 2 * (s : ℝ) / (n : ℝ) ≤ q G := by
  have hn : 0 < n := by omega
  have hedge : ∃ u v : Fin n, G.Adj u v := by
    by_contra h
    push Not at h
    have huniv : G.IsIndepSet ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
      intro u _ v _ _
      exact h u v
    have hlt := hind Finset.univ huniv
    simp at hlt
    omega
  have hcn : G.cliqueNum = 2 := by
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      obtain ⟨c, hc⟩ := G.exists_isNClique_cliqueNum
      have h3 : 3 ≤ c.card := by rw [hc.card_eq]; omega
      obtain ⟨t, htc, htcard⟩ := Finset.exists_subset_card_eq h3
      refine htri t ?_
      rw [SimpleGraph.isNClique_iff]
      exact ⟨fun x hx y hy hxy => hc.1 (htc hx) (htc hy) hxy, htcard⟩
    · obtain ⟨u, v, huv⟩ := hedge
      refine le_cliqueNum_of_isNClique (s := {u, v}) ?_
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, Finset.card_pair (G.ne_of_adj huv)⟩
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact huv
      · exact (G.adj_comm _ _).mpr huv
      · exact absurd rfl hxy
  refine ⟨hn, hcn, ?_⟩
  have hqa : n - 2 * s ≤ qa G := by
    refine le_qa hn G (n - 2 * s) ?_
    intro T A hT _ hA
    have hcomp_ind : G.IsIndepSet ((Finset.univ \ T : Finset (Fin n)) : Set (Fin n)) := by
      intro u hu v hv huv hadj
      simp only [Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, true_and,
        Finset.mem_coe] at hu hv
      have h2 : G.IsNClique G.cliqueNum ({u, v} : Finset (Fin n)) := by
        rw [hcn, SimpleGraph.isNClique_iff]
        refine ⟨?_, Finset.card_pair huv⟩
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact hadj
        · exact (G.adj_comm _ _).mpr hadj
        · exact absurd rfl hxy
      obtain ⟨w, hwT, hwuv⟩ := hT {u, v} h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwuv
      rcases hwuv with rfl | rfl
      · exact hu hwT
      · exact hv hwT
    have hcomp_lt := hind (Finset.univ \ T) hcomp_ind
    have hcomp_card : (Finset.univ \ T).card = n - T.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hA_lt := hind A hA
    omega
  unfold q
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcast : ((n - 2 * s : ℕ) : ℝ) ≤ (qa G : ℝ) := by exact_mod_cast hqa
  rw [Nat.cast_sub hs] at hcast
  push_cast at hcast
  have hdiv : ((n : ℝ) - 2 * (s : ℝ)) / (n : ℝ) ≤ (qa G : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right hcast hn_pos.le
  rw [sub_div, div_self hn_pos.ne'] at hdiv
  exact hdiv

private abbrev Pairs (N : ℕ) := { p : Fin N × Fin N // p.1 < p.2 }

private def pairsIn (N : ℕ) (S : Finset (Fin N)) : Finset (Pairs N) :=
  Finset.univ.filter (fun p => p.1.1 ∈ S ∧ p.1.2 ∈ S)

private lemma card_pairsIn (N : ℕ) (S : Finset (Fin N)) :
    (pairsIn N S).card = S.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 S]
  refine Finset.card_bij (fun p _ => ({p.1.1, p.1.2} : Finset (Fin N))) ?_ ?_ ?_
  · intro p hp
    simp only [pairsIn, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair (ne_of_lt p.2)⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> tauto
  · intro p _ q _ hpq
    have h1 : p.1.1 ∈ ({q.1.1, q.1.2} : Finset (Fin N)) := by
      rw [← hpq]; simp
    have h2 : p.1.2 ∈ ({q.1.1, q.1.2} : Finset (Fin N)) := by
      rw [← hpq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    apply Subtype.ext
    apply Prod.ext
    · rcases h1 with h1 | h1
      · exact h1
      · rcases h2 with h2 | h2
        · exfalso; exact lt_asymm p.2 (h1 ▸ h2 ▸ q.2)
        · exfalso; exact ne_of_lt p.2 (h1.trans h2.symm)
    · rcases h2 with h2 | h2
      · rcases h1 with h1 | h1
        · exfalso; exact ne_of_lt p.2 (h1.trans h2.symm)
        · exfalso; exact lt_asymm p.2 (h1 ▸ h2 ▸ q.2)
      · exact h2
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    rcases Finset.card_eq_two.mp ht.2 with ⟨a, b, hab, rfl⟩
    have ha : a ∈ S := ht.1 (by simp)
    have hb : b ∈ S := ht.1 (by simp)
    rcases lt_or_gt_of_ne hab with h | h
    · refine ⟨⟨(a, b), h⟩, ?_, rfl⟩
      simp [pairsIn, ha, hb]
    · refine ⟨⟨(b, a), h⟩, ?_, Finset.pair_comm b a⟩
      simp [pairsIn, ha, hb]

private lemma card_filter_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (M : ℕ) (hM : 0 < M) (A : Finset α) :
    (Finset.univ.filter (fun c : α → Fin M => ∀ p ∈ A, c p = ⟨0, hM⟩)).card =
      M ^ (Fintype.card α - A.card) := by
  have e : { c : α → Fin M // ∀ p ∈ A, c p = ⟨0, hM⟩ } ≃ ({ p : α // p ∉ A } → Fin M) :=
    { toFun := fun c p => c.1 p.1
      invFun := fun f => ⟨fun p => if h : p ∈ A then ⟨0, hM⟩ else f ⟨p, h⟩,
        fun p hp => dif_pos hp⟩
      left_inv := fun c => by
        ext p
        by_cases hp : p ∈ A
        · simp [hp, c.2 p hp]
        · simp [hp]
      right_inv := fun f => by
        ext p
        simp [p.2] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

private lemma card_filter_ne_zero {α : Type*} [Fintype α] [DecidableEq α]
    (M : ℕ) (hM : 0 < M) (A : Finset α) :
    (Finset.univ.filter (fun c : α → Fin M => ∀ p ∈ A, c p ≠ ⟨0, hM⟩)).card =
      (M - 1) ^ A.card * M ^ (Fintype.card α - A.card) := by
  have e : { c : α → Fin M // ∀ p ∈ A, c p ≠ ⟨0, hM⟩ } ≃
      (({ p : α // p ∈ A } → { m : Fin M // m ≠ ⟨0, hM⟩ }) ×
       ({ p : α // p ∉ A } → Fin M)) :=
    { toFun := fun c => (fun p => ⟨c.1 p.1, c.2 p.1 p.2⟩, fun p => c.1 p.1)
      invFun := fun fg =>
        ⟨fun p => if h : p ∈ A then (fg.1 ⟨p, h⟩).1 else fg.2 ⟨p, h⟩,
         fun p hp => by simp [hp, (fg.1 ⟨p, hp⟩).2]⟩
      left_inv := fun c => by
        ext p
        by_cases hp : p ∈ A <;> simp [hp]
      right_inv := fun fg => by
        ext p
        · simp [p.2]
        · simp [p.2] }
  have hcard1 : Fintype.card { m : Fin M // m ≠ ⟨0, hM⟩ } = M - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hcard2 : Fintype.card { p : α // p ∉ A } = Fintype.card α - A.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hcard1, hcard2]

private lemma two_mul_pow_le (M : ℕ) (hM : 1 ≤ M) : 2 * (M - 1) ^ M ≤ M ^ M := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hM
  simp only [Nat.add_sub_cancel]
  have haux : ∀ k : ℕ, a ^ (k + 1) + (k + 1) * a ^ k ≤ (a + 1) ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc a ^ (k + 2) + (k + 2) * a ^ (k + 1)
          ≤ (a ^ (k + 1) + (k + 1) * a ^ k) * (a + 1) := by ring_nf; omega
        _ ≤ (a + 1) ^ (k + 1) * (a + 1) := Nat.mul_le_mul_right _ ih
        _ = (a + 1) ^ (k + 2) := by ring
  have h1 := haux a
  have h2 : (a + 1) * a ^ a = a ^ (a + 1) + a ^ a := by ring
  omega

private lemma three_mul_pow_six_lt_two_pow (t : ℕ) (ht : 200 ≤ t) : 3 * t ^ 6 < 2 ^ (t / 4) := by
  have hmain : ∀ m : ℕ, 50 ≤ m → 3 * (4 * m + 3) ^ 6 < 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hstep : (4 * (m + 1) + 3) ^ 6 ≤ 2 * (4 * m + 3) ^ 6 := by
        have hlin : 50 * (4 * (m + 1) + 3) ≤ 51 * (4 * m + 3) := by omega
        have hpow : (50 * (4 * (m + 1) + 3)) ^ 6 ≤ (51 * (4 * m + 3)) ^ 6 :=
          Nat.pow_le_pow_left hlin 6
        rw [mul_pow, mul_pow] at hpow
        have h51 : 51 ^ 6 ≤ 2 * 50 ^ 6 := by norm_num
        have hmul : 50 ^ 6 * (4 * (m + 1) + 3) ^ 6 ≤ 50 ^ 6 * (2 * (4 * m + 3) ^ 6) := by
          calc 50 ^ 6 * (4 * (m + 1) + 3) ^ 6
              ≤ 51 ^ 6 * (4 * m + 3) ^ 6 := hpow
            _ ≤ (2 * 50 ^ 6) * (4 * m + 3) ^ 6 := Nat.mul_le_mul_right _ h51
            _ = 50 ^ 6 * (2 * (4 * m + 3) ^ 6) := by ring
        exact Nat.le_of_mul_le_mul_left hmul (by positivity)
      calc 3 * (4 * (m + 1) + 3) ^ 6
          ≤ 3 * (2 * (4 * m + 3) ^ 6) := Nat.mul_le_mul_left 3 hstep
        _ = 2 * (3 * (4 * m + 3) ^ 6) := by ring
        _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih (by positivity)
        _ = 2 ^ (m + 1) := by ring
  have hle : t ≤ 4 * (t / 4) + 3 := by omega
  calc 3 * t ^ 6
      ≤ 3 * (4 * (t / 4) + 3) ^ 6 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hle 6)
    _ < 2 ^ (t / 4) := hmain (t / 4) (by omega)

private def graphOf {N M : ℕ} (hM : 0 < M) (c : Pairs N → Fin M) : SimpleGraph (Fin N) where
  Adj u v :=
    if h : u < v then c ⟨(u, v), h⟩ = ⟨0, hM⟩
    else if h' : v < u then c ⟨(v, u), h'⟩ = ⟨0, hM⟩
    else False
  symm := ⟨fun u v => by
    by_cases h : u < v
    · have h' : ¬ v < u := not_lt_of_gt h
      simp [h, h']
    · by_cases h' : v < u
      · simp [h, h']
      · simp [h, h']⟩
  loopless := ⟨fun u => by simp⟩

private lemma graphOf_isClique_iff {N M : ℕ} (hM : 0 < M) (c : Pairs N → Fin M)
    (S : Finset (Fin N)) :
    (graphOf hM c).IsClique (S : Set (Fin N)) ↔ ∀ p ∈ pairsIn N S, c p = ⟨0, hM⟩ := by
  constructor
  · intro h p hp
    simp only [pairsIn, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hadj := h hp.1 hp.2 (ne_of_lt p.2)
    simpa [graphOf, p.2] using hadj
  · intro h u hu v hv huv
    have hu' : u ∈ S := Finset.mem_coe.mp hu
    have hv' : v ∈ S := Finset.mem_coe.mp hv
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have hp : ⟨(u, v), hlt⟩ ∈ pairsIn N S := by simp [pairsIn, hu', hv']
      simpa [graphOf, hlt] using h _ hp
    · have hp : ⟨(v, u), hgt⟩ ∈ pairsIn N S := by simp [pairsIn, hu', hv']
      have hnlt : ¬ u < v := not_lt_of_gt hgt
      simpa [graphOf, hnlt, hgt] using h _ hp

private lemma graphOf_isIndepSet_iff {N M : ℕ} (hM : 0 < M) (c : Pairs N → Fin M)
    (S : Finset (Fin N)) :
    (graphOf hM c).IsIndepSet (S : Set (Fin N)) ↔ ∀ p ∈ pairsIn N S, c p ≠ ⟨0, hM⟩ := by
  constructor
  · intro h p hp
    simp only [pairsIn, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hnadj := h hp.1 hp.2 (ne_of_lt p.2)
    simpa [graphOf, p.2] using hnadj
  · intro h u hu v hv huv
    have hu' : u ∈ S := Finset.mem_coe.mp hu
    have hv' : v ∈ S := Finset.mem_coe.mp hv
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have hp : ⟨(u, v), hlt⟩ ∈ pairsIn N S := by simp [pairsIn, hu', hv']
      simpa [graphOf, hlt] using h _ hp
    · have hp : ⟨(v, u), hgt⟩ ∈ pairsIn N S := by simp [pairsIn, hu', hv']
      have hnlt : ¬ u < v := not_lt_of_gt hgt
      simpa [graphOf, hnlt, hgt] using h _ hp

private lemma exists_good_triangleFree (t : ℕ) (ht : 200 ≤ t) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      0 < n ∧ G.cliqueNum = 2 ∧ 1 - 4 / (t : ℝ) ≤ q G := by
  classical
  set N := t ^ 6
  set M := t ^ 4
  set s := t ^ 5
  have ht_pos : 0 < t := by omega
  have hN_pos : 0 < N := pow_pos ht_pos 6
  have hM_pos : 0 < M := pow_pos ht_pos 4
  have hM_ge2 : 2 ≤ M := by
    have : 2 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  have hs_pos : 0 < s := pow_pos ht_pos 5
  let Ω := Pairs N → Fin M
  let tri : Ω → Finset (Finset (Fin N)) := fun c =>
    ((Finset.univ : Finset (Fin N)).powersetCard 3).filter
      (fun S => (graphOf hM_pos c).IsClique (S : Set (Fin N)))
  let ind : Ω → Finset (Finset (Fin N)) := fun c =>
    ((Finset.univ : Finset (Fin N)).powersetCard s).filter
      (fun S => (graphOf hM_pos c).IsIndepSet (S : Set (Fin N)))
  have hΩ_card : Fintype.card Ω = M ^ Fintype.card (Pairs N) := by
    rw [Fintype.card_fun, Fintype.card_fin]
  -- Double counting triangles
  have htri_sum :
      M ^ 3 * ∑ c : Ω, (tri c).card = N.choose 3 * Fintype.card Ω := by
    have h1 : ∑ c : Ω, (tri c).card =
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard 3,
          (Finset.univ.filter (fun c : Ω => (graphOf hM_pos c).IsClique (S : Set (Fin N)))).card := by
      simp_rw [tri, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [h1, Finset.mul_sum]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard 3,
        M ^ 3 * (Finset.univ.filter (fun c : Ω => (graphOf hM_pos c).IsClique (S : Set (Fin N)))).card =
          Fintype.card Ω := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      have hcard_pairs : (pairsIn N S).card = 3 := by
        rw [card_pairsIn, hS.2]
        rfl
      have hle_pairs : 3 ≤ Fintype.card (Pairs N) := by
        rw [← hcard_pairs]
        exact (Finset.card_le_univ _).trans (by simp)
      have heq : (Finset.univ.filter (fun c : Ω => (graphOf hM_pos c).IsClique (S : Set (Fin N)))).card =
          M ^ (Fintype.card (Pairs N) - 3) := by
        simp_rw [graphOf_isClique_iff]
        rw [card_filter_eq_zero M hM_pos (pairsIn N S), hcard_pairs]
      rw [heq, hΩ_card, ← pow_add, Nat.add_sub_of_le hle_pairs]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have htri_bound : 6 * ∑ c : Ω, (tri c).card ≤ N * Fintype.card Ω := by
    have hch : 6 * N.choose 3 ≤ N ^ 3 := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose N 3
      have h2 := Nat.descFactorial_le_pow N 3
      have hfac : Nat.factorial 3 = 6 := by decide
      rw [hfac] at h1
      omega
    have hN3 : N ^ 3 = N * M ^ 3 := by
      dsimp [N, M]
      ring
    have hmul : M ^ 3 * (6 * ∑ c : Ω, (tri c).card) ≤ M ^ 3 * (N * Fintype.card Ω) := by
      calc M ^ 3 * (6 * ∑ c : Ω, (tri c).card)
          = 6 * (M ^ 3 * ∑ c : Ω, (tri c).card) := by ring
        _ = (6 * N.choose 3) * Fintype.card Ω := by rw [htri_sum]; ring
        _ ≤ N ^ 3 * Fintype.card Ω := Nat.mul_le_mul_right _ hch
        _ = M ^ 3 * (N * Fintype.card Ω) := by rw [hN3]; ring
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos hM_pos 3)
  let badTri : Finset Ω := Finset.univ.filter (fun c : Ω => N / 2 < (tri c).card)
  have hbadTri : 3 * badTri.card ≤ Fintype.card Ω := by
    have h1 : N * badTri.card ≤ 2 * ∑ c : Ω, (tri c).card := by
      calc N * badTri.card
          = ∑ _c ∈ badTri, N := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ c ∈ badTri, 2 * (tri c).card := by
            refine Finset.sum_le_sum fun c hc => ?_
            simp only [badTri, Finset.mem_filter, Finset.mem_univ, true_and] at hc
            omega
        _ = 2 * ∑ c ∈ badTri, (tri c).card := by rw [Finset.mul_sum]
        _ ≤ 2 * ∑ c : Ω, (tri c).card :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
    have h2 : N * (3 * badTri.card) ≤ N * Fintype.card Ω := by
      calc N * (3 * badTri.card) = 3 * (N * badTri.card) := by ring
        _ ≤ 3 * (2 * ∑ c : Ω, (tri c).card) := Nat.mul_le_mul_left 3 h1
        _ = 6 * ∑ c : Ω, (tri c).card := by ring
        _ ≤ N * Fintype.card Ω := htri_bound
    exact Nat.le_of_mul_le_mul_left h2 hN_pos
  -- Double counting independent sets of size s
  have hind_sum :
      M ^ (s.choose 2) * ∑ c : Ω, (ind c).card =
        N.choose s * (M - 1) ^ (s.choose 2) * Fintype.card Ω := by
    have h1 : ∑ c : Ω, (ind c).card =
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
          (Finset.univ.filter (fun c : Ω => (graphOf hM_pos c).IsIndepSet (S : Set (Fin N)))).card := by
      simp_rw [ind, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [h1, Finset.mul_sum]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
        M ^ (s.choose 2) *
          (Finset.univ.filter (fun c : Ω => (graphOf hM_pos c).IsIndepSet (S : Set (Fin N)))).card =
            (M - 1) ^ (s.choose 2) * Fintype.card Ω := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      have hcard_pairs : (pairsIn N S).card = s.choose 2 := by
        rw [card_pairsIn, hS.2]
      have hle_pairs : s.choose 2 ≤ Fintype.card (Pairs N) := by
        rw [← hcard_pairs]
        exact (Finset.card_le_univ _).trans (by simp)
      have heq : (Finset.univ.filter (fun c : Ω => (graphOf hM_pos c).IsIndepSet (S : Set (Fin N)))).card =
          (M - 1) ^ (s.choose 2) * M ^ (Fintype.card (Pairs N) - s.choose 2) := by
        simp_rw [graphOf_isIndepSet_iff]
        rw [card_filter_ne_zero M hM_pos (pairsIn N S), hcard_pairs]
      rw [heq, hΩ_card]
      calc M ^ (s.choose 2) * ((M - 1) ^ (s.choose 2) * M ^ (Fintype.card (Pairs N) - s.choose 2))
          = (M - 1) ^ (s.choose 2) * (M ^ (s.choose 2) * M ^ (Fintype.card (Pairs N) - s.choose 2)) := by ring
        _ = (M - 1) ^ (s.choose 2) * M ^ (s.choose 2 + (Fintype.card (Pairs N) - s.choose 2)) := by rw [pow_add]
        _ = (M - 1) ^ (s.choose 2) * M ^ Fintype.card (Pairs N) := by rw [Nat.add_sub_of_le hle_pairs]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  have hind_coeff_lt : 3 * N.choose s * (M - 1) ^ (s.choose 2) < M ^ (s.choose 2) := by
    set k := (t / 4) * s
    have hMk_le : M * k ≤ s.choose 2 := by
      rw [Nat.choose_two_right]
      have h1 : 2 * (t / 4) * t ^ 4 + 1 ≤ t ^ 5 := by
        have ht4 : 2 * (t / 4) + 1 ≤ t := by omega
        have ht4_pos : 1 ≤ t ^ 4 := Nat.one_le_pow 4 t ht_pos
        have hmul : (2 * (t / 4) + 1) * t ^ 4 ≤ t * t ^ 4 := Nat.mul_le_mul_right _ ht4
        have hpow : t * t ^ 4 = t ^ 5 := by ring
        nlinarith
      have h2 : 2 * (M * k) ≤ s * (s - 1) := by
        have h3 : 2 * (t / 4) * t ^ 4 ≤ s - 1 := by dsimp [s]; omega
        calc 2 * (M * k) = s * (2 * (t / 4) * t ^ 4) := by dsimp [M, k, s]; ring
          _ ≤ s * (s - 1) := Nat.mul_le_mul_left s h3
      omega
    have h2k_pow : 2 ^ k * (M - 1) ^ (s.choose 2) ≤ M ^ (s.choose 2) := by
      have hbase : 2 * (M - 1) ^ M ≤ M ^ M := two_mul_pow_le M (by omega)
      have hpow : (2 * (M - 1) ^ M) ^ k ≤ (M ^ M) ^ k := Nat.pow_le_pow_left hbase k
      rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
      have hrem : (M - 1) ^ (s.choose 2 - M * k) ≤ M ^ (s.choose 2 - M * k) :=
        Nat.pow_le_pow_left (Nat.sub_le M 1) _
      calc 2 ^ k * (M - 1) ^ (s.choose 2)
          = 2 ^ k * ((M - 1) ^ (M * k) * (M - 1) ^ (s.choose 2 - M * k)) := by
            rw [← pow_add, Nat.add_sub_of_le hMk_le]
        _ = (2 ^ k * (M - 1) ^ (M * k)) * (M - 1) ^ (s.choose 2 - M * k) := by ring
        _ ≤ M ^ (M * k) * M ^ (s.choose 2 - M * k) := Nat.mul_le_mul hpow hrem
        _ = M ^ (s.choose 2) := by rw [← pow_add, Nat.add_sub_of_le hMk_le]
    have hch_le : N.choose s ≤ N ^ s := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose N s
      have h2 := Nat.descFactorial_le_pow N s
      have h3 : 1 * N.choose s ≤ Nat.factorial s * N.choose s :=
        Nat.mul_le_mul_right _ (Nat.factorial_pos s)
      omega
    have h3Ns_lt : 3 * N.choose s < 2 ^ k := by
      have h3le : 3 ≤ 3 ^ s := by
        calc 3 = 3 ^ 1 := by ring
          _ ≤ 3 ^ s := Nat.pow_le_pow_right (by omega) hs_pos
      calc 3 * N.choose s
          ≤ 3 * N ^ s := Nat.mul_le_mul_left 3 hch_le
        _ ≤ 3 ^ s * N ^ s := Nat.mul_le_mul_right _ h3le
        _ = (3 * t ^ 6) ^ s := by dsimp [N]; rw [← mul_pow]
        _ < (2 ^ (t / 4)) ^ s := Nat.pow_lt_pow_left (three_mul_pow_six_lt_two_pow t ht) hs_pos.ne'
        _ = 2 ^ k := by dsimp [k]; rw [← pow_mul]
    have hM1_pos : 0 < (M - 1) ^ (s.choose 2) := pow_pos (by omega) _
    calc 3 * N.choose s * (M - 1) ^ (s.choose 2)
        < 2 ^ k * (M - 1) ^ (s.choose 2) := Nat.mul_lt_mul_of_pos_right h3Ns_lt hM1_pos
      _ ≤ M ^ (s.choose 2) := h2k_pow
  let badInd : Finset Ω := Finset.univ.filter (fun c : Ω => 0 < (ind c).card)
  have hbadInd : 3 * badInd.card < Fintype.card Ω := by
    have h1 : badInd.card ≤ ∑ c : Ω, (ind c).card := by
      calc badInd.card
          = ∑ _c ∈ badInd, 1 := by simp
        _ ≤ ∑ c ∈ badInd, (ind c).card := by
            refine Finset.sum_le_sum fun c hc => ?_
            simp only [badInd, Finset.mem_filter, Finset.mem_univ, true_and] at hc
            omega
        _ ≤ ∑ c : Ω, (ind c).card := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hΩ_pos : 0 < Fintype.card Ω := by rw [hΩ_card]; positivity
    have h2 : M ^ (s.choose 2) * (3 * badInd.card) < M ^ (s.choose 2) * Fintype.card Ω := by
      calc M ^ (s.choose 2) * (3 * badInd.card)
          ≤ 3 * (M ^ (s.choose 2) * ∑ c : Ω, (ind c).card) := by
            have := Nat.mul_le_mul_left (3 * M ^ (s.choose 2)) h1
            linarith
        _ = (3 * N.choose s * (M - 1) ^ (s.choose 2)) * Fintype.card Ω := by rw [hind_sum]; ring
        _ < M ^ (s.choose 2) * Fintype.card Ω := Nat.mul_lt_mul_of_pos_right hind_coeff_lt hΩ_pos
    exact Nat.lt_of_mul_lt_mul_left h2
  -- Pick a good coloring c
  have hexists : ∃ c : Ω, c ∉ badTri ∧ c ∉ badInd := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset Ω) ⊆ badTri ∪ badInd := by
      intro c _
      rw [Finset.mem_union]
      by_cases h1 : c ∈ badTri
      · exact Or.inl h1
      · exact Or.inr (hall c h1)
    have hcard := Finset.card_le_card hsub
    have hunion := Finset.card_union_le badTri badInd
    rw [Finset.card_univ] at hcard
    omega
  obtain ⟨c, hcTri, hcInd⟩ := hexists
  have htri_le : (tri c).card ≤ N / 2 := by
    simp only [badTri, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hcTri
    exact hcTri
  have hind_zero : (ind c).card = 0 := by
    simp only [badInd, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
      Nat.le_zero] at hcInd
    exact hcInd
  -- Delete one vertex from each triangle
  let pick : Finset (Fin N) → Fin N := fun S =>
    if h : S.Nonempty then h.choose else ⟨0, hN_pos⟩
  let D : Finset (Fin N) := (tri c).image pick
  have hD_card : D.card ≤ N / 2 := le_trans Finset.card_image_le htri_le
  let U : Finset (Fin N) := Finset.univ \ D
  have hU_card : N - N / 2 ≤ U.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  let e : Fin U.card ↪o Fin N := U.orderEmbOfFin rfl
  let G' : SimpleGraph (Fin U.card) := (graphOf hM_pos c).comap e
  have hG'_tri : ∀ T : Finset (Fin U.card), ¬ G'.IsNClique 3 T := by
    intro T hT
    let S : Finset (Fin N) := T.map e.toEmbedding
    have hS_card : S.card = 3 := by
      rw [Finset.card_map, hT.card_eq]
    have hS_clique : (graphOf hM_pos c).IsClique (S : Set (Fin N)) := by
      intro x hx y hy hxy
      simp only [S, Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      rcases hx with ⟨u, hu, rfl⟩
      rcases hy with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h => hxy (congrArg e.toEmbedding h)
      exact hT.1 hu hv huv
    have hS_mem : S ∈ tri c := by
      simp only [tri, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨hS_card, hS_clique⟩
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hpick_mem_S : pick S ∈ S := by
      dsimp [pick]
      rw [dif_pos hS_ne]
      exact hS_ne.choose_spec
    have hpick_mem_D : pick S ∈ D := Finset.mem_image_of_mem pick hS_mem
    have hpick_mem_U : pick S ∈ U := by
      simp only [S, Finset.mem_map] at hpick_mem_S
      rcases hpick_mem_S with ⟨u, _, hu⟩
      rw [← hu]
      exact U.orderEmbOfFin_mem rfl u
    simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and] at hpick_mem_U
    exact hpick_mem_U hpick_mem_D
  have hG'_ind : ∀ I : Finset (Fin U.card), G'.IsIndepSet (I : Set (Fin U.card)) → I.card < s := by
    intro I hI
    by_contra hge
    push Not at hge
    obtain ⟨I', hI'sub, hI'card⟩ := Finset.exists_subset_card_eq hge
    let S : Finset (Fin N) := I'.map e.toEmbedding
    have hS_card : S.card = s := by
      rw [Finset.card_map, hI'card]
    have hS_ind : (graphOf hM_pos c).IsIndepSet (S : Set (Fin N)) := by
      intro x hx y hy hxy
      simp only [S, Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      rcases hx with ⟨u, hu, rfl⟩
      rcases hy with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h => hxy (congrArg e.toEmbedding h)
      exact hI (hI'sub hu) (hI'sub hv) huv
    have hS_mem : S ∈ ind c := by
      simp only [ind, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨hS_card, hS_ind⟩
    have hpos : 0 < (ind c).card := Finset.card_pos.mpr ⟨S, hS_mem⟩
    omega
  have h2s_le_U : 2 * s ≤ U.card := by
    have h4s : 4 * s ≤ N := by
      dsimp [N, s]
      have : 4 * t ^ 5 ≤ t * t ^ 5 := Nat.mul_le_mul_right _ (by omega)
      have hpow : t * t ^ 5 = t ^ 6 := by ring
      omega
    omega
  obtain ⟨hU_pos, hG'_cn, hq_lb⟩ := triangleFree_lower_bound G' hG'_tri hG'_ind h2s_le_U hs_pos
  refine ⟨U.card, G', hU_pos, hG'_cn, ?_⟩
  have h2U : (N : ℝ) ≤ 2 * (U.card : ℝ) := by
    have : N ≤ 2 * U.card := by omega
    exact_mod_cast this
  have hU_real_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_pos
  have ht_real_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hfrac : 2 * (s : ℝ) / (U.card : ℝ) ≤ 4 / (t : ℝ) := by
    rw [div_le_div_iff₀ hU_real_pos ht_real_pos]
    have hst : (s : ℝ) * (t : ℝ) = (N : ℝ) := by
      dsimp [N, s]
      push_cast
      ring
    nlinarith
  linarith

private lemma qSup_two : qSup 2 = 1 := by
  apply le_antisymm (qSup_bounds 2 (by omega)).2
  by_contra hlt
  push Not at hlt
  have hε : 0 < 1 - qSup 2 := by linarith
  set t := max 200 (Nat.ceil (4 / (1 - qSup 2)) + 1)
  have ht200 : 200 ≤ t := le_max_left _ _
  have ht_gt : 4 / (1 - qSup 2) < (t : ℝ) := by
    have h1 : 4 / (1 - qSup 2) ≤ (Nat.ceil (4 / (1 - qSup 2)) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (4 / (1 - qSup 2)) + 1 ≤ t := le_max_right _ _
    have h3 : (Nat.ceil (4 / (1 - qSup 2)) : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast h2
    linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : (200 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht200
    linarith
  have h4t : 4 / (t : ℝ) < 1 - qSup 2 := by
    rw [div_lt_iff₀ ht_pos]
    have h1 := (div_lt_iff₀ hε).mp ht_gt
    linarith
  obtain ⟨n, G, hn, hcn, hq⟩ := exists_good_triangleFree t ht200
  have hmem : q G ∈ qSet 2 := ⟨n, G, hn, hcn, rfl⟩
  have hle : q G ≤ qSup 2 := le_csSup (qSet_bddAbove 2) hmem
  linarith

theorem main_proof :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n → 0 ≤ q G ∧ q G < 1) ∧
    (∀ k : ℕ, 1 ≤ k → 0 ≤ qSup k ∧ qSup k ≤ 1) ∧
    qSup 1 = 0 ∧
    qSup 2 = 1 :=
  ⟨fun _ G hn => q_bounds hn G, qSup_bounds, qSup_one, qSup_two⟩

end MO268478Proof

theorem OMA.solution : type_of% @OMA.S_mo_268478.main := MO268478Proof.main_proof
