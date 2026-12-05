import OMAStatements.S_arxiv_2404_05963
import Mathlib

-- Problem: a graph of order n ≥ 6 has fewer than binom(n, n/2) minimal forts
-- (arXiv:2404.05963, Corollary 6, Becker, Cameron, Hanely, Ong and Previte).
-- Upstream: statements/arxiv-2404.05963.lean (declaration OMA.S_arxiv_2404_05963.main)
-- Proof: the minimal forts form an antichain. If one has a size whose binomial coefficient is
-- below the middle one, the LYM inequality is strict. Otherwise every minimal fort has size
-- floor(n/2) or ceil(n/2). The argument of Lemma 4 and Theorem 5 of the paper shows that for
-- s in {floor(n/2), ceil(n/2)} not every s-set is a minimal fort. For n even this removes one
-- set from the middle layer. For n odd a strict local LYM inequality between the two middle
-- layers (the swap graph on (k+1)-sets is connected) finishes the count.

namespace OMA.P_arxiv_2404_05963

open Finset OMA.S_arxiv_2404_05963

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The neighbourhood of `u` as a finite set. -/
noncomputable def nb (G : SimpleGraph (Fin n)) (u : Fin n) : Finset (Fin n) := by
  classical exact univ.filter (G.Adj u)

theorem mem_nb {u x : Fin n} : x ∈ nb G u ↔ G.Adj u x := by
  classical
  unfold nb
  simp

theorem not_unique {F : Finset (Fin n)} {x a b : Fin n} (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b)
    (hxa : G.Adj x a) (hxb : G.Adj x b) : ¬ ∃! u, u ∈ F ∧ G.Adj x u := by
  rintro ⟨u, _, hu⟩
  exact hab ((hu a ⟨ha, hxa⟩).trans (hu b ⟨hb, hxb⟩).symm)

theorem twins_fort {a b : Fin n} (hab : a ≠ b)
    (h : ∀ x, x ≠ a → x ≠ b → (G.Adj x a ↔ G.Adj x b)) : IsFort G {a, b} := by
  refine ⟨⟨a, by simp⟩, fun x hx => ?_⟩
  simp only [mem_insert, mem_singleton, not_or] at hx
  have hiff := h x hx.1 hx.2
  rintro ⟨u, ⟨hu, hxu⟩, huniq⟩
  simp only [mem_insert, mem_singleton] at hu
  rcases hu with hu | hu
  · rw [hu] at hxu
    have := huniq b ⟨by simp, hiff.1 hxu⟩
    exact hab (this.trans hu).symm
  · rw [hu] at hxu
    have := huniq a ⟨by simp, hiff.2 hxu⟩
    exact hab (this.trans hu)

theorem exists_minimal : ∀ F : Finset (Fin n), IsFort G F → ∃ F' ⊆ F, IsMinimalFort G F' := by
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
    intro hF
    by_cases hmin : ∀ F', F' ⊂ F → ¬ IsFort G F'
    · exact ⟨F, subset_rfl, hF, hmin⟩
    · push Not at hmin
      obtain ⟨F', hlt, hF'⟩ := hmin
      obtain ⟨F'', hsub, hm⟩ := ih F' hlt hF'
      exact ⟨F'', hsub.trans hlt.subset, hm⟩

/-- Lemma 4 and Theorem 5 of the paper: for `3 ≤ s ≤ n - 3`, not every `s`-set is a minimal
fort. -/
theorem no_layer {s : ℕ} (hs3 : 3 ≤ s) (hsn : s + 3 ≤ n) :
    ∃ X : Finset (Fin n), X.card = s ∧ ¬ IsMinimalFort G X := by
  by_contra hcon
  push Not at hcon
  have hfort : ∀ X : Finset (Fin n), X.card = s → IsFort G X := fun X hX => (hcon X hX).1
  have hsmall : ∀ T : Finset (Fin n), T.card < s → ¬ IsFort G T := by
    intro T hT hTf
    obtain ⟨X, hTX, -, hXcard⟩ :=
      Finset.exists_subsuperset_card_eq (s := T) (t := univ) (n := s) (subset_univ _) hT.le
        (by simp; omega)
    exact (hcon X hXcard).2 T (Finset.ssubset_iff_subset_ne.2 ⟨hTX, by rintro rfl; omega⟩) hTf
  -- every vertex has degree at least n - s + 1 (Lemma 4)
  have hdeg : ∀ u, n - s + 1 ≤ (nb G u).card := by
    intro u
    by_contra hlt
    push Not at hlt
    have hu_nb : u ∉ nb G u := fun h => G.irrefl (mem_nb.1 h)
    rcases (nb G u).eq_empty_or_nonempty with hN | ⟨w, hw⟩
    · apply hsmall {u} (by simp; omega)
      refine ⟨⟨u, by simp⟩, fun v hv => ?_⟩
      rintro ⟨z, ⟨hz, hvz⟩, -⟩
      simp only [mem_singleton] at hz
      rw [hz] at hvz
      have : v ∈ nb G u := mem_nb.2 hvz.symm
      rw [hN] at this
      simp at this
    · set R := univ \ insert u (nb G u) with hR
      have hRcard : s - 1 ≤ R.card := by
        rw [hR, card_univ_sdiff, card_insert_of_notMem hu_nb, Fintype.card_fin]
        omega
      obtain ⟨R', hR'R, hR'card⟩ := Finset.exists_subset_card_eq hRcard
      have hmemR : ∀ x, x ∈ R ↔ x ≠ u ∧ x ∉ nb G u := by
        intro x
        simp [hR]
      have hw_notin : w ∉ R' := fun h => ((hmemR w).1 (hR'R h)).2 hw
      have hX := hfort (insert w R') (by rw [card_insert_of_notMem hw_notin, hR'card]; omega)
      apply hX.2 u
      · intro h
        rw [mem_insert] at h
        rcases h with h | h
        · rw [← h] at hw
          exact hu_nb hw
        · exact ((hmemR u).1 (hR'R h)).1 rfl
      · refine ⟨w, ⟨mem_insert_self _ _, mem_nb.1 hw⟩, fun z hz => ?_⟩
        obtain ⟨hz, huz⟩ := hz
        rw [mem_insert] at hz
        rcases hz with hz | hz
        · exact hz
        · exact absurd (mem_nb.2 huz) ((hmemR z).1 (hR'R hz)).2
  -- Theorem 5
  obtain ⟨S, -, hScard⟩ :=
    Finset.exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := s - 1) (by simp; omega)
  have hSnot := hsmall S (by omega)
  have hSne : S.Nonempty := card_pos.1 (by omega)
  have hex : ∃ u, u ∉ S ∧ ∃! z, z ∈ S ∧ G.Adj u z := by
    by_contra h
    exact hSnot ⟨hSne, fun x hx hx1 => h ⟨x, hx, hx1⟩⟩
  obtain ⟨u, huS, v, ⟨hvS, huv⟩, hvuniq⟩ := hex
  set Sh := univ \ insert u S with hSh
  have hShcard : Sh.card = n - s := by
    rw [hSh, card_univ_sdiff, card_insert_of_notMem huS, Fintype.card_fin, hScard]
    omega
  have hmemSh : ∀ x, x ∈ Sh ↔ x ≠ u ∧ x ∉ S := by
    intro x
    simp [hSh]
  have hNu : nb G u = insert v Sh := by
    apply eq_of_subset_of_card_le
    · intro x hx
      have hux := mem_nb.1 hx
      rw [mem_insert, hmemSh]
      by_cases hxS : x ∈ S
      · left
        exact hvuniq x ⟨hxS, hux⟩
      · right
        refine ⟨fun h => ?_, hxS⟩
        rw [h] at hux
        exact G.irrefl hux
    · calc (insert v Sh).card ≤ Sh.card + 1 := card_insert_le _ _
        _ = n - s + 1 := by rw [hShcard]
        _ ≤ (nb G u).card := hdeg u
  have hadj_u : ∀ x ∈ Sh, G.Adj u x := fun x hx => mem_nb.1 (hNu ▸ mem_insert_of_mem hx)
  have hSh_S : ∀ x ∈ Sh, ∃ y ∈ S, G.Adj x y := by
    intro x hx
    by_contra hno
    push Not at hno
    have hsub : nb G x ⊆ insert u (Sh.erase x) := by
      intro y hy
      have hxy := mem_nb.1 hy
      rw [mem_insert, mem_erase, hmemSh]
      by_cases hyu : y = u
      · left
        exact hyu
      · right
        refine ⟨fun h => ?_, hyu, fun hyS => hno y hyS hxy⟩
        rw [h] at hxy
        exact G.irrefl hxy
    have h1 := card_le_card hsub
    have h2 := card_insert_le u (Sh.erase x)
    have h3 := card_erase_of_mem hx
    have h4 := hdeg x
    omega
  have hcard2 : ∀ a b : Fin n, ({a, b} : Finset (Fin n)).card < s := fun a b =>
    lt_of_le_of_lt (card_le_two) (by omega)
  by_cases hc1 : ∃ w ∈ Sh, ∀ y ∈ S, G.Adj w y → y = v
  · -- Case 1: `u` and `w` are twins
    obtain ⟨w, hwSh, hwv⟩ := hc1
    have hwSh' := (hmemSh w).1 hwSh
    have hNw : nb G w = insert v (insert u (Sh.erase w)) := by
      apply eq_of_subset_of_card_le
      · intro y hy
        have hwy := mem_nb.1 hy
        rw [mem_insert, mem_insert, mem_erase, hmemSh]
        by_cases hyS : y ∈ S
        · left
          exact hwv y hyS hwy
        · right
          by_cases hyu : y = u
          · left
            exact hyu
          · right
            refine ⟨fun h => ?_, hyu, hyS⟩
            rw [h] at hwy
            exact G.irrefl hwy
      · have h1 := card_insert_le v (insert u (Sh.erase w))
        have h2 := card_insert_le u (Sh.erase w)
        have h3 := card_erase_of_mem hwSh
        have h4 := hdeg w
        omega
    apply hsmall {u, w} (hcard2 u w)
    apply twins_fort (fun h => hwSh'.1 h.symm)
    intro x hxu hxw
    rw [G.adj_comm x u, G.adj_comm x w, ← mem_nb, ← mem_nb, hNu, hNw]
    simp only [mem_insert, mem_erase]
    tauto
  push Not at hc1
  by_cases hc2 : ∀ y ∈ S, ¬ G.Adj v y
  · -- Case 2: `u` and `v` are twins
    have hNv : nb G v = insert u Sh := by
      apply eq_of_subset_of_card_le
      · intro y hy
        have hvy := mem_nb.1 hy
        rw [mem_insert, hmemSh]
        by_cases hyu : y = u
        · left
          exact hyu
        · right
          exact ⟨hyu, fun hyS => hc2 y hyS hvy⟩
      · calc (insert u Sh).card ≤ Sh.card + 1 := card_insert_le _ _
          _ = n - s + 1 := by rw [hShcard]
          _ ≤ (nb G v).card := hdeg v
    apply hsmall {u, v} (hcard2 u v)
    apply twins_fort (fun h => huS (by rw [h]; exact hvS))
    intro x hxu hxv
    rw [G.adj_comm x u, G.adj_comm x v, ← mem_nb, ← mem_nb, hNu, hNv]
    simp only [mem_insert]
    tauto
  -- Case 3: `(S \ {v}) ∪ {u}` is a fort with `s - 1` vertices
  push Not at hc2
  obtain ⟨y0, hy0S, hvy0⟩ := hc2
  have hcard3 : (insert u (S.erase v)).card < s := by
    have h1 := card_insert_le u (S.erase v)
    have h2 := card_erase_of_mem hvS
    omega
  apply hsmall _ hcard3
  refine ⟨⟨u, mem_insert_self _ _⟩, fun x hx => ?_⟩
  rw [mem_insert, mem_erase] at hx
  push Not at hx
  by_cases hxv : x = v
  · rw [hxv]
    have hy0v : y0 ≠ v := (G.ne_of_adj hvy0).symm
    exact not_unique (mem_insert_self _ _) (mem_insert_of_mem (mem_erase.2 ⟨hy0v, hy0S⟩))
      (fun h => huS (by rw [h]; exact hy0S)) huv.symm hvy0
  · have hxSh : x ∈ Sh := (hmemSh x).2 ⟨hx.1, hx.2 hxv⟩
    obtain ⟨y, hyS, hxy, hyv⟩ := hc1 x hxSh
    exact not_unique (mem_insert_self _ _) (mem_insert_of_mem (mem_erase.2 ⟨hyv, hyS⟩))
      (fun h => huS (by rw [h]; exact hyS)) (hadj_u x hxSh).symm hxy

/-- Binomial coefficients away from the middle are strictly below the middle one. -/
theorem choose_lt_middle {s : ℕ} (hs : s ≤ n) (h1 : s ≠ n / 2) (h2 : s ≠ n - n / 2) :
    n.choose s < n.choose (n / 2) := by
  have key : ∀ r, r < n / 2 → n.choose r < n.choose (n / 2) := by
    intro r hr
    have hstep : n.choose r < n.choose (r + 1) := by
      have heq := Nat.choose_succ_right_eq n r
      have hpos : 0 < n.choose r := Nat.choose_pos (by omega)
      have hnr : r + 2 ≤ n - r := by omega
      by_contra hle
      push Not at hle
      have : n.choose (r + 1) * (r + 1) < n.choose r * (n - r) := by
        calc n.choose (r + 1) * (r + 1) ≤ n.choose r * (r + 1) := Nat.mul_le_mul_right _ hle
          _ < n.choose r * (n - r) := Nat.mul_lt_mul_of_pos_left (by omega) hpos
      omega
    exact lt_of_lt_of_le hstep (Nat.choose_le_middle (r + 1) n)
  rcases lt_or_gt_of_ne h1 with h | h
  · exact key s h
  · rw [← Nat.choose_symm hs]
    exact key (n - s) (by omega)

theorem card_le_n (F : Finset (Fin n)) : F.card ≤ n := by
  simpa using card_le_univ F

/-- Strict LYM: one member of a non-middle size makes the antichain smaller than Sperner. -/
theorem card_lt_of_small {M : Finset (Finset (Fin n))}
    (hM : IsAntichain (· ⊆ ·) (M : Set (Finset (Fin n)))) {F : Finset (Fin n)} (hF : F ∈ M)
    (hlt : n.choose F.card < n.choose (n / 2)) : M.card < n.choose (n / 2) := by
  have hlym := Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℚ) hM
  simp only [Fintype.card_fin] at hlym
  have hpos : (0 : ℚ) < n.choose (n / 2) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self _ _)
  have hsum : ∑ _s ∈ M, ((n.choose (n / 2) : ℚ))⁻¹ < ∑ s ∈ M, ((n.choose s.card : ℚ))⁻¹ := by
    apply Finset.sum_lt_sum
    · intro s _
      apply inv_anti₀
      · exact_mod_cast Nat.choose_pos (card_le_n s)
      · exact_mod_cast Nat.choose_le_middle _ _
    · refine ⟨F, hF, inv_strictAnti₀ ?_ (by exact_mod_cast hlt)⟩
      exact_mod_cast Nat.choose_pos (card_le_n F)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have h2 : (M.card : ℚ) * (n.choose (n / 2) : ℚ)⁻¹ < 1 := lt_of_lt_of_le hsum hlym
  rw [mul_inv_lt_iff₀ hpos, one_mul] at h2
  exact_mod_cast h2

/-- A family inside one layer that misses a set of that layer. -/
theorem card_lt_layer {M : Finset (Finset (Fin n))} {k : ℕ} (hsub : ∀ F ∈ M, F.card = k)
    {X : Finset (Fin n)} (hX : X.card = k) (hXM : X ∉ M) : M.card < n.choose k := by
  have hXmem : X ∈ powersetCard k (univ : Finset (Fin n)) :=
    mem_powersetCard.2 ⟨subset_univ _, hX⟩
  have hMsub : M ⊆ (powersetCard k (univ : Finset (Fin n))).erase X := fun F hF =>
    mem_erase.2 ⟨fun h => hXM (h ▸ hF), mem_powersetCard.2 ⟨subset_univ _, hsub F hF⟩⟩
  have h2 := card_le_card hMsub
  rw [card_erase_of_mem hXmem, card_powersetCard, card_univ, Fintype.card_fin] at h2
  have : 0 < n.choose k := Nat.choose_pos (hX ▸ card_le_n X)
  omega

/-- Strict local LYM between the two middle layers when `n = 2k + 1`. -/
theorem shadow_card_gt {k : ℕ} (hn : n = 2 * k + 1) {B : Finset (Finset (Fin n))}
    (hB : ∀ s ∈ B, s.card = k + 1) (hne : B.Nonempty) {Y : Finset (Fin n)}
    (hY : Y.card = k + 1) (hYB : Y ∉ B) : B.card < (shadow B).card := by
  classical
  have hspec : ∃ t ∈ shadow B, ∃ x, x ∉ t ∧ insert x t ∉ B := by
    by_contra hcon
    push Not at hcon
    have hswap : ∀ s ∈ B, ∀ a ∈ s, ∀ b, b ∉ s → insert b (s.erase a) ∈ B := by
      intro s hs a ha b hb
      exact hcon (s.erase a) (mem_shadow_iff.2 ⟨s, hs, a, ha, rfl⟩) b
        (fun h => hb (mem_of_mem_erase h))
    have key : ∀ m, ∀ s ∈ B, ∀ Z : Finset (Fin n), Z.card = k + 1 → (Z \ s).card = m →
        Z ∈ B := by
      intro m
      induction m with
      | zero =>
        intro s hs Z hZ h0
        have hZs : Z ⊆ s := by rwa [card_eq_zero, sdiff_eq_empty_iff_subset] at h0
        have := eq_of_subset_of_card_le hZs (by rw [hB s hs, hZ])
        rwa [this]
      | succ m ih =>
        intro s hs Z hZ hm
        obtain ⟨b, hb⟩ : (Z \ s).Nonempty := card_pos.1 (by omega)
        have hsz : (s \ Z).card = (Z \ s).card := by
          have h1 := card_sdiff_add_card_inter s Z
          have h2 := card_sdiff_add_card_inter Z s
          rw [inter_comm] at h2
          have := hB s hs
          omega
        obtain ⟨a, ha⟩ : (s \ Z).Nonempty := card_pos.1 (by omega)
        rw [mem_sdiff] at ha hb
        refine ih (insert b (s.erase a)) (hswap s hs a ha.1 b hb.2) Z hZ ?_
        have hset : Z \ insert b (s.erase a) = (Z \ s).erase b := by
          ext x
          simp only [mem_sdiff, mem_insert, mem_erase]
          constructor
          · rintro ⟨hxZ, hx⟩
            push Not at hx
            exact ⟨hx.1, hxZ, fun hxs => hx.2 (fun hxa => ha.2 (hxa ▸ hxZ)) hxs⟩
          · rintro ⟨hxb, hxZ, hxs⟩
            exact ⟨hxZ, fun h => h.elim hxb (fun h' => hxs h'.2)⟩
        rw [hset, card_erase_of_mem (mem_sdiff.2 hb)]
        omega
    obtain ⟨s0, hs0⟩ := hne
    exact hYB (key _ s0 hs0 Y hY rfl)
  obtain ⟨t0, ht0, x0, hx0t, hx0B⟩ := hspec
  have hshsize : ∀ t ∈ shadow B, t.card = k := by
    intro t ht
    obtain ⟨s, hs, a, ha, rfl⟩ := mem_shadow_iff.1 ht
    rw [card_erase_of_mem ha, hB s hs]
    simp
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := B) (t := shadow B) (r := fun s t => t ⊆ s)
  have hL : ∀ s ∈ B, k + 1 ≤ ((shadow B).bipartiteAbove (fun s t => t ⊆ s) s).card := by
    intro s hs
    have hsub : s.image s.erase ⊆ (shadow B).bipartiteAbove (fun s t => t ⊆ s) s := by
      intro t ht
      obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
      rw [mem_bipartiteAbove]
      exact ⟨mem_shadow_iff.2 ⟨s, hs, a, ha, rfl⟩, erase_subset _ _⟩
    calc k + 1 = s.card := (hB s hs).symm
      _ = (s.image s.erase).card := (card_image_of_injOn s.erase_injOn).symm
      _ ≤ _ := card_le_card hsub
  have hR : ∀ t ∈ shadow B, (B.bipartiteBelow (fun s t => t ⊆ s) t).card ≤ k + 1 := by
    intro t ht
    have hsub : B.bipartiteBelow (fun s t => t ⊆ s) t ⊆ (univ \ t).image (fun x => insert x t) := by
      intro s hs
      rw [mem_bipartiteBelow] at hs
      obtain ⟨x, hx, rfl⟩ :=
        Finset.exists_eq_insert_iff.2 ⟨hs.2, by rw [hshsize t ht, hB s hs.1]⟩
      exact mem_image.2 ⟨x, by simpa using hx, rfl⟩
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (univ \ t).card := card_image_le
      _ = k + 1 := by rw [card_univ_sdiff, Fintype.card_fin, hshsize t ht]; omega
  have hR0 : (B.bipartiteBelow (fun s t => t ⊆ s) t0).card < k + 1 := by
    have hsub : B.bipartiteBelow (fun s t => t ⊆ s) t0 ⊆
        ((univ \ t0).erase x0).image (fun x => insert x t0) := by
      intro s hs
      rw [mem_bipartiteBelow] at hs
      obtain ⟨x, hx, rfl⟩ :=
        Finset.exists_eq_insert_iff.2 ⟨hs.2, by rw [hshsize t0 ht0, hB s hs.1]⟩
      refine mem_image.2 ⟨x, ?_, rfl⟩
      rw [mem_erase, mem_sdiff]
      exact ⟨fun h => hx0B (h ▸ hs.1), mem_univ _, hx⟩
    have hx0mem : x0 ∈ univ \ t0 := by simpa using hx0t
    calc _ ≤ _ := card_le_card hsub
      _ ≤ ((univ \ t0).erase x0).card := card_image_le
      _ < k + 1 := by
        rw [card_erase_of_mem hx0mem, card_univ_sdiff, Fintype.card_fin, hshsize t0 ht0]
        omega
  have h1 : B.card • (k + 1) ≤ ∑ s ∈ B, ((shadow B).bipartiteAbove (fun s t => t ⊆ s) s).card :=
    Finset.card_nsmul_le_sum _ _ _ hL
  have h2 : ∑ t ∈ shadow B, (B.bipartiteBelow (fun s t => t ⊆ s) t).card <
      (shadow B).card * (k + 1) := by
    calc _ < ∑ _t ∈ shadow B, (k + 1) := Finset.sum_lt_sum hR ⟨t0, ht0, hR0⟩
      _ = _ := by rw [sum_const, smul_eq_mul]
  rw [smul_eq_mul] at h1
  have h3 : B.card * (k + 1) < (shadow B).card * (k + 1) := lt_of_le_of_lt h1 (hdc ▸ h2)
  exact Nat.lt_of_mul_lt_mul_right h3

/-- An antichain inside the two middle layers of an odd ground set that misses one set of each
layer is smaller than Sperner's bound. -/
theorem card_lt_two_layers {k : ℕ} (hn : n = 2 * k + 1) {M : Finset (Finset (Fin n))}
    (hM : IsAntichain (· ⊆ ·) (M : Set (Finset (Fin n))))
    (hsz : ∀ F ∈ M, F.card = k ∨ F.card = k + 1) {X Y : Finset (Fin n)} (hX : X.card = k)
    (hXM : X ∉ M) (hY : Y.card = k + 1) (hYM : Y ∉ M) : M.card < n.choose k := by
  classical
  set A := M.filter (fun F => F.card = k) with hA
  set B := M.filter (fun F => ¬ F.card = k) with hBdef
  have hMAB : A.card + B.card = M.card := card_filter_add_card_filter_not _
  have hBsz : ∀ s ∈ B, s.card = k + 1 := by
    intro s hs
    rw [hBdef, mem_filter] at hs
    rcases hsz s hs.1 with h | h
    · exact absurd h hs.2
    · exact h
  rcases B.eq_empty_or_nonempty with hB0 | hBne
  · rw [hB0, card_empty, add_zero] at hMAB
    rw [← hMAB]
    exact card_lt_layer (fun F hF => (mem_filter.1 hF).2) hX (fun h => hXM (mem_filter.1 h).1)
  · have hdisj : ∀ t ∈ A, t ∉ shadow B := by
      intro t ht htB
      obtain ⟨s, hs, a, ha, rfl⟩ := mem_shadow_iff.1 htB
      have hsM := (mem_filter.1 hs).1
      have htM := (mem_filter.1 ht).1
      exact hM (mem_coe.2 htM) (mem_coe.2 hsM) (fun h => (s.erase_ssubset ha).ne h)
        (erase_subset a s)
    have hshsub : shadow B ⊆ powersetCard k (univ : Finset (Fin n)) := by
      intro t ht
      obtain ⟨s, hs, a, ha, rfl⟩ := mem_shadow_iff.1 ht
      refine mem_powersetCard.2 ⟨subset_univ _, ?_⟩
      rw [card_erase_of_mem ha, hBsz s hs]
      simp
    have hAsub : A ⊆ powersetCard k (univ : Finset (Fin n)) \ shadow B := fun t ht =>
      mem_sdiff.2 ⟨mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 ht).2⟩, hdisj t ht⟩
    have hAle := card_le_card hAsub
    have hsd := card_sdiff_add_card_eq_card hshsub
    have hshle := card_le_card hshsub
    rw [card_powersetCard, card_univ, Fintype.card_fin] at hsd hshle
    have hBlt := shadow_card_gt hn hBsz hBne hY (fun h => hYM (mem_filter.1 h).1)
    omega

theorem antichain (G : SimpleGraph (Fin n)) [DecidablePred (IsMinimalFort G)] :
    IsAntichain (· ⊆ ·)
      (((univ : Finset (Finset (Fin n))).filter (IsMinimalFort G)) : Set (Finset (Fin n))) := by
  intro F1 h1 F2 h2 hne hsub
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h1 h2
  exact h2.2 F1 (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩) h1.1

end OMA.P_arxiv_2404_05963

open OMA.P_arxiv_2404_05963 OMA.S_arxiv_2404_05963 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05963.main := by
  intro n hn G
  classical
  set M := (univ : Finset (Finset (Fin n))).filter (IsMinimalFort G) with hMdef
  have hset : {F : Finset (Fin n) | IsMinimalFort G F} = (M : Set (Finset (Fin n))) := by
    ext F
    simp [hMdef]
  rw [hset, Set.ncard_coe_finset]
  have hanti := antichain G
  by_cases hsmall : ∃ F ∈ M, n.choose F.card < n.choose (n / 2)
  · obtain ⟨F, hF, hlt⟩ := hsmall
    exact card_lt_of_small hanti hF hlt
  push Not at hsmall
  have hsizes : ∀ F ∈ M, F.card = n / 2 ∨ F.card = n - n / 2 := by
    intro F hF
    by_contra h
    push Not at h
    exact absurd (choose_lt_middle (card_le_n F) h.1 h.2) (not_lt.2 (hsmall F hF))
  have hnotM : ∀ X : Finset (Fin n), ¬ IsMinimalFort G X → X ∉ M := fun X hX h =>
    hX (mem_filter.1 h).2
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨X, hX, hXmin⟩ := no_layer (G := G) (s := n / 2) (by omega) (by omega)
    exact card_lt_layer (fun F hF => by rcases hsizes F hF with h | h <;> omega) hX
      (hnotM X hXmin)
  · have h2 : n / 2 = k := by omega
    obtain ⟨X, hX, hXmin⟩ := no_layer (G := G) (s := k) (by omega) (by omega)
    obtain ⟨Y, hY, hYmin⟩ := no_layer (G := G) (s := k + 1) (by omega) (by omega)
    rw [h2]
    exact card_lt_two_layers hk hanti (fun F hF => by rcases hsizes F hF with h | h <;> omega)
      hX (hnotM X hXmin) hY (hnotM Y hYmin)
