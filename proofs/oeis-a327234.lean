import OMAStatements.S_oeis_a327234

-- Problem: A327234 conjecture: a(n > 1) = A327373(n) = the BII-number of K_n.
-- Upstream: statements/oeis-a327234.lean (declaration OMA.S_oeis_a327234.main)
-- Credit: @timlantin (AI-assisted: proof found and formalized with Claude Code)
--
-- Proof idea.  Write K for the BII-number of K_n and code(e) = sum of 2^(v-1) over v in e.
-- (1) K_n has cut-connectivity n: removing fewer than n of its vertices leaves a vertex, and
-- any two surviving vertices still share an edge, so what is left is connected; removing all
-- n vertices leaves the empty system.
-- (2) Let m < K and S the set-system of m.  Comparing binary expansions (colex order), there is
-- an edge {i, j} of K_n that is not in S such that every edge of S with a larger code is an
-- edge of K_n.  An edge of S with a smaller code has all its vertices at most n and cannot
-- contain both i and j, and an edge of K_n containing both is {i, j}.  So S lives on the
-- vertices 1..n and no edge of S contains both i and j.  If S has fewer than n vertices its
-- cut-connectivity is below n.  Otherwise removing all vertices but i and j leaves the two
-- disjoint edges {i} and {j}, so the cut-connectivity is at most n - 2.

namespace OMA.P327234
open OMA.S_oeis_a327234 Finset

lemma mem_binIdx {v x : ℕ} : v ∈ binIdx x ↔ 1 ≤ v ∧ x.testBit (v - 1) = true := by
  simp only [binIdx, mem_image, List.mem_toFinset, Nat.mem_bitIndices]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨by omega, by simpa using ha⟩
  · rintro ⟨h1, h2⟩
    exact ⟨v - 1, h2, by omega⟩

lemma code_eq (e : Finset ℕ) (he : ∀ v ∈ e, 1 ≤ v) :
    ∑ v ∈ e, 2 ^ (v - 1) = ∑ k ∈ e.image (· - 1), 2 ^ k := by
  rw [sum_image]
  intro a ha b hb h
  have h' : a - 1 = b - 1 := h
  have := he a ha
  have := he b hb
  omega

lemma binIdx_code (e : Finset ℕ) (he : ∀ v ∈ e, 1 ≤ v) :
    binIdx (∑ v ∈ e, 2 ^ (v - 1)) = e := by
  rw [code_eq e he, binIdx, toFinset_bitIndices_sum_two_pow]
  ext v
  simp only [mem_image]
  constructor
  · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
    have := he b hb
    rwa [Nat.sub_add_cancel this]
  · intro hv
    exact ⟨v - 1, ⟨v, hv, rfl⟩, Nat.sub_add_cancel (he v hv)⟩

lemma code_pos (e : Finset ℕ) (hne : e.Nonempty) : 1 ≤ ∑ v ∈ e, 2 ^ (v - 1) := by
  obtain ⟨v, hv⟩ := hne
  calc 1 ≤ 2 ^ (v - 1) := Nat.one_le_two_pow
    _ ≤ _ := single_le_sum (f := fun v => 2 ^ (v - 1)) (fun _ _ => Nat.zero_le _) hv

lemma code_lt (e : Finset ℕ) (n : ℕ) (he : e ⊆ Icc 1 n) : ∑ v ∈ e, 2 ^ (v - 1) < 2 ^ n := by
  rw [code_eq e (fun v hv => (mem_Icc.1 (he hv)).1)]
  refine Nat.geomSum_lt le_rfl ?_
  intro k hk
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hk
  have := mem_Icc.1 (he hv)
  omega

lemma mem_setSystem {m : ℕ} {e : Finset ℕ} :
    e ∈ setSystem m ↔ ∃ b ∈ m.bitIndices.toFinset, binIdx (b + 1) = e := by
  simp only [setSystem, mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [binIdx, mem_image] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    refine ⟨b + 1, ?_, rfl⟩
    rw [binIdx, mem_image]
    exact ⟨b, hb, rfl⟩

lemma pair_props {n : ℕ} {p : Finset ℕ} (hp : p ∈ completeGraph n) :
    p ⊆ Icc 1 n ∧ p.card = 2 ∧ (∀ v ∈ p, 1 ≤ v) ∧ p.Nonempty := by
  have h := mem_powersetCard.1 hp
  refine ⟨h.1, h.2, fun v hv => (mem_Icc.1 (h.1 hv)).1, ?_⟩
  rw [← card_pos, h.2]
  norm_num

lemma bits_K (n : ℕ) : (bii (completeGraph n)).bitIndices.toFinset
    = (completeGraph n).image (fun e => (∑ v ∈ e, 2 ^ (v - 1)) - 1) := by
  have h : bii (completeGraph n)
      = ∑ c ∈ (completeGraph n).image (fun e => (∑ v ∈ e, 2 ^ (v - 1)) - 1), 2 ^ c := by
    rw [sum_image]
    · rfl
    · intro a ha b hb hab
      have hab' : (∑ v ∈ a, 2 ^ (v - 1)) - 1 = (∑ v ∈ b, 2 ^ (v - 1)) - 1 := hab
      have h1 := code_pos a (pair_props ha).2.2.2
      have h2 := code_pos b (pair_props hb).2.2.2
      have h3 : ∑ v ∈ a, 2 ^ (v - 1) = ∑ v ∈ b, 2 ^ (v - 1) := by omega
      rw [← binIdx_code a (pair_props ha).2.2.1, h3, binIdx_code b (pair_props hb).2.2.1]
  rw [h, toFinset_bitIndices_sum_two_pow]

lemma setSystem_K (n : ℕ) : setSystem (bii (completeGraph n)) = completeGraph n := by
  ext e
  rw [mem_setSystem, bits_K]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hb
    rw [Nat.sub_add_cancel (code_pos p (pair_props hp).2.2.2),
      binIdx_code p (pair_props hp).2.2.1]
    exact hp
  · intro he
    refine ⟨_, mem_image_of_mem _ he, ?_⟩
    rw [Nat.sub_add_cancel (code_pos e (pair_props he).2.2.2),
      binIdx_code e (pair_props he).2.2.1]

lemma cut_le (S : Finset (Finset ℕ)) (D : Finset ℕ) (hD : D ⊆ vertices S)
    (h : ¬ IsConnected (removeVertices S D)) : cutConnectivity S ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl, h⟩

lemma remove_all (S : Finset (Finset ℕ)) : ¬ IsConnected (removeVertices S (vertices S)) := by
  have h : removeVertices S (vertices S) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    rw [removeVertices, mem_erase, mem_image] at ha
    obtain ⟨hne, e, he, rfl⟩ := ha
    apply hne
    rw [sdiff_eq_empty_iff_subset]
    exact fun v hv => mem_biUnion.2 ⟨e, he, hv⟩
  rw [h]
  exact fun hc => not_nonempty_empty hc.1

lemma cut_le_card (S : Finset (Finset ℕ)) : cutConnectivity S ≤ (vertices S).card :=
  cut_le S _ subset_rfl (remove_all S)

lemma vertices_K (n : ℕ) : vertices (completeGraph n) ⊆ Icc 1 n := by
  intro v hv
  obtain ⟨p, hp, hvp⟩ := mem_biUnion.1 hv
  exact (pair_props hp).1 hvp

lemma K_conn (n : ℕ) (hn : 1 < n) (D : Finset ℕ) (hc : D.card < n) :
    IsConnected (removeVertices (completeGraph n) D) := by
  have f1 : ∀ p ∈ completeGraph n, ∀ a ∈ p, a ∉ D →
      p \ D ∈ removeVertices (completeGraph n) D := by
    intro p hp a ha haD
    rw [removeVertices, mem_erase]
    exact ⟨ne_empty_of_mem (mem_sdiff.2 ⟨ha, haD⟩), mem_image_of_mem _ hp⟩
  have f2 : ∀ a ∈ Icc 1 n, ∀ b ∈ Icc 1 n, a ≠ b → ({a, b} : Finset ℕ) ∈ completeGraph n := by
    intro a ha b hb hab
    rw [completeGraph, mem_powersetCard]
    exact ⟨insert_subset ha (singleton_subset_iff.2 hb), card_pair hab⟩
  have f3 : ∀ e ∈ removeVertices (completeGraph n) D, ∃ a ∈ e, a ∈ Icc 1 n ∧ a ∉ D := by
    intro e he
    rw [removeVertices, mem_erase, mem_image] at he
    obtain ⟨hne, p, hp, rfl⟩ := he
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.2 hne
    exact ⟨a, ha, (pair_props hp).1 (mem_sdiff.1 ha).1, (mem_sdiff.1 ha).2⟩
  constructor
  · have hc' : D.card < (Icc 1 n).card := by simpa using hc
    obtain ⟨r, hr, hrD⟩ := exists_mem_notMem_of_card_lt_card hc'
    have hs : ∃ s ∈ Icc 1 n, r ≠ s := by
      have := mem_Icc.1 hr
      by_cases h1 : r = 1
      · exact ⟨2, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · exact ⟨1, mem_Icc.2 ⟨by omega, by omega⟩, h1⟩
    obtain ⟨s, hs, hrs⟩ := hs
    exact ⟨_, f1 _ (f2 r hr s hs hrs) r (mem_insert_self _ _) hrD⟩
  · intro e he f hf
    obtain ⟨a, hae, ha, haD⟩ := f3 e he
    obtain ⟨b, hbf, hb, hbD⟩ := f3 f hf
    by_cases hab : a = b
    · exact Relation.ReflTransGen.single ⟨he, hf, ⟨a, mem_inter.2 ⟨hae, hab ▸ hbf⟩⟩⟩
    · have hg := f1 _ (f2 a ha b hb hab) a (mem_insert_self _ _) haD
      have hag : a ∈ ({a, b} : Finset ℕ) \ D := mem_sdiff.2 ⟨mem_insert_self _ _, haD⟩
      have hbg : b ∈ ({a, b} : Finset ℕ) \ D :=
        mem_sdiff.2 ⟨mem_insert_of_mem (mem_singleton_self _), hbD⟩
      exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single ⟨he, hg, ⟨a, mem_inter.2 ⟨hae, hag⟩⟩⟩)
        ⟨hg, hf, ⟨b, mem_inter.2 ⟨hbg, hbf⟩⟩⟩

lemma cut_K (n : ℕ) (hn : 1 < n) : cutConnectivity (completeGraph n) = n := by
  apply le_antisymm
  · calc cutConnectivity (completeGraph n) ≤ (vertices (completeGraph n)).card := cut_le_card _
      _ ≤ (Icc 1 n).card := card_le_card (vertices_K n)
      _ = n := by simp
  · refine le_csInf ⟨_, ⟨vertices (completeGraph n), subset_rfl, rfl, remove_all _⟩⟩ ?_
    rintro k ⟨D, _, hk, hnc⟩
    by_contra hlt
    exact hnc (K_conn n hn D (by omega))

lemma lower (n m : ℕ) (hm : cutConnectivity (setSystem m) = n) :
    bii (completeGraph n) ≤ m := by
  by_contra hlt
  have h1 : ∑ i ∈ m.bitIndices.toFinset, 2 ^ i
      < ∑ i ∈ (bii (completeGraph n)).bitIndices.toFinset, 2 ^ i := by
    rw [sum_toFinset_bitIndices_two_pow, sum_toFinset_bitIndices_two_pow]
    omega
  rw [geomSum_lt_geomSum_iff_toColex_lt_toColex le_rfl,
    Colex.toColex_lt_toColex_iff_exists_forall_lt] at h1
  obtain ⟨c, hcK, hcm, hbig⟩ := h1
  rw [bits_K] at hcK
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hcK
  have hpp := pair_props hp
  obtain ⟨hpsub, hpcard, -, -⟩ := hpp
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 hpcard
  have hi : i ∈ Icc 1 n := hpsub (mem_insert_self _ _)
  have hj : j ∈ Icc 1 n := hpsub (mem_insert_of_mem (mem_singleton_self _))
  -- every edge of S lies in 1..n and does not contain both i and j
  have L : ∀ e ∈ setSystem m, e ⊆ Icc 1 n ∧ ¬ (i ∈ e ∧ j ∈ e) := by
    intro e he
    obtain ⟨b, hb, rfl⟩ := mem_setSystem.1 he
    by_cases hbK : b ∈ (bii (completeGraph n)).bitIndices.toFinset
    · have hbK' := hbK
      rw [bits_K] at hbK'
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hbK'
      rw [Nat.sub_add_cancel (code_pos q (pair_props hq).2.2.2),
        binIdx_code q (pair_props hq).2.2.1]
      refine ⟨(pair_props hq).1, fun hh => ?_⟩
      have hqe : ({i, j} : Finset ℕ) = q :=
        eq_of_subset_of_card_le (insert_subset hh.1 (singleton_subset_iff.2 hh.2))
          (by rw [(pair_props hq).2.1, card_pair hij])
      rw [← hqe] at hb
      exact hcm hb
    · have hbc := hbig b hb hbK
      have hx : ∑ k ∈ (b + 1).bitIndices.toFinset, 2 ^ k = b + 1 :=
        sum_toFinset_bitIndices_two_pow _
      constructor
      · intro v hv
        obtain ⟨hv1, hvt⟩ := mem_binIdx.1 hv
        have h2 : 2 ^ (v - 1) ≤ b + 1 :=
          Nat.two_pow_le_of_mem_bitIndices (Nat.mem_bitIndices.2 hvt)
        have h3 := code_lt ({i, j} : Finset ℕ) n hpsub
        have h4 : 2 ^ (v - 1) < 2 ^ n := by omega
        have h5 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h4
        exact mem_Icc.2 ⟨hv1, by omega⟩
      · rintro ⟨hie, hje⟩
        have hsub : ({i, j} : Finset ℕ).image (· - 1) ⊆ (b + 1).bitIndices.toFinset := by
          intro k hk
          obtain ⟨v, hv, rfl⟩ := mem_image.1 hk
          rw [List.mem_toFinset, Nat.mem_bitIndices]
          rcases mem_insert.1 hv with h | h
          · rw [h]; exact (mem_binIdx.1 hie).2
          · rw [mem_singleton.1 h]; exact (mem_binIdx.1 hje).2
        have h6 := sum_le_sum_of_subset (f := fun k => 2 ^ k) hsub
        rw [← code_eq _ (fun v hv => (mem_Icc.1 (hpsub hv)).1), hx] at h6
        omega
  have hV : vertices (setSystem m) ⊆ Icc 1 n := by
    intro v hv
    obtain ⟨e, he, hve⟩ := mem_biUnion.1 hv
    exact (L e he).1 hve
  have hcard : n ≤ (vertices (setSystem m)).card := hm ▸ cut_le_card _
  have hVeq : vertices (setSystem m) = Icc 1 n :=
    eq_of_subset_of_card_le hV (by simpa using hcard)
  have hiD : i ∉ vertices (setSystem m) \ {i, j} := fun h => (mem_sdiff.1 h).2 (by simp)
  have hjD : j ∉ vertices (setSystem m) \ {i, j} := fun h => (mem_sdiff.1 h).2 (by simp)
  have hDlt : (vertices (setSystem m) \ {i, j}).card < (vertices (setSystem m)).card :=
    card_lt_card (sdiff_ssubset (by rw [hVeq]; exact hpsub) ⟨i, mem_insert_self _ _⟩)
  have hnc : ¬ IsConnected (removeVertices (setSystem m) (vertices (setSystem m) \ {i, j})) := by
    rintro ⟨-, hch⟩
    have hT : ∀ a ∈ removeVertices (setSystem m) (vertices (setSystem m) \ {i, j}),
        (∀ x ∈ a, x = i ∨ x = j) ∧ ¬ (i ∈ a ∧ j ∈ a) := by
      intro a ha
      rw [removeVertices, mem_erase, mem_image] at ha
      obtain ⟨-, e, he, rfl⟩ := ha
      refine ⟨fun x hx => ?_, fun hh => (L e he).2 ⟨(mem_sdiff.1 hh.1).1, (mem_sdiff.1 hh.2).1⟩⟩
      obtain ⟨hxe, hxD⟩ := mem_sdiff.1 hx
      by_contra hne
      apply hxD
      rw [mem_sdiff, hVeq]
      exact ⟨(L e he).1 hxe, by simpa using hne⟩
    have hmem : ∀ v ∈ vertices (setSystem m), v ∉ vertices (setSystem m) \ {i, j} →
        ∃ a ∈ removeVertices (setSystem m) (vertices (setSystem m) \ {i, j}), v ∈ a := by
      intro v hv hvD
      obtain ⟨e, he, hve⟩ := mem_biUnion.1 hv
      refine ⟨e \ _, ?_, mem_sdiff.2 ⟨hve, hvD⟩⟩
      rw [removeVertices, mem_erase]
      exact ⟨ne_empty_of_mem (mem_sdiff.2 ⟨hve, hvD⟩), mem_image_of_mem _ he⟩
    obtain ⟨ai, hai, hiai⟩ := hmem i (hVeq ▸ hi) hiD
    obtain ⟨aj, haj, hjaj⟩ := hmem j (hVeq ▸ hj) hjD
    have key : ∀ g, Relation.ReflTransGen
        (fun a b => a ∈ removeVertices (setSystem m) (vertices (setSystem m) \ {i, j}) ∧
          b ∈ removeVertices (setSystem m) (vertices (setSystem m) \ {i, j}) ∧
          (a ∩ b).Nonempty) ai g → i ∈ g := by
      intro g hg
      induction hg with
      | refl => exact hiai
      | tail _ hbc ih =>
        obtain ⟨hb, -, x, hx⟩ := hbc
        rw [mem_inter] at hx
        rcases (hT _ hb).1 x hx.1 with h | h
        · rw [h] at hx; exact hx.2
        · rw [h] at hx; exact absurd ⟨ih, hx.1⟩ (hT _ hb).2
    exact (hT _ haj).2 ⟨key aj (hch ai hai aj haj), hjaj⟩
  have hfin := cut_le _ _ sdiff_subset hnc
  rw [hm] at hfin
  have hVc : (vertices (setSystem m)).card = n := by rw [hVeq]; simp
  omega

end OMA.P327234

theorem OMA.solution : type_of% @OMA.S_oeis_a327234.main := by
  intro n hn
  refine ⟨?_, fun m hm => OMA.P327234.lower n m hm⟩
  show OMA.S_oeis_a327234.cutConnectivity
    (OMA.S_oeis_a327234.setSystem (OMA.S_oeis_a327234.bii (OMA.S_oeis_a327234.completeGraph n))) = n
  rw [OMA.P327234.setSystem_K]
  exact OMA.P327234.cut_K n hn
