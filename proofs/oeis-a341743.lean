import OMAStatements.S_oeis_a341743

namespace OeisA341743Proof

open SimpleGraph

private def IsGood (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ (∀ v, Even (G.neighborSet v).ncard) ∧ G.edgeSet.ncard = n + 1

private lemma ncard_nbr {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]

private lemma ncard_edge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← Set.ncard_coe_finset, G.coe_edgeFinset]

private lemma T_four : OMA.S_oeis_a341743.T 4 5 = 0 := by
  classical
  have h : {G : SimpleGraph (Fin 4) | IsGood 4 G} = ∅ := by
    ext G; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hev, hed⟩
    rw [ncard_edge] at hed
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hle : ∀ v : Fin 4, G.degree v ≤ 2 := fun v => by
      have : G.degree v < 4 := G.degree_lt_card_verts v
      rcases (ncard_nbr G v ▸ hev v) with ⟨r, hr⟩; omega
    have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hle v
    simp at this; omega
  change {G : SimpleGraph (Fin 4) | IsGood 4 G}.ncard = 0
  rw [h, Set.ncard_empty]

/-! ### Embedded cycles and figure-eight graphs -/

private lemma fin_add_one_ne {m : ℕ} (i : Fin (m + 3)) : i + 1 ≠ i := by
  intro h
  have h1 : (1 : Fin (m + 3)) = 0 := by rw [← add_sub_cancel_left i 1, h, sub_self]
  have hv := congrArg Fin.val h1
  rw [show (1 : Fin (m + 3)).val = 1 % (m + 3) from rfl, Fin.val_zero,
    Nat.mod_eq_of_lt (by omega : 1 < m + 3)] at hv; omega

private lemma fin_sub_ne_add {m : ℕ} (i : Fin (m + 3)) : i - 1 ≠ i + 1 := by
  intro h
  have h2 : (1 : Fin (m + 3)) + 1 = 0 := by
    have h0 : (i + 1) - (i - 1) = 0 := by rw [h, sub_self]
    rwa [sub_sub_eq_add_sub, add_assoc, add_sub_cancel_left] at h0
  have hv := congrArg Fin.val h2
  rw [Fin.val_add, show (1 : Fin (m + 3)).val = 1 % (m + 3) from rfl, Fin.val_zero,
    Nat.mod_eq_of_lt (by omega : 1 < m + 3), Nat.mod_eq_of_lt (by omega : 1 + 1 < m + 3)] at hv; omega

private lemma fin_mk_add_one {m t : ℕ} (ht : t + 1 < m + 3) :
    (⟨t, by omega⟩ : Fin (m + 3)) + 1 = ⟨t + 1, ht⟩ := by
  ext; rw [Fin.val_add, show (1 : Fin (m + 3)).val = 1 % (m + 3) from rfl,
    Nat.mod_eq_of_lt (by omega : 1 < m + 3)]; dsimp only; exact Nat.mod_eq_of_lt ht

private lemma fin_last_add_one (m : ℕ) : (⟨m + 2, by omega⟩ : Fin (m + 3)) + 1 = 0 := by
  ext; rw [Fin.val_add, show (1 : Fin (m + 3)).val = 1 % (m + 3) from rfl, Fin.val_zero,
    Nat.mod_eq_of_lt (by omega : 1 < m + 3)]; dsimp only; exact Nat.mod_self (m + 3)

private lemma fin_mk_sub_one {m t : ℕ} (ht1 : 1 ≤ t) (htm : t < m + 3) :
    (⟨t, htm⟩ : Fin (m + 3)) - 1 = ⟨t - 1, by omega⟩ := by
  symm; apply eq_sub_iff_add_eq.mpr
  convert fin_mk_add_one (m := m) (t := t - 1) (by omega) using 1; ext; dsimp; omega

private def cyc {n m : ℕ} (a : Fin (m + 3) ↪ Fin n) : SimpleGraph (Fin n) where
  Adj u v := ∃ i : Fin (m + 3), (u = a i ∧ v = a (i + 1)) ∨ (u = a (i + 1) ∧ v = a i)
  symm := ⟨fun _ _ ⟨i, h⟩ => ⟨i, h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ ⟨i, h⟩ => by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact fin_add_one_ne i (a.injective h.symm)
    · exact fin_add_one_ne i (a.injective h)⟩

private lemma cyc_adj_apply {n m : ℕ} (a : Fin (m + 3) ↪ Fin n) (i : Fin (m + 3)) (v : Fin n) :
    (cyc a).Adj (a i) v ↔ v = a (i - 1) ∨ v = a (i + 1) := by
  constructor
  · rintro ⟨j, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
    · right; rw [a.injective h1]
    · left; congr 1; exact eq_sub_iff_add_eq.mpr (a.injective h1).symm
  · rintro (rfl | rfl)
    · exact ⟨i - 1, Or.inr ⟨by rw [sub_add_cancel], rfl⟩⟩
    · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩

private lemma cyc_nbr_apply {n m : ℕ} (a : Fin (m + 3) ↪ Fin n) [DecidableRel (cyc a).Adj]
    (i : Fin (m + 3)) : (cyc a).neighborFinset (a i) = {a (i - 1), a (i + 1)} := by
  ext v; simp [mem_neighborFinset, cyc_adj_apply]

private lemma cyc_nbr_notMem {n m : ℕ} (a : Fin (m + 3) ↪ Fin n) [DecidableRel (cyc a).Adj]
    {x : Fin n} (hx : ∀ i, a i ≠ x) : (cyc a).neighborFinset x = ∅ := by
  ext v; simp only [mem_neighborFinset, Finset.notMem_empty, iff_false]
  rintro ⟨i, ⟨h, _⟩ | ⟨h, _⟩⟩
  · exact hx i h.symm
  · exact hx (i + 1) h.symm

private lemma cyc_reach {n m : ℕ} (a : Fin (m + 3) ↪ Fin n) (i : Fin (m + 3)) :
    (cyc a).Reachable (a 0) (a i) := by
  suffices ∀ t (ht : t < m + 3), (cyc a).Reachable (a 0) (a ⟨t, ht⟩) from this i.val i.isLt
  intro t
  induction t with
  | zero => intro _; exact Reachable.refl _
  | succ t ih =>
    intro ht
    refine (ih (by omega)).trans (Adj.reachable ⟨⟨t, by omega⟩, Or.inl ⟨rfl, ?_⟩⟩)
    rw [fin_mk_add_one ht]

private def emb1 {n : ℕ} (hn : 5 ≤ n) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 4)) :
    Fin (k.val + 3) ↪ Fin n :=
  ⟨fun i => σ ⟨i.val, by have := k.isLt; omega⟩, fun i j h =>
    Fin.ext (by simpa using congrArg Fin.val (σ.injective h))⟩

private def emb2 {n : ℕ} (hn : 5 ≤ n) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 4)) :
    Fin (n - 5 - k.val + 3) ↪ Fin n :=
  ⟨fun j => if j.val = 0 then σ ⟨0, by omega⟩
      else σ ⟨k.val + 2 + j.val, by have := k.isLt; have := j.isLt; omega⟩,
   fun i j h => by
    have hk := k.isLt; have hi := i.isLt; have hj := j.isLt
    by_cases h1 : i.val = 0 <;> by_cases h2 : j.val = 0
    · exact Fin.ext (by omega)
    · simp only [h1, h2, ↓reduceIte] at h
      have := congrArg Fin.val (σ.injective h); dsimp at this; omega
    · simp only [h1, h2, ↓reduceIte] at h
      have := congrArg Fin.val (σ.injective h); dsimp at this; omega
    · simp only [h1, h2, ↓reduceIte] at h
      have := congrArg Fin.val (σ.injective h); dsimp at this; exact Fin.ext (by omega)⟩

private lemma emb1_apply {n : ℕ} (hn : 5 ≤ n) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 4))
    (i : Fin (k.val + 3)) : emb1 hn σ k i = σ ⟨i.val, by have := k.isLt; omega⟩ := rfl

private lemma emb2_apply {n : ℕ} (hn : 5 ≤ n) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 4))
    (j : Fin (n - 5 - k.val + 3)) :
    emb2 hn σ k j = if j.val = 0 then σ ⟨0, by omega⟩
      else σ ⟨k.val + 2 + j.val, by have := k.isLt; have := j.isLt; omega⟩ := rfl

private lemma emb1_one {n : ℕ} (hn : 5 ≤ n) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 4)) :
    emb1 hn σ k 1 = σ ⟨1, by omega⟩ := by
  rw [emb1_apply]; exact congrArg σ (Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < k.val + 3)))

private lemma emb2_one {n : ℕ} (hn : 5 ≤ n) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 4)) :
    emb2 hn σ k 1 = σ ⟨k.val + 3, by have := k.isLt; omega⟩ := by
  rw [emb2_apply]
  have h1 : (1 : Fin (n - 5 - k.val + 3)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n - 5 - k.val + 3)
  simp only [h1, one_ne_zero, ↓reduceIte]

private def buildGraph {n : ℕ} (hn : 5 ≤ n) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 4)) :
    SimpleGraph (Fin n) :=
  cyc (emb1 hn σ k) ⊔ cyc (emb2 hn σ k)

private lemma emb1_ne_emb2 {n : ℕ} (hn : 5 ≤ n) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 4))
    {i : Fin (k.val + 3)} {j : Fin (n - 5 - k.val + 3)} (h : i ≠ 0 ∨ j ≠ 0) :
    emb1 hn σ k i ≠ emb2 hn σ k j := by
  intro heq; have hk := k.isLt; have hi := i.isLt; have hj := j.isLt
  rw [emb1_apply, emb2_apply] at heq
  split_ifs at heq with hj0
  · have := congrArg Fin.val (σ.injective heq); dsimp at this
    rcases h with hi0 | hj0'
    · exact hi0 (Fin.ext this)
    · exact hj0' (Fin.ext hj0)
  · have := congrArg Fin.val (σ.injective heq); dsimp at this; omega

private lemma buildGraph_nbr_zero {n : ℕ} (hn : 5 ≤ n) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 4))
    [DecidableRel (buildGraph hn σ k).Adj] :
    (buildGraph hn σ k).neighborFinset (σ ⟨0, by omega⟩) =
      {emb1 hn σ k (-1), emb1 hn σ k 1, emb2 hn σ k (-1), emb2 hn σ k 1} := by
  classical
  have h1 : emb1 hn σ k 0 = σ ⟨0, by omega⟩ := rfl
  have h2 : emb2 hn σ k 0 = σ ⟨0, by omega⟩ := rfl
  ext v; rw [mem_neighborFinset]; simp only [buildGraph, sup_adj]
  rw [← h1, cyc_adj_apply, h1, ← h2, cyc_adj_apply]
  simp only [Finset.mem_insert, Finset.mem_singleton, zero_sub, zero_add]; tauto

private lemma buildGraph_nbr_emb1 {n : ℕ} (hn : 5 ≤ n) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 4))
    [DecidableRel (buildGraph hn σ k).Adj] {i : Fin (k.val + 3)} (hi : i ≠ 0) :
    (buildGraph hn σ k).neighborFinset (emb1 hn σ k i) =
      {emb1 hn σ k (i - 1), emb1 hn σ k (i + 1)} := by
  classical
  ext v; rw [mem_neighborFinset]
  have hno : ¬ (cyc (emb2 hn σ k)).Adj (emb1 hn σ k i) v := by
    have := cyc_nbr_notMem (emb2 hn σ k) (fun j => (emb1_ne_emb2 hn σ k (Or.inl hi)).symm)
    rw [← mem_neighborFinset, this]; exact Finset.notMem_empty v
  simp only [buildGraph, sup_adj, hno, or_false, cyc_adj_apply, Finset.mem_insert, Finset.mem_singleton]

private lemma buildGraph_nbr_emb2 {n : ℕ} (hn : 5 ≤ n) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 4))
    [DecidableRel (buildGraph hn σ k).Adj] {j : Fin (n - 5 - k.val + 3)} (hj : j ≠ 0) :
    (buildGraph hn σ k).neighborFinset (emb2 hn σ k j) =
      {emb2 hn σ k (j - 1), emb2 hn σ k (j + 1)} := by
  classical
  ext v; rw [mem_neighborFinset]
  have hno : ¬ (cyc (emb1 hn σ k)).Adj (emb2 hn σ k j) v := by
    have := cyc_nbr_notMem (emb1 hn σ k) (fun i => emb1_ne_emb2 hn σ k (Or.inr hj))
    rw [← mem_neighborFinset, this]; exact Finset.notMem_empty v
  simp only [buildGraph, sup_adj, hno, false_or, cyc_adj_apply, Finset.mem_insert, Finset.mem_singleton]

private lemma buildGraph_deg_zero {n : ℕ} (hn : 5 ≤ n) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 4))
    [DecidableRel (buildGraph hn σ k).Adj] :
    (buildGraph hn σ k).degree (σ ⟨0, by omega⟩) = 4 := by
  rw [← card_neighborFinset_eq_degree, buildGraph_nbr_zero]
  have h1ne : (-1 : Fin (k.val + 3)) ≠ 1 := by simpa only [zero_sub, zero_add] using fin_sub_ne_add (0 : Fin (k.val + 3))
  have h2ne : (-1 : Fin (n - 5 - k.val + 3)) ≠ 1 := by
    simpa only [zero_sub, zero_add] using fin_sub_ne_add (0 : Fin (n - 5 - k.val + 3))
  have h1n0 : (1 : Fin (k.val + 3)) ≠ 0 := by simpa only [zero_add] using fin_add_one_ne (0 : Fin (k.val + 3))
  have hm1n0 : (-1 : Fin (k.val + 3)) ≠ 0 := fun h => h1n0 (by rw [← neg_neg (1 : Fin (k.val + 3)), h, neg_zero])
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [h2ne]
  · simp [emb1_ne_emb2 hn σ k (Or.inl h1n0)]
  · simp [h1ne, emb1_ne_emb2 hn σ k (Or.inl hm1n0)]

private lemma buildGraph_deg_ne_zero {n : ℕ} (hn : 5 ≤ n) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 4))
    [DecidableRel (buildGraph hn σ k).Adj] {v : Fin n} (hv : v ≠ σ ⟨0, by omega⟩) :
    (buildGraph hn σ k).degree v = 2 := by
  have hk := k.isLt; set x := σ.symm v
  have hx0 : x.val ≠ 0 := fun h => hv (by rw [show v = σ x from (σ.apply_symm_apply v).symm]; congr 1; exact Fin.ext h)
  rw [← card_neighborFinset_eq_degree]
  by_cases hx : x.val < k.val + 3
  · have hv1 : v = emb1 hn σ k ⟨x.val, hx⟩ := by rw [emb1_apply]; exact (σ.apply_symm_apply v).symm
    rw [hv1, buildGraph_nbr_emb1 hn σ k (fun h => hx0 (congrArg Fin.val h)), Finset.card_pair]
    exact fun h => fin_sub_ne_add _ ((emb1 hn σ k).injective h)
  · have hv2 : v = emb2 hn σ k ⟨x.val - (k.val + 2), by have := x.isLt; omega⟩ := by
      rw [emb2_apply, if_neg (by dsimp; omega)]
      have : (⟨k.val + 2 + (x.val - (k.val + 2)), by have := x.isLt; omega⟩ : Fin n) = x :=
        Fin.ext (by dsimp; omega)
      rw [this, σ.apply_symm_apply]
    rw [hv2, buildGraph_nbr_emb2 hn σ k (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
      Finset.card_pair]
    exact fun h => fin_sub_ne_add _ ((emb2 hn σ k).injective h)

private lemma buildGraph_isGood {n : ℕ} (hn : 5 ≤ n) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 4)) :
    IsGood n (buildGraph hn σ k) := by
  classical
  have hk := k.isLt; have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨⟨fun u v => ?_⟩, fun v => ?_, ?_⟩
  · have hr : ∀ w : Fin n, (buildGraph hn σ k).Reachable (σ ⟨0, by omega⟩) w := fun w => by
      set x := σ.symm w
      by_cases hx : x.val < k.val + 3
      · have hw : w = emb1 hn σ k ⟨x.val, hx⟩ := by rw [emb1_apply]; exact (σ.apply_symm_apply w).symm
        rw [hw]; exact (cyc_reach (emb1 hn σ k) _).mono le_sup_left
      · have hw : w = emb2 hn σ k ⟨x.val - (k.val + 2), by have := x.isLt; omega⟩ := by
          rw [emb2_apply, if_neg (by dsimp; omega)]
          have : (⟨k.val + 2 + (x.val - (k.val + 2)), by have := x.isLt; omega⟩ : Fin n) = x :=
            Fin.ext (by dsimp; omega)
          rw [this, σ.apply_symm_apply]
        rw [hw]; exact (cyc_reach (emb2 hn σ k) _).mono le_sup_right
    exact (hr u).symm.trans (hr v)
  · rw [ncard_nbr]
    by_cases hv : v = σ ⟨0, by omega⟩
    · rw [hv, buildGraph_deg_zero]; exact ⟨2, rfl⟩
    · rw [buildGraph_deg_ne_zero hn σ k hv]; exact ⟨1, rfl⟩
  · rw [ncard_edge]
    have hsum := (buildGraph hn σ k).sum_degrees_eq_twice_card_edges
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (σ ⟨0, by omega⟩)), buildGraph_deg_zero] at hsum
    have her : ∑ x ∈ Finset.univ.erase (σ ⟨0, by omega⟩), (buildGraph hn σ k).degree x =
        ∑ _x ∈ Finset.univ.erase (σ ⟨0, by omega⟩), 2 :=
      Finset.sum_congr rfl fun x hx => buildGraph_deg_ne_zero hn σ k (Finset.mem_erase.mp hx).1
    rw [her, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hsum
    omega

/-! ### Cycle tracing in figure-eight graphs -/

private lemma exists_unique_deg_four {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : IsGood n G) :
    ∃ v₀ : Fin n, G.degree v₀ = 4 ∧ ∀ v : Fin n, v ≠ v₀ → G.degree v = 2 := by
  rcases hG with ⟨hconn, hev, hed⟩; rw [ncard_edge] at hed
  have hge2 : ∀ v : Fin n, 2 ≤ G.degree v := fun v => by
    obtain ⟨w, hw⟩ : ∃ w : Fin n, w ≠ v := by
      by_cases h0 : v.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    obtain ⟨p⟩ := hconn.preconnected v w
    have hpos : 1 ≤ G.degree v := by
      cases p with
      | nil => exact absurd rfl hw.symm
      | @cons _ u _ hadj _ =>
        rw [← card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G v u).mpr hadj⟩
    rcases (ncard_nbr G v ▸ hev v) with ⟨r, hr⟩; omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hsub : ∑ v : Fin n, (G.degree v - 2) = 2 := by
    have hadd : ∑ v : Fin n, (G.degree v - 2) + ∑ _v : Fin n, 2 = ∑ v : Fin n, G.degree v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by have := hge2 v; omega
    simp at hadd; omega
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin n, 0 < G.degree v₀ - 2 := by
    by_contra hall; push Not at hall
    have := Finset.sum_eq_zero fun v (_ : v ∈ Finset.univ) => Nat.le_zero.mp (hall v); omega
  rcases (ncard_nbr G v₀ ▸ hev v₀) with ⟨r, hr⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)] at hsub
  refine ⟨v₀, by omega, fun v hv => ?_⟩
  have := Finset.sum_eq_zero_iff.mp (show ∑ x ∈ Finset.univ.erase v₀, (G.degree x - 2) = 0 by omega)
    v (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)
  have := hge2 v; omega

private noncomputable def otherNbr {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v₀ prev curr : Fin n) : Fin n :=
  if h : ((G.neighborFinset curr).erase prev).Nonempty then h.choose else v₀

private lemma otherNbr_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v₀ prev curr : Fin n) (hdeg : G.degree curr = 2) (hadj : G.Adj prev curr) :
    G.Adj curr (otherNbr G v₀ prev curr) ∧ otherNbr G v₀ prev curr ≠ prev := by
  have hmem : prev ∈ G.neighborFinset curr := (mem_neighborFinset G curr prev).mpr hadj.symm
  have hne : ((G.neighborFinset curr).erase prev).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hmem, card_neighborFinset_eq_degree, hdeg]; omega)
  have hsp := hne.choose_spec; rw [Finset.mem_erase, mem_neighborFinset] at hsp
  simpa [otherNbr, dif_pos hne] using hsp.symm

private lemma otherNbr_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {v₀ x y z : Fin n} (h : G.neighborFinset x = {y, z}) (hne : y ≠ z) :
    otherNbr G v₀ y x = z := by
  have he : (G.neighborFinset x).erase y = {z} := by rw [h, Finset.erase_insert (by simp [hne])]
  have hne' : ((G.neighborFinset x).erase y).Nonempty := by rw [he]; exact Finset.singleton_nonempty z
  have hmem : hne'.choose ∈ ({z} : Finset (Fin n)) := he ▸ hne'.choose_spec
  rw [Finset.mem_singleton] at hmem
  simpa [otherNbr, dif_pos hne'] using hmem

private noncomputable def traceSeq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v₀ u : Fin n) : ℕ → Fin n
  | 0 => v₀
  | 1 => u
  | t + 2 =>
    let cur := traceSeq G v₀ u (t + 1)
    if cur = v₀ then v₀ else otherNbr G v₀ (traceSeq G v₀ u t) cur

private noncomputable def traceLen {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v₀ u : Fin n) : ℕ := by
  classical exact if h : ∃ t, 0 < t ∧ traceSeq G v₀ u t = v₀ then Nat.find h else 0

private lemma deg2_nbr {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {x y z : Fin n} (hdeg : G.degree x = 2) (hy : G.Adj x y) (hz : G.Adj x z) (hne : y ≠ z) :
    G.neighborFinset x = {y, z} := by
  refine (Finset.eq_of_subset_of_card_le (fun w hw => ?_) (by
    rw [card_neighborFinset_eq_degree, hdeg, Finset.card_pair hne])).symm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rw [mem_neighborFinset]; rcases hw with rfl | rfl <;> assumption

private lemma trace_no_repeat {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v₀ u : Fin n) (hdeg2 : ∀ v, v ≠ v₀ → G.degree v = 2) (hu : G.Adj v₀ u)
    (J : ℕ) (hno : ∀ t, 0 < t → t ≤ J → traceSeq G v₀ u t ≠ v₀) :
    (∀ t, t ≤ J → G.Adj (traceSeq G v₀ u t) (traceSeq G v₀ u (t + 1))) ∧
    (∀ t, t + 1 ≤ J → traceSeq G v₀ u (t + 2) ≠ traceSeq G v₀ u t) ∧
    (∀ i j, i < j → j ≤ J → traceSeq G v₀ u i ≠ traceSeq G v₀ u j) := by
  set f := traceSeq G v₀ u
  have hstep : ∀ t, t ≤ J → G.Adj (f t) (f (t + 1)) ∧ (t + 1 ≤ J → f (t + 2) ≠ f t) := by
    intro t; induction t with
    | zero =>
      intro _; refine ⟨hu, fun h1 => ?_⟩
      have hne1 : u ≠ v₀ := hno 1 (by omega) h1
      change (if u = v₀ then v₀ else otherNbr G v₀ v₀ u) ≠ v₀
      rw [if_neg hne1]; exact (otherNbr_spec G v₀ v₀ u (hdeg2 u hne1) hu).2
    | succ t ih =>
      intro ht; have hp := ih (by omega); have hne1 := hno (t + 1) (by omega) ht
      have hsp1 := otherNbr_spec G v₀ (f t) (f (t + 1)) (hdeg2 _ hne1) hp.1
      have hf2 : f (t + 2) = otherNbr G v₀ (f t) (f (t + 1)) := by
        change (if f (t + 1) = v₀ then v₀ else otherNbr G v₀ (f t) (f (t + 1))) = _
        rw [if_neg hne1]
      have hadj : G.Adj (f (t + 1)) (f (t + 2)) := hf2 ▸ hsp1.1
      refine ⟨hadj, fun h2 => ?_⟩
      have hne2 := hno (t + 2) (by omega) h2
      change (if f (t + 2) = v₀ then v₀ else otherNbr G v₀ (f (t + 1)) (f (t + 2))) ≠ f (t + 1)
      rw [if_neg hne2]; exact (otherNbr_spec G v₀ (f (t + 1)) (f (t + 2)) (hdeg2 _ hne2) hadj).2
  have hadj := fun t ht => (hstep t ht).1
  have hne2 := fun t ht => (hstep t (by omega)).2 ht
  refine ⟨hadj, hne2, ?_⟩
  by_contra hrep; push Not at hrep
  have hex : ∃ j, j ≤ J ∧ ∃ i, i < j ∧ f i = f j := by rcases hrep with ⟨i, j, h⟩; exact ⟨j, h.2.1, i, h.1, h.2.2⟩
  rcases Nat.find_spec hex with ⟨hjJ, i, hij, heq⟩
  set j := Nat.find hex
  have hmin : ∀ j' < j, ¬ (j' ≤ J ∧ ∃ i, i < j' ∧ f i = f j') := fun j' hlt => Nat.find_min hex hlt
  have hi0 : i ≠ 0 := fun h0 => by subst h0; exact hno j (by omega) hjJ heq.symm
  have hj1 : j ≠ i + 1 := fun h1 => (hadj i (by omega)).ne (by rwa [h1] at heq)
  have hj2 : j ≠ i + 2 := fun h2 => hne2 i (by omega) (show f (i + 2) = f i by rw [← h2]; exact heq.symm)
  have hpair := deg2_nbr G (hdeg2 (f i) (hno i (by omega) (by omega)))
    (by have := hadj (i - 1) (by omega); rw [show i - 1 + 1 = i by omega] at this; exact this.symm)
    (hadj i (by omega))
    (by have := hne2 (i - 1) (by omega); rw [show i - 1 + 2 = i + 1 by omega] at this; exact this.symm)
  have hmem : f (j - 1) ∈ ({f (i - 1), f (i + 1)} : Finset (Fin n)) := by
    rw [← hpair, mem_neighborFinset, heq]
    have := hadj (j - 1) (by omega); rw [show j - 1 + 1 = j by omega] at this; exact this.symm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h
  · exact hmin (j - 1) (by omega) ⟨by omega, i - 1, by omega, h.symm⟩
  · exact hmin (j - 1) (by omega) ⟨by omega, i + 1, by omega, h.symm⟩

private lemma trace_cycle {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v₀ u : Fin n) (hdeg2 : ∀ v, v ≠ v₀ → G.degree v = 2) (hu : G.Adj v₀ u) :
    let m := traceLen G v₀ u
    3 ≤ m ∧ traceSeq G v₀ u m = v₀ ∧
    (∀ t, 0 < t → t < m → traceSeq G v₀ u t ≠ v₀) ∧
    (∀ i j, i < j → j < m → traceSeq G v₀ u i ≠ traceSeq G v₀ u j) ∧
    (∀ t, 1 ≤ t → t < m → G.neighborFinset (traceSeq G v₀ u t) =
      {traceSeq G v₀ u (t - 1), traceSeq G v₀ u (t + 1)}) ∧
    G.Adj v₀ (traceSeq G v₀ u (m - 1)) := by
  classical
  set f := traceSeq G v₀ u
  have hex : ∃ t, 0 < t ∧ f t = v₀ := by
    by_contra hno; push Not at hno
    have hrep := (trace_no_repeat G v₀ u hdeg2 hu n (fun t ht _ => hno t ht)).2.2
    have hcard := Fintype.card_le_of_injective (fun x : Fin (n + 1) => f x.val) fun x y hxy => by
      by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact hrep x.val y.val h (by omega) hxy
      · exact hrep y.val x.val h (by omega) hxy.symm
    simp at hcard
  have hm_eq : traceLen G v₀ u = Nat.find hex := dif_pos hex
  rw [hm_eq]; set m := Nat.find hex
  have hsp : 0 < m ∧ f m = v₀ := Nat.find_spec hex
  have hmin : ∀ t, 0 < t → t < m → f t ≠ v₀ := fun t ht hlt h => Nat.find_min hex hlt ⟨ht, h⟩
  have hm2 : 2 ≤ m := by
    by_contra hlt; have : m = 1 := by omega
    exact hu.ne (show f 1 = v₀ by rw [← this]; exact hsp.2).symm
  have hp := trace_no_repeat G v₀ u hdeg2 hu (m - 1) (fun t ht hle => hmin t ht (by omega))
  have hm3 : 3 ≤ m := by
    by_contra hlt; have hm' : m = 2 := by omega
    exact hp.2.1 0 (by omega) (show f 2 = v₀ by rw [← hm']; exact hsp.2)
  refine ⟨hm3, hsp.2, hmin, fun i j hij hj => hp.2.2 i j hij (by omega), fun t ht1 htm => ?_, ?_⟩
  · refine deg2_nbr G (hdeg2 _ (hmin t (by omega) htm))
      (by have := hp.1 (t - 1) (by omega); rw [show t - 1 + 1 = t by omega] at this; exact this.symm)
      (hp.1 t (by omega)) ?_
    by_cases hlt : t + 1 < m
    · have := hp.2.1 (t - 1) (by omega); rw [show t - 1 + 2 = t + 1 by omega] at this; exact this.symm
    · rw [show t + 1 = m by omega, hsp.2]; exact hmin (t - 1) (by omega) (by omega)
  · have hlast : G.Adj (f (m - 1)) (f m) := by
      have := hp.1 (m - 1) (by omega); rwa [show m - 1 + 1 = m by omega] at this
    rw [hsp.2] at hlast; exact hlast.symm

private lemma trace_of_cyc {n m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : Fin (m + 3) ↪ Fin n)
    (hnbr : ∀ i : Fin (m + 3), i ≠ 0 → G.neighborFinset (a i) = {a (i - 1), a (i + 1)}) :
    (∀ t (ht : t < m + 3), traceSeq G (a 0) (a 1) t = a ⟨t, ht⟩) ∧
    traceLen G (a 0) (a 1) = m + 3 := by
  classical
  have hseq : ∀ t (ht : t < m + 3), traceSeq G (a 0) (a 1) t = a ⟨t, ht⟩ := by
    intro t; induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht; match t with
      | 0 => rfl
      | 1 => exact congrArg a (Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < m + 3)))
      | t + 2 =>
        have h0 := ih t (by omega) (by omega); have h1 := ih (t + 1) (by omega) (by omega)
        have hne : a ⟨t + 1, by omega⟩ ≠ a 0 := fun h => by
          have := congrArg Fin.val (a.injective h); simp at this
        have hsp := hnbr ⟨t + 1, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this)
        rw [fin_mk_sub_one (by omega) (by omega), fin_mk_add_one ht] at hsp
        simp only [traceSeq, h1, h0, if_neg hne]
        exact otherNbr_eq G hsp fun h => by have := congrArg Fin.val (a.injective h); dsimp at this; omega
  have hclose : traceSeq G (a 0) (a 1) (m + 3) = a 0 := by
    have h0 := hseq (m + 1) (by omega); have h1 := hseq (m + 2) (by omega)
    have hne : a ⟨m + 2, by omega⟩ ≠ a 0 := fun h => by
      have := congrArg Fin.val (a.injective h); simp at this
    have hsp := hnbr ⟨m + 2, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this)
    rw [fin_mk_sub_one (by omega) (by omega), fin_last_add_one m] at hsp
    show (if traceSeq G (a 0) (a 1) (m + 2) = a 0 then a 0
      else otherNbr G (a 0) (traceSeq G (a 0) (a 1) (m + 1)) (traceSeq G (a 0) (a 1) (m + 2))) = a 0
    rw [h1, h0, if_neg hne]
    exact otherNbr_eq G hsp fun h => by have := congrArg Fin.val (a.injective h); simp at this
  refine ⟨hseq, ?_⟩
  have hex : ∃ t, 0 < t ∧ traceSeq G (a 0) (a 1) t = a 0 := ⟨m + 3, by omega, hclose⟩
  rw [traceLen, dif_pos hex]
  apply le_antisymm (Nat.find_le ⟨by omega, hclose⟩)
  by_contra hlt; push Not at hlt
  have hsp := Nat.find_spec hex
  rw [hseq _ hlt] at hsp
  have h0 : Nat.find hex = 0 := congrArg Fin.val (a.injective hsp.2)
  have := hsp.1; omega

/-! ### Decomposition of a good graph with an ordered pair of cycle starts -/

private lemma decompose_good {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : IsGood n G) {v₀ u₁ u₂ : Fin n} (hd4 : G.degree v₀ = 4)
    (hu₁ : G.Adj v₀ u₁) (hu₂ : G.Adj v₀ u₂) (hne12 : u₂ ≠ u₁)
    (hneEnd : u₂ ≠ traceSeq G v₀ u₁ (traceLen G v₀ u₁ - 1)) :
    ∃ (σ : Equiv.Perm (Fin n)) (k : Fin (n - 4)),
      buildGraph hn σ k = G ∧ σ ⟨1, by omega⟩ = u₁ ∧ σ ⟨k.val + 3, by have := k.isLt; omega⟩ = u₂ := by
  classical
  obtain ⟨v₀', hd4', hd2'⟩ := exists_unique_deg_four hn G hG
  have hv0eq : v₀ = v₀' := by by_contra hne; have := hd2' v₀ hne; omega
  subst hv0eq
  obtain ⟨hm₁, hfm, hf_ne0, hf_inj, hf_nbr, hf_last⟩ := trace_cycle G v₀ u₁ hd2' hu₁
  obtain ⟨hm₂, hgm, hg_ne0, hg_inj, hg_nbr, hg_last⟩ := trace_cycle G v₀ u₂ hd2' hu₂
  set m₁ := traceLen G v₀ u₁; set m₂ := traceLen G v₀ u₂
  set f := traceSeq G v₀ u₁; set g := traceSeq G v₀ u₂
  have hdisj : ∀ i j, 1 ≤ i → i < m₁ → 1 ≤ j → j < m₂ → f i ≠ g j := by
    intro i j hi1 hi2 hj1 hj2
    induction j using Nat.strong_induction_on generalizing i with
    | h j ih =>
      intro heq
      by_cases hj_one : j = 1
      · subst hj_one
        have hmem : v₀ ∈ ({f (i - 1), f (i + 1)} : Finset (Fin n)) := by
          rw [← hf_nbr i hi1 hi2, mem_neighborFinset, heq]; exact hu₂.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hp | hn'
        · have hi1' : i = 1 := by by_contra h; exact hf_ne0 (i - 1) (by omega) (by omega) hp.symm
          exact hne12 (show g 1 = f 1 by rw [← heq, hi1'])
        · have hil : i = m₁ - 1 := by by_contra h; exact hf_ne0 (i + 1) (by omega) (by omega) hn'.symm
          exact hneEnd (show g 1 = f (m₁ - 1) by rw [← heq, hil])
      · have hgm1 : G.Adj (f i) (g (j - 1)) := by
          rw [heq, ← mem_neighborFinset, hg_nbr j hj1 hj2]; simp
        have hmem : g (j - 1) ∈ ({f (i - 1), f (i + 1)} : Finset (Fin n)) := by
          rw [← hf_nbr i hi1 hi2, mem_neighborFinset]; exact hgm1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hp | hn'
        · by_cases hi_one : i = 1
          · subst hi_one; exact hg_ne0 (j - 1) (by omega) (by omega) hp
          · exact ih (j - 1) (by omega) (i - 1) (by omega) (by omega) (by omega) (by omega) hp.symm
        · by_cases hi_last : i = m₁ - 1
          · subst hi_last; rw [show m₁ - 1 + 1 = m₁ by omega, hfm] at hn'
            exact hg_ne0 (j - 1) (by omega) (by omega) hn'
          · exact ih (j - 1) (by omega) (i + 1) (by omega) (by omega) (by omega) (by omega) hn'.symm
  have hnbr0 : G.neighborFinset v₀ = {f 1, f (m₁ - 1), g 1, g (m₂ - 1)} := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]; rcases hx with rfl | rfl | rfl | rfl
      · exact hu₁
      · exact hf_last
      · exact hu₂
      · exact hg_last
    · rw [card_neighborFinset_eq_degree, hd4, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hg_inj 1 (m₂ - 1) (by omega) (by omega)]
      · simp [hdisj (m₁ - 1) 1 (by omega) (by omega) (by omega) (by omega),
          hdisj (m₁ - 1) (m₂ - 1) (by omega) (by omega) (by omega) (by omega)]
      · simp [hf_inj 1 (m₁ - 1) (by omega) (by omega),
          hdisj 1 1 (by omega) (by omega) (by omega) (by omega),
          hdisj 1 (m₂ - 1) (by omega) (by omega) (by omega) (by omega)]
  let InV : Fin n → Prop := fun x =>
    x = v₀ ∨ (∃ i, 1 ≤ i ∧ i < m₁ ∧ x = f i) ∨ (∃ j, 1 ≤ j ∧ j < m₂ ∧ x = g j)
  have hclosed : ∀ x y, InV x → G.Adj x y → InV y := by
    intro x y hx hadj
    rcases hx with rfl | ⟨i, hi1, hi2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
    · rw [← mem_neighborFinset, hnbr0] at hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hadj
      rcases hadj with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨1, by omega, by omega, rfl⟩)
      · exact Or.inr (Or.inl ⟨m₁ - 1, by omega, by omega, rfl⟩)
      · exact Or.inr (Or.inr ⟨1, by omega, by omega, rfl⟩)
      · exact Or.inr (Or.inr ⟨m₂ - 1, by omega, by omega, rfl⟩)
    · rw [← mem_neighborFinset, hf_nbr i hi1 hi2] at hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hadj
      rcases hadj with rfl | rfl
      · by_cases h1 : i = 1
        · subst h1; exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨i - 1, by omega, by omega, rfl⟩)
      · by_cases hl : i + 1 = m₁
        · rw [hl]; exact Or.inl hfm
        · exact Or.inr (Or.inl ⟨i + 1, by omega, by omega, rfl⟩)
    · rw [← mem_neighborFinset, hg_nbr j hj1 hj2] at hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hadj
      rcases hadj with rfl | rfl
      · by_cases h1 : j = 1
        · subst h1; exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨j - 1, by omega, by omega, rfl⟩)
      · by_cases hl : j + 1 = m₂
        · rw [hl]; exact Or.inl hgm
        · exact Or.inr (Or.inr ⟨j + 1, by omega, by omega, rfl⟩)
  have hcover : ∀ w : Fin n, InV w := fun w => by
    obtain ⟨p⟩ := hG.1.preconnected v₀ w
    have hw : ∀ {a b : Fin n}, G.Walk a b → InV a → InV b := fun q => by
      induction q with
      | nil => exact id
      | cons ha _ ih => exact fun h => ih (hclosed _ _ h ha)
    exact hw p (Or.inl rfl)
  let s0 : Finset (Fin n) := {v₀}
  let s1 : Finset (Fin n) := (Finset.Ico 1 m₁).image f
  let s2 : Finset (Fin n) := (Finset.Ico 1 m₂).image g
  have hs1 : s1.card = m₁ - 1 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj hij; simp only [Finset.coe_Ico, Set.mem_Ico] at hi hj
      by_contra hne; rcases lt_or_gt_of_ne hne with h | h
      · exact hf_inj i j h hj.2 hij
      · exact hf_inj j i h hi.2 hij.symm
  have hs2 : s2.card = m₂ - 1 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj hij; simp only [Finset.coe_Ico, Set.mem_Ico] at hi hj
      by_contra hne; rcases lt_or_gt_of_ne hne with h | h
      · exact hg_inj i j h hj.2 hij
      · exact hg_inj j i h hi.2 hij.symm
  have hd01 : Disjoint s0 s1 := Finset.disjoint_left.mpr fun x h0 h1 => by
    simp only [s0, s1, Finset.mem_singleton, Finset.mem_image, Finset.mem_Ico] at h0 h1
    rcases h1 with ⟨i, ⟨hi1, hi2⟩, rfl⟩; exact hf_ne0 i (by omega) hi2 h0
  have hd02 : Disjoint s0 s2 := Finset.disjoint_left.mpr fun x h0 h2 => by
    simp only [s0, s2, Finset.mem_singleton, Finset.mem_image, Finset.mem_Ico] at h0 h2
    rcases h2 with ⟨j, ⟨hj1, hj2⟩, rfl⟩; exact hg_ne0 j (by omega) hj2 h0
  have hd12 : Disjoint s1 s2 := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [s1, s2, Finset.mem_image, Finset.mem_Ico] at h1 h2
    rcases h1 with ⟨i, ⟨hi1, hi2⟩, rfl⟩; rcases h2 with ⟨j, ⟨hj1, hj2⟩, he⟩
    exact hdisj i j hi1 hi2 hj1 hj2 he.symm
  have hsum : 1 + (m₁ - 1) + (m₂ - 1) = n := by
    have hu : s0 ∪ (s1 ∪ s2) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true, s0, s1, s2,
        Finset.mem_singleton, Finset.mem_image, Finset.mem_Ico]
      rcases hcover x with rfl | ⟨i, hi1, hi2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
      · left; rfl
      · right; left; exact ⟨i, ⟨hi1, hi2⟩, rfl⟩
      · right; right; exact ⟨j, ⟨hj1, hj2⟩, rfl⟩
    have hc : (s0 ∪ (s1 ∪ s2)).card = n := by rw [hu, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd01, hd02⟩),
      Finset.card_union_of_disjoint hd12, Finset.card_singleton, hs1, hs2] at hc; omega
  let k : Fin (n - 4) := ⟨m₁ - 3, by omega⟩
  have hkval : k.val = m₁ - 3 := rfl
  let σFun : Fin n → Fin n := fun x =>
    if x.val = 0 then v₀ else if x.val < m₁ then f x.val else g (x.val - (m₁ - 1))
  have hσ_inj : Function.Injective σFun := fun x y hxy => by
    dsimp only [σFun] at hxy
    by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
    · exact Fin.ext (by omega)
    · simp only [hx0, hy0, ↓reduceIte] at hxy
      split_ifs at hxy with hy1
      · exact absurd hxy.symm (hf_ne0 y.val (by omega) hy1)
      · exact absurd hxy.symm (hg_ne0 (y.val - (m₁ - 1)) (by omega) (by omega))
    · simp only [hx0, hy0, ↓reduceIte] at hxy
      split_ifs at hxy with hx1
      · exact absurd hxy (hf_ne0 x.val (by omega) hx1)
      · exact absurd hxy (hg_ne0 (x.val - (m₁ - 1)) (by omega) (by omega))
    · simp only [hx0, hy0, ↓reduceIte] at hxy
      by_cases hx1 : x.val < m₁ <;> by_cases hy1 : y.val < m₁
      · simp only [hx1, hy1, ↓reduceIte] at hxy
        by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
        · exact hf_inj x.val y.val h hy1 hxy
        · exact hf_inj y.val x.val h hx1 hxy.symm
      · simp only [hx1, hy1, ↓reduceIte] at hxy
        exact absurd hxy (hdisj x.val (y.val - (m₁ - 1)) (by omega) hx1 (by omega) (by omega))
      · simp only [hx1, hy1, ↓reduceIte] at hxy
        exact absurd hxy.symm (hdisj y.val (x.val - (m₁ - 1)) (by omega) hy1 (by omega) (by omega))
      · simp only [hx1, hy1, ↓reduceIte] at hxy
        by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
        · exact hg_inj (x.val - (m₁ - 1)) (y.val - (m₁ - 1)) (by omega) (by omega) hxy
        · exact hg_inj (y.val - (m₁ - 1)) (x.val - (m₁ - 1)) (by omega) (by omega) hxy.symm
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
  have he1 : ∀ i : Fin (k.val + 3), emb1 hn σ k i = f i.val := fun i => by
    rw [emb1_apply]; change σFun ⟨i.val, _⟩ = f i.val; dsimp only [σFun]
    by_cases hi0 : i.val = 0
    · simp [hi0, f, traceSeq]
    · simp [hi0, show i.val < m₁ by have := i.isLt; omega]
  have he2 : ∀ j : Fin (n - 5 - k.val + 3), emb2 hn σ k j = g j.val := fun j => by
    rw [emb2_apply]
    by_cases hj0 : j.val = 0
    · rw [if_pos hj0]; change σFun ⟨0, by omega⟩ = g j.val; simp [hj0, σFun, g, traceSeq]
    · rw [if_neg hj0]; change σFun ⟨k.val + 2 + j.val, by have := j.isLt; omega⟩ = g j.val
      simp only [σFun, show k.val + 2 + j.val ≠ 0 by omega, ↓reduceIte,
        show ¬ (k.val + 2 + j.val < m₁) by omega]
      congr 1; omega
  refine ⟨σ, k, ?_, ?_, ?_⟩
  · ext u v
    rw [← mem_neighborFinset, ← mem_neighborFinset]
    suffices hne : (buildGraph hn σ k).neighborFinset u = G.neighborFinset u by rw [hne]
    by_cases hu0 : u = σ ⟨0, by omega⟩
    · rw [hu0, buildGraph_nbr_zero, show σ ⟨0, by omega⟩ = v₀ from rfl, hnbr0,
        he1, he1, he2, he2]
      have ha1 : (-1 : Fin (k.val + 3)).val = m₁ - 1 := by
        rw [show (-1 : Fin (k.val + 3)) = ⟨k.val + 2, by omega⟩ from
          by rw [← zero_sub, eq_comm]; exact eq_sub_iff_add_eq.mpr (fin_last_add_one k.val)]
        dsimp; omega
      have hb1 : (1 : Fin (k.val + 3)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < k.val + 3)
      have ha2 : (-1 : Fin (n - 5 - k.val + 3)).val = m₂ - 1 := by
        rw [show (-1 : Fin (n - 5 - k.val + 3)) = ⟨n - 5 - k.val + 2, by omega⟩ from
          by rw [← zero_sub, eq_comm]; exact eq_sub_iff_add_eq.mpr (fin_last_add_one _)]
        dsimp; omega
      have hb2 : (1 : Fin (n - 5 - k.val + 3)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n - 5 - k.val + 3)
      rw [ha1, hb1, ha2, hb2]; ext x; simp; tauto
    · set x := σ.symm u
      have hx0 : x.val ≠ 0 := fun h => hu0 (by rw [show u = σ x from (σ.apply_symm_apply u).symm]; congr 1; exact Fin.ext h)
      by_cases hx : x.val < k.val + 3
      · have hu1 : u = emb1 hn σ k ⟨x.val, hx⟩ := by rw [emb1_apply]; exact (σ.apply_symm_apply u).symm
        have hi0 : (⟨x.val, hx⟩ : Fin (k.val + 3)) ≠ 0 := fun h => hx0 (congrArg Fin.val h)
        rw [hu1, buildGraph_nbr_emb1 hn σ k hi0, he1, he1, he1,
          hf_nbr x.val (by omega) (by omega), fin_mk_sub_one (by omega) hx]
        by_cases hlast : x.val + 1 < k.val + 3
        · rw [fin_mk_add_one hlast]
        · have hxlast : (⟨x.val, hx⟩ : Fin (k.val + 3)) = ⟨k.val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hxlast, fin_last_add_one, Fin.val_zero, show x.val + 1 = m₁ by omega, hfm]; rfl
      · have hu2 : u = emb2 hn σ k ⟨x.val - (k.val + 2), by have := x.isLt; omega⟩ := by
          rw [emb2_apply, if_neg (by dsimp; omega)]
          have : (⟨k.val + 2 + (x.val - (k.val + 2)), by have := x.isLt; omega⟩ : Fin n) = x :=
            Fin.ext (by dsimp; omega)
          rw [this, σ.apply_symm_apply]
        set t := x.val - (k.val + 2)
        have hj0 : (⟨t, by have := x.isLt; omega⟩ : Fin (n - 5 - k.val + 3)) ≠ 0 := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [hu2, buildGraph_nbr_emb2 hn σ k hj0, he2, he2, he2,
          hg_nbr t (by omega) (by have := x.isLt; omega),
          fin_mk_sub_one (by omega) (by have := x.isLt; omega)]
        by_cases hlast : t + 1 < n - 5 - k.val + 3
        · rw [fin_mk_add_one hlast]
        · have htlast : (⟨t, by have := x.isLt; omega⟩ : Fin (n - 5 - k.val + 3)) =
              ⟨n - 5 - k.val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [htlast, fin_last_add_one, Fin.val_zero, show t + 1 = m₂ by omega, hgm]; rfl
  · change σFun ⟨1, by omega⟩ = u₁; simp [σFun, show 1 < m₁ by omega, f, traceSeq]
  · change σFun ⟨k.val + 3, _⟩ = u₂
    simp only [σFun, show k.val + 3 ≠ 0 by omega, ↓reduceIte,
      show ¬ (k.val + 3 < m₁) by omega, show k.val + 3 - (m₁ - 1) = 1 by omega]
    rfl

/-! ### Double counting via (G, u₁, u₂) ↔ (σ, k) -/

private lemma T_mul_eight {n : ℕ} (hn : 5 ≤ n) :
    OMA.S_oeis_a341743.T n (n + 1) * 8 = n.factorial * (n - 4) := by
  classical
  have : Finite (SimpleGraph (Fin n)) :=
    Finite.of_injective (fun G : SimpleGraph (Fin n) => G.Adj) fun _ _ h => SimpleGraph.ext h
  let S : Set (SimpleGraph (Fin n)) := {G : SimpleGraph (Fin n) | IsGood n G}
  let Gset : Finset (SimpleGraph (Fin n)) := (Set.toFinite S).toFinset
  have hT : OMA.S_oeis_a341743.T n (n + 1) = Gset.card :=
    Set.ncard_eq_toFinset_card S (Set.toFinite S)
  rw [hT]
  let P : SimpleGraph (Fin n) → Finset (Fin n × Fin n) := fun G =>
    Finset.univ.filter fun p =>
      ∃ v₀, G.degree v₀ = 4 ∧ G.Adj v₀ p.1 ∧ G.Adj v₀ p.2 ∧
        p.2 ≠ p.1 ∧ p.2 ≠ traceSeq G v₀ p.1 (traceLen G v₀ p.1 - 1)
  have hP8 : ∀ G ∈ Gset, (P G).card = 8 := fun G hG => by
    rw [Set.Finite.mem_toFinset] at hG
    obtain ⟨v₀, hd4, hd2⟩ := exists_unique_deg_four hn G hG
    let Q := (G.neighborFinset v₀).sigma fun u₁ =>
      ((G.neighborFinset v₀).erase u₁).erase (traceSeq G v₀ u₁ (traceLen G v₀ u₁ - 1))
    have hcardQ : Q.card = 8 := by
      rw [Finset.card_sigma]
      have heach : ∀ u₁ ∈ G.neighborFinset v₀,
          (((G.neighborFinset v₀).erase u₁).erase (traceSeq G v₀ u₁ (traceLen G v₀ u₁ - 1))).card = 2 := by
        intro u₁ hu₁
        have hu₁a : G.Adj v₀ u₁ := (mem_neighborFinset G v₀ u₁).mp hu₁
        obtain ⟨hm, _, _, hinj, _, hlast⟩ := trace_cycle G v₀ u₁ hd2 hu₁a
        have hend_mem : traceSeq G v₀ u₁ (traceLen G v₀ u₁ - 1) ∈ (G.neighborFinset v₀).erase u₁ :=
          Finset.mem_erase.mpr ⟨(hinj 1 _ (by omega) (by omega)).symm, (mem_neighborFinset G v₀ _).mpr hlast⟩
        rw [Finset.card_erase_of_mem hend_mem, Finset.card_erase_of_mem hu₁,
          card_neighborFinset_eq_degree, hd4]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, card_neighborFinset_eq_degree, hd4]; rfl
    rw [← hcardQ]
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · rintro ⟨u₁, u₂⟩ hp
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨v, hv4, h1, h2, h12, hend⟩
      have hvv : v = v₀ := by by_contra h; have := hd2 v h; omega
      subst hvv
      simp only [Q, Finset.mem_sigma, Finset.mem_erase, mem_neighborFinset]
      exact ⟨h1, hend, h12, h2⟩
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h; cases h; rfl
    · rintro ⟨u₁, u₂⟩ hq
      simp only [Q, Finset.mem_sigma, Finset.mem_erase, mem_neighborFinset] at hq
      refine ⟨(u₁, u₂), ?_, rfl⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨v₀, hd4, hq.1, hq.2.2.2, hq.2.2.1, hq.2.1⟩
  have hTriples : (Gset.sigma P).card = Gset.card * 8 := by
    rw [Finset.card_sigma, Finset.sum_congr rfl hP8, Finset.sum_const, smul_eq_mul]
  have hbij : (Finset.univ : Finset (Equiv.Perm (Fin n) × Fin (n - 4))).card = (Gset.sigma P).card := by
    refine Finset.card_bij
      (fun q _ => ⟨buildGraph hn q.1 q.2, (q.1 ⟨1, by omega⟩, q.1 ⟨q.2.val + 3, by have := q.2.isLt; omega⟩)⟩)
      ?_ ?_ ?_
    · rintro ⟨σ, k⟩ _
      have hk := k.isLt
      simp only [Finset.mem_sigma, P, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(Set.Finite.mem_toFinset _).mpr (buildGraph_isGood hn σ k), σ ⟨0, by omega⟩,
        buildGraph_deg_zero hn σ k, ?_, ?_, ?_, ?_⟩
      · rw [← mem_neighborFinset, buildGraph_nbr_zero, ← emb1_one hn σ k]; simp
      · rw [← mem_neighborFinset, buildGraph_nbr_zero, ← emb2_one hn σ k]; simp
      · intro h; have := congrArg Fin.val (σ.injective h); dsimp at this; omega
      · obtain ⟨hseq, hlen⟩ := trace_of_cyc (buildGraph hn σ k) (emb1 hn σ k)
          (fun i hi => buildGraph_nbr_emb1 hn σ k hi)
        have he10 : σ ⟨0, by omega⟩ = emb1 hn σ k 0 := rfl
        rw [he10, ← emb1_one hn σ k, hlen, show k.val + 3 - 1 = k.val + 2 by omega, hseq (k.val + 2) (by omega),
          emb1_apply]
        intro h; have := congrArg Fin.val (σ.injective h); dsimp at this; omega
    · rintro ⟨σ₁, k₁⟩ _ ⟨σ₂, k₂⟩ _ heq
      have hG : buildGraph hn σ₁ k₁ = buildGraph hn σ₂ k₂ := congrArg Sigma.fst heq
      have hp : (σ₁ ⟨1, by omega⟩, σ₁ ⟨k₁.val + 3, by have := k₁.isLt; omega⟩) =
          (σ₂ ⟨1, by omega⟩, σ₂ ⟨k₂.val + 3, by have := k₂.isLt; omega⟩) :=
        heq_iff_eq.mp (Sigma.mk.inj_iff.mp heq).2
      have hu1 : σ₁ ⟨1, by omega⟩ = σ₂ ⟨1, by omega⟩ := (Prod.mk.inj hp).1
      have hu2 : σ₁ ⟨k₁.val + 3, by have := k₁.isLt; omega⟩ =
          σ₂ ⟨k₂.val + 3, by have := k₂.isLt; omega⟩ := (Prod.mk.inj hp).2
      have hv0 : σ₁ ⟨0, by omega⟩ = σ₂ ⟨0, by omega⟩ := by
        by_contra hne
        have h4 := buildGraph_deg_zero hn σ₁ k₁
        rw [hG, buildGraph_deg_ne_zero hn σ₂ k₂ hne] at h4; omega
      obtain ⟨hs1, hl1⟩ := trace_of_cyc (buildGraph hn σ₁ k₁) (emb1 hn σ₁ k₁)
        (fun i hi => buildGraph_nbr_emb1 hn σ₁ k₁ hi)
      obtain ⟨hs2, hl2⟩ := trace_of_cyc (buildGraph hn σ₂ k₂) (emb1 hn σ₂ k₂)
        (fun i hi => buildGraph_nbr_emb1 hn σ₂ k₂ hi)
      have hk_eq : k₁ = k₂ := by
        have : k₁.val + 3 = k₂.val + 3 := by
          rw [← hl1, ← hl2, hG, show emb1 hn σ₁ k₁ 0 = σ₁ ⟨0, by omega⟩ from rfl,
            show emb1 hn σ₂ k₂ 0 = σ₂ ⟨0, by omega⟩ from rfl, hv0, emb1_one, emb1_one, hu1]
        exact Fin.ext (by omega)
      subst hk_eq
      obtain ⟨gt1, _⟩ := trace_of_cyc (buildGraph hn σ₁ k₁) (emb2 hn σ₁ k₁)
        (fun j hj => buildGraph_nbr_emb2 hn σ₁ k₁ hj)
      obtain ⟨gt2, _⟩ := trace_of_cyc (buildGraph hn σ₂ k₁) (emb2 hn σ₂ k₁)
        (fun j hj => buildGraph_nbr_emb2 hn σ₂ k₁ hj)
      have hσ : σ₁ = σ₂ := by
        apply Equiv.ext; intro x
        by_cases hx : x.val < k₁.val + 3
        · have h1 := hs1 x.val hx; have h2 := hs2 x.val hx
          rw [hG, show emb1 hn σ₁ k₁ 0 = σ₁ ⟨0, by omega⟩ from rfl, hv0, emb1_one, hu1, ← emb1_one hn] at h1
          exact h1.symm.trans h2
        · have h1 := gt1 (x.val - (k₁.val + 2)) (by have := k₁.isLt; have := x.isLt; omega)
          have h2 := gt2 (x.val - (k₁.val + 2)) (by have := k₁.isLt; have := x.isLt; omega)
          rw [hG, show emb2 hn σ₁ k₁ 0 = σ₁ ⟨0, by omega⟩ from rfl, hv0, emb2_one, hu2, ← emb2_one hn] at h1
          have h12 := h1.symm.trans h2
          rw [emb2_apply, emb2_apply, if_neg (by dsimp; omega), if_neg (by dsimp; omega)] at h12
          have hx' : (⟨k₁.val + 2 + (x.val - (k₁.val + 2)), by have := k₁.isLt; have := x.isLt; omega⟩ : Fin n) = x :=
            Fin.ext (by dsimp; omega)
          rwa [hx'] at h12
      exact Prod.ext hσ rfl
    · rintro ⟨G, u₁, u₂⟩ hmem
      simp only [Finset.mem_sigma, P, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨hG, v₀, hd4, hu₁, hu₂, h12, hend⟩
      rw [Set.Finite.mem_toFinset] at hG
      obtain ⟨σ, k, hbg, h1, h2⟩ := decompose_good hn G hG hd4 hu₁ hu₂ h12 hend
      exact ⟨(σ, k), Finset.mem_univ _, by simp [hbg, h1, h2]⟩
  have hdom : (Finset.univ : Finset (Equiv.Perm (Fin n) × Fin (n - 4))).card = n.factorial * (n - 4) := by
    simp [Fintype.card_perm]
  omega

end OeisA341743Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a341743.main := by
  intro n hn
  by_cases h4 : n = 4
  · subst h4; rw [OeisA341743Proof.T_four]; norm_num
  · have hq : ((OMA.S_oeis_a341743.T n (n + 1) * 8 : ℕ) : ℚ) =
        ((n.factorial * (n - 4) : ℕ) : ℚ) := congrArg Nat.cast (OeisA341743Proof.T_mul_eight (by omega))
    push_cast [Nat.cast_sub (by omega : 4 ≤ n)] at hq; linarith
