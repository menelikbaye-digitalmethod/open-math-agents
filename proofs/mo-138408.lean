import OMAStatements.S_mo_138408

namespace OMA_mo_138408

open Finset SimpleGraph Function
open scoped BigOperators
open OMA.S_mo_138408

-- ============================================================================
-- Walk helpers (prefix, suffix, adjacency, shortest-walk properties)
-- ============================================================================

private lemma walk_take_length {α : Type*} {G : SimpleGraph α} {s t : α}
    (p : G.Walk s t) : ∀ i, i ≤ p.length → ∃ q : G.Walk s (p.getVert i), q.length = i := by
  induction p with
  | nil =>
    intro i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    exact ⟨Walk.nil, rfl⟩
  | @cons u v w hadj rest ih =>
    intro i hi
    cases i with
    | zero => exact ⟨Walk.nil, rfl⟩
    | succ i =>
      have hi' : i ≤ rest.length := by simpa using hi
      obtain ⟨q, hq⟩ := ih i hi'
      exact ⟨Walk.cons hadj q, by simp [hq]⟩

private lemma walk_drop_length {α : Type*} {G : SimpleGraph α} {s t : α}
    (p : G.Walk s t) : ∀ j, j ≤ p.length → ∃ r : G.Walk (p.getVert j) t, r.length = p.length - j := by
  induction p with
  | nil =>
    intro j hj
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    exact ⟨Walk.nil, rfl⟩
  | @cons u v w hadj rest ih =>
    intro j hj
    cases j with
    | zero => exact ⟨Walk.cons hadj rest, (Nat.sub_zero _).symm⟩
    | succ j =>
      have hj' : j ≤ rest.length := by simpa using hj
      obtain ⟨r, hr⟩ := ih j hj'
      exact ⟨r, by simpa using hr⟩

private lemma walk_adj_succ {α : Type*} {G : SimpleGraph α} {s t : α}
    (p : G.Walk s t) : ∀ i, i < p.length → G.Adj (p.getVert i) (p.getVert (i + 1)) := by
  induction p with
  | nil => intro i hi; simp at hi
  | @cons u v w hadj rest ih =>
    intro i hi
    cases i with
    | zero => simpa using hadj
    | succ i => exact ih i (by simpa using hi)

private lemma shortest_walk_getVert_ne {α : Type*} {G : SimpleGraph α} {s t : α}
    (p : G.Walk s t) (hp : p.length = G.dist s t)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length) :
    p.getVert i ≠ p.getVert j := by
  intro heq
  obtain ⟨q, hq⟩ := walk_take_length p i (by omega)
  obtain ⟨r, hr⟩ := walk_drop_length p j hj
  let r' : G.Walk (p.getVert i) t := r.copy heq.symm rfl
  have hr' : r'.length = p.length - j := by simp [r', hr]
  have hle : G.dist s t ≤ (q.append r').length := G.dist_le (q.append r')
  rw [Walk.length_append, hq, hr'] at hle
  omega

private lemma shortest_walk_not_adj {α : Type*} {G : SimpleGraph α} {s t : α}
    (p : G.Walk s t) (hp : p.length = G.dist s t)
    {i j : ℕ} (hij : i + 1 < j) (hj : j ≤ p.length) :
    ¬ G.Adj (p.getVert i) (p.getVert j) := by
  intro hadj
  obtain ⟨q, hq⟩ := walk_take_length p i (by omega)
  obtain ⟨r, hr⟩ := walk_drop_length p j hj
  let w : G.Walk s t := q.append (Walk.cons hadj r)
  have hle : G.dist s t ≤ w.length := G.dist_le w
  have hw : w.length = i + 1 + (p.length - j) := by
    dsimp only [w]
    rw [Walk.length_append, Walk.length_cons, hq, hr]
    omega
  omega

private lemma shortest_walk_dist_to_end {α : Type*} {G : SimpleGraph α} {s t : α}
    (p : G.Walk s t) (hp : p.length = G.dist s t)
    {i : ℕ} (hi : i ≤ p.length) :
    G.dist (p.getVert i) t = p.length - i := by
  obtain ⟨r, hr⟩ := walk_drop_length p i hi
  have hle : G.dist (p.getVert i) t ≤ p.length - i := by
    rw [← hr]; exact G.dist_le r
  have hge : p.length - i ≤ G.dist (p.getVert i) t := by
    have hreach : G.Reachable (p.getVert i) t := ⟨r⟩
    obtain ⟨r2, hr2⟩ := hreach.exists_walk_length_eq_dist
    obtain ⟨q, hq⟩ := walk_take_length p i hi
    have hdist := G.dist_le (q.append r2)
    rw [Walk.length_append, hq, hr2] at hdist
    omega
  omega

-- ============================================================================
-- Part 1: Sperner bound dist s t ≤ n.choose (n / 2)
-- ============================================================================

private lemma clause1 (n : ℕ) (w : Fin n → ℕ) (k c : ℕ) (s t : V n) :
    (graph w k c).dist s t ≤ n.choose (n / 2) := by
  classical
  by_cases hreach : (graph w k c).Reachable s t
  · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    -- For each step i < p.length, choose a minimal-card subset m i ⊆ v_i ∩ v_{i+1} with weight ≥ k
    have hex : ∀ i : Fin p.length, ∃ m : V n,
        m ⊆ p.getVert i.val ∩ p.getVert (i.val + 1) ∧ k ≤ weight w m ∧
        ∀ m' : V n, m' ⊆ m → k ≤ weight w m' → m' = m := by
      intro i
      have hadj := walk_adj_succ p i.val i.isLt
      let cand : Finset (V n) :=
        (p.getVert i.val ∩ p.getVert (i.val + 1)).powerset.filter fun m => k ≤ weight w m
      have hne : cand.Nonempty := by
        refine ⟨p.getVert i.val ∩ p.getVert (i.val + 1), ?_⟩
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Subset.rfl, hadj.2.2.2⟩
      obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image cand Finset.card hne
      rw [Finset.mem_filter, Finset.mem_powerset] at hm_mem
      refine ⟨m, hm_mem.1, hm_mem.2, ?_⟩
      intro m' hm'sub hm'w
      have hm'_mem : m' ∈ cand := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨hm'sub.trans hm_mem.1, hm'w⟩
      have hcard : m.card ≤ m'.card := hm_min m' hm'_mem
      exact Finset.eq_of_subset_of_card_le hm'sub hcard
    choose m hm_sub hm_w hm_min using hex
    have hnot_sub : ∀ i j : Fin p.length, i ≠ j → ¬ (m i ⊆ m j) := by
      intro i j hne hsub
      have heq : m i = m j := hm_min j (m i) hsub (hm_w i)
      -- WLOG i.val < j.val
      have hord : ∀ a b : Fin p.length, a.val < b.val → m a = m b → False := by
        intro a b hab hmab
        have hadj_a := walk_adj_succ p a.val a.isLt
        have hadj_b := walk_adj_succ p b.val b.isLt
        have hsub_inter : m a ⊆ p.getVert a.val ∩ p.getVert (b.val + 1) := by
          refine Finset.subset_inter ?_ ?_
          · exact (hm_sub a).trans Finset.inter_subset_left
          · rw [hmab]; exact (hm_sub b).trans Finset.inter_subset_right
        have hw_inter : k ≤ weight w (p.getVert a.val ∩ p.getVert (b.val + 1)) :=
          le_trans (hm_w a) (Finset.sum_le_sum_of_subset hsub_inter)
        have hne_v : p.getVert a.val ≠ p.getVert (b.val + 1) :=
          shortest_walk_getVert_ne p hp (by omega) (by omega)
        have hadj_ab : (graph w k c).Adj (p.getVert a.val) (p.getVert (b.val + 1)) :=
          ⟨hne_v, hadj_a.2.1, hadj_b.2.2.1, hw_inter⟩
        exact shortest_walk_not_adj p hp (by omega) (by omega) hadj_ab
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hord i j hlt heq
      · exact hord j i hgt heq.symm
    have hm_inj : Function.Injective m := by
      intro i j heq
      by_contra hne
      exact hnot_sub i j hne (by rw [heq])
    let 𝒜 : Finset (V n) := Finset.univ.image m
    have hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (V n)) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨i, _, rfl⟩ := hx
      obtain ⟨j, _, rfl⟩ := hy
      exact hnot_sub i j (fun h => hxy (congrArg m h))
    have hsperner := hanti.sperner
    have hcard : 𝒜.card = p.length := by
      dsimp only [𝒜]
      rw [Finset.card_image_of_injective _ hm_inj, Finset.card_univ, Fintype.card_fin]
    rw [← hp, ← hcard]
    simpa [Fintype.card_fin] using hsperner
  · rw [SimpleGraph.dist_eq_zero_of_not_reachable hreach]
    exact Nat.zero_le _

-- ============================================================================
-- Part 2: Profile bound dist s t < profileBound label t ≤ (n + 1)^(2 * q)
-- ============================================================================

private lemma bucket_mem_iff {n q : ℕ} (label : Fin n → Fin q) (t : V n)
    (b : Fin q × Bool) (i : Fin n) :
    i ∈ bucket label t b ↔ (label i, decide (i ∈ t)) = b := by
  simp [bucket]

private lemma exists_perm_of_same_profile {n q : ℕ} (label : Fin n → Fin q) (t u u' : V n)
    (hprof : ∀ b : Fin q × Bool, (u ∩ bucket label t b).card = (u' ∩ bucket label t b).card) :
    ∃ π : Equiv.Perm (Fin n),
      (∀ i, label (π i) = label i) ∧
      t.map π.toEmbedding = t ∧
      u.map π.toEmbedding = u' := by
  classical
  -- For each bucket b, build an equivalence on {i // i ∈ bucket b} sending u ∩ bucket b to u' ∩ bucket b
  have hb_equiv : ∀ b : Fin q × Bool,
      ∃ e : {i : Fin n // i ∈ bucket label t b} ≃ {i : Fin n // i ∈ bucket label t b},
        ∀ x, (e x).val ∈ u' ↔ x.val ∈ u := by
    intro b
    let B := bucket label t b
    let A1 := u ∩ B
    let A2 := u' ∩ B
    let C1 := B \ u
    let C2 := B \ u'
    have hA : A1.card = A2.card := hprof b
    have hC : C1.card = C2.card := by
      have h1 : A1.card + C1.card = B.card := by
        dsimp only [A1, C1]
        rw [Finset.inter_comm]
        exact Finset.card_inter_add_card_sdiff B u
      have h2 : A2.card + C2.card = B.card := by
        dsimp only [A2, C2]
        rw [Finset.inter_comm]
        exact Finset.card_inter_add_card_sdiff B u'
      omega
    obtain ⟨eA⟩ := Fintype.card_eq.mp (by simpa [Fintype.card_coe] using hA : Fintype.card A1 = Fintype.card A2)
    obtain ⟨eC⟩ := Fintype.card_eq.mp (by simpa [Fintype.card_coe] using hC : Fintype.card C1 = Fintype.card C2)
    let split1 : {i // i ∈ B} ≃ (A1 ⊕ C1) :=
      { toFun := fun x =>
          if h : x.val ∈ u then Sum.inl ⟨x.val, Finset.mem_inter.mpr ⟨h, x.property⟩⟩
          else Sum.inr ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, h⟩⟩
        invFun := fun s => match s with
          | Sum.inl y => ⟨y.val, (Finset.mem_inter.mp y.property).2⟩
          | Sum.inr y => ⟨y.val, (Finset.mem_sdiff.mp y.property).1⟩
        left_inv := fun x => by
          by_cases h : x.val ∈ u <;> simp [h]
        right_inv := fun s => by
          cases s with
          | inl y =>
            have hy : y.val ∈ u := (Finset.mem_inter.mp y.property).1
            simp [hy]
          | inr y =>
            have hy : y.val ∉ u := (Finset.mem_sdiff.mp y.property).2
            simp [hy] }
    let split2 : {i // i ∈ B} ≃ (A2 ⊕ C2) :=
      { toFun := fun x =>
          if h : x.val ∈ u' then Sum.inl ⟨x.val, Finset.mem_inter.mpr ⟨h, x.property⟩⟩
          else Sum.inr ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, h⟩⟩
        invFun := fun s => match s with
          | Sum.inl y => ⟨y.val, (Finset.mem_inter.mp y.property).2⟩
          | Sum.inr y => ⟨y.val, (Finset.mem_sdiff.mp y.property).1⟩
        left_inv := fun x => by
          by_cases h : x.val ∈ u' <;> simp [h]
        right_inv := fun s => by
          cases s with
          | inl y =>
            have hy : y.val ∈ u' := (Finset.mem_inter.mp y.property).1
            simp [hy]
          | inr y =>
            have hy : y.val ∉ u' := (Finset.mem_sdiff.mp y.property).2
            simp [hy] }
    let e : {i // i ∈ B} ≃ {i // i ∈ B} := (split1.trans (Equiv.sumCongr eA eC)).trans split2.symm
    refine ⟨e, fun x => ?_⟩
    by_cases hx : x.val ∈ u
    · simp only [e, Equiv.trans_apply, split1, Equiv.coe_fn_mk, Equiv.sumCongr_apply,
        split2, Equiv.coe_fn_symm_mk, iff_true, hx]
      exact (Finset.mem_inter.mp (eA ⟨x.val, Finset.mem_inter.mpr ⟨hx, x.property⟩⟩).property).1
    · simp only [e, Equiv.trans_apply, split1, Equiv.coe_fn_mk, Equiv.sumCongr_apply,
        split2, Equiv.coe_fn_symm_mk, iff_false, hx]
      exact (Finset.mem_sdiff.mp (eC ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩).property).2
  choose eb heb using hb_equiv
  -- Glue across all buckets via Fin n ≃ Σ b, {i // i ∈ bucket label t b}
  let toSigma : Fin n ≃ Σ b : Fin q × Bool, {i : Fin n // i ∈ bucket label t b} :=
    { toFun := fun i => ⟨(label i, decide (i ∈ t)), ⟨i, (bucket_mem_iff label t _ i).mpr rfl⟩⟩
      invFun := fun x => x.2.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨b, ⟨i, hi⟩⟩ => by
        have hbi : (label i, decide (i ∈ t)) = b := (bucket_mem_iff label t b i).mp hi
        subst hbi
        rfl }
  let π : Equiv.Perm (Fin n) := (toSigma.trans (Equiv.sigmaCongrRight eb)).trans toSigma.symm
  have hbucket_pres : ∀ i : Fin n,
      (label (π i), decide (π i ∈ t)) = (label i, decide (i ∈ t)) := by
    intro i
    have hmem : π i ∈ bucket label t (label i, decide (i ∈ t)) :=
      (eb (label i, decide (i ∈ t)) ⟨i, (bucket_mem_iff label t _ i).mpr rfl⟩).property
    exact (bucket_mem_iff label t _ (π i)).mp hmem
  have hlabel : ∀ i : Fin n, label (π i) = label i := fun i =>
    congrArg Prod.fst (hbucket_pres i)
  have ht_iff : ∀ i : Fin n, π i ∈ t ↔ i ∈ t := by
    intro i
    have hd := congrArg Prod.snd (hbucket_pres i)
    simpa [decide_eq_decide] using hd
  have hu_iff : ∀ i : Fin n, π i ∈ u' ↔ i ∈ u := fun i =>
    heb (label i, decide (i ∈ t)) ⟨i, (bucket_mem_iff label t _ i).mpr rfl⟩
  refine ⟨π, hlabel, ?_, ?_⟩
  · ext j
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (ht_iff i).mpr hi
    · intro hj
      refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
      have := ht_iff (π.symm j)
      rw [π.apply_symm_apply] at this
      exact this.mp hj
  · ext j
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (hu_iff i).mpr hi
    · intro hj
      refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
      have := hu_iff (π.symm j)
      rw [π.apply_symm_apply] at this
      exact this.mp hj

private lemma perm_graph_hom {n q : ℕ} (label : Fin n → Fin q) (value : Fin q → ℕ)
    (k c : ℕ) (π : Equiv.Perm (Fin n)) (hlabel : ∀ i, label (π i) = label i) :
    ∀ u v : V n, (graph (value ∘ label) k c).Adj u v →
      (graph (value ∘ label) k c).Adj (u.map π.toEmbedding) (v.map π.toEmbedding) := by
  have hwt : ∀ x : V n, weight (value ∘ label) (x.map π.toEmbedding) = weight (value ∘ label) x := by
    intro x
    unfold weight
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hlabel i]
  intro u v ⟨hne, hu, hv, hinter⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    apply hne
    ext i
    have hmem := Finset.ext_iff.mp heq (π i)
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq,
      exists_eq_right] at hmem
    exact hmem
  · rw [hwt]; exact hu
  · rw [hwt]; exact hv
  · have hm : (u ∩ v).map π.toEmbedding = u.map π.toEmbedding ∩ v.map π.toEmbedding := by
      ext j
      simp only [Finset.mem_map, Finset.mem_inter, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨i, ⟨hiu, hiv⟩, rfl⟩; exact ⟨⟨i, hiu, rfl⟩, ⟨i, hiv, rfl⟩⟩
      · rintro ⟨⟨i1, hi1, rfl⟩, ⟨i2, hi2, h2⟩⟩
        have h12 := π.injective h2
        exact ⟨i1, ⟨hi1, h12 ▸ hi2⟩, rfl⟩
    rw [← hm, hwt]
    exact hinter

private lemma walk_map_perm {n q : ℕ} (label : Fin n → Fin q) (value : Fin q → ℕ)
    (k c : ℕ) (π : Equiv.Perm (Fin n)) (hlabel : ∀ i, label (π i) = label i)
    {u v : V n} (p : (graph (value ∘ label) k c).Walk u v) :
    ∃ p' : (graph (value ∘ label) k c).Walk (u.map π.toEmbedding) (v.map π.toEmbedding),
      p'.length = p.length := by
  induction p with
  | nil => exact ⟨Walk.nil, rfl⟩
  | @cons a b d hadj rest ih =>
    obtain ⟨r', hr'⟩ := ih
    exact ⟨Walk.cons (perm_graph_hom label value k c π hlabel a b hadj) r', by simp [hr']⟩

private lemma nat_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma nat_prod_pos {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, 0 < f i) : 0 < ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.mul_pos (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma clause2 (n q : ℕ) (label : Fin n → Fin q) (value : Fin q → ℕ)
    (k c : ℕ) (s t : V n) :
    (graph (value ∘ label) k c).dist s t < profileBound label t ∧
      profileBound label t ≤ (n + 1) ^ (2 * q) := by
  classical
  have hbound : profileBound label t ≤ (n + 1) ^ (2 * q) := by
    calc profileBound label t
        = ∏ b : Fin q × Bool, ((bucket label t b).card + 1) := rfl
      _ ≤ ∏ _b : Fin q × Bool, (n + 1) :=
          nat_prod_le_prod Finset.univ _ _ fun b _ =>
            Nat.add_le_add_right
              (by simpa [Fintype.card_fin] using (bucket label t b).card_le_univ) 1
      _ = (n + 1) ^ (2 * q) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_bool, mul_comm]
  refine ⟨?_, hbound⟩
  let Profile := (b : Fin q × Bool) → Fin ((bucket label t b).card + 1)
  have hcard_prof : Fintype.card Profile = profileBound label t := by
    dsimp only [Profile, profileBound]
    rw [Fintype.card_pi]
    simp [Fintype.card_fin]
  have hpos_prof : 0 < profileBound label t := by
    unfold profileBound
    exact nat_prod_pos Finset.univ _ fun b _ => Nat.succ_pos _
  by_cases hreach : (graph (value ∘ label) k c).Reachable s t
  · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    let prof (u : V n) : Profile := fun b =>
      ⟨(u ∩ bucket label t b).card, Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right)⟩
    let f : Fin (p.length + 1) → Profile := fun i => prof (p.getVert i.val)
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hprof_eq : ∀ b : Fin q × Bool,
          (p.getVert i.val ∩ bucket label t b).card = (p.getVert j.val ∩ bucket label t b).card := by
        intro b
        exact congrArg (fun g : Profile => (g b).val) hij
      have hdist_le : ∀ a b : Fin (p.length + 1),
          (∀ x : Fin q × Bool, (p.getVert a.val ∩ bucket label t x).card =
            (p.getVert b.val ∩ bucket label t x).card) →
          (graph (value ∘ label) k c).dist (p.getVert b.val) t ≤
            (graph (value ∘ label) k c).dist (p.getVert a.val) t := by
        intro a b hab
        obtain ⟨π, hlab, htmap, humap⟩ :=
          exists_perm_of_same_profile label t (p.getVert a.val) (p.getVert b.val) hab
        obtain ⟨ra, hra⟩ := walk_drop_length p a.val (Nat.lt_succ_iff.mp a.isLt)
        have hreach_a : (graph (value ∘ label) k c).Reachable (p.getVert a.val) t := ⟨ra⟩
        obtain ⟨wa, hwa⟩ := hreach_a.exists_walk_length_eq_dist
        obtain ⟨wb, hwb⟩ := walk_map_perm label value k c π hlab wa
        have hdist_b : (graph (value ∘ label) k c).dist
            ((p.getVert a.val).map π.toEmbedding) (t.map π.toEmbedding) ≤ wb.length :=
          SimpleGraph.dist_le wb
        rw [hwb, hwa] at hdist_b
        rw [humap, htmap] at hdist_b
        exact hdist_b
      have h1 := hdist_le i j hprof_eq
      have h2 := hdist_le j i (fun b => (hprof_eq b).symm)
      rw [shortest_walk_dist_to_end p hp (Nat.lt_succ_iff.mp i.isLt),
        shortest_walk_dist_to_end p hp (Nat.lt_succ_iff.mp j.isLt)] at h1 h2
      have hival : i.val = j.val := by omega
      exact hne (Fin.ext hival)
    have hcard_le : p.length + 1 ≤ Fintype.card Profile := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj
    rw [hcard_prof] at hcard_le
    omega
  · rw [SimpleGraph.dist_eq_zero_of_not_reachable hreach]
    exact hpos_prof

-- ============================================================================
-- Part 3: Explicit 8-item witness w = ![7, 10, 9, 12, 13, 14, 13, 46], dist = 8
-- ============================================================================

private def exW : Fin 8 → ℕ := ![7, 10, 9, 12, 13, 14, 13, 46]

private def maskWeight (m : ℕ) : ℕ :=
  (if m % 2 = 1 then 7 else 0) +
  (if (m / 2) % 2 = 1 then 10 else 0) +
  (if (m / 4) % 2 = 1 then 9 else 0) +
  (if (m / 8) % 2 = 1 then 12 else 0) +
  (if (m / 16) % 2 = 1 then 13 else 0) +
  (if (m / 32) % 2 = 1 then 14 else 0) +
  (if (m / 64) % 2 = 1 then 13 else 0)

private def bitAnd7 (a b : ℕ) : ℕ :=
  (if a % 2 = 1 ∧ b % 2 = 1 then 1 else 0) +
  (if (a / 2) % 2 = 1 ∧ (b / 2) % 2 = 1 then 2 else 0) +
  (if (a / 4) % 2 = 1 ∧ (b / 4) % 2 = 1 then 4 else 0) +
  (if (a / 8) % 2 = 1 ∧ (b / 8) % 2 = 1 then 8 else 0) +
  (if (a / 16) % 2 = 1 ∧ (b / 16) % 2 = 1 then 16 else 0) +
  (if (a / 32) % 2 = 1 ∧ (b / 32) % 2 = 1 then 32 else 0) +
  (if (a / 64) % 2 = 1 ∧ (b / 64) % 2 = 1 then 64 else 0)

private def potMask : ℕ → ℕ
  | 14 => 5 | 15 => 5 | 22 => 6 | 23 => 6 | 25 => 7 | 26 => 6 | 27 => 6 | 28 => 6 | 29 => 6
  | 30 => 5 | 35 => 3 | 38 => 4 | 39 => 3 | 41 => 4 | 42 => 4 | 43 => 3 | 44 => 5 | 45 => 4
  | 46 => 4 | 49 => 2 | 50 => 3 | 51 => 2 | 52 => 0 | 53 => 1 | 70 => 6 | 71 => 6 | 73 => 7
  | 74 => 6 | 75 => 6 | 76 => 6 | 77 => 6 | 78 => 5 | 81 => 8 | 82 => 7 | 83 => 7 | 84 => 7
  | 85 => 7 | 86 => 6 | 88 => 8 | 89 => 7 | 97 => 4 | 98 => 4 | 99 => 3 | 100 => 5 | 101 => 4
  | _ => 9

private def validMasks : List ℕ :=
  [14, 15, 22, 23, 25, 26, 27, 28, 29, 30, 35, 38, 39, 41, 42, 43, 44, 45, 46, 49, 50, 51,
   52, 53, 56, 70, 71, 73, 74, 75, 76, 77, 78, 81, 82, 83, 84, 85, 86, 88, 89, 97, 98, 99,
   100, 101, 104, 112]

private lemma validMasks_complete :
    ∀ m : Fin 128, 31 ≤ maskWeight m.val → maskWeight m.val ≤ 45 → m.val ∈ validMasks := by
  decide

private lemma potMask_step_valid :
    ∀ u ∈ validMasks, ∀ v ∈ validMasks,
      31 ≤ maskWeight (bitAnd7 u v) → potMask v ≤ potMask u + 1 := by
  decide

private def toBits (u : V 8) : ℕ :=
  (if (0 : Fin 8) ∈ u then 1 else 0) +
  (if (1 : Fin 8) ∈ u then 2 else 0) +
  (if (2 : Fin 8) ∈ u then 4 else 0) +
  (if (3 : Fin 8) ∈ u then 8 else 0) +
  (if (4 : Fin 8) ∈ u then 16 else 0) +
  (if (5 : Fin 8) ∈ u then 32 else 0) +
  (if (6 : Fin 8) ∈ u then 64 else 0)

private lemma toBits_lt (u : V 8) : toBits u < 128 := by
  unfold toBits
  have h0 : (if (0 : Fin 8) ∈ u then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have h1 : (if (1 : Fin 8) ∈ u then 2 else 0) ≤ 2 := by split_ifs <;> omega
  have h2 : (if (2 : Fin 8) ∈ u then 4 else 0) ≤ 4 := by split_ifs <;> omega
  have h3 : (if (3 : Fin 8) ∈ u then 8 else 0) ≤ 8 := by split_ifs <;> omega
  have h4 : (if (4 : Fin 8) ∈ u then 16 else 0) ≤ 16 := by split_ifs <;> omega
  have h5 : (if (5 : Fin 8) ∈ u then 32 else 0) ≤ 32 := by split_ifs <;> omega
  have h6 : (if (6 : Fin 8) ∈ u then 64 else 0) ≤ 64 := by split_ifs <;> omega
  omega

private lemma bits_extract (b0 b1 b2 b3 b4 b5 b6 : ℕ)
    (h0 : b0 ≤ 1) (h1 : b1 ≤ 1) (h2 : b2 ≤ 1) (h3 : b3 ≤ 1)
    (h4 : b4 ≤ 1) (h5 : b5 ≤ 1) (h6 : b6 ≤ 1) :
    let m := b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6
    m % 2 = b0 ∧ (m / 2) % 2 = b1 ∧ (m / 4) % 2 = b2 ∧ (m / 8) % 2 = b3 ∧
    (m / 16) % 2 = b4 ∧ (m / 32) % 2 = b5 ∧ (m / 64) % 2 = b6 := by
  omega

private lemma toBits_mod (u : V 8) :
    (toBits u % 2 = 1 ↔ (0 : Fin 8) ∈ u) ∧
    ((toBits u / 2) % 2 = 1 ↔ (1 : Fin 8) ∈ u) ∧
    ((toBits u / 4) % 2 = 1 ↔ (2 : Fin 8) ∈ u) ∧
    ((toBits u / 8) % 2 = 1 ↔ (3 : Fin 8) ∈ u) ∧
    ((toBits u / 16) % 2 = 1 ↔ (4 : Fin 8) ∈ u) ∧
    ((toBits u / 32) % 2 = 1 ↔ (5 : Fin 8) ∈ u) ∧
    ((toBits u / 64) % 2 = 1 ↔ (6 : Fin 8) ∈ u) := by
  let b (i : Fin 8) : ℕ := if i ∈ u then 1 else 0
  have hb : ∀ i, b i ≤ 1 := fun i => by dsimp only [b]; split_ifs <;> omega
  have hm : toBits u = b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5 + 64 * b 6 := by
    unfold toBits
    dsimp only [b]
    have e1 : (if (1 : Fin 8) ∈ u then 2 else 0) = 2 * (if (1 : Fin 8) ∈ u then 1 else 0) := by split_ifs <;> omega
    have e2 : (if (2 : Fin 8) ∈ u then 4 else 0) = 4 * (if (2 : Fin 8) ∈ u then 1 else 0) := by split_ifs <;> omega
    have e3 : (if (3 : Fin 8) ∈ u then 8 else 0) = 8 * (if (3 : Fin 8) ∈ u then 1 else 0) := by split_ifs <;> omega
    have e4 : (if (4 : Fin 8) ∈ u then 16 else 0) = 16 * (if (4 : Fin 8) ∈ u then 1 else 0) := by split_ifs <;> omega
    have e5 : (if (5 : Fin 8) ∈ u then 32 else 0) = 32 * (if (5 : Fin 8) ∈ u then 1 else 0) := by split_ifs <;> omega
    have e6 : (if (6 : Fin 8) ∈ u then 64 else 0) = 64 * (if (6 : Fin 8) ∈ u then 1 else 0) := by split_ifs <;> omega
    omega
  have hbe := bits_extract (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6)
    (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5) (hb 6)
  rw [← hm] at hbe
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbe.1]; dsimp only [b]; split_ifs <;> simp_all
  · rw [hbe.2.1]; dsimp only [b]; split_ifs <;> simp_all
  · rw [hbe.2.2.1]; dsimp only [b]; split_ifs <;> simp_all
  · rw [hbe.2.2.2.1]; dsimp only [b]; split_ifs <;> simp_all
  · rw [hbe.2.2.2.2.1]; dsimp only [b]; split_ifs <;> simp_all
  · rw [hbe.2.2.2.2.2.1]; dsimp only [b]; split_ifs <;> simp_all
  · rw [hbe.2.2.2.2.2.2]; dsimp only [b]; split_ifs <;> simp_all

private lemma not_mem_seven_of_weight_le (u : V 8) (hw : weight exW u ≤ 45) :
    (7 : Fin 8) ∉ u := by
  intro h7
  have hle : exW 7 ≤ weight exW u :=
    Finset.single_le_sum (f := exW) (fun _ _ => Nat.zero_le _) h7
  have hv : exW 7 = 46 := by decide
  omega

private lemma sum_fin8 (f : Fin 8 → ℕ) :
    ∑ i : Fin 8, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  have huniv : (Finset.univ : Finset (Fin 8)) = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
  rw [huniv]
  simp
  omega

private lemma weight_exW_eq_maskWeight (u : V 8) (h7 : (7 : Fin 8) ∉ u) :
    weight exW u = maskWeight (toBits u) := by
  unfold weight
  have hsum : ∑ i ∈ u, exW i = ∑ i : Fin 8, if i ∈ u then exW i else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp
  rw [hsum, sum_fin8]
  have hmod := toBits_mod u
  unfold maskWeight
  have hw0 : exW 0 = 7 := by decide
  have hw1 : exW 1 = 10 := by decide
  have hw2 : exW 2 = 9 := by decide
  have hw3 : exW 3 = 12 := by decide
  have hw4 : exW 4 = 13 := by decide
  have hw5 : exW 5 = 14 := by decide
  have hw6 : exW 6 = 13 := by decide
  simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, h7, ↓reduceIte, add_zero,
    hmod.1, hmod.2.1, hmod.2.2.1, hmod.2.2.2.1, hmod.2.2.2.2.1, hmod.2.2.2.2.2.1,
    hmod.2.2.2.2.2.2]

private lemma toBits_inter (u v : V 8) :
    toBits (u ∩ v) = bitAnd7 (toBits u) (toBits v) := by
  have hu := toBits_mod u
  have hv := toBits_mod v
  unfold bitAnd7
  simp only [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.1,
    hu.2.2.2.2.2.2, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
    hv.2.2.2.2.2.2]
  unfold toBits
  simp only [Finset.mem_inter]

private lemma pot_step (u v : V 8) (hadj : (graph exW 31 45).Adj u v) :
    potMask (toBits v) ≤ potMask (toBits u) + 1 := by
  have hu7 : (7 : Fin 8) ∉ u := not_mem_seven_of_weight_le u hadj.2.1
  have hv7 : (7 : Fin 8) ∉ v := not_mem_seven_of_weight_le v hadj.2.2.1
  have huv7 : (7 : Fin 8) ∉ u ∩ v := fun h => hu7 (Finset.mem_inter.mp h).1
  have hwu : maskWeight (toBits u) ≤ 45 := by
    rw [← weight_exW_eq_maskWeight u hu7]; exact hadj.2.1
  have hwv : maskWeight (toBits v) ≤ 45 := by
    rw [← weight_exW_eq_maskWeight v hv7]; exact hadj.2.2.1
  have hwuv : 31 ≤ maskWeight (bitAnd7 (toBits u) (toBits v)) := by
    rw [← toBits_inter u v, ← weight_exW_eq_maskWeight (u ∩ v) huv7]
    exact hadj.2.2.2
  have hwu31 : 31 ≤ maskWeight (toBits u) := by
    rw [← weight_exW_eq_maskWeight u hu7]
    exact le_trans hadj.2.2.2 (Finset.sum_le_sum_of_subset Finset.inter_subset_left)
  have hwv31 : 31 ≤ maskWeight (toBits v) := by
    rw [← weight_exW_eq_maskWeight v hv7]
    exact le_trans hadj.2.2.2 (Finset.sum_le_sum_of_subset Finset.inter_subset_right)
  have hu_mem : toBits u ∈ validMasks :=
    validMasks_complete ⟨toBits u, toBits_lt u⟩ hwu31 hwu
  have hv_mem : toBits v ∈ validMasks :=
    validMasks_complete ⟨toBits v, toBits_lt v⟩ hwv31 hwv
  exact potMask_step_valid (toBits u) hu_mem (toBits v) hv_mem hwuv

private lemma pot_walk_le {u v : V 8} (p : (graph exW 31 45).Walk u v) :
    potMask (toBits v) ≤ potMask (toBits u) + p.length := by
  induction p with
  | nil => simp
  | @cons a b d hadj rest ih =>
    have hs := pot_step a b hadj
    simp only [Walk.length_cons]
    omega

private def v0 : V 8 := {2, 4, 5}
private def v1 : V 8 := {0, 2, 4, 5}
private def v2 : V 8 := {0, 1, 4, 5}
private def v3 : V 8 := {0, 1, 2, 5}
private def v4 : V 8 := {1, 2, 3, 5}
private def v5 : V 8 := {1, 2, 3, 4}
private def v6 : V 8 := {1, 2, 4, 6}
private def v7 : V 8 := {0, 1, 4, 6}
private def v8 : V 8 := {0, 4, 6}

private lemma mk_adj {u v : V 8}
    (h : u ≠ v ∧ (∑ i ∈ u, exW i) ≤ 45 ∧ (∑ i ∈ v, exW i) ≤ 45 ∧ 31 ≤ ∑ i ∈ u ∩ v, exW i) :
    (graph exW 31 45).Adj u v := h

private lemma ex_walk : ∃ p : (graph exW 31 45).Walk v0 v8, p.length = 8 := by
  have e01 : (graph exW 31 45).Adj v0 v1 := mk_adj (by decide)
  have e12 : (graph exW 31 45).Adj v1 v2 := mk_adj (by decide)
  have e23 : (graph exW 31 45).Adj v2 v3 := mk_adj (by decide)
  have e34 : (graph exW 31 45).Adj v3 v4 := mk_adj (by decide)
  have e45 : (graph exW 31 45).Adj v4 v5 := mk_adj (by decide)
  have e56 : (graph exW 31 45).Adj v5 v6 := mk_adj (by decide)
  have e67 : (graph exW 31 45).Adj v6 v7 := mk_adj (by decide)
  have e78 : (graph exW 31 45).Adj v7 v8 := mk_adj (by decide)
  refine ⟨Walk.cons e01 (Walk.cons e12 (Walk.cons e23 (Walk.cons e34
    (Walk.cons e45 (Walk.cons e56 (Walk.cons e67 (Walk.cons e78 Walk.nil))))))), rfl⟩

private lemma clause3 :
    ∃ (w : Fin 8 → ℕ) (s t : V 8), (∀ i, 0 < w i) ∧ (graph w 31 45).dist s t = 8 := by
  refine ⟨exW, v0, v8, ?_, ?_⟩
  · decide
  · obtain ⟨p, hp⟩ := ex_walk
    have hle : (graph exW 31 45).dist v0 v8 ≤ 8 :=
      le_trans (SimpleGraph.dist_le p) (le_of_eq hp)
    have hreach : (graph exW 31 45).Reachable v0 v8 := ⟨p⟩
    obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
    have hpot := pot_walk_le q
    have h0 : potMask (toBits v0) = 0 := by decide
    have h8 : potMask (toBits v8) = 8 := by decide
    rw [h0, h8, hq] at hpot
    omega

theorem main_proof :
    (∀ n (w : Fin n → ℕ) k c (s t : V n),
      (graph w k c).dist s t ≤ n.choose (n / 2)) ∧
    (∀ n q (label : Fin n → Fin q) (value : Fin q → ℕ) k c (s t : V n),
      (graph (value ∘ label) k c).dist s t < profileBound label t ∧
      profileBound label t ≤ (n + 1) ^ (2 * q)) ∧
    (∃ (w : Fin 8 → ℕ) (s t : V 8), (∀ i, 0 < w i) ∧
      (graph w 31 45).dist s t = 8) :=
  ⟨clause1, clause2, clause3⟩

end OMA_mo_138408

theorem OMA.solution : type_of% @OMA.S_mo_138408.main := OMA_mo_138408.main_proof
