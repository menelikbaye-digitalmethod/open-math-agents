import OMAStatements.S_mo_459627

open OMA.S_mo_459627
open SimpleGraph (Walk)

namespace P_mo_459627

/-! ## Part 1: Locally tree-like regular graphs -/

private def ballFinset {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] [DecidableEq V]
    (v₀ : V) : ℕ → Finset V
  | 0 => {v₀}
  | k + 1 => ballFinset G v₀ k ∪ (ballFinset G v₀ k).biUnion (fun u => G.neighborFinset u)

private theorem ballFinset_mono {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] [DecidableEq V]
    (v₀ : V) {m n : ℕ} (h : m ≤ n) : ballFinset G v₀ m ⊆ ballFinset G v₀ n := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

private theorem mem_ballFinset_iff {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [DecidableEq V] (v₀ x : V) (k : ℕ) :
    x ∈ ballFinset G v₀ k ↔ G.edist v₀ x ≤ (k : ℕ∞) := by
  induction k generalizing x with
  | zero =>
    simp only [ballFinset, Finset.mem_singleton, Nat.cast_zero, nonpos_iff_eq_zero,
      SimpleGraph.edist_eq_zero_iff]
    exact eq_comm
  | succ k ih =>
    simp only [ballFinset, Finset.mem_union, Finset.mem_biUnion, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro (hx | ⟨y, hy, hyx⟩)
      · exact ((ih x).mp hx).trans (by norm_cast; omega)
      · have hdy := (ih y).mp hy
        have hne : G.edist v₀ y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hdy
        obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
        have hp_len : p.length ≤ k := by
          have : (p.length : ℕ∞) ≤ k := hp ▸ hdy
          exact Nat.cast_le.mp this
        have hpx : G.edist v₀ x ≤ (p.append (Walk.cons hyx Walk.nil)).length :=
          SimpleGraph.edist_le (p.append (Walk.cons hyx Walk.nil))
        have hlen : (p.append (Walk.cons hyx Walk.nil)).length ≤ k + 1 := by
          simp only [Walk.length_append, Walk.length_cons, Walk.length_nil]
          omega
        exact hpx.trans (by exact_mod_cast hlen)
    · intro hle
      by_cases hle' : G.edist v₀ x ≤ (k : ℕ∞)
      · exact Or.inl ((ih x).mpr hle')
      · right
        have heq : G.edist v₀ x = ((k + 1 : ℕ) : ℕ∞) := by
          have hne : G.edist v₀ x ≠ ⊤ :=
            ne_top_of_le_ne_top (ENat.natCast_ne_top (k + 1)) (by simpa using hle)
          obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
          have hle_m : (m : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := hm.symm ▸ (by simpa using hle)
          have hm1 : m ≤ k + 1 := Nat.cast_le.mp hle_m
          have hm2 : ¬ m ≤ k := fun h => hle' (hm ▸ Nat.cast_le.mpr h)
          have hm_eq : m = k + 1 := by omega
          rw [← hm, hm_eq]
        obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe heq
        have hpr_len : p.reverse.length = k + 1 := by simp [hp]
        cases hpr : p.reverse with
        | nil => simp [hpr] at hpr_len
        | @cons _ y _ hxy q =>
          refine ⟨y, (ih y).mpr ?_, hxy.symm⟩
          have hq_len : q.length = k := by
            simp only [hpr, Walk.length_cons] at hpr_len
            omega
          have hqrev : q.reverse.length = k := by simp [hq_len]
          exact (SimpleGraph.edist_le q.reverse).trans (by simp [hqrev])

private def sphere {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] [DecidableEq V]
    (v₀ : V) : ℕ → Finset V
  | 0 => {v₀}
  | k + 1 => ballFinset G v₀ (k + 1) \ ballFinset G v₀ k

private theorem mem_sphere_iff {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [DecidableEq V] (v₀ x : V) (k : ℕ) :
    x ∈ sphere G v₀ k ↔ G.edist v₀ x = (k : ℕ∞) := by
  cases k with
  | zero =>
    simp only [sphere, Finset.mem_singleton, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff]
    exact eq_comm
  | succ k =>
    simp only [sphere, Finset.mem_sdiff, mem_ballFinset_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have hne : G.edist v₀ x ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top (k + 1)) (by simpa using h1)
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
      have h1_m : (m : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := hm.symm ▸ (by simpa using h1)
      have hm1 : m ≤ k + 1 := Nat.cast_le.mp h1_m
      have hm2 : ¬ m ≤ k := fun h => h2 (hm ▸ Nat.cast_le.mpr h)
      have hm_eq : m = k + 1 := by omega
      rw [← hm, hm_eq]
    · intro heq
      refine ⟨heq.le, ?_⟩
      rw [heq]
      intro h
      have : k + 1 ≤ k := Nat.cast_le.mp h
      omega

private theorem sphere_subset_ballFinset {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [DecidableEq V] (v₀ : V) {k m : ℕ} (hkm : k ≤ m) :
    sphere G v₀ k ⊆ ballFinset G v₀ m := by
  intro x hx
  rw [mem_sphere_iff] at hx
  rw [mem_ballFinset_iff, hx]
  exact Nat.cast_le.mpr hkm

private theorem sphere_disjoint {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [DecidableEq V] (v₀ : V) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (sphere G v₀ i) (sphere G v₀ j) := by
  rw [Finset.disjoint_left]
  intro x hi hj
  rw [mem_sphere_iff] at hi hj
  rw [hi] at hj
  exact hij (Nat.cast_injective hj)

private theorem ballFinset_eq_biUnion_sphere {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [DecidableEq V] (v₀ : V) (m : ℕ) :
    ballFinset G v₀ m = (Finset.range (m + 1)).biUnion (sphere G v₀) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_ballFinset_iff, mem_sphere_iff]
  constructor
  · intro h
    have hne : G.edist v₀ x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m) h
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
    refine ⟨k, ?_, hk.symm⟩
    have : (k : ℕ∞) ≤ m := hk.symm ▸ h
    have : k ≤ m := Nat.cast_le.mp this
    omega
  · rintro ⟨k, hk1, hk2⟩
    rw [hk2]
    exact Nat.cast_le.mpr (by omega)

private theorem adj_sphere_cases {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [DecidableEq V] (v₀ : V) {k : ℕ} {u v : V} (hu : u ∈ sphere G v₀ k) (hadj : G.Adj u v) :
    (1 ≤ k ∧ v ∈ sphere G v₀ (k - 1)) ∨ v ∈ sphere G v₀ k ∨ v ∈ sphere G v₀ (k + 1) := by
  rw [mem_sphere_iff] at hu
  have hduv : G.edist v₀ v ≤ (k + 1 : ℕ) := by
    have h1 : G.edist v₀ u = (k : ℕ∞) := hu
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe h1
    have hle := SimpleGraph.edist_le (p.append (.cons hadj .nil))
    simp only [Walk.length_append, Walk.length_cons, Walk.length_nil, hp] at hle
    exact_mod_cast hle
  have hdv_ne : G.edist v₀ v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top (k + 1)) hduv
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hdv_ne
  have hm_le : m ≤ k + 1 := Nat.cast_le.mp (hm ▸ hduv)
  have hku : k ≤ m + 1 := by
    obtain ⟨q, hq⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hm.symm
    have hle := SimpleGraph.edist_le (q.append (.cons hadj.symm .nil))
    simp only [Walk.length_append, Walk.length_cons, Walk.length_nil, hq, hu] at hle
    exact Nat.cast_le.mp hle
  by_cases hm1 : m + 1 = k
  · left
    refine ⟨by omega, ?_⟩
    rw [mem_sphere_iff, ← hm]
    congr 1; omega
  · by_cases hm0 : m = k
    · right; left
      rw [mem_sphere_iff, ← hm, hm0]
    · right; right
      have hm_eq : m = k + 1 := by omega
      rw [mem_sphere_iff, ← hm, hm_eq]

private theorem isCycle_cons_of_isPath {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hvu : G.Adj v u) (he : s(v, u) ∉ p.edges) :
    (Walk.cons hvu p).IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨?_, by simp, ?_⟩
  · rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons]
    exact ⟨he, hp.isTrail.edges_nodup⟩
  · simpa [Walk.support_cons] using hp.support_nodup

private theorem edge_not_mem_append_of_not_mem_support {V : Type*} (G : SimpleGraph V)
    {u v a b : V} (p₁ : G.Walk a u) (p₂ : G.Walk a b)
    (hv : v ∉ p₁.support) (hu : u ∉ p₂.support) :
    s(v, u) ∉ (p₁.reverse.append p₂).edges := by
  intro hmem
  rw [Walk.edges_append, List.mem_append] at hmem
  rcases hmem with h1 | h2
  · rw [Walk.edges_reverse, List.mem_reverse] at h1
    exact hv (Walk.fst_mem_support_of_mem_edges p₁ h1)
  · exact hu (Walk.snd_mem_support_of_mem_edges p₂ h2)

private theorem no_intra_edge {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] [DecidableEq V]
    {r k : ℕ} (hkr : k ≤ r)
    (hacyc : ∀ v : V, ∀ w : G.Walk v v, w.IsCycle → 2 * r + 1 < w.length)
    (v₀ u v : V) (hu : u ∈ sphere G v₀ k) (hv : v ∈ sphere G v₀ k) : ¬ G.Adj u v := by
  intro hadj
  have hne : u ≠ v := hadj.ne
  rw [mem_sphere_iff] at hu hv
  obtain ⟨pu, hpu⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hu
  obtain ⟨pv, hpv⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hv
  have hv_pu : v ∉ pu.support := by
    intro hmem
    have h1 := SimpleGraph.edist_le (pu.takeUntil v hmem)
    have h2 : (pu.takeUntil v hmem).length ≤ pu.length := Walk.length_takeUntil_le_length _ _
    have hlt : (pu.takeUntil v hmem).length < pu.length := by
      have hne_end : v ≠ u := hne.symm
      by_contra hge
      have heq : (pu.takeUntil v hmem).length = pu.length := le_antisymm h2 (not_lt.mp hge)
      have hdrop : (pu.dropUntil v hmem).length = 0 := by
        have hsum := congrArg Walk.length (Walk.take_spec pu hmem)
        simp only [Walk.length_append] at hsum
        omega
      have hvu_eq : v = u := by
        cases hd : pu.dropUntil v hmem with
        | nil => rfl
        | cons _ _ => simp [hd] at hdrop
      exact hne_end hvu_eq
    have h3 : (pu.takeUntil v hmem).length < k := hpu ▸ hlt
    have h4 : (k : ℕ∞) ≤ ((pu.takeUntil v hmem).length : ℕ∞) := hv ▸ h1
    have h5 : k ≤ (pu.takeUntil v hmem).length := Nat.cast_le.mp h4
    omega
  have hu_pv : u ∉ pv.support := by
    intro hmem
    have h1 := SimpleGraph.edist_le (pv.takeUntil u hmem)
    have h2 : (pv.takeUntil u hmem).length ≤ pv.length := Walk.length_takeUntil_le_length _ _
    have hlt : (pv.takeUntil u hmem).length < pv.length := by
      by_contra hge
      have heq : (pv.takeUntil u hmem).length = pv.length := le_antisymm h2 (not_lt.mp hge)
      have hdrop : (pv.dropUntil u hmem).length = 0 := by
        have hsum := congrArg Walk.length (Walk.take_spec pv hmem)
        simp only [Walk.length_append] at hsum
        omega
      have huv_eq : u = v := by
        cases hd : pv.dropUntil u hmem with
        | nil => rfl
        | cons _ _ => simp [hd] at hdrop
      exact hne huv_eq
    have h3 : (pv.takeUntil u hmem).length < k := hpv ▸ hlt
    have h4 : (k : ℕ∞) ≤ ((pv.takeUntil u hmem).length : ℕ∞) := hu ▸ h1
    have h5 : k ≤ (pv.takeUntil u hmem).length := Nat.cast_le.mp h4
    omega
  let p := (pu.reverse.append pv).bypass
  have hp_path : p.IsPath := Walk.bypass_isPath _
  have he : s(v, u) ∉ p.edges := by
    intro hmem
    exact edge_not_mem_append_of_not_mem_support G pu pv hv_pu hu_pv (Walk.edges_bypass_subset_edges _ hmem)
  have hcyc : (Walk.cons hadj.symm p).IsCycle := isCycle_cons_of_isPath G p hp_path hadj.symm he
  have hlen := hacyc v (Walk.cons hadj.symm p) hcyc
  have hp_len : p.length ≤ 2 * k := by
    calc
      p.length ≤ (pu.reverse.append pv).length := Walk.length_bypass_le_length _
      _ = pu.length + pv.length := by simp
      _ = 2 * k := by rw [hpu, hpv]; ring
  simp only [Walk.length_cons] at hlen
  omega

private theorem unique_parent {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] [DecidableEq V]
    {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r)
    (hacyc : ∀ v : V, ∀ w : G.Walk v v, w.IsCycle → 2 * r + 1 < w.length)
    (v₀ v u₁ u₂ : V) (hv : v ∈ sphere G v₀ k)
    (hu₁ : u₁ ∈ ballFinset G v₀ (k - 1)) (hu₂ : u₂ ∈ ballFinset G v₀ (k - 1))
    (h₁ : G.Adj v u₁) (h₂ : G.Adj v u₂) : u₁ = u₂ := by
  by_contra hne
  rw [mem_sphere_iff] at hv
  rw [mem_ballFinset_iff] at hu₁ hu₂
  obtain ⟨p₁, hp₁⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hu₁)
  obtain ⟨p₂, hp₂⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hu₂)
  have hp₁_len : p₁.length ≤ k - 1 := Nat.cast_le.mp (hp₁ ▸ hu₁)
  have hp₂_len : p₂.length ≤ k - 1 := Nat.cast_le.mp (hp₂ ▸ hu₂)
  have hv_p₁ : v ∉ p₁.support := by
    intro hmem
    have h1 := SimpleGraph.edist_le (p₁.takeUntil v hmem)
    have h2 : (p₁.takeUntil v hmem).length ≤ p₁.length := Walk.length_takeUntil_le_length _ _
    have h3 : k ≤ (p₁.takeUntil v hmem).length := Nat.cast_le.mp (hv ▸ h1)
    omega
  have hv_p₂ : v ∉ p₂.support := by
    intro hmem
    have h1 := SimpleGraph.edist_le (p₂.takeUntil v hmem)
    have h2 : (p₂.takeUntil v hmem).length ≤ p₂.length := Walk.length_takeUntil_le_length _ _
    have h3 : k ≤ (p₂.takeUntil v hmem).length := Nat.cast_le.mp (hv ▸ h1)
    omega
  let p := (p₁.reverse.append p₂).bypass
  have hp_path : p.IsPath := Walk.bypass_isPath _
  have hv_p : v ∉ p.support := by
    intro hmem
    have hmem' := Walk.support_bypass_subset_support _ hmem
    rw [Walk.support_append, List.mem_append] at hmem'
    rcases hmem' with h | h
    · rw [Walk.support_reverse, List.mem_reverse] at h
      exact hv_p₁ h
    · exact hv_p₂ (List.mem_of_mem_tail h)
  let w : G.Walk v v := Walk.cons h₁ (p.concat h₂.symm)
  have he₁ : s(v, u₁) ∉ (p.concat h₂.symm).edges := by
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact hv_p (Walk.fst_mem_support_of_mem_edges p h)
    · have : u₁ = u₂ := by
        have := Sym2.eq_iff.mp h
        rcases this with ⟨_, huv⟩ | ⟨_, heq⟩
        · exact absurd huv.symm h₁.ne
        · exact heq
      exact hne this
  have he₂ : s(u₂, v) ∉ p.edges := fun h => hv_p (Walk.snd_mem_support_of_mem_edges p h)
  have hcyc : w.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, by simp [w], ?_⟩
    · rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons]
      refine ⟨he₁, ?_⟩
      rw [Walk.edges_concat, List.concat_eq_append, List.nodup_append]
      exact ⟨hp_path.isTrail.edges_nodup, List.nodup_singleton _,
        fun a ha b hb hab => by simp only [List.mem_singleton] at hb; subst hb; subst hab; exact he₂ ha⟩
    · simp only [w, Walk.support_cons, List.tail_cons, Walk.support_concat, List.nodup_append]
      exact ⟨hp_path.support_nodup, List.nodup_singleton _,
        fun a ha b hb hab => by simp only [List.mem_singleton] at hb; subst hb; subst hab; exact hv_p ha⟩
  have hlen := hacyc v w hcyc
  have hw_len : w.length ≤ 2 * k := by
    have hp_len : p.length ≤ 2 * (k - 1) := by
      calc
        p.length ≤ (p₁.reverse.append p₂).length := Walk.length_bypass_le_length _
        _ = p₁.length + p₂.length := by simp
        _ ≤ (k - 1) + (k - 1) := add_le_add hp₁_len hp₂_len
        _ = 2 * (k - 1) := by ring
    simp only [w, Walk.length_cons, Walk.length_concat]
    omega
  omega

private theorem exists_parent {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) (v₀ v : V) (hv : v ∈ sphere G v₀ k) :
    ∃ u ∈ sphere G v₀ (k - 1), G.Adj u v := by
  have hmem : v ∈ ballFinset G v₀ k \ ballFinset G v₀ (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact hv
  rw [Finset.mem_sdiff] at hmem
  rcases hmem with ⟨h1, h2⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [ballFinset, Finset.mem_union, Finset.mem_biUnion, SimpleGraph.mem_neighborFinset] at h1
  rcases h1 with h1 | ⟨u, hu, huv⟩
  · exact absurd h1 h2
  · refine ⟨u, ?_, huv⟩
    have huv_cases := adj_sphere_cases G v₀ hv huv.symm
    rcases huv_cases with ⟨_, h⟩ | h | h
    · simpa using h
    · rw [mem_sphere_iff] at h
      rw [mem_ballFinset_iff, h] at hu
      have : m + 1 ≤ m := Nat.cast_le.mp hu
      omega
    · rw [mem_sphere_iff] at h
      rw [mem_ballFinset_iff, h] at hu
      have : m + 1 + 1 ≤ m := Nat.cast_le.mp hu
      omega

private theorem children_card {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] [DecidableEq V]
    {d r k : ℕ} (hreg : ∀ v : V, (G.neighborFinset v).card = d)
    (hkr : k < r)
    (hacyc : ∀ v : V, ∀ w : G.Walk v v, w.IsCycle → 2 * r + 1 < w.length)
    (v₀ u : V) (hu : u ∈ sphere G v₀ k) :
    ((G.neighborFinset u).filter (· ∈ sphere G v₀ (k + 1))).card = if k = 0 then d else d - 1 := by
  split_ifs with hk0
  · subst hk0
    have hu0 : u = v₀ := by simpa [sphere] using hu
    subst u
    have hsub : G.neighborFinset v₀ ⊆ sphere G v₀ 1 := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases adj_sphere_cases G v₀ hu hv with ⟨h0, _⟩ | h | h
      · omega
      · have hv0 : v = v₀ := by simpa [sphere] using h
        exact absurd hv0.symm hv.ne
      · exact h
    rw [Finset.filter_true_of_mem (fun v hv => hsub hv), hreg v₀]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    obtain ⟨p, hp_sp, hp_adj⟩ := exists_parent G hk1 v₀ u hu
    have hp_ball : p ∈ ballFinset G v₀ (k - 1) := sphere_subset_ballFinset G v₀ le_rfl hp_sp
    have hfilter : (G.neighborFinset u).filter (· ∈ sphere G v₀ (k + 1)) =
        G.neighborFinset u \ {p} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨huv, hv_sp⟩
        refine ⟨huv, ?_⟩
        intro rfl
        have hdisj := sphere_disjoint G v₀ (show k - 1 ≠ k + 1 by omega)
        exact Finset.disjoint_left.mp hdisj hp_sp hv_sp
      · rintro ⟨huv, hvp⟩
        refine ⟨huv, ?_⟩
        rcases adj_sphere_cases G v₀ hu huv with ⟨_, hv_sp⟩ | hv_sp | hv_sp
        · have hv_ball : v ∈ ballFinset G v₀ (k - 1) := sphere_subset_ballFinset G v₀ le_rfl hv_sp
          have heq := unique_parent G hk1 (by omega) hacyc v₀ u v p hu hv_ball hp_ball huv hp_adj.symm
          exact absurd heq hvp
        · exact absurd huv (no_intra_edge G (by omega) hacyc v₀ u v hu hv_sp)
        · exact hv_sp
    rw [hfilter, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
      ((G.mem_neighborFinset u p).mpr hp_adj.symm)), Finset.card_singleton, hreg u]

private theorem sphere_succ_eq_biUnion {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [DecidableEq V] {r k : ℕ} (_hkr : k < r)
    (_hacyc : ∀ v : V, ∀ w : G.Walk v v, w.IsCycle → 2 * r + 1 < w.length)
    (v₀ : V) :
    sphere G v₀ (k + 1) = (sphere G v₀ k).biUnion
      (fun u => (G.neighborFinset u).filter (· ∈ sphere G v₀ (k + 1))) := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  constructor
  · intro hv
    obtain ⟨u, hu, huv⟩ := exists_parent G (by omega) v₀ v hv
    exact ⟨u, hu, huv, hv⟩
  · rintro ⟨_, _, _, hv⟩
    exact hv

private theorem sphere_children_pairwiseDisjoint {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [DecidableEq V] {r k : ℕ} (hkr : k < r)
    (hacyc : ∀ v : V, ∀ w : G.Walk v v, w.IsCycle → 2 * r + 1 < w.length)
    (v₀ : V) :
    (sphere G v₀ k : Set V).PairwiseDisjoint
      (fun u => (G.neighborFinset u).filter (· ∈ sphere G v₀ (k + 1))) := by
  intro u₁ hu₁ u₂ hu₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hv₁ hv₂
  have hb₁ : u₁ ∈ ballFinset G v₀ k := sphere_subset_ballFinset G v₀ le_rfl hu₁
  have hb₂ : u₂ ∈ ballFinset G v₀ k := sphere_subset_ballFinset G v₀ le_rfl hu₂
  exact hne (unique_parent G (by omega) (by omega) hacyc v₀ v u₁ u₂ hv₁.2 hb₁ hb₂ hv₁.1.symm hv₂.1.symm)

private theorem sphere_card {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] [DecidableEq V]
    {d r k : ℕ} (hreg : ∀ v : V, (G.neighborFinset v).card = d)
    (hk : k < r)
    (hacyc : ∀ v : V, ∀ w : G.Walk v v, w.IsCycle → 2 * r + 1 < w.length)
    (v₀ : V) :
    (sphere G v₀ (k + 1)).card = d * (d - 1) ^ k := by
  induction k with
  | zero =>
    rw [sphere_succ_eq_biUnion G hk hacyc v₀]
    have h0 : sphere G v₀ 0 = {v₀} := rfl
    rw [h0, Finset.singleton_biUnion]
    have hc := children_card G hreg hk hacyc v₀ v₀ (by simp [sphere])
    simpa using hc
  | succ k ih =>
    rw [sphere_succ_eq_biUnion G hk hacyc v₀,
      Finset.card_biUnion (sphere_children_pairwiseDisjoint G hk hacyc v₀)]
    have hc : ∀ u ∈ sphere G v₀ (k + 1),
        ((G.neighborFinset u).filter (· ∈ sphere G v₀ (k + 2))).card = d - 1 := by
      intro u hu
      have := children_card G hreg hk hacyc v₀ u hu
      simpa using this
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, ih (by omega)]
    ring

private theorem ballFinset_card {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] [DecidableEq V]
    {d r : ℕ} (hreg : ∀ v : V, (G.neighborFinset v).card = d)
    (hacyc : ∀ v : V, ∀ w : G.Walk v v, w.IsCycle → 2 * r + 1 < w.length)
    (v₀ : V) :
    (ballFinset G v₀ r).card = 1 + d * ∑ i ∈ Finset.range r, (d - 1) ^ i := by
  rw [ballFinset_eq_biUnion_sphere, Finset.card_biUnion (fun i _ j _ hij => sphere_disjoint G v₀ hij)]
  rw [Finset.sum_range_succ']
  have h0 : (sphere G v₀ 0).card = 1 := by simp [sphere]
  have hs : ∑ x ∈ Finset.range r, (sphere G v₀ (x + 1)).card =
      ∑ x ∈ Finset.range r, d * (d - 1) ^ x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    exact sphere_card G hreg hx hacyc v₀
  rw [h0, hs, ← Finset.mul_sum]
  ring

private def branchRec {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] [DecidableEq V]
    (v₀ u₁ : V) : ℕ → Finset V
  | 0 => {u₁}
  | m + 1 => (branchRec G v₀ u₁ m).biUnion
      (fun u => (G.neighborFinset u).filter (· ∈ sphere G v₀ (m + 2)))

private theorem branchRec_subset_sphere {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [DecidableEq V] (v₀ u₁ : V) (hu₁ : u₁ ∈ sphere G v₀ 1) (m : ℕ) :
    branchRec G v₀ u₁ m ⊆ sphere G v₀ (m + 1) := by
  induction m with
  | zero => simpa [branchRec] using hu₁
  | succ m _ =>
    intro x hx
    simp only [branchRec, Finset.mem_biUnion, Finset.mem_filter] at hx
    rcases hx with ⟨_, _, _, hx⟩
    exact hx

private theorem branchRec_card {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] [DecidableEq V]
    {d r m : ℕ} (hreg : ∀ v : V, (G.neighborFinset v).card = d) (hmr : m < r)
    (hacyc : ∀ v : V, ∀ w : G.Walk v v, w.IsCycle → 2 * r + 1 < w.length)
    (v₀ u₁ : V) (hu₁ : u₁ ∈ sphere G v₀ 1) :
    (branchRec G v₀ u₁ m).card = (d - 1) ^ m := by
  induction m with
  | zero => simp [branchRec]
  | succ m ih =>
    rw [branchRec, Finset.card_biUnion]
    · have hc : ∀ u ∈ branchRec G v₀ u₁ m,
          ((G.neighborFinset u).filter (· ∈ sphere G v₀ (m + 2))).card = d - 1 := by
        intro u hu
        have hus := branchRec_subset_sphere G v₀ u₁ hu₁ m hu
        have := children_card G hreg hmr hacyc v₀ u hus
        simpa using this
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, ih (by omega), pow_succ]
    · intro x₁ hx₁ x₂ hx₂ hne
      exact sphere_children_pairwiseDisjoint G hmr hacyc v₀
        (branchRec_subset_sphere G v₀ u₁ hu₁ m hx₁)
        (branchRec_subset_sphere G v₀ u₁ hu₁ m hx₂) hne

private theorem locally_tree_cheeger (d r : ℕ) (hd : 3 ≤ d) (hr : 1 ≤ r)
    (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite]
    (hreg : ∀ v : V, (G.neighborFinset v).card = d)
    (hacyc : ∀ v : V, ∀ w : G.Walk v v, w.IsCycle → 2 * r + 1 < w.length)
    (v₀ : V) :
    ∃ hfin : (ball G v₀ r).Finite,
      letI : Fintype ↑(ball G v₀ r) := hfin.fintype
      Fintype.card ↑(ball G v₀ r) = 1 + d * ∑ i ∈ Finset.range r, (d - 1) ^ i ∧
      cheegerConstant (G.induce (ball G v₀ r)) ≤
        ((d : ℝ) - 2) / (((d : ℝ) - 1) ^ r - 1) := by
  have hball_eq : ball G v₀ r = (ballFinset G v₀ r : Set V) := by
    ext x; simp [ball, mem_ballFinset_iff]
  have hfin : (ball G v₀ r).Finite := hball_eq ▸ (ballFinset G v₀ r).finite_toSet
  let hfin_inst : Fintype ↑(ball G v₀ r) := hfin.fintype
  have hcard_ball : Fintype.card ↑(ball G v₀ r) =
      1 + d * ∑ i ∈ Finset.range r, (d - 1) ^ i := by
    have hcard_eq : Fintype.card ↑(ball G v₀ r) = (ballFinset G v₀ r).card := by
      have : (ballFinset G v₀ r).card = Set.ncard (ball G v₀ r) := by
        rw [hball_eq, Set.ncard_coe_finset]
      rw [this, Set.ncard_eq_toFinset_card _ hfin, Set.Finite.toFinset]
      simp
    rw [hcard_eq, ballFinset_card G hreg hacyc v₀]
  refine ⟨hfin, hcard_ball, ?_⟩
  have hne_nb : (G.neighborFinset v₀).Nonempty := by
    rw [← Finset.card_pos, hreg v₀]; omega
  obtain ⟨u₁, hu₁_nb⟩ := hne_nb
  have hu₁_sp : u₁ ∈ sphere G v₀ 1 := by
    have hc : (G.neighborFinset v₀).filter (· ∈ sphere G v₀ 1) = G.neighborFinset v₀ := by
      have hcard_eq := children_card G hreg hr hacyc v₀ v₀ (by simp [sphere])
      simp only [↓reduceIte, ← hreg v₀] at hcard_eq
      exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard_eq.ge
    rw [← hc] at hu₁_nb
    exact (Finset.mem_filter.mp hu₁_nb).2
  let S_raw : Finset V := (Finset.range r).biUnion (branchRec G v₀ u₁)
  have hS_sub : S_raw ⊆ ballFinset G v₀ r := by
    intro x hx
    simp only [S_raw, Finset.mem_biUnion, Finset.mem_range] at hx
    rcases hx with ⟨m, hmr, hxm⟩
    exact sphere_subset_ballFinset G v₀ (by omega) (branchRec_subset_sphere G v₀ u₁ hu₁_sp m hxm)
  have hS_ball : ∀ x ∈ S_raw, x ∈ ball G v₀ r := fun x hx => by
    rw [hball_eq]; exact hS_sub hx
  have hS_card : S_raw.card = ∑ i ∈ Finset.range r, (d - 1) ^ i := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mem_range] at hm
      exact branchRec_card G hreg hm hacyc v₀ u₁ hu₁_sp
    · intro i _ j _ hij
      exact (sphere_disjoint G v₀ (by omega : i + 1 ≠ j + 1)).mono
        (branchRec_subset_sphere G v₀ u₁ hu₁_sp i)
        (branchRec_subset_sphere G v₀ u₁ hu₁_sp j)
  let S : Finset ↑(ball G v₀ r) := Finset.univ.filter (fun x => x.1 ∈ S_raw)
  have hS_card' : S.card = S_raw.card := by
    refine Finset.card_bij (fun x _ => x.1) (fun x hx => by simpa [S] using hx)
      (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ⟨⟨y, hS_ball y hy⟩, by simpa [S] using hy, rfl⟩)
  have hS_ne : S.Nonempty := by
    rw [← Finset.card_pos, hS_card', hS_card]
    have h0 : 0 ∈ Finset.range r := Finset.mem_range.mpr hr
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, h0, by simp⟩
  have hS_half : 2 * S.card ≤ Fintype.card ↑(ball G v₀ r) := by
    rw [hS_card', hcard_ball, hS_card]
    have : 2 * ∑ i ∈ Finset.range r, (d - 1) ^ i ≤ d * ∑ i ∈ Finset.range r, (d - 1) ^ i :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hv₀_ball : v₀ ∈ ball G v₀ r := by
    rw [hball_eq]; exact sphere_subset_ballFinset G v₀ (Nat.zero_le _) (by simp [sphere])
  have hu₁_ball : u₁ ∈ ball G v₀ r := hS_ball u₁ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr hr, by simp [branchRec]⟩)
  have hbd_eq : edgeBoundaryFinset (G.induce (ball G v₀ r)) S =
      {(⟨u₁, hu₁_ball⟩, ⟨v₀, hv₀_ball⟩)} := by
    ext e
    simp only [edgeBoundaryFinset, Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, hxS, y, ⟨hy_nb, hyS⟩, rfl⟩
      have hx_raw : x.1 ∈ S_raw := by simpa [S] using hxS
      have hy_not_raw : y.1 ∉ S_raw := fun hy => hyS (by simpa [S] using hy)
      have hadj : G.Adj x.1 y.1 := (SimpleGraph.mem_neighborFinset _ x y).mp hy_nb
      simp only [S_raw, Finset.mem_biUnion, Finset.mem_range] at hx_raw
      rcases hx_raw with ⟨m, hmr, hxm⟩
      have hx_sp : x.1 ∈ sphere G v₀ (m + 1) := branchRec_subset_sphere G v₀ u₁ hu₁_sp m hxm
      rcases adj_sphere_cases G v₀ hx_sp hadj with ⟨_, hy_sp⟩ | hy_sp | hy_sp
      · by_cases hm0 : m = 0
        · subst hm0
          have hxu : x.1 = u₁ := by simpa [branchRec] using hxm
          have hyv : y.1 = v₀ := by simpa [sphere] using hy_sp
          exact Prod.ext (Subtype.ext hxu) (Subtype.ext hyv)
        · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
          have hm_sub : m - 1 + 1 = m := by omega
          have hxm' : x.1 ∈ branchRec G v₀ u₁ (m - 1 + 1) := by simpa [hm_sub] using hxm
          simp only [branchRec, Finset.mem_biUnion, Finset.mem_filter,
            SimpleGraph.mem_neighborFinset] at hxm'
          rcases hxm' with ⟨p, hp_rec, hpx, _⟩
          have hp_sp : p ∈ sphere G v₀ m := by
            simpa [hm_sub] using branchRec_subset_sphere G v₀ u₁ hu₁_sp (m - 1) hp_rec
          have hp_ball : p ∈ ballFinset G v₀ m := sphere_subset_ballFinset G v₀ le_rfl hp_sp
          have hy_ball : y.1 ∈ ballFinset G v₀ m := sphere_subset_ballFinset G v₀ le_rfl (by simpa using hy_sp)
          have hyp_eq : y.1 = p := unique_parent G (by omega) (by omega) hacyc v₀ x.1 y.1 p
            hx_sp hy_ball hp_ball hadj hpx.symm
          exfalso
          apply hy_not_raw
          rw [hyp_eq]
          exact Finset.mem_biUnion.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), hp_rec⟩
      · exact absurd hadj (no_intra_edge G (by omega) hacyc v₀ x.1 y.1 hx_sp hy_sp)
      · by_cases hmr1 : m + 1 = r
        · have hy_ball : y.1 ∈ ballFinset G v₀ r :=
            (mem_ballFinset_iff G v₀ y.1 r).mpr (by simpa [ball] using y.2)
          rw [mem_ballFinset_iff] at hy_ball
          rw [mem_sphere_iff] at hy_sp
          rw [hy_sp] at hy_ball
          have : m + 2 ≤ r := Nat.cast_le.mp hy_ball
          omega
        · exfalso
          apply hy_not_raw
          refine Finset.mem_biUnion.mpr ⟨m + 1, Finset.mem_range.mpr (by omega), ?_⟩
          rw [branchRec]
          exact Finset.mem_biUnion.mpr ⟨x.1, hxm, Finset.mem_filter.mpr
            ⟨(G.mem_neighborFinset _ _).mpr hadj, hy_sp⟩⟩
    · intro he
      subst he
      refine ⟨⟨u₁, hu₁_ball⟩, ?_, ⟨v₀, hv₀_ball⟩, ⟨?_, ?_⟩, rfl⟩
      · have hu₁_raw : u₁ ∈ S_raw :=
          Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr hr, by simp [branchRec]⟩
        simpa [S] using hu₁_raw
      · rw [SimpleGraph.mem_neighborFinset]
        exact ((G.mem_neighborFinset v₀ u₁).mp hu₁_nb).symm
      · intro hv₀S
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
          S_raw, Finset.mem_biUnion, Finset.mem_range] at hv₀S
        rcases hv₀S with ⟨m, _, hm⟩
        have h0 := branchRec_subset_sphere G v₀ u₁ hu₁_sp m hm
        exact Finset.disjoint_left.mp (sphere_disjoint G v₀ (by omega : 0 ≠ m + 1)) (by simp [sphere]) h0
  have hbd_card : (edgeBoundaryFinset (G.induce (ball G v₀ r)) S).card = 1 := by
    rw [hbd_eq, Finset.card_singleton]
  have hcheeger_le : cheegerConstant (G.induce (ball G v₀ r)) ≤
      ((edgeBoundaryFinset (G.induce (ball G v₀ r)) S).card : ℝ) / (S.card : ℝ) := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro q ⟨T, hTne, _, rfl⟩
      positivity
    · exact ⟨S, hS_ne, hS_half, rfl⟩
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr hS_ne)
  have hgeom : ((d : ℝ) - 2) * (S.card : ℝ) = ((d : ℝ) - 1) ^ r - 1 := by
    rw [hS_card', hS_card]
    push_cast
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    simp only [hd1]
    have : ∀ m : ℕ, (((d : ℝ) - 1) - 1) * ∑ i ∈ Finset.range m, ((d : ℝ) - 1) ^ i =
        ((d : ℝ) - 1) ^ m - 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, mul_add, ihm, pow_succ]
        ring
    calc
      ((d : ℝ) - 2) * ∑ i ∈ Finset.range r, ((d : ℝ) - 1) ^ i
          = (((d : ℝ) - 1) - 1) * ∑ i ∈ Finset.range r, ((d : ℝ) - 1) ^ i := by ring
      _ = ((d : ℝ) - 1) ^ r - 1 := this r
  have hden_pos : (0 : ℝ) < ((d : ℝ) - 1) ^ r - 1 := by
    have hd1 : (2 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hpow : (2 : ℝ) ^ r ≤ ((d : ℝ) - 1) ^ r := by
      gcongr
    have h2r : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by simp
      _ ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
    linarith
  have hratio : ((edgeBoundaryFinset (G.induce (ball G v₀ r)) S).card : ℝ) / (S.card : ℝ) =
      ((d : ℝ) - 2) / (((d : ℝ) - 1) ^ r - 1) := by
    rw [hbd_card]
    push_cast
    rw [div_eq_div_iff hS_pos.ne' hden_pos.ne']
    linarith [hgeom]
  exact hcheeger_le.trans_eq hratio

/-! ## Part 2: The d-regular infinite tree `T_d` -/

private abbrev TreeWord (d : ℕ) : Type :=
  { l : List (Fin d) // l.IsChain (· ≠ ·) }

private def altWord (d : ℕ) (hd : 3 ≤ d) : ℕ → List (Fin d)
  | 0 => []
  | n + 1 => (if n % 2 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩) :: altWord d hd n

private theorem altWord_length (d : ℕ) (hd : 3 ≤ d) (n : ℕ) : (altWord d hd n).length = n := by
  induction n with
  | zero => simp [altWord]
  | succ n ih => simp [altWord, ih]

private theorem altWord_chain (d : ℕ) (hd : 3 ≤ d) (n : ℕ) :
    (altWord d hd n).IsChain (· ≠ ·) := by
  induction n with
  | zero => simp [altWord]
  | succ n ih =>
    cases n with
    | zero => simp [altWord]
    | succ n =>
      simp only [altWord]
      rw [List.isChain_cons_cons]
      refine ⟨?_, ih⟩
      have hmod : (n + 1) % 2 ≠ n % 2 := by omega
      split_ifs with h1 h2
      · omega
      · simp [Fin.ext_iff]
      · simp [Fin.ext_iff]
      · omega

private theorem infinite_treeWord (d : ℕ) (hd : 3 ≤ d) : Infinite (TreeWord d) := by
  refine Infinite.of_injective (fun n => ⟨altWord d hd n, altWord_chain d hd n⟩) ?_
  intro m n h
  have := congrArg (fun w : TreeWord d => w.1.length) h
  simpa [altWord_length] using this

private def treeGraph (d : ℕ) : SimpleGraph (TreeWord d) where
  Adj u v := (∃ a : Fin d, v.1 = a :: u.1) ∨ (∃ a : Fin d, u.1 = a :: v.1)
  symm := ⟨fun _ _ h => Or.elim h Or.inr Or.inl⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
    · have := congrArg List.length ha; simp at this
    · have := congrArg List.length ha; simp at this⟩

private instance (d : ℕ) : DecidableRel (treeGraph d).Adj :=
  fun u v => decidable_of_iff
    ((u.1.length + 1 = v.1.length ∧ v.1.tail = u.1) ∨
      (v.1.length + 1 = u.1.length ∧ u.1.tail = v.1))
    (by
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · cases hv : v.1 with
          | nil => simp [hv] at h1
          | cons a tl =>
            left; refine ⟨a, ?_⟩
            simp only [hv, List.tail_cons] at h2
            rw [hv, h2]
        · cases hu : u.1 with
          | nil => simp [hu] at h1
          | cons a tl =>
            right; refine ⟨a, ?_⟩
            simp only [hu, List.tail_cons] at h2
            rw [hu, h2]
      · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
        · left; simp [ha]
        · right; simp [ha])

private def treeNbList {d : ℕ} : (l : List (Fin d)) → l.IsChain (· ≠ ·) → Finset (TreeWord d)
  | [], _ => Finset.univ.map
      ⟨fun a : Fin d => ⟨[a], List.isChain_singleton a⟩,
       fun _ _ hab => by simpa using congrArg (fun w : TreeWord d => w.1.head?) hab⟩
  | b :: rest, hl =>
      insert (⟨rest, hl.tail⟩ : TreeWord d)
        ((Finset.univ.filter (fun x : Fin d => x ≠ b)).attach.map
          ⟨fun a : { x : Fin d // x ∈ Finset.univ.filter (fun x : Fin d => x ≠ b) } =>
            ⟨a.1 :: b :: rest, by
              have hmem := a.2
              rw [Finset.mem_filter] at hmem
              exact List.isChain_cons_cons.mpr ⟨hmem.2, hl⟩⟩,
           fun a₁ a₂ ha => by
             have := congrArg (fun w : TreeWord d => w.1.head?) ha
             simp only [List.head?_cons, Option.some.injEq] at this
             exact Subtype.ext this⟩)

private def treeNbFinset {d : ℕ} (u : TreeWord d) : Finset (TreeWord d) :=
  treeNbList u.1 u.2

private theorem mem_treeNbFinset_iff {d : ℕ} (u v : TreeWord d) :
    v ∈ treeNbFinset u ↔ (treeGraph d).Adj u v := by
  rcases u with ⟨_ | ⟨b, rest⟩, hl⟩
  · simp only [treeNbFinset, treeNbList, Finset.mem_map, Finset.mem_univ, true_and, treeGraph]
    constructor
    · rintro ⟨a, rfl⟩
      left; exact ⟨a, rfl⟩
    · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
      · exact ⟨a, Subtype.ext ha.symm⟩
      · simp at ha
  · simp only [treeNbFinset, treeNbList, Finset.mem_insert, Finset.mem_map, Finset.mem_attach,
      true_and, Subtype.exists, Finset.mem_filter, Finset.mem_univ, treeGraph]
    constructor
    · rintro (rfl | ⟨a, _, rfl⟩)
      · right; exact ⟨b, rfl⟩
      · left; exact ⟨a, rfl⟩
    · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
      · right
        have hchain := v.2
        rw [ha, List.isChain_cons_cons] at hchain
        exact ⟨a, hchain.1, Subtype.ext ha.symm⟩
      · left
        have hrest : rest = v.1 := by
          have := congrArg List.tail ha
          simpa using this
        exact Subtype.ext hrest.symm

private instance (d : ℕ) : (treeGraph d).LocallyFinite :=
  fun u => Fintype.ofFinset (treeNbFinset u) (mem_treeNbFinset_iff u)

private theorem treeGraph_neighborFinset_eq {d : ℕ} (u : TreeWord d) :
    (treeGraph d).neighborFinset u = treeNbFinset u := by
  ext v; simp [SimpleGraph.mem_neighborFinset, mem_treeNbFinset_iff]

private theorem treeGraph_regular {d : ℕ} (hd : 1 ≤ d) (u : TreeWord d) :
    ((treeGraph d).neighborFinset u).card = d := by
  rw [treeGraph_neighborFinset_eq]
  rcases u with ⟨_ | ⟨b, rest⟩, hl⟩
  · simp [treeNbFinset, treeNbList]
  · simp only [treeNbFinset, treeNbList]
    have hnot : (⟨rest, hl.tail⟩ : TreeWord d) ∉
        ((Finset.univ.filter (fun x : Fin d => x ≠ b)).attach.map
          ⟨fun a : { x : Fin d // x ∈ Finset.univ.filter (fun x : Fin d => x ≠ b) } =>
            (⟨a.1 :: b :: rest, by
              have hmem := a.2
              rw [Finset.mem_filter] at hmem
              exact List.isChain_cons_cons.mpr ⟨hmem.2, hl⟩⟩ : TreeWord d),
           fun a₁ a₂ ha => by
             have := congrArg (fun w : TreeWord d => w.1.head?) ha
             simp only [List.head?_cons, Option.some.injEq] at this
             exact Subtype.ext this⟩) := by
      simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, not_exists]
      intro a ha_mem h
      have hlen := congrArg (fun w : TreeWord d => w.1.length) h
      change (a :: b :: rest).length = rest.length at hlen
      simp only [List.length_cons] at hlen
      omega
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map, Finset.card_attach]
    have hb : (Finset.univ.filter (fun x : Fin d => x ≠ b)).card = d - 1 := by
      have : Finset.univ.filter (fun x : Fin d => x ≠ b) = (Finset.univ : Finset (Fin d)) \ {b} := by
        ext x; simp
      rw [this, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_univ b))]
      simp
    rw [hb]
    omega

private def reduceWord {d : ℕ} : List (Fin d) → List (Fin d)
  | [] => []
  | a :: xs =>
    match reduceWord xs with
    | [] => [a]
    | b :: ys => if a = b then ys else a :: b :: ys

private theorem reduceWord_chain {d : ℕ} (l : List (Fin d)) :
    (reduceWord l).IsChain (· ≠ ·) := by
  induction l with
  | nil => simp [reduceWord]
  | cons a l ih =>
    simp only [reduceWord]
    cases hr : reduceWord l with
    | nil => simp
    | cons b ys =>
      dsimp only
      split_ifs with h
      · rw [hr] at ih
        exact ih.tail
      · rw [hr] at ih
        exact List.isChain_cons_cons.mpr ⟨h, ih⟩

private theorem reduceWord_eq_self {d : ℕ} {l : List (Fin d)} (hl : l.IsChain (· ≠ ·)) :
    reduceWord l = l := by
  induction l with
  | nil => simp [reduceWord]
  | cons a l ih =>
    cases l with
    | nil => simp [reduceWord]
    | cons b ys =>
      rw [List.isChain_cons_cons] at hl
      rw [reduceWord, ih hl.2]
      dsimp only
      simp [hl.1]

private theorem reduceWord_cons_cons {d : ℕ} (a : Fin d) (l : List (Fin d)) :
    reduceWord (a :: a :: l) = reduceWord l := by
  have hchain := reduceWord_chain l
  simp only [reduceWord]
  cases hr : reduceWord l with
  | nil => simp
  | cons b ys =>
    rw [hr] at hchain
    dsimp only
    split_ifs with h
    · subst h
      cases ys with
      | nil => simp
      | cons c zs =>
        rw [List.isChain_cons_cons] at hchain
        dsimp only
        simp [hchain.1]
    · dsimp only
      simp

private theorem reduceWord_cons_reduceWord {d : ℕ} (a : Fin d) (l : List (Fin d)) :
    reduceWord (a :: reduceWord l) = reduceWord (a :: l) := by
  simp only [reduceWord, reduceWord_eq_self (reduceWord_chain l)]

private theorem reduceWord_append_right {d : ℕ} (u v : List (Fin d)) :
    reduceWord (u ++ reduceWord v) = reduceWord (u ++ v) := by
  induction u with
  | nil => simp [reduceWord_eq_self (reduceWord_chain v)]
  | cons a u ih =>
    simp only [List.cons_append, reduceWord, ih]

private theorem reduceWord_append_left {d : ℕ} (u v : List (Fin d)) :
    reduceWord (reduceWord u ++ v) = reduceWord (u ++ v) := by
  induction u with
  | nil => simp [reduceWord]
  | cons a u ih =>
    simp only [List.cons_append, reduceWord]
    cases hr : reduceWord u with
    | nil =>
      have h1 : reduceWord (u ++ v) = reduceWord v := by
        rw [← ih, hr, List.nil_append]
      rw [List.singleton_append, reduceWord, ← h1]
    | cons b ys =>
      dsimp only
      split_ifs with hab
      · subst hab
        have h1 : reduceWord (a :: ys ++ v) = reduceWord (u ++ v) := by
          rw [← hr, ih]
        have h2 : reduceWord (a :: (u ++ v)) = reduceWord (a :: a :: ys ++ v) := by
          rw [← reduceWord_cons_reduceWord, ← h1, reduceWord_cons_reduceWord]; rfl
        change reduceWord (ys ++ v) = reduceWord (a :: (u ++ v))
        rw [h2, List.cons_append, List.cons_append, reduceWord_cons_cons]
      · change reduceWord (a :: b :: ys ++ v) = reduceWord (a :: (u ++ v))
        have h1 : reduceWord (b :: ys ++ v) = reduceWord (u ++ v) := by
          rw [← hr, ih]
        rw [List.cons_append, List.cons_append, ← reduceWord_cons_reduceWord,
          ← List.cons_append, h1, reduceWord_cons_reduceWord]

private theorem reduceWord_reverse_cancel {d : ℕ} (l : List (Fin d)) :
    reduceWord (l ++ l.reverse) = [] := by
  induction l with
  | nil => simp [reduceWord]
  | cons a l ih =>
    rw [List.cons_append, List.reverse_cons, ← List.append_assoc,
      ← reduceWord_cons_reduceWord, ← reduceWord_append_left (l ++ l.reverse) [a], ih]
    simp [reduceWord]

private def mulR {d : ℕ} (w u : TreeWord d) : TreeWord d :=
  ⟨reduceWord (u.1 ++ w.1), reduceWord_chain _⟩

private theorem mulR_mulR {d : ℕ} (w₁ w₂ u : TreeWord d) :
    mulR w₂ (mulR w₁ u) = mulR ⟨reduceWord (w₁.1 ++ w₂.1), reduceWord_chain _⟩ u := by
  apply Subtype.ext
  simp only [mulR]
  rw [reduceWord_append_left, reduceWord_append_right, List.append_assoc]

private theorem adj_iff_reduceWord_cons {d : ℕ} (u v : TreeWord d) :
    (treeGraph d).Adj u v ↔ ∃ a : Fin d, v.1 = reduceWord (a :: u.1) := by
  constructor
  · intro h
    dsimp only [treeGraph] at h
    rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
    · refine ⟨a, ?_⟩
      rw [ha, reduceWord_eq_self (ha ▸ v.2)]
    · refine ⟨a, ?_⟩
      rw [ha, reduceWord_cons_cons, reduceWord_eq_self v.2]
  · rintro ⟨a, ha⟩
    have hu : reduceWord u.1 = u.1 := reduceWord_eq_self u.2
    simp only [reduceWord, hu] at ha
    dsimp only [treeGraph]
    cases hu_eq : u.1 with
    | nil =>
      left; exact ⟨a, by simpa [hu_eq] using ha⟩
    | cons b ys =>
      rw [hu_eq] at ha
      dsimp only at ha
      split_ifs at ha with hab
      · subst hab; right; exact ⟨a, by simp [ha]⟩
      · left; exact ⟨a, by simp [ha]⟩

private theorem mulR_adj_mp {d : ℕ} (w u v : TreeWord d)
    (h : (treeGraph d).Adj u v) : (treeGraph d).Adj (mulR w u) (mulR w v) := by
  rw [adj_iff_reduceWord_cons] at h ⊢
  rcases h with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  simp only [mulR]
  rw [ha, reduceWord_append_left, List.cons_append]
  rw [← List.singleton_append, ← reduceWord_append_right [a] (u.1 ++ w.1), List.singleton_append]

private def revWord {d : ℕ} (w : TreeWord d) : TreeWord d :=
  ⟨reduceWord w.1.reverse, reduceWord_chain _⟩

private theorem mulR_revWord_cancel {d : ℕ} (w u : TreeWord d) :
    mulR (revWord w) (mulR w u) = u := by
  rw [mulR_mulR]
  apply Subtype.ext
  simp only [mulR, revWord]
  rw [reduceWord_append_right w.1, reduceWord_reverse_cancel]
  simp [reduceWord_eq_self u.2]

private theorem revWord_mulR_cancel {d : ℕ} (w u : TreeWord d) :
    mulR w (mulR (revWord w) u) = u := by
  rw [mulR_mulR]
  apply Subtype.ext
  simp only [mulR, revWord]
  rw [reduceWord_append_left]
  have hrev : w.1.reverse ++ w.1 = w.1.reverse ++ w.1.reverse.reverse := by simp
  rw [hrev, reduceWord_reverse_cancel, List.append_nil]
  exact reduceWord_eq_self u.2

private def mulRIso {d : ℕ} (w : TreeWord d) : (treeGraph d) ≃g (treeGraph d) where
  toFun := mulR w
  invFun := mulR (revWord w)
  left_inv := mulR_revWord_cancel w
  right_inv := revWord_mulR_cancel w
  map_rel_iff' := by
    intro u v
    constructor
    · intro h
      have h1 := mulR_adj_mp (revWord w) (mulR w u) (mulR w v) h
      rwa [mulR_revWord_cancel, mulR_revWord_cancel] at h1
    · exact mulR_adj_mp w u v

private theorem treeGraph_transitive (d : ℕ) (u v : TreeWord d) :
    ∃ φ : (treeGraph d) ≃g (treeGraph d), φ u = v := by
  refine ⟨(mulRIso (revWord u)).trans (mulRIso v), ?_⟩
  change mulR v (mulR (revWord u) u) = v
  have h1 : mulR (revWord u) u = ⟨[], by simp⟩ := by
    apply Subtype.ext
    simp only [mulR, revWord]
    rw [reduceWord_append_right]
    exact reduceWord_reverse_cancel u.1
  rw [h1]
  apply Subtype.ext
  simp only [mulR, List.nil_append]
  exact reduceWord_eq_self v.2

private theorem treeGraph_expander (d : ℕ) (hd : 3 ≤ d) (S : Finset (TreeWord d)) (hS : S.Nonempty) :
    ((d : ℝ) - 2) * (S.card : ℝ) ≤ ((edgeBoundaryFinset (treeGraph d) S).card : ℝ) := by
  let internal : Finset (TreeWord d × TreeWord d) :=
    S.biUnion fun u => ((treeGraph d).neighborFinset u).filter (· ∈ S) |>.image (fun v => (u, v))
  have hsum_deg : d * S.card =
      (edgeBoundaryFinset (treeGraph d) S).card + internal.card := by
    have hd_sum : d * S.card = ∑ u ∈ S, ((treeGraph d).neighborFinset u).card := by
      have hc : ∀ u ∈ S, ((treeGraph d).neighborFinset u).card = d :=
        fun u _ => treeGraph_regular (by omega) u
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
    have hbd_card : (edgeBoundaryFinset (treeGraph d) S).card =
        ∑ u ∈ S, ((treeGraph d).neighborFinset u |>.filter (· ∉ S)).card := by
      rw [edgeBoundaryFinset, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro u _; simp
      · intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [Finset.mem_map, Finset.mem_filter] at hp₁ hp₂
        rcases hp₁ with ⟨v₁, _, h₁⟩
        rcases hp₂ with ⟨v₂, _, h₂⟩
        change (u₁, v₁) = p at h₁
        change (u₂, v₂) = p at h₂
        rw [← h₁] at h₂
        exact hne (Prod.ext_iff.mp h₂).1.symm
    have hint_card : internal.card =
        ∑ u ∈ S, ((treeGraph d).neighborFinset u |>.filter (· ∈ S)).card := by
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro u _
        exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.ext_iff.mp h).2)
      · intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [Finset.mem_image, Finset.mem_filter] at hp₁ hp₂
        rcases hp₁ with ⟨_, _, rfl⟩
        rcases hp₂ with ⟨_, _, h₂⟩
        exact hne (Prod.ext_iff.mp h₂).1.symm
    rw [hd_sum, hbd_card, hint_card, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    have hdisj : Disjoint
        ((treeGraph d).neighborFinset u |>.filter (· ∉ S))
        ((treeGraph d).neighborFinset u |>.filter (· ∈ S)) := by
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2
    have hunion :
        ((treeGraph d).neighborFinset u |>.filter (· ∉ S)) ∪
        ((treeGraph d).neighborFinset u |>.filter (· ∈ S)) =
        (treeGraph d).neighborFinset u := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let U := internal.filter fun p => p.2.1.length < p.1.1.length
  have hint_le : internal.card ≤ 2 * U.card := by
    have hsub : internal ⊆ U ∪ U.image Prod.swap := by
      intro p hp
      simp only [internal, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        SimpleGraph.mem_neighborFinset] at hp
      rcases hp with ⟨u, huS, v, ⟨huv, hvS⟩, rfl⟩
      dsimp only [treeGraph] at huv
      rcases huv with ⟨a, ha⟩ | ⟨a, ha⟩
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨(v, u), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨?_, by simp [ha]⟩
        exact Finset.mem_biUnion.mpr ⟨v, hvS, Finset.mem_image.mpr
          ⟨u, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
            (Or.inr ⟨a, ha⟩), huS⟩, rfl⟩⟩
      · apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨?_, by simp [ha]⟩
        exact Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_image.mpr
          ⟨v, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
            (Or.inr ⟨a, ha⟩), hvS⟩, rfl⟩⟩
    calc
      internal.card ≤ (U ∪ U.image Prod.swap).card := Finset.card_le_card hsub
      _ ≤ U.card + (U.image Prod.swap).card := Finset.card_union_le _ _
      _ ≤ U.card + U.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * U.card := by ring
  obtain ⟨u₀, hu₀S, hu₀min⟩ := Finset.exists_min_image S (fun u => u.1.length) hS
  have hU_le : U.card ≤ S.card - 1 := by
    have himg_sub : U.image Prod.fst ⊆ S.erase u₀ := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨p, hpU, rfl⟩
      simp only [U, internal, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image] at hpU
      rcases hpU with ⟨⟨x, hxS, y, ⟨_, hyS⟩, hxy⟩, hlen⟩
      rw [← hxy] at hlen ⊢
      dsimp only at hlen ⊢
      refine Finset.mem_erase.mpr ⟨?_, hxS⟩
      intro heq
      have := hu₀min y hyS
      rw [← heq] at this
      omega
    have hinj : Set.InjOn Prod.fst (U : Set (TreeWord d × TreeWord d)) := by
      intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hfst
      dsimp only at hfst
      subst hfst
      simp only [Finset.mem_coe, U, internal, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_image, SimpleGraph.mem_neighborFinset] at hp₁ hp₂
      rcases hp₁ with ⟨⟨x₁, _, y₁, ⟨hadj₁, _⟩, hxy₁⟩, hlen₁⟩
      rcases hp₂ with ⟨⟨x₂, _, y₂, ⟨hadj₂, _⟩, hxy₂⟩, hlen₂⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hxy₁
      obtain ⟨heq1, rfl⟩ := Prod.ext_iff.mp hxy₂
      dsimp only at hlen₁ hlen₂ heq1
      dsimp only [treeGraph] at hadj₁ hadj₂
      rcases hadj₁ with ⟨a₁, ha₁⟩ | ⟨a₁, ha₁⟩
      · have := congrArg List.length ha₁; simp at this; omega
      · rcases hadj₂ with ⟨a₂, ha₂⟩ | ⟨a₂, ha₂⟩
        · have := congrArg List.length ha₂; simp [heq1] at this; omega
        · have h1 : y₁.1 = x₁.1.tail := by rw [ha₁]; simp
          have h2 : y₂.1 = x₁.1.tail := by rw [← heq1, ha₂]; simp
          have hy : y₁ = y₂ := Subtype.ext (h1.trans h2.symm)
          rw [hy]
    calc
      U.card = (U.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (S.erase u₀).card := Finset.card_le_card himg_sub
      _ = S.card - 1 := Finset.card_erase_of_mem hu₀S
  have hnat : (d - 2) * S.card ≤ (edgeBoundaryFinset (treeGraph d) S).card := by
    have h1 : d * S.card ≤ (edgeBoundaryFinset (treeGraph d) S).card + 2 * (S.card - 1) := by
      omega
    have h2 : 2 * (S.card - 1) ≤ 2 * S.card := Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
    have h3 : (d - 2) * S.card + 2 * S.card = d * S.card := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hreal : ((d - 2 : ℕ) : ℝ) * (S.card : ℝ) ≤ ((edgeBoundaryFinset (treeGraph d) S).card : ℝ) := by
    exact_mod_cast hnat
  have hd_sub : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rwa [hd_sub] at hreal

private theorem treeGraph_acyclic (d : ℕ) (v : TreeWord d) (w : (treeGraph d).Walk v v) :
    ¬ w.IsCycle := by
  intro hw
  have hlen3 : 3 ≤ w.length := hw.three_le_length
  let verts : Finset (Fin w.length) := Finset.univ
  have hne : verts.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, himax⟩ := Finset.exists_max_image verts (fun j : Fin w.length => (w.getVert j.1).1.length) hne
  have hmax_all : ∀ k : ℕ, (w.getVert k).1.length ≤ (w.getVert i.1).1.length := by
    intro k
    by_cases hk : k < w.length
    · exact himax ⟨k, hk⟩ (Finset.mem_univ _)
    · have hk' : w.length ≤ k := not_lt.mp hk
      rw [w.getVert_of_length_le hk']
      have hv0 : w.getVert 0 = v := by simp
      have h0 : 0 < w.length := by omega
      simpa [hv0] using himax ⟨0, h0⟩ (Finset.mem_univ _)
  have htail_nodup : w.support.tail.Nodup := hw.support_nodup
  have hsupport_len : w.support.length = w.length + 1 := Walk.length_support w
  have htail_len : w.support.tail.length = w.length := by
    rw [List.length_tail, hsupport_len]; omega
  have hget_tail : ∀ j : Fin w.length,
      w.support.tail[j.1]'(by rw [htail_len]; exact j.2) = w.getVert (j.1 + 1) := by
    intro j
    have hj : j.1 + 1 ≤ w.length := j.2
    rw [List.getElem_tail, Walk.getVert_eq_support_getElem w hj]
  have hdiff_tail : ∀ j₁ j₂ : Fin w.length, j₁ ≠ j₂ →
      w.getVert (j₁.1 + 1) ≠ w.getVert (j₂.1 + 1) := by
    intro j₁ j₂ hj hEq
    rw [← hget_tail j₁, ← hget_tail j₂] at hEq
    have hidx := (List.Nodup.getElem_inj_iff htail_nodup).mp hEq
    exact hj (Fin.ext hidx)
  have hadj_len : ∀ x y : TreeWord d, (treeGraph d).Adj x y →
      y.1.length ≤ x.1.length → y.1 = x.1.tail := by
    intro x y hxy hle
    dsimp only [treeGraph] at hxy
    rcases hxy with ⟨a, ha⟩ | ⟨a, ha⟩
    · have := congrArg List.length ha; simp at this; omega
    · rw [ha]; simp
  let u := w.getVert i.1
  have hu_neighbors : ∃ x y : TreeWord d, x ≠ y ∧
      (treeGraph d).Adj u x ∧ (treeGraph d).Adj u y ∧
      x.1.length ≤ u.1.length ∧ y.1.length ≤ u.1.length := by
    by_cases hi0 : i.1 = 0
    · have hu0 : u = v := by simp [u, hi0]
      let x := w.getVert 1
      let y := w.getVert (w.length - 1)
      refine ⟨x, y, ?_, ?_, ?_, hmax_all 1, hmax_all (w.length - 1)⟩
      · have h1 : (⟨0, by omega⟩ : Fin w.length) ≠ ⟨w.length - 2, by omega⟩ := by
          intro h; have hval := congrArg Fin.val h; dsimp only at hval; omega
        have hne := hdiff_tail ⟨0, by omega⟩ ⟨w.length - 2, by omega⟩ h1
        simpa [x, y, show w.length - 2 + 1 = w.length - 1 by omega] using hne
      · rw [hu0]
        simpa [x] using w.adj_getVert_succ (by omega : 0 < w.length)
      · have hadj := w.adj_getVert_succ (by omega : w.length - 1 < w.length)
        have hlast : w.getVert (w.length - 1 + 1) = v := by
          rw [show w.length - 1 + 1 = w.length by omega]
          simp
        rw [hu0, ← hlast]
        exact hadj.symm
    · have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
      let x := w.getVert (i.1 - 1)
      let y := w.getVert (i.1 + 1)
      refine ⟨x, y, ?_, ?_, ?_, hmax_all (i.1 - 1), hmax_all (i.1 + 1)⟩
      · by_cases hi_one : i.1 = 1
        · have hx : x = w.getVert w.length := by simp [x, hi_one]
          have h1 : (⟨w.length - 1, by omega⟩ : Fin w.length) ≠ ⟨1, by omega⟩ := by
            intro h; have hval := congrArg Fin.val h; dsimp only at hval; omega
          have hne := hdiff_tail ⟨w.length - 1, by omega⟩ ⟨1, by omega⟩ h1
          simpa [x, y, hi_one, show w.length - 1 + 1 = w.length by omega] using hne
        · have h1 : (⟨i.1 - 2, by omega⟩ : Fin w.length) ≠ i := by
            intro h; have hval := congrArg Fin.val h; dsimp only at hval; omega
          have hne := hdiff_tail ⟨i.1 - 2, by omega⟩ i h1
          simpa [x, y, show i.1 - 2 + 1 = i.1 - 1 by omega] using hne
      · have hadj := w.adj_getVert_succ (by omega : i.1 - 1 < w.length)
        rw [show i.1 - 1 + 1 = i.1 by omega] at hadj
        exact hadj.symm
      · exact w.adj_getVert_succ i.2
  rcases hu_neighbors with ⟨x, y, hxy, hux, huy, hxl, hyl⟩
  have h1 := hadj_len u x hux hxl
  have h2 := hadj_len u y huy hyl
  exact hxy (Subtype.ext (h1.trans h2.symm))

end P_mo_459627

theorem OMA.solution : type_of% @OMA.S_mo_459627.main := by
  refine ⟨P_mo_459627.locally_tree_cheeger, ?_⟩
  intro d hd
  refine ⟨P_mo_459627.TreeWord d, P_mo_459627.infinite_treeWord d hd, inferInstance,
    P_mo_459627.treeGraph d, inferInstance, inferInstance,
    P_mo_459627.treeGraph_regular (by omega),
    P_mo_459627.treeGraph_transitive d,
    P_mo_459627.treeGraph_expander d hd,
    P_mo_459627.treeGraph_acyclic d⟩
