import OMAStatements.S_mo_168813

open Finset Matrix SimpleGraph OMA.S_mo_168813

private lemma lapEigenvector_dotProduct {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k l : Fin n) :
    lapEigenvector G k ⬝ᵥ lapEigenvector G l = if k = l then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (G.isHermitian_lapMatrix ℝ).eigenvectorBasis.orthonormal k l
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
  exact h

private lemma lapMatrix_mulVec_eigenvector {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : Fin n) :
    G.lapMatrix ℝ *ᵥ lapEigenvector G k = lapEigenvalues G k • lapEigenvector G k :=
  (G.isHermitian_lapMatrix ℝ).mulVec_eigenvectorBasis k

private lemma lapEigenvalues_eq_quadForm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : Fin n) :
    lapEigenvalues G k = lapEigenvector G k ⬝ᵥ (G.lapMatrix ℝ *ᵥ lapEigenvector G k) := by
  have h := (G.isHermitian_lapMatrix ℝ).eigenvalues_eq k
  simpa [lapEigenvalues, lapEigenvector] using h

private lemma lapEigenvalues_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : Fin n) :
    0 ≤ lapEigenvalues G k := by
  rw [lapEigenvalues_eq_quadForm, ← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ]
  positivity

private lemma lapEigenvalues_eq_zero_iff_const {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected) (k : Fin n) :
    lapEigenvalues G k = 0 ↔ ∀ i j : Fin n, lapEigenvector G k i = lapEigenvector G k j := by
  constructor
  · intro hk i j
    have hmul : G.lapMatrix ℝ *ᵥ lapEigenvector G k = 0 := by
      rw [lapMatrix_mulVec_eigenvector, hk, zero_smul]
    exact (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hmul) i j (hconn i j)
  · intro hconst
    have hmul : G.lapMatrix ℝ *ᵥ lapEigenvector G k = 0 :=
      G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mpr fun i j _ => hconst i j
    rw [lapEigenvalues_eq_quadForm, hmul, dotProduct_zero]

private lemma exists_unique_zero_eigenvalue {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected) :
    ∃ k₀ : Fin n,
      lapEigenvalues G k₀ = 0 ∧
      (∀ k : Fin n, k ≠ k₀ → 0 < lapEigenvalues G k) ∧
      (∀ k : Fin n, k ≠ k₀ → ∑ i : Fin n, lapEigenvector G k i = 0) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hdet : (G.lapMatrix ℝ).det = 0 := G.det_lapMatrix_eq_zero
  rw [(G.isHermitian_lapMatrix ℝ).det_eq_prod_eigenvalues] at hdet
  obtain ⟨k₀, _, hk₀⟩ := Finset.prod_eq_zero_iff.mp hdet
  have hk₀_eq : lapEigenvalues G k₀ = 0 := hk₀
  have hconst₀ := (lapEigenvalues_eq_zero_iff_const G hconn k₀).mp hk₀_eq
  set c : ℝ := lapEigenvector G k₀ ⟨0, hn⟩
  have hc_ne : c ≠ 0 := by
    intro hc
    have h1 := lapEigenvector_dotProduct G k₀ k₀
    simp only [↓reduceIte, dotProduct] at h1
    have hzero : ∀ i : Fin n, lapEigenvector G k₀ i = 0 := fun i => (hconst₀ i ⟨0, hn⟩).trans hc
    simp [hzero] at h1
  have hsum : ∀ k : Fin n, k ≠ k₀ → ∑ i : Fin n, lapEigenvector G k i = 0 := by
    intro k hk
    have horth := lapEigenvector_dotProduct G k₀ k
    simp only [hk.symm, ↓reduceIte, dotProduct] at horth
    have hrew : ∑ i : Fin n, lapEigenvector G k₀ i * lapEigenvector G k i =
        c * ∑ i : Fin n, lapEigenvector G k i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hconst₀ i ⟨0, hn⟩]
    rw [hrew] at horth
    exact (mul_eq_zero.mp horth).resolve_left hc_ne
  refine ⟨k₀, hk₀_eq, ?_, hsum⟩
  intro k hk
  refine lt_of_le_of_ne (lapEigenvalues_nonneg G k) (Ne.symm ?_)
  intro hk0
  have hconst := (lapEigenvalues_eq_zero_iff_const G hconn k).mp hk0
  set d : ℝ := lapEigenvector G k ⟨0, hn⟩
  have hsum_k : ∑ i : Fin n, lapEigenvector G k i = (n : ℝ) * d := by
    calc ∑ i : Fin n, lapEigenvector G k i
        = ∑ _i : Fin n, d := Finset.sum_congr rfl fun i _ => hconst i ⟨0, hn⟩
      _ = (n : ℝ) * d := by simp
  have hd : d = 0 := by
    have h0 := hsum k hk
    rw [hsum_k] at h0
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp h0).resolve_left hn0
  have h1 := lapEigenvector_dotProduct G k k
  simp only [↓reduceIte, dotProduct] at h1
  have hzero : ∀ i : Fin n, lapEigenvector G k i = 0 := fun i => (hconst i ⟨0, hn⟩).trans hd
  simp [hzero] at h1

private def walkEnergy {n : ℕ} {G : SimpleGraph (Fin n)} (z : Fin n → ℝ) :
    ∀ {u w : Fin n}, G.Walk u w → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ q => (z u - z v) ^ 2 + walkEnergy z q

private def walkEdgePairs {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ {u w : Fin n}, G.Walk u w → Finset (Fin n × Fin n)
  | _, _, .nil => ∅
  | u, _, .cons (v := v) _ q => {(u, v), (v, u)} ∪ walkEdgePairs q

private lemma sq_sub_le_length_mul_walkEnergy {n : ℕ} {G : SimpleGraph (Fin n)} (z : Fin n → ℝ) :
    ∀ {u w : Fin n} (p : G.Walk u w), (z u - z w) ^ 2 ≤ (p.length : ℝ) * walkEnergy z p
  | _, _, .nil => by simp [walkEnergy]
  | u, w, .cons (v := v) _ q => by
    have ih := sq_sub_le_length_mul_walkEnergy z q
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, walkEnergy]
    cases q with
    | nil =>
      simp [walkEnergy]
    | @cons _ x _ h' q' =>
      have hk : (0 : ℝ) < ((SimpleGraph.Walk.cons h' q').length : ℝ) := by
        simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        positivity
      set k : ℝ := ((SimpleGraph.Walk.cons h' q').length : ℝ)
      set a : ℝ := z u - z v
      set b : ℝ := z v - z w
      set E : ℝ := walkEnergy z (.cons h' q')
      have hdecomp : z u - z w = a + b := by ring
      rw [hdecomp]
      have hkey : 0 ≤ k * ((k + 1) * (a ^ 2 + E) - (a + b) ^ 2) := by
        have hident : k * ((k + 1) * (a ^ 2 + E) - (a + b) ^ 2) =
            (k * a - b) ^ 2 + (k + 1) * (k * E - b ^ 2) := by ring
        rw [hident]
        nlinarith [sq_nonneg (k * a - b)]
      nlinarith

private lemma mem_walkEdgePairs_support {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ {u w : Fin n} (p : G.Walk u w) {e : Fin n × Fin n},
      e ∈ walkEdgePairs p → e.1 ∈ p.support ∧ e.2 ∈ p.support
  | _, _, .nil, _, he => by simp [walkEdgePairs] at he
  | u, _, .cons (v := v) _ q, e, he => by
    simp only [walkEdgePairs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
    rcases he with (rfl | rfl) | hq
    · exact ⟨Or.inl rfl, Or.inr q.start_mem_support⟩
    · exact ⟨Or.inr q.start_mem_support, Or.inl rfl⟩
    · obtain ⟨h1, h2⟩ := mem_walkEdgePairs_support q hq
      exact ⟨Or.inr h1, Or.inr h2⟩

private lemma mem_walkEdgePairs_adj {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ {u w : Fin n} (p : G.Walk u w) {e : Fin n × Fin n},
      e ∈ walkEdgePairs p → G.Adj e.1 e.2
  | _, _, .nil, _, he => by simp [walkEdgePairs] at he
  | _, _, .cons h q, e, he => by
    simp only [walkEdgePairs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with (rfl | rfl) | hq
    · exact h
    · exact h.symm
    · exact mem_walkEdgePairs_adj q hq

private lemma sum_walkEdgePairs_eq_two_mul_walkEnergy {n : ℕ} {G : SimpleGraph (Fin n)}
    (z : Fin n → ℝ) :
    ∀ {u w : Fin n} (p : G.Walk u w), p.IsPath →
      ∑ e ∈ walkEdgePairs p, (z e.1 - z e.2) ^ 2 = 2 * walkEnergy z p
  | _, _, .nil, _ => by simp [walkEdgePairs, walkEnergy]
  | u, _, .cons (v := v) h q, hp => by
    have hnodup := hp.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
    have hu : u ∉ q.support := hnodup.1
    have hq : q.IsPath := hp.of_cons
    have ih := sum_walkEdgePairs_eq_two_mul_walkEnergy z q hq
    have huv_not : (u, v) ∉ walkEdgePairs q := fun hm =>
      hu (mem_walkEdgePairs_support q hm).1
    have hvu_not : (v, u) ∉ walkEdgePairs q := fun hm =>
      hu (mem_walkEdgePairs_support q hm).2
    have hdisj : Disjoint ({(u, v), (v, u)} : Finset (Fin n × Fin n)) (walkEdgePairs q) := by
      rw [Finset.disjoint_left]
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact huv_not
      · exact hvu_not
    have hne : (u, v) ≠ (v, u) := fun heq => h.ne (Prod.mk.inj heq).1
    simp only [walkEdgePairs, walkEnergy]
    rw [Finset.sum_union hdisj, Finset.sum_pair hne, ih]
    ring

private lemma walkEnergy_le_quadForm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : Fin n → ℝ) {u w : Fin n} (p : G.Walk u w) (hp : p.IsPath) :
    walkEnergy z p ≤ z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z) := by
  have hquad : 2 * (z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z)) =
      ∑ e : Fin n × Fin n, if G.Adj e.1 e.2 then (z e.1 - z e.2) ^ 2 else 0 := by
    have h1 := G.lapMatrix_toLinearMap₂' ℝ z
    rw [Matrix.toLinearMap₂'_apply'] at h1
    rw [h1, mul_div_cancel₀ _ two_ne_zero, Fintype.sum_prod_type]
  have hpath : 2 * walkEnergy z p =
      ∑ e ∈ walkEdgePairs p, if G.Adj e.1 e.2 then (z e.1 - z e.2) ^ 2 else 0 := by
    rw [← sum_walkEdgePairs_eq_two_mul_walkEnergy z p hp]
    refine Finset.sum_congr rfl fun e he => ?_
    simp [mem_walkEdgePairs_adj p he]
  have hle : ∑ e ∈ walkEdgePairs p, (if G.Adj e.1 e.2 then (z e.1 - z e.2) ^ 2 else 0) ≤
      ∑ e : Fin n × Fin n, if G.Adj e.1 e.2 then (z e.1 - z e.2) ^ 2 else 0 :=
    Finset.sum_le_univ_sum_of_nonneg fun e => by split_ifs <;> positivity
  linarith

private lemma effRes_le_dist {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) {k₀ : Fin n}
    (hpos : ∀ k : Fin n, k ≠ k₀ → 0 < lapEigenvalues G k) (u w : Fin n) :
    ∑ k ∈ Finset.univ.erase k₀,
      (lapEigenvector G k u - lapEigenvector G k w) ^ 2 / lapEigenvalues G k ≤
        (G.dist u w : ℝ) := by
  set S : Finset (Fin n) := Finset.univ.erase k₀
  set c : Fin n → ℝ := fun k =>
    (lapEigenvector G k u - lapEigenvector G k w) / lapEigenvalues G k
  set z : Fin n → ℝ := fun i => ∑ k ∈ S, c k * lapEigenvector G k i
  set R : ℝ := ∑ k ∈ S,
    (lapEigenvector G k u - lapEigenvector G k w) ^ 2 / lapEigenvalues G k
  have hz_diff : z u - z w = R := by
    simp only [z, R, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c]
    ring
  have hz_eq : z = ∑ k ∈ S, c k • lapEigenvector G k := by
    ext i
    simp [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hLz : G.lapMatrix ℝ *ᵥ z =
      ∑ k ∈ S, (lapEigenvector G k u - lapEigenvector G k w) • lapEigenvector G k := by
    rw [hz_eq, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Matrix.mulVec_smul, lapMatrix_mulVec_eigenvector, smul_smul]
    have hμ : lapEigenvalues G k ≠ 0 := ne_of_gt (hpos k (Finset.ne_of_mem_erase hk))
    simp only [c, div_mul_cancel₀ _ hμ]
  have hquad : z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z) = R := by
    rw [hLz, hz_eq, sum_dotProduct]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [dotProduct_sum]
    have hinner : ∀ l ∈ S,
        (c k • lapEigenvector G k) ⬝ᵥ
          ((lapEigenvector G l u - lapEigenvector G l w) • lapEigenvector G l) =
          if k = l then (lapEigenvector G k u - lapEigenvector G k w) ^ 2 / lapEigenvalues G k
          else 0 := by
      intro l _
      rw [smul_dotProduct, dotProduct_smul, lapEigenvector_dotProduct]
      split_ifs with hkl
      · subst hkl
        simp only [c, smul_eq_mul, mul_one]
        ring
      · simp
    rw [Finset.sum_congr rfl hinner]
    simp [hk]
  obtain ⟨p, hp, hlen⟩ := hconn.exists_path_of_dist u w
  have hcs := sq_sub_le_length_mul_walkEnergy z p
  have henergy := walkEnergy_le_quadForm G z p hp
  rw [hz_diff, hlen] at hcs
  rw [hquad] at henergy
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun k hk =>
    div_nonneg (sq_nonneg _) (le_of_lt (hpos k (Finset.ne_of_mem_erase hk)))
  have hR_sq : R ^ 2 ≤ (G.dist u w : ℝ) * R :=
    le_trans hcs (mul_le_mul_of_nonneg_left henergy (Nat.cast_nonneg _))
  by_cases hR0 : R = 0
  · rw [hR0]
    exact Nat.cast_nonneg _
  · have hRpos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
    nlinarith

private lemma dist_le_diam {n : ℕ} (G : SimpleGraph (Fin n)) (u w : Fin n) :
    G.dist u w ≤ diam G :=
  Finset.le_sup (f := fun p : Fin n × Fin n => G.dist p.1 p.2) (Finset.mem_univ (u, w))

private lemma exists_algConn_eigenvalue {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {k₀ : Fin n} (hk₀ : lapEigenvalues G k₀ = 0)
    (hpos : ∀ k : Fin n, k ≠ k₀ → 0 < lapEigenvalues G k) :
    ∃ k₁ : Fin n, k₁ ≠ k₀ ∧ lapEigenvalues G k₁ = algConn G ∧ 0 < algConn G ∧
      ∀ k : Fin n, k ≠ k₀ → algConn G ≤ lapEigenvalues G k := by
  set S : Finset (Fin n) := Finset.univ.erase k₀
  have hS_ne : S.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ,
      Fintype.card_fin]
    omega
  set T : Finset ℝ := S.image (lapEigenvalues G)
  have hT_ne : T.Nonempty := hS_ne.image _
  set m : ℝ := T.min' hT_ne
  have hm_mem : m ∈ T := Finset.min'_mem T hT_ne
  obtain ⟨k₁, hk₁_mem, hk₁_eq⟩ := Finset.mem_image.mp hm_mem
  have hk₁_ne : k₁ ≠ k₀ := Finset.ne_of_mem_erase hk₁_mem
  have hm_pos : 0 < m := hk₁_eq ▸ hpos k₁ hk₁_ne
  have hset : {x : ℝ | 0 < x ∧ ∃ k : Fin n, lapEigenvalues G k = x} = (T : Set ℝ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, T, Finset.mem_image, S, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hx, k, rfl⟩
      refine ⟨k, ?_, rfl⟩
      intro hkk
      rw [hkk, hk₀] at hx
      exact lt_irrefl 0 hx
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hpos k hk, k, rfl⟩
  have halg : algConn G = m := by
    rw [algConn, hset]
    refine IsLeast.csInf_eq ⟨Finset.min'_mem T hT_ne, ?_⟩
    intro x hx
    exact Finset.min'_le T x hx
  refine ⟨k₁, hk₁_ne, hk₁_eq.trans halg.symm, halg.symm ▸ hm_pos, ?_⟩
  intro k hk
  rw [halg]
  exact Finset.min'_le T _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩))

private lemma moharMcKay_le_diam {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected) :
    0 < algConn G ∧ moharMcKayBound G ≤ (diam G : ℝ) ∧ ⌈moharMcKayBound G⌉₊ ≤ diam G := by
  obtain ⟨k₀, hk₀, hpos, hsum⟩ := exists_unique_zero_eigenvalue (by omega) G hconn
  obtain ⟨k₁, hk₁_ne, hk₁_eq, halg_pos, _⟩ := exists_algConn_eigenvalue hn G hk₀ hpos
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set f : Fin n → ℝ := lapEigenvector G k₁
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ f huniv
  obtain ⟨w, _, hw⟩ := Finset.exists_min_image Finset.univ f huniv
  set c : ℝ := (f u + f w) / 2
  set M : ℝ := f u - f w
  have hpoint : ∀ i : Fin n, (f i - c) ^ 2 ≤ (M / 2) ^ 2 := by
    intro i
    have h1 : f i ≤ f u := hu i (Finset.mem_univ i)
    have h2 : f w ≤ f i := hw i (Finset.mem_univ i)
    have hprod : (f i - f u) * (f i - f w) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) (sub_nonneg.mpr h2)
    have hident : (f i - c) ^ 2 - (M / 2) ^ 2 = (f i - f u) * (f i - f w) := by
      simp only [c, M]
      ring
    linarith
  have hsum_f : ∑ i : Fin n, f i = 0 := hsum k₁ hk₁_ne
  have hsum_sq : ∑ i : Fin n, f i ^ 2 = 1 := by
    have h1 := lapEigenvector_dotProduct G k₁ k₁
    simp only [↓reduceIte, dotProduct] at h1
    simpa only [sq] using h1
  have hshift : ∑ i : Fin n, (f i - c) ^ 2 = 1 + (n : ℝ) * c ^ 2 := by
    have hexp : ∀ i : Fin n, (f i - c) ^ 2 = f i ^ 2 - 2 * c * f i + c ^ 2 := fun i => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum_sq, hsum_f]
    simp
  have hupper : ∑ i : Fin n, (f i - c) ^ 2 ≤ (n : ℝ) * (M / 2) ^ 2 := by
    calc ∑ i : Fin n, (f i - c) ^ 2
        ≤ ∑ _i : Fin n, (M / 2) ^ 2 := Finset.sum_le_sum fun i _ => hpoint i
      _ = (n : ℝ) * (M / 2) ^ 2 := by simp
  have hMsq : 4 ≤ (n : ℝ) * M ^ 2 := by
    have hnc : 0 ≤ (n : ℝ) * c ^ 2 := by positivity
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h4 : 4 / ((n : ℝ) * algConn G) ≤ M ^ 2 / lapEigenvalues G k₁ := by
    rw [hk₁_eq, div_le_div_iff₀ (mul_pos hn_pos halg_pos) halg_pos]
    nlinarith
  have hsingle : M ^ 2 / lapEigenvalues G k₁ ≤
      ∑ k ∈ Finset.univ.erase k₀,
        (lapEigenvector G k u - lapEigenvector G k w) ^ 2 / lapEigenvalues G k :=
    Finset.single_le_sum
      (f := fun k => (lapEigenvector G k u - lapEigenvector G k w) ^ 2 / lapEigenvalues G k)
      (fun k hk => div_nonneg (sq_nonneg _) (le_of_lt (hpos k (Finset.ne_of_mem_erase hk))))
      (Finset.mem_erase.mpr ⟨hk₁_ne, Finset.mem_univ k₁⟩)
  have hdiam : moharMcKayBound G ≤ (diam G : ℝ) :=
    calc moharMcKayBound G
        = 4 / ((n : ℝ) * algConn G) := rfl
      _ ≤ M ^ 2 / lapEigenvalues G k₁ := h4
      _ ≤ ∑ k ∈ Finset.univ.erase k₀,
            (lapEigenvector G k u - lapEigenvector G k w) ^ 2 / lapEigenvalues G k := hsingle
      _ ≤ (G.dist u w : ℝ) := effRes_le_dist G hconn hpos u w
      _ ≤ (diam G : ℝ) := Nat.cast_le.mpr (dist_le_diam G u w)
  exact ⟨halg_pos, hdiam, Nat.ceil_le.mpr hdiam⟩

private lemma filter_pos_eq_erase {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {k₀ : Fin n} (hk₀ : lapEigenvalues G k₀ = 0)
    (hpos : ∀ k : Fin n, k ≠ k₀ → 0 < lapEigenvalues G k) :
    open Classical in
    Finset.univ.filter (fun k => 0 < lapEigenvalues G k) = Finset.univ.erase k₀ := by
  classical
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  constructor
  · intro hk hkk
    rw [hkk, hk₀] at hk
    exact lt_irrefl 0 hk
  · exact hpos k

private lemma kirchhoff_le_diam {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected) :
    kirchhoffBound G ≤ (diam G : ℝ) ∧ ⌈kirchhoffBound G⌉₊ ≤ diam G := by
  classical
  obtain ⟨k₀, hk₀, hpos, hsum⟩ := exists_unique_zero_eigenvalue (by omega) G hconn
  set S : Finset (Fin n) := Finset.univ.erase k₀
  have hfilt : Finset.univ.filter (fun k => 0 < lapEigenvalues G k) = S :=
    filter_pos_eq_erase G hk₀ hpos
  have hdouble : ∀ k ∈ S,
      ∑ u : Fin n, ∑ w : Fin n, (lapEigenvector G k u - lapEigenvector G k w) ^ 2 =
        2 * (n : ℝ) := by
    intro k hk
    have hsk : ∑ u : Fin n, lapEigenvector G k u = 0 := hsum k (Finset.ne_of_mem_erase hk)
    have hsq : ∑ u : Fin n, lapEigenvector G k u ^ 2 = 1 := by
      have h1 := lapEigenvector_dotProduct G k k
      simp only [↓reduceIte, dotProduct] at h1
      simpa only [sq] using h1
    have hexp : ∀ u w : Fin n,
        (lapEigenvector G k u - lapEigenvector G k w) ^ 2 =
          lapEigenvector G k u ^ 2 - 2 * lapEigenvector G k u * lapEigenvector G k w +
            lapEigenvector G k w ^ 2 := fun u w => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ u : Fin n, ∑ _w : Fin n, lapEigenvector G k u ^ 2 = (n : ℝ) := by
      simp [← Finset.mul_sum, hsq]
    have h2 : ∑ u : Fin n, ∑ w : Fin n,
        2 * lapEigenvector G k u * lapEigenvector G k w = 0 := by
      have : ∀ u : Fin n,
          ∑ w : Fin n, 2 * lapEigenvector G k u * lapEigenvector G k w =
            (2 * lapEigenvector G k u) * ∑ w : Fin n, lapEigenvector G k w := fun u => by
        rw [Finset.mul_sum]
      simp_rw [this, hsk, mul_zero, Finset.sum_const_zero]
    have h3 : ∑ _u : Fin n, ∑ w : Fin n, lapEigenvector G k w ^ 2 = (n : ℝ) := by
      simp [hsq]
    rw [h1, h2, h3]
    ring
  let R : Fin n → Fin n → ℝ := fun u w =>
    ∑ k ∈ S, (lapEigenvector G k u - lapEigenvector G k w) ^ 2 / lapEigenvalues G k
  have hsum_R : ∑ u : Fin n, ∑ w : Fin n, R u w =
      2 * (n : ℝ) * ∑ k ∈ S, (1 / lapEigenvalues G k) := by
    simp only [R]
    calc ∑ u : Fin n, ∑ w : Fin n,
            ∑ k ∈ S, (lapEigenvector G k u - lapEigenvector G k w) ^ 2 / lapEigenvalues G k
        = ∑ u : Fin n, ∑ k ∈ S, ∑ w : Fin n,
            (lapEigenvector G k u - lapEigenvector G k w) ^ 2 / lapEigenvalues G k := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ k ∈ S, ∑ u : Fin n, ∑ w : Fin n,
            (lapEigenvector G k u - lapEigenvector G k w) ^ 2 / lapEigenvalues G k :=
          Finset.sum_comm
      _ = ∑ k ∈ S, (2 * (n : ℝ)) * (1 / lapEigenvalues G k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          simp_rw [← Finset.sum_div]
          rw [hdouble k hk, mul_one_div]
      _ = 2 * (n : ℝ) * ∑ k ∈ S, (1 / lapEigenvalues G k) := by
          rw [Finset.mul_sum]
  have hsum_R_le : ∑ u : Fin n, ∑ w : Fin n, R u w ≤
      (n : ℝ) * ((n : ℝ) - 1) * (diam G : ℝ) := by
    have hstep : ∀ u : Fin n, ∑ w : Fin n, R u w ≤ ((n : ℝ) - 1) * (diam G : ℝ) := by
      intro u
      have hdiag : R u u = 0 := by simp [R]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hdiag, zero_add]
      calc ∑ w ∈ Finset.univ.erase u, R u w
          ≤ ∑ _w ∈ Finset.univ.erase u, (diam G : ℝ) :=
            Finset.sum_le_sum fun w _ =>
              le_trans (effRes_le_dist G hconn hpos u w) (Nat.cast_le.mpr (dist_le_diam G u w))
        _ = ((Finset.univ.erase u).card : ℝ) * (diam G : ℝ) := by simp
        _ = ((n : ℝ) - 1) * (diam G : ℝ) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
              Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    calc ∑ u : Fin n, ∑ w : Fin n, R u w
        ≤ ∑ _u : Fin n, ((n : ℝ) - 1) * (diam G : ℝ) := Finset.sum_le_sum fun u _ => hstep u
      _ = (n : ℝ) * ((n : ℝ) - 1) * (diam G : ℝ) := by simp [mul_assoc]
  have hkb : kirchhoffBound G = (2 / ((n : ℝ) - 1)) * ∑ k ∈ S, (1 / lapEigenvalues G k) := by
    unfold kirchhoffBound
    congr 1
    exact Finset.sum_congr (by convert hfilt) fun _ _ => rfl
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hdiam : kirchhoffBound G ≤ (diam G : ℝ) := by
    rw [hkb]
    have hprod : 2 * (n : ℝ) * ∑ k ∈ S, (1 / lapEigenvalues G k) ≤
        (n : ℝ) * ((n : ℝ) - 1) * (diam G : ℝ) := hsum_R ▸ hsum_R_le
    have hmul : 2 * ∑ k ∈ S, (1 / lapEigenvalues G k) ≤ ((n : ℝ) - 1) * (diam G : ℝ) := by
      nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hn1_pos]
    linarith
  exact ⟨hdiam, Nat.ceil_le.mpr hdiam⟩

private lemma strict_improvement_of_mult_ge_two {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hmult : ∃ k₁ k₂ : Fin n, k₁ ≠ k₂ ∧
      lapEigenvalues G k₁ = algConn G ∧ lapEigenvalues G k₂ = algConn G) :
    moharMcKayBound G < kirchhoffBound G := by
  classical
  obtain ⟨k₀, hk₀, hpos, _⟩ := exists_unique_zero_eigenvalue (by omega) G hconn
  obtain ⟨_, _, _, halg_pos, _⟩ := exists_algConn_eigenvalue (by omega) G hk₀ hpos
  obtain ⟨k₁, k₂, hne, hk₁, hk₂⟩ := hmult
  set S : Finset (Fin n) := Finset.univ.filter (fun k => 0 < lapEigenvalues G k)
  have hk₁_mem : k₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₁ ▸ halg_pos⟩
  have hk₂_mem : k₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₂ ▸ halg_pos⟩
  have hsub : ({k₁, k₂} : Finset (Fin n)) ⊆ S := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have hsum_ge : 2 / algConn G ≤ ∑ k ∈ S, (1 / lapEigenvalues G k) := by
    calc 2 / algConn G
        = 1 / lapEigenvalues G k₁ + 1 / lapEigenvalues G k₂ := by rw [hk₁, hk₂]; ring
      _ = ∑ k ∈ ({k₁, k₂} : Finset (Fin n)), (1 / lapEigenvalues G k) :=
          (Finset.sum_pair (f := fun k => 1 / lapEigenvalues G k) hne).symm
      _ ≤ ∑ k ∈ S, (1 / lapEigenvalues G k) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ =>
            div_nonneg zero_le_one (le_of_lt (Finset.mem_filter.mp hk).2)
  have hn_ge : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hkb_eq : kirchhoffBound G = (2 / ((n : ℝ) - 1)) * ∑ k ∈ S, (1 / lapEigenvalues G k) := by
    unfold kirchhoffBound
    congr 1
  have hkb_ge : 4 / (((n : ℝ) - 1) * algConn G) ≤ kirchhoffBound G := by
    rw [hkb_eq]
    calc 4 / (((n : ℝ) - 1) * algConn G)
        = (2 / ((n : ℝ) - 1)) * (2 / algConn G) := by rw [div_mul_div_comm]; ring
      _ ≤ (2 / ((n : ℝ) - 1)) * ∑ k ∈ S, (1 / lapEigenvalues G k) :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  have hstrict : 4 / ((n : ℝ) * algConn G) < 4 / (((n : ℝ) - 1) * algConn G) := by
    rw [div_lt_div_iff₀ (mul_pos hn_pos halg_pos) (mul_pos hn1_pos halg_pos)]
    nlinarith
  exact lt_of_lt_of_le hstrict hkb_ge

private lemma complete_graph_bounds {n : ℕ} (hn : 3 ≤ n) :
    algConn (⊤ : SimpleGraph (Fin n)) = (n : ℝ) ∧
    moharMcKayBound (⊤ : SimpleGraph (Fin n)) = 4 / (n : ℝ) ^ 2 ∧
    kirchhoffBound (⊤ : SimpleGraph (Fin n)) = 2 / (n : ℝ) ∧
    moharMcKayBound (⊤ : SimpleGraph (Fin n)) < kirchhoffBound (⊤ : SimpleGraph (Fin n)) ∧
    kirchhoffBound (⊤ : SimpleGraph (Fin n)) / moharMcKayBound (⊤ : SimpleGraph (Fin n)) =
      (n : ℝ) / 2 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set G : SimpleGraph (Fin n) := ⊤
  have hconn : G.Connected := by
    refine SimpleGraph.Connected.mk fun u v => ?_
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable huv
  obtain ⟨k₀, hk₀, hpos, hsum⟩ := exists_unique_zero_eigenvalue (by omega) G hconn
  have heig_top : ∀ k : Fin n, k ≠ k₀ → lapEigenvalues G k = (n : ℝ) := by
    intro k hk
    have hmul_n : G.lapMatrix ℝ *ᵥ lapEigenvector G k = (n : ℝ) • lapEigenvector G k := by
      ext v
      rw [SimpleGraph.lapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      have hnb : G.neighborFinset v = Finset.univ.erase v := by
        ext u
        simp [G, ne_comm]
      have hdeg : G.degree v = n - 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      have hsum_erase : ∑ u ∈ G.neighborFinset v, lapEigenvector G k u =
          -lapEigenvector G k v := by
        rw [hnb]
        have htot := hsum k hk
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at htot
        linarith
      rw [hdeg, hsum_erase, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      ring
    have h1 := lapEigenvalues_eq_quadForm G k
    rw [hmul_n, dotProduct_smul, lapEigenvector_dotProduct G k k] at h1
    simpa using h1
  have halg : algConn G = (n : ℝ) := by
    obtain ⟨k₁, hk₁_ne, hk₁_eq, _, _⟩ := exists_algConn_eigenvalue (by omega) G hk₀ hpos
    rw [← hk₁_eq, heig_top k₁ hk₁_ne]
  have hmohar : moharMcKayBound G = 4 / (n : ℝ) ^ 2 := by
    rw [moharMcKayBound, halg, sq]
  have hfilt : Finset.univ.filter (fun k => 0 < lapEigenvalues G k) = Finset.univ.erase k₀ :=
    filter_pos_eq_erase G hk₀ hpos
  have hn_ge : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hkirch : kirchhoffBound G = 2 / (n : ℝ) := by
    have hkb_eq : kirchhoffBound G =
        (2 / ((n : ℝ) - 1)) * ∑ k ∈ Finset.univ.erase k₀, (1 / lapEigenvalues G k) := by
      unfold kirchhoffBound
      congr 1
      exact Finset.sum_congr (by convert hfilt) fun _ _ => rfl
    rw [hkb_eq]
    have hsum_inv : ∑ k ∈ Finset.univ.erase k₀, (1 / lapEigenvalues G k) =
        ((n : ℝ) - 1) * (1 / (n : ℝ)) := by
      calc ∑ k ∈ Finset.univ.erase k₀, (1 / lapEigenvalues G k)
          = ∑ _k ∈ Finset.univ.erase k₀, (1 / (n : ℝ)) :=
            Finset.sum_congr rfl fun k hk => by rw [heig_top k (Finset.ne_of_mem_erase hk)]
        _ = ((Finset.univ.erase k₀).card : ℝ) * (1 / (n : ℝ)) := by simp
        _ = ((n : ℝ) - 1) * (1 / (n : ℝ)) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin,
              Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hsum_inv]
    field_simp
  have hlt : moharMcKayBound G < kirchhoffBound G := by
    rw [hmohar, hkirch]
    rw [div_lt_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  have hratio : kirchhoffBound G / moharMcKayBound G = (n : ℝ) / 2 := by
    rw [hkirch, hmohar]
    field_simp
    ring
  exact ⟨halg, hmohar, hkirch, hlt, hratio⟩

theorem OMA.solution : type_of% @OMA.S_mo_168813.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn G _ hconn
    obtain ⟨k₀, hk₀, hpos, _⟩ := exists_unique_zero_eigenvalue (by omega) G hconn
    exact ⟨k₀, hk₀, hpos,
      fun u w => effRes_le_dist G hconn hpos u w,
      fun u w => le_trans (effRes_le_dist G hconn hpos u w) (Nat.cast_le.mpr (dist_le_diam G u w))⟩
  · intro n hn G _ hconn
    exact moharMcKay_le_diam hn G hconn
  · intro n hn G _ hconn
    exact kirchhoff_le_diam hn G hconn
  · intro n hn G _ hconn hmult
    exact strict_improvement_of_mult_ge_two hn G hconn hmult
  · intro n hn
    exact complete_graph_bounds hn
