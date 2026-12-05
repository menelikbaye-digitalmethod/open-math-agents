import OMAReductions.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# Regular subgraphs at polynomial density

Bounded-degree concentration and minimum-degree pruning produce an almost-regular
core. Vertex and edge sampling contracts the degree gap, following the
near-regularization method of Chakraborti, Janzer, Methuku and Montgomery
(arXiv:2411.11785). The modular argument of Alon, Friedland and Kalai then gives
an exactly regular subgraph.
-/

open Filter SimpleGraph Finset
open scoped Classical Topology

namespace OMA.Erdos713Regularization

-- The bounded-degree extraction adapts @iLc0's regularization in
-- `Erdos147.erdos_147.variants.cubic`.

private theorem degree_sup_edge_le {m t : ℕ} (S : SimpleGraph (Fin m)) {u v : Fin m}
    (hs : ∀ x, S.degree x ≤ t) (hu : S.degree u < t) (hv : S.degree v < t) :
    ∀ x, (S ⊔ edge u v).degree x ≤ t := by
  classical
  intro x
  by_cases hx : x = u ∨ x = v
  · have hlt : S.degree x < t := hx.elim (fun e => e ▸ hu) (fun e => e ▸ hv)
    have hsub : (S ⊔ edge u v).neighborFinset x ⊆
        insert (if x = u then v else u) (S.neighborFinset x) := by
      intro y hy
      simp only [mem_neighborFinset, sup_adj, edge_adj] at hy
      simp only [mem_insert, mem_neighborFinset]
      split_ifs <;> grind
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans hlt)
  · have hsub : (S ⊔ edge u v).neighborFinset x ⊆ S.neighborFinset x := by
      intro y hy
      simp only [mem_neighborFinset, sup_adj, edge_adj] at *
      tauto
    exact (card_le_card hsub).trans (hs x)

private theorem maximalDegreeCap {m : ℕ} (H : SimpleGraph (Fin m)) (t : ℕ) :
    ∃ S ≤ H, (∀ v, S.degree v ≤ t) ∧
      ∀ u v, H.Adj u v → ¬ S.Adj u v → t ≤ S.degree u ∨ t ≤ S.degree v := by
  classical
  let F := univ.filter (fun S : SimpleGraph (Fin m) => S ≤ H ∧ ∀ v, S.degree v ≤ t)
  have hF : F.Nonempty := by
    refine ⟨⊥, mem_filter.mpr ⟨mem_univ _, bot_le, ?_⟩⟩
    intro v
    simp [degree]
  obtain ⟨S, hS, hmax⟩ := F.exists_max_image (fun S => #S.edgeFinset) hF
  obtain ⟨hSH, hdeg⟩ := (mem_filter.mp hS).2
  refine ⟨S, hSH, hdeg, ?_⟩
  have hsat {u v} (hadj : H.Adj u v) (hmiss : ¬ S.Adj u v) : t ≤ S.degree u ∨ t ≤ S.degree v := by
    by_contra! hsmall
    have hnew : S ⊔ edge u v ∈ F := by
      refine mem_filter.mpr ⟨mem_univ _, sup_le hSH ((edge_le_iff H).mpr (.inr hadj)), ?_⟩
      intro x
      convert! degree_sup_edge_le S hdeg hsmall.1 hsmall.2 x using 1
      exact congrArg (fun I => @SimpleGraph.degree _ (S ⊔ edge u v) x I) (Subsingleton.elim _ _)
    have hbad := hmax _ hnew
    have hmono {B C : SimpleGraph (Fin m)} (hlt : B < C) : #B.edgeFinset < #C.edgeFinset :=
      card_lt_card (edgeFinset_strict_mono hlt)
    exact (not_lt_of_ge hbad) (hmono (S.lt_sup_edge _ _ hadj.ne hmiss))
  exact fun _ _ => hsat

/-- Group the omitted edges by the residue class of their endpoint outside the saturated set. -/
private theorem concentrateEdges {n p : ℕ} (hp : 0 < p) (hpn : p ≤ n)
    (G S : SimpleGraph (Fin n)) (hSG : S ≤ G) (A : Finset (Fin n))
    (hA : #A * p ≤ n) (hpetit : 2 * #S.edgeFinset ≤ #G.edgeFinset)
    (hcouv : ∀ u v, G.Adj u v → ¬ S.Adj u v → u ∈ A ∨ v ∈ A) :
    ∃ k, ∃ H : SimpleGraph (Fin k), H ⊑ G ∧ k * p ≤ 3 * n ∧
      #G.edgeFinset ≤ 2 * p * #H.edgeFinset := by
  classical
  let c (v : Fin n) := v.val % p
  let C (j : ℕ) := univ.filter fun v : Fin n => c v = j
  let U (j : ℕ) := A ∪ C j
  let E (j : ℕ) := G.edgeFinset.filter fun e => e.toFinset ⊆ U j
  have hc (v : Fin n) : v ∈ C (c v) := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have hcover : G.edgeFinset \ S.edgeFinset ⊆ (range p).biUnion E := by
    intro e
    induction e using Sym2.inductionOn with | hf u v =>
      intro he
      obtain ⟨h₁, h₂⟩ := mem_sdiff.mp he
      rcases hcouv u v (mem_edgeFinset.mp h₁) (fun h => h₂ (mem_edgeFinset.mpr h)) with hu | hv
      · refine mem_biUnion.mpr ⟨c v, mem_range.mpr (Nat.mod_lt _ hp),
            mem_filter.mpr ⟨h₁, ?_⟩⟩
        rw [Sym2.toFinset_mk_eq, insert_subset_iff, singleton_subset_iff]
        exact ⟨mem_union_left _ hu, mem_union_right _ (hc v)⟩
      · refine mem_biUnion.mpr ⟨c u, mem_range.mpr (Nat.mod_lt _ hp),
            mem_filter.mpr ⟨h₁, ?_⟩⟩
        rw [Sym2.toFinset_mk_eq, insert_subset_iff, singleton_subset_iff]
        exact ⟨mem_union_right _ (hc u), mem_union_left _ hv⟩
  obtain ⟨j, hj, hbest⟩ := (range p).exists_max_image (fun j => #(E j))
    ⟨0, mem_range.mpr hp⟩
  have hcount : #(G.edgeFinset \ S.edgeFinset) ≤ p * #(E j) := calc
    _ ≤ #((range p).biUnion E) := card_le_card hcover
    _ ≤ ∑ i ∈ range p, #(E i) := card_biUnion_le
    _ ≤ ∑ _i ∈ range p, #(E j) := sum_le_sum hbest
    _ = _ := by simp
  have hf : #(C j) ≤ n / p + 1 := by
    rw [← card_range (n / p + 1)]
    apply card_le_card_of_injOn (fun v : Fin n => v.val / p)
    · intro v _
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right v.isLt.le))
    · intro v hv w hw heq
      have hv' := (mem_filter.mp hv).2
      have hw' := (mem_filter.mp hw).2
      change v.val % p = j at hv'
      change w.val % p = j at hw'
      change v.val / p = w.val / p at heq
      exact Fin.ext (calc
        _ = v.val % p + p * (v.val / p) := (Nat.mod_add_div ..).symm
        _ = w.val % p + p * (w.val / p) := by rw [hv', hw', heq]
        _ = _ := Nat.mod_add_div ..)
  let H := G.induce (U j : Set (Fin n))
  have hcard : Fintype.card (U j : Set (Fin n)) = #(U j) := Fintype.card_coe _
  refine ⟨#(U j), H.overFin hcard, ?_, ?_, ?_⟩
  · exact (show H.overFin hcard ⊑ H from ⟨(H.overFinIso hcard).symm.toCopy⟩).trans
      ⟨Copy.induce G _⟩
  · calc
      #(U j) * p ≤ (#A + #(C j)) * p := Nat.mul_le_mul_right _ (card_union_le ..)
      _ ≤ (#A + (n / p + 1)) * p := by gcongr
      _ ≤ 3 * n := by nlinarith only [hA, Nat.div_mul_le_self n p, hpn]
  · have hpart := card_sdiff_add_card_eq_card (edgeFinset_mono hSG)
    have hEq : #(E j) = #(H.overFin hcard).edgeFinset :=
      (G.card_filter_edgeFinset_toFinset_subset (U j)).trans (H.overFinIso hcard).card_edgeFinset_eq
    rw [← hEq]
    linarith only [hpart, hpetit, hcount]

private theorem edges_le_square {n : ℕ} (G : SimpleGraph (Fin n)) :
    #G.edgeFinset ≤ n * n := by
  classical
  have h : 2 * #G.edgeFinset ≤ n * n := calc
    _ = ∑ v, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _v : Fin n, n := sum_le_sum fun v _ => by simpa using (G.degree_lt_card_verts v).le
    _ = _ := by simp
  omega

/-- Concentration increases normalized density until a bounded-degree subgraph is found. -/
private theorem boundedDegreeSubgraph {δ D : ℝ} (hδ : 0 < δ) (hD : 1 ≤ D) {q : ℕ}
    (hq : 2 ≤ q) (hgain : 8 ≤ (q : ℝ) ^ δ) (n : ℕ) (hn : 0 < n)
    (G : SimpleGraph (Fin n))
    (hE : D * (n : ℝ) ^ (1 + δ) ≤ #G.edgeFinset) :
    ∃ m, ∃ S : SimpleGraph (Fin m), D ≤ m ∧ S ⊑ G ∧
      (m : ℝ) * (D * (m : ℝ) ^ δ) / 3 ≤ #S.edgeFinset ∧
      ∀ v, (S.degree v : ℝ) ≤ ((4*q : ℕ) + 1 : ℝ) * (D * (m : ℝ) ^ δ) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hDpos : 0 < D := by linarith
    let p := 4*q
    have hp : 0 < p := by dsimp [p]; omega
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    let X := D * (n : ℝ) ^ δ
    have hX : 1 ≤ X :=
      one_le_mul_of_one_le_of_one_le hD (Real.one_le_rpow hn1 hδ.le)
    have hX' : 0 < X := by linarith
    have hden : (n : ℝ) * X ≤ #G.edgeFinset := by
      rw [Real.rpow_add hn', Real.rpow_one] at hE
      simpa only [X, mul_left_comm (n : ℝ)] using hE
    have hsize : D ≤ n := by
      have hpow : (n : ℝ) ≤ (n : ℝ) ^ (1 + δ) := by
        rw [Real.rpow_add hn', Real.rpow_one]
        exact le_mul_of_one_le_right hn'.le (Real.one_le_rpow hn1 hδ.le)
      have htop : (#G.edgeFinset : ℝ) ≤ n * n := by exact_mod_cast edges_le_square G
      exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hpow hDpos.le).trans (hE.trans htop)) hn'
    by_cases hpn : p ≤ n
    · let t := ⌈(p : ℝ) * X⌉₊
      have ht : (p : ℝ) * X ≤ t := Nat.le_ceil _
      obtain ⟨S, hSG, hdeg, hsat⟩ := maximalDegreeCap G t
      by_cases hdense : (n : ℝ) * X / 3 ≤ #S.edgeFinset
      · refine ⟨n, S, hsize, IsContained.of_le hSG, hdense, ?_⟩
        intro v
        have hd : (S.degree v : ℝ) ≤ t := by exact_mod_cast hdeg v
        have ht' : (t : ℝ) < (p : ℝ) * X + 1 := Nat.ceil_lt_add_one (by positivity)
        change (S.degree v : ℝ) ≤ ((p : ℝ) + 1) * X
        linarith only [hd, ht', hX]
      · let A := univ.filter fun v => t ≤ S.degree v
        have hsum : #A * t ≤ 2 * #S.edgeFinset := by
          rw [← S.sum_degrees_eq_twice_card_edges]
          calc
            _ = ∑ _v ∈ A, t := by simp
            _ ≤ ∑ v ∈ A, S.degree v := sum_le_sum fun v hv => (mem_filter.mp hv).2
            _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
        have hcount : #A * p ≤ n := by
          have hl : (#A : ℝ) * ((p : ℝ) * X) ≤ #A * (t : ℝ) :=
            mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
          have hs : (#A : ℝ) * t ≤ 2 * #S.edgeFinset := by exact_mod_cast hsum
          have : ((#A : ℝ) * p) * X ≤ n * X := by
            linarith only [hl, hs, not_le.mp hdense, Nat.cast_nonneg (α := ℝ) S.edgeFinset.card]
          exact_mod_cast le_of_mul_le_mul_right this hX'
        have hsmall : 2 * #S.edgeFinset ≤ #G.edgeFinset := by
          have : 2 * (#S.edgeFinset : ℝ) ≤ #G.edgeFinset := by
            linarith only [not_le.mp hdense, hden, Nat.cast_nonneg (α := ℝ) S.edgeFinset.card]
          exact_mod_cast this
        obtain ⟨k, H, hHG, hk, he⟩ := concentrateEdges hp hpn G S hSG A hcount hsmall (by
          intro u v huv hnot
          simpa [A] using hsat u v huv hnot)
        have hkq : k * q ≤ n := by dsimp [p] at hk; nlinarith only [hk]
        have hkn : k < n := by nlinarith only [hkq, Nat.mul_le_mul_left k hq, hn]
        have hkpos : 0 < k := by
          by_contra! h
          have hkz : k = 0 := by omega
          have he0 : #H.edgeFinset = 0 := Nat.eq_zero_of_le_zero ((edges_le_square H).trans (by simp [hkz]))
          have hg0 : #G.edgeFinset = 0 := by simpa [he0] using he
          rw [hg0, Nat.cast_zero] at hE
          exact (not_lt_of_ge hE) (mul_pos hDpos (Real.rpow_pos_of_pos hn' _))
        have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
        have hg : (2 : ℝ) * p ≤ (q : ℝ) ^ (1 + δ) := by
          rw [Real.rpow_add hqpos, Real.rpow_one]
          dsimp [p]
          push_cast
          nlinarith only [mul_le_mul_of_nonneg_left hgain hqpos.le]
        have hstep : (k : ℝ) ^ (1 + δ) * (2 * (p : ℝ)) ≤ (n : ℝ) ^ (1 + δ) := calc
          _ ≤ (k : ℝ) ^ (1 + δ) * (q : ℝ) ^ (1 + δ) :=
            mul_le_mul_of_nonneg_left hg (by positivity)
          _ = ((k : ℝ) * q) ^ (1 + δ) := (Real.mul_rpow (by positivity) hqpos.le).symm
          _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hkq) (by linarith)
        have hE' : D * (k : ℝ) ^ (1 + δ) ≤ #H.edgeFinset := by
          have he' : (#G.edgeFinset : ℝ) ≤ 2 * p * (#H.edgeFinset : ℝ) := by exact_mod_cast he
          refine le_of_mul_le_mul_right (a := 2 * (p : ℝ)) ?_ (by positivity)
          linarith only [mul_le_mul_of_nonneg_left hstep hDpos.le, hE, he']
        obtain ⟨m, F, hm, hFH, hf, hd⟩ := ih k hkn hkpos H hE'
        exact ⟨m, F, hm, hFH.trans hHG, hf, hd⟩
    · refine ⟨n, G, hsize, IsContained.of_le le_rfl, ?_, ?_⟩
      · linarith only [hden, Nat.cast_nonneg (α := ℝ) G.edgeFinset.card]
      · intro v
        have hd : G.degree v ≤ p := (by simpa using (G.degree_lt_card_verts v).le : G.degree v ≤ n).trans (by omega)
        change (G.degree v : ℝ) ≤ ((p : ℝ) + 1) * X
        exact (by exact_mod_cast hd : (G.degree v : ℝ) ≤ p).trans
          ((by linarith : (p : ℝ) ≤ p + 1).trans (le_mul_of_one_le_right (by positivity) hX))

private theorem minimumDegreeCore {n : ℕ} (G : SimpleGraph (Fin n)) {t : ℝ}
    (h : t * n < #G.edgeFinset) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (f : H →g G),
      0 < m ∧ Function.Injective f ∧
        ∀ v, t ≤ (H.degree v : ℝ) ∧ H.degree v ≤ G.degree (f v) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn : 0 < n := by
      by_contra! hzero
      have : n = 0 := by omega
      subst n
      have hz : #G.edgeFinset ≤ 0 := edges_le_square G
      simp [Nat.eq_zero_of_le_zero hz] at h
    by_cases hmin : ∀ v, t ≤ (G.degree v : ℝ)
    · exact ⟨n, G, Hom.id, hn, fun _ _ e => e, fun v => ⟨hmin v, le_rfl⟩⟩
    · push Not at hmin
      obtain ⟨v, hv⟩ := hmin
      let S : Set (Fin n) := {v}ᶜ
      let H := G.induce S
      let m := Fintype.card S
      let J := H.overFin (rfl : Fintype.card S = m)
      let iso : H ≃g J := H.overFinIso rfl
      have hm : m + 1 = n := by
        have hcard := Fintype.card_congr (Equiv.Set.sumCompl ({v} : Set (Fin n)))
        simpa [S, m, add_comm] using hcard
      have hcount : #J.edgeFinset = #G.edgeFinset - G.degree v := by
        rw [← iso.card_edgeFinset_eq, G.card_edgeFinset_induce_compl_singleton,
          G.card_edgeFinset_deleteIncidenceSet]
      have hsub : G.degree v ≤ #G.edgeFinset := by
        rw [← G.card_incidenceFinset_eq_degree]
        exact card_le_card (by
          intro e he
          exact (mem_edgeFinset).2 (G.incidenceSet_subset v ((G.mem_incidenceFinset v e).mp he)))
      have hm' : (m : ℝ) + 1 = n := by exact_mod_cast hm
      have hJ : t * m < #J.edgeFinset := by
        rw [hcount, Nat.cast_sub hsub]
        nlinarith only [h, hv, congrArg (t * ·) hm']
      obtain ⟨k, C, f, hk, hf, deg⟩ := ih m (by omega) J hJ
      let e : J →g G := (Copy.induce G S).toHom.comp iso.symm.toHom
      refine ⟨k, C, e.comp f, hk,
        Subtype.val_injective.comp (iso.symm.injective.comp hf), fun w => ⟨(deg w).1, ?_⟩⟩
      apply (deg w).2.trans
      rw [← iso.symm.degree_eq]
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      apply Finset.card_le_card_of_injOn Subtype.val
      · intro x hx
        exact (G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hx)
      · exact Subtype.val_injective.injOn

-- An integer matrix with equal marginals can be thinned using Hall’s theorem.

private lemma permutationInSupport {V : Type} [Fintype V] (A : V → V → ℕ) {D : ℕ}
    (hD : 0 < D) (hr : ∀ v, ∑ w, A v w = D) (hc : ∀ w, ∑ v, A v w = D) :
    ∃ σ : Equiv.Perm V, ∀ v, 0 < A v (σ v) := by
  classical
  let f (v : V) := univ.filter fun w => 0 < A v w
  have hf (S : Finset V) : #S ≤ #(S.biUnion f) := by
    apply Nat.le_of_mul_le_mul_right _ hD
    have hr' (v : V) : ∑ w ∈ f v, A v w = D := by
      rw [← hr v]
      apply sum_subset (filter_subset _ _)
      intro w _ hw
      have : ¬ 0 < A v w := by simpa [f] using hw
      omega
    calc
      #S * D = ∑ v ∈ S, ∑ w ∈ f v, A v w := by simp [hr']
      _ ≤ ∑ v ∈ S, ∑ w ∈ S.biUnion f, A v w :=
        sum_le_sum fun v hv =>
          sum_le_sum_of_subset_of_nonneg (subset_biUnion_of_mem f hv) fun _ _ _ => Nat.zero_le _
      _ ≤ ∑ v : V, ∑ w ∈ S.biUnion f, A v w :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
      _ = #(S.biUnion f) * D := by rw [sum_comm]; simp [hc]
  obtain ⟨g, hgi, hg⟩ := (all_card_le_biUnion_card_iff_exists_injective f).mp hf
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hgi), fun v =>
    (mem_filter.mp (hg v)).2⟩

private noncomputable def matrixWeight {V : Type} [Fintype V] (P : V → V → Prop)
    (A : V → V → ℕ) : ℕ :=
  ∑ v, ∑ w, if P v w then A v w else 0

private lemma matrixWeight_add {V : Type} [Fintype V] (P : V → V → Prop)
    (A B : V → V → ℕ) :
    matrixWeight P (fun v w => A v w + B v w) = matrixWeight P A + matrixWeight P B := by
  unfold matrixWeight
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  split_ifs <;> simp

/-- A square integer matrix with common row and column sum admits an entrywise smaller
matrix with any smaller common sum and at least the corresponding fraction of its weight. -/
private theorem submatrixOfSum {V : Type} [Fintype V] (P : V → V → Prop)
    (A : V → V → ℕ) (D k : ℕ) (hk : k ≤ D)
    (hr : ∀ v, ∑ w, A v w = D) (hc : ∀ w, ∑ v, A v w = D) :
    ∃ B : V → V → ℕ, (∀ v w, B v w ≤ A v w) ∧ (∀ v, ∑ w, B v w = k) ∧
      (∀ w, ∑ v, B v w = k) ∧ k * matrixWeight P A ≤ D * matrixWeight P B := by
  classical
  induction D generalizing A k with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact ⟨A, fun _ _ => le_rfl, hr, hc, by simp⟩
  | succ D ih =>
    by_cases hfull : k = D + 1
    · subst k
      exact ⟨A, fun _ _ => le_rfl, hr, hc, le_rfl⟩
    by_cases hzero : k = 0
    · subst k
      exact ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _, by simp, by simp, by simp⟩
    have hk' : k ≤ D := by omega
    have hD : 0 < D := by omega
    obtain ⟨σ, hσ⟩ := permutationInSupport A (Nat.succ_pos D) hr hc
    let J (v w : V) : ℕ := if σ v = w then 1 else 0
    let A' (v w : V) : ℕ := A v w - J v w
    have hAj (v w : V) : A v w = A' v w + J v w := by
      dsimp [A', J]
      split_ifs with h
      · subst w
        have := hσ v
        omega
      · simp
    have hjr (v : V) : ∑ w, J v w = 1 := by simp [J, eq_comm]
    have hjc (w : V) : ∑ v, J v w = 1 := by
      simp [J, ← σ.eq_symm_apply]
    have hAr (v : V) : ∑ w, A' v w = D := by
      have h := hr v
      conv_lhs at h => enter [2, w]; rw [hAj]
      rw [sum_add_distrib, hjr] at h
      omega
    have hAc (w : V) : ∑ v, A' v w = D := by
      have h := hc w
      conv_lhs at h => enter [2, v]; rw [hAj]
      rw [sum_add_distrib, hjc] at h
      omega
    have hW : matrixWeight P A = matrixWeight P A' + matrixWeight P J := by
      rw [show A = fun v w => A' v w + J v w from funext fun v => funext (hAj v)]
      exact matrixWeight_add P A' J
    by_cases hsmall : (D + 1) * matrixWeight P J ≤ matrixWeight P A
    · obtain ⟨B, hB, hBr, hBc, hBW⟩ := ih A' k hk' hAr hAc
      refine ⟨B, fun v w => (hB v w).trans (Nat.sub_le ..), hBr, hBc, ?_⟩
      apply Nat.le_of_mul_le_mul_left (c := D) _ hD
      have hs : D * matrixWeight P J ≤ matrixWeight P A' := by
        nlinarith only [hW, hsmall]
      nlinarith only [Nat.mul_le_mul_right (D + 1) hBW, Nat.mul_le_mul_left k hs,
        congrArg (fun x => D * k * x) hW]
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
      obtain ⟨B, hB, hBr, hBc, hBW⟩ := ih A' l (by omega) hAr hAc
      refine ⟨fun v w => B v w + J v w, fun v w => hAj v w ▸ Nat.add_le_add_right (hB v w) _,
        ?_, ?_, ?_⟩
      · intro v
        rw [sum_add_distrib, hBr, hjr]
      · intro w
        rw [sum_add_distrib, hBc, hjc]
      · rw [matrixWeight_add]
        apply Nat.le_of_mul_le_mul_left (c := D) _ hD
        have hs : matrixWeight P A' ≤ D * matrixWeight P J := by
          nlinarith only [hW, not_le.mp hsmall]
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show l + 1 ≤ D + 1 by omega)
        have hprod := congrArg (fun x => x * matrixWeight P A') hj
        have hprod' := congrArg (fun x => x * D * matrixWeight P J) hj
        nlinarith only [Nat.mul_le_mul_right (D + 1) hBW, Nat.mul_le_mul_left j hs,
          congrArg (fun x => D * (l + 1) * x) hW, hprod, hprod']

private lemma degree_eq_sum_adj {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    G.degree v = ∑ w : V, if G.Adj v w then 1 else 0 := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  simp [neighborFinset, Finset.sum_boole]

private lemma capBipartiteDegrees {V : Type} [Fintype V] (G : SimpleGraph V)
    (hb : G.IsBipartite) {D k : ℕ} (hD : ∀ v, G.degree v ≤ D) (hk : k ≤ D) :
    ∃ H ≤ G, (∀ v, H.degree v ≤ k) ∧ k * #G.edgeFinset ≤ D * #H.edgeFinset := by
  classical
  obtain ⟨s, t, part⟩ := hb.exists_isBipartiteWith
  let A (v w : V) : ℕ := (if G.Adj v w then 1 else 0) +
    if v = w then D - G.degree v else 0
  have hsym (v w : V) : A v w = A w v := by
    by_cases h : v = w
    · subst w
      rfl
    · simp [A, h, Ne.symm h, adj_comm]
  have hrow (v : V) : ∑ w, A v w = D := by
    simp only [A, sum_add_distrib, ← degree_eq_sum_adj]
    rw [sum_ite_eq, if_pos (mem_univ _)]
    exact Nat.add_sub_of_le (hD v)
  have hcol (w : V) : ∑ v, A v w = D := by
    simp_rw [hsym _ w, hrow]
  let P (v w : V) := v ∈ s ∧ G.Adj v w
  obtain ⟨B, hB, hBr, hBc, hw⟩ := submatrixOfSum P A D k hk hrow hcol
  let H : SimpleGraph V := {
    Adj v w := G.Adj v w ∧ (if v ∈ s then 0 < B v w else 0 < B w v)
    symm := ⟨fun v w h => by
      refine ⟨h.1.symm, ?_⟩
      rcases part.mem_of_adj h.1 with hst | hts
      · have hn : w ∉ s := fun hws => Set.disjoint_left.mp part.disjoint hws hst.2
        simpa [hst.1, hn] using h.2
      · have hn : v ∉ s := fun hvs => Set.disjoint_left.mp part.disjoint hvs hts.1
        simpa [hts.2, hn] using h.2⟩
    loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩ }
  let : DecidableRel H.Adj := Classical.decRel _
  have hle : H ≤ G := fun _ _ h => h.1
  have hpart : H.IsBipartiteWith s t := ⟨part.disjoint, fun _ _ h => part.mem_of_adj (hle h)⟩
  have hdeg (v : V) : H.degree v ≤ k := by
    rw [degree_eq_sum_adj]
    by_cases hv : v ∈ s
    · rw [← hBr v]
      apply sum_le_sum
      intro w _
      by_cases h : H.Adj v w
      · simpa [h] using Nat.succ_le_of_lt (show 0 < B v w by simpa only [hv, if_true] using h.2)
      · simp [h]
    · rw [← hBc v]
      apply sum_le_sum
      intro w _
      by_cases h : H.Adj v w
      · simpa [h] using Nat.succ_le_of_lt (show 0 < B w v by simpa only [hv, if_false] using h.2)
      · simp [h]
  refine ⟨H, hle, hdeg, ?_⟩
  have hAadj {v w : V} (h : G.Adj v w) : A v w = 1 := by simp [A, h, h.ne]
  have hsf : s.toFinset = (univ : Finset V).filter fun v => v ∈ s := by
    ext v
    simp
  have hGweight : matrixWeight P A = #G.edgeFinset := by
    rw [← isBipartiteWith_sum_degrees_eq_card_edges
      (s := s.toFinset) (t := t.toFinset) (by simpa using part)]
    rw [hsf, sum_filter]
    unfold matrixWeight
    apply sum_congr rfl
    intro v _
    by_cases hv : v ∈ s
    · simp only [P, hv, true_and, if_true, degree_eq_sum_adj]
      exact sum_congr rfl fun w _ => by by_cases h : G.Adj v w <;> simp [h, hAadj]
    · simp [P, hv]
  have hHweight : matrixWeight P B = #H.edgeFinset := by
    rw [← isBipartiteWith_sum_degrees_eq_card_edges
      (s := s.toFinset) (t := t.toFinset) (by simpa using hpart)]
    rw [hsf, sum_filter]
    unfold matrixWeight
    apply sum_congr rfl
    intro v _
    by_cases hv : v ∈ s
    · simp only [P, hv, true_and, if_true, degree_eq_sum_adj]
      apply sum_congr rfl
      intro w _
      by_cases h : G.Adj v w
      · have hb1 := (hB v w).trans_eq (hAadj h)
        by_cases hpos : 0 < B v w
        · have heq : B v w = 1 := by omega
          simp [H, h, hv, heq]
        · have heq : B v w = 0 := by omega
          simp [H, h, hv, heq]
      · simp [H, h]
    · simp [P, hv]
  simpa only [hGweight, hHweight] using hw

/-- The nonzero variables of a Chevalley--Warning solution pick edges whose degrees
are all divisible by the prime. -/
private theorem primeDivisibleSubgraph {V : Type} [Fintype V] (G : SimpleGraph V)
    {p : ℕ} (hp : p.Prime) (he : (p - 1) * Fintype.card V < #G.edgeFinset) :
    ∃ H ≤ G, (∃ v w, H.Adj v w) ∧ ∀ v, p ∣ H.degree v := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let σ := G.edgeSet
  let F (v : V) : MvPolynomial σ (ZMod p) :=
    ∑ e : σ, if v ∈ e.val then MvPolynomial.X e ^ (p - 1) else 0
  have hcard : Fintype.card σ = #G.edgeFinset := by simp [σ, edgeFinset]
  have hdeg (v : V) : (F v).totalDegree ≤ p - 1 := by
    unfold F
    apply MvPolynomial.totalDegree_finsetSum_le
    intro e _
    split_ifs
    · simp [MvPolynomial.totalDegree_X_pow]
    · simp
  have hsol := char_dvd_card_solutions_of_sum_lt p
    (s := (univ : Finset V)) (f := F)
    ((sum_le_sum (fun v _ => hdeg v)).trans_lt (by simpa [hcard, mul_comm] using he))
  let Z := {g : σ → ZMod p // ∀ v ∈ (univ : Finset V), MvPolynomial.eval g (F v) = 0}
  have hz : (fun _ : σ => (0 : ZMod p)) ∈
      {g : σ → ZMod p | ∀ v ∈ (univ : Finset V), MvPolynomial.eval g (F v) = 0} := by
    intro v _
    have hp' : p - 1 ≠ 0 := by have := hp.two_le; omega
    simp [F, map_sum, apply_ite, zero_pow hp']
  obtain ⟨g, hg⟩ : ∃ g : Z, ∃ e, g.val e ≠ 0 := by
    by_contra! hn
    let : Unique Z := ⟨⟨⟨fun _ => 0, hz⟩⟩, fun g => Subtype.ext (funext (hn g))⟩
    have hdvd : p ∣ Fintype.card Z := by
      convert hsol using 2
    rw [Fintype.card_unique] at hdvd
    exact hp.ne_one (Nat.dvd_one.mp hdvd)
  let E : Set (Sym2 V) := {e | ∃ he : e ∈ G.edgeSet, g.val ⟨e, he⟩ ≠ 0}
  let H := SimpleGraph.fromEdgeSet E
  let : DecidableRel H.Adj := Classical.decRel _
  have hEG : E ⊆ G.edgeSet := fun _ h => h.choose
  have hE : H.edgeSet = E := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
    exact Set.disjoint_left.mpr fun e he hd => (G.edgeSet_subset_compl_diagSet (hEG he)) hd
  have hHG : H ≤ G := fun v w h => (G.mem_edgeSet).mp (hEG (hE ▸ (H.mem_edgeSet).mpr h))
  refine ⟨H, hHG, ?_, ?_⟩
  · obtain ⟨e, he⟩ := hg
    have hh : e.val ∈ H.edgeSet := by rw [hE]; exact ⟨e.property, he⟩
    generalize heq : e.val = z at hh
    induction z using Sym2.inductionOn with
    | _ v w => exact ⟨v, w, (H.mem_edgeSet).mp hh⟩
  · intro v
    let S : Finset σ := univ.filter fun e => v ∈ e.val ∧ g.val e ≠ 0
    have hS : S.image Subtype.val = H.incidenceFinset v := by
      ext e
      rw [mem_image, H.mem_incidenceFinset]
      change _ ↔ e ∈ H.edgeSet ∧ v ∈ e
      rw [hE]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have h := (mem_filter.mp hu).2
        exact ⟨⟨u.property, h.2⟩, h.1⟩
      · rintro ⟨⟨he, hne⟩, hv⟩
        exact ⟨⟨e, he⟩, mem_filter.mpr ⟨mem_univ _, hv, hne⟩, rfl⟩
    have hc : #S = H.degree v := by
      rw [← card_image_of_injective S Subtype.val_injective, hS, card_incidenceFinset_eq_degree]
    have hev : MvPolynomial.eval g.val (F v) = (#S : ZMod p) := by
      simp only [F, map_sum, apply_ite, map_zero]
      rw [show (#S : ZMod p) = ∑ e : σ, if v ∈ e.val ∧ g.val e ≠ 0 then 1 else 0 by
        simp [S, sum_boole]]
      apply sum_congr rfl
      intro e _
      by_cases hv : v ∈ e.val
      · by_cases hf : g.val e = 0
        · have hp' : p - 1 ≠ 0 := by have := hp.two_le; omega
          simp [hv, hf, zero_pow hp']
        · simp [hv, hf, ZMod.pow_card_sub_one_eq_one hf]
      · simp [hv]
    have hdv : p ∣ #S := (CharP.cast_eq_zero_iff (ZMod p) p _).mp
      (hev.symm.trans (g.property v (mem_univ _)))
    exact hc ▸ hdv

private theorem regularFromNearlyRegular {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n)
    (hb : G.IsBipartite) {D L : ℕ} (hL : 0 < L) (hDL : 16 * L ≤ D)
    (hmax : ∀ v, G.degree v ≤ D)
    (havg : (D - L) * n ≤ 2 * #G.edgeFinset) :
    ∃ (m d : ℕ) (H : SimpleGraph (Fin m)),
      0 < m ∧ H ⊑ G ∧ H.IsRegularOfDegree d ∧ (D : ℝ) / (16 * L) ≤ d := by
  classical
  let q := D / (8 * L)
  have hq : 2 ≤ q := (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith only [hDL])
  obtain ⟨p, hp, hqp, hpq⟩ := Nat.exists_prime_lt_and_le_two_mul q (by omega)
  let k := 2 * p - 1
  have hqD : q * (8 * L) ≤ D := Nat.div_mul_le_self ..
  have hDq : D < (q + 1) * (8 * L) := by
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have hkp : k * L < D := by
    have h := Nat.mul_le_mul_right L hpq
    have hh : k ≤ 2 * p := Nat.sub_le ..
    have := Nat.mul_le_mul_right L hh
    nlinarith only [h, hh, this, hqD, show 0 < q * L by positivity]
  have hkD : k ≤ D := by
    have := Nat.le_mul_of_pos_right k hL
    omega
  obtain ⟨T, hTG, htmax, htcount⟩ := capBipartiteDegrees G hb hmax hkD
  have ht : (p - 1) * Fintype.card (Fin n) < #T.edgeFinset := by
    rw [Fintype.card_fin]
    by_contra! hc
    have he := Nat.mul_le_mul_right k havg
    have hh := Nat.mul_le_mul_left D (Nat.mul_le_mul_left 2 hc)
    have hcount := Nat.mul_le_mul_left 2 htcount
    have hsub : D - L + L = D := Nat.sub_add_cancel (by omega)
    have hks : 2 * (p - 1) + 1 = k := by dsimp [k]; omega
    have hlt := Nat.mul_lt_mul_of_pos_right hkp hn
    nlinarith only [he, hh, hcount, hlt, congrArg (fun x => x * n * k) hsub,
      congrArg (fun x => D * x * n) hks]
  obtain ⟨J, hJT, ⟨v, w, hvw⟩, hdiv⟩ := primeDivisibleSubgraph T hp ht
  let S := J.support
  let B := J.induce S
  let m := Fintype.card S
  let Y := B.overFin (rfl : Fintype.card S = m)
  let iso : B ≃g Y := B.overFinIso rfl
  have hnonempty : 0 < m := Fintype.card_pos_iff.mpr ⟨⟨v, (J.mem_support).mpr ⟨w, hvw⟩⟩⟩
  have hreg : Y.IsRegularOfDegree p := by
    intro z
    rw [← iso.symm.degree_eq, degree_induce_support]
    let u := iso.symm z
    change J.degree u.val = p
    have hpos : 0 < J.degree u.val := (J.degree_pos_iff_mem_support u.val).mpr u.property
    have hu : J.degree u.val ≤ k := (degree_le_of_le hJT).trans (htmax _)
    obtain ⟨r, hr⟩ := hdiv u.val
    have hr1 : r = 1 := by
      have hp0 := hp.pos
      by_contra hne
      have hr2 : 2 ≤ r := by
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · simp at hr; omega
        · omega
      have hm := Nat.mul_le_mul_left p hr2
      dsimp [k] at hu
      omega
    simp [hr, hr1]
  refine ⟨m, p, Y, hnonempty, ?_, hreg, ?_⟩
  · exact iso.symm.isContained.trans ((show B ⊑ J from ⟨Copy.induce J S⟩).trans
      (IsContained.of_le (hJT.trans hTG)))
  · apply (div_le_iff₀ (by positivity : 0 < 16 * (L : ℝ))).mpr
    have hnat : D ≤ p * (16 * L) := by
      have h := Nat.mul_le_mul_right (8 * L) (show q + 1 ≤ p by omega)
      have := Nat.mul_le_mul_left p (show 8 * L ≤ 16 * L by omega)
      omega
    exact_mod_cast hnat


-- Finite product weights for independent Bernoulli variables.

private def bernoulliWeight (p : ℝ) (x : Bool) : ℝ := if x then p else 1 - p

private noncomputable def expectation {I : Type*} [Fintype I] (p : I → ℝ)
    (F : (I → Bool) → ℝ) : ℝ :=
  ∑ x, (∏ i, bernoulliWeight (p i) (x i)) * F x

private lemma expectation_mono {I : Type*} [Fintype I] (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) {F G : (I → Bool) → ℝ} (h : ∀ x, F x ≤ G x) :
    expectation p F ≤ expectation p G := by
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left (h x)
  exact prod_nonneg fun i _ => by cases x i <;> simp [bernoulliWeight, (hp i).1, (hp i).2]

private lemma expectation_prod {I : Type*} [Fintype I] (p : I → ℝ)
    (F : I → Bool → ℝ) :
    expectation p (fun x => ∏ i, F i (x i)) =
      ∏ i, (bernoulliWeight (p i) false * F i false +
        bernoulliWeight (p i) true * F i true) := by
  unfold expectation
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => bernoulliWeight (p i) b * F i b)]
  simp [add_comm]

private lemma expectation_scale {I : Type*} [Fintype I] (p : I → ℝ)
    (a : ℝ) (F : (I → Bool) → ℝ) :
    expectation p (fun x => a * F x) = a * expectation p F := by
  unfold expectation
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  ring

private lemma expectation_add {I : Type*} [Fintype I] (p : I → ℝ)
    (F G : (I → Bool) → ℝ) :
    expectation p (fun x => F x + G x) = expectation p F + expectation p G := by
  simp only [expectation, mul_add, sum_add_distrib]

private lemma expectation_sum {I J : Type*} [Fintype I] (p : I → ℝ)
    (s : Finset J) (F : J → (I → Bool) → ℝ) :
    expectation p (fun x => ∑ j ∈ s, F j x) = ∑ j ∈ s, expectation p (F j) := by
  simp only [expectation, mul_sum]
  exact sum_comm

private lemma expectation_one {I : Type*} [Fintype I] (p : I → ℝ) :
    expectation p (fun _ => 1) = 1 := by
  simpa [bernoulliWeight] using expectation_prod p fun _ _ => 1

private lemma expectation_const {I : Type*} [Fintype I] (p : I → ℝ) (a : ℝ) :
    expectation p (fun _ => a) = a := by
  simpa [expectation_one] using expectation_scale p a fun _ => 1

private lemma expectation_prod_image {I J : Type*} [Fintype I] (p : I → ℝ)
    (s : Finset J) (f : J → I) (hf : Set.InjOn f (s : Set J)) (F : J → Bool → ℝ) :
    expectation p (fun x => ∏ j ∈ s, F j (x (f j))) =
      ∏ j ∈ s, ((1 - p (f j)) * F j false + p (f j) * F j true) := by
  classical
  let F' (i : I) (b : Bool) : ℝ := if h : ∃ j ∈ s, f j = i then F h.choose b else 1
  have heq (j : J) (hj : j ∈ s) (b : Bool) : F' (f j) b = F j b := by
    have h : ∃ k ∈ s, f k = f j := ⟨j, hj, rfl⟩
    dsimp [F']
    rw [dif_pos h, hf h.choose_spec.1 hj h.choose_spec.2]
  have hnot (i : I) (hi : i ∉ s.image f) (b : Bool) : F' i b = 1 := by
    exact dif_neg (by simpa only [mem_image] using hi)
  have hprod (x : I → Bool) : (∏ j ∈ s, F j (x (f j))) = ∏ i, F' i (x i) := by
    rw [← prod_subset (s₁ := s.image f) (s₂ := univ) (subset_univ _) (fun i _ hi => hnot i hi _),
      prod_image (fun _ hj _ hk hh => hf hj hk hh)]
    exact prod_congr rfl fun j hj => (heq j hj _).symm
  simp_rw [hprod, expectation_prod]
  rw [← prod_subset (s₁ := s.image f) (s₂ := univ) (subset_univ _) (fun i _ hi => by
    simp [bernoulliWeight, hnot i hi]), prod_image (fun _ hj _ hk hh => hf hj hk hh)]
  apply prod_congr rfl
  intro j hj
  simp [bernoulliWeight, heq j hj]

private lemma expectation_eval {I : Type*} [Fintype I] (p : I → ℝ)
    (i : I) (F : Bool → ℝ) :
    expectation p (fun x => F (x i)) = (1 - p i) * F false + p i * F true := by
  simpa using expectation_prod_image p ({i} : Finset I) id (fun _ _ _ _ h => h) fun _ => F

private lemma exp_quadratic {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.exp_bound hx (n := 2) (by decide)
  have h' := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at h'
  nlinarith [sq_nonneg x]

private noncomputable def expectation₂ {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (F : (I → Bool) → (J → Bool) → ℝ) : ℝ :=
  expectation p (fun x => expectation q (F x))

private lemma expectation₂_mono {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1)
    {F G : (I → Bool) → (J → Bool) → ℝ} (h : ∀ x y, F x y ≤ G x y) :
    expectation₂ p q F ≤ expectation₂ p q G :=
  expectation_mono p hp fun x => expectation_mono q hq (h x)

private lemma expectation₂_scale {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (a : ℝ) (F : (I → Bool) → (J → Bool) → ℝ) :
    expectation₂ p q (fun x y => a * F x y) = a * expectation₂ p q F := by
  simp only [expectation₂, expectation_scale]

private lemma expectation₂_add {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (F G : (I → Bool) → (J → Bool) → ℝ) :
    expectation₂ p q (fun x y => F x y + G x y) =
      expectation₂ p q F + expectation₂ p q G := by
  simp only [expectation₂, expectation_add]

private lemma expectation₂_sum {I J K : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (s : Finset K)
    (F : K → (I → Bool) → (J → Bool) → ℝ) :
    expectation₂ p q (fun x y => ∑ j ∈ s, F j x y) =
      ∑ j ∈ s, expectation₂ p q (F j) := by
  simp only [expectation₂, expectation_sum]

private lemma expectation₂_eval {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (i : I) (a : ℝ) :
    expectation₂ p q (fun x _ => if x i then a else 0) = p i * a := by
  unfold expectation₂
  simp_rw [expectation_const]
  simpa using expectation_eval p i (fun b => if b then a else 0)

private lemma exists_le_of_expectation₂ {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1)
    (A B : (I → Bool) → (J → Bool) → ℝ) (K : ℝ) (hA : ∀ x y, 0 ≤ A x y)
    (hB : ∀ x y, 0 ≤ B x y) (hpos : 0 < expectation₂ p q B)
    (hav : expectation₂ p q A ≤ K * expectation₂ p q B) :
    ∃ x y, 0 < B x y ∧ A x y ≤ K * B x y := by
  classical
  let W (xy : (I → Bool) × (J → Bool)) :=
    (∏ i, bernoulliWeight (p i) (xy.1 i)) * ∏ j, bernoulliWeight (q j) (xy.2 j)
  have hW (xy) : 0 ≤ W xy := by
    apply mul_nonneg <;> apply prod_nonneg
    · intro i _
      cases xy.1 i <;> simp [bernoulliWeight, (hp i).1, (hp i).2]
    · intro j _
      cases xy.2 j <;> simp [bernoulliWeight, (hq j).1, (hq j).2]
  have hev (F : (I → Bool) → (J → Bool) → ℝ) :
      expectation₂ p q F = ∑ xy, W xy * F xy.1 xy.2 := by
    unfold expectation₂ expectation
    rw [Fintype.sum_prod_type]
    simp_rw [mul_sum, W, mul_assoc]
  rw [hev B] at hpos
  rw [hev A, hev B, mul_sum] at hav
  have hex : ∃ xy, 0 < W xy * B xy.1 xy.2 := by
    by_contra! h
    exact (not_le_of_gt hpos) (sum_nonpos fun xy _ => h xy)
  obtain ⟨xy, hxy⟩ := hex
  have hw : 0 < W xy := by
    by_contra! h
    rw [le_antisymm h (hW xy), zero_mul] at hxy
    exact (lt_irrefl _ hxy)
  have hb : 0 < B xy.1 xy.2 := pos_of_mul_pos_right hxy (hW xy)
  by_contra! h
  have hle (x : (I → Bool) × (J → Bool)) :
      K * (W x * B x.1 x.2) ≤ W x * A x.1 x.2 := by
    rw [mul_left_comm K]
    apply mul_le_mul_of_nonneg_left _ (hW x)
    rcases (hB x.1 x.2).eq_or_lt with hz | hp
    · rw [← hz, mul_zero]
      exact hA x.1 x.2
    · exact (h x.1 x.2 hp).le
  have hlt : K * (W xy * B xy.1 xy.2) < W xy * A xy.1 xy.2 := by
    rw [mul_left_comm K]
    exact mul_lt_mul_of_pos_left (h xy.1 xy.2 hb) hw
  exact (not_lt_of_ge hav) (sum_lt_sum (fun x _ => hle x) ⟨xy, mem_univ _, hlt⟩)

private noncomputable def missing {I J K : Type*} (s : Finset K) (f : K → I) (g : K → J)
    (x : I → Bool) (y : J → Bool) : ℝ :=
  ∑ j ∈ s, if x (f j) && y (g j) then 0 else 1

private lemma expectation_exp_missing {I J K : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (s : Finset K) (f : K → I) (g : K → J)
    (hf : Set.InjOn f (s : Set K)) (hg : Set.InjOn g (s : Set K)) (a : ℝ) :
    expectation₂ p q (fun x y => Real.exp (a * missing s f g x y)) =
      ∏ j ∈ s, (1 + (1 - p (f j) * q (g j)) * (Real.exp a - 1)) := by
  unfold missing expectation₂
  simp_rw [mul_sum, Real.exp_sum]
  have hex (x : I → Bool) := expectation_prod_image q s g hg
    (fun j b => Real.exp (a * if x (f j) && b then 0 else 1))
  simp_rw [hex]
  rw [expectation_prod_image p s f hf
    (fun j b => (1 - q (g j)) * Real.exp (a * if b && false then 0 else 1) +
      q (g j) * Real.exp (a * if b && true then 0 else 1))]
  apply prod_congr rfl
  intro j _
  simp
  ring

private lemma expectation_excess {I J K : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset K) (f : K → I) (g : K → J)
    (hf : Set.InjOn f (s : Set K)) (hg : Set.InjOn g (s : Set K)) {R gap : ℝ}
    (hR : 1 ≤ R) (hgap : 0 < gap) (z : ℝ) (hz : z = 1 ∨ z = -1)
    (hμ : (∑ j ∈ s, (1 - p (f j) * q (g j))) ≤ 2 * gap) :
    expectation₂ p q (fun x y => max 0
      (z * (missing s f g x y - (∑ j ∈ s, (1 - p (f j) * q (g j)))) - gap / (2 * R))) ≤
      256 * R ^ 3 / gap := by
  let μ := ∑ j ∈ s, (1 - p (f j) * q (g j))
  let t := 1 / (8 * R)
  have hRp : 0 < R := by linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have hza : |z| = 1 := by rcases hz with rfl | rfl <;> norm_num
  have hzz : z ^ 2 = 1 := by rcases hz with rfl | rfl <;> norm_num
  have ha : |z * t| ≤ 1 := by
    rw [abs_mul, hza, one_mul, abs_of_pos ht]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hpp (j : K) : 0 ≤ 1 - p (f j) * q (g j) :=
    sub_nonneg.mpr (mul_le_one₀ (hp _).2 (hq _).1 (hq _).2)
  have hpp' (j : K) : 1 - p (f j) * q (g j) ≤ 1 :=
    sub_le_self _ (mul_nonneg (hp _).1 (hq _).1)
  have hμ0 : 0 ≤ μ := sum_nonneg fun j _ => hpp j
  have hμ' : μ ≤ 2 * gap := hμ
  have hmom : expectation₂ p q (fun x y => Real.exp ((z * t) * missing s f g x y)) ≤
      Real.exp (μ * (Real.exp (z * t) - 1)) := by
    rw [expectation_exp_missing p q s f g hf hg]
    dsimp [μ]
    rw [sum_mul, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro j _
      have h := mul_nonneg (hpp j) (Real.exp_pos (z * t)).le
      linarith [hpp' j]
    · intro j _
      have h := Real.add_one_le_exp ((1 - p (f j) * q (g j)) * (Real.exp (z * t) - 1))
      linarith
  let u (x : I → Bool) (y : J → Bool) := z * (missing s f g x y - μ) - gap / (2 * R)
  have hu (x) (y) : max 0 (u x y) ≤ (1 / t) * Real.exp (t * u x y) := by
    apply max_le (by positivity)
    have h := Real.add_one_le_exp (t * u x y)
    calc
      u x y ≤ Real.exp (t * u x y) / t :=
        (le_div_iff₀ ht).mpr (by linarith [mul_comm t (u x y)])
      _ = _ := by ring
  change expectation₂ p q (fun x y => max 0 (u x y)) ≤ _
  refine (expectation₂_mono p q hp hq hu).trans ?_
  rw [expectation₂_scale]
  have hexp (x) (y) : Real.exp (t * u x y) =
      Real.exp (-(z * t) * μ - t * (gap / (2 * R))) *
        Real.exp ((z * t) * missing s f g x y) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [u]
    ring
  simp_rw [hexp, expectation₂_scale]
  have he := mul_le_mul_of_nonneg_left hmom (Real.exp_pos (-(z * t) * μ - t * (gap / (2 * R)))).le
  rw [← Real.exp_add] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  have hquad := mul_le_mul_of_nonneg_left (exp_quadratic ha) hμ0
  rw [mul_pow, hzz, one_mul] at hquad
  have ht2 : t ^ 2 * (2 * gap) - t * (gap / (2 * R)) = -(gap / (32 * R ^ 2)) := by
    dsimp [t]
    field_simp
    ring
  have hbound : -(z * t) * μ - t * (gap / (2 * R)) +
      μ * (Real.exp (z * t) - 1) ≤ -(gap / (32 * R ^ 2)) := by
    rw [← ht2]
    nlinarith only [hquad, mul_le_mul_of_nonneg_left hμ' (sq_nonneg t)]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbound) (by positivity)).trans ?_
  let v := gap / (32 * R ^ 2)
  have hv : 0 < v := by dsimp [v]; positivity
  have hleft := Real.mul_exp_neg_le_exp_neg_one v
  have hright : Real.exp (-1) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by norm_num)
  have hfin : Real.exp (-v) ≤ 1 / v := (le_div_iff₀ hv).mpr (by linarith [hleft.trans hright])
  refine (mul_le_mul_of_nonneg_left hfin (by positivity)).trans_eq ?_
  dsimp [t, v]
  field_simp
  ring

private theorem trimDegrees {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    ∃ H ≤ G, (∀ v, H.degree v ≤ k) ∧
      (∑ v, ((G.degree v : ℝ) - H.degree v)) ≤
        2 * ∑ v, max 0 ((G.degree v : ℝ) - k) := by
  classical
  have hex (v : V) : ∃ s ⊆ G.incidenceFinset v, #s = G.degree v - k :=
    exists_subset_card_eq (by rw [card_incidenceFinset_eq_degree]; exact Nat.sub_le ..)
  choose s hs hsc using hex
  let D := univ.biUnion s
  let H := G.deleteEdges D
  let : DecidableRel H.Adj := Classical.decRel _
  have hD : D ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨v, _, h⟩ := mem_biUnion.mp he
    exact G.incidenceFinset_subset v (hs v h)
  refine ⟨H, deleteEdges_le _, ?_, ?_⟩
  · intro v
    have hsub : H.incidenceFinset v ⊆ G.incidenceFinset v \ s v := by
      intro e he
      simp only [Finset.mem_sdiff, incidenceFinset_eq_filter, mem_filter] at he ⊢
      have hh := he.1
      change e ∈ (G.deleteEdges D).edgeFinset at hh
      rw [edgeFinset_deleteEdges, Finset.mem_sdiff] at hh
      exact ⟨⟨hh.1, he.2⟩, fun h => hh.2 (mem_biUnion.mpr ⟨v, mem_univ _, h⟩)⟩
    have hh := card_le_card hsub
    rw [card_sdiff_of_subset (hs v), card_incidenceFinset_eq_degree, hsc,
      card_incidenceFinset_eq_degree] at hh
    have hh' : H.degree v ≤ G.degree v - (G.degree v - k) := hh
    omega
  · have hcount : #H.edgeFinset = #G.edgeFinset - #D := by
      have hh := edgeFinset_deleteEdges (G := G) D
      have he : H.edgeFinset = G.edgeFinset \ D := by
        convert hh using 1
      rw [he, card_sdiff_of_subset hD]
    have hcard : (#H.edgeFinset : ℝ) = #G.edgeFinset - #D := by
      rw [hcount, Nat.cast_sub (card_le_card hD)]
    have hG : (∑ v, (G.degree v : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hH : (∑ v, (H.degree v : ℝ)) = 2 * (#H.edgeFinset : ℝ) := by
      exact_mod_cast H.sum_degrees_eq_twice_card_edges
    have hbound : (#D : ℝ) ≤ ∑ v, max 0 ((G.degree v : ℝ) - k) := by
      calc
        _ ≤ ∑ v, (#(s v) : ℝ) := by exact_mod_cast (card_biUnion_le : #D ≤ ∑ v, #(s v))
        _ = _ := by
          apply sum_congr rfl
          intro v _
          rw [hsc]
          by_cases h : k ≤ G.degree v
          · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
          · have hh : G.degree v ≤ k := by omega
            rw [Nat.sub_eq_zero_of_le hh, Nat.cast_zero,
              max_eq_left (sub_nonpos.mpr (by exact_mod_cast hh))]
    rw [sum_sub_distrib, hG, hH, hcard]
    linarith

private def sampleGraph {V : Type} (G : SimpleGraph V)
    (x : V → Bool) (y : Sym2 V → Bool) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ (x v = true ∧ x w = true) ∧ y s(v, w) = true
  symm := ⟨fun v w h => ⟨h.1.symm, ⟨h.2.1.2, h.2.1.1⟩, by
    rw [Sym2.eq_swap]
    exact h.2.2⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

private lemma degree_sampleGraph {V : Type} [Fintype V] (G : SimpleGraph V)
    (x : V → Bool) (y : Sym2 V → Bool) {v : V} (hv : x v = true) :
    ((sampleGraph G x y).degree v : ℝ) =
      G.degree v - missing (G.neighborFinset v) id (fun u => s(v, u)) x y := by
  classical
  have hfin : (sampleGraph G x y).neighborFinset v = (G.neighborFinset v).filter
      fun u => x u = true ∧ y s(v, u) = true := by
    ext u
    rw [(sampleGraph G x y).mem_neighborFinset, mem_filter, G.mem_neighborFinset]
    change G.Adj v u ∧ (x v = true ∧ x u = true) ∧ y s(v, u) = true ↔ _
    simp [hv]
  rw [← card_neighborFinset_eq_degree, hfin, ← card_neighborFinset_eq_degree G v]
  unfold missing
  rw [← sum_boole, show (#(G.neighborFinset v) : ℝ) =
    ∑ _u ∈ G.neighborFinset v, (1 : ℝ) by simp, ← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  cases hx : x u <;> cases y s(v, u) <;> simp [hx]

private lemma sym2_fixed_injective {V : Type} (v : V) :
    Function.Injective (fun w : V => s(v, w)) := by
  intro u w h
  rcases Sym2.eq_iff.mp h with h | h <;> aesop

private noncomputable def totalDeficit {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℝ) :=
  ∑ v, max 0 (d - (G.degree v : ℝ))

/-- If the corrected degree is `r(v) = max d (degree v)`, retain `v` with
probability `r(v)/D` and retain an edge independently with probability
`d^2/(r(u)r(v))`. The expected degree of a retained vertex is at most `d^2/D` and
is at least `d^2/D` after adding its previous deficit. -/
private theorem narrowDegreeInterval {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n)
    {d D R K C : ℝ} (hd : 0 < d) (hgap : 2 * R ≤ D - d) (hR : 1 ≤ R)
    (hK : 1 ≤ K) (hDK : D ≤ K * d) (hmax : ∀ v, (G.degree v : ℝ) ≤ D)
    (hC : 0 ≤ C) (havg : totalDeficit G d ≤ C * n) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)), 0 < m ∧ H ⊑ G ∧
      (∀ v, (H.degree v : ℝ) ≤ d ^ 2 / D + (D - d) / R) ∧
      totalDeficit H (d ^ 2 / D - (D - d) / R) ≤
        (C + 768 * R ^ 3 * K / (D - d)) * m := by
  classical
  let V := Fin n
  let g := D - d
  let w := g / R
  let t := d ^ 2 / D
  let A := ⌊t + w⌋₊
  let r (v : V) := max d (G.degree v : ℝ)
  let f (v : V) := max 0 (d - (G.degree v : ℝ))
  have hg : 0 < g := by dsimp [g]; linarith
  have hD : 0 < D := by dsimp [g] at hg; linarith
  have hRp : 0 < R := by linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have hw : 2 ≤ w := (le_div_iff₀ hRp).mpr hgap
  have hA₁ : (A : ℝ) ≤ t + w := Nat.floor_le (by linarith)
  have hA₂ : t + w / 2 ≤ (A : ℝ) := by
    have h := Nat.lt_floor_add_one (t + w)
    change t + w < (A : ℝ) + 1 at h
    linarith
  have hrd v : d ≤ r v := le_max_left _ _
  have hrD v : r v ≤ D := max_le (by linarith) (hmax v)
  have hrp v : 0 < r v := hd.trans_le (hrd v)
  have hrg v : (G.degree v : ℝ) ≤ r v := le_max_right _ _
  have hfr v : (G.degree v : ℝ) + f v = r v := by
    dsimp [f, r]
    rcases le_total d (G.degree v : ℝ) with h | h
    · simp [max_eq_right h, max_eq_left (sub_nonpos.mpr h)]
    · simp [max_eq_left h, max_eq_right (sub_nonneg.mpr h)]
  let p (v : V) := r v / D
  let q : Sym2 V → ℝ := Sym2.lift ⟨fun v u => d ^ 2 / (r v * r u), by
    intro v u
    change d ^ 2 / (r v * r u) = d ^ 2 / (r u * r v)
    rw [mul_comm (r v)]⟩
  have hq_eval v u : q s(v, u) = d ^ 2 / (r v * r u) := rfl
  have hp v : p v ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(div_pos (hrp v) hD).le, (div_le_one hD).mpr (hrD v)⟩
  have hq e : q e ∈ Set.Icc (0 : ℝ) 1 := by
    induction e using Sym2.inductionOn with
    | _ v u =>
      rw [hq_eval]
      refine ⟨by positivity, (div_le_one (mul_pos (hrp v) (hrp u))).mpr ?_⟩
      rw [pow_two]
      exact mul_le_mul (hrd v) (hrd u) hd.le (hrp v).le
  have hcanc v u : p u * q s(v, u) = t / r v := by
    rw [hq_eval]
    dsimp [p, t]
    field_simp [hD.ne', (hrp v).ne', (hrp u).ne']
  have htr v : t ≤ r v := by
    refine le_trans ?_ (hrd v)
    dsimp [t]
    exact (div_le_iff₀ hD).mpr (by nlinarith [mul_le_mul_of_nonneg_left (le_of_lt (by linarith : d < D)) hd.le])
  let μ (v : V) := ∑ u ∈ G.neighborFinset v, (1 - p u * q s(v, u))
  have hμeq v : μ v = (G.degree v : ℝ) * (1 - t / r v) := by
    simp [μ, hcanc, sum_const, card_neighborFinset_eq_degree]
    ring
  have hμ v : μ v ≤ 2 * g := by
    rw [hμeq]
    calc
      _ ≤ r v * (1 - t / r v) := mul_le_mul_of_nonneg_right (hrg v)
        (sub_nonneg.mpr ((div_le_one (hrp v)).mpr (htr v)))
      _ = r v - t := by field_simp [(hrp v).ne']
      _ ≤ 2 * g := by
        have hsq : 0 ≤ (D - d) ^ 2 := sq_nonneg _
        have hh : 2 * d - D ≤ t :=
          (le_div_iff₀ hD).mpr (by nlinarith only [hsq])
        dsimp [g]
        linarith [hrD v]
  have hmean v : (G.degree v : ℝ) - μ v ≤ t := by
    rw [hμeq]
    have h := mul_le_mul_of_nonneg_right (hrg v) (div_nonneg ht.le (hrp v).le)
    have heq : r v * (t / r v) = t := by field_simp [(hrp v).ne']
    linarith only [h, heq]
  have hmean' v : t ≤ (G.degree v : ℝ) - μ v + f v := by
    rw [hμeq]
    have h := mul_le_mul_of_nonneg_left
      ((div_le_one (hrp v)).mpr (htr v)) (show 0 ≤ f v from le_max_left _ _)
    have heq : ((G.degree v : ℝ) + f v) * (t / r v) = t := by
      rw [hfr v]
      field_simp [(hrp v).ne']
    nlinarith only [h, heq]
  let Z (v : V) (x : V → Bool) (y : Sym2 V → Bool) :=
    missing (G.neighborFinset v) id (fun u => s(v, u)) x y
  let err := 256 * R ^ 3 / g
  have htail (v : V) (z : ℝ) (hz : z = 1 ∨ z = -1) :
      expectation₂ p q (fun x y => max 0 (z * (Z v x y - μ v) - w / 2)) ≤ err := by
    have he : w / 2 = g / (2 * R) := by dsimp [w]; ring
    rw [he]
    exact expectation_excess p q hp hq _ _ _ (fun _ _ _ _ h => h)
      (sym2_fixed_injective v).injOn hR hg z hz (hμ v)
  let low (v : V) (x : V → Bool) (y : Sym2 V → Bool) :=
    if x v then max 0 (t - w - ((sampleGraph G x y).degree v : ℝ)) else 0
  let high (v : V) (x : V → Bool) (y : Sym2 V → Bool) :=
    max 0 (((sampleGraph G x y).degree v : ℝ) - A)
  have hlow v : expectation₂ p q (low v) ≤ p v * f v + err := by
    have hpt (x : V → Bool) (y : Sym2 V → Bool) :
        low v x y ≤ (if x v then f v else 0) +
          max 0 ((1 : ℝ) * (Z v x y - μ v) - w / 2) := by
      dsimp [low]
      split_ifs with h
      · rw [degree_sampleGraph G x y h]
        apply max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
        linarith [hmean' v, le_max_right (0 : ℝ) (1 * (Z v x y - μ v) - w / 2)]
      · simp
    refine (expectation₂_mono p q hp hq hpt).trans ?_
    rw [expectation₂_add, expectation₂_eval]
    exact add_le_add_right (htail v 1 (Or.inl rfl)) _
  have hhigh v : expectation₂ p q (high v) ≤ err := by
    have hpt (x : V → Bool) (y : Sym2 V → Bool) :
        high v x y ≤ max 0 ((-1 : ℝ) * (Z v x y - μ v) - w / 2) := by
      dsimp [high]
      apply max_le (le_max_left _ _)
      by_cases h : x v = true
      · rw [degree_sampleGraph G x y h]
        linarith [hmean v, hA₂, le_max_right (0 : ℝ) (-1 * (Z v x y - μ v) - w / 2)]
      · have hz : (sampleGraph G x y).degree v = 0 := by
          rw [degree_eq_sum_adj]
          simp [sampleGraph, h]
        rw [hz, Nat.cast_zero]
        exact (sub_nonpos.mpr (Nat.cast_nonneg _)).trans (le_max_left _ _)
    exact (expectation₂_mono p q hp hq hpt).trans (htail v (-1) (Or.inr rfl))
  let cost (x : V → Bool) (y : Sym2 V → Bool) := (∑ v, low v x y) + 2 * ∑ v, high v x y
  let count (x : V → Bool) (_ : Sym2 V → Bool) := ∑ v : V, if x v then (1 : ℝ) else 0
  have hcpos x y : 0 ≤ cost x y := by
    apply add_nonneg
    · apply sum_nonneg
      intro v _
      dsimp [low]
      split_ifs <;> positivity
    · exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => le_max_left _ _)
  have hcount x y : 0 ≤ count x y := by
    apply sum_nonneg
    intro _ _
    split_ifs <;> norm_num
  have hexcount : expectation₂ p q count = ∑ v, p v := by
    simp only [count, expectation₂_sum, expectation₂_eval, mul_one]
  let pmin := d / D
  have hpmin : 0 < pmin := div_pos hd hD
  have hpminle v : pmin ≤ p v := div_le_div_of_nonneg_right (hrd v) hD.le
  have hpf v : p v * f v = pmin * f v := by
    rcases le_total d (G.degree v : ℝ) with h | h
    · simp [f, max_eq_left (sub_nonpos.mpr h)]
    · simp [p, pmin, r, max_eq_left h]
  have hcountle : pmin * n ≤ expectation₂ p q count := by
    rw [hexcount]
    calc
      _ = ∑ _v : V, pmin := by simp [V, mul_comm]
      _ ≤ _ := sum_le_sum fun v _ => hpminle v
  have hcost : expectation₂ p q cost ≤ (C + 768 * R ^ 3 * K / g) * expectation₂ p q count := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hz : 1 ≤ pmin * K := by
      dsimp [pmin]
      rw [div_mul_eq_mul_div, le_div_iff₀ hD, one_mul, mul_comm]
      exact hDK
    have hnon : 0 ≤ err := by dsimp [err]; positivity
    have herr : 3 * err ≤ pmin * (768 * R ^ 3 * K / g) := by
      calc
        _ ≤ 3 * err * (pmin * K) := le_mul_of_one_le_right (by positivity) hz
        _ = _ := by dsimp [err]; ring
    simp only [cost, expectation₂_add, expectation₂_scale, expectation₂_sum]
    calc
      _ ≤ (∑ v, (p v * f v + err)) + 2 * ∑ _v : V, err :=
        add_le_add (sum_le_sum fun v _ => hlow v)
          (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => hhigh v) (by norm_num))
      _ = pmin * totalDeficit G d + 3 * err * n := by
        simp [hpf, sum_add_distrib, ← mul_sum, totalDeficit, f, V]
        ring
      _ ≤ pmin * (C * n) + (pmin * (768 * R ^ 3 * K / g)) * n :=
        add_le_add (mul_le_mul_of_nonneg_left havg hpmin.le) (mul_le_mul_of_nonneg_right herr hn'.le)
      _ = (C + 768 * R ^ 3 * K / g) * (pmin * n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcountle (by positivity)
  obtain ⟨x, y, hxy, hchoose⟩ := exists_le_of_expectation₂ p q hp hq cost count
    (C + 768 * R ^ 3 * K / g) hcpos hcount
    ((mul_pos hpmin (by exact_mod_cast hn)).trans_le hcountle) hcost
  let S : Finset V := univ.filter fun v => x v = true
  let J := sampleGraph G x y
  have hcard : count x y = (#S : ℝ) := by simp [count, S, sum_boole]
  obtain ⟨B, hBJ, hBA, hsum⟩ := trimDegrees J A
  have hsub : B.support ⊆ (S : Set V) := by
    intro v hv
    obtain ⟨u, hu⟩ := B.mem_support.mp hv
    exact mem_filter.mpr ⟨mem_univ _, (hBJ hu).2.1.1⟩
  let M := B.induce (S : Set V)
  let m := #S
  let iso : M ≃g M.overFin (Fintype.card_coe S) := M.overFinIso (Fintype.card_coe S)
  have hMdeg (u : (S : Set V)) : M.degree u = B.degree u.val := by
    rw [← degree_induce_of_support_subset hsub u]
    unfold SimpleGraph.degree
    apply congrArg Finset.card
    ext v
    simp only [mem_neighborFinset]
    rfl
  refine ⟨m, M.overFin (Fintype.card_coe S), ?_, ?_, ?_, ?_⟩
  · rw [hcard] at hxy
    exact_mod_cast hxy
  · exact iso.symm.isContained.trans ((show M ⊑ B from ⟨Copy.induce B _⟩).trans
      (IsContained.of_le (hBJ.trans (show J ≤ G from fun _ _ h => h.1))))
  · intro v
    have he := (iso.symm.degree_eq v).symm.trans (hMdeg (iso.symm v))
    rw [he]
    exact (by exact_mod_cast hBA (iso.symm v).val : (B.degree (iso.symm v).val : ℝ) ≤ A).trans hA₁
  · have hEq : totalDeficit (M.overFin (Fintype.card_coe S)) (t - w) =
        ∑ v ∈ S, max 0 (t - w - (B.degree v : ℝ)) := by
      unfold totalDeficit
      calc
        _ = ∑ u : (S : Set V), max 0 (t - w - ((M.overFin (Fintype.card_coe S)).degree (iso u) : ℝ)) :=
          (iso.toEquiv.sum_comp (fun v => max 0 (t - w - ((M.overFin (Fintype.card_coe S)).degree v : ℝ)))).symm
        _ = _ := by
          rw [← Finset.sum_attach S]
          apply sum_congr rfl
          intro u _
          rw [iso.degree_eq u]
          rw [hMdeg u]
    change totalDeficit (M.overFin (Fintype.card_coe S)) (t - w) ≤ _
    rw [hEq]
    have hmono (v : V) : 0 ≤ (J.degree v : ℝ) - B.degree v :=
      sub_nonneg.mpr (by exact_mod_cast (show B.degree v ≤ J.degree v from degree_le_of_le hBJ))
    have huh (v : V) (hv : v ∈ S) :
        max 0 (t - w - (B.degree v : ℝ)) ≤
          low v x y + ((J.degree v : ℝ) - B.degree v) := by
      have hx := (mem_filter.mp hv).2
      simp only [low, hx, if_true]
      apply max_le (add_nonneg (le_max_left _ _) (hmono v))
      have hh := le_max_right 0 (t - w - (J.degree v : ℝ))
      change t - w - (B.degree v : ℝ) ≤ max 0 (t - w - (J.degree v : ℝ)) + _
      linarith
    have hlowSum : (∑ v ∈ S, low v x y) ≤ ∑ v, low v x y := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro v _ _
      dsimp [low]
      split_ifs <;> positivity
    have hsum' := (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun v _ _ => hmono v)).trans hsum
    rw [hcard] at hchoose
    calc
      _ ≤ ∑ v ∈ S, (low v x y + ((J.degree v : ℝ) - B.degree v)) := sum_le_sum huh
      _ ≤ cost x y := by rw [sum_add_distrib]; exact add_le_add hlowSum hsum'
      _ ≤ _ := hchoose

private lemma deficitBudget {B R g g' C : ℝ} (hB : 0 ≤ B)
    (hR : 0 < R) (hg : 2 * R ≤ g) (hg' : g' ≤ g / 2)
    (hC : C ≤ B / max g R) :
    C + B / g ≤ B / max g' R := by
  have hp : 0 < g := by linarith
  have hm : 0 < max g' R := hR.trans_le (le_max_right _ _)
  have he : max g' R ≤ g / 2 := max_le hg' (by linarith)
  rw [max_eq_left (show R ≤ g by linarith)] at hC
  calc
    _ ≤ B / g + B / g := add_le_add_left hC _
    _ = B / (g / 2) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left hB hm he

/-- The gap contracts geometrically, and the lower degree minus twice the gap is
nondecreasing. The average deficit allowances are bounded by a constant at termination. -/
private theorem nearRegularIter {R K : ℝ} (hR : 8 ≤ R) (hK : 2 ≤ K) :
    ∀ (j n : ℕ) (G : SimpleGraph (Fin n)) (d D C : ℝ),
      0 < n → d ≤ D → 0 < d - 2 * (D - d) → ⌈D - d⌉₊ ≤ j →
      0 ≤ C → C ≤ 768 * R ^ 3 * K / max (D - d) R →
      (∀ v, (G.degree v : ℝ) ≤ D) → totalDeficit G d ≤ C * n →
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (l u : ℝ),
        0 < m ∧ H ⊑ G ∧ d - 2 * (D - d) ≤ l ∧ l ≤ u ∧ u - l < 2 * R ∧
        (∀ v, (H.degree v : ℝ) ≤ u) ∧ totalDeficit H l ≤ (768 * R ^ 3 * K / R) * m := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro n G d D C hn hdD hd hj hC hbudget hmax havg
    let B := 768 * R ^ 3 * K
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hRp : 0 < R := by linarith
    have hdp : 0 < d := by linarith
    by_cases hgap : D - d < 2 * R
    · refine ⟨n, G, d, D, hn, IsContained.of_le le_rfl, by linarith, hdD, hgap, hmax, ?_⟩
      exact havg.trans (mul_le_mul_of_nonneg_right
        (hbudget.trans (div_le_div_of_nonneg_left hB hRp (le_max_right _ _))) (Nat.cast_nonneg _))
    · have hgap' := le_of_not_gt hgap
      have hDK : D ≤ K * d :=
        (show D ≤ 2 * d by linarith).trans (mul_le_mul_of_nonneg_right hK hdp.le)
      obtain ⟨p, J, hp, hJG, hJmax, hJavg⟩ := narrowDegreeInterval G hn hdp hgap'
        (by linarith) (by linarith) hDK hmax hC havg
      let g := D - d
      have hg : 0 < g := by dsimp [g]; linarith
      let w := g / R
      let l := d ^ 2 / D - w
      let u := d ^ 2 / D + w
      have hw : 0 ≤ w := by dsimp [w]; positivity
      have hl' : l ≤ u := by dsimp [l, u]; linarith
      have hnewg : u - l = 2 * w := by dsimp [u, l]; ring
      have hsmall : u - l ≤ g / 2 := by
        rw [hnewg]
        have h := div_le_div_of_nonneg_left hg.le (by norm_num : (0 : ℝ) < 8) hR
        change w ≤ g / 8 at h
        linarith
      have hlow : d - g ≤ d ^ 2 / D := by
        apply (le_div_iff₀ (show 0 < D by linarith)).mpr
        dsimp [g]
        nlinarith only [sq_nonneg (D - d)]
      have hkeep : d - 2 * g ≤ l - 2 * (u - l) := by
        rw [hnewg]
        have h := div_le_div_of_nonneg_left hg.le (by norm_num : (0 : ℝ) < 8) hR
        change w ≤ g / 8 at h
        dsimp [l]
        linarith
      have hdecline : ⌈u - l⌉₊ < j := by
        have hceil := Nat.ceil_lt_add_one (sub_nonneg.mpr hl')
        have hge := Nat.le_ceil g
        have hlt : (⌈u - l⌉₊ : ℝ) < (⌈g⌉₊ : ℝ) := by
          have hg8 : 2 * R ≤ g := hgap'
          linarith
        exact (by exact_mod_cast hlt : ⌈u - l⌉₊ < ⌈g⌉₊).trans_le hj
      let C' := C + B / g
      have hC' : 0 ≤ C' := add_nonneg hC (div_nonneg hB hg.le)
      have hbud' : C' ≤ B / max (u - l) R := deficitBudget hB hRp hgap' hsmall hbudget
      obtain ⟨m, H, l', u', hm, hHJ, hl', hlu, hlast, hdeg, hdef⟩ :=
        ih _ hdecline p J l u C' hp hl' (hd.trans_le hkeep) le_rfl hC' hbud' hJmax hJavg
      exact ⟨m, H, l', u', hm, hHJ.trans hJG, hkeep.trans hl', hlu, hlast, hdeg, hdef⟩

private theorem regularOfBoundedDegrees (K : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ L : ℝ, 0 < L ∧
      ∀ (n : ℕ), 0 < n → ∀ (G : SimpleGraph (Fin n)) (t : ℝ), L ≤ t →
        G.IsBipartite → (∀ v, t ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ K * t) →
        ∃ (m d : ℕ) (H : SimpleGraph (Fin m)),
          0 < m ∧ H ⊑ G ∧ H.IsRegularOfDegree d ∧ κ * t ≤ d := by
  classical
  let K' := max K 2
  have hK' : 2 ≤ K' := le_max_right _ _
  have hKp : 0 < K' := by linarith
  let R := 100 * K' ^ 2
  have hR : 8 ≤ R := by dsimp [R]; nlinarith [sq_nonneg (K' - 2)]
  have hRp : 0 < R := by linarith
  let B := 768 * R ^ 3 * K'
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let L' := ⌈2 * R + B / R + 2⌉₊
  have hL' := Nat.le_ceil (2 * R + B / R + 2)
  have hL'pos : 0 < L' := by
    have : 0 < (L' : ℝ) :=
      (show 0 < 2 * R + B / R + 2 by positivity).trans_le hL'
    exact_mod_cast this
  let L := max (2 * R) (4 * K' * (16 * (L' : ℝ) + 1))
  let κ := 1 / (64 * K' * (L' : ℝ))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨κ, hκ, L, (by dsimp [L]; positivity), ?_⟩
  intro n hn G t ht bip hdegrees
  have htr : 2 * R ≤ t := (le_max_left _ _).trans ht
  have htpos : 0 < t := by linarith
  let D := K' * t
  let g := D - t
  have hg : 2 * R ≤ g := by
    dsimp [g, D]
    nlinarith only [htr, mul_le_mul_of_nonneg_right hK' htpos.le]
  have hgp : 0 < g := by linarith
  have havg : totalDeficit G t ≤ 0 * n := by
    unfold totalDeficit
    simp [sub_nonpos.mpr (hdegrees _).1]
  have hmax v : (G.degree v : ℝ) ≤ D :=
    (hdegrees v).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) htpos.le)
  obtain ⟨p, J, hp, hJG, hmaxJ, havgJ⟩ := narrowDegreeInterval G hn htpos hg
    (by linarith) (by linarith) (le_refl D) hmax (le_refl 0) havg
  let w := g / R
  let d₁ := t ^ 2 / D - w
  let D₁ := t ^ 2 / D + w
  have hgap : D₁ - d₁ = 2 * w := by dsimp [d₁, D₁]; ring
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hw' : w ≤ t / (100 * K') := by
    dsimp [w, R]
    have he : t / (100 * K') = D / (100 * K' ^ 2) := by
      dsimp [D]
      field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (sub_le_self _ htpos.le) (by positivity)
  have hsmall : D₁ - d₁ ≤ g / 2 := by
    rw [hgap]
    have h := div_le_div_of_nonneg_left hgp.le (by norm_num : (0 : ℝ) < 8) hR
    change w ≤ g / 8 at h
    linarith
  have hstart : t / (2 * K') ≤ d₁ - 2 * (D₁ - d₁) := by
    have hs : t ^ 2 / D = t / K' := by
      dsimp [D]
      field_simp
    have h1 : t / (100 * K') = (t / K') / 100 := by ring
    have h2 : t / (2 * K') = (t / K') / 2 := by ring
    rw [h1] at hw'
    rw [hgap, h2]
    dsimp [d₁]
    rw [hs]
    linarith [div_nonneg htpos.le hKp.le]
  have hbudget : B / g ≤ B / max (D₁ - d₁) R :=
    div_le_div_of_nonneg_left hB (hRp.trans_le (le_max_right _ _))
      (max_le (by linarith) (by linarith))
  have havgJ' : totalDeficit J d₁ ≤ (B / g) * p := by simpa [B, d₁, g, w] using havgJ
  obtain ⟨m, H, l, u, hm, hHJ, hlow, hlu, hgap', hmaxH, havgH⟩ :=
    nearRegularIter hR hK' _ p J d₁ D₁ (B / g) hp (by linarith)
      ((by positivity : 0 < t / (2 * K')).trans_le hstart) le_rfl
      (div_nonneg hB hgp.le) hbudget hmaxJ havgJ'
  let Δ := ⌊u⌋₊
  have hl : t / (2 * K') ≤ l := hstart.trans hlow
  have hlpos : 0 < l := (by positivity : 0 < t / (2 * K')).trans_le hl
  have hu : 0 < u := hlpos.trans_le hlu
  have hΔu : (Δ : ℝ) ≤ u := Nat.floor_le hu.le
  have hufloor : u < (Δ : ℝ) + 1 := Nat.lt_floor_add_one _
  have htlarge : 4 * K' * (16 * (L' : ℝ) + 1) ≤ t := (le_max_right _ _).trans ht
  have ht' : 16 * (L' : ℝ) + 1 ≤ t / (4 * K') := (le_div_iff₀ (by positivity)).mpr
    (by simpa only [mul_comm (16 * (L' : ℝ) + 1)] using htlarge)
  have hhalf : t / (2 * K') = 2 * (t / (4 * K')) := by ring
  have hΔ : t / (4 * K') ≤ (Δ : ℝ) := by
    rw [hhalf] at hl
    linarith
  have hΔL : 16 * L' ≤ Δ := by
    have h : (16 : ℝ) * (L' : ℝ) ≤ Δ := by linarith
    exact_mod_cast h
  have hcard : ((Δ - L' : ℕ) : ℝ) * m ≤ 2 * (#H.edgeFinset : ℝ) := by
    have hsum : l * m ≤ (∑ v, (H.degree v : ℝ)) + totalDeficit H l := by
      unfold totalDeficit
      rw [← sum_add_distrib]
      calc
        _ = ∑ _v : Fin m, l := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun v _ => by linarith [le_max_right (0 : ℝ) (l - H.degree v)]
    have he : (∑ v, (H.degree v : ℝ)) = 2 * (#H.edgeFinset : ℝ) := by
      exact_mod_cast H.sum_degrees_eq_twice_card_edges
    have hL'u : (Δ : ℝ) - L' ≤ l - B / R := by
      change 2 * R + B / R + 2 ≤ (L' : ℝ) at hL'
      linarith
    rw [Nat.cast_sub (by omega : L' ≤ Δ)]
    have hh := mul_le_mul_of_nonneg_right hL'u (Nat.cast_nonneg (α := ℝ) m)
    linarith only [hh, hsum, havgH, he]
  have hmaxNat (v : Fin m) : H.degree v ≤ Δ := Nat.le_floor (hmaxH v)
  have hb : H.IsBipartite :=
    Colorable.of_hom (hHJ.trans hJG).some.toHom bip
  obtain ⟨s, d, A, hs, inc, hreg, hdeg⟩ :=
    regularFromNearlyRegular H hm hb hL'pos hΔL hmaxNat (by exact_mod_cast hcard)
  refine ⟨s, d, A, hs, inc.trans (hHJ.trans hJG), hreg, ?_⟩
  calc
    κ * t = (t / (4 * K')) / (16 * (L' : ℝ)) := by dsimp [κ]; ring
    _ ≤ _ := (div_le_div_of_nonneg_right hΔ (by positivity)).trans hdeg

end OMA.Erdos713Regularization

open OMA.Erdos713Regularization in
/-- Polynomial edge density persists in a regular subgraph of polynomial order. -/
theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H2_R2.H1 := by
  classical
  intro a ha c hc
  let δ := (a - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [ha.1]
  have ha' : a = 1 + (δ + δ) := by dsimp [δ]; ring
  obtain ⟨r, hr⟩ := exists_nat_ge ((8 : ℝ) ^ δ⁻¹)
  let q := r + 2
  have hq : 2 ≤ q := by dsimp [q]; omega
  have hgain : 8 ≤ (q : ℝ) ^ δ := by
    calc
      _ = ((8 : ℝ) ^ δ⁻¹) ^ δ := (Real.rpow_inv_rpow (by norm_num) hδ.ne').symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity)
        (hr.trans (by exact_mod_cast (by dsimp [q]; omega : r ≤ q))) hδ.le
  let K : ℝ := 6 * (((4 * q : ℕ) : ℝ) + 1)
  obtain ⟨κ, hκ, L, hL, regular⟩ := regularOfBoundedDegrees K
  let b := min (δ / 2) (κ / 12)
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  refine ⟨b, hb, ?_⟩
  have htend (x : ℝ) (hx : 0 < x) :
      Tendsto (fun n : ℕ => (n : ℝ) ^ x) atTop atTop :=
    (tendsto_rpow_atTop hx).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (htend δ hδ).eventually_ge_atTop (max (1 / c) (6 * L / c)),
    (htend (δ - b) (by dsimp [b]; linarith [min_le_left (δ / 2) (κ / 12)])).eventually_ge_atTop
      (6 / (κ * c))] with n hn hnlarge hnsize
  intro X bip edges
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let D := c * (n : ℝ) ^ δ
  have hD : 1 ≤ D := by
    exact (div_le_iff₀ hc).mp (le_max_left _ _ |>.trans hnlarge) |>.trans_eq (mul_comm _ _)
  have hlD : 6 * L ≤ D := by
    exact (div_le_iff₀ hc).mp (le_max_right _ _ |>.trans hnlarge) |>.trans_eq (mul_comm _ _)
  have hedge : D * (n : ℝ) ^ (1 + δ) ≤ #X.edgeFinset := by
    dsimp [D]
    rw [mul_assoc, ← Real.rpow_add hn', show δ + (1 + δ) = a by rw [ha']; ring]
    exact edges
  obtain ⟨p, B, hp, inc, edB, degB⟩ := boundedDegreeSubgraph hδ hD hq hgain n hn X hedge
  have hp1 : (1 : ℝ) ≤ p := by
    have : 0 < p := by exact_mod_cast (zero_lt_one.trans_le (hD.trans hp))
    exact_mod_cast this
  let t := D * (p : ℝ) ^ δ / 6
  have hDt : D / 6 ≤ t :=
    div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hp1 hδ.le)) (by norm_num)
  have ht : L ≤ t := (by linarith : L ≤ D / 6).trans hDt
  have htpos : 0 < t := hL.trans_le ht
  have edB' : t * p < #B.edgeFinset := by
    have hpp : 0 < (p : ℝ) := by linarith
    have hmul := mul_pos htpos hpp
    dsimp [t] at hmul ⊢
    linarith [edB, hmul, mul_comm (p : ℝ) (D * (p : ℝ) ^ δ)]
  obtain ⟨s, C, f, hs, hf, degC⟩ := minimumDegreeCore B edB'
  let copyC : C ⊑ B := ⟨⟨f, hf⟩⟩
  have cbip : C.IsBipartite := Colorable.of_hom f (Colorable.of_hom inc.some.toHom bip)
  have degC' v : t ≤ (C.degree v : ℝ) ∧ (C.degree v : ℝ) ≤ K * t := by
    refine ⟨(degC v).1, ?_⟩
    have hle : (C.degree v : ℝ) ≤ B.degree (f v) := by exact_mod_cast (degC v).2
    exact hle.trans ((degB (f v)).trans_eq (by dsimp [K, t]; push_cast; ring))
  obtain ⟨m, d, Y, hm, incY, reg, hd⟩ := regular s hs C t ht cbip degC'
  have YX : Y ⊑ X := (incY.trans copyC).trans inc
  have hmp : m ≤ p := by
    simpa using Fintype.card_le_of_injective (incY.trans copyC).some
      (incY.trans copyC).some.injective
  have hpn : p ≤ n := by
    simpa using Fintype.card_le_of_injective inc.some inc.some.injective
  have hdm : (d : ℝ) ≤ m := by
    have h := (Y.degree_lt_card_verts (⟨0, hm⟩ : Fin m)).le
    rw [reg.degree_eq, Fintype.card_fin] at h
    exact_mod_cast h
  have hbδ : b ≤ δ / 2 := min_le_left _ _
  have hbκ : b ≤ κ / 12 := min_le_right _ _
  refine ⟨m, d, Y, YX, reg, ?_, ?_⟩
  · have hsize : (n : ℝ) ^ b ≤ κ * (D / 6) := by
      have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos hκ hc)).mp hnsize)
        (Real.rpow_nonneg hn'.le b)
      have heq : (n : ℝ) ^ (δ - b) * (κ * c) * (n : ℝ) ^ b =
          κ * c * (n : ℝ) ^ δ := by
        rw [mul_comm ((n : ℝ) ^ (δ - b)), mul_assoc, ← Real.rpow_add hn', sub_add_cancel]
      rw [heq] at h
      dsimp [D]
      linarith
    exact hsize.trans ((mul_le_mul_of_nonneg_left hDt hκ.le).trans (hd.trans hdm))
  · have hnpm : (m : ℝ) ^ δ ≤ (n : ℝ) ^ δ :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmp.trans hpn) hδ.le
    have hppm : (m : ℝ) ^ δ ≤ (p : ℝ) ^ δ :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmp) hδ.le
    have hδp : 0 ≤ (m : ℝ) ^ δ := by positivity
    have hcoeff : (κ * c * ((m : ℝ) ^ δ * (m : ℝ) ^ δ)) / 6 ≤ κ * t := by
      dsimp [t, D]
      have h := mul_le_mul hnpm hppm hδp (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ κ * c by positivity)]
    have hd' : b * c * ((m : ℝ) ^ δ * (m : ℝ) ^ δ) * 2 ≤ d := by
      have h := mul_le_mul_of_nonneg_right hbκ
        (show 0 ≤ c * ((m : ℝ) ^ δ * (m : ℝ) ^ δ) by positivity)
      linarith [hcoeff.trans hd]
    have hedges : (m : ℝ) * d = 2 * (#Y.edgeFinset : ℝ) := by
      have hh := Y.sum_degrees_eq_twice_card_edges
      simp only [reg.degree_eq, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hh
      exact_mod_cast hh
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    rw [ha', Real.rpow_add hm', Real.rpow_one, Real.rpow_add hm']
    nlinarith [mul_le_mul_of_nonneg_left hd' hm'.le]
