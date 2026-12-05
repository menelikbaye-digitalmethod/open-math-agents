import OMAStatements.S_arxiv_2609_13666

/-!
# arxiv-2609.13666, reduction R1

Target: Theorem 1.2 of Chen, Gao and Li, *The edge spectral extremal problem for odd wheels in
nonzero residue classes* (arXiv:2609.13666). For `k ≥ 3`, `m = C(k,2) + kq + r` large and
`1 ≤ r ≤ k - 1`, the graph `S_{k,m}` (a `k`-clique joined to `q` independent vertices, plus one
vertex with `r` neighbours in the clique) is the only connected `W_{2k+1}`-free graph with `m` edges
and the largest spectral radius.

The paper proves this in three steps: a dense-core and stability step, a finite-dimensional
spectral analysis, and a modular optimisation. This file keeps the analytic steps as the
hypotheses `H1`, `H2`, `H3` and proves the modular optimisation and the assembly.

* `H1` is the dense-core and stability step (Sections 3.2 to 3.4, ending with the bounded-core
  lemma). The `(ε,k)`-core of the paper is the graph `G` itself (first alternative) or a graph `H`
  with fewer edges in the same residue class that beats its own candidate (second alternative).
* `H2` is the first half of the finite-dimensional closure (Section 3.5: finite-core identity, one
  large twin class, `T` is a `k`-clique). It gives a `k`-clique `T` and a bounded set `J` such that
  every other vertex has neighbourhood exactly `T`.
* `H3` is the second half, the comparison of the coefficients of `m^{-1/2}` in the resolvent
  expansion: for a graph of that shape the defect at `T` is at most `r (k - r)`.
* `main` proves the rest: the modular defect inequality with its equality case
  (`modular_defect`), the count of the edges against a clique (`edge_count`), the endgame of the
  finite-core proposition (`structure_of_defect`, which builds the isomorphism with `S_{k,m}`), the
  invariance of the spectral radius under isomorphism, and the descent that rules out a proper core.
-/

open scoped BigOperators

namespace OMA.R_arxiv_2609_13666_R1

/-- **Dense core and stability** (Sections 3.2 to 3.4 of the paper). Let `G` be connected and
`W_{2k+1}`-free with `m = C(k,2) + kq + r` edges and spectral radius at least that of `S_{k,m}`.
Then either `G` has a bounded core (a set `K` of at most `C` vertices that meets every edge), or
there is a `W_{2k+1}`-free graph `H` without isolated vertices, with `h = C(k,2) + kq' + r ≥ m₁`
edges (the same residue class) and a bounded core, whose spectral radius is larger than that of
`S_{k,h}`. In the paper `H` is a congruence-preserving dense core of `G`. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℕ, ∀ m₁ : ℕ, ∃ m₀ : ℕ, ∀ q r : ℕ, 1 ≤ r → r < k →
    m₀ ≤ k.choose 2 + k * q + r → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.Connected → G.edgeSet.ncard = k.choose 2 + k * q + r →
      OMA.S_arxiv_2609_13666.IsWheelFree k G →
      OMA.S_arxiv_2609_13666.spectralRadius (OMA.S_arxiv_2609_13666.ExtremalGraph k q r) ≤
        OMA.S_arxiv_2609_13666.spectralRadius G →
      (∃ K : Finset (Fin n), K.card ≤ C ∧ ∀ u v, G.Adj u v → u ∈ K ∨ v ∈ K) ∨
      ∃ (q' n' : ℕ) (H : SimpleGraph (Fin n')),
        m₁ ≤ k.choose 2 + k * q' + r ∧ H.edgeSet.ncard = k.choose 2 + k * q' + r ∧
        OMA.S_arxiv_2609_13666.IsWheelFree k H ∧ (∀ v, ∃ u, H.Adj v u) ∧
        (∃ K : Finset (Fin n'), K.card ≤ C ∧ ∀ u v, H.Adj u v → u ∈ K ∨ v ∈ K) ∧
        OMA.S_arxiv_2609_13666.spectralRadius (OMA.S_arxiv_2609_13666.ExtremalGraph k q' r) <
          OMA.S_arxiv_2609_13666.spectralRadius H

/-- **One large twin class** (Section 3.5 of the paper: finite-core identity, the lemma on one
neighbourhood type, and the lemma that `T` is a `k`-clique). Let `G` be `W_{2k+1}`-free without
isolated vertices, with `m = C(k,2) + kq + r` edges, a core of at most `C` vertices that meets
every edge, and spectral radius at least that of `S_{k,m}`. Then, for `m` large, there are a
`k`-clique `T` and a set `J` of at most `C'` vertices such that every vertex outside `T` and `J`
has neighbourhood exactly `T`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ C : ℕ, ∃ C' m₁ : ℕ, ∀ q r : ℕ, 1 ≤ r → r < k →
    m₁ ≤ k.choose 2 + k * q + r → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v, ∃ u, G.Adj v u) → G.edgeSet.ncard = k.choose 2 + k * q + r →
      OMA.S_arxiv_2609_13666.IsWheelFree k G →
      (∃ K : Finset (Fin n), K.card ≤ C ∧ ∀ u v, G.Adj u v → u ∈ K ∨ v ∈ K) →
      OMA.S_arxiv_2609_13666.spectralRadius (OMA.S_arxiv_2609_13666.ExtremalGraph k q r) ≤
        OMA.S_arxiv_2609_13666.spectralRadius G →
      ∃ T J : Finset (Fin n), T.card = k ∧ (∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v) ∧
        J.card ≤ C' ∧ ∀ v, v ∉ T → v ∉ J → ∀ u, G.Adj v u ↔ u ∈ T

/-- **Second-order comparison** (the resolvent expansion of Section 3.5 and the analytic part of
the finite-core proposition). Let `G` have `m = C(k,2) + kq + r` edges and consist of a `k`-clique
`T`, a set `J` of at most `C'` further vertices, and vertices whose neighbourhood is exactly `T`.
If the spectral radius of `G` is at least that of `S_{k,m}` and `m` is large, then the coefficient
of `m^{-1/2}` in the spectral radius of `G` is at least that of `S_{k,m}`, that is,
`∑_{z ∉ T} d_T(z) (k - d_T(z)) + k e(G - T) ≤ r (k - r)`. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ C' : ℕ, ∃ m₂ : ℕ, ∀ q r : ℕ, 1 ≤ r → r < k →
    m₂ ≤ k.choose 2 + k * q + r → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.edgeSet.ncard = k.choose 2 + k * q + r → ∀ T J : Finset (Fin n), T.card = k →
      (∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v) → J.card ≤ C' →
      (∀ v, v ∉ T → v ∉ J → ∀ u, G.Adj v u ↔ u ∈ T) →
      OMA.S_arxiv_2609_13666.spectralRadius (OMA.S_arxiv_2609_13666.ExtremalGraph k q r) ≤
        OMA.S_arxiv_2609_13666.spectralRadius G →
      ∑ z ∈ Tᶜ, Set.ncard {t | t ∈ T ∧ G.Adj z t} *
          (k - Set.ncard {t | t ∈ T ∧ G.Adj z t})
        + k * Set.ncard {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∉ T} ≤ r * (k - r)

/-! ### The modular defect inequality (Lemma `modular` of the paper) -/

/-- The residue cost `t ↦ (t mod k) (k - t mod k)` is subadditive, strictly so when both residues are
nonzero. This is the merging step `f(a) + f(b) - f(a + b) = 2ab` or `2(k - a)(k - b)` of the paper. -/
theorem cost_subadd (k : ℕ) (hk : 0 < k) (a b : ℕ) :
    ((a + b) % k) * (k - (a + b) % k) ≤ (a % k) * (k - a % k) + (b % k) * (k - b % k) ∧
    (a % k ≠ 0 → b % k ≠ 0 →
      ((a + b) % k) * (k - (a + b) % k) < (a % k) * (k - a % k) + (b % k) * (k - b % k)) := by
  have ha : a % k < k := Nat.mod_lt _ hk
  have hb : b % k < k := Nat.mod_lt _ hk
  have hab : (a + b) % k = (a % k + b % k) % k := Nat.add_mod a b k
  rw [hab]
  generalize a % k = x at ha ⊢
  generalize b % k = y at hb ⊢
  by_cases h : x + y < k
  · rw [Nat.mod_eq_of_lt h]
    obtain ⟨u, rfl⟩ : ∃ u, k = x + y + u := ⟨k - (x + y), by omega⟩
    have e1 : x + y + u - (x + y) = u := by omega
    have e2 : x + y + u - x = y + u := by omega
    have e3 : x + y + u - y = x + u := by omega
    rw [e1, e2, e3]
    refine ⟨by nlinarith [Nat.zero_le (x * y)], fun hx hy => ?_⟩
    have := Nat.mul_pos (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy)
    nlinarith
  · have h' : (x + y) % k = x + y - k := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h']
    obtain ⟨u, rfl⟩ : ∃ u, k = x + u := ⟨k - x, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, x + u = y + v := ⟨x + u - y, by omega⟩
    have e1 : x + y - (x + u) = y - u := by omega
    have e2 : x + u - (y - u) = x + u + u - y := by omega
    have e3 : x + u - x = u := by omega
    have e4 : x + u - y = v := by omega
    rw [e1, e2, e3, e4]
    have hu : 0 < u := by omega
    have hv0 : 0 < v := by omega
    have hy : y = x + u - v := by omega
    have hvx : v ≤ x := by omega
    subst hy
    have e5 : x + u - v - u = x - v := by omega
    have e6 : x + u + u - (x + u - v) = u + v := by omega
    rw [e5, e6]
    obtain ⟨w, rfl⟩ : ∃ w, x = v + w := ⟨x - v, by omega⟩
    have e7 : v + w - v = w := by omega
    have e8 : v + w + u - v = w + u := by omega
    rw [e7, e8]
    refine ⟨by nlinarith [Nat.zero_le (u * v)], fun _ _ => ?_⟩
    have := Nat.mul_pos hu hv0
    nlinarith

/-- On `0 ≤ t ≤ k` the residue cost is `t (k - t)`. -/
theorem cost_of_le {k t : ℕ} (h : t ≤ k) : (t % k) * (k - t % k) = t * (k - t) := by
  rcases Nat.lt_or_ge t k with h1 | h1
  · rw [Nat.mod_eq_of_lt h1]
  · have h2 : t = k := le_antisymm h h1
    subst h2
    simp

/-- Subadditivity over a finite sum: merging residues never increases the total cost. -/
theorem cost_sum_le {ι : Type} (k : ℕ) (hk : 0 < k) (S : Finset ι) (d : ι → ℕ) :
    ((∑ z ∈ S, d z) % k) * (k - (∑ z ∈ S, d z) % k) ≤ ∑ z ∈ S, (d z % k) * (k - d z % k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (cost_subadd k hk _ _).1.trans (Nat.add_le_add_left ih _)

/-- If merging loses nothing, at most one term has a nonzero residue. -/
theorem cost_sum_unique {ι : Type} (k : ℕ) (hk : 0 < k) (S : Finset ι) (d : ι → ℕ)
    (heq : ∑ z ∈ S, (d z % k) * (k - d z % k) ≤
      ((∑ z ∈ S, d z) % k) * (k - (∑ z ∈ S, d z) % k))
    (z₀ z₁ : ι) (h0 : z₀ ∈ S) (h1 : z₁ ∈ S) (hne : z₀ ≠ z₁)
    (hz0 : d z₀ % k ≠ 0) (hz1 : d z₁ % k ≠ 0) : False := by
  classical
  have hz1' : z₁ ∈ S.erase z₀ := Finset.mem_erase.mpr ⟨hne.symm, h1⟩
  have hD : ∑ z ∈ S, d z = d z₀ + d z₁ + ∑ z ∈ (S.erase z₀).erase z₁, d z := by
    rw [← Finset.add_sum_erase S d h0, ← Finset.add_sum_erase (S.erase z₀) d hz1', add_assoc]
  have hG : ∑ z ∈ S, (d z % k) * (k - d z % k) =
      (d z₀ % k) * (k - d z₀ % k) + (d z₁ % k) * (k - d z₁ % k) +
        ∑ z ∈ (S.erase z₀).erase z₁, (d z % k) * (k - d z % k) := by
    rw [← Finset.add_sum_erase S (fun z => (d z % k) * (k - d z % k)) h0,
      ← Finset.add_sum_erase (S.erase z₀) (fun z => (d z % k) * (k - d z % k)) hz1', add_assoc]
  have s1 := (cost_subadd k hk (d z₀) (d z₁)).2 hz0 hz1
  have s2 := (cost_subadd k hk (d z₀ + d z₁) (∑ z ∈ (S.erase z₀).erase z₁, d z)).1
  have s3 := cost_sum_le k hk ((S.erase z₀).erase z₁) d
  rw [hG, hD] at heq
  omega

/-- **Modular defect inequality** (Lemma `modular` of the paper, with its equality case).
If `0 ≤ d z ≤ k` and `∑ d z + e ≡ r (mod k)` with `1 ≤ r ≤ k - 1`, then
`∑ d z (k - d z) + k e ≥ r (k - r)`, and equality forces `e = 0`, one term equal to `r`,
and every other term equal to `0` or `k`. -/
theorem modular_defect {ι : Type} (k r : ℕ) (hr1 : 1 ≤ r) (hrk : r < k) (S : Finset ι)
    (d : ι → ℕ) (hd : ∀ z ∈ S, d z ≤ k) (e : ℕ) (hmod : (∑ z ∈ S, d z + e) % k = r) :
    r * (k - r) ≤ ∑ z ∈ S, d z * (k - d z) + k * e ∧
    (∑ z ∈ S, d z * (k - d z) + k * e ≤ r * (k - r) →
      e = 0 ∧ ∃ z₀ ∈ S, d z₀ = r ∧ ∀ z ∈ S, z ≠ z₀ → d z = 0 ∨ d z = k) := by
  classical
  have hk : 0 < k := by omega
  have hsum : ∑ z ∈ S, d z * (k - d z) = ∑ z ∈ S, (d z % k) * (k - d z % k) :=
    Finset.sum_congr rfl (fun z hz => (cost_of_le (hd z hz)).symm)
  have h1 := (cost_subadd k hk (∑ z ∈ S, d z) e).1
  have h2 := cost_sum_le k hk S d
  have h3 : (e % k) * (k - e % k) ≤ e * (k - 1) := by
    rcases Nat.eq_zero_or_pos (e % k) with h | h
    · rw [h]; simp
    · exact Nat.mul_le_mul (Nat.mod_le e k) (by omega)
  have hk1 : e * (k - 1) + e = k * e := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  rw [hmod] at h1
  refine ⟨by rw [hsum]; omega, fun hle => ?_⟩
  rw [hsum] at hle
  have he : e = 0 := by omega
  subst he
  rw [Nat.add_zero] at hmod
  rw [hmod] at h2
  have hpos : 0 < r * (k - r) := Nat.mul_pos (by omega) (by omega)
  have hne : ∑ z ∈ S, (d z % k) * (k - d z % k) ≠ 0 := by omega
  obtain ⟨z₀, hz₀, hz₀ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hz₀mod : d z₀ % k ≠ 0 := fun h => hz₀ne (by rw [h, Nat.zero_mul])
  have huniq : ∀ z ∈ S, z ≠ z₀ → d z % k = 0 := by
    intro z hz hzne
    by_contra hcon
    refine cost_sum_unique k hk S d ?_ z₀ z hz₀ hz (Ne.symm hzne) hz₀mod hcon
    rw [hmod]
    omega
  refine ⟨rfl, z₀, hz₀, ?_, ?_⟩
  · have hdvd : k ∣ ∑ z ∈ S.erase z₀, d z :=
      Finset.dvd_sum (fun z hz => Nat.dvd_of_mod_eq_zero
        (huniq z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz)))
    obtain ⟨c, hc⟩ := hdvd
    have hD : ∑ z ∈ S, d z = d z₀ + k * c := by
      rw [← Finset.add_sum_erase S d hz₀, hc]
    rw [hD, Nat.add_mul_mod_self_left] at hmod
    have hlt : d z₀ < k := by
      rcases Nat.lt_or_ge (d z₀) k with h | h
      · exact h
      · exfalso
        have h2' : d z₀ = k := le_antisymm (hd z₀ hz₀) h
        rw [h2', Nat.mod_self] at hz₀mod
        exact hz₀mod rfl
    rw [Nat.mod_eq_of_lt hlt] at hmod
    exact hmod
  · intro z hz hzne
    have hm := huniq z hz hzne
    rcases Nat.lt_or_ge (d z) k with h | h
    · left
      rwa [Nat.mod_eq_of_lt h] at hm
    · right
      exact le_antisymm (hd z hz) h


/-! ### The spectral radius is a graph invariant -/

theorem quadForm_iso {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (G' : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel G'.Adj] (e : G ≃g G') (x : V → ℝ) :
    (∑ w : W, (x (e.symm w)) ^ 2) = ∑ v : V, x v ^ 2 ∧
    dotProduct (fun w => x (e.symm w)) ((G'.adjMatrix ℝ).mulVec (fun w => x (e.symm w))) =
      dotProduct x ((G.adjMatrix ℝ).mulVec x) := by
  constructor
  · exact (Fintype.sum_equiv e.toEquiv _ _ (fun v => by simp)).symm
  · simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply]
    refine (Fintype.sum_equiv e.toEquiv _ _ (fun v => ?_)).symm
    have h1 : e.symm (e.toEquiv v) = v := by simp
    rw [h1]
    congr 1
    refine Fintype.sum_equiv e.toEquiv _ _ (fun v' => ?_)
    have h2 : e.symm (e.toEquiv v') = v' := by simp
    rw [h2]
    have h3 : G'.Adj (e.toEquiv v) (e.toEquiv v') ↔ G.Adj v v' := e.map_adj_iff
    simp only [h3]

/-- Isomorphic graphs have the same spectral radius (in the sense of the statement file). -/
theorem spectralRadius_iso {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (G' : SimpleGraph W) (e : G ≃g G') :
    OMA.S_arxiv_2609_13666.spectralRadius G = OMA.S_arxiv_2609_13666.spectralRadius G' := by
  classical
  unfold OMA.S_arxiv_2609_13666.spectralRadius
  congr 1
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := quadForm_iso G G' e x
    exact ⟨fun w => x (e.symm w), h1.trans hx, h2.symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h1, h2⟩ := quadForm_iso G' G e.symm y
    refine ⟨fun v => y (e v), ?_, ?_⟩
    · simpa using h1.trans hy
    · simpa using h2.symm

/-! ### A connected graph with an edge has no isolated vertex -/

theorem exists_adj_of_connected {n : ℕ} (G : SimpleGraph (Fin n)) (hc : G.Connected)
    (hE : G.edgeSet.ncard ≠ 0) (v : Fin n) : ∃ u, G.Adj v u := by
  have hne : G.edgeSet.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hE (by rw [h, Set.ncard_empty])
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := he
    by_cases hva : v = a
    · exact ⟨b, hva ▸ hab⟩
    · obtain ⟨p⟩ := hc.preconnected v a
      obtain ⟨w, hw, _, _⟩ := p.exists_eq_cons_of_ne hva
      exact ⟨w, hw⟩

/-! ### Counting the edges against a clique `T` -/

theorem ncard_nbrs_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : Finset (Fin n)) (z : Fin n) :
    Set.ncard {t | t ∈ T ∧ G.Adj z t} = (T.filter (fun t => G.Adj z t)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext t
  simp

/-- Edges inside a clique `T`. -/
theorem ncard_edges_inside {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n))
    (hT : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v) :
    Set.ncard {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ T} = T.card.choose 2 := by
  classical
  rw [← Sym2.card_image_offDiag T, ← Set.ncard_coe_finset]
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Finset.coe_image, Set.mem_image,
      Finset.mem_coe, Finset.mem_offDiag]
    constructor
    · rintro ⟨hab, h⟩
      exact ⟨(a, b), ⟨h a (Sym2.mem_mk_left a b), h b (Sym2.mem_mk_right a b), G.ne_of_adj hab⟩,
        rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, hxyab⟩
      rcases Sym2.eq_iff.mp hxyab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨hT x hx y hy hxy, fun v hv => ?_⟩
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
      · refine ⟨hT y hy x hx (Ne.symm hxy), fun v hv => ?_⟩
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption

/-- Edges with exactly one end in `T`, counted from the outside end. -/
theorem ncard_edges_cross {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) :
    Set.ncard {e | e ∈ G.edgeSet ∧ (∃ v ∈ e, v ∈ T) ∧ ∃ v ∈ e, v ∉ T} =
      ∑ z ∈ Tᶜ, Set.ncard {t | t ∈ T ∧ G.Adj z t} := by
  classical
  have hsum : ∑ z ∈ Tᶜ, Set.ncard {t | t ∈ T ∧ G.Adj z t} =
      ((Tᶜ ×ˢ T).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [ncard_nbrs_eq, Finset.card_filter]
  rw [hsum, ← Finset.card_image_of_injOn (f := fun p : Fin n × Fin n => s(p.1, p.2)),
    ← Set.ncard_coe_finset]
  · congr 1
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Finset.coe_image, Set.mem_image,
        Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
      constructor
      · rintro ⟨hab, ⟨v, hv, hvT⟩, ⟨w, hw, hwT⟩⟩
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact absurd hvT hwT
        · exact ⟨(w, v), ⟨⟨hwT, hvT⟩, hab.symm⟩, Sym2.eq_swap⟩
        · exact ⟨(w, v), ⟨⟨hwT, hvT⟩, hab⟩, rfl⟩
        · exact absurd hvT hwT
      · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hxy⟩, hxyab⟩
        rcases Sym2.eq_iff.mp hxyab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hxy, ⟨y, Sym2.mem_mk_right x y, hy⟩, ⟨x, Sym2.mem_mk_left x y, hx⟩⟩
        · exact ⟨hxy.symm, ⟨y, Sym2.mem_mk_left y x, hy⟩, ⟨x, Sym2.mem_mk_right y x, hx⟩⟩
  · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' h
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_compl, Set.mem_ofPred_eq] at hp hp'
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hp'.1.2 hp.1.1

/-- **Edge count against a clique.** If `T` is a clique of `G`, then
`e(G) = C(|T|, 2) + ∑_{z ∉ T} d_T(z) + e(G - T)`. -/
theorem edge_count {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n))
    (hT : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v) :
    G.edgeSet.ncard = T.card.choose 2 + ∑ z ∈ Tᶜ, Set.ncard {t | t ∈ T ∧ G.Adj z t}
      + Set.ncard {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∉ T} := by
  classical
  rw [← ncard_edges_inside G T hT, ← ncard_edges_cross G T]
  have hfin : ∀ s : Set (Sym2 (Fin n)), s.Finite := fun s => Set.toFinite s
  rw [← Set.ncard_union_eq _ (hfin _) (hfin _), ← Set.ncard_union_eq _ (hfin _) (hfin _)]
  · congr 1
    ext e
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro he
      by_cases h1 : ∀ v ∈ e, v ∈ T
      · exact Or.inl (Or.inl ⟨he, h1⟩)
      · by_cases h2 : ∀ v ∈ e, v ∉ T
        · exact Or.inr ⟨he, h2⟩
        · refine Or.inl (Or.inr ⟨he, ?_, ?_⟩)
          · by_contra h3
            exact h2 (fun v hv hvT => h3 ⟨v, hv, hvT⟩)
          · by_contra h3
            exact h1 (fun v hv => by_contra (fun hvT => h3 ⟨v, hv, hvT⟩))
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
  · rw [Set.disjoint_left]
    rintro e (⟨_, h1⟩ | ⟨_, ⟨v, hv, hvT⟩, _⟩) ⟨_, h2⟩
    · induction e using Sym2.ind with
      | _ a b => exact h2 a (Sym2.mem_mk_left a b) (h1 a (Sym2.mem_mk_left a b))
    · exact h2 v hv hvT
  · rw [Set.disjoint_left]
    rintro e ⟨_, h1⟩ ⟨_, _, ⟨w, hw, hwT⟩⟩
    exact hwT (h1 w hw)

/-! ### Recognising the extremal graph -/

theorem exists_inj_into {n c : ℕ} (S : Finset (Fin n)) (hS : S.card = c) :
    ∃ f : Fin c → Fin n, Function.Injective f ∧ ∀ i, f i ∈ S :=
  ⟨S.orderEmbOfFin hS, (S.orderEmbOfFin hS).injective, fun i => Finset.orderEmbOfFin_mem S hS i⟩

/-- Label a `k`-set `T` by `Fin k` so that a given `r`-subset `R` gets the labels below `r`. -/
theorem exists_clique_labelling {n k r : ℕ} (T R : Finset (Fin n)) (hTk : T.card = k)
    (hR : R ⊆ T) (hRr : R.card = r) :
    ∃ f : Fin k → Fin n, Function.Injective f ∧ (∀ i, f i ∈ T) ∧ ∀ i, (f i ∈ R ↔ i.val < r) := by
  classical
  have hrk : r ≤ k := by
    rw [← hTk, ← hRr]
    exact Finset.card_le_card hR
  have hTR : (T \ R).card = k - r := by rw [Finset.card_sdiff_of_subset hR, hTk, hRr]
  obtain ⟨f1, hf1, hf1m⟩ := exists_inj_into R hRr
  obtain ⟨f2, hf2, hf2m⟩ := exists_inj_into (T \ R) hTR
  refine ⟨fun i => if h : i.val < r then f1 ⟨i.val, h⟩ else f2 ⟨i.val - r, by omega⟩, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only at hij
    by_cases hi : i.val < r <;> by_cases hj : j.val < r
    · rw [dif_pos hi, dif_pos hj] at hij
      have h3 := congrArg Fin.val (hf1 hij)
      exact Fin.ext h3
    · rw [dif_pos hi, dif_neg hj] at hij
      have h1 := hf1m ⟨i.val, hi⟩
      rw [hij] at h1
      exact absurd h1 (Finset.mem_sdiff.mp (hf2m _)).2
    · rw [dif_neg hi, dif_pos hj] at hij
      have h1 := hf1m ⟨j.val, hj⟩
      rw [← hij] at h1
      exact absurd h1 (Finset.mem_sdiff.mp (hf2m _)).2
    · rw [dif_neg hi, dif_neg hj] at hij
      have h3 : i.val - r = j.val - r := congrArg Fin.val (hf2 hij)
      exact Fin.ext (by omega)
  · intro i
    dsimp only
    split_ifs with h
    · exact hR (hf1m _)
    · exact (Finset.mem_sdiff.mp (hf2m _)).1
  · intro i
    dsimp only
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => hf1m _⟩
    · exact ⟨fun hmem => absurd hmem (Finset.mem_sdiff.mp (hf2m _)).2, fun h' => absurd h' h⟩

/-- A graph made of a `k`-clique `T`, a vertex `z₀` outside `T` whose neighbours are an `r`-subset
`R` of `T`, and `q` further vertices each joined to all of `T` and to nothing else, is the extremal
graph `S_{k,m}` of the statement. -/
theorem iso_of_structure {n k q r : ℕ} (G : SimpleGraph (Fin n)) (T R : Finset (Fin n))
    (z₀ : Fin n) (hTk : T.card = k) (hR : R ⊆ T) (hRr : R.card = r) (hz : z₀ ∉ T)
    (hclique : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v)
    (hout : ∀ u v, u ∉ T → v ∉ T → ¬ G.Adj u v)
    (hfull : ∀ u, u ∉ T → u ≠ z₀ → ∀ t ∈ T, G.Adj u t)
    (hz₀ : ∀ t ∈ T, (G.Adj z₀ t ↔ t ∈ R))
    (hn : n = k + q + 1) :
    Nonempty (G ≃g OMA.S_arxiv_2609_13666.ExtremalGraph k q r) := by
  classical
  obtain ⟨fT, hfT, hfTm, hfTR⟩ := exists_clique_labelling T R hTk hR hRr
  have hO : (Tᶜ.erase z₀).card = q := by
    rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr hz), Finset.card_compl, Fintype.card_fin,
      hTk]
    omega
  obtain ⟨fO, hfO, hfOm⟩ := exists_inj_into (Tᶜ.erase z₀) hO
  have hfO1 : ∀ j, fO j ∉ T := fun j => Finset.mem_compl.mp (Finset.mem_of_mem_erase (hfOm j))
  have hfO2 : ∀ j, fO j ≠ z₀ := fun j => Finset.ne_of_mem_erase (hfOm j)
  have hinj : Function.Injective
      (Sum.elim fT (Sum.elim fO (fun _ : Unit => z₀)) : Fin k ⊕ (Fin q ⊕ Unit) → Fin n) := by
    rintro (i | j | u) (i' | j' | u') h
    · exact congrArg Sum.inl (hfT h)
    · have h' : fT i = fO j' := h
      exact absurd (h' ▸ hfTm i) (hfO1 j')
    · have h' : fT i = z₀ := h
      exact absurd (h' ▸ hfTm i) hz
    · have h' : fO j = fT i' := h
      exact absurd (h'.symm ▸ hfTm i') (hfO1 j)
    · have h' : fO j = fO j' := h
      rw [hfO h']
    · have h' : fO j = z₀ := h
      exact absurd h' (hfO2 j)
    · have h' : z₀ = fT i' := h
      exact absurd (h'.symm ▸ hfTm i') hz
    · have h' : z₀ = fO j' := h
      exact absurd h'.symm (hfO2 j')
    · rfl
  have hbij : Function.Bijective
      (Sum.elim fT (Sum.elim fO (fun _ : Unit => z₀)) : Fin k ⊕ (Fin q ⊕ Unit) → Fin n) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  have hadj : ∀ a b : Fin k ⊕ (Fin q ⊕ Unit),
      G.Adj (Sum.elim fT (Sum.elim fO (fun _ : Unit => z₀)) a)
        (Sum.elim fT (Sum.elim fO (fun _ : Unit => z₀)) b) ↔
      (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj a b := by
    intro a b
    unfold OMA.S_arxiv_2609_13666.ExtremalGraph
    rw [SimpleGraph.fromRel_adj]
    rcases a with i | j | u <;> rcases b with i' | j' | u'
    · constructor
      · intro h
        have h' : G.Adj (fT i) (fT i') := h
        exact ⟨fun heq => G.ne_of_adj h' (congrArg fT (Sum.inl.inj heq)), Or.inl trivial⟩
      · rintro ⟨hne, _⟩
        exact hclique _ (hfTm i) _ (hfTm i') (fun heq => hne (congrArg Sum.inl (hfT heq)))
    · exact ⟨fun _ => ⟨Sum.inl_ne_inr, Or.inl trivial⟩,
        fun _ => (hfull _ (hfO1 j') (hfO2 j') _ (hfTm i)).symm⟩
    · constructor
      · intro h
        have h' : G.Adj (fT i) z₀ := h
        exact ⟨Sum.inl_ne_inr, Or.inl ((hfTR i).mp ((hz₀ _ (hfTm i)).mp h'.symm))⟩
      · rintro ⟨_, h | h⟩
        · have h' : i.val < r := h
          exact ((hz₀ _ (hfTm i)).mpr ((hfTR i).mpr h')).symm
        · exact (h : False).elim
    · exact ⟨fun _ => ⟨Sum.inr_ne_inl, Or.inr trivial⟩,
        fun _ => hfull _ (hfO1 j) (hfO2 j) _ (hfTm i')⟩
    · constructor
      · intro h
        exact absurd h (hout _ _ (hfO1 j) (hfO1 j'))
      · rintro ⟨_, h | h⟩ <;> exact (h : False).elim
    · constructor
      · intro h
        exact absurd h (hout _ _ (hfO1 j) hz)
      · rintro ⟨_, h | h⟩ <;> exact (h : False).elim
    · constructor
      · intro h
        have h' : G.Adj z₀ (fT i') := h
        exact ⟨Sum.inr_ne_inl, Or.inr ((hfTR i').mp ((hz₀ _ (hfTm i')).mp h'))⟩
      · rintro ⟨_, h | h⟩
        · exact (h : False).elim
        · have h' : i'.val < r := h
          exact (hz₀ _ (hfTm i')).mpr ((hfTR i').mpr h')
    · constructor
      · intro h
        exact absurd h (hout _ _ hz (hfO1 j'))
      · rintro ⟨_, h | h⟩ <;> exact (h : False).elim
    · constructor
      · intro h
        exact absurd h (hout _ _ hz hz)
      · rintro ⟨_, h | h⟩ <;> exact (h : False).elim
  exact ⟨(⟨Equiv.ofBijective _ hbij, fun {a b} => hadj a b⟩ :
    OMA.S_arxiv_2609_13666.ExtremalGraph k q r ≃g G).symm⟩

/-- **Endgame of Proposition `finite-extremum`.** Let `G` have `C(k,2) + kq + r` edges and no
isolated vertex, and let `T` be a `k`-clique whose second-order defect
`∑_{z ∉ T} d_T(z) (k - d_T(z)) + k e(G - T)` is at most `r (k - r)`. Then `G` is the extremal
graph. The proof is the modular defect inequality and its equality case. -/
theorem structure_of_defect {n k q r : ℕ} (hr1 : 1 ≤ r) (hrk : r < k)
    (G : SimpleGraph (Fin n)) (hiso : ∀ v, ∃ u, G.Adj v u)
    (hE : G.edgeSet.ncard = k.choose 2 + k * q + r)
    (T : Finset (Fin n)) (hTk : T.card = k) (hclique : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v)
    (hdef : ∑ z ∈ Tᶜ, Set.ncard {t | t ∈ T ∧ G.Adj z t} *
        (k - Set.ncard {t | t ∈ T ∧ G.Adj z t})
      + k * Set.ncard {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∉ T} ≤ r * (k - r)) :
    Nonempty (G ≃g OMA.S_arxiv_2609_13666.ExtremalGraph k q r) := by
  classical
  have hcount := edge_count G T hclique
  rw [hE, hTk] at hcount
  obtain ⟨d, hdd⟩ : ∃ d : Fin n → ℕ, ∀ z, d z = Set.ncard {t | t ∈ T ∧ G.Adj z t} :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨eo, heo⟩ : ∃ eo : ℕ, eo = Set.ncard {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∉ T} := ⟨_, rfl⟩
  simp only [← hdd, ← heo] at hdef hcount
  have hd : ∀ z, d z ≤ k := by
    intro z
    rw [hdd, ncard_nbrs_eq, ← hTk]
    exact Finset.card_filter_le _ _
  have hmod : (∑ z ∈ Tᶜ, d z + eo) % k = r := by
    have h1 : ∑ z ∈ Tᶜ, d z + eo = k * q + r := by omega
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hrk]
  obtain ⟨he, z₀, hz₀, hdz₀, hrest⟩ :=
    (modular_defect k r hr1 hrk Tᶜ d (fun z _ => hd z) eo hmod).2 hdef
  have hz₀T : z₀ ∉ T := Finset.mem_compl.mp hz₀
  have hout : ∀ u v, u ∉ T → v ∉ T → ¬ G.Adj u v := by
    intro u v hu hv huv
    have hmem : s(u, v) ∈ {e | e ∈ G.edgeSet ∧ ∀ w ∈ e, w ∉ T} :=
      ⟨huv, fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
    have h0 : Set.ncard {e | e ∈ G.edgeSet ∧ ∀ w ∈ e, w ∉ T} = 0 := by rw [← heo]; exact he
    rw [Set.ncard_eq_zero (Set.toFinite _)] at h0
    rw [h0] at hmem
    exact hmem
  have hdk : ∀ u, u ∉ T → u ≠ z₀ → d u = k := by
    intro u hu hne
    rcases hrest u (Finset.mem_compl.mpr hu) hne with h0 | hk'
    · exfalso
      obtain ⟨w, hw⟩ := hiso u
      by_cases hwT : w ∈ T
      · have hmem : w ∈ {t | t ∈ T ∧ G.Adj u t} := ⟨hwT, hw⟩
        rw [hdd, Set.ncard_eq_zero (Set.toFinite _)] at h0
        rw [h0] at hmem
        exact hmem
      · exact hout u w hu hwT hw
    · exact hk'
  have hfull : ∀ u, u ∉ T → u ≠ z₀ → ∀ t ∈ T, G.Adj u t := by
    intro u hu hne t ht
    have h1 := hdk u hu hne
    rw [hdd, ncard_nbrs_eq, ← hTk] at h1
    exact (Finset.card_filter_eq_iff.mp h1) t ht
  have hn : n = k + q + 1 := by
    have hsum : ∑ z ∈ Tᶜ, d z = k * q + r := by omega
    have hsplit : d z₀ + ∑ z ∈ Tᶜ.erase z₀, d z = ∑ z ∈ Tᶜ, d z := Finset.add_sum_erase Tᶜ d hz₀
    have hconst : ∑ z ∈ Tᶜ.erase z₀, d z = (Tᶜ.erase z₀).card * k :=
      Finset.sum_const_nat (fun z hz =>
        hdk z (Finset.mem_compl.mp (Finset.mem_of_mem_erase hz)) (Finset.ne_of_mem_erase hz))
    have hcard : (Tᶜ.erase z₀).card = q := by
      have h2 : (Tᶜ.erase z₀).card * k = q * k := by rw [Nat.mul_comm q k]; omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) h2
    rw [Finset.card_erase_of_mem hz₀, Finset.card_compl, Fintype.card_fin, hTk] at hcard
    have hpos : 0 < (Tᶜ).card := Finset.card_pos.mpr ⟨z₀, hz₀⟩
    rw [Finset.card_compl, Fintype.card_fin, hTk] at hpos
    omega
  refine iso_of_structure G T (T.filter (fun t => G.Adj z₀ t)) z₀ hTk (Finset.filter_subset _ _)
    ?_ hz₀T hclique hout hfull
    (fun t ht => ⟨fun h => Finset.mem_filter.mpr ⟨ht, h⟩, fun h => (Finset.mem_filter.mp h).2⟩) hn
  rw [← ncard_nbrs_eq, ← hdd]
  exact hdz₀

/-! ### The reduction -/

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2609_13666.main := by
  intro h1 h2 h3 k hk
  obtain ⟨C, hC⟩ := h1 k hk
  obtain ⟨C', m₁, hm₁⟩ := h2 k hk C
  obtain ⟨m₂, hm₂⟩ := h3 k hk C'
  obtain ⟨m₀, hm₀⟩ := hC (max m₁ m₂)
  refine ⟨max m₀ (max m₁ m₂), ?_⟩
  intro q r hr1 hrk m hm n G hconn hE hfree
  have hm' : max m₀ (max m₁ m₂) ≤ k.choose 2 + k * q + r := hm
  have hE' : G.edgeSet.ncard = k.choose 2 + k * q + r := hE
  -- a graph of the right size with a bounded core that is at least as good as the candidate
  -- is the candidate
  have closure : ∀ (q' n' : ℕ) (H : SimpleGraph (Fin n')),
      max m₁ m₂ ≤ k.choose 2 + k * q' + r → H.edgeSet.ncard = k.choose 2 + k * q' + r →
      OMA.S_arxiv_2609_13666.IsWheelFree k H → (∀ v, ∃ u, H.Adj v u) →
      (∃ K : Finset (Fin n'), K.card ≤ C ∧ ∀ u v, H.Adj u v → u ∈ K ∨ v ∈ K) →
      OMA.S_arxiv_2609_13666.spectralRadius (OMA.S_arxiv_2609_13666.ExtremalGraph k q' r) ≤
        OMA.S_arxiv_2609_13666.spectralRadius H →
      Nonempty (H ≃g OMA.S_arxiv_2609_13666.ExtremalGraph k q' r) := by
    intro q' n' H hh hHE hHfree hHiso hHK hHlam
    obtain ⟨T, J, hTk, hTc, hJ, hTJ⟩ :=
      hm₁ q' r hr1 hrk (le_trans (le_max_left _ _) hh) n' H hHiso hHE hHfree hHK hHlam
    have hdef := hm₂ q' r hr1 hrk (le_trans (le_max_right _ _) hh) n' H hHE T J hTk hTc hJ hTJ
      hHlam
    exact structure_of_defect hr1 hrk H hHiso hHE T hTk hTc hdef
  have key : OMA.S_arxiv_2609_13666.spectralRadius (OMA.S_arxiv_2609_13666.ExtremalGraph k q r) ≤
      OMA.S_arxiv_2609_13666.spectralRadius G →
      Nonempty (G ≃g OMA.S_arxiv_2609_13666.ExtremalGraph k q r) := by
    intro hlam
    have hnoiso : ∀ v, ∃ u, G.Adj v u := exists_adj_of_connected G hconn (by omega)
    rcases hm₀ q r hr1 hrk (le_trans (le_max_left _ _) hm') n G hconn hE' hfree hlam with
      hK | ⟨q', n', H, hm1, hHE, hHfree, hHiso, hHK, hHlam⟩
    · exact closure q n G (le_trans (le_max_right _ _) hm') hE' hfree hnoiso hK hlam
    · exfalso
      obtain ⟨e⟩ := closure q' n' H hm1 hHE hHfree hHiso hHK (le_of_lt hHlam)
      have heq := spectralRadius_iso H _ e
      rw [heq] at hHlam
      exact lt_irrefl _ hHlam
  by_cases hlam : OMA.S_arxiv_2609_13666.spectralRadius
      (OMA.S_arxiv_2609_13666.ExtremalGraph k q r) ≤ OMA.S_arxiv_2609_13666.spectralRadius G
  · obtain ⟨e⟩ := key hlam
    have heq := spectralRadius_iso G _ e
    exact ⟨le_of_eq heq, fun _ => ⟨e⟩, fun _ => heq⟩
  · refine ⟨le_of_lt (lt_of_not_ge hlam), fun h => absurd (le_of_eq h.symm) hlam, ?_⟩
    rintro ⟨e⟩
    exact absurd (le_of_eq (spectralRadius_iso G _ e).symm) hlam

end OMA.R_arxiv_2609_13666_R1
