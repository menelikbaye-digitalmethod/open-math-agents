import OMAStatements.S_oeis_a373034

namespace OMA.S_oeis_a373034

open SimpleGraph

-- Relabel each retained graph using the same bijection as the ambient graph.
private theorem connectionCount_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u v : V) :
    connectionCount G u v = connectionCount H (e u) (e v) := by
  unfold connectionCount
  apply Nat.card_congr
  refine e.toEquiv.simpleGraph.subtypeEquiv (fun K => ?_)
  have hle : K ≤ G ↔ e.toEquiv.simpleGraph K ≤ H := by
    constructor
    · intro h a b hab
      exact e.symm.map_adj_iff.mp (h hab)
    · intro h a b hab
      apply e.map_adj_iff.mp
      apply h
      change K.Adj (e.toEquiv.symm (e.toEquiv a)) (e.toEquiv.symm (e.toEquiv b))
      rwa [e.toEquiv.symm_apply_apply, e.toEquiv.symm_apply_apply]
  have hreach : K.Reachable u v ↔
      (e.toEquiv.simpleGraph K).Reachable (e u) (e v) := by
    have h : K.Reachable (e.toEquiv.symm (e.toEquiv u)) (e.toEquiv.symm (e.toEquiv v)) ↔
        (e.toEquiv.simpleGraph K).Reachable (e u) (e v) :=
      SimpleGraph.Iso.reachable_iff (φ := SimpleGraph.Iso.comap e.toEquiv.symm K)
    rwa [e.toEquiv.symm_apply_apply, e.toEquiv.symm_apply_apply] at h
  exact and_congr hle hreach

private theorem hammingDist_reindex {n : ℕ} (σ : Equiv.Perm (Fin n))
    (a b : Fin n → Bool) :
    hammingDist (fun i => a (σ i)) (fun i => b (σ i)) = hammingDist a b := by
  unfold hammingDist
  apply Finset.card_bijective σ σ.bijective
  intro i
  simp

private theorem swap_apply_pair {a b c d : Bool} (h : a ≠ b ↔ c ≠ d) :
    Equiv.swap a c b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

-- Match the coordinates of disagreement, then flip individual bits as needed.
private theorem cube_pair_iso {n : ℕ} {x y u v : Fin n → Bool}
    (h : hammingDist x y = hammingDist u v) :
    ∃ e : cube n ≃g cube n, e x = u ∧ e y = v := by
  let f : {i : Fin n // x i ≠ y i} ≃ {i : Fin n // u i ≠ v i} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype, hammingDist] using h)
  let σ := f.extendSubtype
  have hσ (i : Fin n) : x i ≠ y i ↔ u (σ i) ≠ v (σ i) :=
    ⟨f.extendSubtype_mem i, fun hi => by
      by_contra! hxy
      exact f.extendSubtype_not_mem i (fun hne => hne hxy) hi⟩
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    (Equiv.piCongrLeft' (fun _ : Fin n => Bool) σ).trans
      (Equiv.piCongrRight fun i => Equiv.swap (x (σ.symm i)) (u i))
  have he (a b : Fin n → Bool) : hammingDist (e a) (e b) = hammingDist a b := by
    calc
      _ = hammingDist (fun i => a (σ.symm i)) (fun i => b (σ.symm i)) :=
        hammingDist_comp _ (fun i => (Equiv.swap (x (σ.symm i)) (u i)).injective)
      _ = _ := hammingDist_reindex σ.symm a b
  let g : cube n ≃g cube n :=
    { toEquiv := e
      map_rel_iff' := fun {a b} => by
        change hammingDist (e a) (e b) = 1 ↔ hammingDist a b = 1
        rw [he] }
  refine ⟨g, ?_, ?_⟩
  · funext i
    exact Equiv.swap_apply_left (x (σ.symm i)) (u i)
  · funext i
    change Equiv.swap (x (σ.symm i)) (u i) (y (σ.symm i)) = v i
    apply swap_apply_pair
    simpa only [Equiv.apply_symm_apply] using hσ (σ.symm i)

private theorem hammingDist_initialOnes {n k : ℕ} (hk : k ≤ n) :
    hammingDist (fun _ : Fin n => false) (initialOnes n k) = k := by
  simpa [hammingDist, initialOnes, Nat.min_eq_right hk] using
    (Fin.card_filter_val_lt (n := n) (m := k))

private theorem count_eq_T {n : ℕ} (x y : Fin n → Bool) :
    connectionCount (cube n) x y = T n (hammingDist x y) := by
  have hbound : hammingDist x y ≤ n := by
    simpa only [Fintype.card_fin] using hammingDist_le_card_fintype (x := x) (y := y)
  obtain ⟨e, hx, hy⟩ := cube_pair_iso (hammingDist_initialOnes hbound).symm
  simpa only [hx, hy, T] using connectionCount_iso e x y

private theorem hammingDist_cons {n : ℕ} (u v : Fin n → Bool) (a b : Bool) :
    hammingDist
        (Fin.cons (α := fun _ : Fin (n + 1) => Bool) a u)
        (Fin.cons (α := fun _ : Fin (n + 1) => Bool) b v) =
      hammingDist u v + if a = b then 0 else 1 := by
  rw [hammingDist, Fin.card_filter_univ_succ]
  by_cases hab : a = b <;> simp [hab, hammingDist]

-- The extra coordinate records which layer the vertex is in.
private def bunkbedIso (n : ℕ) : bunkbed n ≃g cube (n + 1) where
  toEquiv := (Equiv.prodComm (Fin n → Bool) Bool).trans (Fin.consEquiv (fun _ => Bool))
  map_rel_iff' := fun {x y} => by
    change hammingDist
          (Fin.cons (α := fun _ : Fin (n + 1) => Bool) x.2 x.1)
          (Fin.cons (α := fun _ : Fin (n + 1) => Bool) y.2 y.1) = 1 ↔
        (hammingDist x.1 y.1 = 1 ∧ x.2 = y.2) ∨ (x.2 ≠ y.2 ∧ x.1 = y.1)
    rw [hammingDist_cons]
    by_cases h : x.2 = y.2 <;> simp [h, hammingDist_eq_zero]

private theorem bunkbed_count (n : ℕ) (u v : Fin n → Bool) (a b : Bool) :
    connectionCount (bunkbed n) (u, a) (v, b) =
      T (n + 1) (hammingDist u v + if a = b then 0 else 1) := by
  rw [connectionCount_iso (bunkbedIso n) (u, a) (v, b)]
  change connectionCount (cube (n + 1))
    (Fin.cons (α := fun _ : Fin (n + 1) => Bool) a u)
    (Fin.cons (α := fun _ : Fin (n + 1) => Bool) b v) = _
  rw [count_eq_T, hammingDist_cons]

private theorem bunkbed_comparison (n : ℕ) (u v : Fin n → Bool) :
    connectionProbability (bunkbed n) (u, false) (v, true) ≤
      connectionProbability (bunkbed n) (u, false) (v, false) ↔
    T (n + 1) (hammingDist u v + 1) ≤ T (n + 1) (hammingDist u v) := by
  unfold connectionProbability
  have hden : (0 : ℚ) < 2 ^ Nat.card (bunkbed n).edgeSet := by positivity
  rw [div_le_div_iff_of_pos_right hden]
  have hlayers : (false : Bool) ≠ true := by decide
  simp only [bunkbed_count, if_neg hlayers, if_true, Nat.add_zero, Nat.cast_le]

end OMA.S_oeis_a373034

open OMA.S_oeis_a373034

theorem OMA.solution : type_of% @OMA.S_oeis_a373034.main := by
  intro n
  constructor
  · intro h k hk
    have hc := (bunkbed_comparison n (fun _ => false) (initialOnes n k)).mp
      (h (fun _ => false) (initialOnes n k))
    simpa only [hammingDist_initialOnes hk] using hc
  · intro h u v
    apply (bunkbed_comparison n u v).mpr
    apply h
    simpa only [Fintype.card_fin] using hammingDist_le_card_fintype (x := u) (y := v)
