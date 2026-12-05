import OMAStatements.S_arxiv_2508_12855

/-!
# Counterexample to Conjecture 1.1 of arXiv:2508.12855

We disprove `OMA.S_arxiv_2508_12855.main` using the 8-vertex color-critical 5-chromatic
graph `F = K₁ ∨ μ(K₃)`, where `μ(K₃)` is the 7-vertex Mycielskian of `K₃`.
For sufficiently large `m` and `n = 4m + 1`, we construct two `F`-free non-4-partite graphs
`G_star` and `G_edge` on `n` vertices and show that any `F`-free non-4-partite graph
with at least `e(G_edge) = 6m² + m + 2` edges has spectral radius strictly smaller than
`specRad G_star`.
-/

namespace Disproof_2508_12855

open OMA.S_arxiv_2508_12855

/-! ## Step 1: The graph `F = K₁ ∨ μ(K₃)` and its chromatic properties -/

/-- Adjacency predicate for `μ(K₃)` on `Fin 7`:
`0, 1, 2` form a triangle; `3` is adjacent to `1, 2`; `4` to `0, 2`; `5` to `0, 1`;
`6` is adjacent to `3, 4, 5`. -/
def muK3Adj (u v : Fin 7) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && (b == 1 || b == 2 || b == 4 || b == 5)) ||
  (a == 1 && (b == 2 || b == 3 || b == 5)) ||
  (a == 2 && (b == 3 || b == 4)) ||
  ((a == 3 || a == 4 || a == 5) && b == 6)

lemma muK3Adj_symm : Std.Symm (fun u v => muK3Adj u v = true) :=
  ⟨fun u v h => by fin_cases u <;> fin_cases v <;> revert h <;> decide⟩

lemma muK3Adj_irrefl : Std.Irrefl (fun u v => muK3Adj u v = true) :=
  ⟨fun u => by fin_cases u <;> decide⟩

/-- The 7-vertex Mycielskian of `K₃`. -/
def muK3 : SimpleGraph (Fin 7) where
  Adj u v := muK3Adj u v = true
  symm := muK3Adj_symm
  loopless := muK3Adj_irrefl

instance : DecidableRel muK3.Adj := fun u v => inferInstanceAs (Decidable (muK3Adj u v = true))

/-- Adjacency predicate for `F = K₁ ∨ μ(K₃)` on `Fin 8`, where vertex `7` is universal. -/
def FAdj (u v : Fin 8) : Bool :=
  if h : u.val < 7 ∧ v.val < 7 then
    muK3Adj ⟨u.val, h.1⟩ ⟨v.val, h.2⟩
  else
    u ≠ v

lemma FAdj_symm : Std.Symm (fun u v => FAdj u v = true) :=
  ⟨fun u v h => by fin_cases u <;> fin_cases v <;> revert h <;> decide⟩

lemma FAdj_irrefl : Std.Irrefl (fun u v => FAdj u v = true) :=
  ⟨fun u => by fin_cases u <;> decide⟩

/-- The 8-vertex graph `F = K₁ ∨ μ(K₃)`. -/
def F : SimpleGraph (Fin 8) where
  Adj u v := FAdj u v = true
  symm := FAdj_symm
  loopless := FAdj_irrefl

instance : DecidableRel F.Adj := fun u v => inferInstanceAs (Decidable (FAdj u v = true))

lemma muK3_not_colorable_3 : ¬ muK3.Colorable 3 := by
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h02 : c 0 ≠ c 2 := c.valid (by decide)
  have h12 : c 1 ≠ c 2 := c.valid (by decide)
  have h31 : c 3 ≠ c 1 := c.valid (by decide)
  have h32 : c 3 ≠ c 2 := c.valid (by decide)
  have h40 : c 4 ≠ c 0 := c.valid (by decide)
  have h42 : c 4 ≠ c 2 := c.valid (by decide)
  have h50 : c 5 ≠ c 0 := c.valid (by decide)
  have h51 : c 5 ≠ c 1 := c.valid (by decide)
  have h63 : c 6 ≠ c 3 := c.valid (by decide)
  have h64 : c 6 ≠ c 4 := c.valid (by decide)
  have h65 : c 6 ≠ c 5 := c.valid (by decide)
  have hc3 : c 3 = c 0 := by
    rcases (by omega : c 0 = 0 ∨ c 0 = 1 ∨ c 0 = 2) with h0 | h0 | h0 <;>
    rcases (by omega : c 1 = 0 ∨ c 1 = 1 ∨ c 1 = 2) with h1 | h1 | h1 <;>
    rcases (by omega : c 2 = 0 ∨ c 2 = 1 ∨ c 2 = 2) with h2 | h2 | h2 <;>
    rcases (by omega : c 3 = 0 ∨ c 3 = 1 ∨ c 3 = 2) with h3 | h3 | h3 <;>
    omega
  have hc4 : c 4 = c 1 := by
    rcases (by omega : c 0 = 0 ∨ c 0 = 1 ∨ c 0 = 2) with h0 | h0 | h0 <;>
    rcases (by omega : c 1 = 0 ∨ c 1 = 1 ∨ c 1 = 2) with h1 | h1 | h1 <;>
    rcases (by omega : c 2 = 0 ∨ c 2 = 1 ∨ c 2 = 2) with h2 | h2 | h2 <;>
    rcases (by omega : c 4 = 0 ∨ c 4 = 1 ∨ c 4 = 2) with h4 | h4 | h4 <;>
    omega
  have hc5 : c 5 = c 2 := by
    rcases (by omega : c 0 = 0 ∨ c 0 = 1 ∨ c 0 = 2) with h0 | h0 | h0 <;>
    rcases (by omega : c 1 = 0 ∨ c 1 = 1 ∨ c 1 = 2) with h1 | h1 | h1 <;>
    rcases (by omega : c 2 = 0 ∨ c 2 = 1 ∨ c 2 = 2) with h2 | h2 | h2 <;>
    rcases (by omega : c 5 = 0 ∨ c 5 = 1 ∨ c 5 = 2) with h5 | h5 | h5 <;>
    omega
  rw [hc3] at h63
  rw [hc4] at h64
  rw [hc5] at h65
  omega

lemma F_not_colorable_4 : ¬ F.Colorable 4 := by
  rintro ⟨c⟩
  have hne : ∀ u : Fin 7, c u.castSucc ≠ c 7 := fun u =>
    c.valid (by fin_cases u <;> decide)
  let hdrop : ∀ a b : Fin 4, a ≠ b → Fin 3 := fun a b h =>
    if hlt : a.val < b.val then ⟨a.val, by omega⟩
    else ⟨a.val - 1, by
      have : a.val ≠ b.val := fun heq => h (Fin.ext heq)
      omega⟩
  have hdrop_inj : ∀ (a₁ a₂ b : Fin 4) (h1 : a₁ ≠ b) (h2 : a₂ ≠ b),
      hdrop a₁ b h1 = hdrop a₂ b h2 → a₁ = a₂ := by
    intro a₁ a₂ b h1 h2 heq
    dsimp [hdrop] at heq
    split_ifs at heq with ha1 ha2 <;> apply Fin.ext <;>
      have : a₁.val ≠ b.val := fun h => h1 (Fin.ext h) <;>
      have : a₂.val ≠ b.val := fun h => h2 (Fin.ext h) <;>
      have := congrArg Fin.val heq <;> dsimp at this <;> omega
  refine muK3_not_colorable_3 ⟨SimpleGraph.Coloring.mk
    (fun u => hdrop (c u.castSucc) (c 7) (hne u)) ?_⟩
  intro u v huv hEq
  have hc : c u.castSucc = c v.castSucc :=
    hdrop_inj (c u.castSucc) (c v.castSucc) (c 7) (hne u) (hne v) hEq
  have hF : F.Adj u.castSucc v.castSucc := by
    fin_cases u <;> fin_cases v <;> revert huv <;> decide
  exact c.valid hF hc

lemma F_colorable_5 : F.Colorable 5 := by
  refine ⟨SimpleGraph.Coloring.mk ![0, 1, 2, 0, 1, 2, 3, 4] ?_⟩
  intro u v huv
  fin_cases u <;> fin_cases v <;> revert huv <;> decide

lemma F_chromaticNumber : F.chromaticNumber = (4 + 1 : ℕ) := by
  have hle : F.chromaticNumber ≤ (5 : ℕ) :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mpr F_colorable_5
  have hnot4 : ¬ (F.chromaticNumber ≤ (4 : ℕ)) := by
    rw [SimpleGraph.chromaticNumber_le_iff_colorable]
    exact F_not_colorable_4
  have h5 : (5 : ℕ∞) ≤ F.chromaticNumber := by
    by_contra hlt
    push Not at hlt
    have : F.chromaticNumber ≤ (4 : ℕ) := Order.le_of_lt_succ hlt
    exact hnot4 this
  exact le_antisymm hle h5

lemma F_colorCritical : ColorCritical F := by
  refine ⟨6, 7, by decide, ?_⟩
  rw [F_chromaticNumber]
  have h4 : (F.deleteEdges {s(6, 7)}).Colorable 4 := by
    refine ⟨SimpleGraph.Coloring.mk ![0, 1, 2, 0, 1, 2, 3, 3] ?_⟩
    intro u v huv
    rw [SimpleGraph.deleteEdges_adj] at huv
    fin_cases u <;> fin_cases v <;> revert huv <;> decide
  have hle : (F.deleteEdges {s(6, 7)}).chromaticNumber ≤ (4 : ℕ) :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mpr h4
  exact lt_of_le_of_lt hle (by decide : ((4 : ℕ) : ℕ∞) < ((4 + 1 : ℕ) : ℕ∞))

/-- Constructor for an embedding `F.Copy G` from 8 pairwise distinct vertices with the 19 edges of `F`. -/
def mkFCopy {V : Type*} {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 v5 v6 v7 : V)
    (hinj : (![v0, v1, v2, v3, v4, v5, v6, v7] : Fin 8 → V).Injective)
    (e01 : G.Adj v0 v1) (e02 : G.Adj v0 v2) (e04 : G.Adj v0 v4) (e05 : G.Adj v0 v5)
    (e12 : G.Adj v1 v2) (e13 : G.Adj v1 v3) (e15 : G.Adj v1 v5)
    (e23 : G.Adj v2 v3) (e24 : G.Adj v2 v4)
    (e36 : G.Adj v3 v6) (e46 : G.Adj v4 v6) (e56 : G.Adj v5 v6)
    (e07 : G.Adj v0 v7) (e17 : G.Adj v1 v7) (e27 : G.Adj v2 v7) (e37 : G.Adj v3 v7)
    (e47 : G.Adj v4 v7) (e57 : G.Adj v5 v7) (e67 : G.Adj v6 v7) :
    F.Copy G where
  toHom :=
    { toFun := ![v0, v1, v2, v3, v4, v5, v6, v7]
      map_rel' := by
        intro a b hab
        fin_cases a <;> fin_cases b <;>
          first
          | exact absurd hab (by decide)
          | exact e01 | exact e01.symm
          | exact e02 | exact e02.symm
          | exact e04 | exact e04.symm
          | exact e05 | exact e05.symm
          | exact e12 | exact e12.symm
          | exact e13 | exact e13.symm
          | exact e15 | exact e15.symm
          | exact e23 | exact e23.symm
          | exact e24 | exact e24.symm
          | exact e36 | exact e36.symm
          | exact e46 | exact e46.symm
          | exact e56 | exact e56.symm
          | exact e07 | exact e07.symm
          | exact e17 | exact e17.symm
          | exact e27 | exact e27.symm
          | exact e37 | exact e37.symm
          | exact e47 | exact e47.symm
          | exact e57 | exact e57.symm
          | exact e67 | exact e67.symm }
  injective' := hinj

/-- `F`-freeness implies `K_{2,2,2,1,1}`-freeness: if 8 vertices form parts
`{a0, b0}`, `{a1, b1}`, `{a2, b2}`, `{c3}`, `{c4}` with all cross-edges present,
`F` embeds in `G`. -/
lemma F_copy_of_K22211 {V : Type*} {G : SimpleGraph V}
    (a0 b0 a1 b1 a2 b2 c3 c4 : V)
    (hinj : ![a0, a1, a2, b0, b1, b2, c3, c4].Injective)
    (h01 : G.Adj a0 a1) (h02 : G.Adj a0 a2) (h0b1 : G.Adj a0 b1) (h0b2 : G.Adj a0 b2)
    (h12 : G.Adj a1 a2) (h1b0 : G.Adj a1 b0) (h1b2 : G.Adj a1 b2)
    (h2b0 : G.Adj a2 b0) (h2b1 : G.Adj a2 b1)
    (hb0c3 : G.Adj b0 c3) (hb1c3 : G.Adj b1 c3) (hb2c3 : G.Adj b2 c3)
    (ha0c4 : G.Adj a0 c4) (ha1c4 : G.Adj a1 c4) (ha2c4 : G.Adj a2 c4)
    (hb0c4 : G.Adj b0 c4) (hb1c4 : G.Adj b1 c4) (hb2c4 : G.Adj b2 c4)
    (hc3c4 : G.Adj c3 c4) :
    Nonempty (F.Copy G) :=
  ⟨mkFCopy a0 a1 a2 b0 b1 b2 c3 c4 hinj
    h01 h02 h0b1 h0b2 h12 h1b0 h1b2 h2b0 h2b1 hb0c3 hb1c3 hb2c3
    ha0c4 ha1c4 ha2c4 hb0c4 hb1c4 hb2c4 hc3c4⟩

/-! ## Step 2: Spectral radius and Rayleigh quotient toolkit -/

section SpectralToolkit

open Matrix

lemma adjMatrix_congr {n : ℕ} (G : SimpleGraph (Fin n)) (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.adjMatrix ℝ _ G d₁ _ _ = @SimpleGraph.adjMatrix ℝ _ G d₂ _ _ := by
  ext i j
  simp [SimpleGraph.adjMatrix_apply]

lemma adjMatrix_isHermitian {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, G.adj_comm]

lemma specRad_eq_max_eig {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    let hA := adjMatrix_isHermitian G
    ∃ j₀ : Fin n, sSup (spectrum ℝ (G.adjMatrix ℝ)) = hA.eigenvalues j₀ ∧
      ∀ j : Fin n, hA.eigenvalues j ≤ sSup (spectrum ℝ (G.adjMatrix ℝ)) := by
  intro hA
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hspec : spectrum ℝ (G.adjMatrix ℝ) = Set.range hA.eigenvalues :=
    hA.spectrum_real_eq_range_eigenvalues
  obtain ⟨j₀, hj₀⟩ := Finite.exists_max hA.eigenvalues
  have hsup : sSup (Set.range hA.eigenvalues) = hA.eigenvalues j₀ := by
    apply csSup_eq_of_forall_le_of_forall_lt_exists_gt (Set.range_nonempty _)
    · rintro _ ⟨j, rfl⟩
      exact hj₀ j
    · intro w hw
      exact ⟨hA.eigenvalues j₀, ⟨j₀, rfl⟩, hw⟩
  refine ⟨j₀, by rw [hspec, hsup], fun j => ?_⟩
  rw [hspec, hsup]
  exact hj₀ j

lemma rayleigh_le_specRad {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, v i * (G.adjMatrix ℝ) i j * v j) ≤
      sSup (spectrum ℝ (G.adjMatrix ℝ)) * ∑ i : Fin n, v i ^ 2 := by
  let hA := adjMatrix_isHermitian G
  obtain ⟨j₀, _, hle⟩ := specRad_eq_max_eig hn G
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  let b := hA.eigenvectorBasis
  have hx : ∑ k : Fin n, inner ℝ (b k) x • b k = x := b.sum_repr' x
  have hnorm : ∑ k : Fin n, (inner ℝ (b k) x) ^ 2 = ∑ i : Fin n, v i ^ 2 := by
    have h1 : ∑ k : Fin n, (inner ℝ (b k) x) ^ 2 = inner ℝ x x := by
      have h0 := b.sum_inner_mul_inner x x
      calc ∑ k : Fin n, (inner ℝ (b k) x) ^ 2
          = ∑ k : Fin n, inner ℝ x (b k) * inner ℝ (b k) x := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [real_inner_comm x (b k), sq]
        _ = inner ℝ x x := h0
    rw [h1, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [x, sq]
  let Ax : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((G.adjMatrix ℝ).mulVec v)
  have hAx_inner : inner ℝ x Ax = ∑ i : Fin n, ∑ j : Fin n, v i * (G.adjMatrix ℝ) i j * v j := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [x, Ax, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hAx_eq : Ax = ∑ k : Fin n, (hA.eigenvalues k * inner ℝ (b k) x) • b k := by
    have hmul : ∀ k : Fin n, (G.adjMatrix ℝ).mulVec (b k).ofLp = hA.eigenvalues k • (b k).ofLp :=
      hA.mulVec_eigenvectorBasis
    ext i
    have hxi : ∀ m : Fin n, v m = ∑ k : Fin n, inner ℝ (b k) x * (b k).ofLp m := fun m => by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z.ofLp m) hx
      simpa [x] using this.symm
    simp only [Ax, Matrix.mulVec, dotProduct]
    calc ∑ j, (G.adjMatrix ℝ) i j * v j
        = ∑ j, (G.adjMatrix ℝ) i j * ∑ k, inner ℝ (b k) x * (b k).ofLp j := by
          refine Finset.sum_congr rfl fun j _ => by rw [hxi j]
      _ = ∑ k, inner ℝ (b k) x * ∑ j, (G.adjMatrix ℝ) i j * (b k).ofLp j := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ k, inner ℝ (b k) x * (hA.eigenvalues k * (b k).ofLp i) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk := congrArg (fun f : Fin n → ℝ => f i) (hmul k)
          simpa [Matrix.mulVec, dotProduct] using congrArg (inner ℝ (b k) x * ·) hk
      _ = (∑ k, (hA.eigenvalues k * inner ℝ (b k) x) • b k).ofLp i := by
          simp [mul_comm, mul_left_comm, mul_assoc]
  have hinner_eq : inner ℝ x Ax = ∑ k : Fin n, hA.eigenvalues k * (inner ℝ (b k) x) ^ 2 := by
    rw [hAx_eq, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right, real_inner_comm x (b k)]
    ring
  rw [← hAx_inner, hinner_eq, ← hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  exact mul_le_mul_of_nonneg_right (hle k) (sq_nonneg _)

lemma specRad_nonneg {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    0 ≤ sSup (spectrum ℝ (G.adjMatrix ℝ)) := by
  have hray := rayleigh_le_specRad hn G (fun _ => (1 : ℝ))
  have hnonneg : (0 : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, (1 : ℝ) * (G.adjMatrix ℝ) i j * 1 := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    simp only [one_mul, mul_one, SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  have hsum : ∑ _i : Fin n, (1 : ℝ) ^ 2 = n := by simp
  rw [hsum] at hray
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  nlinarith

lemma exists_nonneg_perron_vec {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ y : Fin n → ℝ,
      (∀ i, 0 ≤ y i) ∧
      (∑ i, y i ^ 2 = n) ∧
      (sSup (spectrum ℝ (G.adjMatrix ℝ)) * n ≤
        ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then y i * y j else 0) ∧
      (∀ i : Fin n, sSup (spectrum ℝ (G.adjMatrix ℝ)) * y i ≤
        ∑ j : Fin n, if G.Adj i j then y j else 0) := by
  let hA := adjMatrix_isHermitian G
  obtain ⟨j₀, hj₀, _⟩ := specRad_eq_max_eig hn G
  let lam := sSup (spectrum ℝ (G.adjMatrix ℝ))
  have hlam0 : 0 ≤ lam := specRad_nonneg hn G
  let u : Fin n → ℝ := (hA.eigenvectorBasis j₀).ofLp
  have hu_norm : ∑ i : Fin n, u i ^ 2 = 1 := by
    have h1 : ‖hA.eigenvectorBasis j₀‖ = 1 := hA.eigenvectorBasis.orthonormal.1 j₀
    have h2 : inner ℝ (hA.eigenvectorBasis j₀) (hA.eigenvectorBasis j₀) = 1 := by
      rw [real_inner_self_eq_norm_sq, h1, one_pow]
    rw [PiLp.inner_apply] at h2
    simpa [u, RCLike.inner_apply, conj_trivial, sq] using h2
  have hu_eig : ∀ i : Fin n, ∑ j : Fin n, (G.adjMatrix ℝ) i j * u j = lam * u i := fun i => by
    have hmul := congrArg (fun f : Fin n → ℝ => f i) (hA.mulVec_eigenvectorBasis j₀)
    simpa [u, Matrix.mulVec, dotProduct, lam, hj₀] using hmul
  let c : ℝ := Real.sqrt n
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  let y : Fin n → ℝ := fun i => c * |u i|
  have hrow : ∀ i : Fin n, lam * y i ≤ ∑ j : Fin n, if G.Adj i j then y j else 0 := by
    intro i
    have h1 : lam * |u i| = |∑ j : Fin n, (G.adjMatrix ℝ) i j * u j| := by
      rw [hu_eig i, abs_mul, abs_of_nonneg hlam0]
    have h2 : |∑ j : Fin n, (G.adjMatrix ℝ) i j * u j| ≤
        ∑ j : Fin n, |(G.adjMatrix ℝ) i j * u j| := Finset.abs_sum_le_sum_abs _ _
    have h3 : ∑ j : Fin n, |(G.adjMatrix ℝ) i j * u j| =
        ∑ j : Fin n, if G.Adj i j then |u j| else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [SimpleGraph.adjMatrix_apply]
      split_ifs <;> simp
    have hle : lam * |u i| ≤ ∑ j : Fin n, if G.Adj i j then |u j| else 0 := by linarith
    calc lam * y i
        = c * (lam * |u i|) := by simp only [y]; ring
      _ ≤ c * ∑ j : Fin n, (if G.Adj i j then |u j| else 0) :=
          mul_le_mul_of_nonneg_left hle hc0
      _ = ∑ j : Fin n, if G.Adj i j then y j else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp [y]
  have hysq : ∑ i : Fin n, y i ^ 2 = n := by
    calc ∑ i : Fin n, y i ^ 2
        = c ^ 2 * ∑ i : Fin n, u i ^ 2 := by
          simp_rw [y, mul_pow, sq_abs, Finset.mul_sum]
      _ = (n : ℝ) * 1 := by
          rw [hu_norm, Real.sq_sqrt (Nat.cast_nonneg n)]
      _ = n := mul_one _
  refine ⟨y, fun i => mul_nonneg hc0 (abs_nonneg _), hysq, ?_, hrow⟩
  calc lam * n
      = ∑ i : Fin n, y i * (lam * y i) := by
        rw [← hysq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i : Fin n, y i * ∑ j : Fin n, (if G.Adj i j then y j else 0) := by
        refine Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hrow i) (mul_nonneg hc0 (abs_nonneg _))
    _ = ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then y i * y j else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

lemma specRad_ge_rayleigh {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then v i * v j else 0) ≤
      specRad G * ∑ i : Fin n, v i ^ 2 := by
  have h := rayleigh_le_specRad hn G v
  have hsum : (∑ i : Fin n, ∑ j : Fin n, v i * (G.adjMatrix ℝ) i j * v j) =
      ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then v i * v j else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> ring
  rw [hsum] at h
  have hcongr := adjMatrix_congr G ‹DecidableRel G.Adj› (fun a b => Classical.propDecidable (G.Adj a b))
  simpa [specRad, hcongr] using h

lemma exists_perron_vec {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ y : Fin n → ℝ,
      (∀ i, 0 ≤ y i) ∧
      (∑ i, y i ^ 2 = n) ∧
      (specRad G * n ≤
        ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then y i * y j else 0) ∧
      (∀ i : Fin n, specRad G * y i ≤
        ∑ j : Fin n, if G.Adj i j then y j else 0) := by
  have h := exists_nonneg_perron_vec hn G
  have hcongr := adjMatrix_congr G ‹DecidableRel G.Adj› (fun a b => Classical.propDecidable (G.Adj a b))
  simpa [specRad, hcongr] using h

lemma card_edgeSet_eq_edgeFinset_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Nat.card G.edgeSet = G.edgeFinset.card := by
  rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]

end SpectralToolkit

/-! ## Step 3: Explicit constructions `G_star` and `G_edge` on `4m + 1` vertices -/

section Constructions

/-- Adjacency predicate for `G_star m` on `Fin (4 * m + 1)`:
`T(4m, 4)` minus the `K₄` on `{0, 1, 2, 3}`, plus vertex `4m` joined to `{0, 1, 2, 3}`. -/
def G_star_adj (m : ℕ) (u v : Fin (4 * m + 1)) : Bool :=
  if u.val < 4 * m ∧ v.val < 4 * m then
    (u.val % 4 != v.val % 4) && !(u.val < 4 && v.val < 4)
  else if u.val == 4 * m && v.val < 4 * m then
    v.val < 4
  else if v.val == 4 * m && u.val < 4 * m then
    u.val < 4
  else
    false

lemma G_star_adj_symm (m : ℕ) : Std.Symm (fun u v : Fin (4 * m + 1) => G_star_adj m u v = true) := by
  refine ⟨fun u v h => ?_⟩
  have hu_lt := u.isLt
  have hv_lt := v.isLt
  dsimp [G_star_adj] at h ⊢
  by_cases hu : u.val < 4 * m <;> by_cases hv : v.val < 4 * m
  · rw [if_pos ⟨hu, hv⟩] at h
    rw [if_pos ⟨hv, hu⟩]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at h ⊢
    exact ⟨Ne.symm h.1, by tauto⟩
  · have hv_eq : v.val = 4 * m := by omega
    have hu_ne : u.val ≠ 4 * m := by omega
    rw [if_neg (by tauto), if_neg (by simp [hu_ne]), if_pos (by simp [hv_eq, hu])] at h
    rw [if_neg (by tauto), if_pos (by simp [hv_eq, hu])]
    exact h
  · have hu_eq : u.val = 4 * m := by omega
    have hv_ne : v.val ≠ 4 * m := by omega
    rw [if_neg (by tauto), if_pos (by simp [hu_eq, hv])] at h
    rw [if_neg (by tauto), if_neg (by simp [hv_ne]), if_pos (by simp [hu_eq, hv])]
    exact h
  · rw [if_neg (by tauto), if_neg (by simp [hv]), if_neg (by simp [hu])] at h
    cases h

lemma G_star_adj_irrefl (m : ℕ) : Std.Irrefl (fun u v : Fin (4 * m + 1) => G_star_adj m u v = true) := by
  refine ⟨fun u h => ?_⟩
  by_cases hu : u.val < 4 * m
  · simp [G_star_adj, hu] at h
  · simp [G_star_adj, hu] at h

def G_star (m : ℕ) : SimpleGraph (Fin (4 * m + 1)) where
  Adj u v := G_star_adj m u v = true
  symm := G_star_adj_symm m
  loopless := G_star_adj_irrefl m

instance (m : ℕ) : DecidableRel (G_star m).Adj :=
  fun u v => inferInstanceAs (Decidable (G_star_adj m u v = true))

lemma G_star_adj_lt {m : ℕ} {u v : Fin (4 * m + 1)} (hu : u.val < 4 * m) (hv : v.val < 4 * m) :
    (G_star m).Adj u v ↔ u.val % 4 ≠ v.val % 4 ∧ ¬ (u.val < 4 ∧ v.val < 4) := by
  change G_star_adj m u v = true ↔ _
  simp only [G_star_adj, hu, hv, and_self, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_and]
  tauto

lemma G_star_adj_apex_left {m : ℕ} (hm : 1 ≤ m) {v : Fin (4 * m + 1)} (hv : v.val < 4) :
    (G_star m).Adj ⟨4 * m, by omega⟩ v := by
  change G_star_adj m ⟨4 * m, by omega⟩ v = true
  simp [G_star_adj, show v.val < 4 * m by omega, hv]

lemma G_star_adj_apex_left_iff {m : ℕ} {v : Fin (4 * m + 1)} :
    (G_star m).Adj ⟨4 * m, by omega⟩ v → v.val < 4 := by
  change G_star_adj m ⟨4 * m, by omega⟩ v = true → _
  simp only [G_star_adj]
  split_ifs <;> simp_all

lemma G_star_not_colorable_4 {m : ℕ} (hm : 3 ≤ m) : ¬ (G_star m).Colorable 4 := by
  rintro ⟨c⟩
  let v : Fin 8 → Fin (4 * m + 1) := fun k => ⟨k.val, by omega⟩
  have hadj_pair : ∀ a b : Fin 8,
      a.val % 4 ≠ b.val % 4 → (4 ≤ a.val ∨ 4 ≤ b.val) → c (v a) ≠ c (v b) := by
    intro a b hmod h4
    have ha : (v a).val < 4 * m := by dsimp [v]; have := a.isLt; omega
    have hb : (v b).val < 4 * m := by dsimp [v]; have := b.isLt; omega
    refine c.valid ((G_star_adj_lt ha hb).mpr ⟨hmod, ?_⟩)
    dsimp [v]; omega
  have h45 := hadj_pair 4 5 (by decide) (by decide)
  have h46 := hadj_pair 4 6 (by decide) (by decide)
  have h47 := hadj_pair 4 7 (by decide) (by decide)
  have h56 := hadj_pair 5 6 (by decide) (by decide)
  have h57 := hadj_pair 5 7 (by decide) (by decide)
  have h67 := hadj_pair 6 7 (by decide) (by decide)
  have h05 := hadj_pair 0 5 (by decide) (by decide)
  have h06 := hadj_pair 0 6 (by decide) (by decide)
  have h07 := hadj_pair 0 7 (by decide) (by decide)
  have h14 := hadj_pair 1 4 (by decide) (by decide)
  have h16 := hadj_pair 1 6 (by decide) (by decide)
  have h17 := hadj_pair 1 7 (by decide) (by decide)
  have h24 := hadj_pair 2 4 (by decide) (by decide)
  have h25 := hadj_pair 2 5 (by decide) (by decide)
  have h27 := hadj_pair 2 7 (by decide) (by decide)
  have h34 := hadj_pair 3 4 (by decide) (by decide)
  have h35 := hadj_pair 3 5 (by decide) (by decide)
  have h36 := hadj_pair 3 6 (by decide) (by decide)
  have hx0 : c ⟨4 * m, by omega⟩ ≠ c (v 0) :=
    c.valid (G_star_adj_apex_left (by omega) (show (v 0).val < 4 by dsimp [v]; omega))
  have hx1 : c ⟨4 * m, by omega⟩ ≠ c (v 1) :=
    c.valid (G_star_adj_apex_left (by omega) (show (v 1).val < 4 by dsimp [v]; omega))
  have hx2 : c ⟨4 * m, by omega⟩ ≠ c (v 2) :=
    c.valid (G_star_adj_apex_left (by omega) (show (v 2).val < 4 by dsimp [v]; omega))
  have hx3 : c ⟨4 * m, by omega⟩ ≠ c (v 3) :=
    c.valid (G_star_adj_apex_left (by omega) (show (v 3).val < 4 by dsimp [v]; omega))
  have huniq : ∀ a b d e x : Fin 4,
      a ≠ b → a ≠ d → a ≠ e → b ≠ d → b ≠ e → d ≠ e →
      x ≠ b → x ≠ d → x ≠ e → x = a := by
    intro a b d e x; omega
  have hc0 : c (v 0) = c (v 4) := huniq _ _ _ _ _ h45 h46 h47 h56 h57 h67 h05 h06 h07
  have hc1 : c (v 1) = c (v 5) := huniq _ _ _ _ _ h45.symm h56 h57 h46 h47 h67 h14 h16 h17
  have hc2 : c (v 2) = c (v 6) := huniq _ _ _ _ _ h46.symm h56.symm h67 h45 h47 h57 h24 h25 h27
  have hc3 : c (v 3) = c (v 7) := huniq _ _ _ _ _ h47.symm h57.symm h67.symm h45 h46 h56 h34 h35 h36
  rw [hc0] at hx0
  rw [hc1] at hx1
  rw [hc2] at hx2
  rw [hc3] at hx3
  have hexh : ∀ a b d e x : Fin 4,
      a ≠ b → a ≠ d → a ≠ e → b ≠ d → b ≠ e → d ≠ e →
      x ≠ a → x ≠ b → x ≠ d → x ≠ e → False := by
    intro a b d e x; omega
  exact hexh _ _ _ _ _ h45 h46 h47 h56 h57 h67 hx0 hx1 hx2 hx3

lemma G_star_free {m : ℕ} : F.Free (G_star m) := by
  rintro ⟨φ⟩
  let z := φ 7
  by_cases hz : z.val = 4 * m
  · have hlt : ∀ i : Fin 7, (φ i.castSucc).val < 4 := fun i => by
      have hadj : (G_star m).Adj z (φ i.castSucc) := φ.toHom.map_rel (by fin_cases i <;> decide)
      have hz_eq : z = ⟨4 * m, by omega⟩ := Fin.ext hz
      rw [hz_eq] at hadj
      exact G_star_adj_apex_left_iff hadj
    let g : Fin 7 → Fin 4 := fun i => ⟨(φ i.castSucc).val, hlt i⟩
    have hginj : g.Injective := fun a b hab => by
      have hval : (g a).val = (g b).val := congrArg Fin.val hab
      exact Fin.castSucc_injective 7 (φ.injective (Fin.ext hval))
    have hcard := Fintype.card_le_of_injective g hginj
    simp at hcard
  · have hz_lt : z.val < 4 * m := by omega
    have hno_apex : ∀ i : Fin 7, (φ i.castSucc).val < 4 * m := by
      intro i
      by_contra hge
      have hi_val : (φ i.castSucc).val = 4 * m := by
        have := (φ i.castSucc).isLt
        omega
      have hi_eq : φ i.castSucc = ⟨4 * m, by omega⟩ := Fin.ext hi_val
      have hzi : (G_star m).Adj (φ i.castSucc) z :=
        (φ.toHom.map_rel (by fin_cases i <;> decide)).symm
      rw [hi_eq] at hzi
      have hzi4 := G_star_adj_apex_left_iff hzi
      have hj_exists : ∃ j : Fin 7, muK3.Adj i j := by
        fin_cases i
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨3, by decide⟩
      obtain ⟨j, hij⟩ := hj_exists
      have hFij : F.Adj i.castSucc j.castSucc := by
        fin_cases i <;> fin_cases j <;> revert hij <;> decide
      have hij_adj : (G_star m).Adj (φ i.castSucc) (φ j.castSucc) := φ.toHom.map_rel hFij
      rw [hi_eq] at hij_adj
      have hij4 := G_star_adj_apex_left_iff hij_adj
      have hzj : (G_star m).Adj z (φ j.castSucc) := φ.toHom.map_rel (by fin_cases j <;> decide)
      have hj_lt : (φ j.castSucc).val < 4 * m := by
        have hne : φ j.castSucc ≠ φ i.castSucc := fun heq => by
          have hij_eq := Fin.castSucc_injective 7 (φ.injective heq)
          subst hij_eq
          exact muK3.loopless.irrefl _ hij
        have := (φ j.castSucc).isLt
        by_contra hj_ge
        exact hne (Fin.ext (by omega))
      rw [G_star_adj_lt hz_lt hj_lt] at hzj
      exact hzj.2 ⟨hzi4, hij4⟩
    let c4 : Fin 7 → Fin 4 := fun i => ⟨(φ i.castSucc).val % 4, by omega⟩
    have hc4_ne : ∀ i : Fin 7, c4 i ≠ ⟨z.val % 4, by omega⟩ := fun i heq => by
      have hadj : (G_star m).Adj z (φ i.castSucc) := φ.toHom.map_rel (by fin_cases i <;> decide)
      rw [G_star_adj_lt hz_lt (hno_apex i)] at hadj
      exact hadj.1 (congrArg Fin.val heq).symm
    let hdrop : ∀ a b : Fin 4, a ≠ b → Fin 3 := fun a b h =>
      if hlt : a.val < b.val then ⟨a.val, by omega⟩
      else ⟨a.val - 1, by
        have : a.val ≠ b.val := fun heq => h (Fin.ext heq)
        omega⟩
    have hdrop_inj : ∀ (a₁ a₂ b : Fin 4) (h1 : a₁ ≠ b) (h2 : a₂ ≠ b),
        hdrop a₁ b h1 = hdrop a₂ b h2 → a₁ = a₂ := by
      intro a₁ a₂ b h1 h2 heq
      dsimp [hdrop] at heq
      split_ifs at heq with ha1 ha2 <;> apply Fin.ext <;>
        have : a₁.val ≠ b.val := fun h => h1 (Fin.ext h) <;>
        have : a₂.val ≠ b.val := fun h => h2 (Fin.ext h) <;>
        have := congrArg Fin.val heq <;> dsimp at this <;> omega
    refine muK3_not_colorable_3 ⟨SimpleGraph.Coloring.mk
      (fun i => hdrop (c4 i) ⟨z.val % 4, by omega⟩ (hc4_ne i)) ?_⟩
    intro u v huv heq
    have hc_eq := hdrop_inj (c4 u) (c4 v) ⟨z.val % 4, by omega⟩ (hc4_ne u) (hc4_ne v) heq
    have hF : F.Adj u.castSucc v.castSucc := by
      fin_cases u <;> fin_cases v <;> revert huv <;> decide
    have hadj : (G_star m).Adj (φ u.castSucc) (φ v.castSucc) := φ.toHom.map_rel hF
    rw [G_star_adj_lt (hno_apex u) (hno_apex v)] at hadj
    exact hadj.1 (congrArg Fin.val hc_eq)

lemma G_star_specRad_ge {m : ℕ} (hm : 3 ≤ m) :
    3 * (m : ℝ) - 3 / (m : ℝ) ≤ specRad (G_star m) := by
  let n := 4 * m + 1
  have hn : 0 < n := by omega
  let v : Fin n → ℝ := fun i => if i.val < 4 * m then 1 else 0
  have hray := specRad_ge_rayleigh hn (G_star m) v
  have hcard_lt4m : (Finset.univ.filter fun i : Fin n => i.val < 4 * m).card = 4 * m := by
    let e : Fin (4 * m) ≃ {i : Fin n // i.val < 4 * m} :=
      { toFun := fun k => ⟨⟨k.val, by omega⟩, k.isLt⟩
        invFun := fun k => ⟨k.1.val, k.2⟩
        left_inv := fun k => by ext; rfl
        right_inv := fun k => by ext; rfl }
    rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin]
  have hvsq : ∑ i : Fin n, v i ^ 2 = (4 * m : ℝ) := by
    calc ∑ i : Fin n, v i ^ 2
        = ∑ i : Fin n, if i.val < 4 * m then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [v]
          split_ifs <;> norm_num
      _ = ((Finset.univ.filter fun i : Fin n => i.val < 4 * m).card : ℝ) := by
          simp
      _ = (4 * m : ℝ) := by rw [hcard_lt4m]; push_cast; ring
  have hquad : ∑ i : Fin n, ∑ j : Fin n, (if (G_star m).Adj i j then v i * v j else 0) =
      12 * (m : ℝ) ^ 2 - 12 := by
    have hsub1 : ∀ i : Fin n, i.val < 4 * m →
        (Finset.univ.filter fun j : Fin n => j.val < 4 * m ∧ i.val % 4 ≠ j.val % 4).card = 3 * m := by
      intro i hi
      let r := i.val % 4
      let e : {p : Fin m × Fin 4 // p.2.val ≠ r} ≃
          {j : Fin n // j.val < 4 * m ∧ i.val % 4 ≠ j.val % 4} :=
        { toFun := fun p =>
            ⟨⟨4 * p.1.1.val + p.1.2.val, by
              have h1 := p.1.1.isLt
              have h2 := p.1.2.isLt
              omega⟩, by
              dsimp
              have h1 := p.1.1.isLt
              have h2 := p.1.2.isLt
              omega, by
              have hp2 : p.1.2.val < 4 := p.1.2.isLt
              have hmod : (4 * p.1.1.val + p.1.2.val) % 4 = p.1.2.val := by
                rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp2]
              rw [hmod]
              exact p.2.symm⟩
          invFun := fun j =>
            ⟨⟨⟨j.1.val / 4, by have := j.2.1; omega⟩, ⟨j.1.val % 4, Nat.mod_lt _ (by omega)⟩⟩,
              j.2.2.symm⟩
          left_inv := fun p => by
            ext
            · dsimp; rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt p.1.2.isLt, add_zero]
            · dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.1.2.isLt]
          right_inv := fun j => by
            ext; dsimp; exact Nat.div_add_mod j.1.val 4 }
      have hcard_prod : Fintype.card {p : Fin m × Fin 4 // p.2.val ≠ r} = 3 * m := by
        have hr : r < 4 := Nat.mod_lt _ (by omega)
        have h1 : Fintype.card {rem : Fin 4 // rem.val ≠ r} = 3 := by
          have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
          rcases this with h | h | h | h <;> rw [h] <;> decide
        have h2 : Fintype.card {p : Fin m × Fin 4 // p.2.val ≠ r} =
            m * Fintype.card {rem : Fin 4 // rem.val ≠ r} := by
          let e' : Fin m × {rem : Fin 4 // rem.val ≠ r} ≃
              {p : Fin m × Fin 4 // p.2.val ≠ r} :=
            { toFun := fun ⟨q, rem⟩ => ⟨⟨q, rem.1⟩, rem.2⟩
              invFun := fun ⟨⟨q, rem⟩, h⟩ => ⟨q, ⟨rem, h⟩⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
          rw [← Fintype.card_congr e', Fintype.card_prod, Fintype.card_fin]
        rw [h2, h1]; ring
      rw [← Fintype.card_subtype, ← Fintype.card_congr e, hcard_prod]
    have hsub2 : (Finset.univ.filter fun p : Fin n × Fin n =>
        p.1.val < 4 ∧ p.2.val < 4 ∧ p.1.val % 4 ≠ p.2.val % 4).card = 12 := by
      let e : {p : Fin 4 × Fin 4 // p.1 ≠ p.2} ≃
          {p : Fin n × Fin n // p.1.val < 4 ∧ p.2.val < 4 ∧ p.1.val % 4 ≠ p.2.val % 4} :=
        { toFun := fun p =>
            ⟨⟨⟨p.1.1.val, by omega⟩, ⟨p.1.2.val, by omega⟩⟩, p.1.1.isLt, p.1.2.isLt, by
              rw [Nat.mod_eq_of_lt p.1.1.isLt, Nat.mod_eq_of_lt p.1.2.isLt]
              exact Fin.val_ne_of_ne p.2⟩
          invFun := fun p =>
            ⟨⟨⟨p.1.1.val, p.2.1⟩, ⟨p.1.2.val, p.2.2.1⟩⟩, fun h => by
              have hval : p.1.1.val = p.1.2.val := by simpa using congrArg Fin.val h
              have hm1 := Nat.mod_eq_of_lt p.2.1
              have hm2 := Nat.mod_eq_of_lt p.2.2.1
              exact p.2.2.2 (by rw [hm1, hm2, hval])⟩
          left_inv := fun p => by ext <;> rfl
          right_inv := fun p => by ext <;> rfl }
      rw [← Fintype.card_subtype, ← Fintype.card_congr e]
      decide
    let S1 := Finset.univ.filter fun p : Fin n × Fin n =>
      p.1.val < 4 * m ∧ p.2.val < 4 * m ∧ p.1.val % 4 ≠ p.2.val % 4
    let S2 := Finset.univ.filter fun p : Fin n × Fin n =>
      p.1.val < 4 ∧ p.2.val < 4 ∧ p.1.val % 4 ≠ p.2.val % 4
    have hS2_sub : S2 ⊆ S1 := by
      intro p hp
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨by omega, by omega, hp.2.2⟩
    have hS1_card : S1.card = 12 * m ^ 2 := by
      have h1 : S1 = (Finset.univ.filter fun i : Fin n => i.val < 4 * m).biUnion
          (fun i => (Finset.univ.filter fun j : Fin n =>
            j.val < 4 * m ∧ i.val % 4 ≠ j.val % 4).map
            ⟨fun j => (i, j), fun a b h => (Prod.mk.inj h).2⟩) := by
        ext ⟨i, j⟩
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · rintro ⟨hi, hj, hij⟩
          exact ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩
        · rintro ⟨i', hi', j', ⟨hj', hij'⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨hi', hj', hij'⟩
      rw [h1, Finset.card_biUnion]
      · simp_rw [Finset.card_map]
        have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < 4 * m),
            (Finset.univ.filter fun j : Fin n => j.val < 4 * m ∧ i.val % 4 ≠ j.val % 4).card =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin n => i.val < 4 * m), 3 * m :=
          Finset.sum_congr rfl fun i hi => hsub1 i (Finset.mem_filter.mp hi).2
        rw [hsum_eq, Finset.sum_const, hcard_lt4m, smul_eq_mul]
        ring
      · intro a _ b _ hab
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ hx1 hx2
        simp only [Finset.mem_map] at hx1 hx2
        rcases hx1 with ⟨_, _, h1⟩
        rcases hx2 with ⟨_, _, h2⟩
        exact hab ((Prod.mk.inj (h1.trans h2.symm)).1)
    have hsum_nat : (∑ i : Fin n, ∑ j : Fin n,
        if (G_star m).Adj i j ∧ i.val < 4 * m ∧ j.val < 4 * m then 1 else 0) = 12 * m ^ 2 - 12 := by
      have hset_eq : (Finset.univ.filter fun p : Fin n × Fin n =>
          (G_star m).Adj p.1 p.2 ∧ p.1.val < 4 * m ∧ p.2.val < 4 * m) = S1 \ S2 := by
        ext ⟨i, j⟩
        simp only [S1, S2, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hadj, hi, hj⟩
          rw [G_star_adj_lt hi hj] at hadj
          exact ⟨⟨hi, hj, hadj.1⟩, fun h => hadj.2 ⟨h.1, h.2.1⟩⟩
        · rintro ⟨⟨hi, hj, hmod⟩, hnot⟩
          refine ⟨(G_star_adj_lt hi hj).mpr ⟨hmod, fun ⟨h1, h2⟩ => hnot ⟨h1, h2, hmod⟩⟩, hi, hj⟩
      have heq : (∑ i : Fin n, ∑ j : Fin n,
          if (G_star m).Adj i j ∧ i.val < 4 * m ∧ j.val < 4 * m then 1 else 0) =
          (S1 \ S2).card := by
        rw [← Fintype.sum_prod_type', Finset.card_eq_sum_ones, ← hset_eq, Finset.sum_filter]
      rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hS2_sub, hS1_card, hsub2]
    have hsum_real : ∑ i : Fin n, ∑ j : Fin n, (if (G_star m).Adj i j then v i * v j else 0) =
        ((∑ i : Fin n, ∑ j : Fin n,
          if (G_star m).Adj i j ∧ i.val < 4 * m ∧ j.val < 4 * m then (1 : ℕ) else 0 : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : i.val < 4 * m <;> by_cases hj : j.val < 4 * m <;>
        simp [v, hi, hj]
    rw [hsum_real, hsum_nat, Nat.cast_sub (by nlinarith)]
    push_cast
    ring
  rw [hvsq, hquad] at hray
  have hm_pos : (0 : ℝ) < m := by positivity
  rw [sub_le_iff_le_add]
  have h1 : 3 * (m : ℝ) ≤ specRad (G_star m) + 3 / (m : ℝ) := by
    have hmul : (3 * (m : ℝ) - 3 / (m : ℝ)) * (4 * (m : ℝ)) ≤ specRad (G_star m) * (4 * (m : ℝ)) := by
      have : (3 * (m : ℝ) - 3 / (m : ℝ)) * (4 * (m : ℝ)) = 12 * (m : ℝ) ^ 2 - 12 := by
        field_simp; ring
      linarith
    have h4m : (0 : ℝ) < 4 * (m : ℝ) := by positivity
    have := le_of_mul_le_mul_right hmul h4m
    linarith
  linarith

/-- Quotient graph `H_all` on `Fin 8` representing the structure of `G_edge m`.
Vertices: `0 = V₀, 1 = V₁, 2 = V₂', 3 = w₂, 4 = V₃', 5 = w₃, 6 = u, 7 = v`. -/
def H_allAdj (a b : Fin 8) : Bool :=
  let x := min a.val b.val
  let y := max a.val b.val
  (x == 0 && (y == 1 || y == 2 || y == 3 || y == 4 || y == 5)) ||
  (x == 1 && (y == 2 || y == 3 || y == 4 || y == 5 || y == 6 || y == 7)) ||
  (x == 2 && (y == 4 || y == 5 || y == 6)) ||
  (x == 3 && (y == 4 || y == 6 || y == 7)) ||
  (x == 4 && y == 7) ||
  (x == 5 && (y == 6 || y == 7)) ||
  (x == 6 && y == 7)

lemma H_allAdj_symm : Std.Symm (fun a b => H_allAdj a b = true) :=
  ⟨fun a b h => by fin_cases a <;> fin_cases b <;> revert h <;> decide⟩

lemma H_allAdj_irrefl : Std.Irrefl (fun a b => H_allAdj a b = true) :=
  ⟨fun a => by fin_cases a <;> decide⟩

def H_all : SimpleGraph (Fin 8) where
  Adj a b := H_allAdj a b = true
  symm := H_allAdj_symm
  loopless := H_allAdj_irrefl

instance : DecidableRel H_all.Adj := fun a b => inferInstanceAs (Decidable (H_allAdj a b = true))

def hasFHomH_all : Bool :=
  (List.finRange 8).any fun z =>
    (List.finRange 8).any fun g0 => H_allAdj z g0 &&
    (List.finRange 8).any fun g1 => H_allAdj z g1 && H_allAdj g0 g1 &&
    (List.finRange 8).any fun g2 => H_allAdj z g2 && H_allAdj g0 g2 && H_allAdj g1 g2 &&
    (List.finRange 8).any fun g3 => H_allAdj z g3 && H_allAdj g1 g3 && H_allAdj g2 g3 &&
    (List.finRange 8).any fun g4 => H_allAdj z g4 && H_allAdj g0 g4 && H_allAdj g2 g4 &&
    (List.finRange 8).any fun g5 => H_allAdj z g5 && H_allAdj g0 g5 && H_allAdj g1 g5 &&
    (List.finRange 8).any fun g6 => H_allAdj z g6 && H_allAdj g3 g6 && H_allAdj g4 g6 && H_allAdj g5 g6

lemma hasFHomH_all_false : hasFHomH_all = false := by decide

lemma F_hom_H_all_empty : IsEmpty (F →g H_all) := by
  refine ⟨fun f => ?_⟩
  have hfalse := hasFHomH_all_false
  have htrue : hasFHomH_all = true := by
    simp only [hasFHomH_all, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
    refine ⟨f 7, f 0, f.map_rel (by decide), f 1, ⟨f.map_rel (by decide), f.map_rel (by decide)⟩,
      f 2, ⟨⟨f.map_rel (by decide), f.map_rel (by decide)⟩, f.map_rel (by decide)⟩,
      f 3, ⟨⟨f.map_rel (by decide), f.map_rel (by decide)⟩, f.map_rel (by decide)⟩,
      f 4, ⟨⟨f.map_rel (by decide), f.map_rel (by decide)⟩, f.map_rel (by decide)⟩,
      f 5, ⟨⟨f.map_rel (by decide), f.map_rel (by decide)⟩, f.map_rel (by decide)⟩,
      f 6, ⟨⟨⟨f.map_rel (by decide), f.map_rel (by decide)⟩, f.map_rel (by decide)⟩,
        f.map_rel (by decide)⟩⟩
  rw [hfalse] at htrue
  cases htrue

lemma H_all_not_colorable_4 : ¬ H_all.Colorable 4 := by
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h02 : c 0 ≠ c 2 := c.valid (by decide)
  have h04 : c 0 ≠ c 4 := c.valid (by decide)
  have h12 : c 1 ≠ c 2 := c.valid (by decide)
  have h14 : c 1 ≠ c 4 := c.valid (by decide)
  have h24 : c 2 ≠ c 4 := c.valid (by decide)
  have h30 : c 3 ≠ c 0 := c.valid (by decide)
  have h31 : c 3 ≠ c 1 := c.valid (by decide)
  have h34 : c 3 ≠ c 4 := c.valid (by decide)
  have h50 : c 5 ≠ c 0 := c.valid (by decide)
  have h51 : c 5 ≠ c 1 := c.valid (by decide)
  have h52 : c 5 ≠ c 2 := c.valid (by decide)
  have h61 : c 6 ≠ c 1 := c.valid (by decide)
  have h62 : c 6 ≠ c 2 := c.valid (by decide)
  have h65 : c 6 ≠ c 5 := c.valid (by decide)
  have h71 : c 7 ≠ c 1 := c.valid (by decide)
  have h73 : c 7 ≠ c 3 := c.valid (by decide)
  have h74 : c 7 ≠ c 4 := c.valid (by decide)
  have h67 : c 6 ≠ c 7 := c.valid (by decide)
  have huniq : ∀ a b d e x : Fin 4,
      a ≠ b → a ≠ d → a ≠ e → b ≠ d → b ≠ e → d ≠ e →
      x ≠ b → x ≠ d → x ≠ e → x = a := by
    intro a b d e x; omega
  have hc3 : c 3 = c 2 := huniq _ _ _ _ _ h02.symm h12.symm h24 h01 h04 h14 h30 h31 h34
  have hc5 : c 5 = c 4 := huniq _ _ _ _ _ h04.symm h14.symm h24.symm h01 h02 h12 h50 h51 h52
  rw [hc5] at h65
  rw [hc3] at h73
  have hc6 : c 6 = c 0 := huniq _ _ _ _ _ h01 h02 h04 h12 h14 h24 h61 h62 h65
  have hc7 : c 7 = c 0 := huniq _ _ _ _ _ h01 h02 h04 h12 h14 h24 h71 h73 h74
  exact h67 (hc6.trans hc7.symm)

def proj_edge (m : ℕ) (x : Fin (4 * m + 1)) : Fin 8 :=
  if x.val < m - 1 then 0
  else if x.val < 2 * m - 1 then 1
  else if x.val < 3 * m - 2 then 2
  else if x.val = 3 * m - 2 then 3
  else if x.val < 4 * m - 2 then 4
  else if x.val = 4 * m - 2 then 5
  else if x.val = 4 * m - 1 then 6
  else 7

lemma proj_edge_eq_iff {m : ℕ} (hm : 3 ≤ m) (x : Fin (4 * m + 1)) :
    (proj_edge m x = 0 ↔ x.val < m - 1) ∧
    (proj_edge m x = 1 ↔ m - 1 ≤ x.val ∧ x.val < 2 * m - 1) ∧
    (proj_edge m x = 2 ↔ 2 * m - 1 ≤ x.val ∧ x.val < 3 * m - 2) ∧
    (proj_edge m x = 3 ↔ x.val = 3 * m - 2) ∧
    (proj_edge m x = 4 ↔ 3 * m - 1 ≤ x.val ∧ x.val < 4 * m - 2) ∧
    (proj_edge m x = 5 ↔ x.val = 4 * m - 2) ∧
    (proj_edge m x = 6 ↔ x.val = 4 * m - 1) ∧
    (proj_edge m x = 7 ↔ x.val = 4 * m) := by
  have hx := x.isLt
  dsimp [proj_edge]
  split_ifs with h0 h1 h2 h3 h4 h5 h6
  · simp [show (0 : Fin 8) ≠ 1 by decide, show (0 : Fin 8) ≠ 2 by decide,
      show (0 : Fin 8) ≠ 3 by decide, show (0 : Fin 8) ≠ 4 by decide,
      show (0 : Fin 8) ≠ 5 by decide, show (0 : Fin 8) ≠ 6 by decide,
      show (0 : Fin 8) ≠ 7 by decide]
    omega
  · simp [show (1 : Fin 8) ≠ 0 by decide, show (1 : Fin 8) ≠ 2 by decide,
      show (1 : Fin 8) ≠ 3 by decide, show (1 : Fin 8) ≠ 4 by decide,
      show (1 : Fin 8) ≠ 5 by decide, show (1 : Fin 8) ≠ 6 by decide,
      show (1 : Fin 8) ≠ 7 by decide]
    omega
  · simp [show (2 : Fin 8) ≠ 0 by decide, show (2 : Fin 8) ≠ 1 by decide,
      show (2 : Fin 8) ≠ 3 by decide, show (2 : Fin 8) ≠ 4 by decide,
      show (2 : Fin 8) ≠ 5 by decide, show (2 : Fin 8) ≠ 6 by decide,
      show (2 : Fin 8) ≠ 7 by decide]
    omega
  · simp [show (3 : Fin 8) ≠ 0 by decide, show (3 : Fin 8) ≠ 1 by decide,
      show (3 : Fin 8) ≠ 2 by decide, show (3 : Fin 8) ≠ 4 by decide,
      show (3 : Fin 8) ≠ 5 by decide, show (3 : Fin 8) ≠ 6 by decide,
      show (3 : Fin 8) ≠ 7 by decide]
    omega
  · simp [show (4 : Fin 8) ≠ 0 by decide, show (4 : Fin 8) ≠ 1 by decide,
      show (4 : Fin 8) ≠ 2 by decide, show (4 : Fin 8) ≠ 3 by decide,
      show (4 : Fin 8) ≠ 5 by decide, show (4 : Fin 8) ≠ 6 by decide,
      show (4 : Fin 8) ≠ 7 by decide]
    omega
  · simp [show (5 : Fin 8) ≠ 0 by decide, show (5 : Fin 8) ≠ 1 by decide,
      show (5 : Fin 8) ≠ 2 by decide, show (5 : Fin 8) ≠ 3 by decide,
      show (5 : Fin 8) ≠ 4 by decide, show (5 : Fin 8) ≠ 6 by decide,
      show (5 : Fin 8) ≠ 7 by decide]
    omega
  · simp [show (6 : Fin 8) ≠ 0 by decide, show (6 : Fin 8) ≠ 1 by decide,
      show (6 : Fin 8) ≠ 2 by decide, show (6 : Fin 8) ≠ 3 by decide,
      show (6 : Fin 8) ≠ 4 by decide, show (6 : Fin 8) ≠ 5 by decide,
      show (6 : Fin 8) ≠ 7 by decide]
    omega
  · simp [show (7 : Fin 8) ≠ 0 by decide, show (7 : Fin 8) ≠ 1 by decide,
      show (7 : Fin 8) ≠ 2 by decide, show (7 : Fin 8) ≠ 3 by decide,
      show (7 : Fin 8) ≠ 4 by decide, show (7 : Fin 8) ≠ 5 by decide,
      show (7 : Fin 8) ≠ 6 by decide]
    omega

def G_edge (m : ℕ) : SimpleGraph (Fin (4 * m + 1)) :=
  H_all.comap (proj_edge m)

instance (m : ℕ) : DecidableRel (G_edge m).Adj :=
  fun u v => inferInstanceAs (Decidable (H_all.Adj (proj_edge m u) (proj_edge m v)))

lemma G_edge_free {m : ℕ} : F.Free (G_edge m) := by
  rintro ⟨φ⟩
  let f : F →g H_all := (SimpleGraph.Hom.comap (proj_edge m) H_all).comp φ.toHom
  exact F_hom_H_all_empty.false f

lemma proj_edge_surjective {m : ℕ} (hm : 3 ≤ m) : Function.Surjective (proj_edge m) := by
  intro k
  fin_cases k
  · refine ⟨⟨0, by omega⟩, (proj_edge_eq_iff hm _).1.mpr (by dsimp; omega)⟩
  · refine ⟨⟨m - 1, by omega⟩, (proj_edge_eq_iff hm _).2.1.mpr (by dsimp; omega)⟩
  · refine ⟨⟨2 * m - 1, by omega⟩, (proj_edge_eq_iff hm _).2.2.1.mpr (by dsimp; omega)⟩
  · refine ⟨⟨3 * m - 2, by omega⟩, (proj_edge_eq_iff hm _).2.2.2.1.mpr rfl⟩
  · refine ⟨⟨3 * m - 1, by omega⟩, (proj_edge_eq_iff hm _).2.2.2.2.1.mpr (by dsimp; omega)⟩
  · refine ⟨⟨4 * m - 2, by omega⟩, (proj_edge_eq_iff hm _).2.2.2.2.2.1.mpr rfl⟩
  · refine ⟨⟨4 * m - 1, by omega⟩, (proj_edge_eq_iff hm _).2.2.2.2.2.2.1.mpr rfl⟩
  · refine ⟨⟨4 * m, by omega⟩, (proj_edge_eq_iff hm _).2.2.2.2.2.2.2.mpr rfl⟩

lemma G_edge_not_colorable_4 {m : ℕ} (hm : 3 ≤ m) : ¬ (G_edge m).Colorable 4 := by
  rintro ⟨c⟩
  choose sec hsec using proj_edge_surjective hm
  refine H_all_not_colorable_4 ⟨SimpleGraph.Coloring.mk (fun k => c (sec k)) ?_⟩
  intro a b hab
  refine c.valid ?_
  change H_all.Adj (proj_edge m (sec a)) (proj_edge m (sec b))
  rwa [hsec a, hsec b]

def edgeSz (m : ℕ) : Fin 8 → ℕ
  | 0 => m - 1
  | 1 => m
  | 2 => m - 1
  | 3 => 1
  | 4 => m - 1
  | 5 => 1
  | 6 => 1
  | 7 => 1

def rowSz (m : ℕ) : Fin 8 → ℕ
  | 0 => 3 * m
  | 1 => 3 * m + 1
  | 2 => 3 * m
  | 3 => 3 * m
  | 4 => 3 * m
  | 5 => 3 * m
  | 6 => 2 * m + 2
  | 7 => 2 * m + 2

lemma G_edge_card_edges {m : ℕ} (hm : 3 ≤ m) :
    Nat.card (G_edge m).edgeSet = 6 * m ^ 2 + m + 2 := by
  rw [card_edgeSet_eq_edgeFinset_card]
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (G_edge m)
  let sz : Fin 8 → ℕ := edgeSz m
  have hfiber : ∀ k : Fin 8, (Finset.univ.filter fun x : Fin (4 * m + 1) => proj_edge m x = k).card = sz k := by
    intro k
    fin_cases k
    · let e : Fin (m - 1) ≃ {x : Fin (4 * m + 1) // proj_edge m x = 0} :=
        { toFun := fun i => ⟨⟨i.val, by omega⟩, (proj_edge_eq_iff hm _).1.mpr i.isLt⟩
          invFun := fun x => ⟨x.1.val, (proj_edge_eq_iff hm x.1).1.mp x.2⟩
          left_inv := fun i => by ext; rfl
          right_inv := fun x => by ext; rfl }
      rw [← Fintype.card_coe]; simpa [sz, edgeSz] using (Fintype.card_congr e).symm
    · let e : Fin m ≃ {x : Fin (4 * m + 1) // proj_edge m x = 1} :=
        { toFun := fun i => ⟨⟨m - 1 + i.val, by omega⟩, (proj_edge_eq_iff hm _).2.1.mpr (by dsimp; omega)⟩
          invFun := fun x => ⟨x.1.val - (m - 1), by have := (proj_edge_eq_iff hm x.1).2.1.mp x.2; omega⟩
          left_inv := fun i => by ext; dsimp; omega
          right_inv := fun x => by ext; dsimp; have := (proj_edge_eq_iff hm x.1).2.1.mp x.2; omega }
      rw [← Fintype.card_coe]; simpa [sz, edgeSz] using (Fintype.card_congr e).symm
    · let e : Fin (m - 1) ≃ {x : Fin (4 * m + 1) // proj_edge m x = 2} :=
        { toFun := fun i => ⟨⟨2 * m - 1 + i.val, by omega⟩, (proj_edge_eq_iff hm _).2.2.1.mpr (by dsimp; omega)⟩
          invFun := fun x => ⟨x.1.val - (2 * m - 1), by have := (proj_edge_eq_iff hm x.1).2.2.1.mp x.2; omega⟩
          left_inv := fun i => by ext; dsimp; omega
          right_inv := fun x => by ext; dsimp; have := (proj_edge_eq_iff hm x.1).2.2.1.mp x.2; omega }
      rw [← Fintype.card_coe]; simpa [sz, edgeSz] using (Fintype.card_congr e).symm
    · have hset : Finset.univ.filter (fun x : Fin (4 * m + 1) => proj_edge m x = 3) = {⟨3 * m - 2, by omega⟩} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [(proj_edge_eq_iff hm x).2.2.2.1, Fin.ext_iff]
      change (Finset.univ.filter fun x : Fin (4 * m + 1) => proj_edge m x = 3).card = 1
      rw [hset, Finset.card_singleton]
    · let e : Fin (m - 1) ≃ {x : Fin (4 * m + 1) // proj_edge m x = 4} :=
        { toFun := fun i => ⟨⟨3 * m - 1 + i.val, by omega⟩, (proj_edge_eq_iff hm _).2.2.2.2.1.mpr (by dsimp; omega)⟩
          invFun := fun x => ⟨x.1.val - (3 * m - 1), by have := (proj_edge_eq_iff hm x.1).2.2.2.2.1.mp x.2; omega⟩
          left_inv := fun i => by ext; dsimp; omega
          right_inv := fun x => by ext; dsimp; have := (proj_edge_eq_iff hm x.1).2.2.2.2.1.mp x.2; omega }
      rw [← Fintype.card_coe]; simpa [sz, edgeSz] using (Fintype.card_congr e).symm
    · have hset : Finset.univ.filter (fun x : Fin (4 * m + 1) => proj_edge m x = 5) = {⟨4 * m - 2, by omega⟩} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [(proj_edge_eq_iff hm x).2.2.2.2.2.1, Fin.ext_iff]
      change (Finset.univ.filter fun x : Fin (4 * m + 1) => proj_edge m x = 5).card = 1
      rw [hset, Finset.card_singleton]
    · have hset : Finset.univ.filter (fun x : Fin (4 * m + 1) => proj_edge m x = 6) = {⟨4 * m - 1, by omega⟩} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [(proj_edge_eq_iff hm x).2.2.2.2.2.2.1, Fin.ext_iff]
      change (Finset.univ.filter fun x : Fin (4 * m + 1) => proj_edge m x = 6).card = 1
      rw [hset, Finset.card_singleton]
    · have hset : Finset.univ.filter (fun x : Fin (4 * m + 1) => proj_edge m x = 7) = {⟨4 * m, by omega⟩} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [(proj_edge_eq_iff hm x).2.2.2.2.2.2.2, Fin.ext_iff]
      change (Finset.univ.filter fun x : Fin (4 * m + 1) => proj_edge m x = 7).card = 1
      rw [hset, Finset.card_singleton]
  have hdeg : ∀ x : Fin (4 * m + 1),
      (G_edge m).degree x = ∑ k : Fin 8, if H_all.Adj (proj_edge m x) k then sz k else 0 := by
    intro x
    rw [← (G_edge m).card_neighborFinset_eq_degree]
    have hnb : (G_edge m).neighborFinset x =
        Finset.univ.filter (fun y => H_all.Adj (proj_edge m x) (proj_edge m y)) := by
      ext y
      rw [SimpleGraph.mem_neighborFinset]
      simp [G_edge]
    rw [hnb]
    have hpart : (Finset.univ.filter fun y : Fin (4 * m + 1) => H_all.Adj (proj_edge m x) (proj_edge m y)) =
        (Finset.univ.filter fun k : Fin 8 => H_all.Adj (proj_edge m x) k).biUnion
          (fun k => Finset.univ.filter fun y => proj_edge m y = k) := by
      ext y; simp
    rw [hpart, Finset.card_biUnion]
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => hfiber k
    · intro k₁ _ k₂ _ hk
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
      exact hk (hy1.symm.trans hy2)
  have hsum_deg : ∑ x : Fin (4 * m + 1), (G_edge m).degree x =
      ∑ k₁ : Fin 8, ∑ k₂ : Fin 8, if H_all.Adj k₁ k₂ then sz k₁ * sz k₂ else 0 := by
    calc ∑ x : Fin (4 * m + 1), (G_edge m).degree x
        = ∑ x : Fin (4 * m + 1), ∑ k₂ : Fin 8,
            if H_all.Adj (proj_edge m x) k₂ then sz k₂ else 0 :=
          Finset.sum_congr rfl fun x _ => hdeg x
      _ = ∑ k₁ : Fin 8, ∑ x ∈ Finset.univ.filter (fun x => proj_edge m x = k₁),
            ∑ k₂ : Fin 8, if H_all.Adj k₁ k₂ then sz k₂ else 0 := by
          rw [← Finset.sum_fiberwise Finset.univ (proj_edge m)]
          refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun x hx => ?_
          rw [(Finset.mem_filter.mp hx).2]
      _ = ∑ k₁ : Fin 8, sz k₁ * ∑ k₂ : Fin 8, if H_all.Adj k₁ k₂ then sz k₂ else 0 := by
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.sum_const, hfiber k₁, smul_eq_mul]
      _ = ∑ k₁ : Fin 8, ∑ k₂ : Fin 8, if H_all.Adj k₁ k₂ then sz k₁ * sz k₂ else 0 := by
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₂ _ => by split_ifs <;> simp
  rw [hsum_deg] at hhand
  have hrow_sum : ∀ k₁ : Fin 8, (∑ k₂ : Fin 8, if H_all.Adj k₁ k₂ then sz k₂ else 0) = rowSz m k₁ := by
    intro k₁
    have hbool : ∀ a b : Fin 8, H_all.Adj a b ↔ H_allAdj a b = true := fun _ _ => Iff.rfl
    simp only [Fin.sum_univ_eight, hbool]
    fin_cases k₁ <;>
    · dsimp [sz, edgeSz, rowSz, H_allAdj]
      omega
  have hcalc : (∑ k₁ : Fin 8, ∑ k₂ : Fin 8, if H_all.Adj k₁ k₂ then sz k₁ * sz k₂ else 0) =
      2 * (6 * m ^ 2 + m + 2) := by
    have hsplit : (∑ k₁ : Fin 8, ∑ k₂ : Fin 8, if H_all.Adj k₁ k₂ then sz k₁ * sz k₂ else 0) =
        ∑ k₁ : Fin 8, sz k₁ * (∑ k₂ : Fin 8, if H_all.Adj k₁ k₂ then sz k₂ else 0) := by
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => by split_ifs <;> simp
    rw [hsplit]
    simp_rw [hrow_sum]
    simp only [Fin.sum_univ_eight, sz, edgeSz, rowSz]
    have hm1 : 1 ≤ m := by omega
    zify [hm1]
    ring
  omega

end Constructions

/-! ## Step 4–6: Stability, structural analysis, and spectral upper bound -/

section StructuralSpectralBound

/-- Threshold `M₀ = 10^500` for the asymptotic contradiction on `n = 4m + 1`. -/
def M0 : ℕ := (10 ^ 100) ^ 5

lemma ten_pow_le_real_m {m k : ℕ} (hm : M0 ≤ m) (hk : k ≤ 500) : (10 : ℝ) ^ k ≤ (m : ℝ) := by
  have h1 : (10 : ℕ) ^ k ≤ (10 ^ 100) ^ 5 := by
    calc (10 : ℕ) ^ k ≤ 10 ^ (100 * 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (10 ^ 100) ^ 5 := Nat.pow_mul 10 100 5
  have h2 : (10 : ℕ) ^ k ≤ m := le_trans h1 hm
  exact_mod_cast h2

section PolyStability

def degIn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) : ℕ :=
  (S.filter (G.Adj v)).card

def ordEdges {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  ∑ v ∈ S, degIn G S v

def ordTri {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  ∑ v ∈ S, ordEdges G (S.filter (G.Adj v))

def ordK4 {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  ∑ v ∈ S, ordTri G (S.filter (G.Adj v))

def ordK5 {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  ∑ v ∈ S, ordK4 G (S.filter (G.Adj v))

def cnSet {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u v : V) : Finset V :=
  S.filter (fun w => G.Adj u w ∧ G.Adj v w)

def cn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u v : V) : ℕ :=
  (cnSet G S u v).card

lemma degIn_le_card {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) :
    degIn G S v ≤ S.card :=
  Finset.card_filter_le S _

lemma ordEdges_le_sq {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    ordEdges G S ≤ S.card ^ 2 := by
  calc ordEdges G S = ∑ _v ∈ S, degIn G S _v := rfl
    _ ≤ ∑ _v ∈ S, S.card := Finset.sum_le_sum fun v _ => degIn_le_card G S v
    _ = S.card ^ 2 := by simp [sq]

lemma ordTri_le_cube {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    ordTri G S ≤ S.card ^ 3 := by
  calc ordTri G S = ∑ v ∈ S, ordEdges G (S.filter (G.Adj v)) := rfl
    _ ≤ ∑ _v ∈ S, S.card ^ 2 := by
        refine Finset.sum_le_sum fun v _ => ?_
        exact le_trans (ordEdges_le_sq G _) (Nat.pow_le_pow_left (Finset.card_filter_le _ _) 2)
    _ = S.card ^ 3 := by simp [pow_succ, mul_comm]

lemma ordEdges_univ_eq_twice_card_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ordEdges G Finset.univ = 2 * Nat.card G.edgeSet := by
  rw [card_edgeSet_eq_edgeFinset_card, ← SimpleGraph.sum_degrees_eq_twice_card_edges G]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← G.card_neighborFinset_eq_degree]
  simp only [degIn, SimpleGraph.neighborFinset_eq_filter]

lemma ordTri_eq_sum_cn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    ordTri G S = ∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), cn G S v u := by
  refine Finset.sum_congr rfl fun v _ => ?_
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [degIn, cn, cnSet, Finset.filter_filter]

lemma two_sum_degIn_sq_le {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    2 * ∑ v ∈ S, (degIn G S v : ℝ) ^ 2 ≤ (ordEdges G S : ℝ) * (S.card : ℝ) + (ordTri G S : ℝ) := by
  have hpair : ∀ v ∈ S, ∀ u ∈ S.filter (G.Adj v),
      degIn G S v + degIn G S u ≤ S.card + cn G S v u := by
    intro v _ u _
    have hcard := Finset.card_union_add_card_inter (S.filter (G.Adj v)) (S.filter (G.Adj u))
    have hunion : (S.filter (G.Adj v) ∪ S.filter (G.Adj u)).card ≤ S.card := by
      refine Finset.card_le_card ?_
      intro w hw
      rcases Finset.mem_union.mp hw with hw | hw <;> exact (Finset.mem_filter.mp hw).1
    have hinter : S.filter (G.Adj v) ∩ S.filter (G.Adj u) = cnSet G S v u := by
      ext w; simp [cnSet, and_left_comm, and_assoc]
    rw [hinter] at hcard
    dsimp only [degIn, cn]
    omega
  have hsum_nat : ∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), (degIn G S v + degIn G S u) ≤
      ∑ v ∈ S, ∑ _u ∈ S.filter (G.Adj v), S.card + ordTri G S := by
    rw [ordTri_eq_sum_cn, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun u hu => hpair v hv u hu
  have hlhs1 : ∑ v ∈ S, ∑ _u ∈ S.filter (G.Adj v), degIn G S v =
      ∑ v ∈ S, (degIn G S v) ^ 2 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_const, smul_eq_mul, sq]
    rfl
  have hlhs2 : ∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), degIn G S u =
      ∑ u ∈ S, (degIn G S u) ^ 2 := by
    have h1 : (∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), degIn G S u) =
        ∑ v ∈ S, ∑ u ∈ S, if G.Adj v u then degIn G S u else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_filter]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h2 : (∑ v ∈ S, if G.Adj v u then degIn G S u else 0) =
        ∑ _v ∈ S.filter (G.Adj u), degIn G S u := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v; simp [G.adj_comm]
    rw [h2, Finset.sum_const, smul_eq_mul, sq]
    rfl
  have hrhs : ∑ v ∈ S, ∑ _u ∈ S.filter (G.Adj v), S.card = ordEdges G S * S.card := by
    calc ∑ v ∈ S, ∑ _u ∈ S.filter (G.Adj v), S.card
        = ∑ v ∈ S, degIn G S v * S.card := by
          refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_const, smul_eq_mul]; rfl
      _ = ordEdges G S * S.card := by rw [← Finset.sum_mul]; rfl
  have hcomb : 2 * ∑ v ∈ S, (degIn G S v) ^ 2 ≤ ordEdges G S * S.card + ordTri G S := by
    have : ∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), (degIn G S v + degIn G S u) =
        2 * ∑ v ∈ S, (degIn G S v) ^ 2 := by
      simp_rw [Finset.sum_add_distrib]
      rw [hlhs1, hlhs2, two_mul]
    linarith
  exact_mod_cast hcomb

lemma ordEdges_sdiff_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S W : Finset V} (hW : W ⊆ S) :
    (ordEdges G (S \ W) : ℝ) = (ordEdges G W : ℝ) + (∑ u ∈ S \ W, (degIn G S u : ℝ)) -
      ∑ u ∈ W, (degIn G S u : ℝ) := by
  have hsplit : ∀ A B : Finset V, Disjoint A B → A ∪ B = S →
      ∀ u, degIn G S u = degIn G A u + degIn G B u := by
    intro A B hdisj hunion u
    simp only [degIn]
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      ← Finset.filter_union, hunion]
  have hdisj : Disjoint W (S \ W) := disjoint_sdiff_self_right
  have hunion : W ∪ (S \ W) = S := Finset.union_sdiff_of_subset hW
  have hcross : ∑ u ∈ W, degIn G (S \ W) u = ∑ u ∈ S \ W, degIn G W u := by
    simp only [degIn]
    have h1 : ∑ u ∈ W, ((S \ W).filter (G.Adj u)).card =
        ∑ u ∈ W, ∑ v ∈ S \ W, if G.Adj u v then 1 else 0 := by
      refine Finset.sum_congr rfl fun u _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have h2 : ∑ v ∈ S \ W, (W.filter (G.Adj v)).card =
        ∑ v ∈ S \ W, ∑ u ∈ W, if G.Adj v u then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [h1, h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    simp [G.adj_comm]
  have hW_sum : ∑ u ∈ W, degIn G S u = ordEdges G W + ∑ u ∈ W, degIn G (S \ W) u := by
    calc ∑ u ∈ W, degIn G S u
        = ∑ u ∈ W, (degIn G W u + degIn G (S \ W) u) :=
          Finset.sum_congr rfl fun u _ => hsplit W (S \ W) hdisj hunion u
      _ = ordEdges G W + ∑ u ∈ W, degIn G (S \ W) u := Finset.sum_add_distrib
  have hSW_sum : ∑ u ∈ S \ W, degIn G S u = ∑ u ∈ S \ W, degIn G W u + ordEdges G (S \ W) := by
    calc ∑ u ∈ S \ W, degIn G S u
        = ∑ u ∈ S \ W, (degIn G W u + degIn G (S \ W) u) :=
          Finset.sum_congr rfl fun u _ => hsplit W (S \ W) hdisj hunion u
      _ = ∑ u ∈ S \ W, degIn G W u + ordEdges G (S \ W) := Finset.sum_add_distrib
  have hnat : ordEdges G (S \ W) + ∑ u ∈ W, degIn G S u =
      ordEdges G W + ∑ u ∈ S \ W, degIn G S u := by
    omega
  have hreal : (ordEdges G (S \ W) : ℝ) + ∑ u ∈ W, (degIn G S u : ℝ) =
      (ordEdges G W : ℝ) + ∑ u ∈ S \ W, (degIn G S u : ℝ) := by
    exact_mod_cast hnat
  linarith

lemma KST_K22 {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hfree : ¬ ∃ a0 ∈ S, ∃ b0 ∈ S, ∃ a1 ∈ S, ∃ b1 ∈ S,
      a0 ≠ b0 ∧ a0 ≠ a1 ∧ a0 ≠ b1 ∧ b0 ≠ a1 ∧ b0 ≠ b1 ∧ a1 ≠ b1 ∧
      G.Adj a0 a1 ∧ G.Adj a0 b1 ∧ G.Adj b0 a1 ∧ G.Adj b0 b1) :
    (ordEdges G S : ℝ) ^ 2 ≤ (S.card : ℝ) * ((S.card : ℝ) ^ 2 + (ordEdges G S : ℝ)) := by
  have hcn_le : ∀ p ∈ S.offDiag, cn G S p.1 p.2 ≤ 1 := by
    intro p hp
    by_contra hgt
    have h2 : 2 ≤ (cnSet G S p.1 p.2).card := by rw [cn] at hgt; omega
    obtain ⟨a0, ha0, b0, hb0, hab⟩ := Finset.one_lt_card.mp h2
    simp only [cnSet, Finset.mem_filter] at ha0 hb0
    simp only [Finset.mem_offDiag] at hp
    have hp1a0 : a0 ≠ p.1 := fun h => by subst h; exact G.loopless.irrefl _ ha0.2.1
    have hp2a0 : a0 ≠ p.2 := fun h => by subst h; exact G.loopless.irrefl _ ha0.2.2
    have hp1b0 : b0 ≠ p.1 := fun h => by subst h; exact G.loopless.irrefl _ hb0.2.1
    have hp2b0 : b0 ≠ p.2 := fun h => by subst h; exact G.loopless.irrefl _ hb0.2.2
    exact hfree ⟨a0, ha0.1, b0, hb0.1, p.1, hp.1, p.2, hp.2.1,
      hab, hp1a0, hp2a0, hp1b0, hp2b0, hp.2.2,
      ha0.2.1.symm, ha0.2.2.symm, hb0.2.1.symm, hb0.2.2.symm⟩
  have hdbl : ∑ v ∈ S, degIn G S v * (degIn G S v - 1) = ∑ p ∈ S.offDiag, cn G S p.1 p.2 := by
    have hlhs : ∑ v ∈ S, degIn G S v * (degIn G S v - 1) =
        ∑ v ∈ S, ((S.filter (G.Adj v)).offDiag).card := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]; rfl
    have h1 : ∀ p ∈ S.offDiag, cn G S p.1 p.2 =
        ∑ v ∈ S, if G.Adj p.1 v ∧ G.Adj p.2 v then 1 else 0 := by
      intro p _
      rw [cn, cnSet, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hlhs]
    calc ∑ v ∈ S, ((S.filter (G.Adj v)).offDiag).card
        = ∑ v ∈ S, ∑ p ∈ S.offDiag,
            if G.Adj v p.1 ∧ G.Adj v p.2 then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext ⟨x, y⟩
          simp only [Finset.mem_offDiag, Finset.mem_filter]
          tauto
      _ = ∑ p ∈ S.offDiag, ∑ v ∈ S,
            if G.Adj p.1 v ∧ G.Adj p.2 v then 1 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun v _ => ?_
          simp only [G.adj_comm]
      _ = ∑ p ∈ S.offDiag, cn G S p.1 p.2 := by
          refine Finset.sum_congr rfl fun p hp => (h1 p hp).symm
  have hsum_le : ∑ p ∈ S.offDiag, cn G S p.1 p.2 ≤ S.card ^ 2 := by
    calc ∑ p ∈ S.offDiag, cn G S p.1 p.2
        ≤ ∑ _p ∈ S.offDiag, 1 := Finset.sum_le_sum hcn_le
      _ = S.offDiag.card := by simp
      _ = S.card * S.card - S.card := by rw [Finset.offDiag_card]
      _ ≤ S.card ^ 2 := by rw [sq]; exact Nat.sub_le _ _
  have hsq_nat : ∑ v ∈ S, degIn G S v ^ 2 ≤ S.card ^ 2 + ordEdges G S := by
    have hsplit : ∀ v ∈ S, degIn G S v ^ 2 = degIn G S v * (degIn G S v - 1) + degIn G S v := by
      intro v _
      cases h : degIn G S v with
      | zero => simp
      | succ k => simp [sq, Nat.mul_succ]
    calc ∑ v ∈ S, degIn G S v ^ 2
        = ∑ v ∈ S, (degIn G S v * (degIn G S v - 1) + degIn G S v) := Finset.sum_congr rfl hsplit
      _ = ∑ v ∈ S, degIn G S v * (degIn G S v - 1) + ordEdges G S := Finset.sum_add_distrib
      _ ≤ S.card ^ 2 + ordEdges G S := Nat.add_le_add_right (hdbl ▸ hsum_le) _
  have hsq_real : ∑ v ∈ S, (degIn G S v : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 + (ordEdges G S : ℝ) := by
    exact_mod_cast hsq_nat
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun v => (degIn G S v : ℝ))
  have hE : (∑ v ∈ S, (degIn G S v : ℝ)) = (ordEdges G S : ℝ) := by
    rw [ordEdges]; push_cast; rfl
  rw [hE] at hcs
  calc (ordEdges G S : ℝ) ^ 2
      ≤ (S.card : ℝ) * ∑ v ∈ S, (degIn G S v : ℝ) ^ 2 := hcs
    _ ≤ (S.card : ℝ) * ((S.card : ℝ) ^ 2 + (ordEdges G S : ℝ)) :=
        mul_le_mul_of_nonneg_left hsq_real (Nat.cast_nonneg _)

lemma ordTri_lt_of_K222_free {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {N : ℕ} (hSN : S.card ≤ N)
    (hfree : ¬ ∃ a0 ∈ S, ∃ b0 ∈ S, ∃ a1 ∈ S, ∃ b1 ∈ S, ∃ a2 ∈ S, ∃ b2 ∈ S,
      ![a0, b0, a1, b1, a2, b2].Injective ∧
      G.Adj a0 a1 ∧ G.Adj a0 b1 ∧ G.Adj a0 a2 ∧ G.Adj a0 b2 ∧
      G.Adj b0 a1 ∧ G.Adj b0 b1 ∧ G.Adj b0 a2 ∧ G.Adj b0 b2 ∧
      G.Adj a1 a2 ∧ G.Adj a1 b2 ∧ G.Adj b1 a2 ∧ G.Adj b1 b2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hN : 16 ≤ δ ^ 4 * (N : ℝ)) :
    (ordTri G S : ℝ) < δ * (N : ℝ) ^ 3 := by
  by_contra hge
  push Not at hge
  have hN_pos : (0 : ℝ) < N := by
    have hpow : δ ^ 4 ≤ 1 := pow_le_one₀ hδ0.le hδ1
    nlinarith
  have hδN : 16 ≤ δ * (N : ℝ) := by
    have hpow : δ ^ 4 ≤ δ := by
      have : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le hδ1
      nlinarith
    nlinarith
  have hδ2N : 16 ≤ δ ^ 2 * (N : ℝ) := by
    have hpow : δ ^ 4 ≤ δ ^ 2 := by
      have : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0.le hδ1
      nlinarith [sq_nonneg δ]
    nlinarith
  have hdbl : ∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), cn G S v u * (cn G S v u - 1) =
      ∑ p ∈ S.offDiag, ordEdges G (cnSet G S p.1 p.2) := by
    have hlhs : ∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), cn G S v u * (cn G S v u - 1) =
        ∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), ((cnSet G S v u).offDiag).card := by
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]; rfl
    have hrhs : ∑ p ∈ S.offDiag, ordEdges G (cnSet G S p.1 p.2) =
        ∑ p ∈ S.offDiag, ∑ v ∈ cnSet G S p.1 p.2, ((cnSet G S p.1 p.2).filter (G.Adj v)).card := rfl
    rw [hlhs, hrhs]
    have hstep1 : (∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), ((cnSet G S v u).offDiag).card) =
        ∑ v ∈ S, ∑ u ∈ S, ∑ p ∈ S.offDiag,
          if G.Adj v u ∧ p.1 ∈ cnSet G S v u ∧ p.2 ∈ cnSet G S v u then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hvu : G.Adj v u
      · simp only [hvu, true_and, ↓reduceIte]
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ⟨x, y⟩
        simp only [Finset.mem_offDiag, Finset.mem_filter, cnSet]
        tauto
      · simp [hvu]
    have hstep2 : (∑ p ∈ S.offDiag, ∑ v ∈ cnSet G S p.1 p.2,
          ((cnSet G S p.1 p.2).filter (G.Adj v)).card) =
        ∑ p ∈ S.offDiag, ∑ v ∈ S, ∑ u ∈ S,
          if G.Adj v u ∧ p.1 ∈ cnSet G S v u ∧ p.2 ∈ cnSet G S v u then 1 else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp1S : p.1 ∈ S := (Finset.mem_offDiag.mp hp).1
      have hp2S : p.2 ∈ S := (Finset.mem_offDiag.mp hp).2.1
      have ha : (∑ v ∈ cnSet G S p.1 p.2, ((cnSet G S p.1 p.2).filter (G.Adj v)).card) =
          ∑ v ∈ cnSet G S p.1 p.2, ∑ u ∈ cnSet G S p.1 p.2, if G.Adj v u then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [ha]
      have hb : (∑ v ∈ cnSet G S p.1 p.2, ∑ u ∈ cnSet G S p.1 p.2, if G.Adj v u then 1 else 0) =
          ∑ v ∈ S, ∑ u ∈ S, if v ∈ cnSet G S p.1 p.2 ∧ u ∈ cnSet G S p.1 p.2 ∧ G.Adj v u then 1 else 0 := by
        calc (∑ v ∈ cnSet G S p.1 p.2, ∑ u ∈ cnSet G S p.1 p.2, if G.Adj v u then 1 else 0)
            = ∑ v ∈ S, (if v ∈ cnSet G S p.1 p.2 then
                ∑ u ∈ cnSet G S p.1 p.2, if G.Adj v u then 1 else 0 else 0) := by
              change (∑ v ∈ S.filter (fun w => G.Adj p.1 w ∧ G.Adj p.2 w), _) = _
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun v hv => ?_
              simp [cnSet, hv]
          _ = ∑ v ∈ S, ∑ u ∈ S,
                if v ∈ cnSet G S p.1 p.2 ∧ u ∈ cnSet G S p.1 p.2 ∧ G.Adj v u then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              by_cases hv : v ∈ cnSet G S p.1 p.2
              · simp only [hv, true_and, ↓reduceIte]
                change (∑ u ∈ S.filter (fun w => G.Adj p.1 w ∧ G.Adj p.2 w), _) = _
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun u hu => ?_
                simp only [cnSet, Finset.mem_filter, hu, true_and]
                split_ifs <;> tauto
              · simp [hv]
      rw [hb]
      refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun u hu => ?_
      have hiff : (v ∈ cnSet G S p.1 p.2 ∧ u ∈ cnSet G S p.1 p.2 ∧ G.Adj v u) ↔
          (G.Adj v u ∧ p.1 ∈ cnSet G S v u ∧ p.2 ∈ cnSet G S v u) := by
        simp only [cnSet, Finset.mem_filter]
        constructor
        · rintro ⟨⟨_, hp1v, hp2v⟩, ⟨_, hp1u, hp2u⟩, hvu⟩
          exact ⟨hvu, ⟨hp1S, hp1v.symm, hp1u.symm⟩, ⟨hp2S, hp2v.symm, hp2u.symm⟩⟩
        · rintro ⟨hvu, ⟨_, hvp1, hup1⟩, ⟨_, hvp2, hup2⟩⟩
          exact ⟨⟨hv, hvp1.symm, hvp2.symm⟩, ⟨hu, hup1.symm, hup2.symm⟩, hvu⟩
      simp only [hiff]
    rw [hstep1, hstep2]
    calc (∑ v ∈ S, ∑ u ∈ S, ∑ p ∈ S.offDiag,
            if G.Adj v u ∧ p.1 ∈ cnSet G S v u ∧ p.2 ∈ cnSet G S v u then 1 else 0)
        = ∑ v ∈ S, ∑ p ∈ S.offDiag, ∑ u ∈ S,
            if G.Adj v u ∧ p.1 ∈ cnSet G S v u ∧ p.2 ∈ cnSet G S v u then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p ∈ S.offDiag, ∑ v ∈ S, ∑ u ∈ S,
            if G.Adj v u ∧ p.1 ∈ cnSet G S v u ∧ p.2 ∈ cnSet G S v u then 1 else 0 :=
          Finset.sum_comm
  have hsum_ge : (1 / 2 : ℝ) * δ ^ 2 * (N : ℝ) ^ 4 ≤
      ∑ p ∈ S.offDiag, (ordEdges G (cnSet G S p.1 p.2) : ℝ) := by
    have hdbl_real : (∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v),
        ((cn G S v u : ℝ) ^ 2 - (cn G S v u : ℝ))) =
        ∑ p ∈ S.offDiag, (ordEdges G (cnSet G S p.1 p.2) : ℝ) := by
      have h1 : ∀ v u, (cn G S v u : ℝ) ^ 2 - (cn G S v u : ℝ) =
          ((cn G S v u * (cn G S v u - 1) : ℕ) : ℝ) := by
        intro v u
        rcases Nat.eq_zero_or_pos (cn G S v u) with h0 | hpos
        · simp [h0]
        · rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]
          ring
      simp_rw [h1]
      exact_mod_cast hdbl
    let Eset := Finset.sigma S (fun v => S.filter (G.Adj v))
    have hEcard : Eset.card = ordEdges G S := by
      rw [Finset.card_sigma]; rfl
    have hE_le : (Eset.card : ℝ) ≤ (N : ℝ) ^ 2 := by
      rw [hEcard]
      exact_mod_cast le_trans (ordEdges_le_sq G S) (Nat.pow_le_pow_left hSN 2)
    have hT_eq : (∑ x ∈ Eset, (cn G S x.1 x.2 : ℝ)) = (ordTri G S : ℝ) := by
      rw [Finset.sum_sigma, ordTri_eq_sum_cn]
      push_cast; rfl
    have hsq_eq : (∑ x ∈ Eset, (cn G S x.1 x.2 : ℝ) ^ 2) =
        ∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), (cn G S v u : ℝ) ^ 2 := by
      rw [Finset.sum_sigma]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Eset) (f := fun x => (cn G S x.1 x.2 : ℝ))
    rw [hT_eq, hsq_eq] at hcs
    have hsq_ge : (ordTri G S : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤
        ∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), (cn G S v u : ℝ) ^ 2 := by
      have h1 : (ordTri G S : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 * ∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), (cn G S v u : ℝ) ^ 2 := by
        calc (ordTri G S : ℝ) ^ 2
            ≤ (Eset.card : ℝ) * ∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), (cn G S v u : ℝ) ^ 2 := hcs
          _ ≤ (N : ℝ) ^ 2 * ∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), (cn G S v u : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hE_le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact (div_le_iff₀ (sq_pos_of_pos hN_pos)).mpr (by linarith)
    have hquad_ge : (1 / 2 : ℝ) * δ ^ 2 * (N : ℝ) ^ 4 ≤
        (ordTri G S : ℝ) ^ 2 / (N : ℝ) ^ 2 - (ordTri G S : ℝ) := by
      have hT_ge : δ * (N : ℝ) ^ 3 ≤ (ordTri G S : ℝ) := hge
      have hfn : ∀ t : ℝ, δ * (N : ℝ) ^ 3 ≤ t →
          (δ * (N : ℝ) ^ 3) ^ 2 / (N : ℝ) ^ 2 - δ * (N : ℝ) ^ 3 ≤ t ^ 2 / (N : ℝ) ^ 2 - t := by
        intro t ht
        have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
        have hdiff : t ^ 2 / (N : ℝ) ^ 2 - t - ((δ * (N : ℝ) ^ 3) ^ 2 / (N : ℝ) ^ 2 - δ * (N : ℝ) ^ 3) =
            (t - δ * (N : ℝ) ^ 3) * ((t + δ * (N : ℝ) ^ 3) / (N : ℝ) ^ 2 - 1) := by
          field_simp; ring
        have hfac : 0 ≤ (t + δ * (N : ℝ) ^ 3) / (N : ℝ) ^ 2 - 1 := by
          rw [sub_nonneg, le_div_iff₀ hN2, one_mul]
          have h1 : (N : ℝ) ^ 2 ≤ 2 * δ * (N : ℝ) ^ 3 := by
            have : (1 : ℝ) ≤ 2 * δ * (N : ℝ) := by linarith
            nlinarith [sq_nonneg (N : ℝ)]
          nlinarith
        nlinarith
      have hbase := hfn (ordTri G S : ℝ) hT_ge
      have hN2_ne : (N : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos hN_pos).ne'
      have hsimp : (δ * (N : ℝ) ^ 3) ^ 2 / (N : ℝ) ^ 2 - δ * (N : ℝ) ^ 3 =
          δ ^ 2 * (N : ℝ) ^ 4 - δ * (N : ℝ) ^ 3 := by
        field_simp
      rw [hsimp] at hbase
      have hrem : δ * (N : ℝ) ^ 3 ≤ (1 / 2 : ℝ) * δ ^ 2 * (N : ℝ) ^ 4 := by
        have : (1 : ℝ) ≤ (1 / 2 : ℝ) * δ * (N : ℝ) := by linarith
        have hpow : 0 ≤ δ * (N : ℝ) ^ 3 := by positivity
        calc δ * (N : ℝ) ^ 3 = 1 * (δ * (N : ℝ) ^ 3) := (one_mul _).symm
          _ ≤ ((1 / 2 : ℝ) * δ * (N : ℝ)) * (δ * (N : ℝ) ^ 3) := mul_le_mul_of_nonneg_right this hpow
          _ = (1 / 2 : ℝ) * δ ^ 2 * (N : ℝ) ^ 4 := by ring
      linarith
    have hsub_eq : ∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), ((cn G S v u : ℝ) ^ 2 - (cn G S v u : ℝ)) =
        (∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), (cn G S v u : ℝ) ^ 2) - (ordTri G S : ℝ) := by
      simp_rw [Finset.sum_sub_distrib]
      rw [ordTri_eq_sum_cn]
      push_cast; rfl
    linarith
  have hSoff_ne : S.offDiag.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_ge
    have : (0 : ℝ) < (1 / 2 : ℝ) * δ ^ 2 * (N : ℝ) ^ 4 := by positivity
    linarith
  have hSoff_card : (S.offDiag.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : S.offDiag.card ≤ N ^ 2 := by
      rw [Finset.offDiag_card]
      exact le_trans (Nat.sub_le _ _) (by rw [← sq]; exact Nat.pow_le_pow_left hSN 2)
    exact_mod_cast this
  obtain ⟨p, hp, hp_max⟩ := Finset.exists_max_image S.offDiag (fun p => (ordEdges G (cnSet G S p.1 p.2) : ℝ)) hSoff_ne
  let E : ℝ := (ordEdges G (cnSet G S p.1 p.2) : ℝ)
  have hE_ge : (1 / 2 : ℝ) * δ ^ 2 * (N : ℝ) ^ 2 ≤ E := by
    have hsum_le : ∑ q ∈ S.offDiag, (ordEdges G (cnSet G S q.1 q.2) : ℝ) ≤ (S.offDiag.card : ℝ) * E := by
      calc ∑ q ∈ S.offDiag, (ordEdges G (cnSet G S q.1 q.2) : ℝ)
          ≤ ∑ _q ∈ S.offDiag, E := Finset.sum_le_sum fun q hq => hp_max q hq
        _ = (S.offDiag.card : ℝ) * E := by simp [E]
    have hle_N2 : (S.offDiag.card : ℝ) * E ≤ (N : ℝ) ^ 2 * E :=
      mul_le_mul_of_nonneg_right hSoff_card (Nat.cast_nonneg _)
    have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
    nlinarith
  have hK22_free : ¬ ∃ a0 ∈ cnSet G S p.1 p.2, ∃ b0 ∈ cnSet G S p.1 p.2,
      ∃ a1 ∈ cnSet G S p.1 p.2, ∃ b1 ∈ cnSet G S p.1 p.2,
      a0 ≠ b0 ∧ a0 ≠ a1 ∧ a0 ≠ b1 ∧ b0 ≠ a1 ∧ b0 ≠ b1 ∧ a1 ≠ b1 ∧
      G.Adj a0 a1 ∧ G.Adj a0 b1 ∧ G.Adj b0 a1 ∧ G.Adj b0 b1 := by
    rintro ⟨a0, ha0, b0, hb0, a1, ha1, b1, hb1, hab, ha0a1, ha0b1, hb0a1, hb0b1, ha1b1, e1, e2, e3, e4⟩
    simp only [cnSet, Finset.mem_filter] at ha0 hb0 ha1 hb1
    simp only [Finset.mem_offDiag] at hp
    have hne : ∀ x ∈ cnSet G S p.1 p.2, x ≠ p.1 ∧ x ≠ p.2 := by
      intro x hx
      simp only [cnSet, Finset.mem_filter] at hx
      exact ⟨fun h => by subst h; exact G.loopless.irrefl _ hx.2.1,
             fun h => by subst h; exact G.loopless.irrefl _ hx.2.2⟩
    have ha0' := hne a0 (Finset.mem_filter.mpr ha0)
    have hb0' := hne b0 (Finset.mem_filter.mpr hb0)
    have ha1' := hne a1 (Finset.mem_filter.mpr ha1)
    have hb1' := hne b1 (Finset.mem_filter.mpr hb1)
    have hinj : ![a0, b0, a1, b1, p.1, p.2].Injective := by
      intro i j hij
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ => exact absurd hij hab
      | ⟨0, _⟩, ⟨2, _⟩ => exact absurd hij ha0a1
      | ⟨0, _⟩, ⟨3, _⟩ => exact absurd hij ha0b1
      | ⟨0, _⟩, ⟨4, _⟩ => exact absurd hij ha0'.1
      | ⟨0, _⟩, ⟨5, _⟩ => exact absurd hij ha0'.2
      | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij.symm hab
      | ⟨1, _⟩, ⟨1, _⟩ => rfl
      | ⟨1, _⟩, ⟨2, _⟩ => exact absurd hij hb0a1
      | ⟨1, _⟩, ⟨3, _⟩ => exact absurd hij hb0b1
      | ⟨1, _⟩, ⟨4, _⟩ => exact absurd hij hb0'.1
      | ⟨1, _⟩, ⟨5, _⟩ => exact absurd hij hb0'.2
      | ⟨2, _⟩, ⟨0, _⟩ => exact absurd hij.symm ha0a1
      | ⟨2, _⟩, ⟨1, _⟩ => exact absurd hij.symm hb0a1
      | ⟨2, _⟩, ⟨2, _⟩ => rfl
      | ⟨2, _⟩, ⟨3, _⟩ => exact absurd hij ha1b1
      | ⟨2, _⟩, ⟨4, _⟩ => exact absurd hij ha1'.1
      | ⟨2, _⟩, ⟨5, _⟩ => exact absurd hij ha1'.2
      | ⟨3, _⟩, ⟨0, _⟩ => exact absurd hij.symm ha0b1
      | ⟨3, _⟩, ⟨1, _⟩ => exact absurd hij.symm hb0b1
      | ⟨3, _⟩, ⟨2, _⟩ => exact absurd hij.symm ha1b1
      | ⟨3, _⟩, ⟨3, _⟩ => rfl
      | ⟨3, _⟩, ⟨4, _⟩ => exact absurd hij hb1'.1
      | ⟨3, _⟩, ⟨5, _⟩ => exact absurd hij hb1'.2
      | ⟨4, _⟩, ⟨0, _⟩ => exact absurd hij.symm ha0'.1
      | ⟨4, _⟩, ⟨1, _⟩ => exact absurd hij.symm hb0'.1
      | ⟨4, _⟩, ⟨2, _⟩ => exact absurd hij.symm ha1'.1
      | ⟨4, _⟩, ⟨3, _⟩ => exact absurd hij.symm hb1'.1
      | ⟨4, _⟩, ⟨4, _⟩ => rfl
      | ⟨4, _⟩, ⟨5, _⟩ => exact absurd hij hp.2.2
      | ⟨5, _⟩, ⟨0, _⟩ => exact absurd hij.symm ha0'.2
      | ⟨5, _⟩, ⟨1, _⟩ => exact absurd hij.symm hb0'.2
      | ⟨5, _⟩, ⟨2, _⟩ => exact absurd hij.symm ha1'.2
      | ⟨5, _⟩, ⟨3, _⟩ => exact absurd hij.symm hb1'.2
      | ⟨5, _⟩, ⟨4, _⟩ => exact absurd hij.symm hp.2.2
      | ⟨5, _⟩, ⟨5, _⟩ => rfl
    exact hfree ⟨a0, ha0.1, b0, hb0.1, a1, ha1.1, b1, hb1.1, p.1, hp.1, p.2, hp.2.1,
      hinj, e1, e2, ha0.2.1.symm, ha0.2.2.symm,
      e3, e4, hb0.2.1.symm, hb0.2.2.symm,
      ha1.2.1.symm, ha1.2.2.symm, hb1.2.1.symm, hb1.2.2.symm⟩
  have hKST := KST_K22 G (cnSet G S p.1 p.2) hK22_free
  have hcn_le : ((cnSet G S p.1 p.2).card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast le_trans (Finset.card_filter_le _ _) hSN
  have hE_quad : E ^ 2 ≤ (N : ℝ) * ((N : ℝ) ^ 2 + E) := by
    have h0 : 0 ≤ ((cnSet G S p.1 p.2).card : ℝ) := Nat.cast_nonneg _
    have h1 : ((cnSet G S p.1 p.2).card : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith only [h0, hcn_le]
    have hE0 : 0 ≤ E := Nat.cast_nonneg _
    have h2 : ((cnSet G S p.1 p.2).card : ℝ) * (((cnSet G S p.1 p.2).card : ℝ) ^ 2 + E) ≤
        (N : ℝ) * ((N : ℝ) ^ 2 + E) := by
      have hpos : 0 ≤ ((cnSet G S p.1 p.2).card : ℝ) ^ 2 + E := by positivity
      have hmul : ((cnSet G S p.1 p.2).card : ℝ) * (((cnSet G S p.1 p.2).card : ℝ) ^ 2 + E) ≤
          (N : ℝ) * (((cnSet G S p.1 p.2).card : ℝ) ^ 2 + E) :=
        mul_le_mul_of_nonneg_right hcn_le hpos
      nlinarith only [hmul, h1, hN_pos]
    exact le_trans hKST h2
  have hE_sub : (1 / 4 : ℝ) * δ ^ 2 * (N : ℝ) ^ 2 ≤ E - (N : ℝ) := by
    have hN_le : (N : ℝ) ≤ (1 / 4 : ℝ) * δ ^ 2 * (N : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (1 / 4 : ℝ) * δ ^ 2 * (N : ℝ) := by linarith only [hδ2N]
      nlinarith only [this, hN_pos]
    linarith only [hE_ge, hN_le]
  have hprod_ge : (1 / 8 : ℝ) * δ ^ 4 * (N : ℝ) ^ 4 ≤ E * (E - (N : ℝ)) := by
    have h1 : 0 ≤ (1 / 4 : ℝ) * δ ^ 2 * (N : ℝ) ^ 2 := by positivity
    have h2 : 0 ≤ E := Nat.cast_nonneg _
    calc (1 / 8 : ℝ) * δ ^ 4 * (N : ℝ) ^ 4
        = ((1 / 2 : ℝ) * δ ^ 2 * (N : ℝ) ^ 2) * ((1 / 4 : ℝ) * δ ^ 2 * (N : ℝ) ^ 2) := by ring
      _ ≤ E * (E - (N : ℝ)) := mul_le_mul hE_ge hE_sub h1 h2
  have hprod_le : E * (E - (N : ℝ)) ≤ (N : ℝ) ^ 3 := by linarith only [hE_quad]
  have hfinal : δ ^ 4 * (N : ℝ) ≤ 8 := by
    have hN3_pos : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos hN_pos 3
    have h1 : (1 / 8 : ℝ) * (δ ^ 4 * (N : ℝ)) * (N : ℝ) ^ 3 ≤ 1 * (N : ℝ) ^ 3 := by
      have : (1 / 8 : ℝ) * (δ ^ 4 * (N : ℝ)) * (N : ℝ) ^ 3 = (1 / 8 : ℝ) * δ ^ 4 * (N : ℝ) ^ 4 := by ring
      linarith only [this, hprod_ge, hprod_le]
    have h2 : (1 / 8 : ℝ) * (δ ^ 4 * (N : ℝ)) ≤ 1 := by
      by_contra hgt
      push Not at hgt
      nlinarith only [hgt, h1, hN3_pos]
    linarith only [h2]
  linarith only [hfinal, hN]

lemma inj_vec8 {α : Type*} {v0 v1 v2 v3 v4 v5 v6 v7 : α}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h05 : v0 ≠ v5) (h06 : v0 ≠ v6) (h07 : v0 ≠ v7)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
    (h15 : v1 ≠ v5) (h16 : v1 ≠ v6) (h17 : v1 ≠ v7)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5) (h26 : v2 ≠ v6) (h27 : v2 ≠ v7)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h36 : v3 ≠ v6) (h37 : v3 ≠ v7)
    (h45 : v4 ≠ v5) (h46 : v4 ≠ v6) (h47 : v4 ≠ v7)
    (h56 : v5 ≠ v6) (h57 : v5 ≠ v7) (h67 : v6 ≠ v7) :
    (![v0, v1, v2, v3, v4, v5, v6, v7] : Fin 8 → α).Injective := by
  intro i j hij
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => exact absurd hij h01
  | ⟨0, _⟩, ⟨2, _⟩ => exact absurd hij h02
  | ⟨0, _⟩, ⟨3, _⟩ => exact absurd hij h03
  | ⟨0, _⟩, ⟨4, _⟩ => exact absurd hij h04
  | ⟨0, _⟩, ⟨5, _⟩ => exact absurd hij h05
  | ⟨0, _⟩, ⟨6, _⟩ => exact absurd hij h06
  | ⟨0, _⟩, ⟨7, _⟩ => exact absurd hij h07
  | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij.symm h01
  | ⟨1, _⟩, ⟨1, _⟩ => rfl
  | ⟨1, _⟩, ⟨2, _⟩ => exact absurd hij h12
  | ⟨1, _⟩, ⟨3, _⟩ => exact absurd hij h13
  | ⟨1, _⟩, ⟨4, _⟩ => exact absurd hij h14
  | ⟨1, _⟩, ⟨5, _⟩ => exact absurd hij h15
  | ⟨1, _⟩, ⟨6, _⟩ => exact absurd hij h16
  | ⟨1, _⟩, ⟨7, _⟩ => exact absurd hij h17
  | ⟨2, _⟩, ⟨0, _⟩ => exact absurd hij.symm h02
  | ⟨2, _⟩, ⟨1, _⟩ => exact absurd hij.symm h12
  | ⟨2, _⟩, ⟨2, _⟩ => rfl
  | ⟨2, _⟩, ⟨3, _⟩ => exact absurd hij h23
  | ⟨2, _⟩, ⟨4, _⟩ => exact absurd hij h24
  | ⟨2, _⟩, ⟨5, _⟩ => exact absurd hij h25
  | ⟨2, _⟩, ⟨6, _⟩ => exact absurd hij h26
  | ⟨2, _⟩, ⟨7, _⟩ => exact absurd hij h27
  | ⟨3, _⟩, ⟨0, _⟩ => exact absurd hij.symm h03
  | ⟨3, _⟩, ⟨1, _⟩ => exact absurd hij.symm h13
  | ⟨3, _⟩, ⟨2, _⟩ => exact absurd hij.symm h23
  | ⟨3, _⟩, ⟨3, _⟩ => rfl
  | ⟨3, _⟩, ⟨4, _⟩ => exact absurd hij h34
  | ⟨3, _⟩, ⟨5, _⟩ => exact absurd hij h35
  | ⟨3, _⟩, ⟨6, _⟩ => exact absurd hij h36
  | ⟨3, _⟩, ⟨7, _⟩ => exact absurd hij h37
  | ⟨4, _⟩, ⟨0, _⟩ => exact absurd hij.symm h04
  | ⟨4, _⟩, ⟨1, _⟩ => exact absurd hij.symm h14
  | ⟨4, _⟩, ⟨2, _⟩ => exact absurd hij.symm h24
  | ⟨4, _⟩, ⟨3, _⟩ => exact absurd hij.symm h34
  | ⟨4, _⟩, ⟨4, _⟩ => rfl
  | ⟨4, _⟩, ⟨5, _⟩ => exact absurd hij h45
  | ⟨4, _⟩, ⟨6, _⟩ => exact absurd hij h46
  | ⟨4, _⟩, ⟨7, _⟩ => exact absurd hij h47
  | ⟨5, _⟩, ⟨0, _⟩ => exact absurd hij.symm h05
  | ⟨5, _⟩, ⟨1, _⟩ => exact absurd hij.symm h15
  | ⟨5, _⟩, ⟨2, _⟩ => exact absurd hij.symm h25
  | ⟨5, _⟩, ⟨3, _⟩ => exact absurd hij.symm h35
  | ⟨5, _⟩, ⟨4, _⟩ => exact absurd hij.symm h45
  | ⟨5, _⟩, ⟨5, _⟩ => rfl
  | ⟨5, _⟩, ⟨6, _⟩ => exact absurd hij h56
  | ⟨5, _⟩, ⟨7, _⟩ => exact absurd hij h57
  | ⟨6, _⟩, ⟨0, _⟩ => exact absurd hij.symm h06
  | ⟨6, _⟩, ⟨1, _⟩ => exact absurd hij.symm h16
  | ⟨6, _⟩, ⟨2, _⟩ => exact absurd hij.symm h26
  | ⟨6, _⟩, ⟨3, _⟩ => exact absurd hij.symm h36
  | ⟨6, _⟩, ⟨4, _⟩ => exact absurd hij.symm h46
  | ⟨6, _⟩, ⟨5, _⟩ => exact absurd hij.symm h56
  | ⟨6, _⟩, ⟨6, _⟩ => rfl
  | ⟨6, _⟩, ⟨7, _⟩ => exact absurd hij h67
  | ⟨7, _⟩, ⟨0, _⟩ => exact absurd hij.symm h07
  | ⟨7, _⟩, ⟨1, _⟩ => exact absurd hij.symm h17
  | ⟨7, _⟩, ⟨2, _⟩ => exact absurd hij.symm h27
  | ⟨7, _⟩, ⟨3, _⟩ => exact absurd hij.symm h37
  | ⟨7, _⟩, ⟨4, _⟩ => exact absurd hij.symm h47
  | ⟨7, _⟩, ⟨5, _⟩ => exact absurd hij.symm h57
  | ⟨7, _⟩, ⟨6, _⟩ => exact absurd hij.symm h67
  | ⟨7, _⟩, ⟨7, _⟩ => rfl

lemma ordK5_le_of_F_free {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hfree : F.Free G) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hn : 16 ≤ δ ^ 4 * (n : ℝ)) :
    (ordK5 G Finset.univ : ℝ) ≤ δ * (n : ℝ) ^ 5 := by
  let S : Finset (Fin n) := Finset.univ
  have hK5_eq : ordK5 G S = ∑ c3 ∈ S, ∑ c4 ∈ S.filter (G.Adj c3), ordTri G (cnSet G S c3 c4) := by
    refine Finset.sum_congr rfl fun c3 _ => ?_
    refine Finset.sum_congr rfl fun c4 _ => ?_
    congr 1
    ext w
    simp [S, cnSet]
  have hterm : ∀ c3 ∈ S, ∀ c4 ∈ S.filter (G.Adj c3),
      (ordTri G (cnSet G S c3 c4) : ℝ) < δ * (n : ℝ) ^ 3 := by
    intro c3 _ c4 hc4
    have hc3c4 : G.Adj c3 c4 := (Finset.mem_filter.mp hc4).2
    refine ordTri_lt_of_K222_free G (cnSet G S c3 c4) (N := n)
      ((Finset.card_le_univ _).trans (by simp)) ?_ hδ0 hδ1 hn
    rintro ⟨a0, ha0, b0, hb0, a1, ha1, b1, hb1, a2, ha2, b2, hb2, hinj6,
      e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩
    simp only [cnSet, Finset.mem_filter] at ha0 hb0 ha1 hb1 ha2 hb2
    have hne34 : c3 ≠ c4 := fun h => by subst h; exact G.loopless.irrefl _ hc3c4
    have hne : ∀ x ∈ cnSet G S c3 c4, x ≠ c3 ∧ x ≠ c4 := by
      intro x hx
      simp only [cnSet, Finset.mem_filter] at hx
      exact ⟨fun h => by subst h; exact G.loopless.irrefl _ hx.2.1,
             fun h => by subst h; exact G.loopless.irrefl _ hx.2.2⟩
    have ha0' := hne a0 (Finset.mem_filter.mpr ha0)
    have hb0' := hne b0 (Finset.mem_filter.mpr hb0)
    have ha1' := hne a1 (Finset.mem_filter.mpr ha1)
    have hb1' := hne b1 (Finset.mem_filter.mpr hb1)
    have ha2' := hne a2 (Finset.mem_filter.mpr ha2)
    have hb2' := hne b2 (Finset.mem_filter.mpr hb2)
    have hp : ∀ (i j : Fin 6), i ≠ j →
        (![a0, b0, a1, b1, a2, b2] i) ≠ (![a0, b0, a1, b1, a2, b2] j) :=
      fun i j hij h => hij (hinj6 h)
    have hinj8 : ![a0, a1, a2, b0, b1, b2, c3, c4].Injective :=
      inj_vec8
        (hp 0 2 (by decide)) (hp 0 4 (by decide)) (hp 0 1 (by decide))
        (hp 0 3 (by decide)) (hp 0 5 (by decide)) ha0'.1 ha0'.2
        (hp 2 4 (by decide)) (hp 2 1 (by decide)) (hp 2 3 (by decide))
        (hp 2 5 (by decide)) ha1'.1 ha1'.2
        (hp 4 1 (by decide)) (hp 4 3 (by decide)) (hp 4 5 (by decide)) ha2'.1 ha2'.2
        (hp 1 3 (by decide)) (hp 1 5 (by decide)) hb0'.1 hb0'.2
        (hp 3 5 (by decide)) hb1'.1 hb1'.2
        hb2'.1 hb2'.2 hne34
    exact hfree (F_copy_of_K22211 a0 b0 a1 b1 a2 b2 c3 c4 hinj8
      e1 e3 e2 e4 e9 e5.symm e10 e7.symm e11.symm
      hb0.2.1.symm hb1.2.1.symm hb2.2.1.symm
      ha0.2.2.symm ha1.2.2.symm ha2.2.2.symm
      hb0.2.2.symm hb1.2.2.symm hb2.2.2.symm hc3c4)
  rw [hK5_eq]
  push_cast
  calc (∑ c3 ∈ S, ∑ c4 ∈ S.filter (G.Adj c3), (ordTri G (cnSet G S c3 c4) : ℝ))
      ≤ ∑ _c3 ∈ S, ∑ _c4 ∈ S.filter (G.Adj _c3), (δ * (n : ℝ) ^ 3) :=
        Finset.sum_le_sum fun c3 hc3 => Finset.sum_le_sum fun c4 hc4 => (hterm c3 hc3 c4 hc4).le
    _ = (ordEdges G S : ℝ) * (δ * (n : ℝ) ^ 3) := by
        simp only [Finset.sum_const, nsmul_eq_mul, ordEdges, degIn]
        rw [← Finset.sum_mul]
        push_cast; rfl
    _ ≤ (n : ℝ) ^ 2 * (δ * (n : ℝ) ^ 3) := by
        have hE : (ordEdges G S : ℝ) ≤ (n : ℝ) ^ 2 := by
          exact_mod_cast le_trans (ordEdges_le_sq G S) (by simp [S])
        exact mul_le_mul_of_nonneg_right hE (by positivity)
    _ = δ * (n : ℝ) ^ 5 := by ring

lemma turan_K3_sparse {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {N c : ℝ} (hN : 0 < N) (hSN : (S.card : ℝ) ≤ N) (hc : 0 < c) :
    (ordEdges G S : ℝ) ≤ (1 / 2 : ℝ) * (S.card : ℝ) ^ 2 + c * N ^ 2 +
      (ordTri G S : ℝ) / (2 * c * N) := by
  let M : ℝ := (S.card : ℝ)
  let E : ℝ := (ordEdges G S : ℝ)
  let T : ℝ := (ordTri G S : ℝ)
  have h2sq := two_sum_degIn_sq_le G S
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun v => (degIn G S v : ℝ))
  have hsum : (∑ v ∈ S, (degIn G S v : ℝ)) = E := by
    dsimp only [E]; rw [ordEdges]; push_cast; rfl
  rw [hsum] at hcs
  have hE_quad : 2 * E ^ 2 ≤ E * M ^ 2 + T * M := by
    calc 2 * E ^ 2 ≤ 2 * (M * ∑ v ∈ S, (degIn G S v : ℝ) ^ 2) := by nlinarith
      _ = M * (2 * ∑ v ∈ S, (degIn G S v : ℝ) ^ 2) := by ring
      _ ≤ M * (E * M + T) := mul_le_mul_of_nonneg_left h2sq (Nat.cast_nonneg _)
      _ = E * M ^ 2 + T * M := by ring
  by_cases hle : E ≤ (1 / 2 : ℝ) * M ^ 2 + c * N ^ 2
  · have hT0 : 0 ≤ T / (2 * c * N) := by positivity
    linarith
  · push Not at hle
    have hE_gt : c * N ^ 2 < E := by
      have : 0 ≤ (1 / 2 : ℝ) * M ^ 2 := by positivity
      linarith
    have hE_pos : 0 < E := lt_trans (by positivity) hE_gt
    have h2E_ge : 2 * c * N ^ 2 ≤ 2 * E - M ^ 2 := by linarith
    have hmul : 2 * c * N ^ 2 * E ≤ T * N := by
      have h1 : 2 * c * N ^ 2 * E ≤ E * (2 * E - M ^ 2) := by nlinarith
      have h2 : T * M ≤ T * N := mul_le_mul_of_nonneg_left hSN (Nat.cast_nonneg _)
      linarith
    have hE_le_div : E ≤ T / (2 * c * N) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * c * N)]
      have : E * (2 * c * N) * N ≤ T * N := by nlinarith
      nlinarith
    have hpos : 0 ≤ (1 / 2 : ℝ) * M ^ 2 + c * N ^ 2 := by positivity
    linarith

lemma turan_K4_sparse {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {N c1 c2 : ℝ} (hN : 0 < N) (hSN : (S.card : ℝ) ≤ N) (hc1 : 0 < c1) (hc2 : 0 < c2) :
    (ordEdges G S : ℝ) ≤ (2 / 3 : ℝ) * (S.card : ℝ) ^ 2 + (c2 + c1 / c2) * N ^ 2 +
      (ordK4 G S : ℝ) / (3 * c1 * c2 * N ^ 2) := by
  let M : ℝ := (S.card : ℝ)
  let E : ℝ := (ordEdges G S : ℝ)
  let K4 : ℝ := (ordK4 G S : ℝ)
  have hv_bound : ∀ v ∈ S,
      (ordEdges G (S.filter (G.Adj v)) : ℝ) ≤
        (1 / 2 : ℝ) * (degIn G S v : ℝ) ^ 2 + c1 * N ^ 2 +
          (ordTri G (S.filter (G.Adj v)) : ℝ) / (2 * c1 * N) := by
    intro v _
    have hcard : ((S.filter (G.Adj v)).card : ℝ) ≤ N :=
      le_trans (by exact_mod_cast Finset.card_filter_le _ _) hSN
    simpa [degIn] using turan_K3_sparse G (S.filter (G.Adj v)) hN hcard hc1
  have hT_le : (ordTri G S : ℝ) ≤
      (1 / 2 : ℝ) * ∑ v ∈ S, (degIn G S v : ℝ) ^ 2 + (S.card : ℝ) * (c1 * N ^ 2) +
        K4 / (2 * c1 * N) := by
    have h1 : (ordTri G S : ℝ) = ∑ v ∈ S, (ordEdges G (S.filter (G.Adj v)) : ℝ) := by
      rw [ordTri]; push_cast; rfl
    have hK4_eq : K4 = ∑ v ∈ S, (ordTri G (S.filter (G.Adj v)) : ℝ) := by
      dsimp only [K4]; rw [ordK4]; push_cast; rfl
    have h2 : ∑ v ∈ S, ((1 / 2 : ℝ) * (degIn G S v : ℝ) ^ 2 + c1 * N ^ 2 +
        (ordTri G (S.filter (G.Adj v)) : ℝ) / (2 * c1 * N)) =
        (1 / 2 : ℝ) * ∑ v ∈ S, (degIn G S v : ℝ) ^ 2 + (S.card : ℝ) * (c1 * N ^ 2) +
          K4 / (2 * c1 * N) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      rw [Finset.sum_const, nsmul_eq_mul, hK4_eq]
      ring
    rw [h1, ← h2]
    exact Finset.sum_le_sum hv_bound
  have h2sq := two_sum_degIn_sq_le G S
  have h32sq : (3 / 2 : ℝ) * ∑ v ∈ S, (degIn G S v : ℝ) ^ 2 ≤
      E * M + c1 * M * N ^ 2 + K4 / (2 * c1 * N) := by
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun v => (degIn G S v : ℝ))
  have hsum : (∑ v ∈ S, (degIn G S v : ℝ)) = E := by
    dsimp only [E]; rw [ordEdges]; push_cast; rfl
  rw [hsum] at hcs
  have hE_quad : (3 / 2 : ℝ) * E ^ 2 ≤ E * M ^ 2 + c1 * N ^ 4 + K4 / (2 * c1) := by
    have hmulM : (3 / 2 : ℝ) * E ^ 2 ≤ M * (E * M + c1 * M * N ^ 2 + K4 / (2 * c1 * N)) := by
      calc (3 / 2 : ℝ) * E ^ 2
          ≤ (3 / 2 : ℝ) * (M * ∑ v ∈ S, (degIn G S v : ℝ) ^ 2) := by nlinarith
        _ = M * ((3 / 2 : ℝ) * ∑ v ∈ S, (degIn G S v : ℝ) ^ 2) := by ring
        _ ≤ M * (E * M + c1 * M * N ^ 2 + K4 / (2 * c1 * N)) :=
            mul_le_mul_of_nonneg_left h32sq (Nat.cast_nonneg _)
    have hM2_le : M ^ 2 ≤ N ^ 2 := by
      have : 0 ≤ M := Nat.cast_nonneg _
      nlinarith
    have hterm1 : c1 * M ^ 2 * N ^ 2 ≤ c1 * N ^ 4 := by
      have h1 : M ^ 2 * N ^ 2 ≤ N ^ 2 * N ^ 2 := mul_le_mul_of_nonneg_right hM2_le (sq_nonneg N)
      have h2 : c1 * (M ^ 2 * N ^ 2) ≤ c1 * (N ^ 2 * N ^ 2) := mul_le_mul_of_nonneg_left h1 hc1.le
      linarith
    have hterm2 : M * (K4 / (2 * c1 * N)) ≤ K4 / (2 * c1) := by
      have hK40 : 0 ≤ K4 := Nat.cast_nonneg _
      have hNne : N ≠ 0 := hN.ne'
      have hc1ne : c1 ≠ 0 := hc1.ne'
      calc M * (K4 / (2 * c1 * N))
          ≤ N * (K4 / (2 * c1 * N)) := mul_le_mul_of_nonneg_right hSN (by positivity)
        _ = K4 / (2 * c1) := by field_simp
    linarith
  by_cases hle : E ≤ (2 / 3 : ℝ) * M ^ 2 + c2 * N ^ 2
  · have hpos1 : 0 ≤ (c1 / c2) * N ^ 2 := by positivity
    have hpos2 : 0 ≤ K4 / (3 * c1 * c2 * N ^ 2) := by positivity
    linarith
  · push Not at hle
    have hE_gt : c2 * N ^ 2 < E := by
      have : 0 ≤ (2 / 3 : ℝ) * M ^ 2 := by positivity
      linarith
    have hE_pos : 0 < E := lt_trans (by positivity) hE_gt
    have hgap : (3 / 2 : ℝ) * c2 * N ^ 2 ≤ (3 / 2 : ℝ) * E - M ^ 2 := by linarith
    have hprod : (3 / 2 : ℝ) * c2 * N ^ 2 * E ≤ c1 * N ^ 4 + K4 / (2 * c1) := by
      have h1 : (3 / 2 : ℝ) * c2 * N ^ 2 * E ≤ E * ((3 / 2 : ℝ) * E - M ^ 2) := by nlinarith
      linarith
    have hdiv : E ≤ (c1 / c2) * N ^ 2 + K4 / (3 * c1 * c2 * N ^ 2) := by
      have hden : 0 < (3 / 2 : ℝ) * c2 * N ^ 2 := by positivity
      have heq : (3 / 2 : ℝ) * c2 * N ^ 2 * ((c1 / c2) * N ^ 2 + K4 / (3 * c1 * c2 * N ^ 2)) =
          (3 / 2 : ℝ) * (c1 * N ^ 4) + K4 / (2 * c1) := by
        have hc1ne : c1 ≠ 0 := hc1.ne'
        have hc2ne : c2 ≠ 0 := hc2.ne'
        have hNne : N ≠ 0 := hN.ne'
        field_simp
      have hpos_c1 : 0 ≤ c1 * N ^ 4 := by positivity
      have hmul_le : ((3 / 2 : ℝ) * c2 * N ^ 2) * E ≤
          ((3 / 2 : ℝ) * c2 * N ^ 2) * ((c1 / c2) * N ^ 2 + K4 / (3 * c1 * c2 * N ^ 2)) := by
        linarith
      exact le_of_mul_le_mul_left hmul_le hden
    have hpos : 0 ≤ (2 / 3 : ℝ) * M ^ 2 + c2 * N ^ 2 := by positivity
    linarith

lemma stability_2 {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {η δ t : ℝ} (hS : 0 < (S.card : ℝ)) (hη : 0 < η) (hδ : 0 < δ) (ht : 0 < t)
    (ht1 : t ≤ 1 / 10) (h1 : 3 * (η + δ) ≤ t ^ 2) (h2 : η + δ ≤ t)
    (hE_lo : (1 / 2 - η) * (S.card : ℝ) ^ 2 ≤ (ordEdges G S : ℝ))
    (hT_hi : (ordTri G S : ℝ) ≤ δ * (S.card : ℝ) ^ 3) :
    ∃ V0 V1 : Finset V, Disjoint V0 V1 ∧ V0 ∪ V1 = S ∧
      (ordEdges G V0 : ℝ) + (ordEdges G V1 : ℝ) ≤ 11 * t * (S.card : ℝ) ^ 2 := by
  let M : ℝ := (S.card : ℝ)
  let E : ℝ := (ordEdges G S : ℝ)
  let T : ℝ := (ordTri G S : ℝ)
  have hM_pos : 0 < M := hS
  have h2sq := two_sum_degIn_sq_le G S
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun v => (degIn G S v : ℝ))
  have hsum : (∑ v ∈ S, (degIn G S v : ℝ)) = E := by
    dsimp only [E]; rw [ordEdges]; push_cast; rfl
  rw [hsum] at hcs
  have hE_hi : E ≤ (1 / 2 + δ) * M ^ 2 := by
    by_contra hgt
    push Not at hgt
    have hE_ge : (1 / 2 - η) * M ^ 2 ≤ E := hE_lo
    have h04 : (2 / 5 : ℝ) * M ^ 2 ≤ E := by
      have : η ≤ 1 / 10 := by linarith only [h2, ht1, hδ]
      nlinarith only [hE_ge, this, hM_pos]
    have h2E : 2 * E ^ 2 ≤ E * M ^ 2 + δ * M ^ 4 := by
      have h1' : 2 * E ^ 2 ≤ 2 * (M * ∑ v ∈ S, (degIn G S v : ℝ) ^ 2) := by nlinarith only [hcs]
      have h2' : M * (2 * ∑ v ∈ S, (degIn G S v : ℝ) ^ 2) ≤ M * (E * M + T) :=
        mul_le_mul_of_nonneg_left h2sq hM_pos.le
      nlinarith only [h1', h2', hT_hi, hM_pos]
    have hdiff : δ * M ^ 4 < E * (2 * E - M ^ 2) := by
      have hgap : 2 * δ * M ^ 2 < 2 * E - M ^ 2 := by linarith only [hgt]
      have hE_half : (1 / 2 : ℝ) * M ^ 2 < E := by nlinarith only [hgt, hδ, hM_pos]
      have : ((1 / 2 : ℝ) * M ^ 2) * (2 * δ * M ^ 2) < E * (2 * E - M ^ 2) := by
        nlinarith only [hgap, hE_half, hδ, hM_pos]
      linarith only [this]
    linarith only [h2E, hdiff]
  let dbar : ℝ := E / M
  have hvar : ∑ v ∈ S, ((degIn G S v : ℝ) - dbar) ^ 2 ≤ (η + δ) * M ^ 3 := by
    have hexp : ∑ v ∈ S, ((degIn G S v : ℝ) - dbar) ^ 2 =
        (∑ v ∈ S, (degIn G S v : ℝ) ^ 2) - E ^ 2 / M := by
      have h0 : ∑ v ∈ S, ((degIn G S v : ℝ) - dbar) ^ 2 =
          (∑ v ∈ S, (degIn G S v : ℝ) ^ 2) - 2 * dbar * (∑ v ∈ S, (degIn G S v : ℝ)) +
            (S.card : ℝ) * dbar ^ 2 := by
        calc ∑ v ∈ S, ((degIn G S v : ℝ) - dbar) ^ 2
            = ∑ v ∈ S, ((degIn G S v : ℝ) ^ 2 - 2 * dbar * (degIn G S v : ℝ) + dbar ^ 2) :=
              Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ v ∈ S, ((degIn G S v : ℝ) ^ 2 - 2 * dbar * (degIn G S v : ℝ)) +
                ∑ _v ∈ S, dbar ^ 2 := Finset.sum_add_distrib
          _ = (∑ v ∈ S, (degIn G S v : ℝ) ^ 2) - (∑ v ∈ S, 2 * dbar * (degIn G S v : ℝ)) +
                (S.card : ℝ) * dbar ^ 2 := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          _ = (∑ v ∈ S, (degIn G S v : ℝ) ^ 2) - 2 * dbar * (∑ v ∈ S, (degIn G S v : ℝ)) +
                (S.card : ℝ) * dbar ^ 2 := by
              rw [← Finset.mul_sum]
      rw [h0, hsum]
      have hMne : M ≠ 0 := hM_pos.ne'
      dsimp only [dbar]
      field_simp; ring
    rw [hexp]
    have hsum_sq : ∑ v ∈ S, (degIn G S v : ℝ) ^ 2 ≤ (E * M + δ * M ^ 3) / 2 := by
      linarith only [h2sq, hT_hi]
    have hE0 : 0 ≤ E := Nat.cast_nonneg _
    have hEM : E ≤ M ^ 2 := by
      have : δ ≤ 1 / 10 := by linarith only [h2, ht1, hη]
      nlinarith only [hE_hi, this, hM_pos]
    have hgap : (1 / 2 : ℝ) * M - E / M ≤ η * M := by
      rw [sub_le_iff_le_add]
      have h1 : (1 / 2 - η) * M ≤ E / M := by
        rw [le_div_iff₀ hM_pos]; nlinarith only [hE_lo]
      linarith only [h1]
    have hprod : E * ((1 / 2 : ℝ) * M - E / M) ≤ η * M ^ 3 := by
      by_cases hp : 0 ≤ (1 / 2 : ℝ) * M - E / M
      · calc E * ((1 / 2 : ℝ) * M - E / M) ≤ M ^ 2 * (η * M) :=
            mul_le_mul hEM hgap hp (by positivity)
          _ = η * M ^ 3 := by ring
      · push Not at hp
        have : E * ((1 / 2 : ℝ) * M - E / M) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hE0 hp.le
        have : 0 ≤ η * M ^ 3 := by positivity
        linarith only [‹E * ((1 / 2 : ℝ) * M - E / M) ≤ 0›, this]
    have hMne : M ≠ 0 := hM_pos.ne'
    have heq : (E * M + δ * M ^ 3) / 2 - E ^ 2 / M =
        E * ((1 / 2 : ℝ) * M - E / M) + (1 / 2 : ℝ) * δ * M ^ 3 := by
      field_simp; ring
    have hδpos : 0 ≤ δ * M ^ 3 := by positivity
    linarith only [hsum_sq, heq, hprod, hδpos]
  let B1 := S.filter (fun v => 3 * δ * M ^ 2 < (ordEdges G (S.filter (G.Adj v)) : ℝ))
  let B2 := S.filter (fun v => 3 * (η + δ) * M ^ 2 < ((degIn G S v : ℝ) - dbar) ^ 2)
  have hB1 : (B1.card : ℝ) < M / 3 := by
    by_cases he : B1.card = 0
    · rw [he, Nat.cast_zero]; positivity
    · have hB1_pos : (0 : ℝ) < B1.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)
      have hsumB1 : (B1.card : ℝ) * (3 * δ * M ^ 2) <
          ∑ v ∈ B1, (ordEdges G (S.filter (G.Adj v)) : ℝ) := by
        calc (B1.card : ℝ) * (3 * δ * M ^ 2)
            = ∑ _v ∈ B1, (3 * δ * M ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ v ∈ B1, (ordEdges G (S.filter (G.Adj v)) : ℝ) := by
              refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (Nat.pos_of_ne_zero he)) ?_
              intro v hv; exact (Finset.mem_filter.mp hv).2
      have hle_T : ∑ v ∈ B1, (ordEdges G (S.filter (G.Adj v)) : ℝ) ≤ T := by
        have hsub : B1 ⊆ S := Finset.filter_subset _ _
        have hle1 : ∑ v ∈ B1, (ordEdges G (S.filter (G.Adj v)) : ℝ) ≤
            ∑ v ∈ S, (ordEdges G (S.filter (G.Adj v)) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
        have hTeq : ∑ v ∈ S, (ordEdges G (S.filter (G.Adj v)) : ℝ) = T := by
          dsimp only [T]; rw [ordTri]; push_cast; rfl
        linarith only [hle1, hTeq]
      have hlt : (B1.card : ℝ) * (3 * δ * M ^ 2) < δ * M ^ 3 := by linarith only [hsumB1, hle_T, hT_hi]
      have hden : 0 < 3 * δ * M ^ 2 := by positivity
      nlinarith only [hlt, hden]
  have hB2 : (B2.card : ℝ) < M / 3 := by
    by_cases he : B2.card = 0
    · rw [he, Nat.cast_zero]; positivity
    · have hsumB2 : (B2.card : ℝ) * (3 * (η + δ) * M ^ 2) <
          ∑ v ∈ B2, ((degIn G S v : ℝ) - dbar) ^ 2 := by
        calc (B2.card : ℝ) * (3 * (η + δ) * M ^ 2)
            = ∑ _v ∈ B2, (3 * (η + δ) * M ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ v ∈ B2, ((degIn G S v : ℝ) - dbar) ^ 2 := by
              refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (Nat.pos_of_ne_zero he)) ?_
              intro v hv; exact (Finset.mem_filter.mp hv).2
      have hle_V : ∑ v ∈ B2, ((degIn G S v : ℝ) - dbar) ^ 2 ≤ (η + δ) * M ^ 3 := by
        have hsub : B2 ⊆ S := Finset.filter_subset _ _
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _) hvar
      have hlt : (B2.card : ℝ) * (3 * (η + δ) * M ^ 2) < (η + δ) * M ^ 3 := by linarith only [hsumB2, hle_V]
      have hden : 0 < 3 * (η + δ) * M ^ 2 := by positivity
      nlinarith only [hlt, hden]
  have hSdiff : (S \ (B1 ∪ B2)).Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have hle0 : S.card ≤ (B1 ∪ B2).card := by
      have : (S \ (B1 ∪ B2)).card = 0 := by omega
      rw [Finset.card_sdiff] at this
      have hsub : B1 ∪ B2 ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [Finset.inter_eq_left.mpr hsub] at this
      omega
    have hle_real : M ≤ (B1.card : ℝ) + (B2.card : ℝ) := by
      dsimp only [M]; exact_mod_cast le_trans hle0 (Finset.card_union_le _ _)
    linarith only [hle_real, hB1, hB2, hM_pos]
  obtain ⟨v, hv⟩ := hSdiff
  rw [Finset.mem_sdiff, Finset.mem_union] at hv
  have hvS : v ∈ S := hv.1
  have hv1 : (ordEdges G (S.filter (G.Adj v)) : ℝ) ≤ 3 * δ * M ^ 2 := by
    by_contra hgt; exact hv.2 (Or.inl (Finset.mem_filter.mpr ⟨hvS, not_le.mp hgt⟩))
  have hv2 : ((degIn G S v : ℝ) - dbar) ^ 2 ≤ 3 * (η + δ) * M ^ 2 := by
    by_contra hgt; exact hv.2 (Or.inr (Finset.mem_filter.mpr ⟨hvS, not_le.mp hgt⟩))
  let V1 := S.filter (G.Adj v)
  let V0 := S \ V1
  refine ⟨V0, V1, disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.filter_subset _ _), ?_⟩
  have hEV1 : (ordEdges G V1 : ℝ) ≤ 3 * t * M ^ 2 := by
    have hδt : δ ≤ t := by linarith only [h2, hη]
    calc (ordEdges G V1 : ℝ) ≤ 3 * δ * M ^ 2 := hv1
      _ ≤ 3 * t * M ^ 2 := by nlinarith only [hδt, hM_pos]
  have hsdiff := ordEdges_sdiff_eq G (Finset.filter_subset (G.Adj v) S)
  have hsum_abs : ∑ u ∈ S, |(degIn G S u : ℝ) - dbar| ≤ t * M ^ 2 := by
    have hcs_abs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun u => |(degIn G S u : ℝ) - dbar|)
    have hsq : ∑ u ∈ S, |(degIn G S u : ℝ) - dbar| ^ 2 = ∑ u ∈ S, ((degIn G S u : ℝ) - dbar) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ => sq_abs _
    rw [hsq] at hcs_abs
    have hbound : (∑ u ∈ S, |(degIn G S u : ℝ) - dbar|) ^ 2 ≤ (t * M ^ 2) ^ 2 := by
      have h1' : (η + δ) * M ^ 3 ≤ (t ^ 2 / 3) * M ^ 3 := by
        have : η + δ ≤ t ^ 2 / 3 := by linarith only [h1]
        have hM3 : 0 ≤ M ^ 3 := pow_nonneg hM_pos.le 3
        exact mul_le_mul_of_nonneg_right this hM3
      calc (∑ u ∈ S, |(degIn G S u : ℝ) - dbar|) ^ 2
          ≤ M * ((η + δ) * M ^ 3) := le_trans hcs_abs (mul_le_mul_of_nonneg_left hvar hM_pos.le)
        _ ≤ M * ((t ^ 2 / 3) * M ^ 3) := mul_le_mul_of_nonneg_left h1' hM_pos.le
        _ ≤ (t * M ^ 2) ^ 2 := by nlinarith only [ht, hM_pos]
    have hnonneg : 0 ≤ t * M ^ 2 := by positivity
    have hsum0 : 0 ≤ ∑ u ∈ S, |(degIn G S u : ℝ) - dbar| :=
      Finset.sum_nonneg fun u _ => abs_nonneg ((degIn G S u : ℝ) - dbar)
    nlinarith only [hbound, hnonneg, hsum0]
  have hdiff_sum : (∑ u ∈ V0, (degIn G S u : ℝ)) - (∑ u ∈ V1, (degIn G S u : ℝ)) ≤
      t * M ^ 2 + ((V0.card : ℝ) - (V1.card : ℝ)) * dbar := by
    have hV0 : ∑ u ∈ V0, (degIn G S u : ℝ) =
        ∑ u ∈ V0, ((degIn G S u : ℝ) - dbar) + (V0.card : ℝ) * dbar := by
      calc ∑ u ∈ V0, (degIn G S u : ℝ)
          = ∑ u ∈ V0, (((degIn G S u : ℝ) - dbar) + dbar) := Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ u ∈ V0, ((degIn G S u : ℝ) - dbar) + (V0.card : ℝ) * dbar := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hV1 : ∑ u ∈ V1, (degIn G S u : ℝ) =
        ∑ u ∈ V1, ((degIn G S u : ℝ) - dbar) + (V1.card : ℝ) * dbar := by
      calc ∑ u ∈ V1, (degIn G S u : ℝ)
          = ∑ u ∈ V1, (((degIn G S u : ℝ) - dbar) + dbar) := Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ u ∈ V1, ((degIn G S u : ℝ) - dbar) + (V1.card : ℝ) * dbar := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have htri : ∑ u ∈ V0, ((degIn G S u : ℝ) - dbar) - ∑ u ∈ V1, ((degIn G S u : ℝ) - dbar) ≤
        ∑ u ∈ S, |(degIn G S u : ℝ) - dbar| := by
      have h1 : ∑ u ∈ V0, ((degIn G S u : ℝ) - dbar) ≤ ∑ u ∈ V0, |(degIn G S u : ℝ) - dbar| :=
        Finset.sum_le_sum fun _ _ => le_abs_self _
      have h2 : - ∑ u ∈ V1, ((degIn G S u : ℝ) - dbar) ≤ ∑ u ∈ V1, |(degIn G S u : ℝ) - dbar| := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun _ _ => neg_le_abs _
      have h3 : ∑ u ∈ V0, |(degIn G S u : ℝ) - dbar| + ∑ u ∈ V1, |(degIn G S u : ℝ) - dbar| =
          ∑ u ∈ S, |(degIn G S u : ℝ) - dbar| := by
        rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.filter_subset _ _)]
      linarith only [h1, h2, h3]
    linarith only [hV0, hV1, htri, hsum_abs]
  have hdv_abs : |(degIn G S v : ℝ) - dbar| ≤ t * M := by
    have hsq : |(degIn G S v : ℝ) - dbar| ^ 2 ≤ (t * M) ^ 2 := by
      rw [sq_abs]
      have : 3 * (η + δ) ≤ t ^ 2 := h1
      nlinarith only [hv2, this, hM_pos]
    have : 0 ≤ t * M := by positivity
    nlinarith only [hsq, this, abs_nonneg ((degIn G S v : ℝ) - dbar)]
  have hdbar_abs : |dbar - (1 / 2 : ℝ) * M| ≤ (η + δ) * M := by
    rw [abs_le]
    have hlo : (1 / 2 - η) * M ≤ dbar := by
      dsimp only [dbar]; rw [le_div_iff₀ hM_pos]; nlinarith only [hE_lo]
    have hhi : dbar ≤ (1 / 2 + δ) * M := by
      dsimp only [dbar]; rw [div_le_iff₀ hM_pos]; nlinarith only [hE_hi]
    constructor <;> nlinarith only [hlo, hhi, hη, hδ, hM_pos]
  have hcard_V01 : (V0.card : ℝ) - (V1.card : ℝ) = M - 2 * (degIn G S v : ℝ) := by
    have h1 : V0.card + V1.card = S.card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset (Finset.filter_subset _ _)]
    have h2 : (V0.card : ℝ) + (V1.card : ℝ) = M := by dsimp only [M]; exact_mod_cast h1
    have h3 : (V1.card : ℝ) = (degIn G S v : ℝ) := rfl
    linarith only [h2, h3]
  have hM2d : |(V0.card : ℝ) - (V1.card : ℝ)| ≤ 4 * t * M := by
    rw [hcard_V01]
    have heq : M - 2 * (degIn G S v : ℝ) = -2 * ((degIn G S v : ℝ) - dbar) - 2 * (dbar - (1 / 2 : ℝ) * M) := by ring
    rw [heq]
    have htri := abs_add_le (-2 * ((degIn G S v : ℝ) - dbar)) (-2 * (dbar - (1 / 2 : ℝ) * M))
    rw [abs_mul, abs_mul] at htri
    norm_num at htri
    have hsub : -2 * ((degIn G S v : ℝ) - dbar) - 2 * (dbar - (1 / 2 : ℝ) * M) =
        -(2 * ((degIn G S v : ℝ) - dbar)) + -(2 * (dbar - (1 / 2 : ℝ) * M)) := by ring
    have hηδ : (η + δ) * M ≤ t * M := mul_le_mul_of_nonneg_right h2 hM_pos.le
    rw [hsub]
    linarith only [htri, hdv_abs, hdbar_abs, hηδ]
  have hdbar_le : 0 ≤ dbar ∧ dbar ≤ M := by
    have hE0 : 0 ≤ E := Nat.cast_nonneg _
    have hEM : E ≤ M ^ 2 := by
      have : δ ≤ 1 / 10 := by linarith only [h2, ht1, hη]
      nlinarith only [hE_hi, this, hM_pos]
    refine ⟨div_nonneg hE0 hM_pos.le, ?_⟩
    dsimp only [dbar]; rw [div_le_iff₀ hM_pos]; linarith only [hEM]
  have hprod_le : ((V0.card : ℝ) - (V1.card : ℝ)) * dbar ≤ 4 * t * M ^ 2 := by
    have h1 : (V0.card : ℝ) - (V1.card : ℝ) ≤ 4 * t * M := (abs_le.mp hM2d).2
    calc ((V0.card : ℝ) - (V1.card : ℝ)) * dbar
        ≤ (4 * t * M) * M := by
          have : 0 ≤ 4 * t * M := by positivity
          nlinarith only [h1, hdbar_le.1, hdbar_le.2, this]
      _ = 4 * t * M ^ 2 := by ring
  linarith only [hsdiff, hEV1, hdiff_sum, hprod_le]

private lemma sdiff_deg_sum_bound {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (v : V) {dbar ρ t : ℝ}
    (hM_pos : 0 < (S.card : ℝ)) (ht : 0 < t) (h1ρ : 4 * ρ ≤ t ^ 2)
    (hvar : ∑ u ∈ S, ((degIn G S u : ℝ) - dbar) ^ 2 ≤ ρ * (S.card : ℝ) ^ 3) :
    (∑ u ∈ S \ S.filter (G.Adj v), (degIn G S u : ℝ)) -
      (∑ u ∈ S.filter (G.Adj v), (degIn G S u : ℝ)) ≤
      t * (S.card : ℝ) ^ 2 + ((S.card : ℝ) - 2 * (degIn G S v : ℝ)) * dbar := by
  let M : ℝ := (S.card : ℝ)
  let W := S.filter (G.Adj v)
  let V0 := S \ W
  have hW_card : (W.card : ℝ) = (degIn G S v : ℝ) := rfl
  have hsum_abs : ∑ u ∈ S, |(degIn G S u : ℝ) - dbar| ≤ t * M ^ 2 := by
    have hcs_abs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun u => |(degIn G S u : ℝ) - dbar|)
    have hsq : ∑ u ∈ S, |(degIn G S u : ℝ) - dbar| ^ 2 = ∑ u ∈ S, ((degIn G S u : ℝ) - dbar) ^ 2 :=
      Finset.sum_congr rfl fun u _ => sq_abs _
    rw [hsq] at hcs_abs
    have hbound : (∑ u ∈ S, |(degIn G S u : ℝ) - dbar|) ^ 2 ≤ (t * M ^ 2) ^ 2 := by
      have h1' : ρ * M ^ 3 ≤ (t ^ 2 / 4) * M ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith only [h1ρ]) (pow_nonneg hM_pos.le 3)
      calc (∑ u ∈ S, |(degIn G S u : ℝ) - dbar|) ^ 2
          ≤ M * (ρ * M ^ 3) := le_trans hcs_abs (mul_le_mul_of_nonneg_left hvar hM_pos.le)
        _ ≤ M * ((t ^ 2 / 4) * M ^ 3) := mul_le_mul_of_nonneg_left h1' hM_pos.le
        _ ≤ (t * M ^ 2) ^ 2 := by nlinarith only [ht, hM_pos]
    have hnonneg : 0 ≤ t * M ^ 2 := by positivity
    have hsum0 : 0 ≤ ∑ u ∈ S, |(degIn G S u : ℝ) - dbar| :=
      Finset.sum_nonneg fun u _ => abs_nonneg ((degIn G S u : ℝ) - dbar)
    nlinarith only [hbound, hnonneg, hsum0]
  have hcard_V0W : (V0.card : ℝ) - (W.card : ℝ) = M - 2 * (degIn G S v : ℝ) := by
    have h1' : V0.card + W.card = S.card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset (Finset.filter_subset _ _)]
    have h2' : (V0.card : ℝ) + (W.card : ℝ) = M := by dsimp only [M]; exact_mod_cast h1'
    linarith only [h2', hW_card]
  have hV0 : ∑ u ∈ V0, (degIn G S u : ℝ) =
      ∑ u ∈ V0, ((degIn G S u : ℝ) - dbar) + (V0.card : ℝ) * dbar := by
    calc ∑ u ∈ V0, (degIn G S u : ℝ)
        = ∑ u ∈ V0, (((degIn G S u : ℝ) - dbar) + dbar) := Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ u ∈ V0, ((degIn G S u : ℝ) - dbar) + (V0.card : ℝ) * dbar := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hW_sum : ∑ u ∈ W, (degIn G S u : ℝ) =
      ∑ u ∈ W, ((degIn G S u : ℝ) - dbar) + (W.card : ℝ) * dbar := by
    calc ∑ u ∈ W, (degIn G S u : ℝ)
        = ∑ u ∈ W, (((degIn G S u : ℝ) - dbar) + dbar) := Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ u ∈ W, ((degIn G S u : ℝ) - dbar) + (W.card : ℝ) * dbar := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have htri : ∑ u ∈ V0, ((degIn G S u : ℝ) - dbar) - ∑ u ∈ W, ((degIn G S u : ℝ) - dbar) ≤
      ∑ u ∈ S, |(degIn G S u : ℝ) - dbar| := by
    have h1' : ∑ u ∈ V0, ((degIn G S u : ℝ) - dbar) ≤ ∑ u ∈ V0, |(degIn G S u : ℝ) - dbar| :=
      Finset.sum_le_sum fun _ _ => le_abs_self _
    have h2' : - ∑ u ∈ W, ((degIn G S u : ℝ) - dbar) ≤ ∑ u ∈ W, |(degIn G S u : ℝ) - dbar| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun _ _ => neg_le_abs _
    have h3' : ∑ u ∈ V0, |(degIn G S u : ℝ) - dbar| + ∑ u ∈ W, |(degIn G S u : ℝ) - dbar| =
        ∑ u ∈ S, |(degIn G S u : ℝ) - dbar| := by
      rw [← Finset.sum_union disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset (Finset.filter_subset _ _)]
    linarith only [h1', h2', h3']
  rw [← hcard_V0W]
  linarith only [hV0, hW_sum, htri, hsum_abs]

private lemma poly_dev_bound {α r s d dbar M ρ t : ℝ}
    (hM_pos : 0 < M) (hα : 0 ≤ α) (hs : 1 ≤ s)
    (hαs : α * s = 1) (hαrs : α * (r + s) = 2 * r)
    (hd0 : 0 ≤ d) (hdM : d ≤ M)
    (hd_abs : |d - r * M| ≤ 2 * t * M)
    (hdbar_abs : |dbar - r * M| ≤ ρ * M) (h2ρ : ρ ≤ t) :
    α * d ^ 2 + (M - 2 * d) * dbar ≤ 3 * t * M ^ 2 := by
  have heq : α * d ^ 2 + (M - 2 * d) * dbar =
      α * (d - r * M) * (d - s * M) + (M - 2 * d) * (dbar - r * M) := by
    linear_combination (d * M) * hαrs + (-r * M ^ 2) * hαs
  have hterm1 : α * (d - r * M) * (d - s * M) ≤ M * |d - r * M| := by
    have hle : |d - s * M| ≤ s * M := by
      rw [abs_le]; constructor <;> nlinarith only [hd0, hdM, hM_pos, hs]
    have h1' : α * (d - r * M) * (d - s * M) ≤ α * |d - r * M| * |d - s * M| :=
      calc α * (d - r * M) * (d - s * M)
          ≤ |α * (d - r * M) * (d - s * M)| := le_abs_self _
        _ = α * |d - r * M| * |d - s * M| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hα]
    have h2' : α * |d - r * M| * |d - s * M| ≤ α * |d - r * M| * (s * M) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have h3' : α * |d - r * M| * (s * M) = M * |d - r * M| := by
      calc α * |d - r * M| * (s * M) = (α * s) * M * |d - r * M| := by ring
        _ = M * |d - r * M| := by rw [hαs, one_mul]
    linarith only [h1', h2', h3']
  have hterm2 : (M - 2 * d) * (dbar - r * M) ≤ M * |dbar - r * M| := by
    have hle : |M - 2 * d| ≤ M := by rw [abs_le]; constructor <;> linarith only [hd0, hdM]
    have h1' : (M - 2 * d) * (dbar - r * M) ≤ |M - 2 * d| * |dbar - r * M| :=
      calc (M - 2 * d) * (dbar - r * M)
          ≤ |(M - 2 * d) * (dbar - r * M)| := le_abs_self _
        _ = |M - 2 * d| * |dbar - r * M| := abs_mul _ _
    have h2' : |M - 2 * d| * |dbar - r * M| ≤ M * |dbar - r * M| :=
      mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    linarith only [h1', h2']
  have h1'' : M * |d - r * M| ≤ 2 * t * M ^ 2 := by nlinarith only [hd_abs, hM_pos]
  have h2'' : M * |dbar - r * M| ≤ t * M ^ 2 := by
    have : |dbar - r * M| ≤ t * M := le_trans hdbar_abs (mul_le_mul_of_nonneg_right h2ρ hM_pos.le)
    nlinarith only [this, hM_pos]
  linarith only [heq, hterm1, hterm2, h1'', h2'']

private lemma stability_3_pick {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {η δ c t : ℝ} (hS : 0 < (S.card : ℝ)) (hη : 0 < η) (hδ : 0 < δ)
    (hc : 0 < c) (ht : 0 < t) (ht1 : t ≤ 1 / 100)
    (h1 : 4 * (η + c + δ / (2 * c)) ≤ t ^ 2)
    (h2 : η + c + δ / (2 * c) ≤ t)
    (hE_lo : (2 / 3 - η) * (S.card : ℝ) ^ 2 ≤ (ordEdges G S : ℝ))
    (hK4_hi : (ordK4 G S : ℝ) ≤ δ * (S.card : ℝ) ^ 4) :
    ∃ v ∈ S,
      (ordTri G (S.filter (G.Adj v)) : ℝ) ≤ 4 * δ * (S.card : ℝ) ^ 3 ∧
      |(degIn G S v : ℝ) - (2 / 3 : ℝ) * (S.card : ℝ)| ≤ 2 * t * (S.card : ℝ) ∧
      |(ordEdges G S : ℝ) / (S.card : ℝ) - (2 / 3 : ℝ) * (S.card : ℝ)| ≤
        (η + c + δ / (2 * c)) * (S.card : ℝ) ∧
      (1 / 2 : ℝ) * (degIn G S v : ℝ) ^ 2 - 6 * (η + c + δ / (2 * c)) * (S.card : ℝ) ^ 2 ≤
        (ordEdges G (S.filter (G.Adj v)) : ℝ) ∧
      ∑ u ∈ S, ((degIn G S u : ℝ) - (ordEdges G S : ℝ) / (S.card : ℝ)) ^ 2 ≤
        (η + c + δ / (2 * c)) * (S.card : ℝ) ^ 3 := by
  let M : ℝ := (S.card : ℝ)
  let E : ℝ := (ordEdges G S : ℝ)
  let T : ℝ := (ordTri G S : ℝ)
  let K4 : ℝ := (ordK4 G S : ℝ)
  let β : ℝ := c + δ / (2 * c)
  let ρ : ℝ := η + β
  have h1ρ : 4 * ρ ≤ t ^ 2 := by simpa only [ρ, β, add_assoc] using h1
  have h2ρ : ρ ≤ t := by simpa only [ρ, β, add_assoc] using h2
  have hβ0 : 0 < β := by positivity
  have hρ0 : 0 < ρ := by positivity
  have hM_pos : 0 < M := hS
  have h2sq := two_sum_degIn_sq_le G S
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun v => (degIn G S v : ℝ))
  have hsum : (∑ v ∈ S, (degIn G S v : ℝ)) = E := by
    dsimp only [E]; rw [ordEdges]; push_cast; rfl
  rw [hsum] at hcs
  let g : V → ℝ := fun v =>
    (1 / 2 : ℝ) * (degIn G S v : ℝ) ^ 2 + c * M ^ 2 +
      (ordTri G (S.filter (G.Adj v)) : ℝ) / (2 * c * M) -
      (ordEdges G (S.filter (G.Adj v)) : ℝ)
  have hg_nonneg : ∀ v ∈ S, 0 ≤ g v := by
    intro v _
    have hcard : ((S.filter (G.Adj v)).card : ℝ) ≤ M := by
      dsimp only [M]; exact_mod_cast Finset.card_filter_le _ _
    have htk3 := turan_K3_sparse G (S.filter (G.Adj v)) hM_pos hcard hc
    change (ordEdges G (S.filter (G.Adj v)) : ℝ) ≤
      (1 / 2 : ℝ) * (degIn G S v : ℝ) ^ 2 + c * M ^ 2 +
        (ordTri G (S.filter (G.Adj v)) : ℝ) / (2 * c * M) at htk3
    dsimp only [g]; linarith only [htk3]
  have hT_sum_g : T + ∑ v ∈ S, g v ≤ (1 / 2 : ℝ) * (∑ v ∈ S, (degIn G S v : ℝ) ^ 2) + β * M ^ 3 := by
    have hT_eq : T = ∑ v ∈ S, (ordEdges G (S.filter (G.Adj v)) : ℝ) := by
      dsimp only [T]; rw [ordTri]; push_cast; rfl
    have hK4_eq : K4 = ∑ v ∈ S, (ordTri G (S.filter (G.Adj v)) : ℝ) := by
      dsimp only [K4]; rw [ordK4]; push_cast; rfl
    have hsum_eq : T + ∑ v ∈ S, g v =
        (1 / 2 : ℝ) * (∑ v ∈ S, (degIn G S v : ℝ) ^ 2) + c * M ^ 3 + K4 / (2 * c * M) := by
      rw [hT_eq, ← Finset.sum_add_distrib]
      have hterm : ∑ v ∈ S, ((ordEdges G (S.filter (G.Adj v)) : ℝ) + g v) =
          ∑ v ∈ S, ((1 / 2 : ℝ) * (degIn G S v : ℝ) ^ 2 + c * M ^ 2 +
            (ordTri G (S.filter (G.Adj v)) : ℝ) / (2 * c * M)) := by
        refine Finset.sum_congr rfl fun v _ => by dsimp only [g]; ring
      rw [hterm]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
      rw [← hK4_eq]
      have hM_eq : (S.card : ℝ) = M := rfl
      rw [hM_eq]
      ring
    rw [hsum_eq]
    have hK4_div : K4 / (2 * c * M) ≤ (δ / (2 * c)) * M ^ 3 := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * c * M)]
      have heq : (δ / (2 * c)) * M ^ 3 * (2 * c * M) = δ * M ^ 4 := by
        have : c ≠ 0 := hc.ne'
        field_simp
      linarith only [hK4_hi, heq]
    have heq2 : c * M ^ 3 + (δ / (2 * c)) * M ^ 3 = β * M ^ 3 := by
      dsimp only [β]; ring
    linarith only [hK4_div, heq2]
  have hT_hi : T ≤ (1 / 2 : ℝ) * (∑ v ∈ S, (degIn G S v : ℝ) ^ 2) + β * M ^ 3 := by
    have hg_sum0 : 0 ≤ ∑ v ∈ S, g v := Finset.sum_nonneg hg_nonneg
    linarith only [hT_sum_g, hg_sum0]
  have h32sq : (3 / 2 : ℝ) * ∑ v ∈ S, (degIn G S v : ℝ) ^ 2 ≤ E * M + β * M ^ 3 := by
    linarith only [h2sq, hT_hi]
  have hE_hi : E ≤ (2 / 3 + β) * M ^ 2 := by
    by_contra hgt
    push Not at hgt
    have hE_gt : (2 / 3 : ℝ) * M ^ 2 < E := by nlinarith only [hgt, hβ0, hM_pos]
    have hgap : (3 / 2 : ℝ) * β * M ^ 2 < (3 / 2 : ℝ) * E - M ^ 2 := by linarith only [hgt]
    have hmul : (3 / 2 : ℝ) * E ^ 2 ≤ E * M ^ 2 + β * M ^ 4 := by
      have h1' : (3 / 2 : ℝ) * E ^ 2 ≤ (3 / 2 : ℝ) * (M * ∑ v ∈ S, (degIn G S v : ℝ) ^ 2) := by
        nlinarith only [hcs]
      have h2' : M * ((3 / 2 : ℝ) * ∑ v ∈ S, (degIn G S v : ℝ) ^ 2) ≤ M * (E * M + β * M ^ 3) :=
        mul_le_mul_of_nonneg_left h32sq hM_pos.le
      linarith only [h1', h2', show M * (E * M + β * M ^ 3) = E * M ^ 2 + β * M ^ 4 by ring]
    have hdiff : β * M ^ 4 < E * ((3 / 2 : ℝ) * E - M ^ 2) := by
      have hpos : 0 < (3 / 2 : ℝ) * β * M ^ 2 := by positivity
      have : ((2 / 3 : ℝ) * M ^ 2) * ((3 / 2 : ℝ) * β * M ^ 2) < E * ((3 / 2 : ℝ) * E - M ^ 2) := by
        nlinarith only [hE_gt, hgap, hpos]
      linarith only [this]
    linarith only [hmul, hdiff]
  let dbar : ℝ := E / M
  have hE0 : 0 ≤ E := Nat.cast_nonneg _
  have hEM : E ≤ M ^ 2 := by
    have : β ≤ 1 / 100 := by linarith only [h2ρ, ht1, hη, show ρ = η + β by rfl]
    nlinarith only [hE_hi, this, hM_pos]
  have hgap_dbar : (2 / 3 : ℝ) * M - E / M ≤ η * M := by
    have h1' : (2 / 3 - η) * M ≤ E / M := by
      rw [le_div_iff₀ hM_pos]; nlinarith only [hE_lo]
    linarith only [h1']
  have hprod_dbar : E * ((2 / 3 : ℝ) * M - E / M) ≤ η * M ^ 3 := by
    by_cases hp : 0 ≤ (2 / 3 : ℝ) * M - E / M
    · calc E * ((2 / 3 : ℝ) * M - E / M) ≤ M ^ 2 * (η * M) :=
          mul_le_mul hEM hgap_dbar hp (by positivity)
        _ = η * M ^ 3 := by ring
    · push Not at hp
      have : E * ((2 / 3 : ℝ) * M - E / M) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hE0 hp.le
      have : 0 ≤ η * M ^ 3 := by positivity
      linarith only [‹E * ((2 / 3 : ℝ) * M - E / M) ≤ 0›, this]
  have hvar : ∑ v ∈ S, ((degIn G S v : ℝ) - dbar) ^ 2 ≤ ρ * M ^ 3 := by
    have hexp : ∑ v ∈ S, ((degIn G S v : ℝ) - dbar) ^ 2 =
        (∑ v ∈ S, (degIn G S v : ℝ) ^ 2) - E ^ 2 / M := by
      have h0 : ∑ v ∈ S, ((degIn G S v : ℝ) - dbar) ^ 2 =
          (∑ v ∈ S, (degIn G S v : ℝ) ^ 2) - 2 * dbar * (∑ v ∈ S, (degIn G S v : ℝ)) +
            (S.card : ℝ) * dbar ^ 2 := by
        calc ∑ v ∈ S, ((degIn G S v : ℝ) - dbar) ^ 2
            = ∑ v ∈ S, ((degIn G S v : ℝ) ^ 2 - 2 * dbar * (degIn G S v : ℝ) + dbar ^ 2) :=
              Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ v ∈ S, ((degIn G S v : ℝ) ^ 2 - 2 * dbar * (degIn G S v : ℝ)) +
                ∑ _v ∈ S, dbar ^ 2 := Finset.sum_add_distrib
          _ = (∑ v ∈ S, (degIn G S v : ℝ) ^ 2) - (∑ v ∈ S, 2 * dbar * (degIn G S v : ℝ)) +
                (S.card : ℝ) * dbar ^ 2 := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          _ = (∑ v ∈ S, (degIn G S v : ℝ) ^ 2) - 2 * dbar * (∑ v ∈ S, (degIn G S v : ℝ)) +
                (S.card : ℝ) * dbar ^ 2 := by
              rw [← Finset.mul_sum]
      rw [h0, hsum]
      have hMne : M ≠ 0 := hM_pos.ne'
      dsimp only [dbar]; field_simp; ring
    rw [hexp]
    have hsq_le : ∑ v ∈ S, (degIn G S v : ℝ) ^ 2 ≤ (2 / 3 : ℝ) * (E * M + β * M ^ 3) := by
      linarith only [h32sq]
    have hMne : M ≠ 0 := hM_pos.ne'
    have heq : (2 / 3 : ℝ) * (E * M + β * M ^ 3) - E ^ 2 / M =
        E * ((2 / 3 : ℝ) * M - E / M) + (2 / 3 : ℝ) * β * M ^ 3 := by
      field_simp; ring
    have hβpos : 0 ≤ β * M ^ 3 := by positivity
    have hρeq : η * M ^ 3 + β * M ^ 3 = ρ * M ^ 3 := by dsimp only [ρ]; ring
    linarith only [hsq_le, heq, hprod_dbar, hβpos, hρeq]
  have hg_sum_le : ∑ v ∈ S, g v ≤ (3 / 2 : ℝ) * ρ * M ^ 3 := by
    have h1' : ∑ v ∈ S, g v ≤ E * M - (3 / 2 : ℝ) * (∑ v ∈ S, (degIn G S v : ℝ) ^ 2) + β * M ^ 3 := by
      linarith only [hT_sum_g, h2sq]
    have h2' : E ^ 2 / M ≤ ∑ v ∈ S, (degIn G S v : ℝ) ^ 2 := by
      rw [div_le_iff₀ hM_pos]; linarith only [hcs]
    have hMne : M ≠ 0 := hM_pos.ne'
    have heq : E * M - (3 / 2 : ℝ) * (E ^ 2 / M) + β * M ^ 3 =
        (3 / 2 : ℝ) * (E * ((2 / 3 : ℝ) * M - E / M)) + β * M ^ 3 := by
      field_simp
    have hβpos : 0 ≤ β * M ^ 3 := by positivity
    have hρeq : (3 / 2 : ℝ) * η * M ^ 3 + (3 / 2 : ℝ) * β * M ^ 3 = (3 / 2 : ℝ) * ρ * M ^ 3 := by
      dsimp only [ρ]; ring
    linarith only [h1', h2', heq, hprod_dbar, hβpos, hρeq]
  let B1 := S.filter (fun v => 4 * δ * M ^ 3 < (ordTri G (S.filter (G.Adj v)) : ℝ))
  let B2 := S.filter (fun v => 4 * ρ * M ^ 2 < ((degIn G S v : ℝ) - dbar) ^ 2)
  let B3 := S.filter (fun v => 6 * ρ * M ^ 2 < g v)
  have hB1 : (B1.card : ℝ) < M / 4 := by
    by_cases he : B1.card = 0
    · rw [he, Nat.cast_zero]; positivity
    · have hsumB1 : (B1.card : ℝ) * (4 * δ * M ^ 3) <
          ∑ v ∈ B1, (ordTri G (S.filter (G.Adj v)) : ℝ) := by
        calc (B1.card : ℝ) * (4 * δ * M ^ 3)
            = ∑ _v ∈ B1, (4 * δ * M ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ v ∈ B1, (ordTri G (S.filter (G.Adj v)) : ℝ) := by
              refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (Nat.pos_of_ne_zero he)) ?_
              intro v hv; exact (Finset.mem_filter.mp hv).2
      have hle_K4 : ∑ v ∈ B1, (ordTri G (S.filter (G.Adj v)) : ℝ) ≤ K4 := by
        have hK4eq : ∑ v ∈ S, (ordTri G (S.filter (G.Adj v)) : ℝ) = K4 := by
          dsimp only [K4]; rw [ordK4]; push_cast; rfl
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun v => (ordTri G (S.filter (G.Adj v)) : ℝ))
          (Finset.filter_subset _ S : B1 ⊆ S) fun _ _ _ => Nat.cast_nonneg _
        linarith only [this, hK4eq]
      have hlt : (B1.card : ℝ) * (4 * δ * M ^ 3) < δ * M ^ 4 := by linarith only [hsumB1, hle_K4, hK4_hi]
      have hden : 0 < 4 * δ * M ^ 3 := by positivity
      nlinarith only [hlt, hden]
  have hB2 : (B2.card : ℝ) < M / 4 := by
    by_cases he : B2.card = 0
    · rw [he, Nat.cast_zero]; positivity
    · have hsumB2 : (B2.card : ℝ) * (4 * ρ * M ^ 2) <
          ∑ v ∈ B2, ((degIn G S v : ℝ) - dbar) ^ 2 := by
        calc (B2.card : ℝ) * (4 * ρ * M ^ 2)
            = ∑ _v ∈ B2, (4 * ρ * M ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ v ∈ B2, ((degIn G S v : ℝ) - dbar) ^ 2 := by
              refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (Nat.pos_of_ne_zero he)) ?_
              intro v hv; exact (Finset.mem_filter.mp hv).2
      have hle_V : ∑ v ∈ B2, ((degIn G S v : ℝ) - dbar) ^ 2 ≤ ρ * M ^ 3 :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
          fun u _ _ => sq_nonneg ((degIn G S u : ℝ) - dbar)) hvar
      have hlt : (B2.card : ℝ) * (4 * ρ * M ^ 2) < ρ * M ^ 3 := by linarith only [hsumB2, hle_V]
      have hden : 0 < 4 * ρ * M ^ 2 := by positivity
      nlinarith only [hlt, hden]
  have hB3 : (B3.card : ℝ) < M / 4 := by
    by_cases he : B3.card = 0
    · rw [he, Nat.cast_zero]; positivity
    · have hsumB3 : (B3.card : ℝ) * (6 * ρ * M ^ 2) < ∑ v ∈ B3, g v := by
        calc (B3.card : ℝ) * (6 * ρ * M ^ 2)
            = ∑ _v ∈ B3, (6 * ρ * M ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ v ∈ B3, g v := by
              refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (Nat.pos_of_ne_zero he)) ?_
              intro v hv; exact (Finset.mem_filter.mp hv).2
      have hle_g : ∑ v ∈ B3, g v ≤ (3 / 2 : ℝ) * ρ * M ^ 3 :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun v hv _ => hg_nonneg v hv) hg_sum_le
      have hlt : (B3.card : ℝ) * (6 * ρ * M ^ 2) < (3 / 2 : ℝ) * ρ * M ^ 3 := by linarith only [hsumB3, hle_g]
      have hden : 0 < 6 * ρ * M ^ 2 := by positivity
      nlinarith only [hlt, hden]
  have hSdiff : (S \ (B1 ∪ B2 ∪ B3)).Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have hle0 : S.card ≤ (B1 ∪ B2 ∪ B3).card := by
      have : (S \ (B1 ∪ B2 ∪ B3)).card = 0 := by omega
      rw [Finset.card_sdiff] at this
      have hsub : B1 ∪ B2 ∪ B3 ⊆ S := Finset.union_subset
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.filter_subset _ _)
      rw [Finset.inter_eq_left.mpr hsub] at this
      omega
    have hle_real : M ≤ (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) := by
      have h12 : (B1 ∪ B2 ∪ B3).card ≤ B1.card + B2.card + B3.card :=
        le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      dsimp only [M]; exact_mod_cast le_trans hle0 h12
    linarith only [hle_real, hB1, hB2, hB3, hM_pos]
  obtain ⟨v, hv⟩ := hSdiff
  rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union] at hv
  have hvS : v ∈ S := hv.1
  have hv1 : (ordTri G (S.filter (G.Adj v)) : ℝ) ≤ 4 * δ * M ^ 3 := by
    by_contra hgt; exact hv.2 (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hvS, not_le.mp hgt⟩)))
  have hv2 : ((degIn G S v : ℝ) - dbar) ^ 2 ≤ 4 * ρ * M ^ 2 := by
    by_contra hgt; exact hv.2 (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hvS, not_le.mp hgt⟩)))
  have hv3 : g v ≤ 6 * ρ * M ^ 2 := by
    by_contra hgt; exact hv.2 (Or.inr (Finset.mem_filter.mpr ⟨hvS, not_le.mp hgt⟩))
  let W := S.filter (G.Adj v)
  let V0 := S \ W
  have hW_card : (W.card : ℝ) = (degIn G S v : ℝ) := rfl
  have hdv_abs : |(degIn G S v : ℝ) - dbar| ≤ t * M := by
    have hsq : |(degIn G S v : ℝ) - dbar| ^ 2 ≤ (t * M) ^ 2 := by
      rw [sq_abs]
      nlinarith only [hv2, h1ρ, hM_pos]
    have : 0 ≤ t * M := by positivity
    nlinarith only [hsq, this, abs_nonneg ((degIn G S v : ℝ) - dbar)]
  have hdbar_abs : |dbar - (2 / 3 : ℝ) * M| ≤ ρ * M := by
    rw [abs_le]
    have hlo : (2 / 3 - η) * M ≤ dbar := by
      dsimp only [dbar]; rw [le_div_iff₀ hM_pos]; nlinarith only [hE_lo]
    have hhi : dbar ≤ (2 / 3 + β) * M := by
      dsimp only [dbar]; rw [div_le_iff₀ hM_pos]; nlinarith only [hE_hi]
    constructor <;> nlinarith only [hlo, hhi, hη, hβ0, hM_pos, show ρ = η + β by rfl]
  have hdv23 : |(degIn G S v : ℝ) - (2 / 3 : ℝ) * M| ≤ 2 * t * M := by
    have htri := abs_add_le ((degIn G S v : ℝ) - dbar) (dbar - (2 / 3 : ℝ) * M)
    have heq : (degIn G S v : ℝ) - (2 / 3 : ℝ) * M =
        ((degIn G S v : ℝ) - dbar) + (dbar - (2 / 3 : ℝ) * M) := by ring
    rw [heq]
    have hρtM : ρ * M ≤ t * M := mul_le_mul_of_nonneg_right h2ρ hM_pos.le
    linarith only [htri, hdv_abs, hdbar_abs, hρtM]
  have hfrom_g : (1 / 2 : ℝ) * (degIn G S v : ℝ) ^ 2 - 6 * ρ * M ^ 2 ≤ (ordEdges G W : ℝ) := by
    have htri0 : 0 ≤ (ordTri G W : ℝ) / (2 * c * M) := by positivity
    have hc0 : 0 ≤ c * M ^ 2 := by positivity
    dsimp only [g] at hv3
    linarith only [hv3, htri0, hc0]
  refine ⟨v, hvS, hv1, hdv23, ?_, ?_, ?_⟩
  · simpa only [ρ, β, add_assoc, dbar, M] using hdbar_abs
  · simpa only [ρ, β, add_assoc, M] using hfrom_g
  · simpa only [ρ, β, add_assoc, dbar, M] using hvar

lemma stability_3 {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {η δ c t : ℝ} (hS : 0 < (S.card : ℝ)) (hη : 0 < η) (hδ : 0 < δ)
    (hc : 0 < c) (ht : 0 < t) (ht1 : t ≤ 1 / 100)
    (h1 : 4 * (η + c + δ / (2 * c)) ≤ t ^ 2)
    (h2 : η + c + δ / (2 * c) ≤ t)
    (h3 : δ ≤ η + c + δ / (2 * c))
    (hE_lo : (2 / 3 - η) * (S.card : ℝ) ^ 2 ≤ (ordEdges G S : ℝ))
    (hK4_hi : (ordK4 G S : ℝ) ≤ δ * (S.card : ℝ) ^ 4) :
    ∃ V0 V1 V2 : Finset V, Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V1 V2 ∧
      V0 ∪ V1 ∪ V2 = S ∧
      (ordEdges G V0 : ℝ) + (ordEdges G V1 : ℝ) + (ordEdges G V2 : ℝ) ≤ 122 * t * (S.card : ℝ) ^ 2 := by
  let M : ℝ := (S.card : ℝ)
  let β : ℝ := c + δ / (2 * c)
  let ρ : ℝ := η + β
  have h1ρ : 4 * ρ ≤ t ^ 2 := by simpa only [ρ, β, add_assoc] using h1
  have h2ρ : ρ ≤ t := by simpa only [ρ, β, add_assoc] using h2
  have h3ρ : δ ≤ ρ := by simpa only [ρ, β, add_assoc] using h3
  have hρ0 : 0 < ρ := by positivity
  have hM_pos : 0 < M := hS
  obtain ⟨v, _, hv1, hdv23, hdbar_abs, hfrom_g, hvar⟩ :=
    stability_3_pick G S hS hη hδ hc ht ht1 h1 h2 hE_lo hK4_hi
  replace hdbar_abs : |(ordEdges G S : ℝ) / M - (2 / 3 : ℝ) * M| ≤ ρ * M := by
    simpa only [ρ, β, add_assoc, M] using hdbar_abs
  replace hfrom_g : (1 / 2 : ℝ) * (degIn G S v : ℝ) ^ 2 - 6 * ρ * M ^ 2 ≤
      (ordEdges G (S.filter (G.Adj v)) : ℝ) := by
    simpa only [ρ, β, add_assoc, M] using hfrom_g
  replace hvar : ∑ u ∈ S, ((degIn G S u : ℝ) - (ordEdges G S : ℝ) / M) ^ 2 ≤ ρ * M ^ 3 := by
    simpa only [ρ, β, add_assoc, M] using hvar
  let dbar : ℝ := (ordEdges G S : ℝ) / M
  let W := S.filter (G.Adj v)
  let V0 := S \ W
  have hW_card : (W.card : ℝ) = (degIn G S v : ℝ) := rfl
  have hW_ge : (1 / 2 : ℝ) * M ≤ (W.card : ℝ) := by
    rw [hW_card]
    have hlo := (abs_le.mp hdv23).1
    nlinarith only [hlo, ht1, hM_pos]
  have hW_pos : 0 < (W.card : ℝ) := by linarith only [hW_ge, hM_pos]
  have hW_edges_lo : (1 / 2 - 24 * ρ) * (W.card : ℝ) ^ 2 ≤ (ordEdges G W : ℝ) := by
    have hM2_le : M ^ 2 ≤ 4 * (W.card : ℝ) ^ 2 := by nlinarith only [hW_ge, hM_pos]
    rw [← hW_card] at hfrom_g
    nlinarith only [hfrom_g, hM2_le, hρ0]
  have hW_tri_hi : (ordTri G W : ℝ) ≤ 32 * δ * (W.card : ℝ) ^ 3 := by
    have hM3_le : M ^ 3 ≤ 8 * (W.card : ℝ) ^ 3 := by
      have : M ≤ 2 * (W.card : ℝ) := by linarith only [hW_ge]
      have h1' : M ^ 2 ≤ 4 * (W.card : ℝ) ^ 2 := by nlinarith only [this, hM_pos, hW_pos]
      nlinarith only [this, h1', hM_pos, hW_pos]
    calc (ordTri G W : ℝ) ≤ 4 * δ * M ^ 3 := hv1
      _ ≤ 4 * δ * (8 * (W.card : ℝ) ^ 3) := by nlinarith only [hM3_le, hδ]
      _ = 32 * δ * (W.card : ℝ) ^ 3 := by ring
  have hstab2 := stability_2 G W (η := 24 * ρ) (δ := 32 * δ) (t := 10 * t)
    hW_pos (by positivity) (by positivity) (by positivity) (by linarith only [ht1])
    (by
      have h3' : 3 * (24 * ρ + 32 * δ) ≤ 168 * ρ := by linarith only [h3ρ]
      have h4' : 400 * ρ ≤ (10 * t) ^ 2 := by nlinarith only [h1ρ]
      linarith only [h3', h4', hρ0])
    (by
      have h1' : 24 * ρ + 32 * δ ≤ 56 * ρ := by linarith only [h3ρ]
      have h2' : 56 * ρ ≤ 14 * t ^ 2 := by linarith only [h1ρ]
      have h3' : 14 * t ^ 2 ≤ 10 * t := by nlinarith only [ht, ht1]
      linarith only [h1', h2', h3'])
    hW_edges_lo hW_tri_hi
  obtain ⟨V1, V2, h12, h12u, hE12⟩ := hstab2
  have hV01 : Disjoint V0 V1 := Disjoint.mono_right (h12u ▸ Finset.subset_union_left) disjoint_sdiff_self_left
  have hV02 : Disjoint V0 V2 := Disjoint.mono_right (h12u ▸ Finset.subset_union_right) disjoint_sdiff_self_left
  have hV012 : V0 ∪ V1 ∪ V2 = S := by
    rw [Finset.union_assoc, h12u]
    exact Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
  refine ⟨V0, V1, V2, hV01, hV02, h12, hV012, ?_⟩
  have hEV0 : (ordEdges G V0 : ℝ) ≤ 12 * t * M ^ 2 := by
    have hsdiff := ordEdges_sdiff_eq G (Finset.filter_subset (G.Adj v) S)
    have hEW : (ordEdges G W : ℝ) ≤ (1 / 2 : ℝ) * (degIn G S v : ℝ) ^ 2 + 4 * β * M ^ 2 := by
      have hW_le_M0 : (W.card : ℝ) ≤ M := by dsimp only [M]; exact_mod_cast Finset.card_filter_le _ _
      have htk3 := turan_K3_sparse G W hM_pos hW_le_M0 hc
      have htri_div : (ordTri G W : ℝ) / (2 * c * M) ≤ (4 * δ / (2 * c)) * M ^ 2 := by
        have hden : 0 < 2 * c * M := mul_pos (mul_pos two_pos hc) hM_pos
        rw [div_le_iff₀ hden]
        have heq : (4 * δ / (2 * c)) * M ^ 2 * (2 * c * M) = 4 * δ * M ^ 3 := by
          have hcne : c ≠ 0 := hc.ne'
          have hMne : M ≠ 0 := hM_pos.ne'
          field_simp
        linarith only [hv1, heq]
      have hW_eq : (W.card : ℝ) = (degIn G S v : ℝ) := rfl
      rw [hW_eq] at htk3
      have hβ_le : c * M ^ 2 + (4 * δ / (2 * c)) * M ^ 2 ≤ 4 * β * M ^ 2 := by
        have hc0 : 0 ≤ c := hc.le
        have hdc0 : 0 ≤ δ / (2 * c) := by positivity
        have : c + 4 * δ / (2 * c) ≤ 4 * β := by
          rw [mul_div_assoc]; dsimp only [β]; linarith only [hc0, hdc0]
        nlinarith only [this, hM_pos]
      linarith only [htk3, htri_div, hβ_le]
    have hdiff_sum : (∑ u ∈ V0, (degIn G S u : ℝ)) - (∑ u ∈ W, (degIn G S u : ℝ)) ≤
        t * M ^ 2 + (M - 2 * (degIn G S v : ℝ)) * dbar :=
      sdiff_deg_sum_bound G S v hM_pos ht h1ρ hvar
    have hpoly : (1 / 2 : ℝ) * (degIn G S v : ℝ) ^ 2 + (M - 2 * (degIn G S v : ℝ)) * dbar ≤
        3 * t * M ^ 2 :=
      poly_dev_bound hM_pos (by norm_num) (by norm_num : (1 : ℝ) ≤ 2) (by norm_num) (by norm_num)
        (Nat.cast_nonneg _) (by dsimp only [M]; exact_mod_cast degIn_le_card G S v)
        hdv23 hdbar_abs h2ρ
    have h4β : 4 * β ≤ 4 * t := by
      have : β ≤ t := by linarith only [h2ρ, hη, show ρ = η + β by rfl]
      linarith only [this]
    have h4βM : 4 * β * M ^ 2 ≤ 4 * t * M ^ 2 := by nlinarith only [h4β, hM_pos]
    linarith only [hsdiff, hEW, hdiff_sum, hpoly, h4βM]
  have hW_le_M : (W.card : ℝ) ^ 2 ≤ M ^ 2 := by
    have h1' : (W.card : ℝ) ≤ M := by dsimp only [M]; exact_mod_cast Finset.card_filter_le _ _
    nlinarith only [h1', hW_pos, hM_pos]
  have h12_M : (ordEdges G V1 : ℝ) + (ordEdges G V2 : ℝ) ≤ 110 * t * M ^ 2 := by
    have : 11 * (10 * t) * (W.card : ℝ) ^ 2 ≤ 110 * t * M ^ 2 := by
      nlinarith only [hW_le_M, ht]
    linarith only [hE12, this]
  linarith only [hEV0, h12_M]

private lemma stability_4_pick {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {η δ c1 c2 t : ℝ} (hS : 0 < (S.card : ℝ)) (hη : 0 < η) (hδ : 0 < δ)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (ht : 0 < t) (ht1 : t ≤ 1 / 1600)
    (h1 : 4 * (η + c2 + c1 / c2 + δ / (3 * c1 * c2)) ≤ t ^ 2)
    (h2 : η + c2 + c1 / c2 + δ / (3 * c1 * c2) ≤ t)
    (hE_lo : (3 / 4 - η) * (S.card : ℝ) ^ 2 ≤ (ordEdges G S : ℝ))
    (hK5_hi : (ordK5 G S : ℝ) ≤ δ * (S.card : ℝ) ^ 5) :
    ∃ v ∈ S,
      (ordK4 G (S.filter (G.Adj v)) : ℝ) ≤ 4 * δ * (S.card : ℝ) ^ 4 ∧
      |(degIn G S v : ℝ) - (3 / 4 : ℝ) * (S.card : ℝ)| ≤ 2 * t * (S.card : ℝ) ∧
      |(ordEdges G S : ℝ) / (S.card : ℝ) - (3 / 4 : ℝ) * (S.card : ℝ)| ≤
        (η + c2 + c1 / c2 + δ / (3 * c1 * c2)) * (S.card : ℝ) ∧
      (2 / 3 : ℝ) * (degIn G S v : ℝ) ^ 2 -
        6 * (η + c2 + c1 / c2 + δ / (3 * c1 * c2)) * (S.card : ℝ) ^ 2 ≤
        (ordEdges G (S.filter (G.Adj v)) : ℝ) ∧
      ∑ u ∈ S, ((degIn G S u : ℝ) - (ordEdges G S : ℝ) / (S.card : ℝ)) ^ 2 ≤
        (η + c2 + c1 / c2 + δ / (3 * c1 * c2)) * (S.card : ℝ) ^ 3 := by
  let M : ℝ := (S.card : ℝ)
  let E : ℝ := (ordEdges G S : ℝ)
  let T : ℝ := (ordTri G S : ℝ)
  let K4 : ℝ := (ordK4 G S : ℝ)
  let K5 : ℝ := (ordK5 G S : ℝ)
  let β : ℝ := c2 + c1 / c2 + δ / (3 * c1 * c2)
  let ρ : ℝ := η + β
  have h1ρ : 4 * ρ ≤ t ^ 2 := by simpa only [ρ, β, add_assoc] using h1
  have h2ρ : ρ ≤ t := by simpa only [ρ, β, add_assoc] using h2
  have hβ0 : 0 < β := by positivity
  have hρ0 : 0 < ρ := by positivity
  have hM_pos : 0 < M := hS
  have h2sq := two_sum_degIn_sq_le G S
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun v => (degIn G S v : ℝ))
  have hsum : (∑ v ∈ S, (degIn G S v : ℝ)) = E := by
    dsimp only [E]; rw [ordEdges]; push_cast; rfl
  rw [hsum] at hcs
  let g : V → ℝ := fun v =>
    (2 / 3 : ℝ) * (degIn G S v : ℝ) ^ 2 + (c2 + c1 / c2) * M ^ 2 +
      (ordK4 G (S.filter (G.Adj v)) : ℝ) / (3 * c1 * c2 * M ^ 2) -
      (ordEdges G (S.filter (G.Adj v)) : ℝ)
  have hg_nonneg : ∀ v ∈ S, 0 ≤ g v := by
    intro v _
    have hcard : ((S.filter (G.Adj v)).card : ℝ) ≤ M := by
      dsimp only [M]; exact_mod_cast Finset.card_filter_le _ _
    have htk4 := turan_K4_sparse G (S.filter (G.Adj v)) hM_pos hcard hc1 hc2
    change (ordEdges G (S.filter (G.Adj v)) : ℝ) ≤
      (2 / 3 : ℝ) * (degIn G S v : ℝ) ^ 2 + (c2 + c1 / c2) * M ^ 2 +
        (ordK4 G (S.filter (G.Adj v)) : ℝ) / (3 * c1 * c2 * M ^ 2) at htk4
    dsimp only [g]; linarith only [htk4]
  have hT_sum_g : T + ∑ v ∈ S, g v ≤ (2 / 3 : ℝ) * (∑ v ∈ S, (degIn G S v : ℝ) ^ 2) + β * M ^ 3 := by
    have hT_eq : T = ∑ v ∈ S, (ordEdges G (S.filter (G.Adj v)) : ℝ) := by
      dsimp only [T]; rw [ordTri]; push_cast; rfl
    have hK5_eq : K5 = ∑ v ∈ S, (ordK4 G (S.filter (G.Adj v)) : ℝ) := by
      dsimp only [K5]; rw [ordK5]; push_cast; rfl
    have hsum_eq : T + ∑ v ∈ S, g v =
        (2 / 3 : ℝ) * (∑ v ∈ S, (degIn G S v : ℝ) ^ 2) + (c2 + c1 / c2) * M ^ 3 +
          K5 / (3 * c1 * c2 * M ^ 2) := by
      rw [hT_eq, ← Finset.sum_add_distrib]
      have hterm : ∑ v ∈ S, ((ordEdges G (S.filter (G.Adj v)) : ℝ) + g v) =
          ∑ v ∈ S, ((2 / 3 : ℝ) * (degIn G S v : ℝ) ^ 2 + (c2 + c1 / c2) * M ^ 2 +
            (ordK4 G (S.filter (G.Adj v)) : ℝ) / (3 * c1 * c2 * M ^ 2)) := by
        refine Finset.sum_congr rfl fun v _ => by dsimp only [g]; ring
      rw [hterm]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
      rw [← hK5_eq]
      have hM_eq : (S.card : ℝ) = M := rfl
      rw [hM_eq]
      ring
    rw [hsum_eq]
    have hK5_div : K5 / (3 * c1 * c2 * M ^ 2) ≤ (δ / (3 * c1 * c2)) * M ^ 3 := by
      rw [div_le_iff₀ (by positivity : 0 < 3 * c1 * c2 * M ^ 2)]
      have heq : (δ / (3 * c1 * c2)) * M ^ 3 * (3 * c1 * c2 * M ^ 2) = δ * M ^ 5 := by
        have : c1 ≠ 0 := hc1.ne'; have : c2 ≠ 0 := hc2.ne'
        field_simp
      linarith only [hK5_hi, heq]
    have heq2 : (c2 + c1 / c2) * M ^ 3 + (δ / (3 * c1 * c2)) * M ^ 3 = β * M ^ 3 := by
      dsimp only [β]; ring
    linarith only [hK5_div, heq2]
  have hT_hi : T ≤ (2 / 3 : ℝ) * (∑ v ∈ S, (degIn G S v : ℝ) ^ 2) + β * M ^ 3 := by
    have hg_sum0 : 0 ≤ ∑ v ∈ S, g v := Finset.sum_nonneg hg_nonneg
    linarith only [hT_sum_g, hg_sum0]
  have h43sq : (4 / 3 : ℝ) * ∑ v ∈ S, (degIn G S v : ℝ) ^ 2 ≤ E * M + β * M ^ 3 := by
    linarith only [h2sq, hT_hi]
  have hE_hi : E ≤ (3 / 4 + β) * M ^ 2 := by
    by_contra hgt
    push Not at hgt
    have hE_gt : (3 / 4 : ℝ) * M ^ 2 < E := by nlinarith only [hgt, hβ0, hM_pos]
    have hgap : (4 / 3 : ℝ) * β * M ^ 2 < (4 / 3 : ℝ) * E - M ^ 2 := by linarith only [hgt]
    have hmul : (4 / 3 : ℝ) * E ^ 2 ≤ E * M ^ 2 + β * M ^ 4 := by
      have h1' : (4 / 3 : ℝ) * E ^ 2 ≤ (4 / 3 : ℝ) * (M * ∑ v ∈ S, (degIn G S v : ℝ) ^ 2) := by
        nlinarith only [hcs]
      have h2' : M * ((4 / 3 : ℝ) * ∑ v ∈ S, (degIn G S v : ℝ) ^ 2) ≤ M * (E * M + β * M ^ 3) :=
        mul_le_mul_of_nonneg_left h43sq hM_pos.le
      linarith only [h1', h2', show M * (E * M + β * M ^ 3) = E * M ^ 2 + β * M ^ 4 by ring]
    have hdiff : β * M ^ 4 < E * ((4 / 3 : ℝ) * E - M ^ 2) := by
      have hpos : 0 < (4 / 3 : ℝ) * β * M ^ 2 := by positivity
      have : ((3 / 4 : ℝ) * M ^ 2) * ((4 / 3 : ℝ) * β * M ^ 2) < E * ((4 / 3 : ℝ) * E - M ^ 2) := by
        nlinarith only [hE_gt, hgap, hpos]
      linarith only [this]
    linarith only [hmul, hdiff]
  let dbar : ℝ := E / M
  have hE0 : 0 ≤ E := Nat.cast_nonneg _
  have hEM : E ≤ M ^ 2 := by
    have : β ≤ 1 / 1600 := by linarith only [h2ρ, ht1, hη, show ρ = η + β by rfl]
    nlinarith only [hE_hi, this, hM_pos]
  have hgap_dbar : (3 / 4 : ℝ) * M - E / M ≤ η * M := by
    have h1' : (3 / 4 - η) * M ≤ E / M := by
      rw [le_div_iff₀ hM_pos]; nlinarith only [hE_lo]
    linarith only [h1']
  have hprod_dbar : E * ((3 / 4 : ℝ) * M - E / M) ≤ η * M ^ 3 := by
    by_cases hp : 0 ≤ (3 / 4 : ℝ) * M - E / M
    · calc E * ((3 / 4 : ℝ) * M - E / M) ≤ M ^ 2 * (η * M) :=
          mul_le_mul hEM hgap_dbar hp (by positivity)
        _ = η * M ^ 3 := by ring
    · push Not at hp
      have : E * ((3 / 4 : ℝ) * M - E / M) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hE0 hp.le
      have : 0 ≤ η * M ^ 3 := by positivity
      linarith only [‹E * ((3 / 4 : ℝ) * M - E / M) ≤ 0›, this]
  have hvar : ∑ v ∈ S, ((degIn G S v : ℝ) - dbar) ^ 2 ≤ ρ * M ^ 3 := by
    have hexp : ∑ v ∈ S, ((degIn G S v : ℝ) - dbar) ^ 2 =
        (∑ v ∈ S, (degIn G S v : ℝ) ^ 2) - E ^ 2 / M := by
      have h0 : ∑ v ∈ S, ((degIn G S v : ℝ) - dbar) ^ 2 =
          (∑ v ∈ S, (degIn G S v : ℝ) ^ 2) - 2 * dbar * (∑ v ∈ S, (degIn G S v : ℝ)) +
            (S.card : ℝ) * dbar ^ 2 := by
        calc ∑ v ∈ S, ((degIn G S v : ℝ) - dbar) ^ 2
            = ∑ v ∈ S, ((degIn G S v : ℝ) ^ 2 - 2 * dbar * (degIn G S v : ℝ) + dbar ^ 2) :=
              Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ v ∈ S, ((degIn G S v : ℝ) ^ 2 - 2 * dbar * (degIn G S v : ℝ)) +
                ∑ _v ∈ S, dbar ^ 2 := Finset.sum_add_distrib
          _ = (∑ v ∈ S, (degIn G S v : ℝ) ^ 2) - (∑ v ∈ S, 2 * dbar * (degIn G S v : ℝ)) +
                (S.card : ℝ) * dbar ^ 2 := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          _ = (∑ v ∈ S, (degIn G S v : ℝ) ^ 2) - 2 * dbar * (∑ v ∈ S, (degIn G S v : ℝ)) +
                (S.card : ℝ) * dbar ^ 2 := by
              rw [← Finset.mul_sum]
      rw [h0, hsum]
      have hMne : M ≠ 0 := hM_pos.ne'
      dsimp only [dbar]; field_simp; ring
    rw [hexp]
    have hsq_le : ∑ v ∈ S, (degIn G S v : ℝ) ^ 2 ≤ (3 / 4 : ℝ) * (E * M + β * M ^ 3) := by
      linarith only [h43sq]
    have hMne : M ≠ 0 := hM_pos.ne'
    have heq : (3 / 4 : ℝ) * (E * M + β * M ^ 3) - E ^ 2 / M =
        E * ((3 / 4 : ℝ) * M - E / M) + (3 / 4 : ℝ) * β * M ^ 3 := by
      field_simp; ring
    have hβpos : 0 ≤ β * M ^ 3 := by positivity
    have hρeq : η * M ^ 3 + β * M ^ 3 = ρ * M ^ 3 := by dsimp only [ρ]; ring
    linarith only [hsq_le, heq, hprod_dbar, hβpos, hρeq]
  have hg_sum_le : ∑ v ∈ S, g v ≤ (4 / 3 : ℝ) * ρ * M ^ 3 := by
    have h1' : ∑ v ∈ S, g v ≤ E * M - (4 / 3 : ℝ) * (∑ v ∈ S, (degIn G S v : ℝ) ^ 2) + β * M ^ 3 := by
      linarith only [hT_sum_g, h2sq]
    have h2' : E ^ 2 / M ≤ ∑ v ∈ S, (degIn G S v : ℝ) ^ 2 := by
      rw [div_le_iff₀ hM_pos]; linarith only [hcs]
    have hMne : M ≠ 0 := hM_pos.ne'
    have heq : E * M - (4 / 3 : ℝ) * (E ^ 2 / M) + β * M ^ 3 =
        (4 / 3 : ℝ) * (E * ((3 / 4 : ℝ) * M - E / M)) + β * M ^ 3 := by
      field_simp
    have hβpos : 0 ≤ β * M ^ 3 := by positivity
    have hρeq : (4 / 3 : ℝ) * η * M ^ 3 + (4 / 3 : ℝ) * β * M ^ 3 = (4 / 3 : ℝ) * ρ * M ^ 3 := by
      dsimp only [ρ]; ring
    linarith only [h1', h2', heq, hprod_dbar, hβpos, hρeq]
  let B1 := S.filter (fun v => 4 * δ * M ^ 4 < (ordK4 G (S.filter (G.Adj v)) : ℝ))
  let B2 := S.filter (fun v => 4 * ρ * M ^ 2 < ((degIn G S v : ℝ) - dbar) ^ 2)
  let B3 := S.filter (fun v => 6 * ρ * M ^ 2 < g v)
  have hB1 : (B1.card : ℝ) < M / 4 := by
    by_cases he : B1.card = 0
    · rw [he, Nat.cast_zero]; positivity
    · have hsumB1 : (B1.card : ℝ) * (4 * δ * M ^ 4) <
          ∑ v ∈ B1, (ordK4 G (S.filter (G.Adj v)) : ℝ) := by
        calc (B1.card : ℝ) * (4 * δ * M ^ 4)
            = ∑ _v ∈ B1, (4 * δ * M ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ v ∈ B1, (ordK4 G (S.filter (G.Adj v)) : ℝ) := by
              refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (Nat.pos_of_ne_zero he)) ?_
              intro v hv; exact (Finset.mem_filter.mp hv).2
      have hle_K5 : ∑ v ∈ B1, (ordK4 G (S.filter (G.Adj v)) : ℝ) ≤ K5 := by
        have hK5eq : ∑ v ∈ S, (ordK4 G (S.filter (G.Adj v)) : ℝ) = K5 := by
          dsimp only [K5]; rw [ordK5]; push_cast; rfl
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun v => (ordK4 G (S.filter (G.Adj v)) : ℝ))
          (Finset.filter_subset _ S : B1 ⊆ S) fun _ _ _ => Nat.cast_nonneg _
        linarith only [this, hK5eq]
      have hlt : (B1.card : ℝ) * (4 * δ * M ^ 4) < δ * M ^ 5 := by linarith only [hsumB1, hle_K5, hK5_hi]
      have hden : 0 < 4 * δ * M ^ 4 := by positivity
      nlinarith only [hlt, hden]
  have hB2 : (B2.card : ℝ) < M / 4 := by
    by_cases he : B2.card = 0
    · rw [he, Nat.cast_zero]; positivity
    · have hsumB2 : (B2.card : ℝ) * (4 * ρ * M ^ 2) <
          ∑ v ∈ B2, ((degIn G S v : ℝ) - dbar) ^ 2 := by
        calc (B2.card : ℝ) * (4 * ρ * M ^ 2)
            = ∑ _v ∈ B2, (4 * ρ * M ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ v ∈ B2, ((degIn G S v : ℝ) - dbar) ^ 2 := by
              refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (Nat.pos_of_ne_zero he)) ?_
              intro v hv; exact (Finset.mem_filter.mp hv).2
      have hle_V : ∑ v ∈ B2, ((degIn G S v : ℝ) - dbar) ^ 2 ≤ ρ * M ^ 3 :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
          fun u _ _ => sq_nonneg ((degIn G S u : ℝ) - dbar)) hvar
      have hlt : (B2.card : ℝ) * (4 * ρ * M ^ 2) < ρ * M ^ 3 := by linarith only [hsumB2, hle_V]
      have hden : 0 < 4 * ρ * M ^ 2 := by positivity
      nlinarith only [hlt, hden]
  have hB3 : (B3.card : ℝ) < M / 4 := by
    by_cases he : B3.card = 0
    · rw [he, Nat.cast_zero]; positivity
    · have hsumB3 : (B3.card : ℝ) * (6 * ρ * M ^ 2) < ∑ v ∈ B3, g v := by
        calc (B3.card : ℝ) * (6 * ρ * M ^ 2)
            = ∑ _v ∈ B3, (6 * ρ * M ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ v ∈ B3, g v := by
              refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (Nat.pos_of_ne_zero he)) ?_
              intro v hv; exact (Finset.mem_filter.mp hv).2
      have hle_g : ∑ v ∈ B3, g v ≤ (4 / 3 : ℝ) * ρ * M ^ 3 :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun v hv _ => hg_nonneg v hv) hg_sum_le
      have hlt : (B3.card : ℝ) * (6 * ρ * M ^ 2) < (4 / 3 : ℝ) * ρ * M ^ 3 := by linarith only [hsumB3, hle_g]
      have hden : 0 < 6 * ρ * M ^ 2 := by positivity
      nlinarith only [hlt, hden]
  have hSdiff : (S \ (B1 ∪ B2 ∪ B3)).Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have hle0 : S.card ≤ (B1 ∪ B2 ∪ B3).card := by
      have : (S \ (B1 ∪ B2 ∪ B3)).card = 0 := by omega
      rw [Finset.card_sdiff] at this
      have hsub : B1 ∪ B2 ∪ B3 ⊆ S := Finset.union_subset
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.filter_subset _ _)
      rw [Finset.inter_eq_left.mpr hsub] at this
      omega
    have hle_real : M ≤ (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) := by
      have h12 : (B1 ∪ B2 ∪ B3).card ≤ B1.card + B2.card + B3.card :=
        le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      dsimp only [M]; exact_mod_cast le_trans hle0 h12
    linarith only [hle_real, hB1, hB2, hB3, hM_pos]
  obtain ⟨v, hv⟩ := hSdiff
  rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union] at hv
  have hvS : v ∈ S := hv.1
  have hv1 : (ordK4 G (S.filter (G.Adj v)) : ℝ) ≤ 4 * δ * M ^ 4 := by
    by_contra hgt; exact hv.2 (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hvS, not_le.mp hgt⟩)))
  have hv2 : ((degIn G S v : ℝ) - dbar) ^ 2 ≤ 4 * ρ * M ^ 2 := by
    by_contra hgt; exact hv.2 (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hvS, not_le.mp hgt⟩)))
  have hv3 : g v ≤ 6 * ρ * M ^ 2 := by
    by_contra hgt; exact hv.2 (Or.inr (Finset.mem_filter.mpr ⟨hvS, not_le.mp hgt⟩))
  let W := S.filter (G.Adj v)
  let V0 := S \ W
  have hW_card : (W.card : ℝ) = (degIn G S v : ℝ) := rfl
  have hdv_abs : |(degIn G S v : ℝ) - dbar| ≤ t * M := by
    have hsq : |(degIn G S v : ℝ) - dbar| ^ 2 ≤ (t * M) ^ 2 := by
      rw [sq_abs]
      nlinarith only [hv2, h1ρ, hM_pos]
    have : 0 ≤ t * M := by positivity
    nlinarith only [hsq, this, abs_nonneg ((degIn G S v : ℝ) - dbar)]
  have hdbar_abs : |dbar - (3 / 4 : ℝ) * M| ≤ ρ * M := by
    rw [abs_le]
    have hlo : (3 / 4 - η) * M ≤ dbar := by
      dsimp only [dbar]; rw [le_div_iff₀ hM_pos]; nlinarith only [hE_lo]
    have hhi : dbar ≤ (3 / 4 + β) * M := by
      dsimp only [dbar]; rw [div_le_iff₀ hM_pos]; nlinarith only [hE_hi]
    constructor <;> nlinarith only [hlo, hhi, hη, hβ0, hM_pos, show ρ = η + β by rfl]
  have hdv34 : |(degIn G S v : ℝ) - (3 / 4 : ℝ) * M| ≤ 2 * t * M := by
    have htri := abs_add_le ((degIn G S v : ℝ) - dbar) (dbar - (3 / 4 : ℝ) * M)
    have heq : (degIn G S v : ℝ) - (3 / 4 : ℝ) * M =
        ((degIn G S v : ℝ) - dbar) + (dbar - (3 / 4 : ℝ) * M) := by ring
    rw [heq]
    have hρtM : ρ * M ≤ t * M := mul_le_mul_of_nonneg_right h2ρ hM_pos.le
    linarith only [htri, hdv_abs, hdbar_abs, hρtM]
  have hfrom_g : (2 / 3 : ℝ) * (degIn G S v : ℝ) ^ 2 - 6 * ρ * M ^ 2 ≤ (ordEdges G W : ℝ) := by
    have hK40 : 0 ≤ (ordK4 G W : ℝ) / (3 * c1 * c2 * M ^ 2) := by positivity
    have hc0 : 0 ≤ (c2 + c1 / c2) * M ^ 2 := by positivity
    dsimp only [g] at hv3
    linarith only [hv3, hK40, hc0]
  refine ⟨v, hvS, hv1, hdv34, ?_, ?_, ?_⟩
  · simpa only [ρ, β, add_assoc, dbar, M] using hdbar_abs
  · simpa only [ρ, β, add_assoc, M] using hfrom_g
  · simpa only [ρ, β, add_assoc, dbar, M] using hvar

lemma stability_4 {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {η δ c1 c2 t : ℝ} (hS : 0 < (S.card : ℝ)) (hη : 0 < η) (hδ : 0 < δ)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (ht : 0 < t) (ht1 : t ≤ 1 / 1600)
    (h1 : 4 * (η + c2 + c1 / c2 + δ / (3 * c1 * c2)) ≤ t ^ 2)
    (h2 : η + c2 + c1 / c2 + δ / (3 * c1 * c2) ≤ t)
    (h3 : δ ≤ (η + c2 + c1 / c2 + δ / (3 * c1 * c2)) ^ 2)
    (hE_lo : (3 / 4 - η) * (S.card : ℝ) ^ 2 ≤ (ordEdges G S : ℝ))
    (hK5_hi : (ordK5 G S : ℝ) ≤ δ * (S.card : ℝ) ^ 5) :
    ∃ V0 V1 V2 V3 : Finset V,
      Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
      V0 ∪ V1 ∪ V2 ∪ V3 = S ∧
      (ordEdges G V0 : ℝ) + (ordEdges G V1 : ℝ) + (ordEdges G V2 : ℝ) + (ordEdges G V3 : ℝ) ≤
        2000 * t * (S.card : ℝ) ^ 2 := by
  let M : ℝ := (S.card : ℝ)
  let β : ℝ := c2 + c1 / c2 + δ / (3 * c1 * c2)
  let ρ : ℝ := η + β
  have h1ρ : 4 * ρ ≤ t ^ 2 := by simpa only [ρ, β, add_assoc] using h1
  have h2ρ : ρ ≤ t := by simpa only [ρ, β, add_assoc] using h2
  have h3ρ : δ ≤ ρ ^ 2 := by simpa only [ρ, β, add_assoc] using h3
  have hρ0 : 0 < ρ := by positivity
  have hM_pos : 0 < M := hS
  obtain ⟨v, _, hv1, hdv34, hdbar_abs, hfrom_g, hvar⟩ :=
    stability_4_pick G S hS hη hδ hc1 hc2 ht ht1 h1 h2 hE_lo hK5_hi
  replace hdbar_abs : |(ordEdges G S : ℝ) / M - (3 / 4 : ℝ) * M| ≤ ρ * M := by
    simpa only [ρ, β, add_assoc, M] using hdbar_abs
  replace hfrom_g : (2 / 3 : ℝ) * (degIn G S v : ℝ) ^ 2 - 6 * ρ * M ^ 2 ≤
      (ordEdges G (S.filter (G.Adj v)) : ℝ) := by
    simpa only [ρ, β, add_assoc, M] using hfrom_g
  replace hvar : ∑ u ∈ S, ((degIn G S u : ℝ) - (ordEdges G S : ℝ) / M) ^ 2 ≤ ρ * M ^ 3 := by
    simpa only [ρ, β, add_assoc, M] using hvar
  let dbar : ℝ := (ordEdges G S : ℝ) / M
  let W := S.filter (G.Adj v)
  let V0 := S \ W
  have hW_card : (W.card : ℝ) = (degIn G S v : ℝ) := rfl
  have hW_ge : (1 / 2 : ℝ) * M ≤ (W.card : ℝ) := by
    rw [hW_card]
    have hlo := (abs_le.mp hdv34).1
    nlinarith only [hlo, ht1, hM_pos]
  have hW_pos : 0 < (W.card : ℝ) := by linarith only [hW_ge, hM_pos]
  have hW_edges_lo : (2 / 3 - 24 * ρ) * (W.card : ℝ) ^ 2 ≤ (ordEdges G W : ℝ) := by
    have hM2_le : M ^ 2 ≤ 4 * (W.card : ℝ) ^ 2 := by nlinarith only [hW_ge, hM_pos]
    rw [← hW_card] at hfrom_g
    nlinarith only [hfrom_g, hM2_le, hρ0]
  have hW_K4_hi : (ordK4 G W : ℝ) ≤ 64 * δ * (W.card : ℝ) ^ 4 := by
    have hM_le : M ≤ 2 * (W.card : ℝ) := by linarith only [hW_ge]
    have hM4_le : M ^ 4 ≤ 16 * (W.card : ℝ) ^ 4 := by
      have h1' : M ^ 2 ≤ 4 * (W.card : ℝ) ^ 2 := by nlinarith only [hM_le, hM_pos, hW_pos]
      nlinarith only [h1', hM_pos, hW_pos]
    calc (ordK4 G W : ℝ) ≤ 4 * δ * M ^ 4 := hv1
      _ ≤ 4 * δ * (16 * (W.card : ℝ) ^ 4) := by nlinarith only [hM4_le, hδ]
      _ = 64 * δ * (W.card : ℝ) ^ 4 := by ring
  have hδ_div_ρ : (64 * δ) / (2 * ρ) ≤ 32 * ρ := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * ρ)]
    nlinarith only [h3ρ]
  have hstab3 := stability_3 G W (η := 24 * ρ) (δ := 64 * δ) (c := ρ) (t := 16 * t)
    hW_pos (mul_pos (by norm_num) hρ0) (mul_pos (by norm_num) hδ) hρ0 (mul_pos (by norm_num) ht)
    (by linarith only [ht1])
    (by
      have h1' : 24 * ρ + ρ + (64 * δ) / (2 * ρ) ≤ 57 * ρ := by linarith only [hδ_div_ρ]
      have h2' : 4 * (57 * ρ) ≤ 256 * ρ := by linarith only [hρ0]
      have h3' : 256 * ρ ≤ (16 * t) ^ 2 := by nlinarith only [h1ρ]
      linarith only [h1', h2', h3'])
    (by
      have h1' : 24 * ρ + ρ + (64 * δ) / (2 * ρ) ≤ 57 * ρ := by linarith only [hδ_div_ρ]
      have h2' : 57 * ρ ≤ 16 * t ^ 2 := by nlinarith only [h1ρ]
      have h3' : 16 * t ^ 2 ≤ 16 * t := by nlinarith only [ht, ht1]
      linarith only [h1', h2', h3'])
    (by
      have h1' : 64 * δ ≤ 64 * ρ ^ 2 := by nlinarith only [h3ρ]
      have h2' : ρ ≤ 1 / 1600 := by linarith only [h2ρ, ht1]
      have h3' : 64 * ρ ^ 2 ≤ 24 * ρ := by nlinarith only [h2', hρ0]
      have h4' : 0 ≤ (64 * δ) / (2 * ρ) := by positivity
      linarith only [h1', h3', h4', hρ0])
    hW_edges_lo hW_K4_hi
  obtain ⟨V1, V2, V3, h12, h13, h23, h123u, hE123⟩ := hstab3
  have hV01 : Disjoint V0 V1 := Disjoint.mono_right
    (h123u ▸ Finset.subset_union_left.trans Finset.subset_union_left) disjoint_sdiff_self_left
  have hV02 : Disjoint V0 V2 := Disjoint.mono_right
    (h123u ▸ Finset.subset_union_right.trans Finset.subset_union_left) disjoint_sdiff_self_left
  have hV03 : Disjoint V0 V3 := Disjoint.mono_right
    (h123u ▸ Finset.subset_union_right) disjoint_sdiff_self_left
  have hV0123 : V0 ∪ V1 ∪ V2 ∪ V3 = S := by
    rw [Finset.union_assoc V0 V1 V2, Finset.union_assoc V0 (V1 ∪ V2) V3, h123u]
    exact Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
  refine ⟨V0, V1, V2, V3, hV01, hV02, hV03, h12, h13, h23, hV0123, ?_⟩
  have hEV0 : (ordEdges G V0 : ℝ) ≤ 12 * t * M ^ 2 := by
    have hsdiff := ordEdges_sdiff_eq G (Finset.filter_subset (G.Adj v) S)
    have hEW : (ordEdges G W : ℝ) ≤ (2 / 3 : ℝ) * (degIn G S v : ℝ) ^ 2 + 4 * β * M ^ 2 := by
      have hW_le_M0 : (W.card : ℝ) ≤ M := by dsimp only [M]; exact_mod_cast Finset.card_filter_le _ _
      have htk4 := turan_K4_sparse G W hM_pos hW_le_M0 hc1 hc2
      have hK4_div : (ordK4 G W : ℝ) / (3 * c1 * c2 * M ^ 2) ≤ (4 * δ / (3 * c1 * c2)) * M ^ 2 := by
        rw [div_le_iff₀ (by positivity : 0 < 3 * c1 * c2 * M ^ 2)]
        have heq : (4 * δ / (3 * c1 * c2)) * M ^ 2 * (3 * c1 * c2 * M ^ 2) = 4 * δ * M ^ 4 := by
          have : c1 ≠ 0 := hc1.ne'; have : c2 ≠ 0 := hc2.ne'; have hMne : M ≠ 0 := hM_pos.ne'
          field_simp
        linarith only [hv1, heq]
      have hW_eq : (W.card : ℝ) = (degIn G S v : ℝ) := rfl
      rw [hW_eq] at htk4
      have hβ_le : (c2 + c1 / c2) * M ^ 2 + (4 * δ / (3 * c1 * c2)) * M ^ 2 ≤ 4 * β * M ^ 2 := by
        have hc20 : 0 ≤ c2 := hc2.le
        have hcc0 : 0 ≤ c1 / c2 := by positivity
        have hdc0 : 0 ≤ δ / (3 * c1 * c2) := by positivity
        have : c2 + c1 / c2 + 4 * δ / (3 * c1 * c2) ≤ 4 * β := by
          rw [mul_div_assoc]; dsimp only [β]; linarith only [hc20, hcc0, hdc0]
        nlinarith only [this, hM_pos]
      linarith only [htk4, hK4_div, hβ_le]
    have hdiff_sum : (∑ u ∈ V0, (degIn G S u : ℝ)) - (∑ u ∈ W, (degIn G S u : ℝ)) ≤
        t * M ^ 2 + (M - 2 * (degIn G S v : ℝ)) * dbar :=
      sdiff_deg_sum_bound G S v hM_pos ht h1ρ hvar
    have hpoly : (2 / 3 : ℝ) * (degIn G S v : ℝ) ^ 2 + (M - 2 * (degIn G S v : ℝ)) * dbar ≤
        3 * t * M ^ 2 :=
      poly_dev_bound hM_pos (by norm_num) (by norm_num : (1 : ℝ) ≤ 3 / 2) (by norm_num) (by norm_num)
        (Nat.cast_nonneg _) (by dsimp only [M]; exact_mod_cast degIn_le_card G S v)
        hdv34 hdbar_abs h2ρ
    have h4β : 4 * β ≤ 4 * t := by
      have : β ≤ t := by linarith only [h2ρ, hη, show ρ = η + β by rfl]
      linarith only [this]
    have h4βM : 4 * β * M ^ 2 ≤ 4 * t * M ^ 2 := by nlinarith only [h4β, hM_pos]
    linarith only [hsdiff, hEW, hdiff_sum, hpoly, h4βM]
  have hW_le_M : (W.card : ℝ) ^ 2 ≤ M ^ 2 := by
    have h1' : (W.card : ℝ) ≤ M := by dsimp only [M]; exact_mod_cast Finset.card_filter_le _ _
    nlinarith only [h1', hW_pos, hM_pos]
  have h123_M : (ordEdges G V1 : ℝ) + (ordEdges G V2 : ℝ) + (ordEdges G V3 : ℝ) ≤ 1952 * t * M ^ 2 := by
    have : 122 * (16 * t) * (W.card : ℝ) ^ 2 ≤ 1952 * t * M ^ 2 := by
      nlinarith only [hW_le_M, ht]
    linarith only [hE123, this]
  have htM0 : 0 ≤ t * M ^ 2 := by positivity
  linarith only [hEV0, h123_M, htM0]

lemma exists_stable_4partition {m : ℕ} (hm : M0 ≤ m)
    (G : SimpleGraph (Fin (4 * m + 1))) [DecidableRel G.Adj]
    (hfree : F.Free G) (hedges : 6 * m ^ 2 + m + 2 ≤ Nat.card G.edgeSet) :
    ∃ p : Fin (4 * m + 1) → Fin 4,
      (∑ v : Fin (4 * m + 1), ((Finset.univ.filter (fun u => p u = p v ∧ G.Adj v u)).card : ℝ)) ≤
        ((10 : ℝ) ^ 8)⁻¹ * (m : ℝ) ^ 2 := by
  let S : Finset (Fin (4 * m + 1)) := Finset.univ
  let nR : ℝ := ((4 * m + 1 : ℕ) : ℝ)
  have hScard : (S.card : ℝ) = nR := by simp [S, nR]
  have hm30 : (10 : ℝ) ^ 30 ≤ (m : ℝ) := ten_pow_le_real_m hm (by norm_num)
  have hm485 : (10 : ℝ) ^ 485 ≤ (m : ℝ) := ten_pow_le_real_m hm (by norm_num)
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm30
  let η : ℝ := ((10 : ℝ) ^ 30)⁻¹
  let c2 : ℝ := ((10 : ℝ) ^ 30)⁻¹
  let c1 : ℝ := ((10 : ℝ) ^ 60)⁻¹
  let δ : ℝ := ((10 : ℝ) ^ 120)⁻¹
  let t : ℝ := ((10 : ℝ) ^ 14)⁻¹
  have h10_30_sq : (10 : ℝ) ^ 30 * (10 : ℝ) ^ 30 = (10 : ℝ) ^ 60 := by rw [← pow_add]
  have h10_60_sq : (10 : ℝ) ^ 60 * (10 : ℝ) ^ 60 = (10 : ℝ) ^ 120 := by rw [← pow_add]
  have h10_14_sq : (10 : ℝ) ^ 14 * (10 : ℝ) ^ 14 = (10 : ℝ) ^ 28 := by rw [← pow_add]
  have hc1c2 : c1 / c2 = ((10 : ℝ) ^ 30)⁻¹ := by
    dsimp only [c1, c2]; rw [← h10_30_sq]; field_simp
  have hδc1c2 : δ / (3 * c1 * c2) ≤ ((10 : ℝ) ^ 30)⁻¹ := by
    dsimp only [δ, c1, c2]
    have heq : (3 * ((10 : ℝ) ^ 60)⁻¹ * ((10 : ℝ) ^ 30)⁻¹) = 3 * ((10 : ℝ) ^ 90)⁻¹ := by
      rw [mul_assoc, ← mul_inv, ← pow_add]
    have h120 : (10 : ℝ) ^ 120 = (10 : ℝ) ^ 90 * (10 : ℝ) ^ 30 := by rw [← pow_add]
    rw [heq, div_le_iff₀ (by positivity)]
    rw [h120, mul_inv]
    nlinarith only [show (0 : ℝ) ≤ ((10 : ℝ) ^ 90)⁻¹ * ((10 : ℝ) ^ 30)⁻¹ by positivity]
  have hρ_le : η + c2 + c1 / c2 + δ / (3 * c1 * c2) ≤ 4 * ((10 : ℝ) ^ 30)⁻¹ := by
    dsimp only [η, c2]; linarith only [hc1c2, hδc1c2]
  have h4_le_t2 : 4 * (4 * ((10 : ℝ) ^ 30)⁻¹) ≤ t ^ 2 := by
    dsimp only [t]
    rw [sq, ← mul_inv, h10_14_sq]
    have h30 : (10 : ℝ) ^ 30 = (10 : ℝ) ^ 28 * 100 := by
      rw [show (30 : ℕ) = 28 + 2 by rfl, pow_add]; norm_num
    rw [h30, mul_inv]
    nlinarith only [show (0 : ℝ) ≤ ((10 : ℝ) ^ 28)⁻¹ by positivity]
  have ht1 : t ≤ 1 / 1600 := by
    dsimp only [t]
    rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
    have : (1600 : ℝ) ≤ 10 ^ 4 := by norm_num
    have : (10 : ℝ) ^ 4 ≤ (10 : ℝ) ^ 14 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith only [‹(1600 : ℝ) ≤ 10 ^ 4›, this]
  have hδ_le : δ ≤ (η + c2 + c1 / c2 + δ / (3 * c1 * c2)) ^ 2 := by
    have hlo : (10 : ℝ) ^ 30 * ((10 : ℝ) ^ 30)⁻¹ = 1 := by field_simp
    have h1 : ((10 : ℝ) ^ 30)⁻¹ ≤ η + c2 + c1 / c2 + δ / (3 * c1 * c2) := by
      dsimp only [η, c2]; linarith only [show 0 ≤ c1 / c2 by positivity, show 0 ≤ δ / (3 * c1 * c2) by positivity]
    have h2 : δ = (((10 : ℝ) ^ 30)⁻¹) ^ 2 * (((10 : ℝ) ^ 60)⁻¹) := by
      dsimp only [δ]; rw [sq, ← mul_inv, ← mul_inv, h10_30_sq, h10_60_sq]
    have h3 : (((10 : ℝ) ^ 60)⁻¹) ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      exact one_le_pow₀ (by norm_num)
    nlinarith only [h1, h2, h3, show (0 : ℝ) ≤ ((10 : ℝ) ^ 30)⁻¹ by positivity]
  have hE_lo : (3 / 4 - η) * (S.card : ℝ) ^ 2 ≤ (ordEdges G S : ℝ) := by
    have hE_nat : 12 * m ^ 2 + 2 * m + 4 ≤ ordEdges G Finset.univ := by
      rw [ordEdges_univ_eq_twice_card_edges]
      omega
    have hE_real : 12 * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 4 ≤ (ordEdges G S : ℝ) := by
      change 12 * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 4 ≤ (ordEdges G Finset.univ : ℝ)
      exact_mod_cast hE_nat
    have hnR_eq : nR = 4 * (m : ℝ) + 1 := by dsimp only [nR]; push_cast; ring
    have hgap : (3 / 4 : ℝ) * nR ^ 2 - (12 * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 4) ≤ 4 * (m : ℝ) := by
      rw [hnR_eq]; linarith only [hm_pos]
    have hη_ge : 4 * (m : ℝ) ≤ η * nR ^ 2 := by
      dsimp only [η]
      rw [mul_comm (((10 : ℝ) ^ 30)⁻¹) (nR ^ 2), le_mul_inv_iff₀ (by positivity)]
      have h1' : 4 * (m : ℝ) * (10 : ℝ) ^ 30 ≤ 4 * (m : ℝ) ^ 2 := by nlinarith only [hm30, hm_pos]
      have h2' : 4 * (m : ℝ) ^ 2 ≤ nR ^ 2 := by rw [hnR_eq]; nlinarith only [hm_pos]
      linarith only [h1', h2']
    rw [hScard]
    calc (3 / 4 - η) * nR ^ 2
        = (3 / 4 : ℝ) * nR ^ 2 - η * nR ^ 2 := by ring
      _ ≤ (3 / 4 : ℝ) * nR ^ 2 - 4 * (m : ℝ) := sub_le_sub_left hη_ge _
      _ ≤ 12 * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 4 := by linarith only [hgap]
      _ ≤ (ordEdges G S : ℝ) := hE_real
  have hK5_hi : (ordK5 G S : ℝ) ≤ δ * (S.card : ℝ) ^ 5 := by
    have hδ4n : 16 ≤ δ ^ 4 * nR := by
      dsimp only [δ]
      have h480 : ((10 : ℝ) ^ 120) ^ 4 = (10 : ℝ) ^ 480 := by rw [← pow_mul]
      have h485 : (10 : ℝ) ^ 485 = (10 : ℝ) ^ 480 * (10 : ℝ) ^ 5 := by rw [← pow_add]
      rw [inv_pow, h480, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      have hn_ge : 4 * (10 : ℝ) ^ 485 ≤ nR := by
        have h4m : 4 * (10 : ℝ) ^ 485 ≤ 4 * (m : ℝ) := mul_le_mul_of_nonneg_left hm485 (by norm_num)
        dsimp only [nR]; push_cast; linarith only [h4m]
      have h10_5 : (16 : ℝ) * (10 : ℝ) ^ 480 ≤ 4 * (10 : ℝ) ^ 485 := by
        have hnum : (16 : ℝ) ≤ 4 * (10 : ℝ) ^ 5 := by norm_num
        calc (16 : ℝ) * (10 : ℝ) ^ 480
            ≤ (4 * (10 : ℝ) ^ 5) * (10 : ℝ) ^ 480 := mul_le_mul_of_nonneg_right hnum (by positivity)
          _ = 4 * ((10 : ℝ) ^ 480 * (10 : ℝ) ^ 5) := by ring
          _ = 4 * (10 : ℝ) ^ 485 := by rw [← h485]
      exact le_trans h10_5 hn_ge
    have hδ1 : δ ≤ 1 := by
      dsimp only [δ]; rw [inv_le_one₀ (by positivity)]; exact one_le_pow₀ (by norm_num)
    simpa only [hScard] using ordK5_le_of_F_free G hfree (by positivity) hδ1 hδ4n
  have hstab4 := stability_4 G S (η := η) (δ := δ) (c1 := c1) (c2 := c2) (t := t)
    (by rw [hScard]; dsimp only [nR]; positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) ht1
    (le_trans (mul_le_mul_of_nonneg_left hρ_le (by norm_num)) h4_le_t2)
    (le_trans hρ_le (by
      have h1' : 4 * ((10 : ℝ) ^ 30)⁻¹ ≤ 16 * ((10 : ℝ) ^ 30)⁻¹ := by
        linarith only [show (0 : ℝ) ≤ ((10 : ℝ) ^ 30)⁻¹ by positivity]
      have h2' : 16 * ((10 : ℝ) ^ 30)⁻¹ ≤ t ^ 2 := by linarith only [h4_le_t2]
      have ht0 : 0 ≤ t := by positivity
      have h3' : t ^ 2 ≤ t := calc
        t ^ 2 = t * t := sq t
        _ ≤ t * (1 / 1600) := mul_le_mul_of_nonneg_left ht1 ht0
        _ ≤ t := by linarith only [ht0]
      linarith only [h1', h2', h3']))
    hδ_le hE_lo hK5_hi
  obtain ⟨V0, V1, V2, V3, h01, h02, h03, h12, h13, h23, h0123, hEsum⟩ := hstab4
  let p : Fin (4 * m + 1) → Fin 4 := fun v =>
    if v ∈ V0 then 0 else if v ∈ V1 then 1 else if v ∈ V2 then 2 else 3
  refine ⟨p, ?_⟩
  have hpart0 : Finset.univ.filter (fun v => p v = 0) = V0 := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, p]
    by_cases h0 : v ∈ V0
    · simp [h0]
    · by_cases h1 : v ∈ V1
      · simp [h0, h1, show (1 : Fin 4) ≠ 0 by decide]
      · by_cases h2 : v ∈ V2
        · simp [h0, h1, h2, show (2 : Fin 4) ≠ 0 by decide]
        · simp [h0, h1, h2, show (3 : Fin 4) ≠ 0 by decide]
  have hpart1 : Finset.univ.filter (fun v => p v = 1) = V1 := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, p]
    by_cases h0 : v ∈ V0
    · simp [h0, show (0 : Fin 4) ≠ 1 by decide, Finset.disjoint_left.mp h01 h0]
    · by_cases h1 : v ∈ V1
      · simp [h0, h1]
      · by_cases h2 : v ∈ V2
        · simp [h0, h1, h2, show (2 : Fin 4) ≠ 1 by decide]
        · simp [h0, h1, h2, show (3 : Fin 4) ≠ 1 by decide]
  have hpart2 : Finset.univ.filter (fun v => p v = 2) = V2 := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, p]
    by_cases h0 : v ∈ V0
    · simp [h0, show (0 : Fin 4) ≠ 2 by decide, Finset.disjoint_left.mp h02 h0]
    · by_cases h1 : v ∈ V1
      · simp [h0, h1, show (1 : Fin 4) ≠ 2 by decide, Finset.disjoint_left.mp h12 h1]
      · by_cases h2 : v ∈ V2
        · simp [h0, h1, h2]
        · simp [h0, h1, h2, show (3 : Fin 4) ≠ 2 by decide]
  have hpart3 : Finset.univ.filter (fun v => p v = 3) = V3 := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, p]
    have hcov : v ∈ V0 ∨ v ∈ V1 ∨ v ∈ V2 ∨ v ∈ V3 := by
      have : v ∈ V0 ∪ V1 ∪ V2 ∪ V3 := h0123 ▸ Finset.mem_univ v
      simpa only [Finset.mem_union, or_assoc] using this
    by_cases h0 : v ∈ V0
    · simp [h0, show (0 : Fin 4) ≠ 3 by decide, Finset.disjoint_left.mp h03 h0]
    · by_cases h1 : v ∈ V1
      · simp [h0, h1, show (1 : Fin 4) ≠ 3 by decide, Finset.disjoint_left.mp h13 h1]
      · by_cases h2 : v ∈ V2
        · simp [h0, h1, h2, show (2 : Fin 4) ≠ 3 by decide, Finset.disjoint_left.mp h23 h2]
        · rcases hcov with h | h | h | h
          · exact absurd h h0
          · exact absurd h h1
          · exact absurd h h2
          · simp [h0, h1, h2, h]
  have hsum_parts : (∑ v : Fin (4 * m + 1),
      ((Finset.univ.filter (fun u => p u = p v ∧ G.Adj v u)).card : ℝ)) =
      (ordEdges G V0 : ℝ) + (ordEdges G V1 : ℝ) + (ordEdges G V2 : ℝ) + (ordEdges G V3 : ℝ) := by
    have h1' : ∑ v : Fin (4 * m + 1),
        (Finset.univ.filter (fun u => p u = p v ∧ G.Adj v u)).card =
        ordEdges G V0 + ordEdges G V1 + ordEdges G V2 + ordEdges G V3 := by
      have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Fin (4 * m + 1))) p
        (fun v => (Finset.univ.filter (fun u => p u = p v ∧ G.Adj v u)).card)
      rw [← hfib, Fin.sum_univ_four, hpart0, hpart1, hpart2, hpart3]
      have heq_ord : ∀ (j : Fin 4) (Vj : Finset (Fin (4 * m + 1))),
          Finset.univ.filter (fun v => p v = j) = Vj →
          ∑ v ∈ Vj, (Finset.univ.filter (fun u => p u = p v ∧ G.Adj v u)).card = ordEdges G Vj := by
        intro j Vj hVj
        refine Finset.sum_congr rfl fun v hv => ?_
        have hpv : p v = j := by rw [← hVj] at hv; exact (Finset.mem_filter.mp hv).2
        rw [degIn]
        congr 1
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hpv, ← hVj]
        simp
      rw [heq_ord 0 V0 hpart0, heq_ord 1 V1 hpart1, heq_ord 2 V2 hpart2, heq_ord 3 V3 hpart3]
    exact_mod_cast h1'
  rw [hsum_parts]
  have hn_le : nR ≤ 5 * (m : ℝ) := by
    dsimp only [nR]; push_cast; linarith only [hm30]
  have hn_nonneg : 0 ≤ nR := by dsimp only [nR]; positivity
  have h2000t : 2000 * t * nR ^ 2 ≤ ((10 : ℝ) ^ 8)⁻¹ * (m : ℝ) ^ 2 := by
    have hn2 : nR ^ 2 ≤ 25 * (m : ℝ) ^ 2 := by nlinarith only [hn_le, hn_nonneg, hm_pos]
    have ht_le : 2000 * t * 25 ≤ ((10 : ℝ) ^ 8)⁻¹ := by
      dsimp only [t]
      rw [mul_assoc, mul_comm _ 25, ← mul_assoc]
      have h14 : (10 : ℝ) ^ 14 = (10 : ℝ) ^ 8 * (10 : ℝ) ^ 6 := by rw [← pow_add]
      rw [h14, mul_inv, mul_comm ((10 : ℝ) ^ 8)⁻¹ ((10 : ℝ) ^ 6)⁻¹]
      have hnum : (2000 * 25 : ℝ) * ((10 : ℝ) ^ 6)⁻¹ ≤ 1 := by norm_num
      nlinarith only [hnum, show (0 : ℝ) ≤ ((10 : ℝ) ^ 8)⁻¹ by positivity]
    calc 2000 * t * nR ^ 2 ≤ 2000 * t * (25 * (m : ℝ) ^ 2) := by
          nlinarith only [hn2, show (0 : ℝ) ≤ t by positivity]
      _ = (2000 * t * 25) * (m : ℝ) ^ 2 := by ring
      _ ≤ ((10 : ℝ) ^ 8)⁻¹ * (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right ht_le (sq_nonneg _)
  rw [hScard] at hEsum
  exact le_trans hEsum h2000t

end PolyStability

section PartitionStructure

private def partOf {n : ℕ} (p : Fin n → Fin 4) (j : Fin 4) : Finset (Fin n) :=
  Finset.univ.filter (fun v => p v = j)

private def degPart {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Fin n → Fin 4) (v : Fin n) (j : Fin 4) : ℕ :=
  (Finset.univ.filter (fun u => p u = j ∧ G.Adj v u)).card

private def missCross {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Fin n → Fin 4) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun u => p u ≠ p v ∧ ¬ G.Adj v u)).card

private def eIn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Fin n → Fin 4) : ℕ :=
  ∑ v : Fin n, degPart G p v (p v)

private def eCross {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Fin n → Fin 4) : ℕ :=
  ∑ v : Fin n, (Finset.univ.filter (fun u => p u ≠ p v ∧ G.Adj v u)).card

private def eMiss {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Fin n → Fin 4) : ℕ :=
  ∑ v : Fin n, missCross G p v

private lemma eIn_add_eCross {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Fin n → Fin 4) :
    eIn G p + eCross G p = 2 * Nat.card G.edgeSet := by
  rw [← ordEdges_univ_eq_twice_card_edges G]
  dsimp only [eIn, eCross, ordEdges, degIn, degPart]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hdisj : Disjoint (Finset.univ.filter (fun u => p u = p v ∧ G.Adj v u))
      (Finset.univ.filter (fun u => p u ≠ p v ∧ G.Adj v u)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_filter] at hu1 hu2
    exact hu2.2.1 hu1.2.1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext u
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

private lemma partition_accounting {m : ℕ} (G : SimpleGraph (Fin (4 * m + 1))) [DecidableRel G.Adj]
    (p : Fin (4 * m + 1) → Fin 4) :
    (eMiss G p : ℝ) + ∑ j : Fin 4, (((partOf p j).card : ℝ) - (m : ℝ) - 1 / 4) ^ 2 =
      12 * (m : ℝ) ^ 2 + 6 * (m : ℝ) + 3 / 4 - 2 * (Nat.card G.edgeSet : ℝ) + (eIn G p : ℝ) := by
  let n := 4 * m + 1
  have hsum_part : ∑ j : Fin 4, (partOf p j).card = n := by
    have h := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 4))) (t := partOf p) (by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro v hva hvb
      simp only [partOf, Finset.mem_filter] at hva hvb
      exact hab (hva.2.symm.trans hvb.2))
    have huniv : Finset.univ.biUnion (partOf p) = (Finset.univ : Finset (Fin n)) := by
      ext v; simp [partOf]
    rw [huniv, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have hsum_sq : ∑ v : Fin n, (partOf p (p v)).card = ∑ j : Fin 4, (partOf p j).card ^ 2 := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin n)) p (fun v => (partOf p (p v)).card)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcongr : ∑ v ∈ Finset.univ.filter (fun v => p v = j), (partOf p (p v)).card =
        ∑ _v ∈ partOf p j, (partOf p j).card := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [(Finset.mem_filter.mp hv).2]
    rw [hcongr, Finset.sum_const, smul_eq_mul, sq]
  have hrow_miss : ∀ v : Fin n,
      (Finset.univ.filter (fun u => p u ≠ p v ∧ G.Adj v u)).card + missCross G p v +
        (partOf p (p v)).card = n := by
    intro v
    have h1 : (Finset.univ.filter (fun u => p u ≠ p v ∧ G.Adj v u)).card + missCross G p v =
        (Finset.univ.filter (fun u => p u ≠ p v)).card := by
      dsimp only [missCross]
      rw [← Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        simp only [Finset.mem_filter] at hu1 hu2; exact hu2.2.2 hu1.2.2)]
      congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have h2 : (Finset.univ.filter (fun u => p u ≠ p v)).card + (partOf p (p v)).card = n := by
      dsimp only [partOf]
      rw [← Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        simp only [Finset.mem_filter] at hu1 hu2; exact hu1.2 hu2.2)]
      have : Finset.univ.filter (fun u => p u ≠ p v) ∪ Finset.univ.filter (fun u => p u = p v) =
          (Finset.univ : Finset (Fin n)) := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [this, Finset.card_univ, Fintype.card_fin]
    omega
  have hsum_nat : eCross G p + eMiss G p + ∑ j : Fin 4, (partOf p j).card ^ 2 = n ^ 2 := by
    rw [← hsum_sq]
    dsimp only [eCross, eMiss]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc ∑ v : Fin n, ((Finset.univ.filter (fun u => p u ≠ p v ∧ G.Adj v u)).card +
          missCross G p v + (partOf p (p v)).card)
        = ∑ _v : Fin n, n := Finset.sum_congr rfl fun v _ => hrow_miss v
      _ = n ^ 2 := by simp [sq, n]
  have h_ec : (eCross G p : ℝ) + (eIn G p : ℝ) = 2 * (Nat.card G.edgeSet : ℝ) := by
    have := eIn_add_eCross G p
    exact_mod_cast (by omega : eCross G p + eIn G p = 2 * Nat.card G.edgeSet)
  have h_sn : (eCross G p : ℝ) + (eMiss G p : ℝ) + ∑ j : Fin 4, ((partOf p j).card : ℝ) ^ 2 =
      ((n : ℝ)) ^ 2 := by exact_mod_cast hsum_nat
  have h_sp : ∑ j : Fin 4, ((partOf p j).card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_part
  have h_id : ∑ j : Fin 4, (((partOf p j).card : ℝ) - (m : ℝ) - 1 / 4) ^ 2 =
      (∑ j : Fin 4, ((partOf p j).card : ℝ) ^ 2) - 2 * ((m : ℝ) + 1 / 4) * (n : ℝ) +
        4 * ((m : ℝ) + 1 / 4) ^ 2 := by
    calc ∑ j : Fin 4, (((partOf p j).card : ℝ) - (m : ℝ) - 1 / 4) ^ 2
        = ∑ j : Fin 4, (((partOf p j).card : ℝ) ^ 2 -
            2 * ((m : ℝ) + 1 / 4) * ((partOf p j).card : ℝ) + ((m : ℝ) + 1 / 4) ^ 2) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin 4, ((partOf p j).card : ℝ) ^ 2 -
            2 * ((m : ℝ) + 1 / 4) * (∑ j : Fin 4, ((partOf p j).card : ℝ)) +
            4 * ((m : ℝ) + 1 / 4) ^ 2 := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          norm_num
      _ = _ := by rw [h_sp]
  have hn_eq : (n : ℝ) = 4 * (m : ℝ) + 1 := by dsimp only [n]; push_cast; ring
  rw [h_id]
  linarith [h_ec, h_sn, show (n : ℝ) ^ 2 - 2 * ((m : ℝ) + 1 / 4) * (n : ℝ) + 4 * ((m : ℝ) + 1 / 4) ^ 2 =
    12 * (m : ℝ) ^ 2 + 6 * (m : ℝ) + 3 / 4 by rw [hn_eq]; ring]

private lemma partition_accounting_le {m : ℕ} (G : SimpleGraph (Fin (4 * m + 1))) [DecidableRel G.Adj]
    (hedges : 6 * m ^ 2 + m + 2 ≤ Nat.card G.edgeSet) (p : Fin (4 * m + 1) → Fin 4) :
    (eMiss G p : ℝ) + ∑ j : Fin 4, (((partOf p j).card : ℝ) - (m : ℝ) - 1 / 4) ^ 2 ≤
      4 * (m : ℝ) + (eIn G p : ℝ) := by
  have he : (6 * (m : ℝ) ^ 2 + (m : ℝ) + 2) ≤ (Nat.card G.edgeSet : ℝ) := by exact_mod_cast hedges
  linarith [partition_accounting G p, he]

private lemma card_prod_filter_eq_sum_left {α : Type*} [Fintype α] [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R] :
    (Finset.univ.filter (fun q : α × α => R q.1 q.2)).card =
      ∑ x : α, (Finset.univ.filter (fun y : α => R x y)).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

private lemma card_prod_filter_mem_eq_sum {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) (R : α → α → Prop) [DecidableRel R] :
    (Finset.univ.filter (fun q : α × α => q.1 ∈ B ∧ R q.1 q.2)).card =
      ∑ x ∈ B, (Finset.univ.filter (fun y : α => R x y)).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  have hsplit : (∑ x : α, ∑ y : α, if (x, y).1 ∈ B ∧ R (x, y).1 (x, y).2 then 1 else 0) =
      ∑ x : α, if x ∈ B then (Finset.univ.filter (fun y : α => R x y)).card else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ B
    · simp only [hx, true_and, if_true, Finset.card_eq_sum_ones, Finset.sum_filter]
    · simp only [hx, false_and, if_false, Finset.sum_const_zero]
  rw [hsplit, ← Finset.sum_filter]
  congr 1
  ext x; simp

private lemma two_missCross_le_eMiss {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Fin n → Fin 4) (v : Fin n) :
    2 * missCross G p v ≤ eMiss G p := by
  let S_all : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun q => p q.2 ≠ p q.1 ∧ ¬ G.Adj q.1 q.2)
  let S1 : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun q => q.1 = v ∧ p q.2 ≠ p v ∧ ¬ G.Adj v q.2)
  let S2 : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun q => q.2 = v ∧ p q.1 ≠ p v ∧ ¬ G.Adj v q.1)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ hq1 hq2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
    rcases hq1 with ⟨hx, h1, _⟩; rcases hq2 with ⟨hy, _, _⟩
    subst hx; subst hy
    exact h1 rfl
  have hsub1 : S1 ⊆ S_all := by
    intro ⟨x, y⟩ hq
    simp only [S1, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rcases hq with ⟨rfl, h1, h2⟩; exact ⟨h1, h2⟩
  have hsub2 : S2 ⊆ S_all := by
    intro ⟨x, y⟩ hq
    simp only [S2, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rcases hq with ⟨rfl, h1, h2⟩; exact ⟨Ne.symm h1, fun hadj => h2 hadj.symm⟩
  have hcard1 : S1.card = missCross G p v := by
    have h := card_prod_filter_mem_eq_sum {v} (fun _ y => p y ≠ p v ∧ ¬ G.Adj v y)
    have hS1 : S1 = Finset.univ.filter (fun q : Fin n × Fin n =>
        q.1 ∈ ({v} : Finset (Fin n)) ∧ p q.2 ≠ p v ∧ ¬ G.Adj v q.2) := by
      ext ⟨x, y⟩; simp [S1]
    rw [hS1, h, Finset.sum_singleton]; rfl
  have hcard2 : S2.card = missCross G p v := by
    let e : (Fin n × Fin n) ≃ (Fin n × Fin n) := Equiv.prodComm (Fin n) (Fin n)
    have hcard_eq : S2.card = S1.card := by
      refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
      · intro ⟨x, y⟩ hq
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq
      · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ heq
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
      · intro ⟨x, y⟩ hq
        refine ⟨(y, x), ?_, rfl⟩
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq
    rw [hcard_eq, hcard1]
  have hcard_all : S_all.card = eMiss G p :=
    card_prod_filter_eq_sum_left (fun x y => p y ≠ p x ∧ ¬ G.Adj x y)
  have hle : S1.card + S2.card ≤ S_all.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hsub1 hsub2)
  omega

private lemma exists_max_cut_4partition {m : ℕ} (hm : M0 ≤ m)
    (G : SimpleGraph (Fin (4 * m + 1))) [DecidableRel G.Adj]
    (hfree : F.Free G) (hedges : 6 * m ^ 2 + m + 2 ≤ Nat.card G.edgeSet) :
    ∃ p : Fin (4 * m + 1) → Fin 4,
      (eIn G p : ℝ) ≤ ((10 : ℝ) ^ 8)⁻¹ * (m : ℝ) ^ 2 ∧
      ∀ v j, degPart G p v (p v) ≤ degPart G p v j := by
  obtain ⟨p, _, hp_min⟩ :=
    Finset.univ.exists_min_image (fun q : Fin (4 * m + 1) → Fin 4 => eIn G q) Finset.univ_nonempty
  obtain ⟨p0, hp0⟩ := exists_stable_4partition hm G hfree hedges
  have he_le : (eIn G p : ℝ) ≤ ((10 : ℝ) ^ 8)⁻¹ * (m : ℝ) ^ 2 := by
    have hnat : eIn G p ≤ eIn G p0 := hp_min p0 (Finset.mem_univ p0)
    have hreal : (eIn G p : ℝ) ≤ (eIn G p0 : ℝ) := by exact_mod_cast hnat
    have hp0' : (eIn G p0 : ℝ) ≤ ((10 : ℝ) ^ 8)⁻¹ * (m : ℝ) ^ 2 := by
      simpa only [eIn, degPart, Nat.cast_sum] using hp0
    exact le_trans hreal hp0'
  refine ⟨p, he_le, fun v j => ?_⟩
  by_cases hvj : p v = j
  · rw [hvj]
  · let q : Fin (4 * m + 1) → Fin 4 := Function.update p v j
    have hmin : eIn G p ≤ eIn G q := hp_min q (Finset.mem_univ q)
    have hdiff : eIn G p + 2 * degPart G p v j = eIn G q + 2 * degPart G p v (p v) := by
      have h_eq_pair : ∀ x : Fin (4 * m + 1), x ≠ v →
          degPart G p x (p x) + (if p x = j ∧ G.Adj v x then 1 else 0) =
          degPart G q x (q x) + (if p x = p v ∧ G.Adj v x then 1 else 0) := by
        intro x hxv
        have hqx : q x = p x := Function.update_of_ne hxv j p
        dsimp only [degPart]
        rw [hqx]
        have h1 : (Finset.univ.filter (fun u => p u = p x ∧ G.Adj x u)).card =
            (Finset.univ.filter (fun u => u ≠ v ∧ p u = p x ∧ G.Adj x u)).card +
            (if p v = p x ∧ G.Adj x v then 1 else 0) := by
          have hdisj : Disjoint (Finset.univ.filter (fun u => u ≠ v ∧ p u = p x ∧ G.Adj x u))
              (Finset.univ.filter (fun u => u = v ∧ p u = p x ∧ G.Adj x u)) := by
            rw [Finset.disjoint_left]; intro u ha hb
            simp only [Finset.mem_filter] at ha hb; exact ha.2.1 hb.2.1
          have hun : Finset.univ.filter (fun u => u ≠ v ∧ p u = p x ∧ G.Adj x u) ∪
              Finset.univ.filter (fun u => u = v ∧ p u = p x ∧ G.Adj x u) =
              Finset.univ.filter (fun u => p u = p x ∧ G.Adj x u) := by
            ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          rw [← hun, Finset.card_union_of_disjoint hdisj]
          congr 1
          by_cases hcond : p v = p x ∧ G.Adj x v
          · have hf : Finset.univ.filter (fun u => u = v ∧ p u = p x ∧ G.Adj x u) = {v} := by
              ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl, _⟩; rfl
              · rintro rfl; exact ⟨rfl, hcond⟩
            rw [hf, Finset.card_singleton, if_pos hcond]
          · have hf : Finset.univ.filter (fun u => u = v ∧ p u = p x ∧ G.Adj x u) = ∅ := by
              ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]
              rintro ⟨rfl, h⟩; exact hcond h
            rw [hf, Finset.card_empty, if_neg hcond]
        have h2 : (Finset.univ.filter (fun u => q u = p x ∧ G.Adj x u)).card =
            (Finset.univ.filter (fun u => u ≠ v ∧ p u = p x ∧ G.Adj x u)).card +
            (if j = p x ∧ G.Adj x v then 1 else 0) := by
          have hdisj : Disjoint (Finset.univ.filter (fun u => u ≠ v ∧ q u = p x ∧ G.Adj x u))
              (Finset.univ.filter (fun u => u = v ∧ q u = p x ∧ G.Adj x u)) := by
            rw [Finset.disjoint_left]; intro u ha hb
            simp only [Finset.mem_filter] at ha hb; exact ha.2.1 hb.2.1
          have hun : Finset.univ.filter (fun u => u ≠ v ∧ q u = p x ∧ G.Adj x u) ∪
              Finset.univ.filter (fun u => u = v ∧ q u = p x ∧ G.Adj x u) =
              Finset.univ.filter (fun u => q u = p x ∧ G.Adj x u) := by
            ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          rw [← hun, Finset.card_union_of_disjoint hdisj]
          have hne_eq : Finset.univ.filter (fun u => u ≠ v ∧ q u = p x ∧ G.Adj x u) =
              Finset.univ.filter (fun u => u ≠ v ∧ p u = p x ∧ G.Adj x u) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor <;> rintro ⟨huv, hqu, hadj⟩ <;> refine ⟨huv, ?_, hadj⟩
            · dsimp only [q] at hqu; rwa [Function.update_of_ne huv] at hqu
            · dsimp only [q]; rwa [Function.update_of_ne huv]
          rw [hne_eq]
          congr 1
          have hqv : q v = j := Function.update_self v j p
          by_cases hcond : j = p x ∧ G.Adj x v
          · have hf : Finset.univ.filter (fun u => u = v ∧ q u = p x ∧ G.Adj x u) = {v} := by
              ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl, _⟩; rfl
              · rintro rfl; exact ⟨rfl, hqv ▸ hcond⟩
            rw [hf, Finset.card_singleton, if_pos hcond]
          · have hf : Finset.univ.filter (fun u => u = v ∧ q u = p x ∧ G.Adj x u) = ∅ := by
              ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]
              rintro ⟨rfl, h⟩; rw [hqv] at h; exact hcond h
            rw [hf, Finset.card_empty, if_neg hcond]
        rw [h1, h2]
        simp only [G.adj_comm x v, eq_comm]
        omega
      have hqv_deg : degPart G q v (q v) = degPart G p v j := by
        dsimp only [degPart, q]
        rw [Function.update_self]
        congr 1
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨hqu, hadj⟩
        · have huv : u ≠ v := fun h => by subst h; exact G.loopless.irrefl _ hadj
          exact ⟨by rwa [Function.update_of_ne huv] at hqu, hadj⟩
        · have huv : u ≠ v := fun h => by subst h; exact G.loopless.irrefl _ hadj
          exact ⟨by rwa [Function.update_of_ne huv], hadj⟩
      have hsum_ne : ∑ x ∈ Finset.univ.erase v,
            (degPart G p x (p x) + (if p x = j ∧ G.Adj v x then 1 else 0)) =
          ∑ x ∈ Finset.univ.erase v,
            (degPart G q x (q x) + (if p x = p v ∧ G.Adj v x then 1 else 0)) :=
        Finset.sum_congr rfl fun x hx => h_eq_pair x (Finset.ne_of_mem_erase hx)
      simp_rw [Finset.sum_add_distrib] at hsum_ne
      have hind1 : ∑ x ∈ Finset.univ.erase v, (if p x = j ∧ G.Adj v x then 1 else 0) =
          degPart G p v j := by
        have hv_no : (if p v = j ∧ G.Adj v v then 1 else 0) = 0 := by simp
        have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin (4 * m + 1)))
          (fun x => if p x = j ∧ G.Adj v x then 1 else 0) (Finset.mem_univ v)
        rw [hv_no, zero_add] at hadd
        rw [hadd]
        simp only [degPart, Finset.card_eq_sum_ones, Finset.sum_filter]
      have hind2 : ∑ x ∈ Finset.univ.erase v, (if p x = p v ∧ G.Adj v x then 1 else 0) =
          degPart G p v (p v) := by
        have hv_no : (if p v = p v ∧ G.Adj v v then 1 else 0) = 0 := by simp
        have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin (4 * m + 1)))
          (fun x => if p x = p v ∧ G.Adj v x then 1 else 0) (Finset.mem_univ v)
        rw [hv_no, zero_add] at hadd
        rw [hadd]
        simp only [degPart, Finset.card_eq_sum_ones, Finset.sum_filter]
      have hp_split : degPart G p v (p v) + ∑ x ∈ Finset.univ.erase v, degPart G p x (p x) =
          eIn G p :=
        Finset.add_sum_erase (Finset.univ : Finset (Fin (4 * m + 1)))
          (fun x => degPart G p x (p x)) (Finset.mem_univ v)
      have hq_split : degPart G q v (q v) + ∑ x ∈ Finset.univ.erase v, degPart G q x (q x) =
          eIn G q :=
        Finset.add_sum_erase (Finset.univ : Finset (Fin (4 * m + 1)))
          (fun x => degPart G q x (q x)) (Finset.mem_univ v)
      rw [hind1, hind2] at hsum_ne
      omega
    omega

private lemma good_nonnbrs_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Fin n → Fin 4) {γm : ℝ} {B : Finset (Fin n)}
    (hB : B = Finset.univ.filter (fun v => γm ≤ (missCross G p v : ℝ)))
    {x : Fin n} (hx : x ∉ B) {j k : Fin 4} (hjk : j ≠ k) (hpx : p x = j) :
    (((partOf p k \ B).filter (fun y => ¬ G.Adj x y)).card : ℝ) < γm := by
  have hx_lt : (missCross G p x : ℝ) < γm := by
    by_contra hge
    push Not at hge
    exact hx (hB ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hge⟩)
  have hsub : (partOf p k \ B).filter (fun y => ¬ G.Adj x y) ⊆
      Finset.univ.filter (fun y => p y ≠ p x ∧ ¬ G.Adj x y) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_sdiff, partOf, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨by rw [hy.1.1, hpx]; exact hjk.symm, hy.2⟩
  have hcard : (((partOf p k \ B).filter (fun y => ¬ G.Adj x y)).card : ℝ) ≤ (missCross G p x : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact lt_of_le_of_lt hcard hx_lt

private lemma filter_adj_card_ge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Fin n → Fin 4) {γm : ℝ} {B : Finset (Fin n)}
    (hB : B = Finset.univ.filter (fun v => γm ≤ (missCross G p v : ℝ)))
    {T : Finset (Fin n)} {k : Fin 4} (hT : T ⊆ partOf p k \ B)
    {x : Fin n} (hx : x ∉ B) (hpx : p x ≠ k) :
    (T.card : ℝ) - γm < ((T.filter (G.Adj x)).card : ℝ) := by
  have hlt := good_nonnbrs_lt G p hB hx hpx rfl
  have hnon : ((T.filter (fun y => ¬ G.Adj x y)).card : ℝ) < γm :=
    lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hT)) hlt
  have hsplit : T.card = (T.filter (G.Adj x)).card + (T.filter (fun y => ¬ G.Adj x y)).card :=
    (Finset.card_filter_add_card_filter_not (s := T) (p := fun y => G.Adj x y)).symm
  have hsplit_r : (T.card : ℝ) = ((T.filter (G.Adj x)).card : ℝ) +
      ((T.filter (fun y => ¬ G.Adj x y)).card : ℝ) := by exact_mod_cast hsplit
  linarith

private lemma four_distinct_colors_of {j : Fin 4} :
    ∃ j1 j2 j3 : Fin 4, j1 ≠ j ∧ j2 ≠ j ∧ j3 ≠ j ∧ j1 ≠ j2 ∧ j1 ≠ j3 ∧ j2 ≠ j3 := by
  fin_cases j
  · exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma exists_two_of_real_card_gt_one {α : Type*} {T : Finset α}
    (hT : (1 : ℝ) < (T.card : ℝ)) :
    ∃ a ∈ T, ∃ b ∈ T, a ≠ b := by
  have h1 : 1 < T.card := by exact_mod_cast hT
  exact Finset.one_lt_card.mp h1

private lemma exists_mem_of_real_card_pos {α : Type*} {T : Finset α}
    (hT : (0 : ℝ) < (T.card : ℝ)) :
    ∃ a, a ∈ T := by
  have h1 : 0 < T.card := by exact_mod_cast hT
  exact Finset.card_pos.mp h1

private lemma U_indep_of_F_free {m : ℕ} (hm : M0 ≤ m)
    (G : SimpleGraph (Fin (4 * m + 1))) [DecidableRel G.Adj]
    (hfree : F.Free G) (p : Fin (4 * m + 1) → Fin 4)
    (B : Finset (Fin (4 * m + 1)))
    (hB : B = Finset.univ.filter (fun v => (1 / 1000 : ℝ) * (m : ℝ) ≤ (missCross G p v : ℝ)))
    (hU : ∀ k : Fin 4, (0.999 : ℝ) * (m : ℝ) ≤ ((partOf p k \ B).card : ℝ)) :
    ∀ k : Fin 4, ∀ u ∈ partOf p k \ B, ∀ w ∈ partOf p k \ B, ¬ G.Adj u w := by
  intro j u hu w hw hadj
  have hm100 : (10 : ℝ) ^ 100 ≤ (m : ℝ) := ten_pow_le_real_m hm (by norm_num)
  have hu_B : u ∉ B := (Finset.mem_sdiff.mp hu).2
  have hw_B : w ∉ B := (Finset.mem_sdiff.mp hw).2
  have hpu : p u = j := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
  have hpw : p w = j := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
  have huw : u ≠ w := fun h => by subst h; exact G.loopless.irrefl _ hadj
  obtain ⟨j1, j2, j3, h1j, h2j, h3j, h12, h13, h23⟩ := @four_distinct_colors_of j
  let U := fun k => partOf p k \ B
  have hfa : ∀ {T : Finset (Fin (4 * m + 1))} {k : Fin 4} {x : Fin (4 * m + 1)},
      T ⊆ U k → x ∉ B → p x ≠ k → (T.card : ℝ) - (1 / 1000 : ℝ) * (m : ℝ) < ((T.filter (G.Adj x)).card : ℝ) :=
    fun hT hx hpx => filter_adj_card_ge G p hB hT hx hpx
  let T1a := (U j1).filter (G.Adj u)
  let T1 := T1a.filter (G.Adj w)
  have hT1 : (1 : ℝ) < (T1.card : ℝ) := by
    have h1 := hfa (Finset.Subset.refl _) hu_B (hpu ▸ h1j.symm)
    have h2 := hfa (Finset.filter_subset _ _ : T1a ⊆ U j1) hw_B (hpw ▸ h1j.symm)
    have := hU j1
    linarith
  obtain ⟨a0, ha0, b0, hb0, hab0⟩ := exists_two_of_real_card_gt_one hT1
  simp only [T1, T1a, Finset.mem_filter] at ha0 hb0
  rcases ha0 with ⟨⟨ha0U, hua0⟩, hwa0⟩
  rcases hb0 with ⟨⟨hb0U, hub0⟩, hwb0⟩
  have ha0_B : a0 ∉ B := (Finset.mem_sdiff.mp ha0U).2
  have hb0_B : b0 ∉ B := (Finset.mem_sdiff.mp hb0U).2
  have hpa0 : p a0 = j1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha0U).1).2
  have hpb0 : p b0 = j1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb0U).1).2
  let T2a := (U j2).filter (G.Adj u)
  let T2b := T2a.filter (G.Adj w)
  let T2c := T2b.filter (G.Adj a0)
  let T2 := T2c.filter (G.Adj b0)
  have hT2 : (1 : ℝ) < (T2.card : ℝ) := by
    have h1 := hfa (Finset.Subset.refl _) hu_B (hpu ▸ h2j.symm)
    have h2 := hfa (Finset.filter_subset _ _ : T2a ⊆ U j2) hw_B (hpw ▸ h2j.symm)
    have h3 := hfa ((Finset.filter_subset _ _ : T2b ⊆ T2a).trans (Finset.filter_subset _ _))
      ha0_B (hpa0 ▸ h12)
    have h4 := hfa ((Finset.filter_subset _ _ : T2c ⊆ T2b).trans ((Finset.filter_subset _ _).trans
      (Finset.filter_subset _ _))) hb0_B (hpb0 ▸ h12)
    have := hU j2
    linarith
  obtain ⟨a1, ha1, b1, hb1, hab1⟩ := exists_two_of_real_card_gt_one hT2
  simp only [T2, T2c, T2b, T2a, Finset.mem_filter] at ha1 hb1
  rcases ha1 with ⟨⟨⟨⟨ha1U, hua1⟩, hwa1⟩, ha01⟩, hb01⟩
  rcases hb1 with ⟨⟨⟨⟨hb1U, hub1⟩, hwb1⟩, ha0b1⟩, hb0b1⟩
  have ha1_B : a1 ∉ B := (Finset.mem_sdiff.mp ha1U).2
  have hb1_B : b1 ∉ B := (Finset.mem_sdiff.mp hb1U).2
  have hpa1 : p a1 = j2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha1U).1).2
  have hpb1 : p b1 = j2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb1U).1).2
  let T3a := (U j3).filter (G.Adj u)
  let T3b := T3a.filter (G.Adj w)
  let T3c := T3b.filter (G.Adj a0)
  let T3d := T3c.filter (G.Adj b0)
  let T3e := T3d.filter (G.Adj a1)
  let T3 := T3e.filter (G.Adj b1)
  have hT3 : (1 : ℝ) < (T3.card : ℝ) := by
    have h1 := hfa (Finset.Subset.refl _) hu_B (hpu ▸ h3j.symm)
    have h2 := hfa (Finset.filter_subset _ _ : T3a ⊆ U j3) hw_B (hpw ▸ h3j.symm)
    have h3 := hfa ((Finset.filter_subset _ _ : T3b ⊆ T3a).trans (Finset.filter_subset _ _))
      ha0_B (hpa0 ▸ h13)
    have h4 := hfa ((Finset.filter_subset _ _ : T3c ⊆ T3b).trans ((Finset.filter_subset _ _).trans
      (Finset.filter_subset _ _))) hb0_B (hpb0 ▸ h13)
    have h5 := hfa ((Finset.filter_subset _ _ : T3d ⊆ T3c).trans ((Finset.filter_subset _ _).trans
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))) ha1_B (hpa1 ▸ h23)
    have h6 := hfa ((Finset.filter_subset _ _ : T3e ⊆ T3d).trans ((Finset.filter_subset _ _).trans
      ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans
      (Finset.filter_subset _ _))))) hb1_B (hpb1 ▸ h23)
    have := hU j3
    linarith
  obtain ⟨a2, ha2, b2, hb2, hab2⟩ := exists_two_of_real_card_gt_one hT3
  simp only [T3, T3e, T3d, T3c, T3b, T3a, Finset.mem_filter] at ha2 hb2
  rcases ha2 with ⟨⟨⟨⟨⟨⟨ha2U, hua2⟩, hwa2⟩, ha02⟩, hb02⟩, ha12⟩, hb12⟩
  rcases hb2 with ⟨⟨⟨⟨⟨⟨hb2U, hub2⟩, hwb2⟩, ha0b2⟩, hb0b2⟩, ha1b2⟩, hb1b2⟩
  have hpa2 : p a2 = j3 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha2U).1).2
  have hpb2 : p b2 = j3 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb2U).1).2
  have hcopy : Nonempty (F.Copy G) := by
    refine F_copy_of_K22211 a0 b0 a1 b1 a2 b2 u w ?_
      ha01 ha02 ha0b1 ha0b2 ha12 hb01.symm ha1b2 hb02.symm hb12.symm
      hub0.symm hub1.symm hub2.symm hwa0.symm hwa1.symm hwa2.symm hwb0.symm hwb1.symm hwb2.symm
      hadj
    intro x y hxy
    fin_cases x <;> fin_cases y <;> first
      | rfl
      | exact absurd hxy hab0
      | exact absurd hxy hab0.symm
      | exact absurd hxy hab1
      | exact absurd hxy hab1.symm
      | exact absurd hxy hab2
      | exact absurd hxy hab2.symm
      | exact absurd hxy huw
      | exact absurd hxy huw.symm
      | exact absurd (congrArg p hxy) (by simp [hpa0, hpb0, hpa1, hpb1, hpa2, hpb2, hpu, hpw,
          h12, h13, h23, h1j, h2j, h3j, h12.symm, h13.symm, h23.symm, h1j.symm, h2j.symm, h3j.symm])
  exact hfree hcopy

private lemma A_nonempty_or_small_deg {m : ℕ} (hm : M0 ≤ m)
    (G : SimpleGraph (Fin (4 * m + 1))) [DecidableRel G.Adj]
    (hfree : F.Free G) (p : Fin (4 * m + 1) → Fin 4)
    (B : Finset (Fin (4 * m + 1)))
    (hB : B = Finset.univ.filter (fun v => (1 / 1000 : ℝ) * (m : ℝ) ≤ (missCross G p v : ℝ)))
    (hU : ∀ k : Fin 4, (0.999 : ℝ) * (m : ℝ) ≤ ((partOf p k \ B).card : ℝ))
    (v : Fin (4 * m + 1))
    (hA_empty : ∀ j : Fin 4, ∃ x ∈ partOf p j \ B, G.Adj v x) :
    ∀ j : Fin 4, (((partOf p j \ B).filter (G.Adj v)).card : ℝ) < (3 / 1000 : ℝ) * (m : ℝ) := by
  intro j3
  by_contra hge
  push Not at hge
  have hm100 : (10 : ℝ) ^ 100 ≤ (m : ℝ) := ten_pow_le_real_m hm (by norm_num)
  let U := fun k => partOf p k \ B
  have hfa : ∀ {T : Finset (Fin (4 * m + 1))} {k : Fin 4} {x : Fin (4 * m + 1)},
      T ⊆ U k → x ∉ B → p x ≠ k → (T.card : ℝ) - (1 / 1000 : ℝ) * (m : ℝ) < ((T.filter (G.Adj x)).card : ℝ) :=
    fun hT hx hpx => filter_adj_card_ge G p hB hT hx hpx
  obtain ⟨j0, j1, j2, h03, h13, h23, h01, h02, h12⟩ := @four_distinct_colors_of j3
  obtain ⟨x0, hx0U, hvx0⟩ := hA_empty j0
  obtain ⟨x1, hx1U, hvx1⟩ := hA_empty j1
  obtain ⟨x2, hx2U, hvx2⟩ := hA_empty j2
  have hx0_B : x0 ∉ B := (Finset.mem_sdiff.mp hx0U).2
  have hx1_B : x1 ∉ B := (Finset.mem_sdiff.mp hx1U).2
  have hx2_B : x2 ∉ B := (Finset.mem_sdiff.mp hx2U).2
  have hpx0 : p x0 = j0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx0U).1).2
  have hpx1 : p x1 = j1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1U).1).2
  have hpx2 : p x2 = j2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx2U).1).2
  let Tx3a := (U j3).filter (G.Adj v)
  let Tx3b := Tx3a.filter (G.Adj x0)
  let Tx3c := Tx3b.filter (G.Adj x1)
  let Tx3 := Tx3c.filter (G.Adj x2)
  have hTx3 : (0 : ℝ) < (Tx3.card : ℝ) := by
    have h1 := hfa (Finset.filter_subset _ _ : Tx3a ⊆ U j3) hx0_B (hpx0 ▸ h03)
    have h2 := hfa ((Finset.filter_subset _ _ : Tx3b ⊆ Tx3a).trans (Finset.filter_subset _ _))
      hx1_B (hpx1 ▸ h13)
    have h3 := hfa ((Finset.filter_subset _ _ : Tx3c ⊆ Tx3b).trans ((Finset.filter_subset _ _).trans
      (Finset.filter_subset _ _))) hx2_B (hpx2 ▸ h23)
    linarith
  obtain ⟨x3, hx3⟩ := exists_mem_of_real_card_pos hTx3
  simp only [Tx3, Tx3c, Tx3b, Tx3a, Finset.mem_filter] at hx3
  rcases hx3 with ⟨⟨⟨⟨hx3U, hvx3⟩, hx03⟩, hx13⟩, hx23⟩
  have hx3_B : x3 ∉ B := (Finset.mem_sdiff.mp hx3U).2
  have hpx3 : p x3 = j3 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx3U).1).2
  have hsub_erase : ∀ (T : Finset (Fin (4 * m + 1))) (a b : Fin (4 * m + 1)),
      (T.card : ℝ) - 2 ≤ ((T \ {a, b}).card : ℝ) := fun T a b => by
    have h1 : T.card ≤ (T \ {a, b}).card + 2 := by
      have := Finset.card_sdiff_add_card_inter T {a, b}
      have : (T ∩ {a, b}).card ≤ 2 := le_trans (Finset.card_le_card Finset.inter_subset_right)
        (Finset.card_le_two)
      omega
    have h1r : (T.card : ℝ) ≤ ((T \ {a, b}).card : ℝ) + 2 := by exact_mod_cast h1
    linarith
  let Tv0a := (U j0 \ {x0, v}).filter (G.Adj x1)
  let Tv0b := Tv0a.filter (G.Adj x2)
  let Tv0 := Tv0b.filter (G.Adj x3)
  have hTv0 : (0 : ℝ) < (Tv0.card : ℝ) := by
    have h0 := hsub_erase (U j0) x0 v
    have h1 := hfa (Finset.sdiff_subset : U j0 \ {x0, v} ⊆ U j0) hx1_B (hpx1 ▸ h01.symm)
    have h2 := hfa ((Finset.filter_subset _ _ : Tv0a ⊆ U j0 \ {x0, v}).trans Finset.sdiff_subset)
      hx2_B (hpx2 ▸ h02.symm)
    have h3 := hfa ((Finset.filter_subset _ _ : Tv0b ⊆ Tv0a).trans ((Finset.filter_subset _ _).trans
      Finset.sdiff_subset)) hx3_B (hpx3 ▸ h03.symm)
    have := hU j0
    linarith
  obtain ⟨v0, hv0⟩ := exists_mem_of_real_card_pos hTv0
  simp only [Tv0, Tv0b, Tv0a, Finset.mem_filter] at hv0
  rcases hv0 with ⟨⟨⟨hv0_mem, hx1v0⟩, hx2v0⟩, hx3v0⟩
  have hv0U : v0 ∈ U j0 := (Finset.mem_sdiff.mp hv0_mem).1
  have hv0_ne : v0 ≠ x0 ∧ v0 ≠ v := by
    have h := (Finset.mem_sdiff.mp hv0_mem).2
    simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using h
  have hv0_B : v0 ∉ B := (Finset.mem_sdiff.mp hv0U).2
  have hpv0 : p v0 = j0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv0U).1).2
  let Tv1a := (U j1 \ {x1, v}).filter (G.Adj v0)
  let Tv1b := Tv1a.filter (G.Adj x0)
  let Tv1c := Tv1b.filter (G.Adj x2)
  let Tv1 := Tv1c.filter (G.Adj x3)
  have hTv1 : (0 : ℝ) < (Tv1.card : ℝ) := by
    have h0 := hsub_erase (U j1) x1 v
    have h1 := hfa (Finset.sdiff_subset : U j1 \ {x1, v} ⊆ U j1) hv0_B (hpv0 ▸ h01)
    have h2 := hfa ((Finset.filter_subset _ _ : Tv1a ⊆ U j1 \ {x1, v}).trans Finset.sdiff_subset)
      hx0_B (hpx0 ▸ h01)
    have h3 := hfa ((Finset.filter_subset _ _ : Tv1b ⊆ Tv1a).trans ((Finset.filter_subset _ _).trans
      Finset.sdiff_subset)) hx2_B (hpx2 ▸ h12.symm)
    have h4 := hfa ((Finset.filter_subset _ _ : Tv1c ⊆ Tv1b).trans ((Finset.filter_subset _ _).trans
      ((Finset.filter_subset _ _).trans Finset.sdiff_subset))) hx3_B (hpx3 ▸ h13.symm)
    have := hU j1
    linarith
  obtain ⟨v1, hv1⟩ := exists_mem_of_real_card_pos hTv1
  simp only [Tv1, Tv1c, Tv1b, Tv1a, Finset.mem_filter] at hv1
  rcases hv1 with ⟨⟨⟨⟨hv1_mem, hv01⟩, hx0v1⟩, hx2v1⟩, hx3v1⟩
  have hv1U : v1 ∈ U j1 := (Finset.mem_sdiff.mp hv1_mem).1
  have hv1_ne : v1 ≠ x1 ∧ v1 ≠ v := by
    have h := (Finset.mem_sdiff.mp hv1_mem).2
    simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using h
  have hv1_B : v1 ∉ B := (Finset.mem_sdiff.mp hv1U).2
  have hpv1 : p v1 = j1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv1U).1).2
  let Tv2a := (U j2 \ {x2, v}).filter (G.Adj v0)
  let Tv2b := Tv2a.filter (G.Adj v1)
  let Tv2c := Tv2b.filter (G.Adj x0)
  let Tv2d := Tv2c.filter (G.Adj x1)
  let Tv2 := Tv2d.filter (G.Adj x3)
  have hTv2 : (0 : ℝ) < (Tv2.card : ℝ) := by
    have h0 := hsub_erase (U j2) x2 v
    have h1 := hfa (Finset.sdiff_subset : U j2 \ {x2, v} ⊆ U j2) hv0_B (hpv0 ▸ h02)
    have h2 := hfa ((Finset.filter_subset _ _ : Tv2a ⊆ U j2 \ {x2, v}).trans Finset.sdiff_subset)
      hv1_B (hpv1 ▸ h12)
    have h3 := hfa ((Finset.filter_subset _ _ : Tv2b ⊆ Tv2a).trans ((Finset.filter_subset _ _).trans
      Finset.sdiff_subset)) hx0_B (hpx0 ▸ h02)
    have h4 := hfa ((Finset.filter_subset _ _ : Tv2c ⊆ Tv2b).trans ((Finset.filter_subset _ _).trans
      ((Finset.filter_subset _ _).trans Finset.sdiff_subset))) hx1_B (hpx1 ▸ h12)
    have h5 := hfa ((Finset.filter_subset _ _ : Tv2d ⊆ Tv2c).trans ((Finset.filter_subset _ _).trans
      ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans
      Finset.sdiff_subset)))) hx3_B (hpx3 ▸ h23.symm)
    have := hU j2
    linarith
  obtain ⟨v2, hv2⟩ := exists_mem_of_real_card_pos hTv2
  simp only [Tv2, Tv2d, Tv2c, Tv2b, Tv2a, Finset.mem_filter] at hv2
  rcases hv2 with ⟨⟨⟨⟨⟨hv2_mem, hv02⟩, hv12⟩, hx0v2⟩, hx1v2⟩, hx3v2⟩
  have hv2U : v2 ∈ U j2 := (Finset.mem_sdiff.mp hv2_mem).1
  have hv2_ne : v2 ≠ x2 ∧ v2 ≠ v := by
    have h := (Finset.mem_sdiff.mp hv2_mem).2
    simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using h
  have hpv2 : p v2 = j2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv2U).1).2
  have hvv0 : v ≠ v0 := hv0_ne.2.symm
  have hvv1 : v ≠ v1 := hv1_ne.2.symm
  have hvv2 : v ≠ v2 := hv2_ne.2.symm
  have hvx0_ne : v ≠ x0 := fun h => by subst h; exact G.loopless.irrefl _ hvx0
  have hvx1_ne : v ≠ x1 := fun h => by subst h; exact G.loopless.irrefl _ hvx1
  have hvx2_ne : v ≠ x2 := fun h => by subst h; exact G.loopless.irrefl _ hvx2
  have hvx3_ne : v ≠ x3 := fun h => by subst h; exact G.loopless.irrefl _ hvx3
  have hinj : (![v0, v1, v2, x0, x1, x2, v, x3] : Fin 8 → Fin (4 * m + 1)).Injective := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact absurd hab hv0_ne.1
      | exact absurd hab hv0_ne.1.symm
      | exact absurd hab hv1_ne.1
      | exact absurd hab hv1_ne.1.symm
      | exact absurd hab hv2_ne.1
      | exact absurd hab hv2_ne.1.symm
      | exact absurd hab hvv0.symm | exact absurd hab hvv0
      | exact absurd hab hvv1.symm | exact absurd hab hvv1
      | exact absurd hab hvv2.symm | exact absurd hab hvv2
      | exact absurd hab hvx0_ne.symm | exact absurd hab hvx0_ne
      | exact absurd hab hvx1_ne.symm | exact absurd hab hvx1_ne
      | exact absurd hab hvx2_ne.symm | exact absurd hab hvx2_ne
      | exact absurd hab hvx3_ne.symm | exact absurd hab hvx3_ne
      | exact absurd (congrArg p hab) (by simp [hpv0, hpv1, hpv2, hpx0, hpx1, hpx2, hpx3,
          h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm])
  exact hfree ⟨mkFCopy v0 v1 v2 x0 x1 x2 v x3 hinj
    hv01 hv02 hx1v0.symm hx2v0.symm hv12 hx0v1.symm hx2v1.symm hx0v2.symm hx1v2.symm
    hvx0.symm hvx1.symm hvx2.symm
    hx3v0.symm hx3v1.symm hx3v2.symm
    hx03 hx13 hx23 hvx3⟩

private lemma good_parts_init {m : ℕ} (hm : M0 ≤ m)
    (G : SimpleGraph (Fin (4 * m + 1))) [DecidableRel G.Adj]
    (hfree : F.Free G) (hedges : 6 * m ^ 2 + m + 2 ≤ Nat.card G.edgeSet) :
    ∃ (p : Fin (4 * m + 1) → Fin 4) (B : Finset (Fin (4 * m + 1))),
      B = Finset.univ.filter (fun v => (1 / 1000 : ℝ) * (m : ℝ) ≤ (missCross G p v : ℝ)) ∧
      B.card ≤ 5000 ∧
      (∀ j : Fin 4, (0.999 : ℝ) * (m : ℝ) ≤ ((partOf p j \ B).card : ℝ) ∧
        ((partOf p j \ B).card : ℝ) ≤ (1.001 : ℝ) * (m : ℝ)) ∧
      (∀ k : Fin 4, ∀ u ∈ partOf p k \ B, ∀ w ∈ partOf p k \ B, ¬ G.Adj u w) ∧
      (∀ v, (Finset.univ.filter (fun j : Fin 4 => ∀ u ∈ partOf p j \ B, ¬ G.Adj v u)).Nonempty) := by
  have hm100 : (10 : ℝ) ^ 100 ≤ (m : ℝ) := ten_pow_le_real_m hm (by norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  obtain ⟨p, hp_eIn, hp_max⟩ := exists_max_cut_4partition hm G hfree hedges
  have hacc := partition_accounting_le G hedges p
  have h4m_le : 4 * (m : ℝ) ≤ ((10 : ℝ) ^ 8)⁻¹ * (m : ℝ) ^ 2 := by
    rw [mul_comm (((10 : ℝ) ^ 8)⁻¹) _, le_mul_inv_iff₀ (by positivity)]
    have h48 : (4 : ℝ) * (10 : ℝ) ^ 8 ≤ (m : ℝ) :=
      le_trans (by norm_num : (4 : ℝ) * (10 : ℝ) ^ 8 ≤ (10 : ℝ) ^ 100) hm100
    nlinarith only [h48, hm_pos]
  have hsum_sq_nonneg : 0 ≤ ∑ j : Fin 4, (((partOf p j).card : ℝ) - (m : ℝ) - 1 / 4) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have heMiss0 : (eMiss G p : ℝ) ≤ 2 * ((10 : ℝ) ^ 8)⁻¹ * (m : ℝ) ^ 2 := by
    linarith only [hacc, hp_eIn, h4m_le, hsum_sq_nonneg]
  let B : Finset (Fin (4 * m + 1)) :=
    Finset.univ.filter (fun v => (1 / 1000 : ℝ) * (m : ℝ) ≤ (missCross G p v : ℝ))
  have hB0 : (B.card : ℝ) ≤ 2 * ((10 : ℝ) ^ 5)⁻¹ * (m : ℝ) := by
    have h1 : (B.card : ℝ) * ((1 / 1000 : ℝ) * (m : ℝ)) ≤ ∑ v ∈ B, (missCross G p v : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
    have h2 : ∑ v ∈ B, (missCross G p v : ℝ) ≤ (eMiss G p : ℝ) := by
      dsimp only [eMiss]; push_cast
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        Nat.cast_nonneg _
    have h3 : (B.card : ℝ) * ((1 / 1000 : ℝ) * (m : ℝ)) ≤ 2 * ((10 : ℝ) ^ 8)⁻¹ * (m : ℝ) ^ 2 :=
      le_trans h1 (le_trans h2 heMiss0)
    have hdiv : (2 * ((10 : ℝ) ^ 8)⁻¹ * (m : ℝ) ^ 2) =
        (2 * ((10 : ℝ) ^ 5)⁻¹ * (m : ℝ)) * ((1 / 1000 : ℝ) * (m : ℝ)) := by norm_num; ring
    rw [hdiv] at h3
    exact le_of_mul_le_mul_right h3 (by positivity)
  have hpart_bounds : ∀ j : Fin 4,
      (0.9995 : ℝ) * (m : ℝ) ≤ ((partOf p j).card : ℝ) ∧
      ((partOf p j).card : ℝ) ≤ (1.0005 : ℝ) * (m : ℝ) := by
    intro j
    have hsq1 : (((partOf p j).card : ℝ) - (m : ℝ) - 1 / 4) ^ 2 ≤
        ∑ k : Fin 4, (((partOf p k).card : ℝ) - (m : ℝ) - 1 / 4) ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin 4 => (((partOf p k).card : ℝ) - (m : ℝ) - 1 / 4) ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    have hsq2 : (((partOf p j).card : ℝ) - (m : ℝ) - 1 / 4) ^ 2 ≤
        ((0.0002 : ℝ) * (m : ℝ)) ^ 2 := by
      have he0 : 0 ≤ (eMiss G p : ℝ) := Nat.cast_nonneg _
      have hbd : (((partOf p j).card : ℝ) - (m : ℝ) - 1 / 4) ^ 2 ≤
          2 * ((10 : ℝ) ^ 8)⁻¹ * (m : ℝ) ^ 2 := by linarith only [hacc, hp_eIn, h4m_le, hsq1, he0]
      have hnum : 2 * ((10 : ℝ) ^ 8)⁻¹ ≤ (0.0002 : ℝ) ^ 2 := by norm_num
      nlinarith only [hbd, hnum, hm_pos]
    have habs : |((partOf p j).card : ℝ) - (m : ℝ) - 1 / 4| ≤ (0.0002 : ℝ) * (m : ℝ) := by
      have hsq_abs : |((partOf p j).card : ℝ) - (m : ℝ) - 1 / 4| ^ 2 ≤ ((0.0002 : ℝ) * (m : ℝ)) ^ 2 := by
        rwa [sq_abs]
      nlinarith [abs_nonneg (((partOf p j).card : ℝ) - (m : ℝ) - 1 / 4), hm_pos]
    have h1 := (abs_le.mp habs).1
    have h2 := (abs_le.mp habs).2
    constructor <;> linarith [hm100]
  have hU_bounds : ∀ j : Fin 4,
      (0.999 : ℝ) * (m : ℝ) ≤ ((partOf p j \ B).card : ℝ) ∧
      ((partOf p j \ B).card : ℝ) ≤ (1.001 : ℝ) * (m : ℝ) := by
    intro j
    have hlo : (partOf p j).card ≤ (partOf p j \ B).card + B.card := by
      have := Finset.card_sdiff_add_card_inter (partOf p j) B
      have := Finset.card_le_card (Finset.inter_subset_right : partOf p j ∩ B ⊆ B)
      omega
    have hhi : (partOf p j \ B).card ≤ (partOf p j).card := Finset.card_le_card Finset.sdiff_subset
    have hlo_r : ((partOf p j).card : ℝ) ≤ ((partOf p j \ B).card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast hlo
    have hhi_r : ((partOf p j \ B).card : ℝ) ≤ ((partOf p j).card : ℝ) := by exact_mod_cast hhi
    have hB_num : (B.card : ℝ) ≤ (0.0005 : ℝ) * (m : ℝ) := by
      have : 2 * ((10 : ℝ) ^ 5)⁻¹ ≤ 0.0005 := by norm_num
      nlinarith only [hB0, this, hm_pos]
    constructor
    · linarith [(hpart_bounds j).1, hB_num]
    · linarith [(hpart_bounds j).2, hhi_r]
  have hU_indep := U_indep_of_F_free hm G hfree p B rfl (fun k => (hU_bounds k).1)
  let A : Fin (4 * m + 1) → Finset (Fin 4) := fun v =>
    Finset.univ.filter (fun j : Fin 4 => ∀ u ∈ partOf p j \ B, ¬ G.Adj v u)
  have hv_miss_of_empty : ∀ v, ¬ (A v).Nonempty →
      (2.988 : ℝ) * (m : ℝ) ≤ (missCross G p v : ℝ) := by
    intro v hAn
    have hA_ex : ∀ j : Fin 4, ∃ u ∈ partOf p j \ B, G.Adj v u := by
      intro j
      by_contra hnone
      push Not at hnone
      exact hAn ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnone⟩⟩
    have hdeg_sm := A_nonempty_or_small_deg hm G hfree p B rfl (fun k => (hU_bounds k).1) v hA_ex
    have hsum_miss : ∑ j ∈ Finset.univ.erase (p v),
        ((partOf p j \ B).filter (fun u => ¬ G.Adj v u)).card ≤ missCross G p v := by
      have hdisj : ∀ j ∈ Finset.univ.erase (p v), ∀ k ∈ Finset.univ.erase (p v), j ≠ k →
          Disjoint ((partOf p j \ B).filter (fun u => ¬ G.Adj v u))
            ((partOf p k \ B).filter (fun u => ¬ G.Adj v u)) := by
        intro j _ k _ hjk
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [Finset.mem_filter, Finset.mem_sdiff, partOf] at hu1 hu2
        exact hjk (hu1.1.1.2.symm.trans hu2.1.1.2)
      rw [← Finset.card_biUnion hdisj]
      refine Finset.card_le_card ?_
      intro u hu
      simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_filter, Finset.mem_sdiff, partOf] at hu
      rcases hu with ⟨j, hjp, ⟨⟨_, rfl⟩, _⟩, hnadj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hjp, hnadj⟩
    have hsum_miss_r : ∑ j ∈ Finset.univ.erase (p v),
        (((partOf p j \ B).filter (fun u => ¬ G.Adj v u)).card : ℝ) ≤ (missCross G p v : ℝ) := by
      exact_mod_cast hsum_miss
    have hterm_ge : ∀ j : Fin 4,
        (0.996 : ℝ) * (m : ℝ) ≤ (((partOf p j \ B).filter (fun u => ¬ G.Adj v u)).card : ℝ) := by
      intro j
      have hsp : (partOf p j \ B).card = ((partOf p j \ B).filter (G.Adj v)).card +
          ((partOf p j \ B).filter (fun u => ¬ G.Adj v u)).card :=
        (Finset.card_filter_add_card_filter_not (s := partOf p j \ B) (p := G.Adj v)).symm
      have hspr : ((partOf p j \ B).card : ℝ) = (((partOf p j \ B).filter (G.Adj v)).card : ℝ) +
          (((partOf p j \ B).filter (fun u => ¬ G.Adj v u)).card : ℝ) := by exact_mod_cast hsp
      linarith [(hU_bounds j).1, hdeg_sm j]
    have hcard_er : (Finset.univ.erase (p v)).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hsum3 : (3 : ℝ) * ((0.996 : ℝ) * (m : ℝ)) ≤
        ∑ j ∈ Finset.univ.erase (p v),
          (((partOf p j \ B).filter (fun u => ¬ G.Adj v u)).card : ℝ) := by
      calc (3 : ℝ) * ((0.996 : ℝ) * (m : ℝ))
          = ∑ _j ∈ Finset.univ.erase (p v), (0.996 : ℝ) * (m : ℝ) := by
            rw [Finset.sum_const, hcard_er, nsmul_eq_mul]; norm_num
        _ ≤ _ := Finset.sum_le_sum fun j _ => hterm_ge j
    linarith [hsum3, hsum_miss_r]
  have hdegB_le : ∀ v ∈ B, 2 * (degPart G p v (p v) : ℝ) ≤ (1 / 10 : ℝ) * (missCross G p v : ℝ) := by
    intro v hvB
    have hv_miss : (1 / 1000 : ℝ) * (m : ℝ) ≤ (missCross G p v : ℝ) :=
      (Finset.mem_filter.mp hvB).2
    by_cases hAn : (A v).Nonempty
    · obtain ⟨j0, hj0⟩ := hAn
      have hj0_no : ∀ u ∈ partOf p j0 \ B, ¬ G.Adj v u := (Finset.mem_filter.mp hj0).2
      have hdeg_le_j0 : degPart G p v (p v) ≤ degPart G p v j0 := hp_max v j0
      have hsub : Finset.univ.filter (fun u => p u = j0 ∧ G.Adj v u) ⊆ B := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        by_contra huB
        exact hj0_no u (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu.1⟩, huB⟩)
          hu.2
      have hle_B : (degPart G p v (p v) : ℝ) ≤ (B.card : ℝ) := by
        exact_mod_cast le_trans hdeg_le_j0 (Finset.card_le_card hsub)
      have hB_miss : (B.card : ℝ) ≤ (1 / 50 : ℝ) * (missCross G p v : ℝ) := by
        have h1 : 2 * ((10 : ℝ) ^ 5)⁻¹ * (m : ℝ) = (1 / 50 : ℝ) * ((1 / 1000 : ℝ) * (m : ℝ)) := by
          norm_num; ring
        linarith [hB0, hv_miss]
      linarith [hle_B, hB_miss]
    · have hA_ex : ∀ j : Fin 4, ∃ u ∈ partOf p j \ B, G.Adj v u := by
        intro j; by_contra hnone; push Not at hnone
        exact hAn ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnone⟩⟩
      have hdeg_sm := A_nonempty_or_small_deg hm G hfree p B rfl (fun k => (hU_bounds k).1) v hA_ex (p v)
      have hsub : Finset.univ.filter (fun u => p u = p v ∧ G.Adj v u) ⊆
          (partOf p (p v) \ B).filter (G.Adj v) ∪ B := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        by_cases huB : u ∈ B
        · exact Finset.mem_union_right _ huB
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu.1⟩, huB⟩, hu.2⟩)
      have hcard_le : (degPart G p v (p v) : ℝ) ≤
          (((partOf p (p v) \ B).filter (G.Adj v)).card : ℝ) + (B.card : ℝ) := by
        have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        exact_mod_cast this
      have hB_num : (B.card : ℝ) ≤ (0.001 : ℝ) * (m : ℝ) := by
        have : 2 * ((10 : ℝ) ^ 5)⁻¹ ≤ 0.001 := by norm_num
        nlinarith only [hB0, this, hm_pos]
      have hmiss_lo := hv_miss_of_empty v hAn
      linarith [hcard_le, hdeg_sm, hB_num, hmiss_lo]
  have heIn_le_B : eIn G p ≤ 2 * ∑ v ∈ B, degPart G p v (p v) := by
    let E_all : Finset (Fin (4 * m + 1) × Fin (4 * m + 1)) :=
      Finset.univ.filter (fun q => p q.2 = p q.1 ∧ G.Adj q.1 q.2)
    have hE_card : E_all.card = eIn G p :=
      card_prod_filter_eq_sum_left (fun x y => p y = p x ∧ G.Adj x y)
    let E1 := Finset.univ.filter (fun q : Fin (4 * m + 1) × Fin (4 * m + 1) =>
      q.1 ∈ B ∧ p q.2 = p q.1 ∧ G.Adj q.1 q.2)
    let E2 := Finset.univ.filter (fun q : Fin (4 * m + 1) × Fin (4 * m + 1) =>
      q.2 ∈ B ∧ p q.2 = p q.1 ∧ G.Adj q.1 q.2)
    have hE_sub : E_all ⊆ E1 ∪ E2 := by
      intro ⟨x, y⟩ hxy
      simp only [E_all, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      by_cases hxB : x ∈ B
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB, hxy⟩)
      · by_cases hyB : y ∈ B
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB, hxy⟩)
        · exfalso
          exact hU_indep (p x) x (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩, hxB⟩)
            y (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy.1⟩, hyB⟩) hxy.2
    have hE1_card : E1.card = ∑ v ∈ B, degPart G p v (p v) :=
      card_prod_filter_mem_eq_sum B (fun x y => p y = p x ∧ G.Adj x y)
    have hE2_card : E2.card = ∑ v ∈ B, degPart G p v (p v) := by
      have hswap : E2.card = E1.card := by
        refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
        · intro ⟨x, y⟩ hq
          simp only [E1, E2, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact ⟨hq.1, hq.2.1.symm, hq.2.2.symm⟩
        · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ heq
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
        · intro ⟨x, y⟩ hq
          refine ⟨(y, x), ?_, rfl⟩
          simp only [E1, E2, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact ⟨hq.1, hq.2.1.symm, hq.2.2.symm⟩
      rw [hswap, hE1_card]
    have := le_trans (Finset.card_le_card hE_sub) (Finset.card_union_le E1 E2)
    omega
  have heIn_le_eMiss : (eIn G p : ℝ) ≤ (1 / 10 : ℝ) * (eMiss G p : ℝ) := by
    have h1 : (eIn G p : ℝ) ≤ 2 * ∑ v ∈ B, (degPart G p v (p v) : ℝ) := by exact_mod_cast heIn_le_B
    have h2 : 2 * ∑ v ∈ B, (degPart G p v (p v) : ℝ) = ∑ v ∈ B, 2 * (degPart G p v (p v) : ℝ) :=
      Finset.mul_sum _ _ _
    have h3 : ∑ v ∈ B, 2 * (degPart G p v (p v) : ℝ) ≤
        ∑ v ∈ B, (1 / 10 : ℝ) * (missCross G p v : ℝ) := Finset.sum_le_sum hdegB_le
    have h4 : ∑ v ∈ B, (1 / 10 : ℝ) * (missCross G p v : ℝ) ≤ (1 / 10 : ℝ) * (eMiss G p : ℝ) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      dsimp only [eMiss]; push_cast
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        Nat.cast_nonneg _
    linarith
  have heMiss_lin : (eMiss G p : ℝ) ≤ (40 / 9 : ℝ) * (m : ℝ) := by
    linarith [hacc, hsum_sq_nonneg, heIn_le_eMiss]
  have hB_card_le : B.card ≤ 5000 := by
    have h1 : (B.card : ℝ) * ((1 / 1000 : ℝ) * (m : ℝ)) ≤ ∑ v ∈ B, (missCross G p v : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
    have h2 : ∑ v ∈ B, (missCross G p v : ℝ) ≤ (eMiss G p : ℝ) := by
      dsimp only [eMiss]; push_cast
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        Nat.cast_nonneg _
    have h3 : (B.card : ℝ) * ((1 / 1000 : ℝ) * (m : ℝ)) ≤ (5 : ℝ) * (m : ℝ) := by
      linarith [h1, h2, heMiss_lin, hm_pos]
    have h4 : (B.card : ℝ) ≤ (5000 : ℝ) := by nlinarith only [h3, hm_pos]
    exact_mod_cast h4
  have hA_nonempty : ∀ v, (A v).Nonempty := by
    intro v
    by_contra hAn
    have h1 := hv_miss_of_empty v hAn
    have h2 : 2 * (missCross G p v : ℝ) ≤ (eMiss G p : ℝ) := by
      exact_mod_cast two_missCross_le_eMiss G p v
    linarith [h1, h2, heMiss_lin, hm_pos]
  exact ⟨p, B, rfl, hB_card_le, hU_bounds, hU_indep, hA_nonempty⟩

private lemma good_parts_structure {m : ℕ} (hm : M0 ≤ m)
    (G : SimpleGraph (Fin (4 * m + 1))) [DecidableRel G.Adj]
    (hfree : F.Free G) (hedges : 6 * m ^ 2 + m + 2 ≤ Nat.card G.edgeSet) :
    ∃ (p' : Fin (4 * m + 1) → Fin 4) (B : Finset (Fin (4 * m + 1)))
      (A : Fin (4 * m + 1) → Finset (Fin 4)),
      B.card ≤ 5000 ∧
      (∀ v, (A v).Nonempty) ∧
      (∀ v, p' v ∈ A v) ∧
      (∀ v ∉ B, A v = {p' v}) ∧
      (∀ v j, j ∈ A v ↔ ∀ u ∈ partOf p' j \ B, ¬ G.Adj v u) ∧
      (∀ j : Fin 4, (0.999 : ℝ) * (m : ℝ) ≤ ((partOf p' j \ B).card : ℝ) ∧
        ((partOf p' j \ B).card : ℝ) ≤ (1.001 : ℝ) * (m : ℝ)) ∧
      (∀ v, ∀ u ∈ partOf p' (p' v) \ B, ¬ G.Adj v u) ∧
      (∀ x ∉ B, ∀ j k : Fin 4, j ≠ k → p' x = j →
        (((partOf p' k \ B).filter (fun y => ¬ G.Adj x y)).card : ℝ) < (1 / 1000 : ℝ) * (m : ℝ)) ∧
      (eIn G p' : ℝ) ≤ 5000 ^ 2 ∧
      ∑ v ∈ B, ((Finset.univ.filter (fun u => u ∉ B ∧ p' u ≠ p' v ∧ ¬ G.Adj v u)).card : ℝ) /
        (m : ℝ) ≤ 2.001 := by
  have hm100 : (10 : ℝ) ^ 100 ≤ (m : ℝ) := ten_pow_le_real_m hm (by norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  obtain ⟨p, B, hB_def, hB_card_le, hU_bounds, hU_indep, hA_nonempty⟩ :=
    good_parts_init hm G hfree hedges
  let A : Fin (4 * m + 1) → Finset (Fin 4) := fun v =>
    Finset.univ.filter (fun j : Fin 4 => ∀ u ∈ partOf p j \ B, ¬ G.Adj v u)
  let p' : Fin (4 * m + 1) → Fin 4 := fun v =>
    if hv : v ∈ B then (A v).min' (hA_nonempty v) else p v
  have hp'_mem : ∀ v, p' v ∈ A v := by
    intro v
    by_cases hv : v ∈ B
    · simp only [p', dif_pos hv]
      exact Finset.min'_mem (A v) (hA_nonempty v)
    · simp only [p', dif_neg hv]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu =>
        hU_indep (p v) v (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hv⟩)
          u hu⟩
  have hU_eq : ∀ j : Fin 4, partOf p' j \ B = partOf p j \ B := by
    intro j
    ext v
    simp only [Finset.mem_sdiff, partOf, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hpv, hvB⟩
    · dsimp only [p'] at hpv; rw [dif_neg hvB] at hpv; exact ⟨hpv, hvB⟩
    · dsimp only [p']; rw [dif_neg hvB]; exact ⟨hpv, hvB⟩
  have hA_eq_sing : ∀ v ∉ B, A v = {p' v} := by
    intro v hvB
    ext j
    simp only [Finset.mem_singleton]
    constructor
    · intro hjA
      by_contra hne
      have hpx0 : p v = p' v := by dsimp only [p']; rw [dif_neg hvB]
      have hne' : p v ≠ j := by rw [hpx0]; exact fun h => hne h.symm
      have hfa := filter_adj_card_ge G p hB_def (Finset.Subset.refl (partOf p j \ B)) hvB hne'
      have hno : (partOf p j \ B).filter (G.Adj v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u hu
        exact (Finset.mem_filter.mp hjA).2 u hu
      rw [hno, Finset.card_empty, Nat.cast_zero] at hfa
      linarith [(hU_bounds j).1, hm_pos]
    · rintro rfl; exact hp'_mem v
  have hp'_indep : ∀ v, ∀ u ∈ partOf p' (p' v) \ B, ¬ G.Adj v u := by
    intro v u hu
    rw [hU_eq] at hu
    exact (Finset.mem_filter.mp (hp'_mem v)).2 u hu
  have heIn'_le : (eIn G p' : ℝ) ≤ 5000 ^ 2 := by
    have hsub : Finset.univ.filter (fun q : Fin (4 * m + 1) × Fin (4 * m + 1) =>
        p' q.2 = p' q.1 ∧ G.Adj q.1 q.2) ⊆ B ×ˢ B := by
      intro ⟨x, y⟩ hxy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hxy ⊢
      have hxB : x ∈ B := by
        by_contra h
        exact hp'_indep y x (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.1.symm⟩, h⟩)
          hxy.2.symm
      have hyB : y ∈ B := by
        by_contra h
        exact hp'_indep x y (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.1⟩, h⟩)
          hxy.2
      exact ⟨hxB, hyB⟩
    have hcard_eIn : (Finset.univ.filter (fun q : Fin (4 * m + 1) × Fin (4 * m + 1) =>
        p' q.2 = p' q.1 ∧ G.Adj q.1 q.2)).card = eIn G p' :=
      card_prod_filter_eq_sum_left (fun x y => p' y = p' x ∧ G.Adj x y)
    have hle : eIn G p' ≤ B.card * B.card := by
      rw [← hcard_eIn, ← Finset.card_product]
      exact Finset.card_le_card hsub
    have hle_r : (eIn G p' : ℝ) ≤ (B.card : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast hle
    have hB_r : (B.card : ℝ) ≤ 5000 := by exact_mod_cast hB_card_le
    nlinarith [hle_r, hB_r, show (0 : ℝ) ≤ (B.card : ℝ) by positivity]
  have hsum_c : ∑ v ∈ B,
      ((Finset.univ.filter (fun u => u ∉ B ∧ p' u ≠ p' v ∧ ¬ G.Adj v u)).card : ℝ) / (m : ℝ) ≤
      2.001 := by
    let S_all := Finset.univ.filter (fun q : Fin (4 * m + 1) × Fin (4 * m + 1) =>
      p' q.2 ≠ p' q.1 ∧ ¬ G.Adj q.1 q.2)
    let S1 := Finset.univ.filter (fun q : Fin (4 * m + 1) × Fin (4 * m + 1) =>
      q.1 ∈ B ∧ q.2 ∉ B ∧ p' q.2 ≠ p' q.1 ∧ ¬ G.Adj q.1 q.2)
    let S2 := Finset.univ.filter (fun q : Fin (4 * m + 1) × Fin (4 * m + 1) =>
      q.2 ∈ B ∧ q.1 ∉ B ∧ p' q.1 ≠ p' q.2 ∧ ¬ G.Adj q.2 q.1)
    have hdisj12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1.2.1 h2.1
    have hsub12 : S1 ∪ S2 ⊆ S_all := by
      intro ⟨x, y⟩ hxy
      rcases Finset.mem_union.mp hxy with h1 | h2
      · simp only [S1, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
        exact h1.2.2
      · simp only [S2, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at h2 ⊢
        exact ⟨h2.2.2.1.symm, fun hadj => h2.2.2.2 hadj.symm⟩
    have hS1_card : S1.card =
        ∑ v ∈ B, (Finset.univ.filter (fun u => u ∉ B ∧ p' u ≠ p' v ∧ ¬ G.Adj v u)).card :=
      card_prod_filter_mem_eq_sum B (fun v u => u ∉ B ∧ p' u ≠ p' v ∧ ¬ G.Adj v u)
    have hS2_card : S2.card =
        ∑ v ∈ B, (Finset.univ.filter (fun u => u ∉ B ∧ p' u ≠ p' v ∧ ¬ G.Adj v u)).card := by
      have hswap : S2.card = S1.card := by
        refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
        · intro ⟨x, y⟩ hq
          simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact hq
        · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ heq
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
        · intro ⟨x, y⟩ hq
          refine ⟨(y, x), ?_, rfl⟩
          simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact hq
      rw [hswap, hS1_card]
    have hSall_card : S_all.card = eMiss G p' :=
      card_prod_filter_eq_sum_left (fun x y => p' y ≠ p' x ∧ ¬ G.Adj x y)
    have h2sum : 2 * ∑ v ∈ B,
        ((Finset.univ.filter (fun u => u ∉ B ∧ p' u ≠ p' v ∧ ¬ G.Adj v u)).card : ℝ) ≤
        (eMiss G p' : ℝ) := by
      have hnat : S1.card + S2.card ≤ S_all.card := by
        rw [← Finset.card_union_of_disjoint hdisj12]
        exact Finset.card_le_card hsub12
      rw [hS1_card, hS2_card, hSall_card] at hnat
      exact_mod_cast (by omega : 2 * ∑ v ∈ B,
        (Finset.univ.filter (fun u => u ∉ B ∧ p' u ≠ p' v ∧ ¬ G.Adj v u)).card ≤ eMiss G p')
    have hacc' := partition_accounting_le G hedges p'
    have hsum_sq' : 0 ≤ ∑ j : Fin 4, (((partOf p' j).card : ℝ) - (m : ℝ) - 1 / 4) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have heMiss' : (eMiss G p' : ℝ) ≤ 4 * (m : ℝ) + 5000 ^ 2 := by linarith [hacc', hsum_sq', heIn'_le]
    have hdiv : (∑ v ∈ B, ((Finset.univ.filter (fun u => u ∉ B ∧ p' u ≠ p' v ∧ ¬ G.Adj v u)).card : ℝ) /
        (m : ℝ)) = (∑ v ∈ B, ((Finset.univ.filter (fun u => u ∉ B ∧ p' u ≠ p' v ∧ ¬ G.Adj v u)).card : ℝ)) /
        (m : ℝ) := (Finset.sum_div _ _ _).symm
    rw [hdiv, div_le_iff₀ hm_pos]
    have h5000 : (5000 : ℝ) ^ 2 ≤ 0.002 * (m : ℝ) := by linarith [hm100]
    linarith [h2sum, heMiss', h5000]
  refine ⟨p', B, A, hB_card_le, hA_nonempty, hp'_mem, hA_eq_sing, ?_, ?_, hp'_indep, ?_, heIn'_le, hsum_c⟩
  · intro v j; rw [hU_eq]; simp [A]
  · intro j; rw [hU_eq]; exact hU_bounds j
  · intro x hx j k hjk hpx
    rw [hU_eq]
    have hpx0 : p x = j := by dsimp only [p'] at hpx; rw [dif_neg hx] at hpx; exact hpx
    exact good_nonnbrs_lt G p hB_def hx hjk hpx0

end PartitionStructure

section DeficitLemma

private lemma good_filter_ge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p' : Fin n → Fin 4) (B : Finset (Fin n)) {γm : ℝ}
    (hnon : ∀ x ∉ B, ∀ j k : Fin 4, j ≠ k → p' x = j →
      (((partOf p' k \ B).filter (fun y => ¬ G.Adj x y)).card : ℝ) < γm)
    {T : Finset (Fin n)} {k : Fin 4} (hT : T ⊆ partOf p' k \ B)
    {x : Fin n} (hx : x ∉ B) (hpx : p' x ≠ k) :
    (T.card : ℝ) - γm < ((T.filter (G.Adj x)).card : ℝ) := by
  have hlt := hnon x hx (p' x) k hpx rfl
  have hnon' : ((T.filter (fun y => ¬ G.Adj x y)).card : ℝ) < γm :=
    lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hT)) hlt
  have hsplit : T.card = (T.filter (G.Adj x)).card + (T.filter (fun y => ¬ G.Adj x y)).card :=
    (Finset.card_filter_add_card_filter_not (s := T) (p := fun y => G.Adj x y)).symm
  have hsplit_r : (T.card : ℝ) = ((T.filter (G.Adj x)).card : ℝ) +
      ((T.filter (fun y => ¬ G.Adj x y)).card : ℝ) := by exact_mod_cast hsplit
  linarith

private lemma sub_erase_one_ge {α : Type*} [DecidableEq α] (T : Finset α) (a : α) :
    (T.card : ℝ) - 1 ≤ ((T \ {a}).card : ℝ) := by
  have h1 : T.card ≤ (T \ {a}).card + 1 := by
    have := Finset.card_sdiff_add_card_inter T {a}
    have : (T ∩ {a}).card ≤ 1 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (by simp)
    omega
  have h1r : (T.card : ℝ) ≤ ((T \ {a}).card : ℝ) + 1 := by exact_mod_cast h1
  linarith

private lemma filter_and_adj_ge {α : Type*} {G : SimpleGraph α} [DecidableRel G.Adj]
    (T : Finset α) (a : α) :
    (T.card : ℝ) - ((T.filter (fun y => ¬ G.Adj a y)).card : ℝ) ≤ ((T.filter (G.Adj a)).card : ℝ) := by
  have hsplit : T.card = (T.filter (G.Adj a)).card + (T.filter (fun y => ¬ G.Adj a y)).card :=
    (Finset.card_filter_add_card_filter_not (s := T) (p := fun y => G.Adj a y)).symm
  have hsplit_r : (T.card : ℝ) = ((T.filter (G.Adj a)).card : ℝ) +
      ((T.filter (fun y => ¬ G.Adj a y)).card : ℝ) := by exact_mod_cast hsplit
  linarith

private lemma no_edge_mycielski_strong {m : ℕ} (hm : M0 ≤ m)
    (G : SimpleGraph (Fin (4 * m + 1))) [DecidableRel G.Adj] (hfree : F.Free G)
    (p' : Fin (4 * m + 1) → Fin 4) (B : Finset (Fin (4 * m + 1)))
    (hU : ∀ k : Fin 4, (0.999 : ℝ) * (m : ℝ) ≤ ((partOf p' k \ B).card : ℝ))
    (hnon : ∀ x ∉ B, ∀ j k : Fin 4, j ≠ k → p' x = j →
      (((partOf p' k \ B).filter (fun y => ¬ G.Adj x y)).card : ℝ) < (1 / 1000 : ℝ) * (m : ℝ))
    {u w : Fin (4 * m + 1)} (hu : u ∈ B) (hw : w ∈ B) (huw_adj : G.Adj u w)
    {j0 j1 j2 j3 : Fin 4}
    (h01 : j0 ≠ j1) (h02 : j0 ≠ j2) (h03 : j0 ≠ j3)
    (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h23 : j2 ≠ j3)
    {w1 w2 : Fin (4 * m + 1)}
    (hw1U : w1 ∈ partOf p' j1 \ B) (hww1 : G.Adj w w1)
    (hw2U : w2 ∈ partOf p' j2 \ B) (hww2 : G.Adj w w2)
    (hcn3 : (0.003 : ℝ) * (m : ℝ) ≤ (((partOf p' j3 \ B).filter (fun z => G.Adj u z ∧ G.Adj w z)).card : ℝ))
    (hdeg1 : (0.004 : ℝ) * (m : ℝ) ≤ (((partOf p' j1 \ B).filter (G.Adj u)).card : ℝ))
    (hdeg2 : (0.004 : ℝ) * (m : ℝ) ≤ (((partOf p' j2 \ B).filter (G.Adj u)).card : ℝ)) :
    False := by
  have hm100 : (10 : ℝ) ^ 100 ≤ (m : ℝ) := ten_pow_le_real_m hm (by norm_num)
  let U := fun k => partOf p' k \ B
  have hfa : ∀ {T : Finset (Fin (4 * m + 1))} {k : Fin 4} {x : Fin (4 * m + 1)},
      T ⊆ U k → x ∉ B → p' x ≠ k →
      (T.card : ℝ) - (1 / 1000 : ℝ) * (m : ℝ) < ((T.filter (G.Adj x)).card : ℝ) :=
    fun hT hx hpx => good_filter_ge G p' B hnon hT hx hpx
  have hw1_B : w1 ∉ B := (Finset.mem_sdiff.mp hw1U).2
  have hw2_B : w2 ∉ B := (Finset.mem_sdiff.mp hw2U).2
  have hpw1 : p' w1 = j1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw1U).1).2
  have hpw2 : p' w2 = j2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw2U).1).2
  let T7a := (U j3).filter (fun z => G.Adj u z ∧ G.Adj w z)
  let T7b := T7a.filter (G.Adj w1)
  let T7 := T7b.filter (G.Adj w2)
  have hT7 : (0 : ℝ) < (T7.card : ℝ) := by
    have h1 := hfa (Finset.filter_subset _ _ : T7a ⊆ U j3) hw1_B (hpw1 ▸ h13)
    have h2 := hfa ((Finset.filter_subset _ _ : T7b ⊆ T7a).trans (Finset.filter_subset _ _))
      hw2_B (hpw2 ▸ h23)
    linarith
  obtain ⟨v7, hv7⟩ := exists_mem_of_real_card_pos hT7
  simp only [T7, T7b, T7a, Finset.mem_filter] at hv7
  rcases hv7 with ⟨⟨⟨hv7U, ⟨huv7, hwv7⟩⟩, hw1v7⟩, hw2v7⟩
  have hv7_B : v7 ∉ B := (Finset.mem_sdiff.mp hv7U).2
  have hpv7 : p' v7 = j3 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv7U).1).2
  let T0a := (U j1).filter (G.Adj u) \ {w1}
  let T0b := T0a.filter (G.Adj w2)
  let T0 := T0b.filter (G.Adj v7)
  have hT0 : (0 : ℝ) < (T0.card : ℝ) := by
    have h0 := sub_erase_one_ge ((U j1).filter (G.Adj u)) w1
    have hT0a_sub : T0a ⊆ U j1 := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
    have h1 := hfa hT0a_sub hw2_B (hpw2 ▸ h12.symm)
    have h2 := hfa ((Finset.filter_subset _ _ : T0b ⊆ T0a).trans hT0a_sub) hv7_B (hpv7 ▸ h13.symm)
    linarith
  obtain ⟨v0, hv0⟩ := exists_mem_of_real_card_pos hT0
  simp only [T0, T0b, T0a, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton] at hv0
  rcases hv0 with ⟨⟨⟨⟨hv0U, huv0⟩, hv0w1⟩, hw2v0⟩, hv7v0⟩
  have hv0_B : v0 ∉ B := (Finset.mem_sdiff.mp hv0U).2
  have hpv0 : p' v0 = j1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv0U).1).2
  let T1a := (U j2).filter (G.Adj u) \ {w2}
  let T1b := T1a.filter (G.Adj v0)
  let T1c := T1b.filter (G.Adj w1)
  let T1 := T1c.filter (G.Adj v7)
  have hT1 : (0 : ℝ) < (T1.card : ℝ) := by
    have h0 := sub_erase_one_ge ((U j2).filter (G.Adj u)) w2
    have hT1a_sub : T1a ⊆ U j2 := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
    have h1 := hfa hT1a_sub hv0_B (hpv0 ▸ h12)
    have h2 := hfa ((Finset.filter_subset _ _ : T1b ⊆ T1a).trans hT1a_sub) hw1_B (hpw1 ▸ h12)
    have h3 := hfa ((Finset.filter_subset _ _ : T1c ⊆ T1b).trans ((Finset.filter_subset _ _).trans
      hT1a_sub)) hv7_B (hpv7 ▸ h23.symm)
    linarith
  obtain ⟨v1, hv1⟩ := exists_mem_of_real_card_pos hT1
  simp only [T1, T1c, T1b, T1a, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton] at hv1
  rcases hv1 with ⟨⟨⟨⟨⟨hv1U, huv1⟩, hv1w2⟩, hv01⟩, hw1v1⟩, hv7v1⟩
  have hv1_B : v1 ∉ B := (Finset.mem_sdiff.mp hv1U).2
  have hpv1 : p' v1 = j2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv1U).1).2
  let T2a := (U j0).filter (G.Adj v0)
  let T2b := T2a.filter (G.Adj v1)
  let T2c := T2b.filter (G.Adj w1)
  let T2d := T2c.filter (G.Adj w2)
  let T2 := T2d.filter (G.Adj v7)
  have hT2 : (0 : ℝ) < (T2.card : ℝ) := by
    have h1 := hfa (Finset.Subset.refl _) hv0_B (hpv0 ▸ h01.symm)
    have h2 := hfa (Finset.filter_subset _ _ : T2a ⊆ U j0) hv1_B (hpv1 ▸ h02.symm)
    have h3 := hfa ((Finset.filter_subset _ _ : T2b ⊆ T2a).trans (Finset.filter_subset _ _))
      hw1_B (hpw1 ▸ h01.symm)
    have h4 := hfa ((Finset.filter_subset _ _ : T2c ⊆ T2b).trans ((Finset.filter_subset _ _).trans
      (Finset.filter_subset _ _))) hw2_B (hpw2 ▸ h02.symm)
    have h5 := hfa ((Finset.filter_subset _ _ : T2d ⊆ T2c).trans ((Finset.filter_subset _ _).trans
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))) hv7_B (hpv7 ▸ h03.symm)
    have := hU j0
    linarith
  obtain ⟨v2, hv2⟩ := exists_mem_of_real_card_pos hT2
  simp only [T2, T2d, T2c, T2b, T2a, Finset.mem_filter] at hv2
  rcases hv2 with ⟨⟨⟨⟨⟨hv2U, hv02⟩, hv12⟩, hw1v2⟩, hw2v2⟩, hv7v2⟩
  have hv2_B : v2 ∉ B := (Finset.mem_sdiff.mp hv2U).2
  have hpv2 : p' v2 = j0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv2U).1).2
  have huw : u ≠ w := fun h => by subst h; exact G.loopless.irrefl _ huw_adj
  have hinj : (![v0, v1, v2, w1, w2, u, w, v7] : Fin 8 → Fin (4 * m + 1)).Injective := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp at hab <;> first
      | rfl
      | exact absurd hab hv0w1 | exact absurd hab.symm hv0w1
      | exact absurd hab hv1w2 | exact absurd hab.symm hv1w2
      | exact absurd hab huw | exact absurd hab huw.symm
      | exact absurd hab (fun h => hv0_B (h ▸ hu)) | exact absurd hab (fun h => hv0_B (h.symm ▸ hu))
      | exact absurd hab (fun h => hv0_B (h ▸ hw)) | exact absurd hab (fun h => hv0_B (h.symm ▸ hw))
      | exact absurd hab (fun h => hv1_B (h ▸ hu)) | exact absurd hab (fun h => hv1_B (h.symm ▸ hu))
      | exact absurd hab (fun h => hv1_B (h ▸ hw)) | exact absurd hab (fun h => hv1_B (h.symm ▸ hw))
      | exact absurd hab (fun h => hv2_B (h ▸ hu)) | exact absurd hab (fun h => hv2_B (h.symm ▸ hu))
      | exact absurd hab (fun h => hv2_B (h ▸ hw)) | exact absurd hab (fun h => hv2_B (h.symm ▸ hw))
      | exact absurd hab (fun h => hw1_B (h ▸ hu)) | exact absurd hab (fun h => hw1_B (h.symm ▸ hu))
      | exact absurd hab (fun h => hw1_B (h ▸ hw)) | exact absurd hab (fun h => hw1_B (h.symm ▸ hw))
      | exact absurd hab (fun h => hw2_B (h ▸ hu)) | exact absurd hab (fun h => hw2_B (h.symm ▸ hu))
      | exact absurd hab (fun h => hw2_B (h ▸ hw)) | exact absurd hab (fun h => hw2_B (h.symm ▸ hw))
      | exact absurd hab (fun h => hv7_B (h ▸ hu)) | exact absurd hab (fun h => hv7_B (h.symm ▸ hu))
      | exact absurd hab (fun h => hv7_B (h ▸ hw)) | exact absurd hab (fun h => hv7_B (h.symm ▸ hw))
      | exact absurd (congrArg p' hab) (by simp [hpv0, hpv1, hpv2, hpw1, hpw2, hpv7,
          h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm])
  exact hfree ⟨mkFCopy v0 v1 v2 w1 w2 u w v7 hinj
    hv01 hv02 hw2v0.symm huv0.symm hv12 hw1v1.symm huv1.symm hw1v2.symm hw2v2.symm
    hww1.symm hww2.symm huw_adj
    hv7v0.symm hv7v1.symm hv7v2.symm hw1v7 hw2v7 huv7 hwv7⟩

private lemma no_B2_pair_mycielski {m : ℕ} (hm : M0 ≤ m)
    (G : SimpleGraph (Fin (4 * m + 1))) [DecidableRel G.Adj] (hfree : F.Free G)
    (p' : Fin (4 * m + 1) → Fin 4) (B : Finset (Fin (4 * m + 1)))
    (hnon : ∀ x ∉ B, ∀ j k : Fin 4, j ≠ k → p' x = j →
      (((partOf p' k \ B).filter (fun y => ¬ G.Adj x y)).card : ℝ) < (1 / 1000 : ℝ) * (m : ℝ))
    {w ua ub : Fin (4 * m + 1)} (hw : w ∈ B) (hua : ua ∈ B) (hub : ub ∈ B)
    (hwua : w ≠ ua) (hwub : w ≠ ub) (huab : ua ≠ ub)
    (hadj_wa : G.Adj w ua) (hadj_wb : G.Adj w ub)
    {ja jb jc jd : Fin 4}
    (hab : ja ≠ jb) (hac : ja ≠ jc) (had : ja ≠ jd)
    (hbc : jb ≠ jc) (hbd : jb ≠ jd) (hcd : jc ≠ jd)
    {v5 : Fin (4 * m + 1)} (hv5U : v5 ∈ partOf p' jc \ B) (hwv5 : G.Adj w v5)
    (hcn_d : (0.002 : ℝ) * (m : ℝ) ≤
      (((partOf p' jd \ B).filter (fun z => G.Adj w z ∧ G.Adj ua z ∧ G.Adj ub z)).card : ℝ))
    (hdeg_a : (0.003 : ℝ) * (m : ℝ) ≤ (((partOf p' ja \ B).filter (G.Adj ub)).card : ℝ))
    (hdeg_b : (0.004 : ℝ) * (m : ℝ) ≤ (((partOf p' jb \ B).filter (G.Adj ua)).card : ℝ))
    (hcn_c : (0.004 : ℝ) * (m : ℝ) ≤
      (((partOf p' jc \ B).filter (fun z => G.Adj ua z ∧ G.Adj ub z)).card : ℝ)) :
    False := by
  have hm100 : (10 : ℝ) ^ 100 ≤ (m : ℝ) := ten_pow_le_real_m hm (by norm_num)
  let U := fun k => partOf p' k \ B
  have hfa : ∀ {T : Finset (Fin (4 * m + 1))} {k : Fin 4} {x : Fin (4 * m + 1)},
      T ⊆ U k → x ∉ B → p' x ≠ k →
      (T.card : ℝ) - (1 / 1000 : ℝ) * (m : ℝ) < ((T.filter (G.Adj x)).card : ℝ) :=
    fun hT hx hpx => good_filter_ge G p' B hnon hT hx hpx
  have hv5_B : v5 ∉ B := (Finset.mem_sdiff.mp hv5U).2
  have hpv5 : p' v5 = jc := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv5U).1).2
  let T7a := (U jd).filter (fun z => G.Adj w z ∧ G.Adj ua z ∧ G.Adj ub z)
  let T7 := T7a.filter (G.Adj v5)
  have hT7 : (0 : ℝ) < (T7.card : ℝ) := by
    have h1 := hfa (Finset.filter_subset _ _ : T7a ⊆ U jd) hv5_B (hpv5 ▸ hcd)
    linarith
  obtain ⟨v7, hv7⟩ := exists_mem_of_real_card_pos hT7
  simp only [T7, T7a, Finset.mem_filter] at hv7
  rcases hv7 with ⟨⟨hv7U, hwv7, huav7, hubv7⟩, hv5v7⟩
  have hv7_B : v7 ∉ B := (Finset.mem_sdiff.mp hv7U).2
  have hpv7 : p' v7 = jd := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv7U).1).2
  let T0a := (U ja).filter (G.Adj ub)
  let T0b := T0a.filter (G.Adj v5)
  let T0 := T0b.filter (G.Adj v7)
  have hT0 : (0 : ℝ) < (T0.card : ℝ) := by
    have h1 := hfa (Finset.filter_subset _ _ : T0a ⊆ U ja) hv5_B (hpv5 ▸ hac.symm)
    have h2 := hfa ((Finset.filter_subset _ _ : T0b ⊆ T0a).trans (Finset.filter_subset _ _))
      hv7_B (hpv7 ▸ had.symm)
    linarith
  obtain ⟨v0, hv0⟩ := exists_mem_of_real_card_pos hT0
  simp only [T0, T0b, T0a, Finset.mem_filter] at hv0
  rcases hv0 with ⟨⟨⟨hv0U, hubv0⟩, hv5v0⟩, hv7v0⟩
  have hv0_B : v0 ∉ B := (Finset.mem_sdiff.mp hv0U).2
  have hpv0 : p' v0 = ja := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv0U).1).2
  let T1a := (U jb).filter (G.Adj ua)
  let T1b := T1a.filter (G.Adj v0)
  let T1c := T1b.filter (G.Adj v5)
  let T1 := T1c.filter (G.Adj v7)
  have hT1 : (0 : ℝ) < (T1.card : ℝ) := by
    have h1 := hfa (Finset.filter_subset _ _ : T1a ⊆ U jb) hv0_B (hpv0 ▸ hab)
    have h2 := hfa ((Finset.filter_subset _ _ : T1b ⊆ T1a).trans (Finset.filter_subset _ _))
      hv5_B (hpv5 ▸ hbc.symm)
    have h3 := hfa ((Finset.filter_subset _ _ : T1c ⊆ T1b).trans ((Finset.filter_subset _ _).trans
      (Finset.filter_subset _ _))) hv7_B (hpv7 ▸ hbd.symm)
    linarith
  obtain ⟨v1, hv1⟩ := exists_mem_of_real_card_pos hT1
  simp only [T1, T1c, T1b, T1a, Finset.mem_filter] at hv1
  rcases hv1 with ⟨⟨⟨⟨hv1U, huav1⟩, hv01⟩, hv5v1⟩, hv7v1⟩
  have hv1_B : v1 ∉ B := (Finset.mem_sdiff.mp hv1U).2
  have hpv1 : p' v1 = jb := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv1U).1).2
  let T2a := (U jc).filter (fun z => G.Adj ua z ∧ G.Adj ub z) \ {v5}
  let T2b := T2a.filter (G.Adj v0)
  let T2c := T2b.filter (G.Adj v1)
  let T2 := T2c.filter (G.Adj v7)
  have hT2 : (0 : ℝ) < (T2.card : ℝ) := by
    have h0 := sub_erase_one_ge ((U jc).filter (fun z => G.Adj ua z ∧ G.Adj ub z)) v5
    have hT2a_sub : T2a ⊆ U jc := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
    have h1 := hfa hT2a_sub hv0_B (hpv0 ▸ hac)
    have h2 := hfa ((Finset.filter_subset _ _ : T2b ⊆ T2a).trans hT2a_sub) hv1_B (hpv1 ▸ hbc)
    have h3 := hfa ((Finset.filter_subset _ _ : T2c ⊆ T2b).trans ((Finset.filter_subset _ _).trans
      hT2a_sub)) hv7_B (hpv7 ▸ hcd.symm)
    linarith
  obtain ⟨v2, hv2⟩ := exists_mem_of_real_card_pos hT2
  simp only [T2, T2c, T2b, T2a, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton] at hv2
  rcases hv2 with ⟨⟨⟨⟨⟨hv2U, ⟨huav2, hubv2⟩⟩, hv25⟩, hv02⟩, hv12⟩, hv7v2⟩
  have hv2_B : v2 ∉ B := (Finset.mem_sdiff.mp hv2U).2
  have hpv2 : p' v2 = jc := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv2U).1).2
  have hinj : (![v0, v1, v2, ua, ub, v5, w, v7] : Fin 8 → Fin (4 * m + 1)).Injective := by
    intro a b hEq
    fin_cases a <;> fin_cases b <;> dsimp at hEq <;> first
      | rfl
      | exact absurd hEq hv25 | exact absurd hEq.symm hv25
      | exact absurd hEq hwua | exact absurd hEq hwua.symm
      | exact absurd hEq hwub | exact absurd hEq hwub.symm
      | exact absurd hEq huab | exact absurd hEq huab.symm
      | exact absurd hEq (fun h => hv0_B (h ▸ hw)) | exact absurd hEq (fun h => hv0_B (h.symm ▸ hw))
      | exact absurd hEq (fun h => hv0_B (h ▸ hua)) | exact absurd hEq (fun h => hv0_B (h.symm ▸ hua))
      | exact absurd hEq (fun h => hv0_B (h ▸ hub)) | exact absurd hEq (fun h => hv0_B (h.symm ▸ hub))
      | exact absurd hEq (fun h => hv1_B (h ▸ hw)) | exact absurd hEq (fun h => hv1_B (h.symm ▸ hw))
      | exact absurd hEq (fun h => hv1_B (h ▸ hua)) | exact absurd hEq (fun h => hv1_B (h.symm ▸ hua))
      | exact absurd hEq (fun h => hv1_B (h ▸ hub)) | exact absurd hEq (fun h => hv1_B (h.symm ▸ hub))
      | exact absurd hEq (fun h => hv2_B (h ▸ hw)) | exact absurd hEq (fun h => hv2_B (h.symm ▸ hw))
      | exact absurd hEq (fun h => hv2_B (h ▸ hua)) | exact absurd hEq (fun h => hv2_B (h.symm ▸ hua))
      | exact absurd hEq (fun h => hv2_B (h ▸ hub)) | exact absurd hEq (fun h => hv2_B (h.symm ▸ hub))
      | exact absurd hEq (fun h => hv5_B (h ▸ hw)) | exact absurd hEq (fun h => hv5_B (h.symm ▸ hw))
      | exact absurd hEq (fun h => hv5_B (h ▸ hua)) | exact absurd hEq (fun h => hv5_B (h.symm ▸ hua))
      | exact absurd hEq (fun h => hv5_B (h ▸ hub)) | exact absurd hEq (fun h => hv5_B (h.symm ▸ hub))
      | exact absurd hEq (fun h => hv7_B (h ▸ hw)) | exact absurd hEq (fun h => hv7_B (h.symm ▸ hw))
      | exact absurd hEq (fun h => hv7_B (h ▸ hua)) | exact absurd hEq (fun h => hv7_B (h.symm ▸ hua))
      | exact absurd hEq (fun h => hv7_B (h ▸ hub)) | exact absurd hEq (fun h => hv7_B (h.symm ▸ hub))
      | exact absurd (congrArg p' hEq) (by simp [hpv0, hpv1, hpv2, hpv5, hpv7,
          hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm])
  exact hfree ⟨mkFCopy v0 v1 v2 ua ub v5 w v7 hinj
    hv01 hv02 hubv0.symm hv5v0.symm hv12 huav1.symm hv5v1.symm huav2.symm hubv2.symm
    hadj_wa.symm hadj_wb.symm hwv5.symm
    hv7v0.symm hv7v1.symm hv7v2.symm huav7 hubv7 hv5v7 hwv7⟩

private lemma no_B2_triple_mycielski {m : ℕ} (hm : M0 ≤ m)
    (G : SimpleGraph (Fin (4 * m + 1))) [DecidableRel G.Adj] (hfree : F.Free G)
    (p' : Fin (4 * m + 1) → Fin 4) (B : Finset (Fin (4 * m + 1)))
    (hU : ∀ k : Fin 4, (0.999 : ℝ) * (m : ℝ) ≤ ((partOf p' k \ B).card : ℝ))
    (hnon : ∀ x ∉ B, ∀ j k : Fin 4, j ≠ k → p' x = j →
      (((partOf p' k \ B).filter (fun y => ¬ G.Adj x y)).card : ℝ) < (1 / 1000 : ℝ) * (m : ℝ))
    {w ua ub uc : Fin (4 * m + 1)} (hw : w ∈ B) (hua : ua ∈ B) (hub : ub ∈ B) (huc : uc ∈ B)
    (hwua : w ≠ ua) (hwub : w ≠ ub) (hwuc : w ≠ uc)
    (huab : ua ≠ ub) (huac : ua ≠ uc) (hubc : ub ≠ uc)
    (hadj_wa : G.Adj w ua) (hadj_wb : G.Adj w ub) (hadj_wc : G.Adj w uc)
    {ja jb jc jd : Fin 4}
    (hab : ja ≠ jb) (hac : ja ≠ jc) (had : ja ≠ jd)
    (hbc : jb ≠ jc) (hbd : jb ≠ jd) (hcd : jc ≠ jd)
    (hmiss : ∀ (z : Fin (4 * m + 1)) (k : Fin 4),
      (z = w ∧ k = jd ∨ z = ua ∧ k = jd ∨ z = ub ∧ k = jd ∨ z = uc ∧ k = jd ∨
       z = ub ∧ k = ja ∨ z = uc ∧ k = ja ∨ z = ua ∧ k = jb ∨ z = uc ∧ k = jb ∨
       z = ua ∧ k = jc ∨ z = ub ∧ k = jc) →
      (((partOf p' k \ B).filter (fun y => ¬ G.Adj z y)).card : ℝ) ≤ (0.005 : ℝ) * (m : ℝ)) :
    False := by
  have hm100 : (10 : ℝ) ^ 100 ≤ (m : ℝ) := ten_pow_le_real_m hm (by norm_num)
  let U := fun k => partOf p' k \ B
  have hfa : ∀ {T : Finset (Fin (4 * m + 1))} {k : Fin 4} {x : Fin (4 * m + 1)},
      T ⊆ U k → x ∉ B → p' x ≠ k →
      (T.card : ℝ) - (1 / 1000 : ℝ) * (m : ℝ) < ((T.filter (G.Adj x)).card : ℝ) :=
    fun hT hx hpx => good_filter_ge G p' B hnon hT hx hpx
  have hfilt : ∀ {T : Finset (Fin (4 * m + 1))} {k : Fin 4} {z : Fin (4 * m + 1)},
      T ⊆ U k →
      (((U k).filter (fun y => ¬ G.Adj z y)).card : ℝ) ≤ (0.005 : ℝ) * (m : ℝ) →
      (T.card : ℝ) - (0.005 : ℝ) * (m : ℝ) ≤ ((T.filter (G.Adj z)).card : ℝ) := by
    intro T k z hT hz
    have h1 := filter_and_adj_ge (G := G) T z
    have h2 : ((T.filter (fun y => ¬ G.Adj z y)).card : ℝ) ≤
        (((U k).filter (fun y => ¬ G.Adj z y)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hT)
    linarith
  let T7a := (U jd).filter (G.Adj w)
  let T7b := T7a.filter (G.Adj ua)
  let T7c := T7b.filter (G.Adj ub)
  let T7 := T7c.filter (G.Adj uc)
  have hT7 : (0 : ℝ) < (T7.card : ℝ) := by
    have h1 := hfilt (Finset.Subset.refl (U jd)) (hmiss w jd (Or.inl ⟨rfl, rfl⟩))
    have h2 := hfilt (Finset.filter_subset _ _ : T7a ⊆ U jd) (hmiss ua jd (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have h3 := hfilt ((Finset.filter_subset _ _ : T7b ⊆ T7a).trans (Finset.filter_subset _ _))
      (hmiss ub jd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have h4 := hfilt ((Finset.filter_subset _ _ : T7c ⊆ T7b).trans ((Finset.filter_subset _ _).trans
      (Finset.filter_subset _ _))) (hmiss uc jd (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    linarith only [h1, h2, h3, h4, hU jd, hm100]
  obtain ⟨v7, hv7⟩ := exists_mem_of_real_card_pos hT7
  simp only [T7, T7c, T7b, T7a, Finset.mem_filter] at hv7
  rcases hv7 with ⟨⟨⟨⟨hv7U, hwv7⟩, huav7⟩, hubv7⟩, hucv7⟩
  have hv7_B : v7 ∉ B := (Finset.mem_sdiff.mp hv7U).2
  have hpv7 : p' v7 = jd := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv7U).1).2
  let T0a := (U ja).filter (G.Adj ub)
  let T0b := T0a.filter (G.Adj uc)
  let T0 := T0b.filter (G.Adj v7)
  have hT0 : (0 : ℝ) < (T0.card : ℝ) := by
    have h1 := hfilt (Finset.Subset.refl (U ja))
      (hmiss ub ja (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    have h2 := hfilt (Finset.filter_subset _ _ : T0a ⊆ U ja)
      (hmiss uc ja (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
    have h3 := hfa ((Finset.filter_subset _ _ : T0b ⊆ T0a).trans (Finset.filter_subset _ _))
      hv7_B (hpv7 ▸ had.symm)
    linarith only [h1, h2, h3, hU ja, hm100]
  obtain ⟨v0, hv0⟩ := exists_mem_of_real_card_pos hT0
  simp only [T0, T0b, T0a, Finset.mem_filter] at hv0
  rcases hv0 with ⟨⟨⟨hv0U, hubv0⟩, hucv0⟩, hv7v0⟩
  have hv0_B : v0 ∉ B := (Finset.mem_sdiff.mp hv0U).2
  have hpv0 : p' v0 = ja := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv0U).1).2
  let T1a := (U jb).filter (G.Adj ua)
  let T1b := T1a.filter (G.Adj uc)
  let T1c := T1b.filter (G.Adj v0)
  let T1 := T1c.filter (G.Adj v7)
  have hT1 : (0 : ℝ) < (T1.card : ℝ) := by
    have h1 := hfilt (Finset.Subset.refl (U jb))
      (hmiss ua jb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
    have h2 := hfilt (Finset.filter_subset _ _ : T1a ⊆ U jb)
      (hmiss uc jb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))
    have h3 := hfa ((Finset.filter_subset _ _ : T1b ⊆ T1a).trans (Finset.filter_subset _ _))
      hv0_B (hpv0 ▸ hab)
    have h4 := hfa ((Finset.filter_subset _ _ : T1c ⊆ T1b).trans ((Finset.filter_subset _ _).trans
      (Finset.filter_subset _ _))) hv7_B (hpv7 ▸ hbd.symm)
    linarith only [h1, h2, h3, h4, hU jb, hm100]
  obtain ⟨v1, hv1⟩ := exists_mem_of_real_card_pos hT1
  simp only [T1, T1c, T1b, T1a, Finset.mem_filter] at hv1
  rcases hv1 with ⟨⟨⟨⟨hv1U, huav1⟩, hucv1⟩, hv01⟩, hv7v1⟩
  have hv1_B : v1 ∉ B := (Finset.mem_sdiff.mp hv1U).2
  have hpv1 : p' v1 = jb := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv1U).1).2
  let T2a := (U jc).filter (G.Adj ua)
  let T2b := T2a.filter (G.Adj ub)
  let T2c := T2b.filter (G.Adj v0)
  let T2d := T2c.filter (G.Adj v1)
  let T2 := T2d.filter (G.Adj v7)
  have hT2 : (0 : ℝ) < (T2.card : ℝ) := by
    have h1 := hfilt (Finset.Subset.refl (U jc))
      (hmiss ua jc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))
    have h2 := hfilt (Finset.filter_subset _ _ : T2a ⊆ U jc)
      (hmiss ub jc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))))
    have h3 := hfa ((Finset.filter_subset _ _ : T2b ⊆ T2a).trans (Finset.filter_subset _ _))
      hv0_B (hpv0 ▸ hac)
    have h4 := hfa ((Finset.filter_subset _ _ : T2c ⊆ T2b).trans ((Finset.filter_subset _ _).trans
      (Finset.filter_subset _ _))) hv1_B (hpv1 ▸ hbc)
    have h5 := hfa ((Finset.filter_subset _ _ : T2d ⊆ T2c).trans ((Finset.filter_subset _ _).trans
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))) hv7_B (hpv7 ▸ hcd.symm)
    linarith only [h1, h2, h3, h4, h5, hU jc, hm100]
  obtain ⟨v2, hv2⟩ := exists_mem_of_real_card_pos hT2
  simp only [T2, T2d, T2c, T2b, T2a, Finset.mem_filter] at hv2
  rcases hv2 with ⟨⟨⟨⟨⟨hv2U, huav2⟩, hubv2⟩, hv02⟩, hv12⟩, hv7v2⟩
  have hv2_B : v2 ∉ B := (Finset.mem_sdiff.mp hv2U).2
  have hpv2 : p' v2 = jc := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv2U).1).2
  have hinj : (![v0, v1, v2, ua, ub, uc, w, v7] : Fin 8 → Fin (4 * m + 1)).Injective := by
    intro a b hEq
    fin_cases a <;> fin_cases b <;> dsimp at hEq <;> first
      | rfl
      | exact absurd hEq hwua | exact absurd hEq hwua.symm
      | exact absurd hEq hwub | exact absurd hEq hwub.symm
      | exact absurd hEq hwuc | exact absurd hEq hwuc.symm
      | exact absurd hEq huab | exact absurd hEq huab.symm
      | exact absurd hEq huac | exact absurd hEq huac.symm
      | exact absurd hEq hubc | exact absurd hEq hubc.symm
      | exact absurd hEq (fun h => hv0_B (h ▸ hw)) | exact absurd hEq (fun h => hv0_B (h.symm ▸ hw))
      | exact absurd hEq (fun h => hv0_B (h ▸ hua)) | exact absurd hEq (fun h => hv0_B (h.symm ▸ hua))
      | exact absurd hEq (fun h => hv0_B (h ▸ hub)) | exact absurd hEq (fun h => hv0_B (h.symm ▸ hub))
      | exact absurd hEq (fun h => hv0_B (h ▸ huc)) | exact absurd hEq (fun h => hv0_B (h.symm ▸ huc))
      | exact absurd hEq (fun h => hv1_B (h ▸ hw)) | exact absurd hEq (fun h => hv1_B (h.symm ▸ hw))
      | exact absurd hEq (fun h => hv1_B (h ▸ hua)) | exact absurd hEq (fun h => hv1_B (h.symm ▸ hua))
      | exact absurd hEq (fun h => hv1_B (h ▸ hub)) | exact absurd hEq (fun h => hv1_B (h.symm ▸ hub))
      | exact absurd hEq (fun h => hv1_B (h ▸ huc)) | exact absurd hEq (fun h => hv1_B (h.symm ▸ huc))
      | exact absurd hEq (fun h => hv2_B (h ▸ hw)) | exact absurd hEq (fun h => hv2_B (h.symm ▸ hw))
      | exact absurd hEq (fun h => hv2_B (h ▸ hua)) | exact absurd hEq (fun h => hv2_B (h.symm ▸ hua))
      | exact absurd hEq (fun h => hv2_B (h ▸ hub)) | exact absurd hEq (fun h => hv2_B (h.symm ▸ hub))
      | exact absurd hEq (fun h => hv2_B (h ▸ huc)) | exact absurd hEq (fun h => hv2_B (h.symm ▸ huc))
      | exact absurd hEq (fun h => hv7_B (h ▸ hw)) | exact absurd hEq (fun h => hv7_B (h.symm ▸ hw))
      | exact absurd hEq (fun h => hv7_B (h ▸ hua)) | exact absurd hEq (fun h => hv7_B (h.symm ▸ hua))
      | exact absurd hEq (fun h => hv7_B (h ▸ hub)) | exact absurd hEq (fun h => hv7_B (h.symm ▸ hub))
      | exact absurd hEq (fun h => hv7_B (h ▸ huc)) | exact absurd hEq (fun h => hv7_B (h.symm ▸ huc))
      | exact absurd (congrArg p' hEq) (by simp [hpv0, hpv1, hpv2, hpv7,
          hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm])
  exact hfree ⟨mkFCopy v0 v1 v2 ua ub uc w v7 hinj
    hv01 hv02 hubv0.symm hucv0.symm hv12 huav1.symm hucv1.symm huav2.symm hubv2.symm
    hadj_wa.symm hadj_wb.symm hadj_wc.symm
    hv7v0.symm hv7v1.symm hv7v2.symm huav7 hubv7 hucv7 hwv7⟩

private lemma cn2_ge {α : Type*} [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (T : Finset α) (u w : α) :
    (T.card : ℝ) - ((T.filter (fun z => ¬ G.Adj u z)).card : ℝ) -
      ((T.filter (fun z => ¬ G.Adj w z)).card : ℝ) ≤
      ((T.filter (fun z => G.Adj u z ∧ G.Adj w z)).card : ℝ) := by
  have hsub : T ⊆ T.filter (fun z => G.Adj u z ∧ G.Adj w z) ∪
      (T.filter (fun z => ¬ G.Adj u z) ∪ T.filter (fun z => ¬ G.Adj w z)) := by
    intro z hz
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have h1 : T.card ≤ (T.filter (fun z => G.Adj u z ∧ G.Adj w z)).card +
      (T.filter (fun z => ¬ G.Adj u z)).card + (T.filter (fun z => ¬ G.Adj w z)).card := by
    have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have := Finset.card_union_le (T.filter (fun z => ¬ G.Adj u z)) (T.filter (fun z => ¬ G.Adj w z))
    omega
  have h1r : (T.card : ℝ) ≤ ((T.filter (fun z => G.Adj u z ∧ G.Adj w z)).card : ℝ) +
      ((T.filter (fun z => ¬ G.Adj u z)).card : ℝ) + ((T.filter (fun z => ¬ G.Adj w z)).card : ℝ) := by
    exact_mod_cast h1
  linarith

private lemma cn3_ge {α : Type*} [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (T : Finset α) (w ua ub : α) :
    (T.card : ℝ) - ((T.filter (fun z => ¬ G.Adj w z)).card : ℝ) -
      ((T.filter (fun z => ¬ G.Adj ua z)).card : ℝ) -
      ((T.filter (fun z => ¬ G.Adj ub z)).card : ℝ) ≤
      ((T.filter (fun z => G.Adj w z ∧ G.Adj ua z ∧ G.Adj ub z)).card : ℝ) := by
  have hsub : T ⊆ T.filter (fun z => G.Adj w z ∧ G.Adj ua z ∧ G.Adj ub z) ∪
      (T.filter (fun z => ¬ G.Adj w z) ∪
        (T.filter (fun z => ¬ G.Adj ua z) ∪ T.filter (fun z => ¬ G.Adj ub z))) := by
    intro z hz
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have h1 : T.card ≤ (T.filter (fun z => G.Adj w z ∧ G.Adj ua z ∧ G.Adj ub z)).card +
      (T.filter (fun z => ¬ G.Adj w z)).card +
      (T.filter (fun z => ¬ G.Adj ua z)).card +
      (T.filter (fun z => ¬ G.Adj ub z)).card := by
    have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have := Finset.card_union_le (T.filter (fun z => ¬ G.Adj w z))
      (T.filter (fun z => ¬ G.Adj ua z) ∪ T.filter (fun z => ¬ G.Adj ub z))
    have := Finset.card_union_le (T.filter (fun z => ¬ G.Adj ua z)) (T.filter (fun z => ¬ G.Adj ub z))
    omega
  have h1r : (T.card : ℝ) ≤ ((T.filter (fun z => G.Adj w z ∧ G.Adj ua z ∧ G.Adj ub z)).card : ℝ) +
      ((T.filter (fun z => ¬ G.Adj w z)).card : ℝ) +
      ((T.filter (fun z => ¬ G.Adj ua z)).card : ℝ) +
      ((T.filter (fun z => ¬ G.Adj ub z)).card : ℝ) := by
    exact_mod_cast h1
  linarith

private lemma fourth_color_eq {a b c d x : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hxa : x ≠ a) : x = b ∨ x = c ∨ x = d := by omega

private lemma four_colors_complement_two {a b : Fin 4} (hab : a ≠ b) :
    ∃ c d : Fin 4, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl hab
    | exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩

private lemma quad_ge_0995 {x : ℝ} (hlo : 0.995 ≤ x) (hhi : x ≤ 2.001) :
    4.979 ≤ x * (6 - x) := by
  nlinarith [show (x - 0.995) * (2.001 - x) ≥ 0 by nlinarith]

private lemma quad_ge_0999 {x : ℝ} (hlo : 0.999 ≤ x) (hhi : x ≤ 2.001) :
    4.995 ≤ x * (6 - x) := by
  nlinarith [show (x - 0.999) * (2.001 - x) ≥ 0 by nlinarith]

private lemma quad_add_ge_0995 {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hlo : 0.995 ≤ x + y) (hhi : x + y ≤ 2.001) :
    4.979 ≤ x * (6 - x) + y * (6 - y) := by
  have hid : x * (6 - x) + y * (6 - y) = (x + y) * (6 - (x + y)) + 2 * x * y := by ring
  have hq := quad_ge_0995 hlo hhi
  nlinarith

private lemma exists_deficit_subset {m : ℕ} (hm : M0 ≤ m)
    (G : SimpleGraph (Fin (4 * m + 1))) [DecidableRel G.Adj]
    (hfree : F.Free G) (hnotcol : ¬ G.Colorable 4)
    (p' : Fin (4 * m + 1) → Fin 4) (B : Finset (Fin (4 * m + 1)))
    (A : Fin (4 * m + 1) → Finset (Fin 4))
    (hAne : ∀ v, (A v).Nonempty) (hp'A : ∀ v, p' v ∈ A v) (hAsing : ∀ v ∉ B, A v = {p' v})
    (hA_iff : ∀ v j, j ∈ A v ↔ ∀ u ∈ partOf p' j \ B, ¬ G.Adj v u)
    (hU : ∀ j : Fin 4, (0.999 : ℝ) * (m : ℝ) ≤ ((partOf p' j \ B).card : ℝ) ∧
      ((partOf p' j \ B).card : ℝ) ≤ (1.001 : ℝ) * (m : ℝ))
    (hp'indep : ∀ v, ∀ u ∈ partOf p' (p' v) \ B, ¬ G.Adj v u)
    (hnon : ∀ x ∉ B, ∀ j k : Fin 4, j ≠ k → p' x = j →
      (((partOf p' k \ B).filter (fun y => ¬ G.Adj x y)).card : ℝ) < (1 / 1000 : ℝ) * (m : ℝ))
    (hsum_c : ∑ v ∈ B,
      ((Finset.univ.filter (fun u => u ∉ B ∧ p' u ≠ p' v ∧ ¬ G.Adj v u)).card : ℝ) / (m : ℝ) ≤
      2.001) :
    ∃ S : Finset (Fin (4 * m + 1)), S ⊆ B ∧ S.card ≤ 3 ∧
      (9.5 : ℝ) ≤ ∑ v ∈ S,
        (((Finset.univ.filter (fun u => u ∉ B ∧ p' u ≠ p' v ∧ ¬ G.Adj v u)).card : ℝ) / (m : ℝ)) *
          (6 - ((Finset.univ.filter (fun u => u ∉ B ∧ p' u ≠ p' v ∧ ¬ G.Adj v u)).card : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have := ten_pow_le_real_m hm (by norm_num : 10 ≤ 500)
    positivity
  let Mset := fun v => Finset.univ.filter (fun u => u ∉ B ∧ p' u ≠ p' v ∧ ¬ G.Adj v u)
  let c : Fin (4 * m + 1) → ℝ := fun v => ((Mset v).card : ℝ) / (m : ℝ)
  have hc_nonneg : ∀ v, 0 ≤ c v := fun v => div_nonneg (Nat.cast_nonneg _) hm_pos.le
  have hc_le_sum : ∀ v ∈ B, c v ≤ 2.001 := fun v hv =>
    le_trans (Finset.single_le_sum (fun u _ => hc_nonneg u) hv) hsum_c
  have hmiss_sub_M : ∀ v (k : Fin 4), k ≠ p' v →
      (partOf p' k \ B).filter (fun y => ¬ G.Adj v y) ⊆ Mset v := by
    intro v k hkv y hy
    simp only [Finset.mem_filter, Finset.mem_sdiff, partOf, Finset.mem_univ, true_and, Mset] at hy ⊢
    exact ⟨hy.1.2, by rw [hy.1.1]; exact hkv, hy.2⟩
  have hdisj_U : ∀ v (j k : Fin 4), j ≠ k →
      Disjoint ((partOf p' j \ B).filter (fun y => ¬ G.Adj v y))
        ((partOf p' k \ B).filter (fun y => ¬ G.Adj v y)) := by
    intro v j k hjk
    rw [Finset.disjoint_left]; intro y h1 h2
    simp only [Finset.mem_filter, Finset.mem_sdiff, partOf] at h1 h2
    exact hjk (h1.1.1.2.symm.trans h2.1.1.2)
  have hdisj_U0 : ∀ (j k : Fin 4), j ≠ k →
      Disjoint (partOf p' j \ B) (partOf p' k \ B) := by
    intro j k hjk
    rw [Finset.disjoint_left]; intro y h1 h2
    simp only [Finset.mem_sdiff, partOf, Finset.mem_filter] at h1 h2
    exact hjk (h1.1.2.symm.trans h2.1.2)
  have hmiss_le_c : ∀ v (k : Fin 4), k ≠ p' v →
      (((partOf p' k \ B).filter (fun y => ¬ G.Adj v y)).card : ℝ) ≤ c v * (m : ℝ) := by
    intro v k hkv
    have h1 : (((partOf p' k \ B).filter (fun y => ¬ G.Adj v y)).card : ℝ) ≤ ((Mset v).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (hmiss_sub_M v k hkv)
    have heq : c v * (m : ℝ) = ((Mset v).card : ℝ) := by
      dsimp only [c]; field_simp
    linarith
  have hU_mem_c : ∀ v (k : Fin 4), k ∈ A v → k ≠ p' v → (0.999 : ℝ) ≤ c v := by
    intro v k hkA hkv
    have hsub : partOf p' k \ B ⊆ Mset v := by
      intro y hy
      have hn : ¬ G.Adj v y := (hA_iff v k).mp hkA y hy
      exact hmiss_sub_M v k hkv (Finset.mem_filter.mpr ⟨hy, hn⟩)
    have h1 : ((partOf p' k \ B).card : ℝ) ≤ ((Mset v).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 : (0.999 : ℝ) * (m : ℝ) ≤ c v * (m : ℝ) := by
      have heq : c v * (m : ℝ) = ((Mset v).card : ℝ) := by dsimp only [c]; field_simp
      linarith [(hU k).1, h1, heq]
    exact le_of_mul_le_mul_right h2 hm_pos
  have hU_two_c : ∀ v (k1 k2 : Fin 4), k1 ∈ A v → k2 ∈ A v →
      k1 ≠ p' v → k2 ≠ p' v → k1 ≠ k2 → (1.998 : ℝ) ≤ c v := by
    intro v k1 k2 hk1 hk2 hk1v hk2v hk12
    have hsub : (partOf p' k1 \ B) ∪ (partOf p' k2 \ B) ⊆ Mset v := by
      refine Finset.union_subset (fun y hy => ?_) (fun y hy => ?_)
      · exact hmiss_sub_M v k1 hk1v (Finset.mem_filter.mpr ⟨hy, (hA_iff v k1).mp hk1 y hy⟩)
      · exact hmiss_sub_M v k2 hk2v (Finset.mem_filter.mpr ⟨hy, (hA_iff v k2).mp hk2 y hy⟩)
    have hcard : (partOf p' k1 \ B).card + (partOf p' k2 \ B).card ≤ (Mset v).card := by
      rw [← Finset.card_union_of_disjoint (hdisj_U0 k1 k2 hk12)]
      exact Finset.card_le_card hsub
    have hcard_r : ((partOf p' k1 \ B).card : ℝ) + ((partOf p' k2 \ B).card : ℝ) ≤
        c v * (m : ℝ) := by
      have heq : c v * (m : ℝ) = ((Mset v).card : ℝ) := by dsimp only [c]; field_simp
      rw [heq]; exact_mod_cast hcard
    have h2 : (1.998 : ℝ) * (m : ℝ) ≤ c v * (m : ℝ) := by
      linarith [(hU k1).1, (hU k2).1, hcard_r]
    exact le_of_mul_le_mul_right h2 hm_pos
  let B1 := B.filter (fun v => (A v).card = 1)
  let B2 := B.filter (fun v => 2 ≤ (A v).card)
  have hB1_sub : B1 ⊆ B := Finset.filter_subset _ _
  have hB2_sub : B2 ⊆ B := Finset.filter_subset _ _
  have hB_split : ∀ v ∈ B, v ∈ B1 ∨ v ∈ B2 := by
    intro v hv
    have hpos : 1 ≤ (A v).card := Finset.card_pos.mpr (hAne v)
    by_cases h1 : (A v).card = 1
    · exact Or.inl (Finset.mem_filter.mpr ⟨hv, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hv, by omega⟩)
  have hB1_sing : ∀ v ∈ B1, A v = {p' v} := by
    intro v hv
    have hcard1 : (A v).card = 1 := (Finset.mem_filter.mp hv).2
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
    have hp_in : p' v ∈ ({a} : Finset (Fin 4)) := ha ▸ hp'A v
    rw [Finset.mem_singleton] at hp_in
    rw [ha, hp_in]
  by_cases hB2_ge2 : 2 ≤ B2.card
  · obtain ⟨w1, hw1, w2, hw2, hw12⟩ := Finset.one_lt_card.mp hB2_ge2
    have hw1B : w1 ∈ B := hB2_sub hw1
    have hw2B : w2 ∈ B := hB2_sub hw2
    have hw1_c : 0.999 ≤ c w1 := by
      have h2 : 1 < (A w1).card := by have := (Finset.mem_filter.mp hw1).2; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
      by_cases haw : a = p' w1
      · exact hU_mem_c w1 b hb (by rw [← haw]; exact hab.symm)
      · exact hU_mem_c w1 a ha haw
    have hw2_c : 0.999 ≤ c w2 := by
      have h2 : 1 < (A w2).card := by have := (Finset.mem_filter.mp hw2).2; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
      by_cases haw : a = p' w2
      · exact hU_mem_c w2 b hb (by rw [← haw]; exact hab.symm)
      · exact hU_mem_c w2 a ha haw
    refine ⟨{w1, w2}, ?_, ?_, ?_⟩
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · exact le_trans Finset.card_le_two (by decide)
    · rw [Finset.sum_pair hw12]
      have q1 := quad_ge_0999 hw1_c (hc_le_sum w1 hw1B)
      have q2 := quad_ge_0999 hw2_c (hc_le_sum w2 hw2B)
      linarith
  · by_cases hB1_adj : ∃ u ∈ B1, ∃ w ∈ B1, G.Adj u w ∧ A u = A w
    · obtain ⟨u, hu1, w, hw1, huw_adj, hAuw⟩ := hB1_adj
      have huB : u ∈ B := hB1_sub hu1
      have hwB : w ∈ B := hB1_sub hw1
      have huw : u ≠ w := fun h => by subst h; exact G.loopless.irrefl _ huw_adj
      let j0 := p' u
      have hAu : A u = {j0} := hB1_sing u hu1
      have hAw : A w = {p' w} := hB1_sing w hw1
      have hpw_eq : p' w = j0 := by
        have : p' w ∈ ({j0} : Finset (Fin 4)) := by rw [← hAu, hAuw]; exact hp'A w
        simpa using this
      obtain ⟨j1, j2, j3, h10, h20, h30, h12, h13, h23⟩ := @four_distinct_colors_of j0
      have h_cu_ge : ∀ x y : Fin (4 * m + 1), x ∈ B → y ∈ B → G.Adj x y →
          p' x = j0 → A y = {j0} → 0.995 ≤ c x := by
        intro x y hxB hyB hxy hpx hAy
        have hpy : p' y = j0 := by
          have : p' y ∈ ({j0} : Finset (Fin 4)) := hAy ▸ hp'A y
          simpa using this
        have hxy_ne : x ≠ y := fun h => by subst h; exact G.loopless.irrefl _ hxy
        by_contra hlt
        push Not at hlt
        have hdeg_ge : ∀ k : Fin 4, k ≠ j0 →
            (0.004 : ℝ) * (m : ℝ) ≤ (((partOf p' k \ B).filter (G.Adj x)).card : ℝ) := by
          intro k hkj
          have hm_le := hmiss_le_c x k (hpx ▸ hkj)
          have hfa := filter_and_adj_ge (G := G) (partOf p' k \ B) x
          have hcx : c x * (m : ℝ) < (0.995 : ℝ) * (m : ℝ) := mul_lt_mul_of_pos_right hlt hm_pos
          linarith [(hU k).1, hm_le, hfa, hcx]
        have hy_nbr : ∀ k : Fin 4, k ≠ j0 → ∃ yk ∈ partOf p' k \ B, G.Adj y yk := by
          intro k hkj
          by_contra hnone; push Not at hnone
          have hkAy : k ∈ A y := (hA_iff y k).mpr hnone
          rw [hAy, Finset.mem_singleton] at hkAy
          exact hkj hkAy
        obtain ⟨w1, hw1U, hyw1⟩ := hy_nbr j1 h10
        obtain ⟨w2, hw2U, hyw2⟩ := hy_nbr j2 h20
        obtain ⟨w3, hw3U, hyw3⟩ := hy_nbr j3 h30
        have hcn_lt : ∀ k : Fin 4, k ≠ j0 →
            (((partOf p' k \ B).filter (fun z => G.Adj x z ∧ G.Adj y z)).card : ℝ) <
              (0.003 : ℝ) * (m : ℝ) := by
          intro k hkj
          by_contra hge; push Not at hge
          have hwhich : k = j1 ∨ k = j2 ∨ k = j3 :=
            fourth_color_eq h10.symm h20.symm h30.symm h12 h13 h23 hkj
          rcases hwhich with rfl | rfl | rfl
          · exact no_edge_mycielski_strong hm G hfree p' B (fun a => (hU a).1) hnon hxB hyB hxy
              h20.symm h30.symm h10.symm h23 h12.symm h13.symm
              hw2U hyw2 hw3U hyw3 hge (hdeg_ge j2 h20) (hdeg_ge j3 h30)
          · exact no_edge_mycielski_strong hm G hfree p' B (fun a => (hU a).1) hnon hxB hyB hxy
              h10.symm h30.symm h20.symm h13 h12 h23.symm
              hw1U hyw1 hw3U hyw3 hge (hdeg_ge j1 h10) (hdeg_ge j3 h30)
          · exact no_edge_mycielski_strong hm G hfree p' B (fun a => (hU a).1) hnon hxB hyB hxy
              h10.symm h20.symm h30.symm h12 h13 h23
              hw1U hyw1 hw2U hyw2 hge (hdeg_ge j1 h10) (hdeg_ge j2 h20)
        have hsum_pair : ∀ k : Fin 4, k ≠ j0 →
            (0.996 : ℝ) * (m : ℝ) <
              (((partOf p' k \ B).filter (fun z => ¬ G.Adj x z)).card : ℝ) +
              (((partOf p' k \ B).filter (fun z => ¬ G.Adj y z)).card : ℝ) := by
          intro k hkj
          have h1 := cn2_ge (G := G) (partOf p' k \ B) x y
          have h2 := hcn_lt k hkj
          linarith [(hU k).1]
        have hmx : ∑ k ∈ ({j1, j2, j3} : Finset (Fin 4)),
            (((partOf p' k \ B).filter (fun z => ¬ G.Adj x z)).card : ℝ) ≤ (Mset x).card := by
          have hsub : ({j1, j2, j3} : Finset (Fin 4)).biUnion
              (fun k => (partOf p' k \ B).filter (fun z => ¬ G.Adj x z)) ⊆ Mset x := by
            intro z hz
            simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with ⟨k, hk, hzk⟩
            have hkj : k ≠ p' x := by rw [hpx]; rcases hk with rfl | rfl | rfl <;> assumption
            exact hmiss_sub_M x k hkj hzk
          have hcard := Finset.card_biUnion (s := ({j1, j2, j3} : Finset (Fin 4)))
            (t := fun k => (partOf p' k \ B).filter (fun z => ¬ G.Adj x z)) (by
              intro a _ b _ hab; rw [Function.onFun]; exact hdisj_U x a b hab)
          have hle : ∑ k ∈ ({j1, j2, j3} : Finset (Fin 4)),
              ((partOf p' k \ B).filter (fun z => ¬ G.Adj x z)).card ≤ (Mset x).card := by
            rw [← hcard]; exact Finset.card_le_card hsub
          exact_mod_cast hle
        have hmy : ∑ k ∈ ({j1, j2, j3} : Finset (Fin 4)),
            (((partOf p' k \ B).filter (fun z => ¬ G.Adj y z)).card : ℝ) ≤ (Mset y).card := by
          have hsub : ({j1, j2, j3} : Finset (Fin 4)).biUnion
              (fun k => (partOf p' k \ B).filter (fun z => ¬ G.Adj y z)) ⊆ Mset y := by
            intro z hz
            simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with ⟨k, hk, hzk⟩
            have hkj : k ≠ p' y := by rw [hpy]; rcases hk with rfl | rfl | rfl <;> assumption
            exact hmiss_sub_M y k hkj hzk
          have hcard := Finset.card_biUnion (s := ({j1, j2, j3} : Finset (Fin 4)))
            (t := fun k => (partOf p' k \ B).filter (fun z => ¬ G.Adj y z)) (by
              intro a _ b _ hab; rw [Function.onFun]; exact hdisj_U y a b hab)
          have hle : ∑ k ∈ ({j1, j2, j3} : Finset (Fin 4)),
              ((partOf p' k \ B).filter (fun z => ¬ G.Adj y z)).card ≤ (Mset y).card := by
            rw [← hcard]; exact Finset.card_le_card hsub
          exact_mod_cast hle
        have hsum3 : (3 : ℝ) * ((0.996 : ℝ) * (m : ℝ)) < ((Mset x).card : ℝ) + ((Mset y).card : ℝ) := by
          have h1 := hsum_pair j1 h10
          have h2 := hsum_pair j2 h20
          have h3 := hsum_pair j3 h30
          rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
            Finset.sum_singleton] at hmx hmy
          linarith
        have hcxcy : c x + c y ≤ 2.001 := by
          have hpair : c x + c y = ∑ v ∈ ({x, y} : Finset (Fin (4 * m + 1))), c v := by
            rw [Finset.sum_pair hxy_ne]
          rw [hpair]
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hc_nonneg v) hsum_c
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> assumption
        have heqx : c x * (m : ℝ) = ((Mset x).card : ℝ) := by dsimp only [c]; field_simp
        have heqy : c y * (m : ℝ) = ((Mset y).card : ℝ) := by dsimp only [c]; field_simp
        nlinarith only [hsum3, hcxcy, heqx, heqy, hm_pos]
      have hcu : 0.995 ≤ c u := h_cu_ge u w huB hwB huw_adj rfl (by rw [← hAuw]; exact hAu)
      have hcw : 0.995 ≤ c w := h_cu_ge w u hwB huB huw_adj.symm hpw_eq hAu
      refine ⟨{u, w}, ?_, ?_, ?_⟩
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · exact le_trans Finset.card_le_two (by decide)
      · rw [Finset.sum_pair huw]
        have q1 := quad_ge_0995 hcu (hc_le_sum u huB)
        have q2 := quad_ge_0995 hcw (hc_le_sum w hwB)
        linarith
    · have hproper : ∀ x y, x ∉ B2 → y ∉ B2 → G.Adj x y → p' x ≠ p' y := by
        intro x y hxB2 hyB2 hxy hpeq
        by_cases hxB : x ∈ B
        · by_cases hyB : y ∈ B
          · have hx1 : x ∈ B1 := (hB_split x hxB).resolve_right hxB2
            have hy1 : y ∈ B1 := (hB_split y hyB).resolve_right hyB2
            have hAeq : A x = A y := by rw [hB1_sing x hx1, hB1_sing y hy1, hpeq]
            exact hB1_adj ⟨x, hx1, y, hy1, hxy, hAeq⟩
          · exact hp'indep x y (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ y, hpeq.symm⟩, hyB⟩) hxy
        · exact hp'indep y x (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ x, hpeq⟩, hxB⟩) hxy.symm
      by_cases hB2_0 : B2.card = 0
      · have hB2_empty : B2 = ∅ := Finset.card_eq_zero.mp hB2_0
        exfalso
        apply hnotcol
        refine ⟨SimpleGraph.Coloring.mk p' fun hxy => hproper _ _ ?_ ?_ hxy⟩ <;>
          simp [hB2_empty]
      · have hB2_1 : B2.card = 1 := by omega
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hB2_1
        have hwB2 : w ∈ B2 := hw_eq ▸ Finset.mem_singleton_self w
        have hwB : w ∈ B := hB2_sub hwB2
        have hw_A2 : 2 ≤ (A w).card := (Finset.mem_filter.mp hwB2).2
        have hw_witness : ∀ j ∈ A w, ∃ u ∈ B1, G.Adj w u ∧ p' u = j ∧ A u = {j} := by
          intro j hjA
          let q : Fin (4 * m + 1) → Fin 4 := Function.update p' w j
          have hnot : ¬ ∀ x y, G.Adj x y → q x ≠ q y := by
            intro hcol
            exact hnotcol ⟨SimpleGraph.Coloring.mk q fun h => hcol _ _ h⟩
          push Not at hnot
          obtain ⟨x, y, hxy, hqxy⟩ := hnot
          have hxy_w : x = w ∨ y = w := by
            by_contra hneither
            push Not at hneither
            have hxB2 : x ∉ B2 := by rw [hw_eq, Finset.mem_singleton]; exact hneither.1
            have hyB2 : y ∉ B2 := by rw [hw_eq, Finset.mem_singleton]; exact hneither.2
            have hq_eq : p' x = p' y := by
              simpa [q, Function.update_of_ne hneither.1, Function.update_of_ne hneither.2] using hqxy
            exact hproper x y hxB2 hyB2 hxy hq_eq
          have hw_adj : ∃ u, u ≠ w ∧ G.Adj w u ∧ p' u = j := by
            rcases hxy_w with rfl | rfl
            · have huw : y ≠ x := fun h => by subst h; exact G.loopless.irrefl _ hxy
              refine ⟨y, huw, hxy, ?_⟩
              simpa [q, Function.update_self, Function.update_of_ne huw] using hqxy.symm
            · have huw : x ≠ y := fun h => by subst h; exact G.loopless.irrefl _ hxy
              refine ⟨x, huw, hxy.symm, ?_⟩
              simpa [q, Function.update_self, Function.update_of_ne huw] using hqxy
          obtain ⟨u, huw, hwu, hpu⟩ := hw_adj
          have huB : u ∈ B := by
            by_contra huB
            exact (hA_iff w j).mp hjA u (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ u, hpu⟩, huB⟩) hwu
          have huB2 : u ∉ B2 := by rw [hw_eq, Finset.mem_singleton]; exact huw
          have hu1 : u ∈ B1 := (hB_split u huB).resolve_right huB2
          exact ⟨u, hu1, hwu, hpu, by rw [hB1_sing u hu1, hpu]⟩
        have hw_A4 : (A w).card ≤ 4 := by
          calc (A w).card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_univ _
            _ = 4 := Fintype.card_fin 4
        by_cases hA4 : (A w).card = 4
        · exfalso
          have hAw_univ : A w = Finset.univ := Finset.eq_univ_of_card (A w) (by simp [hA4])
          obtain ⟨j1, j2, j3, h10, h20, h30, h12, h13, h23⟩ := @four_distinct_colors_of (p' w)
          have hsub : ({j1, j2, j3} : Finset (Fin 4)).biUnion (fun k => partOf p' k \ B) ⊆ Mset w := by
            intro z hz
            simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with ⟨k, hk, hzk⟩
            have hkj : k ≠ p' w := by rcases hk with rfl | rfl | rfl <;> assumption
            have hkA : k ∈ A w := hAw_univ ▸ Finset.mem_univ k
            exact hmiss_sub_M w k hkj (Finset.mem_filter.mpr ⟨hzk, (hA_iff w k).mp hkA z hzk⟩)
          have hcard := Finset.card_biUnion (s := ({j1, j2, j3} : Finset (Fin 4)))
            (t := fun k => partOf p' k \ B) (by
              intro a _ b _ hab; rw [Function.onFun]; exact hdisj_U0 a b hab)
          have hle : ∑ k ∈ ({j1, j2, j3} : Finset (Fin 4)), (partOf p' k \ B).card ≤ (Mset w).card := by
            rw [← hcard]; exact Finset.card_le_card hsub
          have hle_r : ∑ k ∈ ({j1, j2, j3} : Finset (Fin 4)), ((partOf p' k \ B).card : ℝ) ≤
              ((Mset w).card : ℝ) := by exact_mod_cast hle
          rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
            Finset.sum_singleton] at hle_r
          have heq : c w * (m : ℝ) = ((Mset w).card : ℝ) := by dsimp only [c]; field_simp
          have hcw_le := hc_le_sum w hwB
          nlinarith only [(hU j1).1, (hU j2).1, (hU j3).1, hle_r, heq, hcw_le, hm_pos]
        · by_cases hA3 : (A w).card = 3
          · exfalso
            have hcomp : (Finset.univ \ A w).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hA3]
            obtain ⟨jd, hjd_eq⟩ := Finset.card_eq_one.mp hcomp
            have hjd_not : jd ∉ A w := by
              have : jd ∈ Finset.univ \ A w := hjd_eq ▸ Finset.mem_singleton_self jd
              exact (Finset.mem_sdiff.mp this).2
            have hjd_pw : jd ≠ p' w := fun h => hjd_not (h ▸ hp'A w)
            obtain ⟨ja, jb, jc, had, hbd, hcd, hab, hac, hbc⟩ := @four_distinct_colors_of jd
            have haA : ja ∈ A w := by
              by_contra hn; have h1 : ja ∈ Finset.univ \ A w := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩
              rw [hjd_eq, Finset.mem_singleton] at h1; exact had h1
            have hbA : jb ∈ A w := by
              by_contra hn; have h1 : jb ∈ Finset.univ \ A w := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩
              rw [hjd_eq, Finset.mem_singleton] at h1; exact hbd h1
            have hcA : jc ∈ A w := by
              by_contra hn; have h1 : jc ∈ Finset.univ \ A w := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩
              rw [hjd_eq, Finset.mem_singleton] at h1; exact hcd h1
            have hcw_ge : 1.998 ≤ c w := by
              have hpw_which : p' w = ja ∨ p' w = jb ∨ p' w = jc :=
                fourth_color_eq had.symm hbd.symm hcd.symm hab hac hbc hjd_pw.symm
              rcases hpw_which with hpw | hpw | hpw
              · exact hU_two_c w jb jc hbA hcA (hpw ▸ hab.symm) (hpw ▸ hac.symm) hbc
              · exact hU_two_c w ja jc haA hcA (hpw ▸ hab) (hpw ▸ hbc.symm) hac
              · exact hU_two_c w ja jb haA hbA (hpw ▸ hac) (hpw ▸ hbc) hab
            obtain ⟨ua, hua1, hwa, hpua, hAua⟩ := hw_witness ja haA
            obtain ⟨ub, hub1, hwb, hpub, hAub⟩ := hw_witness jb hbA
            obtain ⟨uc, huc1, hwc, hpuc, hAuc⟩ := hw_witness jc hcA
            have huaB : ua ∈ B := hB1_sub hua1
            have hubB : ub ∈ B := hB1_sub hub1
            have hucB : uc ∈ B := hB1_sub huc1
            have hwua : w ≠ ua := fun h => by subst h; exact G.loopless.irrefl _ hwa
            have hwub : w ≠ ub := fun h => by subst h; exact G.loopless.irrefl _ hwb
            have hwuc : w ≠ uc := fun h => by subst h; exact G.loopless.irrefl _ hwc
            have huab : ua ≠ ub := fun h => by subst h; exact hab (hpua.symm.trans hpub)
            have huac : ua ≠ uc := fun h => by subst h; exact hac (hpua.symm.trans hpuc)
            have hubc : ub ≠ uc := fun h => by subst h; exact hbc (hpub.symm.trans hpuc)
            have hsum4 : c w + c ua + c ub + c uc ≤ 2.001 := by
              have hsub4 : ({w, ua, ub, uc} : Finset (Fin (4 * m + 1))) ⊆ B := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl <;> assumption
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub4 fun v _ _ => hc_nonneg v
              rw [Finset.sum_insert (by simp [hwua, hwub, hwuc]),
                Finset.sum_insert (by simp [huab, huac]),
                Finset.sum_insert (by simp [hubc]), Finset.sum_singleton] at hle
              linarith only [hle, hsum_c]
            have hcua : c ua ≤ 0.003 := by linarith only [hsum4, hcw_ge, hc_nonneg ub, hc_nonneg uc]
            have hcub : c ub ≤ 0.003 := by linarith only [hsum4, hcw_ge, hc_nonneg ua, hc_nonneg uc]
            have hcuc : c uc ≤ 0.003 := by linarith only [hsum4, hcw_ge, hc_nonneg ua, hc_nonneg ub]
            have hcw_le : c w ≤ 2.001 := by linarith only [hsum4, hc_nonneg ua, hc_nonneg ub, hc_nonneg uc]
            have hmiss_w_jd : (((partOf p' jd \ B).filter (fun y => ¬ G.Adj w y)).card : ℝ) ≤
                (0.005 : ℝ) * (m : ℝ) := by
              have hk12 : ∃ k1 k2 : Fin 4, k1 ∈ A w ∧ k2 ∈ A w ∧ k1 ≠ p' w ∧ k2 ≠ p' w ∧ k1 ≠ k2 := by
                have hpw_which : p' w = ja ∨ p' w = jb ∨ p' w = jc :=
                  fourth_color_eq had.symm hbd.symm hcd.symm hab hac hbc hjd_pw.symm
                rcases hpw_which with hpw | hpw | hpw
                · exact ⟨jb, jc, hbA, hcA, hpw ▸ hab.symm, hpw ▸ hac.symm, hbc⟩
                · exact ⟨ja, jc, haA, hcA, hpw ▸ hab, hpw ▸ hbc.symm, hac⟩
                · exact ⟨ja, jb, haA, hbA, hpw ▸ hac, hpw ▸ hbc, hab⟩
              obtain ⟨k1, k2, hk1A, hk2A, hk1v, hk2v, hk12⟩ := hk12
              have hk1d : k1 ≠ jd := fun h => hjd_not (h ▸ hk1A)
              have hk2d : k2 ≠ jd := fun h => hjd_not (h ▸ hk2A)
              have hsub3 : (partOf p' k1 \ B) ∪ ((partOf p' k2 \ B) ∪
                  (partOf p' jd \ B).filter (fun y => ¬ G.Adj w y)) ⊆ Mset w := by
                refine Finset.union_subset (fun y hy => hmiss_sub_M w k1 hk1v
                    (Finset.mem_filter.mpr ⟨hy, (hA_iff w k1).mp hk1A y hy⟩))
                  (Finset.union_subset (fun y hy => hmiss_sub_M w k2 hk2v
                    (Finset.mem_filter.mpr ⟨hy, (hA_iff w k2).mp hk2A y hy⟩))
                  (hmiss_sub_M w jd hjd_pw))
              have hdisj2 : Disjoint (partOf p' k2 \ B)
                  ((partOf p' jd \ B).filter (fun y => ¬ G.Adj w y)) :=
                Disjoint.mono_right (Finset.filter_subset _ _) (hdisj_U0 k2 jd hk2d)
              have hdisj1 : Disjoint (partOf p' k1 \ B)
                  ((partOf p' k2 \ B) ∪ (partOf p' jd \ B).filter (fun y => ¬ G.Adj w y)) :=
                Finset.disjoint_union_right.mpr ⟨hdisj_U0 k1 k2 hk12,
                  Disjoint.mono_right (Finset.filter_subset _ _) (hdisj_U0 k1 jd hk1d)⟩
              have hcard3 : (partOf p' k1 \ B).card + (partOf p' k2 \ B).card +
                  ((partOf p' jd \ B).filter (fun y => ¬ G.Adj w y)).card ≤ (Mset w).card := by
                have := Finset.card_le_card hsub3
                rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2] at this
                omega
              have hcard3_r : ((partOf p' k1 \ B).card : ℝ) + ((partOf p' k2 \ B).card : ℝ) +
                  (((partOf p' jd \ B).filter (fun y => ¬ G.Adj w y)).card : ℝ) ≤ c w * (m : ℝ) := by
                have heq : c w * (m : ℝ) = ((Mset w).card : ℝ) := div_mul_cancel₀ _ (ne_of_gt hm_pos)
                rw [heq]; exact_mod_cast hcard3
              nlinarith only [(hU k1).1, (hU k2).1, hcard3_r, hcw_le, hm_pos]
            refine no_B2_triple_mycielski hm G hfree p' B (fun k => (hU k).1) hnon
              hwB huaB hubB hucB hwua hwub hwuc huab huac hubc hwa hwb hwc
              hab hac had hbc hbd hcd ?_
            intro z k hzk
            rcases hzk with ⟨hz, hk⟩ | ⟨hz, hk⟩ | ⟨hz, hk⟩ | ⟨hz, hk⟩ |
              ⟨hz, hk⟩ | ⟨hz, hk⟩ | ⟨hz, hk⟩ | ⟨hz, hk⟩ | ⟨hz, hk⟩ | ⟨hz, hk⟩ <;> rw [hz, hk]
            · exact hmiss_w_jd
            · exact le_trans (hmiss_le_c ua jd (hpua ▸ had.symm))
                (mul_le_mul_of_nonneg_right (by linarith only [hcua]) hm_pos.le)
            · exact le_trans (hmiss_le_c ub jd (hpub ▸ hbd.symm))
                (mul_le_mul_of_nonneg_right (by linarith only [hcub]) hm_pos.le)
            · exact le_trans (hmiss_le_c uc jd (hpuc ▸ hcd.symm))
                (mul_le_mul_of_nonneg_right (by linarith only [hcuc]) hm_pos.le)
            · exact le_trans (hmiss_le_c ub ja (hpub ▸ hab))
                (mul_le_mul_of_nonneg_right (by linarith only [hcub]) hm_pos.le)
            · exact le_trans (hmiss_le_c uc ja (hpuc ▸ hac))
                (mul_le_mul_of_nonneg_right (by linarith only [hcuc]) hm_pos.le)
            · exact le_trans (hmiss_le_c ua jb (hpua ▸ hab.symm))
                (mul_le_mul_of_nonneg_right (by linarith only [hcua]) hm_pos.le)
            · exact le_trans (hmiss_le_c uc jb (hpuc ▸ hbc))
                (mul_le_mul_of_nonneg_right (by linarith only [hcuc]) hm_pos.le)
            · exact le_trans (hmiss_le_c ua jc (hpua ▸ hac.symm))
                (mul_le_mul_of_nonneg_right (by linarith only [hcua]) hm_pos.le)
            · exact le_trans (hmiss_le_c ub jc (hpub ▸ hbc.symm))
                (mul_le_mul_of_nonneg_right (by linarith only [hcub]) hm_pos.le)
          · have hA2 : (A w).card = 2 := by omega
            let ja := p' w
            have hjaA : ja ∈ A w := hp'A w
            have hdiff1 : (A w \ {ja}).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hjaA), Finset.card_singleton, hA2]
            obtain ⟨jb, hjb_eq⟩ := Finset.card_eq_one.mp hdiff1
            have hjb_mem : jb ∈ A w \ {ja} := hjb_eq ▸ Finset.mem_singleton_self jb
            have hjbA : jb ∈ A w := (Finset.mem_sdiff.mp hjb_mem).1
            have hab : ja ≠ jb := Ne.symm (Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hjb_mem).2)
            obtain ⟨jc, jd, hac, had, hbc, hbd, hcd⟩ := four_colors_complement_two hab
            have hjc_not : jc ∉ A w := by
              intro h; have h1 : jc ∈ A w \ {ja} := Finset.mem_sdiff.mpr ⟨h, Finset.mem_singleton.not.mpr hac.symm⟩
              rw [hjb_eq, Finset.mem_singleton] at h1; exact hbc h1.symm
            have hjd_not : jd ∉ A w := by
              intro h; have h1 : jd ∈ A w \ {ja} := Finset.mem_sdiff.mpr ⟨h, Finset.mem_singleton.not.mpr had.symm⟩
              rw [hjb_eq, Finset.mem_singleton] at h1; exact hbd h1.symm
            have hcw_ge : 0.999 ≤ c w := hU_mem_c w jb hjbA hab.symm
            obtain ⟨ua, hua1, hwa, hpua, _⟩ := hw_witness ja hjaA
            obtain ⟨ub, hub1, hwb, hpub, _⟩ := hw_witness jb hjbA
            have huaB : ua ∈ B := hB1_sub hua1
            have hubB : ub ∈ B := hB1_sub hub1
            have hwua : w ≠ ua := fun h => by subst h; exact G.loopless.irrefl _ hwa
            have hwub : w ≠ ub := fun h => by subst h; exact G.loopless.irrefl _ hwb
            have huab : ua ≠ ub := fun h => by subst h; exact hab (hpua.symm.trans hpub)
            have hsum3 : c w + c ua + c ub ≤ 2.001 := by
              have hsub3 : ({w, ua, ub} : Finset (Fin (4 * m + 1))) ⊆ B := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> assumption
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun v _ _ => hc_nonneg v
              rw [Finset.sum_insert (by simp [hwua, hwub]), Finset.sum_pair huab] at hle
              linarith
            by_cases hpair_ge : 0.995 ≤ c ua + c ub
            · refine ⟨{w, ua, ub}, ?_, ?_, ?_⟩
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> assumption
              · calc ({w, ua, ub} : Finset (Fin (4 * m + 1))).card ≤ ({ua, ub} : Finset _).card + 1 :=
                      Finset.card_insert_le _ _
                  _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
                  _ = 3 := rfl
              · rw [Finset.sum_insert (by simp [hwua, hwub]), Finset.sum_pair huab]
                have hcw_le : c w ≤ 2.001 := hc_le_sum w hwB
                have hsum_le : c ua + c ub ≤ 2.001 := by linarith [hcw_ge]
                have q1 := quad_ge_0999 hcw_ge hcw_le
                have q2 := quad_add_ge_0995 (hc_nonneg ua) (hc_nonneg ub) hpair_ge hsum_le
                linarith
            · push Not at hpair_ge
              exfalso
              have hcua_lt : c ua < 0.995 := by linarith [hc_nonneg ub]
              have hcub_lt : c ub < 0.995 := by linarith [hc_nonneg ua]
              have hdeg_b_ua : (0.004 : ℝ) * (m : ℝ) ≤ (((partOf p' jb \ B).filter (G.Adj ua)).card : ℝ) := by
                have hm_le := hmiss_le_c ua jb (hpua ▸ hab.symm)
                have hfa := filter_and_adj_ge (G := G) (partOf p' jb \ B) ua
                have hcx : c ua * (m : ℝ) < (0.995 : ℝ) * (m : ℝ) := mul_lt_mul_of_pos_right hcua_lt hm_pos
                linarith [(hU jb).1, hm_le, hfa, hcx]
              have hdeg_a_ub : (0.003 : ℝ) * (m : ℝ) ≤ (((partOf p' ja \ B).filter (G.Adj ub)).card : ℝ) := by
                have hm_le := hmiss_le_c ub ja (hpub ▸ hab)
                have hfa := filter_and_adj_ge (G := G) (partOf p' ja \ B) ub
                have hcx : c ub * (m : ℝ) < (0.995 : ℝ) * (m : ℝ) := mul_lt_mul_of_pos_right hcub_lt hm_pos
                linarith [(hU ja).1, hm_le, hfa, hcx]
              have hcn_c : (0.004 : ℝ) * (m : ℝ) ≤
                  (((partOf p' jc \ B).filter (fun z => G.Adj ua z ∧ G.Adj ub z)).card : ℝ) := by
                have h1 := cn2_ge (G := G) (partOf p' jc \ B) ua ub
                have h2 := hmiss_le_c ua jc (hpua ▸ hac.symm)
                have h3 := hmiss_le_c ub jc (hpub ▸ hbc.symm)
                have h4 : (c ua + c ub) * (m : ℝ) < (0.995 : ℝ) * (m : ℝ) :=
                  mul_lt_mul_of_pos_right hpair_ge hm_pos
                linarith [(hU jc).1]
              have hcn_d : (0.004 : ℝ) * (m : ℝ) ≤
                  (((partOf p' jd \ B).filter (fun z => G.Adj ua z ∧ G.Adj ub z)).card : ℝ) := by
                have h1 := cn2_ge (G := G) (partOf p' jd \ B) ua ub
                have h2 := hmiss_le_c ua jd (hpua ▸ had.symm)
                have h3 := hmiss_le_c ub jd (hpub ▸ hbd.symm)
                have h4 : (c ua + c ub) * (m : ℝ) < (0.995 : ℝ) * (m : ℝ) :=
                  mul_lt_mul_of_pos_right hpair_ge hm_pos
                linarith [(hU jd).1]
              have hwn_c : ∃ v5 ∈ partOf p' jc \ B, G.Adj w v5 := by
                by_contra hnone; push Not at hnone; exact hjc_not ((hA_iff w jc).mpr hnone)
              have hwn_d : ∃ v5 ∈ partOf p' jd \ B, G.Adj w v5 := by
                by_contra hnone; push Not at hnone; exact hjd_not ((hA_iff w jd).mpr hnone)
              obtain ⟨v5c, hv5cU, hwv5c⟩ := hwn_c
              obtain ⟨v5d, hv5dU, hwv5d⟩ := hwn_d
              have hcn3_d : (((partOf p' jd \ B).filter (fun z => G.Adj w z ∧ G.Adj ua z ∧ G.Adj ub z)).card : ℝ) <
                  (0.002 : ℝ) * (m : ℝ) := by
                by_contra hge; push Not at hge
                exact no_B2_pair_mycielski hm G hfree p' B hnon hwB huaB hubB hwua hwub huab
                  hwa hwb hab hac had hbc hbd hcd hv5cU hwv5c hge hdeg_a_ub hdeg_b_ua hcn_c
              have hcn3_c : (((partOf p' jc \ B).filter (fun z => G.Adj w z ∧ G.Adj ua z ∧ G.Adj ub z)).card : ℝ) <
                  (0.002 : ℝ) * (m : ℝ) := by
                by_contra hge; push Not at hge
                exact no_B2_pair_mycielski hm G hfree p' B hnon hwB huaB hubB hwua hwub huab
                  hwa hwb hab had hac hbd hbc hcd.symm hv5dU hwv5d hge hdeg_a_ub hdeg_b_ua hcn_d
              have hmiss_sum_d :
                  (((partOf p' jd \ B).filter (fun z => ¬ G.Adj w z)).card : ℝ) +
                  (((partOf p' jd \ B).filter (fun z => ¬ G.Adj ua z)).card : ℝ) +
                  (((partOf p' jd \ B).filter (fun z => ¬ G.Adj ub z)).card : ℝ) > (0.997 : ℝ) * (m : ℝ) := by
                have h1 := cn3_ge (G := G) (partOf p' jd \ B) w ua ub
                linarith [(hU jd).1, hcn3_d]
              have hmiss_sum_c :
                  (((partOf p' jc \ B).filter (fun z => ¬ G.Adj w z)).card : ℝ) +
                  (((partOf p' jc \ B).filter (fun z => ¬ G.Adj ua z)).card : ℝ) +
                  (((partOf p' jc \ B).filter (fun z => ¬ G.Adj ub z)).card : ℝ) > (0.997 : ℝ) * (m : ℝ) := by
                have h1 := cn3_ge (G := G) (partOf p' jc \ B) w ua ub
                linarith [(hU jc).1, hcn3_c]
              have hw_split : ((partOf p' jb \ B).card : ℝ) +
                  (((partOf p' jc \ B).filter (fun z => ¬ G.Adj w z)).card : ℝ) +
                  (((partOf p' jd \ B).filter (fun z => ¬ G.Adj w z)).card : ℝ) ≤ c w * (m : ℝ) := by
                have hsub3 : (partOf p' jb \ B) ∪ ((partOf p' jc \ B).filter (fun z => ¬ G.Adj w z) ∪
                    (partOf p' jd \ B).filter (fun z => ¬ G.Adj w z)) ⊆ Mset w :=
                  Finset.union_subset (fun z hz => hmiss_sub_M w jb hab.symm
                      (Finset.mem_filter.mpr ⟨hz, (hA_iff w jb).mp hjbA z hz⟩))
                    (Finset.union_subset (hmiss_sub_M w jc hac.symm) (hmiss_sub_M w jd had.symm))
                have hdisj2 : Disjoint ((partOf p' jc \ B).filter (fun z => ¬ G.Adj w z))
                    ((partOf p' jd \ B).filter (fun z => ¬ G.Adj w z)) := hdisj_U w jc jd hcd
                have hdisj1 : Disjoint (partOf p' jb \ B)
                    ((partOf p' jc \ B).filter (fun z => ¬ G.Adj w z) ∪
                      (partOf p' jd \ B).filter (fun z => ¬ G.Adj w z)) :=
                  Finset.disjoint_union_right.mpr
                    ⟨Disjoint.mono_right (Finset.filter_subset _ _) (hdisj_U0 jb jc hbc),
                     Disjoint.mono_right (Finset.filter_subset _ _) (hdisj_U0 jb jd hbd)⟩
                have hcard : (partOf p' jb \ B).card +
                    ((partOf p' jc \ B).filter (fun z => ¬ G.Adj w z)).card +
                    ((partOf p' jd \ B).filter (fun z => ¬ G.Adj w z)).card ≤ (Mset w).card := by
                  have := Finset.card_le_card hsub3
                  rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2] at this
                  omega
                have heq : c w * (m : ℝ) = ((Mset w).card : ℝ) := div_mul_cancel₀ _ (ne_of_gt hm_pos)
                rw [heq]; exact_mod_cast hcard
              have hua_split : (((partOf p' jc \ B).filter (fun z => ¬ G.Adj ua z)).card : ℝ) +
                  (((partOf p' jd \ B).filter (fun z => ¬ G.Adj ua z)).card : ℝ) ≤ c ua * (m : ℝ) := by
                have hsub2 := Finset.union_subset (hmiss_sub_M ua jc (hpua ▸ hac.symm))
                  (hmiss_sub_M ua jd (hpua ▸ had.symm))
                have hcard : ((partOf p' jc \ B).filter (fun z => ¬ G.Adj ua z)).card +
                    ((partOf p' jd \ B).filter (fun z => ¬ G.Adj ua z)).card ≤ (Mset ua).card := by
                  rw [← Finset.card_union_of_disjoint (hdisj_U ua jc jd hcd)]
                  exact Finset.card_le_card hsub2
                have heq : c ua * (m : ℝ) = ((Mset ua).card : ℝ) := div_mul_cancel₀ _ (ne_of_gt hm_pos)
                rw [heq]; exact_mod_cast hcard
              have hub_split : (((partOf p' jc \ B).filter (fun z => ¬ G.Adj ub z)).card : ℝ) +
                  (((partOf p' jd \ B).filter (fun z => ¬ G.Adj ub z)).card : ℝ) ≤ c ub * (m : ℝ) := by
                have hsub2 := Finset.union_subset (hmiss_sub_M ub jc (hpub ▸ hbc.symm))
                  (hmiss_sub_M ub jd (hpub ▸ hbd.symm))
                have hcard : ((partOf p' jc \ B).filter (fun z => ¬ G.Adj ub z)).card +
                    ((partOf p' jd \ B).filter (fun z => ¬ G.Adj ub z)).card ≤ (Mset ub).card := by
                  rw [← Finset.card_union_of_disjoint (hdisj_U ub jc jd hcd)]
                  exact Finset.card_le_card hsub2
                have heq : c ub * (m : ℝ) = ((Mset ub).card : ℝ) := div_mul_cancel₀ _ (ne_of_gt hm_pos)
                rw [heq]; exact_mod_cast hcard
              have hfin : (c w + c ua + c ub) * (m : ℝ) > (2.993 : ℝ) * (m : ℝ) := by
                linarith only [(hU jb).1, hmiss_sum_d, hmiss_sum_c, hw_split, hua_split, hub_split]
              nlinarith only [hfin, hsum3, hm_pos]

end DeficitLemma

section SpectralContradiction

private lemma perron_entry_le_two {m : ℕ} (hm12 : (10 : ℝ) ^ 12 ≤ (m : ℝ))
    (G : SimpleGraph (Fin (4 * m + 1))) [DecidableRel G.Adj]
    (y : Fin (4 * m + 1) → ℝ) (hy0 : ∀ i, 0 ≤ y i)
    (hysq : ∑ i : Fin (4 * m + 1), y i ^ 2 = ((4 * m + 1 : ℕ) : ℝ))
    (hyrow : ∀ i : Fin (4 * m + 1), specRad G * y i ≤ ∑ j : Fin (4 * m + 1), if G.Adj i j then y j else 0)
    (hspec : 3 * (m : ℝ) - 3 / (m : ℝ) ≤ specRad G) :
    ∀ i : Fin (4 * m + 1), y i ≤ 2 := by
  let n := 4 * m + 1
  let nR : ℝ := (n : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hm12]
  have hnR_eq : nR = 4 * (m : ℝ) + 1 := by dsimp only [nR, n]; push_cast; ring
  have hnR_pos : 0 < nR := by linarith only [hnR_eq, hm_pos]
  have hsum_y_sq : (∑ i : Fin n, y i) ^ 2 ≤ nR ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := y)
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    change (∑ i : Fin n, y i) ^ 2 ≤ nR * (∑ i : Fin n, y i ^ 2) at hcs
    rw [hysq, ← sq] at hcs
    exact hcs
  have h3 : ∑ j : Fin n, y j ≤ nR := by
    have hsum_nonneg : 0 ≤ ∑ j : Fin n, y j := Finset.sum_nonneg fun j _ => hy0 j
    nlinarith only [hsum_y_sq, hsum_nonneg, hnR_pos]
  intro i
  have h1 : (3 * (m : ℝ) - 3 / (m : ℝ)) * y i ≤ specRad G * y i :=
    mul_le_mul_of_nonneg_right hspec (hy0 i)
  have h2 : ∑ j : Fin n, (if G.Adj i j then y j else 0) ≤ ∑ j : Fin n, y j := by
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · exact le_rfl
    · exact hy0 j
  have h4 : (3 * (m : ℝ) - 3 / (m : ℝ)) * y i ≤ nR :=
    le_trans (le_trans h1 (hyrow i)) h2 |>.trans h3
  have h3m : 3 / (m : ℝ) ≤ 1 := by rw [div_le_one hm_pos]; linarith only [hm12]
  have h5 : (3 * (m : ℝ) - 1) * y i ≤ (3 * (m : ℝ) - 3 / (m : ℝ)) * y i :=
    mul_le_mul_of_nonneg_right (by linarith only [h3m]) (hy0 i)
  have h5' : (3 * (m : ℝ) - 1) * y i ≤ nR := le_trans h5 h4
  have h6 : nR < 2 * (3 * (m : ℝ) - 1) := by linarith only [hnR_eq, hm12]
  have hm_big : 0 < 3 * (m : ℝ) - 1 := by linarith only [hm12]
  nlinarith only [h5', h6, hm_big]

private lemma spectral_master_bounds {m : ℕ} (hm12 : (10 : ℝ) ^ 12 ≤ (m : ℝ))
    (G : SimpleGraph (Fin (4 * m + 1))) [DecidableRel G.Adj]
    (p' : Fin (4 * m + 1) → Fin 4)
    (heIn : (eIn G p' : ℝ) ≤ 5000 ^ 2)
    (hspec : 3 * (m : ℝ) - 3 / (m : ℝ) ≤ specRad G)
    (y : Fin (4 * m + 1) → ℝ) (ybar : ℝ)
    (hybar : ybar = (∑ i : Fin (4 * m + 1), y i) / ((4 * m + 1 : ℕ) : ℝ))
    (hy0 : ∀ i, 0 ≤ y i) (hy2 : ∀ i, y i ≤ 2)
    (hysq : ∑ i : Fin (4 * m + 1), y i ^ 2 = ((4 * m + 1 : ℕ) : ℝ))
    (hyquad : specRad G * ((4 * m + 1 : ℕ) : ℝ) ≤
      ∑ i : Fin (4 * m + 1), ∑ j : Fin (4 * m + 1), if G.Adj i j then y i * y j else 0) :
    (3 / 4 : ℝ) * ((4 * m + 1 : ℕ) : ℝ) * (∑ i : Fin (4 * m + 1), (y i - ybar) ^ 2) +
      (∑ i : Fin (4 * m + 1), ∑ j : Fin (4 * m + 1), if p' i ≠ p' j ∧ ¬ G.Adj i j then y i * y j else 0) ≤
        3.001 * (m : ℝ) ∧
    ∑ i : Fin (4 * m + 1), (y i - ybar) ^ 2 ≤ 2 ∧
    0.999 ≤ ybar ^ 2 := by
  let n := 4 * m + 1
  let nR : ℝ := (n : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hm12]
  have hnR_eq : nR = 4 * (m : ℝ) + 1 := by dsimp only [nR, n]; push_cast; ring
  have hnR_pos : 0 < nR := by linarith only [hnR_eq, hm_pos]
  change specRad G * nR ≤ ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then y i * y j else 0 at hyquad
  let V : ℝ := ∑ i : Fin n, (y i - ybar) ^ 2
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum_y : ∑ i : Fin n, y i = nR * ybar := by
    rw [hybar]
    change ∑ i : Fin n, y i = nR * ((∑ i : Fin n, y i) / nR)
    exact (mul_div_cancel₀ _ hnR_pos.ne').symm
  have hV_eq : V = nR - nR * ybar ^ 2 := by
    calc V = ∑ i : Fin n, (y i ^ 2 - 2 * ybar * y i + ybar ^ 2) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ i : Fin n, y i ^ 2 - 2 * ybar * ∑ i : Fin n, y i + nR * ybar ^ 2 := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rfl
      _ = nR - nR * ybar ^ 2 := by rw [hysq, hsum_y]; ring
  let T_full : ℝ := ∑ i : Fin n, ∑ j : Fin n, if p' i ≠ p' j then y i * y j else 0
  let T_in : ℝ := ∑ i : Fin n, ∑ j : Fin n, if p' i = p' j ∧ G.Adj i j then y i * y j else 0
  let T_miss : ℝ := ∑ i : Fin n, ∑ j : Fin n, if p' i ≠ p' j ∧ ¬ G.Adj i j then y i * y j else 0
  have hquad_split : (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then y i * y j else 0) =
      T_full + T_in - T_miss := by
    dsimp only [T_full, T_in, T_miss]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hp : p' i = p' j <;> by_cases ha : G.Adj i j <;> simp [hp, ha]
  have hT_full_le : T_full ≤ (3 / 4 : ℝ) * nR ^ 2 - (3 / 4 : ℝ) * nR * V := by
    have hsum_part : ∑ k : Fin 4, (∑ i ∈ partOf p' k, y i) = ∑ i : Fin n, y i := by
      have := Finset.sum_fiberwise (Finset.univ : Finset (Fin n)) p' y
      simpa only [partOf] using this
    have hT_eq : T_full = (∑ i : Fin n, y i) ^ 2 - ∑ k : Fin 4, (∑ i ∈ partOf p' k, y i) ^ 2 := by
      have h1 : (∑ i : Fin n, y i) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, y i * y j := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      have h2 : ∑ k : Fin 4, (∑ i ∈ partOf p' k, y i) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, if p' i = p' j then y i * y j else 0 := by
        have hsqk : ∀ k : Fin 4, (∑ i ∈ partOf p' k, y i) ^ 2 =
            ∑ i ∈ partOf p' k, ∑ j : Fin n, if p' i = p' j then y i * y j else 0 := by
          intro k
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hpi : p' i = k := (Finset.mem_filter.mp hi).2
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext j; simp only [partOf, Finset.mem_filter, Finset.mem_univ, true_and, hpi]; tauto
        simp_rw [hsqk]
        rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin n)) p'
          (fun i => ∑ j : Fin n, if p' i = p' j then y i * y j else 0)]
        rfl
      rw [h1, h2]
      dsimp only [T_full]
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hp : p' i = p' j <;> simp [hp]
    have hcs4 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4)))
      (f := fun k => ∑ i ∈ partOf p' k, y i)
    rw [Finset.card_univ, Fintype.card_fin, hsum_part] at hcs4
    have h4 : (4 : ℝ) * T_full ≤ 3 * (∑ i : Fin n, y i) ^ 2 := by
      have hcs4' : (∑ i : Fin n, y i) ^ 2 ≤ 4 * ∑ k : Fin 4, (∑ i ∈ partOf p' k, y i) ^ 2 := by
        exact_mod_cast hcs4
      linarith only [hT_eq, hcs4']
    rw [hsum_y] at h4
    have hsq : (nR * ybar) ^ 2 = nR ^ 2 * ybar ^ 2 := by ring
    have h5 : T_full ≤ (3 / 4 : ℝ) * nR ^ 2 * ybar ^ 2 := by linarith only [h4, hsq]
    have h6 : (3 / 4 : ℝ) * nR ^ 2 * ybar ^ 2 = (3 / 4 : ℝ) * nR ^ 2 - (3 / 4 : ℝ) * nR * V := by
      rw [hV_eq]; ring
    linarith only [h5, h6]
  have hT_in_le : T_in ≤ 4 * (5000 : ℝ) ^ 2 := by
    have h1 : T_in ≤ ∑ i : Fin n, ∑ j : Fin n, if p' i = p' j ∧ G.Adj i j then (4 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · nlinarith only [hy0 i, hy0 j, hy2 i, hy2 j]
      · exact le_rfl
    have h2 : (∑ i : Fin n, ∑ j : Fin n, if p' i = p' j ∧ G.Adj i j then (4 : ℝ) else 0) =
        4 * (eIn G p' : ℝ) := by
      dsimp only [eIn, degPart]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hset : Finset.univ.filter (fun j => p' i = p' j ∧ G.Adj i j) =
          Finset.univ.filter (fun u => p' u = p' i ∧ G.Adj i u) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
      rw [← Finset.sum_filter, hset, Finset.sum_const, nsmul_eq_mul, mul_comm]
    linarith only [h1, h2, heIn]
  have hspec_gap : (3 / 4 : ℝ) * nR ^ 2 - specRad G * nR ≤ 3 * (m : ℝ) + 14 := by
    have h1 : (3 * (m : ℝ) - 3 / (m : ℝ)) * nR ≤ specRad G * nR :=
      mul_le_mul_of_nonneg_right hspec hnR_pos.le
    have h2 : (3 * (m : ℝ) - 3 / (m : ℝ)) * nR = 12 * (m : ℝ) ^ 2 + 3 * (m : ℝ) - 12 - 3 / (m : ℝ) := by
      rw [hnR_eq]; field_simp; ring
    have h3 : (3 / 4 : ℝ) * nR ^ 2 = 12 * (m : ℝ) ^ 2 + 6 * (m : ℝ) + 3 / 4 := by
      rw [hnR_eq]; ring
    have h4 : 3 / (m : ℝ) ≤ 1 := by rw [div_le_one hm_pos]; linarith only [hm12]
    linarith only [h1, h2, h3, h4]
  have hT_miss_nonneg : 0 ≤ T_miss := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact mul_nonneg (hy0 i) (hy0 j)
    · exact le_rfl
  have hmaster : (3 / 4 : ℝ) * nR * V + T_miss ≤ 3.001 * (m : ℝ) := by
    have h5000 : 4 * (5000 : ℝ) ^ 2 + 14 ≤ 0.001 * (m : ℝ) := by linarith only [hm12]
    linarith only [hyquad, hquad_split, hT_full_le, hT_in_le, hspec_gap, h5000]
  have hV_le_two : V ≤ 2 := by
    have h1 : (3 * (m : ℝ)) * V ≤ (3 / 4 : ℝ) * nR * V := by
      have : 3 * (m : ℝ) ≤ (3 / 4 : ℝ) * nR := by linarith only [hnR_eq]
      exact mul_le_mul_of_nonneg_right this hV_nonneg
    have h2 : (3 * (m : ℝ)) * V ≤ (3 * (m : ℝ)) * 2 := by
      linarith only [h1, hmaster, hT_miss_nonneg]
    exact le_of_mul_le_mul_left h2 (by linarith only [hm_pos])
  have hybar_sq_ge : 0.999 ≤ ybar ^ 2 := by
    have h1 : nR * (1 - ybar ^ 2) ≤ 2 := by linarith only [hV_eq, hV_le_two]
    have h2000 : (2000 : ℝ) ≤ nR := by linarith only [hnR_eq, hm12]
    have h1_nonneg : 0 ≤ 1 - ybar ^ 2 :=
      nonneg_of_mul_nonneg_right (by linarith only [hV_eq, hV_nonneg]) hnR_pos
    have h2 : 2000 * (1 - ybar ^ 2) ≤ nR * (1 - ybar ^ 2) :=
      mul_le_mul_of_nonneg_right h2000 h1_nonneg
    linarith only [h1, h2]
  exact ⟨hmaster, hV_le_two, hybar_sq_ge⟩

private lemma T_miss_ge_subset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p' : Fin n → Fin 4) (B S : Finset (Fin n)) (hS_sub : S ⊆ B)
    (y : Fin n → ℝ) (hy0 : ∀ i, 0 ≤ y i) :
    2 * ∑ v ∈ S, y v *
      ∑ u ∈ Finset.univ.filter (fun u => u ∉ B ∧ p' u ≠ p' v ∧ ¬ G.Adj v u), y u ≤
    ∑ i : Fin n, ∑ j : Fin n, if p' i ≠ p' j ∧ ¬ G.Adj i j then y i * y j else 0 := by
  let Mset := fun v => Finset.univ.filter (fun u => u ∉ B ∧ p' u ≠ p' v ∧ ¬ G.Adj v u)
  let P_all := Finset.univ.filter (fun q : Fin n × Fin n => p' q.2 ≠ p' q.1 ∧ ¬ G.Adj q.1 q.2)
  let P1 := Finset.univ.filter (fun q : Fin n × Fin n => q.1 ∈ S ∧ q.2 ∈ Mset q.1)
  let P2 := Finset.univ.filter (fun q : Fin n × Fin n => q.2 ∈ S ∧ q.1 ∈ Mset q.2)
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro ⟨x, z⟩ h1 h2
    simp only [P1, P2, Mset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.2.1 (hS_sub h2.1)
  have hsub : P1 ∪ P2 ⊆ P_all := by
    intro ⟨x, z⟩ hxz
    rcases Finset.mem_union.mp hxz with h1 | h2
    · simp only [P1, Mset, P_all, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
      exact h1.2.2
    · simp only [P2, Mset, P_all, Finset.mem_filter, Finset.mem_univ, true_and] at h2 ⊢
      exact ⟨h2.2.2.1.symm, fun hadj => h2.2.2.2 hadj.symm⟩
  have hT_eq : (∑ i : Fin n, ∑ j : Fin n, if p' i ≠ p' j ∧ ¬ G.Adj i j then y i * y j else 0) =
      ∑ q ∈ P_all, y q.1 * y q.2 := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ⟨i, j⟩; simp [P_all, eq_comm]
  have hP1_eq : ∑ q ∈ P1, y q.1 * y q.2 = ∑ v ∈ S, y v * ∑ u ∈ Mset v, y u := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hsplit : (∑ v : Fin n, ∑ u : Fin n, if v ∈ S ∧ u ∈ Mset v then y v * y u else 0) =
        ∑ v : Fin n, if v ∈ S then y v * ∑ u ∈ Mset v, y u else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v ∈ S
      · simp only [hv, true_and, ite_true]
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext u; simp) fun _ _ => rfl
      · simp [hv]
    rw [hsplit, ← Finset.sum_filter]
    congr 1; ext v; simp
  have hP2_eq : ∑ q ∈ P2, y q.1 * y q.2 = ∑ v ∈ S, y v * ∑ u ∈ Mset v, y u := by
    have hbij : ∑ q ∈ P2, y q.1 * y q.2 = ∑ q ∈ P1, y q.1 * y q.2 := by
      refine Finset.sum_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_ ?_
      · intro ⟨x, z⟩ hq
        simp only [P1, P2, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
      · intro ⟨x1, z1⟩ _ ⟨x2, z2⟩ _ heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
      · intro ⟨x, z⟩ hq
        refine ⟨(z, x), ?_, rfl⟩
        simp only [P1, P2, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
      · intro ⟨x, z⟩ _; ring
    rw [hbij, hP1_eq]
  have hsum_le : ∑ q ∈ P1 ∪ P2, y q.1 * y q.2 ≤ ∑ q ∈ P_all, y q.1 * y q.2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => mul_nonneg (hy0 q.1) (hy0 q.2)
  rw [Finset.sum_union hdisj, hP1_eq, hP2_eq, ← hT_eq] at hsum_le
  linarith only [hsum_le]

private lemma sum_subset_ge_of_variance {m : ℕ} (hm12 : (10 : ℝ) ^ 12 ≤ (m : ℝ))
    (y : Fin (4 * m + 1) → ℝ) (ybar : ℝ)
    (hV : ∑ i : Fin (4 * m + 1), (y i - ybar) ^ 2 ≤ 2)
    (M : Finset (Fin (4 * m + 1))) :
    (M.card : ℝ) * ybar - 0.001 * (m : ℝ) ≤ ∑ u ∈ M, y u := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hm12]
  have hm1 : (10 : ℝ) ^ 8 ≤ (m : ℝ) := by linarith only [hm12]
  have hcs := sq_sum_le_card_mul_sum_sq (s := M) (f := fun u => y u - ybar)
  have hsub_V : ∑ u ∈ M, (y u - ybar) ^ 2 ≤ 2 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _) hV
  have hcard_le : (M.card : ℝ) ≤ 4 * (m : ℝ) + 1 := by
    have : M.card ≤ Fintype.card (Fin (4 * m + 1)) := Finset.card_le_univ _
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have h1 : (M.card : ℝ) * ∑ u ∈ M, (y u - ybar) ^ 2 ≤ (4 * (m : ℝ) + 1) * 2 :=
    mul_le_mul hcard_le hsub_V (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith only [hm_pos])
  have h2 : (4 * (m : ℝ) + 1) * 2 ≤ (0.001 * (m : ℝ)) ^ 2 := by nlinarith only [hm1]
  have hsq_le : (∑ u ∈ M, (y u - ybar)) ^ 2 ≤ (0.001 * (m : ℝ)) ^ 2 := le_trans (le_trans hcs h1) h2
  have hneg : - (0.001 * (m : ℝ)) ≤ ∑ u ∈ M, (y u - ybar) := by nlinarith only [hsq_le, hm_pos]
  have hsum_split : ∑ u ∈ M, (y u - ybar) = (∑ u ∈ M, y u) - (M.card : ℝ) * ybar := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith only [hneg, hsum_split]

private lemma spectral_contradiction_of_deficit {m : ℕ} (hm : M0 ≤ m)
    (G : SimpleGraph (Fin (4 * m + 1))) [DecidableRel G.Adj]
    (p' : Fin (4 * m + 1) → Fin 4) (B S : Finset (Fin (4 * m + 1)))
    (hS_sub : S ⊆ B) (hS_card : S.card ≤ 3)
    (heIn : (eIn G p' : ℝ) ≤ 5000 ^ 2)
    (hdef : (9.5 : ℝ) ≤ ∑ v ∈ S,
      (((Finset.univ.filter (fun u => u ∉ B ∧ p' u ≠ p' v ∧ ¬ G.Adj v u)).card : ℝ) / (m : ℝ)) *
        (6 - ((Finset.univ.filter (fun u => u ∉ B ∧ p' u ≠ p' v ∧ ¬ G.Adj v u)).card : ℝ) / (m : ℝ)))
    (hspec : 3 * (m : ℝ) - 3 / (m : ℝ) ≤ specRad G) :
    False := by
  let n := 4 * m + 1
  have hn : 0 < n := by omega
  have hm12 : (10 : ℝ) ^ 12 ≤ (m : ℝ) := ten_pow_le_real_m hm (by norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hm12]
  let nR : ℝ := (n : ℝ)
  have hnR_eq : nR = 4 * (m : ℝ) + 1 := by dsimp only [nR, n]; push_cast; ring
  obtain ⟨y, hy0, hysq, hyquad, hyrow⟩ := exists_perron_vec hn G
  have hy2 : ∀ i : Fin n, y i ≤ 2 := perron_entry_le_two hm12 G y hy0 hysq hyrow hspec
  let ybar : ℝ := (∑ i : Fin n, y i) / nR
  let V : ℝ := ∑ i : Fin n, (y i - ybar) ^ 2
  let T_miss : ℝ := ∑ i : Fin n, ∑ j : Fin n, if p' i ≠ p' j ∧ ¬ G.Adj i j then y i * y j else 0
  obtain ⟨hmaster, hV_le_two, hybar_sq_ge⟩ :=
    spectral_master_bounds hm12 G p' heIn hspec y ybar rfl hy0 hy2 hysq hyquad
  change (3 / 4 : ℝ) * nR * V + T_miss ≤ 3.001 * (m : ℝ) at hmaster
  change V ≤ 2 at hV_le_two
  let Mset := fun v => Finset.univ.filter (fun u => u ∉ B ∧ p' u ≠ p' v ∧ ¬ G.Adj v u)
  let c : Fin n → ℝ := fun v => ((Mset v).card : ℝ) / (m : ℝ)
  have hT_miss_ge : 2 * ∑ v ∈ S, y v * ∑ u ∈ Mset v, y u ≤ T_miss :=
    T_miss_ge_subset G p' B S hS_sub y hy0
  have hT_miss_S : ∑ v ∈ S, (2 * c v * (m : ℝ) * ybar * y v - 0.004 * (m : ℝ)) ≤ T_miss := by
    have h1 : ∀ v ∈ S, 2 * c v * (m : ℝ) * ybar * y v - 0.004 * (m : ℝ) ≤
        2 * (y v * ∑ u ∈ Mset v, y u) := by
      intro v _
      have hm_eq : c v * (m : ℝ) = ((Mset v).card : ℝ) := by
        dsimp only [c]; exact div_mul_cancel₀ _ hm_pos.ne'
      have h2 := sum_subset_ge_of_variance hm12 y ybar hV_le_two (Mset v)
      rw [← hm_eq] at h2
      have h3 : 2 * y v * (c v * (m : ℝ) * ybar - 0.001 * (m : ℝ)) ≤
          2 * y v * ∑ u ∈ Mset v, y u :=
        mul_le_mul_of_nonneg_left h2 (by linarith only [hy0 v])
      have h4 : 2 * y v * (0.001 * (m : ℝ)) ≤ 0.004 * (m : ℝ) := by nlinarith only [hy2 v, hm_pos]
      linarith only [h3, h4]
    calc ∑ v ∈ S, (2 * c v * (m : ℝ) * ybar * y v - 0.004 * (m : ℝ))
        ≤ ∑ v ∈ S, 2 * (y v * ∑ u ∈ Mset v, y u) := Finset.sum_le_sum h1
      _ = 2 * ∑ v ∈ S, y v * ∑ u ∈ Mset v, y u := (Finset.mul_sum _ _ _).symm
      _ ≤ T_miss := hT_miss_ge
  have hV_S : 3 * (m : ℝ) * ∑ v ∈ S, (y v - ybar) ^ 2 ≤ (3 / 4 : ℝ) * nR * V := by
    have h1 : ∑ v ∈ S, (y v - ybar) ^ 2 ≤ V :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have h2 : 3 * (m : ℝ) ≤ (3 / 4 : ℝ) * nR := by linarith only [hnR_eq]
    exact mul_le_mul h2 h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith only [hnR_eq, hm_pos])
  have hsum_quad : (m : ℝ) * ∑ v ∈ S, (3 * (y v - ybar) ^ 2 + 2 * c v * ybar * y v) ≤
      3.013 * (m : ℝ) := by
    have hS_r : (S.card : ℝ) ≤ 3 := by exact_mod_cast hS_card
    have hsum_004 : ∑ _v ∈ S, (0.004 * (m : ℝ)) ≤ 0.012 * (m : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      nlinarith only [hS_r, hm_pos]
    have hcomb : ∑ v ∈ S, (3 * (m : ℝ) * (y v - ybar) ^ 2 + 2 * c v * (m : ℝ) * ybar * y v) ≤
        3.013 * (m : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsub : ∑ v ∈ S, (2 * c v * (m : ℝ) * ybar * y v - 0.004 * (m : ℝ)) =
          (∑ v ∈ S, 2 * c v * (m : ℝ) * ybar * y v) - ∑ _v ∈ S, (0.004 * (m : ℝ)) :=
        Finset.sum_sub_distrib _ _
      linarith only [hT_miss_S, hsub, hsum_004, hV_S, hmaster]
    have hfac : (m : ℝ) * ∑ v ∈ S, (3 * (y v - ybar) ^ 2 + 2 * c v * ybar * y v) =
        ∑ v ∈ S, (3 * (m : ℝ) * (y v - ybar) ^ 2 + 2 * c v * (m : ℝ) * ybar * y v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    linarith only [hcomb, hfac]
  have hsum_quad' : ∑ v ∈ S, (3 * (y v - ybar) ^ 2 + 2 * c v * ybar * y v) ≤ 3.013 :=
    le_of_mul_le_mul_left (mul_comm (3.013 : ℝ) (m : ℝ) ▸ hsum_quad) hm_pos
  have hsq_comp : ∀ v ∈ S, c v * (6 - c v) / 3 * ybar ^ 2 ≤
      3 * (y v - ybar) ^ 2 + 2 * c v * ybar * y v := by
    intro v _
    have hid : 3 * (y v - ybar) ^ 2 + 2 * c v * ybar * y v =
        3 * (y v - (3 - c v) / 3 * ybar) ^ 2 + c v * (6 - c v) / 3 * ybar ^ 2 := by ring
    have hsqnn : 0 ≤ (y v - (3 - c v) / 3 * ybar) ^ 2 := sq_nonneg _
    linarith only [hid, hsqnn]
  have hfinal_lo : (9.5 / 3 : ℝ) * 0.999 ≤ (∑ v ∈ S, c v * (6 - c v) / 3) * ybar ^ 2 := by
    have hdef' : (9.5 / 3 : ℝ) ≤ ∑ v ∈ S, c v * (6 - c v) / 3 := by
      rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hdef (by norm_num)
    have hpos_sum : 0 ≤ ∑ v ∈ S, c v * (6 - c v) / 3 := by linarith only [hdef']
    exact mul_le_mul hdef' hybar_sq_ge (by norm_num) hpos_sum
  have hfinal_hi : (∑ v ∈ S, c v * (6 - c v) / 3) * ybar ^ 2 ≤ 3.013 := by
    rw [Finset.sum_mul]
    exact le_trans (Finset.sum_le_sum hsq_comp) hsum_quad'
  linarith only [hfinal_lo, hfinal_hi]

end SpectralContradiction

/-- Every `F`-free non-4-partite graph `G` on `4m + 1` vertices (`m ≥ M₀`) with
at least `6m² + m + 2` edges has spectral radius strictly less than `3m - 3/m`. -/
lemma specRad_lt_of_admissible_large_edges {m : ℕ} (hm : M0 ≤ m)
    (G : SimpleGraph (Fin (4 * m + 1)))
    (hadm : Admissible F 4 G)
    (hedges : 6 * m ^ 2 + m + 2 ≤ Nat.card G.edgeSet) :
    specRad G < 3 * (m : ℝ) - 3 / (m : ℝ) := by
  classical
  by_contra hge
  push Not at hge
  obtain ⟨p', B, A, _, hAne, hp'A, hAsing, hA_iff, hU, hp'indep, hnon, heIn, hsum_c⟩ :=
    good_parts_structure hm G hadm.1 hedges
  obtain ⟨S, hS_sub, hS_card, hdef⟩ :=
    exists_deficit_subset hm G hadm.1 hadm.2 p' B A hAne hp'A hAsing hA_iff hU hp'indep hnon hsum_c
  exact spectral_contradiction_of_deficit hm G p' B S hS_sub hS_card heIn hdef hge

end StructuralSpectralBound

end Disproof_2508_12855

/-! ## Step 7: Final disproof of `OMA.S_arxiv_2508_12855.main` -/

open OMA.S_arxiv_2508_12855 Disproof_2508_12855 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2508_12855.main) := by
  classical
  intro hmain
  obtain ⟨N, hN⟩ := hmain 8 4 F (by omega) F_chromaticNumber F_colorCritical
  let m := max N M0
  let n := 4 * m + 1
  have hm3 : 3 ≤ m := by
    have : M0 ≤ m := le_max_right N M0
    have h1 : 3 ≤ 10 ^ 100 := le_trans (by norm_num : 3 ≤ 10)
      (Nat.le_self_pow (n := 100) (a := 10) (by decide))
    have h2 : 10 ^ 100 ≤ M0 := by
      change 10 ^ 100 ≤ (10 ^ 100) ^ 5
      exact Nat.le_self_pow (n := 5) (a := 10 ^ 100) (by decide)
    omega
  have hn : N ≤ n := by
    have : N ≤ m := le_max_left N M0
    omega
  let admSet : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter (fun G => Admissible F 4 G)
  have hstar_adm : Admissible F 4 (G_star m) :=
    ⟨G_star_free, G_star_not_colorable_4 hm3⟩
  have hedge_adm : Admissible F 4 (G_edge m) :=
    ⟨G_edge_free, G_edge_not_colorable_4 hm3⟩
  have hne : admSet.Nonempty := ⟨G_star m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstar_adm⟩⟩
  obtain ⟨G_spex, hG_mem, hG_max⟩ := admSet.exists_max_image specRad hne
  have hG_adm : Admissible F 4 G_spex := (Finset.mem_filter.mp hG_mem).2
  have hG_spex_in : InSPEX F 4 G_spex := by
    refine ⟨hG_adm, fun G' hG' => ?_⟩
    exact hG_max G' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG'⟩)
  have hG_ex : InEX F 4 G_spex := hN n hn G_spex hG_spex_in
  have hspec_ge : 3 * (m : ℝ) - 3 / (m : ℝ) ≤ specRad G_spex :=
    le_trans (G_star_specRad_ge hm3) (hG_spex_in.2 (G_star m) hstar_adm)
  have hedges_ge : 6 * m ^ 2 + m + 2 ≤ Nat.card G_spex.edgeSet := by
    rw [← G_edge_card_edges hm3]
    exact hG_ex.2 (G_edge m) hedge_adm
  have hspec_lt : specRad G_spex < 3 * (m : ℝ) - 3 / (m : ℝ) :=
    specRad_lt_of_admissible_large_edges (le_max_right N M0) G_spex hG_adm hedges_ge
  linarith
