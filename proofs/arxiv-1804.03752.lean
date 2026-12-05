import OMAStatements.S_arxiv_1804_03752

/-!
# Clique number lower bound for triangle-free graphs (arXiv 1804.03752), Section 3.1

Source: Clive Elphick, Pawel Wocjan, *Conjectured lower bound for the clique number of a graph*,
arXiv:1804.03752, Section 3.1 (proof for triangle-free graphs).

With the eigenvalues `μᵢ` of the adjacency matrix `A`, `∑ μᵢ² = tr A² = 2m` and
`∑ μᵢ³ = tr A³ = 6t = 0`. The Rayleigh bound `xᵀ A x ≤ μ₁ xᵀ x` gives `μ₁ ≥ 2m/n` (with
`x = 1`) and, applied to `|v|` for a unit eigenvector `v`, `|μᵢ| ≤ μ₁`. Hence
`μ₁³ ≤ ∑_{μᵢ>0} μᵢ³ = ∑_{μᵢ<0} |μᵢ|³ ≤ μ₁ s⁻`, so `μ₁² ≤ s⁻`, and
`s⁺ (2m/n)² ≤ s⁺ μ₁² ≤ s⁺ s⁻ ≤ m²`, i.e. `√(s⁺) ≤ n/2`, as in the source.
-/

namespace OMA.P_arxiv_1804_03752

open Matrix OMA.S_arxiv_1804_03752

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem hermitian : (G.adjMatrix ℝ).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact G.isSymm_adjMatrix

/-- The orthogonal matrix of eigenvectors. -/
noncomputable def U : Matrix V V ℝ := ((hermitian G).eigenvectorUnitary : Matrix V V ℝ)

/-- The eigenvalues. -/
noncomputable def μ : V → ℝ := (hermitian G).eigenvalues

theorem spectral : G.adjMatrix ℝ = U G * Matrix.diagonal (μ G) * star (U G) := by
  have h := (hermitian G).spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  have e : (RCLike.ofReal ∘ (hermitian G).eigenvalues : V → ℝ) = (hermitian G).eigenvalues := by
    funext i; simp
  rw [e] at h
  unfold U μ
  exact h

theorem star_mul_U : star (U G) * U G = 1 := Unitary.coe_star_mul_self _

theorem U_mul_star : U G * star (U G) = 1 := Unitary.coe_mul_star_self _

theorem star_U : star (U G) = (U G)ᵀ := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

theorem vecMul_U (x : V → ℝ) : x ᵥ* U G = star (U G) *ᵥ x := by
  rw [star_U, Matrix.mulVec_transpose]

theorem trace_pow (k : ℕ) : ((G.adjMatrix ℝ) ^ k).trace = ∑ i, μ G i ^ k := by
  have hp : ∀ k : ℕ, (U G * Matrix.diagonal (μ G) * star (U G)) ^ k =
      U G * Matrix.diagonal (μ G) ^ k * star (U G) := by
    intro k
    induction k with
    | zero => simp [U_mul_star]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      congr 1
      rw [← Matrix.mul_assoc (star (U G)) (U G), star_mul_U, Matrix.one_mul]
  rw [spectral G, hp, Matrix.diagonal_pow, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    star_mul_U, Matrix.one_mul, Matrix.trace_diagonal]
  rfl

theorem quad (x : V → ℝ) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = ∑ j, μ G j * ((star (U G) *ᵥ x) j) ^ 2 := by
  rw [spectral G, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    vecMul_U, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mulVec_diagonal]
  ring

theorem norm_eq (x : V → ℝ) : x ⬝ᵥ x = ∑ j, ((star (U G) *ᵥ x) j) ^ 2 := by
  calc x ⬝ᵥ x = x ⬝ᵥ (U G *ᵥ (star (U G) *ᵥ x)) := by
        rw [Matrix.mulVec_mulVec, U_mul_star, Matrix.one_mulVec]
    _ = (x ᵥ* U G) ⬝ᵥ (star (U G) *ᵥ x) := Matrix.dotProduct_mulVec _ _ _
    _ = (star (U G) *ᵥ x) ⬝ᵥ (star (U G) *ᵥ x) := by rw [vecMul_U]
    _ = _ := by simp only [dotProduct, sq]

theorem adj_nonneg (j k : V) : 0 ≤ G.adjMatrix ℝ j k := by
  rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num

theorem rayleigh {i₀ : V} (hi₀ : ∀ i, μ G i ≤ μ G i₀) (x : V → ℝ) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ μ G i₀ * (x ⬝ᵥ x) := by
  rw [quad, norm_eq G, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (hi₀ j) (sq_nonneg _)

theorem abs_eig {i₀ : V} (hi₀ : ∀ i, μ G i ≤ μ G i₀) (i : V) : |μ G i| ≤ μ G i₀ := by
  set x : V → ℝ := U G *ᵥ Pi.single i 1 with hx
  have hy : star (U G) *ᵥ x = Pi.single i 1 := by
    rw [hx, Matrix.mulVec_mulVec, star_mul_U, Matrix.one_mulVec]
  have hq : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = μ G i := by
    rw [quad, hy, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_apply, hj]
    · simp
  have hn : x ⬝ᵥ x = 1 := by
    rw [norm_eq G, hy, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_apply, hj]
    · simp
  set ax : V → ℝ := fun j => |x j| with hax
  have h1 : |x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)| ≤ ax ⬝ᵥ (G.adjMatrix ℝ *ᵥ ax) := by
    simp only [Matrix.mulVec, dotProduct, hax]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_nonneg (adj_nonneg G j k)]
  have h2 : ax ⬝ᵥ ax = x ⬝ᵥ x := by
    simp only [dotProduct, hax, abs_mul_abs_self]
  have h3 := rayleigh G hi₀ ax
  rw [h2, hn, mul_one] at h3
  rw [← hq]
  exact h1.trans h3

theorem sPlus_eq : sPlus G = ∑ i, if 0 < μ G i then μ G i ^ 2 else 0 := by
  unfold sPlus
  rw [(hermitian G).roots_charpoly_eq_eigenvalues]
  have e : (RCLike.ofReal ∘ (hermitian G).eigenvalues : V → ℝ) = μ G := by
    funext i; simp [μ]
  rw [e, Multiset.filter_map, Multiset.map_map, ← Finset.sum_filter]
  rfl

theorem trace_two :
    ((G.adjMatrix ℝ) ^ 2).trace = ∑ i, ∑ j, G.adjMatrix ℝ i j := by
  simp only [Matrix.trace, Matrix.diag, sq, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [SimpleGraph.adjMatrix_apply, G.adj_comm j i]
  split_ifs <;> norm_num

theorem trace_three (hG : G.CliqueFree 3) : ((G.adjMatrix ℝ) ^ 3).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro k _
  rcases em (G.Adj i k ∧ G.Adj k j ∧ G.Adj j i) with ⟨h1, h2, h3⟩ | h
  · exact absurd (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, h3.symm, h2⟩) (hG _)
  · simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp_all

theorem main_proof : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.CliqueFree 3 →
    (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - Real.sqrt (sPlus G)) ≤ G.cliqueNum := by
  intro V _ _ _ G _ hG
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max (μ G)
  set M := μ G i₀ with hMdef
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set T : ℝ := ∑ i, ∑ j, G.adjMatrix ℝ i j with hTdef
  have h2 : ∑ i, μ G i ^ 2 = T := by rw [← trace_pow, trace_two]
  have h3 : ∑ i, μ G i ^ 3 = 0 := by rw [← trace_pow, trace_three G hG]
  have hb : ∀ i, |μ G i| ≤ M := abs_eig G hi₀
  have hTM : T ≤ M * n := by
    have h := rayleigh G hi₀ (fun _ => 1)
    have e1 : (fun _ : V => (1 : ℝ)) ⬝ᵥ (G.adjMatrix ℝ *ᵥ fun _ => 1) = T := by
      simp [dotProduct, Matrix.mulVec, hTdef]
    have e2 : (fun _ : V => (1 : ℝ)) ⬝ᵥ (fun _ => 1) = n := by simp [dotProduct, hn]
    rw [e1, e2] at h
    exact h
  rw [sPlus_eq]
  set sp := ∑ i, if 0 < μ G i then μ G i ^ 2 else 0 with hsp
  have hsp0 : 0 ≤ sp := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => adj_nonneg G i j
  rcases hT0.lt_or_eq with hTpos | hTz
  · -- there is an edge, so `ω ≥ 2`
    have hedge : ∃ j k, G.Adj j k := by
      by_contra hne
      push Not at hne
      have : T = 0 := by
        rw [hTdef]
        apply Finset.sum_eq_zero; intro j _
        apply Finset.sum_eq_zero; intro k _
        simp [SimpleGraph.adjMatrix_apply, hne j k]
      linarith
    obtain ⟨j, k, hjk⟩ := hedge
    have hω : (2 : ℝ) ≤ G.cliqueNum := by
      have hc : G.IsClique (({j, k} : Finset V) : Set V) := by
        rw [Finset.coe_pair, SimpleGraph.isClique_pair]; intro _; exact hjk
      have := SimpleGraph.IsClique.card_le_cliqueNum (tc := hc)
      rw [Finset.card_pair hjk.ne] at this
      exact_mod_cast this
    have hMpos : 0 < M := by
      by_contra hM; push Not at hM; nlinarith
    set sn := ∑ i, if μ G i < 0 then μ G i ^ 2 else 0 with hsn
    have hsum : sp + sn = T := by
      rw [hsp, hsn, ← Finset.sum_add_distrib, ← h2]
      apply Finset.sum_congr rfl; intro i _
      rcases lt_trichotomy (μ G i) 0 with h | h | h
      · simp [h, not_lt.mpr h.le]
      · simp [h]
      · simp [h, not_lt.mpr h.le]
    set P3 := ∑ i, if 0 < μ G i then μ G i ^ 3 else 0 with hP3
    set N3 := ∑ i, if μ G i < 0 then -(μ G i ^ 3) else 0 with hN3
    have hPN : P3 = N3 := by
      have : P3 - N3 = ∑ i, μ G i ^ 3 := by
        rw [hP3, hN3, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _
        rcases lt_trichotomy (μ G i) 0 with h | h | h
        · simp [h, not_lt.mpr h.le]
        · simp [h]
        · simp [h, not_lt.mpr h.le]
      linarith
    have hP3ge : M ^ 3 ≤ P3 := by
      have := Finset.single_le_sum (f := fun i => if 0 < μ G i then μ G i ^ 3 else 0)
        (fun i _ => by split_ifs with h <;> [positivity; exact le_refl 0]) (Finset.mem_univ i₀)
      simp only [← hMdef, hMpos, if_true] at this
      exact this
    have hN3le : N3 ≤ M * sn := by
      rw [hN3, hsn, Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      split_ifs with h
      · have hab := hb i
        rw [abs_of_neg h] at hab
        nlinarith [sq_nonneg (μ G i)]
      · simp
    have hM2 : M ^ 2 ≤ sn := by nlinarith
    have hsp_le : sp * M ^ 2 ≤ T ^ 2 / 4 := by nlinarith [sq_nonneg (sp - sn)]
    have hsp_n : sp ≤ n ^ 2 / 4 := by
      have hMn : T ^ 2 ≤ M ^ 2 * n ^ 2 := by nlinarith
      have : sp * T ^ 2 ≤ n ^ 2 / 4 * T ^ 2 := by nlinarith
      exact le_of_mul_le_mul_right this (by positivity)
    have hsq : Real.sqrt sp ≤ n / 2 := by
      have := Real.sqrt_le_sqrt (show sp ≤ (n / 2) ^ 2 by nlinarith)
      rwa [Real.sqrt_sq (by positivity)] at this
    have hden : 0 < n - Real.sqrt sp := by linarith
    rw [div_le_iff₀ hden]
    nlinarith
  · -- no edges: all eigenvalues vanish
    have hall : ∀ i, μ G i = 0 := by
      have h0 : ∑ i, μ G i ^ 2 = 0 := by rw [h2, ← hTz]
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (μ G i))).mp h0 i
        (Finset.mem_univ i)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    have hsp' : sp = 0 := by
      rw [hsp]; apply Finset.sum_eq_zero; intro i _; simp [hall i]
    rw [hsp', Real.sqrt_zero, sub_zero, div_self hnpos.ne']
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    have hc : G.IsClique (({v} : Finset V) : Set V) := by
      rw [Finset.coe_singleton]; exact SimpleGraph.isClique_singleton v
    have := SimpleGraph.IsClique.card_le_cliqueNum (tc := hc)
    rw [Finset.card_singleton] at this
    exact_mod_cast this

end OMA.P_arxiv_1804_03752

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_03752.main :=
  OMA.P_arxiv_1804_03752.main_proof
