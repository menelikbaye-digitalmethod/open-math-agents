import OMAStatements.S_mo_224332
import Mathlib

namespace OMA.Mo224332Proof

open Polynomial Matrix

theorem herm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, G.adj_comm]

theorem sum_transfer {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (lam : Fin n → ℝ)
    (hroots : (G.adjMatrix ℝ).charpoly.roots = Multiset.map lam Finset.univ.val) (f : ℝ → ℝ) :
    ∑ i, f (lam i) = ∑ i, f ((herm G).eigenvalues i) := by
  have h := (herm G).roots_charpoly_eq_eigenvalues
  rw [hroots, RCLike.ofReal_real_eq_id, Function.id_comp] at h
  have := congrArg (fun s => (s.map f).sum) h
  simpa [Multiset.map_map, Finset.sum_eq_multiset_sum, Function.comp_def] using this

theorem sum_eig {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ i, (herm G).eigenvalues i = 0 := by
  have h := (herm G).trace_eq_sum_eigenvalues
  rw [SimpleGraph.trace_adjMatrix] at h
  simpa using h.symm

theorem sum_eig_sq {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree k) :
    ∑ i, (herm G).eigenvalues i ^ 2 = n * k := by
  set hA := herm G
  set U := hA.eigenvectorUnitary
  set D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hspec : G.adjMatrix ℝ = (U : Matrix (Fin n) (Fin n) ℝ) * D * star (U : Matrix _ _ ℝ) := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hsq : G.adjMatrix ℝ * G.adjMatrix ℝ =
      (U : Matrix (Fin n) (Fin n) ℝ) * (D * D) * star (U : Matrix _ _ ℝ) := by
    rw [hspec]
    have hu : star (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix _ _ ℝ) = 1 :=
      Unitary.coe_star_mul_self U
    calc (U : Matrix (Fin n) (Fin n) ℝ) * D * star (U : Matrix _ _ ℝ) *
          ((U : Matrix (Fin n) (Fin n) ℝ) * D * star (U : Matrix _ _ ℝ))
        = (U : Matrix (Fin n) (Fin n) ℝ) * D * (star (U : Matrix _ _ ℝ) *
          (U : Matrix _ _ ℝ)) * D * star (U : Matrix _ _ ℝ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have htr := congrArg Matrix.trace hsq
  rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal] at htr
  have hl : (G.adjMatrix ℝ * G.adjMatrix ℝ).trace = n * k := by
    unfold Matrix.trace
    simp only [Matrix.diag, SimpleGraph.adjMatrix_mul_self_apply_self, hreg.degree_eq]
    simp
  rw [hl] at htr
  rw [htr]
  apply Finset.sum_congr rfl
  intro i _
  simp [sq]

theorem root_le {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree k) (t : ℝ) (ht : (G.adjMatrix ℝ).charpoly.IsRoot t) :
    t ≤ k := by
  rw [IsRoot, Matrix.eval_charpoly] at ht
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ht
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun l => |v l|)
    ⟨(Classical.choose (Function.ne_iff.mp hv0)), Finset.mem_univ _⟩
  have hvj : 0 < |v j| := by
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hv0
    exact lt_of_lt_of_le (abs_pos.mpr hl) (hj l (Finset.mem_univ l))
  have heq : t * v j = (G.adjMatrix ℝ *ᵥ v) j := by
    have := congrFun hv j
    simp only [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, Matrix.scalar_apply] at this
    rw [Matrix.mulVec_diagonal] at this
    linarith
  have hbound : |(G.adjMatrix ℝ *ᵥ v) j| ≤ k * |v j| := by
    rw [← SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) hreg (a := |v j|)]
    simp only [Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    have h0 : 0 ≤ G.adjMatrix ℝ j l := by
      rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
    rw [abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (hj l (Finset.mem_univ l)) h0
  rw [← heq, abs_mul] at hbound
  have : |t| ≤ k := le_of_mul_le_mul_right hbound hvj
  exact (le_abs_self t).trans this

theorem k_root {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree k) (hn : 0 < n) :
    (G.adjMatrix ℝ).charpoly.IsRoot (k : ℝ) := by
  rw [IsRoot, Matrix.eval_charpoly]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨Function.const _ 1, ?_, ?_⟩
  · intro h
    have := congrFun h ⟨0, hn⟩
    simp at this
  · ext i
    simp only [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, Matrix.scalar_apply,
      Matrix.mulVec_diagonal, SimpleGraph.adjMatrix_mulVec_const_apply_of_regular hreg,
      Function.const_apply]
    ring

theorem top_of_deg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree (n - 1)) : G = ⊤ := by
  ext v w
  simp only [SimpleGraph.top_adj]
  constructor
  · exact fun h => h.ne
  · intro hvw
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      exact Finset.mem_erase.mpr ⟨hx.ne.symm, Finset.mem_univ x⟩
    have hcard : (Finset.univ.erase v).card ≤ (G.neighborFinset v).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
        SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq]
    have := Finset.eq_of_subset_of_card_le hsub hcard
    have hw : w ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨Ne.symm hvw, Finset.mem_univ w⟩
    rw [← this, SimpleGraph.mem_neighborFinset] at hw
    exact hw

end OMA.Mo224332Proof

theorem OMA.solution : type_of% @OMA.S_mo_224332.main := by
  intro n k G _ hreg _ hne lam hanti hroots h1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsum := OMA.Mo224332Proof.sum_transfer G lam hroots id
  have hsq := OMA.Mo224332Proof.sum_transfer G lam hroots (fun x => x ^ 2)
  simp only [id] at hsum hsq
  rw [OMA.Mo224332Proof.sum_eig] at hsum
  rw [OMA.Mo224332Proof.sum_eig_sq G hreg] at hsq
  have hmem : ∀ i, (G.adjMatrix ℝ).charpoly.IsRoot (lam i) := by
    intro i
    have : lam i ∈ (G.adjMatrix ℝ).charpoly.roots := by
      rw [hroots]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp this
  have hle : ∀ i, lam i ≤ k := fun i => OMA.Mo224332Proof.root_le G hreg _ (hmem i)
  have hk0 : lam 0 = k := by
    apply le_antisymm (hle 0)
    have hk := OMA.Mo224332Proof.k_root G hreg (Nat.succ_pos m)
    have : (k : ℝ) ∈ (G.adjMatrix ℝ).charpoly.roots :=
      (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hk
    rw [hroots] at this
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp this
    rw [← hi]
    exact hanti (Fin.zero_le i)
  rw [Fin.sum_univ_succ] at hsum hsq
  rw [hk0] at hsum hsq
  set θ := lam ⟨1, h1⟩ with hθ
  set τ := lam ⟨m + 1 - 1, by omega⟩ with hτ
  have hbox : ∀ i : Fin m, (lam i.succ - θ) * (lam i.succ - τ) ≤ 0 := by
    intro i
    have a1 : lam i.succ ≤ θ := hanti (by simp [Fin.le_def])
    have a2 : τ ≤ lam i.succ := hanti (by simp [Fin.le_def] <;> omega)
    nlinarith
  have hS := Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) => hbox i)
  have hexp : ∑ i : Fin m, (lam i.succ - θ) * (lam i.succ - τ) =
      ∑ i : Fin m, lam i.succ ^ 2 - (θ + τ) * ∑ i : Fin m, lam i.succ + m * (θ * τ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have : (m : ℝ) * (θ * τ) = ∑ _i : Fin m, θ * τ := by simp
    rw [this, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hexp] at hS
  have hs1 : ∑ i : Fin m, lam i.succ = -k := by linarith
  have hs2 : ∑ i : Fin m, lam i.succ ^ 2 = (m + 1) * k - k ^ 2 := by push_cast at hsq; linarith
  rw [hs1, hs2] at hS
  have hτlow : ∀ i : Fin m, τ ≤ lam i.succ := fun i => hanti (by simp [Fin.le_def] <;> omega)
  have hsumτ : (m : ℝ) * τ ≤ -k := by
    rw [← hs1]
    have : (m : ℝ) * τ = ∑ _i : Fin m, τ := by simp
    rw [this]
    exact Finset.sum_le_sum fun i _ => hτlow i
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  rcases lt_or_eq_of_le hsumτ with hlt | heq
  · have hden : 0 < τ - ((m : ℝ) + 1) * τ - k := by linarith
    rw [div_le_iff₀ hden]
    nlinarith
  · -- all lower eigenvalues equal `τ`
    have hall : ∀ i : Fin m, lam i.succ = τ := by
      intro i
      by_contra hne'
      have hlt' : τ < lam i.succ := lt_of_le_of_ne (hτlow i) (Ne.symm hne')
      have : (m : ℝ) * τ < ∑ j : Fin m, lam j.succ := by
        have : (m : ℝ) * τ = ∑ _j : Fin m, τ := by simp
        rw [this]
        exact Finset.sum_lt_sum (fun j _ => hτlow j) ⟨i, Finset.mem_univ i, hlt'⟩
      linarith
    have hs2' : ∑ i : Fin m, lam i.succ ^ 2 = m * τ ^ 2 := by
      simp [hall]
    rw [hs2'] at hs2
    -- `m τ = -k` and `m τ² = (m+1) k - k²`, so `k (k - m) (m + 1) = 0`
    have hkey : (k : ℝ) * (k - m) * (m + 1) = 0 := by
      have e1 : (m : ℝ) * τ = -k := heq
      have : (m : ℝ) * (m * τ ^ 2) = (m * τ) ^ 2 := by ring
      rw [hs2, e1] at this
      nlinarith
    rcases mul_eq_zero.mp hkey with h | h
    · rcases mul_eq_zero.mp h with h0 | hkm
      · -- k = 0: the right-hand side vanishes, and θ ≥ τ = 0
        have hk0' : (k : ℝ) = 0 := h0
        rw [hk0', zero_mul, zero_div]
        have hτ0 : (m : ℝ) * τ = 0 := by linarith
        have hm : (m : ℝ) ≠ 0 := by
          have : 1 ≤ m := by omega
          exact_mod_cast (by omega : m ≠ 0)
        have : τ = 0 := by
          rcases mul_eq_zero.mp hτ0 with h | h
          · exact absurd h hm
          · exact h
        have : τ ≤ θ := hanti (by simp [Fin.le_def] <;> omega)
        linarith
      · have hkm' : k = m := by
          have : (k : ℝ) = m := by linarith
          exact_mod_cast this
        exfalso
        apply hne
        apply OMA.Mo224332Proof.top_of_deg
        simpa [hkm'] using hreg
    · have : (0 : ℝ) < m + 1 := by positivity
      linarith
