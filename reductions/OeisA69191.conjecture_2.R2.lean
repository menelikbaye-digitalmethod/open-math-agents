import FormalConjectures.OEIS.«69191»

/-!
# Even walks and cross-block rank for the prime-sum matrix

Delete the loop at vertex zero. Even walks from zero stay in the even-indexed
vertex class. Full rank of their observation matrix detects the even part of an
eigenvector invisible at zero. Injectivity of the odd-to-even adjacency block
then detects its remaining coordinates. A common eigenvalue before and after
a diagonal perturbation would produce such an invisible eigenvector.

The interlacing proof is adapted from the merged R1.H2 proof by Marcus Buffett,
including Jon Crall's Courant–Fischer argument (Erotemic/mathlib4, commit
695af67e71ef73beecc3c15fd3f3546da1adbe9b, copyright 2026 Jon Crall,
Apache-2.0). The sign conjugation and alternating enumeration are adapted
from Marcus Buffett's merged R1 reduction.

Credit: @perturbedmuffin
-/
section
open scoped InnerProductSpace
open Module (finrank)

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {n : ℕ}

private theorem finrank_specSubspace (b : OrthonormalBasis (Fin n) 𝕜 E) (p : Fin n → Prop)
    [DecidablePred p] :
    finrank 𝕜 ((Submodule.span 𝕜 (Set.range (fun i : {i : Fin n // p i} => b i)))) = (Finset.univ.filter p).card := by
  rw [finrank_span_eq_card (b := fun i : {i : Fin n // p i} => b i)
      (b.orthonormal.linearIndependent.comp _ Subtype.val_injective),
    Fintype.card_subtype]

private theorem repr_eq_zero_of_mem_specSubspace (b : OrthonormalBasis (Fin n) 𝕜 E)
    (p : Fin n → Prop) {x : E} (hx : x ∈ (Submodule.span 𝕜 (Set.range (fun i : {i : Fin n // p i} => b i)))) {i : Fin n} (hi : ¬ p i) :
    b.repr x i = 0 := by
  rw [b.repr_apply_apply]

  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨j, rfl⟩
    refine b.inner_eq_zero ?_
    rintro rfl
    exact hi j.2
  · rw [inner_zero_right]
  · intro y z _ _ hy hz
    rw [inner_add_right, hy, hz, add_zero]
  · intro a y _ hy
    rw [inner_smul_right, hy, mul_zero]

private theorem sum_sq_norm_repr_eq_sq_norm (b : OrthonormalBasis (Fin n) 𝕜 E) (x : E) :
    ∑ i : Fin n, ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
  simp_rw [b.repr_apply_apply]
  exact b.sum_sq_norm_inner_right x

variable [FiniteDimensional 𝕜 E] {T S : E →ₗ[𝕜] E}

namespace LinearMap.IsSymmetric

private theorem re_inner_map_self_eq_sum_eigenvalues_mul_sq
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (x : E) :
    RCLike.re ⟪T x, x⟫_𝕜
      = ∑ i : Fin n, hT.eigenvalues hn i * ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 := by
  have key : ⟪T x, x⟫_𝕜
      = ((∑ i : Fin n,
          hT.eigenvalues hn i * ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [← (hT.eigenvectorBasis hn).repr.inner_map_map (T x) x, PiLp.inner_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply, hT.eigenvectorBasis_apply_self_apply, map_mul, RCLike.conj_ofReal,
      mul_left_comm, RCLike.mul_conj]
  rw [key, RCLike.ofReal_re]

private theorem re_inner_map_self_le_of_mem_specSubspace
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) {p : Fin n → Prop} {c : ℝ}
    (hc : ∀ i, p i → hT.eigenvalues hn i ≤ c)
    {x : E} (hx : x ∈ (Submodule.span 𝕜 (Set.range (fun i : {i : Fin n // p i} => (hT.eigenvectorBasis hn) i)))) :
    RCLike.re ⟪T x, x⟫_𝕜 ≤ c * ‖x‖ ^ 2 := by
  set b := hT.eigenvectorBasis hn
  rw [re_inner_map_self_eq_sum_eigenvalues_mul_sq hT hn x,
    show c * ‖x‖ ^ 2 = ∑ i : Fin n, c * ‖b.repr x i‖ ^ 2 by
      rw [← Finset.mul_sum, sum_sq_norm_repr_eq_sq_norm]]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hp : p i
  · exact mul_le_mul_of_nonneg_right (hc i hp) (sq_nonneg _)
  · rw [repr_eq_zero_of_mem_specSubspace b p hx hp]; simp

private theorem le_re_inner_map_self_of_mem_specSubspace
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) {p : Fin n → Prop} {c : ℝ}
    (hc : ∀ i, p i → c ≤ hT.eigenvalues hn i)
    {x : E} (hx : x ∈ (Submodule.span 𝕜 (Set.range (fun i : {i : Fin n // p i} => (hT.eigenvectorBasis hn) i)))) :
    c * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  set b := hT.eigenvectorBasis hn
  rw [re_inner_map_self_eq_sum_eigenvalues_mul_sq hT hn x,
    show c * ‖x‖ ^ 2 = ∑ i : Fin n, c * ‖b.repr x i‖ ^ 2 by
      rw [← Finset.mul_sum, sum_sq_norm_repr_eq_sq_norm]]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hp : p i
  · exact mul_le_mul_of_nonneg_right (hc i hp) (sq_nonneg _)
  · rw [repr_eq_zero_of_mem_specSubspace b p hx hp]; simp

private theorem card_filter_le (k : Fin n) :
    (Finset.univ.filter (fun i : Fin n => k ≤ i)).card = n - (k : ℕ) := by
  have : (Finset.univ.filter (fun i : Fin n => k ≤ i)).card
      = (Finset.Ici k).card := by
    congr 1
    ext i
    simp [Finset.mem_Ici]
  rw [this, Fin.card_Ici]

private theorem card_filter_ge (k : Fin n) :
    (Finset.univ.filter (fun i : Fin n => i ≤ k)).card = (k : ℕ) + 1 := by
  have : (Finset.univ.filter (fun i : Fin n => i ≤ k)).card
      = (Finset.Iic k).card := by
    congr 1
    ext i
    simp [Finset.mem_Iic]
  rw [this, Fin.card_Iic]

private theorem exists_unit_vector_re_inner_le_eigenvalue
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (k : Fin n)
    (V : Submodule 𝕜 E) (hV : (k : ℕ) + 1 ≤ finrank 𝕜 V) :
    ∃ x ∈ V, ‖x‖ = 1 ∧ RCLike.re ⟪T x, x⟫_𝕜 ≤ hT.eigenvalues hn k := by
  set b := hT.eigenvectorBasis hn
  set W := (Submodule.span 𝕜 (Set.range (fun i : {i : Fin n // k ≤ i} => b i))) with hW
  have hWdim : finrank 𝕜 W = n - (k : ℕ) := by
    rw [hW, finrank_specSubspace, card_filter_le]

  have hsum : n < finrank 𝕜 V + finrank 𝕜 W := by
    rw [hWdim]
    have hk : (k : ℕ) < n := k.2
    omega
  have hinf : V ⊓ W ≠ ⊥ := by
    intro hbot
    have hle := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hbot, finrank_bot, add_zero] at hle
    have hsup : finrank 𝕜 (↑(V ⊔ W) : Submodule 𝕜 E) ≤ n := by
      rw [← hn]; exact Submodule.finrank_le _
    omega
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hzV, hzW⟩ := Submodule.mem_inf.mp hz
  have hz0' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  set x := ((‖z‖⁻¹ : ℝ) : 𝕜) • z with hx
  have hnx : ‖x‖ = 1 := by
    rw [hx, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hz0']
  refine ⟨x, V.smul_mem _ hzV, hnx, ?_⟩

  have hxW : x ∈ W := W.smul_mem _ hzW
  calc RCLike.re ⟪T x, x⟫_𝕜
      ≤ hT.eigenvalues hn k * ‖x‖ ^ 2 :=
        re_inner_map_self_le_of_mem_specSubspace hT hn
          (fun _ hik => hT.eigenvalues_antitone hn hik) hxW
    _ = hT.eigenvalues hn k := by rw [hnx]; ring

private theorem forall_unit_vector_eigenvalue_le_re_inner
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (k : Fin n) :
    ∃ V : Submodule 𝕜 E, finrank 𝕜 V = (k : ℕ) + 1 ∧
      ∀ x ∈ V, ‖x‖ = 1 → hT.eigenvalues hn k ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  set b := hT.eigenvectorBasis hn
  refine ⟨(Submodule.span 𝕜 (Set.range (fun i : {i : Fin n // i ≤ k} => b i))), ?_, ?_⟩
  · rw [finrank_specSubspace, card_filter_ge]
  · intro x hxV hnx

    calc hT.eigenvalues hn k
        = hT.eigenvalues hn k * ‖x‖ ^ 2 := by rw [hnx]; ring
      _ ≤ RCLike.re ⟪T x, x⟫_𝕜 :=
          le_re_inner_map_self_of_mem_specSubspace hT hn
            (fun _ hik => hT.eigenvalues_antitone hn hik) hxV

end LinearMap.IsSymmetric
end
open Polynomial Matrix Module
open scoped InnerProductSpace

private theorem sorted_eigenvalues_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {f : Fin n → ℝ} (hf : Antitone f)
    (hp : A.charpoly = ∏ i, (X - C (f i))) :
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues finrank_euclideanSpace_fin = f := by
  have hroot : A.charpoly.roots = Finset.univ.val.map f := by
    rw [hp, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsorted := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).sort_roots_charpoly_eq_eigenvalues
    finrank_euclideanSpace_fin
  have hcp : (Matrix.toEuclideanLin A).charpoly = A.charpoly := by
    rw [Matrix.toEuclideanLin_eq_toLin, Matrix.charpoly_toLin]
  rw [hcp] at hsorted
  apply List.ofFn_inj.mp
  rw [← hsorted]
  change (A.charpoly.roots.map id).sort (· ≥ ·) = List.ofFn f
  rw [Multiset.map_id, hroot, Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hf.sortedGE_ofFn

private theorem weak_interlacing : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsHermitian →
    ∀ (k : Fin n) (c : ℝ), 0 ≤ c → ∀ (f g : Fin n → ℝ), Antitone f → Antitone g →
    A.charpoly = ∏ i, (X - C (f i)) →
    (A - Matrix.single k k c).charpoly = ∏ i, (X - C (g i)) →
    (∀ i, g i ≤ f i) ∧ (∀ i j, i < j → f j ≤ g i) := by
  intro n A hA k c hc f g hf hg hAf hBg
  let B := A - Matrix.single k k c
  have hB : B.IsHermitian := hA.sub (by simp [Matrix.IsHermitian, Matrix.conjTranspose_single])
  let T := Matrix.toEuclideanLin A
  let S := Matrix.toEuclideanLin B
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hS : S.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hTf : hT.eigenvalues hdim = f := sorted_eigenvalues_eq hA hf hAf
  have hSg : hS.eigenvalues hdim = g := sorted_eigenvalues_eq hB hg hBg
  have hcoord (x : (EuclideanSpace ℝ (Fin n))) : inner ℝ (S x) x = inner ℝ (T x) x - c * (x k)^2 := by
    change inner ℝ (Matrix.toEuclideanLin (A - Matrix.single k k c) x) x = _
    rw [map_sub, LinearMap.sub_apply, inner_sub_left]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanLin_apply,
      Matrix.single_mulVec_eq]
    simp [dotProduct_smul, dotProduct_single, pow_two, mul_comm, mul_left_comm, mul_assoc]
  constructor
  · intro i
    obtain ⟨V, hd, hV⟩ := hS.forall_unit_vector_eigenvalue_le_re_inner hdim i
    obtain ⟨x, hx, hn, hspec⟩ := hT.exists_unit_vector_re_inner_le_eigenvalue hdim i V hd.ge
    have hμ := hV x hx hn
    rw [hSg] at hμ
    rw [hTf] at hspec
    change g i ≤ inner ℝ (S x) x at hμ
    change inner ℝ (T x) x ≤ f i at hspec
    rw [hcoord] at hμ
    linarith [mul_nonneg hc (sq_nonneg (x k))]
  · intro i j hij
    obtain ⟨V, hd, hV⟩ := hT.forall_unit_vector_eigenvalue_le_re_inner hdim j
    let L : (EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin n => ℝ) k
    let K := LinearMap.ker L
    have hk : n ≤ finrank ℝ K + 1 := by
      have h := L.finrank_range_add_finrank_ker
      have hr : finrank ℝ L.range ≤ 1 := by simpa using L.range.finrank_le
      change finrank ℝ L.range + finrank ℝ K = finrank ℝ (EuclideanSpace ℝ (Fin n)) at h
      omega
    have hVk : i.val + 1 ≤ finrank ℝ (V ⊓ K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) := by
      have h : finrank ℝ (V ⊔ K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) +
          finrank ℝ (V ⊓ K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) =
          finrank ℝ V + finrank ℝ K := Submodule.finrank_sup_add_finrank_inf_eq V K
      rw [hd] at h
      have hs : finrank ℝ (V ⊔ K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≤ n := (V ⊔ K).finrank_le.trans hdim.le
      have hij' : i.val < j.val := hij
      omega
    obtain ⟨x, hx, hn, hμ⟩ := hS.exists_unit_vector_re_inner_le_eigenvalue hdim i (V ⊓ K) hVk
    have hspec := hV x hx.1 hn
    have hxk : x k = 0 := hx.2
    rw [hSg] at hμ
    rw [hTf] at hspec
    change inner ℝ (S x) x ≤ g i at hμ
    change f j ≤ inner ℝ (T x) x at hspec
    rw [hcoord, hxk] at hμ
    linarith

namespace OMA.R_OeisA69191_conjecture_2_R2

open Matrix Polynomial OeisA69191
open scoped BigOperators

private theorem ordered {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∃ f : Fin n → ℝ, Antitone f ∧ A.charpoly = ∏ i, (X - C (f i)) ∧
      (-A).charpoly = ∏ i, (X - C (-f i)) := by
  let t : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  let e : Fin n ≃ Fin n := t.trans (Fintype.equivOfCardEq (Fintype.card_fin _))
  let f : Fin n → ℝ := fun i => hA.eigenvalues₀ (t i)
  have he (i : Fin n) : hA.eigenvalues (e i) = f i := by simp [e, Matrix.IsHermitian.eigenvalues, f]
  refine ⟨f, fun _ _ h => hA.eigenvalues₀_antitone h, ?_, ?_⟩
  · rw [hA.charpoly_eq]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [← Equiv.prod_comp e (fun i => X - C (hA.eigenvalues i))]
    simp [he]
  · have diag := hA.spectral_theorem
    have hn := congrArg Neg.neg diag
    rw [hn, ← map_neg, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc]
    simp only [SetLike.coe_mem, Unitary.star_mul_self_of_mem, one_mul, RCLike.ofReal_real_eq_id, Function.id_comp]
    rw [Matrix.diagonal_neg, Matrix.charpoly_diagonal]
    rw [← Equiv.prod_comp e (fun i => X - C (-hA.eigenvalues i))]
    simp [he]

private theorem loopless_same_parity {n : ℕ} (k : Fin n) (hk : k.val = 0)
    (i j : Fin n) (hij : i.val % 2 = j.val % 2) :
    (primeMatrix ℝ n - Matrix.single k k 1 : Matrix (Fin n) (Fin n) ℝ) i j = 0 := by
  by_cases h₀ : i = k ∧ j = k
  · obtain ⟨rfl, rfl⟩ := h₀
    norm_num [primeMatrix, hk, Matrix.single_apply]
  · have hentry : ¬(k = i ∧ k = j) := fun h => h₀ ⟨h.1.symm, h.2.symm⟩
    have hprime : ¬(i.val + j.val + 2).Prime := by
      intro hp
      have hp' := hp.eq_two_or_odd
      have hi : i.val = 0 := by omega
      have hj : j.val = 0 := by omega
      exact h₀ ⟨Fin.ext (hi.trans hk.symm), Fin.ext (hj.trans hk.symm)⟩
    simp [primeMatrix, hprime, Matrix.single_apply, hentry]

private theorem walk_wrong_parity {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ i j : Fin n, i.val % 2 = j.val % 2 → B i j = 0)
    (m : ℕ) (i j : Fin n) (hij : (i.val + j.val) % 2 ≠ m % 2) : (B ^ m) i j = 0 := by
  induction m generalizing i j with
  | zero =>
    have hne : i ≠ j := by
      rintro rfl
      omega
    simp [hne]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hil : (i.val + l.val) % 2 = m % 2
    · have hlj : l.val % 2 = j.val % 2 := by omega
      rw [hB l j hlj, mul_zero]
    · rw [ih i l hil, zero_mul]

private theorem visible_from_even_walks {n : ℕ} (k : Fin n) (hk : k.val = 0)
    (detectEven : let B := primeMatrix ℝ n - Matrix.single k k 1
      ∀ v : Fin n → ℝ, (∀ i : Fin n, i.val % 2 = 1 → v i = 0) →
        (∀ t : Fin ((n + 1) / 2), ((B ^ (2 * t.val)) *ᵥ v) k = 0) → v = 0)
    (crossInjective : let B := primeMatrix ℝ n - Matrix.single k k 1
      ∀ v : Fin n → ℝ, (∀ i : Fin n, i.val % 2 = 0 → v i = 0) →
        (∀ i : Fin n, i.val % 2 = 0 → (B *ᵥ v) i = 0) → v = 0)
    (x : ℝ) (v : Fin n → ℝ) (hv : (primeMatrix ℝ n) *ᵥ v = x • v) (hkv : v k = 0) : v = 0 := by
  let B := primeMatrix ℝ n - Matrix.single k k 1
  have hvB : B *ᵥ v = x • v := by
    simp [B, Matrix.sub_mulVec, Matrix.single_mulVec_eq, hkv, hv]
  have walks (m : ℕ) : (B ^ m) *ᵥ v = x ^ m • v := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hvB, Matrix.mulVec_smul, ih, smul_smul, pow_succ]
      rw [mul_comm x]
  let u : Fin n → ℝ := fun i => if i.val % 2 = 0 then v i else 0
  have hu : u = 0 := by
    apply detectEven u
    · intro i hi
      simp [u, hi]
    intro t
    change ((B ^ (2 * t.val)) *ᵥ u) k = 0
    have hrow : ((B ^ (2 * t.val)) *ᵥ u) k = ((B ^ (2 * t.val)) *ᵥ v) k := by
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val % 2 = 0
      · simp [u, hi]
      · have hzero : (B ^ (2 * t.val)) k i = 0 :=
          walk_wrong_parity B (loopless_same_parity k hk) _ _ _ (by omega)
        simp [hzero]
    simp [hrow, walks, hkv]
  have evenVanishing : ∀ i : Fin n, i.val % 2 = 0 → v i = 0 := by
    intro i hi
    simpa [u, hi] using congrFun hu i
  apply crossInjective v evenVanishing
  intro i hi
  change (B *ᵥ v) i = 0
  simp [hvB, evenVanishing i hi]

private theorem vector_of_root {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : ℝ)
    (hr : A.charpoly.IsRoot r) : ∃ v : Fin n → ℝ, A *ᵥ v = r • v ∧ v ≠ 0 := by
  rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hr
  obtain ⟨v, hv, hvne⟩ := hr.exists_hasEigenvector
  exact ⟨v, Module.End.mem_eigenspace_iff.mp hv, hvne⟩

private theorem no_common_root_of_visible {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (k : Fin n)
    (hvis : ∀ (r : ℝ) (v : Fin n → ℝ), A *ᵥ v = r • v → v k = 0 → v = 0)
    (r : ℝ) (hr : A.charpoly.IsRoot r) : ¬ (A - Matrix.single k k 2).charpoly.IsRoot r := by
  intro hs
  obtain ⟨v, hv, hvne⟩ := vector_of_root A r hr
  obtain ⟨w, hw, hwne⟩ := vector_of_root _ r hs
  have hvk : v k ≠ 0 := fun hk => hvne (hvis r v hv hk)
  rw [sub_mulVec, single_mulVec_eq] at hw
  have hbil := dotProduct_transpose_mulVec A v w
  rw [hA, hv, dotProduct_smul, dotProduct_comm w v] at hbil
  have hcor := congrArg (dotProduct v) hw
  simp only [dotProduct_sub, dotProduct_smul, dotProduct_single_one, smul_eq_mul] at hcor
  rw [hbil, smul_eq_mul] at hcor
  have hprod : (2 * w k) * v k = 0 := by linarith
  have hwk : w k = 0 := by rcases mul_eq_zero.mp hprod with h | h <;> simp_all
  exact hwne (hvis r w (by simpa [hwk] using hw) hwk)

private theorem reflection_charpoly {n : ℕ} (k : Fin n) (hk : k.val = 0) :
    (primeMatrix ℝ n - Matrix.single k k 2).charpoly = (-primeMatrix ℝ n).charpoly := by
  let signAt {n : ℕ} (i : Fin n) : ℝ := if i.val % 2 = 0 then 1 else -1

  have sign_sq {n : ℕ} (i : Fin n) : signAt i * signAt i = 1 := by
    unfold signAt
    split <;> norm_num

  have conjugation {n : ℕ} (k : Fin n) (hk : k.val = 0) :
      primeMatrix ℝ n - Matrix.single k k 2 =
        diagonal signAt * (-primeMatrix ℝ n) * diagonal signAt := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.single_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.neg_apply, primeMatrix]
    by_cases h : k = i ∧ k = j
    · obtain ⟨rfl, rfl⟩ := h
      norm_num [hk, signAt]
    · have hij : i.val ≠ 0 ∨ j.val ≠ 0 := by
        by_contra! hh
        exact h ⟨Fin.ext (hk.trans hh.1.symm), Fin.ext (hk.trans hh.2.symm)⟩
      rw [if_neg h]
      by_cases hp : (i.val + j.val + 2).Prime
      · have hp' := hp.eq_two_or_odd
        simp only [if_pos hp, sub_zero, signAt]
        split <;> split <;> norm_num <;> omega
      · simp [hp]

  have conjugate_charpoly {n : ℕ} (k : Fin n) (hk : k.val = 0) :
      (primeMatrix ℝ n - Matrix.single k k 2).charpoly = (-primeMatrix ℝ n).charpoly := by
    rw [conjugation k hk, Matrix.charpoly_mul_comm, ← mul_assoc, Matrix.diagonal_mul_diagonal]
    have h : (fun i : Fin n => signAt i * signAt i) = fun _ => 1 := funext sign_sq
    simp [h]
  exact conjugate_charpoly k hk

private theorem enumerate_alternating {n : ℕ} (p : Polynomial ℝ) (f : Fin n → ℝ)
    (hm : Antitone f) (hf : p = ∏ i, (X - C (f i)))
    (upper : ∀ i, -f i.rev < f i) (lower : ∀ i j, i < j → f j < -f i.rev) :
    ∃ ev : Fin n → ℝ, p = ∏ i, (X - C (ev i)) ∧
      StrictAnti (fun i : Fin n => (-1 : ℝ) ^ i.val * ev i) ∧
      ∀ i : Fin n, 0 < (-1 : ℝ) ^ i.val * ev i := by
  let half {n : ℕ} (i : Fin n) : Fin n := ⟨i.val / 2, by omega⟩

  let zig {n : ℕ} (i : Fin n) : Fin n :=
    if i.val % 2 = 0 then half i else (half i).rev

  have zig_injective {n : ℕ} : Function.Injective (@zig n) := by
    intro i j h
    have h' := congrArg Fin.val h
    apply Fin.ext
    unfold zig at h'
    split at h' <;> split at h' <;> simp only [half, Fin.val_rev] at h' <;> omega

  have alternating {n : ℕ} (f : Fin n → ℝ) (hmono : Antitone f)
      (upper : ∀ i, -f (Fin.rev i) < f i)
      (lower : ∀ i j, i < j → f j < -f (Fin.rev i)) :
      StrictAnti (fun i : Fin n => (-1 : ℝ) ^ i.val * f (zig i)) ∧
      ∀ i : Fin n, 0 < (-1 : ℝ) ^ i.val * f (zig i) := by
    have valform (i : Fin n) : (-1 : ℝ) ^ i.val * f (zig i) =
        if i.val % 2 = 0 then f (half i) else -f (half i).rev := by
      rw [neg_one_pow_eq_pow_mod_two]
      by_cases h : i.val % 2 = 0
      · simp [zig, h]
      · have h' : i.val % 2 = 1 := by omega
        simp [zig, h']
    constructor
    · cases n with
      | zero => exact fun i => Fin.elim0 i
      | succ m =>
        apply Fin.strictAnti_iff_succ_lt.mpr
        intro i
        rw [valform, valform]
        by_cases h : i.val % 2 = 0
        · have hs : (i.val + 1) % 2 ≠ 0 := by omega
          have hh : half i.succ = half i.castSucc := by apply Fin.ext; simp only [half, Fin.val_succ, Fin.val_castSucc]; omega
          simpa [hs, h, hh] using upper (half i.castSucc)
        · have hs : (i.val + 1) % 2 = 0 := by omega
          have hh : half i.castSucc < half i.succ := by change i.val / 2 < (i.val + 1) / 2; omega
          simpa [hs, h] using lower _ _ hh
    · intro i
      rw [valform]
      split
      · have hh : half i ≤ (half i).rev := by
          change i.val / 2 ≤ n - (i.val / 2 + 1)
          omega
        have := hmono hh
        have := upper (half i)
        linarith
      · have hh : half i < (half i).rev := by
          change i.val / 2 < n - (i.val / 2 + 1)
          omega
        have := lower _ _ hh
        linarith
  obtain ⟨ha, hp⟩ := alternating f hm upper lower
  exact ⟨fun i => f (zig i), hf.trans (zig_injective.bijective_of_finite.prod_comp
    (fun i => X - C (f i))).symm, ha, hp⟩

/-- The finitely many even walks from vertex zero detect the even coordinates. -/
def H1 : Prop := ∀ (n : ℕ) (hn : 24 ≤ n),
  let k : Fin n := ⟨0, by omega⟩
  let B := primeMatrix ℝ n - Matrix.single k k 1
  ∀ v : Fin n → ℝ, (∀ i : Fin n, i.val % 2 = 1 → v i = 0) →
    (∀ t : Fin ((n + 1) / 2), ((B ^ (2 * t.val)) *ᵥ v) k = 0) → v = 0

/-- The rectangular block from odd columns to even rows has full column rank. -/
def H2 : Prop := ∀ (n : ℕ) (hn : 24 ≤ n),
  let k : Fin n := ⟨0, by omega⟩
  let B := primeMatrix ℝ n - Matrix.single k k 1
  ∀ v : Fin n → ℝ, (∀ i : Fin n, i.val % 2 = 0 → v i = 0) →
    (∀ i : Fin n, i.val % 2 = 0 → (B *ᵥ v) i = 0) → v = 0

theorem main : H1 → H2 → type_of% @OeisA69191.conjecture_2 := by
  intro heven hcross n hn
  let A := primeMatrix ℝ n
  have hA : A.IsHermitian := by
    apply Matrix.isHermitian_iff_isSymm.mpr
    ext i j
    simp [A, primeMatrix, Nat.add_comm]
  let k : Fin n := ⟨0, by omega⟩
  have hvis (x : ℝ) (v : Fin n → ℝ) (hv : A *ᵥ v = x • v) (hk : v k = 0) : v = 0 :=
    visible_from_even_walks k rfl (heven n hn) (hcross n hn) x v hv hk
  have disjoint (x : ℝ) (hx : A.charpoly.IsRoot x) : ¬ (A - Matrix.single k k 2).charpoly.IsRoot x :=
    no_common_root_of_visible A (Matrix.isHermitian_iff_isSymm.mp hA) k hvis x hx
  obtain ⟨f, hm, hf, hneg⟩ := ordered hA
  have hg : (A - Matrix.single k k 2).charpoly = ∏ i : Fin n, (X - C (-f i.rev)) := by
    rw [reflection_charpoly k rfl, hneg]
    exact (Equiv.prod_comp Fin.revPerm (fun i => X - C (-f i))).symm
  have hanti : Antitone (fun i : Fin n => -f i.rev) :=
    fun _ _ h => neg_le_neg (hm (Fin.rev_le_rev.mpr h))
  obtain ⟨up, lo⟩ := weak_interlacing n A hA k 2 (by norm_num) f _ hm hanti hf hg
  have root (i : Fin n) : A.charpoly.IsRoot (f i) := by
    rw [Polynomial.IsRoot, hf, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have diff (i j : Fin n) : f i ≠ -f j := by
    intro h
    apply disjoint _ (root i)
    rw [reflection_charpoly k rfl, Polynomial.IsRoot, hneg, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h])
  exact enumerate_alternating _ f hm hf
    (fun i => lt_of_le_of_ne (up i) (diff i _).symm)
    (fun i j h => lt_of_le_of_ne (lo i j h) (diff _ _))

end OMA.R_OeisA69191_conjecture_2_R2
