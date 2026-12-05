import OMAReductions.R_arxiv_1810_06660_R3
import Mathlib

/-!
# Finite order and absolute multiplicity bounds for the low-degree SRG branch

The parameter equations constrain the order. The standard absolute bound
follows by embedding each nonprincipal eigenspace as a spherical two-distance
family and bounding the dimension of its linear and quadratic features.
This certifies six additional exclusions in either graph orientation.

The spectral decomposition follows the existing R3 proof by @EmadY.
-/

namespace OMA.R_arxiv_1810_06660_R3_H1_R1

open SimpleGraph

open Nat Finset OMA.R_arxiv_1810_06660_R3

private def possibleLarge (k l m : ℕ) : Prop :=
  let n := k+1+(k*(k-l-1))/m
  let delta : ℤ := ((l : ℤ)-m)^2+4*((k : ℤ)-m)
  let d := delta.toNat.sqrt
  100 < n ∧ Even n ∧ (d : ℤ)^2 = delta ∧
    (2*(d : ℤ)) ∣ 2*(k : ℤ)+((n : ℤ)-1)*((l : ℤ)-m)-((n : ℤ)-1)*d

private instance (k l m : ℕ) : Decidable (possibleLarge k l m) := by
  unfold possibleLarge
  infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem excluded (k : ℕ) (hk : k ≤ 18) :
    ∀ l m : Fin 19, ¬ possibleLarge k l.val m.val := by
  interval_cases k <;> decide +kernel

private theorem order_le_hundred_of_low_degree {n k l m d f g : ℕ}
    (hk : k ≤ 18) (hl : l+2 ≤ k) (hm : 1 ≤ m) (hmk : m < k)
    (hn : k+1 ≤ n) (heven : Even n)
    (hpar : k*(k-l-1) = (n-k-1)*m)
    (hdelta : ((l : ℤ)-m)^2+4*((k : ℤ)-m) = (d : ℤ)^2)
    (hfg : f+g = n-1)
    (htrace : 2*(k : ℤ)+((n : ℤ)-1)*((l : ℤ)-m)+((f : ℤ)-g)*d=0) :
    n ≤ 100 := by
  have hquot : (k*(k-l-1))/m = n-k-1 := by
    rw [hpar, Nat.mul_div_cancel _ (by omega : 0 < m)]
  have hnform : k+1+(k*(k-l-1))/m = n := by omega
  have hd : Int.toNat (((l : ℤ)-m)^2+4*((k : ℤ)-m)) = d^2 := by
    rw [hdelta, ← Nat.cast_pow, Int.toNat_natCast]
  have hd' : Nat.sqrt (Int.toNat (((l : ℤ)-m)^2+4*((k : ℤ)-m))) = d := by
    rw [hd, Nat.sqrt_eq']
  have hz : (f : ℤ)+(g : ℤ) = (n : ℤ)-1 := by omega
  have hdvd : 2*(d : ℤ) ∣ 2*(k : ℤ)+((n : ℤ)-1)*((l : ℤ)-m)-((n : ℤ)-1)*d := by
    refine ⟨-(f : ℤ), ?_⟩
    linear_combination htrace + (d : ℤ) * hz
  by_contra! hlarge
  apply excluded k hk ⟨l, by omega⟩ ⟨m, by omega⟩
  unfold possibleLarge
  simp only []
  rw [hnform, hd']
  exact ⟨hlarge, heven, hdelta.symm, hdvd⟩


private def allowedOrder (n : ℕ) : Prop :=
  n ∈ ({16,26,28,36,40,50,56,64,66,70,76,78,82,88,96,100} : Finset ℕ)

private instance (n : ℕ) : Decidable (allowedOrder n) := by
  unfold allowedOrder
  infer_instance

private def feasible (n k m : ℕ) : Prop :=
  let product := (n-k-1)*m
  let j := product/k
  let l := k-1-j
  let disc : ℤ := ((l : ℤ)-m)^2+4*((k : ℤ)-m)
  let d := disc.toNat.sqrt
  Even n ∧ 4 ≤ k ∧ 4 ≤ n-k-1 ∧ 1 ≤ m ∧ m < k ∧ product % k = 0 ∧
    j ≤ k-1 ∧ l+2 ≤ k ∧ (d : ℤ)^2=disc ∧
    2*(d : ℤ) ∣ 2*(k : ℤ)+((n : ℤ)-1)*((l : ℤ)-m)-((n : ℤ)-1)*d

private instance (n k m : ℕ) : Decidable (feasible n k m) := by
  unfold feasible
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem small_parameter_table (n : ℕ) (hmin : 16 ≤ n) (hmax : n ≤ 100)
    (hlist : ¬ allowedOrder n) :
    ∀ (k m : Fin (n/2+1)), ¬ feasible n k.val m.val := by
  interval_cases n
  all_goals first | exact (hlist (by decide)).elim | decide +kernel

/-- Under the integral trace and parameter equations, a small primitive even SRG can have
only one of sixteen orders after choosing the less dense orientation. -/
private theorem small_order_of_spectral_parameters {n k l m d f g : ℕ}
    (hmin : 16 ≤ n) (hmax : n ≤ 100) (hk : 4 ≤ k) (hck : 4 ≤ n-k-1)
    (hhalf : k ≤ n/2) (hl : l+2 ≤ k) (hm : 1 ≤ m) (hmk : m < k) (heven : Even n)
    (hpar : k*(k-l-1) = (n-k-1)*m)
    (hdelta : ((l : ℤ)-m)^2+4*((k : ℤ)-m) = (d : ℤ)^2)
    (hfg : f+g = n-1)
    (htrace : 2*(k : ℤ)+((n : ℤ)-1)*((l : ℤ)-m)+((f : ℤ)-g)*d=0) :
    allowedOrder n := by
  let j := ((n-k-1)*m)/k
  have hj : j = k-l-1 := by dsimp [j]; rw [← hpar, Nat.mul_div_cancel_left _ (by omega)]
  have hprod : ((n-k-1)*m)%k=0 := by rw [← hpar, Nat.mul_mod_right]
  have hl' : k-1-j=l := by omega
  have hjk : j ≤ k-1 := by omega
  have hd : Nat.sqrt (Int.toNat (((l : ℤ)-m)^2+4*((k : ℤ)-m))) = d := by
    rw [hdelta, ← Nat.cast_pow, Int.toNat_natCast, Nat.sqrt_eq']
  have hz : (f : ℤ)+(g : ℤ) = (n : ℤ)-1 := by omega
  have hdvd : 2*(d : ℤ) ∣ 2*(k : ℤ)+((n : ℤ)-1)*((l : ℤ)-m)-((n : ℤ)-1)*d := by
    refine ⟨-(f : ℤ), ?_⟩
    linear_combination htrace + (d : ℤ) * hz
  by_contra hf
  apply small_parameter_table n hmin hmax hf ⟨k,by omega⟩ ⟨m,by omega⟩
  unfold feasible
  change Even n ∧ 4 ≤ k ∧ 4 ≤ n-k-1 ∧ 1 ≤ m ∧ m < k ∧ ((n-k-1)*m)%k=0 ∧
    j ≤ k-1 ∧ k-1-j+2 ≤ k ∧ _
  rw [hl', hd]
  exact ⟨heven,hk,hck,hm,hmk,hprod,hjk,hl,hdelta.symm,hdvd⟩


private def quadraticFeature {D : Type*} (x : D → ℝ) : Sym2 D → ℝ :=
  Sym2.lift ⟨fun a b => x a*x b, fun a b => mul_comm (x a) (x b)⟩

private def twoDistanceFeature {D : Type*} (x : D → ℝ) : D ⊕ Sym2 D → ℝ :=
  Sum.elim x (quadraticFeature x)

private theorem weighted_dot_zero {I D : Type*} [Fintype I] [Fintype D]
    (c : I → ℝ) (u : I → D → ℝ) (x : D → ℝ)
    (h : ∀ p, ∑ i, c i*u i p = 0) :
    ∑ i, c i*dotProduct (u i) x = 0 := by
  simp only [dotProduct, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, h, zero_mul, Finset.sum_const_zero]

private theorem weighted_dot_square_zero {I D : Type*} [Fintype I] [Fintype D]
    (c : I → ℝ) (u : I → D → ℝ) (x : D → ℝ)
    (h : ∀ p q, ∑ i, c i*(u i p*u i q) = 0) :
    ∑ i, c i*(dotProduct (u i) x)^2 = 0 := by
  calc
    _ = ∑ i, ∑ p, ∑ q, (c i*(u i p*u i q))*(x p*x q) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [dotProduct, pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ = ∑ p, ∑ q, ∑ i, (c i*(u i p*u i q))*(x p*x q) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
    _ = 0 := by simp only [← Finset.sum_mul, h, zero_mul, Finset.sum_const_zero]

/-- A family of vectors of a fixed nonzero squared norm and at most two off-diagonal
inner products has at most d + (d+1 choose 2) members. -/
theorem two_distance_absolute_bound {I D : Type*} [Fintype I] [Fintype D]
    (u : I → D → ℝ) {a b s : ℝ} (hs : s ≠ 0) (hsa : s ≠ a) (hsb : s ≠ b)
    (diag : ∀ i, dotProduct (u i) (u i) = s)
    (off : ∀ i j, i ≠ j → dotProduct (u i) (u j) = a ∨ dotProduct (u i) (u j) = b) :
    Fintype.card I ≤ Fintype.card D + (Fintype.card D+1).choose 2 := by
  classical
  let v := fun i => twoDistanceFeature (u i)
  have hi : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h j
    have coord (p : D ⊕ Sym2 D) : ∑ i, c i * v i p = 0 := by
      have h' := congrFun h p
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h'
    have hlin (p : D) : ∑ i, c i * u i p = 0 := coord (Sum.inl p)
    have hquad (p q : D) : ∑ i, c i * (u i p * u i q) = 0 := by
      simpa [v, twoDistanceFeature, quadraticFeature, Sym2.lift_mk] using coord (Sum.inr s(p,q))
    have hc0 : ∑ i, c i = 0 := by
      have hsum : (∑ i, c i) * s = 0 := by
        calc
          _ = ∑ i, c i * dotProduct (u i) (u i) := by simp only [diag, Finset.sum_mul]
          _ = ∑ p, ∑ i, c i * (u i p*u i p) := by
            simp only [dotProduct,Finset.mul_sum]
            exact Finset.sum_comm
          _ = 0 := by simp only [hquad,Finset.sum_const_zero]
      exact (mul_eq_zero.mp hsum).resolve_right hs
    have hz : ∑ i, c i * ((dotProduct (u i) (u j)-a)*(dotProduct (u i) (u j)-b)) = 0 := by
      calc
        _ = (∑ i, c i * dotProduct (u i) (u j)^2) -
          (a+b)*(∑ i, c i * dotProduct (u i) (u j)) + (a*b)*(∑ i, c i) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := by rw [weighted_dot_square_zero _ _ _ hquad,weighted_dot_zero _ _ _ hlin,hc0]; ring
    rw [Finset.sum_eq_single j] at hz
    · rw [diag] at hz
      exact (mul_eq_zero.mp hz).resolve_right (mul_ne_zero (sub_ne_zero.mpr hsa) (sub_ne_zero.mpr hsb))
    · intro i _ hij
      rcases off i j hij with h|h <;> rw [h] <;> ring
    · exact fun h => (h (Finset.mem_univ j)).elim
  simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Sym2.card] using
    hi.fintype_card_le_finrank


private theorem bound_of_shifted_gram {N D : Type*} [Fintype N] [Fintype D]
    [DecidableEq N] (u : N → D → ℝ) (A : N → N → ℝ) {t z scale : ℝ}
    (hnz : -t-z ≠ 0) (ht0 : t ≠ 0) (ht1 : t ≠ -1) (hscale : scale ≠ 0)
    (hdiag : ∀ i, A i i=0) (hoff : ∀ i j, i ≠ j → A i j=0 ∨ A i j=1)
    (hgram : ∀ i j, dotProduct (u i) (u j) =
      (A i j - t*(if i=j then 1 else 0) - z)/scale) :
    Fintype.card N ≤ Fintype.card D + (Fintype.card D+1).choose 2 := by
  apply two_distance_absolute_bound u (a:=(-z)/scale) (b:=(1-z)/scale) (s:=(-t-z)/scale)
  · exact div_ne_zero hnz hscale
  · intro he
    have he' := (div_left_inj' hscale).mp he
    apply ht0
    linarith
  · intro he
    have he' := (div_left_inj' hscale).mp he
    apply ht1
    linarith
  · intro i
    rw [hgram,hdiag,if_pos rfl,mul_one]
    ring
  · intro i j hij
    rw [hgram,if_neg hij,mul_zero,sub_zero]
    rcases hoff i j hij with he|he
    · left
      rw [he,zero_sub]
    · right
      rw [he]

set_option maxHeartbeats 1600000 in
theorem srg_absolute_bounds (n k ℓ μ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hSRG : G.IsSRGWith n k ℓ μ) (hk : 0 < k) (hkn : k < n - 1) (hμ : 1 ≤ μ)
    (hstrict : ℓ+2 ≤ k) (hmk : μ < k)
    (d f₀ g₀ : ℕ) (hdpos : 0 < d)
    (hdelta : ((ℓ : ℤ)-μ)^2+4*((k : ℤ)-μ)=(d : ℤ)^2)
    (hfg₀ : f₀+g₀=n-1)
    (htrace₀ : 2*(k:ℤ)+((n:ℤ)-1)*((ℓ:ℤ)-μ)+((f₀:ℤ)-g₀)*d=0) :
    n ≤ f₀+(f₀+1).choose 2 ∧ n ≤ g₀+(g₀+1).choose 2 := by
  obtain ⟨hℓ_le, hμ_le_k, hn3⟩ := srg_spec_basic_param_bounds hSRG hk hkn
  have hn_pos : 0 < n := by omega
  let A : Matrix (Fin n) (Fin n) ℝ := G.adjMatrix ℝ
  have hA : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  let ev : Fin n → ℝ := hA.eigenvalues
  let v : Fin n → Fin n → ℝ := fun j => ⇑(hA.eigenvectorBasis j)
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hv_eig : ∀ j : Fin n, Matrix.mulVec A (v j) = (ev j) • v j :=
    fun j => hA.mulVec_eigenvectorBasis j
  have hv_ortho : ∀ j : Fin n, Matrix.mulVec (star U) (v j) = Pi.single j 1 :=
    fun j => hA.star_eigenvectorUnitary_mulVec j
  have hv_ne_zero : ∀ j : Fin n, v j ≠ 0 := by
    intro j hj
    have h0 := congr_fun (hv_ortho j) j
    rw [hj, Matrix.mulVec_zero, Pi.zero_apply, Pi.single_eq_same] at h0
    exact zero_ne_one h0
  have hQk_pos : 0 < (k : ℝ) ^ 2 - ((ℓ : ℝ) - μ) * (k : ℝ) - ((k : ℝ) - μ) := by
    have hℓR : (ℓ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hℓ_le
    have hμR : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hquad_of_sum_zero : ∀ (w : Fin n → ℝ) (t : ℝ),
      w ≠ 0 → (∑ x : Fin n, w x = 0) → Matrix.mulVec A w = t • w →
      t ^ 2 - ((ℓ : ℝ) - μ) * t - ((k : ℝ) - μ) = 0 := by
    intro w t hw_ne hw_sum hw_eig
    have hsq := srg_spec_mulVec_sq_of_sum_zero hSRG w hw_sum
    change Matrix.mulVec A (Matrix.mulVec A w) =
      ((ℓ : ℝ) - μ) • Matrix.mulVec A w + ((k : ℝ) - μ) • w at hsq
    rw [hw_eig, Matrix.mulVec_smul, hw_eig, smul_smul] at hsq
    obtain ⟨x, hx⟩ : ∃ x : Fin n, w x ≠ 0 := Function.ne_iff.mp hw_ne
    have hx_eq := congr_fun hsq x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx_eq
    have hsub : (t ^ 2 - ((ℓ : ℝ) - μ) * t - ((k : ℝ) - μ)) * w x = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_right hx
  have hev_eq_k_of_sum_ne : ∀ j : Fin n, (∑ x : Fin n, v j x) ≠ 0 → ev j = (k : ℝ) := by
    intro j hsum
    have h1 : ∑ x : Fin n, Matrix.mulVec A (v j) x = ev j * ∑ x : Fin n, v j x := by
      rw [hv_eig j]
      simp [Finset.mul_sum]
    have h2 : ∑ x : Fin n, Matrix.mulVec A (v j) x = (k : ℝ) * ∑ x : Fin n, v j x := by
      have hd1 : dotProduct (1 : Fin n → ℝ) (Matrix.mulVec A (v j)) =
          ∑ x : Fin n, Matrix.mulVec A (v j) x :=
        one_dotProduct (Matrix.mulVec A (v j))
      have hd2 : dotProduct (1 : Fin n → ℝ) (Matrix.mulVec A (v j)) =
          dotProduct (Matrix.vecMul (1 : Fin n → ℝ) A) (v j) :=
        Matrix.dotProduct_mulVec 1 A (v j)
      have hd3 : Matrix.vecMul (1 : Fin n → ℝ) A = Function.const (Fin n) (k : ℝ) := by
        ext x
        change Matrix.vecMul (1 : Fin n → ℝ) (G.adjMatrix ℝ) x = (k : ℝ)
        rw [SimpleGraph.adjMatrix_vecMul_apply]
        simp [hSRG.regular.degree_eq]
      rw [← hd1, hd2, hd3]
      simp [dotProduct, Finset.mul_sum]
    exact mul_right_cancel₀ hsum (h1.symm.trans h2)
  have hex_i0 : ∃ i₀ : Fin n, (∑ x : Fin n, v i₀ x) ≠ 0 := by
    by_contra h_all
    simp only [not_exists, not_not] at h_all
    have hstar1 : Matrix.mulVec (star U) (1 : Fin n → ℝ) = 0 := by
      ext j
      simp only [Matrix.mulVec, dotProduct_one, Pi.zero_apply]
      have hUj : ∀ x : Fin n, (star U) j x = v j x := by
        intro x
        change Matrix.conjTranspose U j x = v j x
        simp [U, v, Matrix.conjTranspose_apply]
      simp_rw [hUj]
      exact h_all j
    have hU1 : Matrix.mulVec U (Matrix.mulVec (star U) (1 : Fin n → ℝ)) = (1 : Fin n → ℝ) := by
      rw [Matrix.mulVec_mulVec]
      have hUU : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
      rw [hUU, Matrix.one_mulVec]
    rw [hstar1, Matrix.mulVec_zero] at hU1
    have h01 := congr_fun hU1 ⟨0, hn_pos⟩
    exact zero_ne_one h01
  obtain ⟨i₀, hi₀_sum⟩ := hex_i0
  have hi₀_ev : ev i₀ = (k : ℝ) := hev_eq_k_of_sum_ne i₀ hi₀_sum
  have hj_sum_zero : ∀ j : Fin n, j ≠ i₀ → ∑ x : Fin n, v j x = 0 := by
    intro j hne
    by_contra hj_sum
    have hj_ev : ev j = (k : ℝ) := hev_eq_k_of_sum_ne j hj_sum
    let cj : ℝ := ∑ x : Fin n, v j x
    let ci : ℝ := ∑ x : Fin n, v i₀ x
    let w : Fin n → ℝ := cj • v i₀ - ci • v j
    have hw_sum : ∑ x : Fin n, w x = 0 := by
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      ring
    have hw_eig : Matrix.mulVec A w = (k : ℝ) • w := by
      simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hv_eig i₀, hv_eig j, hi₀_ev, hj_ev]
      ext x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hproj := congr_fun (congr_arg (fun z => Matrix.mulVec (star U) z) hw0) i₀
      simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hv_ortho i₀, hv_ortho j,
        Matrix.mulVec_zero, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        Pi.single_eq_same, Pi.single_eq_of_ne hne.symm, mul_one, mul_zero, sub_zero] at hproj
      exact hj_sum hproj
    have hq := hquad_of_sum_zero w (k : ℝ) hw_ne hw_sum hw_eig
    linarith
  let Δ : ℤ := ((ℓ : ℤ) - μ) ^ 2 + 4 * ((k : ℤ) - μ)
  have hΔ_pos : 0 < Δ := by
    by_cases hμk : μ < k
    · have : (4 : ℤ) ≤ 4 * ((k : ℤ) - μ) := by omega
      have : (0 : ℤ) ≤ ((ℓ : ℤ) - μ) ^ 2 := sq_nonneg _
      omega
    · have hℓ_lt_μ : ℓ < μ := by omega
      have : (1 : ℤ) ≤ ((ℓ : ℤ) - μ) ^ 2 := by
        have hne : (ℓ : ℤ) - μ ≠ 0 := by omega
        nlinarith
      have : 4 * ((k : ℤ) - μ) = 0 := by omega
      omega
  have hΔR_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ_pos
  let s_real : ℝ := Real.sqrt (Δ : ℝ)
  have hs_pos : 0 < s_real := Real.sqrt_pos.mpr hΔR_pos
  have hs_sq : s_real ^ 2 = (Δ : ℝ) := Real.sq_sqrt (le_of_lt hΔR_pos)
  let r : ℝ := (((ℓ : ℝ) - μ) + s_real) / 2
  let s : ℝ := (((ℓ : ℝ) - μ) - s_real) / 2
  have hrs_ne : r ≠ s := by
    intro heq
    have : s_real = 0 := by simp only [r, s] at heq; linarith
    linarith
  have hj_roots : ∀ j : Fin n, j ≠ i₀ → ev j = r ∨ ev j = s := by
    intro j hne
    have hq := hquad_of_sum_zero (v j) (ev j) (hv_ne_zero j) (hj_sum_zero j hne) (hv_eig j)
    have hΔ_cast : (Δ : ℝ) = ((ℓ : ℝ) - μ) ^ 2 + 4 * ((k : ℝ) - μ) := by
      simp [Δ]
    have hfac : (ev j - r) * (ev j - s) = 0 := by
      have : (ev j - r) * (ev j - s) =
          ev j ^ 2 - ((ℓ : ℝ) - μ) * ev j + (((ℓ : ℝ) - μ) ^ 2 - s_real ^ 2) / 4 := by
        simp only [r, s]; ring
      rw [this, hs_sq, hΔ_cast]
      linarith
    rcases mul_eq_zero.mp hfac with hr | hs_eq
    · exact Or.inl (sub_eq_zero.mp hr)
    · exact Or.inr (sub_eq_zero.mp hs_eq)
  let S : Finset (Fin n) := Finset.univ.erase i₀
  let Fr : Finset (Fin n) := S.filter (fun j => ev j = r)
  let Fs : Finset (Fin n) := S.filter (fun j => ev j = s)
  have hFrFs_disj : Disjoint Fr Fs := by
    rw [Finset.disjoint_filter]
    intro j _ hr hs_eq
    exact hrs_ne (hr.symm.trans hs_eq)
  have hFrFs_union : Fr ∪ Fs = S := by
    ext j
    simp only [Fr, Fs, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h => h.elim (·.1) (·.1), fun hjS => ?_⟩
    have hne : j ≠ i₀ := (Finset.mem_erase.mp hjS).1
    rcases hj_roots j hne with hr | hs_eq
    · exact Or.inl ⟨hjS, hr⟩
    · exact Or.inr ⟨hjS, hs_eq⟩
  let f : ℕ := Fr.card
  let g : ℕ := Fs.card
  have hS_card : S.card = n - 1 := by
    simp [S, Finset.card_erase_of_mem (Finset.mem_univ i₀)]
  have hfg_sum : f + g = n - 1 := by
    have hcard := Finset.card_union_of_disjoint hFrFs_disj
    rw [hFrFs_union, hS_card] at hcard
    exact hcard.symm
  have htrace : (k : ℝ) + (f : ℝ) * r + (g : ℝ) * s = 0 := by
    have htr0 : A.trace = 0 := SimpleGraph.trace_adjMatrix ℝ G
    have htr_sum : A.trace = ∑ j : Fin n, ev j := hA.trace_eq_sum_eigenvalues
    rw [htr0] at htr_sum
    have huniv : ∑ j : Fin n, ev j = ev i₀ + ∑ j ∈ S, ev j := by
      symm
      exact Finset.add_sum_erase Finset.univ ev (Finset.mem_univ i₀)
    have hS_sum : ∑ j ∈ S, ev j = (f : ℝ) * r + (g : ℝ) * s := by
      rw [← hFrFs_union, Finset.sum_union hFrFs_disj]
      have hsum_r : ∑ j ∈ Fr, ev j = (f : ℝ) * r := by
        have : ∑ j ∈ Fr, ev j = ∑ _j ∈ Fr, r :=
          Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
        rw [this, Finset.sum_const, nsmul_eq_mul]
      have hsum_s : ∑ j ∈ Fs, ev j = (g : ℝ) * s := by
        have : ∑ j ∈ Fs, ev j = ∑ _j ∈ Fs, s :=
          Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
        rw [this, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_r, hsum_s]
    linarith [htr_sum, huniv, hi₀_ev, hS_sum]
  have hrel_real :
      2 * (k : ℝ) + ((n : ℝ) - 1) * ((ℓ : ℝ) - μ) + ((f : ℝ) - g) * s_real = 0 := by
    have hfgR : (f : ℝ) + (g : ℝ) = (n : ℝ) - 1 := by
      have : (f + g : ℕ) = n - 1 := hfg_sum
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      calc (f : ℝ) + (g : ℝ) = ((f + g : ℕ) : ℝ) := (Nat.cast_add f g).symm
        _ = ((n - 1 : ℕ) : ℝ) := by rw [this]
        _ = (n : ℝ) - 1 := hn1
    have hlin : 2 * ((k : ℝ) + (f : ℝ) * r + (g : ℝ) * s) =
        2 * (k : ℝ) + ((f : ℝ) + g) * ((ℓ : ℝ) - μ) + ((f : ℝ) - g) * s_real := by
      simp only [r, s]; ring
    rw [htrace, mul_zero, hfgR] at hlin
    exact hlin.symm
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hknR : (k : ℝ) < (n : ℝ)-1 := by
    have hk' : k+1 < n := by omega
    have hh : (k : ℝ)+1 < n := by exact_mod_cast hk'
    linarith
  have hrs : r+s=(ℓ:ℝ)-μ := by dsimp [r,s]; ring
  have hrs_prod : r*s=(μ:ℝ)-k := by
    have hΔ_cast : (Δ : ℝ) = ((ℓ : ℝ)-μ)^2+4*((k : ℝ)-μ) := by simp [Δ]
    dsimp [r,s]
    nlinarith [hs_sq.trans hΔ_cast]
  have hrs_lt : s < r := by dsimp [r,s]; linarith
  have hrpos : 0 < r := by
    have hmk' : (μ:ℝ)<k := by exact_mod_cast hmk
    by_contra! hrn
    have hs' : s ≤ 0 := hrs_lt.le.trans hrn
    have hp := mul_nonneg_of_nonpos_of_nonpos hrn hs'
    linarith
  have hsneg : s < -1 := by
    have hℓ' : (ℓ:ℝ)+2 ≤ k := by exact_mod_cast hstrict
    have hh : (-1-r)*(-1-s) = (ℓ:ℝ)+1-k := by nlinarith only [hrs,hrs_prod]
    by_contra! hsn
    have h1 : -1-r ≤ 0 := by linarith
    have h2 : -1-s ≤ 0 := by linarith
    have he := mul_nonneg_of_nonpos_of_nonpos h1 h2
    linarith
  have hU (i j : Fin n) : U i j = v j i := rfl
  have hUstar (i j : Fin n) : (star U) i j = v i j := by
    change Matrix.conjTranspose U i j = _
    simp [Matrix.conjTranspose_apply,hU]
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hv_one (x : Fin n) : v i₀ x * (∑ y : Fin n, v i₀ y) = 1 := by
    have h := congrFun (show Matrix.mulVec U (Matrix.mulVec (star U) (1 : Fin n → ℝ)) =
        (1 : Fin n → ℝ) by rw [Matrix.mulVec_mulVec,hUU,Matrix.one_mulVec]) x
    have he (j : Fin n) : Matrix.mulVec (star U) (1 : Fin n → ℝ) j =
        ∑ y : Fin n, v j y := by simp [Matrix.mulVec, dotProduct, hUstar]
    simp only [Matrix.mulVec, dotProduct,Pi.one_apply] at h
    change (∑ j : Fin n, U x j * (∑ y : Fin n, (star U) j y * 1)) = 1 at h
    simp only [hUstar,mul_one,hU] at h
    rw [Finset.sum_eq_single i₀] at h
    · exact h
    · intro j _ hj
      rw [hj_sum_zero _ hj,mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have h00 (x y : Fin n) : v i₀ x * v i₀ y = 1/(n:ℝ) := by
    let c := ∑ z : Fin n, v i₀ z
    have hci (x : Fin n) : v i₀ x * c = 1 := hv_one x
    have hc : c ≠ 0 := hi₀_sum
    have hsq : c*c = n := by
      change (∑ z : Fin n, v i₀ z)*c = n
      rw [Finset.sum_mul]
      simp [hci]
    have hp : v i₀ x * v i₀ y * (n:ℝ) = 1 := by
      rw [← hsq]
      calc
        _ = (v i₀ x*c)*(v i₀ y*c) := by ring
        _ = 1 := by rw [hci,hci,mul_one]
    exact (eq_div_iff hn0).mpr hp
  let R (x y : Fin n) : ℝ := ∑ j ∈ Fr, v j x*v j y
  let T (x y : Fin n) : ℝ := ∑ j ∈ Fs, v j x*v j y
  have hsplit (F : Fin n → ℝ) : ∑ i, F i = F i₀ + (∑ i ∈ Fr, F i) + ∑ i ∈ Fs, F i := by
    have he := Finset.add_sum_erase Finset.univ F (Finset.mem_univ i₀)
    rw [← show S=Finset.univ.erase i₀ by rfl, ← hFrFs_union, Finset.sum_union hFrFs_disj] at he
    rw [← he]
    ring
  have hI (x y : Fin n) : (if x=y then (1:ℝ) else 0) = 1/(n:ℝ)+R x y+T x y := by
    have h := congrFun (congrFun hUU x) y
    simp only [Matrix.mul_apply,hU,hUstar,Matrix.one_apply] at h
    rw [hsplit,h00] at h
    exact h.symm
  have hAdj (x y : Fin n) : A x y = (k:ℝ)/(n:ℝ)+r*R x y+s*T x y := by
    have hdiag : A = U * Matrix.diagonal ev * star U := by
      simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp, U, ev] using hA.spectral_theorem
    have h := congrFun (congrFun hdiag x) y
    rw [Matrix.mul_apply] at h
    simp only [Matrix.mul_diagonal] at h
    -- Each summand is the eigenvalue times the product of the two coordinates.
    have he : A x y = ∑ j : Fin n, ev j * (v j x * v j y) := by
      rw [h]
      apply Finset.sum_congr rfl
      intro j _
      simp only [hU,hUstar]
      ring
    rw [he, hsplit, hi₀_ev, h00]
    have hR : (∑ j ∈ Fr, ev j * (v j x*v j y)) = r*R x y := by
      dsimp only [R]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
    have hT : (∑ j ∈ Fs, ev j * (v j x*v j y)) = s*T x y := by
      dsimp only [T]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
    rw [hR,hT]
    ring
  have hgramR (x y : Fin n) : dotProduct (fun j : Fr => v j.val x) (fun j : Fr => v j.val y) =
      (A x y - s*(if x=y then 1 else 0) - ((k:ℝ)-s)/(n:ℝ))/(r-s) := by
    have he : dotProduct (fun j : Fr => v j.val x) (fun j : Fr => v j.val y) = R x y :=
      Finset.sum_coe_sort Fr (fun j => v j x * v j y)
    rw [he]
    apply (eq_div_iff (sub_ne_zero.mpr hrs_ne)).2
    linarith only [hI x y,hAdj x y,show s*(if x=y then (1:ℝ) else 0) =
      s*(1/(n:ℝ)+R x y+T x y) by rw [hI],show ((k:ℝ)-s)/(n:ℝ) = (k:ℝ)/n-s*(1/n) by ring]
  have hgramT (x y : Fin n) : dotProduct (fun j : Fs => v j.val x) (fun j : Fs => v j.val y) =
      (A x y - r*(if x=y then 1 else 0) - ((k:ℝ)-r)/(n:ℝ))/(s-r) := by
    have he : dotProduct (fun j : Fs => v j.val x) (fun j : Fs => v j.val y) = T x y :=
      Finset.sum_coe_sort Fs (fun j => v j x * v j y)
    rw [he]
    apply (eq_div_iff (sub_ne_zero.mpr hrs_ne.symm)).2
    linarith only [hI x y,hAdj x y,show r*(if x=y then (1:ℝ) else 0) =
      r*(1/(n:ℝ)+R x y+T x y) by rw [hI],show ((k:ℝ)-r)/(n:ℝ) = (k:ℝ)/n-r*(1/n) by ring]
  have hadj_diag (i : Fin n) : A i i = 0 := by simp [A,SimpleGraph.adjMatrix_apply]
  have hadj_off (i j : Fin n) (_ : i ≠ j) : A i j = 0 ∨ A i j = 1 := by
    by_cases h : G.Adj i j <;> simp [A,SimpleGraph.adjMatrix_apply,h]
  have hnminus : (0:ℝ) < (n:ℝ)-1 := by
    have hkR : (0:ℝ)<k := by exact_mod_cast hk
    linarith
  have hfpos : -s-((k:ℝ)-s)/(n:ℝ) ≠ 0 := by
    have he : (-s-((k:ℝ)-s)/(n:ℝ))*(n:ℝ) = (-s)*((n:ℝ)-1)-k := by
      field_simp
      ring
    have hh := mul_lt_mul_of_pos_right (show (1:ℝ)< -s by linarith) hnminus
    intro h
    rw [h,zero_mul] at he
    linarith
  have hgpos : -r-((k:ℝ)-r)/(n:ℝ) ≠ 0 := by
    have he : (-r-((k:ℝ)-r)/(n:ℝ))*(n:ℝ) = -(r*((n:ℝ)-1)+k) := by
      field_simp
      ring
    have hm := mul_pos hrpos hnminus
    have hkR : (0:ℝ)<k := by exact_mod_cast hk
    intro h
    rw [h,zero_mul] at he
    linarith
  have hfbound : n ≤ f+(f+1).choose 2 := by
    simpa [f] using bound_of_shifted_gram (fun x (j : Fr) => v j.val x) A hfpos
      (by linarith : s ≠ 0) (by linarith : s ≠ -1) (sub_ne_zero.mpr hrs_ne)
      hadj_diag hadj_off hgramR
  have hgbound : n ≤ g+(g+1).choose 2 := by
    simpa [g] using bound_of_shifted_gram (fun x (j : Fs) => v j.val x) A hgpos
      (by linarith : r ≠ 0) (by linarith : r ≠ -1) (sub_ne_zero.mpr hrs_ne.symm)
      hadj_diag hadj_off hgramT
  have hdR : (d : ℝ)^2 = (Δ:ℝ) := by
    have hd' : (d:ℤ)^2=Δ := hdelta.symm
    exact_mod_cast hd'
  have hds : s_real = d := by
    change Real.sqrt (Δ:ℝ) = (d:ℝ)
    rw [← hdR, Real.sqrt_sq (Nat.cast_nonneg d)]
  rw [hds] at hrel_real
  have hrelZ : 2*(k:ℤ)+((n:ℤ)-1)*((ℓ:ℤ)-μ)+((f:ℤ)-g)*d = 0 := by exact_mod_cast hrel_real
  have hsame : ((f:ℤ)-g) = ((f₀:ℤ)-g₀) := by
    have hp : (((f:ℤ)-g) - ((f₀:ℤ)-g₀))*d=0 := by linarith [hrelZ,htrace₀]
    have hdz : (d:ℤ) ≠ 0 := by exact_mod_cast hdpos.ne'
    have := (mul_eq_zero.mp hp).resolve_right hdz
    omega
  have hf' : f=f₀ := by omega
  have hg' : g=g₀ := by omega
  exact ⟨hf' ▸ hfbound,hg' ▸ hgbound⟩


private def badParameters (n k l m : ℕ) : Prop :=
  (n,k,l,m) ∈ ({(28,9,0,4),(50,21,4,12),(56,22,3,12),(64,21,0,10),
    (64,30,18,10),(100,33,18,7)} : Finset (ℕ × ℕ × ℕ × ℕ))

private theorem nat_eq_of_integer_sq_eq {a b : ℕ} (h : (a:ℤ)^2=(b:ℤ)^2) : a=b := by
  have he : ((a:ℤ)-b)*((a:ℤ)+b)=0 := by nlinarith only [h]
  rcases mul_eq_zero.mp he with he | he <;> omega

private theorem no_bad_parameters {n k l m d f g : ℕ}
    (hdelta : ((l:ℤ)-m)^2+4*((k:ℤ)-m)=(d:ℤ)^2)
    (hfg : f+g=n-1)
    (htrace : 2*(k:ℤ)+((n:ℤ)-1)*((l:ℤ)-m)+((f:ℤ)-g)*d=0)
    (hf : n ≤ f+(f+1).choose 2) (hg : n ≤ g+(g+1).choose 2) :
    ¬ badParameters n k l m := by
  intro h
  simp only [badParameters, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    have hde : d=6 := nat_eq_of_integer_sq_eq (by norm_num at hdelta ⊢; omega)
    subst d
    norm_num at htrace hfg
    have he : g=6 := by omega
    subst g
    norm_num [Nat.choose_two_right] at hg
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    have hde : d=10 := nat_eq_of_integer_sq_eq (by norm_num at hdelta ⊢; omega)
    subst d
    norm_num at htrace hfg
    have he : g=7 := by omega
    subst g
    norm_num [Nat.choose_two_right] at hg
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    have hde : d=11 := nat_eq_of_integer_sq_eq (by norm_num at hdelta ⊢; omega)
    subst d
    norm_num at htrace hfg
    have he : g=7 := by omega
    subst g
    norm_num [Nat.choose_two_right] at hg
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    have hde : d=12 := nat_eq_of_integer_sq_eq (by norm_num at hdelta ⊢; omega)
    subst d
    norm_num at htrace hfg
    have he : g=7 := by omega
    subst g
    norm_num [Nat.choose_two_right] at hg
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    have hde : d=12 := nat_eq_of_integer_sq_eq (by norm_num at hdelta ⊢; omega)
    subst d
    norm_num at htrace hfg
    have he : f=8 := by omega
    subst f
    norm_num [Nat.choose_two_right] at hf
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    have hde : d=15 := nat_eq_of_integer_sq_eq (by norm_num at hdelta ⊢; omega)
    subst d
    norm_num at htrace hfg
    have he : f=11 := by omega
    subst f
    norm_num [Nat.choose_two_right] at hf


private def orderColoring (orders : ℕ → Prop) : Prop :=
  ∀ (n k ℓ μ d f g : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsSRGWith n k ℓ μ →
    Gᶜ.IsSRGWith n (n-k-1) (n+μ-2*k-2) (n+ℓ-2*k) →
    16 ≤ n → 4 ≤ k → 4 ≤ n-k-1 → ℓ+2 ≤ k → 1 ≤ μ → μ < k →
    orders n →
    0 < d → ((ℓ : ℤ)-μ)^2+4*((k : ℤ)-μ) = (d : ℤ)^2 →
    f+g=n-1 →
    2*(k : ℤ)+((n : ℤ)-1)*((ℓ : ℤ)-μ)+((f : ℤ)-g)*d=0 →
    ¬ badParameters n k ℓ μ →
    ¬ badParameters n (n-k-1) (n+μ-2*k-2) (n+ℓ-2*k) →
    G.Connected → Even n → G.lineGraph.Colorable k

/-- The smaller finite-order range. -/
def H1 : Prop := orderColoring (fun n => allowedOrder n ∧ n ≤ 50)

/-- The remaining orders through one hundred. -/
def H2 : Prop := orderColoring (fun n => allowedOrder n ∧ 50 < n)

theorem main : H1 → H2 → OMA.R_arxiv_1810_06660_R3.H1 := by
  classical
  intro small large n k ℓ μ d f g G _ hG hc hn hk hck hℓ hμ hμk
    hregime hd hdelta hfg htrace hconn heven
  have hkn : k < n-1 := by omega
  let k' := n-k-1
  let ℓ' := n+μ-2*k-2
  let μ' := n+ℓ-2*k
  obtain ⟨_, hmPos, hmLt⟩ :=
    OMA.R_arxiv_1810_06660_R3.srg_primitive_compl G hG (by omega) hkn hμ hμk
  obtain ⟨_, hnonnegμ, hnonnegℓ⟩ :=
    OMA.R_arxiv_1810_06660_R3.srg_primitive_strict_bounds G hG (by omega) hkn hμ hμk
  obtain ⟨hℓ'2, _, _⟩ :=
    OMA.R_arxiv_1810_06660_R3.srg_primitive_strict_bounds Gᶜ hc (by omega)
      (by omega) hmPos hmLt
  have hlm : ((ℓ' : ℤ)-μ') = -((ℓ : ℤ)-μ)-2 := by dsimp [ℓ',μ']; omega
  have hkm : ((k' : ℤ)-μ') = (k : ℤ)-ℓ-1 := by dsimp [k',μ']; omega
  have hk' : (k' : ℤ) = (n : ℤ)-k-1 := by dsimp [k']; omega
  have hdc : ((ℓ' : ℤ)-μ')^2+4*((k' : ℤ)-μ') = (d : ℤ)^2 := by
    rw [hlm,hkm]
    linear_combination hdelta
  have hgc : g+f=n-1 := by omega
  have htc : 2*(k' : ℤ)+((n : ℤ)-1)*((ℓ' : ℤ)-μ')+((g : ℤ)-f)*d=0 := by
    rw [hk',hlm]
    linear_combination -htrace
  have hcp := hc.param_eq Gᶜ (by omega)
  have hGp := hG.param_eq G (by omega)
  have hn100 : n ≤ 100 := by
    rcases hregime with hdeg | hdeg | h100
    · exact order_le_hundred_of_low_degree hdeg hℓ hμ hμk (by omega) heven
        hGp hdelta hfg htrace
    · exact order_le_hundred_of_low_degree hdeg hℓ'2 hmPos hmLt (by omega)
        heven hcp hdc hgc htc
    · exact h100
  have hnList : allowedOrder n := by
    by_cases hlo : k ≤ n/2
    · exact small_order_of_spectral_parameters hn hn100 hk hck hlo hℓ hμ hμk heven
        hGp hdelta hfg htrace
    · have hback : 4 ≤ n-k'-1 := by dsimp [k']; omega
      exact small_order_of_spectral_parameters hn hn100 hck hback (by omega)
        hℓ'2 hmPos hmLt heven hcp hdc hgc htc
  obtain ⟨hfb,hgb⟩ := srg_absolute_bounds n k ℓ μ G hG (by omega) hkn hμ hℓ hμk
    d f g hd hdelta hfg htrace
  have hgood := no_bad_parameters hdelta hfg htrace hfb hgb
  have hgoodc := no_bad_parameters hdc hgc htc hgb hfb
  by_cases hs : n ≤ 50
  · exact small n k ℓ μ d f g G hG hc hn hk hck hℓ hμ hμk ⟨hnList,hs⟩ hd hdelta hfg htrace hgood hgoodc hconn heven
  · exact large n k ℓ μ d f g G hG hc hn hk hck hℓ hμ hμk ⟨hnList,by omega⟩
      hd hdelta hfg htrace hgood hgoodc hconn heven

end OMA.R_arxiv_1810_06660_R3_H1_R1
