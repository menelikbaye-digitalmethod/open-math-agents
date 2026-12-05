import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R2
/-! Homogenized pullback along an arbitrary invertible projective chart.
Uses the construction proposed by @bennybuoy in #74474. -/
open EuclideanGeometry MvPolynomial
open scoped Classical
noncomputable section
namespace GeneralChart
abbrev Poly := MvPolynomial (Fin 2) ℝ
abbrev V := ℝ × ℝ²
def e₀ : ℝ² := WithLp.toLp 2 ![1,0]
def e₁ : ℝ² := WithLp.toLp 2 ![0,1]
lemma decomp (y : V) : y = y.1 • ((1,0) : V) + (y.2 0) • ((0,e₀) : V) + (y.2 1) • ((0,e₁) : V) := by
  ext i
  · simp
  · fin_cases i <;> simp [e₀,e₁]

lemma form (l : V →ₗ[ℝ] ℝ) : ∃ A : Poly, A.totalDegree ≤ 1 ∧
    ∀ p : ℝ², eval (fun j => p j) A = l (1,p) := by
  let A : Poly := C (l (1,0)) + C (l (0,e₀)) * X 0 + C (l (0,e₁)) * X 1
  refine ⟨A,?_,?_⟩
  · apply (totalDegree_add ..).trans
    apply max_le
    · apply (totalDegree_add ..).trans
      exact max_le (by simp) ((totalDegree_mul ..).trans (by simp))
    · exact (totalDegree_mul ..).trans (by simp)
  · intro p
    conv_rhs => rw [decomp (1,p), map_add, map_add, map_smul, map_smul, map_smul]
    simp [A,mul_comm]

lemma homogen (a b c : ℝ² → ℝ) (A B D : Poly)
    (hA : A.totalDegree ≤ 1) (hB : B.totalDegree ≤ 1) (hD : D.totalDegree ≤ 1)
    (eA : ∀ p : ℝ², eval (fun i => p i) A = a p)
    (eB : ∀ p : ℝ², eval (fun i => p i) B = b p)
    (eD : ∀ p : ℝ², eval (fun i => p i) D = c p)
    (G : Poly) (d : ℕ) (hd : G.totalDegree ≤ d) :
    ∃ F : Poly, F.totalDegree ≤ d ∧ ∀ p : ℝ², b p ≠ 0 →
       eval (fun i => p i) F = (b p)^d * eval ![a p / b p,c p / b p] G := by
  let F := ∑ m ∈ G.support, C (G.coeff m) * A^(m 0) * D^(m 1) * B^(d-(m 0 + m 1))
  have hdeg (m) (hm : m ∈ G.support) : m 0 + m 1 ≤ d := by
    have h := le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at h
    exact h.trans hd
  have hFdeg : F.totalDegree ≤ d := by
    apply totalDegree_finsetSum_le
    intro m hm
    have powDeg (P : Poly) (hP : P.totalDegree ≤ 1) (k : ℕ) : (P^k).totalDegree ≤ k :=
      (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left k hP)
    have h0 := totalDegree_mul (C (G.coeff m)) (A ^ m 0)
    have h1 := totalDegree_mul (C (G.coeff m) * A ^ m 0) (D ^ m 1)
    have h2 := totalDegree_mul (C (G.coeff m) * A ^ m 0 * D ^ m 1) (B^(d-(m 0+m 1)))
    simp only [totalDegree_C, zero_add] at h0
    have := powDeg A hA (m 0)
    have := powDeg D hD (m 1)
    have := powDeg B hB (d-(m 0+m 1))
    have := hdeg m hm
    omega
  have hev (p : ℝ²) (hp : b p ≠ 0) :
      eval (fun i => p i) F = (b p)^d * eval ![a p / b p, c p / b p] G := by
    rw [eval_eq' _ G, Finset.mul_sum]
    simp only [F, map_sum, map_mul, map_pow, eval_C,eA,eB,eD]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hexp : (b p)^d = (b p)^(d-(m 0+m 1)) * ((b p)^(m 0)*(b p)^(m 1)) := by
      rw [← pow_add, ← pow_add, Nat.sub_add_cancel (hdeg m hm)]
    rw [hexp, div_pow, div_pow]
    field_simp
  exact ⟨F,hFdeg,hev⟩

lemma pullback (φ : V ≃ₗ[ℝ] V) (e : ℕ) (G : Poly) (hG : G ≠ 0) (hd : G.totalDegree ≤ e) :
    ∃ F : Poly, F ≠ 0 ∧ F.totalDegree ≤ e ∧ ∀ p : ℝ², (φ (1,p)).1 ≠ 0 →
      eval (fun i => ((φ (1,p)).1⁻¹ • (φ (1,p)).2) i) G = 0 →
      eval (fun i => p i) F = 0 := by
  let l : V →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ²).comp φ.toLinearMap
  let u (i : Fin 2) : V →ₗ[ℝ] ℝ := (PiLp.projₗ 2 _ i).comp ((LinearMap.snd ..).comp φ.toLinearMap)
  obtain ⟨A,hA,eA⟩ := form (u 0)
  obtain ⟨B,hB,eB⟩ := form l
  obtain ⟨D,hD,eD⟩ := form (u 1)
  obtain ⟨F,hF,hev⟩ := homogen _ _ _ A B D hA hB hD eA eB eD G e hd
  have hval (p : ℝ²) (hp : (φ (1,p)).1 ≠ 0) :
      eval (fun i => p i) F = (φ (1,p)).1^e * eval (fun i => ((φ (1,p)).1⁻¹ • (φ (1,p)).2) i) G := by
    rw [hev p hp]
    congr 2
    apply congrArg (fun x : Fin 2 → ℝ => (eval x : Poly →+* ℝ))
    funext i
    fin_cases i <;> simp [u, l, PiLp.projₗ, div_eq_inv_mul]
  refine ⟨F,?_,hF,fun p hp h => by rw [hval p hp,h,mul_zero]⟩
  intro hz
  let k : V →ₗ[ℝ] ℝ := (LinearMap.fst ..).comp φ.symm.toLinearMap
  obtain ⟨K,_,eK⟩ := form k
  have hK : K ≠ 0 := by
    intro h
    have hk (p : ℝ²) : k (1,p) = 0 := by simpa [h] using (eK p).symm
    let y := φ (1,0)
    have hy : y = y.1 • ((1,0):V) + (1,y.2) - (1,0) := by ext <;> simp
    have hh := congrArg k hy
    simp only [map_sub,map_add,map_smul,hk,smul_zero,zero_add,sub_zero] at hh
    have hone : k y = 1 := by simp [y,k]
    linarith
  apply mul_ne_zero hG hK
  apply MvPolynomial.funext
  intro x
  let q : ℝ² := WithLp.toLp 2 x
  let y := φ.symm (1,q)
  have hk : eval x K = y.1 := eK q
  simp only [map_mul,map_zero,hk]
  by_cases hy : y.1 = 0
  · simp [hy]
  let p := y.1⁻¹ • y.2
  have hp : ((1,p):V) = y.1⁻¹ • y := by
    apply Prod.ext
    · simp [hy]
    · rfl
  have hg : φ (1,p) = y.1⁻¹ • ((1,q):V) := by rw [hp,map_smul]; simp [y]
  have hfst : (φ (1,p)).1 = y.1⁻¹ := by rw [hg]; simp
  have hinv : (φ (1,p)).1⁻¹ • (φ (1,p)).2 = q := by
    rw [hfst,hg]
    change (y.1⁻¹)⁻¹ • (y.1⁻¹ • q) = q
    simp [smul_smul,hy]
  have hh := hval p (hfst ▸ inv_ne_zero hy)
  rw [hz,map_zero,hinv] at hh
  exact mul_eq_zero_of_left ((mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ (hfst ▸ inv_ne_zero hy))) _
end GeneralChart

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R2.H3 := GeneralChart.pullback
