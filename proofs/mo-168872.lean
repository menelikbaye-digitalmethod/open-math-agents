import OMAStatements.S_mo_168872
import Mathlib
open OMA.S_mo_168872


lemma calcPart (c b s : ℝ) (hs0 : 0 < s) (u : ℝ → ℝ)
    (hu : ∀ z > 0, DifferentiableAt ℝ u z ∧ DifferentiableAt ℝ (deriv u) z) (x : ℝ) (hx : x > 0) :
    deriv (fun t => Real.exp (c * t - b * t ^ 2) * u (s * t)) x =
      Real.exp (c * x - b * x ^ 2) * ((c - 2 * b * x) * u (s * x) + s * deriv u (s * x)) ∧
    deriv (deriv fun t => Real.exp (c * t - b * t ^ 2) * u (s * t)) x =
      Real.exp (c * x - b * x ^ 2) * ((c - 2 * b * x) * ((c - 2 * b * x) * u (s * x) + s * deriv u (s * x))
        + (-2 * b * u (s * x) + (c - 2 * b * x) * (deriv u (s * x) * s))
        + s * (deriv (deriv u) (s * x) * s)) := by
  have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => c * t - b * t ^ 2) (c - 2 * b * t) t := by
    intro t
    have h0 := ((hasDerivAt_id' t).const_mul c).sub (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul b)
    have hf : (fun t : ℝ => c * t - b * t ^ 2) = (fun y : ℝ => c * y - b * (y * y)) := by
      funext y; ring
    rw [hf]
    exact h0.congr_deriv (by ring)
  have hFd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (c * t - b * t ^ 2))
      (Real.exp (c * t - b * t ^ 2) * (c - 2 * b * t)) t := fun t => (hg t).exp
  have hs : ∀ t : ℝ, HasDerivAt (fun t : ℝ => s * t) s t := by
    intro t
    have := (hasDerivAt_id' t).const_mul s
    convert this using 1 <;> first | rfl | ring | (simp; done) | (simp; ring) | (norm_num; ring)
  have hU : ∀ t > 0, HasDerivAt (fun t => u (s * t)) (deriv u (s * t) * s) t := by
    intro t ht
    exact (hu (s * t) (by positivity)).1.hasDerivAt.comp t (hs t)
  have hU' : ∀ t > 0, HasDerivAt (fun t => deriv u (s * t)) (deriv (deriv u) (s * t) * s) t := by
    intro t ht
    exact (hu (s * t) (by positivity)).2.hasDerivAt.comp t (hs t)
  have h1 : ∀ t > 0, HasDerivAt (fun t => Real.exp (c * t - b * t ^ 2) * u (s * t))
      (Real.exp (c * t - b * t ^ 2) * ((c - 2 * b * t) * u (s * t) + s * deriv u (s * t))) t := by
    intro t ht
    have := (hFd t).mul (hU t ht)
    convert this using 1 <;> first | rfl | ring | (simp; done) | (simp; ring) | (norm_num; ring)
  have hd1 : deriv (fun t => Real.exp (c * t - b * t ^ 2) * u (s * t)) =ᶠ[nhds x]
      fun t => Real.exp (c * t - b * t ^ 2) * ((c - 2 * b * t) * u (s * t) + s * deriv u (s * t)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact (h1 t ht).deriv
  have hp : HasDerivAt (fun t : ℝ => c - 2 * b * t) (-2 * b) x := by
    have := ((hasDerivAt_id' x).const_mul (2 * b)).const_sub c
    convert this using 1 <;> first | rfl | ring | (simp; done) | (simp; ring) | (norm_num; ring)
  have h2 := (hFd x).mul ((hp.mul (hU x hx)).add ((hU' x hx).const_mul s))
  refine ⟨(h1 x hx).deriv, ?_⟩
  rw [hd1.deriv_eq]
  have h2' : HasDerivAt (fun t => Real.exp (c * t - b * t ^ 2) * ((c - 2 * b * t) * u (s * t) + s * deriv u (s * t)))
      (Real.exp (c * x - b * x ^ 2) * (c - 2 * b * x) * ((c - 2 * b * x) * u (s * x) + s * deriv u (s * x)) +
        Real.exp (c * x - b * x ^ 2) * ((-2 * b * u (s * x) + (c - 2 * b * x) * (deriv u (s * x) * s)) +
          s * (deriv (deriv u) (s * x) * s))) x := h2
  rw [h2'.deriv]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_168872.main := by
  intro α β κ σ lam hα hβ hκ hσ
  have hσ0 : σ ≠ 0 := hσ.ne'
  obtain ⟨K, hKd⟩ : ∃ K, K = κ / σ := ⟨_, rfl⟩
  obtain ⟨L, hLd⟩ : ∃ L, L = lam ^ 2 / σ := ⟨_, rfl⟩
  have hKp : 0 < K := hKd ▸ div_pos hκ hσ
  have hκK : κ = K * σ := by rw [hKd]; exact (div_mul_cancel₀ _ hσ0).symm
  have hlL : lam ^ 2 = L * σ := by rw [hLd]; exact (div_mul_cancel₀ _ hσ0).symm
  subst hκK
  have hpos : 0 < -2 * α * K := by nlinarith
  obtain ⟨s, hs0, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = -2 * α * K :=
    ⟨Real.sqrt (-2 * α * K), Real.sqrt_pos.2 hpos, Real.sq_sqrt hpos.le⟩
  have hsn : s ≠ 0 := hs0.ne'
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = -α * K := ⟨_, rfl⟩
  have hαK : α * K ≠ 0 := by nlinarith
  obtain ⟨c, hc2⟩ : ∃ c : ℝ, 2 * α * K * c = 2 * b * β * K - 4 * α ^ 2 * L :=
    ⟨(2 * b * β * K - 4 * α ^ 2 * L) / (2 * α * K), by
      rw [mul_comm]; exact div_mul_cancel₀ _ (by intro h; apply hαK; linarith)⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ * s = -(2 * c + K * β) := ⟨-(2 * c + K * β) / s, div_mul_cancel₀ _ hsn⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A * s ^ 2 = c ^ 2 - 2 * b + K * β * c - 4 * α * β * L :=
    ⟨(c ^ 2 - 2 * b + K * β * c - 4 * α * β * L) / s ^ 2, div_mul_cancel₀ _ (pow_ne_zero 2 hsn)⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q * s = 2 * α * K - L * β ^ 2 := ⟨(2 * α * K - L * β ^ 2) / s, div_mul_cancel₀ _ hsn⟩
  refine ⟨s, b, c, δ, A, q, hs0, ?_⟩
  intro u hu x hx
  obtain ⟨e1, e2⟩ := calcPart c b s hs0 u hu x hx
  have e1' : ∀ y : ℝ, (2 * α * (K * σ) - L * σ * y) / σ = 2 * α * K - L * y := by
    intro y; rw [eq_comm, eq_div_iff hσ0]; ring
  have e2' : ∀ y : ℝ, y * (K * σ) / σ = y * K := by
    intro y; rw [eq_comm, eq_div_iff hσ0]; ring
  simp only [eigenOperator, heunOperator]
  rw [e2, e1, hlL, e1', e2']
  linear_combination Real.exp (c * x - b * x ^ 2) * u (s * x) *
      (4 * x ^ 3 * b * hb - 4 * c * x ^ 2 * hb + x ^ 2 * hc2 - x * hA + hq) +
    Real.exp (c * x - b * x ^ 2) * deriv u (s * x) * x * s * (hδ + x * hs2 - 4 * x * hb)
