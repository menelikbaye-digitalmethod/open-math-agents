import OMAStatements.S_mo_409188

namespace OMA.P_mo_409188

open OMA.S_mo_409188

private noncomputable def gauge (x : H) : ℝ :=
  Real.sqrt (Real.sqrt (rho x))

private def w (x : H) : ℂ := ⟨x.1, x.2.1⟩

private def phi (x : H) : ℂ := ⟨x.1 ^ 2 + x.2.1 ^ 2, 4 * x.2.2⟩

private lemma rho_nonneg (x : H) : 0 ≤ rho x := by
  dsimp [rho]
  positivity

private lemma gauge_nonneg (x : H) : 0 ≤ gauge x :=
  Real.sqrt_nonneg _

private lemma gauge_sq (x : H) : gauge x ^ 2 = Real.sqrt (rho x) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

private lemma norm_phi (x : H) : ‖phi x‖ = gauge x ^ 2 := by
  rw [gauge_sq, Complex.norm_def]
  congr 1
  simp [phi, Complex.normSq_apply, rho]
  ring

private lemma norm_w_le_gauge (x : H) : ‖w x‖ ≤ gauge x := by
  have h1 : ‖w x‖ ^ 2 = x.1 ^ 2 + x.2.1 ^ 2 := by
    rw [Complex.sq_norm]
    simp [w, Complex.normSq_apply]
    ring
  have h2 : x.1 ^ 2 + x.2.1 ^ 2 ≤ Real.sqrt (rho x) := by
    have hnonneg : 0 ≤ x.1 ^ 2 + x.2.1 ^ 2 := by positivity
    rw [← Real.sqrt_sq hnonneg]
    apply Real.sqrt_le_sqrt
    dsimp [rho]
    nlinarith [sq_nonneg x.2.2]
  have hsq : ‖w x‖ ^ 2 ≤ gauge x ^ 2 := by
    rw [h1, gauge_sq]
    exact h2
  have hw0 : 0 ≤ ‖w x‖ := norm_nonneg _
  have hg0 : 0 ≤ gauge x := gauge_nonneg x
  nlinarith

private lemma phi_hmul (u v : H) :
    phi (hmul u v) = phi u + phi v + 2 * (star (w u) * w v) := by
  apply Complex.ext <;> simp [phi, w, hmul] <;> ring

private lemma gauge_hmul_le (u v : H) : gauge (hmul u v) ≤ gauge u + gauge v := by
  have h1 : gauge (hmul u v) ^ 2 ≤ (gauge u + gauge v) ^ 2 := by
    calc
      gauge (hmul u v) ^ 2 = ‖phi (hmul u v)‖ := (norm_phi _).symm
      _ = ‖phi u + phi v + 2 * (star (w u) * w v)‖ := by rw [phi_hmul]
      _ ≤ ‖phi u + phi v‖ + ‖(2 : ℂ) * (star (w u) * w v)‖ := norm_add_le _ _
      _ ≤ ‖phi u‖ + ‖phi v‖ + ‖(2 : ℂ) * (star (w u) * w v)‖ := by
        gcongr
        exact norm_add_le _ _
      _ = gauge u ^ 2 + gauge v ^ 2 + 2 * (‖w u‖ * ‖w v‖) := by
        rw [norm_phi, norm_phi, norm_mul, norm_mul, norm_star]
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [h2]
      _ ≤ gauge u ^ 2 + gauge v ^ 2 + 2 * (gauge u * gauge v) := by
        have hwu := norm_w_le_gauge u
        have hwv := norm_w_le_gauge v
        have hwu0 : 0 ≤ ‖w u‖ := norm_nonneg _
        have hwv0 : 0 ≤ ‖w v‖ := norm_nonneg _
        have hgu0 : 0 ≤ gauge u := gauge_nonneg u
        have hgv0 : 0 ≤ gauge v := gauge_nonneg v
        nlinarith
      _ = (gauge u + gauge v) ^ 2 := by ring
  have h0 : 0 ≤ gauge (hmul u v) := gauge_nonneg _
  have h0' : 0 ≤ gauge u + gauge v := add_nonneg (gauge_nonneg u) (gauge_nonneg v)
  nlinarith

private lemma modelChecks : ModelChecks := by
  refine
    { assoc := ?_
      unit := ?_
      inverse := ?_
      mul_smooth := ?_
      inv_smooth := ?_
      commutator_central := ?_
      metric_nonneg := ?_
      metric_zero := ?_
      metric_symm := ?_
      metric_triangle := ?_
      metric_left := ?_
      metric_continuous := ?_
      dil_smooth := ?_
      dil_mul := ?_
      dil_one := ?_
      dil_comp := ?_
      homothety := ?_ }
  · intro a b c
    ext <;> dsimp [hmul] <;> ring
  · intro a
    constructor <;> (ext <;> dsimp [hmul] <;> ring)
  · intro a
    constructor <;> (ext <;> dsimp [hmul, hinv] <;> ring)
  · dsimp [hmul]
    fun_prop
  · unfold hinv
    fun_prop
  · intro a b c
    dsimp only
    ext <;> dsimp [hmul, hinv] <;> ring
  · intro a b
    exact Real.sqrt_nonneg _
  · intro a b
    constructor
    · intro h
      dsimp [Kdist] at h
      have h1 : Real.sqrt (rho (hmul (hinv a) b)) = 0 :=
        (Real.sqrt_eq_zero (Real.sqrt_nonneg _)).mp h
      have h2 : rho (hmul (hinv a) b) = 0 :=
        (Real.sqrt_eq_zero (rho_nonneg _)).mp h1
      dsimp [rho, hmul, hinv] at h2
      have hxy_sq : ((-a.1 + b.1) ^ 2 + (-a.2.1 + b.2.1) ^ 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg ((-a.1 + b.1) ^ 2 + (-a.2.1 + b.2.1) ^ 2),
          sq_nonneg (-a.2.2 + b.2.2 + (-a.1 * b.2.1 - -a.2.1 * b.1) / 2)]
      have hxy : (-a.1 + b.1) ^ 2 + (-a.2.1 + b.2.1) ^ 2 = 0 := sq_eq_zero_iff.mp hxy_sq
      have h1' : a.1 = b.1 := by
        nlinarith [sq_nonneg (-a.1 + b.1), sq_nonneg (-a.2.1 + b.2.1)]
      have h2' : a.2.1 = b.2.1 := by
        nlinarith [sq_nonneg (-a.1 + b.1), sq_nonneg (-a.2.1 + b.2.1)]
      have hz_sq : (-a.2.2 + b.2.2 + (-a.1 * b.2.1 - -a.2.1 * b.1) / 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg ((-a.1 + b.1) ^ 2 + (-a.2.1 + b.2.1) ^ 2),
          sq_nonneg (-a.2.2 + b.2.2 + (-a.1 * b.2.1 - -a.2.1 * b.1) / 2)]
      have hz : -a.2.2 + b.2.2 + (-a.1 * b.2.1 - -a.2.1 * b.1) / 2 = 0 :=
        sq_eq_zero_iff.mp hz_sq
      have h3' : a.2.2 = b.2.2 := by
        rw [h1', h2'] at hz
        linarith
      exact Prod.ext h1' (Prod.ext h2' h3')
    · rintro rfl
      dsimp [Kdist, rho, hmul, hinv]
      ring_nf
      norm_num
  · intro a b
    dsimp [Kdist]
    congr 2
    dsimp [rho, hmul, hinv]
    ring
  · intro a b c
    have hcomp : hmul (hinv a) c = hmul (hmul (hinv a) b) (hmul (hinv b) c) := by
      ext <;> dsimp [hmul, hinv] <;> ring
    change gauge (hmul (hinv a) c) ≤ gauge (hmul (hinv a) b) + gauge (hmul (hinv b) c)
    rw [hcomp]
    exact gauge_hmul_le _ _
  · intro a b c
    dsimp [Kdist]
    congr 3
    ext <;> dsimp [hmul, hinv] <;> ring
  · dsimp [Kdist, rho, hmul, hinv]
    fun_prop
  · dsimp [dil]
    fun_prop
  · intro t a b
    ext <;> dsimp [dil, hmul] <;> ring
  · intro a
    ext <;> dsimp [dil] <;> ring
  · intro s t a
    ext <;> dsimp [dil] <;> ring
  · intro t ht a b
    have hdil : hmul (hinv (dil t a)) (dil t b) = dil t (hmul (hinv a) b) := by
      ext <;> dsimp [hmul, hinv, dil] <;> ring
    have hrho : rho (dil t (hmul (hinv a) b)) = t ^ 4 * rho (hmul (hinv a) b) := by
      dsimp [rho, dil]
      ring
    dsimp [Kdist]
    rw [hdil, hrho, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have ht4 : Real.sqrt (Real.sqrt (t ^ 4)) = t := by
      have ht2 : t ^ 4 = (t ^ 2) ^ 2 := by ring
      rw [ht2, Real.sqrt_sq (by positivity), Real.sqrt_sq ht.le]
    rw [ht4]

private lemma kdist_lt_of_rho_lt {p₁ q₁ p₂ q₂ : H}
    (h : rho (hmul (hinv p₁) q₁) < rho (hmul (hinv p₂) q₂)) :
    Kdist p₁ q₁ < Kdist p₂ q₂ := by
  dsimp [Kdist]
  exact Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) (Real.sqrt_lt_sqrt (rho_nonneg _) h)

private lemma dil_zero (t : ℝ) : dil t 0 = 0 := by
  ext <;> dsimp [dil] <;> ring

private lemma dil_comm (s t : ℝ) (x : H) : dil s (dil t x) = dil t (dil s x) := by
  ext <;> dsimp [dil] <;> ring

end OMA.P_mo_409188

theorem OMA.solution : type_of% @OMA.S_mo_409188.main := by
  refine ⟨OMA.P_mo_409188.modelChecks, ?_⟩
  intro M hM
  let s : ℝ := M + 1
  have hs : 0 < s := by linarith
  let a₀ : OMA.S_mo_409188.H := (-3, -1, -3)
  let g₀ : OMA.S_mo_409188.H := (-2, -4, -4)
  refine ⟨OMA.S_mo_409188.dil s a₀, OMA.S_mo_409188.dil s g₀, ?_, ?_, ?_⟩
  · have ha₀ : 1 < OMA.S_mo_409188.Kdist 0 a₀ := by
      have hrho : (1 : ℝ) < OMA.S_mo_409188.rho (OMA.S_mo_409188.hmul (OMA.S_mo_409188.hinv 0) a₀) := by
        dsimp [a₀, OMA.S_mo_409188.rho, OMA.S_mo_409188.hmul, OMA.S_mo_409188.hinv]
        norm_num
      have h1 : (1 : ℝ) = Real.sqrt (Real.sqrt 1) := by norm_num
      rw [h1]
      dsimp [OMA.S_mo_409188.Kdist]
      exact Real.sqrt_lt_sqrt (by positivity) (Real.sqrt_lt_sqrt (by positivity) hrho)
    rw [← OMA.P_mo_409188.dil_zero s, OMA.P_mo_409188.modelChecks.homothety s hs]
    nlinarith
  · have hg₀ : OMA.S_mo_409188.Kdist 0 g₀ < OMA.S_mo_409188.Kdist a₀ g₀ := by
      apply OMA.P_mo_409188.kdist_lt_of_rho_lt
      dsimp [a₀, g₀, OMA.S_mo_409188.rho, OMA.S_mo_409188.hmul, OMA.S_mo_409188.hinv]
      norm_num
    rw [← OMA.P_mo_409188.dil_zero s, OMA.P_mo_409188.modelChecks.homothety s hs,
      OMA.P_mo_409188.modelChecks.homothety s hs]
    exact mul_lt_mul_of_pos_left hg₀ hs
  · have hhalf :
        OMA.S_mo_409188.Kdist a₀ (OMA.S_mo_409188.dil (1 / 2) g₀) <
          OMA.S_mo_409188.Kdist 0 (OMA.S_mo_409188.dil (1 / 2) g₀) := by
      apply OMA.P_mo_409188.kdist_lt_of_rho_lt
      dsimp [a₀, g₀, OMA.S_mo_409188.rho, OMA.S_mo_409188.hmul, OMA.S_mo_409188.hinv,
        OMA.S_mo_409188.dil]
      norm_num
    rw [OMA.P_mo_409188.dil_comm (1 / 2) s g₀, ← OMA.P_mo_409188.dil_zero s,
      OMA.P_mo_409188.modelChecks.homothety s hs,
      OMA.P_mo_409188.modelChecks.homothety s hs]
    exact mul_lt_mul_of_pos_left hhalf hs
