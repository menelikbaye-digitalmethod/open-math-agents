import OMAStatements.S_arxiv_2512_04523

open OMA.S_arxiv_2512_04523
open scoped InnerProductSpace


private theorem proxMin {n : ℕ} {f m : Space n → ℝ} {g : Space n → Space n} {M : ℝ} {y : Space n}
    (hM : 0 < M) (hm : ModelAt f g y m) :
    ∃ p, ∀ u, m p + M/2 * ‖p-y‖^2 ≤ m u + M/2 * ‖u-y‖^2 := by
  let R := 2 * ‖g y‖ / M
  let F := fun u : Space n => m u + M/2 * ‖u-y‖^2
  have hcont : Continuous m := continuousOn_univ.mp (hm.1.continuousOn isOpen_univ)
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hy : y ∈ Metric.closedBall y R := Metric.mem_closedBall_self (by dsimp [R]; positivity)
  obtain ⟨p, hp, h⟩ := (isCompact_closedBall y R).exists_isMinOn ⟨y, hy⟩ hc.continuousOn
  refine ⟨p, fun u => ?_⟩
  by_cases hu : u ∈ Metric.closedBall y R
  · exact h hu
  apply le_trans (h hy)
  change m y + M/2 * ‖y-y‖^2 ≤ m u + M/2 * ‖u-y‖^2
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero]
  have hd : R < ‖u-y‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  have hrad := (div_lt_iff₀ hM).mp hd
  have hi := abs_real_inner_le_norm (g y) (u-y)
  have hl := (hm.2 u).1
  have he := (hm.2 y).2
  nlinarith [neg_abs_le ⟪g y,u-y⟫_ℝ, mul_nonneg (norm_nonneg (u-y)) (le_of_lt (show 0 < ‖u-y‖ * M - 2 * ‖g y‖ by linarith))]

private theorem proxSupport {n : ℕ} {m : Space n → ℝ} {M : ℝ} {y p : Space n}
    (hc : ConvexOn ℝ Set.univ m)
    (hp : ∀ u, m p + M/2 * ‖p-y‖^2 ≤ m u + M/2 * ‖u-y‖^2) (u : Space n) :
    m p + M * ⟪y-p,u-p⟫_ℝ ≤ m u := by
  have aux (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
      m p + M * ⟪y-p,u-p⟫_ℝ ≤ m u + t * (M/2 * ‖u-p‖^2) := by
    let v := (1-t) • p + t • u
    have hcv := hc.2 (Set.mem_univ p) (Set.mem_univ u) (sub_nonneg.mpr ht') ht.le (sub_add_cancel 1 t)
    have hv : v-y = (p-y) + t • (u-p) := by dsimp [v]; module
    have h := hp v
    rw [hv, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h
    have hi : ⟪p-y,u-p⟫_ℝ = -⟪y-p,u-p⟫_ℝ := by rw [← inner_neg_left, neg_sub]
    rw [hi] at h
    change m v ≤ (1-t)*m p+t*m u at hcv
    apply (mul_le_mul_iff_right₀ ht).mp
    nlinarith
  by_contra! hneg
  let e := m p + M * ⟪y-p,u-p⟫_ℝ - m u
  let b := |M/2 * ‖u-p‖^2| + 1
  have he : 0 < e := sub_pos.mpr hneg
  have hb : 0 < b := by dsimp [b]; positivity
  let t := min 1 (e/b)
  have ht : 0 < t := lt_min zero_lt_one (div_pos he hb)
  have htb : t*b ≤ e := (le_div_iff₀ hb).mp (min_le_right _ _)
  have hh := aux t ht (min_le_left _ _)
  have hsmall : M/2 * ‖u-p‖^2 < b := by dsimp [b]; linarith [le_abs_self (M/2 * ‖u-p‖^2)]
  have hh' := mul_lt_mul_of_pos_left hsmall ht
  dsimp [e] at htb
  linarith

private theorem stepBound {n : ℕ} {f m : Space n → ℝ} {g : Space n → Space n} {M : ℝ}
    {y p : Space n} (hs : SmoothConvex f g M) (hm : ModelAt f g y m)
    (hp : ∀ u, m p + M/2 * ‖p-y‖^2 ≤ m u + M/2 * ‖u-y‖^2) :
    SeriousStep f m M (1/2) y p ∧
    ∀ u, f p - f u ≤ M * ⟪y-p,y-u⟫_ℝ - M/2 * ‖y-p‖^2 := by
  have supp := proxSupport hm.1 hp
  have err : f p ≤ m p + M/2 * ‖y-p‖^2 := by
    have hu := (hs y p).2
    rw [norm_sub_rev p y] at hu
    linarith [(hm.2 p).1]
  constructor
  · refine ⟨hp, ?_⟩
    have h := supp y
    rw [real_inner_self_eq_norm_sq] at h
    linarith [(hm.2 y).2]
  · intro u
    have h := supp u
    have hi : ⟪y-p,u-p⟫_ℝ = ‖y-p‖^2 - ⟪y-p,y-u⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_sub_right]
      congr 1
      abel
    rw [hi] at h
    linarith [(hm.2 u).2]

private noncomputable def weight : ℕ → ℝ
  | 0 => 0
  | k+1 => weight k + (1 + Real.sqrt (1 + 4 * weight k))/2

private noncomputable def inc (k : ℕ) := (1 + Real.sqrt (1 + 4 * weight k))/2

private theorem weightFacts (k : ℕ) :
    (k:ℝ)^2/4 ≤ weight k ∧ 0 < inc k ∧ weight (k+1) = inc k ^ 2 := by
  have base (j : ℕ) (hj : (j:ℝ)^2/4 ≤ weight j) :
      ((j+1:ℕ):ℝ)^2/4 ≤ weight (j+1) ∧ 0 < inc j ∧ weight (j+1) = inc j ^ 2 := by
    have hW : 0 ≤ weight j := by nlinarith [sq_nonneg (j:ℝ)]
    have hsq := Real.sq_sqrt (show 0 ≤ 1+4*weight j by linarith)
    have hroot : (j:ℝ) ≤ Real.sqrt (1+4*weight j) := by
      apply Real.le_sqrt_of_sq_le
      linarith
    have hstep : weight (j+1) = inc j ^ 2 := by
      simp only [weight, inc]
      nlinarith
    refine ⟨?_, by dsimp [inc]; positivity, hstep⟩
    rw [hstep]
    push_cast
    dsimp [inc]
    nlinarith [mul_nonneg (sub_nonneg.mpr hroot) (show 0 ≤ Real.sqrt (1+4*weight j) + (j:ℝ) + 2 by positivity)]
  have hw : ∀ j : ℕ, (j:ℝ)^2/4 ≤ weight j := by
    intro j
    induction j with
    | zero => simp [weight]
    | succ j ih => exact (base j ih).1
  exact ⟨hw k, (base k (hw k)).2⟩

private theorem potential {n : ℕ} {f : Space n → ℝ} {x z y p u : Space n} {A a M : ℝ}
    (hA : 0 ≤ A) (ha : 0 < a) (he : A+a = a^2)
    (hy : y = (A/(A+a)) • x + (a/(A+a)) • z)
    (h : ∀ v, f p - f v ≤ M * ⟪y-p,y-v⟫_ℝ - M/2 * ‖y-p‖^2) :
    (A+a)*(f p - f u) + M/2 * ‖z-a • (y-p)-u‖^2 ≤
      A*(f x - f u) + M/2 * ‖z-u‖^2 := by
  let d := y-p
  have hden : A+a ≠ 0 := by positivity
  have hmix : (A+a) • y = A • x + a • z := by
    rw [hy, smul_add, smul_smul, smul_smul]
    field_simp
  have hc := congrArg (fun q => ⟪d,q⟫_ℝ) hmix
  simp only [real_inner_smul_right,inner_add_right] at hc
  have hi : A * ⟪d,y-x⟫_ℝ + a * ⟪d,y-u⟫_ℝ = a * ⟪d,z-u⟫_ℝ := by
    simp only [inner_sub_right]
    linarith
  have hx := mul_le_mul_of_nonneg_left (h x) hA
  have hu := mul_le_mul_of_nonneg_left (h u) ha.le
  change A * (f p - f x) ≤ A * (M * ⟪d,y-x⟫_ℝ - M/2 * ‖d‖^2) at hx
  change a * (f p - f u) ≤ a * (M * ⟪d,y-u⟫_ℝ - M/2 * ‖d‖^2) at hu
  change (A+a)*(f p - f u) + M/2 * ‖z-a • d-u‖^2 ≤ _
  rw [show z-a • d-u = (z-u)-a • d by abel, norm_sub_sq_real, real_inner_smul_right,
    ← real_inner_comm (z-u) d, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  linear_combination (norm := ring_nf <;> norm_num) hx + hu + M * hi - (M/2 * ‖d‖^2) * he

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_04523.main := by
  refine ⟨weight, inc, 1/2, rfl, by norm_num, by norm_num, fun k => ⟨(weightFacts k).2.1, rfl⟩, ?_⟩
  intro n f g M hM hs x₀ model hm
  choose step hstep using fun k y => proxMin hM (hm k y)
  let center (k : ℕ) (s : Space n × Space n) :=
    (weight k / weight (k+1)) • s.1 + (inc k / weight (k+1)) • s.2
  let state : ℕ → Space n × Space n := Nat.rec (x₀,x₀) fun k s =>
    let y := center k s
    let p := step k y
    (p, s.2 - inc k • (y-p))
  let x := fun k => (state k).1
  let z := fun k => (state k).2
  let y := fun k => center k (state k)
  have stepFacts (k : ℕ) := stepBound hs (hm k (y k)) (hstep k (y k))
  refine ⟨x,z,y,rfl,rfl,fun k => ⟨rfl,(stepFacts k).1,rfl⟩, ?_⟩
  intro u hmin
  have energy (k : ℕ) :
      weight k * (f (x k)-f u) + M/2*‖z k-u‖^2 ≤ M/2*‖x₀-u‖^2 := by
    induction k with
    | zero => simp [weight, z, state]
    | succ k ih =>
      have hw := weightFacts k
      have hW : 0 ≤ weight k := by nlinarith [hw.1, sq_nonneg (k:ℝ)]
      exact le_trans (potential (A := weight k) (a := inc k) (M := M) (u := u)
        (x := x k) (z := z k) hW hw.2.1 hw.2.2 rfl (stepFacts k).2) ih
  intro k hk
  have hmul := mul_le_mul_of_nonneg_right (weightFacts k).1 (sub_nonneg.mpr (hmin (x k)))
  nlinarith [energy k, mul_nonneg hM.le (sq_nonneg ‖z k-u‖)]
