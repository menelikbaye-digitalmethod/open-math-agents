import OMAStatements.S_mo_203588

/-!
# mo-203588: feasibility of the diagonal/antidiagonal transportation problem

`Feasible a b w` asks for a probability weighting `w` of the cells of an `n × n` grid with
prescribed antidiagonal sums `a` and diagonal sums `b`. Feasibility is equivalent to the dual
inequalities `∑ u a + ∑ v b ≤ c` for all `u, v, c` with `u (anti p) + v (diag p) ≤ c` on every
cell.

* Necessity: regroup `∑ u a + ∑ v b` cellwise as `∑ w_p (u (anti p) + v (diag p)) ≤ c`.
* Sufficiency: the set of margin pairs of probability weightings is the image of the standard
  simplex under a linear map, hence compact and convex. If `(a, b)` lay outside it, the
  Hahn–Banach separation theorem would give a functional `f` and a level `u` with
  `f (a, b) < u < f (margins of δ_p)` for every cell `p`; writing `f` in coordinates turns this
  into a violated dual inequality.
-/

open scoped BigOperators
open OMA.S_mo_203588

/-- Regrouping a sum over margins as a sum over cells. -/
theorem mo203588_fib {n : ℕ} (g : Cell n → Diagonal n) (w : Cell n → ℝ)
    (F : Diagonal n → ℝ) :
    ∑ i, F i * (∑ q with g q = i, w q) = ∑ q, F (g q) * w q := by
  calc ∑ i, F i * (∑ q with g q = i, w q)
      = ∑ i, ∑ q with g q = i, F (g q) * w q := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun q hq => ?_)
        rw [(Finset.mem_filter.mp hq).2]
    _ = ∑ q, F (g q) * w q := Finset.sum_fiberwise Finset.univ g _

/-- The margin map, as a linear map. -/
noncomputable def mo203588_margins (n : ℕ) :
    (Cell n → ℝ) →ₗ[ℝ] (Diagonal n → ℝ) × (Diagonal n → ℝ) where
  toFun w := (fun i => ∑ p with anti p = i, w p, fun j => ∑ p with diag p = j, w p)
  map_add' x y := by
    ext i
    · simp [Finset.sum_add_distrib]
    · simp [Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    · simp [Finset.mul_sum]
    · simp [Finset.mul_sum]

theorem OMA.solution : type_of% @OMA.S_mo_203588.main := by
  intro n a b
  constructor
  · rintro ⟨w, hw01, hw1, ha, hb⟩ u v c huv
    simp only [← ha, ← hb]
    rw [mo203588_fib, mo203588_fib]
    calc ∑ q, u (anti q) * w q + ∑ q, v (diag q) * w q
        = ∑ q, (u (anti q) + v (diag q)) * w q := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          ring
      _ ≤ ∑ q, c * w q :=
          Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_right (huv q) (hw01 q).1)
      _ = c := by rw [← Finset.mul_sum, hw1, mul_one]
  · intro hdual
    by_contra hnf
    set L := mo203588_margins n with hL
    set K := L '' stdSimplex ℝ (Cell n) with hK
    have hKconv : Convex ℝ K := (convex_stdSimplex ℝ (Cell n)).linear_image L
    have hKcomp : IsCompact K :=
      (isCompact_stdSimplex ℝ (Cell n)).image (LinearMap.continuous_of_finiteDimensional L)
    have hnot : (a, b) ∉ K := by
      rintro ⟨w, hw, hwab⟩
      apply hnf
      refine ⟨w, fun p => ⟨hw.1 p, ?_⟩, hw.2, fun i => ?_, fun i => ?_⟩
      · calc w p ≤ ∑ q, w q :=
              Finset.single_le_sum (fun q _ => hw.1 q) (Finset.mem_univ p)
          _ = 1 := hw.2
      · exact congrFun (congrArg Prod.fst hwab) i
      · exact congrFun (congrArg Prod.snd hwab) i
    obtain ⟨f, u, hfab, hfK⟩ := geometric_hahn_banach_point_closed hKconv hKcomp.isClosed hnot
    classical
    let e : Diagonal n → Diagonal n → ℝ := fun i j => if i = j then 1 else 0
    let F : Diagonal n → ℝ := fun i => f (e i, 0)
    let G : Diagonal n → ℝ := fun j => f (0, e j)
    have hdec : ∀ x y : Diagonal n → ℝ, f (x, y) = ∑ i, x i * F i + ∑ j, y j * G j := by
      intro x y
      have h1 : ((x, y) : (Diagonal n → ℝ) × (Diagonal n → ℝ)) =
          ∑ i, x i • ((e i, 0) : (Diagonal n → ℝ) × (Diagonal n → ℝ)) +
            ∑ j, y j • ((0, e j) : (Diagonal n → ℝ) × (Diagonal n → ℝ)) := by
        ext k
        · simp [Prod.fst_sum, Finset.sum_apply, e]
        · simp [Prod.snd_sum, Finset.sum_apply, e]
      rw [h1, map_add, map_sum, map_sum]
      simp only [map_smul, smul_eq_mul]
      rfl
    have hfL : ∀ w : Cell n → ℝ, f (L w) = ∑ q, (F (anti q) + G (diag q)) * w q := by
      intro w
      change f ((fun i => ∑ p with anti p = i, w p), (fun j => ∑ p with diag p = j, w p)) = _
      rw [hdec]
      have h1 : ∑ i, (∑ p with anti p = i, w p) * F i = ∑ q, F (anti q) * w q := by
        rw [← mo203588_fib]
        exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      have h2 : ∑ j, (∑ p with diag p = j, w p) * G j = ∑ q, G (diag q) * w q := by
        rw [← mo203588_fib]
        exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      rw [h1, h2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun q _ => by ring)
    have hvert : ∀ p : Cell n, u < F (anti p) + G (diag p) := by
      intro p
      have hmem : (fun q : Cell n => if p = q then (1 : ℝ) else 0) ∈ stdSimplex ℝ (Cell n) := by
        refine ⟨fun q => ?_, ?_⟩
        · by_cases h : p = q <;> simp [h]
        · simp
      have h := hfK _ ⟨_, hmem, rfl⟩
      rw [hfL] at h
      simpa using h
    have hd := hdual (fun i => -F i) (fun j => -G j) (-u) (fun p => by
      have := hvert p
      linarith)
    have hfab' := hdec a b
    have e1 : ∑ i, -F i * a i = -∑ i, a i * F i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have e2 : ∑ j, -G j * b j = -∑ j, b j * G j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [e1, e2] at hd
    linarith
