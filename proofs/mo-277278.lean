import OMAStatements.S_mo_277278

open OMA.S_mo_277278 Filter Topology
namespace ParametricPolytope

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (t : ℝ)

noncomputable def active (x : Fin n → ℝ) : Finset (Rows m n) :=
  Finset.univ.filter fun i => (rows A).mulVec x i = rhs b t i

theorem extreme_null {x : Fin n → ℝ} (hx : x ∈ (poly A b t).extremePoints ℝ)
    (d : Fin n → ℝ) (hd : (subRows A (active A b t x)).mulVec d = 0) : d = 0 := by
  classical
  let R := rows A
  let u := R.mulVec x
  let v := R.mulVec d
  let c := rhs (n:=n) b t
  have tight (i : Rows m n) (hi : u i = c i) : v i = 0 :=
    congrFun hd ⟨i,by simpa [active] using hi⟩
  have small (i : Rows m n) : ∀ᶠ e : ℝ in 𝓝 0,
      u i + e * v i ≤ c i ∧ u i - e * v i ≤ c i := by
    by_cases h : u i = c i
    · exact Filter.Eventually.of_forall fun e => by simp [tight i h,h]
    · have hlt : u i < c i := lt_of_le_of_ne (hx.1 i) h
      have h₁ : ContinuousAt (fun e : ℝ => u i + e * v i) 0 := by fun_prop
      have h₂ : ContinuousAt (fun e : ℝ => u i - e * v i) 0 := by fun_prop
      have h₁' := h₁.eventually_lt_const (show u i + 0 * v i < c i by simpa using hlt)
      have h₂' := h₂.eventually_lt_const (show u i - 0 * v i < c i by simpa using hlt)
      filter_upwards [h₁',h₂'] with e he₁ he₂ using ⟨he₁.le,he₂.le⟩
  have hevery := (Filter.eventually_all.mpr small).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he,H⟩ := (hpos.and hevery).exists
  have hp : x+e • d ∈ poly A b t := by
    change R.mulVecLin (x+e • d) ≤ c
    rw [map_add,map_smul]; exact fun i => (H i).1
  have hm : x-e • d ∈ poly A b t := by
    change R.mulVecLin (x-e • d) ≤ c
    rw [map_sub,map_smul]; exact fun i => (H i).2
  have hs : x ∈ openSegment ℝ (x+e • d) (x-e • d) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext j
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have heq := hx.2 hp hm hs
  have heq' : e • d = 0 := (add_eq_left.mp heq)
  exact (smul_eq_zero.mp heq').resolve_left he.ne'

theorem det_active {x : Fin n → ℝ} (hx : x ∈ (poly A b t).extremePoints ℝ) :
    let M := subRows A (active A b t x)
    (M.transpose * M).det ≠ 0 := by
  classical
  let M := subRows A (active A b t x)
  have hk : LinearMap.ker M.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro d hd; exact extreme_null A b t hx d hd
  have hg : LinearMap.ker (M.transpose * M).mulVecLin = ⊥ :=
    (Matrix.ker_mulVecLin_transpose_mul_self M).trans hk
  have hu : IsUnit (M.transpose * M) := Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp hg)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

theorem solve_candidate (s : Finset (Rows m n)) (x : Fin n → ℝ)
    (hd : ((subRows A s).transpose * subRows A s).det ≠ 0)
    (hx : (subRows A s).mulVec x = fun i : s => rhs b t i.val) : candidate A b s t = x := by
  let M := subRows A s
  change (M.transpose * M)⁻¹.mulVec (M.transpose.mulVec _) = x
  rw [← hx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]

theorem extreme_of_rows (s : Finset (Rows m n)) (x : Fin n → ℝ)
    (hd : ((subRows A s).transpose * subRows A s).det ≠ 0)
    (hx : x ∈ poly A b t)
    (ht : (subRows A s).mulVec x = fun i : s => rhs b t i.val) :
    x ∈ (poly A b t).extremePoints ℝ := by
  refine ⟨hx,?_⟩
  intro y hy z hz hseg
  obtain ⟨a,c,ha,hc,hs,h⟩ := hseg
  have ty : (subRows A s).mulVec y = fun i : s => rhs b t i.val := by
    funext i
    have H := congrFun (congrArg (subRows A s).mulVecLin h) i
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVecLin_apply] at H
    rw [ht] at H
    change a * (rows A).mulVec y i.val + c * (rows A).mulVec z i.val = rhs b t i.val at H
    change (rows A).mulVec y i.val = rhs b t i.val
    by_contra hn
    have hlt := lt_of_le_of_ne (hy i.val) hn
    have hstrict := mul_lt_mul_of_pos_left hlt ha
    have hweak := mul_le_mul_of_nonneg_left (hz i.val) hc.le
    nlinarith [hstrict,hweak,congrArg (· * rhs b t i.val) hs]
  exact (solve_candidate A b t s y hd ty).symm.trans (solve_candidate A b t s x hd ht)

end ParametricPolytope

theorem OMA.solution : type_of% @OMA.S_mo_277278.main := by
  classical
  intro m n A b t
  constructor
  · intro h s hd x hx ht
    exact h _ (ParametricPolytope.extreme_of_rows A b t s _ hd hx ht)
  · intro h x hx
    let s := ParametricPolytope.active A b t x
    have ht : (subRows A s).mulVec x = fun i : s => rhs b t i.val := by
      funext i; exact (Finset.mem_filter.mp i.property).2
    have hd := ParametricPolytope.det_active A b t hx
    have he := ParametricPolytope.solve_candidate A b t s x hd ht
    have H := h s hd
    rw [he] at H
    exact H hx.1 ht
