import OMAReductions.R_Erdos101_erdos_101_R20
import Mathlib

/-! A logarithmic-potential proof of the design-matrix rank bound,
combined with @Cameron-Lyons's core extraction and divided differences. -/

/- One-sided approximate diagonal scaling by minimizing a logarithmic potential. -/

open Finset Set
open scoped BigOperators Topology

namespace OMA101DirectScaling

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private noncomputable def rowSupport (C : ι → κ → ℝ) (i : ι) : Finset κ :=
  univ.filter (fun j => 0 < C i j)

private noncomputable def colSupport (C : ι → κ → ℝ) (j : κ) : Finset ι :=
  univ.filter (fun i => 0 < C i j)

private noncomputable def rowSum (C : ι → κ → ℝ) (x : κ → ℝ) (i : ι) : ℝ :=
  ∑ j, C i j * x j

private noncomputable def potential (C : ι → κ → ℝ) (u : ℝ) (x : κ → ℝ) : ℝ :=
  (∑ i, Real.log (rowSum C x i)) - u * ∑ j, Real.log (x j)

private theorem rowSum_pos (C : ι → κ → ℝ) (nonneg : ∀ i j, 0 ≤ C i j)
    (hasEntry : ∀ i, ∃ j, 0 < C i j) {x : κ → ℝ} (hx : ∀ j, 1 ≤ x j) (i : ι) :
    0 < rowSum C x i := by
  obtain ⟨j,hj⟩ := hasEntry i
  calc
    0 < C i j * x j := mul_pos hj (lt_of_lt_of_le zero_lt_one (hx j))
    _ ≤ rowSum C x i :=
      single_le_sum (s:=univ) (fun v _ => mul_nonneg (nonneg i v) (zero_le_one.trans (hx v)))
        (mem_univ j)

private theorem logRow_lower (C : ι → κ → ℝ) (nonneg : ∀ i j, 0 ≤ C i j)
    (hasEntry : ∀ i, ∃ j, 0 < C i j) (q : ℕ)
    (support : ∀ i, (rowSupport C i).card ≤ q)
    {c : ℝ} (entry : ∀ i j, 0 < C i j → c ≤ Real.log (C i j))
    {x : κ → ℝ} (hx : ∀ j, 1 ≤ x j) (i : ι) :
    ∑ j ∈ rowSupport C i, Real.log (x j) ≤ q * (Real.log (rowSum C x i) - c) := by
  have each (j : κ) (hj : 0 < C i j) : Real.log (x j) ≤ Real.log (rowSum C x i)-c := by
    have xj : 0 < x j := lt_of_lt_of_le zero_lt_one (hx j)
    have dom : C i j*x j ≤ rowSum C x i :=
      single_le_sum (s:=univ) (fun v _ => mul_nonneg (nonneg i v) (zero_le_one.trans (hx v))) (mem_univ j)
    have hm := (Real.log_le_log (mul_pos hj xj) dom)
    rw [Real.log_mul hj.ne' xj.ne'] at hm
    linarith [entry i j hj]
  obtain ⟨j,hj⟩ := hasEntry i
  have rw0 : 0 ≤ Real.log (rowSum C x i)-c :=
    (Real.log_nonneg (hx j)).trans (each j hj)
  calc
    _ ≤ ∑ _j ∈ rowSupport C i, (Real.log (rowSum C x i)-c) :=
      sum_le_sum fun j h => each j (Finset.mem_filter.mp h).2
    _ = (rowSupport C i).card * (Real.log (rowSum C x i)-c) := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast support i) rw0

private theorem potential_lower (C : ι → κ → ℝ) (nonneg : ∀ i j, 0 ≤ C i j)
    (hasEntry : ∀ i, ∃ j, 0 < C i j) (q : ℕ) (qpos : 0 < q) (k e : ℝ)
    (rowSmall : ∀ i, (rowSupport C i).card ≤ q) (colLarge : ∀ j, k ≤ (colSupport C j).card)
    {c : ℝ} (entry : ∀ i j, 0 < C i j → c ≤ Real.log (C i j))
    {x : κ → ℝ} (hx : ∀ j, 1 ≤ x j) :
    (Fintype.card ι : ℝ) * c + e * (∑ j, Real.log (x j)) ≤ potential C (k/q-e) x := by
  have swap : (∑ i, ∑ j ∈ rowSupport C i, Real.log (x j)) =
      ∑ j, (colSupport C j).card * Real.log (x j) := by
    simp only [rowSupport,colSupport,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp [←Finset.sum_filter]
  have low : k * (∑ j, Real.log (x j)) ≤ ∑ j, (colSupport C j).card * Real.log (x j) := by
    rw [mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (colLarge j) (Real.log_nonneg (hx j))
  have high : (∑ i, ∑ j ∈ rowSupport C i, Real.log (x j)) ≤
      (q:ℝ) * ((∑ i, Real.log (rowSum C x i)) - Fintype.card ι * c) := by
    calc
      _ ≤ ∑ i, (q:ℝ)*(Real.log (rowSum C x i)-c) :=
        sum_le_sum fun i _ => logRow_lower C nonneg hasEntry q rowSmall entry hx i
      _ = _ := by rw [←mul_sum, sum_sub_distrib]; simp
  rw [swap] at high
  have first := (div_le_iff₀ (by exact_mod_cast qpos : (0:ℝ) < q)).mpr
    (by simpa only [mul_comm (q:ℝ)] using low.trans high)
  have eq : k * (∑ j, Real.log (x j)) / q = (k/q) * ∑ j, Real.log (x j) := by ring
  rw [eq] at first
  unfold potential
  linarith

private theorem potential_continuous (C : ι → κ → ℝ) (nonneg : ∀ i j, 0 ≤ C i j)
    (hasEntry : ∀ i, ∃ j, 0 < C i j) (u : ℝ) :
    ContinuousOn (potential C u) {x | ∀ j, 1 ≤ x j} := by
  unfold potential
  apply ContinuousOn.sub
  · apply continuousOn_finsetSum
    intro i _
    have cf : Continuous (fun x : κ → ℝ => rowSum C x i) := by
      unfold rowSum
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
    exact Real.continuousOn_log.comp cf.continuousOn
      (fun x hx => (rowSum_pos C nonneg hasEntry hx i).ne')
  · apply continuousOn_const.mul
    apply continuousOn_finsetSum
    intro j _
    exact Real.continuousOn_log.comp (continuous_apply j).continuousOn
      (fun x hx => (lt_of_lt_of_le zero_lt_one (hx j)).ne')

private theorem potential_minimum (C : ι → κ → ℝ) (nonneg : ∀ i j, 0 ≤ C i j)
    (hasEntry : ∀ i, ∃ j, 0 < C i j) (q : ℕ) (qpos : 0 < q) (k : ℝ)
    (rowSmall : ∀ i, (rowSupport C i).card ≤ q) (colLarge : ∀ j, k ≤ (colSupport C j).card)
    {e : ℝ} (he : 0 < e) :
    ∃ x : κ → ℝ, (∀ j, 1 ≤ x j) ∧
      ∀ y : κ → ℝ, (∀ j, 1 ≤ y j) → potential C (k/q-e) x ≤ potential C (k/q-e) y := by
  let logs : Finset ℝ := insert 0 ((univ : Finset (ι × κ)).image
    (fun ij => Real.log (C ij.1 ij.2)))
  let c := logs.min' (insert_nonempty _ _)
  have entry (i j) (_ : 0 < C i j) : c ≤ Real.log (C i j) :=
    logs.min'_le _ (mem_insert_of_mem (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩))
  let f := potential C (k/q-e)
  let y₀ : κ → ℝ := fun _ => 1
  let floor : ℝ := (Fintype.card ι : ℝ)*c
  have lower {x : κ → ℝ} (hx : ∀ j, 1 ≤ x j) :
      floor + e*(∑ j, Real.log (x j)) ≤ f x :=
    potential_lower C nonneg hasEntry q qpos k e rowSmall colLarge entry hx
  have floor0 : floor ≤ f y₀ := by
    simpa [y₀] using (lower (x:=y₀) (fun _ => le_rfl))
  let threshold := (f y₀-floor)/e
  have th0 : 0 ≤ threshold := div_nonneg (sub_nonneg.mpr floor0) he.le
  let limit := Real.exp threshold
  let cap : κ → ℝ := fun _ => limit
  have y0_ok : y₀ ∈ Set.Icc y₀ cap := ⟨le_rfl, fun _ => Real.one_le_exp th0⟩
  obtain ⟨x,hx,best⟩ := isCompact_Icc.exists_isMinOn ⟨y₀,y0_ok⟩
    ((potential_continuous C nonneg hasEntry (k/q-e)).mono
      (fun y hy => (Set.mem_Icc.mp hy).1))
  refine ⟨x,(Set.mem_Icc.mp hx).1,fun y hy => ?_⟩
  by_cases inside : y ∈ Set.Icc y₀ cap
  · exact best inside
  have tooBig : ∃ j, limit < y j := by
    by_contra! not
    exact inside ⟨hy,not⟩
  obtain ⟨j,hj⟩ := tooBig
  have ht : threshold < Real.log (y j) := by
    simpa [limit] using Real.log_lt_log (Real.exp_pos threshold) hj
  have all : Real.log (y j) ≤ ∑ j, Real.log (y j) :=
    single_le_sum (s:=univ) (fun i _ => Real.log_nonneg (hy i)) (mem_univ j)
  have scaled := (div_lt_iff₀ he).mp (ht.trans_le all)
  exact (best y0_ok).trans (by linarith [lower hy])

private theorem sum_changed (f g : κ → ℝ) (j : κ)
    (same : ∀ v, v ≠ j → f v = g v) : (∑ v, f v) - (∑ v, g v) = f j - g j := by
  have eq : (∑ v ∈ univ.erase j, f v) = ∑ v ∈ univ.erase j, g v :=
    sum_congr rfl (fun v hv => same v (ne_of_mem_erase hv))
  rw [← sum_erase_add univ f (mem_univ j), ← sum_erase_add univ g (mem_univ j),eq]
  ring

/-- Column weights that make every normalized positive-column mass almost
at least its minimum degree divided by the maximum row support. -/
theorem exists_column_weights (C : ι → κ → ℝ) (nonneg : ∀ i j, 0 ≤ C i j)
    (hasEntry : ∀ i, ∃ j, 0 < C i j) (q : ℕ) (qpos : 0 < q) (k : ℝ)
    (rowSmall : ∀ i, (rowSupport C i).card ≤ q) (colLarge : ∀ j, k ≤ (colSupport C j).card)
    {e : ℝ} (he : 0 < e) :
    ∃ x : κ → ℝ, (∀ j, 1 ≤ x j) ∧
      ∀ j, k/q-e ≤ ∑ i, C i j*x j/rowSum C x i := by
  obtain ⟨x,hx,minimizes⟩ := potential_minimum C nonneg hasEntry q qpos k rowSmall colLarge he
  refine ⟨x,hx,fun j => ?_⟩
  let u := k/q-e
  let ρ := ∑ i, C i j*x j/rowSum C x i
  change u ≤ ρ
  have hρ : 0 ≤ ρ := sum_nonneg (fun i _ => div_nonneg
    (mul_nonneg (nonneg i j) (zero_le_one.trans (hx j))) (rowSum_pos C nonneg hasEntry hx i).le)
  by_contra! bad
  have hu : 0 < u := hρ.trans_lt bad
  let t := (u-ρ)/(2*u)
  have ht : 0 < t := div_pos (sub_pos.mpr bad) (by positivity)
  let z := Function.update x j ((1+t)*x j)
  have upd : z j = (1+t)*x j := by simp [z]
  have same (v : κ) (hv : v≠j) : z v=x v := Function.update_of_ne hv _ _
  have hz (v : κ) : 1 ≤ z v := by
    by_cases hv : v=j
    · subst v
      rw [upd,add_mul,one_mul]
      exact (hx j).trans (le_add_of_nonneg_right (mul_nonneg ht.le (zero_le_one.trans (hx j))))
    · rw [same v hv]
      exact hx v
  have logarithms : (∑ v, Real.log (z v)) - ∑ v, Real.log (x v) = Real.log (1+t) := by
    rw [sum_changed _ _ j (fun v hv => by rw [same v hv]),upd,
      Real.log_mul (by positivity) (by have := hx j; positivity)]
    ring
  have row (i : ι) : Real.log (rowSum C z i)-Real.log (rowSum C x i) ≤
      t*(C i j*x j/rowSum C x i) := by
    have hx0 := rowSum_pos C nonneg hasEntry hx i
    have hz0 := rowSum_pos C nonneg hasEntry hz i
    have hdiff : rowSum C z i - rowSum C x i = t*C i j*x j := by
      unfold rowSum
      rw [sum_changed _ _ j (fun v hv => by rw [same v hv]),upd]
      ring
    have ratio : rowSum C z i/rowSum C x i = 1+t*(C i j*x j/rowSum C x i) := by
      field_simp
      nlinarith only [hdiff]
    rw [← Real.log_div hz0.ne' hx0.ne',ratio]
    have ratio_pos : 0 < 1+t*(C i j*x j/rowSum C x i) := by
      rw [←ratio]
      exact div_pos hz0 hx0
    have hin := Real.log_le_sub_one_of_pos ratio_pos
    linarith
  have rows : (∑ i, Real.log (rowSum C z i)) - (∑ i, Real.log (rowSum C x i)) ≤ t*ρ := by
    rw [←sum_sub_distrib]
    dsimp [ρ]
    rw [mul_sum]
    exact sum_le_sum fun i _ => row i
  have lower : u*Real.log (1+t) ≤ t*ρ := by
    have hmin := minimizes z hz
    change potential C u x ≤ potential C u z at hmin
    unfold potential at hmin
    have eq := congrArg (fun y => u*y) logarithms
    rw [mul_sub] at eq
    linarith only [hmin,rows,eq]
  have la : t/(1+t) ≤ Real.log (1+t) := by
    have pos : 0 < 1+t := by positivity
    calc
      _ = 1-(1+t)⁻¹ := by field_simp; ring
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos pos
  have bound : u*t/(1+t) ≤ t*ρ := calc
    _ = u*(t/(1+t)) := mul_div_assoc ..
    _ ≤ u*Real.log (1+t) := mul_le_mul_of_nonneg_left la hu.le
    _ ≤ _ := lower
  have hi := (div_le_iff₀ (show 0<1+t by positivity)).mp bound
  have err : ρ*t ≤ (u-ρ)/2 := calc
    _ ≤ u*t := mul_le_mul_of_nonneg_right bad.le ht.le
    _ = _ := by dsimp [t]; field_simp
  have recast : u*t ≤ (ρ*(1+t))*t := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hi
  have final := le_of_mul_le_mul_right recast ht
  nlinarith only [err,final,bad]

end OMA101DirectScaling

/- Squared overlap and the trace rank bound for normalized sparse matrices. -/

open Finset
open scoped BigOperators Matrix

namespace OMA101GramEnergy

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Cauchy–Schwarz on the nonzero support, including empty support. -/
private theorem support_cauchy {α : Type*} [Fintype α] {f : α → ℝ} {d : ℕ}
    (h : ((univ : Finset α).filter (fun a => f a ≠ 0)).card ≤ d) :
    (∑ a, f a)^2 ≤ d*(∑ a, f a^2) := by
  classical
  let S := (univ : Finset α).filter (fun a => f a ≠ 0)
  have e1 : ∑ a ∈ S, f a = ∑ a, f a := by
    dsimp [S]
    rw [sum_filter]
    exact sum_congr rfl (fun a _ => by split_ifs with ha <;> simp_all)
  have e2 : ∑ a ∈ S, f a^2 = ∑ a, f a^2 := by
    dsimp [S]
    rw [sum_filter]
    exact sum_congr rfl (fun a _ => by split_ifs with ha <;> simp_all)
  have base := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at base
  rw [e1,e2] at base
  exact base.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h)
    (sum_nonneg fun _ _ => sq_nonneg _))

private theorem off_diagonal_sum (f : κ → ℝ) :
    (∑ j, ∑ k, if j = k then 0 else f j*f k) = (∑ j, f j)^2 - ∑ j, f j^2 := by
  have each (j : κ) : (∑ k, if j = k then 0 else f j*f k) =
      f j*(∑ k, f k)-f j^2 := by
    calc
      _ = ∑ k, (f j*f k - if j=k then f j^2 else 0) := by
        apply sum_congr rfl
        intro k _
        by_cases h : j=k
        · subst k; simp [pow_two]
        · simp [h]
      _ = _ := by rw [sum_sub_distrib,←mul_sum]; simp
  simp only [each,sum_sub_distrib,←sum_mul,pow_two]

private theorem row_budget (f : κ → ℝ) (positive : ∀ j, 0 ≤ f j)
    (q : ℕ) (qpos : 0 < q)
    (hq : ((univ : Finset κ).filter (fun j => f j ≠ 0)).card ≤ q)
    {B : ℝ} (limit : ∑ j, f j ≤ B) :
    (∑ j, ∑ k, if j=k then 0 else f j*f k) ≤ (1-1/(q:ℝ))*B*(∑ j, f j) := by
  have qreal : (0:ℝ) < q := by exact_mod_cast qpos
  have qOne : (1:ℝ) ≤ q := by exact_mod_cast (show 1≤q by omega)
  have ratio : 0 ≤ 1-1/(q:ℝ) := sub_nonneg.mpr ((div_le_iff₀ qreal).mpr (by simpa using qOne))
  have sqBound : (∑ j, f j)^2 / (q:ℝ) ≤ ∑ j, f j^2 := by
    apply (div_le_iff₀ qreal).mpr
    simpa only [mul_comm (∑ j, f j^2)] using support_cauchy hq
  rw [off_diagonal_sum]
  have hsum : 0 ≤ ∑ j, f j := sum_nonneg (fun j _ => positive j)
  calc
    _ ≤ (∑ j, f j)^2 - (∑ j, f j)^2/(q:ℝ) := sub_le_sub_left sqBound _
    _ = (1-1/(q:ℝ))*(∑ j, f j)^2 := by ring
    _ ≤ _ := by
      rw [pow_two,mul_assoc (1-1/(q:ℝ))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right limit hsum) ratio

private theorem trace_square_spectral {M : Matrix κ κ ℝ} (hM : M.IsHermitian) :
    (M*M).trace = ∑ j, hM.eigenvalues j ^ 2 := by
  let D : Matrix κ κ ℝ := Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)
  let U := hM.eigenvectorUnitary
  have eq : M = Unitary.conjStarAlgAut ℝ _ U D := hM.spectral_theorem
  calc
    _ = (Unitary.conjStarAlgAut ℝ _ U (D*D)).trace := by rw [map_mul,←eq]
    _ = (D*D).trace := by
      rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul]
    _ = _ := by simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,pow_two]

/-- The trace squared is bounded by rank times the trace of the square. -/
theorem trace_rank {M : Matrix κ κ ℝ} (hM : M.IsHermitian) :
    M.trace^2 ≤ (M.rank:ℝ)*(M*M).trace := by
  classical
  have hcard : ((univ : Finset κ).filter (fun j => hM.eigenvalues j ≠ 0)).card ≤ M.rank := by
    rw [hM.rank_eq_card_non_zero_eigs]
    rw [Fintype.card_subtype]
  rw [hM.trace_eq_sum_eigenvalues,trace_square_spectral hM]
  exact support_cauchy hcard

/-- A normalized sparse matrix has high rank when its row masses are small. -/
theorem normalized_rank (B : Matrix ι κ ℝ) (q t : ℕ) (qpos : 0<q) {s : ℝ}
    (rowSupport : ∀ i, ((univ : Finset κ).filter (fun j => B i j ≠ 0)).card ≤ q)
    (overlap : ∀ j k, j≠k → ((univ : Finset ι).filter (fun i => B i j*B i k ≠ 0)).card ≤ t)
    (column : ∀ j, ∑ i, (B i j)^2 = 1)
    (row : ∀ i, ∑ j, (B i j)^2 ≤ s) :
    (Fintype.card κ:ℝ)^2 ≤ (B.rank:ℝ)*
      ((Fintype.card κ:ℝ)+(t:ℝ)*(1-1/(q:ℝ))*s*(Fintype.card κ:ℝ)) := by
  classical
  let M := Bᵀ*B
  have inner (j k : κ) : M j k = ∑ i, B i j*B i k := by rfl
  have sym (j k : κ) : M j k = M k j := by simp only [inner,mul_comm]
  have hM : M.IsHermitian := by
    unfold Matrix.IsHermitian
    ext j k
    simpa using sym k j
  have diag (j : κ) : M j j = 1 := by
    simpa only [inner,pow_two] using column j
  have simpleDiag : M.trace = Fintype.card κ := by simp [Matrix.trace,diag]
  let E := fun j k i => if j=k then (0:ℝ) else (B i j)^2*(B i k)^2
  have off (j k : κ) :
      (if j=k then (0:ℝ) else (M j k)^2) ≤ (t:ℝ)*∑ i, E j k i := by
    by_cases eq : j=k
    · simp [E,eq]
    simp only [E, if_neg eq, inner]
    simpa only [mul_pow] using support_cauchy (overlap j k eq)
  have paired (j k : κ) :
      (M j k)^2 = (if j=k then 1 else 0) + (if j=k then 0 else (M j k)^2) := by
    by_cases eq : j=k
    · subst k; simp [diag]
    · simp [eq]
  have rowBound (i : ι) : (∑ j, ∑ k, E j k i) ≤
      (1-1/(q:ℝ))*s*(∑ j, (B i j)^2) := by
    simpa only [E] using row_budget (fun j => (B i j)^2) (fun j => sq_nonneg _) q qpos
      (by simpa using rowSupport i) (row i)
  have sumSq : (∑ i, ∑ j, (B i j)^2) = (Fintype.card κ:ℝ) := by
    rw [sum_comm]
    simp [column]
  have off_total : (∑ j, ∑ k, if j=k then 0 else (M j k)^2) ≤
      (t:ℝ)*(1-1/(q:ℝ))*s*(Fintype.card κ:ℝ) := calc
    _ ≤ ∑ j, ∑ k, (t:ℝ)*∑ i, E j k i :=
      sum_le_sum fun j _ => sum_le_sum fun k _ => off j k
    _ = (t:ℝ)*(∑ i, ∑ j, ∑ k, E j k i) := by
      simp only [←mul_sum]
      congr 1
      calc
        (∑ j, ∑ k, ∑ i, E j k i) = ∑ j, ∑ i, ∑ k, E j k i :=
          sum_congr rfl (fun j _ => sum_comm)
        _ = _ := sum_comm
    _ ≤ (t:ℝ)*(∑ i, (1-1/(q:ℝ))*s*(∑ j, (B i j)^2)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => rowBound i)) (Nat.cast_nonneg t)
    _ = _ := by rw [←mul_sum,sumSq]; ring
  have sqTrace : (M*M).trace = ∑ j, ∑ k, (M j k)^2 := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply,Matrix.mul_apply]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    rw [←sym j k,pow_two]
  have split :
      (∑ j, ∑ k, (M j k)^2) =
        (Fintype.card κ:ℝ)+(∑ j, ∑ k, if j=k then 0 else (M j k)^2) := calc
    _ = ∑ j, ∑ k, ((if j=k then 1 else 0) + if j=k then 0 else (M j k)^2) :=
      sum_congr rfl (fun j _ => sum_congr rfl (fun k _ => paired j k))
    _ = _ := by
      simp only [sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,sum_const,nsmul_eq_mul,mul_one,Finset.card_univ]
  have sqUpper : (M*M).trace ≤ (Fintype.card κ:ℝ)+(t:ℝ)*(1-1/(q:ℝ))*s*(Fintype.card κ:ℝ) := by
    rw [sqTrace,split]
    exact add_le_add_right off_total _
  have rankBound : M.rank ≤ B.rank := Matrix.rank_mul_le_right Bᵀ B
  have diagRank := trace_rank hM
  rw [simpleDiag] at diagRank
  have squareNonneg : 0 ≤ (M*M).trace := by
    rw [sqTrace]
    exact sum_nonneg fun j _ => sum_nonneg fun k _ => sq_nonneg (M j k)
  exact diagRank.trans (mul_le_mul (by exact_mod_cast rankBound) sqUpper squareNonneg (Nat.cast_nonneg _))

end OMA101GramEnergy

namespace OMA101DirectScaling

open Finset
open scoped BigOperators Matrix
open OMA101GramEnergy (normalized_rank)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A real design matrix can be normalized while making its row mass no
greater than the inverse of the approximate scaled column threshold. -/
private theorem normalize_design (A : Matrix ι κ ℝ) (q : ℕ) (qpos : 0<q)
    (hrows : ∀ i, ∃ j, A i j ≠ 0)
    (rowSmall : ∀ i, ((univ : Finset κ).filter (fun j => A i j ≠ 0)).card ≤ q)
    (k : ℝ) (colLarge : ∀ j, k ≤ ((univ : Finset ι).filter (fun i => A i j ≠ 0)).card)
    {e : ℝ} (he : 0 < e) (hcut : e < k/q) :
    ∃ B : Matrix ι κ ℝ, B.rank ≤ A.rank ∧
      (∀ i j, B i j≠0 ↔ A i j≠0) ∧
      (∀ j, ∑ i, (B i j)^2 = 1) ∧
      (∀ i, ∑ j, (B i j)^2 ≤ 1/(k/q-e)) := by
  let C : ι → κ → ℝ := fun i j => (A i j)^2
  have Cpos (i : ι) (j : κ) : 0<C i j ↔ A i j≠0 := by simp [C,sq_pos_iff]
  have nonneg (i : ι) (j : κ) : 0≤C i j := sq_nonneg _
  have rowHas (i : ι) : ∃ j, 0<C i j := (hrows i).imp (fun j hj => (Cpos i j).2 hj)
  have cs : ∀ i, (rowSupport C i).card ≤ q := by
    intro i
    simpa only [rowSupport,Cpos] using rowSmall i
  have cl : ∀ j, k ≤ (colSupport C j).card := by
    intro j
    simpa only [colSupport,Cpos] using colLarge j
  obtain ⟨x,hx,load⟩ := exists_column_weights C nonneg rowHas q qpos k cs cl he
  let mass := fun i j => C i j*x j/rowSum C x i
  let total := fun j => ∑ i, mass i j
  have rowPos (i : ι) : 0 < rowSum C x i := rowSum_pos C nonneg rowHas hx i
  have colPos (j : κ) : 0 < total j := (sub_pos.mpr hcut).trans_le (load j)
  have xpos (j : κ) : 0 < x j := zero_lt_one.trans_le (hx j)
  let R := fun i => (Real.sqrt (rowSum C x i))⁻¹
  let T := fun j => Real.sqrt (x j)/Real.sqrt (total j)
  let B := Matrix.diagonal R * A * Matrix.diagonal T
  have form (i j) : B i j = R i*A i j*T j := by
    simp only [B,Matrix.mul_diagonal,Matrix.diagonal_mul]
  have square (i j) : (B i j)^2 = mass i j/total j := by
    rw [form]
    simp only [R,T,mul_pow,inv_pow,div_pow,Real.sq_sqrt (rowPos i).le,
      Real.sq_sqrt (colPos j).le,Real.sq_sqrt (xpos j).le]
    dsimp [mass,C]
    ring
  refine ⟨B,(Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _),?_,?_,?_⟩
  · intro i j
    have r : R i≠0 := inv_ne_zero (Real.sqrt_pos.2 (rowPos i)).ne'
    have t : T j≠0 := div_ne_zero (Real.sqrt_pos.2 (xpos j)).ne' (Real.sqrt_pos.2 (colPos j)).ne'
    simp [form,r,t]
  · intro j
    simp only [square, ← sum_div]
    change total j/total j = 1
    exact div_self (colPos j).ne'
  · intro i
    have rowsum : ∑ j, mass i j = 1 := by
      simp only [mass, ←sum_div]
      change rowSum C x i/rowSum C x i = 1
      exact div_self (rowPos i).ne'
    calc
      _ = ∑ j, mass i j/total j := sum_congr rfl (fun j _ => square i j)
      _ ≤ ∑ j, mass i j/(k/q-e) := by
        apply sum_le_sum
        intro j _
        exact div_le_div_of_nonneg_left (div_nonneg (mul_nonneg (nonneg i j) (xpos j).le) (rowPos i).le)
          (sub_pos.mpr hcut) (load j)
      _ = _ := by rw [←sum_div,rowsum]

/-- The sharp linear rank bound for real design matrices. This is
Theorem 1.12 of Dadush, Eisenbrand, Pinchasi, Rothvoss and Singer,
proved here using one-sided logarithmic scaling. -/
theorem real_design_rank (A : Matrix ι κ ℝ) (q t : ℕ) (qpos : 0<q)
    (k : ℝ) (kpos : 0<k)
    (hrows : ∀ i, ∃ j, A i j ≠ 0)
    (rows : ∀ i, ((univ : Finset κ).filter (fun j => A i j ≠ 0)).card ≤ q)
    (cols : ∀ j, k ≤ ((univ : Finset ι).filter (fun i => A i j ≠ 0)).card)
    (overlap : ∀ j l, j≠l → ((univ : Finset ι).filter (fun i => A i j*A i l ≠ 0)).card ≤ t) :
    (Fintype.card κ:ℝ)*k ≤ (A.rank:ℝ)*(k+(t:ℝ)*((q:ℝ)-1)) := by
  let n := (Fintype.card κ:ℝ)
  change n*k ≤ _
  by_cases hn : n=0
  · rw [hn,zero_mul]
    have hq : (1:ℝ) ≤ q := by exact_mod_cast qpos
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg kpos.le (mul_nonneg (Nat.cast_nonneg t) (sub_nonneg.mpr hq)))
  have npos : 0 < n := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hn)
  have hq : (0:ℝ)<q := by exact_mod_cast qpos
  have qOne : (1:ℝ)≤q := by exact_mod_cast qpos
  let γ := k/(q:ℝ)
  let z := (t:ℝ)*(1-1/(q:ℝ))
  have z0 : 0≤z := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ((div_le_iff₀ hq).mpr (by simpa using qOne)))
  have γ0 : 0<γ := div_pos kpos hq
  have approx (e : ℝ) (he : 0<e) (heγ : e<γ) : n*(γ-e) ≤ (A.rank:ℝ)*(γ-e+z) := by
    obtain ⟨B,brank,bnz,bcol,brow⟩ := normalize_design A q qpos hrows rows k cols he heγ
    have rowsB (i : ι) : ((univ : Finset κ).filter (fun j => B i j ≠ 0)).card ≤ q := by
      simpa only [bnz] using rows i
    have pairB (j l : κ) (ne : j≠l) :
        ((univ : Finset ι).filter (fun i => B i j*B i l ≠ 0)).card ≤ t := by
      simpa only [mul_ne_zero_iff,bnz] using overlap j l ne
    have bound := normalized_rank B q t qpos rowsB pairB bcol brow
    change n^2 ≤ (B.rank:ℝ)*(n+z*(1/(γ-e))*n) at bound
    have nonneg : 0 ≤ n+z*(1/(γ-e))*n := by
      exact add_nonneg npos.le (mul_nonneg (mul_nonneg z0 (one_div_nonneg.mpr (sub_nonneg.mpr heγ.le))) npos.le)
    have castBR : (B.rank:ℝ) ≤ (A.rank:ℝ) := by exact_mod_cast brank
    have larger := bound.trans (mul_le_mul_of_nonneg_right castBR nonneg)
    have small : n ≤ (A.rank:ℝ)*(1+z*(1/(γ-e))) := by
      apply (mul_le_mul_iff_right₀ npos).mp
      convert larger using 1 <;> ring
    calc
      _ ≤ (A.rank:ℝ)*(1+z*(1/(γ-e)))*(γ-e) :=
        mul_le_mul_of_nonneg_right small (sub_pos.mpr heγ).le
      _ = _ := by field_simp [(sub_pos.mpr heγ).ne']
  have limit : n*γ ≤ (A.rank:ℝ)*(γ+z) := by
    by_contra! fails
    let gap := n*γ-(A.rank:ℝ)*(γ+z)
    have gap0 : 0<gap := sub_pos.mpr fails
    let e := min (γ/2) (gap/(2*n))
    have e0 : 0<e := lt_min (by positivity) (by positivity)
    have eγ : e<γ := (min_le_left ..).trans_lt (half_lt_self γ0)
    have en := (le_div_iff₀ (show 0<2*n by positivity)).mp (show e≤gap/(2*n) from min_le_right ..)
    have step := approx e e0 eγ
    have rhs : (A.rank:ℝ)*(γ-e+z) ≤ (A.rank:ℝ)*(γ+z) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    dsimp [gap] at en
    nlinarith only [en,step,rhs,fails]
  have scaled := mul_le_mul_of_nonneg_right limit hq.le
  have leftEq : n*γ*(q:ℝ) = n*k := by dsimp [γ]; field_simp
  have rightEq : (A.rank:ℝ)*(γ+z)*(q:ℝ) = (A.rank:ℝ)*(k+(t:ℝ)*((q:ℝ)-1)) := by
    dsimp [γ,z]
    field_simp
  rwa [leftEq,rightEq] at scaled

end OMA101DirectScaling

namespace OMA.P_Erdos101_erdos_101_R20_H1

open EuclideanGeometry Finset Matrix
open scoped BigOperators Classical Matrix

/- ### Part 1: Basic line geometry and core extraction -/

private lemma line_eq_of_mem_of_ne {p q a b : ℝ²} (_hpq : p ≠ q) (hab : a ≠ b)
    (ha : a ∈ line[ℝ, p, q]) (hb : b ∈ line[ℝ, p, q]) :
    line[ℝ, a, b] = line[ℝ, p, q] := by
  have hle : line[ℝ, a, b] ≤ line[ℝ, p, q] := by
    refine affineSpan_le.mpr ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  have hba_dir : b -ᵥ a ∈ (line[ℝ, a, b]).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
  have hba_in : b -ᵥ a ∈ (line[ℝ, p, q]).direction :=
    AffineSubspace.direction_le hle hba_dir
  have hdir_pq : (line[ℝ, p, q]).direction = Submodule.span ℝ {q -ᵥ p} := by
    rw [direction_affineSpan, vectorSpan_pair_rev]
  rw [hdir_pq, Submodule.mem_span_singleton] at hba_in
  obtain ⟨t, ht⟩ := hba_in
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at ht
    exact hab (vsub_eq_zero_iff_eq.mp ht.symm).symm
  have hqp_in : q -ᵥ p ∈ (line[ℝ, a, b]).direction := by
    have heq : q -ᵥ p = t⁻¹ • (b -ᵥ a) := by
      rw [← ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]
    rw [heq]
    exact Submodule.smul_mem _ _ hba_dir
  have hdir_le : (line[ℝ, p, q]).direction ≤ (line[ℝ, a, b]).direction := by
    rw [hdir_pq, Submodule.span_singleton_le_iff_mem]
    exact hqp_in
  refine le_antisymm hle (affineSpan_le.mpr ?_)
  intro x hx
  have hxa : x -ᵥ a ∈ (line[ℝ, a, b]).direction :=
    hdir_le (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hx) ha)
  have hmem := AffineSubspace.vadd_mem_of_mem_direction hxa
    (subset_affineSpan ℝ _ (by simp : a ∈ ({a, b} : Set ℝ²)))
  simpa using hmem

private lemma card_pts_on_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hncard : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := hL.2
  have hset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, hset, hncard]

private noncomputable def lines4Finset (S : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
  (((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).image (fun p => line[ℝ, p.1, p.2])).filter
    (fun L => L ∈ linesWithPointsFor 4 (S : Set ℝ²))

private lemma mem_lines4Finset {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ lines4Finset S ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
  simp only [lines4Finset, Finset.mem_filter, Finset.mem_image, Finset.mem_product]
  constructor
  · exact fun h => h.2
  · intro hL
    refine ⟨?_, hL⟩
    rcases hL.1 with ⟨p, hp, q, hq, hpq, rfl⟩
    exact ⟨(p, q), ⟨⟨hp, hq⟩, hpq⟩, rfl⟩

private lemma lines4Finset_card (S : Finset ℝ²) :
    (lines4Finset S).card = (linesWithPointsFor 4 (S : Set ℝ²)).ncard := by
  have hset : ((lines4Finset S : Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)) =
      linesWithPointsFor 4 (S : Set ℝ²) := by
    ext L; exact mem_lines4Finset
  rw [← Set.ncard_coe_finset, hset]

private lemma line_eq_of_mem_lines4 {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {a b : ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hab : a ≠ b) (ha : a ∈ L) (hb : b ∈ L) :
    line[ℝ, a, b] = L := by
  rcases hL.1 with ⟨p, _, q, _, hpq, rfl⟩
  exact line_eq_of_mem_of_ne hpq hab ha hb

private lemma lines4_erase_ge (T : Finset ℝ²) (p : ℝ²) :
    ((lines4Finset T).filter (fun L => p ∉ L)).card ≤ (lines4Finset (T.erase p)).card := by
  refine Finset.card_le_card ?_
  intro L hL
  rw [Finset.mem_filter, mem_lines4Finset] at hL
  rw [mem_lines4Finset]
  obtain ⟨hL4, hpL⟩ := hL
  constructor
  · rcases hL4.1 with ⟨a, ha, b, hb, hab, rfl⟩
    have hap : a ≠ p := fun h => hpL (h ▸ subset_affineSpan ℝ _ (by simp))
    have hbp : b ≠ p := fun h => hpL (h ▸ subset_affineSpan ℝ _ (by simp))
    exact ⟨a, by simp [hap, ha], b, by simp [hbp, hb], hab, rfl⟩
  · have heq : (L : Set ℝ²) ∩ ((T.erase p : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
      ext x
      simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_erase]
      constructor
      · exact fun ⟨hxL, _, hxT⟩ => ⟨hxL, hxT⟩
      · exact fun ⟨hxL, hxT⟩ => ⟨hxL, fun h => hpL (h ▸ hxL), hxT⟩
    rw [heq]
    exact hL4.2

private lemma core_extract (δ : ℝ) (hδ : 0 < δ) (S : Finset ℝ²) (hS : 1 ≤ S.card)
    (hdense : δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard) :
    ∃ T : Finset ℝ², T ⊆ S ∧ (δ / 2) * (S.card : ℝ) ≤ (T.card : ℝ) ∧
      (∀ p ∈ T, (δ / 2) * (S.card : ℝ) ≤ ((lines4Finset T).filter (fun L => p ∈ L)).card) := by
  let P : Finset ℝ² → Prop := fun T =>
    T ⊆ S ∧ (δ / 2) * (S.card : ℝ) ^ 2 + (δ / 2) * (S.card : ℝ) * (T.card : ℝ) ≤
      ((lines4Finset T).card : ℝ)
  have hS_P : P S := by
    refine ⟨Finset.Subset.refl S, ?_⟩
    rw [lines4Finset_card]
    linarith
  let good := S.powerset.filter P
  have hgood_ne : good.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Subset.refl S), hS_P⟩⟩
  obtain ⟨T, hTmem, hTmin⟩ := Finset.exists_min_image good (fun U => U.card) hgood_ne
  obtain ⟨hTS, hTlines⟩ := (Finset.mem_filter.mp hTmem).2
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hTlines_pos : (0 : ℝ) < ((lines4Finset T).card : ℝ) := by
    have : 0 < (δ / 2) * (S.card : ℝ) ^ 2 := by positivity
    have : 0 ≤ (δ / 2) * (S.card : ℝ) * (T.card : ℝ) := by positivity
    linarith
  have hT_ne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    have h0 : (lines4Finset ∅).card = 0 := by simp [lines4Finset]
    rw [h0] at hTlines_pos
    simp at hTlines_pos
  have hdeg : ∀ p ∈ T, (δ / 2) * (S.card : ℝ) ≤ ((lines4Finset T).filter (fun L => p ∈ L)).card := by
    intro p hp
    by_contra hlt
    push Not at hlt
    have hsplit : (lines4Finset T).card =
        ((lines4Finset T).filter (fun L => p ∈ L)).card +
        ((lines4Finset T).filter (fun L => p ∉ L)).card :=
      (Finset.card_filter_add_card_filter_not (s := lines4Finset T) (p := fun L => p ∈ L)).symm
    have herase_ge : (((lines4Finset T).filter (fun L => p ∉ L)).card : ℝ) ≤
        ((lines4Finset (T.erase p)).card : ℝ) := by
      exact_mod_cast lines4_erase_ge T p
    have hcard_er : ((T.erase p).card : ℝ) = (T.card : ℝ) - 1 := by
      have h1 : 1 ≤ T.card := Finset.card_pos.mpr ⟨p, hp⟩
      rw [Finset.card_erase_of_mem hp, Nat.cast_sub h1, Nat.cast_one]
    have hP_er : P (T.erase p) := by
      refine ⟨(Finset.erase_subset p T).trans hTS, ?_⟩
      have hsplitR : ((lines4Finset T).card : ℝ) =
          (((lines4Finset T).filter (fun L => p ∈ L)).card : ℝ) +
          (((lines4Finset T).filter (fun L => p ∉ L)).card : ℝ) := by exact_mod_cast hsplit
      rw [hcard_er]
      nlinarith
    have hmem_er : T.erase p ∈ good :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP_er.1, hP_er⟩
    have hle := hTmin (T.erase p) hmem_er
    have hlt_card : (T.erase p).card < T.card := Finset.card_erase_lt_of_mem hp
    omega
  obtain ⟨p₀, hp₀⟩ := hT_ne
  let Lp₀ := (lines4Finset T).filter (fun L => p₀ ∈ L)
  have hdisj : Set.PairwiseDisjoint (Lp₀ : Set (AffineSubspace ℝ ℝ²))
      (fun L => (T.filter (fun q => q ∈ L)).erase p₀) := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    have hqp : q ≠ p₀ := (Finset.mem_erase.mp hq₁).1
    have hqL₁ : q ∈ L₁ := (Finset.mem_filter.mp (Finset.mem_erase.mp hq₁).2).2
    have hqL₂ : q ∈ L₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp hq₂).2).2
    have hpL₁ : p₀ ∈ L₁ := (Finset.mem_filter.mp hL₁).2
    have hpL₂ : p₀ ∈ L₂ := (Finset.mem_filter.mp hL₂).2
    have h1 := line_eq_of_mem_lines4 (mem_lines4Finset.mp (Finset.mem_filter.mp hL₁).1) hqp hqL₁ hpL₁
    have h2 := line_eq_of_mem_lines4 (mem_lines4Finset.mp (Finset.mem_filter.mp hL₂).1) hqp hqL₂ hpL₂
    exact hne (h1.symm.trans h2)
  have hsub : Lp₀.biUnion (fun L => (T.filter (fun q => q ∈ L)).erase p₀) ⊆ T := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨L, _, hqL⟩
    exact (Finset.mem_filter.mp (Finset.mem_erase.mp hqL).2).1
  have h3deg : 3 * Lp₀.card ≤ T.card := by
    calc 3 * Lp₀.card = ∑ _L ∈ Lp₀, 3 := by simp [mul_comm]
      _ = ∑ L ∈ Lp₀, ((T.filter (fun q => q ∈ L)).erase p₀).card := by
        refine Finset.sum_congr rfl fun L hL => ?_
        have hL4 : L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
          mem_lines4Finset.mp (Finset.mem_filter.mp hL).1
        have hp_in : p₀ ∈ T.filter (fun q => q ∈ L) :=
          Finset.mem_filter.mpr ⟨hp₀, (Finset.mem_filter.mp hL).2⟩
        rw [Finset.card_erase_of_mem hp_in, card_pts_on_line hL4]
      _ = (Lp₀.biUnion (fun L => (T.filter (fun q => q ∈ L)).erase p₀)).card :=
        (Finset.card_biUnion hdisj).symm
      _ ≤ T.card := Finset.card_le_card hsub
  have hT_size : (δ / 2) * (S.card : ℝ) ≤ (T.card : ℝ) := by
    have h1 := hdeg p₀ hp₀
    have h2 : (3 : ℝ) * (Lp₀.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast h3deg
    nlinarith
  exact ⟨T, hTS, hT_size, hdeg⟩

/- ### Part 2: Third divided difference on a 4-point line -/

private lemma divdiff_poly_zero (a b c d : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let w0 := ((a - b) * (a - c) * (a - d))⁻¹
    let w1 := ((b - a) * (b - c) * (b - d))⁻¹
    let w2 := ((c - a) * (c - b) * (c - d))⁻¹
    let w3 := ((d - a) * (d - b) * (d - c))⁻¹
    (w0 + w1 + w2 + w3 = 0) ∧
    (w0 * a + w1 * b + w2 * c + w3 * d = 0) ∧
    (w0 * a ^ 2 + w1 * b ^ 2 + w2 * c ^ 2 + w3 * d ^ 2 = 0) := by
  have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h2 : a - c ≠ 0 := sub_ne_zero.mpr hac
  have h3 : a - d ≠ 0 := sub_ne_zero.mpr had
  have h4 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h5 : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have h6 : b - d ≠ 0 := sub_ne_zero.mpr hbd
  have h7 : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  have h8 : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have h9 : c - d ≠ 0 := sub_ne_zero.mpr hcd
  have h10 : d - a ≠ 0 := sub_ne_zero.mpr had.symm
  have h11 : d - b ≠ 0 := sub_ne_zero.mpr hbd.symm
  have h12 : d - c ≠ 0 := sub_ne_zero.mpr hcd.symm
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring

private lemma line_relation {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    ∃ c : ℝ² → ℝ,
      (∀ p ∈ T, p ∈ L → c p ≠ 0) ∧
      (∀ p, (p ∉ T ∨ p ∉ L) → c p = 0) ∧
      ∀ Q : MvPolynomial (Fin 2) ℝ, Q.totalDegree ≤ 2 →
        ∑ p ∈ T, c p * MvPolynomial.eval (fun i => p i) Q = 0 := by
  let S_L := T.filter (fun p => p ∈ L)
  have hcard : S_L.card = 4 := card_pts_on_line hL
  let e : Fin 4 ≃ {p // p ∈ S_L} := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let p : Fin 4 → ℝ² := fun i => (e i).1
  have hp_inj : Function.Injective p := fun i j h => e.injective (Subtype.ext h)
  have hp_mem : ∀ i, p i ∈ S_L := fun i => (e i).2
  have hp01 : p 0 ≠ p 1 := fun h => by have := hp_inj h; simp at this
  have hL_eq : line[ℝ, p 0, p 1] = L :=
    line_eq_of_mem_lines4 hL hp01 (Finset.mem_filter.mp (hp_mem 0)).2 (Finset.mem_filter.mp (hp_mem 1)).2
  have hdir : L.direction = Submodule.span ℝ {p 1 -ᵥ p 0} := by
    rw [← hL_eq, direction_affineSpan, vectorSpan_pair_rev]
  have ht_ex : ∀ i : Fin 4, ∃ t : ℝ, p i = t • (p 1 -ᵥ p 0) +ᵥ p 0 := by
    intro i
    have hmem : p i -ᵥ p 0 ∈ L.direction :=
      AffineSubspace.vsub_mem_direction (Finset.mem_filter.mp (hp_mem i)).2
        (Finset.mem_filter.mp (hp_mem 0)).2
    rw [hdir, Submodule.mem_span_singleton] at hmem
    obtain ⟨t, ht⟩ := hmem
    exact ⟨t, by rw [ht, vsub_vadd]⟩
  choose t ht using ht_ex
  have ht_inj : Function.Injective t := by
    intro i j hij
    apply hp_inj
    rw [ht i, ht j, hij]
  let a := t 0; let b := t 1; let c0 := t 2; let d := t 3
  have hab : a ≠ b := fun h => by have := ht_inj h; simp at this
  have hac : a ≠ c0 := fun h => by have := ht_inj h; simp at this
  have had : a ≠ d := fun h => by have := ht_inj h; simp at this
  have hbc : b ≠ c0 := fun h => by have := ht_inj h; simp at this
  have hbd : b ≠ d := fun h => by have := ht_inj h; simp at this
  have hcd : c0 ≠ d := fun h => by have := ht_inj h; simp at this
  let w : Fin 4 → ℝ := fun i => match i with
    | 0 => ((a - b) * (a - c0) * (a - d))⁻¹
    | 1 => ((b - a) * (b - c0) * (b - d))⁻¹
    | 2 => ((c0 - a) * (c0 - b) * (c0 - d))⁻¹
    | 3 => ((d - a) * (d - b) * (d - c0))⁻¹
  have hw_ne : ∀ i : Fin 4, w i ≠ 0 := by
    intro i
    fin_cases i <;> simp only [w, ne_eq, inv_eq_zero, mul_eq_zero, sub_eq_zero]
    · tauto
    · exact fun h => by rcases h with (h | h) | h <;> [exact hab h.symm; exact hbc h; exact hbd h]
    · exact fun h => by rcases h with (h | h) | h <;> [exact hac h.symm; exact hbc h.symm; exact hcd h]
    · exact fun h => by rcases h with (h | h) | h <;> [exact had h.symm; exact hbd h.symm; exact hcd h.symm]
  have hdd := divdiff_poly_zero a b c0 d hab hac had hbc hbd hcd
  have hw0 : ∑ i : Fin 4, w i = 0 := by
    rw [Fin.sum_univ_four]; exact hdd.1
  have hw1 : ∑ i : Fin 4, w i * t i = 0 := by
    rw [Fin.sum_univ_four]; exact hdd.2.1
  have hw2 : ∑ i : Fin 4, w i * (t i) ^ 2 = 0 := by
    rw [Fin.sum_univ_four]; exact hdd.2.2
  let coeff : ℝ² → ℝ := fun q => if hq : q ∈ S_L then w (e.symm ⟨q, hq⟩) else 0
  refine ⟨coeff, ?_, ?_, ?_⟩
  · intro q hqT hqL
    have hqSL : q ∈ S_L := Finset.mem_filter.mpr ⟨hqT, hqL⟩
    simp only [coeff, dif_pos hqSL]
    exact hw_ne _
  · intro q hq
    have hqSL : q ∉ S_L := by
      simp only [S_L, Finset.mem_filter, not_and]; tauto
    simp only [coeff, dif_neg hqSL]
  · intro Q hQdeg
    have hsum_eq : ∑ q ∈ T, coeff q * MvPolynomial.eval (fun i => q i) Q =
        ∑ i : Fin 4, w i * MvPolynomial.eval (fun k => (p i) k) Q := by
      have h1 : ∑ q ∈ T, coeff q * MvPolynomial.eval (fun i => q i) Q =
          ∑ q ∈ S_L, coeff q * MvPolynomial.eval (fun i => q i) Q := by
        symm
        exact Finset.sum_subset (Finset.filter_subset _ T) fun q _ hq => by simp [coeff, hq]
      rw [h1, ← Finset.sum_attach S_L]
      refine Finset.sum_bij (fun (q : {q // q ∈ S_L}) _ => e.symm q)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => e.symm.injective h)
        (fun i _ => ⟨e i, Finset.mem_univ _, by simp⟩) ?_
      intro q _
      simp only [coeff, dif_pos q.2, p, Equiv.apply_symm_apply]
    rw [hsum_eq]
    rw [MvPolynomial.as_sum (p := Q)]
    simp_rw [map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hdeg_d : d 0 + d 1 ≤ 2 := by
      have hle : d.sum (fun _ e => e) ≤ Q.totalDegree := by
        rw [MvPolynomial.totalDegree]
        exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hd
      have hsum2 : d.sum (fun _ e => e) = d 0 + d 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    let v := p 1 -ᵥ p 0
    have heval : ∀ i : Fin 4,
        MvPolynomial.eval (fun k => (p i) k) (MvPolynomial.monomial d (Q.coeff d)) =
        Q.coeff d * ((p 0) 0 + t i * v 0) ^ (d 0) * ((p 0) 1 + t i * v 1) ^ (d 1) := by
      intro i
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two, mul_assoc]
      have hpi : p i = t i • v +ᵥ p 0 := ht i
      have h0 : (p i) 0 = (p 0) 0 + t i * v 0 := by
        rw [hpi]; simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have h1 : (p i) 1 = (p 0) 1 + t i * v 1 := by
        rw [hpi]; simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [h0, h1]
    simp_rw [heval]
    have hlin : ∀ A B C : ℝ, ∑ i : Fin 4, w i * (A + B * t i + C * (t i) ^ 2) = 0 := by
      intro A B C
      calc ∑ i : Fin 4, w i * (A + B * t i + C * (t i) ^ 2)
          = A * (∑ i : Fin 4, w i) + B * (∑ i : Fin 4, w i * t i) + C * (∑ i : Fin 4, w i * (t i) ^ 2) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hw0, hw1, hw2]; ring
    have hcases : (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1) ∨
        (d 0 = 2 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 1) ∨ (d 0 = 0 ∧ d 1 = 2) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      rw [h0, h1]
    · simpa [mul_assoc, mul_comm, mul_left_comm] using hlin (Q.coeff d) 0 0
    · rw [← hlin (Q.coeff d * (p 0) 0) (Q.coeff d * v 0) 0]
      refine Finset.sum_congr rfl fun i _ => by ring
    · rw [← hlin (Q.coeff d * (p 0) 1) (Q.coeff d * v 1) 0]
      refine Finset.sum_congr rfl fun i _ => by ring
    · rw [← hlin (Q.coeff d * (p 0) 0 ^ 2) (2 * Q.coeff d * (p 0) 0 * v 0) (Q.coeff d * v 0 ^ 2)]
      refine Finset.sum_congr rfl fun i _ => by ring
    · rw [← hlin (Q.coeff d * (p 0) 0 * (p 0) 1)
        (Q.coeff d * ((p 0) 0 * v 1 + (p 0) 1 * v 0)) (Q.coeff d * v 0 * v 1)]
      refine Finset.sum_congr rfl fun i _ => by ring
    · rw [← hlin (Q.coeff d * (p 0) 1 ^ 2) (2 * Q.coeff d * (p 0) 1 * v 1) (Q.coeff d * v 1 ^ 2)]
      refine Finset.sum_congr rfl fun i _ => by ring


private lemma subtype_filter_card {α : Type*} [DecidableEq α] (S : Finset α) (P : α → Prop)
    [DecidablePred P] :
    ((univ : Finset S).filter (fun x => P x.1)).card = (S.filter P).card := by
  rw [←Finset.attach_eq_univ,Finset.filter_attach,Finset.card_map,Finset.card_attach]

set_option maxHeartbeats 900000 in
theorem solution_aux : OMA.R_Erdos101_erdos_101_R20.H1 := by
  intro δ hδ
  let η := δ/2
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η,hη,?_⟩
  intro S hS _ hdense
  obtain ⟨T,hTS,hT_size,hT_deg⟩ := core_extract δ hδ S hS hdense
  have hSpos : (0:ℝ) < S.card := by exact_mod_cast (show 0<S.card by omega)
  have hTpos : (0:ℝ) < T.card := (mul_pos hη hSpos).trans_le hT_size
  let Ls := lines4Finset T
  have lines (L : Ls) : L.1 ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
    mem_lines4Finset.mp L.2
  have hdeg (p : T) : η*(T.card:ℝ) ≤ (Ls.filter (fun L => p.1 ∈ L)).card :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hTS) hη.le).trans (hT_deg p.1 p.2)
  refine ⟨T,hTS,hT_size,?_,?_⟩
  · intro p hp
    refine ⟨Ls.filter (fun L => p ∈ L),hdeg ⟨p,hp⟩,?_⟩
    intro L hL
    exact ⟨(Finset.mem_filter.mp hL).2,lines ⟨L,(Finset.mem_filter.mp hL).1⟩⟩
  intro m F hF hlarge
  have rel (L : Ls) := line_relation (lines L)
  choose c cnonzero czero annihilate using rel
  let A : Matrix Ls T ℝ := fun L p => c L p.1
  have support (L : Ls) (p : T) : A L p ≠ 0 ↔ p.1 ∈ L.1 := by
    constructor
    · intro nz
      by_contra h
      exact nz (czero L p.1 (Or.inr h))
    · exact cnonzero L p.1 p.2
  have rs (L : Ls) : ((univ : Finset T).filter (fun p => A L p ≠ 0)).card = 4 := by
    simp only [support]
    rw [subtype_filter_card T (fun p : ℝ² => p ∈ L.1)]
    exact card_pts_on_line (lines L)
  have rowHas (L : Ls) : ∃ p, A L p ≠ 0 := by
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (by rw [rs]; decide :
      0 < ((univ : Finset T).filter (fun p => A L p ≠ 0)).card)
    exact ⟨p,(Finset.mem_filter.mp hp).2⟩
  have cols (p : T) : η*(T.card:ℝ) ≤ ((univ : Finset Ls).filter (fun L => A L p ≠ 0)).card := by
    simp only [support]
    rw [subtype_filter_card Ls (fun L : AffineSubspace ℝ ℝ² => p.1 ∈ L)]
    exact hdeg p
  have overlap (p q : T) (pq : p≠q) :
      ((univ : Finset Ls).filter (fun L => A L p*A L q≠0)).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro L M lm mm
    have l := (Finset.mem_filter.mp lm).2
    have r := (Finset.mem_filter.mp mm).2
    have l' := mul_ne_zero_iff.mp l
    have r' := mul_ne_zero_iff.mp r
    have pq' : p.1≠q.1 := fun e => pq (Subtype.ext e)
    exact Subtype.ext ((line_eq_of_mem_lines4 (lines L) pq' ((support L p).mp l'.1)
      ((support L q).mp l'.2)).symm.trans
        (line_eq_of_mem_lines4 (lines M) pq' ((support M p).mp r'.1) ((support M q).mp r'.2)))
  have rankBound := OMA101DirectScaling.real_design_rank A 4 1 (by decide)
    (η*(T.card:ℝ)) (mul_pos hη hTpos) rowHas (fun L => (rs L).le) cols overlap
  simp only [Fintype.card_coe,Nat.cast_ofNat,Nat.cast_one,one_mul] at rankBound
  norm_num at rankBound
  let K := LinearMap.ker A.mulVecLin
  have vanishes (j : Fin m) : (fun p : T => F j p.1) ∈ K := by
    change A.mulVecLin _ = 0
    ext L
    change (∑ p : T, c L p.1*F j p.1) = 0
    obtain ⟨Q,hQ,qeq⟩ := hF j L.1 (lines L)
    calc
      _ = ∑ p : T, c L p.1*MvPolynomial.eval (fun i => p.1 i) Q := by
        apply sum_congr rfl
        intro p _
        by_cases pl : p.1 ∈ L.1
        · rw [qeq p.1 p.2 pl]
        · rw [czero L p.1 (Or.inr pl),zero_mul,zero_mul]
      _ = ∑ p ∈ T, c L p*MvPolynomial.eval (fun i => p i) Q := by
        simpa only [Finset.attach_eq_univ] using
          (T.sum_attach (fun p => c L p*MvPolynomial.eval (fun i => p i) Q))
      _ = 0 := annihilate L Q hQ
  by_contra no
  have indep : LinearIndependent ℝ (fun j : Fin m => fun p : T => F j p.1) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    by_contra hn
    apply no
    refine ⟨a,fun h0 => hn (fun j => congr_fun h0 j),?_⟩
    intro p hp
    simpa using congr_fun ha ⟨p,hp⟩
  let V : Submodule ℝ (T → ℝ) := Submodule.span ℝ (Set.range (fun j : Fin m => fun p : T => F j p.1))
  have sub : V ≤ K := Submodule.span_le.mpr (Set.range_subset_iff.mpr vanishes)
  have dV : Module.finrank ℝ V = m := by rw [finrank_span_eq_card indep,Fintype.card_fin]
  have dm : m ≤ Module.finrank ℝ K := dV.symm ▸ Submodule.finrank_mono sub
  have rankSumNat : A.rank + Module.finrank ℝ K = T.card := by
    rw [Matrix.rank,show K = LinearMap.ker A.mulVecLin by rfl,LinearMap.finrank_range_add_finrank_ker,
      Module.finrank_pi,Fintype.card_coe]
  have rankSum : (A.rank:ℝ)+(Module.finrank ℝ K:ℝ) = T.card := by exact_mod_cast rankSumNat
  have rankLe : (A.rank:ℝ) ≤ T.card :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans_eq rankSum
  have dprod : (Module.finrank ℝ K:ℝ)*(η*(T.card:ℝ)) ≤ 3*(T.card:ℝ) := calc
    _ = (T.card:ℝ)*(η*(T.card:ℝ)) - (A.rank:ℝ)*(η*(T.card:ℝ)) := by rw [←rankSum]; ring
    _ ≤ 3*(A.rank:ℝ) := by nlinarith only [rankBound]
    _ ≤ _ := mul_le_mul_of_nonneg_left rankLe (by norm_num)
  have ηK : (Module.finrank ℝ K:ℝ)*η ≤ 3 := by
    apply (mul_le_mul_iff_right₀ hTpos).mp
    calc
      _ = (Module.finrank ℝ K:ℝ)*(η*(T.card:ℝ)) := by ring
      _ ≤ 3*(T.card:ℝ) := dprod
      _ = _ := mul_comm ..
  have ηm : (m:ℝ)*η ≤ 3 := (mul_le_mul_of_nonneg_right (by exact_mod_cast dm) hη.le).trans ηK
  exact (not_le_of_gt hlarge) ((le_div_iff₀ hη).mpr ηm)

end OMA.P_Erdos101_erdos_101_R20_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20.H1 :=
  OMA.P_Erdos101_erdos_101_R20_H1.solution_aux
