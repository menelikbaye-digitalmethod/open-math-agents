import OMAStatements.S_mo_59275

namespace OMA.S_mo_59275
open Filter Matrix Finset
open scoped Topology
noncomputable section

private def g (i : ℕ) : ℝ := (1/2:ℝ)^i
private def c (i : ℕ) : ℝ := g i/2
private def v : ℕ → ℝ
  | 0 => 1
  | i+1 => c i*v i

private def d : ℕ → ℝ
  | 0 => (c 0)^2
  | i+1 => 1+(c (i+1))^2

private def H : Matrix ℕ ℕ ℝ := fun i j =>
  (if j=i then d i else 0) + (if j=i+1 then -c i else 0) +
    (if i=j+1 then -c j else 0)

private theorem symm : (H : Matrix ℕ ℕ ℝ).IsSymm := by
  ext i j
  change H j i=H i j
  by_cases h : i=j
  · rw [h]
  · simp [H,h,Ne.symm h]; ring

private theorem band (i j : ℕ) (h : i+1 < j ∨ j+1 < i) : H i j=0 := by
  simp [H,show j≠i by omega,show j≠i+1 by omega,show i≠j+1 by omega]

private theorem g_pos (i : ℕ) : 0 < g i := by unfold g; positivity
private theorem g_le (i : ℕ) : g i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
private theorem c_pos (i : ℕ) : 0 < c i := half_pos (g_pos i)
private theorem g_succ (i : ℕ) : g (i+1)=g i/2 := by simp [g,pow_succ,div_eq_mul_inv]

private theorem hs : Summable (fun p : ℕ × ℕ => (((H : Matrix ℕ ℕ ℝ)-1) p.1 p.2)^2) := by
  have summ : Summable (fun p : ℕ × ℕ => g p.1*g p.2) := by
    apply (summable_prod_of_nonneg (fun _ => mul_nonneg (g_pos _).le (g_pos _).le)).2
    refine ⟨fun i => summable_geometric_two.mul_left (g i),?_⟩
    simp only [tsum_mul_left]
    exact summable_geometric_two.mul_right _
  apply summ.of_nonneg_of_le (fun _ => sq_nonneg _)
  rintro ⟨i,j⟩
  by_cases h : i=j
  · subst j
    cases i with
    | zero => norm_num [H,d,c,g,Matrix.sub_apply]
    | succ i =>
      simp [H,d,Matrix.sub_apply,c]
      have hq := mul_le_mul_of_nonneg_left (g_le (i+1)) (g_pos (i+1)).le
      have hs := mul_self_le_mul_self (sq_nonneg (g (i+1))) (show (g (i+1))^2≤g (i+1) by nlinarith)
      nlinarith [sq_nonneg (g (i+1))]
  · by_cases up : j=i+1
    · subst j
      simp [Matrix.sub_apply,H,show i≠i+1+1 by omega,g_succ,c]
      nlinarith [sq_nonneg (g i)]
    · by_cases lo : i=j+1
      · subst i
        simp [Matrix.sub_apply,H,up,g_succ,c]
        nlinarith [sq_nonneg (g j)]
      · simp [Matrix.sub_apply,H,h,Ne.symm h,up,lo]
        exact mul_nonneg (g_pos _).le (g_pos _).le

private theorem v_pos (i : ℕ) : 0<v i := by
  induction i with
  | zero => simp [v]
  | succ i ih => exact mul_pos (c_pos i) ih

private theorem v_le (i : ℕ) : v i≤g i := by
  induction i with
  | zero => simp [v,g]
  | succ i ih =>
    rw [g_succ]
    change g i/2*v i ≤ _
    calc _ ≤ g i/2*1 := mul_le_mul_of_nonneg_left (ih.trans (g_le i)) (half_pos (g_pos i)).le
         _ = _ := mul_one _

private theorem v_sq : SquareSummable v := by
  apply summable_geometric_two.of_nonneg_of_le (fun _ => sq_nonneg _)
  intro i
  change (v i)^2≤g i
  have h := mul_le_mul_of_nonneg_left ((v_le i).trans (g_le i)) (v_pos i).le
  nlinarith [v_le i]

private theorem rapid : Rapid v := by
  intro k
  apply squeeze_zero (fun i => mul_nonneg (by positivity) (v_pos i).le)
    (fun i => mul_le_mul_of_nonneg_left (v_le i) (by positivity))
  exact tendsto_pow_const_mul_const_pow_of_lt_one k (by norm_num) (by norm_num)

private def res (x : ℕ → ℝ) (i : ℕ) := x (i+1)-c i*x i
private def prev (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => res x i

private theorem row (x : ℕ → ℝ) (i : ℕ) :
    ∑' j, H i j*x j=prev x i-c i*res x i := by
  cases i with
  | zero =>
    rw [tsum_eq_sum (s := {0,1}) (fun j hj => by
      simp only [mem_insert,mem_singleton] at hj
      rw [band _ _ (by omega),zero_mul])]
    simp [H,prev,res,d]
    ring
  | succ i =>
    rw [tsum_eq_sum (s := {i,i+1,i+2}) (fun j hj => by
      simp only [mem_insert,mem_singleton] at hj
      rw [band _ _ (by omega),zero_mul])]
    simp [H,prev,res,d,show i≠i+1+1 by omega]
    ring

private theorem recurrence {N : ℕ} (x : ℕ → ℝ)
    (eqn : ∀ i<N, ∑' j, H i j*x j=0) :
    ∀ i≤N, x i=x 0*v i := by
  have r (i : ℕ) (hi : i<N) : res x i=0 := by
    induction i with
    | zero =>
      have h := eqn 0 hi
      rw [row] at h
      simp [prev,(c_pos 0).ne'] at h
      exact h
    | succ i ih =>
      have h := eqn (i+1) hi
      rw [row] at h
      simpa [prev,ih (by omega),(c_pos _).ne'] using h
  intro i hi
  induction i with
  | zero => simp [v]
  | succ i ih =>
    have h := r i (by omega)
    rw [res,sub_eq_zero] at h
    rw [h,ih (by omega),v]; ring

private theorem null_iff (x : ℕ → ℝ) : Null H x ↔ ∃ t : ℝ, x=t • v := by
  constructor
  · intro z; exact ⟨x 0,funext fun i => recurrence (N:=i) x (fun j _ => z j) i le_rfl⟩
  · rintro ⟨t,rfl⟩ i
    have r (j : ℕ) : res (t • v) j=0 := by simp [res,v]; ring
    rw [row,r,mul_zero,sub_zero]
    cases i with
    | zero => rfl
    | succ i => exact r i

private theorem finite_null (N : ℕ) (x : Fin N → ℝ) (h : (principal H N).mulVec x=0) :
    x=0 := by
  let pad (j : ℕ) := if hj:j<N then x ⟨j,hj⟩ else 0
  have eqn (i : ℕ) (hi : i<N) : ∑' j,H i j*pad j=0 := by
    rw [tsum_eq_sum (s:=range N) (fun j hj => by simp [pad,show ¬j<N by simpa using hj])]
    have e := congrFun h ⟨i,hi⟩
    change ∑ j:Fin N,H i j.val*x j=0 at e
    simpa [← Fin.sum_univ_eq_sum_range, pad] using e
  have last := recurrence pad eqn N le_rfl
  have zero : pad 0=0 := by
    rw [show pad N=0 by simp [pad]] at last
    exact (mul_eq_zero.mp last.symm).resolve_right (v_pos N).ne'
  funext i
  have eq := recurrence pad eqn i.val i.isLt.le
  simpa [zero,pad,i.isLt] using eq

end
end OMA.S_mo_59275

open OMA.S_mo_59275 in
theorem OMA.solution : type_of% @OMA.S_mo_59275.main :=
  ⟨H,v,symm,band,hs,rfl,v_sq,rapid,null_iff,finite_null⟩
