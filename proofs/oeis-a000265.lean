import OMAStatements.S_oeis_a000265

-- Barry/Fried identity; statement @iskan-ai, first proof @marcelopierry.
-- Factorization and matrix inversion steps follow incumbent 5127a5d53864594c548359ff7b89cd8b7efa2409.
open OMA.S_oeis_a000265 Finset

private theorem evenA (m : ℕ) (hm : m≠0) : a (2*m)=a m := by
  unfold a
  have h : (2*m).factorization 2=m.factorization 2+1 := by
    rw [Nat.factorization_mul (by decide) hm,Finsupp.add_apply,Nat.Prime.factorization_self Nat.prime_two]
    omega
  rw [h,pow_succ',Nat.mul_div_mul_left _ _ (by decide)]

private theorem oddA (m : ℕ) : a (2*m+1)=2*m+1 := by
  simp [a,Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2∣2*m+1)]

private def F (n : ℕ) : ℕ := ∑ j ∈ range n, a (j+1)

private theorem fs (n : ℕ) : F (n+1)=F n+a (n+1) := sum_range_succ _ _

private theorem pairs (m : ℕ) : F (2*m)=F m+m^2 := by
  induction m with
  | zero => simp [F]
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,fs,fs,ih,oddA,
      show 2*m+1+1=2*(m+1) by omega,evenA _ (by omega),fs m]
    ring

private theorem pref (n : ℕ) : F n=F (n/2)+((n+1)/2)^2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · conv_lhs => rw [show n=2*(n/2) by omega,pairs]
    rw [show (n+1)/2=n/2 by omega]
  · conv_lhs => rw [show n=2*(n/2)+1 by omega,fs,pairs,oddA]
    rw [show (n+1)/2=n/2+1 by omega]
    ring

private theorem interval (i : ℕ) : ∑ j ∈ Icc ((i+1)/2) i, a (j+1)=((i+2)/2)^2 := by
  have e := sum_range_add_sum_Ico (fun j => a (j+1)) (show (i+1)/2 ≤ i+1 by omega)
  change F ((i+1)/2)+(∑ j ∈ Ico ((i+1)/2) (i+1),a (j+1))=F (i+1) at e
  rw [pref (i+1)] at e
  have s : Icc ((i+1)/2) i=Ico ((i+1)/2) (i+1) := by ext j; simp
  rw [s]
  exact Nat.add_left_cancel e

private theorem detNZ (N : ℕ) : (t N).det≠0 := by
  have h : (t N).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hl : (i:ℕ) < j := OrderDual.toDual_lt_toDual.mp hij
    rw [t,if_neg (show ¬ ((j:ℕ) ≤ i ∧ (i:ℕ) ≤ 2*j) by omega)]
  rw [Matrix.det_of_isLowerTriangular _ h,prod_ne_zero_iff]
  intro i _
  simp [t,show (i:ℕ) ≤ 2*i by omega]
  positivity

private theorem vec (N : ℕ) : (t N).mulVec (fun j => (a (j.val+1):ℚ)) =
    fun i => (((i.val+2)/2:ℕ):ℚ) := by
  ext i
  rw [Matrix.mulVec,dotProduct,sum_fin_eq_sum_range]
  have hsum : ∑ j ∈ range N, (if h : j < N then t N i ⟨j,h⟩*(a (j+1):ℚ) else 0) =
      ∑ j ∈ range N, (if j ≤ i.val ∧ i.val ≤ 2*j then (1/(((i.val+2)/2:ℕ):ℚ))*(a (j+1):ℚ) else 0) := by
    apply sum_congr rfl
    intro j hj
    simp only [mem_range.mp hj,dif_pos,t]
    split_ifs <;> simp
  rw [hsum,←sum_filter]
  have h : (range N).filter (fun j => j ≤ i.val ∧ i.val ≤ 2*j)=Icc ((i.val+1)/2) i.val := by
    ext j
    simp only [mem_filter,mem_range,mem_Icc]
    have := i.isLt
    omega
  rw [h,←mul_sum]
  have hc : ∑ j ∈ Icc ((i.val+1)/2) i.val, (a (j+1):ℚ)=((((i.val+2)/2:ℕ):ℚ))^2 := by
    exact_mod_cast interval i.val
  rw [hc]
  have hn : ((((i.val+2)/2:ℕ):ℚ))≠0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

theorem OMA.solution : type_of% @OMA.S_oeis_a000265.main := by
  intro n
  have h := congrArg ((t (n+1))⁻¹.mulVec) (vec (n+1))
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (detNZ _)),Matrix.one_mulVec] at h
  have e := congrFun h (⟨n,by omega⟩ : Fin (n+1))
  rw [Matrix.mulVec,dotProduct,sum_fin_eq_sum_range] at e
  refine e.trans (sum_congr rfl fun k hk => ?_)
  have hk' := mem_range.mp hk
  simp [A127793,hk',show k ≤ n by omega]
