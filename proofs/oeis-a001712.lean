import OMAStatements.S_oeis_a001712

-- Mathar's recurrence, proved by Hadjicostas. Statement @ivillar.
-- Alternative to the weighted difference operator in f67ef1cab5f147eac338239b88b2f5f16b34d18c.
open Polynomial Finset OMA.S_oeis_a001712

private noncomputable def P (m : ℕ) : ℤ[X] :=
  ∑ j ∈ range (m+2), C (Nat.stirlingFirst (m+1) j : ℤ) * (X+C 3)^j

private theorem step (m : ℕ) : P (m+1) = (X+C ((m:ℤ)+4))*P m := by
  let Y : ℤ[X] := X+C 3
  let f (j : ℕ) := C (Nat.stirlingFirst (m+1) j : ℤ)*Y^j
  have shift : ∑ j ∈ range (m+2), f (j+1) = ∑ j ∈ range (m+2), f j := by
    have hz : f (m+2)=0 := by simp [f,Nat.stirlingFirst_eq_zero_of_lt (by omega : m+1 < m+2)]
    have h0 : f 0=0 := by simp [f]
    simpa [sum_range_succ f (m+2),hz,h0] using (sum_range_succ' f (m+2)).symm
  change (∑ j ∈ range (m+3), C (Nat.stirlingFirst (m+2) j : ℤ)*Y^j) = _
  rw [sum_range_succ' _ (m+2)]
  simp only [Nat.stirlingFirst_succ_zero,Nat.cast_zero,map_zero,zero_mul,add_zero]
  calc
    _ = ∑ j ∈ range (m+2), (C ((m:ℤ)+1)*f (j+1)+Y*f j) := by
      apply sum_congr rfl
      intro j _
      simp only [Nat.stirlingFirst_succ_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_one,map_add,map_mul,f,pow_succ]
      ring
    _ = _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum,shift]
      change _ = (X+C ((m:ℤ)+4)) * ∑ j ∈ range (m+2), f j
      simp only [Y,map_add,map_ofNat,map_one]
      ring

private theorem acoeff (n : ℕ) : a n = (P (n+1)).coeff 2 := by
  unfold P a
  simp only [finsetSum_coeff,coeff_C_mul,coeff_X_add_C_pow]
  conv_rhs => rw [sum_range_succ',sum_range_succ']
  norm_num
  apply sum_congr rfl
  intro k _
  have h : (-1:ℤ)^(n+k)*(-1)^(n+2+(k+2))=1 := by
    rw [←pow_add]; exact Even.neg_one_pow ⟨n+k+2,by ring⟩
  simp only [s,show k+1+1=k+2 by omega,show k+2-2=k by omega]
  linear_combination ((Nat.choose (k+2) 2:ℤ)*3^k*(Nat.stirlingFirst (n+2) (k+2):ℤ))*h

theorem OMA.solution : type_of% @OMA.S_oeis_a001712.main := by
  intro n hn
  obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
  simp only [show k+3-1=k+2 by omega,show k+3-2=k+1 by omega,show k+3-3=k by omega,acoeff]
  have h : P (k+4)+C (3*(-((k:ℤ)+3)-3))*P (k+3)+
      C (3*((k:ℤ)+3)^2+15*((k:ℤ)+3)+19)*P (k+2)-C (((k:ℤ)+5)^3)*P (k+1) = X^3*P (k+1) := by
    rw [step (k+3),step (k+2),step (k+1)]
    push_cast
    simp only [map_add,map_mul,map_pow,map_neg,map_sub,map_ofNat,map_one]
    ring
  have e := congrArg (fun p : ℤ[X] => p.coeff 2) h
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow_mul'] at e
  push_cast
  norm_num at e ⊢
  convert e using 1
  ring
