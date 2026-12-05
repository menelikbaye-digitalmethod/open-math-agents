import OMAStatements.S_mo_446494

/-!
# Normalization and a finite set of evaluation points

A putative slope P prime to 3 can be normalized by X ↦ (X+4−Q)/P.
For an integer-valued polynomial f of degree at most d, multiplying
f(z/P) by P^(d*d) gives an integer for every integer z. This introduces
no factor of 3. Hence the normalized obstruction has the single target
X+4 and can be posed using only consecutive values up to 3d.
-/

-- Credit: @Katsurado
namespace OMA.R_mo_446494_R3

open Polynomial

/-- A uniform power clears the denominators caused by dividing the input. -/
def H1 : Prop := ∀ (d : ℕ) (p : ℤ), p ≠ 0 → ∀ f : ℚ[X], f.natDegree ≤ d →
  (∀ z : ℤ, ∃ a : ℤ, f.eval (z : ℚ) = (a : ℚ)) →
  ∀ z : ℤ, ∃ a : ℤ, (p : ℚ)^(d*d) * f.eval ((z : ℚ)/(p : ℚ)) = (a : ℚ)

/-- Each candidate is specified by d+1 rational samples. A common multiplier
prime to 3 makes these samples integral. Some one of the 3d+1 cube sums
must miss the prescribed value. -/
def H2 : Prop := ∀ d : ℕ, 0 < d → ∀ f : Fin 4 → ℚ[X],
  (∀ i, (f i).natDegree ≤ d) →
  (∃ c : ℤ, ¬ (3 : ℤ) ∣ c ∧ ∀ i, ∀ j : ℕ, j ≤ d →
    ∃ a : ℤ, (c : ℚ) * (f i).eval (j : ℚ) = (a : ℚ)) →
  ∃ j : ℕ, j ≤ 3*d ∧ (∑ i, ((f i).eval (j : ℚ))^3) ≠ (j : ℚ)+4

theorem clear_dilation : H1 := by
  intro d
  induction d with
  | zero =>
    intro p _ f hd hf z
    obtain ⟨a,ha⟩ := hf 0
    refine ⟨a,?_⟩
    have hc := eq_C_of_natDegree_le_zero hd
    rw [hc] at ha ⊢
    simpa using ha
  | succ d ih =>
    intro p hp f hd hf z
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp
    let g := f.comp (C (p : ℚ)*X) - C ((p : ℚ)^(d+1))*f
    have gd : g.natDegree ≤ d := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      simp only [g,coeff_sub,comp_C_mul_X_coeff,coeff_C_mul]
      by_cases he : k = d+1
      · rw [he]; ring
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k)]
        ring
    have gv (n : ℤ) : ∃ a : ℤ, g.eval (n : ℚ) = (a : ℚ) := by
      obtain ⟨a,ha⟩ := hf (p*n)
      obtain ⟨b,hb⟩ := hf n
      refine ⟨a-p^(d+1)*b,?_⟩
      push_cast at ha ⊢
      simpa only [g,eval_sub,eval_comp,eval_mul,eval_C,eval_X,ha,hb]
    obtain ⟨b,hb⟩ := ih p hp g gd gv z
    obtain ⟨a,ha⟩ := hf z
    have hcancel : (p : ℚ)*((z : ℚ)/p) = z := by field_simp
    have hg : g.eval ((z : ℚ)/p) = (a : ℚ)-(p : ℚ)^(d+1)*f.eval ((z : ℚ)/p) := by
      simp only [g,eval_sub,eval_comp,eval_mul,eval_C,eval_X,hcancel,ha]
    rw [hg] at hb
    refine ⟨p^d*(p^(d*d)*a-b),?_⟩
    push_cast
    have exp_eq : (d+1)*(d+1) = d + (d*d+(d+1)) := by ring
    rw [exp_eq,pow_add,pow_add]
    linear_combination -((p : ℚ)^d)*hb

theorem main : H1 → H2 → type_of% @OMA.S_mo_446494.main := by
  intro clear obstruction α P Q hval hid
  by_contra hP
  have hP0 : P ≠ 0 := by rintro rfl; exact hP (dvd_zero _)
  have hpq : (P : ℚ) ≠ 0 := by exact_mod_cast hP0
  let d := 1 + ∑ i : Fin 4, (α i).natDegree
  have hd : 0 < d := by dsimp [d]; omega
  have degs (i : Fin 4) : (α i).natDegree ≤ d := by
    have hb : (α i).natDegree ≤ ∑ j : Fin 4, (α j).natDegree :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (α j).natDegree) (Finset.mem_univ i)
    dsimp [d]; omega
  let L : ℚ[X] := C ((P : ℚ)⁻¹) * (X + C (4-(Q : ℚ)))
  let β := fun i : Fin 4 => (α i).comp L
  have hL : L.natDegree ≤ 1 := by dsimp [L]; compute_degree
  have db (i : Fin 4) : (β i).natDegree ≤ d := by
    apply (natDegree_comp_le (p := α i) (q := L)).trans
    simpa using Nat.mul_le_mul (degs i) hL
  have ev (j : ℕ) : L.eval (j : ℚ) = ((j : ℚ)+4-Q)/P := by
    simp only [L,eval_mul,eval_C,eval_add,eval_X,div_eq_mul_inv]; ring
  have unit : ¬ (3 : ℤ) ∣ P^(d*d) := by
    intro hp
    exact hP (Int.prime_three.dvd_of_dvd_pow hp)
  obtain ⟨j,_,hj⟩ := obstruction d hd β db ⟨P^(d*d),unit,by
    intro i j _
    obtain ⟨a,ha⟩ := clear d P hP0 (α i) (degs i) (hval i) ((j : ℤ)+4-Q)
    refine ⟨a,?_⟩
    simpa only [β,eval_comp,ev,Int.cast_pow,Int.cast_sub,Int.cast_add,
      Int.cast_ofNat,Int.cast_natCast] using ha⟩
  apply hj
  have h := congrArg (fun f : ℚ[X] => f.eval (L.eval (j : ℚ))) hid
  simp only [eval_finsetSum,eval_pow,eval_add,eval_mul,eval_C,eval_X] at h
  change (∑ i : Fin 4, (((α i).comp L).eval (j : ℚ))^3) = _
  simp only [eval_comp]
  rw [h,ev]
  field_simp
  <;> ring

end OMA.R_mo_446494_R3
