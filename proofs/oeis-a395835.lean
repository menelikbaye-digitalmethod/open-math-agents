import OMAStatements.S_oeis_a395835

/- Problem: Paul D. Hanna, OEIS A395835. Lean statement: max-otc, PR 56413. -/
open PowerSeries Finset
namespace NegCoeff
private abbrev R := PowerSeries ℤ
private abbrev NN (a : R) := ∀ i, 0 ≤ coeff i a
private abbrev LE (a b : R) := ∀ i, coeff i a ≤ coeff i b
private theorem n1 : NN 1 := by intro i; simp [coeff_one]; split <;> simp
private theorem nx : NN X := by intro i; simp [coeff_X]; split <;> simp
private theorem nm {a b : R} (h : NN a) (g : NN b) : NN (a*b) := by
  intro i; rw [coeff_mul]; exact sum_nonneg fun p _ => mul_nonneg (h _) (g _)
private theorem np {a : R} (h : NN a) (j : ℕ) : NN (a^j) := by
  induction j with | zero => simpa using n1 | succ j ih => simpa [pow_succ] using nm ih h
private theorem lm {a b c : R} (h : LE a b) (g : NN c) : LE (a*c) (b*c) := by
  intro i; simp only [coeff_mul]; exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (h _) (g _)
private theorem euler (a : R) (i : ℕ) : coeff i (X * derivative ℤ a) = i * coeff i a := by
  cases i with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ i => rw [← pow_one (X : R), coeff_X_pow_mul, coeff_derivative]; push_cast; ring
private theorem neul {a : R} (h : NN a) : NN (X * derivative ℤ a) := by
  intro i; rw [euler]; exact mul_nonneg (by positivity) (h _)
private theorem dT {F T : R} (k : ℕ) (ht : T = X * F^2) (hf : F = 1+T-T^(k+2)) :
  (1 - T + (2*(k:R)+3)*T^(k+2)) * (X * derivative ℤ T) = T*F := by
  have h1 := congrArg (derivative ℤ) ht
  have h2 := congrArg (derivative ℤ) hf
  simp only [Derivation.leibniz, smul_eq_mul, derivative_X, derivative_pow, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, mul_one] at h1
  simp only [map_sub, map_add, derivative_one, zero_add, derivative_pow, Nat.cast_add, Nat.cast_ofNat] at h2
  have hh : F * (X * derivative ℤ T) = T*F + 2*T*(X * derivative ℤ F) := by
    rw [h1, ht]; ring
  rw [h2] at hh
  simp only [show k+2-1=k+1 by omega, pow_succ] at hh ⊢
  linear_combination hh - (X*derivative ℤ T)*hf

private def B (S a : R) := ∃ c : ℕ, LE (a*S) (c • S)
private theorem b1 (S : R) : B S 1 := ⟨1, by simp [LE]⟩
private theorem ba {S a b : R} (ha : B S a) (hb : B S b) : B S (a+b) := by
  obtain ⟨c,h⟩ := ha; obtain ⟨d,g⟩ := hb
  refine ⟨c+d, fun i => ?_⟩; rw [add_mul,add_smul,map_add,map_add]; exact add_le_add (h i) (g i)
private theorem bm {S a b : R} (ha : B S a) (hb : B S b) (na : NN a) : B S (a*b) := by
  obtain ⟨c,h⟩ := ha; obtain ⟨d,g⟩ := hb
  refine ⟨d*c, fun i => ?_⟩
  have hh := lm g na i
  rw [mul_comm (b*S), ← mul_assoc, smul_mul_assoc, mul_comm S a, map_nsmul] at hh
  rw [mul_smul,map_nsmul]; exact hh.trans (nsmul_le_nsmul_right (h i) d)
private theorem bp {S a : R} (ha : B S a) (na : NN a) (j : ℕ) : B S (a^j) := by
  induction j with | zero => simpa using b1 S | succ j ih => simpa [pow_succ'] using bm ha ih na
private theorem bsum {S : R} (a : ℕ → R) (ha : ∀ j, B S (a j)) (m : ℕ) : B S (∑ j ∈ range m, a j) := by
  induction m with | zero => exact ⟨0, by simp [LE]⟩ | succ m ih => simpa [sum_range_succ] using ba ih (ha m)
private theorem derivBound {F T S : R} (k : ℕ) (nT : NN T)
    (ht : T = X*F^2) (hf : F = 1+T-T^(k+2)) (hs : S = ∑ j ∈ range (k+2), T^j)
    (nS : NN S) (hS : LE 1 S) (bT : B S T) (bF : B S F) : ∃ c : ℕ, LE (X*derivative ℤ S) (c • S) := by
  let D : R := 1-T+(2*(k:R)+3)*T^(k+2)
  have hD : LE 1 (D*S) := by
    have hg : (1-T)*S = 1-T^(k+2) := by rw [mul_comm,hs,geom_sum_mul_neg]
    have hn := lm hS (np nT (k+2))
    have hnn := nm nS (np nT (k+2))
    intro i
    change coeff i 1 ≤ coeff i (((1-T)+(2*(k:R)+3)*T^(k+2))*S)
    rw [add_mul,hg,map_add,map_sub]
    have he : (2*(k:R)+3)*T^(k+2)*S = (2*k+3) • (S*T^(k+2)) := by simp [nsmul_eq_mul]; ring
    rw [he,map_nsmul]; have hh := hn i; simp only [one_mul] at hh
    have := hnn i; simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) k) (hnn i)]
  have dt := dT k ht hf
  have each (j : ℕ) : ∃ c : ℕ, LE (X*derivative ℤ (T^j)) (c • S) := by
    cases j with
    | zero => exact ⟨0, by simp [LE]⟩
    | succ j =>
      have eqn : (D*S)*(X*derivative ℤ (T^(j+1))) = (j+1) • ((T^(j+1)*F)*S) := by
        rw [derivative_pow]; simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, nsmul_eq_mul,pow_succ]
        dsimp [D]; linear_combination (j+1:R)*T^j*S*dt
      obtain ⟨c,h⟩ := bm (bp bT nT (j+1)) bF (np nT _)
      refine ⟨(j+1)*c, fun i => ?_⟩
      have hh := lm hD (neul (np nT (j+1))) i
      rw [one_mul,eqn,map_nsmul] at hh; rw [mul_smul,map_nsmul]; exact hh.trans (nsmul_le_nsmul_right (h i) _)
  have aux (m : ℕ) : ∃ c : ℕ, LE (X*derivative ℤ (∑ j ∈ range m,T^j)) (c • S) := by
    induction m with
    | zero => exact ⟨0, by simp [LE]⟩
    | succ m ih =>
      obtain ⟨c,h⟩ := ih; obtain ⟨d,g⟩ := each m
      refine ⟨c+d,fun i => ?_⟩; rw [sum_range_succ,map_add,mul_add,map_add,add_smul,map_add]; exact add_le_add (h i) (g i)
  simpa only [← hs] using aux (k+2)

private theorem whole (n : ℕ) (hn : 2 ≤ n) (F : R)
    (eqn : F = 1 + X * F^2 - X^n * F^(2*n)) : ∃ i, coeff i F < 0 := by
  by_contra! nF
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  let T : R := X*F^2
  have ht : T = X*F^2 := rfl
  have hf : F = 1+T-T^(k+2) := by simpa only [T,mul_pow,← pow_mul,Nat.add_comm 2 k] using eqn
  have nT := nm nx (np nF 2)
  change NN T at nT
  let S : R := ∑ j ∈ range (k+2), T^j
  have incl (j : ℕ) (hj : j < k+2) : LE (T^j) S := by
    intro i; dsimp [S]; rw [map_sum]; exact single_le_sum (fun l _ => np nT l i) (mem_range.mpr hj)
  have hS : LE 1 S := by simpa using incl 0 (by omega)
  have tS : LE T S := by simpa using incl 1 (by omega)
  have nS : NN S := fun i => (n1 i).trans (hS i)
  have f0 := congrArg constantCoeff hf
  have t0 : constantCoeff T = 0 := by simp [T]
  simp [t0,pow_succ] at f0
  have hF : LE 1 F := by
    intro i; cases i with
    | zero => simp [coeff_zero_eq_constantCoeff,f0]
    | succ i => simpa [coeff_one] using nF (i+1)
  have tn : LE (T^(k+2)) T := by
    intro i; have hh := congrArg (coeff i) hf; simp only [map_add,map_sub] at hh; linarith [hF i]
  have bT : B S T := by
    refine ⟨2,fun i => ?_⟩
    have hg := geom_sum_mul_neg T (k+2)
    change S*(1-T) = _ at hg
    have he : T*S = S-1+T^(k+2) := by linear_combination -hg
    rw [he,map_add,map_sub,map_nsmul]; simp only [two_nsmul]; linarith [tn i,tS i,n1 i]
  have bF : B S F := by
    obtain ⟨c,h⟩ := ba (b1 S) bT
    refine ⟨c,fun i => (lm (c := S) (a := F) (b := 1+T) ?_ nS i).trans (h i)⟩
    intro j; have hh := congrArg (coeff j) hf; simp only [map_sub] at hh; linarith [np nT (k+2) j]
  obtain ⟨c,h⟩ := derivBound k nT ht hf rfl nS hS bT bF
  let m := c+1
  have hz : coeff m S = 0 := by
    have hh := h m; rw [euler,map_nsmul,nsmul_eq_mul] at hh; dsimp [m] at hh ⊢; linarith [nS (c+1)]
  obtain ⟨b,hb⟩ := bp bT nT m
  have hu := lm hS (np nT m) m
  rw [one_mul,mul_comm S] at hu
  have hh := hb m; rw [map_nsmul,hz,nsmul_zero] at hh
  have hm : coeff m (T^m) = 1 := by
    rw [ht,mul_pow,coeff_X_pow_mul',if_pos (le_refl _),Nat.sub_self,coeff_zero_eq_constantCoeff]; simp [f0]
  linarith
end NegCoeff

theorem OMA.solution : type_of% @OMA.S_oeis_a395835.main := by
  intro n hn F hF
  exact NegCoeff.whole n hn F hF
