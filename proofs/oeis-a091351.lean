import OMAStatements.S_oeis_a091351

/-! With u₀=X, uᵢ₊₁=uᵢ(1+uᵢ), entries of powers of the triangle are coefficients (in a suitable basis) of the product of 1+uᵢ₊ⱼ over a p×q rectangle, which is invariant under transposition. -/

open Polynomial OMA.S_oeis_a091351
open Finset hiding prod_comp

noncomputable section

variable (a b p q j c n d : ℕ) (P Q : ℕ[X])

def u : ℕ → ℕ[X]
  | 0 => X
  | n+1 => u n * (1 + u n)

def s : ℕ[X] := ∏ i ∈ range p, (1 + u (j+i))
def R : ℕ[X] := ∏ j ∈ range q, s p j

@[simp] theorem uc : (u a).comp (u b) = u (a+b) := by
  induction a <;> simp_all [u, add_right_comm]

theorem sc : (s p j).comp (u b) = s p (j+b) := by
  simp [s, prod_comp, add_right_comm]

theorem uf : u p = X * s p 0 := by
  induction p <;> simp_all [u, s, prod_range_succ, mul_assoc]

theorem ss : (1+X) * (s p 0).comp (u 1) = s p 0 * (1 + u p) := by
  rw [sc]
  calc
    _ = s (p+1) 0 := by
      unfold s
      rw [prod_range_succ']
      simp [u, Nat.add_comm, mul_comm]
    _ = _ := by simp [s, prod_range_succ]

theorem rs : R p q = R q p := by
  unfold R s
  rw [prod_comm]
  simp only [Nat.add_comm]

theorem rc : R p (q+1) = s p 0 * (R p q).comp (u 1) := by
  simp [R, prod_range_succ', prod_comp, sc, mul_comm]

theorem rr : R (p+1) q = R p q * (R 1 q).comp (u p) := by
  simp [R, s, prod_range_succ, prod_mul_distrib, prod_comp]

def D : ℕ[X] := (1+X) * P.divX.comp (u 1)

def E : ℕ → ℕ[X] → ℕ
  | 0, P => P.coeff 0
  | n+1, P => E n (D P)

theorem ea : E n (P+Q) = E n P + E n Q := by
  induction n generalizing P Q <;> simp [E, D, divX_add, mul_add, *]

theorem ez : E n 0 = 0 := by
  induction n <;> simp_all [E, D]

theorem es : E n (C d * P) = d * E n P := by
  induction d <;> simp_all [add_mul, ea, ez]

theorem dX : D (X*P) = (1+X) * P.comp (u 1) := by
  have h : (X*P).divX = P := by ext k; simp [coeff_divX]
  rw [D, h]

theorem dc : R p q * Q.comp (u p) = C (Q.coeff 0) * R p q +
      X * (R p q * s p 0 * Q.divX.comp (u p)) := by
  conv_lhs => rw [← X_mul_divX_add Q]
  simp only [add_comp, mul_comp, X_comp, C_comp, uf p]
  ring

theorem rm : D (X * (R p q * s p 0 * Q.divX.comp (u p))) = R p (q+1) * (D Q).comp (u p) := by
  calc
    _ = ((1+X)*(s p 0).comp (u 1)) * (R p q).comp (u 1) *
        Q.divX.comp (u (p+1)) := by
      simp only [dX, mul_comp, comp_assoc, uc]
      ring
    _ = _ := by
      rw [ss, rc]
      simp only [D, mul_comp, add_comp, one_comp, X_comp, comp_assoc, uc,
        show 1+p=p+1 by omega]
      ring

theorem cv : E n (R p q * Q.comp (u p)) =
      ∑ i ∈ range (n+1), E i Q * E (n-i) (R p (q+i)) := by
  induction n generalizing q Q with
  | zero =>
    rw [dc]
    simp [E]
  | succ n ih =>
    rw [dc, ea, es, sum_range_succ']
    simp [E, rm, ih, add_comm, add_left_comm]

theorem eo : E n 1 = if n=0 then 1 else 0 := by
  cases n <;> simp [E, D, ez]

theorem fc : E n (R 1 1) = 1 := by
  have d : (1+X : ℕ[X]).divX = 1 := by
    ext k
    cases k <;> simp [coeff_divX, coeff_one, coeff_X]
  rw [show R 1 1 = 1+X by simp [R, s, u]]
  induction n <;> simp_all [E, D]

def t (r c : ℕ) : ℕ :=
  if c ≤ r then E (r-c) (R 1 (c+1)) else 0

theorem pe : matPow t p (n+c) c = E n (R p (c+1)) := by
  induction p generalizing c n with
  | zero => simp [R, s, eo, matPow]
  | succ p ih =>
    rw [matPow, show n+c+1 = c+(n+1) by omega, sum_range_add,
      sum_eq_zero fun j hj => by simp [t, mem_range.1 hj], zero_add, rr, cv]
    refine sum_congr rfl fun i hi => ?_
    simp [← ih (c+i) (n-i), show n-i+(c+i) = n+c by grind, t, mul_comm, add_right_comm]

theorem tr : IsA091351 t := by
  refine ⟨fun _ _ h => if_neg h.not_ge, fun r c h => ?_⟩
  obtain ⟨n, rfl⟩ := le_iff_exists_add.1 h
  simpa [matPow, t, fc, rs] using (pe (c+1) 0 n).symm

theorem ap {T U : ℕ → ℕ → ℕ} (p r c) (h : ∀ i < r + p, T i = U i) :
    matPow T p r c = matPow U p r c := by
  induction p generalizing c with
  | zero => rfl
  | succ p ih =>
    exact sum_congr rfl fun j hj => by rw [ih _ fun i hi => h i (by omega), h j (by grind)]

theorem ut {T} (hT : IsA091351 T) : T = t := by
  refine funext fun r => r.strong_induction_on fun r ih => funext fun c => ?_
  by_cases hc : c ≤ r
  · rw [hT.2 r c hc, tr.2 r c hc]
    exact sum_congr rfl fun j _ => ap _ _ _ fun i hi => ih i (by omega)
  · rw [hT.1 r c (by omega), tr.1 r c (by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a091351.main := by
  rintro T hT (_|p) (_|q) n hp hq <;> simp_all [ut hT, pe, rs]
