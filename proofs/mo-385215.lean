import OMAStatements.S_mo_385215
import Mathlib
open OMA.S_mo_385215
open scoped BigOperators
private theorem localId {K : Type*} [Field K] (q t : K) (ht : t ≠ 0) (i : ℕ) (h : t^(i+1) ≠ 1) :
  w q t (i+1) * (1-(t⁻¹)^(i+1)) = (-t⁻¹)^(i+1)*(1-q^(i+1)) ∧
  (-t⁻¹)^(i+1)*(q^(i+1)-1) = w q t (i+1)*((t⁻¹)^(i+1)-1) := by
  unfold w
  simp only [Nat.add_sub_cancel, neg_eq_neg_one_mul (t⁻¹), mul_pow, inv_pow]
  have hn : 1-t^(i+1) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  constructor <;> field_simp <;> ring
private theorem algebraStep {K : Type*} [Field K] (C W A B D F J L : K) (a b r : ℕ) (h : C*A=W*D) (k : W*B=C*F) : C^(r+a)*(W^(r+b)*(J*A^a*(B^b*L))) = C^(r+b)*(W^(r+a)*(J*D^a*(F^b*L))) := by
  simp only [pow_add]
  calc
    _ = (C*A)^a*(W*B)^b*(C^r*W^r*J*L) := by rw [mul_pow,mul_pow]; ring
    _ = _ := by rw [h,k,mul_pow,mul_pow]; ring
private theorem prodId {K : Type*} [Field K] {n : ℕ} (q t : K) (ht : t ≠ 0) (htp : ∀ s : ℕ, 0<s → t^s ≠ 1) (x y : Basis n) (r : Counts n) (hr : ∀ i, r i ≤ x.val i ∧ r i ≤ y.val i) :
  diag (fun i => w q t (i.val+1)) y.val * term q t x.val y.val r = diag (fun i => w q t (i.val+1)) x.val * term t⁻¹ q⁻¹ x.val y.val r := by
  let c := -t⁻¹
  have hc : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero ht)
  have expand (z : Basis n) : c^n = ∏ i : Fin n, (c^(i.val+1))^(z.val i).val := by
    calc
      _ = c^(wt z.val) := congrArg _ z.property.symm
      _ = _ := by simp [wt, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  apply mul_left_cancel₀ (pow_ne_zero n hc)
  conv_lhs => rw [expand x]
  conv_rhs => rw [expand y]
  unfold diag term
  simp only [← Finset.prod_mul_distrib, inv_inv]
  apply Finset.prod_congr rfl
  intro i hi
  obtain ⟨hA,hB⟩ := localId q t ht i.val (htp _ (by omega))
  let a := (x.val i).val-(r i).val
  let b := (y.val i).val-(r i).val
  have hx : (x.val i).val = (r i).val+a := by dsimp [a]; have := (hr i).1; omega
  have hy : (y.val i).val = (r i).val+b := by dsimp [b]; have := (hr i).2; omega
  simp only [div_eq_mul_inv]
  have H := algebraStep (c^(i.val+1)) (w q t (i.val+1)) _ _ _ _ (((x.val i).val.choose (r i).val : ℕ):K) ((((i.val+1:ℕ):K)^b)⁻¹ * (b.factorial:K)⁻¹) a b (r i).val hB hA
  rw [← hx, ← hy] at H
  dsimp only [a,b] at H
  simpa [mul_pow, mul_assoc] using H

theorem OMA.solution : type_of% @OMA.S_mo_385215.main := by
  intro K _ _ q t hq ht hqp htp n f
  have invd (x : Basis n) : diag (fun i => w q t (i.val+1)) x.val * diag (fun i => w t q (i.val+1)) x.val = 1 := by
    unfold diag
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i hi
    rw [← mul_pow]
    suffices w q t (i.val+1)*w t q (i.val+1) = 1 by simp [this]
    unfold w
    have h1 := sub_ne_zero.mpr (Ne.symm (hqp (i.val+1) (by omega)))
    have h2 := sub_ne_zero.mpr (Ne.symm (htp (i.val+1) (by omega)))
    field_simp
    ring_nf
    simp
  funext y
  simp only [omega, E, inv_inv, ← mul_div_assoc]
  have den : (t⁻¹-1)*(1-q) = (q-1)*(1-t⁻¹) := by ring
  rw [den]
  congr 1
  rw [mul_sub, ← mul_assoc, invd, one_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  split_ifs with h
  · rw [← mul_assoc, prodId q t ht htp x y r h]
    linear_combination (norm := ring_nf) term t⁻¹ q⁻¹ x.val y.val r * f x * (invd x)
  · simp
