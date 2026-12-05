import FormalConjectures.OEIS.«227923»
import Mathlib

/-!
# A circular convolution for the Sophie Germain and gap-six sumset

In ℤ/nℤ count the pairs summing to zero by additive-character orthogonality.
Both summands are positive residues, so their integer sum must be n. For the
large-n estimates partition the frequencies r/n near rationals a/q with small
denominator from the complement. Normalize their signed real masses using the
four affine forms' exact residue densities at the small primes.
-/
-- Credit: @perturbedmuffin
namespace OMA.R_OeisA227923_conjecture_4_R2

open Finset
open scoped Pointwise Classical

private theorem sophie_four_local (p : ℕ) (hp : p.Prime) (n : ZMod p) :
    ∃ x : ZMod p, 6*x-1 ≠ 0 ∧ 12*x-1 ≠ 0 ∧ 6*(n-x)-1 ≠ 0 ∧ 6*(n-x)+5 ≠ 0 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  by_cases hsmall : p ≤ 4
  · interval_cases p <;> norm_num at hp <;> revert n <;> decide
  have h12 : (12 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 12 p).mp h
    have hle := Nat.le_of_dvd (by decide : 0 < 12) hd
    interval_cases p <;> norm_num at *
    · exact (by decide : ¬Nat.Prime 6) hp
    · exact (by decide : ¬Nat.Prime 12) hp
  let roots : List (ZMod p) := [2, 1, 12*n-2, 12*n+10]
  obtain ⟨z, hz⟩ : ∃ z : ZMod p, z ∉ roots := by
    by_contra! hall
    have hu : (Finset.univ : Finset (ZMod p)) ⊆ roots.toFinset := by
      intro z _
      exact List.mem_toFinset.mpr (hall z)
    have hcard := Finset.card_le_card hu
    rw [Finset.card_univ, ZMod.card] at hcard
    have hle := roots.toFinset_card_le
    change roots.toFinset.card ≤ 4 at hle
    omega
  simp only [roots, List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
  let x := z / 12
  have hx : 12 * x = z := by dsimp [x]; field_simp
  refine ⟨x, fun h => hz.1 ?_, fun h => hz.2.1 ?_, fun h => hz.2.2.1 ?_,
    fun h => hz.2.2.2 ?_⟩
  · linear_combination 2*h-hx
  · linear_combination h-hx
  · linear_combination -2*h-hx
  · linear_combination -2*h-hx
private theorem sophie_singular_pos (n K : ℕ) :
    0 < ∏ p ∈ (Finset.range (K + 1)).filter Nat.Prime,
      (((Finset.range p).filter (fun i : ℕ => let x : ZMod p := i
        6*x-1 ≠ 0 ∧ 12*x-1 ≠ 0 ∧ 6*((n : ZMod p)-x)-1 ≠ 0 ∧
        6*((n : ZMod p)-x)+5 ≠ 0)).card : ℝ) * (p : ℝ)^3 / ((p : ℝ)-1)^4 := by
  apply Finset.prod_pos
  intro p hp
  have hprime := (Finset.mem_filter.mp hp).2
  let : NeZero p := ⟨hprime.ne_zero⟩
  obtain ⟨x, hx⟩ := sophie_four_local p hprime n
  have hcard : 0 < ((Finset.range p).filter (fun i : ℕ => let z : ZMod p := i
      6*z-1 ≠ 0 ∧ 12*z-1 ≠ 0 ∧ 6*((n : ZMod p)-z)-1 ≠ 0 ∧
      6*((n : ZMod p)-z)+5 ≠ 0)).card := by
    apply Finset.card_pos.mpr
    refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.val_lt, ?_⟩⟩
    simpa using hx
  have hreal : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
  exact div_pos (mul_pos (Nat.cast_pos.mpr hcard) (pow_pos (by linarith) 3))
    (pow_pos (sub_pos.mpr hreal) 4)

private theorem cyclic_fourier_pair_count {n : ℕ} [NeZero n] (A B : Finset (ZMod n)) :
    (∑ r : ZMod n, (∑ x ∈ A, ZMod.stdAddChar (r*x)) * (∑ y ∈ B, ZMod.stdAddChar (r*y))) =
      (n : ℂ) * (((A ×ˢ B).filter (fun z => z.1 + z.2 = 0)).card : ℂ) := by
  classical
  have expand (r : ZMod n) :
      (∑ x ∈ A, ZMod.stdAddChar (r*x)) * (∑ y ∈ B, ZMod.stdAddChar (r*y)) =
        ∑ z ∈ A ×ˢ B, ZMod.stdAddChar (r*(z.1+z.2)) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_mul, Finset.mul_sum, mul_add, AddChar.map_add_eq_mul]
    rw [Finset.sum_comm]
  simp_rw [expand]
  rw [Finset.sum_comm]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n), ZMod.card]
  simp only [Nat.cast_ite, Nat.cast_zero]
  rw [← Finset.sum_filter]
  simp [mul_comm]

private theorem zero_pair_of_positive_fourier {n : ℕ} [NeZero n] (A B : Finset (ZMod n))
    (hpos : 0 < (∑ r : ZMod n, (∑ x ∈ A, ZMod.stdAddChar (r*x)) *
      (∑ y ∈ B, ZMod.stdAddChar (r*y))).re) : ∃ x ∈ A, ∃ y ∈ B, x+y=0 := by
  classical
  rw [cyclic_fourier_pair_count] at hpos
  have h : ((A ×ˢ B).filter (fun z => z.1 + z.2 = 0)).Nonempty := by
    by_contra! he
    simp [he] at hpos
  obtain ⟨⟨x,y⟩, hp⟩ := h
  obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hp
  exact ⟨x, (Finset.mem_product.mp hmem).1, y, (Finset.mem_product.mp hmem).2, heq⟩

private theorem zero_pair_of_major_minor_bounds {n : ℕ} [NeZero n] (A B M : Finset (ZMod n))
    (W : ℝ) (hw : 0 < W)
    (hMajor : 3 * W / 4 ≤ (∑ r ∈ M, (∑ x ∈ A, ZMod.stdAddChar (r*x)) *
      (∑ y ∈ B, ZMod.stdAddChar (r*y))).re)
    (hMinor : -(2*W/3) ≤ (∑ r ∈ Mᶜ, (∑ x ∈ A, ZMod.stdAddChar (r*x)) *
      (∑ y ∈ B, ZMod.stdAddChar (r*y))).re) : ∃ x ∈ A, ∃ y ∈ B, x+y=0 := by
  apply zero_pair_of_positive_fourier A B
  rw [← M.sum_add_sum_compl, Complex.add_re]
  linarith

private theorem pos_zero_pair_sum {n : ℕ} [NeZero n] {x y : ZMod n}
    (hx : 0 < x.val) (hxy : x + y = 0) : x.val + y.val = n := by
  by_cases hn : n ≤ x.val + y.val
  · have h := ZMod.val_add_val_of_le hn
    simpa [hxy] using h
  · have h := ZMod.val_add_of_lt (Nat.lt_of_not_ge hn)
    rw [hxy, ZMod.val_zero] at h
    omega

private theorem sophie_witness_of_zero_pair {n : ℕ} [NeZero n]
    (h : ∃ x ∈ (Finset.univ.filter fun x : ZMod n =>
        0 < x.val ∧ (6*x.val-1).Prime ∧ (12*x.val-1).Prime),
      ∃ y ∈ (Finset.univ.filter fun y : ZMod n =>
        0 < y.val ∧ (6*y.val-1).Prime ∧ (6*y.val+5).Prime), x+y=0) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y=n ∧ (6*x-1).Prime ∧ (12*x-1).Prime ∧
      (6*y-1).Prime ∧ (6*y+5).Prime := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  obtain ⟨hxpos, hxp, hxp'⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨hypos, hyp, hyp'⟩ := (Finset.mem_filter.mp hy).2
  exact ⟨x.val,y.val,hxpos,hypos,pos_zero_pair_sum hxpos hxy,hxp,hxp',hyp,hyp'⟩

/-- A finite sumset certificate up to the start of the analytic estimates. -/
def H1 : Prop := ∀ n ∈ Finset.Ico 2 262144, ∃ x ∈ Finset.Ico 1 n,
  (6*x-1).Prime ∧ (12*x-1).Prime ∧ (6*(n-x)-1).Prime ∧ (6*(n-x)+5).Prime

/-- The frequencies near small-denominator rationals capture three quarters of the local prediction. -/
def H2 : Prop := ∀ (n : ℕ) [NeZero n], 262144 ≤ n →
  let A := Finset.univ.filter fun x : ZMod n ↦
    0 < x.val ∧ (6*x.val-1).Prime ∧ (12*x.val-1).Prime
  let B := Finset.univ.filter fun y : ZMod n ↦
    0 < y.val ∧ (6*y.val-1).Prime ∧ (6*y.val+5).Prime
  let K := Nat.log 2 n
  let major := Finset.univ.filter fun r : ZMod n ↦
    ∃ q ∈ Finset.Icc 1 K, ∃ a ∈ Finset.range (q+1), Nat.dist (q*r.val) (a*n) ≤ K
  let σ : ℝ := ∏ p ∈ (Finset.range (19 + 1)).filter Nat.Prime,
    (((Finset.range p).filter fun i : ℕ ↦
      let x : ZMod p := i
      6*x-1 ≠ 0 ∧ 12*x-1 ≠ 0 ∧ 6*((n : ZMod p)-x)-1 ≠ 0 ∧
        6*((n : ZMod p)-x)+5 ≠ 0).card : ℝ) * (p : ℝ)^3 / ((p : ℝ)-1)^4
  let W := σ * (n : ℝ)^2 / (Real.log (12*(n : ℝ)))^4
  let F := fun r : ZMod n ↦ ((∑ x ∈ A, ZMod.stdAddChar (r*x)) *
    (∑ y ∈ B, ZMod.stdAddChar (r*y))).re
  3 * W / 4 ≤ ∑ r ∈ major, F r

/-- A lower bound for the signed contribution from the remaining frequencies. -/
def H3 : Prop := ∀ (n : ℕ) [NeZero n], 262144 ≤ n →
  let A := Finset.univ.filter fun x : ZMod n ↦
    0 < x.val ∧ (6*x.val-1).Prime ∧ (12*x.val-1).Prime
  let B := Finset.univ.filter fun y : ZMod n ↦
    0 < y.val ∧ (6*y.val-1).Prime ∧ (6*y.val+5).Prime
  let K := Nat.log 2 n
  let major := Finset.univ.filter fun r : ZMod n ↦
    ∃ q ∈ Finset.Icc 1 K, ∃ a ∈ Finset.range (q+1), Nat.dist (q*r.val) (a*n) ≤ K
  let σ : ℝ := ∏ p ∈ (Finset.range (19 + 1)).filter Nat.Prime,
    (((Finset.range p).filter fun i : ℕ ↦
      let x : ZMod p := i
      6*x-1 ≠ 0 ∧ 12*x-1 ≠ 0 ∧ 6*((n : ZMod p)-x)-1 ≠ 0 ∧
        6*((n : ZMod p)-x)+5 ≠ 0).card : ℝ) * (p : ℝ)^3 / ((p : ℝ)-1)^4
  let W := σ * (n : ℝ)^2 / (Real.log (12*(n : ℝ)))^4
  let F := fun r : ZMod n ↦ ((∑ x ∈ A, ZMod.stdAddChar (r*x)) *
    (∑ y ∈ B, ZMod.stdAddChar (r*y))).re
  (-(2*W/3) ≤ ∑ r ∈ majorᶜ, F r)

set_option maxRecDepth 2000 in
theorem main : H1 → H2 → H3 → type_of% @OeisA227923.conjecture_4 := by
  intro hfinite hmajor hminor n hn
  classical
  by_cases hsmall : n < 262144
  · obtain ⟨x, hx, hprimes⟩ := hfinite n (Finset.mem_Ico.mpr ⟨hn, hsmall⟩)
    obtain ⟨hxpos, hxlt⟩ := Finset.mem_Ico.mp hx
    exact ⟨x, n-x, hxpos, by omega, by omega, hprimes⟩
  have hlarge : 262144 ≤ n := by omega
  let : NeZero n := ⟨by omega⟩
  let A := Finset.univ.filter fun x : ZMod n ↦
    0 < x.val ∧ (6*x.val-1).Prime ∧ (12*x.val-1).Prime
  let B := Finset.univ.filter fun y : ZMod n ↦
    0 < y.val ∧ (6*y.val-1).Prime ∧ (6*y.val+5).Prime
  let K := Nat.log 2 n
  let major := Finset.univ.filter fun r : ZMod n ↦
    ∃ q ∈ Finset.Icc 1 K, ∃ a ∈ Finset.range (q+1), Nat.dist (q*r.val) (a*n) ≤ K
  let σ : ℝ := ∏ p ∈ (Finset.range (19 + 1)).filter Nat.Prime,
    (((Finset.range p).filter fun i : ℕ ↦
      let x : ZMod p := i
      6*x-1 ≠ 0 ∧ 12*x-1 ≠ 0 ∧ 6*((n : ZMod p)-x)-1 ≠ 0 ∧
        6*((n : ZMod p)-x)+5 ≠ 0).card : ℝ) * (p : ℝ)^3 / ((p : ℝ)-1)^4
  let W := σ * (n : ℝ)^2 / (Real.log (12*(n : ℝ)))^4
  have hW : 0 < W := by
    have hs : 0 < σ := sophie_singular_pos n 19
    have hlog : 0 < Real.log (12*(n : ℝ)) := by
      apply Real.log_pos
      have hn' : (1 : ℝ) < n := by exact_mod_cast hn
      linarith
    exact div_pos (mul_pos hs (pow_pos (by exact_mod_cast (show 0 < n by omega)) 2)) (pow_pos hlog 4)

  apply sophie_witness_of_zero_pair (n := n)
  apply zero_pair_of_major_minor_bounds A B major W hW
  · simpa only [Complex.re_sum] using hmajor n hlarge
  · simpa only [Complex.re_sum] using hminor n hlarge

end OMA.R_OeisA227923_conjecture_4_R2
