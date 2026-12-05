import OMAStatements.S_arxiv_1912_07481
import Mathlib

/-!
`(A v)_i = v_{n-1-i} - [i ≥ 1] v_{n-i}`, so `A²` is the tridiagonal matrix of the second
difference (with first row `(1, -1)`), which gives (i). `A` is symmetric, so
`z ⬝ (A² + αI) z ≥ α ‖z‖²`: the system has a unique solution `y`. The vector `ŷ` solves it up to the
residual `q^{n+1}/(1-q)` in the last row (using `q² = (2+α) q - 1`), and then
`α ‖ŷ - y‖² ≤ (ŷ - y) ⬝ r ≤ ‖ŷ - y‖ ‖r‖`.
-/

open OMA.S_arxiv_1912_07481 Matrix

namespace PF6_191207481

/-- Extension of a vector by zero to all of `ℕ`. -/
noncomputable def extz {n : ℕ} (v : Fin n → ℝ) (m : ℕ) : ℝ := if h : m < n then v ⟨m, h⟩ else 0

theorem ext_of_lt {n : ℕ} (v : Fin n → ℝ) (m : ℕ) (h : m < n) : extz v m = v ⟨m, h⟩ := by
  simp [extz, h]

theorem ext_val {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : extz v i.val = v i := by
  simp [extz, i.isLt]

theorem sum_ite_val {n : ℕ} (v : Fin n → ℝ) (m : ℕ) :
    (∑ j : Fin n, if j.val = m then v j else 0) = extz v m := by
  by_cases h : m < n
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp [extz, h]
    · intro j _ hj
      rw [if_neg]; intro hj'; exact hj (Fin.ext hj')
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [extz, h]
    · intro j _
      rw [if_neg]; intro hj; exact h (hj ▸ j.isLt)

theorem mulVec_A (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    (A n *ᵥ v) i = extz v (n - 1 - i.val) - (if 1 ≤ i.val then extz v (n - i.val) else 0) := by
  simp only [mulVec, dotProduct, A]
  have e : ∀ j : Fin n, (if i.val + j.val + 1 = n then (1 : ℝ) else if i.val + j.val = n then -1 else 0) * v j
      = (if j.val = n - 1 - i.val then v j else 0) -
        (if j.val = n - i.val then (if 1 ≤ i.val then v j else 0) else 0) := by
    intro j
    have hi := i.isLt; have hj := j.isLt
    split_ifs <;> first | omega | ring
  rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_sub_distrib, sum_ite_val]
  congr 1
  by_cases hi : 1 ≤ i.val
  · simp only [hi, if_true]; exact sum_ite_val v _
  · simp [hi]

theorem ext_A (n : ℕ) (v : Fin n → ℝ) (m : ℕ) (hm : m < n) :
    extz (A n *ᵥ v) m = extz v (n - 1 - m) - (if 1 ≤ m then extz v (n - m) else 0) := by
  rw [ext_of_lt _ _ hm, mulVec_A]

theorem A_symm (n : ℕ) : (A n).transpose = A n := by
  ext i j
  simp only [transpose_apply, A]
  rw [show j.val + i.val = i.val + j.val by ring]

theorem quad (n : ℕ) (α : ℝ) (z : Fin n → ℝ) :
    α * (z ⬝ᵥ z) ≤ z ⬝ᵥ ((A n ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ z) := by
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, sq,
    ← mulVec_mulVec, dotProduct_mulVec]
  have : z ᵥ* A n = A n *ᵥ z := by
    rw [← mulVec_transpose, A_symm]
  rw [this]
  have := dotProduct_self_star_nonneg (A n *ᵥ z)
  simp only [star_trivial] at this
  linarith

theorem A2 (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    (A n ^ 2 *ᵥ v) i = extz v i.val - (if i.val + 2 ≤ n then extz v (i.val + 1) else 0) -
      (if 1 ≤ i.val then extz v (i.val - 1) - extz v i.val else 0) := by
  have hi := i.isLt
  rw [sq, ← mulVec_mulVec, mulVec_A, ext_A _ _ _ (by omega)]
  rw [show n - 1 - (n - 1 - i.val) = i.val by omega, show n - (n - 1 - i.val) = i.val + 1 by omega]
  by_cases h1 : i.val + 2 ≤ n
  · rw [if_pos (show 1 ≤ n - 1 - i.val by omega), if_pos h1]
    by_cases h2 : 1 ≤ i.val
    · rw [if_pos h2, if_pos h2, ext_A _ _ _ (by omega), if_pos (show 1 ≤ n - i.val by omega),
        show n - 1 - (n - i.val) = i.val - 1 by omega, show n - (n - i.val) = i.val by omega]
    · rw [if_neg h2, if_neg h2]
  · rw [if_neg (show ¬ 1 ≤ n - 1 - i.val by omega), if_neg h1]
    by_cases h2 : 1 ≤ i.val
    · rw [if_pos h2, if_pos h2, ext_A _ _ _ (by omega), if_pos (show 1 ≤ n - i.val by omega),
        show n - 1 - (n - i.val) = i.val - 1 by omega, show n - (n - i.val) = i.val by omega]
    · rw [if_neg h2, if_neg h2]

theorem Yv (n : ℕ) (α : ℝ) (m : ℕ) (h : m < n) :
    extz (yhat n α) m = q α ^ (m + 1) / (1 - q α) := by
  rw [ext_of_lt _ _ h]; rfl

end PF6_191207481

open PF6_191207481 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_07481.main := by
  refine ⟨?_, ?_⟩
  · intro n k v hk hkn hv i hi
    have hv' : ∀ m, k ≤ m → extz v m = 0 := by
      intro m hm
      unfold extz; split_ifs with h
      · exact hv _ hm
      · rfl
    rw [sq, ← mulVec_mulVec, mulVec_A, ext_A _ _ _ (by omega)]
    have hi1 := i.isLt
    rw [if_pos (show 1 ≤ i.val by omega), ext_A _ _ _ (by omega)]
    rw [hv' (n - 1 - (n - 1 - i.val)) (by omega), hv' (n - (n - i.val)) (by omega)]
    rw [hv' (n - 1 - (n - i.val)) (by omega)]
    split_ifs <;> (try rw [hv' _ (by omega)]) <;> ring
  · intro n α hn hα
    have hD : 0 < (2 + α) ^ 2 - 4 := by nlinarith
    set s := Real.sqrt ((2 + α) ^ 2 - 4) with hs
    have s2 : s ^ 2 = (2 + α) ^ 2 - 4 := Real.sq_sqrt hD.le
    have s0 : 0 < s := Real.sqrt_pos.2 hD
    have hqdef : q α = ((2 + α) - s) / 2 := rfl
    have q0 : 0 < q α := by rw [hqdef]; nlinarith
    have q1 : q α < 1 := by rw [hqdef]; nlinarith
    have hq : 1 - (2 + α) * q α + q α ^ 2 = 0 := by rw [hqdef]; linear_combination (1 / 4) * s2
    refine ⟨⟨q0, q1, hq, fun t ht => ?_⟩, ?_⟩
    · have h1 : (2 * t - (2 + α)) ^ 2 = s ^ 2 := by rw [s2]; linear_combination 4 * ht
      have h2 : -s ≤ 2 * t - (2 + α) := by
        by_contra h; push Not at h; nlinarith
      rw [hqdef]; linarith
    set M := A n ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ) with hM
    have nn : ∀ z : Fin n → ℝ, 0 ≤ z ⬝ᵥ z := fun z =>
      Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
    have hinj : Function.Injective M.mulVec := by
      intro z1 z2 h
      have h' : M *ᵥ (z1 - z2) = 0 := by rw [mulVec_sub]; exact sub_eq_zero.2 h
      have := quad n α (z1 - z2)
      rw [← hM, h', dotProduct_zero] at this
      have h0 : (z1 - z2) ⬝ᵥ (z1 - z2) = 0 := by
        have := nn (z1 - z2)
        nlinarith
      exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h0)
    have hsurj : Function.Surjective M.mulVec :=
      (Matrix.mulVec_surjective_iff_isUnit).2 ((Matrix.mulVec_injective_iff_isUnit).1 hinj)
    obtain ⟨y, hy⟩ := hsurj (e1 n)
    refine ⟨y, hy, fun z hz => hinj (hz.trans hy.symm), ?_⟩
    set R := q α ^ (n + 1) / (1 - q α) with hR
    have qq : 1 - q α ≠ 0 := by linarith
    have hres : ∀ i : Fin n, (M *ᵥ yhat n α) i = e1 n i + (if i.val = n - 1 then R else 0) := by
      intro i
      have hi := i.isLt
      rw [hM, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, A2,
        Yv n α i.val hi]
      have yi : yhat n α i = q α ^ (i.val + 1) / (1 - q α) := rfl
      rw [yi]
      unfold e1
      rcases Nat.eq_zero_or_pos i.val with h0 | h0
      · rw [if_neg (show ¬ 1 ≤ i.val by omega), if_pos (show i.val = 0 from h0)]
        by_cases hn1 : n = 1
        · rw [if_neg (show ¬ i.val + 2 ≤ n by omega), if_pos (show i.val = n - 1 by omega), hR,
            h0, hn1]
          field_simp
          linear_combination (-1 : ℝ) * hq
        · rw [if_pos (show i.val + 2 ≤ n by omega), Yv n α (i.val + 1) (by omega),
            if_neg (show ¬ i.val = n - 1 by omega), h0]
          field_simp
          linear_combination (-1 : ℝ) * hq
      · rw [if_pos (show 1 ≤ i.val by omega), if_neg (show ¬ i.val = 0 by omega),
          Yv n α (i.val - 1) (by omega)]
        obtain ⟨j, hj⟩ : ∃ j, i.val = j + 1 := ⟨i.val - 1, by omega⟩
        rw [hj, show j + 1 - 1 = j by omega]
        by_cases h2 : j + 1 + 2 ≤ n
        · rw [if_pos h2, Yv n α (j + 1 + 1) (by omega), if_neg (show ¬ j + 1 = n - 1 by omega)]
          field_simp
          linear_combination (-(q α ^ (j + 1))) * hq
        · rw [if_neg h2, if_pos (show j + 1 = n - 1 by omega), hR,
            show n + 1 = (j + 1 + 1) + 1 by omega]
          field_simp
          linear_combination (-(q α ^ (j + 1))) * hq
    have hd : ∀ i : Fin n, (M *ᵥ (yhat n α - y)) i = if i.val = n - 1 then R else 0 := by
      intro i
      rw [mulVec_sub, Pi.sub_apply, hres, hy]
      ring
    set d := yhat n α - y with hd_def
    have hq' := quad n α d
    rw [← hM] at hq'
    have hdot : d ⬝ᵥ (M *ᵥ d) = d ⟨n - 1, by omega⟩ * R := by
      unfold dotProduct
      rw [Finset.sum_congr rfl (fun i _ => by rw [hd i])]
      have : ∀ i : Fin n, d i * (if i.val = n - 1 then R else 0) =
          if i.val = n - 1 then d i * R else 0 := by
        intro i; split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun i _ => this i), sum_ite_val (fun i => d i * R),
        ext_of_lt _ _ (by omega)]
    rw [hdot] at hq'
    have hS : ∑ i, (yhat n α i - y i) ^ 2 = d ⬝ᵥ d := by
      unfold dotProduct; apply Finset.sum_congr rfl; intro i _; simp [hd_def, sq]
    rw [hS]
    set S2 := d ⬝ᵥ d
    have hS0 : 0 ≤ S2 := nn d
    have hsing : d ⟨n - 1, by omega⟩ ^ 2 ≤ S2 := by
      have := Finset.single_le_sum (f := fun i => d i * d i) (fun i _ => mul_self_nonneg (d i))
        (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))
      simpa [S2, dotProduct, sq] using this
    have habs := Real.abs_le_sqrt hsing
    have R0 : 0 ≤ R := by rw [hR]; apply div_nonneg (by positivity); linarith
    set t := Real.sqrt S2 with ht
    have t2 : t ^ 2 = S2 := Real.sq_sqrt hS0
    have t0 : 0 ≤ t := Real.sqrt_nonneg _
    have key : α * t ^ 2 ≤ t * R := by
      rw [t2]
      calc α * S2 ≤ d ⟨n - 1, by omega⟩ * R := hq'
        _ ≤ |d ⟨n - 1, by omega⟩| * R := mul_le_mul_of_nonneg_right (le_abs_self _) R0
        _ ≤ t * R := mul_le_mul_of_nonneg_right habs R0
    have : q α ^ (n + 1) / (α * (1 - q α)) = R / α := by rw [hR]; field_simp
    rw [this, le_div_iff₀ hα]
    nlinarith
