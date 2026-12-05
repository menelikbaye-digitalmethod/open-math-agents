import OMAStatements.S_oeis_a228379
import Mathlib

namespace SunDet

open Finset Polynomial Matrix

lemma sign_rev (N : ℕ) : (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) = (-1) ^ (N * (N-1) / 2) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  push_cast
  have : ∀ i : Fin N, ∏ j ∈ Ioi i, (((if Fin.revPerm i < Fin.revPerm j then 1 else -1 : ℤˣ)) : ℤ) =
      (-1) ^ (N - 1 - i.1) := by
    intro i
    rw [prod_congr rfl (g := fun _ => (-1 : ℤ)), prod_const, Fin.card_Ioi]
    intro j hj
    have h : ¬ (Fin.revPerm i < Fin.revPerm j) := by
      have := mem_Ioi.1 hj
      simp only [Fin.revPerm_apply, Fin.rev_lt_rev, not_lt]
      exact this.le
    rw [if_neg h]; rfl
  rw [prod_congr rfl fun i _ => this i, prod_pow_eq_pow_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => N - 1 - i) N, sum_range_reflect (fun i => i) N, sum_range_id]

section
variable (x : ℕ → ℤ) (N : ℕ)

/-- `∏_{i ≤ N} (X - x_i)` -/
noncomputable def P : ℤ[X] := ∏ i ∈ range (N+1), (X - C (x i))
noncomputable def p (k : ℕ) : ℤ := (P x N).coeff k

lemma P_monic : (P x N).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
lemma P_deg : (P x N).natDegree = N + 1 := by
  unfold P
  rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _,
    sum_congr rfl fun i _ => natDegree_X_sub_C (x i)]
  simp

lemma p_top : p x N (N+1) = 1 := by
  have := P_monic x N
  unfold Monic leadingCoeff at this
  rwa [P_deg] at this

lemma root (i : ℕ) (hi : i ≤ N) : x i ^ (N+1) = -∑ k ∈ range (N+1), p x N k * x i ^ k := by
  have h : (P x N).eval (x i) = 0 := by
    unfold P
    rw [eval_prod]
    exact prod_eq_zero (mem_range.2 (Nat.lt_succ_of_le hi)) (by simp)
  rw [eval_eq_sum_range, P_deg, sum_range_succ] at h
  have := p_top x N
  unfold p at this ⊢
  rw [this] at h
  linarith

def Bf (k l : ℕ) : ℤ := (if 1 ≤ k ∧ k + l = N + 1 then ((N+1).choose k : ℤ) else 0)
noncomputable def B (k l : ℕ) : ℤ := Bf N k l + (if k = 0 then -p x N l else 0) + (if l = 0 then -p x N k else 0)

lemma entry (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) :
    ∑ k ∈ range (N+1), x i ^ k * ∑ l ∈ range (N+1), B x N k l * x j ^ l = (x i + x j) ^ (N+1) := by
  have e1 : ∀ k ∈ range (N+1), x i ^ k * ∑ l ∈ range (N+1), B x N k l * x j ^ l =
      (if 1 ≤ k then ((N+1).choose k : ℤ) * x i ^ k * x j ^ (N+1-k) else 0)
      + (if k = 0 then -∑ l ∈ range (N+1), p x N l * x j ^ l else 0)
      - p x N k * x i ^ k := by
    intro k hk
    have hk' := mem_range.1 hk
    have s1 : ∑ l ∈ range (N+1), Bf N k l * x j ^ l =
        if 1 ≤ k then ((N+1).choose k : ℤ) * x j ^ (N+1-k) else 0 := by
      unfold Bf
      by_cases h : 1 ≤ k
      · rw [if_pos h, sum_eq_single (N+1-k)]
        · rw [if_pos ⟨h, by omega⟩]
        · intro l _ hl
          rw [if_neg (by omega), zero_mul]
        · intro hn; exact absurd (mem_range.2 (by omega)) hn
      · rw [if_neg h]
        exact sum_eq_zero fun l _ => by rw [if_neg (by omega), zero_mul]
    have s2 : ∑ l ∈ range (N+1), (if k = 0 then -p x N l else 0) * x j ^ l =
        if k = 0 then -∑ l ∈ range (N+1), p x N l * x j ^ l else 0 := by
      split_ifs
      · rw [← sum_neg_distrib]; exact sum_congr rfl fun l _ => by ring
      · simp
    have s3 : ∑ l ∈ range (N+1), (if l = 0 then -p x N k else 0) * x j ^ l = -p x N k := by
      rw [sum_eq_single 0]
      · simp
      · intro l _ hl; rw [if_neg hl, zero_mul]
      · intro hn; exact absurd (mem_range.2 (by omega)) hn
    simp only [B, add_mul, sum_add_distrib]
    rw [s1, s2, s3]
    split_ifs with h1 h2 h2
    · omega
    · ring
    · subst h2; ring
    · omega
  rw [sum_congr rfl e1, sum_sub_distrib, sum_add_distrib, sum_ite_eq', if_pos (mem_range.2 (by omega))]
  have r1 := root x N i hi
  have r2 := root x N j hj
  have hL : ∑ k ∈ range (N+1), (if 1 ≤ k then ((N+1).choose k : ℤ) * x i ^ k * x j ^ (N+1-k) else 0) =
      ∑ k ∈ range N, x i ^ (k+1) * x j ^ (N+1-(k+1)) * ((N+1).choose (k+1) : ℤ) := by
    rw [sum_range_succ', if_neg (by norm_num), add_zero]
    exact sum_congr rfl fun k _ => by rw [if_pos (by omega)]; ring
  have hR : (x i + x j) ^ (N+1) = ∑ k ∈ range N, x i ^ (k+1) * x j ^ (N+1-(k+1)) * ((N+1).choose (k+1) : ℤ)
      + x j ^ (N+1) + x i ^ (N+1) := by
    rw [add_pow, sum_range_succ, sum_range_succ']
    simp
  rw [hL, hR]
  linarith

noncomputable def V : Matrix (Fin (N+1)) (Fin (N+1)) ℤ := vandermonde fun i => x i.1

lemma factor : (Matrix.of fun i j : Fin (N+1) => (x i.1 + x j.1) ^ (N+1)) =
    V x N * ((Matrix.of fun k l : Fin (N+1) => B x N k.1 l.1) * (V x N)ᵀ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, V, vandermonde_apply, transpose_apply]
  rw [← entry x N i.1 j.1 (by omega) (by omega),
    ← Fin.sum_univ_eq_sum_range (fun k => x i.1 ^ k * ∑ l ∈ range (N+1), B x N k l * x j.1 ^ l)]
  refine sum_congr rfl fun k _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun l => B x N k.1 l * x j.1 ^ l)]

/-- index equivalence -/
def re : Fin N ⊕ Unit → Fin (N+1)
  | .inl i => i.succ
  | .inr _ => 0

lemma re_inj : Function.Injective (re N) := by
  rintro (i | i) (j | j) h
  · simp only [re, Fin.succ_inj] at h; rw [h]
  · simp only [re] at h; exact absurd h (Fin.succ_ne_zero i)
  · simp only [re] at h; exact absurd h.symm (Fin.succ_ne_zero j)
  · rfl

noncomputable def e1 : Fin N ⊕ Unit ≃ Fin (N+1) :=
  Equiv.ofBijective (re N) ((Fintype.bijective_iff_injective_and_card _).2 ⟨re_inj N, by simp⟩)

noncomputable def t (j : ℕ) : ℤ := p x N (j+1) * p x N (N-j) *
  ∏ l ∈ (range N).erase j, ((N+1).choose (l+1) : ℤ)

lemma det_B (h0 : p x N 0 = 0) : (Matrix.of fun k l : Fin (N+1) => B x N k.1 l.1).det =
    -((-1) ^ (N * (N-1) / 2) * ∑ j ∈ range N, t x N j) := by
  set M : Matrix (Fin (N+1)) (Fin (N+1)) ℤ := Matrix.of fun k l : Fin (N+1) => B x N k.1 l.1 with hM
  let τ : Equiv.Perm (Fin N ⊕ Unit) := Equiv.sumCongr Fin.revPerm (Equiv.refl Unit)
  have hs : (Equiv.Perm.sign τ : ℤ) = (-1) ^ (N * (N-1) / 2) := by
    have : Equiv.Perm.sign τ = Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) *
        Equiv.Perm.sign (Equiv.refl Unit) := Equiv.Perm.sign_sumCongr _ _
    rw [this]
    simp [sign_rev]
  have hdet : ((M.submatrix (e1 N) (e1 N)).submatrix id τ).det = (-1) ^ (N * (N-1) / 2) * M.det := by
    rw [det_permute', det_submatrix_equiv_self]
    rw [← hs]
    rfl
  have hblock : (((M.submatrix (e1 N) (e1 N)).submatrix id τ).map (Int.castRingHom ℚ)) =
      fromBlocks (diagonal fun j : Fin N => ((N+1).choose (j.1+1) : ℚ))
        (Matrix.of fun (j : Fin N) (_ : Unit) => -(p x N (j.1+1) : ℚ))
        (Matrix.of fun (_ : Unit) (l : Fin N) => -(p x N (N - l.1) : ℚ)) 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.map_apply, submatrix_apply, id, fromBlocks_apply₁₁, hM, Matrix.of_apply]
      have a1 : (e1 N (Sum.inl i)).1 = i.1 + 1 := by simp [e1, re]
      have a2 : (e1 N (τ (Sum.inl j))).1 = N - j.1 := by
        simp [e1, re, τ]; omega
      rw [a1, a2, B, if_neg (by omega), if_neg (by omega)]
      unfold Bf
      by_cases h : i = j
      · subst h
        rw [if_pos (by omega), diagonal_apply_eq]; simp
      · rw [if_neg (by
          rintro ⟨-, h'⟩
          exact h (Fin.ext (by omega))), diagonal_apply_ne _ h]; simp
    · simp only [Matrix.map_apply, submatrix_apply, id, fromBlocks_apply₁₂, hM, Matrix.of_apply]
      have a1 : (e1 N (Sum.inl i)).1 = i.1 + 1 := by simp [e1, re]
      have a2 : (e1 N (τ (Sum.inr j))).1 = 0 := by simp [e1, re, τ]
      rw [a1, a2, B, if_neg (by omega), if_pos rfl]
      unfold Bf
      rw [if_neg (by omega)]; simp
    · simp only [Matrix.map_apply, submatrix_apply, id, fromBlocks_apply₂₁, hM, Matrix.of_apply]
      have a1 : (e1 N (Sum.inr i)).1 = 0 := by simp [e1, re]
      have a2 : (e1 N (τ (Sum.inl j))).1 = N - j.1 := by
        simp [e1, re, τ]; omega
      rw [a1, a2, B, if_pos rfl, if_neg (by omega)]
      unfold Bf
      rw [if_neg (by omega)]; simp
    · simp only [Matrix.map_apply, submatrix_apply, id, fromBlocks_apply₂₂, hM, Matrix.of_apply]
      have a1 : (e1 N (Sum.inr i)).1 = 0 := by simp [e1, re]
      have a2 : (e1 N (τ (Sum.inr j))).1 = 0 := by simp [e1, re, τ]
      rw [a1, a2, B, if_pos rfl, h0]
      unfold Bf
      rw [if_neg (by omega)]; simp
  have hne : ∀ j : Fin N, ((N+1).choose (j.1+1) : ℚ) ≠ 0 := fun j => by
    have := Nat.choose_pos (show j.1+1 ≤ N+1 by omega)
    positivity
  set c : Fin N → ℚ := fun j => ((N+1).choose (j.1+1) : ℚ) with hc
  have hdq : (((M.submatrix (e1 N) (e1 N)).submatrix id τ).map (Int.castRingHom ℚ)).det =
      -∑ j : Fin N, (t x N j.1 : ℚ) := by
    rw [hblock]
    haveI : Invertible (diagonal c) := invertibleOfRightInverse _ (diagonal fun j => (c j)⁻¹) (by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext j; exact mul_inv_cancel₀ (hne j))
    have hinv : ⅟(diagonal c) = diagonal fun j => (c j)⁻¹ := invOf_eq_right_inv (by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext j; exact mul_inv_cancel₀ (hne j))
    rw [det_fromBlocks₁₁, det_diagonal, hinv, det_unique]
    simp only [Matrix.sub_apply, Matrix.zero_apply, zero_sub, Matrix.mul_apply, Matrix.of_apply,
      diagonal_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
    rw [mul_neg, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    have hpr : ∏ i : Fin N, c i = c j * ((∏ l ∈ (range N).erase j.1, ((N+1).choose (l+1) : ℤ) : ℤ) : ℚ) := by
      rw [Fin.prod_univ_eq_prod_range (fun l => ((N+1).choose (l+1) : ℚ)) N,
        ← mul_prod_erase (range N) _ (mem_range.2 j.2)]
      push_cast; rfl
    rw [hpr]
    unfold t
    push_cast
    have := hne j
    have hcj : c j ≠ 0 := this
    field_simp
  have hz : ((M.submatrix (e1 N) (e1 N)).submatrix id τ).det = -∑ j ∈ range N, t x N j := by
    have h := (Int.castRingHom ℚ).map_det ((M.submatrix (e1 N) (e1 N)).submatrix id τ)
    rw [RingHom.mapMatrix_apply, hdq, Fin.sum_univ_eq_sum_range (fun j => (t x N j : ℚ)) N] at h
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_neg, Int.cast_sum]
    exact h
  rw [hdet] at hz
  have hsq : ((-1 : ℤ) ^ (N * (N-1) / 2)) * (-1) ^ (N * (N-1) / 2) = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((-1 : ℤ) ^ (N * (N-1) / 2)) * hz - M.det * hsq

theorem det_main (h0 : p x N 0 = 0) : (Matrix.of fun i j : Fin (N+1) => (x i.1 + x j.1) ^ (N+1)).det =
    -((-1) ^ (N * (N-1) / 2) * ((V x N).det ^ 2 * ∑ j ∈ range N, t x N j)) := by
  rw [factor, det_mul, det_mul, det_transpose, det_B x N h0]; ring

lemma detV : (V x N).det = ∏ j ∈ range (N+1), ∏ i ∈ range j, (x j - x i) := by
  unfold V
  rw [det_vandermonde]
  have hcomm : ∏ i : Fin (N+1), ∏ j ∈ Ioi i, (x j.1 - x i.1) =
      ∏ j : Fin (N+1), ∏ i ∈ Iio j, (x j.1 - x i.1) := prod_comm' (by intro a b; simp)
  rw [hcomm]
  rw [← Fin.prod_univ_eq_prod_range (fun j => ∏ i ∈ range j, (x j - x i)) (N+1)]
  refine prod_congr rfl fun j _ => ?_
  refine prod_nbij (fun i => i.1) ?_ ?_ ?_ ?_
  · intro i hi
    have h := mem_Iio.1 hi
    exact mem_range.2 h
  · intro a _ b _ h; exact Fin.ext h
  · intro i hi
    have hi' := mem_range.1 hi
    exact ⟨⟨i, by omega⟩, by simpa [Fin.lt_def] using hi', rfl⟩
  · intro i _; rfl

/-- factor out the root 0 -/
noncomputable def P' : ℤ[X] := ∏ i ∈ range N, (X - C (x (i+1)))

lemma P_eq (hx : x 0 = 0) : P x N = P' x N * X := by
  unfold P P'
  rw [prod_range_succ', hx, C_0, sub_zero]

lemma p_zero (hx : x 0 = 0) : p x N 0 = 0 := by
  unfold p; rw [P_eq x N hx, coeff_mul_X_zero]

lemma p_succ (hx : x 0 = 0) (k : ℕ) : p x N (k+1) = (P' x N).coeff k := by
  unfold p; rw [P_eq x N hx, coeff_mul_X]

lemma P'_sign (hpos : ∀ i, 0 < x (i+1)) (N k : ℕ) (hk : k ≤ N) : 0 < (-1) ^ (N - k) * (P' x N).coeff k := by
  induction N generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [P']
  | succ N ih =>
    have e : P' x (N+1) = P' x N * X - P' x N * C (x (N+1)) := by
      unfold P'; rw [prod_range_succ]; ring
    have hd : (P' x N).natDegree = N := by
      unfold P'
      rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _,
        sum_congr rfl fun i _ => natDegree_X_sub_C (x (i+1))]; simp
    have hx := hpos N
    rw [e, coeff_sub, coeff_mul_C]
    have nn : ∀ k, 0 ≤ (-1 : ℤ) ^ (N - k) * (P' x N).coeff k := by
      intro k
      by_cases h : k ≤ N
      · exact (ih k h).le
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    rcases k with _ | k
    · rw [coeff_mul_X_zero, Nat.sub_zero, pow_succ]
      have := ih 0 (by omega)
      rw [Nat.sub_zero] at this
      nlinarith
    · rw [coeff_mul_X, show N + 1 - (k+1) = N - k by omega]
      have h1 := ih k (by omega)
      by_cases h : k + 1 ≤ N
      · have h2 := ih (k+1) h
        have : (-1 : ℤ) ^ (N - k) = -(-1) ^ (N - (k+1)) := by
          rw [show N - k = (N - (k+1)) + 1 by omega, pow_succ]; ring
        have h3 : (-1 : ℤ) ^ (N - k) * ((P' x N).coeff k - (P' x N).coeff (k+1) * x (N+1)) =
            (-1 : ℤ) ^ (N - k) * (P' x N).coeff k +
              ((-1) ^ (N - (k+1)) * (P' x N).coeff (k+1)) * x (N+1) := by
          rw [mul_sub]
          nth_rewrite 2 [this]; ring
        rw [h3]; positivity
      · rw [coeff_eq_zero_of_natDegree_lt (show (P' x N).natDegree < k+1 by omega)]
        simpa using h1

lemma t_sign (hx : x 0 = 0) (hpos : ∀ i, 0 < x (i+1)) (j : ℕ) (hj : j < N) :
    0 < (-1) ^ (N+1) * t x N j := by
  have h1 := P'_sign x hpos N j (by omega)
  have h2 := P'_sign x hpos N (N-j-1) (by omega)
  have hC : 0 < ∏ l ∈ (range N).erase j, ((N+1).choose (l+1) : ℤ) := by
    refine prod_pos fun l hl => ?_
    have := mem_range.1 (mem_of_mem_erase hl)
    exact_mod_cast Nat.choose_pos (show l+1 ≤ N+1 by omega)
  unfold t
  rw [p_succ x N hx, show N - j = (N-j-1)+1 by omega, p_succ x N hx]
  have e : (-1 : ℤ) ^ (N+1) = (-1) ^ (N-j) * (-1) ^ (N-(N-j-1)) := by
    rw [← pow_add]; congr 1; omega
  rw [e]
  have := mul_pos (mul_pos h1 h2) hC
  calc (0:ℤ) < _ := this
    _ = _ := by ring

lemma sum_sign (hx : x 0 = 0) (hpos : ∀ i, 0 < x (i+1)) (hN : 0 < N) :
    0 < (-1) ^ (N+1) * ∑ j ∈ range N, t x N j := by
  rw [mul_sum]
  exact sum_pos (fun j hj => t_sign x N hx hpos j (mem_range.1 hj)) ⟨0, mem_range.2 hN⟩

lemma pos_main (hx : x 0 = 0) (hpos : ∀ i, 0 < x (i+1)) (hinj : ∀ j i, i < j → 0 < x j - x i) (hN : 0 < N) :
    0 < (-1) ^ ((N+1) * (N+1-1) / 2) * (Matrix.of fun i j : Fin (N+1) => (x i.1 + x j.1) ^ (N+1)).det := by
  rw [det_main x N (p_zero x N hx), Nat.add_sub_cancel]
  have hV : 0 < (V x N).det := by
    rw [detV]
    exact prod_pos fun j _ => prod_pos fun i hi => hinj j i (mem_range.1 hi)
  have hs := sum_sign x N hx hpos hN
  have e : (N+1) * N / 2 = N * (N-1)/2 + N := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N-1, by omega⟩
    rw [Nat.add_sub_cancel, show (m+1+1) * (m+1) = (m+1)*m + (m+1)*2 by ring,
      Nat.add_mul_div_right _ _ (by norm_num)]
  have hsq : ((-1 : ℤ) ^ (N * (N-1) / 2)) * (-1) ^ (N * (N-1) / 2) = 1 := by rw [← mul_pow]; norm_num
  rw [e, pow_add]
  have : (-1 : ℤ) ^ (N * (N-1)/2) * (-1) ^ N * -((-1) ^ (N * (N-1) / 2) *
      ((V x N).det ^ 2 * ∑ j ∈ range N, t x N j)) =
      (V x N).det ^ 2 * ((-1) ^ (N+1) * ∑ j ∈ range N, t x N j) := by
    rw [pow_succ]
    linear_combination (-(-1 : ℤ) ^ N * (V x N).det ^ 2 * ∑ j ∈ range N, t x N j) * hsq
  rw [this]; positivity

lemma dvd_main (hx : x 0 = 0) (D : ℤ) (h : D ∣ (V x N).det ^ 2 * ∑ j ∈ range N, t x N j) :
    D ∣ (Matrix.of fun i j : Fin (N+1) => (x i.1 + x j.1) ^ (N+1)).det := by
  rw [det_main x N (p_zero x N hx)]
  exact (Dvd.dvd.mul_left h _).neg_right

end

section
variable (x : ℕ → ℤ) (m : ℕ)

/-- With `N = m+2`, `n = m+3`: the middle binomials -/
def C0 : ℤ := ∏ l ∈ range m, ((m+3).choose (l+2) : ℤ)
noncomputable def A0 : ℤ := ∑ j ∈ range m, p x (m+2) (j+2) * p x (m+2) (m+1-j) *
  ∏ l ∈ (range m).erase j, ((m+3).choose (l+2) : ℤ)

lemma prod_ends (f : ℕ → ℤ) : ∏ l ∈ range (m+2), f l = f 0 * f (m+1) * ∏ l ∈ range m, f (l+1) := by
  rw [prod_range_succ, prod_range_succ']; ring

lemma ch : (((m+2+1).choose (0+1) : ℕ) : ℤ) = m + 3 ∧ (((m+2+1).choose (m+1+1) : ℕ) : ℤ) = m + 3 := by
  constructor
  · rw [zero_add, Nat.choose_one_right]; push_cast; ring
  · rw [show m+1+1 = m+2 by ring, Nat.choose_succ_self_right]; push_cast; ring

lemma T_split : ∑ j ∈ range (m+2), t x (m+2) j =
    2 * (p x (m+2) 1 * p x (m+2) (m+2)) * ((m:ℤ)+3) * C0 m + ((m:ℤ)+3)^2 * A0 x m := by
  have hc := ch m
  rw [sum_range_succ, sum_range_succ']
  have t0 : t x (m+2) 0 = p x (m+2) 1 * p x (m+2) (m+2) * (((m:ℤ)+3) * C0 m) := by
    unfold t C0
    have : (range (m+2)).erase 0 = (range (m+1)).image (· + 1) := by
      ext a; simp only [mem_erase, mem_range, mem_image]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨a-1, by omega, by omega⟩
      · rintro ⟨b, hb, rfl⟩; omega
    rw [this, prod_image (by intro a _ b _ h; simpa using h), prod_range_succ, hc.2]
    simp only [Nat.sub_zero, zero_add]
    ring_nf
  have t1 : t x (m+2) (m+1) = p x (m+2) 1 * p x (m+2) (m+2) * (((m:ℤ)+3) * C0 m) := by
    unfold t C0
    have : (range (m+2)).erase (m+1) = range (m+1) := by
      ext a; simp only [mem_erase, mem_range]; omega
    rw [this, prod_range_succ', hc.1, show m+2-(m+1) = 1 by omega, show m+1+1 = m+2 by ring]
    ring_nf
  have t2 : ∑ j ∈ range m, t x (m+2) (j+1) = ((m:ℤ)+3)^2 * A0 x m := by
    unfold A0
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    unfold t
    have : (range (m+2)).erase (j+1) = insert 0 (insert (m+1) (((range m).erase j).image (· + 1))) := by
      ext a; simp only [mem_erase, mem_range, mem_insert, mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases a0 : a = 0
        · exact Or.inl a0
        by_cases am : a = m+1
        · exact Or.inr (Or.inl am)
        · exact Or.inr (Or.inr ⟨a-1, ⟨by omega, by omega⟩, by omega⟩)
      · rintro (rfl | rfl | ⟨b, ⟨h1, h2⟩, rfl⟩) <;> omega
    rw [this, prod_insert (by simp), prod_insert (by simp), prod_image (by intro a _ b _ h; simpa using h),
      hc.1, hc.2, show m+2-(j+1) = m+1-j by omega]
    ring_nf
  rw [t0, t1, t2]; ring

end

/-! ### the case `x i = i` -/

lemma w_id (j : ℕ) : ∏ i ∈ range j, ((j:ℤ) - i) = j.factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ', Nat.factorial_succ]
    have : ∏ i ∈ range j, (((j+1 : ℕ):ℤ) - ((i+1 : ℕ):ℤ)) = ∏ i ∈ range j, ((j:ℤ) - i) :=
      prod_congr rfl fun i _ => by push_cast; ring
    rw [this, ih]; push_cast; ring

lemma p_pred (x : ℕ → ℤ) (N : ℕ) : p x N N = -∑ i ∈ range (N+1), x i := by
  have := prod_X_sub_C_coeff_card_pred (range (N+1)) x (by simp)
  rw [card_range, Nat.add_sub_cancel] at this
  exact this

lemma part_b (m : ℕ) : (((m+3 - 2).factorial : ℤ) * ((m+3 : ℕ) : ℤ) * ∏ k ∈ Icc 1 (m+3), (k.factorial : ℤ)) ∣
    (Matrix.of fun i j : Fin (m+3) => ((i.1 : ℤ) + j.1) ^ (m+3)).det := by
  refine dvd_main (fun i => (i:ℤ)) (m+2) (by simp) _ ?_
  rw [detV, T_split]
  simp only [w_id]
  have e1 : ∏ k ∈ Icc 1 (m+3), (k.factorial : ℤ) = (∏ j ∈ range (m+2+1), (j.factorial : ℤ)) * (m+3).factorial := by
    rw [← prod_range_succ (fun j => (j.factorial : ℤ)) (m+3), prod_range_succ' (fun j => (j.factorial : ℤ)) (m+3)]
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one]
    rw [range_eq_Ico, prod_Ico_add' (fun k => (k.factorial : ℤ)) 0 (m+3) 1]
    rfl
  have hs : 2 * p (fun i => (i:ℤ)) (m+2) (m+2) = -((m:ℤ)+2) * (m+3) := by
    rw [p_pred]
    have : ∀ N : ℕ, 2 * ∑ i ∈ range (N+1), (i:ℤ) = N * (N+1) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
    have h := this (m+2)
    push_cast at h
    linarith
  rw [e1, show m + 3 - 2 = m + 1 by omega]
  set U := ∏ j ∈ range (m+2+1), (j.factorial : ℤ) with hU
  have hU' : U = (∏ j ∈ range (m+1), (j.factorial : ℤ)) * (m+1).factorial * (m+2).factorial := by
    rw [hU, prod_range_succ, prod_range_succ]
  have hf : ((m+3).factorial : ℤ) = ((m:ℤ)+3) * (m+2).factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  set G := p (fun i => (i:ℤ)) (m+2) 1
  set Q := p (fun i => (i:ℤ)) (m+2) (m+2)
  have hT : 2 * (G * Q) * ((m:ℤ)+3) * C0 m + ((m:ℤ)+3)^2 * A0 (fun i => (i:ℤ)) m =
      ((m:ℤ)+3)^2 * (A0 (fun i => (i:ℤ)) m - G * (m+2) * C0 m) := by
    linear_combination (G * ((m:ℤ)+3) * C0 m) * hs
  rw [hT, hf]
  refine ⟨(∏ j ∈ range (m+1), (j.factorial : ℤ)) * (A0 (fun i => (i:ℤ)) m - G * (m+2) * C0 m), ?_⟩
  push_cast
  nth_rewrite 1 [pow_two, hU']
  ring


/-! ### the case `x i = i^2` -/

def sq (i : ℕ) : ℤ := (i:ℤ) ^ 2

lemma w_plus (j : ℕ) : (j.factorial : ℤ) * ∏ i ∈ range (j+1), (((j+1 : ℕ):ℤ) + i) = (2*j+1).factorial := by
  have h := Nat.factorial_mul_ascFactorial j (j+1)
  rw [Nat.ascFactorial_eq_prod_range, show j + (j+1) = 2*j+1 by ring] at h
  have h' := congrArg (fun a : ℕ => (a : ℤ)) h
  push_cast at h' ⊢
  exact h'

lemma w_sq (j : ℕ) : ∏ i ∈ range (j+1), (sq (j+1) - sq i) = ((j:ℤ)+1) * (2*j+1).factorial := by
  have e : ∏ i ∈ range (j+1), (sq (j+1) - sq i) =
      (∏ i ∈ range (j+1), (((j+1 : ℕ):ℤ) - i)) * ∏ i ∈ range (j+1), (((j+1 : ℕ):ℤ) + i) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by unfold sq; ring
  rw [e, w_id, ← w_plus, Nat.factorial_succ]
  push_cast; ring

def g (j : ℕ) : ℕ := (j+2).ascFactorial j
def Gp (m : ℕ) : ℕ := ∏ j ∈ range (m+1), g j

lemma g_fac (j : ℕ) : (j+1).factorial * g j = (2*j+1).factorial := by
  unfold g
  have := Nat.factorial_mul_ascFactorial (j+1) j
  rw [show j+1+j = 2*j+1 by ring] at this
  exact this

lemma detV_sq (m : ℕ) : (V sq (m+2)).det = (m+2).factorial * ∏ j ∈ range (m+2), ((2*j+1).factorial : ℤ) := by
  rw [detV, prod_range_succ']
  simp only [w_sq, range_zero, prod_empty, mul_one]
  rw [prod_mul_distrib, ← prod_range_add_one_eq_factorial]
  push_cast; rfl

lemma icc1 (f : ℕ → ℤ) (n : ℕ) : ∏ k ∈ Icc 1 n, f k = ∏ k ∈ range n, f (k+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_Icc_succ_top (by omega), ih, prod_range_succ]

/-- reduction of part a -/
lemma reduce (m : ℕ) (h : (4 * ((m:ℤ)+3) * (m+2) * (2*m+5)) ∣ (Gp m : ℤ) * ∑ j ∈ range (m+2), t sq (m+2) j) :
    (2 * ∏ k ∈ Icc 1 (m+3), ((k.factorial : ℤ) * ((2 * k - 1).factorial : ℤ))) ∣
      (V sq (m+2)).det ^ 2 * ∑ j ∈ range (m+2), t sq (m+2) j := by
  set T := ∑ j ∈ range (m+2), t sq (m+2) j
  have e1 : ∏ k ∈ Icc 1 (m+3), ((k.factorial : ℤ) * ((2 * k - 1).factorial : ℤ)) =
      (∏ j ∈ range (m+3), ((j+1).factorial : ℤ)) * ∏ j ∈ range (m+3), ((2*j+1).factorial : ℤ) := by
    rw [← prod_mul_distrib, icc1]
    exact prod_congr rfl fun k _ => by rw [show 2 * (k+1) - 1 = 2 * k + 1 by omega]
  have hQ : ∏ j ∈ range (m+1), ((2*j+1).factorial : ℤ) =
      (∏ j ∈ range (m+1), ((j+1).factorial : ℤ)) * Gp m := by
    unfold Gp
    push_cast
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by exact_mod_cast (g_fac j).symm
  obtain ⟨r, hr⟩ := h
  rw [e1, detV_sq, prod_range_succ _ (m+2), prod_range_succ _ (m+2)]
  set Q := ∏ j ∈ range (m+2), ((2*j+1).factorial : ℤ) with hQd
  have hQ2 : Q = (∏ j ∈ range (m+1), ((j+1).factorial : ℤ)) * Gp m * (2*m+3).factorial := by
    rw [hQd, prod_range_succ, hQ, show 2*(m+1)+1 = 2*m+3 by ring]
  have hF2 : ∏ j ∈ range (m+2), ((j+1).factorial : ℤ) =
      (∏ j ∈ range (m+1), ((j+1).factorial : ℤ)) * (m+2).factorial := by
    rw [prod_range_succ]
  have f1 : ((m+2+1).factorial : ℤ) = ((m:ℤ)+3) * (m+2).factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have f2 : ((2*(m+2)+1).factorial : ℤ) = (2*(m:ℤ)+5) * ((2*m+4) * (2*m+3).factorial) := by
    rw [show 2*(m+2)+1 = (2*m+3)+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [hF2, f1, f2]
  refine ⟨r, ?_⟩
  set F := ∏ j ∈ range (m+1), ((j+1).factorial : ℤ)
  set a := ((m+2).factorial : ℤ)
  set b := ((2*m+3).factorial : ℤ)
  have : (a * Q) ^ 2 * T = a ^ 2 * Q * (F * b) * (Gp m * T) := by
    nth_rewrite 1 [pow_two]
    nth_rewrite 2 [hQ2]
    ring
  rw [this, hr]; ring

lemma six (m : ℕ) : 6 * p sq (m+2) (m+2) = -(((m:ℤ)+2) * (m+3) * (2*m+5)) := by
  rw [p_pred]
  have : ∀ N : ℕ, 6 * ∑ i ∈ range (N+1), sq i = N * (N+1) * (2*N+1) := by
    intro N
    induction N with
    | zero => simp [sq]
    | succ N ih => rw [sum_range_succ, mul_add, ih]; unfold sq; push_cast; ring
  have h := this (m+2)
  push_cast at h
  linarith

lemma sq0 : sq 0 = 0 := by simp [sq]

lemma prime_dvd (m : ℕ) (hp : (2*m+5).Prime) : ((2*m+5 : ℕ) : ℤ) ∣ A0 sq m := by
  haveI : Fact (2*m+5).Prime := ⟨hp⟩
  have hpoly : (P' sq (m+2)).map (Int.castRingHom (ZMod (2*m+5))) = X ^ (m+2) - 1 := by
    set s : Finset (ZMod (2*m+5)) := (range (m+2)).image fun i => ((i+1 : ℕ) : ZMod (2*m+5)) ^ 2 with hs
    have hinj : Set.InjOn (fun i : ℕ => ((i+1 : ℕ) : ZMod (2*m+5)) ^ 2) (range (m+2) : Finset ℕ) := by
      intro a ha b hb h
      have ha' : a < m+2 := by simpa using ha
      have hb' : b < m+2 := by simpa using hb
      have h' : ((((a+1 : ℕ) : ℤ) ^ 2 - ((b+1 : ℕ) : ℤ) ^ 2 : ℤ) : ZMod (2*m+5)) = 0 := by
        have h1 : ((a+1 : ℕ) : ZMod (2*m+5)) ^ 2 = ((b+1 : ℕ) : ZMod (2*m+5)) ^ 2 := h
        push_cast at h1 ⊢
        rw [h1, sub_self]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, sq_sub_sq] at h'
      rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd h' with h2 | h2
      · exfalso
        have := Int.le_of_dvd (by push_cast; positivity) h2
        push_cast at this
        omega
      · have := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; push_cast; constructor <;> omega)
        push_cast at this
        omega
    have hcard : s.card = m + 2 := by rw [hs, card_image_of_injOn hinj, card_range]
    have hm1 : (P' sq (m+2)).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
    have hd1 : (P' sq (m+2)).natDegree = m+2 := by
      unfold P'
      rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _,
        sum_congr rfl fun i _ => natDegree_X_sub_C (sq (i+1))]; simp
    have hmm := hm1.map (Int.castRingHom (ZMod (2*m+5)))
    have hdm : ((P' sq (m+2)).map (Int.castRingHom (ZMod (2*m+5)))).degree = ((m+2 : ℕ) : WithBot ℕ) := by
      rw [hm1.degree_map, degree_eq_natDegree hm1.ne_zero, hd1]
    have hg : (X ^ (m+2) - 1 : (ZMod (2*m+5))[X]).Monic := by
      have := monic_X_pow_sub_C (1 : ZMod (2*m+5)) (show m+2 ≠ 0 by omega)
      rwa [C_1] at this
    have hdg : (X ^ (m+2) - 1 : (ZMod (2*m+5))[X]).degree = ((m+2 : ℕ) : WithBot ℕ) := by
      have := degree_X_pow_sub_C (show 0 < m+2 by omega) (1 : ZMod (2*m+5))
      rwa [C_1] at this
    refine eq_of_degree_sub_lt_of_eval_finset_eq s ?_ ?_
    · rw [hcard, ← hdm]
      exact degree_sub_lt (by rw [hdm, hdg]) hmm.ne_zero (by rw [hmm.leadingCoeff, hg.leadingCoeff])
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
      have hi' := mem_range.1 hi
      have e1 : ((P' sq (m+2)).map (Int.castRingHom (ZMod (2*m+5)))).eval (((i+1 : ℕ) : ZMod (2*m+5)) ^ 2) = 0 := by
        unfold P'
        rw [Polynomial.map_prod, eval_prod]
        refine prod_eq_zero hi ?_
        simp [sq]
      have hne : ((i+1 : ℕ) : ZMod (2*m+5)) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h
        have := Nat.le_of_dvd (by omega) h
        omega
      have e2 := ZMod.pow_card_sub_one_eq_one hne
      rw [show 2*m+5-1 = 2*(m+2) by omega, pow_mul] at e2
      rw [e1, eval_sub, eval_pow, eval_X, eval_one, e2, sub_self]
  unfold A0
  refine dvd_sum fun j hj => ?_
  have hj' := mem_range.1 hj
  refine Dvd.dvd.mul_right (Dvd.dvd.mul_right ?_ _) _
  rw [p_succ sq (m+2) sq0, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h := congrArg (fun f => coeff f (j+1)) hpoly
  simp only [coeff_map, coeff_sub, coeff_X_pow, coeff_one] at h
  rw [if_neg (by omega), if_neg (by omega), sub_zero] at h
  exact h

lemma block (m : ℕ) (S : Finset ℕ) (hS : S ⊆ range (m+1)) : ∏ j ∈ S, g j ∣ Gp m :=
  prod_dvd_prod_of_subset _ _ _ hS

lemma g_top (m : ℕ) (hm : 0 < m) : (m+2) ∣ g m := by
  unfold g
  rw [Nat.ascFactorial_eq_prod_range]
  exact (dvd_refl (m+2)).trans (by
    have := dvd_prod_of_mem (fun i => m+2+i) (mem_range.2 hm)
    simpa using this)

lemma g_small (j b : ℕ) (hb : 0 < b) (hbj : b ≤ j) : b ∣ g j :=
  (Nat.dvd_factorial hb hbj).trans (Nat.factorial_dvd_ascFactorial _ _)

lemma G4 (m : ℕ) (hm : 3 ≤ m) : 4 * (m+2) ∣ Gp m := by
  refine dvd_trans ?_ (block m {2, m} (by intro a ha; simp at ha; rw [mem_range]; omega))
  rw [prod_pair (by omega)]
  exact mul_dvd_mul (by decide) (g_top m (by omega))

lemma Gcomp (m : ℕ) (hm : 8 ≤ m) (hc : ¬ (2*m+5).Prime) : 4 * (m+2) * (2*m+5) ∣ Gp m := by
  obtain ⟨a, ha, hab⟩ : ∃ a, a = (2*m+5).minFac ∧ a ∣ 2*m+5 := ⟨_, rfl, Nat.minFac_dvd _⟩
  obtain ⟨b, hb⟩ := hab
  have ha2 : a ^ 2 ≤ 2*m+5 := by rw [ha]; exact Nat.minFac_sq_le_self (by omega) hc
  have hap : a.Prime := by rw [ha]; exact Nat.minFac_prime (by omega)
  have ha3 : 3 ≤ a := by
    have h2 := hap.two_le
    rcases Nat.lt_or_ge 2 a with h | h
    · exact h
    · exfalso
      obtain rfl : a = 2 := by omega
      omega
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with rfl | h
    · omega
    · exact h
  have hbm : b ≤ m - 1 := by
    have : 3 * b ≤ a * b := Nat.mul_le_mul_right _ ha3
    omega
  have ham : a ≤ m - 2 := by
    by_contra h
    have : m - 1 ≤ a := by omega
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
    have : k + 7 ≤ a := by omega
    nlinarith
  refine dvd_trans ?_ (block m {2, m, m-1, m-2} (by intro a ha; simp at ha; rw [mem_range]; omega))
  rw [prod_insert (by simp; omega), prod_insert (by simp; omega), prod_pair (by omega), hb,
    show 4 * (m+2) * (a*b) = 4 * ((m+2) * (b * a)) by ring]
  exact mul_dvd_mul (by decide) (mul_dvd_mul (g_top m (by omega))
    (mul_dvd_mul (g_small _ _ hb0 hbm) (g_small _ _ hap.pos ham)))

lemma P4 : P sq 4 = X^5 - 30 * X^4 + 273 * X^3 - 820 * X^2 + 576 * X := by
  unfold P
  simp only [prod_range_succ, prod_range_zero, sq]
  norm_num
  ring

lemma p42 : p sq 4 2 = -820 ∧ p sq 4 3 = 273 := by
  unfold p
  rw [P4, show (X^5 - 30 * X^4 + 273 * X^3 - 820 * X^2 + 576 * X : ℤ[X]) =
    X^5 - C 30 * X^4 + C 273 * X^3 - C 820 * X^2 + C 576 * X^1 by simp]
  constructor <;> simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow] <;> norm_num

lemma P2 : P sq 2 = X^3 - 5 * X^2 + 4 * X := by
  unfold P
  simp only [prod_range_succ, prod_range_zero, sq]
  norm_num
  ring

lemma p21 : p sq 2 1 = 4 := by
  unfold p
  rw [P2, show (X^3 - 5 * X^2 + 4 * X : ℤ[X]) = X^3 - C 5 * X^2 + C 4 * X^1 by simp]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow]; norm_num

lemma I1 (m : ℕ) : (12 : ℤ) ∣ (Gp m : ℤ) * (m+3) * p sq (m+2) 1 := by
  rcases m with _ | _ | m
  · have : p sq (0+2) 1 = 4 := p21
    rw [this]
    simp [Gp, g]
  · refine Dvd.dvd.mul_right ?_ _
    have : Gp (0+1) = 3 := by decide
    rw [this]; norm_num
  · refine Dvd.dvd.mul_right (Dvd.dvd.mul_right ?_ _) _
    have h := block (m+2) {1, 2} (by intro a ha; simp at ha; rw [mem_range]; omega)
    rw [prod_pair (by norm_num)] at h
    have h2 : 12 ∣ g 1 * g 2 := by decide
    exact_mod_cast h2.trans h

lemma I2 (m : ℕ) : (4 * ((m:ℤ)+2) * (2*m+5)) ∣ (Gp m : ℤ) * (m+3) * A0 sq m := by
  rcases Nat.lt_or_ge m 3 with hm | hm
  · interval_cases m
    · simp [A0]
    · have h := prime_dvd 1 (by norm_num)
      have : Gp 1 = 3 := by decide
      rw [this]
      obtain ⟨r, hr⟩ := h
      rw [hr]
      exact ⟨r, by push_cast; ring⟩
    · have : Gp 2 = 60 := by decide
      have hA : A0 sq 2 = -(820 * 273 * 20) := by
        unfold A0
        simp only [sum_range_succ, sum_range_zero]
        have e0 : (range 2).erase 0 = {1} := by decide
        have e1 : (range 2).erase 1 = {0} := by decide
        rw [e0, e1, prod_singleton, prod_singleton]
        have h1 : p sq (2+2) (0+2) = -820 := p42.1
        have h2 : p sq (2+2) (2+1-0) = 273 := p42.2
        rw [h1, h2]
        norm_num [Nat.choose]
      rw [this, hA]; norm_num
  · by_cases hp : (2*m+5).Prime
    · have h1 := prime_dvd m hp
      have h2 : ((4 * (m+2) : ℕ) : ℤ) ∣ (Gp m : ℤ) := by exact_mod_cast G4 m hm
      push_cast at h1 h2
      exact mul_dvd_mul (Dvd.dvd.mul_right h2 _) h1
    · refine Dvd.dvd.mul_right (Dvd.dvd.mul_right ?_ _) _
      rcases Nat.lt_or_ge m 8 with h8 | h8
      · interval_cases m
        · exact absurd (by norm_num) hp
        · exact absurd (by norm_num) hp
        · have : (4 * (5+2) * (2*5+5)) ∣ Gp 5 := by decide
          exact_mod_cast this
        · exact absurd (by norm_num) hp
        · exact absurd (by norm_num) hp
      · exact_mod_cast Gcomp m h8 hp

lemma part_a (m : ℕ) : (2 * ∏ k ∈ Icc 1 (m+3), ((k.factorial : ℤ) * ((2 * k - 1).factorial : ℤ))) ∣
    (Matrix.of fun i j : Fin (m+3) => ((i.1 : ℤ) ^ 2 + (j.1 : ℤ) ^ 2) ^ (m+3)).det := by
  refine dvd_main sq (m+2) sq0 _ (reduce m ?_)
  rw [T_split]
  obtain ⟨r, hr⟩ := I1 m
  obtain ⟨r', hr'⟩ := I2 m
  have h6 := six m
  refine ⟨-(r * C0 m) + r', ?_⟩
  linear_combination (2 * p sq (m+2) (m+2) * C0 m) * hr + (4 * r * C0 m) * h6 + ((m:ℤ)+3) * hr'

end SunDet

open SunDet in
theorem OMA.solution : type_of% @OMA.S_oeis_a228379.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  refine ⟨?_, part_a m, ?_, part_b m⟩
  · exact pos_main SunDet.sq (m+2) sq0 (fun i => by unfold SunDet.sq; positivity)
      (fun j i hij => by
        unfold SunDet.sq
        have : (i:ℤ) < j := by exact_mod_cast hij
        have : (0:ℤ) ≤ i := by positivity
        nlinarith) (by omega)
  · exact pos_main (fun i => (i:ℤ)) (m+2) (by simp) (fun i => by positivity)
      (fun j i hij => by
        have : (i:ℤ) < j := by exact_mod_cast hij
        linarith) (by omega)
