import OMAStatements.S_oeis_a080692
import Mathlib

namespace A080692

open Filter Finset

variable (m : ℕ)

/-- rows order: 0, n-1, then 1..n-2, with n = m+2 -/
def re : Fin 2 ⊕ Fin m → Fin (m+2)
  | .inl i => if i = 0 then ⟨0, by omega⟩ else ⟨m+1, by omega⟩
  | .inr i => ⟨i.1+1, by omega⟩

lemma re_inj : Function.Injective (re m) := by
  rintro (i | i) (j | j) h
  · fin_cases i <;> fin_cases j <;> simp [re] at h ⊢
  · fin_cases i <;> simp [re] at h ⊢
    omega
  · fin_cases j <;> simp [re] at h ⊢
    omega
  · simp only [re, Fin.mk.injEq] at h
    congr 1; ext; omega

noncomputable def rowE : Fin 2 ⊕ Fin m ≃ Fin (m+2) :=
  Equiv.ofBijective (re m) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨re_inj m, by simp [add_comm]⟩)

noncomputable def colE : Fin 2 ⊕ Fin m ≃ Fin (m+2) :=
  finSumFinEquiv.trans (finCongr (add_comm 2 m))

/-- the matrix over the reals, as a function of natural indices -/
def f (i j : ℕ) : ℝ := ((min (|(i : ℤ) - (j : ℤ)|) ((i : ℤ) + 1) : ℤ) : ℝ)

/-- second-difference basis -/
noncomputable def B (i c : ℕ) : ℝ :=
  if c = 0 then i else if c = 1 then (if i = 0 then 1 else -1)
  else (if c = i + 1 then 2 else 0) - (if c = 2 * i + 2 then 1 else 0)

noncomputable def S (j c : ℕ) : ℝ := if j = 0 then 1 else ((c + 1 - j : ℕ) : ℝ)

lemma BS (n i c : ℕ) (hc : c < n) (hi : i + 1 < n ∨ i + 1 = n) :
    ∑ j ∈ range n, B i j * S j c = f i c := by
  have e : ∀ j, B i j * S j c = (if j = 0 then (i : ℝ) else 0) +
      (if j = 1 then (if i = 0 then 1 else -1) * (c : ℝ) else 0) +
      (if j = i + 1 then (if 2 ≤ i + 1 then 2 * ((c - i : ℕ) : ℝ) else 0) else 0) -
      (if j = 2 * i + 2 then ((c - (2 * i + 1) : ℕ) : ℝ) else 0) := by
    intro j
    rcases j with _ | _ | j
    · simp [B, S]
    · by_cases hi0 : i = 0
      · subst hi0; simp [B, S]
      · simp [B, S, hi0, Ne.symm hi0]
    · simp only [B, S]
      have a1 : j + 1 + 1 ≠ 0 := by omega
      have a2 : j + 1 + 1 ≠ 1 := by omega
      simp only [a1, a2, if_false, zero_add, add_zero]
      by_cases h1 : j + 1 + 1 = i + 1
      · have h2 : j + 1 + 1 ≠ 2 * i + 2 := by omega
        rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2, if_pos (by omega),
          show c + 1 - (j+1+1) = c - i by omega]
        ring
      · by_cases h2 : j + 1 + 1 = 2 * i + 2
        · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2,
            show c + 1 - (j+1+1) = c - (2*i+1) by omega]
          ring
        · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; ring
  simp only [e]
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib]
  simp only [sum_ite_eq', mem_range]
  have hn : 0 < n := by omega
  rw [if_pos hn]
  have t1 : (if 1 < n then (if i = 0 then (1:ℝ) else -1) * (c : ℝ) else 0) =
      (if i = 0 then (1:ℝ) else -1) * (c : ℝ) := by
    split_ifs with h
    · rfl
    · rfl
    · have : c = 0 := by omega
      simp [this]
    · have : c = 0 := by omega
      simp [this]
  have t2 : (if i + 1 < n then (if 2 ≤ i + 1 then 2 * ((c - i : ℕ) : ℝ) else 0) else 0) =
      (if 2 ≤ i + 1 then 2 * ((c - i : ℕ) : ℝ) else 0) := by
    split_ifs with h h'
    · rfl
    · rfl
    · have : c - i = 0 := by omega
      simp [this]
    · rfl
  have t3 : (if 2 * i + 2 < n then ((c - (2 * i + 1) : ℕ) : ℝ) else 0) =
      ((c - (2 * i + 1) : ℕ) : ℝ) := by
    split_ifs with h
    · rfl
    · have : c - (2*i+1) = 0 := by omega
      simp [this]
  rw [t1, t2, t3]
  unfold f
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rcases Nat.eq_zero_or_pos c with rfl | hc0
    · simp
    · have : min (|((0:ℕ):ℤ) - (c:ℤ)|) (((0:ℕ):ℤ) + 1) = 1 := by
        rw [abs_of_nonpos (by push_cast; omega)]; push_cast; omega
      rw [this]
      simp only [if_true]
      rw [if_neg (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
  · rw [if_neg (by omega), if_pos (by omega)]
    rcases le_total c i with h | h
    · have : min (|(i:ℤ) - (c:ℤ)|) ((i:ℤ) + 1) = (i:ℤ) - c := by
        rw [abs_of_nonneg (by omega)]; omega
      rw [this, show c - i = 0 by omega, show c - (2*i+1) = 0 by omega]
      push_cast; ring
    · rcases le_total c (2*i+1) with h' | h'
      · have : min (|(i:ℤ) - (c:ℤ)|) ((i:ℤ) + 1) = (c:ℤ) - i := by
          rw [abs_of_nonpos (by omega)]; omega
        rw [this, show c - (2*i+1) = 0 by omega, Nat.cast_sub h]
        push_cast; ring
      · have : min (|(i:ℤ) - (c:ℤ)|) ((i:ℤ) + 1) = (i:ℤ) + 1 := by
          rw [abs_of_nonpos (by omega)]; omega
        rw [this, Nat.cast_sub h, Nat.cast_sub h']
        push_cast; ring

open Classical in
/-- weights -/
noncomputable def w (i : ℕ) : ℝ := if ∃ k, i + 1 = 2 ^ k then 1 / ((i : ℝ) + 1) else 0

lemma w_odd (i : ℕ) : 2 * w (2 * i + 1) = w i := by
  unfold w
  by_cases h : ∃ k, i + 1 = 2 ^ k
  · rw [if_pos h, if_pos]
    · push_cast
      have : (i : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (2 * (i:ℝ) + 1 + 1) ≠ 0 := by positivity
      field_simp
      ring
    · obtain ⟨k, hk⟩ := h
      exact ⟨k+1, by rw [pow_succ]; omega⟩
  · rw [if_neg h, if_neg, mul_zero]
    rintro ⟨k, hk⟩
    rcases k with _ | k
    · simp at hk
    · exact h ⟨k, by rw [pow_succ] at hk; omega⟩

lemma w_even (i : ℕ) : w (2 * i + 2) = 0 := by
  unfold w
  rw [if_neg]
  rintro ⟨k, hk⟩
  rcases k with _ | k
  · simp at hk
  · rw [pow_succ] at hk; omega

lemma w0 : w 0 = 1 := by
  unfold w; rw [if_pos ⟨0, by norm_num⟩]; norm_num

lemma wB (n c : ℕ) (hc : 2 ≤ c) (hcn : c < n) : ∑ i ∈ range n, w i * B i c = 0 := by
  have e : ∀ i, w i * B i c = (if i = c - 1 then 2 * w i else 0) -
      (if i = (c - 2) / 2 then (if c = 2 * i + 2 then w i else 0) else 0) := by
    intro i
    unfold B
    rw [if_neg (by omega), if_neg (by omega)]
    have h1 : (c = i + 1) ↔ (i = c - 1) := by omega
    by_cases h2 : c = 2 * i + 2
    · have h3 : i = (c-2)/2 := by omega
      simp only [h1, if_pos h2, if_pos h3]
      split_ifs <;> ring
    · simp only [h1, if_neg h2, ite_self]
      split_ifs <;> ring
  simp only [e]
  rw [sum_sub_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_range.2 (by omega)),
    if_pos (mem_range.2 (by omega))]
  rcases Nat.even_or_odd' c with ⟨d, rfl | rfl⟩
  · obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
    rw [show 2 * (t+1) - 1 = 2 * t + 1 by omega, show (2 * (t+1) - 2)/2 = t by omega, w_odd,
      if_pos (by ring), sub_self]
  · obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
    rw [show 2 * (t+1) + 1 - 1 = 2 * t + 2 by omega, w_even, if_neg (by omega)]
    simp

lemma sum_w (K : ℕ) (hK : ¬ K = 0) (g : ℕ → ℝ) :
    ∑ i ∈ range (2 ^ K + 1), w i * g i =
      ∑ k ∈ range (K+1), (1 / 2 ^ k) * g (2 ^ k - 1) := by
  classical
  have key : ∀ N, 0 < N → ∑ i ∈ range N, w i * g i =
      ∑ k ∈ (range N).filter (fun k => 2 ^ k ≤ N), (1 / 2 ^ k) * g (2 ^ k - 1) := by
    intro N hN
    have : ∑ i ∈ range N, w i * g i =
        ∑ i ∈ (range N).filter (fun i => ∃ k, i + 1 = 2 ^ k), w i * g i := by
      symm
      apply sum_filter_of_ne
      intro i hi h
      by_contra hc
      apply h
      simp [w, hc]
    rw [this]
    symm
    refine sum_bij (fun k _ => 2 ^ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_filter, mem_range] at hk ⊢
      have : 0 < 2 ^ k := by positivity
      exact ⟨by omega, k, by omega⟩
    · intro a ha b hb h
      have h1 : 0 < 2 ^ a := by positivity
      have h2 : 0 < 2 ^ b := by positivity
      exact Nat.pow_right_injective le_rfl (show 2 ^ a = 2 ^ b by
        have : 2 ^ a - 1 = 2 ^ b - 1 := h
        omega)
    · intro i hi
      simp only [mem_filter, mem_range] at hi
      obtain ⟨hi, k, hk⟩ := hi
      refine ⟨k, ?_, by omega⟩
      simp only [mem_filter, mem_range]
      have : k < 2 ^ k := Nat.lt_two_pow_self
      exact ⟨by omega, by omega⟩
    · intro k hk
      have h1 : 0 < 2 ^ k := by positivity
      unfold w
      rw [if_pos ⟨k, by omega⟩, Nat.cast_sub h1]
      push_cast
      rw [sub_add_cancel]
  rw [key _ (by positivity)]
  · congr 1
    ext k
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨-, h⟩
      by_contra hc
      have h1 : 2 ^ (K+1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ≤ 2 ^ K := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at h1
      omega
    · intro h
      have h1 : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : k < 2 ^ k := Nat.lt_two_pow_self
      omega

lemma sum_two (K : ℕ) : ∑ k ∈ range (K+1), (1 / (2:ℝ) ^ k) = 2 - 1 / 2 ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih => rw [sum_range_succ, ih, pow_succ]; field_simp; ring

lemma wB0 (K : ℕ) (hK : 0 < K) :
    ∑ i ∈ range (2 ^ K + 1), w i * B i 0 = K - 1 + 1 / 2 ^ K := by
  rw [sum_w _ (by omega)]
  have : ∀ k ∈ range (K+1), (1 / (2:ℝ) ^ k) * B (2 ^ k - 1) 0 = 1 - 1 / 2 ^ k := by
    intro k _
    have h1 : 0 < 2 ^ k := by positivity
    simp only [B, if_true]
    rw [Nat.cast_sub h1]
    push_cast
    field_simp
  rw [sum_congr rfl this, sum_sub_distrib, sum_two]
  simp
  ring

lemma wB1 (K : ℕ) (hK : 0 < K) :
    ∑ i ∈ range (2 ^ K + 1), w i * B i 1 = 1 / 2 ^ K := by
  rw [sum_w _ (by omega), sum_range_succ']
  have : ∀ k ∈ range K, (1 / (2:ℝ) ^ (k+1)) * B (2 ^ (k+1) - 1) 1 = - (1 / 2 ^ (k+1)) := by
    intro k _
    have h1 : 2 ≤ 2 ^ (k+1) := by rw [pow_succ]; have : 0 < 2 ^ k := by positivity
                                  omega
    unfold B
    rw [if_neg (by norm_num), if_pos rfl, if_neg (by omega)]
    ring
  rw [sum_congr rfl this, sum_neg_distrib]
  have h2 := sum_two K
  rw [sum_range_succ'] at h2
  simp [B] at h2 ⊢
  linarith

lemma det_eq (K m : ℕ) (hK : 0 < K) (hm : m + 2 = 2 ^ K + 1) :
    |(Matrix.of fun i j : Fin (m+2) => f i.1 j.1).det| = 2 ^ m * (K + 1 / 2 ^ K) := by
  have h1 : (Matrix.of fun i j : Fin (m+2) => f i.1 j.1) =
      (Matrix.of fun i j : Fin (m+2) => B i.1 j.1) * (Matrix.of fun i j : Fin (m+2) => S i.1 j.1) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k => B i.1 k * S k j.1) (m+2), BS _ _ _ j.2 (by omega)]
  have hS : (Matrix.of fun i j : Fin (m+2) => S i.1 j.1).det = 1 := by
    rw [Matrix.det_of_upperTriangular]
    · apply prod_eq_one
      intro i _
      simp only [Matrix.of_apply, S]
      split_ifs with h
      · rfl
      · rw [show i.1 + 1 - i.1 = 1 by omega]; norm_num
    · intro i j hij
      have hij' : j.1 < i.1 := hij
      simp only [Matrix.of_apply, S]
      rw [if_neg (by omega), show j.1 + 1 - i.1 = 0 by omega]; norm_num
  let Q : Matrix (Fin (m+2)) (Fin (m+2)) ℝ :=
    Matrix.of fun i j => if i.1 = 0 then w j.1 else if i = j then 1 else 0
  have hQ : Q.det = 1 := by
    rw [Matrix.det_of_upperTriangular]
    · apply prod_eq_one
      intro i _
      simp only [Q, Matrix.of_apply]
      split_ifs with h
      · rw [h, w0]
      · rfl
    · intro i j hij
      have hij' : j.1 < i.1 := hij
      simp only [Q, Matrix.of_apply]
      rw [if_neg (by omega), if_neg (by intro h; rw [h] at hij'; omega)]
  have h2 : (Q * (Matrix.of fun i j : Fin (m+2) => B i.1 j.1)).det =
      (Matrix.of fun i j : Fin (m+2) => f i.1 j.1).det := by
    rw [h1, Matrix.det_mul, Matrix.det_mul, hQ, hS, one_mul, mul_one]
  rw [← h2, ← Matrix.abs_det_submatrix_equiv_equiv (rowE m) (colE m)]
  have ent0 : ∀ (i j : Fin (m+2)), i.1 = 0 →
      (Q * (Matrix.of fun i j : Fin (m+2) => B i.1 j.1)) i j =
      ∑ k ∈ range (2 ^ K + 1), w k * B k j.1 := by
    intro i j hi
    rw [Matrix.mul_apply]
    simp only [Q, Matrix.of_apply, if_pos hi]
    rw [Fin.sum_univ_eq_sum_range (fun k => w k * B k j.1) (m+2), ← hm]
  have ent : ∀ (i j : Fin (m+2)), i.1 ≠ 0 →
      (Q * (Matrix.of fun i j : Fin (m+2) => B i.1 j.1)) i j = B i.1 j.1 := by
    intro i j hi
    rw [Matrix.mul_apply]
    simp only [Q, Matrix.of_apply, if_neg hi, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  set R := Q * (Matrix.of fun i j : Fin (m+2) => B i.1 j.1) with hR
  have r0 : (rowE m (Sum.inl 0)).1 = 0 := by simp [rowE, re]
  have r1 : (rowE m (Sum.inl 1)).1 = m + 1 := by simp [rowE, re]
  have rr : ∀ i : Fin m, (rowE m (Sum.inr i)).1 = i.1 + 1 := by intro i; simp [rowE, re]
  have c0 : (colE m (Sum.inl 0)).1 = 0 := by simp [colE]
  have c1 : (colE m (Sum.inl 1)).1 = 1 := by simp [colE]
  have cr : ∀ i : Fin m, (colE m (Sum.inr i)).1 = i.1 + 2 := by
    intro i; simp [colE, add_comm]
  have h3 : R.submatrix (rowE m) (colE m) = Matrix.fromBlocks
      !![(K:ℝ) - 1 + 1 / 2 ^ K, 1 / 2 ^ K; (m:ℝ) + 1, -1] 0
      (Matrix.of fun i j => B (i.1+1) (colE m (Sum.inl j)).1)
      (Matrix.of fun i j : Fin m => B (i.1+1) (j.1+2)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j
      · simp only [Matrix.submatrix_apply, Fin.zero_eta, Matrix.fromBlocks_apply₁₁]
        rw [ent0 _ _ r0, c0, wB0 K hK]; simp
      · simp only [Matrix.submatrix_apply, Fin.zero_eta, Fin.mk_one, Matrix.fromBlocks_apply₁₁]
        rw [ent0 _ _ r0, c1, wB1 K hK]; simp
      · simp only [Matrix.submatrix_apply, Fin.zero_eta, Fin.mk_one, Matrix.fromBlocks_apply₁₁]
        rw [ent _ _ (by omega), c0, r1]; simp [B]
      · simp only [Matrix.submatrix_apply, Fin.mk_one, Matrix.fromBlocks_apply₁₁]
        rw [ent _ _ (by omega), c1, r1]; simp [B]
    · fin_cases i
      · simp only [Matrix.submatrix_apply, Fin.zero_eta, Matrix.fromBlocks_apply₁₂]
        rw [ent0 _ _ r0, cr, wB _ _ (by omega) (by omega)]; simp
      · simp only [Matrix.submatrix_apply, Fin.mk_one, Matrix.fromBlocks_apply₁₂]
        rw [ent _ _ (by omega), cr, r1]
        unfold B
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        simp
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
      rw [ent _ _ (by rw [rr]; omega), rr]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
      rw [ent _ _ (by rw [rr]; omega), rr, cr]
  rw [h3, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two_of]
  have h4 : (Matrix.of fun i j : Fin m => B (i.1+1) (j.1+2)).det = 2 ^ m := by
    rw [Matrix.det_of_upperTriangular]
    · simp only [Matrix.of_apply]
      rw [prod_congr rfl (g := fun _ => (2:ℝ))]
      · simp
      · intro i _
        unfold B
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), sub_zero]
    · intro i j hij
      have hij' : j.1 < i.1 := hij
      simp only [Matrix.of_apply]
      unfold B
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_zero]
  have hm' : (m:ℝ) + 1 = 2 ^ K := by
    have : m + 1 = 2 ^ K := by omega
    exact_mod_cast this
  rw [h4, hm']
  have hp : (0:ℝ) < 2 ^ K := by positivity
  have : ((K:ℝ) - 1 + 1 / 2 ^ K) * -1 - 1 / 2 ^ K * 2 ^ K = -(K + 1 / 2 ^ K) := by
    field_simp; ring
  rw [this, abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), mul_comm]

lemma abs_a (K : ℕ) (hK : 0 < K) :
    |((OMA.S_oeis_a080692.a (2 ^ K + 1) : ℤ) : ℝ)| = 2 ^ (2 ^ K - 1) * (K + 1 / 2 ^ K) := by
  obtain ⟨m, hm⟩ : ∃ m, m + 2 = 2 ^ K + 1 := ⟨2 ^ K - 1, by
    have : 0 < 2 ^ K := by positivity
    omega⟩
  have h := det_eq K m hK hm
  rw [← hm, show 2 ^ K - 1 = m by omega]
  rw [← h]
  unfold OMA.S_oeis_a080692.a
  push_cast
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rfl

open Filter in
lemma core (u : ℕ → ℝ) (γ : ℝ)
    (hu : ∀ K : ℕ, 0 < K → |u (2 ^ K + 1)| = 2 ^ (2 ^ K - 1) * (K + 1 / 2 ^ K))
    (h : Tendsto (fun n : ℕ => u n / ((2 : ℝ) ^ (n - 1) *
      ((1 / Real.sqrt 2) * (Real.log (n : ℝ) + γ) - 1))) atTop (nhds 1)) : False := by
  have hs : Tendsto (fun K : ℕ => 2 ^ K + 1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun K => by
      have : K < 2 ^ K := Nat.lt_two_pow_self
      simp only [id]; omega) tendsto_id
  have h1 := (h.comp hs).abs
  rw [abs_one] at h1
  have hlog : Tendsto (fun K : ℕ => Real.log ((2:ℝ) ^ K + 1) / K) atTop (nhds (Real.log 2)) := by
    have e1 : Tendsto (fun K : ℕ => Real.log 2 + Real.log (1 + 1 / 2 ^ K) / K) atTop
        (nhds (Real.log 2 + 0)) := by
      refine tendsto_const_nhds.add ?_
      have i1 : Tendsto (fun K : ℕ => Real.log 2 / (K : ℝ)) atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      refine squeeze_zero (fun K => ?_) (fun K => ?_) i1
      · have : (0:ℝ) ≤ 1 / 2 ^ K := by positivity
        exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
      · have : (1:ℝ) / 2 ^ K ≤ 1 := by
          rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
        have h0 : (0:ℝ) ≤ 1 / 2 ^ K := by positivity
        exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith))
          (by positivity)
    rw [add_zero] at e1
    refine e1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have hK' : (K:ℝ) ≠ 0 := by positivity
    have hp : (0:ℝ) < 2 ^ K := by positivity
    have : (2:ℝ) ^ K + 1 = 2 ^ K * (1 + 1 / 2 ^ K) := by field_simp
    rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    field_simp
  have hnum : Tendsto (fun K : ℕ => (1:ℝ) + (1 / 2 ^ K) / K) atTop (nhds (1 + 0)) := by
    refine tendsto_const_nhds.add ?_
    have i1 : Tendsto (fun K : ℕ => 1 / (K : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero (fun K => by positivity) (fun K => ?_) i1
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hden : Tendsto (fun K : ℕ => |2 * ((1 / Real.sqrt 2) * (Real.log ((2:ℝ) ^ K + 1) / K) +
      ((1 / Real.sqrt 2) * γ - 1) / K)|) atTop
      (nhds |2 * ((1 / Real.sqrt 2) * Real.log 2 + 0)|) :=
    (((hlog.const_mul _).add (tendsto_const_div_atTop_nhds_zero_nat _)).const_mul 2).abs
  have hne : |2 * ((1 / Real.sqrt 2) * Real.log 2 + 0)| ≠ 0 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hq := hnum.div hden hne
  have hlim : Tendsto (fun K : ℕ => ((1:ℝ) + (1 / 2 ^ K) / K) /
      |2 * ((1 / Real.sqrt 2) * (Real.log ((2:ℝ) ^ K + 1) / K) +
      ((1 / Real.sqrt 2) * γ - 1) / K)|) atTop (nhds 1) := by
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have hK' : (0:ℝ) < K := by positivity
    simp only [Function.comp]
    rw [abs_div, hu K hK, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 ^ (2 ^ K + 1 - 1))]
    have hp : 2 ^ K + 1 - 1 = (2 ^ K - 1) + 1 := by
      have : 0 < 2 ^ K := by positivity
      omega
    rw [hp, pow_succ]
    push_cast
    set L := Real.log ((2:ℝ) ^ K + 1)
    have e1 : (1 / Real.sqrt 2) * (L + γ) - 1 =
        K * ((1 / Real.sqrt 2) * (L / K) + ((1 / Real.sqrt 2) * γ - 1) / K) := by
      field_simp
      ring
    rw [e1, abs_mul, abs_mul, abs_of_pos hK', abs_of_pos (by norm_num : (0:ℝ) < 2)]
    set D := |(1 / Real.sqrt 2) * (L / K) + ((1 / Real.sqrt 2) * γ - 1) / K|
    have hpp : (0:ℝ) < 2 ^ (2 ^ K - 1) := by positivity
    rw [show (K:ℝ) + 1 / 2 ^ K = K * (1 + (1 / 2 ^ K) / K) by field_simp]
    rw [show (2:ℝ) ^ (2 ^ K - 1) * (K * (1 + (1 / 2 ^ K) / K)) =
      (2 ^ (2 ^ K - 1) * K) * (1 + (1 / 2 ^ K) / K) by ring,
      show (2:ℝ) ^ (2 ^ K - 1) * 2 * (K * D) = (2 ^ (2 ^ K - 1) * K) * (2 * D) by ring,
      mul_div_mul_left _ _ (by positivity)]
  have heq := tendsto_nhds_unique hq hlim
  rw [add_zero] at hne
  rw [add_zero, add_zero, div_eq_one_iff_eq hne] at heq
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2 := Real.log_two_lt_d9
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  rw [abs_of_pos (by positivity)] at heq
  field_simp at heq
  nlinarith

end A080692

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a080692.main) := fun h =>
  A080692.core (fun n => ((OMA.S_oeis_a080692.a n : ℤ) : ℝ)) _ A080692.abs_a h
