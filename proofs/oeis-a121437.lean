import OMAStatements.S_oeis_a121437
import Mathlib

/-!
Proof of Benedict Irwin's nested-sum conjecture in OEIS A121437.

Write c k = k(k+1)/2 + 2, so A122177(n, k) = C(c k + (n-k), n-k) and c (k+1) = c k + k + 1.
Let `D k r a` be the nested sum with r levels, outer bound a and level offsets starting at k:
`D k 0 a = 1`, `D k (r+1) a = Sum_{i < a} D (k+1) r (i + 1 + k)`.
We show that the inverse of the triangle is `T n k = (-1)^(n-k) * D k (n-k) (c k + 1)`.
With `W m a = C(a+m-1, m)` (so A122177(k, j) = W (k-j) (c j + 1)), the entry (n, j) of
T * A122177 is `Phi j (n-j) (c j + 1)`, where
`Phi j L a = Sum_{m <= L} (-1)^(L-m) W m a D (j+m) (L-m) (a + c(j+m) - c j)`.
For L >= 1, `Phi j L 0 = 0`, and `Phi j L (a+1) = Phi j L a` because the Pascal rules
`W (m+1) (a+1) = W (m+1) a + W m (a+1)` and
`D k (r+1) (a+1) = D k (r+1) a + D (k+1) r (a+1+k)` make the difference telescope.
Finally the nested sums of the statement are `L r s a = D s (r+2) a`, and c 1 + 1 = 4.
-/

namespace OMA.A121437Proof

open OMA.S_oeis_a121437 Finset

def c (k : ℕ) : ℕ := k * (k + 1) / 2 + 2

theorem c_succ (k : ℕ) : c (k + 1) = c k + k + 1 := by
  unfold c
  have : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
  ring

theorem c_le (j : ℕ) : ∀ m, c j ≤ c (j + m) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih => rw [← add_assoc, c_succ]; omega

def D : ℕ → ℕ → ℕ → ℕ
  | _, 0, _ => 1
  | k, r + 1, a => ∑ i ∈ range a, D (k + 1) r (i + 1 + k)

theorem D_succ (k r a : ℕ) : D k (r + 1) (a + 1) = D k (r + 1) a + D (k + 1) r (a + 1 + k) := by
  simp only [D]
  rw [sum_range_succ]

theorem D_zero_bound (k r : ℕ) : D k (r + 1) 0 = 0 := by
  simp [D]

def W (m a : ℕ) : ℕ := (a + m - 1).choose m

theorem W_zero_m (a : ℕ) : W 0 a = 1 := by simp [W]

theorem W_zero_a (m : ℕ) : W (m + 1) 0 = 0 := by
  unfold W
  apply Nat.choose_eq_zero_of_lt
  omega

theorem W_pascal (m a : ℕ) : W (m + 1) (a + 1) = W (m + 1) a + W m (a + 1) := by
  unfold W
  rw [show a + 1 + (m + 1) - 1 = (a + m) + 1 by omega, Nat.choose_succ_succ',
    show a + (m + 1) - 1 = a + m by omega, show a + 1 + m - 1 = a + m by omega]
  ring

def E (j m : ℕ) : ℕ := c (j + m) - c j

theorem E_succ (j m : ℕ) : E j (m + 1) = E j m + (j + m) + 1 := by
  unfold E
  have h1 := c_le j m
  rw [← add_assoc, c_succ]
  omega

def term (j L a m : ℕ) : ℚ := (-1) ^ (L - m) * (W m a : ℚ) * (D (j + m) (L - m) (a + E j m) : ℚ)

def Phi (j L a : ℕ) : ℚ := ∑ m ∈ range (L + 1), term j L a m

theorem Phi_zero (j L : ℕ) (hL : 1 ≤ L) : Phi j L 0 = 0 := by
  unfold Phi
  apply sum_eq_zero
  intro m hm
  unfold term
  cases m with
  | zero =>
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    simp [E, D_zero_bound]
  | succ m => simp [W_zero_a]

/-- The quantity that telescopes. -/
def Y (j L' a m : ℕ) : ℚ := (W m (a + 1) : ℚ) * (D (j + m + 1) (L' - m) (a + E j (m + 1)) : ℚ)

theorem diff_first (j L' a : ℕ) :
    term j (L' + 1) (a + 1) 0 - term j (L' + 1) a 0 = (-1) ^ (L' + 1) * Y j L' a 0 := by
  have hE0 : E j 0 = 0 := by simp [E]
  have hE1 : E j (0 + 1) = j + 1 := by rw [E_succ, hE0]; ring
  unfold term Y
  rw [hE0, hE1, show L' + 1 - 0 = L' + 1 from rfl, show L' - 0 = L' from rfl,
    show a + 1 + 0 = a + 1 from rfl, show a + 0 = a from rfl, D_succ, W_zero_m, W_zero_m,
    show j + 0 = j from rfl, show a + (j + 1) = a + 1 + j by ring]
  push_cast
  ring

theorem diff_mid (j L' a m' : ℕ) (h : m' < L') :
    term j (L' + 1) (a + 1) (m' + 1) - term j (L' + 1) a (m' + 1)
      = (-1) ^ (L' - m') * (Y j L' a m' + Y j L' a (m' + 1)) := by
  obtain ⟨r, hr⟩ : ∃ r, L' - m' = r + 1 := ⟨L' - m' - 1, by omega⟩
  have hs : L' + 1 - (m' + 1) = r + 1 := by omega
  have hs2 : L' - (m' + 1) = r := by omega
  have hE : E j (m' + 1 + 1) = E j (m' + 1) + (j + m' + 1) + 1 := by
    rw [E_succ]; ring_nf
  have hD : D (j + m' + 1) (r + 1) (a + 1 + E j (m' + 1))
      = D (j + m' + 1) (r + 1) (a + E j (m' + 1)) + D (j + m' + 1 + 1) r (a + E j (m' + 1 + 1)) := by
    rw [show a + 1 + E j (m' + 1) = a + E j (m' + 1) + 1 by ring, D_succ, hE]
    congr 2
    ring
  unfold term Y
  rw [hs, hs2, hr, show j + (m' + 1) = j + m' + 1 by ring, hD, W_pascal]
  push_cast
  ring

theorem diff_last (j L' a : ℕ) :
    term j (L' + 1) (a + 1) (L' + 1) - term j (L' + 1) a (L' + 1) = Y j L' a L' := by
  unfold term Y
  rw [Nat.sub_self, Nat.sub_self, W_pascal]
  simp only [D, pow_zero, one_mul, Nat.cast_one, mul_one]
  push_cast
  ring

theorem telescope (Y : ℕ → ℚ) : ∀ L', (∑ m ∈ range L', (-1 : ℚ) ^ (L' - m) * (Y m + Y (m + 1)))
    = (-1) ^ L' * Y 0 - Y L' := by
  intro L'
  induction L' with
  | zero => simp
  | succ L' ih =>
    rw [sum_range_succ]
    have : ∀ m ∈ range L', (-1 : ℚ) ^ (L' + 1 - m) * (Y m + Y (m + 1))
        = -((-1) ^ (L' - m) * (Y m + Y (m + 1))) := by
      intro m hm
      rw [mem_range] at hm
      rw [show L' + 1 - m = (L' - m) + 1 by omega, pow_succ]
      ring
    rw [sum_congr rfl this, sum_neg_distrib, ih, show L' + 1 - L' = 1 by omega]
    ring

theorem Phi_step (j L' a : ℕ) : Phi j (L' + 1) (a + 1) = Phi j (L' + 1) a := by
  have key : Phi j (L' + 1) (a + 1) - Phi j (L' + 1) a = 0 := by
    unfold Phi
    rw [← sum_sub_distrib, sum_range_succ', sum_range_succ, diff_first, diff_last]
    have hmid : ∀ m ∈ range L', term j (L' + 1) (a + 1) (m + 1) - term j (L' + 1) a (m + 1)
        = (-1) ^ (L' - m) * (Y j L' a m + Y j L' a (m + 1)) := by
      intro m hm
      rw [mem_range] at hm
      exact diff_mid j L' a m hm
    rw [sum_congr rfl hmid, telescope (Y j L' a), pow_succ]
    ring
  linarith

theorem Phi_eq_zero (j L' : ℕ) : ∀ a, Phi j (L' + 1) a = 0 := by
  intro a
  induction a with
  | zero => exact Phi_zero j (L' + 1) (by omega)
  | succ a ih => rw [Phi_step, ih]

theorem Phi_L_zero (j a : ℕ) : Phi j 0 a = 1 := by
  simp [Phi, term, W_zero_m, D]

/-! ## The inverse matrix -/

def Tf (n k : ℕ) : ℚ := if k ≤ n then (-1) ^ (n - k) * (D k (n - k) (c k + 1) : ℚ) else 0

theorem A_eq (k j : ℕ) : A122177 k j = if j ≤ k then (W (k - j) (c j + 1) : ℚ) else 0 := by
  unfold A122177 W c
  split_ifs with h
  · congr 2
    omega
  · rfl

theorem prod_entry (N n j : ℕ) (hn : n ≤ N) :
    (∑ k ∈ range (N + 1), Tf n k * A122177 k j) = if n = j then 1 else 0 := by
  by_cases hjn : j ≤ n
  · have hsub : Ico j (n + 1) ⊆ range (N + 1) := by
      intro x hx; rw [mem_Ico] at hx; rw [mem_range]; omega
    rw [← sum_subset hsub]
    · rw [sum_Ico_eq_sum_range]
      have hP : (∑ k ∈ range (n + 1 - j), Tf n (j + k) * A122177 (j + k) j) = Phi j (n - j) (c j + 1) := by
        unfold Phi
        rw [show n + 1 - j = n - j + 1 by omega]
        apply sum_congr rfl
        intro m hm
        rw [mem_range] at hm
        unfold Tf term
        rw [A_eq, if_pos (by omega), if_pos (by omega)]
        have h1 : n - (j + m) = n - j - m := by omega
        have h2 : j + m - j = m := by omega
        have h3 : c (j + m) + 1 = c j + 1 + E j m := by
          unfold E; have := c_le j m; omega
        rw [h1, h2, h3]
        ring
      rw [hP]
      rcases Nat.eq_or_lt_of_le hjn with h | h
      · subst h; rw [Nat.sub_self, Phi_L_zero, if_pos rfl]
      · obtain ⟨L', hL'⟩ : ∃ L', n - j = L' + 1 := ⟨n - j - 1, by omega⟩
        rw [hL', Phi_eq_zero, if_neg (by omega)]
    · intro x _ hx
      rw [mem_Ico] at hx
      unfold Tf
      rw [A_eq]
      by_cases h1 : x ≤ n <;> by_cases h2 : j ≤ x <;> simp [h1, h2] <;> omega
  · rw [if_neg (by omega)]
    apply sum_eq_zero
    intro k _
    unfold Tf
    rw [A_eq]
    by_cases h1 : k ≤ n <;> by_cases h2 : j ≤ k <;> simp [h1, h2] <;> omega

theorem inv_eq (N : ℕ) : (Mat N)⁻¹ = Matrix.of (fun i k : Fin (N + 1) => Tf i k) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Mat, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k => Tf i k * A122177 k j) (N + 1)]
  rw [prod_entry N i j (by omega)]
  simp [Fin.ext_iff]

theorem T_eq (n k : ℕ) (h : k ≤ n) : T n k = Tf n k := by
  unfold T
  rw [dif_pos h, inv_eq]
  rfl

/-! ## The nested sums -/

theorem sum_Icc_one (f : ℕ → ℕ) : ∀ a, (∑ i ∈ Icc 1 a, f i) = ∑ i ∈ range a, f (i + 1) := by
  intro a
  induction a with
  | zero => simp
  | succ a ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

theorem D_one (k b : ℕ) : D k 1 b = b := by simp [D]

theorem L_eq : ∀ r s a, L r s a = D s (r + 2) a := by
  intro r
  induction r with
  | zero =>
    intro s a
    simp only [L, D]
    rw [sum_Icc_one]
    apply sum_congr rfl
    intro i _
    simp only [sum_const, card_range, smul_eq_mul, mul_one]
    try ring
  | succ r ih =>
    intro s a
    simp only [L]
    rw [sum_Icc_one]
    show _ = ∑ i ∈ range a, D (s + 1) (r + 2) (i + 1 + s)
    apply sum_congr rfl
    intro i _
    rw [ih]

end OMA.A121437Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a121437.main := by
  intro d hd
  rw [OMA.A121437Proof.T_eq _ _ (by omega)]
  unfold OMA.A121437Proof.Tf
  rw [if_pos (by omega), OMA.A121437Proof.L_eq, show d - 1 + 2 = d + 2 - 1 by omega,
    show d + 2 - 1 = d + 1 by omega]
  rfl
