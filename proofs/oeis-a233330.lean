import OMAStatements.S_oeis_a233330
import Mathlib

theorem OMA.four_sum {ι : Type} [Fintype ι] (u v : ι → ι → ℤ) :
    ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        (1 - u d a - v a b - u b c - v c d + u d a * u b c + v a b * v c d)
      = (Fintype.card ι : ℤ) ^ 4 - 2 * (Fintype.card ι : ℤ) ^ 2 * (∑ x : ι, ∑ y : ι, u x y)
        - 2 * (Fintype.card ι : ℤ) ^ 2 * (∑ x : ι, ∑ y : ι, v x y)
        + (∑ x : ι, ∑ y : ι, u x y) ^ 2 + (∑ x : ι, ∑ y : ι, v x y) ^ 2 := by
  have hc : ∑ a : ι, ∑ d : ι, u d a = ∑ x : ι, ∑ y : ι, u x y := Finset.sum_comm
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.sum_mul]
  rw [hc]
  ring

theorem OMA.pt (N k L : ℕ) (h : N ≤ k + L + 2) (a b c d : Fin N) :
    (if a.val ≤ d.val + k ∧ b.val ≤ a.val + L ∧ c.val ≤ b.val + k ∧ d.val ≤ c.val + L
      then (1 : ℤ) else 0)
    = 1 - (if d.val + k < a.val then (1 : ℤ) else 0) - (if a.val + L < b.val then (1 : ℤ) else 0)
        - (if b.val + k < c.val then (1 : ℤ) else 0) - (if c.val + L < d.val then (1 : ℤ) else 0)
        + (if d.val + k < a.val then (1 : ℤ) else 0) * (if b.val + k < c.val then (1 : ℤ) else 0)
        + (if a.val + L < b.val then (1 : ℤ) else 0) * (if c.val + L < d.val then (1 : ℤ) else 0) := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  split_ifs <;> omega

def OMA.R (N j : ℕ) : ℤ :=
  ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, if x + j < y then (1 : ℤ) else 0

theorem OMA.U_range (N j : ℕ) :
    (∑ x : Fin N, ∑ y : Fin N, if x.val + j < y.val then (1 : ℤ) else 0) = OMA.R N j := by
  unfold OMA.R
  rw [← Fin.sum_univ_eq_sum_range
    (fun x => ∑ y ∈ Finset.range N, if x + j < y then (1 : ℤ) else 0) N]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Fin.sum_univ_eq_sum_range (fun y => if x.val + j < y then (1 : ℤ) else 0) N]

theorem OMA.key (N k L : ℕ) (h : N ≤ k + L + 2) :
    (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
      (if a.val ≤ d.val + k ∧ b.val ≤ a.val + L ∧ c.val ≤ b.val + k ∧ d.val ≤ c.val + L
        then (1 : ℤ) else 0))
    = (N : ℤ) ^ 4 - 2 * (N : ℤ) ^ 2 * OMA.R N k - 2 * (N : ℤ) ^ 2 * OMA.R N L
        + (OMA.R N k) ^ 2 + (OMA.R N L) ^ 2 := by
  have h4 := OMA.four_sum (fun x y : Fin N => if x.val + k < y.val then (1 : ℤ) else 0)
    (fun x y : Fin N => if x.val + L < y.val then (1 : ℤ) else 0)
  simp only [Fintype.card_fin, OMA.U_range] at h4
  rw [← h4]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  refine Finset.sum_congr rfl (fun b _ => ?_)
  refine Finset.sum_congr rfl (fun c _ => ?_)
  refine Finset.sum_congr rfl (fun d _ => ?_)
  exact OMA.pt N k L h a b c d

theorem OMA.cnt (j m : ℕ) :
    (∑ x ∈ Finset.range (j + m), if x + j < j + m then (1 : ℤ) else 0) = m := by
  rw [Finset.sum_boole]
  have hf : Finset.filter (fun x => x + j < j + m) (Finset.range (j + m)) = Finset.range m := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf, Finset.card_range]

theorem OMA.U_closed (j : ℕ) : ∀ m : ℕ, 2 * OMA.R (j + m) j = (m : ℤ) * (m - 1) := by
  intro m
  induction m with
  | zero =>
    have h0 : OMA.R (j + 0) j = 0 := by
      unfold OMA.R
      refine Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun y hy => ?_))
      have hy' := Finset.mem_range.mp hy
      exact if_neg (by omega)
    rw [h0]
    simp
  | succ m ih =>
    have hs : OMA.R (j + (m + 1)) j = OMA.R (j + m) j + m := by
      unfold OMA.R
      rw [show j + (m + 1) = j + m + 1 from rfl]
      simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
      have c2 : (∑ y ∈ Finset.range (j + m), if j + m + j < y then (1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun y hy => ?_)
        have hy' := Finset.mem_range.mp hy
        exact if_neg (by omega)
      have c3 : (if j + m + j < j + m then (1 : ℤ) else 0) = 0 := if_neg (by omega)
      rw [OMA.cnt j m, c2, c3]
      ring
    rw [hs]
    push_cast
    linarith

theorem OMA.T_closed (m k : ℕ) (hk : 1 ≤ k) :
    (4 * (OMA.S_oeis_a233330.T (k + m + 1) k : ℤ)) =
      4 * ((k : ℤ) + m) ^ 4 - 4 * ((k : ℤ) + m) ^ 2 * ((m : ℤ) * (m - 1) + ((k : ℤ) - 1) * (k - 2))
        + ((m : ℤ) * (m - 1)) ^ 2 + (((k : ℤ) - 1) * (k - 2)) ^ 2 := by
  have hT : ((OMA.S_oeis_a233330.T (k + m + 1) k : ℕ) : ℤ) =
      ∑ a : Fin (k + m + 1 - 1), ∑ b : Fin (k + m + 1 - 1), ∑ c : Fin (k + m + 1 - 1),
        ∑ d : Fin (k + m + 1 - 1),
        (if a.val ≤ d.val + k ∧ b.val ≤ a.val + (k + m + 1 - k) ∧ c.val ≤ b.val + k ∧
          d.val ≤ c.val + (k + m + 1 - k) then (1 : ℤ) else 0) := by
    unfold OMA.S_oeis_a233330.T
    push_cast
    rfl
  rw [hT, OMA.key _ _ _ (by omega)]
  have e1 : k + m + 1 - 1 = k + m := by omega
  have e2 : k + m + 1 - k = m + 1 := by omega
  rw [e1, e2]
  have hU := OMA.U_closed k m
  have hV := OMA.U_closed (m + 1) (k - 1)
  have e3 : m + 1 + (k - 1) = k + m := by omega
  have e4 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  rw [e3, e4] at hV
  push_cast
  linear_combination (-4 * ((k : ℤ) + m) ^ 2 + (2 * OMA.R (k + m) k + (m : ℤ) * (m - 1))) * hU
    + (-4 * ((k : ℤ) + m) ^ 2 + (2 * OMA.R (k + m) (m + 1) + ((k : ℤ) - 1) * (k - 1 - 1))) * hV

theorem OMA.solution : type_of% @OMA.S_oeis_a233330.main := by
  intro n k hk hn
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m + 1 := ⟨n - k - 1, by omega⟩
  have h0 := OMA.T_closed (m + 5) k hk
  have h1 := OMA.T_closed (m + 4) k hk
  have h2 := OMA.T_closed (m + 3) k hk
  have h3 := OMA.T_closed (m + 2) k hk
  have h4 := OMA.T_closed (m + 1) k hk
  have h5 := OMA.T_closed m k hk
  have e0 : k + m + 1 + 5 - 0 = k + (m + 5) + 1 := by omega
  have e1 : k + m + 1 + 5 - 1 = k + (m + 4) + 1 := by omega
  have e2 : k + m + 1 + 5 - 2 = k + (m + 3) + 1 := by omega
  have e3 : k + m + 1 + 5 - 3 = k + (m + 2) + 1 := by omega
  have e4 : k + m + 1 + 5 - 4 = k + (m + 1) + 1 := by omega
  have e5 : k + m + 1 + 5 - 5 = k + m + 1 := by omega
  have c0 : Nat.choose 5 0 = 1 := by decide
  have c1 : Nat.choose 5 1 = 5 := by decide
  have c2 : Nat.choose 5 2 = 10 := by decide
  have c3 : Nat.choose 5 3 = 10 := by decide
  have c4 : Nat.choose 5 4 = 5 := by decide
  have c5 : Nat.choose 5 5 = 1 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [e0, e1, e2, e3, e4, e5, c0, c1, c2, c3, c4, c5]
  have h40 : (4 : ℤ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h40
  push_cast at h0 h1 h2 h3 h4 h5 ⊢
  linear_combination h0 - 5 * h1 + 10 * h2 - 10 * h3 + 5 * h4 - h5
