import OMAReductions.R_mo_315828_R1

-- Step mo-315828.R1.H1: hypothesis H1 of reduction mo-315828.R1
-- H1 := ∀ n b e : ℕ, n ≤ 30 → 2 ≤ b → 2 ≤ e → Fintype.card (Nat.Partition n) ≠ b ^ e
-- Proof: p(n, k) recursion via Nat.Partition.partitionWithPartEquiv, kernel evaluation, bounded power check.

namespace OMA.Mo315828H1

def F : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, n, 0 => if n = 0 then 1 else 0
  | t + 1, n, k + 1 => F t n k + if k + 1 ≤ n then F t (n - (k + 1)) (k + 1) else 0

def P (n k : ℕ) : ℕ :=
  ((Finset.univ : Finset n.Partition).filter (fun p => ∀ i ∈ p.parts, i ≤ k)).card

theorem P_zero (n : ℕ) : P n 0 = if n = 0 then 1 else 0 := by
  unfold P
  split_ifs with h
  · subst h
    rw [Finset.filter_true_of_mem]
    · simp
    · intro p _ i hi
      simp at hi
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    apply h
    have h0 : p.parts = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro i hi
      have h1 := p.parts_pos hi
      have h2 := hp i hi
      omega
    rw [← p.parts_sum, h0]
    rfl

theorem P_succ (n k : ℕ) :
    P n (k + 1) = P n k + if k + 1 ≤ n then P (n - (k + 1)) (k + 1) else 0 := by
  unfold P
  rw [← Finset.card_filter_add_card_filter_not (fun p : n.Partition => k + 1 ∈ p.parts)]
  rw [Finset.filter_filter, Finset.filter_filter, add_comm]
  congr 1
  · congr 1
    apply Finset.filter_congr
    intro p _
    constructor
    · rintro ⟨h1, h2⟩ i hi
      have := h1 i hi
      have : i ≠ k + 1 := fun h => h2 (h ▸ hi)
      omega
    · intro h1
      refine ⟨fun i hi => Nat.le_succ_of_le (h1 i hi), fun hk => ?_⟩
      have := h1 _ hk
      omega
  · split_ifs with hkn
    · apply Finset.card_bij'
        (fun p hp => Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hkn
          ⟨p, (Finset.mem_filter.1 hp).2.2⟩)
        (fun q _ => ((Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hkn).symm q).1)
      case hi =>
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        intro i hi
        rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
        exact hp.1 i (Multiset.mem_of_mem_erase hi)
      case hj =>
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts]
        refine ⟨?_, Multiset.mem_cons_self _ _⟩
        intro i hi
        rcases Multiset.mem_cons.1 hi with h | h
        · omega
        · exact hq i h
      case left_inv =>
        intro p hp
        simp
      case right_inv =>
        intro q hq
        simp
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp
      have := Nat.Partition.le_of_mem_parts hp.2
      omega

theorem P_eq_F : ∀ t n k, n + k < t → P n k = F t n k := by
  intro t
  induction t with
  | zero => intro n k h; omega
  | succ t ih =>
    intro n k h
    cases k with
    | zero => rw [P_zero, F]
    | succ k =>
      rw [P_succ, F, ih n k (by omega)]
      split_ifs with hkn
      · rw [ih (n - (k + 1)) (k + 1) (by omega)]
      · rfl

theorem card_eq (n : ℕ) : Fintype.card n.Partition = F (2 * n + 1) n n := by
  rw [← P_eq_F _ _ _ (by omega), P, Finset.filter_true_of_mem]
  · rfl
  · intro p _ i hi
    exact Nat.Partition.le_of_mem_parts hi

def L : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385,
  490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604]

theorem hL : ∀ n < 31, F (2 * n + 1) n n ∈ L := by decide +kernel

theorem hLle : ∀ v ∈ L, v ≤ 5604 := by decide +kernel

theorem hchk : ∀ v ∈ L, ∀ b < 75, ∀ e < 13, 2 ≤ b → 2 ≤ e → b ^ e ≠ v := by decide +kernel

end OMA.Mo315828H1

open OMA.Mo315828H1 in
theorem OMA.solution : OMA.R_mo_315828_R1.H1 := by
  intro n b e hn hb he h
  rw [card_eq] at h
  have hv := hL n (by omega)
  rw [h] at hv
  have hle := hLle _ hv
  have he13 : e < 13 := by
    by_contra hc
    have h1 : 2 ^ 13 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ e ≤ b ^ e := Nat.pow_le_pow_left hb e
    have h3 : (2 : ℕ) ^ 13 = 8192 := rfl
    generalize 2 ^ e = x at h1 h2
    generalize b ^ e = y at h2 hle
    omega
  have hb75 : b < 75 := by
    by_contra hc
    have h1 : b ^ 2 ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
    have h2 : 75 * 75 ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
    have h3 : b ^ 2 = b * b := Nat.pow_two b
    rw [h3] at h1
    generalize b * b = x at h1 h2
    generalize b ^ e = y at h1 hle
    omega
  exact hchk _ hv b hb75 e he13 hb he rfl
