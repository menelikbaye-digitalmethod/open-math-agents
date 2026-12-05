import OMAStatements.S_arxiv_2212_00534

-- Proof (Doğa Özden and Claude) of Lemma 6.4 of arXiv:2212.00534 (Borga, Gwynne, Park).
-- Write up/down for the crossings of 1/2 from 0 to 1 and from 1 to 0, and r for the number of
-- returns to 0. For a bridge, up = down (telescoping), so ℓ = 2·down; and r(X) = down(X) + down(-X).
-- The number of walks of length m ending at ±y with at least j returns is
-- 2^j·binom(m-j, (m+y)/2) (proved from the last-step recursion). Upper bound: ℓ ≥ 2k forces
-- r ≥ k. Lower bound: a bridge with r ≥ 2k has down ≥ k for X or for -X, so the
-- 2^{2k}·binom(2n-2k, n) such bridges are covered twice by {ℓ ≥ 2k}.

namespace OMA.P2212_00534

open OMA.S_arxiv_2212_00534 Finset

def stepZ (b : Bool) : ℤ := if b then 1 else -1

def returns {m : ℕ} (s : Fin m → Bool) : ℕ :=
  ((range m).filter fun t => walkPos s (t + 1) = 0).card

def upc {m : ℕ} (s : Fin m → Bool) : ℕ :=
  ((range m).filter fun t => walkPos s t = 0 ∧ walkPos s (t + 1) = 1).card

def downc {m : ℕ} (s : Fin m → Bool) : ℕ :=
  ((range m).filter fun t => walkPos s t = 1 ∧ walkPos s (t + 1) = 0).card

lemma walkPos_zero {m : ℕ} (s : Fin m → Bool) : walkPos s 0 = 0 := by
  simp [walkPos]

lemma walkPos_succ {m : ℕ} (s : Fin m → Bool) (t : ℕ) (ht : t < m) :
    walkPos s (t + 1) = walkPos s t + stepZ (s ⟨t, ht⟩) := by
  unfold walkPos
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single ⟨t, ht⟩]
  · simp [stepZ]
  · intro i _ hi
    have : i.val ≠ t := fun h => hi (Fin.ext h)
    split_ifs <;> (try simp) <;> omega
  · simp

lemma stepZ_cases (b : Bool) : stepZ b = 1 ∨ stepZ b = -1 := by
  cases b <;> simp [stepZ]

/-- up-crossings minus down-crossings telescopes -/
lemma up_down {m : ℕ} (s : Fin m → Bool) : ∀ t ≤ m,
    ((range t).filter fun t => walkPos s t = 0 ∧ walkPos s (t + 1) = 1).card =
      ((range t).filter fun t => walkPos s t = 1 ∧ walkPos s (t + 1) = 0).card +
        (if 1 ≤ walkPos s t then 1 else 0) := by
  intro t
  induction t with
  | zero => intro _; simp [walkPos_zero]
  | succ t ih =>
    intro ht
    have ih := ih (by omega)
    simp only [Finset.card_filter] at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rw [walkPos_succ s t (by omega)]
    rcases stepZ_cases (s ⟨t, by omega⟩) with h | h <;> rw [h] <;> split_ifs <;> omega

lemma upc_eq_downc {m : ℕ} (s : Fin m → Bool) (h : walkPos s m = 0) : upc s = downc s := by
  have := up_down s m le_rfl
  rw [h] at this
  simpa [upc, downc] using this

lemma crossings_eq {m : ℕ} (s : Fin m → Bool) : crossings s = upc s + downc s := by
  unfold crossings upc downc
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> omega

lemma downc_le_returns {m : ℕ} (s : Fin m → Bool) : downc s ≤ returns s := by
  unfold downc returns
  exact Finset.card_le_card (fun t ht => by
    simp only [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, ht.2.2⟩)

def negW {m : ℕ} (s : Fin m → Bool) : Fin m → Bool := fun i => !s i

lemma walkPos_neg {m : ℕ} (s : Fin m → Bool) (t : ℕ) : walkPos (negW s) t = -walkPos s t := by
  unfold walkPos negW
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < t <;> cases s i <;> simp [hi]

lemma negW_negW {m : ℕ} (s : Fin m → Bool) : negW (negW s) = s := by
  funext i; simp [negW]

lemma returns_eq {m : ℕ} (s : Fin m → Bool) : returns s = downc s + downc (negW s) := by
  unfold returns downc
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  rw [walkPos_neg, walkPos_neg, walkPos_succ s t ht]
  rcases stepZ_cases (s ⟨t, ht⟩) with h | h <;> rw [h] <;> split_ifs <;> omega

end OMA.P2212_00534

namespace OMA.P2212_00534

open OMA.S_arxiv_2212_00534 Finset

def snocB {m : ℕ} (s : Fin m → Bool) (b : Bool) : Fin (m + 1) → Bool :=
  fun i => if h : i.val < m then s ⟨i.val, h⟩ else b

lemma snocB_castSucc {m : ℕ} (s : Fin m → Bool) (b : Bool) (i : Fin m) :
    snocB s b i.castSucc = s i := by
  simp [snocB]

lemma snocB_last {m : ℕ} (s : Fin m → Bool) (b : Bool) : snocB s b (Fin.last m) = b := by
  simp [snocB]

lemma walkPos_snoc_le {m : ℕ} (s : Fin m → Bool) (b : Bool) (t : ℕ) (ht : t ≤ m) :
    walkPos (snocB s b) t = walkPos s t := by
  unfold walkPos
  rw [Fin.sum_univ_castSucc]
  simp only [snocB_castSucc, snocB_last, Fin.val_castSucc, Fin.val_last]
  rw [if_neg (by omega), add_zero]

lemma walkPos_snoc_last {m : ℕ} (s : Fin m → Bool) (b : Bool) :
    walkPos (snocB s b) (m + 1) = walkPos s m + stepZ b := by
  unfold walkPos
  rw [Fin.sum_univ_castSucc]
  simp only [snocB_castSucc, snocB_last, Fin.val_castSucc, Fin.val_last]
  rw [if_pos (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [if_pos (by omega), if_pos i.isLt]

lemma returns_snoc {m : ℕ} (s : Fin m → Bool) (b : Bool) :
    returns (snocB s b) = returns s + (if walkPos s m + stepZ b = 0 then 1 else 0) := by
  unfold returns
  simp only [Finset.card_filter]
  rw [Finset.sum_range_succ, walkPos_snoc_last]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  rw [walkPos_snoc_le s b (t + 1) (by omega)]

/-- number of walks of length `m` ending at `y` with at least `j` returns to `0` -/
def R (m : ℕ) (y : ℤ) (j : ℕ) : ℕ :=
  ((univ : Finset (Fin m → Bool)).filter fun s => walkPos s m = y ∧ j ≤ returns s).card

def snocEquiv (m : ℕ) : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) where
  toFun p := snocB p.1 p.2
  invFun s := (fun i => s i.castSucc, s (Fin.last m))
  left_inv p := by
    ext i
    · simp [snocB_castSucc]
    · simp [snocB_last]
  right_inv s := by
    funext i
    simp only [snocB]
    split_ifs with h
    · rfl
    · have : i = Fin.last m := Fin.ext (by simp; omega)
      rw [this]

lemma R_succ (m : ℕ) (y : ℤ) (j : ℕ) :
    R (m + 1) y j = R m (y - 1) (if y = 0 then j - 1 else j) +
      R m (y + 1) (if y = 0 then j - 1 else j) := by
  unfold R
  simp only [Finset.card_filter]
  rw [← Fintype.sum_equiv (snocEquiv m) (fun p => if walkPos (snocB p.1 p.2) (m + 1) = y ∧
      j ≤ returns (snocB p.1 p.2) then 1 else 0) _ (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [walkPos_snoc_last, returns_snoc]
    simp only [stepZ, Bool.false_eq_true, if_false]
    split_ifs <;> omega
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [walkPos_snoc_last, returns_snoc]
    simp only [stepZ, if_true]
    split_ifs <;> omega

lemma R_zero (y : ℤ) (j : ℕ) : R 0 y j = if y = 0 ∧ j = 0 then 1 else 0 := by
  unfold R
  have hw : ∀ s : Fin 0 → Bool, walkPos s 0 = 0 := fun s => walkPos_zero s
  have hr : ∀ s : Fin 0 → Bool, returns s = 0 := fun s => by simp [returns]
  simp only [hw, hr]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ h'
    exact h ⟨h'.1.symm, by omega⟩

end OMA.P2212_00534

namespace OMA.P2212_00534

open OMA.S_arxiv_2212_00534 Finset

/-- closed form: walks of length `m` ending at `±n` with at least `j` returns -/
def G (m n j : ℕ) : ℕ :=
  if (m + n) % 2 = 0 ∧ j ≤ m then 2 ^ j * (m - j).choose ((m + n) / 2) else 0

lemma G_pos (m n j : ℕ) : G (m + 1) (n + 1) j = G m n j + G m (n + 2) j := by
  unfold G
  by_cases hp : (m + n) % 2 = 0
  · obtain ⟨N, hN⟩ : ∃ N, m + n = 2 * N := ⟨(m + n) / 2, by omega⟩
    have e1 : (m + 1 + (n + 1)) / 2 = N + 1 := by omega
    have e2 : (m + n) / 2 = N := by omega
    have e3 : (m + (n + 2)) / 2 = N + 1 := by omega
    rw [e1, e2, e3]
    by_cases hj : j ≤ m
    · rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, hj⟩, if_pos ⟨by omega, hj⟩]
      rw [show m + 1 - j = (m - j) + 1 by omega, Nat.choose_succ_succ]
      ring
    · simp only [hj, and_false, if_false, add_zero]
      split_ifs with h
      · rw [show m + 1 - j = 0 by omega, Nat.choose_eq_zero_of_lt (by omega)]
        simp
      · rfl
  · rw [if_neg (fun h => hp (by have := h.1; omega)), if_neg (fun h => hp h.1),
      if_neg (fun h => hp (by have := h.1; omega))]

lemma G_zero (m j : ℕ) : G (m + 1) 0 j = 2 * G m 1 (j - 1) := by
  unfold G
  by_cases hp : (m + 1) % 2 = 0
  · obtain ⟨K, hK⟩ : ∃ K, m = 2 * K + 1 := ⟨m / 2, by omega⟩
    have e1 : (m + 1 + 0) / 2 = K + 1 := by omega
    have e2 : (m + 1) / 2 = K + 1 := by omega
    simp only [e1, e2]
    by_cases hj : j ≤ m + 1
    · rw [if_pos ⟨by omega, hj⟩, if_pos ⟨by omega, by omega⟩]
      rcases j with _ | j
      · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.zero_sub]
        rw [hK, show 2 * K + 1 + 1 = (2 * K + 1) + 1 by ring, Nat.choose_succ_succ,
          ← Nat.choose_symm_half K]
        ring
      · rw [show j + 1 - 1 = j by omega, show m + 1 - (j + 1) = m - j by omega, pow_succ]
        ring
    · rw [if_neg (fun h => hj h.2), if_neg (fun h => by have := h.2; omega)]
  · rw [if_neg (fun h => hp (by have := h.1; omega)), if_neg (fun h => hp h.1)]

lemma R_eq_G : ∀ (m : ℕ) (y : ℤ) (j : ℕ), R m y j = G m y.natAbs j := by
  intro m
  induction m with
  | zero =>
    intro y j
    rw [R_zero]
    unfold G
    by_cases hy : y = 0
    · subst hy
      split_ifs with h1 h2 h2 <;> simp_all
    · have hy' : 0 < y.natAbs := Int.natAbs_pos.mpr hy
      rw [if_neg (fun h => hy h.1)]
      split_ifs with h
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
      · rfl
  | succ m ih =>
    intro y j
    rw [R_succ, ih, ih]
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg y
    · rcases n with _ | k
      · simp only [Nat.cast_zero, if_true, zero_sub, zero_add, Int.natAbs_neg, Int.natAbs_one,
          Int.natAbs_zero]
        rw [G_zero]
        ring
      · have h0 : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
        rw [if_neg h0]
        have a1 : (((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
        have a2 : (((k + 1 : ℕ) : ℤ) - 1).natAbs = k := by omega
        have a3 : (((k + 1 : ℕ) : ℤ) + 1).natAbs = k + 2 := by omega
        rw [a1, a2, a3, G_pos]
    · rcases n with _ | k
      · simp only [Nat.cast_zero, neg_zero, if_true, zero_sub, zero_add, Int.natAbs_neg,
          Int.natAbs_one, Int.natAbs_zero]
        rw [G_zero]
        ring
      · have h0 : -((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
        rw [if_neg h0]
        have a1 : (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
        have a2 : (-((k + 1 : ℕ) : ℤ) - 1).natAbs = k + 2 := by omega
        have a3 : (-((k + 1 : ℕ) : ℤ) + 1).natAbs = k := by omega
        rw [a1, a2, a3, G_pos, add_comm]

end OMA.P2212_00534

namespace OMA.P2212_00534

open OMA.S_arxiv_2212_00534 Finset

lemma crossings_bridge {m : ℕ} (s : Fin m → Bool) (h : walkPos s m = 0) :
    crossings s = 2 * downc s := by
  rw [crossings_eq, upc_eq_downc s h]
  ring

theorem solution : ∀ n k : ℕ, 0 < n → 0 < k →
    (2 : ℚ) ^ (2 * k - 1) * ((2 * n - 2 * k).choose n : ℚ) / ((2 * n).choose n : ℚ) ≤
        condProb n k ∧
      condProb n k ≤ (2 : ℚ) ^ k * ((2 * n - k).choose n : ℚ) / ((2 * n).choose n : ℚ) := by
  intro n k hn hk
  set A := (univ : Finset (Fin (2 * n) → Bool)).filter fun s =>
    walkPos s (2 * n) = 0 ∧ 2 * k ≤ crossings s with hA
  have hden : ((univ : Finset (Fin (2 * n) → Bool)).filter fun s =>
      walkPos s (2 * n) = 0).card = (2 * n).choose n := by
    have := R_eq_G (2 * n) 0 0
    unfold R at this
    simp only [zero_le, and_true, Int.natAbs_zero] at this
    rw [this]
    unfold G
    rw [if_pos ⟨by omega, by omega⟩]
    simp [show (2 * n + 0) / 2 = n by omega]
  have hcp : condProb n k = (A.card : ℚ) / ((2 * n).choose n : ℚ) := by
    unfold condProb
    rw [hden]
  have hCpos : (0 : ℚ) < ((2 * n).choose n : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  rw [hcp]
  constructor
  · -- lower bound
    apply div_le_div_of_nonneg_right _ hCpos.le
    have key : 2 ^ (2 * k) * (2 * n - 2 * k).choose n ≤ 2 * A.card := by
      by_cases h2k : 2 * k ≤ 2 * n
      · have hS := R_eq_G (2 * n) 0 (2 * k)
        unfold G at hS
        rw [if_pos ⟨by simp, h2k⟩] at hS
        simp only [Int.natAbs_zero, add_zero, show 2 * n / 2 = n by omega] at hS
        rw [← hS]
        unfold R
        calc _ ≤ (A ∪ A.image negW).card := by
                apply Finset.card_le_card
                intro s hs
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
                rw [Finset.mem_union, Finset.mem_image]
                have hr := returns_eq s
                by_cases hd : k ≤ downc s
                · left
                  rw [hA, Finset.mem_filter]
                  refine ⟨Finset.mem_univ _, hs.1, ?_⟩
                  rw [crossings_bridge s hs.1]
                  omega
                · right
                  refine ⟨negW s, ?_, negW_negW s⟩
                  have hb : walkPos (negW s) (2 * n) = 0 := by rw [walkPos_neg, hs.1, neg_zero]
                  rw [hA, Finset.mem_filter]
                  refine ⟨Finset.mem_univ _, hb, ?_⟩
                  rw [crossings_bridge _ hb]
                  omega
          _ ≤ A.card + (A.image negW).card := Finset.card_union_le _ _
          _ ≤ A.card + A.card := by
                have := Finset.card_image_le (s := A) (f := negW)
                omega
          _ = 2 * A.card := by ring
      · rw [show 2 * n - 2 * k = 0 by omega, Nat.choose_eq_zero_of_lt hn]
        simp
    have key' : (2 : ℚ) * (2 ^ (2 * k - 1) * ((2 * n - 2 * k).choose n : ℚ)) ≤ 2 * A.card := by
      have : (2 : ℚ) * 2 ^ (2 * k - 1) = 2 ^ (2 * k) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [← mul_assoc, this]
      exact_mod_cast key
    linarith
  · -- upper bound
    apply div_le_div_of_nonneg_right _ hCpos.le
    have hsub : A ⊆ (univ : Finset (Fin (2 * n) → Bool)).filter fun s =>
        walkPos s (2 * n) = 0 ∧ k ≤ returns s := by
      intro s hs
      rw [hA, Finset.mem_filter] at hs
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hs.2.1, ?_⟩
      have h1 := crossings_bridge s hs.2.1
      have h2 := downc_le_returns s
      omega
    have hR := R_eq_G (2 * n) 0 k
    unfold R at hR
    have hle : A.card ≤ 2 ^ k * (2 * n - k).choose n := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [hR]
      unfold G
      split_ifs
      · simp only [Int.natAbs_zero, add_zero, show 2 * n / 2 = n by omega, le_refl]
      · exact Nat.zero_le _
    exact_mod_cast hle

end OMA.P2212_00534

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_00534.main := OMA.P2212_00534.solution
