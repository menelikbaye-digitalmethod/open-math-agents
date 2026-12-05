import OMAReductions.R_UnionClosed_union_closed_R2

/-!
# Proof of `UnionClosed.union_closed.R2.H1`: Exact 1/2 Theorem for All <= 3-Block Exchangeable Union-Closed Families

Ported and specialized from `FranklBlockAndD2.lean` (Paper #4, `three_block_monotone_uc_half`,
constant unit-weight specialization `z ≡ 1`).

1. **Part A**: Telescoping binomial balance `u n k = k * C(n,k) - (k+1) * C(n,k+1)` gives
   `∑_{k = c}^{n} u n k = c * C(n,c) ≥ n` for all `1 ≤ c ≤ n`.
   By self-union propagation, any 1D fiber with a positive active point `k ≥ 1` has positive-part
   balance `≥ n`, so the whole fiber `[0, n]` has balance `≥ 0` (and `≥ n` if `S 0 = false`).
2. **Part B**: Three-block fiber dominance (`o` and
   `three_block_uc_half_any`): for every non-trivial union-closed support on `n0 × n1 × n2`
   (including 1-block and 2-block degenerate cases where some `n_r = 0`), at least one active
   block `r` satisfies `1 ≤ n_r` and `0 ≤ block_r_Bal`.
3. **Part C**: Exact Finset counting bridge showing `block_r_Bal = 2 * ∑_{i ∈ B_r} freq(i) - |B_r| * |A|`,
   yielding `∃ i ∈ B_r, (1/2 : ℚ) * |A| ≤ freq(i)`.
-/

namespace e

open Finset

/- ### Part A: Binomial Absorption, Telescoping Balance, and 1D Fiber Lower Bound -/

private theorem C :
    ∀ n k : ℕ, k ≤ n → (k + 1) * n.choose (k + 1) = (n - k) * n.choose k
  | 0, 0, _ => by simp
  | 0, _ + 1, h => by omega
  | n + 1, 0, _ => by simp
  | n + 1, k + 1, h => by
      by_cases hkn : k = n
      · subst hkn
        rw [Nat.choose_eq_zero_of_lt (by omega : k + 1 < k + 2)]
        simp
      · have ih1 := C n k (by omega)
        have ih2 := C n (k + 1) (by omega)
        rw [Nat.choose_succ_succ n (k + 1)]
        have hsplit : (k + 2) * (n.choose (k + 1) + n.choose (k + 2))
            = (k + 1) * n.choose (k + 1) + n.choose (k + 1) + (k + 2) * n.choose (k + 2) := by
          ring
        rw [hsplit, ih1, ih2]
        have h1 : n - k = (n - (k + 1)) + 1 := by omega
        have h2 : n + 1 - (k + 1) = n - k := by omega
        rw [h2, h1, Nat.choose_succ_succ n k]
        ring

private theorem L (n c : ℕ) (hc1 : 1 ≤ c) (hcn : c ≤ n) :
    c * n.choose c = n * (n - 1).choose (c - 1) := by
  cases n with
  | zero => omega
  | succ m =>
      cases c with
      | zero => omega
      | succ k =>
          simp only [Nat.add_sub_cancel]
          by_cases hkm : k = m
          · subst hkm
            simp
          · have hsub := C m k (by omega)
            rw [Nat.choose_succ_succ m k]
            have heq : (k + 1) * (m.choose k + m.choose (k + 1))
                = (k + 1) * m.choose k + (k + 1) * m.choose (k + 1) := by ring
            rw [heq, hsub]
            have hadd : (k + 1) + (m - k) = m + 1 := by omega
            have htot : (k + 1) * m.choose k + (m - k) * m.choose k =
                ((k + 1) + (m - k)) * m.choose k := by ring
            rw [htot, hadd]

private theorem N (n c : ℕ) (hc1 : 1 ≤ c) (hcn : c ≤ n) :
    n ≤ c * n.choose c := by
  rw [L n c hc1 hcn]
  have hpos : 1 ≤ (n - 1).choose (c - 1) := Nat.succ_le_of_lt (Nat.choose_pos (by omega))
  simpa using Nat.mul_le_mul_left n hpos

private def u (n k : ℕ) : ℤ :=
  (2 * (k : ℤ) - (n : ℤ)) * (n.choose k : ℤ)

private theorem P (n : ℕ) : u n 0 = -(n : ℤ) := by
  simp [u]

private theorem O (n k : ℕ) (hk : k ≤ n) :
    u n k = (k : ℤ) * (n.choose k : ℤ) - ((k + 1 : ℕ) : ℤ) * (n.choose (k + 1) : ℤ) := by
  unfold u
  have h := C n k hk
  have hI : ((k + 1 : ℕ) : ℤ) * (n.choose (k + 1) : ℤ) = ((n - k : ℕ) : ℤ) * (n.choose k : ℤ) := by
    exact_mod_cast h
  rw [hI]
  have hsub : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by omega
  rw [hsub]
  ring

private theorem Q (n c d : ℕ) (hcd : c + d ≤ n + 1) :
    ∑ k ∈ Finset.Ico c (c + d), u n k =
      (c : ℤ) * (n.choose c : ℤ) - ((c + d : ℕ) : ℤ) * (n.choose (c + d) : ℤ) := by
  induction d with
  | zero => simp
  | succ d ih =>
      have hadd : c + (d + 1) = (c + d) + 1 := by omega
      rw [hadd, Finset.sum_Ico_succ_top (by omega), ih (by omega), O n (c + d) (by omega)]
      ring

private theorem E (n c : ℕ) (hc : c ≤ n + 1) :
    ∑ k ∈ Finset.Ico c (n + 1), u n k = (c : ℤ) * (n.choose c : ℤ) := by
  have heq : n + 1 = c + (n + 1 - c) := by omega
  rw [heq, Q n c (n + 1 - c) (by omega)]
  have htop : c + (n + 1 - c) = n + 1 := by omega
  rw [htop, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
  simp

private def w (n : ℕ) (inS : ℕ → Bool) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if inS k = true then u n k else 0

private theorem z (n : ℕ) (inS : ℕ → Bool) :
    w n inS =
      (if inS 0 = true then u n 0 else 0) +
        ∑ k ∈ Finset.Ico 1 (n + 1), if inS k = true then u n k else 0 := by
  unfold w
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (Nat.succ_pos n)]
  have h0 : ∑ k ∈ Finset.Ico 0 1, (if inS k = true then u n k else 0) =
      if inS 0 = true then u n 0 else 0 := by
    simp
  rw [h0]

private theorem K (n c : ℕ) (hc1 : 1 ≤ c) (hcn : c ≤ n)
    (inS : ℕ → Bool)
    (hZeroBelow : ∀ k, 1 ≤ k → k < c → inS k = false)
    (hTrueAbove : ∀ k, c ≤ k → k ≤ n → inS k = true) :
    (n : ℤ) ≤ ∑ k ∈ Finset.Ico 1 (n + 1), if inS k = true then u n k else 0 := by
  rw [← Finset.sum_Ico_consecutive _ hc1 (by omega : c ≤ n + 1)]
  have hL : ∑ k ∈ Finset.Ico 1 c, (if inS k = true then u n k else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [hZeroBelow k hk.1 hk.2]
    simp
  have hR : ∑ k ∈ Finset.Ico c (n + 1), (if inS k = true then u n k else 0) =
      ∑ k ∈ Finset.Ico c (n + 1), u n k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [hTrueAbove k hk.1 (by omega)]
    simp
  rw [hL, zero_add, hR, E n c (by omega)]
  have hnat := N n c hc1 hcn
  exact_mod_cast hnat

private def F (inS : ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | c, len + 1 => if inS c = true then c else F inS (c + 1) len

private theorem G (inS : ℕ → Bool) (n : ℕ) :
    ∀ len c : ℕ, 1 ≤ c → c + len = n + 1 →
      (∃ k, c ≤ k ∧ k ≤ n ∧ inS k = true) →
      let m := F inS c len
      c ≤ m ∧ m ≤ n ∧ inS m = true ∧ (∀ j, c ≤ j → j < m → inS j = false) := by
  intro len
  induction len with
  | zero => intro c _ h1 ⟨k, hk1, hk2, _⟩; omega
  | succ r ih =>
      intro c hc1 hlen ⟨k, hk1, hk2, hkS⟩
      unfold F
      cases hSc : inS c with
      | true =>
          simp only [↓reduceIte]
          exact ⟨le_rfl, by omega, hSc, fun _ hj1 hj2 => by omega⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hkgt : c + 1 ≤ k := by
            by_cases heq : k = c
            · subst heq; rw [hSc] at hkS; cases hkS
            · omega
          have hRec := ih (c + 1) (by omega) (by omega) ⟨k, hkgt, hk2, hkS⟩
          refine ⟨by omega, hRec.2.1, hRec.2.2.1, ?_⟩
          intro j hj1 hj2
          by_cases heq : j = c
          · subst heq; exact hSc
          · exact hRec.2.2.2 j (by omega) hj2

private theorem t (n : ℕ) (inS : ℕ → Bool)
    (hStep : ∀ k, 1 ≤ k → k < n → inS k = true → inS (k + 1) = true) :
    ∀ c k, 1 ≤ c → c ≤ k → k ≤ n → inS c = true → inS k = true := by
  intro c k hc1 hck hkn hSc
  induction k with
  | zero => omega
  | succ m ih =>
      by_cases heq : m + 1 = c
      · rw [heq]; exact hSc
      · exact hStep m (by omega) (by omega) (ih (by omega) (by omega))

/- ### Part B: Three-Block Fiber Dominance and Balance Non-Negativity -/

private def s (n0 n1 n2 : ℕ) (S : ℕ → ℕ → ℕ → Bool) : ℤ :=
  ∑ k1 ∈ Finset.range (n1 + 1), ∑ k2 ∈ Finset.range (n2 + 1),
    ((n1.choose k1 * n2.choose k2 : ℕ) : ℤ) * w n0 (fun k0 => S k0 k1 k2)

private def R (n0 n1 n2 : ℕ) (S : ℕ → ℕ → ℕ → Bool) : ℤ :=
  ∑ k0 ∈ Finset.range (n0 + 1), ∑ k2 ∈ Finset.range (n2 + 1),
    ((n0.choose k0 * n2.choose k2 : ℕ) : ℤ) * w n1 (fun k1 => S k0 k1 k2)

private def T (n0 n1 n2 : ℕ) (S : ℕ → ℕ → ℕ → Bool) : ℤ :=
  ∑ k0 ∈ Finset.range (n0 + 1), ∑ k1 ∈ Finset.range (n1 + 1),
    ((n0.choose k0 * n1.choose k1 : ℕ) : ℤ) * w n2 (fun k2 => S k0 k1 k2)

private theorem block1Bal_eq_perm (n0 n1 n2 : ℕ) (S : ℕ → ℕ → ℕ → Bool) :
    R n0 n1 n2 S = s n1 n0 n2 (fun k1 k0 k2 => S k0 k1 k2) := rfl

private theorem block2Bal_eq_perm (n0 n1 n2 : ℕ) (S : ℕ → ℕ → ℕ → Bool) :
    T n0 n1 n2 S = s n2 n0 n1 (fun k2 k0 k1 => S k0 k1 k2) := rfl

private theorem D (n0 : ℕ) (f : ℕ → Bool)
    (hStep : ∀ k, 1 ≤ k → k < n0 → f k = true → f (k + 1) = true)
    (hHasPos : ∃ k, 1 ≤ k ∧ k ≤ n0 ∧ f k = true) :
    (n0 : ℤ) ≤ ∑ k ∈ Finset.Ico 1 (n0 + 1), if f k = true then u n0 k else 0 := by
  have hSpec := G f n0 n0 1 (le_refl 1) (by omega) hHasPos
  let c := F f 1 n0
  have hAbove : ∀ k, c ≤ k → k ≤ n0 → f k = true := fun k hck hkn =>
    t n0 f hStep c k hSpec.1 hck hkn hSpec.2.2.1
  exact K n0 c hSpec.1 hSpec.2.1 f hSpec.2.2.2 hAbove

private theorem q (n0 : ℕ) (f : ℕ → Bool)
    (hStep : ∀ k, 1 ≤ k → k < n0 → f k = true → f (k + 1) = true)
    (hCase : f 0 = false ∨ ∃ k, 1 ≤ k ∧ k ≤ n0 ∧ f k = true) :
    0 ≤ w n0 f := by
  rw [z]
  by_cases hHasPos : ∃ k, 1 ≤ k ∧ k ≤ n0 ∧ f k = true
  · have hPos := D n0 f hStep hHasPos
    cases h0 : f 0 <;> simp [P] <;> linarith
  · have h0f : f 0 = false := by
      rcases hCase with hf | hex
      · exact hf
      · exact False.elim (hHasPos hex)
    have hRest0 : ∑ k ∈ Finset.Ico 1 (n0 + 1), (if f k = true then u n0 k else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hfk : f k = false := by
        cases hfk' : f k with
        | false => rfl
        | true => exact False.elim (hHasPos ⟨k, hk.1, by omega, hfk'⟩)
      simp [hfk]
    simp [h0f, hRest0]

private theorem M (M1 M2 k1s k2s : ℕ) (v : ℤ)
    (h01 : 0 < M1) (h02 : 0 < M2) (hk1 : k1s < M1) (hk2 : k2s < M2) (hnz : 1 ≤ k1s ∨ 1 ≤ k2s) :
    ∑ k1 ∈ Finset.range M1, ∑ k2 ∈ Finset.range M2,
      (if k1 = 0 ∧ k2 = 0 then -v else if k1 = k1s ∧ k2 = k2s then v else 0) = 0 := by
  have h1 : ∀ k1 ∈ Finset.range M1,
      (∑ k2 ∈ Finset.range M2, if k1 = 0 ∧ k2 = 0 then -v else if k1 = k1s ∧ k2 = k2s then v else 0) =
      (if k1 = 0 then -v else 0) + (if k1 = k1s then v else 0) := by
    intro k1 _
    have hsep : ∀ k2 : ℕ,
        (if k1 = 0 ∧ k2 = 0 then -v else if k1 = k1s ∧ k2 = k2s then v else 0) =
        (if k1 = 0 ∧ k2 = 0 then -v else 0) + (if k1 = k1s ∧ k2 = k2s then v else 0) := by
      intro k2
      by_cases ha : k1 = 0 ∧ k2 = 0 <;> by_cases hb : k1 = k1s ∧ k2 = k2s
      · omega
      · simp only [if_pos ha, if_neg hb, add_zero]
      · simp only [if_neg ha, if_pos hb, zero_add]
      · simp only [if_neg ha, if_neg hb, add_zero]
    simp_rw [hsep, Finset.sum_add_distrib]
    have ha : ∑ k2 ∈ Finset.range M2, (if k1 = 0 ∧ k2 = 0 then -v else 0) = if k1 = 0 then -v else 0 := by
      by_cases hk : k1 = 0
      · subst hk
        simp only [true_and, ↓reduceIte]
        rw [Finset.sum_ite_eq']
        simp [h02]
      · simp [hk]
    have hb : ∑ k2 ∈ Finset.range M2, (if k1 = k1s ∧ k2 = k2s then v else 0) = if k1 = k1s then v else 0 := by
      by_cases hk : k1 = k1s
      · subst hk
        simp only [true_and, ↓reduceIte]
        rw [Finset.sum_ite_eq']
        simp [hk2]
      · simp [hk]
    rw [ha, hb]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [h01, hk1]

private theorem o (n0 n1 n2 : ℕ) (S : ℕ → ℕ → ℕ → Bool)
    (hStep0 : ∀ k0 k1 k2, 1 ≤ k0 → k0 < n0 → k1 ≤ n1 → k2 ≤ n2 →
      S k0 k1 k2 = true → S (k0 + 1) k1 k2 = true)
    (hCoverNonzero : ∀ k1 k2, k1 ≤ n1 → k2 ≤ n2 → (1 ≤ k1 ∨ 1 ≤ k2) →
      S 0 k1 k2 = true → ∃ k0, 1 ≤ k0 ∧ k0 ≤ n0 ∧ S k0 k1 k2 = true)
    (hOriginCancel : S 0 0 0 = true →
      (∃ k0, 1 ≤ k0 ∧ k0 ≤ n0 ∧ S k0 0 0 = true) ∨
      (∃ k0 k1 k2, 1 ≤ k0 ∧ k0 ≤ n0 ∧ k1 ≤ n1 ∧ k2 ≤ n2 ∧ (1 ≤ k1 ∨ 1 ≤ k2) ∧
        S 0 k1 k2 = false ∧ S k0 k1 k2 = true)) :
    0 ≤ s n0 n1 n2 S := by
  by_cases hOrigOK : S 0 0 0 = false ∨ ∃ k0, 1 ≤ k0 ∧ k0 ≤ n0 ∧ S k0 0 0 = true
  · unfold s
    apply Finset.sum_nonneg
    intro k1 hk1
    apply Finset.sum_nonneg
    intro k2 hk2
    rw [Finset.mem_range] at hk1 hk2
    refine mul_nonneg (Int.natCast_nonneg _) ?_
    by_cases h00 : k1 = 0 ∧ k2 = 0
    · rw [h00.1, h00.2]
      exact q n0 (fun k0 => S k0 0 0)
        (fun k0 h1 hlt => hStep0 k0 0 0 h1 hlt (Nat.zero_le _) (Nat.zero_le _)) hOrigOK
    · apply q n0 (fun k0 => S k0 k1 k2)
        (fun k0 h1 hlt => hStep0 k0 k1 k2 h1 hlt (by omega) (by omega))
      cases hS0 : S 0 k1 k2 with
      | false => exact Or.inl rfl
      | true => exact Or.inr (hCoverNonzero k1 k2 (by omega) (by omega) (by omega) hS0)
  · have hS000 : S 0 0 0 = true := by
      cases h : S 0 0 0 with
      | true => rfl
      | false => exact False.elim (hOrigOK (Or.inl h))
    have hNoPos00 : ¬ ∃ k0, 1 ≤ k0 ∧ k0 ≤ n0 ∧ S k0 0 0 = true := fun hex => hOrigOK (Or.inr hex)
    rcases hOriginCancel hS000 with hPos00 | ⟨k0s, k1s, k2s, hk0s1, hk0sn, hk1sn, hk2sn, hnzs, hS0s, hS1s⟩
    · exact False.elim (hNoPos00 hPos00)
    · have hBal00 : ((n1.choose 0 * n2.choose 0 : ℕ) : ℤ) * w n0 (fun k0 => S k0 0 0) = -(n0 : ℤ) := by
        rw [Nat.choose_zero_right, Nat.choose_zero_right, Nat.mul_one]
        rw [z]
        have hRest0 : ∑ k0 ∈ Finset.Ico 1 (n0 + 1), (if S k0 0 0 = true then u n0 k0 else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro k0 hk0
          rw [Finset.mem_Ico] at hk0
          have hf : S k0 0 0 = false := by
            cases hSk : S k0 0 0 with
            | false => rfl
            | true => exact False.elim (hNoPos00 ⟨k0, hk0.1, by omega, hSk⟩)
          simp [hf]
        simp [hS000, P, hRest0]
      have hBalStar : (n0 : ℤ) ≤
          ((n1.choose k1s * n2.choose k2s : ℕ) : ℤ) * w n0 (fun k0 => S k0 k1s k2s) := by
        have hFge : (n0 : ℤ) ≤ w n0 (fun k0 => S k0 k1s k2s) := by
          rw [z]
          simp only [hS0s, Bool.false_eq_true, ↓reduceIte, zero_add]
          exact D n0 (fun k0 => S k0 k1s k2s)
            (fun k0 h1 hlt => hStep0 k0 k1s k2s h1 hlt hk1sn hk2sn) ⟨k0s, hk0s1, hk0sn, hS1s⟩
        have hCpos : 1 ≤ n1.choose k1s * n2.choose k2s :=
          Nat.mul_pos (Nat.choose_pos hk1sn) (Nat.choose_pos hk2sn)
        have hCge1 : (1 : ℤ) ≤ ((n1.choose k1s * n2.choose k2s : ℕ) : ℤ) := by exact_mod_cast hCpos
        nlinarith
      have hLe :
          (∑ k1 ∈ Finset.range (n1 + 1), ∑ k2 ∈ Finset.range (n2 + 1),
            if k1 = 0 ∧ k2 = 0 then -(n0 : ℤ)
            else if k1 = k1s ∧ k2 = k2s then (n0 : ℤ) else 0) ≤
          s n0 n1 n2 S := by
        unfold s
        apply Finset.sum_le_sum
        intro k1 hk1
        apply Finset.sum_le_sum
        intro k2 hk2
        rw [Finset.mem_range] at hk1 hk2
        by_cases h00 : k1 = 0 ∧ k2 = 0
        · rw [h00.1, h00.2, hBal00]
          simp
        · simp only [h00, ↓reduceIte]
          by_cases hss : k1 = k1s ∧ k2 = k2s
          · rw [hss.1, hss.2]
            simp only [and_self, ↓reduceIte]
            exact hBalStar
          · simp only [hss, ↓reduceIte]
            refine mul_nonneg (Int.natCast_nonneg _) ?_
            apply q n0 (fun k0 => S k0 k1 k2)
              (fun k0 h1 hlt => hStep0 k0 k1 k2 h1 hlt (by omega) (by omega))
            cases hS0 : S 0 k1 k2 with
            | false => exact Or.inl rfl
            | true => exact Or.inr (hCoverNonzero k1 k2 (by omega) (by omega) (by omega) hS0)
      have hZero := M (n1 + 1) (n2 + 1) k1s k2s (n0 : ℤ)
        (Nat.succ_pos n1) (Nat.succ_pos n2) (by omega) (by omega) hnzs
      linarith

private theorem three_block_uc_half_any (n0 n1 n2 : ℕ) (S : ℕ → ℕ → ℕ → Bool)
    (hStep0 : ∀ k0 k1 k2, 1 ≤ k0 → k0 < n0 → k1 ≤ n1 → k2 ≤ n2 →
      S k0 k1 k2 = true → S (k0 + 1) k1 k2 = true)
    (hStep1 : ∀ k0 k1 k2, k0 ≤ n0 → 1 ≤ k1 → k1 < n1 → k2 ≤ n2 →
      S k0 k1 k2 = true → S k0 (k1 + 1) k2 = true)
    (hStep2 : ∀ k0 k1 k2, k0 ≤ n0 → k1 ≤ n1 → 1 ≤ k2 → k2 < n2 →
      S k0 k1 k2 = true → S k0 k1 (k2 + 1) = true)
    (hUnion : ∀ k0 k1 k2 l0 l1 l2, k0 ≤ n0 → k1 ≤ n1 → k2 ≤ n2 → l0 ≤ n0 → l1 ≤ n1 → l2 ≤ n2 →
      S k0 k1 k2 = true → S l0 l1 l2 = true → S (max k0 l0) (max k1 l1) (max k2 l2) = true)
    (hNonDeg : ∃ k0 k1 k2, k0 ≤ n0 ∧ k1 ≤ n1 ∧ k2 ≤ n2 ∧
      (1 ≤ k0 ∨ 1 ≤ k1 ∨ 1 ≤ k2) ∧ S k0 k1 k2 = true) :
    (1 ≤ n0 ∧ 0 ≤ s n0 n1 n2 S) ∨
    (1 ≤ n1 ∧ 0 ≤ R n0 n1 n2 S) ∨
    (1 ≤ n2 ∧ 0 ≤ T n0 n1 n2 S) := by
  have hProp0 : ∀ k0 k1 k2, 1 ≤ k0 → k0 ≤ n0 → k1 ≤ n1 → k2 ≤ n2 →
      S k0 k1 k2 = true → S n0 k1 k2 = true := fun k0 k1 k2 h1 hle hk1 hk2 hS =>
    t n0 (fun j => S j k1 k2)
      (fun j hj1 hjn => hStep0 j k1 k2 hj1 hjn hk1 hk2) k0 n0 h1 hle (le_refl _) hS
  have hProp1 : ∀ k0 k1 k2, k0 ≤ n0 → 1 ≤ k1 → k1 ≤ n1 → k2 ≤ n2 →
      S k0 k1 k2 = true → S k0 n1 k2 = true := fun k0 k1 k2 hk0 h1 hle hk2 hS =>
    t n1 (fun j => S k0 j k2)
      (fun j hj1 hjn => hStep1 k0 j k2 hk0 hj1 hjn hk2) k1 n1 h1 hle (le_refl _) hS
  have hProp2 : ∀ k0 k1 k2, k0 ≤ n0 → k1 ≤ n1 → 1 ≤ k2 → k2 ≤ n2 →
      S k0 k1 k2 = true → S k0 k1 n2 = true := fun k0 k1 k2 hk0 hk1 h1 hle hS =>
    t n2 (fun j => S k0 k1 j)
      (fun j hj1 hjn => hStep2 k0 k1 j hk0 hk1 hj1 hjn) k2 n2 h1 hle (le_refl _) hS

  by_cases hSing0 : ∃ a, 1 ≤ a ∧ a ≤ n0 ∧ S a 0 0 = true
  · left
    rcases hSing0 with ⟨a, ha1, han, hSa⟩
    refine ⟨by omega, ?_⟩
    exact o n0 n1 n2 S hStep0
      (fun k1 k2 hk1 hk2 _ hS0 => by
        have hj := hUnion 0 k1 k2 a 0 0 (Nat.zero_le _) hk1 hk2 han (Nat.zero_le _) (Nat.zero_le _) hS0 hSa
        rw [show max 0 a = a by omega, show max k1 0 = k1 by omega, show max k2 0 = k2 by omega] at hj
        exact ⟨a, ha1, han, hj⟩)
      (fun _ => Or.inl ⟨a, ha1, han, hSa⟩)

  by_cases hSing1 : ∃ b, 1 ≤ b ∧ b ≤ n1 ∧ S 0 b 0 = true
  · right; left
    rcases hSing1 with ⟨b, hb1, hbn, hSb⟩
    refine ⟨by omega, ?_⟩
    rw [block1Bal_eq_perm]
    exact o n1 n0 n2 (fun k1 k0 k2 => S k0 k1 k2)
      (fun k1 k0 k2 h1 hlt hk0 hk2 => hStep1 k0 k1 k2 hk0 h1 hlt hk2)
      (fun k0 k2 hk0 hk2 _ hS0 => by
        have hj := hUnion k0 0 k2 0 b 0 hk0 (Nat.zero_le _) hk2 (Nat.zero_le _) hbn (Nat.zero_le _) hS0 hSb
        rw [show max k0 0 = k0 by omega, show max 0 b = b by omega, show max k2 0 = k2 by omega] at hj
        exact ⟨b, hb1, hbn, hj⟩)
      (fun _ => Or.inl ⟨b, hb1, hbn, hSb⟩)

  by_cases hSing2 : ∃ c, 1 ≤ c ∧ c ≤ n2 ∧ S 0 0 c = true
  · right; right
    rcases hSing2 with ⟨c, hc1, hcn, hSc⟩
    refine ⟨by omega, ?_⟩
    rw [block2Bal_eq_perm]
    exact o n2 n0 n1 (fun k2 k0 k1 => S k0 k1 k2)
      (fun k2 k0 k1 h1 hlt hk0 hk1 => hStep2 k0 k1 k2 hk0 hk1 h1 hlt)
      (fun k0 k1 hk0 hk1 _ hS0 => by
        have hj := hUnion k0 k1 0 0 0 c hk0 hk1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hcn hS0 hSc
        rw [show max k0 0 = k0 by omega, show max k1 0 = k1 by omega, show max 0 c = c by omega] at hj
        exact ⟨c, hc1, hcn, hj⟩)
      (fun _ => Or.inl ⟨c, hc1, hcn, hSc⟩)

  by_cases h011 : ∃ k1 k2, 1 ≤ k1 ∧ k1 ≤ n1 ∧ 1 ≤ k2 ∧ k2 ≤ n2 ∧ S 0 k1 k2 = true
  · by_cases h110 : ∃ k0 k1, 1 ≤ k0 ∧ k0 ≤ n0 ∧ 1 ≤ k1 ∧ k1 ≤ n1 ∧ S k0 k1 0 = true
    · have hExA : ∃ k1, 1 ≤ k1 ∧ k1 ≤ n1 ∧ S n0 k1 0 = true := by
        rcases h110 with ⟨k0, k1, hk01, hk0n, hk11, hk1n, hS⟩
        exact ⟨k1, hk11, hk1n, hProp0 k0 k1 0 hk01 hk0n hk1n (Nat.zero_le _) hS⟩
      have hExC : ∃ k1, 1 ≤ k1 ∧ k1 ≤ n1 ∧ S 0 k1 n2 = true := by
        rcases h011 with ⟨k1, k2, hk11, hk1n, hk21, hk2n, hS⟩
        exact ⟨k1, hk11, hk1n, hProp2 0 k1 k2 (Nat.zero_le _) hk1n hk21 hk2n hS⟩
      have hn0 : 1 ≤ n0 := by rcases h110 with ⟨k0, _, hk01, hk0n, _⟩; omega
      have hn1 : 1 ≤ n1 := by rcases hExA with ⟨k1, hk11, hk1n, _⟩; omega
      have hn2 : 1 ≤ n2 := by rcases h011 with ⟨_, k2, _, _, hk21, hk2n, _⟩; omega
      have hSpecA := G (fun k1 => S n0 k1 0) n1 n1 1 (le_refl 1) (by omega) hExA
      have hSpecC := G (fun k1 => S 0 k1 n2) n1 n1 1 (le_refl 1) (by omega) hExC
      let a1 := F (fun k1 => S n0 k1 0) 1 n1
      let c1 := F (fun k1 => S 0 k1 n2) 1 n1
      by_cases hCmp : a1 ≤ c1
      · left
        refine ⟨hn0, ?_⟩
        exact o n0 n1 n2 S hStep0
          (fun k1 k2 hk1 hk2 hnz hS0 => by
            have hk1_pos : 1 ≤ k1 := by
              by_cases h0 : k1 = 0
              · subst h0; exact False.elim (hSing2 ⟨k2, by omega, hk2, hS0⟩)
              · omega
            have hk2_pos : 1 ≤ k2 := by
              by_cases h0 : k2 = 0
              · subst h0; exact False.elim (hSing1 ⟨k1, by omega, hk1, hS0⟩)
              · omega
            have hTop2 : S 0 k1 n2 = true := hProp2 0 k1 k2 (Nat.zero_le _) hk1 hk2_pos hk2 hS0
            have hk1geC : c1 ≤ k1 := by
              by_cases hlt : k1 < c1
              · have hf := hSpecC.2.2.2 k1 hk1_pos hlt
                rw [hf] at hTop2; cases hTop2
              · omega
            have hj := hUnion 0 k1 k2 n0 a1 0 (Nat.zero_le _) hk1 hk2 (le_refl _) hSpecA.2.1 (Nat.zero_le _) hS0 hSpecA.2.2.1
            rw [show max 0 n0 = n0 by omega, show max k1 a1 = k1 by omega, show max k2 0 = k2 by omega] at hj
            exact ⟨n0, hn0, le_refl _, hj⟩)
          (fun _ => by
            right
            have hS0n10 : S 0 n1 0 = false := by
              cases h : S 0 n1 0 with
              | false => rfl
              | true => exact False.elim (hSing1 ⟨n1, hn1, le_refl _, h⟩)
            have hSn0n10 : S n0 n1 0 = true :=
              hProp1 n0 a1 0 (le_refl _) hSpecA.1 hSpecA.2.1 (Nat.zero_le _) hSpecA.2.2.1
            exact ⟨n0, n1, 0, hn0, le_refl _, le_refl _, Nat.zero_le _, Or.inl hn1, hS0n10, hSn0n10⟩)
      · right; right
        refine ⟨hn2, ?_⟩
        rw [block2Bal_eq_perm]
        exact o n2 n0 n1 (fun k2 k0 k1 => S k0 k1 k2)
          (fun k2 k0 k1 h1 hlt hk0 hk1 => hStep2 k0 k1 k2 hk0 hk1 h1 hlt)
          (fun k0 k1 hk0 hk1 hnz hS0 => by
            have hk0_pos : 1 ≤ k0 := by
              by_cases h0 : k0 = 0
              · subst h0; exact False.elim (hSing1 ⟨k1, by omega, hk1, hS0⟩)
              · omega
            have hk1_pos : 1 ≤ k1 := by
              by_cases h0 : k1 = 0
              · subst h0; exact False.elim (hSing0 ⟨k0, by omega, hk0, hS0⟩)
              · omega
            have hTop0 : S n0 k1 0 = true := hProp0 k0 k1 0 hk0_pos hk0 hk1 (Nat.zero_le _) hS0
            have hk1geA : a1 ≤ k1 := by
              by_cases hlt : k1 < a1
              · have hf := hSpecA.2.2.2 k1 hk1_pos hlt
                rw [hf] at hTop0; cases hTop0
              · omega
            have hj := hUnion k0 k1 0 0 c1 n2 hk0 hk1 (Nat.zero_le _) (Nat.zero_le _) hSpecC.2.1 (le_refl _) hS0 hSpecC.2.2.1
            rw [show max k0 0 = k0 by omega, show max k1 c1 = k1 by omega, show max 0 n2 = n2 by omega] at hj
            exact ⟨n2, hn2, le_refl _, hj⟩)
          (fun _ => by
            right
            have hS0n1 : S 0 n1 0 = false := by
              cases h : S 0 n1 0 with
              | false => rfl
              | true => exact False.elim (hSing1 ⟨n1, hn1, le_refl _, h⟩)
            have hS0n1n2 : S 0 n1 n2 = true :=
              hProp1 0 c1 n2 (Nat.zero_le _) hSpecC.1 hSpecC.2.1 (le_refl _) hSpecC.2.2.1
            exact ⟨n2, 0, n1, hn2, le_refl _, Nat.zero_le _, le_refl _, Or.inr hn1, hS0n1, hS0n1n2⟩)
    · have hn2 : 1 ≤ n2 := by rcases h011 with ⟨_, k2, _, _, hk21, hk2n, _⟩; omega
      right; right
      refine ⟨hn2, ?_⟩
      rw [block2Bal_eq_perm]
      exact o n2 n0 n1 (fun k2 k0 k1 => S k0 k1 k2)
        (fun k2 k0 k1 h1 hlt hk0 hk1 => hStep2 k0 k1 k2 hk0 hk1 h1 hlt)
        (fun k0 k1 hk0 hk1 hnz hS0 => by
          by_cases h0 : k0 = 0
          · subst h0; exact False.elim (hSing1 ⟨k1, by omega, hk1, hS0⟩)
          · by_cases h1 : k1 = 0
            · subst h1; exact False.elim (hSing0 ⟨k0, by omega, hk0, hS0⟩)
            · exact False.elim (h110 ⟨k0, k1, by omega, hk0, by omega, hk1, hS0⟩))
        (fun _ => by
          right
          rcases h011 with ⟨k1, k2, hk11, hk1n, hk21, hk2n, hS⟩
          have hS0 : S 0 k1 0 = false := by
            cases h : S 0 k1 0 with
            | false => rfl
            | true => exact False.elim (hSing1 ⟨k1, hk11, hk1n, h⟩)
          exact ⟨k2, 0, k1, hk21, hk2n, Nat.zero_le _, hk1n, Or.inr hk11, hS0, hS⟩)
  · rcases hNonDeg with ⟨k0w, k1w, k2w, hk0wn, hk1wn, hk2wn, hnzw, hSw⟩
    have hk0w_pos : 1 ≤ k0w := by
      by_cases h0 : k0w = 0
      · subst h0
        by_cases h1 : k1w = 0
        · subst h1; exact False.elim (hSing2 ⟨k2w, by omega, hk2wn, hSw⟩)
        · by_cases h2 : k2w = 0
          · subst h2; exact False.elim (hSing1 ⟨k1w, by omega, hk1wn, hSw⟩)
          · exact False.elim (h011 ⟨k1w, k2w, by omega, hk1wn, by omega, hk2wn, hSw⟩)
      · omega
    have hn0 : 1 ≤ n0 := by omega
    left
    refine ⟨hn0, ?_⟩
    exact o n0 n1 n2 S hStep0
      (fun k1 k2 hk1 hk2 hnz hS0 => by
        by_cases h1 : k1 = 0
        · subst h1; exact False.elim (hSing2 ⟨k2, by omega, hk2, hS0⟩)
        · by_cases h2 : k2 = 0
          · subst h2; exact False.elim (hSing1 ⟨k1, by omega, hk1, hS0⟩)
          · exact False.elim (h011 ⟨k1, k2, by omega, hk1, by omega, hk2, hS0⟩))
      (fun _ => by
        by_cases h12 : k1w = 0 ∧ k2w = 0
        · rw [h12.1, h12.2] at hSw
          exact Or.inl ⟨k0w, hk0w_pos, hk0wn, hSw⟩
        · right
          have hS0 : S 0 k1w k2w = false := by
            cases h : S 0 k1w k2w with
            | false => rfl
            | true =>
              by_cases h1 : k1w = 0
              · subst h1; exact False.elim (hSing2 ⟨k2w, by omega, hk2wn, h⟩)
              · by_cases h2 : k2w = 0
                · subst h2; exact False.elim (hSing1 ⟨k1w, by omega, hk1wn, h⟩)
                · exact False.elim (h011 ⟨k1w, k2w, by omega, hk1wn, by omega, hk2wn, h⟩)
          exact ⟨k0w, k1w, k2w, hk0w_pos, hk0wn, hk1wn, hk2wn, by omega, hS0, hSw⟩)

/- ### Part C: Finset Counting Bridge for 3-Block Exchangeable Union-Closed Families -/

private theorem subset_union_pair_of_max {α : Type*} [DecidableEq α]
    (W : Finset α) {k l : ℕ} (hmax : W.card = max k l) :
    ∃ U ⊆ W, ∃ V ⊆ W, U.card = k ∧ V.card = l ∧ U ∪ V = W := by
  by_cases hkl : k ≤ l
  · have hkW : k ≤ W.card := by omega
    have hlW : l = W.card := by omega
    obtain ⟨U, hUW, hUc⟩ := Finset.exists_subset_card_eq hkW
    refine ⟨U, hUW, W, Subset.rfl, hUc, hlW.symm, Finset.union_eq_right.mpr hUW⟩
  · have hkW : k = W.card := by omega
    have hlW : l ≤ W.card := by omega
    obtain ⟨V, hVW, hVc⟩ := Finset.exists_subset_card_eq hlW
    refine ⟨W, Subset.rfl, V, hVW, hkW.symm, hVc, Finset.union_eq_left.mpr hVW⟩

private theorem J {α : Type*} [DecidableEq α]
    (W : Finset α) {k : ℕ} (hk : 1 ≤ k) (hW : W.card = k + 1) :
    ∃ U ⊆ W, ∃ V ⊆ W, U.card = k ∧ V.card = k ∧ U ∪ V = W := by
  have h1 : 1 < W.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
  refine ⟨W.erase a, Finset.erase_subset a W, W.erase b, Finset.erase_subset b W, ?_, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem ha, hW]; omega
  · rw [Finset.card_erase_of_mem hb, hW]; omega
  · ext x
    simp only [Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
    · intro hx
      by_cases hxa : x = a
      · subst hxa; right; exact ⟨hab, hx⟩
      · left; exact ⟨hxa, hx⟩

private theorem inter_block_union {m : ℕ} (B0 B1 B2 U0 U1 U2 : Finset (Fin m))
    (h01 : Disjoint B0 B1) (h02 : Disjoint B0 B2) (h12 : Disjoint B1 B2)
    (hU0 : U0 ⊆ B0) (hU1 : U1 ⊆ B1) (hU2 : U2 ⊆ B2) :
    (U0 ∪ U1 ∪ U2) ∩ B0 = U0 ∧
    (U0 ∪ U1 ∪ U2) ∩ B1 = U1 ∧
    (U0 ∪ U1 ∪ U2) ∩ B2 = U2 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> simp only [Finset.mem_inter, Finset.mem_union]
  · constructor
    · rintro ⟨(hi0 | hi1) | hi2, hiB0⟩
      · exact hi0
      · exact False.elim (Finset.disjoint_left.mp h01 hiB0 (hU1 hi1))
      · exact False.elim (Finset.disjoint_left.mp h02 hiB0 (hU2 hi2))
    · intro hi0
      exact ⟨Or.inl (Or.inl hi0), hU0 hi0⟩
  · constructor
    · rintro ⟨(hi0 | hi1) | hi2, hiB1⟩
      · exact False.elim (Finset.disjoint_left.mp h01 (hU0 hi0) hiB1)
      · exact hi1
      · exact False.elim (Finset.disjoint_left.mp h12 hiB1 (hU2 hi2))
    · intro hi1
      exact ⟨Or.inl (Or.inr hi1), hU1 hi1⟩
  · constructor
    · rintro ⟨(hi0 | hi1) | hi2, hiB2⟩
      · exact False.elim (Finset.disjoint_left.mp h02 (hU0 hi0) hiB2)
      · exact False.elim (Finset.disjoint_left.mp h12 (hU1 hi1) hiB2)
      · exact hi2
    · intro hi2
      exact ⟨Or.inr hi2, hU2 hi2⟩

private theorem y {α : Type*} [DecidableEq α] (B : Finset α) (g : ℕ → ℤ) :
    ∑ U ∈ B.powerset, g U.card =
      ∑ k ∈ Finset.range (B.card + 1), (B.card.choose k : ℤ) * g k := by
  have hmem : ∀ U ∈ B.powerset, U.card ∈ Finset.range (B.card + 1) := fun U hU =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hU)))
  rw [← Finset.sum_fiberwise_of_maps_to hmem]
  apply Finset.sum_congr rfl
  intro k _
  have hfilt : B.powerset.filter (fun U => U.card = k) = B.powersetCard k := by
    ext U; simp [Finset.mem_powersetCard]
  rw [Finset.sum_congr rfl (fun U hU => by rw [(Finset.mem_filter.mp hU).2]),
      Finset.sum_const, hfilt, Finset.card_powersetCard, nsmul_eq_mul]

private theorem I {m : ℕ}
    (B0 B1 B2 : Finset (Fin m))
    (hcov : ∀ i : Fin m, i ∈ B0 ∨ i ∈ B1 ∨ i ∈ B2)
    (h01 : Disjoint B0 B1) (h02 : Disjoint B0 B2) (h12 : Disjoint B1 B2)
    (g : Finset (Fin m) → ℤ) :
    (∑ X : Finset (Fin m), g X) =
      ∑ U0 ∈ B0.powerset, ∑ U1 ∈ B1.powerset, ∑ U2 ∈ B2.powerset, g (U0 ∪ U1 ∪ U2) := by
  have hbij :
      (∑ X : Finset (Fin m), g X) =
        ∑ p ∈ B0.powerset ×ˢ (B1.powerset ×ˢ B2.powerset), g (p.1 ∪ p.2.1 ∪ p.2.2) := by
    refine Finset.sum_bij (fun X _ => (X ∩ B0, (X ∩ B1, X ∩ B2))) ?_ ?_ ?_ ?_
    · intro X _
      exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          Finset.mem_powerset.mpr Finset.inter_subset_right⟩⟩
    · intro X _ Y _ hXY
      simp only [Prod.mk.injEq] at hXY
      ext i
      rcases hcov i with hi | hi | hi
      · have := Finset.ext_iff.mp hXY.1 i; simpa [hi] using this
      · have := Finset.ext_iff.mp hXY.2.1 i; simpa [hi] using this
      · have := Finset.ext_iff.mp hXY.2.2 i; simpa [hi] using this
    · rintro ⟨U0, U1, U2⟩ hp
      obtain ⟨hU0, hU12⟩ := Finset.mem_product.mp hp
      obtain ⟨hU1, hU2⟩ := Finset.mem_product.mp hU12
      obtain ⟨e0, e1, e2⟩ := inter_block_union B0 B1 B2 U0 U1 U2 h01 h02 h12
        (Finset.mem_powerset.mp hU0) (Finset.mem_powerset.mp hU1) (Finset.mem_powerset.mp hU2)
      exact ⟨U0 ∪ U1 ∪ U2, Finset.mem_univ _, by rw [e0, e1, e2]⟩
    · intro X _
      have hEq : X = (X ∩ B0) ∪ (X ∩ B1) ∪ (X ∩ B2) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hi
          rcases hcov i with hb | hb | hb
          · exact Or.inl (Or.inl ⟨hi, hb⟩)
          · exact Or.inl (Or.inr ⟨hi, hb⟩)
          · exact Or.inr ⟨hi, hb⟩
        · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
      conv_lhs => rw [hEq]
  rw [hbij, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro U0 _
  rw [Finset.sum_product]

private theorem H {m : ℕ}
    (A : Finset (Finset (Fin m))) (B : Finset (Fin m)) :
    (∑ X ∈ A, ((X ∩ B).card : ℤ)) =
      ∑ i ∈ B, ((A.filter (fun X => i ∈ X)).card : ℤ) := by
  have h1 : (∑ X ∈ A, ((X ∩ B).card : ℤ)) =
      ∑ X ∈ A, ∑ i ∈ B, (if i ∈ X then (1 : ℤ) else 0) := by
    apply Finset.sum_congr rfl
    intro X _
    rw [← Finset.sum_filter]
    have hf : B.filter (fun i => i ∈ X) = X ∩ B := by
      ext i; simp [and_comm]
    rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem exists_freq_ge_half_of_block_nonneg {m : ℕ}
    (A : Finset (Finset (Fin m))) (B0 B1 B2 : Finset (Fin m))
    (S : ℕ → ℕ → ℕ → Bool)
    (hSiff : ∀ X : Finset (Fin m),
      X ∈ A ↔ S (X ∩ B0).card (X ∩ B1).card (X ∩ B2).card = true)
    (hcov : ∀ i : Fin m, i ∈ B0 ∨ i ∈ B1 ∨ i ∈ B2)
    (h01 : Disjoint B0 B1) (h02 : Disjoint B0 B2) (h12 : Disjoint B1 B2)
    (hne : 1 ≤ B0.card)
    (hbal : 0 ≤ s B0.card B1.card B2.card S) :
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card := by
  have hId : s B0.card B1.card B2.card S =
      2 * (∑ i ∈ B0, ((A.filter (fun X => i ∈ X)).card : ℤ)) - (B0.card : ℤ) * (A.card : ℤ) := by
    have hL : s B0.card B1.card B2.card S =
        ∑ U0 ∈ B0.powerset, ∑ U1 ∈ B1.powerset, ∑ U2 ∈ B2.powerset,
          (if S U0.card U1.card U2.card = true then (2 * (U0.card : ℤ) - (B0.card : ℤ)) else 0) := by
      have hInner : ∀ k1 ∈ Finset.range (B1.card + 1), ∀ k2 ∈ Finset.range (B2.card + 1),
          ((B1.card.choose k1 * B2.card.choose k2 : ℕ) : ℤ) * w B0.card (fun k0 => S k0 k1 k2) =
          ((B1.card.choose k1 : ℤ) * ((B2.card.choose k2 : ℤ) *
            ∑ U0 ∈ B0.powerset, if S U0.card k1 k2 = true then (2 * (U0.card : ℤ) - (B0.card : ℤ)) else 0)) := by
        intro k1 _ k2 _
        rw [y B0 (fun k0 => if S k0 k1 k2 = true then (2 * (k0 : ℤ) - (B0.card : ℤ)) else 0)]
        unfold w u
        have hcongr : ∑ k0 ∈ Finset.range (B0.card + 1), (B0.card.choose k0 : ℤ) *
              (if S k0 k1 k2 = true then (2 * (k0 : ℤ) - (B0.card : ℤ)) else 0) =
            ∑ k0 ∈ Finset.range (B0.card + 1),
              if S k0 k1 k2 = true then (2 * (k0 : ℤ) - (B0.card : ℤ)) * (B0.card.choose k0 : ℤ) else 0 := by
          apply Finset.sum_congr rfl
          intro k0 _
          cases S k0 k1 k2 <;> simp [mul_comm]
        rw [hcongr]
        push_cast
        ring
      have hOuter1 : s B0.card B1.card B2.card S =
          ∑ k1 ∈ Finset.range (B1.card + 1), (B1.card.choose k1 : ℤ) *
            ∑ k2 ∈ Finset.range (B2.card + 1), (B2.card.choose k2 : ℤ) *
              ∑ U0 ∈ B0.powerset, if S U0.card k1 k2 = true then (2 * (U0.card : ℤ) - (B0.card : ℤ)) else 0 := by
        unfold s
        apply Finset.sum_congr rfl
        intro k1 hk1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k2 hk2 => hInner k1 hk1 k2 hk2)
      rw [hOuter1]
      simp_rw [← y B2]
      simp_rw [← y B1]
      have hSwap20 : (∑ U1 ∈ B1.powerset, ∑ U2 ∈ B2.powerset, ∑ U0 ∈ B0.powerset,
          (if S U0.card U1.card U2.card = true then (2 * (U0.card : ℤ) - (B0.card : ℤ)) else 0)) =
          ∑ U1 ∈ B1.powerset, ∑ U0 ∈ B0.powerset, ∑ U2 ∈ B2.powerset,
            (if S U0.card U1.card U2.card = true then (2 * (U0.card : ℤ) - (B0.card : ℤ)) else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hSwap20, Finset.sum_comm]
    have hR : (∑ X ∈ A, (2 * ((X ∩ B0).card : ℤ) - (B0.card : ℤ))) =
        2 * (∑ i ∈ B0, ((A.filter (fun X => i ∈ X)).card : ℤ)) - (B0.card : ℤ) * (A.card : ℤ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, H,
          Finset.sum_const, nsmul_eq_mul, mul_comm (A.card : ℤ)]
    have hBridge : s B0.card B1.card B2.card S =
        ∑ X ∈ A, (2 * ((X ∩ B0).card : ℤ) - (B0.card : ℤ)) := by
      rw [hL]
      symm
      have hAll : Finset.univ.filter (fun X : Finset (Fin m) => X ∈ A) = A := by
        ext X; simp
      have hEq1 : (∑ X ∈ A, (2 * ((X ∩ B0).card : ℤ) - (B0.card : ℤ))) =
          ∑ X : Finset (Fin m),
            if S (X ∩ B0).card (X ∩ B1).card (X ∩ B2).card = true
            then (2 * ((X ∩ B0).card : ℤ) - (B0.card : ℤ)) else 0 := by
        rw [← hAll, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro X _
        simp only [hSiff X]
      rw [hEq1, I B0 B1 B2 hcov h01 h02 h12]
      apply Finset.sum_congr rfl
      intro U0 hU0
      apply Finset.sum_congr rfl
      intro U1 hU1
      apply Finset.sum_congr rfl
      intro U2 hU2
      obtain ⟨e0, e1, e2⟩ := inter_block_union B0 B1 B2 U0 U1 U2 h01 h02 h12
        (Finset.mem_powerset.mp hU0) (Finset.mem_powerset.mp hU1) (Finset.mem_powerset.mp hU2)
      rw [e0, e1, e2]
    rw [hBridge, hR]
  rw [hId] at hbal
  have hAvg : (B0.card : ℤ) * (A.card : ℤ) ≤
      2 * (∑ i ∈ B0, ((A.filter (fun X => i ∈ X)).card : ℤ)) := by linarith
  have hExists : ∃ i ∈ B0, (A.card : ℤ) ≤ 2 * ((A.filter (fun X => i ∈ X)).card : ℤ) := by
    by_contra! hLt
    have hBne : B0.Nonempty := Finset.card_pos.mp hne
    have hSumLt := Finset.sum_lt_sum_of_nonempty hBne (fun i hi => hLt i hi)
    have hMul : (∑ _i ∈ B0, (A.card : ℤ)) = (B0.card : ℤ) * (A.card : ℤ) := by
      simp
    rw [← Finset.mul_sum, hMul] at hSumLt
    linarith
  obtain ⟨i, _, hi⟩ := hExists
  refine ⟨i, ?_⟩
  have hq : ((A.card : ℤ) : ℚ) ≤ (2 * ((A.filter (fun X => i ∈ X)).card : ℤ) : ℚ) := by
    exact_mod_cast hi
  push_cast at hq
  linarith

private theorem step_of_color_perm {m : ℕ}
    (A : Finset (Finset (Fin m)))
    (huc : UnionClosed.IsUnionClosed A)
    (B0 B1 B2 : Finset (Fin m))
    (h01 : Disjoint B0 B1) (h02 : Disjoint B0 B2) (h12 : Disjoint B1 B2)
    (S : ℕ → ℕ → ℕ → Bool)
    (hSiff : ∀ X : Finset (Fin m),
      X ∈ A ↔ S (X ∩ B0).card (X ∩ B1).card (X ∩ B2).card = true)
    (k0 k1 k2 : ℕ) (hk01 : 1 ≤ k0) (hk0n : k0 < B0.card) (hk1n : k1 ≤ B1.card) (hk2n : k2 ≤ B2.card)
    (hSk : S k0 k1 k2 = true) :
    S (k0 + 1) k1 k2 = true := by
  obtain ⟨W, hWB0, hWc⟩ := Finset.exists_subset_card_eq (by omega : k0 + 1 ≤ B0.card)
  obtain ⟨U0, hU0W, V0, hV0W, hU0c, hV0c, hUV0⟩ := J W hk01 hWc
  obtain ⟨U1, hU1B1, hU1c⟩ := Finset.exists_subset_card_eq hk1n
  obtain ⟨U2, hU2B2, hU2c⟩ := Finset.exists_subset_card_eq hk2n
  have hXmem : U0 ∪ U1 ∪ U2 ∈ A := by
    rw [hSiff]
    obtain ⟨e0, e1, e2⟩ := inter_block_union B0 B1 B2 U0 U1 U2 h01 h02 h12
      (hU0W.trans hWB0) hU1B1 hU2B2
    rw [e0, e1, e2, hU0c, hU1c, hU2c]
    exact hSk
  have hYmem : V0 ∪ U1 ∪ U2 ∈ A := by
    rw [hSiff]
    obtain ⟨e0, e1, e2⟩ := inter_block_union B0 B1 B2 V0 U1 U2 h01 h02 h12
      (hV0W.trans hWB0) hU1B1 hU2B2
    rw [e0, e1, e2, hV0c, hU1c, hU2c]
    exact hSk
  have hUn : (U0 ∪ U1 ∪ U2) ∪ (V0 ∪ U1 ∪ U2) ∈ A := huc _ hXmem _ hYmem
  have hEq : (U0 ∪ U1 ∪ U2) ∪ (V0 ∪ U1 ∪ U2) = W ∪ U1 ∪ U2 := by
    ext x
    simp only [Finset.mem_union]
    rw [← hUV0]
    simp only [Finset.mem_union]
    tauto
  rw [hEq, hSiff] at hUn
  obtain ⟨e0, e1, e2⟩ := inter_block_union B0 B1 B2 W U1 U2 h01 h02 h12 hWB0 hU1B1 hU2B2
  rw [e0, e1, e2, hWc, hU1c, hU2c] at hUn
  exact hUn

end e

theorem OMA.solution : OMA.R_UnionClosed_union_closed_R2.H1 := by
  intro m A _hNe huc hEx ⟨c, hinv⟩
  let B0 : Finset (Fin m) := Finset.univ.filter (fun i => c i = 0)
  let B1 : Finset (Fin m) := Finset.univ.filter (fun i => c i = 1)
  let B2 : Finset (Fin m) := Finset.univ.filter (fun i => c i = 2)
  have hcov : ∀ i : Fin m, i ∈ B0 ∨ i ∈ B1 ∨ i ∈ B2 := by
    intro i
    have hci : c i = 0 ∨ c i = 1 ∨ c i = 2 := by
      rcases hval : c i with ⟨v, hv⟩
      match v with
      | 0 => left; rfl
      | 1 => right; left; rfl
      | 2 => right; right; rfl
      | _ + 3 => omega
    rcases hci with hci | hci | hci
    · left; simp [B0, hci]
    · right; left; simp [B1, hci]
    · right; right; simp [B2, hci]
  have h01 : Disjoint B0 B1 := Finset.disjoint_left.mpr fun i hi0 hi1 => by
    simp [B0, B1] at hi0 hi1; rw [hi0] at hi1; cases hi1
  have h02 : Disjoint B0 B2 := Finset.disjoint_left.mpr fun i hi0 hi2 => by
    simp [B0, B2] at hi0 hi2; rw [hi0] at hi2; cases hi2
  have h12 : Disjoint B1 B2 := Finset.disjoint_left.mpr fun i hi1 hi2 => by
    simp [B1, B2] at hi1 hi2; rw [hi1] at hi2; cases hi2
  classical
  let S : ℕ → ℕ → ℕ → Bool := fun k0 k1 k2 =>
    decide (∃ X ∈ A, (X ∩ B0).card = k0 ∧ (X ∩ B1).card = k1 ∧ (X ∩ B2).card = k2)
  have hSiff : ∀ X : Finset (Fin m),
      X ∈ A ↔ S (X ∩ B0).card (X ∩ B1).card (X ∩ B2).card = true := by
    intro X
    simp only [S, decide_eq_true_eq]
    constructor
    · intro hX; exact ⟨X, hX, rfl, rfl, rfl⟩
    · rintro ⟨Y, hYA, hk0, hk1, hk2⟩
      refine (hinv X Y ?_).mpr hYA
      intro r
      fin_cases r <;> dsimp
      · have hX0 : X.filter (fun i => c i = 0) = X ∩ B0 := by ext i; simp [B0]
        have hY0 : Y.filter (fun i => c i = 0) = Y ∩ B0 := by ext i; simp [B0]
        rw [hX0, hY0, hk0]
      · have hX1 : X.filter (fun i => c i = 1) = X ∩ B1 := by ext i; simp [B1]
        have hY1 : Y.filter (fun i => c i = 1) = Y ∩ B1 := by ext i; simp [B1]
        rw [hX1, hY1, hk1]
      · have hX2 : X.filter (fun i => c i = 2) = X ∩ B2 := by ext i; simp [B2]
        have hY2 : Y.filter (fun i => c i = 2) = Y ∩ B2 := by ext i; simp [B2]
        rw [hX2, hY2, hk2]
  have hStep0 : ∀ k0 k1 k2, 1 ≤ k0 → k0 < B0.card → k1 ≤ B1.card → k2 ≤ B2.card →
      S k0 k1 k2 = true → S (k0 + 1) k1 k2 = true := fun k0 k1 k2 hk01 hk0n hk1n hk2n hSk =>
    e.step_of_color_perm A huc B0 B1 B2 h01 h02 h12 S hSiff k0 k1 k2
      hk01 hk0n hk1n hk2n hSk
  have hSiff1 : ∀ X : Finset (Fin m),
      X ∈ A ↔ S (X ∩ B0).card (X ∩ B1).card (X ∩ B2).card = true := hSiff
  have hStep1 : ∀ k0 k1 k2, k0 ≤ B0.card → 1 ≤ k1 → k1 < B1.card → k2 ≤ B2.card →
      S k0 k1 k2 = true → S k0 (k1 + 1) k2 = true := fun k0 k1 k2 hk0n hk11 hk1n hk2n hSk =>
    e.step_of_color_perm A huc B1 B0 B2 h01.symm h12 h02
      (fun k1' k0' k2' => S k0' k1' k2')
      (fun X => by simpa only [] using hSiff X)
      k1 k0 k2 hk11 hk1n hk0n hk2n hSk
  have hStep2 : ∀ k0 k1 k2, k0 ≤ B0.card → k1 ≤ B1.card → 1 ≤ k2 → k2 < B2.card →
      S k0 k1 k2 = true → S k0 k1 (k2 + 1) = true := fun k0 k1 k2 hk0n hk1n hk21 hk2n hSk =>
    e.step_of_color_perm A huc B2 B0 B1 h02.symm h12.symm h01
      (fun k2' k0' k1' => S k0' k1' k2')
      (fun X => by simpa only [] using hSiff X)
      k2 k0 k1 hk21 hk2n hk0n hk1n hSk
  have hUnion : ∀ k0 k1 k2 l0 l1 l2,
      k0 ≤ B0.card → k1 ≤ B1.card → k2 ≤ B2.card →
      l0 ≤ B0.card → l1 ≤ B1.card → l2 ≤ B2.card →
      S k0 k1 k2 = true → S l0 l1 l2 = true →
      S (max k0 l0) (max k1 l1) (max k2 l2) = true := by
    intro k0 k1 k2 l0 l1 l2 hk0 hk1 hk2 hl0 hl1 hl2 hSk hSl
    obtain ⟨W0, hW0, hW0c⟩ := Finset.exists_subset_card_eq (Nat.max_le.mpr ⟨hk0, hl0⟩)
    obtain ⟨W1, hW1, hW1c⟩ := Finset.exists_subset_card_eq (Nat.max_le.mpr ⟨hk1, hl1⟩)
    obtain ⟨W2, hW2, hW2c⟩ := Finset.exists_subset_card_eq (Nat.max_le.mpr ⟨hk2, hl2⟩)
    obtain ⟨U0, hU0W, V0, hV0W, hU0c, hV0c, hUV0⟩ := e.subset_union_pair_of_max W0 hW0c
    obtain ⟨U1, hU1W, V1, hV1W, hU1c, hV1c, hUV1⟩ := e.subset_union_pair_of_max W1 hW1c
    obtain ⟨U2, hU2W, V2, hV2W, hU2c, hV2c, hUV2⟩ := e.subset_union_pair_of_max W2 hW2c
    have hXmem : U0 ∪ U1 ∪ U2 ∈ A := by
      rw [hSiff]
      obtain ⟨e0, e1, e2⟩ := e.inter_block_union B0 B1 B2 U0 U1 U2 h01 h02 h12
        (hU0W.trans hW0) (hU1W.trans hW1) (hU2W.trans hW2)
      rw [e0, e1, e2, hU0c, hU1c, hU2c]
      exact hSk
    have hYmem : V0 ∪ V1 ∪ V2 ∈ A := by
      rw [hSiff]
      obtain ⟨e0, e1, e2⟩ := e.inter_block_union B0 B1 B2 V0 V1 V2 h01 h02 h12
        (hV0W.trans hW0) (hV1W.trans hW1) (hV2W.trans hW2)
      rw [e0, e1, e2, hV0c, hV1c, hV2c]
      exact hSl
    have hUn : (U0 ∪ U1 ∪ U2) ∪ (V0 ∪ V1 ∪ V2) ∈ A := huc _ hXmem _ hYmem
    have hEq : (U0 ∪ U1 ∪ U2) ∪ (V0 ∪ V1 ∪ V2) = W0 ∪ W1 ∪ W2 := by
      ext x
      simp only [Finset.mem_union]
      rw [← hUV0, ← hUV1, ← hUV2]
      simp only [Finset.mem_union]
      tauto
    rw [hEq, hSiff] at hUn
    obtain ⟨e0, e1, e2⟩ := e.inter_block_union B0 B1 B2 W0 W1 W2 h01 h02 h12 hW0 hW1 hW2
    rw [e0, e1, e2, hW0c, hW1c, hW2c] at hUn
    exact hUn
  have hNonDeg : ∃ k0 k1 k2, k0 ≤ B0.card ∧ k1 ≤ B1.card ∧ k2 ≤ B2.card ∧
      (1 ≤ k0 ∨ 1 ≤ k1 ∨ 1 ≤ k2) ∧ S k0 k1 k2 = true := by
    obtain ⟨X, hXA, hXne⟩ := hEx
    obtain ⟨i, hiX⟩ := Finset.nonempty_iff_ne_empty.mpr hXne
    refine ⟨(X ∩ B0).card, (X ∩ B1).card, (X ∩ B2).card,
      Finset.card_le_card Finset.inter_subset_right,
      Finset.card_le_card Finset.inter_subset_right,
      Finset.card_le_card Finset.inter_subset_right, ?_, (hSiff X).mp hXA⟩
    rcases hcov i with hb | hb | hb
    · left; exact Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨hiX, hb⟩⟩
    · right; left; exact Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨hiX, hb⟩⟩
    · right; right; exact Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨hiX, hb⟩⟩
  rcases e.three_block_uc_half_any B0.card B1.card B2.card S
      hStep0 hStep1 hStep2 hUnion hNonDeg with ⟨hn0, hb0⟩ | ⟨hn1, hb1⟩ | ⟨hn2, hb2⟩
  · exact e.exists_freq_ge_half_of_block_nonneg A B0 B1 B2 S
      hSiff hcov h01 h02 h12 hn0 hb0
  · rw [e.block1Bal_eq_perm] at hb1
    exact e.exists_freq_ge_half_of_block_nonneg A B1 B0 B2
      (fun k1 k0 k2 => S k0 k1 k2)
      (fun X => by simpa only [] using hSiff X)
      (fun i => by rcases hcov i with h | h | h <;> tauto)
      h01.symm h12 h02 hn1 hb1
  · rw [e.block2Bal_eq_perm] at hb2
    exact e.exists_freq_ge_half_of_block_nonneg A B2 B0 B1
      (fun k2 k0 k1 => S k0 k1 k2)
      (fun X => by simpa only [] using hSiff X)
      (fun i => by rcases hcov i with h | h | h <;> tauto)
      h02.symm h12.symm h01 hn2 hb2
