import OMAStatements.S_oeis_a158793

/-! Proof of Mathar's conjecture for A158793 (known-result formalization of an OEIS conjecture).
2 T(n,1) = Sum_k (-1)^(n-k) C(n,k) C(2k,k) - (-1)^n; that alternating sum equals the central trinomial
coefficient t(n) (both satisfy the same order-2 recurrence, Zeilberger certificates). With m = n - 1,
t(m+1) = P(m) + Q(m) by Pascal, and P(m) - Q(m) = (-1)^m by a telescoping recurrence, where
P(m) = Sum_i C(m+1,i) C(m-i,i) is A113682(m) after reflecting the sum. -/

namespace OMA.S_oeis_a158793

open Finset

lemma L1 (N j : ℕ) : (N.choose j : ℚ) = ((N + 1).choose j : ℚ) * ((N : ℚ) + 1 - j) / ((N : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  have h := Nat.choose_mul_succ_eq N j
  rcases le_or_gt j (N + 1) with hj | hj
  · have e : (((N + 1 - j : ℕ)) : ℚ) = (N : ℚ) + 1 - j := by push_cast [hj]; ring
    rw [← e]; exact_mod_cast h
  · rw [Nat.choose_eq_zero_of_lt hj, Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- `C(n+1,k+1) = (n+1) C(n,k)/(k+1)` -/
lemma L3 (n k : ℕ) : ((n + 1).choose (k + 1) : ℚ) = ((n : ℚ) + 1) * (n.choose k : ℚ) / ((k : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  have h := Nat.add_one_mul_choose_eq n k
  exact_mod_cast h.symm

lemma cbS (k : ℕ) : ((k + 1).centralBinom : ℚ) = 2 * (2 * (k : ℚ) + 1) * (k.centralBinom : ℚ) / ((k : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  have h := Nat.succ_mul_centralBinom_succ k
  have : ((k + 1 : ℕ) : ℚ) * ((k + 1).centralBinom : ℚ) = 2 * (2 * (k : ℕ) + 1) * (k.centralBinom : ℚ) := by
    exact_mod_cast h
  push_cast at this; linarith

lemma cb1 : Nat.centralBinom 1 = 2 := by decide

/-! ### the alternating sum `a(n) = Σ (-1)^k C(n,k) C(2k,k)` -/
noncomputable def fa (n k : ℕ) : ℚ := (-1) ^ k * (n.choose k : ℚ) * (k.centralBinom : ℚ)
noncomputable def ga (n : ℕ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => (-1) ^ k * ((k : ℚ) + 1) * (n.choose k : ℚ) * ((k + 1).centralBinom : ℚ)

lemma ptA (p k : ℕ) : ((p : ℚ) + 2) * fa (p + 2) k + (2 * (p : ℚ) + 3) * fa (p + 1) k - 3 * ((p : ℚ) + 1) * fa p k
    = ga (p + 1) (k + 1) - ga (p + 1) k := by
  rcases k with _ | j
  · simp [fa, ga, cb1]; ring
  · simp only [fa, ga]
    have e1 : ((p + 1).choose (j + 1) : ℚ) = ((p + 2).choose (j + 1) : ℚ) * ((p : ℚ) + 1 - j) / ((p : ℚ) + 2) := by
      rw [L1 (p + 1) (j + 1)]; push_cast; ring_nf
    have e2 : (p.choose (j + 1) : ℚ) = ((p + 1).choose (j + 1) : ℚ) * ((p : ℚ) - j) / ((p : ℚ) + 1) := by
      rw [L1 p (j + 1)]; push_cast; ring_nf
    have e3 : ((p + 1).choose j : ℚ) = ((p + 2).choose (j + 1) : ℚ) * ((j : ℚ) + 1) / ((p : ℚ) + 2) := by
      rw [L3 (p + 1) j]; push_cast; field_simp; ring
    rw [cbS (j + 1), e2, e1, e3]
    push_cast
    field_simp
    ring

noncomputable def sa (n : ℕ) : ℚ := ∑ k ∈ range (n + 1), fa n k

lemma sa_ext (n M : ℕ) (h : n + 1 ≤ M) : ∑ k ∈ range M, fa n k = sa n := by
  unfold sa; symm
  apply Finset.sum_subset
  · intro x hx; simp at hx ⊢; omega
  · intro x hx hx'; simp at hx hx'; unfold fa; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma recA (p : ℕ) : ((p : ℚ) + 2) * sa (p + 2) + (2 * (p : ℚ) + 3) * sa (p + 1) - 3 * ((p : ℚ) + 1) * sa p = 0 := by
  rw [← sa_ext (p + 2) (p + 3) (by omega), ← sa_ext (p + 1) (p + 3) (by omega), ← sa_ext p (p + 3) (by omega)]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp_rw [ptA]
  rw [Finset.sum_range_sub (fun k => ga (p + 1) k)]
  simp only [ga]
  rw [Nat.choose_eq_zero_of_lt (by omega : p + 1 < p + 2)]; simp

/-! ### trinomial `τ(n) = Σ C(n,2i) C(2i,i)` -/
noncomputable def ft (n i : ℕ) : ℚ := (n.choose (2 * i) : ℚ) * (i.centralBinom : ℚ)
noncomputable def gt (p : ℕ) : ℕ → ℚ
  | 0 => 0
  | i + 1 => -4 * ((p : ℚ) + 1) * (p.choose (2 * i) : ℚ) * (i.centralBinom : ℚ)

lemma ptT (p i : ℕ) : ((p : ℚ) + 2) * ft (p + 2) i - (2 * (p : ℚ) + 3) * ft (p + 1) i - 3 * ((p : ℚ) + 1) * ft p i
    = gt p (i + 1) - gt p i := by
  rcases i with _ | j
  · simp [ft, gt]; ring
  · simp only [ft, gt]
    have h2 : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
    have e1 : ((p + 1).choose (2 * (j + 1)) : ℚ) = ((p + 2).choose (2 * (j + 1)) : ℚ) * ((p : ℚ) - 2 * j) / ((p : ℚ) + 2) := by
      rw [L1 (p + 1) (2 * (j + 1))]; push_cast; ring_nf
    have e2 : (p.choose (2 * (j + 1)) : ℚ) = ((p + 1).choose (2 * (j + 1)) : ℚ) * ((p : ℚ) - 1 - 2 * j) / ((p : ℚ) + 1) := by
      rw [L1 p (2 * (j + 1))]; push_cast; ring_nf
    have e3 : ((p + 2).choose (2 * (j + 1)) : ℚ) = ((p : ℚ) + 2) * ((p : ℚ) + 1) * (p.choose (2 * j) : ℚ)
        / ((2 * (j : ℚ) + 2) * (2 * (j : ℚ) + 1)) := by
      rw [h2, L3 (p + 1) (2 * j + 1), L3 p (2 * j)]; push_cast; field_simp; ring
    rw [cbS j, e2, e1, e3]
    push_cast
    field_simp
    ring

noncomputable def tau (n : ℕ) : ℚ := ∑ i ∈ range (n + 1), ft n i

lemma tau_ext (n M : ℕ) (h : n + 1 ≤ M) : ∑ i ∈ range M, ft n i = tau n := by
  unfold tau; symm
  apply Finset.sum_subset
  · intro x hx; simp at hx ⊢; omega
  · intro x hx hx'; simp at hx hx'; unfold ft; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma recT (p : ℕ) : ((p : ℚ) + 2) * tau (p + 2) - (2 * (p : ℚ) + 3) * tau (p + 1) - 3 * ((p : ℚ) + 1) * tau p = 0 := by
  rw [← tau_ext (p + 2) (p + 3) (by omega), ← tau_ext (p + 1) (p + 3) (by omega), ← tau_ext p (p + 3) (by omega)]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  simp_rw [ptT]
  rw [Finset.sum_range_sub (fun i => gt p i)]
  simp only [gt]
  rw [Nat.choose_eq_zero_of_lt (by omega : p < 2 * (p + 2))]; simp

lemma sa_tau : ∀ n : ℕ, (-1) ^ n * sa n = tau n
  | 0 => by simp [sa, tau, fa, ft]
  | 1 => by simp [sa, tau, fa, ft, Finset.sum_range_succ, cb1]; norm_num
  | p + 2 => by
      have h0 := sa_tau p
      have h1 := sa_tau (p + 1)
      have hA := recA p
      have hT := recT p
      have hne : ((p : ℚ) + 2) ≠ 0 := by positivity
      apply mul_left_cancel₀ hne
      have e1 : ((-1 : ℚ) ^ (p + 2)) = (-1) ^ p := by ring
      have e2 : ((-1 : ℚ) ^ (p + 1)) = -(-1) ^ p := by ring
      rw [e2] at h1; rw [e1]
      linear_combination (-1 : ℚ) ^ p * hA - hT + (2 * (p : ℚ) + 3) * h1 + 3 * ((p : ℚ) + 1) * h0

/-! ### the signed sum `σ(m) = P(m) - Q(m) = (-1)^m` -/
noncomputable def bt (m i : ℕ) : ℚ := ((m + 1).choose i : ℚ) * ((m - i).choose i : ℚ)
noncomputable def qt (m j : ℕ) : ℚ := ((m + 1).choose (j + 1) : ℚ) * ((m - (j + 1)).choose j : ℚ)
noncomputable def Fs (m : ℕ) : ℕ → ℚ
  | 0 => bt m 0
  | j + 1 => if j + 1 ≤ m then bt m (j + 1) - qt m j else 0
noncomputable def Gs (m : ℕ) : ℕ → ℚ
  | 0 => 0
  | i + 1 => 2 * bt m i

lemma ptS (m i : ℕ) : Fs (m + 1) i + Fs m i = Gs m (i + 1) - Gs m i := by
  rcases i with _ | j
  · simp [Fs, Gs, bt]; norm_num
  · simp only [Fs, Gs]
    rcases lt_trichotomy (j + 1) (m + 1) with h | h | h
    · obtain ⟨r, rfl⟩ : ∃ r, m = j + 1 + r := ⟨m - (j + 1), by omega⟩
      rw [if_pos (by omega), if_pos (by omega)]
      simp only [bt, qt]
      rw [show j + 1 + r + 1 + 1 = j + r + 2 + 1 by ring, show j + 1 + r + 1 = j + r + 2 by ring]
      rw [show j + r + 2 - (j + 1) = r + 1 by omega, show j + 1 + r - (j + 1) = r by omega,
        show j + 1 + r - j = r + 1 by omega]
      have P1 : ((j + r + 2 + 1).choose (j + 1) : ℚ) = ((j + r + 2).choose j : ℚ) + ((j + r + 2).choose (j + 1) : ℚ) := by
        exact_mod_cast Nat.choose_succ_succ' (j + r + 2) j
      have P2 : ((r + 1).choose (j + 1) : ℚ) = (r.choose j : ℚ) + (r.choose (j + 1) : ℚ) := by
        exact_mod_cast Nat.choose_succ_succ' r j
      have P3 : ((r + 2).choose (j + 1) : ℚ) = ((r + 1).choose j : ℚ) + ((r + 1).choose (j + 1) : ℚ) := by
        exact_mod_cast Nat.choose_succ_succ' (r + 1) j
      have S1 : ((j + r + 2).choose (j + 1) : ℚ) * ((j : ℚ) + 1) = ((j + r + 2).choose j : ℚ) * ((r : ℚ) + 2) := by
        have h := Nat.choose_succ_right_eq (j + r + 2) j
        rw [show j + r + 2 - j = r + 2 by omega] at h
        exact_mod_cast h
      have S2 : ((r + 2).choose (j + 1) : ℚ) * ((j : ℚ) + 1) = ((r : ℚ) + 2) * ((r + 1).choose j : ℚ) := by
        have h : (((r + 1 + 1 : ℕ) : ℚ)) * ((r + 1).choose j : ℚ) = ((r + 1 + 1).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) := by
          exact_mod_cast Nat.add_one_mul_choose_eq (r + 1) j
        push_cast at h ⊢; linarith
      have Sym : ((j + r + 2).choose j : ℚ) * ((r + 2).choose (j + 1) : ℚ)
          = ((j + r + 2).choose (j + 1) : ℚ) * ((r + 1).choose j : ℚ) := by
        have hj : ((j : ℚ) + 1) ≠ 0 := by positivity
        apply mul_right_cancel₀ hj
        linear_combination ((j + r + 2).choose j : ℚ) * S2 - ((r + 1).choose j : ℚ) * S1
      rw [P1, P2]
      linear_combination Sym - ((j + r + 2).choose j : ℚ) * P3 - ((j + r + 2).choose j : ℚ) * P2
    · have hj : j = m := by omega
      subst hj
      rw [if_pos (by omega), if_neg (by omega)]
      simp only [bt, qt]
      rcases j with _ | m
      · simp
      · simp [Nat.choose_eq_zero_of_lt]
    · rw [if_neg (by omega), if_neg (by omega)]
      simp only [bt]
      rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 < j + 1), show m - j = 0 by omega,
        Nat.choose_eq_zero_of_lt (by omega : 0 < j)]
      simp

noncomputable def sig (m : ℕ) : ℚ := ∑ i ∈ range (m + 2), Fs m i

lemma sig_ext (m M : ℕ) (h : m + 2 ≤ M) : ∑ i ∈ range M, Fs m i = sig m := by
  unfold sig; symm
  apply Finset.sum_subset
  · intro x hx; simp at hx ⊢; omega
  · intro x hx hx'
    simp at hx hx'
    obtain ⟨j, rfl⟩ : ∃ j, x = j + 1 := ⟨x - 1, by omega⟩
    simp only [Fs]; rw [if_neg (by omega)]

lemma recS (m : ℕ) : sig (m + 1) + sig m = 0 := by
  rw [← sig_ext (m + 1) (m + 3) (by omega), ← sig_ext m (m + 3) (by omega), ← Finset.sum_add_distrib]
  simp_rw [ptS]
  rw [Finset.sum_range_sub (fun i => Gs m i)]
  simp only [Gs, bt]
  rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 < m + 2)]; simp

lemma sig_val : ∀ m : ℕ, sig m = (-1) ^ m
  | 0 => by simp [sig, Fs, bt, Finset.sum_range_succ]
  | m + 1 => by
      have h := recS m
      rw [sig_val m] at h
      rw [pow_succ]; linarith

noncomputable def PP (m : ℕ) : ℚ := ∑ i ∈ range (m + 1), bt m i
noncomputable def QQ (m : ℕ) : ℚ := ∑ j ∈ range m, qt m j

lemma sig_PQ (m : ℕ) : sig m = PP m - QQ m := by
  unfold sig PP QQ
  rw [Finset.sum_range_succ (fun i => Fs m i) (m + 1), Finset.sum_range_succ' (fun i => Fs m i) m,
    Finset.sum_range_succ' (fun i => bt m i) m]
  have h0 : Fs m (m + 1) = 0 := by simp only [Fs]; rw [if_neg (by omega)]
  have h1 : Fs m 0 = bt m 0 := rfl
  have : ∀ j ∈ range m, Fs m (j + 1) = bt m (j + 1) - qt m j := by
    intro j hj; simp at hj; simp only [Fs]; rw [if_pos (by omega)]
  rw [h0, h1, Finset.sum_congr rfl this, Finset.sum_sub_distrib]; ring

lemma tau_PQ (m : ℕ) : tau (m + 1) = PP m + QQ m := by
  have hterm : ∀ i ∈ range (m + 1 + 1), ft (m + 1) i = ((m + 1).choose i : ℚ) * ((m + 1 - i).choose i : ℚ) := by
    intro i _
    unfold ft
    rw [Nat.centralBinom_eq_two_mul_choose]
    rcases le_or_gt (2 * i) (m + 1) with h | h
    · have := Nat.choose_mul (n := m + 1) (k := 2 * i) (s := i) (by omega)
      rw [show 2 * i - i = i by omega] at this
      exact_mod_cast this
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : m + 1 - i < i)]; simp
  unfold tau PP QQ
  rw [Finset.sum_congr rfl hterm,
    Finset.sum_range_succ' (fun i => ((m + 1).choose i : ℚ) * ((m + 1 - i).choose i : ℚ)) (m + 1),
    Finset.sum_range_succ (fun j => ((m + 1).choose (j + 1) : ℚ) * ((m + 1 - (j + 1)).choose (j + 1) : ℚ)) m,
    Finset.sum_range_succ' (fun i => bt m i) m]
  rw [show m + 1 - (m + 1) = 0 by omega, Nat.choose_eq_zero_of_lt (by omega : 0 < m + 1)]
  have : ∀ j ∈ range m, ((m + 1).choose (j + 1) : ℚ) * ((m + 1 - (j + 1)).choose (j + 1) : ℚ) = bt m (j + 1) + qt m j := by
    intro j hj; simp at hj
    unfold bt qt
    rw [show m + 1 - (j + 1) = (m - (j + 1)) + 1 by omega]
    rw [Nat.choose_succ_succ' (m - (j + 1)) j]; push_cast; ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
  simp [bt]; ring

theorem solution_main : ∀ n : ℕ, 1 ≤ n → T n 1 = A113682 (n - 1) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  -- 2 T = Σ (-1)^(m+1-k) C(m+1,k) C(2k,k) - (-1)^(m+1)  (in ℤ)
  have h2 : 2 * T (m + 1) 1 = ∑ k ∈ range (m + 1 + 1), (-1 : ℤ) ^ (m + 1 - k) * ((m + 1).choose k : ℤ) * ((2 * k).choose k : ℤ)
      - (-1) ^ (m + 1) := by
    unfold T A130595 A092392
    rw [Finset.mul_sum, Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ (m + 1)]
    have : ∀ j ∈ range (m + 1), 2 * ((-1 : ℤ) ^ (m + 1 - (j + 1)) * ((m + 1).choose (j + 1) : ℤ)
        * (if 1 ≤ j + 1 then ((2 * (j + 1) - 1).choose (j + 1) : ℤ) else 0))
        = (-1 : ℤ) ^ (m + 1 - (j + 1)) * ((m + 1).choose (j + 1) : ℤ) * ((2 * (j + 1)).choose (j + 1) : ℤ) := by
      intro j _
      rw [if_pos (by omega), show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) = 2 * j + 1 + 1 by ring,
        Nat.choose_succ_succ' (2 * j + 1) j, Nat.choose_symm_half j]
      push_cast; ring
    rw [Finset.sum_congr rfl this]
    simp
  have hsum : (∑ k ∈ range (m + 1 + 1), (-1 : ℤ) ^ (m + 1 - k) * ((m + 1).choose k : ℤ) * ((2 * k).choose k : ℤ) : ℚ)
      = (-1) ^ (m + 1) * sa (m + 1) := by
    unfold sa fa
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simp at hk
    obtain ⟨d, hd⟩ : ∃ d, m + 1 = k + d := ⟨m + 1 - k, by omega⟩
    rw [Nat.centralBinom_eq_two_mul_choose, hd, show k + d - k = d by omega, pow_add]
    have : ((-1 : ℚ) ^ k) * (-1) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (-(-1 : ℚ) ^ d * ((k + d).choose k : ℚ) * ((2 * k).choose k : ℚ)) * this
  have hA : (A113682 m : ℚ) = PP m := by
    unfold A113682 PP bt
    push_cast
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro k hk
    simp at hk
    rw [show m + 1 - 1 - k = m - k by omega, show m - k + 1 = m + 1 - k by omega,
      Nat.choose_symm (by omega : k ≤ m + 1), show m - (m - k) = k by omega]
  have key : (2 * T (m + 1) 1 : ℚ) = 2 * (A113682 m : ℚ) := by
    have h2' : ((2 * T (m + 1) 1 : ℤ) : ℚ) = _ := congrArg (fun z : ℤ => (z : ℚ)) h2
    push_cast at h2'
    rw [h2', hA]
    have := hsum; push_cast at this; rw [this, sa_tau, tau_PQ]
    have hs := sig_val m; rw [sig_PQ] at hs
    rw [pow_succ]; linarith
  have : (T (m + 1) 1 : ℚ) = (A113682 m : ℚ) := by linarith
  exact_mod_cast this

end OMA.S_oeis_a158793

theorem OMA.solution : type_of% @OMA.S_oeis_a158793.main := OMA.S_oeis_a158793.solution_main

