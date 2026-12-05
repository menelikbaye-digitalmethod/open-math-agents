import OMAReductions.R_oeis_a282410_R1

-- Step oeis-a282410.R1.H1: hypothesis H1 of reduction oeis-a282410.R1
-- Credit: @brunopjacob
-- H1 := 

/-- No `m` in `[2, K + 1]` divides `p`. -/
def OMA.tdLoop (p : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => Nat.blt 0 (p % (k + 2)) && OMA.tdLoop p k

theorem OMA.tdLoop_complete (p : ℕ) : ∀ K : ℕ, (∀ m, 2 ≤ m → m ≤ K + 1 → 0 < p % m) →
    OMA.tdLoop p K = true
  | 0, _ => rfl
  | K + 1, h => by
    have h1 : Nat.blt 0 (p % (K + 2)) = true := by
      rw [Nat.blt_eq]
      exact h (K + 2) (by omega) (by omega)
    have h2 := OMA.tdLoop_complete p K (fun m hm hK => h m hm (by omega))
    show (Nat.blt 0 (p % (K + 2)) && OMA.tdLoop p K) = true
    rw [h1, h2]
    rfl

/-- `C(p + k, k)` computed by exact stepwise division. -/
def OMA.bin (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => OMA.bin p k * (p + (k + 1)) / (k + 1)

theorem OMA.bin_eq (p : ℕ) : ∀ k : ℕ, OMA.bin p k = Nat.choose (p + k) k
  | 0 => by simp [OMA.bin]
  | k + 1 => by
    show OMA.bin p k * (p + (k + 1)) / (k + 1) = Nat.choose (p + (k + 1)) (k + 1)
    rw [OMA.bin_eq p k]
    apply Nat.div_eq_of_eq_mul_left (Nat.succ_pos k)
    have h := Nat.add_one_mul_choose_eq (p + k) k
    rw [mul_comm]
    exact h

/-- For every `p` in `[2, K + 1]` that passes trial division, the binomial is not `1` mod `p ^ 5`. -/
def OMA.lp : ℕ → Bool
  | 0 => true
  | k + 1 => (!(OMA.tdLoop (k + 2) (min k 30)) ||
      !(Nat.beq (OMA.bin (k + 2) (k + 1) % (k + 2) ^ 5) 1)) && OMA.lp k

theorem OMA.lp_spec : ∀ K : ℕ, OMA.lp K = true → ∀ p, 2 ≤ p → p ≤ K + 1 →
    OMA.tdLoop p (min (p - 2) 30) = true → OMA.bin p (p - 1) % p ^ 5 ≠ 1
  | 0, _, p, h2, hK, _ => by omega
  | K + 1, h, p, h2, hK, htd => by
    have h0 : ((!(OMA.tdLoop (K + 2) (min K 30)) ||
        !(Nat.beq (OMA.bin (K + 2) (K + 1) % (K + 2) ^ 5) 1)) && OMA.lp K) = true := h
    have h' := Bool.and_eq_true_iff.mp h0
    rcases Nat.lt_or_ge p (K + 2) with hlt | hge
    · exact OMA.lp_spec K h'.2 p h2 (by omega) htd
    · have hp : p = K + 2 := by omega
      subst hp
      have e1 : K + 2 - 2 = K := by omega
      have e2 : K + 2 - 1 = K + 1 := by omega
      rw [e1] at htd
      rw [e2]
      rcases Bool.or_eq_true_iff.mp h'.1 with h3 | h3
      · rw [htd] at h3
        exact absurd h3 (by decide)
      · intro heq
        rw [heq] at h3
        exact absurd h3 (by decide)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem OMA.lp_ok : OMA.lp 999 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a282410_R1.H1 := by
  intro p hp hle
  have h2 := hp.two_le
  have htd : OMA.tdLoop p (min (p - 2) 30) = true := by
    apply OMA.tdLoop_complete
    intro m hm hK
    rcases Nat.eq_zero_or_pos (p % m) with h0 | hpos
    · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) with h1 | h1 <;> omega
    · exact hpos
  have h := OMA.lp_spec 999 OMA.lp_ok p h2 (by omega) htd
  rw [OMA.bin_eq] at h
  rw [show 2 * p - 1 = p + (p - 1) by omega]
  exact h
