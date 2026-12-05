import OMAStatements.S_oeis_a347563
import Mathlib

namespace A347563Proof

open OMA.S_oeis_a347563

theorem pf_zero (n : ℕ) : pf n 0 = 1 := by cases n <;> simp [pf]

theorem pf_diag (n : ℕ) : pf n n = 1 / ((n : ℚ) + 1) := by
  cases n with
  | zero => simp [pf]
  | succ n => simp only [pf, if_true]; push_cast; ring

theorem pf_step (n k : ℕ) (h : k ≠ n) : pf (n + 1) (k + 1) = pf n (k + 1) + pf n k := by
  simp [pf, h]

theorem hsucc (n : ℕ) : harmonic (n + 1) = harmonic n + 1 / ((n : ℚ) + 1) := by
  rw [harmonic_succ]; push_cast; ring

theorem closed (k : ℕ) : ∀ m : ℕ,
    pf (m + k + 1) k = ((m + k + 1).choose (k + 1) : ℚ) * (harmonic (m + k + 1) - harmonic m) := by
  induction k with
  | zero =>
    intro m
    rw [pf_zero]
    simp only [Nat.add_zero, Nat.zero_add, Nat.choose_one_right]
    rw [hsucc]
    have : ((m : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  | succ k ih =>
    intro m
    induction m with
    | zero =>
      have e : 0 + (k + 1) + 1 = (k + 1) + 1 := by omega
      rw [e, pf_step (k + 1) k (by omega), pf_diag]
      have h0 := ih 0
      have e0 : 0 + k + 1 = k + 1 := by omega
      rw [e0] at h0
      rw [h0, Nat.choose_self, Nat.choose_self, hsucc (k + 1), harmonic_zero]
      push_cast
      ring
    | succ m ihm =>
      have e : m + 1 + (k + 1) + 1 = (m + k + 2) + 1 := by omega
      rw [e, pf_step (m + k + 2) k (by omega)]
      have h1 := ihm
      have e1 : m + (k + 1) + 1 = m + k + 2 := by omega
      rw [e1] at h1
      have h2 := ih (m + 1)
      have e2 : m + 1 + k + 1 = m + k + 2 := by omega
      rw [e2] at h2
      rw [h1, h2, hsucc (m + k + 2), hsucc m]
      have hc : ((m + k + 2).choose (k + 2) : ℚ) * ((m : ℚ) + k + 3)
          = ((m + k + 3).choose (k + 2) : ℚ) * ((m : ℚ) + 1) := by
        have := Nat.choose_mul_succ_eq (m + k + 2) (k + 2)
        have e3 : m + k + 2 + 1 - (k + 2) = m + 1 := by omega
        rw [e3] at this
        have h' := congrArg (fun x : ℕ => (x : ℚ)) this
        push_cast at h'
        linear_combination h'
      have hp : ((m + k + 3).choose (k + 2) : ℚ)
          = ((m + k + 2).choose (k + 1) : ℚ) + ((m + k + 2).choose (k + 2) : ℚ) := by
        rw [Nat.choose_succ_succ' (m + k + 2) (k + 1)]; push_cast; ring
      have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hn : ((m : ℚ) + k + 3) ≠ 0 := by positivity
      have hc' : ((m + k + 2).choose (k + 2) : ℚ) / ((m : ℚ) + 1)
          = ((m + k + 3).choose (k + 2) : ℚ) / ((m : ℚ) + k + 3) := by
        rw [div_eq_div_iff hm hn]; exact hc
      have e4 : ((m + k + 2 : ℕ) : ℚ) + 1 = (m : ℚ) + k + 3 := by push_cast; ring
      rw [e4]
      have e5 : m + k + 2 + 1 = m + k + 3 := by omega
      rw [e5]
      have key : ∀ (a b c H H' x y : ℚ), c = b + a → a / x = c / y →
          a * (H - H') + b * (H - (H' + 1 / x)) = c * (H + 1 / y - (H' + 1 / x)) := by
        intro a b c H H' x y h1 h2
        have : a * (1 / x) = c * (1 / y) := by
          rw [mul_one_div, mul_one_div]; exact h2
        subst h1
        linear_combination this
      exact key _ _ _ _ _ _ _ hp hc'

theorem dvd_L {n j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ n) : j ∣ L n :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨h1, h2⟩)

theorem choose_dvd_L (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) : n.choose k ∣ L n := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  have hc : n.choose k ≠ 0 := (Nat.choose_pos hk).ne'
  have h1 : e ≤ (n.choose k).factorization p :=
    (hp.pow_dvd_iff_le_factorization hc).mp hd
  have h2 : e ≤ Nat.log p n := h1.trans Nat.factorization_choose_le_log
  have h3 : p ^ Nat.log p n ∣ L n :=
    dvd_L (Nat.one_le_pow _ _ hp.pos) (Nat.pow_log_le_self p (by omega))
  exact (pow_dvd_pow p h2).trans h3

theorem L_harm (n : ℕ) : ∀ j : ℕ, j ≤ n → ∃ z : ℤ, (L n : ℚ) * harmonic j = z := by
  intro j
  induction j with
  | zero => intro _; exact ⟨0, by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨z, hz⟩ := ih (by omega)
    obtain ⟨c, hc⟩ := dvd_L (n := n) (j := j + 1) (by omega) hj
    refine ⟨z + c, ?_⟩
    rw [hsucc, mul_add, hz, hc]
    have : ((j : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp

theorem second (n k : ℕ) (hk : k < n) : T n (k + 1) % A n k = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  have hn : n ≠ 0 := by omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k + 1 := ⟨n - k - 1, by omega⟩
  obtain ⟨c, hc⟩ := choose_dvd_L (m + k + 1) (k + 1) (by omega) (by omega)
  have hT : T (m + k + 1) (k + 1) = L (m + k + 1) / (m + k + 1).choose (k + 1) := by
    simp [T]
  have hpos : 0 < (m + k + 1).choose (k + 1) := Nat.choose_pos (by omega)
  have hN : T (m + k + 1) (k + 1) = c := by
    rw [hT, hc]; exact Nat.mul_div_cancel_left c hpos
  rw [hN]
  by_cases hc0 : c = 0
  · rw [hc0]; exact dvd_zero _
  obtain ⟨z1, hz1⟩ := L_harm (m + k + 1) (m + k + 1) le_rfl
  obtain ⟨z2, hz2⟩ := L_harm (m + k + 1) m (by omega)
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc0
  have hpf : pf (m + k + 1) k = Rat.divInt (z1 - z2) (c : ℤ) := by
    rw [Rat.divInt_eq_div, closed k m, eq_div_iff (by exact_mod_cast hc0)]
    push_cast
    rw [← hz1, ← hz2, hc]
    push_cast
    ring
  have := Rat.den_dvd (z1 - z2) (c : ℤ)
  rw [← hpf] at this
  exact Int.natCast_dvd_natCast.mp this

theorem first (n : ℕ) (hn : 1 ≤ n) : T n 0 % A (n - 1) (n - 1) = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hA : A (m + 1 - 1) (m + 1 - 1) = m + 1 := by
    simp only [Nat.add_sub_cancel, A, pf_diag]
    have := Rat.inv_natCast_den_of_pos (a := m + 1) (by omega)
    rw [one_div]
    exact_mod_cast this
  have hT : T (m + 1) 0 = L (m + 1) := by simp [T]
  rw [hA, hT]
  exact dvd_L (by omega) le_rfl

end A347563Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a347563.main :=
  ⟨A347563Proof.first, A347563Proof.second⟩
