import OMAReductions.R_oeis_a225538_R1

open OMA.S_oeis_a225538

namespace A225538

def digits : ℕ → ℕ → List ℕ
  | 0, n => Nat.digits 10 n
  | k + 1, n => if n = 0 then [] else n % 10 :: digits k (n / 10)

theorem digits_eq (k n) : digits k n = Nat.digits 10 n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases h : n = 0
    · simp [digits, h]
    · rw [digits, if_neg h, ih, ← Nat.digits_eq_cons_digits_div (by decide) h]

def reaches : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, n =>
    let v := n + 1 + Nat.ofDigits 10 (digits 16 (n + 1)).reverse
    let ds := digits 16 v
    ds.reverse == ds || reaches k v

theorem sound {k n} (h : reaches k n = true) :
    ∃ m, 0 < m ∧ m ≤ k ∧ IsPal (step^[m] n) := by
  induction k generalizing n with
  | zero => simp [reaches] at h
  | succ k ih =>
    simp only [reaches, digits_eq, Bool.or_eq_true, beq_iff_eq] at h
    change IsPal (step n) ∨ reaches k (step n) = true at h
    rcases h with pal | tail
    · exact ⟨1, by omega, by omega, by simpa using pal⟩
    · obtain ⟨m, hm, hk, hp⟩ := ih tail
      exact ⟨m + 1, by omega, by omega, by rwa [Function.iterate_succ_apply]⟩

end A225538

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a225538_R1.H1 := by
  have table : ∀ i : Fin 3984, let n := i.val
    (n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983) ∨
      A225538.reaches 23 n = true := by decide +kernel
  intro n hn he
  obtain ⟨m, hm, hb, hp⟩ := A225538.sound ((table ⟨n, by omega⟩).resolve_left he)
  exact ⟨⟨m, by omega⟩, hm, hp⟩
