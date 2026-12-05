import OMAReductions.R_oeis_a257480_R1
import Mathlib

namespace A257480W
open OMA.S_oeis_a257480

def v2c : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, m => if m % 2 = 0 then v2c f (m / 2) + 1 else 0

lemma fact2 (f : ℕ) : ∀ m : ℕ, m ≠ 0 → m ≤ f → m.factorization 2 = v2c f m := by
  induction f with
  | zero => intro m hm hf; omega
  | succ f ih =>
    intro m hm hf
    simp only [v2c]
    by_cases h : m % 2 = 0
    · rw [if_pos h]
      have hk : m / 2 ≠ 0 := by omega
      have hmk : m = 2 * (m / 2) := by omega
      rw [← ih (m / 2) hk (by omega)]
      conv_lhs => rw [hmk]
      rw [Nat.factorization_mul two_ne_zero hk, Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two]
      omega
    · rw [if_neg h]
      exact Nat.factorization_eq_zero_of_not_dvd (by omega)

def Fc (x : ℕ) : ℕ := (3 * x + 1) / 2 ^ (v2c (3 * x + 1) (3 * x + 1))

def Sc (n : ℕ) : ℕ :=
  (3 + 3 ^ (v2c (1 + Fc (4 * n - 3)) (1 + Fc (4 * n - 3))) *
    ((1 + Fc (4 * n - 3)) / 2 ^ (v2c (1 + Fc (4 * n - 3)) (1 + Fc (4 * n - 3))))) / 6

lemma F_eq (x : ℕ) : F x = Fc x := by
  unfold F Fc; rw [fact2 _ _ (by omega) le_rfl]

lemma S_eq : S = Sc := by
  funext n
  show (3 + 3 ^ (1 + F (4 * n - 3)).factorization 2 *
    ((1 + F (4 * n - 3)) / 2 ^ (1 + F (4 * n - 3)).factorization 2)) / 6 = _
  rw [fact2 _ _ (by omega) le_rfl, F_eq]
  rfl

def ok (n : ℕ) : Bool := (List.range 40).any (fun k => Sc^[k] n == 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma all_ok : ∀ n < 101, 1 ≤ n → ok n = true := by decide +kernel

end A257480W

theorem OMA.solution : OMA.R_oeis_a257480_R1.H1 := by
  intro n hn h1
  have h := A257480W.all_ok n (by omega) h1
  unfold A257480W.ok at h
  obtain ⟨k, -, hk⟩ := List.any_eq_true.mp h
  exact ⟨k, by rw [A257480W.S_eq]; exact beq_iff_eq.mp hk⟩
