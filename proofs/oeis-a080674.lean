import OMAStatements.S_oeis_a080674

/-!
A080674: numbers below 10^n whose decimal digits all lie in {6, 7, 8, 9}. Same argument as the earlier
proof: dropping the last digit is a bijection between the numbers counted for n + 1 and pairs (a number
below 10^n all of whose digits are at least 6, possibly 0; a last digit in {6, 7, 8, 9}), so
f (n + 1) = 4 * (f n + 1) and hence 3 * f n + 4 = 4^(n+1).
-/

open Finset

namespace OMA

abbrev Q (m : ℕ) : Prop := ∀ d ∈ Nat.digits 10 m, d ∉ ({0, 1, 2, 3, 4, 5} : Finset ℕ)

def S (n : ℕ) := (range (10 ^ n)).filter fun m => m ≠ 0 ∧ Q m

def T (n : ℕ) := (range (10 ^ n)).filter Q

theorem Qs {q d : ℕ} (hd : d < 10) (h : 0 < 10 * q + d) : Q (10 * q + d) ↔ 5 < d ∧ Q q := by
  unfold Q
  rw [Nat.digits_def' (by norm_num) h, show (10 * q + d) % 10 = d by omega,
    show (10 * q + d) / 10 = q by omega]
  simp only [List.mem_cons, forall_eq_or_imp, mem_insert, mem_singleton]
  exact and_congr (by omega) Iff.rfl

theorem cT (n : ℕ) : (T n).card = (S n).card + 1 := by
  rw [show T n = insert 0 (S n) by
    ext m; by_cases h : m = 0 <;> simp [T, S, h, Q]]
  simp [S]

theorem cS (n : ℕ) : (S (n + 1)).card = (T n).card * 4 := by
  rw [← show ({6, 7, 8, 9} : Finset ℕ).card = 4 from rfl, ← card_product]
  refine card_nbij' (fun m => (m / 10, m % 10)) (fun p => 10 * p.1 + p.2) ?_ ?_ ?_ ?_ <;>
    simp only [S, T, coe_filter, coe_product, Set.mem_prod, mem_coe, mem_range, mem_insert,
      mem_singleton, pow_succ, Prod.forall, Set.MapsTo, Set.LeftInvOn,
      Prod.mk.injEq]
  · intro m ⟨h1, h2, h3⟩
    have := (Qs (q := m / 10) (Nat.mod_lt m (by norm_num)) (by omega)).1 (by rwa [Nat.div_add_mod])
    exact ⟨⟨by omega, this.2⟩, by omega⟩
  · intro q d ⟨⟨h1, h2⟩, h3⟩
    exact ⟨by omega, by omega, (Qs (by omega) (by omega)).2 ⟨by omega, h2⟩⟩
  · intro m _
    exact Nat.div_add_mod m 10
  · intro q d ⟨_, h⟩
    omega

theorem key (n : ℕ) : 3 * (S n).card + 4 = 4 ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cS, cT, pow_succ]; omega

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a080674.main := by
  intro n
  have h := OMA.key n
  have := Nat.one_le_pow n 4 (by norm_num)
  rw [pow_succ] at h
  show (OMA.S n).card = _
  omega
