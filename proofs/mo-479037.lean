import OMAStatements.S_mo_479037
import Mathlib

/-!
Proof of the conjecture of MathOverflow question 479037: the in-place algorithm produces the
main diagonal T_q(n, n) of the table.

Write v_i for the vector nu after pass i (v_0 is the vector of ones). In pass i the entry at
position j of the window i+1 .. 2m-i becomes 1/q times the old entry at j + ((j-i) mod 2) plus
the new entry at j-1, and position i is not changed by pass i. Multiplying by q^i gives, for the
scaled entries U(i, d) = q^i v_i(i+d) with 1 <= d <= 2m-2i (`run_step`, `run_out`),

  U(i, 1) = U(i-1, 3) + q U(i-1, 1),
  U(i, d) = U(i-1, d + 1 + (d mod 2)) + U(i, d-1)    for d >= 2.

All offsets on the right are in the range of level i-1, because d + 1 + (d mod 2) <= 2m-2i+2.

The invariant (`inv`, proved by induction on i, and inside one level by induction along the
window, `inv_step`) is

  U(i, 2k+1) = T_q(i+k, i),        U(i, 2k+2) = T_q(i+k, i) + T_q(i+k, i-1)   (i >= 1).

For i = 0 every entry is 1 = T_q(k, 0). For i >= 1 and d = 1 the recursion gives
T_q(i, i-1) + q T_q(i-1, i-1), which is T_q(i, i) by the diagonal rule. For d = 2k+2 it gives
U(i-1, 2k+3) + U(i, 2k+1) = T_q(i+k, i-1) + T_q(i+k, i). For d = 2k+3 it gives
U(i-1, 2k+5) + U(i, 2k+2) = T_q(i+k+1, i-1) + T_q(i+k, i) + T_q(i+k, i-1), which is
T_q(i+k+1, i) by the third rule of the table (it applies because i >= 1 and i+k+1 is not i).
Only the odd offsets of level i-1 are used, so the statement about odd offsets is carried
through the induction on i and the statement about even offsets stays inside `inv_step`.

Finally t_(i+1) is written once, at the end of pass i, as q^i v_i(i+1) = U(i, 1) = T_q(i, i),
and later passes do not change it (`tvec_eq`); t_1 = 1 = T_q(0, 0).

Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)
-/

namespace OMA.S_mo_479037

lemma T_zero_right (q : ℤ) : ∀ n : ℕ, T q n 0 = 1
  | 0 => by rw [T]
  | n + 1 => by rw [T]

lemma T_diag (q : ℤ) (n : ℕ) : T q (n + 1) (n + 1) = q * T q n n + T q (n + 1) n := by
  rw [T, if_pos rfl]

lemma T_off (q : ℤ) (n k : ℕ) (h : n ≠ k) :
    T q (n + 1) (k + 1) = T q (n + 1) k + T q n (k + 1) + T q n k := by
  rw [T, if_neg h]

/-- Outside its window a pass changes nothing. -/
lemma pass_out (q : ℤ) (m i : ℕ) (nu : ℕ → ℚ) :
    ∀ j : ℕ, ¬(i + 1 ≤ j ∧ j ≤ 2 * m - i) → pass q m i nu j = nu j
  | 0, _ => rfl
  | j + 1, h => by rw [pass, if_neg h]

/-- Inside its window a pass applies the update of the question. -/
lemma pass_in (q : ℤ) (m i : ℕ) (nu : ℕ → ℚ) (j : ℕ)
    (h : i + 1 ≤ j + 1 ∧ j + 1 ≤ 2 * m - i) :
    pass q m i nu (j + 1) =
      1 / (q : ℚ) * nu (j + 1 + (j + 1 - i) % 2) + pass q m i nu j := by
  rw [pass, if_pos h]

lemma run_succ (q : ℤ) (m i : ℕ) : run q m (i + 1) = pass q m (i + 1) (run q m i) := rfl

/-- Pass `i + 1` does not change positions outside its window. -/
lemma run_out (q : ℤ) (m i j : ℕ) (h : ¬(i + 1 + 1 ≤ j ∧ j ≤ 2 * m - (i + 1))) :
    run q m (i + 1) j = run q m i j := by
  rw [run_succ, pass_out q m (i + 1) (run q m i) j h]

/-- The update of pass `i + 1` at a position `s = j + 1` of its window, multiplied by
`q ^ (i + 1)`; `p` is the position `s + ((s - (i + 1)) mod 2)` that is read from the old vector. -/
lemma run_step (q : ℤ) (hq : q ≠ 0) (m i j s p : ℕ) (hs : s = j + 1) (h1 : i + 2 ≤ s)
    (h2 : s + (i + 1) ≤ 2 * m) (hp : p = s + (s - (i + 1)) % 2) :
    (q : ℚ) ^ (i + 1) * run q m (i + 1) s =
      (q : ℚ) ^ i * run q m i p + (q : ℚ) ^ (i + 1) * run q m (i + 1) j := by
  subst hs hp
  have hQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hc : (q : ℚ) * (1 / (q : ℚ)) = 1 := mul_one_div_cancel hQ
  rw [run_succ, pass_in q m (i + 1) (run q m i) j ⟨by omega, by omega⟩]
  linear_combination ((q : ℚ) ^ i * run q m i (j + 1 + (j + 1 - (i + 1)) % 2)) * hc

/-- One level of the invariant: from the odd offsets of level `i` to the odd and the even
offsets of level `i + 1`. -/
lemma inv_step (q : ℤ) (hq : q ≠ 0) (m i : ℕ)
    (hA : ∀ k p a : ℕ, p = i + 2 * k + 1 → a = i + k → p + i ≤ 2 * m →
      (q : ℚ) ^ i * run q m i p = (T q a i : ℚ)) (k : ℕ) :
    (∀ p a : ℕ, p = i + 1 + 2 * k + 1 → a = i + 1 + k → p + (i + 1) ≤ 2 * m →
      (q : ℚ) ^ (i + 1) * run q m (i + 1) p = (T q a (i + 1) : ℚ)) ∧
    (∀ p a : ℕ, p = i + 1 + 2 * k + 2 → a = i + 1 + k → p + (i + 1) ≤ 2 * m →
      (q : ℚ) ^ (i + 1) * run q m (i + 1) p = (T q a (i + 1) : ℚ) + (T q a i : ℚ)) := by
  -- an even offset, from the odd offset just below it
  have hev : ∀ k : ℕ,
      (∀ p a : ℕ, p = i + 1 + 2 * k + 1 → a = i + 1 + k → p + (i + 1) ≤ 2 * m →
        (q : ℚ) ^ (i + 1) * run q m (i + 1) p = (T q a (i + 1) : ℚ)) →
      (∀ p a : ℕ, p = i + 1 + 2 * k + 2 → a = i + 1 + k → p + (i + 1) ≤ 2 * m →
        (q : ℚ) ^ (i + 1) * run q m (i + 1) p = (T q a (i + 1) : ℚ) + (T q a i : ℚ)) := by
    intro k hodd p a hp ha hpm
    have h := run_step q hq m i (p - 1) p p (by omega) (by omega) (by omega) (by omega)
    have h1 := hA (k + 1) p a (by omega) (by omega) (by omega)
    have h2 := hodd (p - 1) a (by omega) ha (by omega)
    linear_combination h + h1 + h2
  induction k with
  | zero =>
    have hodd : ∀ p a : ℕ, p = i + 1 + 2 * 0 + 1 → a = i + 1 + 0 → p + (i + 1) ≤ 2 * m →
        (q : ℚ) ^ (i + 1) * run q m (i + 1) p = (T q a (i + 1) : ℚ) := by
      intro p a hp ha hpm
      have ha' : a = i + 1 := by omega
      subst ha'
      have h := run_step q hq m i (i + 1) p (i + 3) (by omega) (by omega) (by omega) (by omega)
      have ho := run_out q m i (i + 1) (by omega)
      have h3 := hA 1 (i + 3) (i + 1) (by omega) (by omega) (by omega)
      have h1 := hA 0 (i + 1) i (by omega) (by omega) (by omega)
      have hT : (T q (i + 1) (i + 1) : ℚ) = (q : ℚ) * (T q i i : ℚ) + (T q (i + 1) i : ℚ) := by
        exact_mod_cast T_diag q i
      linear_combination h + h3 + (q : ℚ) ^ (i + 1) * ho + (q : ℚ) * h1 - hT
    exact ⟨hodd, hev 0 hodd⟩
  | succ k ih =>
    have hodd : ∀ p a : ℕ, p = i + 1 + 2 * (k + 1) + 1 → a = i + 1 + (k + 1) →
        p + (i + 1) ≤ 2 * m →
        (q : ℚ) ^ (i + 1) * run q m (i + 1) p = (T q a (i + 1) : ℚ) := by
      intro p a hp ha hpm
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      have h := run_step q hq m i (p - 1) p (p + 1) (by omega) (by omega) (by omega) (by omega)
      have h1 := hA (k + 2) (p + 1) (b + 1) (by omega) (by omega) (by omega)
      have h2 := ih.2 (p - 1) b (by omega) (by omega) (by omega)
      have hT : (T q (b + 1) (i + 1) : ℚ) =
          (T q (b + 1) i : ℚ) + (T q b (i + 1) : ℚ) + (T q b i : ℚ) := by
        exact_mod_cast T_off q b i (by omega)
      linear_combination h + h1 + h2 - hT
    exact ⟨hodd, hev (k + 1) hodd⟩

/-- The invariant at the odd offsets: `q^i nu_(i+2k+1) = T_q(i+k, i)` after pass `i`, as long as
the position `i + 2 k + 1` is at most `2 m - i`. -/
lemma inv (q : ℤ) (hq : q ≠ 0) (m : ℕ) :
    ∀ i k p a : ℕ, p = i + 2 * k + 1 → a = i + k → p + i ≤ 2 * m →
      (q : ℚ) ^ i * run q m i p = (T q a i : ℚ) := by
  intro i
  induction i with
  | zero =>
    intro k p a _ _ _
    rw [T_zero_right]
    simp [run]
  | succ i ih =>
    intro k p a hp ha hpm
    exact (inv_step q hq m i ih k).1 p a hp ha hpm

/-- The entry `t_(n+1)` is written at the end of pass `n` and not changed afterwards. -/
lemma tvec_eq (q : ℤ) (m : ℕ) :
    ∀ i n : ℕ, n ≤ i → tvec q m i (n + 1) = (q : ℚ) ^ n * run q m n (n + 1) := by
  intro i
  induction i with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by omega
    simp [tvec, run]
  | succ i ih =>
    intro n hn
    by_cases h : n = i + 1
    · subst h
      have h2 : tvec q m (i + 1) (i + 1 + 1) = (q : ℚ) ^ (i + 1) * run q m (i + 1) (i + 2) := by
        rw [tvec, if_pos (by omega)]
      exact h2
    · rw [tvec, if_neg (by omega)]
      exact ih n (by omega)

end OMA.S_mo_479037

open OMA.S_mo_479037 in
theorem OMA.solution : type_of% @OMA.S_mo_479037.main := by
  intro q hq m n hn hnm
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  rw [tvec_eq q m (m - 1) p (by omega), Nat.add_sub_cancel]
  exact inv q hq m p 0 (p + 1) p (by omega) (by omega) (by omega)
