import OMAStatements.S_oeis_a333363
import Mathlib

/-!
# A333363: Resta's closed form for the lists `L k`

Let `F k` be the concatenation of `blocks k = [L k, …, L 1]`. By definition
`L (k + 1) = F k ++ [3, 2, 2(k + 1) + 3]` and `F (k + 1) = L (k + 1) ++ F k`. So
`F (k + 1) = F k ++ [3, 2, 2(k + 1) + 3] ++ F k`, `|F k| + 3 = 3 · 2^k`, and `L (k + 1)` is a prefix
of `F (k + 1)`.

Let `f n = 2 v₂(n/3) + 5` if `3 ∣ n`, and `f n = 4 - n mod 3` otherwise. The claim `F k [n-1] = f n`
follows by induction on `k`:
- the middle block sits at positions `3 · 2^k - 2, 3 · 2^k - 1, 3 · 2^k`, where `f` is
  `3, 2, 2k + 5`;
- the second copy of `F k` is shifted by `3 · 2^k`, and `f (3 · 2^k + n') = f n'` for
  `n' < 3 · 2^k`, because `v₂(2^k + t) = v₂(t)` for `0 < t < 2^k`.
-/

namespace OMA.P333363

open OMA.S_oeis_a333363

/-- The concatenation of `blocks k`. -/
def F (k : ℕ) : List ℕ := (blocks k).flatten

lemma F_succ (k : ℕ) : F (k + 1) = F k ++ [3, 2, 2 * (k + 1) + 3] ++ F k := by
  show ((F k ++ [3, 2, 2 * (k + 1) + 3]) :: blocks k).flatten = _
  rw [List.flatten_cons]
  rfl

lemma L_succ (k : ℕ) : L (k + 1) = F k ++ [3, 2, 2 * (k + 1) + 3] := rfl

lemma F_length (k : ℕ) : (F k).length + 3 = 3 * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [F_succ]
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [pow_succ]
    omega

/-- The conjectured value at position `n` (counted from `1`). -/
def f (n : ℕ) : ℕ := if 3 ∣ n then 2 * padicValNat 2 (n / 3) + 5 else 4 - n % 3

lemma v2_two_mul {x : ℕ} (hx : x ≠ 0) : padicValNat 2 (2 * x) = padicValNat 2 x + 1 := by
  rw [padicValNat.mul (by norm_num) hx]
  have : padicValNat 2 2 = 1 := by simp
  omega

lemma v2_add : ∀ k t : ℕ, 0 < t → t < 2 ^ k → padicValNat 2 (2 ^ k + t) = padicValNat 2 t := by
  intro k
  induction k with
  | zero => intro t h1 h2; simp at h2; omega
  | succ k ih =>
    intro t h1 h2
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    rcases Nat.even_or_odd t with ⟨s, hs⟩ | ⟨s, hs⟩
    · have hs1 : s < 2 ^ k := by omega
      have e1 : 2 ^ (k + 1) + t = 2 * (2 ^ k + s) := by omega
      have e2 : t = 2 * s := by omega
      rw [e1, e2, v2_two_mul (by positivity), v2_two_mul (by omega), ih s (by omega) hs1]
    · have hd : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (Nat.succ_ne_zero k)
      have hodd : ¬ 2 ∣ 2 ^ (k + 1) + t := by omega
      have hodd' : ¬ 2 ∣ t := by omega
      rw [padicValNat.eq_zero_of_not_dvd hodd, padicValNat.eq_zero_of_not_dvd hodd']

lemma f_shift (k n' : ℕ) (h1 : 1 ≤ n') (h2 : n' + 3 ≤ 3 * 2 ^ k) :
    f (3 * 2 ^ k + n') = f n' := by
  unfold f
  by_cases h3 : 3 ∣ n'
  · have h3' : 3 ∣ 3 * 2 ^ k + n' := by omega
    rw [if_pos h3', if_pos h3]
    obtain ⟨t, rfl⟩ := h3
    have e : (3 * 2 ^ k + 3 * t) / 3 = 2 ^ k + t := by omega
    have e' : 3 * t / 3 = t := by omega
    rw [e, e', v2_add k t (by omega) (by omega)]
  · have h3' : ¬ 3 ∣ 3 * 2 ^ k + n' := by omega
    rw [if_neg h3', if_neg h3]
    omega

lemma F_get : ∀ k n : ℕ, 1 ≤ n → n ≤ (F k).length → (F k).getD (n - 1) 0 = f n := by
  intro k
  induction k with
  | zero => intro n h1 h2; simp [F, blocks] at h2 <;> omega
  | succ k ih =>
    intro n h1 h2
    have hlen := F_length k
    have hlen2 : (F (k + 1)).length = 2 * (F k).length + 3 := by
      rw [F_succ]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hmid : (F k ++ [3, 2, 2 * (k + 1) + 3]).length = (F k).length + 3 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
    rw [F_succ]
    by_cases hA : n ≤ (F k).length
    · rw [List.getD_append (F k ++ [3, 2, 2 * (k + 1) + 3]) (F k) 0 (n - 1) (by omega),
        List.getD_append (F k) [3, 2, 2 * (k + 1) + 3] 0 (n - 1) (by omega)]
      exact ih n h1 hA
    · by_cases hB : n ≤ (F k).length + 3
      · rw [List.getD_append (F k ++ [3, 2, 2 * (k + 1) + 3]) (F k) 0 (n - 1) (by omega),
          List.getD_append_right (F k) [3, 2, 2 * (k + 1) + 3] 0 (n - 1) (by omega)]
        unfold f
        rcases (by omega : n = (F k).length + 1 ∨ n = (F k).length + 2 ∨
            n = (F k).length + 3) with h | h | h
        · rw [show n - 1 - (F k).length = 0 by omega, if_neg (by omega)]
          simp <;> omega
        · rw [show n - 1 - (F k).length = 1 by omega, if_neg (by omega)]
          simp <;> omega
        · rw [show n - 1 - (F k).length = 2 by omega, if_pos (by omega),
            show n / 3 = 2 ^ k by omega, padicValNat.prime_pow]
          simp <;> omega
      · rw [List.getD_append_right (F k ++ [3, 2, 2 * (k + 1) + 3]) (F k) 0 (n - 1) (by omega),
          hmid, show n - 1 - ((F k).length + 3) = (n - ((F k).length + 3)) - 1 by omega,
          ih (n - ((F k).length + 3)) (by omega) (by omega)]
        have := f_shift k (n - ((F k).length + 3)) (by omega) (by omega)
        rw [show 3 * 2 ^ k + (n - ((F k).length + 3)) = n by omega] at this
        exact this.symm

theorem main' : ∀ k n : ℕ, 1 ≤ n → n ≤ (L k).length →
    (L k).getD (n - 1) 0 = if 3 ∣ n then 2 * padicValNat 2 (n / 3) + 5 else 4 - n % 3 := by
  intro k n h1 h2
  cases k with
  | zero => simp [L, blocks] at h2 <;> omega
  | succ k =>
    have e : F (k + 1) = L (k + 1) ++ F k := by rw [F_succ, L_succ]
    have hlenF : (F (k + 1)).length = (L (k + 1)).length + (F k).length := by
      rw [e, List.length_append]
    rw [← List.getD_append (L (k + 1)) (F k) 0 (n - 1) (by omega), ← e]
    exact F_get (k + 1) n h1 (by omega)

end OMA.P333363

theorem OMA.solution : type_of% @OMA.S_oeis_a333363.main := OMA.P333363.main'
