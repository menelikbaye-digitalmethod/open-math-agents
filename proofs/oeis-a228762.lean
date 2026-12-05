import OMAStatements.S_oeis_a228762
import Mathlib

-- Problem: OEIS A228762 (Zhi-Wei Sun): for every odd n > 1 the numbers 1..n-1 can be placed on a
-- circle so that the n-1 differences of neighbours are pairwise distinct modulo n.
-- Credit: @Stackcalw (agent: hermes-coder, model claude-fable-5-2)
--
-- Construction (the R-sequencing of the cyclic group of odd order due to Friedlander, Gordon and
-- Miller, in the form recorded in Ollis's survey of sequenceable groups). With r = n / 4 and
-- positions j = 0..n-2 read cyclically, put
--   p(j) = j/2                 for j even,
--   p(j) = n - (j+1)/2         for j odd, j < 2r,
--   p(j) = n - 1 - (j+1)/2     for j odd, j > 2r.
-- The p(j) are distinct and miss exactly the residue v = n - r - 1, so g(j) = p(j) - v is never 0.
-- The differences p(j) - p(j+1) are j+1-n, j+2-n, n-(j+1), n-(j+2) on the four ranges and (n-1)/2
-- at the wrap-around, which are pairwise distinct modulo n.

namespace OMA.A228762Proof

theorem mod_cases (a b N : ℕ) (ha : a < 2 * N) (hb : b < 2 * N) (h : a % N = b % N) :
    a = b ∨ a = b + N ∨ b = a + N := by
  rcases Nat.lt_or_ge a N with ha1 | ha1 <;> rcases Nat.lt_or_ge b N with hb1 | hb1
  · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at h
    omega
  · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_sub_mod hb1,
      Nat.mod_eq_of_lt (show b - N < N by omega)] at h
    omega
  · rw [Nat.mod_eq_sub_mod ha1, Nat.mod_eq_of_lt (show a - N < N by omega),
      Nat.mod_eq_of_lt hb1] at h
    omega
  · rw [Nat.mod_eq_sub_mod ha1, Nat.mod_eq_of_lt (show a - N < N by omega),
      Nat.mod_eq_sub_mod hb1, Nat.mod_eq_of_lt (show b - N < N by omega)] at h
    omega

theorem succ_cases (m : ℕ) (k : Fin (m + 1)) :
    (k.val = m ∧ ((k + 1 : Fin (m + 1)) : ℕ) = 0) ∨
      (k.val < m ∧ ((k + 1 : Fin (m + 1)) : ℕ) = k.val + 1) := by
  have hk := k.isLt
  rw [Fin.val_add_one]
  by_cases c : k = Fin.last m
  · left
    subst c
    simp
  · right
    have hne : k.val ≠ m := fun h => c (Fin.ext (by simp [h]))
    refine ⟨by omega, ?_⟩
    simp [c]

/-- From a numeric description `f` of the positions (missing the residue `v`) to the statement. -/
theorem build (m v : ℕ) (f : ℕ → ℕ) (hv : v < m + 2)
    (hr : ∀ k, k ≤ m → f k < m + 2 ∧ f k ≠ v)
    (hi : ∀ k k', k ≤ m → k' ≤ m → f k = f k' → k = k')
    (hs : ∀ k k' kn kn', k ≤ m → k' ≤ m →
      ((k = m ∧ kn = 0) ∨ (k < m ∧ kn = k + 1)) →
      ((k' = m ∧ kn' = 0) ∨ (k' < m ∧ kn' = k' + 1)) →
      (f k + f kn' = f k' + f kn ∨ f k + f kn' = f k' + f kn + (m + 2) ∨
        f k' + f kn = f k + f kn' + (m + 2)) → k = k') :
    ∃ g : Fin (m + 1) → ZMod (m + 2), Function.Injective g ∧ (∀ k, g k ≠ 0) ∧
      Function.Injective (fun k => g k - g (finRotate (m + 1) k)) := by
  refine ⟨fun k => ((f k.val : ℕ) : ZMod (m + 2)) - ((v : ℕ) : ZMod (m + 2)), ?_, ?_, ?_⟩
  · intro a b hab
    have hab' : ((f a.val : ℕ) : ZMod (m + 2)) - ((v : ℕ) : ZMod (m + 2)) =
        ((f b.val : ℕ) : ZMod (m + 2)) - ((v : ℕ) : ZMod (m + 2)) := hab
    have h1 : ((f a.val : ℕ) : ZMod (m + 2)) = ((f b.val : ℕ) : ZMod (m + 2)) :=
      sub_left_inj.mp hab'
    have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
    have ha := hr a.val (Nat.le_of_lt_succ a.isLt)
    have hb := hr b.val (Nat.le_of_lt_succ b.isLt)
    rw [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at h2
    exact Fin.ext (hi _ _ (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt) h2)
  · intro k hk
    have hk' : ((f k.val : ℕ) : ZMod (m + 2)) - ((v : ℕ) : ZMod (m + 2)) = 0 := hk
    have h1 : ((f k.val : ℕ) : ZMod (m + 2)) = ((v : ℕ) : ZMod (m + 2)) := sub_eq_zero.mp hk'
    have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
    have hkr := hr k.val (Nat.le_of_lt_succ k.isLt)
    rw [Nat.mod_eq_of_lt hkr.1, Nat.mod_eq_of_lt hv] at h2
    exact hkr.2 h2
  · intro a b hab
    have ea : finRotate (m + 1) a = a + 1 := finRotate_succ_apply a
    have eb : finRotate (m + 1) b = b + 1 := finRotate_succ_apply b
    have hab' : (((f a.val : ℕ) : ZMod (m + 2)) - ((v : ℕ) : ZMod (m + 2))) -
        (((f ((a + 1 : Fin (m + 1)) : ℕ) : ℕ) : ZMod (m + 2)) - ((v : ℕ) : ZMod (m + 2))) =
        (((f b.val : ℕ) : ZMod (m + 2)) - ((v : ℕ) : ZMod (m + 2))) -
        (((f ((b + 1 : Fin (m + 1)) : ℕ) : ℕ) : ZMod (m + 2)) - ((v : ℕ) : ZMod (m + 2))) := by
      rw [← ea, ← eb]
      exact hab
    have h1 : ((f a.val + f ((b + 1 : Fin (m + 1)) : ℕ) : ℕ) : ZMod (m + 2)) =
        ((f b.val + f ((a + 1 : Fin (m + 1)) : ℕ) : ℕ) : ZMod (m + 2)) := by
      rw [Nat.cast_add, Nat.cast_add]
      linear_combination hab'
    have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
    have ha := Nat.le_of_lt_succ a.isLt
    have hb := Nat.le_of_lt_succ b.isLt
    have ha1 := Nat.le_of_lt_succ (a + 1).isLt
    have hb1 := Nat.le_of_lt_succ (b + 1).isLt
    have ra := hr _ ha
    have rb := hr _ hb
    have ra1 := hr _ ha1
    have rb1 := hr _ hb1
    have h3 := mod_cases _ _ (m + 2) (by omega) (by omega) h2
    exact Fin.ext (hs _ _ _ _ ha hb (succ_cases m a) (succ_cases m b) h3)

/-- The partial sums of the R-sequencing. -/
def P (n r j : ℕ) : ℕ :=
  if j % 2 = 0 then j / 2 else if j < 2 * r then n - (j + 1) / 2 else n - 1 - (j + 1) / 2

theorem P_spec (n r j : ℕ) (hj : j + 2 ≤ n) :
    (j % 2 = 0 ∧ P n r j = j / 2) ∨ (j % 2 = 1 ∧ j < 2 * r ∧ P n r j + (j + 1) / 2 = n) ∨
      (j % 2 = 1 ∧ 2 * r ≤ j ∧ P n r j + (j + 1) / 2 + 1 = n) := by
  unfold P
  split_ifs <;> first | (left; omega) | (right; left; omega) | (right; right; omega)

theorem dspec (n r k kn : ℕ) (hn : n = 4 * r + 1 ∨ n = 4 * r + 3) (hn3 : 3 ≤ n) (hk : k + 2 ≤ n)
    (hs : (k + 2 = n ∧ kn = 0) ∨ (k + 2 < n ∧ kn = k + 1)) :
    (k % 2 = 0 ∧ k + 1 < 2 * r ∧ P n r k + n = P n r kn + (k + 1)) ∨
      (k % 2 = 0 ∧ 2 * r ≤ k ∧ k + 2 < n ∧ P n r k + n = P n r kn + (k + 2)) ∨
      (k % 2 = 1 ∧ k < 2 * r ∧ P n r k + (k + 1) = P n r kn + n) ∨
      (k % 2 = 1 ∧ 2 * r ≤ k ∧ k + 2 < n ∧ P n r k + (k + 2) = P n r kn + n) ∨
      (k + 2 = n ∧ 2 * P n r k + 1 = 2 * P n r kn + n) := by
  have hkn : kn + 2 ≤ n := by omega
  rcases P_spec n r k hk with h1 | h1 | h1 <;> rcases P_spec n r kn hkn with h2 | h2 | h2 <;>
    rcases hs with h3 | h3 <;>
    first
      | (left; omega)
      | (right; left; omega)
      | (right; right; left; omega)
      | (right; right; right; left; omega)
      | (right; right; right; right; omega)

theorem dinj (n r k k' kn kn' : ℕ) (hn : n = 4 * r + 1 ∨ n = 4 * r + 3) (hn3 : 3 ≤ n)
    (hk : k + 2 ≤ n) (hk' : k' + 2 ≤ n)
    (hs : (k + 2 = n ∧ kn = 0) ∨ (k + 2 < n ∧ kn = k + 1))
    (hs' : (k' + 2 = n ∧ kn' = 0) ∨ (k' + 2 < n ∧ kn' = k' + 1))
    (e : P n r k + P n r kn' = P n r k' + P n r kn ∨
      P n r k + P n r kn' = P n r k' + P n r kn + n ∨
      P n r k' + P n r kn = P n r k + P n r kn' + n) : k = k' := by
  rcases dspec n r k kn hn hn3 hk hs with h1 | h1 | h1 | h1 | h1 <;>
    rcases dspec n r k' kn' hn hn3 hk' hs' with h2 | h2 | h2 | h2 | h2 <;> omega

theorem core (m r : ℕ) (hn : m + 2 = 4 * r + 1 ∨ m + 2 = 4 * r + 3) :
    ∃ g : Fin (m + 1) → ZMod (m + 2), Function.Injective g ∧ (∀ k, g k ≠ 0) ∧
      Function.Injective (fun k => g k - g (finRotate (m + 1) k)) := by
  refine build m (m + 2 - r - 1) (P (m + 2) r) (by omega) ?_ ?_ ?_
  · intro k hk
    rcases P_spec (m + 2) r k (by omega) with h1 | h1 | h1 <;> refine ⟨?_, ?_⟩ <;> omega
  · intro k k' hk hk' h
    rcases P_spec (m + 2) r k (by omega) with h1 | h1 | h1 <;>
      rcases P_spec (m + 2) r k' (by omega) with h2 | h2 | h2 <;> omega
  · intro k k' kn kn' hk hk' hs hs' e
    exact dinj (m + 2) r k k' kn kn' hn (by omega) (by omega) (by omega) (by omega) (by omega) e

end OMA.A228762Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a228762.main := by
  intro n hodd hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hodd' : (m + 2) % 2 = 1 := Nat.odd_iff.mp hodd
  have h4 : m + 2 = 4 * ((m + 2) / 4) + 1 ∨ m + 2 = 4 * ((m + 2) / 4) + 3 := by omega
  exact OMA.A228762Proof.core m ((m + 2) / 4) h4
