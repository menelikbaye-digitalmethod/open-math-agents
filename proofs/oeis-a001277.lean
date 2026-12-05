import OMAStatements.S_oeis_a001277
import Mathlib

/-!
OEIS A001277. Write `D r = avoid r r` and `E r = avoid (r + 1) r`. By induction on the second
argument,
  `avoid (c + d + 2) (c + 1) = (d + 1) avoid (c + d + 1) (c + 1) + (c + 1) avoid (c + d + 1) c`,
which for `d = 0` gives `E (c + 1) = D (c + 1) + (c + 1) E c`; with `D (c + 1) = E c - D c` this is
the derangement recurrence `D (c + 2) = (c + 1) (D (c + 1) + D c)`, hence
`D (r + 1) - (r + 1) D r = (-1) ^ (r + 1)`. Reflecting the sum, `a n` is the sum of `j E (j - 1)`
over `1 ≤ j < n`, so `a (c + 2) = a (c + 1) + D (c + 2)`. Both claims follow: the first by
induction with `fixedBlock (n + 1) = fixedBlock n + (n + 1) D n`, the second directly from the
derangement recurrence.
-/

namespace OMA.A001277

open OMA.S_oeis_a001277

lemma avoid_zero (r : ℕ) : avoid r 0 = r.factorial := by rw [avoid]

lemma avoid_succ (r b : ℕ) : avoid r (b + 1) = avoid r b - avoid (r - 1) b := by rw [avoid]

lemma Q0 (d : ℕ) :
    avoid (d + 2) 1 = ((d : ℤ) + 1) * avoid (d + 1) 1 + avoid (d + 1) 0 := by
  have h1 : avoid (d + 2) 1 = avoid (d + 2) 0 - avoid (d + 1) 0 := avoid_succ (d + 2) 0
  have h2 : avoid (d + 1) 1 = avoid (d + 1) 0 - avoid d 0 := avoid_succ (d + 1) 0
  rw [h1, h2, avoid_zero, avoid_zero, avoid_zero]
  push_cast [Nat.factorial_succ]
  ring

lemma Q (c : ℕ) : ∀ d : ℕ, avoid (c + d + 2) (c + 1) =
    ((d : ℤ) + 1) * avoid (c + d + 1) (c + 1) + ((c : ℤ) + 1) * avoid (c + d + 1) c := by
  induction c with
  | zero =>
    intro d
    rw [show 0 + d + 2 = d + 2 by omega, show 0 + d + 1 = d + 1 by omega]
    simp only [Nat.cast_zero, zero_add, one_mul]
    exact Q0 d
  | succ c ih =>
    intro d
    have h1 := ih (d + 1)
    have h2 := ih d
    have u3 := avoid_succ (c + 1 + d + 2) (c + 1)
    have u2 := avoid_succ (c + 1 + d + 1) (c + 1)
    have hs := avoid_succ (c + 1 + d + 1) c
    obtain ⟨X, hX⟩ : ∃ X, X = c + d := ⟨_, rfl⟩
    have i1 : c + (d + 1) + 2 = X + 3 := by omega
    have i2 : c + (d + 1) + 1 = X + 2 := by omega
    have i3 : c + d + 2 = X + 2 := by omega
    have i4 : c + d + 1 = X + 1 := by omega
    have i5 : c + 1 + d + 2 = X + 3 := by omega
    have i6 : c + 1 + d + 2 - 1 = X + 2 := by omega
    have i7 : c + 1 + d + 1 = X + 2 := by omega
    have i8 : c + 1 + d + 1 - 1 = X + 1 := by omega
    rw [i1, i2] at h1
    rw [i3, i4] at h2
    rw [i6, i5] at u3
    rw [i8, i7] at u2
    rw [i8, i7] at hs
    rw [i5, i7, u3, u2]
    push_cast at h1 ⊢
    linear_combination h1 - h2 - ((c : ℤ) + 1) * hs

lemma hE (c : ℕ) :
    avoid (c + 1 + 1) (c + 1) = avoid (c + 1) (c + 1) + ((c : ℤ) + 1) * avoid (c + 1) c := by
  have h := Q c 0
  simp only [Nat.add_zero, Nat.cast_zero, zero_add, one_mul] at h
  exact h

lemma hD (c : ℕ) : avoid (c + 1) (c + 1) = avoid (c + 1) c - avoid c c := avoid_succ (c + 1) c

lemma hDD (c : ℕ) : avoid (c + 1 + 1) (c + 1 + 1) =
    ((c : ℤ) + 1) * (avoid (c + 1) (c + 1) + avoid c c) := by
  have f1 : avoid (c + 1 + 1) (c + 1 + 1) = avoid (c + 1 + 1) (c + 1) - avoid (c + 1) (c + 1) :=
    avoid_succ (c + 1 + 1) (c + 1)
  have f2 := hE c
  have f3 := hD c
  linear_combination f1 + f2 - ((c : ℤ) + 1) * f3

lemma hK (r : ℕ) : avoid (r + 1) (r + 1) - ((r : ℤ) + 1) * avoid r r = (-1) ^ (r + 1) := by
  induction r with
  | zero => simp [avoid]
  | succ r ih =>
    have f := hDD r
    push_cast
    linear_combination f - ih

lemma a_eq (n : ℕ) : a n = ∑ j ∈ Finset.Ico 1 n, (j : ℤ) * avoid j (j - 1) := by
  unfold a
  have h1 : ∀ k ∈ Finset.Ico 1 n,
      (∑ _start ∈ Finset.range (n - k), avoid (n - k) (n - k - 1)) =
        ((n - k : ℕ) : ℤ) * avoid (n - k) (n - k - 1) := by
    intro k _
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Finset.sum_congr rfl h1]
  have hr := Finset.sum_Ico_reflect (fun j => ((j : ℕ) : ℤ) * avoid j (j - 1)) 1
    (show n ≤ n + 1 by omega)
  have e1 : n + 1 - n = 1 := by omega
  have e2 : n + 1 - 1 = n := by omega
  rw [e1, e2] at hr
  exact hr

lemma a_succ (c : ℕ) : a (c + 1 + 1) = a (c + 1) + avoid (c + 1 + 1) (c + 1 + 1) := by
  rw [a_eq, a_eq, Finset.sum_Ico_succ_top (by omega : 1 ≤ c + 1)]
  congr 1
  have f1 : avoid (c + 1 + 1) (c + 1 + 1) = avoid (c + 1 + 1) (c + 1) - avoid (c + 1) (c + 1) :=
    avoid_succ (c + 1 + 1) (c + 1)
  have f2 := hE c
  have e : c + 1 - 1 = c := by omega
  rw [e]
  push_cast
  linear_combination -f1 - f2

lemma fixedBlock_succ (n : ℕ) :
    fixedBlock (n + 1) = fixedBlock n + ((n : ℤ) + 1) * avoid n n := by
  unfold fixedBlock
  rw [Finset.sum_range_succ, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [Nat.cast_add, Nat.cast_one]

end OMA.A001277

open OMA.S_oeis_a001277 OMA.A001277 in
theorem OMA.solution : type_of% @OMA.S_oeis_a001277.main := by
  constructor
  · intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [if_pos (by decide)]
      decide
    | succ n hn ih =>
      obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
      have hs := a_succ c
      have hf := fixedBlock_succ (c + 1)
      have hk := hK (c + 1)
      push_cast at hf hk
      rcases Nat.even_or_odd (c + 1) with he | ho
      · rw [if_pos he] at ih
        rw [if_neg (Nat.not_even_iff_odd.mpr he.add_one)]
        have hpow : (-1 : ℤ) ^ (c + 1 + 1) = -1 := Odd.neg_one_pow he.add_one
        linear_combination hs + ih - hf + hk + hpow
      · rw [if_neg (Nat.not_even_iff_odd.mpr ho)] at ih
        rw [if_pos ho.add_one]
        have hpow : (-1 : ℤ) ^ (c + 1 + 1) = 1 := Even.neg_one_pow ho.add_one
        linear_combination hs + ih - hf + hk + hpow
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 + 1 + 1 + 1 := ⟨n - 5, by omega⟩
    have e1 : m + 1 + 1 + 1 + 1 + 1 - 1 = m + 1 + 1 + 1 + 1 := by omega
    have e3 : m + 1 + 1 + 1 + 1 + 1 - 3 = m + 1 + 1 := by omega
    rw [e1, e3]
    have s5 := a_succ (m + 1 + 1 + 1)
    have s4 := a_succ (m + 1 + 1)
    have s3 := a_succ (m + 1)
    have hd := hDD (m + 1 + 1 + 1)
    push_cast at hd ⊢
    linear_combination s5 - ((m : ℤ) + 4) * s4 - ((m : ℤ) + 4) * s3 + hd
