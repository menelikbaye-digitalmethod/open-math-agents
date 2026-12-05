import OMAReductions.R_oeis_a368690_R1
import Mathlib

/-!
# Proof of `oeis-a368690.R1.H1`

Every trajectory starting in 4..100 reaches 2. The map is evaluated with a structural trial-division
primality test proved equivalent to `Nat.Prime`; prime counts are checked incrementally along a sorted
table of the visited composites, and each start value is chained to 2 along its trajectory.
-/

namespace A368
open OMA.S_oeis_a368690

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

def fg : ℕ → ℕ
  | 0 => 0
  | k+1 => if ptest (k+1) then k+1 else fg k

lemma fg_eq (m : ℕ) : Nat.findGreatest Nat.Prime m = fg m := by
  induction m with
  | zero => simp [fg]
  | succ k ih =>
    rw [Nat.findGreatest_succ, fg, ih]
    by_cases h : Nat.Prime (k+1)
    · simp [h, (ptest_iff _).mpr h]
    · have : ptest (k+1) = false := by
        cases e : ptest (k+1)
        · rfl
        · exact absurd ((ptest_iff _).mp e) h
      simp [h, this]

def cr (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => cr a d + if ptest (a+d) then 1 else 0

lemma count_eq (a d : ℕ) : Nat.count Nat.Prime (a+d) = Nat.count Nat.Prime a + cr a d := by
  induction d with
  | zero => simp [cr]
  | succ d ih =>
    rw [← add_assoc, Nat.count_succ, ih, cr, add_assoc]
    congr 2
    by_cases h : Nat.Prime (a+d)
    · simp [h, (ptest_iff _).mpr h]
    · have : ptest (a+d) = false := by
        cases e : ptest (a+d)
        · rfl
        · exact absurd ((ptest_iff _).mp e) h
      simp [h, this]

def R (x : ℕ) : Prop := ∃ i : ℕ, g^[i] x = 2

lemma R2 : R 2 := ⟨0, rfl⟩

lemma step {x y : ℕ} (h : g x = y) (hy : R y) : R x := by
  obtain ⟨i, hi⟩ := hy
  exact ⟨i+1, by rw [Function.iterate_succ_apply, h, hi]⟩

lemma g_comp {x c : ℕ} (h2 : x ≠ 2) (hp : ptest x = false) (hc : Nat.count Nat.Prime (x+1) = c) :
    g x = x + c := by
  have : ¬ x.Prime := fun h => by rw [(ptest_iff x).mpr h] at hp; exact Bool.noConfusion hp
  simp only [g, h2, this, if_false]
  rw [← hc]; rfl

lemma g_prime {x : ℕ} (h2 : x ≠ 2) (hp : ptest x = true) :
    g x = x - fg (x-1) := by
  have := (ptest_iff x).mp hp
  simp only [g, h2, this, if_false, if_true, prevPrime, fg_eq]

end A368
namespace A368
open OMA.S_oeis_a368690

lemma c5 : Nat.count Nat.Prime 5 = 2 := by
  have e := count_eq 0 5
  rw [Nat.count_zero] at e
  have e2 : cr 0 5 = 2 := by decide +kernel
  rw [e2] at e
  exact e

lemma c7 : Nat.count Nat.Prime 7 = 3 := by
  have e := count_eq 5 2
  rw [c5] at e
  have e2 : cr 5 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c9 : Nat.count Nat.Prime 9 = 4 := by
  have e := count_eq 7 2
  rw [c7] at e
  have e2 : cr 7 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c10 : Nat.count Nat.Prime 10 = 4 := by
  have e := count_eq 9 1
  rw [c9] at e
  have e2 : cr 9 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c11 : Nat.count Nat.Prime 11 = 4 := by
  have e := count_eq 10 1
  rw [c10] at e
  have e2 : cr 10 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c13 : Nat.count Nat.Prime 13 = 5 := by
  have e := count_eq 11 2
  rw [c11] at e
  have e2 : cr 11 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c15 : Nat.count Nat.Prime 15 = 6 := by
  have e := count_eq 13 2
  rw [c13] at e
  have e2 : cr 13 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c16 : Nat.count Nat.Prime 16 = 6 := by
  have e := count_eq 15 1
  rw [c15] at e
  have e2 : cr 15 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c17 : Nat.count Nat.Prime 17 = 6 := by
  have e := count_eq 16 1
  rw [c16] at e
  have e2 : cr 16 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c19 : Nat.count Nat.Prime 19 = 7 := by
  have e := count_eq 17 2
  rw [c17] at e
  have e2 : cr 17 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c21 : Nat.count Nat.Prime 21 = 8 := by
  have e := count_eq 19 2
  rw [c19] at e
  have e2 : cr 19 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c22 : Nat.count Nat.Prime 22 = 8 := by
  have e := count_eq 21 1
  rw [c21] at e
  have e2 : cr 21 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c23 : Nat.count Nat.Prime 23 = 8 := by
  have e := count_eq 22 1
  rw [c22] at e
  have e2 : cr 22 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c25 : Nat.count Nat.Prime 25 = 9 := by
  have e := count_eq 23 2
  rw [c23] at e
  have e2 : cr 23 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c26 : Nat.count Nat.Prime 26 = 9 := by
  have e := count_eq 25 1
  rw [c25] at e
  have e2 : cr 25 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c27 : Nat.count Nat.Prime 27 = 9 := by
  have e := count_eq 26 1
  rw [c26] at e
  have e2 : cr 26 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c28 : Nat.count Nat.Prime 28 = 9 := by
  have e := count_eq 27 1
  rw [c27] at e
  have e2 : cr 27 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c29 : Nat.count Nat.Prime 29 = 9 := by
  have e := count_eq 28 1
  rw [c28] at e
  have e2 : cr 28 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c31 : Nat.count Nat.Prime 31 = 10 := by
  have e := count_eq 29 2
  rw [c29] at e
  have e2 : cr 29 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c33 : Nat.count Nat.Prime 33 = 11 := by
  have e := count_eq 31 2
  rw [c31] at e
  have e2 : cr 31 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c34 : Nat.count Nat.Prime 34 = 11 := by
  have e := count_eq 33 1
  rw [c33] at e
  have e2 : cr 33 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c35 : Nat.count Nat.Prime 35 = 11 := by
  have e := count_eq 34 1
  rw [c34] at e
  have e2 : cr 34 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c36 : Nat.count Nat.Prime 36 = 11 := by
  have e := count_eq 35 1
  rw [c35] at e
  have e2 : cr 35 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c37 : Nat.count Nat.Prime 37 = 11 := by
  have e := count_eq 36 1
  rw [c36] at e
  have e2 : cr 36 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c39 : Nat.count Nat.Prime 39 = 12 := by
  have e := count_eq 37 2
  rw [c37] at e
  have e2 : cr 37 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c40 : Nat.count Nat.Prime 40 = 12 := by
  have e := count_eq 39 1
  rw [c39] at e
  have e2 : cr 39 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c41 : Nat.count Nat.Prime 41 = 12 := by
  have e := count_eq 40 1
  rw [c40] at e
  have e2 : cr 40 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c43 : Nat.count Nat.Prime 43 = 13 := by
  have e := count_eq 41 2
  rw [c41] at e
  have e2 : cr 41 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c45 : Nat.count Nat.Prime 45 = 14 := by
  have e := count_eq 43 2
  rw [c43] at e
  have e2 : cr 43 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c46 : Nat.count Nat.Prime 46 = 14 := by
  have e := count_eq 45 1
  rw [c45] at e
  have e2 : cr 45 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c47 : Nat.count Nat.Prime 47 = 14 := by
  have e := count_eq 46 1
  rw [c46] at e
  have e2 : cr 46 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c49 : Nat.count Nat.Prime 49 = 15 := by
  have e := count_eq 47 2
  rw [c47] at e
  have e2 : cr 47 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c50 : Nat.count Nat.Prime 50 = 15 := by
  have e := count_eq 49 1
  rw [c49] at e
  have e2 : cr 49 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c51 : Nat.count Nat.Prime 51 = 15 := by
  have e := count_eq 50 1
  rw [c50] at e
  have e2 : cr 50 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c52 : Nat.count Nat.Prime 52 = 15 := by
  have e := count_eq 51 1
  rw [c51] at e
  have e2 : cr 51 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c53 : Nat.count Nat.Prime 53 = 15 := by
  have e := count_eq 52 1
  rw [c52] at e
  have e2 : cr 52 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c55 : Nat.count Nat.Prime 55 = 16 := by
  have e := count_eq 53 2
  rw [c53] at e
  have e2 : cr 53 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c56 : Nat.count Nat.Prime 56 = 16 := by
  have e := count_eq 55 1
  rw [c55] at e
  have e2 : cr 55 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c57 : Nat.count Nat.Prime 57 = 16 := by
  have e := count_eq 56 1
  rw [c56] at e
  have e2 : cr 56 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c58 : Nat.count Nat.Prime 58 = 16 := by
  have e := count_eq 57 1
  rw [c57] at e
  have e2 : cr 57 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c59 : Nat.count Nat.Prime 59 = 16 := by
  have e := count_eq 58 1
  rw [c58] at e
  have e2 : cr 58 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c61 : Nat.count Nat.Prime 61 = 17 := by
  have e := count_eq 59 2
  rw [c59] at e
  have e2 : cr 59 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c63 : Nat.count Nat.Prime 63 = 18 := by
  have e := count_eq 61 2
  rw [c61] at e
  have e2 : cr 61 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c64 : Nat.count Nat.Prime 64 = 18 := by
  have e := count_eq 63 1
  rw [c63] at e
  have e2 : cr 63 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c65 : Nat.count Nat.Prime 65 = 18 := by
  have e := count_eq 64 1
  rw [c64] at e
  have e2 : cr 64 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c66 : Nat.count Nat.Prime 66 = 18 := by
  have e := count_eq 65 1
  rw [c65] at e
  have e2 : cr 65 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c67 : Nat.count Nat.Prime 67 = 18 := by
  have e := count_eq 66 1
  rw [c66] at e
  have e2 : cr 66 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c69 : Nat.count Nat.Prime 69 = 19 := by
  have e := count_eq 67 2
  rw [c67] at e
  have e2 : cr 67 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c70 : Nat.count Nat.Prime 70 = 19 := by
  have e := count_eq 69 1
  rw [c69] at e
  have e2 : cr 69 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c71 : Nat.count Nat.Prime 71 = 19 := by
  have e := count_eq 70 1
  rw [c70] at e
  have e2 : cr 70 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c73 : Nat.count Nat.Prime 73 = 20 := by
  have e := count_eq 71 2
  rw [c71] at e
  have e2 : cr 71 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c75 : Nat.count Nat.Prime 75 = 21 := by
  have e := count_eq 73 2
  rw [c73] at e
  have e2 : cr 73 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c76 : Nat.count Nat.Prime 76 = 21 := by
  have e := count_eq 75 1
  rw [c75] at e
  have e2 : cr 75 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c77 : Nat.count Nat.Prime 77 = 21 := by
  have e := count_eq 76 1
  rw [c76] at e
  have e2 : cr 76 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c78 : Nat.count Nat.Prime 78 = 21 := by
  have e := count_eq 77 1
  rw [c77] at e
  have e2 : cr 77 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c79 : Nat.count Nat.Prime 79 = 21 := by
  have e := count_eq 78 1
  rw [c78] at e
  have e2 : cr 78 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c81 : Nat.count Nat.Prime 81 = 22 := by
  have e := count_eq 79 2
  rw [c79] at e
  have e2 : cr 79 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c82 : Nat.count Nat.Prime 82 = 22 := by
  have e := count_eq 81 1
  rw [c81] at e
  have e2 : cr 81 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c83 : Nat.count Nat.Prime 83 = 22 := by
  have e := count_eq 82 1
  rw [c82] at e
  have e2 : cr 82 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c85 : Nat.count Nat.Prime 85 = 23 := by
  have e := count_eq 83 2
  rw [c83] at e
  have e2 : cr 83 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c86 : Nat.count Nat.Prime 86 = 23 := by
  have e := count_eq 85 1
  rw [c85] at e
  have e2 : cr 85 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c87 : Nat.count Nat.Prime 87 = 23 := by
  have e := count_eq 86 1
  rw [c86] at e
  have e2 : cr 86 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c88 : Nat.count Nat.Prime 88 = 23 := by
  have e := count_eq 87 1
  rw [c87] at e
  have e2 : cr 87 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c89 : Nat.count Nat.Prime 89 = 23 := by
  have e := count_eq 88 1
  rw [c88] at e
  have e2 : cr 88 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c91 : Nat.count Nat.Prime 91 = 24 := by
  have e := count_eq 89 2
  rw [c89] at e
  have e2 : cr 89 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c92 : Nat.count Nat.Prime 92 = 24 := by
  have e := count_eq 91 1
  rw [c91] at e
  have e2 : cr 91 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c93 : Nat.count Nat.Prime 93 = 24 := by
  have e := count_eq 92 1
  rw [c92] at e
  have e2 : cr 92 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c94 : Nat.count Nat.Prime 94 = 24 := by
  have e := count_eq 93 1
  rw [c93] at e
  have e2 : cr 93 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c95 : Nat.count Nat.Prime 95 = 24 := by
  have e := count_eq 94 1
  rw [c94] at e
  have e2 : cr 94 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c96 : Nat.count Nat.Prime 96 = 24 := by
  have e := count_eq 95 1
  rw [c95] at e
  have e2 : cr 95 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c97 : Nat.count Nat.Prime 97 = 24 := by
  have e := count_eq 96 1
  rw [c96] at e
  have e2 : cr 96 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c99 : Nat.count Nat.Prime 99 = 25 := by
  have e := count_eq 97 2
  rw [c97] at e
  have e2 : cr 97 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c100 : Nat.count Nat.Prime 100 = 25 := by
  have e := count_eq 99 1
  rw [c99] at e
  have e2 : cr 99 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c101 : Nat.count Nat.Prime 101 = 25 := by
  have e := count_eq 100 1
  rw [c100] at e
  have e2 : cr 100 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c103 : Nat.count Nat.Prime 103 = 26 := by
  have e := count_eq 101 2
  rw [c101] at e
  have e2 : cr 101 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c105 : Nat.count Nat.Prime 105 = 27 := by
  have e := count_eq 103 2
  rw [c103] at e
  have e2 : cr 103 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c109 : Nat.count Nat.Prime 109 = 28 := by
  have e := count_eq 105 4
  rw [c105] at e
  have e2 : cr 105 4 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c111 : Nat.count Nat.Prime 111 = 29 := by
  have e := count_eq 109 2
  rw [c109] at e
  have e2 : cr 109 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c112 : Nat.count Nat.Prime 112 = 29 := by
  have e := count_eq 111 1
  rw [c111] at e
  have e2 : cr 111 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c115 : Nat.count Nat.Prime 115 = 30 := by
  have e := count_eq 112 3
  rw [c112] at e
  have e2 : cr 112 3 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c116 : Nat.count Nat.Prime 116 = 30 := by
  have e := count_eq 115 1
  rw [c115] at e
  have e2 : cr 115 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c117 : Nat.count Nat.Prime 117 = 30 := by
  have e := count_eq 116 1
  rw [c116] at e
  have e2 : cr 116 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c118 : Nat.count Nat.Prime 118 = 30 := by
  have e := count_eq 117 1
  rw [c117] at e
  have e2 : cr 117 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c119 : Nat.count Nat.Prime 119 = 30 := by
  have e := count_eq 118 1
  rw [c118] at e
  have e2 : cr 118 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c120 : Nat.count Nat.Prime 120 = 30 := by
  have e := count_eq 119 1
  rw [c119] at e
  have e2 : cr 119 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c121 : Nat.count Nat.Prime 121 = 30 := by
  have e := count_eq 120 1
  rw [c120] at e
  have e2 : cr 120 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c124 : Nat.count Nat.Prime 124 = 30 := by
  have e := count_eq 121 3
  rw [c121] at e
  have e2 : cr 121 3 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c125 : Nat.count Nat.Prime 125 = 30 := by
  have e := count_eq 124 1
  rw [c124] at e
  have e2 : cr 124 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c126 : Nat.count Nat.Prime 126 = 30 := by
  have e := count_eq 125 1
  rw [c125] at e
  have e2 : cr 125 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c129 : Nat.count Nat.Prime 129 = 31 := by
  have e := count_eq 126 3
  rw [c126] at e
  have e2 : cr 126 3 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c137 : Nat.count Nat.Prime 137 = 32 := by
  have e := count_eq 129 8
  rw [c129] at e
  have e2 : cr 129 8 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c141 : Nat.count Nat.Prime 141 = 34 := by
  have e := count_eq 137 4
  rw [c137] at e
  have e2 : cr 137 4 = 2 := by decide +kernel
  rw [e2] at e
  exact e

lemma c145 : Nat.count Nat.Prime 145 = 34 := by
  have e := count_eq 141 4
  rw [c141] at e
  have e2 : cr 141 4 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c146 : Nat.count Nat.Prime 146 = 34 := by
  have e := count_eq 145 1
  rw [c145] at e
  have e2 : cr 145 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c147 : Nat.count Nat.Prime 147 = 34 := by
  have e := count_eq 146 1
  rw [c146] at e
  have e2 : cr 146 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c148 : Nat.count Nat.Prime 148 = 34 := by
  have e := count_eq 147 1
  rw [c147] at e
  have e2 : cr 147 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c149 : Nat.count Nat.Prime 149 = 34 := by
  have e := count_eq 148 1
  rw [c148] at e
  have e2 : cr 148 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c151 : Nat.count Nat.Prime 151 = 35 := by
  have e := count_eq 149 2
  rw [c149] at e
  have e2 : cr 149 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c154 : Nat.count Nat.Prime 154 = 36 := by
  have e := count_eq 151 3
  rw [c151] at e
  have e2 : cr 151 3 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c155 : Nat.count Nat.Prime 155 = 36 := by
  have e := count_eq 154 1
  rw [c154] at e
  have e2 : cr 154 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c156 : Nat.count Nat.Prime 156 = 36 := by
  have e := count_eq 155 1
  rw [c155] at e
  have e2 : cr 155 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c160 : Nat.count Nat.Prime 160 = 37 := by
  have e := count_eq 156 4
  rw [c156] at e
  have e2 : cr 156 4 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c169 : Nat.count Nat.Prime 169 = 39 := by
  have e := count_eq 160 9
  rw [c160] at e
  have e2 : cr 160 9 = 2 := by decide +kernel
  rw [e2] at e
  exact e

lemma c175 : Nat.count Nat.Prime 175 = 40 := by
  have e := count_eq 169 6
  rw [c169] at e
  have e2 : cr 169 6 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c179 : Nat.count Nat.Prime 179 = 40 := by
  have e := count_eq 175 4
  rw [c175] at e
  have e2 : cr 175 4 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c181 : Nat.count Nat.Prime 181 = 41 := by
  have e := count_eq 179 2
  rw [c179] at e
  have e2 : cr 179 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c183 : Nat.count Nat.Prime 183 = 42 := by
  have e := count_eq 181 2
  rw [c181] at e
  have e2 : cr 181 2 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c186 : Nat.count Nat.Prime 186 = 42 := by
  have e := count_eq 183 3
  rw [c183] at e
  have e2 : cr 183 3 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c190 : Nat.count Nat.Prime 190 = 42 := by
  have e := count_eq 186 4
  rw [c186] at e
  have e2 : cr 186 4 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c191 : Nat.count Nat.Prime 191 = 42 := by
  have e := count_eq 190 1
  rw [c190] at e
  have e2 : cr 190 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c197 : Nat.count Nat.Prime 197 = 44 := by
  have e := count_eq 191 6
  rw [c191] at e
  have e2 : cr 191 6 = 2 := by decide +kernel
  rw [e2] at e
  exact e

lemma c208 : Nat.count Nat.Prime 208 = 46 := by
  have e := count_eq 197 11
  rw [c197] at e
  have e2 : cr 197 11 = 2 := by decide +kernel
  rw [e2] at e
  exact e

lemma c215 : Nat.count Nat.Prime 215 = 47 := by
  have e := count_eq 208 7
  rw [c208] at e
  have e2 : cr 208 7 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c219 : Nat.count Nat.Prime 219 = 47 := by
  have e := count_eq 215 4
  rw [c215] at e
  have e2 : cr 215 4 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c222 : Nat.count Nat.Prime 222 = 47 := by
  have e := count_eq 219 3
  rw [c219] at e
  have e2 : cr 219 3 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c225 : Nat.count Nat.Prime 225 = 48 := by
  have e := count_eq 222 3
  rw [c222] at e
  have e2 : cr 222 3 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c232 : Nat.count Nat.Prime 232 = 50 := by
  have e := count_eq 225 7
  rw [c225] at e
  have e2 : cr 225 7 = 2 := by decide +kernel
  rw [e2] at e
  exact e

lemma c233 : Nat.count Nat.Prime 233 = 50 := by
  have e := count_eq 232 1
  rw [c232] at e
  have e2 : cr 232 1 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c241 : Nat.count Nat.Prime 241 = 52 := by
  have e := count_eq 233 8
  rw [c233] at e
  have e2 : cr 233 8 = 2 := by decide +kernel
  rw [e2] at e
  exact e

lemma c254 : Nat.count Nat.Prime 254 = 54 := by
  have e := count_eq 241 13
  rw [c241] at e
  have e2 : cr 241 13 = 2 := by decide +kernel
  rw [e2] at e
  exact e

lemma c262 : Nat.count Nat.Prime 262 = 55 := by
  have e := count_eq 254 8
  rw [c254] at e
  have e2 : cr 254 8 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c266 : Nat.count Nat.Prime 266 = 56 := by
  have e := count_eq 262 4
  rw [c262] at e
  have e2 : cr 262 4 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c269 : Nat.count Nat.Prime 269 = 56 := by
  have e := count_eq 266 3
  rw [c266] at e
  have e2 : cr 266 3 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c273 : Nat.count Nat.Prime 273 = 58 := by
  have e := count_eq 269 4
  rw [c269] at e
  have e2 : cr 269 4 = 2 := by decide +kernel
  rw [e2] at e
  exact e

lemma c283 : Nat.count Nat.Prime 283 = 60 := by
  have e := count_eq 273 10
  rw [c273] at e
  have e2 : cr 273 10 = 2 := by decide +kernel
  rw [e2] at e
  exact e

lemma c293 : Nat.count Nat.Prime 293 = 61 := by
  have e := count_eq 283 10
  rw [c283] at e
  have e2 : cr 283 10 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c317 : Nat.count Nat.Prime 317 = 65 := by
  have e := count_eq 293 24
  rw [c293] at e
  have e2 : cr 293 24 = 4 := by decide +kernel
  rw [e2] at e
  exact e

lemma c322 : Nat.count Nat.Prime 322 = 66 := by
  have e := count_eq 317 5
  rw [c317] at e
  have e2 : cr 317 5 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c325 : Nat.count Nat.Prime 325 = 66 := by
  have e := count_eq 322 3
  rw [c322] at e
  have e2 : cr 322 3 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c331 : Nat.count Nat.Prime 331 = 66 := by
  have e := count_eq 325 6
  rw [c325] at e
  have e2 : cr 325 6 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c343 : Nat.count Nat.Prime 343 = 68 := by
  have e := count_eq 331 12
  rw [c331] at e
  have e2 : cr 331 12 = 2 := by decide +kernel
  rw [e2] at e
  exact e

lemma c382 : Nat.count Nat.Prime 382 = 75 := by
  have e := count_eq 343 39
  rw [c343] at e
  have e2 : cr 343 39 = 7 := by decide +kernel
  rw [e2] at e
  exact e

lemma c388 : Nat.count Nat.Prime 388 = 76 := by
  have e := count_eq 382 6
  rw [c382] at e
  have e2 : cr 382 6 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c391 : Nat.count Nat.Prime 391 = 77 := by
  have e := count_eq 388 3
  rw [c388] at e
  have e2 : cr 388 3 = 1 := by decide +kernel
  rw [e2] at e
  exact e

lemma c397 : Nat.count Nat.Prime 397 = 77 := by
  have e := count_eq 391 6
  rw [c391] at e
  have e2 : cr 391 6 = 0 := by decide +kernel
  rw [e2] at e
  exact e

lemma c411 : Nat.count Nat.Prime 411 = 80 := by
  have e := count_eq 397 14
  rw [c397] at e
  have e2 : cr 397 14 = 3 := by decide +kernel
  rw [e2] at e
  exact e

lemma c457 : Nat.count Nat.Prime 457 = 87 := by
  have e := count_eq 411 46
  rw [c411] at e
  have e2 : cr 411 46 = 7 := by decide +kernel
  rw [e2] at e
  exact e

lemma c474 : Nat.count Nat.Prime 474 = 91 := by
  have e := count_eq 457 17
  rw [c457] at e
  have e2 : cr 457 17 = 4 := by decide +kernel
  rw [e2] at e
  exact e

lemma c491 : Nat.count Nat.Prime 491 = 93 := by
  have e := count_eq 474 17
  rw [c474] at e
  have e2 : cr 474 17 = 2 := by decide +kernel
  rw [e2] at e
  exact e

lemma c544 : Nat.count Nat.Prime 544 = 100 := by
  have e := count_eq 491 53
  rw [c491] at e
  have e2 : cr 491 53 = 7 := by decide +kernel
  rw [e2] at e
  exact e

lemma c565 : Nat.count Nat.Prime 565 = 103 := by
  have e := count_eq 544 21
  rw [c544] at e
  have e2 : cr 544 21 = 3 := by decide +kernel
  rw [e2] at e
  exact e

lemma c584 : Nat.count Nat.Prime 584 = 106 := by
  have e := count_eq 565 19
  rw [c565] at e
  have e2 : cr 565 19 = 3 := by decide +kernel
  rw [e2] at e
  exact e

lemma c668 : Nat.count Nat.Prime 668 = 121 := by
  have e := count_eq 584 84
  rw [c584] at e
  have e2 : cr 584 84 = 15 := by decide +kernel
  rw [e2] at e
  exact e

lemma c690 : Nat.count Nat.Prime 690 = 124 := by
  have e := count_eq 668 22
  rw [c668] at e
  have e2 : cr 668 22 = 3 := by decide +kernel
  rw [e2] at e
  exact e

lemma c789 : Nat.count Nat.Prime 789 = 138 := by
  have e := count_eq 690 99
  rw [c690] at e
  have e2 : cr 690 99 = 14 := by decide +kernel
  rw [e2] at e
  exact e

lemma c814 : Nat.count Nat.Prime 814 = 141 := by
  have e := count_eq 789 25
  rw [c789] at e
  have e2 : cr 789 25 = 3 := by decide +kernel
  rw [e2] at e
  exact e

lemma c927 : Nat.count Nat.Prime 927 = 157 := by
  have e := count_eq 814 113
  rw [c814] at e
  have e2 : cr 814 113 = 16 := by decide +kernel
  rw [e2] at e
  exact e

lemma c955 : Nat.count Nat.Prime 955 = 162 := by
  have e := count_eq 927 28
  rw [c927] at e
  have e2 : cr 927 28 = 5 := by decide +kernel
  rw [e2] at e
  exact e

lemma c1084 : Nat.count Nat.Prime 1084 = 180 := by
  have e := count_eq 955 129
  rw [c955] at e
  have e2 : cr 955 129 = 18 := by decide +kernel
  rw [e2] at e
  exact e

lemma c1117 : Nat.count Nat.Prime 1117 = 186 := by
  have e := count_eq 1084 33
  rw [c1084] at e
  have e2 : cr 1084 33 = 6 := by decide +kernel
  rw [e2] at e
  exact e

lemma c1264 : Nat.count Nat.Prime 1264 = 205 := by
  have e := count_eq 1117 147
  rw [c1117] at e
  have e2 : cr 1117 147 = 19 := by decide +kernel
  rw [e2] at e
  exact e

lemma c1303 : Nat.count Nat.Prime 1303 = 212 := by
  have e := count_eq 1264 39
  rw [c1264] at e
  have e2 : cr 1264 39 = 7 := by decide +kernel
  rw [e2] at e
  exact e

lemma c1469 : Nat.count Nat.Prime 1469 = 232 := by
  have e := count_eq 1303 166
  rw [c1303] at e
  have e2 : cr 1303 166 = 20 := by decide +kernel
  rw [e2] at e
  exact e

lemma c1515 : Nat.count Nat.Prime 1515 = 240 := by
  have e := count_eq 1469 46
  rw [c1469] at e
  have e2 : cr 1469 46 = 8 := by decide +kernel
  rw [e2] at e
  exact e

lemma c1701 : Nat.count Nat.Prime 1701 = 266 := by
  have e := count_eq 1515 186
  rw [c1515] at e
  have e2 : cr 1515 186 = 26 := by decide +kernel
  rw [e2] at e
  exact e

lemma c1755 : Nat.count Nat.Prime 1755 = 273 := by
  have e := count_eq 1701 54
  rw [c1701] at e
  have e2 : cr 1701 54 = 7 := by decide +kernel
  rw [e2] at e
  exact e

lemma c1967 : Nat.count Nat.Prime 1967 = 297 := by
  have e := count_eq 1755 212
  rw [c1755] at e
  have e2 : cr 1755 212 = 24 := by decide +kernel
  rw [e2] at e
  exact e

lemma c2264 : Nat.count Nat.Prime 2264 = 335 := by
  have e := count_eq 1967 297
  rw [c1967] at e
  have e2 : cr 1967 297 = 38 := by decide +kernel
  rw [e2] at e
  exact e

lemma c2599 : Nat.count Nat.Prime 2599 = 378 := by
  have e := count_eq 2264 335
  rw [c2264] at e
  have e2 : cr 2264 335 = 43 := by decide +kernel
  rw [e2] at e
  exact e

lemma c2977 : Nat.count Nat.Prime 2977 = 429 := by
  have e := count_eq 2599 378
  rw [c2599] at e
  have e2 : cr 2599 378 = 51 := by decide +kernel
  rw [e2] at e
  exact e

lemma c3406 : Nat.count Nat.Prime 3406 = 478 := by
  have e := count_eq 2977 429
  rw [c2977] at e
  have e2 : cr 2977 429 = 49 := by decide +kernel
  rw [e2] at e
  exact e

lemma c3884 : Nat.count Nat.Prime 3884 = 538 := by
  have e := count_eq 3406 478
  rw [c3406] at e
  have e2 : cr 3406 478 = 60 := by decide +kernel
  rw [e2] at e
  exact e

lemma g4 : g 4 = 6 := g_comp (by decide) (by decide +kernel) c5

lemma g5 : g 5 = 2 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g6 : g 6 = 9 := g_comp (by decide) (by decide +kernel) c7

lemma g7 : g 7 = 2 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g8 : g 8 = 12 := g_comp (by decide) (by decide +kernel) c9

lemma g9 : g 9 = 13 := g_comp (by decide) (by decide +kernel) c10

lemma g10 : g 10 = 14 := g_comp (by decide) (by decide +kernel) c11

lemma g11 : g 11 = 4 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g12 : g 12 = 17 := g_comp (by decide) (by decide +kernel) c13

lemma g13 : g 13 = 2 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g14 : g 14 = 20 := g_comp (by decide) (by decide +kernel) c15

lemma g15 : g 15 = 21 := g_comp (by decide) (by decide +kernel) c16

lemma g16 : g 16 = 22 := g_comp (by decide) (by decide +kernel) c17

lemma g17 : g 17 = 4 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g18 : g 18 = 25 := g_comp (by decide) (by decide +kernel) c19

lemma g19 : g 19 = 2 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g20 : g 20 = 28 := g_comp (by decide) (by decide +kernel) c21

lemma g21 : g 21 = 29 := g_comp (by decide) (by decide +kernel) c22

lemma g22 : g 22 = 30 := g_comp (by decide) (by decide +kernel) c23

lemma g23 : g 23 = 4 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g24 : g 24 = 33 := g_comp (by decide) (by decide +kernel) c25

lemma g25 : g 25 = 34 := g_comp (by decide) (by decide +kernel) c26

lemma g26 : g 26 = 35 := g_comp (by decide) (by decide +kernel) c27

lemma g27 : g 27 = 36 := g_comp (by decide) (by decide +kernel) c28

lemma g28 : g 28 = 37 := g_comp (by decide) (by decide +kernel) c29

lemma g29 : g 29 = 6 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g30 : g 30 = 40 := g_comp (by decide) (by decide +kernel) c31

lemma g31 : g 31 = 2 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g32 : g 32 = 43 := g_comp (by decide) (by decide +kernel) c33

lemma g33 : g 33 = 44 := g_comp (by decide) (by decide +kernel) c34

lemma g34 : g 34 = 45 := g_comp (by decide) (by decide +kernel) c35

lemma g35 : g 35 = 46 := g_comp (by decide) (by decide +kernel) c36

lemma g36 : g 36 = 47 := g_comp (by decide) (by decide +kernel) c37

lemma g37 : g 37 = 6 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g38 : g 38 = 50 := g_comp (by decide) (by decide +kernel) c39

lemma g39 : g 39 = 51 := g_comp (by decide) (by decide +kernel) c40

lemma g40 : g 40 = 52 := g_comp (by decide) (by decide +kernel) c41

lemma g41 : g 41 = 4 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g42 : g 42 = 55 := g_comp (by decide) (by decide +kernel) c43

lemma g43 : g 43 = 2 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g44 : g 44 = 58 := g_comp (by decide) (by decide +kernel) c45

lemma g45 : g 45 = 59 := g_comp (by decide) (by decide +kernel) c46

lemma g46 : g 46 = 60 := g_comp (by decide) (by decide +kernel) c47

lemma g47 : g 47 = 4 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g48 : g 48 = 63 := g_comp (by decide) (by decide +kernel) c49

lemma g49 : g 49 = 64 := g_comp (by decide) (by decide +kernel) c50

lemma g50 : g 50 = 65 := g_comp (by decide) (by decide +kernel) c51

lemma g51 : g 51 = 66 := g_comp (by decide) (by decide +kernel) c52

lemma g52 : g 52 = 67 := g_comp (by decide) (by decide +kernel) c53

lemma g53 : g 53 = 6 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g54 : g 54 = 70 := g_comp (by decide) (by decide +kernel) c55

lemma g55 : g 55 = 71 := g_comp (by decide) (by decide +kernel) c56

lemma g56 : g 56 = 72 := g_comp (by decide) (by decide +kernel) c57

lemma g57 : g 57 = 73 := g_comp (by decide) (by decide +kernel) c58

lemma g58 : g 58 = 74 := g_comp (by decide) (by decide +kernel) c59

lemma g59 : g 59 = 6 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g60 : g 60 = 77 := g_comp (by decide) (by decide +kernel) c61

lemma g61 : g 61 = 2 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g62 : g 62 = 80 := g_comp (by decide) (by decide +kernel) c63

lemma g63 : g 63 = 81 := g_comp (by decide) (by decide +kernel) c64

lemma g64 : g 64 = 82 := g_comp (by decide) (by decide +kernel) c65

lemma g65 : g 65 = 83 := g_comp (by decide) (by decide +kernel) c66

lemma g66 : g 66 = 84 := g_comp (by decide) (by decide +kernel) c67

lemma g67 : g 67 = 6 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g68 : g 68 = 87 := g_comp (by decide) (by decide +kernel) c69

lemma g69 : g 69 = 88 := g_comp (by decide) (by decide +kernel) c70

lemma g70 : g 70 = 89 := g_comp (by decide) (by decide +kernel) c71

lemma g71 : g 71 = 4 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g72 : g 72 = 92 := g_comp (by decide) (by decide +kernel) c73

lemma g73 : g 73 = 2 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g74 : g 74 = 95 := g_comp (by decide) (by decide +kernel) c75

lemma g75 : g 75 = 96 := g_comp (by decide) (by decide +kernel) c76

lemma g76 : g 76 = 97 := g_comp (by decide) (by decide +kernel) c77

lemma g77 : g 77 = 98 := g_comp (by decide) (by decide +kernel) c78

lemma g78 : g 78 = 99 := g_comp (by decide) (by decide +kernel) c79

lemma g79 : g 79 = 6 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g80 : g 80 = 102 := g_comp (by decide) (by decide +kernel) c81

lemma g81 : g 81 = 103 := g_comp (by decide) (by decide +kernel) c82

lemma g82 : g 82 = 104 := g_comp (by decide) (by decide +kernel) c83

lemma g83 : g 83 = 4 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g84 : g 84 = 107 := g_comp (by decide) (by decide +kernel) c85

lemma g85 : g 85 = 108 := g_comp (by decide) (by decide +kernel) c86

lemma g86 : g 86 = 109 := g_comp (by decide) (by decide +kernel) c87

lemma g87 : g 87 = 110 := g_comp (by decide) (by decide +kernel) c88

lemma g88 : g 88 = 111 := g_comp (by decide) (by decide +kernel) c89

lemma g89 : g 89 = 6 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g90 : g 90 = 114 := g_comp (by decide) (by decide +kernel) c91

lemma g91 : g 91 = 115 := g_comp (by decide) (by decide +kernel) c92

lemma g92 : g 92 = 116 := g_comp (by decide) (by decide +kernel) c93

lemma g93 : g 93 = 117 := g_comp (by decide) (by decide +kernel) c94

lemma g94 : g 94 = 118 := g_comp (by decide) (by decide +kernel) c95

lemma g95 : g 95 = 119 := g_comp (by decide) (by decide +kernel) c96

lemma g96 : g 96 = 120 := g_comp (by decide) (by decide +kernel) c97

lemma g97 : g 97 = 8 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g98 : g 98 = 123 := g_comp (by decide) (by decide +kernel) c99

lemma g99 : g 99 = 124 := g_comp (by decide) (by decide +kernel) c100

lemma g100 : g 100 = 125 := g_comp (by decide) (by decide +kernel) c101

lemma g102 : g 102 = 128 := g_comp (by decide) (by decide +kernel) c103

lemma g103 : g 103 = 2 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g104 : g 104 = 131 := g_comp (by decide) (by decide +kernel) c105

lemma g107 : g 107 = 4 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g108 : g 108 = 136 := g_comp (by decide) (by decide +kernel) c109

lemma g109 : g 109 = 2 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g110 : g 110 = 139 := g_comp (by decide) (by decide +kernel) c111

lemma g111 : g 111 = 140 := g_comp (by decide) (by decide +kernel) c112

lemma g114 : g 114 = 144 := g_comp (by decide) (by decide +kernel) c115

lemma g115 : g 115 = 145 := g_comp (by decide) (by decide +kernel) c116

lemma g116 : g 116 = 146 := g_comp (by decide) (by decide +kernel) c117

lemma g117 : g 117 = 147 := g_comp (by decide) (by decide +kernel) c118

lemma g118 : g 118 = 148 := g_comp (by decide) (by decide +kernel) c119

lemma g119 : g 119 = 149 := g_comp (by decide) (by decide +kernel) c120

lemma g120 : g 120 = 150 := g_comp (by decide) (by decide +kernel) c121

lemma g123 : g 123 = 153 := g_comp (by decide) (by decide +kernel) c124

lemma g124 : g 124 = 154 := g_comp (by decide) (by decide +kernel) c125

lemma g125 : g 125 = 155 := g_comp (by decide) (by decide +kernel) c126

lemma g128 : g 128 = 159 := g_comp (by decide) (by decide +kernel) c129

lemma g131 : g 131 = 4 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g136 : g 136 = 168 := g_comp (by decide) (by decide +kernel) c137

lemma g139 : g 139 = 2 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g140 : g 140 = 174 := g_comp (by decide) (by decide +kernel) c141

lemma g144 : g 144 = 178 := g_comp (by decide) (by decide +kernel) c145

lemma g145 : g 145 = 179 := g_comp (by decide) (by decide +kernel) c146

lemma g146 : g 146 = 180 := g_comp (by decide) (by decide +kernel) c147

lemma g147 : g 147 = 181 := g_comp (by decide) (by decide +kernel) c148

lemma g148 : g 148 = 182 := g_comp (by decide) (by decide +kernel) c149

lemma g149 : g 149 = 10 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g150 : g 150 = 185 := g_comp (by decide) (by decide +kernel) c151

lemma g153 : g 153 = 189 := g_comp (by decide) (by decide +kernel) c154

lemma g154 : g 154 = 190 := g_comp (by decide) (by decide +kernel) c155

lemma g155 : g 155 = 191 := g_comp (by decide) (by decide +kernel) c156

lemma g159 : g 159 = 196 := g_comp (by decide) (by decide +kernel) c160

lemma g168 : g 168 = 207 := g_comp (by decide) (by decide +kernel) c169

lemma g174 : g 174 = 214 := g_comp (by decide) (by decide +kernel) c175

lemma g178 : g 178 = 218 := g_comp (by decide) (by decide +kernel) c179

lemma g179 : g 179 = 6 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g180 : g 180 = 221 := g_comp (by decide) (by decide +kernel) c181

lemma g181 : g 181 = 2 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g182 : g 182 = 224 := g_comp (by decide) (by decide +kernel) c183

lemma g185 : g 185 = 227 := g_comp (by decide) (by decide +kernel) c186

lemma g189 : g 189 = 231 := g_comp (by decide) (by decide +kernel) c190

lemma g190 : g 190 = 232 := g_comp (by decide) (by decide +kernel) c191

lemma g191 : g 191 = 10 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g196 : g 196 = 240 := g_comp (by decide) (by decide +kernel) c197

lemma g207 : g 207 = 253 := g_comp (by decide) (by decide +kernel) c208

lemma g214 : g 214 = 261 := g_comp (by decide) (by decide +kernel) c215

lemma g218 : g 218 = 265 := g_comp (by decide) (by decide +kernel) c219

lemma g221 : g 221 = 268 := g_comp (by decide) (by decide +kernel) c222

lemma g224 : g 224 = 272 := g_comp (by decide) (by decide +kernel) c225

lemma g227 : g 227 = 4 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g231 : g 231 = 281 := g_comp (by decide) (by decide +kernel) c232

lemma g232 : g 232 = 282 := g_comp (by decide) (by decide +kernel) c233

lemma g240 : g 240 = 292 := g_comp (by decide) (by decide +kernel) c241

lemma g253 : g 253 = 307 := g_comp (by decide) (by decide +kernel) c254

lemma g261 : g 261 = 316 := g_comp (by decide) (by decide +kernel) c262

lemma g265 : g 265 = 321 := g_comp (by decide) (by decide +kernel) c266

lemma g268 : g 268 = 324 := g_comp (by decide) (by decide +kernel) c269

lemma g272 : g 272 = 330 := g_comp (by decide) (by decide +kernel) c273

lemma g281 : g 281 = 4 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g282 : g 282 = 342 := g_comp (by decide) (by decide +kernel) c283

lemma g292 : g 292 = 353 := g_comp (by decide) (by decide +kernel) c293

lemma g307 : g 307 = 14 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g316 : g 316 = 381 := g_comp (by decide) (by decide +kernel) c317

lemma g321 : g 321 = 387 := g_comp (by decide) (by decide +kernel) c322

lemma g324 : g 324 = 390 := g_comp (by decide) (by decide +kernel) c325

lemma g330 : g 330 = 396 := g_comp (by decide) (by decide +kernel) c331

lemma g342 : g 342 = 410 := g_comp (by decide) (by decide +kernel) c343

lemma g353 : g 353 = 4 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g381 : g 381 = 456 := g_comp (by decide) (by decide +kernel) c382

lemma g387 : g 387 = 463 := g_comp (by decide) (by decide +kernel) c388

lemma g390 : g 390 = 467 := g_comp (by decide) (by decide +kernel) c391

lemma g396 : g 396 = 473 := g_comp (by decide) (by decide +kernel) c397

lemma g410 : g 410 = 490 := g_comp (by decide) (by decide +kernel) c411

lemma g456 : g 456 = 543 := g_comp (by decide) (by decide +kernel) c457

lemma g463 : g 463 = 2 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g467 : g 467 = 4 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g473 : g 473 = 564 := g_comp (by decide) (by decide +kernel) c474

lemma g490 : g 490 = 583 := g_comp (by decide) (by decide +kernel) c491

lemma g543 : g 543 = 643 := g_comp (by decide) (by decide +kernel) c544

lemma g564 : g 564 = 667 := g_comp (by decide) (by decide +kernel) c565

lemma g583 : g 583 = 689 := g_comp (by decide) (by decide +kernel) c584

lemma g643 : g 643 = 2 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g667 : g 667 = 788 := g_comp (by decide) (by decide +kernel) c668

lemma g689 : g 689 = 813 := g_comp (by decide) (by decide +kernel) c690

lemma g788 : g 788 = 926 := g_comp (by decide) (by decide +kernel) c789

lemma g813 : g 813 = 954 := g_comp (by decide) (by decide +kernel) c814

lemma g926 : g 926 = 1083 := g_comp (by decide) (by decide +kernel) c927

lemma g954 : g 954 = 1116 := g_comp (by decide) (by decide +kernel) c955

lemma g1083 : g 1083 = 1263 := g_comp (by decide) (by decide +kernel) c1084

lemma g1116 : g 1116 = 1302 := g_comp (by decide) (by decide +kernel) c1117

lemma g1263 : g 1263 = 1468 := g_comp (by decide) (by decide +kernel) c1264

lemma g1302 : g 1302 = 1514 := g_comp (by decide) (by decide +kernel) c1303

lemma g1468 : g 1468 = 1700 := g_comp (by decide) (by decide +kernel) c1469

lemma g1514 : g 1514 = 1754 := g_comp (by decide) (by decide +kernel) c1515

lemma g1700 : g 1700 = 1966 := g_comp (by decide) (by decide +kernel) c1701

lemma g1754 : g 1754 = 2027 := g_comp (by decide) (by decide +kernel) c1755

lemma g1966 : g 1966 = 2263 := g_comp (by decide) (by decide +kernel) c1967

lemma g2027 : g 2027 = 10 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma g2263 : g 2263 = 2598 := g_comp (by decide) (by decide +kernel) c2264

lemma g2598 : g 2598 = 2976 := g_comp (by decide) (by decide +kernel) c2599

lemma g2976 : g 2976 = 3405 := g_comp (by decide) (by decide +kernel) c2977

lemma g3405 : g 3405 = 3883 := g_comp (by decide) (by decide +kernel) c3406

lemma g3883 : g 3883 = 4421 := g_comp (by decide) (by decide +kernel) c3884

lemma g4421 : g 4421 = 12 := (g_prime (by decide) (by decide +kernel)).trans (by decide +kernel)

lemma r13 : R 13 := step g13 R2

lemma r5 : R 5 := step g5 R2

lemma r7 : R 7 := step g7 R2

lemma r19 : R 19 := step g19 R2

lemma r31 : R 31 := step g31 R2

lemma r43 : R 43 := step g43 R2

lemma r103 : R 103 := step g103 R2

lemma r73 : R 73 := step g73 R2

lemma r61 : R 61 := step g61 R2

lemma r139 : R 139 := step g139 R2

lemma r643 : R 643 := step g643 R2

lemma r109 : R 109 := step g109 R2

lemma r463 : R 463 := step g463 R2

lemma r181 : R 181 := step g181 R2

lemma r9 : R 9 := step g9 r13

lemma r32 : R 32 := step g32 r43

lemma r81 : R 81 := step g81 r103

lemma r57 : R 57 := step g57 r73

lemma r110 : R 110 := step g110 r139

lemma r543 : R 543 := step g543 r643

lemma r86 : R 86 := step g86 r109

lemma r387 : R 387 := step g387 r463

lemma r147 : R 147 := step g147 r181

lemma r6 : R 6 := step g6 r9

lemma r63 : R 63 := step g63 r81

lemma r87 : R 87 := step g87 r110

lemma r456 : R 456 := step g456 r543

lemma r321 : R 321 := step g321 r387

lemma r117 : R 117 := step g117 r147

lemma r4 : R 4 := step g4 r6

lemma r37 : R 37 := step g37 r6

lemma r29 : R 29 := step g29 r6

lemma r67 : R 67 := step g67 r6

lemma r59 : R 59 := step g59 r6

lemma r48 : R 48 := step g48 r63

lemma r53 : R 53 := step g53 r6

lemma r89 : R 89 := step g89 r6

lemma r68 : R 68 := step g68 r87

lemma r381 : R 381 := step g381 r456

lemma r79 : R 79 := step g79 r6

lemma r265 : R 265 := step g265 r321

lemma r179 : R 179 := step g179 r6

lemma r93 : R 93 := step g93 r117

lemma r17 : R 17 := step g17 r4

lemma r28 : R 28 := step g28 r37

lemma r11 : R 11 := step g11 r4

lemma r21 : R 21 := step g21 r29

lemma r52 : R 52 := step g52 r67

lemma r45 : R 45 := step g45 r59

lemma r23 : R 23 := step g23 r4

lemma r281 : R 281 := step g281 r4

lemma r47 : R 47 := step g47 r4

lemma r83 : R 83 := step g83 r4

lemma r107 : R 107 := step g107 r4

lemma r41 : R 41 := step g41 r4

lemma r71 : R 71 := step g71 r4

lemma r131 : R 131 := step g131 r4

lemma r70 : R 70 := step g70 r89

lemma r467 : R 467 := step g467 r4

lemma r353 : R 353 := step g353 r4

lemma r316 : R 316 := step g316 r381

lemma r227 : R 227 := step g227 r4

lemma r218 : R 218 := step g218 r265

lemma r145 : R 145 := step g145 r179

lemma r12 : R 12 := step g12 r17

lemma r20 : R 20 := step g20 r28

lemma r15 : R 15 := step g15 r21

lemma r40 : R 40 := step g40 r52

lemma r34 : R 34 := step g34 r45

lemma r231 : R 231 := step g231 r281

lemma r36 : R 36 := step g36 r47

lemma r65 : R 65 := step g65 r83

lemma r84 : R 84 := step g84 r107

lemma r55 : R 55 := step g55 r71

lemma r104 : R 104 := step g104 r131

lemma r54 : R 54 := step g54 r70

lemma r390 : R 390 := step g390 r467

lemma r292 : R 292 := step g292 r353

lemma r261 : R 261 := step g261 r316

lemma r185 : R 185 := step g185 r227

lemma r178 : R 178 := step g178 r218

lemma r115 : R 115 := step g115 r145

lemma r8 : R 8 := step g8 r12

lemma r14 : R 14 := step g14 r20

lemma r30 : R 30 := step g30 r40

lemma r25 : R 25 := step g25 r34

lemma r189 : R 189 := step g189 r231

lemma r27 : R 27 := step g27 r36

lemma r50 : R 50 := step g50 r65

lemma r66 : R 66 := step g66 r84

lemma r42 : R 42 := step g42 r55

lemma r82 : R 82 := step g82 r104

lemma r324 : R 324 := step g324 r390

lemma r240 : R 240 := step g240 r292

lemma r214 : R 214 := step g214 r261

lemma r150 : R 150 := step g150 r185

lemma r144 : R 144 := step g144 r178

lemma r91 : R 91 := step g91 r115

lemma r4421 : R 4421 := step g4421 r12

lemma r10 : R 10 := step g10 r14

lemma r22 : R 22 := step g22 r30

lemma r18 : R 18 := step g18 r25

lemma r153 : R 153 := step g153 r189

lemma r38 : R 38 := step g38 r50

lemma r51 : R 51 := step g51 r66

lemma r64 : R 64 := step g64 r82

lemma r268 : R 268 := step g268 r324

lemma r196 : R 196 := step g196 r240

lemma r174 : R 174 := step g174 r214

lemma r120 : R 120 := step g120 r150

lemma r97 : R 97 := step g97 r8

lemma r307 : R 307 := step g307 r14

lemma r114 : R 114 := step g114 r144

lemma r3883 : R 3883 := step g3883 r4421

lemma r16 : R 16 := step g16 r22

lemma r149 : R 149 := step g149 r10

lemma r123 : R 123 := step g123 r153

lemma r39 : R 39 := step g39 r51

lemma r49 : R 49 := step g49 r64

lemma r221 : R 221 := step g221 r268

lemma r159 : R 159 := step g159 r196

lemma r140 : R 140 := step g140 r174

lemma r96 : R 96 := step g96 r120

lemma r76 : R 76 := step g76 r97

lemma r2027 : R 2027 := step g2027 r10

lemma r253 : R 253 := step g253 r307

lemma r90 : R 90 := step g90 r114

lemma r3405 : R 3405 := step g3405 r3883

lemma r191 : R 191 := step g191 r10

lemma r119 : R 119 := step g119 r149

lemma r98 : R 98 := step g98 r123

lemma r180 : R 180 := step g180 r221

lemma r128 : R 128 := step g128 r159

lemma r111 : R 111 := step g111 r140

lemma r75 : R 75 := step g75 r96

lemma r1754 : R 1754 := step g1754 r2027

lemma r207 : R 207 := step g207 r253

lemma r2976 : R 2976 := step g2976 r3405

lemma r155 : R 155 := step g155 r191

lemma r95 : R 95 := step g95 r119

lemma r77 : R 77 := step g77 r98

lemma r146 : R 146 := step g146 r180

lemma r102 : R 102 := step g102 r128

lemma r88 : R 88 := step g88 r111

lemma r1514 : R 1514 := step g1514 r1754

lemma r168 : R 168 := step g168 r207

lemma r2598 : R 2598 := step g2598 r2976

lemma r125 : R 125 := step g125 r155

lemma r74 : R 74 := step g74 r95

lemma r60 : R 60 := step g60 r77

lemma r116 : R 116 := step g116 r146

lemma r80 : R 80 := step g80 r102

lemma r69 : R 69 := step g69 r88

lemma r1302 : R 1302 := step g1302 r1514

lemma r136 : R 136 := step g136 r168

lemma r2263 : R 2263 := step g2263 r2598

lemma r100 : R 100 := step g100 r125

lemma r58 : R 58 := step g58 r74

lemma r46 : R 46 := step g46 r60

lemma r92 : R 92 := step g92 r116

lemma r62 : R 62 := step g62 r80

lemma r1116 : R 1116 := step g1116 r1302

lemma r108 : R 108 := step g108 r136

lemma r1966 : R 1966 := step g1966 r2263

lemma r44 : R 44 := step g44 r58

lemma r35 : R 35 := step g35 r46

lemma r72 : R 72 := step g72 r92

lemma r954 : R 954 := step g954 r1116

lemma r85 : R 85 := step g85 r108

lemma r1700 : R 1700 := step g1700 r1966

lemma r33 : R 33 := step g33 r44

lemma r26 : R 26 := step g26 r35

lemma r56 : R 56 := step g56 r72

lemma r813 : R 813 := step g813 r954

lemma r1468 : R 1468 := step g1468 r1700

lemma r24 : R 24 := step g24 r33

lemma r689 : R 689 := step g689 r813

lemma r1263 : R 1263 := step g1263 r1468

lemma r583 : R 583 := step g583 r689

lemma r1083 : R 1083 := step g1083 r1263

lemma r490 : R 490 := step g490 r583

lemma r926 : R 926 := step g926 r1083

lemma r410 : R 410 := step g410 r490

lemma r788 : R 788 := step g788 r926

lemma r342 : R 342 := step g342 r410

lemma r667 : R 667 := step g667 r788

lemma r282 : R 282 := step g282 r342

lemma r564 : R 564 := step g564 r667

lemma r232 : R 232 := step g232 r282

lemma r473 : R 473 := step g473 r564

lemma r190 : R 190 := step g190 r232

lemma r396 : R 396 := step g396 r473

lemma r154 : R 154 := step g154 r190

lemma r330 : R 330 := step g330 r396

lemma r124 : R 124 := step g124 r154

lemma r272 : R 272 := step g272 r330

lemma r99 : R 99 := step g99 r124

lemma r224 : R 224 := step g224 r272

lemma r78 : R 78 := step g78 r99

lemma r182 : R 182 := step g182 r224

lemma r148 : R 148 := step g148 r182

lemma r118 : R 118 := step g118 r148

lemma r94 : R 94 := step g94 r118

end A368

theorem OMA.solution : OMA.R_oeis_a368690_R1.H1 := by
  intro n hn h4
  interval_cases n
  · exact A368.r4
  · exact A368.r5
  · exact A368.r6
  · exact A368.r7
  · exact A368.r8
  · exact A368.r9
  · exact A368.r10
  · exact A368.r11
  · exact A368.r12
  · exact A368.r13
  · exact A368.r14
  · exact A368.r15
  · exact A368.r16
  · exact A368.r17
  · exact A368.r18
  · exact A368.r19
  · exact A368.r20
  · exact A368.r21
  · exact A368.r22
  · exact A368.r23
  · exact A368.r24
  · exact A368.r25
  · exact A368.r26
  · exact A368.r27
  · exact A368.r28
  · exact A368.r29
  · exact A368.r30
  · exact A368.r31
  · exact A368.r32
  · exact A368.r33
  · exact A368.r34
  · exact A368.r35
  · exact A368.r36
  · exact A368.r37
  · exact A368.r38
  · exact A368.r39
  · exact A368.r40
  · exact A368.r41
  · exact A368.r42
  · exact A368.r43
  · exact A368.r44
  · exact A368.r45
  · exact A368.r46
  · exact A368.r47
  · exact A368.r48
  · exact A368.r49
  · exact A368.r50
  · exact A368.r51
  · exact A368.r52
  · exact A368.r53
  · exact A368.r54
  · exact A368.r55
  · exact A368.r56
  · exact A368.r57
  · exact A368.r58
  · exact A368.r59
  · exact A368.r60
  · exact A368.r61
  · exact A368.r62
  · exact A368.r63
  · exact A368.r64
  · exact A368.r65
  · exact A368.r66
  · exact A368.r67
  · exact A368.r68
  · exact A368.r69
  · exact A368.r70
  · exact A368.r71
  · exact A368.r72
  · exact A368.r73
  · exact A368.r74
  · exact A368.r75
  · exact A368.r76
  · exact A368.r77
  · exact A368.r78
  · exact A368.r79
  · exact A368.r80
  · exact A368.r81
  · exact A368.r82
  · exact A368.r83
  · exact A368.r84
  · exact A368.r85
  · exact A368.r86
  · exact A368.r87
  · exact A368.r88
  · exact A368.r89
  · exact A368.r90
  · exact A368.r91
  · exact A368.r92
  · exact A368.r93
  · exact A368.r94
  · exact A368.r95
  · exact A368.r96
  · exact A368.r97
  · exact A368.r98
  · exact A368.r99
  · exact A368.r100
