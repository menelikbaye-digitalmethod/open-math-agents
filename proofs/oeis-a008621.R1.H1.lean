import OMAReductions.R_oeis_a008621_R1
import Mathlib

/-!
# oeis-a008621.R1.H1: the finite range 1 < n ≤ 300

For each n a Boolean search finds primes n(n-1) < p < n^2 and n^2 < p' < n(n+1), with a trial-division
primality test proved equal to Nat.Prime, checked by the kernel.
-/

namespace A008621F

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

def lo (n : ℕ) : Bool := (List.range n).any fun i => decide (0 < i) && ptest (n * (n - 1) + i)

def hi (n : ℕ) : Bool := (List.range n).any fun i => decide (0 < i) && ptest (n ^ 2 + i)

def allok : Bool := (List.range 301).all fun n => decide (n ≤ 1) || (lo n && hi n)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma allok_true : allok = true := by decide +kernel

end A008621F

theorem OMA.solution : OMA.R_oeis_a008621_R1.H1 := by
  intro n hn h1
  have h := List.all_eq_true.mp A008621F.allok_true n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hl, hh⟩
  · omega
  simp only [A008621F.lo, A008621F.hi, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at hl hh
  obtain ⟨i, hi, hi0, hpi⟩ := hl
  obtain ⟨j, hj, hj0, hpj⟩ := hh
  have e1 : n * (n - 1) + n = n ^ 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have e2 : n ^ 2 + n = n * (n + 1) := by ring
  exact ⟨⟨_, (A008621F.ptest_iff _).mp hpi, by omega, by omega⟩,
    ⟨_, (A008621F.ptest_iff _).mp hpj, by omega, by omega⟩⟩
