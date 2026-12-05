import OMAReductions.R_oeis_a032448_R1
import Mathlib

/-!
# oeis-a032448.R1.H1: the finite range p ≤ 300

For every prime p ≤ 300 some q = j p - 1 with j ≤ p is prime and at most p^2 - 1: a Boolean search
with a trial-division primality test proved equal to Nat.Prime, checked by the kernel.
-/

namespace A032448F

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


def good (p : ℕ) : Bool :=
  (List.range (p + 1)).any fun j => ptest (j * p - 1) && decide (1 ≤ j * p) &&
    decide (j * p - 1 ≤ p ^ 2 - 1)

def allok : Bool := (List.range 301).all fun p => !ptest p || good p

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma allok_true : allok = true := by decide +kernel

end A032448F

theorem OMA.solution : OMA.R_oeis_a032448_R1.H1 := by
  intro p hp hpp
  have h := A032448F.allok_true
  simp only [A032448F.allok, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  rcases h p (by omega) with h | h
  · rw [(A032448F.ptest_iff p).mpr hpp] at h
    exact absurd h (by decide)
  · simp only [A032448F.good, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨j, -, ⟨hq, h1⟩, h2⟩ := h
    refine ⟨j * p - 1, (A032448F.ptest_iff _).mp hq, ?_, h2⟩
    rw [Nat.sub_add_cancel h1]
    exact dvd_mul_left p j
