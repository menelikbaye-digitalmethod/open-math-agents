import OMAReductions.R_oeis_a155904_R1
import Mathlib

/-!
# oeis-a155904.R1.H1: the finite range m ≤ 500

Every odd m with 15 ≤ m ≤ 500 is p + 2^x + 5*2^y with p an odd prime and x, y ≥ 1.
A Boolean search over x, y ≤ 9 with a trial-division primality test, run by the kernel.
-/

namespace A155904H1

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

/-- Try exponents x = i + 1, y = j + 1 with i, j < 9. -/
def chk (m : ℕ) : Bool :=
  (List.range 9).any fun i => (List.range 9).any fun j =>
    decide (2 ^ (i+1) + 5 * 2 ^ (j+1) ≤ m) && (m - 2 ^ (i+1) - 5 * 2 ^ (j+1) != 2) &&
      ptest (m - 2 ^ (i+1) - 5 * 2 ^ (j+1))

lemma chk_sound (m : ℕ) (h : chk m = true) :
    ∃ p x y : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ x ∧ 1 ≤ y ∧ m = p + 2 ^ x + 5 * 2 ^ y := by
  simp only [chk, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  obtain ⟨i, -, j, -, ⟨⟨hle, h2⟩, hp⟩⟩ := h
  refine ⟨m - 2 ^ (i+1) - 5 * 2 ^ (j+1), i+1, j+1, (ptest_iff _).mp hp, h2, by omega, by omega, ?_⟩
  omega

def allok : Bool := (List.range 501).all fun m => decide (m < 15) || m % 2 == 0 || chk m

set_option maxRecDepth 100000 in
lemma allok_true : allok = true := by decide +kernel

end A155904H1

theorem OMA.solution : OMA.R_oeis_a155904_R1.H1 := by
  intro m hm h15 hodd
  have h := A155904H1.allok_true
  simp only [A155904H1.allok, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  rcases h m (by omega) with (h1 | h1) | h1
  · omega
  · exact absurd hodd (Nat.not_odd_iff_even.mpr (Nat.even_iff.mpr h1))
  · exact A155904H1.chk_sound m h1
