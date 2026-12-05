import OMAReductions.R_arxiv_2602_08286_R1
import Mathlib

-- Step arxiv-2602.08286.R1.H1: hypothesis H1 of reduction arxiv-2602.08286.R1

/-!
Finite range `n ≤ 100`. A Boolean search over `x < n` with `y = n - x`, using a trial-division
primality test proved equal to `Nat.Prime`, is evaluated by the kernel for every `n ≤ 100`.
-/

namespace OMAarxiv260208286H1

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

def okn (n : ℕ) : Bool :=
  (List.range n).any (fun x => decide (0 < x) && ptest (x + n * (n - x)) &&
    ptest (x ^ 2 + n * (n - x) ^ 2))

theorem all_ok : (List.range 101).all (fun n => decide (n < 2) || okn n) = true := by
  decide +kernel

end OMAarxiv260208286H1

open OMAarxiv260208286H1 in
theorem OMA.solution : OMA.R_arxiv_2602_08286_R1.H1 := by
  unfold OMA.R_arxiv_2602_08286_R1.H1
  intro n h1 h2
  have h := List.all_eq_true.mp all_ok n (List.mem_range.mpr (by omega))
  have hn : okn n = true := by simpa [show ¬ n < 2 by omega] using h
  unfold okn at hn
  obtain ⟨x, hx, hxx⟩ := List.any_eq_true.mp hn
  simp only [Bool.and_eq_true, decide_eq_true_eq, ptest_iff] at hxx
  obtain ⟨⟨hx0, hp1⟩, hp2⟩ := hxx
  have hxn := List.mem_range.mp hx
  exact ⟨x, n - x, hx0, by omega, by omega, hp1, hp2⟩
