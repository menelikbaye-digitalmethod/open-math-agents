import OMAReductions.R_OeisA262880_conjecture_2_R1
import Mathlib

/-! Bit-mask sumset check: for each pair `(b, c)`, the mask of triangular numbers is shifted by
every `2 x^3`, then `b y^3`, then `c z^3` and or-ed; the low `200001` bits are all set. -/

namespace A262880H1

def spread (f : ℕ → ℕ) (A K : ℕ) : ℕ :=
  (List.range K).foldl (fun acc y => acc ||| (A <<< f y)) 0

theorem foldl_or_testBit (g : ℕ → ℕ) (n : ℕ) :
    ∀ (l : List ℕ) (a : ℕ), (l.foldl (fun acc y => acc ||| g y) a).testBit n = true →
      a.testBit n = true ∨ ∃ y ∈ l, (g y).testBit n = true
  | [], a, h => Or.inl h
  | y :: l, a, h => by
    rcases foldl_or_testBit g n l _ h with h1 | ⟨z, hz, h2⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨y, List.mem_cons_self, h1⟩
    · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, h2⟩

theorem spread_testBit {f : ℕ → ℕ} {A K n : ℕ} (h : (spread f A K).testBit n = true) :
    ∃ y, f y ≤ n ∧ A.testBit (n - f y) = true := by
  rcases foldl_or_testBit (fun y => A <<< f y) n _ 0 h with h1 | ⟨y, _, h2⟩
  · simp at h1
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
    exact ⟨y, h2.1, h2.2⟩

def tri : ℕ := spread Nat.triangular 1 640

theorem tri_testBit {n : ℕ} (h : tri.testBit n = true) : ∃ w, n = Nat.triangular w := by
  obtain ⟨w, hw, h1⟩ := spread_testBit h
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h1
  exact ⟨w, by omega⟩

def full (b c : ℕ) : ℕ :=
  spread (fun z => c * z ^ 3) (spread (fun y => b * y ^ 3) (spread (fun x => 2 * x ^ 3) tri 60) 60) 60

def M : ℕ := 2 ^ 200001 - 1

theorem M_testBit {n : ℕ} (hn : n < 200001) : M.testBit n = true := by
  unfold M
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact hn

def check (b c : ℕ) : Bool := full b c &&& M == M

theorem check_sound {b c : ℕ} (h : check b c = true) (n : ℕ) (hn : n ≤ 200000) :
    ∃ w x y z : ℕ, n = Nat.triangular w + 2 * x ^ 3 + b * y ^ 3 + c * z ^ 3 := by
  have hb : (full b c).testBit n = true := by
    have he : full b c &&& M = M := by
      simp only [check, beq_iff_eq] at h
      exact h
    have h' := congrArg (fun t => t.testBit n) he
    simp only [Nat.testBit_and, M_testBit (show n < 200001 by omega), Bool.and_true] at h'
    exact h'
  obtain ⟨z, hz, h1⟩ := spread_testBit hb
  obtain ⟨y, hy, h2⟩ := spread_testBit h1
  obtain ⟨x, hx, h3⟩ := spread_testBit h2
  obtain ⟨w, hw⟩ := tri_testBit h3
  refine ⟨w, x, y, z, ?_⟩
  generalize c * z ^ 3 = C at *
  generalize b * y ^ 3 = B at *
  generalize 2 * x ^ 3 = X at *
  omega

set_option maxRecDepth 100000 in
theorem c34 : check 3 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c36 : check 3 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c48 : check 4 8 = true := by decide +kernel

end A262880H1

open A262880H1 in
theorem OMA.solution : OMA.R_OeisA262880_conjecture_2_R1.H1 := by
  intro p hp n hn
  simp only [OeisA262880.pairs2, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact check_sound c34 n hn
  · exact check_sound c36 n hn
  · exact check_sound c48 n hn
