import OMAReductions.R_oeis_a171751_R1_H2_R1

/-! Each case is settled by a bounded search evaluated in the kernel: witnesses are found by scanning and primality is decided by trial division, so no witness table is stored. The range is cut into chunks to bound kernel memory. -/

def OMA.f (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, d => p < d * d || p % d != 0 && f p k (d + 1)

theorem OMA.hf {p} : ∀ {k d}, f p k d → ∀ m, d ≤ m → m * m ≤ p → ¬m ∣ p
  | 0, _, h => by simp [f] at h
  | k + 1, d, h => fun m a b c => by
    simp only [f, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    rcases h with h | h
    · nlinarith
    · rcases a.eq_or_lt with rfl | a
      · exact h.1 (Nat.mod_eq_zero_of_dvd c)
      · exact hf h.2 m a b c

theorem OMA.hp {p} (h : 1 < p ∧ f p p 2) : p.Prime :=
  Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b => hf h.2 m a (Nat.le_sqrt.1 b)⟩

def OMA.A (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => f k && A f k

theorem OMA.hA {f} : ∀ {k}, A f k → ∀ n < k, f n
  | k + 1, h, n, a => by
    simp only [A, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 a with a | rfl
    exacts [hA h.2 n a, h.1]

def OMA.E (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => E f k || f k

theorem OMA.hE {f} : ∀ {k}, E f k → ∃ n, f n
  | k + 1, h => by
    simp only [E, Bool.or_eq_true] at h
    exact h.elim hE (⟨k, ·⟩)

def OMA.g (n : ℕ) : Bool := E (fun x => 0 < x && x ≤ n && 1 < n * x + 1 && f (n * x + 1) (n * x + 1) 2) 300

theorem OMA.hg {n} (h : g n) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  obtain ⟨x, h⟩ := hE h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨x, h.1.1.1, h.1.1.2, hp ⟨h.1.2, h.2⟩⟩

theorem OMA.hB {a b} (h : A (fun n => n < a || g n) b) (n) (u : a ≤ n) (v : n < b) : g n := by
  have := hA h n v
  simpa [Nat.not_lt.2 u] using this

set_option maxRecDepth 100000 in
theorem OMA.c0 : A (fun n => n < 1001 || g n) 1401 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.c1 : A (fun n => n < 1401 || g n) 1801 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.c2 : A (fun n => n < 1801 || g n) 2201 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.c3 : A (fun n => n < 2201 || g n) 2601 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.c4 : A (fun n => n < 2601 || g n) 3001 = true := by decide +kernel

open OMA in
theorem OMA.solution : OMA.R_oeis_a171751_R1_H2_R1.H1 := by
  intro n _ a b
  have H : g n := by
    rcases lt_or_ge n 1401 with u | u
    · exact hB c0 n (by omega) (by omega)
    rcases lt_or_ge n 1801 with u | u
    · exact hB c1 n (by omega) (by omega)
    rcases lt_or_ge n 2201 with u | u
    · exact hB c2 n (by omega) (by omega)
    rcases lt_or_ge n 2601 with u | u
    · exact hB c3 n (by omega) (by omega)
    exact hB c4 n (by omega) (by omega)
  exact hg H
