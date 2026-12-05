import OMAReductions.R_OeisA237720_conjecture_3_R1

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

def OMA.g (n : ℕ) : Bool := E (fun x => 1 < x && f (x) (x) 2 && E (fun j => x * x ≤ n + (x * x - n + j) && (x * x - n + j) < n && n + (x * x - n + j) < (x + 1) * (x + 1) && 1 < (x * x - n + j) && f ((x * x - n + j)) ((x * x - n + j)) 2) (2 * x + 2)) 50

theorem OMA.hg {n} (h : g n) : ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n + p)).Prime := by
  obtain ⟨x, h⟩ := hE h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨j, e⟩ := hE h.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  exact ⟨_, hp ⟨e.1.2, e.2⟩, e.1.1.1.2, Nat.eq_sqrt.2 ⟨e.1.1.1.1, e.1.1.2⟩ ▸ hp h.1⟩

theorem OMA.hB {a b} (h : A (fun n => n < a || g n) b) (n) (u : a ≤ n) (v : n < b) : g n := by
  have := hA h n v
  simpa [Nat.not_lt.2 u] using this

set_option maxRecDepth 100000 in
theorem OMA.c0 : A (fun n => n < 3 || g n) 253 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.c1 : A (fun n => n < 253 || g n) 503 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.c2 : A (fun n => n < 503 || g n) 753 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.c3 : A (fun n => n < 753 || g n) 1003 = true := by decide +kernel

open OMA in
theorem OMA.solution : OMA.R_OeisA237720_conjecture_3_R1.H1 := by
  intro n a b
  have H : g n := by
    rcases lt_or_ge n 253 with u | u
    · exact hB c0 n (by omega) (by omega)
    rcases lt_or_ge n 503 with u | u
    · exact hB c1 n (by omega) (by omega)
    rcases lt_or_ge n 753 with u | u
    · exact hB c2 n (by omega) (by omega)
    exact hB c3 n (by omega) (by omega)
  exact hg H
