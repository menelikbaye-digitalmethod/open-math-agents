import OMAStatements.S_oeis_a060973
/-! The sequence steps by 0 or 1 and doubles at even arguments; such functions are determined by
their values below 16, and nesting `n ↦ f (n - g n)` preserves both properties. -/
open OMA.S_oeis_a060973

def S (f : ℕ → ℕ) := ∀ n, f n ≤ f (n + 1) ∧ f (n + 1) ≤ f n + 1

theorem c {f g} (hf : S f) (hg : S g) : S fun n => f (g n) := by
  intro n
  have := hg n
  have := hf (g n)
  grind

theorem m {f} (h : S f) : Monotone f :=
  monotone_nat_of_le_succ fun i => (h i).1

theorem e : ∀ n, 2 ≤ n → a (2 * n) = 2 * a n
  | n + 2, _ => by grind [a]

theorem s : S a
  | 0 | 1 | 2 | 3 => by simp [a]
  | n + 4 => by
    obtain ⟨k, rfl | rfl⟩ := n.even_or_odd' <;> have := s (k + 2) <;> grind [a]

def L (f g : ℕ → ℕ) := S g ∧ (∀ n, 8 ≤ n → g (2 * n) = 2 * g n) ∧ ∀ n, g n ≤ f n

theorem X {f g h} (hg : L f g) (hh : L f h) (hb : ∀ n < 16, g n = h n) (n) : g n = h n := by
  by_cases hn : n < 16
  · exact hb n hn
  obtain ⟨k, rfl | rfl⟩ := n.even_or_odd' <;> have := X hg hh hb k <;>
    have := X hg hh hb (k + 1) <;> grind [L, S]

theorem I {f} (hf : S f) (hd : ∀ n, 4 ≤ n → f (2 * n) = 2 * f n) (hp : f 8 ≤ 4)
    (hb : ∀ n < 16, f (n - f n) = f (n - f (n - f (n - f n)))) (n) :
    f (n - f n) = f (n - f (n - f (n - f n))) := by
  have x {g} (hg : L f g) : L f fun n => f (n - g n) :=
    ⟨c hf fun n => by have := hg.1 n; omega, fun n hn => by
      have : 8 - f 8 ≤ n - f n := m (f := fun i => i - f i) (fun i => by have := hf i; dsimp; omega) hn
      have := hg.2.2 n
      simp only [hg.2.1 n hn, ← Nat.mul_sub, hd _ (by omega : 4 ≤ n - g n)],
    fun n => m hf (n.sub_le _)⟩
  have h := x ⟨hf, fun i hi => hd i (by omega), fun _ => le_rfl⟩
  exact X h (x (x h)) hb n

theorem OMA.solution : type_of% @OMA.S_oeis_a060973.main :=
  ⟨fun n _ => I s (fun i hi => e i (by omega)) (by simp [a]) (by intro i hi; interval_cases i <;> simp [a]) n,
  fun n _ => I (c s s) (fun i hi => by
    rw [e i (by omega), e _ ((by simp [a] : 2 ≤ a 4).trans (m s hi))])
    (by simp [a]) (by intro i hi; interval_cases i <;> simp [a]) n⟩
