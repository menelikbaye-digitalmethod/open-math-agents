import OMAStatements.S_oeis_a288317

open OMA.S_oeis_a288317

inductive Ti where
  | a | b | c | d

def bi : Ti → List Bool
  | .a => [false, false, false, true, false, false]
  | .b => [false, false, false, false, true]
  | .c => [false, true, false, false]
  | .d => [false, false, false, false, false, false, true]

def mo : Ti → List Ti
  | .a => [.a, .b]
  | .b => [.a, .c]
  | .c => [.d]
  | .d => [.a, .c, .c]

def ex (s : List Ti) := s.flatMap mo
def de (s : List Ti) := s.flatMap bi

theorem cm (s : List Ti) (v : List Bool) :
    rewrite (de s ++ v) = de (ex s) ++ rewrite v := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    have h (u : List Bool) : rewrite (bi t ++ u) = de (mo t) ++ rewrite u := by
      cases t <;> rfl
    simpa only [ex, de, List.flatMap_cons, List.flatMap_append, List.append_assoc] using
      (h (de s ++ v)).trans (congrArg (de (mo t) ++ ·) ih)

def ob : ℕ → List Ti
  | 0 => [.a]
  | n+1 => ex (ob n)

theorem ew (n : ℕ) : word (n+2) = de (ob n) ++ [false] := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg rewrite ih).trans (cm _ _)

def sz (s : List Ti) : ℤ := (de s).length

def L : ℕ → List Ti → ℤ
  | 0, s => sz s
  | n+1, s => L n (ex s)

theorem la (k : ℕ) (s t : List Ti) : L k (s ++ t) = L k s + L k t := by
  induction k generalizing s t with
  | zero => simp [L, sz, de, List.flatMap_append]
  | succ k ih => exact (congrArg (L k) (List.flatMap_append (f := mo) (xs := s) (ys := t))).trans (ih _ _)

set_option maxRecDepth 8192 in
theorem rc (s : List Ti) : L 5 s = L 4 s + 3 * L 3 s - 2 * L 2 s - L 1 s := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    have : L 5 [t] = L 4 [t] + 3 * L 3 [t] - 2 * L 2 [t] - L 1 [t] := by cases t <;> decide
    rw [show t :: s = [t] ++ s from rfl]
    simp only [la]
    omega

theorem T5 : ∀ n, sz (ob n) + 1 = reference (n+2)
  | 0 | 1 | 2 | 3 | 4 => by decide
  | n+5 => by
    have : sz (ob (n+5)) = sz (ob (n+4)) + 3 * sz (ob (n+3)) - 2 * sz (ob (n+2)) - sz (ob (n+1)) :=
      rc (ob n)
    have := T5 n
    have := T5 (n+1)
    have := T5 (n+2)
    have := T5 (n+3)
    have := T5 (n+4)
    rw [reference]
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a288317.main := fun
  | 0 | 1 => by decide
  | n+2 => by rw [← T5]; simp [ew, sz]
