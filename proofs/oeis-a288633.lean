import OMAStatements.S_oeis_a288633

namespace FS2A288633

open OMA.S_oeis_a288633

inductive Tok
  | P
  | Q
  | R

/-- Blocks to letters: P is 100, Q is 10, R is 1. -/
def flat : List Tok → List Bool
  | [] => []
  | Tok.P :: ts => true :: false :: false :: flat ts
  | Tok.Q :: ts => true :: false :: flat ts
  | Tok.R :: ts => true :: flat ts

/-- The mapping on blocks: P -> P R Q, Q -> P, R -> Q. -/
def mu : List Tok → List Tok
  | [] => []
  | Tok.P :: ts => Tok.P :: Tok.R :: Tok.Q :: mu ts
  | Tok.Q :: ts => Tok.P :: mu ts
  | Tok.R :: ts => Tok.Q :: mu ts

def cP : List Tok → ℕ
  | [] => 0
  | Tok.P :: ts => cP ts + 1
  | Tok.Q :: ts => cP ts
  | Tok.R :: ts => cP ts

def cQ : List Tok → ℕ
  | [] => 0
  | Tok.P :: ts => cQ ts
  | Tok.Q :: ts => cQ ts + 1
  | Tok.R :: ts => cQ ts

def cR : List Tok → ℕ
  | [] => 0
  | Tok.P :: ts => cR ts
  | Tok.Q :: ts => cR ts
  | Tok.R :: ts => cR ts + 1

theorem step_00 (r : List Bool) :
    step (false :: false :: r) = false :: true :: true :: false :: step r := rfl

theorem step_1 (r : List Bool) : step (true :: r) = true :: false :: step r := rfl

theorem stepz (ts : List Tok) : step (false :: flat ts) = false :: step (flat ts) := by
  cases ts with
  | nil => rfl
  | cons t _ => cases t <;> rfl

theorem key (ts : List Tok) : step (flat ts) = flat (mu ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | P =>
      show step (true :: false :: false :: flat ts) =
        true :: false :: false :: true :: true :: false :: flat (mu ts)
      rw [step_1, step_00, ih]
    | Q =>
      show step (true :: false :: flat ts) = true :: false :: false :: flat (mu ts)
      rw [step_1, stepz, ih]
    | R =>
      show step (true :: flat ts) = true :: false :: flat (mu ts)
      rw [step_1, ih]

theorem w_flat : ∀ n : ℕ, ∃ ts : List Tok, w (n + 1) = false :: flat ts
  | 0 => ⟨[Tok.R, Tok.Q], rfl⟩
  | n + 1 => by
    obtain ⟨ts, h⟩ := w_flat n
    refine ⟨mu ts, ?_⟩
    show step (w (n + 1)) = false :: flat (mu ts)
    rw [h, stepz, key]

theorem len_flat (ts : List Tok) : (flat ts).length = 3 * cP ts + 2 * cQ ts + cR ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp only [flat, cP, cQ, cR, List.length_cons, ih] <;> omega

theorem cP_mu (ts : List Tok) : cP (mu ts) = cP ts + cQ ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp only [mu, cP, cQ, cR, ih] <;> omega

theorem cQ_mu (ts : List Tok) : cQ (mu ts) = cP ts + cR ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp only [mu, cP, cQ, cR, ih] <;> omega

theorem cR_mu (ts : List Tok) : cR (mu ts) = cP ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp only [mu, cP, cQ, cR, ih] <;> omega

theorem len_rec : ∀ n : ℕ, ((w (n + 4)).length : ℤ) =
    2 * ((w (n + 3)).length : ℤ) - ((w n).length : ℤ)
  | 0 => by decide
  | k + 1 => by
    obtain ⟨ts, h1⟩ := w_flat k
    have h2 : w (k + 1 + 1) = false :: flat (mu ts) := by
      rw [show w (k + 1 + 1) = step (w (k + 1)) from rfl, h1, stepz, key]
    have h3 : w (k + 1 + 2) = false :: flat (mu (mu ts)) := by
      rw [show w (k + 1 + 2) = step (w (k + 1 + 1)) from rfl, h2, stepz, key]
    have h4 : w (k + 1 + 3) = false :: flat (mu (mu (mu ts))) := by
      rw [show w (k + 1 + 3) = step (w (k + 1 + 2)) from rfl, h3, stepz, key]
    have h5 : w (k + 1 + 4) = false :: flat (mu (mu (mu (mu ts)))) := by
      rw [show w (k + 1 + 4) = step (w (k + 1 + 3)) from rfl, h4, stepz, key]
    rw [h5, h4, h1]
    simp only [List.length_cons, len_flat, cP_mu, cQ_mu, cR_mu]
    push_cast
    ring

theorem len_eq : ∀ n : ℕ,
    ((w n).length : ℤ) = A288465 n ∧ ((w (n + 1)).length : ℤ) = A288465 (n + 1) ∧
    ((w (n + 2)).length : ℤ) = A288465 (n + 2) ∧ ((w (n + 3)).length : ℤ) = A288465 (n + 3)
  | 0 => ⟨by decide, by decide, by decide, by decide⟩
  | n + 1 => by
    obtain ⟨h0, h1, h2, h3⟩ := len_eq n
    refine ⟨h1, h2, h3, ?_⟩
    show ((w (n + 4)).length : ℤ) = A288465 (n + 4)
    have hA : A288465 (n + 4) = 2 * A288465 (n + 3) - A288465 n := rfl
    rw [hA, ← h3, ← h0]
    exact len_rec n

end FS2A288633

open OMA.S_oeis_a288633 FS2A288633 in
theorem OMA.solution : type_of% @OMA.S_oeis_a288633.main := by
  intro n
  exact (len_eq n).1
