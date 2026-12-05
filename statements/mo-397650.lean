import Mathlib

/-!
# Maximizing worker meetings by attendance profiles

Source: https://mathoverflow.net/questions/397650

Count workers by their exact sets of working days. The daily staffing
constraints are sums of profile counts. Two profiles contribute all pairs
between their classes when they share a day, with self-pairs removed.
Optimizing this formula over nonnegative integer counts gives the exact
finite optimum. Each undirected meeting is counted in both orders.
-/

namespace OMA.S_mo_397650

abbrev Profile (k : ℕ) := Fin k → Bool

def meets {k : ℕ} (p q : Profile k) : ℕ :=
  if ∃ d : Fin k, p d = true ∧ q d = true then 1 else 0

def attendance {n k : ℕ} (schedule : Fin n → Profile k) (d : Fin k) : ℕ :=
  ∑ x, if schedule x d then 1 else 0

def meetingCount {n k : ℕ} (schedule : Fin n → Profile k) : ℕ :=
  ∑ x : Fin n, ∑ y : Fin n, if x = y then 0 else meets (schedule x) (schedule y)

def countAttendance {k : ℕ} (C : Profile k → ℕ) (d : Fin k) : ℕ :=
  ∑ p, if p d then C p else 0

def countMeetings {k : ℕ} (C : Profile k → ℕ) : ℕ :=
  (∑ p, ∑ q, C p * C q * meets p q) - ∑ p, C p * meets p p

theorem main : ∀ (n k m score : ℕ),
    (∃ schedule : Fin n → Profile k,
      (∀ d, attendance schedule d = m) ∧ meetingCount schedule = score) ↔
    (∃ C : Profile k → ℕ, (∑ p, C p) = n ∧
      (∀ d, countAttendance C d = m) ∧ countMeetings C = score) := by
  sorry

end OMA.S_mo_397650
