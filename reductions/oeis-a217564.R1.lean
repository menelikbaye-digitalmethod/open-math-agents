import OMAStatements.S_oeis_a217564
import Mathlib

/-! Reduction oeis-a217564.R1 of A217564, a(n) = pi(prime(n+1)/2) - pi(prime(n)/2): the sequence
is unbounded, and 0 appears infinitely often.

Proved here: the second conjecture (0 appears infinitely often) follows from the classical fact
that the number of primes in (x/2, x] is unbounded (H2, a Chebyshev-type statement). The argument
is a count: if a(n) >= 1 for all n >= N, then telescoping gives pi(prime(N+t)/2) >= t for all t,
so (p/2, p] contains at most N + 1 primes for every prime p beyond the N-th; replacing x by the
largest prime below it contradicts H2.

Left over: H1 is the first conjecture (unboundedness, implied by Dickson's conjecture);
H2 is the unboundedness of pi(x) - pi(x/2), which is a known theorem not yet in Mathlib. -/

namespace OMA.R_oeis_a217564_R1

/-- The sequence is unbounded (first conjecture of the entry). -/
def H1 : Prop := ∀ B : ℕ, ∃ n, 1 ≤ n ∧ B < OMA.S_oeis_a217564.a n

/-- The number of primes in `(x/2, x]` is unbounded. -/
def H2 : Prop := ∀ C : ℕ, ∃ x : ℕ, C < Nat.primeCounting x - Nat.primeCounting (x / 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217564.main := by
  intro h1 h2
  refine ⟨h1, ?_⟩
  by_contra hcon
  push_neg at hcon
  obtain ⟨N, hN⟩ := hcon
  have claim : ∀ t, t ≤ Nat.primeCounting (Nat.nth Nat.Prime (N + t) / 2) := by
    intro t
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have h := hN (N + t + 1) (by omega) (by omega)
      unfold OMA.S_oeis_a217564.a OMA.S_oeis_a217564.prime at h
      have e1 : N + t + 1 + 1 - 1 = N + t + 1 := by omega
      have e2 : N + t + 1 - 1 = N + t := by omega
      rw [e1, e2] at h
      have e3 : N + (t + 1) = N + t + 1 := by omega
      rw [e3]
      omega
  obtain ⟨x, hx⟩ := h2 (N + 1)
  have hc : Nat.count Nat.Prime (x + 1) = Nat.primeCounting x := rfl
  have hp : Nat.nth Nat.Prime (Nat.primeCounting x - 1) < x + 1 :=
    Nat.nth_lt_of_lt_count (by rw [hc]; omega)
  have hmono : Nat.primeCounting (Nat.nth Nat.Prime (Nat.primeCounting x - 1) / 2) ≤
      Nat.primeCounting (x / 2) :=
    Nat.monotone_primeCounting (Nat.div_le_div_right (by omega))
  have hcl := claim (Nat.primeCounting x - 1 - N)
  have e : N + (Nat.primeCounting x - 1 - N) = Nat.primeCounting x - 1 := by omega
  rw [e] at hcl
  omega

end OMA.R_oeis_a217564_R1
