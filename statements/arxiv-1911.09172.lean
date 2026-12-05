import Mathlib

/-!
# Periods of the Hofstadter rotation-number torus map

Hans Koch and Saša Kocić, *Renormalization and universality of the Hofstadter
spectrum*, Section 3, rational-orbit period criterion following equation (3.3).
https://arxiv.org/abs/1911.09172

On the denominator-n grid of the two-torus, the rotation-number map sends
(x, y) to (y, x - y), with coordinates taken modulo n. The point (0, m)
is periodic, and for coprime m and n its periods are exactly those of the
Fibonacci sequence modulo n. In particular the least positive period is
the Pisano period.
-/

namespace OMA.S_arxiv_1911_09172

def rotationMap {n : ℕ} (p : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (p.2, p.1 - p.2)

theorem main : ∀ (m n : ℕ) (hn : 0 < n), (∃ k > 0,
    Function.IsPeriodicPt (@rotationMap n) k (0, (m : ZMod n))) ∧
    (m.Coprime n → ∀ k : ℕ,
      Function.IsPeriodicPt (@rotationMap n) k (0, (m : ZMod n)) ↔
        ∀ j : ℕ, (Nat.fib (j + k) : ZMod n) = (Nat.fib j : ZMod n)) := by
  sorry

end OMA.S_arxiv_1911_09172
