import OMAReductions.R_mo_181683_R1

/-! MathOverflow 181683, step R1.H2: the open size inequality in two-sided Pell form.

Write d = r - s. For odd d, d^4 - 1 = 4 w (w + 1) with w = (d^2 - 1) / 2, and w, w + 1 are
coprime. So r^2 ∣ w (w + 1) splits r = a * b with a^2 ∣ w and b^2 ∣ w + 1. The two cofactors
are coprime and their product is a multiple of s, so s = u * v with
d^2 - 1 = 2 a^2 (u A) and d^2 + 1 = 2 b^2 (v B). Reducing a^2 b^2 = (s + d)^2 modulo u and
modulo v gives the cross divisibilities u ∣ a^2 - v B and v ∣ b^2 - u A.

H1 is this structure theorem for every solution with r - s ≠ 1. It needs no size condition:
the two known solutions (10, 3) and (255, 4) have (a, b, u, v, A, B) = (2, 5, 3, 1, 2, 1)
and (15, 17, 4, 1, 35, 109).

H2 is for such a tuple in the cone 2 d ≤ u v, which is 3 s ≥ 2 r. There 18 u A < b^2 and
18 v B ≤ a^2, so both cross divisibilities are between positive numbers: a^2 = u m + v B
and b^2 = v n + u A with naturals m, n. Two things follow.
Size window: u < a^2 and v < b^2, and with 2 a b ≤ 3 u v the ratio a / b is pinned,
12 / u ≤ a / b < 3 u / 2 and 2 / (3 v) < a / b < v / 12. In particular u ≥ 3 and v ≥ 3, so
in the cone s divides neither cofactor (d^2 - 1) / (2 a^2), (d^2 + 1) / (2 b^2), nor twice one.
Second norm equation: b^2 (v B) - a^2 (u A) = 1 for the pair (a, b) passes to the pair
(u, v) as v^2 (n B) - u^2 (m A) = 1, and m n = u v + 2 d + A B.

H3 says that no tuple satisfies all of this. It has no primes, no quotient and no
divisibility: nine naturals, seven polynomial equations, six inequalities. Any tuple as in
H3 gives back the solution (r, s) = (a b, u v), since 4 r^2 s (A B) = d^4 - 1, so H3 loses
nothing.

A search over every odd d ≤ 10^9 (all r with r^2 ∣ (d^4 - 1) / 4 and r ≥ 3 d, 80 pairs)
found no tuple for H3.
-/

namespace OMA.R_mo_181683_R1_H2_R1

/-- Structure of every solution with r - s ≠ 1: r = a b, s = u v, the two Pell-type
equations for d = r - s, and the two cross divisibilities. -/
def H1 : Prop := ∀ r s : ℕ, 1 ≤ s → s < r → Nat.Coprime r s → r - s ≠ 1 →
    (4 * (r : ℤ) ^ 2 * s ∣ ((r : ℤ) - s) ^ 4 - 1) →
    ∃ a b u v A B : ℕ, r = a * b ∧ s = u * v ∧
      (r - s) ^ 2 = 2 * a ^ 2 * (u * A) + 1 ∧ (r - s) ^ 2 + 1 = 2 * b ^ 2 * (v * B) ∧
      ((u : ℤ) ∣ (a : ℤ) ^ 2 - v * B) ∧ ((v : ℤ) ∣ (b : ℤ) ^ 2 - u * A)

/-- In the cone 2 d ≤ u v (that is 3 s ≥ 2 r): the size window for a / b, and the cross
divisibilities as equations with the second norm equation they imply. -/
def H2 : Prop := ∀ a b u v A B d : ℕ, 2 ≤ d →
    d ^ 2 = 2 * a ^ 2 * (u * A) + 1 → d ^ 2 + 1 = 2 * b ^ 2 * (v * B) →
    a * b = u * v + d → 2 * d ≤ u * v →
    ((u : ℤ) ∣ (a : ℤ) ^ 2 - v * B) → ((v : ℤ) ∣ (b : ℤ) ^ 2 - u * A) →
    (12 * b ≤ u * a ∧ 2 * a < 3 * (u * b) ∧ 12 * a < v * b ∧ 2 * b < 3 * (v * a)) ∧
    ∃ m n : ℕ, a ^ 2 = u * m + v * B ∧ b ^ 2 = v * n + u * A ∧
      v ^ 2 * (n * B) = u ^ 2 * (m * A) + 1 ∧ m * n = u * v + 2 * d + A * B

/-- No tuple in the cone satisfies the two Pell-type equations, the two cross equations,
the second norm equation and the size window. -/
def H3 : Prop := ∀ a b u v A B d m n : ℕ, 2 ≤ d →
    d ^ 2 = 2 * a ^ 2 * (u * A) + 1 → d ^ 2 + 1 = 2 * b ^ 2 * (v * B) →
    a * b = u * v + d → 2 * d ≤ u * v →
    a ^ 2 = u * m + v * B → b ^ 2 = v * n + u * A →
    v ^ 2 * (n * B) = u ^ 2 * (m * A) + 1 → m * n = u * v + 2 * d + A * B →
    12 * b ≤ u * a → 2 * a < 3 * (u * b) → 12 * a < v * b → 2 * b < 3 * (v * a) → False

theorem main : H1 → H2 → H3 → OMA.R_mo_181683_R1.H2 := by
  intro h1 h2 h3 r s p q hs hsr hc hd _ hq _ _ _ _ hqv
  by_contra hcon
  have hne : r - s ≠ 1 := by
    intro h
    rw [h] at hqv
    have hq1 : q ∣ 1 := by simpa using hqv
    exact hq.one_lt.ne' (Nat.dvd_one.mp hq1)
  obtain ⟨a, b, u, v, A, B, hr, hsuv, e1, e2, d1, d2⟩ := h1 r s hs hsr hc hne hd
  have hd2 : 2 ≤ r - s := by omega
  have e3 : a * b = u * v + (r - s) := by rw [← hr, ← hsuv]; omega
  have e4 : 2 * (r - s) ≤ u * v := by rw [← hsuv]; omega
  obtain ⟨⟨w1, w2, w3, w4⟩, m, n, m1, m2, m3, m4⟩ :=
    h2 a b u v A B (r - s) hd2 e1 e2 e3 e4 d1 d2
  exact h3 a b u v A B (r - s) m n hd2 e1 e2 e3 e4 m1 m2 m3 m4 w1 w2 w3 w4

end OMA.R_mo_181683_R1_H2_R1
