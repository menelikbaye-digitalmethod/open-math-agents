import Mathlib

/-!
# Interpretation of superfactorial in terms of plane partitions

Source: https://mathoverflow.net/questions/416255
Credit: @zarnab222-dev

With [m]_q = (1-q^m)/(1-q), [m]_q! = [1]_q ... [m]_q and phi_q(n) = [1]_q! ... [n-1]_q!, the source
states that it is quite easy to see that MacMahon's product
prod_{i=1}^r prod_{j=1}^s prod_{k=1}^t (1-q^{i+j+k-1})/(1-q^{i+j+k-2})
equals phi_q(r+s+t) phi_q(r) phi_q(s) phi_q(t) / (phi_q(r+s) phi_q(r+t) phi_q(s+t)).
This states that identity for all natural r, s, t and every real q with 0 < q < 1. Here phi n is
the product of [m]_q! over m in [0, n), which also includes the factor [0]_q! = 1 (an empty product).
-/

namespace OMA.S_mo_416255

/-- The q-integer [m]_q. -/
noncomputable def qint (q : ℝ) (m : ℕ) : ℝ := (1 - q ^ m) / (1 - q)

/-- The q-factorial [m]_q!. -/
noncomputable def qfact (q : ℝ) (m : ℕ) : ℝ := ∏ l ∈ Finset.Icc 1 m, qint q l

/-- The q-superfactorial phi_q(n) = [0]_q! [1]_q! ... [n-1]_q!. -/
noncomputable def phi (q : ℝ) (n : ℕ) : ℝ := ∏ m ∈ Finset.range n, qfact q m

/-- MacMahon's box product. -/
noncomputable def box (q : ℝ) (r s t : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 r, ∏ j ∈ Finset.Icc 1 s, ∏ k ∈ Finset.Icc 1 t,
    (1 - q ^ (i + j + k - 1)) / (1 - q ^ (i + j + k - 2))

theorem main : ∀ q : ℝ, 0 < q → q < 1 → ∀ r s t : ℕ,
    box q r s t = phi q (r + s + t) * phi q r * phi q s * phi q t /
      (phi q (r + s) * phi q (r + t) * phi q (s + t)) := by
  sorry

end OMA.S_mo_416255
