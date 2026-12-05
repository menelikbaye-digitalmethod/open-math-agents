import Mathlib

namespace OMA.S_mo_10783

abbrev K := RatFunc ℚ

noncomputable def P (f : K) : Prop :=
  f = 0 ∨ ∃ p q : Polynomial ℚ,
    Polynomial.eval 0 q ≠ 0 ∧
    f = algebraMap (Polynomial ℚ) K p / algebraMap (Polynomial ℚ) K q ∧
    0 < Polynomial.eval 0 p / Polynomial.eval 0 q

noncomputable def X : K := algebraMap (Polynomial ℚ) K Polynomial.X

noncomputable def C : Set (K × K) :=
  {v | ∃ r1 r2 r3 : K, P r1 ∧ P r2 ∧ P r3 ∧ v = (r1 + r3 * X, r2 + r3 * X)}

noncomputable def w : K × K := (X, 0)

theorem main :
    P 0 ∧ P 1 ∧
    (∀ x y : K, P x → P y → P (x + y)) ∧
    (∀ x y : K, P x → P y → P (x * y)) ∧
    (∀ x : K, P x → P (-x) → x = 0) ∧
    (∃ v1 v2 v3 : K × K,
      C = {v : K × K | ∃ r1 r2 r3 : K, P r1 ∧ P r2 ∧ P r3 ∧ v = r1 • v1 + r2 • v2 + r3 • v3}) ∧
    (∀ v : K × K, v ∈ C → -v ∈ C → v = 0) ∧
    w ∉ C ∧
    (∀ f : (K × K) →ₗ[K] K,
      (∀ c : K × K, c ∈ C → P (f c)) → P (f w)) ∧
    C ≠ {v : K × K |
      ∀ f : (K × K) →ₗ[K] K,
        (∀ c : K × K, c ∈ C → P (f c)) → P (f v)} := by
  sorry

end OMA.S_mo_10783
