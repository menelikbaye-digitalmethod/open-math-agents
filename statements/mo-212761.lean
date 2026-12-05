import Mathlib

namespace OMA.S_mo_212761

/-- Each edge has two labelled half-edges with specified incident vertices. -/
def ends {m n : ℕ} (e : Fin m → Fin n × Fin n) (s : Fin m × Bool) : Fin n :=
  if s.2 then (e s.1).2 else (e s.1).1

def degree {m n : ℕ} (e : Fin m → Fin n × Fin n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun s : Fin m × Bool => ends e s = v)).card

/-- The internal-edge fraction after permuting the half-edges into paired slots. -/
def fraction {m n k : ℕ} (e : Fin m → Fin n × Fin n) (c : Fin n → Fin k)
    (σ : Equiv.Perm (Fin m × Bool)) : ℚ :=
  ((Finset.univ.filter fun i : Fin m =>
    c (ends e (σ (i, false))) = c (ends e (σ (i, true)))).card : ℚ) / m

/-- The configuration-model mean of the internal-edge fraction. -/
noncomputable def expected {m n k : ℕ} (e : Fin m → Fin n × Fin n) (c : Fin n → Fin k) : ℚ :=
  (∑ σ : Equiv.Perm (Fin m × Bool), fraction e c σ) /
    Fintype.card (Equiv.Perm (Fin m × Bool))

/-- The proposed degree-product term, summed over ordered pairs in one community. -/
def proposed {m n k : ℕ} (e : Fin m → Fin n × Fin n) (c : Fin n → Fin k) : ℚ :=
  (∑ u : Fin n, ∑ v : Fin n, if c u = c v then
    (degree e u : ℚ) * degree e v / (2 * m - 1) else 0) / (2 * m)

theorem main : ∀ (n m k : ℕ) (e : Fin m → Fin n × Fin n) (c : Fin n → Fin k),
    0 < m → Function.Injective e → (∀ i, (e i).1 < (e i).2) →
    fraction e c 1 - expected e c = fraction e c 1 - proposed e c := by
  sorry

end OMA.S_mo_212761
