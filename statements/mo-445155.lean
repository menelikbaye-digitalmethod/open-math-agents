import Mathlib
/-! # Difference between the topological entropy and Hausdorff dimension for multifractal formalism
Source: https://mathoverflow.net/questions/445155

For the one-sided symbolic metric with visual scale exp(-n), the positive
vanishing exponents for Hausdorff covers and Bowen covers coincide. Their
critical values are thus equal. This holds for arbitrary subsets, including
Birkhoff level sets in any mixing subshift of finite type.
We use countable diameter covers, with arbitrary real diameter bounds exp(-t),
and orbit diameter covers at all resolutions exp(-k). Nonnegative covering
costs are bounded by bounding every finite initial partial sum.
-/
namespace OMA.S_mo_445155
abbrev Seq (A : Type*) := ℕ → A
def covers {X : Type*} (K : Set X) (U : ℕ → Set X) := ∀ x ∈ K, ∃ j, x ∈ U j
def cheap (s e : ℝ) (t : ℕ → ℝ) := ∀ m, ∑ j ∈ Finset.range m, Real.exp (-s * t j) ≤ e
/-- Vanishing Hausdorff content at every cutoff. -/
def haus {X : Type*} (d : X → X → ℝ) (K : Set X) (s : ℝ) := ∀ (N : ℕ) (e : ℝ), 0 < e → ∃ (U : ℕ → Set X) (t : ℕ → ℝ), covers K U ∧ (∀ j, (N : ℝ) ≤ t j) ∧ (∀ j, ∀ x ∈ U j, ∀ y ∈ U j, d x y ≤ Real.exp (-t j)) ∧ cheap s e t
/-- Vanishing Bowen cost at every resolution and time cutoff. -/
def bow {A : Type*} (d : Seq A → Seq A → ℝ) (K : Set (Seq A)) (s : ℝ) := ∀ (k N : ℕ) (e : ℝ), 0 < e → ∃ (U : ℕ → Set (Seq A)) (n : ℕ → ℕ), covers K U ∧ (∀ j, N ≤ n j) ∧ (∀ j, ∀ x ∈ U j, ∀ y ∈ U j, ∀ i < n j, d (fun a => x (i+a)) (fun a => y (i+a)) ≤ Real.exp (-(k:ℝ))) ∧ cheap s e (fun j => n j)
theorem main : ∀ {A : Type*} [Fintype A] (d : Seq A → Seq A → ℝ),
    (∀ x y (n : ℕ), d x y ≤ Real.exp (-(n:ℝ)) ↔ ∀ a < n, x a = y a) →
    ∀ (K : Set (Seq A)),
    {s : ℝ | 0 < s ∧ bow d K s} = {s : ℝ | 0 < s ∧ haus d K s} := by sorry
end OMA.S_mo_445155
