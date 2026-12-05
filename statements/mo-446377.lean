import Mathlib
/-! # Barycenter maps that are submultiplicative with respect to group actions
https://mathoverflow.net/questions/446377

Bi-Lipschitz convex coordinates with affine action. Laws are finite atomic presentations;
the estimate against every coupling ensures independence of presentation.
-/
namespace OMA.S_mo_446377
structure Law (X : Type*) where
  I : Type
  [fin : Fintype I]
  w : I → ℝ
  x : I → X
  pos : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1
instance {X : Type*} (a : Law X) : Fintype a.I := a.fin

def point {X : Type*} (x : X) : Law X := ⟨Fin 1, fun _ => 1, fun _ => x, by simp, by simp⟩

noncomputable def conv {G X : Type*} [SMul G X] (m : Law G) (a : Law X) : Law X where
  I := m.I × a.I
  w t := m.w t.1 * a.w t.2
  x t := m.x t.1 • a.x t.2
  pos t := mul_nonneg (m.pos _) (a.pos _)
  mass := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, a.mass, m.mass]

theorem main : ∀ (X E G : Type*) [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G] [Countable G] [MulAction G X] (f : X → E) (K L : ℝ), 0 < K → 0 < L →
  (∀ x y, dist (f x) (f y) ≤ K * dist x y) → (∀ x y, dist x y ≤ L * dist (f x) (f y)) →
  Convex ℝ (Set.range f) → (∀ g : G, Isometry (fun x : X => g • x)) →
  (∀ g : G, ∃ (T : E →ₗ[ℝ] E) (v : E), ∀ x, f (g • x) = T (f x) + v) →
  ∃ B : Law X → X, (∀ x, B (point x) = x) ∧
    (∀ (a b : Law X) (c : a.I → b.I → ℝ), (∀ i j, 0 ≤ c i j) → (∀ i, ∑ j, c i j = a.w i) → (∀ j, ∑ i, c i j = b.w j) → dist (B a) (B b) ≤ (L*K) * ∑ i, ∑ j, c i j * dist (a.x i) (b.x j)) ∧
    (∀ (m : Law G) (a : Law X), B (conv m a) = B (conv m (point (B a)))) := by sorry
end OMA.S_mo_446377
