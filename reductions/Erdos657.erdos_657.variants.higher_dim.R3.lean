import FormalConjectures.ErdosProblems.«657»

/-! A dimension-induction reduction for isosceles-free sets with few distinct distances.
The geometric input extracts a large cospherical or lower-dimensional subset. -/

-- Credit: @perturbedmuffin

namespace OMA.R_Erdos657_erdos_657_variants_higher_dim_R3

open Filter Finset
open scoped EuclideanGeometry Classical

-- The one-dimensional bound of Dumitrescu supplies the base of dimension induction.
def H1 : Prop := ∀ t : ℕ, ∃ N : ℕ, ∀ A : Finset (ℝ^1),
  N ≤ A.card → (A : Set (ℝ^1)).IsIsoscelesFree → t * A.card ≤ distinctDistances A

-- The spherical case uses ambient Euclidean distances between points on a sphere.
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → ∀ t : ℕ, ∃ N : ℕ, ∀ A : Finset (ℝ^(k + 1)),
  N ≤ A.card → (A : Set (ℝ^(k + 1))).IsIsoscelesFree →
  (∃ c : ℝ^(k + 1), ∃ r : ℝ, ∀ x ∈ A, dist x c = r) →
  t * A.card ≤ distinctDistances A

-- A set with at most linearly many distances has a large cospherical subset
-- or a large subset isometric to a lower-dimensional set.
def H3 : Prop := ∀ k : ℕ, 1 ≤ k → ∀ s : ℕ, ∃ C N : ℕ, 0 < C ∧
  ∀ A : Finset (ℝ^(k + 1)), N ≤ A.card → (A : Set (ℝ^(k + 1))).IsIsoscelesFree →
  distinctDistances A ≤ s * A.card →
  (∃ B : Finset (ℝ^(k + 1)), B ⊆ A ∧ A.card ≤ C * B.card ∧
    ∃ c : ℝ^(k + 1), ∃ r : ℝ, ∀ x ∈ B, dist x c = r) ∨
  (∃ B : Finset (ℝ^k), ∃ g : (ℝ^k) → (ℝ^(k + 1)), Isometry g ∧
    (∀ x ∈ B, g x ∈ A) ∧ A.card ≤ C * B.card)

lemma transfer {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {A : Finset Y} {B : Finset X} {g : X → Y} (hg : Isometry g)
    (hmem : ∀ x ∈ B, g x ∈ A) (hfree : (A : Set Y).IsIsoscelesFree) :
    (B : Set X).IsIsoscelesFree ∧ distinctDistances B ≤ distinctDistances A := by
  constructor
  · unfold Set.IsIsoscelesFree at hfree ⊢
    intro x hx y hy z hz hxy hyz hxz
    have h₁ : g x ≠ g y := fun h => hxy (hg.injective h)
    have h₂ : g y ≠ g z := fun h => hyz (hg.injective h)
    have h₃ : g x ≠ g z := fun h => hxz (hg.injective h)
    have h := hfree (hmem x hx) (hmem y hy) (hmem z hz) h₁ h₂ h₃
    simpa only [IsIsosceles, hg.dist_eq] using h
  · unfold distinctDistances
    apply Finset.card_le_card
    intro r hr
    rw [distanceSet] at hr ⊢
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
    exact Finset.mem_image.mpr
      ⟨(g x, g y), Finset.mem_offDiag.mpr ⟨hmem x hx, hmem y hy, fun h => hne (hg.injective h)⟩,
        hg.dist_eq x y⟩

lemma uniform_bound (hLine : H1) (hSphere : H2) (hInverse : H3) (k : ℕ) (hk : 1 ≤ k) :
    ∀ t : ℕ, ∃ N : ℕ, ∀ A : Finset (ℝ^k), N ≤ A.card →
      (A : Set (ℝ^k)).IsIsoscelesFree → t * A.card ≤ distinctDistances A := by
  induction k, hk using Nat.le_induction with
  | base => exact hLine
  | succ k hk ih =>
    intro t
    obtain ⟨C, M, hC, hM⟩ := hInverse k hk t
    obtain ⟨L, hL⟩ := ih (C * t)
    obtain ⟨S, hS⟩ := hSphere k hk (C * t)
    refine ⟨max M (C * max L S), fun A hN hfree => ?_⟩
    have hM' := (le_max_left M (C * max L S)).trans hN
    have hLarge := (le_max_right M (C * max L S)).trans hN
    by_contra! hSmall
    have complete {n D : ℕ} (hSize : A.card ≤ C * n)
        (hLower : (C * t) * n ≤ D) (hUpper : D ≤ distinctDistances A) : False := by
      apply (not_le_of_gt hSmall)
      calc
        t * A.card ≤ t * (C * n) := Nat.mul_le_mul_left t hSize
        _ = (C * t) * n := by ring
        _ ≤ D := hLower
        _ ≤ distinctDistances A := hUpper
    have minSize {n : ℕ} (hSize : A.card ≤ C * n) : max L S ≤ n :=
      Nat.le_of_mul_le_mul_left (hLarge.trans hSize) hC
    rcases hM A hM' hfree hSmall.le with
      ⟨B, hBA, hSize, hOnSphere⟩ | ⟨B, g, hg, hMem, hSize⟩
    · have hTransfer := transfer (g := id) isometry_id (fun x hx => hBA hx) hfree
      exact complete hSize (hS B ((le_max_right L S).trans (minSize hSize)) hTransfer.1 hOnSphere)
        hTransfer.2
    · have hTransfer := transfer hg hMem hfree
      exact complete hSize (hL B ((le_max_left L S).trans (minSize hSize)) hTransfer.1) hTransfer.2

theorem main : H1 → H2 → H3 → type_of% @Erdos657.erdos_657.variants.higher_dim := by
  intro hLine hSphere hInverse k hk
  let S (n : ℕ) : Set ℕ := {m | ∃ A : Finset (ℝ^k), A.card = n ∧
    (A : Set (ℝ^k)).IsIsoscelesFree ∧ distinctDistances A = m}
  let f (n : ℕ) : ℝ := if (S n).Nonempty then ((sInf (S n) : ℕ) : ℝ) / n else n
  refine ⟨f, tendsto_atTop.2 (fun C => ?_), ?_⟩
  · obtain ⟨t, ht⟩ := exists_nat_gt C
    obtain ⟨N, hN⟩ := uniform_bound hLine hSphere hInverse k hk t
    filter_upwards [eventually_ge_atTop (max (t + 1) N)] with n hn
    have ht' := (le_max_left ..).trans hn
    have hn' := (le_max_right ..).trans hn
    by_cases h : (S n).Nonempty
    · obtain ⟨A, hcard, hfree, hdist⟩ := Nat.sInf_mem h
      have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      simp only [f, if_pos h]
      apply ht.le.trans
      rw [le_div_iff₀ hpos, ← hdist, ← hcard]
      exact_mod_cast hN A (by omega) hfree
    · simp only [f, if_neg h]
      exact ht.le.trans (by exact_mod_cast (show t ≤ n by omega))
  · intro n A hcard hfree
    have hm : distinctDistances A ∈ S n := ⟨A, hcard, hfree, rfl⟩
    simp only [f, if_pos (show (S n).Nonempty from ⟨_, hm⟩)]
    by_cases hn : n = 0
    · simp [hn]
    · rw [div_mul_cancel₀ _ (by exact_mod_cast hn : (n : ℝ) ≠ 0)]
      exact_mod_cast Nat.sInf_le hm

end OMA.R_Erdos657_erdos_657_variants_higher_dim_R3
