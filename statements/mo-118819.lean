import Mathlib

/-!
# Free action on the direct limit of complex Stiefel manifolds

Source: https://mathoverflow.net/questions/118819

For any group `G` acting freely on each space in a directed system with `G`-equivariant
transition maps, the induced `G`-action on the direct limit is free. In particular, the left
multiplication action of `U(n)` on the complex Stiefel manifold `V_n(ℂ^k)` passes to a free
action on the direct limit `V_n(ℂ^∞) = lim_{k → ∞} V_n(ℂ^k)`.
-/

namespace OMA.S_mo_118819

/-- The relation generating the direct limit of a directed system `X` with transition
maps `map`. -/
def DirectRel {ι : Type*} [Preorder ι] (X : ι → Type*)
    (map : ∀ {i j : ι}, i ≤ j → X i → X j) (a b : Σ i, X i) : Prop :=
  ∃ k, ∃ hik : a.1 ≤ k, ∃ hjk : b.1 ≤ k, map hik a.2 = map hjk b.2

/-- The direct limit of a directed system of types. -/
def DirectLimit {ι : Type*} [Preorder ι] (X : ι → Type*)
    (map : ∀ {i j : ι}, i ≤ j → X i → X j) : Type _ :=
  Quot (DirectRel X map)

/-- The induced action of a group `G` on the direct limit of equivariant `G`-sets. -/
def directLimitSmul {G ι : Type*} [Group G] [Preorder ι]
    (X : ι → Type*) [∀ i, MulAction G (X i)]
    (map : ∀ {i j : ι}, i ≤ j → X i → X j)
    (hmap : ∀ {i j : ι} (h : i ≤ j) (g : G) (x : X i), map h (g • x) = g • map h x)
    (g : G) : DirectLimit X map → DirectLimit X map :=
  Quot.lift (fun a => Quot.mk (DirectRel X map) ⟨a.1, g • a.2⟩) (by
    intro a b ⟨k, hik, hjk, hab⟩
    exact Quot.sound ⟨k, hik, hjk, by simpa only [hmap] using congrArg (g • ·) hab⟩)

/-- The complex Stiefel manifold `V_n(ℂ^k)` of orthonormal `n`-frames in `ℂ^k`, represented as
`n × k` complex matrices `A` satisfying `A * Aᴴ = 1`. -/
abbrev StiefelFrame (n k : ℕ) : Type :=
  { A : Matrix (Fin n) (Fin k) ℂ // A * A.conjTranspose = 1 }

/-- Standard embedding `V_n(ℂ^k) → V_n(ℂ^k')` for `k ≤ k'` by zero-padding columns. -/
noncomputable def stiefelEmbed (n : ℕ) {k k' : ℕ} (h : k ≤ k') (A : StiefelFrame n k) :
    StiefelFrame n k' :=
  ⟨Matrix.of fun i j => if hj : (j : ℕ) < k then A.1 i ⟨j, hj⟩ else 0, by
    ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hsum : (∑ j : Fin k',
        (if hj : (j : ℕ) < k then A.1 i₁ ⟨j, hj⟩ else 0) *
          star (if hj : (j : ℕ) < k then A.1 i₂ ⟨j, hj⟩ else 0)) =
        ∑ j : Fin k, A.1 i₁ j * star (A.1 i₂ j) := by
      calc ∑ j : Fin k',
          (if hj : (j : ℕ) < k then A.1 i₁ ⟨j, hj⟩ else 0) *
            star (if hj : (j : ℕ) < k then A.1 i₂ ⟨j, hj⟩ else 0)
        _ = ∑ j ∈ Finset.univ.image (Fin.castLE h),
            (if hj : (j : ℕ) < k then A.1 i₁ ⟨j, hj⟩ else 0) *
              star (if hj : (j : ℕ) < k then A.1 i₂ ⟨j, hj⟩ else 0) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hjnot
          have hge : ¬ (j : ℕ) < k := fun hj =>
            hjnot (Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
          simp [hge]
        _ = ∑ j : Fin k, A.1 i₁ j * star (A.1 i₂ j) := by
          rw [Finset.sum_image (fun a _ b _ hab => Fin.castLE_inj.mp hab)]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [j.isLt]
    rw [hsum]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congr_fun (congr_fun A.2 i₁) i₂⟩

/-- Left multiplication action of `U(n)` on `V_n(ℂ^k)`. -/
noncomputable instance stiefelMulAction (n k : ℕ) :
    MulAction (Matrix.unitaryGroup (Fin n) ℂ) (StiefelFrame n k) where
  smul U A := ⟨U.1 * A.1, by
    have hU : U.1 * star U.1 = 1 := (Matrix.mem_unitaryGroup_iff).mp U.2
    calc (U.1 * A.1) * (U.1 * A.1).conjTranspose
      _ = U.1 * (A.1 * A.1.conjTranspose) * U.1.conjTranspose := by
        simp [Matrix.mul_assoc, Matrix.conjTranspose_mul]
      _ = U.1 * 1 * star U.1 := by rw [A.2]; rfl
      _ = 1 := by rw [Matrix.mul_one]; exact hU⟩
  one_smul A := by
    apply Subtype.ext
    show (1 : Matrix (Fin n) (Fin n) ℂ) * A.1 = A.1
    simp
  mul_smul U V A := by
    apply Subtype.ext
    show (U.1 * V.1) * A.1 = U.1 * (V.1 * A.1)
    simp [Matrix.mul_assoc]

/-- Induced left multiplication action of `U(n)` on the direct limit `V_n(ℂ^∞)`. -/
noncomputable def stiefelLimitSmul (n : ℕ) :
    Matrix.unitaryGroup (Fin n) ℂ →
    DirectLimit (StiefelFrame n) (fun h => stiefelEmbed n h) →
    DirectLimit (StiefelFrame n) (fun h => stiefelEmbed n h) :=
  directLimitSmul (StiefelFrame n) (fun h => stiefelEmbed n h) (by
    intro k k' h U A
    apply Subtype.ext
    ext i j
    change (if hj : (j : ℕ) < k then (U.1 * A.1) i ⟨j, hj⟩ else 0) =
        (U.1 * (stiefelEmbed n h A).1) i j
    simp only [Matrix.mul_apply, stiefelEmbed, Matrix.of_apply]
    split_ifs with hj
    · refine Finset.sum_congr rfl fun r _ => rfl
    · simp)

/-- A directed limit of free `G`-actions along `G`-equivariant maps is free, and in particular
the induced `U(n)`-action on `V_n(ℂ^∞) = lim_{k → ∞} V_n(ℂ^k)` is free. -/
theorem main :
    (∀ {G ι : Type*} [Group G] [Preorder ι] [IsDirected ι (· ≤ ·)]
      (X : ι → Type*) [∀ i, MulAction G (X i)]
      (map : ∀ {i j : ι}, i ≤ j → X i → X j),
      (∀ (i : ι) (x : X i), map (le_refl i) x = x) →
      (∀ {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) (x : X i),
        map hjk (map hij x) = map (hij.trans hjk) x) →
      (hmap : ∀ {i j : ι} (h : i ≤ j) (g : G) (x : X i), map h (g • x) = g • map h x) →
      (∀ i (g : G) (x : X i), g • x = x → g = 1) →
      ∀ (g : G) (z : DirectLimit X map),
        directLimitSmul X map hmap g z = z → g = 1) ∧
    (∀ (n : ℕ) (U : Matrix.unitaryGroup (Fin n) ℂ)
      (z : DirectLimit (StiefelFrame n) (fun h => stiefelEmbed n h)),
      stiefelLimitSmul n U z = z → U = 1) := by
  sorry

end OMA.S_mo_118819
