import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1

/-!
# Reduction of second-coefficient balancing via high-degree core pruning and gauge potentials

We split `OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1.H2` into:
1. `H1`: Iterative minimum-degree core pruning for dense 3-uniform triple systems:
   any `T : Finset (S × S × S)` with `ρ * |S|^2 ≤ T.card` contains a subfamily `T₁ ⊆ T`
   with `(ρ / 2) * |S|^2 ≤ T₁.card` in which every active vertex in each of the three
   coordinates has degree at least `(ρ / 6) * |S|`.
2. `H2`: Gauge-potential balancing on a high-minimum-degree core: given such a core `T₁`
   and an explicit multiplicative potential `A : ℝ² → ℝˣ` realizing `a e = A e.1 / A e.2.2`,
   extract a dense subfamily `U ⊆ T₁` admitting a second potential `B : ℝ² → ℝˣ` with
   `B e.2.1 = B e.1 * (b e / a e)`.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

private lemma eqvGen_balanced_of_potential {S : Finset ℝ²} {U : Finset (S × S × S)}
    {a b : (S × S × S) → ℝˣ} {B : ℝ² → ℝˣ}
    (hB : ∀ e ∈ U, B (e.2.1 : ℝ²) = B (e.1 : ℝ²) * (b e / a e)) :
    ∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
      ∃ e ∈ U, (e.1 : ℝ²) = p.1 ∧ (e.2.1 : ℝ²) = q.1 ∧ b e / a e = q.2 / p.2)
      (x, i) (x, j) → i = j := by
  have hinv : ∀ p q : ℝ² × ℝˣ,
      Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
        ∃ e ∈ U, (e.1 : ℝ²) = p.1 ∧ (e.2.1 : ℝ²) = q.1 ∧ b e / a e = q.2 / p.2) p q →
      B p.1 / p.2 = B q.1 / q.2 := by
    intro p q hrel
    induction hrel with
    | rel p q hstep =>
      obtain ⟨e, he, hp, hq, hgain⟩ := hstep
      have hBe := hB e he
      rw [hp, hq, hgain] at hBe
      rw [hBe, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_comm q.2 p.2⁻¹,
        ← mul_assoc (B p.1) p.2⁻¹ q.2, mul_assoc (B p.1 * p.2⁻¹) q.2 q.2⁻¹, mul_inv_cancel, mul_one]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  intro x i j hrel
  have heq := hinv (x, i) (x, j) hrel
  dsimp only at heq
  have h1 := congrArg (fun u : ℝˣ => u⁻¹ * B x) heq
  simpa using h1

/-- Iterative degree-pruning lemma: any dense triple family `T` on `S` contains a subfamily
`T₁ ⊆ T` retaining at least half the triples in which every active vertex in each of the
three coordinates has degree at least `(ρ / 6) * |S|`. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ S : Finset ℝ², ∀ T : Finset (S × S × S),
    ρ * (S.card : ℝ) ^ 2 ≤ T.card →
    ∃ T₁ ⊆ T, (ρ / 2) * (S.card : ℝ) ^ 2 ≤ T₁.card ∧
      (∀ e ∈ T₁,
        (ρ / 6) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
        (ρ / 6) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
        (ρ / 6) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card)

/-- Gauge-potential formulation of second-coefficient balancing on a high-minimum-degree core. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (T₁ : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ),
      (ExplicitDisjoint T₁ ∧
        (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        (∃ c : ℝ² → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
        (∀ e ∈ T₁, (a e : ℝ) + (b e : ℝ) = 1 ∧
          (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) →
      (ρ / 2) * (S.card : ℝ) ^ 2 ≤ T₁.card →
      (∀ e ∈ T₁,
        (ρ / 6) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
        (ρ / 6) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
        (ρ / 6) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card) →
      (∃ A : ℝ² → ℝˣ, ∀ e ∈ T₁, A (e.1 : ℝ²) = A (e.2.2 : ℝ²) * a e) →
      ∃ U ⊆ T₁, η * (S.card : ℝ) ^ 2 ≤ U.card ∧
        ∃ B : ℝ² → ℝˣ, ∀ e ∈ U, B (e.2.1 : ℝ²) = B (e.1 : ℝ²) * (b e / a e)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1.H2 := by
  classical
  intro h1 h2 ρ hρ
  obtain ⟨η, hη, N, hCoreBal⟩ := h2 ρ hρ
  refine ⟨η, hη, N, ?_⟩
  intro S hS hcap T a b hmark hsize hbal₁
  obtain ⟨T₁, hsub₁, hsize₁, hdeg₁⟩ := h1 ρ hρ S T hsize
  obtain ⟨A, hA⟩ := OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1.potential
    (fun z x g => ∃ e ∈ T, (e.2.2 : ℝ²) = z ∧ (e.1 : ℝ²) = x ∧ a e = g) hbal₁
  obtain ⟨hED, hInj, hPts, ⟨c, hc⟩, hBary⟩ := hmark
  have hmark₁ : ExplicitDisjoint T₁ ∧
      (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
      (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
      (∃ c : ℝ² → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
      (∀ e ∈ T₁, (a e : ℝ) + (b e : ℝ) = 1 ∧
        (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²)) :=
    ⟨⟨fun _ _ _ _ h₁ h₂ => hED.inj₀ (hsub₁ h₁) (hsub₁ h₂),
      fun _ _ _ _ h₁ h₂ => hED.inj₁ (hsub₁ h₁) (hsub₁ h₂),
      fun _ _ _ _ h₁ h₂ => hED.inj₂ (hsub₁ h₁) (hsub₁ h₂)⟩,
     hInj.mono (Finset.coe_subset.mpr hsub₁),
     fun e he => hPts e (hsub₁ he),
     ⟨c, fun e he => hc e (hsub₁ he)⟩,
     fun e he => hBary e (hsub₁ he)⟩
  have hA₁ : ∃ A : ℝ² → ℝˣ, ∀ e ∈ T₁, A (e.1 : ℝ²) = A (e.2.2 : ℝ²) * a e :=
    ⟨A, fun e he => hA _ _ _ ⟨e, hsub₁ he, rfl, rfl, rfl⟩⟩
  obtain ⟨U, hsubU, hsizeU, B, hB⟩ := hCoreBal S hS hcap T₁ a b hmark₁ hsize₁ hdeg₁ hA₁
  exact ⟨U, hsubU.trans hsub₁, hsizeU, eqvGen_balanced_of_potential hB⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R1
