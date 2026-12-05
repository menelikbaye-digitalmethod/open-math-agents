import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R1
import Mathlib

/-!
# BSG + Plunnecke-Ruzsa 2G' - 2G' reduction for prime-cyclic 4-AP-free sets

Reduces `Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1.R1.H2` (stretched-exponential
4-AP existence from derivative-spectrum Fourier correlation) to:
1. `H1`: Stretched-exponential 4-AP existence from a large single-valued partial frequency map
   `ξ : H' → ZMod p` whose graph `G'` has small `2G' - 2G'` and whose shift set `H'` has a dense
   Bogolyubov Bohr set `B(Λ, 1/4) ⊆ 2H' - 2H'`.
2. `H2`: Gowers single-valued derivative-spectrum additive-quadruple energy theorem on `ZMod p`.
3. `H3`: Quantitative Bogolyubov-Bohr density theorem on `ZMod p`.

Inside the file, we embed a complete unconditional proof of the Balog-Szemeredi-Gowers theorem
combined with the Plunnecke-Ruzsa `2A' - 2A'` inequality in any `AddCommGroup`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R1_H2_R1

open scoped Classical Pointwise

/-- Stretched-exponential 4-AP existence from a dense single-valued partial frequency map `ξ` on
`H'` whose graph `G'` has small `2G' - 2G'` and whose shift set `H'` has a dense Bogolyubov Bohr
set `B(Λ, 1/4) ⊆ 2H' - 2H'`. -/
def H1 : Prop :=
  ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime],
    ∀ A : Finset (ZMod p),
      let α : ℝ := (A.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - α
      let η : ℝ := (α ^ 4 / 8) ^ 8
      (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) < (A.card : ℝ) →
      (∃ (H' : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (Λ : Finset (ZMod p)),
        (∀ h ∈ H', (η / 2) * (p : ℝ) ^ 2 ≤
          ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
        (η ^ 5 / 256) * (p : ℝ) ≤ (H'.card : ℝ) ∧
        (let G' : Finset (ZMod p × ZMod p) := H'.image (fun h => (h, ξ h))
         ((((G' ×ˢ G').image (fun q => q.1 + q.2) ×ˢ
           (G' ×ˢ G').image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2)).card : ℝ) ≤
           ((2 : ℝ) ^ 256 / η ^ 160) * (G'.card : ℝ)) ∧
        (Λ.card : ℝ) ≤ 65536 / η ^ 10 ∧
        (∀ x : ZMod p,
          (∀ γ ∈ Λ, 0 ≤ Real.cos (2 * Real.pi * (((x * γ).val : ℕ) : ℝ) / (p : ℝ))) →
          ∃ a ∈ H', ∃ b ∈ H', ∃ c ∈ H', ∃ d ∈ H', a + b - c - d = x) ∧
        (p : ℝ) / (4 : ℝ) ^ Λ.card ≤
          (((Finset.univ : Finset (ZMod p)).filter
            (fun x => ∀ γ ∈ Λ, 0 ≤ Real.cos (2 * Real.pi * (((x * γ).val : ℕ) : ℝ) / (p : ℝ)))).card : ℝ)) →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ A

/-- Gowers single-valued derivative-spectrum additive-quadruple energy theorem on `ZMod p`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (η : ℝ),
    (∀ x, |f x| ≤ 1) → 0 < η →
    η * (p : ℝ) ^ 3 ≤
      ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 →
    ∃ H₀ : Finset (ZMod p),
      (∀ h ∈ H₀, (η / 2) * (p : ℝ) ^ 2 ≤
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
      (η / 2) * (p : ℝ) ≤ (H₀.card : ℝ) ∧
      (η ^ 4 / 16) * (p : ℝ) ^ 3 ≤
        ((((H₀ ×ˢ H₀) ×ˢ (H₀ ×ˢ H₀)).filter
          (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧
            ξ q.1.1 + ξ q.1.2 = ξ q.2.1 + ξ q.2.2)).card : ℝ)

/-- Quantitative Bogolyubov-Bohr density theorem on `ZMod p`. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (H : Finset (ZMod p)),
    H.Nonempty →
    ∃ Λ : Finset (ZMod p),
      (Λ.card : ℝ) ≤ (p : ℝ) ^ 2 / (H.card : ℝ) ^ 2 ∧
      (∀ x : ZMod p,
        (∀ γ ∈ Λ, 0 ≤ Real.cos (2 * Real.pi * (((x * γ).val : ℕ) : ℝ) / (p : ℝ))) →
        ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, ∃ d ∈ H, a + b - c - d = x) ∧
      (p : ℝ) / (4 : ℝ) ^ Λ.card ≤
        (((Finset.univ : Finset (ZMod p)).filter
          (fun x => ∀ γ ∈ Λ, 0 ≤ Real.cos (2 * Real.pi * (((x * γ).val : ℕ) : ℝ) / (p : ℝ)))).card : ℝ)

/-- Step 1 of Balog-Szemeredi-Gowers: extract the set `P` of popular sums and the
corresponding bipartite edge set `E ⊆ A ×ˢ A`. -/
lemma bsg_popular_edges {G : Type} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) {c : ℝ} (hA_ne : A.Nonempty) (hc_pos : 0 < c)
    (hE_A : c * (A.card : ℝ) ^ 3 ≤
      ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)) :
    ∃ (P : Finset G) (E : Finset (G × G)),
      E ⊆ A ×ˢ A ∧
      (∀ q ∈ E, q.1 + q.2 ∈ P) ∧
      (P.card : ℝ) ≤ (A.card : ℝ) / (c / 2) ∧
      (c / 2) * (A.card : ℝ) ^ 2 ≤ (E.card : ℝ) := by
  set N : ℝ := (A.card : ℝ)
  have hN_pos : 0 < N := by
    rw [show N = (A.card : ℝ) from rfl]
    exact_mod_cast Finset.card_pos.mpr hA_ne
  set δ : ℝ := c / 2
  have hδ_pos : 0 < δ := by positivity
  set S : Finset G := (A ×ˢ A).image (fun q => q.1 + q.2)
  let r : G → ℕ := fun s => ((A ×ˢ A).filter (fun q => q.1 + q.2 = s)).card
  have hr_le : ∀ s : G, (r s : ℝ) ≤ N := by
    intro s
    have hcard : r s ≤ A.card := by
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro q hq
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
      · intro q₁ hq₁ q₂ hq₂ hfst
        have h1 : q₁.1 + q₁.2 = s := (Finset.mem_filter.mp hq₁).2
        have h2 : q₂.1 + q₂.2 = s := (Finset.mem_filter.mp hq₂).2
        have hsnd : q₁.2 = q₂.2 := add_left_cancel (by rw [h1, ← h2, hfst])
        exact Prod.ext hfst hsnd
    change (r s : ℝ) ≤ (A.card : ℝ)
    exact_mod_cast hcard
  have hr_sum : ∑ s ∈ S, (r s : ℝ) = N ^ 2 := by
    have hfib : (A ×ˢ A).card = ∑ s ∈ S, r s :=
      Finset.card_eq_sum_card_fiberwise (f := fun q : G × G => q.1 + q.2) (s := A ×ˢ A) (t := S)
        (fun q hq => Finset.mem_image_of_mem _ hq)
    have hprod : ((A ×ˢ A).card : ℝ) = N ^ 2 := by
      rw [Finset.card_product, Nat.cast_mul]
      ring
    rw [← hprod, hfib, Nat.cast_sum]
  have hr_sq_sum : ∑ s ∈ S, (r s : ℝ) ^ 2 =
      ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
    set Q : Finset ((G × G) × (G × G)) :=
      ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
    have hfib : Q.card = ∑ s ∈ S, (Q.filter (fun q => q.1.1 + q.1.2 = s)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun q => q.1.1 + q.1.2) (s := Q) (t := S)
        (fun q hq => Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)
    have hfiber_eq : ∀ s ∈ S, (Q.filter (fun q => q.1.1 + q.1.2 = s)).card = r s * r s := by
      intro s _
      have hset : Q.filter (fun q => q.1.1 + q.1.2 = s) =
          ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)) ×ˢ
            ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)) := by
        ext ⟨p₁, p₂⟩
        simp only [Q, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨hp₁, hp₂⟩, heq⟩, hs⟩
          exact ⟨⟨hp₁, hs⟩, ⟨hp₂, heq.symm.trans hs⟩⟩
        · rintro ⟨⟨hp₁, hs₁⟩, ⟨hp₂, hs₂⟩⟩
          exact ⟨⟨⟨hp₁, hp₂⟩, hs₁.trans hs₂.symm⟩, hs₁⟩
      rw [hset, Finset.card_product]
    have hQ : Q.card = ∑ s ∈ S, r s ^ 2 := by
      rw [hfib]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [hfiber_eq s hs, sq]
    rw [show (Q.card : ℝ) = ∑ s ∈ S, (r s : ℝ) ^ 2 by
      rw [hQ, Nat.cast_sum]
      simp only [Nat.cast_pow]]
  set P : Finset G := S.filter (fun s => δ * N ≤ (r s : ℝ))
  set E : Finset (G × G) := (A ×ˢ A).filter (fun q => q.1 + q.2 ∈ P)
  have hsum_P_sq : δ * N ^ 3 ≤ ∑ s ∈ P, (r s : ℝ) ^ 2 := by
    have hsplit : (∑ s ∈ P, (r s : ℝ) ^ 2) +
        (∑ s ∈ S.filter (fun s => ¬ (δ * N ≤ (r s : ℝ))), (r s : ℝ) ^ 2) =
        ∑ s ∈ S, (r s : ℝ) ^ 2 :=
      Finset.sum_filter_add_sum_filter_not S (fun s => δ * N ≤ (r s : ℝ)) (fun s => (r s : ℝ) ^ 2)
    have hnotP : ∑ s ∈ S.filter (fun s => ¬ (δ * N ≤ (r s : ℝ))), (r s : ℝ) ^ 2 ≤ δ * N ^ 3 := by
      calc ∑ s ∈ S.filter (fun s => ¬ (δ * N ≤ (r s : ℝ))), (r s : ℝ) ^ 2
          ≤ ∑ s ∈ S.filter (fun s => ¬ (δ * N ≤ (r s : ℝ))), (δ * N) * (r s : ℝ) := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hlt : (r s : ℝ) < δ * N := not_le.mp (Finset.mem_filter.mp hs).2
            rw [sq]
            exact mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg _)
        _ = (δ * N) * ∑ s ∈ S.filter (fun s => ¬ (δ * N ≤ (r s : ℝ))), (r s : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ (δ * N) * ∑ s ∈ S, (r s : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              Nat.cast_nonneg _
        _ = (δ * N) * N ^ 2 := by rw [hr_sum]
        _ = δ * N ^ 3 := by ring
    have htotal : 2 * δ * N ^ 3 ≤ ∑ s ∈ S, (r s : ℝ) ^ 2 := by
      rw [hr_sq_sum]
      have h2δ : 2 * δ = c := by ring
      rw [h2δ]
      exact hE_A
    linarith
  have hsum_P : δ * N ^ 2 ≤ ∑ s ∈ P, (r s : ℝ) := by
    have hle : ∑ s ∈ P, (r s : ℝ) ^ 2 ≤ N * ∑ s ∈ P, (r s : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hr_le s) (Nat.cast_nonneg _)
    nlinarith
  have hP_card : (P.card : ℝ) ≤ N / δ := by
    have h1 : (P.card : ℝ) * (δ * N) ≤ ∑ s ∈ P, (r s : ℝ) := by
      calc (P.card : ℝ) * (δ * N)
          = ∑ _s ∈ P, (δ * N) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ s ∈ P, (r s : ℝ) := Finset.sum_le_sum fun s hs => (Finset.mem_filter.mp hs).2
    have h2 : ∑ s ∈ P, (r s : ℝ) ≤ N ^ 2 := by
      rw [← hr_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        Nat.cast_nonneg _
    rw [le_div_iff₀ hδ_pos]
    nlinarith
  have hE_card : δ * N ^ 2 ≤ (E.card : ℝ) := by
    have hfib : E.card = ∑ s ∈ P, (E.filter (fun q => q.1 + q.2 = s)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun q : G × G => q.1 + q.2) (s := E) (t := P)
        (fun q hq => (Finset.mem_filter.mp hq).2)
    have hEq : E.card = ∑ s ∈ P, r s := by
      rw [hfib]
      refine Finset.sum_congr rfl fun s hs => ?_
      congr 1
      ext q
      simp only [E, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hq, _⟩, heq⟩; exact ⟨hq, heq⟩
      · rintro ⟨hq, heq⟩; exact ⟨⟨hq, heq.symm ▸ hs⟩, heq⟩
    rw [hEq, Nat.cast_sum]
    exact hsum_P
  exact ⟨P, E, Finset.filter_subset _ _, fun _ hq => (Finset.mem_filter.mp hq).2, hP_card, hE_card⟩

/-- Step 2 of Balog-Szemeredi-Gowers: from a dense bipartite graph `E ⊆ A ×ˢ A`,
extract a dense subset `A' ⊆ A` in which every pair `(a, b)` has many common `Z`-bridges
with large codegree in `E`. -/
lemma bsg_good_subset {G : Type} [DecidableEq G]
    (A : Finset G) (E : Finset (G × G)) {δ : ℝ}
    (hA_ne : A.Nonempty) (hδ_pos : 0 < δ)
    (hE_sub : E ⊆ A ×ˢ A) (hE_card : δ * (A.card : ℝ) ^ 2 ≤ (E.card : ℝ)) :
    ∃ A' : Finset G, A' ⊆ A ∧
      (δ / 4) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      ∀ a ∈ A', ∀ b ∈ A',
        ∃ Z : Finset G, Z ⊆ A ∧ (δ / 4) * (A.card : ℝ) ≤ (Z.card : ℝ) ∧
          ∀ z ∈ Z,
            (δ ^ 2 / 32) * (A.card : ℝ) ≤
              ((A.filter (fun y => (a, y) ∈ E) ∩ A.filter (fun y => (z, y) ∈ E)).card : ℝ) ∧
            (δ ^ 2 / 32) * (A.card : ℝ) ≤
              ((A.filter (fun y => (b, y) ∈ E) ∩ A.filter (fun y => (z, y) ∈ E)).card : ℝ) := by
  set N : ℝ := (A.card : ℝ)
  have hN_pos : 0 < N := by
    rw [show N = (A.card : ℝ) from rfl]
    exact_mod_cast Finset.card_pos.mpr hA_ne
  let N_R : G → Finset G := fun x => A.filter (fun y => (x, y) ∈ E)
  let X : G → Finset G := fun v => A.filter (fun x => (x, v) ∈ E)
  have hsum_X : ∑ v ∈ A, ((X v).card : ℝ) = (E.card : ℝ) := by
    have hfib : E.card = ∑ v ∈ A, (E.filter (fun q => q.2 = v)).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := E) (t := A)
        (fun q hq => (Finset.mem_product.mp (hE_sub hq)).2)
    have hcard_eq : ∀ v ∈ A, (E.filter (fun q => q.2 = v)).card = (X v).card := by
      intro v _
      refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqE, hq2⟩
        refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (hE_sub hqE)).1, ?_⟩
        rwa [← hq2]
      · intro q₁ hq₁ q₂ hq₂ hfst
        exact Prod.ext hfst ((Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm)
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨_, hxE⟩
        exact ⟨(x, v), Finset.mem_filter.mpr ⟨hxE, rfl⟩, rfl⟩
    rw [hfib, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    exact_mod_cast (hcard_eq v hv).symm
  have hsum_X_sq : δ ^ 2 * N ^ 3 ≤ ∑ v ∈ A, ((X v).card : ℝ) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) (fun v => ((X v).card : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsq : (δ * N ^ 2) ^ 2 ≤ (∑ v ∈ A, ((X v).card : ℝ)) ^ 2 := by
      rw [hsum_X]
      exact pow_le_pow_left₀ (by positivity) hE_card 2
    have hcomb : (δ * N ^ 2) ^ 2 ≤ N * ∑ v ∈ A, ((X v).card : ℝ) ^ 2 := hsq.trans hcs
    nlinarith
  let bad : G → G → Prop := fun x x' => ((N_R x ∩ N_R x').card : ℝ) < (δ ^ 2 / 32) * N
  let bad_count : G → ℕ := fun v => ((X v ×ˢ X v).filter (fun q => bad q.1 q.2)).card
  have hbad_double : ∑ v ∈ A, bad_count v =
      ∑ q ∈ (A ×ˢ A).filter (fun q => bad q.1 q.2), (N_R q.1 ∩ N_R q.2).card := by
    have hlhs : ∀ v ∈ A, bad_count v =
        ∑ q ∈ (A ×ˢ A).filter (fun q => bad q.1 q.2),
          if q.1 ∈ X v ∧ q.2 ∈ X v then 1 else 0 := by
      intro v _
      dsimp only [bad_count]
      rw [← Finset.card_filter]
      congr 1
      ext ⟨x, x'⟩
      simp only [X, Finset.mem_filter, Finset.mem_product]
      tauto
    have hrhs : ∀ q ∈ (A ×ˢ A).filter (fun q => bad q.1 q.2),
        (N_R q.1 ∩ N_R q.2).card =
          ∑ v ∈ A, if q.1 ∈ X v ∧ q.2 ∈ X v then 1 else 0 := by
      intro ⟨x, x'⟩ hq
      have hxA : x ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
      have hx'A : x' ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp only [N_R, X, Finset.mem_inter, Finset.mem_filter]
      tauto
    calc ∑ v ∈ A, bad_count v
        = ∑ v ∈ A, ∑ q ∈ (A ×ˢ A).filter (fun q => bad q.1 q.2),
            if q.1 ∈ X v ∧ q.2 ∈ X v then 1 else 0 := Finset.sum_congr rfl hlhs
      _ = ∑ q ∈ (A ×ˢ A).filter (fun q => bad q.1 q.2),
            ∑ v ∈ A, if q.1 ∈ X v ∧ q.2 ∈ X v then 1 else 0 := Finset.sum_comm
      _ = ∑ q ∈ (A ×ˢ A).filter (fun q => bad q.1 q.2), (N_R q.1 ∩ N_R q.2).card :=
            Finset.sum_congr rfl fun q hq => (hrhs q hq).symm
  have hsum_bad : ∑ v ∈ A, (bad_count v : ℝ) ≤ (δ ^ 2 / 32) * N ^ 3 := by
    rw [← Nat.cast_sum, hbad_double, Nat.cast_sum]
    calc ∑ q ∈ (A ×ˢ A).filter (fun q => bad q.1 q.2), ((N_R q.1 ∩ N_R q.2).card : ℝ)
        ≤ ∑ _q ∈ (A ×ˢ A).filter (fun q => bad q.1 q.2), ((δ ^ 2 / 32) * N) :=
          Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2.le
      _ = (((A ×ˢ A).filter (fun q => bad q.1 q.2)).card : ℝ) * ((δ ^ 2 / 32) * N) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((A ×ˢ A).card : ℝ) * ((δ ^ 2 / 32) * N) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ = (δ ^ 2 / 32) * N ^ 3 := by
          rw [Finset.card_product, Nat.cast_mul]
          ring
  have hexists_v : ∃ v ∈ A, (3 / 4) * δ ^ 2 * N ^ 2 ≤
      ((X v).card : ℝ) ^ 2 - 8 * (bad_count v : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ v ∈ A, (((X v).card : ℝ) ^ 2 - 8 * (bad_count v : ℝ)) <
        ∑ _v ∈ A, ((3 / 4) * δ ^ 2 * N ^ 2) :=
      Finset.sum_lt_sum_of_nonempty hA_ne hall
    have hrhs : ∑ _v ∈ A, ((3 / 4) * δ ^ 2 * N ^ 2) = (3 / 4) * δ ^ 2 * N ^ 3 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    have hlhs : (3 / 4) * δ ^ 2 * N ^ 3 ≤
        ∑ v ∈ A, (((X v).card : ℝ) ^ 2 - 8 * (bad_count v : ℝ)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith [hsum_X_sq, hsum_bad]
    linarith
  obtain ⟨v, _, hv⟩ := hexists_v
  have hXv_card : (δ / 2) * N ≤ ((X v).card : ℝ) := by
    have hsq : ((δ / 2) * N) ^ 2 ≤ ((X v).card : ℝ) ^ 2 := by
      have hb0 : 0 ≤ (bad_count v : ℝ) := Nat.cast_nonneg _
      have h34 : (1 / 4) * δ ^ 2 * N ^ 2 ≤ (3 / 4) * δ ^ 2 * N ^ 2 := by nlinarith
      nlinarith
    nlinarith [sq_nonneg (((X v).card : ℝ) - (δ / 2) * N)]
  have hXv_pos : (0 : ℝ) < ((X v).card : ℝ) := lt_of_lt_of_le (by positivity) hXv_card
  have hbad_v : (bad_count v : ℝ) ≤ (1 / 8) * ((X v).card : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (3 / 4) * δ ^ 2 * N ^ 2 := by positivity
    linarith
  let deg_bad : G → ℕ := fun x => ((X v).filter (fun z => bad x z)).card
  set A' : Finset G := (X v).filter (fun x => (deg_bad x : ℝ) ≤ (1 / 4) * ((X v).card : ℝ))
  have hA'_sub_Xv : A' ⊆ X v := Finset.filter_subset _ _
  have hA'_sub : A' ⊆ A := hA'_sub_Xv.trans (Finset.filter_subset _ _)
  have hsum_deg_bad : ∑ x ∈ X v, deg_bad x = bad_count v := by
    dsimp only [bad_count, deg_bad]
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  have hA'_card_Xv : (1 / 2) * ((X v).card : ℝ) ≤ (A'.card : ℝ) := by
    set B : Finset G := (X v).filter (fun x => ¬ ((deg_bad x : ℝ) ≤ (1 / 4) * ((X v).card : ℝ)))
    have hB_le : (B.card : ℝ) * ((1 / 4) * ((X v).card : ℝ)) ≤ (bad_count v : ℝ) := by
      calc (B.card : ℝ) * ((1 / 4) * ((X v).card : ℝ))
          = ∑ _x ∈ B, ((1 / 4) * ((X v).card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ B, (deg_bad x : ℝ) :=
            Finset.sum_le_sum fun x hx => (not_le.mp (Finset.mem_filter.mp hx).2).le
        _ ≤ ∑ x ∈ X v, (deg_bad x : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              Nat.cast_nonneg _
        _ = (bad_count v : ℝ) := by rw [← Nat.cast_sum, hsum_deg_bad]
    have hB_half : (B.card : ℝ) ≤ (1 / 2) * ((X v).card : ℝ) := by nlinarith
    have hpart : A'.card + B.card = (X v).card :=
      Finset.card_filter_add_card_filter_not _
    have hpartR : (A'.card : ℝ) + (B.card : ℝ) = ((X v).card : ℝ) := by exact_mod_cast hpart
    linarith
  refine ⟨A', hA'_sub, by linarith, fun a ha b hb => ?_⟩
  set Z : Finset G := (X v).filter (fun z => ¬ bad a z ∧ ¬ bad b z)
  have ha_bad : (deg_bad a : ℝ) ≤ (1 / 4) * ((X v).card : ℝ) := (Finset.mem_filter.mp ha).2
  have hb_bad : (deg_bad b : ℝ) ≤ (1 / 4) * ((X v).card : ℝ) := (Finset.mem_filter.mp hb).2
  have hdiff_sub : X v \ Z ⊆
      (X v).filter (fun z => bad a z) ∪ (X v).filter (fun z => bad b z) := by
    intro z hz
    rcases Finset.mem_sdiff.mp hz with ⟨hzX, hzZ⟩
    rw [Finset.mem_union]
    by_cases ha' : bad a z
    · exact Or.inl (Finset.mem_filter.mpr ⟨hzX, ha'⟩)
    · by_cases hb' : bad b z
      · exact Or.inr (Finset.mem_filter.mpr ⟨hzX, hb'⟩)
      · exact absurd (Finset.mem_filter.mpr ⟨hzX, ha', hb'⟩) hzZ
  have hdiff_card : (X v \ Z).card ≤ deg_bad a + deg_bad b :=
    (Finset.card_le_card hdiff_sub).trans (Finset.card_union_le _ _)
  have hdiff_cardR : ((X v \ Z).card : ℝ) ≤ (1 / 2) * ((X v).card : ℝ) := by
    have : ((X v \ Z).card : ℝ) ≤ (deg_bad a : ℝ) + (deg_bad b : ℝ) := by exact_mod_cast hdiff_card
    linarith
  have hadd : (X v \ Z).card + Z.card = (X v).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have haddR : ((X v \ Z).card : ℝ) + (Z.card : ℝ) = ((X v).card : ℝ) := by exact_mod_cast hadd
  refine ⟨Z, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), by linarith, fun z hz => ?_⟩
  have hgood := (Finset.mem_filter.mp hz).2
  exact ⟨not_lt.mp hgood.1, not_lt.mp hgood.2⟩

/-- Step 3 of Balog-Szemeredi-Gowers: path counting from length-3 `E`-paths into `P^4`. -/
lemma bsg_path_count {G : Type} [AddCommGroup G] [DecidableEq G]
    (A P A' : Finset G) (E : Finset (G × G)) {δ : ℝ}
    (hA_ne : A.Nonempty) (hδ_pos : 0 < δ)
    (hEP : ∀ q ∈ E, q.1 + q.2 ∈ P)
    (hP_card : (P.card : ℝ) ≤ (A.card : ℝ) / δ)
    (hbridges : ∀ a ∈ A', ∀ b ∈ A',
      ∃ Z : Finset G, Z ⊆ A ∧ (δ / 4) * (A.card : ℝ) ≤ (Z.card : ℝ) ∧
        ∀ z ∈ Z,
          (δ ^ 2 / 32) * (A.card : ℝ) ≤
            ((A.filter (fun y => (a, y) ∈ E) ∩ A.filter (fun y => (z, y) ∈ E)).card : ℝ) ∧
          (δ ^ 2 / 32) * (A.card : ℝ) ≤
            ((A.filter (fun y => (b, y) ∈ E) ∩ A.filter (fun y => (z, y) ∈ E)).card : ℝ)) :
    (((A' ×ˢ A').image (fun q => q.1 - q.2)).card : ℝ) ≤ (4096 / δ ^ 9) * (A.card : ℝ) := by
  set N : ℝ := (A.card : ℝ)
  have hN_pos : 0 < N := by
    rw [show N = (A.card : ℝ) from rfl]
    exact_mod_cast Finset.card_pos.mpr hA_ne
  let N_R : G → Finset G := fun x => A.filter (fun y => (x, y) ∈ E)
  set D : Finset G := (A' ×ˢ A').image (fun q => q.1 - q.2)
  let a_d : G → G := fun d =>
    if hd : d ∈ D then (Classical.choose (Finset.mem_image.mp hd)).1 else 0
  let b_d : G → G := fun d =>
    if hd : d ∈ D then (Classical.choose (Finset.mem_image.mp hd)).2 else 0
  have hab_spec : ∀ d ∈ D, a_d d ∈ A' ∧ b_d d ∈ A' ∧ a_d d - b_d d = d := by
    intro d hd
    dsimp only [a_d, b_d]
    rw [dif_pos hd, dif_pos hd]
    have hspec := Classical.choose_spec (Finset.mem_image.mp hd)
    exact ⟨(Finset.mem_product.mp hspec.1).1, (Finset.mem_product.mp hspec.1).2, hspec.2⟩
  let Z : G → Finset G := fun d =>
    if hd : d ∈ D then
      Classical.choose (hbridges (a_d d) (hab_spec d hd).1 (b_d d) (hab_spec d hd).2.1)
    else ∅
  have hZ_spec : ∀ d ∈ D, (δ / 4) * N ≤ ((Z d).card : ℝ) ∧
      ∀ z ∈ Z d,
        (δ ^ 2 / 32) * N ≤ ((N_R (a_d d) ∩ N_R z).card : ℝ) ∧
        (δ ^ 2 / 32) * N ≤ ((N_R (b_d d) ∩ N_R z).card : ℝ) := by
    intro d hd
    dsimp only [Z]
    rw [dif_pos hd]
    have hspec :=
      Classical.choose_spec (hbridges (a_d d) (hab_spec d hd).1 (b_d d) (hab_spec d hd).2.1)
    exact ⟨hspec.2.1, hspec.2.2⟩
  set T1 : Finset (Σ _ : G, G) := D.sigma Z
  set T2 : Finset (Σ _ : (Σ _ : G, G), G × G) :=
    T1.sigma (fun dz => (N_R (a_d dz.1) ∩ N_R dz.2) ×ˢ (N_R (b_d dz.1) ∩ N_R dz.2))
  have hT1_card : (D.card : ℝ) * ((δ / 4) * N) ≤ (T1.card : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    calc (D.card : ℝ) * ((δ / 4) * N)
        = ∑ _d ∈ D, ((δ / 4) * N) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ D, ((Z d).card : ℝ) := Finset.sum_le_sum fun d hd => (hZ_spec d hd).1
  have hT2_lower : (D.card : ℝ) * (δ ^ 5 / 4096) * N ^ 3 ≤ (T2.card : ℝ) := by
    have hstep : (T1.card : ℝ) * ((δ ^ 2 / 32) * N) ^ 2 ≤ (T2.card : ℝ) := by
      have hT2_eq : (T2.card : ℝ) = ∑ dz ∈ T1,
          (((N_R (a_d dz.1) ∩ N_R dz.2) ×ˢ (N_R (b_d dz.1) ∩ N_R dz.2)).card : ℝ) := by
        rw [show T2 = T1.sigma (fun dz =>
          (N_R (a_d dz.1) ∩ N_R dz.2) ×ˢ (N_R (b_d dz.1) ∩ N_R dz.2)) from rfl,
          Finset.card_sigma, Nat.cast_sum]
      rw [hT2_eq]
      calc (T1.card : ℝ) * ((δ ^ 2 / 32) * N) ^ 2
          = ∑ _dz ∈ T1, ((δ ^ 2 / 32) * N) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ dz ∈ T1,
              (((N_R (a_d dz.1) ∩ N_R dz.2) ×ˢ (N_R (b_d dz.1) ∩ N_R dz.2)).card : ℝ) := by
            refine Finset.sum_le_sum fun dz hdz => ?_
            rcases Finset.mem_sigma.mp hdz with ⟨hd, hz⟩
            have hgood := (hZ_spec dz.1 hd).2 dz.2 hz
            rw [Finset.card_product, Nat.cast_mul, sq]
            exact mul_le_mul hgood.1 hgood.2 (by positivity) (Nat.cast_nonneg _)
    have hcomb := (mul_le_mul_of_nonneg_right hT1_card (sq_nonneg _)).trans hstep
    have halg : (D.card : ℝ) * ((δ / 4) * N) * ((δ ^ 2 / 32) * N) ^ 2 =
        (D.card : ℝ) * (δ ^ 5 / 4096) * N ^ 3 := by ring
    linarith
  let φ : (Σ _ : (Σ _ : G, G), G × G) → (G × G) × (G × G) :=
    fun t => ((a_d t.1.1 + t.2.1, t.1.2 + t.2.1), (t.1.2 + t.2.2, b_d t.1.1 + t.2.2))
  have hT2_upper : (T2.card : ℝ) ≤ (P.card : ℝ) ^ 4 := by
    have hcard_le : T2.card ≤ ((P ×ˢ P) ×ˢ (P ×ˢ P)).card := by
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro t ht
        rcases Finset.mem_sigma.mp ht with ⟨_, ht2⟩
        rcases Finset.mem_product.mp ht2 with ⟨hy1, hy2⟩
        rcases Finset.mem_inter.mp hy1 with ⟨hy1a, hy1z⟩
        rcases Finset.mem_inter.mp hy2 with ⟨hy2b, hy2z⟩
        have hp1 : a_d t.1.1 + t.2.1 ∈ P := hEP _ (Finset.mem_filter.mp hy1a).2
        have hp2 : t.1.2 + t.2.1 ∈ P := hEP _ (Finset.mem_filter.mp hy1z).2
        have hp3 : t.1.2 + t.2.2 ∈ P := hEP _ (Finset.mem_filter.mp hy2z).2
        have hp4 : b_d t.1.1 + t.2.2 ∈ P := hEP _ (Finset.mem_filter.mp hy2b).2
        exact Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, Finset.mem_product.mpr ⟨hp3, hp4⟩⟩
      · intro t ht t' ht' hφ
        have hd : t.1.1 ∈ D := (Finset.mem_sigma.mp (Finset.mem_sigma.mp ht).1).1
        have hd' : t'.1.1 ∈ D := (Finset.mem_sigma.mp (Finset.mem_sigma.mp ht').1).1
        have h1 : a_d t.1.1 + t.2.1 = a_d t'.1.1 + t'.2.1 := congrArg (fun x => x.1.1) hφ
        have h2 : t.1.2 + t.2.1 = t'.1.2 + t'.2.1 := congrArg (fun x => x.1.2) hφ
        have h3 : t.1.2 + t.2.2 = t'.1.2 + t'.2.2 := congrArg (fun x => x.2.1) hφ
        have h4 : b_d t.1.1 + t.2.2 = b_d t'.1.1 + t'.2.2 := congrArg (fun x => x.2.2) hφ
        have hdeq : t.1.1 = t'.1.1 := by
          have hab1 := (hab_spec t.1.1 hd).2.2
          have hab2 := (hab_spec t'.1.1 hd').2.2
          calc t.1.1 = a_d t.1.1 - b_d t.1.1 := hab1.symm
            _ = (a_d t.1.1 + t.2.1) - (t.1.2 + t.2.1) + (t.1.2 + t.2.2) -
                  (b_d t.1.1 + t.2.2) := by abel
            _ = (a_d t'.1.1 + t'.2.1) - (t'.1.2 + t'.2.1) + (t'.1.2 + t'.2.2) -
                  (b_d t'.1.1 + t'.2.2) := by rw [h1, h2, h3, h4]
            _ = a_d t'.1.1 - b_d t'.1.1 := by abel
            _ = t'.1.1 := hab2
        have hy1eq : t.2.1 = t'.2.1 := by
          rw [hdeq] at h1
          exact add_left_cancel h1
        have hzeq : t.1.2 = t'.1.2 := by
          rw [hy1eq] at h2
          exact add_right_cancel h2
        have hy2eq : t.2.2 = t'.2.2 := by
          rw [hzeq] at h3
          exact add_left_cancel h3
        rcases t with ⟨⟨d, z⟩, ⟨y₁, y₂⟩⟩
        rcases t' with ⟨⟨d', z'⟩, ⟨y₁', y₂'⟩⟩
        dsimp only at hdeq hzeq hy1eq hy2eq
        subst hdeq; subst hzeq; subst hy1eq; subst hy2eq
        rfl
    have hP4 : (((P ×ˢ P) ×ˢ (P ×ˢ P)).card : ℝ) = (P.card : ℝ) ^ 4 := by
      simp only [Finset.card_product, Nat.cast_mul]
      ring
    rw [← hP4]
    exact_mod_cast hcard_le
  have hP4_bound : (P.card : ℝ) ^ 4 ≤ (N / δ) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hP_card 4
  have hchain : (D.card : ℝ) * (δ ^ 5 / 4096) * N ^ 3 ≤ (N / δ) ^ 4 :=
    hT2_lower.trans (hT2_upper.trans hP4_bound)
  have hfac_pos : 0 < (δ ^ 5 / 4096) * N ^ 3 := by positivity
  refine le_of_mul_le_mul_right ?_ hfac_pos
  have hrhs : (4096 / δ ^ 9) * N * ((δ ^ 5 / 4096) * N ^ 3) = (N / δ) ^ 4 := by
    have hδ_ne : δ ≠ 0 := hδ_pos.ne'
    field_simp
  rw [hrhs]
  linarith

/-- Elementary Balog-Szemeredi-Gowers theorem: large additive energy in any `AddCommGroup`
yields a dense subset `A' ⊆ A` with small difference set `|A' - A'|`. -/
lemma bsg_small_diff :
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (c : ℝ),
      A.Nonempty → 0 < c → c ≤ 1 →
      c * (A.card : ℝ) ^ 3 ≤
        ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
          (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) →
      ∃ A' : Finset G, A' ⊆ A ∧
        (c / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
        (((A' ×ˢ A').image (fun q => q.1 - q.2)).card : ℝ) ≤
          ((2 : ℝ) ^ 24 / c ^ 10) * (A'.card : ℝ) := by
  intro G _ _ A c hA_ne hc_pos _ hE_A
  obtain ⟨P, E, hE_sub, hEP, hP_card, hE_card⟩ := bsg_popular_edges A hA_ne hc_pos hE_A
  have hδ_pos : 0 < c / 2 := by positivity
  obtain ⟨A', hA'_sub, hA'_card', hbridges⟩ :=
    bsg_good_subset A E hA_ne hδ_pos hE_sub hE_card
  have hA'_card : (c / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) := by linarith
  have hDN := bsg_path_count A P A' E hA_ne hδ_pos hEP hP_card hbridges
  have hN_le : (A.card : ℝ) ≤ (8 / c) * (A'.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hA'_card (by positivity : (0 : ℝ) ≤ 8 / c)
    have heq : (8 / c) * ((c / 8) * (A.card : ℝ)) = (A.card : ℝ) := by
      have hc_ne : c ≠ 0 := hc_pos.ne'
      field_simp
    rwa [heq] at hmul
  have hconst : (4096 / (c / 2) ^ 9) * (8 / c) = (2 : ℝ) ^ 24 / c ^ 10 := by
    have hc_ne : c ≠ 0 := hc_pos.ne'
    field_simp
    ring
  refine ⟨A', hA'_sub, hA'_card, ?_⟩
  calc (((A' ×ˢ A').image (fun q => q.1 - q.2)).card : ℝ)
      ≤ (4096 / (c / 2) ^ 9) * (A.card : ℝ) := hDN
    _ ≤ (4096 / (c / 2) ^ 9) * ((8 / c) * (A'.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hN_le (by positivity)
    _ = ((4096 / (c / 2) ^ 9) * (8 / c)) * (A'.card : ℝ) := by ring
    _ = ((2 : ℝ) ^ 24 / c ^ 10) * (A'.card : ℝ) := by rw [hconst]

/-- Balog-Szemeredi-Gowers + Plunnecke-Ruzsa bound on `|(A' + A') - (A' + A')|`
in any `AddCommGroup`. -/
lemma bsg_pluennecke_2A_sub_2A :
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (c : ℝ),
      A.Nonempty → 0 < c → c ≤ 1 →
      c * (A.card : ℝ) ^ 3 ≤
        ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
          (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) →
      ∃ A' : Finset G, A' ⊆ A ∧
        (c / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
        ((((A' ×ˢ A').image (fun q => q.1 + q.2) ×ˢ
          (A' ×ˢ A').image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2)).card : ℝ) ≤
          ((2 : ℝ) ^ 96 / c ^ 40) * (A'.card : ℝ) := by
  intro G _ _ A c hA_ne hc_pos hc_le hE_A
  obtain ⟨A', hA'_sub, hA'_card, hdiff⟩ := bsg_small_diff G A c hA_ne hc_pos hc_le hE_A
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA_ne
  have hA'_pos : (0 : ℝ) < (A'.card : ℝ) := lt_of_lt_of_le (by positivity) hA'_card
  have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by exact_mod_cast hA'_pos)
  have hsub_eq : A' - A' = (A' ×ˢ A').image (fun q => q.1 - q.2) := by
    ext x
    simp only [Finset.mem_sub, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  have hadd_eq : A' + A' = (A' ×ˢ A').image (fun q => q.1 + q.2) := by
    ext x
    simp only [Finset.mem_add, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  have h2A_eq : (2 : ℕ) • A' = A' + A' := two_nsmul A'
  have h4A_eq : (2 : ℕ) • A' - (2 : ℕ) • A' =
      ((A' ×ˢ A').image (fun q => q.1 + q.2) ×ˢ
        (A' ×ˢ A').image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2) := by
    rw [h2A_eq, hadd_eq]
    ext x
    simp only [Finset.mem_sub, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨u, v, ⟨hu, hv⟩, rfl⟩
    · rintro ⟨u, v, ⟨hu, hv⟩, rfl⟩; exact ⟨u, hu, v, hv, rfl⟩
  have hprQ := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hA'_ne A' 2 2
  have hprR : (((2 : ℕ) • A' - (2 : ℕ) • A').card : ℝ) ≤
      (((A' - A').card : ℝ) / (A'.card : ℝ)) ^ 4 * (A'.card : ℝ) := by
    have hcast := (NNRat.cast_le (K := ℝ)).mpr hprQ
    simpa only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] using hcast
  have hratio : ((A' - A').card : ℝ) / (A'.card : ℝ) ≤ (2 : ℝ) ^ 24 / c ^ 10 := by
    rw [hsub_eq, div_le_iff₀ hA'_pos]
    exact hdiff
  have h4A_bound : ((((A' ×ˢ A').image (fun q => q.1 + q.2) ×ˢ
        (A' ×ˢ A').image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2)).card : ℝ) ≤
      ((2 : ℝ) ^ 96 / c ^ 40) * (A'.card : ℝ) := by
    rw [← h4A_eq]
    have hpow : (((A' - A').card : ℝ) / (A'.card : ℝ)) ^ 4 ≤ ((2 : ℝ) ^ 24 / c ^ 10) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hratio 4
    have hconst : ((2 : ℝ) ^ 24 / c ^ 10) ^ 4 = (2 : ℝ) ^ 96 / c ^ 40 := by
      rw [div_pow, ← pow_mul, ← pow_mul]
    calc (((2 : ℕ) • A' - (2 : ℕ) • A').card : ℝ)
        ≤ (((A' - A').card : ℝ) / (A'.card : ℝ)) ^ 4 * (A'.card : ℝ) := hprR
      _ ≤ ((2 : ℝ) ^ 24 / c ^ 10) ^ 4 * (A'.card : ℝ) :=
          mul_le_mul_of_nonneg_right hpow hA'_pos.le
      _ = ((2 : ℝ) ^ 96 / c ^ 40) * (A'.card : ℝ) := by rw [hconst]
  exact ⟨A', hA'_sub, hA'_card, h4A_bound⟩

/-- Additive energy of the graph `{(h, ξ h) | h ∈ H₀}` equals the count of simultaneous
additive quadruples on `H₀` and `ξ`. -/
lemma graph_additive_energy_eq {p : ℕ} (H₀ : Finset (ZMod p)) (ξ : ZMod p → ZMod p) :
    let G₀ : Finset (ZMod p × ZMod p) := H₀.image (fun h => (h, ξ h))
    (((H₀ ×ˢ H₀) ×ˢ (H₀ ×ˢ H₀)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧
        ξ q.1.1 + ξ q.1.2 = ξ q.2.1 + ξ q.2.2)).card =
    (((G₀ ×ˢ G₀) ×ˢ (G₀ ×ˢ G₀)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
  intro G₀
  refine Finset.card_bij
    (fun q _ => (((q.1.1, ξ q.1.1), (q.1.2, ξ q.1.2)), ((q.2.1, ξ q.2.1), (q.2.2, ξ q.2.2))))
    ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
    rcases hq with ⟨⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩, hadd, hξadd⟩
    refine ⟨⟨⟨Finset.mem_image_of_mem _ h11, Finset.mem_image_of_mem _ h12⟩,
      ⟨Finset.mem_image_of_mem _ h21, Finset.mem_image_of_mem _ h22⟩⟩, ?_⟩
    exact Prod.ext hadd hξadd
  · intro q₁ _ q₂ _ heq
    rcases q₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
    rcases q₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩, ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩⟩
    rfl
  · intro ⟨⟨u1, u2⟩, ⟨v1, v2⟩⟩ hr
    simp only [Finset.mem_filter, Finset.mem_product] at hr
    rcases hr with ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hadd⟩
    rcases Finset.mem_image.mp hu1 with ⟨h1, hh1, rfl⟩
    rcases Finset.mem_image.mp hu2 with ⟨h2, hh2, rfl⟩
    rcases Finset.mem_image.mp hv1 with ⟨h3, hh3, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨h4, hh4, rfl⟩
    refine ⟨((h1, h2), (h3, h4)), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨⟨hh1, hh2⟩, ⟨hh3, hh4⟩⟩, congrArg Prod.fst hadd, congrArg Prod.snd hadd⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R1.H2 := by
  intro hH1 hH2 hH3
  obtain ⟨c, ε, hc, hε0, hε1, hEv⟩ := hH1
  refine ⟨c, ε, hc, hε0, hε1, hEv.mono fun p hp => ?_⟩
  intro _ A α f hA_dense hξ_ex
  set η : ℝ := (α ^ 4 / 8) ^ 8
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := lt_trans (by positivity) hA_dense
  have hα_pos : 0 < α := div_pos hA_pos hp_pos
  have hα_le : α ≤ 1 := by
    rw [show α = (A.card : ℝ) / (p : ℝ) from rfl, div_le_one hp_pos]
    have hle : A.card ≤ p := by
      calc A.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ A
        _ = p := by simp
    exact_mod_cast hle
  have hf_bd : ∀ x : ZMod p, |f x| ≤ 1 := by
    intro x
    dsimp only [f]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 := by
    have hα4 : α ^ 4 ≤ 1 := pow_le_one₀ hα_pos.le hα_le
    have h1 : α ^ 4 / 8 ≤ 1 := by linarith
    exact pow_le_one₀ (by positivity) h1
  obtain ⟨ξ, hξ⟩ := hξ_ex
  have hξ' : η * (p : ℝ) ^ 3 ≤
      ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
    have hmul : η * (p : ℝ) ^ 3 = (p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 := by ring
    rw [hmul]
    exact hξ
  obtain ⟨H₀, hH₀_spec, hH₀_card, hH₀_energy⟩ := hH2 p f ξ η hf_bd hη_pos hξ'
  set G₀ : Finset (ZMod p × ZMod p) := H₀.image (fun h => (h, ξ h))
  have hφ_inj : Function.Injective (fun h : ZMod p => (h, ξ h)) := fun _ _ h => (Prod.mk.inj h).1
  have hG₀_card : G₀.card = H₀.card := Finset.card_image_of_injective H₀ hφ_inj
  have hG₀_card_le : (G₀.card : ℝ) ≤ (p : ℝ) := by
    rw [hG₀_card]
    have hle : H₀.card ≤ p := by
      calc H₀.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ H₀
        _ = p := by simp
    exact_mod_cast hle
  have hG₀_pos : (0 : ℝ) < (G₀.card : ℝ) := by
    rw [hG₀_card]
    exact lt_of_lt_of_le (by positivity) hH₀_card
  have hG₀_ne : G₀.Nonempty := Finset.card_pos.mp (by exact_mod_cast hG₀_pos)
  have hE_eq :
      ((((H₀ ×ˢ H₀) ×ˢ (H₀ ×ˢ H₀)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧
          ξ q.1.1 + ξ q.1.2 = ξ q.2.1 + ξ q.2.2)).card : ℝ) =
      ((((G₀ ×ˢ G₀) ×ˢ (G₀ ×ˢ G₀)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
    exact_mod_cast graph_additive_energy_eq H₀ ξ
  set c₀ : ℝ := η ^ 4 / 16
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_le : c₀ ≤ 1 := by
    have hη4 : η ^ 4 ≤ 1 := pow_le_one₀ hη_pos.le hη_le
    dsimp only [c₀]
    linarith
  have hE_G₀ : c₀ * (G₀.card : ℝ) ^ 3 ≤
      ((((G₀ ×ˢ G₀) ×ˢ (G₀ ×ˢ G₀)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
    rw [← hE_eq]
    have hpow : (G₀.card : ℝ) ^ 3 ≤ (p : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hG₀_card_le 3
    calc c₀ * (G₀.card : ℝ) ^ 3
        ≤ c₀ * (p : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hpow hc₀_pos.le
      _ ≤ _ := hH₀_energy
  obtain ⟨A', hA'_sub, hA'_card, hA'_4⟩ :=
    bsg_pluennecke_2A_sub_2A (ZMod p × ZMod p) G₀ c₀ hG₀_ne hc₀_pos hc₀_le hE_G₀
  set H' : Finset (ZMod p) := A'.image Prod.fst
  have hH'_sub : H' ⊆ H₀ := by
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨u, huA', rfl⟩
    rcases Finset.mem_image.mp (hA'_sub huA') with ⟨x, hxH₀, hxu⟩
    have h1 : x = u.1 := congrArg Prod.fst hxu
    rwa [← h1]
  have hG'_eq : H'.image (fun h => (h, ξ h)) = A' := by
    ext u
    constructor
    · intro hu
      rcases Finset.mem_image.mp hu with ⟨h, hhH', rfl⟩
      rcases Finset.mem_image.mp hhH' with ⟨v, hvA', hv1⟩
      rcases Finset.mem_image.mp (hA'_sub hvA') with ⟨x, _, hxv⟩
      have hx1 : x = v.1 := congrArg Prod.fst hxv
      have hv_eq : (h, ξ h) = v := by
        rw [← hv1, ← hx1]
        exact hxv
      rwa [hv_eq]
    · intro huA'
      rcases Finset.mem_image.mp (hA'_sub huA') with ⟨x, _, hxu⟩
      have hx1 : x = u.1 := congrArg Prod.fst hxu
      refine Finset.mem_image.mpr ⟨u.1, Finset.mem_image_of_mem Prod.fst huA', ?_⟩
      rw [← hx1]
      exact hxu
  have hH'_card_eq : H'.card = A'.card := by
    rw [← hG'_eq, Finset.card_image_of_injective H' hφ_inj]
  have hH'_card : (η ^ 5 / 256) * (p : ℝ) ≤ (H'.card : ℝ) := by
    rw [hH'_card_eq]
    have hG₀_lo : (η / 2) * (p : ℝ) ≤ (G₀.card : ℝ) := by
      rw [hG₀_card]
      exact hH₀_card
    calc (η ^ 5 / 256) * (p : ℝ)
        = (c₀ / 8) * ((η / 2) * (p : ℝ)) := by dsimp only [c₀]; ring
      _ ≤ (c₀ / 8) * (G₀.card : ℝ) := mul_le_mul_of_nonneg_left hG₀_lo (by positivity)
      _ ≤ (A'.card : ℝ) := hA'_card
  have hH'_pos : (0 : ℝ) < (H'.card : ℝ) := lt_of_lt_of_le (by positivity) hH'_card
  have hH'_ne : H'.Nonempty := Finset.card_pos.mp (by exact_mod_cast hH'_pos)
  have hG'_4 :
      let G' : Finset (ZMod p × ZMod p) := H'.image (fun h => (h, ξ h))
      ((((G' ×ˢ G').image (fun q => q.1 + q.2) ×ˢ
        (G' ×ˢ G').image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2)).card : ℝ) ≤
        ((2 : ℝ) ^ 256 / η ^ 160) * (G'.card : ℝ) := by
    dsimp only
    rw [hG'_eq]
    have hconst : (2 : ℝ) ^ 96 / c₀ ^ 40 = (2 : ℝ) ^ 256 / η ^ 160 := by
      dsimp only [c₀]
      have hη_ne : η ≠ 0 := hη_pos.ne'
      field_simp
      ring
    rwa [hconst] at hA'_4
  obtain ⟨Λ, hΛ_card, hΛ_bog, hΛ_bohr⟩ := hH3 p H' hH'_ne
  have hΛ_card' : (Λ.card : ℝ) ≤ 65536 / η ^ 10 := by
    have hsq_lo : ((η ^ 5 / 256) * (p : ℝ)) ^ 2 ≤ (H'.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hH'_card 2
    have hdiv : (p : ℝ) ^ 2 / (H'.card : ℝ) ^ 2 ≤
        (p : ℝ) ^ 2 / ((η ^ 5 / 256) * (p : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsq_lo
    have hsimp : (p : ℝ) ^ 2 / ((η ^ 5 / 256) * (p : ℝ)) ^ 2 = 65536 / η ^ 10 := by
      have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
      have hη_ne : η ≠ 0 := hη_pos.ne'
      field_simp
      ring
    exact hΛ_card.trans (hdiv.trans_eq hsimp)
  have hH'_spec : ∀ h ∈ H', (η / 2) * (p : ℝ) ^ 2 ≤
      ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 :=
    fun h hh => hH₀_spec h (hH'_sub hh)
  exact hp A hA_dense ⟨H', ξ, Λ, hH'_spec, hH'_card, hG'_4, hΛ_card', hΛ_bog, hΛ_bohr⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R1_H2_R1
