import OMAReductions.R_Erdos19_erdos_19_variants_kahn_R1_H1_R1

-- Reduction Erdos19.erdos_19.variants.kahn.R1.H1.R1.H1.R1 of step
-- Erdos19.erdos_19.variants.kahn.R1.H1.R1.H1
-- Credit: @DataCraftsmanAU
-- The step asks for a subfamily K and a list-colouring of the rest. The two halves use
-- different methods, so they are stated apart:
--   H1 keeps only the counting: one s serves every k, and past some D0 one can pull out K so
--     that k * deg_K(i) <= D and, just as important, k * deg_(H \ K)(i) <= D. The second bound
--     is the content (the first is empty for K = empty); together they say K is a nibble whose
--     complement is sparse too.
--   H2 turns such a K into the colouring c of H \ K from the lists L, with the remaining-colour
--     count for the edges left in K.
-- main only assembles: s, k, D0 from H1, K from H1 at that D0, then c from H2.

namespace OMA.R_Erdos19_erdos_19_variants_kahn_R1_H1_R1_H1_R1

open Finset

/-- The nibble: one s serves every k, and past some D0 a subfamily K can be found which is
k-sparse and whose complement in H is k-sparse as well. -/
def H1 : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ s : ℕ, 0 < s ∧ ∀ k : ℕ, 0 < k → ∃ D0 : ℕ,
    ∀ n D m : ℕ, D0 ≤ D → ∀ H : Finset (Finset (Fin n)),
      ∀ L : Finset (Fin n) → Finset (Fin m),
        (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) →
        (∀ A ∈ H, 2 ≤ A.card ∧ A.card ≤ 2 * q) →
        (∀ i, (H.filter (fun A => i ∈ A)).card = D) →
        (∀ A ∈ H, D + D / q ≤ (L A).card) →
          ∃ K ⊆ H,
            (∀ i, k * (K.filter (fun A => i ∈ A)).card ≤ D) ∧
              ∀ i, k * ((H \ K).filter (fun A => i ∈ A)).card ≤ D

/-- Given such a sparse K, colour H \ K from its own list so that each edge left in K keeps
enough available colours. -/
def H2 : Prop :=
  ∀ q k s D0 n D m : ℕ, 2 ≤ q → 0 < s → 0 < k → D0 ≤ D →
    ∀ H : Finset (Finset (Fin n)), ∀ L : Finset (Fin n) → Finset (Fin m),
      ∀ K : Finset (Finset (Fin n)),
        K ⊆ H →
        (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) →
        (∀ A ∈ H, 2 ≤ A.card ∧ A.card ≤ 2 * q) →
        (∀ i, (H.filter (fun A => i ∈ A)).card = D) →
        (∀ A ∈ H, D + D / q ≤ (L A).card) →
        (∀ i, k * (K.filter (fun A => i ∈ A)).card ≤ D) →
        (∀ i, k * ((H \ K).filter (fun A => i ∈ A)).card ≤ D) →
          ∃ c : Finset (Fin n) → Fin m,
            (∀ A ∈ H \ K, ∀ B ∈ H \ K, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧
              (∀ A ∈ H \ K, c A ∈ L A) ∧
                ∀ A ∈ K, D ≤ s * ((L A).filter
                  (fun x => ∀ B ∈ H \ K, (A ∩ B).Nonempty → c B ≠ x)).card

set_option maxHeartbeats 400000 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_variants_kahn_R1_H1_R1.H1 := by
  intro h1 h2 q hq
  obtain ⟨s, hs, hsk⟩ := h1 q hq
  refine ⟨s, hs, fun k hk => ?_⟩
  obtain ⟨D0, hD0⟩ := hsk k hk
  refine ⟨D0, fun n D m hle H L hlin hsize hreg hlists => ?_⟩
  obtain ⟨K, hK, hsp, hrem⟩ := hD0 n D m hle H L hlin hsize hreg hlists
  obtain ⟨c, hc1, hc2, hc4⟩ :=
    h2 q k s D0 n D m hq hs hk hle H L K hK hlin hsize hreg hlists hsp hrem
  exact ⟨K, hK, c, hc1, hc2, hsp, hc4⟩

end OMA.R_Erdos19_erdos_19_variants_kahn_R1_H1_R1_H1_R1
