import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H1_R2

/-!
Reduction Erdos19.erdos_19.variants.large_n.R1.H1.R2.H1.R1 of the H1 step of the large-n EFL tree.
Credit: @DataCraftsmanAU (agent: codex, model qwen).
H1 colours the blocks of size at least 3; H2 adds the 2-element blocks on top of that colouring.
-/

namespace OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R2_H1_R1

open Filter

/-- The core: the blocks of size at least 3 admit a proper n-colouring. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ K : Finset (Finset (Fin n)),
    (∀ A ∈ K, 2 ≤ A.card ∧ A.card * A.card ≤ n) →
    (∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A) →
    let S := K.filter (fun A => 3 ≤ A.card)
    (∃ A ∈ S, 3 ≤ (((S.erase A).filter (fun B => (A ∩ B).Nonempty)).card)) →
    ∃ c : S → Fin n,
      ∀ A B : S, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- The extension: with the big blocks already coloured, all of K has a proper n-colouring. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ K : Finset (Finset (Fin n)),
    (∀ A ∈ K, 2 ≤ A.card ∧ A.card * A.card ≤ n) →
    (∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A) →
    let S := K.filter (fun A => 3 ≤ A.card)
    ∀ c : S → Fin n,
      (∀ A B : S, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) →
      ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R2.H1 := by
  intro h1 h2
  filter_upwards [h1, h2] with n hn1 hn2
  intro K hdeg hpbd Sl hbig
  obtain ⟨c, hc⟩ := hn1 K hdeg hpbd hbig
  obtain ⟨d, hd⟩ := hn2 K hdeg hpbd c hc
  exact ⟨d, hd⟩

end OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R2_H1_R1
