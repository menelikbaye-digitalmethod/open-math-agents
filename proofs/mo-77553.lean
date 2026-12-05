import OMAStatements.S_mo_77553
import Mathlib

open CategoryTheory OMA.S_mo_77553

theorem OMA.solution : type_of% @OMA.S_mo_77553.main := by
  classical
  intro X
  have arr (p q : Condition X) : Nonempty (p ⟶ q) ↔ p.val ⊆ q.val :=
    ⟨fun ⟨f⟩ => leOfHom f, fun h => ⟨homOfLE h⟩⟩
  have hf (F : Set (Condition X)) : ArrowFilter F ↔
      F.Nonempty ∧
      (∀ ⦃p q : Condition X⦄, p.val ⊆ q.val → p ∈ F → q ∈ F) ∧
      (∀ ⦃p q : Condition X⦄, p ∈ F → q ∈ F →
        ∃ r ∈ F, r.val ⊆ p.val ∧ r.val ⊆ q.val) := by
    constructor
    · rintro ⟨hne, hup, href⟩
      refine ⟨hne, ?_, ?_⟩
      · intro p q h hp
        exact hup (homOfLE h) hp
      · intro p q hp hq
        obtain ⟨r, hr, e₁, e₂⟩ := href hp hq
        exact ⟨r, hr, (arr r p).mp e₁, (arr r q).mp e₂⟩
    · rintro ⟨hne, hup, href⟩
      refine ⟨hne, ?_, ?_⟩
      · intro p q f hp
        exact hup (leOfHom f) hp
      · intro p q hp hq
        obtain ⟨r, hr, e₁, e₂⟩ := href hp hq
        exact ⟨r, hr, (arr r p).mpr e₁, (arr r q).mpr e₂⟩
  have hd (D : Set (Condition X)) : ArrowDense D ↔
      ∀ p : Condition X, ∃ q ∈ D, q.val ⊆ p.val := by
    constructor
    · intro h p
      obtain ⟨q, hq, e⟩ := h p
      exact ⟨q, hq, (arr q p).mp e⟩
    · intro h p
      obtain ⟨q, hq, e⟩ := h p
      exact ⟨q, hq, (arr q p).mpr e⟩
  refine ⟨hf, hd, ?_⟩
  intro D hD p
  choose next hmem hle using fun n => (hd (D n)).mp (hD n)
  let c : ℕ → Condition X := fun n => Nat.rec p (fun i q => next i q) n
  have step (n : ℕ) : c (n+1) ≤ c n := hle n (c n)
  have anti : Antitone c := antitone_nat_of_succ_le step
  let F : Set (Condition X) := {q | ∃ n, c n ≤ q}
  have hp : p ∈ F := ⟨0, le_rfl⟩
  refine ⟨F, hp, (hf F).mpr ⟨⟨p, hp⟩, ?_, ?_⟩, ?_⟩
  · intro a b hab ha
    obtain ⟨n, hn⟩ := ha
    exact ⟨n, le_trans hn (show a ≤ b from hab)⟩
  · intro a b ha hb
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    let k := max i j
    exact ⟨c k, ⟨k, le_rfl⟩, le_trans (anti (le_max_left i j)) hi,
      le_trans (anti (le_max_right i j)) hj⟩
  · rintro E ⟨n, rfl⟩
    exact ⟨c (n+1), ⟨⟨n+1, le_rfl⟩, hmem n (c n)⟩⟩
