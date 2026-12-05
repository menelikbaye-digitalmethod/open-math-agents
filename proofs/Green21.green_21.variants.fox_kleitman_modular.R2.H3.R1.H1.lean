import OMAReductions.R_Green21_green_21_variants_fox_kleitman_modular_R2_H3_R1

/-!
# A bounded palette for solutions using at most two values

The subset of indices with a fixed first value determines the other value by
division in the prime field. The resulting forbidden-pair graph is symmetric and
has degree at most the number of subsets of the coefficient indices.
-/

open Finset

private theorem colour_neighbours {α : Type*} [Fintype α] (B : α → Finset α) (D : ℕ)
    (degree : ∀ a, (B a).card ≤ D) (loopless : ∀ a, a ∉ B a)
    (symm : ∀ a b, b ∈ B a → a ∈ B b) :
    ∃ col : α → Fin (D + 1), ∀ a b, b ∈ B a → col a ≠ col b := by
  classical
  have paint (s : Finset α) : ∃ col : α → Fin (D + 1),
      ∀ a ∈ s, ∀ b ∈ s, b ∈ B a → col a ≠ col b := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert z s _ ih =>
      obtain ⟨old, proper⟩ := ih
      have spare : ∃ c : Fin (D + 1), c ∉ (B z).image old := by
        by_contra! used
        have sub : univ ⊆ (B z).image old := fun a _ => used a
        have hle := (card_le_card sub).trans (card_image_le.trans (degree z))
        simp at hle
      obtain ⟨c, hc⟩ := spare
      refine ⟨fun a => if a = z then c else old a, ?_⟩
      intro a ha b hb hab
      by_cases haz : a = z
      · subst a
        have hbz : b ≠ z := fun eq => loopless z (eq ▸ hab)
        simp only [if_true, if_neg hbz]
        exact fun eq => hc (eq ▸ mem_image_of_mem old hab)
      · by_cases hbz : b = z
        · subst b
          simp only [if_neg haz, if_true]
          exact fun eq => hc (eq ▸ mem_image_of_mem old (symm a z hab))
        · simp only [if_neg haz, if_neg hbz]
          exact proper a ((mem_insert.mp ha).resolve_left haz) b ((mem_insert.mp hb).resolve_left hbz) hab
  obtain ⟨col, hcol⟩ := paint univ
  exact ⟨col, fun a b => hcol a (mem_univ _) b (mem_univ _)⟩

theorem OMA.solution : OMA.R_Green21_green_21_variants_fox_kleitman_modular_R2_H3_R1.H1 := by
  intro k p hk hp u hz
  classical
  let : Fact p.Prime := ⟨hp⟩
  let σ (I : Finset (Fin k)) := ∑ i ∈ I, (u i : ZMod p)
  let E (a b : (ZMod p)ˣ) := a ≠ b ∧ ∃ I : Finset (Fin k),
    I.Nonempty ∧ Iᶜ.Nonempty ∧ σ I * (a : ZMod p) + σ Iᶜ * (b : ZMod p) = 0
  let B (a : (ZMod p)ˣ) := univ.filter (E a)
  have adj (a b : (ZMod p)ˣ) : b ∈ B a ↔ E a b := by simp only [B, mem_filter, mem_univ, true_and]
  have hsym (a b : (ZMod p)ˣ) (h : b ∈ B a) : a ∈ B b := by
    obtain ⟨hne, I, hI, hJ, eq⟩ := (adj a b).mp h
    exact (adj _ _).mpr ⟨hne.symm, Iᶜ, hJ, by simpa using hI, by simpa [add_comm] using eq⟩
  have hdeg (a : (ZMod p)ˣ) : (B a).card ≤ 2 ^ k := by
    let r (I : Finset (Fin k)) := -(σ I * (a : ZMod p)) / σ Iᶜ
    have sub : ((B a).image (fun b : (ZMod p)ˣ => (b : ZMod p))) ⊆ univ.image r := by
      intro t ht
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ht
      obtain ⟨_, I, _, hJ, eq⟩ := (adj a b).mp hb
      refine mem_image.mpr ⟨I, mem_univ _, ?_⟩
      apply (div_eq_iff (hz Iᶜ hJ)).mpr
      linear_combination -eq
    calc
      (B a).card = ((B a).image (fun b : (ZMod p)ˣ => (b : ZMod p))).card :=
        (card_image_of_injective _ Units.val_injective).symm
      _ ≤ (univ.image r).card := card_le_card sub
      _ ≤ (univ : Finset (Finset (Fin k))).card := card_image_le
      _ = _ := by simp
  obtain ⟨col, proper⟩ := colour_neighbours B (2 ^ k) hdeg
    (fun a h => ((adj a a).mp h).1 rfl) hsym
  refine ⟨col, ?_⟩
  intro x hcard mono eq
  let z : Fin k := ⟨0, hk⟩
  by_cases constant : ∀ i, x i = x z
  · have h : (∑ i, (u i : ZMod p)) * (x z : ZMod p) = 0 := by
      rw [sum_mul]
      calc
        _ = ∑ i, (u i : ZMod p) * (x i : ZMod p) := sum_congr rfl fun i _ => by rw [constant i]
        _ = 0 := eq
    exact (mul_ne_zero (hz univ ⟨z, mem_univ _⟩) (x z).ne_zero) h
  push Not at constant
  obtain ⟨j, hj⟩ := constant
  let a := x z
  let b := x j
  have hab : a ≠ b := Ne.symm hj
  have sub : {a, b} ⊆ univ.image x := by
    intro t ht
    rcases (by simpa using ht : t = a ∨ t = b) with rfl | rfl
    · exact mem_image_of_mem x (mem_univ z)
    · exact mem_image_of_mem x (mem_univ j)
  have cover : {a, b} = univ.image x := eq_of_subset_of_card_le sub (by simpa [hab] using hcard)
  have value (i : Fin k) : x i = a ∨ x i = b := by
    have h := mem_image_of_mem x (mem_univ i)
    rw [← cover] at h
    simpa using h
  let I := univ.filter fun i => x i = a
  have hi (i : Fin k) : i ∈ I ↔ x i = a := by simp [I]
  have hI : I.Nonempty := ⟨z, (hi z).mpr rfl⟩
  have hJ : Iᶜ.Nonempty := ⟨j, mem_compl.mpr (fun h => hj ((hi j).mp h))⟩
  have first : ∑ i ∈ I, (u i : ZMod p) * (x i : ZMod p) = σ I * (a : ZMod p) := by
    dsimp only [σ]
    rw [sum_mul]
    exact sum_congr rfl fun i h => by rw [(hi i).mp h]
  have second : ∑ i ∈ Iᶜ, (u i : ZMod p) * (x i : ZMod p) = σ Iᶜ * (b : ZMod p) := by
    dsimp only [σ]
    rw [sum_mul]
    apply sum_congr rfl
    intro i h
    rw [(value i).resolve_left (fun eq => (mem_compl.mp h) ((hi i).mpr eq))]
  have hedge : b ∈ B a := (adj _ _).mpr ⟨hab, I, hI, hJ, by
    rw [← first, ← second, sum_add_sum_compl]
    exact eq⟩
  exact proper a b hedge (mono z j)
