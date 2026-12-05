import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

-- Reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1 of step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3
-- Credit: @paulogeyer

/-!
Uses order-reversing reflection `Fin.rev` on `Fin 16` (swapping `(6, 7, 8) ↔ (7, 8, 9)`
and `(6, 7, 9) ↔ (6, 8, 9)`) to normalize `g 6 7 8 = true ∧ g 7 8 9 = false`,
then splits `g 6 7 9 = g 6 8 9` into the all-true and all-false branches and splits each
further into two balanced subcases.
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1

/-- Normalized central packet `(T, T, T, F)` with `g 3 4 5 = false`. -/
def H1 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  (g 6 7 8 = true ∧ g 7 8 9 = false ∧ g 6 7 9 = true ∧ g 6 8 9 = true ∧ g 3 4 5 = false) →
  joined 4 4 ∨ joined 5 3

/-- Normalized central packet `(T, T, T, F)` with `g 3 4 5 = true`. -/
def H2 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  (g 6 7 8 = true ∧ g 7 8 9 = false ∧ g 6 7 9 = true ∧ g 6 8 9 = true ∧ g 3 4 5 = true) →
  joined 4 4 ∨ joined 5 3

/-- Normalized central packet `(T, F, F, F)` with `g 4 5 6 = false`. -/
def H3 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  (g 6 7 8 = true ∧ g 7 8 9 = false ∧ g 6 7 9 = false ∧ g 6 8 9 = false ∧ g 4 5 6 = false) →
  joined 4 4 ∨ joined 5 3

/-- Normalized central packet `(T, F, F, F)` with `g 4 5 6 = true`. -/
def H4 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  (g 6 7 8 = true ∧ g 7 8 9 = false ∧ g 6 7 9 = false ∧ g 6 8 9 = false ∧ g 4 5 6 = true) →
  joined 4 4 ∨ joined 5 3

lemma packet_rev (g : Fin 16 → Fin 16 → Fin 16 → Bool)
    (hp : ∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d)) :
    ∀ a b c d : Fin 16, a < b → b < c → c < d →
      (g c.rev b.rev a.rev = g d.rev b.rev a.rev ∧ g d.rev b.rev a.rev = g d.rev c.rev a.rev) ∨
      (g c.rev b.rev a.rev = g d.rev b.rev a.rev ∧ g d.rev c.rev a.rev = g d.rev c.rev b.rev) ∨
      (g d.rev b.rev a.rev = g d.rev c.rev a.rev ∧ g d.rev c.rev a.rev = g d.rev c.rev b.rev) := by
  intro a b c d ab bc cd
  have h := hp d.rev c.rev b.rev a.rev
    (Fin.rev_lt_rev.mpr cd) (Fin.rev_lt_rev.mpr bc) (Fin.rev_lt_rev.mpr ab)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (Or.inr ⟨h2.symm, h1.symm⟩)
  · exact Or.inr (Or.inl ⟨h2.symm, h1.symm⟩)
  · exact Or.inl ⟨h2.symm, h1.symm⟩

lemma mono_rev (g : Fin 16 → Fin 16 → Fin 16 → Bool) (t : Bool) (n : Nat)
    (h : ∃ S : Finset (Fin 16), S.card = n ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t) :
    ∃ S : Finset (Fin 16), S.card = n ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g c.rev b.rev a.rev = t := by
  obtain ⟨S, hcard, hS⟩ := h
  refine ⟨S.image Fin.rev, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ Fin.rev_injective, hcard]
  · intro a ha b hb c hc ab bc
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
    rw [Fin.rev_rev, Fin.rev_rev, Fin.rev_rev]
    exact hS c' hc' b' hb' a' ha' (Fin.rev_lt_rev.mp bc) (Fin.rev_lt_rev.mp ab)

lemma mono_of_rev (g : Fin 16 → Fin 16 → Fin 16 → Bool) (t : Bool) (n : Nat)
    (h : ∃ S : Finset (Fin 16), S.card = n ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g c.rev b.rev a.rev = t) :
    ∃ S : Finset (Fin 16), S.card = n ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t := by
  obtain ⟨S, hcard, hS⟩ := h
  refine ⟨S.image Fin.rev, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ Fin.rev_injective, hcard]
  · intro a ha b hb c hc ab bc
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
    have hres := hS c' hc' b' hb' a' ha' (Fin.rev_lt_rev.mp bc) (Fin.rev_lt_rev.mp ab)
    simpa [Fin.rev_rev] using hres

lemma joined_of_rev (g : Fin 16 → Fin 16 → Fin 16 → Bool) (n m : Nat)
    (h : ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
      lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
      (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c →
        (∀ x ∈ A, a < x → x < c → x = b) → g c.rev b.rev a.rev = false) ∧
      (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c →
        (∀ x ∈ B, a < x → x < c → x = b) → g c.rev b.rev a.rev = true) ∧
      A.card = n ∧ B.card = m) :
    ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
      lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
      (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c →
        (∀ x ∈ A, a < x → x < c → x = b) → g a b c = false) ∧
      (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c →
        (∀ x ∈ B, a < x → x < c → x = b) → g a b c = true) ∧
      A.card = n ∧ B.card = m := by
  obtain ⟨lo, hi, A, B, hlt, hloA, hloB, hhiA, hhiB, hbd, hcA, hcB, hA, hB⟩ := h
  refine ⟨hi.rev, lo.rev, A.image Fin.rev, B.image Fin.rev,
    Fin.rev_lt_rev.mpr hlt, Finset.mem_image_of_mem _ hhiA, Finset.mem_image_of_mem _ hhiB,
    Finset.mem_image_of_mem _ hloA, Finset.mem_image_of_mem _ hloB, ?_, ?_, ?_,
    by rw [Finset.card_image_of_injective _ Fin.rev_injective, hA],
    by rw [Finset.card_image_of_injective _ Fin.rev_injective, hB]⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxB
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxA
      obtain ⟨h1, h2⟩ := hbd y (Finset.mem_union_left _ hy)
      exact ⟨Fin.rev_le_rev.mpr h2, Fin.rev_le_rev.mpr h1⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxB
      obtain ⟨h1, h2⟩ := hbd y (Finset.mem_union_right _ hy)
      exact ⟨Fin.rev_le_rev.mpr h2, Fin.rev_le_rev.mpr h1⟩
  · intro a ha b hb c hc ab bc hmid
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
    have hmid' : ∀ x ∈ A, c' < x → x < a' → x = b' := by
      intro x hx hcx hxa
      have hx' := hmid x.rev (Finset.mem_image_of_mem _ hx)
        (Fin.rev_lt_rev.mpr hxa) (Fin.rev_lt_rev.mpr hcx)
      exact Fin.rev_injective hx'
    have hres := hcA c' hc' b' hb' a' ha' (Fin.rev_lt_rev.mp bc) (Fin.rev_lt_rev.mp ab) hmid'
    simpa [Fin.rev_rev] using hres
  · intro a ha b hb c hc ab bc hmid
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
    have hmid' : ∀ x ∈ B, c' < x → x < a' → x = b' := by
      intro x hx hcx hxa
      have hx' := hmid x.rev (Finset.mem_image_of_mem _ hx)
        (Fin.rev_lt_rev.mpr hxa) (Fin.rev_lt_rev.mpr hcx)
      exact Fin.rev_injective hx'
    have hres := hcB c' hc' b' hb' a' ha' (Fin.rev_lt_rev.mp bc) (Fin.rev_lt_rev.mp ab) hmid'
    simpa [Fin.rev_rev] using hres

lemma solve_oriented (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (g : Fin 16 → Fin 16 → Fin 16 → Bool)
    (hp : ∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d))
    (hnoT5 : ¬ ∃ S : Finset (Fin 16), S.card = 5 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = true)
    (hF5 : ∃ S : Finset (Fin 16), S.card = 5 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = false)
    (hnoF6 : ¬ ∃ S : Finset (Fin 16), S.card = 6 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = false)
    (h678 : g 6 7 8 = true) (h789 : g 7 8 9 = false) (heq : g 6 7 9 = g 6 8 9) :
    (∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
      lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
      (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c →
        (∀ x ∈ A, a < x → x < c → x = b) → g a b c = false) ∧
      (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c →
        (∀ x ∈ B, a < x → x < c → x = b) → g a b c = true) ∧
      A.card = 4 ∧ B.card = 4) ∨
    (∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
      lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
      (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c →
        (∀ x ∈ A, a < x → x < c → x = b) → g a b c = false) ∧
      (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c →
        (∀ x ∈ B, a < x → x < c → x = b) → g a b c = true) ∧
      A.card = 5 ∧ B.card = 3) := by
  cases h679 : g 6 7 9
  · have h689 : g 6 8 9 = false := heq.symm.trans h679
    cases h456 : g 4 5 6
    · exact h3 g hp hnoT5 hF5 hnoF6 ⟨h678, h789, h679, h689, h456⟩
    · exact h4 g hp hnoT5 hF5 hnoF6 ⟨h678, h789, h679, h689, h456⟩
  · have h689 : g 6 8 9 = true := heq.symm.trans h679
    cases h345 : g 3 4 5
    · exact h1 g hp hnoT5 hF5 hnoF6 ⟨h678, h789, h679, h689, h345⟩
    · exact h2 g hp hnoT5 hF5 hnoF6 ⟨h678, h789, h679, h689, h345⟩

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1.H3 := by
  intro h1 h2 h3 h4 g
  dsimp only
  intro hp hnoT5 hF5 hnoF6 ⟨hne, heq⟩
  cases h678 : g 6 7 8 <;> cases h789 : g 7 8 9
  · exact False.elim (hne (h678.trans h789.symm))
  · let q : Fin 16 → Fin 16 → Fin 16 → Bool := fun a b c => g c.rev b.rev a.rev
    have hq678 : q 6 7 8 = true := by simpa [q] using h789
    have hq789 : q 7 8 9 = false := by simpa [q] using h678
    have hqeq : q 6 7 9 = q 6 8 9 := by simpa [q] using heq.symm
    rcases solve_oriented h1 h2 h3 h4 q (packet_rev g hp)
        (fun h => hnoT5 (mono_of_rev g true 5 h))
        (mono_rev g false 5 hF5)
        (fun h => hnoF6 (mono_of_rev g false 6 h))
        hq678 hq789 hqeq with hj | hj
    · exact Or.inl (joined_of_rev g 4 4 hj)
    · exact Or.inr (joined_of_rev g 5 3 hj)
  · exact solve_oriented h1 h2 h3 h4 g hp hnoT5 hF5 hnoF6 h678 h789 heq
  · exact False.elim (hne (h678.trans h789.symm))

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1
