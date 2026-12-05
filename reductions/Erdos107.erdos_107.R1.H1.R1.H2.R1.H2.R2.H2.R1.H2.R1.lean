import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

-- Reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1 of step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2
-- Credit: @paulogeyer

/-!
From `packet`, `¬ mono true 5`, and `g 6 7 8 = true ∧ g 7 8 9 = true`, derives
`g 5 6 7 = false` (else `{5, 6, 7, 8, 9}` is a positive 5-set) and
`g 8 9 10 = false` (else `{6, 7, 8, 9, 10}` is a positive 5-set), then quotients
`(g 2 3 4, g 11 12 13)` by order-reversing reflection `Fin.rev` on `Fin 16` into
three balanced subcases.
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1

/-- Both flanks forced negative; outer triples `(2, 3, 4)` and `(11, 12, 13)` both negative. -/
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
  (g 6 7 8 = true ∧ g 7 8 9 = true) →
  (g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = false ∧ g 11 12 13 = false) →
  joined 4 4 ∨ joined 5 3

/-- Both flanks forced negative; `(2, 3, 4)` negative and `(11, 12, 13)` positive. -/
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
  (g 6 7 8 = true ∧ g 7 8 9 = true) →
  (g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = false ∧ g 11 12 13 = true) →
  joined 4 4 ∨ joined 5 3

/-- Both flanks forced negative; outer triples `(2, 3, 4)` and `(11, 12, 13)` both positive. -/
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
  (g 6 7 8 = true ∧ g 7 8 9 = true) →
  (g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = true ∧ g 11 12 13 = true) →
  joined 4 4 ∨ joined 5 3

lemma packet_pair_true (g : Fin 16 → Fin 16 → Fin 16 → Bool)
    (hp : ∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d))
    {a b c d : Fin 16} (ab : a < b) (bc : b < c) (cd : c < d)
    (h1 : g a b c = true) (h2 : g b c d = true) :
    g a b d = true ∧ g a c d = true := by
  have h := hp a b c d ab bc cd
  rw [h1, h2] at h
  rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact ⟨h3.symm, h4.symm.trans h3.symm⟩
  · exact ⟨h3.symm, h4⟩
  · exact ⟨h3.trans h4, h4⟩

lemma five_cup_left (g : Fin 16 → Fin 16 → Fin 16 → Bool)
    (hp : ∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d))
    (h567 : g 5 6 7 = true) (h678 : g 6 7 8 = true) (h789 : g 7 8 9 = true) :
    ∃ S : Finset (Fin 16), S.card = 5 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = true := by
  have ⟨h568, h578⟩ := packet_pair_true g hp (by decide : (5 : Fin 16) < 6) (by decide) (by decide) h567 h678
  have ⟨h679, h689⟩ := packet_pair_true g hp (by decide : (6 : Fin 16) < 7) (by decide) (by decide) h678 h789
  have ⟨h569, h589⟩ := packet_pair_true g hp (by decide : (5 : Fin 16) < 6) (by decide) (by decide) h568 h689
  have ⟨h579, _⟩ := packet_pair_true g hp (by decide : (5 : Fin 16) < 7) (by decide) (by decide) h578 h789
  refine ⟨{5, 6, 7, 8, 9}, by decide, ?_⟩
  intro a ha b hb c hc ab bc
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd ab (by decide)
    | exact absurd bc (by decide)
    | assumption

lemma five_cup_right (g : Fin 16 → Fin 16 → Fin 16 → Bool)
    (hp : ∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d))
    (h678 : g 6 7 8 = true) (h789 : g 7 8 9 = true) (h89A : g 8 9 10 = true) :
    ∃ S : Finset (Fin 16), S.card = 5 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = true := by
  have ⟨h679, h689⟩ := packet_pair_true g hp (by decide : (6 : Fin 16) < 7) (by decide) (by decide) h678 h789
  have ⟨h78A, h79A⟩ := packet_pair_true g hp (by decide : (7 : Fin 16) < 8) (by decide) (by decide) h789 h89A
  have ⟨h67A, h69A⟩ := packet_pair_true g hp (by decide : (6 : Fin 16) < 7) (by decide) (by decide) h679 h79A
  have ⟨h68A, _⟩ := packet_pair_true g hp (by decide : (6 : Fin 16) < 8) (by decide) (by decide) h689 h89A
  refine ⟨{6, 7, 8, 9, 10}, by decide, ?_⟩
  intro a ha b hb c hc ab bc
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd ab (by decide)
    | exact absurd bc (by decide)
    | assumption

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

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 g
  dsimp only
  intro hp hnoT5 hF5 hnoF6 ⟨h678, h789⟩
  have h567 : g 5 6 7 = false := by
    cases h : g 5 6 7
    · rfl
    · exact False.elim (hnoT5 (five_cup_left g hp h h678 h789))
  have h89A : g 8 9 10 = false := by
    cases h : g 8 9 10
    · rfl
    · exact False.elim (hnoT5 (five_cup_right g hp h678 h789 h))
  let q : Fin 16 → Fin 16 → Fin 16 → Bool := fun a b c => g c.rev b.rev a.rev
  have hqp : ∀ a b c d : Fin 16, a < b → b < c → c < d →
      (q a b c = q a b d ∧ q a b d = q a c d) ∨
      (q a b c = q a b d ∧ q a c d = q b c d) ∨
      (q a b d = q a c d ∧ q a c d = q b c d) := packet_rev g hp
  have hqnoT5 : ¬ ∃ S : Finset (Fin 16), S.card = 5 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → q a b c = true :=
    fun h => hnoT5 (mono_of_rev g true 5 h)
  have hqF5 : ∃ S : Finset (Fin 16), S.card = 5 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → q a b c = false :=
    mono_rev g false 5 hF5
  have hqnoF6 : ¬ ∃ S : Finset (Fin 16), S.card = 6 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → q a b c = false :=
    fun h => hnoF6 (mono_of_rev g false 6 h)
  have hq678 : q 6 7 8 = true := by simpa [q] using h789
  have hq789 : q 7 8 9 = true := by simpa [q] using h678
  have hq567 : q 5 6 7 = false := by simpa [q] using h89A
  have hq89A : q 8 9 10 = false := by simpa [q] using h567
  cases h234 : g 2 3 4 <;> cases hBCD : g 11 12 13
  · exact h1 g hp hnoT5 hF5 hnoF6 ⟨h678, h789⟩ ⟨h567, h89A, h234, hBCD⟩
  · exact h2 g hp hnoT5 hF5 hnoF6 ⟨h678, h789⟩ ⟨h567, h89A, h234, hBCD⟩
  · have hq234 : q 2 3 4 = false := by simpa [q] using hBCD
    have hqBCD : q 11 12 13 = true := by simpa [q] using h234
    rcases h2 q hqp hqnoT5 hqF5 hqnoF6 ⟨hq678, hq789⟩ ⟨hq567, hq89A, hq234, hqBCD⟩ with hj | hj
    · exact Or.inl (joined_of_rev g 4 4 hj)
    · exact Or.inr (joined_of_rev g 5 3 hj)
  · exact h3 g hp hnoT5 hF5 hnoF6 ⟨h678, h789⟩ ⟨h567, h89A, h234, hBCD⟩

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1
