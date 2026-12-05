import OMAStatements.S_mo_175832
import Mathlib

open OMA.S_mo_175832

namespace M1_175832

def IsB3' (A : Finset ℕ) : Prop :=
  ∀ a₁ ∈ insert 0 A, ∀ a₂ ∈ (insert 0 A).filter (a₁ ≤ ·), ∀ a₃ ∈ (insert 0 A).filter (a₂ ≤ ·),
  ∀ b₁ ∈ insert 0 A, ∀ b₂ ∈ (insert 0 A).filter (b₁ ≤ ·), ∀ b₃ ∈ (insert 0 A).filter (b₂ ≤ ·),
    a₁ + a₂ + a₃ = b₁ + b₂ + b₃ → a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃

lemma eqv (A : Finset ℕ) : IsB3 A ↔ IsB3' A := by
  unfold IsB3 IsB3'
  simp only [Finset.mem_filter]
  constructor
  · intro h a₁ h1 a₂ h2 a₃ h3 b₁ h4 b₂ h5 b₃ h6 e
    exact h a₁ h1 a₂ h2.1 a₃ h3.1 b₁ h4 b₂ h5.1 b₃ h6.1 h2.2 h3.2 h5.2 h6.2 e
  · intro h a₁ h1 a₂ h2 a₃ h3 b₁ h4 b₂ h5 b₃ h6 l1 l2 l3 l4 e
    exact h a₁ h1 a₂ ⟨h2, l1⟩ a₃ ⟨h3, l2⟩ b₁ h4 b₂ ⟨h5, l3⟩ b₃ ⟨h6, l4⟩ e

instance instDecB3' (A : Finset ℕ) : Decidable (IsB3' A) := by unfold IsB3'; infer_instance

instance instDecB3 (A : Finset ℕ) : Decidable (IsB3 A) :=
  decidable_of_iff _ (eqv A).symm

lemma sort2 (A : Finset ℕ) (h : A.card = 2) : ∃ a b, a < b ∧ A = {a, b} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h
  rcases lt_or_gt_of_ne hxy with h1 | h1
  · exact ⟨x, y, h1, rfl⟩
  · exact ⟨y, x, h1, Finset.pair_comm x y⟩

lemma sort3 (A : Finset ℕ) (h : A.card = 3) : ∃ a b c, a < b ∧ b < c ∧ A = {a, b, c} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 h
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact ⟨x, y, z, h1, h3, rfl⟩
  · exact ⟨x, z, y, h2, h3, by ext t; simp; tauto⟩
  · omega
  · exact ⟨z, x, y, h2, h1, by ext t; simp; tauto⟩
  · exact ⟨y, x, z, h1, h2, by ext t; simp; tauto⟩
  · omega
  · exact ⟨y, z, x, h3, h2, by ext t; simp; tauto⟩
  · exact ⟨z, y, x, h3, h1, by ext t; simp; tauto⟩

lemma low2 : ∀ a ∈ Finset.Icc 1 3, ∀ b ∈ Finset.Icc 1 3, a < b → ¬ IsB3 {a, b} := by
  decide +kernel

lemma low3 : ∀ a ∈ Finset.Icc 1 10, ∀ b ∈ Finset.Icc 1 10, ∀ c ∈ Finset.Icc 1 10,
    a < b → b < c → ¬ IsB3 {a, b, c} := by
  decide +kernel

lemma top3 : ∀ a ∈ Finset.Icc 1 10, ∀ b ∈ Finset.Icc 1 10, a < b → IsB3 {a, b, 11} →
    (a = 1 ∧ b = 7) ∨ (a = 1 ∧ b = 8) ∨ (a = 3 ∧ b = 10) ∨ (a = 4 ∧ b = 10) := by
  decide +kernel

lemma ex1 : IsB3 {1} := by decide +kernel
lemma ex2 : IsB3 {1, 4} := by decide +kernel
lemma ex3 : IsB3 {1, 7, 11} := by decide +kernel

end M1_175832

open M1_175832 in
theorem OMA.solution : type_of% @OMA.S_mo_175832.main := by
  refine ⟨⟨⟨{1}, rfl, by simp, by simp, ex1⟩, ?_⟩, ⟨⟨{1, 4}, rfl, by simp, by simp, ex2⟩, ?_⟩,
    ⟨⟨{1, 7, 11}, rfl, by simp, by simp, ex3⟩, ?_⟩, ?_⟩
  · rintro m ⟨A, -, hA, hm, -⟩
    have := (hA m hm).1; omega
  · rintro m ⟨A, hc, hA, hm, hB⟩
    by_contra hlt
    obtain ⟨a, b, hab, rfl⟩ := sort2 A hc
    have ha := hA a (by simp)
    have hb := hA b (by simp)
    exact low2 a (by simp; omega) b (by simp; omega) hab hB
  · rintro m ⟨A, hc, hA, hm, hB⟩
    by_contra hlt
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := sort3 A hc
    have ha := hA a (by simp)
    have hb := hA b (by simp)
    have hc' := hA c (by simp)
    exact low3 a (by simp; omega) b (by simp; omega) c (by simp; omega) hab hbc hB
  · intro A hc hA hB
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := sort3 A hc
    have ha := hA a (by simp)
    have hb := hA b (by simp)
    have hc' := hA c (by simp)
    rcases Nat.lt_or_ge c 11 with h | h
    · exact absurd hB (low3 a (by simp; omega) b (by simp; omega) c (by simp; omega) hab hbc)
    · have : c = 11 := by omega
      subst this
      rcases top3 a (by simp; omega) b (by simp; omega) hab hB with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

