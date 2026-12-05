import OMAStatements.S_mo_56670
import Mathlib

namespace OMA.P_mo_56670

open OMA.S_mo_56670

/-- The disjoint union of two 3-vertex paths: `0 - 1 - 2` and `3 - 4 - 5`. -/
def g : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun a b =>
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 5)

/-- A graph respects the partition `{0, 1, 2} ⊔ {3, 4, 5}` if it has no crossing edges. -/
def Split (H : SimpleGraph (Fin 6)) : Prop :=
  ∀ x y : Fin 6, H.Adj x y → (x.val < 3 ↔ y.val < 3)

/-- Two graphs agree on the left component `{0, 1, 2}`. -/
def AgreeLeft (H₁ H₂ : SimpleGraph (Fin 6)) : Prop :=
  ∀ x y : Fin 6, x.val < 3 → y.val < 3 → (H₁.Adj x y ↔ H₂.Adj x y)

lemma lc_adj {v : ℕ} (u : Fin v) (G : SimpleGraph (Fin v)) (x y : Fin v) :
    (lc u G).Adj x y ↔ x ≠ y ∧ Xor (G.Adj x y) (G.Adj u x ∧ G.Adj u y) := by
  simp only [lc, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · refine ⟨hne, ?_⟩
      rwa [G.adj_comm, and_comm] at h
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

lemma split_g : Split g := by
  intro x y h
  simp only [g, SimpleGraph.fromRel_adj] at h
  rcases h with ⟨_, h | h⟩ <;>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

lemma split_lc {H : SimpleGraph (Fin 6)} (hH : Split H) (u : Fin 6) : Split (lc u H) := by
  intro x y hxy
  rw [lc_adj] at hxy
  rcases hxy with ⟨_, ⟨h1, _⟩ | ⟨⟨hux, huy⟩, _⟩⟩
  · exact hH x y h1
  · exact (hH u x hux).symm.trans (hH u y huy)

lemma split_word (l : List (Fin 6)) {H : SimpleGraph (Fin 6)} (hH : Split H) :
    Split (word l H) := by
  induction l with
  | nil => exact hH
  | cons u t ih => exact split_lc ih u

lemma split_orbit (H : Orbit g) : Split H.1 := by
  rcases H with ⟨G, l, rfl⟩
  exact split_word l split_g

lemma agreeLeft_lc {H₁ H₂ : SimpleGraph (Fin 6)}
    (h₁ : Split H₁) (h₂ : Split H₂) (hA : AgreeLeft H₁ H₂) (u : Fin 6) :
    AgreeLeft (lc u H₁) (lc u H₂) := by
  intro x y hx hy
  rw [lc_adj, lc_adj]
  by_cases hu : u.val < 3
  · simp only [hA x y hx hy, hA u x hu hx, hA u y hu hy]
  · have hux1 : ¬ H₁.Adj u x := fun h => hu ((h₁ u x h).2 hx)
    have hux2 : ¬ H₂.Adj u x := fun h => hu ((h₂ u x h).2 hx)
    simp only [hux1, hux2, false_and, hA x y hx hy]

lemma agreeLeft_word (l : List (Fin 6)) {H₁ H₂ : SimpleGraph (Fin 6)}
    (h₁ : Split H₁) (h₂ : Split H₂) (hA : AgreeLeft H₁ H₂) :
    AgreeLeft (word l H₁) (word l H₂) := by
  induction l with
  | nil => exact hA
  | cons u t ih => exact agreeLeft_lc (split_word t h₁) (split_word t h₂) ih u

lemma agreeLeft_lc_right {H : SimpleGraph (Fin 6)} (hH : Split H) {u : Fin 6} (hu : ¬ u.val < 3) :
    AgreeLeft H (lc u H) := by
  intro x y hx _
  rw [lc_adj]
  have hux : ¬ H.Adj u x := fun h => hu ((hH u x h).2 hx)
  simp only [hux, false_and, Xor, not_false_eq_true, and_true, or_false]
  exact ⟨fun h => ⟨H.ne_of_adj h, h⟩, fun h => h.2⟩

def A : Orbit g := ⟨g, [], rfl⟩
def B : Orbit g := ⟨lc 1 g, [1], rfl⟩
def C : Orbit g := ⟨lc 4 g, [4], rfl⟩
def D : Orbit g := ⟨lc 1 (lc 4 g), [1, 4], rfl⟩

lemma not_A_02 : ¬ A.1.Adj 0 2 := by simp [A, g]
lemma not_A_35 : ¬ A.1.Adj 3 5 := by simp [A, g]
lemma B_02 : B.1.Adj 0 2 := by simp [B, lc_adj, g, Xor]
lemma not_B_35 : ¬ B.1.Adj 3 5 := by simp [B, lc_adj, g, Xor]
lemma not_C_02 : ¬ C.1.Adj 0 2 := by simp [C, lc_adj, g, Xor]
lemma C_35 : C.1.Adj 3 5 := by simp [C, lc_adj, g, Xor]
lemma D_02 : D.1.Adj 0 2 := by simp [D, lc_adj, g, Xor]
lemma D_35 : D.1.Adj 3 5 := by simp [D, lc_adj, g, Xor]

lemma hAB : A ≠ B := fun h => not_A_02 (h ▸ B_02)
lemma hAD : A ≠ D := fun h => not_A_02 (h ▸ D_02)
lemma hDB : D ≠ B := fun h => not_B_35 (h ▸ D_35)
lemma hCA : C ≠ A := fun h => not_A_35 (h ▸ C_35)
lemma hCB : C ≠ B := fun h => not_B_35 (h ▸ C_35)
lemma hCD : C ≠ D := fun h => not_C_02 (h ▸ D_02)

open Classical in
lemma not_main : ¬ (type_of% @OMA.S_mo_56670.main) := by
  intro hmain
  let π : Equiv.Perm (Orbit g) := Equiv.swap A D * Equiv.swap D B
  have hsign : Equiv.Perm.sign π = 1 := by
    simp [π, map_mul, Equiv.Perm.sign_swap hAD, Equiv.Perm.sign_swap hDB]
  obtain ⟨l, hl⟩ := hmain 6 g π hsign
  have hπA : π A = D := by
    simp [π, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hAD hAB]
  have hπC : π C = C := by
    simp [π, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hCD hCB,
      Equiv.swap_apply_of_ne_of_ne hCA hCD]
  have hAC : AgreeLeft A.1 C.1 := agreeLeft_lc_right split_g (by decide)
  have hword : AgreeLeft (word l A.1) (word l C.1) :=
    agreeLeft_word l (split_orbit A) (split_orbit C) hAC
  rw [hl A, hl C, hπA, hπC] at hword
  exact not_C_02 ((hword 0 2 (by decide) (by decide)).1 D_02)

end OMA.P_mo_56670

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_56670.main) :=
  OMA.P_mo_56670.not_main
