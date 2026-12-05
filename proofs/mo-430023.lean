import OMAStatements.S_mo_430023
import Mathlib

open OMA.S_mo_430023

theorem OMA.h3_430023 : ∀ a < 8, ∀ b < 8, ∀ c < 8, ham 3 a b = 3 → ham 3 b c = 3 → a = c := by
  decide

theorem OMA.h2_430023 : ∀ a < 8, ∀ b < 8, ham 3 a b = 2 → ham 3 0 a % 2 = ham 3 0 b % 2 := by
  decide

theorem OMA.shape_430023 (l : List ℕ) (hl : l.length = 8) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 : ℕ, l = [x0, x1, x2, x3, x4, x5, x6, x7] := by
  match l, hl with
  | [x0, x1, x2, x3, x4, x5, x6, x7], _ => exact ⟨_, _, _, _, _, _, _, _, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_430023.main := by
  refine ⟨⟨[0, 1, 3, 2, 6, 7, 5, 4], List.mem_permutations'.mpr (by decide), by decide⟩, ?_,
    ⟨[0, 7, 6, 1, 3, 4, 5, 2], List.mem_permutations'.mpr (by decide), by decide⟩, ?_⟩
  · rintro ⟨l, hl, hp⟩
    have hperm := List.mem_permutations'.mp hl
    have hmem : ∀ x ∈ l, x < 8 := fun x hx => by simpa using hperm.subset hx
    have h0 : 0 ∈ l := hperm.symm.subset (by simp)
    have h1 : 1 ∈ l := hperm.symm.subset (by simp)
    obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩ :=
      OMA.shape_430023 l (by simpa using hperm.length_eq)
    have hall : ∀ d ∈ dists 3 [x0, x1, x2, x3, x4, x5, x6, x7], d = 2 := fun d hd => by
      simpa using hp.subset hd
    simp [dists] at hall
    simp at hmem
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := hmem
    obtain ⟨d0, d1, d2, d3, d4, d5, d6⟩ := hall
    have e1 := OMA.h2_430023 _ b0 _ b1 d0
    have e2 := OMA.h2_430023 _ b1 _ b2 d1
    have e3 := OMA.h2_430023 _ b2 _ b3 d2
    have e4 := OMA.h2_430023 _ b3 _ b4 d3
    have e5 := OMA.h2_430023 _ b4 _ b5 d4
    have e6 := OMA.h2_430023 _ b5 _ b6 d5
    have e7 := OMA.h2_430023 _ b6 _ b7 d6
    have hq : ∀ y ∈ [x0, x1, x2, x3, x4, x5, x6, x7], ham 3 0 y % 2 = ham 3 0 x0 % 2 := by
      intro y hy
      simp at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have q0 := hq 0 h0
    have q1 := hq 1 h1
    have c0 : ham 3 0 0 % 2 = 0 := by decide
    have c1 : ham 3 0 1 % 2 = 1 := by decide
    omega
  · rintro ⟨l, hl, hp⟩
    have hperm := List.mem_permutations'.mp hl
    have hmem : ∀ x ∈ l, x < 8 := fun x hx => by simpa using hperm.subset hx
    have hnd : l.Nodup := hperm.nodup_iff.mpr (List.nodup_range)
    obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩ :=
      OMA.shape_430023 l (by simpa using hperm.length_eq)
    have hall : ∀ d ∈ dists 3 [x0, x1, x2, x3, x4, x5, x6, x7], d = 1 ∨ d = 3 := fun d hd => by
      simpa using hp.subset hd
    have hc := hp.count_eq 3
    simp [dists] at hall hc
    simp at hmem
    simp at hnd
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := hmem
    have a0 : ¬ (ham 3 x0 x1 = 3 ∧ ham 3 x1 x2 = 3) := fun h =>
      hnd.1.2.1 (OMA.h3_430023 _ b0 _ b1 _ b2 h.1 h.2)
    have a1 : ¬ (ham 3 x1 x2 = 3 ∧ ham 3 x2 x3 = 3) := fun h =>
      hnd.2.1.2.1 (OMA.h3_430023 _ b1 _ b2 _ b3 h.1 h.2)
    have a2 : ¬ (ham 3 x2 x3 = 3 ∧ ham 3 x3 x4 = 3) := fun h =>
      hnd.2.2.1.2.1 (OMA.h3_430023 _ b2 _ b3 _ b4 h.1 h.2)
    have a3 : ¬ (ham 3 x3 x4 = 3 ∧ ham 3 x4 x5 = 3) := fun h =>
      hnd.2.2.2.1.2.1 (OMA.h3_430023 _ b3 _ b4 _ b5 h.1 h.2)
    have a4 : ¬ (ham 3 x4 x5 = 3 ∧ ham 3 x5 x6 = 3) := fun h =>
      hnd.2.2.2.2.1.2.1 (OMA.h3_430023 _ b4 _ b5 _ b6 h.1 h.2)
    have a5 : ¬ (ham 3 x5 x6 = 3 ∧ ham 3 x6 x7 = 3) := fun h =>
      hnd.2.2.2.2.2.1.2 (OMA.h3_430023 _ b5 _ b6 _ b7 h.1 h.2)
    obtain ⟨d0, d1, d2, d3, d4, d5, d6⟩ := hall
    generalize ham 3 x0 x1 = y0 at *
    generalize ham 3 x1 x2 = y1 at *
    generalize ham 3 x2 x3 = y2 at *
    generalize ham 3 x3 x4 = y3 at *
    generalize ham 3 x4 x5 = y4 at *
    generalize ham 3 x5 x6 = y5 at *
    generalize ham 3 x6 x7 = y6 at *
    rcases d0 with rfl | rfl <;> rcases d1 with rfl | rfl <;> rcases d2 with rfl | rfl <;>
      rcases d3 with rfl | rfl <;> rcases d4 with rfl | rfl <;> rcases d5 with rfl | rfl <;>
      rcases d6 with rfl | rfl <;> simp_all
