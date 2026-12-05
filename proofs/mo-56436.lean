import OMAStatements.S_mo_56436
import Mathlib

open OMA.S_mo_56436

private theorem row {N m : ℕ} (k : Fin m → ℤ × ℤ) (a b : Fin m → ℝ) (p q : Grid N) :
    (∑ j, (a j * (Real.cos (phase (k j) q) - Real.cos (phase (k j) p)) +
           b j * (Real.sin (phase (k j) q) - Real.sin (phase (k j) p)))) =
    synthesis k a b q - synthesis k a b p := by
  unfold synthesis
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem OMA.solution : type_of% @OMA.S_mo_56436.main := by
  classical
  intro N m _ _ k S
  constructor
  · rintro ⟨f, t, ⟨a, b, rfl⟩, h⟩
    refine ⟨a, b, ?_⟩
    intro p hp q hq
    rw [row, sub_pos]
    exact lt_of_le_of_lt ((h p).mp hp) (lt_of_not_ge (fun hle => hq ((h q).mpr hle)))
  · rintro ⟨a, b, h⟩
    by_cases hs : S.Nonempty
    · let f : Grid N → ℝ := synthesis k a b
      let V := S.image f
      have hv : V.Nonempty := hs.image f
      let t := V.max' hv
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (V.max'_mem hv)
      refine ⟨f, t, ⟨a, b, rfl⟩, fun p => ⟨fun hp => Finset.le_max' V _ (Finset.mem_image_of_mem f hp), ?_⟩⟩
      intro hp
      by_contra hn
      have hh := h x hx p hn
      rw [row, sub_pos] at hh
      have hl : f x < f p := hh
      change f x = t at he
      rw [he] at hl
      exact (not_lt_of_ge hp) hl
    · have he := Finset.not_nonempty_iff_eq_empty.mp hs
      subst S
      refine ⟨fun _ => 0, -1, ⟨fun _ => 0, fun _ => 0, ?_⟩, ?_⟩
      · funext p
        simp [synthesis]
      · intro p
        simp
