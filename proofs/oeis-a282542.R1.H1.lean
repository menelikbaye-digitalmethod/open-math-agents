import OMAReductions.R_oeis_a282542_R1
import Mathlib

/-!
# oeis-a282542.R1.H1 - the finite range n <= 300

For every n <= 300 a quadruple (x, y, z, w) of nonnegative integers is exhibited with
x^2 + y^2 + z^2 + w^2 = n, x + 3y + 5z a perfect square, and at least one of y, z, w a
perfect square. The witnesses below were found by an exhaustive search; each case closes
by kernel reduction on numerals.
-/

theorem OMA.solution : OMA.R_oeis_a282542_R1.H1 := by
  intro n hn
  interval_cases n
  · exact ⟨0, 0, 0, 0, rfl, ⟨0, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨0, 0, 0, 1, rfl, ⟨0, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 0, 0, 1, rfl, ⟨1, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 1, 0, 1, rfl, ⟨2, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨0, 0, 0, 2, rfl, ⟨0, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 0, 0, 2, rfl, ⟨1, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 1, 0, 2, rfl, ⟨2, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨1, 1, 1, 2, rfl, ⟨3, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨0, 2, 2, 0, rfl, ⟨4, rfl⟩, Or.inr (Or.inr ⟨0, rfl⟩)⟩
  · exact ⟨0, 0, 0, 3, rfl, ⟨0, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 0, 0, 3, rfl, ⟨1, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 1, 0, 3, rfl, ⟨2, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨1, 1, 1, 3, rfl, ⟨3, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨3, 2, 0, 0, rfl, ⟨3, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨3, 2, 0, 1, rfl, ⟨3, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨2, 3, 1, 1, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨0, 0, 0, 4, rfl, ⟨0, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 0, 0, 4, rfl, ⟨1, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 1, 0, 4, rfl, ⟨2, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨1, 1, 1, 4, rfl, ⟨3, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨4, 0, 0, 2, rfl, ⟨2, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨4, 0, 1, 2, rfl, ⟨3, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨3, 2, 0, 3, rfl, ⟨3, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨2, 3, 1, 3, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨0, 2, 2, 4, rfl, ⟨4, rfl⟩, Or.inr (Or.inr ⟨2, rfl⟩)⟩
  · exact ⟨0, 0, 0, 5, rfl, ⟨0, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 0, 0, 5, rfl, ⟨1, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 1, 0, 5, rfl, ⟨2, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨1, 1, 1, 5, rfl, ⟨3, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨3, 2, 0, 4, rfl, ⟨3, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨1, 5, 0, 2, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨5, 2, 1, 1, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨4, 0, 0, 4, rfl, ⟨2, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨4, 4, 0, 1, rfl, ⟨4, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨0, 3, 0, 5, rfl, ⟨3, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨1, 5, 0, 3, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨0, 0, 0, 6, rfl, ⟨0, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 0, 0, 6, rfl, ⟨1, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 1, 0, 6, rfl, ⟨2, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨1, 1, 1, 6, rfl, ⟨3, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨6, 0, 2, 0, rfl, ⟨4, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨4, 0, 0, 5, rfl, ⟨2, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 5, 0, 4, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨1, 5, 4, 1, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨2, rfl⟩)⟩
  · exact ⟨6, 0, 2, 2, rfl, ⟨4, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨0, 3, 0, 6, rfl, ⟨3, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨6, 1, 0, 3, rfl, ⟨3, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨3, 1, 6, 1, rfl, ⟨6, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨4, 4, 0, 4, rfl, ⟨4, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨0, 0, 0, 7, rfl, ⟨0, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 0, 0, 7, rfl, ⟨1, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 1, 0, 7, rfl, ⟨2, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨4, 0, 0, 6, rfl, ⟨2, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨6, 1, 0, 4, rfl, ⟨3, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨3, 4, 2, 5, rfl, ⟨5, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨5, 2, 1, 5, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨6, 0, 2, 4, rfl, ⟨4, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨4, 4, 0, 5, rfl, ⟨4, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨0, 3, 0, 7, rfl, ⟨3, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨7, 3, 0, 1, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨5, 5, 1, 3, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨0, 0, 5, 6, rfl, ⟨5, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨6, 1, 0, 5, rfl, ⟨3, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨2, 3, 1, 7, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨0, 0, 0, 8, rfl, ⟨0, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 0, 0, 8, rfl, ⟨1, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 1, 0, 8, rfl, ⟨2, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨7, 3, 0, 3, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨4, 4, 0, 6, rfl, ⟨4, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨4, 7, 0, 2, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨8, 1, 1, 2, rfl, ⟨4, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨6, 5, 3, 1, rfl, ⟨6, rfl⟩, Or.inr (Or.inr ⟨1, rfl⟩)⟩
  · exact ⟨2, 8, 2, 0, rfl, ⟨6, rfl⟩, Or.inr (Or.inr ⟨0, rfl⟩)⟩
  · exact ⟨6, 1, 0, 6, rfl, ⟨3, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨7, 3, 0, 4, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨1, 5, 0, 7, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨5, 5, 1, 5, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨3, 2, 0, 8, rfl, ⟨3, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨2, 3, 1, 8, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨5, 2, 1, 7, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨4, 0, 0, 8, rfl, ⟨2, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨0, 0, 0, 9, rfl, ⟨0, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 0, 0, 9, rfl, ⟨1, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 1, 0, 9, rfl, ⟨2, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨1, 1, 1, 9, rfl, ⟨3, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨9, 0, 0, 2, rfl, ⟨3, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨6, 1, 0, 7, rfl, ⟨3, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨5, 5, 1, 6, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨2, 8, 2, 4, rfl, ⟨6, rfl⟩, Or.inr (Or.inr ⟨2, rfl⟩)⟩
  · exact ⟨7, 6, 0, 2, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨9, 0, 0, 3, rfl, ⟨3, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨8, 1, 1, 5, rfl, ⟨4, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨1, 1, 9, 3, rfl, ⟨7, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨3, 4, 2, 8, rfl, ⟨5, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨3, 2, 0, 9, rfl, ⟨3, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨2, 3, 1, 9, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨4, 4, 0, 8, rfl, ⟨4, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨4, 0, 0, 9, rfl, ⟨2, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨4, 0, 1, 9, rfl, ⟨3, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨4, 9, 1, 1, rfl, ⟨6, rfl⟩, Or.inl ⟨3, rfl⟩⟩
  · exact ⟨0, 0, 0, 10, rfl, ⟨0, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 0, 0, 10, rfl, ⟨1, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 1, 0, 10, rfl, ⟨2, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨1, 1, 1, 10, rfl, ⟨3, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨10, 2, 0, 0, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨10, 2, 0, 1, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨9, 0, 0, 5, rfl, ⟨3, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨7, 3, 0, 7, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨10, 2, 0, 2, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨0, 3, 0, 10, rfl, ⟨3, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨7, 6, 0, 5, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨5, 2, 1, 9, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨4, 4, 4, 8, rfl, ⟨6, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨3, 2, 0, 10, rfl, ⟨3, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨4, 7, 0, 7, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨8, 1, 1, 7, rfl, ⟨4, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨4, 0, 0, 10, rfl, ⟨2, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨9, 0, 0, 6, rfl, ⟨3, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨6, 1, 0, 9, rfl, ⟨3, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨2, 3, 5, 9, rfl, ⟨6, rfl⟩, Or.inr (Or.inr ⟨3, rfl⟩)⟩
  · exact ⟨10, 2, 0, 4, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨0, 0, 0, 11, rfl, ⟨0, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 0, 0, 11, rfl, ⟨1, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 1, 0, 11, rfl, ⟨2, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨1, 1, 1, 11, rfl, ⟨3, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨10, 5, 0, 0, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨1, 5, 0, 10, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨1, 10, 1, 5, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨0, 8, 8, 0, rfl, ⟨8, rfl⟩, Or.inr (Or.inr ⟨0, rfl⟩)⟩
  · exact ⟨10, 2, 0, 5, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨9, 0, 0, 7, rfl, ⟨3, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨3, 11, 0, 1, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨4, 4, 0, 10, rfl, ⟨4, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨8, 7, 4, 2, rfl, ⟨7, rfl⟩, Or.inr (Or.inl ⟨2, rfl⟩)⟩
  · exact ⟨3, 2, 0, 11, rfl, ⟨3, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨2, 3, 1, 11, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨6, 10, 0, 0, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨4, 0, 0, 11, rfl, ⟨2, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨4, 0, 1, 11, rfl, ⟨3, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨7, 3, 0, 9, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨10, 2, 0, 6, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨10, 5, 0, 4, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨9, 4, 3, 6, rfl, ⟨6, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨7, 9, 3, 2, rfl, ⟨7, rfl⟩, Or.inl ⟨3, rfl⟩⟩
  · exact ⟨0, 0, 0, 12, rfl, ⟨0, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 0, 0, 12, rfl, ⟨1, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 1, 0, 12, rfl, ⟨2, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨1, 5, 0, 11, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨0, 12, 0, 2, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨7, 6, 0, 8, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨10, 5, 0, 5, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨5, 2, 1, 11, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨6, 10, 0, 4, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨10, 2, 0, 7, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨10, 7, 1, 2, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨3, 11, 0, 5, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨11, 3, 1, 5, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨3, 2, 0, 12, rfl, ⟨3, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨6, 1, 0, 11, rfl, ⟨3, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨10, 7, 1, 3, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨4, 0, 0, 12, rfl, ⟨2, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨10, 5, 0, 6, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨9, 0, 0, 9, rfl, ⟨3, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨9, 9, 0, 1, rfl, ⟨6, rfl⟩, Or.inl ⟨3, rfl⟩⟩
  · exact ⟨7, 9, 3, 5, rfl, ⟨7, rfl⟩, Or.inl ⟨3, rfl⟩⟩
  · exact ⟨4, 7, 0, 10, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨7, 6, 0, 9, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨11, 3, 1, 6, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨10, 2, 0, 8, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨0, 0, 0, 13, rfl, ⟨0, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 0, 0, 13, rfl, ⟨1, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 1, 0, 13, rfl, ⟨2, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨6, 10, 0, 6, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨3, 4, 2, 12, rfl, ⟨5, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨13, 1, 0, 2, rfl, ⟨4, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨10, 7, 1, 5, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨4, 4, 0, 12, rfl, ⟨4, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨6, 11, 2, 4, rfl, ⟨7, rfl⟩, Or.inr (Or.inr ⟨2, rfl⟩)⟩
  · exact ⟨0, 3, 0, 13, rfl, ⟨3, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨13, 1, 0, 3, rfl, ⟨4, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨0, 12, 0, 6, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨9, 0, 0, 10, rfl, ⟨3, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨3, 2, 0, 13, rfl, ⟨3, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨2, 3, 1, 13, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨6, 0, 2, 12, rfl, ⟨4, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨4, 0, 0, 13, rfl, ⟨2, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨13, 1, 0, 4, rfl, ⟨4, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨9, 9, 0, 5, rfl, ⟨6, rfl⟩, Or.inl ⟨3, rfl⟩⟩
  · exact ⟨7, 9, 3, 7, rfl, ⟨7, rfl⟩, Or.inl ⟨3, rfl⟩⟩
  · exact ⟨13, 4, 0, 2, rfl, ⟨5, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨10, 0, 3, 9, rfl, ⟨5, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨7, 9, 6, 5, rfl, ⟨8, rfl⟩, Or.inl ⟨3, rfl⟩⟩
  · exact ⟨4, 4, 4, 12, rfl, ⟨6, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨0, 12, 0, 7, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨13, 4, 0, 3, rfl, ⟨5, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨13, 1, 0, 5, rfl, ⟨4, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨0, 0, 0, 14, rfl, ⟨0, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 0, 0, 14, rfl, ⟨1, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 1, 0, 14, rfl, ⟨2, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨1, 1, 1, 14, rfl, ⟨3, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨6, 10, 0, 8, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨4, 4, 0, 13, rfl, ⟨4, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨9, 0, 0, 11, rfl, ⟨3, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨11, 0, 1, 9, rfl, ⟨4, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨10, 2, 0, 10, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨0, 3, 0, 14, rfl, ⟨3, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨6, 1, 0, 13, rfl, ⟨3, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨13, 6, 1, 1, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨12, 8, 0, 0, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨3, 2, 0, 14, rfl, ⟨3, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨13, 4, 0, 5, rfl, ⟨5, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨9, 9, 0, 7, rfl, ⟨6, rfl⟩, Or.inl ⟨3, rfl⟩⟩
  · exact ⟨4, 0, 0, 14, rfl, ⟨2, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨4, 0, 1, 14, rfl, ⟨3, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨10, 7, 1, 8, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨13, 6, 1, 3, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨14, 4, 2, 0, rfl, ⟨6, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨12, 8, 0, 3, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨8, 12, 1, 3, rfl, ⟨7, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨13, 1, 0, 7, rfl, ⟨4, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨5, 5, 1, 13, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨13, 4, 0, 6, rfl, ⟨5, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨1, 5, 0, 14, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨1, 10, 1, 11, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨12, 8, 0, 4, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨0, 0, 0, 15, rfl, ⟨0, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 0, 0, 15, rfl, ⟨1, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 1, 0, 15, rfl, ⟨2, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨4, 4, 0, 14, rfl, ⟨4, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨7, 6, 0, 12, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨3, 11, 0, 10, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨11, 3, 1, 10, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨14, 4, 2, 4, rfl, ⟨6, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨6, 1, 0, 14, rfl, ⟨3, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨13, 1, 0, 8, rfl, ⟨4, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨8, 1, 1, 13, rfl, ⟨4, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨6, 10, 0, 10, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨14, 2, 1, 6, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨3, 2, 0, 15, rfl, ⟨3, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨2, 3, 1, 15, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨8, 12, 4, 4, rfl, ⟨8, rfl⟩, Or.inr (Or.inl ⟨2, rfl⟩)⟩
  · exact ⟨4, 0, 0, 15, rfl, ⟨2, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨4, 15, 0, 1, rfl, ⟨7, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨9, 9, 0, 9, rfl, ⟨6, rfl⟩, Or.inl ⟨3, rfl⟩⟩
  · exact ⟨12, 8, 0, 6, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨7, 14, 0, 0, rfl, ⟨7, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨10, 5, 0, 11, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨5, 5, 1, 14, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨10, 2, 0, 12, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨13, 4, 0, 8, rfl, ⟨5, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨9, 0, 0, 13, rfl, ⟨3, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨13, 1, 0, 9, rfl, ⟨4, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨11, 3, 1, 11, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨10, 0, 3, 12, rfl, ⟨5, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨7, 3, 0, 14, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨5, 2, 1, 15, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨0, 0, 0, 16, rfl, ⟨0, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 0, 0, 16, rfl, ⟨1, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 1, 0, 16, rfl, ⟨2, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨1, 1, 1, 16, rfl, ⟨3, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨16, 0, 0, 2, rfl, ⟨4, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨4, 7, 0, 14, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨6, 1, 0, 15, rfl, ⟨3, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨6, 11, 5, 9, rfl, ⟨8, rfl⟩, Or.inr (Or.inr ⟨3, rfl⟩)⟩
  · exact ⟨0, 2, 2, 16, rfl, ⟨4, rfl⟩, Or.inr (Or.inr ⟨4, rfl⟩)⟩
  · exact ⟨16, 0, 0, 3, rfl, ⟨4, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨16, 3, 0, 1, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨4, 9, 1, 13, rfl, ⟨6, rfl⟩, Or.inl ⟨3, rfl⟩⟩
  · exact ⟨11, 11, 1, 5, rfl, ⟨7, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨3, 2, 0, 16, rfl, ⟨3, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨13, 1, 0, 10, rfl, ⟨4, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨10, 7, 1, 11, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨4, 0, 0, 16, rfl, ⟨2, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨10, 2, 0, 13, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨16, 3, 0, 3, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨15, 7, 0, 1, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨5, 5, 1, 15, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨9, 0, 0, 14, rfl, ⟨3, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨15, 7, 0, 2, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨11, 11, 1, 6, rfl, ⟨7, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨6, 10, 0, 12, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨16, 0, 0, 5, rfl, ⟨4, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 5, 0, 16, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨7, 3, 0, 15, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨7, 1, 3, 15, rfl, ⟨5, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨13, 4, 0, 10, rfl, ⟨5, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨5, 2, 1, 16, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨13, 6, 1, 9, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨4, 4, 0, 16, rfl, ⟨4, rfl⟩, Or.inl ⟨2, rfl⟩⟩
  · exact ⟨0, 0, 0, 17, rfl, ⟨0, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 0, 0, 17, rfl, ⟨1, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨1, 1, 0, 17, rfl, ⟨2, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨16, 0, 0, 6, rfl, ⟨4, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨6, 1, 0, 16, rfl, ⟨3, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨10, 5, 0, 13, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨17, 1, 1, 2, rfl, ⟨5, rfl⟩, Or.inl ⟨1, rfl⟩⟩
  · exact ⟨6, 0, 2, 16, rfl, ⟨4, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  · exact ⟨2, 6, 1, 16, rfl, ⟨5, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨0, 3, 0, 17, rfl, ⟨3, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨15, 7, 0, 5, rfl, ⟨6, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  · exact ⟨10, 2, 0, 14, rfl, ⟨4, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩)⟩
