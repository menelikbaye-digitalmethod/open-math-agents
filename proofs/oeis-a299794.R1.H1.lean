import OMAReductions.R_oeis_a299794_R1

namespace OMA.R_oeis_a299794_R1.Sol

open OMA.S_oeis_a299794

theorem pos (n x y z w : ℕ) (h : P n x y z w) : 0 < a n := by
  unfold a
  apply (Set.ncard_pos ?_).mpr ⟨(x, y, z, w), h⟩
  apply Set.Finite.subset (Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ
    Finset.range (n+1) ×ˢ Finset.range (n+1) : Finset (ℕ × ℕ × ℕ × ℕ)).finite_toSet
  rintro ⟨x, y, z, w⟩ ⟨h1, -⟩
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, sq_nonneg w]

end OMA.R_oeis_a299794_R1.Sol

theorem OMA.solution : OMA.R_oeis_a299794_R1.H1 := by
  intro n hn hle
  interval_cases n
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 0 0 0 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 1 1 1 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 0 2 2 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 0 0 0 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 0 0 3 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 1 3 5 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 1 4 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 4 4 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 0 4 8 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 1 7 7 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 5 8 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 0 8 8 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 0 3 12 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 1 5 13 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 7 12 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 16 0 0 0 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 0 12 12 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 6 16 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 0 6 18 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 16 0 0 12 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 0 5 20 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 1 11 19 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 16 16 1 4 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 12 20 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 8 23 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 1 7 25 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 11 24 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 16 16 4 16 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 5 28 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 1 13 27 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 20 23 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 16 16 16 16 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 0 8 32 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 1 23 25 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 0 18 30 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 0 16 32 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 16 16 4 29 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 16 34 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 20 33 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 28 28 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 0 12 39 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 1 9 41 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 34 2 8 25 ⟨by norm_num, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 16 16 20 32 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 0 28 35 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 22 40 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 16 16 4 41 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 16 0 32 32 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 0 9 48 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 1 17 47 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 0 10 50 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 16 0 12 48 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 29 44 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 0 14 52 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 17 52 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 20 52 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 0 23 52 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 1 31 49 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 40 43 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 16 16 28 48 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 16 16 20 53 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 1 11 61 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 16 16 39 44 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 64 0 0 0 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 16 0 0 63 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 16 0 2 64 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 19 64 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 0 48 48 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 0 11 68 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 32 62 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 28 65 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 16 16 24 64 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 0 12 72 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 40 62 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 16 16 48 53 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 0 24 72 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 0 27 72 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 1 51 59 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 16 16 20 73 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 64 0 0 48 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 0 28 76 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 1 41 71 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 56 61 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 16 0 20 80 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 0 45 72 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 1 13 85 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 36 79 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 44 76 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 34 2 19 80 ⟨by norm_num, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 1 23 87 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 32 85 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 64 64 4 16 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩, ⟨5, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 0 13 92 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 0 42 84 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 23 92 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 16 16 48 80 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 4 4 56 79 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 1 41 89 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 1 0 14 98 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · exact OMA.R_oeis_a299794_R1.Sol.pos _ 16 16 32 92 ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
