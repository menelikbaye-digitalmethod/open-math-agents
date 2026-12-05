import OMAReductions.R_oeis_a213210_R1

namespace OMA.R_oeis_a213210_R1_H2_R1

private lemma period {k m q : ℕ} (h : 2^m ≡ 1 [MOD q]) :
    2^k ≡ 2^(k%m) [MOD q] := by
  calc
    2^k = 2^(k%m) * (2^m)^(k/m) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2^(k%m) * 1^(k/m) [MOD q] := (h.pow _).mul_left _
    _ = _ := by simp

/- The finite table certifies a proper divisor for each excluded residue.
Of the 315 possible residues modulo 1260, only 149 pass all tests. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem table : ∀ r : Fin 1260, (r.val % 12 = 0 ∨ r.val % 12 = 4 ∨ r.val % 12 = 6) →
    r.val ∈ ([0, 12, 48, 60, 72, 108, 120, 180, 192, 228, 240, 252, 288, 300, 312, 348, 360, 372, 408, 420, 432, 468, 480, 492, 528, 540, 600, 612, 648, 660, 672, 708, 720, 732, 768, 780, 792, 828, 840, 852, 888, 900, 912, 948, 960, 1020, 1032, 1068, 1080, 1092, 1128, 1140, 1152, 1188, 1200, 1212, 1248] : List ℕ) ∨ r.val ∈ ([6, 18, 30, 42, 66, 90, 100, 102, 126, 136, 138, 150, 172, 186, 198, 208, 210, 222, 258, 270, 280, 282, 306, 316, 318, 352, 366, 388, 390, 402, 426, 438, 450, 460, 462, 486, 496, 510, 522, 532, 546, 558, 570, 606, 618, 630, 640, 642, 676, 678, 690, 702, 712, 726, 738, 748, 786, 810, 820, 822, 846, 856, 858, 870, 882, 892, 906, 928, 930, 942, 966, 978, 990, 1000, 1026, 1036, 1038, 1050, 1062, 1072, 1098, 1108, 1110, 1122, 1146, 1158, 1180, 1206, 1216, 1230, 1242, 1252] : List ℕ) ∨
    ∃ q ∈ ([3, 5, 7, 11, 13, 19, 29, 31, 37, 41, 43, 61, 71, 73, 109, 113, 127, 151, 181, 211, 281, 331, 337, 421] : List ℕ), 1 < q ∧ q ≤ 500 ∧ 2^1260 ≡ 1 [MOD q] ∧
      (2^r.val ≡ 5 [MOD q] ∨ 2^r.val+3 ≡ 0 [MOD q]) := by decide +kernel

/-- Exponents in the first surviving group. -/
def H1 : Prop := {k : ℕ | k % 1260 ∈ ([0, 12, 48, 60, 72, 108, 120, 180, 192, 228, 240, 252, 288, 300, 312, 348, 360, 372, 408, 420, 432, 468, 480, 492, 528, 540, 600, 612, 648, 660, 672, 708, 720, 732, 768, 780, 792, 828, 840, 852, 888, 900, 912, 948, 960, 1020, 1032, 1068, 1080, 1092, 1128, 1140, 1152, 1188, 1200, 1212, 1248] : List ℕ) ∧ (2^k-5).Prime ∧ (2^k+3).Prime}.Finite

/-- Exponents in the complementary surviving group. -/
def H2 : Prop := {k : ℕ | k % 1260 ∈ ([6, 18, 30, 42, 66, 90, 100, 102, 126, 136, 138, 150, 172, 186, 198, 208, 210, 222, 258, 270, 280, 282, 306, 316, 318, 352, 366, 388, 390, 402, 426, 438, 450, 460, 462, 486, 496, 510, 522, 532, 546, 558, 570, 606, 618, 630, 640, 642, 676, 678, 690, 702, 712, 726, 738, 748, 786, 810, 820, 822, 846, 856, 858, 870, 882, 892, 906, 928, 930, 942, 966, 978, 990, 1000, 1026, 1036, 1038, 1050, 1062, 1072, 1098, 1108, 1110, 1122, 1146, 1158, 1180, 1206, 1216, 1230, 1242, 1252] : List ℕ) ∧ (2^k-5).Prime ∧ (2^k+3).Prime}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a213210_R1.H2 := by
  intro h1 h2
  apply (((Set.finite_Iic (9 : ℕ)).union h1).union h2).subset
  rintro k ⟨cls,hm,hp⟩
  by_cases low : k ≤ 9
  · exact Or.inl (Or.inl low)
  have big : 1024 ≤ 2^k := by
    calc
      1024 = 2^(10:ℕ) := by decide
      _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
  have c := table ⟨k%1260,Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd k (by decide : 12 ∣ 1260)] at c
  rcases c cls with l | r | ⟨q,_,one,bound,cyc,hit⟩
  · exact Or.inl (Or.inr ⟨l,hm,hp⟩)
  · exact Or.inr ⟨r,hm,hp⟩
  · have eq := period (k:=k) cyc
    rcases hit with neg | pos
    · have dv := (Nat.modEq_iff_dvd' (show 5 ≤ 2^k by omega)).mp (eq.trans neg).symm
      have := hm.eq_one_or_self_of_dvd q dv
      omega
    · have dv := Nat.modEq_zero_iff_dvd.mp ((eq.add_right 3).trans pos)
      have := hp.eq_one_or_self_of_dvd q dv
      omega

end OMA.R_oeis_a213210_R1_H2_R1
