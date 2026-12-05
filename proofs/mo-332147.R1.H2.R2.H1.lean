import OMAReductions.R_mo_332147_R1_H2_R2

-- Credit: @DTitovAI

/-!
The square-offset witness makes `2n` a nonzero square modulo `p`.
For a squareclass witness, quadratic reciprocity evaluates `(u/p)`
using `p ≡ -1 (mod u)`. The supplementary laws then give both signs.
-/

private theorem square_symbol {s p : ℕ} (hp : p.Prime) (hs : 0 < s) (hsp : s < p) :
    jacobiSym ((s : ℤ) ^ 2) p = 1 := by
  apply jacobiSym.sq_one'
  rw [Int.gcd_natCast_natCast]
  exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hs hsp)).symm

private theorem residue_neg_one_symbol {u p : ℕ} (hu : Odd u) (hp7 : p % 8 = 7)
    (hdiv : u ∣ p + 1) : jacobiSym (u : ℤ) p = 1 := by
  have hp2 : p % 2 = 1 := by omega
  have hp4 : p % 4 = 3 := by omega
  have hu2 : u % 2 = 1 := Nat.odd_iff.mp hu
  have hdivZ : (u : ℤ) ∣ (p : ℤ) + 1 := by exact_mod_cast hdiv
  have hmod : (-1 : ℤ) ≡ (p : ℤ) [ZMOD (u : ℤ)] :=
    Int.modEq_iff_dvd.mpr (by simpa only [sub_neg_eq_add] using hdivZ)
  have hrev : jacobiSym (p : ℤ) u = ZMod.χ₄ u :=
    (jacobiSym.mod_left' hmod.symm).trans (jacobiSym.at_neg_one hu)
  rw [← jacobiSym.quadratic_reciprocity_if hu2 hp2, hrev]
  rcases Nat.odd_mod_four_iff.mp hu2 with hu1 | hu3
  · simp [hu1, ZMod.χ₄_nat_one_mod_four hu1]
  · simp [hu3, hp4, ZMod.χ₄_nat_three_mod_four hu3]

theorem OMA.solution : OMA.R_mo_332147_R1_H2_R2.H1 := by
  intro n p hpdata hw
  obtain ⟨hp, hnp, hpn⟩ := hpdata
  have hpgt : 2 < p := by have := hp.two_le; omega
  have hpodd : Odd p := hp.odd_of_ne_two hpgt.ne'
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hpodd
  have finish (hclass : p % 8 = 5 ∨ p % 8 = 7) (hpos : jacobiSym (2 * (n : ℤ)) p = 1) :
      jacobiSym (-(n : ℤ)) p = -1 ∧ jacobiSym (2 * (n : ℤ)) p = 1 := by
    refine ⟨?_, hpos⟩
    have hneg : jacobiSym (-2) p = -1 := by
      rw [jacobiSym.at_neg_two hpodd, ZMod.χ₈'_nat_eq_if_mod_eight]
      rcases hclass with h5 | h7
      · simp [h5, hp2]
      · simp [h7, hp2]
    calc
      jacobiSym (-(n : ℤ)) p = jacobiSym ((2 : ℤ) ^ 2 * -(n : ℤ)) p := by
        have hfour : jacobiSym ((2 : ℤ) ^ 2) p = 1 := by
          simpa using square_symbol (s := 2) hp (by decide) hpgt
        rw [jacobiSym.mul_left, hfour, one_mul]
      _ = jacobiSym (-2 * (2 * (n : ℤ))) p := by congr 1; ring
      _ = -1 := by rw [jacobiSym.mul_left, hneg, hpos, mul_one]
  rcases hw with ⟨hclass, s, hs, hns⟩ | ⟨u, hu, ⟨s, hs, hns⟩, hp7, hdiv⟩
  · apply finish hclass
    have hsle : s ≤ s ^ 2 := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) s
    have hsp : s < p := by omega
    have hnsZ : 2 * (n : ℤ) = (p : ℤ) + (s : ℤ) ^ 2 := by exact_mod_cast hns
    have hmod : (2 * (n : ℤ)) % (p : ℤ) = ((s : ℤ) ^ 2) % (p : ℤ) := by
      rw [hnsZ, Int.add_emod, Int.emod_self, zero_add, Int.emod_emod]
    exact (jacobiSym.mod_left' hmod).trans (square_symbol hp hs hsp)
  · apply finish (Or.inr hp7)
    have htwo : jacobiSym 2 p = 1 := by
      rw [jacobiSym.at_two hpodd, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hp2, hp7]
    have hsle : s ≤ s ^ 2 := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) s
    have hsu : s ^ 2 ≤ u * s ^ 2 := Nat.le_mul_of_pos_left _ hu.pos
    have hsn : s ≤ n := by
      rcases hns with h | h
      · omega
      · have hmul : u * s ^ 2 ≤ 2 * (u * s ^ 2) := by omega
        rw [Nat.mul_assoc] at h
        omega
    have hsquare := square_symbol hp hs (hsn.trans_lt hnp)
    have huSymbol := residue_neg_one_symbol hu hp7 hdiv
    rcases hns with h | h
    · have hZ : (n : ℤ) = (u : ℤ) * (s : ℤ) ^ 2 := by exact_mod_cast h
      simp only [hZ, jacobiSym.mul_left, htwo, huSymbol, hsquare, one_mul]
    · have hZ : (n : ℤ) = 2 * (u : ℤ) * (s : ℤ) ^ 2 := by exact_mod_cast h
      simp only [hZ, jacobiSym.mul_left, htwo, huSymbol, hsquare, one_mul]

