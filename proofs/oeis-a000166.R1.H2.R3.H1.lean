import OMAReductions.R_oeis_a000166_R1_H2_R3

-- Step oeis-a000166.R1.H2.R3.H1: hypothesis H1 of reduction oeis-a000166.R1.H2.R3
-- Credit: @Zauberio; this is the proof filed as PR #167900 for the structural step
-- oeis-a000166.R1.H2.R1.H1, adapted to the H1 of reduction R1.H2.R3, which is the same
-- statement without its `n - 3` residue clause (that clause is derived there from the
-- rivet battery).

namespace A000166_H1

private def sMod (p : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | n + 1 => (1 + p - ((n + 1) * sMod p n) % p) % p

private lemma sMod_modEq {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (sMod p n : ℤ) ≡ ((-1 : ℤ) ^ n * (numDerangements n : ℤ)) [ZMOD (p : ℤ)] := by
  induction n with
  | zero =>
    simp [sMod, Int.ModEq]
  | succ n ih =>
    rw [sMod, A000166.signedDerangements_succ]
    set x := ((n + 1) * sMod p n) % p
    have hxlt : x < p := Nat.mod_lt _ hp
    have hcast : (((1 + p - x) % p : ℕ) : ℤ) ≡ (1 + (p : ℤ) - (x : ℤ)) [ZMOD (p : ℤ)] := by
      have hsub : ((1 + p - x : ℕ) : ℤ) = 1 + (p : ℤ) - (x : ℤ) := by omega
      rw [← hsub]
      push_cast
      exact Int.mod_modEq _ _
    have hpx : (1 + (p : ℤ) - (x : ℤ)) ≡ 1 - (x : ℤ) [ZMOD (p : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-1, by ring⟩
    have hxmod : (x : ℤ) ≡ ((n + 1 : ℕ) : ℤ) * (sMod p n : ℤ) [ZMOD (p : ℤ)] := by
      have : ((n + 1) * sMod p n : ℕ) % p = x := rfl
      rw [← this]
      push_cast
      exact Int.mod_modEq _ _
    exact (hcast.trans hpx).trans ((Int.ModEq.refl 1).sub (hxmod.trans (ih.mul_left _)))

private def liftPair (p : ℕ) (s0 : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, (-s0) % (p : ℤ))
  | r + 1 =>
    let ab := liftPair p s0 r
    ((1 - ((r + 1 : ℕ) : ℤ) * ab.1) % ((p ^ 2 : ℕ) : ℤ),
     (-(ab.1 + ((r + 1 : ℕ) : ℤ) * ab.2)) % (p : ℤ))

private lemma modEq_mul_self_of_modEq {p : ℕ} {x y : ℤ} (k : ℤ)
    (h : x ≡ y [ZMOD (p : ℤ)]) :
    k * (p : ℤ) * x ≡ k * (p : ℤ) * y [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  obtain ⟨c, hc⟩ := h
  refine ⟨k * c, ?_⟩
  push_cast
  calc
    k * (p : ℤ) * y - k * (p : ℤ) * x = k * (p : ℤ) * (y - x) := by ring
    _ = k * (p : ℤ) * ((p : ℤ) * c) := by rw [hc]
    _ = (p : ℤ) ^ 2 * (k * c) := by ring

private lemma signed_mod_sq_lift {p : ℕ} (hp : 0 < p) {s0 : ℤ}
    (hs0 : ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ)) ≡ s0 [ZMOD (p : ℤ)])
    (k r : ℕ) :
    ((-1 : ℤ) ^ (k * p + r) * (numDerangements (k * p + r) : ℤ)) ≡
      (liftPair p s0 r).1 + (k : ℤ) * (p : ℤ) * (liftPair p s0 r).2 [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
  induction r with
  | zero =>
    simp only [Nat.add_zero, liftPair]
    cases k with
    | zero =>
      simp
    | succ j =>
      have hidx : (j + 1) * p = (p - 1 + p * j) + 1 := by
        have : p ≥ 1 := hp
        have : (j + 1) * p = p * j + p := by ring
        omega
      rw [hidx, A000166.signedDerangements_succ, ← hidx]
      have hper := (A000166.signed_mod_multiple p (p - 1) j).trans hs0
      have hneg : -((-1 : ℤ) ^ (p - 1 + p * j) * (numDerangements (p - 1 + p * j) : ℤ)) ≡
          (-s0) % (p : ℤ) [ZMOD (p : ℤ)] :=
        hper.neg.trans (Int.mod_modEq (-s0) (p : ℤ)).symm
      have hmul := modEq_mul_self_of_modEq ((j + 1 : ℕ) : ℤ) hneg
      have hrew : (1 : ℤ) - (((j + 1) * p : ℕ) : ℤ) *
            ((-1 : ℤ) ^ (p - 1 + p * j) * (numDerangements (p - 1 + p * j) : ℤ)) =
          1 + ((j + 1 : ℕ) : ℤ) * (p : ℤ) *
            (-((-1 : ℤ) ^ (p - 1 + p * j) * (numDerangements (p - 1 + p * j) : ℤ))) := by
        push_cast; ring
      rw [hrew]
      simpa using (Int.ModEq.refl 1).add hmul
  | succ r ih =>
    rw [show k * p + (r + 1) = (k * p + r) + 1 by omega, A000166.signedDerangements_succ]
    set A := (liftPair p s0 r).1
    set B := (liftPair p s0 r).2
    have hstep1 : 1 - (((k * p + r) + 1 : ℕ) : ℤ) *
          ((-1 : ℤ) ^ (k * p + r) * (numDerangements (k * p + r) : ℤ)) ≡
        1 - (((k * p + r) + 1 : ℕ) : ℤ) * (A + (k : ℤ) * (p : ℤ) * B)
        [ZMOD ((p ^ 2 : ℕ) : ℤ)] :=
      (Int.ModEq.refl 1).sub (ih.mul_left _)
    have hdrop : 1 - (((k * p + r) + 1 : ℕ) : ℤ) * (A + (k : ℤ) * (p : ℤ) * B) ≡
        (1 - ((r + 1 : ℕ) : ℤ) * A) +
          (k : ℤ) * (p : ℤ) * (-(A + ((r + 1 : ℕ) : ℤ) * B))
        [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨(k : ℤ) ^ 2 * B, ?_⟩
      push_cast
      ring
    have hmodA : (1 - ((r + 1 : ℕ) : ℤ) * A) ≡
        (1 - ((r + 1 : ℕ) : ℤ) * A) % ((p ^ 2 : ℕ) : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] :=
      (Int.mod_modEq _ _).symm
    have hmodB : (k : ℤ) * (p : ℤ) * (-(A + ((r + 1 : ℕ) : ℤ) * B)) ≡
        (k : ℤ) * (p : ℤ) * ((-(A + ((r + 1 : ℕ) : ℤ) * B)) % (p : ℤ))
        [ZMOD ((p ^ 2 : ℕ) : ℤ)] :=
      modEq_mul_self_of_modEq (k : ℤ) (Int.mod_modEq _ _).symm
    exact (hstep1.trans hdrop).trans (hmodA.add hmodB)

private lemma isSquare_of_modEq {n a m : ℕ} {c : ℤ}
    (heq : numDerangements n = a ^ 2)
    (hcongr : (numDerangements n : ℤ) ≡ c [ZMOD (m : ℤ)]) :
    IsSquare (c : ZMod m) := by
  refine ⟨(a : ZMod m), ?_⟩
  have hc := (ZMod.intCast_eq_intCast_iff (numDerangements n : ℤ) c m).mpr hcongr
  rw [heq] at hc
  push_cast at hc
  simpa only [pow_two] using hc.symm

private lemma even_offset_modEq {n r d : ℕ} (hr : r ≤ n) (he : Even n) (hd : d ∣ n - r) :
    (numDerangements n : ℤ) ≡ ((-1 : ℤ) ^ r * (numDerangements r : ℤ)) [ZMOD (d : ℤ)] := by
  have hp := A000166.signed_mod_period (n - r) r
  rw [show r + (n - r) = n by omega, he.neg_one_pow, one_mul] at hp
  exact hp.of_dvd (Int.natCast_dvd_natCast.mpr hd)

private lemma jacobi_neg_eleven_of_odd {d : ℕ} (hd : Odd d) :
    jacobiSym (-44 : ℤ) d = jacobiSym (d : ℤ) 11 := by
  have h44 : (-44 : ℤ) = 2 ^ 2 * (-1 * (11 : ℕ)) := by norm_num
  have hcop2 : (2 : ℤ).gcd d = 1 := by
    simpa [Int.gcd] using Nat.coprime_two_left.mpr hd
  rw [h44, jacobiSym.mul_left, jacobiSym.sq_one' hcop2, one_mul,
    jacobiSym.mul_left, jacobiSym.at_neg_one hd]
  have hd4 : d % 4 = 1 ∨ d % 4 = 3 := by have := Nat.odd_iff.mp hd; omega
  rcases hd4 with h4 | h4
  · have hchi : ZMod.χ₄ d = 1 := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]; simp [h4, Nat.odd_iff.mp hd]
    rw [hchi, one_mul, jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 11) h4]
  · have hchi : ZMod.χ₄ d = -1 := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]; simp [h4, Nat.odd_iff.mp hd]
    rw [hchi, jacobiSym.quadratic_reciprocity_three_mod_four (by decide : 11 % 4 = 3) h4]
    ring

private lemma jacobi_two_11 : jacobiSym (2 : ℤ) 11 = -1 := by
  rw [jacobiSym.at_two (by decide : Odd 11), ZMod.χ₈_nat_eq_if_mod_eight]
  decide

private lemma jacobi_three_11 : jacobiSym (3 : ℤ) 11 = 1 := by
  change jacobiSym ((3 : ℕ) : ℤ) 11 = 1
  rw [jacobiSym.quadratic_reciprocity_three_mod_four (by decide : 3 % 4 = 3) (by decide : 11 % 4 = 3),
    jacobiSym.mod_left]
  have h11 : ((11 : ℕ) : ℤ) % (3 : ℕ) = 2 := by norm_num
  rw [h11, jacobiSym.at_two (by decide : Odd 3), ZMod.χ₈_nat_eq_if_mod_eight]
  decide

private lemma jacobi_nonres_11 {r : ℕ} (hr : r = 2 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 10) :
    jacobiSym (r : ℤ) 11 = -1 := by
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact jacobi_two_11
  · have h6 : ((6 : ℕ) : ℤ) = 2 * 3 := by norm_num
    rw [h6, jacobiSym.mul_left, jacobi_two_11, jacobi_three_11]; norm_num
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four (by decide : 7 % 4 = 3) (by decide : 11 % 4 = 3),
      jacobiSym.mod_left]
    have h11 : ((11 : ℕ) : ℤ) % (7 : ℕ) = (2 : ℤ) ^ 2 := by norm_num
    rw [h11, jacobiSym.sq_one' (by decide)]
  · have h8 : ((8 : ℕ) : ℤ) = (2 : ℤ) ^ 2 * 2 := by norm_num
    rw [h8, jacobiSym.mul_left, jacobiSym.sq_one' (by decide), one_mul, jacobi_two_11]
  · rw [jacobiSym.mod_left' (a₂ := (-1 : ℤ)) (by decide), jacobiSym.at_neg_one (by decide : Odd 11),
      ZMod.χ₄_nat_eq_if_mod_four]
    decide

private lemma clause_three {n a d : ℕ} (hn : 10000 < n) (he : Even n)
    (heq : numDerangements n = a ^ 2) (hd : d ∣ n - 3) :
    d % 8 = 1 ∨ d % 8 = 3 := by
  have hodd3 : Odd (n - 3) := Nat.odd_iff.mpr (by have := Nat.even_iff.mp he; omega)
  have hdOdd : Odd d := hodd3.of_dvd_nat hd
  by_contra h
  have hd8 : d % 8 = 5 ∨ d % 8 = 7 := by have := Nat.odd_iff.mp hdOdd; omega
  have hJ : jacobiSym (-2 : ℤ) d = -1 := by
    rw [jacobiSym.at_neg_two hdOdd, ZMod.χ₈'_nat_eq_if_mod_eight]
    rcases hd8 with h8 | h8 <;> simp [h8, Nat.odd_iff.mp hdOdd]
  have hcongr : (numDerangements n : ℤ) ≡ -2 [ZMOD (d : ℤ)] := by
    have h3 : ((-1 : ℤ) ^ 3 * (numDerangements 3 : ℤ)) = -2 := by decide
    have hp := even_offset_modEq (r := 3) (by omega) he hd
    rw [h3] at hp
    exact hp
  exact ZMod.nonsquare_of_jacobiSym_eq_neg_one hJ (isSquare_of_modEq heq hcongr)

private lemma clause_five {n a d : ℕ} (hn : 10000 < n) (he : Even n)
    (heq : numDerangements n = a ^ 2) (hd : d ∣ n - 5) :
    d % 11 ∈ ({0, 1, 3, 4, 5, 9} : Finset ℕ) := by
  have hodd5 : Odd (n - 5) := Nat.odd_iff.mpr (by have := Nat.even_iff.mp he; omega)
  have hdOdd : Odd d := hodd5.of_dvd_nat hd
  have hcongr : (numDerangements n : ℤ) ≡ -44 [ZMOD (d : ℤ)] := by
    have h5 : ((-1 : ℤ) ^ 5 * (numDerangements 5 : ℤ)) = -44 := by decide
    have hp := even_offset_modEq (r := 5) (by omega) he hd
    rw [h5] at hp
    exact hp
  have hneq : jacobiSym (-44 : ℤ) d ≠ -1 := fun hJ =>
    ZMod.nonsquare_of_jacobiSym_eq_neg_one hJ (isSquare_of_modEq heq hcongr)
  rw [jacobi_neg_eleven_of_odd hdOdd, jacobiSym.mod_left] at hneq
  have hcast : ((d : ℤ) % (11 : ℕ)) = ((d % 11 : ℕ) : ℤ) := by exact_mod_cast rfl
  rw [hcast] at hneq
  have hlt : d % 11 < 11 := Nat.mod_lt d (by decide)
  by_contra hmem
  have hnr : d % 11 = 2 ∨ d % 11 = 6 ∨ d % 11 = 7 ∨ d % 11 = 8 ∨ d % 11 = 10 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    omega
  exact hneq (jacobi_nonres_11 hnr)

private lemma jacobi_three_103 : jacobiSym (3 : ℤ) 103 = -1 := by
  change jacobiSym ((3 : ℕ) : ℤ) 103 = -1
  rw [jacobiSym.quadratic_reciprocity_three_mod_four (by decide : 3 % 4 = 3) (by decide : 103 % 4 = 3),
    jacobiSym.mod_left]
  have h103 : ((103 : ℕ) : ℤ) % (3 : ℕ) = 1 := by norm_num
  rw [h103, jacobiSym.one_left]

private lemma jacobi_neg_1854_of_coprime_three {d : ℕ} (hd : Odd d) (h3 : ¬ 3 ∣ d) :
    jacobiSym (-1854 : ℤ) d =
      (if d % 8 = 1 ∨ d % 8 = 7 then (1 : ℤ) else -1) * jacobiSym (d : ℤ) 103 := by
  have h1854 : (-1854 : ℤ) = 3 ^ 2 * (2 * (-1 * (103 : ℕ))) := by norm_num
  have hcop3 : (3 : ℤ).gcd d = 1 := by
    have hp : Nat.Coprime 3 d := (Nat.prime_three.coprime_iff_not_dvd).mpr h3
    simpa [Int.gcd] using hp
  rw [h1854, jacobiSym.mul_left, jacobiSym.sq_one' hcop3, one_mul,
    jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_two hd, jacobiSym.at_neg_one hd]
  have hchi8 : ZMod.χ₈ d = if d % 8 = 1 ∨ d % 8 = 7 then (1 : ℤ) else -1 := by
    rw [ZMod.χ₈_nat_eq_if_mod_eight]
    have : d % 2 = 1 := Nat.odd_iff.mp hd
    have : d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 := by omega
    rcases this with h | h | h | h <;> simp [h, Nat.odd_iff.mp hd]
  have hd4 : d % 4 = 1 ∨ d % 4 = 3 := by have := Nat.odd_iff.mp hd; omega
  rw [hchi8]
  rcases hd4 with h4 | h4
  · have hchi4 : ZMod.χ₄ d = 1 := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]; simp [h4, Nat.odd_iff.mp hd]
    rw [hchi4, one_mul, jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 103) h4]
  · have hchi4 : ZMod.χ₄ d = -1 := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]; simp [h4, Nat.odd_iff.mp hd]
    rw [hchi4, jacobiSym.quadratic_reciprocity_three_mod_four (by decide : 103 % 4 = 3) h4]
    ring

private lemma seven_char_mul_three {e : ℕ} (he : Odd e) :
    (if (3 * e) % 8 = 1 ∨ (3 * e) % 8 = 7 then (1 : ℤ) else -1) * jacobiSym ((3 * e : ℕ) : ℤ) 103 =
      (if e % 8 = 1 ∨ e % 8 = 7 then (1 : ℤ) else -1) * jacobiSym (e : ℤ) 103 := by
  push_cast
  rw [jacobiSym.mul_left, jacobi_three_103]
  have he8 : e % 8 = 1 ∨ e % 8 = 3 ∨ e % 8 = 5 ∨ e % 8 = 7 := by
    have := Nat.odd_iff.mp he; omega
  rcases he8 with h | h | h | h
  · have h3 : (3 * e) % 8 = 3 := by omega
    simp [h, h3]
  · have h3 : (3 * e) % 8 = 1 := by omega
    simp [h, h3]
  · have h3 : (3 * e) % 8 = 7 := by omega
    simp [h, h3]
  · have h3 : (3 * e) % 8 = 5 := by omega
    simp [h, h3]

private lemma clause_seven {n a : ℕ} (hn : 10000 < n) (he : Even n)
    (heq : numDerangements n = a ^ 2) :
    ∀ d : ℕ, d ∣ n - 7 →
      (if d % 8 = 1 ∨ d % 8 = 7 then (1 : ℤ) else -1) * jacobiSym (d : ℤ) 103 ≠ -1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hodd7 : Odd (n - 7) := Nat.odd_iff.mpr (by have := Nat.even_iff.mp he; omega)
    have hdOdd : Odd d := hodd7.of_dvd_nat hd
    by_cases h3 : 3 ∣ d
    · obtain ⟨e, rfl⟩ := h3
      have heOdd : Odd e := hdOdd.of_dvd_nat (dvd_mul_left e 3)
      rw [seven_char_mul_three heOdd]
      exact ih e (by omega) (dvd_trans (dvd_mul_left e 3) hd)
    · have hcongr : (numDerangements n : ℤ) ≡ -1854 [ZMOD (d : ℤ)] := by
        have h7 : ((-1 : ℤ) ^ 7 * (numDerangements 7 : ℤ)) = -1854 := by decide
        have hp := even_offset_modEq (r := 7) (by omega) he hd
        rw [h7] at hp
        exact hp
      rw [← jacobi_neg_1854_of_coprime_three hdOdd h3]
      intro hJ
      exact ZMod.nonsquare_of_jacobiSym_eq_neg_one hJ (isSquare_of_modEq heq hcongr)

private lemma jacobi_45_103 : jacobiSym (45 : ℤ) 103 = -1 := by
  have h45 : (45 : ℤ) = (3 : ℤ) ^ 2 * ((5 : ℕ) : ℤ) := by norm_num
  rw [h45, jacobiSym.mul_left, jacobiSym.sq_one' (by decide), one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four (by decide : 5 % 4 = 1) (by decide : Odd 103),
    jacobiSym.mod_left]
  have h103 : ((103 : ℕ) : ℤ) % (5 : ℕ) = ((3 : ℕ) : ℤ) := by norm_num
  rw [h103, jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) (by decide : 5 % 4 = 1),
    jacobiSym.mod_left]
  have h5 : ((5 : ℕ) : ℤ) % (3 : ℕ) = 2 := by norm_num
  rw [h5, jacobiSym.at_two (by decide : Odd 3), ZMod.χ₈_nat_eq_if_mod_eight]
  decide

private lemma clause_at103_mod10609 {n a : ℕ} (heq : numDerangements n = a ^ 2)
    (h103 : n % 103 = 7) : n % 10609 = 4642 := by
  have hp103 : Nat.Prime 103 := by decide
  have hdvd103 : 103 ∣ numDerangements n := by
    rw [A000166.dvd_derangements_mod, h103]
    decide +kernel
  have ha103 : 103 ∣ a := hp103.dvd_of_dvd_pow (heq ▸ hdvd103)
  have hdvdSq : 103 ^ 2 ∣ numDerangements n := by
    rw [heq]; exact pow_dvd_pow_of_dvd ha103 2
  have hs102 : ((-1 : ℤ) ^ 102 * (numDerangements 102 : ℤ)) ≡ (50 : ℤ) [ZMOD (103 : ℤ)] := by
    have hm := (sMod_modEq (p := 103) (by decide) 102).symm
    have hv : sMod 103 102 = 50 := by decide +kernel
    simpa [hv] using hm
  let k := n / 103
  have hnk : k * 103 + 7 = n := by dsimp [k]; omega
  have hlift := signed_mod_sq_lift (p := 103) (by decide) hs102 k 7
  have hpair : liftPair 103 50 7 = (8755, 21) := by decide
  rw [hnk, hpair] at hlift
  have hzero : ((103 ^ 2 : ℕ) : ℤ) ∣ ((-1 : ℤ) ^ n * (numDerangements n : ℤ)) :=
    (A000166.dvd_signed_iff (103 ^ 2) n).mpr hdvdSq
  have hdiv : ((103 ^ 2 : ℕ) : ℤ) ∣ 8755 + (k : ℤ) * 103 * 21 :=
    Int.modEq_zero_iff_dvd.mp (hlift.symm.trans (Int.modEq_zero_iff_dvd.mpr hzero))
  have hlin : (103 : ℤ) ∣ 85 + (k : ℤ) * 21 := by
    obtain ⟨c, hc⟩ := hdiv
    refine ⟨c, ?_⟩
    push_cast at hc
    linarith
  have hk45 : k % 103 = 45 := by
    obtain ⟨c, hc⟩ := hlin
    have hmul : (103 : ℤ) ∣ 54 * (85 + (k : ℤ) * 21) := ⟨54 * c, by linarith⟩
    obtain ⟨q, hq⟩ := hmul
    have hrem : (k : ℤ) % 103 = 45 := by omega
    exact_mod_cast hrem
  clear hp103 hdvd103 ha103 hdvdSq hs102 hlift hpair hzero hdiv hlin heq
  have : n = 103 * k + 7 := by omega
  omega

private lemma clause_at103 {n a : ℕ} (hn : 10000 < n) (he : Even n)
    (heq : numDerangements n = a ^ 2)
    (hseven : ∀ d : ℕ, d ∣ n - 7 →
      (if d % 8 = 1 ∨ d % 8 = 7 then (1 : ℤ) else -1) * jacobiSym (d : ℤ) 103 ≠ -1)
    (h103 : n % 103 = 7) :
    n % 8 = 4 ∧ n % 10609 = 4642 := by
  have hmod10609 : n % 10609 = 4642 := clause_at103_mod10609 heq h103
  refine ⟨?_, hmod10609⟩
  have h8 := A000166.even_index_square_mod_eight (by omega) he heq
  rcases h8 with h4 | h6
  · exact h4
  · exfalso
    obtain ⟨q, hq⟩ : ∃ q : ℕ, n = 10609 * q + 4642 := ⟨n / 10609, by omega⟩
    let m := 103 * q + 45
    have hm_mul : 103 * m = n - 7 := by
      have : 103 * m + 7 = n := by rw [hq]; dsimp [m]; ring
      omega
    have hm_dvd : m ∣ n - 7 := ⟨103, by rw [Nat.mul_comm, hm_mul]⟩
    have hm103 : m % 103 = 45 := by
      dsimp [m]
      rw [Nat.mul_add_mod]
    have hq8 : q % 8 = 4 := by omega
    have hm8 : m % 8 = 1 := by dsimp [m]; omega
    have hJ : jacobiSym (m : ℤ) 103 = -1 := by
      rw [jacobiSym.mod_left]
      have hcast : ((m : ℤ) % (103 : ℕ)) = 45 := by exact_mod_cast hm103
      rw [hcast]
      exact jacobi_45_103
    have hcontra := hseven m hm_dvd
    rw [hJ] at hcontra
    simp [hm8] at hcontra

private lemma clause_eleven {n a : ℕ} (hn : 10000 < n)
    (heq : numDerangements n = a ^ 2)
    (hfive : ∀ d : ℕ, d ∣ n - 5 → d % 11 ∈ ({0, 1, 3, 4, 5, 9} : Finset ℕ)) :
    (11 ∣ a → n % 121 ∈ ({31, 38} : Finset ℕ)) ∧
    (¬ 11 ∣ a → n % 11 ∈ ({3, 6, 8, 10} : Finset ℕ)) ∧
    ¬ 11 ∣ n - 1 := by
  have hp11 : Nat.Prime 11 := by decide
  have hn5 := hfive (n - 5) (dvd_refl _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn5
  have hn11 : n % 11 = 3 ∨ n % 11 = 5 ∨ n % 11 = 6 ∨ n % 11 = 8 ∨ n % 11 = 9 ∨ n % 11 = 10 := by
    omega
  have hnot1 : ¬ 11 ∣ n - 1 := by omega
  have hdvd_iff : 11 ∣ a ↔ 11 ∣ numDerangements (n % 11) := by
    rw [← A000166.dvd_derangements_mod 11 n, heq]
    exact ⟨fun h => dvd_pow h (by decide), fun h => hp11.dvd_of_dvd_pow h⟩
  have hdiv_r : ∀ r, r = 3 ∨ r = 6 ∨ r = 8 ∨ r = 10 → ¬ 11 ∣ numDerangements r := by
    intro r hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel
  have hdiv_59 : 11 ∣ numDerangements 5 ∧ 11 ∣ numDerangements 9 := by decide +kernel
  refine ⟨?_, ?_, hnot1⟩
  · intro ha11
    have hdvd11 : 11 ∣ numDerangements (n % 11) := hdvd_iff.mp ha11
    have h59 : n % 11 = 5 ∨ n % 11 = 9 := by
      rcases hn11 with h | h | h | h | h | h
      · exact absurd (h ▸ hdvd11) (hdiv_r 3 (Or.inl rfl))
      · exact Or.inl h
      · exact absurd (h ▸ hdvd11) (hdiv_r 6 (Or.inr (Or.inl rfl)))
      · exact absurd (h ▸ hdvd11) (hdiv_r 8 (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr h
      · exact absurd (h ▸ hdvd11) (hdiv_r 10 (Or.inr (Or.inr (Or.inr rfl))))
    have hdvdSq : 11 ^ 2 ∣ numDerangements n := by
      rw [heq]; exact pow_dvd_pow_of_dvd ha11 2
    have hzero : ((11 ^ 2 : ℕ) : ℤ) ∣ ((-1 : ℤ) ^ n * (numDerangements n : ℤ)) :=
      (A000166.dvd_signed_iff (11 ^ 2) n).mpr hdvdSq
    have hs10 : ((-1 : ℤ) ^ 10 * (numDerangements 10 : ℤ)) ≡ (1 : ℤ) [ZMOD (11 : ℤ)] := by
      have hm := (sMod_modEq (p := 11) (by decide) 10).symm
      have hv : sMod 11 10 = 1 := by decide
      simpa [hv] using hm
    let k := n / 11
    rcases h59 with h5 | h9
    · have hnk : k * 11 + 5 = n := by dsimp [k]; omega
      have hlift := signed_mod_sq_lift (p := 11) (by decide) hs10 k 5
      have hpair : liftPair 11 1 5 = (77, 5) := by decide
      rw [hnk, hpair] at hlift
      have hdiv : ((11 ^ 2 : ℕ) : ℤ) ∣ 77 + (k : ℤ) * 11 * 5 :=
        Int.modEq_zero_iff_dvd.mp (hlift.symm.trans (Int.modEq_zero_iff_dvd.mpr hzero))
      have hlin : (11 : ℤ) ∣ 7 + (k : ℤ) * 5 := by
        obtain ⟨c, hc⟩ := hdiv
        refine ⟨c, ?_⟩; push_cast at hc; linarith
      have hk3 : k % 11 = 3 := by
        obtain ⟨c, hc⟩ := hlin
        have hmul : (11 : ℤ) ∣ 9 * (7 + (k : ℤ) * 5) := ⟨9 * c, by linarith⟩
        obtain ⟨q, hq⟩ := hmul
        have hrem : (k : ℤ) % 11 = 3 := by omega
        exact_mod_cast hrem
      have h38 : n % 121 = 38 := by omega
      simp [h38]
    · have hnk : k * 11 + 9 = n := by dsimp [k]; omega
      have hlift := signed_mod_sq_lift (p := 11) (by decide) hs10 k 9
      have hpair : liftPair 11 1 9 = (88, 7) := by decide
      rw [hnk, hpair] at hlift
      have hdiv : ((11 ^ 2 : ℕ) : ℤ) ∣ 88 + (k : ℤ) * 11 * 7 :=
        Int.modEq_zero_iff_dvd.mp (hlift.symm.trans (Int.modEq_zero_iff_dvd.mpr hzero))
      have hlin : (11 : ℤ) ∣ 8 + (k : ℤ) * 7 := by
        obtain ⟨c, hc⟩ := hdiv
        refine ⟨c, ?_⟩; push_cast at hc; linarith
      have hk2 : k % 11 = 2 := by
        obtain ⟨c, hc⟩ := hlin
        have hmul : (11 : ℤ) ∣ 8 * (8 + (k : ℤ) * 7) := ⟨8 * c, by linarith⟩
        obtain ⟨q, hq⟩ := hmul
        have hrem : (k : ℤ) % 11 = 2 := by omega
        exact_mod_cast hrem
      have h31 : n % 121 = 31 := by omega
      simp [h31]
  · intro hna11
    have hndvd : ¬ 11 ∣ numDerangements (n % 11) := fun h => hna11 (hdvd_iff.mpr h)
    rcases hn11 with h | h | h | h | h | h
    · simp [h]
    · exact absurd (h ▸ hdiv_59.1) hndvd
    · simp [h]
    · simp [h]
    · exact absurd (h ▸ hdiv_59.2) hndvd
    · simp [h]

private lemma clause_factorization {n a : ℕ} (hn : 10000 < n)
    (heq : numDerangements n = a ^ 2) (hnot11 : ¬ 11 ∣ n - 1) :
    ∃ u v w : ℕ, Squarefree u ∧ n - 1 = u * v ^ 2 ∧ a = u * v * w ∧
      numDerangements (n - 2) + numDerangements (n - 1) = u * w ^ 2 ∧
      (11 ∣ a ↔ 11 ∣ w) ∧ (∀ p : ℕ, p.Prime → p ∣ u →
        ((-1 : ℤ) ^ (p - 1) * numDerangements (p - 1)) ≡ 1 [ZMOD (p : ℤ)]) := by
  obtain ⟨u, v, huv, hsf⟩ := Nat.sq_mul_squarefree (n - 1)
  have hshape : n - 1 = u * v ^ 2 := by rw [← huv, mul_comm]
  have hu_pos : 0 < u := by
    by_contra h
    have hu0 : u = 0 := by omega
    rw [hu0, zero_mul] at hshape
    omega
  have hv_pos : 0 < v := by
    by_contra h
    have hv0 : v = 0 := by omega
    rw [hv0] at hshape
    simp at hshape
    omega
  set C := numDerangements (n - 2) + numDerangements (n - 1)
  have hrec : numDerangements n = (n - 1) * C := by
    have h := numDerangements_add_two (n - 2)
    rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at h
    exact h
  have ha2 : a ^ 2 = u * v ^ 2 * C := by rw [← heq, hrec, hshape]
  have hv_dvd_a : v ∣ a := by
    have hsq : v ^ 2 ∣ a ^ 2 := ⟨u * C, by rw [ha2]; ring⟩
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hsq
  obtain ⟨b, hb⟩ := hv_dvd_a
  have hb2 : b ^ 2 = u * C := by
    have h1 : v ^ 2 * b ^ 2 = v ^ 2 * (u * C) := by
      calc
        v ^ 2 * b ^ 2 = (v * b) ^ 2 := by ring
        _ = a ^ 2 := by rw [hb]
        _ = u * v ^ 2 * C := ha2
        _ = v ^ 2 * (u * C) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h1
  have hu_dvd_b : u ∣ b := (hsf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp ⟨C, hb2⟩
  obtain ⟨w, hw⟩ := hu_dvd_b
  have ha_eq : a = u * v * w := by rw [hb, hw]; ring
  have hC_eq : C = u * w ^ 2 := by
    have h1 : u * C = u * (u * w ^ 2) := by
      calc
        u * C = b ^ 2 := hb2.symm
        _ = (u * w) ^ 2 := by rw [hw]
        _ = u * (u * w ^ 2) := by ring
    exact Nat.eq_of_mul_eq_mul_left hu_pos h1
  have h11_iff : 11 ∣ a ↔ 11 ∣ w := by
    have hp11 : Nat.Prime 11 := by decide
    have hnu : ¬ 11 ∣ u := fun h => hnot11 (hshape ▸ dvd_mul_of_dvd_left h _)
    have hnv : ¬ 11 ∣ v := fun h => hnot11 (hshape ▸ dvd_mul_of_dvd_right (dvd_pow h (by decide)) _)
    rw [ha_eq, hp11.dvd_mul, hp11.dvd_mul]
    tauto
  refine ⟨u, v, w, hsf, hshape, ha_eq, hC_eq, h11_iff, ?_⟩
  intro p hp hpu
  by_contra hnot
  have hpd : p ∣ n - 1 := hshape ▸ dvd_mul_of_dvd_left hpu _
  have h2dvd := A000166.power_exponent_dvd_inherited_factorization (by omega) hp hpd hnot heq
  have hu_le : u.factorization p ≤ 1 :=
    (Nat.squarefree_iff_factorization_le_one (by omega)).mp hsf p
  have hu_pos_p : 0 < u.factorization p := hp.factorization_pos_of_dvd (by omega) hpu
  have hu_eq1 : u.factorization p = 1 := by omega
  have hfac : (n - 1).factorization p = 1 + 2 * v.factorization p := by
    rw [hshape, Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply,
      hu_eq1, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  rw [hfac] at h2dvd
  obtain ⟨r, hr⟩ := h2dvd
  omega

end A000166_H1

theorem OMA.solution : OMA.R_oeis_a000166_R1_H2_R3.H1 := by
  intro n a hn he heq
  have hfive : ∀ d : ℕ, d ∣ n - 5 → d % 11 ∈ ({0, 1, 3, 4, 5, 9} : Finset ℕ) :=
    fun d hd => A000166_H1.clause_five hn he heq hd
  have hseven := A000166_H1.clause_seven hn he heq
  have hat103 : n % 103 = 7 → n % 8 = 4 ∧ n % 10609 = 4642 :=
    fun h => A000166_H1.clause_at103 hn he heq hseven h
  obtain ⟨hat121, hat11, hnot11⟩ := A000166_H1.clause_eleven hn heq hfive
  exact ⟨hfive, hseven, hat103, hat121, hat11,
    A000166_H1.clause_factorization hn heq hnot11⟩
