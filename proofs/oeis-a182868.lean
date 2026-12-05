import OMAStatements.S_oeis_a182868

/-!
# OEIS A182868: Quadratic Ulam spiral labels on cardinal axes

Proves `OMA.S_oeis_a182868.Statement` by computing closed-form quadratic coordinates for
`corner (4 * m + q)` (`q : Fin 4`) and verifying the `At` witnesses for `r = 0` by `decide`
and for `r = r' + 1` across all 16 pairs `(f, j : Fin 4)`.
-/

namespace OMA.S_oeis_a182868.Proof

private lemma dir_four_mul_add (m q : ℕ) :
    dir (4 * m + q) = dir q := by
  simp only [dir, show (4 * m + q) % 4 = q % 4 by omega]

private lemma legLength_four_mul_add (m q : ℕ) (_hq : q < 4) :
    legLength (4 * m + q) = 2 * m + q / 2 + 1 := by
  simp only [legLength]
  omega

private def corner4 (m : ℕ) (q : Fin 4) : ℕ × (ℤ × ℤ) :=
  match q with
  | 0 => (4 * m ^ 2 + 2 * m, (-(m : ℤ), (m : ℤ)))
  | 1 => (4 * m ^ 2 + 4 * m + 1, ((m : ℤ) + 1, (m : ℤ)))
  | 2 => (4 * m ^ 2 + 6 * m + 2, ((m : ℤ) + 1, -(m : ℤ) - 1))
  | 3 => (4 * m ^ 2 + 8 * m + 4, (-(m : ℤ) - 1, -(m : ℤ) - 1))

private lemma corner_four_mul (m : ℕ) : corner (4 * m) = corner4 m 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have h0 : 4 * (m + 1) = 4 * m + 3 + 1 := by omega
      have h3 : 4 * m + 3 = (4 * m + 2) + 1 := by omega
      have h2 : 4 * m + 2 = (4 * m + 1) + 1 := by omega
      have h1 : 4 * m + 1 = (4 * m + 0) + 1 := by omega
      rw [h0, corner, h3, corner, h2, corner, h1, corner,
        show 4 * m + 0 = 4 * m by omega, ih]
      rw [legLength_four_mul_add m 3 (by decide), dir_four_mul_add m 3,
        legLength_four_mul_add m 2 (by decide), dir_four_mul_add m 2,
        legLength_four_mul_add m 1 (by decide), dir_four_mul_add m 1,
        show 4 * m = 4 * m + 0 by omega,
        legLength_four_mul_add m 0 (by decide), dir_four_mul_add m 0]
      have hd0 : dir 0 = (1, 0) := by decide
      have hd1 : dir 1 = (0, -1) := by decide
      have hd2 : dir 2 = (-1, 0) := by decide
      have hd3 : dir 3 = (0, 1) := by decide
      simp only [corner4, hd0, hd1, hd2, hd3]
      ext <;> push_cast <;> ring

private lemma corner_eq (m : ℕ) (q : Fin 4) :
    corner (4 * m + q.val) = corner4 m q := by
  fin_cases q <;> dsimp
  · simpa using corner_four_mul m
  · rw [corner, corner_four_mul, show 4 * m = 4 * m + 0 by omega,
      legLength_four_mul_add m 0 (by decide), dir_four_mul_add m 0]
    have hd0 : dir 0 = (1, 0) := by decide
    simp only [corner4, hd0]
    ext <;> push_cast <;> ring
  · rw [show 4 * m + 2 = (4 * m + 1) + 1 by omega, corner, corner, corner_four_mul,
      legLength_four_mul_add m 1 (by decide), dir_four_mul_add m 1,
      show 4 * m = 4 * m + 0 by omega,
      legLength_four_mul_add m 0 (by decide), dir_four_mul_add m 0]
    have hd0 : dir 0 = (1, 0) := by decide
    have hd1 : dir 1 = (0, -1) := by decide
    simp only [corner4, hd0, hd1]
    ext <;> push_cast <;> ring
  · rw [show 4 * m + 3 = (4 * m + 2) + 1 by omega, corner,
      show 4 * m + 2 = (4 * m + 1) + 1 by omega, corner, corner, corner_four_mul,
      legLength_four_mul_add m 2 (by decide), dir_four_mul_add m 2,
      legLength_four_mul_add m 1 (by decide), dir_four_mul_add m 1,
      show 4 * m = 4 * m + 0 by omega,
      legLength_four_mul_add m 0 (by decide), dir_four_mul_add m 0]
    have hd0 : dir 0 = (1, 0) := by decide
    have hd1 : dir 1 = (0, -1) := by decide
    have hd2 : dir 2 = (-1, 0) := by decide
    simp only [corner4, hd0, hd1, hd2]
    ext <;> push_cast <;> ring

private lemma gcd_four_mul_add (r a b : ℕ) :
    ((4 * r + a) * (4 * r + b)).gcd 4 = (a * b).gcd 4 := by
  rw [Nat.gcd_comm, Nat.gcd_rec, Nat.mul_mod, Nat.add_mod (4 * r) a 4,
    Nat.add_mod (4 * r) b 4]
  simp only [Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
  rw [← Nat.mul_mod, ← Nat.gcd_rec, Nat.gcd_comm]

private def cVal : Fin 4 → ℕ
  | 0 => 1 | 1 => 3 | 2 => 1 | 3 => 5

private lemma cVal_eq (f : Fin 4) : (![1, 3, 1, 5] : Fin 4 → ℕ) f = cVal f := by
  fin_cases f <;> decide

private def fSub : Fin 4 → ℤ
  | 2 => 4 | _ => 0

private lemma fSub_eq (f : Fin 4) : (if f = 2 then (4 : ℤ) else 0) = fSub f := by
  fin_cases f <;> decide

private def gcdVal : Fin 4 → Fin 4 → ℤ
  | 0, 0 => 4 | 0, 1 => 2 | 0, 2 => 2 | 0, 3 => 4
  | 1, 0 => 4 | 1, 1 => 4 | 1, 2 => 2 | 1, 3 => 2
  | 2, 0 => 4 | 2, 1 => 2 | 2, 2 => 2 | 2, 3 => 4
  | 3, 0 => 4 | 3, 1 => 2 | 3, 2 => 2 | 3, 3 => 4

private lemma gcdVal_eq (f j : Fin 4) :
    ((j.val * (j.val + cVal f)).gcd 4 : ℤ) = gcdVal f j := by
  fin_cases f <;> fin_cases j <;> decide

private def strideVal : Fin 4 → Fin 4 → ℤ
  | 0, 1 => 2 | 0, 2 => 2
  | 1, 2 => 2 | 1, 3 => 2
  | 2, 1 => 2 | 2, 2 => 2
  | 3, 1 => 2 | 3, 2 => 2
  | _, _ => 1

private lemma strideVal_eq (f j : Fin 4) : stride f j = strideVal f j := by
  fin_cases f <;> fin_cases j <;> decide

private def centerVal : Fin 4 → Fin 4 → ℤ
  | 0, 0 => 0  | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => 0
  | 1, 0 => 0  | 1, 1 => 0  | 1, 2 => -1 | 1, 3 => -1
  | 2, 0 => -1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => -1
  | 3, 0 => -1 | 3, 1 => -3 | 3, 2 => -3 | 3, 3 => -1

private lemma centerVal_eq (f j : Fin 4) : center f j = centerVal f j := by
  fin_cases f <;> fin_cases j <;> decide

private def dirVal : Fin 4 → ℤ × ℤ
  | 0 => (1, 0) | 1 => (0, -1) | 2 => (-1, 0) | 3 => (0, 1)

private lemma dirVal_eq (q : Fin 4) : dir q.val = dirVal q := by
  fin_cases q <;> decide

private def siteSucc (f j : Fin 4) (r' : ℕ) : ℤ × ℤ :=
  let R1 : ℤ := (r' + 1 : ℕ)
  let R2 : ℤ := (r' + 2 : ℕ)
  match f, j with
  | 0, 0 => (-R1, 0) | 0, 1 => (0, R1)  | 0, 2 => (R2, 0)  | 0, 3 => (0, -R2)
  | 1, 0 => (0, R1)  | 1, 1 => (R2, 0)  | 1, 2 => (0, -R2) | 1, 3 => (-R2, 0)
  | 2, 0 => (-R1, 0) | 2, 1 => (0, R1)  | 2, 2 => (R2, 0)  | 2, 3 => (0, -R2)
  | 3, 0 => (R2, 0)  | 3, 1 => (0, -R2) | 3, 2 => (-R2, 0) | 3, 3 => (0, R2)

private lemma siteSucc_eq (f j : Fin 4) (r' : ℕ) :
    site f j (r' + 1) = siteSucc f j r' := by
  fin_cases f <;> fin_cases j <;> rfl

private def fixedSucc (f j : Fin 4) (r' : ℕ) : ℤ × ℤ :=
  let t : ℤ := (r' + 1 : ℕ)
  let R : ℤ := (r' + 2 : ℕ)
  match f, j with
  | 0, 0 => (-t, 1) | 0, 1 => (1, t)  | 0, 2 => (R, -1)  | 0, 3 => (-1, -R)
  | 1, 0 => (1, t)  | 1, 1 => (R, -1) | 1, 2 => (0, -R)  | 1, 3 => (-R, 0)
  | 2, 0 => (-t, 0) | 2, 1 => (0, t)  | 2, 2 => (R, 0)   | 2, 3 => (0, -R)
  | 3, 0 => (R, 0)  | 3, 1 => (1, -R) | 3, 2 => (-R, -1) | 3, 3 => (0, R)

private lemma fixedSucc_eq (f j : Fin 4) (r' : ℕ) :
    fixedSite f j (r' + 1) = fixedSucc f j r' := by
  fin_cases f <;> fin_cases j <;> rfl

private def wSite0 : Fin 4 → Fin 4 → ℕ × ℕ
  | 0, 0 => (0, 0) | 0, 1 => (0, 0) | 0, 2 => (1, 0) | 0, 3 => (2, 1)
  | 1, 0 => (0, 0) | 1, 1 => (1, 0) | 1, 2 => (2, 1) | 1, 3 => (3, 1)
  | 2, 0 => (0, 0) | 2, 1 => (0, 0) | 2, 2 => (1, 0) | 2, 3 => (2, 1)
  | 3, 0 => (1, 0) | 3, 1 => (2, 1) | 3, 2 => (3, 1) | 3, 3 => (4, 1)

private def wFixed0 : Fin 4 → Fin 4 → ℕ × ℕ
  | 0, 0 => (1, 0) | 0, 1 => (1, 0) | 0, 2 => (2, 0) | 0, 3 => (3, 0)
  | 1, 0 => (1, 0) | 1, 1 => (2, 0) | 1, 2 => (2, 1) | 1, 3 => (3, 1)
  | 2, 0 => (0, 0) | 2, 1 => (0, 0) | 2, 2 => (1, 0) | 2, 3 => (2, 1)
  | 3, 0 => (1, 0) | 3, 1 => (2, 0) | 3, 2 => (3, 0) | 3, 3 => (4, 1)

private def wSite1 : Fin 4 → Fin 4 → ℕ × Fin 4 × ℕ
  | 0, 0 => (0, 3, 1) | 0, 1 => (1, 0, 1) | 0, 2 => (1, 1, 1) | 0, 3 => (1, 2, 2)
  | 1, 0 => (1, 0, 1) | 1, 1 => (1, 1, 1) | 1, 2 => (1, 2, 2) | 1, 3 => (1, 3, 2)
  | 2, 0 => (0, 3, 1) | 2, 1 => (1, 0, 1) | 2, 2 => (1, 1, 1) | 2, 3 => (1, 2, 2)
  | 3, 0 => (1, 1, 1) | 3, 1 => (1, 2, 2) | 3, 2 => (1, 3, 2) | 3, 3 => (2, 0, 2)

private def wFixed1 : Fin 4 → Fin 4 → ℕ × Fin 4 × ℕ
  | 0, 0 => (0, 3, 2) | 0, 1 => (1, 0, 2) | 0, 2 => (1, 1, 2) | 0, 3 => (1, 2, 3)
  | 1, 0 => (1, 0, 2) | 1, 1 => (1, 1, 2) | 1, 2 => (1, 2, 2) | 1, 3 => (1, 3, 2)
  | 2, 0 => (0, 3, 1) | 2, 1 => (1, 0, 1) | 2, 2 => (1, 1, 1) | 2, 3 => (1, 2, 2)
  | 3, 0 => (1, 1, 1) | 3, 1 => (1, 2, 1) | 3, 2 => (1, 3, 1) | 3, 3 => (2, 0, 2)

private lemma at_of_witness (f j : Fin 4) (r' : ℕ) (org st : ℤ) (pos : ℤ × ℤ)
    (m_add : ℕ) (q : Fin 4) (k_off : ℕ)
    (hlen : r' + k_off ≤ 2 * (r' + m_add) + q.val / 2 + 1)
    (hlbl : ((((4 * (r' + 1) + j.val) * (4 * (r' + 1) + j.val + cVal f) : ℕ) : ℤ) -
        fSub f) =
      gcdVal f j * (org + st * ((corner4 (r' + m_add) q).1 + (r' + k_off) : ℕ)))
    (hpos : pos = ((corner4 (r' + m_add) q).2.1 + (r' + k_off : ℕ) * (dirVal q).1,
        (corner4 (r' + m_add) q).2.2 + (r' + k_off : ℕ) * (dirVal q).2)) :
    At org st (row f (4 * (r' + 1) + j.val)) pos := by
  refine ⟨4 * (r' + m_add) + q.val, r' + k_off, ?_, ?_, ?_⟩
  · rw [legLength_four_mul_add _ _ q.isLt]
    exact hlen
  · dsimp only [row]
    rw [cVal_eq, fSub_eq]
    have hadd : 4 * (r' + 1) + j.val + cVal f = 4 * (r' + 1) + (j.val + cVal f) := by omega
    have hgcd : ((4 * (r' + 1) + j.val) * (4 * (r' + 1) + j.val + cVal f)).gcd 4 =
        (j.val * (j.val + cVal f)).gcd 4 := by
      rw [hadd, gcd_four_mul_add]
    have hgpos : 0 < (j.val * (j.val + cVal f)).gcd 4 :=
      Nat.gcd_pos_of_pos_right _ (by decide)
    rw [hgcd, gcdVal_eq, corner_eq]
    have hne : gcdVal f j ≠ 0 := by
      rw [← gcdVal_eq]
      exact Nat.cast_ne_zero.mpr hgpos.ne'
    refine Int.ediv_eq_of_eq_mul_left hne ?_
    rw [hlbl, mul_comm]
  · rw [corner_eq, dir_four_mul_add, dirVal_eq]
    exact hpos

end OMA.S_oeis_a182868.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a182868.main := by
  intro f j r
  cases r with
  | zero =>
      constructor
      · refine ⟨(OMA.S_oeis_a182868.Proof.wSite0 f j).1,
          (OMA.S_oeis_a182868.Proof.wSite0 f j).2, ?_, ?_, ?_⟩ <;>
          fin_cases f <;> fin_cases j <;> decide
      · refine ⟨(OMA.S_oeis_a182868.Proof.wFixed0 f j).1,
          (OMA.S_oeis_a182868.Proof.wFixed0 f j).2, ?_, ?_, ?_⟩ <;>
          fin_cases f <;> fin_cases j <;> decide
  | succ r' =>
      constructor
      · rw [OMA.S_oeis_a182868.Proof.centerVal_eq,
          OMA.S_oeis_a182868.Proof.strideVal_eq,
          OMA.S_oeis_a182868.Proof.siteSucc_eq]
        refine OMA.S_oeis_a182868.Proof.at_of_witness f j r' _ _ _
          (OMA.S_oeis_a182868.Proof.wSite1 f j).1
          (OMA.S_oeis_a182868.Proof.wSite1 f j).2.1
          (OMA.S_oeis_a182868.Proof.wSite1 f j).2.2 ?_ ?_ ?_
        · fin_cases f <;> fin_cases j <;>
            (dsimp only [OMA.S_oeis_a182868.Proof.wSite1]; omega)
        · fin_cases f <;> fin_cases j <;>
            (dsimp only [OMA.S_oeis_a182868.Proof.wSite1, OMA.S_oeis_a182868.Proof.cVal,
              OMA.S_oeis_a182868.Proof.fSub, OMA.S_oeis_a182868.Proof.gcdVal,
              OMA.S_oeis_a182868.Proof.centerVal, OMA.S_oeis_a182868.Proof.strideVal,
              OMA.S_oeis_a182868.Proof.corner4];
             push_cast; ring)
        · fin_cases f <;> fin_cases j <;>
            (dsimp only [OMA.S_oeis_a182868.Proof.wSite1, OMA.S_oeis_a182868.Proof.siteSucc,
              OMA.S_oeis_a182868.Proof.corner4, OMA.S_oeis_a182868.Proof.dirVal];
             ext <;> push_cast <;> ring)
      · rw [OMA.S_oeis_a182868.Proof.strideVal_eq,
          OMA.S_oeis_a182868.Proof.fixedSucc_eq]
        refine OMA.S_oeis_a182868.Proof.at_of_witness f j r' _ _ _
          (OMA.S_oeis_a182868.Proof.wFixed1 f j).1
          (OMA.S_oeis_a182868.Proof.wFixed1 f j).2.1
          (OMA.S_oeis_a182868.Proof.wFixed1 f j).2.2 ?_ ?_ ?_
        · fin_cases f <;> fin_cases j <;>
            (dsimp only [OMA.S_oeis_a182868.Proof.wFixed1]; omega)
        · fin_cases f <;> fin_cases j <;>
            (dsimp only [OMA.S_oeis_a182868.Proof.wFixed1, OMA.S_oeis_a182868.Proof.cVal,
              OMA.S_oeis_a182868.Proof.fSub, OMA.S_oeis_a182868.Proof.gcdVal,
              OMA.S_oeis_a182868.Proof.strideVal, OMA.S_oeis_a182868.Proof.corner4];
             push_cast; ring)
        · fin_cases f <;> fin_cases j <;>
            (dsimp only [OMA.S_oeis_a182868.Proof.wFixed1, OMA.S_oeis_a182868.Proof.fixedSucc,
              OMA.S_oeis_a182868.Proof.corner4, OMA.S_oeis_a182868.Proof.dirVal];
             ext <;> push_cast <;> ring)
