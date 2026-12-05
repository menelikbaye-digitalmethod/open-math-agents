import OMAStatements.S_mo_179540
import Mathlib

namespace OMA.P_mo_179540

open Matrix Polynomial

/-- Companion-like `(p - 1) × (p - 1)` integer matrix of `Φ_p(X) = 1 + X + ... + X^{p-1}`:
    for `j < p - 2`, sends `e_j ↦ e_{j+1}`; for `j = p - 2`, sends `e_{p-2} ↦ -∑ e_i`. -/
def compMat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j =>
    if j.1 + 1 < m then
      if i.1 = j.1 + 1 then 1 else 0
    else
      -1

/-- Block-diagonal embedding of an `m × m` matrix into `n × n` with identity padding. -/
def padMat (m n : ℕ) (M : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if hi : i.1 < m then
      if hj : j.1 < m then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if i = j then 1 else 0

lemma padMat_one (m n : ℕ) : padMat m n (1 : Matrix (Fin m) (Fin m) ℤ) = 1 := by
  ext i j
  simp only [padMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hi : i.1 < m
  · by_cases hj : j.1 < m
    · simp only [hi, hj, ↓reduceDIte]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.1, hi⟩ : Fin m) ≠ ⟨j.1, hj⟩ := fun h => hij (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
        simp [hij, hne]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [hi, hj, hij]
  · simp [hi]

lemma padMat_mul (m n : ℕ) (hmn : m ≤ n) (A B : Matrix (Fin m) (Fin m) ℤ) :
    padMat m n (A * B) = padMat m n A * padMat m n B := by
  ext i j
  simp only [padMat, Matrix.of_apply, Matrix.mul_apply]
  by_cases hi : i.1 < m
  · by_cases hj : j.1 < m
    · simp only [hi, hj, ↓reduceDIte]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun k : Fin n => k.1 < m))]
      · refine Finset.sum_bij (fun (k : Fin n) (hk : k ∈ Finset.univ.filter fun k : Fin n => k.1 < m) =>
            (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin m)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ hab
          exact Fin.ext (by simpa using congrArg Fin.val hab)
        · intro k _
          exact ⟨⟨k.1, lt_of_lt_of_le k.2 hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
        · intro k hk
          have hk' : k.1 < m := (Finset.mem_filter.mp hk).2
          simp [hk']
      · intro k _ hk
        have hk' : ¬ k.1 < m := by simpa using hk
        simp [hk']
    · simp only [hi, hj, ↓reduceDIte]
      symm
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k.1 < m
      · simp [hk]
      · simp [hk]
  · simp only [hi, ↓reduceDIte]
    symm
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hi, hij]
    · intro k _ hki
      have hik : i ≠ k := Ne.symm hki
      simp [hik]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'

lemma padMat_pow (m n : ℕ) (hmn : m ≤ n) (A : Matrix (Fin m) (Fin m) ℤ) (k : ℕ) :
    padMat m n (A ^ k) = (padMat m n A) ^ k := by
  induction k with
  | zero => simp [padMat_one]
  | succ k ih => rw [pow_succ, pow_succ, padMat_mul m n hmn, ih]

lemma compMat_mulVec_single {m : ℕ} (j : Fin m) (hj : j.1 + 1 < m) :
    (compMat m).mulVec (Pi.single j 1) = Pi.single ⟨j.1 + 1, hj⟩ 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, compMat, Matrix.of_apply, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, mul_one, hj]
    by_cases h : i = ⟨j.1 + 1, hj⟩
    · subst h; simp
    · have h' : i.1 ≠ j.1 + 1 := fun heq => h (Fin.ext heq)
      simp [h, h']
  · intro k _ hkj; simp [hkj]
  · intro hj'; exact absurd (Finset.mem_univ j) hj'

lemma compMat_mulVec_last {m : ℕ} (hm : 0 < m) :
    (compMat m).mulVec (Pi.single ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ 1) =
      fun _ => (-1 : ℤ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, compMat, Matrix.of_apply, Pi.single_apply]
  rw [Finset.sum_eq_single ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩]
  · have hnot : ¬ (m - 1 + 1 < m) := by omega
    simp [hnot]
  · intro k _ hk; simp [hk]
  · intro h'; exact absurd (Finset.mem_univ _) h'

lemma compMat_mulVec_allOnes {m : ℕ} (hm : 0 < m) :
    (compMat m).mulVec (fun _ => (-1 : ℤ)) = Pi.single ⟨0, hm⟩ 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, compMat, Matrix.of_apply, Pi.single_apply]
  by_cases hi0 : i.1 = 0
  · have hi : i = ⟨0, hm⟩ := Fin.ext hi0
    subst hi
    rw [Finset.sum_eq_single ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩]
    · have hnot : ¬ (m - 1 + 1 < m) := by omega
      simp [hnot]
    · intro k _ hk
      have hk' : k.1 + 1 < m := by
        have hlt := k.2
        have hne : k.1 ≠ m - 1 := fun h => hk (Fin.ext h)
        omega
      simp [hk']
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · have hi_ne : i ≠ ⟨0, hm⟩ := fun h => hi0 (congrArg Fin.val h)
    simp only [hi_ne, ↓reduceIte]
    have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
    have hpred_lt : i.1 - 1 < m := by omega
    let j0 : Fin m := ⟨i.1 - 1, hpred_lt⟩
    let jlast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
    have hne : j0 ≠ jlast := by
      intro h
      have hv : i.1 - 1 = m - 1 := congrArg Fin.val h
      omega
    have hsum : (∑ k : Fin m, (if k.1 + 1 < m then if i.1 = k.1 + 1 then (1 : ℤ) else 0 else -1) * (-1)) =
        ((if j0.1 + 1 < m then if i.1 = j0.1 + 1 then (1 : ℤ) else 0 else -1) * (-1)) +
        ((if jlast.1 + 1 < m then if i.1 = jlast.1 + 1 then (1 : ℤ) else 0 else -1) * (-1)) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({j0, jlast} : Finset (Fin m)))]
      · rw [Finset.sum_pair hne]
      · intro k _ hk
        have hkj0 : k ≠ j0 := fun h => hk (by simp [h])
        have hkjlast : k ≠ jlast := fun h => hk (by simp [h])
        have hklt : k.1 + 1 < m := by
          have hne' : k.1 ≠ m - 1 := fun h => hkjlast (Fin.ext h)
          omega
        have hki : i.1 ≠ k.1 + 1 := by
          intro h
          apply hkj0
          apply Fin.ext
          dsimp [j0]; omega
        simp [hklt, hki]
    rw [hsum]
    have hj0_lt : j0.1 + 1 < m := by dsimp [j0]; omega
    have hj0_eq : i.1 = j0.1 + 1 := by dsimp [j0]; omega
    have hjlast_not : ¬ (jlast.1 + 1 < m) := by dsimp [jlast]; omega
    simp [hj0_lt, hj0_eq, hjlast_not]

lemma compMat_pow_mulVec_single {m : ℕ} (hm : 0 < m) (k : ℕ) (hk : k < m) :
    ((compMat m) ^ k).mulVec (Pi.single ⟨0, hm⟩ 1) = Pi.single ⟨k, hk⟩ 1 := by
  induction k with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (Nat.lt_of_succ_lt hk)]
    exact compMat_mulVec_single ⟨k, Nat.lt_of_succ_lt hk⟩ hk

lemma compMat_pow_succ_eq_one {m : ℕ} (hm : 0 < m) :
    (compMat m) ^ (m + 1) = 1 := by
  have h0 : ((compMat m) ^ (m + 1)).mulVec (Pi.single ⟨0, hm⟩ 1) = Pi.single ⟨0, hm⟩ 1 := by
    have h1 : m + 1 = 1 + 1 + (m - 1) := by omega
    rw [h1, pow_add, pow_add, pow_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [compMat_pow_mulVec_single hm (m - 1) (Nat.sub_lt hm Nat.one_pos)]
    rw [compMat_mulVec_last hm, compMat_mulVec_allOnes hm]
  ext i j
  have hj : ((compMat m) ^ (m + 1)).mulVec (Pi.single j 1) = Pi.single j 1 := by
    have hjm : Pi.single j (1 : ℤ) = ((compMat m) ^ j.1).mulVec (Pi.single ⟨0, hm⟩ 1) :=
      (compMat_pow_mulVec_single hm j.1 j.2).symm
    rw [hjm, Matrix.mulVec_mulVec, ← pow_add, Nat.add_comm (m + 1) j.1, pow_add,
      ← Matrix.mulVec_mulVec, h0]
  have hcol : ((compMat m) ^ (m + 1)) i j = ((compMat m) ^ (m + 1)).mulVec (Pi.single j 1) i := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol, hj, Pi.single_apply, Matrix.one_apply]

lemma compMat_ne_one {m : ℕ} (hm : 0 < m) : compMat m ≠ 1 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin m) (Fin m) ℤ => M ⟨0, hm⟩ ⟨0, hm⟩) h
  simp only [compMat, Matrix.of_apply, Matrix.one_apply_eq] at h00
  split_ifs at h00 <;> omega

lemma exists_orderOf_prime {n p : ℕ} (hp : p.Prime) (hpn : p - 1 ≤ n) :
    ∃ A : GL (Fin n) ℤ, orderOf A = p := by
  have hm : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  let M : Matrix (Fin n) (Fin n) ℤ := padMat (p - 1) n (compMat (p - 1))
  have hMp : M ^ p = 1 := by
    have hpow : (compMat (p - 1)) ^ p = 1 := by
      have h1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.pos).symm
      conv_lhs => arg 2; rw [h1]
      exact compMat_pow_succ_eq_one hm
    rw [← padMat_pow (p - 1) n hpn, hpow, padMat_one]
  have hMinv : M * M ^ (p - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hp.pos, hMp]
  have hMinv' : M ^ (p - 1) * M = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hp.pos, hMp]
  let A : GL (Fin n) ℤ := ⟨M, M ^ (p - 1), hMinv, hMinv'⟩
  have hAp : A ^ p = 1 := by
    ext : 1
    exact hMp
  have hAne : A ≠ 1 := by
    intro h
    have hM1 : M = 1 := congrArg Units.val h
    apply compMat_ne_one hm
    ext i j
    have hij := congrArg (fun X : Matrix (Fin n) (Fin n) ℤ =>
      X ⟨i.1, lt_of_lt_of_le i.2 hpn⟩ ⟨j.1, lt_of_lt_of_le j.2 hpn⟩) hM1
    simpa [M, padMat, i.2, j.2, Matrix.one_apply, Fin.ext_iff] using hij
  refine ⟨A, ?_⟩
  have hdvd : orderOf A ∣ p := orderOf_dvd_of_pow_eq_one hAp
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
  · exact absurd (orderOf_eq_one_iff.mp h1) hAne
  · exact hp'

lemma prime_sub_one_le_of_exists_order {n p : ℕ} (hp : p.Prime)
    (A : GL (Fin n) ℤ) (hord : orderOf A = p) : p - 1 ≤ n := by
  let f : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℚ :=
    RingHom.mapMatrix (Int.castRingHom ℚ)
  let M : Matrix (Fin n) (Fin n) ℚ := f (A : Matrix (Fin n) (Fin n) ℤ)
  have hMp : M ^ p = 1 := by
    have hAp : (A : Matrix (Fin n) (Fin n) ℤ) ^ p = 1 := by
      have : A ^ p = 1 := by rw [← hord]; exact pow_orderOf_eq_one A
      exact congrArg Units.val this
    calc
      M ^ p = f ((A : Matrix (Fin n) (Fin n) ℤ) ^ p) := (map_pow f _ p).symm
      _ = f 1 := by rw [hAp]
      _ = 1 := map_one f
  have hMne : M ≠ 1 := by
    intro h
    have hA1 : (A : Matrix (Fin n) (Fin n) ℤ) = 1 := by
      ext i j
      have hij := congrArg (fun X : Matrix (Fin n) (Fin n) ℚ => X i j) h
      have hMij : M i j = ((A : Matrix (Fin n) (Fin n) ℤ) i j : ℚ) := rfl
      rw [hMij] at hij
      simp only [Matrix.one_apply] at hij ⊢
      split_ifs at hij ⊢
      · simpa using hij
      · simpa using hij
    have hAu : A = 1 := Units.ext hA1
    rw [hAu, orderOf_one] at hord
    exact hp.ne_one hord.symm
  have hroot : aeval M (X ^ p - 1 : ℚ[X]) = 0 := by
    simp [hMp]
  have hmin_dvd_xp : minpoly ℚ M ∣ (X ^ p - 1 : ℚ[X]) :=
    minpoly.dvd ℚ M hroot
  have hfactor : (X ^ p - 1 : ℚ[X]) = (X - 1) * cyclotomic p ℚ := by
    have h := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hp.pos ℚ
    rw [Nat.Prime.divisors hp, Finset.prod_pair hp.ne_one.symm, cyclotomic_one] at h
    exact h.symm
  have hirr : Irreducible (cyclotomic p ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hp.pos
  have hnot_dvd : ¬ minpoly ℚ M ∣ (X - 1 : ℚ[X]) := by
    intro hd
    have h0 : aeval M (X - 1 : ℚ[X]) = 0 := by
      rcases hd with ⟨q, hq⟩
      rw [hq, map_mul, minpoly.aeval, zero_mul]
    have : M - 1 = 0 := by simpa using h0
    exact hMne (sub_eq_zero.mp this)
  have hcyc_dvd : cyclotomic p ℚ ∣ minpoly ℚ M := by
    rw [hfactor] at hmin_dvd_xp
    have hcop : IsCoprime (cyclotomic p ℚ) (minpoly ℚ M) ∨ cyclotomic p ℚ ∣ minpoly ℚ M := by
      by_cases hd : cyclotomic p ℚ ∣ minpoly ℚ M
      · exact Or.inr hd
      · exact Or.inl (hirr.coprime_iff_not_dvd.mpr hd)
    rcases hcop with hcop | hd
    · exfalso
      apply hnot_dvd
      exact hcop.symm.dvd_of_dvd_mul_right hmin_dvd_xp
    · exact hd
  have hmin_dvd_char : minpoly ℚ M ∣ M.charpoly :=
    minpoly.dvd ℚ M (Matrix.aeval_self_charpoly M)
  have hcyc_dvd_char : cyclotomic p ℚ ∣ M.charpoly :=
    dvd_trans hcyc_dvd hmin_dvd_char
  have hdeg_le : (cyclotomic p ℚ).natDegree ≤ M.charpoly.natDegree :=
    Polynomial.natDegree_le_of_dvd hcyc_dvd_char M.charpoly_monic.ne_zero
  rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdeg_le
  exact hdeg_le

end OMA.P_mo_179540

/-- Complete solution to MathOverflow 179540:
    `GL(n, ℤ)` has an element of prime order `p` iff `p - 1 ≤ n`. -/
theorem OMA.solution : type_of% @OMA.S_mo_179540.main := fun _ _ hp =>
  ⟨fun ⟨A, hA⟩ => OMA.P_mo_179540.prime_sub_one_le_of_exists_order hp A hA,
   fun h => OMA.P_mo_179540.exists_orderOf_prime hp h⟩
