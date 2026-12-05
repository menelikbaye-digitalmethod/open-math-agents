import OMAStatements.S_mo_229946

namespace MO229946

open OMA.S_mo_229946 Matrix
open scoped TensorProduct Kronecker

section MatrixSetup

private noncomputable def nMat (R : Type*) [CommRing R] (n : ℕ) (hn : 2 ≤ n) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  Matrix.of fun (a, b) (c, d) =>
    if c = d ∧ c ≠ ⟨0, by omega⟩ ∧ a = ⟨0, by omega⟩ ∧ b = c then 1 else 0

private noncomputable def pMat (R : Type*) [CommRing R] (n : ℕ) (hn : 2 ≤ n) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  1 + nMat R n hn

private noncomputable def pInv (R : Type*) [CommRing R] (n : ℕ) (hn : 2 ≤ n) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  1 - nMat R n hn

private lemma nMat_mul_self (R : Type*) [CommRing R] (n : ℕ) (hn : 2 ≤ n) :
    nMat R n hn * nMat R n hn = 0 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun ⟨x, y⟩ _ => ?_
  dsimp [nMat]
  split_ifs with h1 h2
  · exfalso
    rcases h1 with ⟨hxy, hxne, _, _⟩
    rcases h2 with ⟨_, _, hx0, _⟩
    exact hxne (hxy ▸ hx0)
  · simp
  · simp
  · simp

private lemma pMat_mul_pInv (R : Type*) [CommRing R] (n : ℕ) (hn : 2 ≤ n) :
    pMat R n hn * pInv R n hn = 1 := by
  dsimp [pMat, pInv]
  rw [add_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, nMat_mul_self]
  abel

private lemma pInv_mul_pMat (R : Type*) [CommRing R] (n : ℕ) (hn : 2 ≤ n) :
    pInv R n hn * pMat R n hn = 1 := by
  dsimp [pMat, pInv]
  rw [sub_mul, mul_add, mul_add, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, nMat_mul_self]
  abel

private noncomputable def adMat (R : Type*) [CommRing R] (n : ℕ)
    (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  X ⊗ₖ (1 : Matrix (Fin n) (Fin n) R) + (1 : Matrix (Fin n) (Fin n) R) ⊗ₖ X

private lemma adMat_apply {R : Type*} [CommRing R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) (a b c d : Fin n) :
    adMat R n X (a, b) (c, d) =
      (if b = d then X a c else 0) + (if a = c then X b d else 0) := by
  simp [adMat, Matrix.kroneckerMap_apply, Matrix.one_apply]

private lemma adMat_add {R : Type*} [CommRing R] {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) R) :
    adMat R n (X + Y) = adMat R n X + adMat R n Y := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [adMat_apply, Matrix.add_apply]
  split_ifs <;> ring

private lemma adMat_smul {R : Type*} [CommRing R] {n : ℕ}
    (r : R) (X : Matrix (Fin n) (Fin n) R) :
    adMat R n (r • X) = r • adMat R n X := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [adMat_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private noncomputable def commV (R : Type*) [CommRing R] (n : ℕ) (hn : 2 ≤ n)
    (X : Matrix (Fin n) (Fin n) R) (T : Matrix (Fin n × Fin n) (Fin n × Fin n) R) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  pInv R n hn * (adMat R n X * T - T * adMat R n X) * pMat R n hn

private lemma commV_add_left {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (X Y : Matrix (Fin n) (Fin n) R) (T : Matrix (Fin n × Fin n) (Fin n × Fin n) R) :
    commV R n hn (X + Y) T = commV R n hn X T + commV R n hn Y T := by
  dsimp [commV]
  rw [adMat_add, add_mul, mul_add]
  noncomm_ring

private lemma commV_smul_left {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (r : R) (X : Matrix (Fin n) (Fin n) R) (T : Matrix (Fin n × Fin n) (Fin n × Fin n) R) :
    commV R n hn (r • X) T = r • commV R n hn X T := by
  dsimp [commV]
  rw [adMat_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.mul_smul, Matrix.smul_mul]

private lemma commV_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : ℕ} (hn : 2 ≤ n) (X : Matrix (Fin n) (Fin n) R)
    (T : Matrix (Fin n × Fin n) (Fin n × Fin n) R) :
    (commV R n hn X T).map f = commV S n hn (X.map f) (T.map f) := by
  have hn_map : (nMat R n hn).map f = nMat S n hn := by
    ext ⟨a, b⟩ ⟨c, d⟩
    dsimp [nMat]
    split_ifs <;> simp
  have hp_map : (pMat R n hn).map f = pMat S n hn := by
    dsimp [pMat]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, map_add]
    rw [← Matrix.map_apply (M := nMat R n hn) (f := f), hn_map]
    split_ifs <;> simp
  have hpi_map : (pInv R n hn).map f = pInv S n hn := by
    dsimp [pInv]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, map_sub]
    rw [← Matrix.map_apply (M := nMat R n hn) (f := f), hn_map]
    split_ifs <;> simp
  have had_map : (adMat R n X).map f = adMat S n (X.map f) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.map_apply, adMat_apply]
    split_ifs <;> simp
  dsimp [commV]
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul,
    hpi_map, had_map, hp_map]

private def offIdx (n : ℕ) (hn : 2 ≤ n) : Type :=
  {p : Fin n × Fin n // p ≠ (⟨0, by omega⟩, ⟨0, by omega⟩)}

private instance (n : ℕ) (hn : 2 ≤ n) : Fintype (offIdx n hn) := by
  dsimp [offIdx]; infer_instance

private instance (n : ℕ) (hn : 2 ≤ n) : DecidableEq (offIdx n hn) := by
  dsimp [offIdx]; infer_instance

private def rowSel (n : ℕ) (hn : 2 ≤ n) (p : offIdx n hn) :
    (Fin n × Fin n) × (Fin n × Fin n) :=
  let z0 : Fin n := ⟨0, by omega⟩
  if p.1.2 = z0 then ((p.1.1, z0), (z0, z0))
  else if p.1.1 = p.1.2 then ((z0, p.1.2), (p.1.2, p.1.2))
  else ((z0, p.1.1), (z0, p.1.2))

private noncomputable def minorMat (R : Type*) [CommRing R] (n : ℕ) (hn : 2 ≤ n)
    (T : Matrix (Fin n × Fin n) (Fin n × Fin n) R) :
    Matrix (offIdx n hn) (offIdx n hn) R :=
  Matrix.of fun i j =>
    commV R n hn (Matrix.single j.1.1 j.1.2 (1 : R)) T (rowSel n hn i).1 (rowSel n hn i).2

private lemma minorMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : ℕ} (hn : 2 ≤ n) (T : Matrix (Fin n × Fin n) (Fin n × Fin n) R) :
    (minorMat R n hn T).map f = minorMat S n hn (T.map f) := by
  ext i j
  simp only [Matrix.map_apply, minorMat, Matrix.of_apply]
  rw [← Matrix.map_apply (M := commV R n hn (Matrix.single j.1.1 j.1.2 (1 : R)) T) (f := f),
    commV_map]
  congr 2
  ext a b
  simp only [Matrix.map_apply, Matrix.single_apply]
  split_ifs <;> simp

private lemma minorMat_mulVec {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (T : Matrix (Fin n × Fin n) (Fin n × Fin n) R) (v : offIdx n hn → R) (i : offIdx n hn) :
    (minorMat R n hn T *ᵥ v) i =
      commV R n hn (∑ j : offIdx n hn, v j • Matrix.single j.1.1 j.1.2 (1 : R)) T
        (rowSel n hn i).1 (rowSel n hn i).2 := by
  rw [Matrix.mulVec, dotProduct]
  have hcomm : ∀ (L : Finset (offIdx n hn)),
      (∑ j ∈ L, minorMat R n hn T i j * v j) =
        commV R n hn (∑ j ∈ L, v j • Matrix.single j.1.1 j.1.2 (1 : R)) T
          (rowSel n hn i).1 (rowSel n hn i).2 := by
    intro L
    induction L using Finset.cons_induction with
    | empty =>
      simp [commV, adMat]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, commV_add_left, Matrix.add_apply,
        commV_smul_left, Matrix.smul_apply, smul_eq_mul, ih]
      congr 1
      rw [mul_comm]
      rfl
  exact hcomm Finset.univ

end MatrixSetup

section EigenAndStab

private noncomputable def eigVal (K : Type*) [Field K] (n : ℕ) (p : Fin n × Fin n) : K :=
  (((p.1 : ℕ) * n + (p.2 : ℕ) + 1 : ℕ) : K)

private lemma eigVal_ne_zero {K : Type*} [Field K] [CharZero K] (n : ℕ) (p : Fin n × Fin n) :
    eigVal K n p ≠ 0 := by
  dsimp [eigVal]
  exact Nat.cast_ne_zero.mpr (by omega)

private lemma eigVal_inj {K : Type*} [Field K] [CharZero K] {n : ℕ} {p q : Fin n × Fin n}
    (h : eigVal K n p = eigVal K n q) : p = q := by
  dsimp [eigVal] at h
  have hnat := Nat.cast_injective (R := K) h
  have hp2 : (p.2 : ℕ) < n := p.2.isLt
  have hq2 : (q.2 : ℕ) < n := q.2.isLt
  have h1 : (p.1 : ℕ) = (q.1 : ℕ) := by nlinarith
  have h2 : (p.2 : ℕ) = (q.2 : ℕ) := by nlinarith
  ext <;> [exact h1; exact h2]

private noncomputable def dMat (K : Type*) [Field K] (n : ℕ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) K :=
  Matrix.diagonal (eigVal K n)

private noncomputable def dInv (K : Type*) [Field K] (n : ℕ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) K :=
  Matrix.diagonal fun p => (eigVal K n p)⁻¹

private noncomputable def t0Mat (K : Type*) [Field K] (n : ℕ) (hn : 2 ≤ n) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) K :=
  pMat K n hn * dMat K n * pInv K n hn

private noncomputable def t0Inv (K : Type*) [Field K] (n : ℕ) (hn : 2 ≤ n) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) K :=
  pMat K n hn * dInv K n * pInv K n hn

private lemma t0Mat_mul_t0Inv {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 2 ≤ n) :
    t0Mat K n hn * t0Inv K n hn = 1 := by
  have hd : dMat K n * dInv K n = 1 := by
    dsimp [dMat, dInv]
    rw [Matrix.diagonal_mul_diagonal]
    ext p q
    simp [Matrix.diagonal_apply, Matrix.one_apply, mul_inv_cancel₀ (eigVal_ne_zero (K := K) n p)]
  calc t0Mat K n hn * t0Inv K n hn
      = pMat K n hn * dMat K n * (pInv K n hn * pMat K n hn) * dInv K n * pInv K n hn := by
          dsimp [t0Mat, t0Inv]; simp only [Matrix.mul_assoc]
    _ = pMat K n hn * (dMat K n * dInv K n) * pInv K n hn := by
          rw [pInv_mul_pMat, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = pMat K n hn * pInv K n hn := by rw [hd, Matrix.mul_one]
    _ = 1 := pMat_mul_pInv K n hn

private lemma t0Inv_mul_t0Mat {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 2 ≤ n) :
    t0Inv K n hn * t0Mat K n hn = 1 := by
  have hd : dInv K n * dMat K n = 1 := by
    dsimp [dMat, dInv]
    rw [Matrix.diagonal_mul_diagonal]
    ext p q
    simp [Matrix.diagonal_apply, Matrix.one_apply, inv_mul_cancel₀ (eigVal_ne_zero (K := K) n p)]
  calc t0Inv K n hn * t0Mat K n hn
      = pMat K n hn * dInv K n * (pInv K n hn * pMat K n hn) * dMat K n * pInv K n hn := by
          dsimp [t0Mat, t0Inv]; simp only [Matrix.mul_assoc]
    _ = pMat K n hn * (dInv K n * dMat K n) * pInv K n hn := by
          rw [pInv_mul_pMat, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = pMat K n hn * pInv K n hn := by rw [hd, Matrix.mul_one]
    _ = 1 := pMat_mul_pInv K n hn

private lemma conj_t0Mat_eq {K : Type*} [Field K] (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) K) :
    pInv K n hn * (A * t0Mat K n hn - t0Mat K n hn * A) * pMat K n hn =
      (pInv K n hn * A * pMat K n hn) * dMat K n -
        dMat K n * (pInv K n hn * A * pMat K n hn) := by
  have h1 : pInv K n hn * (A * t0Mat K n hn) * pMat K n hn =
      (pInv K n hn * A * pMat K n hn) * dMat K n := by
    dsimp [t0Mat]
    calc pInv K n hn * (A * (pMat K n hn * dMat K n * pInv K n hn)) * pMat K n hn
        = pInv K n hn * A * pMat K n hn * dMat K n * (pInv K n hn * pMat K n hn) := by
            simp only [Matrix.mul_assoc]
      _ = (pInv K n hn * A * pMat K n hn) * dMat K n := by
            rw [pInv_mul_pMat, Matrix.mul_one]
  have h2 : pInv K n hn * (t0Mat K n hn * A) * pMat K n hn =
      dMat K n * (pInv K n hn * A * pMat K n hn) := by
    dsimp [t0Mat]
    calc pInv K n hn * (pMat K n hn * dMat K n * pInv K n hn * A) * pMat K n hn
        = (pInv K n hn * pMat K n hn) * dMat K n * (pInv K n hn * A * pMat K n hn) := by
            simp only [Matrix.mul_assoc]
      _ = dMat K n * (pInv K n hn * A * pMat K n hn) := by
            rw [pInv_mul_pMat, Matrix.one_mul]
  rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]

private lemma comm_diag_entry_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (B : Matrix (Fin n × Fin n) (Fin n × Fin n) K)
    {p q : Fin n × Fin n} (hpq : p ≠ q)
    (h : (B * dMat K n - dMat K n * B) p q = 0) : B p q = 0 := by
  simp only [Matrix.sub_apply, dMat, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  have hdiff : eigVal K n q - eigVal K n p ≠ 0 := by
    intro heq
    exact hpq (eigVal_inj (sub_eq_zero.mp heq).symm)
  have hmul : B p q * (eigVal K n q - eigVal K n p) = 0 := by linear_combination h
  exact (mul_eq_zero.mp hmul).resolve_right hdiff

private lemma nMat_mul_apply {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) R) (a b c d : Fin n) :
    (nMat R n hn * A) (a, b) (c, d) =
      if a = ⟨0, by omega⟩ ∧ b ≠ ⟨0, by omega⟩ then A (b, b) (c, d) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hcond : a = ⟨0, by omega⟩ ∧ b ≠ ⟨0, by omega⟩
  · rw [if_pos hcond]
    rw [Finset.sum_eq_single (b, b)]
    · dsimp [nMat]
      rw [if_pos ⟨rfl, hcond.2, hcond.1, rfl⟩, one_mul]
    · rintro ⟨x, y⟩ _ hne
      dsimp [nMat]
      split_ifs with h
      · exfalso
        apply hne
        exact Prod.ext h.2.2.2.symm (h.1.symm.trans h.2.2.2.symm)
      · exact zero_mul _
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero fun ⟨x, y⟩ _ => ?_
    dsimp [nMat]
    split_ifs with h
    · exfalso
      apply hcond
      exact ⟨h.2.2.1, h.2.2.2 ▸ h.1 ▸ h.2.1⟩
    · exact zero_mul _

private lemma mul_nMat_apply {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) R) (a b c d : Fin n) :
    (A * nMat R n hn) (a, b) (c, d) =
      if c = d ∧ c ≠ ⟨0, by omega⟩ then A (a, b) (⟨0, by omega⟩, c) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hcond : c = d ∧ c ≠ ⟨0, by omega⟩
  · rw [if_pos hcond]
    rw [Finset.sum_eq_single (⟨0, by omega⟩, c)]
    · dsimp [nMat]
      rw [if_pos ⟨hcond.1, hcond.2, rfl, rfl⟩, mul_one]
    · rintro ⟨x, y⟩ _ hne
      dsimp [nMat]
      split_ifs with h
      · exfalso
        apply hne
        exact Prod.ext h.2.2.1 h.2.2.2
      · exact mul_zero _
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero fun ⟨x, y⟩ _ => ?_
    dsimp [nMat]
    split_ifs with h
    · exfalso
      apply hcond
      exact ⟨h.1, h.2.1⟩
    · exact mul_zero _

private lemma conj_B_apply {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) R) (a b c d : Fin n) :
    (pInv R n hn * A * pMat R n hn) (a, b) (c, d) =
      A (a, b) (c, d) +
        (if c = d ∧ c ≠ ⟨0, by omega⟩ then A (a, b) (⟨0, by omega⟩, c) else 0) -
        (if a = ⟨0, by omega⟩ ∧ b ≠ ⟨0, by omega⟩ then A (b, b) (c, d) else 0) -
        (if a = ⟨0, by omega⟩ ∧ b ≠ ⟨0, by omega⟩ then
          (if c = d ∧ c ≠ ⟨0, by omega⟩ then A (b, b) (⟨0, by omega⟩, c) else 0) else 0) := by
  have h : pInv R n hn * A * pMat R n hn =
      A + A * nMat R n hn - nMat R n hn * A - nMat R n hn * (A * nMat R n hn) := by
    dsimp [pInv, pMat]
    noncomm_ring
  rw [h]
  simp only [Matrix.sub_apply, Matrix.add_apply]
  rw [mul_nMat_apply, nMat_mul_apply, nMat_mul_apply]
  simp only [mul_nMat_apply]

private lemma group_stab_t0Mat {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    (G : Matrix (Fin n) (Fin n) K) (hG_unit : IsUnit G)
    (hcomm : (G ⊗ₖ G) * t0Mat K n hn = t0Mat K n hn * (G ⊗ₖ G)) :
    ∃ c : Kˣ, G = (c : K) • (1 : Matrix (Fin n) (Fin n) K) := by
  let z0 : Fin n := ⟨0, by omega⟩
  let A : Matrix (Fin n × Fin n) (Fin n × Fin n) K := G ⊗ₖ G
  let B : Matrix (Fin n × Fin n) (Fin n × Fin n) K := pInv K n hn * A * pMat K n hn
  have hBD : B * dMat K n - dMat K n * B = 0 := by
    rw [← conj_t0Mat_eq, hcomm, sub_self, Matrix.mul_zero, Matrix.zero_mul]
  have hB0 : ∀ {p q : Fin n × Fin n}, p ≠ q → B p q = 0 := fun {p q} hpq =>
    comm_diag_entry_zero B hpq (by rw [hBD, Matrix.zero_apply])
  have hGa0 : ∀ a : Fin n, a ≠ z0 → G a z0 = 0 := by
    intro a ha
    have h1 := hB0 (p := (a, a)) (q := (z0, z0)) (by intro h; apply ha; exact congrArg Prod.fst h)
    have h2 : B (a, a) (z0, z0) = G a z0 * G a z0 := by
      dsimp [B]
      rw [conj_B_apply]
      simp [z0, ha, A, Matrix.kroneckerMap_apply]
    rw [h2] at h1
    exact mul_self_eq_zero.mp h1
  have hG00_ne : G z0 z0 ≠ 0 := by
    intro h0
    have hcol : (G *ᵥ Pi.single z0 (1 : K)) = 0 := by
      ext a
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single z0]
      · by_cases ha : a = z0
        · simp [ha, h0]
        · simp [hGa0 a ha]
      · intro j _ hj; simp [hj]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hG_unit
    have hsingle0 : Pi.single z0 (1 : K) = 0 := hinj (hcol.trans (Matrix.mulVec_zero G).symm)
    have := congrFun hsingle0 z0
    simp at this
  have hGbk : ∀ k b : Fin n, k ≠ z0 → b ≠ k → G b k = 0 := by
    intro k b hk hbk
    have hbb : B (b, b) (z0, k) = 0 := by
      rcases eq_or_ne b z0 with rfl | hbz
      · exact hB0 (by intro h; exact hk (congrArg Prod.snd h).symm)
      · exact hB0 (by intro h; exact hbz (congrArg Prod.fst h))
    have hbb_eq : B (b, b) (z0, k) = G b z0 * G b k := by
      dsimp [B]
      rw [conj_B_apply]
      rcases eq_or_ne b z0 with rfl | hbz
      · simp [z0, hk.symm, A, Matrix.kroneckerMap_apply]
      · simp [z0, hk.symm, hbz, A, Matrix.kroneckerMap_apply]
    have hAbb : A (b, b) (z0, k) = 0 := by
      rcases eq_or_ne b z0 with rfl | hbz
      · rw [hbb_eq] at hbb
        simpa [A, Matrix.kroneckerMap_apply] using hbb
      · simp [A, Matrix.kroneckerMap_apply, hGa0 b hbz]
    have hzb : B (z0, b) (z0, k) = 0 :=
      hB0 (p := (z0, b)) (q := (z0, k)) (by intro h; exact hbk (congrArg Prod.snd h))
    have hzb_eq : B (z0, b) (z0, k) = G z0 z0 * G b k := by
      dsimp [B]
      rw [conj_B_apply]
      have hz0k : ¬(z0 = k ∧ z0 ≠ z0) := fun h => h.2 rfl
      rw [if_neg hz0k, add_zero]
      by_cases hbz : b ≠ z0
      · rw [if_pos ⟨rfl, hbz⟩, if_pos ⟨rfl, hbz⟩, if_neg hz0k, sub_zero, hAbb, sub_zero]
        simp [A, Matrix.kroneckerMap_apply]
      · push Not at hbz
        rw [if_neg (fun h => h.2 hbz), if_neg (fun h => h.2 hbz), sub_zero, sub_zero]
        simp [A, Matrix.kroneckerMap_apply]
    rw [hzb_eq] at hzb
    exact (mul_eq_zero.mp hzb).resolve_left hG00_ne
  have hGdiag : ∀ i j : Fin n, i ≠ j → G i j = 0 := by
    intro i j hij
    by_cases hj : j = z0
    · subst hj; exact hGa0 i hij
    · exact hGbk j i hj hij
  have hGkk_ne : ∀ k : Fin n, G k k ≠ 0 := by
    intro k h0
    have hcol : (G *ᵥ Pi.single k (1 : K)) = 0 := by
      ext i
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
      · by_cases hik : i = k
        · subst hik; simp [h0]
        · simp [hGdiag i k hik]
      · intro j _ hj; simp [hj]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hG_unit
    have hsingle0 : Pi.single k (1 : K) = 0 := hinj (hcol.trans (Matrix.mulVec_zero G).symm)
    have := congrFun hsingle0 k
    simp at this
  have hGeq : ∀ k : Fin n, G k k = G z0 z0 := by
    intro k
    by_cases hk : k = z0
    · subst hk; rfl
    · have hzk : B (z0, k) (k, k) = 0 :=
        hB0 (p := (z0, k)) (q := (k, k)) (by intro h; exact hk (congrArg Prod.fst h).symm)
      have hzk_eq : B (z0, k) (k, k) = G z0 z0 * G k k - G k k * G k k := by
        dsimp [B]
        rw [conj_B_apply]
        simp only [z0, hk, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
          A, Matrix.kroneckerMap_apply]
        rw [hGdiag z0 k (Ne.symm hk), hGdiag k z0 hk]
        ring
      rw [hzk_eq] at hzk
      have hmul : (G z0 z0 - G k k) * G k k = 0 := by linear_combination hzk
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (hGkk_ne k))).symm
  refine ⟨Units.mk0 (G z0 z0) hG00_ne, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp [hGeq i]
  · simp [hij, hGdiag i j hij]

private lemma lie_minor_t0Mat_inj {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (minorMat K n hn (t0Mat K n hn)).mulVec := by
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
  by_contra hdet
  have hnot : ¬ IsUnit (minorMat K n hn (t0Mat K n hn)) := by
    rwa [Matrix.isUnit_iff_isUnit_det]
  rw [← Matrix.mulVec_injective_iff_isUnit] at hnot
  have hker : ∃ v : offIdx n hn → K, v ≠ 0 ∧ minorMat K n hn (t0Mat K n hn) *ᵥ v = 0 := by
    by_contra hno
    push Not at hno
    apply hnot
    intro v₁ v₂ hv
    have hdiff : minorMat K n hn (t0Mat K n hn) *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hv, sub_self]
    exact sub_eq_zero.mp (by_contra fun hne => hno (v₁ - v₂) hne hdiff)
  rcases hker with ⟨v, hv_ne, hv0⟩
  let z0 : Fin n := ⟨0, by omega⟩
  let X : Matrix (Fin n) (Fin n) K :=
    ∑ j : offIdx n hn, v j • Matrix.single j.1.1 j.1.2 (1 : K)
  have hX_entry : ∀ j : offIdx n hn, X j.1.1 j.1.2 = v j := by
    intro j
    dsimp [X]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      have : ¬(k.1.1 = j.1.1 ∧ k.1.2 = j.1.2) := by
        intro h; apply hkj; exact Subtype.ext (Prod.ext h.1 h.2)
      simp [this]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hX00 : X z0 z0 = 0 := by
    dsimp [X]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · exfalso; apply j.2; exact Prod.ext h.1 h.2
    · simp
  let A : Matrix (Fin n × Fin n) (Fin n × Fin n) K := adMat K n X
  let B : Matrix (Fin n × Fin n) (Fin n × Fin n) K := pInv K n hn * A * pMat K n hn
  have hcomm_row : ∀ i : offIdx n hn,
      (B * dMat K n - dMat K n * B) (rowSel n hn i).1 (rowSel n hn i).2 = 0 := by
    intro i
    rw [← conj_t0Mat_eq]
    have hi := congrFun hv0 i
    rw [minorMat_mulVec, Pi.zero_apply] at hi
    exact hi
  have hrow_ne : ∀ i : offIdx n hn, (rowSel n hn i).1 ≠ (rowSel n hn i).2 := by
    intro i
    dsimp [rowSel]
    split_ifs with h1 h2
    · intro heq
      have hfst : i.1.1 = ⟨0, by omega⟩ := congrArg Prod.fst heq
      exact i.2 (Prod.ext hfst h1)
    · intro heq; dsimp only at heq; exact h1 (congrArg Prod.fst heq).symm
    · intro heq; dsimp only at heq; exact h2 (congrArg Prod.snd heq)
  have hB_row : ∀ i : offIdx n hn, B (rowSel n hn i).1 (rowSel n hn i).2 = 0 := fun i =>
    comm_diag_entry_zero B (hrow_ne i) (hcomm_row i)
  have hXa0 : ∀ a : Fin n, a ≠ z0 → X a z0 = 0 := by
    intro a ha
    let i : offIdx n hn := ⟨(a, z0), by intro h; exact ha (congrArg Prod.fst h)⟩
    have hi := hB_row i
    have hrow : rowSel n hn i = ((a, z0), (z0, z0)) := by
      dsimp [rowSel, i]
      rw [if_pos rfl]
    rw [hrow] at hi
    have hB_eq : B (a, z0) (z0, z0) = X a z0 := by
      dsimp [B]
      rw [conj_B_apply]
      simp [z0, ha, A, adMat_apply]
    rwa [hB_eq] at hi
  have hXbk : ∀ k b : Fin n, k ≠ z0 → b ≠ k → X b k = 0 := by
    intro k b hk hbk
    let i : offIdx n hn := ⟨(b, k), by intro h; exact hk (congrArg Prod.snd h)⟩
    have hi := hB_row i
    have hrow : rowSel n hn i = ((z0, b), (z0, k)) := by
      dsimp [rowSel, i]
      rw [if_neg hk, if_neg hbk]
    rw [hrow] at hi
    have hB_eq : B (z0, b) (z0, k) = X b k := by
      dsimp [B]
      rw [conj_B_apply]
      have hz0k : ¬(z0 = k ∧ z0 ≠ z0) := fun h => h.2 rfl
      rw [if_neg hz0k, add_zero]
      by_cases hbz : b ≠ z0
      · rw [if_pos ⟨rfl, hbz⟩, if_pos ⟨rfl, hbz⟩, if_neg hz0k, sub_zero]
        simp [A, adMat_apply, hbz, hbk]
      · push Not at hbz
        rw [if_neg (fun h => h.2 hbz), if_neg (fun h => h.2 hbz), sub_zero, sub_zero]
        simp [A, adMat_apply, hbk]
    rwa [hB_eq] at hi
  have hXkk : ∀ k : Fin n, k ≠ z0 → X k k = 0 := by
    intro k hk
    let i : offIdx n hn := ⟨(k, k), by intro h; exact hk (congrArg Prod.fst h)⟩
    have hi := hB_row i
    have hrow : rowSel n hn i = ((z0, k), (k, k)) := by
      dsimp [rowSel, i]
      rw [if_neg hk, if_pos rfl]
    rw [hrow] at hi
    have hB_eq : B (z0, k) (k, k) = X z0 k - X k k - X k z0 := by
      dsimp [B]
      rw [conj_B_apply]
      simp only [z0, hk, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
        A, adMat_apply, hk.symm, hX00]
      ring
    rw [hB_eq, hXbk k z0 hk hk.symm, hXa0 k hk] at hi
    linear_combination -hi
  apply hv_ne
  ext j
  rw [Pi.zero_apply, ← hX_entry j]
  rcases j with ⟨⟨a, b⟩, hab⟩
  by_cases hb : b = z0
  · subst hb
    have ha : a ≠ z0 := fun h => hab (Prod.ext h rfl)
    exact hXa0 a ha
  · by_cases hab' : a = b
    · subst hab'; exact hXkk a hb
    · exact hXbk b a hb hab'

private lemma infStab_eq_span_of_minor {K : Type*} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (hn : 2 ≤ Module.finrank K V)
    (T : Module.End K (V ⊗[K] V))
    (hdet : (minorMat K (Module.finrank K V) hn
      (LinearMap.toMatrix ((Module.finBasis K V).tensorProduct (Module.finBasis K V))
        ((Module.finBasis K V).tensorProduct (Module.finBasis K V)) T)).det ≠ 0) :
    infStab T = Submodule.span K {LinearMap.id} ∧ Module.finrank K (infStab T) = 1 := by
  let n := Module.finrank K V
  let b := Module.finBasis K V
  let B := b.tensorProduct b
  let T_mat := LinearMap.toMatrix B B T
  have hinj : Function.Injective (minorMat K n hn T_mat).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      (Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hdet))
  have hstab : infStab T = Submodule.span K {LinearMap.id} := by
    apply le_antisymm
    · intro Y hY
      change diagAdjoint Y ∘ₗ T = T ∘ₗ diagAdjoint Y at hY
      let Y_mat := LinearMap.toMatrix b b Y
      let z0 : Fin n := ⟨0, by omega⟩
      let c : K := Y_mat z0 z0
      let X : Module.End K V := Y - c • LinearMap.id
      have hX_mem : diagAdjoint X ∘ₗ T = T ∘ₗ diagAdjoint X := by
        have hid : diagAdjoint (c • (LinearMap.id : Module.End K V)) ∘ₗ T =
            T ∘ₗ diagAdjoint (c • (LinearMap.id : Module.End K V)) := by
          have hdiag : diagAdjoint (c • (LinearMap.id : Module.End K V)) =
              (2 * c) • (LinearMap.id : Module.End K (V ⊗[K] V)) := by
            dsimp [diagAdjoint]
            rw [TensorProduct.map_smul_left, TensorProduct.map_smul_right,
              TensorProduct.map_id, ← two_smul K, smul_smul]
          rw [hdiag, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id]
        have hsub : diagAdjoint X = diagAdjoint Y - diagAdjoint (c • LinearMap.id) := by
          apply LinearMap.ext
          intro v
          induction v using TensorProduct.induction_on with
          | zero => simp
          | tmul a₁ b₁ =>
            simp only [X, diagAdjoint, LinearMap.sub_apply, LinearMap.add_apply,
              TensorProduct.map_tmul, LinearMap.id_coe, id_eq, TensorProduct.sub_tmul,
              TensorProduct.tmul_sub]
            abel
          | add x y hx hy =>
            simp only [LinearMap.map_add, LinearMap.sub_apply] at hx hy ⊢
            rw [hx, hy]
        rw [hsub, LinearMap.sub_comp, LinearMap.comp_sub, hY, hid]
      have hX_mat_comm : adMat K n (LinearMap.toMatrix b b X) * T_mat =
          T_mat * adMat K n (LinearMap.toMatrix b b X) := by
        have h1 : LinearMap.toMatrix B B (diagAdjoint X) = adMat K n (LinearMap.toMatrix b b X) := by
          dsimp [diagAdjoint, adMat, B]
          rw [map_add, TensorProduct.toMatrix_map, TensorProduct.toMatrix_map, LinearMap.toMatrix_id]
        have h2 := congrArg (LinearMap.toMatrix B B) hX_mem
        rw [LinearMap.toMatrix_comp (v₁ := B) (v₂ := B) (v₃ := B),
          LinearMap.toMatrix_comp (v₁ := B) (v₂ := B) (v₃ := B), h1] at h2
        exact h2
      let X_mat := LinearMap.toMatrix b b X
      have hX00 : X_mat z0 z0 = 0 := by
        dsimp [X_mat, X, c, Y_mat]
        rw [map_sub, map_smul, LinearMap.toMatrix_id, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one, sub_self]
      have hX_sum : X_mat = ∑ j : offIdx n hn, (X_mat j.1.1 j.1.2) • Matrix.single j.1.1 j.1.2 1 := by
        ext p q
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
        by_cases hpq : (p, q) = (z0, z0)
        · have hp : p = z0 := congrArg Prod.fst hpq
          have hq : q = z0 := congrArg Prod.snd hpq
          subst hp; subst hq
          rw [hX00, Finset.sum_eq_zero]
          intro j _
          split_ifs with h
          · exfalso; apply j.2; exact Prod.ext h.1 h.2
          · simp
        · let j₀ : offIdx n hn := ⟨(p, q), hpq⟩
          rw [Finset.sum_eq_single j₀]
          · simp [j₀]
          · intro k _ hkj
            have : ¬(k.1.1 = p ∧ k.1.2 = q) := by
              intro h; apply hkj; exact Subtype.ext (Prod.ext h.1 h.2)
            simp [this]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      let v : offIdx n hn → K := fun j => X_mat j.1.1 j.1.2
      have hv0 : minorMat K n hn T_mat *ᵥ v = 0 := by
        ext i
        rw [minorMat_mulVec, ← hX_sum, Pi.zero_apply]
        dsimp [commV]
        rw [hX_mat_comm, sub_self, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
      have hv_zero : v = 0 := hinj (hv0.trans (Matrix.mulVec_zero _).symm)
      have hX_mat0 : X_mat = 0 := by
        rw [hX_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj : X_mat j.1.1 j.1.2 = 0 := congrFun hv_zero j
        rw [hj, zero_smul]
      have hX0 : X = 0 := (LinearMap.toMatrix b b).injective (hX_mat0.trans (map_zero _).symm)
      have hY_eq : Y = c • LinearMap.id := sub_eq_zero.mp hX0
      rw [hY_eq]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      change diagAdjoint (LinearMap.id : Module.End K V) ∘ₗ T =
        T ∘ₗ diagAdjoint (LinearMap.id : Module.End K V)
      have hid : diagAdjoint (LinearMap.id : Module.End K V) =
          (2 : K) • (LinearMap.id : Module.End K (V ⊗[K] V)) := by
        dsimp [diagAdjoint]
        rw [TensorProduct.map_id, ← two_smul K]
      rw [hid, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id]
  refine ⟨hstab, ?_⟩
  rw [hstab]
  have hid_ne : (LinearMap.id : Module.End K V) ≠ 0 := by
    intro h0
    have : Nontrivial V := (Module.finrank_pos_iff (R := K) (M := V)).mp (by omega)
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have := congrArg (fun f : Module.End K V => f v) h0
    simp [hv] at this
  exact finrank_span_singleton hid_ne

end EigenAndStab

theorem main_proof : type_of% @OMA.S_mo_229946.main := by
  intro K _ _ V _ _ _ hn
  let n := Module.finrank K V
  let b := Module.finBasis K V
  let B := b.tensorProduct b
  let algEq := LinearMap.toMatrixAlgEquiv B
  let T₀_lin : Module.End K (V ⊗[K] V) := algEq.symm (t0Mat K n hn)
  let T₀_inv : Module.End K (V ⊗[K] V) := algEq.symm (t0Inv K n hn)
  have hmul1 : T₀_lin * T₀_inv = 1 := by
    rw [← map_mul, t0Mat_mul_t0Inv, map_one]
  have hmul2 : T₀_inv * T₀_lin = 1 := by
    rw [← map_mul, t0Inv_mul_t0Mat, map_one]
  let T₀ : (Module.End K (V ⊗[K] V))ˣ := ⟨T₀_lin, T₀_inv, hmul1, hmul2⟩
  let PolyR := MvPolynomial ((Fin n × Fin n) × (Fin n × Fin n)) K
  let T_var : Matrix (Fin n × Fin n) (Fin n × Fin n) PolyR :=
    Matrix.of fun p q => MvPolynomial.X (p, q)
  let P : PolyR := (minorMat PolyR n hn T_var).det
  have hP_eval : ∀ T : Module.End K (V ⊗[K] V),
      MvPolynomial.eval (endTensorCoords T) P =
        (minorMat K n hn (LinearMap.toMatrix B B T)).det := by
    intro T
    dsimp [P]
    rw [RingHom.map_det]
    congr 1
    change (minorMat PolyR n hn T_var).map (MvPolynomial.eval (endTensorCoords T)) = _
    rw [minorMat_map]
    congr 1
    ext p q
    dsimp [T_var]
    rw [MvPolynomial.eval_X]
    rfl
  have hT₀_det : (minorMat K n hn (LinearMap.toMatrix B B (T₀ : Module.End K (V ⊗[K] V)))).det ≠ 0 := by
    have hmat : LinearMap.toMatrix B B (T₀ : Module.End K (V ⊗[K] V)) = t0Mat K n hn := by
      change LinearMap.toMatrix B B (algEq.symm (t0Mat K n hn)) = t0Mat K n hn
      exact algEq.apply_symm_apply (t0Mat K n hn)
    rw [hmat]
    exact isUnit_iff_ne_zero.mp (Matrix.isUnit_iff_isUnit_det _ |>.mp
      (Matrix.mulVec_injective_iff_isUnit.mp (lie_minor_t0Mat_inj hn)))
  have hP_T₀ : MvPolynomial.eval (endTensorCoords (T₀ : Module.End K (V ⊗[K] V))) P ≠ 0 := by
    rw [hP_eval]
    exact hT₀_det
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hP_T₀
    rw [h0, map_zero]
  refine ⟨T₀, P, ?_, hP_ne, hP_T₀, ?_⟩
  · intro g
    constructor
    · intro hg
      have hcomm_lin : TensorProduct.map (g : Module.End K V) (g : Module.End K V) ∘ₗ
          (T₀ : Module.End K (V ⊗[K] V)) =
          (T₀ : Module.End K (V ⊗[K] V)) ∘ₗ
            TensorProduct.map (g : Module.End K V) (g : Module.End K V) := by
        have hcomp : TensorProduct.map ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V)
              ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) ∘ₗ
            TensorProduct.map (g : Module.End K V) (g : Module.End K V) = LinearMap.id := by
          rw [← TensorProduct.map_comp, ← Module.End.mul_eq_comp, Units.inv_mul,
            Module.End.one_eq_id, TensorProduct.map_id]
        calc TensorProduct.map (g : Module.End K V) (g : Module.End K V) ∘ₗ
              (T₀ : Module.End K (V ⊗[K] V))
            = (TensorProduct.map (g : Module.End K V) (g : Module.End K V) ∘ₗ
                (T₀ : Module.End K (V ⊗[K] V)) ∘ₗ
                  TensorProduct.map ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V)
                    ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V)) ∘ₗ
                TensorProduct.map (g : Module.End K V) (g : Module.End K V) := by
                  simp only [LinearMap.comp_assoc, hcomp, LinearMap.comp_id]
          _ = (T₀ : Module.End K (V ⊗[K] V)) ∘ₗ
                TensorProduct.map (g : Module.End K V) (g : Module.End K V) := by
                  simpa [diagConj] using congrArg (· ∘ₗ TensorProduct.map (g : Module.End K V)
                    (g : Module.End K V)) hg
      let G := LinearMap.toMatrix b b (g : Module.End K V)
      have hG_unit : IsUnit G := by
        refine ⟨⟨G, LinearMap.toMatrix b b ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V), ?_, ?_⟩, rfl⟩
        · rw [← LinearMap.toMatrix_comp (v₁ := b) (v₂ := b) (v₃ := b),
            ← Module.End.mul_eq_comp, Units.mul_inv, Module.End.one_eq_id, LinearMap.toMatrix_id]
        · rw [← LinearMap.toMatrix_comp (v₁ := b) (v₂ := b) (v₃ := b),
            ← Module.End.mul_eq_comp, Units.inv_mul, Module.End.one_eq_id, LinearMap.toMatrix_id]
      have hcomm_mat : (G ⊗ₖ G) * t0Mat K n hn = t0Mat K n hn * (G ⊗ₖ G) := by
        have h1 : LinearMap.toMatrix B B (T₀ : Module.End K (V ⊗[K] V)) = t0Mat K n hn :=
          algEq.apply_symm_apply (t0Mat K n hn)
        have h2 : LinearMap.toMatrix B B
            (TensorProduct.map (g : Module.End K V) (g : Module.End K V)) = G ⊗ₖ G := by
          dsimp [B, G]
          exact TensorProduct.toMatrix_map b b b b _ _
        have h3 := congrArg (LinearMap.toMatrix B B) hcomm_lin
        rw [LinearMap.toMatrix_comp (v₁ := B) (v₂ := B) (v₃ := B),
          LinearMap.toMatrix_comp (v₁ := B) (v₂ := B) (v₃ := B), h1, h2] at h3
        exact h3
      obtain ⟨c, hc⟩ := group_stab_t0Mat hn G hG_unit hcomm_mat
      refine ⟨c, (LinearMap.toMatrix b b).injective ?_⟩
      rw [Units.smul_def, map_smul, LinearMap.toMatrix_id]
      exact hc
    · rintro ⟨c, hc⟩
      have hinv : ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) = (c⁻¹ : Kˣ) • LinearMap.id := by
        have h1 : (g : Module.End K V) * ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) = 1 :=
          Units.mul_inv g
        rw [hc, Units.smul_def, Module.End.mul_eq_comp, LinearMap.smul_comp, LinearMap.id_comp,
          Module.End.one_eq_id] at h1
        have h2 := congrArg (fun f : Module.End K V => ((c⁻¹ : Kˣ) : K) • f) h1
        rw [smul_smul, Units.inv_mul, one_smul] at h2
        rw [Units.smul_def]
        simpa using h2
      dsimp [diagConj]
      rw [hc, hinv]
      simp only [Units.smul_def, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
        TensorProduct.map_id, LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.id_comp,
        LinearMap.comp_id, smul_smul]
      have hmul_c : ((c⁻¹ : Kˣ) : K) * ((c⁻¹ : Kˣ) : K) * ((c : K) * (c : K)) = 1 := by
        simp [mul_left_comm]
      rw [hmul_c, one_smul]
  · intro T hPT
    rw [hP_eval] at hPT
    exact infStab_eq_span_of_minor hn T hPT

end MO229946

theorem OMA.solution : type_of% @OMA.S_mo_229946.main :=
  MO229946.main_proof
