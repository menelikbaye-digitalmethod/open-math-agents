import OMAStatements.S_oeis_a034918

-- Reduction oeis-a034918.R1 of A034918: Maximal determinant of n X n persymmetric matrix with entries {-1,0,+1}.
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a034918_R1

open OMA.S_oeis_a034918 Matrix

-- Hadamard's determinant bound from the arithmetic-geometric mean of the Gram eigenvalues.
private lemma prod_bound (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i ≤ (n : ℝ) * n) :
    ∏ i, x i ≤ (n : ℝ) ^ n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hw : ∑ _i : Fin n, ((n : ℝ)⁻¹) = 1 := by simp [hn0]
  have hGM : ∏ i : Fin n, x i ^ ((n : ℝ)⁻¹) = (∏ i, x i) ^ ((n : ℝ)⁻¹) :=
    Real.finsetProd_rpow _ _ (fun i _ => hx i) _
  have hprod : 0 ≤ ∏ i, x i := Finset.prod_nonneg fun i _ => hx i
  have hle := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (n : ℝ)⁻¹) x
    (fun _ _ => by positivity) hw (fun i _ => hx i)
  have hmean : ∑ i : Fin n, (n : ℝ)⁻¹ * x i ≤ n := by
    rw [← Finset.mul_sum]
    calc
      (n : ℝ)⁻¹ * ∑ i, x i ≤ (n : ℝ)⁻¹ * ((n : ℝ) * n) := by gcongr
      _ = n := by field_simp
  rw [hGM] at hle
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod _) (hle.trans hmean) n
  rwa [Real.rpow_inv_natCast_pow hprod (by omega)] at hpow

private lemma ternary_det_bound {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℤ)
    (he : ∀ i j, M i j ∈ ({-1,0,1} : Set ℤ)) :
    (M.det : ℝ)^2 ≤ (n : ℝ)^n := by
  let A : Matrix (Fin n) (Fin n) ℝ := M.map (Int.cast : ℤ → ℝ)
  have hG : (A * Aᴴ).PosSemidef := posSemidef_self_mul_conjTranspose A
  have hH := hG.isHermitian
  have hentry : ∀ i j, A i j * A i j ≤ 1 := by
    intro i j
    have h := he i j
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h <;> simp [A, h]
  have htr : (A * Aᴴ).trace ≤ (n : ℝ) * n := by
    calc
      (A * Aᴴ).trace = ∑ i, ∑ j, A i j * A i j := by
        simp [trace, mul_apply]
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
      _ = (n : ℝ) * n := by simp
  have hdA : A.det = (M.det : ℝ) := by
    rw [show A = (Int.castRingHom ℝ).mapMatrix M from rfl, ← RingHom.map_det]
    rfl
  have hdet : (A * Aᴴ).det = (M.det : ℝ)^2 := by
    rw [det_mul, det_conjTranspose, hdA]
    simp [sq]
  have hdet' := hH.det_eq_prod_eigenvalues
  have htr' := hH.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id] at hdet' htr'
  have hb := prod_bound n hn hH.eigenvalues hG.eigenvalues_nonneg (by rwa [← htr'])
  rwa [← hdet', hdet] at hb

private lemma hadamard_dominates {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℤ) (hh : A.IsHadamard) (hd : 0 < A.det)
    (N : Matrix (Fin n) (Fin n) ℤ) (he : ∀ i j, N i j ∈ ({-1,0,1} : Set ℤ)) :
    N.det ≤ A.det := by
  have hb := ternary_det_bound hn N he
  have ha : 0 < (A.det : ℝ) := by exact_mod_cast hd
  have hi : A.det * A.det = (n : ℤ)^n := by
    simpa using hh.det_mul_star_det
  have hr : (A.det : ℝ) * (A.det : ℝ) = (n : ℝ)^n := by exact_mod_cast hi
  have hs : (N.det : ℝ)^2 ≤ (A.det : ℝ)^2 := by nlinarith
  have habs := abs_le_of_sq_le_sq hs ha.le
  have hle := (le_abs_self (N.det : ℝ)).trans habs
  exact_mod_cast hle

private lemma reflected_update_apply {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (i r c : Fin n) (v : ℤ) :
    A.updateRow i (Function.update (A i) i.rev v) r c =
      if r = i ∧ c = i.rev then v else A r c := by
  by_cases hr : r = i <;> by_cases hc : c = i.rev <;>
    simp [Matrix.updateRow_apply, hr, hc]

private lemma reflected_update_persym {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsPersymmetric A) (i : Fin n) (v : ℤ) :
    IsPersymmetric (A.updateRow i (Function.update (A i) i.rev v)) := by
  intro r c
  rw [reflected_update_apply, reflected_update_apply]
  have h : (r = i ∧ c = i.rev) ↔ (c.rev = i ∧ r.rev = i.rev) := by
    constructor
    · rintro ⟨rfl, rfl⟩
      simp
    · rintro ⟨hc, hr⟩
      simpa using And.intro (congrArg Fin.rev hr) (congrArg Fin.rev hc)
  simp only [← h]
  split_ifs
  · rfl
  · exact hA r c

private lemma rev_rows_twice {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (A.submatrix Fin.rev id).submatrix Fin.rev id = A := by
  ext i j
  simp

private lemma persym_iff_rev_rows_symm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    IsPersymmetric A ↔ (A.submatrix Fin.rev id).IsSymm := by
  constructor
  · intro h
    apply Matrix.IsSymm.ext
    intro i j
    simpa using h j.rev i
  · intro h i j
    simpa using h.apply j i.rev

-- Among determinant maximizers, minimize the number of zero entries.
private lemma exists_maximum_with_fewest_zeros {n : ℕ} :
    ∃ A : Matrix (Fin n) (Fin n) ℤ, IsPersymmetric A ∧
      (∀ i j, A i j ∈ ({-1, 0, 1} : Set ℤ)) ∧ 0 < A.det ∧
      (∀ B : Matrix (Fin n) (Fin n) ℤ, IsPersymmetric B →
        (∀ i j, B i j ∈ ({-1, 0, 1} : Set ℤ)) → B.det ≤ A.det) ∧
      (∀ B : Matrix (Fin n) (Fin n) ℤ, IsPersymmetric B →
        (∀ i j, B i j ∈ ({-1, 0, 1} : Set ℤ)) →
        (∀ i j, A i j ≠ 0 → B i j = A i j) → B ≠ A → B.det < A.det) := by
  classical
  let good : Set (Matrix (Fin n) (Fin n) ℤ) :=
    {A | IsPersymmetric A ∧ ∀ i j, A i j ∈ ({-1, 0, 1} : Set ℤ)}
  have hval : ({-1, 0, 1} : Set ℤ).Finite := by simp
  have hrow : {v : Fin n → ℤ | ∀ j, v j ∈ ({-1, 0, 1} : Set ℤ)}.Finite :=
    Set.Finite.pi' (fun _ => hval)
  have hmat : {A : Matrix (Fin n) (Fin n) ℤ |
    ∀ i j, A i j ∈ ({-1, 0, 1} : Set ℤ)}.Finite := Set.Finite.pi' (fun _ => hrow)
  have hgood : good.Finite := hmat.subset (fun _ h => h.2)
  have hone : (1 : Matrix (Fin n) (Fin n) ℤ) ∈ good := by
    constructor
    · intro i j
      simp [Matrix.one_apply, eq_comm]
    · intro i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  obtain ⟨P, hP, hmax⟩ := Set.exists_max_image good Matrix.det hgood ⟨1, hone⟩
  let opt : Set (Matrix (Fin n) (Fin n) ℤ) := {A ∈ good | A.det = P.det}
  let zeros (A : Matrix (Fin n) (Fin n) ℤ) :=
    Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = 0)
  obtain ⟨A, ⟨hA, hd⟩, hmin⟩ :=
    Set.exists_min_image opt (fun A => (zeros A).card)
      (hgood.subset (fun _ h => h.1)) ⟨P, hP, rfl⟩
  refine ⟨A, hA.1, hA.2, ?_, ?_, ?_⟩
  · rw [hd]
    have h : (1 : ℤ) ≤ P.det := by simpa using hmax 1 hone
    omega
  · intro B hBs hBe
    rw [hd]
    exact hmax B ⟨hBs, hBe⟩
  · intro B hBs hBe hkeep hne
    refine lt_of_le_of_ne ((hmax B ⟨hBs, hBe⟩).trans_eq hd.symm) ?_
    intro heq
    have hz : zeros B ⊆ zeros A := by
      intro p hp
      have hb : B p.1 p.2 = 0 := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra ha
      exact ha ((hkeep _ _ ha).symm.trans hb)
    have hzs : zeros B ⊂ zeros A := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hz, ?_⟩
      intro he
      apply hne
      ext i j
      by_cases ha : A i j = 0
      · have hp : (i, j) ∈ zeros A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
        rw [← he] at hp
        exact (Finset.mem_filter.mp hp).2.trans ha.symm
      · exact hkeep i j ha
    exact (Finset.card_lt_card hzs).not_ge (hmin B ⟨⟨hBs, hBe⟩, heq.trans hd⟩)

-- Endpoint averaging at a fixed cell of the reflection, by determinant multilinearity.
def H1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n), A i i.rev = 0 →
    (A.updateRow i (Function.update (A i) i.rev 1)).det +
      (A.updateRow i (Function.update (A i) i.rev (-1))).det = 2 * A.det

-- Sylvester (1867), doubling by Kronecker product. Starting with the
-- positive-determinant persymmetric order-two matrix retains both properties.
def H2 : Prop :=
  ∀ k : ℕ, ∃ A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ,
    IsPersymmetric A ∧ A.IsHadamard ∧ 0 < A.det

-- The signed determinant d is the determinant after reversing rows.
-- Only symmetric matrices with a zero entry and no lossless zero completion remain.
def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → (∀ k : ℕ, n ≠ 2 ^ k) →
    let d : Matrix (Fin n) (Fin n) ℤ → ℤ := fun A => (A.submatrix Fin.rev id).det
    ∀ A : Matrix (Fin n) (Fin n) ℤ, A.IsSymm →
      (∀ i j, A i j ∈ ({-1, 0, 1} : Set ℤ)) → (∀ i, A i i ≠ 0) →
      (∃ i j, A i j = 0) → 0 < d A →
      (∀ B : Matrix (Fin n) (Fin n) ℤ, B.IsSymm →
        (∀ i j, B i j ∈ ({-1, 0, 1} : Set ℤ)) →
        (∀ i j, A i j ≠ 0 → B i j = A i j) → B ≠ A → d B < d A) →
      (∀ B : Matrix (Fin n) (Fin n) ℤ, B.IsSymm →
        (∀ i j, B i j ∈ ({-1, 0, 1} : Set ℤ)) →
        (∃ i, ∀ j k, j ≠ i → k ≠ i → B j k = A j k) → d B ≤ d A) →
      ∃ B : Matrix (Fin n) (Fin n) ℤ, B.IsSymm ∧
        (∀ i j, B i j = 1 ∨ B i j = -1) ∧ d A ≤ d B

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a034918.main := by
  intro average sylvester escape n hn hn2
  by_cases pow : ∃ k : ℕ, n = 2 ^ k
  · obtain ⟨k, rfl⟩ := pow
    obtain ⟨A, hAs, hAh, hAd⟩ := sylvester k
    refine ⟨A, hAs, fun i j => Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hAh.apply_mem i j), ?_⟩
    intro N _ hNe
    exact hadamard_dominates (by omega) A hAh hAd N hNe
  · have hn3 : 3 ≤ n := by
      have hn1 : n ≠ 1 := fun h => pow ⟨0, by simpa using h⟩
      omega
    obtain ⟨A, hAs, hAe, hAp, hmax, hstrict⟩ := exists_maximum_with_fewest_zeros (n := n)
    by_cases hzero : ∃ i j, A i j = 0
    · have hanti : ∀ i, A i i.rev ≠ 0 := by
        intro i hz
        have endpoint (v : ℤ) (hv : v ∈ ({-1, 0, 1} : Set ℤ)) (hv0 : v ≠ 0) :
            (A.updateRow i (Function.update (A i) i.rev v)).det < A.det := by
          apply hstrict _ (reflected_update_persym A hAs i v)
          · intro r c
            rw [reflected_update_apply]
            split_ifs
            · exact hv
            · exact hAe r c
          · intro r c ha
            rw [reflected_update_apply, if_neg]
            rintro ⟨rfl, rfl⟩
            exact ha hz
          · intro he
            have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i i.rev) he
            exact hv0 (by simpa [reflected_update_apply, hz] using h)
        have hpos := endpoint 1 (by simp) (by norm_num)
        have hneg := endpoint (-1) (by simp) (by norm_num)
        have hsum := average n A i hz
        omega
      let S := A.submatrix Fin.rev id
      have hS : S.IsSymm := (persym_iff_rev_rows_symm A).mp hAs
      have hSe : ∀ i j, S i j ∈ ({-1, 0, 1} : Set ℤ) := fun i j => hAe i.rev j
      have hSd : ∀ i, S i i ≠ 0 := by
        intro i
        simpa [S] using hanti i.rev
      have hSz : ∃ i j, S i j = 0 := by
        obtain ⟨i, j, hz⟩ := hzero
        exact ⟨i.rev, j, by simpa [S] using hz⟩
      have hrev : S.submatrix Fin.rev id = A := rev_rows_twice A
      have hpersym (B : Matrix (Fin n) (Fin n) ℤ) (hBs : B.IsSymm) :
          IsPersymmetric (B.submatrix Fin.rev id) :=
        (persym_iff_rev_rows_symm _).mpr (by rwa [rev_rows_twice])
      obtain ⟨B, hBs, hBe, hdom⟩ :=
        escape n hn3 (fun k hk => pow ⟨k, hk⟩) S hS hSe hSd hSz
          (by simpa only [hrev] using hAp)
          (by
            intro B hBs hBe hkeep hne
            simp only [hrev]
            apply hstrict _ (hpersym B hBs) (fun i j => hBe i.rev j)
            · intro i j ha
              have h := hkeep i.rev j
              simpa [S] using h (by simpa [S] using ha)
            · intro he
              apply hne
              rw [← rev_rows_twice B, he])
          (by
            intro B hBs hBe _
            simp only [hrev]
            exact hmax _ (hpersym B hBs) (fun i j => hBe i.rev j))
      refine ⟨B.submatrix Fin.rev id, hpersym B hBs, fun i j => hBe i.rev j, ?_⟩
      intro N hNs hNe
      simp only [hrev] at hdom
      exact (hmax N hNs hNe).trans hdom
    · refine ⟨A, hAs, ?_, hmax⟩
      intro i j
      have he := hAe i j
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with h | h | h
      · exact Or.inr h
      · exact (hzero ⟨i, j, h⟩).elim
      · exact Or.inl h

end OMA.R_oeis_a034918_R1
