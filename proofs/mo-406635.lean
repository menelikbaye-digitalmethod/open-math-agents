import OMAStatements.S_mo_406635

namespace ProofMo406635

open OMA.S_mo_406635 Polynomial Matrix

noncomputable def charPoly {n : ℕ} {R : Type*} [CommRing R]
    (P : Matrix (Fin n) (Fin n) R) : Polynomial R :=
  ((Polynomial.X : Polynomial R) • (1 : Matrix (Fin n) (Fin n) (Polynomial R)) +
    P.map (Polynomial.C : R →+* Polynomial R)).det

lemma charPoly_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (P : Matrix (Fin n) (Fin n) R) (f : R →+* S) :
    charPoly (P.map f) = (charPoly P).map f := by
  have hM : (Polynomial.X : Polynomial S) • (1 : Matrix (Fin n) (Fin n) (Polynomial S)) +
      (P.map f).map (Polynomial.C : S →+* Polynomial S) =
      ((Polynomial.X : Polynomial R) • (1 : Matrix (Fin n) (Fin n) (Polynomial R)) +
        P.map (Polynomial.C : R →+* Polynomial R)).map (Polynomial.mapRingHom f) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
      smul_eq_mul, Polynomial.coe_mapRingHom]
    split_ifs <;> simp
  rw [charPoly, hM, ← RingHom.mapMatrix_apply, ← RingHom.map_det, charPoly]
  rfl

private lemma charCoeff_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (P : Matrix (Fin n) (Fin n) R) (f : R →+* S) (k : ℕ) :
    charCoeff (P.map f) k = f (charCoeff P k) := by
  change (charPoly (P.map f)).coeff (n - k) = f ((charPoly P).coeff (n - k))
  rw [charPoly_map, Polynomial.coeff_map]

private lemma rankIdempotentAux_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (P : Matrix (Fin n) (Fin n) R) (f : R →+* S) (d : ℕ) :
    rankIdempotentAux (P.map f) d = f (rankIdempotentAux P d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero =>
      simp only [rankIdempotentAux, charCoeff_map]
    | succ d =>
      simp only [rankIdempotentAux, map_mul, map_sub, map_one, map_sum, charCoeff_map]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ih j.val j.isLt

lemma rankIdempotent_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (P : Matrix (Fin n) (Fin n) R) (f : R →+* S) (k : Fin (n + 1)) :
    rankIdempotent (P.map f) k = f (rankIdempotent P k) :=
  rankIdempotentAux_map P f (n - k.val)

private lemma eq_zero_of_forall_maximal {R : Type*} [CommRing R] (r : R)
    (h : ∀ (m : Ideal R), m.IsMaximal → ∀ [m.IsPrime],
      algebraMap R (Localization.AtPrime m) r = 0) :
    r = 0 := by
  by_contra hr
  let I : Ideal R :=
    { carrier := {x : R | x * r = 0}
      zero_mem' := zero_mul r
      add_mem' := fun hx hy => by dsimp at *; rw [add_mul, hx, hy, zero_add]
      smul_mem' := fun c x hx => by dsimp at *; rw [mul_assoc, hx, mul_zero] }
  have htop : I ≠ ⊤ := by
    intro heq
    have h1 : (1 : R) ∈ I := heq ▸ Submodule.mem_top
    exact hr (by simpa [I] using h1)
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal I htop
  have : m.IsPrime := hm.isPrime
  have hloc := h m hm
  obtain ⟨s, hs⟩ :=
    (IsLocalization.map_eq_zero_iff m.primeCompl (Localization.AtPrime m) r).mp hloc
  exact s.2 (hle hs)

lemma eq_of_forall_maximal {R : Type*} [CommRing R] (a b : R)
    (h : ∀ (m : Ideal R), m.IsMaximal → ∀ [m.IsPrime],
      algebraMap R (Localization.AtPrime m) a = algebraMap R (Localization.AtPrime m) b) :
    a = b :=
  sub_eq_zero.mp (eq_zero_of_forall_maximal (a - b) fun m hm _ => by
    rw [map_sub, h m hm, sub_self])

private lemma det_eq_of_isLocalRing {n : ℕ} {S : Type*} [CommRing S] [IsLocalRing S]
    (P : Matrix (Fin n) (Fin n) S) (hP : P * P = P) :
    ∃ k : Fin (n + 1),
      charPoly P = (Polynomial.X + 1) ^ k.val * Polynomial.X ^ (n - k.val) := by
  let V := Fin n → S
  let T : V →ₗ[S] V := Matrix.toLin' P
  have hT : T ∘ₗ T = T := by
    rw [← Matrix.toLin'_mul, hP]
  let V₁ : Submodule S V := LinearMap.range T
  let V₀ : Submodule S V := LinearMap.ker T
  let i₁ : V₁ →ₗ[S] V := V₁.subtype
  let s₁ : V →ₗ[S] V₁ := T.codRestrict V₁ (fun v => LinearMap.mem_range_self T v)
  have hs₁_surj : Function.Surjective s₁ := by
    rintro ⟨y, v, rfl⟩
    exact ⟨v, Subtype.ext rfl⟩
  have hsplit₁ : s₁ ∘ₗ i₁ = LinearMap.id := by
    ext ⟨y, v, rfl⟩ j
    exact congrArg (fun z : V => z j) (LinearMap.congr_fun hT v)
  have : Module.Projective S V₁ := Module.Projective.of_split i₁ s₁ hsplit₁
  have : Module.Finite S V₁ := Module.Finite.of_surjective s₁ hs₁_surj
  have : Module.Free S V₁ := Module.free_of_flat_of_isLocalRing
  let i₀ : V₀ →ₗ[S] V := V₀.subtype
  have hp₀_mem : ∀ v : V, v - T v ∈ V₀ := fun v => by
    simp only [V₀, LinearMap.mem_ker, map_sub]
    have ht : T (T v) = T v := LinearMap.congr_fun hT v
    rw [ht, sub_self]
  let s₀ : V →ₗ[S] V₀ := (LinearMap.id - T).codRestrict V₀ hp₀_mem
  have hs₀_surj : Function.Surjective s₀ := fun ⟨y, hy⟩ =>
    ⟨y, Subtype.ext (by simp [s₀, LinearMap.mem_ker.mp hy])⟩
  have hsplit₀ : s₀ ∘ₗ i₀ = LinearMap.id := by
    ext ⟨y, hy⟩ j
    simp [s₀, i₀, LinearMap.mem_ker.mp hy]
  have : Module.Projective S V₀ := Module.Projective.of_split i₀ s₀ hsplit₀
  have : Module.Finite S V₀ := Module.Finite.of_surjective s₀ hs₀_surj
  have : Module.Free S V₀ := Module.free_of_flat_of_isLocalRing
  let eSplit : (V₁ × V₀) ≃ₗ[S] V :=
    { toFun := fun p => p.1.1 + p.2.1
      map_add' := fun p q => by simp [add_add_add_comm]
      map_smul' := fun c p => by simp [smul_add]
      invFun := fun v => (s₁ v, s₀ v)
      left_inv := fun ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ => by
        obtain ⟨v, rfl⟩ := hy
        have hTv : T (T v + z) = T v := by
          rw [map_add, LinearMap.mem_ker.mp hz, add_zero]
          exact LinearMap.congr_fun hT v
        apply Prod.ext <;> apply Subtype.ext
        · exact hTv
        · simp [s₀, LinearMap.mem_ker.mp hz]
          have ht : T (T v) = T v := LinearMap.congr_fun hT v
          rw [ht, sub_self]
      right_inv := fun v => by simp [s₁, s₀] }
  let ι₁ := Module.Free.ChooseBasisIndex S V₁
  let b₁ := Module.Free.chooseBasis S V₁
  let ι₀ := Module.Free.ChooseBasisIndex S V₀
  let b₀ := Module.Free.chooseBasis S V₀
  have : Finite ι₁ := Module.Finite.finite_basis b₁
  have : Finite ι₀ := Module.Finite.finite_basis b₀
  classical
  let : Fintype ι₁ := Fintype.ofFinite ι₁
  let : Fintype ι₀ := Fintype.ofFinite ι₀
  let bProd : Module.Basis (ι₁ ⊕ ι₀) S (V₁ × V₀) := b₁.prod b₀
  let bSum : Module.Basis (ι₁ ⊕ ι₀) S V := bProd.map eSplit
  let bStd : Module.Basis (Fin n) S V := Pi.basisFun S (Fin n)
  have hcard : Fintype.card (ι₁ ⊕ ι₀) = n := by
    have h1 := Module.finrank_eq_card_basis bSum
    have h2 := Module.finrank_eq_card_basis bStd
    rw [h2, Fintype.card_fin] at h1
    exact h1.symm
  let eIdx : (ι₁ ⊕ ι₀) ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let b' : Module.Basis (Fin n) S V := bSum.reindex eIdx
  let Q : Matrix (Fin n) (Fin n) S := LinearMap.toMatrix b' bStd LinearMap.id
  let Qinv : Matrix (Fin n) (Fin n) S := LinearMap.toMatrix bStd b' LinearMap.id
  have hQQ : Qinv * Q = 1 := by
    rw [← LinearMap.toMatrix_comp (v₂ := bStd), LinearMap.id_comp, LinearMap.toMatrix_id]
  have hP_toM : LinearMap.toMatrix bStd bStd T = P := by
    ext i j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
    dsimp only [T]
    rw [Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single]
    simp
  let d : Fin n → S := fun j => if (eIdx.symm j).isLeft then 1 else 0
  have hconj : Qinv * P * Q = Matrix.diagonal d := by
    rw [← hP_toM, Matrix.mul_assoc, ← LinearMap.toMatrix_comp (v₂ := bStd), LinearMap.comp_id,
      ← LinearMap.toMatrix_comp (v₂ := bStd), LinearMap.id_comp]
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hb'j : b' j = eSplit (bProd (eIdx.symm j)) := by simp [b', bSum]
    cases hs : eIdx.symm j with
    | inl i₁ =>
      have hfix : T (b' j) = b' j := by
        have hval : b' j = (b₁ i₁).1 := by
          rw [hb'j, hs]
          simp [bProd, eSplit]
        rw [hval]
        obtain ⟨w, hw⟩ := (b₁ i₁).2
        rw [← hw]
        exact LinearMap.congr_fun hT w
      rw [hfix, b'.repr_self]
      by_cases hij : i = j
      · subst hij
        simp [d, hs]
      · simp [hij]
    | inr i₀ =>
      have hzero : T (b' j) = 0 := by
        have hval : b' j = (b₀ i₀).1 := by
          rw [hb'j, hs]
          simp [bProd, eSplit]
        rw [hval]
        exact LinearMap.mem_ker.mp (b₀ i₀).2
      rw [hzero, map_zero]
      simp only [Finsupp.zero_apply, Matrix.diagonal_apply, d]
      split_ifs with hij hL
      · exfalso; subst hij; simp [hs] at hL
      · rfl
      · rfl
  let QC : Matrix (Fin n) (Fin n) (Polynomial S) := Q.map Polynomial.C
  let QinvC : Matrix (Fin n) (Fin n) (Polynomial S) := Qinv.map Polynomial.C
  have hQC : QinvC * QC = 1 := by
    have h1 : (1 : Matrix (Fin n) (Fin n) S).map Polynomial.C = 1 := by
      ext i j; simp [Matrix.one_apply]
    rw [← Matrix.map_mul, hQQ, h1]
  have hdet_conj : charPoly P =
      ((Polynomial.X : Polynomial S) • (1 : Matrix (Fin n) (Fin n) (Polynomial S)) +
        (Matrix.diagonal d).map Polynomial.C).det := by
    calc charPoly P
        = (QinvC * QC).det * charPoly P := by rw [hQC, Matrix.det_one, one_mul]
      _ = QinvC.det * charPoly P * QC.det := by rw [Matrix.det_mul]; ring
      _ = (QinvC * ((Polynomial.X : Polynomial S) • 1 + P.map Polynomial.C) * QC).det := by
        simp only [charPoly, Matrix.det_mul]
      _ = ((Polynomial.X : Polynomial S) • 1 + (Qinv * P * Q).map Polynomial.C).det := by
        congr 1
        calc QinvC * ((Polynomial.X : Polynomial S) • 1 + P.map Polynomial.C) * QC
            = (Polynomial.X : Polynomial S) • (QinvC * QC) + QinvC * P.map Polynomial.C * QC := by
              rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
          _ = (Polynomial.X : Polynomial S) • 1 + (Qinv * P * Q).map Polynomial.C := by
              rw [hQC]; simp [QinvC, QC, Matrix.map_mul]
      _ = _ := by rw [hconj]
  have hdiag : (Polynomial.X : Polynomial S) • (1 : Matrix (Fin n) (Fin n) (Polynomial S)) +
      (Matrix.diagonal d).map Polynomial.C =
      Matrix.diagonal (fun j => Polynomial.X + Polynomial.C (d j)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hk_le : Fintype.card ι₁ ≤ n := by
    have := Fintype.card_sum (α := ι₁) (β := ι₀)
    omega
  refine ⟨⟨Fintype.card ι₁, Nat.lt_succ_of_le hk_le⟩, ?_⟩
  rw [hdet_conj, hdiag, Matrix.det_diagonal]
  have hprod : (∏ j : Fin n,
      (Polynomial.X + Polynomial.C (if (eIdx.symm j).isLeft then (1 : S) else 0))) =
      (∏ s : ι₁ ⊕ ι₀, (Polynomial.X + Polynomial.C (if Sum.isLeft s then (1 : S) else 0))) := by
    exact Fintype.prod_equiv eIdx.symm _ _ fun _ => rfl
  rw [Fintype.prod_sum_type] at hprod
  simp only [Sum.isLeft_inl, Sum.isLeft_inr, ↓reduceIte, Bool.false_eq_true, map_one, map_zero,
    add_zero, Finset.prod_const, Finset.card_univ] at hprod
  have hl : Fintype.card ι₀ = n - Fintype.card ι₁ := by
    have := Fintype.card_sum (α := ι₁) (β := ι₀)
    omega
  rw [hl] at hprod
  exact hprod

private lemma rankIdempotent_of_det_eq {n : ℕ} {S : Type*} [CommRing S]
    (P : Matrix (Fin n) (Fin n) S) (k : Fin (n + 1))
    (hdet : charPoly P = (Polynomial.X + 1) ^ k.val * Polynomial.X ^ (n - k.val)) :
    ∀ j : Fin (n + 1), rankIdempotent P j = if j = k then 1 else 0 := by
  have hcoeff : ∀ m : ℕ, m ≤ n →
      charCoeff P m = if m = k.val then 1 else if m < k.val then charCoeff P m else 0 := by
    intro m hm
    split_ifs with hm_eq hm_lt
    · subst hm_eq
      change (charPoly P).coeff (n - k.val) = 1
      rw [hdet, Polynomial.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self]
      have h0 : ((Polynomial.X + 1 : Polynomial S) ^ k.val).coeff 0 = 1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one, zero_add, one_pow]
      exact h0
    · rfl
    · have hlt : n - m < n - k.val := by omega
      change (charPoly P).coeff (n - m) = 0
      rw [hdet, Polynomial.coeff_mul_X_pow', if_neg (Nat.not_le_of_gt hlt)]
  have hzero : ∀ m : ℕ, k.val < m → m ≤ n → charCoeff P m = 0 := by
    intro m hm1 hm2
    have := hcoeff m hm2
    have hne : m ≠ k.val := hm1.ne'
    have hnlt : ¬ m < k.val := Nat.not_lt_of_gt hm1
    simpa [hne, hnlt] using this
  have hone : charCoeff P k.val = 1 := by
    have := hcoeff k.val (Nat.le_of_lt_succ k.isLt)
    simpa using this
  have haux : ∀ d : ℕ, d ≤ n →
      rankIdempotentAux P d = if d = n - k.val then 1 else 0 := by
    intro d hd
    induction d using Nat.strong_induction_on with
    | h d ih =>
      rcases lt_trichotomy d (n - k.val) with hlt | heq | hgt
      · have hcc : charCoeff P (n - d) = 0 := hzero (n - d) (by omega) (by omega)
        rw [if_neg hlt.ne]
        cases d with
        | zero => simpa [rankIdempotentAux] using hcc
        | succ d => simp [rankIdempotentAux, hcc]
      · rw [if_pos heq]
        have hnk : n - d = k.val := by omega
        cases d with
        | zero =>
          simp only [rankIdempotentAux]
          change charCoeff P n = 1
          have hk_eq : k.val = n := by omega
          simpa [hk_eq] using hone
        | succ d =>
          simp only [rankIdempotentAux, hnk, hone, mul_one]
          have hsum0 : (∑ j : Fin (d + 1), rankIdempotentAux P j.val) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [ih j.val j.isLt (by omega), if_neg (by omega)]
          rw [hsum0, sub_zero]
      · rw [if_neg hgt.ne']
        cases d with
        | zero => omega
        | succ d =>
          simp only [rankIdempotentAux]
          have hsum1 : (∑ j : Fin (d + 1), rankIdempotentAux P j.val) = 1 := by
            let j0 : Fin (d + 1) := ⟨n - k.val, by omega⟩
            rw [Finset.sum_eq_single j0]
            · rw [ih j0.val j0.isLt (by omega), if_pos rfl]
            · intro j _ hne
              rw [ih j.val j.isLt (by omega), if_neg (fun h => hne (Fin.ext h))]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          rw [hsum1, sub_self, zero_mul]
  intro j
  change rankIdempotentAux P (n - j.val) = if j = k then 1 else 0
  rw [haux (n - j.val) (Nat.sub_le n j.val)]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; apply h2; ext; omega
  · exfalso; apply h1; subst h2; rfl
  · rfl

lemma main_of_isLocalRing {n : ℕ} {S : Type*} [CommRing S] [IsLocalRing S]
    (P : Matrix (Fin n) (Fin n) S) (hP : P * P = P) :
    (∀ k : Fin (n + 1), rankIdempotent P k ^ 2 = rankIdempotent P k) ∧
    (∀ j k : Fin (n + 1), j ≠ k → rankIdempotent P j * rankIdempotent P k = 0) ∧
    (∑ k : Fin (n + 1), rankIdempotent P k = 1) ∧
    ((Polynomial.X : Polynomial S) • (1 : Matrix (Fin n) (Fin n) (Polynomial S)) +
        P.map (Polynomial.C : S →+* Polynomial S)).det =
      ∑ k : Fin (n + 1),
        Polynomial.C (rankIdempotent P k) * (Polynomial.X + 1) ^ k.val *
          Polynomial.X ^ (n - k.val) := by
  obtain ⟨k, hk⟩ := det_eq_of_isLocalRing P hP
  have he := rankIdempotent_of_det_eq P k hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    rw [he j]
    split_ifs <;> simp
  · intro j₁ j₂ hne
    rw [he j₁, he j₂]
    split_ifs with h1 h2 h2
    · exact False.elim (hne (h1.trans h2.symm))
    · simp
    · simp
    · simp
  · rw [Finset.sum_eq_single k]
    · rw [he k, if_pos rfl]
    · intro j _ hne; rw [he j, if_neg hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · change charPoly P = _
    rw [hk, Finset.sum_eq_single k]
    · rw [he k, if_pos rfl, map_one, one_mul]
    · intro j _ hne; rw [he j, if_neg hne, map_zero, zero_mul, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

end ProofMo406635

theorem OMA.solution : type_of% @OMA.S_mo_406635.main := by
  intro n R _ P hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    refine ProofMo406635.eq_of_forall_maximal _ _ fun m hm _ => ?_
    let f := algebraMap R (Localization.AtPrime m)
    have hPf : P.map f * P.map f = P.map f := by
      rw [← Matrix.map_mul, hP]
    have hloc := (ProofMo406635.main_of_isLocalRing (P.map f) hPf).1 k
    simpa [ProofMo406635.rankIdempotent_map] using hloc
  · intro j k hne
    refine ProofMo406635.eq_of_forall_maximal _ _ fun m hm _ => ?_
    let f := algebraMap R (Localization.AtPrime m)
    have hPf : P.map f * P.map f = P.map f := by
      rw [← Matrix.map_mul, hP]
    have hloc := (ProofMo406635.main_of_isLocalRing (P.map f) hPf).2.1 j k hne
    simpa [ProofMo406635.rankIdempotent_map] using hloc
  · refine ProofMo406635.eq_of_forall_maximal _ _ fun m hm _ => ?_
    let f := algebraMap R (Localization.AtPrime m)
    have hPf : P.map f * P.map f = P.map f := by
      rw [← Matrix.map_mul, hP]
    have hloc := (ProofMo406635.main_of_isLocalRing (P.map f) hPf).2.2.1
    simpa [ProofMo406635.rankIdempotent_map] using hloc
  · ext d
    refine ProofMo406635.eq_of_forall_maximal _ _ fun m hm _ => ?_
    let f := algebraMap R (Localization.AtPrime m)
    have hPf : P.map f * P.map f = P.map f := by
      rw [← Matrix.map_mul, hP]
    have hloc := congrArg (fun p : Polynomial (Localization.AtPrime m) => p.coeff d)
      (ProofMo406635.main_of_isLocalRing (P.map f) hPf).2.2.2
    change (ProofMo406635.charPoly (P.map f)).coeff d = _ at hloc
    have hL : f ((ProofMo406635.charPoly P).coeff d) = (ProofMo406635.charPoly (P.map f)).coeff d := by
      rw [ProofMo406635.charPoly_map, Polynomial.coeff_map]
    change f ((ProofMo406635.charPoly P).coeff d) = f _
    rw [hL, hloc, ← Polynomial.coeff_map]
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_C, ProofMo406635.rankIdempotent_map]
