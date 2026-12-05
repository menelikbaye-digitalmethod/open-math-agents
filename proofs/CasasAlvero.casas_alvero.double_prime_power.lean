import FormalConjectures.Paper.CasasAlvero

open Polynomial CasasAlvero

theorem OMA.solution : type_of% @CasasAlvero.casas_alvero.double_prime_power := by
  classical
  intro K _ _ P hP p k hp hd hP'
  let L := AlgebraicClosure K
  let PL := P.map (algebraMap K L)
  have hPLm : PL.Monic := hP.map _
  have hPLd : PL.natDegree = 2 * p ^ k := by rw [natDegree_map, hd]
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hpos : 0 < P.natDegree := by rw [hd]; positivity
  have hexL : ∃ α : L, PL = (X - C α) ^ PL.natDegree := by
    by_contra hnot
    have hca : HasCasasAlveroPropᵣ PL := hasCasasAlveroProp_iffᵣ.mp (HasCasasAlveroProp.map_iff.mpr hP')
    have hsp : PL.Splits := IsAlgClosed.splits PL
    have hcard : PL.roots.card = PL.natDegree := hsp.natDegree_eq_card_roots.symm
    have hprod : PL = (PL.roots.map fun r => X - C r).prod := by
      simpa [Multiset.map_id'] using hsp.eq_prod_roots_of_monic hPLm
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (s := PL.roots) fun h0 => by rw [h0, Multiset.card_zero] at hcard; omega
    have hdiff : ∃ b ∈ PL.roots, b ≠ a := by
      by_contra hall; push Not at hall
      refine hnot ⟨a, ?_⟩
      have hrep : PL.roots = Multiset.replicate PL.natDegree a := by rw [← hcard]; exact Multiset.eq_replicate_card.mpr hall
      conv_lhs => rw [hprod, hrep, Multiset.map_replicate, Multiset.prod_replicate]
    obtain ⟨b1, hb1, hb1ne⟩ := hdiff
    let fZ : ℤ →+* L := Int.castRingHom L
    let eZ : ℤ ≃+* fZ.range := RingEquiv.ofBijective fZ.rangeRestrict
      ⟨fun _ _ h => Int.cast_injective (congrArg Subtype.val h), fZ.rangeRestrict_surjective⟩
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hpZ.ne_zero).mpr hpZ
    let PI : Ideal fZ.range := (Ideal.span {(p : ℤ)}).map eZ.toRingHom
    have : PI.IsPrime := Ideal.map_isPrime_of_equiv eZ
    let R := LocalSubring.ofPrime fZ.range PI
    obtain ⟨V, hRV⟩ := R.exists_le_valuationSubring
    have hpA : ((p : ℕ) : fZ.range) ∈ PI := by
      rw [show ((p : ℕ) : fZ.range) = eZ (p : ℤ) by ext; simp [eZ, fZ]]
      exact Ideal.mem_map_of_mem eZ.toRingHom (Ideal.subset_span rfl)
    have hpR : ¬ IsUnit ((p : ℕ) : R.toSubring) := by
      have hm : algebraMap fZ.range R.toSubring ((p : ℕ) : fZ.range) ∈ IsLocalRing.maximalIdeal R.toSubring := by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal PI]; exact Ideal.mem_map_of_mem _ hpA
      rw [map_natCast] at hm; exact (IsLocalRing.mem_maximalIdeal _).mp hm
    have hpV : ((p : ℕ) : V) ∈ IsLocalRing.maximalIdeal V := (IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
      hpR (hRV.2.1 _ (by rwa [map_natCast]))
    haveI : CharP (IsLocalRing.ResidueField V) p := ringChar.of_eq <|
      (hp.eq_one_or_self_of_dvd _ (ringChar.dvd (by
        rw [← map_natCast (IsLocalRing.residue V) p]; exact (IsLocalRing.residue_eq_zero_iff _).mpr hpV))).resolve_left CharP.ringChar_ne_one
    let s : Finset L := (PL.roots.toFinset.image (· - a)).erase 0
    have hsne : s.Nonempty := ⟨b1 - a, Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hb1ne, Finset.mem_image.mpr ⟨b1, Multiset.mem_toFinset.mpr hb1, rfl⟩⟩⟩
    obtain ⟨c, hcs, hcm⟩ := s.exists_max_image V.valuation hsne
    have hc0 : c ≠ 0 := (Finset.mem_erase.mp hcs).1
    obtain ⟨b0, hb0f, hb0e⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hcs).2
    have hrmV (r : L) (hr : r ∈ PL.roots) : (r - a) / c ∈ V := by
      by_cases hra : r = a
      · subst hra; simp [V.zero_mem]
      · obtain ⟨u, hu⟩ := (V.valuation_le_iff _ _).mp (hcm (r - a) (Finset.mem_erase.mpr
          ⟨sub_ne_zero.mpr hra, Finset.mem_image.mpr ⟨r, Multiset.mem_toFinset.mpr hr, rfl⟩⟩))
        rw [← hu, mul_div_cancel_right₀ _ hc0]; exact u.2
    let rV : Multiset V := PL.roots.attach.map fun r => ⟨(r.1 - a) / c, hrmV r.1 r.2⟩
    let QV : V[X] := (rV.map fun x => X - C x).prod
    have hQVm : QV.Monic := monic_multiset_prod_of_monic _ _ fun x _ => monic_X_sub_C x
    have hQVd : QV.natDegree = PL.natDegree := by
      rw [natDegree_multiset_prod_of_monic _ fun _ h => let ⟨x, _, e⟩ := Multiset.mem_map.mp h; e ▸ monic_X_sub_C x]
      simp [Multiset.map_map, Function.comp_def, rV, hcard]
    have hQVr (x : V) (hx : x ∈ rV) : QV.IsRoot x := by
      rw [IsRoot, eval_multiset_prod]
      exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨X - C x, Multiset.mem_map.mpr ⟨x, hx, rfl⟩, by simp⟩)
    have hQV0 : QV.IsRoot 0 := hQVr 0 (Multiset.mem_map.mpr ⟨⟨a, ha⟩, Multiset.mem_attach _ _, by ext; simp⟩)
    have hQV1 : QV.IsRoot 1 := hQVr 1 (Multiset.mem_map.mpr ⟨⟨b0, Multiset.mem_toFinset.mp hb0f⟩, Multiset.mem_attach _ _, by ext; simp [hb0e, div_self hc0]⟩)
    have hQL : C (c ^ PL.natDegree) * QV.map V.subtype = PL.comp (C c * X + C a) := by
      have hm : QV.map V.subtype = (PL.roots.map fun r => X - C ((r - a) / c)).prod := by
        simp only [QV, rV, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def, Polynomial.map_sub, map_X, map_C]
        congr 1; conv_rhs => rw [← Multiset.attach_map_val PL.roots]
        rw [Multiset.map_map]; rfl
      rw [hm]; conv_rhs => rw [hprod]
      rw [multiset_prod_comp]
      have ht (r : L) : (X - C r).comp (C c * X + C a) = C c * (X - C ((r - a) / c)) := by
        simp only [sub_comp, X_comp, C_comp, mul_sub, ← C_mul, mul_div_cancel₀ _ hc0, map_sub]; ring
      simp only [Multiset.map_map, Function.comp_def, ht]
      rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, ← C_pow, hcard]
    have hQVca (i : ℕ) (hi : i ∈ Finset.range PL.natDegree) : ∃ x : V, QV.IsRoot x ∧ (QV.hasseDeriv i).IsRoot x := by
      obtain ⟨r, hrP, hrD⟩ := hca i hi
      have hrr : r ∈ PL.roots := (mem_roots hPLm.ne_zero).mpr hrP
      let x : V := ⟨(r - a) / c, hrmV r hrr⟩
      refine ⟨x, hQVr x (Multiset.mem_map.mpr ⟨⟨r, hrr⟩, Multiset.mem_attach _ _, rfl⟩), ?_⟩
      have hcxa : c * (x : L) + a = r := by change c * ((r - a) / c) + a = r; rw [mul_div_cancel₀ _ hc0, sub_add_cancel]
      have hdm : (hasseDeriv i (QV.map V.subtype)).eval (x : L) = 0 := by
        have h1 := congrArg (fun f => (hasseDeriv i f).eval (x : L)) hQL
        have hmd : hasseDeriv i (C (c ^ PL.natDegree) * QV.map V.subtype) = C (c ^ PL.natDegree) * hasseDeriv i (QV.map V.subtype) := by
          rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
        have hev : (hasseDeriv i (PL.comp (C c * X + C a))).eval (x : L) = c ^ i * (hasseDeriv i PL).eval (c * (x : L) + a) := by
          have hlin : (C c * X + C a).comp (X + C (x : L)) = (X + C (c * (x : L) + a)).comp (C c * X) := by
            simp [add_comp, mul_comp, C_comp, X_comp, mul_add, add_assoc]
          rw [← taylor_coeff, taylor_apply, comp_assoc, hlin, ← comp_assoc, ← taylor_apply, comp_C_mul_X_coeff, mul_comm, taylor_coeff]
        rw [hmd, eval_mul, eval_C, hev, hcxa, IsRoot.def.mp hrD, mul_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hc0)
      rw [IsRoot.def]; apply V.subtype_injective
      rw [map_zero, ← eval_map_apply, ← hasseDeriv_map]; exact hdm
    let π := IsLocalRing.residue V
    let kF := IsLocalRing.ResidueField V
    let Q : kF[X] := QV.map π
    have hQm : Q.Monic := hQVm.map π
    have hQd : Q.natDegree = 2 * p ^ k := by rw [hQVm.natDegree_map π, hQVd, hPLd]
    have hQ0 : Q.IsRoot 0 := by rw [IsRoot.def, ← map_zero π, eval_map_apply, IsRoot.def.mp hQV0, map_zero]
    have hQ1 : Q.IsRoot 1 := by rw [IsRoot.def, ← map_one π, eval_map_apply, IsRoot.def.mp hQV1, map_zero]
    have hQca : HasCasasAlveroPropᵣ Q := fun i hi => by
      rw [hQVm.natDegree_map π, hQVd] at hi
      obtain ⟨x, hx0, hxi⟩ := hQVca i hi
      exact ⟨π x, by rw [IsRoot.def, eval_map_apply, IsRoot.def.mp hx0, map_zero],
        by rw [IsRoot.def, hasseDeriv_map, eval_map_apply, IsRoot.def.mp hxi, map_zero]⟩
    have hch (j : ℕ) : (((2 * p ^ k).choose j : ℕ) : kF) =
        (if j = 2 * p ^ k then 1 else 0) + (if j = p ^ k then (2 : kF) else 0) + (if j = 0 then 1 else 0) := by
      haveI : Fact p.Prime := ⟨hp⟩
      have hpoly : (X + 1 : kF[X]) ^ (2 * p ^ k) = X ^ (2 * p ^ k) + C (2 : kF) * X ^ (p ^ k) + 1 := by
        rw [mul_comm 2 (p ^ k), pow_mul, add_pow_char_pow, one_pow, show C (2 : kF) = (2 : kF[X]) from map_ofNat C 2, pow_mul]; ring
      have hc := congrArg (fun f => f.coeff j) hpoly
      have hl : ((X + 1 : kF[X]) ^ (2 * p ^ k)).coeff j = (((2 * p ^ k).choose j : ℕ) : kF) := by
        rw [add_pow]; simp only [one_pow, mul_one, finsetSum_coeff, coeff_mul_natCast, coeff_X_pow, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq]; split_ifs with hj
        · simp
        · simp only [Finset.mem_range, not_lt] at hj; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      rw [hl] at hc; rw [hc]; simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_one]; split_ifs <;> ring
    have hch0 (j : ℕ) (h1 : 1 ≤ j) (h2 : j < 2 * p ^ k) (h3 : j ≠ p ^ k) : (((2 * p ^ k).choose j : ℕ) : kF) = 0 := by
      rw [hch]; simp [show j ≠ 2 * p ^ k by omega, h3, show j ≠ 0 by omega]
    have hup (d j : ℕ) (he : d = 2 * p ^ k - j) (hg : p ^ k < j) (hl : j < 2 * p ^ k) : Q.coeff j = 0 := by
      induction d using Nat.strong_induction_on generalizing j with
      | _ d ih =>
        have hh : Q.hasseDeriv j = C (Q.coeff j) := by
          ext m; rw [hasseDeriv_coeff, coeff_C]
          by_cases hm : m = 0
          · subst hm; simp
          · rw [if_neg hm]
            rcases lt_trichotomy (m + j) (2 * p ^ k) with hlt | heq | hgt
            · rw [ih (2 * p ^ k - (m + j)) (by omega) (m + j) rfl (by omega) hlt, mul_zero]
            · rw [heq, hch0 j (by omega) hl (by omega), zero_mul]
            · rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < m + j), mul_zero]
        obtain ⟨α, _, hα⟩ := hQca j (Finset.mem_range.mpr (by omega))
        simpa [IsRoot.def, hh] using hα
    have hlo (d j : ℕ) (he : d = p ^ k - j) (h1 : 1 ≤ j) (hl : j < p ^ k) : Q.coeff j = 0 := by
      induction d using Nat.strong_induction_on generalizing j with
      | _ d ih =>
        have hh : Q.hasseDeriv j = C (Q.coeff j) := by
          ext m; rw [hasseDeriv_coeff, coeff_C]
          by_cases hm : m = 0
          · subst hm; simp
          · rw [if_neg hm]
            rcases lt_trichotomy (m + j) (p ^ k) with hlt | heq | hgt
            · rw [ih (p ^ k - (m + j)) (by omega) (m + j) rfl (by omega) hlt, mul_zero]
            · rw [heq, (CharP.cast_eq_zero_iff kF p _).mpr (hp.dvd_choose_pow (by omega) (by omega)), zero_mul]
            · rcases lt_trichotomy (m + j) (2 * p ^ k) with hlt2 | heq2 | hgt2
              · rw [hup (2 * p ^ k - (m + j)) (m + j) rfl hgt hlt2, mul_zero]
              · rw [heq2, hch0 j (by omega) (by omega) (by omega), zero_mul]
              · rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < m + j), mul_zero]
        obtain ⟨α, _, hα⟩ := hQca j (Finset.mem_range.mpr (by omega))
        simpa [IsRoot.def, hh] using hα
    have hQf : Q = X ^ (2 * p ^ k) + C (Q.coeff (p ^ k)) * X ^ (p ^ k) := by
      ext j; simp only [coeff_add, coeff_X_pow, coeff_C_mul]
      by_cases h2 : j = 2 * p ^ k
      · subst h2; rw [if_pos rfl, if_neg (by omega), mul_zero, add_zero, ← hQd, coeff_natDegree, hQm.leadingCoeff]
      · by_cases h1p : j = p ^ k
        · subst h1p; simp [h2]
        · simp only [if_neg h2, if_neg h1p, mul_zero, add_zero]
          by_cases hj0 : j = 0
          · subst hj0; rw [coeff_zero_eq_eval_zero]; exact hQ0
          · by_cases hlt1 : j < p ^ k
            · exact hlo (p ^ k - j) j rfl (by omega) hlt1
            · by_cases hlt2 : j < 2 * p ^ k
              · exact hup (2 * p ^ k - j) j rfl (by omega) hlt2
              · exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hcp : Q.coeff (p ^ k) = -1 := eq_neg_of_add_eq_zero_right <| by
      have := hQ1; rw [IsRoot.def, hQf] at this; simpa using this
    have hQe : Q = X ^ (2 * p ^ k) - X ^ (p ^ k) := by rw [hQf, hcp, map_neg, map_one, neg_mul, one_mul, sub_eq_add_neg]
    have hmid : Q.hasseDeriv (p ^ k) = C (2 : kF) * X ^ (p ^ k) - 1 := by
      ext m; rw [hasseDeriv_coeff, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_one]
      by_cases hm0 : m = 0
      · subst hm0; simp [show 0 ≠ p ^ k by omega, hcp]
      · by_cases hmp : m = p ^ k
        · subst hmp
          rw [show p ^ k + p ^ k = 2 * p ^ k by ring, hch, if_neg (by omega), if_pos rfl, if_neg (by omega),
            zero_add, add_zero, ← hQd, coeff_natDegree, hQm.leadingCoeff, if_pos rfl]; ring
        · simp only [if_neg hmp, if_neg hm0, mul_zero, sub_zero]
          rw [if hlt : m + p ^ k < 2 * p ^ k then hup (2 * p ^ k - (m + p ^ k)) (m + p ^ k) rfl (by omega) hlt
            else coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    obtain ⟨α, hαQ, hαD⟩ := hQca (p ^ k) (Finset.mem_range.mpr (by omega))
    rw [IsRoot.def, hQe] at hαQ; rw [IsRoot.def, hmid] at hαD
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one] at hαQ hαD
    rw [show α ^ (2 * p ^ k) = (α ^ (p ^ k)) ^ 2 by rw [mul_comm, pow_mul]] at hαQ
    rcases mul_eq_zero.mp (by linear_combination hαQ : α ^ (p ^ k) * (α ^ (p ^ k) - 1) = 0) with hz | ho
    · rw [hz, mul_zero, zero_sub, neg_eq_zero] at hαD; exact one_ne_zero hαD
    · rw [sub_eq_zero.mp ho, mul_one] at hαD; exact one_ne_zero (by linear_combination hαD)
  obtain ⟨α, eq⟩ := hexL
  dsimp only [PL] at eq
  let α' : K := - P.nextCoeff / P.natDegree
  have hα' : algebraMap K L α' = α := by
    simp_rw [α', div_eq_inv_mul, map_mul, map_neg, ← nextCoeff_map (algebraMap K L).injective,
      congr_arg nextCoeff eq, (monic_X_sub_C α).nextCoeff_pow, nextCoeff_X_sub_C, nsmul_eq_mul,
      mul_neg _ α, neg_neg, ← mul_assoc, natDegree_map, map_inv₀, map_natCast]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne'), one_mul]
  exact ⟨α', map_injective _ (algebraMap K L).injective (by simpa [hα'] using eq)⟩
