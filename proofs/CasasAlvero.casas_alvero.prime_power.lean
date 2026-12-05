import FormalConjectures.Paper.CasasAlvero

open Polynomial CasasAlvero

theorem OMA.solution : type_of% @CasasAlvero.casas_alvero.prime_power := by
  classical
  intro K _ _ P hP p n hp hd hP'
  let L := AlgebraicClosure K
  let PL := P.map (algebraMap K L)
  have hPLm : PL.Monic := hP.map _
  have hPLd : PL.natDegree = p ^ n := by rw [natDegree_map, hd]
  have hPLca : HasCasasAlveroPropᵣ PL := hasCasasAlveroProp_iffᵣ.mp (HasCasasAlveroProp.map_iff.mpr hP')
  have hpos : 0 < P.natDegree := hd ▸ pow_pos hp.pos n
  have hexL : ∃ α : L, PL = (X - C α) ^ PL.natDegree := by
    by_contra hnot
    have hsp : PL.Splits := IsAlgClosed.splits PL
    have hcard : PL.roots.card = PL.natDegree := hsp.natDegree_eq_card_roots.symm
    have hprod : PL = (PL.roots.map fun r => X - C r).prod := by
      simpa [Multiset.map_id'] using hsp.eq_prod_roots_of_monic hPLm
    obtain ⟨a, har⟩ := Multiset.exists_mem_of_ne_zero (s := PL.roots) fun h0 => by
      rw [h0, Multiset.card_zero] at hcard; omega
    obtain ⟨b₁, hb₁r, hb₁ne⟩ : ∃ b ∈ PL.roots, b ≠ a := by
      by_contra! hall; refine hnot ⟨a, ?_⟩
      have hrep : PL.roots = Multiset.replicate PL.natDegree a := hcard ▸ Multiset.eq_replicate_card.mpr hall
      conv_lhs => rw [hprod, hrep, Multiset.map_replicate, Multiset.prod_replicate]
    let f : ℤ →+* L := Int.castRingHom L
    let A : Subring L := f.range
    let e : ℤ ≃+* A := RingEquiv.ofBijective f.rangeRestrict
      ⟨fun _ _ h => Int.cast_injective (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
    let Pi : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hPi : Pi.IsPrime := (Ideal.span_singleton_prime hpz.ne_zero).mpr hpz
    let P_A : Ideal A := Pi.map e.toRingHom
    have hPA : P_A.IsPrime := Ideal.map_isPrime_of_equiv e
    let R : LocalSubring L := LocalSubring.ofPrime A P_A
    obtain ⟨V, hRV⟩ := R.exists_le_valuationSubring
    have hpA : ((p : ℕ) : A) ∈ P_A := by
      rw [show ((p : ℕ) : A) = e (p : ℤ) by ext; simp [e, f]]
      exact Ideal.mem_map_of_mem e.toRingHom (Ideal.subset_span rfl)
    have hpR : ¬ IsUnit ((p : ℕ) : R.toSubring) :=
      (IsLocalRing.mem_maximalIdeal _).mp <| by
        rw [← map_natCast (algebraMap A R.toSubring), ← IsLocalization.AtPrime.map_eq_maximalIdeal P_A]
        exact Ideal.mem_map_of_mem _ hpA
    have hpV : ((p : ℕ) : V) ∈ IsLocalRing.maximalIdeal V :=
      (IsLocalRing.mem_maximalIdeal _).mpr fun hu => hpR (hRV.2.1 _ (by rwa [map_natCast]))
    have hchar : CharP (IsLocalRing.ResidueField V) p :=
      ringChar.of_eq <| (hp.eq_one_or_self_of_dvd _ (ringChar.dvd <| by
        rw [← map_natCast (IsLocalRing.residue V)]; exact (IsLocalRing.residue_eq_zero_iff _).mpr hpV)).resolve_left
        CharP.ringChar_ne_one
    let s : Finset L := (PL.roots.toFinset.image (· - a)).erase 0
    have hsne : s.Nonempty := ⟨b₁ - a, Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hb₁ne,
      Finset.mem_image.mpr ⟨b₁, Multiset.mem_toFinset.mpr hb₁r, rfl⟩⟩⟩
    obtain ⟨c, hcs, hcmax⟩ := s.exists_max_image V.valuation hsne
    have hc0 : c ≠ 0 := (Finset.mem_erase.mp hcs).1
    obtain ⟨b₀, hb₀f, hb₀e⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hcs).2
    have hrmV (r : L) (hr : r ∈ PL.roots) : (r - a) / c ∈ V := by
      by_cases hra : r = a
      · subst hra; simp [V.zero_mem]
      · obtain ⟨u, hu⟩ := (V.valuation_le_iff _ _).mp (hcmax _ (Finset.mem_erase.mpr
          ⟨sub_ne_zero.mpr hra, Finset.mem_image.mpr ⟨r, Multiset.mem_toFinset.mpr hr, rfl⟩⟩))
        rw [← hu, mul_div_cancel_right₀ _ hc0]; exact u.2
    let rV : Multiset V := PL.roots.attach.map fun r => ⟨(r.1 - a) / c, hrmV r.1 r.2⟩
    let QV : V[X] := (rV.map fun x => X - C x).prod
    have hQVm : QV.Monic := monic_multiset_prod_of_monic _ _ fun x _ => monic_X_sub_C x
    have hQVd : QV.natDegree = PL.natDegree := by
      rw [natDegree_multiset_prod_of_monic _ (by rintro _ h; obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp h; exact monic_X_sub_C x)]
      simp only [Multiset.map_map, Function.comp_def, natDegree_X_sub_C, Multiset.map_const',
        Multiset.sum_replicate, smul_eq_mul, mul_one, rV, Multiset.card_attach, hcard]
    have hQVr (x : V) (hx : x ∈ rV) : QV.IsRoot x := by
      rw [IsRoot, eval_multiset_prod]
      exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨X - C x, Multiset.mem_map.mpr ⟨x, hx, rfl⟩, by simp⟩)
    have hQV0 : QV.IsRoot 0 := hQVr 0 (Multiset.mem_map.mpr ⟨⟨a, har⟩, Multiset.mem_attach _ _, by ext; simp⟩)
    have hQV1 : QV.IsRoot 1 := hQVr 1 (Multiset.mem_map.mpr
      ⟨⟨b₀, Multiset.mem_toFinset.mp hb₀f⟩, Multiset.mem_attach _ _, by ext; simp [hb₀e, div_self hc0]⟩)
    have hQLeq : C (c ^ PL.natDegree) * QV.map V.subtype = PL.comp (C c * X + C a) := by
      have hmap : QV.map V.subtype = (PL.roots.map fun r => X - C ((r - a) / c)).prod := by
        simp only [QV, rV, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def,
          Polynomial.map_sub, map_X, map_C]
        congr 1; conv_rhs => rw [← Multiset.attach_map_val PL.roots]
        rw [Multiset.map_map]; simp [Function.comp_def]
      rw [hmap]; conv_rhs => rw [hprod]
      rw [multiset_prod_comp]
      have ht (r : L) : (X - C r).comp (C c * X + C a) = C c * (X - C ((r - a) / c)) := by
        simp only [sub_comp, X_comp, C_comp, mul_sub, ← C_mul, mul_div_cancel₀ _ hc0, map_sub]; ring
      simp only [Multiset.map_map, Function.comp_def, ht]
      rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, ← C_pow, hcard]
    let π := IsLocalRing.residue V
    let Q := QV.map π
    have hQm : Q.Monic := hQVm.map π
    have hQd : Q.natDegree = p ^ n := by rw [hQVm.natDegree_map π, hQVd, hPLd]
    have hQ0 : Q.IsRoot 0 := by rw [IsRoot.def, ← map_zero π, eval_map_apply, IsRoot.def.mp hQV0, map_zero]
    have hQ1 : Q.IsRoot 1 := by rw [IsRoot.def, ← map_one π, eval_map_apply, IsRoot.def.mp hQV1, map_zero]
    have hQca : HasCasasAlveroPropᵣ Q := fun i hi => by
      rw [hQVm.natDegree_map π, hQVd] at hi
      obtain ⟨r, hrP, hrd⟩ := hPLca i hi
      have hrr : r ∈ PL.roots := (mem_roots hPLm.ne_zero).mpr hrP
      let x : V := ⟨(r - a) / c, hrmV r hrr⟩
      have hdm : (hasseDeriv i (QV.map V.subtype)).eval (x : L) = 0 := by
        have h1 := congrArg (fun g => (hasseDeriv i g).eval (x : L)) hQLeq
        have hmd : hasseDeriv i (C (c ^ PL.natDegree) * QV.map V.subtype) =
            C (c ^ PL.natDegree) * hasseDeriv i (QV.map V.subtype) := by
          rw [← smul_eq_C_mul, ← smul_eq_C_mul, map_smul]
        have hev : (hasseDeriv i (PL.comp (C c * X + C a))).eval (x : L) =
            c ^ i * (hasseDeriv i PL).eval (c * (x : L) + a) := by
          have hlin : (C c * X + C a).comp (X + C (x : L)) = (X + C (c * (x : L) + a)).comp (C c * X) := by
            simp [add_comp, mul_comp, C_comp, X_comp, mul_add, add_assoc]
          rw [← taylor_coeff, taylor_apply, comp_assoc, hlin, ← comp_assoc,
            ← taylor_apply (c * (x : L) + a) PL, Polynomial.comp_C_mul_X_coeff, mul_comm, taylor_coeff]
        rw [hmd, eval_mul, eval_C, hev, show c * (x : L) + a = r by dsimp [x]; rw [mul_div_cancel₀ _ hc0, sub_add_cancel],
          IsRoot.def.mp hrd, mul_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hc0)
      have hxi : (QV.hasseDeriv i).IsRoot x := by
        rw [IsRoot.def]; apply V.subtype_injective; rw [map_zero, ← eval_map_apply, ← hasseDeriv_map]; exact hdm
      exact ⟨π x, by rw [IsRoot.def, eval_map_apply, IsRoot.def.mp (hQVr x (Multiset.mem_map.mpr ⟨⟨r, hrr⟩, Multiset.mem_attach _ _, rfl⟩)), map_zero],
        by rw [IsRoot.def, hasseDeriv_map, eval_map_apply, IsRoot.def.mp hxi, map_zero]⟩
    have hcz : ∀ d j, d = p ^ n - j → 1 ≤ j → j < p ^ n → Q.coeff j = 0 := fun d => by
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro j hdj hj1 hjlt
        have hh : Q.hasseDeriv j = C (Q.coeff j) := by
          ext m; rw [hasseDeriv_coeff, coeff_C]
          by_cases hm : m = 0; · subst hm; simp
          rw [if_neg hm]
          rcases lt_trichotomy (m + j) (p ^ n) with hlt | heq | hgt
          · rw [ih (p ^ n - (m + j)) (by omega) (m + j) rfl (by omega) hlt, mul_zero]
          · rw [heq, (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField V) p _).mpr (hp.dvd_choose_pow (by omega) (by omega)), zero_mul]
          · rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < m + j), mul_zero]
        obtain ⟨α, _, hα⟩ := hQca j (Finset.mem_range.mpr (by omega))
        simpa [IsRoot.def, hh] using hα
    have hQeq : Q = X ^ (p ^ n) := by
      ext j; rw [coeff_X_pow]; split_ifs with h
      · subst h; rw [← hQd, coeff_natDegree, hQm.leadingCoeff]
      · by_cases hj0 : j = 0; · subst hj0; rwa [coeff_zero_eq_eval_zero]
        by_cases hjlt : j < p ^ n; · exact hcz (p ^ n - j) j rfl (by omega) hjlt
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    rw [IsRoot.def, hQeq, eval_pow, eval_X, one_pow] at hQ1; exact one_ne_zero hQ1
  obtain ⟨α, eq⟩ := hexL
  have eq' : P.map (algebraMap K L) = (X - C α) ^ P.natDegree := by simpa [PL, natDegree_map] using eq
  let α' : K := -P.nextCoeff / P.natDegree
  have hα' : algebraMap K L α' = α := by
    simp_rw [α', div_eq_inv_mul, map_mul, map_neg, ← nextCoeff_map (algebraMap K L).injective,
      congr_arg nextCoeff eq', (monic_X_sub_C α).nextCoeff_pow,
      nextCoeff_X_sub_C, nsmul_eq_mul, mul_neg _ α, neg_neg, ← mul_assoc, map_inv₀, map_natCast]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne'), one_mul]
  refine ⟨α', map_injective _ (algebraMap K L).injective (by simpa [hα'] using eq')⟩
