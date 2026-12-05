import OMAStatements.S_mo_309858

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace MO309858

open MvPolynomial

private abbrev R := MvPolynomial ℕ ℚ

private lemma not_isNoetherianRing_R : ¬ IsNoetherianRing R := by
  intro hnoeth
  let J : Ideal R := Ideal.span (Set.range (X : ℕ → R))
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian J
  let N : ℕ := s.sup (fun p => p.support.sup (fun d => d.support.sup id)) + 1
  let e0 : R →+* ℚ := eval (fun _ : ℕ => (0 : ℚ))
  let eN : R →+* ℚ := eval (fun k : ℕ => if k = N then (1 : ℚ) else 0)
  have hJ0 : J ≤ RingHom.ker e0 := by
    rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    simp [e0]
  have hsN : (s : Set R) ⊆ RingHom.ker eN := by
    intro p hp
    change eN p = 0
    have hpJ : p ∈ J := by
      rw [← hs]
      exact Ideal.subset_span hp
    have hp0 : e0 p = 0 := hJ0 hpJ
    have heq : eN p = e0 p := by
      change eval (fun k : ℕ => if k = N then (1 : ℚ) else 0) p = eval (fun _ : ℕ => (0 : ℚ)) p
      rw [eval_eq, eval_eq]
      refine Finset.sum_congr rfl fun d hd => ?_
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      have hklt : k < N := by
        have h1 : k ≤ d.support.sup id := Finset.le_sup (f := id) hk
        have h2 : d.support.sup id ≤ p.support.sup (fun e => e.support.sup id) :=
          Finset.le_sup (f := fun e : ℕ →₀ ℕ => e.support.sup id) hd
        have h3 : p.support.sup (fun e => e.support.sup id) ≤
            s.sup (fun q => q.support.sup (fun e => e.support.sup id)) :=
          Finset.le_sup (f := fun q : R => q.support.sup (fun e => e.support.sup id))
            (Finset.mem_coe.mp hp)
        omega
      simp [Nat.ne_of_lt hklt]
    rw [heq, hp0]
  have hJN : J ≤ RingHom.ker eN := by
    rw [← hs, Ideal.span_le]
    exact hsN
  have hXN : X N ∈ J := Ideal.subset_span ⟨N, rfl⟩
  have h0 : eN (X N) = 0 := hJN hXN
  simp [eN] at h0

private noncomputable def killVars (T : Finset ℕ) : R →+* R :=
  eval₂Hom C (fun k => if k ∈ T then 0 else X k)

private lemma span_X_eq_ker_killVars (T : Finset ℕ) :
    Ideal.span ((X : ℕ → R) '' (T : Set ℕ)) = RingHom.ker (killVars T) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨k, hk, rfl⟩
    change killVars T (X k) = 0
    simp [killVars, Finset.mem_coe.mp hk]
  · intro p hp
    rw [RingHom.mem_ker] at hp
    let P : (ℕ →₀ ℕ) → Prop := fun d => ∀ k ∈ T, d k = 0
    let p1 : R := ∑ d ∈ p.support.filter P, monomial d (p.coeff d)
    let p2 : R := ∑ d ∈ p.support.filter (fun d => ¬ P d), monomial d (p.coeff d)
    have hsplit : p = p1 + p2 := by
      conv_lhs => rw [p.as_sum]
      exact (Finset.sum_filter_add_sum_filter_not p.support P _).symm
    have hp2 : p2 ∈ Ideal.span ((X : ℕ → R) '' (T : Set ℕ)) := by
      refine Ideal.sum_mem _ fun d hd => ?_
      simp only [Finset.mem_filter, P, not_forall] at hd
      obtain ⟨_, k, hkT, hdk⟩ := hd
      have hle : Finsupp.single k 1 ≤ d := by
        rw [Finsupp.single_le_iff]
        omega
      have hmul : monomial d (p.coeff d) = X k * monomial (d - Finsupp.single k 1) (p.coeff d) := by
        rw [X, monomial_mul, one_mul, add_tsub_cancel_of_le hle]
      rw [hmul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨k, hkT, rfl⟩)
    have hp2_ker : killVars T p2 = 0 := by
      have hle : Ideal.span ((X : ℕ → R) '' (T : Set ℕ)) ≤ RingHom.ker (killVars T) := by
        rw [Ideal.span_le]
        rintro _ ⟨k, hk, rfl⟩
        change killVars T (X k) = 0
        simp [killVars, Finset.mem_coe.mp hk]
      exact hle hp2
    have hp1_fix : killVars T p1 = p1 := by
      simp only [p1, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp only [Finset.mem_filter, P] at hd
      rw [killVars, eval₂Hom_monomial]
      have hprod : d.prod (fun k n => (if k ∈ T then (0 : R) else X k) ^ n) =
          d.prod (fun k n => X k ^ n) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hnot : k ∉ T := fun hkT => (Finsupp.mem_support_iff.mp hk) (hd.2 k hkT)
        simp [hnot]
      rw [hprod, ← monomial_eq]
    have hp1_zero : p1 = 0 := by
      have h := hp
      rw [hsplit, map_add, hp1_fix, hp2_ker, add_zero] at h
      exact h
    rw [hsplit, hp1_zero, zero_add]
    exact hp2

private lemma isPrime_span_X (T : Finset ℕ) :
    (Ideal.span ((X : ℕ → R) '' (T : Set ℕ))).IsPrime := by
  rw [span_X_eq_ker_killVars]
  exact RingHom.ker_isPrime (killVars T)

private lemma disjoint_powers_X0 {T : Finset ℕ} (h0 : 0 ∉ T) :
    Disjoint (Submonoid.powers (X 0 : R) : Set R)
      (Ideal.span ((X : ℕ → R) '' (T : Set ℕ)) : Set R) := by
  rw [Set.disjoint_left]
  rintro _ ⟨n, rfl⟩ hmem
  rw [span_X_eq_ker_killVars] at hmem
  change killVars T (X 0 ^ n) = 0 at hmem
  rw [map_pow] at hmem
  have hval : killVars T (X 0) = X 0 := by
    simp [killVars, h0]
  rw [hval] at hmem
  exact pow_ne_zero n (X_ne_zero 0) hmem

private lemma prime_lt_span_X0_eq_bot {Q : Ideal R} [Q.IsPrime]
    (hQ : Q < Ideal.span ({X 0} : Set R)) : Q = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  have hpow : ∀ n : ℕ, ∃ g ∈ Q, f = X 0 ^ n * g := by
    intro n
    induction n with
    | zero => exact ⟨f, hf, by simp⟩
    | succ n ih =>
      obtain ⟨g, hgQ, hfg⟩ := ih
      have hgP : g ∈ Ideal.span ({X 0} : Set R) := hQ.le hgQ
      rw [Ideal.mem_span_singleton] at hgP
      obtain ⟨h, rfl⟩ := hgP
      have hhQ : h ∈ Q := by
        rcases Ideal.IsPrime.mem_or_mem ‹Q.IsPrime› hgQ with hX | hh
        · exfalso
          exact not_le_of_gt hQ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hX))
        · exact hh
      exact ⟨h, hhQ, by rw [hfg]; ring⟩
  ext d
  rw [coeff_zero]
  obtain ⟨g, _, hfg⟩ := hpow (d 0 + 1)
  rw [hfg]
  have hXpow : (X 0 : R) ^ (d 0 + 1) = monomial (Finsupp.single 0 (d 0 + 1)) 1 := by
    rw [X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hXpow, coeff_monomial_mul']
  have hnotle : ¬ (Finsupp.single 0 (d 0 + 1) ≤ d) := by
    rw [Finsupp.single_le_iff]
    omega
  rw [if_neg hnotle]

private lemma height_I_le_one :
    (Ideal.span ({X 0 * X 1, X 0 * X 2} : Set R)).height ≤ 1 := by
  let P0 : Ideal R := Ideal.span ({X 0} : Set R)
  have hP0_eq : P0 = Ideal.span ((X : ℕ → R) '' (({0} : Finset ℕ) : Set ℕ)) := by
    simp [P0]
  have hP0_prime : P0.IsPrime := by
    rw [hP0_eq]
    exact isPrime_span_X {0}
  have hle : Ideal.span ({X 0 * X 1, X 0 * X 2} : Set R) ≤ P0 := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact Ideal.mul_mem_right _ P0 (Ideal.subset_span rfl)
    · exact Ideal.mul_mem_right _ P0 (Ideal.subset_span rfl)
  calc (Ideal.span ({X 0 * X 1, X 0 * X 2} : Set R)).height
      ≤ P0.height := Ideal.height_mono hle
    _ ≤ (1 : ℕ) := by
      rw [Ideal.height_le_iff]
      intro q hq hlt
      rw [@prime_lt_span_X0_eq_bot q hq hlt, Ideal.height_bot]
      exact zero_lt_one

private lemma two_le_height_Ie :
    (2 : ℕ∞) ≤
      (Ideal.map (algebraMap R (Localization (Submonoid.powers (X 0 : R))))
        (Ideal.span ({X 0 * X 1, X 0 * X 2} : Set R))).height := by
  let S : Submonoid R := Submonoid.powers (X 0 : R)
  let L := Localization S
  let f : R →+* L := algebraMap R L
  let I : Ideal R := Ideal.span ({X 0 * X 1, X 0 * X 2} : Set R)
  let P1 : Ideal R := Ideal.span ((X : ℕ → R) '' (({1} : Finset ℕ) : Set ℕ))
  let P2 : Ideal R := Ideal.span ((X : ℕ → R) '' (({1, 2} : Finset ℕ) : Set ℕ))
  have hP1 : P1.IsPrime := isPrime_span_X {1}
  have hP2 : P2.IsPrime := isPrime_span_X {1, 2}
  have hbot : (⊥ : Ideal R).IsPrime := Ideal.isPrime_bot
  have hdisj_bot : Disjoint (S : Set R) ((⊥ : Ideal R) : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hmem
    change X 0 ^ n ∈ (⊥ : Ideal R) at hmem
    rw [Ideal.mem_bot] at hmem
    exact pow_ne_zero n (X_ne_zero 0) hmem
  have hdisj1 : Disjoint (S : Set R) (P1 : Set R) := disjoint_powers_X0 (by decide)
  have hdisj2 : Disjoint (S : Set R) (P2 : Set R) := disjoint_powers_X0 (by decide)
  have hmap_eq : Ideal.map f I = Ideal.map f P2 := by
    apply le_antisymm
    · refine Ideal.map_mono ?_
      rw [Ideal.span_le]
      rintro _ (rfl | rfl)
      · exact Ideal.mul_mem_left P2 _ (Ideal.subset_span ⟨1, by simp, rfl⟩)
      · exact Ideal.mul_mem_left P2 _ (Ideal.subset_span ⟨2, by simp, rfl⟩)
    · rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro _ ⟨k, hk, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hk
      obtain ⟨u, hu⟩ := IsLocalization.map_units L ⟨(X 0 : R), Submonoid.mem_powers (X 0 : R)⟩
      change (u : L) = f (X 0) at hu
      change f (X k) ∈ Ideal.map f I
      rcases hk with rfl | rfl
      · have hmem : f (X 0 * X 1) ∈ Ideal.map f I :=
          Ideal.mem_map_of_mem f (Ideal.subset_span (Set.mem_insert _ _))
        have heq : f (X 1) = (u⁻¹ : Lˣ) * f (X 0 * X 1) := by
          rw [map_mul, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
        rw [heq]
        exact Ideal.mul_mem_left _ _ hmem
      · have hmem : f (X 0 * X 2) ∈ Ideal.map f I :=
          Ideal.mem_map_of_mem f (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
        have heq : f (X 2) = (u⁻¹ : Lˣ) * f (X 0 * X 2) := by
          rw [map_mul, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
        rw [heq]
        exact Ideal.mul_mem_left _ _ hmem
  have hQ0_prime : (Ideal.map f ⊥).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint S L ⊥ hbot hdisj_bot
  have hQ1_prime : (Ideal.map f P1).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint S L P1 hP1 hdisj1
  have hQ2_prime : (Ideal.map f P2).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint S L P2 hP2 hdisj2
  have hlt01 : Ideal.map f ⊥ < Ideal.map f P1 := by
    refine lt_of_le_of_ne (Ideal.map_mono bot_le) fun heq => ?_
    have hcomap : (⊥ : Ideal R) = P1 := by
      have h0 := IsLocalization.under_map_of_isPrime_disjoint S L hbot hdisj_bot
      have h1 := IsLocalization.under_map_of_isPrime_disjoint S L hP1 hdisj1
      rw [← h0, ← h1, heq]
    have hX1 : (X 1 : R) ∈ P1 := Ideal.subset_span ⟨1, by simp, rfl⟩
    rw [← hcomap, Ideal.mem_bot] at hX1
    exact X_ne_zero 1 hX1
  have hlt12 : Ideal.map f P1 < Ideal.map f P2 := by
    have hle12 : P1 ≤ P2 := Ideal.span_mono (Set.image_mono (by intro k hk; simp_all))
    refine lt_of_le_of_ne (Ideal.map_mono hle12) fun heq => ?_
    have hcomap : P1 = P2 := by
      have h1 := IsLocalization.under_map_of_isPrime_disjoint S L hP1 hdisj1
      have h2 := IsLocalization.under_map_of_isPrime_disjoint S L hP2 hdisj2
      rw [← h1, ← h2, heq]
    have hX2 : (X 2 : R) ∈ P1 := by
      rw [hcomap]
      exact Ideal.subset_span ⟨2, by simp, rfl⟩
    dsimp only [P1] at hX2
    rw [span_X_eq_ker_killVars, RingHom.mem_ker] at hX2
    have hval : killVars {1} (X 2) = X 2 := by simp [killVars]
    rw [hval] at hX2
    exact X_ne_zero 2 hX2
  rw [hmap_eq]
  have h01 := @Ideal.height_add_one_le_of_lt_of_isPrime _ _ _ _ hQ0_prime hQ1_prime hlt01
  have h12 := @Ideal.height_add_one_le_of_lt_of_isPrime _ _ _ _ hQ1_prime hQ2_prime hlt12
  calc (2 : ℕ∞) = 0 + 1 + 1 := rfl
    _ ≤ (Ideal.map f ⊥).height + 1 + 1 := by gcongr; exact zero_le
    _ ≤ (Ideal.map f P1).height + 1 := by gcongr
    _ ≤ (Ideal.map f P2).height := h12

end MO309858

theorem OMA.solution : type_of% @OMA.S_mo_309858.main := by
  intro h
  have hineq :=
    h MO309858.R MO309858.not_isNoetherianRing_R
      (Submonoid.powers (MvPolynomial.X 0 : MO309858.R))
      (Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1,
                    MvPolynomial.X 0 * MvPolynomial.X 2} : Set MO309858.R))
  have h1 := MO309858.height_I_le_one
  have h2 := MO309858.two_le_height_Ie
  have hcontra : (2 : ℕ∞) ≤ 1 := le_trans h2 (le_trans hineq h1)
  norm_num at hcontra
