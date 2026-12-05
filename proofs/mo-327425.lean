import OMAStatements.S_mo_327425
import Mathlib

namespace OMA.S_mo_327425

private lemma totalDegree_mul_eq {F : Type*} [Field F] (g h : MvPolynomial (Fin 2) F)
    (hg : g ≠ 0) (hh : h ≠ 0) :
    (g * h).totalDegree = g.totalDegree + h.totalDegree := by
  apply le_antisymm (MvPolynomial.totalDegree_mul g h)
  have hex_max : ∀ (p : MvPolynomial (Fin 2) F), p ≠ 0 →
      ∃ m ∈ p.support, m 0 + m 1 = p.totalDegree ∧
        ∀ a ∈ p.support, a 0 + a 1 = p.totalDegree → a 0 ≤ m 0 := by
    intro p hp
    have hsupp_ne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
    have hdeg_ex : ∃ m ∈ p.support, m 0 + m 1 = p.totalDegree := by
      obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image p.support
        (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hsupp_ne
      refine ⟨m, hm, ?_⟩
      have hsum : (m.sum fun _ e => e) = m 0 + m 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      rw [← hsum]
      apply le_antisymm (MvPolynomial.le_totalDegree hm)
      rw [MvPolynomial.totalDegree]
      exact Finset.sup_le fun b hb => hmax b hb
    let S := p.support.filter fun s => s 0 + s 1 = p.totalDegree
    have hS_ne : S.Nonempty := by
      obtain ⟨m, hm, hd⟩ := hdeg_ex
      exact ⟨m, Finset.mem_filter.mpr ⟨hm, hd⟩⟩
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image S (fun s : Fin 2 →₀ ℕ => s 0) hS_ne
    rw [Finset.mem_filter] at hm
    refine ⟨m, hm.1, hm.2, fun a ha had => hmax a (Finset.mem_filter.mpr ⟨ha, had⟩)⟩
  obtain ⟨m, hm, hmd, hmmax⟩ := hex_max g hg
  obtain ⟨n, hn, hnd, hnmax⟩ := hex_max h hh
  have hle_deg : ∀ (p : MvPolynomial (Fin 2) F) (a : Fin 2 →₀ ℕ),
      a ∈ p.support → a 0 + a 1 ≤ p.totalDegree := fun p a ha => by
    have hsum : (a.sum fun _ e => e) = a 0 + a 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    rw [← hsum]
    exact MvPolynomial.le_totalDegree ha
  have hcoeff : (g * h).coeff (m + n) = g.coeff m * h.coeff n := by
    rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (m, n)]
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases hx1 : x.1 ∈ g.support
      · by_cases hx2 : x.2 ∈ h.support
        · have h1 := hle_deg g x.1 hx1
          have h2 := hle_deg h x.2 hx2
          have hsum0 : x.1 0 + x.2 0 = m 0 + n 0 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hx
            simpa using this
          have hsum1 : x.1 1 + x.2 1 = m 1 + n 1 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hx
            simpa using this
          have hd1 : x.1 0 + x.1 1 = g.totalDegree := by omega
          have hd2 : x.2 0 + x.2 1 = h.totalDegree := by omega
          have ha0 : x.1 0 ≤ m 0 := hmmax x.1 hx1 hd1
          have hb0 : x.2 0 ≤ n 0 := hnmax x.2 hx2 hd2
          have hx10 : x.1 0 = m 0 := by omega
          have hx20 : x.2 0 = n 0 := by omega
          have hx11 : x.1 1 = m 1 := by omega
          have hx21 : x.2 1 = n 1 := by omega
          have heq1 : x.1 = m := by
            ext i; fin_cases i
            · exact hx10
            · exact hx11
          have heq2 : x.2 = n := by
            ext i; fin_cases i
            · exact hx20
            · exact hx21
          exact absurd (Prod.ext heq1 heq2) hne
        · have h0 : h.coeff x.2 = 0 := MvPolynomial.notMem_support_iff.mp hx2
          rw [h0, mul_zero]
      · have h0 : g.coeff x.1 = 0 := MvPolynomial.notMem_support_iff.mp hx1
        rw [h0, zero_mul]
    · intro hmem
      exact absurd ((Finset.HasAntidiagonal.mem_antidiagonal (n := m + n) (a := (m, n))).mpr rfl) hmem
  have hmem : m + n ∈ (g * h).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) (MvPolynomial.mem_support_iff.mp hn)
  have hsum : ((m + n).sum fun _ e => e) = g.totalDegree + h.totalDegree := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
  rw [← hsum]
  exact MvPolynomial.le_totalDegree hmem

private lemma isUnit_iff_totalDegree_zero {F : Type*} [Field F] (g : MvPolynomial (Fin 2) F) :
    IsUnit g ↔ g ≠ 0 ∧ g.totalDegree = 0 := by
  constructor
  · intro hg
    obtain ⟨u, rfl⟩ := hg
    have hu0 : (u : MvPolynomial (Fin 2) F) ≠ 0 := u.ne_zero
    have hv0 : (↑u⁻¹ : MvPolynomial (Fin 2) F) ≠ 0 := u⁻¹.ne_zero
    have hmul : ((u : MvPolynomial (Fin 2) F) * (↑u⁻¹ : MvPolynomial (Fin 2) F)).totalDegree =
        (u : MvPolynomial (Fin 2) F).totalDegree + (↑u⁻¹ : MvPolynomial (Fin 2) F).totalDegree :=
      totalDegree_mul_eq _ _ hu0 hv0
    rw [Units.mul_inv, MvPolynomial.totalDegree_one] at hmul
    exact ⟨hu0, by omega⟩
  · rintro ⟨hg0, hdeg⟩
    have hC : g = MvPolynomial.C (g.coeff 0) := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp
      · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
        by_contra hne
        have hmem : m ∈ g.support := MvPolynomial.mem_support_iff.mpr hne
        have hle := MvPolynomial.le_totalDegree hmem
        rw [hdeg, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
        apply hm
        ext i; fin_cases i <;> simp <;> omega
    have hc0 : g.coeff 0 ≠ 0 := by
      intro hc
      rw [hc, map_zero] at hC
      exact hg0 hC
    rw [hC]
    exact (IsUnit.mk0 (g.coeff 0) hc0).map MvPolynomial.C

private lemma totalDegree_map_le' {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : MvPolynomial (Fin 2) R) :
    (MvPolynomial.map φ f).totalDegree ≤ f.totalDegree := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  exact MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset φ f hm)

private abbrev MonIdx (d : ℕ) := {p : Fin (d + 1) × Fin (d + 1) // p.1.val + p.2.val ≤ d}

private noncomputable def monOf {d : ℕ} (p : MonIdx d) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 p.1.1.val + Finsupp.single 1 p.1.2.val

private lemma monOf_apply_zero {d : ℕ} (p : MonIdx d) : monOf p 0 = p.1.1.val := by
  simp [monOf]

private lemma monOf_apply_one {d : ℕ} (p : MonIdx d) : monOf p 1 = p.1.2.val := by
  simp [monOf]

private lemma monOf_injective (d : ℕ) : Function.Injective (@monOf d) := by
  intro p q h
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simpa [monOf] using this
  · apply Fin.ext
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simpa [monOf] using this

private lemma exists_monOf {d : ℕ} {m : Fin 2 →₀ ℕ} (hm : m 0 + m 1 ≤ d) :
    ∃ p : MonIdx d, monOf p = m := by
  refine ⟨⟨(⟨m 0, by omega⟩, ⟨m 1, by omega⟩), by simpa using hm⟩, ?_⟩
  ext i; fin_cases i <;> simp [monOf]

private lemma eq_sum_monOf {F : Type*} [CommSemiring F] {d : ℕ}
    (g : MvPolynomial (Fin 2) F) (hg : g.totalDegree ≤ d) :
    g = ∑ p : MonIdx d, MvPolynomial.monomial (monOf p) (g.coeff (monOf p)) := by
  ext m
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hm : m 0 + m 1 ≤ d
  · obtain ⟨p0, hp0⟩ := exists_monOf hm
    rw [Finset.sum_eq_single p0]
    · rw [if_pos hp0, hp0]
    · intro p _ hp
      rw [if_neg]
      intro h
      exact hp (monOf_injective d (h.trans hp0.symm))
    · intro hmem; exact absurd (Finset.mem_univ p0) hmem
  · rw [Finset.sum_eq_zero]
    · by_contra hne
      have hmem : m ∈ g.support := MvPolynomial.mem_support_iff.mpr hne
      have hle := MvPolynomial.le_totalDegree hmem
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
      omega
    · intro p _
      rw [if_neg]
      intro h
      have h0 : m 0 = p.1.1.val := by rw [← h, monOf_apply_zero]
      have h1 : m 1 = p.1.2.val := by rw [← h, monOf_apply_one]
      have := p.2
      omega

private lemma nullstellensatz_int {V : Type*} [Fintype V] (S : Finset (MvPolynomial V ℤ))
    (hno : ∀ x : V → AlgebraicClosure ℚ,
      ∃ P ∈ S, MvPolynomial.aeval x (MvPolynomial.map (Int.castRingHom ℚ) P) ≠ 0) :
    ∃ M : ℕ, 0 < M ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p ∣ M) →
      ∀ x : V → AlgebraicClosure (ZMod p),
        ∃ P ∈ S, MvPolynomial.eval₂Hom (Int.castRingHom (AlgebraicClosure (ZMod p))) x P ≠ 0 := by
  classical
  let Sq : Finset (MvPolynomial V ℚ) := S.image (MvPolynomial.map (Int.castRingHom ℚ))
  let J : Ideal (MvPolynomial V ℚ) := Ideal.span (Sq : Set (MvPolynomial V ℚ))
  have hzero : MvPolynomial.zeroLocus (AlgebraicClosure ℚ) J = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨P, hPS, hPne⟩ := hno x
    have hmem : MvPolynomial.map (Int.castRingHom ℚ) P ∈ J :=
      Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hPS))
    exact hPne (hx _ hmem)
  have hrad : J.radical = ⊤ := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure ℚ) J, hzero]
    exact MvPolynomial.vanishingIdeal_empty
  have h1mem : (1 : MvPolynomial V ℚ) ∈ J := by
    have h1r : (1 : MvPolynomial V ℚ) ∈ J.radical := by rw [hrad]; trivial
    obtain ⟨k, hk⟩ := h1r
    simpa using hk
  rw [show J = Submodule.span (MvPolynomial V ℚ) (Sq : Set (MvPolynomial V ℚ)) from rfl,
    Submodule.mem_span_finset] at h1mem
  obtain ⟨c, _, hc⟩ := h1mem
  have hex_lin : ∃ d : MvPolynomial V ℤ → MvPolynomial V ℚ,
      ∑ P ∈ S, d P * MvPolynomial.map (Int.castRingHom ℚ) P = 1 := by
    have hcomb : ∃ d : MvPolynomial V ℤ → MvPolynomial V ℚ,
        ∑ P ∈ S, d P * MvPolynomial.map (Int.castRingHom ℚ) P =
          ∑ Q ∈ Sq, c Q • Q := by
      let f := MvPolynomial.map (Int.castRingHom ℚ) (σ := V)
      have hchoose : ∀ Q ∈ Sq, ∃ P ∈ S, f P = Q := fun Q hQ => Finset.mem_image.mp hQ
      let pick : MvPolynomial V ℚ → MvPolynomial V ℤ := fun Q =>
        if hQ : Q ∈ Sq then (hchoose Q hQ).choose else 0
      refine ⟨fun P => ∑ Q ∈ Sq, if pick Q = P then c Q else 0, ?_⟩
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Q hQ => ?_
      have hpick_mem : pick Q ∈ S := by
        dsimp only [pick]
        rw [dif_pos hQ]
        exact (hchoose Q hQ).choose_spec.1
      have hpick_eq : f (pick Q) = Q := by
        dsimp only [pick]
        rw [dif_pos hQ]
        exact (hchoose Q hQ).choose_spec.2
      rw [Finset.sum_eq_single (pick Q)]
      · rw [if_pos rfl, smul_eq_mul]
        exact congrArg (c Q * ·) hpick_eq
      · intro P _ hne
        rw [if_neg (Ne.symm hne), zero_mul]
      · intro hnm; exact absurd hpick_mem hnm
    obtain ⟨d, hd⟩ := hcomb
    exact ⟨d, hd.trans hc⟩
  obtain ⟨d, hd⟩ := hex_lin
  let denPoly : MvPolynomial V ℚ → ℕ := fun q => ∏ m ∈ q.support, (q.coeff m).den
  have hden_pos : ∀ q, 0 < denPoly q := fun q =>
    Finset.prod_pos fun m _ => (q.coeff m).pos
  let M : ℕ := ∏ P ∈ S, denPoly (d P)
  have hM_pos : 0 < M := Finset.prod_pos fun P _ => hden_pos (d P)
  have hclear : ∀ P ∈ S, ∃ C : MvPolynomial V ℤ,
      MvPolynomial.map (Int.castRingHom ℚ) C = MvPolynomial.C (M : ℚ) * d P := by
    intro P hPS
    have hdvdM : denPoly (d P) ∣ M := Finset.dvd_prod_of_mem (fun Q => denPoly (d Q)) hPS
    let coeffInt : (V →₀ ℕ) → ℤ := fun m =>
      if hm : m ∈ (d P).support then
        ((d P).coeff m).num * ((M / ((d P).coeff m).den : ℕ) : ℤ)
      else 0
    refine ⟨∑ m ∈ (d P).support, MvPolynomial.monomial m (coeffInt m), ?_⟩
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ (d P).support
    · rw [Finset.sum_eq_single m]
      · rw [if_pos rfl]
        simp only [coeffInt, dif_pos hm, Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
        have hmdvd : ((d P).coeff m).den ∣ M :=
          dvd_trans (Finset.dvd_prod_of_mem (fun k => ((d P).coeff k).den) hm) hdvdM
        have hmul_div : (M : ℚ) = ((M / ((d P).coeff m).den : ℕ) : ℚ) * (((d P).coeff m).den : ℚ) := by
          exact_mod_cast (Nat.div_mul_cancel hmdvd).symm
        rw [hmul_div, mul_assoc, mul_comm (((d P).coeff m).den : ℚ), Rat.mul_den_eq_num]
        ring
      · intro k _ hk; rw [if_neg hk]
      · intro hnm; exact absurd hm hnm
    · rw [Finset.sum_eq_zero (fun k hk => if_neg (fun h : k = m => hm (h ▸ hk))), map_zero]
      rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]
  choose C hC using hclear
  have hint_eq : ∑ P ∈ S, (if hP : P ∈ S then C P hP else 0) * P = MvPolynomial.C (M : ℤ) := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_sum, MvPolynomial.map_C]
    simp only [Int.coe_castRingHom, Int.cast_natCast]
    have hterm : ∀ P ∈ S,
        MvPolynomial.map (Int.castRingHom ℚ) ((if hP : P ∈ S then C P hP else 0) * P) =
          MvPolynomial.C (M : ℚ) * (d P * MvPolynomial.map (Int.castRingHom ℚ) P) := fun P hPS => by
      rw [dif_pos hPS, map_mul, hC P hPS, mul_assoc]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hd, mul_one]
  refine ⟨M, hM_pos, fun p hp hndvd x => ?_⟩
  by_contra hall
  push Not at hall
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom (AlgebraicClosure (ZMod p))) x
  have hev := congrArg ev hint_eq
  rw [map_sum, MvPolynomial.eval₂Hom_C] at hev
  have hzero_sum : ∑ P ∈ S, ev ((if hP : P ∈ S then C P hP else 0) * P) = 0 := by
    refine Finset.sum_eq_zero fun P hPS => ?_
    rw [map_mul, hall P hPS, mul_zero]
  rw [hzero_sum] at hev
  simp only [Int.coe_castRingHom, Int.cast_natCast] at hev
  have hchar : CharP (AlgebraicClosure (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective p
  have hdvd : p ∣ M := (CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p M).mp hev.symm
  exact hndvd hdvd

private lemma w_main :
    ∀ f : MvPolynomial (Fin 2) ℤ,
      0 < f.totalDegree →
      Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) f) →
      {p : ℕ | ∃ hp : Fact p.Prime, ¬ @IsGeomIrreducibleMod f p hp}.Finite := by
  intro f hdeg hf_irr
  classical
  have hf0 : f ≠ 0 := by
    intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hdeg; omega
  set d := f.totalDegree
  have hex_lead : ∃ m0 ∈ f.support, 0 < m0 0 + m0 1 := by
    obtain ⟨m0, hm0, hmax⟩ := Finset.exists_max_image f.support
      (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) (MvPolynomial.support_nonempty.mpr hf0)
    refine ⟨m0, hm0, ?_⟩
    have hsum : (m0.sum fun _ e => e) = m0 0 + m0 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    have hge : f.totalDegree ≤ m0.sum fun _ e => e := by
      rw [MvPolynomial.totalDegree]
      exact Finset.sup_le fun b hb => hmax b hb
    omega
  obtain ⟨m0, hm0, hm0_pos⟩ := hex_lead
  have hc0_pos : 0 < (f.coeff m0).natAbs :=
    Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp hm0)
  let V := MonIdx d ⊕ MonIdx d ⊕ Fin 2
  let prodPoly : MonIdx (2 * d) → MvPolynomial V ℤ := fun r =>
    (∑ p : MonIdx d, ∑ q : MonIdx d,
      if monOf p + monOf q = monOf r then
        MvPolynomial.X (Sum.inl p) * MvPolynomial.X (Sum.inr (Sum.inl q))
      else 0) - MvPolynomial.C (f.coeff (monOf r))
  let sysOf : MonIdx d → MonIdx d → Finset (MvPolynomial V ℤ) := fun α β =>
    insert (MvPolynomial.X (Sum.inr (Sum.inr (0 : Fin 2))) * MvPolynomial.X (Sum.inl α) - 1)
      (insert (MvPolynomial.X (Sum.inr (Sum.inr (1 : Fin 2))) * MvPolynomial.X (Sum.inr (Sum.inl β)) - 1)
        (Finset.univ.image prodPoly))
  let posPairs : Finset (MonIdx d × MonIdx d) :=
    Finset.univ.filter fun ab => 0 < ab.1.1.1.val + ab.1.1.2.val ∧ 0 < ab.2.1.1.val + ab.2.1.2.val
  have hsys_unsat : ∀ ab ∈ posPairs,
      ∃ M : ℕ, 0 < M ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p ∣ M) →
        ∀ x : V → AlgebraicClosure (ZMod p),
          ∃ P ∈ sysOf ab.1 ab.2,
            MvPolynomial.eval₂Hom (Int.castRingHom (AlgebraicClosure (ZMod p))) x P ≠ 0 := by
    intro ab hab
    have hab_pos := (Finset.mem_filter.mp hab).2
    refine nullstellensatz_int (sysOf ab.1 ab.2) ?_
    intro x
    by_contra hall
    push Not at hall
    let evQ := MvPolynomial.eval₂Hom (Int.castRingHom (AlgebraicClosure ℚ)) x
    have hev : ∀ P ∈ sysOf ab.1 ab.2, evQ P = 0 := fun P hP => by
      have h1 := hall P hP
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at h1
      have hcomp : (algebraMap ℚ (AlgebraicClosure ℚ)).comp (Int.castRingHom ℚ) =
          Int.castRingHom (AlgebraicClosure ℚ) := RingHom.ext_int _ _
      rw [hcomp] at h1
      exact h1
    let g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ) :=
      ∑ p : MonIdx d, MvPolynomial.monomial (monOf p) (x (Sum.inl p))
    let h : MvPolynomial (Fin 2) (AlgebraicClosure ℚ) :=
      ∑ q : MonIdx d, MvPolynomial.monomial (monOf q) (x (Sum.inr (Sum.inl q)))
    have hg_coeff : ∀ p : MonIdx d, g.coeff (monOf p) = x (Sum.inl p) := fun p => by
      dsimp only [g]
      rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single p]
      · rw [if_pos rfl]
      · intro p' _ hp'; rw [if_neg (fun heq => hp' (monOf_injective d heq))]
      · intro hnm; exact absurd (Finset.mem_univ p) hnm
    have hh_coeff : ∀ q : MonIdx d, h.coeff (monOf q) = x (Sum.inr (Sum.inl q)) := fun q => by
      dsimp only [h]
      rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single q]
      · rw [if_pos rfl]
      · intro q' _ hq'; rw [if_neg (fun heq => hq' (monOf_injective d heq))]
      · intro hnm; exact absurd (Finset.mem_univ q) hnm
    have hg_deg : g.totalDegree ≤ d := by
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun p _ => ?_)
      refine le_trans (MvPolynomial.totalDegree_monomial_le _ _) ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, monOf_apply_zero,
        monOf_apply_one]
      exact p.2
    have hh_deg : h.totalDegree ≤ d := by
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun q _ => ?_)
      refine le_trans (MvPolynomial.totalDegree_monomial_le _ _) ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, monOf_apply_zero,
        monOf_apply_one]
      exact q.2
    have hmul_eq : g * h = MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) f := by
      ext m
      by_cases hm : m 0 + m 1 ≤ 2 * d
      · obtain ⟨r, rfl⟩ := exists_monOf hm
        have hPr := hev (prodPoly r) (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ r))))
        dsimp only [prodPoly] at hPr
        rw [map_sub, map_sum, MvPolynomial.eval₂Hom_C] at hPr
        have hgh : (g * h).coeff (monOf r) =
            ∑ p : MonIdx d, ∑ q : MonIdx d,
              if monOf p + monOf q = monOf r then x (Sum.inl p) * x (Sum.inr (Sum.inl q))
              else 0 := by
          dsimp only [g, h]
          rw [Finset.sum_mul, MvPolynomial.coeff_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, MvPolynomial.coeff_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial]
        have hev_sum : (∑ p : MonIdx d, evQ (∑ q : MonIdx d,
              if monOf p + monOf q = monOf r then
                MvPolynomial.X (Sum.inl p) * MvPolynomial.X (Sum.inr (Sum.inl q))
              else 0)) =
            ∑ p : MonIdx d, ∑ q : MonIdx d,
              if monOf p + monOf q = monOf r then x (Sum.inl p) * x (Sum.inr (Sum.inl q))
              else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          split_ifs
          · simp [evQ]
          · simp
        rw [hev_sum] at hPr
        rw [hgh, MvPolynomial.coeff_map]
        exact sub_eq_zero.mp hPr
      · have h1 : (g * h).coeff m = 0 := by
          by_contra hne
          have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
          have := MvPolynomial.totalDegree_mul g h
          omega
        have h2 : (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) f).coeff m = 0 := by
          by_contra hne
          have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
          have := totalDegree_map_le' (Int.castRingHom (AlgebraicClosure ℚ)) f
          omega
        rw [h1, h2]
    have hxα : x (Sum.inl ab.1) ≠ 0 := by
      have hQ1 := hev _ (Finset.mem_insert_self _ _)
      rw [map_sub, map_mul, map_one, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X'] at hQ1
      intro h0; rw [h0, mul_zero, zero_sub, neg_eq_zero] at hQ1; exact one_ne_zero hQ1
    have hxβ : x (Sum.inr (Sum.inl ab.2)) ≠ 0 := by
      have hQ2 := hev _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      rw [map_sub, map_mul, map_one, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X'] at hQ2
      intro h0; rw [h0, mul_zero, zero_sub, neg_eq_zero] at hQ2; exact one_ne_zero hQ2
    have hg_nu : ¬ IsUnit g := by
      rw [isUnit_iff_totalDegree_zero]
      rintro ⟨_, hdeg0⟩
      have hmem : monOf ab.1 ∈ g.support := by
        rw [MvPolynomial.mem_support_iff, hg_coeff]; exact hxα
      have hle := MvPolynomial.le_totalDegree hmem
      rw [hdeg0, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two,
        monOf_apply_zero, monOf_apply_one] at hle
      omega
    have hh_nu : ¬ IsUnit h := by
      rw [isUnit_iff_totalDegree_zero]
      rintro ⟨_, hdeg0⟩
      have hmem : monOf ab.2 ∈ h.support := by
        rw [MvPolynomial.mem_support_iff, hh_coeff]; exact hxβ
      have hle := MvPolynomial.le_totalDegree hmem
      rw [hdeg0, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two,
        monOf_apply_zero, monOf_apply_one] at hle
      omega
    rcases hf_irr.isUnit_or_isUnit hmul_eq.symm with hgu | hhu
    · exact hg_nu hgu
    · exact hh_nu hhu
  choose M_ab hM_pos hM_spec using hsys_unsat
  let M_all : ℕ := (f.coeff m0).natAbs *
    ∏ ab ∈ posPairs, if hab : ab ∈ posPairs then M_ab ab hab else 1
  have hMall_pos : 0 < M_all := by
    refine mul_pos hc0_pos (Finset.prod_pos fun ab hab => ?_)
    rw [dif_pos hab]
    exact hM_pos ab hab
  have hsub : {p : ℕ | ∃ hp : Fact p.Prime, ¬ @IsGeomIrreducibleMod f p hp} ⊆
      (M_all.divisors : Set ℕ) := by
    intro p ⟨hp, hnotirr⟩
    rw [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, ne_of_gt hMall_pos⟩
    by_contra hndvd
    have hndvd0 : ¬ (p ∣ (f.coeff m0).natAbs) := fun h => hndvd (dvd_mul_of_dvd_left h _)
    have hndvd_ab : ∀ ab (hab : ab ∈ posPairs), ¬ (p ∣ M_ab ab hab) := fun ab hab h => by
      have hd1 : M_ab ab hab ∣ ∏ x ∈ posPairs, if hx : x ∈ posPairs then M_ab x hx else 1 := by
        have h1 := Finset.dvd_prod_of_mem
          (fun x => if hx : x ∈ posPairs then M_ab x hx else 1) hab
        rwa [dif_pos hab] at h1
      exact hndvd (dvd_mul_of_dvd_right (dvd_trans h hd1) _)
    apply hnotirr
    unfold IsGeomIrreducibleMod
    set fp := MvPolynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) f
    have hchar : CharP (AlgebraicClosure (ZMod p)) p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective p
    have hm0_ne : fp.coeff m0 ≠ 0 := by
      dsimp only [fp]
      rw [MvPolynomial.coeff_map, Int.coe_castRingHom]
      intro h0
      have hdvd : (p : ℤ) ∣ f.coeff m0 :=
        (CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod p)) p (f.coeff m0)).mp h0
      exact hndvd0 (Int.natCast_dvd.mp hdvd)
    have hfp_deg_pos : 0 < fp.totalDegree := by
      have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hm0_ne)
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
      omega
    have hfp_nu : ¬ IsUnit fp := by
      rw [isUnit_iff_totalDegree_zero]
      rintro ⟨_, h0⟩; omega
    refine ⟨hfp_nu, fun g h hfac => ?_⟩
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hg_nu, hh_nu⟩
    have hfp0 : fp ≠ 0 := by
      intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hfp_deg_pos; omega
    have hg0 : g ≠ 0 := fun h0 => hfp0 (by rw [hfac, h0, zero_mul])
    have hh0 : h ≠ 0 := fun h0 => hfp0 (by rw [hfac, h0, mul_zero])
    have hdeg_add : fp.totalDegree = g.totalDegree + h.totalDegree := by
      rw [hfac]; exact totalDegree_mul_eq g h hg0 hh0
    have hfp_le : fp.totalDegree ≤ d :=
      totalDegree_map_le' (Int.castRingHom (AlgebraicClosure (ZMod p))) f
    have hg_deg_le : g.totalDegree ≤ d := by omega
    have hh_deg_le : h.totalDegree ≤ d := by omega
    have hg_deg_pos : 0 < g.totalDegree := by
      by_contra h0; exact hg_nu ((isUnit_iff_totalDegree_zero g).mpr ⟨hg0, by omega⟩)
    have hh_deg_pos : 0 < h.totalDegree := by
      by_contra h0; exact hh_nu ((isUnit_iff_totalDegree_zero h).mpr ⟨hh0, by omega⟩)
    have hex_pos_coeff : ∀ (q : MvPolynomial (Fin 2) (AlgebraicClosure (ZMod p))),
        q ≠ 0 → 0 < q.totalDegree → q.totalDegree ≤ d →
        ∃ idx : MonIdx d, 0 < idx.1.1.val + idx.1.2.val ∧ q.coeff (monOf idx) ≠ 0 := by
      intro q hq0 hqpos hqle
      obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image q.support
        (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) (MvPolynomial.support_nonempty.mpr hq0)
      have hsum : (m.sum fun _ e => e) = m 0 + m 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      have hge : q.totalDegree ≤ m.sum fun _ e => e := by
        rw [MvPolynomial.totalDegree]; exact Finset.sup_le fun b hb => hmax b hb
      have hle : m.sum (fun _ e => e) ≤ q.totalDegree := MvPolynomial.le_totalDegree hm
      obtain ⟨idx, hidx⟩ := exists_monOf (d := d) (m := m) (by omega)
      have hpos : 0 < idx.1.1.val + idx.1.2.val := by
        have h0 : monOf idx 0 = m 0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hidx
        have h1 : monOf idx 1 = m 1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hidx
        rw [monOf_apply_zero] at h0; rw [monOf_apply_one] at h1
        omega
      refine ⟨idx, hpos, ?_⟩
      rw [hidx]
      exact MvPolynomial.mem_support_iff.mp hm
    obtain ⟨α, hα_pos, hα⟩ := hex_pos_coeff g hg0 hg_deg_pos hg_deg_le
    obtain ⟨β, hβ_pos, hβ⟩ := hex_pos_coeff h hh0 hh_deg_pos hh_deg_le
    have hab_mem : (α, β) ∈ posPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα_pos, hβ_pos⟩
    let x : V → AlgebraicClosure (ZMod p) := fun v =>
      match v with
      | Sum.inl idx => g.coeff (monOf idx)
      | Sum.inr (Sum.inl idx) => h.coeff (monOf idx)
      | Sum.inr (Sum.inr i) => if i = 0 then (g.coeff (monOf α))⁻¹ else (h.coeff (monOf β))⁻¹
    obtain ⟨P, hPS, hPne⟩ := hM_spec (α, β) hab_mem p (hndvd_ab (α, β) hab_mem) x
    apply hPne
    let evp := MvPolynomial.eval₂Hom (Int.castRingHom (AlgebraicClosure (ZMod p))) x
    change evp P = 0
    rcases Finset.mem_insert.mp hPS with rfl | hPS
    · rw [map_sub, map_mul, map_one, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      simp only [x, ↓reduceIte]
      rw [inv_mul_cancel₀ hα, sub_self]
    · rcases Finset.mem_insert.mp hPS with rfl | hPS
      · rw [map_sub, map_mul, map_one, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
        simp only [x]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        rw [if_neg h10, inv_mul_cancel₀ hβ, sub_self]
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hPS
        dsimp only [prodPoly]
        rw [map_sub, map_sum, MvPolynomial.eval₂Hom_C]
        have hsum_ev : (∑ p' : MonIdx d, evp (∑ q' : MonIdx d,
              if monOf p' + monOf q' = monOf r then
                MvPolynomial.X (Sum.inl p') * MvPolynomial.X (Sum.inr (Sum.inl q'))
              else 0)) =
            ∑ p' : MonIdx d, ∑ q' : MonIdx d,
              if monOf p' + monOf q' = monOf r then
                g.coeff (monOf p') * h.coeff (monOf q')
              else 0 := by
          refine Finset.sum_congr rfl fun p' _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun q' _ => ?_
          split_ifs
          · simp [evp, x]
          · simp
        rw [hsum_ev]
        have hg_exp := eq_sum_monOf g hg_deg_le
        have hh_exp := eq_sum_monOf h hh_deg_le
        have hcoeff_gh : (g * h).coeff (monOf r) =
            ∑ p' : MonIdx d, ∑ q' : MonIdx d,
              if monOf p' + monOf q' = monOf r then
                g.coeff (monOf p') * h.coeff (monOf q')
              else 0 := by
          conv_lhs => rw [hg_exp, hh_exp]
          rw [Finset.sum_mul, MvPolynomial.coeff_sum]
          refine Finset.sum_congr rfl fun p' _ => ?_
          rw [Finset.mul_sum, MvPolynomial.coeff_sum]
          refine Finset.sum_congr rfl fun q' _ => ?_
          rw [MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial]
        rw [← hcoeff_gh, ← hfac]
        simp [fp, MvPolynomial.coeff_map]
  exact M_all.divisors.finite_toSet.subset hsub

end OMA.S_mo_327425

theorem OMA.solution : type_of% @OMA.S_mo_327425.main := OMA.S_mo_327425.w_main
