import OMAStatements.S_mo_251464

namespace Mo251464Proof

open MvPolynomial Ideal

private lemma isPrime_span_X_image {σ : Type*} (s : Set σ) :
    (Ideal.span (MvPolynomial.X '' s : Set (MvPolynomial σ ℚ))).IsPrime := by
  let p : σ → Prop := (· ∉ s)
  let φ : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial {i // p i} ℚ :=
    MvPolynomial.killCompl Subtype.val_injective
  have hker : Ideal.span (MvPolynomial.X '' s : Set (MvPolynomial σ ℚ)) = RingHom.ker φ.toRingHom := by
    ext x
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.mem_ideal_span_X_image]
    constructor
    · intro hx
      ext u
      rw [MvPolynomial.coeff_killCompl, MvPolynomial.coeff_zero]
      by_contra hne
      have hm : Finsupp.mapDomain Subtype.val u ∈ x.support := MvPolynomial.mem_support_iff.mpr hne
      rcases hx _ hm with ⟨i, his, hmi⟩
      have hi_mem : i ∉ Set.range (Subtype.val : {j // p j} → σ) := by
        rintro ⟨⟨j, hj⟩, rfl⟩
        exact hj his
      rw [Finsupp.mapDomain_of_notMem_range _ _ hi_mem] at hmi
      exact hmi rfl
    · intro hx m hm
      by_contra hall
      push Not at hall
      let u : {i // p i} →₀ ℕ := m.subtypeDomain p
      have hmap : Finsupp.mapDomain Subtype.val u = m := by
        ext i
        by_cases hi : p i
        · exact (Finsupp.mapDomain_apply Subtype.val_injective u ⟨i, hi⟩).trans rfl
        · have his : i ∈ s := by simpa [p] using hi
          have hi_rng : i ∉ Set.range (Subtype.val : {j // p j} → σ) := by
            rintro ⟨⟨j, hj⟩, rfl⟩
            exact hj his
          rw [Finsupp.mapDomain_of_notMem_range _ _ hi_rng, hall i his]
      have hc : MvPolynomial.coeff u (φ x) = MvPolynomial.coeff m x := by
        rw [MvPolynomial.coeff_killCompl, hmap]
      rw [hx, MvPolynomial.coeff_zero] at hc
      exact (MvPolynomial.mem_support_iff.mp hm) hc.symm
  rw [hker]
  exact RingHom.ker_isPrime _

private lemma height_le_one_of_le_eval_zero (J : Ideal (MvPolynomial (Fin 3) ℚ))
    (g : MvPolynomial (Fin 3) ℚ) (v : Fin 3 → ℚ) (hJg : J ≤ Ideal.span {g})
    (hv : MvPolynomial.eval v g = 0) : J.height ≤ 1 := by
  have hnu : ¬ IsUnit g := by
    rintro ⟨u, hu⟩
    have h01 : MvPolynomial.eval v ((u : MvPolynomial (Fin 3) ℚ) * (u⁻¹ : (MvPolynomial (Fin 3) ℚ)ˣ)) =
        MvPolynomial.eval v (1 : MvPolynomial (Fin 3) ℚ) := by
      rw [Units.mul_inv]
    rw [map_mul, hu, hv, zero_mul, map_one] at h01
    norm_num at h01
  have hne : Ideal.span ({g} : Set (MvPolynomial (Fin 3) ℚ)) ≠ ⊤ := by
    rwa [ne_eq, Ideal.span_singleton_eq_top]
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hne
  have hP1 : P.height ≤ 1 := by
    have hle := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (p := P) (s := {g}) (by simpa using hP)
    simpa using hle
  have hspan1 : (Ideal.span ({g} : Set (MvPolynomial (Fin 3) ℚ))).height ≤ 1 := by
    rw [Ideal.height_eq_inf_minimalPrimes]
    exact (iInf₂_le P hP).trans hP1
  exact (Ideal.height_mono hJg).trans hspan1

theorem disproof : ¬ (∀ (k : Type) [Field k] (m n : ℕ) (f : Fin n → MvPolynomial (Fin m) k),
    0 < n → (Ideal.span (Set.range f)).height = (n : ℕ∞) →
    ∃ l : Fin n, (Ideal.span (f '' {i | i ≠ l})).height = ((n - 1 : ℕ) : ℕ∞)) := by
  intro hmain
  let Y : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
  let Z : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1
  let W : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
  let a : MvPolynomial (Fin 3) ℚ := 1 + W
  let b : MvPolynomial (Fin 3) ℚ := 1 + Z * a
  let c : MvPolynomial (Fin 3) ℚ := 1 + Y * a * b
  let f : Fin 3 → MvPolynomial (Fin 3) ℚ := ![a * b * Y, a * c * Z, b * c * W]
  let I : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span (Set.range f)
  let P0 : Ideal (MvPolynomial (Fin 3) ℚ) := ⊥
  let P1 : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span (MvPolynomial.X '' ({0} : Set (Fin 3)))
  let P2 : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span (MvPolynomial.X '' ({0, 1} : Set (Fin 3)))
  let P3 : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span (MvPolynomial.X '' ({0, 1, 2} : Set (Fin 3)))
  have : P0.IsPrime := Ideal.isPrime_bot
  have : P1.IsPrime := isPrime_span_X_image {0}
  have : P2.IsPrime := isPrime_span_X_image {0, 1}
  have : P3.IsPrime := isPrime_span_X_image {0, 1, 2}
  have h01 : P0 < P1 := by
    refine lt_of_le_of_ne bot_le ?_
    intro heq
    have hX : Y ∈ P0 := heq.symm ▸ Ideal.subset_span ⟨0, rfl, rfl⟩
    exact MvPolynomial.X_ne_zero 0 (Ideal.mem_bot.mp hX)
  have h12 : P1 < P2 := by
    refine lt_of_le_of_ne (Ideal.span_mono (Set.image_mono (by simp))) ?_
    intro heq
    have hZ : Z ∈ P1 := heq.symm ▸ Ideal.subset_span ⟨1, by simp, rfl⟩
    have heval0 : P1 ≤ RingHom.ker (MvPolynomial.eval ![0, 1, 0]) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      simp only [Set.mem_singleton_iff] at hi
      subst hi
      simp [RingHom.mem_ker]
    have hv := RingHom.mem_ker.mp (heval0 hZ)
    simp [Z] at hv
  have h23 : P2 < P3 := by
    refine lt_of_le_of_ne (Ideal.span_mono (Set.image_mono (by simp))) ?_
    intro heq
    have hW : W ∈ P2 := heq.symm ▸ Ideal.subset_span ⟨2, by simp, rfl⟩
    have heval0 : P2 ≤ RingHom.ker (MvPolynomial.eval ![0, 0, 1]) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with rfl | rfl <;> simp [RingHom.mem_ker]
    have hv := RingHom.mem_ker.mp (heval0 hW)
    simp [W] at hv
  have hP3_ge : (3 : ℕ∞) ≤ P3.height := by
    have h1 : (1 : ℕ∞) ≤ P1.height := (add_le_add (zero_le : (0 : ℕ∞) ≤ P0.height) le_rfl).trans (Ideal.height_add_one_le_of_lt_of_isPrime h01)
    have h2 : (2 : ℕ∞) ≤ P2.height := (add_le_add h1 le_rfl).trans (Ideal.height_add_one_le_of_lt_of_isPrime h12)
    exact (add_le_add h2 le_rfl).trans (Ideal.height_add_one_le_of_lt_of_isPrime h23)
  have hP3_le : P3.height ≤ 3 := by
    have hP3_eq : P3 = Ideal.span (({Y, Z, W} : Finset (MvPolynomial (Fin 3) ℚ)) : Set (MvPolynomial (Fin 3) ℚ)) := by
      apply congrArg Ideal.span
      ext p
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_insert,
        Finset.coe_singleton, Y, Z, W]
      constructor
      · rintro ⟨i, rfl | rfl | rfl, rfl⟩ <;> simp
      · rintro (rfl | rfl | rfl) <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩; exact ⟨2, by simp⟩]
    have hP3_min : P3 ∈ P3.minimalPrimes := by simp [Ideal.minimalPrimes_eq_subsingleton_self]
    have hcard : P3.height ≤ (({Y, Z, W} : Finset (MvPolynomial (Fin 3) ℚ)).card : ℕ∞) := by
      apply Ideal.height_le_card_of_mem_minimalPrimes_span_finset
      rwa [← hP3_eq]
    refine hcard.trans ?_
    norm_cast
    exact Finset.card_le_three
  have hIP3 : I ≤ P3 := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact P3.mul_mem_left (a * b) (Ideal.subset_span ⟨0, by simp, rfl⟩)
    · exact P3.mul_mem_left (a * c) (Ideal.subset_span ⟨1, by simp, rfl⟩)
    · exact P3.mul_mem_left (b * c) (Ideal.subset_span ⟨2, by simp, rfl⟩)
  have hI_le : I.height ≤ 3 := (Ideal.height_mono hIP3).trans hP3_le
  have hI_ge : (3 : ℕ∞) ≤ I.height := by
    rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun P hP => ?_
    have hP_prime : P.IsPrime := hP.isPrime
    have hIP : I ≤ P := hP.le
    have hf0 : a * b * Y ∈ P := hIP (Ideal.subset_span ⟨0, rfl⟩)
    have hf1 : a * c * Z ∈ P := hIP (Ideal.subset_span ⟨1, rfl⟩)
    have hf2 : b * c * W ∈ P := hIP (Ideal.subset_span ⟨2, rfl⟩)
    have ha_nmem : a ∉ P := by
      intro ha
      have hb_nmem : b ∉ P := by
        intro hb
        have h1 : (1 : MvPolynomial (Fin 3) ℚ) ∈ P := by
          have : (1 : MvPolynomial (Fin 3) ℚ) = b - Z * a := by simp [b]
          rw [this]
          exact P.sub_mem hb (P.mul_mem_left Z ha)
        exact hP_prime.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
      have hc_nmem : c ∉ P := by
        intro hc
        have h1 : (1 : MvPolynomial (Fin 3) ℚ) ∈ P := by
          have : (1 : MvPolynomial (Fin 3) ℚ) = c - Y * a * b := by simp [c]
          rw [this]
          exact P.sub_mem hc (P.mul_mem_right b (P.mul_mem_left Y ha))
        exact hP_prime.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
      rcases hP_prime.mem_or_mem hf2 with hbc | hW
      · rcases hP_prime.mem_or_mem hbc with hb | hc
        · exact hb_nmem hb
        · exact hc_nmem hc
      · have h1 : (1 : MvPolynomial (Fin 3) ℚ) ∈ P := by
          have : (1 : MvPolynomial (Fin 3) ℚ) = a - W := by simp [a]
          rw [this]
          exact P.sub_mem ha hW
        exact hP_prime.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
    have hb_nmem : b ∉ P := by
      intro hb
      have hc_nmem : c ∉ P := by
        intro hc
        have h1 : (1 : MvPolynomial (Fin 3) ℚ) ∈ P := by
          have : (1 : MvPolynomial (Fin 3) ℚ) = c - (Y * a) * b := by simp [c, mul_assoc]
          rw [this]
          exact P.sub_mem hc (P.mul_mem_left (Y * a) hb)
        exact hP_prime.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
      have hZ_nmem : Z ∉ P := by
        intro hZ
        have h1 : (1 : MvPolynomial (Fin 3) ℚ) ∈ P := by
          have : (1 : MvPolynomial (Fin 3) ℚ) = b - Z * a := by simp [b]
          rw [this]
          exact P.sub_mem hb (P.mul_mem_right a hZ)
        exact hP_prime.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
      rcases hP_prime.mem_or_mem hf1 with hac | hZ
      · rcases hP_prime.mem_or_mem hac with ha | hc
        · exact ha_nmem ha
        · exact hc_nmem hc
      · exact hZ_nmem hZ
    have hc_nmem : c ∉ P := by
      intro hc
      have hY_nmem : Y ∉ P := by
        intro hY
        have h1 : (1 : MvPolynomial (Fin 3) ℚ) ∈ P := by
          have : (1 : MvPolynomial (Fin 3) ℚ) = c - Y * (a * b) := by simp [c, mul_assoc]
          rw [this]
          exact P.sub_mem hc (P.mul_mem_right (a * b) hY)
        exact hP_prime.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
      rcases hP_prime.mem_or_mem hf0 with hab | hY
      · rcases hP_prime.mem_or_mem hab with ha | hb
        · exact ha_nmem ha
        · exact hb_nmem hb
      · exact hY_nmem hY
    have hY : Y ∈ P := by
      rcases hP_prime.mem_or_mem hf0 with hab | hY
      · rcases hP_prime.mem_or_mem hab with ha | hb
        · exact absurd ha ha_nmem
        · exact absurd hb hb_nmem
      · exact hY
    have hZ : Z ∈ P := by
      rcases hP_prime.mem_or_mem hf1 with hac | hZ
      · rcases hP_prime.mem_or_mem hac with ha | hc
        · exact absurd ha ha_nmem
        · exact absurd hc hc_nmem
      · exact hZ
    have hW : W ∈ P := by
      rcases hP_prime.mem_or_mem hf2 with hbc | hW
      · rcases hP_prime.mem_or_mem hbc with hb | hc
        · exact absurd hb hb_nmem
        · exact absurd hc hc_nmem
      · exact hW
    have hP3P : P3 ≤ P := by
      rw [Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      fin_cases i <;> assumption
    exact hP3_ge.trans (Ideal.height_mono hP3P)
  have hI_height : I.height = (3 : ℕ∞) := le_antisymm hI_le hI_ge
  obtain ⟨l, hl⟩ := hmain ℚ 3 3 f (by decide) hI_height
  have hle1 : (Ideal.span (f '' {i | i ≠ l})).height ≤ 1 := by
    fin_cases l
    · refine height_le_one_of_le_eval_zero _ c ![-1, 0, 0] ?_ ?_
      · rw [Ideal.span_le]
        rintro _ ⟨i, hi, rfl⟩
        fin_cases i
        · exact absurd rfl hi
        · exact Ideal.mem_span_singleton.mpr ⟨a * Z, by simp [f]; ring⟩
        · exact Ideal.mem_span_singleton.mpr ⟨b * W, by simp [f]; ring⟩
      · simp [c, a, b, Y, Z, W]
    · refine height_le_one_of_le_eval_zero _ b ![0, -1, 0] ?_ ?_
      · rw [Ideal.span_le]
        rintro _ ⟨i, hi, rfl⟩
        fin_cases i
        · exact Ideal.mem_span_singleton.mpr ⟨a * Y, by simp [f]; ring⟩
        · exact absurd rfl hi
        · exact Ideal.mem_span_singleton.mpr ⟨c * W, by simp [f]; ring⟩
      · simp [b, a, Z, W]
    · refine height_le_one_of_le_eval_zero _ a ![0, 0, -1] ?_ ?_
      · rw [Ideal.span_le]
        rintro _ ⟨i, hi, rfl⟩
        fin_cases i
        · exact Ideal.mem_span_singleton.mpr ⟨b * Y, by simp [f]; ring⟩
        · exact Ideal.mem_span_singleton.mpr ⟨c * Z, by simp [f]; ring⟩
        · exact absurd rfl hi
      · simp [a, W]
  rw [hl] at hle1
  norm_num at hle1

end Mo251464Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251464.main) :=
  Mo251464Proof.disproof
