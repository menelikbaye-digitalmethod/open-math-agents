import OMAStatements.S_mo_315653

namespace OMA.P_mo_315653

open OMA.S_mo_315653

universe u

section FiniteKrullDim

private lemma exists_minimal_le {α : Type*} [PartialOrder α] {S : Set α} {n : ℕ}
    (hchain : ∀ p : LTSeries α, (∀ i, p i ∈ S) → p.length ≤ n)
    {x : α} (hx : x ∈ S) : ∃ m ∈ S, m ≤ x ∧ ∀ y ∈ S, ¬ y < m := by
  by_contra h
  push Not at h
  let f : ℕ → {z : α // z ∈ S ∧ z ≤ x} :=
    Nat.rec ⟨x, hx, le_rfl⟩ fun _ prev =>
      let hex := h prev.1 prev.2.1 prev.2.2
      ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.le.trans prev.2.2⟩
  have hf_step : ∀ k, (f (k + 1)).1 < (f k).1 := fun k =>
    (h (f k).1 (f k).2.1 (f k).2.2).choose_spec.2
  have hf_anti : StrictAnti (fun k => (f k).1) := strictAnti_nat_of_succ_lt hf_step
  let p : LTSeries α :=
    { length := n + 1
      toFun := fun i => (f (n + 1 - i.1)).1
      step := fun i => hf_anti (by simp; omega) }
  have hp_mem : ∀ i, p i ∈ S := fun i => (f (n + 1 - i.1)).2.1
  have hle := hchain p hp_mem
  simp [p] at hle

private lemma finite_of_bounded_chains_and_finite_antichains {α : Type*} [PartialOrder α] :
    ∀ n : ℕ, ∀ S : Set α,
      (∀ p : LTSeries α, (∀ i, p i ∈ S) → p.length ≤ n) →
      (∀ A ⊆ S, A.Pairwise (fun x y => ¬ x < y) → A.Finite) →
      S.Finite
  | 0, S, hchain, hanti => by
    refine hanti S subset_rfl ?_
    intro x hx y hy _ hlt
    let p : LTSeries α :=
      { length := 1
        toFun := Fin.cases x (fun _ => y)
        step := fun i => by
          fin_cases i
          exact hlt }
    have hp_mem : ∀ i, p i ∈ S := fun i => by
      fin_cases i
      · exact hx
      · exact hy
    have hle := hchain p hp_mem
    simp [p] at hle
  | n + 1, S, hchain, hanti => by
    let M : Set α := {x ∈ S | ∀ y ∈ S, ¬ y < x}
    have hM_sub : M ⊆ S := fun _ hx => hx.1
    have hM_fin : M.Finite := hanti M hM_sub fun x hx y hy _ => hy.2 x hx.1
    have hSM_fin : (S \ M).Finite := by
      refine finite_of_bounded_chains_and_finite_antichains n (S \ M) ?_ ?_
      · intro p hp
        have hp0 : p 0 ∈ S \ M := hp 0
        obtain ⟨m, hmS, hmle, hmmin⟩ := exists_minimal_le hchain hp0.1
        have hmM : m ∈ M := ⟨hmS, hmmin⟩
        have hmlt : m < p 0 := lt_of_le_of_ne hmle (fun heq => hp0.2 (heq ▸ hmM))
        let q : LTSeries α :=
          { length := p.length + 1
            toFun := Fin.cons m p
            step := fun i => by
              refine Fin.cases ?_ (fun j => p.step j) i
              exact hmlt }
        have hq_mem : ∀ i, q i ∈ S := fun i => Fin.cases hmS (fun j => (hp j).1) i
        have hle := hchain q hq_mem
        change p.length + 1 ≤ n + 1 at hle
        omega
      · intro A hA hApw
        exact hanti A (hA.trans Set.sdiff_subset) hApw
    have hS_eq : S = M ∪ (S \ M) := (Set.union_sdiff_cancel hM_sub).symm
    rw [hS_eq]
    exact hM_fin.union hSM_fin

private lemma inf_range_le_prime {R : Type u} [CommRing R] (P : ℕ → PrimeSpectrum R)
    (Q : Ideal R) (hQ : Q.IsPrime) :
    ∀ n : ℕ, (⨅ i ∈ Finset.range (n + 1), (P i).asIdeal) ≤ Q →
      ∃ i < n + 1, (P i).asIdeal ≤ Q
  | 0, h => ⟨0, Nat.zero_lt_one, by simpa using h⟩
  | n + 1, h => by
    have hsplit : (⨅ i ∈ Finset.range (n + 2), (P i).asIdeal) =
        (P (n + 1)).asIdeal ⊓ ⨅ i ∈ Finset.range (n + 1), (P i).asIdeal := by
      refine le_antisymm ?_ ?_
      · refine le_inf (iInf₂_le (n + 1) (Finset.mem_range.mpr (Nat.lt_succ_self _))) ?_
        exact le_iInf₂ fun i hi =>
          iInf₂_le i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
      · refine le_iInf₂ fun i hi => ?_
        rw [Finset.mem_range] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact inf_le_of_right_le (iInf₂_le i (Finset.mem_range.mpr hlt))
        · exact inf_le_left
    rw [hsplit, hQ.inf_le] at h
    rcases h with h1 | h2
    · exact ⟨n + 1, Nat.lt_succ_self _, h1⟩
    · obtain ⟨i, hi, hle⟩ := inf_range_le_prime P Q hQ n h2
      exact ⟨i, Nat.lt_succ_of_lt hi, hle⟩

private lemma finite_antichain_primeSpectrum {R : Type u} [CommRing R]
    (hwf : WellFoundedLT (RadicalIdeals R)) (A : Set (PrimeSpectrum R))
    (hanti : A.Pairwise (fun x y => ¬ x < y)) : A.Finite := by
  by_contra hinf
  have : Infinite A := Set.infinite_coe_iff.mpr hinf
  let emb : ℕ ↪ A := Infinite.natEmbedding A
  let P : ℕ → PrimeSpectrum R := fun n => (emb n).1
  have hP_inj : Function.Injective P := fun i j h => emb.injective (Subtype.ext h)
  have hP_incomp : ∀ i j, i ≠ j → ¬ (P i ≤ P j) := by
    intro i j hij hle
    have hne : P i ≠ P j := fun h => hij (hP_inj h)
    exact hanti (emb i).2 (emb j).2 hne (lt_of_le_of_ne hle hne)
  let J : ℕ → RadicalIdeals R := fun n =>
    ⟨⨅ i ∈ Finset.range (n + 1), (P i).asIdeal,
      Ideal.isRadical_iInf _ fun i => Ideal.isRadical_iInf _ fun _ => (P i).isPrime.isRadical⟩
  have hJ_desc : ∀ n, J (n + 1) < J n := by
    intro n
    have hle : J (n + 1) ≤ J n := by
      change (⨅ i ∈ Finset.range (n + 2), (P i).asIdeal) ≤ ⨅ i ∈ Finset.range (n + 1), (P i).asIdeal
      refine le_iInf₂ fun i hi => iInf₂_le i ?_
      exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hge : (J n).1 ≤ (P (n + 1)).asIdeal := by
      rw [← heq]
      exact iInf₂_le (n + 1) (Finset.mem_range.mpr (Nat.lt_succ_self _))
    obtain ⟨i, hi, hPi⟩ := inf_range_le_prime P (P (n + 1)).asIdeal (P (n + 1)).isPrime n hge
    exact hP_incomp i (n + 1) (Nat.ne_of_lt hi) hPi
  exact (wellFounded_iff_isEmpty_descending_chain.mp hwf.wf).elim ⟨J, hJ_desc⟩

private lemma wellFoundedGT_of_finite_krullDim {R : Type u} [CommRing R]
    (hdim : ∃ n, Ring.KrullDimLE n R) (hwf : WellFoundedLT (RadicalIdeals R)) :
    WellFoundedGT (RadicalIdeals R) := by
  obtain ⟨n, hn⟩ := hdim
  have hchain : ∀ p : LTSeries (PrimeSpectrum R), (∀ i, p i ∈ (Set.univ : Set (PrimeSpectrum R))) →
      p.length ≤ n := by
    intro p _
    have h1 : (p.length : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum R) :=
      Order.LTSeries.length_le_krullDim p
    have h2 : Order.krullDim (PrimeSpectrum R) ≤ (n : WithBot ℕ∞) := hn.krullDim_le
    have h3 : (p.length : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := h1.trans h2
    exact_mod_cast h3
  have hfin_univ : (Set.univ : Set (PrimeSpectrum R)).Finite :=
    finite_of_bounded_chains_and_finite_antichains n Set.univ hchain
      (fun A _ hanti => finite_antichain_primeSpectrum hwf A hanti)
  have : Finite (PrimeSpectrum R) := Set.finite_univ_iff.mp hfin_univ
  let φ : RadicalIdeals R → Set (PrimeSpectrum R) := fun I => {P | I.1 ≤ P.asIdeal}
  have hφ_inj : Function.Injective φ := by
    intro I J hIJ
    apply Subtype.ext
    have hI : I.1.radical = I.1 := le_antisymm (I.2.radical_le_iff.mpr le_rfl) Ideal.le_radical
    have hJ : J.1.radical = J.1 := le_antisymm (J.2.radical_le_iff.mpr le_rfl) Ideal.le_radical
    rw [← hI, ← hJ, Ideal.radical_eq_sInf, Ideal.radical_eq_sInf]
    congr 1
    ext Q
    constructor
    · rintro ⟨hIQ, hQp⟩
      have hmem : (⟨Q, hQp⟩ : PrimeSpectrum R) ∈ φ I := hIQ
      rw [hIJ] at hmem
      exact ⟨hmem, hQp⟩
    · rintro ⟨hJQ, hQp⟩
      have hmem : (⟨Q, hQp⟩ : PrimeSpectrum R) ∈ φ J := hJQ
      rw [← hIJ] at hmem
      exact ⟨hmem, hQp⟩
  have : Finite (RadicalIdeals R) := Finite.of_injective φ hφ_inj
  infer_instance

end FiniteKrullDim

section Counterexample

private abbrev Γ := Lex (ℕ →₀ ℤ)
private abbrev K := HahnSeries Γ ℚ

private def ValRing : Subring K where
  carrier := {x : K | (0 : WithTop Γ) ≤ x.orderTop}
  mul_mem' {a b} ha hb := by
    show (0 : WithTop Γ) ≤ (a * b).orderTop
    have ha' : (0 : WithTop Γ) ≤ a.orderTop := ha
    have hb' : (0 : WithTop Γ) ≤ b.orderTop := hb
    refine le_trans ?_ (HahnSeries.orderTop_add_le_mul (x := a) (y := b))
    simpa using add_le_add ha' hb'
  one_mem' := by show (0 : WithTop Γ) ≤ (1 : K).orderTop; simp [HahnSeries.orderTop_one]
  add_mem' {a b} ha hb := by
    show (0 : WithTop Γ) ≤ (a + b).orderTop
    have ha' : (0 : WithTop Γ) ≤ a.orderTop := ha
    have hb' : (0 : WithTop Γ) ≤ b.orderTop := hb
    exact le_trans (le_min ha' hb') HahnSeries.min_orderTop_le_orderTop_add
  zero_mem' := by show (0 : WithTop Γ) ≤ (0 : K).orderTop; simp [HahnSeries.orderTop_zero]
  neg_mem' {a} ha := by
    show (0 : WithTop Γ) ≤ (-a).orderTop
    have ha' : (0 : WithTop Γ) ≤ a.orderTop := ha
    simpa [HahnSeries.orderTop_neg] using ha'

private lemma ValRing.mem_iff {x : K} : x ∈ ValRing ↔ (0 : WithTop Γ) ≤ x.orderTop := Iff.rfl

private lemma ValRing.order_nonneg {x : ValRing} (hx : x ≠ 0) : (0 : Γ) ≤ x.1.order := by
  have hx0 : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
  have h : (0 : WithTop Γ) ≤ x.1.orderTop := ValRing.mem_iff.mp x.2
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx0] at h
  exact WithTop.coe_le_coe.mp h

private lemma ValRing.order_inv {x : K} (hx : x ≠ 0) : x⁻¹.order = -x.order := by
  have h1 : (x * x⁻¹).order = 0 := by rw [mul_inv_cancel₀ hx]; simp
  rw [HahnSeries.order_mul hx (inv_ne_zero hx)] at h1
  exact eq_neg_of_add_eq_zero_right h1

private lemma ValRing.dvd_of_order_le {x y : ValRing} (hx : x ≠ 0) (hy : y ≠ 0)
    (hle : x.1.order ≤ y.1.order) : x ∣ y := by
  have hx0 : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
  have hy0 : y.1 ≠ 0 := fun h => hy (Subtype.ext h)
  have hq0 : y.1 * x.1⁻¹ ≠ 0 := mul_ne_zero hy0 (inv_ne_zero hx0)
  have hq_mem : y.1 * x.1⁻¹ ∈ ValRing := by
    rw [ValRing.mem_iff, ← HahnSeries.order_eq_orderTop_of_ne_zero hq0, ← WithTop.coe_zero,
      WithTop.coe_le_coe, HahnSeries.order_mul hy0 (inv_ne_zero hx0), ValRing.order_inv hx0]
    exact sub_nonneg.mpr hle
  refine ⟨⟨y.1 * x.1⁻¹, hq_mem⟩, ?_⟩
  apply Subtype.ext
  change y.1 = x.1 * (y.1 * x.1⁻¹)
  rw [mul_comm x.1, mul_assoc, inv_mul_cancel₀ hx0, mul_one]

private lemma ValRing.isUnit_iff {x : ValRing} : IsUnit x ↔ x ≠ 0 ∧ x.1.order = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu0 : (u : ValRing) ≠ 0 := u.ne_zero
    have hi0 : ((u⁻¹ : ValRingˣ) : ValRing) ≠ 0 := u⁻¹.ne_zero
    have hmul : (u : ValRing).1 * ((u⁻¹ : ValRingˣ) : ValRing).1 = 1 :=
      congr_arg Subtype.val u.mul_inv
    have h0 : ((u : ValRing).1 * ((u⁻¹ : ValRingˣ) : ValRing).1).order = 0 := by
      rw [hmul]; simp
    rw [HahnSeries.order_mul (fun h => hu0 (Subtype.ext h))
      (fun h => hi0 (Subtype.ext h))] at h0
    have h1 := ValRing.order_nonneg hu0
    have h2 := ValRing.order_nonneg hi0
    refine ⟨hu0, le_antisymm ?_ h1⟩
    have hle : (u : ValRing).1.order ≤ (u : ValRing).1.order + ((u⁻¹ : ValRingˣ) : ValRing).1.order :=
      le_add_of_nonneg_right h2
    rwa [h0] at hle
  · rintro ⟨hx0, hord⟩
    have h1 : x ∣ 1 := ValRing.dvd_of_order_le hx0 one_ne_zero (by simp [hord])
    exact isUnit_of_dvd_one h1

private instance ValRing.instIsLocalRing : IsLocalRing ValRing := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  by_cases hu : IsUnit x
  · exact Or.inl hu
  · right
    have hxpos : (0 : WithTop Γ) < x.1.orderTop := by
      by_cases hx0 : x = 0
      · subst hx0
        change (0 : WithTop Γ) < (0 : K).orderTop
        rw [HahnSeries.orderTop_zero]
        exact WithTop.coe_lt_top 0
      · have hne : x.1.order ≠ 0 := fun h => hu (ValRing.isUnit_iff.mpr ⟨hx0, h⟩)
        have hlt : (0 : Γ) < x.1.order := lt_of_le_of_ne (ValRing.order_nonneg hx0) hne.symm
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (fun h => hx0 (Subtype.ext h))]
        exact WithTop.coe_lt_coe.mpr hlt
    have hsub_ord : (1 - x.1).orderTop = 0 := by
      rw [sub_eq_add_neg, HahnSeries.orderTop_add_eq_left]
      · exact HahnSeries.orderTop_one
      · rw [HahnSeries.orderTop_one, HahnSeries.orderTop_neg]
        exact hxpos
    have hsub_ne0 : (1 - x.1 : K) ≠ 0 := by
      intro h
      rw [h, HahnSeries.orderTop_zero] at hsub_ord
      exact WithTop.top_ne_coe hsub_ord
    have hsub_ne : (1 - x : ValRing) ≠ 0 := by
      intro h
      exact hsub_ne0 (by simpa using congr_arg Subtype.val h)
    rw [ValRing.isUnit_iff]
    refine ⟨hsub_ne, ?_⟩
    have h2 : ((1 - x.1).order : WithTop Γ) = (0 : WithTop Γ) := by
      rw [HahnSeries.order_eq_orderTop_of_ne_zero hsub_ne0, hsub_ord]
    exact WithTop.coe_injective h2

private def H (k : ℕ) : Set Γ := {g : Γ | ∀ i < k, ofLex g i = 0}

private lemma H_zero (k : ℕ) : (0 : Γ) ∈ H k := fun _ _ => rfl

private lemma H_add {k : ℕ} {g h : Γ} (hg : g ∈ H k) (hh : h ∈ H k) : g + h ∈ H k := by
  intro i hi
  change ofLex g i + ofLex h i = 0
  rw [hg i hi, hh i hi, add_zero]

private lemma H_convex {k : ℕ} {g h : Γ} (hg0 : (0 : Γ) ≤ g) (hgh : g ≤ h) (hh : h ∈ H k) :
    g ∈ H k := by
  by_contra hg
  have hg' : ∃ i, i < k ∧ ofLex g i ≠ 0 := by
    change ¬ ∀ i < k, ofLex g i = 0 at hg
    push Not at hg
    exact hg
  let j := Nat.find hg'
  have hj_lt : j < k := (Nat.find_spec hg').1
  have hj_ne : ofLex g j ≠ 0 := (Nat.find_spec hg').2
  have hj_min : ∀ i < j, ofLex g i = 0 := by
    intro i hi
    by_contra hne
    exact Nat.find_min hg' hi ⟨lt_trans hi hj_lt, hne⟩
  have hg_pos : (0 : ℤ) < ofLex g j := by
    rcases eq_or_lt_of_le hg0 with h0 | hlt
    · exfalso; exact hj_ne (by rw [← h0]; rfl)
    · rw [Finsupp.Lex.lt_iff] at hlt
      rcases hlt with ⟨m, hm1, hm2⟩
      have hmj : m = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have : ofLex g m = 0 := hj_min m hlt'
          change (0 : ℤ) < ofLex g m at hm2
          omega
        · have : (0 : ℤ) = ofLex g j := hm1 j hgt'
          exact hj_ne this.symm
      subst hmj
      exact hm2
  have hlt_hg : h < g := by
    rw [Finsupp.Lex.lt_iff]
    refine ⟨j, fun i hi => ?_, ?_⟩
    · rw [hh i (lt_trans hi hj_lt), hj_min i hi]
    · rw [hh j hj_lt]
      exact hg_pos
  exact not_lt_of_ge hgh hlt_hg

private def P (k : ℕ) : Ideal ValRing where
  carrier := {x : ValRing | x = 0 ∨ x.1.order ∉ H k}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by
    by_cases hab : a + b = 0
    · exact Or.inl hab
    · right
      intro hmem
      have hab0 : a.1 + b.1 ≠ 0 := fun h => hab (Subtype.ext h)
      have hmin : min a.1.orderTop b.1.orderTop ≤ (a.1 + b.1).orderTop :=
        HahnSeries.min_orderTop_le_orderTop_add
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hab0] at hmin
      rcases min_le_iff.mp hmin with ha' | hb'
      · rcases ha with rfl | haH
        · simp only [ZeroMemClass.coe_zero, HahnSeries.orderTop_zero] at ha'
          exact absurd ha' (not_le_of_gt (WithTop.coe_lt_top _))
        · have ha0 : a ≠ 0 := by
            intro h; subst h
            simp only [ZeroMemClass.coe_zero, HahnSeries.orderTop_zero] at ha'
            exact absurd ha' (not_le_of_gt (WithTop.coe_lt_top _))
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero (fun h => ha0 (Subtype.ext h)),
            WithTop.coe_le_coe] at ha'
          exact haH (H_convex (ValRing.order_nonneg ha0) ha' hmem)
      · rcases hb with rfl | hbH
        · simp only [ZeroMemClass.coe_zero, HahnSeries.orderTop_zero] at hb'
          exact absurd hb' (not_le_of_gt (WithTop.coe_lt_top _))
        · have hb0 : b ≠ 0 := by
            intro h; subst h
            simp only [ZeroMemClass.coe_zero, HahnSeries.orderTop_zero] at hb'
            exact absurd hb' (not_le_of_gt (WithTop.coe_lt_top _))
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero (fun h => hb0 (Subtype.ext h)),
            WithTop.coe_le_coe] at hb'
          exact hbH (H_convex (ValRing.order_nonneg hb0) hb' hmem)
  smul_mem' c {x} hx := by
    by_cases hcx : c * x = 0
    · exact Or.inl hcx
    · right
      intro hmem
      have hc0 : c ≠ 0 := left_ne_zero_of_mul hcx
      have hx0 : x ≠ 0 := right_ne_zero_of_mul hcx
      rcases hx with rfl | hxH
      · exact hx0 rfl
      · have hord : (c.1 * x.1).order = c.1.order + x.1.order :=
          HahnSeries.order_mul (fun h => hc0 (Subtype.ext h)) (fun h => hx0 (Subtype.ext h))
        have hle : x.1.order ≤ (c.1 * x.1).order := by
          rw [hord]
          exact le_add_of_nonneg_left (ValRing.order_nonneg hc0)
        exact hxH (H_convex (ValRing.order_nonneg hx0) hle hmem)

private lemma P_isPrime (k : ℕ) : (P k).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : ValRing) ∈ P k := htop ▸ Submodule.mem_top
    rcases h1 with h10 | h1H
    · exact one_ne_zero h10
    · exact h1H (by simpa using H_zero k)
  · intro x y hxy
    by_contra h
    push Not at h
    rcases h with ⟨hx, hy⟩
    have hx0 : x ≠ 0 := fun h0 => hx (Or.inl h0)
    have hy0 : y ≠ 0 := fun h0 => hy (Or.inl h0)
    have hxH : x.1.order ∈ H k := by
      by_contra hnot; exact hx (Or.inr hnot)
    have hyH : y.1.order ∈ H k := by
      by_contra hnot; exact hy (Or.inr hnot)
    rcases hxy with hxy0 | hxyH
    · exact mul_ne_zero hx0 hy0 hxy0
    · change (x.1 * y.1).order ∉ H k at hxyH
      rw [HahnSeries.order_mul (fun h => hx0 (Subtype.ext h)) (fun h => hy0 (Subtype.ext h))] at hxyH
      exact hxyH (H_add hxH hyH)

private noncomputable def basisElem (k : ℕ) : ValRing :=
  ⟨HahnSeries.single (toLex (Finsupp.single k (1 : ℤ))) 1, by
    rw [ValRing.mem_iff, HahnSeries.orderTop_single one_ne_zero, ← WithTop.coe_zero,
      WithTop.coe_le_coe]
    refine le_of_lt ?_
    rw [Finsupp.Lex.lt_iff]
    refine ⟨k, fun i hi => ?_, ?_⟩
    · simp [Finsupp.single_eq_of_ne (Nat.ne_of_lt hi)]
    · simp⟩

private lemma basisElem_ne_zero (k : ℕ) : basisElem k ≠ 0 := by
  intro h
  have h1 : HahnSeries.single (toLex (Finsupp.single k (1 : ℤ))) (1 : ℚ) = 0 :=
    congr_arg Subtype.val h
  exact one_ne_zero (HahnSeries.single_eq_zero_iff.mp h1)

private lemma basisElem_order (k : ℕ) :
    (basisElem k).1.order = toLex (Finsupp.single k (1 : ℤ)) :=
  HahnSeries.order_single one_ne_zero

private lemma P_strictMono : StrictMono P := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hle : P k ≤ P (k + 1) := by
    intro x hx
    rcases hx with rfl | hxH
    · exact Or.inl rfl
    · exact Or.inr fun h => hxH fun i hi => h i (Nat.lt_succ_of_lt hi)
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hmem : basisElem k ∈ P (k + 1) := by
    right
    rw [basisElem_order]
    intro h
    have hk := h k (Nat.lt_succ_self k)
    simp at hk
  rw [← heq] at hmem
  rcases hmem with h0 | hnot
  · exact basisElem_ne_zero k h0
  · apply hnot
    rw [basisElem_order]
    intro i hi
    simp [Finsupp.single_eq_of_ne (Nat.ne_of_lt hi)]

private noncomputable def maxId : Ideal ValRing := IsLocalRing.maximalIdeal ValRing

private lemma mem_maxId_iff {x : ValRing} : x ∈ maxId ↔ x = 0 ∨ (0 : Γ) < x.1.order := by
  change x ∈ IsLocalRing.maximalIdeal ValRing ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ValRing.isUnit_iff]
  constructor
  · intro h
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      have hne : x.1.order ≠ 0 := fun ho => h ⟨hx0, ho⟩
      exact lt_of_le_of_ne (ValRing.order_nonneg hx0) hne.symm
  · rintro (rfl | hlt) ⟨hx0, hord⟩
    · exact hx0 rfl
    · exact ne_of_gt hlt hord

private lemma P_lt_maxId (k : ℕ) : P k < maxId := by
  have hle : P k ≤ maxId := by
    intro x hx
    rw [mem_maxId_iff]
    rcases hx with rfl | hxH
    · exact Or.inl rfl
    · right
      have hx0 : x ≠ 0 := by
        intro h; subst h; exact hxH (by simpa using H_zero k)
      have hne : x.1.order ≠ 0 := fun ho => hxH (ho ▸ H_zero k)
      exact lt_of_le_of_ne (ValRing.order_nonneg hx0) hne.symm
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hmem : basisElem k ∈ maxId := by
    rw [mem_maxId_iff]
    right
    rw [basisElem_order, Finsupp.Lex.lt_iff]
    refine ⟨k, fun i hi => by simp [Finsupp.single_eq_of_ne (Nat.ne_of_lt hi)], by simp⟩
  rw [← heq] at hmem
  rcases hmem with h0 | hnot
  · exact basisElem_ne_zero k h0
  · apply hnot
    rw [basisElem_order]
    intro i hi
    simp [Finsupp.single_eq_of_ne (Nat.ne_of_lt hi)]

private lemma maxId_lt_top : maxId < ⊤ :=
  (IsLocalRing.maximalIdeal.isMaximal ValRing).ne_top.lt_top

private lemma P_zero_eq_bot : P 0 = ⊥ := by
  ext x
  simp only [Submodule.mem_bot]
  constructor
  · rintro (rfl | hxH)
    · rfl
    · exfalso; exact hxH (fun i hi => absurd hi (Nat.not_lt_zero i))
  · rintro rfl; exact Or.inl rfl

private lemma exists_leadIdx {g : Γ} (hg : (0 : Γ) < g) :
    ∃ k : ℕ, (∀ i < k, ofLex g i = 0) ∧ (0 : ℤ) < ofLex g k := by
  rw [Finsupp.Lex.lt_iff] at hg
  rcases hg with ⟨k, hk1, hk2⟩
  exact ⟨k, fun i hi => (hk1 i hi).symm, hk2⟩

private lemma P_le_of_mem_radical {I : Ideal ValRing} (hI : I.IsRadical) {x : ValRing}
    (hxI : x ∈ I) (hx0 : x ≠ 0) {k : ℕ}
    (hk1 : ∀ i < k, ofLex x.1.order i = 0) (hk2 : (0 : ℤ) < ofLex x.1.order k) :
    P (k + 1) ≤ I := by
  intro y hy
  rcases hy with rfl | hyH
  · exact I.zero_mem
  · have hy0 : y ≠ 0 := by
      intro h; subst h; exact hyH (by simpa using H_zero (k + 1))
    have hy_pos : (0 : Γ) < y.1.order := by
      have hne : y.1.order ≠ 0 := fun ho => hyH (ho ▸ H_zero (k + 1))
      exact lt_of_le_of_ne (ValRing.order_nonneg hy0) hne.symm
    obtain ⟨j, hj1, hj2⟩ := exists_leadIdx hy_pos
    have hjk : j ≤ k := by
      by_contra hgt
      apply hyH
      intro i hi
      exact hj1 i (by omega)
    rcases lt_or_eq_of_le hjk with hlt | rfl
    · have hord_lt : x.1.order < y.1.order := by
        rw [Finsupp.Lex.lt_iff]
        refine ⟨j, fun i hi => ?_, ?_⟩
        · rw [hk1 i (lt_trans hi hlt), hj1 i hi]
        · rw [hk1 j hlt]
          exact hj2
      obtain ⟨q, hq⟩ := ValRing.dvd_of_order_le hx0 hy0 hord_lt.le
      rw [hq, mul_comm]
      exact I.mul_mem_left q hxI
    · let N : ℕ := (ofLex x.1.order j).toNat + 1
      have hyN0 : y ^ N ≠ 0 := pow_ne_zero N hy0
      have hord_lt : x.1.order < (y ^ N).1.order := by
        change x.1.order < (y.1 ^ N).order
        rw [HahnSeries.order_pow, Finsupp.Lex.lt_iff]
        refine ⟨j, fun i hi => ?_, ?_⟩
        · change ofLex x.1.order i = (N : ℤ) * ofLex y.1.order i
          rw [hk1 i hi, hj1 i hi, mul_zero]
        · change ofLex x.1.order j < (N : ℤ) * ofLex y.1.order j
          have hN : ofLex x.1.order j < (N : ℤ) := by
            dsimp [N]
            omega
          nlinarith
      obtain ⟨q, hq⟩ := ValRing.dvd_of_order_le hx0 hyN0 hord_lt.le
      have hyNI : y ^ N ∈ I := by
        rw [hq, mul_comm]
        exact I.mul_mem_left q hxI
      exact hI ⟨N, hyNI⟩

private lemma classify_radical (I : RadicalIdeals ValRing) :
    I.1 = ⊤ ∨ I.1 = maxId ∨ ∃ k : ℕ, I.1 = P k := by
  by_cases htop : I.1 = ⊤
  · exact Or.inl htop
  right
  have hI_le_m : I.1 ≤ maxId := IsLocalRing.le_maximalIdeal htop
  by_cases hbot : I.1 = ⊥
  · right; exact ⟨0, hbot.trans P_zero_eq_bot.symm⟩
  let S : Set ℕ := {k : ℕ | ∃ x ∈ I.1, x ≠ 0 ∧
    (∀ i < k, ofLex x.1.order i = 0) ∧ (0 : ℤ) < ofLex x.1.order k}
  by_cases hbdd : BddAbove S
  · right
    have hne : S.Nonempty := by
      obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I.1, x ≠ 0 := by
        by_contra h
        push Not at h
        apply hbot
        ext x
        simp only [Submodule.mem_bot]
        exact ⟨fun hx => h x hx, fun hx => hx ▸ I.1.zero_mem⟩
      have hx_pos : (0 : Γ) < x.1.order := by
        rcases mem_maxId_iff.mp (hI_le_m hxI) with h0 | hlt
        · exact absurd h0 hx0
        · exact hlt
      obtain ⟨k, hk1, hk2⟩ := exists_leadIdx hx_pos
      exact ⟨k, x, hxI, hx0, hk1, hk2⟩
    let K := sSup S
    have hK_mem : K ∈ S := Nat.sSup_mem hne hbdd
    obtain ⟨xK, hxKI, hxK0, hxK1, hxK2⟩ := hK_mem
    refine ⟨K + 1, le_antisymm ?_ (P_le_of_mem_radical I.2 hxKI hxK0 hxK1 hxK2)⟩
    intro y hyI
    by_cases hy0 : y = 0
    · exact Or.inl hy0
    · right
      have hy_pos : (0 : Γ) < y.1.order := by
        rcases mem_maxId_iff.mp (hI_le_m hyI) with h0 | hlt
        · exact absurd h0 hy0
        · exact hlt
      obtain ⟨j, hj1, hj2⟩ := exists_leadIdx hy_pos
      have hjS : j ∈ S := ⟨y, hyI, hy0, hj1, hj2⟩
      have hjK : j ≤ K := le_csSup hbdd hjS
      intro hyH
      have := hyH j (Nat.lt_succ_of_le hjK)
      omega
  · left
    refine le_antisymm hI_le_m ?_
    intro y hy
    rcases mem_maxId_iff.mp hy with rfl | hy_pos
    · exact I.1.zero_mem
    · obtain ⟨j, hj1, hj2⟩ := exists_leadIdx hy_pos
      rw [bddAbove_def] at hbdd
      push Not at hbdd
      obtain ⟨k, hkS, hjk⟩ := hbdd j
      obtain ⟨x, hxI, hx0, hx1, hx2⟩ := hkS
      have hP : P (k + 1) ≤ I.1 := P_le_of_mem_radical I.2 hxI hx0 hx1 hx2
      apply hP
      right
      intro hyH
      have := hyH j (Nat.lt_succ_of_le hjk.le)
      omega

private noncomputable def rank (I : RadicalIdeals ValRing) : ℕ × ℕ :=
  if h1 : I.1 = ⊤ then (1, 1)
  else if h2 : I.1 = maxId then (1, 0)
  else (0, Classical.choose (by
    rcases classify_radical I with h | h | h
    · exact absurd h h1
    · exact absurd h h2
    · exact h))

private lemma rank_eq_top {I : RadicalIdeals ValRing} (h : I.1 = ⊤) : rank I = (1, 1) := by
  simp [rank, h]

private lemma rank_eq_maxId {I : RadicalIdeals ValRing} (h : I.1 = maxId) : rank I = (1, 0) := by
  simp [rank, h, maxId_lt_top.ne]

private lemma rank_eq_P {I : RadicalIdeals ValRing} {k : ℕ} (h : I.1 = P k) : rank I = (0, k) := by
  have hne_m : I.1 ≠ maxId := h ▸ (P_lt_maxId k).ne
  have hne_t : I.1 ≠ ⊤ := h ▸ (lt_trans (P_lt_maxId k) maxId_lt_top).ne
  simp only [rank, hne_t, hne_m, ↓reduceDIte, Prod.mk.injEq, true_and]
  have hspec := Classical.choose_spec (show ∃ k, I.1 = P k from ⟨k, h⟩)
  exact P_strictMono.injective (hspec.symm.trans h)

private lemma ValRing.wellFoundedLT_radicalIdeals : WellFoundedLT (RadicalIdeals ValRing) := by
  have hrel : ∀ {I J : RadicalIdeals ValRing}, I < J →
      Prod.Lex (· < ·) (· < ·) (rank I) (rank J) := by
    intro I J hIJ
    have hlt : I.1 < J.1 := hIJ
    rcases classify_radical J with hJt | hJm | ⟨l, hJl⟩
    · rw [rank_eq_top hJt]
      rcases classify_radical I with hIt | hIm | ⟨k, hIk⟩
      · exact absurd (hIt.trans hJt.symm) hlt.ne
      · rw [rank_eq_maxId hIm]; exact Prod.Lex.right _ (by omega)
      · rw [rank_eq_P hIk]; exact Prod.Lex.left _ _ (by omega)
    · rw [rank_eq_maxId hJm]
      rcases classify_radical I with hIt | hIm | ⟨k, hIk⟩
      · exact absurd (hIt ▸ hJm ▸ hlt) (not_lt_of_ge le_top)
      · exact absurd (hIm.trans hJm.symm) hlt.ne
      · rw [rank_eq_P hIk]; exact Prod.Lex.left _ _ (by omega)
    · rw [rank_eq_P hJl]
      rcases classify_radical I with hIt | hIm | ⟨k, hIk⟩
      · exact absurd (hIt ▸ hlt) (not_lt_of_ge le_top)
      · exact absurd (lt_trans (hIm ▸ hJl ▸ hlt) (P_lt_maxId l)) (lt_irrefl _)
      · rw [rank_eq_P hIk]
        have hkl : k < l := P_strictMono.lt_iff_lt.mp (hIk ▸ hJl ▸ hlt)
        exact Prod.Lex.right _ hkl
  exact ⟨Subrelation.wf hrel (InvImage.wf rank (WellFounded.prod_lex wellFounded_lt wellFounded_lt))⟩

private lemma ValRing.not_wellFoundedGT_radicalIdeals : ¬ WellFoundedGT (RadicalIdeals ValRing) := by
  intro hwf
  let f : ℕ → RadicalIdeals ValRing := fun k => ⟨P k, (P_isPrime k).isRadical⟩
  have hf : ∀ k, f (k + 1) > f k := fun k => P_strictMono (Nat.lt_succ_self k)
  exact (wellFounded_iff_isEmpty_descending_chain.mp hwf.wf).elim ⟨f, hf⟩

end Counterexample

end OMA.P_mo_315653

theorem OMA.solution : type_of% @OMA.S_mo_315653.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨OMA.P_mo_315653.ValRing, inferInstance,
      OMA.P_mo_315653.ValRing.wellFoundedLT_radicalIdeals,
      OMA.P_mo_315653.ValRing.not_wellFoundedGT_radicalIdeals⟩
  · exact ⟨OMA.P_mo_315653.ValRing, inferInstance, inferInstance, inferInstance,
      OMA.P_mo_315653.ValRing.wellFoundedLT_radicalIdeals,
      OMA.P_mo_315653.ValRing.not_wellFoundedGT_radicalIdeals⟩
  · intro R _ hdim hwf
    exact OMA.P_mo_315653.wellFoundedGT_of_finite_krullDim hdim hwf
  · intro R _ _ _ hdim hwf
    exact OMA.P_mo_315653.wellFoundedGT_of_finite_krullDim hdim hwf
