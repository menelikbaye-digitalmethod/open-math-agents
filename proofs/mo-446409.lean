import OMAStatements.S_mo_446409
import Mathlib

open IsDedekindDomain WithZero

namespace OMA.W446409

abbrev R := GaussianInt
abbrev K := FractionRing GaussianInt

noncomputable def mkU (r : R) (hr : r ≠ 0) : Kˣ :=
  Units.mk0 (algebraMap R K r) ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hr)

lemma vmod_iff (v : HeightOneSpectrum R) (x : Kˣ) :
    v.valuationOfNeZeroMod 2 (QuotientGroup.mk x) = 1 ↔
      (2 : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero (K := K) x) := by
  erw [HeightOneSpectrum.valuationOfNeZeroMod, MonoidHom.comp_apply, ← QuotientGroup.coe_mk',
    QuotientGroup.map_mk' (G := Kˣ) (N := MonoidHom.range (powMonoidHom 2))]
  erw [map_eq_one_iff _ (AddEquiv.toMultiplicative (Int.quotientZMultiplesNatEquivZMod 2)).injective]
  erw [QuotientGroup.eq_one_iff]
  rw [← Int.mem_zmultiples_iff]
  rfl

lemma val_mkU (v : HeightOneSpectrum R) (r : R) (hr : r ≠ 0) (m : ℤ)
    (h : v.intValuation r = exp m) :
    Multiplicative.toAdd (v.valuationOfNeZero (K := K) (mkU r hr)) = m := by
  have h1 : ((v.valuationOfNeZero (K := K) (mkU r hr) : Multiplicative ℤ) : ℤᵐ⁰) = exp m := by
    rw [HeightOneSpectrum.valuationOfNeZero_eq, ← h]
    exact v.valuation_of_algebraMap r
  have h2 : v.valuationOfNeZero (K := K) (mkU r hr) = Multiplicative.ofAdd m :=
    WithZero.coe_injective h1
  rw [h2]; rfl

lemma prime_of_norm (z : R) (hp : Prime z.norm) : Prime z := by
  rw [← irreducible_iff_prime]
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · rw [Zsqrtd.isUnit_iff_norm_isUnit] at hu; exact hp.not_isUnit hu
  · have : z.norm = a.norm * b.norm := by rw [hab, Zsqrtd.norm_mul]
    rcases (hp.irreducible.isUnit_or_isUnit this) with h | h
    · left; rwa [Zsqrtd.isUnit_iff_norm_isUnit]
    · right; rwa [Zsqrtd.isUnit_iff_norm_isUnit]

lemma unit_cases (u : R) (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have h := (Zsqrtd.norm_eq_one_iff' (by norm_num) u).2 hu
  rw [Zsqrtd.norm_def] at h
  have h1 : u.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg u.im]
  have h2 : u.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg u.re]
  have h3 : -1 ≤ u.re ∧ u.re ≤ 1 := by constructor <;> nlinarith
  have h4 : -1 ≤ u.im ∧ u.im ≤ 1 := by constructor <;> nlinarith
  obtain ⟨a, b⟩ := u
  simp only at h h1 h2 h3 h4
  obtain ⟨h3, h3'⟩ := h3
  obtain ⟨h4, h4'⟩ := h4
  interval_cases a <;> interval_cases b <;> first | (exfalso; norm_num at h; done) | decide

def Ev (r : R) : Prop :=
  ∀ (v : HeightOneSpectrum R) (m : ℤ), v.intValuation r = exp m → (2 : ℤ) ∣ m

lemma exists_exp (v : HeightOneSpectrum R) (r : R) (hr : r ≠ 0) :
    ∃ c : ℕ, v.intValuation r = exp (-(c : ℤ)) :=
  ⟨_, v.intValuation_if_neg hr⟩

lemma sq_decomp (r : R) : r ≠ 0 → Ev r → ∃ (u : Rˣ) (s : R), r = u * s ^ 2 := by
  refine (wellFounded_dvdNotUnit (α := R)).induction
    (C := fun r => r ≠ 0 → Ev r → ∃ (u : Rˣ) (s : R), r = u * s ^ 2) r ?_
  intro r ih hr hev
  by_cases hu : IsUnit r
  · exact ⟨hu.unit, 1, by simp⟩
  obtain ⟨p, hp, hpr⟩ := WfDvdMonoid.exists_irreducible_factor hu hr
  have hpp : Prime p := irreducible_iff_prime.1 hp
  let v : HeightOneSpectrum R :=
    ⟨Ideal.span {p}, (Ideal.span_singleton_prime hpp.ne_zero).2 hpp, by simpa using hpp.ne_zero⟩
  obtain ⟨c, hc⟩ := exists_exp v r hr
  have h2 : (2 : ℤ) ∣ -(c : ℤ) := hev v _ hc
  have hlt : v.intValuation r < 1 :=
    (v.intValuation_lt_one_iff_mem r).2 (Ideal.mem_span_singleton.2 hpr)
  rw [hc, ← exp_zero, exp_lt_exp] at hlt
  have hmem : r ∈ v.asIdeal ^ 2 :=
    (v.intValuation_le_pow_iff_mem r 2).1 (by rw [hc, exp_le_exp]; push_cast; omega)
  have hv2 : v.asIdeal ^ 2 = Ideal.span {p ^ 2} := by
    show Ideal.span {p} ^ 2 = _
    rw [Ideal.span_singleton_pow]
  rw [hv2, Ideal.mem_span_singleton] at hmem
  obtain ⟨t, ht⟩ := hmem
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hr (by rw [ht, mul_zero])
  have hdn : DvdNotUnit t r :=
    ⟨ht0, p ^ 2, fun h => hp.not_isUnit (isUnit_of_mul_isUnit_left (by rwa [sq] at h)),
      by rw [ht]; ring⟩
  have hevt : Ev t := by
    intro w m hm
    obtain ⟨a, ha⟩ := exists_exp w p hpp.ne_zero
    obtain ⟨b, hb⟩ := exists_exp w r hr
    have h3 := hev w _ hb
    have e : w.intValuation r = w.intValuation p * w.intValuation p * w.intValuation t := by
      rw [ht, map_mul, map_pow, sq]
    rw [hb, ha, hm, ← exp_add, ← exp_add, exp_inj] at e
    omega
  obtain ⟨u, s, hs⟩ := ih t hdn ht0 hevt
  exact ⟨u, p * s, by rw [ht, hs]; ring⟩

abbrev Q := Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range

lemma mk_unit (x : Kˣ)
    (h : ∀ v : HeightOneSpectrum R, v.valuationOfNeZeroMod 2 (QuotientGroup.mk x : Q) = 1) :
    ∃ u : Rˣ, (QuotientGroup.mk x : Q)
      = QuotientGroup.mk (Units.map (algebraMap R K).toMonoidHom u) := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) (x : K)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hab
    exact x.ne_zero hab.symm
  have hbK : (algebraMap R K b) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hb0
  have hx : x * (mkU b hb0) ^ 2 = mkU (a * b) (mul_ne_zero ha0 hb0) := by
    ext
    simp only [mkU, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, map_mul, ← hab]
    field_simp
  have hmk : (QuotientGroup.mk x : Q) = QuotientGroup.mk (mkU (a * b) (mul_ne_zero ha0 hb0)) :=
    QuotientGroup.eq.2 ⟨mkU b hb0, by rw [← hx, inv_mul_cancel_left]; rfl⟩
  have hev : Ev (a * b) := by
    intro v m hm
    have h4 := h v
    rw [hmk, vmod_iff] at h4
    rwa [val_mkU v _ _ m hm] at h4
  obtain ⟨u, s, hs⟩ := sq_decomp _ (mul_ne_zero ha0 hb0) hev
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero ha0 hb0) (by rw [hs]; simp)
  have hdec : mkU (a * b) (mul_ne_zero ha0 hb0)
      = Units.map (algebraMap R K).toMonoidHom u * (mkU s hs0) ^ 2 := by
    ext
    simp [mkU, hs]
  refine ⟨u, ?_⟩
  rw [hmk]
  exact QuotientGroup.eq.2 ⟨(mkU s hs0)⁻¹, by
    rw [hdec, mul_inv_rev, inv_mul_cancel_right, ← inv_pow]; rfl⟩

noncomputable def vp (p : R) (hp : Prime p) : HeightOneSpectrum R :=
  ⟨Ideal.span {p}, (Ideal.span_singleton_prime hp.ne_zero).2 hp, by simpa using hp.ne_zero⟩

lemma vm_one (v : HeightOneSpectrum R) (r : R) (hr : r ≠ 0) (h : r ∉ v.asIdeal) :
    v.valuationOfNeZeroMod 2 (QuotientGroup.mk (mkU r hr) : Q) = 1 := by
  rw [vmod_iff, val_mkU v r hr 0 (by rw [exp_zero]; exact HeightOneSpectrum.intValuation_eq_one_iff.2 h)]
  exact dvd_zero _

abbrev M := Multiplicative (ZMod 2)

lemma vm_t (p : R) (hp : Prime p) :
    (vp p hp).valuationOfNeZeroMod 2 (QuotientGroup.mk (mkU p hp.ne_zero) : Q)
      = (Multiplicative.ofAdd 1 : M) := by
  have h : (vp p hp).valuationOfNeZeroMod 2 (QuotientGroup.mk (mkU p hp.ne_zero) : Q) ≠ 1 := by
    rw [Ne, vmod_iff, val_mkU (vp p hp) p hp.ne_zero (-1)
      (HeightOneSpectrum.intValuation_singleton _ hp.ne_zero rfl)]
    decide
  exact (by decide : ∀ a : M, a ≠ 1 → a = Multiplicative.ofAdd 1) _ h

lemma eq_vp (v : HeightOneSpectrum R) (p : R) (hp : Prime p) (h : p ∈ v.asIdeal) :
    v = vp p hp := by
  have hle : (vp p hp).asIdeal ≤ v.asIdeal := (Ideal.span_singleton_le_iff_mem _).2 h
  exact (HeightOneSpectrum.ext ((vp p hp).isMaximal.eq_of_le v.isPrime.ne_top hle)).symm

lemma ndvd (a b : R) (h : ¬ a.norm ∣ b.norm) : ¬ a ∣ b :=
  fun ⟨c, hc⟩ => h ⟨c.norm, by rw [hc, Zsqrtd.norm_mul]⟩

abbrev g1 : R := ⟨1, 1⟩
abbrev g2 : R := ⟨4, 1⟩
abbrev g3 : R := ⟨4, -1⟩

lemma pr1 : Prime g1 := prime_of_norm _ (by rw [show g1.norm = 2 by decide]; norm_num)
lemma pr2 : Prime g2 := prime_of_norm _ (by rw [show g2.norm = 17 by decide]; norm_num)
lemma pr3 : Prime g3 := prime_of_norm _ (by rw [show g3.norm = 17 by decide]; norm_num)

lemma S_cases (v : HeightOneSpectrum R) (hv : v ∈ OMA.S_mo_446409.S) :
    v = vp g1 pr1 ∨ v = vp g2 pr2 ∨ v = vp g3 pr3 := by
  rcases hv with h | h
  · left
    apply eq_vp
    have e1 : (2 : R) = g1 * ⟨1, -1⟩ := by decide
    have e2 : g1 = ⟨1, -1⟩ * ⟨0, 1⟩ := by decide
    rw [e1] at h
    rcases v.isPrime.mem_or_mem h with h | h
    · exact h
    · rw [e2]; exact Ideal.mul_mem_right _ _ h
  · have e1 : (17 : R) = g2 * g3 := by decide
    rw [e1] at h
    rcases v.isPrime.mem_or_mem h with h | h
    · right; left; exact eq_vp v g2 pr2 h
    · right; right; exact eq_vp v g3 pr3 h

noncomputable abbrev G : Subgroup Q := selmerGroup (K := K) (S := OMA.S_mo_446409.S) (n := 2)

lemma mem_G (r : R) (hr : r ≠ 0) (h : r ∣ 2 ∨ r ∣ 17) :
    (QuotientGroup.mk (mkU r hr) : Q) ∈ G := by
  intro v hv
  refine vm_one v r hr (fun hmem => hv ?_)
  rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
  · left; rw [hc]; exact Ideal.mul_mem_right _ _ hmem
  · right; rw [hc]; exact Ideal.mul_mem_right _ _ hmem

noncomputable def gam1 : G := ⟨_, mem_G g1 pr1.ne_zero (Or.inl ⟨⟨1, -1⟩, by decide⟩)⟩
noncomputable def gam2 : G := ⟨_, mem_G g2 pr2.ne_zero (Or.inr ⟨g3, by decide⟩)⟩
noncomputable def gam3 : G := ⟨_, mem_G g3 pr3.ne_zero (Or.inr ⟨g2, by decide⟩)⟩

noncomputable def Psi : G →* M × M × M :=
  (((vp g1 pr1).valuationOfNeZeroMod 2).comp G.subtype).prod
    ((((vp g2 pr2).valuationOfNeZeroMod 2).comp G.subtype).prod
      (((vp g3 pr3).valuationOfNeZeroMod 2).comp G.subtype))

lemma nmem (p r : R) (hp : Prime p) (h : ¬ p ∣ r) : r ∉ (vp p hp).asIdeal :=
  fun hm => h (Ideal.mem_span_singleton.1 hm)

lemma n23 : ¬ g2 ∣ g3 := fun h => by
  have h8 : g2 ∣ (8 : R) := by
    have := dvd_add h (dvd_refl g2)
    rwa [show g3 + g2 = (8 : R) by decide] at this
  exact ndvd g2 8 (by decide) h8

lemma n32 : ¬ g3 ∣ g2 := fun h => by
  have h8 : g3 ∣ (8 : R) := by
    have := dvd_add h (dvd_refl g3)
    rwa [show g2 + g3 = (8 : R) by decide] at this
  exact ndvd g3 8 (by decide) h8

lemma Psi1 : Psi gam1 = (Multiplicative.ofAdd 1, 1, 1) := by
  show ((vp g1 pr1).valuationOfNeZeroMod 2 (QuotientGroup.mk (mkU g1 pr1.ne_zero) : Q),
    (vp g2 pr2).valuationOfNeZeroMod 2 (QuotientGroup.mk (mkU g1 pr1.ne_zero) : Q),
    (vp g3 pr3).valuationOfNeZeroMod 2 (QuotientGroup.mk (mkU g1 pr1.ne_zero) : Q)) = _
  rw [vm_t, vm_one _ _ _ (nmem g2 g1 pr2 (ndvd _ _ (by decide))),
    vm_one _ _ _ (nmem g3 g1 pr3 (ndvd _ _ (by decide)))]

lemma Psi2 : Psi gam2 = (1, Multiplicative.ofAdd 1, 1) := by
  show ((vp g1 pr1).valuationOfNeZeroMod 2 (QuotientGroup.mk (mkU g2 pr2.ne_zero) : Q),
    (vp g2 pr2).valuationOfNeZeroMod 2 (QuotientGroup.mk (mkU g2 pr2.ne_zero) : Q),
    (vp g3 pr3).valuationOfNeZeroMod 2 (QuotientGroup.mk (mkU g2 pr2.ne_zero) : Q)) = _
  rw [vm_t, vm_one _ _ _ (nmem g1 g2 pr1 (ndvd _ _ (by decide))),
    vm_one _ _ _ (nmem g3 g2 pr3 n32)]

lemma Psi3 : Psi gam3 = (1, 1, Multiplicative.ofAdd 1) := by
  show ((vp g1 pr1).valuationOfNeZeroMod 2 (QuotientGroup.mk (mkU g3 pr3.ne_zero) : Q),
    (vp g2 pr2).valuationOfNeZeroMod 2 (QuotientGroup.mk (mkU g3 pr3.ne_zero) : Q),
    (vp g3 pr3).valuationOfNeZeroMod 2 (QuotientGroup.mk (mkU g3 pr3.ne_zero) : Q)) = _
  rw [vm_t, vm_one _ _ _ (nmem g1 g3 pr1 (ndvd _ _ (by decide))),
    vm_one _ _ _ (nmem g2 g3 pr2 n23)]

lemma Psi_surj : Function.Surjective Psi := by
  intro y
  obtain ⟨i, j, k, h⟩ := (by decide : ∀ y : M × M × M, ∃ i j k : Fin 2,
    y = ((Multiplicative.ofAdd 1, 1, 1) : M × M × M) ^ (i : ℕ)
      * ((1, Multiplicative.ofAdd 1, 1) : M × M × M) ^ (j : ℕ)
      * ((1, 1, Multiplicative.ofAdd 1) : M × M × M) ^ (k : ℕ)) y
  exact ⟨gam1 ^ (i : ℕ) * gam2 ^ (j : ℕ) * gam3 ^ (k : ℕ), by
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, Psi1, Psi2, Psi3, h]⟩

def Iu : Rˣ := ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩

noncomputable abbrev e0 : Q := QuotientGroup.mk (Units.map (algebraMap R K).toMonoidHom Iu)

lemma unit_mk (u : Rˣ) :
    (QuotientGroup.mk (Units.map (algebraMap R K).toMonoidHom u) : Q) = 1 ∨
    (QuotientGroup.mk (Units.map (algebraMap R K).toMonoidHom u) : Q) = e0 := by
  have hu : u = 1 ∨ u = Iu ^ 2 ∨ u = Iu ∨ u = Iu ^ 3 := by
    rcases unit_cases u.1 u.isUnit with h | h | h | h
    · left; exact Units.ext h
    · right; left; exact Units.ext (h.trans (by decide))
    · right; right; left; exact Units.ext h
    · right; right; right; exact Units.ext (h.trans (by decide))
  rcases hu with rfl | rfl | rfl | rfl
  · left; rw [map_one]; rfl
  · left
    exact (QuotientGroup.eq_one_iff _).2 ⟨Units.map (algebraMap R K).toMonoidHom Iu, by
      rw [map_pow]; rfl⟩
  · right; rfl
  · right
    exact QuotientGroup.eq.2 ⟨(Units.map (algebraMap R K).toMonoidHom Iu)⁻¹, by
      rw [map_pow]
      show ((Units.map (algebraMap R K).toMonoidHom Iu)⁻¹) ^ 2 = _
      group⟩

lemma e0_ne : e0 ≠ 1 := by
  intro h
  have : Fact (0 < 2) := ⟨by norm_num⟩
  have hk : Iu ∈ (selmerGroup.fromUnit (R := R) (K := K) (n := 2)).ker := by
    rw [MonoidHom.mem_ker]
    exact Subtype.ext h
  rw [selmerGroup.fromUnit_ker] at hk
  obtain ⟨w, hw⟩ := hk
  have hw' : (w : R) ^ 2 = (Iu : R) := by
    have := congrArg Units.val hw
    simpa using this
  change (w : R) ^ 2 = ⟨0, 1⟩ at hw'
  rcases unit_cases w.1 w.isUnit with h | h | h | h <;> rw [h] at hw' <;> revert hw' <;> decide

noncomputable def gam0 : G := ⟨e0, fun v _ => v.valuation_of_unit_mod_eq 2 Iu⟩

lemma ker_cases (g : G) (hg : Psi g = 1) : g = 1 ∨ g = gam0 := by
  have h1 : (vp g1 pr1).valuationOfNeZeroMod 2 (g : Q) = 1 := congrArg Prod.fst hg
  have h2 : (vp g2 pr2).valuationOfNeZeroMod 2 (g : Q) = 1 := congrArg (fun y => y.2.1) hg
  have h3 : (vp g3 pr3).valuationOfNeZeroMod 2 (g : Q) = 1 := congrArg (fun y => y.2.2) hg
  have hall : ∀ v : HeightOneSpectrum R, v.valuationOfNeZeroMod 2 (g : Q) = 1 := by
    intro v
    by_cases hv : v ∈ OMA.S_mo_446409.S
    · rcases S_cases v hv with rfl | rfl | rfl <;> assumption
    · exact g.2 v hv
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (g : Q)
  rw [← hx] at hall
  obtain ⟨u, hu⟩ := mk_unit x hall
  rcases unit_mk u with h | h
  · left; apply Subtype.ext; rw [← hx, hu, h]; rfl
  · right; apply Subtype.ext; rw [← hx, hu, h]; rfl

lemma gam0_ker : Psi gam0 = 1 := by
  show ((vp g1 pr1).valuationOfNeZeroMod 2 e0, (vp g2 pr2).valuationOfNeZeroMod 2 e0,
    (vp g3 pr3).valuationOfNeZeroMod 2 e0) = _
  have h : ∀ v : HeightOneSpectrum R, v.valuationOfNeZeroMod 2 e0 = 1 :=
    fun v => v.valuation_of_unit_mod_eq 2 Iu
  rw [h, h, h]; rfl

lemma card_ker : Nat.card Psi.ker = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨1, ⟨gam0, gam0_ker⟩, ?_, ?_⟩
  · intro h
    have h' : (1 : G) = gam0 := congrArg Subtype.val h
    exact e0_ne (congrArg Subtype.val h').symm
  · ext ⟨g, hg⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases ker_cases g hg with h | h
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h

end OMA.W446409

theorem OMA.solution : type_of% @OMA.S_mo_446409.main := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (OMA.W446409.Psi).ker
  rw [OMA.W446409.card_ker, Nat.card_congr
    (QuotientGroup.quotientKerEquivOfSurjective _ OMA.W446409.Psi_surj).toEquiv] at h1
  have h2 : Nat.card (OMA.W446409.M × OMA.W446409.M × OMA.W446409.M) = 8 := by
    rw [Nat.card_eq_fintype_card]; rfl
  rw [h2] at h1
  exact h1
