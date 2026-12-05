import FormalConjectures.Wikipedia.EulerBrick

/-!
The third cuboid polynomial is the auxiliary sextic composed with X squared.
The signed sum-of-squares expression and its sign at minus c squared follow
Asiryan, arXiv:2611.10012v1, equations (2) and (10). The negative root allows
Capelli's criterion to lift irreducibility from degree six to degree twelve.
The converse follows by reflecting irreducibility along polynomial expansion.
Asiryan’s prime valuation argument (Lemma 1) restricts integer roots of the
auxiliary sextic to squares and their negatives.
-/

namespace OMA.R_EulerBrick_cuboidThree_R1

open Polynomial IntermediateField Finset

private theorem sextic_specs (a b c : ℤ) :
    let f : ℤ[X] :=
      ((X - C (a ^ 2)) * (X + C (b ^ 2)) * (X + C (c ^ 2))) ^ 2
      + ((X - C (b ^ 2)) * (X + C (a ^ 2)) * (X + C (c ^ 2))) ^ 2
      - ((X - C (c ^ 2)) * (X + C (a ^ 2)) * (X + C (b ^ 2))) ^ 2
    f.Monic ∧ f.natDegree = 6 := by
  dsimp only
  exact ⟨by monicity!, by compute_degree!⟩

private theorem cuboid_eq (a b c : ℤ) :
    let f : ℤ[X] :=
      ((X - C (a ^ 2)) * (X + C (b ^ 2)) * (X + C (c ^ 2))) ^ 2
      + ((X - C (b ^ 2)) * (X + C (a ^ 2)) * (X + C (c ^ 2))) ^ 2
      - ((X - C (c ^ 2)) * (X + C (a ^ 2)) * (X + C (b ^ 2))) ^ 2
    EulerBrick.CuboidThreeFor a b c ↔ Irreducible (f.comp (X ^ 2)) := by
  dsimp only
  unfold EulerBrick.CuboidThreeFor
  apply iff_of_eq
  apply congrArg Irreducible
  simp only [add_comp, sub_comp, pow_comp, mul_comp, X_comp, C_comp,
    map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

private theorem sextic_has_negative_root {a b c : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hbc : b ≠ c) (hca : c ≠ a) :
    let f : ℤ[X] :=
      ((X - C (a ^ 2)) * (X + C (b ^ 2)) * (X + C (c ^ 2))) ^ 2
      + ((X - C (b ^ 2)) * (X + C (a ^ 2)) * (X + C (c ^ 2))) ^ 2
      - ((X - C (c ^ 2)) * (X + C (a ^ 2)) * (X + C (b ^ 2))) ^ 2
    ∃ x : ℝ, x < 0 ∧ aeval x (f.map (algebraMap ℤ ℚ)) = 0 := by
  intro f
  let F : ℝ → ℝ := fun x => aeval x (f.map (algebraMap ℤ ℚ))
  have hF : ∀ x : ℝ, F x =
      ((x - (a : ℝ) ^ 2) * (x + (b : ℝ) ^ 2) * (x + (c : ℝ) ^ 2)) ^ 2
      + ((x - (b : ℝ) ^ 2) * (x + (a : ℝ) ^ 2) * (x + (c : ℝ) ^ 2)) ^ 2
      - ((x - (c : ℝ) ^ 2) * (x + (a : ℝ) ^ 2) * (x + (b : ℝ) ^ 2)) ^ 2 := by
    intro x
    simp [F, f]
  have hA : 0 < (a : ℝ) := by exact_mod_cast ha
  have hB : 0 < (b : ℝ) := by exact_mod_cast hb
  have hC : 0 < (c : ℝ) := by exact_mod_cast hc
  have hAC : (a : ℝ) ≠ c := by exact_mod_cast Ne.symm hca
  have hBC : (b : ℝ) ≠ c := by exact_mod_cast hbc
  have hACsq := mt (pow_left_inj₀ hA.le hC.le (by decide : 2 ≠ 0)).mp hAC
  have hBCsq := mt (pow_left_inj₀ hB.le hC.le (by decide : 2 ≠ 0)).mp hBC
  have hleft : F (-(c : ℝ) ^ 2) < 0 := by
    rw [hF, show -(c : ℝ) ^ 2 + (c : ℝ) ^ 2 = 0 by ring]
    simp only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, zero_sub]
    apply neg_neg_of_pos
    apply sq_pos_of_ne_zero
    apply mul_ne_zero (mul_ne_zero _ _) _
    · nlinarith
    · rw [add_comm, ← sub_eq_add_neg]
      exact sub_ne_zero.mpr hACsq
    · rw [add_comm, ← sub_eq_add_neg]
      exact sub_ne_zero.mpr hBCsq
  have hright : 0 < F 0 := by
    rw [hF, show
      ((0 - (a : ℝ) ^ 2) * (0 + (b : ℝ) ^ 2) * (0 + (c : ℝ) ^ 2)) ^ 2
        + ((0 - (b : ℝ) ^ 2) * (0 + (a : ℝ) ^ 2) * (0 + (c : ℝ) ^ 2)) ^ 2
        - ((0 - (c : ℝ) ^ 2) * (0 + (a : ℝ) ^ 2) * (0 + (b : ℝ) ^ 2)) ^ 2 =
        ((a : ℝ) * (b : ℝ) * (c : ℝ)) ^ 4 by ring]
    positivity
  have hcont : Continuous F :=
    (f.map (algebraMap ℤ ℚ)).continuous_eval₂ (algebraMap ℚ ℝ)
  obtain ⟨x, hx, hFx⟩ := intermediate_value_Icc (neg_nonpos.mpr (sq_nonneg (c : ℝ)))
    hcont.continuousOn ⟨hleft.le, hright.le⟩
  refine ⟨x, lt_of_le_of_ne hx.2 ?_, hFx⟩
  rintro rfl
  exact hright.ne' hFx

private theorem irreducible_comp_sq_of_negative_root {K : Type*} [Field K] [Algebra K ℝ]
    {f : K[X]} (hm : f.Monic)
    (hf : Irreducible f) {r : ℝ} (hr : r < 0) (hroot : aeval r f = 0) :
    Irreducible (f.comp (X ^ 2)) := by
  apply Polynomial.irreducible_comp hm (monic_X_pow 2) hf
  intro E _ _ x hx
  have hxint : IsIntegral K x := ⟨f, hm, hx ▸ minpoly.aeval K x⟩
  let e : AdjoinRoot (minpoly K x) ≃+* K⟮x⟯ :=
    (adjoinRootEquivAdjoin K hxint).toRingEquiv
  have hr' : (minpoly K x).eval₂ (algebraMap K ℝ) r = 0 := by
    rw [hx]
    exact hroot
  let φ : K⟮x⟯ →+* ℝ :=
    (AdjoinRoot.lift (algebraMap K ℝ) r hr').comp e.symm.toRingHom
  have hgen : e.symm (AdjoinSimple.gen K x) = AdjoinRoot.root (minpoly K x) :=
    adjoinRootEquivAdjoin_symm_apply_gen K hxint
  have hφ : φ (AdjoinSimple.gen K x) = r := by
    change AdjoinRoot.lift (algebraMap K ℝ) r hr' (e.symm (AdjoinSimple.gen K x)) = r
    rw [hgen, AdjoinRoot.lift_root]
  have hquad : Irreducible ((X : ℝ[X]) ^ 2 - C r) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · norm_num [natDegree_X_pow_sub_C]
    · intro y hy
      rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at hy
      linarith [sq_nonneg y]
  rw [Polynomial.map_pow, map_X]
  refine Monic.irreducible_of_irreducible_map φ _ (monic_X_pow_sub_C _ (by decide)) ?_
  simpa only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, hφ] using hquad

/-- For positive parameters with c distinct from a and b, the third cuboid
polynomial is irreducible if and only if the auxiliary sextic is irreducible. -/
theorem cuboid_irreducible_iff_sextic {a b c : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hbc : b ≠ c) (hca : c ≠ a) :
    let f : ℤ[X] :=
      ((X - C (a ^ 2)) * (X + C (b ^ 2)) * (X + C (c ^ 2))) ^ 2
      + ((X - C (b ^ 2)) * (X + C (a ^ 2)) * (X + C (c ^ 2))) ^ 2
      - ((X - C (c ^ 2)) * (X + C (a ^ 2)) * (X + C (b ^ 2))) ^ 2
    EulerBrick.CuboidThreeFor a b c ↔ Irreducible f := by
  intro f
  have hCuboid : EulerBrick.CuboidThreeFor a b c ↔ Irreducible (f.comp (X ^ 2)) :=
    cuboid_eq a b c
  rw [hCuboid]
  constructor
  · exact of_irreducible_expand (p := 2) (by decide)
  · intro hf
    have hm : f.Monic := (sextic_specs a b c).1
    obtain ⟨r, hr, hroot⟩ := sextic_has_negative_root ha hb hc hbc hca
    have hfQ := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hf
    have hcompQ := irreducible_comp_sq_of_negative_root (hm.map (algebraMap ℤ ℚ)) hfQ hr hroot
    have hmcomp : (f.comp (X ^ 2)).Monic := by
      rw [Monic, leadingCoeff_comp (by simp)]
      simpa using (show f.leadingCoeff = 1 from hm)
    refine Monic.irreducible_of_irreducible_map (algebraMap ℤ ℚ) _ hmcomp ?_
    simpa only [map_comp, Polynomial.map_pow, map_X] using hcompQ

private theorem monic_divisor_of_dvd {f p : ℤ[X]} (hf : f.Monic) (hp : p ∣ f) :
    ∃ g : ℤ[X], g.Monic ∧ g.natDegree = p.natDegree ∧ g ∣ f := by
  obtain ⟨q, hq⟩ := hp
  have hu : IsUnit p.leadingCoeff :=
    IsUnit.of_mul_eq_one q.leadingCoeff (by rw [← leadingCoeff_mul, ← hq, hf.leadingCoeff])
  rcases Int.isUnit_iff.mp hu with hpos | hneg
  · exact ⟨p, hpos, rfl, ⟨q, hq⟩⟩
  · exact ⟨-p, by simp [Monic, hneg], by simp, neg_dvd.mpr ⟨q, hq⟩⟩

private theorem prime_normalize_pair {p : ℕ} [Fact p.Prime] {t a : ℤ}
    (ht : t ≠ 0) (ha : a ≠ 0) (hdiff : padicValInt p t ≠ padicValInt p a) :
    ∃ d u v : ℤ, d ≠ 0 ∧ t - a = d * u ∧ t + a = d * v ∧
      (u : ZMod p) ^ 2 = (v : ZMod p) ^ 2 ∧ (v : ZMod p) ≠ 0 := by
  let k := min (padicValInt p t) (padicValInt p a)
  let d : ℤ := (p : ℤ) ^ k
  have hd : d ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  obtain ⟨y, hy⟩ : d ∣ t := (padicValInt_dvd_iff (p := p) k t).mpr (Or.inr (min_le_left ..))
  obtain ⟨z, hz⟩ : d ∣ a := (padicValInt_dvd_iff (p := p) k a).mpr (Or.inr (min_le_right ..))
  have hdvd {m q : ℤ} (hm : m = d * q) (hm0 : m ≠ 0) :
      (p : ℤ) ∣ q ↔ k + 1 ≤ padicValInt p m := by
    calc
      (p : ℤ) ∣ q ↔ d * (p : ℤ) ∣ d * q := (mul_dvd_mul_iff_left hd).symm
      _ ↔ (p : ℤ) ^ (k + 1) ∣ m := by simp only [d, pow_succ, hm]
      _ ↔ k + 1 ≤ padicValInt p m :=
        (padicValInt_dvd_iff (p := p) (k + 1) m).trans (or_iff_right hm0)
  refine ⟨d, y - z, y + z, hd, ?_, ?_, ?_⟩
  · rw [hy, hz, mul_sub]
  · rw [hy, hz, mul_add]
  · push_cast
    by_cases hlt : padicValInt p t < padicValInt p a
    · have hk : k = padicValInt p t := min_eq_left hlt.le
      have hy0 : (y : ZMod p) ≠ 0 := by
        rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, hdvd hy ht, hk]
        omega
      have hz0 : (z : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mpr <|
        (hdvd hz ha).mpr (by omega)
      simp [hz0, hy0]
    · have hgt : padicValInt p a < padicValInt p t :=
        lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hdiff)
      have hk : k = padicValInt p a := min_eq_right hgt.le
      have hz0 : (z : ZMod p) ≠ 0 := by
        rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, hdvd hz ha, hk]
        omega
      have hy0 : (y : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mpr <|
        (hdvd hy ht).mpr (by omega)
      simp [hy0, hz0]

theorem signed_square_of_sextic_root {a b c t : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hroot : ((t - a ^ 2) * (t + b ^ 2) * (t + c ^ 2)) ^ 2
      + ((t - b ^ 2) * (t + a ^ 2) * (t + c ^ 2)) ^ 2
      - ((t - c ^ 2) * (t + a ^ 2) * (t + b ^ 2)) ^ 2 = 0) :
    ∃ s : ℕ, t = (s : ℤ) ^ 2 ∨ t = -((s : ℤ) ^ 2) := by
  by_cases ht : t = 0
  · exact ⟨0, Or.inl (by simp [ht])⟩
  have heven (p : ℕ) (hp : p.Prime) : Even (padicValInt p t) := by
    let _ : Fact p.Prime := ⟨hp⟩
    by_contra hodd
    have hdiff (r : ℤ) (hr : r ≠ 0) : padicValInt p t ≠ padicValInt p (r ^ 2) := by
      intro h
      apply hodd
      rw [h, pow_two, padicValInt.mul hr hr]
      exact ⟨_, rfl⟩
    obtain ⟨da, ua, va, hda, haminus, haplus, hasq, hva⟩ := prime_normalize_pair ht
      (pow_ne_zero 2 ha) (hdiff a ha)
    obtain ⟨db, ub, vb, hdb, hbminus, hbplus, hbsq, hvb⟩ := prime_normalize_pair ht
      (pow_ne_zero 2 hb) (hdiff b hb)
    obtain ⟨dc, uc, vc, hdc, hcminus, hcplus, hcsq, hvc⟩ := prime_normalize_pair ht
      (pow_ne_zero 2 hc) (hdiff c hc)
    have hprod : ((da * db * dc) ^ 2) *
        ((ua * vb * vc) ^ 2 + (ub * va * vc) ^ 2 - (uc * va * vb) ^ 2) = 0 := by
      rw [haminus, haplus, hbminus, hbplus, hcminus, hcplus] at hroot
      linear_combination hroot
    have hint : (ua * vb * vc) ^ 2 + (ub * va * vc) ^ 2 - (uc * va * vb) ^ 2 = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hda hdb) hdc))
    have hzmod : ((ua : ZMod p) * (vb : ZMod p) * (vc : ZMod p)) ^ 2
        + ((ub : ZMod p) * (va : ZMod p) * (vc : ZMod p)) ^ 2
        - ((uc : ZMod p) * (va : ZMod p) * (vb : ZMod p)) ^ 2 = 0 := by
      simpa only [map_add, map_sub, map_mul, map_pow, map_zero, Int.coe_castRingHom] using
        congrArg (Int.castRingHom (ZMod p)) hint
    simp only [mul_pow, hasq, hbsq, hcsq] at hzmod
    have hz : (va : ZMod p) ^ 2 * (vb : ZMod p) ^ 2 * (vc : ZMod p) ^ 2 = 0 := by
      linear_combination hzmod
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hva) (pow_ne_zero 2 hvb)) (pow_ne_zero 2 hvc) hz
  let m := t.natAbs
  let s := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
  have hs : s ^ 2 = m := by
    calc
      s ^ 2 = ∏ p ∈ m.primeFactors, (p ^ (m.factorization p / 2)) ^ 2 :=
        (Finset.prod_pow m.primeFactors 2 _).symm
      _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
        apply Finset.prod_congr rfl
        intro p hp
        have hprime := Nat.prime_of_mem_primeFactors hp
        have h : Even (m.factorization p) := by
          rw [Nat.factorization_def m hprime]
          exact heven p hprime
        obtain ⟨v, hv⟩ := h
        rw [← pow_mul, show m.factorization p / 2 * 2 = m.factorization p by omega]
      _ = m := by
        rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self]
        exact Int.natAbs_ne_zero.mpr ht
  have hsZ : (s : ℤ) ^ 2 = (m : ℤ) := by exact_mod_cast hs
  refine ⟨s, ?_⟩
  by_cases hsign : 0 ≤ t
  · exact Or.inl (hsZ.trans (Int.natAbs_of_nonneg hsign)).symm
  · have hm : (m : ℤ) = -t := by
      change (t.natAbs : ℤ) = -t
      rw [← Int.natAbs_neg t, Int.natAbs_of_nonneg (by omega : 0 ≤ -t)]
    right
    rw [hsZ, hm, neg_neg]

private theorem irreducible_of_no_small_divisors {f : ℤ[X]} (hm : f.Monic)
    (hd : f.natDegree = 6)
    (h : ∀ p : ℤ[X], p.Monic → 0 < p.natDegree → p.natDegree ≤ 3 → ¬ p ∣ f) :
    Irreducible f := by
  refine irreducible_iff.mpr ⟨not_isUnit_of_natDegree_pos f (by omega), ?_⟩
  intro p q heq
  by_contra! hu
  have hp : p ∣ f := ⟨q, heq⟩
  have hq : q ∣ f := ⟨p, heq.trans (mul_comm p q)⟩
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hm.ne_zero (heq.trans (zero_mul q))
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hm.ne_zero (heq.trans (mul_zero p))
  have hpdeg := natDegree_pos_of_not_isUnit_of_dvd_monic hm hu.1 hp
  have hqdeg := natDegree_pos_of_not_isUnit_of_dvd_monic hm hu.2 hq
  have hsum : p.natDegree + q.natDegree = 6 := by rw [← natDegree_mul hp0 hq0, ← heq, hd]
  obtain ⟨g, hg, hpos, hsmall⟩ : ∃ g : ℤ[X], g ∣ f ∧ 0 < g.natDegree ∧ g.natDegree ≤ 3 := by
    by_cases hpSmall : p.natDegree ≤ 3
    · exact ⟨p, hp, hpdeg, hpSmall⟩
    · exact ⟨q, hq, hqdeg, by omega⟩
  obtain ⟨g', hm', hd', hg'⟩ := monic_divisor_of_dvd hm hg
  exact h g' hm' (by rwa [hd']) (by rwa [hd']) hg'

/-- Exclude integer roots at squares and their negatives. -/
def H1 : Prop :=
  ∀ (a b c : ℤ), gcd a (gcd b c) = 1 → 0 < a → 0 < b → 0 < c →
    a ≠ b → b ≠ c → c ≠ a → b * c ≠ a ^ 2 → a * c ≠ b ^ 2 →
    let f (t : ℤ) : ℤ :=
      ((t - a ^ 2) * (t + b ^ 2) * (t + c ^ 2)) ^ 2
      + ((t - b ^ 2) * (t + a ^ 2) * (t + c ^ 2)) ^ 2
      - ((t - c ^ 2) * (t + a ^ 2) * (t + b ^ 2)) ^ 2
    ∀ r : ℕ, f ((r : ℤ) ^ 2) ≠ 0 ∧ f (-((r : ℤ) ^ 2)) ≠ 0

/-- Exclude monic quadratic integral divisors of the auxiliary sextic. -/
def H2 : Prop :=
  ∀ (a b c : ℤ), gcd a (gcd b c) = 1 → 0 < a → 0 < b → 0 < c →
    a ≠ b → b ≠ c → c ≠ a → b * c ≠ a ^ 2 → a * c ≠ b ^ 2 →
    ∀ p : ℤ[X], p.Monic → p.natDegree = 2 → ¬ p ∣ (
      ((X - C (a ^ 2)) * (X + C (b ^ 2)) * (X + C (c ^ 2))) ^ 2
      + ((X - C (b ^ 2)) * (X + C (a ^ 2)) * (X + C (c ^ 2))) ^ 2
      - ((X - C (c ^ 2)) * (X + C (a ^ 2)) * (X + C (b ^ 2))) ^ 2)

/-- Exclude monic cubic integral divisors of the auxiliary sextic. -/
def H3 : Prop :=
  ∀ (a b c : ℤ), gcd a (gcd b c) = 1 → 0 < a → 0 < b → 0 < c →
    a ≠ b → b ≠ c → c ≠ a → b * c ≠ a ^ 2 → a * c ≠ b ^ 2 →
    ∀ p : ℤ[X], p.Monic → p.natDegree = 3 → ¬ p ∣ (
      ((X - C (a ^ 2)) * (X + C (b ^ 2)) * (X + C (c ^ 2))) ^ 2
      + ((X - C (b ^ 2)) * (X + C (a ^ 2)) * (X + C (c ^ 2))) ^ 2
      - ((X - C (c ^ 2)) * (X + C (a ^ 2)) * (X + C (b ^ 2))) ^ 2)

theorem main : H1 → H2 → H3 → type_of% @EulerBrick.cuboidThree := by
  intro hlinear hquadratic hcubic a b c hcop ha hb hc hab hbc hca hbc_sq_a hac_sq_b
  let f : ℤ[X] :=
    ((X - C (a ^ 2)) * (X + C (b ^ 2)) * (X + C (c ^ 2))) ^ 2
    + ((X - C (b ^ 2)) * (X + C (a ^ 2)) * (X + C (c ^ 2))) ^ 2
    - ((X - C (c ^ 2)) * (X + C (a ^ 2)) * (X + C (b ^ 2))) ^ 2
  have ⟨hm, hd⟩ : f.Monic ∧ f.natDegree = 6 := sextic_specs a b c
  apply (cuboid_irreducible_iff_sextic ha hb hc hbc hca).mpr
  apply irreducible_of_no_small_divisors hm hd
  intro p hpMonic hpPos hpSmall
  have hpDeg : p.natDegree = 1 ∨ p.natDegree = 2 ∨ p.natDegree = 3 := by omega
  rcases hpDeg with hpDeg | hpDeg | hpDeg
  · intro hpDvd
    let r : ℤ := -p.coeff 0
    have hroot : p.IsRoot r := by
      rw [hpMonic.eq_X_add_C hpDeg]
      simp [r]
    have hEval : ((r - a ^ 2) * (r + b ^ 2) * (r + c ^ 2)) ^ 2
        + ((r - b ^ 2) * (r + a ^ 2) * (r + c ^ 2)) ^ 2
        - ((r - c ^ 2) * (r + a ^ 2) * (r + b ^ 2)) ^ 2 = 0 := by
      simpa only [f, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C] using
        (hroot.dvd hpDvd).eq_zero
    obtain ⟨s, hs | hs⟩ := signed_square_of_sextic_root ha.ne' hb.ne' hc.ne' hEval
    · exact (hlinear a b c hcop ha hb hc hab hbc hca hbc_sq_a hac_sq_b s).1
        (by simpa only [← hs] using hEval)
    · exact (hlinear a b c hcop ha hb hc hab hbc hca hbc_sq_a hac_sq_b s).2
        (by simpa only [← hs] using hEval)
  · exact hquadratic a b c hcop ha hb hc hab hbc hca hbc_sq_a hac_sq_b p hpMonic hpDeg
  · exact hcubic a b c hcop ha hb hc hab hbc hca hbc_sq_a hac_sq_b p hpMonic hpDeg

end OMA.R_EulerBrick_cuboidThree_R1
