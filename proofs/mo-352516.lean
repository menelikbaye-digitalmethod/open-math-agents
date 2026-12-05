import OMAStatements.S_mo_352516
import Mathlib

namespace MO352516Proof

open Polynomial

section FieldOnly

variable {k : Type} [Field k]

private noncomputable def p1 : Polynomial k := X ^ 2

private noncomputable def p2 : Polynomial k := X ^ 3 + X ^ 2

private noncomputable def R1 : Subalgebra k (Polynomial k) := Algebra.adjoin k {p1}

private noncomputable def R2 : Subalgebra k (Polynomial k) := Algebra.adjoin k {p2}

/-! ### Part 1: `Polynomial k` is free (hence flat) over `Algebra.adjoin k {p}` for monic `p` -/

private lemma aeval_toRingHom_eq_comp (p q : Polynomial k) :
    (Polynomial.aeval p).toRingHom q = q.comp p := by
  change Polynomial.aeval p q = q.comp p
  rw [Polynomial.aeval_def, Polynomial.comp]
  rfl

private lemma natDegree_mul_X_pow_mod {p : Polynomial k}
    {a : Polynomial k} (ha : a ∈ Algebra.adjoin k {p}) (ha0 : a ≠ 0) (i : Fin p.natDegree) :
    (a * X ^ (i : ℕ)).natDegree % p.natDegree = (i : ℕ) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨q, rfl⟩ := ha
  rw [aeval_toRingHom_eq_comp] at ha0 ⊢
  have hdeg_a : (q.comp p).natDegree = q.natDegree * p.natDegree := Polynomial.natDegree_comp
  have hXne : (X ^ (i : ℕ) : Polynomial k) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  rw [Polynomial.natDegree_mul ha0 hXne, hdeg_a, Polynomial.natDegree_X_pow,
    Nat.mul_add_mod_of_lt i.isLt]

private lemma flat_of_monic_adjoin (p : Polynomial k) (hp : p.Monic) (hd : 0 < p.natDegree) :
    Module.Flat ↥(Algebra.adjoin k {p}) (Polynomial k) := by
  let A := Algebra.adjoin k {p}
  let d := p.natDegree
  let eFun : (Fin d → A) →ₗ[A] Polynomial k :=
    { toFun := fun v => ∑ i : Fin d, (v i : Polynomial k) * X ^ (i : ℕ)
      map_add' := fun u v => by
        simp only [Pi.add_apply, Subalgebra.coe_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        change ∑ i : Fin d, ((c : Polynomial k) * (v i : Polynomial k)) * X ^ (i : ℕ) =
          (c : Polynomial k) * ∑ i : Fin d, (v i : Polynomial k) * X ^ (i : ℕ)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring }
  have he_inj : Function.Injective eFun := by
    classical
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hS : (Finset.univ.filter fun i : Fin d => v i ≠ 0).Nonempty := by
      rcases Function.ne_iff.mp hv0 with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i0, hi0_mem, hi0_max⟩ :=
      Finset.exists_max_image (Finset.univ.filter fun i : Fin d => v i ≠ 0)
        (fun i => ((v i : Polynomial k) * X ^ (i : ℕ)).natDegree) hS
    have hi0_ne : (v i0 : Polynomial k) ≠ 0 := by
      intro h0
      exact (Finset.mem_filter.mp hi0_mem).2 (Subtype.ext h0)
    set N := ((v i0 : Polynomial k) * X ^ (i0 : ℕ)).natDegree
    have hcoeff_zero : (eFun v).coeff N = 0 := by rw [hv, Polynomial.coeff_zero]
    have hcoeff_sum : (eFun v).coeff N =
        ∑ i : Fin d, ((v i : Polynomial k) * X ^ (i : ℕ)).coeff N := by
      change (∑ i : Fin d, (v i : Polynomial k) * X ^ (i : ℕ)).coeff N = _
      exact Polynomial.finsetSum_coeff _ _ _
    have hother : ∀ i ∈ Finset.univ, i ≠ i0 →
        ((v i : Polynomial k) * X ^ (i : ℕ)).coeff N = 0 := by
      intro i _ hne
      by_cases hvi : v i = 0
      · simp [hvi]
      · have hi_mem : i ∈ Finset.univ.filter fun j : Fin d => v j ≠ 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩
        have hle : ((v i : Polynomial k) * X ^ (i : ℕ)).natDegree ≤ N := hi0_max i hi_mem
        have hlt : ((v i : Polynomial k) * X ^ (i : ℕ)).natDegree < N := by
          refine lt_of_le_of_ne hle ?_
          intro heq
          have hvi_ne : (v i : Polynomial k) ≠ 0 := fun h0 => hvi (Subtype.ext h0)
          have hm1 := natDegree_mul_X_pow_mod (v i).2 hvi_ne i
          have hm2 := natDegree_mul_X_pow_mod (v i0).2 hi0_ne i0
          rw [heq] at hm1
          have : (i : ℕ) = (i0 : ℕ) := hm1.symm.trans hm2
          exact hne (Fin.ext this)
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    rw [hcoeff_sum, Finset.sum_eq_single i0 hother (fun h => absurd (Finset.mem_univ i0) h)] at hcoeff_zero
    have hterm_ne : (v i0 : Polynomial k) * X ^ (i0 : ℕ) ≠ 0 :=
      mul_ne_zero hi0_ne (pow_ne_zero _ Polynomial.X_ne_zero)
    have hlc : ((v i0 : Polynomial k) * X ^ (i0 : ℕ)).coeff N ≠ 0 := by
      change ((v i0 : Polynomial k) * X ^ (i0 : ℕ)).leadingCoeff ≠ 0
      exact Polynomial.leadingCoeff_ne_zero.mpr hterm_ne
    exact hlc hcoeff_zero
  have he_surj : Function.Surjective eFun := by
    have hlt_mem : ∀ r : Polynomial k, r.natDegree < d → r ∈ LinearMap.range eFun := by
      intro r hr
      refine ⟨fun i => algebraMap k A (r.coeff (i : ℕ)), ?_⟩
      change ∑ i : Fin d, (C (r.coeff (i : ℕ)) : Polynomial k) * X ^ (i : ℕ) = r
      ext m
      rw [Polynomial.finsetSum_coeff]
      by_cases hm : m < d
      · rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp [Polynomial.coeff_C_mul]
        · intro j _ hj
          have hne : m ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · symm
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hr (Nat.le_of_not_lt hm))
        · intro j _
          have hne : m ≠ (j : ℕ) := by omega
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    intro f
    suffices ∀ n : ℕ, ∀ g : Polynomial k, g.natDegree ≤ n → g ∈ LinearMap.range eFun from
      this f.natDegree f le_rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro g hg
      by_cases hgd : g.natDegree < d
      · exact hlt_mem g hgd
      · have hpA : p ∈ A := Algebra.subset_adjoin (Set.mem_singleton p)
        have hp1 : p ≠ 1 := by
          intro h
          rw [h, Polynomial.natDegree_one] at hd
          omega
        set r := g %ₘ p
        set q := g /ₘ p
        have hdiv : r + p * q = g := Polynomial.modByMonic_add_div g p
        have hr_lt : r.natDegree < d := Polynomial.natDegree_modByMonic_lt g hp hp1
        have hr_mem : r ∈ LinearMap.range eFun := hlt_mem r hr_lt
        have hq_mem : q ∈ LinearMap.range eFun := by
          by_cases hq0 : q = 0
          · rw [hq0]
            exact Submodule.zero_mem _
          · have hq_deg : q.natDegree < n := by
              have hdeg_pq : (p * q).natDegree = d + q.natDegree :=
                Polynomial.natDegree_mul hp.ne_zero hq0
              have hdeg_r_lt : r.natDegree < (p * q).natDegree := by omega
              have hdeg_g : g.natDegree = (p * q).natDegree := by
                rw [← hdiv, add_comm]
                exact Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_r_lt
              omega
            exact ih q.natDegree hq_deg q le_rfl
        have hpq_mem : p * q ∈ LinearMap.range eFun := by
          have := Submodule.smul_mem (LinearMap.range eFun) (⟨p, hpA⟩ : A) hq_mem
          simpa [Algebra.smul_def] using this
        rw [← hdiv]
        exact Submodule.add_mem _ hr_mem hpq_mem
  let e : (Fin d → A) ≃ₗ[A] Polynomial k := LinearEquiv.ofBijective eFun ⟨he_inj, he_surj⟩
  have : Module.Free A (Polynomial k) := Module.Free.of_equiv e
  exact inferInstance

private lemma p1_monic : (p1 : Polynomial k).Monic := by
  unfold p1
  exact Polynomial.monic_X_pow 2

private lemma p1_natDegree : (p1 : Polynomial k).natDegree = 2 := by
  unfold p1
  exact Polynomial.natDegree_X_pow 2

private lemma p2_natDegree : (p2 : Polynomial k).natDegree = 3 := by
  unfold p2
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow 3
  · rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow]
    omega

private lemma p2_monic : (p2 : Polynomial k).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, p2_natDegree, p2,
    Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
  simp

private lemma flat_R1 : Module.Flat ↥(R1 (k := k)) (Polynomial k) :=
  flat_of_monic_adjoin p1 p1_monic (by rw [p1_natDegree]; omega)

private lemma flat_R2 : Module.Flat ↥(R2 (k := k)) (Polynomial k) :=
  flat_of_monic_adjoin p2 p2_monic (by rw [p2_natDegree]; omega)

/-! ### Part 2: `R1 ⊓ R2 = ⊥` (helpers without `[CharZero k]`) -/

private noncomputable def evenSubalgebra : Subalgebra k (Polynomial k) where
  carrier := {f : Polynomial k | ∀ n : ℕ, Odd n → f.coeff n = 0}
  mul_mem' {f g} hf hg n hn := by
    change (f * g).coeff n = 0
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j)]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h1 : Odd i
    · rw [hf i h1, zero_mul]
    · have h2 : Odd (n - i) := by
        rw [Nat.not_odd_iff_even] at h1
        rcases h1 with ⟨a, ha⟩
        rcases hn with ⟨b, hb⟩
        refine ⟨b - a, ?_⟩
        omega
      rw [hg (n - i) h2, mul_zero]
  add_mem' {f g} hf hg n hn := by
    change (f + g).coeff n = 0
    rw [Polynomial.coeff_add, hf n hn, hg n hn, add_zero]
  algebraMap_mem' c n hn := by
    change (C c).coeff n = 0
    have hn0 : n ≠ 0 := by
      rcases hn with ⟨m, rfl⟩
      omega
    exact Polynomial.coeff_C_of_ne_zero hn0

private lemma R1_le_evenSubalgebra : (R1 (k := k)) ≤ evenSubalgebra := by
  refine Algebra.adjoin_le ?_
  intro f hf
  rw [Set.mem_singleton_iff] at hf
  subst hf
  intro n hn
  change (X ^ 2 : Polynomial k).coeff n = 0
  rw [Polynomial.coeff_X_pow]
  have hne : n ≠ 2 := by
    rcases hn with ⟨m, rfl⟩
    omega
  simp [hne]

private lemma p2_pow_natDegree (j : ℕ) : ((p2 : Polynomial k) ^ j).natDegree = 3 * j := by
  rw [(p2_monic (k := k)).natDegree_pow, p2_natDegree]
  ring

private lemma p2_pow_coeff_top (j : ℕ) : ((p2 : Polynomial k) ^ j).coeff (3 * j) = 1 := by
  have hm : ((p2 : Polynomial k) ^ j).Monic := (p2_monic (k := k)).pow j
  have hdeg := p2_pow_natDegree (k := k) j
  rw [← hdeg]
  exact hm.coeff_natDegree

private lemma p2_pow_coeff_sub_one (j : ℕ) :
    ((p2 : Polynomial k) ^ (j + 1)).coeff (3 * (j + 1) - 1) = ((j + 1 : ℕ) : k) := by
  induction j with
  | zero =>
    simp only [zero_add, pow_one, mul_one, Nat.reduceSub, Nat.cast_one]
    rw [p2, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
    simp
  | succ j ih =>
    have hmul : (p2 : Polynomial k) ^ (j + 2) =
        (p2 : Polynomial k) ^ (j + 1) * X ^ 3 + (p2 : Polynomial k) ^ (j + 1) * X ^ 2 := by
      rw [pow_succ, p2, mul_add]
    have hidx : 3 * (j + 1 + 1) - 1 = 3 * j + 5 := by omega
    rw [hidx, hmul, Polynomial.coeff_add]
    have h1 : ((p2 : Polynomial k) ^ (j + 1) * X ^ 3).coeff (3 * j + 5) =
        ((p2 : Polynomial k) ^ (j + 1)).coeff (3 * (j + 1) - 1) := by
      have : 3 * j + 5 = (3 * (j + 1) - 1) + 3 := by omega
      rw [this, Polynomial.coeff_mul_X_pow]
    have h2 : ((p2 : Polynomial k) ^ (j + 1) * X ^ 2).coeff (3 * j + 5) =
        ((p2 : Polynomial k) ^ (j + 1)).coeff (3 * (j + 1)) := by
      have : 3 * j + 5 = 3 * (j + 1) + 2 := by omega
      rw [this, Polynomial.coeff_mul_X_pow]
    rw [h1, h2, ih, p2_pow_coeff_top]
    push_cast
    ring

/-! ### Part 3: `Polynomial k` is not flat over `R1 ⊔ R2` -/

private noncomputable def coeffOneZeroSubalgebra : Subalgebra k (Polynomial k) where
  carrier := {f : Polynomial k | f.coeff 1 = 0}
  mul_mem' {f g} hf hg := by
    change (f * g).coeff 1 = 0
    have hf' : f.coeff 1 = 0 := hf
    have hg' : g.coeff 1 = 0 := hg
    rw [Polynomial.mul_coeff_one, hf', hg']
    ring
  add_mem' {f g} hf hg := by
    change (f + g).coeff 1 = 0
    have hf' : f.coeff 1 = 0 := hf
    have hg' : g.coeff 1 = 0 := hg
    rw [Polynomial.coeff_add, hf', hg', add_zero]
  algebraMap_mem' c := by
    change (C c).coeff 1 = 0
    exact Polynomial.coeff_C_of_ne_zero (by omega)

private lemma sup_le_coeffOneZero : (R1 (k := k)) ⊔ R2 ≤ coeffOneZeroSubalgebra := by
  refine sup_le ?_ ?_
  · refine Algebra.adjoin_le ?_
    intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    change (X ^ 2 : Polynomial k).coeff 1 = 0
    rw [Polynomial.coeff_X_pow]
    simp
  · refine Algebra.adjoin_le ?_
    intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    change (X ^ 3 + X ^ 2 : Polynomial k).coeff 1 = 0
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
    simp

private lemma not_flat_of_coeffOneZero (R : Subalgebra k (Polynomial k))
    (hX2 : (X ^ 2 : Polynomial k) ∈ R) (hnegX3 : (-X ^ 3 : Polynomial k) ∈ R)
    (hR : R ≤ coeffOneZeroSubalgebra) :
    ¬ Module.Flat ↥R (Polynomial k) := by
  intro hflat
  let f : Fin 2 → ↥R := ![⟨X ^ 2, hX2⟩, ⟨-X ^ 3, hnegX3⟩]
  let x : Fin 2 → Polynomial k := ![X, 1]
  have hrel : ∑ i : Fin 2, f i • x i = 0 := by
    rw [Fin.sum_univ_two]
    change (X ^ 2 : Polynomial k) * X + (-X ^ 3) * 1 = 0
    ring
  obtain ⟨m, a, y, hx, hfa⟩ :=
    @Module.Flat.isTrivialRelation_of_sum_smul_eq_zero ↥R (Polynomial k) _ _ _ hflat
      (Fin 2) _ f x hrel
  have ha1_coeff0 : ∀ j : Fin m, ((a 1 j : ↥R) : Polynomial k).coeff 0 = 0 := by
    intro j
    have hj := congrArg (Subtype.val : ↥R → Polynomial k) (hfa j)
    rw [Fin.sum_univ_two] at hj
    change (X ^ 2 : Polynomial k) * (a 0 j : Polynomial k) +
        (-X ^ 3) * (a 1 j : Polynomial k) = 0 at hj
    have hmul : (X ^ 2 : Polynomial k) * (a 0 j : Polynomial k) =
        (X ^ 2 : Polynomial k) * (X * (a 1 j : Polynomial k)) := by
      have h1 : (X ^ 2 : Polynomial k) * (a 0 j : Polynomial k) =
          -((-X ^ 3) * (a 1 j : Polynomial k)) := eq_neg_of_add_eq_zero_left hj
      rw [h1]
      ring
    have hX2_ne : (X ^ 2 : Polynomial k) ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
    have heq : (a 0 j : Polynomial k) = X * (a 1 j : Polynomial k) :=
      mul_left_cancel₀ hX2_ne hmul
    have hc1 : (a 0 j : Polynomial k).coeff 1 = 0 := hR (a 0 j).2
    rw [heq, Polynomial.coeff_X_mul] at hc1
    exact hc1
  have h1 : (1 : Polynomial k) = ∑ j : Fin m, (a 1 j : Polynomial k) * y j := by
    have := hx 1
    simpa [x, Algebra.smul_def] using this
  have hc0 := congrArg (fun g : Polynomial k => g.coeff 0) h1
  rw [Polynomial.coeff_one_zero, Polynomial.finsetSum_coeff] at hc0
  have hsum0 : ∑ j : Fin m, ((a 1 j : Polynomial k) * y j).coeff 0 = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Polynomial.mul_coeff_zero, ha1_coeff0 j, zero_mul]
  rw [hsum0] at hc0
  exact one_ne_zero hc0

private lemma not_flat_sup : ¬ Module.Flat ↥((R1 (k := k)) ⊔ R2) (Polynomial k) := by
  have hX2 : (X ^ 2 : Polynomial k) ∈ (R1 (k := k)) ⊔ R2 :=
    (le_sup_left : (R1 (k := k)) ≤ R1 ⊔ R2) (Algebra.subset_adjoin (Set.mem_singleton p1))
  have hX3X2 : (X ^ 3 + X ^ 2 : Polynomial k) ∈ (R1 (k := k)) ⊔ R2 :=
    (le_sup_right : (R2 (k := k)) ≤ R1 ⊔ R2) (Algebra.subset_adjoin (Set.mem_singleton p2))
  have hnegX3 : (-X ^ 3 : Polynomial k) ∈ (R1 (k := k)) ⊔ R2 := by
    have hX3 : (X ^ 3 : Polynomial k) ∈ (R1 (k := k)) ⊔ R2 := by
      have : (X ^ 3 : Polynomial k) = (X ^ 3 + X ^ 2) - X ^ 2 := by ring
      rw [this]
      exact sub_mem hX3X2 hX2
    exact neg_mem hX3
  exact not_flat_of_coeffOneZero (R1 ⊔ R2) hX2 hnegX3 sup_le_coeffOneZero

end FieldOnly

section CharZeroPart

variable {k : Type} [Field k] [CharZero k]

private lemma R1_inf_R2_eq_bot : (R1 (k := k)) ⊓ R2 = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro f hf
  rcases hf with ⟨hf1, hf2⟩
  have heven : ∀ n : ℕ, Odd n → f.coeff n = 0 := R1_le_evenSubalgebra hf1
  rw [R2, Algebra.adjoin_singleton_eq_range_aeval] at hf2
  obtain ⟨q, hq⟩ := hf2
  rw [aeval_toRingHom_eq_comp] at hq
  subst hq
  by_cases hdeg : q.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.C_comp]
    exact Subalgebra.algebraMap_mem ⊥ (q.coeff 0)
  · exfalso
    set m := q.natDegree
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hdeg
    have hq_ne : q ≠ 0 := by
      intro h0
      apply hdeg
      simp [m, h0]
    have hlc : q.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hcomp_sum : q.comp (p2 : Polynomial k) =
        ∑ i ∈ Finset.range (m + 1), C (q.coeff i) * (p2 : Polynomial k) ^ i := by
      nth_rw 1 [Polynomial.as_sum_range_C_mul_X_pow q]
      simp [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, m]
    by_cases hm_odd : Odd m
    · have h3m_odd : Odd (3 * m) := by
        rcases hm_odd with ⟨t, ht⟩
        exact ⟨3 * t + 1, by omega⟩
      have h0 : (q.comp (p2 : Polynomial k)).coeff (3 * m) = 0 := heven (3 * m) h3m_odd
      rw [hcomp_sum, Polynomial.finsetSum_coeff] at h0
      rw [Finset.sum_eq_single m] at h0
      · rw [Polynomial.coeff_C_mul, p2_pow_coeff_top, mul_one] at h0
        exact hlc h0
      · intro i hi hne
        have hilt : i < m := by
          have := Finset.mem_range.mp hi
          omega
        rw [Polynomial.coeff_C_mul]
        have hlt : ((p2 : Polynomial k) ^ i).natDegree < 3 * m := by
          rw [p2_pow_natDegree]
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
      · intro hm_not
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm_not
    · have h3m1_odd : Odd (3 * m - 1) := by
        rw [Nat.not_odd_iff_even] at hm_odd
        rcases hm_odd with ⟨t, ht⟩
        refine ⟨3 * t - 1, ?_⟩
        omega
      have h0 : (q.comp (p2 : Polynomial k)).coeff (3 * m - 1) = 0 := heven (3 * m - 1) h3m1_odd
      rw [hcomp_sum, Polynomial.finsetSum_coeff] at h0
      rw [Finset.sum_eq_single m] at h0
      · obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [Polynomial.coeff_C_mul, hm', p2_pow_coeff_sub_one] at h0
        rw [hm'] at hlc
        have hm_cast : (((m' + 1 : ℕ) : k)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m')
        exact mul_ne_zero hlc hm_cast h0
      · intro i hi hne
        have hilt : i < m := by
          have := Finset.mem_range.mp hi
          omega
        rw [Polynomial.coeff_C_mul]
        have hlt : ((p2 : Polynomial k) ^ i).natDegree < 3 * m - 1 := by
          rw [p2_pow_natDegree]
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
      · intro hm_not
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm_not

end CharZeroPart

end MO352516Proof

theorem OMA.solution : type_of% @OMA.S_mo_352516.main := by
  intro k _ _
  refine ⟨Polynomial k, inferInstance, inferInstance,
    MO352516Proof.R1, MO352516Proof.R2,
    MO352516Proof.R1_inf_R2_eq_bot,
    MO352516Proof.flat_R1,
    MO352516Proof.flat_R2,
    MO352516Proof.not_flat_sup⟩
