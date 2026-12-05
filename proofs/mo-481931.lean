import OMAStatements.S_mo_481931
import Mathlib

-- Problem: mo-481931 (statement written in this run, statements/mo-481931.lean)
-- Credit: @julianibarz

open scoped Pointwise

namespace OMA.Mo481931

lemma log_size {N : ℕ} (hN : 0 < N) :
    (Nat.log 2 N : ℝ) ≤ Real.logb 2 N ∧
      Real.logb 2 N < (Nat.log 2 N : ℝ) + 1 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · apply (Real.le_logb_iff_rpow_le (by norm_num) hn).2
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  · apply (Real.logb_lt_iff_lt_rpow (by norm_num) hn).2
    rw [← Nat.cast_succ, Real.rpow_natCast]
    exact_mod_cast Nat.lt_pow_succ_log_self (b := 2) (by decide) N

-- If all maximal prime powers dividing N were small, N would divide the lcm
-- of the integers up to that bound. Chebyshev bounds the logarithm of this lcm.
lemma large_prime_power {N D : ℕ} (hN : 1 < N) (hD : 0 < D)
    (hbound : Real.log 4 + 4 < (D : ℝ) * Real.log 2) :
    ∃ p : ℕ, p.Prime ∧ Nat.log 2 N ≤ D * p ^ N.factorization p := by
  classical
  let k := Nat.log 2 N
  let m := k / D
  have hN0 : 0 < N := by omega
  have hk : 0 < k := by
    dsimp [k]
    apply Nat.log_pos (by decide : 1 < (2 : ℕ))
    omega
  by_contra! h
  have hdvd : N ∣ Nat.lcmUpto m := by
    apply (Nat.factorization_le_iff_dvd hN0.ne' (Nat.lcmUpto_ne_zero m)).1
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_lcmUpto m hp]
      have hpw : p ^ N.factorization p ≤ m :=
        (Nat.le_div_iff_mul_le hD).2 (by simpa [mul_comm] using (h p hp).le)
      have hm : m ≠ 0 := (lt_of_lt_of_le (pow_pos hp.pos _) hpw).ne'
      exact (Nat.le_log_iff_pow_le hp.one_lt hm).2 hpw
    · have hz : N.factorization p = 0 := by
        exact Nat.factorization_eq_zero_of_not_prime N hp
      rw [hz]
      exact Nat.zero_le _
  have hmle : D * m ≤ k := by
    dsimp [m]
    simpa [mul_comm] using Nat.div_mul_le_self k D
  have hlog : Real.log (N : ℝ) ≤ Real.log (Nat.lcmUpto m : ℝ) :=
    Real.log_le_log (by exact_mod_cast hN0)
      (by exact_mod_cast Nat.le_of_dvd (Nat.lcmUpto_pos m) hdvd)
  have hpsi := Chebyshev.psi_le_const_mul_self (x := (m : ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at hpsi
  have hlog2 := (log_size hN0).1
  change (k : ℝ) ≤ Real.logb 2 N at hlog2
  rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hlog2
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hkle : ((D : ℝ) * m) ≤ k := by exact_mod_cast hmle
  have hpl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkl : 0 < (k : ℝ) := by exact_mod_cast hk
  rcases hm0.eq_or_lt with he | he
  · rw [← he, mul_zero] at hpsi
    nlinarith [mul_pos hkl hpl]
  · nlinarith [mul_pos (sub_pos.mpr hbound) he, mul_nonneg (sub_nonneg.mpr hkle) hpl.le]

lemma log_error {N : ℕ} (hN : 3 ≤ N) :
    |(Nat.log 2 N : ℝ) - Real.logb 2 N| ≤
      (Real.log (Real.log 3))⁻¹ * Real.log (Real.log N) := by
  have hN0 : 0 < N := by omega
  obtain ⟨hle, hlt⟩ := log_size hN0
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  have h3 : (1 : ℝ) < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).2
    (Real.exp_one_lt_d9.trans (by norm_num))
  have hc : 0 < Real.log (Real.log 3) := Real.log_pos h3
  have hlog : Real.log (Real.log 3) ≤ Real.log (Real.log (N : ℝ)) :=
    Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hh := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hc.le)
  rw [inv_mul_cancel₀ hc.ne'] at hh
  linarith

lemma card_range_le {α β : Type*} [Finite α] (f : α → β) :
    (Set.range f).ncard ≤ Nat.card α := by
  rw [← Set.image_univ, ← Set.ncard_univ]
  exact Set.ncard_image_le

lemma mul_eq_range {G : Type*} [Group G] (S T : Set G) :
    S * T = Set.range (fun z : S × T => (z.1 : G) * (z.2 : G)) := by
  ext x
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨a, a.property, b, b.property, rfl⟩

lemma mul_card_le {G : Type*} [Group G] [Finite G] (S T : Set G) :
    (S * T).ncard ≤ S.ncard * T.ncard := by
  rw [mul_eq_range]
  simpa [Nat.card_prod, Set.ncard] using
    card_range_le (fun z : S × T => (z.1 : G) * (z.2 : G))

lemma mul_card_eq {G : Type*} [Group G] (S T : Set G)
    (h : S.PairwiseDisjoint (fun s => s • T)) :
    (S * T).ncard = S.ncard * T.ncard := by
  rw [mul_eq_range]
  have hi : Function.Injective (fun z : S × T => (z.1 : G) * (z.2 : G)) := by
    intro x y he
    have hb : (x.1 : G) = y.1 := by
      by_contra hne
      exact Set.disjoint_left.mp (h x.1.property y.1.property hne)
        (Set.mem_smul_set.mpr ⟨x.2, x.2.property, rfl⟩)
        (Set.mem_smul_set.mpr ⟨y.2, y.2.property, he.symm⟩)
    have ha : (x.2 : G) = y.2 :=
      mul_left_cancel (show (x.1 : G) * x.2 = (x.1 : G) * y.2 by simpa only [hb] using he)
    exact Prod.ext (Subtype.ext hb) (Subtype.ext ha)
  simpa [Nat.card_prod, Set.ncard] using Set.ncard_range_of_injective hi

-- A maximal disjoint packing covers the group after enlarging A to A * A⁻¹.
lemma packing {G : Type*} [Group G] [Finite G] (A : Set G) (hA : A.Nonempty) :
    ∃ B : Set G, B.PairwiseDisjoint (fun b => b • A) ∧
      Nat.card G ≤ B.ncard * (A * A⁻¹).ncard := by
  classical
  let setFintype := Fintype.ofFinite (Set G)
  let candidates := Finset.univ.filter (fun B : Set G => B.PairwiseDisjoint (fun b => b • A))
  have hc : ∀ B : Set G, B ∈ candidates ↔ B.PairwiseDisjoint (fun b => b • A) := by
    simp [candidates]
  have hnon : candidates.Nonempty := ⟨∅, (hc ∅).2 (by simp)⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image candidates Set.ncard hnon
  have hd := (hc B).1 hB
  refine ⟨B, hd, ?_⟩
  have hcover : B * (A * A⁻¹) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_contra hx
    have hex : ∀ {b a a' : G}, b ∈ B → a ∈ A → a' ∈ A →
        x * a = b * a' → x ∈ B * (A * A⁻¹) := by
      intro b a a' hb ha ha' he
      refine Set.mem_mul.mpr ⟨b, hb, a' * a⁻¹, ?_, ?_⟩
      · exact Set.mem_mul.mpr ⟨a', ha', a⁻¹, by simpa, rfl⟩
      · rw [← mul_assoc, ← he, mul_inv_cancel_right]
    have hxB : x ∉ B := by
      intro hxb
      obtain ⟨a, ha⟩ := hA
      exact hx (hex hxb ha ha rfl)
    have hi : (insert x B).PairwiseDisjoint (fun b => b • A) := by
      apply hd.insert
      intro b hb hne
      apply Set.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨a, ha, hea⟩ := Set.mem_smul_set.mp hz
      obtain ⟨a', ha', hea'⟩ := Set.mem_smul_set.mp hz'
      exact hx (hex hb ha ha' (hea.trans hea'.symm))
    have hlt : B.ncard < (insert x B).ncard := Set.ncard_lt_ncard (Set.ssubset_insert hxB)
    exact hlt.not_ge (hmax _ ((hc _).2 hi))
  have hm := mul_card_le B (A * A⁻¹)
  rwa [hcover, Set.ncard_univ] at hm

lemma approx_of_diff {G : Type*} [Group G] [Finite G] {A : Set G} {D : ℕ}
    (hD : 0 < D) (hA : A.Nonempty) (hdiff : (A * A⁻¹).ncard ≤ D * A.ncard) :
    OMA.S_mo_481931.IsApproxTiling (1 - (D : ℝ)⁻¹) A := by
  obtain ⟨B, hdis, hcover⟩ := packing A hA
  refine ⟨B, hdis, ?_⟩
  rw [sub_sub_cancel, mul_card_eq B A hdis, inv_mul_eq_div, div_le_iff₀ (by exact_mod_cast hD)]
  exact_mod_cast (show Nat.card G ≤ (B.ncard * A.ncard) * D from
    hcover.trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_left B.ncard hdiff))

lemma mem_diff {G : Type*} [Group G] {A : Set G} {x : G} :
    x ∈ A * A⁻¹ ↔ ∃ a ∈ A, ∃ b ∈ A, a * b⁻¹ = x := by
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b⁻¹, hb, by rw [inv_inv]⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Set.mem_mul.mpr ⟨a, ha, b⁻¹, by simpa, rfl⟩

lemma coset_range {G ι : Type*} [Group G] (H : Subgroup G) (f : ι → G) :
    (QuotientGroup.mk : G → G ⧸ H) ⁻¹' Set.range (fun i => QuotientGroup.mk (f i)) =
      Set.range (fun z : ι × H => f z.1 * (z.2 : G)) := by
  ext x
  constructor
  · rintro ⟨i, hi⟩
    have hh : (f i)⁻¹ * x ∈ H := QuotientGroup.eq.mp hi
    exact ⟨(i, ⟨(f i)⁻¹ * x, hh⟩), by simp⟩
  · rintro ⟨⟨i, h⟩, rfl⟩
    exact ⟨i, QuotientGroup.eq.mpr (by simp [h.property])⟩

lemma coset_mul_injective {G ι : Type*} [Group G] {H : Subgroup G} {f : ι → G}
    (hf : Function.Injective (fun i => (QuotientGroup.mk (f i) : G ⧸ H))) :
    Function.Injective (fun z : ι × H => f z.1 * (z.2 : G)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ he
  have hqa : (QuotientGroup.mk (f i) : G ⧸ H) = QuotientGroup.mk (f i * a) :=
    QuotientGroup.eq.mpr (by simp [a.property])
  have hqb : (QuotientGroup.mk (f j) : G ⧸ H) = QuotientGroup.mk (f j * b) :=
    QuotientGroup.eq.mpr (by simp [b.property])
  change f i * (a : G) = f j * (b : G) at he
  have hij : i = j := hf (hqa.trans ((congrArg QuotientGroup.mk he).trans hqb.symm))
  subst j
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))

lemma coset_preimage_le {G ι : Type*} [Group G] [Finite G] [Finite ι]
    (H : Subgroup G) (f : ι → G ⧸ H) :
    ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' Set.range f).ncard ≤ Nat.card ι * Nat.card H := by
  classical
  let r : ι → G := fun i => (f i).out
  have hr : (fun i => (QuotientGroup.mk (r i) : G ⧸ H)) = f :=
    funext fun i => Quotient.out_eq (f i)
  rw [← hr, coset_range, ← Nat.card_prod]
  exact card_range_le _

lemma coset_preimage_eq {G ι : Type*} [Group G]
    (H : Subgroup G) (f : ι → G ⧸ H) (hf : Function.Injective f) :
    ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' Set.range f).ncard = Nat.card ι * Nat.card H := by
  classical
  let r : ι → G := fun i => (f i).out
  have hr : (fun i => (QuotientGroup.mk (r i) : G ⧸ H)) = f :=
    funext fun i => Quotient.out_eq (f i)
  rw [← hr, coset_range, ← Nat.card_prod]
  apply Set.ncard_range_of_injective
  exact coset_mul_injective (hr ▸ hf)

lemma coset_count {k h : ℕ} (hk : 0 < k) (hh : 0 < h) (hhk : h ≤ k) :
    let t := (k - 1) / h + 1
    k ≤ t * h ∧ t * h ≤ 2 * k ∧ (∀ q, k ≤ q * h → t ≤ q) := by
  dsimp
  have hdm := Nat.div_add_mod (k - 1) h
  rw [mul_comm h ((k - 1) / h)] at hdm
  have hml := Nat.mod_lt (k - 1) hh
  have hd := Nat.div_mul_le_self (k - 1) h
  rw [Nat.add_mul, one_mul]
  refine ⟨by omega, by omega, ?_⟩
  intro q hq
  have ht : (k - 1) / h < q := (Nat.div_lt_iff_lt_mul hh).2 (by omega)
  omega

-- A bounded number of left cosets gives a bounded number of double translates
-- of the subgroup in the difference set.
lemma small_subgroup_tile {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    {k D : ℕ} (hk : 0 < k) (hkG : k ≤ Nat.card G)
    (hH : Nat.card H ≤ k) (hD : k ≤ D * Nat.card H) :
    ∃ A : Set G, A.ncard = k ∧ (A * A⁻¹).ncard ≤ (2 * D) * k := by
  classical
  let h := Nat.card H
  let t := (k - 1) / h + 1
  have hpos : 0 < h := Nat.card_pos
  have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  obtain ⟨ht1, ht2, ht3⟩ := coset_count hk hpos hH
  let e := Fin.castLEEmb (ht3 _ (hcard ▸ hkG))
  let f : Fin t → G ⧸ H := (Finite.equivFin (G ⧸ H)).symm ∘ e
  have hf : Function.Injective f := (Finite.equivFin (G ⧸ H)).symm.injective.comp e.injective
  let r : Fin t → G := fun i => (f i).out
  have hr : (fun i => (QuotientGroup.mk (r i) : G ⧸ H)) = f :=
    funext fun i => Quotient.out_eq (f i)
  let T : Set G := Set.range (fun z : Fin t × H => r z.1 * (z.2 : G))
  have hT : T.ncard = t * h := by
    unfold T
    rw [Set.ncard_range_of_injective (coset_mul_injective (hr ▸ hf)), Nat.card_prod, Nat.card_fin]
  obtain ⟨A, hAT, hA⟩ := Set.exists_subset_card_eq (hT ▸ ht1)
  refine ⟨A, hA, ?_⟩
  let d : Fin t × H × Fin t → G := fun z => r z.1 * (z.2.1 : G) * (r z.2.2)⁻¹
  have hsub : A * A⁻¹ ⊆ Set.range d := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_diff.mp hx
    obtain ⟨⟨i, u⟩, rfl⟩ := hAT ha
    obtain ⟨⟨j, v⟩, rfl⟩ := hAT hb
    exact ⟨(i, u * v⁻¹, j), by simp [d, mul_assoc]⟩
  have hbound := (Set.ncard_mono hsub).trans (card_range_le d)
  simp only [Nat.card_prod, Nat.card_fin] at hbound
  calc
    _ ≤ t * (h * t) := hbound
    _ = t * (t * h) := by rw [mul_comm h t]
    _ ≤ D * (2 * k) := Nat.mul_le_mul (ht3 _ hD) ht2
    _ = (2 * D) * k := by ring

-- Lift consecutive powers from the quotient. Their differences lie in an
-- interval of exponents of at most twice the length.
lemma cyclic_quotient_tile {G : Type*} [Group G] [Finite G] (H : Subgroup G) [H.Normal]
    {k : ℕ} (hk : 0 < k) (hH : Nat.card H ≤ k)
    (g : G ⧸ H) (hg : k ≤ orderOf g * Nat.card H) :
    ∃ A : Set G, A.ncard = k ∧ (A * A⁻¹).ncard ≤ 4 * k := by
  classical
  let h := Nat.card H
  let t := (k - 1) / h + 1
  have hpos : 0 < h := Nat.card_pos
  obtain ⟨ht1, ht2, ht3⟩ := coset_count hk hpos hH
  let q := QuotientGroup.mk' H
  let f : Fin t → G ⧸ H := fun i => g ^ (i : ℕ)
  have hf : Function.Injective f := by
    intro i j hij
    exact Fin.ext (pow_injOn_Iio_orderOf
      (i.isLt.trans_le (ht3 _ hg)) (j.isLt.trans_le (ht3 _ hg)) hij)
  let T : Set G := q ⁻¹' Set.range f
  have hT : T.ncard = t * h := by
    change ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' Set.range f).ncard = _
    rw [coset_preimage_eq H f hf, Nat.card_fin]
  obtain ⟨A, hAT, hA⟩ := Set.exists_subset_card_eq (hT ▸ ht1)
  refine ⟨A, hA, ?_⟩
  let d : Fin (2 * t) → G ⧸ H := fun z => g ^ ((z : ℕ) - (t : ℤ))
  have hsub : A * A⁻¹ ⊆ q ⁻¹' Set.range d := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_diff.mp hx
    obtain ⟨i, hi⟩ := hAT ha
    obtain ⟨j, hj⟩ := hAT hb
    let w : ℤ := (i : ℕ) - (j : ℕ) + (t : ℤ)
    have hi' := i.isLt
    have hj' := j.isLt
    have hw : 0 ≤ w := by dsimp [w]; omega
    have hwt : w.toNat < 2 * t := by dsimp [w]; omega
    refine ⟨⟨w.toNat, hwt⟩, ?_⟩
    change g ^ ((w.toNat : ℤ) - (t : ℤ)) = q (a * b⁻¹)
    change g ^ (i : ℕ) = q a at hi
    change g ^ (j : ℕ) = q b at hj
    rw [map_mul, map_inv, ← hi, ← hj, ← zpow_natCast, ← zpow_natCast, ← zpow_sub]
    congr 1
    rw [Int.toNat_of_nonneg hw]
    dsimp [w]
    omega
  have hbound := (Set.ncard_mono hsub).trans (coset_preimage_le H d)
  rw [Nat.card_fin] at hbound
  calc
    _ ≤ (2 * t) * h := hbound
    _ = 2 * (t * h) := mul_assoc _ _ _
    _ ≤ 2 * (2 * k) := Nat.mul_le_mul_left 2 ht2
    _ = 4 * k := by ring

lemma tile_of_prime_power {G : Type*} [Group G] [Finite G] {p k D : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hkG : k ≤ Nat.card G)
    (hD : k ≤ D * p ^ (Nat.card G).factorization p) :
    ∃ A : Set G, A.ncard = k ∧ (A * A⁻¹).ncard ≤ (2 * D + 4) * k := by
  classical
  let primeFact : Fact p.Prime := ⟨hp⟩
  let e := (Nat.card G).factorization p
  have hG : 0 < Nat.card G := Nat.card_pos
  by_cases hlarge : p ^ e ≤ k
  · have hdvd : p ^ e ∣ Nat.card G :=
      (hp.pow_dvd_iff_le_factorization hG.ne').2 (le_refl e)
    obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime p hdvd
    obtain ⟨A, hA, hd⟩ := small_subgroup_tile H hk hkG (hH ▸ hlarge) (hH ▸ hD)
    exact ⟨A, hA, hd.trans (Nat.mul_le_mul_right k (by omega))⟩
  · -- The two consecutive subgroup orders around k give an index-p quotient.
    let a := Nat.log p k
    have hak : p ^ a ≤ k := Nat.pow_log_le_self p hk.ne'
    have hkap : k ≤ p ^ (a + 1) := (Nat.lt_pow_succ_log_self hp.one_lt k).le
    have hae : a + 1 ≤ e := by
      by_contra! h
      exact hlarge ((Nat.pow_le_pow_right hp.pos (by omega : e ≤ a)).trans hak)
    have hdvd : p ^ (a + 1) ∣ Nat.card G :=
      (hp.pow_dvd_iff_le_factorization hG.ne').2 hae
    obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime p hdvd
    have hdvd' : p ^ a ∣ Nat.card K := by
      rw [hK, pow_succ]
      exact dvd_mul_right _ _
    obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime p hdvd'
    have hidxmul := H.index_mul_card
    rw [hH, hK, pow_succ'] at hidxmul
    have hidx : H.index = p := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hidxmul
    have hmin : (Nat.card K).minFac = p := by
      rw [hK]
      have hne : p ^ (a + 1) ≠ 1 := (one_lt_pow₀ hp.one_lt (by omega)).ne'
      have hprime := Nat.minFac_prime hne
      exact (Nat.prime_dvd_prime_iff_eq hprime hp).mp
        (hprime.dvd_of_dvd_pow (Nat.minFac_dvd _))
    let normalH : H.Normal := Subgroup.normal_of_index_eq_minFac_card (hidx.trans hmin.symm)
    have hqcard : Nat.card (K ⧸ H) = p := H.index_eq_card.symm.trans hidx
    let quotientFintype : Fintype (K ⧸ H) := Fintype.ofFinite _
    have hqcard' : Fintype.card (K ⧸ H) = p := by
      rwa [← Nat.card_eq_fintype_card]
    have hqdvd : p ∣ Fintype.card (K ⧸ H) := by rw [hqcard']
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hqdvd
    have hgk : k ≤ orderOf g * Nat.card H := by
      rw [hg, hH, ← pow_succ']
      exact hkap
    obtain ⟨A, hA, hd⟩ := cyclic_quotient_tile H hk (hH ▸ hak) g hgk
    let A' : Set G := Subtype.val '' A
    have hsub : A' * A'⁻¹ ⊆ Subtype.val '' (A * A⁻¹) := by
      intro x hx
      obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := mem_diff.mp hx
      obtain ⟨b₁, hb₁, rfl⟩ := ha₁
      obtain ⟨b₂, hb₂, rfl⟩ := ha₂
      exact ⟨b₁ * b₂⁻¹, mem_diff.mpr ⟨b₁, hb₁, b₂, hb₂, rfl⟩, rfl⟩
    have hd' := Set.ncard_mono hsub
    rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hd'
    refine ⟨A', (Set.ncard_image_of_injective _ Subtype.val_injective).trans hA, ?_⟩
    exact hd'.trans (hd.trans (Nat.mul_le_mul_right k (by omega)))

end OMA.Mo481931

theorem OMA.solution : type_of% @OMA.S_mo_481931.main := by
  classical
  intro ι G instGroup instFinite hG
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨D, hD⟩ := exists_nat_gt ((Real.log 4 + 4) / Real.log 2)
  have hbound := (div_lt_iff₀ hlog2).mp hD
  have hDpos : 0 < D := by
    by_contra! h
    have hz : D = 0 := by omega
    rw [hz, Nat.cast_zero, zero_mul] at hbound
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
  let E := 2 * D + 4
  have hEone : 1 ≤ E := by dsimp [E]; omega
  have hEpos : 0 < E := by omega
  have hEreal : (0 : ℝ) < E := by exact_mod_cast hEpos
  refine ⟨1 - (E : ℝ)⁻¹, ?_, sub_lt_self _ (inv_pos.mpr hEreal),
    (Real.log (Real.log 3))⁻¹, ?_⟩
  · rw [sub_nonneg, inv_eq_one_div, div_le_iff₀ hEreal, one_mul]
    exact_mod_cast hEone
  · intro i
    let N := Nat.card (G i)
    have hn : 3 ≤ N := hG i
    let k := Nat.log 2 N
    have hk : 0 < k := Nat.log_pos (by decide) (by omega)
    have hkN : k ≤ N := (Nat.log_lt_self 2 (by omega : N ≠ 0)).le
    obtain ⟨p, hp, hd⟩ := OMA.Mo481931.large_prime_power (by omega : 1 < N) hDpos hbound
    obtain ⟨A, hA, hdiff⟩ := OMA.Mo481931.tile_of_prime_power hp hk hkN hd
    have hAne : A.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, Set.ncard_empty] at hA
      omega
    refine ⟨A, OMA.Mo481931.approx_of_diff hEpos hAne (hA.symm ▸ hdiff), ?_⟩
    rw [hA]
    exact OMA.Mo481931.log_error hn
