import OMAStatements.S_mo_264161
import Mathlib

open OMA.S_mo_264161

private lemma part1 (n t : ℕ) (hn : 13 ≤ n) (_ht1 : 1 ≤ t) (_ht2 : t ≤ n / 2)
    (B : Finset (ZMod n)ˣ) (hB : Avoids n t B)
    (q L : ℕ) (hq : 2 ≤ q) (hcop : q.Coprime n) (hqL : q ^ L ≤ t) :
    (L + 1) * B.card ≤ n.totient := by
  have : NeZero n := ⟨by omega⟩
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime q hcop
  have hu : (u : ZMod n) = (q : ZMod n) := ZMod.coe_unitOfCoprime q hcop
  let f : Fin (L + 1) × {b // b ∈ B} → (ZMod n)ˣ := fun ⟨j, b⟩ => u ^ (j : ℕ) * b.1
  have hinj : Function.Injective f := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    dsimp only [f] at h
    have hij : i = j := by
      by_contra hne
      have aux : ∀ (x y : Fin (L + 1)) (c d : {b // b ∈ B}),
          x < y → u ^ (x : ℕ) * c.1 = u ^ (y : ℕ) * d.1 → False := by
        intro x y c d hxy heq
        have hpow : u ^ (y : ℕ) = u ^ (x : ℕ) * u ^ ((y : ℕ) - (x : ℕ)) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hxy)]
        rw [hpow, mul_assoc] at heq
        have hcd : c.1 = u ^ ((y : ℕ) - (x : ℕ)) * d.1 := mul_left_cancel heq
        have hval : (c.1 : ZMod n) =
            ((q ^ ((y : ℕ) - (x : ℕ)) : ℕ) : ZMod n) * (d.1 : ZMod n) := by
          have h1 := congrArg Units.val hcd
          simpa [Units.val_mul, Units.val_pow_eq_pow_val, hu, Nat.cast_pow] using h1
        have hd1 : 1 ≤ (y : ℕ) - (x : ℕ) := by omega
        have hdL : (y : ℕ) - (x : ℕ) ≤ L := by omega
        have hr1 : 2 ≤ q ^ ((y : ℕ) - (x : ℕ)) :=
          le_trans hq (by simpa using Nat.pow_le_pow_right (by omega : 0 < q) hd1)
        have hr2 : q ^ ((y : ℕ) - (x : ℕ)) ≤ t :=
          le_trans (Nat.pow_le_pow_right (by omega : 0 < q) hdL) hqL
        exact hB c.1 c.2 d.1 d.2 (q ^ ((y : ℕ) - (x : ℕ))) hr1 hr2 hval
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact aux i j a b hlt h
      · exact aux j i b a hgt h.symm
    subst hij
    have hab : a.1 = b.1 := mul_left_cancel h
    exact Prod.ext rfl (Subtype.ext hab)
  have hcard := Fintype.card_le_of_injective f hinj
  simpa [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, ZMod.card_units_eq_totient]
    using hcard

private lemma odd_le_totient_sq : ∀ m : ℕ, m % 2 = 1 → m ≤ m.totient ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hodd
    by_cases hm1 : m = 1
    · subst hm1; norm_num
    · have hm0 : m ≠ 0 := by omega
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ m := Nat.minFac_dvd m
      have hp3 : 3 ≤ p := by
        have hp2 := hp.two_le
        have hne2 : p ≠ 2 := by
          intro h2
          rw [h2] at hpdvd
          omega
        omega
      let e := m.factorization p
      have he1 : 1 ≤ e :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (Nat.support_factorization m ▸ Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hm0⟩))
      let a := p ^ e
      have hadvd : a ∣ m := Nat.ordProj_dvd m p
      let b := m / a
      have hab : a * b = m := Nat.mul_div_cancel' hadvd
      have hndvd : ¬ p ∣ b := by
        intro hpb
        have hpe1 : p ^ (e + 1) ∣ m := by
          rw [pow_succ, ← hab]
          exact mul_dvd_mul_left a hpb
        have hle := (hp.pow_dvd_iff_le_factorization hm0).mp hpe1
        omega
      have hcop : a.Coprime b := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
      have hb_odd : b % 2 = 1 := by
        have h2ndvd : ¬ 2 ∣ b := fun h2b => by
          have h2m : 2 ∣ m := dvd_trans h2b ⟨a, by rw [mul_comm]; exact hab.symm⟩
          omega
        omega
      have ha_ge : 3 ≤ a := by
        have : p ≤ p ^ e := by simpa using Nat.pow_le_pow_right hp.pos he1
        exact le_trans hp3 this
      have hb_lt : b < m := by
        have hb_pos : 0 < b := Nat.pos_of_ne_zero fun hb0 => by
          rw [hb0, mul_zero] at hab
          exact hm0 hab.symm
        nlinarith
      have ih_b : b ≤ b.totient ^ 2 := ih b hb_lt hb_odd
      have ha_le : a ≤ a.totient ^ 2 := by
        have htot : a.totient = p ^ (e - 1) * (p - 1) :=
          Nat.totient_prime_pow hp (by omega)
        rw [htot, mul_pow, ← pow_mul]
        have h1 : p ^ (e - 1) ≤ p ^ ((e - 1) * 2) :=
          Nat.pow_le_pow_right hp.pos (by omega)
        have h2 : p ≤ (p - 1) ^ 2 := by
          have hsub : p = (p - 1) + 1 := by omega
          have hq : 2 ≤ p - 1 := by omega
          nlinarith
        calc
          a = p ^ e := rfl
          _ = p ^ (e - 1 + 1) := by congr 1; omega
          _ = p ^ (e - 1) * p := pow_succ p (e - 1)
          _ ≤ p ^ ((e - 1) * 2) * (p - 1) ^ 2 := Nat.mul_le_mul h1 h2
      calc
        m = a * b := hab.symm
        _ ≤ a.totient ^ 2 * b.totient ^ 2 := Nat.mul_le_mul ha_le ih_b
        _ = (a.totient * b.totient) ^ 2 := (mul_pow _ _ 2).symm
        _ = (a * b).totient ^ 2 := by rw [Nat.totient_mul hcop]
        _ = m.totient ^ 2 := by rw [hab]

private lemma nat_le_two_mul_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · let e := n.factorization 2
    let a := 2 ^ e
    have hadvd : a ∣ n := Nat.ordProj_dvd n 2
    let b := n / a
    have hab : a * b = n := Nat.mul_div_cancel' hadvd
    have hndvd : ¬ 2 ∣ b := by
      intro h2b
      have h2e1 : 2 ^ (e + 1) ∣ n := by
        rw [pow_succ, ← hab]
        exact mul_dvd_mul_left a h2b
      have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp h2e1
      omega
    have hcop : a.Coprime b := (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd).pow_left e
    have hb_odd : b % 2 = 1 := by omega
    have hb_le : b ≤ b.totient ^ 2 := odd_le_totient_sq b hb_odd
    have ha_le : a ≤ 2 * a.totient ^ 2 := by
      change 2 ^ e ≤ 2 * (2 ^ e).totient ^ 2
      rcases Nat.eq_zero_or_pos e with he0 | hepos
      · rw [he0]; norm_num
      · rw [Nat.totient_prime_pow Nat.prime_two hepos]
        simp only [Nat.reduceSub, mul_one, ← pow_mul]
        have hle : 2 ^ e ≤ 2 ^ (1 + (e - 1) * 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        simpa [pow_add] using hle
    calc
      n = a * b := hab.symm
      _ ≤ (2 * a.totient ^ 2) * b.totient ^ 2 := Nat.mul_le_mul ha_le hb_le
      _ = 2 * (a.totient * b.totient) ^ 2 := by ring
      _ = 2 * (a * b).totient ^ 2 := by rw [Nat.totient_mul hcop]
      _ = 2 * n.totient ^ 2 := by rw [hab]

private lemma sum_smooth_le_prod_geom (M : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ P), (m : ℝ)⁻¹ ≤
      ∏ p ∈ P, ∑ k ∈ Finset.range (M + 1), ((p : ℝ)⁻¹) ^ k := by
  induction P using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ ∅) ⊆ {1} := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      have hm0 : m ≠ 0 := by omega
      have hemp : m.primeFactors = ∅ := Finset.subset_empty.mp hm.2
      have hm1 : m = 1 := by
        have hprod := Nat.prod_factorization_pow_eq_self hm0
        rw [Finsupp.prod, Nat.support_factorization, hemp, Finset.prod_empty] at hprod
        exact hprod.symm
      simp [hm1]
    calc
      ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ ∅), (m : ℝ)⁻¹
          ≤ ∑ m ∈ ({1} : Finset ℕ), (m : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  | @insert p P hpP ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hih := ih (fun q hq => hP q (Finset.mem_insert_of_mem hq))
    set S1 := (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ insert p P)
    set S0 := (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ P)
    let g : ℕ → ℕ × ℕ := fun m => (m.factorization p, m / p ^ m.factorization p)
    have hmul : ∀ m ∈ S1, p ^ (g m).1 * (g m).2 = m := fun m _ =>
      Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
    have hmaps : ∀ m ∈ S1, g m ∈ Finset.range (M + 1) ×ˢ S0 := by
      intro m hm
      have hm_icc := (Finset.mem_filter.mp hm).1
      have hm_sub := (Finset.mem_filter.mp hm).2
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm_icc).1
      have hmM : m ≤ M := (Finset.mem_Icc.mp hm_icc).2
      have hm0 : m ≠ 0 := by omega
      have hadvd : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
      have hk_lt : m.factorization p < M + 1 := by
        have h1 : m.factorization p < p ^ m.factorization p := Nat.lt_pow_self hp.one_lt
        have h2 : p ^ m.factorization p ≤ m := Nat.le_of_dvd (by omega) hadvd
        omega
      have hgm_eq : p ^ (g m).1 * (g m).2 = m := hmul m hm
      have hb_ne0 : (g m).2 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hgm_eq
        exact hm0 hgm_eq.symm
      have hb_leM : (g m).2 ≤ M := le_trans (Nat.div_le_self m _) hmM
      have hb_ndvd : ¬ p ∣ (g m).2 := by
        intro hpb
        have hpe1 : p ^ (g m).1 * p ∣ p ^ (g m).1 * (g m).2 := mul_dvd_mul_left _ hpb
        rw [← pow_succ, hgm_eq] at hpe1
        have hle : m.factorization p + 1 ≤ m.factorization p :=
          (hp.pow_dvd_iff_le_factorization hm0).mp hpe1
        omega
      have hb_sub : (g m).2.primeFactors ⊆ P := by
        intro q hq
        have ⟨hqpr, hqdvd, _⟩ := Nat.mem_primeFactors.mp hq
        have hqm : q ∣ m := dvd_trans hqdvd ⟨p ^ (g m).1, by rw [mul_comm]; exact hgm_eq.symm⟩
        have hqins : q ∈ insert p P := hm_sub (Nat.mem_primeFactors.mpr ⟨hqpr, hqm, hm0⟩)
        rcases Finset.mem_insert.mp hqins with rfl | hqP
        · exact absurd hqdvd hb_ndvd
        · exact hqP
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk_lt, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hb_leM⟩, hb_sub⟩
    have hinj : Set.InjOn g S1 := by
      intro m₁ hm₁ m₂ hm₂ heq
      rw [← hmul m₁ hm₁, ← hmul m₂ hm₂, heq]
    have himg_sub : S1.image g ⊆ Finset.range (M + 1) ×ˢ S0 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
      exact hmaps m hm
    rw [Finset.prod_insert hpP]
    calc
      ∑ m ∈ S1, (m : ℝ)⁻¹
          = ∑ m ∈ S1, ((p : ℝ)⁻¹) ^ (g m).1 * ((g m).2 : ℝ)⁻¹ := by
            refine Finset.sum_congr rfl fun m hm => ?_
            have hcast : (m : ℝ) = (p : ℝ) ^ (g m).1 * ((g m).2 : ℝ) := by
              exact_mod_cast (hmul m hm).symm
            rw [hcast, mul_inv, inv_pow]
      _ = ∑ x ∈ S1.image g, ((p : ℝ)⁻¹) ^ x.1 * (x.2 : ℝ)⁻¹ := by
            rw [Finset.sum_image hinj]
      _ ≤ ∑ x ∈ Finset.range (M + 1) ×ˢ S0, ((p : ℝ)⁻¹) ^ x.1 * (x.2 : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
      _ = (∑ k ∈ Finset.range (M + 1), ((p : ℝ)⁻¹) ^ k) * (∑ m' ∈ S0, (m' : ℝ)⁻¹) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
      _ ≤ (∑ k ∈ Finset.range (M + 1), ((p : ℝ)⁻¹) ^ k) *
            ∏ q ∈ P, ∑ k ∈ Finset.range (M + 1), ((q : ℝ)⁻¹) ^ k :=
            mul_le_mul_of_nonneg_left hih (Finset.sum_nonneg fun _ _ => by positivity)

private lemma harmonic_le_euler_prod (M : ℕ) :
    ∑ k ∈ Finset.range M, (1 : ℝ) / ((k : ℝ) + 1) ≤
      (∏ p ∈ (Finset.range (M + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹))⁻¹ := by
  set P := (Finset.range (M + 1)).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime := fun _ hp => (Finset.mem_filter.mp hp).2
  have hfilter : (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ P) = Finset.Icc 1 M := by
    refine Finset.filter_true_of_mem fun m hm q hq => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
    have ⟨hqpr, hqdvd, _⟩ := Nat.mem_primeFactors.mp hq
    have hqle : q ≤ m := Nat.le_of_dvd (by omega) hqdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqpr⟩
  have h1 : ∀ p ∈ P,
      ∑ k ∈ Finset.range (M + 1), ((p : ℝ)⁻¹) ^ k ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
    intro p hp
    have hpr : p.Prime := hP p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have hpos : 0 < 1 - (p : ℝ)⁻¹ := by
      have : (p : ℝ)⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]
        right; linarith
      linarith
    rw [inv_eq_one_div (1 - (p : ℝ)⁻¹), le_div_iff₀ hpos, geom_sum_mul_neg]
    have hpow : 0 ≤ ((p : ℝ)⁻¹) ^ (M + 1) := by positivity
    linarith
  have h2 :
      ∏ p ∈ P, ∑ k ∈ Finset.range (M + 1), ((p : ℝ)⁻¹) ^ k ≤
        (∏ p ∈ P, (1 - (p : ℝ)⁻¹))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun k _ => by positivity) h1
  have hsum_eq :
      ∑ k ∈ Finset.range M, (1 : ℝ) / ((k : ℝ) + 1) =
        ∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹ := by
    have hIcc : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
      ext x; simp
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_right]
    congr 1; ext k
    rw [one_div, add_comm, Nat.cast_add, Nat.cast_one]
  rw [hsum_eq, ← hfilter]
  exact le_trans (sum_smooth_le_prod_geom M P hP) h2

private lemma exists_euler_prod_le (K : ℕ) (hK : 1 ≤ K) :
    ∃ M : ℕ, ∏ p ∈ (Finset.range (M + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) ≤ (K : ℝ)⁻¹ := by
  have htend := Real.tendsto_sum_range_one_div_nat_succ_atTop
  rw [Filter.tendsto_atTop] at htend
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend (K : ℝ))
  refine ⟨M, ?_⟩
  have hKM : (K : ℝ) ≤ ∑ k ∈ Finset.range M, (1 : ℝ) / ((k : ℝ) + 1) := hM M le_rfl
  have hle : (K : ℝ) ≤ (∏ p ∈ (Finset.range (M + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹))⁻¹ :=
    le_trans hKM (harmonic_le_euler_prod M)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hPpos : 0 < ∏ p ∈ (Finset.range (M + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := by
    refine Finset.prod_pos fun p hp => ?_
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have : (p : ℝ)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; linarith
    linarith
  exact (le_inv_comm₀ hKpos hPpos).mp hle

theorem OMA.solution : type_of% @OMA.S_mo_264161.main := by
  refine ⟨part1, ?_⟩
  intro K
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact ⟨0, fun n _ _ B _ _ => by simp⟩
  obtain ⟨M, hM⟩ := exists_euler_prod_le K hK
  set P := (Finset.range (M + 1)).filter Nat.Prime
  refine ⟨max 13 (2 * (2 * (M ^ K + 2) + 2) ^ 2 + 1), ?_⟩
  intro n hnN hn13 B ht1 hB
  have : NeZero n := ⟨by omega⟩
  have hn_big : 2 * (2 * (M ^ K + 2) + 2) ^ 2 + 1 ≤ n := le_trans (le_max_right _ _) hnN
  by_cases hall : ∀ p ∈ P, p ∣ n
  · have hsub : P ⊆ n.primeFactors := by
      intro p hp
      exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp).2, hall p hp, by omega⟩
    have htot_eq :
        (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
      have hq := Nat.totient_eq_mul_prod_factors n
      have hr := congrArg (Rat.cast : ℚ → ℝ) hq
      simpa using hr
    have hprod_le :
        ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) ≤ ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by
      rw [← Finset.prod_sdiff hsub]
      have h1 : ∏ p ∈ n.primeFactors \ P, (1 - (p : ℝ)⁻¹) ≤ 1 := by
        refine Finset.prod_le_one (fun p hp => ?_) (fun p _ => ?_)
        · have hpr : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1).1
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
          have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          linarith
        · linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p)]
      have h2 : 0 ≤ ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by
        refine Finset.prod_nonneg fun p hp => ?_
        have hpr : p.Prime := (Finset.mem_filter.mp hp).2
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        linarith
      nlinarith
    have htot_le : (n.totient : ℝ) ≤ (n : ℝ) * (K : ℝ)⁻¹ := by
      rw [htot_eq]
      exact mul_le_mul_of_nonneg_left (le_trans hprod_le hM) (Nat.cast_nonneg n)
    have hBcard : B.card ≤ n.totient := by
      have := Finset.card_le_univ B
      simpa [ZMod.card_units_eq_totient] using this
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hreal : ((K * B.card : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      calc
        (K : ℝ) * (B.card : ℝ) ≤ (K : ℝ) * (n.totient : ℝ) := by
          gcongr
        _ ≤ (K : ℝ) * ((n : ℝ) * (K : ℝ)⁻¹) := by
          gcongr
        _ = (n : ℝ) := by field_simp
    exact_mod_cast hreal
  · push Not at hall
    obtain ⟨q, hqP, hndvd⟩ := hall
    have hqpr : q.Prime := (Finset.mem_filter.mp hqP).2
    have hqleM : q ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hqP).1)
    have hcop : q.Coprime n := hqpr.coprime_iff_not_dvd.mpr hndvd
    have htot_sq : n ≤ 2 * n.totient ^ 2 := nat_le_two_mul_totient_sq n
    have htot_gt : 2 * (M ^ K + 2) + 2 < n.totient := by
      by_contra hle
      have : n.totient ≤ 2 * (M ^ K + 2) + 2 := by omega
      have : n.totient ^ 2 ≤ (2 * (M ^ K + 2) + 2) ^ 2 := Nat.pow_le_pow_left this 2
      omega
    have hMK : M ^ K ≤ n.totient / 2 - 2 := by omega
    have hqK : q ^ K ≤ n.totient / 2 - 2 :=
      le_trans (Nat.pow_le_pow_left hqleM K) hMK
    have ht2 : n.totient / 2 - 2 ≤ n / 2 := by
      have := Nat.totient_le n
      omega
    have hpack := part1 n (n.totient / 2 - 2) hn13 ht1 ht2 B hB q K hqpr.two_le hcop hqK
    have htot_le : n.totient ≤ n := Nat.totient_le n
    have hKB : K * B.card ≤ (K + 1) * B.card := Nat.mul_le_mul_right B.card (Nat.le_succ K)
    omega
