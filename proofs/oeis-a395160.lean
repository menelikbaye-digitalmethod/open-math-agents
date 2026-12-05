import OMAStatements.S_oeis_a395160

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Finset OMA.S_oeis_a395160

namespace OMA.Proof_oeis_a395160

private lemma sum_two_pow (m : ℕ) : ∑ e ∈ range (m + 1), 2 ^ e = 2 ^ (m + 1) - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    omega

private lemma two_pow_mul_oddPart (n : ℕ) : 2 ^ n.factorization 2 * oddPart n = n :=
  Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)

private lemma not_two_dvd_oddPart {n : ℕ} (hn : n ≠ 0) : ¬ 2 ∣ oddPart n := by
  intro h2
  have hpow : 2 ^ (n.factorization 2 + 1) ∣ 2 ^ n.factorization 2 * oddPart n := by
    rw [pow_succ]
    exact Nat.mul_dvd_mul_left _ h2
  rw [two_pow_mul_oddPart n] at hpow
  have hle : n.factorization 2 + 1 ≤ n.factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn).mp hpow
  omega

private lemma oddPart_ne_zero {n : ℕ} (hn : n ≠ 0) : oddPart n ≠ 0 := by
  intro h0
  have h := two_pow_mul_oddPart n
  rw [h0, mul_zero] at h
  exact hn h.symm

private lemma mem_oddDiv_iff_dvd_oddPart {n d : ℕ} (hn : n ≠ 0) :
    d ∈ oddDiv n ↔ d ∣ oddPart n := by
  simp only [oddDiv, mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdn, -⟩, h2d⟩
    have hcop : Nat.Coprime d (2 ^ n.factorization 2) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm.pow_right _
    rw [← two_pow_mul_oddPart n] at hdn
    exact hcop.dvd_of_dvd_mul_left hdn
  · intro hdq
    refine ⟨⟨dvd_trans hdq (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2)), hn⟩, ?_⟩
    intro h2d
    exact not_two_dvd_oddPart hn (dvd_trans h2d hdq)

private lemma oddDiv_pos {n d : ℕ} (hn : n ≠ 0) (hd : d ∈ oddDiv n) : 0 < d := by
  have hdq := (mem_oddDiv_iff_dvd_oddPart hn).mp hd
  exact Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (oddPart_ne_zero hn) hdq)

private lemma oddPart_div_mem_oddDiv {n d : ℕ} (hn : n ≠ 0) (hd : d ∈ oddDiv n) :
    oddPart n / d ∈ oddDiv n := by
  rw [mem_oddDiv_iff_dvd_oddPart hn] at hd ⊢
  exact Nat.div_dvd_of_dvd hd

private lemma oddPart_div_div {n d : ℕ} (hn : n ≠ 0) (hd : d ∈ oddDiv n) :
    oddPart n / (oddPart n / d) = d :=
  Nat.div_div_self ((mem_oddDiv_iff_dvd_oddPart hn).mp hd) (oddPart_ne_zero hn)

private lemma n_div_oddDiv {n d : ℕ} (hn : n ≠ 0) (hd : d ∈ oddDiv n) :
    n / d = 2 ^ n.factorization 2 * (oddPart n / d) := by
  have hdq := (mem_oddDiv_iff_dvd_oddPart hn).mp hd
  have hdpos := oddDiv_pos hn hd
  apply Nat.div_eq_of_eq_mul_right hdpos
  calc
    n = 2 ^ n.factorization 2 * oddPart n := (two_pow_mul_oddPart n).symm
    _ = 2 ^ n.factorization 2 * (d * (oddPart n / d)) := by rw [Nat.mul_div_cancel' hdq]
    _ = d * (2 ^ n.factorization 2 * (oddPart n / d)) := by
      rw [← mul_assoc, mul_comm (2 ^ n.factorization 2) d, mul_assoc]

private lemma factorization_two_pow_mul_odd (e : ℕ) {u : ℕ} (hu : ¬ 2 ∣ u) :
    (2 ^ e * u).factorization 2 = e := by
  have hu0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero 2)
  rw [Nat.factorization_mul (Nat.two_pow_pos e).ne' hu0, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hu, add_zero]

private lemma pow_two_mul_odd_inj {e₁ e₂ u₁ u₂ : ℕ} (hu₁ : ¬ 2 ∣ u₁) (hu₂ : ¬ 2 ∣ u₂)
    (h : 2 ^ e₁ * u₁ = 2 ^ e₂ * u₂) : e₁ = e₂ ∧ u₁ = u₂ := by
  have he : e₁ = e₂ := by
    have hf := congrArg (fun x => x.factorization 2) h
    simpa [factorization_two_pow_mul_odd e₁ hu₁, factorization_two_pow_mul_odd e₂ hu₂] using hf
  refine ⟨he, ?_⟩
  subst he
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos e₁) h

private lemma mem_divisors_iff_exists {n d : ℕ} (hn : n ≠ 0) :
    d ∈ n.divisors ↔ ∃ e ≤ n.factorization 2, ∃ u ∈ oddDiv n, d = 2 ^ e * u := by
  constructor
  · intro hd
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn hdn
    let e := d.factorization 2
    let u := d / 2 ^ e
    have hpow_dvd : 2 ^ e ∣ d := Nat.ordProj_dvd d 2
    have hdeq : 2 ^ e * u = d := Nat.mul_div_cancel' hpow_dvd
    have hem : e ≤ n.factorization 2 :=
      (Nat.factorization_le_iff_dvd hd0 hn).mpr hdn 2
    have hu_dvd : u ∣ n := dvd_trans (Nat.div_dvd_of_dvd hpow_dvd) hdn
    have hu_odd : ¬ 2 ∣ u := by
      intro h2u
      have hpow1 : 2 ^ (e + 1) ∣ d := by
        rw [pow_succ, ← hdeq]
        exact Nat.mul_dvd_mul_left (2 ^ e) h2u
      have hle : e + 1 ≤ d.factorization 2 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hd0).mp hpow1
      omega
    exact ⟨e, hem, u, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hu_dvd, hn⟩, hu_odd⟩, hdeq.symm⟩
  · rintro ⟨e, hem, u, hu, rfl⟩
    rw [oddDiv, mem_filter, Nat.mem_divisors] at hu
    have h2n : 2 ^ e ∣ n := dvd_trans (pow_dvd_pow 2 hem) (Nat.ordProj_dvd n 2)
    have hcop : Nat.Coprime (2 ^ e) u :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hu.2).pow_left _
    exact Nat.mem_divisors.mpr ⟨hcop.mul_dvd_of_dvd_of_dvd h2n hu.1.1, hn⟩

private lemma divisors_eq_image {n : ℕ} (hn : n ≠ 0) :
    n.divisors = (range (n.factorization 2 + 1) ×ˢ oddDiv n).image (fun p => 2 ^ p.1 * p.2) := by
  ext d
  simp only [mem_image, mem_product, mem_range, Prod.exists, mem_divisors_iff_exists hn]
  constructor
  · rintro ⟨e, he, u, hu, rfl⟩
    exact ⟨e, u, ⟨by omega, hu⟩, rfl⟩
  · rintro ⟨e, u, ⟨he, hu⟩, rfl⟩
    exact ⟨e, by omega, u, hu, rfl⟩

private lemma cuts_eq_region_filter {n : ℕ} (hn : n ≠ 0) :
    cuts n = (n.divisors ×ˢ n.divisors).filter (fun p =>
      p.1 < p.2 ∧ 2 * p.1 ≤ p.2 ∧ ¬ 2 ∣ p.2 ∧ ∀ e ∈ n.divisors, e ≤ p.1 ∨ p.2 ≤ e) := by
  apply filter_congr
  intro p hp
  rw [mem_product] at hp
  have hp1_pos : 0 < p.1 := Nat.pos_of_mem_divisors hp.1
  have hp2_pos : 0 < p.2 := Nat.pos_of_mem_divisors hp.2
  constructor
  · rintro ⟨h2, hgap⟩
    refine ⟨by omega, by omega, ?_, hgap⟩
    intro h2div
    obtain ⟨k, hk⟩ := h2div
    have hk_mem : k ∈ n.divisors :=
      Nat.mem_divisors.mpr ⟨dvd_trans ⟨2, by omega⟩ (Nat.mem_divisors.mp hp.2).1, hn⟩
    have := hgap k hk_mem
    omega
  · rintro ⟨-, hle, hnot2, hgap⟩
    refine ⟨?_, hgap⟩
    have hne : 2 * p.1 ≠ p.2 := by
      intro heq
      exact hnot2 ⟨p.1, heq.symm⟩
    omega

private lemma blocks_eq_regionCount {n : ℕ} (hn : n ≠ 0) : blocks n = regionCount n := by
  unfold blocks regionCount
  rw [cuts_eq_region_filter hn]

private lemma rank_pow_mul {n e u : ℕ} (hn : n ≠ 0) (he : e ≤ n.factorization 2)
    (hu : u ∈ oddDiv n) : rank n (2 ^ e * u) = rank n u := by
  unfold rank
  congr 1
  congr 1
  apply filter_congr
  intro p hp
  have hpcut := mem_filter.mp hp
  constructor
  · intro hle
    by_contra hlt
    replace hlt : u < p.2 := Nat.lt_of_not_ge hlt
    have hex : ∃ f, p.2 ≤ 2 ^ f * u := ⟨e, hle⟩
    classical
    let f := Nat.find hex
    have hf_spec : p.2 ≤ 2 ^ f * u := Nat.find_spec hex
    have hf_le : f ≤ e := Nat.find_min' hex hle
    cases hf_eq : f with
    | zero =>
      rw [hf_eq, pow_zero, one_mul] at hf_spec
      omega
    | succ k =>
      have hk_lt : 2 ^ k * u < p.2 :=
        Nat.lt_of_not_ge (Nat.find_min hex (by omega : k < f))
      have hk_mem : 2 ^ k * u ∈ n.divisors :=
        (mem_divisors_iff_exists hn).mpr ⟨k, by omega, u, hu, rfl⟩
      have hgap := hpcut.2.2 (2 ^ k * u) hk_mem
      have hle1 : 2 ^ k * u ≤ p.1 := by omega
      rw [hf_eq, pow_succ', mul_assoc] at hf_spec
      have h2 := hpcut.2.1
      omega
  · intro hle
    have h1 : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by omega)
    have hu_le : u ≤ 2 ^ e * u := Nat.le_mul_of_pos_left u h1
    omega

private lemma allWeight_eq_scale_mul_oddWeight {n k : ℕ} (hn : n ≠ 0) :
    allWeight n k = scale n * oddWeight n k := by
  unfold allWeight oddWeight scale
  rw [divisors_eq_image hn, sum_image]
  · rw [sum_product]
    calc
      ∑ e ∈ range (n.factorization 2 + 1), ∑ u ∈ oddDiv n,
          (if rank n (2 ^ e * u) = k then 2 ^ e * u else 0)
        = ∑ e ∈ range (n.factorization 2 + 1), ∑ u ∈ oddDiv n,
            2 ^ e * (if rank n u = k then u else 0) := by
          apply sum_congr rfl
          intro e he
          apply sum_congr rfl
          intro u hu
          rw [rank_pow_mul hn (by rw [mem_range] at he; omega) hu]
          split_ifs <;> simp
      _ = ∑ e ∈ range (n.factorization 2 + 1),
            2 ^ e * ∑ u ∈ oddDiv n, (if rank n u = k then u else 0) := by
          apply sum_congr rfl
          intro e _
          rw [mul_sum]
      _ = (∑ e ∈ range (n.factorization 2 + 1), 2 ^ e) *
            ∑ u ∈ oddDiv n, (if rank n u = k then u else 0) := by
          rw [sum_mul]
      _ = (2 ^ (n.factorization 2 + 1) - 1) *
            ∑ u ∈ oddDiv n, (if rank n u = k then u else 0) := by
          rw [sum_two_pow]
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [mem_coe, mem_product, oddDiv, mem_filter] at hp₁ hp₂
    have ⟨h1, h2⟩ := pow_two_mul_odd_inj hp₁.2.2 hp₂.2.2 heq
    exact Prod.ext h1 h2

private lemma sum_divisors_eq_scale_mul_sum_oddDiv {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, d = scale n * ∑ u ∈ oddDiv n, u := by
  unfold scale
  rw [divisors_eq_image hn, sum_image]
  · rw [sum_product]
    calc
      ∑ e ∈ range (n.factorization 2 + 1), ∑ u ∈ oddDiv n, 2 ^ e * u
        = ∑ e ∈ range (n.factorization 2 + 1), 2 ^ e * ∑ u ∈ oddDiv n, u := by
          apply sum_congr rfl
          intro e _
          rw [mul_sum]
      _ = (∑ e ∈ range (n.factorization 2 + 1), 2 ^ e) * ∑ u ∈ oddDiv n, u := by
          rw [sum_mul]
      _ = (2 ^ (n.factorization 2 + 1) - 1) * ∑ u ∈ oddDiv n, u := by
          rw [sum_two_pow]
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [mem_coe, mem_product, oddDiv, mem_filter] at hp₁ hp₂
    have ⟨h1, h2⟩ := pow_two_mul_odd_inj hp₁.2.2 hp₂.2.2 heq
    exact Prod.ext h1 h2

private lemma div_le_div_of_divisors {n a b : ℕ} (ha : a ∈ n.divisors) (hb : b ∈ n.divisors) :
    a ≤ b ↔ n / b ≤ n / a := by
  have ha0 : 0 < a := Nat.pos_of_mem_divisors ha
  have hb0 : 0 < b := Nat.pos_of_mem_divisors hb
  have ham : a * (n / a) = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1
  have hbm : b * (n / b) = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp hb).1
  constructor
  · intro hab
    have hmul : a * (n / b) ≤ a * (n / a) := by
      calc a * (n / b) ≤ b * (n / b) := Nat.mul_le_mul_right _ hab
        _ = a * (n / a) := by rw [hbm, ham]
    exact Nat.le_of_mul_le_mul_left hmul ha0
  · intro hdiv
    have hmul : a * (n / b) ≤ b * (n / b) := by
      calc a * (n / b) ≤ a * (n / a) := Nat.mul_le_mul_left _ hdiv
        _ = b * (n / b) := by rw [ham, hbm]
    have hnb0 : 0 < n / b := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hbm
      exact (Nat.mem_divisors.mp hb).2 hbm.symm
    exact Nat.le_of_mul_le_mul_right hmul hnb0

private lemma cuts_symm {n : ℕ} (hn : n ≠ 0) {p : ℕ × ℕ} (hp : p ∈ cuts n) :
    (n / p.2, n / p.1) ∈ cuts n := by
  simp only [cuts, mem_filter, mem_product] at hp ⊢
  obtain ⟨⟨hp1, hp2⟩, h2lt, hgap⟩ := hp
  have hp1_dvd : p.1 ∣ n := (Nat.mem_divisors.mp hp1).1
  have hp2_dvd : p.2 ∣ n := (Nat.mem_divisors.mp hp2).1
  have hp1' : n / p.1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hp1_dvd, hn⟩
  have hp2' : n / p.2 ∈ n.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hp2_dvd, hn⟩
  refine ⟨⟨hp2', hp1'⟩, ?_, ?_⟩
  · have hm1 : p.1 * (n / p.1) = n := Nat.mul_div_cancel' hp1_dvd
    have hm2 : p.2 * (n / p.2) = n := Nat.mul_div_cancel' hp2_dvd
    have hn0 : 0 < n := Nat.pos_of_ne_zero hn
    have hmul : 2 * (n / p.2) * (p.1 * p.2) < (n / p.1) * (p.1 * p.2) := by
      have hL : 2 * (n / p.2) * (p.1 * p.2) = 2 * p.1 * n := by
        calc 2 * (n / p.2) * (p.1 * p.2) = 2 * p.1 * (p.2 * (n / p.2)) := by
              rw [mul_assoc, mul_left_comm (n / p.2) p.1 p.2, mul_comm (n / p.2) p.2, ← mul_assoc]
          _ = 2 * p.1 * n := by rw [hm2]
      have hR : (n / p.1) * (p.1 * p.2) = p.2 * n := by
        calc (n / p.1) * (p.1 * p.2) = p.1 * (n / p.1) * p.2 := by
              rw [← mul_assoc, mul_comm (n / p.1) p.1]
          _ = p.2 * (p.1 * (n / p.1)) := mul_comm _ _
          _ = p.2 * n := by rw [hm1]
      rw [hL, hR]
      exact Nat.mul_lt_mul_of_pos_right h2lt hn0
    exact Nat.lt_of_mul_lt_mul_right hmul
  · intro e he
    have he_dvd : e ∣ n := (Nat.mem_divisors.mp he).1
    have he' : n / e ∈ n.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd he_dvd, hn⟩
    rcases hgap (n / e) he' with hle | hle
    · right
      have := (div_le_div_of_divisors he' hp1).mp hle
      rwa [Nat.div_div_self he_dvd hn] at this
    · left
      have := (div_le_div_of_divisors hp2 he').mp hle
      rwa [Nat.div_div_self he_dvd hn] at this

private lemma rank_add_rank_div {n d : ℕ} (hn : n ≠ 0) (hd : d ∈ n.divisors) :
    rank n d + rank n (n / d) = blocks n + 1 := by
  unfold rank blocks
  have hbij : ((cuts n).filter (fun p => p.2 ≤ n / d)).card =
      ((cuts n).filter (fun p => d ≤ p.1)).card := by
    apply card_nbij (fun p => (n / p.2, n / p.1))
    · intro p hp
      simp only [mem_coe, mem_filter] at hp ⊢
      have hp1 : p.1 ∈ n.divisors := (mem_product.mp (mem_filter.mp hp.1).1).1
      have hp2 : p.2 ∈ n.divisors := (mem_product.mp (mem_filter.mp hp.1).1).2
      have hd' : n / d ∈ n.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hn⟩
      refine ⟨cuts_symm hn hp.1, ?_⟩
      have hle := (div_le_div_of_divisors hp2 hd').mp hp.2
      rwa [Nat.div_div_self (Nat.mem_divisors.mp hd).1 hn] at hle
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [mem_coe, mem_filter, cuts, mem_product] at hp₁ hp₂
      have h1 : n / p₁.2 = n / p₂.2 := congrArg Prod.fst heq
      have h2 : n / p₁.1 = n / p₂.1 := congrArg Prod.snd heq
      have hp1_1 : n / (n / p₁.1) = p₁.1 :=
        Nat.div_div_self (Nat.mem_divisors.mp hp₁.1.1.1).1 hn
      have hp2_1 : n / (n / p₂.1) = p₂.1 :=
        Nat.div_div_self (Nat.mem_divisors.mp hp₂.1.1.1).1 hn
      have hp1_2 : n / (n / p₁.2) = p₁.2 :=
        Nat.div_div_self (Nat.mem_divisors.mp hp₁.1.1.2).1 hn
      have hp2_2 : n / (n / p₂.2) = p₂.2 :=
        Nat.div_div_self (Nat.mem_divisors.mp hp₂.1.1.2).1 hn
      exact Prod.ext (by rw [← hp1_1, h2, hp2_1]) (by rw [← hp1_2, h1, hp2_2])
    · intro q hq
      simp only [mem_coe, mem_filter] at hq
      have hq1 : q.1 ∈ n.divisors := (mem_product.mp (mem_filter.mp hq.1).1).1
      have hq2 : q.2 ∈ n.divisors := (mem_product.mp (mem_filter.mp hq.1).1).2
      have hq1_dvd : q.1 ∣ n := (Nat.mem_divisors.mp hq1).1
      have hq2_dvd : q.2 ∣ n := (Nat.mem_divisors.mp hq2).1
      refine ⟨(n / q.2, n / q.1), ?_, ?_⟩
      · simp only [mem_coe, mem_filter]
        refine ⟨cuts_symm hn hq.1, ?_⟩
        exact (div_le_div_of_divisors hd hq1).mp hq.2
      · exact Prod.ext (Nat.div_div_self hq1_dvd hn) (Nat.div_div_self hq2_dvd hn)
  have hcompl : (cuts n).filter (fun p => d ≤ p.1) =
      (cuts n).filter (fun p => ¬ (p.2 ≤ d)) := by
    apply filter_congr
    intro p hp
    have hpcut := mem_filter.mp hp
    have h2lt := hpcut.2.1
    have hgap := hpcut.2.2 d hd
    omega
  rw [hbij, hcompl]
  have hpart : ((cuts n).filter (fun p => p.2 ≤ d)).card +
      ((cuts n).filter (fun p => ¬ (p.2 ≤ d))).card = (cuts n).card := by
    rw [card_filter, card_filter, ← sum_add_distrib]
    trans ∑ _ ∈ cuts n, 1
    · apply sum_congr rfl
      intro p _
      by_cases h : p.2 ≤ d <;> simp [h]
    · simp
  omega

private lemma rank_add_rank_oddPart_div {n u : ℕ} (hn : n ≠ 0) (hu : u ∈ oddDiv n) :
    rank n u + rank n (oddPart n / u) = blocks n + 1 := by
  have hu_div : u ∈ n.divisors := (mem_filter.mp hu).1
  have h := rank_add_rank_div hn hu_div
  rw [n_div_oddDiv hn hu, rank_pow_mul hn le_rfl (oddPart_div_mem_oddDiv hn hu)] at h
  exact h

private lemma oddWeight_eq_sum_filter (n k : ℕ) :
    oddWeight n k = ∑ d ∈ (oddDiv n).filter (fun d => rank n d = k), d := by
  unfold oddWeight
  rw [sum_filter]

private lemma oddWeight_other_eq {n k : ℕ} (hn : n ≠ 0) (hk2 : k ≤ blocks n) :
    oddWeight n (other n k) =
      ∑ u ∈ (oddDiv n).filter (fun d => rank n d = k), oddPart n / u := by
  rw [oddWeight_eq_sum_filter]
  symm
  apply sum_nbij (fun u => oddPart n / u)
  · intro u hu
    simp only [mem_filter] at hu ⊢
    refine ⟨oddPart_div_mem_oddDiv hn hu.1, ?_⟩
    have h := rank_add_rank_oddPart_div hn hu.1
    unfold other
    omega
  · intro u₁ hu₁ u₂ hu₂ heq
    dsimp only at heq
    simp only [mem_coe, mem_filter] at hu₁ hu₂
    have h1 := oddPart_div_div hn hu₁.1
    have h2 := oddPart_div_div hn hu₂.1
    rw [← h1, heq, h2]
  · intro v hv
    simp only [mem_coe, mem_filter] at hv
    refine ⟨oddPart n / v, ?_, oddPart_div_div hn hv.1⟩
    simp only [mem_coe, mem_filter]
    refine ⟨oddPart_div_mem_oddDiv hn hv.1, ?_⟩
    have h := rank_add_rank_oddPart_div hn hv.1
    unfold other at hv
    omega
  · intro u _
    rfl

private lemma two_mul_card_cells {n d : ℕ} (hn : n ≠ 0) (hd : d ∈ oddDiv n) :
    2 * (cells n d).card = scale n * (d + oddPart n / d) := by
  set m := n.factorization 2
  set d' := oddPart n / d
  have hd'_mem : d' ∈ oddDiv n := oddPart_div_mem_oddDiv hn hd
  have hd_odd : ¬ 2 ∣ d := (mem_filter.mp hd).2
  have hd'_odd : ¬ 2 ∣ d' := (mem_filter.mp hd'_mem).2
  have ha_eq : d = 2 * (d / 2) + 1 := by omega
  have hb_eq : d' = 2 * (d' / 2) + 1 := by omega
  set a := d / 2
  set b := d' / 2
  have hnd : n / d = 2 ^ m * d' := n_div_oddDiv hn hd
  have hnd' : n / d' = 2 ^ m * d := by
    rw [n_div_oddDiv hn hd'_mem, oddPart_div_div hn hd]
  have hL : (leftEnd n d + 1) / 2 = (a + 1 : ℤ) - ((2 ^ m * d' : ℕ) : ℤ) := by
    unfold leftEnd
    rw [hnd]
    have hnum : (d : ℤ) - 2 * ((2 ^ m * d' : ℕ) : ℤ) + 1 =
        2 * ((a + 1 : ℤ) - ((2 ^ m * d' : ℕ) : ℤ)) := by
      omega
    rw [hnum]
    omega
  have hR : (rightEnd n d - 1) / 2 = ((2 ^ m * d : ℕ) : ℤ) - (b + 1 : ℤ) := by
    unfold rightEnd leftEnd
    change (-((d' : ℤ) - 2 * ((n / d' : ℕ) : ℤ)) - 1) / 2 = _
    rw [hnd']
    have hnum : -((d' : ℤ) - 2 * ((2 ^ m * d : ℕ) : ℤ)) - 1 =
        2 * (((2 ^ m * d : ℕ) : ℤ) - (b + 1 : ℤ)) := by
      omega
    rw [hnum]
    omega
  set c := a + b + 1
  have hdd' : d + d' = 2 * c := by omega
  have hdiff : (rightEnd n d - 1) / 2 + 1 - (leftEnd n d + 1) / 2 = ((scale n * c : ℕ) : ℤ) := by
    rw [hL, hR]
    unfold scale
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
    have hpow : (2 ^ (m + 1) - 1) * c + c = 2 ^ (m + 1) * c := by
      calc (2 ^ (m + 1) - 1) * c + c = (2 ^ (m + 1) - 1 + 1) * c := by rw [add_mul, one_mul]
        _ = 2 ^ (m + 1) * c := by rw [Nat.sub_add_cancel h1]
    have hpow2 : 2 ^ (m + 1) * c = 2 ^ m * d + 2 ^ m * d' := by
      calc 2 ^ (m + 1) * c = 2 ^ m * (2 * c) := by rw [pow_succ, mul_assoc]
        _ = 2 ^ m * (d + d') := by rw [← hdd']
        _ = 2 ^ m * d + 2 ^ m * d' := by rw [mul_add]
    have hnat_z : (((2 ^ (m + 1) - 1) * c : ℕ) : ℤ) + (c : ℤ) =
        ((2 ^ m * d : ℕ) : ℤ) + ((2 ^ m * d' : ℕ) : ℤ) := by
      exact_mod_cast hpow.trans hpow2
    change ((2 ^ m * d : ℕ) : ℤ) - (b + 1 : ℤ) + 1 - ((a + 1 : ℤ) - ((2 ^ m * d' : ℕ) : ℤ)) =
      (((2 ^ (m + 1) - 1) * c : ℕ) : ℤ)
    omega
  have hcard : (cells n d).card = scale n * c := by
    unfold cells
    rw [Int.card_Icc, hdiff, Int.toNat_natCast]
  calc
    2 * (cells n d).card = 2 * (scale n * c) := by rw [hcard]
    _ = scale n * (2 * c) := by rw [← mul_assoc, mul_comm 2 (scale n), mul_assoc]
    _ = scale n * (d + d') := by rw [hdd']

private lemma main_proof : ∀ n : ℕ, 0 < n →
    blocks n = regionCount n ∧ ∀ k : ℕ, 1 ≤ k → k ≤ blocks n →
    (∃ z : ℕ, row n k = (z : ℚ)) ∧
    row n k = ((oddWeight n k : ℚ) + oddWeight n (regionCount n + 1 - k)) / 2 ∧
    row n k = symmetricPart n k / (scale n : ℚ) ∧
    row n k = symmetricPart n k * (∑ d ∈ oddDiv n, (d : ℚ)) / (∑ d ∈ n.divisors, (d : ℚ)) ∧
    symmetricPart n k =
      ∑ d ∈ (oddDiv n).filter (fun d => rank n d = k), ((cells n d).card : ℚ) := by
  intro n hn0
  have hn : n ≠ 0 := by omega
  have hbr : blocks n = regionCount n := blocks_eq_regionCount hn
  refine ⟨hbr, ?_⟩
  intro k hk1 hk2
  set B := (oddDiv n).filter (fun d => rank n d = k)
  have hscale_pos : 0 < scale n := by
    unfold scale
    have h2 : 2 ≤ 2 ^ (n.factorization 2 + 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n.factorization 2 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hscale_ne : (scale n : ℚ) ≠ 0 := by exact_mod_cast (show scale n ≠ 0 by omega)
  have hsym_eq : symmetricPart n k = (scale n : ℚ) * row n k := by
    unfold symmetricPart row
    rw [allWeight_eq_scale_mul_oddWeight hn, allWeight_eq_scale_mul_oddWeight hn]
    push_cast
    rw [← mul_add, mul_div_assoc]
  -- 1. Integrality of row n k
  have hsum_even : 2 ∣ oddWeight n k + oddWeight n (other n k) := by
    rw [oddWeight_eq_sum_filter, oddWeight_other_eq hn hk2, ← sum_add_distrib]
    apply dvd_sum
    intro u hu
    have hu_odd : ¬ 2 ∣ u := (mem_filter.mp (mem_filter.mp hu).1).2
    have hu'_odd : ¬ 2 ∣ oddPart n / u :=
      (mem_filter.mp (oddPart_div_mem_oddDiv hn (mem_filter.mp hu).1)).2
    omega
  have hint : ∃ z : ℕ, row n k = (z : ℚ) := by
    obtain ⟨z, hz⟩ := hsum_even
    refine ⟨z, ?_⟩
    unfold row
    have hcast : ((oddWeight n k : ℚ) + oddWeight n (other n k)) = 2 * (z : ℚ) := by
      exact_mod_cast hz
    rw [hcast, mul_div_cancel_left₀ _ (by norm_num : (2 : ℚ) ≠ 0)]
  -- 2. row formula with regionCount
  have hrow_rc : row n k = ((oddWeight n k : ℚ) + oddWeight n (regionCount n + 1 - k)) / 2 := by
    unfold row other
    rw [hbr]
  -- 3. row = symmetricPart / scale
  have hrow_scale : row n k = symmetricPart n k / (scale n : ℚ) := by
    rw [hsym_eq, mul_div_cancel_left₀ _ hscale_ne]
  -- 4. row = symmetricPart * (sum oddDiv) / (sum divisors)
  have hrow_ratio : row n k =
      symmetricPart n k * (∑ d ∈ oddDiv n, (d : ℚ)) / (∑ d ∈ n.divisors, (d : ℚ)) := by
    have h1_mem : 1 ∈ oddDiv n := by
      rw [mem_oddDiv_iff_dvd_oddPart hn]
      exact one_dvd _
    have hodd_pos : 0 < ∑ d ∈ oddDiv n, d :=
      Nat.pos_of_ne_zero (by
        intro h0
        have := single_le_sum (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d) h1_mem
        omega)
    have hodd_ne : (∑ d ∈ oddDiv n, (d : ℚ)) ≠ 0 := by
      rw [← Nat.cast_sum]
      exact_mod_cast (show ∑ d ∈ oddDiv n, d ≠ 0 by omega)
    have hdiv_cast : (∑ d ∈ n.divisors, (d : ℚ)) =
        (scale n : ℚ) * (∑ d ∈ oddDiv n, (d : ℚ)) := by
      rw [← Nat.cast_sum, ← Nat.cast_sum, sum_divisors_eq_scale_mul_sum_oddDiv hn, Nat.cast_mul]
    rw [hsym_eq, hdiv_cast, mul_assoc, mul_comm (row n k), ← mul_assoc,
      mul_div_cancel_left₀ _ (mul_ne_zero hscale_ne hodd_ne)]
  -- 5. symmetricPart = sum of cell counts
  have hcells_sum : symmetricPart n k = ∑ d ∈ B, ((cells n d).card : ℚ) := by
    have hnat : 2 * ∑ d ∈ B, (cells n d).card =
        allWeight n k + allWeight n (other n k) := by
      rw [mul_sum]
      calc
        ∑ d ∈ B, 2 * (cells n d).card
          = ∑ d ∈ B, scale n * (d + oddPart n / d) := by
            apply sum_congr rfl
            intro d hd
            exact two_mul_card_cells hn (mem_filter.mp hd).1
        _ = scale n * ∑ d ∈ B, (d + oddPart n / d) := by rw [← mul_sum]
        _ = scale n * (∑ d ∈ B, d + ∑ d ∈ B, oddPart n / d) := by rw [sum_add_distrib]
        _ = scale n * (oddWeight n k + oddWeight n (other n k)) := by
            rw [← oddWeight_eq_sum_filter, ← oddWeight_other_eq hn hk2]
        _ = allWeight n k + allWeight n (other n k) := by
            rw [mul_add, ← allWeight_eq_scale_mul_oddWeight hn,
              ← allWeight_eq_scale_mul_oddWeight hn]
    unfold symmetricPart
    have hcast : ((allWeight n k : ℚ) + allWeight n (other n k)) =
        2 * (∑ d ∈ B, ((cells n d).card : ℚ)) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hnat.symm
    rw [hcast, mul_div_cancel_left₀ _ (by norm_num : (2 : ℚ) ≠ 0)]
  exact ⟨hint, hrow_rc, hrow_scale, hrow_ratio, hcells_sum⟩

end OMA.Proof_oeis_a395160

theorem OMA.solution : type_of% @OMA.S_oeis_a395160.main :=
  OMA.Proof_oeis_a395160.main_proof
