import OMAReductions.R_Erdos1052_erdos_1052_R9_H2_R2

/-! Wall's lower bound `5 ≤ n.primeFactors.card` for unitary perfect `n` with `4 ≤ v_2(n)`. -/

private lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private lemma prod_eq_two_mul_and_self {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n ∧
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  obtain ⟨hs, hpos⟩ := h
  have hn : n ≠ 0 := hpos.ne'
  have hself_mem : n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
    rw [mem_udiv, Nat.div_self hpos]; exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩
  have hprop : Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
      Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, h2⟩, hd, hc⟩; exact ⟨h2.ne, ⟨hd, hn⟩, hc⟩
    · rintro ⟨hne, ⟨hd, _⟩, hc⟩
      have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
      exact ⟨⟨Nat.pos_of_ne_zero hd0, lt_of_le_of_ne (Nat.le_of_dvd hpos hd) hne⟩, hd, hc⟩
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [← Finset.sum_erase_add _ _ hself_mem, ← hprop, hs]; ring
  have hpp0 : ∀ S ⊆ n.primeFactors, ∏ p ∈ S, p ^ n.factorization p ≠ 0 := fun S hS =>
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero
  have hfac_pp : ∀ S ⊆ n.primeFactors, ∀ q,
      (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
    intro S hS q
    rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero),
      Finsupp.finsetSum_apply, Finset.sum_congr rfl (fun p hp => by
        rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply]),
      Finset.sum_ite_eq']
  have hpf_pp : ∀ S ⊆ n.primeFactors, (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
    intro S hS; ext q
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac_pp S hS]
    split_ifs with hq
    · simp only [hq, iff_true]; exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS hq)
    · simp [hq]
  have hmem_pp : ∀ S ⊆ n.primeFactors,
      (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
    intro S hS
    have h0 := hpp0 S hS
    have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
      rw [← Nat.factorization_le_iff_dvd h0 hn]; intro q; rw [hfac_pp S hS]; split_ifs <;> simp
    refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
    have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd hpos hdvd) (Nat.pos_of_ne_zero h0)).ne'
    have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
    have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
    rw [hfac_pp S hS] at e1
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, hfac_pp S hS] at e2
    split_ifs at e1 e2 <;> omega
  have heq_pp : ∀ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors,
      d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
    intro d hd
    obtain ⟨hdn, _, hc⟩ := mem_udiv.mp hd
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hdn)
    have hsub := Nat.primeFactors_mono hdn hn
    refine Nat.eq_of_factorization_eq hd0 (hpp0 _ hsub) fun q => ?_
    rw [hfac_pp _ hsub]
    split_ifs with hq
    · have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hnd : ¬ q ∣ n / d := fun h' => hqp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hqd h')
      have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hpos hdn) (Nat.pos_of_ne_zero hd0)).ne'
      conv_rhs => rw [← Nat.mul_div_cancel' hdn]
      rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
    · by_contra h'; exact hq (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')
  refine ⟨?_, (heq_pp n hself_mem).symm⟩
  rw [← hsum, Finset.prod_one_add]
  exact (Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => hmem_pp S (Finset.mem_powerset.mp hS))
    (fun d hd => (heq_pp d hd).symm)
    (fun S hS => hpf_pp S (Finset.mem_powerset.mp hS))
    (fun d hd => heq_pp d hd)).symm

private lemma two_odd_bound {a b : ℕ} (ha : Odd a) (hb : Odd b) (ha3 : 3 ≤ a) (hb3 : 3 ≤ b)
    (hab : a ≠ b) : 15 * ((1 + a) * (1 + b)) ≤ 24 * (a * b) := by
  have hord : ∀ x y : ℕ, Odd x → Odd y → 3 ≤ x → x < y → 15 * ((1 + x) * (1 + y)) ≤ 24 * (x * y) := by
    rintro x y ⟨tx, rfl⟩ ⟨ty, rfl⟩ hx hxy
    have hy5 : 5 ≤ 2 * ty + 1 := by omega
    calc 15 * ((1 + (2 * tx + 1)) * (1 + (2 * ty + 1)))
        = (3 * (1 + (2 * tx + 1))) * (5 * (1 + (2 * ty + 1))) := by ring
      _ ≤ (4 * (2 * tx + 1)) * (6 * (2 * ty + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 24 * ((2 * tx + 1) * (2 * ty + 1)) := by ring
  rcases lt_or_gt_of_ne hab with h | h
  · exact hord a b ha hb ha3 h
  · have := hord b a hb ha hb3 h; linarith

private lemma three_odd_bound {a b c : ℕ} (ha : Odd a) (hb : Odd b) (hc : Odd c)
    (ha3 : 3 ≤ a) (hb3 : 3 ≤ b) (hc3 : 3 ≤ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    105 * ((1 + a) * (1 + b) * (1 + c)) ≤ 192 * (a * b * c) := by
  have hord : ∀ x y z : ℕ, Odd x → Odd y → Odd z → 3 ≤ x → x < y → y < z →
      105 * ((1 + x) * (1 + y) * (1 + z)) ≤ 192 * (x * y * z) := by
    rintro x y z ⟨tx, rfl⟩ ⟨ty, rfl⟩ ⟨tz, rfl⟩ hx hxy hyz
    have hy5 : 5 ≤ 2 * ty + 1 := by omega
    have hz7 : 7 ≤ 2 * tz + 1 := by omega
    calc 105 * ((1 + (2 * tx + 1)) * (1 + (2 * ty + 1)) * (1 + (2 * tz + 1)))
        = (3 * (1 + (2 * tx + 1))) * (5 * (1 + (2 * ty + 1))) * (7 * (1 + (2 * tz + 1))) := by ring
      _ ≤ (4 * (2 * tx + 1)) * (6 * (2 * ty + 1)) * (8 * (2 * tz + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ = 192 * ((2 * tx + 1) * (2 * ty + 1) * (2 * tz + 1)) := by ring
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact hord a b c ha hb hc ha3 h1 h3
  · have := hord a c b ha hc hb ha3 h2 h3; linarith
  · omega
  · have := hord c a b hc ha hb hc3 h2 h1; linarith
  · have := hord b a c hb ha hc hb3 h1 h2; linarith
  · omega
  · have := hord b c a hb hc ha hb3 h3 h2; linarith
  · have := hord c b a hc hb ha hc3 h3 h1; linarith


private lemma card_odd_primeFactors_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 := by
  have hpos : 0 < n := h.2
  have h1 := (prod_eq_two_mul_and_self h).1
  have hev : ∀ p ∈ n.primeFactors.erase 2, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp2, hp1⟩ := Finset.mem_erase.mp hp
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact hpo.pow.add_one
  have hdvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← h1, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hev).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hle
  omega

private lemma two_pow_add_one_dvd_odd_part {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := h.2
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega), hpos.ne'⟩
  have hbal := (prod_eq_two_mul_and_self h).1
  rw [← Finset.mul_prod_erase _ _ h2mem, Nat.factorization_def n Nat.prime_two] at hbal
  have hdvd_mul : 2 ^ padicValNat 2 n + 1 ∣ 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    have heq : 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) = 2 * n := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel' pow_padicValNat_dvd]
    rw [heq, ← hbal, add_comm]
    exact dvd_mul_right _ _
  have hnd2 : ¬ 2 ∣ 2 ^ padicValNat 2 n + 1 := by
    intro h2
    have h2pow : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2pow).mp h2
    omega
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hnd2).symm).pow_right _
  exact hcop.dvd_of_dvd_mul_left hdvd_mul

private lemma card_primeFactors_ge_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha4 : 4 ≤ padicValNat 2 n) : 5 ≤ n.primeFactors.card := by
  obtain ⟨hbal, hself⟩ := prod_eq_two_mul_and_self hn
  have hpos : 0 < n := hn.2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  set S := n.primeFactors.erase 2
  have hcard_eq : n.primeFactors.card = S.card + 1 := (Finset.card_erase_add_one h2mem).symm
  have ha_eq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2pow16 : 16 ≤ 2 ^ n.factorization 2 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [← Finset.mul_prod_erase _ _ h2mem] at hbal hself
  have hpe : ∀ p ∈ S, p * (1 + p ^ n.factorization p) ≤ (1 + p) * p ^ n.factorization p := by
    intro p hp
    have hpm : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have he1 : 1 ≤ n.factorization p :=
      (hpp.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors hpm)
    have hple : p ≤ p ^ n.factorization p := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpp.pos he1
    nlinarith
  have hprod_le : (∏ p ∈ S, p) * ∏ p ∈ S, (1 + p ^ n.factorization p) ≤
      (∏ p ∈ S, (1 + p)) * ∏ p ∈ S, p ^ n.factorization p := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' hpe
  have hmain_mul : (16 * ∏ p ∈ S, p) * (2 * (2 ^ n.factorization 2 * ∏ p ∈ S, p ^ n.factorization p)) ≤
      (17 * 2 ^ n.factorization 2) * ((∏ p ∈ S, (1 + p)) * ∏ p ∈ S, p ^ n.factorization p) := by
    rw [hself, ← hbal]
    have h16 : 16 * (1 + 2 ^ n.factorization 2) ≤ 17 * 2 ^ n.factorization 2 := by omega
    calc (16 * ∏ p ∈ S, p) * ((1 + 2 ^ n.factorization 2) * ∏ p ∈ S, (1 + p ^ n.factorization p))
        = (16 * (1 + 2 ^ n.factorization 2)) * ((∏ p ∈ S, p) * ∏ p ∈ S, (1 + p ^ n.factorization p)) := by ring
      _ ≤ (17 * 2 ^ n.factorization 2) * ((∏ p ∈ S, (1 + p)) * ∏ p ∈ S, p ^ n.factorization p) :=
          Nat.mul_le_mul h16 hprod_le
  have hKpos : 0 < 2 ^ n.factorization 2 * ∏ p ∈ S, p ^ n.factorization p := by
    rw [hself]; exact hpos
  have hineq : 32 * ∏ p ∈ S, p ≤ 17 * ∏ p ∈ S, (1 + p) := by
    have hrew : (32 * ∏ p ∈ S, p) * (2 ^ n.factorization 2 * ∏ p ∈ S, p ^ n.factorization p) ≤
        (17 * ∏ p ∈ S, (1 + p)) * (2 ^ n.factorization 2 * ∏ p ∈ S, p ^ n.factorization p) := by
      linarith
    exact Nat.le_of_mul_le_mul_right hrew hKpos
  have hSodd : ∀ p ∈ S, Odd p ∧ 3 ≤ p := by
    intro p hp
    have hne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    exact ⟨hpp.odd_of_ne_two hne2, lt_of_le_of_ne hpp.two_le hne2.symm⟩
  by_contra hlt
  have hScard : S.card ≤ 3 := by omega
  interval_cases hsc : S.card
  · rw [Finset.card_eq_zero.mp hsc] at hineq; simp at hineq
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hsc
    have ha3 : 3 ≤ a := (hSodd a (by simp [ha])).2
    rw [ha, Finset.prod_singleton, Finset.prod_singleton] at hineq
    omega
  · obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hsc
    obtain ⟨hao, ha3⟩ := hSodd a (by simp [hSab])
    obtain ⟨hbo, hb3⟩ := hSodd b (by simp [hSab])
    rw [hSab, Finset.prod_pair hab, Finset.prod_pair hab] at hineq
    have hbnd := two_odd_bound hao hbo ha3 hb3 hab
    nlinarith
  · obtain ⟨a, b, c, hab, hac, hbc, hSabc⟩ := Finset.card_eq_three.mp hsc
    obtain ⟨hao, ha3⟩ := hSodd a (by simp [hSabc])
    obtain ⟨hbo, hb3⟩ := hSodd b (by simp [hSabc])
    obtain ⟨hco, hc3⟩ := hSodd c (by simp [hSabc])
    have ha_not : a ∉ ({b, c} : Finset ℕ) := by simp [hab, hac]
    rw [hSabc, Finset.prod_insert ha_not, Finset.prod_pair hbc,
      Finset.prod_insert ha_not, Finset.prod_pair hbc] at hineq
    have hbnd := three_odd_bound hao hbo hco ha3 hb3 hc3 hab hac hbc
    nlinarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R9_H2_R2.H3 := fun _ hn ha =>
  ⟨card_primeFactors_ge_five hn (by omega),
    two_pow_add_one_dvd_odd_part hn (by omega),
    card_odd_primeFactors_le hn⟩
