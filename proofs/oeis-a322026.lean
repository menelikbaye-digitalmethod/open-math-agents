import OMAStatements.S_oeis_a322026
import Mathlib

open OMA.S_oeis_a322026
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace OMA.S_oeis_a322026.Proof

private lemma a_one : a 1 = 1 := by
  simp [a]

private lemma a_eq_of_key_eq : ∀ n : ℕ, ∀ m : ℕ, 1 ≤ m → m ≤ n → key m = key n → a m = a n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m hm hmn hkey
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hm_mem : m ∈ (Finset.Icc 1 k).filter (fun j => key j = key (k + 1)) := by
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hm, by omega⟩, hkey⟩
      have hne : ((Finset.Icc 1 k).filter (fun j => key j = key (k + 1))).Nonempty :=
        ⟨m, hm_mem⟩
      set prev := (Finset.Icc 1 k).filter (fun j => key j = key (k + 1))
      set j₀ := prev.min' hne
      have hj₀_mem := Finset.min'_mem prev hne
      have hj₀_le_m : j₀ ≤ m := Finset.min'_le prev m hm_mem
      have hj₀_pos : 1 ≤ j₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₀_mem).1).1
      have hj₀_key : key j₀ = key (k + 1) := (Finset.mem_filter.mp hj₀_mem).2
      have ha_succ : a (k + 1) = a j₀ := by
        rw [a]
        simp [prev, hne, j₀]
      rw [ha_succ]
      exact (ih m hlt j₀ hj₀_pos hj₀_le_m (hj₀_key.trans hkey.symm)).symm

private lemma a_eq_of_key_eq' {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : key i = key j) :
    a i = a j := by
  rcases le_total i j with hij | hji
  · exact a_eq_of_key_eq j i hi hij h
  · exact (a_eq_of_key_eq i j hj hji h.symm).symm

private def smoothPart (n : ℕ) : ℕ :=
  2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n

private lemma smoothPart_pos (n : ℕ) : 1 ≤ smoothPart n := by
  unfold smoothPart
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

private lemma smoothPart_dvd (n : ℕ) : smoothPart n ∣ n := by
  unfold smoothPart
  have h2 : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have h3 : 3 ^ padicValNat 3 n ∣ n := pow_padicValNat_dvd
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n) (3 ^ padicValNat 3 n) :=
    (by decide : Nat.Coprime 2 3).pow _ _
  exact hcop.mul_dvd_of_dvd_of_dvd h2 h3

private lemma key_smoothPart (n : ℕ) : key (smoothPart n) = key n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  unfold key smoothPart
  ext
  · dsimp only
    rw [padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow]
    have hcop : ¬ (2 ∣ 3 ^ padicValNat 3 n) := by
      intro h
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h
      omega
    rw [padicValNat.eq_zero_of_not_dvd hcop, add_zero]
  · dsimp only
    rw [padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow]
    have hcop : ¬ (3 ∣ 2 ^ padicValNat 2 n) := by
      intro h
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
      omega
    rw [padicValNat.eq_zero_of_not_dvd hcop, zero_add]

private lemma coprime_six_roughPart {n : ℕ} (hn : n ≠ 0) :
    Nat.Coprime (n / smoothPart n) 6 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdvd := smoothPart_dvd n
  have hmul : smoothPart n * (n / smoothPart n) = n := Nat.mul_div_cancel' hdvd
  have hne : n / smoothPart n ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hn hmul.symm
  have hnot2 : ¬ (2 ∣ n / smoothPart n) := by
    intro h2
    have hval := congrArg (fun x => padicValNat 2 x) hmul
    rw [padicValNat.mul (Nat.pos_iff_ne_zero.mp (smoothPart_pos n)) hne] at hval
    have hs2 : padicValNat 2 (smoothPart n) = padicValNat 2 n := by
      simpa [key] using congrArg Prod.fst (key_smoothPart n)
    have hpos : 0 < padicValNat 2 (n / smoothPart n) :=
      one_le_padicValNat_of_dvd hne h2
    omega
  have hnot3 : ¬ (3 ∣ n / smoothPart n) := by
    intro h3
    have hval := congrArg (fun x => padicValNat 3 x) hmul
    rw [padicValNat.mul (Nat.pos_iff_ne_zero.mp (smoothPart_pos n)) hne] at hval
    have hs3 : padicValNat 3 (smoothPart n) = padicValNat 3 n := by
      simpa [key] using congrArg Prod.snd (key_smoothPart n)
    have hpos : 0 < padicValNat 3 (n / smoothPart n) :=
      one_le_padicValNat_of_dvd hne h3
    omega
  have hc2 : Nat.Coprime (n / smoothPart n) 2 :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2 |>.symm
  have hc3 : Nat.Coprime (n / smoothPart n) 3 :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnot3 |>.symm
  exact hc2.mul_right hc3

private lemma key_mul_coprime_six {m r : ℕ} (hm : m ≠ 0) (hr : Nat.Coprime r 6) :
    key (m * r) = key m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hr0 : r ≠ 0 := by
    intro h0; subst h0; simp at hr
  have hnot2 : ¬ (2 ∣ r) := by
    intro h2
    have h26 : 2 ∣ 6 := by decide
    have := Nat.dvd_gcd h2 h26
    rw [hr.gcd_eq_one] at this; omega
  have hnot3 : ¬ (3 ∣ r) := by
    intro h3
    have h36 : 3 ∣ 6 := by decide
    have := Nat.dvd_gcd h3 h36
    rw [hr.gcd_eq_one] at this; omega
  unfold key
  ext
  · dsimp only
    rw [padicValNat.mul hm hr0, padicValNat.eq_zero_of_not_dvd hnot2, add_zero]
  · dsimp only
    rw [padicValNat.mul hm hr0, padicValNat.eq_zero_of_not_dvd hnot3, add_zero]

private lemma a_mul_coprime_six {m r : ℕ} (hm : 1 ≤ m) (hr : Nat.Coprime r 6) :
    a (m * r) = a m := by
  have hr_pos : 1 ≤ r := by
    by_contra h
    have hr0 : r = 0 := by omega
    subst hr0; simp at hr
  have hmr : 1 ≤ m * r := Nat.mul_pos hm hr_pos
  exact a_eq_of_key_eq' hmr hm (key_mul_coprime_six (by omega) hr)

private lemma sum_a_dirichletInv (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, (a (n / d) : ℤ) * dirichletInv d) = if n = 1 then 1 else 0 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp [a_one, dirichletInv]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hne : k + 2 ≠ 1 := by omega
    rw [if_neg hne]
    have hmem : k + 2 ∈ (k + 2).divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    have hsplit : (k + 2).divisors = insert (k + 2) (k + 2).properDivisors := by
      ext d
      simp only [Finset.mem_insert, Nat.mem_divisors, Nat.mem_properDivisors]
      constructor
      · intro ⟨hd, _⟩
        rcases eq_or_lt_of_le (Nat.le_of_dvd (by omega) hd) with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hd, hlt⟩
      · rintro (rfl | ⟨hd, _⟩)
        · exact ⟨dvd_rfl, by omega⟩
        · exact ⟨hd, by omega⟩
    have hnotmem : k + 2 ∉ (k + 2).properDivisors := by
      simp [Nat.mem_properDivisors]
    rw [hsplit, Finset.sum_insert hnotmem, Nat.div_self (by omega), a_one]
    simp only [Nat.cast_one, one_mul]
    rw [dirichletInv]
    have hattach :
        (∑ d ∈ (k + 2).properDivisors.attach, (a ((k + 2) / d.1) : ℤ) * dirichletInv d.1) =
        ∑ d ∈ (k + 2).properDivisors, (a ((k + 2) / d) : ℤ) * dirichletInv d := by
      exact Finset.sum_attach (k + 2).properDivisors (fun d => (a ((k + 2) / d) : ℤ) * dirichletInv d)
    rw [hattach]
    ring

private def hFunc (n : ℕ) : ℤ :=
  if n = 0 then 0 else dirichletInv (smoothPart n) * μ (n / smoothPart n)

private lemma smoothPart_coprime_rough {n : ℕ} (hn : n ≠ 0) :
    Nat.Coprime (smoothPart n) (n / smoothPart n) := by
  have hc := coprime_six_roughPart hn
  have hc2 : Nat.Coprime 2 (n / smoothPart n) := (hc.coprime_dvd_right (by decide : 2 ∣ 6)).symm
  have hc3 : Nat.Coprime 3 (n / smoothPart n) := (hc.coprime_dvd_right (by decide : 3 ∣ 6)).symm
  unfold smoothPart
  exact (hc2.pow_left _).mul_left (hc3.pow_left _)

private lemma smoothPart_mul_of_smooth_coprime {m r : ℕ}
    (hm : m = smoothPart m) (hr : Nat.Coprime r 6) :
    smoothPart (m * r) = m := by
  have hne : m ≠ 0 := by
    rw [hm]; exact Nat.pos_iff_ne_zero.mp (smoothPart_pos m)
  have hk := key_mul_coprime_six hne hr
  unfold smoothPart
  have h1 := congrArg Prod.fst hk
  have h2 := congrArg Prod.snd hk
  unfold key at h1 h2
  dsimp at h1 h2
  rw [h1, h2]
  exact hm.symm

private lemma is_smooth_of_dvd_smooth {n d : ℕ} (hd : d ∣ smoothPart n) :
    d = smoothPart d := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.pos_iff_ne_zero.mp (smoothPart_pos n)) hd
  have hcop : Nat.Coprime (d / smoothPart d) 6 := coprime_six_roughPart hd0
  have hsm_dvd : smoothPart d ∣ d := smoothPart_dvd d
  have hdiv_dvd : d / smoothPart d ∣ smoothPart n :=
    dvd_trans (Nat.div_dvd_of_dvd hsm_dvd) hd
  have hcop_sn : Nat.Coprime (d / smoothPart d) (smoothPart n) := by
    have hc2 : Nat.Coprime (d / smoothPart d) 2 := hcop.coprime_dvd_right (by decide : 2 ∣ 6)
    have hc3 : Nat.Coprime (d / smoothPart d) 3 := hcop.coprime_dvd_right (by decide : 3 ∣ 6)
    unfold smoothPart
    exact (hc2.pow_right _).mul_right (hc3.pow_right _)
  have h1 : d / smoothPart d = 1 :=
    Nat.eq_one_of_dvd_one (hcop_sn.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdiv_dvd)
  have hmul := Nat.mul_div_cancel' hsm_dvd
  rw [h1, mul_one] at hmul
  exact hmul.symm

private lemma sum_a_hFunc (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, (a (n / d) : ℤ) * hFunc d) = if n = 1 then 1 else 0 := by
  have hn0 : n ≠ 0 := by omega
  set m := smoothPart n
  set r := n / smoothPart n
  have hm_pos : 1 ≤ m := smoothPart_pos n
  have hmr : m * r = n := Nat.mul_div_cancel' (smoothPart_dvd n)
  have hcop : Nat.Coprime m r := smoothPart_coprime_rough hn0
  have hr6 : Nat.Coprime r 6 := coprime_six_roughPart hn0
  have hr_pos : 1 ≤ r := by
    by_contra h
    have hr0 : r = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h)
    rw [hr0, mul_zero] at hmr; exact hn0 hmr.symm
  have hbij : (m * r).divisors = (m.divisors ×ˢ r.divisors).image (fun p => p.1 * p.2) := by
    ext d
    simp only [Finset.mem_image, Finset.mem_product, Nat.mem_divisors]
    constructor
    · intro ⟨hd, _⟩
      refine ⟨(Nat.gcd d m, Nat.gcd d r),
        ⟨⟨Nat.gcd_dvd_right d m, Nat.pos_iff_ne_zero.mp hm_pos⟩,
         ⟨Nat.gcd_dvd_right d r, Nat.pos_iff_ne_zero.mp hr_pos⟩⟩, ?_⟩
      have h1 : Nat.gcd d m * Nat.gcd d r = Nat.gcd d (m * r) := (hcop.gcd_mul d).symm
      rw [h1, Nat.gcd_eq_left hd]
    · rintro ⟨⟨x, y⟩, ⟨⟨hx, _⟩, ⟨hy, _⟩⟩, rfl⟩
      exact ⟨mul_dvd_mul hx hy, Nat.pos_iff_ne_zero.mp (Nat.mul_pos hm_pos hr_pos)⟩
  have hinj : ∀ p₁ ∈ m.divisors ×ˢ r.divisors, ∀ p₂ ∈ m.divisors ×ˢ r.divisors,
      p₁.1 * p₁.2 = p₂.1 * p₂.2 → p₁ = p₂ := by
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
    simp only [Finset.mem_product, Nat.mem_divisors] at h₁ h₂
    have hx₁ : x₁ ∣ m := h₁.1.1
    have hy₁ : y₁ ∣ r := h₁.2.1
    have hx₂ : x₂ ∣ m := h₂.1.1
    have hy₂ : y₂ ∣ r := h₂.2.1
    have hc12 : Nat.Coprime x₁ y₂ := (hcop.coprime_dvd_left hx₁).coprime_dvd_right hy₂
    have hc21 : Nat.Coprime x₂ y₁ := (hcop.coprime_dvd_left hx₂).coprime_dvd_right hy₁
    have hxeq : x₁ = x₂ := by
      apply Nat.dvd_antisymm
      · exact hc12.dvd_of_dvd_mul_right ⟨y₁, by linarith⟩
      · exact hc21.dvd_of_dvd_mul_right ⟨y₂, by linarith⟩
    have hyeq : y₁ = y₂ := by
      have hx1pos : 0 < x₁ := Nat.pos_of_dvd_of_pos hx₁ hm_pos
      exact Nat.eq_of_mul_eq_mul_left hx1pos (by rw [← hxeq] at heq; exact heq)
    exact Prod.ext hxeq hyeq
  rw [← hmr, hbij, Finset.sum_image (fun p₁ h₁ p₂ h₂ heq => hinj p₁ h₁ p₂ h₂ heq),
    Finset.sum_product]
  have hterm : ∀ d₁ ∈ m.divisors, ∀ d₂ ∈ r.divisors,
      (a (m * r / (d₁ * d₂)) : ℤ) * hFunc (d₁ * d₂) =
      ((a (m / d₁) : ℤ) * dirichletInv d₁) * (μ d₂ : ℤ) := by
    intro d₁ hd₁ d₂ hd₂
    have hd₁_dvd : d₁ ∣ m := (Nat.mem_divisors.mp hd₁).1
    have hd₂_dvd : d₂ ∣ r := (Nat.mem_divisors.mp hd₂).1
    have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_dvd_of_pos hd₁_dvd hm_pos
    have hd₂_pos : 1 ≤ d₂ := Nat.pos_of_dvd_of_pos hd₂_dvd hr_pos
    have hd₁_sm : d₁ = smoothPart d₁ := is_smooth_of_dvd_smooth hd₁_dvd
    have hd₂_6 : Nat.Coprime d₂ 6 := hr6.coprime_dvd_left hd₂_dvd
    have hquot : m * r / (d₁ * d₂) = (m / d₁) * (r / d₂) := by
      have h1 : m = d₁ * (m / d₁) := (Nat.mul_div_cancel' hd₁_dvd).symm
      have h2 : r = d₂ * (r / d₂) := (Nat.mul_div_cancel' hd₂_dvd).symm
      conv_lhs => rw [h1, h2]
      have hre : d₁ * (m / d₁) * (d₂ * (r / d₂)) = (d₁ * d₂) * ((m / d₁) * (r / d₂)) := by ring
      rw [hre, Nat.mul_div_cancel_left _ (Nat.mul_pos hd₁_pos hd₂_pos)]
    have hrdiv_6 : Nat.Coprime (r / d₂) 6 := hr6.coprime_dvd_left (Nat.div_dvd_of_dvd hd₂_dvd)
    have hmd₁_pos : 1 ≤ m / d₁ := Nat.div_pos (Nat.le_of_dvd hm_pos hd₁_dvd) hd₁_pos
    have ha_eq : a (m * r / (d₁ * d₂)) = a (m / d₁) := by
      rw [hquot]
      exact a_mul_coprime_six hmd₁_pos hrdiv_6
    have hsm_d : smoothPart (d₁ * d₂) = d₁ := smoothPart_mul_of_smooth_coprime hd₁_sm hd₂_6
    have hh_eq : hFunc (d₁ * d₂) = dirichletInv d₁ * μ d₂ := by
      unfold hFunc
      rw [if_neg (Nat.pos_iff_ne_zero.mp (Nat.mul_pos hd₁_pos hd₂_pos)), hsm_d,
        Nat.mul_div_cancel_left _ hd₁_pos]
    rw [ha_eq, hh_eq]
    ring
  have hsum :
      (∑ x ∈ m.divisors, ∑ y ∈ r.divisors, (a (m * r / (x * y)) : ℤ) * hFunc (x * y)) =
      (∑ x ∈ m.divisors, (a (m / x) : ℤ) * dirichletInv x) * (∑ y ∈ r.divisors, (μ y : ℤ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y hy => hterm x hx y hy
  rw [hsum, sum_a_dirichletInv m hm_pos]
  have hmu : (∑ y ∈ r.divisors, (μ y : ℤ)) = if r = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  rw [hmu]
  by_cases hm1 : m = 1
  · by_cases hr1 : r = 1
    · simp [hm1, hr1]
    · simp [hm1, hr1]
  · have hmr1 : m * r ≠ 1 := by
      intro h; exact hm1 (Nat.eq_one_of_mul_eq_one_right h)
    simp [hm1, hmr1]

private lemma dirichletInv_eq_hFunc : ∀ n : ℕ, 1 ≤ n → dirichletInv n = hFunc n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have h1 := sum_a_dirichletInv n hn
    have h2 := sum_a_hFunc n hn
    have hdiff : ∑ d ∈ n.divisors, (a (n / d) : ℤ) * (dirichletInv d - hFunc d) = 0 := by
      have : ∑ d ∈ n.divisors, (a (n / d) : ℤ) * (dirichletInv d - hFunc d) =
          (∑ d ∈ n.divisors, (a (n / d) : ℤ) * dirichletInv d) -
          (∑ d ∈ n.divisors, (a (n / d) : ℤ) * hFunc d) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        ring
      rw [this, h1, h2, sub_self]
    have hsplit : n.divisors = insert n n.properDivisors := by
      ext d
      simp only [Finset.mem_insert, Nat.mem_divisors, Nat.mem_properDivisors]
      constructor
      · intro ⟨hd, _⟩
        rcases eq_or_lt_of_le (Nat.le_of_dvd (by omega) hd) with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hd, hlt⟩
      · rintro (rfl | ⟨hd, _⟩)
        · exact ⟨dvd_rfl, by omega⟩
        · exact ⟨hd, by omega⟩
    have hnotmem : n ∉ n.properDivisors := by simp [Nat.mem_properDivisors]
    rw [hsplit, Finset.sum_insert hnotmem, Nat.div_self (by omega), a_one] at hdiff
    have hzero : ∑ d ∈ n.properDivisors, (a (n / d) : ℤ) * (dirichletInv d - hFunc d) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hd_dvd : d ∣ n := (Nat.mem_properDivisors.mp hd).1
      have hd_lt : d < n := (Nat.mem_properDivisors.mp hd).2
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      rw [ih d hd_lt hd_pos, sub_self, mul_zero]
    rw [hzero, add_zero, Nat.cast_one, one_mul] at hdiff
    linarith

private lemma dirichletInv_25_mul {n : ℕ} (hn : 1 ≤ n) : dirichletInv (25 * n) = 0 := by
  rw [dirichletInv_eq_hFunc (25 * n) (by omega)]
  unfold hFunc
  rw [if_neg (by omega)]
  have hcop25 : Nat.Coprime 25 6 := by decide
  have hk : key (25 * n) = key n := by
    rw [mul_comm]
    exact key_mul_coprime_six (by omega) hcop25
  have hsm : smoothPart (25 * n) = smoothPart n := by
    unfold smoothPart
    have h1 := congrArg Prod.fst hk
    have h2 := congrArg Prod.snd hk
    unfold key at h1 h2
    dsimp at h1 h2
    rw [h1, h2]
  rw [hsm]
  have hdvd_n : smoothPart n ∣ n := smoothPart_dvd n
  have hquot : 25 * n / smoothPart n = 25 * (n / smoothPart n) :=
    Nat.mul_div_assoc 25 hdvd_n
  rw [hquot]
  have hnsq : ¬ Squarefree (25 * (n / smoothPart n)) := by
    intro hsq
    have h5 : 5 * 5 ∣ 25 * (n / smoothPart n) := ⟨n / smoothPart n, by ring⟩
    have hu := hsq 5 h5
    exact (by decide : ¬ IsUnit (5 : ℕ)) hu
  rw [moebius_eq_zero_of_not_squarefree hnsq, mul_zero]

end OMA.S_oeis_a322026.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a322026.main := by
  intro n hn
  unfold OMA.S_oeis_a322026.a323884
  rw [OMA.S_oeis_a322026.Proof.dirichletInv_25_mul hn, add_zero]
  have hcop : Nat.Coprime 25 6 := by decide
  have ha : OMA.S_oeis_a322026.a (25 * n) = OMA.S_oeis_a322026.a n := by
    rw [mul_comm]
    exact OMA.S_oeis_a322026.Proof.a_mul_coprime_six hn hcop
  rw [ha]

