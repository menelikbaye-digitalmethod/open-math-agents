import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3_H2_R1_H1_R41

/-! The exact odd prime powers are distinct and congruent to one modulo six.
Their spacing bounds their contribution to the unitary divisor sum. -/

open OMA.R_Erdos1052_erdos_1052_R1

namespace FreiBound

def ratio (q : ℕ) : ℚ := (1 + (q : ℚ)) / q

lemma ratio_nonneg (q : ℕ) : 0 ≤ ratio q := by
  unfold ratio
  positivity

lemma ratio_ge_one {q : ℕ} (hq : 0 < q) : 1 ≤ ratio q := by
  unfold ratio
  have h : (0 : ℚ) < q := by exact_mod_cast hq
  apply (le_div_iff₀ h).mpr
  linarith

lemma ratio_anti {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) : ratio y ≤ ratio x := by
  have hx' : (0 : ℚ) < x := by exact_mod_cast hx
  have hxy' : (x : ℚ) ≤ y := by exact_mod_cast hxy
  apply (div_le_div_iff₀ (hx'.trans_le hxy') hx').mpr
  nlinarith

def boundProduct : ℕ → ℚ
  | 0 => 1
  | k + 1 => ratio (6 * (k + 1) + 1) * boundProduct k

lemma boundProduct_nonneg (k : ℕ) : 0 ≤ boundProduct k := by
  induction k with
  | zero => norm_num [boundProduct]
  | succ k ih => exact mul_nonneg (ratio_nonneg _) ih

lemma boundProduct_mono : Monotone boundProduct := by
  apply monotone_nat_of_le_succ
  intro k
  exact le_mul_of_one_le_left (boundProduct_nonneg k) (ratio_ge_one (by omega))

lemma spaced_product (s : Finset ℕ) (hs : ∀ q ∈ s, 1 < q ∧ q % 6 = 1) :
    ∏ q ∈ s, ratio q ≤ boundProduct s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp [boundProduct]
  | insert q s hmax ih =>
    have hq := hs q (Finset.mem_insert_self _ _)
    have hs' := fun x (hx : x ∈ s) => hs x (Finset.mem_insert_of_mem hx)
    have hc : s.card ≤ (Finset.Ico 1 (q / 6)).card := by
      apply Finset.card_le_card_of_injOn (fun x : ℕ => x / 6)
      · intro x hx
        have := hs' x hx
        have := hmax x hx
        apply Finset.mem_Ico.mpr
        dsimp
        omega
      · intro x hx y hy hxy
        have := hs' x hx
        have := hs' y hy
        change x / 6 = y / 6 at hxy
        omega
    rw [Nat.card_Ico] at hc
    have hrank : 6 * (s.card + 1) + 1 ≤ q := by omega
    have hnot : q ∉ s := fun h => (hmax q h).false
    rw [Finset.prod_insert hnot, Finset.card_insert_of_notMem hnot, boundProduct]
    exact mul_le_mul (ratio_anti (by omega) hrank) (ih hs')
      (Finset.prod_nonneg fun i _ => ratio_nonneg i) (ratio_nonneg _)

lemma small_bound {a : ℕ} (ha : 2 ≤ a) (h48 : a ≤ 48) :
    ratio (2 ^ a) * boundProduct (a + 1) < 2 := by
  by_cases h : a ≤ 8
  · calc
      _ ≤ ratio (2 ^ 2) * boundProduct 9 :=
        mul_le_mul (ratio_anti (by decide) (Nat.pow_le_pow_right (by decide) ha))
          (boundProduct_mono (by omega)) (boundProduct_nonneg _) (ratio_nonneg _)
      _ < 2 := by decide +kernel
  · calc
      _ ≤ ratio (2 ^ 9) * boundProduct 49 :=
        mul_le_mul (ratio_anti (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
          (boundProduct_mono (by omega)) (boundProduct_nonneg _) (ratio_nonneg _)
      _ < 2 := by decide +kernel

lemma perfect_ratio {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, ratio (p ^ n.factorization p) = 2 := by
  have hd : ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  have hu : ∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ)) = 2 * n := by
    exact_mod_cast prod_eq_two_mul hn
  simp only [ratio, Finset.prod_div_distrib, hu, hd]
  have h : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  field_simp

lemma exact_power_mod {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have hd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have hu : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hp
  have h0 : ¬ 3 ∣ p ^ n.factorization p := fun h => h3 (h.trans hd)
  have h1 : ¬ 3 ∣ 1 + p ^ n.factorization p := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp (h.trans hu) with h2 | hn'
    · omega
    · exact h3 hn'
  omega

lemma odd_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    ∏ p ∈ n.primeFactors.erase 2, ratio (p ^ n.factorization p) ≤
      boundProduct (padicValNat 2 n + 1) := by
  let s := n.primeFactors.erase 2
  let f := fun p : ℕ => p ^ n.factorization p
  have hexp {p : ℕ} (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 :=
    ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors hp)).ne'
  have hinj : Set.InjOn f (s : Set ℕ) := by
    intro p hp r hr he
    have hp' := Finset.mem_of_mem_erase hp
    have hr' := Finset.mem_of_mem_erase hr
    have hpr := congrArg Nat.primeFactors he
    change (p ^ n.factorization p).primeFactors = (r ^ n.factorization r).primeFactors at hpr
    simpa [Nat.primeFactors_prime_pow (hexp hp') (Nat.prime_of_mem_primeFactors hp'),
      Nat.primeFactors_prime_pow (hexp hr') (Nat.prime_of_mem_primeFactors hr')] using hpr
  have hs : ∀ q ∈ s.image f, 1 < q ∧ q % 6 = 1 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp2, hp'⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hp'
    have hodd : Odd (f p) := (hprime.odd_of_ne_two hp2).pow
    have hmod : f p % 3 = 1 := exact_power_mod hn h3 hp'
    have hodd' := Nat.odd_iff.mp hodd
    refine ⟨one_lt_pow₀ hprime.one_lt (hexp hp'), ?_⟩
    have h6 := Nat.mod_lt (f p) (by decide : 0 < 6)
    have htwo := Nat.mod_mod_of_dvd (f p) (by decide : 2 ∣ 6)
    have hthree := Nat.mod_mod_of_dvd (f p) (by decide : 3 ∣ 6)
    omega
  have hb := spaced_product _ hs
  rw [Finset.prod_image hinj, Finset.card_image_of_injOn hinj] at hb
  apply hb.trans (boundProduct_mono ?_)
  simpa only [s, Finset.filter_ne'] using card_odd_primeFactors_le hn

end FreiBound

open FreiBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3_H2_R1_H1_R41.H1 := by
  intro n hn h3
  have hu := perfect_ratio hn
  have hb := odd_product hn h3
  have hval := Nat.factorization_def n Nat.prime_two
  have htwo : 2 ∈ n.primeFactors := by
    by_contra h
    have hnd : ¬ 2 ∣ n := fun hd => h (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn.2.ne'⟩)
    have hz : padicValNat 2 n = 0 := hval.symm.trans (Nat.factorization_eq_zero_of_not_dvd hnd)
    rw [Finset.erase_eq_of_notMem h, hu, hz] at hb
    exact (by decide +kernel : boundProduct (0 + 1) < 2).not_ge hb
  have hm := exact_power_mod hn h3 htwo
  rw [hval] at hm
  have he : Even (padicValNat 2 n) := by
    by_contra h
    have ho := Nat.not_even_iff_odd.mp h
    have hd : 3 ∣ 2 ^ padicValNat 2 n + 1 := by
      simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow 2 1
    omega
  refine ⟨he, ?_, fun p hp _ => exact_power_mod hn h3 hp⟩
  by_contra hlt
  have hpos := Nat.prime_two.factorization_pos_of_dvd hn.2.ne'
    (Nat.dvd_of_mem_primeFactors htwo)
  rw [hval] at hpos
  obtain ⟨k, hk⟩ := he
  have hlt' := small_bound (a := padicValNat 2 n) (by omega) (by omega)
  have hsplit := Finset.mul_prod_erase n.primeFactors
    (fun p => ratio (p ^ n.factorization p)) htwo
  rw [hu, hval] at hsplit
  exact hlt'.not_ge (hsplit ▸ mul_le_mul_of_nonneg_left hb (ratio_nonneg _))
