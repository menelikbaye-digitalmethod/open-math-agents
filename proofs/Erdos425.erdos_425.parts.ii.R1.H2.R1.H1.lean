import OMAReductions.R_Erdos425_erdos_425_parts_ii_R1_H2_R1
import Mathlib

/-! Erdos 1938 upper bound for sets with distinct pairwise products. -/

-- Step Erdos425.erdos_425.parts.ii.R1.H2.R1.H1: Erdos 1938 bound for distinct pairwise products
-- Credit: @flash631

namespace OMA_Proof_Erdos425_H1

private lemma prime_filter_card_le_primeCounting (n : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p ≤ n ∧ p.Prime) : P.card ≤ Nat.primeCounting n := by
  change P.card ≤ Nat.count Nat.Prime (n + 1)
  rw [Nat.count_eq_card_filter_range]
  refine Finset.card_le_card fun p hp => ?_
  obtain ⟨hle, hpr⟩ := hP p hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩

private lemma c4_free_of_mul_image (A S : Finset ℕ) (hA : Erdos425.RProductsDistinct 2 A)
    (hSA : S ⊆ A) (f : ℕ → ℕ × ℕ) (hf : ∀ a ∈ S, (f a).1 * (f a).2 = a) :
    (S.image f).card = S.card ∧
      ∀ x₁ x₂ y₁ y₂, x₁ ≠ x₂ → y₁ ≠ y₂ →
        (x₁, y₁) ∈ S.image f → (x₁, y₂) ∈ S.image f →
        (x₂, y₁) ∈ S.image f → (x₂, y₂) ∉ S.image f := by
  refine ⟨?_, ?_⟩
  · refine Finset.card_image_of_injOn fun a₁ ha₁ a₂ ha₂ heq => ?_
    have h1 := hf a₁ ha₁
    have h2 := hf a₂ ha₂
    rw [heq] at h1
    exact h1.symm.trans h2
  · intro x₁ x₂ y₁ y₂ hx hy h11 h12 h21 h22
    obtain ⟨a₁₁, ha₁₁, hf₁₁⟩ := Finset.mem_image.mp h11
    obtain ⟨a₁₂, ha₁₂, hf₁₂⟩ := Finset.mem_image.mp h12
    obtain ⟨a₂₁, ha₂₁, hf₂₁⟩ := Finset.mem_image.mp h21
    obtain ⟨a₂₂, ha₂₂, hf₂₂⟩ := Finset.mem_image.mp h22
    have hm₁₁ : x₁ * y₁ = a₁₁ := by simpa [hf₁₁] using hf a₁₁ ha₁₁
    have hm₁₂ : x₁ * y₂ = a₁₂ := by simpa [hf₁₂] using hf a₁₂ ha₁₂
    have hm₂₁ : x₂ * y₁ = a₂₁ := by simpa [hf₂₁] using hf a₂₁ ha₂₁
    have hm₂₂ : x₂ * y₂ = a₂₂ := by simpa [hf₂₂] using hf a₂₂ ha₂₂
    have hne_11_22 : a₁₁ ≠ a₂₂ := by
      intro h
      rw [h, hf₂₂] at hf₁₁
      exact hx (Prod.mk.inj hf₁₁).1.symm
    have hne_12_21 : a₁₂ ≠ a₂₁ := by
      intro h
      rw [h, hf₂₁] at hf₁₂
      exact hx (Prod.mk.inj hf₁₂).1.symm
    have hne_11_12 : a₁₁ ≠ a₁₂ := by
      intro h
      rw [h, hf₁₂] at hf₁₁
      exact hy (Prod.mk.inj hf₁₁).2.symm
    have hne_11_21 : a₁₁ ≠ a₂₁ := by
      intro h
      rw [h, hf₂₁] at hf₁₁
      exact hx (Prod.mk.inj hf₁₁).1.symm
    have hU : ({a₁₁, a₂₂} : Finset ℕ) ⊆ A := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hSA ha₁₁
      · exact hSA ha₂₂
    have hV : ({a₁₂, a₂₁} : Finset ℕ) ⊆ A := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hSA ha₁₂
      · exact hSA ha₂₁
    have hprod : ({a₁₁, a₂₂} : Finset ℕ).prod id = ({a₁₂, a₂₁} : Finset ℕ).prod id := by
      rw [Finset.prod_pair hne_11_22, Finset.prod_pair hne_12_21]
      simp only [id_eq]
      rw [← hm₁₁, ← hm₂₂, ← hm₁₂, ← hm₂₁]
      ring
    have heq : ({a₁₁, a₂₂} : Finset ℕ) = {a₁₂, a₂₁} :=
      hA hU hV (Finset.card_pair hne_11_22) (Finset.card_pair hne_12_21) hprod
    have hmem : a₁₁ ∈ ({a₁₂, a₂₁} : Finset ℕ) := by
      rw [← heq]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact hne_11_12 h
    · exact hne_11_21 h

private lemma c4_free_sum_offDiag_le (X Y : Finset ℕ) (E : Finset (ℕ × ℕ))
    (hE : E ⊆ X ×ˢ Y)
    (hC4 : ∀ x₁ x₂ y₁ y₂, x₁ ≠ x₂ → y₁ ≠ y₂ →
      (x₁, y₁) ∈ E → (x₁, y₂) ∈ E → (x₂, y₁) ∈ E → (x₂, y₂) ∉ E) :
    E.card = ∑ y ∈ Y, (X.filter (fun x => (x, y) ∈ E)).card ∧
      ∑ y ∈ Y, ((X.filter (fun x => (x, y) ∈ E)).card * (X.filter (fun x => (x, y) ∈ E)).card -
        (X.filter (fun x => (x, y) ∈ E)).card) ≤ X.card * X.card := by
  let N : ℕ → Finset ℕ := fun y => X.filter (fun x => (x, y) ∈ E)
  have hsum : E.card = ∑ y ∈ Y, (N y).card := by
    have hmaps : (E : Set (ℕ × ℕ)).MapsTo Prod.snd (Y : Set ℕ) := by
      intro p hp
      have hp' := hE (Finset.mem_coe.mp hp)
      exact Finset.mem_coe.mpr (Finset.mem_product.mp hp').2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpE, hp2⟩ := Finset.mem_filter.mp hp
      have hpX : p.1 ∈ X := (Finset.mem_product.mp (hE hpE)).1
      refine Finset.mem_filter.mpr ⟨hpX, ?_⟩
      simpa [← hp2] using hpE
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 : p₁.2 = y := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.2 = y := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext h (h1.trans h2.symm)
    · intro x hx
      obtain ⟨_, hxE⟩ := Finset.mem_filter.mp hx
      exact ⟨(x, y), Finset.mem_filter.mpr ⟨hxE, rfl⟩, rfl⟩
  refine ⟨hsum, ?_⟩
  have hdisj : (Y : Set ℕ).PairwiseDisjoint (fun y => (N y).offDiag) := by
    intro y₁ _ y₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [Finset.mem_offDiag] at hp₁ hp₂
    obtain ⟨hx11, hx12, hne_x⟩ := hp₁
    obtain ⟨hx21, hx22, _⟩ := hp₂
    simp only [N, Finset.mem_filter] at hx11 hx12 hx21 hx22
    exact hC4 p.1 p.2 y₁ y₂ hne_x hne hx11.2 hx21.2 hx12.2 hx22.2
  have hsub : Y.biUnion (fun y => (N y).offDiag) ⊆ X.offDiag := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨y, _, hpy⟩ := hp
    rw [Finset.mem_offDiag] at hpy ⊢
    simp only [N, Finset.mem_filter] at hpy
    exact ⟨hpy.1.1, hpy.2.1.1, hpy.2.2⟩
  calc
    ∑ y ∈ Y, ((N y).card * (N y).card - (N y).card)
      = ∑ y ∈ Y, (N y).offDiag.card :=
          Finset.sum_congr rfl fun y _ => (Finset.offDiag_card (s := N y)).symm
    _ = (Y.biUnion (fun y => (N y).offDiag)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ X.offDiag.card := Finset.card_le_card hsub
    _ ≤ X.card * X.card := by
          rw [Finset.offDiag_card]
          exact Nat.sub_le _ _

private lemma c4_free_card_le_linear (X Y : Finset ℕ) (E : Finset (ℕ × ℕ))
    (hE : E ⊆ X ×ˢ Y)
    (hC4 : ∀ x₁ x₂ y₁ y₂, x₁ ≠ x₂ → y₁ ≠ y₂ →
      (x₁, y₁) ∈ E → (x₁, y₂) ∈ E → (x₂, y₁) ∈ E → (x₂, y₂) ∉ E) :
    E.card ≤ Y.card + X.card * X.card := by
  obtain ⟨hsum, hoff⟩ := c4_free_sum_offDiag_le X Y E hE hC4
  let N : ℕ → Finset ℕ := fun y => X.filter (fun x => (x, y) ∈ E)
  have haux : ∀ d : ℕ, d ≤ 1 + (d * d - d) := by
    intro d
    by_cases hd : d ≤ 1
    · omega
    · have h : 2 * d ≤ d * d := Nat.mul_le_mul_right d (by omega)
      omega
  rw [hsum]
  calc
    ∑ y ∈ Y, (N y).card
      ≤ ∑ y ∈ Y, (1 + ((N y).card * (N y).card - (N y).card)) :=
          Finset.sum_le_sum fun y _ => haux _
    _ = Y.card + ∑ y ∈ Y, ((N y).card * (N y).card - (N y).card) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ Y.card + X.card * X.card := Nat.add_le_add_left hoff Y.card

private lemma c4_free_card_le_kst (X Y : Finset ℕ) (E : Finset (ℕ × ℕ))
    (hE : E ⊆ X ×ˢ Y)
    (hC4 : ∀ x₁ x₂ y₁ y₂, x₁ ≠ x₂ → y₁ ≠ y₂ →
      (x₁, y₁) ∈ E → (x₁, y₂) ∈ E → (x₂, y₁) ∈ E → (x₂, y₂) ∉ E) :
    (E.card : ℝ) ≤ (Y.card : ℝ) + (X.card : ℝ) * Real.sqrt (Y.card : ℝ) := by
  obtain ⟨hsum, hoff⟩ := c4_free_sum_offDiag_le X Y E hE hC4
  let N : ℕ → Finset ℕ := fun y => X.filter (fun x => (x, y) ∈ E)
  have hsq_sum : ∑ y ∈ Y, (N y).card ^ 2 ≤ X.card ^ 2 + E.card := by
    have hsplit : ∑ y ∈ Y, (N y).card ^ 2 =
        (∑ y ∈ Y, ((N y).card * (N y).card - (N y).card)) + ∑ y ∈ Y, (N y).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [sq, Nat.sub_add_cancel (Nat.le_mul_self _)]
    rw [hsplit, ← hsum, sq]
    exact Nat.add_le_add_right hoff E.card
  have hcs : E.card ^ 2 ≤ Y.card * (X.card ^ 2 + E.card) := by
    calc
      E.card ^ 2 = (∑ y ∈ Y, (N y).card) ^ 2 := by rw [hsum]
      _ ≤ Y.card * ∑ y ∈ Y, (N y).card ^ 2 :=
            sq_sum_le_card_mul_sum_sq (s := Y) (f := fun y => (N y).card)
      _ ≤ Y.card * (X.card ^ 2 + E.card) := Nat.mul_le_mul_left Y.card hsq_sum
  have hcsR : (E.card : ℝ) ^ 2 ≤ (Y.card : ℝ) * ((X.card : ℝ) ^ 2 + (E.card : ℝ)) := by
    exact_mod_cast hcs
  by_contra hlt
  push Not at hlt
  set e : ℝ := (E.card : ℝ)
  set x : ℝ := (X.card : ℝ)
  set y : ℝ := (Y.card : ℝ)
  set r : ℝ := x * Real.sqrt y
  have hy0 : 0 ≤ y := Nat.cast_nonneg _
  have hr0 : 0 ≤ r := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hr2 : r ^ 2 = x ^ 2 * y := by
    simp only [r]
    rw [mul_pow, Real.sq_sqrt hy0]
  have hpos1 : 0 < e - r := by linarith
  have hpos2 : 0 < e - y := by linarith
  have hprod : 0 < (e - r) * (e - y) := mul_pos hpos1 hpos2
  have hnonneg : 0 ≤ r * (e - y - r) := mul_nonneg hr0 (by linarith)
  nlinarith

private lemma factorization_dichotomy (n a : ℕ) (hn : 1 ≤ n) (ha1 : 1 ≤ a) (han : a ≤ n)
    (ha0 : n ≤ a ^ 4) :
    (∃ p : ℕ, p.Prime ∧ n < p ^ 2 ∧ p ∣ a ∧ (a / p) ^ 4 < n) ∨
      (∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ x * y = a ∧ x ^ 2 ≤ n ∧ y ^ 4 ≤ n ^ 3) := by
  let D := a.divisors.filter (fun d => d ^ 4 ≤ n ^ 3)
  have h1D : 1 ∈ D := by
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd a, by omega⟩, ?_⟩
    have : 1 ≤ n ^ 3 := one_le_pow₀ hn
    simpa using this
  let u := D.max' ⟨1, h1D⟩
  have huD : u ∈ D := Finset.max'_mem D ⟨1, h1D⟩
  have hu_dvd : u ∣ a := (Nat.mem_divisors.mp (Finset.mem_filter.mp huD).1).1
  have hu4 : u ^ 4 ≤ n ^ 3 := (Finset.mem_filter.mp huD).2
  have hu1 : 1 ≤ u := Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at hu_dvd
    have ha0' : a = 0 := zero_dvd_iff.mp hu_dvd
    omega
  by_cases hlow : u ^ 4 < n
  · left
    let m := a / u
    have hum : u * m = a := Nat.mul_div_cancel' hu_dvd
    have hm_ne1 : m ≠ 1 := by
      intro hm1
      rw [hm1, mul_one] at hum
      rw [← hum] at ha0
      omega
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hum
      omega
    let p := m.minFac
    have hp_prime : p.Prime := Nat.minFac_prime hm_ne1
    have hp_dvd_m : p ∣ m := Nat.minFac_dvd m
    have hup_dvd : u * p ∣ a := by
      rw [← hum]
      exact mul_dvd_mul_left u hp_dvd_m
    have hu_lt_up : u < u * p := by
      have hp2 := hp_prime.two_le
      nlinarith
    have hup_gt : n ^ 3 < (u * p) ^ 4 := by
      by_contra hle
      push Not at hle
      have hmem : u * p ∈ D :=
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hup_dvd, by omega⟩, hle⟩
      have hmax : u * p ≤ u := Finset.le_max' D (u * p) hmem
      omega
    have hnp2 : n < p ^ 2 := by
      by_contra hle
      push Not at hle
      have hp4 : p ^ 4 ≤ n ^ 2 := by
        rw [show p ^ 4 = p ^ 2 * p ^ 2 by ring, show n ^ 2 = n * n by ring]
        exact Nat.mul_le_mul hle hle
      have hup4 : u ^ 4 * p ^ 4 ≤ n * n ^ 2 := Nat.mul_le_mul hlow.le hp4
      have heq1 : (u * p) ^ 4 = u ^ 4 * p ^ 4 := by ring
      have heq2 : n * n ^ 2 = n ^ 3 := by ring
      omega
    have hmp : m = p := by
      let r := m / p
      have hpr : p * r = m := Nat.mul_div_cancel' hp_dvd_m
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hpr
        omega
      have hr1 : r = 1 := by
        by_contra hr_ne1
        let q := r.minFac
        have hq_prime : q.Prime := Nat.minFac_prime hr_ne1
        have hq_dvd_r : q ∣ r := Nat.minFac_dvd r
        have hq_dvd_m : q ∣ m := hq_dvd_r.trans ⟨p, by rw [Nat.mul_comm]; exact hpr.symm⟩
        have hpq : p ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_m
        have hqr : q ≤ r := Nat.le_of_dvd hr_pos hq_dvd_r
        have hp2_le_m : p ^ 2 ≤ m := by
          rw [sq, ← hpr]
          exact Nat.mul_le_mul_left p (hpq.trans hqr)
        have hm_le_a : m ≤ a := by
          rw [← hum]
          exact Nat.le_mul_of_pos_left m (by omega)
        omega
      rw [hr1, mul_one] at hpr
      exact hpr.symm
    have hp_dvd_a : p ∣ a := ⟨u, by rw [Nat.mul_comm, ← hmp]; exact hum.symm⟩
    have ha_div_p : a / p = u := by
      rw [← hum, hmp]
      exact Nat.mul_div_cancel u hp_prime.pos
    exact ⟨p, hp_prime, hnp2, hp_dvd_a, by rw [ha_div_p]; exact hlow⟩
  · right
    push Not at hlow
    let v := a / u
    have huv : u * v = a := Nat.mul_div_cancel' hu_dvd
    have hv1 : 1 ≤ v := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at huv
      omega
    have hv4 : v ^ 4 ≤ n ^ 3 := by
      have h1 : (u * v) ^ 4 ≤ n ^ 4 := by
        rw [huv]
        exact Nat.pow_le_pow_left han 4
      have h2 : n * v ^ 4 ≤ u ^ 4 * v ^ 4 := Nat.mul_le_mul_right (v ^ 4) hlow
      have h3 : u ^ 4 * v ^ 4 = (u * v) ^ 4 := by ring
      have h4 : n ^ 4 = n * n ^ 3 := by ring
      have h5 : n * v ^ 4 ≤ n * n ^ 3 := by omega
      exact Nat.le_of_mul_le_mul_left h5 (by omega)
    by_cases huv_le : u ≤ v
    · refine ⟨u, v, hu1, hv1, huv, ?_, hv4⟩
      have : u * u ≤ u * v := Nat.mul_le_mul_left u huv_le
      rw [sq]
      omega
    · refine ⟨v, u, hv1, hu1, by rw [Nat.mul_comm]; exact huv, ?_, hu4⟩
      have hvv : v * v ≤ v * u := Nat.mul_le_mul_left v (by omega)
      rw [Nat.mul_comm v u, huv] at hvv
      rw [sq]
      omega

private lemma sqrt_two_pow (j : ℕ) : Real.sqrt ((2 : ℝ) ^ j) = (Real.sqrt 2) ^ j := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]

private lemma sum_inv_two_pow_eq (a m : ℕ) :
    ∑ j ∈ Finset.Icc a (a + m), (1 : ℝ) / (2 : ℝ) ^ j =
      2 / (2 : ℝ) ^ a - 1 / (2 : ℝ) ^ (a + m) := by
  induction m with
  | zero =>
    simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
    ring
  | succ k ih =>
    have hset : Finset.Icc a (a + (k + 1)) = insert (a + (k + 1)) (Finset.Icc a (a + k)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : a + (k + 1) ∉ Finset.Icc a (a + k) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert hnotmem, ih]
    have hpow : (2 : ℝ) ^ (a + (k + 1)) = 2 * (2 : ℝ) ^ (a + k) := by
      rw [← add_assoc, pow_succ, mul_comm]
    rw [hpow]
    have hne1 : (2 : ℝ) ^ a ≠ 0 := by positivity
    have hne2 : (2 : ℝ) ^ (a + k) ≠ 0 := by positivity
    field_simp
    ring

private lemma sum_sqrt_two_pow_le (a m : ℕ) :
    ∑ j ∈ Finset.Icc a (a + m), (Real.sqrt 2) ^ j ≤ 4 * (Real.sqrt 2) ^ (a + m) := by
  induction m with
  | zero =>
    simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
    have h0 : 0 ≤ (Real.sqrt 2) ^ a := by positivity
    linarith
  | succ k ih =>
    have hset : Finset.Icc a (a + (k + 1)) = insert (a + (k + 1)) (Finset.Icc a (a + k)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : a + (k + 1) ∉ Finset.Icc a (a + k) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert hnotmem]
    have hpow : (Real.sqrt 2) ^ (a + (k + 1)) = (Real.sqrt 2) ^ (a + k) * Real.sqrt 2 := by
      rw [← add_assoc, pow_succ]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h43 : (4 : ℝ) ≤ 3 * Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    have hp0 : 0 ≤ (Real.sqrt 2) ^ (a + k) := by positivity
    rw [hpow]
    nlinarith

private lemma le_of_pow_four_le {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 4 ≤ b ^ 4) :
    a ≤ b := by
  by_contra hlt
  push Not at hlt
  have h2 : b ^ 2 < a ^ 2 := by nlinarith
  have h4 : b ^ 4 < a ^ 4 := by
    have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
    have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
    nlinarith
  linarith

private lemma le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hpos1 : 0 < a - b := by linarith
  have hpos2 : 0 < a + b := by linarith
  have hmul : 0 < (a - b) * (a + b) := mul_pos hpos1 hpos2
  have hid : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
  linarith

private lemma card_A0_le (n : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 n)
    (q : ℝ) (hq_pos : 0 < q) (hq1 : 1 ≤ q) (hq4 : q ^ 4 = (n : ℝ)) :
    ((A.filter (fun a => a ^ 4 < n)).card : ℝ) ≤ q ^ 3 := by
  let A₀ := A.filter (fun a => a ^ 4 < n)
  have hsub : A₀ ⊆ Finset.Icc 1 ⌊q⌋₊ := by
    intro a ha
    obtain ⟨haA, ha4⟩ := Finset.mem_filter.mp ha
    have haI := Finset.mem_Icc.mp (hA haA)
    have haR : (a : ℝ) ^ 4 ≤ q ^ 4 := by
      rw [hq4]
      exact_mod_cast ha4.le
    have ha_le_q : (a : ℝ) ≤ q :=
      le_of_pow_four_le (Nat.cast_nonneg a) hq_pos.le haR
    exact Finset.mem_Icc.mpr ⟨haI.1, (Nat.le_floor_iff hq_pos.le).mpr ha_le_q⟩
  have hcard : A₀.card ≤ ⌊q⌋₊ := by
    simpa using Finset.card_le_card hsub
  have hcardR : (A₀.card : ℝ) ≤ (⌊q⌋₊ : ℝ) := by exact_mod_cast hcard
  have hfl : (⌊q⌋₊ : ℝ) ≤ q := Nat.floor_le hq_pos.le
  have h1 : q * 1 ≤ q * q := mul_le_mul_of_nonneg_left hq1 hq_pos.le
  have h2 : q * 1 ≤ q * (q * q) := mul_le_mul_of_nonneg_left (by linarith) hq_pos.le
  have h3 : q * (q * q) = q ^ 3 := by ring
  change (A₀.card : ℝ) ≤ q ^ 3
  linarith

open Classical in
private lemma card_A1_le (n : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 n) (hdist : Erdos425.RProductsDistinct 2 A)
    (s q : ℝ) (hs_pos : 0 < s) (hs2 : s ^ 2 = (n : ℝ))
    (hq1 : 1 ≤ q) (hq2 : q ^ 2 = s) :
    ((A.filter (fun a => ∃ p : ℕ, p.Prime ∧ n < p ^ 2 ∧ p ∣ a ∧ (a / p) ^ 4 < n)).card : ℝ) ≤
      (Nat.primeCounting n : ℝ) + q ^ 3 := by
  let A₁ := A.filter (fun a => ∃ p : ℕ, p.Prime ∧ n < p ^ 2 ∧ p ∣ a ∧ (a / p) ^ 4 < n)
  let f₁ : ℕ → ℕ × ℕ := fun a =>
    if h : ∃ p : ℕ, p.Prime ∧ n < p ^ 2 ∧ p ∣ a ∧ (a / p) ^ 4 < n
    then (a / Classical.choose h, Classical.choose h) else (0, 0)
  have hf₁ : ∀ a ∈ A₁, (f₁ a).1 * (f₁ a).2 = a := by
    intro a ha
    have h := (Finset.mem_filter.mp ha).2
    simp only [f₁, h, ↓reduceDIte]
    exact Nat.div_mul_cancel (Classical.choose_spec h).2.2.1
  obtain ⟨himg_card, hC4⟩ :=
    c4_free_of_mul_image A A₁ hdist (Finset.filter_subset _ A) f₁ hf₁
  let X₁ := Finset.Icc 1 (Nat.sqrt (Nat.sqrt n))
  let Y₁ := (Finset.Icc 1 n).filter (fun p => p.Prime ∧ n < p ^ 2)
  have hE₁ : A₁.image f₁ ⊆ X₁ ×ˢ Y₁ := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    have haA := (Finset.mem_filter.mp ha).1
    have haI := Finset.mem_Icc.mp (hA haA)
    have h := (Finset.mem_filter.mp ha).2
    simp only [f₁, h, ↓reduceDIte]
    set p := Classical.choose h
    have hp := Classical.choose_spec h
    have hp_dvd : p ∣ a := hp.2.2.1
    have hmul : (a / p) * p = a := Nat.div_mul_cancel hp_dvd
    have ha1 : 1 ≤ a := haI.1
    have hu1 : 1 ≤ a / p := Nat.pos_of_ne_zero fun hz => by
      rw [hz, zero_mul] at hmul
      omega
    have hu4 : (a / p) ^ 4 ≤ n := hp.2.2.2.le
    have hu2 : (a / p) ^ 2 ≤ Nat.sqrt n := by
      refine Nat.le_sqrt.mpr ?_
      have : ((a / p) ^ 2) * ((a / p) ^ 2) = (a / p) ^ 4 := by ring
      rw [this]
      exact hu4
    have hu_le : a / p ≤ Nat.sqrt (Nat.sqrt n) :=
      Nat.le_sqrt.mpr (by rw [← sq]; exact hu2)
    have hp_le : p ≤ n := (Nat.le_of_dvd (by omega) hp_dvd).trans haI.2
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hu1, hu_le⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.1.one_le, hp_le⟩, hp.1, hp.2.1⟩⟩
  have hlin := c4_free_card_le_linear X₁ Y₁ (A₁.image f₁) hE₁ hC4
  rw [himg_card] at hlin
  have hY₁ : Y₁.card ≤ Nat.primeCounting n := by
    refine prime_filter_card_le_primeCounting n Y₁ fun p hp => ?_
    simp only [Y₁, Finset.mem_filter, Finset.mem_Icc] at hp
    exact ⟨hp.1.2, hp.2.1⟩
  have hX₁ : X₁.card * X₁.card ≤ Nat.sqrt n := by
    have hxcard : X₁.card = Nat.sqrt (Nat.sqrt n) := by simp [X₁]
    rw [hxcard]
    exact Nat.sqrt_le (Nat.sqrt n)
  have hA1_nat : A₁.card ≤ Nat.primeCounting n + Nat.sqrt n := by omega
  have hA1_R : (A₁.card : ℝ) ≤ (Nat.primeCounting n : ℝ) + (Nat.sqrt n : ℝ) := by
    exact_mod_cast hA1_nat
  have hsq_le : (Nat.sqrt n : ℝ) ≤ s := by
    refine le_of_sq_le hs_pos.le ?_
    rw [hs2, sq]
    exact_mod_cast Nat.sqrt_le n
  have hs_le_q3 : s ≤ q ^ 3 := by
    have h1 : q ^ 2 * 1 ≤ q ^ 2 * q := mul_le_mul_of_nonneg_left hq1 (by positivity)
    have h2 : q ^ 2 * q = q ^ 3 := by ring
    linarith
  change (A₁.card : ℝ) ≤ (Nat.primeCounting n : ℝ) + q ^ 3
  linarith

private lemma card_A2s_le (n : ℕ) (A A₂ : Finset ℕ) (hA2A : A₂ ⊆ A)
    (hdist : Erdos425.RProductsDistinct 2 A) (f₂ : ℕ → ℕ × ℕ)
    (hf₂_spec : ∀ a ∈ A₂,
      1 ≤ (f₂ a).1 ∧ 1 ≤ (f₂ a).2 ∧ (f₂ a).1 * (f₂ a).2 = a ∧
      (f₂ a).1 ^ 2 ≤ n ∧ (f₂ a).2 ^ 4 ≤ n ^ 3)
    (q : ℝ) (hq_pos : 0 < q) (hq1 : 1 ≤ q) (hq4 : q ^ 4 = (n : ℝ)) :
    ((A₂.filter (fun a => (f₂ a).1 ^ 4 ≤ n)).card : ℝ) ≤ 2 * q ^ 3 := by
  let A₂s := A₂.filter (fun a => (f₂ a).1 ^ 4 ≤ n)
  have hSA : A₂s ⊆ A := (Finset.filter_subset _ A₂).trans hA2A
  have hfmul : ∀ a ∈ A₂s, (f₂ a).1 * (f₂ a).2 = a :=
    fun a ha => (hf₂_spec a (Finset.mem_filter.mp ha).1).2.2.1
  obtain ⟨himg_card, hC4⟩ := c4_free_of_mul_image A A₂s hdist hSA f₂ hfmul
  let X₀ := Finset.Icc 1 ⌊q⌋₊
  let Y₀ := Finset.Icc 1 ⌊q ^ 3⌋₊
  have hE₀ : A₂s.image f₂ ⊆ X₀ ×ˢ Y₀ := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨haA2, hx4⟩ := Finset.mem_filter.mp ha
    obtain ⟨hx1, hy1, _, _, hy4⟩ := hf₂_spec a haA2
    have hxR : ((f₂ a).1 : ℝ) ^ 4 ≤ q ^ 4 := by
      rw [hq4]
      exact_mod_cast hx4
    have hx_le : ((f₂ a).1 : ℝ) ≤ q :=
      le_of_pow_four_le (Nat.cast_nonneg _) hq_pos.le hxR
    have hyR : ((f₂ a).2 : ℝ) ^ 4 ≤ (q ^ 3) ^ 4 := by
      have hq12 : (q ^ 3) ^ 4 = (q ^ 4) ^ 3 := by ring
      rw [hq12, hq4]
      exact_mod_cast hy4
    have hy_le : ((f₂ a).2 : ℝ) ≤ q ^ 3 :=
      le_of_pow_four_le (Nat.cast_nonneg _) (by positivity) hyR
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hx1, (Nat.le_floor_iff hq_pos.le).mpr hx_le⟩,
       Finset.mem_Icc.mpr ⟨hy1, (Nat.le_floor_iff (by positivity)).mpr hy_le⟩⟩
  have hkst := c4_free_card_le_kst X₀ Y₀ (A₂s.image f₂) hE₀ hC4
  rw [himg_card] at hkst
  have hX0 : (X₀.card : ℝ) ≤ q := by
    have : (X₀.card : ℝ) = (⌊q⌋₊ : ℝ) := by simp [X₀]
    rw [this]
    exact Nat.floor_le hq_pos.le
  have hY0 : (Y₀.card : ℝ) ≤ q ^ 3 := by
    have : (Y₀.card : ℝ) = (⌊q ^ 3⌋₊ : ℝ) := by simp [Y₀]
    rw [this]
    exact Nat.floor_le (by positivity)
  have hsqY0 : Real.sqrt (Y₀.card : ℝ) ≤ q ^ 2 := by
    refine (Real.sqrt_le_left (by positivity)).mpr ?_
    have h1 : q ^ 3 * 1 ≤ q ^ 3 * q := mul_le_mul_of_nonneg_left hq1 (by positivity)
    have h2 : q ^ 3 * q = (q ^ 2) ^ 2 := by ring
    linarith
  have hmul_le : (X₀.card : ℝ) * Real.sqrt (Y₀.card : ℝ) ≤ q * q ^ 2 :=
    mul_le_mul hX0 hsqY0 (Real.sqrt_nonneg _) hq_pos.le
  have hqq : q * q ^ 2 = q ^ 3 := by ring
  change (A₂s.card : ℝ) ≤ 2 * q ^ 3
  linarith

private lemma card_dyadic_block_le (n : ℕ) (hn_pos : (0 : ℝ) < (n : ℝ))
    (A A₂d : Finset ℕ) (hA : A ⊆ Finset.Icc 1 n) (hA2dA : A₂d ⊆ A)
    (hdist : Erdos425.RProductsDistinct 2 A) (f₂ : ℕ → ℕ × ℕ)
    (hf₂_spec : ∀ a ∈ A₂d,
      1 ≤ (f₂ a).1 ∧ 1 ≤ (f₂ a).2 ∧ (f₂ a).1 * (f₂ a).2 = a ∧
      (f₂ a).1 ^ 2 ≤ n ∧ (f₂ a).2 ^ 4 ≤ n ^ 3)
    (s : ℝ) (hs_eq : Real.sqrt (n : ℝ) = s) (j : ℕ) :
    ((A₂d.filter (fun a => Nat.log 2 (f₂ a).1 = j)).card : ℝ) ≤
      (n : ℝ) / (2 : ℝ) ^ j + s * (Real.sqrt 2) ^ j := by
  let B := A₂d.filter (fun a => Nat.log 2 (f₂ a).1 = j)
  have hBA : B ⊆ A := (Finset.filter_subset _ A₂d).trans hA2dA
  have hfmul : ∀ a ∈ B, (f₂ a).1 * (f₂ a).2 = a :=
    fun a ha => (hf₂_spec a (Finset.mem_filter.mp ha).1).2.2.1
  obtain ⟨himg_card, hC4⟩ := c4_free_of_mul_image A B hdist hBA f₂ hfmul
  let Xj := Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)
  let Yj := Finset.Icc 1 (n / 2 ^ j)
  have hEj : B.image f₂ ⊆ Xj ×ˢ Yj := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨ha2d, hlogj⟩ := Finset.mem_filter.mp ha
    have haI := Finset.mem_Icc.mp (hA (hA2dA ha2d))
    obtain ⟨hx1, hy1, hxy, _, _⟩ := hf₂_spec a ha2d
    have hpow_le : 2 ^ j ≤ (f₂ a).1 := by
      rw [← hlogj]
      exact Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : (f₂ a).1 < 2 ^ (j + 1) := by
      rw [← hlogj]
      exact Nat.lt_pow_succ_log_self (by norm_num) (f₂ a).1
    have hy_le : (f₂ a).2 ≤ n / 2 ^ j := by
      refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
      have h1 : (f₂ a).2 * 2 ^ j ≤ (f₂ a).2 * (f₂ a).1 :=
        Nat.mul_le_mul_left (f₂ a).2 hpow_le
      rw [Nat.mul_comm (f₂ a).2 (f₂ a).1, hxy] at h1
      exact h1.trans haI.2
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hpow_le, by omega⟩, Finset.mem_Icc.mpr ⟨hy1, hy_le⟩⟩
  have hkst := c4_free_card_le_kst Xj Yj (B.image f₂) hEj hC4
  rw [himg_card] at hkst
  have hXj_card : Xj.card = 2 ^ j := by
    rw [Nat.card_Icc]
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  have hXjR : (Xj.card : ℝ) = (2 : ℝ) ^ j := by
    rw [hXj_card]
    norm_cast
  have hYjR : (Yj.card : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ j := by
    have hyc : Yj.card = n / 2 ^ j := by simp [Yj]
    rw [hyc, le_div_iff₀ (by positivity)]
    have h1 : (n / 2 ^ j) * 2 ^ j ≤ n := Nat.div_mul_le_self n (2 ^ j)
    have h2 : (((n / 2 ^ j) * 2 ^ j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    push_cast at h2
    exact h2
  have hsqYj : Real.sqrt (Yj.card : ℝ) ≤ s / (Real.sqrt 2) ^ j := by
    calc
      Real.sqrt (Yj.card : ℝ) ≤ Real.sqrt ((n : ℝ) / (2 : ℝ) ^ j) :=
        Real.sqrt_le_sqrt hYjR
      _ = Real.sqrt (n : ℝ) / Real.sqrt ((2 : ℝ) ^ j) :=
        Real.sqrt_div hn_pos.le ((2 : ℝ) ^ j)
      _ = s / (Real.sqrt 2) ^ j := by rw [hs_eq, sqrt_two_pow]
  have hterm2 : (Xj.card : ℝ) * Real.sqrt (Yj.card : ℝ) ≤ s * (Real.sqrt 2) ^ j := by
    rw [hXjR]
    have h1 : (2 : ℝ) ^ j * Real.sqrt (Yj.card : ℝ) ≤
        (2 : ℝ) ^ j * (s / (Real.sqrt 2) ^ j) :=
      mul_le_mul_of_nonneg_left hsqYj (by positivity)
    have h2pow : (2 : ℝ) ^ j = (Real.sqrt 2) ^ j * (Real.sqrt 2) ^ j := by
      rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
    have hne : (Real.sqrt 2) ^ j ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ j * (s / (Real.sqrt 2) ^ j) = s * (Real.sqrt 2) ^ j := by
      rw [h2pow, mul_assoc, mul_div_cancel₀ s hne, mul_comm]
    linarith
  change (B.card : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ j + s * (Real.sqrt 2) ^ j
  linarith

private lemma card_A2d_le (n : ℕ) (hn_pos : (0 : ℝ) < (n : ℝ))
    (A A₂ : Finset ℕ) (hA : A ⊆ Finset.Icc 1 n) (hA2A : A₂ ⊆ A)
    (hdist : Erdos425.RProductsDistinct 2 A) (f₂ : ℕ → ℕ × ℕ)
    (hf₂_spec : ∀ a ∈ A₂,
      1 ≤ (f₂ a).1 ∧ 1 ≤ (f₂ a).2 ∧ (f₂ a).1 * (f₂ a).2 = a ∧
      (f₂ a).1 ^ 2 ≤ n ∧ (f₂ a).2 ^ 4 ≤ n ^ 3)
    (s q : ℝ) (hs_pos : 0 < s) (hs_eq : Real.sqrt (n : ℝ) = s) (hs2 : s ^ 2 = (n : ℝ))
    (hq_pos : 0 < q) (hq2 : q ^ 2 = s) (hq4 : q ^ 4 = (n : ℝ)) :
    ((A₂.filter (fun a => n < (f₂ a).1 ^ 4)).card : ℝ) ≤ 8 * q ^ 3 := by
  let A₂d := A₂.filter (fun a => n < (f₂ a).1 ^ 4)
  have hA2dA : A₂d ⊆ A := (Finset.filter_subset _ A₂).trans hA2A
  have hf₂d_spec : ∀ a ∈ A₂d,
      1 ≤ (f₂ a).1 ∧ 1 ≤ (f₂ a).2 ∧ (f₂ a).1 * (f₂ a).2 = a ∧
      (f₂ a).1 ^ 2 ≤ n ∧ (f₂ a).2 ^ 4 ≤ n ^ 3 :=
    fun a ha => hf₂_spec a (Finset.mem_filter.mp ha).1
  let J := (Finset.range (n + 1)).filter (fun j => q / 2 < (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ s)
  have hmaps : (A₂d : Set ℕ).MapsTo (fun a => Nat.log 2 (f₂ a).1) (J : Set ℕ) := by
    intro a ha
    have ha' := Finset.mem_coe.mp ha
    obtain ⟨haA2, hx4⟩ := Finset.mem_filter.mp ha'
    obtain ⟨hx1, _, _, hx2, _⟩ := hf₂_spec a haA2
    set x := (f₂ a).1
    set j := Nat.log 2 x
    have hpow_le : 2 ^ j ≤ x := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : x < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
    have hx_le_n : x ≤ n := by
      have : x ≤ x ^ 2 := by rw [sq]; exact Nat.le_mul_self x
      omega
    have hj_lt : j < n + 1 := by
      have h1 : j < 2 ^ j := Nat.lt_two_pow_self
      omega
    have hq_lt_x : q < (x : ℝ) := by
      by_contra hle
      push Not at hle
      have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
      have hx2_le : (x : ℝ) ^ 2 ≤ q ^ 2 := by
        rw [sq, sq]
        exact mul_le_mul hle hle hx0 hq_pos.le
      have hx4_le : (x : ℝ) ^ 4 ≤ q ^ 4 := by
        rw [show (x : ℝ) ^ 4 = (x : ℝ) ^ 2 * (x : ℝ) ^ 2 by ring,
            show q ^ 4 = q ^ 2 * q ^ 2 by ring]
        exact mul_le_mul hx2_le hx2_le (sq_nonneg _) (sq_nonneg _)
      have h2 : (n : ℝ) < (x : ℝ) ^ 4 := by exact_mod_cast hx4
      linarith
    have hx_lt_2j : (x : ℝ) < 2 * (2 : ℝ) ^ j := by
      have h1 : (x : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hlt_pow
      push_cast at h1
      rw [pow_succ] at h1
      linarith
    have h2j_le_x : (2 : ℝ) ^ j ≤ (x : ℝ) := by
      have h1 : ((2 ^ j : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hpow_le
      simpa using h1
    have hx_le_s : (x : ℝ) ≤ s := by
      refine le_of_sq_le hs_pos.le ?_
      rw [hs2]
      exact_mod_cast hx2
    exact Finset.mem_coe.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, by linarith, by linarith⟩)
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  by_cases hJ : J.Nonempty
  · set a_j := J.min' hJ
    set b_j := J.max' hJ
    have ha_mem : a_j ∈ J := Finset.min'_mem J hJ
    have hb_mem : b_j ∈ J := Finset.max'_mem J hJ
    have ha_lb : q / 2 < (2 : ℝ) ^ a_j := (Finset.mem_filter.mp ha_mem).2.1
    have hb_ub : (2 : ℝ) ^ b_j ≤ s := (Finset.mem_filter.mp hb_mem).2.2
    have hab : a_j ≤ b_j := Finset.min'_le J b_j hb_mem
    have hJ_sub : J ⊆ Finset.Icc a_j b_j := by
      intro j hj
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le J j hj, Finset.le_max' J j hj⟩
    have hterm : ∀ j ∈ J,
        ((A₂d.filter (fun a => Nat.log 2 (f₂ a).1 = j)).card : ℝ) ≤
          (n : ℝ) / (2 : ℝ) ^ j + s * (Real.sqrt 2) ^ j :=
      fun j _ => card_dyadic_block_le n hn_pos A A₂d hA hA2dA hdist f₂ hf₂d_spec s hs_eq j
    have hsum_cast : (A₂d.card : ℝ) =
        ∑ j ∈ J, ((A₂d.filter (fun a => Nat.log 2 (f₂ a).1 = j)).card : ℝ) := by
      rw [hfib]
      push_cast
      rfl
    have h1 : ∑ j ∈ J, ((A₂d.filter (fun a => Nat.log 2 (f₂ a).1 = j)).card : ℝ) ≤
        ∑ j ∈ J, ((n : ℝ) / (2 : ℝ) ^ j + s * (Real.sqrt 2) ^ j) :=
      Finset.sum_le_sum hterm
    have h2 : ∑ j ∈ J, ((n : ℝ) / (2 : ℝ) ^ j + s * (Real.sqrt 2) ^ j) ≤
        ∑ j ∈ Finset.Icc a_j b_j, ((n : ℝ) / (2 : ℝ) ^ j + s * (Real.sqrt 2) ^ j) :=
      Finset.sum_le_sum_of_subset_of_nonneg hJ_sub (fun j _ _ => by positivity)
    have h2' : ∑ j ∈ Finset.Icc a_j b_j, ((n : ℝ) / (2 : ℝ) ^ j + s * (Real.sqrt 2) ^ j) =
        (∑ j ∈ Finset.Icc a_j b_j, (n : ℝ) / (2 : ℝ) ^ j) +
          ∑ j ∈ Finset.Icc a_j b_j, s * (Real.sqrt 2) ^ j :=
      Finset.sum_add_distrib
    have hb_eq : b_j = a_j + (b_j - a_j) := by omega
    have hsum1 : ∑ j ∈ Finset.Icc a_j b_j, (n : ℝ) / (2 : ℝ) ^ j ≤ 4 * q ^ 3 := by
      have hfac : ∑ j ∈ Finset.Icc a_j b_j, (n : ℝ) / (2 : ℝ) ^ j =
          (n : ℝ) * ∑ j ∈ Finset.Icc a_j b_j, (1 : ℝ) / (2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hfac, hb_eq, sum_inv_two_pow_eq]
      have hpos_sub : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (a_j + (b_j - a_j)) := by positivity
      have hle1 : (n : ℝ) * (2 / (2 : ℝ) ^ a_j - 1 / (2 : ℝ) ^ (a_j + (b_j - a_j))) ≤
          (n : ℝ) * (2 / (2 : ℝ) ^ a_j) := by
        refine mul_le_mul_of_nonneg_left (sub_le_self _ hpos_sub) hn_pos.le
      have hle2 : (n : ℝ) * (2 / (2 : ℝ) ^ a_j) ≤ 4 * q ^ 3 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        have hmul : 4 * q ^ 3 * (q / 2) ≤ 4 * q ^ 3 * (2 : ℝ) ^ a_j :=
          mul_le_mul_of_nonneg_left ha_lb.le (by positivity)
        have hq_lhs : 4 * q ^ 3 * (q / 2) = 2 * q ^ 4 := by ring
        rw [hq_lhs, hq4] at hmul
        linarith
      linarith
    have hsum2 : ∑ j ∈ Finset.Icc a_j b_j, s * (Real.sqrt 2) ^ j ≤ 4 * q ^ 3 := by
      rw [← Finset.mul_sum]
      have hle1 := sum_sqrt_two_pow_le a_j (b_j - a_j)
      have hle2 : s * ∑ j ∈ Finset.Icc a_j (a_j + (b_j - a_j)), (Real.sqrt 2) ^ j ≤
          s * (4 * (Real.sqrt 2) ^ (a_j + (b_j - a_j))) :=
        mul_le_mul_of_nonneg_left hle1 hs_pos.le
      rw [← hb_eq] at hle2
      have hsqb : (Real.sqrt 2) ^ b_j ≤ q := by
        refine le_of_sq_le hq_pos.le ?_
        have hsq_eq : ((Real.sqrt 2) ^ b_j) ^ 2 = (2 : ℝ) ^ b_j := by
          rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
        rw [hsq_eq, hq2]
        exact hb_ub
      have hle3 : s * (4 * (Real.sqrt 2) ^ b_j) ≤ s * (4 * q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqb (by norm_num)) hs_pos.le
      have hsq3 : s * (4 * q) = 4 * q ^ 3 := by
        rw [← hq2]
        ring
      linarith
    change (A₂d.card : ℝ) ≤ 8 * q ^ 3
    linarith
  · have hJempty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
    rw [hJempty, Finset.sum_empty] at hfib
    change (A₂d.card : ℝ) ≤ 8 * q ^ 3
    rw [hfib]
    simp only [Nat.cast_zero]
    positivity

end OMA_Proof_Erdos425_H1

theorem OMA.solution : OMA.R_Erdos425_erdos_425_parts_ii_R1_H2_R1.H1 := by
  classical
  refine ⟨20736, 0, fun n _ A hA hdist => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hA0 : A = ∅ := Finset.subset_empty.mp (by simpa using hA)
    simp [hA0]
  have hn : 1 ≤ n := by omega
  set s : ℝ := Real.sqrt (n : ℝ)
  set q : ℝ := Real.sqrt s
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
  have hs_eq : Real.sqrt (n : ℝ) = s := rfl
  have hs2 : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hs_pos
  have hq2 : q ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hq1 : 1 ≤ q := Real.le_sqrt_of_sq_le (by linarith)
  have hq4 : q ^ 4 = (n : ℝ) := by
    rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, hq2, hs2]
  let A₀ := A.filter (fun a => a ^ 4 < n)
  let A₁ := A.filter (fun a => ∃ p : ℕ, p.Prime ∧ n < p ^ 2 ∧ p ∣ a ∧ (a / p) ^ 4 < n)
  let A₂ := A.filter (fun a => ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ x * y = a ∧ x ^ 2 ≤ n ∧ y ^ 4 ≤ n ^ 3)
  have hcover : A ⊆ A₀ ∪ (A₁ ∪ A₂) := by
    intro a ha
    have haI := Finset.mem_Icc.mp (hA ha)
    by_cases hlt : a ^ 4 < n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hlt⟩)
    · push Not at hlt
      rcases OMA_Proof_Erdos425_H1.factorization_dichotomy n a hn haI.1 haI.2 hlt with h1 | h2
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h1⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, h2⟩))
  have hcard_total : A.card ≤ A₀.card + A₁.card + A₂.card := by
    have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le A₀ (A₁ ∪ A₂))
    have h2 := Finset.card_union_le A₁ A₂
    omega
  have hA0 : (A₀.card : ℝ) ≤ q ^ 3 :=
    OMA_Proof_Erdos425_H1.card_A0_le n A hA q hq_pos hq1 hq4
  have hA1 : (A₁.card : ℝ) ≤ (Nat.primeCounting n : ℝ) + q ^ 3 :=
    OMA_Proof_Erdos425_H1.card_A1_le n A hA hdist s q hs_pos hs2 hq1 hq2
  let f₂ : ℕ → ℕ × ℕ := fun a =>
    if h : ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ x * y = a ∧ x ^ 2 ≤ n ∧ y ^ 4 ≤ n ^ 3
    then (Classical.choose h, Classical.choose (Classical.choose_spec h)) else (0, 0)
  have hf₂_spec : ∀ a ∈ A₂,
      1 ≤ (f₂ a).1 ∧ 1 ≤ (f₂ a).2 ∧ (f₂ a).1 * (f₂ a).2 = a ∧
      (f₂ a).1 ^ 2 ≤ n ∧ (f₂ a).2 ^ 4 ≤ n ^ 3 := by
    intro a ha
    have h := (Finset.mem_filter.mp ha).2
    simp only [f₂, h, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec h)
  let A₂s := A₂.filter (fun a => (f₂ a).1 ^ 4 ≤ n)
  let A₂d := A₂.filter (fun a => n < (f₂ a).1 ^ 4)
  have hA2_split : A₂.card ≤ A₂s.card + A₂d.card := by
    have hsub : A₂ ⊆ A₂s ∪ A₂d := by
      intro a ha
      by_cases h : (f₂ a).1 ^ 4 ≤ n
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, by omega⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le A₂s A₂d)
  have hA2s : (A₂s.card : ℝ) ≤ 2 * q ^ 3 :=
    OMA_Proof_Erdos425_H1.card_A2s_le n A A₂ (Finset.filter_subset _ A) hdist f₂ hf₂_spec q
      hq_pos hq1 hq4
  have hA2d : (A₂d.card : ℝ) ≤ 8 * q ^ 3 :=
    OMA_Proof_Erdos425_H1.card_A2d_le n hn_pos A A₂ hA (Finset.filter_subset _ A) hdist f₂
      hf₂_spec s q hs_pos hs_eq hs2 hq_pos hq2 hq4
  have hA_bound : (A.card : ℝ) ≤ (Nat.primeCounting n : ℝ) + 12 * q ^ 3 := by
    have h1 : (A.card : ℝ) ≤ (A₀.card : ℝ) + (A₁.card : ℝ) + (A₂.card : ℝ) := by
      exact_mod_cast hcard_total
    have h2 : (A₂.card : ℝ) ≤ (A₂s.card : ℝ) + (A₂d.card : ℝ) := by
      exact_mod_cast hA2_split
    linarith
  by_cases hle : A.card ≤ Nat.primeCounting n
  · have hzero : A.card - Nat.primeCounting n = 0 := Nat.sub_eq_zero_of_le hle
    rw [hzero]
    simp
  · push Not at hle
    have hdiff : ((A.card - Nat.primeCounting n : ℕ) : ℝ) ≤ 12 * q ^ 3 := by
      rw [Nat.cast_sub hle.le]
      linarith
    have hd0 : (0 : ℝ) ≤ ((A.card - Nat.primeCounting n : ℕ) : ℝ) := Nat.cast_nonneg _
    have h12q0 : 0 ≤ 12 * q ^ 3 := by positivity
    have hsq : ((A.card - Nat.primeCounting n : ℕ) : ℝ) ^ 2 ≤ (12 * q ^ 3) ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hdiff hdiff hd0 h12q0
    have h4 : ((A.card - Nat.primeCounting n : ℕ) : ℝ) ^ 4 ≤ ((12 * q ^ 3) ^ 2) ^ 2 := by
      have hsq0 : 0 ≤ ((A.card - Nat.primeCounting n : ℕ) : ℝ) ^ 2 := sq_nonneg _
      rw [show ((A.card - Nat.primeCounting n : ℕ) : ℝ) ^ 4 =
          (((A.card - Nat.primeCounting n : ℕ) : ℝ) ^ 2) *
          (((A.card - Nat.primeCounting n : ℕ) : ℝ) ^ 2) by ring,
          sq ((12 * q ^ 3) ^ 2)]
      exact mul_le_mul hsq hsq hsq0 (sq_nonneg _)
    have hpow : ((12 * q ^ 3) ^ 2) ^ 2 = 20736 * (n : ℝ) ^ 3 := by
      have h1 : ((12 * q ^ 3) ^ 2) ^ 2 = 20736 * (q ^ 4) ^ 3 := by ring
      rw [h1, hq4]
    rw [hpow] at h4
    have hfinal : (((A.card - Nat.primeCounting n) ^ (2 * 2) : ℕ) : ℝ) ≤
        ((20736 * n ^ (2 + 1) : ℕ) : ℝ) := by
      push_cast
      exact h4
    exact_mod_cast hfinal
