import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1: Type Ib Physical-Space & Divisor-Interchange Reduction

This reduction takes the Vaughan Type Ib nonzero-frequency correlation
`R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2` with cutoff `U = ⌊N^(1/4)⌋ + 1`:
1. Applies exact discrete Parseval (`nonzero_freq_parseval`) to pass to physical space,
   separating the zero-frequency Parseval correction into `H1`.
2. Rewrites the inner Type Ib divisor sum via the involution `a ↦ b = (n + m i₁) / a` and
   `d ∣ (n + m i₁) / b ↔ b * d ∣ n + m i₁`, uses `IsUnit (r + m i₁)` in `ZMod W` to deduce
   `Nat.Coprime b W` and `Nat.Coprime d W`, and interchanges the finite sums over `n ∈ S` and
   `b, d ∈ (Finset.Icc 1 U).filter (fun x => Nat.Coprime x W)` to obtain `H2`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius

/-- Vanishing of the zero-frequency Parseval correction for the Vaughan Type Ib correlation. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
      let fIb := fun n : ℕ =>
        if U < n + m i₁ then
          -((W.totient : ℝ) / (W : ℝ)) *
            ∑ a ∈ (n + m i₁).divisors.filter (fun a => (n + m i₁) / a ≤ U),
              (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₁) / a)
        else 0
      let f₂ := fun n : ℕ => (W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1
      |(W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) * (∑ n ∈ S, fIb n) * (∑ n ∈ S, f₂ n)| < ε

/-- Divisor-interchanged Type Ib correlation over `b, d ≤ U` coprime to `W` with
`U = ⌊N^(1/4)⌋ + 1`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
      |((W.totient : ℝ) / (N : ℝ)) *
        ∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W),
          ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
            (μ d : ℝ) * Λ b *
              ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁)),
                ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1)| < ε

lemma coprime_of_dvd_of_isUnit_zmod {W n c d : ℕ} {r : ZMod W}
    (hn : (n : ZMod W) = r) (hunit : IsUnit (r + (c : ZMod W))) (hd : d ∣ n + c) :
    Nat.Coprime d W := by
  have hunit' : IsUnit ((n + c : ℕ) : ZMod W) := by
    rwa [Nat.cast_add, hn]
  have hcop : Nat.Coprime (n + c) W := (ZMod.isUnit_iff_coprime (n + c) W).mp hunit'
  exact hcop.coprime_dvd_left hd

lemma dvd_div_iff_mul_dvd {M b d : ℕ} (hb : b ∣ M) (hbpos : 0 < b) :
    d ∣ M / b ↔ b * d ∣ M := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc
      M = b * (M / b) := (Nat.mul_div_cancel' hb).symm
      _ = b * (d * k) := by rw [hk]
      _ = b * d * k := by ring
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc
      M / b = (b * (d * k)) / b := by rw [hk, mul_assoc]
      _ = d * k := Nat.mul_div_right (d * k) hbpos

lemma typeIb_divisor_identity (U M : ℕ) (hM : M ≠ 0) :
    ∑ a ∈ M.divisors.filter (fun a => M / a ≤ U),
      (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (M / a) =
    ∑ b ∈ Finset.Icc 1 U, ∑ d ∈ Finset.Icc 1 U,
      if b * d ∣ M then (μ d : ℝ) * Λ b else 0 := by
  have hbij :
      ∑ a ∈ M.divisors.filter (fun a => M / a ≤ U),
        (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (M / a) =
      ∑ b ∈ M.divisors.filter (· ≤ U),
        (∑ d ∈ (M / b).divisors.filter (· ≤ U), (μ d : ℝ)) * Λ b := by
    refine Finset.sum_bij (fun a _ => M / a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Nat.mem_divisors] at ha ⊢
      exact ⟨⟨Nat.div_dvd_of_dvd ha.1.1, hM⟩, ha.2⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Finset.mem_filter, Nat.mem_divisors] at ha₁ ha₂
      have h1 := Nat.div_div_self ha₁.1.1 hM
      have h2 := Nat.div_div_self ha₂.1.1 hM
      rw [← h1, heq, h2]
    · intro b hb
      simp only [Finset.mem_filter, Nat.mem_divisors] at hb
      refine ⟨M / b, ?_, Nat.div_div_self hb.1.1 hM⟩
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨Nat.div_dvd_of_dvd hb.1.1, hM⟩, by rw [Nat.div_div_self hb.1.1 hM]; exact hb.2⟩
    · intro a ha
      simp only [Finset.mem_filter, Nat.mem_divisors] at ha
      rw [Nat.div_div_self ha.1.1 hM]
  have hdom : M.divisors.filter (· ≤ U) = (Finset.Icc 1 U).filter (fun b => b ∣ M) := by
    ext b
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hb, hne⟩, hbU⟩
      have hbpos : 1 ≤ b := by
        rcases Nat.eq_zero_or_pos b with rfl | hpos
        · exact absurd (zero_dvd_iff.mp hb) hne
        · exact hpos
      exact ⟨⟨hbpos, hbU⟩, hb⟩
    · rintro ⟨⟨_, hbU⟩, hb⟩
      exact ⟨⟨hb, hM⟩, hbU⟩
  rw [hbij, hdom, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b hbIcc
  have hbpos : 0 < b := (Finset.mem_Icc.mp hbIcc).1
  by_cases hb : b ∣ M
  · simp only [hb, ↓reduceIte]
    have hMbne : M / b ≠ 0 := by
      intro hzero
      apply hM
      have := Nat.mul_div_cancel' hb
      rw [hzero, mul_zero] at this
      exact this.symm
    have hinner :
        (M / b).divisors.filter (· ≤ U) = (Finset.Icc 1 U).filter (fun d => b * d ∣ M) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hd, hne⟩, hdU⟩
        have hdpos : 1 ≤ d := by
          rcases Nat.eq_zero_or_pos d with rfl | hpos
          · exact absurd (zero_dvd_iff.mp hd) hne
          · exact hpos
        exact ⟨⟨hdpos, hdU⟩, (dvd_div_iff_mul_dvd hb hbpos).mp hd⟩
      · rintro ⟨⟨_, hdU⟩, hbd⟩
        exact ⟨⟨(dvd_div_iff_mul_dvd hb hbpos).mpr hbd, hMbne⟩, hdU⟩
    rw [hinner, Finset.sum_mul, Finset.sum_filter]
  · simp only [hb, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro d _
    have hnot : ¬ b * d ∣ M := fun hbd => hb (dvd_of_mul_right_dvd hbd)
    simp [hnot]

lemma sum_typeIb_interchange (W U c : ℕ) (r : ZMod W) (hunit : IsUnit (r + (c : ZMod W)))
    (S : Finset ℕ) (hS : ∀ n ∈ S, (n : ZMod W) = r) (g : ℕ → ℝ) :
    ∑ n ∈ S,
      (if U < n + c then
        -((W.totient : ℝ) / (W : ℝ)) *
          ∑ a ∈ (n + c).divisors.filter (fun a => (n + c) / a ≤ U),
            (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + c) / a)
      else 0) * g n =
    -((W.totient : ℝ) / (W : ℝ)) *
      ∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W),
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
          (μ d : ℝ) * Λ b *
            ∑ n ∈ S.filter (fun n => U < n + c ∧ b * d ∣ n + c), g n := by
  set D := (Finset.Icc 1 U).filter (fun x => Nat.Coprime x W)
  have hstep1 :
      ∑ n ∈ S,
        (if U < n + c then
          -((W.totient : ℝ) / (W : ℝ)) *
            ∑ a ∈ (n + c).divisors.filter (fun a => (n + c) / a ≤ U),
              (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + c) / a)
        else 0) * g n =
      -((W.totient : ℝ) / (W : ℝ)) *
        ∑ n ∈ S,
          ∑ b ∈ D,
            ∑ d ∈ D,
              if U < n + c ∧ b * d ∣ n + c then (μ d : ℝ) * Λ b * g n else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hlt : U < n + c
    · simp only [hlt, ↓reduceIte, true_and]
      have hM : n + c ≠ 0 := by omega
      rw [typeIb_divisor_identity U (n + c) hM, mul_assoc]
      congr 1
      rw [Finset.sum_mul]
      have houter :
          ∑ b ∈ Finset.Icc 1 U,
            (∑ d ∈ Finset.Icc 1 U, if b * d ∣ n + c then (μ d : ℝ) * Λ b else 0) * g n =
          ∑ b ∈ D,
            (∑ d ∈ Finset.Icc 1 U, if b * d ∣ n + c then (μ d : ℝ) * Λ b else 0) * g n := by
        symm
        refine Finset.sum_filter_of_ne (fun b _ hne => ?_)
        by_contra hnot
        apply hne
        have hzero :
            ∑ d ∈ Finset.Icc 1 U, (if b * d ∣ n + c then (μ d : ℝ) * Λ b else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro d _
          have hndvd : ¬ b * d ∣ n + c := fun hbd =>
            hnot (coprime_of_dvd_of_isUnit_zmod (hS n hn) hunit (dvd_of_mul_right_dvd hbd))
          simp [hndvd]
        rw [hzero, zero_mul]
      rw [houter]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_mul]
      have hinner :
          ∑ d ∈ Finset.Icc 1 U, (if b * d ∣ n + c then (μ d : ℝ) * Λ b else 0) * g n =
          ∑ d ∈ D, (if b * d ∣ n + c then (μ d : ℝ) * Λ b else 0) * g n := by
        symm
        refine Finset.sum_filter_of_ne (fun d _ hne => ?_)
        by_contra hnot
        apply hne
        have hndvd : ¬ b * d ∣ n + c := fun hbd =>
          hnot (coprime_of_dvd_of_isUnit_zmod (hS n hn) hunit (dvd_of_mul_left_dvd hbd))
        simp [hndvd]
      rw [hinner]
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> ring
    · simp [hlt]
  rw [hstep1, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter, Finset.mul_sum]

theorem main : H1 → H2 →
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ hne ε hε
  have h1 := hH1 m hzero heven hinj hlocal i₁ i₂ hne (ε / 2) (by positivity)
  have h2 := hH2 m hzero heven hinj hlocal i₁ i₂ hne (ε / 2) (by positivity)
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  have hWpos : 0 < W := mul_pos two_pos (Finset.prod_pos fun q _ => q.2.1.pos)
  have hWne : (W : ℝ) ≠ 0 := by positivity
  filter_upwards [hs1 r hr, hs2 r hr] with N h1N h2N
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set fIb : ℕ → ℝ := fun n =>
    if U < n + m i₁ then
      -((W.totient : ℝ) / (W : ℝ)) *
        ∑ a ∈ (n + m i₁).divisors.filter (fun a => (n + m i₁) / a ≤ U),
          (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₁) / a)
    else 0
  set f₂ : ℕ → ℝ := fun n => (W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1
  dsimp only at h1N h2N ⊢
  change ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
    ∑ ξ ∈ Finset.Ico 1 (N + 1),
      (∑ n ∈ S, (fIb n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
      starRingEnd ℂ
        (∑ n ∈ S, (f₂ n : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε
  rw [OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.nonzero_freq_parseval
    W N S (Finset.filter_subset _ _) fIb f₂, Complex.norm_real, Real.norm_eq_abs]
  have hinter :
      ∑ n ∈ S, fIb n * f₂ n =
      -((W.totient : ℝ) / (W : ℝ)) *
        ∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W),
          ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
            (μ d : ℝ) * Λ b *
              ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ b * d ∣ n + m i₁), f₂ n :=
    sum_typeIb_interchange W U (m i₁) r (hr i₁) S (fun n hn => (Finset.mem_filter.mp hn).2) f₂
  set A : ℝ := ((W.totient : ℝ) / (N : ℝ)) *
    ∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W),
      ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
        (μ d : ℝ) * Λ b *
          ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ b * d ∣ n + m i₁), f₂ n
  set B : ℝ := (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) * (∑ n ∈ S, fIb n) * (∑ n ∈ S, f₂ n)
  have hrew :
      (W : ℝ) / (N : ℝ) * (∑ n ∈ S, fIb n * f₂ n) -
        (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) * (∑ n ∈ S, fIb n) * (∑ n ∈ S, f₂ n) =
      -A - B := by
    rw [hinter]
    dsimp only [A, B]
    have hcoeff :
        (W : ℝ) / (N : ℝ) * -((W.totient : ℝ) / (W : ℝ)) = -((W.totient : ℝ) / (N : ℝ)) := by
      field_simp [hWne]
    rw [← mul_assoc, hcoeff]
    ring
  rw [hrew]
  calc
    |-A - B| ≤ |-A| + |B| := abs_sub (-A) B
    _ = |A| + |B| := by rw [abs_neg]
    _ < ε / 2 + ε / 2 := add_lt_add h2N h1N
    _ = ε := by ring

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
