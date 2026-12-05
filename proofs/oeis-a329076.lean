import OMAStatements.S_oeis_a329076

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped BigOperators
open Real MeasureTheory Filter Topology Set

namespace OEIS_A329076_Proof

/-! ### Part 0: Step set decomposition, Dirichlet kernel, and characteristic function -/

private noncomputable def D (m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), Real.cos ((k : ℝ) * t)

private noncomputable def Φ (n : ℕ) (u v : ℝ) : ℝ :=
  (1 / (8 * (n : ℝ))) *
    ∑ p ∈ OMA.S_oeis_a329076.steps n, Real.cos ((p.1 : ℝ) * u + (p.2 : ℝ) * v)

private lemma continuous_Φ (n : ℕ) : Continuous (fun p : ℝ × ℝ => Φ n p.1 p.2) := by
  unfold Φ
  apply Continuous.mul continuous_const
  apply continuous_finsetSum
  intro s _
  fun_prop

private lemma continuous_int_Φ_pow (n : ℕ) (a b : ℝ) :
    Continuous (fun u : ℝ => ∫ v in a..b, (Φ n u v) ^ n) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (continuous_Φ n).pow n

private lemma mem_steps_iff {n : ℕ} {p : ℤ × ℤ} :
    p ∈ OMA.S_oeis_a329076.steps n ↔
      (-(n : ℤ) ≤ p.1 ∧ p.1 ≤ (n : ℤ)) ∧ (-(n : ℤ) ≤ p.2 ∧ p.2 ≤ (n : ℤ)) ∧
        (p.1.natAbs = n ∨ p.2.natAbs = n) := by
  simp [OMA.S_oeis_a329076.steps, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_assoc]

private lemma sum_steps {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : 1 ≤ n) (f : ℤ × ℤ → α) :
    ∑ p ∈ OMA.S_oeis_a329076.steps n, f p =
      (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (f ((n : ℤ), k) + f (-(n : ℤ), k))) +
      (∑ k ∈ Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ),
        (f (k, (n : ℤ)) + f (k, -(n : ℤ)))) := by
  let I₁ := Finset.Icc (-(n : ℤ)) (n : ℤ)
  let I₂ := Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ)
  let sR := I₁.image (fun k => ((n : ℤ), k))
  let sL := I₁.image (fun k => (-(n : ℤ), k))
  let sT := I₂.image (fun k => (k, (n : ℤ)))
  let sB := I₂.image (fun k => (k, -(n : ℤ)))
  have hRL : Disjoint sR sL := by
    rw [Finset.disjoint_left]
    intro p hpR hpL
    rcases Finset.mem_image.mp hpR with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hpL with ⟨k₂, _, h⟩
    have h1 : (n : ℤ) = -(n : ℤ) := (Prod.mk.inj h).1.symm
    omega
  have hTB : Disjoint sT sB := by
    rw [Finset.disjoint_left]
    intro p hpT hpB
    rcases Finset.mem_image.mp hpT with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hpB with ⟨k₂, _, h⟩
    have h2 : (n : ℤ) = -(n : ℤ) := (Prod.mk.inj h).2.symm
    omega
  have hRL_TB : Disjoint (sR ∪ sL) (sT ∪ sB) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 : p.1.natAbs = n := by
      rcases Finset.mem_union.mp hp1 with h | h
      · rcases Finset.mem_image.mp h with ⟨k, _, rfl⟩; simp
      · rcases Finset.mem_image.mp h with ⟨k, _, rfl⟩; simp
    have h2 : p.1.natAbs ≤ n - 1 := by
      rcases Finset.mem_union.mp hp2 with h | h
      · rcases Finset.mem_image.mp h with ⟨k, hk, rfl⟩
        simp only [I₂, Finset.mem_Icc] at hk; dsimp only; omega
      · rcases Finset.mem_image.mp h with ⟨k, hk, rfl⟩
        simp only [I₂, Finset.mem_Icc] at hk; dsimp only; omega
    omega
  have hunion : OMA.S_oeis_a329076.steps n = (sR ∪ sL) ∪ (sT ∪ sB) := by
    ext p
    rw [mem_steps_iff]
    simp only [Finset.mem_union, sR, sL, sT, sB, Finset.mem_image, I₁, I₂, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp1l, hp1u⟩, ⟨hp2l, hp2u⟩, h | h⟩
      · left
        have hcases : p.1 = (n : ℤ) ∨ p.1 = -(n : ℤ) := by omega
        rcases hcases with h1 | h1
        · left; exact ⟨p.2, ⟨hp2l, hp2u⟩, Prod.ext h1.symm rfl⟩
        · right; exact ⟨p.2, ⟨hp2l, hp2u⟩, Prod.ext h1.symm rfl⟩
      · by_cases h1 : p.1.natAbs = n
        · left
          have hcases : p.1 = (n : ℤ) ∨ p.1 = -(n : ℤ) := by omega
          rcases hcases with h1' | h1'
          · left; exact ⟨p.2, ⟨hp2l, hp2u⟩, Prod.ext h1'.symm rfl⟩
          · right; exact ⟨p.2, ⟨hp2l, hp2u⟩, Prod.ext h1'.symm rfl⟩
        · right
          have hp1b : -((n - 1 : ℕ) : ℤ) ≤ p.1 ∧ p.1 ≤ ((n - 1 : ℕ) : ℤ) := by omega
          have hcases : p.2 = (n : ℤ) ∨ p.2 = -(n : ℤ) := by omega
          rcases hcases with h2 | h2
          · left; exact ⟨p.1, hp1b, Prod.ext rfl h2.symm⟩
          · right; exact ⟨p.1, hp1b, Prod.ext rfl h2.symm⟩
    · rintro ((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)) <;>
        (dsimp only; refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩)
      · left; omega
      · left; omega
      · right; omega
      · right; omega
  rw [hunion, Finset.sum_union hRL_TB, Finset.sum_union hRL, Finset.sum_union hTB]
  rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2),
      Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2),
      Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1),
      Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

private lemma sum_steps_swap {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℤ × ℤ → α) :
    ∑ p ∈ OMA.S_oeis_a329076.steps n, f (p.2, p.1) =
      ∑ p ∈ OMA.S_oeis_a329076.steps n, f p := by
  apply Finset.sum_bij (fun p _ => (p.2, p.1))
  · intro p hp
    rw [mem_steps_iff] at hp ⊢
    exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  · intro a _ b _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro b hb
    refine ⟨(b.2, b.1), ?_, rfl⟩
    rw [mem_steps_iff] at hb ⊢
    exact ⟨hb.2.1, hb.1, hb.2.2.symm⟩
  · intro _ _; rfl

private lemma sum_steps_neg {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℤ × ℤ → α) :
    ∑ p ∈ OMA.S_oeis_a329076.steps n, f (-p.1, -p.2) =
      ∑ p ∈ OMA.S_oeis_a329076.steps n, f p := by
  apply Finset.sum_bij (fun p _ => (-p.1, -p.2))
  · intro p hp
    rw [mem_steps_iff] at hp ⊢
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
    simpa [Int.natAbs_neg] using hp.2.2
  · intro a _ b _ h
    exact Prod.ext (neg_inj.mp (Prod.mk.inj h).1) (neg_inj.mp (Prod.mk.inj h).2)
  · intro b hb
    refine ⟨(-b.1, -b.2), ?_, by simp⟩
    rw [mem_steps_iff] at hb ⊢
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
    simpa [Int.natAbs_neg] using hb.2.2
  · intro _ _; rfl

private lemma Φ_symm (n : ℕ) (u v : ℝ) : Φ n u v = Φ n v u := by
  unfold Φ
  congr 1
  rw [← sum_steps_swap n (fun p => Real.cos ((p.1 : ℝ) * u + (p.2 : ℝ) * v))]
  apply Finset.sum_congr rfl
  intro p _
  congr 1; ring

private lemma Φ_eq_dirichlet {n : ℕ} (hn : 1 ≤ n) (u v : ℝ) :
    Φ n u v = (Real.cos ((n : ℝ) * u) * D n v + Real.cos ((n : ℝ) * v) * D (n - 1) u) /
      (4 * (n : ℝ)) := by
  unfold Φ D
  rw [sum_steps hn (fun p => Real.cos ((p.1 : ℝ) * u + (p.2 : ℝ) * v))]
  have h1 : ∀ k : ℤ,
      Real.cos ((n : ℝ) * u + (k : ℝ) * v) + Real.cos (-(n : ℝ) * u + (k : ℝ) * v) =
        (2 * Real.cos ((n : ℝ) * u)) * Real.cos ((k : ℝ) * v) := by
    intro k
    rw [show -(n : ℝ) * u + (k : ℝ) * v = (k : ℝ) * v - (n : ℝ) * u by ring,
      show (n : ℝ) * u + (k : ℝ) * v = (k : ℝ) * v + (n : ℝ) * u by ring,
      Real.cos_add, Real.cos_sub]
    ring
  have h2 : ∀ k : ℤ,
      Real.cos ((k : ℝ) * u + (n : ℝ) * v) + Real.cos ((k : ℝ) * u + -(n : ℝ) * v) =
        (2 * Real.cos ((n : ℝ) * v)) * Real.cos ((k : ℝ) * u) := by
    intro k
    rw [show (k : ℝ) * u + -(n : ℝ) * v = (k : ℝ) * u - (n : ℝ) * v by ring,
      Real.cos_add, Real.cos_sub]
    ring
  have hsum1 : ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      (Real.cos ((n : ℝ) * u + (k : ℝ) * v) + Real.cos (-(n : ℝ) * u + (k : ℝ) * v)) =
      (2 * Real.cos ((n : ℝ) * u)) * ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), Real.cos ((k : ℝ) * v) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => h1 k)
  have hsum2 : ∑ k ∈ Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ),
      (Real.cos ((k : ℝ) * u + (n : ℝ) * v) + Real.cos ((k : ℝ) * u + -(n : ℝ) * v)) =
      (2 * Real.cos ((n : ℝ) * v)) *
        ∑ k ∈ Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ), Real.cos ((k : ℝ) * u) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => h2 k)
  dsimp only
  simp only [Int.cast_neg, Int.cast_natCast]
  rw [hsum1, hsum2]
  ring

private lemma D_neg (m : ℕ) (t : ℝ) : D m (-t) = D m t := by
  unfold D
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_neg, Real.cos_neg]

private lemma Φ_neg_left {n : ℕ} (hn : 1 ≤ n) (u v : ℝ) : Φ n (-u) v = Φ n u v := by
  rw [Φ_eq_dirichlet hn, Φ_eq_dirichlet hn, mul_neg, Real.cos_neg, D_neg]

private lemma Φ_neg_right {n : ℕ} (hn : 1 ≤ n) (u v : ℝ) : Φ n u (-v) = Φ n u v := by
  rw [Φ_symm, Φ_neg_left hn, Φ_symm]

private lemma eight_n_mul_Φ_eq_sum_exp {n : ℕ} (hn : 1 ≤ n) (u v : ℝ) :
    ((8 * (n : ℝ) * Φ n u v : ℝ) : ℂ) =
      ∑ s ∈ OMA.S_oeis_a329076.steps n,
        Complex.exp (Complex.I * ((s.1 : ℂ) * (u : ℂ) + (s.2 : ℂ) * (v : ℂ))) := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hlhs : 8 * (n : ℝ) * Φ n u v =
      ∑ s ∈ OMA.S_oeis_a329076.steps n, Real.cos ((s.1 : ℝ) * u + (s.2 : ℝ) * v) := by
    unfold Φ
    rw [← mul_assoc, mul_one_div_cancel (by exact mul_ne_zero (by norm_num) hn_ne), one_mul]
  rw [hlhs, Complex.ofReal_sum]
  have hneg := sum_steps_neg n
    (fun s => Complex.exp (Complex.I * ((s.1 : ℂ) * (u : ℂ) + (s.2 : ℂ) * (v : ℂ))))
  have h2 : (2 : ℂ) * ∑ s ∈ OMA.S_oeis_a329076.steps n,
        Complex.exp (Complex.I * ((s.1 : ℂ) * (u : ℂ) + (s.2 : ℂ) * (v : ℂ))) =
      (2 : ℂ) * ∑ s ∈ OMA.S_oeis_a329076.steps n,
        (Real.cos ((s.1 : ℝ) * u + (s.2 : ℝ) * v) : ℂ) := by
    calc (2 : ℂ) * ∑ s ∈ OMA.S_oeis_a329076.steps n,
          Complex.exp (Complex.I * ((s.1 : ℂ) * (u : ℂ) + (s.2 : ℂ) * (v : ℂ)))
        = (∑ s ∈ OMA.S_oeis_a329076.steps n,
            Complex.exp (Complex.I * ((s.1 : ℂ) * (u : ℂ) + (s.2 : ℂ) * (v : ℂ)))) +
          (∑ s ∈ OMA.S_oeis_a329076.steps n,
            Complex.exp (Complex.I * (((-s.1 : ℤ) : ℂ) * (u : ℂ) + ((-s.2 : ℤ) : ℂ) * (v : ℂ)))) := by
          rw [hneg]; ring
      _ = ∑ s ∈ OMA.S_oeis_a329076.steps n,
            (Complex.exp (Complex.I * ((s.1 : ℂ) * (u : ℂ) + (s.2 : ℂ) * (v : ℂ))) +
             Complex.exp (Complex.I * (((-s.1 : ℤ) : ℂ) * (u : ℂ) + ((-s.2 : ℤ) : ℂ) * (v : ℂ)))) := by
          rw [← Finset.sum_add_distrib]
      _ = ∑ s ∈ OMA.S_oeis_a329076.steps n,
            ((2 : ℂ) * (Real.cos ((s.1 : ℝ) * u + (s.2 : ℝ) * v) : ℂ)) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Complex.ofReal_cos, Complex.cos]
          have e1 : Complex.I * ((s.1 : ℂ) * (u : ℂ) + (s.2 : ℂ) * (v : ℂ)) =
              (((s.1 : ℝ) * u + (s.2 : ℝ) * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
          have e2 : Complex.I * (((-s.1 : ℤ) : ℂ) * (u : ℂ) + ((-s.2 : ℤ) : ℂ) * (v : ℂ)) =
              -((((s.1 : ℝ) * u + (s.2 : ℝ) * v : ℝ) : ℂ) * Complex.I) := by push_cast; ring
          rw [e1, e2]
          ring
      _ = (2 : ℂ) * ∑ s ∈ OMA.S_oeis_a329076.steps n,
            (Real.cos ((s.1 : ℝ) * u + (s.2 : ℝ) * v) : ℂ) := by
          rw [Finset.mul_sum]
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2.symm

/-! ### Part 1: 2D Fourier integral identity -/

private lemma integral_exp_I_int_mul (k : ℤ) :
    ∫ u in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * (u : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    ring
  · simp only [hk, ↓reduceIte]
    have hIk : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun u => Complex.exp (Complex.I * (k : ℂ) * (u : ℂ)) / (Complex.I * (k : ℂ))
    have hderiv : ∀ u ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (k : ℂ) * (u : ℂ))) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => Complex.I * (k : ℂ) * (x : ℂ)) (Complex.I * (k : ℂ)) u := by
        simpa [mul_one] using h1.const_mul (Complex.I * (k : ℂ))
      have h3 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
          (Complex.exp (Complex.I * (k : ℂ) * (u : ℂ)) * (Complex.I * (k : ℂ))) u :=
        h2.cexp
      simpa [F, mul_div_cancel_right₀ _ hIk] using h3.div_const (Complex.I * (k : ℂ))
    have hint : IntervalIntegrable (fun u : ℝ => Complex.exp (Complex.I * (k : ℂ) * (u : ℂ)))
        volume (-Real.pi) Real.pi := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F]
    have hexp : Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have harg : Complex.I * (k : ℂ) * (Real.pi : ℂ) =
          Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, sub_self]

private lemma a_div_pow_eq_integral {n : ℕ} (hn : 1 ≤ n) :
    (OMA.S_oeis_a329076.a n : ℝ) / (8 * (n : ℝ)) ^ n =
      (1 / (4 * Real.pi ^ 2)) *
        ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi, (Φ n u v) ^ n := by
  let S := OMA.S_oeis_a329076.steps n
  have hpow : ∀ u v : ℝ,
      (((8 * (n : ℝ) * Φ n u v) ^ n : ℝ) : ℂ) =
        ∑ w : Fin n → S,
          Complex.exp (Complex.I * (((∑ i, ((w i : S) : ℤ × ℤ)).1 : ℤ) : ℂ) * (u : ℂ)) *
          Complex.exp (Complex.I * (((∑ i, ((w i : S) : ℤ × ℤ)).2 : ℤ) : ℂ) * (v : ℂ)) := by
    intro u v
    rw [Complex.ofReal_pow, eight_n_mul_Φ_eq_sum_exp hn u v]
    have hsum_coe :
        (∑ s ∈ S, Complex.exp (Complex.I * ((s.1 : ℂ) * (u : ℂ) + (s.2 : ℂ) * (v : ℂ)))) =
          ∑ s : S, Complex.exp (Complex.I * (((s : ℤ × ℤ).1 : ℂ) * (u : ℂ) +
            ((s : ℤ × ℤ).2 : ℂ) * (v : ℂ))) :=
      (Finset.sum_coe_sort S _).symm
    rw [hsum_coe]
    calc (∑ s : S, Complex.exp (Complex.I * (((s : ℤ × ℤ).1 : ℂ) * (u : ℂ) +
            ((s : ℤ × ℤ).2 : ℂ) * (v : ℂ)))) ^ n
        = ∏ _i : Fin n, ∑ s : S,
            Complex.exp (Complex.I * (((s : ℤ × ℤ).1 : ℂ) * (u : ℂ) +
              ((s : ℤ × ℤ).2 : ℂ) * (v : ℂ))) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∑ w : Fin n → S, ∏ i : Fin n,
            Complex.exp (Complex.I * ((((w i : S) : ℤ × ℤ).1 : ℂ) * (u : ℂ) +
              (((w i : S) : ℤ × ℤ).2 : ℂ) * (v : ℂ))) := by
          rw [Fintype.prod_sum]
      _ = ∑ w : Fin n → S,
            Complex.exp (Complex.I * (((∑ i, ((w i : S) : ℤ × ℤ)).1 : ℤ) : ℂ) * (u : ℂ)) *
            Complex.exp (Complex.I * (((∑ i, ((w i : S) : ℤ × ℤ)).2 : ℤ) : ℂ) * (v : ℂ)) := by
          apply Finset.sum_congr rfl
          intro w _
          rw [← Complex.exp_sum, ← Complex.exp_add]
          congr 1
          rw [Prod.fst_sum, Prod.snd_sum]
          push_cast
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
  have hint_complex :
      ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi,
        (((8 * (n : ℝ) * Φ n u v) ^ n : ℝ) : ℂ) =
        (OMA.S_oeis_a329076.a n : ℂ) * (4 * (Real.pi : ℂ) ^ 2) := by
    have hinner : ∀ u : ℝ,
        ∫ v in (-Real.pi)..Real.pi, (((8 * (n : ℝ) * Φ n u v) ^ n : ℝ) : ℂ) =
          ∑ w : Fin n → S,
            Complex.exp (Complex.I * (((∑ i, ((w i : S) : ℤ × ℤ)).1 : ℤ) : ℂ) * (u : ℂ)) *
              (if (∑ i, ((w i : S) : ℤ × ℤ)).2 = 0 then (2 * Real.pi : ℂ) else 0) := by
      intro u
      simp_rw [hpow u]
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro w _
        rw [intervalIntegral.integral_const_mul, integral_exp_I_int_mul]
      · intro w _
        apply Continuous.intervalIntegrable
        fun_prop
    simp_rw [hinner]
    rw [intervalIntegral.integral_finsetSum]
    · trans ∑ w : Fin n → S,
          if ∑ i, ((w i : S) : ℤ × ℤ) = 0 then (4 * (Real.pi : ℂ) ^ 2) else 0
      · apply Finset.sum_congr rfl
        intro w _
        rw [intervalIntegral.integral_mul_const, integral_exp_I_int_mul]
        by_cases h1 : (∑ i, ((w i : S) : ℤ × ℤ)).1 = 0 <;>
        by_cases h2 : (∑ i, ((w i : S) : ℤ × ℤ)).2 = 0
        · have h0 : ∑ i, ((w i : S) : ℤ × ℤ) = 0 := Prod.ext h1 h2
          rw [if_pos h1, if_pos h2, if_pos h0]; ring
        · have h0 : ∑ i, ((w i : S) : ℤ × ℤ) ≠ 0 := fun h => h2 (congrArg Prod.snd h)
          rw [if_pos h1, if_neg h2, if_neg h0, mul_zero]
        · have h0 : ∑ i, ((w i : S) : ℤ × ℤ) ≠ 0 := fun h => h1 (congrArg Prod.fst h)
          rw [if_neg h1, if_pos h2, if_neg h0, zero_mul]
        · have h0 : ∑ i, ((w i : S) : ℤ × ℤ) ≠ 0 := fun h => h1 (congrArg Prod.fst h)
          rw [if_neg h1, if_neg h2, if_neg h0, mul_zero]
      · simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
        congr 1
        unfold OMA.S_oeis_a329076.a
        rw [Fintype.card_subtype]
    · intro w _
      apply Continuous.intervalIntegrable
      fun_prop
  have hint_real :
      ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi, (8 * (n : ℝ) * Φ n u v) ^ n =
        (OMA.S_oeis_a329076.a n : ℝ) * (4 * Real.pi ^ 2) := by
    apply Complex.ofReal_injective
    simp_rw [intervalIntegral.integral_ofReal] at hint_complex
    rw [hint_complex]
    push_cast
    ring
  have hmul : ∀ u v : ℝ, (8 * (n : ℝ) * Φ n u v) ^ n = (8 * (n : ℝ)) ^ n * (Φ n u v) ^ n := by
    intro u v; rw [mul_pow]
  simp_rw [hmul, intervalIntegral.integral_const_mul] at hint_real
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h8n_ne : (8 * (n : ℝ)) ^ n ≠ 0 := by positivity
  have hpi_ne : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [h8n_ne, hpi_ne]
  linarith

private lemma integral_even {g : ℝ → ℝ} (hg : Continuous g) (heven : ∀ x, g (-x) = g x) :
    ∫ x in (-Real.pi)..Real.pi, g x = 2 * ∫ x in (0 : ℝ)..Real.pi, g x := by
  have hint : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable a b
  have h1 : ∫ x in (-Real.pi)..Real.pi, g x =
      (∫ x in (-Real.pi)..(0 : ℝ), g x) + (∫ x in (0 : ℝ)..Real.pi, g x) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  have h2 : ∫ x in (-Real.pi)..(0 : ℝ), g x = ∫ x in (0 : ℝ)..Real.pi, g x := by
    have := intervalIntegral.integral_comp_neg g (a := -Real.pi) (b := 0)
    simp only [neg_zero, neg_neg] at this
    rw [← this]
    apply intervalIntegral.integral_congr
    intro x _; exact (heven x).symm
  linarith

private lemma a_div_pow_eq_quad_integral {n : ℕ} (hn : 1 ≤ n) :
    (OMA.S_oeis_a329076.a n : ℝ) / (8 * (n : ℝ)) ^ n =
      (1 / Real.pi ^ 2) *
        ∫ u in (0 : ℝ)..Real.pi, ∫ v in (0 : ℝ)..Real.pi, (Φ n u v) ^ n := by
  rw [a_div_pow_eq_integral hn]
  have hinner : ∀ u : ℝ,
      ∫ v in (-Real.pi)..Real.pi, (Φ n u v) ^ n =
        2 * ∫ v in (0 : ℝ)..Real.pi, (Φ n u v) ^ n := by
    intro u
    apply integral_even
    · exact ((continuous_Φ n).comp (continuous_const.prodMk continuous_id)).pow n
    · intro v; rw [Φ_neg_right hn]
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  let G : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..Real.pi, (Φ n u v) ^ n
  have hG_cont : Continuous G := continuous_int_Φ_pow n 0 Real.pi
  have houter : ∫ u in (-Real.pi)..Real.pi, G u = 2 * ∫ u in (0 : ℝ)..Real.pi, G u := by
    apply integral_even hG_cont
    intro u; simp only [G, Φ_neg_left hn]
  change (1 / (4 * Real.pi ^ 2)) * (2 * ∫ u in (-Real.pi)..Real.pi, G u) =
      (1 / Real.pi ^ 2) * ∫ u in (0 : ℝ)..Real.pi, G u
  rw [houter]
  ring

/-! ### Part 2: Elementary trig/exp inequalities and Dirichlet kernel tail bound -/

private lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have hmono : MonotoneOn (fun t => t - Real.sin t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro t _
      have hd : HasDerivAt (fun s => s - Real.sin s) (1 - Real.cos t) t :=
        (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
      rw [hd.deriv]; linarith [Real.cos_le_one t]
  have h := hmono Set.self_mem_Ici hx hx
  simp only [Real.sin_zero, sub_zero] at h
  linarith

private lemma cos_lower_nonneg {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hmono : MonotoneOn (fun t => Real.cos t - (1 - t ^ 2 / 2)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro t ht
      have h1 := (Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const 2))
      have heq : -Real.sin t - (0 - (2 : ℕ) * t ^ (2 - 1) / 2) = -Real.sin t + t := by
        norm_num
      have hd : HasDerivAt (fun s => Real.cos s - (1 - s ^ 2 / 2)) (-Real.sin t + t) t := by
        rw [← heq]; exact h1
      rw [hd.deriv]
      linarith [sin_le_self_of_nonneg (le_of_lt (by simpa using ht))]
  have h := hmono Set.self_mem_Ici hx hx
  simp only [Real.cos_zero, sq, mul_zero, zero_div, sub_zero, sub_self] at h
  linarith

private lemma cos_lower (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := cos_lower_nonneg (abs_nonneg x)
  rwa [sq_abs, Real.cos_abs] at h

private lemma sin_lower {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hmono : MonotoneOn (fun t => Real.sin t - (t - t ^ 3 / 6)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro t ht
      have h1 := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub
        ((hasDerivAt_pow 3 t).div_const 6))
      have heq : Real.cos t - (1 - (3 : ℕ) * t ^ (3 - 1) / 6) =
          Real.cos t - (1 - t ^ 2 / 2) := by norm_num; ring
      have hd : HasDerivAt (fun s => Real.sin s - (s - s ^ 3 / 6))
          (Real.cos t - (1 - t ^ 2 / 2)) t := by
        rw [← heq]; exact h1
      rw [hd.deriv]
      linarith [cos_lower t]
  have h := hmono Set.self_mem_Ici hx hx
  simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_self] at h
  linarith

private lemma cos_upper_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hmono : MonotoneOn (fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro t ht
      have h1 := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
      have heq : 0 - (2 : ℕ) * t ^ (2 - 1) / 2 + (4 : ℕ) * t ^ (4 - 1) / 24 - -Real.sin t =
          Real.sin t - (t - t ^ 3 / 6) := by norm_num; ring
      have hd : HasDerivAt (fun s => 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s)
          (Real.sin t - (t - t ^ 3 / 6)) t := by
        rw [← heq]; exact h1
      rw [hd.deriv]
      linarith [sin_lower (le_of_lt (by simpa using ht))]
  have h := hmono Set.self_mem_Ici hx hx
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, add_zero, sub_self] at h
  linarith

private lemma cos_upper (x : ℝ) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := cos_upper_nonneg (abs_nonneg x)
  have h4 : |x| ^ 4 = x ^ 4 := by
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
      _ = x ^ 4 := by ring
  rwa [sq_abs, h4, Real.cos_abs] at h

private lemma exp_neg_le_quad {y : ℝ} (hy : 0 ≤ y) : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have hmono : MonotoneOn (fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro t _
      have h1 := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_id t).neg.exp)
      have heq : 0 - 1 + (2 : ℕ) * t ^ (2 - 1) / 2 - Real.exp (-t) * -1 =
          -1 + t + Real.exp (-t) := by norm_num
      have hd : HasDerivAt (fun s => 1 - s + s ^ 2 / 2 - Real.exp (-s))
          (-1 + t + Real.exp (-t)) t := by
        rw [← heq]; exact h1
      rw [hd.deriv]
      linarith [Real.add_one_le_exp (-t)]
  have h := hmono Set.self_mem_Ici hy hy
  simp only [neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, sub_self] at h
  linarith

private lemma sin_le_sub_cube_div_12 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 3 / 2) :
    Real.sin x ≤ x - x ^ 3 / 12 := by
  have hmono : MonotoneOn (fun t => t - t ^ 3 / 12 - Real.sin t) (Set.Icc 0 (3 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (3 / 2))
    · fun_prop
    · fun_prop
    · intro t ht
      rw [interior_Icc] at ht
      have h1 := ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 12)).sub
        (Real.hasDerivAt_sin t)
      have heq : 1 - (3 : ℕ) * t ^ (3 - 1) / 12 - Real.cos t =
          1 - t ^ 2 / 4 - Real.cos t := by norm_num; ring
      have hd : HasDerivAt (fun s => s - s ^ 3 / 12 - Real.sin s)
          (1 - t ^ 2 / 4 - Real.cos t) t := by
        rw [← heq]; exact h1
      rw [hd.deriv]
      have hcu := cos_upper t
      have ht2 : t ^ 2 ≤ 9 / 4 := by nlinarith [ht.1, ht.2]
      have ht4 : t ^ 4 / 24 ≤ t ^ 2 / 4 := by
        have : t ^ 4 = t ^ 2 * t ^ 2 := by ring
        rw [this]
        nlinarith [sq_nonneg t, ht2]
      linarith
  have h := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_self] at h
  linarith

private lemma abs_sin_le_one_sub_mul {c x : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hcx : c ≤ x) :
    |Real.sin x| ≤ (1 - c ^ 2 / 12) * x := by
  by_cases hx : x ≤ 3 / 2
  · have hsin_nn : 0 ≤ Real.sin x :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
    rw [abs_of_nonneg hsin_nn]
    have hle := sin_le_sub_cube_div_12 (by linarith) hx
    have hcx2 : c ^ 2 * x ≤ x ^ 3 := by
      have : c ^ 2 ≤ x ^ 2 := by nlinarith
      nlinarith
    linarith
  · have hx' : 3 / 2 < x := lt_of_not_ge hx
    have h1 : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    nlinarith

private lemma D_mul_sin_half (m : ℕ) (t : ℝ) :
    D m t * Real.sin (t / 2) = Real.sin (((m : ℝ) + 1 / 2) * t) := by
  induction m with
  | zero =>
    unfold D
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, Int.cast_zero,
      zero_mul, Real.cos_zero, one_mul, zero_add]
    congr 1; ring
  | succ m ih =>
    have hstep : D (m + 1) t = D m t + 2 * Real.cos (((m + 1 : ℕ) : ℝ) * t) := by
      unfold D
      have hIcc : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
          insert (-((m + 1 : ℕ) : ℤ)) (insert ((m + 1 : ℕ) : ℤ)
            (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert, Finset.sum_insert]
      · push_cast
        rw [show -((m : ℝ) + 1) * t = -(((m : ℝ) + 1) * t) by ring, Real.cos_neg]
        ring
      · simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hstep, add_mul, ih]
    have htrig : 2 * Real.cos (((m + 1 : ℕ) : ℝ) * t) * Real.sin (t / 2) =
        Real.sin ((((m + 1 : ℕ) : ℝ) + 1 / 2) * t) - Real.sin (((m : ℝ) + 1 / 2) * t) := by
      have h1 : (((m + 1 : ℕ) : ℝ) + 1 / 2) * t = ((m + 1 : ℕ) : ℝ) * t + t / 2 := by
        push_cast; ring
      have h2 : ((m : ℝ) + 1 / 2) * t = ((m + 1 : ℕ) : ℝ) * t - t / 2 := by
        push_cast; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    linarith

private lemma abs_D_le (m : ℕ) (t : ℝ) : |D m t| ≤ 2 * (m : ℝ) + 1 := by
  unfold D
  calc |∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), Real.cos ((k : ℝ) * t)|
      ≤ ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), |Real.cos ((k : ℝ) * t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (1 : ℝ) :=
        Finset.sum_le_sum (fun k _ => Real.abs_cos_le_one _)
    _ = ((Finset.Icc (-(m : ℤ)) (m : ℤ)).card : ℝ) := by simp
    _ = 2 * (m : ℝ) + 1 := by
        rw [Int.card_Icc]
        have h : (m : ℤ) + 1 - -(m : ℤ) = ((2 * m + 1 : ℕ) : ℤ) := by omega
        rw [h, Int.toNat_natCast]
        push_cast
        ring

private lemma abs_Φ_le_on_tail_left {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, ∀ u ∈ Set.Icc (δ / (n : ℝ)) Real.pi, ∀ v : ℝ,
      |Φ n u v| ≤ 1 - δ ^ 2 / 384 := by
  refine ⟨max 3 (Nat.ceil (16 / δ) + 1), le_max_left _ _, fun n hn u hu v => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h16 : 16 / δ ≤ (n : ℝ) := by
    have hceil : (Nat.ceil (16 / δ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn))
    exact le_trans (Nat.le_ceil _) hceil
  have hδn : 16 ≤ δ * (n : ℝ) := by
    have h := (div_le_iff₀ hδ0).mp h16
    linarith
  have hΦ_tri : |Φ n u v| ≤ (|D n v| + |D (n - 1) u|) / (4 * (n : ℝ)) := by
    rw [Φ_eq_dirichlet hn1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * n)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc |Real.cos ((n : ℝ) * u) * D n v + Real.cos ((n : ℝ) * v) * D (n - 1) u|
        ≤ |Real.cos ((n : ℝ) * u) * D n v| + |Real.cos ((n : ℝ) * v) * D (n - 1) u| :=
          abs_add_le _ _
      _ = |Real.cos ((n : ℝ) * u)| * |D n v| + |Real.cos ((n : ℝ) * v)| * |D (n - 1) u| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * |D n v| + 1 * |D (n - 1) u| :=
          add_le_add
            (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
      _ = |D n v| + |D (n - 1) u| := by ring
  have hDv : |D n v| ≤ 2 * (n : ℝ) + 1 := abs_D_le n v
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu.1
  have hsin_pos : 0 < Real.sin (u / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hu.2, Real.pi_pos])
  have hD_eq : |D (n - 1) u| = |Real.sin ((((n - 1 : ℕ) : ℝ) + 1 / 2) * u)| / Real.sin (u / 2) := by
    have hmul := D_mul_sin_half (n - 1) u
    have habs : |D (n - 1) u| * Real.sin (u / 2) = |Real.sin ((((n - 1 : ℕ) : ℝ) + 1 / 2) * u)| := by
      rw [← abs_of_pos hsin_pos, ← abs_mul, hmul]
    exact (eq_div_iff hsin_pos.ne').mpr habs
  have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
  by_cases hu4 : 4 / (n : ℝ) ≤ u
  · -- Outer regime: u ∈ [4/n, π]
    have hjordan : u / Real.pi ≤ Real.sin (u / 2) := by
      have h := Real.mul_le_sin (by linarith : 0 ≤ u / 2) (by linarith [hu.2] : u / 2 ≤ Real.pi / 2)
      have heq : 2 / Real.pi * (u / 2) = u / Real.pi := by ring
      linarith
    have hsin_lo : 4 / (Real.pi * (n : ℝ)) ≤ Real.sin (u / 2) := by
      calc 4 / (Real.pi * (n : ℝ)) = (4 / (n : ℝ)) / Real.pi := by ring
        _ ≤ u / Real.pi := div_le_div_of_nonneg_right hu4 Real.pi_pos.le
        _ ≤ Real.sin (u / 2) := hjordan
    have hDu : |D (n - 1) u| ≤ (4 / 5 : ℝ) * (n : ℝ) := by
      rw [hD_eq]
      calc |Real.sin ((((n - 1 : ℕ) : ℝ) + 1 / 2) * u)| / Real.sin (u / 2)
          ≤ 1 / (4 / (Real.pi * (n : ℝ))) :=
            div_le_div₀ (by norm_num) (Real.abs_sin_le_one _) (by positivity) hsin_lo
        _ = (Real.pi / 4) * (n : ℝ) := by field_simp [Real.pi_ne_zero, hn_pos.ne']
        _ ≤ (4 / 5 : ℝ) * (n : ℝ) := by
            have hpi : Real.pi < 3.15 := Real.pi_lt_d2
            nlinarith
    have hΦ_le : |Φ n u v| ≤ 4 / 5 := by
      calc |Φ n u v| ≤ (|D n v| + |D (n - 1) u|) / (4 * (n : ℝ)) := hΦ_tri
        _ ≤ (2 * (n : ℝ) + 1 + (4 / 5 : ℝ) * (n : ℝ)) / (4 * (n : ℝ)) :=
            div_le_div_of_nonneg_right (add_le_add hDv hDu) (by positivity)
        _ ≤ 4 / 5 := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * n)]
            have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
            linarith
    have hδ2 : δ ^ 2 ≤ 1 / 16 := by nlinarith
    linarith
  · -- Inner annulus: u ∈ [δ/n, 4/n)
    have hu4' : u < 4 / (n : ℝ) := lt_of_not_ge hu4
    have hδ2 : δ ^ 2 ≤ 1 / 16 := by nlinarith
    let x := (((n - 1 : ℕ) : ℝ) + 1 / 2) * u
    have hx_eq : x = ((n : ℝ) - 1 / 2) * u := by
      dsimp only [x]; rw [hnm1]; ring
    have hx_lo : δ / 2 ≤ x := by
      rw [hx_eq]
      have hn2 : (n : ℝ) / 2 ≤ (n : ℝ) - 1 / 2 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        linarith
      calc δ / 2 = ((n : ℝ) / 2) * (δ / (n : ℝ)) := by field_simp [hn_pos.ne']
        _ ≤ ((n : ℝ) - 1 / 2) * u := mul_le_mul hn2 hu.1 (by positivity) (by linarith)
    have hnum : |Real.sin x| ≤ (1 - δ ^ 2 / 48) * x := by
      have h := abs_sin_le_one_sub_mul (c := δ / 2) (by linarith) (by linarith) hx_lo
      convert h using 2
      ring
    have hden : (u / 2) * (1 - δ ^ 2 / 192) ≤ Real.sin (u / 2) := by
      have hsl := sin_lower (by linarith : 0 ≤ u / 2)
      have hu2_sq : (u / 2) ^ 2 / 6 ≤ δ ^ 2 / 192 := by
        have h1 : (u / 2) ^ 2 ≤ (2 / (n : ℝ)) ^ 2 := by
          apply pow_le_pow_left₀ (by linarith)
            (by linarith [show 4 / (n : ℝ) = 2 * (2 / (n : ℝ)) by ring]) 2
        have h2 : (2 / (n : ℝ)) ^ 2 / 6 = 2 / (3 * (n : ℝ) ^ 2) := by ring
        have h3 : 2 / (3 * (n : ℝ) ^ 2) ≤ δ ^ 2 / 192 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [sq_nonneg (δ * (n : ℝ))]
        linarith
      have h4 : (u / 2) * (1 - δ ^ 2 / 192) ≤ u / 2 - (u / 2) ^ 3 / 6 := by
        have : (u / 2) * (u / 2) ^ 2 / 6 = (u / 2) ^ 3 / 6 := by ring
        nlinarith
      linarith
    have hden_pos : 0 < (u / 2) * (1 - δ ^ 2 / 192) :=
      mul_pos (by linarith) (by linarith)
    have hfrac : (1 - δ ^ 2 / 48) / (1 - δ ^ 2 / 192) ≤ 1 - δ ^ 2 / 96 := by
      have h192 : 0 < 1 - δ ^ 2 / 192 := by linarith
      rw [div_le_iff₀ h192]
      nlinarith [sq_nonneg (δ ^ 2)]
    have hDu : |D (n - 1) u| ≤ (1 - δ ^ 2 / 96) * (2 * (n : ℝ) - 1) := by
      rw [hD_eq]
      calc |Real.sin x| / Real.sin (u / 2)
          ≤ ((1 - δ ^ 2 / 48) * x) / ((u / 2) * (1 - δ ^ 2 / 192)) :=
            div_le_div₀ (mul_nonneg (by linarith) (by linarith)) hnum hden_pos hden
        _ = ((1 - δ ^ 2 / 48) / (1 - δ ^ 2 / 192)) * (2 * (n : ℝ) - 1) := by
            rw [hx_eq]
            have h192 : 1 - δ ^ 2 / 192 ≠ 0 := by linarith
            field_simp [hu_pos.ne', h192]
        _ ≤ (1 - δ ^ 2 / 96) * (2 * (n : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right hfrac
              (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1])
    calc |Φ n u v| ≤ (|D n v| + |D (n - 1) u|) / (4 * (n : ℝ)) := hΦ_tri
      _ ≤ (2 * (n : ℝ) + 1 + (1 - δ ^ 2 / 96) * (2 * (n : ℝ) - 1)) / (4 * (n : ℝ)) :=
          div_le_div_of_nonneg_right (add_le_add hDv hDu) (by positivity)
      _ ≤ 1 - δ ^ 2 / 384 := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * n)]
          have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          nlinarith [sq_nonneg δ]

/-! ### Part 3: Moments of `steps n` and core Gaussian bounds on `[0, δ / n]^2` -/

private lemma sum_range_sq (n : ℕ) :
    6 * ∑ k ∈ Finset.range n, ((k : ℝ) ^ 2) =
      ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma sum_Icc_sq (m : ℕ) :
    ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), ((k : ℝ) ^ 2) =
      2 * ∑ k ∈ Finset.range (m + 1), ((k : ℝ) ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert (-((m + 1 : ℕ) : ℤ)) (insert ((m + 1 : ℕ) : ℤ)
          (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert, Finset.sum_insert, ih]
    · conv_rhs => rw [Finset.sum_range_succ]
      push_cast; ring
    · simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

private lemma sum_steps_sq_fst {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ OMA.S_oeis_a329076.steps n, ((p.1 : ℝ) ^ 2) =
      (16 * (n : ℝ) ^ 3 + 2 * (n : ℝ)) / 3 := by
  rw [sum_steps hn (fun p => ((p.1 : ℝ) ^ 2))]
  dsimp only
  simp only [Int.cast_neg, Int.cast_natCast, neg_sq]
  have h1 : ∑ _k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      ((n : ℝ) ^ 2 + (n : ℝ) ^ 2) =
        (2 * (n : ℝ) + 1) * (2 * (n : ℝ) ^ 2) := by
    simp only [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
    have h : (n : ℤ) + 1 - -(n : ℤ) = ((2 * n + 1 : ℕ) : ℤ) := by omega
    rw [h, Int.toNat_natCast]
    push_cast; ring
  have h2 : ∑ k ∈ Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ),
      (((k : ℝ) ^ 2) + ((k : ℝ) ^ 2)) =
        4 * ∑ k ∈ Finset.range n, ((k : ℝ) ^ 2) := by
    have hadd : ∀ k : ℤ, ((k : ℝ) ^ 2) + ((k : ℝ) ^ 2) = 2 * ((k : ℝ) ^ 2) := fun k => by ring
    simp_rw [hadd, ← Finset.mul_sum, sum_Icc_sq (n - 1)]
    rw [Nat.sub_add_cancel hn]
    ring
  rw [h1, h2]
  have hsq := sum_range_sq n
  linarith

private lemma sum_steps_sq_snd {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ OMA.S_oeis_a329076.steps n, ((p.2 : ℝ) ^ 2) =
      (16 * (n : ℝ) ^ 3 + 2 * (n : ℝ)) / 3 :=
  (sum_steps_swap n (fun p => ((p.1 : ℝ) ^ 2))).trans (sum_steps_sq_fst hn)

private lemma sum_steps_mul {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ OMA.S_oeis_a329076.steps n, ((p.1 : ℝ) * (p.2 : ℝ)) = 0 := by
  rw [sum_steps hn (fun p => ((p.1 : ℝ) * (p.2 : ℝ)))]
  dsimp only
  simp only [Int.cast_neg, Int.cast_natCast, neg_mul, mul_neg, add_neg_cancel, Finset.sum_const_zero,
    add_zero]

private lemma card_steps {n : ℕ} (hn : 1 ≤ n) :
    ((OMA.S_oeis_a329076.steps n).card : ℝ) = 8 * (n : ℝ) := by
  have hcard : (OMA.S_oeis_a329076.steps n).card =
      ∑ _p ∈ OMA.S_oeis_a329076.steps n, (1 : ℕ) := by simp
  rw [hcard, sum_steps hn (fun _ => (1 : ℕ))]
  simp only [Finset.sum_const, smul_eq_mul, Int.card_Icc]
  have h1 : (n : ℤ) + 1 - -(n : ℤ) = ((2 * n + 1 : ℕ) : ℤ) := by omega
  have h2 : ((n - 1 : ℕ) : ℤ) + 1 - -((n - 1 : ℕ) : ℤ) = ((2 * (n - 1) + 1 : ℕ) : ℤ) := by omega
  rw [h1, h2, Int.toNat_natCast, Int.toNat_natCast]
  have hnat : (2 * n + 1) * (1 + 1) + (2 * (n - 1) + 1) * (1 + 1) = 8 * n := by omega
  exact_mod_cast hnat

private lemma sum_steps_lin_sq {n : ℕ} (hn : 1 ≤ n) (u v : ℝ) :
    (1 / (16 * (n : ℝ))) *
      ∑ p ∈ OMA.S_oeis_a329076.steps n, (((p.1 : ℝ) * u + (p.2 : ℝ) * v) ^ 2) =
        ((1 / 3 : ℝ) * (n : ℝ) ^ 2 + 1 / 24) * (u ^ 2 + v ^ 2) := by
  have hexp : ∑ p ∈ OMA.S_oeis_a329076.steps n, (((p.1 : ℝ) * u + (p.2 : ℝ) * v) ^ 2) =
      (∑ p ∈ OMA.S_oeis_a329076.steps n, ((p.1 : ℝ) ^ 2)) * u ^ 2 +
      2 * (∑ p ∈ OMA.S_oeis_a329076.steps n, ((p.1 : ℝ) * (p.2 : ℝ))) * (u * v) +
      (∑ p ∈ OMA.S_oeis_a329076.steps n, ((p.2 : ℝ) ^ 2)) * v ^ 2 := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hexp, sum_steps_sq_fst hn, sum_steps_sq_snd hn, sum_steps_mul hn]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp [hn_ne]
  ring

private lemma Φ_bounds_on_core {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ ∃ N : ℕ, 1 ≤ N ∧
      ∀ n ≥ N, ∀ u ∈ Set.Icc 0 (δ / (n : ℝ)), ∀ v ∈ Set.Icc 0 (δ / (n : ℝ)),
        Real.exp (-(1 / 3 + ε) * (n : ℝ) ^ 2 * (u ^ 2 + v ^ 2)) ≤ Φ n u v ∧
        Φ n u v ≤ Real.exp (-(1 / 3 - ε) * (n : ℝ) ^ 2 * (u ^ 2 + v ^ 2)) := by
  let δ := min (1 / 4 : ℝ) (Real.sqrt (ε / 2))
  have hδ0 : 0 < δ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_sq : δ ^ 2 ≤ ε / 2 := by
    have hle : δ ≤ Real.sqrt (ε / 2) := min_le_right _ _
    have hsq : δ ^ 2 ≤ (Real.sqrt (ε / 2)) ^ 2 := pow_le_pow_left₀ hδ0.le hle 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  let N := max 1 (Nat.ceil (1 / Real.sqrt (12 * ε)) + 1)
  refine ⟨δ, hδ0, hδ1, N, le_max_left _ _, fun n hn u hu v hv => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h12ε : 1 / (24 * (n : ℝ) ^ 2) ≤ ε / 2 := by
    have hceil : (Nat.ceil (1 / Real.sqrt (12 * ε)) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn))
    have hle : 1 / Real.sqrt (12 * ε) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) hceil
    have hsq : (1 / Real.sqrt (12 * ε)) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)] at hsq
    have hmul : 1 ≤ 12 * ε * (n : ℝ) ^ 2 := by
      rwa [div_le_iff₀ (by positivity), mul_comm] at hsq
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hquad := sum_steps_lin_sq hn1 u v
  -- Lower bound: Φ n u v ≥ 1 - ((1/3) n^2 + 1/24) (u^2 + v^2)
  have hΦ_lo : 1 - ((1 / 3 : ℝ) * (n : ℝ) ^ 2 + 1 / 24) * (u ^ 2 + v ^ 2) ≤ Φ n u v := by
    have hsum :
        ∑ p ∈ OMA.S_oeis_a329076.steps n,
          (1 - ((p.1 : ℝ) * u + (p.2 : ℝ) * v) ^ 2 / 2) ≤
        ∑ p ∈ OMA.S_oeis_a329076.steps n, Real.cos ((p.1 : ℝ) * u + (p.2 : ℝ) * v) :=
      Finset.sum_le_sum (fun p _ => cos_lower _)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.sum_div, card_steps hn1] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (8 * (n : ℝ)))
    unfold Φ
    have hsimp : (1 / (8 * (n : ℝ))) *
        (8 * (n : ℝ) - (∑ p ∈ OMA.S_oeis_a329076.steps n,
          ((p.1 : ℝ) * u + (p.2 : ℝ) * v) ^ 2) / 2) =
        1 - (1 / (16 * (n : ℝ))) *
          ∑ p ∈ OMA.S_oeis_a329076.steps n, ((p.1 : ℝ) * u + (p.2 : ℝ) * v) ^ 2 := by
      generalize ∑ p ∈ OMA.S_oeis_a329076.steps n, ((p.1 : ℝ) * u + (p.2 : ℝ) * v) ^ 2 = S
      field_simp [hn_pos.ne']; ring
    rw [hsimp, hquad] at hmul
    exact hmul
  -- Upper bound: Φ n u v ≤ 1 - (1 - δ^2 / 3) * ((1/3) n^2 + 1/24) (u^2 + v^2)
  have hΦ_hi : Φ n u v ≤ 1 - (1 - δ ^ 2 / 3) * ((1 / 3 : ℝ) * (n : ℝ) ^ 2 + 1 / 24) *
      (u ^ 2 + v ^ 2) := by
    have hpt : ∀ p ∈ OMA.S_oeis_a329076.steps n,
        Real.cos ((p.1 : ℝ) * u + (p.2 : ℝ) * v) ≤
          1 - (1 - δ ^ 2 / 3) * (((p.1 : ℝ) * u + (p.2 : ℝ) * v) ^ 2 / 2) := by
      intro p hp
      rw [mem_steps_iff] at hp
      have hp1 : |(p.1 : ℝ)| ≤ (n : ℝ) := by
        rw [abs_le]; exact ⟨by exact_mod_cast hp.1.1, by exact_mod_cast hp.1.2⟩
      have hp2 : |(p.2 : ℝ)| ≤ (n : ℝ) := by
        rw [abs_le]; exact ⟨by exact_mod_cast hp.2.1.1, by exact_mod_cast hp.2.1.2⟩
      have hx_abs : |(p.1 : ℝ) * u + (p.2 : ℝ) * v| ≤ 2 * δ := by
        calc |(p.1 : ℝ) * u + (p.2 : ℝ) * v|
            ≤ |(p.1 : ℝ) * u| + |(p.2 : ℝ) * v| := abs_add_le _ _
          _ = |(p.1 : ℝ)| * u + |(p.2 : ℝ)| * v := by
              rw [abs_mul, abs_mul, abs_of_nonneg hu.1, abs_of_nonneg hv.1]
          _ ≤ (n : ℝ) * (δ / (n : ℝ)) + (n : ℝ) * (δ / (n : ℝ)) :=
              add_le_add (mul_le_mul hp1 hu.2 hu.1 (by positivity))
                (mul_le_mul hp2 hv.2 hv.1 (by positivity))
          _ = 2 * δ := by field_simp [hn_pos.ne']; ring
      have hx2 : ((p.1 : ℝ) * u + (p.2 : ℝ) * v) ^ 2 ≤ 4 * δ ^ 2 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hx_abs 2
        rw [sq_abs] at hsq
        linarith
      have hx4 : ((p.1 : ℝ) * u + (p.2 : ℝ) * v) ^ 4 / 24 ≤
          (δ ^ 2 / 6) * ((p.1 : ℝ) * u + (p.2 : ℝ) * v) ^ 2 := by
        have h4 : ((p.1 : ℝ) * u + (p.2 : ℝ) * v) ^ 4 =
            ((p.1 : ℝ) * u + (p.2 : ℝ) * v) ^ 2 * ((p.1 : ℝ) * u + (p.2 : ℝ) * v) ^ 2 := by ring
        rw [h4]
        nlinarith [sq_nonneg ((p.1 : ℝ) * u + (p.2 : ℝ) * v), hx2]
      have hcu := cos_upper ((p.1 : ℝ) * u + (p.2 : ℝ) * v)
      linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, ← Finset.sum_div, card_steps hn1] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (8 * (n : ℝ)))
    unfold Φ
    have hsimp : (1 / (8 * (n : ℝ))) *
        (8 * (n : ℝ) - (1 - δ ^ 2 / 3) *
          ((∑ p ∈ OMA.S_oeis_a329076.steps n, ((p.1 : ℝ) * u + (p.2 : ℝ) * v) ^ 2) / 2)) =
        1 - (1 - δ ^ 2 / 3) * ((1 / (16 * (n : ℝ))) *
          ∑ p ∈ OMA.S_oeis_a329076.steps n, ((p.1 : ℝ) * u + (p.2 : ℝ) * v) ^ 2) := by
      generalize ∑ p ∈ OMA.S_oeis_a329076.steps n, ((p.1 : ℝ) * u + (p.2 : ℝ) * v) ^ 2 = S
      field_simp [hn_pos.ne']; ring
    rw [hsimp, hquad] at hmul
    linarith
  have huv_nn : 0 ≤ u ^ 2 + v ^ 2 := by positivity
  have huv_le : (n : ℝ) ^ 2 * (u ^ 2 + v ^ 2) ≤ 2 * δ ^ 2 := by
    have hu2 : (n : ℝ) ^ 2 * u ^ 2 ≤ δ ^ 2 := by
      have h : (n : ℝ) * u ≤ δ := by
        calc (n : ℝ) * u ≤ (n : ℝ) * (δ / (n : ℝ)) := mul_le_mul_of_nonneg_left hu.2 hn_pos.le
          _ = δ := by field_simp [hn_pos.ne']
      have hsq := pow_le_pow_left₀ (mul_nonneg hn_pos.le hu.1) h 2
      rw [mul_pow] at hsq
      exact hsq
    have hv2 : (n : ℝ) ^ 2 * v ^ 2 ≤ δ ^ 2 := by
      have h : (n : ℝ) * v ≤ δ := by
        calc (n : ℝ) * v ≤ (n : ℝ) * (δ / (n : ℝ)) := mul_le_mul_of_nonneg_left hv.2 hn_pos.le
          _ = δ := by field_simp [hn_pos.ne']
      have hsq := pow_le_pow_left₀ (mul_nonneg hn_pos.le hv.1) h 2
      rw [mul_pow] at hsq
      exact hsq
    linarith
  constructor
  · -- Lower exponential bound
    let y := (1 / 3 + ε) * (n : ℝ) ^ 2 * (u ^ 2 + v ^ 2)
    have hy : 0 ≤ y := by positivity
    have hexp := exp_neg_le_quad hy
    have hcoeff : (1 / 3 + ε) ^ 2 ≤ 1 := by nlinarith
    have hy2 : y ^ 2 / 2 ≤ (ε / 2) * (n : ℝ) ^ 2 * (u ^ 2 + v ^ 2) := by
      dsimp only [y]
      calc ((1 / 3 + ε) * (n : ℝ) ^ 2 * (u ^ 2 + v ^ 2)) ^ 2 / 2
          = ((1 / 3 + ε) ^ 2 * ((n : ℝ) ^ 2 * (u ^ 2 + v ^ 2)) / 2) *
              ((n : ℝ) ^ 2 * (u ^ 2 + v ^ 2)) := by ring
        _ ≤ (1 * (2 * δ ^ 2) / 2) * ((n : ℝ) ^ 2 * (u ^ 2 + v ^ 2)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            nlinarith [hcoeff, huv_le, sq_nonneg (n : ℝ), huv_nn]
        _ = δ ^ 2 * ((n : ℝ) ^ 2 * (u ^ 2 + v ^ 2)) := by ring
        _ ≤ (ε / 2) * ((n : ℝ) ^ 2 * (u ^ 2 + v ^ 2)) :=
            mul_le_mul_of_nonneg_right hδ_sq (by positivity)
        _ = (ε / 2) * (n : ℝ) ^ 2 * (u ^ 2 + v ^ 2) := by ring
    have h24 : (1 / 24 : ℝ) * (u ^ 2 + v ^ 2) ≤ (ε / 2) * (n : ℝ) ^ 2 * (u ^ 2 + v ^ 2) := by
      have h : (1 / 24 : ℝ) ≤ (ε / 2) * (n : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity)] at h12ε
        linarith
      nlinarith
    have heq : -(1 / 3 + ε) * (n : ℝ) ^ 2 * (u ^ 2 + v ^ 2) = -y := by dsimp only [y]; ring
    rw [heq]
    dsimp only [y] at hexp hy2
    linarith
  · -- Upper exponential bound
    have hcoeff_lo : (1 / 3 - ε) * (n : ℝ) ^ 2 ≤
        (1 - δ ^ 2 / 3) * ((1 / 3 : ℝ) * (n : ℝ) ^ 2 + 1 / 24) := by
      have h1 : 0 ≤ (1 - δ ^ 2 / 3) * (1 / 24 : ℝ) := by nlinarith
      have h2 : δ ^ 2 / 9 ≤ ε := by linarith
      nlinarith [sq_nonneg (n : ℝ)]
    have hlin : Φ n u v ≤ 1 + (-(1 / 3 - ε) * (n : ℝ) ^ 2 * (u ^ 2 + v ^ 2)) := by
      nlinarith
    calc Φ n u v ≤ 1 + (-(1 / 3 - ε) * (n : ℝ) ^ 2 * (u ^ 2 + v ^ 2)) := hlin
      _ ≤ Real.exp (-(1 / 3 - ε) * (n : ℝ) ^ 2 * (u ^ 2 + v ^ 2)) := by
          linarith [Real.add_one_le_exp (-(1 / 3 - ε) * (n : ℝ) ^ 2 * (u ^ 2 + v ^ 2))]

/-! ### Part 4: Tail integral bound and 2D Gaussian integral limit -/

private lemma tail_integral_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N,
      |(∫ u in (0 : ℝ)..(δ / (n : ℝ)), ∫ v in (δ / (n : ℝ))..Real.pi, (Φ n u v) ^ n) +
       (∫ u in (δ / (n : ℝ))..Real.pi, ∫ v in (0 : ℝ)..Real.pi, (Φ n u v) ^ n)| ≤
        Real.pi ^ 2 * (1 - δ ^ 2 / 384) ^ n := by
  obtain ⟨N, hN3, htail⟩ := abs_Φ_le_on_tail_left hδ0 hδ1
  refine ⟨N, hN3, fun n hn => ?_⟩
  let d := δ / (n : ℝ)
  let r := 1 - δ ^ 2 / 384
  have hn3 : 3 ≤ n := le_trans hN3 hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 1 ≤ n by omega)
  have hd0 : 0 ≤ d := by positivity
  have hd_pi : d ≤ Real.pi := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have h1 : d ≤ 1 / 4 := by
      dsimp only [d]; rw [div_le_iff₀ hn_pos]; linarith
    linarith [Real.pi_gt_three]
  have hr0 : 0 ≤ r := by dsimp only [r]; nlinarith
  have h1_le : |∫ u in (0 : ℝ)..d, ∫ v in d..Real.pi, (Φ n u v) ^ n| ≤
      d * (Real.pi - d) * r ^ n := by
    calc |∫ u in (0 : ℝ)..d, ∫ v in d..Real.pi, (Φ n u v) ^ n|
        ≤ ∫ u in (0 : ℝ)..d, |∫ v in d..Real.pi, (Φ n u v) ^ n| :=
          intervalIntegral.abs_integral_le_integral_abs hd0
      _ ≤ ∫ _u in (0 : ℝ)..d, (Real.pi - d) * r ^ n := by
          apply intervalIntegral.integral_mono_on hd0
          · exact (continuous_int_Φ_pow n d Real.pi).abs.intervalIntegrable _ _
          · exact intervalIntegrable_const
          · intro u hu
            calc |∫ v in d..Real.pi, (Φ n u v) ^ n|
                ≤ ∫ v in d..Real.pi, |(Φ n u v) ^ n| :=
                  intervalIntegral.abs_integral_le_integral_abs hd_pi
              _ ≤ ∫ _v in d..Real.pi, r ^ n := by
                  apply intervalIntegral.integral_mono_on hd_pi
                  · exact (((continuous_Φ n).comp (continuous_const.prodMk continuous_id)).pow n).abs.intervalIntegrable _ _
                  · exact intervalIntegrable_const
                  · intro v hv
                    rw [abs_pow, Φ_symm]
                    exact pow_le_pow_left₀ (abs_nonneg _) (htail n hn v hv u) n
              _ = (Real.pi - d) * r ^ n := by simp [smul_eq_mul]
      _ = d * (Real.pi - d) * r ^ n := by simp [smul_eq_mul]; ring
  have h2_le : |∫ u in d..Real.pi, ∫ v in (0 : ℝ)..Real.pi, (Φ n u v) ^ n| ≤
      (Real.pi - d) * Real.pi * r ^ n := by
    calc |∫ u in d..Real.pi, ∫ v in (0 : ℝ)..Real.pi, (Φ n u v) ^ n|
        ≤ ∫ u in d..Real.pi, |∫ v in (0 : ℝ)..Real.pi, (Φ n u v) ^ n| :=
          intervalIntegral.abs_integral_le_integral_abs hd_pi
      _ ≤ ∫ _u in d..Real.pi, Real.pi * r ^ n := by
          apply intervalIntegral.integral_mono_on hd_pi
          · exact (continuous_int_Φ_pow n 0 Real.pi).abs.intervalIntegrable _ _
          · exact intervalIntegrable_const
          · intro u hu
            calc |∫ v in (0 : ℝ)..Real.pi, (Φ n u v) ^ n|
                ≤ ∫ v in (0 : ℝ)..Real.pi, |(Φ n u v) ^ n| :=
                  intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
              _ ≤ ∫ _v in (0 : ℝ)..Real.pi, r ^ n := by
                  apply intervalIntegral.integral_mono_on Real.pi_pos.le
                  · exact (((continuous_Φ n).comp (continuous_const.prodMk continuous_id)).pow n).abs.intervalIntegrable _ _
                  · exact intervalIntegrable_const
                  · intro v _
                    rw [abs_pow]
                    exact pow_le_pow_left₀ (abs_nonneg _) (htail n hn u hu v) n
              _ = Real.pi * r ^ n := by simp [smul_eq_mul]
      _ = (Real.pi - d) * Real.pi * r ^ n := by simp [smul_eq_mul]; ring
  have htri := abs_add_le
    (∫ u in (0 : ℝ)..d, ∫ v in d..Real.pi, (Φ n u v) ^ n)
    (∫ u in d..Real.pi, ∫ v in (0 : ℝ)..Real.pi, (Φ n u v) ^ n)
  have harea : d * (Real.pi - d) + (Real.pi - d) * Real.pi ≤ Real.pi ^ 2 := by
    nlinarith [sq_nonneg d]
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  nlinarith

private lemma tendsto_gaussian_sq_cube (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 3 *
      ∫ u in (0 : ℝ)..(δ / (n : ℝ)), ∫ v in (0 : ℝ)..(δ / (n : ℝ)),
        Real.exp (-((n : ℝ) ^ 3) * c * (u ^ 2 + v ^ 2)))
      atTop (𝓝 (Real.pi / (4 * c))) := by
  have hgauss_tendsto :
      Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, Real.exp (-(t ^ 2)))
        atTop (𝓝 (Real.sqrt Real.pi / 2)) := by
    have hint : IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2))) (Set.Ioi 0) volume := by
      simpa using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).integrableOn
    have ht := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_id
    have hval : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2)) = Real.sqrt Real.pi / 2 := by
      simpa using integral_gaussian_Ioi (1 : ℝ)
    simpa [hval] using ht
  have hR_tendsto : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) * c) * δ) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) * c) atTop atTop := by
      convert h1 using 1; ext n; ring
    have h3 : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) * c)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp h2
    exact Tendsto.atTop_mul_const hδ h3
  have hI_tendsto :
      Tendsto (fun n : ℕ => ∫ t in (0 : ℝ)..(Real.sqrt ((n : ℝ) * c) * δ), Real.exp (-(t ^ 2)))
        atTop (𝓝 (Real.sqrt Real.pi / 2)) :=
    hgauss_tendsto.comp hR_tendsto
  have hlim : Tendsto
      (fun n : ℕ => (1 / c) *
        (∫ t in (0 : ℝ)..(Real.sqrt ((n : ℝ) * c) * δ), Real.exp (-(t ^ 2))) ^ 2)
      atTop (𝓝 (Real.pi / (4 * c))) := by
    have hsq := (hI_tendsto.pow 2).const_mul (1 / c)
    convert hsq using 1
    rw [div_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let A : ℝ := (n : ℝ) ^ 3 * c
  have hA_pos : 0 < A := by positivity
  have hfactor :
      ∫ u in (0 : ℝ)..(δ / (n : ℝ)), ∫ v in (0 : ℝ)..(δ / (n : ℝ)),
        Real.exp (-A * (u ^ 2 + v ^ 2)) =
        (∫ u in (0 : ℝ)..(δ / (n : ℝ)), Real.exp (-A * u ^ 2)) ^ 2 := by
    have hsplit : ∀ u v : ℝ, Real.exp (-A * (u ^ 2 + v ^ 2)) =
        Real.exp (-A * u ^ 2) * Real.exp (-A * v ^ 2) := by
      intro u v; rw [← Real.exp_add]; congr 1; ring
    simp_rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, sq]
  have hsqrtA : Real.sqrt A * (δ / (n : ℝ)) = Real.sqrt ((n : ℝ) * c) * δ := by
    have hA_eq : A = (n : ℝ) ^ 2 * ((n : ℝ) * c) := by dsimp only [A]; ring
    rw [hA_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le]
    field_simp [hn_pos.ne']
  have hsub :
      ∫ u in (0 : ℝ)..(δ / (n : ℝ)), Real.exp (-A * u ^ 2) =
        (Real.sqrt A)⁻¹ * ∫ t in (0 : ℝ)..(Real.sqrt ((n : ℝ) * c) * δ), Real.exp (-(t ^ 2)) := by
    have hsqrt_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
    have h1 := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ => Real.exp (-(t ^ 2))) (a := 0) (b := δ / (n : ℝ)) (c := Real.sqrt A) hsqrt_ne
    simp only [mul_zero, smul_eq_mul] at h1
    rw [hsqrtA] at h1
    rw [← h1]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    congr 1
    rw [mul_pow, Real.sq_sqrt hA_pos.le]
    ring
  have hrew : ∀ u v : ℝ, Real.exp (-((n : ℝ) ^ 3) * c * (u ^ 2 + v ^ 2)) =
      Real.exp (-A * (u ^ 2 + v ^ 2)) := by
    intro u v; congr 1; dsimp only [A]; ring
  simp_rw [hrew]
  rw [hfactor, hsub, mul_pow, inv_pow, Real.sq_sqrt hA_pos.le]
  dsimp only [A]
  field_simp [hn_pos.ne', hc.ne']

/-! ### Part 5: Main asymptotic limit -/

private lemma tendsto_scaled_a :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * ((OMA.S_oeis_a329076.a n : ℝ) / (8 * (n : ℝ)) ^ n))
      atTop (𝓝 (3 / (4 * Real.pi))) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hcont_L : ContinuousAt (fun c : ℝ => 1 / (4 * Real.pi * c)) (1 / 3 : ℝ) := by
    apply ContinuousAt.div continuousAt_const
    · fun_prop
    · positivity
  have hL_val : (1 : ℝ) / (4 * Real.pi * (1 / 3 : ℝ)) = 3 / (4 * Real.pi) := by ring
  rw [Metric.continuousAt_iff] at hcont_L
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := hcont_L (η / 2) (by positivity)
  let ε := min (ε₀ / 2) (1 / 6 : ℝ)
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε < 1 / 3 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε_lt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hL_plus : |1 / (4 * Real.pi * (1 / 3 + ε)) - 3 / (4 * Real.pi)| < η / 2 := by
    rw [← hL_val]
    have h := hε₀ (x := 1 / 3 + ε) (by
      rw [Real.dist_eq, show (1 / 3 : ℝ) + ε - 1 / 3 = ε by ring, abs_of_pos hε0]; exact hε_lt)
    simpa [Real.dist_eq] using h
  have hL_minus : |1 / (4 * Real.pi * (1 / 3 - ε)) - 3 / (4 * Real.pi)| < η / 2 := by
    rw [← hL_val]
    have h := hε₀ (x := 1 / 3 - ε) (by
      rw [Real.dist_eq, show (1 / 3 : ℝ) - ε - 1 / 3 = -ε by ring, abs_neg, abs_of_pos hε0]
      exact hε_lt)
    simpa [Real.dist_eq] using h
  obtain ⟨δ, hδ0, hδ1, N₁, hN₁, hΦ_bounds⟩ := Φ_bounds_on_core hε0 hε1
  obtain ⟨N₂, hN₂, htail⟩ := tail_integral_bound hδ0 hδ1
  let r := 1 - δ ^ 2 / 384
  have hr0 : 0 ≤ r := by dsimp only [r]; nlinarith
  have hr1 : r < 1 := by dsimp only [r]; nlinarith
  have htail_tendsto :
      Tendsto (fun n : ℕ => (1 / Real.pi ^ 2) * ((n : ℝ) ^ 3 * (Real.pi ^ 2 * r ^ n)))
        atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * r ^ n) atTop (𝓝 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one 3 hr0 hr1
    have h1 : Tendsto (fun n : ℕ => ((1 / Real.pi ^ 2) * Real.pi ^ 2) * ((n : ℝ) ^ 3 * r ^ n))
        atTop (𝓝 (((1 / Real.pi ^ 2) * Real.pi ^ 2) * 0)) := h0.const_mul _
    simp only [mul_zero] at h1
    convert h1 using 1
    ext n; ring
  have hlo_tendsto :
      Tendsto (fun n : ℕ =>
        (1 / Real.pi ^ 2) * ((n : ℝ) ^ 3 *
          ∫ u in (0 : ℝ)..(δ / (n : ℝ)), ∫ v in (0 : ℝ)..(δ / (n : ℝ)),
            Real.exp (-((n : ℝ) ^ 3) * (1 / 3 + ε) * (u ^ 2 + v ^ 2))) -
        (1 / Real.pi ^ 2) * ((n : ℝ) ^ 3 * (Real.pi ^ 2 * r ^ n)))
        atTop (𝓝 (1 / (4 * Real.pi * (1 / 3 + ε)))) := by
    have h := (tendsto_gaussian_sq_cube (1 / 3 + ε) δ (by linarith) hδ0).const_mul (1 / Real.pi ^ 2)
    have hsub := h.sub htail_tendsto
    convert hsub using 2
    rw [sub_zero]
    field_simp [Real.pi_ne_zero]
  have hhi_tendsto :
      Tendsto (fun n : ℕ =>
        (1 / Real.pi ^ 2) * ((n : ℝ) ^ 3 *
          ∫ u in (0 : ℝ)..(δ / (n : ℝ)), ∫ v in (0 : ℝ)..(δ / (n : ℝ)),
            Real.exp (-((n : ℝ) ^ 3) * (1 / 3 - ε) * (u ^ 2 + v ^ 2))) +
        (1 / Real.pi ^ 2) * ((n : ℝ) ^ 3 * (Real.pi ^ 2 * r ^ n)))
        atTop (𝓝 (1 / (4 * Real.pi * (1 / 3 - ε)))) := by
    have h := (tendsto_gaussian_sq_cube (1 / 3 - ε) δ (by linarith) hδ0).const_mul (1 / Real.pi ^ 2)
    have hsum := h.add htail_tendsto
    convert hsum using 2
    rw [add_zero]
    field_simp [Real.pi_ne_zero]
  have hev_lo : ∀ᶠ n : ℕ in atTop,
      3 / (4 * Real.pi) - η <
        (1 / Real.pi ^ 2) * ((n : ℝ) ^ 3 *
          ∫ u in (0 : ℝ)..(δ / (n : ℝ)), ∫ v in (0 : ℝ)..(δ / (n : ℝ)),
            Real.exp (-((n : ℝ) ^ 3) * (1 / 3 + ε) * (u ^ 2 + v ^ 2))) -
        (1 / Real.pi ^ 2) * ((n : ℝ) ^ 3 * (Real.pi ^ 2 * r ^ n)) := by
    have hlt : 3 / (4 * Real.pi) - η < 1 / (4 * Real.pi * (1 / 3 + ε)) := by
      linarith [(abs_lt.mp hL_plus).1]
    exact hlo_tendsto.eventually (Ioi_mem_nhds hlt)
  have hev_hi : ∀ᶠ n : ℕ in atTop,
      (1 / Real.pi ^ 2) * ((n : ℝ) ^ 3 *
        ∫ u in (0 : ℝ)..(δ / (n : ℝ)), ∫ v in (0 : ℝ)..(δ / (n : ℝ)),
          Real.exp (-((n : ℝ) ^ 3) * (1 / 3 - ε) * (u ^ 2 + v ^ 2))) +
      (1 / Real.pi ^ 2) * ((n : ℝ) ^ 3 * (Real.pi ^ 2 * r ^ n)) <
        3 / (4 * Real.pi) + η := by
    have hlt : 1 / (4 * Real.pi * (1 / 3 - ε)) < 3 / (4 * Real.pi) + η := by
      linarith [(abs_lt.mp hL_minus).2]
    exact hhi_tendsto.eventually (Iio_mem_nhds hlt)
  obtain ⟨N₀, hN₀⟩ := (hev_lo.and hev_hi).exists_forall_of_atTop
  refine ⟨max N₀ (max N₁ N₂), fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn_ge1 : 1 ≤ n := le_trans hN₁ hn1
  obtain ⟨hlo_n, hhi_n⟩ := hN₀ n hn0
  let d := δ / (n : ℝ)
  have hd0 : 0 ≤ d := by positivity
  have hsplit :
      ∫ u in (0 : ℝ)..Real.pi, ∫ v in (0 : ℝ)..Real.pi, (Φ n u v) ^ n =
        (∫ u in (0 : ℝ)..d, ∫ v in (0 : ℝ)..d, (Φ n u v) ^ n) +
        ((∫ u in (0 : ℝ)..d, ∫ v in d..Real.pi, (Φ n u v) ^ n) +
         (∫ u in d..Real.pi, ∫ v in (0 : ℝ)..Real.pi, (Φ n u v) ^ n)) := by
    have houter := (intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := (0 : ℝ)) (b := d) (c := Real.pi)
      (f := fun u => ∫ v in (0 : ℝ)..Real.pi, (Φ n u v) ^ n)
      ((continuous_int_Φ_pow n 0 Real.pi).intervalIntegrable _ _)
      ((continuous_int_Φ_pow n 0 Real.pi).intervalIntegrable _ _)).symm
    have hinner : ∀ u : ℝ,
        ∫ v in (0 : ℝ)..Real.pi, (Φ n u v) ^ n =
          (∫ v in (0 : ℝ)..d, (Φ n u v) ^ n) +
          (∫ v in d..Real.pi, (Φ n u v) ^ n) := by
      intro u
      exact (intervalIntegral.integral_add_adjacent_intervals
        (((continuous_Φ n).comp (continuous_const.prodMk continuous_id)).pow _ |>.intervalIntegrable _ _)
        (((continuous_Φ n).comp (continuous_const.prodMk continuous_id)).pow _ |>.intervalIntegrable _ _)).symm
    rw [houter]
    simp_rw [hinner]
    rw [intervalIntegral.integral_add]
    · ring
    · exact (continuous_int_Φ_pow n 0 d).intervalIntegrable _ _
    · exact (continuous_int_Φ_pow n d Real.pi).intervalIntegrable _ _
  have hcore_lo :
      ∫ u in (0 : ℝ)..d, ∫ v in (0 : ℝ)..d,
        Real.exp (-((n : ℝ) ^ 3) * (1 / 3 + ε) * (u ^ 2 + v ^ 2)) ≤
      ∫ u in (0 : ℝ)..d, ∫ v in (0 : ℝ)..d, (Φ n u v) ^ n := by
    apply intervalIntegral.integral_mono_on hd0
    · apply Continuous.intervalIntegrable
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      fun_prop
    · exact (continuous_int_Φ_pow n 0 d).intervalIntegrable _ _
    · intro u hu
      apply intervalIntegral.integral_mono_on hd0
      · apply Continuous.intervalIntegrable; fun_prop
      · exact (((continuous_Φ n).comp (continuous_const.prodMk continuous_id)).pow _).intervalIntegrable _ _
      · intro v hv
        have hle := (hΦ_bounds n hn1 u hu v hv).1
        have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hle n
        rw [← Real.exp_nat_mul] at hpow
        convert hpow using 1
        congr 1; ring
  have hcore_hi :
      ∫ u in (0 : ℝ)..d, ∫ v in (0 : ℝ)..d, (Φ n u v) ^ n ≤
      ∫ u in (0 : ℝ)..d, ∫ v in (0 : ℝ)..d,
        Real.exp (-((n : ℝ) ^ 3) * (1 / 3 - ε) * (u ^ 2 + v ^ 2)) := by
    apply intervalIntegral.integral_mono_on hd0
    · exact (continuous_int_Φ_pow n 0 d).intervalIntegrable _ _
    · apply Continuous.intervalIntegrable
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      fun_prop
    · intro u hu
      apply intervalIntegral.integral_mono_on hd0
      · exact (((continuous_Φ n).comp (continuous_const.prodMk continuous_id)).pow _).intervalIntegrable _ _
      · apply Continuous.intervalIntegrable; fun_prop
      · intro v hv
        have hbounds := hΦ_bounds n hn1 u hu v hv
        have hΦ_nn : 0 ≤ Φ n u v := le_trans (Real.exp_pos _).le hbounds.1
        have hpow := pow_le_pow_left₀ hΦ_nn hbounds.2 n
        rw [← Real.exp_nat_mul] at hpow
        convert hpow using 1
        congr 1; ring
  have htail_abs := htail n hn2
  have htail_lo : -(Real.pi ^ 2 * r ^ n) ≤
      (∫ u in (0 : ℝ)..d, ∫ v in d..Real.pi, (Φ n u v) ^ n) +
      (∫ u in d..Real.pi, ∫ v in (0 : ℝ)..Real.pi, (Φ n u v) ^ n) :=
    (abs_le.mp htail_abs).1
  have htail_hi :
      (∫ u in (0 : ℝ)..d, ∫ v in d..Real.pi, (Φ n u v) ^ n) +
      (∫ u in d..Real.pi, ∫ v in (0 : ℝ)..Real.pi, (Φ n u v) ^ n) ≤
        Real.pi ^ 2 * r ^ n :=
    (abs_le.mp htail_abs).2
  have hcoeff_nn : 0 ≤ (1 / Real.pi ^ 2) * (n : ℝ) ^ 3 := by positivity
  rw [a_div_pow_eq_quad_integral hn_ge1, hsplit, Real.dist_eq, abs_lt]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left (add_le_add hcore_lo htail_lo) hcoeff_nn
    dsimp only [d] at h1
    linarith
  · have h2 := mul_le_mul_of_nonneg_left (add_le_add hcore_hi htail_hi) hcoeff_nn
    dsimp only [d] at h2
    linarith

private lemma rhs_eq_scaled {n : ℕ} (hn : 1 ≤ n) :
    3 * (2 : ℝ) ^ (3 * (n : ℝ) - 2) * (n : ℝ) ^ ((n : ℝ) - 3) / Real.pi =
      (3 / (4 * Real.pi)) * ((8 * (n : ℝ)) ^ n / (n : ℝ) ^ 3) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h2pow : (2 : ℝ) ^ (3 * (n : ℝ) - 2) = (8 : ℝ) ^ n / 4 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    have h1 : (2 : ℝ) ^ (3 * (n : ℝ)) = (8 : ℝ) ^ n := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num, Real.rpow_natCast]
    have h2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [h1, h2]
  have hnpow : (n : ℝ) ^ ((n : ℝ) - 3) = (n : ℝ) ^ n / (n : ℝ) ^ 3 := by
    rw [Real.rpow_sub hn_pos, Real.rpow_natCast, show (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ 3 by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
  rw [h2pow, hnpow, mul_pow]
  field_simp [hn_pos.ne', Real.pi_ne_zero]

end OEIS_A329076_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a329076.main := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim : Tendsto
        (fun n : ℕ => ((n : ℝ) ^ 3 * ((OMA.S_oeis_a329076.a n : ℝ) / (8 * (n : ℝ)) ^ n)) *
          (4 * Real.pi / 3))
        atTop (𝓝 1) := by
      have h := OEIS_A329076_Proof.tendsto_scaled_a.mul_const (4 * Real.pi / 3)
      convert h using 2
      field_simp [Real.pi_ne_zero]
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have h8n_ne : (8 * (n : ℝ)) ^ n ≠ 0 := by positivity
    simp only [Pi.div_apply]
    rw [OEIS_A329076_Proof.rhs_eq_scaled hn]
    field_simp [hn_pos.ne', h8n_ne, Real.pi_ne_zero]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [OEIS_A329076_Proof.rhs_eq_scaled hn]
    positivity
