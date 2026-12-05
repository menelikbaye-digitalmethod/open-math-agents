import OMAStatements.S_mo_103885
import Mathlib

namespace MO103885

private lemma sum_inv_sqrt_le_prod (X : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n.primeFactors ⊆ Q), (1 / Real.sqrt (n : ℝ)) ≤
      ∏ p ∈ Q, (1 - 1 / Real.sqrt (p : ℝ))⁻¹ := by
  induction Q using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 X).filter (fun n => n.primeFactors ⊆ ∅) ⊆ {1} := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.subset_empty] at hn
      rcases Nat.primeFactors_eq_empty.mp hn.2 with rfl | rfl
      · omega
      · simp
    calc
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n.primeFactors ⊆ ∅), (1 / Real.sqrt (n : ℝ))
          ≤ ∑ n ∈ ({1} : Finset ℕ), (1 / Real.sqrt (n : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | @insert p Q hpQ ih =>
    have hp : p.Prime := hQ p (Finset.mem_insert_self p Q)
    have hQ' : ∀ q ∈ Q, q.Prime := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpQ]
    set S_ins := (Finset.Icc 1 X).filter (fun n => n.primeFactors ⊆ insert p Q)
    set S_Q := (Finset.Icc 1 X).filter (fun n => n.primeFactors ⊆ Q)
    let φ : ℕ → ℕ × ℕ := fun n => (n.factorization p, n / p ^ (n.factorization p))
    have hφ_mul : ∀ n, p ^ (φ n).1 * (φ n).2 = n := fun n =>
      Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
    have hφ_inj : Set.InjOn φ S_ins := by
      intro n₁ _ n₂ _ h
      have h1 := hφ_mul n₁
      have h2 := hφ_mul n₂
      rw [← h1, ← h2, h]
    have hφ_maps : S_ins.image φ ⊆ Finset.range (X + 1) ×ˢ S_Q := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
      simp only [S_ins, Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨hn1, hnX⟩, hnpf⟩
      have hn0 : n ≠ 0 := by omega
      simp only [Finset.mem_product, Finset.mem_range, S_Q, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
      · have hle1 : (φ n).1 < 2 ^ (φ n).1 := Nat.lt_two_pow_self
        have hle2 : 2 ^ (φ n).1 ≤ p ^ (φ n).1 := Nat.pow_le_pow_left hp.two_le _
        have hle3 : p ^ (φ n).1 ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
        omega
      · have hm0 : (φ n).2 ≠ 0 := by
          intro h0
          have := hφ_mul n
          rw [h0, mul_zero] at this
          exact hn0 this.symm
        omega
      · exact (Nat.div_le_self n _).trans hnX
      · intro q hq
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hq_dvd_m : q ∣ (φ n).2 := Nat.dvd_of_mem_primeFactors hq
        have hm_dvd_n : (φ n).2 ∣ n := ⟨p ^ (φ n).1, by rw [mul_comm, hφ_mul n]⟩
        have hq_mem_n : q ∈ n.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_m.trans hm_dvd_n, hn0⟩
        rcases Finset.mem_insert.mp (hnpf hq_mem_n) with hqp | hqQ
        · exfalso
          rw [hqp] at hq_dvd_m
          have hdvd : p ^ ((φ n).1 + 1) ∣ n := by
            have hmul : p ^ (φ n).1 * p ∣ p ^ (φ n).1 * (φ n).2 :=
              mul_dvd_mul_left (p ^ (φ n).1) hq_dvd_m
            rwa [← pow_succ, hφ_mul n] at hmul
          have hle : (φ n).1 + 1 ≤ n.factorization p :=
            (hp.pow_dvd_iff_le_factorization hn0).mp hdvd
          change n.factorization p + 1 ≤ n.factorization p at hle
          omega
        · exact hqQ
    have hsqrt_pow : ∀ e : ℕ, Real.sqrt ((p : ℝ) ^ e) = Real.sqrt (p : ℝ) ^ e := by
      intro e
      induction e with
      | zero => simp
      | succ e ihe => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ihe]
    have hval : ∀ n ∈ S_ins,
        1 / Real.sqrt (n : ℝ) =
          (1 / Real.sqrt (p : ℝ)) ^ (φ n).1 * (1 / Real.sqrt ((φ n).2 : ℝ)) := by
      intro n _
      have hmul : (n : ℝ) = (p : ℝ) ^ (φ n).1 * ((φ n).2 : ℝ) := by
        exact_mod_cast (hφ_mul n).symm
      rw [hmul, Real.sqrt_mul (by positivity), hsqrt_pow, one_div_pow,
        one_div_mul_one_div]
    have hsum_step :
        ∑ n ∈ S_ins, (1 / Real.sqrt (n : ℝ)) ≤
          (∑ e ∈ Finset.range (X + 1), (1 / Real.sqrt (p : ℝ)) ^ e) *
            (∑ m ∈ S_Q, (1 / Real.sqrt (m : ℝ))) := by
      calc
        ∑ n ∈ S_ins, (1 / Real.sqrt (n : ℝ))
            = ∑ n ∈ S_ins, ((1 / Real.sqrt (p : ℝ)) ^ (φ n).1 * (1 / Real.sqrt ((φ n).2 : ℝ))) :=
          Finset.sum_congr rfl hval
        _ = ∑ x ∈ S_ins.image φ, ((1 / Real.sqrt (p : ℝ)) ^ x.1 * (1 / Real.sqrt (x.2 : ℝ))) :=
          (Finset.sum_image
            (f := fun x : ℕ × ℕ => (1 / Real.sqrt (p : ℝ)) ^ x.1 * (1 / Real.sqrt (x.2 : ℝ)))
            hφ_inj).symm
        _ ≤ ∑ x ∈ Finset.range (X + 1) ×ˢ S_Q,
              ((1 / Real.sqrt (p : ℝ)) ^ x.1 * (1 / Real.sqrt (x.2 : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hφ_maps (fun _ _ _ => by positivity)
        _ = (∑ e ∈ Finset.range (X + 1), (1 / Real.sqrt (p : ℝ)) ^ e) *
              (∑ m ∈ S_Q, (1 / Real.sqrt (m : ℝ))) := by
          rw [Finset.sum_product, Finset.sum_mul]
          congr 1
          ext e
          rw [Finset.mul_sum]
    have hgeom :
        ∑ e ∈ Finset.range (X + 1), (1 / Real.sqrt (p : ℝ)) ^ e ≤
          (1 - 1 / Real.sqrt (p : ℝ))⁻¹ := by
      set r : ℝ := 1 / Real.sqrt (p : ℝ)
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hsqrt_gt1 : (1 : ℝ) < Real.sqrt (p : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      have hr0 : 0 ≤ r := by positivity
      have hr1 : r < 1 := by
        rw [div_lt_one (by linarith)]
        exact hsqrt_gt1
      rw [geom_sum_eq (ne_of_lt hr1)]
      have h1r : 0 < 1 - r := by linarith
      have hrpow : 0 ≤ r ^ (X + 1) := pow_nonneg hr0 _
      rw [← neg_div_neg_eq, neg_sub, neg_sub, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1r)
    exact hsum_step.trans (mul_le_mul hgeom (ih hQ')
      (Finset.sum_nonneg (fun _ _ => by positivity))
      (inv_nonneg.mpr (by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hsqrt_gt1 : (1 : ℝ) < Real.sqrt (p : ℝ) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
        have : 1 / Real.sqrt (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hsqrt_gt1
        linarith)))

private lemma sum_inv_sqrt_Icc_le (B : ℕ) :
    ∑ m ∈ Finset.Icc 1 B, (1 / Real.sqrt (m : ℝ)) ≤ 2 * Real.sqrt (B : ℝ) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ B + 1)]
    have hstep : 1 / Real.sqrt ((B + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((B + 1 : ℕ) : ℝ) - Real.sqrt (B : ℝ)) := by
      have hs1_pos : 0 < Real.sqrt ((B + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hs_le : Real.sqrt (B : ℝ) ≤ Real.sqrt ((B + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ B)
      have hdiff : (Real.sqrt ((B + 1 : ℕ) : ℝ) + Real.sqrt (B : ℝ)) *
          (Real.sqrt ((B + 1 : ℕ) : ℝ) - Real.sqrt (B : ℝ)) = 1 := by
        have h1 : Real.sqrt ((B + 1 : ℕ) : ℝ) ^ 2 = ((B + 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (B : ℝ) ^ 2 = (B : ℝ) := Real.sq_sqrt (by positivity)
        push_cast at h1 ⊢
        nlinarith
      rw [div_le_iff₀ hs1_pos]
      nlinarith
    linarith

private lemma prod_inv_one_sub_inv_sqrt_le (B : ℕ) :
    ∏ p ∈ (Finset.range (B + 1)).filter Nat.Prime, (1 - 1 / Real.sqrt (p : ℝ))⁻¹ ≤
      12 * Real.exp (4 * Real.sqrt (B : ℝ)) := by
  set P := (Finset.range (B + 1)).filter Nat.Prime
  set f : ℕ → ℝ := fun p => (1 - 1 / Real.sqrt (p : ℝ))⁻¹
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ≤ 3)]
  have hf_ge1 : ∀ p ∈ ({2, 3} : Finset ℕ), 1 ≤ f p := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      rcases Finset.mem_insert.mp hp with rfl | h3
      · norm_num
      · rcases Finset.mem_singleton.mp h3 with rfl; norm_num
    have hsqrt : (1 : ℝ) < Real.sqrt (p : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hdiv : 1 / Real.sqrt (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hsqrt
    have hsub_pos : 0 < 1 - 1 / Real.sqrt (p : ℝ) := by linarith
    have hsub_le : 1 - 1 / Real.sqrt (p : ℝ) ≤ 1 := by
      have : 0 ≤ 1 / Real.sqrt (p : ℝ) := by positivity
      linarith
    exact one_le_inv₀ hsub_pos |>.mpr hsub_le
  have hsmall_sub : P.filter (fun p => p ≤ 3) ⊆ {2, 3} := by
    intro p hp
    simp only [P, Finset.mem_filter] at hp
    have hp2 : 2 ≤ p := hp.1.2.two_le
    have hp3 : p ≤ 3 := hp.2
    have : p = 2 ∨ p = 3 := by omega
    rcases this with rfl | rfl <;> simp
  have hsmall : ∏ p ∈ P.filter (fun p => p ≤ 3), f p ≤ 12 := by
    have h1 : ∏ p ∈ P.filter (fun p => p ≤ 3), f p ≤ ∏ p ∈ ({2, 3} : Finset ℕ), f p := by
      rw [← Finset.prod_sdiff hsmall_sub]
      have hge1 : 1 ≤ ∏ p ∈ ({2, 3} : Finset ℕ) \ P.filter (fun p => p ≤ 3), f p :=
        Finset.one_le_prod (fun p hp => hf_ge1 p (Finset.mem_sdiff.mp hp).1)
      have hnonneg : 0 ≤ ∏ p ∈ P.filter (fun p => p ≤ 3), f p :=
        Finset.prod_nonneg (fun p hp => le_trans (by norm_num) (hf_ge1 p (hsmall_sub hp)))
      nlinarith
    have h2 : f 2 ≤ 4 := by
      dsimp only [f]
      have hsq2 : (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have h4 : (4 : ℝ) ≤ 3 * Real.sqrt 2 := by nlinarith
      have hdiv : 1 / Real.sqrt 2 ≤ 3 / 4 := by
        rw [div_le_div_iff₀ hpos2 (by norm_num)]
        linarith
      have hinv : (4 : ℝ)⁻¹ ≤ 1 - 1 / Real.sqrt 2 := by linarith
      calc
        (1 - 1 / Real.sqrt 2)⁻¹ ≤ ((4 : ℝ)⁻¹)⁻¹ :=
          inv_anti₀ (by norm_num) hinv
        _ = 4 := by norm_num
    have h3 : f 3 ≤ 3 := by
      dsimp only [f]
      have hsq3 : (3 : ℝ) = Real.sqrt 3 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have h3' : (3 : ℝ) ≤ 2 * Real.sqrt 3 := by nlinarith
      have hdiv : 1 / Real.sqrt 3 ≤ 2 / 3 := by
        rw [div_le_div_iff₀ hpos3 (by norm_num)]
        linarith
      have hinv : (3 : ℝ)⁻¹ ≤ 1 - 1 / Real.sqrt 3 := by linarith
      calc
        (1 - 1 / Real.sqrt 3)⁻¹ ≤ ((3 : ℝ)⁻¹)⁻¹ :=
          inv_anti₀ (by norm_num) hinv
        _ = 3 := by norm_num
    have hf2_nonneg : 0 ≤ f 2 := le_trans (by norm_num) (hf_ge1 2 (by simp))
    have hf3_nonneg : 0 ≤ f 3 := le_trans (by norm_num) (hf_ge1 3 (by simp))
    calc
      ∏ p ∈ P.filter (fun p => p ≤ 3), f p ≤ ∏ p ∈ ({2, 3} : Finset ℕ), f p := h1
      _ = f 2 * f 3 := by simp
      _ ≤ 4 * 3 := mul_le_mul h2 h3 hf3_nonneg (by norm_num)
      _ = 12 := by norm_num
  have hlarge : ∏ p ∈ P.filter (fun p => ¬ p ≤ 3), f p ≤ Real.exp (4 * Real.sqrt (B : ℝ)) := by
    have hterm : ∀ p ∈ P.filter (fun p => ¬ p ≤ 3), f p ≤ Real.exp (2 / Real.sqrt (p : ℝ)) := by
      intro p hp
      simp only [P, Finset.mem_filter] at hp
      have hp4 : (4 : ℝ) ≤ (p : ℝ) := by
        have : 4 ≤ p := by omega
        exact_mod_cast this
      have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        have : Real.sqrt 4 = 2 := by norm_num
        rw [← this]
        exact Real.sqrt_le_sqrt hp4
      set x : ℝ := 1 / Real.sqrt (p : ℝ)
      have hx0 : 0 ≤ x := by positivity
      have hx_half : x ≤ 1 / 2 := by
        dsimp only [x]
        exact one_div_le_one_div_of_le (by norm_num) hsqrt2
      have h1x_pos : 0 < 1 - x := by linarith
      have hinv_le : (1 - x)⁻¹ ≤ 1 + 2 * x := by
        rw [inv_le_iff_one_le_mul₀ h1x_pos]
        nlinarith
      have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by
        have := Real.add_one_le_exp (2 * x)
        linarith
      have h2x : 2 * x = 2 / Real.sqrt (p : ℝ) := by
        dsimp only [x]
        ring
      dsimp only [f]
      rw [← h2x]
      exact hinv_le.trans hexp
    have hnonneg : ∀ p ∈ P.filter (fun p => ¬ p ≤ 3), 0 ≤ f p := by
      intro p hp
      simp only [P, Finset.mem_filter] at hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.2.two_le
      have hsqrt : (1 : ℝ) < Real.sqrt (p : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      have hdiv : 1 / Real.sqrt (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hsqrt
      exact inv_nonneg.mpr (by linarith)
    have hsub_Icc : P.filter (fun p => ¬ p ≤ 3) ⊆ Finset.Icc 1 B := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_range] at hp
      simp only [Finset.mem_Icc]
      omega
    calc
      ∏ p ∈ P.filter (fun p => ¬ p ≤ 3), f p
          ≤ ∏ p ∈ P.filter (fun p => ¬ p ≤ 3), Real.exp (2 / Real.sqrt (p : ℝ)) :=
        Finset.prod_le_prod hnonneg hterm
      _ = Real.exp (∑ p ∈ P.filter (fun p => ¬ p ≤ 3), (2 / Real.sqrt (p : ℝ))) :=
        (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑ m ∈ Finset.Icc 1 B, (2 / Real.sqrt (m : ℝ))) :=
        Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc (fun _ _ _ => by positivity))
      _ ≤ Real.exp (4 * Real.sqrt (B : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hsum_eq :
            ∑ m ∈ Finset.Icc 1 B, (2 / Real.sqrt (m : ℝ)) =
              2 * ∑ m ∈ Finset.Icc 1 B, (1 / Real.sqrt (m : ℝ)) := by
          rw [Finset.mul_sum]
          congr 1
          ext m
          ring
        rw [hsum_eq]
        linarith [sum_inv_sqrt_Icc_le B]
  have hlarge_nonneg : 0 ≤ ∏ p ∈ P.filter (fun p => ¬ p ≤ 3), f p := by
    apply Finset.prod_nonneg
    intro p hp
    simp only [P, Finset.mem_filter] at hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.2.two_le
    have hsqrt : (1 : ℝ) < Real.sqrt (p : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hdiv : 1 / Real.sqrt (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hsqrt
    exact inv_nonneg.mpr (by linarith)
  exact mul_le_mul hsmall hlarge hlarge_nonneg (by norm_num)

private lemma smooth_card_bound (B X : ℕ) :
    (((Finset.Icc 1 X).filter (· ∈ Nat.smoothNumbers (B + 1))).card : ℝ) ≤
      Real.sqrt (X : ℝ) * 12 * Real.exp (4 * Real.sqrt (B : ℝ)) := by
  set S := (Finset.Icc 1 X).filter (· ∈ Nat.smoothNumbers (B + 1))
  set P := (Finset.range (B + 1)).filter Nat.Prime
  have hS_sub : S ⊆ (Finset.Icc 1 X).filter (fun n => n.primeFactors ⊆ P) := by
    intro n hn
    simp only [S, Finset.mem_filter] at hn
    simp only [Finset.mem_filter]
    refine ⟨hn.1, ?_⟩
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_range]
    have hsm := Nat.mem_smoothNumbers.mp hn.2
    have hp_list : p ∈ n.primeFactorsList :=
      (Nat.mem_primeFactorsList hsm.1).mpr
        ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
    exact ⟨hsm.2 p hp_list, Nat.prime_of_mem_primeFactors hp⟩
  have hcard_le : (S.card : ℝ) ≤ Real.sqrt (X : ℝ) * ∑ n ∈ S, (1 / Real.sqrt (n : ℝ)) := by
    rw [Finset.mul_sum]
    have : (S.card : ℝ) = ∑ _n ∈ S, (1 : ℝ) := by simp
    rw [this]
    apply Finset.sum_le_sum
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    have hn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn.1.1)
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (X : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hn.1.2)
    rw [mul_one_div, le_div_iff₀ hn_pos, one_mul]
    exact hsqrt_le
  have hsum_le : ∑ n ∈ S, (1 / Real.sqrt (n : ℝ)) ≤ 12 * Real.exp (4 * Real.sqrt (B : ℝ)) := by
    calc
      ∑ n ∈ S, (1 / Real.sqrt (n : ℝ))
          ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n.primeFactors ⊆ P), (1 / Real.sqrt (n : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
      _ ≤ ∏ p ∈ P, (1 - 1 / Real.sqrt (p : ℝ))⁻¹ :=
        sum_inv_sqrt_le_prod X P (fun p hp => (Finset.mem_filter.mp hp).2)
      _ ≤ 12 * Real.exp (4 * Real.sqrt (B : ℝ)) := prod_inv_one_sub_inv_sqrt_le B
  calc
    (S.card : ℝ) ≤ Real.sqrt (X : ℝ) * ∑ n ∈ S, (1 / Real.sqrt (n : ℝ)) := hcard_le
    _ ≤ Real.sqrt (X : ℝ) * (12 * Real.exp (4 * Real.sqrt (B : ℝ))) :=
      mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg _)
    _ = Real.sqrt (X : ℝ) * 12 * Real.exp (4 * Real.sqrt (B : ℝ)) := by ring

end MO103885

theorem OMA.solution : type_of% @OMA.S_mo_103885.main := by
  intro h
  obtain ⟨K, hK⟩ := h 1 2 (by norm_num) (by norm_num)
  set k : ℕ := max K 16
  have hkK : K ≤ k := le_max_left K 16
  have hk16 : 16 ≤ k := le_max_right K 16
  have hk_pos : 0 < k := by omega
  set B : ℕ := 2 ^ k
  have hB_ge : 65536 ≤ B := by
    calc
      65536 = 2 ^ 16 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk16
  have hB_ge_real : (65536 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge
  have hsqrtB_ge : (256 : ℝ) ≤ Real.sqrt (B : ℝ) := by
    have : Real.sqrt 65536 = 256 := by
      rw [show (65536 : ℝ) = 256 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← this]
    exact Real.sqrt_le_sqrt hB_ge_real
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set m : ℕ := Nat.ceil ((B : ℝ) / Real.log 2)
  set A : ℕ := 2 ^ m
  have hA_pos : 0 < A := by positivity
  have hexp_m : Real.exp ((m : ℝ) * Real.log 2) = (A : ℝ) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_cast
  have hm_lo : (B : ℝ) ≤ (m : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2).mp (Nat.le_ceil _)
  have hm_hi : (m : ℝ) * Real.log 2 < (B : ℝ) + Real.log 2 := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ (B : ℝ) / Real.log 2 by positivity)
    have hmul := (mul_lt_mul_iff_left₀ hlog2).mpr hceil
    have hsimp : ((B : ℝ) / Real.log 2 + 1) * Real.log 2 = (B : ℝ) + Real.log 2 := by
      field_simp
    linarith
  have hA_lo : 1 * Real.exp (B : ℝ) ≤ (A : ℝ) := by
    rw [one_mul, ← hexp_m]
    exact Real.exp_le_exp.mpr hm_lo
  have hA_hi : (A : ℝ) ≤ 2 * Real.exp (B : ℝ) := by
    rw [← hexp_m]
    calc
      Real.exp ((m : ℝ) * Real.log 2) ≤ Real.exp ((B : ℝ) + Real.log 2) :=
        Real.exp_le_exp.mpr (le_of_lt hm_hi)
      _ = Real.exp (B : ℝ) * Real.exp (Real.log 2) := Real.exp_add _ _
      _ = 2 * Real.exp (B : ℝ) := by rw [Real.exp_log (by norm_num)]; ring
  have hA_smooth : A ∈ Nat.smoothNumbers (B + 1) := by
    rw [Nat.mem_smoothNumbers]
    refine ⟨by omega, ?_⟩
    intro p hp
    have ⟨hp_prime, hp_dvd⟩ := (Nat.mem_primeFactorsList (by omega : A ≠ 0)).mp hp
    have hp_dvd2 : p ∣ 2 := hp_prime.dvd_of_dvd_pow hp_dvd
    have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp_dvd2
    omega
  set X : ℕ := B * A + A
  set S := (Finset.Icc 1 X).filter (· ∈ Nat.smoothNumbers (B + 1))
  let Bad : ℕ → Finset ℕ := fun s =>
    (Finset.Ioo 0 A).filter (fun y₀ => y₀ + A * s + 1 ∈ Nat.smoothNumbers (B + 1))
  have hBad_card : ∀ s ∈ Finset.range B, (Bad s).card ≤ S.card := by
    intro s hs
    have hs_lt : s < B := Finset.mem_range.mp hs
    refine Finset.card_le_card_of_injOn (fun y₀ => y₀ + A * s + 1) ?_ ?_
    · intro y₀ hy₀
      simp only [Finset.mem_coe, Bad, Finset.mem_filter, Finset.mem_Ioo] at hy₀
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, ?_⟩, hy₀.2⟩
      have hAs : A * s ≤ B * A := by
        rw [mul_comm B A]
        exact Nat.mul_le_mul_left A (le_of_lt hs_lt)
      omega
    · intro y₁ _ y₂ _ heq
      dsimp only at heq
      omega
  have hunion_le : ((Finset.range B).biUnion Bad).card ≤ B * S.card := by
    calc
      ((Finset.range B).biUnion Bad).card ≤ ∑ s ∈ Finset.range B, (Bad s).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ Finset.range B, S.card := Finset.sum_le_sum hBad_card
      _ = B * S.card := by simp
  have hX_le : (X : ℝ) ≤ 4 * (B : ℝ) * Real.exp (B : ℝ) := by
    have hX_cast : (X : ℝ) = ((B : ℝ) + 1) * (A : ℝ) := by
      dsimp only [X]
      push_cast
      ring
    rw [hX_cast]
    have hB1 : (B : ℝ) + 1 ≤ 2 * (B : ℝ) := by linarith
    calc
      ((B : ℝ) + 1) * (A : ℝ) ≤ (2 * (B : ℝ)) * (2 * Real.exp (B : ℝ)) :=
        mul_le_mul hB1 hA_hi (by positivity) (by positivity)
      _ = 4 * (B : ℝ) * Real.exp (B : ℝ) := by ring
  have hsqrtX_le : Real.sqrt (X : ℝ) ≤ 2 * Real.sqrt (B : ℝ) * Real.exp ((B : ℝ) / 2) := by
    calc
      Real.sqrt (X : ℝ) ≤ Real.sqrt (4 * (B : ℝ) * Real.exp (B : ℝ)) :=
        Real.sqrt_le_sqrt hX_le
      _ = Real.sqrt 4 * Real.sqrt (B : ℝ) * Real.sqrt (Real.exp (B : ℝ)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
      _ = 2 * Real.sqrt (B : ℝ) * Real.exp ((B : ℝ) / 2) := by
        have h4 : Real.sqrt 4 = 2 := by norm_num
        have hexp : Real.sqrt (Real.exp (B : ℝ)) = Real.exp ((B : ℝ) / 2) := by
          rw [show Real.exp (B : ℝ) = Real.exp ((B : ℝ) / 2) ^ 2 by
            rw [sq, ← Real.exp_add]; congr 1; ring]
          exact Real.sqrt_sq (le_of_lt (Real.exp_pos _))
        rw [h4, hexp]
  have hBS_lt : (B : ℝ) * (S.card : ℝ) < (A : ℝ) - 1 := by
    have h1 : (B : ℝ) * (S.card : ℝ) ≤
        24 * (B : ℝ) * Real.sqrt (B : ℝ) * Real.exp ((B : ℝ) / 2 + 4 * Real.sqrt (B : ℝ)) := by
      have hS := MO103885.smooth_card_bound B X
      calc
        (B : ℝ) * (S.card : ℝ)
            ≤ (B : ℝ) * (Real.sqrt (X : ℝ) * 12 * Real.exp (4 * Real.sqrt (B : ℝ))) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
        _ ≤ (B : ℝ) * ((2 * Real.sqrt (B : ℝ) * Real.exp ((B : ℝ) / 2)) * 12 *
              Real.exp (4 * Real.sqrt (B : ℝ))) := by
          gcongr
        _ = 24 * (B : ℝ) * Real.sqrt (B : ℝ) *
              (Real.exp ((B : ℝ) / 2) * Real.exp (4 * Real.sqrt (B : ℝ))) := by ring
        _ = 24 * (B : ℝ) * Real.sqrt (B : ℝ) * Real.exp ((B : ℝ) / 2 + 4 * Real.sqrt (B : ℝ)) := by
          rw [← Real.exp_add]
    have h4sqrt : 4 * Real.sqrt (B : ℝ) ≤ (B : ℝ) / 64 := by
      have hsq : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      nlinarith
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (33 * (B : ℝ) / 64) :=
      Real.one_le_exp (by positivity)
    have hexp_mid : Real.exp ((B : ℝ) / 2 + 4 * Real.sqrt (B : ℝ)) ≤
        Real.exp (33 * (B : ℝ) / 64) :=
      Real.exp_le_exp.mpr (by linarith)
    have hpoly_lt : 24 * (B : ℝ) * Real.sqrt (B : ℝ) + 1 < Real.exp ((B : ℝ) / 4) := by
      set u : ℝ := (B : ℝ) / 16
      have hu_lt : u < Real.exp u := by linarith [Real.add_one_le_exp u]
      have hu_pos : 0 ≤ u := by positivity
      have hu4_lt : u ^ 4 < Real.exp ((B : ℝ) / 4) := by
        have hexp4 : Real.exp ((B : ℝ) / 4) = Real.exp u ^ 4 := by
          rw [← Real.exp_nat_mul]
          congr 1
          dsimp only [u]
          ring
        rw [hexp4]
        exact pow_lt_pow_left₀ hu_lt hu_pos (by norm_num)
      have hsqrt_le_B : Real.sqrt (B : ℝ) ≤ (B : ℝ) := by
        have hsq : Real.sqrt (B : ℝ) ^ 2 = (B : ℝ) := Real.sq_sqrt (by positivity)
        nlinarith [Real.sqrt_nonneg (B : ℝ)]
      have hpoly_le : 24 * (B : ℝ) * Real.sqrt (B : ℝ) + 1 ≤ u ^ 4 := by
        have hu_eq : u ^ 4 = ((B : ℝ) ^ 2 / 65536) * (B : ℝ) ^ 2 := by
          dsimp only [u]
          ring
        have hfrac : (65536 : ℝ) ≤ (B : ℝ) ^ 2 / 65536 := by
          rw [le_div_iff₀ (by norm_num)]
          nlinarith
        nlinarith [sq_nonneg (B : ℝ)]
      exact lt_of_le_of_lt hpoly_le hu4_lt
    have htotal : 24 * (B : ℝ) * Real.sqrt (B : ℝ) *
        Real.exp ((B : ℝ) / 2 + 4 * Real.sqrt (B : ℝ)) + 1 < Real.exp (B : ℝ) := by
      calc
        24 * (B : ℝ) * Real.sqrt (B : ℝ) * Real.exp ((B : ℝ) / 2 + 4 * Real.sqrt (B : ℝ)) + 1
            ≤ 24 * (B : ℝ) * Real.sqrt (B : ℝ) * Real.exp (33 * (B : ℝ) / 64) +
                1 * Real.exp (33 * (B : ℝ) / 64) := by
              have hnonneg : 0 ≤ 24 * (B : ℝ) * Real.sqrt (B : ℝ) := by positivity
              nlinarith
        _ = (24 * (B : ℝ) * Real.sqrt (B : ℝ) + 1) * Real.exp (33 * (B : ℝ) / 64) := by ring
        _ < Real.exp ((B : ℝ) / 4) * Real.exp (33 * (B : ℝ) / 64) :=
          mul_lt_mul_of_pos_right hpoly_lt (Real.exp_pos _)
        _ = Real.exp (49 * (B : ℝ) / 64) := by
          rw [← Real.exp_add]
          congr 1
          ring
        _ ≤ Real.exp (B : ℝ) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hcard_lt : ((Finset.range B).biUnion Bad).card < (Finset.Ioo 0 A).card := by
    have hBS_nat : B * S.card < A - 1 := by
      have hcast : ((B * S.card : ℕ) : ℝ) < ((A - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ A), Nat.cast_one]
        exact hBS_lt
      exact_mod_cast hcast
    rw [Nat.card_Ioo]
    omega
  have hexists_y₀ : ∃ y₀ ∈ Finset.Ioo 0 A, y₀ ∉ (Finset.range B).biUnion Bad := by
    by_contra hno
    push Not at hno
    have hsub : Finset.Ioo 0 A ⊆ (Finset.range B).biUnion Bad := hno
    exact not_lt_of_ge (Finset.card_le_card hsub) hcard_lt
  obtain ⟨y₀, hy₀_mem, hy₀_not⟩ := hexists_y₀
  simp only [Finset.mem_Ioo] at hy₀_mem
  have hB_cast : (B : ℝ) = (2 : ℝ) ^ k := by
    dsimp only [B]
    norm_cast
  have hA_lo' : 1 * Real.exp ((2 : ℝ) ^ k) ≤ (A : ℝ) := by rwa [← hB_cast]
  have hA_hi' : (A : ℝ) ≤ 2 * Real.exp ((2 : ℝ) ^ k) := by rwa [← hB_cast]
  obtain ⟨s, hs_lt, hprod_smooth⟩ :=
    hK k hkK hk_pos A hA_pos hA_lo' hA_hi' hA_smooth y₀ hy₀_mem.1 hy₀_mem.2
  have hdvd : y₀ + A * s + 1 ∣ ∏ j ∈ Finset.range k, (y₀ + A * s + (j + 1)) := by
    have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr hk_pos
    exact Finset.dvd_prod_of_mem (fun j => y₀ + A * s + (j + 1)) h0
  have hfactor_smooth : y₀ + A * s + 1 ∈ Nat.smoothNumbers (B + 1) := by
    rw [Nat.mem_smoothNumbers] at hprod_smooth ⊢
    refine ⟨by omega, ?_⟩
    intro p hp
    have ⟨hp_prime, hp_dvd⟩ :=
      (Nat.mem_primeFactorsList (by omega : y₀ + A * s + 1 ≠ 0)).mp hp
    have hp_prod : p ∈ (∏ j ∈ Finset.range k, (y₀ + A * s + (j + 1))).primeFactorsList :=
      (Nat.mem_primeFactorsList hprod_smooth.1).mpr ⟨hp_prime, hp_dvd.trans hdvd⟩
    exact hprod_smooth.2 p hp_prod
  apply hy₀_not
  exact Finset.mem_biUnion.mpr
    ⟨s, Finset.mem_range.mpr hs_lt,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr hy₀_mem, hfactor_smooth⟩⟩
