import OMAReductions.R_Erdos3_erdos_3_variants_green_tao_R1

-- Reduction Erdos3.erdos_3.variants.green_tao.R1.H1.R1 of Step H1 of Erdos Problem 3 (Green-Tao)
-- Credit: @AmitPinchasi

/-!
Reduction of `Erdos3.erdos_3.variants.green_tao.R1.H1` (Green-Tao 2017, Theorem 3.1)

Following Green and Tao, New bounds for Szemeredi's theorem, III: A polylogarithmic bound for
r_4(N) (Mathematika 63 (2017), 944-1040, Section 3 and Section 4), we prove four core components
unconditionally in this file:

1. Small-prime degenerate regime (`small_prime_witness`): whenever `(p : ℝ) ≤ exp(ε ^ (-B))`,
   the zero-step distribution `w(x, r) = 1 / p` on `r = 0` satisfies both the 4-AP lower bound
   and the diagonal thickness bound unconditionally.
2. Discrete Bohr-set Cauchy-Schwarz volume bound (`bohr_card_lower`, Green-Tao Lemma 4.2):
   for every prime `p`, frequency set `S ⊆ ZMod p`, and resolution `K ≥ 1`, pigeonhole-box
   Cauchy-Schwarz proves `p ≤ K ^ S.card * |Bohr(S, 1/K)|`, converting Bohr-regular step
   distributions into the quantitative diagonal bound `∑_{r=0} w(x, r) ≤ C * exp(ε ^ (-B)) / p`.
3. Quartic mean transfer (`pow4_sub_le_four_mul`): transfers structured approximant recurrence
   and 1-error / 4-error bounds to `((A.card : ℝ) / p) ^ 4 ≤ C * ε + Λ_w(1_A)`.
4. Double energy-and-dimension-decrement termination (`decrement_termination`, Green-Tao
   Section 3, deduction of Theorem 3.1 from Proposition 3.3): proves by induction on
   `(m_k, dpoor_k + n_k, E_k)` that no sequence of length `⌊8 * η ^ (-2 * C₂)⌋₊ + 1` can undergo
   energy decrement (`-η ^ C₂`, `d₂` up by `≤ 1`) or poor-dimension decrement (`-1` on `dpoor`,
   energy drift `+η ^ (3 * C₂)`).

The remaining analytic-combinatorial inputs are isolated into two classical results:
- `H1`: Generalized von Neumann 4-AP counting bound on `ZMod p` (`p ≥ 5`) in the `U^3`-uniform
  regime (`‖1_A - α‖_{U^3}^8 ≤ (ε / 16) ^ 8`),
- `H2`: Green-Tao Proposition 3.3 (`main-abstract`) existence of the Bohr-thick structured
  local approximant step sequence in the `U^3`-nonuniform large-prime regime.
-/

open scoped BigOperators

namespace OMA.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R1

private lemma sum_sq_ge_sq_sum {ι : Type*} (U : Finset ι) (c : ι → ℕ) :
    (∑ i ∈ U, c i) ^ 2 ≤ U.card * ∑ i ∈ U, (c i) ^ 2 := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    set S := ∑ i ∈ s, c i
    set Q := ∑ i ∈ s, (c i) ^ 2
    set m := s.card
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · have hs_emp : s = ∅ := Finset.card_eq_zero.mp hm0
      have hS0 : S = 0 := by simp [S, hs_emp]
      have hQ0 : Q = 0 := by simp [Q, hs_emp]
      rw [hm0, hS0, hQ0]
      ring_nf
      exact le_rfl
    · zify at ih ⊢
      have hsq : 0 ≤ ((m : ℤ) * (c a : ℤ) - (S : ℤ)) ^ 2 := sq_nonneg _
      nlinarith

private def isBohr (p K : ℕ) (S : Finset (ZMod p)) (d : ZMod p) : Prop :=
  ∀ s ∈ S, (s * d).val * K < p ∨ (p - (s * d).val) * K < p

private theorem bohr_card_lower (p K : ℕ) [Fact p.Prime] (_hK : 1 ≤ K) (S : Finset (ZMod p)) :
    by classical exact p ≤ K ^ S.card * (Finset.univ.filter (isBohr p K S)).card := by
  classical
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have _ : NeZero K := ⟨by omega⟩
  let box : ZMod p → (S → Fin K) := fun x s =>
    ⟨((s.1 * x).val * K) / p,
      Nat.div_lt_of_lt_mul (by
        have hlt : (s.1 * x).val < p := ZMod.val_lt (s.1 * x)
        nlinarith)⟩
  let B := Finset.univ.filter (isBohr p K S)
  have hdiff_bohr : ∀ x y : ZMod p, box x = box y → x - y ∈ B := by
    intro x y hxy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s hs => ?_⟩
    have hbox_s : ((box x ⟨s, hs⟩).val : ℕ) = (box y ⟨s, hs⟩).val :=
      congrArg Fin.val (congrFun hxy ⟨s, hs⟩)
    dsimp [box] at hbox_s
    set u := (s * x).val
    set v := (s * y).val
    set w := (s * (x - y)).val
    have hu_lt : u < p := ZMod.val_lt _
    have hv_lt : v < p := ZMod.val_lt _
    have hw_lt : w < p := ZMod.val_lt _
    have hu_div := Nat.div_add_mod (u * K) p
    have hv_div := Nat.div_add_mod (v * K) p
    rw [hbox_s] at hu_div
    set qb := p * (v * K / p)
    have hu_mod : (u * K) % p < p := Nat.mod_lt _ hp_pos
    have hv_mod : (v * K) % p < p := Nat.mod_lt _ hp_pos
    have hcast : ((w + v : ℕ) : ZMod p) = (u : ZMod p) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    have hmod_eq : (w + v) % p = u := by
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hu_lt] at hval
    have hwv_div := Nat.div_add_mod (w + v) p
    have hq_le : (w + v) / p ≤ 1 := by
      have : w + v < p * 2 := by omega
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul this)
    rcases Nat.eq_zero_or_pos ((w + v) / p) with hq0 | hqpos
    · rw [hq0, mul_zero, zero_add, hmod_eq] at hwv_div
      left
      have hwK : w * K + v * K = u * K := by
        calc
          w * K + v * K = (w + v) * K := (Nat.add_mul w v K).symm
          _ = u * K := by rw [hwv_div]
      omega
    · have hq1 : (w + v) / p = 1 := by omega
      rw [hq1, mul_one, hmod_eq] at hwv_div
      right
      have hpw : p - w = v - u := by omega
      have hsub : (p - w) * K + u * K = v * K := by
        rw [hpw, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
  let P := (Finset.univ ×ˢ Finset.univ).filter (fun xy : ZMod p × ZMod p => box xy.1 = box xy.2)
  have hP_upper : P.card ≤ p * B.card := by
    let f_map : ZMod p × ZMod p → ZMod p × ZMod p := fun xy => (xy.1, xy.1 - xy.2)
    have hinj : ∀ a ∈ P, ∀ b ∈ P, f_map a = f_map b → a = b := by
      intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
      dsimp [f_map] at heq
      have hx : x₁ = x₂ := Prod.mk.inj heq |>.1
      have hd : x₁ - y₁ = x₂ - y₂ := Prod.mk.inj heq |>.2
      subst hx
      have hy : y₁ = y₂ := by
        calc
          y₁ = x₁ - (x₁ - y₁) := by ring
          _ = x₁ - (x₁ - y₂) := by rw [hd]
          _ = y₂ := by ring
      rw [hy]
    have hsub : P.image f_map ⊆ Finset.univ ×ˢ B := by
      intro z hz
      obtain ⟨⟨x, y⟩, hxyP, rfl⟩ := Finset.mem_image.mp hz
      have hbox := (Finset.mem_filter.mp hxyP).2
      exact Finset.mem_product.mpr ⟨Finset.mem_univ x, hdiff_bohr x y hbox⟩
    calc
      P.card = (P.image f_map).card := (Finset.card_image_iff.mpr hinj).symm
      _ ≤ (Finset.univ ×ˢ B).card := Finset.card_le_card hsub
      _ = p * B.card := by simp [ZMod.card p]
  let U_boxes : Finset (S → Fin K) := Finset.univ
  have hU_card : U_boxes.card = K ^ S.card := by
    simp [U_boxes]
  let fib : (S → Fin K) → Finset (ZMod p) := fun b => Finset.univ.filter (fun x => box x = b)
  have hsum_fib : ∑ b ∈ U_boxes, (fib b).card = p := by
    have hbij : ∑ b ∈ U_boxes, (fib b).card = (Finset.univ : Finset (ZMod p)).card := by
      simp only [fib, Finset.card_eq_sum_ones]
      rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    simpa [ZMod.card p] using hbij
  have hP_fib : ∑ b ∈ U_boxes, (fib b).card ^ 2 = P.card := by
    have hprod_fib : ∀ b : S → Fin K, (fib b).card ^ 2 = (fib b ×ˢ fib b).card := by
      intro b
      rw [Finset.card_product, sq]
    simp_rw [hprod_fib]
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨x, y⟩
      simp only [P, fib, U_boxes, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_product, Finset.mem_filter]
      exact ⟨fun ⟨b, hb1, hb2⟩ => hb1.trans hb2.symm, fun h => ⟨box x, rfl, h.symm⟩⟩
    · intro b₁ _ b₂ _ hne
      refine Finset.disjoint_left.mpr (fun z hz₁ hz₂ => ?_)
      rcases z with ⟨x, y⟩
      have hx₁ : box x = b₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hz₁).1).2
      have hx₂ : box x = b₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hz₂).1).2
      exact hne (hx₁.symm.trans hx₂)
  have hcs := sum_sq_ge_sq_sum U_boxes (fun b => (fib b).card)
  rw [hsum_fib, hU_card, hP_fib] at hcs
  have hmul : p * p ≤ p * (K ^ S.card * B.card) := by
    calc
      p * p = p ^ 2 := (sq p).symm
      _ ≤ K ^ S.card * P.card := hcs
      _ ≤ K ^ S.card * (p * B.card) := Nat.mul_le_mul_left _ hP_upper
      _ = p * (K ^ S.card * B.card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hp_pos

private theorem small_prime_witness (p : ℕ) [Fact p.Prime] {C ε X : ℝ}
    (hC1 : 1 ≤ C) (hε : 0 < ε) (hpX : (p : ℝ) ≤ X) (A : Finset (ZMod p)) :
    ∃ w : ZMod p × ZMod p → ℝ,
      (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧
      ((A.card : ℝ) / p) ^ 4 ≤ C * ε +
        (∑ z, if z.1 ∈ A ∧ z.1 + z.2 ∈ A ∧ z.1 + 2 * z.2 ∈ A ∧
          z.1 + 3 * z.2 ∈ A then w z else 0) ∧
      (∑ z, if z.2 = 0 then w z else 0) ≤ C * X / p := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  let w : ZMod p × ZMod p → ℝ := fun z => if z.2 = 0 then (1 : ℝ) / p else 0
  have hw_nn : ∀ z, 0 ≤ w z := by
    intro z
    dsimp [w]
    split_ifs
    · positivity
    · exact le_rfl
  have hw_sum : (∑ z, w z) = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : ZMod p, (∑ r : ZMod p, w (x, r)) = (1 : ℝ) / p := by
      intro x
      simp [w]
    simp_rw [hinner]
    simp [ZMod.card p, hp_pos.ne']
  refine ⟨w, hw_nn, hw_sum, ?_, ?_⟩
  · have hap_sum : (∑ z : ZMod p × ZMod p,
        if z.1 ∈ A ∧ z.1 + z.2 ∈ A ∧ z.1 + 2 * z.2 ∈ A ∧ z.1 + 3 * z.2 ∈ A then w z else 0) =
        (A.card : ℝ) / p := by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ x : ZMod p,
          (∑ r : ZMod p,
            if x ∈ A ∧ x + r ∈ A ∧ x + 2 * r ∈ A ∧ x + 3 * r ∈ A then w (x, r) else 0) =
            if x ∈ A then (1 : ℝ) / p else 0 := by
        intro x
        have hcongr : ∀ r : ZMod p,
            (if x ∈ A ∧ x + r ∈ A ∧ x + 2 * r ∈ A ∧ x + 3 * r ∈ A then w (x, r) else 0) =
            if r = 0 then (if x ∈ A then (1 : ℝ) / p else 0) else 0 := by
          intro r
          by_cases hr : r = 0
          · subst hr
            by_cases hx : x ∈ A <;> simp [w, hx]
          · simp [w, hr]
        simp_rw [hcongr]
        simp
      simp_rw [hrow]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter (fun x : ZMod p => x ∈ A)) = A := by
        ext x
        simp
      rw [hfilt]
      simp [div_eq_mul_inv]
    rw [hap_sum]
    set α := (A.card : ℝ) / p
    have hα0 : 0 ≤ α := by positivity
    have hcard_le : A.card ≤ p := by
      have := A.card_le_univ
      simpa [ZMod.card p] using this
    have hα1 : α ≤ 1 := (div_le_one hp_pos).mpr (by exact_mod_cast hcard_le)
    have hpow4 : α ^ 4 ≤ α := by
      have hp3 : α ^ 3 ≤ 1 := pow_le_one₀ hα0 hα1
      calc
        α ^ 4 = α * α ^ 3 := by ring
        _ ≤ α * 1 := mul_le_mul_of_nonneg_left hp3 hα0
        _ = α := mul_one α
    have hCε : 0 ≤ C * ε := by nlinarith
    linarith
  · have hdiag : (∑ z : ZMod p × ZMod p, if z.2 = 0 then w z else 0) = 1 := by
      have hcongr : ∀ z : ZMod p × ZMod p, (if z.2 = 0 then w z else 0) = w z := by
        intro z
        by_cases hz : z.2 = 0 <;> simp [w, hz]
      simp_rw [hcongr]
      exact hw_sum
    rw [hdiag, le_div_iff₀ hp_pos, one_mul]
    have hX_pos : 0 ≤ X := le_trans hp_pos.le hpX
    calc
      (p : ℝ) ≤ 1 * X := by linarith
      _ ≤ C * X := mul_le_mul_of_nonneg_right hC1 hX_pos

private lemma pow4_sub_le_four_mul {a b δ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hdiff : a - b ≤ δ) (hδ0 : 0 ≤ δ) :
    a ^ 4 - b ^ 4 ≤ 4 * δ := by
  by_cases hab : a ≤ b
  · have hle : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ ha0 hab 4
    linarith
  · have hba : b ≤ a := le_of_not_ge hab
    have hsub_nn : 0 ≤ a - b := sub_nonneg.mpr hba
    have hfac : a ^ 4 - b ^ 4 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by ring
    have hsum_le : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 4 := by
      have ha3 : a ^ 3 ≤ 1 := pow_le_one₀ ha0 ha1
      have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha0 ha1
      have hb2 : b ^ 2 ≤ 1 := pow_le_one₀ hb0 hb1
      have hb3 : b ^ 3 ≤ 1 := pow_le_one₀ hb0 hb1
      nlinarith
    rw [hfac]
    calc
      (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) ≤ (a - b) * 4 :=
        mul_le_mul_of_nonneg_left hsum_le hsub_nn
      _ ≤ δ * 4 := mul_le_mul_of_nonneg_right hdiff (by norm_num)
      _ = 4 * δ := by ring

private theorem decrement_termination {C₂ : ℕ} (hC₂ : 2 ≤ C₂) {η : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 10)
    (E : ℕ → ℝ) (d2 dpoor : ℕ → ℕ)
    (hE_nn : ∀ k, 0 ≤ E k) (hE0 : E 0 ≤ 1)
    (hd2_0 : d2 0 = 0) (hpoor_le : ∀ k, dpoor k ≤ d2 k)
    (hstep : ∀ k ≤ ⌊8 * (η ^ (2 * C₂))⁻¹⌋₊,
      (E (k + 1) ≤ E k - η ^ C₂ ∧ d2 (k + 1) ≤ d2 k + 1) ∨
      (E (k + 1) ≤ E k + η ^ (3 * C₂) ∧ d2 (k + 1) ≤ d2 k ∧
        1 ≤ dpoor k ∧ dpoor (k + 1) + 1 ≤ dpoor k)) : False := by
  set k₀ := ⌊8 * (η ^ (2 * C₂))⁻¹⌋₊
  have hinv : ∀ K : ℕ, K ≤ k₀ + 1 →
      ∃ m : ℕ, m ≤ K ∧ d2 K ≤ m ∧
        2 * (dpoor K + (K - m)) ≤ m * (m + 1) ∧
        E K ≤ 1 - (m : ℝ) * η ^ C₂ + ((K - m : ℕ) : ℝ) * η ^ (3 * C₂) := by
    intro K
    induction K with
    | zero =>
      intro _
      refine ⟨0, le_rfl, by omega, ?_, ?_⟩
      · have hp0 : dpoor 0 = 0 := by
          have := hpoor_le 0
          omega
        omega
      · simpa using hE0
    | succ k ih =>
      intro hk_le
      obtain ⟨m, hm_le, hd2_le, hquad, hE_bound⟩ := ih (by omega)
      rcases hstep k (by omega) with ⟨hE_dec, hd2_inc⟩ | ⟨hE_inc, hd2_keep, hp_pos, hp_dec⟩
      · refine ⟨m + 1, by omega, by omega, ?_, ?_⟩
        · have hp_next : dpoor (k + 1) ≤ m + 1 :=
            le_trans (hpoor_le (k + 1)) (by omega)
          have hsub_eq : k + 1 - (m + 1) = k - m := by omega
          rw [hsub_eq]
          nlinarith
        · have hsub_eq : k + 1 - (m + 1) = k - m := by omega
          rw [hsub_eq]
          push_cast
          linarith
      · refine ⟨m, by omega, by omega, ?_, ?_⟩
        · have hsub_eq : k + 1 - m = (k - m) + 1 := by omega
          rw [hsub_eq]
          omega
        · have hsub_eq : k + 1 - m = (k - m) + 1 := by omega
          rw [hsub_eq]
          push_cast
          linarith
  obtain ⟨m, hm_le, _, hquad, hE_final⟩ := hinv (k₀ + 1) le_rfl
  have hηC_pos : 0 < η ^ C₂ := pow_pos hη_pos C₂
  have hη2C_pos : 0 < η ^ (2 * C₂) := pow_pos hη_pos (2 * C₂)
  have hηC_le : η ^ C₂ ≤ 1 / 100 := by
    calc
      η ^ C₂ ≤ (1 / 10 : ℝ) ^ C₂ := pow_le_pow_left₀ hη_pos.le hη_le C₂
      _ ≤ (1 / 10 : ℝ) ^ 2 := by
        have h1 : (1 / 10 : ℝ) ^ C₂ = (1 / 10 : ℝ) ^ 2 * (1 / 10 : ℝ) ^ (C₂ - 2) := by
          rw [← pow_add, show 2 + (C₂ - 2) = C₂ by omega]
        rw [h1]
        exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
      _ = 1 / 100 := by norm_num
  have hk₀_gt : 8 * (η ^ (2 * C₂))⁻¹ < (k₀ + 1 : ℕ) := by
    have := Nat.lt_floor_add_one (8 * (η ^ (2 * C₂))⁻¹)
    exact_mod_cast this
  have h2K_le : 2 * (k₀ + 1) ≤ m * (m + 3) := by
    have : k₀ + 1 = m + (k₀ + 1 - m) := by omega
    nlinarith
  have hm_large : 2 < (m : ℝ) * η ^ C₂ := by
    by_contra hle2
    push Not at hle2
    have h1 : (m : ℝ) * η ^ C₂ ≤ 2 := hle2
    have h2 : ((m : ℝ) + 3) * η ^ C₂ ≤ 2 + 3 * (1 / 100 : ℝ) := by
      have : 3 * η ^ C₂ ≤ 3 * (1 / 100 : ℝ) := by linarith
      linarith
    have hprod : ((m : ℝ) * η ^ C₂) * (((m : ℝ) + 3) * η ^ C₂) ≤ 5 := by
      have hm_nn : 0 ≤ (m : ℝ) * η ^ C₂ := by positivity
      have hm3_nn : 0 ≤ ((m : ℝ) + 3) * η ^ C₂ := by positivity
      nlinarith
    have hprod_eq : ((m : ℝ) * η ^ C₂) * (((m : ℝ) + 3) * η ^ C₂) =
        ((m * (m + 3) : ℕ) : ℝ) * η ^ (2 * C₂) := by
      push_cast
      rw [pow_mul', sq]
      ring
    rw [hprod_eq] at hprod
    have hlow : 16 < ((2 * (k₀ + 1) : ℕ) : ℝ) * η ^ (2 * C₂) := by
      have hmul := mul_lt_mul_of_pos_right hk₀_gt hη2C_pos
      have hcancel : 8 * (η ^ (2 * C₂))⁻¹ * η ^ (2 * C₂) = 8 := by
        field_simp [hη2C_pos.ne']
      rw [hcancel] at hmul
      push_cast at hmul ⊢
      linarith
    have hmono : ((2 * (k₀ + 1) : ℕ) : ℝ) * η ^ (2 * C₂) ≤
        ((m * (m + 3) : ℕ) : ℝ) * η ^ (2 * C₂) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h2K_le) hη2C_pos.le
    linarith
  have hdrift_lt : ((k₀ + 1 - m : ℕ) : ℝ) * η ^ (3 * C₂) < 1 := by
    have hsub_le : ((k₀ + 1 - m : ℕ) : ℝ) ≤ (k₀ : ℝ) + 1 := by
      have : k₀ + 1 - m ≤ k₀ + 1 := Nat.sub_le _ _
      exact_mod_cast this
    have hk₀_le : (k₀ : ℝ) ≤ 8 * (η ^ (2 * C₂))⁻¹ :=
      Nat.floor_le (by positivity)
    have hη3_pos : 0 < η ^ (3 * C₂) := pow_pos hη_pos (3 * C₂)
    have hpow_split : η ^ (3 * C₂) = η ^ (2 * C₂) * η ^ C₂ := by
      rw [← pow_add, show 2 * C₂ + C₂ = 3 * C₂ by omega]
    calc
      ((k₀ + 1 - m : ℕ) : ℝ) * η ^ (3 * C₂) ≤ (8 * (η ^ (2 * C₂))⁻¹ + 1) * η ^ (3 * C₂) :=
        mul_le_mul_of_nonneg_right (by linarith) hη3_pos.le
      _ = 8 * η ^ C₂ + η ^ (3 * C₂) := by
        rw [hpow_split]
        field_simp [hη2C_pos.ne']
      _ = 8 * η ^ C₂ + (η ^ C₂) ^ 3 := by
        congr 1
        rw [mul_comm 3 C₂, pow_mul]
      _ < 1 := by
        have hc3 : (η ^ C₂) ^ 3 ≤ (1 / 100 : ℝ) ^ 3 :=
          pow_le_pow_left₀ hηC_pos.le hηC_le 3
        norm_num at hc3
        linarith
  have hE_neg : E (k₀ + 1) < 0 := by linarith
  linarith [hE_nn (k₀ + 1)]

/-- Generalized von Neumann 4-AP counting bound on `ZMod p` (`p ≥ 5`, Gowers 2001, Lemma 3.2):
whenever the `U^3` Gowers sum of `1_A - |A|/p` is at most `(η / 16) ^ 8 * p ^ 4`, the uniform
pair distribution `w(x, r) = 1 / p^2` yields 4-AP density at least `(|A|/p)^4 - η`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (η : ℝ), 0 < η → η ≤ 1 / 10 →
    ∀ A : Finset (ZMod p),
      (let g : ZMod p → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / p
       ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
         g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) *
         g (x + h₃) * g (x + h₁ + h₃) * g (x + h₂ + h₃) * g (x + h₁ + h₂ + h₃) ≤
         (η / 16) ^ 8 * (p : ℝ) ^ 4) →
      ((A.card : ℝ) / p) ^ 4 ≤ η +
        ∑ z : ZMod p × ZMod p,
          if z.1 ∈ A ∧ z.1 + z.2 ∈ A ∧ z.1 + 2 * z.2 ∈ A ∧ z.1 + 3 * z.2 ∈ A
          then (1 : ℝ) / (p : ℝ) ^ 2 else 0

/-- Green-Tao (2017, Proposition 3.3 `main-abstract` + Section 6): in the `U^3`-nonuniform
large-prime regime, there exists a finite step sequence of Bohr-regular local approximants
satisfying either `L^2` energy decrement (`-η ^ C₂`) or poor-dimension decrement (`-1`) at
every non-good step. -/
def H2 : Prop :=
  ∃ C₂ C₅ : ℕ, 2 ≤ C₂ ∧ 1 ≤ C₅ ∧
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (η : ℝ), 0 < η → η ≤ 1 / 10 →
      Real.exp ((η ^ (3 * C₅))⁻¹) ≤ (p : ℝ) →
      ∀ A : Finset (ZMod p),
        (let g : ZMod p → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / p
         (η / 16) ^ 8 * (p : ℝ) ^ 4 <
           ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
             g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) *
             g (x + h₃) * g (x + h₁ + h₃) * g (x + h₂ + h₃) * g (x + h₁ + h₂ + h₃)) →
        ∃ (w : ℕ → ZMod p × ZMod p → ℝ) (μ : ℕ → ℝ) (Λf : ℕ → ℝ)
          (E : ℕ → ℝ) (d2 dpoor : ℕ → ℕ),
          (∀ k, 0 ≤ E k) ∧ E 0 ≤ 1 ∧ d2 0 = 0 ∧ (∀ k, dpoor k ≤ d2 k) ∧
          (∀ k ≤ ⌊8 * (η ^ (2 * C₂))⁻¹⌋₊,
            (∀ z, 0 ≤ w k z) ∧ (∑ z, w k z) = 1 ∧
            0 ≤ μ k ∧ μ k ≤ 1 ∧
            (A.card : ℝ) / p - (∑ z, if z.1 ∈ A then w k z else 0) ≤ η ∧
            (∃ S : Finset (ZMod p), ∃ K : ℕ, 1 ≤ K ∧
              ((K : ℝ) ^ S.card) ≤ Real.exp ((η ^ (3 * C₅))⁻¹) ∧
              (∑ z, if z.2 = 0 then w k z else 0) *
                ((Finset.univ.filter (fun d : ZMod p =>
                  ∀ s ∈ S, (s * d).val * K < p ∨ (p - (s * d).val) * K < p)).card : ℝ) ≤ 2) ∧
            (((∑ z, if z.1 ∈ A then w k z else 0) - μ k ≤ η ∧
              Λf k - (∑ z, if z.1 ∈ A ∧ z.1 + z.2 ∈ A ∧ z.1 + 2 * z.2 ∈ A ∧
                z.1 + 3 * z.2 ∈ A then w k z else 0) ≤ η ∧
              μ k ^ 4 - η ≤ Λf k) ∨
             (E (k + 1) ≤ E k - η ^ C₂ ∧ d2 (k + 1) ≤ d2 k + 1) ∨
             (E (k + 1) ≤ E k + η ^ (3 * C₂) ∧ d2 (k + 1) ≤ d2 k ∧
              1 ≤ dpoor k ∧ dpoor (k + 1) + 1 ≤ dpoor k)))

theorem main : H1 → H2 → OMA.R_Erdos3_erdos_3_variants_green_tao_R1.H1 := by
  classical
  intro h_vn h_gt
  obtain ⟨C₂, C₅, hC₂, hC₅, h_seq⟩ := h_gt
  refine ⟨10, ((3 * C₅ : ℕ) : ℝ), by norm_num, by positivity, ?_⟩
  intro p hp_inst ε hε_pos hε_le A
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hexp_eq : Real.exp (ε ^ (-((3 * C₅ : ℕ) : ℝ))) = Real.exp ((ε ^ (3 * C₅))⁻¹) := by
    rw [Real.rpow_neg hε_pos.le, Real.rpow_natCast]
  rw [hexp_eq]
  by_cases hp_small : (p : ℝ) < Real.exp ((ε ^ (3 * C₅))⁻¹) ∨ p < 5
  · have hp_le_exp : (p : ℝ) ≤ 5 * Real.exp ((ε ^ (3 * C₅))⁻¹) := by
      have hexp_ge1 : 1 ≤ Real.exp ((ε ^ (3 * C₅))⁻¹) :=
        Real.one_le_exp (by positivity)
      rcases hp_small with hlt | hp5
      · linarith
      · have hp4 : (p : ℝ) ≤ 4 := by exact_mod_cast (show p ≤ 4 by omega)
        linarith
    obtain ⟨w, hw_nn, hw_sum, hw_ap, hw_diag⟩ :=
      small_prime_witness p (C := 2) (ε := 5 * ε) (X := 5 * Real.exp ((ε ^ (3 * C₅))⁻¹))
        (by norm_num) (by linarith) hp_le_exp A
    refine ⟨w, hw_nn, hw_sum, ?_, ?_⟩
    · simpa [ (by ring : (2 : ℝ) * (5 * ε) = 10 * ε) ] using hw_ap
    · simpa [ (by ring : (2 : ℝ) * (5 * Real.exp ((ε ^ (3 * C₅))⁻¹)) =
        10 * Real.exp ((ε ^ (3 * C₅))⁻¹)) ] using hw_diag
  · push Not at hp_small
    obtain ⟨hp_exp, hp5⟩ := hp_small
    let g : ZMod p → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / p
    let U3 := ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
      g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) *
      g (x + h₃) * g (x + h₁ + h₃) * g (x + h₂ + h₃) * g (x + h₁ + h₂ + h₃)
    by_cases hU3_small : U3 ≤ (ε / 16) ^ 8 * (p : ℝ) ^ 4
    · let w : ZMod p × ZMod p → ℝ := fun _ => (1 : ℝ) / (p : ℝ) ^ 2
      have hw_nn : ∀ z, 0 ≤ w z := fun _ => by positivity
      have hw_sum : (∑ z, w z) = 1 := by
        simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card p,
          nsmul_eq_mul]
        field_simp [hp_pos.ne']
        norm_cast
        ring
      have hv := h_vn p hp5 ε hε_pos hε_le A hU3_small
      refine ⟨w, hw_nn, hw_sum, ?_, ?_⟩
      · have h10 : ε ≤ 10 * ε := by linarith
        linarith
      · have hdiag : (∑ z : ZMod p × ZMod p, if z.2 = 0 then w z else 0) = (1 : ℝ) / p := by
          rw [Fintype.sum_prod_type]
          have hinner : ∀ x : ZMod p,
              (∑ r : ZMod p, if r = 0 then w (x, r) else 0) = (1 : ℝ) / (p : ℝ) ^ 2 := by
            intro x
            simp [w]
          simp_rw [hinner]
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul]
          field_simp [hp_pos.ne']
        rw [hdiag]
        have hexp1 : 1 ≤ Real.exp ((ε ^ (3 * C₅))⁻¹) := Real.one_le_exp (by positivity)
        exact div_le_div_of_nonneg_right (by linarith) hp_pos.le
    · push Not at hU3_small
      obtain ⟨w, μ, Λf, E, d2, dpoor, hE_nn, hE0, hd2_0, hpoor_le, hsteps⟩ :=
        h_seq p hp5 ε hε_pos hε_le hp_exp A hU3_small
      by_cases hex_good : ∃ k ≤ ⌊8 * (ε ^ (2 * C₂))⁻¹⌋₊,
          (∑ z, if z.1 ∈ A then w k z else 0) - μ k ≤ ε ∧
          Λf k - (∑ z, if z.1 ∈ A ∧ z.1 + z.2 ∈ A ∧ z.1 + 2 * z.2 ∈ A ∧
            z.1 + 3 * z.2 ∈ A then w k z else 0) ≤ ε ∧
          μ k ^ 4 - ε ≤ Λf k
      · obtain ⟨k, hk_le, herr1, herr4, hrec⟩ := hex_good
        obtain ⟨hw_nn, hw_sum, hμ0, hμ1, hwaste, ⟨S, K, hK1, hKS_exp, hbohr_wt⟩, _⟩ :=
          hsteps k hk_le
        refine ⟨w k, hw_nn, hw_sum, ?_, ?_⟩
        · set α := (A.card : ℝ) / p
          have hα0 : 0 ≤ α := by positivity
          have hcard_le : A.card ≤ p := by
            have := A.card_le_univ
            simpa [ZMod.card p] using this
          have hα1 : α ≤ 1 := (div_le_one hp_pos).mpr (by exact_mod_cast hcard_le)
          have hdiff_μ : α - μ k ≤ 2 * ε := by linarith
          have hpow4 := pow4_sub_le_four_mul hα0 hα1 hμ0 hμ1 hdiff_μ (by positivity)
          linarith
        · have hbohr_nat := bohr_card_lower p K hK1 S
          let Bset := Finset.univ.filter (fun d : ZMod p =>
            ∀ s ∈ S, (s * d).val * K < p ∨ (p - (s * d).val) * K < p)
          have hBset_eq : Finset.univ.filter (isBohr p K S) = Bset := by
            ext d
            simp [isBohr, Bset]
          rw [hBset_eq] at hbohr_nat
          let Bcard : ℝ := (Bset.card : ℝ)
          have hbohr_real : (p : ℝ) ≤ (K : ℝ) ^ S.card * Bcard := by
            have hcast : (p : ℝ) ≤ ((K ^ S.card * Bset.card : ℕ) : ℝ) := by
              exact_mod_cast hbohr_nat
            simpa [Bcard] using hcast
          change (∑ z, if z.2 = 0 then w k z else 0) * Bcard ≤ 2 at hbohr_wt
          rw [le_div_iff₀ hp_pos]
          set Z0 := ∑ z, if z.2 = 0 then w k z else 0
          have hZ0_nn : 0 ≤ Z0 := Finset.sum_nonneg (fun z _ => by split_ifs; exact hw_nn z; exact le_rfl)
          calc
            Z0 * (p : ℝ) ≤ Z0 * ((K : ℝ) ^ S.card * Bcard) :=
              mul_le_mul_of_nonneg_left hbohr_real hZ0_nn
            _ = (Z0 * Bcard) * (K : ℝ) ^ S.card := by ring
            _ ≤ 2 * (K : ℝ) ^ S.card :=
              mul_le_mul_of_nonneg_right hbohr_wt (by positivity)
            _ ≤ 2 * Real.exp ((ε ^ (3 * C₅))⁻¹) :=
              mul_le_mul_of_nonneg_left hKS_exp (by norm_num)
            _ ≤ 10 * Real.exp ((ε ^ (3 * C₅))⁻¹) := by
              have : 0 ≤ Real.exp ((ε ^ (3 * C₅))⁻¹) := (Real.exp_pos _).le
              linarith
      · push Not at hex_good
        exfalso
        refine decrement_termination hC₂ hε_pos hε_le E d2 dpoor hE_nn hE0 hd2_0 hpoor_le ?_
        intro k hk_le
        obtain ⟨_, _, _, _, _, _, hdisj⟩ := hsteps k hk_le
        rcases hdisj with hgood | hdec
        · exfalso
          have hlt := hex_good k hk_le hgood.1 hgood.2.1
          linarith [hgood.2.2]
        · exact hdec

end OMA.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R1
