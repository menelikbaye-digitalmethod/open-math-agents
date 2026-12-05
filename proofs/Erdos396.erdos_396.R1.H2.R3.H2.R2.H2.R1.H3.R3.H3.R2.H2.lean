import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R2
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos396_Up76719_H2

open Finset
open scoped BigOperators Classical

private lemma small_digits_card (p : ℕ) (hp : 2 ≤ p) :
    ((Finset.range p).filter (fun d => 2 * d < p)).card = (p + 1) / 2 := by
  have heq : (Finset.range p).filter (fun d => 2 * d < p) = Finset.range ((p + 1) / 2) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [heq, Finset.card_range]

private lemma sum_digit_weight (p : ℕ) (hp : 2 ≤ p) :
    ∑ d ∈ Finset.range p, (if 2 * d < p then (2 : ℕ) else 1) = p + (p + 1) / 2 := by
  have hterm : ∀ d ∈ Finset.range p,
      (if 2 * d < p then (2 : ℕ) else 1) = 1 + if 2 * d < p then 1 else 0 := by
    intro d _; split_ifs <;> rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_one, ← Finset.card_filter, small_digits_card p hp]

private lemma weight_sum_eq (p : ℕ) (hp : 2 ≤ p) :
    ∀ K : ℕ,
      ∑ r ∈ Finset.range (p ^ K),
        ∏ t ∈ Finset.range K, (if 2 * ((r / p ^ t) % p) < p then (2 : ℕ) else 1) =
      (p + (p + 1) / 2) ^ K := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    have hp_pos : 0 < p := by omega
    -- Bijection (q, d) ∈ range (p^K) × range p ↦ p * q + d ∈ range (p^(K+1))
    have hbij :
        ∑ r ∈ Finset.range (p ^ (K + 1)),
          ∏ t ∈ Finset.range (K + 1), (if 2 * ((r / p ^ t) % p) < p then (2 : ℕ) else 1) =
        ∑ q ∈ Finset.range (p ^ K), ∑ d ∈ Finset.range p,
          (if 2 * d < p then (2 : ℕ) else 1) *
            ∏ t ∈ Finset.range K, (if 2 * ((q / p ^ t) % p) < p then (2 : ℕ) else 1) := by
      rw [← Finset.sum_product']
      symm
      apply Finset.sum_bij (fun qd _ => p * qd.1 + qd.2)
      · intro qd hqd
        rcases Finset.mem_product.mp hqd with ⟨hq, hd⟩
        have hq' := Finset.mem_range.mp hq
        have hd' := Finset.mem_range.mp hd
        rw [Finset.mem_range, pow_succ']
        have h1 : p * qd.1 + p = p * (qd.1 + 1) := by ring
        have h2 : p * (qd.1 + 1) ≤ p * p ^ K := Nat.mul_le_mul_left p (by omega)
        omega
      · intro a ha b hb heq
        rcases Finset.mem_product.mp ha with ⟨_, ha2⟩
        rcases Finset.mem_product.mp hb with ⟨_, hb2⟩
        have ha2' := Finset.mem_range.mp ha2
        have hb2' := Finset.mem_range.mp hb2
        have hdiv := congrArg (· / p) heq
        have hmod := congrArg (· % p) heq
        simp only [Nat.mul_add_div hp_pos, Nat.mul_add_mod,
          Nat.div_eq_of_lt ha2', Nat.div_eq_of_lt hb2',
          Nat.mod_eq_of_lt ha2', Nat.mod_eq_of_lt hb2', add_zero] at hdiv hmod
        exact Prod.ext hdiv hmod
      · intro r hr
        have hr' := Finset.mem_range.mp hr
        refine ⟨(r / p, r % p), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr (Nat.mod_lt r hp_pos)⟩, ?_⟩
        · rw [pow_succ'] at hr'
          exact (Nat.div_lt_iff_lt_mul hp_pos).mpr (by rw [mul_comm]; exact hr')
        · exact Nat.div_add_mod r p
      · intro qd hqd
        have hd' := Finset.mem_range.mp (Finset.mem_product.mp hqd).2
        rw [Finset.prod_range_succ']
        have h0 : (p * qd.1 + qd.2) / p ^ 0 % p = qd.2 := by
          rw [pow_zero, Nat.div_one, Nat.mul_add_mod, Nat.mod_eq_of_lt hd']
        rw [h0, mul_comm]
        congr 1
        apply Finset.prod_congr rfl
        intro t _
        have hdiv : (p * qd.1 + qd.2) / p ^ (t + 1) = qd.1 / p ^ t := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div hp_pos,
            Nat.div_eq_of_lt hd', add_zero]
        rw [hdiv]
    rw [hbij]
    have hfactor :
        ∑ q ∈ Finset.range (p ^ K), ∑ d ∈ Finset.range p,
          (if 2 * d < p then (2 : ℕ) else 1) *
            ∏ t ∈ Finset.range K, (if 2 * ((q / p ^ t) % p) < p then (2 : ℕ) else 1) =
        (∑ d ∈ Finset.range p, (if 2 * d < p then (2 : ℕ) else 1)) *
          ∑ q ∈ Finset.range (p ^ K),
            ∏ t ∈ Finset.range K, (if 2 * ((q / p ^ t) % p) < p then (2 : ℕ) else 1) := by
      rw [Finset.sum_mul_sum, Finset.sum_comm]
    rw [hfactor, sum_digit_weight p hp, ih, pow_succ']

private lemma pow_five_six_bound (C V : ℕ) :
    ∃ K₀ : ℕ, V ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K → C * 5 ^ K ≤ 6 ^ K := by
  have hstep : ∀ n : ℕ, 2 ^ n * 5 ^ (4 * n) ≤ 6 ^ (4 * n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h4 : 2 * 5 ^ 4 ≤ 6 ^ 4 := by norm_num
      calc 2 ^ (n + 1) * 5 ^ (4 * (n + 1))
          = (2 * 5 ^ 4) * (2 ^ n * 5 ^ (4 * n)) := by
            rw [pow_succ, show 4 * (n + 1) = 4 * n + 4 by omega, pow_add]; ring
        _ ≤ 6 ^ 4 * 6 ^ (4 * n) := Nat.mul_le_mul h4 ih
        _ = 6 ^ (4 * (n + 1)) := by rw [show 4 * (n + 1) = 4 * n + 4 by omega, pow_add]; ring
  let n := C + V
  refine ⟨4 * n, by dsimp only [n]; omega, ?_⟩
  intro K hK
  have hCn : C ≤ 2 ^ n := le_trans (by dsimp only [n]; omega) (Nat.le_of_lt Nat.lt_two_pow_self)
  have hK0 : C * 5 ^ (4 * n) ≤ 6 ^ (4 * n) :=
    le_trans (Nat.mul_le_mul_right _ hCn) (hstep n)
  have hrem : 5 ^ (K - 4 * n) ≤ 6 ^ (K - 4 * n) := Nat.pow_le_pow_left (by norm_num) _
  calc C * 5 ^ K = (C * 5 ^ (4 * n)) * 5 ^ (K - 4 * n) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hK]
    _ ≤ 6 ^ (4 * n) * 6 ^ (K - 4 * n) := Nat.mul_le_mul hK0 hrem
    _ = 6 ^ K := by rw [← pow_add, Nat.add_sub_cancel' hK]

private lemma single_prime_bound (p M : ℕ) (hp : p.Prime) (hM : 0 < M) :
    ∃ B : ℕ, ∀ X ≥ B,
      ∃ bp : Finset ℕ, M * bp.card ≤ X ∧
        ∀ m : ℕ, 0 < m → m ≤ X → p ^ 2 ∣ m →
          ((Ico 1 (Nat.log p (m / p ^ padicValNat p m) + 2)).filter
            fun t => p ≤ 2 * (((m / p ^ padicValNat p m) / p ^ (t - 1)) % p)).card <
            padicValNat p m → m ∈ bp := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  let V : ℕ := 2 * M + 2
  have hV_pos : 2 ≤ V := by dsimp only [V]; omega
  have h2M_le_pV : 2 * M ≤ p ^ V := by
    have h1 : 2 * M < 2 ^ V := by
      have : 2 * M < V := by dsimp only [V]; omega
      exact lt_trans this Nat.lt_two_pow_self
    exact le_trans h1.le (Nat.pow_le_pow_left hp2 V)
  -- Pick K₀ large enough that (2 * M * V * 2^V * p) * 5^K ≤ 6^K for all K ≥ K₀
  obtain ⟨K₀, hVK₀, hK₀⟩ := pow_five_six_bound (2 * M * V * 2 ^ V * p) V
  refine ⟨p ^ K₀ + 1, ?_⟩
  intro X hX
  have hX_pos : 0 < X := by omega
  let K : ℕ := Nat.log p X + 1
  have hK_ge : K₀ ≤ K := by
    have h1 : K₀ ≤ Nat.log p X := Nat.le_log_of_pow_le hp.one_lt (by omega)
    dsimp only [K]; omega
  have hX_lt_pK : X < p ^ K := Nat.lt_pow_succ_log_self hp.one_lt X
  have hpK_le : p ^ K ≤ p * X := by
    dsimp only [K]
    rw [pow_succ']
    exact Nat.mul_le_mul_left p (Nat.pow_log_le_self p hX_pos.ne')
  -- Part 1: High valuation (p^V ∣ m)
  let b_hi : Finset ℕ := (Finset.Icc 1 (X / p ^ V)).image (fun q => p ^ V * q)
  have hb_hi_card : 2 * M * b_hi.card ≤ X := by
    have hc : b_hi.card ≤ X / p ^ V := Finset.card_image_le.trans (by simp [Nat.card_Icc])
    calc 2 * M * b_hi.card ≤ p ^ V * (X / p ^ V) := Nat.mul_le_mul h2M_le_pV hc
      _ ≤ X := Nat.mul_div_le X (p ^ V)
  -- Part 2: Low valuation (2 ≤ v < V)
  let bad_r : Finset ℕ := (Finset.range (p ^ K)).filter fun r =>
    ((Finset.range K).filter fun t => p ≤ 2 * ((r / p ^ t) % p)).card < V
  have hbad_r_card : 2 * M * V * bad_r.card ≤ X := by
    have hVK : V ≤ K := le_trans hVK₀ hK_ge
    have hweight_lb : 2 ^ (K - V) * bad_r.card ≤ (p + (p + 1) / 2) ^ K := by
      rw [← weight_sum_eq p hp2 K]
      calc 2 ^ (K - V) * bad_r.card
          = ∑ _r ∈ bad_r, 2 ^ (K - V) := by simp [mul_comm]
        _ ≤ ∑ r ∈ bad_r, ∏ t ∈ Finset.range K, (if 2 * ((r / p ^ t) % p) < p then (2 : ℕ) else 1) := by
            apply Finset.sum_le_sum; intro r hr
            have hltV : ((Finset.range K).filter fun t => p ≤ 2 * ((r / p ^ t) % p)).card < V :=
              (Finset.mem_filter.mp hr).2
            let Ssmall := (Finset.range K).filter fun t => 2 * ((r / p ^ t) % p) < p
            have hcomp : Ssmall.card + ((Finset.range K).filter fun t => p ≤ 2 * ((r / p ^ t) % p)).card = K := by
              have hsplit := (Finset.range K).card_filter_add_card_filter_not
                (fun t => 2 * ((r / p ^ t) % p) < p)
              have heq : (Finset.range K).filter (fun t => ¬ 2 * ((r / p ^ t) % p) < p) =
                  (Finset.range K).filter (fun t => p ≤ 2 * ((r / p ^ t) % p)) := by
                ext t; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
              rw [heq, Finset.card_range] at hsplit
              exact hsplit
            have hS_ge : K - V ≤ Ssmall.card := by omega
            have hprod_eq : ∏ t ∈ Finset.range K, (if 2 * ((r / p ^ t) % p) < p then (2 : ℕ) else 1) =
                2 ^ Ssmall.card := by
              rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
            rw [hprod_eq]
            exact Nat.pow_le_pow_right (by norm_num) hS_ge
        _ ≤ ∑ r ∈ Finset.range (p ^ K),
              ∏ t ∈ Finset.range K, (if 2 * ((r / p ^ t) % p) < p then (2 : ℕ) else 1) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h3ps : 3 * (p + (p + 1) / 2) ≤ 5 * p := by omega
    have h6K_mul : 6 ^ K * bad_r.card ≤ 2 ^ V * p * 5 ^ K * X := by
      have h1 : 6 ^ K = 3 ^ K * 2 ^ V * 2 ^ (K - V) := by
        rw [show (6 : ℕ) = 3 * 2 by norm_num, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hVK]
      calc 6 ^ K * bad_r.card
          = 3 ^ K * 2 ^ V * (2 ^ (K - V) * bad_r.card) := by rw [h1]; ring
        _ ≤ 3 ^ K * 2 ^ V * (p + (p + 1) / 2) ^ K := Nat.mul_le_mul_left _ hweight_lb
        _ = 2 ^ V * (3 * (p + (p + 1) / 2)) ^ K := by rw [mul_pow]; ring
        _ ≤ 2 ^ V * (5 * p) ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3ps K)
        _ = 2 ^ V * 5 ^ K * p ^ K := by rw [mul_pow]; ring
        _ ≤ 2 ^ V * 5 ^ K * (p * X) := Nat.mul_le_mul_left _ hpK_le
        _ = 2 ^ V * p * 5 ^ K * X := by ring
    have hC := hK₀ K hK_ge
    have hmul : 6 ^ K * (2 * M * V * bad_r.card) ≤ 6 ^ K * X := by
      calc 6 ^ K * (2 * M * V * bad_r.card)
          = (2 * M * V) * (6 ^ K * bad_r.card) := by ring
        _ ≤ (2 * M * V) * (2 ^ V * p * 5 ^ K * X) := Nat.mul_le_mul_left _ h6K_mul
        _ = (2 * M * V * 2 ^ V * p * 5 ^ K) * X := by ring
        _ ≤ 6 ^ K * X := Nat.mul_le_mul_right X hC
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by norm_num : 0 < 6) K)
  let b_lo : Finset ℕ := (Finset.Ico 2 V).biUnion fun v => bad_r.image (fun r => p ^ v * r)
  have hb_lo_card : 2 * M * b_lo.card ≤ X := by
    have hIco : (Finset.Ico 2 V).card ≤ V := by rw [Nat.card_Ico]; omega
    have hcard_lo : b_lo.card ≤ V * bad_r.card := by
      calc b_lo.card
          ≤ ∑ v ∈ Finset.Ico 2 V, (bad_r.image (fun r => p ^ v * r)).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ Finset.Ico 2 V, bad_r.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = (Finset.Ico 2 V).card * bad_r.card := by simp
        _ ≤ V * bad_r.card := Nat.mul_le_mul_right _ hIco
    calc 2 * M * b_lo.card ≤ 2 * M * (V * bad_r.card) := Nat.mul_le_mul_left _ hcard_lo
      _ = 2 * M * V * bad_r.card := by ring
      _ ≤ X := hbad_r_card
  refine ⟨b_hi ∪ b_lo, ?_, ?_⟩
  · have hu := Finset.card_union_le b_hi b_lo
    have h2 : 2 * (M * (b_hi ∪ b_lo).card) ≤ 2 * X := by
      calc 2 * (M * (b_hi ∪ b_lo).card) = 2 * M * (b_hi ∪ b_lo).card := by ring
        _ ≤ 2 * M * (b_hi.card + b_lo.card) := Nat.mul_le_mul_left _ hu
        _ = 2 * M * b_hi.card + 2 * M * b_lo.card := by ring
        _ ≤ X + X := Nat.add_le_add hb_hi_card hb_lo_card
        _ = 2 * X := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by norm_num : 0 < 2)
  · intro m hm_pos hmX hp2_dvd hbad
    let v := padicValNat p m
    have hv2 : 2 ≤ v := (padicValNat_dvd_iff_le hm_pos.ne').mp hp2_dvd
    by_cases hvV : V ≤ v
    · apply Finset.mem_union_left
      have hpV_dvd : p ^ V ∣ m := (padicValNat_dvd_iff_le hm_pos.ne').mpr hvV
      obtain ⟨q, hq⟩ := hpV_dvd
      refine Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hq.symm⟩
      · by_contra h0; have : q = 0 := by omega
        rw [this, mul_zero] at hq; omega
      · exact (Nat.le_div_iff_mul_le (pow_pos hp.pos V)).mpr (by rw [mul_comm, ← hq]; exact hmX)
    · apply Finset.mem_union_right
      let r := m / p ^ v
      have hr_mul : p ^ v * r = m := Nat.mul_div_cancel' pow_padicValNat_dvd
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hr_mul; omega
      have hr_lt_pK : r < p ^ K := lt_of_le_of_lt (Nat.div_le_self m (p ^ v)) (lt_of_le_of_lt hmX hX_lt_pK)
      -- Compare large digits in range K vs Ico 1 (Nat.log p r + 2)
      have hbad_r : r ∈ bad_r := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt_pK, ?_⟩
        have hsub : ((Finset.range K).filter fun t => p ≤ 2 * ((r / p ^ t) % p)) ⊆
            ((Finset.Ico 1 (Nat.log p r + 2)).filter fun t => p ≤ 2 * ((r / p ^ (t - 1)) % p)).image (fun t => t - 1) := by
          intro t ht
          rcases Finset.mem_filter.mp ht with ⟨htK, hdig⟩
          have hpt_le : p ^ t ≤ r := by
            by_contra hlt
            rw [Nat.div_eq_of_lt (by omega : r < p ^ t)] at hdig
            simp at hdig; omega
          have ht_le_log : t ≤ Nat.log p r := Nat.le_log_of_pow_le hp.one_lt hpt_le
          refine Finset.mem_image.mpr ⟨t + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
          simpa using hdig
        have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
        have hv_lt : v < V := by omega
        exact lt_trans (lt_of_le_of_lt hle hbad) hv_lt
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_Ico.mpr ⟨hv2, by omega⟩,
        Finset.mem_image.mpr ⟨r, hbad_r, hr_mul⟩⟩

theorem solution_aux :
    OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R2.H2 := by
  intro P A hA
  let Pr := (Finset.Icc 1 P).filter Nat.Prime
  let M : ℕ := A * (Pr.card + 1)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hper_p : ∀ p ∈ Pr,
      ∃ B : ℕ, ∀ X ≥ B,
        ∃ bp : Finset ℕ, M * bp.card ≤ X ∧
          ∀ m : ℕ, 0 < m → m ≤ X → p ^ 2 ∣ m →
            ((Ico 1 (Nat.log p (m / p ^ padicValNat p m) + 2)).filter
              fun t => p ≤ 2 * (((m / p ^ padicValNat p m) / p ^ (t - 1)) % p)).card <
              padicValNat p m → m ∈ bp := by
    intro p hp
    exact single_prime_bound p M (Finset.mem_filter.mp hp).2 hM_pos
  choose B_fn hB_fn using hper_p
  let Bmax : ℕ := Pr.attach.sup fun p => B_fn p.1 p.2
  refine ⟨Bmax, ?_⟩
  intro X hX
  have hex_bp : ∀ p ∈ Pr,
      ∃ bp : Finset ℕ, M * bp.card ≤ X ∧
        ∀ m : ℕ, 0 < m → m ≤ X → p ^ 2 ∣ m →
          ((Ico 1 (Nat.log p (m / p ^ padicValNat p m) + 2)).filter
            fun t => p ≤ 2 * (((m / p ^ padicValNat p m) / p ^ (t - 1)) % p)).card <
            padicValNat p m → m ∈ bp := by
    intro p hp
    have hBX : B_fn p hp ≤ X :=
      le_trans (Finset.le_sup (f := fun q : {x // x ∈ Pr} => B_fn q.1 q.2) (Finset.mem_attach Pr ⟨p, hp⟩)) hX
    exact hB_fn p hp X hBX
  choose bp_fn hbp_card hbp_mem using hex_bp
  let b : Finset ℕ := Pr.attach.biUnion fun p => bp_fn p.1 p.2
  refine ⟨b, ?_, ?_⟩
  · have hb_le : b.card ≤ ∑ p ∈ Pr.attach, (bp_fn p.1 p.2).card := Finset.card_biUnion_le
    have hmul : (Pr.card + 1) * (A * b.card) ≤ (Pr.card + 1) * X := by
      calc (Pr.card + 1) * (A * b.card)
          = M * b.card := by dsimp only [M]; ring
        _ ≤ M * ∑ p ∈ Pr.attach, (bp_fn p.1 p.2).card := Nat.mul_le_mul_left M hb_le
        _ = ∑ p ∈ Pr.attach, M * (bp_fn p.1 p.2).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _p ∈ Pr.attach, X := Finset.sum_le_sum fun p _ => hbp_card p.1 p.2
        _ = Pr.card * X := by simp
        _ ≤ (Pr.card + 1) * X := Nat.mul_le_mul_right X (Nat.le_succ _)
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos Pr.card)
  · intro m hm hmX p hp hpP hp2 hbad
    have hpPr : p ∈ Pr := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hpP⟩, hp⟩
    exact Finset.mem_biUnion.mpr ⟨⟨p, hpPr⟩, Finset.mem_attach Pr ⟨p, hpPr⟩,
      hbp_mem p hpPr m hm hmX hp2 hbad⟩

end OMA.Proof_Erdos396_Up76719_H2

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R2.H2 :=
  OMA.Proof_Erdos396_Up76719_H2.solution_aux
