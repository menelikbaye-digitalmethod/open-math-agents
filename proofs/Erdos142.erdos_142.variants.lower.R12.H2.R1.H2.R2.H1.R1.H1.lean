import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
# Greedy Translate Covering on `ZMod (4 * 2 ^ m + 1)` (`Erdos142...R12.H2.R1.H2.R2.H1.R1.H1`)

For `k ≥ 4` and `m ≥ 8`, let `n = 4 * 2 ^ m + 1`, `G = ZMod n`, and `E ⊆ G` be a `k`-AP-free subset
attaining `a = |E| = (Finset.univ : Finset G).maxAPFreeCard k ≥ 1`.
1. Averaging `|U ∩ (g + E)|` over `g ∈ G` yields `∑_g |U ∩ (g + E)| = |U| * a`, so each greedy step
   shrinks the uncovered set `U` by `n * |U'| ≤ |U| * (n - a)`.
2. After `t = (7 * m + 1) * n / (10 * a) + 1` translates, the remaining uncovered set `U_t` satisfies
   `|U_t| ≤ n * exp(-a * t / n) < n * exp(-(7 * m + 1) / 10) < 4` (for all `m ≥ 8`), hence `|U_t| ≤ 3 < k`,
   making `U_t` itself a single `k`-AP-free color class.
3. With `r = t + 1` colors (`t` translates plus `U_t`), `a * r ≤ ((7 * m + 21) / 10) * n ≤ n * m`
   for all `m ≥ 8`.
-/

open scoped BigOperators Classical

namespace Erdos142R12GreedyCover

lemma isAPOfLengthFree_mono {α : Type*} [AddCommMonoid α] {s u : Set α} {l : ℕ∞}
    (hsub : s ⊆ u) (hu : u.IsAPOfLengthFree l) : s.IsAPOfLengthFree l :=
  fun t ht => hu t (ht.trans hsub)

lemma isAPOfLengthFree_of_card_lt {α : Type*} [AddCommMonoid α] {S : Finset α} {k : ℕ}
    (hcard : S.card < k) : (S : Set α).IsAPOfLengthFree k := by
  intro t ht hAP
  exfalso
  have hfin : t.Finite := S.finite_toSet.subset ht
  let _ : Fintype t := hfin.fintype
  have hinj : Function.Injective
      (fun x : t => (⟨x.1, Finset.mem_coe.mp (ht x.2)⟩ : {y // y ∈ S})) :=
    fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)
  have hle_nat : Fintype.card t ≤ S.card :=
    (Fintype.card_le_of_injective _ hinj).trans_eq (Fintype.card_coe S)
  have hc : ENat.card t = (Fintype.card t : ℕ∞) := by simp
  have hk_eq : Fintype.card t = k := by
    have := hc.symm.trans hAP.card
    exact_mod_cast this
  omega

lemma isAPOfLengthFree_translate {G : Type*} [AddCommGroup G] {E : Set G} {k : ℕ}
    (hE : E.IsAPOfLengthFree k) (g : G) : ((g + ·) '' E).IsAPOfLengthFree k := by
  intro t ht hAP
  obtain ⟨a, d, hcard, hteq⟩ := hAP
  let t' : Set G := (-g + ·) '' t
  have ht'_sub : t' ⊆ E := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨e, he, rfl⟩ := ht hx
    simpa [neg_add_cancel_left] using he
  let e_tr : t ≃ t' :=
    { toFun := fun x => ⟨-g + x.1, x.1, x.2, rfl⟩
      invFun := fun y => ⟨g + y.1, by
        obtain ⟨x, hx, hxy⟩ := y.2
        dsimp at hxy
        rw [← hxy, add_neg_cancel_left]
        exact hx⟩
      left_inv := fun x => Subtype.ext (by dsimp; exact add_neg_cancel_left g x.1)
      right_inv := fun y => Subtype.ext (by dsimp; exact neg_add_cancel_left g y.1) }
  have hcard' : ENat.card t' = (k : ℕ∞) := (ENat.card_congr e_tr.symm).trans hcard
  have hteq' : t' = {(-g + a) + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hteq] at hx
      obtain ⟨n, hn, rfl⟩ := hx
      exact ⟨n, hn, by rw [add_assoc]⟩
    · rintro ⟨n, hn, rfl⟩
      refine ⟨a + n • d, ?_, by rw [add_assoc]⟩
      rw [hteq]
      exact ⟨n, hn, rfl⟩
  exact hE t' ht'_sub ⟨-g + a, d, hcard', hteq'⟩

lemma sum_inter_translates {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (U E : Finset G) :
    ∑ g : G, (U ∩ E.image (g + ·)).card = U.card * E.card := by
  calc ∑ g : G, (U ∩ E.image (g + ·)).card
      = ∑ g : G, ∑ u ∈ U, if u ∈ E.image (g + ·) then 1 else 0 := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [← Finset.card_filter]
          congr 1
    _ = ∑ u ∈ U, ∑ g : G, if u ∈ E.image (g + ·) then 1 else 0 := Finset.sum_comm
    _ = ∑ _u ∈ U, E.card := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.card_filter]
          have hset : (Finset.univ : Finset G).filter (fun g => u ∈ E.image (g + ·)) =
              E.image (fun e => u - e) := by
            ext g
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨e, he, hge⟩
              exact ⟨e, he, (eq_sub_of_add_eq hge).symm⟩
            · rintro ⟨e, he, rfl⟩
              exact ⟨e, he, sub_add_cancel u e⟩
          rw [hset, Finset.card_image_of_injective _ (fun a b h => sub_right_injective h)]
    _ = U.card * E.card := by rw [Finset.sum_const, smul_eq_mul]

lemma exists_shift_uncovered_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (U E : Finset G) :
    ∃ g : G, Fintype.card G * (U \ E.image (g + ·)).card ≤
      U.card * (Fintype.card G - E.card) := by
  have hE_le : E.card ≤ Fintype.card G := E.card_le_univ
  have hex : ∃ g : G, U.card * E.card ≤ Fintype.card G * (U ∩ E.image (g + ·)).card := by
    by_contra! hlt
    have hsum_lt : ∑ g : G, Fintype.card G * (U ∩ E.image (g + ·)).card <
        ∑ _g : G, U.card * E.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun g _ => hlt g
    rw [← Finset.mul_sum, sum_inter_translates U E, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at hsum_lt
    exact lt_irrefl _ hsum_lt
  obtain ⟨g, hg⟩ := hex
  refine ⟨g, ?_⟩
  have hpart := Finset.card_sdiff_add_card_inter U (E.image (g + ·))
  have hmul : Fintype.card G * (U \ E.image (g + ·)).card +
      Fintype.card G * (U ∩ E.image (g + ·)).card = Fintype.card G * U.card := by
    rw [← Nat.mul_add, hpart]
  have hsub : U.card * (Fintype.card G - E.card) + U.card * E.card = U.card * Fintype.card G := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hE_le]
  have hcomm : Fintype.card G * U.card = U.card * Fintype.card G := Nat.mul_comm _ _
  omega

lemma exists_translates_uncovered {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (E : Finset G) (t : ℕ) :
    ∃ (g : ℕ → G) (U : Finset G),
      (∀ x : G, x ∉ U → ∃ j < t, x ∈ E.image (g j + ·)) ∧
      (U.card : ℝ) ≤ (Fintype.card G : ℝ) * (1 - (E.card : ℝ) / (Fintype.card G : ℝ)) ^ t := by
  set n := Fintype.card G
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨0⟩
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hE_le : E.card ≤ n := E.card_le_univ
  have h1_nonneg : 0 ≤ 1 - (E.card : ℝ) / (n : ℝ) := by
    have : (E.card : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_r).mpr (by exact_mod_cast hE_le)
    linarith
  induction t with
  | zero =>
    refine ⟨fun _ => 0, Finset.univ, ?_, ?_⟩
    · intro x hx
      exact False.elim (hx (Finset.mem_univ x))
    · simp [n]
  | succ t ih =>
    obtain ⟨g, U, hcov, hbd⟩ := ih
    obtain ⟨g_next, hstep⟩ := exists_shift_uncovered_le U E
    let g' : ℕ → G := fun j => if j < t then g j else g_next
    let U' : Finset G := U \ E.image (g_next + ·)
    refine ⟨g', U', ?_, ?_⟩
    · intro x hx'
      by_cases hxU : x ∈ U
      · have hx_in : x ∈ E.image (g_next + ·) := by
          by_contra hx_not
          exact hx' (Finset.mem_sdiff.mpr ⟨hxU, hx_not⟩)
        refine ⟨t, Nat.lt_succ_self t, ?_⟩
        simpa [g'] using hx_in
      · obtain ⟨j, hj, hxj⟩ := hcov x hxU
        refine ⟨j, Nat.lt_succ_of_lt hj, ?_⟩
        simpa [g', hj] using hxj
    · have hstep_r : (n : ℝ) * (U'.card : ℝ) ≤ (U.card : ℝ) * ((n : ℝ) - (E.card : ℝ)) := by
        have hcast : ((n * U'.card : ℕ) : ℝ) ≤ ((U.card * (n - E.card) : ℕ) : ℝ) := by
          exact_mod_cast hstep
        push_cast [hE_le] at hcast
        exact hcast
      have hdiv : (U'.card : ℝ) ≤ (U.card : ℝ) * (1 - (E.card : ℝ) / (n : ℝ)) := by
        rw [← le_div_iff₀' hn_r] at hstep_r
        refine hstep_r.trans_eq ?_
        field_simp [hn_r.ne']
      calc (U'.card : ℝ)
          ≤ (U.card : ℝ) * (1 - (E.card : ℝ) / (n : ℝ)) := hdiv
        _ ≤ ((n : ℝ) * (1 - (E.card : ℝ) / (n : ℝ)) ^ t) * (1 - (E.card : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hbd h1_nonneg
        _ = (n : ℝ) * (1 - (E.card : ℝ) / (n : ℝ)) ^ (t + 1) := by rw [pow_succ, mul_assoc]

lemma exp_scale_gt {m : ℕ} (hm : 8 ≤ m) :
    ((4 * 2 ^ m + 1 : ℕ) : ℝ) < 4 * Real.exp ((7 * (m : ℝ) + 1) / 10) := by
  have h2_lt : (2 : ℝ) ≤ Real.exp (7 / 10) := by
    have hlog : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    have hexp := Real.exp_lt_exp.mpr hlog
    rw [Real.exp_log two_pos] at hexp
    exact hexp.le
  have h2m : (2 : ℝ) ^ m ≤ Real.exp (7 / 10 * (m : ℝ)) := by
    calc (2 : ℝ) ^ m
        ≤ (Real.exp (7 / 10)) ^ m := pow_le_pow_left₀ (by norm_num) h2_lt m
      _ = Real.exp (m * (7 / 10 : ℝ)) := (Real.exp_nat_mul (7 / 10 : ℝ) m).symm
      _ = Real.exp (7 / 10 * (m : ℝ)) := by ring_nf
  have h11 : (11 / 10 : ℝ) ≤ Real.exp (1 / 10) := by
    have := Real.add_one_le_exp (1 / 10 : ℝ)
    linarith
  have hprod : (11 / 10 : ℝ) * (2 : ℝ) ^ m ≤ Real.exp ((7 * (m : ℝ) + 1) / 10) := by
    calc (11 / 10 : ℝ) * (2 : ℝ) ^ m
        ≤ Real.exp (1 / 10) * Real.exp (7 / 10 * (m : ℝ)) :=
          mul_le_mul h11 h2m (by positivity) (by positivity)
      _ = Real.exp (1 / 10 + 7 / 10 * (m : ℝ)) := (Real.exp_add _ _).symm
      _ = Real.exp ((7 * (m : ℝ) + 1) / 10) := by congr 1; ring
  have h256 : (256 : ℝ) ≤ (2 : ℝ) ^ m := by
    have : 2 ^ 8 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    exact_mod_cast this
  push_cast
  linarith

end Erdos142R12GreedyCover

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R1_H2_R2_H1_R1.H1 := by
  classical
  intro k m hk hm
  set n : ℕ := 4 * 2 ^ m + 1
  have hn_ge : 1025 ≤ n := by
    have : 2 ^ 8 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  have : NeZero n := ⟨by omega⟩
  let G := ZMod n
  have hcardG : Fintype.card G = n := ZMod.card n
  let P : Finset (Finset G) :=
    (Finset.univ : Finset G).powerset.filter fun t : Finset G => (t : Set G).IsAPOfLengthFree k
  have h0_mem : ({(0 : G)} : Finset G) ∈ P := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.subset_univ _, Erdos142R12GreedyCover.isAPOfLengthFree_of_card_lt ?_⟩
    simp
    omega
  obtain ⟨E, hEP, hE_sup⟩ := Finset.exists_mem_eq_sup P ⟨{(0 : G)}, h0_mem⟩ Finset.card
  have hmax_eq : (Finset.univ : Finset G).maxAPFreeCard k = E.card := hE_sup
  have hE_free : (E : Set G).IsAPOfLengthFree k := (Finset.mem_filter.mp hEP).2
  set a : ℕ := E.card
  have ha_pos : 1 ≤ a := by
    have hle := Finset.le_sup (f := Finset.card) h0_mem
    rw [hE_sup] at hle
    simpa using hle
  have ha_le : a ≤ n := (E.card_le_univ).trans_eq hcardG
  let t : ℕ := (7 * m + 1) * n / (10 * a) + 1
  obtain ⟨g, U, hcov, hU_bd⟩ := Erdos142R12GreedyCover.exists_translates_uncovered E t
  rw [hcardG] at hU_bd
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have h1_nonneg : 0 ≤ 1 - (a : ℝ) / (n : ℝ) := by
    have : (a : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_r).mpr (by exact_mod_cast ha_le)
    linarith
  have hpow_exp : (1 - (a : ℝ) / (n : ℝ)) ^ t ≤ Real.exp (- ((t : ℝ) * ((a : ℝ) / (n : ℝ)))) := by
    calc (1 - (a : ℝ) / (n : ℝ)) ^ t
        ≤ (Real.exp (- ((a : ℝ) / (n : ℝ)))) ^ t :=
          pow_le_pow_left₀ h1_nonneg (Real.one_sub_le_exp_neg ((a : ℝ) / (n : ℝ))) t
      _ = Real.exp ((t : ℝ) * (- ((a : ℝ) / (n : ℝ)))) :=
          (Real.exp_nat_mul (- ((a : ℝ) / (n : ℝ))) t).symm
      _ = Real.exp (- ((t : ℝ) * ((a : ℝ) / (n : ℝ)))) := by ring_nf
  have hat_gt : (7 * (m : ℝ) + 1) / 10 < (t : ℝ) * ((a : ℝ) / (n : ℝ)) := by
    have hdiv_lt : (7 * m + 1) * n < 10 * a * t := by
      let A := (7 * m + 1) * n
      let B := 10 * a
      have hB : 0 < B := Nat.mul_pos (by decide) ha_pos
      calc A = B * (A / B) + A % B := (Nat.div_add_mod A B).symm
        _ < B * (A / B) + B := Nat.add_lt_add_left (Nat.mod_lt A hB) _
        _ = B * (A / B + 1) := (Nat.mul_add_one B (A / B)).symm
    have hcast : ((7 * m + 1 : ℕ) : ℝ) * (n : ℝ) < 10 * (a : ℝ) * (t : ℝ) := by
      exact_mod_cast hdiv_lt
    have h1 : (7 * (m : ℝ) + 1) * (n : ℝ) < 10 * (a : ℝ) * (t : ℝ) := by
      push_cast at hcast
      linarith
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 10)]
    have h2 : ((t : ℝ) * ((a : ℝ) / (n : ℝ))) * 10 = (10 * (a : ℝ) * (t : ℝ)) / (n : ℝ) := by
      field_simp [hn_r.ne']
    rw [h2, lt_div_iff₀ hn_r]
    exact h1
  have hU_lt4 : (U.card : ℝ) < 4 := by
    have hexp_le : Real.exp (- ((t : ℝ) * ((a : ℝ) / (n : ℝ)))) ≤
        Real.exp (- ((7 * (m : ℝ) + 1) / 10)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hscale := Erdos142R12GreedyCover.exp_scale_gt hm
    calc (U.card : ℝ)
        ≤ (n : ℝ) * (1 - (a : ℝ) / (n : ℝ)) ^ t := hU_bd
      _ ≤ (n : ℝ) * Real.exp (- ((t : ℝ) * ((a : ℝ) / (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left hpow_exp hn_r.le
      _ ≤ (n : ℝ) * Real.exp (- ((7 * (m : ℝ) + 1) / 10)) :=
          mul_le_mul_of_nonneg_left hexp_le hn_r.le
      _ < (4 * Real.exp ((7 * (m : ℝ) + 1) / 10)) * Real.exp (- ((7 * (m : ℝ) + 1) / 10)) :=
          mul_lt_mul_of_pos_right hscale (Real.exp_pos _)
      _ = 4 := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hU_card_lt : U.card < k := by
    have hU3 : U.card < 4 := by exact_mod_cast hU_lt4
    omega
  have hU_free : (U : Set G).IsAPOfLengthFree k :=
    Erdos142R12GreedyCover.isAPOfLengthFree_of_card_lt hU_card_lt
  let c : G → Fin (t + 1) := fun x =>
    if hx : ∃ j < t, x ∈ E.image (g j + ·) then
      ⟨Classical.choose hx, Nat.lt_succ_of_lt (Classical.choose_spec hx).1⟩
    else
      ⟨t, Nat.lt_succ_self t⟩
  refine ⟨t + 1, c, ?_, ?_⟩
  · intro i
    by_cases hi : i.1 < t
    · have hsub : {x : G | c x = i} ⊆ (g i.1 + ·) '' (E : Set G) := by
        intro x hx_eq
        change c x = i at hx_eq
        dsimp only [c] at hx_eq
        split_ifs at hx_eq with hx_ex
        · have hj_eq : Classical.choose hx_ex = i.1 := congrArg Fin.val hx_eq
          have hmem : x ∈ E.image (g (Classical.choose hx_ex) + ·) :=
            (Classical.choose_spec hx_ex).2
          rw [hj_eq] at hmem
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hmem
          exact ⟨e, Finset.mem_coe.mpr he, rfl⟩
        · have ht_eq : t = i.1 := congrArg Fin.val hx_eq
          omega
      exact Erdos142R12GreedyCover.isAPOfLengthFree_mono hsub
        (Erdos142R12GreedyCover.isAPOfLengthFree_translate hE_free (g i.1))
    · have hi_eq : i.1 = t := by omega
      have hsub : {x : G | c x = i} ⊆ (U : Set G) := by
        intro x hx_eq
        change c x = i at hx_eq
        dsimp only [c] at hx_eq
        split_ifs at hx_eq with hx_ex
        · have hj_lt : Classical.choose hx_ex < t := (Classical.choose_spec hx_ex).1
          have hj_eq : Classical.choose hx_ex = i.1 := congrArg Fin.val hx_eq
          omega
        · by_contra hx_notU
          exact hx_ex (hcov x (Finset.mem_coe.not.mp hx_notU))
      exact Erdos142R12GreedyCover.isAPOfLengthFree_mono hsub hU_free
  · rw [hmax_eq]
    change a * (t + 1) ≤ n * m
    have hdiv_le : 10 * a * ((7 * m + 1) * n / (10 * a)) ≤ (7 * m + 1) * n :=
      Nat.mul_div_le ((7 * m + 1) * n) (10 * a)
    have h10 : 10 * (a * (t + 1)) ≤ 10 * (n * m) := by
      calc 10 * (a * (t + 1))
          = 10 * a * ((7 * m + 1) * n / (10 * a)) + 20 * a := by dsimp [t]; ring
        _ ≤ (7 * m + 1) * n + 20 * n := Nat.add_le_add hdiv_le (Nat.mul_le_mul_left 20 ha_le)
        _ = (7 * m + 21) * n := by ring
        _ ≤ (10 * m) * n := Nat.mul_le_mul_right n (by omega)
        _ = 10 * (n * m) := by ring
    omega
