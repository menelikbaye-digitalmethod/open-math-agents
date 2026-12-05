import OMAStatements.S_oeis_a066351
import Mathlib

namespace Osc

open Finset Filter
open scoped Topology Real

/-! ### counting -/

lemma cards (M : ℕ) (hM : 0 < M) (Q : List ℕ → Prop) [DecidablePred Q] :
    (univ.filter fun c : Composition M => Q c.blocks).card =
      ∑ j ∈ Icc 1 M, (univ.filter fun c : Composition (M - j) => Q (j :: c.blocks)).card := by
  classical
  rw [← card_sigma]
  symm
  refine card_bij (fun (z : Σ j : ℕ, Composition (M - j)) hz =>
    (⟨z.1 :: z.2.blocks, by
      intro i hi
      rcases List.mem_cons.1 hi with h | h
      · rw [h]; exact (mem_Icc.1 (mem_sigma.1 hz).1).1
      · exact z.2.blocks_pos h, by
      rw [List.sum_cons, z.2.blocks_sum]
      have := (mem_Icc.1 (mem_sigma.1 hz).1).2
      omega⟩ : Composition M)) ?_ ?_ ?_
  · intro z hz
    have := (mem_filter.1 (mem_sigma.1 hz).2).2
    exact mem_filter.2 ⟨mem_univ _, this⟩
  · rintro ⟨j, c⟩ hz ⟨j', c'⟩ hz' h
    have h' : j :: c.blocks = j' :: c'.blocks := congrArg Composition.blocks h
    obtain ⟨rfl, h2⟩ := List.cons.inj h'
    rw [Composition.ext h2]
  · intro c hc
    have hQ := (mem_filter.1 hc).2
    obtain ⟨bl, bp, bs⟩ := c
    rcases bl with _ | ⟨j, t⟩
    · simp at bs; omega
    · have hj : 0 < j := bp (by simp)
      have hs : j + t.sum = M := by simpa using bs
      refine ⟨⟨j, ⟨t, fun {i} hi => bp (by simp [hi]), by omega⟩⟩, ?_, rfl⟩
      exact mem_sigma.2 ⟨mem_Icc.2 ⟨hj, by dsimp only; omega⟩, mem_filter.2 ⟨mem_univ _, hQ⟩⟩

def f (h M : ℕ) : ℕ := (univ.filter fun c : Composition M => ∀ p ∈ c.blocks, p < h).card

lemma f_zero (h : ℕ) : f h 0 = 1 := by
  unfold f
  rw [filter_true_of_mem]
  · rw [card_univ, composition_card]; rfl
  · intro c _ p hp
    have := c.blocks_sum
    have h1 := c.blocks_pos hp
    have := List.single_le_sum (l := c.blocks) (by simp) p hp
    omega

lemma f_rec (h M : ℕ) (hM : 0 < M) : f h M = ∑ j ∈ Icc 1 M, if j < h then f h (M - j) else 0 := by
  unfold f
  rw [cards M hM (fun l => ∀ p ∈ l, p < h)]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · congr 1
    ext c
    simp [hj]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro c _ hc
    exact hj (hc j (by simp))

lemma a_eq (n : ℕ) : OMA.S_oeis_a066351.a n = ∑ h ∈ Icc 1 (2*n+1), f h (2*n+1-h) := by
  unfold OMA.S_oeis_a066351.a
  rw [cards (2*n+1) (by omega) (fun l => ∀ p ∈ l.tail, p < l.headI)]
  rfl

lemma icc1 {E : Type*} [AddCommMonoid E] (g : ℕ → E) (n : ℕ) : ∑ k ∈ Icc 1 n, g k = ∑ k ∈ range n, g (k+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

lemma f_two (h M : ℕ) (hh : 2 ≤ h) (hM : 1 ≤ M) :
    f h (M+1) + (if h ≤ M+1 then f h (M+1-h) else 0) = 2 * f h M := by
  have e1 := f_rec h (M+1) (by omega)
  have e2 := f_rec h M hM
  rw [icc1, sum_range_succ'] at e1
  rw [icc1] at e2
  simp only [zero_add, Nat.add_sub_cancel] at e1
  rw [if_pos (by omega)] at e1
  have key : ∑ k ∈ range M, (if k + 1 + 1 < h then f h (M + 1 - (k+1+1)) else 0) +
      (if h ≤ M+1 then f h (M+1-h) else 0) = ∑ k ∈ range M, (if k + 1 < h then f h (M - (k+1)) else 0) := by
    by_cases hc : h ≤ M+1
    · rw [if_pos hc]
      have hmem : h - 2 ∈ range M := mem_range.2 (by omega)
      rw [← add_sum_erase _ _ hmem, ← add_sum_erase (range M) (fun k => if k + 1 < h then f h (M - (k+1)) else 0) hmem,
        if_neg (by omega), if_pos (by omega), show M - (h-2+1) = M+1-h by omega]
      have : ∑ k ∈ (range M).erase (h-2), (if k + 1 + 1 < h then f h (M + 1 - (k+1+1)) else 0) =
          ∑ k ∈ (range M).erase (h-2), (if k + 1 < h then f h (M - (k+1)) else 0) := by
        refine sum_congr rfl fun k hk => ?_
        have := ne_of_mem_erase hk
        rw [show M + 1 - (k+1+1) = M - (k+1) by omega]
        by_cases h1 : k + 1 + 1 < h
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
      rw [this]; ring
    · rw [if_neg hc, add_zero]
      refine sum_congr rfl fun k hk => ?_
      have := mem_range.1 hk
      rw [if_pos (by omega), if_pos (by omega), show M + 1 - (k+1+1) = M - (k+1) by omega]
  omega

/-! ### the normalised counts -/

noncomputable def u (h M : ℕ) : ℝ := f h M * 2 / 2 ^ M

lemma u_nonneg (h M : ℕ) : 0 ≤ u h M := by unfold u; positivity
lemma u_zero (h : ℕ) : u h 0 = 2 := by unfold u; rw [f_zero]; norm_num
lemma u_one (h : ℕ) (hh : 2 ≤ h) : u h 1 = 1 := by
  have : f h 1 = 1 := by rw [f_rec h 1 one_pos]; simp [f_zero]; omega
  unfold u; rw [this]; norm_num

lemma u_rec (h M : ℕ) (hh : 2 ≤ h) (hM : 1 ≤ M) :
    u h (M+1) = u h M - (if h ≤ M+1 then u h (M+1-h) / 2 ^ h else 0) := by
  have e := f_two h M hh hM
  have e' : (f h (M+1) : ℝ) + (if h ≤ M+1 then (f h (M+1-h) : ℝ) else 0) = 2 * f h M := by
    have := congrArg (fun n : ℕ => (n : ℝ)) e
    push_cast at this
    exact this
  unfold u
  by_cases hc : h ≤ M+1
  · rw [if_pos hc] at e' ⊢
    have hp : (2:ℝ) ^ (M+1) = 2 ^ (M+1-h) * 2 ^ h := by rw [← pow_add]; congr 1; omega
    have e3 : (f h (M+1-h) : ℝ) * 2 / 2 ^ (M+1-h) / 2 ^ h = f h (M+1-h) * 2 / 2 ^ (M+1) := by
      rw [hp, div_div]
    rw [e3, pow_succ]
    field_simp
    linarith
  · rw [if_neg hc] at e' ⊢
    rw [pow_succ]
    field_simp
    linarith

lemma u_step (h M : ℕ) (hh : 2 ≤ h) : u h (M+1) ≤ u h M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [u_zero, u_one h hh]; norm_num
  · rw [u_rec h M hh hM]
    have : 0 ≤ (if h ≤ M+1 then u h (M+1-h) / 2 ^ h else 0) := by
      split_ifs
      · exact div_nonneg (u_nonneg _ _) (by positivity)
      · exact le_rfl
    linarith

lemma u_anti (h : ℕ) (hh : 2 ≤ h) : Antitone (u h) := antitone_nat_of_succ_le fun M => u_step h M hh

lemma u_le_two (h M : ℕ) (hh : 2 ≤ h) : u h M ≤ 2 := by
  have := u_anti h hh (Nat.zero_le M)
  rwa [u_zero] at this

/-- sharp upper bound -/
lemma u_upper (h d : ℕ) (hh : 2 ≤ h) : u h (h - 1 + d) ≤ Real.exp (-(d / 2 ^ h)) := by
  induction d with
  | zero =>
    have := u_anti h hh (show 1 ≤ h - 1 + 0 by omega)
    rw [u_one h hh] at this
    simpa using this
  | succ d ih =>
    have e := u_rec h (h-1+d) hh (by omega)
    rw [if_pos (by omega)] at e
    have hm := u_anti h hh (show h-1+d+1-h ≤ h-1+d by omega)
    have h2 : (0:ℝ) < 2 ^ h := by positivity
    have : u h (h-1+d+1) ≤ u h (h-1+d) * (1 - 1 / 2 ^ h) := by
      rw [e]
      have := div_le_div_of_nonneg_right hm h2.le
      calc _ ≤ u h (h-1+d) - u h (h-1+d) / 2 ^ h := by linarith
        _ = _ := by ring
    have hexp : 1 - 1 / (2:ℝ) ^ h ≤ Real.exp (-(1 / 2 ^ h)) := by
      have := Real.add_one_le_exp (-(1 / (2:ℝ) ^ h)); linarith
    calc u h (h - 1 + (d+1)) ≤ u h (h-1+d) * (1 - 1 / 2 ^ h) := this
      _ ≤ u h (h-1+d) * Real.exp (-(1 / 2 ^ h)) := mul_le_mul_of_nonneg_left hexp (u_nonneg _ _)
      _ ≤ Real.exp (-(d / 2 ^ h)) * Real.exp (-(1 / 2 ^ h)) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring

/-- crude bound valid always -/
lemma u_bound (h M : ℕ) (hh : 2 ≤ h) : u h M ≤ 2 * Real.exp (-(((M:ℝ) - h) / 2 ^ h)) := by
  have h2 : (0:ℝ) < 2 ^ h := by positivity
  rcases Nat.lt_or_ge M h with hM | hM
  · have : (M:ℝ) < h := by exact_mod_cast hM
    have h1 : 1 ≤ Real.exp (-(((M:ℝ) - h) / 2 ^ h)) := by
      apply Real.one_le_exp
      rw [← neg_div]; exact div_nonneg (by linarith) h2.le
    have := u_le_two h M hh
    linarith
  · have h1 := u_upper h (M - (h-1)) hh
    rw [show h - 1 + (M - (h-1)) = M by omega] at h1
    have h3 : (M:ℝ) - h ≤ ((M - (h-1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; linarith
    have h4 : Real.exp (-(((M - (h-1) : ℕ) : ℝ) / 2 ^ h)) ≤ Real.exp (-(((M:ℝ) - h) / 2 ^ h)) := by
      apply Real.exp_le_exp.2
      have := div_le_div_of_nonneg_right h3 h2.le
      linarith
    have := Real.exp_pos (-(((M:ℝ) - h) / 2 ^ h))
    linarith

/-- one step lower ratio -/
lemma u_ratio (h : ℕ) (hh : 4 ≤ h) (hs : (h:ℝ) / 2 ^ h ≤ 1 / 4) (M : ℕ) (hM : 1 ≤ M) :
    (1 - 2 / 2 ^ h) * u h M ≤ u h (M+1) := by
  have h2 : (0:ℝ) < 2 ^ h := by positivity
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    rw [u_rec h M (by omega) hM]
    set ρ : ℝ := 1 - 2 / 2 ^ h with hρ
    have hρ0 : 0 ≤ ρ := by
      rw [hρ, sub_nonneg, div_le_one h2]
      calc (2:ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ h := pow_le_pow_right₀ (by norm_num) (by omega)
    by_cases hc : h ≤ M + 1
    · rw [if_pos hc]
      have hmain : u h (M+1-h) ≤ 2 * u h M := by
        rcases Nat.lt_or_ge M h with hlt | hge
        · have hMe : M = h - 1 := by omega
          have h1 : u h M = 1 := by
            -- all of u_1,…,u_{h-1} equal one
            have : ∀ k, 1 ≤ k → k ≤ h - 1 → u h k = 1 := by
              intro k hk1
              induction k, hk1 using Nat.le_induction with
              | base => intro _; exact u_one h (by omega)
              | succ k hk1 ihk =>
                intro hk2
                rw [u_rec h k (by omega) hk1, if_neg (by omega), sub_zero]
                exact ihk (by omega)
            exact this M hM (by omega)
          rw [h1, show M+1-h = 0 by omega, u_zero]; norm_num
        · have hchain : ∀ d, d ≤ h - 1 → ρ ^ d * u h (M+1-h) ≤ u h (M+1-h+d) := by
            intro d
            induction d with
            | zero => intro _; simp
            | succ d ihd =>
              intro hd
              have i1 := ihd (by omega)
              have i2 := ih (M+1-h+d) (by omega) (by omega)
              calc ρ ^ (d+1) * u h (M+1-h) = ρ * (ρ ^ d * u h (M+1-h)) := by rw [pow_succ]; ring
                _ ≤ ρ * u h (M+1-h+d) := mul_le_mul_of_nonneg_left i1 hρ0
                _ ≤ _ := i2
          have hch := hchain (h-1) le_rfl
          rw [show M+1-h+(h-1) = M by omega] at hch
          have hb : (1:ℝ)/2 ≤ ρ ^ (h-1) := by
            have := one_add_mul_le_pow (a := -(2 / 2 ^ h : ℝ)) (by
              have : (2:ℝ) / 2 ^ h ≤ 1 := by linarith
              linarith) (h-1)
            have e : (1 + -(2 / 2 ^ h : ℝ)) = ρ := by rw [hρ]; ring
            rw [e] at this
            have hc1 : ((h-1 : ℕ) : ℝ) ≤ h := by exact_mod_cast Nat.sub_le h 1
            have : ((h-1 : ℕ) : ℝ) * (2 / 2 ^ h) ≤ 1/2 := by
              calc ((h-1 : ℕ) : ℝ) * (2 / 2 ^ h) ≤ h * (2 / 2 ^ h) :=
                    mul_le_mul_of_nonneg_right hc1 (by positivity)
                _ = 2 * (h / 2 ^ h) := by ring
                _ ≤ _ := by linarith
            linarith
          have := mul_le_mul_of_nonneg_right hb (u_nonneg h (M+1-h))
          linarith
      have := div_le_div_of_nonneg_right hmain h2.le
      calc (1 - 2 / 2 ^ h) * u h M = u h M - 2 * u h M / 2 ^ h := by ring
        _ ≤ _ := by linarith
    · rw [if_neg hc, sub_zero]
      have : ρ ≤ 1 := by rw [hρ]; have : 0 ≤ (2:ℝ) / 2 ^ h := by positivity
                         linarith
      exact mul_le_of_le_one_left (u_nonneg _ _) this

/-- sharp lower bound -/
lemma u_lower (h : ℕ) (hh : 4 ≤ h) (hs : (h:ℝ) / 2 ^ h ≤ 1 / 8) (d : ℕ) :
    (1 - 2 / 2 ^ h) * Real.exp (-(d * ((1 / 2 ^ h) / (1 - 4 * (h / 2 ^ h))))) ≤ u h (h + d) := by
  have h2 : (0:ℝ) < 2 ^ h := by positivity
  set ε : ℝ := 1 / 2 ^ h with hε
  have hε0 : 0 < ε := by positivity
  set κ : ℝ := (h:ℝ) / 2 ^ h with hκ
  have hκε : κ = h * ε := by rw [hκ, hε]; ring
  have hh4 : (4:ℝ) ≤ h := by exact_mod_cast hh
  have hεκ : 4 * ε ≤ κ := by rw [hκε]; exact mul_le_mul_of_nonneg_right hh4 hε0.le
  have hρe : (1 - 2 / 2 ^ h : ℝ) = 1 - 2 * ε := by rw [hε]; ring
  induction d with
  | zero =>
    have h1 := u_ratio h hh (by linarith) (h-1) (by omega)
    have h3 := u_ratio h hh (by linarith)
    have hone : u h (h-1) = 1 := by
      have : ∀ k, 1 ≤ k → k ≤ h - 1 → u h k = 1 := by
        intro k hk1
        induction k, hk1 using Nat.le_induction with
        | base => intro _; exact u_one h (by omega)
        | succ k hk1 ihk =>
          intro hk2
          rw [u_rec h k (by omega) hk1, if_neg (by omega), sub_zero]
          exact ihk (by omega)
      exact this _ (by omega) le_rfl
    rw [hone, show h - 1 + 1 = h by omega] at h1
    simpa using h1
  | succ d ih =>
    have e := u_rec h (h+d) (by omega) (by omega)
    rw [if_pos (by omega)] at e
    -- ratio over h-1 steps
    set ρ : ℝ := 1 - 2 / 2 ^ h with hρ
    have hρ0 : 0 ≤ ρ := by rw [hρe]; linarith
    have hchain : ∀ k, k ≤ h - 1 → ρ ^ k * u h (h+d+1-h) ≤ u h (h+d+1-h+k) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ihk =>
        intro hk
        have i1 := ihk (by omega)
        have i2 := u_ratio h hh (by linarith) (h+d+1-h+k) (by omega)
        calc ρ ^ (k+1) * u h (h+d+1-h) = ρ * (ρ ^ k * u h (h+d+1-h)) := by rw [pow_succ]; ring
          _ ≤ ρ * u h (h+d+1-h+k) := mul_le_mul_of_nonneg_left i1 hρ0
          _ ≤ _ := i2
    have hch := hchain (h-1) le_rfl
    rw [show h+d+1-h+(h-1) = h+d by omega] at hch
    have hb : 1 - 2 * κ ≤ ρ ^ (h-1) := by
      have := one_add_mul_le_pow (a := -(2 * ε)) (by linarith) (h-1)
      rw [show (1 + -(2 * ε)) = ρ by rw [hρe]; ring] at this
      have hc1 : ((h-1 : ℕ) : ℝ) ≤ h := by exact_mod_cast Nat.sub_le h 1
      have : ((h-1 : ℕ) : ℝ) * (2 * ε) ≤ 2 * κ := by
        rw [hκε]
        calc ((h-1 : ℕ) : ℝ) * (2 * ε) ≤ h * (2 * ε) := mul_le_mul_of_nonneg_right hc1 (by positivity)
          _ = _ := by ring
      linarith
    have hA : (1 - 2 * κ) * u h (h+d+1-h) ≤ u h (h+d) :=
      (mul_le_mul_of_nonneg_right hb (u_nonneg _ _)).trans hch
    have hk1 : 0 < 1 - 2 * κ := by linarith
    have hk2 : 0 < 1 - 4 * κ := by linarith
    set y : ℝ := ε / (1 - 2 * κ) with hy
    have hy0 : 0 ≤ y := by positivity
    have hy1 : y < 1 := by rw [hy, div_lt_one hk1]; linarith
    have hstep : u h (h+d) * (1 - y) ≤ u h (h+d+1) := by
      rw [e]
      have : u h (h+d+1-h) ≤ u h (h+d) / (1 - 2 * κ) := by rw [le_div_iff₀ hk1]; linarith
      have h5 : u h (h+d+1-h) / 2 ^ h ≤ u h (h+d) * y := by
        calc u h (h+d+1-h) / 2 ^ h = u h (h+d+1-h) * ε := by rw [hε]; ring
          _ ≤ u h (h+d) / (1 - 2 * κ) * ε := mul_le_mul_of_nonneg_right this hε0.le
          _ = _ := by rw [hy]; ring
      linarith
    have hexp : Real.exp (-(ε / (1 - 4 * κ))) ≤ 1 - y := by
      have h6 : y / (1 - y) ≤ ε / (1 - 4 * κ) := by
        rw [div_le_div_iff₀ (by linarith) hk2, hy]
        have : ε / (1 - 2 * κ) * (1 - 4 * κ) ≤ ε * (1 - ε / (1 - 2 * κ)) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hk1]
          have : ε * (1 - ε / (1 - 2 * κ)) * (1 - 2 * κ) = ε * ((1 - 2 * κ) - ε) := by field_simp
          rw [this]
          exact mul_le_mul_of_nonneg_left (by linarith) hε0.le
        exact this
      have h7 : 1 / (1 - y) ≤ Real.exp (y / (1 - y)) := by
        have := Real.add_one_le_exp (y / (1 - y))
        have e2 : y / (1 - y) + 1 = 1 / (1 - y) := by
          have : 1 - y ≠ 0 := by linarith
          field_simp; ring
        linarith
      have h8 := h7.trans (Real.exp_le_exp.2 h6)
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith), ← one_div]
      exact h8
    calc ρ * Real.exp (-((d+1 : ℕ) * (ε / (1 - 4 * κ))))
        = (ρ * Real.exp (-(d * (ε / (1 - 4 * κ))))) * Real.exp (-(ε / (1 - 4 * κ))) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
      _ ≤ u h (h+d) * Real.exp (-(ε / (1 - 4 * κ))) := mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ ≤ u h (h+d) * (1 - y) := mul_le_mul_of_nonneg_left hexp (u_nonneg _ _)
      _ ≤ u h (h+d+1) := hstep


/-! ### the scaling limit -/

/-- the term function on the positive reals -/
noncomputable def G (y : ℝ) : ℝ := y * Real.exp (-y)

lemma G_le (y : ℝ) (hy : 0 < y) : G y ≤ 2 / y := by
  unfold G
  have h := Real.quadratic_le_exp_of_nonneg hy.le
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hy]
  nlinarith

lemma G_nonneg (y : ℝ) (hy : 0 < y) : 0 ≤ G y := mul_nonneg hy.le (Real.exp_pos _).le

lemma zp (i : ℤ) : ((2:ℝ) ^ (-i) ≤ (1/2) ^ i.natAbs ∨ ((2:ℝ) ^ i = (1/2) ^ i.natAbs ∧ i < 0)) := by
  rcases lt_or_ge i 0 with h | h
  · right
    refine ⟨?_, h⟩
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(n:ℤ) := ⟨i.natAbs, by omega⟩
    rw [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, one_div, inv_pow]
  · left
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n:ℤ) := ⟨i.natAbs, by omega⟩
    rw [zpow_neg, zpow_natCast, Int.natAbs_natCast, one_div, inv_pow]

lemma summ : Summable (fun i : ℤ => ((1:ℝ)/2) ^ i.natAbs) := by
  have hs : Summable (fun n : ℕ => ((1:ℝ)/2) ^ n) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using hs
  · simpa using hs

noncomputable def nn (x : ℝ) (j : ℕ) : ℕ := ⌊x * 2 ^ j⌋₊
noncomputable def NN (x : ℝ) (j : ℕ) : ℕ := 2 * nn x j + 1

lemma NN_close (x : ℝ) (hx : 0 ≤ x) (j : ℕ) : |(NN x j : ℝ) - x * 2 ^ (j+1)| ≤ 1 := by
  have h0 : 0 ≤ x * 2 ^ j := by positivity
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (x * 2 ^ j)
  unfold NN nn
  push_cast
  rw [pow_succ, abs_le]
  constructor <;> linarith

lemma NN_lim (x : ℝ) (hx : 0 ≤ x) : Tendsto (fun j => (NN x j : ℝ) / 2 ^ (j+1)) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hz : Tendsto (fun j : ℕ => 1 / (2:ℝ) ^ (j+1)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
    refine this.congr fun j => ?_
    simp
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hz
  have h2 : (0:ℝ) < 2 ^ (j+1) := by positivity
  rw [Real.norm_eq_abs, show (NN x j : ℝ) / 2 ^ (j+1) - x = ((NN x j : ℝ) - x * 2 ^ (j+1)) / 2 ^ (j+1) by
    field_simp, abs_div, abs_of_pos h2]
  exact div_le_div_of_nonneg_right (NN_close x hx j) h2.le

/-- one summand, indexed by `h` -/
noncomputable def tt (N h : ℕ) : ℝ := (1/2) * ((N:ℝ) / 2 ^ h) * u h (N - h)

/-- summand, indexed by the offset -/
noncomputable def gg (x : ℝ) (j : ℕ) (i : ℤ) : ℝ :=
  if 1 ≤ i + (j+1) ∧ i + (j+1) ≤ NN x j then tt (NN x j) (i + (j+1)).toNat else 0

lemma tot (x : ℝ) (j : ℕ) : ∑' i, gg x j i =
    (NN x j : ℝ) * (∑ h ∈ Icc 1 (NN x j), (f h (NN x j - h) : ℝ)) / 2 ^ (NN x j) := by
  set N := NN x j with hN
  have hinj : Function.Injective (fun h : ℕ => (h:ℤ) - (j+1)) := by intro a b h; simp at h; exact h
  have hsupp : Function.support (gg x j) ⊆ Set.range (fun h : ℕ => (h:ℤ) - (j+1)) := by
    intro i hi
    have : 1 ≤ i + (j+1) := by
      by_contra hc
      apply hi
      unfold gg
      rw [if_neg (fun h => hc h.1)]
    exact ⟨(i + (j+1)).toNat, by simp only; omega⟩
  rw [← hinj.tsum_eq hsupp, tsum_eq_sum (s := Icc 1 N)]
  · rw [mul_sum, sum_div]
    refine sum_congr rfl fun h hh => ?_
    obtain ⟨h1, h2⟩ := mem_Icc.1 hh
    unfold gg
    rw [if_pos ⟨by omega, by rw [← hN]; omega⟩, show ((h:ℤ) - (j+1) + (j+1)).toNat = h by omega, ← hN]
    unfold tt u
    have hp : (2:ℝ) ^ N = 2 ^ h * 2 ^ (N - h) := by rw [← pow_add]; congr 1; omega
    rw [hp]
    field_simp
  · intro h hh
    unfold gg
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hh (mem_Icc.2 ⟨by omega, by rw [← hN] at h2; omega⟩)

lemma two_h (h : ℕ) (hh : 1 ≤ h) : 2 * (h:ℝ) / 2 ^ h ≤ 1 := by
  rw [div_le_one (by positivity)]
  have : 2 * h ≤ 2 ^ h := by
    induction h, hh using Nat.le_induction with
    | base => norm_num
    | succ h hh ih => rw [pow_succ]; omega
  exact_mod_cast this

lemma pow_conv (j : ℕ) (i : ℤ) (h : 0 ≤ i + (j+1)) :
    (2:ℝ) ^ (i + (j+1)).toNat = 2 ^ (j+1) * (2:ℝ) ^ i := by
  rw [← zpow_natCast, Int.toNat_of_nonneg h, zpow_add₀ (by norm_num), mul_comm]
  congr 1

lemma gg_bound (x : ℝ) (hx1 : 1 ≤ x) (hx2 : x ≤ 2) (j : ℕ) (i : ℤ) :
    ‖gg x j i‖ ≤ 12 * (1/2) ^ i.natAbs := by
  unfold gg
  split_ifs with hc
  swap
  · rw [norm_zero]; positivity
  obtain ⟨hc1, hc2⟩ := hc
  set h := (i + (j+1)).toNat with hh
  set N := NN x j with hN
  have hh1 : 1 ≤ h := by omega
  have hhN : h ≤ N := by omega
  have h2 : (0:ℝ) < 2 ^ h := by positivity
  have hcl := abs_le.1 (NN_close x (by linarith) j)
  rw [← hN] at hcl
  have hJ : (2:ℝ) ≤ 2 ^ (j+1) := by
    calc (2:ℝ) = 2 ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  set J := (2:ℝ) ^ (j+1) with hJd
  have hN1 : J / 2 ≤ N := by nlinarith
  have hN2 : (N:ℝ) ≤ 3 * J := by nlinarith
  have hconv := pow_conv j i (by omega)
  rw [← hh, ← hJd] at hconv
  have hzp : (0:ℝ) < 2 ^ i := by positivity
  have hJ0 : 0 < J := by linarith
  have hN0 : (0:ℝ) < N := by linarith
  have hy : (N:ℝ) / 2 ^ h ≤ 3 * (2:ℝ) ^ (-i) := by
    rw [hconv, zpow_neg, div_le_iff₀ (by positivity)]
    calc (N:ℝ) ≤ 3 * J := hN2
      _ = 3 * ((2:ℝ) ^ i)⁻¹ * (J * 2 ^ i) := by field_simp
  have hy' : 2 / ((N:ℝ) / 2 ^ h) ≤ 4 * (2:ℝ) ^ i := by
    rw [hconv, div_div_eq_mul_div, div_le_iff₀ hN0]
    nlinarith
  have hun := u_nonneg h (N - h)
  have htt : 0 ≤ tt N h := by unfold tt; positivity
  rw [Real.norm_of_nonneg htt]
  have hN3 : 3 ≤ N := by
    have : 1 ≤ nn x j := by
      unfold nn
      rw [Nat.one_le_floor_iff]
      have : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    rw [hN]; unfold NN; omega
  rcases Nat.lt_or_ge h 2 with hlt | hge
  · have h1 : h = 1 := by omega
    have : u h (N - h) = 0 := by
      rw [h1]
      have : f 1 (N - 1) = 0 := by
        rw [f_rec 1 (N-1) (by omega)]
        refine sum_eq_zero fun k hk => ?_
        have := (mem_Icc.1 hk).1
        rw [if_neg (by omega)]
      unfold u; rw [this]; simp
    unfold tt
    rw [this, mul_zero]; positivity
  · rcases zp i with hz | ⟨hz, _⟩
    · have hu2 := u_le_two h (N-h) hge
      unfold tt
      have hp0 : (0:ℝ) ≤ (1/2 : ℝ) ^ i.natAbs := by positivity
      calc 1/2 * ((N:ℝ) / 2 ^ h) * u h (N-h) ≤ 1/2 * ((N:ℝ) / 2 ^ h) * 2 :=
            mul_le_mul_of_nonneg_left hu2 (by positivity)
        _ = (N:ℝ) / 2 ^ h := by ring
        _ ≤ 3 * (2:ℝ) ^ (-i) := hy
        _ ≤ 3 * (1/2) ^ i.natAbs := by linarith
        _ ≤ _ := by linarith
    · have hub := u_bound h (N-h) hge
      set y := (N:ℝ) / 2 ^ h with hyd
      have hy0 : 0 < y := by positivity
      have hexp : Real.exp (-((((N - h : ℕ) : ℝ) - h) / 2 ^ h)) ≤ Real.exp 1 * Real.exp (-y) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        have := two_h h hh1
        rw [Nat.cast_sub hhN]
        have e : -(((N:ℝ) - h - h) / 2 ^ h) = 2 * h / 2 ^ h + -y := by rw [hyd]; ring
        rw [e]; linarith
      have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
      have hG := (G_le y hy0).trans hy'
      unfold tt
      calc 1/2 * y * u h (N-h) ≤ 1/2 * y * (2 * (Real.exp 1 * Real.exp (-y))) := by
            refine mul_le_mul_of_nonneg_left (hub.trans ?_) (by positivity)
            linarith
        _ = Real.exp 1 * G y := by unfold G; ring
        _ ≤ 3 * (4 * (2:ℝ) ^ i) := mul_le_mul he3 hG (G_nonneg y hy0) (by norm_num)
        _ = _ := by rw [hz]; ring

lemma gg_lim (x : ℝ) (hx1 : 1 ≤ x) (i : ℤ) :
    Tendsto (fun j => gg x j i) atTop (𝓝 ((1/2) * G (x * (2:ℝ) ^ (-i)))) := by
  set z := x * (2:ℝ) ^ (-i) with hz
  have hz0 : 0 < z := by positivity
  set H : ℕ → ℕ := fun j => (i + (j+1)).toNat with hH
  have hHt : Tendsto H atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ⟨b + i.natAbs, fun j hj => ?_⟩
    simp only [hH]; omega
  have hge : ∀ᶠ j : ℕ in atTop, 0 ≤ i + (j+1) := by
    filter_upwards [eventually_ge_atTop i.natAbs] with j hj
    omega
  have hy : Tendsto (fun j => (NN x j : ℝ) / 2 ^ (H j)) atTop (𝓝 z) := by
    have := (NN_lim x (by linarith)).mul_const ((2:ℝ) ^ (-i))
    refine this.congr' ?_
    filter_upwards [hge] with j hj
    have hc := pow_conv j i hj
    simp only [hH]
    rw [hc, zpow_neg]
    have : (0:ℝ) < 2 ^ i := by positivity
    field_simp
  have hκ0 : Tendsto (fun h : ℕ => (h:ℝ) / 2 ^ h) atTop (𝓝 0) := by
    have := tendsto_pow_const_div_const_pow_of_one_lt 1 (r := (2:ℝ)) (by norm_num)
    simpa using this
  have hκ := hκ0.comp hHt
  have hε0 : Tendsto (fun h : ℕ => 1 / (2:ℝ) ^ h) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)
    refine this.congr fun j => by simp
  have hε := hε0.comp hHt
  simp only [Function.comp_def] at hκ hε
  -- N ≥ 2h eventually
  have hbig : ∀ᶠ j in atTop, 2 * H j + 1 ≤ NN x j := by
    have h1 := hκ.const_mul 2
    rw [mul_zero] at h1
    have h2 := (h1.add hε)
    rw [add_zero] at h2
    filter_upwards [h2.eventually (gt_mem_nhds (half_pos hz0)), hy.eventually (lt_mem_nhds (half_lt_self hz0))]
      with j a b
    have hp : (0:ℝ) < 2 ^ H j := by positivity
    have : (2 * (H j : ℝ) + 1) / 2 ^ H j < (NN x j : ℝ) / 2 ^ H j := by
      calc (2 * (H j : ℝ) + 1) / 2 ^ H j = 2 * ((H j : ℝ) / 2 ^ H j) + 1 / 2 ^ H j := by ring
        _ < _ := a.trans b
    rw [div_lt_div_iff_of_pos_right hp] at this
    have h3 : 2 * H j + 1 < NN x j := by exact_mod_cast this
    exact h3.le
  -- upper and lower envelopes
  have hup : Tendsto (fun j => Real.exp (-((NN x j : ℝ) / 2 ^ H j - 2 * ((H j : ℝ) / 2 ^ H j) + 1 / 2 ^ H j)))
      atTop (𝓝 (Real.exp (-z))) := by
    have := ((hy.sub (hκ.const_mul 2)).add hε).neg
    rw [mul_zero, sub_zero, add_zero] at this
    exact (Real.continuous_exp.tendsto _).comp this
  have hlo : Tendsto (fun j => (1 - 2 * (1 / 2 ^ H j)) * Real.exp (-(((NN x j : ℝ) / 2 ^ H j -
      2 * ((H j : ℝ) / 2 ^ H j)) / (1 - 4 * ((H j : ℝ) / 2 ^ H j))))) atTop (𝓝 (Real.exp (-z))) := by
    have a1 := (hε.const_mul 2).const_sub 1
    have a2 := (hκ.const_mul 4).const_sub 1
    have a3 := (hy.sub (hκ.const_mul 2)).div a2 (by norm_num)
    have a4 := a1.mul ((Real.continuous_exp.tendsto _).comp a3.neg)
    simpa using a4
  have hu : Tendsto (fun j => u (H j) (NN x j - H j)) atTop (𝓝 (Real.exp (-z))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
    · filter_upwards [hbig, hHt.eventually_ge_atTop 4,
        hκ.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num))] with j h1 h2 h3
      have := u_lower (H j) h2 h3.le (NN x j - 2 * H j)
      rw [show H j + (NN x j - 2 * H j) = NN x j - H j by omega, Nat.cast_sub (by omega)] at this
      refine le_trans (le_of_eq ?_) this
      push_cast
      congr 1
      · ring
      · congr 1; ring
    · filter_upwards [hbig, hHt.eventually_ge_atTop 2] with j h1 h2
      have := u_upper (H j) (NN x j - 2 * H j + 1) h2
      rw [show H j - 1 + (NN x j - 2 * H j + 1) = NN x j - H j by omega] at this
      refine this.trans (le_of_eq ?_)
      push_cast
      rw [Nat.cast_sub (by omega)]
      push_cast
      congr 1; ring
  have hfin := (hy.const_mul (1/2)).mul hu
  have e : (1/2) * G z = 1/2 * z * Real.exp (-z) := by unfold G; ring
  rw [e]
  refine hfin.congr' ?_
  filter_upwards [hbig, hHt.eventually_ge_atTop 1] with j h1 h2
  unfold gg tt
  simp only [hH] at h1 h2 ⊢
  rw [if_pos ⟨by omega, by omega⟩]

/-- limit along the subsequence -/
lemma sub_lim (x : ℝ) (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    Tendsto (fun j => ∑' i, gg x j i) atTop (𝓝 (∑' i : ℤ, (1/2) * G (x * (2:ℝ) ^ (-i)))) :=
  tendsto_tsum_of_dominated_convergence (summ.mul_left 12) (gg_lim x hx1)
    (Eventually.of_forall fun j i => gg_bound x hx1 hx2 j i)

lemma nn_tendsto (x : ℝ) (hx1 : 1 ≤ x) : Tendsto (nn x) atTop atTop := by
  refine tendsto_atTop_mono (f := id) (fun j => ?_) tendsto_id
  unfold nn
  apply Nat.le_floor
  have h : (j:ℝ) ≤ 2 ^ j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
  have : (0:ℝ) < 2 ^ j := by positivity
  simp only [id]
  nlinarith

lemma const (c : ℝ) (hc : 0 < c)
    (H : Tendsto (fun n : ℕ => (OMA.S_oeis_a066351.a n : ℝ) / (c * (4 : ℝ) ^ n / (n : ℝ))) atTop (𝓝 1))
    (x : ℝ) (hx1 : 1 ≤ x) (hx2 : x ≤ 2) : ∑' i : ℤ, G (x * (2:ℝ) ^ (-i)) = 2 * c := by
  have h1 := (H.comp (nn_tendsto x hx1)).const_mul c
  have hi : Tendsto (fun n : ℕ => 1 + 1/2 * (1 / (n:ℝ))) atTop (𝓝 (1 + 1/2 * 0)) :=
    (tendsto_one_div_atTop_nhds_zero_nat.const_mul _).const_add 1
  have h2 := h1.mul (hi.comp (nn_tendsto x hx1))
  have h3 := sub_lim x hx1 hx2
  have h4 : Tendsto (fun j => ∑' i, gg x j i) atTop (𝓝 (c * 1 * (1 + 1/2 * 0))) := by
    refine h2.congr' ?_
    filter_upwards [(nn_tendsto x hx1).eventually_gt_atTop 0] with j hj
    simp only [Function.comp]
    rw [tot]
    have ha := a_eq (nn x j)
    have ha' : (OMA.S_oeis_a066351.a (nn x j) : ℝ) = ∑ h ∈ Icc 1 (NN x j), (f h (NN x j - h) : ℝ) := by
      rw [ha]; push_cast; rfl
    rw [← ha']
    have hn : (0:ℝ) < nn x j := by exact_mod_cast hj
    have hp : (2:ℝ) ^ (NN x j) = 2 * 4 ^ (nn x j) := by
      unfold NN; rw [pow_succ, pow_mul]; norm_num; ring
    have hN : (NN x j : ℝ) = 2 * nn x j + 1 := by unfold NN; push_cast; ring
    rw [hp, hN]
    field_simp
    try ring
  have := tendsto_nhds_unique h3 h4
  rw [tsum_mul_left] at this
  linarith

/-! ### the Mellin argument -/

open Complex MeasureTheory in
lemma contra (C : ℝ) (h : ∀ x : ℝ, 1 ≤ x → x ≤ 2 → ∑' i : ℤ, G (x * (2:ℝ) ^ (-i)) = C) : False := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set s : ℂ := 1 + (2 * π / Real.log 2 : ℝ) * I with hs
  have hsre : s.re = 1 := by
    rw [hs, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  have hsim : s.im = 2 * π / Real.log 2 := by
    rw [hs, Complex.add_im, Complex.one_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rw [hsre]; norm_num)
  rw [Complex.Gamma_eq_integral (by rw [hsre]; norm_num), Complex.GammaIntegral_eq_mellin,
    mellin_eq_fourier, Real.fourier_real_eq_integral_exp_smul] at hΓ
  set k : ℝ → ℂ := fun u => cexp (((-2 * π * u * (s.im / (2 * π)) : ℝ) : ℂ) * I) •
    (Real.exp (-s.re * u) • ((Real.exp (-Real.exp (-u)) : ℝ) : ℂ)) with hk
  set K : ℝ → ℂ := fun v => k (Real.log 2 * (v - 1)) with hK
  have hKint : ∫ v, K v ≠ 0 := by
    have e1 : ∫ v, K v = ∫ v, k (Real.log 2 * v) := integral_sub_right_eq_self (fun v => k (Real.log 2 * v)) 1
    have e2 : ∫ v, k (Real.log 2 * v) = |(Real.log 2)⁻¹| • ∫ u, k u := Measure.integral_comp_mul_left k _
    rw [e1, e2]
    exact smul_ne_zero (by positivity) hΓ
  have hKi : Integrable K := by
    by_contra hc
    exact hKint (integral_undef hc)
  have hKv : ∀ (v : ℝ) (n : ℤ), K (v + n) = cexp (((-2 * π * v : ℝ) : ℂ) * I) *
      ((G ((2:ℝ) ^ (1 - v) * (2:ℝ) ^ (-n)) : ℝ) : ℂ) := by
    intro v n
    have e0 : Real.exp (-(Real.log 2 * (v + n - 1))) = (2:ℝ) ^ (1 - v) * (2:ℝ) ^ (-n) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num), Real.rpow_def_of_pos (by norm_num)]
      congr 1; push_cast; ring
    have e1 : cexp (((-2 * π * (Real.log 2 * (v + n - 1)) * (s.im / (2 * π)) : ℝ) : ℂ) * I) =
        cexp (((-2 * π * v : ℝ) : ℂ) * I) := by
      rw [hsim, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨1 - n, ?_⟩
      have : (-2 * π * (Real.log 2 * (v + n - 1)) * (2 * π / Real.log 2 / (2 * π)) : ℝ) =
          -2 * π * v + (1 - n) * (2 * π) := by
        have := Real.pi_pos
        field_simp; ring
      rw [this]; push_cast; ring
    simp only [hK, hk]
    rw [e1, hsre, neg_one_mul, e0, smul_eq_mul, Complex.real_smul]
    unfold G
    push_cast; ring
  have hx : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → 1 ≤ (2:ℝ) ^ (1 - v) ∧ (2:ℝ) ^ (1 - v) ≤ 2 := by
    intro v h0 h1
    constructor
    · exact Real.one_le_rpow (by norm_num) (by linarith)
    · calc (2:ℝ) ^ (1 - v) ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
  have hGb : ∀ x : ℝ, 1 ≤ x → x ≤ 2 → ∀ n : ℤ, 0 ≤ G (x * (2:ℝ) ^ (-n)) ∧
      G (x * (2:ℝ) ^ (-n)) ≤ 2 * (1/2) ^ n.natAbs := by
    intro x h1 h2 n
    have hp : (0:ℝ) < 2 ^ (-n) := by positivity
    have hy : 0 < x * (2:ℝ) ^ (-n) := by positivity
    refine ⟨G_nonneg _ hy, ?_⟩
    rcases zp n with hz | ⟨hz, _⟩
    · have : G (x * (2:ℝ) ^ (-n)) ≤ x * (2:ℝ) ^ (-n) := by
        unfold G
        exact mul_le_of_le_one_right hy.le (Real.exp_le_one_iff.2 (by linarith))
      nlinarith
    · refine (G_le _ hy).trans ?_
      rw [← hz, div_le_iff₀ hy, zpow_neg]
      have : (0:ℝ) < 2 ^ n := by positivity
      have e : 2 * (2:ℝ) ^ n * (x * ((2:ℝ) ^ n)⁻¹) = 2 * x := by field_simp
      rw [e]; linarith
  have hsum : ∀ x : ℝ, 1 ≤ x → x ≤ 2 → HasSum (fun n : ℤ => G (x * (2:ℝ) ^ (-n))) C := by
    intro x h1 h2
    have : Summable (fun n : ℤ => G (x * (2:ℝ) ^ (-n))) :=
      Summable.of_nonneg_of_le (fun n => (hGb x h1 h2 n).1) (fun n => (hGb x h1 h2 n).2) (summ.mul_left 2)
    rw [← h x h1 h2]
    exact this.hasSum
  have H1 := hKi.hasSum_intervalIntegral_comp_add_int
  have H2 : HasSum (fun n : ℤ => ∫ v in (0:ℝ)..1, K (v + n))
      (∫ v in (0:ℝ)..1, cexp (((-2 * π * v : ℝ) : ℂ) * I) * (C : ℂ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => 2 * (1/2) ^ n.natAbs) ?_ ?_ ?_ ?_ ?_
    · intro n
      exact (hKi.comp_add_right (n:ℝ)).aestronglyMeasurable.restrict
    · intro n
      refine Eventually.of_forall fun v hv => ?_
      rw [Set.uIoc_of_le zero_le_one] at hv
      obtain ⟨x1, x2⟩ := hx v hv.1.le hv.2
      rw [hKv, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (hGb _ x1 x2 n).1]
      exact (hGb _ x1 x2 n).2
    · exact Eventually.of_forall fun v _ => summ.mul_left 2
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun v hv => ?_
      rw [Set.uIoc_of_le zero_le_one] at hv
      obtain ⟨x1, x2⟩ := hx v hv.1.le hv.2
      have := (Complex.hasSum_ofReal.2 (hsum _ x1 x2)).mul_left (cexp (((-2 * π * v : ℝ) : ℂ) * I))
      have e : (fun n : ℤ => K (v + n)) = fun n : ℤ => cexp (((-2 * π * v : ℝ) : ℂ) * I) *
          ((G ((2:ℝ) ^ (1 - v) * (2:ℝ) ^ (-n)) : ℝ) : ℂ) := funext fun n => hKv v n
      rw [e]; exact this
  have H3 : ∫ v in (0:ℝ)..1, cexp (((-2 * π * v : ℝ) : ℂ) * I) * (C : ℂ) = 0 := by
    rw [intervalIntegral.integral_mul_const]
    have hc : (-2 * π * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
    have e : ∀ v : ℝ, cexp (((-2 * π * v : ℝ) : ℂ) * I) = cexp ((-2 * π * I) * v) := by
      intro v; congr 1; push_cast; ring
    simp only [e]
    rw [integral_exp_mul_complex hc]
    have : cexp (-2 * π * I * ((1:ℝ):ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨-1, by push_cast; ring⟩
    rw [this]; simp
  rw [H3] at H2
  exact hKint (H1.unique H2)

end Osc

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a066351.main) := by
  rintro ⟨c, h1, _, H⟩
  exact Osc.contra (2 * c) (fun x hx1 hx2 => Osc.const c (by linarith) H x hx1 hx2)
