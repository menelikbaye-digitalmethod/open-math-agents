import OMAStatements.S_oeis_a322210
open Finset Nat
namespace OMA.P_oeis_a322210

open OMA.S_oeis_a322210

/-- Explicit bivariate series `F m = ∑_{r, s ≥ 0} C(r + s, s) * x^(m*r) * y^(m*s)`. -/
private noncomputable def F (m : ℕ) : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun a =>
    PowerSeries.mk fun b =>
      if m ∣ a ∧ m ∣ b then ((choose (a / m + b / m) (b / m) : ℕ) : ℚ) else 0

private lemma factor_mul_F (m : ℕ) (hm : 1 ≤ m) :
    (1 - (PowerSeries.X ^ m + PowerSeries.C (PowerSeries.X ^ m))) * F m = 1 := by
  apply PowerSeries.ext; intro a
  apply PowerSeries.ext; intro b
  rw [sub_mul, one_mul, add_mul, map_sub, map_add, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_C_mul, map_sub, map_add, PowerSeries.coeff_X_pow_mul']
  have h1 : PowerSeries.coeff b (PowerSeries.coeff a (1 : PowerSeries (PowerSeries ℚ))) =
      if a = 0 ∧ b = 0 then 1 else 0 := by
    rw [PowerSeries.coeff_one]
    by_cases ha : a = 0
    · subst ha; simp [PowerSeries.coeff_one]
    · simp [ha]
  rw [h1]
  -- Simplify each of the 3 terms on the LHS!
  have hF : ∀ u v, PowerSeries.coeff v (PowerSeries.coeff u (F m)) =
      if m ∣ u ∧ m ∣ v then ((choose (u / m + v / m) (v / m) : ℕ) : ℚ) else 0 := by
    intro u v; simp [F]
  have hT1 : PowerSeries.coeff b (if m ≤ a then PowerSeries.coeff (a - m) (F m) else 0) =
      if m ≤ a ∧ m ∣ a ∧ m ∣ b then ((choose ((a - m) / m + b / m) (b / m) : ℕ) : ℚ) else 0 := by
    by_cases hma : m ≤ a
    · simp only [hma, if_true, true_and, hF]
      have hdvd : m ∣ (a - m) ↔ m ∣ a := by
        constructor
        · intro ⟨c, hc⟩; exact ⟨c + 1, by rw [mul_succ]; omega⟩
        · intro ⟨c, hc⟩
          rcases c with _ | c
          · omega
          · exact ⟨c, by rw [mul_succ] at hc; omega⟩
      by_cases hda : m ∣ a <;> by_cases hdb : m ∣ b <;> simp [hdvd, hda, hdb]
    · simp [hma]
  have hT2 : (if m ≤ b then PowerSeries.coeff (b - m) (PowerSeries.coeff a (F m)) else 0) =
      if m ≤ b ∧ m ∣ a ∧ m ∣ b then ((choose (a / m + (b - m) / m) ((b - m) / m) : ℕ) : ℚ) else 0 := by
    by_cases hmb : m ≤ b
    · simp only [hmb, if_true, true_and, hF]
      have hdvd : m ∣ (b - m) ↔ m ∣ b := by
        constructor
        · intro ⟨c, hc⟩; exact ⟨c + 1, by rw [mul_succ]; omega⟩
        · intro ⟨c, hc⟩
          rcases c with _ | c
          · omega
          · exact ⟨c, by rw [mul_succ] at hc; omega⟩
      by_cases hda : m ∣ a <;> by_cases hdb : m ∣ b <;> simp [hdvd, hda, hdb]
    · simp [hmb]
  rw [hF, hT1, hT2]
  by_cases hd : m ∣ a ∧ m ∣ b
  · rcases hd with ⟨⟨r, rfl⟩, ⟨s, rfl⟩⟩
    have hm0 : 0 < m := by omega
    have hmr : (m * r) / m = r := mul_div_right r hm0
    have hms : (m * s) / m = s := mul_div_right s hm0
    have hda : m ∣ m * r := dvd_mul_right m r
    have hdb : m ∣ m * s := dvd_mul_right m s
    cases r with
    | zero =>
        cases s with
        | zero =>
            simp [show ¬ (m ≤ 0) by omega]
        | succ s =>
            have hmb : m ≤ m * (s + 1) := by nlinarith
            have hsub : (m * (s + 1) - m) / m = s := by
              rw [show m * (s + 1) - m = m * s by ring_nf; omega]
              exact mul_div_right s hm0
            simp [hdb, hms, hmb, hsub, show ¬ (m ≤ 0) by omega, show m * (s + 1) ≠ 0 by nlinarith]
    | succ r =>
        cases s with
        | zero =>
            have hma : m ≤ m * (r + 1) := by nlinarith
            have hsub : (m * (r + 1) - m) / m = r := by
              rw [show m * (r + 1) - m = m * r by ring_nf; omega]
              exact mul_div_right r hm0
            simp [hda, hmr, hma, hsub, show ¬ (m ≤ 0) by omega, show m * (r + 1) ≠ 0 by nlinarith]
        | succ s =>
            have hma : m ≤ m * (r + 1) := by nlinarith
            have hmb : m ≤ m * (s + 1) := by nlinarith
            have hsubr : (m * (r + 1) - m) / m = r := by
              rw [show m * (r + 1) - m = m * r by ring_nf; omega]
              exact mul_div_right r hm0
            have hsubs : (m * (s + 1) - m) / m = s := by
              rw [show m * (s + 1) - m = m * s by ring_nf; omega]
              exact mul_div_right s hm0
            have hne : ¬ (m * (r + 1) = 0 ∧ m * (s + 1) = 0) := by intro h; nlinarith [h.1]
            simp only [hda, hdb, hma, hmb, hmr, hms, hsubr, hsubs, and_self, if_true, if_neg hne]
            have hpas : choose (r + 1 + (s + 1)) (s + 1) =
                choose (r + (s + 1)) (s + 1) + choose (r + 1 + s) s := by
              rw [show r + 1 + (s + 1) = (r + s + 1) + 1 by omega,
                  show r + (s + 1) = r + s + 1 by omega,
                  show r + 1 + s = r + s + 1 by omega, choose_succ_succ]
              ring
            have hpasQ : ((choose (r + 1 + (s + 1)) (s + 1) : ℕ) : ℚ) =
                ((choose (r + (s + 1)) (s + 1) : ℕ) : ℚ) + ((choose (r + 1 + s) s : ℕ) : ℚ) := by
              exact_mod_cast hpas
            linarith
  · have hne : ¬ (a = 0 ∧ b = 0) := by
      intro ⟨ha, hb⟩; subst ha; subst hb; exact hd ⟨dvd_zero m, dvd_zero m⟩
    simp [hd, hne]

private lemma inv_eq_F (m : ℕ) (hm : 1 ≤ m) :
    Ring.inverse (1 - (PowerSeries.X ^ m + PowerSeries.C (PowerSeries.X ^ m)) : PowerSeries (PowerSeries ℚ)) = F m := by
  let u : PowerSeries (PowerSeries ℚ) := 1 - (PowerSeries.X ^ m + PowerSeries.C (PowerSeries.X ^ m))
  have hmul : u * F m = 1 := factor_mul_F m hm
  have hunit : IsUnit u := isUnit_iff_exists_inv.mpr ⟨F m, hmul⟩
  have h1 : u * Ring.inverse u = 1 := Ring.mul_inverse_cancel u hunit
  have hsub : u * (Ring.inverse u - F m) = 0 := by rw [mul_sub, h1, hmul, sub_self]
  exact sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hsub)

/-- Coefficient formula for `P_trunc N`:
`[x^a y^b] P_trunc N = ∑_{α, β : Fin N → ℕ, ∑ (i+1)*α i = a, ∑ (i+1)*β i = b} ∏ i, C(α i + β i, β i)`. -/
private lemma coeff_P_trunc (N a b : ℕ) :
    PowerSeries.coeff b (PowerSeries.coeff a (P_trunc N)) =
      ((∑ α ∈ Fintype.piFinset (fun _ : Fin N => range (a + 1)),
        ∑ β ∈ Fintype.piFinset (fun _ : Fin N => range (b + 1)),
          if (∑ i : Fin N, (i.1 + 1) * α i) = a ∧ (∑ i : Fin N, (i.1 + 1) * β i) = b then
            ∏ i : Fin N, choose (α i + β i) (β i)
          else 0 : ℕ) : ℚ) := by
  induction N generalizing a b with
  | zero =>
      simp only [P_trunc, Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), prod_empty]
      have h1 : PowerSeries.coeff b (PowerSeries.coeff a (1 : PowerSeries (PowerSeries ℚ))) =
          if a = 0 ∧ b = 0 then 1 else 0 := by
        rw [PowerSeries.coeff_one]
        by_cases ha : a = 0
        · subst ha; simp [PowerSeries.coeff_one]
        · simp [ha]
      rw [h1]
      have hpi : ∀ M, (Fintype.piFinset (fun _ : Fin 0 => range (M + 1))) = {Fin.elim0} := by
        intro M; ext f
        simp only [Fintype.mem_piFinset, mem_singleton]
        exact ⟨fun _ => Subsingleton.elim f Fin.elim0, fun _ i => i.elim0⟩
      rw [hpi a, hpi b]
      simp only [sum_singleton, univ_eq_empty, sum_empty, prod_empty]
      by_cases h : a = 0 ∧ b = 0 <;> simp [h, eq_comm]
  | succ N ih =>
      have hprod : P_trunc (N + 1) = P_trunc N * F (N + 1) := by
        rw [P_trunc, P_trunc, show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
              ext x; simp only [mem_Icc, mem_insert]; omega,
            prod_insert (by simp), mul_comm, inv_eq_F (N + 1) (by omega)]
      rw [hprod, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a1 a2 => PowerSeries.coeff a1 (P_trunc N) * PowerSeries.coeff a2 (F (N + 1))) a,
          map_sum]
      -- Expand coeff b of each product, apply IH, and reindex (a1, b1, r, s) ↔ (Fin (N+1) → ℕ) × (Fin (N+1) → ℕ)!
      have hstep : ∀ a1 ∈ range (a + 1),
          PowerSeries.coeff b (PowerSeries.coeff a1 (P_trunc N) * PowerSeries.coeff (a - a1) (F (N + 1))) =
          ((∑ r ∈ range (a + 1), ∑ s ∈ range (b + 1),
            if a1 + (N + 1) * r = a ∧ (N + 1) * s ≤ b then
              (∑ α ∈ Fintype.piFinset (fun _ : Fin N => range (a1 + 1)),
               ∑ β ∈ Fintype.piFinset (fun _ : Fin N => range (b - (N + 1) * s + 1)),
                 if (∑ i : Fin N, (i.1 + 1) * α i) = a1 ∧ (∑ i : Fin N, (i.1 + 1) * β i) = b - (N + 1) * s then
                   (∏ i : Fin N, choose (α i + β i) (β i)) * choose (r + s) s
                 else 0)
            else 0 : ℕ) : ℚ) := by
        intro a1 ha1
        have ha1_le : a1 ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun b1 b2 => PowerSeries.coeff b1 (PowerSeries.coeff a1 (P_trunc N)) *
                PowerSeries.coeff b2 (PowerSeries.coeff (a - a1) (F (N + 1)))) b]
        -- Simplify F (N + 1) coeff: nonzero iff (N + 1) ∣ (a - a1) and (N + 1) ∣ (b - b1)!
        push_cast
        have hsum_s :
            ∑ b1 ∈ range (b + 1),
              PowerSeries.coeff b1 (PowerSeries.coeff a1 (P_trunc N)) *
                PowerSeries.coeff (b - b1) (PowerSeries.coeff (a - a1) (F (N + 1))) =
            ∑ r ∈ range (a + 1), ∑ s ∈ range (b + 1),
              if a1 + (N + 1) * r = a ∧ (N + 1) * s ≤ b then
                PowerSeries.coeff (b - (N + 1) * s) (PowerSeries.coeff a1 (P_trunc N)) *
                  ((choose (r + s) s : ℕ) : ℚ)
              else 0 := by
          by_cases hd : (N + 1) ∣ (a - a1)
          · rcases hd with ⟨r0, hr0⟩
            have hr0_le : r0 ≤ (N + 1) * r0 := Nat.le_mul_of_pos_left r0 (Nat.succ_pos N)
            have hr0_lt : r0 ∈ range (a + 1) := mem_range.mpr (by omega)
            have hr0_eq : a1 + (N + 1) * r0 = a := by omega
            symm
            rw [sum_eq_single r0]
            · -- Now match ∑ s ∈ range (b+1) where (N+1)*s ≤ b with ∑ b1 ∈ range (b+1)!
              rw [← sum_filter]
              have hbij :
                  ∑ s ∈ (range (b + 1)).filter (fun s => a1 + (N + 1) * r0 = a ∧ (N + 1) * s ≤ b),
                    PowerSeries.coeff (b - (N + 1) * s) (PowerSeries.coeff a1 (P_trunc N)) *
                      ((choose (r0 + s) s : ℕ) : ℚ) =
                  ∑ b1 ∈ (range (b + 1)).filter (fun b1 => (N + 1) ∣ (b - b1)),
                    PowerSeries.coeff b1 (PowerSeries.coeff a1 (P_trunc N)) *
                      PowerSeries.coeff (b - b1) (PowerSeries.coeff (a - a1) (F (N + 1))) := by
                refine sum_nbij (fun s => b - (N + 1) * s) ?_ ?_ ?_ ?_
                · intro s hs
                  simp only [mem_filter, mem_range] at hs ⊢
                  refine ⟨by omega, ⟨s, by omega⟩⟩
                · intro s1 hs1 s2 hs2 heq
                  simp only [mem_coe, mem_filter, mem_range] at hs1 hs2
                  dsimp only at heq
                  have hmul : (N + 1) * s1 = (N + 1) * s2 := by omega
                  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos N) hmul
                · intro b1 hb1
                  simp only [mem_coe, mem_filter, mem_range] at hb1
                  rcases hb1.2 with ⟨s, hs⟩
                  have hs_le : s ≤ (N + 1) * s := Nat.le_mul_of_pos_left s (Nat.succ_pos N)
                  refine ⟨s, mem_coe.mpr (mem_filter.mpr
                    ⟨mem_range.mpr (by omega), hr0_eq, by omega⟩), ?_⟩
                  dsimp only; omega
                · intro s hs
                  simp only [mem_filter, mem_range] at hs
                  have hsub : b - (b - (N + 1) * s) = (N + 1) * s := by omega
                  have hda : (N + 1) ∣ (a - a1) := ⟨r0, hr0⟩
                  have hdb : (N + 1) ∣ ((N + 1) * s) := dvd_mul_right _ _
                  have hdiv1 : (a - a1) / (N + 1) = r0 := by rw [hr0]; exact mul_div_right r0 (succ_pos N)
                  have hdiv2 : ((N + 1) * s) / (N + 1) = s := mul_div_right s (succ_pos N)
                  rw [hsub]
                  simp only [F, PowerSeries.coeff_mk, hda, hdb, and_self, if_true, hdiv1, hdiv2]
              rw [hbij]
              apply sum_subset (filter_subset _ _)
              intro b1 hb1_mem hb1
              simp only [mem_filter, not_and] at hb1
              have hnd : ¬ ((N + 1) ∣ (b - b1)) := hb1 hb1_mem
              simp [F, hnd]
            · intro r _ hne
              apply sum_eq_zero; intro s _
              rw [if_neg]; intro h; apply hne
              have : (N + 1) * r = (N + 1) * r0 := by omega
              exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos N) this
            · intro h; exact absurd hr0_lt h
          · symm
            have hL0 : ∑ r ∈ range (a + 1), ∑ s ∈ range (b + 1),
                (if a1 + (N + 1) * r = a ∧ (N + 1) * s ≤ b then
                  PowerSeries.coeff (b - (N + 1) * s) (PowerSeries.coeff a1 (P_trunc N)) *
                    ((choose (r + s) s : ℕ) : ℚ)
                else 0) = 0 := by
              apply sum_eq_zero; intro r _
              apply sum_eq_zero; intro s _
              rw [if_neg]; intro h; exact hd ⟨r, by omega⟩
            have hR0 : ∑ b1 ∈ range (b + 1),
                PowerSeries.coeff b1 (PowerSeries.coeff a1 (P_trunc N)) *
                  PowerSeries.coeff (b - b1) (PowerSeries.coeff (a - a1) (F (N + 1))) = 0 := by
              apply sum_eq_zero; intro b1 _
              simp [F, hd]
            rw [hL0, hR0]
        rw [hsum_s]
        apply sum_congr rfl; intro r _
        apply sum_congr rfl; intro s _
        split_ifs with hcond
        · rw [ih a1 (b - (N + 1) * s)]
          push_cast
          rw [sum_mul]
          apply sum_congr rfl; intro α _
          rw [sum_mul]
          apply sum_congr rfl; intro β _
          split_ifs <;> ring
        · rfl
      rw [sum_congr rfl hstep]
      -- Now cast to ℕ and prove the Finset sum equality!
      norm_cast
      -- Match LHS and RHS by splitting α : Fin (N+1) → ℕ into (α.init, α.last) and β into (β.init, β.last)!
      -- Wait: let's prove this cleanly using `Fin.snoc` / `Fin.init` bijection!
      have hcast_eq :
          ∑ a1 ∈ range (a + 1),
            ∑ r ∈ range (a + 1), ∑ s ∈ range (b + 1),
              (if a1 + (N + 1) * r = a ∧ (N + 1) * s ≤ b then
                ∑ α ∈ Fintype.piFinset (fun _ : Fin N => range (a1 + 1)),
                ∑ β ∈ Fintype.piFinset (fun _ : Fin N => range (b - (N + 1) * s + 1)),
                  if (∑ i : Fin N, (i.1 + 1) * α i) = a1 ∧ (∑ i : Fin N, (i.1 + 1) * β i) = b - (N + 1) * s then
                    (∏ i : Fin N, choose (α i + β i) (β i)) * choose (r + s) s
                  else 0
              else 0) =
          ∑ α ∈ Fintype.piFinset (fun _ : Fin (N + 1) => range (a + 1)),
          ∑ β ∈ Fintype.piFinset (fun _ : Fin (N + 1) => range (b + 1)),
            if (∑ i : Fin (N + 1), (i.1 + 1) * α i) = a ∧ (∑ i : Fin (N + 1), (i.1 + 1) * β i) = b then
              ∏ i : Fin (N + 1), choose (α i + β i) (β i)
            else 0 := by
        -- Rewrite RHS by splitting Fin (N+1) → ℕ into (Fin N → ℕ) × ℕ via Fin.snoc!
        -- First simplify LHS: for each (r, s), only a1 = a - (N+1)*r contributes!
        have hLHS1 :
            ∑ a1 ∈ range (a + 1),
              ∑ r ∈ range (a + 1), ∑ s ∈ range (b + 1),
                (if a1 + (N + 1) * r = a ∧ (N + 1) * s ≤ b then
                  ∑ α ∈ Fintype.piFinset (fun _ : Fin N => range (a1 + 1)),
                  ∑ β ∈ Fintype.piFinset (fun _ : Fin N => range (b - (N + 1) * s + 1)),
                    if (∑ i : Fin N, (i.1 + 1) * α i) = a1 ∧ (∑ i : Fin N, (i.1 + 1) * β i) = b - (N + 1) * s then
                      (∏ i : Fin N, choose (α i + β i) (β i)) * choose (r + s) s
                    else 0
                else 0) =
            ∑ r ∈ range (a + 1), ∑ s ∈ range (b + 1),
              ∑ α ∈ Fintype.piFinset (fun _ : Fin N => range (a + 1)),
              ∑ β ∈ Fintype.piFinset (fun _ : Fin N => range (b + 1)),
                if (∑ i : Fin N, (i.1 + 1) * α i) + (N + 1) * r = a ∧
                   (∑ i : Fin N, (i.1 + 1) * β i) + (N + 1) * s = b then
                  (∏ i : Fin N, choose (α i + β i) (β i)) * choose (r + s) s
                else 0 := by
          rw [sum_comm]
          apply sum_congr rfl; intro r _
          rw [sum_comm]
          apply sum_congr rfl; intro s _
          by_cases hcond : (N + 1) * r ≤ a ∧ (N + 1) * s ≤ b
          · rcases hcond with ⟨hr, hs⟩
            rw [sum_eq_single (a - (N + 1) * r)]
            · rw [if_pos ⟨by omega, hs⟩]
              -- Extend α from range (a - (N+1)*r + 1) to range (a + 1), and β from range (b - (N+1)*s + 1) to range (b + 1)!
              have hsubA : Fintype.piFinset (fun _ : Fin N => range (a - (N + 1) * r + 1)) ⊆
                  Fintype.piFinset (fun _ : Fin N => range (a + 1)) := by
                intro α hα
                simp only [Fintype.mem_piFinset, mem_range] at hα ⊢
                intro i; have := hα i; omega
              have hsubB : Fintype.piFinset (fun _ : Fin N => range (b - (N + 1) * s + 1)) ⊆
                  Fintype.piFinset (fun _ : Fin N => range (b + 1)) := by
                intro β hβ
                simp only [Fintype.mem_piFinset, mem_range] at hβ ⊢
                intro i; have := hβ i; omega
              rw [sum_subset hsubA]
              · apply sum_congr rfl; intro α _
                rw [sum_subset hsubB]
                · apply sum_congr rfl; intro β _
                  by_cases h1 : (∑ i : Fin N, (i.1 + 1) * α i) = a - (N + 1) * r ∧
                      (∑ i : Fin N, (i.1 + 1) * β i) = b - (N + 1) * s
                  · rw [if_pos h1, if_pos ⟨by omega, by omega⟩]
                  · rw [if_neg h1, if_neg (by intro h2; exact h1 ⟨by omega, by omega⟩)]
                · intro β _ hβ
                  rw [if_neg]; intro h2
                  apply hβ; simp only [Fintype.mem_piFinset, mem_range]
                  intro i
                  have hle : (i.1 + 1) * β i ≤ ∑ j : Fin N, (j.1 + 1) * β j :=
                    single_le_sum (f := fun j : Fin N => (j.1 + 1) * β j)
                      (fun j _ => zero_le _) (mem_univ i)
                  have : β i ≤ (i.1 + 1) * β i := Nat.le_mul_of_pos_left _ (Nat.succ_pos i.1)
                  omega
              · intro α _ hα
                apply sum_eq_zero; intro β _
                rw [if_neg]; intro h2
                apply hα; simp only [Fintype.mem_piFinset, mem_range]
                intro i
                have hle : (i.1 + 1) * α i ≤ ∑ j : Fin N, (j.1 + 1) * α j :=
                  single_le_sum (f := fun j : Fin N => (j.1 + 1) * α j)
                    (fun j _ => zero_le _) (mem_univ i)
                have : α i ≤ (i.1 + 1) * α i := Nat.le_mul_of_pos_left _ (Nat.succ_pos i.1)
                omega
            · intro a1 _ hne; rw [if_neg]; intro h; exact hne (by omega)
            · intro h; exact absurd (mem_range.mpr (by omega)) h
          · have hL0 : ∑ a1 ∈ range (a + 1),
                (if a1 + (N + 1) * r = a ∧ (N + 1) * s ≤ b then
                  ∑ α ∈ Fintype.piFinset (fun _ : Fin N => range (a1 + 1)),
                  ∑ β ∈ Fintype.piFinset (fun _ : Fin N => range (b - (N + 1) * s + 1)),
                    if (∑ i : Fin N, (i.1 + 1) * α i) = a1 ∧ (∑ i : Fin N, (i.1 + 1) * β i) = b - (N + 1) * s then
                      (∏ i : Fin N, choose (α i + β i) (β i)) * choose (r + s) s
                    else 0
                else 0) = 0 := by
              apply sum_eq_zero; intro a1 _
              rw [if_neg]; intro h; exact hcond ⟨by omega, h.2⟩
            have hR0 : ∑ α ∈ Fintype.piFinset (fun _ : Fin N => range (a + 1)),
                ∑ β ∈ Fintype.piFinset (fun _ : Fin N => range (b + 1)),
                  (if (∑ i : Fin N, (i.1 + 1) * α i) + (N + 1) * r = a ∧
                      (∑ i : Fin N, (i.1 + 1) * β i) + (N + 1) * s = b then
                    (∏ i : Fin N, choose (α i + β i) (β i)) * choose (r + s) s
                  else 0) = 0 := by
              apply sum_eq_zero; intro α _
              apply sum_eq_zero; intro β _
              rw [if_neg]; intro h; exact hcond ⟨by omega, by omega⟩
            rw [hL0, hR0]
        rw [hLHS1]
        -- Now reindex (r, α) ↔ snocNat α r and (s, β) ↔ snocNat β s!
        let snocNat : (Fin N → ℕ) → ℕ → (Fin (N + 1) → ℕ) := fun f x => Fin.snoc f x
        have hsnoc : ∀ (M : ℕ) (f : (Fin (N + 1) → ℕ) → ℕ),
            ∑ r ∈ range (M + 1),
              ∑ α ∈ Fintype.piFinset (fun _ : Fin N => range (M + 1)),
                f (snocNat α r) =
            ∑ γ ∈ Fintype.piFinset (fun _ : Fin (N + 1) => range (M + 1)), f γ := by
          intro M f
          rw [← sum_product']
          refine sum_nbij (fun p => snocNat p.2 p.1) ?_ ?_ ?_ ?_
          · intro p hp
            simp only [mem_product, Fintype.mem_piFinset, mem_range] at hp ⊢
            intro i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [snocNat, hp.1]
            · simp [snocNat, hp.2 j]
          · intro p1 _ p2 _ heq
            dsimp only [snocNat] at heq
            have h1 : p1.1 = p2.1 := by
              have := congrFun heq (Fin.last N); simpa using this
            have h2 : p1.2 = p2.2 := by
              ext j; have := congrFun heq j.castSucc; simpa using this
            exact Prod.ext h1 h2
          · intro γ hγ
            simp only [mem_coe, Fintype.mem_piFinset, mem_range] at hγ
            refine ⟨(γ (Fin.last N), Fin.init γ), ?_, ?_⟩
            · simp only [mem_coe, mem_product, Fintype.mem_piFinset, mem_range]
              exact ⟨hγ (Fin.last N), fun j => hγ j.castSucc⟩
            · dsimp only [snocNat]; exact Fin.snoc_init_self γ
          · intro _ _; rfl
        -- Swap s and α in LHS, then apply hsnoc twice!
        calc ∑ r ∈ range (a + 1), ∑ s ∈ range (b + 1),
              ∑ α ∈ Fintype.piFinset (fun _ : Fin N => range (a + 1)),
              ∑ β ∈ Fintype.piFinset (fun _ : Fin N => range (b + 1)),
                (if (∑ i : Fin N, (i.1 + 1) * α i) + (N + 1) * r = a ∧
                    (∑ i : Fin N, (i.1 + 1) * β i) + (N + 1) * s = b then
                  (∏ i : Fin N, choose (α i + β i) (β i)) * choose (r + s) s
                else 0)
            = ∑ r ∈ range (a + 1),
              ∑ α ∈ Fintype.piFinset (fun _ : Fin N => range (a + 1)),
              ∑ s ∈ range (b + 1),
              ∑ β ∈ Fintype.piFinset (fun _ : Fin N => range (b + 1)),
                (if (∑ i : Fin (N + 1), (i.1 + 1) * snocNat α r i) = a ∧
                    (∑ i : Fin (N + 1), (i.1 + 1) * snocNat β s i) = b then
                  ∏ i : Fin (N + 1), choose (snocNat α r i + snocNat β s i) (snocNat β s i)
                else 0) := by
                apply sum_congr rfl; intro r _
                rw [sum_comm]
                apply sum_congr rfl; intro α _
                apply sum_congr rfl; intro s _
                apply sum_congr rfl; intro β _
                have hs1 : (∑ i : Fin (N + 1), (i.1 + 1) * snocNat α r i) =
                    (∑ i : Fin N, (i.1 + 1) * α i) + (N + 1) * r := by
                  rw [Fin.sum_univ_castSucc]
                  simp only [snocNat, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
                have hs2 : (∑ i : Fin (N + 1), (i.1 + 1) * snocNat β s i) =
                    (∑ i : Fin N, (i.1 + 1) * β i) + (N + 1) * s := by
                  rw [Fin.sum_univ_castSucc]
                  simp only [snocNat, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
                have hp : (∏ i : Fin (N + 1),
                    choose (snocNat α r i + snocNat β s i) (snocNat β s i)) =
                    (∏ i : Fin N, choose (α i + β i) (β i)) * choose (r + s) s := by
                  rw [Fin.prod_univ_castSucc]
                  simp only [snocNat, Fin.snoc_castSucc, Fin.snoc_last]
                rw [hs1, hs2, hp]
          _ = ∑ γ ∈ Fintype.piFinset (fun _ : Fin (N + 1) => range (a + 1)),
              ∑ δ ∈ Fintype.piFinset (fun _ : Fin (N + 1) => range (b + 1)),
                (if (∑ i : Fin (N + 1), (i.1 + 1) * γ i) = a ∧
                    (∑ i : Fin (N + 1), (i.1 + 1) * δ i) = b then
                  ∏ i : Fin (N + 1), choose (γ i + δ i) (δ i)
                else 0) := by
                rw [← hsnoc a (fun γ => ∑ δ ∈ Fintype.piFinset (fun _ : Fin (N + 1) => range (b + 1)),
                  if (∑ i : Fin (N + 1), (i.1 + 1) * γ i) = a ∧ (∑ i : Fin (N + 1), (i.1 + 1) * δ i) = b then
                    ∏ i : Fin (N + 1), choose (γ i + δ i) (δ i)
                  else 0)]
                apply sum_congr rfl; intro r _
                apply sum_congr rfl; intro α _
                exact hsnoc b (fun δ =>
                  if (∑ i : Fin (N + 1), (i.1 + 1) * snocNat α r i) = a ∧
                     (∑ i : Fin (N + 1), (i.1 + 1) * δ i) = b then
                    ∏ i : Fin (N + 1), choose (snocNat α r i + δ i) (δ i)
                  else 0)
      exact hcast_eq

/-- Bijection between multiplicity functions `r : Fin n → ℕ` with `∑ (i+1) * r i = n`
and `Nat.Partition n`. -/
private def partOfMult (n : ℕ) (r : Fin n → ℕ) (hr : (∑ i : Fin n, (i.1 + 1) * r i) = n) :
    Nat.Partition n where
  parts := ∑ i : Fin n, Multiset.replicate (r i) (i.1 + 1)
  parts_pos := by
    intro m hm
    rw [Multiset.mem_sum] at hm
    rcases hm with ⟨i, _, hi⟩
    rw [Multiset.mem_replicate] at hi
    omega
  parts_sum := by
    rw [Multiset.sum_sum]
    simp only [Multiset.sum_replicate, smul_eq_mul]
    rw [sum_congr rfl fun i _ => mul_comm (r i) (i.1 + 1)]
    exact hr

private lemma partOfMult_count (n : ℕ) (r : Fin n → ℕ)
    (hr : (∑ i : Fin n, (i.1 + 1) * r i) = n) (j : Fin n) :
    (partOfMult n r hr).parts.count (j.1 + 1) = r j := by
  simp only [partOfMult, Multiset.count_sum', Multiset.count_replicate]
  rw [sum_eq_single j]
  · simp
  · intro i _ hne
    rw [if_neg]; intro h
    apply hne; ext; omega
  · intro h; exact absurd (mem_univ j) h

private lemma partition_mult_sum (n : ℕ) (p : Nat.Partition n) :
    (∑ i : Fin n, (i.1 + 1) * p.parts.count (i.1 + 1)) = n := by
  have hparts_le : ∀ m ∈ p.parts, 1 ≤ m ∧ m ≤ n := by
    intro m hm
    refine ⟨p.parts_pos hm, ?_⟩
    have hle := Multiset.le_sum_of_mem hm
    rw [p.parts_sum] at hle
    exact hle
  have hms : p.parts = ∑ i : Fin n, Multiset.replicate (p.parts.count (i.1 + 1)) (i.1 + 1) := by
    ext m
    rw [Multiset.count_sum']
    simp only [Multiset.count_replicate]
    by_cases hm : 1 ≤ m ∧ m ≤ n
    · let j : Fin n := ⟨m - 1, by omega⟩
      rw [sum_eq_single j]
      · simp [j, show m - 1 + 1 = m by omega]
      · intro i _ hne
        rw [if_neg]; intro h; apply hne; ext; dsimp [j]; omega
      · intro h; exact absurd (mem_univ j) h
    · have hzero : p.parts.count m = 0 := Multiset.count_eq_zero.mpr (fun hmem => hm (hparts_le m hmem))
      rw [hzero]
      symm
      apply sum_eq_zero; intro i _
      rw [if_neg]; intro h; exact hm ⟨by omega, by omega⟩
  have hsum := congrArg Multiset.sum hms
  rw [p.parts_sum, Multiset.sum_sum] at hsum
  simp only [Multiset.sum_replicate, smul_eq_mul] at hsum
  rw [sum_congr rfl fun i _ => mul_comm (p.parts.count (i.1 + 1)) (i.1 + 1)] at hsum
  exact hsum.symm

end OMA.P_oeis_a322210

theorem OMA.solution : type_of% @OMA.S_oeis_a322210.main := by
  intro n k hk
  rw [OMA.S_oeis_a322210.T_sq, show n - k + k = n by omega, OMA.P_oeis_a322210.coeff_P_trunc]
  congr 1
  -- Biject {(α, β) : ∑ (i+1)*α i = n - k, ∑ (i+1)*β i = k} with
  -- {(p : Nat.Partition n, s) : ∀ i, s i ≤ p.parts.count (i+1), ∑ (i+1)*s i = k}
  -- via r i = α i + β i, s i = β i!
  let S_lhs :=
    (Fintype.piFinset (fun _ : Fin n => range (n - k + 1)) ×ˢ
     Fintype.piFinset (fun _ : Fin n => range (k + 1))).filter
      (fun p => (∑ i : Fin n, (i.1 + 1) * p.1 i) = n - k ∧ (∑ i : Fin n, (i.1 + 1) * p.2 i) = k)
  let S_rhs :=
    (univ : Finset (Nat.Partition n)).sigma
      (fun p => (Fintype.piFinset (fun i : Fin n => range (p.parts.count (i.1 + 1) + 1))).filter
        (fun s => (∑ i : Fin n, (i.1 + 1) * s i) = k))
  have hL :
      (∑ α ∈ Fintype.piFinset (fun _ : Fin n => range (n - k + 1)),
       ∑ β ∈ Fintype.piFinset (fun _ : Fin n => range (k + 1)),
         if (∑ i : Fin n, (i.1 + 1) * α i) = n - k ∧ (∑ i : Fin n, (i.1 + 1) * β i) = k then
           ∏ i : Fin n, choose (α i + β i) (β i)
         else 0) =
      ∑ x ∈ S_lhs, ∏ i : Fin n, choose (x.1 i + x.2 i) (x.2 i) := by
    rw [← sum_product', ← sum_filter]
  have hR :
      (∑ p : Nat.Partition n, OMA.S_oeis_a322210.subsumWays n k p) =
      ∑ y ∈ S_rhs, ∏ i : Fin n, (y.1.parts.count (i.1 + 1)).choose (y.2 i) := by
    rw [sum_sigma]
    apply sum_congr rfl; intro p _
    rw [OMA.S_oeis_a322210.subsumWays, ← sum_filter]
  rw [hL, hR]
  refine sum_bij
    (fun x hx =>
      ⟨OMA.P_oeis_a322210.partOfMult n (fun i => x.1 i + x.2 i) (by
        simp only [S_lhs, mem_filter] at hx
        have hsum : (∑ i : Fin n, (i.1 + 1) * (x.1 i + x.2 i)) =
            (∑ i : Fin n, (i.1 + 1) * x.1 i) + (∑ i : Fin n, (i.1 + 1) * x.2 i) := by
          rw [← sum_add_distrib]
          apply sum_congr rfl; intro i _; ring
        rw [hsum, hx.2.1, hx.2.2]; omega), x.2⟩)
    ?_ ?_ ?_ ?_
  · intro x hx
    simp only [S_lhs, mem_filter] at hx
    simp only [S_rhs, mem_sigma, mem_univ, true_and, mem_filter,
      Fintype.mem_piFinset, mem_range]
    refine ⟨fun i => ?_, hx.2.2⟩
    rw [OMA.P_oeis_a322210.partOfMult_count]; omega
  · intro x1 hx1 x2 hx2 heq
    have h2 : x1.2 = x2.2 := by
      have := congrArg Sigma.snd heq; exact this
    have h1 : x1.1 = x2.1 := by
      ext i
      have hp := congrArg (fun y => y.1.parts.count (i.1 + 1)) heq
      dsimp only at hp
      rw [OMA.P_oeis_a322210.partOfMult_count, OMA.P_oeis_a322210.partOfMult_count, h2] at hp
      omega
    exact Prod.ext h1 h2
  · intro y hy
    simp only [S_rhs, mem_sigma, mem_univ, true_and, mem_filter,
      Fintype.mem_piFinset, mem_range] at hy
    let α : Fin n → ℕ := fun i => y.1.parts.count (i.1 + 1) - y.2 i
    have hα_sum : (∑ i : Fin n, (i.1 + 1) * α i) = n - k := by
      have htot := OMA.P_oeis_a322210.partition_mult_sum n y.1
      have hadd : (∑ i : Fin n, (i.1 + 1) * α i) + (∑ i : Fin n, (i.1 + 1) * y.2 i) =
          ∑ i : Fin n, (i.1 + 1) * y.1.parts.count (i.1 + 1) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl; intro i _
        have hle : y.2 i ≤ y.1.parts.count (i.1 + 1) := by have := hy.1 i; omega
        dsimp only [α]
        rw [← mul_add, Nat.sub_add_cancel hle]
      rw [htot, hy.2] at hadd; omega
    have hx_mem : (α, y.2) ∈ S_lhs := by
      simp only [S_lhs, mem_filter, mem_product, Fintype.mem_piFinset, mem_range]
      refine ⟨⟨fun i => ?_, fun i => ?_⟩, hα_sum, hy.2⟩
      · have hle : (i.1 + 1) * α i ≤ ∑ j : Fin n, (j.1 + 1) * α j :=
          single_le_sum (f := fun j : Fin n => (j.1 + 1) * α j)
            (fun j _ => zero_le _) (mem_univ i)
        have : α i ≤ (i.1 + 1) * α i := Nat.le_mul_of_pos_left _ (Nat.succ_pos i.1)
        omega
      · have hle : (i.1 + 1) * y.2 i ≤ ∑ j : Fin n, (j.1 + 1) * y.2 j :=
          single_le_sum (f := fun j : Fin n => (j.1 + 1) * y.2 j)
            (fun j _ => zero_le _) (mem_univ i)
        have : y.2 i ≤ (i.1 + 1) * y.2 i := Nat.le_mul_of_pos_left _ (Nat.succ_pos i.1)
        omega
    refine ⟨(α, y.2), hx_mem, ?_⟩
    refine Sigma.ext ?_ (heq_of_eq rfl)
    ext m
    have hparts_le : ∀ z ∈ y.1.parts, 1 ≤ z ∧ z ≤ n := by
      intro z hz
      refine ⟨y.1.parts_pos hz, ?_⟩
      have hle := Multiset.le_sum_of_mem hz
      rw [y.1.parts_sum] at hle; exact hle
    by_cases hm : 1 ≤ m ∧ m ≤ n
    · let j : Fin n := ⟨m - 1, by omega⟩
      have hj : j.1 + 1 = m := by dsimp [j]; omega
      rw [← hj, OMA.P_oeis_a322210.partOfMult_count]
      have hle : y.2 j ≤ y.1.parts.count (j.1 + 1) := by have := hy.1 j; omega
      dsimp only [α]; exact Nat.sub_add_cancel hle
    · have hc1 : ∀ hpr, (OMA.P_oeis_a322210.partOfMult n (fun i => α i + y.2 i) hpr).parts.count m = 0 := by
        intro hpr
        simp only [OMA.P_oeis_a322210.partOfMult, Multiset.count_sum', Multiset.count_replicate]
        apply sum_eq_zero; intro i _
        rw [if_neg]; intro h; exact hm ⟨by omega, by omega⟩
      have hc2 : y.1.parts.count m = 0 :=
        Multiset.count_eq_zero.mpr (fun hmem => hm (hparts_le m hmem))
      rw [hc1 _, hc2]
  · intro x hx
    apply prod_congr rfl; intro i _
    rw [OMA.P_oeis_a322210.partOfMult_count]
