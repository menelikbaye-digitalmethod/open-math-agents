import FormalConjectures.ErdosProblems.«160»

/-!
Improved upper bound `h(n) = O(n^(41/62))` for Erdős Problem 160 via a base-19 product colouring
using the 7-valued cubic map `x ↦ (4x^3 + 9) mod 19 mod 7` on `ZMod 19`.
-/

noncomputable abbrev OMA.answer (n : ℕ) : ℝ := (n : ℝ) ^ (41 / 62 : ℝ)

private def c (x : ZMod 19) : ZMod 7 := (4 * x ^ 3 + 9).val

open Asymptotics Filter Set in
theorem OMA.solution :
    Erdos160.erdos_160.better_upper.answer = OMA.answer →
    type_of% @Erdos160.erdos_160.better_upper := by
  intro h; rw [h]
  have h4 : ∀ a d : ZMod 19, d ≠ 0 →
      3 ≤ (Finset.univ.image fun t : Fin 4 => c (a + ↑t * d)).card := by decide
  let ev := eventually_gt_atTop (0 : ℕ)
  refine ⟨IsBigO.of_bound 7 <| ev.mono fun n hn => by
    set L := Nat.log 19 n
    let C := Fin (L + 1) → ZMod 7
    let e := Fintype.equivFin C
    simp [abs_of_nonneg, Real.rpow_nonneg]
    trans (Fintype.card C : ℝ)
    · refine Nat.cast_le.2 <| Nat.sInf_le ⟨e ∘ fun x j => c ↑(x.1 / 19 ^ j.1), ?_⟩
      rintro prog ⟨hsub, a, d, hc, hset⟩
      have hmem (t : Fin 4) : a + ↑t * d ∈ prog := hset ▸ ⟨t, Nat.cast_lt.2 t.2, rfl⟩
      have hd : d ≠ 0 := by
        rintro rfl
        simp [show prog = {a} by ext; simpa [hset, eq_comm] using fun _ => ⟨0, by decide⟩] at hc
      set j := d.factorization 19
      have hdvd : 19 ^ j ∣ d := Nat.ordProj_dvd d 19
      have hj : j < L + 1 := Nat.lt_succ_iff.2 <| Nat.le_log_of_pow_le (by decide) <|
        (Nat.ordProj_le 19 hd).trans (by have := Finset.mem_Icc.1 (hsub (hmem 1)); omega)
      refine (h4 ↑(a / 19 ^ j) ↑(d / 19 ^ j)
        (mt (ZMod.natCast_eq_zero_iff _ _).1 (Nat.not_dvd_ordCompl (by decide) hd))).trans <|
        (ncard_coe_finset _).symm.trans_le <| (ncard_le_ncard ?_ (toFinite _)).trans
          (ncard_image_le (f := fun z => e.symm z ⟨j, hj⟩))
      rw [← image_comp, Finset.coe_image, image_subset_iff]
      intro t _
      refine ⟨⟨a + t.1 * d, hsub (hmem t)⟩, hmem t, ?_⟩
      simp [Nat.add_div_of_dvd_left (hdvd.mul_left _), Nat.mul_div_assoc _ hdvd]
    · simp [C, pow_succ']
      refine le_of_pow_le_pow_left₀ (by simp : 62 ≠ 0) (by positivity) ?_
      rw [← Real.rpow_mul_natCast (by positivity), pow_right_comm]
      norm_num
      trans (19 ^ 41 : ℝ) ^ L
      · gcongr; norm_num
      · rw [pow_right_comm]; gcongr; exact_mod_cast Nat.pow_log_le_self 19 hn.ne', ?_⟩
  rw [isLittleO_iff_tendsto' <| ev.mono fun _ hn h => absurd h (by positivity)]
  refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 186)).comp
    tendsto_natCast_atTop_atTop).congr' <| ev.mono fun n hn => by
    simp [← Real.rpow_sub (Nat.cast_pos.2 hn)]; norm_num
