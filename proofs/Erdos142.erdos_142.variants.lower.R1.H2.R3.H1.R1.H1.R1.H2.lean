import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1

/-! Varnavides' affine-copy argument. Count incidences by translation, then
inject each dense copy into a progression and its two interval parameters.
The prior formalization is PR #37680. -/

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1.H2 := by
  classical
  intro k M p hp _inst hk hM hMp α A hα hA hAP
  have : Fact p.Prime := ⟨hp⟩
  let C := (univ : Finset (ZMod p)) ×ˢ (univ.erase (0 : ZMod p))
  let F (u : ZMod p × ZMod p) : Finset ℕ := (Icc 1 M).filter (fun i : ℕ => u.1 + (i : ZMod p) * u.2 ∈ A)
  let G := C.filter fun u => α / 2 * M < ((F u).card : ℝ)
  let P := univ.filter fun u : ZMod p × ZMod p => u.2 ≠ 0 ∧
    ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A
  have shift (c : ZMod p) : (∑ x : ZMod p, if x + c ∈ A then 1 else 0) = A.card := by
    rw [Fintype.sum_equiv (Equiv.addRight c) (fun x => if x + c ∈ A then 1 else 0)
      (fun x => if x ∈ A then 1 else 0) (fun _ => rfl), sum_boole]
    simp
  have mass : ∑ u ∈ C, (F u).card = (p - 1) * (M * A.card) := by
    simp only [C, F, card_filter, sum_product]
    rw [sum_comm]
    calc
      _ = ∑ _y ∈ (univ : Finset (ZMod p)).erase 0, M * A.card := by
        apply sum_congr rfl
        intro y _
        rw [sum_comm]
        simp [shift, Nat.card_Icc, smul_eq_mul]
      _ = _ := by simp [card_erase_of_mem, ZMod.card]
  have cc : C.card = p * (p - 1) := by simp [C, card_erase_of_mem, ZMod.card]
  have mr := congrArg ((↑) : ℕ → ℝ) mass
  push_cast [Nat.cast_sub hp.one_lt.le] at mr
  have bound u (hu : u ∈ C) : ((F u).card : ℝ) ≤
      α / 2 * M + if u ∈ G then (M : ℝ) else 0 := by
    by_cases h : u ∈ G
    · have hM' : (F u).card ≤ M := by simpa [F, Nat.card_Icc] using card_filter_le (Icc 1 M) (fun i : ℕ => u.1 + (i : ZMod p) * u.2 ∈ A)
      have hM'' : ((F u).card : ℝ) ≤ M := by exact_mod_cast hM'
      simp only [if_pos h]
      exact hM''.trans (le_add_of_nonneg_left (by positivity))
    · have hb : ((F u).card : ℝ) ≤ α / 2 * M := by simpa [G, hu] using h
      simpa [h] using hb
  have large := sum_le_sum bound
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter,
    inter_eq_right.2 (filter_subset _ _), sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mr, cc] at large
  push_cast [Nat.cast_sub hp.one_lt.le] at large
  have hp' : 0 ≤ (p : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hp.one_lt.le)
  have hM' : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have gl : α / 2 * p * ((p : ℝ) - 1) ≤ G.card := by
    apply le_of_mul_le_mul_right _ hM'
    have h := mul_le_mul_of_nonneg_left hA (mul_nonneg hp' hM'.le)
    nlinarith
  have W (u : {u // u ∈ G}) : ∃ a d : ℕ,
      a ∈ Icc 1 M ∧ d ∈ Icc 1 M ∧ ∀ i < k, a + i * d ∈ F u.val := by
    obtain ⟨a, d, hd, hap⟩ := hAP _ (filter_subset _ _) (mem_filter.1 u.property).2
    have ha := (mem_filter.1 (hap 0 (by omega))).1
    have hnext := (mem_filter.1 (hap 1 (by omega))).1
    exact ⟨a, d, by grind, by grind, hap⟩
  choose a d ha hd hap using W
  let E (u : {u // u ∈ G}) :=
    ((u.val.1 + (a u : ZMod p) * u.val.2, (d u : ZMod p) * u.val.2), a u, d u)
  have nz (u : {u // u ∈ G}) : (d u : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (mem_Icc.1 (hd u)).1 ((mem_Icc.1 (hd u)).2.trans_lt hMp)
  have into (u : {u // u ∈ G}) : E u ∈ P ×ˢ (Icc 1 M ×ˢ Icc 1 M) := by
    have hu : u.val ∈ C := (mem_filter.1 u.property).1
    have hu0 := (mem_erase.1 (mem_product.1 hu).2).1
    refine mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, mul_ne_zero (nz u) hu0, ?_⟩,
      mem_product.2 ⟨ha u, hd u⟩⟩
    intro i
    have hi := (mem_filter.1 (hap u i.val i.isLt)).2
    convert hi using 1
    simp only [E, Nat.cast_add, Nat.cast_mul]
    ring
  have inj : Function.Injective E := by
    intro u v h
    simp only [E, Prod.mk.injEq] at h
    obtain ⟨⟨hx, hy⟩, hfirst, hdiff⟩ := h
    rw [← hdiff] at hy
    have hq := mul_left_cancel₀ (nz u) hy
    rw [hfirst, hq] at hx
    exact Subtype.ext (Prod.ext (add_right_cancel hx) hq)
  have hcard := card_le_card_of_injOn (s := (univ : Finset {u // u ∈ G}))
    (t := P ×ˢ (Icc 1 M ×ˢ Icc 1 M)) E (fun u _ => into u) inj.injOn
  have hsize : G.card ≤ P.card * (M * M) := by
    simpa [card_product, Nat.card_Icc, Fintype.card_coe] using hcard
  have hr : (G.card : ℝ) ≤ (P.card : ℝ) * (M * M) := by exact_mod_cast hsize
  exact gl.trans (by nlinarith)
