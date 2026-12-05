import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R2_H3_R1

namespace OMA.S142cov

theorem sum_filter_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (U A : Finset G) :
    ∑ s : G, (U.filter (fun x => x + s ∈ A)).card = U.card * A.card := by
  have h : ∀ x ∈ U, (∑ s : G, if x + s ∈ A then 1 else 0) = A.card := by
    intro x _
    rw [← Finset.card_filter]
    apply Finset.card_bij (fun s _ => x + s)
    · intro s hs
      simpa using hs
    · intro a _ b _ hab
      exact add_left_cancel hab
    · intro b hb
      exact ⟨b - x, by simp [hb], by simp⟩
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, Finset.sum_congr rfl h]
  simp

theorem exists_shift {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (U A : Finset G) :
    ∃ s : G, (U.filter (fun x => x + s ∉ A)).card * Fintype.card G
      ≤ U.card * (Fintype.card G - A.card) := by
  have hsum := sum_filter_card U A
  have hle : ∑ _s : G, U.card * A.card
      ≤ ∑ s : G, Fintype.card G * (U.filter (fun x => x + s ∈ A)).card := by
    have hR : ∑ s : G, Fintype.card G * (U.filter (fun x => x + s ∈ A)).card
        = Fintype.card G * (U.card * A.card) := by
      rw [← Finset.mul_sum, hsum]
    rw [hR, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  obtain ⟨s, _, hs⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty (α := G)) hle
  refine ⟨s, ?_⟩
  have h1 : (U.filter (fun x => x + s ∈ A)).card + (U.filter (fun x => x + s ∉ A)).card
      = U.card :=
    Finset.card_filter_add_card_filter_not _
  have h3 : A.card ≤ Fintype.card G := Finset.card_le_univ A
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h3
  have hd' : Fintype.card G - A.card = d := by omega
  rw [hd']
  have e1 : (U.filter (fun x => x + s ∉ A)).card * Fintype.card G
      + (U.filter (fun x => x + s ∈ A)).card * Fintype.card G
      = U.card * Fintype.card G := by
    rw [← h1]
    ring
  have e2 : U.card * Fintype.card G = U.card * A.card + U.card * d := by
    rw [hd]
    ring
  nlinarith [hs, e1, e2]

theorem greedy {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (r : ℕ) :
    ∃ s : Fin r → G, ∃ U : Finset G, (∀ x, x ∉ U → ∃ j, x + s j ∈ A) ∧
      U.card * Fintype.card G ^ r ≤ Fintype.card G * (Fintype.card G - A.card) ^ r := by
  induction r with
  | zero =>
    refine ⟨fun j => j.elim0, Finset.univ, ?_, ?_⟩
    · intro x hx
      exact absurd (Finset.mem_univ x) hx
    · simp [Finset.card_univ]
  | succ r ih =>
    obtain ⟨s, U, hcov, hcard⟩ := ih
    obtain ⟨t, ht⟩ := exists_shift U A
    refine ⟨Fin.cons t s, U.filter (fun x => x + t ∉ A), ?_, ?_⟩
    · intro x hx
      by_cases hxU : x ∈ U
      · refine ⟨0, ?_⟩
        by_contra hnot
        exact hx (Finset.mem_filter.mpr ⟨hxU, by simpa using hnot⟩)
      · obtain ⟨j, hj⟩ := hcov x hxU
        exact ⟨j.succ, by simpa using hj⟩
    · calc (U.filter (fun x => x + t ∉ A)).card * Fintype.card G ^ (r + 1)
          = ((U.filter (fun x => x + t ∉ A)).card * Fintype.card G) * Fintype.card G ^ r := by
            ring
        _ ≤ (U.card * (Fintype.card G - A.card)) * Fintype.card G ^ r :=
            Nat.mul_le_mul_right _ ht
        _ = (U.card * Fintype.card G ^ r) * (Fintype.card G - A.card) := by ring
        _ ≤ (Fintype.card G * (Fintype.card G - A.card) ^ r) * (Fintype.card G - A.card) :=
            Nat.mul_le_mul_right _ hcard
        _ = Fintype.card G * (Fintype.card G - A.card) ^ (r + 1) := by ring

theorem real_est (N a : ℝ) (r : ℕ) (hN : 0 < N) (haN : a ≤ N)
    (h : N * Real.log N < r * a) : N * (N - a) ^ r < N ^ r := by
  have ht1 : a / N ≤ 1 := by
    rw [div_le_one hN]
    exact haN
  have h1 : 0 ≤ 1 - a / N := by linarith
  have h2 : 1 - a / N ≤ Real.exp (-(a / N)) := by
    have := Real.add_one_le_exp (-(a / N))
    linarith
  have h3 : (1 - a / N) ^ r ≤ Real.exp (-(a / N)) ^ r := pow_le_pow_left₀ h1 h2 r
  have h4 : Real.exp (-(a / N)) ^ r = Real.exp (r * (-(a / N))) :=
    (Real.exp_nat_mul _ r).symm
  have h5 : Real.log N < r * a / N := by
    rw [lt_div_iff₀ hN]
    linarith
  have h6 : Real.exp (r * (-(a / N))) < Real.exp (-(Real.log N)) := by
    apply Real.exp_lt_exp.mpr
    have e : (r : ℝ) * (-(a / N)) = -(r * a / N) := by ring
    rw [e]
    linarith
  have h7 : Real.exp (-(Real.log N)) = N⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hN]
  have h8 : (1 - a / N) ^ r < N⁻¹ := by
    calc (1 - a / N) ^ r ≤ Real.exp (-(a / N)) ^ r := h3
      _ = Real.exp (r * (-(a / N))) := h4
      _ < Real.exp (-(Real.log N)) := h6
      _ = N⁻¹ := h7
  have h9 : N - a = N * (1 - a / N) := by
    field_simp
  have hNr : 0 < N * N ^ r := mul_pos hN (pow_pos hN r)
  rw [h9, mul_pow]
  calc N * (N ^ r * (1 - a / N) ^ r) = (N * N ^ r) * (1 - a / N) ^ r := by ring
    _ < (N * N ^ r) * N⁻¹ := mul_lt_mul_of_pos_left h8 hNr
    _ = N ^ r := by
        field_simp

end OMA.S142cov

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R2_H3_R1.H1 := by
  intro P r hP A h
  haveI : NeZero P := ⟨(Fact.out : P.Prime).ne_zero⟩
  obtain ⟨s, U, hcov, hcard⟩ := OMA.S142cov.greedy A r
  rw [ZMod.card] at hcard
  have hPpos : 0 < P := (Fact.out : P.Prime).pos
  have haP : A.card ≤ P := by
    have hle := Finset.card_le_univ A
    rwa [ZMod.card] at hle
  have hU : U.card = 0 := by
    by_contra hne
    have hpos : 1 ≤ U.card := Nat.one_le_iff_ne_zero.mpr hne
    have h1 : P ^ r ≤ P * (P - A.card) ^ r :=
      calc P ^ r = 1 * P ^ r := (one_mul _).symm
        _ ≤ U.card * P ^ r := Nat.mul_le_mul_right _ hpos
        _ ≤ P * (P - A.card) ^ r := hcard
    have h2 : ((P : ℝ)) ^ r ≤ (P : ℝ) * ((P : ℝ) - A.card) ^ r := by
      have hc := (Nat.cast_le (α := ℝ)).mpr h1
      push_cast [Nat.cast_sub haP] at hc
      exact hc
    have h3 := OMA.S142cov.real_est (P : ℝ) (A.card : ℝ) r (by exact_mod_cast hPpos)
      (by exact_mod_cast haP) h
    linarith
  have hU' : U = ∅ := Finset.card_eq_zero.mp hU
  refine ⟨s, fun x => hcov x ?_⟩
  rw [hU']
  simp
