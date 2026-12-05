import OMAStatements.S_erdos_177
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.DiophantineApproximation.Basic
open Finset ZMod
open scoped ComplexConjugate

namespace OMA.Erdos177

variable {N : ℕ} [NeZero N]

lemma char_conj (x : ZMod N) : conj (stdAddChar x) = stdAddChar (-x) := by
  rw [stdAddChar_apply, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, stdAddChar_apply]

lemma parseval (F : ZMod N → ℂ) :
    ∑ k, ‖dft F k‖ ^ 2 = (N : ℝ) * ∑ a, ‖F a‖ ^ 2 := by
  have hh : (∑ k, dft F k * conj (dft F k)) =
      (N : ℂ) * ∑ a, F a * conj (F a) := by
    conv_lhs =>
      enter [2, k, 1]
      rw [ZMod.dft_apply]
    simp only [smul_eq_mul, sum_mul]
    rw [sum_comm]
    calc
      (∑ a : ZMod N, ∑ k : ZMod N, (stdAddChar (-(a * k)) * F a) * conj (dft F k)) =
          ∑ a : ZMod N, F a * conj (dft (dft F) (-a)) := by
        apply sum_congr rfl
        intro a _
        rw [dft_apply, map_sum, mul_sum]
        apply sum_congr rfl
        intro k _
        simp only [smul_eq_mul, map_mul, mul_neg, neg_neg, char_conj]
        rw [mul_comm k a]
        ring
      _ = _ := by
        simp only [dft_dft, neg_neg, smul_eq_mul, map_mul, Complex.conj_natCast, mul_sum]
        apply sum_congr rfl
        intro a _
        ring
  simpa only [Complex.mul_conj, ← Complex.sq_norm, ← Complex.ofReal_sum,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re] using congrArg Complex.re hh

lemma dft_translate (F : ZMod N → ℂ) (b k : ZMod N) :
    dft (fun a ↦ F (a + b)) k = stdAddChar (b * k) * dft F k := by
  simp only [dft_apply, smul_eq_mul, mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight b) _ _ ?_
  intro a
  simp only [Equiv.coe_addRight, add_mul, neg_add, AddChar.map_add_eq_mul]
  rw [← mul_assoc, mul_left_comm (stdAddChar (b * k)), ← AddChar.map_add_eq_mul]
  simp

lemma dft_progression (F : ZMod N → ℂ) (d L : ℕ) (k : ZMod N) :
    dft (fun a ↦ ∑ i ∈ range L, F (a + ((i * d : ℕ) : ZMod N))) k =
      (∑ i ∈ range L, stdAddChar (((i * d : ℕ) : ZMod N) * k)) * dft F k := by
  rw [sum_mul]
  calc
    _ = ∑ i ∈ range L, dft (fun a ↦ F (a + ((i * d : ℕ) : ZMod N))) k := by
      simp only [dft_apply, smul_sum]
      rw [sum_comm]
    _ = _ := sum_congr rfl fun i _ ↦ dft_translate F (i * d : ℕ) k

end OMA.Erdos177

open Finset ZMod

namespace OMA.Erdos177

variable {N : ℕ} [NeZero N]

lemma resonant (M L : ℕ) (hM : 0 < M) (hL : 6 * L ≤ M) (k : ZMod N) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ M ∧
      (L : ℝ) / 2 ≤ ‖∑ i ∈ range L, stdAddChar (((i * d : ℕ) : ZMod N) * k)‖ := by
  obtain ⟨j, e, he, heM, heJ⟩ :=
    Real.exists_int_int_abs_mul_sub_le ((k.val : ℝ) / N) hM
  let d := e.toNat
  have hdE : (d : ℤ) = e := Int.toNat_of_nonneg he.le
  have hd₀ : 1 ≤ d := by omega
  have hdM : d ≤ M := by exact_mod_cast (hdE ▸ heM)
  refine ⟨d, hd₀, hdM, ?_⟩
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have heJ' : |(d : ℝ) * ((k.val : ℝ) / N) - j| ≤ 1 / ((M : ℝ) + 1) := by
    have hdE' : (d : ℝ) = (e : ℝ) := by exact_mod_cast hdE
    rwa [← hdE'] at heJ
  let t : ℝ := (d : ℝ) * ((k.val : ℝ) / N) - j
  have hre (i : ℕ) (hi : i ∈ range L) :
      (1 : ℝ) / 2 ≤ (stdAddChar (((i * d : ℕ) : ZMod N) * k)).re := by
    have hic : (6 : ℝ) * (i : ℝ) ≤ M := by
      exact_mod_cast (show 6 * i ≤ M from (Nat.mul_le_mul_left 6 (mem_range.mp hi).le).trans hL)
    have hiBound : (i : ℝ) * |t| ≤ 1 / 6 := by
      have hp : 0 < (M : ℝ) + 1 := by positivity
      calc
        (i : ℝ) * |t| ≤ (i : ℝ) * (1 / ((M : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left heJ' (Nat.cast_nonneg _)
        _ ≤ 1 / 6 := by
          rw [mul_one_div, div_le_iff₀ hp]
          linarith
    have harg : |2 * Real.pi * (i : ℝ) * t| ≤ Real.pi / 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)),
        abs_of_nonneg Real.pi_pos.le, abs_of_nonneg (Nat.cast_nonneg i)]
      nlinarith [mul_le_mul_of_nonneg_left hiBound Real.pi_pos.le]
    have hz : (((i * d : ℕ) : ZMod N) * k) =
        ((i : ℤ) * ((d : ℤ) * k.val - j * N) : ℤ) := by
      push_cast
      simp [mul_assoc]
    rw [hz, ZMod.stdAddChar_coe]
    have hexp : (2 : ℂ) * (Real.pi : ℂ) * Complex.I *
        (((i : ℤ) * ((d : ℤ) * k.val - j * N) : ℤ) : ℂ) / (N : ℂ) =
        ((2 * Real.pi * (i : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      simp only [t]
      push_cast
      field_simp [hN]
    rw [hexp, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) harg
  calc
    (L : ℝ) / 2 = ∑ _ ∈ range L, (1 : ℝ) / 2 := by simp [div_eq_mul_inv]
    _ ≤ ∑ i ∈ range L, (stdAddChar (((i * d : ℕ) : ZMod N) * k)).re :=
      sum_le_sum hre
    _ ≤ ‖∑ i ∈ range L, stdAddChar (((i * d : ℕ) : ZMod N) * k)‖ := by
      simpa only [Complex.re_sum] using
        Complex.re_le_norm (∑ i ∈ range L, stdAddChar (((i * d : ℕ) : ZMod N) * k))

end OMA.Erdos177

open Finset ZMod OMA.S_erdos_177

namespace OMA.Erdos177

variable {N : ℕ} [NeZero N]

lemma cyclic_bound (f : ℕ → ℤ) (d L : ℕ) (hd : 0 < d) (hL : L * d ≤ N)
    (B : ℝ) (hB : DiscBound f d B) (a : ZMod N) :
    ‖∑ i ∈ range L, (f ((a + ((i * d : ℕ) : ZMod N)).val + 1) : ℂ)‖ ≤ 2 * B := by
  have ha := ZMod.val_lt a
  let s := min L ((N - 1 - a.val) / d + 1)
  have hs : s ≤ L := min_le_left _ _
  have hsum1 : ∀ i < s, (a + ((i * d : ℕ) : ZMod N)).val = a.val + i * d := by
    intro i hi
    have hQ : i ≤ (N - 1 - a.val) / d := by
      have := (lt_of_lt_of_le hi (min_le_right L ((N - 1 - a.val) / d + 1)))
      omega
    have hI := (Nat.le_div_iff_mul_le hd).mp hQ
    have heq : (a + ((i * d : ℕ) : ZMod N)) = ((a.val + i * d : ℕ) : ZMod N) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [heq, ZMod.val_natCast_of_lt (by omega)]
  have hsum2 : ∀ i < L - s, (a + (((s + i) * d : ℕ) : ZMod N)).val =
      (a.val + s * d - N) + i * d := by
    intro i hi
    have hsmall : (N - 1 - a.val) / d + 1 ≤ s := by omega
    have hQ : (N - 1 - a.val) / d < s := by omega
    have hS := (Nat.div_lt_iff_lt_mul hd).mp hQ
    have hig : (s + i) * d ≤ L * d := Nat.mul_le_mul_right d (by omega)
    have hlow : N ≤ a.val + s * d := by omega
    have heq : (a + (((s + i) * d : ℕ) : ZMod N)) =
        ((a.val + (s + i) * d : ℕ) : ZMod N) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [heq, ZMod.val_natCast]
    have hm : a.val + (s + i) * d = (a.val + s * d - N + i * d) + N := by
      rw [Nat.add_mul]
      omega
    rw [hm, Nat.add_mod_right, Nat.mod_eq_of_lt]
    rw [Nat.add_mul] at hig
    omega
  have hsplit : L = s + (L - s) := by omega
  have hsum : (∑ i ∈ range L, (f ((a + ((i * d : ℕ) : ZMod N)).val + 1) : ℂ)) =
      (APSum f (a.val + 1) d s : ℂ) + (APSum f (a.val + s * d - N + 1) d (L - s) : ℂ) := by
    conv_lhs => rw [hsplit, sum_range_add]
    simp only [APSum, Int.cast_sum]
    congr 1
    · apply sum_congr rfl
      intro i hi
      rw [hsum1 i (mem_range.mp hi)]
      congr 2
      omega
    · apply sum_congr rfl
      intro i hi
      rw [hsum2 i (mem_range.mp hi)]
      congr 2
      omega
  rw [hsum]
  exact (norm_add_le _ _).trans (by
    rw [Complex.norm_intCast, Complex.norm_intCast]
    linarith [hB (a.val + 1) s (by omega),
      hB (a.val + s * d - N + 1) (L - s) (by omega)])

lemma singleton (f : ℕ → ℤ) (hf : IsSign f) (d : ℕ) :
    |(APSum f 1 d 1 : ℝ)| = 1 := by
  simp only [APSum, sum_range_one, zero_mul, add_zero]
  rcases hf 1 le_rfl with h | h <;> simp [h]

end OMA.Erdos177
open OMA.S_erdos_177

namespace OMA.Erdos177

theorem lower :
    ∃ c : ℝ, 0 < c ∧ ∀ f : ℕ → ℤ, IsSign f → ∀ M : ℕ, 1 ≤ M →
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ M ∧ ¬ DiscBound f d (c * Real.sqrt M) := by
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro f hf M hM
  by_cases hsmall : M < 6
  · refine ⟨1, le_rfl, hM, fun h ↦ ?_⟩
    have h1 := h 1 1 le_rfl
    rw [singleton f hf] at h1
    have hM' : (M : ℝ) ≤ 6 := by exact_mod_cast hsmall.le
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg M), sq_nonneg (Real.sqrt M - 3)]
  by_contra! hall
  let L := M / 6
  have hL : 6 * L ≤ M := by dsimp [L]; omega
  have hLM : M ≤ 12 * L := by dsimp [L]; omega
  let N := L * M + 1
  let : NeZero N := ⟨by dsimp [N]; omega⟩
  let F : ZMod N → ℂ := fun a ↦ f (a.val + 1)
  let P (d : ℕ) (a : ZMod N) := ∑ i ∈ range L, F (a + ((i * d : ℕ) : ZMod N))
  let B : ℝ := 1 / 100 * Real.sqrt M
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let D := Icc 1 M
  have hF (a : ZMod N) : ‖F a‖ = 1 := by
    have ha : 1 ≤ a.val + 1 := by omega
    rcases hf (a.val + 1) ha with h | h <;> simp [F, h]
  have hFsum : (∑ a, ‖dft F a‖ ^ 2) = (N : ℝ) * N := by
    rw [parseval]
    simp [hF, ZMod.card]
  have hp (d : ℕ) (hd : d ∈ D) (a : ZMod N) : ‖P d a‖ ≤ 2 * B := by
    obtain ⟨hd1, hdM⟩ := mem_Icc.mp hd
    exact cyclic_bound f d L (by omega)
      ((Nat.mul_le_mul_left L hdM).trans (Nat.le_succ _)) B (hall d hd1 hdM) a
  have hP (d : ℕ) (hd : d ∈ D) :
      (∑ k, ‖dft (P d) k‖ ^ 2) ≤ (N : ℝ) * ((N : ℝ) * (2 * B) ^ 2) := by
    rw [parseval]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
    calc
      _ ≤ ∑ _ : ZMod N, (2 * B) ^ 2 :=
        sum_le_sum fun a _ ↦ by
          nlinarith [hp d hd a, mul_nonneg (sub_nonneg.mpr (hp d hd a))
            (show 0 ≤ 2 * B + ‖P d a‖ by positivity)]
      _ = _ := by simp [ZMod.card]
  have hfreq (k : ZMod N) :
      ((L : ℝ) / 2) ^ 2 * ‖dft F k‖ ^ 2 ≤ ∑ d ∈ D, ‖dft (P d) k‖ ^ 2 := by
    obtain ⟨d, hd1, hdM, hk⟩ := resonant M L hM hL k
    refine le_trans ?_ (single_le_sum (fun e _ ↦ sq_nonneg ‖dft (P e) k‖)
      (mem_Icc.mpr ⟨hd1, hdM⟩))
    rw [show dft (P d) k =
        (∑ i ∈ range L, stdAddChar (((i * d : ℕ) : ZMod N) * k)) * dft F k from
      dft_progression F d L k, norm_mul, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (by positivity) hk 2
  have henergy : ((L : ℝ) / 2) ^ 2 * ((N : ℝ) * N) ≤
      (M : ℝ) * ((N : ℝ) * ((N : ℝ) * (2 * B) ^ 2)) := calc
    _ = ∑ k, ((L : ℝ) / 2) ^ 2 * ‖dft F k‖ ^ 2 := by rw [← mul_sum, hFsum]
    _ ≤ ∑ k, ∑ d ∈ D, ‖dft (P d) k‖ ^ 2 := sum_le_sum fun k _ ↦ hfreq k
    _ = ∑ d ∈ D, ∑ k, ‖dft (P d) k‖ ^ 2 := sum_comm
    _ ≤ ∑ _ ∈ D, (N : ℝ) * ((N : ℝ) * (2 * B) ^ 2) := sum_le_sum hP
    _ = _ := by simp [D, Nat.card_Icc]
  have hpos : 0 < (N : ℝ) * N := by positivity
  have hmain : ((L : ℝ) / 2) ^ 2 ≤ (M : ℝ) * (2 * B) ^ 2 := by
    apply le_of_mul_le_mul_right _ hpos
    calc
      ((L : ℝ) / 2) ^ 2 * ((N : ℝ) * N) ≤
          (M : ℝ) * ((N : ℝ) * ((N : ℝ) * (2 * B) ^ 2)) := henergy
      _ = ((M : ℝ) * (2 * B) ^ 2) * ((N : ℝ) * N) := by ring
  have hbr : (2 * B) ^ 2 = (M : ℝ) / 2500 := by
    dsimp [B]
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg M)]
  rw [hbr] at hmain
  have hLM' : (M : ℝ) ≤ 12 * (L : ℝ) := by exact_mod_cast hLM
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hsq := pow_le_pow_left₀ hM'.le hLM' 2
  nlinarith [sq_pos_of_pos hM']

end OMA.Erdos177


open Finset

namespace OMA.Erdos177

lemma cancellation (v : ℕ → ℕ → ℤ) (s : Finset ℕ) (k W : ℕ)
    (hv : ∀ a ∈ s, ∀ j < k, |v a j| ≤ W)
    (hc : (2 * s.card * W + 1) ^ k < 2 ^ s.card) :
    ∃ g ⊆ s, g.Nonempty ∧ ∃ e : ℕ → ℤ, (∀ a, e a = 1 ∨ e a = -1) ∧
      ∀ j < k, ∑ a ∈ g, e a * v a j = 0 := by
  classical
  let K := s.card * W
  let F (u : ↥s.powerset) (j : Fin k) : Fin (2 * K + 1) := by
    let z := ∑ a ∈ (u : Finset ℕ), v a j
    have hu : (u : Finset ℕ) ⊆ s := mem_powerset.mp u.property
    have hb : |z| ≤ (K : ℤ) := by
      calc
        |z| ≤ ∑ a ∈ (u : Finset ℕ), |v a j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ (u : Finset ℕ), (W : ℤ) := sum_le_sum fun a ha ↦ hv a (hu ha) j j.isLt
        _ ≤ (K : ℤ) := by
          simp only [sum_const, nsmul_eq_mul, K, Nat.cast_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hu) (by positivity)
    refine ⟨(z + K).toNat, ?_⟩
    have hnonneg : 0 ≤ z + K := by linarith [(abs_le.mp hb).1]
    have hz : ((z + K).toNat : ℤ) = z + K := Int.toNat_of_nonneg hnonneg
    have hh : (z + K).toNat ≤ 2 * K := by
      have h : ((z + K).toNat : ℤ) ≤ 2 * (K : ℤ) := by
        rw [hz]
        linarith [(abs_le.mp hb).2]
      exact_mod_cast h
    omega
  have hcard : Fintype.card (Fin k → Fin (2 * K + 1)) < Fintype.card ↥s.powerset := by
    simpa [K, mul_assoc, Fintype.card_coe, card_powerset] using hc
  obtain ⟨u, w, huw, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt F hcard
  let U : Finset ℕ := u
  let V : Finset ℕ := w
  have hn : U ≠ V := fun h ↦ huw (Subtype.ext h)
  let g := (U \ V) ∪ (V \ U)
  have hU : U ⊆ s := mem_powerset.mp u.property
  have hV : V ⊆ s := mem_powerset.mp w.property
  have hg : g ⊆ s := union_subset (sdiff_subset.trans hU) (sdiff_subset.trans hV)
  have hne : g.Nonempty := by
    by_contra h
    apply hn
    apply Subset.antisymm
    · intro a ha
      by_contra hv'
      exact h ⟨a, mem_union_left _ (mem_sdiff.mpr ⟨ha, hv'⟩)⟩
    · intro a ha
      by_contra hu'
      exact h ⟨a, mem_union_right _ (mem_sdiff.mpr ⟨ha, hu'⟩)⟩
  let e (a : ℕ) : ℤ := if a ∈ U then 1 else -1
  refine ⟨g, hg, hne, e, fun a ↦ by dsimp [e]; split_ifs <;> simp, ?_⟩
  intro j hj
  have hEq : (∑ a ∈ U, v a j) = ∑ a ∈ V, v a j := by
    have hh := congrArg Fin.val (congrFun heq (⟨j, hj⟩ : Fin k))
    change ((∑ a ∈ U, v a j) + K).toNat = ((∑ a ∈ V, v a j) + K).toNat at hh
    have hpos (p : Finset ℕ) (hp : p ⊆ s) : 0 ≤ (∑ a ∈ p, v a j) + K := by
      have hneg : -(K : ℤ) ≤ ∑ a ∈ p, v a j := calc
        _ ≤ ∑ _ ∈ p, -(W : ℤ) := by
          simp only [sum_const, nsmul_eq_mul, K, Nat.cast_mul, mul_neg]
          apply neg_le_neg
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hp) (by positivity)
        _ ≤ _ := sum_le_sum fun a ha ↦ (abs_le.mp (hv a (hp ha) j hj)).1
      linarith
    have hc := congrArg (fun n : ℕ ↦ (n : ℤ)) hh
    rw [Int.toNat_of_nonneg (hpos U hU), Int.toNat_of_nonneg (hpos V hV)] at hc
    linarith
  have hdisj : Disjoint (U \ V) (V \ U) := by
    apply disjoint_left.mpr
    intro a h1 h2
    exact (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
  rw [show g = (U \ V) ∪ (V \ U) by rfl, sum_union hdisj]
  have h1 : (∑ a ∈ U \ V, e a * v a j) = ∑ a ∈ U \ V, v a j := by
    apply sum_congr rfl
    intro a ha
    simp [e, (mem_sdiff.mp ha).1]
  have h2 : (∑ a ∈ V \ U, e a * v a j) = -(∑ a ∈ V \ U, v a j) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro a ha
    simp [e, (mem_sdiff.mp ha).2]
  rw [h1, h2]
  have h3 := sum_sdiff (f := fun a ↦ v a j) (inter_subset_left : U ∩ V ⊆ U)
  have h4 := sum_sdiff (f := fun a ↦ v a j) (inter_subset_right : U ∩ V ⊆ V)
  have h5 : U \ (U ∩ V) = U \ V := by ext a; simp
  have h6 : V \ (U ∩ V) = V \ U := by ext a; simp
  rw [h5] at h3
  rw [h6] at h4
  linarith

end OMA.Erdos177
open Finset

namespace OMA.Erdos177

def Signed (e : ℕ → ℤ) : Prop := ∀ a, e a = 1 ∨ e a = -1

def pref (s : Finset ℕ) (n : ℕ) := s.filter (· < n)

def psum (s : Finset ℕ) (v : ℕ → ℕ → ℤ) (e : ℕ → ℤ) (j n : ℕ) : ℤ :=
  ∑ a ∈ pref s n, e a * v a j

lemma sum_abs_bound (s : Finset ℕ) (v : ℕ → ℕ → ℤ) (e : ℕ → ℤ) (j W : ℕ)
    (hv : ∀ a ∈ s, |v a j| ≤ W) (he : Signed e) :
    |∑ a ∈ s, e a * v a j| ≤ (s.card : ℤ) * W := by
  calc
    _ ≤ ∑ a ∈ s, |e a * v a j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ s, (W : ℤ) := sum_le_sum fun a ha ↦ by
      rcases he a with h | h <;> simpa [h] using hv a ha
    _ = _ := by simp

lemma initial_set (s : Finset ℕ) (T : ℕ) (hT : T ≤ s.card) :
    ∃ u ⊆ s, u.card = T ∧ ∀ b ∈ u, ∀ a ∈ s, a ≤ b → a ∈ u := by
  let f := s.orderEmbOfCardLe hT
  let u := (univ : Finset (Fin T)).map f.toEmbedding
  have hu : u ⊆ s := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := mem_map.mp ha
    exact s.orderEmbOfCardLe_mem hT b
  refine ⟨u, hu, by simp [u], ?_⟩
  intro b hb a ha hab
  obtain ⟨c, _, rfl⟩ := mem_map.mp hb
  let i := (s.orderIsoOfFin rfl).symm ⟨a, ha⟩
  have hi : s.orderEmbOfFin rfl i = a := congrArg Subtype.val
    ((s.orderIsoOfFin rfl).apply_symm_apply ⟨a, ha⟩)
  have hle : (i : ℕ) ≤ (c : ℕ) := by
    have hc : f c = s.orderEmbOfFin rfl (Fin.castLE hT c) := rfl
    change a ≤ f c at hab
    rw [hc, ← hi] at hab
    exact (s.orderEmbOfFin rfl).le_iff_le.mp hab
  exact mem_map.mpr ⟨⟨i, hle.trans_lt c.isLt⟩, mem_univ _, by exact hi⟩

lemma pref_partition {s g : Finset ℕ} (hgs : g ⊆ s) (n : ℕ) :
    Disjoint (pref g n) (pref (s \ g) n) ∧
      pref g n ∪ pref (s \ g) n = pref s n := by
  constructor
  · exact disjoint_left.mpr fun a ha hb ↦ (mem_sdiff.mp (mem_filter.mp hb).1).2 (mem_filter.mp ha).1
  · ext a
    simp only [pref, mem_union, mem_filter, mem_sdiff]
    constructor
    · rintro (⟨ha, hn⟩ | ⟨⟨ha, _⟩, hn⟩)
      · exact ⟨hgs ha, hn⟩
      · exact ⟨ha, hn⟩
    · rintro ⟨ha, hn⟩
      by_cases hg : a ∈ g
      · exact Or.inl ⟨hg, hn⟩
      · exact Or.inr ⟨⟨ha, hg⟩, hn⟩

lemma compress (k W T : ℕ) (hTc : (2 * T * W + 1) ^ k < 2 ^ T)
    (v : ℕ → ℕ → ℤ) (s : Finset ℕ) (hv : ∀ a ∈ s, ∀ j, |v a j| ≤ W) :
    ∃ t ⊆ s, ∃ V : ℕ → ℕ → ℤ,
      (∀ a ∈ t, ∀ j, |V a j| ≤ T * W) ∧ (∀ a ∈ t, ∀ j < k, V a j = 0) ∧
      ∀ E : ℕ → ℤ, Signed E → ∃ e : ℕ → ℤ, Signed e ∧
        ∀ j n, |psum s v e j n - psum t V E j n| ≤ ((min (T - 1) (pref s n).card : ℕ) : ℤ) * W := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hs : T ≤ s.card
    · obtain ⟨u, hus, hc, hinit⟩ := initial_set s T hs
      obtain ⟨g, hgu, hg, p, hp, hpz⟩ := cancellation v u k W
        (fun a ha j _ ↦ hv a (hus ha) j) (by rwa [hc])
      have hgs := hgu.trans hus
      let b := g.max' hg
      have hb : b ∈ g := max'_mem _ _
      have hbs : b ∈ s := hgs hb
      have hlt : s \ g ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, ?_⟩
        intro he
        exact (mem_sdiff.mp (he.symm ▸ hbs)).2 hb
      obtain ⟨t, ht, U, hU, hUz, hround⟩ :=
        ih (s \ g) hlt (fun a ha ↦ hv a (mem_sdiff.mp ha).1)
      have hbt : b ∉ t := fun hx ↦ (mem_sdiff.mp (ht hx)).2 hb
      let V (a j : ℕ) : ℤ := if a = b then ∑ x ∈ g, p x * v x j else U a j
      refine ⟨insert b t, insert_subset hbs (ht.trans sdiff_subset), V, ?_, ?_, ?_⟩
      · intro a ha j
        rcases mem_insert.mp ha with rfl | ha'
        · simp only [V, if_pos rfl]
          exact (sum_abs_bound g v p j W (fun x hx ↦ hv x (hgs hx) j) hp).trans
            (by gcongr; exact_mod_cast hc ▸ card_le_card hgu)
        · have hne : a ≠ b := fun h ↦ hbt (h ▸ ha')
          simpa [V, hne] using hU a ha' j
      · intro a ha j hj
        rcases mem_insert.mp ha with rfl | ha'
        · simpa [V] using hpz j hj
        · have hne : a ≠ b := fun h ↦ hbt (h ▸ ha')
          simpa [V, hne] using hUz a ha' j hj
      · intro E hE
        obtain ⟨q, hq, hround'⟩ := hround E hE
        let e (a : ℕ) : ℤ := if a ∈ g then E b * p a else q a
        have he : Signed e := by
          intro a
          by_cases ha : a ∈ g
          · rcases hE b with h | h <;> rcases hp a with h' | h' <;> simp [e, ha, h, h']
          · simpa [e, ha] using hq a
        refine ⟨e, he, ?_⟩
        intro j n
        have hsplit := pref_partition hgs n
        have hsum : psum s v e j n = psum g v e j n + psum (s \ g) v q j n := by
          unfold psum
          rw [← hsplit.2, sum_union hsplit.1]
          congr 1
          apply sum_congr rfl
          intro a ha
          rw [show e a = q a from if_neg (mem_sdiff.mp (mem_filter.mp ha).1).2]
        have hkeep : (∑ a ∈ pref t n, E a * V a j) = psum t U E j n := by
          apply sum_congr rfl
          intro a ha
          have hne : a ≠ b := fun h ↦ hbt (h ▸ (mem_filter.mp ha).1)
          simp [V, hne]
        have hcount : (pref g n).card + (pref (s \ g) n).card = (pref s n).card := by
          rw [← card_union_of_disjoint hsplit.1, hsplit.2]
        by_cases hbn : b < n
        · have hgf : pref g n = g := filter_eq_self.mpr fun a ha ↦ (le_max' _ _ ha).trans_lt hbn
          have hsumg : psum g v e j n = E b * V b j := by
            simp only [psum, hgf, V, if_pos rfl, mul_sum]
            apply sum_congr rfl
            intro a ha
            simp [e, ha, mul_assoc]
          rw [hsum, hsumg, show psum (insert b t) V E j n =
            E b * V b j + ∑ a ∈ pref t n, E a * V a j by
              unfold psum pref
              rw [filter_insert, if_pos hbn, sum_insert (fun ha ↦ hbt (mem_filter.mp ha).1)]]
          change |E b * V b j + psum (s \ g) v q j n -
            (E b * V b j + ∑ a ∈ pref t n, E a * V a j)| ≤ _
          rw [hkeep, add_sub_add_left_eq_sub]
          exact (hround' j n).trans (by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast min_le_min_left _ (show (pref (s \ g) n).card ≤ (pref s n).card by omega))
        · have hsubset : pref s n ⊆ u := by
            intro a ha
            exact hinit b (hgu hb) a (mem_filter.mp ha).1 (by
              have := (mem_filter.mp ha).2
              omega)
          have hnot : b ∉ pref s n := fun ha ↦ hbn (mem_filter.mp ha).2
          have hcard : (pref s n).card ≤ T - 1 := by
            have hh := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hsubset, fun h ↦ hnot (h.symm ▸ hgu hb)⟩)
            omega
          rw [hsum, show psum (insert b t) V E j n = ∑ a ∈ pref t n, E a * V a j by
            unfold psum pref
            rw [filter_insert, if_neg hbn]]
          change |psum g v e j n + psum (s \ g) v q j n -
            ∑ a ∈ pref t n, E a * V a j| ≤ _
          rw [hkeep, add_sub_assoc, min_eq_right hcard]
          calc
            _ ≤ |psum g v e j n| + |psum (s \ g) v q j n - psum t U E j n| := abs_add_le _ _
            _ ≤ ((pref g n).card : ℤ) * W + ((pref (s \ g) n).card : ℤ) * W := by
              apply add_le_add
              · exact sum_abs_bound _ v e j W (fun a ha ↦ hv a (hgs (mem_filter.mp ha).1) j) he
              · exact (hround' j n).trans
                  (mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right _ _) (by positivity))
            _ = _ := by rw [← add_mul, ← Nat.cast_add, hcount]
    · refine ⟨∅, empty_subset _, fun _ _ ↦ 0, by simp, by simp, ?_⟩
      intro E hE
      refine ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, ?_⟩
      intro j n
      have hcard : (pref s n).card ≤ T - 1 := by
        have hh : (pref s n).card ≤ s.card := card_le_card (filter_subset (· < n) s)
        omega
      rw [min_eq_right hcard]
      simpa [psum, pref] using
        sum_abs_bound (pref s n) v (fun _ ↦ 1) j W
          (fun a ha ↦ hv a (mem_filter.mp ha).1 j) (fun _ ↦ Or.inl rfl)

end OMA.Erdos177
open Finset

namespace OMA.Erdos177

def level (i : ℕ) : ℕ := 2 ^ (2 ^ i)
def stepExp (i : ℕ) : ℕ := 2 ^ i + i + 4
def stepSize (i : ℕ) : ℕ := 2 ^ stepExp i
def weightExp (i : ℕ) : ℕ := ∑ j ∈ range i, stepExp j
def weight (i : ℕ) : ℕ := 2 ^ weightExp i

lemma w_succ (i : ℕ) : weight (i + 1) = stepSize i * weight i := by
  simp [weight, weightExp, sum_range_succ, pow_add, stepSize, mul_comm]

lemma geometric (i : ℕ) : (∑ j ∈ range i, (2 : ℕ) ^ j) + 1 = 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [sum_range_succ, pow_succ]; omega

lemma stepExp_le (i : ℕ) : stepExp i ≤ 5 * 2 ^ i := by
  have hi : i + 4 ≤ 4 * 2 ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]
      have hp : 0 < (2 : ℕ) ^ i := by positivity
      omega
  unfold stepExp
  omega

lemma pigeon_size (i : ℕ) : (2 * stepSize i * weight i + 1) ^ level i < 2 ^ stepSize i := by
  have hwe : weightExp i ≤ 5 * 2 ^ i := calc
    _ ≤ ∑ j ∈ range i, 5 * 2 ^ j := sum_le_sum fun j _ ↦ stepExp_le j
    _ ≤ _ := by
      rw [← mul_sum]
      have hh := geometric i
      omega
  let a := stepExp i + weightExp i + 2
  have hbase : 2 * stepSize i * weight i + 1 ≤ 2 ^ a := by
    have heq : (2 : ℕ) ^ a = 4 * (stepSize i * weight i) := by
      simp only [a, stepSize, weight, pow_add]
      ring
    rw [heq, Nat.mul_assoc]
    have hp : 0 < stepSize i * weight i := by unfold stepSize weight; positivity
    omega
  have ha : a * level i < stepSize i := by
    have hep := stepExp_le i
    have hi : 0 < (2 : ℕ) ^ i := by positivity
    have hh : a < 16 * 2 ^ i := by dsimp [a]; omega
    have hpos : 0 < level i := by unfold level; positivity
    have heq : stepSize i = (16 * 2 ^ i) * level i := by
      simp [stepSize, stepExp, level, pow_add]
      ring
    rw [heq]
    exact Nat.mul_lt_mul_of_pos_right hh hpos
  exact (Nat.pow_le_pow_left hbase _).trans_lt
    (by rw [← pow_mul]; exact Nat.pow_lt_pow_right (by omega) ha)

lemma staged (r i : ℕ) (v : ℕ → ℕ → ℤ) (s : Finset ℕ)
    (hv : ∀ a ∈ s, ∀ j, |v a j| ≤ weight i) :
    ∃ e, Signed e ∧ ∀ l < r, ∀ j < level (i + l), ∀ n,
      |psum s v e j n| ≤ (weight (i + l + 1) : ℤ) - weight i := by
  induction r generalizing i v s with
  | zero =>
    exact ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, by omega⟩
  | succ r ih =>
    obtain ⟨t, _, V, hV, hzero, hround⟩ :=
      compress (level i) (weight i) (stepSize i) (pigeon_size i) v s hv
    have hv' : ∀ a ∈ t, ∀ j, |V a j| ≤ weight (i + 1) := by
      simpa [w_succ, Nat.cast_mul] using hV
    obtain ⟨E, hE, hlevel⟩ := ih (i + 1) V t hv'
    obtain ⟨e, he, herr⟩ := hround E hE
    refine ⟨e, he, ?_⟩
    intro l hl j hj n
    have hstep : 0 < stepSize i := by unfold stepSize; positivity
    have habs : |psum s v e j n - psum t V E j n| ≤
        (weight (i + 1) : ℤ) - weight i := by
      apply (herr j n).trans
      have hcast : ((stepSize i - 1 : ℕ) : ℤ) = (stepSize i : ℤ) - 1 := by omega
      rw [w_succ, Nat.cast_mul, ← sub_one_mul, ← hcast]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast min_le_left (stepSize i - 1) (pref s n).card
    cases l with
    | zero =>
      have hz : psum t V E j n = 0 := by
        apply sum_eq_zero
        intro a ha
        rw [hzero a (mem_filter.mp ha).1 j (by simpa using hj), mul_zero]
      simpa [hz] using habs
    | succ l =>
      have hh := hlevel l (by omega) j (show j < level (i + 1 + l) by
        simpa [Nat.add_assoc, Nat.add_comm 1 l] using hj) n
      have hidx : i + 1 + l + 1 = i + (l + 1) + 1 := by omega
      rw [hidx] at hh
      have ht := abs_add_le (psum s v e j n - psum t V E j n) (psum t V E j n)
      rw [sub_add_cancel] at ht
      linarith

lemma signExists (v : ℕ → ℕ → ℤ) (hv : ∀ a j, |v a j| ≤ 1) :
    ∃ e, Signed e ∧ ∀ i j, j < level i → ∀ n,
      |psum (range n) v e j n| ≤ (weight (i + 1) : ℤ) := by
  classical
  let sign (x : Bool) : ℤ := if x then 1 else -1
  let A (i n j : ℕ) : Set (ℕ → Bool) := {e |
      |psum (range n) v (fun a ↦ sign (e a)) j n| ≤ (weight (i + 1) : ℤ)}
  have hclosed (i n j : ℕ) : IsClosed (A i n j) := by
    have hc : Continuous (fun e : ℕ → Bool ↦ psum (range n) v (fun a ↦ sign (e a)) j n) := by
      unfold psum
      fun_prop
    exact isClosed_le hc.abs continuous_const
  let U (q : ℕ) : Set (ℕ → Bool) := ⋂ i : Fin (q + 1), ⋂ n : Fin (q + 1),
    ⋂ j : Fin (level i), A i n j
  have huclosed (q : ℕ) : IsClosed (U q) := by
    exact isClosed_iInter fun i ↦ isClosed_iInter fun n ↦ isClosed_iInter fun j ↦ hclosed i n j
  have hnon (q : ℕ) : (U q).Nonempty := by
    obtain ⟨e, he, h⟩ := staged (q + 1) 0 v (range q) (by
      intro a ha j
      simpa [weight, weightExp] using hv a j)
    let b (a : ℕ) := decide (e a = 1)
    have hb : (fun a ↦ sign (b a)) = e := by
      funext a
      rcases he a with ha | ha <;> simp [sign, b, ha]
    refine ⟨b, ?_⟩
    simp only [U, Set.mem_iInter, A, Set.mem_ofPred_eq, hb]
    intro i n j
    have hh := h i i.isLt j (by simpa only [Nat.zero_add] using j.isLt) n
    simp only [Nat.zero_add] at hh
    have hf : pref (range q) (n : ℕ) = pref (range (n : ℕ)) (n : ℕ) := by
      ext a
      simp only [pref, mem_filter, mem_range]
      omega
    unfold psum at hh ⊢
    rw [← hf]
    linarith [show (0 : ℤ) ≤ weight 0 by positivity]
  have hdec : ∀ q, U (q + 1) ⊆ U q := by
    intro q e he
    simp only [U, Set.mem_iInter] at he ⊢
    intro i n j
    exact he (Fin.castSucc i) (Fin.castSucc n) j
  obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed U hdec
    hnon (huclosed 0).isCompact huclosed
  refine ⟨fun a ↦ sign (b a), fun a ↦ by cases h : b a <;> simp [sign, h], ?_⟩
  intro i j hj n
  have h := Set.mem_iInter.mp hb (i + n)
  simp only [U, Set.mem_iInter] at h
  exact h ⟨i, by omega⟩ ⟨n, by omega⟩ ⟨j, hj⟩

end OMA.Erdos177
open Finset OMA.S_erdos_177

namespace OMA.Erdos177

def incidence (n j : ℕ) : ℤ :=
  if n % (Nat.unpair j).1 = (Nat.unpair j).2 then 1 else 0

lemma incidence_abs (n j : ℕ) : |incidence n j| ≤ 1 := by
  unfold incidence
  split_ifs <;> norm_num

lemma progression_sub (f : ℕ → ℤ) (a d L : ℕ) (hd : 0 < d) :
    APSum f a d L =
      psum (range (a + L * d)) incidence f (Nat.pair d (a % d)) (a + L * d) -
        psum (range a) incidence f (Nat.pair d (a % d)) a := by
  let G (b : ℕ) : ℤ := if b % d = a % d then f b else 0
  have hpref (n : ℕ) :
      psum (range n) incidence f (Nat.pair d (a % d)) n = ∑ b ∈ range n, G b := by
    unfold psum pref
    rw [filter_eq_self.mpr (fun i hi ↦ mem_range.mp hi)]
    apply sum_congr rfl
    intro i _
    simp [incidence, Nat.unpair_pair, G, mul_ite]
  rw [hpref, hpref, sum_range_add]
  simp only [add_sub_cancel_left]
  unfold APSum
  let u := (range (L * d)).filter (fun j ↦ d ∣ j)
  have hm (j : ℕ) : (a + j) % d = a % d ↔ d ∣ j := by
    change a + j ≡ a [MOD d] ↔ d ∣ j
    rw [Nat.ModEq.comm]
    exact Nat.left_modEq_add_iff
  have hg : (∑ j ∈ range (L * d), G (a + j)) = ∑ j ∈ u, f (a + j) := by
    simp only [G, hm, u, sum_filter]
  rw [hg]
  apply sum_bij (fun i _ ↦ i * d)
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_right (mem_range.mp hi) hd),
      dvd_mul_left d i⟩
  · intro i hi k hk heq
    exact Nat.eq_of_mul_eq_mul_right hd heq
  · intro b hb
    obtain ⟨hbl, q, hq⟩ := mem_filter.mp hb
    subst b
    refine ⟨q, mem_range.mpr ?_, Nat.mul_comm _ _⟩
    exact (Nat.mul_lt_mul_left hd).mp (by simpa [mul_comm] using mem_range.mp hbl)
  · intro i hi
    rfl

end OMA.Erdos177
open Finset Filter OMA.S_erdos_177
open scoped Topology

namespace OMA.Erdos177

lemma weight_mono : Monotone weight := by
  apply monotone_nat_of_le_succ
  intro i
  rw [w_succ]
  have hi : 0 < stepSize i := by unfold stepSize; positivity
  simpa using (Nat.mul_le_mul_right (weight i) hi)

lemma weightExp_bound (i : ℕ) : weightExp (i + 1) ≤ 2 ^ (i + 1) + (i + 5) ^ 2 := by
  simp only [weightExp, stepExp, sum_add_distrib]
  have h1 := geometric (i + 1)
  have h2 : (∑ j ∈ range (i + 1), j) ≤ (i + 1) * i := by
    calc
      _ ≤ ∑ _ ∈ range (i + 1), i := sum_le_sum fun j hj ↦ by
        have := mem_range.mp hj
        omega
      _ = _ := by simp
  simp only [sum_const, card_range, nsmul_eq_mul]
  nlinarith

lemma levelBound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∃ i : ℕ,
      4 * d ^ 2 < level i ∧ (weight (i + 1) : ℝ) ≤ C * (d : ℝ) ^ (8 + ε) := by
  have ht0 := tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1 : ℝ) < 2 by norm_num)
  have ht1 : Tendsto (fun i : ℕ ↦ ((i : ℝ) + 5) ^ 2 / (2 : ℝ) ^ i) atTop (𝓝 0) := by
    have hh : Tendsto (fun i : ℕ ↦ 36 * ((i : ℝ) ^ 2 / (2 : ℝ) ^ i)) atTop (𝓝 (36 * 0)) :=
      tendsto_const_nhds.mul ht0
    rw [mul_zero] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · exact Eventually.of_forall fun i ↦ by positivity
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with i hi
      have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hii : (i : ℝ) + 5 ≤ 6 * (i : ℝ) := by linarith
      exact (pow_le_pow_left₀ (by positivity) hii 2).trans_eq (by ring)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (ht1.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))
  let I := max J 1
  let p : ℝ := 4 + ε / 2
  let C : ℝ := (weight (I + 1) : ℝ) + (4 : ℝ) ^ p
  have hCw : (weight (I + 1) : ℝ) ≤ C := le_add_of_nonneg_right (by positivity)
  have hCp : (4 : ℝ) ^ p ≤ C := le_add_of_nonneg_left (by positivity)
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hCpos, ?_⟩
  intro d hd
  have hex : ∃ i, 4 * d ^ 2 < level i := by
    let b := 4 * d ^ 2
    exact ⟨b, b.lt_two_pow_self.trans (2 ^ b).lt_two_pow_self⟩
  let i := Nat.find hex
  have hi : 4 * d ^ 2 < level i := Nat.find_spec hex
  refine ⟨i, hi, ?_⟩
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  by_cases hlarge : I ≤ i
  · have hip : 0 < i := lt_of_lt_of_le (by dsimp [I]; omega) hlarge
    have hprev : level (i - 1) ≤ 4 * d ^ 2 := by
      apply le_of_not_gt
      intro hh
      have := Nat.find_min' hex hh
      omega
    have hiJ : J ≤ i := (le_max_left J 1).trans hlarge
    have hj := hJ i hiJ
    have hpoly : ((i : ℝ) + 5) ^ 2 ≤ ε / 4 * (2 : ℝ) ^ i :=
      ((div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ i)).mp hj).le
    have hW : (weightExp (i + 1) : ℝ) ≤ p * (2 : ℝ) ^ (i - 1) := by
      have hw : (weightExp (i + 1) : ℝ) ≤ (2 : ℝ) ^ (i + 1) + ((i : ℝ) + 5) ^ 2 := by
        exact_mod_cast weightExp_bound i
      have h1 : i + 1 = (i - 1) + 2 := by omega
      have h2 : i = (i - 1) + 1 := by omega
      have hh1 : (2 : ℝ) ^ (i + 1) = (2 : ℝ) ^ (i - 1) * 4 := by
        rw [h1, pow_add]
        norm_num
      rw [hh1] at hw
      rw [show (2 : ℝ) ^ i = (2 : ℝ) ^ (i - 1) * 2 by nth_rw 1 [h2]; rw [pow_succ]] at hpoly
      dsimp [p]
      nlinarith only [hw, hpoly]
    have hprevR : (level (i - 1) : ℝ) ≤ 4 * (d : ℝ) ^ 2 := by exact_mod_cast hprev
    have hdp : (0 : ℝ) ≤ d := by positivity
    have hp : 0 ≤ p := by dsimp [p]; positivity
    calc
      (weight (i + 1) : ℝ) = (2 : ℝ) ^ (weightExp (i + 1) : ℝ) := by
        simp [weight, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ (p * (2 : ℝ) ^ (i - 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hW
      _ = (level (i - 1) : ℝ) ^ p := by
        have hc : ((2 ^ (i - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (i - 1) := by norm_cast
        rw [← hc, mul_comm, Real.rpow_mul (by positivity : 0 ≤ (2 : ℝ)), Real.rpow_natCast]
        simp [level]
      _ ≤ (4 * (d : ℝ) ^ 2) ^ p := Real.rpow_le_rpow (by positivity) hprevR hp
      _ = (4 : ℝ) ^ p * (d : ℝ) ^ (8 + ε) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul hdp]
        congr 2
        dsimp [p]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCp (by positivity)
  · have hw : (weight (i + 1) : ℝ) ≤ weight (I + 1) := by
      exact_mod_cast weight_mono (show i + 1 ≤ I + 1 by omega)
    have hpow : (1 : ℝ) ≤ (d : ℝ) ^ (8 + ε) := Real.one_le_rpow hdR (by positivity)
    exact (hw.trans hCw).trans (le_mul_of_one_le_right hCpos.le hpow)

theorem upper :
    ∀ ε : ℝ, 0 < ε → ∃ f : ℕ → ℤ, IsSign f ∧ ∃ C : ℝ, 0 < C ∧
      ∀ d : ℕ, 1 ≤ d → DiscBound f d (C * (d : ℝ) ^ (8 + ε)) := by
  intro ε hε
  obtain ⟨f, hf, hF⟩ := signExists incidence incidence_abs
  obtain ⟨C, hC, hbound⟩ := levelBound ε hε
  refine ⟨f, fun n _ ↦ hf n, 2 * C, by positivity, ?_⟩
  intro d hd a L ha
  obtain ⟨i, hi, hW⟩ := hbound d hd
  let j := Nat.pair d (a % d)
  have hj : j < level i := by
    have hmod := Nat.mod_lt a (show 0 < d from hd)
    have hh : j ≤ 4 * d ^ 2 := by
      unfold j Nat.pair
      rw [if_neg (not_lt_of_ge hmod.le)]
      nlinarith
    exact hh.trans_lt hi
  have h1 := hF i j hj (a + L * d)
  have h2 := hF i j hj a
  have hsum : |APSum f a d L| ≤ 2 * (weight (i + 1) : ℤ) := by
    rw [progression_sub f a d L hd]
    exact (abs_sub _ _).trans (by linarith)
  have hsum' : |(APSum f a d L : ℝ)| ≤ 2 * (weight (i + 1) : ℝ) := by exact_mod_cast hsum
  exact hsum'.trans (by linarith)

end OMA.Erdos177

theorem OMA.solution : type_of% @OMA.S_erdos_177.main := by
  exact ⟨OMA.Erdos177.upper, OMA.Erdos177.lower⟩
