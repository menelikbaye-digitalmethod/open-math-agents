import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R2
import Mathlib

/-!
# Roth's density increment from one large Fourier coefficient

Step `Erdos138.erdos_138.variants.upper.R1.H2.R2.H2`: if the balanced function of
`A ⊆ {1, …, N}` (viewed in `ZMod P`, `P > 2N`) has a normalized Fourier coefficient of size at
least `4η`, then `A` has density at least `δ + η` on an arithmetic progression of length at least
`N^η` inside `{1, …, N}`.

Proof (the classical Roth argument, with an averaging over all translates instead of a partition):
1. Rewrite the DFT coefficient as `F = ∑_{y=1}^{N} G(y) e(-yα)` with `α = ξ/P`, so `‖F‖ ≥ 8ηN`.
2. Dirichlet: pick `1 ≤ q ≤ ⌊√N⌋` with `‖qα‖ ≤ 1/(⌊√N⌋+1)`, and let `M = ⌊η√N/2⌋`.
3. Average over the windows `a + q, …, a + Mq` for all integer `a ∈ [-qM, N)`: each `y` is hit
   exactly `M` times, and the phase is nearly constant on each window, so
   `M‖F‖ ≤ ∑_a |S_a| + 2πNM²/(⌊√N⌋+1)`, where `S_a` is the window sum of `G`.
4. Since `∑_a S_a = 0`, `∑_a |S_a| = 2∑_a max(S_a, 0)`; windows sticking out of `[1, N]` are at most
   `2qM` many, so some window inside `[1, N]` has `S_a ≥ ηM`, which is the density increment.
5. `(64/η)^8 ≤ N` gives `M ≥ 32 N^{3/8} - 1 ≥ N^{1/8} ≥ N^η`.
-/

-- Step Erdos138.erdos_138.variants.upper.R1.H2.R2.H2: hypothesis H2 of reduction Erdos138.erdos_138.variants.upper.R1.H2.R2
-- Credit: @kaceymon

open Finset
open scoped BigOperators Classical

namespace OMA.Erdos138H2Roth

open Real

/-- Translating a window of integers: the shifted window covers the support. -/
lemma shift_sum {β : Type*} [AddCommMonoid β] (H : ℤ → β) (N : ℕ) (L c : ℤ)
    (hc1 : 1 ≤ c) (hcL : c ≤ L) (hH : ∀ y, y ∉ Icc (1:ℤ) N → H y = 0) :
    ∑ a ∈ Ico (-L) (N:ℤ), H (a + c) = ∑ y ∈ Icc (1:ℤ) N, H y := by
  have h1 : ∑ a ∈ Ico (-L) (N:ℤ), H (a + c) = ∑ y ∈ Ico (-L + c) (N + c), H y := by
    rw [← map_add_right_Ico, sum_map]; rfl
  rw [h1]
  symm
  apply sum_subset
  · intro y hy; simp only [mem_Icc, mem_Ico] at *; omega
  · intro y _ hy; exact hH y hy

lemma sum_zmod_val (P : ℕ) [NeZero P] {β : Type*} [AddCommMonoid β] (h : ℕ → β) :
    ∑ x : ZMod P, h x.val = ∑ y ∈ range P, h y := by
  rcases P with _ | n
  · exact absurd rfl (NeZero.ne 0)
  · exact Fin.sum_univ_eq_sum_range h (n+1)

lemma range_to_Icc {β : Type*} [AddCommMonoid β] (K : ℤ → β) (N P : ℕ) (hNP : N < P)
    (hK : ∀ y, y ∉ Icc (1:ℤ) N → K y = 0) :
    ∑ y ∈ range P, K (y : ℤ) = ∑ y ∈ Icc (1:ℤ) N, K y := by
  have : ∑ y ∈ range P, K (y : ℤ) = ∑ y ∈ (range P).map Nat.castEmbedding, K y := by
    rw [sum_map]; rfl
  rw [this]
  symm
  apply sum_subset
  · intro y hy
    simp only [mem_Icc] at hy
    simp only [mem_map, mem_range, Nat.castEmbedding_apply]
    exact ⟨y.toNat, by omega, by omega⟩
  · intro y _ hy; exact hK y hy

theorem roth_increment : OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2.H2 := by
  intro N P _ η hN hP hη hη64 hNη A hA δ f hxi
  obtain ⟨ξ, hξ⟩ := hxi
  -- basic real facts
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0:ℝ) < N := by linarith
  have hAcard : (A.card : ℝ) ≤ N := by
    have := card_le_card hA; simp at this; exact_mod_cast this
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    show (A.card : ℝ) / N ≤ 1
    rw [div_le_one hNpos]; exact hAcard
  have hδN : δ * N = A.card := by
    show (A.card : ℝ) / N * N = A.card
    field_simp
  -- the integer-indexed balanced function
  set A' : Finset ℤ := A.map Nat.castEmbedding with hA'
  have hA'sub : ∀ y ∈ A', y ∈ Icc (1:ℤ) N := by
    intro y hy
    simp only [hA', mem_map, Nat.castEmbedding_apply] at hy
    obtain ⟨n, hn, rfl⟩ := hy
    have := hA hn
    simp only [mem_Icc] at this ⊢
    omega
  let G : ℤ → ℝ := fun y => (if y ∈ A' then 1 else 0) - δ * (if y ∈ Icc (1:ℤ) N then 1 else 0)
  have hGsupp : ∀ y, y ∉ Icc (1:ℤ) N → G y = 0 := by
    intro y hy
    have : y ∉ A' := fun h => hy (hA'sub y h)
    simp only [G, if_neg this, if_neg hy]; ring
  have hGabs : ∀ y, |G y| ≤ 1 := by
    intro y
    by_cases h1 : y ∈ A'
    · have h2 := hA'sub y h1
      simp only [G, h1, h2, if_true]
      rw [abs_le]; constructor <;> linarith
    · simp only [G, h1, if_false]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hGle : ∀ y, G y ≤ 1 := fun y => (abs_le.mp (hGabs y)).2
  have hGsum : ∑ y ∈ Icc (1:ℤ) N, G y = 0 := by
    simp only [G, sum_sub_distrib, ← mul_sum, sum_boole]
    have e1 : (Icc (1:ℤ) N).filter (fun y => y ∈ A') = A' := by
      ext y; simp only [mem_filter]; constructor
      · exact fun h => h.2
      · exact fun h => ⟨hA'sub y h, h⟩
    have e2 : (Icc (1:ℤ) N).filter (fun y => y ∈ Icc (1:ℤ) N) = Icc (1:ℤ) N := by
      ext y; simp
    rw [e1, e2, Int.card_Icc, hA', card_map]
    simp only [add_sub_cancel_right, Int.toNat_natCast]
    linarith
  -- phases
  set α : ℝ := (ξ.val : ℝ) / P with hα
  let θ : ℤ → ℝ := fun y => -(2 * π * ((y : ℝ) * α))
  let E : ℤ → ℂ := fun y => Complex.exp (Complex.I * (θ y : ℂ))
  have hEnorm : ∀ y, ‖E y‖ = 1 := fun y => Complex.norm_exp_I_mul_ofReal _
  have hEadd : ∀ a b, E (a + b) = E a * E b := by
    intro a b
    simp only [E, θ, ← Complex.exp_add]
    congr 1
    push_cast; ring
  -- the Fourier coefficient as an integer sum
  set F : ℂ := ∑ y ∈ Icc (1:ℤ) N, (G y : ℂ) * E y with hF
  have hP0 : 0 < P := by omega
  have hPpos : (0:ℝ) < P := by exact_mod_cast hP0
  have hdft : ZMod.dft (fun x => (f x : ℂ)) ξ = F := by
    rw [ZMod.dft_apply]
    have hterm : ∀ x : ZMod P, ZMod.stdAddChar (-(x * ξ)) • (f x : ℂ) =
        (G (x.val : ℤ) : ℂ) * E (x.val : ℤ) := by
      intro x
      have hfx : f x = G (x.val : ℤ) := by
        have i1 : (x.val ∈ A) ↔ ((x.val : ℤ) ∈ A') := by
          simp only [hA', mem_map, Nat.castEmbedding_apply, Nat.cast_inj, exists_eq_right]
        have i2 : (x.val ∈ Icc 1 N) ↔ ((x.val : ℤ) ∈ Icc (1:ℤ) N) := by
          simp only [mem_Icc]; omega
        simp only [f, G]
        rw [if_congr i1 rfl rfl, if_congr i2 rfl rfl]
      have hch : (ZMod.stdAddChar (-(x * ξ)) : ℂ) = E (x.val : ℤ) := by
        have hc : -(x * ξ) = (((-((x.val : ℤ) * (ξ.val : ℤ))) : ℤ) : ZMod P) := by
          push_cast
          simp
        rw [ZMod.stdAddChar_apply, hc, ZMod.toCircle_intCast]
        simp only [E, θ, hα]
        congr 1
        have : (P : ℂ) ≠ 0 := by exact_mod_cast hPpos.ne'
        push_cast
        field_simp
      rw [smul_eq_mul, hch, hfx, mul_comm]
    rw [Finset.sum_congr rfl (fun x _ => hterm x)]
    rw [sum_zmod_val P (fun y => (G (y : ℤ) : ℂ) * E (y : ℤ))]
    exact range_to_Icc (fun y => (G y : ℂ) * E y) N P (by omega)
      (fun y hy => by simp [hGsupp y hy])
  have hFbig : 8 * η * N ≤ ‖F‖ := by
    rw [hdft, norm_div, Complex.norm_natCast] at hξ
    rw [le_div_iff₀ hPpos] at hξ
    have : (2 * N : ℝ) < P := by exact_mod_cast hP
    nlinarith
  -- Dirichlet approximation
  set Q : ℕ := Nat.sqrt N with hQdef
  have hQpos : 0 < Q := Nat.sqrt_pos.mpr hN
  obtain ⟨j, k, hk0, hkQ, hkα⟩ := Real.exists_int_int_abs_mul_sub_le α hQpos
  obtain ⟨q, hqk⟩ : ∃ q : ℕ, (q : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg hk0.le⟩
  have hq1 : 1 ≤ q := by omega
  have hqQ : q ≤ Q := by omega
  set s : ℝ := Real.sqrt N with hs
  have hs2 : s * s = N := Real.mul_self_sqrt hNpos.le
  have hs0 : 0 < s := Real.sqrt_pos.mpr hNpos
  have hQs : (Q : ℝ) ≤ s := Real.nat_sqrt_le_real_sqrt
  have hsQ : s < Q + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hqs : (q:ℝ) ≤ s := le_trans (by exact_mod_cast hqQ) hQs
  have hkαq : |(q:ℝ) * α - j| ≤ 1 / (Q + 1) := by
    have : ((k:ℤ):ℝ) = (q:ℝ) := by rw [← hqk, Int.cast_natCast]
    rw [← this]; exact hkα
  -- the progression length
  set M : ℕ := ⌊η * s / 2⌋₊ with hMdef
  have hMle : (M:ℝ) ≤ η * s / 2 := Nat.floor_le (by positivity)
  have hMgt : η * s / 2 < M + 1 := Nat.lt_floor_add_one _
  set u : ℝ := (N:ℝ) ^ ((1:ℝ)/8) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hNpos _
  have hu8 : u ^ 8 = N := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  have hu1 : 1 ≤ u := Real.one_le_rpow hNr (by norm_num)
  have hsu : s = u ^ 4 := by
    rw [hs, ← hu8, show u ^ 8 = (u ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hηu : 64 ≤ η * u := by
    have h := Real.rpow_le_rpow (by positivity) hNη (by norm_num : (0:ℝ) ≤ 1/8)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
    norm_num at h
    rw [div_le_iff₀ hη] at h
    linarith
  have hNηu : (N:ℝ) ^ η ≤ u := by
    rw [hu]; exact Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
  have hbigM : 32 * u ^ 3 ≤ η * s / 2 := by
    rw [hsu]
    have : 64 * u ^ 3 ≤ η * u * u ^ 3 := mul_le_mul_of_nonneg_right hηu (by positivity)
    have e : η * u ^ 4 = η * u * u ^ 3 := by ring
    linarith
  have hu3 : u ≤ u ^ 3 := by
    have h2 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
    have : u * 1 ≤ u * u ^ 2 := mul_le_mul_of_nonneg_left h2 hu0.le
    have e : u * u ^ 2 = u ^ 3 := by ring
    linarith
  have hNηM : (N:ℝ) ^ η ≤ M := by linarith
  have hM1 : 1 ≤ M := by
    have : (1:ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hMpos : (0:ℝ) < M := by exact_mod_cast hM1
  -- windows of translates
  obtain ⟨L, hL⟩ : ∃ L : ℤ, L = (q:ℤ) * M := ⟨_, rfl⟩
  have hLr : (L:ℝ) = (q:ℝ) * M := by rw [hL]; push_cast; ring
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  set X : Finset ℤ := Ico (-L) (N:ℤ) with hX
  let S : ℤ → ℝ := fun a => ∑ i ∈ Icc 1 M, G (a + (i:ℤ) * q)
  have hc1 : ∀ i ∈ Icc 1 M, (1:ℤ) ≤ (i:ℤ) * q := by
    intro i hi
    have h1 : (1:ℤ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
    have h2 : (1:ℤ) ≤ q := by exact_mod_cast hq1
    calc (1:ℤ) = 1 * 1 := by norm_num
      _ ≤ (i:ℤ) * q := mul_le_mul h1 h2 (by norm_num) (by positivity)
  have hcL : ∀ i ∈ Icc 1 M, (i:ℤ) * q ≤ L := by
    intro i hi
    have h1 : (i:ℤ) ≤ M := by exact_mod_cast (mem_Icc.mp hi).2
    have h2 : (0:ℤ) ≤ q := by positivity
    rw [hL, mul_comm (q:ℤ)]; exact mul_le_mul_of_nonneg_right h1 h2
  have hqM : (q:ℝ) * M ≤ η * N / 2 := by
    calc (q:ℝ) * M ≤ s * (η * s / 2) := mul_le_mul hqs hMle (by positivity) hs0.le
      _ = η * N / 2 := by rw [← hs2]; ring
  have hNM : (N:ℝ) * M / (Q + 1) ≤ η * N / 2 := by
    have hQ1 : (0:ℝ) < Q + 1 := by positivity
    rw [div_le_iff₀ hQ1]
    have : (N:ℝ) * M ≤ s * (Q + 1) * M := by
      apply mul_le_mul_of_nonneg_right _ hMpos.le
      rw [← hs2]; exact mul_le_mul_of_nonneg_left hsQ.le hs0.le
    have h2 : s * M ≤ η * N / 2 := by
      calc s * M ≤ s * (η * s / 2) := mul_le_mul_of_nonneg_left hMle hs0.le
        _ = η * N / 2 := by rw [← hs2]; ring
    nlinarith
  have hS_sum : ∑ a ∈ X, S a = 0 := by
    simp only [S]
    rw [sum_comm]
    apply sum_eq_zero
    intro i hi
    rw [shift_sum G N L _ (hc1 i hi) (hcL i hi) hGsupp, hGsum]
  have havg : (M : ℂ) * F =
      ∑ i ∈ Icc 1 M, ∑ a ∈ X, (G (a + (i:ℤ)*q) : ℂ) * E (a + (i:ℤ)*q) := by
    have : ∀ i ∈ Icc 1 M, ∑ a ∈ X, (G (a + (i:ℤ)*q) : ℂ) * E (a + (i:ℤ)*q) = F := by
      intro i hi
      exact shift_sum (fun y => (G y : ℂ) * E y) N L _ (hc1 i hi) (hcL i hi)
        (fun y hy => by simp [hGsupp y hy])
    rw [sum_congr rfl this, sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have hsplit : ∑ i ∈ Icc 1 M, ∑ a ∈ X, (G (a + (i:ℤ)*q) : ℂ) * E (a + (i:ℤ)*q) =
      ∑ a ∈ X, E a * (S a : ℂ) +
        ∑ i ∈ Icc 1 M, ∑ a ∈ X, (G (a + (i:ℤ)*q) : ℂ) * E a * (E ((i:ℤ)*q) - 1) := by
    have e1 : ∀ (i : ℕ) (a : ℤ), (G (a + (i:ℤ)*q) : ℂ) * E (a + (i:ℤ)*q) =
        (G (a + (i:ℤ)*q) : ℂ) * E a + (G (a + (i:ℤ)*q) : ℂ) * E a * (E ((i:ℤ)*q) - 1) := by
      intro i a; rw [hEadd]; ring
    simp only [e1, sum_add_distrib]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl; intro a _
    simp only [S]; push_cast; rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  have hphase : ∀ i ∈ Icc 1 M, ‖E ((i:ℤ)*q) - 1‖ ≤ 2 * π * M / (Q + 1) := by
    intro i hi
    have hiM : (i:ℝ) ≤ M := by exact_mod_cast (mem_Icc.mp hi).2
    have hE : E ((i:ℤ)*q) =
        Complex.exp (Complex.I * ((-(2 * π * (i * ((q:ℝ) * α - j)))) : ℝ)) := by
      simp only [E, θ]
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-((i:ℤ) * j), ?_⟩
      push_cast; ring
    rw [hE]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos,
      Nat.abs_cast]
    calc 2 * π * (i * |(q:ℝ) * α - j|) ≤ 2 * π * (M * (1 / (Q + 1))) := by gcongr
      _ = 2 * π * M / (Q + 1) := by ring
  have hbound : (M:ℝ) * ‖F‖ ≤ ∑ a ∈ X, |S a| + M * (N * (2 * π * M / (Q + 1))) := by
    have h1 : (M:ℝ) * ‖F‖ = ‖(M:ℂ) * F‖ := by rw [norm_mul, Complex.norm_natCast]
    rw [h1, havg, hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (le_of_eq ?_)
      apply sum_congr rfl; intro a _
      rw [norm_mul, hEnorm, one_mul, Complex.norm_real, Real.norm_eq_abs]
    · refine (norm_sum_le _ _).trans ?_
      have : ∀ i ∈ Icc 1 M, ‖∑ a ∈ X, (G (a + (i:ℤ)*q) : ℂ) * E a * (E ((i:ℤ)*q) - 1)‖ ≤
          N * (2 * π * M / (Q + 1)) := by
        intro i hi
        refine (norm_sum_le _ _).trans ?_
        calc ∑ a ∈ X, ‖(G (a + (i:ℤ)*q) : ℂ) * E a * (E ((i:ℤ)*q) - 1)‖
            ≤ ∑ a ∈ X, |G (a + (i:ℤ)*q)| * (2 * π * M / (Q + 1)) := by
              apply sum_le_sum; intro a _
              rw [norm_mul, norm_mul, hEnorm, mul_one, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hphase i hi) (abs_nonneg _)
          _ = (∑ y ∈ Icc (1:ℤ) N, |G y|) * (2 * π * M / (Q + 1)) := by
              rw [← sum_mul, shift_sum (fun y => |G y|) N L _ (hc1 i hi) (hcL i hi)
                (fun y hy => by simp [hGsupp y hy])]
          _ ≤ N * (2 * π * M / (Q + 1)) := by
              gcongr
              calc ∑ y ∈ Icc (1:ℤ) N, |G y| ≤ ∑ y ∈ Icc (1:ℤ) N, (1:ℝ) :=
                    sum_le_sum (fun y _ => hGabs y)
                _ = N := by simp [Int.card_Icc]
      refine (sum_le_sum this).trans (le_of_eq ?_)
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have key : ∃ a ∈ X, 0 ≤ a ∧ a + L ≤ N ∧ η * M ≤ S a := by
    by_contra hno
    push Not at hno
    have hSle : ∀ a, S a ≤ M := by
      intro a
      calc S a ≤ ∑ i ∈ Icc 1 M, (1:ℝ) := sum_le_sum (fun i _ => hGle _)
        _ = M := by simp
    have hηM : 0 ≤ η * M := by positivity
    have hpos : ∀ a ∈ X, max (S a) 0 ≤
        η * M + (if 0 ≤ a ∧ a + L ≤ N then (0:ℝ) else (M:ℝ)) := by
      intro a ha
      split_ifs with hin
      · have := hno a ha hin.1 hin.2
        rw [max_le_iff]; constructor <;> linarith
      · rw [max_le_iff]; constructor <;> linarith [hSle a]
    have habs : ∑ a ∈ X, |S a| = 2 * ∑ a ∈ X, max (S a) 0 := by
      have : ∀ a, |S a| = 2 * max (S a) 0 - S a := by
        intro a; rcases le_total 0 (S a) with h | h
        · rw [abs_of_nonneg h, max_eq_left h]; ring
        · rw [abs_of_nonpos h, max_eq_right h]; ring
      simp only [this, sum_sub_distrib, ← mul_sum, hS_sum, sub_zero]
    have hcardX : (X.card : ℝ) = N + q * M := by
      rw [hX, Int.card_Ico]
      have : ((N:ℤ) - -L).toNat = N + L.toNat := by omega
      rw [this]; push_cast
      rw [show ((L.toNat : ℕ) : ℝ) = (L : ℝ) by
        rw [show ((L.toNat : ℕ) : ℝ) = (((L.toNat : ℕ) : ℤ) : ℝ) by push_cast; rfl,
          Int.toNat_of_nonneg hL0], hLr]
    have hcount : ∑ a ∈ X, (if 0 ≤ a ∧ a + L ≤ N then (0:ℝ) else (M:ℝ)) ≤ 2 * (q * M) * M := by
      rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
      have hsub : X.filter (fun a => ¬ (0 ≤ a ∧ a + L ≤ N)) ⊆ Ico (-L) 0 ∪ Ico ((N:ℤ) - L + 1) N := by
        intro a ha
        simp only [hX, mem_filter, mem_Ico, mem_union] at ha ⊢
        omega
      have hc := (card_le_card hsub).trans (card_union_le _ _)
      rw [Int.card_Ico, Int.card_Ico] at hc
      have hc' : (X.filter (fun a => ¬ (0 ≤ a ∧ a + L ≤ N))).card ≤ 2 * L.toNat := by omega
      have hc'' : ((X.filter (fun a => ¬ (0 ≤ a ∧ a + L ≤ N))).card : ℝ) ≤ 2 * (q * M) := by
        have : (((X.filter (fun a => ¬ (0 ≤ a ∧ a + L ≤ N))).card : ℤ) : ℝ) ≤ ((2 * L : ℤ) : ℝ) := by
          exact_mod_cast (show ((X.filter (fun a => ¬ (0 ≤ a ∧ a + L ≤ N))).card : ℤ) ≤ 2 * L by omega)
        push_cast at this; rw [hLr] at this; exact this
      exact mul_le_mul_of_nonneg_right hc'' hMpos.le
    have hsumpos : ∑ a ∈ X, max (S a) 0 ≤ X.card * (η * M) + 2 * (q * M) * M := by
      calc ∑ a ∈ X, max (S a) 0
          ≤ ∑ a ∈ X, (η * M + (if 0 ≤ a ∧ a + L ≤ N then (0:ℝ) else (M:ℝ))) := sum_le_sum hpos
        _ = X.card * (η * M) + ∑ a ∈ X, (if 0 ≤ a ∧ a + L ≤ N then (0:ℝ) else (M:ℝ)) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        _ ≤ _ := by linarith [hcount]
    rw [habs] at hbound
    rw [hcardX] at hsumpos
    -- arithmetic contradiction
    have p0 : (M:ℝ) * (8 * η * N) ≤ M * ‖F‖ := mul_le_mul_of_nonneg_left hFbig hMpos.le
    have p1 : (q:ℝ) * M * M ≤ η * N / 2 * M := mul_le_mul_of_nonneg_right hqM hMpos.le
    have p2 : η * ((q:ℝ) * M * M) ≤ η * (η * N / 2 * M) := mul_le_mul_of_nonneg_left p1 hη.le
    have p3 : (M:ℝ) * (N * (2 * π * M / (Q + 1))) = 2 * π * M * (N * M / (Q + 1)) := by ring
    have p4 : 2 * π * M * (N * M / (Q + 1)) ≤ 2 * π * M * (η * N / 2) :=
      mul_le_mul_of_nonneg_left hNM (by positivity)
    have p5 : π * (M * (η * N)) ≤ 3.15 * (M * (η * N)) :=
      mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (by positivity)
    have p6 : η * (η * N / 2 * M) ≤ (1/64) * (η * N / 2 * M) :=
      mul_le_mul_of_nonneg_right hη64 (by positivity)
    have p7 : 0 < M * (η * N) := by positivity
    linarith
  obtain ⟨a, haX, ha0, haL, haS⟩ := key
  have hta : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha0
  have hmemI : ∀ i ∈ Icc 1 M, a + (i:ℤ) * q ∈ Icc (1:ℤ) N := by
    intro i hi
    have := hc1 i hi; have := hcL i hi
    rw [mem_Icc]; constructor <;> linarith
  refine ⟨a.toNat, q, M, hq1, hM1, hNηM, ?_, ?_⟩
  · intro i hi
    have h := hmemI i hi
    rw [mem_Icc] at h ⊢
    have e : (((a.toNat + i * q : ℕ)) : ℤ) = a + (i:ℤ) * q := by push_cast; rw [hta]
    constructor <;> omega
  · have hSa : S a = (((Icc 1 M).filter fun i => a.toNat + i*q ∈ A).card : ℝ) - δ * M := by
      simp only [S]
      have : ∀ i ∈ Icc 1 M, G (a + (i:ℤ)*q) = (if a.toNat + i*q ∈ A then 1 else 0) - δ := by
        intro i hi
        have hiff : (a + (i:ℤ)*q ∈ A') ↔ (a.toNat + i*q ∈ A) := by
          have e : a + (i:ℤ)*q = ((a.toNat + i*q : ℕ) : ℤ) := by push_cast; rw [hta]
          rw [e]
          simp only [hA', mem_map, Nat.castEmbedding_apply, Nat.cast_inj, exists_eq_right]
        simp only [G, if_pos (hmemI i hi), mul_one]
        rw [if_congr hiff rfl rfl]
      rw [sum_congr rfl this, sum_sub_distrib, sum_boole, sum_const, Nat.card_Icc]
      simp [mul_comm]
    have : η * M ≤ (((Icc 1 M).filter fun i => a.toNat + i*q ∈ A).card : ℝ) - δ * M := hSa ▸ haS
    linarith

end OMA.Erdos138H2Roth

theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2.H2 :=
  OMA.Erdos138H2Roth.roth_increment
