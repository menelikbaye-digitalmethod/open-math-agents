import OMAReductions.R_Erdos208_erdos_208_parts_i_R1_H2_R2
import Mathlib

/-!
# A squarefree number within the fourth root of x

The small-prime sieve is from the official parent. For the large squares we
use pair and triple spacing, as in Kumchev, McCormick, McNew, Park, Scherr
and Ziehr, Explicit bounds for large gaps between squarefree integers, §3.
Write h = floor(x^(1/4)). In the h integers immediately after x the parent
bounds the small prime squares by 11 h / 18 plus the number of primes up to
2^36 h. Chebyshev makes the latter term at most h / 10 eventually.

Call u a hit if x < m u² ≤ x+h. For three hits u < v < w in [M,2M), put
a = v-u and d = w-v. The integer determinant D = d mᵤ - (a+d) mᵥ + a m𝓌
differs from the corresponding combination of x/u², x/v², x/w² by at most
(a+d)h/M². The second divided difference is bounded below by 3x/(16M⁴)
and above by 3x/M⁴. If D vanished, the lower bound and M³ ≤ 4xa from pair
spacing would force 3M ≤ 64h. When M ≥ 32h this is impossible. Thus D ≥ 1,
and the upper bound yields M⁴ ≤ 6x(w-u)³.

In band M = A h with A = 2^(36+3k+r), r = 0, 1, 2, take bin width
G = 512·2^k·A. Since x ≤ 16h⁴ and 96·512³·2^(3k) < A, no bin contains
three hits. A nonempty band gives M² ≤ x+h and therefore h ≥ 512·2^k.
The at most 2(M/G+1) hits consume at most h/(128·2^k). Summing three bands
per scale costs at most 6h/128 in total. Every large square hits at most one
integer. The combined bound is 2183h/2880 < h, so a squarefree integer remains.
-/

namespace Erdos208Quartic

open Finset
open scoped Classical

/-- A positive multiple of the square of u lies in the interval (x, x+h]. -/
private def Hit (x h u : ℕ) : Prop :=
  ∃ m : ℕ, x < m * u ^ 2 ∧ m * u ^ 2 ≤ x + h

/-- Distinct square divisors in a band must have distinct, decreasing cofactors. -/
private lemma pair_gap {x h M u v : ℕ} (hh : 0 < h) (hM : 32 * h ≤ M)
    (hu : M ≤ u) (huv : u < v) (evu : Hit x h u) (evv : Hit x h v) :
    M ^ 3 ≤ 4 * x * (v - u) := by
  obtain ⟨m, hmlo, hmhi⟩ := evu
  obtain ⟨n, hnlo, hnhi⟩ := evv
  have hm : 1 ≤ m := by
    by_contra! hz
    have hm0 : m = 0 := by omega
    simp [hm0] at hmlo
  have hn : 1 ≤ n := by
    by_contra! hz
    have hn0 : n = 0 := by omega
    simp [hn0] at hnlo
  have hs : u ^ 2 + h + 1 ≤ v ^ 2 := by
    have he : (u + 1) ^ 2 ≤ v ^ 2 :=
      Nat.pow_le_pow_left (by omega : u + 1 ≤ v) 2
    have hh' : h ≤ u := by omega
    nlinarith only [he, hh', Nat.zero_le u]
  have hnm : n + 1 ≤ m := by
    by_contra! he
    have h1 := Nat.mul_le_mul_right (u ^ 2) (by omega : m ≤ n)
    have h2 := Nat.mul_le_mul_left n hs
    have h3 : h + 1 ≤ n * (h + 1) := by
      simpa using (Nat.mul_le_mul_right (h + 1) hn)
    nlinarith only [h1, h2, h3, hmlo, hnhi]
  let d := v - u
  have hd : v = u + d := by dsimp [d]; omega
  have hdiff : n * v ^ 2 = n * u ^ 2 + n * d * (v + u) := by
    rw [hd]
    ring
  have hfirst : u ^ 2 ≤ h + n * d * (v + u) := by
    have hmul := Nat.mul_le_mul_right (u ^ 2) hnm
    nlinarith only [hmul, hnlo, hmhi, hdiff]
  have hbound : (v + u) * u ≤ 2 * v ^ 2 := calc
    (v + u) * u ≤ (2 * v) * v := Nat.mul_le_mul (by omega) (by omega)
    _ = 2 * v ^ 2 := by ring
  have hus : u ≤ u ^ 2 := by
    simpa only [mul_one, pow_two] using
      (Nat.mul_le_mul_left u (by omega : 1 ≤ u))
  have hsmall : 4 * h ≤ u ^ 2 := by omega
  have hx : 2 * h ≤ x := by
    have hle : u ^ 2 ≤ m * u ^ 2 := by
      simpa only [one_mul] using Nat.mul_le_mul_right (u ^ 2) hm
    omega
  have hcube : u ^ 3 ≤ 4 * x * d := by
    have h1 := Nat.mul_le_mul_right u hfirst
    have h2 := Nat.mul_le_mul_left (n * d) hbound
    have h3 := Nat.mul_le_mul_left (2 * d) hnhi
    have h4 := Nat.mul_le_mul_right u hsmall
    have h5 := Nat.mul_le_mul_left d hx
    nlinarith only [h1, h2, h3, h4, h5]
  exact (Nat.pow_le_pow_left hu 3).trans hcube

private lemma spacing_fraction_bounds {X M A B C D : ℚ}
    (hX : 0 ≤ X) (hM : 0 < M)
    (hA : M ≤ A) (hB : M ≤ B) (hC : M ≤ C) (hD : M ≤ D)
    (hA' : A ≤ 2 * M) (hB' : B ≤ 2 * M)
    (hC' : C ≤ 2 * M) (hD' : D ≤ 2 * M) :
    X / (16 * M ^ 4) ≤ X / (A * B * C * D) ∧
      X / (A * B * C * D) ≤ X / M ^ 4 := by
  have hAp : 0 < A := lt_of_lt_of_le hM hA
  have hBp : 0 < B := lt_of_lt_of_le hM hB
  have hCp : 0 < C := lt_of_lt_of_le hM hC
  have hDp : 0 < D := lt_of_lt_of_le hM hD
  have hlo : M ^ 4 ≤ A * B * C * D := by
    calc
      M ^ 4 = M * M * M * M := by ring
      _ ≤ A * B * C * D := by gcongr
  have hhi : A * B * C * D ≤ 16 * M ^ 4 := by
    calc
      A * B * C * D ≤ (2 * M) * (2 * M) * (2 * M) * (2 * M) := by gcongr
      _ = 16 * M ^ 4 := by ring
  exact ⟨div_le_div_of_nonneg_left hX (by positivity) hhi,
    div_le_div_of_nonneg_left hX (by positivity) hlo⟩

/-- Clear denominators in the second divided difference of the reciprocal square. -/
private lemma spacing_curvature {X M U V W : ℚ}
    (hX : 0 ≤ X) (hM : 0 < M) (hU : M ≤ U) (hUV : U < V)
    (hVW : V < W) (hW : W ≤ 2 * M) :
    let a := V - U
    let d := W - V
    let T := d * (X / U ^ 2) - (a + d) * (X / V ^ 2) + a * (X / W ^ 2)
    (a * d * (a + d)) * (3 * X / (16 * M ^ 4)) ≤ T ∧
      T ≤ (a * d * (a + d)) * (3 * X / M ^ 4) := by
  let a := V - U
  let d := W - V
  let T := d * (X / U ^ 2) - (a + d) * (X / V ^ 2) + a * (X / W ^ 2)
  change (a * d * (a + d)) * (3 * X / (16 * M ^ 4)) ≤ T ∧
    T ≤ (a * d * (a + d)) * (3 * X / M ^ 4)
  have hpU : 0 < U := lt_of_lt_of_le hM hU
  have hpV : 0 < V := lt_trans hpU hUV
  have hpW : 0 < W := lt_trans hpV hVW
  have hV : M ≤ V := hU.trans hUV.le
  have hWlo : M ≤ W := hV.trans hVW.le
  have hVhi : V ≤ 2 * M := hVW.le.trans hW
  have hUhi : U ≤ 2 * M := hUV.le.trans hVhi
  have h₁ := spacing_fraction_bounds hX hM hU hV hWlo hWlo hUhi hVhi hW hW
  have h₂ := spacing_fraction_bounds hX hM hU hV hV hWlo hUhi hVhi hVhi hW
  have h₃ := spacing_fraction_bounds hX hM hU hU hV hWlo hUhi hUhi hVhi hW
  have hident : T = (a * d * (a + d)) *
      (X / (U * V * W * W) + X / (U * V * V * W) + X / (U * U * V * W)) := by
    dsimp only [T, a, d]
    field_simp [ne_of_gt hpU, ne_of_gt hpV, ne_of_gt hpW]
    ring
  have ha : 0 < a := sub_pos.mpr hUV
  have hd : 0 < d := sub_pos.mpr hVW
  have hnonneg : 0 ≤ a * d * (a + d) := by positivity
  rw [hident]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hnonneg
    rw [mul_div_assoc (3 : ℚ) X (16 * M ^ 4)]
    linarith only [h₁.1, h₂.1, h₃.1]
  · apply mul_le_mul_of_nonneg_left _ hnonneg
    rw [mul_div_assoc (3 : ℚ) X (M ^ 4)]
    linarith only [h₁.2, h₂.2, h₃.2]

private lemma spacing_cofactor {x h M u m : ℕ} (hM : 0 < M) (hu : M ≤ u)
    (hl : x < m * u ^ 2) (hr : m * u ^ 2 ≤ x + h) :
    0 ≤ (m : ℚ) - x / (u : ℚ) ^ 2 ∧
      (m : ℚ) - x / (u : ℚ) ^ 2 ≤ (h : ℚ) / (M : ℚ) ^ 2 := by
  have hMq : 0 < (M : ℚ) := by exact_mod_cast hM
  have huq : (M : ℚ) ≤ u := by exact_mod_cast hu
  have hu0 := lt_of_lt_of_le hMq huq
  have hup : 0 < (u : ℚ) ^ 2 := by positivity
  have hlow : (x : ℚ) / (u : ℚ) ^ 2 ≤ m :=
    (div_le_iff₀ hup).mpr (by exact_mod_cast hl.le)
  have hhigh : (m : ℚ) ≤ ((x : ℚ) + h) / (u : ℚ) ^ 2 :=
    (le_div_iff₀ hup).mpr (by exact_mod_cast hr)
  have hs : (M : ℚ) ^ 2 ≤ (u : ℚ) ^ 2 := by gcongr
  have hsmall := div_le_div_of_nonneg_left (by positivity : 0 ≤ (h : ℚ))
    (by positivity : 0 < (M : ℚ) ^ 2) hs
  rw [add_div] at hhigh
  exact ⟨sub_nonneg.mpr hlow, by linarith only [hhigh, hsmall]⟩

/-- A zero cofactor determinant would contradict pair spacing when the band starts above 32h. -/
private lemma spacing_zero_impossible {X H K a d : ℚ}
    (hX : 0 ≤ X) (hK : 0 < K) (h32 : 32 * H ≤ K)
    (ha : 0 < a) (hd : 1 ≤ d) (hpair : K ^ 3 ≤ 4 * X * a)
    (hzero : (a * d * (a + d)) * (3 * X / (16 * K ^ 4)) ≤
      (a + d) * (H / K ^ 2)) : False := by
  have hsum : 0 < a + d := by linarith only [ha, hd]
  have hcancel : a * d * (3 * X / (16 * K ^ 4)) ≤ H / K ^ 2 := by
    apply (mul_le_mul_iff_right₀ hsum).mp
    calc
      (a + d) * (a * d * (3 * X / (16 * K ^ 4))) =
          (a * d * (a + d)) * (3 * X / (16 * K ^ 4)) := by ring
      _ ≤ _ := hzero
  have hxdiv : (3 * (a * d * X)) / (16 * K ^ 4) ≤ H / K ^ 2 := by
    calc
      _ = a * d * (3 * X / (16 * K ^ 4)) := by ring
      _ ≤ _ := hcancel
  have hcleared : 3 * (a * d * X) ≤ 16 * H * K ^ 2 := by
    calc
      _ ≤ (H / K ^ 2) * (16 * K ^ 4) := (div_le_iff₀ (by positivity)).mp hxdiv
      _ = _ := by field_simp [ne_of_gt hK]
  have had : a * X ≤ a * d * X := by
    have hh := mul_le_mul_of_nonneg_left hd ha.le
    exact mul_le_mul_of_nonneg_right (by simpa only [mul_one] using hh) hX
  have hmargin : 64 * H < 3 * K := by linarith only [h32, hK]
  have hh := mul_lt_mul_of_pos_right hmargin (by positivity : 0 < K ^ 2)
  linarith only [hh, hcleared, hpair, had]

private lemma spacing_numerical {X H K a d T : ℚ} {D : ℤ}
    (hX : 0 ≤ X) (hH : 0 ≤ H) (hK : 0 < K) (h32 : 32 * H ≤ K)
    (ha : 0 < a) (hd : 1 ≤ d) (hspan : a + d ≤ K) (hpair : K ^ 3 ≤ 4 * X * a)
    (hl : (a * d * (a + d)) * (3 * X / (16 * K ^ 4)) ≤ T)
    (hr : T ≤ (a * d * (a + d)) * (3 * X / K ^ 4))
    (hel : -((a + d) * (H / K ^ 2)) ≤ (D : ℚ) - T)
    (her : (D : ℚ) - T ≤ (a + d) * (H / K ^ 2)) :
    K ^ 4 ≤ 6 * X * (a + d) ^ 3 := by
  have hd0 : 0 ≤ d := by linarith only [hd]
  have hNZ : D ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hel
    exact spacing_zero_impossible hX hK h32 ha hd hpair
      (by linarith only [hl, hel])
  have hthin : (a + d) * (H / K ^ 2) ≤ 1 / 2 := by
    calc
      _ ≤ K * (H / K ^ 2) := mul_le_mul_of_nonneg_right hspan (by positivity)
      _ = H / K := by field_simp [ne_of_gt hK]
      _ ≤ _ := (div_le_iff₀ hK).mpr (by linarith only [h32, hH])
  have hz : 0 ≤ (a * d * (a + d)) * (3 * X / (16 * K ^ 4)) := by positivity
  have hDq : (-1 : ℚ) < D := by linarith only [hel, hthin, hz, hl]
  have hDi : (-1 : ℤ) < D := by exact_mod_cast hDq
  have hDi1 : (1 : ℤ) ≤ D := by omega
  have hD1 : (1 : ℚ) ≤ D := by exact_mod_cast hDi1
  have hhalf : 1 / 2 ≤ (a * d * (a + d)) * (3 * X) / K ^ 4 := by
    calc
      (1 : ℚ) / 2 ≤ T := by linarith only [hD1, hthin, her]
      _ ≤ _ := hr
      _ = _ := by ring
  have hclear := (le_div_iff₀ (by positivity : 0 < K ^ 4)).mp hhalf
  have hprod : a * d ≤ (a + d) ^ 2 := by
    nlinarith only [sq_nonneg a, sq_nonneg d, mul_nonneg ha.le hd0]
  have hcube : a * d * (a + d) ≤ (a + d) ^ 3 := by
    calc
      _ ≤ (a + d) ^ 2 * (a + d) :=
        mul_le_mul_of_nonneg_right hprod (add_nonneg ha.le hd0)
      _ = _ := by ring
  have hlast := mul_le_mul_of_nonneg_left hcube (by positivity : 0 ≤ 6 * X)
  linarith only [hclear, hlast]

/-- Use the positive integer determinant to lower-bound the span of three square divisors. -/
private lemma triple_spacing {x h M u v w : ℕ} (hh : 0 < h) (hM : 32 * h ≤ M)
    (hu : M ≤ u) (huv : u < v) (hvw : v < w) (hw : w < 2 * M)
    (eu : Hit x h u) (ev : Hit x h v) (ew : Hit x h w) :
    M ^ 4 ≤ 6 * x * (w - u) ^ 3 := by
  have hpair := pair_gap hh hM hu huv eu ev
  obtain ⟨m, hm, hm'⟩ := eu
  obtain ⟨n, hn, hn'⟩ := ev
  obtain ⟨p, hp, hp'⟩ := ew
  have hMp : 0 < M := by omega
  let K : ℚ := M
  let X : ℚ := x
  let H : ℚ := h
  let U : ℚ := u
  let V : ℚ := v
  let W : ℚ := w
  let a := V - U
  let d := W - V
  let T := d * (X / U ^ 2) - (a + d) * (X / V ^ 2) + a * (X / W ^ 2)
  let D : ℤ := ((w : ℤ) - v) * (m : ℤ) - ((w : ℤ) - u) * (n : ℤ) +
    ((v : ℤ) - u) * (p : ℤ)
  have hK : 0 < K := by dsimp only [K]; exact_mod_cast hMp
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have h32 : 32 * H ≤ K := by dsimp only [H, K]; exact_mod_cast hM
  have hUV : U < V := by dsimp only [U, V]; exact_mod_cast huv
  have hVW : V < W := by dsimp only [V, W]; exact_mod_cast hvw
  have hU : K ≤ U := by dsimp only [K, U]; exact_mod_cast hu
  have hW : W ≤ 2 * K := by dsimp only [K, W]; exact_mod_cast hw.le
  have ha : 0 < a := sub_pos.mpr hUV
  have hd0 : 0 < d := sub_pos.mpr hVW
  have hd : 1 ≤ d := by
    have hh' : (v : ℚ) + 1 ≤ w := by
      exact_mod_cast (show v + 1 ≤ w by omega)
    change (1 : ℚ) ≤ (w : ℚ) - v
    linarith only [hh']
  have hs : a + d ≤ K := by dsimp only [a, d]; linarith only [hU, hW]
  have hq : K ^ 3 ≤ 4 * X * a := by
    have hq' : (M : ℚ) ^ 3 ≤ 4 * (x : ℚ) * ((v - u : ℕ) : ℚ) := by exact_mod_cast hpair
    simpa only [K, X, a, V, U, Nat.cast_sub huv.le] using hq'
  have hc := spacing_curvature hX hK hU hUV hVW hW
  change (a*d*(a+d)) * (3*X/(16*K^4)) ≤ T ∧
    T ≤ (a*d*(a+d)) * (3*X/K^4) at hc
  have em := spacing_cofactor hMp hu hm hm'
  have en := spacing_cofactor hMp (hu.trans huv.le) hn hn'
  have ep := spacing_cofactor hMp (hu.trans (huv.trans hvw).le) hp hp'
  let E := H / K ^ 2
  let z₁ := (m : ℚ) - X / U ^ 2
  let z₂ := (n : ℚ) - X / V ^ 2
  let z₃ := (p : ℚ) - X / W ^ 2
  change 0 ≤ z₁ ∧ z₁ ≤ E at em
  change 0 ≤ z₂ ∧ z₂ ≤ E at en
  change 0 ≤ z₃ ∧ z₃ ≤ E at ep
  have hid : (D : ℚ) - T = d*z₁ - (a+d)*z₂ + a*z₃ := by
    dsimp only [D, T, a, d, z₁, z₂, z₃, W, V, U]
    push_cast
    ring
  have hc0 := add_nonneg ha.le hd0.le
  have hl : -((a + d) * E) ≤ (D : ℚ) - T := by
    rw [hid]
    linarith only [mul_nonneg hd0.le em.1,
      mul_le_mul_of_nonneg_left en.2 hc0, mul_nonneg ha.le ep.1]
  have hr : (D : ℚ) - T ≤ (a + d) * E := by
    rw [hid]
    linarith only [mul_le_mul_of_nonneg_left em.2 hd0.le,
      mul_nonneg hc0 en.1, mul_le_mul_of_nonneg_left ep.2 ha.le]
  have hfinal := spacing_numerical hX hH hK h32 ha hd hs hq hc.1 hc.2 hl hr
  have hspan : a + d = ((w - u : ℕ) : ℚ) := by
    rw [Nat.cast_sub (huv.trans hvw).le]
    dsimp only [a, d, W, V, U]
    ring
  rw [hspan] at hfinal
  dsimp only [K, X] at hfinal
  exact_mod_cast hfinal

/-- Partition the dyadic band into bins of width G. Triple spacing permits two hits per bin. -/
private lemma block_card {S : Finset ℕ} {M G : ℕ} (hG : 0 < G)
    (hmem : ∀ u ∈ S, M ≤ u ∧ u < 2*M)
    (hspan : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u < v → v < w → G ≤ w-u) :
    S.card ≤ 2 * (M / G + 1) := by
  classical
  let q (u : ℕ) := (u - M) / G
  have hmap : ∀ u ∈ S, q u ∈ Finset.range (M / G + 1) := by
    intro u hu
    obtain ⟨hu₁, hu₂⟩ := hmem u hu
    apply Finset.mem_range.mpr
    change (u - M) / G < M / G + 1
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : u - M ≤ M))
  have hfiber (k : ℕ) : (S.filter (fun u => q u = k)).card ≤ 2 := by
    let T := S.filter (fun u => q u = k)
    change T.card ≤ 2
    by_contra h
    have h₃ : 3 ≤ T.card := by omega
    let e : Fin 3 ↪o ℕ := T.orderEmbOfCardLe h₃
    have he (i : Fin 3) : e i ∈ S ∧ (e i - M) / G = k := by
      have hi : e i ∈ S.filter (fun u => q u = k) := T.orderEmbOfCardLe_mem h₃ i
      exact Finset.mem_filter.mp hi
    have hspan' := hspan _ (he 0).1 _ (he 1).1 _ (he 2).1
      (e.strictMono (by decide : (0 : Fin 3) < 1))
      (e.strictMono (by decide : (1 : Fin 3) < 2))
    have hlow := (hmem _ (he 0).1).1
    have hhigh := (hmem _ (he 2).1).1
    have hlo := Nat.mod_add_div (e 0 - M) G
    have hhi := Nat.mod_add_div (e 2 - M) G
    rw [(he 0).2] at hlo
    rw [(he 2).2] at hhi
    have hrem := Nat.mod_lt (e 2 - M) hG
    omega
  simpa only [Finset.card_range] using
    (Finset.card_le_mul_card_image_of_maps_to hmap 2 (fun k _ => hfiber k))

/-- A nonempty band forces the interval to be long enough to absorb the two boundary bins. -/
private lemma one_block {x h k r : ℕ} (hh : 0 < h) (hx : x ≤ 16 * h ^ 4) (_hr : r < 3) :
    (((Finset.Ico (2^(36+3*k+r)*h) (2*(2^(36+3*k+r)*h))).filter (Hit x h)).card : ℝ)
      ≤ (h : ℝ) / (128 * (2 : ℝ)^k) := by
  classical
  let q : ℕ := 2 ^ k
  let A : ℕ := 2 ^ (36 + 3*k + r)
  let M : ℕ := A * h
  let G : ℕ := 512 * q * A
  let S := (Finset.Ico M (2*M)).filter (Hit x h)
  change (S.card : ℝ) ≤ (h : ℝ) / (128 * (2 : ℝ)^k)
  by_cases hempty : S = ∅
  · rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  have hq : 0 < q := by dsimp only [q]; positivity
  have hA : 0 < A := by dsimp only [A]; positivity
  have hG : 0 < G := by dsimp only [G]; positivity
  have hid : A = 68719476736 * q ^ 3 * 2 ^ r := by
    dsimp only [A, q]
    rw [show 3*k = k*3 by omega, pow_add, pow_add, pow_mul]
    norm_num
  have hbig : 68719476736 * q ^ 3 ≤ A := by
    rw [hid]
    simpa only [Nat.mul_one] using
      (Nat.mul_le_mul_left (68719476736 * q^3) (show 1 ≤ (2:ℕ)^r from pow_pos (by decide : 0 < (2:ℕ)) r))
  have hq3 : q ≤ q ^ 3 := by
    calc
      q = q * 1 := by ring
      _ ≤ q * q^2 := Nat.mul_le_mul_left q (pow_pos hq 2)
      _ = q^3 := by ring
  have hscale : 4096*q ≤ A := calc
    4096*q ≤ 68719476736*q := Nat.mul_le_mul_right q (by decide)
    _ ≤ 68719476736*q^3 := Nat.mul_le_mul_left _ hq3
    _ ≤ A := hbig
  have hmem (u : ℕ) (hu : u ∈ S) : M ≤ u ∧ u < 2*M :=
    Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1
  have hit (u : ℕ) (hu : u ∈ S) : Hit x h u := (Finset.mem_filter.mp hu).2
  have hbase : 32*h ≤ M := Nat.mul_le_mul_right h (by omega : 32 ≤ A)
  have hspan (u : ℕ) (hu : u ∈ S) (v : ℕ) (hv : v ∈ S) (w : ℕ) (hw : w ∈ S)
      (huv : u < v) (hvw : v < w) : G ≤ w-u := by
    by_contra! hshort
    have hSpacing := triple_spacing hh hbase (hmem u hu).1 huv hvw (hmem w hw).2
      (hit u hu) (hit v hv) (hit w hw)
    have hfactor : (96*512^3)*q^3 < A := by
      nlinarith only [hbig, pow_pos hq 3]
    have hsmall : 6*x*(w-u)^3 < M^4 := by
      calc
        6*x*(w-u)^3 ≤ (6*(16*h^4))*G^3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 6 hx) (Nat.pow_le_pow_left hshort.le 3)
        _ = ((96*512^3)*q^3)*(A^3*h^4) := by dsimp only [G]; ring
        _ < A*(A^3*h^4) := Nat.mul_lt_mul_of_pos_right hfactor (by positivity)
        _ = M^4 := by dsimp only [M]; ring
    exact (not_lt_of_ge hSpacing) hsmall
  have hcard := block_card hG hmem hspan
  obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨m, hm₁, hm₂⟩ := hit u hu
  have hm : 0 < m := by
    by_contra! hm
    have hm0 : m = 0 := by omega
    simp [hm0] at hm₁
  have hMsq : M^2 ≤ x+h := by
    calc
      M^2 ≤ u^2 := Nat.pow_le_pow_left (hmem u hu).1 2
      _ ≤ m*u^2 := by simpa only [one_mul] using (Nat.mul_le_mul_right (u^2) (show 1 ≤ m from hm))
      _ ≤ x+h := hm₂
  have hh4 : h ≤ h^4 := by
    calc
      h = h * 1 := by ring
      _ ≤ h * h^3 := Nat.mul_le_mul_left h (pow_pos hh 3)
      _ = h^4 := by ring
  have hsize : 512*q ≤ h := by
    by_contra! hsmall
    have h5 : 5*h ≤ A := by omega
    have hlow : (5*h*h)^2 ≤ M^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right h h5) 2
    nlinarith only [hlow, hMsq, hx, hh4, pow_pos hh 4]
  have hdiv : (M/G)*(512*q) ≤ h := by
    refine Nat.le_of_mul_le_mul_left ?_ hA
    calc
      A*((M/G)*(512*q)) = (M/G)*G := by dsimp only [G]; ring
      _ ≤ M := Nat.div_mul_le_self M G
      _ = A*h := rfl
  have hfinal : S.card*(128*q) ≤ h := by
    calc
      S.card*(128*q) ≤ (2*(M/G+1))*(128*q) := Nat.mul_le_mul_right _ hcard
      _ ≤ h := by nlinarith only [hdiv, hsize]
  apply (le_div_iff₀ (by positivity)).2
  dsimp only [q] at hfinal
  exact_mod_cast hfinal

/-- Group three consecutive dyadic bands so their combined allowance halves at the next step. -/
private lemma large_card {x h : ℕ} (hh : 0 < h) (hx : x ≤ 16*h^4) :
    (((Finset.Icc (2^36*h) x).filter (Hit x h)).card : ℝ) ≤ (6:ℝ)*h/128 := by
  classical
  let cut (j : ℕ) : ℕ := 2^(36+j)*h
  let hits (a b : ℕ) := (Finset.Ico a b).filter (Hit x h)
  let count (a b : ℕ) : ℝ := ((hits a b).card : ℝ)
  let price (k : ℕ) : ℝ := (h : ℝ) / (128*(2:ℝ)^k)
  have split_count (a b c : ℕ) : count a c ≤ count a b + count b c := by
    have hsub : hits a c ⊆ hits a b ∪ hits b c := by
      intro u hu
      obtain ⟨huI, hhit⟩ := Finset.mem_filter.mp hu
      obtain ⟨hau, huc⟩ := Finset.mem_Ico.mp huI
      by_cases hub : u < b
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hau, hub⟩, hhit⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_of_not_gt hub, huc⟩, hhit⟩)
    dsimp only [count]
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have cut_succ (j : ℕ) : cut (j+1) = 2*cut j := by
    change 2^((36+j)+1)*h = 2*(2^(36+j)*h)
    rw [pow_succ]
    ring
  have block_bound (k r : ℕ) (hr : r < 3) :
      count (cut (3*k+r)) (cut (3*k+r+1)) ≤ price k := by
    rw [cut_succ]
    simpa only [count, hits, cut, price, Nat.add_assoc] using
      (one_block (x := x) (h := h) (k := k) (r := r) hh hx hr)
  have price_succ (k : ℕ) : price (k+1) = price k / 2 := by
    dsimp only [price]
    rw [pow_succ]
    have hpow : (2:ℝ)^k ≠ 0 := by positivity
    field_simp [hpow]
  have band_total (k : ℕ) :
      count (cut 0) (cut (3*k)) + 6*price k ≤ 6*price 0 := by
    induction k with
    | zero => simp [count, hits]
    | succ k ih =>
      have h₀ := block_bound k 0 (by decide)
      simp only [Nat.add_zero] at h₀
      have h₁ := block_bound k 1 (by decide)
      have h₂ := block_bound k 2 (by decide)
      change count (cut (3*k+1)) (cut (3*k+2)) ≤ price k at h₁
      change count (cut (3*k+2)) (cut (3*k+3)) ≤ price k at h₂
      have s₀ := split_count (cut 0) (cut (3*k)) (cut (3*k+1))
      have s₁ := split_count (cut 0) (cut (3*k+1)) (cut (3*k+2))
      have s₂ := split_count (cut 0) (cut (3*k+2)) (cut (3*k+3))
      rw [show 3*(k+1) = 3*k+3 by omega, price_succ]
      linarith only [ih, h₀, h₁, h₂, s₀, s₁, s₂]
  have hcut : x < cut (3*x) := by
    calc
      x < 2^x := x.lt_two_pow_self
      _ ≤ 2^(36+3*x) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ cut (3*x) := by
        dsimp only [cut]
        simpa only [Nat.mul_one] using (Nat.mul_le_mul_left (2^(36+3*x)) (show 1 ≤ h from hh))
  have hsub : (Finset.Icc (2^36*h) x).filter (Hit x h) ⊆ hits (cut 0) (cut (3*x)) := by
    intro u hu
    obtain ⟨huI, huHit⟩ := Finset.mem_filter.mp hu
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp huI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, lt_of_le_of_lt hhi hcut⟩, huHit⟩
  have hle : (((Finset.Icc (2^36*h) x).filter (Hit x h)).card : ℝ) ≤ count (cut 0) (cut (3*x)) := by
    dsimp only [count]
    exact_mod_cast Finset.card_le_card hsub
  have hnonneg : 0 ≤ price x := by dsimp [price]; positivity
  have h₀ : 6 * price 0 = (6:ℝ)*h/128 := by
    simp [price]
    ring
  calc
    _ ≤ count (cut 0) (cut (3*x)) := hle
    _ ≤ count (cut 0) (cut (3*x)) + 6 * price x :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) hnonneg)
    _ ≤ 6 * price 0 := band_total x
    _ = _ := h₀

open OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R2

/-- Even at a large fixed multiple of h, the rounding cost in the small-prime sieve is o(h). -/
private lemma prime_allowance (A : ℕ) (hA : 0 < A) :
    ∀ᶠ h : ℕ in Filter.atTop, (Nat.primeCounting (A*h) : ℝ) ≤ (h : ℝ)/10 := by
  have hscale : Filter.Tendsto (fun h : ℕ => (A : ℝ) * (h : ℝ))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by exact_mod_cast hA) tendsto_natCast_atTop_atTop
  have hcheb := (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num))
  have hlog := (Real.tendsto_log_atTop.comp hscale).eventually
    (Filter.eventually_ge_atTop (10 * ((Real.log 4 + 1) * (A : ℝ))))
  filter_upwards [hscale.eventually hcheb, hlog] with h hcount hl
  change Nat.primeCounting ⌊(A : ℝ) * (h : ℝ)⌋₊ ≤
    (Real.log 4 + 1) * ((A : ℝ) * (h : ℝ)) / Real.log ((A : ℝ) * (h : ℝ)) at hcount
  have hfloor : ⌊(A : ℝ) * (h : ℝ)⌋₊ = A*h := by
    rw [← Nat.cast_mul, Nat.floor_natCast]
  rw [hfloor] at hcount
  change 10 * ((Real.log 4 + 1) * (A : ℝ)) ≤ Real.log ((A : ℝ) * (h : ℝ)) at hl
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hden : 0 < Real.log ((A : ℝ) * (h : ℝ)) :=
    lt_of_lt_of_le (by positivity) hl
  refine hcount.trans ((div_le_iff₀ hden).mpr ?_)
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  nlinarith only [mul_le_mul_of_nonneg_right hl hh0]

/-- Count bad interval elements by small prime squares or by the large square that hits them. -/
private lemma interval_has_squarefree {x h : ℕ} (hh : 0 < h) (hhx : h ≤ x)
    (hx : x ≤ 16*h^4)
    (hpi : (Nat.primeCounting (2^36*h) : ℝ) ≤ (h : ℝ)/10) :
    ∃ y : ℕ, x < y ∧ y ≤ x+h ∧ Squarefree y := by
  classical
  by_contra hnone
  push Not at hnone
  let I := Finset.Ioc x (x+h)
  let D := 2^36*h
  let S := (Finset.range (D+1)).filter Nat.Prime
  let T := (Finset.Icc D x).filter (Hit x h)
  let multiples := fun u : ℕ => I.filter (fun n => u^2 ∣ n)
  have cover : I ⊆ S.biUnion multiples ∪ T.biUnion multiples := by
    intro n hn
    obtain ⟨hxn, hnx⟩ := Finset.mem_Ioc.mp hn
    have hns := hnone n hxn hnx
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨p, hp, hdiv⟩ := hns
    have hdiv' : p^2 ∣ n := by simpa [pow_two] using hdiv
    have hmem : n ∈ multiples p := Finset.mem_filter.mpr ⟨hn, hdiv'⟩
    by_cases hsmall : p ≤ D
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩, hmem⟩)
    · obtain ⟨m, hm⟩ := hdiv'
      have he : m*p^2 = n := by simpa [Nat.mul_comm] using hm.symm
      have hsq : p^2 ≤ n := Nat.le_of_dvd (by omega) ⟨m, hm⟩
      have hpx : p ≤ x := by
        by_contra! hgt
        have hsq' := Nat.pow_le_pow_left (show x+1 ≤ p by omega) 2
        nlinarith only [hsq', hsq, hnx, hhx, Nat.zero_le (x^2)]
      have hhits : Hit x h p := ⟨m, by simpa only [he] using hxn, by simpa only [he] using hnx⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpx⟩, hhits⟩, hmem⟩)
  have hsmallcard : (S.biUnion multiples).card ≤ ∑ p ∈ S, (h/p^2+1) := by
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum ?_)
    intro p hp
    have hp0 := (Finset.mem_filter.mp hp).2
    exact card_mult_le x h (p^2) (pow_pos (Nat.Prime.pos hp0) _)
  have hlargecard : (T.biUnion multiples).card ≤ T.card := by
    calc
      _ ≤ ∑ p ∈ T, (multiples p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ T, 1 := by
        apply Finset.sum_le_sum
        intro p hp
        have hDp := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        have hdbl : 2 * h ≤ D :=
          Nat.mul_le_mul_right h (by norm_num : 2 ≤ 2^36)
        have hhp : h < p := by omega
        have hp1 : p ≤ p^2 := by
          simpa only [pow_two, mul_one] using (Nat.mul_le_mul_left p (by omega : 1 ≤ p))
        have hb := card_mult_le x h (p^2) (pow_pos (show 0 < p by omega) _)
        rw [Nat.div_eq_of_lt (hhp.trans_le hp1)] at hb
        exact hb
      _ = T.card := by simp
  have hI : I.card = h := by simp [I, Nat.card_Ioc]
  have htotal : h ≤ (∑ p ∈ S, (h/p^2+1)) + T.card := by
    calc
      h = I.card := hI.symm
      _ ≤ (S.biUnion multiples ∪ T.biUnion multiples).card := Finset.card_le_card cover
      _ ≤ (S.biUnion multiples).card + (T.biUnion multiples).card := Finset.card_union_le _ _
      _ ≤ (∑ p ∈ S, (h/p^2+1)) + T.card := Nat.add_le_add hsmallcard hlargecard
  have hlt := large_card hh hx
  change (T.card : ℝ) ≤ 6*(h:ℝ)/128 at hlt
  have hsc : S.card = Nat.primeCounting D := by
    simp only [S, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hsc' : (S.card : ℝ) ≤ (h:ℝ)/10 := by rw [hsc]; exact hpi
  have hs1 := nat_sum_cast h S
  have hs2 := small_sum h D
  change (∑ p ∈ S, ((h:ℝ)/(p:ℝ)^2)) ≤ (h:ℝ)/4+(h:ℝ)/9+(h:ℝ)/4 at hs2
  have htr : (h:ℝ) ≤ ((∑ p ∈ S, (h/p^2+1) : ℕ) : ℝ) + (T.card : ℝ) := by
    exact_mod_cast htotal
  have hpos : (0:ℝ) < h := by exact_mod_cast hh
  linarith only [hpos, htr, hsc', hs1, hs2, hlt]

private theorem exists_quartic : OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R2.H1 := by
  obtain ⟨h₀, h₀spec⟩ := Filter.eventually_atTop.mp
    (prime_allowance (2^36) (by positivity))
  let B := max h₀ 2
  refine ⟨B^4, fun x hx => ?_⟩
  let h := Nat.findGreatest (fun t => t^4 ≤ x) x
  have h4 : h^4 ≤ x :=
    Nat.findGreatest_spec (P := fun t => t^4 ≤ x) (Nat.zero_le x) (by simp)
  have hB : 2 ≤ B := le_max_right _ _
  have hBx : B ≤ x := calc
    B = B^1 := (pow_one _).symm
    _ ≤ B^4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ x := hx
  have hBh : B ≤ h := Nat.le_findGreatest hBx hx
  have hh : 0 < h := by omega
  have hhx : h ≤ x := Nat.findGreatest_le (P := fun t => t^4 ≤ x) x
  have hx' : x < (h+1)^4 := by
    by_contra! hc
    have hle : h+1 ≤ x := calc
      h+1 = (h+1)^1 := (pow_one _).symm
      _ ≤ (h+1)^4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ x := hc
    exact (Nat.findGreatest_is_greatest (P := fun t => t^4 ≤ x) (Nat.lt_succ_self h) hle) hc
  have hupper : x ≤ 16*h^4 := calc
    x ≤ (h+1)^4 := hx'.le
    _ ≤ (2*h)^4 := Nat.pow_le_pow_left (by omega) _
    _ = 16*h^4 := by ring
  obtain ⟨y, hy, htop, hsf⟩ := interval_has_squarefree hh hhx hupper
    (h₀spec h ((le_max_left h₀ 2).trans hBh))
  exact ⟨y, hy, hsf, (Nat.pow_le_pow_left (show y-x ≤ h by omega) 4).trans h4⟩

end Erdos208Quartic

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R2.H1 := by
  exact Erdos208Quartic.exists_quartic
