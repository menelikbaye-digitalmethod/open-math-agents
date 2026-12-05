import OMAStatements.S_oeis_a338751
import Mathlib

namespace OMA.A338751Proof

open OMA.S_oeis_a338751 Filter Asymptotics

theorem nth_lt {a b : ℕ} (h : a < b) : Nat.nth Nat.Prime a < Nat.nth Nat.Prime b :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime h

theorem nth_le {a b : ℕ} (h : a ≤ b) : Nat.nth Nat.Prime a ≤ Nat.nth Nat.Prime b :=
  Nat.nth_monotone Nat.infinite_setOfPred_prime h

theorem part1 (p q r s : ℤ) :
    p * s = (q - (q - p)) * (q + (r - q) + (s - r)) ∧
    p * s ≡ -((q - p) * ((r - q) + (s - r))) [ZMOD q] ∧
    p * s ≡ -(((q - p) + (r - q)) * (s - r)) [ZMOD r] := by
  refine ⟨by ring, ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]; exact ⟨-(s - q + p), by ring⟩
  · rw [Int.modEq_iff_dvd]; exact ⟨-(s - r + p), by ring⟩

theorem emod_of_modEq (a X m : ℤ) (h : a ≡ -X [ZMOD m]) (h0 : 0 < X) (h1 : X < m) :
    a % m = m - X := by
  have h2 : -X ≡ m - X [ZMOD m] := by
    rw [Int.modEq_iff_dvd]; exact ⟨1, by ring⟩
  have h3 := h.trans h2
  rw [h3]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem eventually_lt (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, 2 * C ^ 2 * Real.log x ^ 4 + 2 * C * Real.log x ^ 2 < x := by
  have h4 := (Real.isLittleO_pow_log_id_atTop (n := 4)).const_mul_left (2 * C ^ 2)
  have h2 := (Real.isLittleO_pow_log_id_atTop (n := 2)).const_mul_left (2 * C)
  have h := (h4.add h2).bound (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [h, eventually_gt_atTop 0] with x hx hx0
  simp only [Pi.add_apply, id, Real.norm_eq_abs] at hx
  have := le_abs_self (2 * C ^ 2 * Real.log x ^ 4 + 2 * C * Real.log x ^ 2)
  rw [abs_of_pos hx0] at hx
  linarith

theorem ineq (a0 a1 a2 a3 C L : ℝ) (h01 : a0 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (d0 : a1 - a0 ≤ C * L) (d1 : a2 - a1 ≤ C * L)
    (d2 : a3 - a2 ≤ C * L) (hx : 2 * C ^ 2 * L ^ 2 + 2 * C * L < a3) :
    (a1 - a0) * ((a2 - a1) + (a3 - a2)) < a1 ∧ ((a1 - a0) + (a2 - a1)) * (a3 - a2) < a2 := by
  have hD : 0 ≤ C * L := mul_nonneg hC hL
  have e1 : (a1 - a0) * ((a2 - a1) + (a3 - a2)) ≤ (C * L) * (2 * (C * L)) :=
    mul_le_mul d0 (by linarith) (by linarith) hD
  have e2 : ((a1 - a0) + (a2 - a1)) * (a3 - a2) ≤ (2 * (C * L)) * (C * L) :=
    mul_le_mul (by linarith) d2 (by linarith) (by linarith)
  have r1 : (C * L) * (2 * (C * L)) = 2 * C ^ 2 * L ^ 2 := by ring
  have r2 : (2 * (C * L)) * (C * L) = 2 * C ^ 2 * L ^ 2 := by ring
  constructor <;> nlinarith

theorem gap_le (C : ℝ) (k m : ℕ) (hkm : k ≤ m)
    (h : ‖((Nat.nth Nat.Prime (k + 1) : ℝ) - Nat.nth Nat.Prime k)‖ ≤
      C * ‖Real.log (Nat.nth Nat.Prime k) ^ 2‖) (hC : 0 < C) :
    (Nat.nth Nat.Prime (k + 1) : ℝ) - Nat.nth Nat.Prime k ≤
      C * Real.log (Nat.nth Nat.Prime m) ^ 2 := by
  have hk1 : (1 : ℝ) ≤ Nat.nth Nat.Prime k := by
    have := (Nat.prime_nth_prime k).two_le
    exact_mod_cast (by omega : 1 ≤ Nat.nth Nat.Prime k)
  have hkm' : (Nat.nth Nat.Prime k : ℝ) ≤ Nat.nth Nat.Prime m := by
    exact_mod_cast nth_le hkm
  have l0 : 0 ≤ Real.log (Nat.nth Nat.Prime k) := Real.log_nonneg hk1
  have l1 : Real.log (Nat.nth Nat.Prime k) ≤ Real.log (Nat.nth Nat.Prime m) :=
    Real.log_le_log (by linarith) hkm'
  have l2 : Real.log (Nat.nth Nat.Prime k) ^ 2 ≤ Real.log (Nat.nth Nat.Prime m) ^ 2 :=
    pow_le_pow_left₀ l0 l1 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (Real.log (Nat.nth Nat.Prime k)))] at h
  have := le_abs_self ((Nat.nth Nat.Prime (k + 1) : ℝ) - Nat.nth Nat.Prime k)
  nlinarith

theorem part2 (hC : CramerConjecture) :
    {p : ℕ | ∃ q r s : ℕ, ConsecutivePrimes p q r s ∧
        let g1 : ℤ := q - p
        let g2 : ℤ := r - q
        let g3 : ℤ := s - r
        ¬ (g1 * (g2 + g3) < q ∧ (g1 + g2) * g3 < r)}.Finite := by
  obtain ⟨C, hCpos, hCw⟩ := hC.exists_pos
  have hb := hCw.bound
  have htend : Tendsto (fun n : ℕ => (Nat.nth Nat.Prime (n + 3) : ℝ)) atTop atTop := by
    have hm : StrictMono (fun n => Nat.nth Nat.Prime (n + 3)) := fun a b h => nth_lt (by omega)
    exact tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop
  have hev := htend.eventually (eventually_lt C)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hb.and hev)
  apply ((Set.finite_Iio N).image (fun n => Nat.nth Nat.Prime n)).subset
  intro p hp
  obtain ⟨q, r, s, ⟨n, rfl, rfl, rfl, rfl⟩, hneg⟩ := hp
  refine ⟨n, ?_, rfl⟩
  by_contra hn
  simp only [Set.mem_Iio, not_lt] at hn
  apply hneg
  have b0 := gap_le C n (n + 3) (by omega) (hN n hn).1 hCpos
  have b1 := gap_le C (n + 1) (n + 3) (by omega) (hN (n + 1) (by omega)).1 hCpos
  have b2 := gap_le C (n + 2) (n + 3) (by omega) (hN (n + 2) (by omega)).1 hCpos
  have hx := (hN n hn).2
  try simp only at hx
  have o01 : (Nat.nth Nat.Prime n : ℝ) ≤ Nat.nth Nat.Prime (n + 1) := by
    exact_mod_cast nth_le (by omega)
  have o12 : (Nat.nth Nat.Prime (n + 1) : ℝ) ≤ Nat.nth Nat.Prime (n + 2) := by
    exact_mod_cast nth_le (by omega)
  have o23 : (Nat.nth Nat.Prime (n + 2) : ℝ) ≤ Nat.nth Nat.Prime (n + 3) := by
    exact_mod_cast nth_le (by omega)
  have hx' : 2 * C ^ 2 * (Real.log (Nat.nth Nat.Prime (n + 3)) ^ 2) ^ 2 +
      2 * C * Real.log (Nat.nth Nat.Prime (n + 3)) ^ 2 < Nat.nth Nat.Prime (n + 3) := by
    have : (Real.log (Nat.nth Nat.Prime (n + 3)) ^ 2) ^ 2 =
        Real.log (Nat.nth Nat.Prime (n + 3)) ^ 4 := by ring
    rw [this]; exact hx
  have h := ineq _ _ _ _ C _ o01 o12 o23 hCpos.le (by positivity) b0 b1 b2 hx'
  constructor
  · exact_mod_cast h.1
  · exact_mod_cast h.2

theorem part3 (p q r s : ℕ) (hc : ConsecutivePrimes p q r s) :
    let g1 : ℤ := q - p
    let g2 : ℤ := r - q
    let g3 : ℤ := s - r
    g1 * (g2 + g3) < q → (g1 + g2) * g3 < r →
      (p : ℤ) * s % r - (p : ℤ) * s % q = (r - (g1 + g2) * g3) - (q - g1 * (g2 + g3)) ∧
      (r - (g1 + g2) * g3) - (q - g1 * (g2 + g3)) = g2 * (g1 - g3 + 1) ∧
      (g2 = 2 → g3 = g1 → (p : ℤ) * s % r - (p : ℤ) * s % q = 2) := by
  obtain ⟨n, rfl, rfl, rfl, rfl⟩ := hc
  intro g1 g2 g3 hq hr
  have p01 : (Nat.nth Nat.Prime n : ℤ) < Nat.nth Nat.Prime (n + 1) := by
    exact_mod_cast nth_lt (by omega)
  have p12 : (Nat.nth Nat.Prime (n + 1) : ℤ) < Nat.nth Nat.Prime (n + 2) := by
    exact_mod_cast nth_lt (by omega)
  have p23 : (Nat.nth Nat.Prime (n + 2) : ℤ) < Nat.nth Nat.Prime (n + 3) := by
    exact_mod_cast nth_lt (by omega)
  have hg1 : 0 < g1 := by simp only [g1]; omega
  have hg2 : 0 < g2 := by simp only [g2]; omega
  have hg3 : 0 < g3 := by simp only [g3]; omega
  obtain ⟨-, m1, m2⟩ := part1 (Nat.nth Nat.Prime n) (Nat.nth Nat.Prime (n + 1))
    (Nat.nth Nat.Prime (n + 2)) (Nat.nth Nat.Prime (n + 3))
  have e1 := emod_of_modEq _ _ _ m1 (by positivity) hq
  have e2 := emod_of_modEq _ _ _ m2 (by positivity) hr
  refine ⟨?_, ?_, ?_⟩
  · simp only [g1, g2, g3] at e1 e2 ⊢
    rw [e1, e2]
  · simp only [g1, g2, g3]; ring
  · intro h2 h3
    simp only [g1, g2, g3] at e1 e2 h2 h3 ⊢
    rw [e1, e2]
    linear_combination (((Nat.nth Nat.Prime (n + 1) : ℤ) - Nat.nth Nat.Prime n) -
      ((Nat.nth Nat.Prime (n + 3) : ℤ) - Nat.nth Nat.Prime (n + 2)) + 1) * h2 - 2 * h3

end OMA.A338751Proof

open OMA.S_oeis_a338751 OMA.A338751Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a338751.main := by
  refine ⟨?_, part2, ?_⟩
  · intro p q r s _
    exact part1 p q r s
  · intro p q r s hc
    exact part3 p q r s hc
