import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2
import Mathlib

/-!
# Finiteness of `Ш(E)[p]` for every elliptic curve `E / ℚ` and every prime `p`

Proves `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2.H1`:
for every elliptic curve `E` over `ℚ` and every prime `p`, the `p`-torsion subgroup
`{x : E.tateShafarevich // p • x = 0}` is finite.

The proof has three self-contained parts:
1. `OMA_B6_H1`: Surjectivity and finite torsion of `[p]` on `E(ℚ̄)` via Ward elliptic nets.
2. `OMA.LocalNeronOggShafarevich`: Good-reduction local unramifiedness of `p`-division points
   at primes `v ∤ p Δ` via spectral norm equivalence, formal group `E_1[p] = 0`, and inertia.
3. `OMA_B6_Core`: Prime-`p` Kummer descent, finiteness of `F(S, p)`, common splitting field,
   and continuous-cohomology comparison bridge to `E.tateShafarevich`.
-/

namespace OMA_B6_H1

/-
# Surjectivity and finite torsion of multiplication by a prime `p` on `E(ℚ̄)`

Elementary self-contained proof that for any elliptic curve `E` over `ℚ` (in fact, over any
algebraically closed field `Ω` of characteristic `0`) and any prime `p`, the multiplication-by-`p`
map on `E(Ω)` is surjective and its kernel `E[p](Ω)` is finite.

The proof uses Mathlib's division polynomials `ψ n`, `ΨSq n`, `Φ n`, proves Ward's elliptic net
identity in `W.CoordinateRing` by strong induction from `ψ_odd` and `ψ_even`, specializes it at
every affine point `P`, establishes the explicit `nsmul_coords` formulas up to the first zero of
`ψ_n(P)`, proves the exact divisibility criterion `ψ_m(P) = 0 ↔ d ∣ m`, and deduces both
coprimality of `Φ_p` and `ΨSq_p` at every point (giving surjectivity of `[p]`) and the root
characterization `p • P = 0 ↔ ΨSq_p(x(P)) = 0` (giving finiteness of `E[p]`).
-/

open Polynomial WeierstrassCurve
open scoped Polynomial Polynomial.Bivariate

namespace B6R1H1

section WardIdentity

variable {Ω : Type*} [Field Ω]

private noncomputable def divU (W : WeierstrassCurve.Affine Ω) (n : ℤ) : W.CoordinateRing :=
  WeierstrassCurve.Affine.CoordinateRing.mk W (W.ψ n)

private lemma divU_zero (W : WeierstrassCurve.Affine Ω) : divU W 0 = 0 := by
  simp [divU]

private lemma divU_one (W : WeierstrassCurve.Affine Ω) : divU W 1 = 1 := by
  simp [divU]

private lemma divU_neg (W : WeierstrassCurve.Affine Ω) (n : ℤ) : divU W (-n) = -divU W n := by
  simp [divU]

private lemma divU_odd (W : WeierstrassCurve.Affine Ω) (m : ℤ) :
    divU W (2 * m + 1) =
      divU W (m + 2) * divU W m ^ 3 - divU W (m - 1) * divU W (m + 1) ^ 3 := by
  simp only [divU, W.ψ_odd, map_sub, map_mul, map_pow]

private lemma divU_even (W : WeierstrassCurve.Affine Ω) (m : ℤ) :
    divU W (2 * m) * divU W 2 =
      divU W (m - 1) ^ 2 * divU W m * divU W (m + 2) -
        divU W (m - 2) * divU W m * divU W (m + 1) ^ 2 := by
  have h := congr_arg (WeierstrassCurve.Affine.CoordinateRing.mk W) (W.ψ_even m)
  simpa only [divU, W.ψ_two, map_sub, map_mul, map_pow] using h

private lemma divU_two_ne_zero [CharZero Ω] (W : WeierstrassCurve.Affine Ω) : divU W 2 ≠ 0 := by
  intro h
  have hsq : divU W 2 ^ 2 =
      WeierstrassCurve.Affine.CoordinateRing.mk W (C (W.ΨSq 2)) := by
    rw [divU, WeierstrassCurve.Affine.CoordinateRing.mk_ψ,
      WeierstrassCurve.Affine.CoordinateRing.mk_Ψ_sq]
  rw [h, zero_pow (by norm_num)] at hsq
  have h0 : W.ΨSq 2 • (1 : W.CoordinateRing) +
      (0 : Polynomial Ω) • WeierstrassCurve.Affine.CoordinateRing.mk W Y = 0 := by
    rw [WeierstrassCurve.Affine.CoordinateRing.smul, mul_one, zero_smul, add_zero]
    exact hsq.symm
  have hΨ : W.ΨSq 2 = 0 := (WeierstrassCurve.Affine.CoordinateRing.smul_basis_eq_zero h0).1
  exact W.ΨSq_ne_zero (by norm_num : ((2 : ℤ) : Ω) ≠ 0) hΨ

private lemma divU_ward_nat [CharZero Ω] (W : WeierstrassCurve.Affine Ω) :
    ∀ s m n : ℕ, m + n = s → n ≤ m →
      divU W ((m : ℤ) + n) * divU W ((m : ℤ) - n) =
        divU W ((m : ℤ) + 1) * divU W ((m : ℤ) - 1) * divU W n ^ 2 -
          divU W ((n : ℤ) + 1) * divU W ((n : ℤ) - 1) * divU W m ^ 2 := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro m n hsum hnm
    have h0 := divU_zero W
    have h1 := divU_one W
    have hm1 : divU W (-1) = -1 := by rw [divU_neg, h1]
    by_cases hn0 : n = 0
    · subst hn0; simp [h0, h1, hm1]; ring
    by_cases hn1 : n = 1
    · subst hn1; simp [h0, h1]
    by_cases hmn : m = n
    · subst hmn; simp [h0]
    by_cases hdiff1 : m = n + 1
    · subst hdiff1
      have hodd := divU_odd W (n : ℤ)
      have ha1 : ((n + 1 : ℕ) : ℤ) + (n : ℤ) = 2 * (n : ℤ) + 1 := by push_cast; ring
      have ha2 : ((n + 1 : ℕ) : ℤ) - (n : ℤ) = 1 := by push_cast; ring
      have ha3 : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by push_cast; ring
      have ha4 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
      have ha5 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      rw [ha1, ha2, ha3, ha4, ha5, h1, hodd]
      ring
    by_cases hdiff2 : m = n + 2
    · subst hdiff2
      have heven := divU_even W ((n : ℤ) + 1)
      have hc1 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
      have hc2 : (n : ℤ) + 1 - 2 = (n : ℤ) - 1 := by ring
      have hc3 : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
      have hc4 : (n : ℤ) + 1 + 2 = (n : ℤ) + 3 := by ring
      rw [hc1, hc2, hc3, hc4] at heven
      have ha1 : ((n + 2 : ℕ) : ℤ) + (n : ℤ) = 2 * ((n : ℤ) + 1) := by push_cast; ring
      have ha2 : ((n + 2 : ℕ) : ℤ) - (n : ℤ) = 2 := by push_cast; ring
      have ha3 : ((n + 2 : ℕ) : ℤ) + 1 = (n : ℤ) + 3 := by push_cast; ring
      have ha4 : ((n + 2 : ℕ) : ℤ) - 1 = (n : ℤ) + 1 := by push_cast; ring
      have ha5 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
      rw [ha1, ha2, ha3, ha4, ha5, heven]
      ring
    -- Now n ≥ 2 and m ≥ n + 3
    have hn2 : 2 ≤ n := by omega
    have hmdiff : n + 3 ≤ m := by omega
    -- Case 1: m + n is odd
    by_cases hpar : Odd (m + n)
    · obtain ⟨k, hk⟩ := hpar
      have hdiff_odd : Odd (m - n) := by
        obtain ⟨t, ht⟩ : ∃ t, m - n = 2 * t + 1 := ⟨(m - n) / 2, by omega⟩
        exact ⟨t, ht⟩
      obtain ⟨t, ht⟩ := hdiff_odd
      have ht1 : 1 ≤ t := by omega
      have hkt : t + 2 ≤ k := by omega
      have hE_pq : divU W ((k : ℤ) + 1 + k) * divU W ((k : ℤ) + 1 - k) =
          divU W ((k : ℤ) + 2) * divU W k * divU W k ^ 2 -
            divU W ((k : ℤ) + 1) * divU W ((k : ℤ) - 1) * divU W ((k : ℤ) + 1) ^ 2 := by
        have := divU_odd W (k : ℤ)
        have e1 : (k : ℤ) + 1 + k = 2 * k + 1 := by ring
        have e2 : (k : ℤ) + 1 - k = 1 := by ring
        rw [e1, e2, h1, this]; ring
      have hE_rs : divU W ((t : ℤ) + 1 + t) * divU W ((t : ℤ) + 1 - t) =
          divU W ((t : ℤ) + 2) * divU W t * divU W t ^ 2 -
            divU W ((t : ℤ) + 1) * divU W ((t : ℤ) - 1) * divU W ((t : ℤ) + 1) ^ 2 := by
        have := divU_odd W (t : ℤ)
        have e1 : (t : ℤ) + 1 + t = 2 * t + 1 := by ring
        have e2 : (t : ℤ) + 1 - t = 1 := by ring
        rw [e1, e2, h1, this]; ring
      have hE_pr := ih ((k + 1) + (t + 1)) (by omega) (k + 1) (t + 1) rfl (by omega)
      have hE_qs := ih (k + t) (by omega) k t rfl (by omega)
      have hE_ps := ih ((k + 1) + t) (by omega) (k + 1) t rfl (by omega)
      have hE_qr := ih (k + (t + 1)) (by omega) k (t + 1) rfl (by omega)
      push_cast at hE_pr hE_qs hE_ps hE_qr
      have e_add : (m : ℤ) + (n : ℤ) = (k : ℤ) + 1 + k := by omega
      have e_sub : (m : ℤ) - (n : ℤ) = (t : ℤ) + 1 + t := by omega
      have e_mp1 : (m : ℤ) + 1 = (k : ℤ) + 1 + ((t : ℤ) + 1) := by omega
      have e_mm1 : (m : ℤ) - 1 = (k : ℤ) + (t : ℤ) := by omega
      have e_np1 : (n : ℤ) + 1 = (k : ℤ) + 1 - (t : ℤ) := by omega
      have e_nm1 : (n : ℤ) - 1 = (k : ℤ) - ((t : ℤ) + 1) := by omega
      have e_n1 : (n : ℤ) = (k : ℤ) + 1 - ((t : ℤ) + 1) := by omega
      have e_n2 : (n : ℤ) = (k : ℤ) - (t : ℤ) := by omega
      have e_m1 : (m : ℤ) = (k : ℤ) + 1 + (t : ℤ) := by omega
      have e_m2 : (m : ℤ) = (k : ℤ) + ((t : ℤ) + 1) := by omega
      have e_k1 : (k : ℤ) + 1 - k = 1 := by ring
      have e_t1 : (t : ℤ) + 1 - t = 1 := by ring
      have e_k2 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
      have e_k0 : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
      have e_t2 : (t : ℤ) + 1 + 1 = (t : ℤ) + 2 := by ring
      have e_t0 : (t : ℤ) + 1 - 1 = (t : ℤ) := by ring
      rw [e_k1, h1, mul_one] at hE_pq
      rw [e_t1, h1, mul_one] at hE_rs
      rw [e_k2, e_k0, e_t2, e_t0] at hE_pr
      rw [e_k2, e_k0] at hE_ps
      rw [e_t2, e_t0] at hE_qr
      rw [e_add, e_sub, e_mp1, e_mm1, e_np1, e_nm1]
      have hLHS_pr : divU W ((k : ℤ) + 1 + ((t : ℤ) + 1)) * divU W ((k : ℤ) + (t : ℤ)) *
          divU W (n : ℤ) ^ 2 =
          (divU W ((k : ℤ) + 1 + ((t : ℤ) + 1)) * divU W ((k : ℤ) + 1 - ((t : ℤ) + 1))) *
          (divU W ((k : ℤ) + (t : ℤ)) * divU W ((k : ℤ) - (t : ℤ))) := by
        rw [← e_n1, ← e_n2]; ring
      have hLHS_ps : divU W ((k : ℤ) + 1 - (t : ℤ)) * divU W ((k : ℤ) - ((t : ℤ) + 1)) *
          divU W (m : ℤ) ^ 2 =
          (divU W ((k : ℤ) + 1 + (t : ℤ)) * divU W ((k : ℤ) + 1 - (t : ℤ))) *
          (divU W ((k : ℤ) + ((t : ℤ) + 1)) * divU W ((k : ℤ) - ((t : ℤ) + 1))) := by
        rw [← e_m1, ← e_m2]; ring
      rw [hLHS_pr, hLHS_ps, hE_pq, hE_rs, hE_pr, hE_qs, hE_ps, hE_qr]
      ring
    -- Case 2: m + n is even
    · have hmn_even : Even (m + n) := Nat.not_odd_iff_even.mp hpar
      obtain ⟨k, hk⟩ := hmn_even
      have hu2_sq : divU W 2 ^ 2 ≠ 0 := pow_ne_zero 2 (divU_two_ne_zero W)
      by_cases hn_eq2 : n = 2
      · -- Subcase 2a: n = 2, m = 2 * j with j ≥ 3
        subst hn_eq2
        obtain ⟨j, hj⟩ : ∃ j, m = 2 * j := ⟨k - 1, by omega⟩
        subst hj
        have hj3 : 3 ≤ j := by omega
        apply mul_right_cancel₀ hu2_sq
        have he_jp1 := divU_even W ((j : ℤ) + 1)
        have he_jm1 := divU_even W ((j : ℤ) - 1)
        have he_j := divU_even W (j : ℤ)
        have ho_j := divU_odd W (j : ℤ)
        have ho_jm1 := divU_odd W ((j : ℤ) - 1)
        have hE_jp1 := ih ((j + 1) + 2) (by omega) (j + 1) 2 rfl (by omega)
        have hE_j := ih (j + 2) (by omega) j 2 rfl (by omega)
        have hE_jm1 := ih ((j - 1) + 2) (by omega) (j - 1) 2 rfl (by omega)
        push_cast at hE_jp1 hE_j hE_jm1
        have hjm1_z : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
        rw [hjm1_z] at hE_jm1
        have ea1 : ((2 * j : ℕ) : ℤ) + 2 = 2 * ((j : ℤ) + 1) := by push_cast; ring
        have ea2 : ((2 * j : ℕ) : ℤ) - 2 = 2 * ((j : ℤ) - 1) := by push_cast; ring
        have ea3 : ((2 * j : ℕ) : ℤ) + 1 = 2 * (j : ℤ) + 1 := by push_cast; ring
        have ea4 : ((2 * j : ℕ) : ℤ) - 1 = 2 * ((j : ℤ) - 1) + 1 := by push_cast; ring
        have ea5 : ((2 * j : ℕ) : ℤ) = 2 * (j : ℤ) := by push_cast; ring
        have eb1 : ((2 : ℕ) : ℤ) = 2 := rfl
        have eb2 : (2 : ℤ) + 1 = 3 := rfl
        have eb3 : (2 : ℤ) - 1 = 1 := rfl
        have ec1 : (j : ℤ) + 1 + 2 = (j : ℤ) + 3 := by ring
        have ec2 : (j : ℤ) + 1 - 2 = (j : ℤ) - 1 := by ring
        have ec3 : (j : ℤ) + 1 + 1 = (j : ℤ) + 2 := by ring
        have ec4 : (j : ℤ) + 1 - 1 = (j : ℤ) := by ring
        have ec5 : (j : ℤ) - 1 + 2 = (j : ℤ) + 1 := by ring
        have ec6 : (j : ℤ) - 1 - 2 = (j : ℤ) - 3 := by ring
        have ec7 : (j : ℤ) - 1 + 1 = (j : ℤ) := by ring
        have ec8 : (j : ℤ) - 1 - 1 = (j : ℤ) - 2 := by ring
        rw [ec1, ec2, ec3, ec4, h1] at hE_jp1
        rw [h1] at hE_j
        rw [ec5, ec6, ec7, ec8, h1] at hE_jm1
        rw [ec1, ec2, ec4, ec3] at he_jp1
        rw [ec5, ec6, ec7, ec8] at he_jm1
        rw [ec5, ec7, ec8] at ho_jm1
        rw [eb1, ea1, ea2, ea3, ea4, ea5, eb2, eb3, h1]
        have hLHS_eq : divU W (2 * ((j : ℤ) + 1)) * divU W (2 * ((j : ℤ) - 1)) * divU W 2 ^ 2 =
            (divU W (2 * ((j : ℤ) + 1)) * divU W 2) * (divU W (2 * ((j : ℤ) - 1)) * divU W 2) := by
          ring
        have hRHS_eq : (divU W (2 * (j : ℤ) + 1) * divU W (2 * ((j : ℤ) - 1) + 1) * divU W 2 ^ 2 -
            divU W 3 * 1 * divU W (2 * (j : ℤ)) ^ 2) * divU W 2 ^ 2 =
            divU W (2 * (j : ℤ) + 1) * divU W (2 * ((j : ℤ) - 1) + 1) * divU W 2 ^ 4 -
              divU W 3 * (divU W (2 * (j : ℤ)) * divU W 2) ^ 2 := by
          ring
        rw [hLHS_eq, hRHS_eq, he_jp1, he_jm1, he_j, ho_j, ho_jm1]
        have hstep1 :
            (divU W (j : ℤ) ^ 2 * divU W ((j : ℤ) + 1) * divU W ((j : ℤ) + 3) -
              divU W ((j : ℤ) - 1) * divU W ((j : ℤ) + 1) * divU W ((j : ℤ) + 2) ^ 2) *
            (divU W ((j : ℤ) - 2) ^ 2 * divU W ((j : ℤ) - 1) * divU W ((j : ℤ) + 1) -
              divU W ((j : ℤ) - 3) * divU W ((j : ℤ) - 1) * divU W (j : ℤ) ^ 2) =
            (divU W (j : ℤ) ^ 2 * (divU W ((j : ℤ) + 3) * divU W ((j : ℤ) - 1)) -
              divU W ((j : ℤ) - 1) ^ 2 * divU W ((j : ℤ) + 2) ^ 2) *
            (divU W ((j : ℤ) - 2) ^ 2 * divU W ((j : ℤ) + 1) ^ 2 -
              divU W (j : ℤ) ^ 2 * (divU W ((j : ℤ) + 1) * divU W ((j : ℤ) - 3))) := by ring
        rw [hstep1, hE_jp1, hE_jm1]
        linear_combination
          (divU W (j : ℤ) ^ 3 * divU W 2 ^ 2 *
              (divU W ((j : ℤ) + 2) * divU W ((j : ℤ) - 1) ^ 2 +
                divU W ((j : ℤ) - 2) * divU W ((j : ℤ) + 1) ^ 2) -
            (divU W ((j : ℤ) + 1) * divU W ((j : ℤ) - 1)) ^ 2 *
              (divU W ((j : ℤ) + 2) * divU W ((j : ℤ) - 2) +
                divU W ((j : ℤ) + 1) * divU W ((j : ℤ) - 1) * divU W 2 ^ 2 +
                divU W 3 * divU W (j : ℤ) ^ 2)) * hE_j
      · -- Subcase 2b: n ≥ 3, m + n = 2 * k, m - n = 2 * t, t ≥ 2
        have hn3 : 3 ≤ n := by omega
        obtain ⟨t, ht⟩ : ∃ t, m - n = 2 * t := ⟨k - n, by omega⟩
        have ht2 : 2 ≤ t := by omega
        have hkt : t + 3 ≤ k := by omega
        apply mul_right_cancel₀ hu2_sq
        have he_k := divU_even W (k : ℤ)
        have he_t := divU_even W (t : ℤ)
        have hE_pr := ih ((k + 1) + (t + 1)) (by omega) (k + 1) (t + 1) rfl (by omega)
        have hE_qs := ih ((k - 1) + (t - 1)) (by omega) (k - 1) (t - 1) rfl (by omega)
        have hE_ps := ih ((k + 1) + (t - 1)) (by omega) (k + 1) (t - 1) rfl (by omega)
        have hE_qr := ih ((k - 1) + (t + 1)) (by omega) (k - 1) (t + 1) rfl (by omega)
        have hE_m2 := ih (m + 2) (by omega) m 2 rfl (by omega)
        have hE_n2 := ih (n + 2) (by omega) n 2 rfl (by omega)
        push_cast at hE_pr hE_qs hE_ps hE_qr hE_m2 hE_n2
        have hkm1_z : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        have htm1_z : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
        rw [hkm1_z, htm1_z] at hE_qs
        rw [htm1_z] at hE_ps
        rw [hkm1_z] at hE_qr
        have e_add : (m : ℤ) + (n : ℤ) = 2 * (k : ℤ) := by omega
        have e_sub : (m : ℤ) - (n : ℤ) = 2 * (t : ℤ) := by omega
        have e_pr_a : (k : ℤ) + 1 + ((t : ℤ) + 1) = (m : ℤ) + 2 := by omega
        have e_pr_s : (k : ℤ) + 1 - ((t : ℤ) + 1) = (n : ℤ) := by omega
        have e_qs_a : (k : ℤ) - 1 + ((t : ℤ) - 1) = (m : ℤ) - 2 := by omega
        have e_qs_s : (k : ℤ) - 1 - ((t : ℤ) - 1) = (n : ℤ) := by omega
        have e_ps_a : (k : ℤ) + 1 + ((t : ℤ) - 1) = (m : ℤ) := by omega
        have e_ps_s : (k : ℤ) + 1 - ((t : ℤ) - 1) = (n : ℤ) + 2 := by omega
        have e_qr_a : (k : ℤ) - 1 + ((t : ℤ) + 1) = (m : ℤ) := by omega
        have e_qr_s : (k : ℤ) - 1 - ((t : ℤ) + 1) = (n : ℤ) - 2 := by omega
        have e_k2 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
        have e_k0 : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
        have e_k0' : (k : ℤ) - 1 + 1 = (k : ℤ) := by ring
        have e_km2 : (k : ℤ) - 1 - 1 = (k : ℤ) - 2 := by ring
        have e_t2 : (t : ℤ) + 1 + 1 = (t : ℤ) + 2 := by ring
        have e_t0 : (t : ℤ) + 1 - 1 = (t : ℤ) := by ring
        have e_t0' : (t : ℤ) - 1 + 1 = (t : ℤ) := by ring
        have e_tm2 : (t : ℤ) - 1 - 1 = (t : ℤ) - 2 := by ring
        rw [e_pr_a, e_pr_s, e_k2, e_k0, e_t2, e_t0] at hE_pr
        rw [e_qs_a, e_qs_s, e_k0', e_km2, e_t0', e_tm2] at hE_qs
        rw [e_ps_a, e_ps_s, e_k2, e_k0, e_t0', e_tm2] at hE_ps
        rw [e_qr_a, e_qr_s, e_k0', e_km2, e_t2, e_t0] at hE_qr
        rw [h1] at hE_m2 hE_n2
        have hplucker :
            (divU W (2 * (k : ℤ)) * divU W 2) * (divU W (2 * (t : ℤ)) * divU W 2) =
              (divU W ((m : ℤ) + 2) * divU W (n : ℤ)) * (divU W ((m : ℤ) - 2) * divU W (n : ℤ)) -
              (divU W (m : ℤ) * divU W ((n : ℤ) + 2)) * (divU W (m : ℤ) * divU W ((n : ℤ) - 2)) := by
          rw [he_k, he_t, hE_pr, hE_qs, hE_ps, hE_qr]
          ring
        rw [e_add, e_sub]
        have hstep : divU W (2 * (k : ℤ)) * divU W (2 * (t : ℤ)) * divU W 2 ^ 2 =
            (divU W (2 * (k : ℤ)) * divU W 2) * (divU W (2 * (t : ℤ)) * divU W 2) := by ring
        rw [hstep, hplucker]
        linear_combination
          divU W (n : ℤ) ^ 2 * hE_m2 - divU W (m : ℤ) ^ 2 * hE_n2

private lemma divU_ward [CharZero Ω] (W : WeierstrassCurve.Affine Ω) (m n : ℤ) :
    divU W (m + n) * divU W (m - n) =
      divU W (m + 1) * divU W (m - 1) * divU W n ^ 2 -
        divU W (n + 1) * divU W (n - 1) * divU W m ^ 2 := by
  suffices hnonneg : ∀ a b : ℕ,
      divU W ((a : ℤ) + b) * divU W ((a : ℤ) - b) =
        divU W ((a : ℤ) + 1) * divU W ((a : ℤ) - 1) * divU W b ^ 2 -
          divU W ((b : ℤ) + 1) * divU W ((b : ℤ) - 1) * divU W a ^ 2 by
    have hsign : ∀ x y : ℤ,
        (divU W (x + y) * divU W (x - y) =
          divU W (x + 1) * divU W (x - 1) * divU W y ^ 2 -
            divU W (y + 1) * divU W (y - 1) * divU W x ^ 2) →
        (divU W (-x + y) * divU W (-x - y) =
          divU W (-x + 1) * divU W (-x - 1) * divU W y ^ 2 -
            divU W (y + 1) * divU W (y - 1) * divU W (-x) ^ 2) := by
      intro x y h
      have e1 : -x + y = -(x - y) := by ring
      have e2 : -x - y = -(x + y) := by ring
      have e3 : -x + 1 = -(x - 1) := by ring
      have e4 : -x - 1 = -(x + 1) := by ring
      rw [e1, e2, e3, e4, divU_neg, divU_neg, divU_neg, divU_neg, divU_neg]
      linear_combination h
    have hsignR : ∀ x y : ℤ,
        (divU W (x + y) * divU W (x - y) =
          divU W (x + 1) * divU W (x - 1) * divU W y ^ 2 -
            divU W (y + 1) * divU W (y - 1) * divU W x ^ 2) →
        (divU W (x + -y) * divU W (x - -y) =
          divU W (x + 1) * divU W (x - 1) * divU W (-y) ^ 2 -
            divU W (-y + 1) * divU W (-y - 1) * divU W x ^ 2) := by
      intro x y h
      have e1 : x + -y = x - y := by ring
      have e2 : x - -y = x + y := by ring
      have e3 : -y + 1 = -(y - 1) := by ring
      have e4 : -y - 1 = -(y + 1) := by ring
      rw [e1, e2, e3, e4, divU_neg, divU_neg, divU_neg]
      linear_combination h
    rcases Int.natAbs_eq m with hm | hm <;> rcases Int.natAbs_eq n with hn | hn
    · rw [hm, hn]; exact hnonneg m.natAbs n.natAbs
    · rw [hm, hn]; exact hsignR (m.natAbs : ℤ) (n.natAbs : ℤ) (hnonneg m.natAbs n.natAbs)
    · rw [hm, hn]; exact hsign (m.natAbs : ℤ) (n.natAbs : ℤ) (hnonneg m.natAbs n.natAbs)
    · rw [hm, hn]
      exact hsignR (-(m.natAbs : ℤ)) (n.natAbs : ℤ)
        (hsign (m.natAbs : ℤ) (n.natAbs : ℤ) (hnonneg m.natAbs n.natAbs))
  intro a b
  rcases le_total b a with hba | hab
  · exact divU_ward_nat W (a + b) a b rfl hba
  · have h := divU_ward_nat W (b + a) b a rfl hab
    have e1 : (a : ℤ) + (b : ℤ) = (b : ℤ) + (a : ℤ) := by ring
    have e2 : (a : ℤ) - (b : ℤ) = -((b : ℤ) - (a : ℤ)) := by ring
    rw [e1, e2, divU_neg]
    linear_combination -h

end WardIdentity

section EvalAtPoint

variable {Ω : Type*} [Field Ω]

private lemma eval₂_evalRingHom_eq_evalEval (x y : Ω) (f : Polynomial (Polynomial Ω)) :
    f.eval₂ (Polynomial.evalRingHom x) y = f.evalEval x y := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.eval₂_add, Polynomial.evalEval_add, hp, hq]
  | monomial n p =>
    simp [Polynomial.eval₂_monomial, Polynomial.evalEval, Polynomial.eval_monomial,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]

private noncomputable def evalPoint (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) : W.CoordinateRing →+* Ω :=
  AdjoinRoot.lift (Polynomial.evalRingHom x) y (by
    rw [eval₂_evalRingHom_eq_evalEval]
    exact hEq)

private lemma evalPoint_mk (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) (f : Polynomial (Polynomial Ω)) :
    evalPoint W hEq (WeierstrassCurve.Affine.CoordinateRing.mk W f) = f.evalEval x y := by
  rw [evalPoint, AdjoinRoot.lift_mk, eval₂_evalRingHom_eq_evalEval]

private lemma evalEval_ψ_ward [CharZero Ω] (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) (m n : ℤ) :
    (W.ψ (m + n)).evalEval x y * (W.ψ (m - n)).evalEval x y =
      (W.ψ (m + 1)).evalEval x y * (W.ψ (m - 1)).evalEval x y * (W.ψ n).evalEval x y ^ 2 -
        (W.ψ (n + 1)).evalEval x y * (W.ψ (n - 1)).evalEval x y * (W.ψ m).evalEval x y ^ 2 := by
  have h := congr_arg (evalPoint W hEq) (divU_ward W m n)
  simpa only [divU, map_sub, map_mul, map_pow, evalPoint_mk] using h

private lemma evalEval_ψ_sq (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) (n : ℤ) :
    (W.ψ n).evalEval x y ^ 2 = (W.ΨSq n).eval x := by
  have h : divU W n ^ 2 = WeierstrassCurve.Affine.CoordinateRing.mk W (C (W.ΨSq n)) := by
    rw [divU, WeierstrassCurve.Affine.CoordinateRing.mk_ψ,
      WeierstrassCurve.Affine.CoordinateRing.mk_Ψ_sq]
  have h' := congr_arg (evalPoint W hEq) h
  simpa only [divU, map_pow, evalPoint_mk, Polynomial.evalEval_C] using h'

private lemma evalEval_Φ (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) (n : ℤ) :
    x * (W.ψ n).evalEval x y ^ 2 -
        (W.ψ (n + 1)).evalEval x y * (W.ψ (n - 1)).evalEval x y =
      (W.Φ n).eval x := by
  have h := congr_arg (evalPoint W hEq) (WeierstrassCurve.Affine.CoordinateRing.mk_φ (W := W) n)
  simp only [evalPoint_mk, WeierstrassCurve.φ, Polynomial.evalEval_sub, Polynomial.evalEval_mul,
    Polynomial.evalEval_pow, Polynomial.evalEval_C, Polynomial.eval_X] at h
  exact h

private lemma evalEval_ψ_eq_Ψ (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) (n : ℤ) :
    (W.ψ n).evalEval x y = (W.Ψ n).evalEval x y := by
  have h := congr_arg (evalPoint W hEq) (WeierstrassCurve.Affine.CoordinateRing.mk_ψ (W := W) n)
  simpa only [evalPoint_mk] using h

private lemma evalEval_ψ_two (W : WeierstrassCurve.Affine Ω) (x y : Ω) :
    (W.ψ 2).evalEval x y = 2 * y + W.a₁ * x + W.a₃ := by
  rw [W.ψ_two, WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.evalEval_polynomialY]

private lemma evalEval_ψ_three (W : WeierstrassCurve.Affine Ω) (x y : Ω) :
    (W.ψ 3).evalEval x y =
      3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈ := by
  rw [W.ψ_three, Polynomial.evalEval_C, WeierstrassCurve.Ψ₃]
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]

private lemma evalEval_ψ_four (W : WeierstrassCurve.Affine Ω) (x y : Ω) :
    (W.ψ 4).evalEval x y = (2 * y + W.a₁ * x + W.a₃) *
      (2 * x ^ 6 + W.b₂ * x ^ 5 + 5 * W.b₄ * x ^ 4 + 10 * W.b₆ * x ^ 3 +
        10 * W.b₈ * x ^ 2 + (W.b₂ * W.b₈ - W.b₄ * W.b₆) * x + (W.b₄ * W.b₈ - W.b₆ ^ 2)) := by
  rw [W.ψ_four, Polynomial.evalEval_mul, Polynomial.evalEval_C,
    WeierstrassCurve.preΨ₄, WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.evalEval_polynomialY]
  simp [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
  ring

private lemma evalEval_ψ_even_zero (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) (hw2 : (W.ψ 2).evalEval x y = 0) {n : ℤ} (hn : Even n) :
    (W.ψ n).evalEval x y = 0 := by
  rw [evalEval_ψ_eq_Ψ W hEq n, WeierstrassCurve.Ψ, if_pos hn, Polynomial.evalEval_mul,
    ← W.ψ_two, hw2, mul_zero]

private lemma evalEval_ψ_three_of_two_eq_zero [CharZero Ω] (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) (hw2 : (W.ψ 2).evalEval x y = 0) :
    (W.ψ 3).evalEval x y = -(W.polynomialX.evalEval x y) ^ 2 := by
  rw [evalEval_ψ_three, WeierstrassCurve.Affine.evalEval_polynomialX]
  rw [evalEval_ψ_two] at hw2
  have hEq' : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
    simpa [WeierstrassCurve.Affine.equation_iff] using hEq
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have h4 : 4 * (3 * x ^ 4 + (W.a₁ ^ 2 + 4 * W.a₂) * x ^ 3 +
      3 * (2 * W.a₄ + W.a₁ * W.a₃) * x ^ 2 + 3 * (W.a₃ ^ 2 + 4 * W.a₆) * x +
      (W.a₁ ^ 2 * W.a₆ + 4 * W.a₂ * W.a₆ - W.a₁ * W.a₃ * W.a₄ + W.a₂ * W.a₃ ^ 2 - W.a₄ ^ 2)) =
      4 * -(W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) ^ 2 := by
    linear_combination
      -(48 * x + 4 * W.a₁ ^ 2 + 16 * W.a₂) * hEq' +
      ((12 * x + W.a₁ ^ 2 + 4 * W.a₂) * (2 * y + W.a₁ * x + W.a₃) +
        W.a₁ * (2 * W.a₁ * y - W.a₁ ^ 2 * x - W.a₁ * W.a₃ -
          4 * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄))) * hw2
  exact mul_left_cancel₀ (by norm_num : (4 : Ω) ≠ 0) h4

private lemma nsmul_coords [CharZero Ω] [DecidableEq Ω] (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hns : W.Nonsingular x y) :
    let P : W.Point := WeierstrassCurve.Affine.Point.some x y hns
    ∀ n : ℕ, 1 ≤ n →
      (∀ i : ℕ, 1 ≤ i → i ≤ n → (W.ψ i).evalEval x y ≠ 0) →
      ∃ (xn yn : Ω) (hnsn : W.Nonsingular xn yn),
        n • P = WeierstrassCurve.Affine.Point.some xn yn hnsn ∧
        xn = x - ((W.ψ ((n : ℤ) + 1)).evalEval x y * (W.ψ ((n : ℤ) - 1)).evalEval x y) /
          (W.ψ (n : ℤ)).evalEval x y ^ 2 ∧
        2 * yn + W.a₁ * xn + W.a₃ =
          ((W.ψ ((n : ℤ) + 2)).evalEval x y * (W.ψ ((n : ℤ) - 1)).evalEval x y ^ 2 -
            (W.ψ ((n : ℤ) - 2)).evalEval x y * (W.ψ ((n : ℤ) + 1)).evalEval x y ^ 2) /
          ((W.ψ 2).evalEval x y * (W.ψ (n : ℤ)).evalEval x y ^ 3) := by
  intro P
  have hEq : W.Equation x y := hns.1
  have hEq' : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
    simpa [WeierstrassCurve.Affine.equation_iff] using hEq
  let w : ℤ → Ω := fun n => (W.ψ n).evalEval x y
  have hw0 : w 0 = 0 := by simp [w]
  have hw1 : w 1 = 1 := by simp [w]
  have hw_neg : ∀ m : ℤ, w (-m) = -w m := fun m => by simp [w]
  have hw2 : w 2 = 2 * y + W.a₁ * x + W.a₃ := evalEval_ψ_two W x y
  have hw3 : w 3 = 3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈ :=
    evalEval_ψ_three W x y
  have hw4 : w 4 = (2 * y + W.a₁ * x + W.a₃) *
      (2 * x ^ 6 + W.b₂ * x ^ 5 + 5 * W.b₄ * x ^ 4 + 10 * W.b₆ * x ^ 3 +
        10 * W.b₈ * x ^ 2 + (W.b₂ * W.b₈ - W.b₄ * W.b₆) * x + (W.b₄ * W.b₈ - W.b₆ ^ 2)) :=
    evalEval_ψ_four W x y
  have hward : ∀ m n : ℤ, w (m + n) * w (m - n) =
      w (m + 1) * w (m - 1) * w n ^ 2 - w (n + 1) * w (n - 1) * w m ^ 2 :=
    evalEval_ψ_ward W hEq
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hwn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · -- n = 1
      refine ⟨x, y, hns, one_smul ℕ P, ?_, ?_⟩
      · change x = x - (w (1 + 1) * w (1 - 1)) / w 1 ^ 2
        have h1m1 : (1 : ℤ) - 1 = 0 := rfl
        rw [h1m1, hw0, hw1]; ring
      · change 2 * y + W.a₁ * x + W.a₃ =
          (w (1 + 2) * w (1 - 1) ^ 2 - w (1 - 2) * w (1 + 1) ^ 2) / (w 2 * w 1 ^ 3)
        have h1m1 : (1 : ℤ) - 1 = 0 := rfl
        have h1m2 : (1 : ℤ) - 2 = -1 := rfl
        have h1p1 : (1 : ℤ) + 1 = 2 := rfl
        rw [h1m1, h1m2, h1p1, hw0, hw_neg 1, hw1]
        by_cases h2z : w 2 = 0
        · rw [← hw2, h2z]; simp
        · field_simp [h2z]; rw [hw2]; ring
    have hw2_ne : w 2 ≠ 0 := hwn 2 (by omega) (by omega)
    have hy_ne_neg : y ≠ W.negY x y := by
      intro h
      rw [WeierstrassCurve.Affine.negY] at h
      apply hw2_ne
      rw [hw2]
      linear_combination h
    rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn3
    · -- n = 2
      have h2P : (2 : ℕ) • P = P + P := two_nsmul P
      rw [h2P, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne_neg]
      have hL : W.slope x x y y = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / w 2 := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg, WeierstrassCurve.Affine.negY, hw2]
        congr 1; ring
      have hx2_eq : W.addX x x (W.slope x x y y) = x - w 3 / w 2 ^ 2 := by
        simp only [WeierstrassCurve.Affine.addX, hL]
        field_simp [hw2_ne]
        rw [hw3, hw2]
        simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
          WeierstrassCurve.b₈]
        linear_combination -(W.a₁ ^ 2 + 4 * W.a₂ + 12 * x) * hEq'
      refine ⟨_, _, _, rfl, ?_, ?_⟩
      · change W.addX x x (W.slope x x y y) = x - (w (2 + 1) * w (2 - 1)) / w 2 ^ 2
        have e1 : (2 : ℤ) + 1 = 3 := rfl
        have e2 : (2 : ℤ) - 1 = 1 := rfl
        rw [e1, e2, hw1, mul_one, hx2_eq]
      · change 2 * W.addY x x y (W.slope x x y y) + W.a₁ * W.addX x x (W.slope x x y y) + W.a₃ =
          (w (2 + 2) * w (2 - 1) ^ 2 - w (2 - 2) * w (2 + 1) ^ 2) / (w 2 * w 2 ^ 3)
        have hx2_sub : W.addX x x (W.slope x x y y) - x = -w 3 / w 2 ^ 2 := by
          rw [hx2_eq]; ring
        have hline2 :
            2 * W.addY x x y (W.slope x x y y) + W.a₁ * W.addX x x (W.slope x x y y) + W.a₃ =
            -(2 * W.slope x x y y + W.a₁) * (W.addX x x (W.slope x x y y) - x) - w 2 := by
          simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
            WeierstrassCurve.Affine.negAddY, hw2]
          ring
        have e1 : (2 : ℤ) + 2 = 4 := rfl
        have e2 : (2 : ℤ) - 1 = 1 := rfl
        have e3 : (2 : ℤ) - 2 = 0 := rfl
        rw [hline2, hx2_sub, hL, e1, e2, e3, hw0, hw1]
        field_simp [hw2_ne]
        have h2A : 2 * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) + W.a₁ * w 2 =
            6 * x ^ 2 + W.b₂ * x + W.b₄ := by
          rw [hw2]
          simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄]
          ring
        have hw2sq : w 2 ^ 2 = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
          rw [hw2]
          simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
          linear_combination 4 * hEq'
        have hb_rel : W.b₂ * W.b₆ - W.b₄ ^ 2 = 4 * W.b₈ := by
          simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
            WeierstrassCurve.b₈]
          ring
        have hpre4 : (6 * x ^ 2 + W.b₂ * x + W.b₄) * w 3 - w 2 ^ 4 =
            2 * x ^ 6 + W.b₂ * x ^ 5 + 5 * W.b₄ * x ^ 4 + 10 * W.b₆ * x ^ 3 +
              10 * W.b₈ * x ^ 2 + (W.b₂ * W.b₈ - W.b₄ * W.b₆) * x + (W.b₄ * W.b₈ - W.b₆ ^ 2) := by
          rw [hw3, show w 2 ^ 4 = (w 2 ^ 2) ^ 2 by ring, hw2sq]
          linear_combination x ^ 2 * hb_rel
        rw [hw4, ← hw2, ← hpre4]
        linear_combination w 2 * w 3 * h2A
    -- n ≥ 3, write n = k + 1 with k ≥ 2
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk2 : 2 ≤ k := by omega
    obtain ⟨xk, yk, hnsk, hPk, hxk, hyk⟩ :=
      ih k (by omega) (by omega) (fun i hi1 hi2 => hwn i hi1 (by omega))
    obtain ⟨xkm1, ykm1, hnskm1, hPkm1, hxkm1, _⟩ :=
      ih (k - 1) (by omega) (by omega) (fun i hi1 hi2 => hwn i hi1 (by omega))
    have hwk_ne : w (k : ℤ) ≠ 0 := hwn k (by omega) (by omega)
    have hwkp1_ne : w ((k : ℤ) + 1) ≠ 0 := by
      have := hwn (k + 1) (by omega) (le_refl _)
      simpa [w] using this
    have hwkm1_ne : w ((k : ℤ) - 1) ≠ 0 := by
      have := hwn (k - 1) (by omega) (by omega)
      have hc : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      simpa [w, hc] using this
    have hxk_w : xk = x - (w ((k : ℤ) + 1) * w ((k : ℤ) - 1)) / w (k : ℤ) ^ 2 := hxk
    have hyk_w : 2 * yk + W.a₁ * xk + W.a₃ =
        (w ((k : ℤ) + 2) * w ((k : ℤ) - 1) ^ 2 - w ((k : ℤ) - 2) * w ((k : ℤ) + 1) ^ 2) /
          (w 2 * w (k : ℤ) ^ 3) := hyk
    have hxk_ne : xk ≠ x := by
      rw [hxk_w]
      intro h
      have hzero : (w ((k : ℤ) + 1) * w ((k : ℤ) - 1)) / w (k : ℤ) ^ 2 = 0 := by
        linear_combination -h
      rcases div_eq_zero_iff.mp hzero with hnum | hden
      · rcases mul_eq_zero.mp hnum with h1' | h2'
        · exact hwkp1_ne h1'
        · exact hwkm1_ne h2'
      · exact pow_ne_zero 2 hwk_ne hden
    have hsub_ne : xk - x ≠ 0 := sub_ne_zero.mpr hxk_ne
    have hPkp1 : (k + 1) • P = k • P + P := add_nsmul P k 1
    rw [hPkp1, hPk, WeierstrassCurve.Affine.Point.add_of_X_ne hxk_ne]
    have hPkm1_eq : k • P + (-P) = (k - 1) • P := by
      have hksub : (k - 1) + 1 = k := by omega
      calc k • P + (-P) = ((k - 1) + 1) • P + (-P) := by rw [hksub]
        _ = (k - 1) • P + P + (-P) := by rw [add_nsmul, one_smul]
        _ = (k - 1) • P := by abel
    rw [hPk, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.add_of_X_ne hxk_ne, hPkm1] at hPkm1_eq
    have hxkm1_add : W.addX xk x (W.slope xk x yk (W.negY x y)) = xkm1 :=
      (WeierstrassCurve.Affine.Point.some.inj hPkm1_eq).1
    let Lp := W.slope xk x yk y
    have hLp : Lp = (yk - y) / (xk - x) := WeierstrassCurve.Affine.slope_of_X_ne hxk_ne
    have hLm : W.slope xk x yk (W.negY x y) = (yk - W.negY x y) / (xk - x) :=
      WeierstrassCurve.Affine.slope_of_X_ne hxk_ne
    have hcast_km1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have hxkm1' : xkm1 = x - (w (k : ℤ) * w ((k : ℤ) - 2)) / w ((k : ℤ) - 1) ^ 2 := by
      have h' : xkm1 = x - (w (((k - 1 : ℕ) : ℤ) + 1) * w (((k - 1 : ℕ) : ℤ) - 1)) /
          w ((k - 1 : ℕ) : ℤ) ^ 2 := hxkm1
      rw [h', hcast_km1]
      have e1 : (k : ℤ) - 1 + 1 = (k : ℤ) := by ring
      have e2 : (k : ℤ) - 1 - 1 = (k : ℤ) - 2 := by ring
      rw [e1, e2]
    have hsubk : xk - x = -(w ((k : ℤ) + 1) * w ((k : ℤ) - 1)) / w (k : ℤ) ^ 2 := by
      rw [hxk_w]; ring
    have hxkp1 : W.addX xk x Lp = x - (w ((k : ℤ) + 2) * w (k : ℤ)) / w ((k : ℤ) + 1) ^ 2 := by
      have hdiff : W.addX xk x Lp - xkm1 = -w 2 * (2 * yk + W.a₁ * xk + W.a₃) / (xk - x) ^ 2 := by
        rw [← hxkm1_add, hLm, hLp]
        simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, hw2]
        field_simp [hsub_ne]
        ring
      have hgoal : W.addX xk x Lp = xkm1 - w 2 * (2 * yk + W.a₁ * xk + W.a₃) / (xk - x) ^ 2 := by
        linear_combination hdiff
      rw [hgoal, hxkm1', hyk_w, hsubk]
      field_simp [hwk_ne, hwkp1_ne, hwkm1_ne, hw2_ne]
      ring
    refine ⟨_, _, _, rfl, ?_, ?_⟩
    · change W.addX xk x Lp =
        x - (w (((k + 1 : ℕ) : ℤ) + 1) * w (((k + 1 : ℕ) : ℤ) - 1)) / w ((k + 1 : ℕ) : ℤ) ^ 2
      have hc : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [hc]
      have e1 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
      have e2 : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
      rw [e1, e2]
      exact hxkp1
    · change 2 * W.addY xk x yk Lp + W.a₁ * W.addX xk x Lp + W.a₃ =
        (w (((k + 1 : ℕ) : ℤ) + 2) * w (((k + 1 : ℕ) : ℤ) - 1) ^ 2 -
          w (((k + 1 : ℕ) : ℤ) - 2) * w (((k + 1 : ℕ) : ℤ) + 1) ^ 2) /
        (w 2 * w ((k + 1 : ℕ) : ℤ) ^ 3)
      have hc : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [hc]
      have e3 : (k : ℤ) + 1 + 2 = (k : ℤ) + 3 := by ring
      have e4 : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
      have e5 : (k : ℤ) + 1 - 2 = (k : ℤ) - 1 := by ring
      have e6 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
      rw [e3, e4, e5, e6]
      have hline : 2 * W.addY xk x yk Lp + W.a₁ * W.addX xk x Lp + W.a₃ =
          -((2 * yk + W.a₁ * xk + W.a₃ - w 2) / (xk - x) * (W.addX xk x Lp - x) + w 2) := by
        simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
          WeierstrassCurve.Affine.negAddY, hLp, hw2]
        field_simp [hsub_ne]
        ring
      have hsubkp1 : W.addX xk x Lp - x = -(w ((k : ℤ) + 2) * w (k : ℤ)) / w ((k : ℤ) + 1) ^ 2 := by
        rw [hxkp1]; ring
      rw [hline, hyk_w, hsubk, hsubkp1]
      have hR1 : w ((k : ℤ) + 2) * w ((k : ℤ) - 2) =
          w ((k : ℤ) + 1) * w ((k : ℤ) - 1) * w 2 ^ 2 - w 3 * w (k : ℤ) ^ 2 := by
        have r := hward (k : ℤ) 2
        have ea : (2 : ℤ) + 1 = 3 := rfl
        have eb : (2 : ℤ) - 1 = 1 := rfl
        rw [ea, eb, hw1, mul_one] at r
        exact r
      have hR2 : w ((k : ℤ) + 3) * w ((k : ℤ) - 1) =
          w ((k : ℤ) + 2) * w (k : ℤ) * w 2 ^ 2 - w 3 * w ((k : ℤ) + 1) ^ 2 := by
        have r := hward ((k : ℤ) + 1) 2
        have ea : (2 : ℤ) + 1 = 3 := rfl
        have eb : (2 : ℤ) - 1 = 1 := rfl
        have ec1 : (k : ℤ) + 1 + 2 = (k : ℤ) + 3 := by ring
        have ec2 : (k : ℤ) + 1 - 2 = (k : ℤ) - 1 := by ring
        have ec3 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
        have ec4 : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
        rw [ea, eb, ec1, ec2, ec3, ec4, hw1, mul_one] at r
        exact r
      field_simp [hwk_ne, hwkp1_ne, hwkm1_ne, hw2_ne]
      linear_combination w ((k : ℤ) + 1) ^ 2 * hR1 - w (k : ℤ) ^ 2 * hR2

end EvalAtPoint

section FirstZero

variable {Ω : Type*} [Field Ω]

private lemma eq_or_eq_neg_of_eq_x (W : WeierstrassCurve.Affine Ω) {x y₁ y₂ : Ω}
    {h₁ : W.Nonsingular x y₁} {h₂ : W.Nonsingular x y₂} :
    WeierstrassCurve.Affine.Point.some x y₁ h₁ = WeierstrassCurve.Affine.Point.some x y₂ h₂ ∨
    WeierstrassCurve.Affine.Point.some x y₁ h₁ = -(WeierstrassCurve.Affine.Point.some x y₂ h₂) :=
  WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep (by
    simp [WeierstrassCurve.Affine.Point.xRep_some])

private lemma first_zero_props [CharZero Ω] [DecidableEq Ω] (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hns : W.Nonsingular x y) {d : ℕ} (hd2 : 2 ≤ d)
    (hwd : (W.ψ d).evalEval x y = 0)
    (hmin : ∀ k : ℕ, 1 ≤ k → k < d → (W.ψ k).evalEval x y ≠ 0) :
    let P : W.Point := WeierstrassCurve.Affine.Point.some x y hns
    d • P = 0 ∧
    (W.ψ ((d : ℤ) + 1)).evalEval x y ≠ 0 ∧
    (∀ m : ℕ, (W.ψ m).evalEval x y = 0 ↔ d ∣ m) := by
  intro P
  have hEq : W.Equation x y := hns.1
  let w : ℤ → Ω := fun n => (W.ψ n).evalEval x y
  have hw0 : w 0 = 0 := by simp [w]
  have hw2_def : w 2 = 2 * y + W.a₁ * x + W.a₃ := evalEval_ψ_two W x y
  have hward : ∀ m n : ℤ, w (m + n) * w (m - n) =
      w (m + 1) * w (m - 1) * w n ^ 2 - w (n + 1) * w (n - 1) * w m ^ 2 :=
    evalEval_ψ_ward W hEq
  rcases eq_or_lt_of_le hd2 with rfl | hd3
  · -- Case d = 2
    have hw2 : w 2 = 0 := hwd
    have h2P : (2 : ℕ) • P = 0 := by
      rw [two_nsmul]
      have hy : y = W.negY x y := by
        rw [WeierstrassCurve.Affine.negY]
        have : 2 * y + W.a₁ * x + W.a₃ = 0 := by rwa [← hw2_def]
        linear_combination this
      exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy
    have hw3_ne : w 3 ≠ 0 := by
      have h3 := evalEval_ψ_three_of_two_eq_zero W hEq hw2
      have hpY : W.polynomialY.evalEval x y = 0 := by
        rw [WeierstrassCurve.Affine.evalEval_polynomialY, ← hw2_def]; exact hw2
      have hpX : W.polynomialX.evalEval x y ≠ 0 := by
        rcases hns.2 with hx | hy
        · exact hx
        · exact absurd hpY hy
      change (W.ψ 3).evalEval x y ≠ 0
      rw [h3]
      exact neg_ne_zero.mpr (pow_ne_zero 2 hpX)
    have hdiv : ∀ m : ℕ, w m = 0 ↔ 2 ∣ m := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        by_cases hm_even : Even m
        · obtain ⟨j, rfl⟩ := hm_even
          constructor
          · intro _; exact ⟨j, by omega⟩
          · intro _
            have hje : Even ((j + j : ℕ) : ℤ) := by
              refine ⟨(j : ℤ), ?_⟩; push_cast; ring
            exact evalEval_ψ_even_zero W hEq hw2 hje
        · have hm_odd : Odd m := Nat.not_even_iff_odd.mp hm_even
          have hndiv : ¬ 2 ∣ m := by rwa [← even_iff_two_dvd]
          refine ⟨fun h => absurd h ?_, fun h => absurd h hndiv⟩
          obtain ⟨k, rfl⟩ := hm_odd
          by_cases hk0 : k = 0
          · subst hk0; simp [w]
          by_cases hk1 : k = 1
          · subst hk1; simpa [w] using hw3_ne
          have hodd : w ((2 * k + 1 : ℕ) : ℤ) =
              w ((k : ℤ) + 2) * w (k : ℤ) ^ 3 - w ((k : ℤ) - 1) * w ((k : ℤ) + 1) ^ 3 := by
            have h := congr_arg (Polynomial.evalEval x y) (W.ψ_odd (k : ℤ))
            simpa [w] using h
          rw [hodd]
          by_cases hk_even : Even k
          · have hwk0 : w (k : ℤ) = 0 := by
              apply evalEval_ψ_even_zero W hEq hw2
              obtain ⟨j, rfl⟩ := hk_even
              exact ⟨(j : ℤ), by push_cast; ring⟩
            have hkm1_ne : w ((k : ℤ) - 1) ≠ 0 := by
              have h1 := ih (k - 1) (by omega)
              have hc : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
              rw [← hc]
              intro hz
              have hd : 2 ∣ k - 1 := h1.mp hz
              obtain ⟨j, hj⟩ := hk_even
              omega
            have hkp1_ne : w ((k : ℤ) + 1) ≠ 0 := by
              have h1 := ih (k + 1) (by omega)
              have hc : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
              rw [← hc]
              intro hz
              have hd : 2 ∣ k + 1 := h1.mp hz
              obtain ⟨j, hj⟩ := hk_even
              omega
            rw [hwk0]
            simp only [zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_sub, neg_ne_zero]
            exact mul_ne_zero hkm1_ne (pow_ne_zero 3 hkp1_ne)
          · have hkp1_even : Even (k + 1) := by
              obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.mp hk_even
              exact ⟨j + 1, by omega⟩
            have hwkp10 : w ((k : ℤ) + 1) = 0 := by
              apply evalEval_ψ_even_zero W hEq hw2
              obtain ⟨j, hj⟩ := hkp1_even
              exact ⟨(j : ℤ), by omega⟩
            have hwk_ne : w (k : ℤ) ≠ 0 := by
              have h1 := ih k (by omega)
              intro hz
              exact hk_even (even_iff_two_dvd.mpr (h1.mp hz))
            have hkp2_ne : w ((k : ℤ) + 2) ≠ 0 := by
              have h1 := ih (k + 2) (by omega)
              have hc : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
              rw [← hc]
              intro hz
              have hd : 2 ∣ k + 2 := h1.mp hz
              obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hk_even
              omega
            rw [hwkp10]
            simp only [zero_pow (by norm_num : 3 ≠ 0), mul_zero, sub_zero]
            exact mul_ne_zero hkp2_ne (pow_ne_zero 3 hwk_ne)
    exact ⟨h2P, by simpa [w] using hw3_ne, hdiv⟩
  · -- Case d ≥ 3
    have hd_ge3 : 3 ≤ d := by omega
    obtain ⟨xdm1, ydm1, hnsdm1, hPdm1, hxdm1, hydm1⟩ :=
      nsmul_coords W hns (d - 1) (by omega) (fun i hi1 hi2 => hmin i hi1 (by omega))
    have hc_dm1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    have e_p1 : ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) := by omega
    have e_m1 : ((d - 1 : ℕ) : ℤ) - 1 = (d : ℤ) - 2 := by omega
    have e_p2 : ((d - 1 : ℕ) : ℤ) + 2 = (d : ℤ) + 1 := by omega
    have e_m2 : ((d - 1 : ℕ) : ℤ) - 2 = (d : ℤ) - 3 := by omega
    have hxdm1_eq : xdm1 = x := by
      rw [e_p1, e_m1, hc_dm1] at hxdm1
      have h' : xdm1 = x - (w (d : ℤ) * w ((d : ℤ) - 2)) / w ((d : ℤ) - 1) ^ 2 := hxdm1
      rw [h', show w (d : ℤ) = 0 from hwd]
      ring
    have hPdm1_neg : (d - 1) • P = -P := by
      subst hxdm1_eq
      rcases eq_or_eq_neg_of_eq_x W (h₁ := hnsdm1) (h₂ := hns) with heq | hneg
      · exfalso
        have hdm2_zero : (d - 2) • P = 0 := by
          have hsub : (d - 2) + 1 = d - 1 := by omega
          have h1 : (d - 2) • P + P = P := by
            calc (d - 2) • P + P = (d - 2) • P + 1 • P := by rw [one_smul]
              _ = ((d - 2) + 1) • P := (add_nsmul P (d - 2) 1).symm
              _ = (d - 1) • P := by rw [hsub]
              _ = P := by rw [hPdm1, heq]
          exact add_eq_right.mp h1
        obtain ⟨_, _, hnsdm2, hPdm2, _, _⟩ :=
          nsmul_coords W hns (d - 2) (by omega) (fun i hi1 hi2 => hmin i hi1 (by omega))
        rw [hdm2_zero] at hPdm2
        exact WeierstrassCurve.Affine.Point.some_ne_zero hnsdm2 hPdm2.symm
      · rw [hPdm1, hneg]
    have hdP : d • P = 0 := by
      have hsub : (d - 1) + 1 = d := by omega
      calc d • P = ((d - 1) + 1) • P := by rw [hsub]
        _ = (d - 1) • P + P := by rw [add_nsmul, one_smul]
        _ = -P + P := by rw [hPdm1_neg]
        _ = 0 := neg_add_cancel P
    have hydm1_neg : ydm1 = W.negY x y := by
      rw [hPdm1, WeierstrassCurve.Affine.Point.neg_some] at hPdm1_neg
      exact (WeierstrassCurve.Affine.Point.some.inj hPdm1_neg).2
    have hwdp1_ne : w ((d : ℤ) + 1) ≠ 0 := by
      have hy_val : 2 * ydm1 + W.a₁ * xdm1 + W.a₃ = -w 2 := by
        rw [hydm1_neg, hxdm1_eq, WeierstrassCurve.Affine.negY, hw2_def]
        ring
      rw [e_p2, e_m1, e_m2, e_p1, hc_dm1] at hydm1
      have hy_f : 2 * ydm1 + W.a₁ * xdm1 + W.a₃ =
          (w ((d : ℤ) + 1) * w ((d : ℤ) - 2) ^ 2 - w ((d : ℤ) - 3) * w (d : ℤ) ^ 2) /
            (w 2 * w ((d : ℤ) - 1) ^ 3) := hydm1
      rw [hy_val, show w (d : ℤ) = 0 from hwd] at hy_f
      have hw2_ne : w 2 ≠ 0 := hmin 2 (by omega) (by omega)
      have hwdm1_ne : w ((d : ℤ) - 1) ≠ 0 := by
        have := hmin (d - 1) (by omega) (by omega)
        simpa [w, hc_dm1] using this
      have hden_ne : w 2 * w ((d : ℤ) - 1) ^ 3 ≠ 0 :=
        mul_ne_zero hw2_ne (pow_ne_zero 3 hwdm1_ne)
      have hprod : w ((d : ℤ) + 1) * w ((d : ℤ) - 2) ^ 2 = -w 2 ^ 2 * w ((d : ℤ) - 1) ^ 3 := by
        have h1 := (eq_div_iff hden_ne).mp hy_f
        linear_combination -h1
      intro hzero
      rw [hzero, zero_mul] at hprod
      have hrhs_ne : -w 2 ^ 2 * w ((d : ℤ) - 1) ^ 3 ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hw2_ne)) (pow_ne_zero 3 hwdm1_ne)
      exact hrhs_ne hprod.symm
    have hdiv : ∀ m : ℕ, w m = 0 ↔ d ∣ m := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        by_cases hmlt : m < d
        · by_cases hm0 : m = 0
          · subst hm0; simp [hw0]
          · have hne : w m ≠ 0 := hmin m (by omega) hmlt
            have hndiv : ¬ d ∣ m := Nat.not_dvd_of_pos_of_lt (by omega) hmlt
            exact ⟨fun h => absurd h hne, fun h => absurd h hndiv⟩
        · by_cases hdvd : d ∣ m
          · refine ⟨fun _ => hdvd, fun _ => ?_⟩
            obtain ⟨q, rfl⟩ := hdvd
            have hq1 : 1 ≤ q := by
              rcases Nat.eq_zero_or_pos q with rfl | hqp
              · omega
              · exact hqp
            rcases eq_or_lt_of_le hq1 with rfl | hq2
            · simpa [w] using hwd
            -- q ≥ 2: apply hward to a = (q - 1) * d + 1, b = d - 1
            let a : ℕ := (q - 1) * d + 1
            let b : ℕ := d - 1
            have hr := hward (a : ℤ) (b : ℤ)
            have hadd : (a : ℤ) + (b : ℤ) = ((d * q : ℕ) : ℤ) := by
              dsimp only [a, b]
              have h1 : (q - 1) * d + d = d * q := by
                have : (q - 1) + 1 = q := by omega
                calc (q - 1) * d + d = ((q - 1) + 1) * d := by ring
                  _ = q * d := by rw [this]
                  _ = d * q := Nat.mul_comm q d
              omega
            have hsub : (a : ℤ) - (b : ℤ) = (((q - 2) * d + 2 : ℕ) : ℤ) := by
              dsimp only [a, b]
              have h1 : (q - 1) * d = (q - 2) * d + d := by
                have : (q - 2) + 1 = q - 1 := by omega
                calc (q - 1) * d = ((q - 2) + 1) * d := by rw [this]
                  _ = (q - 2) * d + d := by ring
              omega
            have ham1 : (a : ℤ) - 1 = (((q - 1) * d : ℕ) : ℤ) := by
              dsimp only [a]; push_cast; ring
            have hbp1 : (b : ℤ) + 1 = (d : ℤ) := by
              dsimp only [b]; omega
            have hwam1 : w ((a : ℤ) - 1) = 0 := by
              rw [ham1]
              have hlt : (q - 1) * d < d * q := by
                rw [Nat.mul_comm d q]
                exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
              exact (ih ((q - 1) * d) hlt).mpr ⟨q - 1, by ring⟩
            have hwbp1 : w ((b : ℤ) + 1) = 0 := by rw [hbp1]; exact hwd
            have hwsub_ne : w ((a : ℤ) - (b : ℤ)) ≠ 0 := by
              rw [hsub]
              have hlt : (q - 2) * d + 2 < d * q := by
                have : (q - 2) * d + 2 * d = d * q := by
                  have hq : (q - 2) + 2 = q := by omega
                  calc (q - 2) * d + 2 * d = ((q - 2) + 2) * d := by ring
                    _ = q * d := by rw [hq]
                    _ = d * q := Nat.mul_comm q d
                omega
              intro hz
              have hd2' : d ∣ (q - 2) * d + 2 := (ih ((q - 2) * d + 2) hlt).mp hz
              have hd_two : d ∣ 2 := (Nat.dvd_add_right ⟨q - 2, by ring⟩).mp hd2'
              have hle : d ≤ 2 := Nat.le_of_dvd (by norm_num) hd_two
              omega
            rw [hadd, hwam1, hwbp1] at hr
            have hzero : w ((d * q : ℕ) : ℤ) * w ((a : ℤ) - (b : ℤ)) = 0 := by
              linear_combination hr
            exact (mul_eq_zero.mp hzero).resolve_right hwsub_ne
          · refine ⟨fun hz => absurd hz ?_, fun h => absurd h hdvd⟩
            -- m ≥ d, ¬ d ∣ m: write m = a + d with a = m - d ≥ 1, ¬ d ∣ a
            let a : ℕ := m - d
            have ha_lt : a < m := by omega
            have ha_ndiv : ¬ d ∣ a := by
              intro ⟨k, hk⟩
              exact hdvd ⟨k + 1, by rw [mul_add, mul_one, ← hk]; dsimp only [a]; omega⟩
            have hwa_ne : w (a : ℤ) ≠ 0 := fun hz => ha_ndiv ((ih a ha_lt).mp hz)
            have hwdm1_ne : w ((d : ℤ) - 1) ≠ 0 := by
              have := hmin (d - 1) (by omega) (by omega)
              simpa [w, hc_dm1] using this
            have hr := hward (a : ℤ) (d : ℤ)
            have hadd : (a : ℤ) + (d : ℤ) = (m : ℤ) := by dsimp only [a]; omega
            rw [hadd, show w (d : ℤ) = 0 from hwd] at hr
            have hprod_ne : w (m : ℤ) * w ((a : ℤ) - (d : ℤ)) ≠ 0 := by
              rw [hr]
              simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_sub, neg_ne_zero]
              exact mul_ne_zero (mul_ne_zero hwdp1_ne hwdm1_ne) (pow_ne_zero 2 hwa_ne)
            exact left_ne_zero_of_mul hprod_ne
    exact ⟨hdP, hwdp1_ne, hdiv⟩

end FirstZero

section MainProof

variable {Ω : Type*} [Field Ω]

private lemma exists_y_of_x [IsAlgClosed Ω] (W : WeierstrassCurve.Affine Ω) (x : Ω) :
    ∃ y : Ω, W.Equation x y := by
  let q : Polynomial Ω :=
    X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hdeg : q.degree ≠ 0 := by
    have hq_monic : q.Monic := by
      have h1 : (X ^ 2 + C (W.a₁ * x + W.a₃) * X : Polynomial Ω).Monic := by
        refine (monic_X_pow 2).add_of_left ?_
        calc (C (W.a₁ * x + W.a₃) * X).degree ≤ (1 : WithBot ℕ) := by
              calc (C (W.a₁ * x + W.a₃) * X).degree ≤ (C (W.a₁ * x + W.a₃)).degree + X.degree :=
                    degree_mul_le _ _
                _ ≤ 0 + 1 := add_le_add degree_C_le (by rw [degree_X])
                _ = 1 := by norm_num
          _ < (2 : WithBot ℕ) := by decide
          _ = (X ^ 2 : Polynomial Ω).degree := by rw [degree_X_pow]; rfl
      refine h1.sub_of_left ?_
      have hd1 : (X ^ 2 + C (W.a₁ * x + W.a₃) * X : Polynomial Ω).degree = 2 := by
        rw [degree_add_eq_left_of_degree_lt]
        · rw [degree_X_pow]; rfl
        · calc (C (W.a₁ * x + W.a₃) * X).degree ≤ 0 + 1 :=
                (degree_mul_le _ _).trans (add_le_add degree_C_le (by rw [degree_X]))
            _ < (X ^ 2 : Polynomial Ω).degree := by rw [degree_X_pow]; decide
      rw [hd1]
      exact degree_C_le.trans_lt (by decide)
    have hnd : q.natDegree = 2 := by
      have h1 : (X ^ 2 + C (W.a₁ * x + W.a₃) * X : Polynomial Ω).natDegree = 2 := by
        rw [natDegree_add_eq_left_of_natDegree_lt]
        · exact natDegree_X_pow 2
        · calc (C (W.a₁ * x + W.a₃) * X).natDegree ≤ X.natDegree := natDegree_C_mul_le _ _
            _ = 1 := natDegree_X
            _ < (X ^ 2 : Polynomial Ω).natDegree := by rw [natDegree_X_pow]; omega
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact h1
      · rw [natDegree_C, h1]; omega
    rw [degree_eq_natDegree hq_monic.ne_zero, hnd]
    decide
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q hdeg
  refine ⟨y, ?_⟩
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [q, Polynomial.IsRoot.def, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hy
  linear_combination hy

private lemma prime_torsion_iff_eval_ΨSq [CharZero Ω] [DecidableEq Ω]
    (W : WeierstrassCurve.Affine Ω) {x y : Ω} (hns : W.Nonsingular x y) {p : ℕ} (hp : p.Prime) :
    let P : W.Point := WeierstrassCurve.Affine.Point.some x y hns
    p • P = 0 ↔ (W.ΨSq p).eval x = 0 := by
  intro P
  have hEq : W.Equation x y := hns.1
  have hsq : (W.ψ p).evalEval x y ^ 2 = (W.ΨSq p).eval x := evalEval_ψ_sq W hEq p
  rw [← hsq, sq_eq_zero_iff]
  constructor
  · intro hpP
    by_contra hwp_ne
    by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ k < p ∧ (W.ψ k).evalEval x y = 0
    · classical
      let d := Nat.find hex
      have hd_spec : 1 ≤ d ∧ d < p ∧ (W.ψ d).evalEval x y = 0 := Nat.find_spec hex
      have hd2 : 2 ≤ d := by
        by_contra hlt
        have hd1 : d = 1 := by omega
        rw [hd1] at hd_spec
        simp at hd_spec
      have hmin : ∀ k : ℕ, 1 ≤ k → k < d → (W.ψ k).evalEval x y ≠ 0 := by
        intro k hk1 hkd hwk
        exact Nat.find_min hex hkd ⟨hk1, by omega, hwk⟩
      have hdP : d • P = 0 := (first_zero_props W hns hd2 hd_spec.2.2 hmin).1
      have hcop : Nat.Coprime d p :=
        ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hd_spec.2.1)).symm
      have hgcd : Nat.gcd d p = 1 := hcop
      have h1P : P = 0 := by
        have hbez : (Nat.gcd d p : ℤ) = (d : ℤ) * Nat.gcdA d p + (p : ℤ) * Nat.gcdB d p :=
          Nat.gcd_eq_gcd_ab d p
        have hP0 : ((Nat.gcd d p : ℕ) : ℤ) • P = 0 := by
          rw [hbez, add_zsmul, mul_comm (d : ℤ), mul_comm (p : ℤ), mul_zsmul, mul_zsmul]
          have hdZ : (d : ℤ) • P = 0 := by simpa using hdP
          have hpZ : (p : ℤ) • P = 0 := by simpa using hpP
          rw [hdZ, hpZ, smul_zero, smul_zero, add_zero]
        rw [hgcd] at hP0
        simp at hP0
      exact WeierstrassCurve.Affine.Point.some_ne_zero hns h1P
    · push Not at hex
      have hall : ∀ i : ℕ, 1 ≤ i → i ≤ p → (W.ψ i).evalEval x y ≠ 0 := by
        intro i hi1 hip
        rcases eq_or_lt_of_le hip with rfl | hilt
        · exact hwp_ne
        · exact hex i hi1 hilt
      obtain ⟨_, _, hnsp, hPp, _, _⟩ := nsmul_coords W hns p hp.one_le hall
      rw [hpP] at hPp
      exact WeierstrassCurve.Affine.Point.some_ne_zero hnsp hPp.symm
  · intro hwp0
    classical
    have hex : ∃ k : ℕ, 1 ≤ k ∧ (W.ψ k).evalEval x y = 0 := ⟨p, hp.one_le, hwp0⟩
    let d := Nat.find hex
    have hd_spec : 1 ≤ d ∧ (W.ψ d).evalEval x y = 0 := Nat.find_spec hex
    have hd2 : 2 ≤ d := by
      by_contra hlt
      have hd1 : d = 1 := by omega
      rw [hd1] at hd_spec
      simp at hd_spec
    have hmin : ∀ k : ℕ, 1 ≤ k → k < d → (W.ψ k).evalEval x y ≠ 0 := by
      intro k hk1 hkd hwk
      exact Nat.find_min hex hkd ⟨hk1, hwk⟩
    obtain ⟨hdP, _, hdiv⟩ := first_zero_props W hns hd2 hd_spec.2 hmin
    have hdvd : d ∣ p := (hdiv p).mp hwp0
    rcases hp.eq_one_or_self_of_dvd d hdvd with hd1 | rfl
    · omega
    · exact hdP

private lemma prime_Φ_ne_zero_of_ΨSq_eq_zero [CharZero Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    (W : WeierstrassCurve.Affine Ω) [W.IsElliptic]
    {p : ℕ} (hp : p.Prime) {x : Ω} (hΨ : (W.ΨSq p).eval x = 0) :
    (W.Φ p).eval x ≠ 0 := by
  obtain ⟨y, hEq⟩ := exists_y_of_x W x
  have hns : W.Nonsingular x y := W.equation_iff_nonsingular.mp hEq
  have hwp0 : (W.ψ p).evalEval x y = 0 := by
    have hsq := evalEval_ψ_sq W hEq p
    rw [hΨ] at hsq
    exact sq_eq_zero_iff.mp hsq
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ (W.ψ k).evalEval x y = 0 := ⟨p, hp.one_le, hwp0⟩
  let d := Nat.find hex
  have hd_spec : 1 ≤ d ∧ (W.ψ d).evalEval x y = 0 := Nat.find_spec hex
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    rw [hd1] at hd_spec
    simp at hd_spec
  have hmin : ∀ k : ℕ, 1 ≤ k → k < d → (W.ψ k).evalEval x y ≠ 0 := by
    intro k hk1 hkd hwk
    exact Nat.find_min hex hkd ⟨hk1, hwk⟩
  obtain ⟨_, hwdp1_ne, hdiv⟩ := first_zero_props W hns hd2 hd_spec.2 hmin
  have hdvd : d ∣ p := (hdiv p).mp hwp0
  have hdp : d = p := (hp.eq_one_or_self_of_dvd d hdvd).resolve_left (by omega)
  subst hdp
  have hwpm1_ne : (W.ψ ((d : ℤ) - 1)).evalEval x y ≠ 0 := by
    have := hmin (d - 1) (by omega) (by omega)
    have hc : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    simpa [hc] using this
  have hΦ := evalEval_Φ W hEq d
  rw [hwp0, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_sub] at hΦ
  rw [← hΦ]
  exact neg_ne_zero.mpr (mul_ne_zero hwdp1_ne hwpm1_ne)

private lemma prime_surj_and_finite_torsion [CharZero Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    (W : WeierstrassCurve.Affine Ω) [W.IsElliptic]
    (p : ℕ) (hp : p.Prime) :
    Function.Surjective (fun P : W.Point ↦ p • P) ∧
    Finite {P : W.Point // p • P = 0} := by
  constructor
  · -- Surjectivity of multiplication by p
    intro Q
    cases Q with
    | zero =>
      exact ⟨0, nsmul_zero p⟩
    | some x₀ y₀ h₀ =>
      let f : Polynomial Ω := W.Φ p - C x₀ * W.ΨSq p
      have hdeg_lt : (C x₀ * W.ΨSq p).natDegree < (W.Φ p).natDegree := by
        have hΦdeg : (W.Φ p).natDegree = p ^ 2 := by
          simp [W.natDegree_Φ]
        have hΨdeg : (W.ΨSq p).natDegree ≤ p ^ 2 - 1 := by
          simpa using W.natDegree_ΨSq_le (p : ℤ)
        have hp2 : 1 ≤ p ^ 2 := by nlinarith [hp.two_le]
        calc (C x₀ * W.ΨSq p).natDegree ≤ (W.ΨSq p).natDegree := natDegree_C_mul_le _ _
          _ ≤ p ^ 2 - 1 := hΨdeg
          _ < p ^ 2 := by omega
          _ = (W.Φ p).natDegree := hΦdeg.symm
      have hf_natDeg : f.natDegree = p ^ 2 := by
        rw [natDegree_sub_eq_left_of_natDegree_lt hdeg_lt]
        simp [W.natDegree_Φ]
      have hf_deg_ne : f.degree ≠ 0 := by
        have hf_ne : f ≠ 0 := by
          intro h0
          rw [h0, natDegree_zero] at hf_natDeg
          nlinarith [hp.two_le]
        rw [degree_eq_natDegree hf_ne, hf_natDeg]
        have hp_pos : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
        exact_mod_cast hp_pos
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f hf_deg_ne
      have hΦ_eq : (W.Φ p).eval x = x₀ * (W.ΨSq p).eval x := by
        simp only [f, Polynomial.IsRoot.def, eval_sub, eval_mul, eval_C] at hx
        linear_combination hx
      have hΨ_ne : (W.ΨSq p).eval x ≠ 0 := by
        intro hΨ0
        have hΦ0 : (W.Φ p).eval x = 0 := by rw [hΦ_eq, hΨ0, mul_zero]
        exact prime_Φ_ne_zero_of_ΨSq_eq_zero W hp hΨ0 hΦ0
      obtain ⟨y, hEq⟩ := exists_y_of_x W x
      have hns : W.Nonsingular x y := W.equation_iff_nonsingular.mp hEq
      let P : W.Point := WeierstrassCurve.Affine.Point.some x y hns
      have hwp_ne : (W.ψ p).evalEval x y ≠ 0 := by
        intro h0
        apply hΨ_ne
        rw [← evalEval_ψ_sq W hEq p, h0]
        ring
      have hx0_formula : x - (W.ψ ((p : ℤ) + 1)).evalEval x y * (W.ψ ((p : ℤ) - 1)).evalEval x y /
          (W.ψ p).evalEval x y ^ 2 = x₀ := by
        have hΦ := evalEval_Φ W hEq p
        have hsq := evalEval_ψ_sq W hEq p
        have hwp2_ne : (W.ψ p).evalEval x y ^ 2 ≠ 0 := pow_ne_zero 2 hwp_ne
        rw [← hsq] at hΦ_eq
        field_simp [hwp2_ne]
        linear_combination hΦ + hΦ_eq
      have hpP_x : ∃ (yp : Ω) (hnsp : W.Nonsingular x₀ yp),
          p • P = WeierstrassCurve.Affine.Point.some x₀ yp hnsp := by
        by_cases hall : ∀ i : ℕ, 1 ≤ i → i ≤ p → (W.ψ i).evalEval x y ≠ 0
        · obtain ⟨xp, yp, hnsp, hPp, hxp, _⟩ := nsmul_coords W hns p hp.one_le hall
          have hxp0 : xp = x₀ := by rw [hxp]; exact hx0_formula
          subst hxp0
          exact ⟨yp, hnsp, hPp⟩
        · push Not at hall
          classical
          have hex : ∃ k : ℕ, 1 ≤ k ∧ (W.ψ k).evalEval x y = 0 := by
            obtain ⟨i, hi1, _, hwi⟩ := hall
            exact ⟨i, hi1, hwi⟩
          let d := Nat.find hex
          have hd_spec : 1 ≤ d ∧ (W.ψ d).evalEval x y = 0 := Nat.find_spec hex
          have hd2 : 2 ≤ d := by
            by_contra hlt
            have hd1 : d = 1 := by omega
            rw [hd1] at hd_spec
            simp at hd_spec
          have hmin : ∀ k : ℕ, 1 ≤ k → k < d → (W.ψ k).evalEval x y ≠ 0 := by
            intro k hk1 hkd hwk
            exact Nat.find_min hex hkd ⟨hk1, hwk⟩
          obtain ⟨hdP, _, hdiv⟩ := first_zero_props W hns hd2 hd_spec.2 hmin
          have hndvd : ¬ d ∣ p := fun hdvd => hwp_ne ((hdiv p).mpr hdvd)
          let r := p % d
          let q := p / d
          have hr_pos : 1 ≤ r := by
            have : r ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
            omega
          have hr_lt : r < d := Nat.mod_lt p (by omega)
          have hp_eq : p • P = r • P := by
            have hdiv_eq : d * q + r = p := Nat.div_add_mod p d
            calc p • P = (d * q + r) • P := by rw [hdiv_eq]
              _ = (d * q) • P + r • P := add_nsmul P (d * q) r
              _ = q • (d • P) + r • P := by rw [mul_nsmul]
              _ = q • (0 : W.Point) + r • P := by rw [hdP]
              _ = r • P := by rw [smul_zero, zero_add]
          obtain ⟨xr, yr, hnsr, hPr, hxr, _⟩ :=
            nsmul_coords W hns r hr_pos (fun i hi1 hi2 => hmin i hi1 (by omega))
          have hwr_ne : (W.ψ r).evalEval x y ≠ 0 := hmin r hr_pos hr_lt
          have hward_pr := evalEval_ψ_ward W hEq (p : ℤ) (r : ℤ)
          have hsub_eq : (p : ℤ) - (r : ℤ) = ((d * q : ℕ) : ℤ) := by
            have hdiv_eq : d * q + r = p := Nat.div_add_mod p d
            omega
          have hw_sub0 : (W.ψ ((p : ℤ) - (r : ℤ))).evalEval x y = 0 := by
            rw [hsub_eq]
            exact (hdiv (d * q)).mpr ⟨q, rfl⟩
          rw [hw_sub0, mul_zero] at hward_pr
          have hxr0 : xr = x₀ := by
            rw [hxr, ← hx0_formula]
            have hwp2_ne : (W.ψ p).evalEval x y ^ 2 ≠ 0 := pow_ne_zero 2 hwp_ne
            have hwr2_ne : (W.ψ r).evalEval x y ^ 2 ≠ 0 := pow_ne_zero 2 hwr_ne
            field_simp [hwp2_ne, hwr2_ne]
            linear_combination -hward_pr
          subst hxr0
          exact ⟨yr, hnsr, by rw [hp_eq, hPr]⟩
      obtain ⟨yp, hnsp, hPp⟩ := hpP_x
      rcases eq_or_eq_neg_of_eq_x W (h₁ := hnsp) (h₂ := h₀) with heq | hneg
      · refine ⟨P, ?_⟩
        dsimp only
        rw [hPp, heq]
      · refine ⟨-P, ?_⟩
        dsimp only
        rw [smul_neg, hPp, hneg, neg_neg]
  · -- Finiteness of p-torsion
    classical
    have hΨ_ne : W.ΨSq p ≠ 0 := W.ΨSq_ne_zero (by exact_mod_cast hp.ne_zero)
    let S : Finset Ω := (W.ΨSq p).roots.toFinset
    let f : {P : W.Point // p • P = 0} → Option {x : Ω // x ∈ S} := fun ⟨P, hP⟩ =>
      match P, hP with
      | WeierstrassCurve.Affine.Point.zero, _ => none
      | WeierstrassCurve.Affine.Point.some x y hns, hP =>
        some ⟨x, Multiset.mem_toFinset.mpr ((mem_roots hΨ_ne).mpr (by
          simpa [Polynomial.IsRoot.def] using
            (prime_torsion_iff_eval_ΨSq W hns hp).mp hP))⟩
    have hfib : ∀ opt : Option {x : Ω // x ∈ S},
        Finite {q : {P : W.Point // p • P = 0} // f q = opt} := by
      intro opt
      cases opt with
      | none =>
        have : Subsingleton {q : {P : W.Point // p • P = 0} // f q = none} :=
          ⟨fun ⟨⟨P₁, hP₁⟩, hf₁⟩ ⟨⟨P₂, hP₂⟩, hf₂⟩ => by
            cases P₁ with
            | zero =>
              cases P₂ with
              | zero => rfl
              | some x₂ y₂ h₂ => simp [f] at hf₂
            | some x₁ y₁ h₁ => simp [f] at hf₁⟩
        exact Finite.of_subsingleton
      | some xS =>
        by_cases hne : Nonempty {q : {P : W.Point // p • P = 0} // f q = some xS}
        · obtain ⟨⟨⟨P₀, hP₀⟩, hf₀⟩⟩ := hne
          have hsub : ∀ q : {q : {P : W.Point // p • P = 0} // f q = some xS},
              q.1.1 = P₀ ∨ q.1.1 = -P₀ := by
            rintro ⟨⟨P, hP⟩, hfP⟩
            cases P₀ with
            | zero => simp [f] at hf₀
            | some x₀ y₀ h₀ =>
              cases P with
              | zero => simp [f] at hfP
              | some x y h =>
                simp only [f, Option.some.injEq] at hf₀ hfP
                have hx : x = x₀ := congr_arg Subtype.val (hfP.trans hf₀.symm)
                subst hx
                exact eq_or_eq_neg_of_eq_x W (h₁ := h) (h₂ := h₀)
          let g : {q : {P : W.Point // p • P = 0} // f q = some xS} → Bool :=
            fun q => decide (q.1.1 = P₀)
          refine Finite.of_injective g ?_
          intro q₁ q₂ hg
          apply Subtype.ext
          apply Subtype.ext
          rcases hsub q₁ with h1 | h1 <;> rcases hsub q₂ with h2 | h2
          · exact h1.trans h2.symm
          · simp only [g, h1, decide_true] at hg
            have : q₂.1.1 = P₀ := of_decide_eq_true hg.symm
            exact h1.trans this.symm
          · simp only [g, h2, decide_true] at hg
            have : q₁.1.1 = P₀ := of_decide_eq_true hg
            exact this.trans h2.symm
          · exact h1.trans h2.symm
        · rw [not_nonempty_iff] at hne
          infer_instance
    exact Finite.of_equiv (Σ opt : Option {x : Ω // x ∈ S},
      {q : {P : W.Point // p • P = 0} // f q = opt}) (Equiv.sigmaFiberEquiv f)

end MainProof

end B6R1H1

open scoped Classical in
theorem target_H1 :
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
      Function.Surjective (fun P : WeierstrassCurve.Affine.Point (E⁄(AlgebraicClosure ℚ)) ↦ p • P) ∧
      Finite {P : WeierstrassCurve.Affine.Point (E⁄(AlgebraicClosure ℚ)) // p • P = 0} := by
  intro E _ p hp
  have : (E⁄(AlgebraicClosure ℚ)).IsElliptic :=
    ⟨by
      change IsUnit (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).Δ
      rw [WeierstrassCurve.map_Δ]
      exact E.isUnit_Δ.map (algebraMap ℚ (AlgebraicClosure ℚ))⟩
  exact B6R1H1.prime_surj_and_finite_torsion (E⁄(AlgebraicClosure ℚ)) p hp

end OMA_B6_H1

/-
# Good-reduction local unramifiedness of `p`-division points (`B6.R1.H2`)

For an elliptic curve `E` over `ℚ`, a prime `p`, and a finite place `v` of `ℚ` with
good reduction (`v(aᵢ) ≤ 1`, `v(Δ) = 1`) and `v(p) = 1`, we prove that if `F / ℚ_v` is
a finite extension, `Q ∈ E(ℚ̄_v)` satisfies `p • (τ Q - Q) = 0` for all `τ ∈ Gal(ℚ̄_v / F)`,
and `s ∈ ℚ̄_vˣ` with `s^p ∈ F` is fixed by every `τ ∈ Gal(ℚ̄_v / F)` fixing `Q`, then
`v_A(s^p)` is a `p`-th power in `v_A(Fˣ)`.
-/

namespace OMA.LocalNeronOggShafarevich

open NumberField IsDedekindDomain WeierstrassCurve
open scoped WithZero

section SpectralEquivalence

variable (v : HeightOneSpectrum (𝓞 ℚ))

abbrev Kv (v : HeightOneSpectrum (𝓞 ℚ)) := v.adicCompletion ℚ
abbrev Ωv (v : HeightOneSpectrum (𝓞 ℚ)) := AlgebraicClosure (Kv v)

lemma exists_uniformizer_Kv :
    ∃ π : Kv v, Valued.v π = WithZero.exp (-1 : ℤ) ∧ π ≠ 0 ∧ 0 < ‖π‖ ∧ ‖π‖ < 1 := by
  obtain ⟨π₀, hπ₀⟩ := v.valuation_exists_uniformizer ℚ
  have hπ₀_ne : π₀ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ₀
    exact WithZero.exp_ne_zero hπ₀.symm
  let π : Kv v := algebraMap ℚ (Kv v) π₀
  have hvπ : Valued.v π = WithZero.exp (-1 : ℤ) :=
    (v.valuedAdicCompletion_eq_valuation' π₀).trans hπ₀
  have hπ_ne : π ≠ 0 := (map_ne_zero _).mpr hπ₀_ne
  have hnorm_pos : 0 < ‖π‖ := norm_pos_iff.mpr hπ_ne
  have hnorm_lt : ‖π‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff, hvπ]
    exact WithZero.exp_lt_exp.mpr (by omega)
  exact ⟨π, hvπ, hπ_ne, hnorm_pos, hnorm_lt⟩

noncomputable local instance instNontriviallyNormedFieldKv : NontriviallyNormedField (Kv v) where
  non_trivial := by
    obtain ⟨π, _, _, hpos, hlt⟩ := exists_uniformizer_Kv v
    refine ⟨π⁻¹, ?_⟩
    rw [norm_inv]
    exact (one_lt_inv₀ hpos).mpr hlt

lemma norm_le_one_iff_valued_le_one (x : Kv v) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 :=
  Valued.toNormedField.norm_le_one_iff

lemma norm_lt_one_iff_valued_lt_one (x : Kv v) : ‖x‖ < 1 ↔ Valued.v x < 1 :=
  Valued.toNormedField.norm_lt_one_iff

variable (A : ValuationSubring (Ωv v))
  (hA : (A.comap (algebraMap (Kv v) (Ωv v))).toSubring =
    (algebraMap (v.adicCompletionIntegers ℚ) (Kv v)).range)

include hA in
lemma valA_le_one_iff_Kv (y : Kv v) :
    A.valuation (algebraMap (Kv v) (Ωv v) y) ≤ 1 ↔ Valued.v y ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff]
  have h : y ∈ (A.comap (algebraMap (Kv v) (Ωv v))).toSubring ↔
      y ∈ (algebraMap (v.adicCompletionIntegers ℚ) (Kv v)).range := by rw [hA]
  constructor
  · intro hy
    obtain ⟨r, rfl⟩ := h.mp hy
    exact r.property
  · intro hy
    exact h.mpr ⟨⟨y, hy⟩, rfl⟩

include hA in
lemma valA_lt_one_iff_Kv (y : Kv v) :
    A.valuation (algebraMap (Kv v) (Ωv v) y) < 1 ↔ Valued.v y < 1 := by
  by_cases hy : y = 0
  · subst hy; simp
  · have h := valA_le_one_iff_Kv v A hA y⁻¹
    have hy' : algebraMap (Kv v) (Ωv v) y ≠ 0 := (map_ne_zero _).mpr hy
    have h1 : A.valuation (algebraMap (Kv v) (Ωv v) y⁻¹) ≤ 1 ↔
        1 ≤ A.valuation (algebraMap (Kv v) (Ωv v) y) := by
      rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy'))]
    have h2 : Valued.v y⁻¹ ≤ 1 ↔ 1 ≤ Valued.v y := by
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy))]
    rw [← not_le, ← not_le, ← h1, ← h2, h]

lemma valuation_le_one_of_isIntegral_coeffs {K : Type*} [Field K]
    (R : ValuationSubring K) (x : K) (P : Polynomial K) (hP : P.Monic)
    (heval : P.eval x = 0) (hcoeff : ∀ i, R.valuation (P.coeff i) ≤ 1) :
    R.valuation x ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hdeg_pos : 0 < P.natDegree := by
    by_contra h0
    have h0' : P.natDegree = 0 := by omega
    have h1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP h0'
    rw [h1, Polynomial.eval_one] at heval
    exact one_ne_zero heval
  have hsum : x ^ P.natDegree = -(∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i) := by
    have hrep := Polynomial.eval_eq_sum_range (p := P) x
    rw [Finset.sum_range_succ, hP.coeff_natDegree, one_mul] at hrep
    linear_combination heval - hrep
  have hlt : R.valuation (∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i) <
      R.valuation (x ^ P.natDegree) := by
    apply Valuation.map_sum_lt _ (by rw [map_pow]; exact (pow_pos (lt_trans (zero_lt_one' _) hgt) _).ne')
    intro i hi
    rw [Finset.mem_range] at hi
    rw [map_mul, map_pow, map_pow]
    calc R.valuation (P.coeff i) * R.valuation x ^ i
        ≤ 1 * R.valuation x ^ i := by gcongr; exact hcoeff i
      _ = R.valuation x ^ i := one_mul _
      _ < R.valuation x ^ P.natDegree := pow_lt_pow_right₀ hgt hi
  rw [hsum, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

include hA in
lemma valA_le_one_of_spectralNorm_le_one (x : Ωv v)
    (hx : spectralNorm (Kv v) (Ωv v) x ≤ 1) : A.valuation x ≤ 1 := by
  let P := minpoly (Kv v) x
  have hP_monic : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have hP_eval : (P.map (algebraMap (Kv v) (Ωv v))).eval x = 0 := by
    rw [Polynomial.eval_map]
    exact minpoly.aeval (Kv v) x
  apply valuation_le_one_of_isIntegral_coeffs A x (P.map (algebraMap (Kv v) (Ωv v)))
    (hP_monic.map _) hP_eval
  intro i
  rw [Polynomial.coeff_map, valA_le_one_iff_Kv v A hA, ← norm_le_one_iff_valued_le_one]
  exact (spectralValue_le_one_iff hP_monic).mp hx i

lemma spectralNorm_mul_eq (x y : Ωv v) :
    spectralNorm (Kv v) (Ωv v) (x * y) =
      spectralNorm (Kv v) (Ωv v) x * spectralNorm (Kv v) (Ωv v) y :=
  (spectralMulAlgNorm (Kv v) (Ωv v)).map_mul' x y

lemma spectralNorm_pow_eq (x : Ωv v) (n : ℕ) :
    spectralNorm (Kv v) (Ωv v) (x ^ n) = spectralNorm (Kv v) (Ωv v) x ^ n :=
  map_pow (spectralMulAlgNorm (Kv v) (Ωv v)) x n

lemma spectralNorm_inv_eq (x : Ωv v) :
    spectralNorm (Kv v) (Ωv v) x⁻¹ = (spectralNorm (Kv v) (Ωv v) x)⁻¹ := by
  by_cases hx : x = 0
  · subst hx; simp [spectralNorm_zero]
  · have hmul : spectralNorm (Kv v) (Ωv v) x * spectralNorm (Kv v) (Ωv v) x⁻¹ = 1 := by
      rw [← spectralNorm_mul_eq v, mul_inv_cancel₀ hx, spectralNorm_one]
    exact eq_inv_of_mul_eq_one_right hmul

include hA in
lemma valA_lt_one_of_spectralNorm_lt_one (x : Ωv v)
    (hx : spectralNorm (Kv v) (Ωv v) x < 1) : A.valuation x < 1 := by
  obtain ⟨π, hvπ, hπ_ne, hπ_pos, _⟩ := exists_uniformizer_Kv v
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hπ_pos hx
  have hN' : spectralNorm (Kv v) (Ωv v) ((algebraMap (Kv v) (Ωv v) π)⁻¹ * x ^ (N + 1)) ≤ 1 := by
    rw [spectralNorm_mul_eq, spectralNorm_inv_eq, spectralNorm_extends, spectralNorm_pow_eq]
    have hpow : spectralNorm (Kv v) (Ωv v) x ^ (N + 1) ≤ spectralNorm (Kv v) (Ωv v) x ^ N := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (spectralNorm_nonneg x) N) (le_of_lt hx)
    have hle : spectralNorm (Kv v) (Ωv v) x ^ (N + 1) ≤ ‖π‖ := le_trans hpow (le_of_lt hN)
    rw [inv_mul_le_iff₀ hπ_pos, mul_one]
    exact hle
  have hval := valA_le_one_of_spectralNorm_le_one v A hA _ hN'
  rw [map_mul, map_inv₀, map_pow] at hval
  have hπA_lt : A.valuation (algebraMap (Kv v) (Ωv v) π) < 1 := by
    rw [valA_lt_one_iff_Kv v A hA, hvπ]
    exact WithZero.exp_lt_exp.mpr (by omega)
  have hπA_pos : (0 : _) < A.valuation (algebraMap (Kv v) (Ωv v) π) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr hπ_ne))
  rw [inv_mul_le_iff₀ hπA_pos, mul_one] at hval
  have hpow_lt : A.valuation x ^ (N + 1) < 1 := lt_of_le_of_lt hval hπA_lt
  by_contra hge
  push Not at hge
  have : (1 : _) ≤ A.valuation x ^ (N + 1) := one_le_pow₀ hge
  exact not_lt_of_ge this hpow_lt

include hA in
lemma valA_le_one_iff_spectralNorm_le_one (x : Ωv v) :
    A.valuation x ≤ 1 ↔ spectralNorm (Kv v) (Ωv v) x ≤ 1 := by
  constructor
  · intro hAx
    by_contra hgt
    push Not at hgt
    have hx_ne : x ≠ 0 := by
      intro h0; subst h0; rw [spectralNorm_zero] at hgt; linarith
    have hinv_lt : spectralNorm (Kv v) (Ωv v) x⁻¹ < 1 := by
      rw [spectralNorm_inv_eq]
      exact inv_lt_one_of_one_lt₀ hgt
    have hAinv_lt := valA_lt_one_of_spectralNorm_lt_one v A hA x⁻¹ hinv_lt
    rw [map_inv₀] at hAinv_lt
    have hx_pos : (0 : _) < A.valuation x :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx_ne)
    rw [inv_lt_one₀ hx_pos] at hAinv_lt
    exact not_lt_of_ge hAx hAinv_lt
  · exact valA_le_one_of_spectralNorm_le_one v A hA x

include hA in
lemma valA_lt_one_iff_spectralNorm_lt_one (x : Ωv v) :
    A.valuation x < 1 ↔ spectralNorm (Kv v) (Ωv v) x < 1 := by
  by_cases hx : x = 0
  · subst hx; simp [spectralNorm_zero]
  · have h := valA_le_one_iff_spectralNorm_le_one v A hA x⁻¹
    have h1 : A.valuation x⁻¹ ≤ 1 ↔ 1 ≤ A.valuation x := by
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))]
    have h2 : spectralNorm (Kv v) (Ωv v) x⁻¹ ≤ 1 ↔ 1 ≤ spectralNorm (Kv v) (Ωv v) x := by
      rw [spectralNorm_inv_eq,
          inv_le_one₀ (spectralNorm_zero_lt hx (Algebra.IsAlgebraic.isAlgebraic x))]
    rw [← not_le, ← not_le, ← h1, ← h2, h]

include hA in
lemma valA_eq_one_iff_spectralNorm_eq_one (x : Ωv v) :
    A.valuation x = 1 ↔ spectralNorm (Kv v) (Ωv v) x = 1 := by
  rw [le_antisymm_iff, le_antisymm_iff,
      ← not_lt (a := A.valuation x) (b := 1),
      ← not_lt (a := spectralNorm (Kv v) (Ωv v) x) (b := 1),
      valA_le_one_iff_spectralNorm_le_one v A hA,
      valA_lt_one_iff_spectralNorm_lt_one v A hA]

include hA in
lemma valA_eq_iff_spectralNorm_eq (x y : Ωv v) :
    A.valuation x = A.valuation y ↔
      spectralNorm (Kv v) (Ωv v) x = spectralNorm (Kv v) (Ωv v) y := by
  by_cases hy : y = 0
  · subst hy
    simp only [map_zero, spectralNorm_zero, Valuation.zero_iff]
    constructor
    · intro h; subst h; exact spectralNorm_zero
    · intro h; exact eq_zero_of_map_spectralNorm_eq_zero h (Algebra.IsAlgebraic.isAlgebraic x)
  · have hAy : A.valuation y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
    have hsy : spectralNorm (Kv v) (Ωv v) y ≠ 0 :=
      (spectralNorm_zero_lt hy (Algebra.IsAlgebraic.isAlgebraic y)).ne'
    have h1 : A.valuation x = A.valuation y ↔ A.valuation (x / y) = 1 := by
      rw [map_div₀, div_eq_one_iff_eq hAy]
    have h2 : spectralNorm (Kv v) (Ωv v) x = spectralNorm (Kv v) (Ωv v) y ↔
        spectralNorm (Kv v) (Ωv v) (x / y) = 1 := by
      rw [div_eq_mul_inv, spectralNorm_mul_eq, spectralNorm_inv_eq, ← div_eq_mul_inv,
          div_eq_one_iff_eq hsy]
    rw [h1, h2, valA_eq_one_iff_spectralNorm_eq_one v A hA]

include hA in
lemma valA_map_gal (τ : Gal(Ωv v / Kv v)) (x : Ωv v) :
    A.valuation (τ x) = A.valuation x := by
  rw [valA_eq_iff_spectralNorm_eq v A hA]
  exact (spectralNorm_eq_of_equiv τ x).symm

include hA in
lemma exists_uniformizer_finite_ext
    (F : IntermediateField (Kv v) (Ωv v)) [FiniteDimensional (Kv v) F] :
    ∃ πF : F, πF ≠ 0 ∧ A.valuation (πF : Ωv v) < 1 ∧
      ∀ x : F, x ≠ 0 → ∃ k : ℤ, A.valuation (x : Ωv v) = A.valuation (πF : Ωv v) ^ k := by
  obtain ⟨π, hvπ, hπ_ne, hπ_pos, hπ_lt⟩ := exists_uniformizer_Kv v
  set d : ℕ := Module.finrank (Kv v) F
  have hd_pos : 0 < d := Module.finrank_pos
  have hex_int : ∀ x : F, x ≠ 0 →
      ∃ m : ℤ, spectralNorm (Kv v) (Ωv v) (x : Ωv v) ^ d = ‖π‖ ^ m := by
    intro x hx
    set P := minpoly (Kv v) x
    have hdeg_pos : 0 < P.natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)
    have hdeg_dvd : P.natDegree ∣ d := minpoly.degree_dvd (Algebra.IsIntegral.isIntegral x)
    obtain ⟨q_div, hq_div⟩ := hdeg_dvd
    have hc0_ne : P.coeff 0 ≠ 0 :=
      minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral x) hx
    have hspF : spectralNorm (Kv v) (Ωv v) (x : Ωv v) = spectralNorm (Kv v) F x :=
      (spectralNorm.eq_of_tower (K := Kv v) (E := F) (L := Ωv v) x).symm
    have hsp_eq := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := Kv v) (L := F) x
    have hpow_deg : spectralNorm (Kv v) F x ^ P.natDegree = ‖P.coeff 0‖ := by
      rw [hsp_eq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hdeg_pos.ne'), Real.rpow_one]
    have hvc0_ne : Valued.v (P.coeff 0) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0_ne
    obtain ⟨m0', hm0'⟩ := WithZero.ne_zero_iff_exists.mp hvc0_ne
    let m0 : ℤ := Multiplicative.toAdd m0'
    have hm0 : Valued.v (P.coeff 0) = Valued.v (π ^ (-m0)) := by
      have hm0'1 : Valued.v (P.coeff 0) = WithZero.exp m0 := by
        change Valued.v (P.coeff 0) =
          ((Multiplicative.ofAdd (Multiplicative.toAdd m0') : Multiplicative ℤ) : ℤᵐ⁰)
        rw [ofAdd_toAdd]
        exact hm0'.symm
      rw [hm0'1, map_zpow₀, hvπ, ← WithZero.exp_zsmul]
      simp
    have hnorm_c0 : ‖P.coeff 0‖ = ‖π‖ ^ (-m0) := by
      have hle1 : ‖P.coeff 0‖ ≤ ‖π ^ (-m0)‖ := Valued.toNormedField.norm_le_iff.mpr (le_of_eq hm0)
      have hle2 : ‖π ^ (-m0)‖ ≤ ‖P.coeff 0‖ := Valued.toNormedField.norm_le_iff.mpr (le_of_eq hm0.symm)
      rw [le_antisymm hle1 hle2, norm_zpow]
    refine ⟨(-m0) * (q_div : ℤ), ?_⟩
    rw [hspF, hq_div, pow_mul, hpow_deg, hnorm_c0, ← zpow_natCast, ← zpow_mul]
  let S : AddSubgroup ℤ := {
    carrier := { m : ℤ | ∃ x : F, x ≠ 0 ∧ spectralNorm (Kv v) (Ωv v) (x : Ωv v) ^ d = ‖π‖ ^ m }
    zero_mem' := ⟨1, one_ne_zero, by simp [spectralNorm_one]⟩
    add_mem' := by
      rintro m₁ m₂ ⟨x₁, hx₁, h1⟩ ⟨x₂, hx₂, h2⟩
      refine ⟨x₁ * x₂, mul_ne_zero hx₁ hx₂, ?_⟩
      rw [IntermediateField.coe_mul, spectralNorm_mul_eq, mul_pow, h1, h2, zpow_add₀ hπ_pos.ne']
    neg_mem' := by
      rintro m ⟨x, hx, h1⟩
      refine ⟨x⁻¹, inv_ne_zero hx, ?_⟩
      rw [IntermediateField.coe_inv, spectralNorm_inv_eq, inv_pow, h1, zpow_neg]
  }
  have hd_mem : (d : ℤ) ∈ S := by
    refine ⟨algebraMap (Kv v) F π, (map_ne_zero _).mpr hπ_ne, ?_⟩
    change spectralNorm (Kv v) (Ωv v) (algebraMap (Kv v) (Ωv v) π) ^ d = ‖π‖ ^ (d : ℤ)
    rw [spectralNorm_extends, zpow_natCast]
  have hex_pos : ∃ n : ℕ, 0 < n ∧ (n : ℤ) ∈ S := ⟨d, hd_pos, hd_mem⟩
  classical
  let g : ℕ := Nat.find hex_pos
  have hg_spec := Nat.find_spec hex_pos
  have hg_pos : 0 < g := hg_spec.1
  have hg_mem : (g : ℤ) ∈ S := hg_spec.2
  have hg_dvd : ∀ m ∈ S, (g : ℤ) ∣ m := by
    intro m hm
    have hrem : m % (g : ℤ) ∈ S := by
      have hdiv_mem : (g : ℤ) * (m / (g : ℤ)) ∈ S := by
        have hzs := S.zsmul_mem hg_mem (m / (g : ℤ))
        rwa [zsmul_eq_mul, mul_comm] at hzs
      have heq : m % (g : ℤ) = m - (g : ℤ) * (m / (g : ℤ)) := by
        linarith [Int.mul_ediv_add_emod m (g : ℤ)]
      rw [heq]
      exact S.sub_mem hm hdiv_mem
    have hrem_nn : 0 ≤ m % (g : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hg_pos.ne')
    have hrem_lt : m % (g : ℤ) < (g : ℤ) := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hg_pos)
    have hrem_zero : m % (g : ℤ) = 0 := by
      by_contra hne
      have hpos : 0 < (m % (g : ℤ)).toNat := by omega
      have hlt_g : (m % (g : ℤ)).toNat < g := by omega
      have hmem_nat : ((m % (g : ℤ)).toNat : ℤ) ∈ S := by
        rwa [Int.toNat_of_nonneg hrem_nn]
      exact Nat.find_min hex_pos hlt_g ⟨hpos, hmem_nat⟩
    exact Int.dvd_of_emod_eq_zero hrem_zero
  obtain ⟨πF, hπF_ne, hπF_pow⟩ := hg_mem
  refine ⟨πF, hπF_ne, ?_, ?_⟩
  · rw [valA_lt_one_iff_spectralNorm_lt_one v A hA]
    have hpow_lt : spectralNorm (Kv v) (Ωv v) (πF : Ωv v) ^ d < 1 := by
      rw [hπF_pow, zpow_natCast]
      exact pow_lt_one₀ hπ_pos.le hπ_lt hg_pos.ne'
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (one_le_pow₀ hge) hpow_lt
  · intro x hx
    obtain ⟨m, hm⟩ := hex_int x hx
    obtain ⟨k, hk⟩ := hg_dvd m ⟨x, hx, hm⟩
    refine ⟨k, ?_⟩
    have heq_pow : A.valuation ((x : Ωv v) ^ d) = A.valuation (((πF : Ωv v) ^ k) ^ d) := by
      rw [valA_eq_iff_spectralNorm_eq v A hA, spectralNorm_pow_eq, spectralNorm_pow_eq,
          hm, hk, zpow_mul, ← hπF_pow]
      by_cases hk_nonneg : 0 ≤ k
      · lift k to ℕ using hk_nonneg
        rw [zpow_natCast, zpow_natCast, spectralNorm_pow_eq, ← pow_mul, ← pow_mul, mul_comm]
      · push Not at hk_nonneg
        set k' : ℕ := (-k).toNat
        have hk' : k = -(k' : ℤ) := by omega
        rw [hk', zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, spectralNorm_inv_eq,
            spectralNorm_pow_eq, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
    rw [map_pow, map_pow, map_zpow₀] at heq_pow
    rcases lt_trichotomy (A.valuation (x : Ωv v)) (A.valuation (πF : Ωv v) ^ k) with hlt | heq | hgt
    · exfalso
      exact ne_of_lt (pow_lt_pow_left₀ hlt zero_le hd_pos.ne') heq_pow
    · exact heq
    · exfalso
      exact ne_of_gt (pow_lt_pow_left₀ hgt zero_le hd_pos.ne') heq_pow

end SpectralEquivalence

section GoodReductionAndFormalGroup

variable {K : Type*} [Field K] (A : ValuationSubring K) (W : WeierstrassCurve.Affine K)

lemma val_nat_le_one (n : ℕ) : A.valuation (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    exact le_trans (A.valuation.map_add _ _) (max_le ih (by rw [map_one]))

lemma val_add_eq_left {x y : K} (h : A.valuation y < A.valuation x) :
    A.valuation (x + y) = A.valuation x :=
  (Valuation.map_add_of_distinct_val A.valuation (ne_of_gt h)).trans (max_eq_left (le_of_lt h))

lemma val_sub_eq_left {x y : K} (h : A.valuation y < A.valuation x) :
    A.valuation (x - y) = A.valuation x := by
  rw [sub_eq_add_neg]
  exact val_add_eq_left A (by rwa [Valuation.map_neg])

lemma val_mul_lt_one_of_le_of_lt {a b : A.ValueGroup} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 :=
  calc a * b ≤ 1 * b := by gcongr
    _ = b := one_mul _
    _ < 1 := hb

lemma val_mul_lt_one_of_lt_of_le {a b : A.ValueGroup} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  calc a * b ≤ a * 1 := by gcongr
    _ = a := mul_one _
    _ < 1 := ha

lemma val_pow_le_pow_of_le_one {a : A.ValueGroup} (ha : a ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    a ^ n ≤ a ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add]
  calc a ^ m * a ^ k ≤ a ^ m * 1 := by gcongr; exact pow_le_one' ha k
    _ = a ^ m := mul_one _

lemma val_isUnit_iff_eq_one (z : A) : IsUnit z ↔ A.valuation (z : K) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : A.valuation (u.val : K) ≤ 1 := (ValuationSubring.valuation_le_one_iff A _).mpr u.val.2
    have h2 : A.valuation ((u⁻¹ : Aˣ).val : K) ≤ 1 :=
      (ValuationSubring.valuation_le_one_iff A _).mpr (u⁻¹ : Aˣ).val.2
    have hmul : A.valuation (u.val : K) * A.valuation ((u⁻¹ : Aˣ).val : K) = 1 := by
      rw [← map_mul]
      have : (u.val : K) * ((u⁻¹ : Aˣ).val : K) = 1 := by
        exact_mod_cast congrArg Subtype.val u.mul_inv
      rw [this, map_one]
    apply le_antisymm h1
    by_contra hlt
    push Not at hlt
    have : A.valuation (u.val : K) * A.valuation ((u⁻¹ : Aˣ).val : K) < 1 :=
      val_mul_lt_one_of_lt_of_le A hlt h2
    rw [hmul] at this
    exact lt_irrefl 1 this
  · intro hv
    have hz_ne : (z : K) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hv; exact zero_ne_one hv
    have hinv_mem : (z : K)⁻¹ ∈ A := by
      rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hv, inv_one]
    refine isUnit_iff_exists_inv.mpr ⟨⟨(z : K)⁻¹, hinv_mem⟩, ?_⟩
    apply Subtype.ext
    exact mul_inv_cancel₀ hz_ne

lemma val_lt_one_iff_mem_maxIdeal (z : A) :
    A.valuation (z : K) < 1 ↔ z ∈ IsLocalRing.maximalIdeal A := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, val_isUnit_iff_eq_one A z]
  have hle : A.valuation (z : K) ≤ 1 := (ValuationSubring.valuation_le_one_iff A _).mpr z.2
  exact ⟨ne_of_lt, fun hne ↦ lt_of_le_of_ne hle hne⟩

lemma val_le_one_y_of_x {x y : K}
    (ha₁ : A.valuation W.a₁ ≤ 1) (ha₂ : A.valuation W.a₂ ≤ 1)
    (ha₃ : A.valuation W.a₃ ≤ 1) (ha₄ : A.valuation W.a₄ ≤ 1)
    (ha₆ : A.valuation W.a₆ ≤ 1)
    (heq : W.Equation x y) (hx : A.valuation x ≤ 1) : A.valuation y ≤ 1 := by
  by_contra hy
  push Not at hy
  have hy0 : 0 < A.valuation y := lt_trans (zero_lt_one' _) hy
  have hy2 : A.valuation y < A.valuation y ^ 2 := by
    rw [sq]
    calc A.valuation y = 1 * A.valuation y := (one_mul _).symm
      _ < A.valuation y * A.valuation y := mul_lt_mul_of_pos_right hy hy0
  have hsmall : A.valuation (W.a₁ * x * y + W.a₃ * y) < A.valuation (y ^ 2) := by
    rw [map_pow]
    refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul, map_mul]
      calc A.valuation W.a₁ * A.valuation x * A.valuation y
          ≤ 1 * 1 * A.valuation y := by gcongr
        _ = A.valuation y := by rw [one_mul, one_mul]
        _ < A.valuation y ^ 2 := hy2
    · rw [map_mul]
      calc A.valuation W.a₃ * A.valuation y ≤ 1 * A.valuation y := by gcongr
        _ = A.valuation y := one_mul _
        _ < A.valuation y ^ 2 := hy2
  have hlhs : A.valuation (y ^ 2 + W.a₁ * x * y + W.a₃ * y) = A.valuation y ^ 2 := by
    rw [add_assoc, val_add_eq_left A hsmall, map_pow]
  have hrhs : A.valuation (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) ≤ 1 := by
    refine le_trans (A.valuation.map_add _ _) (max_le ?_ ha₆)
    refine le_trans (A.valuation.map_add _ _) (max_le ?_ ?_)
    · refine le_trans (A.valuation.map_add _ _) (max_le ?_ ?_)
      · rw [map_pow]; exact pow_le_one' hx 3
      · rw [map_mul, map_pow]; exact mul_le_one' ha₂ (pow_le_one' hx 2)
    · rw [map_mul]; exact mul_le_one' ha₄ hx
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  rw [heq] at hlhs
  rw [hlhs] at hrhs
  exact not_lt_of_ge hrhs (lt_trans hy hy2)

lemma goodRed_deriv_eq_one {x y : K}
    (ha₁ : A.valuation W.a₁ ≤ 1) (ha₂ : A.valuation W.a₂ ≤ 1)
    (ha₃ : A.valuation W.a₃ ≤ 1) (ha₄ : A.valuation W.a₄ ≤ 1)
    (ha₆ : A.valuation W.a₆ ≤ 1) (hΔ : A.valuation W.Δ = 1)
    (heq : W.Equation x y) (hx : A.valuation x ≤ 1) (hy : A.valuation y ≤ 1) :
    A.valuation (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) = 1 ∨
      A.valuation (2 * y + W.a₁ * x + W.a₃) = 1 := by
  let a₁A : A := ⟨W.a₁, (ValuationSubring.valuation_le_one_iff A _).mp ha₁⟩
  let a₂A : A := ⟨W.a₂, (ValuationSubring.valuation_le_one_iff A _).mp ha₂⟩
  let a₃A : A := ⟨W.a₃, (ValuationSubring.valuation_le_one_iff A _).mp ha₃⟩
  let a₄A : A := ⟨W.a₄, (ValuationSubring.valuation_le_one_iff A _).mp ha₄⟩
  let a₆A : A := ⟨W.a₆, (ValuationSubring.valuation_le_one_iff A _).mp ha₆⟩
  let xA : A := ⟨x, (ValuationSubring.valuation_le_one_iff A _).mp hx⟩
  let yA : A := ⟨y, (ValuationSubring.valuation_le_one_iff A _).mp hy⟩
  let WA : WeierstrassCurve.Affine A := ⟨a₁A, a₂A, a₃A, a₄A, a₆A⟩
  let res : A →+* IsLocalRing.ResidueField A := IsLocalRing.residue A
  let Wbar : WeierstrassCurve.Affine (IsLocalRing.ResidueField A) := WA.map res
  have hΔ_val : (WA.Δ : K) = W.Δ := by
    simp only [WA, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, a₁A, a₂A, a₃A, a₄A, a₆A]
    push_cast
    rfl
  have hΔbar : Wbar.Δ ≠ 0 := by
    have hmapΔ : Wbar.Δ = res WA.Δ := WeierstrassCurve.map_Δ WA res
    rw [hmapΔ]
    intro h0
    have hmem : WA.Δ ∈ IsLocalRing.maximalIdeal A :=
      (IsLocalRing.residue_eq_zero_iff WA.Δ).mp h0
    have hlt : A.valuation (WA.Δ : K) < 1 := (val_lt_one_iff_mem_maxIdeal A WA.Δ).mpr hmem
    rw [hΔ_val, hΔ] at hlt
    exact lt_irrefl 1 hlt
  have heqA : WA.Equation xA yA := by
    rw [WeierstrassCurve.Affine.equation_iff] at heq ⊢
    apply Subtype.ext
    simpa [WA, a₁A, a₂A, a₃A, a₄A, a₆A, xA, yA] using heq
  have heqbar : Wbar.Equation (res xA) (res yA) := by
    rw [WeierstrassCurve.Affine.equation_iff] at heqA ⊢
    have := congrArg res heqA
    simpa [Wbar, WeierstrassCurve.map] using this
  have hns : Wbar.Nonsingular (res xA) (res yA) :=
    (Wbar.equation_iff_nonsingular_of_Δ_ne_zero hΔbar).mp heqbar
  rw [WeierstrassCurve.Affine.nonsingular_iff] at hns
  have hnot_lt_of_res_ne : ∀ z : A, res z ≠ 0 → A.valuation (z : K) = 1 := by
    intro z hz
    have hle : A.valuation (z : K) ≤ 1 := (ValuationSubring.valuation_le_one_iff A _).mpr z.2
    have hnotlt : ¬ A.valuation (z : K) < 1 := by
      intro hlt
      apply hz
      rw [IsLocalRing.residue_eq_zero_iff]
      exact (val_lt_one_iff_mem_maxIdeal A z).mp hlt
    exact le_antisymm hle (not_lt.mp hnotlt)
  rcases hns.2 with hdX | hdY
  · left
    let z : A := 3 * xA ^ 2 + 2 * a₂A * xA + a₄A - a₁A * yA
    have hz_val : (z : K) = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
      simp only [z, a₁A, a₂A, a₄A, xA, yA]
      push_cast
      rfl
    have hz_ne : res z ≠ 0 := by
      intro h0
      apply hdX
      have h0' : 3 * res xA ^ 2 + 2 * res a₂A * res xA + res a₄A - res a₁A * res yA = 0 := by
        simpa only [z, map_sub, map_add, map_mul, map_pow, map_ofNat] using h0
      change res a₁A * res yA = 3 * res xA ^ 2 + 2 * res a₂A * res xA + res a₄A
      linear_combination -h0'
    rw [← hz_val]
    exact hnot_lt_of_res_ne z hz_ne
  · right
    let z : A := 2 * yA + a₁A * xA + a₃A
    have hz_val : (z : K) = 2 * y + W.a₁ * x + W.a₃ := by
      simp only [z, a₁A, a₃A, xA, yA]
      push_cast
      rfl
    have hz_ne : res z ≠ 0 := by
      intro h0
      apply hdY
      have h0' : 2 * res yA + res a₁A * res xA + res a₃A = 0 := by
        simpa only [z, map_add, map_mul, map_ofNat] using h0
      change res yA = -res yA - res a₁A * res xA - res a₃A
      linear_combination h0'
    rw [← hz_val]
    exact hnot_lt_of_res_ne z hz_ne

def InE1 (P : W.Point) : Prop :=
  match P with
  | 0 => True
  | WeierstrassCurve.Affine.Point.some x _ _ => 1 < A.valuation x

def zParam (P : W.Point) : K :=
  match P with
  | 0 => 0
  | WeierstrassCurve.Affine.Point.some x y _ => -x / y

lemma e1_val_rels {x y : K}
    (ha₁ : A.valuation W.a₁ ≤ 1) (ha₂ : A.valuation W.a₂ ≤ 1)
    (ha₃ : A.valuation W.a₃ ≤ 1) (ha₄ : A.valuation W.a₄ ≤ 1)
    (ha₆ : A.valuation W.a₆ ≤ 1)
    (heq : W.Equation x y) (hx : 1 < A.valuation x) :
    A.valuation x < A.valuation y ∧
      A.valuation y ^ 2 = A.valuation x ^ 3 ∧
      y ≠ 0 ∧
      0 < A.valuation (-x / y) ∧
      A.valuation (-x / y) < 1 ∧
      A.valuation x = (A.valuation (-x / y))⁻¹ ^ 2 ∧
      A.valuation y = (A.valuation (-x / y))⁻¹ ^ 3 := by
  have hx0 : 0 < A.valuation x := lt_trans (zero_lt_one' _) hx
  have hrhs : A.valuation (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = A.valuation x ^ 3 := by
    have h1 : A.valuation (W.a₂ * x ^ 2) < A.valuation (x ^ 3) := by
      rw [map_mul, map_pow, map_pow]
      calc A.valuation W.a₂ * A.valuation x ^ 2 ≤ 1 * A.valuation x ^ 2 := by gcongr
        _ = A.valuation x ^ 2 := one_mul _
        _ < A.valuation x ^ 3 := pow_lt_pow_right₀ hx (by omega)
    have h2 : A.valuation (W.a₄ * x) < A.valuation (x ^ 3) := by
      rw [map_mul, map_pow]
      calc A.valuation W.a₄ * A.valuation x ≤ 1 * A.valuation x := by gcongr
        _ = A.valuation x ^ 1 := by simp
        _ < A.valuation x ^ 3 := pow_lt_pow_right₀ hx (by omega)
    have h3 : A.valuation W.a₆ < A.valuation (x ^ 3) := by
      rw [map_pow]
      exact lt_of_le_of_lt ha₆ (one_lt_pow₀ hx (by omega))
    have h12 : A.valuation (x ^ 3 + W.a₂ * x ^ 2) = A.valuation (x ^ 3) := val_add_eq_left A h1
    have h123 : A.valuation (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x) = A.valuation (x ^ 3) :=
      (val_add_eq_left A (h12 ▸ h2)).trans h12
    rw [(val_add_eq_left A (h123 ▸ h3)).trans h123, map_pow]
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  have hlhs_eq : A.valuation (y ^ 2 + W.a₁ * x * y + W.a₃ * y) = A.valuation x ^ 3 := by
    rw [heq, hrhs]
  have hxy : A.valuation x < A.valuation y := by
    by_contra hle
    push Not at hle
    have h1 : A.valuation (y ^ 2) < A.valuation x ^ 3 := by
      rw [map_pow]
      calc A.valuation y ^ 2 ≤ A.valuation x ^ 2 := pow_le_pow_left' hle 2
        _ < A.valuation x ^ 3 := pow_lt_pow_right₀ hx (by omega)
    have h2 : A.valuation (W.a₁ * x * y) < A.valuation x ^ 3 := by
      rw [map_mul, map_mul]
      calc A.valuation W.a₁ * A.valuation x * A.valuation y
          ≤ 1 * A.valuation x * A.valuation x := by gcongr
        _ = A.valuation x ^ 2 := by rw [one_mul, sq]
        _ < A.valuation x ^ 3 := pow_lt_pow_right₀ hx (by omega)
    have h3 : A.valuation (W.a₃ * y) < A.valuation x ^ 3 := by
      rw [map_mul]
      calc A.valuation W.a₃ * A.valuation y ≤ 1 * A.valuation x := by gcongr
        _ = A.valuation x ^ 1 := by simp
        _ < A.valuation x ^ 3 := pow_lt_pow_right₀ hx (by omega)
    have hlt := lt_of_le_of_lt (A.valuation.map_add _ _)
      (max_lt (lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt h1 h2)) h3)
    rw [hlhs_eq] at hlt
    exact lt_irrefl _ hlt
  have hy1 : 1 < A.valuation y := lt_trans hx hxy
  have hy0 : 0 < A.valuation y := lt_trans (zero_lt_one' _) hy1
  have hy_ne : y ≠ 0 := by
    intro h0; subst h0; rw [map_zero] at hy0; exact lt_irrefl 0 hy0
  have hlhs_val : A.valuation (y ^ 2 + W.a₁ * x * y + W.a₃ * y) = A.valuation y ^ 2 := by
    have h1 : A.valuation (W.a₁ * x * y) < A.valuation (y ^ 2) := by
      rw [map_mul, map_mul, map_pow, sq]
      calc A.valuation W.a₁ * A.valuation x * A.valuation y
          ≤ 1 * A.valuation x * A.valuation y := by gcongr
        _ = A.valuation x * A.valuation y := by rw [one_mul]
        _ < A.valuation y * A.valuation y := mul_lt_mul_of_pos_right hxy hy0
    have h2 : A.valuation (W.a₃ * y) < A.valuation (y ^ 2) := by
      rw [map_mul, map_pow, sq]
      calc A.valuation W.a₃ * A.valuation y ≤ 1 * A.valuation y := by gcongr
        _ < A.valuation y * A.valuation y := mul_lt_mul_of_pos_right hy1 hy0
    have h12 : A.valuation (y ^ 2 + W.a₁ * x * y) = A.valuation (y ^ 2) := val_add_eq_left A h1
    rw [(val_add_eq_left A (h12 ▸ h2)).trans h12, map_pow]
  have hysq : A.valuation y ^ 2 = A.valuation x ^ 3 := hlhs_val.symm.trans hlhs_eq
  have hz_eq : A.valuation (-x / y) = A.valuation x / A.valuation y := by
    rw [map_div₀, Valuation.map_neg]
  have hz_pos : 0 < A.valuation (-x / y) := by rw [hz_eq]; exact div_pos hx0 hy0
  have hz_lt : A.valuation (-x / y) < 1 := by rw [hz_eq, div_lt_one₀ hy0]; exact hxy
  have hx_z : A.valuation x = (A.valuation (-x / y))⁻¹ ^ 2 := by
    rw [hz_eq, inv_div, div_pow, hysq, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero 2 hx0.ne')]
  have hy_z : A.valuation y = (A.valuation (-x / y))⁻¹ ^ 3 := by
    rw [hz_eq, inv_div, div_pow, ← hysq, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero 2 hy0.ne')]
  exact ⟨hxy, hysq, hy_ne, hz_pos, hz_lt, hx_z, hy_z⟩

lemma e1_zw_eq {x y : K} (heq : W.Equation x y) (hy : y ≠ 0) :
    let z := -x / y
    let w := -1 / y
    w = z ^ 3 + W.a₁ * z * w + W.a₂ * z ^ 2 * w + W.a₃ * w ^ 2 +
      W.a₄ * z * w ^ 2 + W.a₆ * w ^ 3 := by
  intro z w
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  dsimp only [z, w]
  field_simp [hy]
  linear_combination -heq

lemma e1_neg [DecidableEq K] {P : W.Point}
    (ha₁ : A.valuation W.a₁ ≤ 1) (ha₂ : A.valuation W.a₂ ≤ 1)
    (ha₃ : A.valuation W.a₃ ≤ 1) (ha₄ : A.valuation W.a₄ ≤ 1)
    (ha₆ : A.valuation W.a₆ ≤ 1)
    (hP : InE1 A W P) :
    InE1 A W (-P) ∧
      A.valuation (zParam W (-P) + zParam W P) ≤ A.valuation (zParam W P) ^ 2 ∧
      A.valuation (zParam W (-P)) = A.valuation (zParam W P) := by
  cases P with
  | zero =>
    change InE1 A W (-0) ∧ A.valuation (zParam W (-0) + zParam W 0) ≤ A.valuation (zParam W 0) ^ 2 ∧
      A.valuation (zParam W (-0)) = A.valuation (zParam W 0)
    simp [InE1, zParam]
  | some x y h =>
    have hx : 1 < A.valuation x := hP
    obtain ⟨hxy, _, hy_ne, _, _, _, _⟩ := e1_val_rels A W ha₁ ha₂ ha₃ ha₄ ha₆ h.1 hx
    have hneg_in : InE1 A W (-WeierstrassCurve.Affine.Point.some x y h) := hx
    set y' := W.negY x y
    have hy'_eq : y' = -y - W.a₁ * x - W.a₃ := rfl
    have hsmall : A.valuation (W.a₁ * x + W.a₃) < A.valuation y := by
      refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ (lt_of_le_of_lt ha₃ (lt_trans hx hxy)))
      rw [map_mul]
      calc A.valuation W.a₁ * A.valuation x ≤ 1 * A.valuation x := by gcongr
        _ = A.valuation x := one_mul _
        _ < A.valuation y := hxy
    have hy'_val : A.valuation y' = A.valuation y := by
      have : y' = -(y + (W.a₁ * x + W.a₃)) := by rw [hy'_eq]; ring
      rw [this, Valuation.map_neg, val_add_eq_left A hsmall]
    have hy'_ne : y' ≠ 0 := by
      intro h0; rw [h0, map_zero] at hy'_val
      exact (lt_trans (zero_lt_one' _) (lt_trans hx hxy)).ne' hy'_val.symm
    have hsum_eq : zParam W (-WeierstrassCurve.Affine.Point.some x y h) +
        zParam W (WeierstrassCurve.Affine.Point.some x y h) =
        x * (W.a₁ * x + W.a₃) / (y' * y) := by
      change -x / y' + -x / y = _
      have hy_plus : y' + y = -(W.a₁ * x + W.a₃) := by rw [hy'_eq]; ring
      field_simp [hy'_ne, hy_ne]
      linear_combination -x * hy_plus
    have hsum_le : A.valuation (zParam W (-WeierstrassCurve.Affine.Point.some x y h) +
        zParam W (WeierstrassCurve.Affine.Point.some x y h)) ≤
        A.valuation (zParam W (WeierstrassCurve.Affine.Point.some x y h)) ^ 2 := by
      rw [hsum_eq, map_div₀, map_mul, map_mul, hy'_val, ← sq]
      have hnum : A.valuation (W.a₁ * x + W.a₃) ≤ A.valuation x := by
        refine le_trans (A.valuation.map_add _ _) (max_le ?_ (le_trans ha₃ (le_of_lt hx)))
        rw [map_mul]
        calc A.valuation W.a₁ * A.valuation x ≤ 1 * A.valuation x := by gcongr
          _ = A.valuation x := one_mul _
      have hdiv : A.valuation x * A.valuation (W.a₁ * x + W.a₃) / A.valuation y ^ 2 ≤
          A.valuation x ^ 2 / A.valuation y ^ 2 := by
        rw [sq (A.valuation x)]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum zero_le) zero_le
      have hzz : A.valuation x ^ 2 / A.valuation y ^ 2 =
          A.valuation (zParam W (WeierstrassCurve.Affine.Point.some x y h)) ^ 2 := by
        change A.valuation x ^ 2 / A.valuation y ^ 2 = A.valuation (-x / y) ^ 2
        rw [map_div₀, Valuation.map_neg, div_pow]
      exact hdiv.trans_eq hzz
    have hz_neg_eq : A.valuation (zParam W (-WeierstrassCurve.Affine.Point.some x y h)) =
        A.valuation (zParam W (WeierstrassCurve.Affine.Point.some x y h)) := by
      change A.valuation (-x / y') = A.valuation (-x / y)
      rw [map_div₀, map_div₀, hy'_val]
    exact ⟨hneg_in, hsum_le, hz_neg_eq⟩

lemma e1_z_injective {P₁ P₂ : W.Point}
    (ha₁ : A.valuation W.a₁ ≤ 1) (ha₂ : A.valuation W.a₂ ≤ 1)
    (ha₃ : A.valuation W.a₃ ≤ 1) (ha₄ : A.valuation W.a₄ ≤ 1)
    (ha₆ : A.valuation W.a₆ ≤ 1)
    (h₁ : InE1 A W P₁) (h₂ : InE1 A W P₂)
    (hz : zParam W P₁ = zParam W P₂) : P₁ = P₂ := by
  cases P₁ with
  | zero =>
    cases P₂ with
    | zero => rfl
    | some x₂ y₂ hP₂ =>
      obtain ⟨_, _, _, hz_pos, _, _, _⟩ := e1_val_rels A W ha₁ ha₂ ha₃ ha₄ ha₆ hP₂.1 h₂
      change (0 : K) = -x₂ / y₂ at hz
      rw [← hz, map_zero] at hz_pos
      exact absurd hz_pos (lt_irrefl 0)
  | some x₁ y₁ hP₁ =>
    cases P₂ with
    | zero =>
      obtain ⟨_, _, _, hz_pos, _, _, _⟩ := e1_val_rels A W ha₁ ha₂ ha₃ ha₄ ha₆ hP₁.1 h₁
      change -x₁ / y₁ = 0 at hz
      rw [hz, map_zero] at hz_pos
      exact absurd hz_pos (lt_irrefl 0)
    | some x₂ y₂ hP₂ =>
      obtain ⟨hxy₁, _, hy₁_ne, _, hz₁_lt, _, _⟩ := e1_val_rels A W ha₁ ha₂ ha₃ ha₄ ha₆ hP₁.1 h₁
      obtain ⟨hxy₂, _, hy₂_ne, _, _, _, _⟩ := e1_val_rels A W ha₁ ha₂ ha₃ ha₄ ha₆ hP₂.1 h₂
      set z := -x₁ / y₁
      have hz_eq : -x₂ / y₂ = z := hz.symm
      set w₁ := -1 / y₁
      set w₂ := -1 / y₂
      have hw₁_eq := e1_zw_eq W hP₁.1 hy₁_ne
      have hw₂_eq := e1_zw_eq W hP₂.1 hy₂_ne
      change w₁ = z ^ 3 + W.a₁ * z * w₁ + W.a₂ * z ^ 2 * w₁ + W.a₃ * w₁ ^ 2 +
        W.a₄ * z * w₁ ^ 2 + W.a₆ * w₁ ^ 3 at hw₁_eq
      rw [hz_eq] at hw₂_eq
      change w₂ = z ^ 3 + W.a₁ * z * w₂ + W.a₂ * z ^ 2 * w₂ + W.a₃ * w₂ ^ 2 +
        W.a₄ * z * w₂ ^ 2 + W.a₆ * w₂ ^ 3 at hw₂_eq
      have hdiff : (w₁ - w₂) * (1 - W.a₁ * z - W.a₂ * z ^ 2 - W.a₃ * (w₁ + w₂) -
          W.a₄ * z * (w₁ + w₂) - W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) = 0 := by
        linear_combination hw₁_eq - hw₂_eq
      have hw₁_lt : A.valuation w₁ < 1 := by
        change A.valuation (-1 / y₁) < 1
        rw [map_div₀, Valuation.map_neg, map_one, one_div,
            inv_lt_one₀ (lt_trans (zero_lt_one' _) (lt_trans h₁ hxy₁))]
        exact lt_trans h₁ hxy₁
      have hw₂_lt : A.valuation w₂ < 1 := by
        change A.valuation (-1 / y₂) < 1
        rw [map_div₀, Valuation.map_neg, map_one, one_div,
            inv_lt_one₀ (lt_trans (zero_lt_one' _) (lt_trans h₂ hxy₂))]
        exact lt_trans h₂ hxy₂
      have hD_lt : A.valuation (W.a₁ * z + W.a₂ * z ^ 2 + W.a₃ * (w₁ + w₂) +
          W.a₄ * z * (w₁ + w₂) + W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) < 1 := by
        have hw12 : A.valuation (w₁ + w₂) < 1 :=
          lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt hw₁_lt hw₂_lt)
        have hwsq : A.valuation (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2) < 1 := by
          refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
          · refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
            · rw [map_pow]; exact pow_lt_one₀ zero_le hw₁_lt (by omega)
            · rw [map_mul]; exact val_mul_lt_one_of_lt_of_le A hw₁_lt (le_of_lt hw₂_lt)
          · rw [map_pow]; exact pow_lt_one₀ zero_le hw₂_lt (by omega)
        refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
        · refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
          · refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
            · refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
              · rw [map_mul]; exact val_mul_lt_one_of_le_of_lt A ha₁ hz₁_lt
              · rw [map_mul, map_pow]
                exact val_mul_lt_one_of_le_of_lt A ha₂ (pow_lt_one₀ zero_le hz₁_lt (by omega))
            · rw [map_mul]; exact val_mul_lt_one_of_le_of_lt A ha₃ hw12
          · rw [map_mul, map_mul]
            exact val_mul_lt_one_of_le_of_lt A (mul_le_one' ha₄ (le_of_lt hz₁_lt)) hw12
        · rw [map_mul]; exact val_mul_lt_one_of_le_of_lt A ha₆ hwsq
      have hD_ne : 1 - W.a₁ * z - W.a₂ * z ^ 2 - W.a₃ * (w₁ + w₂) -
          W.a₄ * z * (w₁ + w₂) - W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2) ≠ 0 := by
        intro h0
        have heq1 : (1 : K) - (W.a₁ * z + W.a₂ * z ^ 2 + W.a₃ * (w₁ + w₂) +
            W.a₄ * z * (w₁ + w₂) + W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) = 0 := by
          linear_combination h0
        have hv1 := val_sub_eq_left A (x := (1 : K))
          (y := W.a₁ * z + W.a₂ * z ^ 2 + W.a₃ * (w₁ + w₂) +
            W.a₄ * z * (w₁ + w₂) + W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) (by rwa [map_one])
        rw [heq1, map_zero, map_one] at hv1
        exact zero_ne_one hv1
      have hw_eq : w₁ = w₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hD_ne)
      have hy_eq : y₁ = y₂ := by
        have : -1 / y₁ = -1 / y₂ := hw_eq
        field_simp [hy₁_ne, hy₂_ne] at this
        linear_combination this
      have hx_eq : x₁ = x₂ := by
        have : -x₁ / y₁ = -x₂ / y₂ := hz
        rw [hy_eq] at this
        field_simp [hy₂_ne] at this
        linear_combination -this
      subst hx_eq; subst hy_eq; rfl

set_option maxHeartbeats 400000 in
lemma e1_add [DecidableEq K] {P₁ P₂ : W.Point}
    (ha₁ : A.valuation W.a₁ ≤ 1) (ha₂ : A.valuation W.a₂ ≤ 1)
    (ha₃ : A.valuation W.a₃ ≤ 1) (ha₄ : A.valuation W.a₄ ≤ 1)
    (ha₆ : A.valuation W.a₆ ≤ 1)
    (h₁ : InE1 A W P₁) (h₂ : InE1 A W P₂) :
    InE1 A W (P₁ + P₂) ∧
      A.valuation (zParam W (P₁ + P₂) - (zParam W P₁ + zParam W P₂)) ≤
        max (A.valuation (zParam W P₁)) (A.valuation (zParam W P₂)) ^ 2 := by
  cases P₁ with
  | zero =>
    change InE1 A W (0 + P₂) ∧
      A.valuation (zParam W (0 + P₂) - (zParam W 0 + zParam W P₂)) ≤
        max (A.valuation (zParam W 0)) (A.valuation (zParam W P₂)) ^ 2
    rw [zero_add]
    refine ⟨h₂, ?_⟩
    simp [zParam]
  | some x₁ y₁ hP₁ =>
    cases P₂ with
    | zero =>
      change InE1 A W (WeierstrassCurve.Affine.Point.some x₁ y₁ hP₁ + 0) ∧
        A.valuation (zParam W (WeierstrassCurve.Affine.Point.some x₁ y₁ hP₁ + 0) -
          (zParam W (WeierstrassCurve.Affine.Point.some x₁ y₁ hP₁) + zParam W 0)) ≤
          max (A.valuation (zParam W (WeierstrassCurve.Affine.Point.some x₁ y₁ hP₁)))
            (A.valuation (zParam W 0)) ^ 2
      rw [add_zero]
      refine ⟨h₁, ?_⟩
      simp [zParam]
    | some x₂ y₂ hP₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        refine ⟨trivial, ?_⟩
        have hP1_eq : WeierstrassCurve.Affine.Point.some x₁ y₁ hP₁ =
            -WeierstrassCurve.Affine.Point.some x₂ y₂ hP₂ := by
          cases hxy.1; cases hxy.2; rfl
        rw [hP1_eq]
        have hneg := e1_neg A W ha₁ ha₂ ha₃ ha₄ ha₆ h₂
        change A.valuation (0 - (zParam W (-WeierstrassCurve.Affine.Point.some x₂ y₂ hP₂) +
            zParam W (WeierstrassCurve.Affine.Point.some x₂ y₂ hP₂))) ≤ _
        rw [zero_sub, Valuation.map_neg]
        calc A.valuation (zParam W (-WeierstrassCurve.Affine.Point.some x₂ y₂ hP₂) +
              zParam W (WeierstrassCurve.Affine.Point.some x₂ y₂ hP₂))
            ≤ A.valuation (zParam W (WeierstrassCurve.Affine.Point.some x₂ y₂ hP₂)) ^ 2 := hneg.2.1
          _ ≤ max (A.valuation (zParam W (-WeierstrassCurve.Affine.Point.some x₂ y₂ hP₂)))
                (A.valuation (zParam W (WeierstrassCurve.Affine.Point.some x₂ y₂ hP₂))) ^ 2 := by
              gcongr; exact le_max_right _ _
      · rw [WeierstrassCurve.Affine.Point.add_some hxy]
        obtain ⟨_, _, hy₁_ne, hz₁_pos, hz₁_lt, _, hy₁_z⟩ :=
          e1_val_rels A W ha₁ ha₂ ha₃ ha₄ ha₆ hP₁.1 h₁
        obtain ⟨_, _, hy₂_ne, _, hz₂_lt, _, hy₂_z⟩ :=
          e1_val_rels A W ha₁ ha₂ ha₃ ha₄ ha₆ hP₂.1 h₂
        set z₁ := -x₁ / y₁
        set z₂ := -x₂ / y₂
        set w₁ := -1 / y₁
        set w₂ := -1 / y₂
        set α := max (A.valuation z₁) (A.valuation z₂)
        have hα_lt : α < 1 := max_lt hz₁_lt hz₂_lt
        have hα_le1 : α ≤ 1 := le_of_lt hα_lt
        have hz₁_le : A.valuation z₁ ≤ α := le_max_left _ _
        have hz₂_le : A.valuation z₂ ≤ α := le_max_right _ _
        have hw₁_val : A.valuation w₁ = A.valuation z₁ ^ 3 := by
          change A.valuation (-1 / y₁) = A.valuation z₁ ^ 3
          rw [map_div₀, Valuation.map_neg, map_one, one_div, hy₁_z, inv_pow, inv_inv]
        have hw₂_val : A.valuation w₂ = A.valuation z₂ ^ 3 := by
          change A.valuation (-1 / y₂) = A.valuation z₂ ^ 3
          rw [map_div₀, Valuation.map_neg, map_one, one_div, hy₂_z, inv_pow, inv_inv]
        have hw₁_le : A.valuation w₁ ≤ α ^ 3 := hw₁_val ▸ pow_le_pow_left' hz₁_le 3
        have hw₂_le : A.valuation w₂ ≤ α ^ 3 := hw₂_val ▸ pow_le_pow_left' hz₂_le 3
        have hw₁_ne : w₁ ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) hy₁_ne
        have hw₂_ne : w₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) hy₂_ne
        have hx₁_zw : x₁ = z₁ / w₁ := by dsimp only [z₁, w₁]; field_simp [hy₁_ne]
        have hx₂_zw : x₂ = z₂ / w₂ := by dsimp only [z₂, w₂]; field_simp [hy₂_ne]
        have hy₁_zw : y₁ = -1 / w₁ := by dsimp only [w₁]; field_simp [hy₁_ne]
        have hy₂_zw : y₂ = -1 / w₂ := by dsimp only [w₂]; field_simp [hy₂_ne]
        have hw₁_eq := e1_zw_eq W hP₁.1 hy₁_ne
        have hw₂_eq := e1_zw_eq W hP₂.1 hy₂_ne
        change w₁ = z₁ ^ 3 + W.a₁ * z₁ * w₁ + W.a₂ * z₁ ^ 2 * w₁ + W.a₃ * w₁ ^ 2 +
          W.a₄ * z₁ * w₁ ^ 2 + W.a₆ * w₁ ^ 3 at hw₁_eq
        change w₂ = z₂ ^ 3 + W.a₁ * z₂ * w₂ + W.a₂ * z₂ ^ 2 * w₂ + W.a₃ * w₂ ^ 2 +
          W.a₄ * z₂ * w₂ ^ 2 + W.a₆ * w₂ ^ 3 at hw₂_eq
        set ℓ := W.slope x₁ x₂ y₁ y₂
        set ν := y₁ - ℓ * x₁
        have h2le : A.valuation (2 : K) ≤ 1 := by exact_mod_cast val_nat_le_one A 2
        have h3le : A.valuation (3 : K) ≤ 1 := by exact_mod_cast val_nat_le_one A 3
        have hlam_beta : ∃ lam β : K,
            A.valuation lam ≤ α ^ 2 ∧
            A.valuation β ≤ α ^ 3 ∧
            β ≠ 0 ∧
            w₁ = lam * z₁ + β ∧
            w₂ = lam * z₂ + β ∧
            ℓ = lam / β ∧
            ν = -1 / β := by
          by_cases hx12 : x₁ = x₂
          · have hy12 : y₁ = y₂ := by
              have he1 := hP₁.1; have he2 := hP₂.1
              rw [WeierstrassCurve.Affine.equation_iff] at he1 he2
              rw [hx12] at he1
              have hfac : (y₁ - y₂) * (y₁ + y₂ + W.a₁ * x₂ + W.a₃) = 0 := by
                linear_combination he1 - he2
              rcases mul_eq_zero.mp hfac with h0 | h0
              · exact sub_eq_zero.mp h0
              · exfalso; apply hxy; refine ⟨hx12, ?_⟩
                change y₁ = -y₂ - W.a₁ * x₂ - W.a₃
                linear_combination h0
            have h2y_ne : 2 * y₁ + W.a₁ * x₁ + W.a₃ ≠ 0 := by
              intro h0; apply hxy; refine ⟨hx12, ?_⟩
              rw [← hx12, ← hy12]
              change y₁ = -y₁ - W.a₁ * x₁ - W.a₃
              linear_combination h0
            have hℓ_eq : ℓ = (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) /
                (2 * y₁ + W.a₁ * x₁ + W.a₃) := by
              have hne_neg : y₁ ≠ W.negY x₂ y₂ := fun h ↦ hxy ⟨hx12, h⟩
              simp only [ℓ, WeierstrassCurve.Affine.slope, hx12, ↓reduceIte, hne_neg]
              simp only [WeierstrassCurve.Affine.negY, ← hx12]
              ring
            set N := 3 * z₁ ^ 2 + W.a₁ * w₁ + 2 * W.a₂ * z₁ * w₁ + W.a₄ * w₁ ^ 2
            set D := 1 - W.a₁ * z₁ - W.a₂ * z₁ ^ 2 - 2 * W.a₃ * w₁ - 2 * W.a₄ * z₁ * w₁ -
              3 * W.a₆ * w₁ ^ 2
            have hD_small : A.valuation (W.a₁ * z₁ + W.a₂ * z₁ ^ 2 + 2 * W.a₃ * w₁ +
                2 * W.a₄ * z₁ * w₁ + 3 * W.a₆ * w₁ ^ 2) < 1 := by
              have hw1_lt : A.valuation w₁ < 1 := lt_of_le_of_lt hw₁_le (pow_lt_one₀ zero_le hα_lt (by omega))
              refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
              · refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
                · refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
                  · refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
                    · rw [map_mul]; exact val_mul_lt_one_of_le_of_lt A ha₁ hz₁_lt
                    · rw [map_mul, map_pow]
                      exact val_mul_lt_one_of_le_of_lt A ha₂ (pow_lt_one₀ zero_le hz₁_lt (by omega))
                  · rw [map_mul, map_mul]
                    exact val_mul_lt_one_of_le_of_lt A (mul_le_one' h2le ha₃) hw1_lt
                · rw [map_mul, map_mul, map_mul]
                  exact val_mul_lt_one_of_le_of_lt A
                    (mul_le_one' (mul_le_one' h2le ha₄) (le_of_lt hz₁_lt)) hw1_lt
              · rw [map_mul, map_mul, map_pow]
                exact val_mul_lt_one_of_le_of_lt A
                  (mul_le_one' h3le ha₆) (pow_lt_one₀ zero_le hw1_lt (by omega))
            have hD_val : A.valuation D = 1 := by
              have hD_eq : D = 1 - (W.a₁ * z₁ + W.a₂ * z₁ ^ 2 + 2 * W.a₃ * w₁ +
                  2 * W.a₄ * z₁ * w₁ + 3 * W.a₆ * w₁ ^ 2) := by dsimp only [D]; ring
              rw [hD_eq, val_sub_eq_left A (x := (1 : K)) (by rwa [map_one]), map_one]
            have hD_ne : D ≠ 0 := by intro h0; rw [h0, map_zero] at hD_val; exact zero_ne_one hD_val
            have hN_le : A.valuation N ≤ α ^ 2 := by
              refine le_trans (A.valuation.map_add _ _) (max_le ?_ ?_)
              · refine le_trans (A.valuation.map_add _ _) (max_le ?_ ?_)
                · refine le_trans (A.valuation.map_add _ _) (max_le ?_ ?_)
                  · rw [map_mul, map_pow]
                    calc A.valuation (3 : K) * A.valuation z₁ ^ 2 ≤ 1 * α ^ 2 := by gcongr
                      _ = α ^ 2 := one_mul _
                  · rw [map_mul]
                    calc A.valuation W.a₁ * A.valuation w₁ ≤ 1 * α ^ 3 := by gcongr
                      _ = α ^ 3 := one_mul _
                      _ ≤ α ^ 2 := val_pow_le_pow_of_le_one A hα_le1 (by omega)
                · rw [map_mul, map_mul, map_mul]
                  calc A.valuation (2 : K) * A.valuation W.a₂ * A.valuation z₁ * A.valuation w₁
                      ≤ 1 * 1 * α * α ^ 3 := by gcongr
                    _ = α ^ 4 := by rw [one_mul, one_mul, ← pow_succ']
                    _ ≤ α ^ 2 := val_pow_le_pow_of_le_one A hα_le1 (by omega)
              · rw [map_mul, map_pow]
                calc A.valuation W.a₄ * A.valuation w₁ ^ 2 ≤ 1 * (α ^ 3) ^ 2 := by gcongr
                  _ = α ^ 6 := by rw [one_mul, ← pow_mul]
                  _ ≤ α ^ 2 := val_pow_le_pow_of_le_one A hα_le1 (by omega)
            set lam := N / D
            set β := w₁ - lam * z₁
            have hlam_le : A.valuation lam ≤ α ^ 2 := by rw [map_div₀, hD_val, div_one]; exact hN_le
            have hβ_le : A.valuation β ≤ α ^ 3 := by
              refine le_trans (A.valuation.map_sub _ _) (max_le hw₁_le ?_)
              rw [map_mul]
              calc A.valuation lam * A.valuation z₁ ≤ α ^ 2 * α := by gcongr
                _ = α ^ 3 := (pow_succ α 2).symm
            have hβ_id : β * D = w₁ ^ 2 * (2 * y₁ + W.a₁ * x₁ + W.a₃) := by
              have h1 : β * D = w₁ * D - z₁ * N := by dsimp only [β, lam]; field_simp [hD_ne]
              have h2 : w₁ ^ 2 * (2 * y₁ + W.a₁ * x₁ + W.a₃) =
                  -2 * w₁ + W.a₁ * z₁ * w₁ + W.a₃ * w₁ ^ 2 := by
                rw [hx₁_zw, hy₁_zw]
                have hmul : ∀ a u : K, w₁ ^ 2 * (a * (u / w₁)) = a * u * w₁ := fun a u ↦ by
                  rw [← mul_div_assoc a u w₁, sq, mul_assoc, mul_div_cancel₀ _ hw₁_ne]; ring
                rw [mul_add, mul_add, hmul, hmul]
                ring
              rw [h1, h2]
              dsimp only [D, N]
              linear_combination 3 * hw₁_eq
            have hβ_ne : β ≠ 0 := by
              intro h0
              rw [h0, zero_mul] at hβ_id
              exact mul_ne_zero (pow_ne_zero 2 hw₁_ne) h2y_ne hβ_id.symm
            have hℓ_lam : ℓ = lam / β := by
              rw [hℓ_eq, hx₁_zw, hy₁_zw]
              have hnum_id : 3 * (z₁ / w₁) ^ 2 + 2 * W.a₂ * (z₁ / w₁) + W.a₄ - W.a₁ * (-1 / w₁) =
                  N / w₁ ^ 2 := by dsimp only [N]; field_simp [hw₁_ne]; ring
              rw [hnum_id]
              have hden_id : 2 * (-1 / w₁) + W.a₁ * (z₁ / w₁) + W.a₃ = β * D / w₁ ^ 2 := by
                rw [hβ_id, hx₁_zw, hy₁_zw]; field_simp [hw₁_ne]
              rw [hden_id]
              dsimp only [lam]
              field_simp [hw₁_ne, hD_ne, hβ_ne]
            have hν_eq : ν = -1 / β := by
              dsimp only [ν]
              rw [hℓ_lam, hx₁_zw, hy₁_zw]
              have hw1_b : w₁ = lam * z₁ + β := by dsimp only [β]; ring
              field_simp [hw₁_ne, hβ_ne]
              linear_combination -hw1_b
            have hz12 : z₂ = z₁ := by dsimp only [z₁, z₂]; rw [hx12, hy12]
            have hw12 : w₂ = w₁ := by dsimp only [w₁, w₂]; rw [hy12]
            refine ⟨lam, β, hlam_le, hβ_le, hβ_ne, by dsimp only [β]; ring,
              by rw [hw12, hz12]; dsimp only [β]; ring, hℓ_lam, hν_eq⟩
          · have hz12 : z₁ ≠ z₂ := by
              intro h0
              have hPeq := e1_z_injective A W ha₁ ha₂ ha₃ ha₄ ha₆ h₁ h₂ h0
              exact hx12 (WeierstrassCurve.Affine.Point.some.inj hPeq).1
            have hℓ_eq : ℓ = (y₁ - y₂) / (x₁ - x₂) := by
              simp only [ℓ, WeierstrassCurve.Affine.slope, hx12, ↓reduceIte]
            set N := z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + W.a₁ * w₁ + W.a₂ * (z₂ + z₁) * w₁ + W.a₄ * w₁ ^ 2
            set D := 1 - W.a₁ * z₂ - W.a₂ * z₂ ^ 2 - W.a₃ * (w₁ + w₂) -
              W.a₄ * z₂ * (w₁ + w₂) - W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)
            have hND_eq : (w₂ - w₁) * D = (z₂ - z₁) * N := by
              dsimp only [D, N]; linear_combination hw₂_eq - hw₁_eq
            have hD_small : A.valuation (W.a₁ * z₂ + W.a₂ * z₂ ^ 2 + W.a₃ * (w₁ + w₂) +
                W.a₄ * z₂ * (w₁ + w₂) + W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) < 1 := by
              have hw1_lt : A.valuation w₁ < 1 := lt_of_le_of_lt hw₁_le (pow_lt_one₀ zero_le hα_lt (by omega))
              have hw2_lt : A.valuation w₂ < 1 := lt_of_le_of_lt hw₂_le (pow_lt_one₀ zero_le hα_lt (by omega))
              have hw12 : A.valuation (w₁ + w₂) < 1 :=
                lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt hw1_lt hw2_lt)
              have hwsq : A.valuation (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2) < 1 := by
                refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
                · refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
                  · rw [map_pow]; exact pow_lt_one₀ zero_le hw1_lt (by omega)
                  · rw [map_mul]; exact val_mul_lt_one_of_lt_of_le A hw1_lt (le_of_lt hw2_lt)
                · rw [map_pow]; exact pow_lt_one₀ zero_le hw2_lt (by omega)
              refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
              · refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
                · refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
                  · refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
                    · rw [map_mul]; exact val_mul_lt_one_of_le_of_lt A ha₁ hz₂_lt
                    · rw [map_mul, map_pow]
                      exact val_mul_lt_one_of_le_of_lt A ha₂ (pow_lt_one₀ zero_le hz₂_lt (by omega))
                  · rw [map_mul]; exact val_mul_lt_one_of_le_of_lt A ha₃ hw12
                · rw [map_mul, map_mul]
                  exact val_mul_lt_one_of_le_of_lt A (mul_le_one' ha₄ (le_of_lt hz₂_lt)) hw12
              · rw [map_mul]; exact val_mul_lt_one_of_le_of_lt A ha₆ hwsq
            have hD_val : A.valuation D = 1 := by
              have hD_eq : D = 1 - (W.a₁ * z₂ + W.a₂ * z₂ ^ 2 + W.a₃ * (w₁ + w₂) +
                  W.a₄ * z₂ * (w₁ + w₂) + W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) := by dsimp only [D]; ring
              rw [hD_eq, val_sub_eq_left A (x := (1 : K)) (by rwa [map_one]), map_one]
            have hD_ne : D ≠ 0 := by intro h0; rw [h0, map_zero] at hD_val; exact zero_ne_one hD_val
            have hN_le : A.valuation N ≤ α ^ 2 := by
              have hz12_le : A.valuation (z₂ + z₁) ≤ α :=
                le_trans (A.valuation.map_add _ _) (max_le hz₂_le hz₁_le)
              refine le_trans (A.valuation.map_add _ _) (max_le ?_ ?_)
              · refine le_trans (A.valuation.map_add _ _) (max_le ?_ ?_)
                · refine le_trans (A.valuation.map_add _ _) (max_le ?_ ?_)
                  · refine le_trans (A.valuation.map_add _ _) (max_le ?_ ?_)
                    · refine le_trans (A.valuation.map_add _ _) (max_le ?_ ?_)
                      · rw [map_pow]; exact pow_le_pow_left' hz₂_le 2
                      · rw [map_mul]; calc A.valuation z₂ * A.valuation z₁ ≤ α * α := by gcongr
                          _ = α ^ 2 := (sq α).symm
                    · rw [map_pow]; exact pow_le_pow_left' hz₁_le 2
                  · rw [map_mul]
                    calc A.valuation W.a₁ * A.valuation w₁ ≤ 1 * α ^ 3 := by gcongr
                      _ = α ^ 3 := one_mul _
                      _ ≤ α ^ 2 := val_pow_le_pow_of_le_one A hα_le1 (by omega)
                · rw [map_mul, map_mul]
                  calc A.valuation W.a₂ * A.valuation (z₂ + z₁) * A.valuation w₁
                      ≤ 1 * α * α ^ 3 := by gcongr
                    _ = α ^ 4 := by rw [one_mul, ← pow_succ']
                    _ ≤ α ^ 2 := val_pow_le_pow_of_le_one A hα_le1 (by omega)
              · rw [map_mul, map_pow]
                calc A.valuation W.a₄ * A.valuation w₁ ^ 2 ≤ 1 * (α ^ 3) ^ 2 := by gcongr
                  _ = α ^ 6 := by rw [one_mul, ← pow_mul]
                  _ ≤ α ^ 2 := val_pow_le_pow_of_le_one A hα_le1 (by omega)
            set lam := N / D
            set β := w₁ - lam * z₁
            have hlam_eq : lam = (w₂ - w₁) / (z₂ - z₁) := by
              dsimp only [lam]
              have hz12' : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hz12.symm
              field_simp [hD_ne, hz12']
              linear_combination -hND_eq
            have hlam_le : A.valuation lam ≤ α ^ 2 := by rw [map_div₀, hD_val, div_one]; exact hN_le
            have hβ_le : A.valuation β ≤ α ^ 3 := by
              refine le_trans (A.valuation.map_sub _ _) (max_le hw₁_le ?_)
              rw [map_mul]
              calc A.valuation lam * A.valuation z₁ ≤ α ^ 2 * α := by gcongr
                _ = α ^ 3 := (pow_succ α 2).symm
            have hw2_eq_line : w₂ = lam * z₂ + β := by
              dsimp only [β]
              rw [hlam_eq]
              have hz12' : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hz12.symm
              field_simp [hz12']; ring
            have hx_diff : x₁ - x₂ = β * (z₁ - z₂) / (w₁ * w₂) := by
              rw [hx₁_zw, hx₂_zw, div_sub_div _ _ hw₁_ne hw₂_ne]
              have hw1_b : w₁ = lam * z₁ + β := by dsimp only [β]; ring
              congr 1
              linear_combination z₁ * hw2_eq_line - z₂ * hw1_b
            have hβ_ne : β ≠ 0 := by
              intro h0
              rw [h0, zero_mul, zero_div] at hx_diff
              exact sub_ne_zero.mpr hx12 hx_diff
            have hy_diff : y₁ - y₂ = lam * (z₁ - z₂) / (w₁ * w₂) := by
              rw [hy₁_zw, hy₂_zw, div_sub_div _ _ hw₁_ne hw₂_ne]
              have hw1_b : w₁ = lam * z₁ + β := by dsimp only [β]; ring
              congr 1
              linear_combination hw1_b - hw2_eq_line
            have hℓ_lam : ℓ = lam / β := by
              rw [hℓ_eq, hy_diff, hx_diff]
              have hz12' : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hz12
              field_simp [hw₁_ne, hw₂_ne, hβ_ne, hz12']
            have hν_eq : ν = -1 / β := by
              dsimp only [ν]
              rw [hℓ_lam, hx₁_zw, hy₁_zw]
              have hw1_b : w₁ = lam * z₁ + β := by dsimp only [β]; ring
              field_simp [hw₁_ne, hβ_ne]
              linear_combination -hw1_b
            refine ⟨lam, β, hlam_le, hβ_le, hβ_ne, by dsimp only [β]; ring, hw2_eq_line, hℓ_lam, hν_eq⟩
        obtain ⟨lam, β, hlam_le, hβ_le, hβ_ne, hw1_line, hw2_line, hℓ_lam, hν_eq⟩ := hlam_beta
        set x₃ := W.addX x₁ x₂ ℓ
        have hpoly_x := W.addPolynomial_slope hP₁.1 hP₂.1 hxy
        have hadd_eval : ∀ x : K,
            x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ -
              (ℓ * x + ν) ^ 2 - W.a₁ * x * (ℓ * x + ν) - W.a₃ * (ℓ * x + ν) =
            (x - x₁) * (x - x₂) * (x - x₃) := by
          intro x
          have hev := congrArg (Polynomial.eval x) hpoly_x
          simp only [WeierstrassCurve.Affine.addPolynomial, WeierstrassCurve.Affine.polynomial,
            WeierstrassCurve.Affine.linePolynomial, Polynomial.eval_sub, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
            Polynomial.eval_neg] at hev
          have hline : ℓ * (x - x₁) + y₁ = ℓ * x + ν := by dsimp only [ν]; ring
          linear_combination -hev - (ℓ * (x - x₁) + y₁ + (ℓ * x + ν)) * hline -
            (W.a₁ * x + W.a₃) * hline
        set c₃ : K := 1 + W.a₂ * lam + W.a₄ * lam ^ 2 + W.a₆ * lam ^ 3
        set c₂ : K := W.a₁ * lam + W.a₂ * β + W.a₃ * lam ^ 2 +
          2 * W.a₄ * lam * β + 3 * W.a₆ * lam ^ 2 * β
        let Lz : Polynomial K :=
          Polynomial.X ^ 3 +
          Polynomial.C W.a₁ * Polynomial.X * (Polynomial.C lam * Polynomial.X + Polynomial.C β) +
          Polynomial.C W.a₂ * Polynomial.X ^ 2 * (Polynomial.C lam * Polynomial.X + Polynomial.C β) +
          Polynomial.C W.a₃ * (Polynomial.C lam * Polynomial.X + Polynomial.C β) ^ 2 +
          Polynomial.C W.a₄ * Polynomial.X * (Polynomial.C lam * Polynomial.X + Polynomial.C β) ^ 2 +
          Polynomial.C W.a₆ * (Polynomial.C lam * Polynomial.X + Polynomial.C β) ^ 3 -
          (Polynomial.C lam * Polynomial.X + Polynomial.C β)
        let Rz : Polynomial K :=
          Polynomial.C (β ^ 2 / (w₁ * w₂)) *
            (Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂) *
            (Polynomial.C (1 - x₃ * lam) * Polynomial.X - Polynomial.C (x₃ * β))
        have hLR_eval : ∀ z : K, lam * z + β ≠ 0 → Lz.eval z = Rz.eval z := by
          intro z hne
          set d := lam * z + β
          have h := hadd_eval (z / d)
          have hline : ℓ * (z / d) + ν = -1 / d := by
            rw [hℓ_lam, hν_eq, ← mul_div_assoc, div_mul_eq_mul_div, div_div,
                div_add_div _ _ (mul_ne_zero hβ_ne hne) hβ_ne]
            have hden : β * d * β = d * β ^ 2 := by ring
            rw [show (lam * z) * β + (β * d) * (-1) = (-1) * (β ^ 2) by dsimp only [d]; ring]
            rw [hden, mul_div_mul_right _ _ (pow_ne_zero 2 hβ_ne)]
          rw [hline] at h
          have hx1f : z / d - x₁ = (β / w₁) * (z - z₁) / d := by
            rw [hx₁_zw, div_sub_div _ _ hne hw₁_ne, div_mul_eq_mul_div, div_div, mul_comm w₁ d]
            congr 1
            dsimp only [d]
            linear_combination z * hw1_line
          have hx2f : z / d - x₂ = (β / w₂) * (z - z₂) / d := by
            rw [hx₂_zw, div_sub_div _ _ hne hw₂_ne, div_mul_eq_mul_div, div_div, mul_comm w₂ d]
            congr 1
            dsimp only [d]
            linear_combination z * hw2_line
          have hx3f : z / d - x₃ = ((1 - x₃ * lam) * z - x₃ * β) / d := by
            rw [eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
            dsimp only [d]; ring
          rw [hx1f, hx2f, hx3f] at h
          have hmul := congrArg (· * d ^ 3) h
          have hd1 : ∀ u : K, u / d * d ^ 3 = u * d ^ 2 := fun u ↦ by
            rw [show d ^ 3 = d * d ^ 2 by ring, ← mul_assoc, div_mul_cancel₀ _ hne]
          have hd2 : ∀ u : K, u / d ^ 2 * d ^ 3 = u * d := fun u ↦ by
            rw [show d ^ 3 = d ^ 2 * d by ring, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hne)]
          have hd3 : ∀ u : K, u / d ^ 3 * d ^ 3 = u := fun u ↦
            div_mul_cancel₀ _ (pow_ne_zero 3 hne)
          have hlhs : (Lz.eval z) =
              ((z / d) ^ 3 + W.a₂ * (z / d) ^ 2 + W.a₄ * (z / d) + W.a₆ -
                (-1 / d) ^ 2 - W.a₁ * (z / d) * (-1 / d) - W.a₃ * (-1 / d)) * d ^ 3 := by
            simp only [Lz, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
            simp only [sub_mul, add_mul, div_pow]
            rw [hd3, mul_div_assoc', hd2, mul_div_assoc', hd1, hd2]
            rw [show W.a₁ * (z / d) * (-1 / d) = (W.a₁ * z * (-1)) / d ^ 2 by ring, hd2]
            rw [mul_div_assoc', hd1]
            dsimp only [d]; ring
          have hrhs : (Rz.eval z) =
              ((β / w₁ * (z - z₁) / d) * (β / w₂ * (z - z₂) / d) *
                (((1 - x₃ * lam) * z - x₃ * β) / d)) * d ^ 3 := by
            simp only [Rz, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
              Polynomial.eval_C]
            rw [show (β / w₁ * (z - z₁) / d) * (β / w₂ * (z - z₂) / d) *
                  (((1 - x₃ * lam) * z - x₃ * β) / d) =
                ((β / w₁) * (β / w₂) * (z - z₁) * (z - z₂) * ((1 - x₃ * lam) * z - x₃ * β)) / d ^ 3 by ring]
            have hbw : β ^ 2 / (w₁ * w₂) = (β / w₁) * (β / w₂) := by
              rw [sq, ← div_mul_div_comm β w₁ β w₂]
            rw [hd3, hbw]
          rw [hlhs, hrhs, hmul]
        have hLR_eq : Lz = Rz := by
          by_contra hne_poly
          have hroots_fin : (Lz - Rz).roots.toFinset.card ≤ (Lz - Rz).natDegree :=
            le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _)
          set M := (Lz - Rz).natDegree + 2
          have hinj : Function.Injective (fun k : Fin M ↦ z₁ ^ (k.1 + 1)) := by
            intro a b hab
            have hv := congrArg A.valuation hab
            rw [map_pow, map_pow] at hv
            have heq : a.1 + 1 = b.1 + 1 := by
              rcases lt_trichotomy (a.1 + 1) (b.1 + 1) with hlt | heq | hgt
              · exfalso
                exact ne_of_gt (pow_lt_pow_right_of_lt_one₀ hz₁_pos hz₁_lt hlt) hv
              · exact heq
              · exfalso
                exact ne_of_lt (pow_lt_pow_right_of_lt_one₀ hz₁_pos hz₁_lt hgt) hv
            exact Fin.ext (by omega)
          have hcard_bad : (Finset.univ.filter (fun k : Fin M ↦ lam * z₁ ^ (k.1 + 1) + β = 0)).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro a ha b hb
            rw [Finset.mem_filter] at ha hb
            have hdiff : lam * (z₁ ^ (a.1 + 1) - z₁ ^ (b.1 + 1)) = 0 := by
              linear_combination ha.2 - hb.2
            have hlam_ne : lam ≠ 0 := by
              intro h0; rw [h0, zero_mul, zero_add] at ha; exact hβ_ne ha.2
            exact hinj (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hlam_ne))
          have hcard_good : (Lz - Rz).natDegree + 1 ≤
              (Finset.univ.filter (fun k : Fin M ↦ lam * z₁ ^ (k.1 + 1) + β ≠ 0)).card := by
            have hsum := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin M)))
              (p := fun k : Fin M ↦ lam * z₁ ^ (k.1 + 1) + β = 0)
            rw [Finset.card_univ, Fintype.card_fin] at hsum
            have hsum' : (Finset.univ.filter (fun k : Fin M ↦ lam * z₁ ^ (k.1 + 1) + β = 0)).card +
                (Finset.univ.filter (fun k : Fin M ↦ lam * z₁ ^ (k.1 + 1) + β ≠ 0)).card = M := hsum
            omega
          have hsub : (Finset.univ.filter (fun k : Fin M ↦ lam * z₁ ^ (k.1 + 1) + β ≠ 0)).image
              (fun k : Fin M ↦ z₁ ^ (k.1 + 1)) ⊆ (Lz - Rz).roots.toFinset := by
            intro r hr
            rw [Finset.mem_image] at hr
            obtain ⟨k, hk, rfl⟩ := hr
            rw [Finset.mem_filter] at hk
            rw [Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne_poly),
                Polynomial.IsRoot, Polynomial.eval_sub, hLR_eval _ hk.2, sub_self]
          have hcard_img := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hinj] at hcard_img
          omega
        have hLz_exp : Lz =
            Polynomial.C c₃ * Polynomial.X ^ 3 +
            Polynomial.C c₂ * Polynomial.X ^ 2 +
            Polynomial.C (W.a₁ * β + 2 * W.a₃ * lam * β + W.a₄ * β ^ 2 +
              3 * W.a₆ * lam * β ^ 2 - lam) * Polynomial.X +
            Polynomial.C (W.a₃ * β ^ 2 + W.a₆ * β ^ 3 - β) := by
          dsimp only [Lz, c₃, c₂]
          simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
          ring
        have hRz_exp : Rz =
            Polynomial.C ((β ^ 2 / (w₁ * w₂)) * (1 - x₃ * lam)) * Polynomial.X ^ 3 +
            Polynomial.C (-(β ^ 2 / (w₁ * w₂)) * (x₃ * β + (1 - x₃ * lam) * (z₁ + z₂))) * Polynomial.X ^ 2 +
            Polynomial.C ((β ^ 2 / (w₁ * w₂)) * ((1 - x₃ * lam) * (z₁ * z₂) + x₃ * β * (z₁ + z₂))) * Polynomial.X +
            Polynomial.C (-(β ^ 2 / (w₁ * w₂)) * (x₃ * β * z₁ * z₂)) := by
          dsimp only [Rz]
          simp only [map_add, map_sub, map_neg, map_mul, map_one]
          ring
        have h3 : c₃ = (β ^ 2 / (w₁ * w₂)) * (1 - x₃ * lam) := by
          have hcoeff := congrArg (fun P : Polynomial K ↦ P.coeff 3) hLR_eq
          rw [hLz_exp, hRz_exp] at hcoeff
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C] at hcoeff
          norm_num at hcoeff
          exact hcoeff
        have h2 : c₂ = -(β ^ 2 / (w₁ * w₂)) * (x₃ * β + (1 - x₃ * lam) * (z₁ + z₂)) := by
          have hcoeff := congrArg (fun P : Polynomial K ↦ P.coeff 2) hLR_eq
          rw [hLz_exp, hRz_exp] at hcoeff
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C] at hcoeff
          norm_num at hcoeff
          rw [neg_mul]
          exact hcoeff
        have hc3_val : A.valuation c₃ = 1 := by
          have hsmall : A.valuation (W.a₂ * lam + W.a₄ * lam ^ 2 + W.a₆ * lam ^ 3) < 1 := by
            have hlam_lt : A.valuation lam < 1 := lt_of_le_of_lt hlam_le (pow_lt_one₀ zero_le hα_lt (by omega))
            refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
            · refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
              · rw [map_mul]; exact val_mul_lt_one_of_le_of_lt A ha₂ hlam_lt
              · rw [map_mul, map_pow]
                exact val_mul_lt_one_of_le_of_lt A ha₄ (pow_lt_one₀ zero_le hlam_lt (by omega))
            · rw [map_mul, map_pow]
              exact val_mul_lt_one_of_le_of_lt A ha₆ (pow_lt_one₀ zero_le hlam_lt (by omega))
          have hc3_eq' : c₃ = 1 + (W.a₂ * lam + W.a₄ * lam ^ 2 + W.a₆ * lam ^ 3) := by dsimp only [c₃]; ring
          rw [hc3_eq', val_add_eq_left A (x := (1 : K)) (by rwa [map_one]), map_one]
        have hc3_ne : c₃ ≠ 0 := by intro h0; rw [h0, map_zero] at hc3_val; exact zero_ne_one hc3_val
        have hc2_le : A.valuation c₂ ≤ α ^ 2 := by
          refine le_trans (A.valuation.map_add _ _) (max_le ?_ ?_)
          · refine le_trans (A.valuation.map_add _ _) (max_le ?_ ?_)
            · refine le_trans (A.valuation.map_add _ _) (max_le ?_ ?_)
              · refine le_trans (A.valuation.map_add _ _) (max_le ?_ ?_)
                · rw [map_mul]; calc A.valuation W.a₁ * A.valuation lam ≤ 1 * α ^ 2 := by gcongr
                    _ = α ^ 2 := one_mul _
                · rw [map_mul]; calc A.valuation W.a₂ * A.valuation β ≤ 1 * α ^ 3 := by gcongr
                    _ = α ^ 3 := one_mul _
                    _ ≤ α ^ 2 := val_pow_le_pow_of_le_one A hα_le1 (by omega)
              · rw [map_mul, map_pow]; calc A.valuation W.a₃ * A.valuation lam ^ 2 ≤ 1 * (α ^ 2) ^ 2 := by gcongr
                  _ = α ^ 4 := by rw [one_mul, ← pow_mul]
                  _ ≤ α ^ 2 := val_pow_le_pow_of_le_one A hα_le1 (by omega)
            · rw [map_mul, map_mul, map_mul]
              calc A.valuation (2 : K) * A.valuation W.a₄ * A.valuation lam * A.valuation β
                  ≤ 1 * 1 * α ^ 2 * α ^ 3 := by gcongr
                _ = α ^ 5 := by rw [one_mul, one_mul, ← pow_add]
                _ ≤ α ^ 2 := val_pow_le_pow_of_le_one A hα_le1 (by omega)
          · rw [map_mul, map_mul, map_mul, map_pow]
            calc A.valuation (3 : K) * A.valuation W.a₆ * A.valuation lam ^ 2 * A.valuation β
                ≤ 1 * 1 * (α ^ 2) ^ 2 * α ^ 3 := by gcongr
              _ = α ^ 7 := by rw [one_mul, one_mul, ← pow_mul, ← pow_add]
              _ ≤ α ^ 2 := val_pow_le_pow_of_le_one A hα_le1 (by omega)
        have h1xl_ne : 1 - x₃ * lam ≠ 0 := by
          intro h0; rw [h0, mul_zero] at h3; exact hc3_ne h3
        set y'_3 := ℓ * x₃ + ν
        have hy'_3_eq : y'_3 = -(1 - x₃ * lam) / β := by
          dsimp only [y'_3]; rw [hℓ_lam, hν_eq]; field_simp [hβ_ne]; ring
        have hy'_3_ne : y'_3 ≠ 0 := by
          rw [hy'_3_eq]; exact div_ne_zero (neg_ne_zero.mpr h1xl_ne) hβ_ne
        set z'_3 := -x₃ / y'_3
        have hz'_3_eq : z'_3 = x₃ * β / (1 - x₃ * lam) := by
          dsimp only [z'_3]; rw [hy'_3_eq]; field_simp [hβ_ne, h1xl_ne]
        have hz'_3_sum : z'_3 + (z₁ + z₂) = -(c₂ / c₃) := by
          rw [hz'_3_eq, h2, h3]
          have hcoef_ne : β ^ 2 / (w₁ * w₂) ≠ 0 :=
            div_ne_zero (pow_ne_zero 2 hβ_ne) (mul_ne_zero hw₁_ne hw₂_ne)
          field_simp [hcoef_ne, h1xl_ne]
        have hz'_3_le : A.valuation z'_3 ≤ α := by
          have : z'_3 = -(c₂ / c₃) - (z₁ + z₂) := by linear_combination hz'_3_sum
          rw [this]
          refine le_trans (A.valuation.map_sub _ _)
            (max_le ?_ (le_trans (A.valuation.map_add _ _) (max_le hz₁_le hz₂_le)))
          rw [Valuation.map_neg, map_div₀, hc3_val, div_one]
          exact le_trans hc2_le (by simpa using val_pow_le_pow_of_le_one A hα_le1 (m := 1) (n := 2) (by omega))
        have hz'_3_lt : A.valuation z'_3 < 1 := lt_of_le_of_lt hz'_3_le hα_lt
        have hx₃_ne : x₃ ≠ 0 := by
          intro hx0
          have hL0 := congrArg (Polynomial.eval 0) hLR_eq
          have hR0 : Rz.eval 0 = 0 := by
            simp only [Rz, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
              Polynomial.eval_X, hx0, zero_mul, sub_zero, mul_zero]
          rw [hR0] at hL0
          simp only [Lz, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, zero_pow (by omega : 3 ≠ 0),
            mul_zero, zero_mul, zero_add, add_zero] at hL0
          have hβ_eq : β = W.a₃ * β ^ 2 + W.a₆ * β ^ 3 := by linear_combination -hL0
          have hβ_lt : A.valuation β < 1 := lt_of_le_of_lt hβ_le (pow_lt_one₀ zero_le hα_lt (by omega))
          have hβ_pos : 0 < A.valuation β := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hβ_ne)
          have hlt : A.valuation (W.a₃ * β ^ 2 + W.a₆ * β ^ 3) < A.valuation β := by
            refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
            · rw [map_mul, map_pow, sq]
              calc A.valuation W.a₃ * (A.valuation β * A.valuation β)
                  ≤ 1 * (A.valuation β * A.valuation β) := by gcongr
                _ = A.valuation β * A.valuation β := one_mul _
                _ < 1 * A.valuation β := mul_lt_mul_of_pos_right hβ_lt hβ_pos
                _ = A.valuation β := one_mul _
            · rw [map_mul, map_pow, pow_succ']
              calc A.valuation W.a₆ * (A.valuation β * A.valuation β ^ 2)
                  ≤ 1 * (A.valuation β * A.valuation β ^ 2) := by gcongr
                _ = A.valuation β * A.valuation β ^ 2 := one_mul _
                _ < A.valuation β * 1 := mul_lt_mul_of_pos_left (pow_lt_one₀ zero_le hβ_lt (by omega)) hβ_pos
                _ = A.valuation β := mul_one _
          rw [← hβ_eq] at hlt
          exact lt_irrefl _ hlt
        set w'_3 := -1 / y'_3
        have hw'_3_eq : w'_3 = lam * z'_3 + β := by
          dsimp only [w'_3]; rw [hy'_3_eq, hz'_3_eq]; field_simp [hβ_ne, h1xl_ne]; ring
        have hP'3_eq : W.Equation x₃ y'_3 := by
          have hns3 := WeierstrassCurve.Affine.nonsingular_add hP₁ hP₂ hxy
          have hneg3 := (W.equation_neg x₃ (W.addY x₁ x₂ y₁ ℓ)).mpr hns3.1
          have hy3_neg : W.negY x₃ (W.addY x₁ x₂ y₁ ℓ) = y'_3 := by
            simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
              WeierstrassCurve.Affine.negY, y'_3, ν]
            ring
          rwa [hy3_neg] at hneg3
        have hw'_3_zw := e1_zw_eq W hP'3_eq hy'_3_ne
        change w'_3 = z'_3 ^ 3 + W.a₁ * z'_3 * w'_3 + W.a₂ * z'_3 ^ 2 * w'_3 +
          W.a₃ * w'_3 ^ 2 + W.a₄ * z'_3 * w'_3 ^ 2 + W.a₆ * w'_3 ^ 3 at hw'_3_zw
        have hw'_3_lt : A.valuation w'_3 < 1 := by
          rw [hw'_3_eq]
          refine lt_of_le_of_lt (A.valuation.map_add _ _)
            (max_lt ?_ (lt_of_le_of_lt hβ_le (pow_lt_one₀ zero_le hα_lt (by omega))))
          rw [map_mul]
          exact val_mul_lt_one_of_lt_of_le A
            (lt_of_le_of_lt hlam_le (pow_lt_one₀ zero_le hα_lt (by omega))) (le_of_lt hz'_3_lt)
        have hw'_3_val : A.valuation w'_3 = A.valuation z'_3 ^ 3 := by
          have hfac : w'_3 * (1 - W.a₁ * z'_3 - W.a₂ * z'_3 ^ 2 - W.a₃ * w'_3 -
              W.a₄ * z'_3 * w'_3 - W.a₆ * w'_3 ^ 2) = z'_3 ^ 3 := by
            linear_combination hw'_3_zw
          have hsmall : A.valuation (W.a₁ * z'_3 + W.a₂ * z'_3 ^ 2 + W.a₃ * w'_3 +
              W.a₄ * z'_3 * w'_3 + W.a₆ * w'_3 ^ 2) < 1 := by
            refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
            · refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
              · refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
                · refine lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt ?_ ?_)
                  · rw [map_mul]; exact val_mul_lt_one_of_le_of_lt A ha₁ hz'_3_lt
                  · rw [map_mul, map_pow]
                    exact val_mul_lt_one_of_le_of_lt A ha₂ (pow_lt_one₀ zero_le hz'_3_lt (by omega))
                · rw [map_mul]; exact val_mul_lt_one_of_le_of_lt A ha₃ hw'_3_lt
              · rw [map_mul, map_mul]
                exact val_mul_lt_one_of_le_of_lt A (mul_le_one' ha₄ (le_of_lt hz'_3_lt)) hw'_3_lt
            · rw [map_mul, map_pow]
              exact val_mul_lt_one_of_le_of_lt A ha₆ (pow_lt_one₀ zero_le hw'_3_lt (by omega))
          have hunit : A.valuation (1 - W.a₁ * z'_3 - W.a₂ * z'_3 ^ 2 - W.a₃ * w'_3 -
              W.a₄ * z'_3 * w'_3 - W.a₆ * w'_3 ^ 2) = 1 := by
            have heq : 1 - W.a₁ * z'_3 - W.a₂ * z'_3 ^ 2 - W.a₃ * w'_3 -
                W.a₄ * z'_3 * w'_3 - W.a₆ * w'_3 ^ 2 =
                1 - (W.a₁ * z'_3 + W.a₂ * z'_3 ^ 2 + W.a₃ * w'_3 +
                W.a₄ * z'_3 * w'_3 + W.a₆ * w'_3 ^ 2) := by ring
            rw [heq, val_sub_eq_left A (x := (1 : K)) (by rwa [map_one]), map_one]
          have hv := congrArg A.valuation hfac
          rw [map_mul, hunit, mul_one, map_pow] at hv
          exact hv
        have hz'_3_ne : z'_3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx₃_ne) hy'_3_ne
        have hz'_3_pos : 0 < A.valuation z'_3 := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hz'_3_ne)
        have hx₃_gt : 1 < A.valuation x₃ := by
          have hx3_zw : x₃ = z'_3 / w'_3 := by dsimp only [z'_3, w'_3]; field_simp [hy'_3_ne]
          rw [hx3_zw, map_div₀, hw'_3_val, pow_succ', div_mul_eq_div_div, div_self hz'_3_pos.ne',
              one_div, one_lt_inv₀ (pow_pos hz'_3_pos 2)]
          exact pow_lt_one₀ zero_le hz'_3_lt (by omega)
        refine ⟨hx₃_gt, ?_⟩
        set P₃ : W.Point := WeierstrassCurve.Affine.Point.some x₃ (W.addY x₁ x₂ y₁ ℓ)
          (WeierstrassCurve.Affine.nonsingular_add hP₁ hP₂ hxy)
        have hnegP3 : zParam W (-P₃) = z'_3 := by
          change -x₃ / W.negY x₃ (W.addY x₁ x₂ y₁ ℓ) = -x₃ / y'_3
          congr 1
          simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
            WeierstrassCurve.Affine.negY, y'_3, ν]
          ring
        have hneg3 := e1_neg A W ha₁ ha₂ ha₃ ha₄ ha₆ (P := P₃) hx₃_gt
        have h1 : A.valuation (zParam W P₃ + z'_3) ≤ α ^ 2 := by
          rw [← hnegP3, add_comm]
          exact le_trans hneg3.2.1 (by rw [← hneg3.2.2, hnegP3]; exact pow_le_pow_left' hz'_3_le 2)
        have h2 : A.valuation (z'_3 + (z₁ + z₂)) ≤ α ^ 2 := by
          rw [hz'_3_sum, Valuation.map_neg, map_div₀, hc3_val, div_one]
          exact hc2_le
        have hsplit : zParam W P₃ - (z₁ + z₂) = (zParam W P₃ + z'_3) - (z'_3 + (z₁ + z₂)) := by ring
        change A.valuation (zParam W P₃ - (z₁ + z₂)) ≤ α ^ 2
        rw [hsplit]
        exact le_trans (A.valuation.map_sub _ _) (max_le h1 h2)

lemma e1_nsmul_approx [DecidableEq K] {T : W.Point}
    (ha₁ : A.valuation W.a₁ ≤ 1) (ha₂ : A.valuation W.a₂ ≤ 1)
    (ha₃ : A.valuation W.a₃ ≤ 1) (ha₄ : A.valuation W.a₄ ≤ 1)
    (ha₆ : A.valuation W.a₆ ≤ 1)
    (hT : InE1 A W T) (hT_ne : T ≠ 0) :
    ∀ k : ℕ, 1 ≤ k →
      InE1 A W (k • T) ∧
      A.valuation (zParam W (k • T)) ≤ A.valuation (zParam W T) ∧
      A.valuation (zParam W (k • T) - (k : K) * zParam W T) < A.valuation (zParam W T) := by
  have hzT_pos : 0 < A.valuation (zParam W T) := by
    cases T with
    | zero => exact absurd rfl hT_ne
    | some x y h => exact (e1_val_rels A W ha₁ ha₂ ha₃ ha₄ ha₆ h.1 hT).2.2.2.1
  have hzT_lt : A.valuation (zParam W T) < 1 := by
    cases T with
    | zero => exact absurd rfl hT_ne
    | some x y h => exact (e1_val_rels A W ha₁ ha₂ ha₃ ha₄ ha₆ h.1 hT).2.2.2.2.1
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      rw [Nat.zero_add, one_nsmul]
      simp only [Nat.cast_one, one_mul, sub_self, map_zero]
      exact ⟨hT, le_rfl, hzT_pos⟩
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      obtain ⟨hm_in, hm_le, hm_approx⟩ := ih hm1
      have hsucc : (m + 1) • T = m • T + T := succ_nsmul T m
      rw [hsucc]
      obtain ⟨hadd_in, hadd_approx⟩ := e1_add A W ha₁ ha₂ ha₃ ha₄ ha₆ hm_in hT
      have hmax_le : max (A.valuation (zParam W (m • T))) (A.valuation (zParam W T)) ≤
          A.valuation (zParam W T) := max_le hm_le le_rfl
      have hsq_lt : A.valuation (zParam W T) ^ 2 < A.valuation (zParam W T) := by
        rw [sq]
        calc A.valuation (zParam W T) * A.valuation (zParam W T)
            < A.valuation (zParam W T) * 1 := mul_lt_mul_of_pos_left hzT_lt hzT_pos
          _ = A.valuation (zParam W T) := mul_one _
      have hadd_lt : A.valuation (zParam W (m • T + T) - (zParam W (m • T) + zParam W T)) <
          A.valuation (zParam W T) :=
        lt_of_le_of_lt (le_trans hadd_approx (pow_le_pow_left' hmax_le 2)) hsq_lt
      have happrox : A.valuation (zParam W (m • T + T) - ((m + 1 : ℕ) : K) * zParam W T) <
          A.valuation (zParam W T) := by
        have hsplit : zParam W (m • T + T) - ((m + 1 : ℕ) : K) * zParam W T =
            (zParam W (m • T + T) - (zParam W (m • T) + zParam W T)) +
            (zParam W (m • T) - (m : K) * zParam W T) := by
          push_cast; ring
        rw [hsplit]
        exact lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt hadd_lt hm_approx)
      have hle : A.valuation (zParam W (m • T + T)) ≤ A.valuation (zParam W T) := by
        have hsplit : zParam W (m • T + T) =
            (zParam W (m • T + T) - (zParam W (m • T) + zParam W T)) +
            (zParam W (m • T) + zParam W T) := by ring
        rw [hsplit]
        exact le_trans (A.valuation.map_add _ _)
          (max_le (le_of_lt hadd_lt) (le_trans (A.valuation.map_add _ _) (max_le hm_le le_rfl)))
      exact ⟨hadd_in, hle, happrox⟩

lemma e1_no_p_torsion [DecidableEq K] {p : ℕ} (hp : p.Prime)
    (ha₁ : A.valuation W.a₁ ≤ 1) (ha₂ : A.valuation W.a₂ ≤ 1)
    (ha₃ : A.valuation W.a₃ ≤ 1) (ha₄ : A.valuation W.a₄ ≤ 1)
    (ha₆ : A.valuation W.a₆ ≤ 1) (hvp : A.valuation (p : K) = 1)
    {T : W.Point} (hT : InE1 A W T) (hpT : p • T = 0) : T = 0 := by
  by_contra hT_ne
  obtain ⟨_, _, happrox⟩ := e1_nsmul_approx A W ha₁ ha₂ ha₃ ha₄ ha₆ hT hT_ne p hp.one_le
  rw [hpT] at happrox
  change A.valuation (0 - (p : K) * zParam W T) < A.valuation (zParam W T) at happrox
  rw [zero_sub, Valuation.map_neg, map_mul, hvp, one_mul] at happrox
  exact lt_irrefl _ happrox

lemma sub_mem_e1_of_inertia [DecidableEq K] {x₁ y₁ x₂ y₂ : K}
    (ha₁ : A.valuation W.a₁ ≤ 1) (ha₂ : A.valuation W.a₂ ≤ 1)
    (ha₃ : A.valuation W.a₃ ≤ 1) (ha₄ : A.valuation W.a₄ ≤ 1)
    (ha₆ : A.valuation W.a₆ ≤ 1) (hΔ : A.valuation W.Δ = 1)
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hx₂ : A.valuation x₂ ≤ 1)
    (hdx : A.valuation (x₁ - x₂) < 1) (hdy : A.valuation (y₁ - y₂) < 1) :
    InE1 A W (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ -
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) := by
  have hy₂ : A.valuation y₂ ≤ 1 := val_le_one_y_of_x A W ha₁ ha₂ ha₃ ha₄ ha₆ h₂.1 hx₂
  have hx₁ : A.valuation x₁ ≤ 1 := by
    have : x₁ = (x₁ - x₂) + x₂ := by ring
    rw [this]; exact le_trans (A.valuation.map_add _ _) (max_le (le_of_lt hdx) hx₂)
  change InE1 A W (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
    WeierstrassCurve.Affine.Point.some x₂ (W.negY x₂ y₂) ((W.nonsingular_neg x₂ y₂).mpr h₂))
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ (W.negY x₂ y₂)
  · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]; trivial
  · rw [WeierstrassCurve.Affine.Point.add_some hxy]
    change 1 < A.valuation (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (W.negY x₂ y₂)))
    set ℓ := W.slope x₁ x₂ y₁ (W.negY x₂ y₂)
    suffices hℓ : 1 < A.valuation ℓ by
      have hℓ0 : 0 < A.valuation ℓ := lt_trans (zero_lt_one' _) hℓ
      have hℓ2 : A.valuation ℓ < A.valuation (ℓ ^ 2) := by
        rw [map_pow, sq]
        calc A.valuation ℓ = 1 * A.valuation ℓ := (one_mul _).symm
          _ < A.valuation ℓ * A.valuation ℓ := mul_lt_mul_of_pos_right hℓ hℓ0
      have h1lt : 1 < A.valuation (ℓ ^ 2) := lt_trans hℓ hℓ2
      have hrest : A.valuation (W.a₁ * ℓ - W.a₂ - x₁ - x₂) < A.valuation (ℓ ^ 2) := by
        have ha1ℓ : A.valuation (W.a₁ * ℓ) < A.valuation (ℓ ^ 2) := by
          rw [map_mul]
          calc A.valuation W.a₁ * A.valuation ℓ ≤ 1 * A.valuation ℓ := by gcongr
            _ = A.valuation ℓ := one_mul _
            _ < A.valuation (ℓ ^ 2) := hℓ2
        refine lt_of_le_of_lt (A.valuation.map_sub _ _) (max_lt ?_ (lt_of_le_of_lt hx₂ h1lt))
        refine lt_of_le_of_lt (A.valuation.map_sub _ _) (max_lt ?_ (lt_of_le_of_lt hx₁ h1lt))
        exact lt_of_le_of_lt (A.valuation.map_sub _ _) (max_lt ha1ℓ (lt_of_le_of_lt ha₂ h1lt))
      have haddX : W.addX x₁ x₂ ℓ = ℓ ^ 2 + (W.a₁ * ℓ - W.a₂ - x₁ - x₂) := by
        simp only [WeierstrassCurve.Affine.addX]; ring
      rw [haddX, val_add_eq_left A hrest]
      exact h1lt
    have hderiv := goodRed_deriv_eq_one A W ha₁ ha₂ ha₃ ha₄ ha₆ hΔ h₂.1 hx₂ hy₂
    have h2le : A.valuation (2 : K) ≤ 1 := by exact_mod_cast val_nat_le_one A 2
    by_cases hx12 : x₁ = x₂
    · have hy12_ne : y₁ ≠ y₂ := by
        intro hy12; apply hxy; refine ⟨hx12, ?_⟩
        rw [WeierstrassCurve.Affine.negY_negY]; exact hy12
      have hy1_neg : y₁ = W.negY x₂ y₂ := by
        have he1 := h₁.1; have he2 := h₂.1
        rw [WeierstrassCurve.Affine.equation_iff] at he1 he2
        rw [hx12] at he1
        have hfac : (y₁ - y₂) * (y₁ + y₂ + W.a₁ * x₂ + W.a₃) = 0 := by linear_combination he1 - he2
        have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hy12_ne)
        change y₁ = -y₂ - W.a₁ * x₂ - W.a₃
        linear_combination h0
      have hℓ_eq : ℓ = (3 * x₂ ^ 2 + 2 * W.a₂ * x₂ + W.a₄ - W.a₁ * y₁) / (y₁ - y₂) := by
        have hne : y₁ ≠ W.negY x₂ (W.negY x₂ y₂) := fun h ↦ hxy ⟨hx12, h⟩
        simp only [ℓ, WeierstrassCurve.Affine.slope, hx12, ↓reduceIte, hne]
        have hden : y₁ - W.negY x₂ y₁ = y₁ - y₂ := by
          have : y₁ = -y₂ - W.a₁ * x₂ - W.a₃ := hy1_neg
          simp only [WeierstrassCurve.Affine.negY]
          linear_combination this
        rw [hden]
      have hFY_lt : A.valuation (2 * y₂ + W.a₁ * x₂ + W.a₃) < 1 := by
        have heq : 2 * y₂ + W.a₁ * x₂ + W.a₃ = -(y₁ - y₂) := by
          have : y₁ = -y₂ - W.a₁ * x₂ - W.a₃ := hy1_neg
          linear_combination this
        rw [heq, Valuation.map_neg]
        exact hdy
      have hFX_eq : A.valuation (3 * x₂ ^ 2 + 2 * W.a₂ * x₂ + W.a₄ - W.a₁ * y₂) = 1 :=
        hderiv.resolve_right (ne_of_lt hFY_lt)
      have hnum_eq : A.valuation (3 * x₂ ^ 2 + 2 * W.a₂ * x₂ + W.a₄ - W.a₁ * y₁) = 1 := by
        have hsplit : 3 * x₂ ^ 2 + 2 * W.a₂ * x₂ + W.a₄ - W.a₁ * y₁ =
            (3 * x₂ ^ 2 + 2 * W.a₂ * x₂ + W.a₄ - W.a₁ * y₂) - W.a₁ * (y₁ - y₂) := by ring
        rw [hsplit, val_sub_eq_left A]
        · exact hFX_eq
        · rw [hFX_eq, map_mul]
          exact val_mul_lt_one_of_le_of_lt A ha₁ hdy
      rw [hℓ_eq, map_div₀, hnum_eq, one_div,
          one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hy12_ne)))]
      exact hdy
    · have hℓ_eq : ℓ = (y₁ - W.negY x₂ y₂) / (x₁ - x₂) := by
        simp only [ℓ, WeierstrassCurve.Affine.slope, hx12, ↓reduceIte]
      rcases hderiv with hFX_eq | hFY_eq
      · by_cases hFY_lt : A.valuation (2 * y₂ + W.a₁ * x₂ + W.a₃) < 1
        · have he1 := h₁.1; have he2 := h₂.1
          rw [WeierstrassCurve.Affine.equation_iff] at he1 he2
          set U := x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂
          have hsub_eq : (y₁ - y₂) * (y₁ + y₂ + W.a₁ * x₁ + W.a₃) = (x₁ - x₂) * U := by
            dsimp only [U]; linear_combination he1 - he2
          have hU_eq : A.valuation U = 1 := by
            have hsplit : U = (3 * x₂ ^ 2 + 2 * W.a₂ * x₂ + W.a₄ - W.a₁ * y₂) +
                (x₁ - x₂) * (x₁ + 2 * x₂ + W.a₂) := by dsimp only [U]; ring
            have hterm_le : A.valuation (x₁ + 2 * x₂ + W.a₂) ≤ 1 := by
              refine le_trans (A.valuation.map_add _ _) (max_le ?_ ha₂)
              refine le_trans (A.valuation.map_add _ _) (max_le hx₁ ?_)
              rw [map_mul]; exact mul_le_one' h2le hx₂
            rw [hsplit, val_add_eq_left A]
            · exact hFX_eq
            · rw [hFX_eq, map_mul]
              exact val_mul_lt_one_of_lt_of_le A hdx hterm_le
          have hU_ne : U ≠ 0 := by intro h0; rw [h0, map_zero] at hU_eq; exact zero_ne_one hU_eq
          have hy12_ne : y₁ - y₂ ≠ 0 := by
            intro h0
            rw [h0, zero_mul] at hsub_eq
            exact mul_ne_zero (sub_ne_zero.mpr hx12) hU_ne hsub_eq.symm
          have hcancel : (y₁ - y₂) * (y₁ - W.negY x₂ y₂) =
              (x₁ - x₂) * (U - W.a₁ * (y₁ - y₂)) := by
            have hN : y₁ - W.negY x₂ y₂ = (y₁ + y₂ + W.a₁ * x₁ + W.a₃) - W.a₁ * (x₁ - x₂) := by
              simp only [WeierstrassCurve.Affine.negY]; ring
            rw [hN]
            linear_combination hsub_eq
          have hℓ_alt : ℓ = (U - W.a₁ * (y₁ - y₂)) / (y₁ - y₂) := by
            rw [hℓ_eq]
            field_simp [sub_ne_zero.mpr hx12, hy12_ne]
            linear_combination hcancel
          have hnum_eq : A.valuation (U - W.a₁ * (y₁ - y₂)) = 1 := by
            rw [val_sub_eq_left A]
            · exact hU_eq
            · rw [hU_eq, map_mul]
              exact val_mul_lt_one_of_le_of_lt A ha₁ hdy
          rw [hℓ_alt, map_div₀, hnum_eq, one_div,
              one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy12_ne))]
          exact hdy
        · have hFY_le : A.valuation (2 * y₂ + W.a₁ * x₂ + W.a₃) ≤ 1 := by
            refine le_trans (A.valuation.map_add _ _) (max_le ?_ ha₃)
            refine le_trans (A.valuation.map_add _ _) (max_le ?_ ?_)
            · rw [map_mul]; exact mul_le_one' h2le hy₂
            · rw [map_mul]; exact mul_le_one' ha₁ hx₂
          have hFY_eq : A.valuation (2 * y₂ + W.a₁ * x₂ + W.a₃) = 1 :=
            le_antisymm hFY_le (not_lt.mp hFY_lt)
          have hnum_eq : A.valuation (y₁ - W.negY x₂ y₂) = 1 := by
            have hsplit : y₁ - W.negY x₂ y₂ = (2 * y₂ + W.a₁ * x₂ + W.a₃) + (y₁ - y₂) := by
              simp only [WeierstrassCurve.Affine.negY]; ring
            rw [hsplit, val_add_eq_left A (by rwa [hFY_eq]), hFY_eq]
          rw [hℓ_eq, map_div₀, hnum_eq, one_div,
              one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hx12)))]
          exact hdx
      · have hnum_eq : A.valuation (y₁ - W.negY x₂ y₂) = 1 := by
          have hsplit : y₁ - W.negY x₂ y₂ = (2 * y₂ + W.a₁ * x₂ + W.a₃) + (y₁ - y₂) := by
            simp only [WeierstrassCurve.Affine.negY]; ring
          rw [hsplit, val_add_eq_left A (by rwa [hFY_eq]), hFY_eq]
        rw [hℓ_eq, map_div₀, hnum_eq, one_div,
            one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hx12)))]
        exact hdx

end GoodReductionAndFormalGroup

section ResidueAndRamification

variable (v : HeightOneSpectrum (𝓞 ℚ))
variable (A : ValuationSubring (Ωv v))

lemma charZero_Kv : CharZero (Kv v) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (Kv v)).injective

lemma normal_algClosure (K : Type*) [Field K] : Normal K (AlgebraicClosure K) where
  splits' _ := IsAlgClosed.splits _

lemma isGalois_Kv_algClosure : IsGalois (Kv v) (Ωv v) := by
  have : CharZero (Kv v) := charZero_Kv v
  have : Normal (Kv v) (Ωv v) := normal_algClosure (Kv v)
  have : Algebra.IsSeparable (Kv v) (Ωv v) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact IsGalois.mk

lemma normal_intermediate_algClosure (F : IntermediateField (Kv v) (Ωv v)) : Normal F (Ωv v) := by
  have : Normal (Kv v) (Ωv v) := normal_algClosure (Kv v)
  exact Normal.tower_top_of_normal (Kv v) F (Ωv v)

lemma isGalois_intermediate_algClosure (F : IntermediateField (Kv v) (Ωv v)) : IsGalois F (Ωv v) := by
  have : CharZero (Kv v) := charZero_Kv v
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap (Kv v) F).injective
  have : Algebra.IsAlgebraic F (Ωv v) := Algebra.IsAlgebraic.tower_top (K := Kv v) F
  have : Normal F (Ωv v) := normal_intermediate_algClosure v F
  have : Algebra.IsSeparable F (Ωv v) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact IsGalois.mk

lemma finiteDimensional_restrictScalars
    (F : IntermediateField (Kv v) (Ωv v)) [FiniteDimensional (Kv v) F]
    (M : IntermediateField F (Ωv v)) [FiniteDimensional F M] :
    FiniteDimensional (Kv v) (M.restrictScalars (Kv v)) := by
  let _ : Algebra (Kv v) M := ((algebraMap F M).comp (algebraMap (Kv v) F)).toAlgebra
  have : IsScalarTower (Kv v) F M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional (Kv v) M := Module.Finite.trans F M
  let e : M ≃ₗ[Kv v] M.restrictScalars (Kv v) :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e.finiteDimensional

def resField (E : Subfield (Ωv v)) : Subfield (IsLocalRing.ResidueField A) where
  carrier := { r | ∃ x : A, (x : Ωv v) ∈ E ∧ IsLocalRing.residue A x = r }
  mul_mem' := by
    rintro _ _ ⟨x, hxE, rfl⟩ ⟨y, hyE, rfl⟩
    exact ⟨x * y, E.mul_mem hxE hyE, map_mul _ x y⟩
  one_mem' := ⟨1, E.one_mem, map_one _⟩
  add_mem' := by
    rintro _ _ ⟨x, hxE, rfl⟩ ⟨y, hyE, rfl⟩
    exact ⟨x + y, E.add_mem hxE hyE, map_add _ x y⟩
  zero_mem' := ⟨0, E.zero_mem, map_zero _⟩
  neg_mem' := by
    rintro _ ⟨x, hxE, rfl⟩
    exact ⟨-x, E.neg_mem hxE, map_neg _ x⟩
  inv_mem' := by
    rintro _ ⟨x, hxE, rfl⟩
    by_cases hr : IsLocalRing.residue A x = 0
    · rw [hr, inv_zero]
      exact ⟨0, E.zero_mem, map_zero _⟩
    · have hx_ne : (x : Ωv v) ≠ 0 := by
        intro h0
        apply hr
        rw [show x = 0 from Subtype.ext h0, map_zero]
      have hxv : A.valuation (x : Ωv v) = 1 := by
        have hle : A.valuation (x : Ωv v) ≤ 1 := (ValuationSubring.valuation_le_one_iff A _).mpr x.2
        have hnotlt : ¬ A.valuation (x : Ωv v) < 1 := by
          intro hlt
          exact hr ((IsLocalRing.residue_eq_zero_iff x).mpr ((val_lt_one_iff_mem_maxIdeal A x).mp hlt))
        exact le_antisymm hle (not_lt.mp hnotlt)
      have hinv_mem : (x : Ωv v)⁻¹ ∈ A := by
        rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hxv, inv_one]
      refine ⟨⟨(x : Ωv v)⁻¹, hinv_mem⟩, E.inv_mem hxE, ?_⟩
      have hmul : (⟨(x : Ωv v)⁻¹, hinv_mem⟩ : A) * x = 1 := Subtype.ext (inv_mul_cancel₀ hx_ne)
      have hres := congrArg (IsLocalRing.residue A) hmul
      rw [map_mul, map_one] at hres
      exact eq_inv_of_mul_eq_one_left hres

lemma resField_mono {E₁ E₂ : Subfield (Ωv v)} (h : E₁ ≤ E₂) :
    resField v A E₁ ≤ resField v A E₂ := by
  rintro r ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

lemma FM_le (F : IntermediateField (Kv v) (Ωv v)) (M : IntermediateField F (Ωv v)) :
    F.toSubfield ≤ M.toSubfield := fun x hx ↦ M.algebraMap_mem ⟨x, hx⟩

noncomputable abbrev resFieldAlg {E₁ E₂ : Subfield (Ωv v)} (h : E₁ ≤ E₂) :
    Algebra (resField v A E₁) (resField v A E₂) :=
  (Subfield.inclusion (resField_mono v A h)).toAlgebra

abbrev ResEquiv {E₁ E₂ : Subfield (Ωv v)} (h : E₁ ≤ E₂) :=
  @AlgEquiv (resField v A E₁) (resField v A E₂) (resField v A E₂)
    _ _ _ (resFieldAlg v A h) (resFieldAlg v A h)

lemma val_eq_one_of_res_ne_zero {x : A} (hx : IsLocalRing.residue A x ≠ 0) :
    A.valuation (x : Ωv v) = 1 := by
  have hle : A.valuation (x : Ωv v) ≤ 1 := (ValuationSubring.valuation_le_one_iff A _).mpr x.2
  have hnotlt : ¬ A.valuation (x : Ωv v) < 1 := fun hlt ↦
    hx ((IsLocalRing.residue_eq_zero_iff x).mpr ((val_lt_one_iff_mem_maxIdeal A x).mp hlt))
  exact le_antisymm hle (not_lt.mp hnotlt)

lemma res_eq_iff_val_sub_lt_one (x y : A) :
    IsLocalRing.residue A x = IsLocalRing.residue A y ↔
      A.valuation ((x : Ωv v) - (y : Ωv v)) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ← val_lt_one_iff_mem_maxIdeal]
  rfl

lemma valued_algebraMap_rat (q : ℚ) :
    Valued.v (algebraMap ℚ (Kv v) q) = v.valuation ℚ q :=
  v.valuedAdicCompletion_eq_valuation' q

lemma finite_resField_bot
    (hA : (A.comap (algebraMap (Kv v) (Ωv v))).toSubring =
      (algebraMap (v.adicCompletionIntegers ℚ) (Kv v)).range) :
    Finite (resField v A (⊥ : IntermediateField (Kv v) (Ωv v)).toSubfield) := by
  have : Finite (𝓞 ℚ ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (𝓞 ℚ ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hmemA : ∀ a : 𝓞 ℚ,
      algebraMap (Kv v) (Ωv v) (algebraMap ℚ (Kv v) (a : ℚ)) ∈ A := by
    intro a
    rw [← ValuationSubring.valuation_le_one_iff, valA_le_one_iff_Kv v A hA,
        valued_algebraMap_rat v (a : ℚ), v.valuation_of_algebraMap a]
    exact v.intValuation_le_one a
  let φ : 𝓞 ℚ →+* IsLocalRing.ResidueField A :=
    (IsLocalRing.residue A).comp
      { toFun := fun a ↦ ⟨algebraMap (Kv v) (Ωv v) (algebraMap ℚ (Kv v) (a : ℚ)), hmemA a⟩
        map_one' := by
          apply Subtype.ext
          change algebraMap (Kv v) (Ωv v) (algebraMap ℚ (Kv v) (algebraMap (𝓞 ℚ) ℚ 1)) = 1
          rw [map_one, map_one, map_one]
        map_mul' := fun a b ↦ by
          apply Subtype.ext
          change algebraMap (Kv v) (Ωv v) (algebraMap ℚ (Kv v) (algebraMap (𝓞 ℚ) ℚ (a * b))) =
            algebraMap (Kv v) (Ωv v) (algebraMap ℚ (Kv v) (algebraMap (𝓞 ℚ) ℚ a)) *
            algebraMap (Kv v) (Ωv v) (algebraMap ℚ (Kv v) (algebraMap (𝓞 ℚ) ℚ b))
          rw [map_mul, map_mul, map_mul]
        map_zero' := by
          apply Subtype.ext
          change algebraMap (Kv v) (Ωv v) (algebraMap ℚ (Kv v) (algebraMap (𝓞 ℚ) ℚ 0)) = 0
          rw [map_zero, map_zero, map_zero]
        map_add' := fun a b ↦ by
          apply Subtype.ext
          change algebraMap (Kv v) (Ωv v) (algebraMap ℚ (Kv v) (algebraMap (𝓞 ℚ) ℚ (a + b))) =
            algebraMap (Kv v) (Ωv v) (algebraMap ℚ (Kv v) (algebraMap (𝓞 ℚ) ℚ a)) +
            algebraMap (Kv v) (Ωv v) (algebraMap ℚ (Kv v) (algebraMap (𝓞 ℚ) ℚ b))
          rw [map_add, map_add, map_add] }
  have hker : v.asIdeal ≤ RingHom.ker φ := by
    intro a ha
    rw [RingHom.mem_ker]
    change IsLocalRing.residue A ⟨algebraMap (Kv v) (Ωv v) (algebraMap ℚ (Kv v) (a : ℚ)), hmemA a⟩ = 0
    rw [IsLocalRing.residue_eq_zero_iff, ← val_lt_one_iff_mem_maxIdeal]
    change A.valuation (algebraMap (Kv v) (Ωv v) (algebraMap ℚ (Kv v) (a : ℚ))) < 1
    rw [valA_lt_one_iff_Kv v A hA, valued_algebraMap_rat v (a : ℚ), v.valuation_of_algebraMap a]
    exact (v.intValuation_lt_one_iff_mem a).mpr ha
  let ψ : (𝓞 ℚ ⧸ v.asIdeal) →+* IsLocalRing.ResidueField A := Ideal.Quotient.lift v.asIdeal φ hker
  have hsurj : ∀ r : resField v A (⊥ : IntermediateField (Kv v) (Ωv v)).toSubfield,
      ∃ qbar : 𝓞 ℚ ⧸ v.asIdeal, ψ qbar = (r : IsLocalRing.ResidueField A) := by
    rintro ⟨r, ⟨xA, hxbot, rfl⟩⟩
    obtain ⟨x, hx⟩ : ∃ x : Kv v, algebraMap (Kv v) (Ωv v) x = (xA : Ωv v) :=
      IntermediateField.mem_bot.mp hxbot
    have hx_le : Valued.v x ≤ 1 := by
      rw [← valA_le_one_iff_Kv v A hA, hx]
      exact (ValuationSubring.valuation_le_one_iff A _).mpr xA.2
    have hU : { y : Kv v | Valued.v (y - x) < 1 } ∈ nhds x := by
      rw [Valued.mem_nhds]
      refine ⟨1, fun y hy ↦ ?_⟩
      simpa using hy
    have hcl : x ∈ closure (Set.range (algebraMap ℚ (Kv v))) := v.denseRange_algebraMap ℚ x
    rw [mem_closure_iff_nhds] at hcl
    obtain ⟨_, hmem, q, rfl⟩ := hcl _ hU
    have hdiff_lt : Valued.v (algebraMap ℚ (Kv v) q - x) < 1 := hmem
    have hq_le : v.valuation ℚ q ≤ 1 := by
      rw [← valued_algebraMap_rat v q]
      have hsplit : algebraMap ℚ (Kv v) q = (algebraMap ℚ (Kv v) q - x) + x := by ring
      rw [hsplit]
      exact le_trans (Valuation.map_add _ _ _) (max_le (le_of_lt hdiff_lt) hx_le)
    let nO : 𝓞 ℚ := algebraMap ℤ (𝓞 ℚ) q.num
    let dO : 𝓞 ℚ := algebraMap ℤ (𝓞 ℚ) (q.den : ℤ)
    have hn_coe : (nO : ℚ) = (q.num : ℚ) := by simp [nO]
    have hd_coe : (dO : ℚ) = (q.den : ℚ) := by simp [dO]
    have hd_ne0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq_eq : q = (nO : ℚ) / (dO : ℚ) := by rw [hn_coe, hd_coe, Rat.num_div_den]
    have hd_not_mem : dO ∉ v.asIdeal := by
      intro hd_mem
      have hd_lt : v.valuation ℚ (dO : ℚ) < 1 := by
        rw [v.valuation_of_algebraMap dO]
        exact (v.intValuation_lt_one_iff_mem dO).mpr hd_mem
      have hn_lt : v.valuation ℚ (nO : ℚ) < 1 := by
        have hnd : (nO : ℚ) = q * (dO : ℚ) := by rw [hq_eq, div_mul_cancel₀ _ (by rwa [hd_coe])]
        rw [hnd, map_mul]
        calc v.valuation ℚ q * v.valuation ℚ (dO : ℚ)
            ≤ 1 * v.valuation ℚ (dO : ℚ) := mul_le_mul_of_nonneg_right hq_le zero_le
          _ = v.valuation ℚ (dO : ℚ) := one_mul _
          _ < 1 := hd_lt
      have hcop : IsCoprime q.num (q.den : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr q.reduced
      obtain ⟨u, w, huw⟩ := hcop
      have hu_le : v.valuation ℚ (u : ℚ) ≤ 1 := by
        have : (u : ℚ) = ((algebraMap ℤ (𝓞 ℚ) u : 𝓞 ℚ) : ℚ) := by simp
        rw [this, v.valuation_of_algebraMap]; exact v.intValuation_le_one _
      have hw_le : v.valuation ℚ (w : ℚ) ≤ 1 := by
        have : (w : ℚ) = ((algebraMap ℤ (𝓞 ℚ) w : 𝓞 ℚ) : ℚ) := by simp
        rw [this, v.valuation_of_algebraMap]; exact v.intValuation_le_one _
      have h1_eq : (1 : ℚ) = (u : ℚ) * (nO : ℚ) + (w : ℚ) * (dO : ℚ) := by
        rw [hn_coe, hd_coe]; exact_mod_cast huw.symm
      have h1_lt : v.valuation ℚ (1 : ℚ) < 1 := by
        rw [h1_eq]
        refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
        · rw [map_mul]
          calc v.valuation ℚ (u : ℚ) * v.valuation ℚ (nO : ℚ)
              ≤ 1 * v.valuation ℚ (nO : ℚ) := mul_le_mul_of_nonneg_right hu_le zero_le
            _ = v.valuation ℚ (nO : ℚ) := one_mul _
            _ < 1 := hn_lt
        · rw [map_mul]
          calc v.valuation ℚ (w : ℚ) * v.valuation ℚ (dO : ℚ)
              ≤ 1 * v.valuation ℚ (dO : ℚ) := mul_le_mul_of_nonneg_right hw_le zero_le
            _ = v.valuation ℚ (dO : ℚ) := one_mul _
            _ < 1 := hd_lt
      rw [map_one] at h1_lt
      exact lt_irrefl 1 h1_lt
    have hd_val : v.valuation ℚ (dO : ℚ) = 1 := by
      have hle : v.valuation ℚ (dO : ℚ) ≤ 1 := by
        rw [v.valuation_of_algebraMap]; exact v.intValuation_le_one dO
      have hnotlt : ¬ v.valuation ℚ (dO : ℚ) < 1 := by
        rw [v.valuation_of_algebraMap, v.intValuation_lt_one_iff_mem]
        exact hd_not_mem
      exact le_antisymm hle (not_lt.mp hnotlt)
    have hdb_ne : Ideal.Quotient.mk v.asIdeal dO ≠ 0 := by
      rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk v.asIdeal dO)⁻¹
    have hdb_mem : dO * b - 1 ∈ v.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hb,
          mul_inv_cancel₀ hdb_ne, sub_self]
    let a : 𝓞 ℚ := nO * b
    have hqa_lt : v.valuation ℚ ((a : ℚ) - q) < 1 := by
      have heq : (a : ℚ) - q = (nO : ℚ) * ((dO * b - 1 : 𝓞 ℚ) : ℚ) / (dO : ℚ) := by
        rw [hq_eq]
        have hd_ne : (dO : ℚ) ≠ 0 := by rwa [hd_coe]
        push_cast [a]
        field_simp [hd_ne]
      rw [heq, map_div₀, map_mul, hd_val, div_one]
      have hn_le : v.valuation ℚ (nO : ℚ) ≤ 1 := by
        rw [v.valuation_of_algebraMap]; exact v.intValuation_le_one nO
      have hrem_lt : v.valuation ℚ ((dO * b - 1 : 𝓞 ℚ) : ℚ) < 1 := by
        rw [v.valuation_of_algebraMap]
        exact (v.intValuation_lt_one_iff_mem _).mpr hdb_mem
      calc v.valuation ℚ (nO : ℚ) * v.valuation ℚ ((dO * b - 1 : 𝓞 ℚ) : ℚ)
          ≤ 1 * v.valuation ℚ ((dO * b - 1 : 𝓞 ℚ) : ℚ) := mul_le_mul_of_nonneg_right hn_le zero_le
        _ = v.valuation ℚ ((dO * b - 1 : 𝓞 ℚ) : ℚ) := one_mul _
        _ < 1 := hrem_lt
    have hax_lt : Valued.v (algebraMap ℚ (Kv v) (a : ℚ) - x) < 1 := by
      have hsplit : algebraMap ℚ (Kv v) (a : ℚ) - x =
          algebraMap ℚ (Kv v) ((a : ℚ) - q) + (algebraMap ℚ (Kv v) q - x) := by
        rw [map_sub]; ring
      rw [hsplit]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hdiff_lt)
      rwa [valued_algebraMap_rat v ((a : ℚ) - q)]
    refine ⟨Ideal.Quotient.mk v.asIdeal a, ?_⟩
    change IsLocalRing.residue A ⟨algebraMap (Kv v) (Ωv v) (algebraMap ℚ (Kv v) (a : ℚ)), hmemA a⟩ =
      IsLocalRing.residue A xA
    rw [res_eq_iff_val_sub_lt_one]
    change A.valuation (algebraMap (Kv v) (Ωv v) (algebraMap ℚ (Kv v) (a : ℚ)) - (xA : Ωv v)) < 1
    rw [← hx, ← map_sub, valA_lt_one_iff_Kv v A hA]
    exact hax_lt
  let f : resField v A (⊥ : IntermediateField (Kv v) (Ωv v)).toSubfield → 𝓞 ℚ ⧸ v.asIdeal :=
    fun r ↦ Classical.choose (hsurj r)
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ h
    apply Subtype.ext
    rw [← Classical.choose_spec (hsurj r₁), ← Classical.choose_spec (hsurj r₂)]
    exact congrArg ψ h
  exact Finite.of_injective f hf_inj

lemma val_sum_lt_of_forall_lt {α : Type*} (s : Finset α) (f : α → Ωv v)
    {γ : A.ValueGroup} (hγ : 0 < γ) (h : ∀ i ∈ s, A.valuation (f i) < γ) :
    A.valuation (∑ i ∈ s, f i) < γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hγ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (A.valuation.map_add _ _)
      (max_lt (h a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

lemma linearIndependent_lift_ramified {E₁ E₂ : Subfield (Ωv v)} (hE : E₁ ≤ E₂)
    {p : ℕ} {ϖ : Ωv v} (hϖE : ϖ ∈ E₂) (hϖ_ne : ϖ ≠ 0)
    (hϖ_val : ∀ (i j : Fin p) (a b : E₁), a ≠ 0 → b ≠ 0 →
      A.valuation (a : Ωv v) * A.valuation ϖ ^ i.1 =
      A.valuation (b : Ωv v) * A.valuation ϖ ^ j.1 → i = j)
    {ι : Type*} [Fintype ι] (u : ι → A) (huE : ∀ j, (u j : Ωv v) ∈ E₂)
    (hu_indep :
      @LinearIndependent ι (resField v A E₁) (resField v A E₂)
        (fun j : ι ↦ (⟨IsLocalRing.residue A (u j), ⟨u j, huE j, rfl⟩⟩ : resField v A E₂))
        _ _ (resFieldAlg v A hE).toModule) :
    @LinearIndependent (Fin p × ι) E₁ E₂
      (fun x : Fin p × ι ↦
        (⟨ϖ ^ x.1.1 * (u x.2 : Ωv v), E₂.mul_mem (E₂.pow_mem hϖE _) (huE x.2)⟩ : E₂))
      _ _ (Subfield.inclusion hE).toAlgebra.toModule := by
  let _ : Algebra (resField v A E₁) (resField v A E₂) := resFieldAlg v A hE
  let _ : Algebra E₁ E₂ := (Subfield.inclusion hE).toAlgebra
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc_val : ∑ x : Fin p × ι, (c x : Ωv v) * (ϖ ^ x.1.1 * (u x.2 : Ωv v)) = 0 := by
    have h0 := congrArg (fun y : E₂ ↦ (y : Ωv v)) hc
    rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero] at h0
    exact h0
  set T : Fin p → Ωv v := fun i ↦ ∑ j : ι, (c (i, j) : Ωv v) * (u j : Ωv v)
  have hsumT : ∑ i : Fin p, T i * ϖ ^ i.1 = 0 := by
    have h1 : ∑ x : Fin p × ι, (c x : Ωv v) * (ϖ ^ x.1.1 * (u x.2 : Ωv v)) =
        ∑ i : Fin p, ∑ j : ι, (c (i, j) : Ωv v) * (ϖ ^ i.1 * (u j : Ωv v)) :=
      Fintype.sum_prod_type _
    rw [h1] at hc_val
    rw [← hc_val]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [T]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hT_val : ∀ i : Fin p, (∃ j : ι, c (i, j) ≠ 0) →
      ∃ a : E₁, a ≠ 0 ∧ A.valuation (T i) = A.valuation (a : Ωv v) := by
    intro i ⟨j₀, hj₀⟩
    have hne : (Finset.univ : Finset ι).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
    obtain ⟨jmax, _, hjmax⟩ := Finset.exists_max_image Finset.univ
      (fun j : ι ↦ A.valuation (c (i, j) : Ωv v)) hne
    let a : E₁ := c (i, jmax)
    have ha_pos : 0 < A.valuation (a : Ωv v) :=
      lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (by exact_mod_cast hj₀)))
        (hjmax j₀ (Finset.mem_univ j₀))
    have ha_ne : a ≠ 0 := by
      intro h0
      have h0' : (a : Ωv v) = 0 := congrArg Subtype.val h0
      rw [h0', map_zero] at ha_pos
      exact lt_irrefl 0 ha_pos
    have ha_ne_val : (a : Ωv v) ≠ 0 := fun h ↦ ha_ne (Subtype.ext h)
    have hb_memA : ∀ j : ι, ((c (i, j) / a : E₁) : Ωv v) ∈ A := by
      intro j
      rw [← ValuationSubring.valuation_le_one_iff]
      change A.valuation ((c (i, j) : Ωv v) / (a : Ωv v)) ≤ 1
      rw [map_div₀, div_le_one₀ ha_pos]
      exact hjmax j (Finset.mem_univ j)
    let bA : ι → A := fun j ↦ ⟨((c (i, j) / a : E₁) : Ωv v), hb_memA j⟩
    let wA : A := ∑ j : ι, bA j * u j
    have hw_eq : (wA : Ωv v) = T i / (a : Ωv v) := by
      dsimp only [wA, bA, T]
      rw [Finset.sum_div]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((c (i, j) : Ωv v) / (a : Ωv v)) * (u j : Ωv v) = (c (i, j) : Ωv v) * (u j : Ωv v) / (a : Ωv v)
      ring
    have hw_res_ne : IsLocalRing.residue A wA ≠ 0 := by
      intro h0
      let cbar : ι → resField v A E₁ := fun j ↦
        ⟨IsLocalRing.residue A (bA j), ⟨bA j, (c (i, j) / a).2, rfl⟩⟩
      let ubar : ι → resField v A E₂ := fun j ↦
        ⟨IsLocalRing.residue A (u j), ⟨u j, huE j, rfl⟩⟩
      have hlin : ∑ j : ι, cbar j • ubar j = 0 := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
        have hsum_res : IsLocalRing.residue A wA =
            ∑ j : ι, IsLocalRing.residue A (bA j) * IsLocalRing.residue A (u j) := by
          dsimp only [wA]; rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ map_mul _ _ _
        rw [← h0, hsum_res]
        refine Finset.sum_congr rfl fun j _ ↦ rfl
      have hzero := (Fintype.linearIndependent_iff.mp hu_indep) cbar hlin jmax
      have h1 : cbar jmax = 1 := by
        apply Subtype.ext
        change IsLocalRing.residue A (bA jmax) = 1
        have hb1 : bA jmax = 1 := by
          apply Subtype.ext
          change ((c (i, jmax) / a : E₁) : Ωv v) = 1
          exact div_self ha_ne_val
        rw [hb1, map_one]
      rw [h1] at hzero
      exact one_ne_zero hzero
    have hw_val : A.valuation (wA : Ωv v) = 1 := val_eq_one_of_res_ne_zero v A hw_res_ne
    refine ⟨a, ha_ne, ?_⟩
    have hTi : T i = (a : Ωv v) * (wA : Ωv v) := by
      rw [hw_eq, mul_div_cancel₀ _ ha_ne_val]
    rw [hTi, map_mul, hw_val, mul_one]
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨i₀, j₀⟩, hc₀⟩ := hnot
  let S : Finset (Fin p) := Finset.univ.filter (fun i : Fin p ↦ ∃ j : ι, c (i, j) ≠ 0)
  have hS_ne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ⟨j₀, hc₀⟩⟩⟩
  have hsumS : ∑ i ∈ S, T i * ϖ ^ i.1 = 0 := by
    rw [← hsumT]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    have hall0 : ∀ j : ι, c (i, j) = 0 := by
      intro j
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨j, hne⟩⟩)
    have hTi0 : T i = 0 := by
      dsimp only [T]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [show (c (i, j) : Ωv v) = 0 from congrArg Subtype.val (hall0 j), zero_mul]
    rw [hTi0, zero_mul]
  obtain ⟨imax, himax_mem, himax_ge⟩ := Finset.exists_max_image S
    (fun i : Fin p ↦ A.valuation (T i * ϖ ^ i.1)) hS_ne
  obtain ⟨amax, hamax_ne, hamax_val⟩ := hT_val imax (Finset.mem_filter.mp himax_mem).2
  have hmax_pos : 0 < A.valuation (T imax * ϖ ^ imax.1) := by
    rw [map_mul, map_pow, hamax_val]
    exact mul_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (by exact_mod_cast hamax_ne)))
      (pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hϖ_ne)) _)
  have herase_lt : A.valuation (∑ i ∈ S.erase imax, T i * ϖ ^ i.1) <
      A.valuation (T imax * ϖ ^ imax.1) := by
    refine val_sum_lt_of_forall_lt v A (S.erase imax) _ hmax_pos fun i hi ↦ ?_
    obtain ⟨hne_i, hiS⟩ := Finset.mem_erase.mp hi
    obtain ⟨ai, hai_ne, hai_val⟩ := hT_val i (Finset.mem_filter.mp hiS).2
    have hle : A.valuation (T i * ϖ ^ i.1) ≤ A.valuation (T imax * ϖ ^ imax.1) :=
      himax_ge i hiS
    refine lt_of_le_of_ne hle fun heq ↦ hne_i ?_
    rw [map_mul, map_mul, map_pow, map_pow, hai_val, hamax_val] at heq
    exact hϖ_val i imax ai amax hai_ne hamax_ne heq
  have hsplit : ∑ i ∈ S, T i * ϖ ^ i.1 =
      T imax * ϖ ^ imax.1 + ∑ i ∈ S.erase imax, T i * ϖ ^ i.1 :=
    (Finset.add_sum_erase S (fun i ↦ T i * ϖ ^ i.1) himax_mem).symm
  have hval_sum := val_add_eq_left A herase_lt
  rw [← hsplit, hsumS, map_zero] at hval_sum
  exact hmax_pos.ne' hval_sum.symm

lemma semilinear_finrank_eq {R₁ R₂ M₁ M₂ : Type*} [Field R₁] [Field R₂]
    [AddCommGroup M₁] [Module R₁ M₁] [FiniteDimensional R₁ M₁]
    [AddCommGroup M₂] [Module R₂ M₂]
    (σ : R₁ ≃+* R₂) (e : M₁ ≃+ M₂) (hsmul : ∀ (r : R₁) (x : M₁), e (r • x) = σ r • e x) :
    FiniteDimensional R₂ M₂ ∧ Module.finrank R₂ M₂ = Module.finrank R₁ M₁ := by
  let B := Module.finBasis R₁ M₁
  let d := Module.finrank R₁ M₁
  let f : (Fin d → R₂) →ₗ[R₂] M₂ :=
    { toFun := fun c ↦ ∑ i : Fin d, c i • e (B i)
      map_add' := fun c₁ c₂ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro c₁ c₂ hc
      have h0 : e (∑ i : Fin d, σ.symm (c₁ i) • B i) = e (∑ i : Fin d, σ.symm (c₂ i) • B i) := by
        simp only [map_sum, hsmul, RingEquiv.apply_symm_apply]
        exact hc
      have h1 := e.injective h0
      funext i
      have hi : σ.symm (c₁ i) = σ.symm (c₂ i) := by
        have := congrArg (B.repr · i) h1
        simpa [map_sum, Finsupp.single_apply] using this
      exact σ.symm.injective hi
    · intro y
      let c : Fin d → R₂ := fun i ↦ σ (B.repr (e.symm y) i)
      refine ⟨c, ?_⟩
      change ∑ i : Fin d, σ (B.repr (e.symm y) i) • e (B i) = y
      have hsum : ∑ i : Fin d, B.repr (e.symm y) i • B i = e.symm y := B.sum_repr (e.symm y)
      have he := congrArg e hsum
      rw [map_sum, AddEquiv.apply_symm_apply] at he
      simpa only [hsmul] using he
  let eqv : (Fin d → R₂) ≃ₗ[R₂] M₂ := LinearEquiv.ofBijective f hbij
  refine ⟨eqv.finiteDimensional, ?_⟩
  rw [← eqv.finrank_eq, Module.finrank_fin_fun]

lemma finite_resField_of_finiteDimensional
    (hA : (A.comap (algebraMap (Kv v) (Ωv v))).toSubring =
      (algebraMap (v.adicCompletionIntegers ℚ) (Kv v)).range)
    (M : IntermediateField (Kv v) (Ωv v)) [FiniteDimensional (Kv v) M] :
    Finite (resField v A M.toSubfield) := by
  have hbotM : (⊥ : IntermediateField (Kv v) (Ωv v)).toSubfield ≤ M.toSubfield := by
    intro x hx
    exact (bot_le : (⊥ : IntermediateField (Kv v) (Ωv v)) ≤ M) hx
  let _ : Algebra (resField v A (⊥ : IntermediateField (Kv v) (Ωv v)).toSubfield)
      (resField v A M.toSubfield) := resFieldAlg v A hbotM
  let _ : Algebra (⊥ : IntermediateField (Kv v) (Ωv v)).toSubfield M.toSubfield :=
    (Subfield.inclusion hbotM).toAlgebra
  have hfin_bot : Finite (resField v A (⊥ : IntermediateField (Kv v) (Ωv v)).toSubfield) :=
    finite_resField_bot v A hA
  let eBot : Kv v ≃+* (⊥ : IntermediateField (Kv v) (Ωv v)).toSubfield :=
    (IntermediateField.botEquiv (Kv v) (Ωv v)).symm.toRingEquiv
  let eM : M ≃+ M.toSubfield :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have ⟨hfd_M, hfinrank_bot_M⟩ := semilinear_finrank_eq eBot eM fun c x ↦ by
    apply Subtype.ext
    change c • (x : Ωv v) = algebraMap (Kv v) (Ωv v) c * (x : Ωv v)
    exact Algebra.smul_def c (x : Ωv v)
  have hfd_res : FiniteDimensional
      (resField v A (⊥ : IntermediateField (Kv v) (Ωv v)).toSubfield)
      (resField v A M.toSubfield) := by
    let B := Module.Basis.ofVectorSpace
      (resField v A (⊥ : IntermediateField (Kv v) (Ωv v)).toSubfield)
      (resField v A M.toSubfield)
    suffices hfinI : Finite (Module.Basis.ofVectorSpaceIndex
        (resField v A (⊥ : IntermediateField (Kv v) (Ωv v)).toSubfield)
        (resField v A M.toSubfield)) by
      let _ := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex
        (resField v A (⊥ : IntermediateField (Kv v) (Ωv v)).toSubfield)
        (resField v A M.toSubfield))
      exact Module.Finite.of_basis B
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    set d := Module.finrank (Kv v) M
    let emb := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex
      (resField v A (⊥ : IntermediateField (Kv v) (Ωv v)).toSubfield)
      (resField v A M.toSubfield))
    let f : Fin (d + 1) → Module.Basis.ofVectorSpaceIndex
        (resField v A (⊥ : IntermediateField (Kv v) (Ωv v)).toSubfield)
        (resField v A M.toSubfield) := fun j ↦ emb j.1
    have hf_inj : Function.Injective f := fun a b h ↦ Fin.ext (emb.injective h)
    have hind : LinearIndependent
        (resField v A (⊥ : IntermediateField (Kv v) (Ωv v)).toSubfield)
        (fun j : Fin (d + 1) ↦ B (f j)) :=
      B.linearIndependent.comp f hf_inj
    let u : Fin (d + 1) → A := fun j ↦ Classical.choose (B (f j)).2
    have huE : ∀ j, (u j : Ωv v) ∈ M.toSubfield := fun j ↦ (Classical.choose_spec (B (f j)).2).1
    have hu_eq : (fun j : Fin (d + 1) ↦
        (⟨IsLocalRing.residue A (u j), ⟨u j, huE j, rfl⟩⟩ : resField v A M.toSubfield)) =
        (fun j ↦ B (f j)) := by
      funext j
      apply Subtype.ext
      exact (Classical.choose_spec (B (f j)).2).2
    rw [← hu_eq] at hind
    have hlift := linearIndependent_lift_ramified v A hbotM (p := 1) (ϖ := 1)
      M.toSubfield.one_mem one_ne_zero (fun i j _ _ _ _ _ ↦ Subsingleton.elim i j) u huE hind
    have hcard := hlift.fintype_card_le_finrank
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, one_mul, hfinrank_bot_M] at hcard
    omega
  exact Module.finite_of_finite (resField v A (⊥ : IntermediateField (Kv v) (Ωv v)).toSubfield)

lemma gal_map_val_eq
    (hA : (A.comap (algebraMap (Kv v) (Ωv v))).toSubring =
      (algebraMap (v.adicCompletionIntegers ℚ) (Kv v)).range)
    (F : IntermediateField (Kv v) (Ωv v))
    (M : IntermediateField F (Ωv v))
    (σ : M ≃ₐ[F] M) (x : M) :
    A.valuation ((σ x : M) : Ωv v) = A.valuation (x : Ωv v) := by
  have : Normal F (Ωv v) := normal_intermediate_algClosure v F
  let τ : Gal(Ωv v / Kv v) := (σ.liftNormal (Ωv v)).restrictScalars (Kv v)
  have hτx : τ (x : Ωv v) = ((σ x : M) : Ωv v) := AlgEquiv.liftNormal_commutes σ (Ωv v) x
  rw [← hτx]
  exact valA_map_gal v A hA τ (x : Ωv v)

noncomputable def resAut
    (hA : (A.comap (algebraMap (Kv v) (Ωv v))).toSubring =
      (algebraMap (v.adicCompletionIntegers ℚ) (Kv v)).range)
    (F : IntermediateField (Kv v) (Ωv v))
    (M : IntermediateField F (Ωv v)) :
    (M ≃ₐ[F] M) →* ResEquiv v A (FM_le v F M) := by
  let _ : Algebra (resField v A F.toSubfield) (resField v A M.toSubfield) :=
    resFieldAlg v A (FM_le v F M)
  have hσA : ∀ (σ : M ≃ₐ[F] M) (x : A) (hxM : (x : Ωv v) ∈ M), ((σ ⟨x.1, hxM⟩ : M) : Ωv v) ∈ A := by
    intro σ x hxM
    rw [← ValuationSubring.valuation_le_one_iff, gal_map_val_eq v A hA F M σ ⟨x.1, hxM⟩]
    exact (ValuationSubring.valuation_le_one_iff A _).mpr x.2
  have hσ_wd : ∀ (σ : M ≃ₐ[F] M) (x y : A) (hx : (x : Ωv v) ∈ M) (hy : (y : Ωv v) ∈ M),
      IsLocalRing.residue A x = IsLocalRing.residue A y →
      IsLocalRing.residue A ⟨((σ ⟨x.1, hx⟩ : M) : Ωv v), hσA σ x hx⟩ =
      IsLocalRing.residue A ⟨((σ ⟨y.1, hy⟩ : M) : Ωv v), hσA σ y hy⟩ := by
    intro σ x y hx hy hxy
    rw [res_eq_iff_val_sub_lt_one] at hxy ⊢
    have hsub : ((σ ⟨x.1, hx⟩ : M) : Ωv v) - ((σ ⟨y.1, hy⟩ : M) : Ωv v) =
        ((σ (⟨x.1, hx⟩ - ⟨y.1, hy⟩) : M) : Ωv v) := by
      rw [map_sub]; rfl
    change A.valuation (((σ ⟨x.1, hx⟩ : M) : Ωv v) - ((σ ⟨y.1, hy⟩ : M) : Ωv v)) < 1
    rw [hsub, gal_map_val_eq v A hA F M σ]
    exact hxy
  let toFunAux : (M ≃ₐ[F] M) → resField v A M.toSubfield → resField v A M.toSubfield :=
    fun σ r ↦
      let x := Classical.choose r.2
      let hxM : (x : Ωv v) ∈ M := (Classical.choose_spec r.2).1
      ⟨IsLocalRing.residue A ⟨((σ ⟨x.1, hxM⟩ : M) : Ωv v), hσA σ x hxM⟩,
        ⟨⟨((σ ⟨x.1, hxM⟩ : M) : Ωv v), hσA σ x hxM⟩, (σ ⟨x.1, hxM⟩).2, rfl⟩⟩
  have htoFun_spec : ∀ (σ : M ≃ₐ[F] M) (x : A) (hxM : (x : Ωv v) ∈ M),
      toFunAux σ ⟨IsLocalRing.residue A x, ⟨x, hxM, rfl⟩⟩ =
        ⟨IsLocalRing.residue A ⟨((σ ⟨x.1, hxM⟩ : M) : Ωv v), hσA σ x hxM⟩,
          ⟨⟨((σ ⟨x.1, hxM⟩ : M) : Ωv v), hσA σ x hxM⟩, (σ ⟨x.1, hxM⟩).2, rfl⟩⟩ := by
    intro σ x hxM
    apply Subtype.ext
    exact hσ_wd σ _ x _ hxM (Classical.choose_spec (⟨x, hxM, rfl⟩ :
      IsLocalRing.residue A x ∈ resField v A M.toSubfield)).2
  let toEquiv : (M ≃ₐ[F] M) → ResEquiv v A (FM_le v F M) :=
    fun σ ↦
      { toFun := toFunAux σ
        invFun := toFunAux σ.symm
        left_inv := by
          rintro ⟨r, ⟨x, hxM, rfl⟩⟩
          rw [htoFun_spec σ x hxM, htoFun_spec σ.symm _ (σ ⟨x.1, hxM⟩).2]
          apply Subtype.ext
          change IsLocalRing.residue A ⟨((σ.symm (σ ⟨x.1, hxM⟩) : M) : Ωv v), _⟩ =
            IsLocalRing.residue A x
          simp only [AlgEquiv.symm_apply_apply]
        right_inv := by
          rintro ⟨r, ⟨x, hxM, rfl⟩⟩
          rw [htoFun_spec σ.symm x hxM, htoFun_spec σ _ (σ.symm ⟨x.1, hxM⟩).2]
          apply Subtype.ext
          change IsLocalRing.residue A ⟨((σ (σ.symm ⟨x.1, hxM⟩) : M) : Ωv v), _⟩ =
            IsLocalRing.residue A x
          simp only [AlgEquiv.apply_symm_apply]
        map_mul' := by
          rintro ⟨_, ⟨x, hxM, rfl⟩⟩ ⟨_, ⟨y, hyM, rfl⟩⟩
          have hxyM : ((x * y : A) : Ωv v) ∈ M := M.mul_mem hxM hyM
          have hmul_sub : (⟨IsLocalRing.residue A x, ⟨x, hxM, rfl⟩⟩ : resField v A M.toSubfield) *
              ⟨IsLocalRing.residue A y, ⟨y, hyM, rfl⟩⟩ =
              ⟨IsLocalRing.residue A (x * y), ⟨x * y, hxyM, rfl⟩⟩ := by
            apply Subtype.ext; exact (map_mul (IsLocalRing.residue A) x y).symm
          rw [hmul_sub, htoFun_spec σ (x * y) hxyM, htoFun_spec σ x hxM, htoFun_spec σ y hyM]
          apply Subtype.ext
          change IsLocalRing.residue A ⟨((σ (⟨x.1, hxM⟩ * ⟨y.1, hyM⟩) : M) : Ωv v), _⟩ =
            IsLocalRing.residue A ⟨((σ ⟨x.1, hxM⟩ : M) : Ωv v), _⟩ *
            IsLocalRing.residue A ⟨((σ ⟨y.1, hyM⟩ : M) : Ωv v), _⟩
          rw [← map_mul (IsLocalRing.residue A)]
          congr 1
          apply Subtype.ext
          change ((σ (⟨x.1, hxM⟩ * ⟨y.1, hyM⟩) : M) : Ωv v) =
            ((σ ⟨x.1, hxM⟩ : M) : Ωv v) * ((σ ⟨y.1, hyM⟩ : M) : Ωv v)
          rw [map_mul]
          rfl
        map_add' := by
          rintro ⟨_, ⟨x, hxM, rfl⟩⟩ ⟨_, ⟨y, hyM, rfl⟩⟩
          have hxyM : ((x + y : A) : Ωv v) ∈ M := M.add_mem hxM hyM
          have hadd_sub : (⟨IsLocalRing.residue A x, ⟨x, hxM, rfl⟩⟩ : resField v A M.toSubfield) +
              ⟨IsLocalRing.residue A y, ⟨y, hyM, rfl⟩⟩ =
              ⟨IsLocalRing.residue A (x + y), ⟨x + y, hxyM, rfl⟩⟩ := by
            apply Subtype.ext; exact (map_add (IsLocalRing.residue A) x y).symm
          rw [hadd_sub, htoFun_spec σ (x + y) hxyM, htoFun_spec σ x hxM, htoFun_spec σ y hyM]
          apply Subtype.ext
          change IsLocalRing.residue A ⟨((σ (⟨x.1, hxM⟩ + ⟨y.1, hyM⟩) : M) : Ωv v), _⟩ =
            IsLocalRing.residue A ⟨((σ ⟨x.1, hxM⟩ : M) : Ωv v), _⟩ +
            IsLocalRing.residue A ⟨((σ ⟨y.1, hyM⟩ : M) : Ωv v), _⟩
          rw [← map_add (IsLocalRing.residue A)]
          congr 1
          apply Subtype.ext
          change ((σ (⟨x.1, hxM⟩ + ⟨y.1, hyM⟩) : M) : Ωv v) =
            ((σ ⟨x.1, hxM⟩ : M) : Ωv v) + ((σ ⟨y.1, hyM⟩ : M) : Ωv v)
          rw [map_add]
          rfl
        commutes' := by
          rintro ⟨_, ⟨x, hxF, rfl⟩⟩
          have hxM : (x : Ωv v) ∈ M := FM_le v F M hxF
          change toFunAux σ ⟨IsLocalRing.residue A x, ⟨x, hxM, rfl⟩⟩ =
            ⟨IsLocalRing.residue A x, ⟨x, hxM, rfl⟩⟩
          rw [htoFun_spec σ x hxM]
          apply Subtype.ext
          change IsLocalRing.residue A ⟨((σ (algebraMap F M ⟨x.1, hxF⟩) : M) : Ωv v), _⟩ =
            IsLocalRing.residue A x
          congr 1
          apply Subtype.ext
          change ((σ (algebraMap F M ⟨x.1, hxF⟩) : M) : Ωv v) = (x : Ωv v)
          rw [AlgEquiv.commutes]
          rfl }
  refine
    { toFun := toEquiv
      map_one' := by
        ext r
        obtain ⟨x, hxM, hr⟩ := r.2
        have hr' : r = ⟨IsLocalRing.residue A x, ⟨x, hxM, rfl⟩⟩ := Subtype.ext hr.symm
        rw [hr']
        change (toFunAux 1 ⟨IsLocalRing.residue A x, ⟨x, hxM, rfl⟩⟩ : IsLocalRing.ResidueField A) =
          IsLocalRing.residue A x
        rw [htoFun_spec 1 x hxM]
        rfl
      map_mul' := fun σ₁ σ₂ ↦ by
        ext r
        obtain ⟨x, hxM, hr⟩ := r.2
        have hr' : r = ⟨IsLocalRing.residue A x, ⟨x, hxM, rfl⟩⟩ := Subtype.ext hr.symm
        rw [hr']
        change (toFunAux (σ₁ * σ₂) ⟨IsLocalRing.residue A x, ⟨x, hxM, rfl⟩⟩ :
            IsLocalRing.ResidueField A) =
          (toFunAux σ₁ (toFunAux σ₂ ⟨IsLocalRing.residue A x, ⟨x, hxM, rfl⟩⟩) :
            IsLocalRing.ResidueField A)
        rw [htoFun_spec (σ₁ * σ₂) x hxM, htoFun_spec σ₂ x hxM,
            htoFun_spec σ₁ _ (σ₂ ⟨x.1, hxM⟩).2]
        rfl }

lemma resAut_apply_residue
    (hA : (A.comap (algebraMap (Kv v) (Ωv v))).toSubring =
      (algebraMap (v.adicCompletionIntegers ℚ) (Kv v)).range)
    (F : IntermediateField (Kv v) (Ωv v))
    (M : IntermediateField F (Ωv v))
    (σ : M ≃ₐ[F] M) (x : A) (hxM : (x : Ωv v) ∈ M) :
    ((resAut v A hA F M σ ⟨IsLocalRing.residue A x, ⟨x, hxM, rfl⟩⟩ : resField v A M.toSubfield) :
      IsLocalRing.ResidueField A) =
      IsLocalRing.residue A ⟨((σ ⟨x.1, hxM⟩ : M) : Ωv v), by
        rw [← ValuationSubring.valuation_le_one_iff, gal_map_val_eq v A hA F M σ ⟨x.1, hxM⟩]
        exact (ValuationSubring.valuation_le_one_iff A _).mpr x.2⟩ := by
  dsimp only [resAut]
  have hwd : ∀ (y : A) (hy : (y : Ωv v) ∈ M),
      IsLocalRing.residue A y = IsLocalRing.residue A x →
      IsLocalRing.residue A ⟨((σ ⟨y.1, hy⟩ : M) : Ωv v), by
        rw [← ValuationSubring.valuation_le_one_iff, gal_map_val_eq v A hA F M σ ⟨y.1, hy⟩]
        exact (ValuationSubring.valuation_le_one_iff A _).mpr y.2⟩ =
      IsLocalRing.residue A ⟨((σ ⟨x.1, hxM⟩ : M) : Ωv v), by
        rw [← ValuationSubring.valuation_le_one_iff, gal_map_val_eq v A hA F M σ ⟨x.1, hxM⟩]
        exact (ValuationSubring.valuation_le_one_iff A _).mpr x.2⟩ := by
    intro y hy hyx
    rw [res_eq_iff_val_sub_lt_one] at hyx ⊢
    change A.valuation (((σ ⟨y.1, hy⟩ : M) : Ωv v) - ((σ ⟨x.1, hxM⟩ : M) : Ωv v)) < 1
    have hsub : ((σ ⟨y.1, hy⟩ : M) : Ωv v) - ((σ ⟨x.1, hxM⟩ : M) : Ωv v) =
        ((σ (⟨y.1, hy⟩ - ⟨x.1, hxM⟩) : M) : Ωv v) := by rw [map_sub]; rfl
    rw [hsub, gal_map_val_eq v A hA F M σ]
    exact hyx
  exact hwd _ _ (Classical.choose_spec (⟨x, hxM, rfl⟩ :
    IsLocalRing.residue A x ∈ resField v A M.toSubfield)).2

lemma separable_monic_dvd_pow_X_sub_C {K : Type*} [Field K] {f : Polynomial K} {r : K} {n : ℕ}
    (hf_monic : f.Monic) (hf_sep : f.Separable) (hf_deg : 1 ≤ f.natDegree)
    (hdvd : f ∣ (Polynomial.X - Polynomial.C r) ^ n) :
    f = Polynomial.X - Polynomial.C r := by
  have hX_irr : Irreducible (Polynomial.X - Polynomial.C r) :=
    Polynomial.irreducible_X_sub_C r
  have hroot : ∀ {g : Polynomial K}, 1 ≤ g.natDegree →
      g ∣ (Polynomial.X - Polynomial.C r) ^ n → (Polynomial.X - Polynomial.C r) ∣ g := by
    intro g hg_deg hg_dvd
    by_contra hndvd
    have hcop : IsCoprime (Polynomial.X - Polynomial.C r) g :=
      hX_irr.coprime_iff_not_dvd.mpr hndvd
    have hcop_pow : IsCoprime ((Polynomial.X - Polynomial.C r) ^ n) g := hcop.pow_left
    have hunit : IsUnit g := isUnit_of_dvd_one (by
      obtain ⟨u, w, huw⟩ := hcop_pow
      rw [← huw]
      exact dvd_add (dvd_mul_of_dvd_right hg_dvd u) (dvd_mul_left g w))
    have hdeg0 : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    omega
  obtain ⟨q, hfq⟩ := hroot hf_deg hdvd
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfq; exact hf_monic.ne_zero hfq
  have hq_deg0 : q.natDegree = 0 := by
    by_contra hq_ne0
    have hq_deg : 1 ≤ q.natDegree := Nat.one_le_iff_ne_zero.mpr hq_ne0
    have hq_dvd : q ∣ (Polynomial.X - Polynomial.C r) ^ n :=
      dvd_trans (dvd_mul_left q _) (hfq ▸ hdvd)
    obtain ⟨q', hqq'⟩ := hroot hq_deg hq_dvd
    have hsq_dvd : (Polynomial.X - Polynomial.C r) ^ 2 ∣ f := by
      refine ⟨q', ?_⟩
      rw [hfq, hqq']; ring
    have hdvd_deriv : (Polynomial.X - Polynomial.C r) ∣ Polynomial.derivative f := by
      obtain ⟨t, ht⟩ := hsq_dvd
      rw [ht, Polynomial.derivative_mul, Polynomial.derivative_pow]
      refine dvd_add ?_ (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _)
      refine dvd_mul_of_dvd_left ?_ _
      refine dvd_mul_of_dvd_left ?_ _
      simp
    have hcop : IsCoprime f (Polynomial.derivative f) := hf_sep
    have hunit : IsUnit (Polynomial.X - Polynomial.C r) :=
      isUnit_of_dvd_one (by
        obtain ⟨u, w, huw⟩ := hcop
        rw [← huw]
        exact dvd_add (dvd_mul_of_dvd_right (hfq ▸ dvd_mul_right _ _) u)
          (dvd_mul_of_dvd_right hdvd_deriv w))
    exact hX_irr.not_isUnit hunit
  have hq_monic : q.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hfq
    rw [hf_monic.leadingCoeff, Polynomial.leadingCoeff_mul,
        (Polynomial.monic_X_sub_C r).leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg0
  rw [hfq, hq1, mul_one]

lemma resField_fixedField_inertia
    (hA : (A.comap (algebraMap (Kv v) (Ωv v))).toSubring =
      (algebraMap (v.adicCompletionIntegers ℚ) (Kv v)).range)
    (F : IntermediateField (Kv v) (Ωv v)) [FiniteDimensional (Kv v) F]
    (M : IntermediateField F (Ωv v)) [FiniteDimensional F M] :
    resField v A M.toSubfield =
      resField v A ((IntermediateField.fixedField (resAut v A hA F M).ker).map M.val).toSubfield := by
  let I_M : Subgroup (M ≃ₐ[F] M) := (resAut v A hA F M).ker
  let L : IntermediateField F M := IntermediateField.fixedField I_M
  let Lsub : Subfield (Ωv v) := (L.map M.val).toSubfield
  change resField v A M.toSubfield = resField v A Lsub
  have hLM : Lsub ≤ M.toSubfield := by
    rintro x ⟨y, _, rfl⟩
    exact y.2
  refine le_antisymm ?_ (resField_mono v A hLM)
  have : FiniteDimensional (Kv v) (M.restrictScalars (Kv v)) :=
    finiteDimensional_restrictScalars v F M
  have hfin_kM : Finite (resField v A M.toSubfield) :=
    finite_resField_of_finiteDimensional v A hA (M.restrictScalars (Kv v))
  have hfin_kL : Finite (resField v A Lsub) :=
    Finite.of_injective (Subfield.inclusion (resField_mono v A hLM))
      (fun _ _ h ↦ Subtype.ext
        (congrArg (fun z : resField v A M.toSubfield ↦ (z : IsLocalRing.ResidueField A)) h))
  have : PerfectField (resField v A Lsub) := inferInstance
  let _ : Algebra (resField v A Lsub) (resField v A M.toSubfield) := resFieldAlg v A hLM
  have : Finite (M ≃ₐ[F] M) :=
    Finite.of_injective AlgEquiv.toAlgHom AlgEquiv.coe_toAlgHom_injective
  let _ : Fintype I_M := Fintype.ofFinite I_M
  rintro r ⟨xA, hxM, rfl⟩
  let α : M := ⟨xA.1, hxM⟩
  let P : Polynomial M := ∏ σ : I_M, (Polynomial.X - Polynomial.C (σ.1 α))
  have hP_fixed : ∀ τ : I_M, P.map τ.1.toRingHom = P := by
    intro τ
    dsimp only [P]
    rw [Polynomial.map_prod]
    have hstep : ∀ σ : I_M,
        (Polynomial.X - Polynomial.C (σ.1 α)).map τ.1.toRingHom =
        Polynomial.X - Polynomial.C ((τ * σ).1 α) := by
      intro σ
      simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    simp_rw [hstep]
    exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun _ ↦ rfl
  have hP_coeff_L : ∀ n : ℕ, P.coeff n ∈ L := by
    intro n τ
    have hcoeff := congrArg (fun Q : Polynomial M ↦ Q.coeff n) (hP_fixed τ)
    rw [Polynomial.coeff_map] at hcoeff
    exact hcoeff
  have hσA : ∀ σ : I_M, ((σ.1 α : M) : Ωv v) ∈ A := by
    intro σ
    rw [← ValuationSubring.valuation_le_one_iff, gal_map_val_eq v A hA F M σ.1 α]
    exact (ValuationSubring.valuation_le_one_iff A _).mpr xA.2
  let PA : Polynomial A := ∏ σ : I_M, (Polynomial.X - Polynomial.C ⟨((σ.1 α : M) : Ωv v), hσA σ⟩)
  have hPA_map : PA.map A.subtype = P.map M.val.toRingHom := by
    dsimp only [PA, P]
    rw [Polynomial.map_prod, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun σ _ ↦ ?_
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hPA_coeff_Lsub : ∀ n : ℕ, ((PA.coeff n : A) : Ωv v) ∈ Lsub := by
    intro n
    have hcoeff := congrArg (fun Q : Polynomial (Ωv v) ↦ Q.coeff n) hPA_map
    rw [Polynomial.coeff_map, Polynomial.coeff_map] at hcoeff
    exact ⟨P.coeff n, hP_coeff_L n, hcoeff.symm⟩
  have hPA_res : PA.map (IsLocalRing.residue A) =
      (Polynomial.X - Polynomial.C (IsLocalRing.residue A xA)) ^ Fintype.card I_M := by
    dsimp only [PA]
    rw [Polynomial.map_prod]
    have hterm : ∀ σ : I_M,
        (Polynomial.X - Polynomial.C (⟨((σ.1 α : M) : Ωv v), hσA σ⟩ : A)).map (IsLocalRing.residue A) =
        Polynomial.X - Polynomial.C (IsLocalRing.residue A xA) := by
      intro σ
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      congr 2
      have hker := σ.2
      rw [MonoidHom.mem_ker] at hker
      have happ := resAut_apply_residue v A hA F M σ.1 xA hxM
      rw [hker] at happ
      exact happ.symm
    simp_rw [hterm]
    rw [Finset.prod_const, Finset.card_univ]
  let PL : Polynomial (resField v A Lsub) :=
    ∑ i ∈ Finset.range (PA.natDegree + 1),
      Polynomial.C ⟨IsLocalRing.residue A (PA.coeff i), ⟨PA.coeff i, hPA_coeff_Lsub i, rfl⟩⟩ *
        Polynomial.X ^ i
  have hPL_map : PL.map (resField v A Lsub).subtype = PA.map (IsLocalRing.residue A) := by
    dsimp only [PL]
    rw [Polynomial.map_sum]
    have hPA_sum : PA = ∑ i ∈ Finset.range (PA.natDegree + 1),
        Polynomial.C (PA.coeff i) * Polynomial.X ^ i :=
      Polynomial.as_sum_range_C_mul_X_pow PA
    conv_rhs => rw [hPA_sum]
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  have hcard_pos : 0 < Fintype.card I_M := Fintype.card_pos_iff.mpr ⟨1⟩
  let rM : resField v A M.toSubfield := ⟨IsLocalRing.residue A xA, ⟨xA, hxM, rfl⟩⟩
  have hPL_ne : PL ≠ 0 := by
    intro h0
    have hmap0 := congrArg (Polynomial.map (resField v A Lsub).subtype) h0
    rw [Polynomial.map_zero, hPL_map, hPA_res] at hmap0
    exact (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)) hmap0
  have hPL_eval : Polynomial.aeval rM PL = 0 := by
    apply Subtype.ext
    change ((Polynomial.aeval rM PL : resField v A M.toSubfield) : IsLocalRing.ResidueField A) = 0
    have haev : ((Polynomial.aeval rM PL : resField v A M.toSubfield) : IsLocalRing.ResidueField A) =
        (PL.map (resField v A Lsub).subtype).eval (IsLocalRing.residue A xA) := by
      rw [Polynomial.aeval_def, Polynomial.eval_map]
      exact Polynomial.hom_eval₂ PL _ (resField v A M.toSubfield).subtype rM
    rw [haev, hPL_map, hPA_res, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow hcard_pos.ne']
  have hint : IsIntegral (resField v A Lsub) rM :=
    ⟨PL * Polynomial.C PL.leadingCoeff⁻¹,
      Polynomial.monic_mul_leadingCoeff_inv hPL_ne,
      by rw [Polynomial.eval₂_mul, ← Polynomial.aeval_def, hPL_eval, zero_mul]⟩
  let μ := minpoly (resField v A Lsub) rM
  have hμ_irr : Irreducible μ := minpoly.irreducible hint
  have hμ_sep : μ.Separable := PerfectField.separable_of_irreducible hμ_irr
  have hμ_monic : μ.Monic := minpoly.monic hint
  have hμ_deg : 1 ≤ μ.natDegree := Nat.one_le_iff_ne_zero.mpr (minpoly.natDegree_pos hint).ne'
  have hμ_dvd : μ ∣ PL := minpoly.dvd (resField v A Lsub) rM hPL_eval
  let μbar := μ.map (resField v A Lsub).subtype
  have hμbar_eq : μbar = Polynomial.X - Polynomial.C (IsLocalRing.residue A xA) := by
    refine separable_monic_dvd_pow_X_sub_C (n := Fintype.card I_M)
      (hμ_monic.map _) (hμ_sep.map) ?_ ?_
    · rw [Polynomial.natDegree_map_eq_of_injective (resField v A Lsub).subtype_injective]
      exact hμ_deg
    · rw [← hPA_res, ← hPL_map]
      exact Polynomial.map_dvd (resField v A Lsub).subtype hμ_dvd
  have hcoeff0 := congrArg (fun Q : Polynomial (IsLocalRing.ResidueField A) ↦ Q.coeff 0) hμbar_eq
  rw [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
      Polynomial.coeff_C_zero, zero_sub] at hcoeff0
  have hneg_mem : -(IsLocalRing.residue A xA) ∈ resField v A Lsub := by
    rw [← hcoeff0]
    exact (μ.coeff 0).2
  simpa using (resField v A Lsub).neg_mem hneg_mem

lemma finrank_subfield_fixedField_ker_eq_card_range
    {K Ω G : Type*} [Field K] [Field Ω] [Algebra K Ω] [Group G]
    (F : IntermediateField K Ω)
    (M : IntermediateField F Ω) [FiniteDimensional F M] [IsGalois F M]
    (φ : (M ≃ₐ[F] M) →* G) :
    let hFL : F.toSubfield ≤ ((IntermediateField.fixedField φ.ker).map M.val).toSubfield :=
      fun x hx ↦ ⟨algebraMap F M ⟨x, hx⟩,
        (IntermediateField.fixedField φ.ker).algebraMap_mem ⟨x, hx⟩, rfl⟩
    @FiniteDimensional F.toSubfield ((IntermediateField.fixedField φ.ker).map M.val).toSubfield
      _ _ (Subfield.inclusion hFL).toAlgebra.toModule ∧
    @Module.finrank F.toSubfield ((IntermediateField.fixedField φ.ker).map M.val).toSubfield
      _ _ (Subfield.inclusion hFL).toAlgebra.toModule = Nat.card φ.range := by
  intro hFL
  let I_M : Subgroup (M ≃ₐ[F] M) := φ.ker
  let L : IntermediateField F M := IntermediateField.fixedField I_M
  let Lsub : Subfield Ω := (L.map M.val).toSubfield
  have : Finite (M ≃ₐ[F] M) :=
    Finite.of_injective AlgEquiv.toAlgHom AlgEquiv.coe_toAlgHom_injective
  have : Module.Free F L := Module.Free.of_divisionRing F L
  have : Module.Free L M := Module.Free.of_divisionRing L M
  have hgal_card : Nat.card (M ≃ₐ[F] M) = Module.finrank F M :=
    IsGalois.card_aut_eq_finrank F M
  have hfixed_rank : Module.finrank L M = Nat.card I_M :=
    IntermediateField.finrank_fixedField_eq_card I_M
  have htower : Module.finrank F L * Module.finrank L M = Module.finrank F M :=
    Module.finrank_mul_finrank F L M
  have hindex : Nat.card (M ≃ₐ[F] M) = Nat.card φ.range * Nat.card I_M := by
    have h1 := Subgroup.card_mul_index I_M
    rw [mul_comm] at h1
    have h2 : I_M.index = Nat.card φ.range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ)
    rw [← h2, h1]
  have hIM_pos : 0 < Nat.card I_M := Nat.card_pos_iff.mpr ⟨⟨1, I_M.one_mem⟩, inferInstance⟩
  have hFL_eq_range : Module.finrank F L = Nat.card φ.range := by
    have hmul : Module.finrank F L * Nat.card I_M = Nat.card φ.range * Nat.card I_M :=
      calc Module.finrank F L * Nat.card I_M
          = Module.finrank F L * Module.finrank L M := by rw [hfixed_rank]
        _ = Module.finrank F M := htower
        _ = Nat.card (M ≃ₐ[F] M) := hgal_card.symm
        _ = Nat.card φ.range * Nat.card I_M := hindex
    exact Nat.eq_of_mul_eq_mul_right hIM_pos hmul
  have hLM : Lsub ≤ M.toSubfield := by
    rintro x ⟨y, _, rfl⟩; exact y.2
  let _ : Algebra F.toSubfield Lsub := (Subfield.inclusion hFL).toAlgebra
  let eF : F ≃+* F.toSubfield := RingEquiv.refl _
  let eL : L ≃+ Lsub :=
    { toFun := fun x ↦ ⟨(x.1 : Ω), ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, hLM y.2⟩, by
        obtain ⟨z, hzL, hzy⟩ := y.2
        have hz_eq : z = ⟨y.1, hLM y.2⟩ := Subtype.ext hzy
        rwa [← hz_eq]⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ rfl }
  have ⟨hfd, hrank⟩ := semilinear_finrank_eq eF eL fun c x ↦ by
    apply Subtype.ext
    change c • (x.1 : Ω) = (c : Ω) * (x.1 : Ω)
    exact Algebra.smul_def c (x.1 : Ω)
  exact ⟨hfd, hrank.trans hFL_eq_range⟩

lemma valA_pow_in_base_of_inertia_fixes
    (hA : (A.comap (algebraMap (Kv v) (Ωv v))).toSubring =
      (algebraMap (v.adicCompletionIntegers ℚ) (Kv v)).range)
    {p : ℕ} (hp : p.Prime)
    (F : IntermediateField (Kv v) (Ωv v)) [FiniteDimensional (Kv v) F]
    (M : IntermediateField F (Ωv v)) [FiniteDimensional F M] [IsGalois F M]
    (s : Ωv v) (hs_ne : s ≠ 0) (hsF : s ^ p ∈ F) (hsM : s ∈ M)
    (hfix : ∀ σ ∈ (resAut v A hA F M).ker, σ ⟨s, hsM⟩ = ⟨s, hsM⟩) :
    ∃ c : F, c ≠ 0 ∧ A.valuation (s ^ p) = A.valuation (c : Ωv v) ^ p := by
  obtain ⟨πF, hπF_ne, hπF_lt, hπF_gen⟩ := exists_uniformizer_finite_ext v A hA F
  have hπF_ne_val : (πF : Ωv v) ≠ 0 := fun h ↦ hπF_ne (Subtype.ext h)
  have hπF_pos : 0 < A.valuation (πF : Ωv v) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hπF_ne_val)
  have hsp_ne : (⟨s ^ p, hsF⟩ : F) ≠ 0 := by
    intro h0
    exact pow_ne_zero p hs_ne (congrArg Subtype.val h0)
  obtain ⟨k, hk⟩ := hπF_gen ⟨s ^ p, hsF⟩ hsp_ne
  change A.valuation (s ^ p) = A.valuation (πF : Ωv v) ^ k at hk
  by_cases hdvd : (p : ℤ) ∣ k
  · obtain ⟨m, rfl⟩ := hdvd
    refine ⟨πF ^ m, zpow_ne_zero m hπF_ne, ?_⟩
    have hcoe : ((πF ^ m : F) : Ωv v) = (πF : Ωv v) ^ m := map_zpow₀ F.val πF m
    rw [hcoe, map_zpow₀, hk, mul_comm, zpow_mul, zpow_natCast]
  · exfalso
    have hcop_nat : Nat.Coprime p k.natAbs := by
      refine hp.coprime_iff_not_dvd.mpr fun hdiv ↦ hdvd ?_
      exact Int.natCast_dvd.mpr hdiv
    have hcop : IsCoprime (p : ℤ) k := Int.isCoprime_iff_gcd_eq_one.mpr (by
      simpa [Int.gcd] using hcop_nat)
    obtain ⟨r, u, hru⟩ := hcop
    let I_M : Subgroup (M ≃ₐ[F] M) := (resAut v A hA F M).ker
    let L : IntermediateField F M := IntermediateField.fixedField I_M
    let Lsub : Subfield (Ωv v) := (L.map M.val).toSubfield
    have hFL : F.toSubfield ≤ Lsub :=
      fun x hx ↦ ⟨algebraMap F M ⟨x, hx⟩, L.algebraMap_mem ⟨x, hx⟩, rfl⟩
    have hLM : Lsub ≤ M.toSubfield := by
      rintro x ⟨y, _, rfl⟩; exact y.2
    have hLsub_props := finrank_subfield_fixedField_ker_eq_card_range F M (resAut v A hA F M)
    have hsL : s ∈ Lsub := ⟨⟨s, hsM⟩, fun ⟨σ, hσ⟩ ↦ hfix σ hσ, rfl⟩
    let ϖ : Ωv v := s ^ u * (πF : Ωv v) ^ r
    have hϖL : ϖ ∈ Lsub :=
      Lsub.mul_mem (Lsub.zpow_mem hsL u) (Lsub.zpow_mem (hFL πF.2) r)
    have hϖ_ne : ϖ ≠ 0 := mul_ne_zero (zpow_ne_zero u hs_ne) (zpow_ne_zero r hπF_ne_val)
    have hϖ_pow : A.valuation ϖ ^ p = A.valuation (πF : Ωv v) := by
      change A.valuation (s ^ u * (πF : Ωv v) ^ r) ^ p = A.valuation (πF : Ωv v)
      rw [map_mul, map_zpow₀, map_zpow₀, mul_pow, ← zpow_natCast, ← zpow_natCast,
          ← zpow_mul, ← zpow_mul, mul_comm u (p : ℤ), zpow_mul, zpow_natCast,
          ← map_pow, hk, ← zpow_mul, ← zpow_add₀ hπF_pos.ne']
      have hexp : k * u + r * (p : ℤ) = 1 := by linear_combination hru
      rw [hexp, zpow_one]
    have hϖ_val : ∀ (i j : Fin p) (a b : F.toSubfield), a ≠ 0 → b ≠ 0 →
        A.valuation (a : Ωv v) * A.valuation ϖ ^ i.1 =
        A.valuation (b : Ωv v) * A.valuation ϖ ^ j.1 → i = j := by
      intro i j a b ha hb heq
      obtain ⟨ka, hka⟩ := hπF_gen ⟨a.1, a.2⟩ (fun h ↦ ha (Subtype.ext (congrArg Subtype.val h)))
      obtain ⟨kb, hkb⟩ := hπF_gen ⟨b.1, b.2⟩ (fun h ↦ hb (Subtype.ext (congrArg Subtype.val h)))
      have hpow := congrArg (· ^ p) heq
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm i.1 p, pow_mul, hϖ_pow,
          ← pow_mul, mul_comm j.1 p, pow_mul, hϖ_pow,
          hka, hkb, ← zpow_natCast (A.valuation (πF : Ωv v) ^ ka) p,
          ← zpow_natCast (A.valuation (πF : Ωv v) ^ kb) p,
          ← zpow_mul, ← zpow_mul, ← zpow_natCast _ i.1, ← zpow_natCast _ j.1,
          ← zpow_add₀ hπF_pos.ne', ← zpow_add₀ hπF_pos.ne'] at hpow
      have hexp_eq : ka * (p : ℤ) + (i.1 : ℤ) = kb * (p : ℤ) + (j.1 : ℤ) := by
        rcases lt_trichotomy (ka * (p : ℤ) + (i.1 : ℤ)) (kb * (p : ℤ) + (j.1 : ℤ)) with
          hlt | heq' | hgt
        · exfalso
          exact ne_of_gt (zpow_lt_zpow_right_of_lt_one₀ hπF_pos hπF_lt hlt) hpow
        · exact heq'
        · exfalso
          exact ne_of_lt (zpow_lt_zpow_right_of_lt_one₀ hπF_pos hπF_lt hgt) hpow
      have hmod : (i.1 : ℤ) % (p : ℤ) = (j.1 : ℤ) % (p : ℤ) := by
        have h1 := congrArg (· % (p : ℤ)) hexp_eq
        simpa [Int.mul_add_emod_self_right] using h1
      have hi_lt : i.1 < p := i.2
      have hj_lt : j.1 < p := j.2
      have hij : (i.1 : ℤ) = (j.1 : ℤ) := by
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega),
            Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)] at hmod
        exact hmod
      exact Fin.ext (by omega)
    have hres_eq : resField v A M.toSubfield = resField v A Lsub :=
      resField_fixedField_inertia v A hA F M
    have : FiniteDimensional (Kv v) (M.restrictScalars (Kv v)) :=
      finiteDimensional_restrictScalars v F M
    have hfin_kM : Finite (resField v A M.toSubfield) :=
      finite_resField_of_finiteDimensional v A hA (M.restrictScalars (Kv v))
    have hfin_kL : Finite (resField v A Lsub) :=
      Finite.of_injective (Subfield.inclusion (resField_mono v A hLM))
        (fun _ _ h ↦ Subtype.ext
          (congrArg (fun z : resField v A M.toSubfield ↦ (z : IsLocalRing.ResidueField A)) h))
    let _ : Algebra (resField v A F.toSubfield) (resField v A M.toSubfield) :=
      resFieldAlg v A (FM_le v F M)
    let _ : Algebra (resField v A F.toSubfield) (resField v A Lsub) :=
      resFieldAlg v A hFL
    let _ : Algebra F.toSubfield Lsub := (Subfield.inclusion hFL).toAlgebra
    have : FiniteDimensional (resField v A F.toSubfield) (resField v A Lsub) :=
      Module.Finite.of_finite
    have : FiniteDimensional (resField v A F.toSubfield) (resField v A M.toSubfield) :=
      Module.Finite.of_finite
    have : FiniteDimensional F.toSubfield Lsub := hLsub_props.1
    set f := Module.finrank (resField v A F.toSubfield) (resField v A Lsub)
    have hf_pos : 1 ≤ f := Module.finrank_pos
    let bL : Module.Basis (Fin f) (resField v A F.toSubfield) (resField v A Lsub) :=
      Module.finBasis (resField v A F.toSubfield) (resField v A Lsub)
    let uL : Fin f → A := fun j ↦ Classical.choose (bL j).2
    have huL : ∀ j, (uL j : Ωv v) ∈ Lsub := fun j ↦ (Classical.choose_spec (bL j).2).1
    have hu_eq : (fun j : Fin f ↦
        (⟨IsLocalRing.residue A (uL j), ⟨uL j, huL j, rfl⟩⟩ : resField v A Lsub)) = bL := by
      funext j; apply Subtype.ext; exact (Classical.choose_spec (bL j).2).2
    have hu_indep : LinearIndependent (resField v A F.toSubfield)
        (fun j : Fin f ↦ (⟨IsLocalRing.residue A (uL j), ⟨uL j, huL j, rfl⟩⟩ : resField v A Lsub)) := by
      rw [hu_eq]; exact bL.linearIndependent
    have hlift := linearIndependent_lift_ramified v A hFL hϖL hϖ_ne hϖ_val uL huL hu_indep
    have hlower : p * f ≤ Nat.card (resAut v A hA F M).range := by
      have hcard := hlift.fintype_card_le_finrank
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hLsub_props.2] at hcard
      exact hcard
    have hupper_range : Nat.card (resAut v A hA F M).range ≤
        Module.finrank (resField v A F.toSubfield) (resField v A M.toSubfield) := by
      have : Finite (resField v A M.toSubfield →ₐ[resField v A F.toSubfield]
          resField v A M.toSubfield) :=
        Finite.of_injective (fun g ↦ g.toFun) DFunLike.coe_injective
      have h1 : Nat.card (resAut v A hA F M).range ≤
          Nat.card (ResEquiv v A (FM_le v F M)) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      have h2 : Nat.card (ResEquiv v A (FM_le v F M)) ≤
          Nat.card (resField v A M.toSubfield →ₐ[resField v A F.toSubfield]
            resField v A M.toSubfield) :=
        Nat.card_le_card_of_injective AlgEquiv.toAlgHom AlgEquiv.coe_toAlgHom_injective
      exact le_trans (le_trans h1 h2)
        (card_algHom_le_finrank (resField v A F.toSubfield)
          (resField v A M.toSubfield) (resField v A M.toSubfield))
    have hfinrank_kMkL :
        Module.finrank (resField v A F.toSubfield) (resField v A M.toSubfield) = f := by
      let ek : resField v A M.toSubfield ≃ₗ[resField v A F.toSubfield] resField v A Lsub :=
        { toFun := fun x ↦ ⟨x.1, hres_eq ▸ x.2⟩
          invFun := fun x ↦ ⟨x.1, hres_eq.symm ▸ x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact ek.finrank_eq
    have hupper : Nat.card (resAut v A hA F M).range ≤ f := by
      rw [← hfinrank_kMkL]
      exact hupper_range
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith

end ResidueAndRamification

open scoped Classical in
theorem target_H2 :
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
    ∀ (v : HeightOneSpectrum (𝓞 ℚ))
      (A : ValuationSubring (AlgebraicClosure (v.adicCompletion ℚ))),
      (A.comap (algebraMap (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ)))).toSubring =
        (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)).range →
      A.valuation (algebraMap ℚ (AlgebraicClosure (v.adicCompletion ℚ)) E.a₁) ≤ 1 →
      A.valuation (algebraMap ℚ (AlgebraicClosure (v.adicCompletion ℚ)) E.a₂) ≤ 1 →
      A.valuation (algebraMap ℚ (AlgebraicClosure (v.adicCompletion ℚ)) E.a₃) ≤ 1 →
      A.valuation (algebraMap ℚ (AlgebraicClosure (v.adicCompletion ℚ)) E.a₄) ≤ 1 →
      A.valuation (algebraMap ℚ (AlgebraicClosure (v.adicCompletion ℚ)) E.a₆) ≤ 1 →
      A.valuation (algebraMap ℚ (AlgebraicClosure (v.adicCompletion ℚ)) E.Δ) = 1 →
      A.valuation (p : AlgebraicClosure (v.adicCompletion ℚ)) = 1 →
    ∀ (F : IntermediateField (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ))),
      FiniteDimensional (v.adicCompletion ℚ) F →
    ∀ (Q : WeierstrassCurve.Affine.Point (E⁄(AlgebraicClosure (v.adicCompletion ℚ))))
      (s : AlgebraicClosure (v.adicCompletion ℚ)),
      s ≠ 0 → s ^ p ∈ F →
      (∀ τ : Gal(AlgebraicClosure (v.adicCompletion ℚ)/(v.adicCompletion ℚ)),
        τ ∈ F.fixingSubgroup →
        p • (Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom Q - Q) = 0) →
      (∀ τ : Gal(AlgebraicClosure (v.adicCompletion ℚ)/(v.adicCompletion ℚ)),
        τ ∈ F.fixingSubgroup →
        Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom Q = Q → τ s = s) →
      ∃ c : F, c ≠ 0 ∧
        A.valuation (s ^ p) = A.valuation (c : AlgebraicClosure (v.adicCompletion ℚ)) ^ p := by
  intro E _ p hp v A hA ha₁ ha₂ ha₃ ha₄ ha₆ hΔ hvp F hF Q s hs_ne hsF hptors hfix_s
  have : FiniteDimensional (Kv v) F := hF
  let W : WeierstrassCurve.Affine (Ωv v) := E⁄(Ωv v)
  have hWa₁ : A.valuation W.a₁ ≤ 1 := ha₁
  have hWa₂ : A.valuation W.a₂ ≤ 1 := ha₂
  have hWa₃ : A.valuation W.a₃ ≤ 1 := ha₃
  have hWa₄ : A.valuation W.a₄ ≤ 1 := ha₄
  have hWa₆ : A.valuation W.a₆ ≤ 1 := ha₆
  have hWΔ : A.valuation W.Δ = 1 := by
    change A.valuation (E.map (algebraMap ℚ (Ωv v))).Δ = 1
    rw [WeierstrassCurve.map_Δ]
    exact hΔ
  have hmemF_of_fixed :
      (∀ τ : Gal(Ωv v / Kv v), τ ∈ F.fixingSubgroup → τ s = s) →
      ∃ c : F, c ≠ 0 ∧ A.valuation (s ^ p) = A.valuation (c : Ωv v) ^ p := by
    intro hall
    have : IsGalois (Kv v) (Ωv v) := isGalois_Kv_algClosure v
    have hs_in : s ∈ F := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup F]
      intro ⟨τ, hτ⟩
      exact hall τ hτ
    refine ⟨⟨s, hs_in⟩, fun h0 ↦ hs_ne (congrArg Subtype.val h0), ?_⟩
    exact map_pow A.valuation s p
  cases Q with
  | zero =>
    apply hmemF_of_fixed
    intro τ hτ
    exact hfix_s τ hτ rfl
  | some xQ yQ hQ =>
    by_cases hxQ : 1 < A.valuation xQ
    · apply hmemF_of_fixed
      intro τ hτ
      apply hfix_s τ hτ
      have hQ_in : InE1 A W (Affine.Point.some xQ yQ hQ) := hxQ
      have hτQ_in : InE1 A W
          (Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom (Affine.Point.some xQ yQ hQ)) := by
        change 1 < A.valuation (τ xQ)
        rw [valA_map_gal v A hA τ xQ]
        exact hxQ
      have hneg_in : InE1 A W (-(Affine.Point.some xQ yQ hQ)) :=
        (e1_neg A W hWa₁ hWa₂ hWa₃ hWa₄ hWa₆ hQ_in).1
      have hsub_in : InE1 A W
          (Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom (Affine.Point.some xQ yQ hQ) -
            Affine.Point.some xQ yQ hQ) := by
        rw [sub_eq_add_neg]
        exact (e1_add A W hWa₁ hWa₂ hWa₃ hWa₄ hWa₆ hτQ_in hneg_in).1
      have h0 : Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom
          (Affine.Point.some xQ yQ hQ) - Affine.Point.some xQ yQ hQ = 0 :=
        e1_no_p_torsion A W hp hWa₁ hWa₂ hWa₃ hWa₄ hWa₆ hvp hsub_in (hptors τ hτ)
      exact sub_eq_zero.mp h0
    · push Not at hxQ
      have hyQ : A.valuation yQ ≤ 1 :=
        val_le_one_y_of_x A W hWa₁ hWa₂ hWa₃ hWa₄ hWa₆ hQ.1 hxQ
      let K0 : IntermediateField F (Ωv v) := IntermediateField.adjoin F ({s, xQ, yQ} : Set (Ωv v))
      have : Algebra.IsAlgebraic F (Ωv v) := Algebra.IsAlgebraic.tower_top (K := Kv v) F
      have : FiniteDimensional F K0 :=
        IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z
      have : IsGalois F (Ωv v) := isGalois_intermediate_algClosure v F
      let M : IntermediateField F (Ωv v) := IntermediateField.normalClosure F K0 (Ωv v)
      have : FiniteDimensional F M := normalClosure.is_finiteDimensional F K0 (Ωv v)
      have : IsGalois F M := IsGalois.normalClosure F K0 (Ωv v)
      have hK0M : K0 ≤ M := IntermediateField.le_normalClosure K0
      have hsM : s ∈ M := hK0M (IntermediateField.subset_adjoin F _ (by simp))
      have hxM : xQ ∈ M := hK0M (IntermediateField.subset_adjoin F _ (by simp))
      have hyM : yQ ∈ M := hK0M (IntermediateField.subset_adjoin F _ (by simp))
      refine valA_pow_in_base_of_inertia_fixes v A hA hp F M s hs_ne hsF hsM ?_
      intro σ hσ
      have : Normal F (Ωv v) := normal_intermediate_algClosure v F
      let τ : Gal(Ωv v / Kv v) := (σ.liftNormal (Ωv v)).restrictScalars (Kv v)
      have hτF : τ ∈ F.fixingSubgroup := by
        intro a
        change (σ.liftNormal (Ωv v)) (algebraMap F (Ωv v) a) = algebraMap F (Ωv v) a
        exact AlgEquiv.commutes _ a
      have hτ_on_M : ∀ z : M, τ (z : Ωv v) = ((σ z : M) : Ωv v) := fun z ↦
        AlgEquiv.liftNormal_commutes σ (Ωv v) z
      have hxA_mem : xQ ∈ A := (ValuationSubring.valuation_le_one_iff A _).mp hxQ
      have hyA_mem : yQ ∈ A := (ValuationSubring.valuation_le_one_iff A _).mp hyQ
      have hdx : A.valuation (τ xQ - xQ) < 1 := by
        rw [hτ_on_M ⟨xQ, hxM⟩]
        rw [MonoidHom.mem_ker] at hσ
        have happ := resAut_apply_residue v A hA F M σ ⟨xQ, hxA_mem⟩ hxM
        rw [hσ] at happ
        exact (res_eq_iff_val_sub_lt_one v A _ _).mp happ.symm
      have hdy : A.valuation (τ yQ - yQ) < 1 := by
        rw [hτ_on_M ⟨yQ, hyM⟩]
        rw [MonoidHom.mem_ker] at hσ
        have happ := resAut_apply_residue v A hA F M σ ⟨yQ, hyA_mem⟩ hyM
        rw [hσ] at happ
        exact (res_eq_iff_val_sub_lt_one v A _ _).mp happ.symm
      have hsub_in : InE1 A W
          (Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom (Affine.Point.some xQ yQ hQ) -
            Affine.Point.some xQ yQ hQ) :=
        sub_mem_e1_of_inertia A W hWa₁ hWa₂ hWa₃ hWa₄ hWa₆ hWΔ _ hQ hxQ hdx hdy
      have hQ_fix : Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom
          (Affine.Point.some xQ yQ hQ) = Affine.Point.some xQ yQ hQ :=
        sub_eq_zero.mp (e1_no_p_torsion A W hp hWa₁ hWa₂ hWa₃ hWa₄ hWa₆ hvp hsub_in (hptors τ hτF))
      have hs_fix : τ s = s := hfix_s τ hτF hQ_fix
      apply Subtype.ext
      rw [← hτ_on_M ⟨s, hsM⟩]
      exact hs_fix

end OMA.LocalNeronOggShafarevich

/-
# Reduction of finiteness of `Ш(E)[p]` for arbitrary prime `p`

Reduces `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2.H1`
(`∀ E [E.IsElliptic] p, p.Prime → Finite {x : E.tateShafarevich // p • x = 0}`)
to two pure, self-contained elliptic-curve statements (with zero cohomology, zero Selmer
groups, and zero custom definitions):
1. `H1`: Multiplication-by-`p` on `E(ℚ̄)` is surjective and `E[p](ℚ̄)` is finite.
2. `H2`: Good-reduction local unramifiedness of `p`-division points at primes `v ∤ p Δ`.

The `main` theorem proves the entire prime-`p` Kummer descent, Selmer-group finiteness
`F(S, p)` over `F = K(E[p], ζ_p)`, common splitting field, and continuous-cohomology
comparison bridge (generically over any number field `K`, specialised to `ℚ` at the end).

Provenance of reused general-`n` blocks (from merged `weakBSD.R1.H2.R1.H1` by @carterleffen):
- `EllipticCurves` (`Basic`, `FractionalIdeal`, `SIntegers`, `SelmerGroup`) by Michael Stoll
  and contributors (Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0).
- `statements`, `ShaTorsion`, `ShaDescent`, `ShaKummer`, `LocalKummerRestriction`,
  `UnramifiedKummer`, `Dedekind`, `Local`, `DegreeOne`, `ShaBridge` by @carterleffen.
-/

/- ===== begin EllipticCurves/Mathlib/Basic.lean (EllipticCurves @ c4c72f486112) ===== -/
section

/-
# Material for Mathlib

This file collects the general-purpose results developed for `EllipticCurves.WeakMordellWeil`
that have nothing to do with elliptic curves and look like candidates for Mathlib.

* `MonoidHom.ofMapMulMulEqOne`: build a `MonoidHom` from `f 1 = 1` and
  `a * b * c = 1 → f a * f b * f c = 1`.
* `Valuation.map_eval_eq_of_one_lt` and `Valuation.le_one_of_root_monic`: dominance of the
  leading term of a monic polynomial with integral coefficients, and integrality of its roots.
  `Valuation.eq_one_of_mul_eq_one`: a factor of a unit is a unit, provided both factors are
  integral.
* `IsDedekindDomain.HeightOneSpectrum.finite_setOf_valuation_ne_one`,
  `.below` (the prime lying below a prime of an integral extension), `.primesAbove` and its
  finiteness `.primesAbove_finite`,
  `IsDedekindDomain.selmerGroupAbove`, `.valuationOfNeZero_eq_iff`,
  `.dvd_toAdd_valuationOfNeZero`, `.valuationOfNeZeroMod_mk` and
  `.valuationOfNeZeroMod_mk_eq_one_iff`, which turns the Selmer condition into a
  divisibility of valuations; `Set.integer_mono` and `Set.unit_mono`, monotonicity of the
  `S`-integers and `S`-units in `S`. (`Mathlib.RingTheory.DedekindDomain.SelmerGroup` has a
  `TODO` about the `Multiplicative`/`Additive` defeq abuse in `valuationOfNeZeroMod`
  and provides no API for it.)
* `Units.modPow`, the group of `n`-th power classes of units, which
  `Mathlib.RingTheory.DedekindDomain.SelmerGroup` has only as a local notation, together
  with `map`, `congr` and `piEquiv`.
* Division with remainder by a monic polynomial: `Polynomial.Monic.divByMonic_mul_add`,
  `.modByMonic_mul_add`, `modByMonic_mem_degreeLT`, `divByMonic_mem_degreeLT`.
* `isIntegralClosure_int_integralClosure`, `NumberField.finite_classGroup_integralClosure` and
  `NumberField.fg_units_integralClosure`: the class number theorem and the finite generation of
  the unit group for the integral closure of `𝓞 K` in a finite extension of a number field `K`;
  `NumberField.subsingleton_classGroup_integralClosure` and
  `NumberField.finrank_additive_units_integralClosure` transport triviality of the class
  group and the unit rank from `𝓞 L`.
* `AdjoinRoot.discr_powerBasis_eq_discr`, `NumberField.exists_eq_discr_mul_sq`,
  `RingOfIntegers.isPrincipalIdealRing_of_finrank_eq_three_of_abs_discr_le` and
  `RingOfIntegers.finrank_additive_units_of_discr_neg`/`_pos`: the discriminant of the power
  basis of `K[X]/(f)` is `f.discr`; the field discriminant is any integral power-basis
  discriminant divided by a square; a cubic field with `|discr| ≤ 49` has trivial class group
  (Minkowski bound), and the sign of its discriminant determines the unit rank (Dirichlet).
* `AdjoinRoot.norm_mk_eq_resultant`: for monic `g`, the norm of `AdjoinRoot.mk g p` is the
  resultant of `g` and `p`. This links `Polynomial.resultant` to `Algebra.norm`.
* `AdjoinRoot.equivPiFactors`: for nonzero squarefree `f`, `K[X]/(f)` is the product of the
  fields `K[X]/(p)` over the monic irreducible factors `p` of `f`, and the induced
  `AdjoinRoot.modPowEquivPiFactors` on `n`-th power classes of units.
* `Polynomial.discr_X_sub_C_mul`: splitting off a linear factor multiplies the discriminant
  by the square of the evaluation, `((X - C x) * g).discr = g.discr * g.eval x ^ 2`.
* `Matrix.det_blockDiagonal'`, `LinearMap.det_pi'`, `Algebra.norm_prod`, `Algebra.norm_pi`:
  determinants and norms on (dependent) products decompose as products; together with
  `AdjoinRoot.norm_eq_prod_norm_projFactor`, the norm on `K[X]/(f)` as the product of the
  norms on the field factors.
* General helpers extracted from the rank example: `Squarefree.map` (transport along a
  `MulEquiv`), `Polynomial.Monic.irreducible_map_fraction_map_of_irreducible_map`
  (irreducibility over the fraction field via reduction modulo a prime),
  `Polynomial.Factors.coe_eq`, `AdjoinRoot.isIntegralElem_root_of_map`,
  `AdjoinRoot.finrank_eq_natDegree`, and the `IsPrincipalIdealRing (𝓞 ℚ)` instance.
-/

section modPow

/-- The group of `n`-th power classes of units of `α`. This is the group underlying the
Selmer groups of `Mathlib.RingTheory.DedekindDomain.SelmerGroup`, where it only exists
as a local notation. -/
private abbrev Units.modPow (α : Type*) [CommMonoid α] (n : ℕ) : Type _ :=
  αˣ ⧸ (powMonoidHom n : αˣ →* αˣ).range

end modPow

section DedekindDomain

open IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- A nonzero element of the fraction field of a Dedekind domain has trivial valuation at all
but finitely many primes. -/
lemma IsDedekindDomain.HeightOneSpectrum.finite_setOf_valuation_ne_one {x : K} (hx : x ≠ 0) :
    {v : HeightOneSpectrum R | v.valuation K x ≠ 1}.Finite := by
  refine ((Support.finite R x).union (Support.finite R x⁻¹)).subset fun v hv ↦ ?_
  rcases lt_or_gt_of_ne hv with h | h
  · refine .inr ?_
    rw [Support, Set.mem_ofPred_eq, map_inv₀,
      one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))]
    exact h
  · exact .inl h

lemma Set.unit_mono {S T : Set (HeightOneSpectrum R)} (hST : S ⊆ T) : S.unit K ≤ T.unit K :=
  fun _ hx v hv ↦ hx v fun hvS ↦ hv (hST hvS)

/-- Ideal-level divisibility characterization of `Associates.count`: the multiplicity of `v` in
`J` is at least `k` iff `v ^ k` divides `J`. -/
lemma IsDedekindDomain.HeightOneSpectrum.le_count_iff_le {A : Type*} [CommRing A]
    [IsDedekindDomain A] (v : HeightOneSpectrum A) {J : Ideal A} (hJ : J ≠ ⊥) (k : ℕ) :
    k ≤ (Associates.mk v.asIdeal).count (Associates.mk J).factors ↔ J ≤ v.asIdeal ^ k := by
  rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hJ) v.associates_irreducible,
    ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le]

/-- Divisibility characterization of `Associates.count` for a height one prime: the `v`-adic
valuation of `x` is at least `k` iff `x ∈ v ^ k`. -/
lemma IsDedekindDomain.HeightOneSpectrum.le_count_iff {A : Type*} [CommRing A]
    [IsDedekindDomain A] (v : HeightOneSpectrum A) {x : A} (hx : x ≠ 0) (k : ℕ) :
    k ≤ Associates.count (Associates.mk v.asIdeal) (Associates.mk (Ideal.span {x})).factors ↔
      x ∈ v.asIdeal ^ k := by
  rw [v.le_count_iff_le (fun h ↦ hx (Ideal.span_singleton_eq_bot.mp h)) k,
    Ideal.span_singleton_le_iff_mem]

/-- The `Multiplicative ℤ`-valued valuation of a unit is determined by the `ℤᵐ⁰`-valued one. -/
lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq_iff (v : HeightOneSpectrum R)
    (u : Kˣ) (m : Multiplicative ℤ) :
    v.valuationOfNeZero u = m ↔ v.valuation K (u : K) = (m : WithZero (Multiplicative ℤ)) := by
  rw [← WithZero.coe_inj, valuationOfNeZero_eq]

/-- The image of the class of a unit `u` under the `v`-adic valuation mod `n` is the class in
`ZMod n` of the `v`-adic order of `u`. This is the computation rule that
`Mathlib.RingTheory.DedekindDomain.SelmerGroup` lacks; it holds by definition, but the
`Multiplicative`/`Additive` defeq abuse in `valuationOfNeZeroMod` blocks unfolding it by hand. -/
lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk (v : HeightOneSpectrum R)
    (n : ℕ) (u : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk u) =
      Multiplicative.ofAdd ((Multiplicative.toAdd (v.valuationOfNeZero u) : ℤ) : ZMod n) :=
  rfl

/-- The class of a unit `u` in `Units.modPow K n` has trivial image under the `v`-adic valuation
mod `n` exactly when the `v`-adic valuation of `u` is divisible by `n`. -/
lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff
    (v : HeightOneSpectrum R) (n : ℕ) (u : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk u) = 1 ↔
      (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) := by
  rw [valuationOfNeZeroMod_mk, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]

end DedekindDomain

end
/- ===== end EllipticCurves/Mathlib/Basic.lean ===== -/

/- ===== begin EllipticCurves/Mathlib/FractionalIdeal.lean (EllipticCurves @ c4c72f486112) ===== -/
section

/-
# The group of fractional ideals is free abelian on the primes

Let `R` be a Dedekind domain with fraction field `K`. The nonzero fractional ideals of `R` form a
group `(FractionalIdeal R⁰ K)ˣ` (every nonzero fractional ideal is invertible), and unique
factorization says this group is free abelian on the height one primes. Mathlib has all the
valuation bookkeeping (`IsDedekindDomain.HeightOneSpectrum.count` and the factorization lemmas in
`Mathlib.RingTheory.DedekindDomain.Factorization`) but does not package the isomorphism itself;
this file does.

## Main definitions and results

* `FractionalIdeal.factorization`: the isomorphism
  `(FractionalIdeal R⁰ K)ˣ ≃* Multiplicative (HeightOneSpectrum R →₀ ℤ)`, sending a fractional
  ideal to its tuple of valuations.
* `FractionalIdeal.exists_pow_eq`: **`n`-th roots** — a fractional ideal all of whose valuations
  are divisible by `n` is an `n`-th power. This is the key input to the fundamental exact sequence
  of the Selmer group.
* `FractionalIdeal.prod_count`, `count_injective`: a nonzero fractional ideal is the product of
  `v ^ (count v)` over the primes, and is determined by its valuations.

This is general material, candidate for upstreaming to Mathlib.
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors Classical

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

namespace FractionalIdeal

/-
### The kernel of the principal-ideal map

The principal fractional ideal `(x)` is trivial exactly when `x` comes from a unit of `R`. This
identifies `ker toPrincipalIdeal` with the units of `R`, the left end of the ideal class exact
sequence. This part needs `R` to be a domain only.
-/

section PrincipalIdeal

variable [IsDomain R]

lemma spanSingleton_eq_one_iff {x : K} (hx : x ≠ 0) :
    spanSingleton R⁰ x = 1 ↔ ∃ a : Rˣ, algebraMap R K a = x := by
  constructor
  · intro h
    have hinv : spanSingleton R⁰ x⁻¹ = 1 := by rw [← spanSingleton_inv, h, inv_one]
    obtain ⟨a, ha⟩ := (mem_one_iff R⁰).mp (h ▸ mem_spanSingleton_self R⁰ x)
    obtain ⟨b, hb⟩ := (mem_one_iff R⁰).mp (hinv ▸ mem_spanSingleton_self R⁰ x⁻¹)
    have hab : a * b = 1 := IsFractionRing.injective R K (by
      rw [map_mul, ha, hb, mul_inv_cancel₀ hx, map_one])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩
  · rintro ⟨a, rfl⟩
    rw [← coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr a.isUnit, coeIdeal_top]

/-- `toPrincipalIdeal x = 1` exactly when `x` is a unit of `R`: the kernel of the principal-ideal
map is the image of `Rˣ`. -/
lemma toPrincipalIdeal_eq_one_iff (u : Kˣ) :
    toPrincipalIdeal R K u = 1 ↔ ∃ a : Rˣ, Units.map (algebraMap R K : R →* K) a = u := by
  rw [← Units.val_inj, coe_toPrincipalIdeal, Units.val_one, spanSingleton_eq_one_iff u.ne_zero]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, Units.ext ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha]; rfl⟩⟩

/-- `ClassGroup.mk I = 1` exactly when the unit fractional ideal `I` is principal, with the
generator provided as a unit of `K`. Variant of `ClassGroup.mk_eq_one_iff` avoiding
`Submodule.IsPrincipal`. -/
lemma _root_.ClassGroup.mk_eq_one_iff_exists {I : (FractionalIdeal R⁰ K)ˣ} :
    ClassGroup.mk K I = 1 ↔ ∃ x : Kˣ, toPrincipalIdeal R K x = I := by
  rw [ClassGroup.mk_eq_one_iff]
  constructor
  · intro hI
    obtain ⟨x, hx⟩ := hI.principal
    have hx' : (I : FractionalIdeal R⁰ K) = spanSingleton R⁰ x := by
      apply Subtype.coe_injective
      simp only [val_eq_coe, hx, coe_spanSingleton]
    have hx0 : x ≠ 0 := fun h ↦ Units.ne_zero I (by rw [hx', h, spanSingleton_zero])
    exact ⟨Units.mk0 x hx0, by rw [← Units.val_inj, coe_toPrincipalIdeal, hx']; rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨(x : K), by rw [coe_toPrincipalIdeal, coe_spanSingleton]⟩⟩

end PrincipalIdeal

variable [IsDedekindDomain R]

/-- A nonzero fractional ideal is the product `∏ v ^ (count v)` over the height one primes. -/
theorem prod_count {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) :
    ∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ count K v I = I := by
  obtain ⟨a, J, ha, haJ⟩ := exists_eq_spanSingleton_mul I
  simp_rw [fun v ↦ count_well_defined K v hI haJ]
  exact finprod_heightOneSpectrum_factorization hI haJ

/-- The prime `v` as a unit of the group of fractional ideals. -/
private noncomputable def unitOfPrime (v : HeightOneSpectrum R) : (FractionalIdeal R⁰ K)ˣ :=
  Units.mk0 (v.asIdeal : FractionalIdeal R⁰ K) (coeIdeal_ne_zero.mpr v.ne_bot)

@[simp] lemma coe_unitOfPrime (v : HeightOneSpectrum R) :
    ((unitOfPrime v : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) = v.asIdeal := rfl

/-- The finitely-supported tuple of valuations of a unit fractional ideal. -/
private noncomputable def toFinsupp (I : (FractionalIdeal R⁰ K)ˣ) : HeightOneSpectrum R →₀ ℤ :=
  Finsupp.ofSupportFinite (fun v ↦ count K v (I : FractionalIdeal R⁰ K)) (by
    have := finite_factors (I : FractionalIdeal R⁰ K)
    simpa [Function.support, Filter.eventually_cofinite] using this)

@[simp] lemma toFinsupp_apply (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    toFinsupp I v = count K v (I : FractionalIdeal R⁰ K) := rfl

/-- The unit fractional ideal `∏ v ^ (g v)`. -/
private noncomputable def ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) : (FractionalIdeal R⁰ K)ˣ :=
  g.prod (fun v e ↦ unitOfPrime v ^ e)

lemma coe_ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) :
    ((ofFinsupp g : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K)
      = g.prod (fun v e ↦ (v.asIdeal : FractionalIdeal R⁰ K) ^ e) := by
  rw [ofFinsupp, ← Units.coeHom_apply, map_finsuppProd]
  simp [Units.coeHom]

lemma count_ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) (v : HeightOneSpectrum R) :
    count K v ((ofFinsupp g : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) = g v := by
  rw [coe_ofFinsupp, count_finsuppProd]

/-- A unit fractional ideal is determined by its valuations. -/
lemma count_injective {I J : (FractionalIdeal R⁰ K)ˣ}
    (h : ∀ v, count K v (I : FractionalIdeal R⁰ K) = count K v (J : FractionalIdeal R⁰ K)) :
    I = J := by
  apply Units.ext
  rw [← prod_count (Units.ne_zero I), ← prod_count (Units.ne_zero J)]
  exact finprod_congr fun v ↦ by rw [h v]

/-- The `v`-adic valuation of `x : K` is `exp (- count v (x))`: the `count` of the principal
fractional ideal generated by `x` recovers the adic valuation. -/
theorem valuation_eq_exp_neg_count (v : HeightOneSpectrum R) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (- count K v (spanSingleton R⁰ x)) := by
  have key (r : R) (hr : r ≠ 0) : v.valuation K (algebraMap R K r) =
      WithZero.exp (- count K v (spanSingleton R⁰ (algebraMap R K r))) := by
    rw [valuation_of_algebraMap, intValuation_apply, v.intValuationDef_if_neg hr,
      ← coeIdeal_span_singleton, count_coe K v (by simpa using hr)]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx
  have hsa : spanSingleton R⁰ (algebraMap R K a) ≠ 0 := by
    rwa [spanSingleton_ne_zero_iff, ne_eq, _root_.map_eq_zero_iff _ (IsFractionRing.injective R K)]
  have hsb : spanSingleton R⁰ (algebraMap R K (b:R)) ≠ 0 := by
    rwa [spanSingleton_ne_zero_iff, ne_eq, _root_.map_eq_zero_iff _ (IsFractionRing.injective R K)]
  have hcount : count K v (spanSingleton R⁰ (algebraMap R K a / algebraMap R K (b:R))) =
      count K v (spanSingleton R⁰ (algebraMap R K a)) -
        count K v (spanSingleton R⁰ (algebraMap R K (b:R))) := by
    rw [← spanSingleton_div_spanSingleton, div_eq_mul_inv, count_mul K v hsa (inv_ne_zero hsb),
      count_inv, sub_eq_add_neg]
  rw [map_div₀, key a ha0, key (b:R) hb0, hcount, div_eq_mul_inv, ← WithZero.exp_neg,
    ← WithZero.exp_add]
  congr 1
  ring

/-- The `v`-adic order of a unit `x : Kˣ` is `- count v (x)`: the additive form of
`valuation_eq_exp_neg_count`. -/
theorem toAdd_valuationOfNeZero (v : HeightOneSpectrum R) (x : Kˣ) :
    Multiplicative.toAdd (v.valuationOfNeZero x) =
      - count K v (spanSingleton R⁰ (x : K)) := by
  have h : (v.valuationOfNeZero x : WithZero (Multiplicative ℤ)) =
      WithZero.exp (- count K v (spanSingleton R⁰ (x : K))) := by
    rw [HeightOneSpectrum.valuationOfNeZero_eq, valuation_eq_exp_neg_count v x.ne_zero]
  rw [WithZero.exp_eq_coe_ofAdd, WithZero.coe_inj] at h
  rw [h, toAdd_ofAdd]

/-
### The `n`-th root as a homomorphism

On the subgroup of fractional ideals all of whose valuations are divisible by `n`, the `n`-th
root is a genuine group homomorphism (not merely an existence statement): dividing every
valuation by `n` is additive there.
-/

section NthRoot

variable (R K)

/-- The subgroup of fractional ideals whose valuations are all divisible by `n`. -/
private def nDivisible (n : ℕ) : Subgroup (FractionalIdeal R⁰ K)ˣ where
  carrier := {I | ∀ v, (n : ℤ) ∣ count K v (I : FractionalIdeal R⁰ K)}
  one_mem' v := by rw [Units.val_one, count_one]; exact dvd_zero _
  mul_mem' {I J} hI hJ v := by
    rw [Units.val_mul, count_mul K v (Units.ne_zero I) (Units.ne_zero J)]
    exact dvd_add (hI v) (hJ v)
  inv_mem' {I} hI v := by
    rw [Units.val_inv_eq_inv_val, count_inv]; exact (hI v).neg_right

/-- The `n`-th root ideal of `I`: its valuations divided by `n`. -/
private noncomputable def nthRootFun (n : ℕ) (I : (FractionalIdeal R⁰ K)ˣ) : (FractionalIdeal R⁰ K)ˣ :=
  ofFinsupp (Finsupp.mapRange (· / (n:ℤ)) (by simp) (toFinsupp I))

lemma count_nthRootFun (n : ℕ) (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    count K v (nthRootFun R K n I : FractionalIdeal R⁰ K) =
      count K v (I : FractionalIdeal R⁰ K) / n := by
  rw [nthRootFun, count_ofFinsupp, Finsupp.mapRange_apply, toFinsupp_apply]

/-- The `n`-th root as a group homomorphism on the `n`-divisible subgroup. -/
private noncomputable def nthRootHom (n : ℕ) : nDivisible R K n →* (FractionalIdeal R⁰ K)ˣ where
  toFun I := nthRootFun R K n (I : (FractionalIdeal R⁰ K)ˣ)
  map_one' := count_injective fun v ↦ by
    simp only [count_nthRootFun, Subgroup.coe_one, Units.val_one, count_one, Int.zero_ediv]
  map_mul' I J := count_injective fun v ↦ by
    rw [count_nthRootFun, Units.val_mul, count_mul K v (Units.ne_zero _) (Units.ne_zero _),
      count_nthRootFun, count_nthRootFun, Subgroup.coe_mul, Units.val_mul,
      count_mul K v (Units.ne_zero _) (Units.ne_zero _), Int.add_ediv_of_dvd_left (I.2 v)]

variable {R K} in
@[simp] lemma nthRootHom_apply (n : ℕ) (I : nDivisible R K n) :
    nthRootHom R K n I = nthRootFun R K n (I : (FractionalIdeal R⁰ K)ˣ) := rfl

/-- The `n`-th root homomorphism is a genuine `n`-th root. -/
lemma nthRootHom_pow (n : ℕ) (I : nDivisible R K n) :
    (nthRootHom R K n I) ^ n = (I : (FractionalIdeal R⁰ K)ˣ) := by
  apply count_injective
  intro v
  rw [Units.val_pow_eq_pow_val, count_pow, nthRootHom_apply,
    count_nthRootFun, Int.mul_ediv_cancel' (I.2 v)]

end NthRoot

/-
### The `n`-th-root class map and its kernel

For a unit `u : Kˣ` whose principal ideal has all valuations divisible by `n`, the `n`-th root
`𝔞` of `(u)` has a well-defined class in `ClassGroup R`. The class vanishes exactly when `u` is
a unit of `R` times an `n`-th power in `Kˣ` — the exactness of the fundamental sequence
`1 → Rˣ/(Rˣ)ⁿ → K(∅,n) → Cl(R)[n]` at the middle spot, stated here before any quotients are
taken.
-/

section NthRootClass

variable (R K)

/-- The units of `K` whose principal fractional ideal has all valuations divisible by `n`. -/
private def unitsNDivisible (n : ℕ) : Subgroup Kˣ :=
  Subgroup.comap (toPrincipalIdeal R K) (nDivisible R K n)

/-- The restriction of `toPrincipalIdeal` to `unitsNDivisible`, into the `n`-divisible
subgroup. -/
private noncomputable def unitsNDivisibleToNDivisible (n : ℕ) :
    unitsNDivisible R K n →* nDivisible R K n :=
  ((toPrincipalIdeal R K).comp (unitsNDivisible R K n).subtype).codRestrict _ (fun x ↦ x.2)

@[simp] lemma coe_unitsNDivisibleToNDivisible (n : ℕ) (u : unitsNDivisible R K n) :
    (unitsNDivisibleToNDivisible R K n u : (FractionalIdeal R⁰ K)ˣ) =
      toPrincipalIdeal R K (u : Kˣ) := rfl

/-- The `n`-th-root class map: the class of the `n`-th root of the principal ideal `(u)`. -/
private noncomputable def nthRootClass (n : ℕ) : unitsNDivisible R K n →* ClassGroup R :=
  (ClassGroup.mk K).comp ((nthRootHom R K n).comp (unitsNDivisibleToNDivisible R K n))

@[simp]
lemma nthRootClass_apply (n : ℕ) (u : unitsNDivisible R K n) :
    nthRootClass R K n u =
      ClassGroup.mk K (nthRootHom R K n (unitsNDivisibleToNDivisible R K n u)) :=
  rfl

/-- **Exactness of the fundamental sequence at the middle spot**: the `n`-th-root class of `u`
vanishes exactly when `u` is a unit of `R` times an `n`-th power. -/
lemma nthRootClass_eq_one_iff {n : ℕ} (hn : n ≠ 0) (u : unitsNDivisible R K n) :
    nthRootClass R K n u = 1 ↔
      ∃ (a : Rˣ) (w : Kˣ), Units.map (algebraMap R K : R →* K) a * w ^ n = (u : Kˣ) := by
  rw [nthRootClass_apply, ClassGroup.mk_eq_one_iff_exists]
  constructor
  · intro ⟨w, hw⟩
    -- the `n`-th power of the found generator `w` generates `(u)`, so `u / wⁿ` is a unit of `R`
    have hpow : toPrincipalIdeal R K (w ^ n) = toPrincipalIdeal R K (u : Kˣ) := by
      rw [map_pow, hw, nthRootHom_pow, coe_unitsNDivisibleToNDivisible]
    have h1 : toPrincipalIdeal R K ((u : Kˣ) * (w ^ n)⁻¹) = 1 := by
      rw [map_mul, map_inv, hpow, mul_inv_cancel]
    obtain ⟨a, ha⟩ := (toPrincipalIdeal_eq_one_iff _).mp h1
    exact ⟨a, w, by rw [ha]; group⟩
  · intro ⟨a, w, hw⟩
    -- `w` generates the `n`-th root: its valuations are `count (u) / n`
    refine ⟨w, count_injective fun v ↦ ?_⟩
    have hcu : count K v ((toPrincipalIdeal R K (u : Kˣ) : (FractionalIdeal R⁰ K)ˣ) :
        FractionalIdeal R⁰ K) = n * count K v
          ((toPrincipalIdeal R K w : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) := by
      rw [← hw, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
        count_mul K v (Units.ne_zero _) (pow_ne_zero _ (Units.ne_zero _)), count_pow,
        (toPrincipalIdeal_eq_one_iff _).mpr ⟨a, rfl⟩, Units.val_one, count_one, zero_add]
    rw [nthRootHom_apply, count_nthRootFun, coe_unitsNDivisibleToNDivisible, hcu,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hn)]

end NthRootClass

end FractionalIdeal

end
/- ===== end EllipticCurves/Mathlib/FractionalIdeal.lean ===== -/

/- ===== begin EllipticCurves/Mathlib/SIntegers.lean (EllipticCurves @ c4c72f486112) ===== -/
section

/-
# The ring of `S`-integers is a Dedekind domain

Let `R` be a Dedekind domain with fraction field `K` and let `S` be a set of primes of `R`.
`Mathlib.RingTheory.DedekindDomain.SInteger` defines the subalgebra `Set.integer S K` of
`S`-integers, `𝒪_S = {x : K | ∀ v ∉ S, v x ≤ 1} = ⋂_{v ∉ S} R_v`, but proves nothing about its
ring structure. This file develops it. The goal is:

* `𝒪_S` is a Dedekind domain with fraction field `K`;
* its height one primes are exactly the `v ∉ S`, via `v ↦ 𝒪_S ∩ v`;
* its class group is `Cl(R)` modulo the subgroup generated by the classes of the `v ∈ S`.

These are the facts needed in `EllipticCurves.Mathlib.SelmerGroup` to construct the right-hand
map of the fundamental exact sequence, and they reduce the whole exact sequence to the case
`S = ∅`, where the map to the class group is simply `x ↦ [𝔞]` for the ideal with `𝔞 ^ n = (x)`.
They are of independent interest, and Mathlib has none of them.

## A warning

`𝒪_S` is **not** in general a localization of `R`. Localizing at
`M = {r : R | r ≠ 0 ∧ ∀ v ∉ S, v r = 1}` gives a subring of `𝒪_S`, but it can be strictly
smaller: if `Cl(R) ≅ ℤ` is generated by the class of a single prime `v` and `S = {v}`, then
`M = Rˣ`, because no power `v ^ k` with `k ≠ 0` is principal; yet `𝒪_S ⊋ R`, since for any
integral ideal `𝔞` in the class of `v` the fractional ideal `𝔞 * v⁻¹` is principal, generated by
some `x` with `v x < 1` and `w x ≤ 1` for `w ≠ v`. So `𝒪_S` has to be handled as a general
overring of `R`, not as a ring of fractions.

The classical statement in the appropriate generality is that *every* overring of a Dedekind
domain (i.e. every ring between `R` and `K`) is a Dedekind domain. The proofs below use the
`S`-integer description directly (via the denominator-ideal argument in `map_comap_eq`), which
keeps them short; upstreaming to Mathlib might instead aim for the general overring statement.

## Implementation notes

`Set.integer S K` is a `Subalgebra R K`. Since it sits between `R` and `K`, the instance
`Localization.subalgebra.instIsFractionRingSubtypeMemSubalgebra` already makes `K` its fraction
field, so `HeightOneSpectrum`-style valuation theory applies as soon as we know it is a Dedekind
domain.

## Main statements

* `IsDedekindDomain.SInteger.isIntegrallyClosed`: `𝒪_S` is integrally closed.
* `IsDedekindDomain.SInteger.isDedekindDomain`: `𝒪_S` is a Dedekind domain.
* `IsDedekindDomain.SInteger.heightOneSpectrumEquiv`: the primes of `𝒪_S` are the `v ∉ S`, and
  `valuation_heightOneSpectrumEquiv`: the valuations restrict those of `R`.
* `IsDedekindDomain.SInteger.extendedHom_surjective` and `finite_classGroup`: extension of ideals
  `Cl(R) → Cl(𝒪_S)` is surjective, so `Cl(𝒪_S)` is finite whenever `Cl(R)` is.
* `IsDedekindDomain.SInteger.classGroupEquiv`: `Cl(𝒪_S) ≃* Cl(R) ⧸ ⟨[v] : v ∈ S⟩`.

-/

open IsDedekindDomain FractionalIdeal

open scoped nonZeroDivisors Classical

section DenomIdeal

variable {R : Type*} [CommRing R] (K : Type*) [CommRing K] [Algebra R K]

/-- The denominator ideal of `x : K`: the colon ideal `(R : x) = {r : R | r • x ∈ R}`. -/
private abbrev IsDedekindDomain.SInteger.denomIdeal (x : K) : Ideal R := (1 : Submodule R K).colon {x}

lemma IsDedekindDomain.SInteger.mem_denomIdeal_iff {x : K} {r : R} :
    r ∈ denomIdeal K x ↔ ∃ s : R, algebraMap R K r * x = algebraMap R K s := by
  rw [Submodule.mem_colon_singleton, Algebra.smul_def, Submodule.mem_one]
  exact exists_congr fun s ↦ eq_comm

end DenomIdeal

namespace IsDedekindDomain.SInteger

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (S : Set (HeightOneSpectrum R))

lemma toSubring_le_valuationSubring {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (S.integer K).toSubring ≤ (v.valuation K).valuationSubring.toSubring :=
  fun _ hx ↦ hx v hv

/-- The fraction field of the ring of `S`-integers is `K`. This is already an instance, as
`Set.integer S K` is a subalgebra of `K` over `R`. -/
example : IsFractionRing (S.integer K) K := inferInstance

/-- The ring of `S`-integers is integrally closed: it is an intersection of valuation subrings
of `K`, each of which is integrally closed in `K`. -/
private instance isIntegrallyClosed : IsIntegrallyClosed (S.integer K) := by
  rw [isIntegrallyClosed_iff K]
  intro x hx
  refine ⟨⟨x, fun v hv ↦ ?_⟩, rfl⟩
  -- work inside the valuation subring `V` of `v`, which contains `𝒪_S`
  set V := (v.valuation K).valuationSubring with hV
  let _ : Algebra (S.integer K) V :=
    (Subring.inclusion (toSubring_le_valuationSubring K S hv)).toAlgebra
  have _ : IsScalarTower (S.integer K) V K := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K).mp inferInstance (hx.tower_top (A := V))
  rw [← hy]
  exact y.property

/-
### Primes in `S` become the unit ideal

For `v ∈ S` the inverse `v⁻¹` of `v` as a fractional ideal consists of `S`-integers, because an
element `y` with `y * v ⊆ R` can have a pole only at `v`. As `v * v⁻¹ = 1`, the extension of `v`
to `𝒪_S` is therefore the unit ideal. This is the one place where the Dedekind property of `R`
enters, and it is what makes `𝒪_S` bigger than `R`.
-/

/-- A height one prime is not contained in any other one. -/
lemma exists_mem_notMem {v w : HeightOneSpectrum R} (h : w ≠ v) :
    ∃ a ∈ v.asIdeal, a ∉ w.asIdeal := by
  by_contra! hc
  exact h (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hc).symm)

/-- For `v ∈ S`, the fractional ideal `v⁻¹` consists of `S`-integers. -/
lemma mem_integer_of_mem_inv {v : HeightOneSpectrum R} (hv : v ∈ S) {y : K}
    (hy : y ∈ (v.asIdeal : FractionalIdeal R⁰ K)⁻¹) : y ∈ S.integer K := by
  intro w hw
  obtain ⟨a, ha, haw⟩ := exists_mem_notMem (show w ≠ v by rintro rfl; exact hw hv)
  have h1 : y * algebraMap R K a ∈ (1 : FractionalIdeal R⁰ K) :=
    (FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)).mp hy _
      (FractionalIdeal.mem_coeIdeal_of_mem R⁰ ha)
  obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp h1
  have h2 : w.valuation K (y * algebraMap R K a) ≤ 1 := hr ▸ w.valuation_le_one r
  rwa [map_mul, w.valuation_eq_one_iff_notMem.mpr haw, mul_one] at h2

/-- For `v ∈ S`, the extension of `v` to the ring of `S`-integers is the unit ideal. -/
lemma map_asIdeal_eq_top {v : HeightOneSpectrum R} (hv : v ∈ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal = ⊤ := by
  set A := S.integer K with hA
  set M := Ideal.map (algebraMap R A) v.asIdeal with hM
  -- `1 ∈ v * v⁻¹`, as a submodule of `K`
  have h1 : (1 : K) ∈
      (v.asIdeal : FractionalIdeal R⁰ K) * (v.asIdeal : FractionalIdeal R⁰ K)⁻¹ := by
    rw [FractionalIdeal.coe_ideal_mul_inv _ v.ne_bot]
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨1, map_one _⟩
  rw [← FractionalIdeal.mem_coe, FractionalIdeal.coe_mul] at h1
  -- every element of the product that is an `S`-integer lies in `M`
  refine Ideal.eq_top_iff_one M |>.mpr ?_
  suffices H : ∀ x ∈ (v.asIdeal : FractionalIdeal R⁰ K) * (v.asIdeal : FractionalIdeal R⁰ K)⁻¹,
      ∃ hx : x ∈ A, (⟨x, hx⟩ : A) ∈ M by
    obtain ⟨hx, hx'⟩ := H 1 (by rwa [← FractionalIdeal.coe_mul, FractionalIdeal.mem_coe] at h1)
    exact (show (⟨1, hx⟩ : A) = 1 from rfl) ▸ hx'
  intro x hx
  rw [← FractionalIdeal.mem_coe, FractionalIdeal.coe_mul] at hx
  refine Submodule.mul_induction_on hx (fun a ha y hy ↦ ?_) (fun x y hx hy ↦ ?_)
  · obtain ⟨a, ha', rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp
      ((FractionalIdeal.mem_coe (I := (v.asIdeal : FractionalIdeal R⁰ K))).mpr ha)
    have hyA : y ∈ A := mem_integer_of_mem_inv K S hv
      ((FractionalIdeal.mem_coe (I := (v.asIdeal : FractionalIdeal R⁰ K)⁻¹)).mpr hy)
    have haA : algebraMap R K a ∈ A := A.algebraMap_mem a
    refine ⟨mul_mem haA hyA, ?_⟩
    have he : (⟨algebraMap R K a * y, mul_mem haA hyA⟩ : A) = algebraMap R A a * ⟨y, hyA⟩ := rfl
    rw [he]
    exact Ideal.mul_mem_right _ M (Ideal.mem_map_of_mem _ ha')
  · obtain ⟨hx, hx'⟩ := hx
    obtain ⟨hy, hy'⟩ := hy
    exact ⟨add_mem hx hy, add_mem hx' hy'⟩

/-
### Ideals of `𝒪_S` are extended from `R`

Let `I` be an ideal of `𝒪_S` and `J = I ∩ R` its contraction. For `x ∈ I` the denominator ideal
`𝔡 x = {r : R | r * x ∈ R}` is divisible only by primes in `S`, because `x` is `w`-integral for
`w ∉ S`. Hence `𝔡 x * 𝒪_S = ⊤` by `map_asIdeal_eq_top`, so `1 = ∑ dᵢ cᵢ` with `dᵢ ∈ 𝔡 x` and
`cᵢ ∈ 𝒪_S`, and `x = ∑ (dᵢ * x) * cᵢ` exhibits `x` as an element of `J * 𝒪_S`, since
`dᵢ * x ∈ R ∩ I = J`.

Noetherianity is immediate from this: `J` is finitely generated as `R` is Noetherian, hence so
is its extension `I`.
-/

/-- The denominator ideal of an `S`-integer is not contained in any prime off `S`: at such a
prime `x` is integral, so it has a denominator away from the prime. -/
lemma denomIdeal_not_le {x : K} (hx : x ∈ S.integer K) {w : HeightOneSpectrum R} (hw : w ∉ S) :
    ¬ denomIdeal K x ≤ w.asIdeal := by
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w x (hx w hw)
  refine fun hle ↦ d.property (hle ?_)
  rw [mem_denomIdeal_iff]
  exact ⟨n, by rw [mul_comm]; exact hnd⟩

/-- The denominator ideal of any `x : K` is nonzero: a common denominator lies in it. -/
lemma denomIdeal_ne_bot (x : K) : denomIdeal K x ≠ (⊥ : Ideal R) := by
  obtain ⟨⟨a, b, hb⟩, hab⟩ := IsLocalization.surj R⁰ x
  refine fun h0 ↦ nonZeroDivisors.ne_zero hb ?_
  have : b ∈ denomIdeal K x := by rw [mem_denomIdeal_iff]; exact ⟨a, by rw [mul_comm]; exact hab⟩
  simpa [h0] using this

/-- The denominator ideal of an `S`-integer extends to the unit ideal of `𝒪_S`: all its prime
factors lie in `S`, and each of those extends to the unit ideal by `map_asIdeal_eq_top`. -/
lemma map_denomIdeal_eq_top {x : K} (hx : x ∈ S.integer K) :
    Ideal.map (algebraMap R (S.integer K)) (denomIdeal K x) = ⊤ := by
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
  have h𝔭le : denomIdeal K x ≤ M.comap (algebraMap R (S.integer K)) :=
    (Ideal.le_comap_map).trans (Ideal.comap_mono hle)
  have h𝔭ne : M.comap (algebraMap R (S.integer K)) ≠ ⊥ :=
    fun h0 ↦ denomIdeal_ne_bot K x (le_bot_iff.mp (h0 ▸ h𝔭le))
  have hprime : (M.comap (algebraMap R (S.integer K))).IsPrime := hM.isPrime.comap _
  have hwS : (⟨_, hprime, h𝔭ne⟩ : HeightOneSpectrum R) ∈ S :=
    by_contra fun hwn ↦ denomIdeal_not_le K S hx hwn h𝔭le
  have htop := map_asIdeal_eq_top K S hwS
  exact hM.ne_top (top_le_iff.mp (htop.ge.trans Ideal.map_comap_le))

/-- **Every ideal of `𝒪_S` is extended from `R`.** -/
theorem map_comap_eq (I : Ideal (S.integer K)) :
    Ideal.map (algebraMap R (S.integer K)) (I.comap (algebraMap R (S.integer K))) = I := by
  refine le_antisymm Ideal.map_comap_le fun x hx ↦ ?_
  set f := algebraMap R (S.integer K) with hf
  set J' := Ideal.map f (I.comap f) with hJ'
  have coeval (r : R) : ((f r : S.integer K) : K) = algebraMap R K r := by
    rw [IsScalarTower.algebraMap_apply R (S.integer K) K]; rfl
  -- for a denominator `d` of `x`, the product `f d * x` is extended from `R` and lies in `I`
  have key (d : R) (hd : d ∈ denomIdeal K (x : K)) : f d * x ∈ J' := by
    rw [mem_denomIdeal_iff] at hd
    obtain ⟨s, hs⟩ := hd
    have hfx : f d * x = f s := by
      apply Subtype.val_injective
      rw [Subalgebra.coe_mul, coeval d, coeval s, hs]
    rw [hfx]
    exact Ideal.mem_map_of_mem f (show f s ∈ I from hfx ▸ I.mul_mem_left _ hx)
  -- the elements `r` with `r * x ∈ J'` form an ideal containing the extension of `denomIdeal`
  let K' : Ideal (S.integer K) :=
    { carrier := {r | r * x ∈ J'}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by simpa [add_mul] using J'.add_mem ha hb
      smul_mem' := fun c {a} ha ↦ by
        simpa only [smul_eq_mul, Set.mem_ofPred_eq, mul_assoc] using J'.mul_mem_left c ha }
  have hsub : Ideal.map f (denomIdeal K (x : K)) ≤ K' := Ideal.map_le_iff_le_comap.mpr key
  have hmtop : Ideal.map f (denomIdeal K (x : K)) = ⊤ := map_denomIdeal_eq_top K S x.property
  have h1 : (1 : S.integer K) * x ∈ J' := hsub (hmtop.ge Submodule.mem_top)
  simpa using h1

/-
### The Dedekind property
-/

/-- The ring of `S`-integers is Noetherian: every ideal is extended from the Noetherian
ring `R` by `map_comap_eq`. -/
private instance isNoetherianRing : IsNoetherianRing (S.integer K) := by
  refine (isNoetherianRing_iff_ideal_fg _).mpr fun I ↦ ?_
  rw [← map_comap_eq K S I]
  exact Ideal.FG.map (IsNoetherian.noetherian (R := R) (I.comap (algebraMap R (S.integer K))))
    (algebraMap R (S.integer K))

/-- The contraction to `R` of a nonzero prime of `𝒪_S` is a nonzero prime: if it were zero, the
prime would be `map ⊥ = ⊥` by `map_comap_eq`. -/
lemma comap_ne_bot {P : Ideal (S.integer K)} (hP : P ≠ ⊥) :
    P.comap (algebraMap R (S.integer K)) ≠ ⊥ := by
  intro h0
  exact hP (by rw [← map_comap_eq K S P, h0, Ideal.map_bot])

/-- The ring of `S`-integers has Krull dimension at most `1`: the contraction to `R` of a
nonzero prime is maximal, and equalities of ideals lift back through `map_comap_eq`. -/
private instance dimensionLEOne : Ring.DimensionLEOne (S.integer K) := by
  refine ⟨fun {P} hP hPp ↦ ?_⟩
  set f := algebraMap R (S.integer K) with hf
  -- pass to a maximal ideal `M` above `P` and compare contractions in `R`
  obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal hPp.ne_top
  have hcP : P.comap f ≠ ⊥ := comap_ne_bot K S hP
  have hMne : M ≠ ⊥ := fun h ↦ hP (le_bot_iff.mp (h ▸ hPM))
  have hcM : M.comap f ≠ ⊥ := comap_ne_bot K S hMne
  -- both contractions are maximal in `R`, and one contains the other, so they are equal
  have hcPmax : (P.comap f).IsMaximal :=
    Ring.DimensionLEOne.maximalOfPrime hcP (hPp.comap f)
  have hcMprime : (M.comap f).IsPrime := hM.isPrime.comap f
  have heq : P.comap f = M.comap f :=
    hcPmax.eq_of_le hcMprime.ne_top (Ideal.comap_mono hPM)
  -- lift the equality back through `map_comap_eq`
  rwa [← map_comap_eq K S P, heq, map_comap_eq K S M]

/-- **The ring of `S`-integers of a Dedekind domain is a Dedekind domain.** -/
private instance isDedekindDomain : IsDedekindDomain (S.integer K) where

/-
### The height one spectrum

The primes of `𝒪_S` are the primes `v ∉ S`, via `v ↦ 𝒪_S ∩ v`. Under this correspondence the
`v`-adic valuation of `𝒪_S` is the restriction of the `v`-adic valuation of `R`, so the Selmer
group of `𝒪_S` relative to `∅` is the Selmer group of `R` relative to `S`.
-/

/-- For `v ∉ S`, the extension of `v` to `𝒪_S` is a proper ideal: it is contained in the proper
ideal of `S`-integers with `v`-valuation `< 1` (which does not contain `1`). -/
lemma map_asIdeal_ne_top {v : HeightOneSpectrum R} (hv : v ∉ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal ≠ ⊤ := by
  set f := algebraMap R (S.integer K) with hf
  have coeval (r : R) : ((f r : S.integer K) : K) = algebraMap R K r := by
    rw [IsScalarTower.algebraMap_apply R (S.integer K) K]; rfl
  let 𝔪 : Ideal (S.integer K) :=
    { carrier := {x | v.valuation K (x : K) < 1}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        rw [Set.mem_ofPred_eq, Subalgebra.coe_add]
        exact lt_of_le_of_lt ((v.valuation K).map_add _ _) (max_lt ha hb)
      smul_mem' := fun c {a} ha ↦ by
        have hc : v.valuation K (c : K) ≤ 1 := c.property v hv
        rw [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, map_mul]
        calc v.valuation K (c : K) * v.valuation K (a : K)
            ≤ 1 * v.valuation K (a : K) := by gcongr
          _ = v.valuation K (a : K) := one_mul _
          _ < 1 := ha }
  have hle : Ideal.map f v.asIdeal ≤ 𝔪 :=
    Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by
      show v.valuation K ((f a : S.integer K) : K) < 1
      rw [coeval]; exact (v.valuation_lt_one_iff_mem a).mpr ha
  intro htop
  have h1 : v.valuation K ((1 : S.integer K) : K) < 1 := le_trans htop.ge hle Submodule.mem_top
  simp at h1

lemma comap_map_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (Ideal.map (algebraMap R (S.integer K)) v.asIdeal).comap (algebraMap R (S.integer K)) =
      v.asIdeal := by
  set f := algebraMap R (S.integer K) with hf
  refine (v.isMaximal.eq_of_le ?_ Ideal.le_comap_map).symm
  rw [Ne, Ideal.comap_eq_top_iff]
  exact map_asIdeal_ne_top K S hv

lemma isMaximal_map_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (Ideal.map (algebraMap R (S.integer K)) v.asIdeal).IsMaximal := by
  set f := algebraMap R (S.integer K) with hf
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (map_asIdeal_ne_top K S hv)
  have hcle : v.asIdeal ≤ M.comap f := (comap_map_asIdeal K S hv).ge.trans (Ideal.comap_mono hle)
  have hceq : M.comap f = v.asIdeal :=
    (v.isMaximal.eq_of_le (hM.isPrime.comap f).ne_top hcle).symm
  rwa [← map_comap_eq K S M, hceq] at hM

/-- The extension of `v` to `𝒪_S` is a nonzero ideal: `v` is nonzero and the map is injective. -/
lemma map_asIdeal_ne_bot {v : HeightOneSpectrum R} (hv : v ∉ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal ≠ ⊥ := by
  intro h
  refine v.ne_bot ?_
  rw [← comap_map_asIdeal K S hv, h,
    Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective R (S.integer K))]

/-- The prime of `𝒪_S` above a prime `v ∉ S` of `R`: the extension of `v`. -/
private noncomputable def primeOfNotMem {v : HeightOneSpectrum R} (hv : v ∉ S) :
    HeightOneSpectrum (S.integer K) where
  asIdeal := Ideal.map (algebraMap R (S.integer K)) v.asIdeal
  isPrime := (isMaximal_map_asIdeal K S hv).isPrime
  ne_bot := map_asIdeal_ne_bot K S hv

@[simp] lemma primeOfNotMem_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (primeOfNotMem K S hv).asIdeal = Ideal.map (algebraMap R (S.integer K)) v.asIdeal :=
  rfl

/-- The prime of `R` below a prime `P` of `𝒪_S`. -/
private noncomputable def primeBelow (P : HeightOneSpectrum (S.integer K)) : HeightOneSpectrum R where
  asIdeal := P.asIdeal.comap (algebraMap R (S.integer K))
  isPrime := P.isPrime.comap _
  ne_bot := comap_ne_bot K S P.ne_bot

@[simp] lemma primeBelow_asIdeal (P : HeightOneSpectrum (S.integer K)) :
    (primeBelow K S P).asIdeal = P.asIdeal.comap (algebraMap R (S.integer K)) :=
  rfl

lemma primeBelow_notMem (P : HeightOneSpectrum (S.integer K)) : primeBelow K S P ∉ S := by
  intro hv
  have h1 := map_asIdeal_eq_top K S hv
  rw [primeBelow_asIdeal, map_comap_eq] at h1
  exact P.isPrime.ne_top h1

/-- The primes of `𝒪_S` are exactly the primes of `R` not in `S`. -/
private noncomputable def heightOneSpectrumEquiv :
    {v : HeightOneSpectrum R // v ∉ S} ≃ HeightOneSpectrum (S.integer K) where
  toFun v := primeOfNotMem K S v.property
  invFun P := ⟨primeBelow K S P, primeBelow_notMem K S P⟩
  left_inv v := Subtype.ext <| HeightOneSpectrum.ext <| comap_map_asIdeal K S v.property
  right_inv P := HeightOneSpectrum.ext <| map_comap_eq K S P.asIdeal

/-- For `v ∉ S`, the contraction of the extension of `v ^ n` is `v ^ n`: the contraction divides
`v ^ n`, so it is `v ^ j`; extending back gives `Pⱼ = Pₙ`, whence `j = n`. -/
lemma comap_map_pow {v : HeightOneSpectrum R} (hv : v ∉ S) (n : ℕ) :
    (Ideal.map (algebraMap R (S.integer K)) (v.asIdeal ^ n)).comap
        (algebraMap R (S.integer K)) = v.asIdeal ^ n := by
  set f := algebraMap R (S.integer K) with hf
  have hP0 : Ideal.map f v.asIdeal ≠ 0 := map_asIdeal_ne_bot K S hv
  have hPnu : ¬ IsUnit (Ideal.map f v.asIdeal) :=
    fun h ↦ map_asIdeal_ne_top K S hv (Ideal.isUnit_iff.mp h)
  refine le_antisymm ?_ Ideal.le_comap_map
  have hdvd : (Ideal.map f (v.asIdeal ^ n)).comap f ∣ v.asIdeal ^ n :=
    Ideal.dvd_iff_le.mpr Ideal.le_comap_map
  obtain ⟨j, -, hassoc⟩ := (dvd_prime_pow v.prime n).mp hdvd
  rw [associated_iff_eq] at hassoc
  have hmapQ : Ideal.map f ((Ideal.map f (v.asIdeal ^ n)).comap f) =
      Ideal.map f (v.asIdeal ^ n) := map_comap_eq K S _
  rw [hassoc, Ideal.map_pow, Ideal.map_pow] at hmapQ
  rw [hassoc, (pow_inj_of_not_isUnit hPnu hP0).mp hmapQ]

/-- For `v ∉ S`, the `Pᵥ`-adic valuation on `R` (computed in `𝒪_S`) is the `v`-adic valuation:
the two chains of prime powers `v ^ k` and `Pᵥ ^ k` have matching membership. -/
lemma intValuationDef_map {v : HeightOneSpectrum R} (hv : v ∉ S) (a : R) :
    (primeOfNotMem K S hv).intValuationDef (algebraMap R (S.integer K) a) =
      v.intValuationDef a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hfa : algebraMap R (S.integer K) a ≠ 0 := fun h ↦ ha
    (FaithfulSMul.algebraMap_injective R (S.integer K)
      (h.trans (map_zero (algebraMap R (S.integer K))).symm))
  have hmem (k : ℕ) : a ∈ v.asIdeal ^ k ↔
      algebraMap R (S.integer K) a ∈ (primeOfNotMem K S hv).asIdeal ^ k := by
    rw [primeOfNotMem_asIdeal, ← Ideal.map_pow, ← Ideal.mem_comap, comap_map_pow K S hv]
  suffices h : Associates.count (Associates.mk (primeOfNotMem K S hv).asIdeal)
        (Associates.mk (Ideal.span {algebraMap R (S.integer K) a})).factors =
      Associates.count (Associates.mk v.asIdeal) (Associates.mk (Ideal.span {a})).factors by
    rw [v.intValuationDef_if_neg ha, (primeOfNotMem K S hv).intValuationDef_if_neg hfa, h]
  refine Nat.le_antisymm ?_ ?_
  · exact (v.le_count_iff ha _).mpr
      ((hmem _).mpr (((primeOfNotMem K S hv).le_count_iff hfa _).mp le_rfl))
  · exact ((primeOfNotMem K S hv).le_count_iff hfa _).mpr
      ((hmem _).mp ((v.le_count_iff ha _).mp le_rfl))

/-- The valuation of `𝒪_S` at the prime above `v` is the valuation of `R` at `v`. -/
lemma valuation_heightOneSpectrumEquiv (v : {v : HeightOneSpectrum R // v ∉ S}) (x : K) :
    (heightOneSpectrumEquiv K S v).valuation K x = (v : HeightOneSpectrum R).valuation K x := by
  have hR (a : R) : (heightOneSpectrumEquiv K S v).valuation K (algebraMap R K a) =
      (v : HeightOneSpectrum R).valuation K (algebraMap R K a) := by
    have e1 : (heightOneSpectrumEquiv K S v).valuation K (algebraMap R K a) =
        (primeOfNotMem K S v.property).intValuationDef (algebraMap R (S.integer K) a) := by
      rw [IsScalarTower.algebraMap_apply R (S.integer K) K a,
        HeightOneSpectrum.valuation_of_algebraMap]; rfl
    rw [e1, intValuationDef_map K S v.property a, HeightOneSpectrum.valuation_of_algebraMap]; rfl
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  rw [map_div₀, map_div₀, hR a, hR b]

/-
### The class group
-/

/-- `𝒪_S` is torsion-free over `R`, as `R` embeds into it. -/
private instance : Module.IsTorsionFree R (S.integer K) := by
  rw [Module.isTorsionFree_iff_algebraMap_injective]
  exact FaithfulSMul.algebraMap_injective R (S.integer K)

/-- Extension of ideals `Cl(R) → Cl(𝒪_S)` is surjective: every ideal of `𝒪_S` is extended from
`R` (`map_comap_eq`). -/
lemma extendedHom_surjective :
    Function.Surjective (ClassGroup.extendedHom R (S.integer K)) := by
  intro c
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  have hI : (I : Ideal (S.integer K)) ≠ ⊥ := by
    have := I.2; rwa [mem_nonZeroDivisors_iff_ne_zero] at this
  refine ⟨ClassGroup.mk0 ⟨(I : Ideal (S.integer K)).comap (algebraMap R (S.integer K)),
    mem_nonZeroDivisors_iff_ne_zero.mpr (comap_ne_bot K S hI)⟩, ?_⟩
  rw [ClassGroup.extendedHom_mk0]
  exact congrArg _ (Subtype.ext (map_comap_eq K S _))

/-- The class group of `𝒪_S` is finite as soon as that of `R` is, being a quotient of it. -/
private instance finite_classGroup [Finite (ClassGroup R)] : Finite (ClassGroup (S.integer K)) :=
  .of_surjective _ (extendedHom_surjective K S)

end IsDedekindDomain.SInteger

end
/- ===== end EllipticCurves/Mathlib/SIntegers.lean ===== -/

/- ===== begin EllipticCurves/Mathlib/SelmerGroup.lean (EllipticCurves @ c4c72f486112) ===== -/
section

/-
# Finiteness of Selmer groups

Let `R` be a Dedekind domain with fraction field `K`, let `S` be a set of primes of `R` and let
`n` be a positive integer. `Mathlib.RingTheory.DedekindDomain.SelmerGroup` defines the Selmer
group `K(S,n) ≤ Kˣ/(Kˣ)ⁿ` as the classes whose `v`-adic valuation is divisible by `n` for all
`v ∉ S`, and records as a `TODO` both the maps in the fundamental exact sequence and the
finiteness of `K(S,n)`. This file supplies them, and deduces the finiteness of the Selmer group
of a finite étale `K`-algebra, which is what the proof of the Weak Mordell-Weil theorem
(`EllipticCurves.WeakMordellWeil`, Step 7) needs.

## The hypotheses

The finiteness of `K(S,n)` is *not* automatic for a general Dedekind domain: it fails already for
`R = K` a field with `Kˣ` not `n`-divisible-of-finite-index. The fundamental exact sequence
```
1 → 𝒪_S(K)ˣ / (𝒪_S(K)ˣ)ⁿ → K(S,n) → Cl_S(R)[n] → 1
```
shows that the two things one needs are

* the `S`-unit group `Set.unit S K` is finitely generated, and
* the `S`-class group `Cl_S(R)` is finite.

Each of these follows from the corresponding statement for `S = ∅` together with `S` being finite:
`Cl_S(R)` is by construction a quotient of `Cl(R)`, and `𝒪_S(K)ˣ` is an extension of a subgroup
of the free abelian group `ℤ^S` by `Rˣ`. So the weakest reasonable hypotheses, and the ones used
below, are

* `[Finite (ClassGroup R)]`,
* `[Group.FG Rˣ]`,
* `S.Finite`, and
* `[NeZero n]`.

For `R` the ring of integers of a number field, the first is the class number theorem
(`Fintype (ClassGroup (𝓞 K))`) and the second is Dirichlet's unit theorem
(`Monoid.FG (𝓞 K)ˣ`), both in Mathlib; see the section `NumberField` at the end. Nothing here
needs `R` to be of *arithmetic* type beyond these two properties, and in particular the results
apply verbatim to the ring of integers of a function field.

Note that `[NeZero n]` cannot be dropped: `K(S,0) = Kˣ`.

## Implementation

The `S`-class group is realized as `ClassGroup (S.integer K)`, the class group of the ring
`𝒪_S = Set.integer S K` of `S`-integers, which `EllipticCurves.Mathlib.SIntegers` shows to be a
Dedekind domain
with fraction field `K`, height one spectrum `{v | v ∉ S}` (valuation-compatibly) and finite
class group whenever `Cl(R)` is finite. Via this dictionary the Selmer condition on a class
`u(Kˣ)ⁿ ∈ K(S,n)` says exactly that the principal fractional ideal `(u)` of `𝒪_S` has all its
valuations divisible by `n` (`mem_selmerGroup_iff_unitsNDivisible`), so the `n`-th-root class
map of `EllipticCurves.Mathlib.FractionalIdeal` (`FractionalIdeal.nthRootClass`, built from the
isomorphism of
the group of fractional ideals with the free abelian group on the primes) descends to the
right-hand map `toSClassGroup : K(S,n) →* Cl(𝒪_S)` of the fundamental exact sequence.

Note that `toSClassGroup` is *not* surjective onto `Cl(𝒪_S)` in general: its image is the
`n`-torsion subgroup (`range_toSClassGroup`), as the sequence above says.

## Main definitions

* `IsDedekindDomain.sUnitValuation`: the tuple of `v`-adic valuations of an `S`-unit,
  for `v ∈ S`.
* `IsDedekindDomain.sUnitToSelmer` and `IsDedekindDomain.sUnitModPowToSelmer`: the left-hand map
  of the fundamental exact sequence.
* `IsDedekindDomain.toSClassGroup`: the right-hand map of the fundamental exact sequence.
* `IsDedekindDomain.selmerGroupPi` and `IsDedekindDomain.selmerGroupOfEquiv`: the Selmer group of
  a finite étale algebra, presented through a decomposition into fields.

## Main statements

* `IsDedekindDomain.fg_sUnit`: finite generation of the `S`-unit group, and `finrank_sUnit`:
  its rank is `rank Rˣ + |S|` when moreover the class group of `R` is finite.
* `IsDedekindDomain.ker_toSClassGroup`: exactness of the fundamental sequence in the middle.
* `IsDedekindDomain.range_toSClassGroup`: exactness on the right; the image is the `n`-torsion
  of the class group.
* `IsDedekindDomain.finite_selmerGroup`: **the main result**, `K(S,n)` is finite.
* `IsDedekindDomain.finite_selmerGroupOfEquiv`: the Selmer group of a finite étale algebra is
  finite.
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FractionalIdeal

open scoped nonZeroDivisors

/-
### Quotients of finitely generated commutative groups
-/

/-- A commutative group is finitely generated iff it is finitely generated as a `ℤ`-module. -/
theorem Module.finite_int_additive (G : Type*) [CommGroup G] [Group.FG G] :
    Module.Finite ℤ (Additive G) :=
  Module.Finite.iff_addGroup_fg.mpr (AddGroup.fg_iff_mul_fg.mpr ‹_›)

/-- A commutative group that is finitely generated as a `ℤ`-module is finitely generated as a
group; converse direction of `Module.finite_int_additive`. -/
theorem Group.fg_of_module_finite_int {G : Type*} [CommGroup G]
    (h : Module.Finite ℤ (Additive G)) : Group.FG G :=
  AddGroup.fg_iff_mul_fg.mp (Module.Finite.iff_addGroup_fg.mp h)

/-- A subgroup of a finitely generated commutative group is finitely generated, as `ℤ` is a
Noetherian ring. (The proof passes through `Additive G`, so `to_additive` cannot translate it;
an additive version would have to be stated by hand.) -/
theorem Subgroup.fg_of_commGroup_fg {G : Type*} [CommGroup G] [Group.FG G] (H : Subgroup G) :
    Group.FG H :=
  have : Module.Finite ℤ (Additive G) := Module.finite_int_additive G
  Group.fg_of_module_finite_int <| Module.Finite.iff_fg.mpr <|
    IsNoetherian.noetherian (R := ℤ) (AddSubgroup.toIntSubmodule H.toAddSubgroup)

/-- An extension of finitely generated groups is finitely generated: if the kernel and the range
of `φ : G →* H` are finitely generated, then so is `G`. Generators: preimages of generators of
the range together with generators of the kernel. -/
theorem Group.fg_of_fg_ker_of_fg_range {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (hker : Group.FG φ.ker) (hrange : Group.FG φ.range) : Group.FG G := by
  obtain ⟨T, hT, hTfin⟩ := Group.fg_iff.mp hrange
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.mp hker
  set σ : φ.range → G := Function.surjInv φ.rangeRestrict_surjective with hσ
  set U : Set G := σ '' T ∪ (φ.ker.subtype '' S) with hU
  refine Group.fg_iff.mpr ⟨U, ?_, (hTfin.image σ).union (hSfin.image _)⟩
  -- the kernel is contained in the closure of `U`
  have hkerle : φ.ker ≤ Subgroup.closure U := by
    calc φ.ker = (⊤ : Subgroup φ.ker).map φ.ker.subtype := by
          rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
      _ = (Subgroup.closure S).map φ.ker.subtype := by rw [hS]
      _ = Subgroup.closure (φ.ker.subtype '' S) := MonoidHom.map_closure ..
      _ ≤ Subgroup.closure U := Subgroup.closure_mono Set.subset_union_right
  -- the closure of `U` surjects onto the range
  have hmap : (Subgroup.closure U).map φ.rangeRestrict = ⊤ := by
    rw [eq_top_iff, ← hT]
    refine (Subgroup.closure_mono ?_).trans_eq (MonoidHom.map_closure ..).symm
    intro t ht
    exact ⟨σ t, Set.mem_union_left _ ⟨t, ht, rfl⟩, Function.surjInv_eq _ t⟩
  -- conclude via `comap_map_eq`
  have h := Subgroup.comap_map_eq φ.rangeRestrict (Subgroup.closure U)
  rw [hmap, Subgroup.comap_top, MonoidHom.ker_rangeRestrict,
    sup_eq_left.mpr hkerle] at h
  exact h.symm

/-- A finitely generated commutative group of finite exponent is finite. -/
theorem CommGroup.finite_of_fg_of_pow_eq_one {G : Type*} [CommGroup G] [Group.FG G] (n : ℕ)
    [NeZero n] (hn : ∀ x : G, x ^ n = 1) : Finite G := by
  let _ : Module (ZMod n) (Additive G) := AddCommGroup.zmodModule (n := n) hn
  have h₁ : Module.Finite ℤ (Additive G) :=
    Module.Finite.iff_addGroup_fg.mpr (by rwa [AddGroup.fg_iff_mul_fg])
  have h₂ : Module.Finite (ZMod n) (Additive G) :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod n) (Additive G)
  have := Module.finite_of_finite (ZMod n) (M := Additive G)
  exact Finite.of_equiv _ (Additive.toMul (α := G))

/-- The group of `n`-th power classes of a finitely generated commutative group is finite. -/
theorem CommGroup.finite_modPow {G : Type*} [CommGroup G] [Group.FG G] (n : ℕ) [NeZero n] :
    Finite (G ⧸ (powMonoidHom n : G →* G).range) := by
  have : Group.FG (G ⧸ (powMonoidHom n : G →* G).range) :=
    Group.fg_of_surjective (QuotientGroup.mk'_surjective _)
  refine finite_of_fg_of_pow_eq_one n fun x ↦ ?_
  induction x using QuotientGroup.induction_on with
  | H g => exact (QuotientGroup.eq_one_iff _).mpr ⟨g, rfl⟩

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

/-
### `S`-units

`Set.unit S K` is the subgroup of `x : Kˣ` with `v x = 1` for all `v ∉ S`. Sending `x` to its
tuple of valuations at the primes *in* `S` gives a homomorphism to `ℤ^S` whose kernel is the
group of `∅`-units, i.e. `Rˣ`. When `S` is finite this exhibits `Set.unit S K` as an extension
of a subgroup of a free abelian group of finite rank by `Rˣ`.
-/

variable (S : Set (HeightOneSpectrum R))

/-- The tuple of `v`-adic valuations of an `S`-unit at the primes `v ∈ S`. -/
private noncomputable def sUnitValuation : S.unit K →* (S → Multiplicative ℤ) where
  toFun x v := (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ)
  map_one' := funext fun _ ↦ map_one _
  map_mul' x y := by simp only [Subgroup.coe_mul, map_mul]; rfl

@[simp]
lemma sUnitValuation_apply (x : S.unit K) (v : S) :
    sUnitValuation K S x v = (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ) :=
  rfl

/-- The kernel of `sUnitValuation` consists of the `∅`-units, i.e. of the units of `R`. -/
theorem ker_sUnitValuation :
    (sUnitValuation K S).ker =
      ((∅ : Set (HeightOneSpectrum R)).unit K).subgroupOf (S.unit K) := by
  ext x
  simp only [MonoidHom.mem_ker, funext_iff, Pi.one_apply, sUnitValuation_apply,
    Subgroup.mem_subgroupOf]
  refine ⟨fun hx v _ ↦ ?_, fun hx v ↦ ?_⟩
  · by_cases hv : v ∈ S
    · simpa using (v.valuationOfNeZero_eq_iff (x : Kˣ) 1).mp (hx ⟨v, hv⟩)
    · exact x.property v hv
  · exact (v.1.valuationOfNeZero_eq_iff (x : Kˣ) 1).mpr (by
      simpa using hx v.1 (Set.notMem_empty _))

variable (R) in
/-- The `∅`-units of `K` are the units of `R`. -/
private noncomputable def unitsEquivEmptyUnit : Rˣ ≃* (∅ : Set (HeightOneSpectrum R)).unit K :=
  let e₁ : R ≃ₐ[R] (⊥ : Subalgebra R K) :=
    (Algebra.botEquivOfInjective (IsFractionRing.injective R K)).symm
  let e₂ : (⊥ : Subalgebra R K) ≃ₐ[R] (∅ : Set (HeightOneSpectrum R)).integer K :=
    Subalgebra.equivOfEq _ _ (IsDedekindDomain.integer_empty R K).symm
  (Units.mapEquiv (e₁.trans e₂).toRingEquiv.toMulEquiv).trans (Set.unitEquivUnitsInteger _ K).symm

/-- **Dirichlet's `S`-unit theorem**, weak form: if `Rˣ` is finitely generated and `S` is finite,
then the group of `S`-units is finitely generated.

The map `sUnitValuation` has finitely generated image (a subgroup of the free abelian group
`ℤ^S` of finite rank) and kernel isomorphic to `Rˣ` (`ker_sUnitValuation`,
`unitsEquivEmptyUnit`), and an extension of a finitely generated group by a finitely generated
group is finitely generated. -/
theorem fg_sUnit [Group.FG Rˣ] (hS : S.Finite) : Group.FG (S.unit K) := by
  have : Finite S := hS.to_subtype
  refine Group.fg_of_fg_ker_of_fg_range (sUnitValuation K S) ?_ (Subgroup.fg_of_commGroup_fg _)
  rw [ker_sUnitValuation]
  have : Group.FG ((∅ : Set (HeightOneSpectrum R)).unit K) :=
    Group.fg_of_surjective (f := (unitsEquivEmptyUnit R K).toMonoidHom)
      (unitsEquivEmptyUnit R K).surjective
  have hle : (∅ : Set (HeightOneSpectrum R)).unit K ≤ S.unit K := Set.unit_mono S.empty_subset
  exact Group.fg_of_surjective
    (f := (Subgroup.subgroupOfEquivOfLe hle).symm.toMonoidHom)
    (Subgroup.subgroupOfEquivOfLe hle).symm.surjective

/-
### The fundamental exact sequence
-/

variable (S : Set (HeightOneSpectrum R)) (n : ℕ)

/-- The class of an `S`-unit lies in the Selmer group `K(S,n)`. -/
private noncomputable def sUnitToSelmer : S.unit K →* selmerGroup (K := K) (S := S) (n := n) where
  toFun x := ⟨QuotientGroup.mk (x : Kˣ), fun v hv ↦ by
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
    have : v.valuationOfNeZero (x : Kˣ) = 1 :=
      (v.valuationOfNeZero_eq_iff (x : Kˣ) 1).mpr (by rw [x.property v hv, WithZero.coe_one])
    simp [this]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The left-hand map of the fundamental exact sequence: an `S`-unit modulo `n`-th powers of
`S`-units maps to the Selmer group `K(S,n)`. -/
private noncomputable def sUnitModPowToSelmer :
    (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) →*
      selmerGroup (K := K) (S := S) (n := n) :=
  QuotientGroup.lift _ (sUnitToSelmer K S n) <| by
    rintro _ ⟨x, rfl⟩
    refine Subtype.ext ?_
    exact (QuotientGroup.eq_one_iff _).mpr ⟨(x : Kˣ), rfl⟩

@[simp]
lemma range_sUnitModPowToSelmer :
    (sUnitModPowToSelmer K S n).range = (sUnitToSelmer K S n).range := by
  ext
  exact ⟨by rintro ⟨y, rfl⟩; induction y using QuotientGroup.induction_on with
    | H y => exact ⟨y, rfl⟩, fun ⟨y, hy⟩ ↦ ⟨QuotientGroup.mk y, hy⟩⟩

/-- Transport of the integer-valued valuation along the spectrum correspondence between the
primes of `R` off `S` and the primes of `𝒪_S`. -/
lemma SInteger.valuationOfNeZero_heightOneSpectrumEquiv (v : {v : HeightOneSpectrum R // v ∉ S})
    (u : Kˣ) : (SInteger.heightOneSpectrumEquiv K S v).valuationOfNeZero u
      = (v : HeightOneSpectrum R).valuationOfNeZero u := by
  rw [← WithZero.coe_inj,
    show ((_ : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = _ from
      HeightOneSpectrum.valuationOfNeZero_eq _ u, HeightOneSpectrum.valuationOfNeZero_eq,
    SInteger.valuation_heightOneSpectrumEquiv K S v (u : K)]

/-- The class of `u` lies in the Selmer group `K(S,n)` exactly when
the principal fractional ideal `(u)` of the `S`-integers is `n`-divisible. -/
lemma mem_selmerGroup_iff_unitsNDivisible (u : Kˣ) :
    (QuotientGroup.mk u : Units.modPow K n) ∈ selmerGroup (R := R) (K := K) (S := S) (n := n) ↔
      u ∈ unitsNDivisible (S.integer K) K n := by
  have lhs : (QuotientGroup.mk u : Units.modPow K n) ∈
        selmerGroup (R := R) (K := K) (S := S) (n := n) ↔
      ∀ v ∉ S, (n : ℤ) ∣ Multiplicative.toAdd
        ((v : HeightOneSpectrum R).valuationOfNeZero u) :=
    forall₂_congr fun v _ ↦ HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff v n u
  have rhs : u ∈ unitsNDivisible (S.integer K) K n ↔
      ∀ w : HeightOneSpectrum (S.integer K),
        (n : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
    refine forall_congr' fun w ↦ ?_
    rw [toAdd_valuationOfNeZero, Int.dvd_neg]
    show (n : ℤ) ∣ count K w ((toPrincipalIdeal (S.integer K) K u :
      (FractionalIdeal (S.integer K)⁰ K)ˣ) : FractionalIdeal (S.integer K)⁰ K) ↔ _
    rw [coe_toPrincipalIdeal]
  rw [lhs, rhs]
  constructor
  · intro h w
    rw [show w = SInteger.heightOneSpectrumEquiv K S
        ((SInteger.heightOneSpectrumEquiv K S).symm w) from
        ((SInteger.heightOneSpectrumEquiv K S).apply_symm_apply w).symm,
      SInteger.valuationOfNeZero_heightOneSpectrumEquiv]
    exact h _ ((SInteger.heightOneSpectrumEquiv K S).symm w).property
  · intro h v hv
    have := h (SInteger.heightOneSpectrumEquiv K S ⟨v, hv⟩)
    rwa [SInteger.valuationOfNeZero_heightOneSpectrumEquiv] at this

/-- The surjection from the `n`-divisible units onto the Selmer group. -/
private noncomputable def selmerGroupFromUnits :
    unitsNDivisible (S.integer K) K n →* selmerGroup (R := R) (K := K) (S := S) (n := n) :=
  ((QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range).comp
    (unitsNDivisible (S.integer K) K n).subtype).codRestrict _
      (fun u ↦ (mem_selmerGroup_iff_unitsNDivisible K S n (u : Kˣ)).mpr u.2)

lemma selmerGroupFromUnits_surjective :
    Function.Surjective (selmerGroupFromUnits K S n) := by
  intro ⟨c, hc⟩
  induction c using QuotientGroup.induction_on with
  | H u =>
    exact ⟨⟨u, (mem_selmerGroup_iff_unitsNDivisible K S n u).mp hc⟩, rfl⟩

/-- The kernel of `selmerGroupFromUnits` is contained in that of the `n`-th-root class map:
an `n`-th power has principal `n`-th root. -/
lemma ker_selmerGroupFromUnits_le [NeZero n] :
    (selmerGroupFromUnits K S n).ker ≤ (nthRootClass (S.integer K) K n).ker := by
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  have : (QuotientGroup.mk (u : Kˣ) : Units.modPow K n) = 1 := congrArg Subtype.val hu
  obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff _).mp this
  exact (nthRootClass_eq_one_iff _ _ (NeZero.ne n) u).mpr ⟨1, w, by
    rw [map_one, one_mul]; exact hw⟩

/-- The right-hand map of the fundamental exact sequence: a Selmer class is sent to the ideal
class of the `n`-th root of the principal ideal `(u)` of any representative `u`, in the class
group of the ring of `S`-integers. Obtained by descending `FractionalIdeal.nthRootClass` along
`selmerGroupFromUnits`. -/
private noncomputable def toSClassGroup [NeZero n] :
    selmerGroup (R := R) (K := K) (S := S) (n := n) →* ClassGroup (S.integer K) :=
  (QuotientGroup.lift _ (nthRootClass (S.integer K) K n)
      (ker_selmerGroupFromUnits_le K S n)).comp
    (QuotientGroup.quotientKerEquivOfSurjective _
      (selmerGroupFromUnits_surjective K S n)).symm.toMonoidHom

lemma toSClassGroup_selmerGroupFromUnits [NeZero n] (u : unitsNDivisible (S.integer K) K n) :
    toSClassGroup K S n (selmerGroupFromUnits K S n u) =
      nthRootClass (S.integer K) K n u := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective _
      (selmerGroupFromUnits_surjective K S n)).symm (selmerGroupFromUnits K S n u) =
        QuotientGroup.mk u := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  rw [toSClassGroup, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h, QuotientGroup.lift_mk']

lemma coe_unitEquivUnitsInteger_symm (a : (S.integer K)ˣ) :
    ((S.unitEquivUnitsInteger K).symm a : Kˣ) =
      Units.map (algebraMap (S.integer K) K : S.integer K →* K) a := by
  apply Units.ext
  rw [Set.unitEquivUnitsInteger_symm_apply_coe]
  rfl

/-- Exactness of the fundamental exact sequence in the middle: a Selmer class has trivial
`n`-th-root ideal class exactly when it is represented by an `S`-unit. -/
theorem ker_toSClassGroup [NeZero n] :
    (toSClassGroup K S n).ker = (sUnitToSelmer K S n).range := by
  ext x
  obtain ⟨u, rfl⟩ := selmerGroupFromUnits_surjective K S n x
  rw [MonoidHom.mem_ker, toSClassGroup_selmerGroupFromUnits,
    nthRootClass_eq_one_iff _ _ (NeZero.ne n)]
  constructor
  · intro ⟨a, w, hw⟩
    refine ⟨(S.unitEquivUnitsInteger K).symm a, Subtype.ext ?_⟩
    show (QuotientGroup.mk _ : Units.modPow K n) = QuotientGroup.mk (u : Kˣ)
    have hwn : (QuotientGroup.mk (w ^ n) : Units.modPow K n) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨w, rfl⟩
    rw [coe_unitEquivUnitsInteger_symm, ← hw, QuotientGroup.mk_mul, hwn]
    exact (mul_one _).symm
  · intro ⟨s, hs⟩
    have hcoe : (QuotientGroup.mk (s : Kˣ) : Units.modPow K n) = QuotientGroup.mk (u : Kˣ) :=
      congrArg Subtype.val hs
    obtain ⟨w, hw⟩ := QuotientGroup.eq.mp hcoe
    refine ⟨S.unitEquivUnitsInteger K s, w, ?_⟩
    have hmap : Units.map (algebraMap (S.integer K) K : S.integer K →* K)
        (S.unitEquivUnitsInteger K s) = (s : Kˣ) := by
      rw [← coe_unitEquivUnitsInteger_symm, MulEquiv.symm_apply_apply]
    rw [powMonoidHom_apply] at hw
    rw [hmap, hw]
    group

/-
### Finiteness
-/

variable (R) in
/-- **The Selmer group `K(S,n)` is finite**, provided that the class group of `R` is finite, that
`Rˣ` is finitely generated, that `S` is finite and that `n ≠ 0`.

The image of `sUnitModPowToSelmer` is finite, since its source is the quotient of a finitely
generated commutative group (`fg_sUnit`) by its `n`-th powers (`CommGroup.finite_modPow`).
By `ker_toSClassGroup` that image is the kernel of `toSClassGroup`, whose target
`ClassGroup (S.integer K)` is finite by `SInteger.finite_classGroup`. -/
theorem finite_selmerGroup [Finite (ClassGroup R)] [Group.FG Rˣ] (hS : S.Finite) [NeZero n] :
    Finite (selmerGroup (K := K) (S := S) (n := n)) := by
  have := fg_sUnit K S hS
  have hker : Finite (toSClassGroup K S n).ker := by
    rw [ker_toSClassGroup, ← range_sUnitModPowToSelmer]
    have := CommGroup.finite_modPow (G := S.unit K) n
    exact Finite.Set.finite_range _
  have hquot : Finite (selmerGroup (K := K) (S := S) (n := n) ⧸ (toSClassGroup K S n).ker) :=
    .of_injective _ (QuotientGroup.kerLift_injective (toSClassGroup K S n))
  exact Finite.of_subgroup_quotient (toSClassGroup K S n).ker

/-
### Number fields

For the ring of integers of a number field both hypotheses are theorems of Mathlib, so the
finiteness of `K(S,n)` holds for every finite `S` and every `n ≠ 0`.
-/

section NumberField

open NumberField

variable (F : Type*) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ)

/-- **Dirichlet's unit theorem**, `Group.FG` version: the unit group of the ring of integers of
a number field is finitely generated. -/
private instance instGroupFGUnitsRingOfIntegers : Group.FG (𝓞 F)ˣ :=
  Group.fg_iff_monoid_fg.mpr inferInstance

/-- The Selmer group `K(S,n)` of a number field is finite for `S` finite and `n ≠ 0`. -/
theorem finite_selmerGroup_of_numberField [NeZero n] (hS : S.Finite) :
    Finite (selmerGroup (K := F) (S := S) (n := n)) :=
  finite_selmerGroup (𝓞 F) F S n hS

end NumberField

end IsDedekindDomain

end
/- ===== end EllipticCurves/Mathlib/SelmerGroup.lean ===== -/

/- ===== glue (written for this file) ===== -/

/-- The base change of an elliptic curve is elliptic. Mathlib states this for `W.map f`;
`W.baseChange A` is `W.map (algebraMap R A)` by definition. -/
private instance WeierstrassCurve.isElliptic_baseChange_of_isElliptic {R : Type*} {A : Type*}
    [CommRing R] [CommRing A] [Algebra R A] (W : WeierstrassCurve R) [W.IsElliptic] :
    (W.baseChange A).IsElliptic :=
  inferInstanceAs (W.map (algebraMap R A)).IsElliptic

/- ===== begin statements/wp-birch-and-swinnerton-dyer-conjecture.lean (local BSD library) ===== -/
section

/-
# Birch and Swinnerton-Dyer conjecture

Source: https://en.wikipedia.org/wiki/Birch_and_Swinnerton-Dyer_conjecture
Credit: @carterleffen

We use the strong form for elliptic curves over number fields from the introduction.
The displayed formula in the article is its specialization to the rationals.
For a general number field we use the relative height and discriminant conventions of
Dokchitser and Dokchitser, Ann. of Math. 172 (2010), Conjecture 2.1.

The period, Tamagawa factors and height pairing are adapted from google-deepmind/formal-conjectures
at 9097e2f90e66, copyright 2026 The Formal Conjectures Authors and The Tau Ceti contributors,
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

namespace OMA.S_wp_birch_and_swinnerton_dyer_conjecture

open WeierstrassCurve NumberField IsDedekindDomain
open scoped Classical

noncomputable section

variable {K : Type*} [Field K]

/-- A global 1-cocycle becomes a coboundary with coefficients in the geometric points
over the completion V. The compatibility equation expresses restriction of a local
Galois automorphism along the chosen embedding of algebraic closures. -/
private def locallyTrivial (E : Affine K)
    (c : Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K)))
    (V : Type*) [Field V] [Algebra K V] : Prop :=
  ∀ j : AlgebraicClosure K →ₐ[K] AlgebraicClosure V,
    ∃ P : Affine.Point (E⁄(AlgebraicClosure V)),
      ∀ (τ : Field.absoluteGaloisGroup V) (σ : Field.absoluteGaloisGroup K),
        (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
          Affine.Point.map (W' := E) j (c σ) =
            Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom P - P

/-- Continuous cocycles that split at every place. Continuity into the discrete
group of geometric points means that each fibre is open. -/
private def locallyTrivialCocycles [NumberField K] (E : Affine K) :=
  {c : Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K)) //
    (∀ P, IsOpen {σ | c σ = P}) ∧
    (∀ σ τ, c (σ * τ) = c σ + Affine.Point.map (W' := E) σ.toAlgHom (c τ)) ∧
    (∀ v : InfinitePlace K, locallyTrivial E c v.Completion) ∧
    (∀ v : HeightOneSpectrum (𝓞 K), locallyTrivial E c (v.adicCompletion K))}

/-- The underlying set of the Tate–Shafarevich group. Two locally trivial cocycles
represent the same class precisely when their difference is a global coboundary. -/
private def sha [NumberField K] (E : Affine K) :=
  Quot fun c d : locallyTrivialCocycles E ↦ ∃ P : Affine.Point (E⁄(AlgebraicClosure K)),
    ∀ σ, c.val σ - d.val σ = Affine.Point.map (W' := E) σ.toAlgHom P - P

end

end OMA.S_wp_birch_and_swinnerton_dyer_conjecture

end
/- ===== end statements/wp-birch-and-swinnerton-dyer-conjecture.lean ===== -/

/- ===== begin BSD/ShaTorsion.lean (local BSD library) ===== -/
section

/-
# Torsion of the locally trivial Galois cohomology classes

A continuous cocycle into the discrete geometric point group has finite image.
The twisted Galois action permutes that image. Summing its elements produces a
coboundary witness for the multiple of the cocycle by its image cardinality.
-/

namespace BSDResearch

noncomputable section

open scoped Classical
open WeierstrassCurve NumberField
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture

variable {K : Type*} [Field K] [NumberField K] {E : Affine K}

/-- Multiplication of a cocycle, retaining its trivializations over every completion. -/
private def multipleCocycle (n : ℕ) (c : locallyTrivialCocycles E) : locallyTrivialCocycles E := by
  refine ⟨fun σ ↦ n • c.val σ, ?_, ?_, ?_, ?_⟩
  · exact ((IsLocallyConstant.iff_isOpen_fiber.mpr c.property.1).comp (n • ·)).isOpen_fiber
  · intro σ τ
    simp [c.property.2.1, nsmul_add]
  · intro v j
    obtain ⟨P, hP⟩ := c.property.2.2.1 v j
    exact ⟨n • P, fun τ σ h ↦ by simp [hP τ σ h, nsmul_sub]⟩
  · intro v j
    obtain ⟨P, hP⟩ := c.property.2.2.2 v j
    exact ⟨n • P, fun τ σ h ↦ by simp [hP τ σ h, nsmul_sub]⟩

private def zeroCocycle (E : Affine K) : locallyTrivialCocycles E := by
  refine ⟨fun _ ↦ 0, (IsLocallyConstant.const _).isOpen_fiber, by simp, ?_, ?_⟩
  all_goals exact fun _ _ ↦ ⟨0, by simp⟩

private def shaZero (E : Affine K) : sha E := Quot.mk _ (zeroCocycle E)

/-- The operation on the submitted quotient induced by pointwise multiplication. -/
private def shaMultiple (n : ℕ) : sha E → sha E := by
  refine Quot.map (multipleCocycle n) ?_
  rintro c d ⟨P, hP⟩
  refine ⟨n • P, fun σ ↦ ?_⟩
  change n • c.val σ - n • d.val σ = _
  rw [← nsmul_sub, hP, nsmul_sub, map_nsmul]

end

end BSDResearch

end
/- ===== end BSD/ShaTorsion.lean ===== -/

/- ===== begin BSD/ShaDescent.lean (local BSD library) ===== -/
section

/- # Prime-order descent on the actual locally trivial cocycle quotient -/

namespace BSDResearch
open WeierstrassCurve NumberField
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {E : Affine K}

/-- Equality in the public quotient has an actual global coboundary witness. -/
theorem sha_eq_iff (c d : locallyTrivialCocycles E) :
    (Quot.mk _ c : sha E) = Quot.mk _ d ↔
      ∃ P : Affine.Point (E⁄(AlgebraicClosure K)), ∀ σ,
        c.val σ - d.val σ = Affine.Point.map (W' := E) σ.toAlgHom P - P := by
  let S : Setoid (locallyTrivialCocycles E) := {
    r c d := ∃ P : Affine.Point (E⁄(AlgebraicClosure K)), ∀ σ : Field.absoluteGaloisGroup K,
      c.val σ - d.val σ = Affine.Point.map (W' := E) σ.toAlgHom P - P
    iseqv := {
      refl c := ⟨0,by simp⟩
      symm := by
        rintro c d ⟨P,h⟩
        exact ⟨-P,fun σ ↦ by rw [map_neg]; linear_combination (norm := abel) -(h σ)⟩
      trans := by
        rintro c d e ⟨P,hP⟩ ⟨Q,hQ⟩
        exact ⟨P+Q,fun σ ↦ by rw [map_add]; linear_combination (norm := abel) hP σ+hQ σ⟩ } }
  exact ⟨@Quotient.exact _ S c d,fun h ↦ Quot.sound h⟩

end BSDResearch

end
/- ===== end BSD/ShaDescent.lean ===== -/

/- ===== begin BSD/ShaKummer.lean (local BSD library) ===== -/
section

/- # Two-torsion representatives for locally trivial Galois cohomology -/

namespace BSDResearch
noncomputable section
open WeierstrassCurve NumberField
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K] {E : Affine K}

omit [NumberField K] in
private theorem coordinate_locallyConstant (x : AlgebraicClosure K) :
    IsLocallyConstant (fun σ : Gal(AlgebraicClosure K/K) ↦ σ x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have ho := stabilizer_isOpen_of_isIntegral (K := K) x
  have hc : Continuous (fun τ : Gal(AlgebraicClosure K/K) ↦ σ⁻¹ * τ) := continuous_const.mul continuous_id
  have h := (ho.preimage hc).mem_nhds (x := σ) (by simp)
  filter_upwards [h] with τ ht
  change ((σ⁻¹ * τ) x) = x at ht
  simpa using congrArg σ ht

omit [NumberField K] in
theorem geometricOrbit_locallyConstant (P : Affine.Point (E⁄(AlgebraicClosure K))) :
    IsLocallyConstant (fun σ : Field.absoluteGaloisGroup K ↦ Affine.Point.map (W' := E) σ.toAlgHom P) := by
  cases P with
  | zero => exact IsLocallyConstant.const _
  | some x y h =>
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [(coordinate_locallyConstant x).eventually_eq σ,(coordinate_locallyConstant y).eventually_eq σ] with τ hx hy
    simp only [Affine.Point.map_some,Affine.Point.some.injEq]
    exact ⟨hx,hy⟩

private theorem shift_local (c : locallyTrivialCocycles E) (Q : Affine.Point (E⁄(AlgebraicClosure K)))
    (V : Type*) [Field V] [Algebra K V] (hc : locallyTrivial E c.val V) :
    locallyTrivial E (fun σ ↦ c.val σ - (Affine.Point.map (W' := E) σ.toAlgHom Q - Q)) V := by
  intro j
  obtain ⟨P,hP⟩ := hc j
  refine ⟨P - Affine.Point.map (W' := E) j Q,fun τ σ h ↦ ?_⟩
  have he : j.comp σ.toAlgHom = (τ.restrictScalars K).toAlgHom.comp j := AlgHom.ext fun x ↦ (h x).symm
  simp only [map_sub,hP τ σ h,Affine.Point.map_map,he]
  abel

/-- Subtract a global coboundary, transporting the witnesses at every place. -/
private def shiftCocycle (c : locallyTrivialCocycles E) (Q : Affine.Point (E⁄(AlgebraicClosure K))) :
    locallyTrivialCocycles E := by
  refine ⟨fun σ ↦ c.val σ - (Affine.Point.map (W' := E) σ.toAlgHom Q - Q), ?_, ?_, ?_, ?_⟩
  · exact ((IsLocallyConstant.iff_isOpen_fiber.mpr c.property.1).comp₂
      (geometricOrbit_locallyConstant Q) (fun a b ↦ a - (b-Q))).isOpen_fiber
  · intro σ τ
    simp only [c.property.2.1,map_sub,Affine.Point.map_map]
    change _ - (Affine.Point.map (W' := E) (σ.toAlgHom.comp τ.toAlgHom) Q - Q) = _
    abel
  · exact fun v ↦ shift_local c Q _ (c.property.2.2.1 v)
  · exact fun v ↦ shift_local c Q _ (c.property.2.2.2 v)

end
end BSDResearch

end
/- ===== end BSD/ShaKummer.lean ===== -/

/- ===== begin BSD/LocalKummerRestriction.lean (local BSD library) ===== -/
section

/- # A vanishing local Kummer condition at divisible places -/
namespace BSDResearch
open WeierstrassCurve OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable {E : Affine K} [E.IsElliptic] {V : Type*} [Field V] [Algebra K V]
private abbrev C (K : Type*) [Field K] := AlgebraicClosure K
private abbrev pts (E : Affine K) (F : Type*) [Field F] [Algebra K F] := Affine.Point (E⁄F)
private abbrev gmap {A B : Type*} [Field A] [Field B] [Algebra K A] [Algebra K B] (j : A →ₐ[K] B) :=
  Affine.Point.map (W' := E) j

omit [E.IsElliptic] in
private theorem local_fixed_descends (P : pts E (C V))
    (hf : ∀ τ : Gal(C V/V), gmap (τ.restrictScalars K).toAlgHom P=P) :
    ∃ Q : pts E V, gmap (IsScalarTower.toAlgHom K V (C V)) Q=P := by
  have : CharZero V := charZero_of_injective_algebraMap (algebraMap K V).injective
  have : IsGalois V (C V) := IsGalois.mk
  cases P with
  | zero => exact ⟨0,map_zero _⟩
  | some x y H =>
    have h (τ : Gal(C V/V)) : τ x=x ∧ τ y=y := Affine.Point.some.inj (hf τ)
    obtain ⟨u,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr fun τ ↦ (h τ).1
    obtain ⟨v,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr fun τ ↦ (h τ).2
    let j := IsScalarTower.toAlgHom K V (C V)
    exact ⟨.some u v ((E.baseChange_nonsingular j.injective u v).mp H),rfl⟩

omit [E.IsElliptic] in
/-- A local coboundary witness for a torsion-valued representative is a division
point of a rational point over the completion. -/
theorem local_kummer_point {n : ℕ} (d : locallyTrivialCocycles E)
    (hd : ∀ σ, n • d.val σ=0) (hl : locallyTrivial E d.val V) (j : C K →ₐ[K] C V) :
    ∃ (P : pts E (C V)) (R : pts E V), gmap (IsScalarTower.toAlgHom K V (C V)) R=n • P ∧
      ∀ (τ : Gal(C V/V)) (σ : Gal(C K/K)), (∀ x, τ (j x)=j (σ x)) →
        gmap j (d.val σ)=gmap (τ.restrictScalars K).toAlgHom P-P := by
  have : CharZero V := charZero_of_injective_algebraMap (algebraMap K V).injective
  obtain ⟨P,hP⟩ := hl j
  have compat (τ : Gal(C V/V)) : ∃ σ : Gal(C K/K), ∀ x, τ (j x)=j (σ x) := by
    let : Algebra (C K) (C V) := j.toRingHom.toAlgebra
    let : IsScalarTower K (C K) (C V) := IsScalarTower.of_algebraMap_eq fun x ↦ (j.commutes x).symm
    exact ⟨(τ.restrictScalars K).restrictNormal (C K),fun x ↦ ((τ.restrictScalars K).restrictNormal_commutes (C K) x).symm⟩
  have hf (τ : Gal(C V/V)) : gmap (τ.restrictScalars K).toAlgHom (n • P)=n • P := by
    obtain ⟨σ,hσ⟩ := compat τ
    have hz : n • gmap j (d.val σ) = 0 :=
      (map_nsmul (gmap j) n (d.val σ)).symm.trans
        ((congrArg (gmap j) (hd σ)).trans (map_zero (gmap j)))
    have hh : n • gmap j (d.val σ) = n • (gmap (τ.restrictScalars K).toAlgHom P - P) :=
      congrArg (n • ·) (hP τ σ hσ)
    rw [hz, nsmul_sub, ← map_nsmul] at hh
    exact sub_eq_zero.mp hh.symm
  obtain ⟨R,hR⟩ := local_fixed_descends (n • P) hf
  exact ⟨P,R,hR,hP⟩

end
end BSDResearch

end
/- ===== end BSD/LocalKummerRestriction.lean ===== -/

/- ===== begin BSD/UnramifiedKummer.lean (local BSD library) ===== -/
section

/- # Unramifiedness of locally soluble torsion cocycles at good places -/
namespace BSDResearch
open WeierstrassCurve NumberField IsDedekindDomain
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical
noncomputable section

/-- Extension of a valuation subring to an arbitrary extension field. -/
theorem exists_valuation_extension {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (R : ValuationSubring K) : ∃ A : ValuationSubring L, A.comap f=R := by
  let g := f.comp R.subtype
  obtain ⟨A,hA,hg⟩ := IsLocalRing.exists_factor_valuationRing g
  let e := g.codRestrict A.toSubring hA
  refine ⟨A,SetLike.ext fun x ↦ ?_⟩
  change f x ∈ A ↔ x ∈ R
  refine ⟨fun hx ↦ ?_,fun hx ↦ hA ⟨x,hx⟩⟩
  by_contra hn
  have h₀ : x≠0 := fun h ↦ hn (h ▸ R.zero_mem)
  let z : R := ⟨x⁻¹,(R.mem_or_inv_mem x).resolve_left hn⟩
  have hu : IsUnit (e z) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨f x,hx⟩,Subtype.ext ?_⟩
    change f x⁻¹*f x=1
    rw [← map_mul,inv_mul_cancel₀ h₀,map_one]
  have hz := IsUnit.of_map e z hu
  obtain ⟨u,hu'⟩ := hz
  have he : ((↑u⁻¹ : R) : K)=x := by
    apply mul_left_cancel₀ (inv_ne_zero h₀)
    have hh := congrArg (fun t : R ↦ (t:K)) u.mul_inv
    change ((↑u : R):K)*((↑u⁻¹:R):K)=1 at hh
    rw [hu'] at hh
    exact hh.trans (inv_mul_cancel₀ h₀).symm
  exact hn (he ▸ (↑u⁻¹ : R).property)

variable {K : Type*} [Field K] [NumberField K] {E : Affine K} [E.IsElliptic]
variable (v : HeightOneSpectrum (𝓞 K))
private abbrev V := v.adicCompletion K
private abbrev R := v.adicCompletionIntegers K

theorem exists_adic_valuation_extension : ∃ A : ValuationSubring (C (V v)),
    (A.comap (algebraMap (V v) (C (V v)))).toSubring = (algebraMap (R v) (V v)).range := by
  obtain ⟨A,hA⟩ := exists_valuation_extension (algebraMap (V v) (C (V v))) Valued.v.valuationSubring
  refine ⟨A,?_⟩
  rw [hA]
  ext x
  exact ⟨fun hx ↦ ⟨⟨x,hx⟩,rfl⟩,fun ⟨y,hy⟩ ↦ hy ▸ y.property⟩

end
end BSDResearch

end
/- ===== end BSD/UnramifiedKummer.lean ===== -/

section
namespace BSDResearch.TwoDescent
open WeierstrassCurve IsDedekindDomain
open scoped Classical WithZero
noncomputable section

section ValBound
variable {Ω : Type*} [Field Ω] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (val : Valuation Ω Γ)
theorem exists_base_bound {V : Type*} [Field V] [Algebra V Ω] [Algebra.IsAlgebraic V Ω] (y : Ω) :
    ∃ t : V, t ≠ 0 ∧ val y ≤ val (algebraMap V Ω t) := by
  by_contra hcon
  push Not at hcon
  have h1 : 1 < val y := by simpa using hcon 1 one_ne_zero
  have h0 : (0 : Γ) < val y := (zero_lt_iff.mpr one_ne_zero).trans h1
  have hc : ∀ t : V, val (algebraMap V Ω t) < val y := fun t ↦ by
    by_cases ht : t = 0
    · rw [ht, map_zero, map_zero]
      exact h0
    · exact hcon t ht
  have hint : IsIntegral V y := Algebra.IsIntegral.isIntegral y
  set p := minpoly V y with hp
  have hm : p.Monic := minpoly.monic hint
  set n := p.natDegree with hn
  have hroot : Polynomial.aeval y (Polynomial.X ^ n +
      ∑ i ∈ Finset.range n, Polynomial.C (p.coeff i) * Polynomial.X ^ i) = 0 := by
    rw [hn, ← hm.as_sum]
    exact minpoly.aeval V y
  simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C] at hroot
  have hy : y ^ n = -∑ i ∈ Finset.range n, algebraMap V Ω (p.coeff i) * y ^ i :=
    eq_neg_of_add_eq_zero_left hroot
  have hlt : val (∑ i ∈ Finset.range n, algebraMap V Ω (p.coeff i) * y ^ i) < val y ^ n := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ h0.ne')
    intro i hi
    rw [map_mul, map_pow]
    calc val (algebraMap V Ω (p.coeff i)) * val y ^ i < val y * val y ^ i :=
          mul_lt_mul_of_pos_right (hc _) (pow_pos h0 i)
      _ = val y ^ (i + 1) := (pow_succ' _ _).symm
      _ ≤ val y ^ n := pow_le_pow_right₀ h1.le (Finset.mem_range.mp hi)
  rw [← Valuation.map_neg, ← hy, map_pow] at hlt
  exact lt_irrefl _ hlt


end ValBound

section Dedekind

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (w : HeightOneSpectrum R)

/-- An element that is integral at `w` is a fraction whose denominator is a unit at `w`. -/
theorem exists_frac_of_valuation_le_one {z : K} (hz : w.valuation K z ≤ 1) :
    ∃ α β : R, β ∉ w.asIdeal ∧ z * algebraMap R K β = algebraMap R K α := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : algebraMap R K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb0
  have hvb0 : w.intValuation b ≠ 0 := w.intValuation_ne_zero' ⟨b, hb⟩
  set m : ℕ := (-(WithZero.log (w.intValuation b))).toNat with hm
  have hlog : WithZero.log (w.intValuation b) ≤ 0 := by
    rw [← WithZero.log_one]
    exact (WithZero.log_le_log hvb0 one_ne_zero).mpr (w.intValuation_le_one b)
  have hvb : w.intValuation b = WithZero.exp (-(m : ℤ)) := by
    rw [hm, Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log hvb0]
  have hva : w.intValuation a ≤ WithZero.exp (-(m : ℤ)) := by
    rw [map_div₀, w.valuation_of_algebraMap, w.valuation_of_algebraMap,
      div_le_one₀ (zero_lt_iff.mpr hvb0)] at hz
    exact hz.trans_eq hvb
  obtain ⟨𝔟, h𝔟⟩ := (w.intValuation_le_pow_iff_dvd b m).mp hvb.le
  have hnot : ¬ 𝔟 ≤ w.asIdeal := by
    intro hle
    obtain ⟨𝔠, rfl⟩ := Ideal.dvd_iff_le.mpr hle
    have hdvd : w.asIdeal ^ (m + 1) ∣ Ideal.span {b} := ⟨𝔠, by rw [h𝔟, pow_succ, mul_assoc]⟩
    have := (w.intValuation_le_pow_iff_dvd b (m + 1)).mpr hdvd
    rw [hvb, WithZero.exp_le_exp] at this
    push_cast at this
    omega
  obtain ⟨x, hx𝔟, hxw⟩ := Set.not_subset.mp hnot
  have ha : a ∈ w.asIdeal ^ m :=
    Ideal.dvd_iff_le.mp ((w.intValuation_le_pow_iff_dvd a m).mp hva)
      (Ideal.mem_span_singleton_self a)
  have hmem : a * x ∈ Ideal.span {b} := by
    rw [h𝔟]
    exact Ideal.mul_mem_mul ha hx𝔟
  obtain ⟨δ, hδ⟩ := Ideal.mem_span_singleton.mp hmem
  refine ⟨δ, x, hxw, ?_⟩
  rw [div_mul_eq_mul_div, div_eq_iff hbK, ← map_mul, ← map_mul, hδ, mul_comm]

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (u : Valuation K Γ)

/-- A valuation that is integral on `R` with centre `w` has the same integers as `w`. -/
theorem le_one_of_valuation_le_one (hint : ∀ r : R, u (algebraMap R K r) ≤ 1)
    (hlt : ∀ r : R, u (algebraMap R K r) < 1 ↔ r ∈ w.asIdeal) {z : K}
    (hz : w.valuation K z ≤ 1) : u z ≤ 1 ∧ (w.valuation K z < 1 → u z < 1) ∧
      (w.valuation K z = 1 → u z = 1) := by
  obtain ⟨α, β, hβ, hzβ⟩ := exists_frac_of_valuation_le_one w hz
  have huβ : u (algebraMap R K β) = 1 :=
    le_antisymm (hint β) (not_lt.mp (mt (hlt β).mp hβ))
  have hwβ : w.valuation K (algebraMap R K β) = 1 :=
    le_antisymm (w.valuation_le_one β) (not_lt.mp (mt (w.valuation_lt_one_iff_mem β).mp hβ))
  have huz : u z = u (algebraMap R K α) := by
    rw [← hzβ, map_mul, huβ, mul_one]
  have hwz : w.valuation K z = w.valuation K (algebraMap R K α) := by
    rw [← hzβ, map_mul, hwβ, mul_one]
  refine ⟨huz ▸ hint α, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [huz, hlt, ← w.valuation_lt_one_iff_mem (K := K), ← hwz]
    exact h
  · rw [huz]
    refine le_antisymm (hint α) (not_lt.mp fun hh ↦ ?_)
    have := (w.valuation_lt_one_iff_mem (K := K) α).mpr ((hlt α).mp hh)
    rw [← hwz, h] at this
    exact lt_irrefl _ this

/-- **Parity transfer.** If `u a = (u b)²` for a valuation `u` centred at `w`, then the
normalized `w`-adic valuation of `a` is even. -/
theorem two_dvd_valuation_of_sq (hint : ∀ r : R, u (algebraMap R K r) ≤ 1)
    (hlt : ∀ r : R, u (algebraMap R K r) < 1 ↔ r ∈ w.asIdeal) (a b : Kˣ)
    (h : u a = u b ^ 2) : (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero a) := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer K
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hπlt : w.valuation K π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  set γ := u π with hγ
  have hγ1 : γ < 1 := (le_one_of_valuation_le_one w u hint hlt hπlt.le).2.1 hπlt
  have hγ0 : γ ≠ 0 := (Valuation.ne_zero_iff _).mpr hπ0
  have key : ∀ z : Kˣ, u z = γ ^ (-(Multiplicative.toAdd (w.valuationOfNeZero z))) := by
    intro z
    set n := Multiplicative.toAdd (w.valuationOfNeZero z) with hn
    have hwz : w.valuation K (z : K) = WithZero.exp n := (w.valuationOfNeZero_eq z).symm
    have hone : w.valuation K ((z : K) * π ^ n) = 1 := by
      rw [map_mul, map_zpow₀, hwz, hπ, ← WithZero.exp_zsmul, ← WithZero.exp_add]
      simp
    have := (le_one_of_valuation_le_one w u hint hlt hone.le).2.2 hone
    rw [map_mul, map_zpow₀] at this
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left this
  rw [key a, key b, ← zpow_natCast, ← zpow_mul] at h
  have hinj := zpow_right_injective₀ (zero_lt_iff.mpr hγ0) hγ1.ne h
  exact ⟨Multiplicative.toAdd (w.valuationOfNeZero b), by push_cast at hinj; omega⟩


/-- General `p`-divisibility transfer: if `u a = (u b) ^ p` for a valuation `u` centred at `w`,
then `p` divides the normalized `w`-adic valuation of `a`. -/
theorem dvd_valuation_of_pow {p : ℕ} (hint : ∀ r : R, u (algebraMap R K r) ≤ 1)
    (hlt : ∀ r : R, u (algebraMap R K r) < 1 ↔ r ∈ w.asIdeal) (a b : Kˣ)
    (h : u a = u b ^ p) : (p : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero a) := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer K
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hπlt : w.valuation K π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  set γ := u π with hγ
  have hγ1 : γ < 1 := (le_one_of_valuation_le_one w u hint hlt hπlt.le).2.1 hπlt
  have hγ0 : γ ≠ 0 := (Valuation.ne_zero_iff _).mpr hπ0
  have key : ∀ z : Kˣ, u z = γ ^ (-(Multiplicative.toAdd (w.valuationOfNeZero z))) := by
    intro z
    set n := Multiplicative.toAdd (w.valuationOfNeZero z) with hn
    have hwz : w.valuation K (z : K) = WithZero.exp n := (w.valuationOfNeZero_eq z).symm
    have hone : w.valuation K ((z : K) * π ^ n) = 1 := by
      rw [map_mul, map_zpow₀, hwz, hπ, ← WithZero.exp_zsmul, ← WithZero.exp_add]
      simp
    have := (le_one_of_valuation_le_one w u hint hlt hone.le).2.2 hone
    rw [map_mul, map_zpow₀] at this
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left this
  rw [key a, key b, ← zpow_natCast, ← zpow_mul] at h
  have hinj := zpow_right_injective₀ (zero_lt_iff.mpr hγ0) hγ1.ne h
  exact ⟨Multiplicative.toAdd (w.valuationOfNeZero b), by linarith⟩

end Dedekind
end
end BSDResearch.TwoDescent
end

section
namespace BSDResearch
open WeierstrassCurve NumberField IsDedekindDomain
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open TwoDescent
open scoped Classical Pointwise
noncomputable section

variable {K : Type*} [Field K] [NumberField K]
private abbrev G (K : Type*) [Field K] := Gal(C K/K)
local instance : IsGalois K (C K) := IsGalois.mk

section Local

private abbrev Rv (v : HeightOneSpectrum (𝓞 K)) := v.adicCompletionIntegers K

variable (v : HeightOneSpectrum (𝓞 K)) (A : ValuationSubring (C (V v)))
  (hA : (A.comap (algebraMap (V v) (C (V v)))).toSubring = (algebraMap (Rv v) (V v)).range)

include hA

theorem valA_le_one_iff (y : V v) :
    A.valuation (algebraMap (V v) (C (V v)) y) ≤ 1 ↔ Valued.v y ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff]
  have h : y ∈ (A.comap (algebraMap (V v) (C (V v)))).toSubring ↔
      y ∈ (algebraMap (Rv v) (V v)).range := by rw [hA]
  constructor
  · intro hy
    obtain ⟨r, rfl⟩ := h.mp hy
    exact r.property
  · intro hy
    exact h.mpr ⟨⟨y, hy⟩, rfl⟩

theorem valA_lt_one_iff (y : V v) :
    A.valuation (algebraMap (V v) (C (V v)) y) < 1 ↔ Valued.v y < 1 := by
  by_cases hy : y = 0
  · subst hy
    simp
  · have h := valA_le_one_iff v A hA y⁻¹
    have hy' : algebraMap (V v) (C (V v)) y ≠ 0 := (map_ne_zero _).mpr hy
    have h1 : A.valuation (algebraMap (V v) (C (V v)) y⁻¹) ≤ 1 ↔
        1 ≤ A.valuation (algebraMap (V v) (C (V v)) y) := by
      rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy'))]
    have h2 : Valued.v y⁻¹ ≤ 1 ↔ 1 ≤ Valued.v y := by
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy))]
    rw [← not_le, ← not_le, ← h1, ← h2, h]

omit hA in
theorem valued_algebraMap (x : K) : Valued.v (algebraMap K (V v) x) = v.valuation K x :=
  v.valuedAdicCompletion_eq_valuation' x

theorem valA_global_lt_one_iff (x : K) :
    A.valuation (algebraMap K (C (V v)) x) < 1 ↔ v.valuation K x < 1 := by
  rw [IsScalarTower.algebraMap_apply K (V v) (C (V v)), valA_lt_one_iff v A hA,
    valued_algebraMap]

omit hA in
theorem exists_approx (x : V v) : ∃ z : K, Valued.v (x - algebraMap K (V v) z) ≤ 1 := by
  have hball : {y | Valued.v (y - x) < 1} ∈ nhds x := by
    rw [Valued.mem_nhds]
    exact ⟨1, fun y hy ↦ by simpa using hy⟩
  obtain ⟨w, hwball, z, rfl⟩ :=
    mem_closure_iff_nhds.mp (HeightOneSpectrum.denseRange_algebraMap K v x) _ hball
  have hw : Valued.v (algebraMap K (V v) z - x) < 1 := hwball
  exact ⟨z, by rw [Valuation.map_sub_swap]; exact hw.le⟩

/-- **Density.** A nonzero element of the compositum `Kᵥ · j(F)` has the valuation of an
element of `j(F)`. -/
theorem exists_global_same_valuation (j : C K →ₐ[K] C (V v)) (F : IntermediateField K (C K))
    {c : C (V v)}
    (hc : c ∈ IntermediateField.adjoin (V v) (Set.range fun z : F ↦ j (z : C K))) (hc0 : c ≠ 0) :
    ∃ b : F, b ≠ 0 ∧ A.valuation c = A.valuation (j (b : C K)) := by
  set S : Set (C (V v)) := Set.range fun z : F ↦ j (z : C K) with hS
  have hSmul : S * S ⊆ S := by
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨a * b, by simp⟩
  have hone : (1 : C (V v)) ∈ S := ⟨1, by simp⟩
  have halg : (IntermediateField.adjoin (V v) S).toSubalgebra = Algebra.adjoin (V v) S :=
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x _ ↦
      Algebra.IsAlgebraic.isAlgebraic x
  have hc' : c ∈ Algebra.adjoin (V v) S := by
    rw [← halg]
    exact hc
  have hspan : c ∈ Submodule.span (V v) S := by
    refine Algebra.adjoin_induction (p := fun x _ ↦ x ∈ Submodule.span (V v) S)
      (fun x hx ↦ Submodule.subset_span hx) (fun r ↦ ?_) (fun x y _ _ hx hy ↦ add_mem hx hy)
      (fun x y _ _ hx hy ↦ ?_) hc'
    · rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hone)
    · have hxy := Submodule.mul_mem_mul hx hy
      rw [Submodule.span_mul_span] at hxy
      exact Submodule.span_mono hSmul hxy
  obtain ⟨n, f, g, hsum⟩ := Submodule.mem_span_set'.mp hspan
  have hg : ∀ i, ∃ z : F, j (z : C K) = (g i : C (V v)) := fun i ↦ (g i).property
  choose z hz using hg
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  set ϖV : V v := algebraMap K (V v) π with hϖV
  have hϖVv : Valued.v ϖV = WithZero.exp (-1 : ℤ) := (valued_algebraMap v π).trans hπ
  have hϖV0 : ϖV ≠ 0 := (map_ne_zero _).mpr hπ0
  set ϖ : C (V v) := algebraMap (V v) (C (V v)) ϖV with hϖ
  have hϖ0 : ϖ ≠ 0 := (map_ne_zero _).mpr hϖV0
  have hϖ1 : A.valuation ϖ < 1 := by
    rw [hϖ, valA_lt_one_iff v A hA, hϖVv, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have arch : ∀ y : C (V v), ∃ N : ℕ, A.valuation (ϖ ^ N * y) < 1 := by
    intro y
    obtain ⟨t, ht0, hty⟩ := exists_base_bound A.valuation (V := V v) y
    have hvt : Valued.v t ≠ 0 := (Valuation.ne_zero_iff _).mpr ht0
    set N := (WithZero.log (Valued.v t) + 1).toNat with hN
    refine ⟨N, ?_⟩
    have hNt : A.valuation (ϖ ^ N * algebraMap (V v) (C (V v)) t) < 1 := by
      rw [hϖ, ← map_pow, ← map_mul, valA_lt_one_iff v A hA, map_mul, map_pow, hϖVv,
        ← WithZero.exp_log hvt, ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero,
        WithZero.exp_lt_exp]
      have := Int.self_le_toNat (WithZero.log (Valued.v t) + 1)
      simp only [nsmul_eq_mul, mul_neg, mul_one]
      omega
    rw [map_mul] at hNt ⊢
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hty) hNt
  choose N hN using fun i ↦ arch (j (z i : C K) / c)
  set M := ∑ i, N i with hM
  have hMi : ∀ i, A.valuation (ϖ ^ M * (j (z i : C K) / c)) < 1 := by
    intro i
    have hle : N i ≤ M := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hsplit : ϖ ^ M * (j (z i : C K) / c) =
        ϖ ^ (M - N i) * (ϖ ^ N i * (j (z i : C K) / c)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit, map_mul]
    have h1 : A.valuation (ϖ ^ (M - N i)) ≤ 1 := by
      rw [map_pow]
      exact pow_le_one' hϖ1.le _
    exact lt_of_le_of_lt ((mul_le_mul' h1 le_rfl).trans_eq (one_mul _)) (hN i)
  choose k hk using fun i ↦ exists_approx v (f i / ϖV ^ M)
  set b : F := ∑ i, (π ^ M * k i) • z i with hb
  have hjb : j (b : C K) = ∑ i, algebraMap K (C (V v)) (π ^ M * k i) * j (z i : C K) := by
    have hcoe : (b : C K) = ∑ i, (π ^ M * k i) • (z i : C K) := by
      rw [hb]
      push_cast
      rfl
    rw [hcoe, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Algebra.smul_def]
  have hdiff : (c - j (b : C K)) / c =
      ∑ i, algebraMap (V v) (C (V v)) (f i / ϖV ^ M - algebraMap K (V v) (k i)) *
        (ϖ ^ M * (j (z i : C K) / c)) := by
    rw [hjb, ← hsum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hz i, Algebra.smul_def, IsScalarTower.algebraMap_apply K (V v) (C (V v)), hϖ]
    simp only [map_sub, map_mul, map_pow, map_div₀]
    rw [← hϖV]
    have hne : (algebraMap (V v) (C (V v))) ϖV ≠ 0 := hϖ0
    field_simp
  have hsmall : A.valuation ((c - j (b : C K)) / c) < 1 := by
    rw [hdiff]
    apply Valuation.map_sum_lt _ one_ne_zero
    intro i _
    rw [map_mul]
    exact lt_of_le_of_lt ((mul_le_mul' ((valA_le_one_iff v A hA _).mpr (hk i)) le_rfl).trans_eq
      (one_mul _)) (hMi i)
  have hquot : A.valuation (j (b : C K) / c) = 1 := by
    have h1 := Valuation.map_one_sub_of_lt _ hsmall
    rwa [show 1 - (c - j (b : C K)) / c = j (b : C K) / c by field_simp; ring] at h1
  have hc0' : A.valuation c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hval : A.valuation c = A.valuation (j (b : C K)) := by
    rw [map_div₀, div_eq_one_iff_eq hc0'] at hquot
    exact hquot.symm
  refine ⟨b, fun h0 ↦ hc0' ?_, hval⟩
  rw [hval, h0]
  simp

end Local

/-- Every prime of a finite Galois extension `F` of `K` inside `K̄` is the centre on `F` of a
valuation ring of `K̄ᵥ` lying over the completed integers, for some prime `v` of `K` and some
embedding of `K̄` into `K̄ᵥ`. -/
theorem exists_centred_valuation (F : IntermediateField K (C K)) [FiniteDimensional K F]
    [IsGalois K F] (w : HeightOneSpectrum (𝓞 F)) :
    ∃ (v : HeightOneSpectrum (𝓞 K)) (j : C K →ₐ[K] C (V v)) (A : ValuationSubring (C (V v))),
      (A.comap (algebraMap (V v) (C (V v)))).toSubring = (algebraMap (Rv v) (V v)).range ∧
      (∀ r : 𝓞 F, A.valuation (j (algebraMap F (C K) (algebraMap (𝓞 F) F r))) ≤ 1) ∧
      ∀ r : 𝓞 F, A.valuation (j (algebraMap F (C K) (algebraMap (𝓞 F) F r))) < 1 ↔
        r ∈ w.asIdeal := by
  let p : Ideal (𝓞 K) := w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 F))
  have hp : p.IsPrime := Ideal.comap_isPrime _ _
  have hp0 : p ≠ ⊥ := fun h ↦ w.ne_bot (Ideal.eq_bot_of_comap_eq_bot h)
  let v : HeightOneSpectrum (𝓞 K) := ⟨p, hp, hp0⟩
  obtain ⟨A, hA⟩ := exists_adic_valuation_extension v
  let j₀ : C K →ₐ[K] C (V v) := IsAlgClosed.lift
  have hmemA : ∀ (f : C K →ₐ[K] C (V v)) (r : 𝓞 F),
      f (algebraMap F (C K) (algebraMap (𝓞 F) F r)) ∈ A := by
    intro f r
    have h1 : IsIntegral ℤ (algebraMap (𝓞 F) F r) := RingOfIntegers.isIntegral_coe r
    have h3 : IsIntegral A (f (algebraMap F (C K) (algebraMap (𝓞 F) F r))) :=
      h1.map_of_comp_eq (Int.castRingHom A) ((f : C K →+* C (V v)).comp (algebraMap F (C K)))
        (RingHom.ext_int _ _)
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h3
    rw [← hy]
    exact y.property
  let ι : 𝓞 F →+* C (V v) :=
    (j₀ : C K →+* C (V v)).comp ((algebraMap F (C K)).comp (algebraMap (𝓞 F) F))
  have hι : ∀ r, A.valuation (ι r) ≤ 1 := fun r ↦
    (ValuationSubring.valuation_le_one_iff A _).mpr (hmemA j₀ r)
  let 𝔮 : Ideal (𝓞 F) :=
    { carrier := {r | A.valuation (ι r) < 1}
      add_mem' := fun {a b} ha hb ↦ by
        change A.valuation (ι (a + b)) < 1
        rw [map_add]
        exact Valuation.map_add_lt _ ha hb
      zero_mem' := by
        change A.valuation (ι 0) < 1
        rw [map_zero, map_zero]
        exact zero_lt_iff.mpr one_ne_zero
      smul_mem' := fun c x hx ↦ by
        change A.valuation (ι (c * x)) < 1
        rw [map_mul, map_mul]
        exact lt_of_le_of_lt ((mul_le_mul' (hι c) le_rfl).trans_eq (one_mul _)) hx }
  have h𝔮mem : ∀ r, r ∈ 𝔮 ↔ A.valuation (ι r) < 1 := fun r ↦ Iff.rfl
  have h𝔮prime : 𝔮.IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).mpr fun h ↦ ?_, fun {x y} hxy ↦ ?_⟩
    · rw [h𝔮mem, map_one, map_one] at h
      exact lt_irrefl _ h
    · by_contra hcon
      push Not at hcon
      have hx1 : A.valuation (ι x) = 1 :=
        le_antisymm (hι x) (not_lt.mp ((h𝔮mem x).not.mp hcon.1))
      have hy1 : A.valuation (ι y) = 1 :=
        le_antisymm (hι y) (not_lt.mp ((h𝔮mem y).not.mp hcon.2))
      rw [h𝔮mem, map_mul, map_mul, hx1, hy1, one_mul] at hxy
      exact lt_irrefl _ hxy
  have h𝔮over : 𝔮.comap (algebraMap (𝓞 K) (𝓞 F)) = p := by
    ext x
    rw [Ideal.mem_comap, h𝔮mem]
    have hx : ι (algebraMap (𝓞 K) (𝓞 F) x) = algebraMap K (C (V v)) (algebraMap (𝓞 K) K x) := by
      change j₀ (algebraMap F (C K) (algebraMap (𝓞 F) F (algebraMap (𝓞 K) (𝓞 F) x))) = _
      rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 F) F,
        IsScalarTower.algebraMap_apply (𝓞 K) K F, ← IsScalarTower.algebraMap_apply K F (C K),
        j₀.commutes]
    rw [hx, valA_global_lt_one_iff v A hA]
    exact v.valuation_lt_one_iff_mem x
  have h𝔮P : 𝔮 ∈ p.primesOver (𝓞 F) := ⟨h𝔮prime, ⟨h𝔮over.symm⟩⟩
  have hwP : w.asIdeal ∈ p.primesOver (𝓞 F) := ⟨w.isPrime, ⟨rfl⟩⟩
  obtain ⟨σ, hσ⟩ := Ideal.exists_comap_galRestrict_eq (𝓞 K) K F (𝓞 F) h𝔮P hwP
  let g : G K := σ.liftNormal (C K)
  let j : C K →ₐ[K] C (V v) := j₀.comp (g : C K →ₐ[K] C K)
  have hj : ∀ r : 𝓞 F, j (algebraMap F (C K) (algebraMap (𝓞 F) F r)) =
      ι (galRestrict (𝓞 K) K F (𝓞 F) σ r) := by
    intro r
    change j₀ (g (algebraMap F (C K) (algebraMap (𝓞 F) F r))) =
      j₀ (algebraMap F (C K) (algebraMap (𝓞 F) F (galRestrict (𝓞 K) K F (𝓞 F) σ r)))
    rw [algebraMap_galRestrict_apply]
    exact congrArg j₀ (σ.liftNormal_commutes (C K) _)
  refine ⟨v, j, A, hA, fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [hj]
    exact hι _
  · rw [hj, ← h𝔮mem, ← hσ, Ideal.mem_comap]


end
end BSDResearch
end
/- ===== begin DegreeOne.lean (local BSD library) ===== -/
section

/-
# Degree-one continuous cohomology in terms of inhomogeneous cocycles

Mathlib's `continuousCohomology 1 X` is the homology of the complex of homogeneous cochains
in `TopModuleCat`. This file unwinds it: every class is represented by a cycle `z`, and
`inhom X z : G → X`, `σ ↦ F(1)(σ)` is a continuous crossed homomorphism; the class of `z`
vanishes exactly when `inhom X z` is a principal crossed homomorphism `σ ↦ σ a - a`.
Restriction along a continuous group homomorphism is precomposition.
-/

open CategoryTheory Limits

namespace BSDResearch.ShaBridge

universe u v w

section Complex

variable {k : Type u} [Ring k] [TopologicalSpace k]
  (K : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)

theorem iCycles_injective : Function.Injective (K.iCycles i) := by
  let e := IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel i (i + 1) (by simp))
    (TopModuleCat.isLimitKer (K.d i (i + 1)))
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d i (i + 1))) = K.iCycles i :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  intro a b h
  have key (a) : (e.hom a).1 = K.iCycles i a :=
    (TopModuleCat.kerι_apply _ _).symm.trans
      ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom he a))
  have h1 : e.hom a = e.hom b := Subtype.ext ((key a).trans (h.trans (key b).symm))
  calc a = e.inv (e.hom a) := by
        rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]
    _ = e.inv (e.hom b) := by rw [h1]
    _ = b := by rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]

theorem d_iCycles (z : K.cycles i) : K.d i (i + 1) (K.iCycles i z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) z

theorem iCycles_toCycles (b : K.X i) :
    K.iCycles (i + 1) (K.toCycles i (i + 1) b) = K.d i (i + 1) b :=
  ConcreteCategory.congr_hom (K.toCycles_i i (i + 1)) b

theorem homologyπ_toCycles (b : K.X i) : K.homologyπ (i + 1) (K.toCycles i (i + 1) b) = 0 :=
  ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ i (i + 1)) b

section

variable (e' : K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)))
  (he' : CategoryStruct.comp (K.homologyπ (i + 1)) e'.hom =
    TopModuleCat.cokerπ (K.toCycles i (i + 1)))

include he' in
private theorem surj_aux : Function.Surjective (K.homologyπ (i + 1)) := by
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (K.toCycles i (i + 1)) (e'.hom x)
  refine ⟨z, ?_⟩
  have h1 : e'.hom (K.homologyπ (i + 1) z) = e'.hom x := (ConcreteCategory.congr_hom he' z).trans hz
  calc K.homologyπ (i + 1) z = e'.inv (e'.hom (K.homologyπ (i + 1) z)) := by
        rw [← ConcreteCategory.comp_apply e'.hom, e'.hom_inv_id, ConcreteCategory.id_apply]
    _ = e'.inv (e'.hom x) := by rw [h1]
    _ = x := by rw [← ConcreteCategory.comp_apply, e'.hom_inv_id, ConcreteCategory.id_apply]

include he' in
private theorem zero_aux (z : K.cycles (i + 1)) (h : K.homologyπ (i + 1) z = 0) :
    ∃ b : K.X i, K.toCycles i (i + 1) b = z := by
  have h1 : (K.toCycles i (i + 1)).hom.range.mkQ z = e'.hom (K.homologyπ (i + 1) z) :=
    (ConcreteCategory.congr_hom he' z).symm
  rw [h, map_zero] at h1
  have h2 : z ∈ (K.toCycles i (i + 1)).hom.range := (Submodule.Quotient.mk_eq_zero _).mp h1
  exact h2

end

private noncomputable def cokerIso :
    K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)) :=
  IsColimit.coconePointUniqueUpToIso (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1)))

private theorem cokerIso_spec :
    CategoryStruct.comp (K.homologyπ (i + 1)) (cokerIso K i).hom =
      TopModuleCat.cokerπ (K.toCycles i (i + 1)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1))) WalkingParallelPair.one

theorem homologyπ_surjective : Function.Surjective (K.homologyπ (i + 1)) :=
  surj_aux K i _ (cokerIso_spec K i)

theorem exists_toCycles_of_homologyπ_eq_zero (z : K.cycles (i + 1))
    (h : K.homologyπ (i + 1) z = 0) : ∃ b : K.X i, K.toCycles i (i + 1) b = z :=
  zero_aux K i _ (cokerIso_spec K i) z h

end Complex

section Rep

open TopRep ContRepresentation ContinuousCohomology

variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (X : TopRep k G)

theorem inv₀ (b : (homogeneousCochains X).X 0) (g x : G) :
    X.ρ g (b.1 (g⁻¹ * x)) = b.1 x :=
  DFunLike.congr_fun (b.2 g) x

theorem inv₁ (s : (homogeneousCochains X).X 1) (g x y : G) :
    X.ρ g (s.1 (g⁻¹ * x) (g⁻¹ * y)) = s.1 x y :=
  DFunLike.congr_fun (DFunLike.congr_fun (s.2 g) x) y

theorem d₀_apply (b : (homogeneousCochains X).X 0) (x y : G) :
    (((homogeneousCochains X).d 0 1).hom b).1 x y = b.1 y - b.1 x := by
  rw [homogeneousCochains.d_apply]
  rfl

theorem d₁_apply (s : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom s).1 x y z = s.1 y z - (s.1 x z - s.1 x y) := by
  rw [homogeneousCochains.d_apply]
  rfl

/-- The inhomogeneous cocycle `σ ↦ F(1)(σ)` attached to a degree-one cycle. -/
private noncomputable def inhom (z : cocycles X 1) : G → X :=
  fun σ ↦ ((homogeneousCochains X).iCycles 1 z).1 1 σ

variable {X}

theorem continuous_inhom (z : cocycles X 1) : Continuous (inhom X z) :=
  (((homogeneousCochains X).iCycles 1 z).1 1).continuous

theorem cochain_eq (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y = inhom X z y - inhom X z x := by
  have h := d_iCycles (homogeneousCochains X) 1 z
  have h2 := d₁_apply X ((homogeneousCochains X).iCycles 1 z) 1 x y
  have h3 : (((homogeneousCochains X).d 1 2).hom ((homogeneousCochains X).iCycles 1 z)).1 1 x y
      = 0 := congrArg (fun t ↦ t.1 1 x y) h
  rw [h3] at h2
  show _ = ((homogeneousCochains X).iCycles 1 z).1 1 y - ((homogeneousCochains X).iCycles 1 z).1 1 x
  exact (sub_eq_zero.mp h2.symm)

/-- `inhom z` is a crossed homomorphism. -/
theorem inhom_mul (z : cocycles X 1) (σ τ : G) :
    inhom X z (σ * τ) = inhom X z σ + X.ρ σ (inhom X z τ) := by
  have h1 := cochain_eq z σ (σ * τ)
  have h2 := inv₁ X ((homogeneousCochains X).iCycles 1 z) σ σ (σ * τ)
  rw [inv_mul_cancel, inv_mul_cancel_left] at h2
  rw [h1] at h2
  show _ = _ + X.ρ σ (((homogeneousCochains X).iCycles 1 z).1 1 τ)
  rw [h2]
  abel

theorem inhom_sub (z z' : cocycles X 1) (σ : G) :
    inhom X (z - z') σ = inhom X z σ - inhom X z' σ := by
  show ((homogeneousCochains X).iCycles 1 (z - z')).1 1 σ = _
  rw [map_sub]
  rfl

theorem inhom_zero (σ : G) : inhom X (0 : cocycles X 1) σ = 0 := by
  show ((homogeneousCochains X).iCycles 1 0).1 1 σ = _
  rw [map_zero]
  rfl

theorem inhom_nsmul (n : ℕ) (z : cocycles X 1) (σ : G) :
    inhom X (n • z) σ = n • inhom X z σ := by
  show ((homogeneousCochains X).iCycles 1 (n • z)).1 1 σ = _
  rw [map_nsmul]
  rfl

/-- A cycle whose class vanishes has a principal inhomogeneous cocycle. -/
theorem inhom_of_π_eq_zero (z : cocycles X 1) (h : π X 1 z = 0) :
    ∃ a : X, ∀ σ, inhom X z σ = X.ρ σ a - a := by
  obtain ⟨b, hb⟩ := exists_toCycles_of_homologyπ_eq_zero (homogeneousCochains X) 0 z h
  refine ⟨b.1 1, fun σ ↦ ?_⟩
  have h1 : (homogeneousCochains X).iCycles 1 z = (homogeneousCochains X).d 0 1 b := by
    rw [← hb]
    exact iCycles_toCycles _ 0 b
  have h2 := inv₀ X b σ σ
  rw [inv_mul_cancel] at h2
  show ((homogeneousCochains X).iCycles 1 z).1 1 σ = _
  rw [h1, h2]
  exact d₀_apply X b 1 σ

/-- A cycle with principal inhomogeneous cocycle has vanishing class. The degree-zero cochain
`σ ↦ σ a` is continuous because it equals `inhom z + a`. -/
theorem π_eq_zero_of_inhom (z : cocycles X 1) (a : X) (h : ∀ σ, inhom X z σ = X.ρ σ a - a) :
    π X 1 z = 0 := by
  let f : C(G, X) := ((homogeneousCochains X).iCycles 1 z).1 1 + ContinuousMap.const G a
  have hf (σ : G) : f σ = X.ρ σ a := by
    show inhom X z σ + a = _
    rw [h σ]
    abel
  have hmem : f ∈ ((resolution' X).X 0).ρ.invariants := by
    intro g
    ext x
    show X.ρ g (f (g⁻¹ * x)) = f x
    have hm : X.ρ g (X.ρ (g⁻¹ * x) a) = X.ρ (g * (g⁻¹ * x)) a := by
      rw [map_mul X.ρ g (g⁻¹ * x)]; rfl
    rw [hf, hf, hm, mul_inv_cancel_left]
  let b : (homogeneousCochains X).X 0 := ⟨f, hmem⟩
  have hb : (homogeneousCochains X).toCycles 0 1 b = z := by
    apply iCycles_injective
    rw [iCycles_toCycles (homogeneousCochains X) 0 b]
    apply Subtype.ext
    ext x y
    rw [cochain_eq z x y, h, h]
    refine (d₀_apply X b x y).trans ?_
    show f y - f x = _
    rw [hf, hf]
    abel
  rw [← hb]
  exact homologyπ_toCycles _ 0 b

theorem π_one_surjective (X : TopRep k G) (x : continuousCohomology 1 X) :
    ∃ z : cocycles X 1, π X 1 z = x :=
  homologyπ_surjective (homogeneousCochains X) 0 x

variable (φ : H →ₜ* G)

theorem map_π (z : cocycles X 1) :
    ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) =
      π (res (φ : H →* G) X) 1 (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z) :=
  ConcreteCategory.congr_hom (π_map φ (𝟙 (res (φ : H →* G) X)) 1) z

/-- Restriction is precomposition on inhomogeneous cocycles. -/
theorem inhom_cocyclesMap (z : cocycles X 1) (τ : H) :
    inhom (res (φ : H →* G) X) (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z) τ =
      inhom X z (φ τ) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap φ (𝟙 (res (φ : H →* G) X))) 1) z
  show ((homogeneousCochains (res (φ : H →* G) X)).iCycles 1
    (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z)).1 1 τ = _
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  rw [h]
  show ((homogeneousCochains X).iCycles 1 z).1 (φ 1) (φ τ) = _
  rw [map_one]
  rfl

/-- If the restriction of the class of `z` along `φ` vanishes, then `inhom z ∘ φ` is principal. -/
theorem inhom_of_map_eq_zero (z : cocycles X 1)
    (h : ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) = 0) :
    ∃ a : X, ∀ τ : H, inhom X z (φ τ) = X.ρ (φ τ) a - a := by
  rw [map_π] at h
  obtain ⟨a, ha⟩ := inhom_of_π_eq_zero _ h
  exact ⟨a, fun τ ↦ (inhom_cocyclesMap φ z τ).symm.trans (ha τ)⟩

end Rep

end BSDResearch.ShaBridge

end
/- ===== end DegreeOne.lean ===== -/

/- ===== begin ShaBridge.lean (local BSD library) ===== -/
section

/-
# Injection of the registry Tate–Shafarevich group into the explicit cocycle quotient

`WeierstrassCurve.Affine.tateShafarevich` (registry, continuous cohomology) is mapped
injectively into `OMA.S_wp_birch_and_swinnerton_dyer_conjecture.sha` (explicit cocycles modulo
global coboundaries), compatibly with multiplication by natural numbers.
-/

open CategoryTheory WeierstrassCurve NumberField IsDedekindDomain ContinuousCohomology
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical

namespace BSDResearch.ShaBridge

noncomputable section

/- ### Two embeddings of a normal algebraic extension differ by an automorphism -/

theorem exists_algEquiv_of_ringHom {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L]
    [Normal K L] (f g : L →+* M) (hfg : ∀ r : K, g (algebraMap K L r) = f (algebraMap K L r)) :
    ∃ ρ : L ≃ₐ[K] L, ∀ x, g x = f (ρ x) := by
  let _ : Algebra K M := (f.comp (algebraMap K L)).toAlgebra
  let f' : L →ₐ[K] M := { f with commutes' := fun _ ↦ rfl }
  let g' : L →ₐ[K] M := { g with commutes' := fun r ↦ hfg r }
  let e : L ≃ₐ[K] f'.fieldRange := AlgEquiv.ofInjectiveField f'
  have : Normal K f'.fieldRange := Normal.of_algEquiv e
  have hr : (g'.comp e.symm.toAlgHom).fieldRange = f'.fieldRange :=
    AlgHom.fieldRange_of_normal (E := f'.fieldRange) _
  have hmem (x : L) : g' x ∈ f'.range := by
    have h1 : g' x ∈ (g'.comp e.symm.toAlgHom).fieldRange := ⟨e x, by simp⟩
    rw [hr] at h1
    exact h1
  let ρ' : L →ₐ[K] L := e.symm.toAlgHom.comp
    ((g'.codRestrict f'.range hmem).comp (AlgHom.id K L))
  have hρ' (x : L) : f (ρ' x) = g x := by
    have h1 : e (ρ' x) = ⟨g' x, hmem x⟩ := e.apply_symm_apply ⟨g' x, hmem x⟩
    exact congrArg Subtype.val h1
  exact ⟨AlgEquiv.ofBijective ρ' (Algebra.IsAlgebraic.algHom_bijective ρ'), fun x ↦ (hρ' x).symm⟩

/- ### Conjugating a principal crossed homomorphism -/

theorem crossed_conj {G M : Type*} [Group G] [AddCommGroup M] (act : G → M →+ M)
    (hmul : ∀ a b m, act (a * b) m = act a (act b m)) (hone : ∀ m, act 1 m = m)
    (c : G → M) (hc : ∀ a b, c (a * b) = c a + act a (c b))
    (t r s : G) (hrs : t * r = r * s) (Q : M) (hQ : c t = act t Q - Q) :
    c s = act s (act r⁻¹ (Q + c r)) - act r⁻¹ (Q + c r) := by
  have hs : s = r⁻¹ * (t * r) := by rw [hrs, inv_mul_cancel_left]
  have h1 : c 1 = 0 := by
    have := hc 1 1
    rw [mul_one, hone] at this
    exact left_eq_add.mp this
  have hinv : c r⁻¹ = -act r⁻¹ (c r) := by
    have := hc r⁻¹ r
    rw [inv_mul_cancel, h1] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have h2 : act s (act r⁻¹ (Q + c r)) = act r⁻¹ (act t (Q + c r)) := by
    rw [← hmul, ← hmul, hs, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  rw [h2, hs, hc, hc, hinv, hQ]
  simp only [map_add, map_sub]
  abel

/- ### The restriction map of absolute Galois groups -/

universe u

/-- `Field.absoluteGaloisGroup.map f` is restriction along some embedding of algebraic closures
extending `f`. -/
theorem absoluteGaloisGroup_map_spec {K V : Type u} [Field K] [Field V] (f : K →+* V) :
    ∃ g₀ : AlgebraicClosure K →+* AlgebraicClosure V,
      (∀ r : K, g₀ (algebraMap K (AlgebraicClosure K) r) =
        algebraMap V (AlgebraicClosure V) (f r)) ∧
      ∀ (τ : Field.absoluteGaloisGroup V) (x : AlgebraicClosure K),
        g₀ ((Field.absoluteGaloisGroup.map f τ).toAlgHom x) = τ.toAlgHom (g₀ x) := by
  let _ : Algebra K V := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure V := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure V) := g.toAlgebra
  refine ⟨g, fun r ↦ g.commutes r, fun τ x ↦ ?_⟩
  exact AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) (AlgebraicClosure K) x

variable {K : Type u} [Field K] (E : Affine K)

/-- Degree-one cycles of the registry Galois representation, with universes pinned to those of
`WeierstrassCurve.Affine.tateShafarevich`. -/
private abbrev Z1 : Type u := ContinuousCohomology.cocycles.{0, u, u} (Affine.galoisRepresentation E) 1

/-- The projection from cycles to `H¹`. -/
private abbrev cls (z : Z1 E) : continuousCohomology.{0, u, u} 1 (Affine.galoisRepresentation E) :=
  ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1 z

/-- The explicit cocycle of a cycle. -/
private abbrev coc (z : Z1 E) : Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K)) :=
  inhom.{0, u, u} (Affine.galoisRepresentation E) z

theorem cls_sub (z z' : Z1 E) : cls E (z - z') = cls E z - cls E z' :=
  map_sub (ConcreteCategory.hom
    (ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1)) z z'

theorem cls_zero : cls E 0 = 0 :=
  map_zero (ConcreteCategory.hom
    (ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1))

theorem cls_nsmul (n : ℕ) (z : Z1 E) : cls E (n • z) = n • cls E z :=
  map_nsmul (ConcreteCategory.hom
    (ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1)) n z

/-- **Easy direction of the local condition.** If the class of `z` restricts to zero in
`H¹(G_V, E(K̄))`, then `inhom z` is locally trivial at `V` in the sense of the explicit
statement: a witness among global algebraic points is pushed into the local geometric points,
for *every* embedding `j` of algebraic closures. -/
theorem locallyTrivial_of_restriction (z : Z1 E) (V : Type u) [Field V] [Algebra K V]
    (h : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K V))
      (𝟙 _) 1).hom (cls E z) = 0) :
    locallyTrivial E (coc E z) V := by
  intro j
  obtain ⟨(Q : Affine.Point (E⁄(AlgebraicClosure K))), hQ⟩ := inhom_of_map_eq_zero (Field.absoluteGaloisGroup.map (algebraMap K V)) z h
  obtain ⟨g₀, hg₀K, hg₀⟩ := absoluteGaloisGroup_map_spec (algebraMap K V)
  obtain ⟨ρ, hρ⟩ := exists_algEquiv_of_ringHom (K := K) g₀ j.toRingHom (fun r ↦ by
    rw [hg₀K]
    exact (j.commutes r).trans
      (IsScalarTower.algebraMap_apply K V (AlgebraicClosure V) r))
  let ρ' : Field.absoluteGaloisGroup K := ρ
  refine ⟨Affine.Point.map (W' := E) j
    (Affine.Point.map (W' := E) (ρ'⁻¹).toAlgHom (Q + coc E z ρ')), fun τ σ hτσ ↦ ?_⟩
  have hrs : Field.absoluteGaloisGroup.map (algebraMap K V) τ * ρ' = ρ' * σ := by
    apply AlgEquiv.ext
    intro x
    apply g₀.injective
    show g₀ ((Field.absoluteGaloisGroup.map (algebraMap K V) τ).toAlgHom (ρ x)) = g₀ (ρ (σ.toAlgHom x))
    rw [hg₀, ← hρ, ← hρ]
    exact hτσ x
  have key := crossed_conj (fun a : Field.absoluteGaloisGroup K ↦
      Affine.Point.map (W' := E) a.toAlgHom)
    (fun a b m ↦ (Affine.Point.map_map (W' := E) b.toAlgHom a.toAlgHom m).symm)
    (fun m ↦ Affine.Point.map_id' m)
    (coc E z) (fun a b ↦ inhom_mul z a b)
    (Field.absoluteGaloisGroup.map (algebraMap K V) τ) ρ' σ hrs Q (hQ τ)
  have hcomp : j.comp σ.toAlgHom = (τ.restrictScalars K).toAlgHom.comp j :=
    AlgHom.ext fun x ↦ (hτσ x).symm
  have e1 (R : Affine.Point (E⁄(AlgebraicClosure K))) :
      Affine.Point.map (W' := E) j (Affine.Point.map (W' := E) σ.toAlgHom R) =
        Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom
          (Affine.Point.map (W' := E) j R) := by
    rw [Affine.Point.map_map, Affine.Point.map_map, hcomp]
  rw [key, map_sub, e1]

theorem sub_coboundary (z z' : Z1 E) (h : cls E z = cls E z') :
    ∃ P : Affine.Point (E⁄(AlgebraicClosure K)), ∀ σ : Field.absoluteGaloisGroup K,
      coc E z σ - coc E z' σ = Affine.Point.map (W' := E) σ.toAlgHom P - P := by
  have h0 : cls E (z - z') = 0 := by rw [cls_sub, h, sub_self]
  obtain ⟨a, ha⟩ := inhom_of_π_eq_zero _ h0
  exact ⟨a, fun σ ↦ (inhom_sub z z' σ).symm.trans (ha σ)⟩

theorem π_surjective (x : continuousCohomology.{0, u, u} 1 (Affine.galoisRepresentation E)) :
    ∃ z : Z1 E, cls E z = x :=
  π_one_surjective.{0, u, u} (Affine.galoisRepresentation E) x

variable [NumberField K]

/-- The explicit locally trivial cocycle of a cycle whose class is in the registry group. -/
private def toCocycle (z : Z1 E) (hz : cls E z ∈ E.tateShafarevich) :
    locallyTrivialCocycles E := by
  refine ⟨coc E z, fun P ↦ ?_, fun σ τ ↦ inhom_mul z σ τ, fun v ↦ ?_, fun v ↦ ?_⟩
  · have : DiscreteTopology (Affine.galoisRepresentation E).V :=
      ⟨(Affine.galoisRepresentation E).hV3.ext_iff.mpr fun _ ↦ Iff.rfl⟩
    exact (continuous_inhom z).isOpen_preimage {P} (isOpen_discrete _)
  · exact locallyTrivial_of_restriction E z _ ((mem_tateShafarevich _ _ _ _).mp hz.1 v)
  · exact locallyTrivial_of_restriction E z _ ((mem_tateShafarevich _ _ _ _).mp hz.2 v)

/-- **The comparison map** from the registry Tate–Shafarevich group to the explicit quotient. -/
private def shaMap (x : E.tateShafarevich) : sha E :=
  Quot.mk _ (toCocycle E (π_surjective E x.1).choose
    ((π_surjective E x.1).choose_spec.symm ▸ x.2))

theorem shaMap_mk (z : Z1 E) (hz : cls E z ∈ E.tateShafarevich) :
    shaMap E ⟨cls E z, hz⟩ = Quot.mk _ (toCocycle E z hz) :=
  Quot.sound (sub_coboundary E _ _ (π_surjective E (cls E z)).choose_spec)

/-- **Injectivity.** If two registry classes have explicit cocycles differing by a global
coboundary `σ P - P`, they are equal in continuous cohomology. -/
theorem shaMap_injective : Function.Injective (shaMap E) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  obtain ⟨z, rfl⟩ := π_surjective E x
  obtain ⟨z', rfl⟩ := π_surjective E y
  rw [shaMap_mk, shaMap_mk] at h
  obtain ⟨P, hP⟩ := (sha_eq_iff _ _).mp h
  apply Subtype.ext
  have h0 : cls E (z - z') = 0 :=
    π_eq_zero_of_inhom _ P (fun σ ↦ (inhom_sub z z' σ).trans (hP σ))
  rw [cls_sub] at h0
  exact sub_eq_zero.mp h0

theorem shaMap_zero : shaMap E 0 = shaZero E := by
  have h1 : (0 : E.tateShafarevich) =
      ⟨cls E 0, by rw [cls_zero]; exact zero_mem _⟩ := Subtype.ext (cls_zero E).symm
  rw [h1, shaMap_mk]
  exact congrArg (Quot.mk _) (Subtype.ext (funext fun σ ↦ inhom_zero σ))

theorem shaMap_nsmul (n : ℕ) (x : E.tateShafarevich) :
    shaMap E (n • x) = shaMultiple n (shaMap E x) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨z, rfl⟩ := π_surjective E x
  have h1 : n • (⟨cls E z, hx⟩ : E.tateShafarevich) =
      ⟨cls E (n • z), by rw [cls_nsmul]; exact nsmul_mem hx n⟩ :=
    Subtype.ext (cls_nsmul E n z).symm
  rw [h1, shaMap_mk, shaMap_mk]
  exact congrArg (Quot.mk _) (Subtype.ext (funext fun σ ↦ inhom_nsmul n z σ))

end

end BSDResearch.ShaBridge

end
/- ===== end ShaBridge.lean ===== -/

section
namespace BSDResearch
open WeierstrassCurve NumberField OMA.S_wp_birch_and_swinnerton_dyer_conjecture
namespace ShaBridge

universe u

variable {K : Type u} [Field K] [NumberField K] (E : Affine K)

/-- The comparison map sends registry classes killed by `n` to explicit classes killed by `n`. -/
theorem shaMultiple_shaMap_of_nsmul {n : ℕ} (x : E.tateShafarevich) (hx : n • x = 0) :
    shaMultiple n (shaMap E x) = shaZero E := by
  rw [← shaMap_nsmul, hx, shaMap_zero]

/-- The injection of `n`-torsion: registry `Ш(E)[n]` into the explicit cocycle quotient's `[n]`. -/
private noncomputable def torsionMap (n : ℕ) (x : {x : E.tateShafarevich // n • x = 0}) :
    {a : sha E // shaMultiple n a = shaZero E} :=
  ⟨shaMap E x.1, shaMultiple_shaMap_of_nsmul E x.1 x.2⟩

theorem torsionMap_injective (n : ℕ) : Function.Injective (torsionMap E n) :=
  fun _ _ h ↦ Subtype.ext (shaMap_injective E (congrArg Subtype.val h))

/-- **Finiteness transfer.** If the classes of the explicit locally trivial cocycle quotient
killed by `n` form a finite set, so do the classes of the registry Tate-Shafarevich group killed
by `n`. No hypothesis on `E` (not even that it is elliptic). -/
theorem finite_registry_torsion_of_explicit (n : ℕ)
    (h : Finite {a : sha E // shaMultiple n a = shaZero E}) :
    Finite {x : E.tateShafarevich // n • x = 0} :=
  Finite.of_injective (torsionMap E n) (torsionMap_injective E n)

end ShaBridge

end BSDResearch
end

namespace OMA_B6_Core

open WeierstrassCurve NumberField IsDedekindDomain
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open BSDResearch BSDResearch.TwoDescent
open scoped Classical

noncomputable section PrimePDescent

variable {K : Type*} [Field K] [NumberField K]

private abbrev CK (K : Type*) [Field K] := AlgebraicClosure K
private abbrev GK (K : Type*) [Field K] := Gal(CK K/K)

local instance : IsGalois K (CK K) := IsGalois.mk

local instance intermediateNumberField (F : IntermediateField K (CK K)) [FiniteDimensional K F] :
    NumberField F :=
  NumberField.of_module_finite K F

/-- Local unramifiedness hypothesis parameterized over an arbitrary number field `K`. -/
private def LocalUnramP (E : Affine K) (p : ℕ) : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 K))
    (A : ValuationSubring (AlgebraicClosure (v.adicCompletion K))),
    (A.comap (algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K)))).toSubring =
      (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)).range →
    A.valuation (algebraMap K (AlgebraicClosure (v.adicCompletion K)) E.a₁) ≤ 1 →
    A.valuation (algebraMap K (AlgebraicClosure (v.adicCompletion K)) E.a₂) ≤ 1 →
    A.valuation (algebraMap K (AlgebraicClosure (v.adicCompletion K)) E.a₃) ≤ 1 →
    A.valuation (algebraMap K (AlgebraicClosure (v.adicCompletion K)) E.a₄) ≤ 1 →
    A.valuation (algebraMap K (AlgebraicClosure (v.adicCompletion K)) E.a₆) ≤ 1 →
    A.valuation (algebraMap K (AlgebraicClosure (v.adicCompletion K)) E.Δ) = 1 →
    A.valuation (p : AlgebraicClosure (v.adicCompletion K)) = 1 →
  ∀ (F : IntermediateField (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))),
    FiniteDimensional (v.adicCompletion K) F →
  ∀ (Q : Affine.Point (E⁄(AlgebraicClosure (v.adicCompletion K))))
    (s : AlgebraicClosure (v.adicCompletion K)),
    s ≠ 0 → s ^ p ∈ F →
    (∀ τ : Gal(AlgebraicClosure (v.adicCompletion K)/(v.adicCompletion K)),
      τ ∈ F.fixingSubgroup →
      p • (Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom Q - Q) = 0) →
    (∀ τ : Gal(AlgebraicClosure (v.adicCompletion K)/(v.adicCompletion K)),
      τ ∈ F.fixingSubgroup →
      Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom Q = Q → τ s = s) →
    ∃ c : F, c ≠ 0 ∧
      A.valuation (s ^ p) = A.valuation (c : AlgebraicClosure (v.adicCompletion K)) ^ p

/-- Existence of a primitive `p`-th root of unity in `K̄`. -/
private lemma exists_prim_root (p : ℕ) (hp : p.Prime) :
    ∃ ζ : CK K, ζ ^ p = 1 ∧ ζ ≠ 1 := by
  let Φ : Polynomial (CK K) := ∑ i ∈ Finset.range p, Polynomial.X ^ i
  have hp2 : 2 ≤ p := hp.two_le
  have hdeg : Φ.natDegree = p - 1 := by
    have hlead : Φ.coeff (p - 1) = 1 := by
      simp [Φ, Polynomial.coeff_X_pow, Finset.mem_range.mpr (Nat.sub_lt hp.pos one_pos)]
    have hle : Φ.natDegree ≤ p - 1 := by
      refine Polynomial.natDegree_sum_le _ _ |>.trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
      dsimp only [Function.comp_apply]
      rw [Polynomial.natDegree_X_pow]
      exact Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hlead]; exact one_ne_zero))
  have hΦ0 : Φ ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdeg
    omega
  have hdeg_ne : Φ.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hΦ0, hdeg]
    exact_mod_cast (show p - 1 ≠ 0 by omega)
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root Φ hdeg_ne
  have hprod : (ζ - 1) * Φ.eval ζ = ζ ^ p - 1 := by
    simp only [Φ, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_geom_sum ζ p
  have hpow : ζ ^ p = 1 := by
    have h0 : ζ ^ p - 1 = 0 := by
      rw [← hprod, Polynomial.IsRoot.def.mp hζ, mul_zero]
    exact sub_eq_zero.mp h0
  have hne1 : ζ ≠ 1 := by
    intro h1
    have hev : Φ.eval 1 = (p : CK K) := by
      simp [Φ, Polynomial.eval_finsetSum]
    have h0 : (p : CK K) = 0 := by rw [← hev, ← h1]; exact Polynomial.IsRoot.def.mp hζ
    exact hp.ne_zero (Nat.cast_eq_zero.mp h0)
  exact ⟨ζ, hpow, hne1⟩

/-- Coordinates of `E[p](K̄)` together with the `p`-th roots of unity in `K̄`. -/
private def torsionCoords (E : Affine K) (p : ℕ) : Set (CK K) :=
  {z : CK K | z ^ p = 1} ∪
  {x : CK K | ∃ (y : CK K) (h : Affine.Nonsingular (E⁄(CK K)) x y), p • Affine.Point.some x y h = 0} ∪
  {y : CK K | ∃ (x : CK K) (h : Affine.Nonsingular (E⁄(CK K)) x y), p • Affine.Point.some x y h = 0}

private def divFieldP (E : Affine K) (p : ℕ) : IntermediateField K (CK K) :=
  IntermediateField.adjoin K (torsionCoords E p)

private lemma torsionCoords_finite (E : Affine K) (p : ℕ) (hp : p.Prime)
    (hfin : Finite {P : Affine.Point (E⁄(CK K)) // p • P = 0}) :
    (torsionCoords E p).Finite := by
  have hroots : {z : CK K | z ^ p = 1}.Finite := by
    let f : Polynomial (CK K) := Polynomial.X ^ p - 1
    have hf : f ≠ 0 := by
      intro h
      have h1 := congrArg (fun q : Polynomial (CK K) ↦ q.coeff p) h
      simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte,
        Polynomial.coeff_one, hp.ne_zero, Polynomial.coeff_zero, sub_zero] at h1
      exact one_ne_zero h1
    refine (f.roots.toFinset.finite_toSet).subset fun z hz ↦ ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf,
      Polynomial.IsRoot.def, f, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    exact sub_eq_zero.mpr hz
  let getX : {P : Affine.Point (E⁄(CK K)) // p • P = 0} → CK K := fun P ↦
    match P.1 with | .zero => 0 | .some x _ _ => x
  let getY : {P : Affine.Point (E⁄(CK K)) // p • P = 0} → CK K := fun P ↦
    match P.1 with | .zero => 0 | .some _ y _ => y
  have hx : {x : CK K | ∃ (y : CK K) (h : Affine.Nonsingular (E⁄(CK K)) x y),
      p • Affine.Point.some x y h = 0}.Finite :=
    (Set.finite_range getX).subset fun x ⟨y, h, hp0⟩ ↦ ⟨⟨.some x y h, hp0⟩, rfl⟩
  have hy : {y : CK K | ∃ (x : CK K) (h : Affine.Nonsingular (E⁄(CK K)) x y),
      p • Affine.Point.some x y h = 0}.Finite :=
    (Set.finite_range getY).subset fun y ⟨x, h, hp0⟩ ↦ ⟨⟨.some x y h, hp0⟩, rfl⟩
  exact (hroots.union hx).union hy

private lemma divFieldP_finiteDimensional (E : Affine K) (p : ℕ) (hp : p.Prime)
    (hfin : Finite {P : Affine.Point (E⁄(CK K)) // p • P = 0}) :
    FiniteDimensional K (divFieldP E p) := by
  have : Finite (torsionCoords E p) := (torsionCoords_finite E p hp hfin).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x

private lemma divFieldP_normal (E : Affine K) (p : ℕ) :
    Normal K (divFieldP E p) := by
  refine IntermediateField.normal_iff_forall_map_le.mpr fun σ ↦ ?_
  rw [divFieldP, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
  rintro _ ⟨z, hz, rfl⟩
  refine IntermediateField.subset_adjoin K _ ?_
  rcases hz with (hz | ⟨y, h, hp0⟩) | ⟨x, h, hp0⟩
  · left; left
    change (σ z) ^ p = 1
    rw [← map_pow, hz, map_one]
  · left; right
    have hm : Affine.Point.map (W' := E) σ (.some z y h) =
        .some (σ z) (σ y) ((E.baseChange_nonsingular σ.injective z y).mpr h) := rfl
    refine ⟨σ y, (E.baseChange_nonsingular σ.injective z y).mpr h, ?_⟩
    rw [← hm, ← map_nsmul, hp0, map_zero]
  · right
    have hm : Affine.Point.map (W' := E) σ (.some x z h) =
        .some (σ x) (σ z) ((E.baseChange_nonsingular σ.injective x z).mpr h) := rfl
    refine ⟨σ x, (E.baseChange_nonsingular σ.injective x z).mpr h, ?_⟩
    rw [← hm, ← map_nsmul, hp0, map_zero]

omit [NumberField K] in
private lemma torsion_fixed_p (E : Affine K) (p : ℕ) {σ : GK K}
    (hσ : σ ∈ (divFieldP E p).fixingSubgroup)
    (P : Affine.Point (E⁄(CK K))) (hP : p • P = 0) :
    Affine.Point.map (W' := E) σ.toAlgHom P = P := by
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  cases P with
  | zero => exact map_zero _
  | some x y h =>
    have hx : σ x = x := hσ x (IntermediateField.subset_adjoin K _ (Or.inl (Or.inr ⟨y, h, hP⟩)))
    have hy : σ y = y := hσ y (IntermediateField.subset_adjoin K _ (Or.inr ⟨x, h, hP⟩))
    simp only [Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨hx, hy⟩

/-- Additive subgroup `E[p](K̄)` as a `ZMod p`-vector space. -/
private def torsionSubgroup (E : Affine K) (p : ℕ) : AddSubgroup (Affine.Point (E⁄(CK K))) where
  carrier := {P | p • P = 0}
  add_mem' {P Q} hP hQ := by
    change p • (P + Q) = 0
    rw [nsmul_add, hP, hQ, add_zero]
  zero_mem' := nsmul_zero p
  neg_mem' {P} hP := by
    change p • (-P) = 0
    have h : p • (-P) + p • P = 0 := by rw [← nsmul_add, neg_add_cancel, nsmul_zero]
    rw [hP, add_zero] at h
    exact h

omit [NumberField K] in
private lemma zmod_smul_add {p : ℕ} (hp : p.Prime) {E : Affine K}
    (a b : ZMod p) (P : torsionSubgroup E p) :
    (a + b).val • P.1 = a.val • P.1 + b.val • P.1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [ZMod.val_add, ← add_nsmul]
  have hdiv : p * ((a.val + b.val) / p) + (a.val + b.val) % p = a.val + b.val :=
    Nat.div_add_mod _ p
  have h0 : (p * ((a.val + b.val) / p)) • P.1 = 0 := by
    rw [mul_comm, mul_nsmul', P.2, nsmul_zero]
  conv_rhs => rw [← hdiv, add_nsmul, h0, zero_add]

omit [NumberField K] in
private lemma zmod_smul_mul {p : ℕ} (hp : p.Prime) {E : Affine K}
    (a b : ZMod p) (P : torsionSubgroup E p) :
    (a * b).val • P.1 = a.val • (b.val • P.1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [ZMod.val_mul, ← mul_nsmul']
  have hdiv : p * ((a.val * b.val) / p) + (a.val * b.val) % p = a.val * b.val :=
    Nat.div_add_mod _ p
  have h0 : (p * ((a.val * b.val) / p)) • P.1 = 0 := by
    rw [mul_comm, mul_nsmul', P.2, nsmul_zero]
  conv_rhs => rw [← hdiv, add_nsmul, h0, zero_add]

private abbrev torsionModule (E : Affine K) (p : ℕ) (hp : p.Prime) :
    Module (ZMod p) (torsionSubgroup E p) :=
  have : NeZero p := ⟨hp.ne_zero⟩
  { smul := fun a P ↦ ⟨a.val • P.1, by
      change p • (a.val • P.1) = 0
      rw [← mul_nsmul', mul_comm, mul_nsmul', P.2, nsmul_zero]⟩
    one_smul := fun P ↦ by
      apply Subtype.ext
      change (1 : ZMod p).val • P.1 = P.1
      rw [ZMod.val_one'' hp.ne_one, one_nsmul]
    mul_smul := fun a b P ↦ Subtype.ext (zmod_smul_mul hp a b P)
    smul_zero := fun a ↦ Subtype.ext (nsmul_zero a.val)
    smul_add := fun a P Q ↦ Subtype.ext (nsmul_add P.1 Q.1 a.val)
    add_smul := fun a b P ↦ Subtype.ext (zmod_smul_add hp a b P)
    zero_smul := fun P ↦ by
      apply Subtype.ext
      change (0 : ZMod p).val • P.1 = 0
      rw [ZMod.val_zero, zero_nsmul] }

/-- Prime-`p` Kummer descent via Hilbert 90 / Lagrange resolvent over `F = K(E[p], ζ_p)`. -/
private lemma exists_descent_radical_p (E : Affine K) (p : ℕ) (hp : p.Prime)
    [FiniteDimensional K (divFieldP E p)]
    (d : locallyTrivialCocycles E) (hd : ∀ σ, p • d.val σ = 0)
    (σ : GK K) (hσ : σ ∈ (divFieldP E p).fixingSubgroup) (hne : d.val σ ≠ 0) :
    ∃ s : CK K, s ≠ 0 ∧ s ^ p ∈ divFieldP E p ∧ σ s ≠ s ∧
      ∀ τ ∈ (divFieldP E p).fixingSubgroup, d.val τ = 0 → τ s = s := by
  set F := divFieldP E p with hF
  have : Fact p.Prime := ⟨hp⟩
  let _ : Module (ZMod p) (torsionSubgroup E p) := torsionModule E p hp
  have hom : ∀ τ₁ : GK K, τ₁ ∈ F.fixingSubgroup → ∀ τ₂ : GK K,
      d.val (τ₁ * τ₂ : GK K) = d.val τ₁ + d.val τ₂ := by
    intro τ₁ h₁ τ₂
    refine (d.property.2.1 τ₁ τ₂).trans ?_
    congr 1
    exact torsion_fixed_p E p h₁ _ (hd τ₂)
  have hd1 : d.val (1 : GK K) = 0 := by
    have hh := hom 1 (one_mem _) 1
    rw [mul_one] at hh
    exact add_left_cancel (a := d.val 1) (by rw [add_zero]; exact hh.symm)
  have hd_inv : ∀ τ ∈ F.fixingSubgroup, d.val (τ⁻¹ : GK K) = -d.val τ := by
    intro τ hτ
    have hh := hom τ⁻¹ (inv_mem hτ) τ
    rw [inv_mul_cancel, hd1] at hh
    exact eq_neg_of_add_eq_zero_left hh.symm
  have hd_pow : ∀ (k : ℕ) (τ : GK K), τ ∈ F.fixingSubgroup → d.val (τ ^ k : GK K) = k • d.val τ := by
    intro k τ hτ
    induction k with
    | zero => simpa using hd1
    | succ k ih =>
      rw [pow_succ', hom τ hτ, ih, succ_nsmul']
  let v₀ : torsionSubgroup E p := ⟨d.val σ, hd σ⟩
  have hv₀ : v₀ ≠ 0 := fun h ↦ hne (congrArg Subtype.val h)
  let B := Module.Basis.ofVectorSpace (ZMod p) (torsionSubgroup E p)
  have hrepr : B.repr v₀ ≠ 0 := fun h ↦ hv₀ (B.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i₀, hi₀⟩ : ∃ i, B.repr v₀ i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrepr (Finsupp.ext hall)
  let φ : torsionSubgroup E p →ₗ[ZMod p] ZMod p :=
    (B.repr v₀ i₀)⁻¹ • B.coord i₀
  have hφσ : φ v₀ = 1 := by
    simp only [φ, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hi₀
  have hφ_mul : ∀ τ₁ ∈ F.fixingSubgroup, ∀ τ₂ ∈ F.fixingSubgroup,
      φ ⟨d.val (τ₁ * τ₂ : GK K), hd _⟩ = φ ⟨d.val τ₁, hd τ₁⟩ + φ ⟨d.val τ₂, hd τ₂⟩ := by
    intro τ₁ h₁ τ₂ h₂
    have heq : (⟨d.val (τ₁ * τ₂ : GK K), hd _⟩ : torsionSubgroup E p) =
        ⟨d.val τ₁, hd τ₁⟩ + ⟨d.val τ₂, hd τ₂⟩ := Subtype.ext (hom τ₁ h₁ τ₂)
    rw [heq, map_add]
  have hφ_pow : ∀ (k : ℕ), φ ⟨d.val (σ ^ k : GK K), hd _⟩ = (k : ZMod p) := by
    intro k
    have heq : (⟨d.val (σ ^ k : GK K), hd _⟩ : torsionSubgroup E p) = k • v₀ := by
      apply Subtype.ext
      exact hd_pow k σ hσ
    rw [heq, map_nsmul, hφσ, nsmul_eq_mul, mul_one]
  let H' : Subgroup (GK K) :=
    { carrier := {τ | τ ∈ F.fixingSubgroup ∧ φ ⟨d.val τ, hd τ⟩ = 0}
      mul_mem' := fun {a b} ⟨ha, hφa⟩ ⟨hb, hφb⟩ ↦
        ⟨mul_mem ha hb, by rw [hφ_mul a ha b hb, hφa, hφb, add_zero]⟩
      one_mem' := ⟨one_mem _, by
        have : (⟨d.val (1 : GK K), hd 1⟩ : torsionSubgroup E p) = 0 := Subtype.ext hd1
        rw [this, map_zero]⟩
      inv_mem' := fun {a} ⟨ha, hφa⟩ ↦ ⟨inv_mem ha, by
        have heq : (⟨d.val (a⁻¹ : GK K), hd _⟩ : torsionSubgroup E p) = -⟨d.val a, hd a⟩ :=
          Subtype.ext (hd_inv a ha)
        rw [heq, map_neg, hφa, neg_zero]⟩ }
  have hH'_open : IsOpen (H' : Set (GK K)) := by
    have hset : (H' : Set (GK K)) = (F.fixingSubgroup : Set (GK K)) ∩
        ⋃ P : {P : torsionSubgroup E p // φ P = 0}, {τ : GK K | d.val τ = P.1.1} := by
      ext τ
      simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, H']
      constructor
      · rintro ⟨hτ, hφ⟩
        exact ⟨hτ, ⟨⟨d.val τ, hd τ⟩, hφ⟩, rfl⟩
      · rintro ⟨hτ, ⟨P, hP⟩, hτP⟩
        refine ⟨hτ, ?_⟩
        have : (⟨d.val τ, hd τ⟩ : torsionSubgroup E p) = P := Subtype.ext hτP
        rw [this, hP]
    rw [hset]
    exact (IntermediateField.fixingSubgroup_isOpen F).inter
      (isOpen_iUnion fun P ↦ d.property.1 P.1.1)
  let M : IntermediateField K (CK K) := IntermediateField.fixedField H'
  have hM_fix : M.fixingSubgroup = H' :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨H', H'.isClosed_of_isOpen hH'_open⟩ : ClosedSubgroup (GK K))
  let g : Fin p → (M →ₐ[K] CK K) := fun k ↦ (σ ^ k.val).toAlgHom.comp M.val
  have hg_inj : Function.Injective g := by
    intro i j hij
    wlog hle : i.val ≤ j.val generalizing i j
    · exact (this hij.symm (le_of_not_ge hle)).symm
    have hfixM : σ ^ (j.val - i.val) ∈ M.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have heq := congrArg (fun f : M →ₐ[K] CK K ↦ f ⟨x, hx⟩) hij
      change (σ ^ i.val) x = (σ ^ j.val) x at heq
      have hpow : σ ^ j.val = σ ^ i.val * σ ^ (j.val - i.val) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [hpow, AlgEquiv.mul_apply] at heq
      exact (σ ^ i.val).injective heq.symm
    rw [hM_fix] at hfixM
    have h0 : ((j.val - i.val : ℕ) : ZMod p) = 0 := by
      rw [← hφ_pow (j.val - i.val)]
      exact hfixM.2
    have hdvd : p ∣ j.val - i.val := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hlt : j.val - i.val < p := Nat.sub_lt_of_lt j.isLt
    have hsub0 : j.val - i.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact Fin.ext (by omega)
  have hlin : LinearIndependent (CK K) (fun k : Fin p ↦ (g k).toLinearMap) :=
    (linearIndependent_algHom_toLinearMap K M (CK K)).comp g hg_inj
  obtain ⟨ζ, hζp, hζne1⟩ := exists_prim_root (K := K) p hp
  have hζF : ζ ∈ F := IntermediateField.subset_adjoin K _ (Or.inl (Or.inl hζp))
  have hζ_fix : ∀ τ ∈ F.fixingSubgroup, τ ζ = ζ := fun τ hτ ↦
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ ζ hζF
  have hsum_ne : (∑ k : Fin p, ζ ^ (p - k.val) • (g k).toLinearMap) ≠ 0 := by
    intro hzero
    have hcoeff := Fintype.linearIndependent_iff.mp hlin (fun k : Fin p ↦ ζ ^ (p - k.val)) hzero
      ⟨0, hp.pos⟩
    simp only [Nat.sub_zero, hζp] at hcoeff
    exact one_ne_zero hcoeff
  obtain ⟨x, hxne⟩ : ∃ x : M, (∑ k : Fin p, ζ ^ (p - k.val) • (g k).toLinearMap) x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hsum_ne (LinearMap.ext hall)
  set s : CK K := ∑ k : Fin p, ζ ^ (p - k.val) * (σ ^ k.val) (x : CK K) with hs_def
  have hs0 : s ≠ 0 := by
    rw [LinearMap.sum_apply] at hxne
    exact hxne
  have hσp_H : σ ^ p ∈ H' := ⟨pow_mem hσ p, by rw [hφ_pow p, ZMod.natCast_self]⟩
  have hσpx : (σ ^ p) (x : CK K) = (x : CK K) :=
    (IntermediateField.mem_fixedField_iff H' _).mp x.property (σ ^ p) hσp_H
  have hσs : σ s = ζ * s := by
    have h1 : σ s = ∑ k : Fin p, ζ ^ (p - k.val) * (σ ^ (k.val + 1)) (x : CK K) := by
      rw [hs_def, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_pow, hζ_fix σ hσ, pow_succ', AlgEquiv.mul_apply]
    have h2 : ζ * s = ∑ k : Fin p, ζ ^ (p - k.val + 1) * (σ ^ k.val) (x : CK K) := by
      rw [hs_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, pow_succ', mul_comm ζ]
    rw [h1, h2]
    let e : Fin p ≃ Fin p :=
      { toFun := fun k ↦ ⟨(k.val + 1) % p, Nat.mod_lt _ hp.pos⟩
        invFun := fun k ↦ ⟨(k.val + p - 1) % p, Nat.mod_lt _ hp.pos⟩
        left_inv := fun k ↦ by
          apply Fin.ext; dsimp
          by_cases hk : k.val + 1 < p
          · rw [Nat.mod_eq_of_lt hk]
            have : k.val + 1 + p - 1 = k.val + p := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
          · have hk' : k.val + 1 = p := by omega
            rw [hk', Nat.mod_self, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hp.pos one_pos)]
            omega
        right_inv := fun k ↦ by
          apply Fin.ext; dsimp
          by_cases hk : k.val = 0
          · rw [hk, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hp.pos one_pos)]
            have : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
            rw [this, Nat.mod_self]
          · have h1' : k.val + p - 1 = (k.val - 1) + p := by omega
            have hlt' : k.val - 1 < p := by omega
            rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
            have h2' : k.val - 1 + 1 = k.val := by omega
            rw [h2', Nat.mod_eq_of_lt k.isLt] }
    refine Fintype.sum_equiv e _ _ fun k ↦ ?_
    by_cases hk : k.val + 1 < p
    · have hek : (e k).val = k.val + 1 := Nat.mod_eq_of_lt hk
      rw [hek]
      have hexp : p - (k.val + 1) + 1 = p - k.val := by omega
      rw [hexp]
    · have hk' : k.val + 1 = p := by omega
      have hek : (e k).val = 0 := by simp [e, hk']
      rw [hek, hk', hσpx, pow_zero, AlgEquiv.one_apply]
      have hexp1 : p - k.val = 1 := by omega
      rw [hexp1, pow_one, Nat.sub_zero, pow_succ, hζp, one_mul]
  have hconj : ∀ (k : ℕ) (h : GK K), h ∈ H' → (σ ^ k)⁻¹ * h * (σ ^ k) ∈ H' := by
    intro k h hh
    have hsk : σ ^ k ∈ F.fixingSubgroup := pow_mem hσ k
    refine ⟨mul_mem (mul_mem (inv_mem hsk) hh.1) hsk, ?_⟩
    rw [hφ_mul _ (mul_mem (inv_mem hsk) hh.1) _ hsk,
      hφ_mul _ (inv_mem hsk) _ hh.1, hh.2, add_zero]
    have hinv_eq : (⟨d.val ((σ ^ k)⁻¹ : GK K), hd _⟩ : torsionSubgroup E p) =
        -⟨d.val (σ ^ k : GK K), hd _⟩ := Subtype.ext (hd_inv _ hsk)
    rw [hinv_eq, map_neg, neg_add_cancel]
  have hs_H : ∀ h ∈ H', h s = s := by
    intro h hh
    rw [hs_def, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, hζ_fix h hh.1]
    congr 1
    have hfix := (IntermediateField.mem_fixedField_iff H' _).mp x.property _ (hconj k.val h hh)
    have h2 := congrArg (σ ^ k.val) hfix
    simpa [mul_assoc] using h2
  have hτs : ∀ τ ∈ F.fixingSubgroup, τ s = ζ ^ (φ ⟨d.val τ, hd τ⟩).val * s := by
    intro τ hτ
    set j : ℕ := (φ ⟨d.val τ, hd τ⟩).val with hj
    have hrem : (σ ^ j)⁻¹ * τ ∈ H' := by
      have hsj : σ ^ j ∈ F.fixingSubgroup := pow_mem hσ j
      refine ⟨mul_mem (inv_mem hsj) hτ, ?_⟩
      rw [hφ_mul _ (inv_mem hsj) _ hτ]
      have hinv_eq : (⟨d.val ((σ ^ j)⁻¹ : GK K), hd _⟩ : torsionSubgroup E p) =
          -⟨d.val (σ ^ j : GK K), hd _⟩ := Subtype.ext (hd_inv _ hsj)
      rw [hinv_eq, map_neg, hφ_pow j, ZMod.natCast_zmod_val, neg_add_cancel]
    have hσpow : ∀ m : ℕ, (σ ^ m) s = ζ ^ m * s := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hζ_fix σ hσ, hσs, pow_succ']
        ring
    have hτeq : τ = σ ^ j * ((σ ^ j)⁻¹ * τ) := by group
    rw [hτeq, AlgEquiv.mul_apply, hs_H _ hrem, hσpow j]
  have hspF : s ^ p ∈ F := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup F, IntermediateField.mem_fixedField_iff]
    intro τ hτ
    rw [map_pow, hτs τ hτ, mul_pow, ← pow_mul, mul_comm _ p, pow_mul, hζp, one_pow, one_mul]
  have hσs_ne : σ s ≠ s := by
    rw [hσs]
    intro h
    have h1 : (ζ - 1) * s = 0 := by linear_combination h
    exact (mul_eq_zero.mp h1).elim (sub_ne_zero.mpr hζne1) hs0
  refine ⟨s, hs0, hspF, hσs_ne, fun τ hτ h0 ↦ ?_⟩
  have hφ0 : φ ⟨d.val τ, hd τ⟩ = 0 := by
    have : (⟨d.val τ, hd τ⟩ : torsionSubgroup E p) = 0 := Subtype.ext h0
    rw [this, map_zero]
  exact hs_H τ ⟨hτ, hφ0⟩

private def GoodPrimeP (E : Affine K) (p : ℕ) (F : IntermediateField K (CK K))
    [FiniteDimensional K F] (w : HeightOneSpectrum (𝓞 F)) : Prop :=
  w.valuation F (algebraMap K F E.a₁) ≤ 1 ∧
  w.valuation F (algebraMap K F E.a₂) ≤ 1 ∧
  w.valuation F (algebraMap K F E.a₃) ≤ 1 ∧
  w.valuation F (algebraMap K F E.a₄) ≤ 1 ∧
  w.valuation F (algebraMap K F E.a₆) ≤ 1 ∧
  w.valuation F (algebraMap K F E.Δ) = 1 ∧
  w.valuation F (p : F) = 1

private lemma finite_not_goodPrimeP (E : Affine K) [E.IsElliptic] (p : ℕ) (hp : p.Prime)
    (F : IntermediateField K (CK K)) [FiniteDimensional K F] :
    {w : HeightOneSpectrum (𝓞 F) | ¬ GoodPrimeP E p F w}.Finite := by
  have hle : ∀ x : F, {w : HeightOneSpectrum (𝓞 F) | ¬ w.valuation F x ≤ 1}.Finite := by
    intro x
    by_cases hx : x = 0
    · subst hx
      exact Set.finite_empty.subset fun w hw ↦ hw (by rw [map_zero]; exact zero_le)
    · exact (HeightOneSpectrum.finite_setOf_valuation_ne_one hx).subset fun w hw h1 ↦ hw h1.le
  have hΔ : algebraMap K F E.Δ ≠ 0 := (map_ne_zero _).mpr E.isUnit_Δ.ne_zero
  have hpF : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine ((((((hle (algebraMap K F E.a₁)).union (hle (algebraMap K F E.a₂))).union
    (hle (algebraMap K F E.a₃))).union (hle (algebraMap K F E.a₄))).union
    (hle (algebraMap K F E.a₆))).union
    (HeightOneSpectrum.finite_setOf_valuation_ne_one hΔ)).union
    (HeightOneSpectrum.finite_setOf_valuation_ne_one hpF) |>.subset fun w hw ↦ ?_
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
  exact hw ⟨hcon.1.1.1.1.1.1, hcon.1.1.1.1.1.2, hcon.1.1.1.1.2, hcon.1.1.1.2,
    hcon.1.1.2, hcon.1.2, hcon.2⟩

/-- Transfer `LocalUnramP` to global `p`-divisibility at `w`. -/
private lemma radical_p_dvd (E : Affine K) [E.IsElliptic] (p : ℕ) (hp : p.Prime)
    (hloc : LocalUnramP E p)
    (F : IntermediateField K (CK K)) [FiniteDimensional K F] [IsGalois K F]
    (d : locallyTrivialCocycles E) (hd : ∀ σ, p • d.val σ = 0)
    {s : CK K} (a : F) (ha : (a : CK K) = s ^ p) (ha0 : a ≠ 0)
    (hfix : ∀ τ ∈ F.fixingSubgroup, d.val τ = 0 → τ s = s)
    (w : HeightOneSpectrum (𝓞 F)) (hgood : GoodPrimeP E p F w) :
    (p : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero (Units.mk0 a ha0)) := by
  obtain ⟨v, j, A, hA, hint, hlt⟩ := exists_centred_valuation F w
  set val := A.valuation with hval
  let u : Valuation F A.ValueGroup :=
    val.comap ((j : CK K →+* AlgebraicClosure (v.adicCompletion K)).comp (algebraMap F (CK K)))
  have hu : ∀ z : F, u z = val (j (z : CK K)) := fun _ ↦ rfl
  have hle_u : ∀ z : F, w.valuation F z ≤ 1 → u z ≤ 1 := fun z hz ↦
    (le_one_of_valuation_le_one w u hint hlt hz).1
  have heq1_u : ∀ z : F, w.valuation F z = 1 → u z = 1 := fun z hz ↦
    (le_one_of_valuation_le_one w u hint hlt hz.le).2.2 hz
  have hK : ∀ q : K, u (algebraMap K F q) =
      val (algebraMap K (AlgebraicClosure (v.adicCompletion K)) q) := by
    intro q
    rw [hu]
    change val (j (algebraMap K (CK K) q)) = _
    rw [j.commutes]
  have ha₁ : val (algebraMap K _ E.a₁) ≤ 1 := hK E.a₁ ▸ hle_u _ hgood.1
  have ha₂ : val (algebraMap K _ E.a₂) ≤ 1 := hK E.a₂ ▸ hle_u _ hgood.2.1
  have ha₃ : val (algebraMap K _ E.a₃) ≤ 1 := hK E.a₃ ▸ hle_u _ hgood.2.2.1
  have ha₄ : val (algebraMap K _ E.a₄) ≤ 1 := hK E.a₄ ▸ hle_u _ hgood.2.2.2.1
  have ha₆ : val (algebraMap K _ E.a₆) ≤ 1 := hK E.a₆ ▸ hle_u _ hgood.2.2.2.2.1
  have hΔ : val (algebraMap K _ E.Δ) = 1 := hK E.Δ ▸ heq1_u _ hgood.2.2.2.2.2.1
  have hpv : val (p : AlgebraicClosure (v.adicCompletion K)) = 1 := by
    have h1 : u (p : F) = 1 := heq1_u _ hgood.2.2.2.2.2.2
    rw [hu] at h1
    have h2 : ((p : F) : CK K) = (p : CK K) := map_natCast (algebraMap F (CK K)) p
    rw [h2, map_natCast] at h1
    exact h1
  let Floc : IntermediateField (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K)) :=
    IntermediateField.adjoin (v.adicCompletion K) (Set.range fun z : F ↦ j (z : CK K))
  have hFloc_fin : FiniteDimensional (v.adicCompletion K) Floc := by
    let B := Module.finBasis K F
    have hsub : Floc ≤ IntermediateField.adjoin (v.adicCompletion K)
        (Set.range fun i ↦ j (B i : CK K)) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨z, rfl⟩
      dsimp only
      have hz : z = ∑ i, B.repr z i • B i := (B.sum_repr z).symm
      rw [hz, AddSubmonoidClass.coe_finsetSum, map_sum]
      refine sum_mem fun i _ ↦ ?_
      have hsmul : ((B.repr z i • B i : F) : CK K) = algebraMap K (CK K) (B.repr z i) * (B i : CK K) := by
        rw [Algebra.smul_def]; rfl
      rw [hsmul, map_mul, j.commutes]
      refine mul_mem ?_ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
      rw [IsScalarTower.algebraMap_apply K (v.adicCompletion K)]
      exact IntermediateField.algebraMap_mem _ _
    have : FiniteDimensional (v.adicCompletion K)
        (IntermediateField.adjoin (v.adicCompletion K) (Set.range fun i ↦ j (B i : CK K))) :=
      IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
    exact Module.Finite.of_injective (IntermediateField.inclusion hsub).toLinearMap
      (IntermediateField.inclusion hsub).injective
  obtain ⟨Q, _, _, hQcoc⟩ := local_kummer_point d hd (d.property.2.2.2 v) j
  have hs0 : s ≠ 0 := fun h ↦ ha0 (Subtype.ext (by rw [ha, h, zero_pow hp.ne_zero]; rfl))
  have hjs0 : j s ≠ 0 := (map_ne_zero j).mpr hs0
  have hjsp : (j s) ^ p ∈ Floc := by
    rw [← map_pow, ← ha]
    exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  have hcompat : ∀ τ : Gal(AlgebraicClosure (v.adicCompletion K)/(v.adicCompletion K)),
      ∃ σ : GK K, ∀ x, τ (j x) = j (σ x) := by
    intro τ
    let _ : Algebra (CK K) (AlgebraicClosure (v.adicCompletion K)) := j.toRingHom.toAlgebra
    let _ : IsScalarTower K (CK K) (AlgebraicClosure (v.adicCompletion K)) :=
      IsScalarTower.of_algebraMap_eq fun x ↦ (j.commutes x).symm
    exact ⟨(τ.restrictScalars K).restrictNormal (CK K),
      fun x ↦ ((τ.restrictScalars K).restrictNormal_commutes (CK K) x).symm⟩
  have hpt : ∀ τ : Gal(AlgebraicClosure (v.adicCompletion K)/(v.adicCompletion K)),
      τ ∈ Floc.fixingSubgroup →
      p • (Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom Q - Q) = 0 := by
    intro τ _
    obtain ⟨σ, hσ⟩ := hcompat τ
    rw [← hQcoc τ σ hσ, ← map_nsmul, hd σ, map_zero]
  have hfix_loc : ∀ τ : Gal(AlgebraicClosure (v.adicCompletion K)/(v.adicCompletion K)),
      τ ∈ Floc.fixingSubgroup →
      Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom Q = Q → τ (j s) = j s := by
    intro τ hτ hτQ
    obtain ⟨σ, hσ⟩ := hcompat τ
    have hσF : σ ∈ F.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      have hτz : τ (j z) = j z :=
        (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ (j z)
          (IntermediateField.subset_adjoin _ _ ⟨⟨z, hz⟩, rfl⟩)
      exact j.injective ((hσ z).symm.trans hτz)
    have hjd0 : Affine.Point.map (W' := E) j (d.val σ) = 0 := by
      rw [hQcoc τ σ hσ, hτQ, sub_self]
    have hd0 : d.val σ = 0 := by
      cases hdv : d.val σ with
      | zero => rfl
      | some x y h =>
        rw [hdv, Affine.Point.map_some] at hjd0
        cases hjd0
    rw [hσ s, hfix σ hσF hd0]
  obtain ⟨c, hc0, hvc⟩ :=
    hloc v A hA ha₁ ha₂ ha₃ ha₄ ha₆ hΔ hpv Floc hFloc_fin Q (j s) hjs0 hjsp hpt hfix_loc
  obtain ⟨b, hb0, hb⟩ :=
    exists_global_same_valuation v A hA j F c.property (Subtype.coe_ne_coe.mpr hc0)
  refine dvd_valuation_of_pow w u hint hlt (Units.mk0 a ha0) (Units.mk0 b hb0) ?_
  change val (j (a : CK K)) = val (j (b : CK K)) ^ p
  rw [ha, map_pow, hvc, hb]

/-- Single finite extension `N / K` splitting all locally trivial `p`-torsion cocycles. -/
private lemma exists_common_splitting_field_p (E : Affine K) [E.IsElliptic] (p : ℕ) (hp : p.Prime)
    (hfinT : Finite {P : Affine.Point (E⁄(CK K)) // p • P = 0})
    (hloc : LocalUnramP E p) :
    ∃ N : IntermediateField K (CK K), FiniteDimensional K N ∧
      ∀ d : locallyTrivialCocycles E, (∀ σ, p • d.val σ = 0) →
        ∀ σ ∈ N.fixingSubgroup, d.val σ = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set F := divFieldP E p with hF
  have : FiniteDimensional K F := divFieldP_finiteDimensional E p hp hfinT
  have : Normal K F := divFieldP_normal E p
  have : IsGalois K F := IsGalois.mk
  let S : Set (HeightOneSpectrum (𝓞 F)) := {w | ¬ GoodPrimeP E p F w}
  have hS : S.Finite := finite_not_goodPrimeP E p hp F
  let Sel := selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := p)
  have hfin : Finite Sel := finite_selmerGroup_of_numberField F S p hS
  let rep : Sel → Fˣ := fun m ↦ Quotient.out m.val
  have hrep : ∀ m : Sel, (QuotientGroup.mk (rep m) :
      Fˣ ⧸ (powMonoidHom p : Fˣ →* _).range) = m.val :=
    fun m ↦ QuotientGroup.out_eq' _
  have hroot : ∀ m : Sel, ∃ r : CK K, r ^ p = (((rep m : Fˣ) : F) : CK K) :=
    fun m ↦ IsAlgClosed.exists_pow_nat_eq _ hp.pos
  choose r hr using hroot
  have : FiniteDimensional K (IntermediateField.adjoin K (Set.range r)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  refine ⟨F ⊔ IntermediateField.adjoin K (Set.range r), inferInstance, fun d hd σ hσ ↦ ?_⟩
  by_contra hne
  have hσF : σ ∈ F.fixingSubgroup := IntermediateField.fixingSubgroup_antitone le_sup_left hσ
  obtain ⟨s, hs0, hsp, hσs, hfix⟩ := exists_descent_radical_p E p hp d hd σ hσF hne
  let a : F := ⟨s ^ p, hsp⟩
  have ha0 : a ≠ 0 := fun h ↦ hs0 (pow_eq_zero_iff hp.ne_zero |>.mp (congrArg Subtype.val h))
  have hmem : (QuotientGroup.mk (Units.mk0 a ha0) :
      Fˣ ⧸ (powMonoidHom p : Fˣ →* _).range) ∈ Sel := by
    refine fun w hw ↦ ?_
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
    exact_mod_cast radical_p_dvd E p hp hloc F d hd a rfl ha0 hfix w (not_not.mp hw)
  have heq := hrep ⟨_, hmem⟩
  rw [QuotientGroup.eq] at heq
  obtain ⟨q, hq⟩ := heq
  set m : Sel := ⟨_, hmem⟩ with hm
  have hq' : ((q : F) : CK K) ^ p * (((rep m : Fˣ) : F) : CK K) = s ^ p := by
    have h1' := congrArg (fun t : Fˣ ↦ ((t : F) : CK K)) hq
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_mk0, IntermediateField.coe_pow, IntermediateField.coe_mul,
      IntermediateField.coe_inv] at h1'
    have hne' : (((rep m : Fˣ) : F) : CK K) ≠ 0 := fun h ↦ Units.ne_zero (rep m) (Subtype.ext h)
    rw [h1']
    field_simp
    rfl
  have hsN : s ∈ F ⊔ IntermediateField.adjoin K (Set.range r) := by
    have hrN : r m ∈ F ⊔ IntermediateField.adjoin K (Set.range r) :=
      (le_sup_right : _ ≤ F ⊔ _) (IntermediateField.subset_adjoin K _ ⟨m, rfl⟩)
    have hqN : ((q : F) : CK K) ∈ F ⊔ IntermediateField.adjoin K (Set.range r) :=
      (le_sup_left : F ≤ _) (q : F).property
    have hqr0 : ((q : F) : CK K) * r m ≠ 0 := by
      intro h0
      have : s ^ p = 0 := by rw [← hq', ← hr m, ← mul_pow, h0, zero_pow hp.ne_zero]
      exact hs0 (pow_eq_zero_iff hp.ne_zero |>.mp this)
    have hrat_pow : (s / (((q : F) : CK K) * r m)) ^ p = 1 := by
      rw [div_pow, mul_pow, hr m, hq', div_self (pow_ne_zero p hs0)]
    have hratF : s / (((q : F) : CK K) * r m) ∈ F :=
      IntermediateField.subset_adjoin K _ (Or.inl (Or.inl hrat_pow))
    have hratN : s / (((q : F) : CK K) * r m) ∈ F ⊔ IntermediateField.adjoin K (Set.range r) :=
      (le_sup_left : F ≤ _) hratF
    have hseq : s = (s / (((q : F) : CK K) * r m)) * (((q : F) : CK K) * r m) :=
      (div_mul_cancel₀ s hqr0).symm
    rw [hseq]
    exact mul_mem hratN (mul_mem hqN hrN)
  exact hσs ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ s hsN)

private lemma finite_shaMultiple_p (E : Affine K) [E.IsElliptic] (p : ℕ) (hp : p.Prime)
    (hsurj : Function.Surjective (fun P : Affine.Point (E⁄(CK K)) ↦ p • P))
    (hfinT : Finite {P : Affine.Point (E⁄(CK K)) // p • P = 0})
    (hloc : LocalUnramP E p) :
    Finite {a : sha E // shaMultiple p a = shaZero E} := by
  obtain ⟨N, hNfin, hvanish⟩ := exists_common_splitting_field_p E p hp hfinT hloc
  have : FiniteDimensional K N := hNfin
  have : Finite (GK K ⧸ N.fixingSubgroup) :=
    Nat.finite_of_card_ne_zero (by
      change N.fixingSubgroup.index ≠ 0
      rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
      exact Module.finrank_pos.ne')
  have hfinD : Finite {d : locallyTrivialCocycles E // ∀ σ, p • d.val σ = 0} := by
    refine Finite.of_injective (β := GK K ⧸ N.fixingSubgroup → {P : Affine.Point (E⁄(CK K)) // p • P = 0})
      (fun d q ↦ ⟨d.val.val q.out, d.property q.out⟩) fun d d' hdd ↦ ?_
    have key (d : {d : locallyTrivialCocycles E // ∀ σ, p • d.val σ = 0}) (σ : GK K) :
        d.val.val (QuotientGroup.mk σ : GK K ⧸ N.fixingSubgroup).out = d.val.val σ := by
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul N.fixingSubgroup σ
      have h := d.val.property.2.1 σ k.val
      rw [hvanish d.val d.property k.val k.property, map_zero, add_zero] at h
      exact (congrArg d.val.val hk).trans h
    apply Subtype.ext
    apply Subtype.ext
    funext σ
    rw [← key d σ, ← key d' σ]
    exact congrArg Subtype.val (congrFun hdd (QuotientGroup.mk σ))
  refine Set.finite_coe_iff.mpr ((Set.finite_range fun d : {d : locallyTrivialCocycles E //
    ∀ σ, p • d.val σ = 0} ↦ (Quot.mk _ d.val : sha E)).subset fun a ha ↦ ?_)
  change shaMultiple p a = shaZero E at ha
  revert ha
  refine Quot.inductionOn a fun c ha ↦ ?_
  obtain ⟨P, hP⟩ := (sha_eq_iff (multipleCocycle p c) (zeroCocycle E)).mp ha
  obtain ⟨Q, rfl⟩ := hsurj P
  refine ⟨⟨shiftCocycle c Q, fun σ ↦ ?_⟩, (sha_eq_iff _ _).mpr ⟨-Q, fun σ ↦ ?_⟩⟩
  · change p • (c.val σ - (_ - Q)) = 0
    have hp' : p • c.val σ = Affine.Point.map (W' := E) σ.toAlgHom (p • Q) - p • Q := by
      simpa [multipleCocycle, zeroCocycle] using hP σ
    simp only [nsmul_sub, hp', map_nsmul, sub_self]
  · change c.val σ - (_ - Q) - c.val σ = _
    rw [map_neg]
    abel

end PrimePDescent

/-- Multiplication-by-`p` on `E(ℚ̄)` is surjective and `E[p](ℚ̄)` is finite. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
    Function.Surjective (fun P : WeierstrassCurve.Affine.Point (E⁄(AlgebraicClosure ℚ)) ↦ p • P) ∧
    Finite {P : WeierstrassCurve.Affine.Point (E⁄(AlgebraicClosure ℚ)) // p • P = 0}

/-- Good-reduction local unramifiedness of `p`-division points at primes `v ∤ p Δ`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
  ∀ (v : HeightOneSpectrum (𝓞 ℚ))
    (A : ValuationSubring (AlgebraicClosure (v.adicCompletion ℚ))),
    (A.comap (algebraMap (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ)))).toSubring =
      (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)).range →
    A.valuation (algebraMap ℚ (AlgebraicClosure (v.adicCompletion ℚ)) E.a₁) ≤ 1 →
    A.valuation (algebraMap ℚ (AlgebraicClosure (v.adicCompletion ℚ)) E.a₂) ≤ 1 →
    A.valuation (algebraMap ℚ (AlgebraicClosure (v.adicCompletion ℚ)) E.a₃) ≤ 1 →
    A.valuation (algebraMap ℚ (AlgebraicClosure (v.adicCompletion ℚ)) E.a₄) ≤ 1 →
    A.valuation (algebraMap ℚ (AlgebraicClosure (v.adicCompletion ℚ)) E.a₆) ≤ 1 →
    A.valuation (algebraMap ℚ (AlgebraicClosure (v.adicCompletion ℚ)) E.Δ) = 1 →
    A.valuation (p : AlgebraicClosure (v.adicCompletion ℚ)) = 1 →
  ∀ (F : IntermediateField (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ))),
    FiniteDimensional (v.adicCompletion ℚ) F →
  ∀ (Q : WeierstrassCurve.Affine.Point (E⁄(AlgebraicClosure (v.adicCompletion ℚ))))
    (s : AlgebraicClosure (v.adicCompletion ℚ)),
    s ≠ 0 → s ^ p ∈ F →
    (∀ τ : Gal(AlgebraicClosure (v.adicCompletion ℚ)/(v.adicCompletion ℚ)),
      τ ∈ F.fixingSubgroup →
      p • (Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom Q - Q) = 0) →
    (∀ τ : Gal(AlgebraicClosure (v.adicCompletion ℚ)/(v.adicCompletion ℚ)),
      τ ∈ F.fixingSubgroup →
      Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom Q = Q → τ s = s) →
    ∃ c : F, c ≠ 0 ∧
      A.valuation (s ^ p) = A.valuation (c : AlgebraicClosure (v.adicCompletion ℚ)) ^ p

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2.H1 := by
  intro h1 h2 E _ p hp
  exact BSDResearch.ShaBridge.finite_registry_torsion_of_explicit E p
    (finite_shaMultiple_p E p hp (h1 E p hp).1 (h1 E p hp).2 (h2 E p hp))

end OMA_B6_Core

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2.H1 :=
  OMA_B6_Core.main OMA_B6_H1.target_H1 OMA.LocalNeronOggShafarevich.target_H2
