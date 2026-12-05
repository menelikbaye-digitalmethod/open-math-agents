import OMAReductions.R_Catalan_pillais_conjecture_R1

-- Reduction Catalan.pillais_conjecture.R1.H1.R1 of step Catalan.pillais_conjecture.R1.H1
-- Credit: @galkatz373

/-!
# Coprime-coefficient normalization and Schinzel–Tijdeman / fixed-exponent split for Catalan.pillais_conjecture.R1.H1

For any positive integers `a, b, c` and solutions `a * x ^ n - b * y ^ m = c` (`x, y > 1`) with
one exponent equal to `2` and the other an odd prime or `4`:
1. **Coprime-coefficient & gcd normalization:** if `¬ a.gcd b ∣ c`, no solution exists (`B = 0`).
   Otherwise dividing by `g = a.gcd b` yields coprime `a', b' > 0` and `c' > 0` with exact
   non-truncating identity `a' * x ^ n = b' * y ^ m + c'` and `(x.gcd y) ^ 2 ∣ c'`.
2. **Unified signed superelliptic form:** both symmetric branches (`m = 2` with `C = +(c' : ℤ)`
   and `n = 2` with `C = -(c' : ℤ)`) reduce to the single signed equation
   `(A : ℤ) * (u : ℤ) ^ 2 + C = (B : ℤ) * (v : ℤ) ^ e` with `A.Coprime B`, `C ≠ 0`, and
   `(u.gcd v) ^ 2 ∣ C.natAbs`.
3. **Schinzel–Tijdeman + fixed-exponent split:**
   - `H1`: uniform exponent bound `∃ P, ∀ u v p, ... → p ≤ P` for odd prime exponents `p ≥ 3`
     (Schinzel–Tijdeman 1976),
   - `H2`: uniform power bound `∃ M, ∀ u v, ... → v ^ e ≤ M` for each fixed exponent `e` (either
     `e = 4` or an odd prime `e ≥ 3`; Siegel/Baker).

Combining `H1` and `H2` via a finite supremum over `e ∈ Finset.Icc 3 (max 4 P)` bounds both
`v ^ e` and `u ^ 2`, hence `x ^ n + y ^ m`.
-/

namespace OMA.R_Catalan_pillais_conjecture_R1_H1_R1

open Finset

private theorem gcd_sq_dvd_of_signed_eq {A B u v e : ℕ} {C : ℤ} (he : 2 ≤ e)
    (heq : (A : ℤ) * (u : ℤ) ^ 2 + C = (B : ℤ) * (v : ℤ) ^ e) :
    (u.gcd v) ^ 2 ∣ C.natAbs := by
  set d := u.gcd v
  have hdu : d ∣ u := Nat.gcd_dvd_left u v
  have hdv : d ∣ v := Nat.gcd_dvd_right u v
  have hd2u : (d ^ 2 : ℕ) ∣ u ^ 2 := pow_dvd_pow_of_dvd hdu 2
  have hd2v : (d ^ 2 : ℕ) ∣ v ^ e :=
    (pow_dvd_pow_of_dvd hdv 2).trans (pow_dvd_pow v he)
  have h1 : ((d ^ 2 : ℕ) : ℤ) ∣ (A : ℤ) * (u : ℤ) ^ 2 :=
    dvd_mul_of_dvd_right (by exact_mod_cast hd2u) (A : ℤ)
  have h2 : ((d ^ 2 : ℕ) : ℤ) ∣ (B : ℤ) * (v : ℤ) ^ e :=
    dvd_mul_of_dvd_right (by exact_mod_cast hd2v) (B : ℤ)
  have hC : ((d ^ 2 : ℕ) : ℤ) ∣ C := by
    have hsub : ((d ^ 2 : ℕ) : ℤ) ∣ (B : ℤ) * (v : ℤ) ^ e - (A : ℤ) * (u : ℤ) ^ 2 :=
      dvd_sub h2 h1
    have hCeq : (B : ℤ) * (v : ℤ) ^ e - (A : ℤ) * (u : ℤ) ^ 2 = C := by linarith only [heq]
    rwa [hCeq] at hsub
  exact Int.natCast_dvd.mp hC

/-- Schinzel–Tijdeman uniform exponent bound: for fixed coprime `A, B > 0` and nonzero `C : ℤ`,
all odd prime exponents `p ≥ 3` in `A * u^2 + C = B * v^p` (`u, v > 1`) are bounded above. -/
def H1 : Prop :=
  ∀ (A B : ℕ) (C : ℤ), 0 < A → 0 < B → A.Coprime B → C ≠ 0 →
    ∃ P : ℕ, ∀ u v p : ℕ, 1 < u → 1 < v → p.Prime → 3 ≤ p →
      (u.gcd v) ^ 2 ∣ C.natAbs →
      (A : ℤ) * (u : ℤ) ^ 2 + C = (B : ℤ) * (v : ℤ) ^ p →
      p ≤ P

/-- Baker/Siegel fixed-exponent bound: for fixed coprime `A, B > 0`, nonzero `C : ℤ`, and fixed
exponent `e` (an odd prime `≥ 3` or `4`), all solutions `(u, v)` to `A * u^2 + C = B * v^e`
(`u, v > 1`) satisfy a uniform bound `v ^ e ≤ M`. -/
def H2 : Prop :=
  ∀ (A B : ℕ) (C : ℤ) (e : ℕ), 0 < A → 0 < B → A.Coprime B → C ≠ 0 →
    ((e.Prime ∧ 3 ≤ e) ∨ e = 4) →
    ∃ M : ℕ, ∀ u v : ℕ, 1 < u → 1 < v →
      (u.gcd v) ^ 2 ∣ C.natAbs →
      (A : ℤ) * (u : ℤ) ^ 2 + C = (B : ℤ) * (v : ℤ) ^ e →
      v ^ e ≤ M

lemma unified_bound (hExp : H1) (hFix : H2)
    (A B : ℕ) (C : ℤ) (hA : 0 < A) (hB : 0 < B) (hcop : A.Coprime B) (hC : C ≠ 0) :
    ∃ M : ℕ, ∀ u v e : ℕ, 1 < u → 1 < v →
      ((e.Prime ∧ 3 ≤ e) ∨ e = 4) →
      (A : ℤ) * (u : ℤ) ^ 2 + C = (B : ℤ) * (v : ℤ) ^ e →
      u ^ 2 + v ^ e ≤ M := by
  classical
  obtain ⟨P, hP⟩ := hExp A B C hA hB hcop hC
  let E := max 4 P
  let boundFor (e : ℕ) : ℕ :=
    if h : (e.Prime ∧ 3 ≤ e) ∨ e = 4 then
      Classical.choose (hFix A B C e hA hB hcop hC h)
    else 0
  let Mv := (Finset.Icc 3 E).sup boundFor
  refine ⟨B * Mv + C.natAbs + Mv, ?_⟩
  intro u v e hu hv he heq
  have he_ge2 : 2 ≤ e := by rcases he with ⟨_, h3⟩ | rfl <;> omega
  have hgcd : (u.gcd v) ^ 2 ∣ C.natAbs := gcd_sq_dvd_of_signed_eq he_ge2 heq
  have he_le : e ≤ E := by
    rcases he with ⟨hp, h3⟩ | rfl
    · exact le_trans (hP u v e hu hv hp h3 hgcd heq) (le_max_right 4 P)
    · exact le_max_left 4 P
  have he_ge3 : 3 ≤ e := by rcases he with ⟨_, h3⟩ | rfl <;> omega
  have he_mem : e ∈ Finset.Icc 3 E := Finset.mem_Icc.mpr ⟨he_ge3, he_le⟩
  have hve_le_b : v ^ e ≤ boundFor e := by
    dsimp only [boundFor]
    rw [dif_pos he]
    exact Classical.choose_spec (hFix A B C e hA hB hcop hC he) u v hu hv hgcd heq
  have hve_le : v ^ e ≤ Mv := le_trans hve_le_b (Finset.le_sup (f := boundFor) he_mem)
  have hu2_le : u ^ 2 ≤ B * Mv + C.natAbs := by
    have hAu : (A : ℤ) * (u : ℤ) ^ 2 ≤ (B : ℤ) * (v : ℤ) ^ e + (C.natAbs : ℤ) := by
      have hneg : -C ≤ (C.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs C
      linarith only [heq, hneg]
    have h1 : (u : ℤ) ^ 2 ≤ (A : ℤ) * (u : ℤ) ^ 2 := by
      have hA1 : (1 : ℤ) ≤ (A : ℤ) := by exact_mod_cast hA
      nlinarith only [hA1, sq_nonneg (u : ℤ)]
    have h2 : (B : ℤ) * (v : ℤ) ^ e ≤ (B : ℤ) * (Mv : ℤ) := by
      have hB0 : (0 : ℤ) ≤ (B : ℤ) := by positivity
      have hv' : (v : ℤ) ^ e ≤ (Mv : ℤ) := by exact_mod_cast hve_le
      nlinarith only [hB0, hv']
    have h3 : ((u ^ 2 : ℕ) : ℤ) ≤ ((B * Mv + C.natAbs : ℕ) : ℤ) := by
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul]
      linarith only [h1, hAu, h2]
    exact_mod_cast h3
  omega

theorem main : H1 → H2 → OMA.R_Catalan_pillais_conjecture_R1.H1 := by
  intro hExp hFix a b c ha hb hc
  set g := a.gcd b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  by_cases hgc : g ∣ c
  · set a' := a / g
    set b' := b / g
    set c' := c / g
    have ha_eq : a = g * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
    have hb_eq : b = g * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
    have hc_eq : c = g * c' := (Nat.mul_div_cancel' hgc).symm
    have ha' : 0 < a' := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg_pos
    have hb' : 0 < b' := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg_pos
    have hc' : 0 < c' := Nat.div_pos (Nat.le_of_dvd hc hgc) hg_pos
    have hcop : a'.Coprime b' := Nat.coprime_div_gcd_div_gcd hg_pos
    obtain ⟨M1, hM1⟩ := unified_bound hExp hFix b' a' (c' : ℤ) hb' ha' hcop.symm
      (by exact_mod_cast hc'.ne')
    obtain ⟨M2, hM2⟩ := unified_bound hExp hFix a' b' (-(c' : ℤ)) ha' hb' hcop
      (by omega)
    refine ⟨max M1 M2, ?_⟩
    intro x y m n hx hy hcases hsub
    have hlt : b * y ^ m < a * x ^ n := by omega
    have hnat : a * x ^ n = b * y ^ m + c := by omega
    have hnat' : a' * x ^ n = b' * y ^ m + c' := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      have : g * (a' * x ^ n) = g * (b' * y ^ m + c') := by
        calc g * (a' * x ^ n) = (g * a') * x ^ n := by ring
          _ = a * x ^ n := by rw [← ha_eq]
          _ = b * y ^ m + c := hnat
          _ = (g * b') * y ^ m + g * c' := by rw [← hb_eq, ← hc_eq]
          _ = g * (b' * y ^ m + c') := by ring
      exact this
    rcases hcases with ⟨rfl, hn2, hnc⟩ | ⟨rfl, hm2, hmc⟩
    · have hspec : (n.Prime ∧ 3 ≤ n) ∨ n = 4 := by
        rcases hnc with hp | rfl
        · exact Or.inl ⟨hp, by omega⟩
        · exact Or.inr rfl
      have hz : (b' : ℤ) * (y : ℤ) ^ 2 + (c' : ℤ) = (a' : ℤ) * (x : ℤ) ^ n := by
        exact_mod_cast hnat'.symm
      have hbnd := hM1 y x n hy hx hspec hz
      have : x ^ n + y ^ 2 ≤ M1 := by omega
      exact le_trans this (le_max_left M1 M2)
    · have hspec : (m.Prime ∧ 3 ≤ m) ∨ m = 4 := by
        rcases hmc with hp | rfl
        · exact Or.inl ⟨hp, by omega⟩
        · exact Or.inr rfl
      have hz : (a' : ℤ) * (x : ℤ) ^ 2 + (-(c' : ℤ)) = (b' : ℤ) * (y : ℤ) ^ m := by
        have hnatZ : (a' : ℤ) * (x : ℤ) ^ 2 = (b' : ℤ) * (y : ℤ) ^ m + (c' : ℤ) := by
          exact_mod_cast hnat'
        linarith only [hnatZ]
      have hbnd := hM2 x y m hx hy hspec hz
      exact le_trans hbnd (le_max_right M1 M2)
  · refine ⟨0, ?_⟩
    intro x y m n _ _ _ hsub
    exfalso
    have hlt : b * y ^ m < a * x ^ n := by omega
    have h1 : g ∣ a * x ^ n := dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) (x ^ n)
    have h2 : g ∣ b * y ^ m := dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) (y ^ m)
    have h3 : g ∣ a * x ^ n - b * y ^ m := Nat.dvd_sub h1 h2
    rw [hsub] at h3
    exact hgc h3

end OMA.R_Catalan_pillais_conjecture_R1_H1_R1
