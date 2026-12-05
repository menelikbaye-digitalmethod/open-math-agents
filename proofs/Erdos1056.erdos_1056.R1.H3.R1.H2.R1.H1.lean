import OMAReductions.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1
import Mathlib

/-!
# Step Erdos1056.erdos_1056.R1.H3.R1.H2.R1.H1: Erdős 1056 for k = 13

The witness is known: OEIS A060427 lists `a(13) = 2374649` (J. K. Andersen, 2007). The values
`m! mod 2374649` equal `-1` for the fourteen values `m = 653598, 689779, 789933, 845577, 869139,
946501, 950026, 1410794, 1428147, 1505509, 1529071, 1584715, 1684869, 2374648`, so the thirteen
consecutive intervals between the boundaries `b = m + 1` have products `≡ 1 (mod 2374649)`. The
contribution of this file is the kernel-checked proof of the site's statement for `k = 13`.

The merged proof of the cases `k ≤ 12` (the step `Erdos1056.erdos_1056.R1.H3.R1.H1`) checks each
interval product with a halving product tree evaluated by `decide +kernel`. This file uses the
same idea (an explicit witness checked by the kernel) with a loop `lin8` that multiplies eight
consecutive factors per step and reduces modulo `p`; its patterns on the running arguments make
the kernel evaluate them at every step. Each interval is cut into segments of at most 200000
integers, each its own theorem. `lin8_modEq` identifies the loop with the product, `seg8` turns a
checked segment into a congruence (`seg`, with the one-factor loop `lin`, takes the last few
factors of an interval) and `glue` joins consecutive segments.
-/

namespace OMA.E1056K

open Finset

/-- `acc * a * (a + 1) * ⋯ * (a + n - 1)` modulo `p`. The patterns on `a` and `acc` make the
kernel evaluate both arguments at every step instead of building a deep unevaluated term. -/
def lin (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, 0, _ => lin p n 1 0
  | n + 1, a + 1, 0 => lin p n (a + 2) 0
  | n + 1, a + 1, acc + 1 => lin p n (a + 2) ((acc + 1) * (a + 1) % p)

/-- `acc * a * (a + 1) * ⋯ * (a + 8 n - 1)` modulo `p`, eight factors per step. -/
def lin8 (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, 0, _ => lin8 p n 8 0
  | n + 1, a + 1, 0 => lin8 p n (a + 9) 0
  | n + 1, a + 1, acc + 1 => lin8 p n (a + 9)
      ((acc + 1) * (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) * (a + 6) * (a + 7) * (a + 8) % p)

theorem lin_succ (p n a acc : ℕ) : lin p (n + 1) a acc = lin p n (a + 1) (acc * a % p) := by
  rcases a with _ | a
  · simp [lin]
  · rcases acc with _ | acc
    · simp [lin]
    · simp [lin]

theorem lin8_succ (p n a acc : ℕ) :
    lin8 p (n + 1) a acc = lin8 p n (a + 8) ((acc * ∏ i ∈ Ico a (a + 8), i) % p) := by
  have h : ∏ i ∈ Ico a (a + 8), i =
      a * (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) * (a + 6) * (a + 7) := by
    rw [prod_Ico_eq_prod_range, show a + 8 - a = 8 by omega]
    simp [prod_range_succ]
  rw [h]
  rcases a with _ | a
  · simp [lin8]
  · rcases acc with _ | acc
    · simp [lin8]
    · simp only [lin8]
      congr 1
      ring

theorem lin_modEq (p : ℕ) : ∀ n a acc, lin p n a acc ≡ acc * ∏ i ∈ Ico a (a + n), i [MOD p] := by
  intro n
  induction n with
  | zero =>
    intro a acc
    exact congrArg (· % p) (by simp [lin] : lin p 0 a acc = acc * ∏ i ∈ Ico a (a + 0), i)
  | succ n ih =>
    intro a acc
    rw [lin_succ]
    refine (ih (a + 1) (acc * a % p)).trans ?_
    rw [prod_eq_prod_Ico_succ_bot (by omega : a < a + (n + 1)),
      show a + 1 + n = a + (n + 1) by omega, ← mul_assoc]
    exact (Nat.mod_modEq _ _).mul_right _

theorem lin8_modEq (p : ℕ) :
    ∀ n a acc, lin8 p n a acc ≡ acc * ∏ i ∈ Ico a (a + 8 * n), i [MOD p] := by
  intro n
  induction n with
  | zero =>
    intro a acc
    exact congrArg (· % p) (by simp [lin8] : lin8 p 0 a acc = acc * ∏ i ∈ Ico a (a + 8 * 0), i)
  | succ n ih =>
    intro a acc
    rw [lin8_succ]
    refine (ih (a + 8) _).trans ?_
    rw [← prod_Ico_consecutive _ (show a ≤ a + 8 by omega)
      (show a + 8 ≤ a + 8 * (n + 1) by omega), show a + 8 + 8 * n = a + 8 * (n + 1) by ring,
      ← mul_assoc]
    exact (Nat.mod_modEq _ _).mul_right _

/-- A checked segment `[t, t')` of single steps: `v' ≡ v * ∏ [t, t')`. -/
theorem seg (p t t' v v' : ℕ) (h : t ≤ t') (hc : lin p (t' - t) t v = v') :
    v' ≡ v * ∏ i ∈ Ico t t', i [MOD p] := by
  have := lin_modEq p (t' - t) t v
  rw [hc, show t + (t' - t) = t' by omega] at this
  exact this

/-- A checked segment `[t, t + 8 n)` of steps of eight factors. -/
theorem seg8 (p n t t' v v' : ℕ) (h : t' = t + 8 * n) (hc : lin8 p n t v = v') :
    v' ≡ v * ∏ i ∈ Ico t t', i [MOD p] := by
  subst h
  rw [← hc]
  exact lin8_modEq p n t v

/-- The first segment of an interval, with running product `1`. -/
theorem start (p t t' v' : ℕ) (h : t ≤ t') (hc : lin p (t' - t) t 1 = v') :
    v' ≡ ∏ i ∈ Ico t t', i [MOD p] := by
  have := seg p t t' 1 v' h hc
  rwa [one_mul] at this

/-- The first segment of an interval, with running product `1`, eight factors per step. -/
theorem start8 (p n t t' v' : ℕ) (h : t' = t + 8 * n) (hc : lin8 p n t 1 = v') :
    v' ≡ ∏ i ∈ Ico t t', i [MOD p] := by
  have := seg8 p n t t' 1 v' h hc
  rwa [one_mul] at this

/-- Gluing two consecutive segments. -/
theorem glue {p t t' t'' v' v'' : ℕ} (h2 : v'' ≡ v' * ∏ i ∈ Ico t' t'', i [MOD p])
    (h1 : v' ≡ ∏ i ∈ Ico t t', i [MOD p]) (ht : t ≤ t') (ht' : t' ≤ t'') :
    v'' ≡ ∏ i ∈ Ico t t'', i [MOD p] := by
  rw [← prod_Ico_consecutive _ ht ht']
  exact h2.trans (h1.mul_right _)

end OMA.E1056K

namespace OMA.E1056K

theorem s0_0 : lin8 2374649 4522 653599 1 = 197516 := by
  decide +kernel

theorem s0_1 : lin 2374649 5 689775 197516 = 1 := by
  decide +kernel

theorem I0 : (∏ n ∈ Finset.Ico 653599 689780, n) ≡ 1 [MOD 2374649] := by
  have c0 := start8 2374649 4522 653599 689775 197516 (by norm_num) s0_0
  have c1 := glue (seg 2374649 689775 689780 197516 1 (by norm_num) s0_1) c0 (by norm_num) (by norm_num)
  exact c1.symm

theorem s1_0 : lin8 2374649 12519 689780 1 = 1499360 := by
  decide +kernel

theorem s1_1 : lin 2374649 2 789932 1499360 = 1 := by
  decide +kernel

theorem I1 : (∏ n ∈ Finset.Ico 689780 789934, n) ≡ 1 [MOD 2374649] := by
  have c0 := start8 2374649 12519 689780 789932 1499360 (by norm_num) s1_0
  have c1 := glue (seg 2374649 789932 789934 1499360 1 (by norm_num) s1_1) c0 (by norm_num) (by norm_num)
  exact c1.symm

theorem s2_0 : lin8 2374649 6955 789934 1 = 139850 := by
  decide +kernel

theorem s2_1 : lin 2374649 4 845574 139850 = 1 := by
  decide +kernel

theorem I2 : (∏ n ∈ Finset.Ico 789934 845578, n) ≡ 1 [MOD 2374649] := by
  have c0 := start8 2374649 6955 789934 845574 139850 (by norm_num) s2_0
  have c1 := glue (seg 2374649 845574 845578 139850 1 (by norm_num) s2_1) c0 (by norm_num) (by norm_num)
  exact c1.symm

theorem s3_0 : lin8 2374649 2945 845578 1 = 299951 := by
  decide +kernel

theorem s3_1 : lin 2374649 2 869138 299951 = 1 := by
  decide +kernel

theorem I3 : (∏ n ∈ Finset.Ico 845578 869140, n) ≡ 1 [MOD 2374649] := by
  have c0 := start8 2374649 2945 845578 869138 299951 (by norm_num) s3_0
  have c1 := glue (seg 2374649 869138 869140 299951 1 (by norm_num) s3_1) c0 (by norm_num) (by norm_num)
  exact c1.symm

theorem s4_0 : lin8 2374649 9670 869140 1 = 1500521 := by
  decide +kernel

theorem s4_1 : lin 2374649 2 946500 1500521 = 1 := by
  decide +kernel

theorem I4 : (∏ n ∈ Finset.Ico 869140 946502, n) ≡ 1 [MOD 2374649] := by
  have c0 := start8 2374649 9670 869140 946500 1500521 (by norm_num) s4_0
  have c1 := glue (seg 2374649 946500 946502 1500521 1 (by norm_num) s4_1) c0 (by norm_num) (by norm_num)
  exact c1.symm

theorem s5_0 : lin8 2374649 440 946502 1 = 1674034 := by
  decide +kernel

theorem s5_1 : lin 2374649 5 950022 1674034 = 1 := by
  decide +kernel

theorem I5 : (∏ n ∈ Finset.Ico 946502 950027, n) ≡ 1 [MOD 2374649] := by
  have c0 := start8 2374649 440 946502 950022 1674034 (by norm_num) s5_0
  have c1 := glue (seg 2374649 950022 950027 1674034 1 (by norm_num) s5_1) c0 (by norm_num) (by norm_num)
  exact c1.symm

theorem s6_0 : lin8 2374649 25000 950027 1 = 761592 := by
  decide +kernel

theorem s6_1 : lin8 2374649 25000 1150027 761592 = 897935 := by
  decide +kernel

theorem s6_2 : lin8 2374649 7596 1350027 897935 = 1 := by
  decide +kernel

theorem I6 : (∏ n ∈ Finset.Ico 950027 1410795, n) ≡ 1 [MOD 2374649] := by
  have c0 := start8 2374649 25000 950027 1150027 761592 (by norm_num) s6_0
  have c1 := glue (seg8 2374649 25000 1150027 1350027 761592 897935 (by norm_num) s6_1) c0 (by norm_num) (by norm_num)
  have c2 := glue (seg8 2374649 7596 1350027 1410795 897935 1 (by norm_num) s6_2) c1 (by norm_num) (by norm_num)
  exact c2.symm

theorem s7_0 : lin8 2374649 2169 1410795 1 = 480220 := by
  decide +kernel

theorem s7_1 : lin 2374649 1 1428147 480220 = 1 := by
  decide +kernel

theorem I7 : (∏ n ∈ Finset.Ico 1410795 1428148, n) ≡ 1 [MOD 2374649] := by
  have c0 := start8 2374649 2169 1410795 1428147 480220 (by norm_num) s7_0
  have c1 := glue (seg 2374649 1428147 1428148 480220 1 (by norm_num) s7_1) c0 (by norm_num) (by norm_num)
  exact c1.symm

theorem s8_0 : lin8 2374649 9670 1428148 1 = 978261 := by
  decide +kernel

theorem s8_1 : lin 2374649 2 1505508 978261 = 1 := by
  decide +kernel

theorem I8 : (∏ n ∈ Finset.Ico 1428148 1505510, n) ≡ 1 [MOD 2374649] := by
  have c0 := start8 2374649 9670 1428148 1505508 978261 (by norm_num) s8_0
  have c1 := glue (seg 2374649 1505508 1505510 978261 1 (by norm_num) s8_1) c0 (by norm_num) (by norm_num)
  exact c1.symm

theorem s9_0 : lin8 2374649 2945 1505510 1 = 842606 := by
  decide +kernel

theorem s9_1 : lin 2374649 2 1529070 842606 = 1 := by
  decide +kernel

theorem I9 : (∏ n ∈ Finset.Ico 1505510 1529072, n) ≡ 1 [MOD 2374649] := by
  have c0 := start8 2374649 2945 1505510 1529070 842606 (by norm_num) s9_0
  have c1 := glue (seg 2374649 1529070 1529072 842606 1 (by norm_num) s9_1) c0 (by norm_num) (by norm_num)
  exact c1.symm

theorem s10_0 : lin8 2374649 6955 1529072 1 = 528460 := by
  decide +kernel

theorem s10_1 : lin 2374649 4 1584712 528460 = 1 := by
  decide +kernel

theorem I10 : (∏ n ∈ Finset.Ico 1529072 1584716, n) ≡ 1 [MOD 2374649] := by
  have c0 := start8 2374649 6955 1529072 1584712 528460 (by norm_num) s10_0
  have c1 := glue (seg 2374649 1584712 1584716 528460 1 (by norm_num) s10_1) c0 (by norm_num) (by norm_num)
  exact c1.symm

theorem s11_0 : lin8 2374649 12519 1584716 1 = 1326132 := by
  decide +kernel

theorem s11_1 : lin 2374649 2 1684868 1326132 = 1 := by
  decide +kernel

theorem I11 : (∏ n ∈ Finset.Ico 1584716 1684870, n) ≡ 1 [MOD 2374649] := by
  have c0 := start8 2374649 12519 1584716 1684868 1326132 (by norm_num) s11_0
  have c1 := glue (seg 2374649 1684868 1684870 1326132 1 (by norm_num) s11_1) c0 (by norm_num) (by norm_num)
  exact c1.symm

theorem s12_0 : lin8 2374649 25000 1684870 1 = 1827209 := by
  decide +kernel

theorem s12_1 : lin8 2374649 25000 1884870 1827209 = 812289 := by
  decide +kernel

theorem s12_2 : lin8 2374649 25000 2084870 812289 = 229612 := by
  decide +kernel

theorem s12_3 : lin8 2374649 11222 2284870 229612 = 1978874 := by
  decide +kernel

theorem s12_4 : lin 2374649 3 2374646 1978874 = 1 := by
  decide +kernel

theorem I12 : (∏ n ∈ Finset.Ico 1684870 2374649, n) ≡ 1 [MOD 2374649] := by
  have c0 := start8 2374649 25000 1684870 1884870 1827209 (by norm_num) s12_0
  have c1 := glue (seg8 2374649 25000 1884870 2084870 1827209 812289 (by norm_num) s12_1) c0 (by norm_num) (by norm_num)
  have c2 := glue (seg8 2374649 25000 2084870 2284870 812289 229612 (by norm_num) s12_2) c1 (by norm_num) (by norm_num)
  have c3 := glue (seg8 2374649 11222 2284870 2374646 229612 1978874 (by norm_num) s12_3) c2 (by norm_num) (by norm_num)
  have c4 := glue (seg 2374649 2374646 2374649 1978874 1 (by norm_num) s12_4) c3 (by norm_num) (by norm_num)
  exact c4.symm

end OMA.E1056K

open OMA.E1056K in
theorem OMA.solution : OMA.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1.H1 := by
  refine ⟨2374649, by norm_num, ![653599, 689780, 789934, 845578, 869140, 946502, 950027, 1410795,
    1428148, 1505510, 1529072, 1584716, 1684870, 2374649], by decide +kernel, ?_⟩
  intro i
  fin_cases i
  exacts [I0, I1, I2, I3, I4, I5, I6, I7, I8, I9, I10, I11, I12]
