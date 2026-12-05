import OMAReductions.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1
import Mathlib

/-!
# Step Erdos1056.erdos_1056.R1.H3.R1.H2.R1.H2: Erdős 1056 for k = 14

At `p = 3408707` the factorial `m! mod p` equals `1` for the fifteen values `m = 0, 1, 560340,
914958, 1134191, 1370691, 1481843, 1605385, 1803321, 1926863, 2038015, 2274515, 2456874, 2608850,
3408705`, so the fourteen consecutive intervals between the boundaries `b = m + 1` (the first one is
`{1}`) have products `≡ 1 (mod 3408707)`. OEIS A060427 counts values among `1!, …, (p - 1)!` and so
sees only thirteen strings here; its `a(14) = 10428007` (J. K. Andersen, 2007) is the least prime
without the one-element string `{1}`, which the statement here allows.

The check uses the same certificate scheme as the step for `k = 13`: a loop `lin8` that multiplies
eight consecutive factors per step and reduces modulo `p`, evaluated by `decide +kernel` on
segments of at most 200000 integers, each its own theorem, and glued by
`Finset.prod_Ico_consecutive`; the one-factor loop `lin` takes the last few factors of an interval.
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

theorem s0_0 : lin 3408707 1 1 1 = 1 := by
  decide +kernel

theorem I0 : (∏ n ∈ Finset.Ico 1 2, n) ≡ 1 [MOD 3408707] := by
  have c0 := start 3408707 1 2 1 (by norm_num) s0_0
  exact c0.symm

theorem s1_0 : lin8 3408707 25000 2 1 = 2223666 := by
  decide +kernel

theorem s1_1 : lin8 3408707 25000 200002 2223666 = 1429551 := by
  decide +kernel

theorem s1_2 : lin8 3408707 20042 400002 1429551 = 1726643 := by
  decide +kernel

theorem s1_3 : lin 3408707 3 560338 1726643 = 1 := by
  decide +kernel

theorem I1 : (∏ n ∈ Finset.Ico 2 560341, n) ≡ 1 [MOD 3408707] := by
  have c0 := start8 3408707 25000 2 200002 2223666 (by norm_num) s1_0
  have c1 := glue (seg8 3408707 25000 200002 400002 2223666 1429551 (by norm_num) s1_1) c0 (by norm_num) (by norm_num)
  have c2 := glue (seg8 3408707 20042 400002 560338 1429551 1726643 (by norm_num) s1_2) c1 (by norm_num) (by norm_num)
  have c3 := glue (seg 3408707 560338 560341 1726643 1 (by norm_num) s1_3) c2 (by norm_num) (by norm_num)
  exact c3.symm

theorem s2_0 : lin8 3408707 25000 560341 1 = 127584 := by
  decide +kernel

theorem s2_1 : lin8 3408707 19327 760341 127584 = 2016414 := by
  decide +kernel

theorem s2_2 : lin 3408707 2 914957 2016414 = 1 := by
  decide +kernel

theorem I2 : (∏ n ∈ Finset.Ico 560341 914959, n) ≡ 1 [MOD 3408707] := by
  have c0 := start8 3408707 25000 560341 760341 127584 (by norm_num) s2_0
  have c1 := glue (seg8 3408707 19327 760341 914957 127584 2016414 (by norm_num) s2_1) c0 (by norm_num) (by norm_num)
  have c2 := glue (seg 3408707 914957 914959 2016414 1 (by norm_num) s2_2) c1 (by norm_num) (by norm_num)
  exact c2.symm

theorem s3_0 : lin8 3408707 25000 914959 1 = 2781108 := by
  decide +kernel

theorem s3_1 : lin8 3408707 2404 1114959 2781108 = 591828 := by
  decide +kernel

theorem s3_2 : lin 3408707 1 1134191 591828 = 1 := by
  decide +kernel

theorem I3 : (∏ n ∈ Finset.Ico 914959 1134192, n) ≡ 1 [MOD 3408707] := by
  have c0 := start8 3408707 25000 914959 1114959 2781108 (by norm_num) s3_0
  have c1 := glue (seg8 3408707 2404 1114959 1134191 2781108 591828 (by norm_num) s3_1) c0 (by norm_num) (by norm_num)
  have c2 := glue (seg 3408707 1134191 1134192 591828 1 (by norm_num) s3_2) c1 (by norm_num) (by norm_num)
  exact c2.symm

theorem s4_0 : lin8 3408707 25000 1134192 1 = 1715984 := by
  decide +kernel

theorem s4_1 : lin8 3408707 4562 1334192 1715984 = 2975357 := by
  decide +kernel

theorem s4_2 : lin 3408707 4 1370688 2975357 = 1 := by
  decide +kernel

theorem I4 : (∏ n ∈ Finset.Ico 1134192 1370692, n) ≡ 1 [MOD 3408707] := by
  have c0 := start8 3408707 25000 1134192 1334192 1715984 (by norm_num) s4_0
  have c1 := glue (seg8 3408707 4562 1334192 1370688 1715984 2975357 (by norm_num) s4_1) c0 (by norm_num) (by norm_num)
  have c2 := glue (seg 3408707 1370688 1370692 2975357 1 (by norm_num) s4_2) c1 (by norm_num) (by norm_num)
  exact c2.symm

theorem s5_0 : lin8 3408707 13894 1370692 1 = 1 := by
  decide +kernel

theorem I5 : (∏ n ∈ Finset.Ico 1370692 1481844, n) ≡ 1 [MOD 3408707] := by
  have c0 := start8 3408707 13894 1370692 1481844 1 (by norm_num) s5_0
  exact c0.symm

theorem s6_0 : lin8 3408707 15442 1481844 1 = 744062 := by
  decide +kernel

theorem s6_1 : lin 3408707 6 1605380 744062 = 1 := by
  decide +kernel

theorem I6 : (∏ n ∈ Finset.Ico 1481844 1605386, n) ≡ 1 [MOD 3408707] := by
  have c0 := start8 3408707 15442 1481844 1605380 744062 (by norm_num) s6_0
  have c1 := glue (seg 3408707 1605380 1605386 744062 1 (by norm_num) s6_1) c0 (by norm_num) (by norm_num)
  exact c1.symm

theorem s7_0 : lin8 3408707 24742 1605386 1 = 1 := by
  decide +kernel

theorem I7 : (∏ n ∈ Finset.Ico 1605386 1803322, n) ≡ 1 [MOD 3408707] := by
  have c0 := start8 3408707 24742 1605386 1803322 1 (by norm_num) s7_0
  exact c0.symm

theorem s8_0 : lin8 3408707 15442 1803322 1 = 1116022 := by
  decide +kernel

theorem s8_1 : lin 3408707 6 1926858 1116022 = 1 := by
  decide +kernel

theorem I8 : (∏ n ∈ Finset.Ico 1803322 1926864, n) ≡ 1 [MOD 3408707] := by
  have c0 := start8 3408707 15442 1803322 1926858 1116022 (by norm_num) s8_0
  have c1 := glue (seg 3408707 1926858 1926864 1116022 1 (by norm_num) s8_1) c0 (by norm_num) (by norm_num)
  exact c1.symm

theorem s9_0 : lin8 3408707 13894 1926864 1 = 1 := by
  decide +kernel

theorem I9 : (∏ n ∈ Finset.Ico 1926864 2038016, n) ≡ 1 [MOD 3408707] := by
  have c0 := start8 3408707 13894 1926864 2038016 1 (by norm_num) s9_0
  exact c0.symm

theorem s10_0 : lin8 3408707 25000 2038016 1 = 3060094 := by
  decide +kernel

theorem s10_1 : lin8 3408707 4562 2238016 3060094 = 2373190 := by
  decide +kernel

theorem s10_2 : lin 3408707 4 2274512 2373190 = 1 := by
  decide +kernel

theorem I10 : (∏ n ∈ Finset.Ico 2038016 2274516, n) ≡ 1 [MOD 3408707] := by
  have c0 := start8 3408707 25000 2038016 2238016 3060094 (by norm_num) s10_0
  have c1 := glue (seg8 3408707 4562 2238016 2274512 3060094 2373190 (by norm_num) s10_1) c0 (by norm_num) (by norm_num)
  have c2 := glue (seg 3408707 2274512 2274516 2373190 1 (by norm_num) s10_2) c1 (by norm_num) (by norm_num)
  exact c2.symm

theorem s11_0 : lin8 3408707 22794 2274516 1 = 2261752 := by
  decide +kernel

theorem s11_1 : lin 3408707 7 2456868 2261752 = 1 := by
  decide +kernel

theorem I11 : (∏ n ∈ Finset.Ico 2274516 2456875, n) ≡ 1 [MOD 3408707] := by
  have c0 := start8 3408707 22794 2274516 2456868 2261752 (by norm_num) s11_0
  have c1 := glue (seg 3408707 2456868 2456875 2261752 1 (by norm_num) s11_1) c0 (by norm_num) (by norm_num)
  exact c1.symm

theorem s12_0 : lin8 3408707 18997 2456875 1 = 1 := by
  decide +kernel

theorem I12 : (∏ n ∈ Finset.Ico 2456875 2608851, n) ≡ 1 [MOD 3408707] := by
  have c0 := start8 3408707 18997 2456875 2608851 1 (by norm_num) s12_0
  exact c0.symm

theorem s13_0 : lin8 3408707 25000 2608851 1 = 2258862 := by
  decide +kernel

theorem s13_1 : lin8 3408707 25000 2808851 2258862 = 868856 := by
  decide +kernel

theorem s13_2 : lin8 3408707 25000 3008851 868856 = 1529258 := by
  decide +kernel

theorem s13_3 : lin8 3408707 24981 3208851 1529258 = 2086734 := by
  decide +kernel

theorem s13_4 : lin 3408707 7 3408699 2086734 = 1 := by
  decide +kernel

theorem I13 : (∏ n ∈ Finset.Ico 2608851 3408706, n) ≡ 1 [MOD 3408707] := by
  have c0 := start8 3408707 25000 2608851 2808851 2258862 (by norm_num) s13_0
  have c1 := glue (seg8 3408707 25000 2808851 3008851 2258862 868856 (by norm_num) s13_1) c0 (by norm_num) (by norm_num)
  have c2 := glue (seg8 3408707 25000 3008851 3208851 868856 1529258 (by norm_num) s13_2) c1 (by norm_num) (by norm_num)
  have c3 := glue (seg8 3408707 24981 3208851 3408699 1529258 2086734 (by norm_num) s13_3) c2 (by norm_num) (by norm_num)
  have c4 := glue (seg 3408707 3408699 3408706 2086734 1 (by norm_num) s13_4) c3 (by norm_num) (by norm_num)
  exact c4.symm

end OMA.E1056K

open OMA.E1056K in
theorem OMA.solution : OMA.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1.H2 := by
  refine ⟨3408707, by norm_num, ![1, 2, 560341, 914959, 1134192, 1370692, 1481844, 1605386, 1803322,
    1926864, 2038016, 2274516, 2456875, 2608851, 3408706], by decide +kernel, ?_⟩
  intro i
  fin_cases i
  exacts [I0, I1, I2, I3, I4, I5, I6, I7, I8, I9, I10, I11, I12, I13]
