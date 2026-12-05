import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R2.H2.R1.H4: hypothesis H4 of reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R2.H2.R1

/-!
# The only repeated odd prime is 7 or 31 and the exponent of 2 is even: that exponent is at most 19

Let `n = 2 ^ a * z ^ e * (simple odd primes)` be unitary perfect with `z = 7` or `z = 31` and `a` even. Then
`a ≤ 19`. Nothing else is assumed (no residue condition on `a` or on `e`).

Setting. `P` is the set of simple odd primes; every `p` in `P` has `p + 1 = 2 ^ i * z ^ j * d` with `d` a product of
distinct members of `P`, each of which divides only this `p + 1`, and
`(1 + 1 / 2 ^ a) * (1 + 1 / z ^ e) * prod (1 + 1 / p) = 2`. As `z = 1 mod 3`, the number `1 + z ^ e` is prime to 3.

* `e ≥ 3`. Indeed `e ≥ 2`, and `e = 2` is impossible: `7 ^ 2 + 1 = 2 * 5 ^ 2` would make 5 a repeated prime, and
  `31 ^ 2 + 1 = 2 * 13 * 37` forces the simple primes 37, 19 (from 38) and 5 (from 20), where 5 then has a second
  source (`5 ∣ 2 ^ a + 1` when `a = 2 mod 4`) or is a second simple prime with `3 ∣ p + 1` (when `4 ∣ a`, see below).
* `a = 2 mod 4`. Then `5 ∣ 2 ^ a + 1` is a simple prime that divides no `p + 1`, and `3 ∣ 5 + 1` is a simple prime.
* `4 ∣ a`. Then `2 ^ a + 1 = 2 mod 3` has a prime factor `q = 2 mod 3`. It is a simple prime, so 3 is a simple prime
  as well, `q` is the only member of `P` with `3 ∣ q + 1`, and `q = 1 mod 8` because 2 has order divisible by 8
  modulo `q`. Hence no prime that is `2 mod 3` and not `1 mod 8` is simple: 5, 11, 23, 47, 83 are excluded.
  This holds for every Fermat level, also those whose Fermat number has no known factor: `q` itself is never needed.

In each of the four cases a certified frontier a3 over states `St P X Y N` (the members of the list `X` are
simple primes, those of `Y` are not, every simple prime below `N` is in `X`) ends in a contradiction for
`a ≥ 20`: a simple prime of the window `[N, 2 * N - 1)` outside `X` is `2 ^ i * z ^ j * d - 1` with `d` a product
of distinct open members of `X`; a state dies when the weight of `X` alone is at least 2 (`d5`) or when the
weight of `X` times the largest possible weight above `N` is below 2 (`d3`: Graham paths that start above an
open member of `X`, at a leaf `2 ^ k * z ^ j - 1`, or at a Mersenne prime). Start states and sizes:
`z = 7`, `a = 2 mod 4`: `X = [5, 3]`, `Y = [7]`, 297 steps; `z = 31`, `a = 2 mod 4`: `X = [5, 3]`, `Y = [31]`,
102 steps (frontier at most 7933); `z = 7`, `4 ∣ a`: `X = [3]`, `Y = [7, 5, 11, 23, 47, 83]`, 46 steps;
`z = 31`, `4 ∣ a`: `X = [3]`, `Y = [31, 5, 11, 23, 47]`, 25 steps.

Credit. Sections 1 to 6 (the a3 and its soundness proof) are the frontier a3 of @aroth01 (merged proof of
the step `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2`) in the form with a list of closed
primes and the bounds `e ≥ 3`, `a ≥ 20` used by a teammate for the step
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H1.R1.H2`; they are copied here without change. The base lemmas
(`facts`, `path_bound`, `tail_bound`, `zleaf_bound`, `zleaf_form`, `exists_child`, `S_sq`, `exists_prime_mod3`,
`kernel_balance_one`) are those of reduction `...R1.H2.R1.H1.R1` by @adammcarter; `b6` is adapted from
the merged reduction `...R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H3.R1`. New here: the treatment of `4 ∣ a` through the
unknown prime `q` (the list `Y` of excluded primes replaces any knowledge of the factors of `2 ^ a + 1`), the
exclusion of `e = 2`, the four start states and their evaluations, and the removal of every side condition.
The reduction file says that @AtTheGallows has an independent argument for this statement with the bound 31
(pull request 44492); the present proof does not use it.
-/

namespace S25E1052MersenneEven

open Finset

private def Qf (P : Finset ℕ) (X : List ℕ) : Finset ℕ := P.filter (fun p => p ∉ X)
private def mf {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a : α}
    (h : a ∈ s.filter p) : a ∈ s ∧ p a := Finset.mem_filter.mp h
private def mfm {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a : α}
    (h : a ∈ s ∧ p a) : a ∈ s.filter p := Finset.mem_filter.mpr h

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B two_pow_of_no_odd_prime five_dvd_two_pow_add_one prime_dvd_prime_pow zleaf_form
  zleaf_bound kernel_balance_one exists_prime_mod3 S_sq)

-- Section 1. The checks, as computable functions on lists of numbers. The repeated prime `z` and the list `cl` of
-- closed primes are parameters.

/-- The products of the sublists of a list that are at most `N`. -/
def a6 (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => a6 N t ++ ((a6 N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- `b8 v f b e` is `b ^ e % v` when `e < 256 ^ f`. -/
def b8 (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (b8 v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

/-- A certificate that the number `v` is not prime: a small proper factor, or the failure of Fermat's test to
the base 2 or 3. -/
def e2 (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (b8 v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && b8 v 8 3 (v - 1) != 1 % v)))

/-- Membership in a list, as a computation on numerals. -/
def b4 (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || b4 v t

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def a2 (cl X : List ℕ) : List ℕ :=
  X.filter (fun c => !(b4 c cl) && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def b3 (cl : List ℕ) (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if !(b4 y cl) && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def a1 (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `z ^ j ≤ N` and `d` a product of distinct open members of
`X` with `z ^ j * d ≤ N`, the only number `2 ^ i * z ^ j * d - 1` in `[N, 2 * N)`. -/
def b9 (z : ℕ) (O : List ℕ) (N : ℕ) : List ℕ :=
  (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j =>
    (a6 (N / z ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def a7 (z : ℕ) (cl X : List ℕ) (N : ℕ) : List ℕ := b9 z (a2 cl X) N

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def a8 (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || e2 v || b4 v X || b4 v Y

/-- The least member of a list, if any. -/
def b5 : List ℕ → Option ℕ
  | [] => none
  | v :: t => match b5 t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not a8, with the members of `l` above it. -/
def a5 (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match b5 l with
    | none => none
    | some v => if a8 X Y v then a5 X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

/-- The weight of `X` alone is already too large. -/
def d6 (Pi S : ℕ) : Bool := Nat.ble (2 * Pi) S

/-- The number of `j ≥ 1` with `z ^ j ≤ N`: the fibers `2 ^ k * z ^ j - 1` that are bounded one by one. -/
def a4 (z N : ℕ) : ℕ := ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def d2 (z : ℕ) (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 20 + 1) * (z ^ 3 + 1) * S * (N + 1) ^ (O.length + (a4 z N + 1)) * z ^ (a4 z N + 1))
      (2 * 2 ^ 20 * z ^ 3 * Pi * (N - 1) ^ O.length * (N - 3) ^ (a4 z N + 1) * (z ^ (a4 z N + 1) - 3))

-- Section 2. The setting and the state of the a3.

/-- What is known about the set `P` of simple odd primes of `n = 2 ^ m * z ^ e * ∏ P` (`K = z ^ e`,
`K' = 1 + z ^ e`, `3 ≤ e`, `20 ≤ m`); no member of `cl` divides a `p + 1`. -/
structure c4 (z : ℕ) (cl : List ℕ) (P : Finset ℕ) (m K K' : ℕ) : Prop where
  hz : z.Prime
  hz5 : 5 ≤ z
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p
  hK0 : 0 < K
  hKK : K ≤ K'
  hKq : (K' : ℚ) / K ≤ ((z : ℚ) ^ 3 + 1) / (z : ℚ) ^ 3
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hcl : ∀ c ∈ cl, ∀ p ∈ P, ¬ c ∣ p + 1
  hm : 20 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem f3 {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem f4 {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem a0 (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ a6 N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold a6
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', a0 N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (a0 N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem c2 (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → b8 v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold b8
    rw [c2 v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem e7 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : e2 p = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
  unfold e2
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    have hq1 : 1 < q := hsm q hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega
  · rw [Bool.and_eq_false_iff]
    by_cases hlt : p < 2 ^ 64
    · right
      have hfuel : p - 1 < 256 ^ 8 := by
        norm_num at hlt ⊢
        omega
      rw [Bool.or_eq_false_iff, c2 p 8 2 (p - 1) hfuel, hfermat 2 Nat.prime_two (Ne.symm hp2)]
      refine ⟨bne_self_eq_false' .., ?_⟩
      rw [Bool.and_eq_false_iff]
      by_cases h3 : 3 < p
      · right
        rw [c2 p 8 3 (p - 1) hfuel, hfermat 3 Nat.prime_three (by omega)]
        exact bne_self_eq_false' ..
      · left
        by_contra hb
        rw [Bool.not_eq_false, Nat.blt_eq] at hb
        exact h3 hb
    · left
      by_contra hb
      rw [Bool.not_eq_false, Nat.blt_eq] at hb
      exact hlt hb

theorem c5 : ∀ l : List ℕ, b5 l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold b5 at h
    split at h <;> exact absurd h (by simp)

theorem b7 : ∀ (l : List ℕ) (y : ℕ), b5 l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [b5] at h
  | v :: t, y, h => by
    unfold b5 at h
    split at h
    · rename_i hn
      have ht := c5 t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := b7 t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem a9 (v : ℕ) : ∀ l : List ℕ, b4 v l = true ↔ v ∈ l
  | [] => by simp [b4]
  | x :: t => by
    unfold b4
    rw [Bool.or_eq_true, a9 v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem c3 {X Y : List ℕ} {y v : ℕ} (h : a8 X (y :: Y) v = false) : a8 X Y v = false ∧ v ≠ y := by
  unfold a8 at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(a9 v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, a9] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem b0 (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    a5 X Y f l = some (y, r) →
    y ∈ l ∧ a8 X Y y = false ∧ (∀ v ∈ l, a8 X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, a8 X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [a5] at h
  | f + 1, l, y, r, h => by
    unfold a5 at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := b7 l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := b0 X Y f _ y r h
        have hne : ∀ w ∈ l, a8 X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

theorem c1 (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → a5 X Y f l = none →
    ∀ v ∈ l, a8 X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold a5 at h
    split at h
    · rename_i hn
      rw [c5 l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := b7 l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := c1 X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem c0 {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem c9 {cl X : List ℕ} {c : ℕ} (hc : c ∈ X) (hcl : c ∉ cl)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ a2 cl X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  have hm : b4 c cl = false := by
    by_contra hb
    rw [Bool.not_eq_false, a9] at hb
    exact hcl hb
  simp only [hm, Bool.not_false, Bool.true_and, bne_iff_ne, ne_eq, List.all_eq_true]
  exact fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)

theorem c8 (cl : List ℕ) (y : ℕ) (X : List ℕ) :
    a2 cl (y :: X) = b3 cl y X (a2 cl X) := by
  unfold a2 b3
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => !(b4 c cl) && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (!(b4 c cl) && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem d4 {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = a1 X :=
  List.prod_toFinset _ hn

theorem e0 {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem d7 {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem e8 {z m K K' : ℕ} {cl : List ℕ} {P : Finset ℕ} (C : c4 z cl P m K K') {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ a7 z cl X N ∧ a8 X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hz1 : z ≠ 1 := by
    have := C.hz5
    omega
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 z hz1
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * z ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ z := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ a2 cl X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine c9 hcX (fun hmem => C.hcl c hmem p hp hcp) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (a2 cl X).prod := c0
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : z ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < z ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (z ^ j * d) := by rw [hiu, hjd]
  have hwN : z ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (z ^ j * d) ≤ 2 ^ i * (z ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < z ^ j := Nat.pos_of_ne_zero (by
    intro h0
    rw [h0, zero_mul] at hw0
    exact absurd hw0 (lt_irrefl 0))
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [mul_zero] at hw0
    exact absurd hw0 (lt_irrefl 0))
  have hzjN : z ^ j ≤ N := (Nat.le_mul_of_pos_right _ hd0).trans hwN
  have hjlt : j < Nat.log2 N + 2 := by
    have h1 : 2 ^ j ≤ z ^ j := Nat.pow_le_pow_left (by have := C.hz5; omega) j
    have h2 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    by_contra hge
    have h3 : 2 ^ (Nat.log2 N + 2) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    rw [pow_succ] at h3
    omega
  have hmem : d ∈ a6 (N / z ^ j) (a2 cl X) := a0 _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hv : 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1 = p := by
    rw [d7 hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold a7 b9
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjlt, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [Nat.ble_eq]
    exact hzjN
  · unfold a8
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, e7 hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, a9] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, a9] at hc
      exact hY p hc hp

theorem d9 {z m K K' : ℕ} {cl : List ℕ} {P : Finset ℕ} (C : c4 z cl P m K K') {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ a7 z cl X N, a8 X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := e8 C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem d5 {z m K K' : ℕ} {cl : List ℕ} {P : Finset ℕ} (C : c4 z cl P m K K') {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : d6 X.prod (a1 X) = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [d6, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := prod_sdiff hF (f := fun p => p + 1)
  have h2 := prod_sdiff hF (f := fun p => p)
  rw [d4 hXn] at h1
  rw [e0 hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < a1 X := by
    unfold a1
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have hK' : 0 < K' := lt_of_lt_of_le C.hK0 C.hKK
  have key : 2 ^ (m + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * a1 X) :=
    calc 2 ^ (m + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * (K * ((∏ p ∈ P \ X.toFinset, p) * (2 * X.prod))) := by ring
      _ ≤ 2 ^ m * (K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * a1 X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul C.hKK (Nat.mul_le_mul hQ hchk))
      _ < (2 ^ m + 1) * (K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * a1 X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hK' (Nat.mul_pos hpos hSpos))
      _ = (2 ^ m + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * a1 X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem d0 {z m K K' : ℕ} {cl : List ℕ} {P : Finset ℕ} (C : c4 z cl P m K K') :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hKq : (0 : ℚ) < K := by exact_mod_cast C.hK0
  have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem c6 : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (a1 X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [a1]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := c6 t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold a1 at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

/-- The leaves `2 ^ k * z ^ j - 1` that are at least `N`: the fibers `j = i, ..., i + J - 1` one by one, the
others together. -/
theorem f1 {z N : ℕ} (hz : 4 ≤ z) (hN : 5 ≤ N) : ∀ (J i : ℕ) (L : Finset ℕ), 1 ≤ i →
    (∀ q ∈ L, ∃ k j, 1 ≤ k ∧ i ≤ j ∧ q + 1 = 2 ^ k * z ^ j) → (∀ q ∈ L, N ≤ q) →
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ J * ((z : ℚ) ^ (i + J) / ((z : ℚ) ^ (i + J) - 3))
  | 0, i, L, hi, hL, _ => by
    rw [pow_zero, one_mul, add_zero]
    exact zleaf_bound hz i hi L hL
  | J + 1, i, L, hi, hL, hLN => by
    classical
    have hN5 : (5 : ℚ) ≤ N := by exact_mod_cast hN
    have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
    have hsplit := prod_filter_mul_prod_filter_not L (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i)
      (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
    have h1 : ∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
      refine tail_bound _ _ N rfl (by omega) (fun q hq => hLN q (mf hq).1)
        (fun q hq q' hq' hlt => ?_)
      obtain ⟨k, hk⟩ := (mf hq).2
      obtain ⟨k', hk'⟩ := (mf hq').2
      have hzi : 0 < z ^ i := Nat.pos_of_ne_zero (by positivity)
      have hkk : k < k' := by
        by_contra hge
        have := Nat.mul_le_mul_right (z ^ i) (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
        omega
      have h3 : 2 ^ (k + 1) * z ^ i ≤ 2 ^ k' * z ^ i :=
        Nat.mul_le_mul_right (z ^ i) (Nat.pow_le_pow_right (by norm_num : 0 < 2) hkk)
      have e : 2 ^ (k + 1) * z ^ i = 2 * (2 ^ k * z ^ i) := by ring
      omega
    have h2 := f1 hz hN J (i + 1) (L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i)) (by omega)
      (fun q hq => by
        obtain ⟨hqL, hne⟩ := mf hq
        obtain ⟨k, j, hk, hj, hkj⟩ := hL q hqL
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hlt
        have hji : j = i := by omega
        exact hne ⟨k, hji ▸ hkj⟩)
      (fun q hq => hLN q (mf hq).1)
    have h0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i),
        (((q : ℚ) + 1) / ((q : ℚ) - 1)) := prod_nonneg fun q hq => by
      have : (5 : ℚ) ≤ q := by exact_mod_cast hN.trans (hLN q (mf hq).1)
      exact div_nonneg (by linarith) (by linarith)
    rw [← hsplit]
    calc (∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
          ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1))
        ≤ (((N : ℚ) + 1) / ((N : ℚ) - 3)) * ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ J *
            ((z : ℚ) ^ (i + 1 + J) / ((z : ℚ) ^ (i + 1 + J) - 3))) := mul_le_mul h1 h2 h0 hT0
      _ = (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) * ((z : ℚ) ^ (i + (J + 1)) / ((z : ℚ) ^ (i + (J + 1)) - 3)) := by
          rw [pow_succ, show i + 1 + J = i + (J + 1) by ring]
          ring

theorem d8 {z S Pi N E J : ℕ} (hz : 4 ≤ z) (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 20 + 1) * (z ^ 3 + 1) * S * (N + 1) ^ (E + (J + 1)) * z ^ (J + 1) <
      2 * 2 ^ 20 * z ^ 3 * Pi * (N - 1) ^ E * (N - 3) ^ (J + 1) * (z ^ (J + 1) - 3)) :
    (1 + 1 / (2 : ℚ) ^ 20) * (((z : ℚ) ^ 3 + 1) / (z : ℚ) ^ 3) * ((S : ℚ) / Pi) *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) * ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3))) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have hz3 : 3 < z ^ (J + 1) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) z)
  obtain ⟨w, hw⟩ : ∃ w, z ^ (J + 1) = w + 3 := ⟨z ^ (J + 1) - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  have ew : w + 3 - 3 = w := by omega
  rw [e1, e3, hw, ew] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hwq : (0 : ℚ) < w := by exact_mod_cast (by omega : 0 < w)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hzq : (0 : ℚ) < z := by exact_mod_cast (by omega : 0 < z)
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have hwz : ((z : ℚ)) ^ (J + 1) = w + 3 := by exact_mod_cast hw
  have e : (1 + 1 / (2 : ℚ) ^ 20) * (((z : ℚ) ^ 3 + 1) / (z : ℚ) ^ 3) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      (((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) ^ (J + 1) *
        ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3))) =
      (((2 : ℚ) ^ 20 + 1) * ((z : ℚ) ^ 3 + 1) * S * ((k : ℚ) + 3 + 1) ^ (E + (J + 1)) * ((w : ℚ) + 3)) /
        (2 ^ 20 * (z : ℚ) ^ 3 * Pi * ((k : ℚ) + 2) ^ E * (k : ℚ) ^ (J + 1) * w) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    have e6 : (w : ℚ) + 3 - 3 = w := by ring
    rw [hwz, e4, e5, e6, div_pow, div_pow, pow_add]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem d3 {z m K K' : ℕ} {cl : List ℕ} {P : Finset ℕ} (C : c4 z cl P m K K') {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : d2 z (a2 cl X) (a1 X) X.prod N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [d2, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  have hz4 : 4 ≤ z := by
    have := C.hz5
    omega
  have hz2 : z ≠ 2 := by
    have := C.hz5
    omega
  classical
  obtain ⟨g, hg⟩ := exists_child ({z} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({z} : Finset ℕ) → c ≠ z := fun h h' => h (mem_singleton.mpr h')
  have hQP : ∀ q ∈ Qf P X, q ∈ P := fun q hq => (mf hq).1
  have hQX : ∀ q ∈ Qf P X, q ∉ X := fun q hq => (mf hq).2
  have hQN : ∀ q ∈ Qf P X, N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ z ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ Qf P X, g q ∈ Qf P X → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (Qf P X).card
    (Qf P X) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (Qf P X).filter (fun q => g q ∉ Qf P X) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ Qf P X := fun q hq => by
    rw [← hRdef] at hq
    exact (mf hq).1
  have hRg : ∀ q ∈ R, g q ∉ Qf P X := fun q hq => by
    rw [← hRdef] at hq
    exact (mf hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ a2 cl X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (mfm ⟨hcP, hcX⟩)
    refine c9 hcX (fun hmem => C.hcl _ hmem q hqP (hg q).1)
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hN5q : (5 : ℚ) ≤ N := by exact_mod_cast hN5
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (a2 cl X).length := by
    refine (card_le_card_of_injOn g (t := (a2 cl X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := mf (mem_coe.mp hq)
      exact mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := mf (mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := mf (mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  -- the leaves with z | q + 1, fiber by fiber
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => z ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ a4 z N * ((z : ℚ) ^ (1 + a4 z N) / ((z : ℚ) ^ (1 + a4 z N) - 3)) := by
    refine f1 hz4 hN5 (a4 z N) 1 _ le_rfl (fun q hq => ?_)
      (fun q hq => hQN q (hRQ q (mf (mf hq).1).1))
    obtain ⟨hq1, hzq⟩ := mf hq
    obtain ⟨hqR, hg1'⟩ := mf hq1
    have hqP := hRP q hqR
    refine zleaf_form C.hz hz2 (C.hP q hqP).1 (C.hP q hqP).2 ((hg q).2.1 (not_not.mp hg1')) ?_
    rintro ⟨k, hk⟩
    rw [hk] at hzq
    have := (Nat.prime_dvd_prime_iff_eq C.hz Nat.prime_two).mp (C.hz.dvd_of_dvd_pow hzq)
    exact hz2 this
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := mf hq
      obtain ⟨-, hg1'⟩ := mf hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (mf (mf hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (a2 cl X).length := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN1 hcardA)
    rw [← prod_const]
    exact prod_le_prod (fun q hq => hβ0 q (mf hq).1)
      (fun q hq => hβN q (mf hq).1)
  have hsplit1 := prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => z ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hz3 : (3 : ℚ) < (z : ℚ) ^ (1 + a4 z N) := by
    have h1 : 3 < z ^ (1 + a4 z N) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) z)
    exact_mod_cast h1
  have hZ0 : (0 : ℚ) ≤ (z : ℚ) ^ (1 + a4 z N) / ((z : ℚ) ^ (1 + a4 z N) - 3) :=
    div_nonneg (by linarith) (by linarith)
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (a2 cl X).length *
        ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (a4 z N + 1) *
          ((z : ℚ) ^ (a4 z N + 1) / ((z : ℚ) ^ (a4 z N + 1) - 3))) := by
    rw [← hsplit1, ← hsplit2]
    have hBC : (∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => z ∣ q + 1),
          (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
        ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (a4 z N + 1) *
          ((z : ℚ) ^ (a4 z N + 1) / ((z : ℚ) ^ (a4 z N + 1) - 3)) := by
      have h := mul_le_mul hprodB hprodC
        (prod_nonneg fun q hq => hβ0 q (mf (mf hq).1).1)
        (mul_nonneg (pow_nonneg hT0 _) hZ0)
      refine le_trans h (le_of_eq ?_)
      rw [pow_succ, add_comm 1 (a4 z N)]
      ring
    exact mul_le_mul hprodA hBC
      (mul_nonneg
        (prod_nonneg fun q hq => hβ0 q (mf (mf hq).1).1)
        (prod_nonneg fun q hq => hβ0 q (mf (mf hq).1).1))
      (pow_nonneg hB0 _)
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, c6 X hXpos] at hsplitP
  have hbal := d0 C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := d8 hz4 hN5 hPipos hnum
  have hm20 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 20 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (a1 X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ Qf P X, (1 + 1 / (p : ℚ)) :=
    prod_nonneg fun p _ => by positivity
  have hKq0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hzq : (0 : ℚ) < (z : ℚ) := by exact_mod_cast (by omega : 0 < z)
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      ((a1 X : ℚ) / (X.prod : ℚ) * ∏ p ∈ Qf P X, (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 20) * (((z : ℚ) ^ 3 + 1) / (z : ℚ) ^ 3) * ((a1 X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (a2 cl X).length *
        ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (a4 z N + 1) *
          ((z : ℚ) ^ (a4 z N + 1) / ((z : ℚ) ^ (a4 z N + 1) - 3))) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤
        (1 + 1 / (2 : ℚ) ^ 20) * (((z : ℚ) ^ 3 + 1) / (z : ℚ) ^ 3) :=
      mul_le_mul (by linarith) C.hKq hKq0 (by positivity)
    have h2 : (a1 X : ℚ) / (X.prod : ℚ) * ∏ p ∈ Qf P X, (1 + 1 / (p : ℚ)) ≤
        (a1 X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (a2 cl X).length *
          ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (a4 z N + 1) *
            ((z : ℚ) ^ (a4 z N + 1) / ((z : ℚ) ^ (a4 z N + 1) - 3)))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
        ((a1 X : ℚ) / (X.prod : ℚ) * ∏ p ∈ Qf P X, (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 20) * (((z : ℚ) ^ 3 + 1) / (z : ℚ) ^ 3) * ((a1 X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (a2 cl X).length *
            ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (a4 z N + 1) *
              ((z : ℚ) ^ (a4 z N + 1) / ((z : ℚ) ^ (a4 z N + 1) - 3))))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  have hbal' : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      ((a1 X : ℚ) / (X.prod : ℚ) * ∏ p ∈ Qf P X, (1 + 1 / (p : ℚ))) = 2 := hbal
  linarith

-- Section 6. The a3, run by the kernel.

/-- The a3 with fuel `f` from the state `X`, `Y`, `N`. `O`, `S`, `Pi` are the open members of `X`, the
product of the `x + 1` and the product of `X`, kept up to date; `l` holds the candidates of the window
`[N, 2 * N - 1)` that are still to be looked at. -/
def a3 (z : ℕ) (cl : List ℕ) : ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    d6 Pi S || d2 z O S Pi N ||
      match a5 X Y (l.length + 1) l with
      | none => a3 z cl f X Y (2 * N - 1) O S Pi (b9 z O (2 * N - 1))
      | some (y, r) =>
        a3 z cl f (y :: X) Y y (b3 cl y X O) ((y + 1) * S) (y * Pi)
            (b9 z (b3 cl y X O) y) &&
          a3 z cl f X (y :: Y) N O S Pi r

theorem d1 {z m K K' : ℕ} {cl : List ℕ} {P : Finset ℕ} (C : c4 z cl P m K K') :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = a2 cl X → S = a1 X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ a7 z cl X N, a8 X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ a7 z cl X N) →
      a3 z cl f X Y N O S Pi l = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [a3] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold a3 at h
    rw [Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact d5 C hs h
    · exact d3 C hs h
    · split at h
      · rename_i hnone
        have hall := c1 X Y _ _ (Nat.lt_succ_self _) hnone
        refine d1 C f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun _ hv _ => hv)
          (fun _ hv => hv) h (d9 C hs (by omega) fun v hv hd => ?_)
        rw [hall v (hI v hv hd)] at hd
        exact absurd hd (by simp)
      · rename_i y r hsome
        obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := b0 X Y _ _ y r hsome
        have hylt : y + 1 < 2 * N := by
          have hyc := hII y hymem
          unfold a7 b9 at hyc
          have := (List.mem_filter.mp hyc).2
          rwa [Nat.blt_eq] at this
        have hyd' := hyd
        unfold a8 at hyd'
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
        have hyX : y ∉ X := fun hm => by
          rw [(a9 y X).mpr hm] at hyd'
          exact absurd hyd'.1.2 (by simp)
        rw [Bool.and_eq_true] at h
        have hs' : St P X Y y := d9 C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
        have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hyd'.1.1.1
        by_cases hy : y ∈ P
        · have hl : b9 z (b3 cl y X (a2 cl X)) y = a7 z cl (y :: X) y := by
            unfold a7
            rw [c8]
          exact d1 C f (y :: X) Y y _ _ _ _ (c8 cl y X).symm rfl rfl hy1
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 (f3 hs' hy hyX)
        · exact d1 C f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (c3 hd).1) (c3 hd).1 (c3 hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (f4 hs hy)

/-- One evaluation of the a3, started at a state with the candidates of its window. -/
theorem b1 {z m K K' : ℕ} {cl : List ℕ} {P : Finset ℕ} (C : c4 z cl P m K K') (f : ℕ)
    (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : a3 z cl f X Y N (a2 cl X) (a1 X) X.prod (a7 z cl X N) = true) :
    St P X Y N → False :=
  d1 C f X Y N _ _ _ _ rfl rfl rfl hN (fun _ hv _ => hv) (fun _ hv => hv) h

-- Section 7. The four evaluations.

set_option maxHeartbeats 0 in
theorem f7 : a3 7 [5] 1000 [5, 3] [7] 3 (a2 [5] [5, 3]) (a1 [5, 3]) ([5, 3] : List ℕ).prod
    (a7 7 [5] [5, 3] 3) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem f5 : a3 31 [5] 1000 [5, 3] [31] 3 (a2 [5] [5, 3]) (a1 [5, 3]) ([5, 3] : List ℕ).prod
    (a7 31 [5] [5, 3] 3) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem f8 : a3 7 [] 1000 [3] [7, 5, 11, 23, 47, 83] 3 (a2 [] [3]) (a1 [3]) ([3] : List ℕ).prod
    (a7 7 [] [3] 3) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem f6 : a3 31 [] 1000 [3] [31, 5, 11, 23, 47] 3 (a2 [] [3]) (a1 [3]) ([3] : List ℕ).prod
    (a7 31 [] [3] 3) = true := by
  decide +kernel

-- Section 8. The setting for z = 7 and z = 31 with an even exponent of 2, and the step.

/-- If `x ^ (2 ^ k) = -1` in `ZMod q`, then `2 ^ (k + 1)` divides `q - 1`. Adapted from the merged reduction
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H3.R1` (same name there). -/
theorem b6 {q : ℕ} [Fact q.Prime] {x : ZMod q} {k : ℕ}
    (hne : (-1 : ZMod q) ≠ 1) (h : x ^ (2 ^ k) = -1) : 2 ^ (k + 1) ∣ q - 1 := by
  have hn : x ^ (2 ^ k) ≠ 1 := h ▸ hne
  have hf : x ^ (2 ^ (k + 1)) = 1 := by rw [pow_succ, pow_mul, h]; norm_num
  have hh := orderOf_eq_prime_pow (p := 2) hn hf
  have hpos : 0 < 2 ^ k := by positivity
  have hx : x ≠ 0 := by
    intro e
    rw [e, zero_pow hpos.ne'] at h
    exact (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod q) ≠ 0)) h.symm
  rw [← hh]
  exact ZMod.orderOf_dvd_card_sub_one hx

/-- An odd prime divisor of `2 ^ a + 1` with `4 ∣ a` is `1` modulo `8`. -/
theorem c7 {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (h4 : 4 ∣ a) (hd : q ∣ 2 ^ a + 1) :
    q % 8 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, rfl⟩ := h4
  have twoNZ : (2 : ZMod q) ≠ 0 := by
    have hq' : ¬ q ∣ 2 := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 q).mp hq'
  have mn : (-1 : ZMod q) ≠ 1 := by
    intro h
    apply twoNZ
    linear_combination -h
  have zero : ((2 : ZMod q) ^ (4 * k)) + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have powA : (2 : ZMod q) ^ (4 * k) = -1 := eq_neg_of_add_eq_zero_left zero
  have hhalf : ((2 : ZMod q) ^ k) ^ 4 = -1 := by rw [← pow_mul, Nat.mul_comm k 4, powA]
  have div8 := b6 (x := (2 : ZMod q) ^ k) (k := 2) mn hhalf
  have h2le := hq.two_le
  norm_num at div8
  omega

/-- The balance of a unitary perfect number whose only repeated odd prime is `z`. -/
theorem f2 {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz7 : 7 ≤ z)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    (∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), p.Prime ∧ p ≠ 2) ∧
    z ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) ∧
    2 ≤ n.factorization z ∧
    (2 ^ padicValNat 2 n + 1) * (1 + z ^ n.factorization z) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), (p + 1) =
      2 ^ (padicValNat 2 n + 1) * z ^ n.factorization z *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), p := by
  have hn0 : n ≠ 0 := h.2.ne'
  obtain ⟨hzn, hsimple⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hS
  have hz2 : z ≠ 2 := by omega
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩) hz2 hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  refine ⟨hP, ?_, ?_, E⟩
  · intro hmem
    exact (mf hmem).2 (mem_singleton.mpr rfl)
  · exact (hz.pow_dvd_iff_le_factorization hn0).mp ((hS z).mpr rfl).2.2

/-- The context of the a3, for a list `cl` of closed primes. -/
theorem e9 {z m e : ℕ} {P : Finset ℕ} {cl : List ℕ} (hz : z.Prime) (hz7 : 7 ≤ z)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (he3 : 3 ≤ e) (hm : 20 ≤ m)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hcl : ∀ c ∈ cl, ∀ p ∈ P, ¬ c ∣ p + 1) : c4 z cl P m (z ^ e) (1 + z ^ e) := by
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (e := e) hz) E
  have hzq : (7 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz7
  have hpow : (z : ℚ) ^ 3 ≤ (z : ℚ) ^ e := pow_le_pow_right₀ (by linarith) he3
  have hp3 : (0 : ℚ) < (z : ℚ) ^ 3 := by positivity
  have hpe : (0 : ℚ) < (z : ℚ) ^ e := by positivity
  exact
    { hz := hz
      hz5 := by omega
      hP := hP
      E := E
      hK0 := Nat.pos_of_ne_zero (by positivity)
      hKK := Nat.le_add_left _ _
      hKq := by
        push_cast
        rw [div_le_div_iff₀ hpe hp3]
        nlinarith [hpow]
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hnz hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hnz hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hnz hcz) p hp
      hcl := hcl
      hm := hm }

/-- A start state at the frontier 3. -/
theorem b2 {P : Finset ℕ} {X Y : List ℕ} (hPp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hX : ∀ x ∈ X, x ∈ P) (hn : X.Nodup) (hY : ∀ y ∈ Y, y ∉ P) : St P X Y 3 := by
  refine ⟨hX, hn, hY, fun p hp hp3 => ?_⟩
  have hpp := (hPp p hp).1
  have hp2 := (hPp p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H2_R1.H4 := by
  refine ⟨19, fun n h z hz731 hS heven => ?_⟩
  by_contra hlt
  have hm : 20 ≤ padicValNat 2 n := by omega
  have hz : z.Prime := ((hS z).mpr rfl).1
  have hz7 : 7 ≤ z := by rcases hz731 with rfl | rfl <;> norm_num
  have hz3 : z % 3 = 1 := by rcases hz731 with rfl | rfl <;> norm_num
  obtain ⟨hP, hzP, he2, E⟩ := f2 h hz hz7 hS
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) = P at hP E hzP
  generalize padicValNat 2 n = m at E hm heven
  generalize n.factorization z = e at E he2
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (mem_singleton.mp h')
  have hK := prime_dvd_prime_pow (e := e) hz
  obtain ⟨S1, S2, S3, S4, -, -, S7, -⟩ := facts hP hK E
  have hcase : m % 4 = 2 ∨ 4 ∣ m := by
    obtain ⟨k, hk⟩ := heven
    omega
  -- when 4 ∣ m: the prime q = 2 mod 3 of 2 ^ m + 1 is the only simple prime with 3 ∣ q + 1, and q = 1 mod 8
  have hroot : 4 ∣ m → ∃ q0 : ℕ, q0 ∈ P ∧ 3 ∣ q0 + 1 ∧ q0 % 8 = 1 := by
    intro h4
    have hmod : (2 ^ m + 1) % 3 = 2 := by
      obtain ⟨k, rfl⟩ := h4
      rw [pow_mul, Nat.add_mod, Nat.pow_mod]
      norm_num
    obtain ⟨q0, hq0, hq0d, hq03⟩ := exists_prime_mod3 _ hmod
    have hq02 : q0 ≠ 2 := by
      rintro rfl
      have hd2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
      omega
    have hq0z : q0 ≠ z := by
      intro hqz
      rw [hqz] at hq03
      omega
    exact ⟨q0, S2 q0 hq0 hq02 (hnz hq0z) hq0d, by omega, c7 hq0 hq02 h4 hq0d⟩
  -- the exponent of z is at least 3
  have he3 : 3 ≤ e := by
    by_contra hne
    have he : e = 2 := by omega
    subst he
    rcases hz731 with rfl | rfl
    · exact S_sq hP hK E (c := 5) (by norm_num) (by norm_num) (hnz (by norm_num))
        (((by norm_num : 5 * 5 ∣ 1 + 7 ^ 2).mul_left _).mul_right _)
    · have h37 : 37 ∈ P := S7 37 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have h19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 h37 (by norm_num)
      have h5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 h19 (by norm_num)
      rcases hcase with h2 | h4
      · exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (five_dvd_two_pow_add_one h2) 19 h19
          (by norm_num)
      · obtain ⟨q0, hq0P, hq03, hq08⟩ := hroot h4
        have h56 := S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5 h5 q0 hq0P (by norm_num) hq03
        omega
  rcases hcase with h2 | h4
  · -- m = 2 mod 4: 5 divides 2 ^ m + 1, so 5 is a closed simple prime and 3 is a simple prime
    have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one h2
    have h5P := S2 5 (by norm_num) (by norm_num) (hnz (by omega)) h5m
    have h3P := S1 3 (by norm_num) (by norm_num) (hnz (by omega)) 5 h5P (by norm_num)
    have C : c4 z [5] P m (z ^ e) (1 + z ^ e) := e9 hz hz7 hP he3 hm E (fun c hc => by
      rw [List.mem_singleton.mp hc]
      exact S4 5 (by norm_num) (by norm_num) (hnz (by omega)) h5m)
    have hX : ∀ x ∈ ([5, 3] : List ℕ), x ∈ P := fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption
    have hY : ∀ y ∈ ([z] : List ℕ), y ∉ P := fun y hy => by
      rw [List.mem_singleton.mp hy]
      exact hzP
    rcases hz731 with rfl | rfl
    · exact b1 C 1000 [5, 3] [7] 3 (by norm_num) f7 (b2 hP hX (by decide) hY)
    · exact b1 C 1000 [5, 3] [31] 3 (by norm_num) f5 (b2 hP hX (by decide) hY)
  · -- 4 ∣ m: 3 is a simple prime whose only source is the unknown prime q0 = 1 mod 8
    obtain ⟨q0, hq0P, hq03, hq08⟩ := hroot h4
    have h3P := S1 3 (by norm_num) (by norm_num) (hnz (by omega)) q0 hq0P hq03
    have hY8 : ∀ y ∈ P, 3 ∣ y + 1 → y % 8 = 1 := fun y hy hy3 => by
      rw [S3 3 (by norm_num) (by norm_num) (hnz (by omega)) y hy q0 hq0P hy3 hq03]
      exact hq08
    have C : c4 z [] P m (z ^ e) (1 + z ^ e) := e9 hz hz7 hP he3 hm E (fun c hc => by simp at hc)
    have hX : ∀ x ∈ ([3] : List ℕ), x ∈ P := fun x hx => by
      rw [List.mem_singleton.mp hx]
      exact h3P
    rcases hz731 with rfl | rfl
    · refine b1 C 1000 [3] [7, 5, 11, 23, 47, 83] 3 (by norm_num) f8
        (b2 hP hX (by decide) fun y hy hyP => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hzP hyP
      all_goals
        have h8 := hY8 _ hyP (by norm_num)
        omega
    · refine b1 C 1000 [3] [31, 5, 11, 23, 47] 3 (by norm_num) f6
        (b2 hP hX (by decide) fun y hy hyP => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact hzP hyP
      all_goals
        have h8 := hY8 _ hyP (by norm_num)
        omega

end S25E1052MersenneEven

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H2_R1.H4 := by
  exact S25E1052MersenneEven.step_proof
