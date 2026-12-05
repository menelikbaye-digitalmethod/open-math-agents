import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos23.erdos_23.variants.n5.R3.H2.R1.H2.R1.H2.R1 of step Erdos23.erdos_23.variants.n5.R3.H2.R1.H2.R1.H2
-- Credit: @theSoenke

/-!
Reduction `Erdos23.erdos_23.variants.n5.R3.H2.R1.H2.R1.H2.R1` of step
`Erdos23.erdos_23.variants.n5.R3.H2.R1.H2.R1.H2`.

Deleting the minimum-degree vertex `x` (`deg(x) ≤ 8`) from a 25-vertex triangle-free graph `G`
with `e(G) ≥ 100` and passing to a maximal triangle-free supergraph `H` on `Fin 24` forces
`100 - d ≤ e(H)` (eliminating the sparse regime completely). On `Fin 24` we prove:
- no deleted-`C_5` homomorphism, no Wagner (`W_8`) homomorphism, and no `And(4)` homomorphism
  (via a kernel-verified branch-and-bound certificate over all positive 11-compositions of 24),
- `Δ(H) ≤ 12`, `δ(H) ≤ 8`, and `α(H) ≤ 13` (via the 10-vertex dense-bipartite lemma),
- at least 3 distinct neighborhood classes inside every vertex's neighborhood,
- independent-set degree-sum cap `(∑ u ∈ I, deg u) + (26 - d / 2) ≤ e(H)` and quadratic edge cap
  `e(H)^2 + 144 * (26 - d / 2) ≤ 144 * e(H)`.

This splits the dense step into two 24-vertex maximal triangle-free subgoals:
- `H1`: minimum degree `δ(H) = 8` (where `Δ(H) ≤ 10`, `d(u) + d(v) ≤ 19` for all edges,
  `96 ≤ e(H) ≤ 112`, `8 * |I| + 22 ≤ e(H)`),
- `H2`: minimum degree `δ(H) ≤ 7` (with `100 - d ≤ e(H)`, `d(u) + d(v) ≤ 20`, and the `d`-dependent bounds).
-/

section And4Core
open Finset

private def Adj8 (i j : Fin 8) : Prop := j = i + 3 ∨ j = i + 4 ∨ j = i + 5
private instance (i j : Fin 8) : Decidable (Adj8 i j) := by unfold Adj8; infer_instance

private def Adj11 (i j : Fin 11) : Prop := j = i + 4 ∨ j = i + 5 ∨ j = i + 6 ∨ j = i + 7
private instance (i j : Fin 11) : Decidable (Adj11 i j) := by unfold Adj11; infer_instance

private def fold11 (i j : Fin 11) : Fin 8 := ![0, 0, 1, 2, 2, 3, 4, 5, 5, 6, 7] (j - i)

private lemma fold11_ok : ∀ i j k : Fin 11, j ≠ i → k ≠ i → Adj11 j k →
    Adj8 (fold11 i j) (fold11 i k) := by decide +kernel

private def cut11 (s i : Fin 11) : Bool := decide ((i.val + 11 - s.val) % 11 < 5)

private def cost11 (w : Fin 11 → ℕ) (s : Fin 11) : ℕ :=
  w s * w (s + 4) + w (s + 5) * w (s + 9) + w (s + 6) * w (s + 10) + w (s + 5) * w (s + 10)

private def cutPairs11 (s : Fin 11) : Finset (Fin 11 × Fin 11) :=
  {(s, s + 4), (s + 4, s), (s + 5, s + 9), (s + 9, s + 5),
   (s + 6, s + 10), (s + 10, s + 6), (s + 5, s + 10), (s + 10, s + 5)}

private lemma mem_cutPairs11 : ∀ s i j : Fin 11,
    (i, j) ∈ cutPairs11 s ↔ Adj11 i j ∧ cut11 s i = cut11 s j := by decide +kernel

private lemma expand11 (w : Fin 11 → ℕ) (s : Fin 11) :
    (∑ i : Fin 11, ∑ j : Fin 11,
      w i * w j * (if Adj11 i j ∧ cut11 s i = cut11 s j then 1 else 0)) =
      2 * cost11 w s := by
  rw [← Fintype.sum_prod_type']
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  have hfilt : univ.filter (fun p : Fin 11 × Fin 11 => Adj11 p.1 p.2 ∧ cut11 s p.1 = cut11 s p.2) =
      cutPairs11 s := by
    ext ⟨i, j⟩; simp [mem_cutPairs11]
  rw [hfilt]
  unfold cutPairs11 cost11
  fin_cases s <;>
    simp (disch := decide) only [sum_insert, sum_singleton] <;>
    ring

private structure Box11 where
  l0 : ℕ
  l1 : ℕ
  l2 : ℕ
  l3 : ℕ
  l4 : ℕ
  l5 : ℕ
  l6 : ℕ
  l7 : ℕ
  l8 : ℕ
  l9 : ℕ
  l10 : ℕ
  h0 : ℕ
  h1 : ℕ
  h2 : ℕ
  h3 : ℕ
  h4 : ℕ
  h5 : ℕ
  h6 : ℕ
  h7 : ℕ
  h8 : ℕ
  h9 : ℕ
  h10 : ℕ

private def Box11.lo (b : Box11) : Fin 11 → ℕ
  | 0 => b.l0 | 1 => b.l1 | 2 => b.l2 | 3 => b.l3 | 4 => b.l4 | 5 => b.l5
  | 6 => b.l6 | 7 => b.l7 | 8 => b.l8 | 9 => b.l9 | 10 => b.l10

private def Box11.hi (b : Box11) : Fin 11 → ℕ
  | 0 => b.h0 | 1 => b.h1 | 2 => b.h2 | 3 => b.h3 | 4 => b.h4 | 5 => b.h5
  | 6 => b.h6 | 7 => b.h7 | 8 => b.h8 | 9 => b.h9 | 10 => b.h10

private def Box11.sumLo (b : Box11) : ℕ :=
  b.l0 + b.l1 + b.l2 + b.l3 + b.l4 + b.l5 + b.l6 + b.l7 + b.l8 + b.l9 + b.l10

private def Box11.sumHi (b : Box11) : ℕ :=
  b.h0 + b.h1 + b.h2 + b.h3 + b.h4 + b.h5 + b.h6 + b.h7 + b.h8 + b.h9 + b.h10

private def Box11.tighten1 (b : Box11) : Box11 :=
  let sl := b.sumLo
  let sh := b.sumHi
  { l0 := max b.l0 (24 + b.h0 - sh), l1 := max b.l1 (24 + b.h1 - sh),
    l2 := max b.l2 (24 + b.h2 - sh), l3 := max b.l3 (24 + b.h3 - sh),
    l4 := max b.l4 (24 + b.h4 - sh), l5 := max b.l5 (24 + b.h5 - sh),
    l6 := max b.l6 (24 + b.h6 - sh), l7 := max b.l7 (24 + b.h7 - sh),
    l8 := max b.l8 (24 + b.h8 - sh), l9 := max b.l9 (24 + b.h9 - sh),
    l10 := max b.l10 (24 + b.h10 - sh),
    h0 := min b.h0 (24 + b.l0 - sl), h1 := min b.h1 (24 + b.l1 - sl),
    h2 := min b.h2 (24 + b.l2 - sl), h3 := min b.h3 (24 + b.l3 - sl),
    h4 := min b.h4 (24 + b.l4 - sl), h5 := min b.h5 (24 + b.l5 - sl),
    h6 := min b.h6 (24 + b.l6 - sl), h7 := min b.h7 (24 + b.l7 - sl),
    h8 := min b.h8 (24 + b.l8 - sl), h9 := min b.h9 (24 + b.l9 - sl),
    h10 := min b.h10 (24 + b.l10 - sl) }

private def Box11.empty (b : Box11) : Bool :=
  b.sumLo > 24 || b.sumHi < 24 ||
  b.l0 > b.h0 || b.l1 > b.h1 || b.l2 > b.h2 || b.l3 > b.h3 || b.l4 > b.h4 ||
  b.l5 > b.h5 || b.l6 > b.h6 || b.l7 > b.h7 || b.l8 > b.h8 || b.l9 > b.h9 || b.l10 > b.h10

-- Pure Nat cut UB: ZERO Fin 11 arithmetic inside the kernel recursion!
private def cutUB6 (a b c d e f A B C D E F R q : ℕ) : ℕ :=
  let hiC := A * B + C * E + D * F + C * F
  let loC := a * b + c * e + d * f + c * f
  let ml := max b (max a (max (e + f) (max f (max c (c + d)))))
  min hiC (loC + R * ml + q)

private def Box11.cutUB (b : Box11) (s : Fin 11) : ℕ :=
  let R := 24 - b.sumLo
  let q := (R / 2) * (R - R / 2)
  match s with
  | 0  => cutUB6 b.l0  b.l4  b.l5  b.l6  b.l9  b.l10 b.h0  b.h4  b.h5  b.h6  b.h9  b.h10 R q
  | 1  => cutUB6 b.l1  b.l5  b.l6  b.l7  b.l10 b.l0  b.h1  b.h5  b.h6  b.h7  b.h10 b.h0  R q
  | 2  => cutUB6 b.l2  b.l6  b.l7  b.l8  b.l0  b.l1  b.h2  b.h6  b.h7  b.h8  b.h0  b.h1  R q
  | 3  => cutUB6 b.l3  b.l7  b.l8  b.l9  b.l1  b.l2  b.h3  b.h7  b.h8  b.h9  b.h1  b.h2  R q
  | 4  => cutUB6 b.l4  b.l8  b.l9  b.l10 b.l2  b.l3  b.h4  b.h8  b.h9  b.h10 b.h2  b.h3  R q
  | 5  => cutUB6 b.l5  b.l9  b.l10 b.l0  b.l3  b.l4  b.h5  b.h9  b.h10 b.h0  b.h3  b.h4  R q
  | 6  => cutUB6 b.l6  b.l10 b.l0  b.l1  b.l4  b.l5  b.h6  b.h10 b.h0  b.h1  b.h4  b.h5  R q
  | 7  => cutUB6 b.l7  b.l0  b.l1  b.l2  b.l5  b.l6  b.h7  b.h0  b.h1  b.h2  b.h5  b.h6  R q
  | 8  => cutUB6 b.l8  b.l1  b.l2  b.l3  b.l6  b.l7  b.h8  b.h1  b.h2  b.h3  b.h6  b.h7  R q
  | 9  => cutUB6 b.l9  b.l2  b.l3  b.l4  b.l7  b.l8  b.h9  b.h2  b.h3  b.h4  b.h7  b.h8  R q
  | 10 => cutUB6 b.l10 b.l3  b.l4  b.l5  b.l8  b.l9  b.h10 b.h3  b.h4  b.h5  b.h8  b.h9  R q

private def Box11.leafOk (b : Box11) : Bool :=
  let R := 24 - b.sumLo
  let q := (R / 2) * (R - R / 2)
  let u0  := cutUB6 b.l0  b.l4  b.l5  b.l6  b.l9  b.l10 b.h0  b.h4  b.h5  b.h6  b.h9  b.h10 R q
  let u1  := cutUB6 b.l1  b.l5  b.l6  b.l7  b.l10 b.l0  b.h1  b.h5  b.h6  b.h7  b.h10 b.h0  R q
  let u2  := cutUB6 b.l2  b.l6  b.l7  b.l8  b.l0  b.l1  b.h2  b.h6  b.h7  b.h8  b.h0  b.h1  R q
  let u3  := cutUB6 b.l3  b.l7  b.l8  b.l9  b.l1  b.l2  b.h3  b.h7  b.h8  b.h9  b.h1  b.h2  R q
  let u4  := cutUB6 b.l4  b.l8  b.l9  b.l10 b.l2  b.l3  b.h4  b.h8  b.h9  b.h10 b.h2  b.h3  R q
  let u5  := cutUB6 b.l5  b.l9  b.l10 b.l0  b.l3  b.l4  b.h5  b.h9  b.h10 b.h0  b.h3  b.h4  R q
  let u6  := cutUB6 b.l6  b.l10 b.l0  b.l1  b.l4  b.l5  b.h6  b.h10 b.h0  b.h1  b.h4  b.h5  R q
  let u7  := cutUB6 b.l7  b.l0  b.l1  b.l2  b.l5  b.l6  b.h7  b.h0  b.h1  b.h2  b.h5  b.h6  R q
  let u8  := cutUB6 b.l8  b.l1  b.l2  b.l3  b.l6  b.l7  b.h8  b.h1  b.h2  b.h3  b.h6  b.h7  R q
  let u9  := cutUB6 b.l9  b.l2  b.l3  b.l4  b.l7  b.l8  b.h9  b.h2  b.h3  b.h4  b.h7  b.h8  R q
  let u10 := cutUB6 b.l10 b.l3  b.l4  b.l5  b.l8  b.l9  b.h10 b.h3  b.h4  b.h5  b.h8  b.h9  R q
  u0 ≤ 21 || u1 ≤ 21 || u2 ≤ 21 || u3 ≤ 21 || u4 ≤ 21 || u5 ≤ 21 ||
  u6 ≤ 21 || u7 ≤ 21 || u8 ≤ 21 || u9 ≤ 21 || u10 ≤ 21 ||
  u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 + u10 ≤ 241

private def Box11.splitCoord (b : Box11) : Fin 11 :=
  let step (bi : Fin 11) (bs bh : ℕ) (j : Fin 11) (lj hj : ℕ) : Fin 11 × ℕ × ℕ :=
    let sj := hj - lj
    if sj > bs || (sj == bs && hj > bh) then (j, sj, hj) else (bi, bs, bh)
  let r0 := (0, b.h0 - b.l0, b.h0)
  let r1 := step r0.1 r0.2.1 r0.2.2 1 b.l1 b.h1
  let r2 := step r1.1 r1.2.1 r1.2.2 2 b.l2 b.h2
  let r3 := step r2.1 r2.2.1 r2.2.2 3 b.l3 b.h3
  let r4 := step r3.1 r3.2.1 r3.2.2 4 b.l4 b.h4
  let r5 := step r4.1 r4.2.1 r4.2.2 5 b.l5 b.h5
  let r6 := step r5.1 r5.2.1 r5.2.2 6 b.l6 b.h6
  let r7 := step r6.1 r6.2.1 r6.2.2 7 b.l7 b.h7
  let r8 := step r7.1 r7.2.1 r7.2.2 8 b.l8 b.h8
  let r9 := step r8.1 r8.2.1 r8.2.2 9 b.l9 b.h9
  let r10 := step r9.1 r9.2.1 r9.2.2 10 b.l10 b.h10
  r10.1

private def Box11.setHi (b : Box11) (k : Fin 11) (v : ℕ) : Box11 :=
  match k with
  | 0 => { b with h0 := v } | 1 => { b with h1 := v } | 2 => { b with h2 := v }
  | 3 => { b with h3 := v } | 4 => { b with h4 := v } | 5 => { b with h5 := v }
  | 6 => { b with h6 := v } | 7 => { b with h7 := v } | 8 => { b with h8 := v }
  | 9 => { b with h9 := v } | 10 => { b with h10 := v }

private def Box11.setLo (b : Box11) (k : Fin 11) (v : ℕ) : Box11 :=
  match k with
  | 0 => { b with l0 := v } | 1 => { b with l1 := v } | 2 => { b with l2 := v }
  | 3 => { b with l3 := v } | 4 => { b with l4 := v } | 5 => { b with l5 := v }
  | 6 => { b with l6 := v } | 7 => { b with l7 := v } | 8 => { b with l8 := v }
  | 9 => { b with l9 := v } | 10 => { b with l10 := v }

private def checkBox11 : ℕ → Box11 → Bool
  | 0, _ => false
  | fuel + 1, b0 =>
    let b := b0.tighten1.tighten1
    if b.empty then true
    else if b.leafOk then true
    else
      let k := b.splitCoord
      let mid := (b.lo k + b.hi k) / 2
      checkBox11 fuel (b.setHi k mid) && checkBox11 fuel (b.setLo k (mid + 1))

private def initBox11 (m : ℕ) : Box11 :=
  let hi := min m (24 - m - 9)
  { l0 := m, l1 := 1, l2 := 1, l3 := 1, l4 := 1, l5 := 1,
    l6 := 1, l7 := 1, l8 := 1, l9 := 1, l10 := 1,
    h0 := m, h1 := hi, h2 := hi, h3 := hi, h4 := hi, h5 := hi,
    h6 := hi, h7 := hi, h8 := hi, h9 := hi, h10 := hi }

private lemma check11_m3 : checkBox11 32 (initBox11 3) = true := by decide +kernel
private lemma check11_m4 : checkBox11 32 (initBox11 4) = true := by decide +kernel
private lemma check11_m5 : checkBox11 32 (initBox11 5) = true := by decide +kernel
private lemma check11_m6 : checkBox11 32 (initBox11 6) = true := by decide +kernel
private lemma check11_m7 : checkBox11 32 (initBox11 7) = true := by decide +kernel
private lemma check11_m8 : checkBox11 32 (initBox11 8) = true := by decide +kernel
private lemma check11_m9 : checkBox11 32 (initBox11 9) = true := by decide +kernel
private lemma check11_m10 : checkBox11 32 (initBox11 10) = true := by decide +kernel
private lemma check11_m11 : checkBox11 32 (initBox11 11) = true := by decide +kernel
private lemma check11_m12 : checkBox11 32 (initBox11 12) = true := by decide +kernel
private lemma check11_m13 : checkBox11 32 (initBox11 13) = true := by decide +kernel
private lemma check11_m14 : checkBox11 32 (initBox11 14) = true := by decide +kernel

private lemma sum_fin11 (f : Fin 11 → ℕ) :
    (∑ i : Fin 11, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + f 10))))))))) = _
  omega

private def Box11.mem (b : Box11) (w : Fin 11 → ℕ) : Prop :=
  ∀ i : Fin 11, b.lo i ≤ w i ∧ w i ≤ b.hi i

private lemma Box11.sumLo_eq (b : Box11) : b.sumLo = ∑ i : Fin 11, b.lo i := by
  rw [sum_fin11]; rfl

private lemma Box11.sumHi_eq (b : Box11) : b.sumHi = ∑ i : Fin 11, b.hi i := by
  rw [sum_fin11]; rfl

private lemma Box11.tighten1_lo (b : Box11) (i : Fin 11) :
    b.tighten1.lo i = max (b.lo i) (24 + b.hi i - b.sumHi) := by
  fin_cases i <;> rfl

private lemma Box11.tighten1_hi (b : Box11) (i : Fin 11) :
    b.tighten1.hi i = min (b.hi i) (24 + b.lo i - b.sumLo) := by
  fin_cases i <;> rfl

private lemma Box11.tighten1_mem {b : Box11} {w : Fin 11 → ℕ}
    (hm : b.mem w) (hsum : ∑ i : Fin 11, w i = 24) : b.tighten1.mem w := by
  intro i
  rw [b.tighten1_lo, b.tighten1_hi]
  have hsl : b.sumLo = ∑ j : Fin 11, b.lo j := b.sumLo_eq
  have hsh : b.sumHi = ∑ j : Fin 11, b.hi j := b.sumHi_eq
  have h1 := add_sum_erase univ w (mem_univ i)
  have h2 := add_sum_erase univ b.lo (mem_univ i)
  have h3 := add_sum_erase univ b.hi (mem_univ i)
  have hlo_e : ∑ j ∈ univ.erase i, b.lo j ≤ ∑ j ∈ univ.erase i, w j :=
    sum_le_sum fun j _ => (hm j).1
  have hhi_e : ∑ j ∈ univ.erase i, w j ≤ ∑ j ∈ univ.erase i, b.hi j :=
    sum_le_sum fun j _ => (hm j).2
  have hmi := hm i
  omega

private lemma Box11.not_empty_of_mem {b : Box11} {w : Fin 11 → ℕ}
    (hm : b.mem w) (hsum : ∑ i : Fin 11, w i = 24) : b.empty = false := by
  have hsl : b.sumLo ≤ 24 := by
    rw [b.sumLo_eq, ← hsum]; exact sum_le_sum fun i _ => (hm i).1
  have hsh : 24 ≤ b.sumHi := by
    rw [b.sumHi_eq, ← hsum]; exact sum_le_sum fun i _ => (hm i).2
  have hle : ∀ i : Fin 11, b.lo i ≤ b.hi i := fun i => (hm i).1.trans (hm i).2
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
  have h4 := hle 4; have h5 := hle 5; have h6 := hle 6; have h7 := hle 7
  have h8 := hle 8; have h9 := hle 9; have h10 := hle 10
  simp only [Box11.lo, Box11.hi] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  unfold Box11.empty
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
  omega

private lemma mul_le_half_sq (a b r : ℕ) (h : a + b ≤ r) :
    a * b ≤ (r / 2) * (r - r / 2) := by
  have h1 : 4 * (a * b) ≤ (a + b) * (a + b) := by
    zify; nlinarith [sq_nonneg ((a : ℤ) - b)]
  have h2 : (a + b) * (a + b) ≤ r * r := Nat.mul_le_mul h h
  have h3 : r * r ≤ 4 * ((r / 2) * (r - r / 2)) + 1 := by
    set q := r / 2
    have hr : r = 2 * q + r % 2 := (Nat.div_add_mod r 2).symm
    have hsub : r - q = q + r % 2 := by omega
    have hm : r % 2 = 0 ∨ r % 2 = 1 := by omega
    rcases hm with h0 | h1
    · rw [hsub, h0, hr, h0]; ring_nf; omega
    · rw [hsub, h1, hr, h1]; ring_nf; omega
  omega

private lemma six_sum_le_fin11 (d : Fin 11 → ℕ) (s : Fin 11) :
    d s + d (s + 4) + d (s + 5) + d (s + 6) + d (s + 9) + d (s + 10) ≤ ∑ i : Fin 11, d i := by
  rw [sum_fin11]
  fin_cases s <;> simp only [Fin.reduceFinMk, Fin.reduceAdd, Fin.isValue] <;> omega

private lemma Box11.cutUB_eq (b : Box11) (s : Fin 11) :
    b.cutUB s =
      let R := 24 - b.sumLo
      let ml := max (b.lo (s + 4)) (max (b.lo s) (max (b.lo (s + 9) + b.lo (s + 10))
                  (max (b.lo (s + 10)) (max (b.lo (s + 5)) (b.lo (s + 5) + b.lo (s + 6))))))
      min (cost11 b.hi s) (cost11 b.lo s + R * ml + (R / 2) * (R - R / 2)) := by
  fin_cases s <;> rfl

private lemma Box11.cost11_le_cutUB {b : Box11} {w : Fin 11 → ℕ}
    (hm : b.mem w) (hsum : ∑ i : Fin 11, w i = 24) (s : Fin 11) :
    cost11 w s ≤ b.cutUB s := by
  rw [b.cutUB_eq s]
  dsimp only
  refine le_min ?_ ?_
  · unfold cost11
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul (hm _).2 (hm _).2) (Nat.mul_le_mul (hm _).2 (hm _).2))
      (Nat.mul_le_mul (hm _).2 (hm _).2)) (Nat.mul_le_mul (hm _).2 (hm _).2)
  · let d : Fin 11 → ℕ := fun i => w i - b.lo i
    have hw : ∀ i, w i = b.lo i + d i := fun i => by have := (hm i).1; dsimp [d]; omega
    have hd_sum : ∑ i : Fin 11, d i = 24 - b.sumLo := by
      have h1 : ∑ i : Fin 11, (b.lo i + d i) = 24 := by simpa only [← hw] using hsum
      rw [sum_add_distrib, ← b.sumLo_eq] at h1; omega
    have h6 := six_sum_le_fin11 d s
    rw [hd_sum] at h6
    set R := 24 - b.sumLo
    set ml := max (b.lo (s + 4)) (max (b.lo s) (max (b.lo (s + 9) + b.lo (s + 10))
                (max (b.lo (s + 10)) (max (b.lo (s + 5)) (b.lo (s + 5) + b.lo (s + 6))))))
    have hc1 : b.lo (s + 4) ≤ ml := le_max_left _ _
    have hc2 : b.lo s ≤ ml := le_trans (le_max_left _ _) (le_max_right _ _)
    have hc3 : b.lo (s + 9) + b.lo (s + 10) ≤ ml :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hc4 : b.lo (s + 10) ≤ ml :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hc5 : b.lo (s + 5) ≤ ml :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hc6 : b.lo (s + 5) + b.lo (s + 6) ≤ ml :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hq := mul_le_half_sq (d s + d (s + 5) + d (s + 6)) (d (s + 4) + d (s + 9) + d (s + 10)) R
      (by omega)
    unfold cost11
    rw [hw s, hw (s + 4), hw (s + 5), hw (s + 9), hw (s + 6), hw (s + 10)]
    have hlin : d s * b.lo (s + 4) + d (s + 4) * b.lo s +
        d (s + 5) * (b.lo (s + 9) + b.lo (s + 10)) + d (s + 6) * b.lo (s + 10) +
        d (s + 9) * b.lo (s + 5) + d (s + 10) * (b.lo (s + 5) + b.lo (s + 6)) ≤ R * ml := by
      calc _ ≤ d s * ml + d (s + 4) * ml + d (s + 5) * ml + d (s + 6) * ml +
               d (s + 9) * ml + d (s + 10) * ml := by nlinarith
        _ = (d s + d (s + 4) + d (s + 5) + d (s + 6) + d (s + 9) + d (s + 10)) * ml := by ring
        _ ≤ R * ml := Nat.mul_le_mul_right ml h6
    nlinarith

private lemma Box11.leafOk_sound {b : Box11} {w : Fin 11 → ℕ}
    (hm : b.mem w) (hsum : ∑ i : Fin 11, w i = 24) (hl : b.leafOk = true) :
    ∃ s : Fin 11, cost11 w s ≤ 21 := by
  have hub (s : Fin 11) : cost11 w s ≤ b.cutUB s := b.cost11_le_cutUB hm hsum s
  unfold Box11.leafOk at hl
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hl
  by_contra! h
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  have h8 := h 8; have h9 := h 9; have h10 := h 10
  have u0 := hub 0; have u1 := hub 1; have u2 := hub 2; have u3 := hub 3
  have u4 := hub 4; have u5 := hub 5; have u6 := hub 6; have u7 := hub 7
  have u8 := hub 8; have u9 := hub 9; have u10 := hub 10
  simp only [Box11.cutUB] at u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  omega

private lemma Box11.setHi_lo (b : Box11) (k i : Fin 11) (v : ℕ) :
    (b.setHi k v).lo i = b.lo i := by
  fin_cases k <;> fin_cases i <;> rfl

private lemma Box11.setHi_hi (b : Box11) (k i : Fin 11) (v : ℕ) :
    (b.setHi k v).hi i = if i = k then v else b.hi i := by
  fin_cases k <;> fin_cases i <;> rfl

private lemma Box11.setLo_lo (b : Box11) (k i : Fin 11) (v : ℕ) :
    (b.setLo k v).lo i = if i = k then v else b.lo i := by
  fin_cases k <;> fin_cases i <;> rfl

private lemma Box11.setLo_hi (b : Box11) (k i : Fin 11) (v : ℕ) :
    (b.setLo k v).hi i = b.hi i := by
  fin_cases k <;> fin_cases i <;> rfl

private lemma Box11.setHi_mem {b : Box11} {w : Fin 11 → ℕ} {k : Fin 11} {v : ℕ}
    (hm : b.mem w) (hkv : w k ≤ v) : (b.setHi k v).mem w := by
  intro i
  rw [b.setHi_lo, b.setHi_hi]
  split_ifs with h
  · subst h; exact ⟨(hm _).1, hkv⟩
  · exact hm i

private lemma Box11.setLo_mem {b : Box11} {w : Fin 11 → ℕ} {k : Fin 11} {v : ℕ}
    (hm : b.mem w) (hkv : v ≤ w k) : (b.setLo k v).mem w := by
  intro i
  rw [b.setLo_lo, b.setLo_hi]
  split_ifs with h
  · subst h; exact ⟨hkv, (hm _).2⟩
  · exact hm i

private lemma checkBox11_sound : ∀ fuel (b : Box11) (w : Fin 11 → ℕ),
    b.mem w → (∑ i : Fin 11, w i = 24) → checkBox11 fuel b = true →
    ∃ s : Fin 11, cost11 w s ≤ 21
  | 0, _, _, _, _, h => by simp [checkBox11] at h
  | fuel + 1, b0, w, hm0, hsum, h => by
    have hm : b0.tighten1.tighten1.mem w := Box11.tighten1_mem (b0.tighten1_mem hm0 hsum) hsum
    have hne : b0.tighten1.tighten1.empty = false := b0.tighten1.tighten1.not_empty_of_mem hm hsum
    unfold checkBox11 at h
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hl : b0.tighten1.tighten1.leafOk = true
    · exact b0.tighten1.tighten1.leafOk_sound hm hsum hl
    · have hl' : b0.tighten1.tighten1.leafOk = false := by cases h' : b0.tighten1.tighten1.leafOk <;> simp_all
      simp only [hl', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      let b := b0.tighten1.tighten1
      let k := b.splitCoord
      let mid := (b.lo k + b.hi k) / 2
      by_cases hle : w k ≤ mid
      · exact checkBox11_sound fuel (b.setHi k mid) w (b.setHi_mem hm hle) hsum h.1
      · exact checkBox11_sound fuel (b.setLo k (mid + 1)) w (b.setLo_mem hm (by omega)) hsum h.2

private lemma small_cost11 (w : Fin 11 → ℕ) (hsum : ∑ i : Fin 11, w i = 24) (hpos : ∀ i, 1 ≤ w i) :
    ∃ s : Fin 11, cost11 w s ≤ 21 := by
  obtain ⟨k, _, hk⟩ := exists_max_image (univ : Finset (Fin 11)) w univ_nonempty
  let w' : Fin 11 → ℕ := fun i => w (k + i)
  have hsum' : ∑ i : Fin 11, w' i = 24 := by
    have heq := Equiv.sum_comp (Equiv.addLeft k) w
    simpa [w'] using heq.trans hsum
  have hpos' : ∀ i : Fin 11, 1 ≤ w' i := fun i => hpos (k + i)
  have hmax' : ∀ i : Fin 11, w' i ≤ w' 0 := fun i => by
    simpa [w'] using hk (k + i) (mem_univ _)
  have hm_ge3 : 3 ≤ w' 0 := by
    by_contra! hle2
    have : ∑ i : Fin 11, w' i ≤ ∑ _i : Fin 11, (2 : ℕ) :=
      sum_le_sum fun i _ => by have := hmax' i; omega
    simp at this; omega
  have hm_le14 : w' 0 ≤ 14 := by
    have h1 := add_sum_erase univ w' (mem_univ (0 : Fin 11))
    have h2 : ∑ i ∈ univ.erase (0 : Fin 11), (1 : ℕ) ≤ ∑ i ∈ univ.erase (0 : Fin 11), w' i :=
      sum_le_sum fun i _ => hpos' i
    simp at h2; omega
  have hmem : (initBox11 (w' 0)).mem w' := by
    intro i
    have hhi_sum : i ≠ 0 → w' i ≤ 24 - w' 0 - 9 := by
      intro hi
      have h1 := add_sum_erase univ w' (mem_univ (0 : Fin 11))
      have h2 := add_sum_erase (univ.erase (0 : Fin 11)) w' (mem_erase.2 ⟨hi, mem_univ i⟩)
      have h3 : ∑ j ∈ (univ.erase (0 : Fin 11)).erase i, (1 : ℕ) ≤
          ∑ j ∈ (univ.erase (0 : Fin 11)).erase i, w' j :=
        sum_le_sum fun j _ => hpos' j
      have hc : ((univ.erase (0 : Fin 11)).erase i).card = 9 := by
        rw [card_erase_of_mem (mem_erase.2 ⟨hi, mem_univ i⟩), card_erase_of_mem (mem_univ _),
          card_univ, Fintype.card_fin]
      rw [sum_const, hc, smul_eq_mul, mul_one] at h3
      omega
    fin_cases i
    · simp [initBox11, Box11.lo, Box11.hi]
    all_goals
      simp only [initBox11, Box11.lo, Box11.hi]
      exact ⟨hpos' _, le_min (hmax' _) (hhi_sum (by decide))⟩
  have hchk : checkBox11 32 (initBox11 (w' 0)) = true := by
    have : w' 0 = 3 ∨ w' 0 = 4 ∨ w' 0 = 5 ∨ w' 0 = 6 ∨ w' 0 = 7 ∨ w' 0 = 8 ∨
           w' 0 = 9 ∨ w' 0 = 10 ∨ w' 0 = 11 ∨ w' 0 = 12 ∨ w' 0 = 13 ∨ w' 0 = 14 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
    · exact check11_m3
    · exact check11_m4
    · exact check11_m5
    · exact check11_m6
    · exact check11_m7
    · exact check11_m8
    · exact check11_m9
    · exact check11_m10
    · exact check11_m11
    · exact check11_m12
    · exact check11_m13
    · exact check11_m14
  obtain ⟨s, hs⟩ := checkBox11_sound 32 (initBox11 (w' 0)) w' hmem hsum' hchk
  refine ⟨k + s, ?_⟩
  have heq : cost11 w (k + s) = cost11 w' s := by
    simp only [cost11, w', add_assoc]
  rw [heq]; exact hs

end And4Core

section Dense24Core
open Finset SimpleGraph
open scoped Classical

namespace R3H2Dense24

/- ## Basic definitions and maximal triangle-free extension on `Fin 24` -/

private noncomputable def bad24 (H : SimpleGraph (Fin 24)) (c : Fin 24 → Bool) : ℕ :=
  ∑ u, ∑ v, if H.Adj u v ∧ c u = c v then 1 else 0

private def Adj8 (i j : Fin 8) : Prop := j = i + 3 ∨ j = i + 4 ∨ j = i + 5
private instance (i j : Fin 8) : Decidable (Adj8 i j) := by unfold Adj8; infer_instance

lemma tf24 {H : SimpleGraph (Fin 24)} (h : H.CliqueFree 3) {a b c : Fin 24}
    (hab : H.Adj a b) (hac : H.Adj a c) (hbc : H.Adj b c) : False :=
  h {a, b, c} (is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)

lemma degree_mono24 {H₁ H₂ : SimpleGraph (Fin 24)} (hle : H₁ ≤ H₂) (v : Fin 24) :
    H₁.degree v ≤ H₂.degree v := by
  rw [← H₁.card_neighborFinset_eq_degree, ← H₂.card_neighborFinset_eq_degree]
  apply card_le_card
  intro u hu
  rw [mem_neighborFinset] at hu ⊢
  exact hle hu

lemma bad24_mono {H₁ H₂ : SimpleGraph (Fin 24)} (hle : H₁ ≤ H₂) (c : Fin 24 → Bool) :
    bad24 H₁ c ≤ bad24 H₂ c := by
  apply sum_le_sum; intro u _
  apply sum_le_sum; intro v _
  by_cases h : H₁.Adj u v ∧ c u = c v
  · simp [h, hle h.1]
  · simp [h]

lemma exists_maximal_tf24 (H₀ : SimpleGraph (Fin 24)) (hH₀ : H₀.CliqueFree 3) :
    ∃ H : SimpleGraph (Fin 24), H₀ ≤ H ∧ H.CliqueFree 3 ∧
      ∀ K : SimpleGraph (Fin 24), H ≤ K → K.CliqueFree 3 → K = H := by
  have hcap : ∀ K : SimpleGraph (Fin 24), K.edgeFinset.card ≤ 24 * 24 := by
    intro K
    have h1 := OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum K
    have h2 : (∑ i : Fin 24, ∑ j : Fin 24, if K.Adj i j then (1 : ℕ) else 0) ≤ 24 * 24 := by
      calc _ ≤ ∑ _i : Fin 24, ∑ _j : Fin 24, (1 : ℕ) :=
            sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split_ifs <;> omega
        _ = 24 * 24 := by simp
    omega
  suffices ∀ m (H₀ : SimpleGraph (Fin 24)), H₀.CliqueFree 3 →
      24 * 24 - H₀.edgeFinset.card ≤ m →
      ∃ H : SimpleGraph (Fin 24), H₀ ≤ H ∧ H.CliqueFree 3 ∧
        ∀ K : SimpleGraph (Fin 24), H ≤ K → K.CliqueFree 3 → K = H from
    this (24 * 24) H₀ hH₀ (Nat.sub_le _ _)
  intro m
  induction m with
  | zero =>
    intro H₀ hcf hle
    refine ⟨H₀, le_rfl, hcf, fun K hHK _ => ?_⟩
    have hsub : H₀.edgeFinset ⊆ K.edgeFinset := fun e he =>
      mem_edgeFinset.2 (edgeSet_mono hHK (mem_edgeFinset.1 he))
    have hcK := hcap K
    have heq : H₀.edgeFinset = K.edgeFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    ext u v
    exact ⟨fun h => H₀.mem_edgeFinset.1 (heq ▸ K.mem_edgeFinset.2 (K.mem_edgeSet.2 h)),
      fun h => hHK h⟩
  | succ m ih =>
    intro H₀ hcf hle
    by_cases hmax : ∀ K : SimpleGraph (Fin 24), H₀ ≤ K → K.CliqueFree 3 → K = H₀
    · exact ⟨H₀, le_rfl, hcf, hmax⟩
    · push_neg at hmax
      obtain ⟨K, hHK, hKcf, hne⟩ := hmax
      have hsub : H₀.edgeFinset ⊆ K.edgeFinset := fun e he =>
        mem_edgeFinset.2 (edgeSet_mono hHK (mem_edgeFinset.1 he))
      have hssub : H₀.edgeFinset ⊂ K.edgeFinset := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq => hne ?_⟩
        ext u v
        exact ⟨fun h => H₀.mem_edgeFinset.1 (heq ▸ K.mem_edgeFinset.2 (K.mem_edgeSet.2 h)),
          fun h => hHK h⟩
      have hlt : H₀.edgeFinset.card < K.edgeFinset.card := card_lt_card hssub
      have hcK := hcap K
      obtain ⟨H, hKH, hHcf, hHmax⟩ := ih K hKcf (by omega)
      exact ⟨H, hHK.trans hKH, hHcf, hHmax⟩

lemma common_nbr_of_max24 {H : SimpleGraph (Fin 24)}
    (hmax : H.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), H ≤ K → K.CliqueFree 3 → K = H)
    {u v : Fin 24} (huv : u ≠ v) (hn : ¬ H.Adj u v) :
    ∃ w : Fin 24, H.Adj u w ∧ H.Adj v w := by
  by_contra hno
  push_neg at hno
  let K : SimpleGraph (Fin 24) :=
    { Adj := fun a b => H.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
      symm := ⟨fun a b h => by rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [H.adj_comm, *]⟩
      loopless := ⟨fun a h => by
        rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact H.loopless.irrefl a h
        · exact huv h
        · exact huv h.symm⟩ }
  have hle : H ≤ K := fun a b h => Or.inl h
  have hKcf : K.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.1 hs
    have hpair : ∀ x y z, K.Adj x y → K.Adj x z → K.Adj y z →
        ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) → False := by
      intro x y z _ hxz hyz hxy
      have hxzH : H.Adj x z := by
        rcases hxz with h | ⟨hx, hz⟩ | ⟨hx, hz⟩
        · exact h
        · rcases hxy with ⟨_, hy⟩ | ⟨hx', _⟩
          · subst hy; subst hz; exact (K.loopless.irrefl _ hyz).elim
          · exact (huv (hx.symm.trans hx')).elim
        · rcases hxy with ⟨hx', _⟩ | ⟨_, hy⟩
          · exact (huv (hx'.symm.trans hx)).elim
          · subst hy; subst hz; exact (K.loopless.irrefl _ hyz).elim
      have hyzH : H.Adj y z := by
        rcases hyz with h | ⟨hy, hz⟩ | ⟨hy, hz⟩
        · exact h
        · rcases hxy with ⟨hx, hy'⟩ | ⟨hx, hy'⟩
          · exact (huv (hy.symm.trans hy')).elim
          · subst hx; subst hz; exact (K.loopless.irrefl _ hxz).elim
        · rcases hxy with ⟨hx, hy'⟩ | ⟨hx, hy'⟩
          · subst hx; subst hz; exact (K.loopless.irrefl _ hxz).elim
          · exact (huv (hy'.symm.trans hy)).elim
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hno z hxzH hyzH
      · exact hno z hyzH hxzH
    by_cases habH : H.Adj a b
    · by_cases hacH : H.Adj a c
      · by_cases hbcH : H.Adj b c
        · exact tf24 hmax.1 habH hacH hbcH
        · exact hpair b c a hbc hab.symm hac.symm (hbc.resolve_left hbcH)
      · exact hpair a c b hac hab hbc.symm (hac.resolve_left hacH)
    · exact hpair a b c hab hac hbc (hab.resolve_left habH)
  have heq := hmax.2 K hle hKcf
  have : H.Adj u v := by rw [← heq]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  exact hn this
/- ## Step 1: Deleted-$C_5$ bound on `Fin 24` ($\le 42$) -/

section FiveCycle24

private abbrev Row := Fin 5 → ℕ

private def allThrough (p : ℕ → Bool) : ℕ → Bool
  | 0 => p 0
  | n + 1 => p (n + 1) && allThrough p n

lemma allThrough_get {p : ℕ → Bool} {n x : ℕ} (h : allThrough p n = true) (hx : x ≤ n) :
    p x = true := by
  induction n with
  | zero => simpa [allThrough, Nat.eq_zero_of_le_zero hx] using h
  | succ n ih =>
    obtain ⟨top, rest⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.eq_or_lt_of_le hx with eq | lt
    · simpa [eq] using top
    · exact ih rest (by omega)

private def edge24 (a lo hi : Row) (i j k m n : Fin 5) : Bool :=
  decide (a i * a j + min (hi i + hi j + hi m) (hi k + hi n) ≤ 21 + lo i * lo j)

private def box24 (a lo hi : Row) : Bool :=
  edge24 a lo hi 0 1 2 3 4 || edge24 a lo hi 1 2 3 4 0 ||
  edge24 a lo hi 2 3 4 0 1 || edge24 a lo hi 3 4 0 1 2 || edge24 a lo hi 4 0 1 2 3

private def Good24 (a t : Row) : Prop :=
  ∃ i : Fin 5, a i * a (i + 1) + min (t i + t (i + 1) + t (i + 3)) (t (i + 2) + t (i + 4)) ≤
    21 + t i * t (i + 1)

lemma edge24_sound {a lo hi t : Row} {i j k m n : Fin 5}
    (h : edge24 a lo hi i j k m n = true) (lower : lo ≤ t) (upper : t ≤ hi) :
    a i * a j + min (t i + t j + t m) (t k + t n) ≤ 21 + t i * t j := by
  have he := of_decide_eq_true h
  exact (Nat.add_le_add_left (min_le_min
    (Nat.add_le_add (Nat.add_le_add (upper i) (upper j)) (upper m))
    (Nat.add_le_add (upper k) (upper n))) _).trans
    (he.trans (Nat.add_le_add_left (Nat.mul_le_mul (lower i) (lower j)) _))

lemma box24_sound {a lo hi t : Row} (h : box24 a lo hi = true) (lower : lo ≤ t)
    (upper : t ≤ hi) : Good24 a t := by
  simp only [box24, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · exact ⟨0, edge24_sound h lower upper⟩
  · exact ⟨1, edge24_sound h lower upper⟩
  · exact ⟨2, edge24_sound h lower upper⟩
  · exact ⟨3, edge24_sound h lower upper⟩
  · exact ⟨4, edge24_sound h lower upper⟩

private def checkBox24 (a lo hi : Row) : List (Fin 5) → Bool
  | [] => box24 a lo hi
  | i :: rest => box24 a lo hi || allThrough (fun x =>
      checkBox24 a (Function.update lo i x) (Function.update hi i x) rest) (hi i)

lemma checkBox24_sound {a t : Row} (indices : List (Fin 5)) {lo hi : Row}
    (h : checkBox24 a lo hi indices = true) (lower : lo ≤ t) (upper : t ≤ hi) :
    Good24 a t := by
  induction indices generalizing lo hi with
  | nil => exact box24_sound h lower upper
  | cons i rest ih =>
    rcases Bool.or_eq_true_iff.mp h with hit | split
    · exact box24_sound hit lower upper
    · apply ih (allThrough_get split (upper i))
      · intro j
        by_cases e : j = i
        · simp [e]
        · simpa [Function.update_of_ne e] using lower j
      · intro j
        by_cases e : j = i
        · simp [e]
        · simpa [Function.update_of_ne e] using upper j

private def slice23 (p : Row → Bool) (m : ℕ) : Bool :=
  let r := 23 - 5 * m
  allThrough (fun b => allThrough (fun c => allThrough (fun d =>
    p ![m, m + b, m + c, m + d, m + (r - b - c - d)]) (r - b - c)) (r - b)) r

lemma slice23_sound {p : Row → Bool} (a : Row) (total : ∑ i, a i = 23)
    (least : ∀ i, a 0 ≤ a i) (h : slice23 p (a 0) = true) : p a = true := by
  rw [Fin.sum_univ_five] at total
  have h1 := least 1
  have h2 := least 2
  have h3 := least 3
  have h4 := least 4
  let m := a 0
  let r := 23 - 5 * m
  have hb := allThrough_get h (show a 1 - m ≤ r by dsimp [r, m]; omega)
  have hc := allThrough_get hb (show a 2 - m ≤ r - (a 1 - m) by dsimp [r, m]; omega)
  have hd := allThrough_get hc (show a 3 - m ≤ r - (a 1 - m) - (a 2 - m) by dsimp [r, m]; omega)
  change p ![m, m + (a 1 - m), m + (a 2 - m), m + (a 3 - m),
    m + (r - (a 1 - m) - (a 2 - m) - (a 3 - m))] = true at hd
  have last : m + (r - (a 1 - m) - (a 2 - m) - (a 3 - m)) = a 4 := by dsimp [r, m]; omega
  rw [last, show m + (a 1 - m) = a 1 by dsimp [m]; omega,
    show m + (a 2 - m) = a 2 by dsimp [m]; omega,
    show m + (a 3 - m) = a 3 by dsimp [m]; omega] at hd
  convert hd using 2
  funext i
  fin_cases i <;> rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert23 (m : ℕ) (positive : 1 ≤ m) (small : m ≤ 4) :
    slice23 (fun a => checkBox24 a (fun _ => 0) a [0, 1, 2, 3, 4]) m = true := by
  interval_cases m <;> decide +kernel

lemma least_good24 (a t : Row) (total : ∑ i, a i = 23) (upper : t ≤ a)
    (least : ∀ i, a 0 ≤ a i) : Good24 a t := by
  have sum := total
  rw [Fin.sum_univ_five] at sum
  by_cases zero : a 0 = 0
  · refine ⟨0, ?_⟩
    change a 0 * a 1 + min (t 0 + t 1 + t 3) (t 2 + t 4) ≤ 21 + t 0 * t 1
    rw [zero, zero_mul, zero_add]
    have u0 : t 0 ≤ a 0 := upper 0; have u1 : t 1 ≤ a 1 := upper 1
    have u2 : t 2 ≤ a 2 := upper 2; have u3 : t 3 ≤ a 3 := upper 3; have u4 : t 4 ≤ a 4 := upper 4
    have : min (t 0 + t 1 + t 3) (t 2 + t 4) ≤ 11 := by omega
    omega
  · have small : a 0 ≤ 4 := by
      have := least 1; have := least 2; have := least 3; have := least 4; omega
    exact checkBox24_sound _ (slice23_sound a total least (cert23 _ (by omega) small))
      (fun _ => Nat.zero_le _) upper

lemma five_cycle_cert24 (a t : Row) (total : ∑ i, a i = 23) (upper : t ≤ a) :
    Good24 a t := by
  obtain ⟨r, _, least⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  let b (i : Fin 5) := a (r + i)
  let u (i : Fin 5) := t (r + i)
  have rotated : ∑ i, b i = 23 :=
    (Fintype.sum_equiv (Equiv.addLeft r) b a (fun _ => rfl)).trans total
  have lb (i : Fin 5) : b 0 ≤ b i := by
    simpa [b] using least (r + i) (Finset.mem_univ _)
  obtain ⟨i, hi⟩ := least_good24 b u rotated (fun j => upper (r + j)) lb
  exact ⟨r + i, by simpa [b, u, add_assoc] using hi⟩

theorem five_cycle_del24 (H : SimpleGraph (Fin 24)) (tri : H.CliqueFree 3)
    (y : Fin 24) (g : Fin 24 → Fin 5)
    (hom : ∀ u v, u ≠ y → v ≠ y → H.Adj u v → g u + 1 = g v ∨ g v + 1 = g u) :
    ∃ f : Fin 24 → Bool, bad24 H f ≤ 42 := by
  let W := (univ : Finset (Fin 24)).erase y
  let tag (i : Fin 5) (u : Fin 24) : ℕ := if g u = i then 1 else 0
  let nbr (i : Fin 5) (u : Fin 24) : ℕ := if H.Adj y u then tag i u else 0
  let a (i : Fin 5) := ∑ u ∈ W, tag i u
  let t (i : Fin 5) := ∑ u ∈ W, nbr i u
  have total : ∑ i, a i = 23 := by
    dsimp [a]
    rw [sum_comm]
    simp [tag, W]
  have sub (i u) : nbr i u ≤ tag i u := by by_cases h : H.Adj y u <;> simp [nbr, h]
  obtain ⟨i, small⟩ := five_cycle_cert24 a t total (fun i => sum_le_sum fun u _ => sub i u)
  let paint (i j : Fin 5) : Bool := decide (j = i ∨ j = i + 1 ∨ j = i + 3)
  have onlyPair : ∀ i j k : Fin 5, (j + 1 = k ∨ k + 1 = j) → paint i j = paint i k →
      (j = i ∧ k = i + 1) ∨ (j = i + 1 ∧ k = i) := by decide
  let col (u : Fin 24) := paint i (g u)
  let cost (u v : Fin 24) : ℕ := if H.Adj u v ∧ col u = col v then 1 else 0
  have bound (u) (hu : u ∈ W) (v) (hv : v ∈ W) :
      cost u v + (nbr i u * nbr (i + 1) v + nbr (i + 1) u * nbr i v) ≤
      tag i u * tag (i + 1) v + tag (i + 1) u * tag i v := by
    by_cases good : H.Adj u v ∧ col u = col v
    · have no : ¬ (H.Adj y u ∧ H.Adj y v) :=
        fun h => tri _ (is3Clique_triple_iff.mpr ⟨h.1, h.2, good.1⟩)
      have vanish (j k : Fin 5) : nbr j u * nbr k v = 0 := by
        by_cases e : H.Adj y u
        · simp [nbr, e, show ¬ H.Adj y v from fun ev => no ⟨e, ev⟩]
        · simp [nbr, e]
      rw [vanish, vanish]
      rcases onlyPair i _ _ (hom _ _ (mem_erase.mp hu).1 (mem_erase.mp hv).1 good.1) good.2
        with hh | hh <;> simp [cost, good, tag, hh.1, hh.2]
    · simp only [cost, if_neg good, zero_add]
      exact Nat.add_le_add (Nat.mul_le_mul (sub ..) (sub ..)) (Nat.mul_le_mul (sub ..) (sub ..))
  have box (p q : Fin 24 → ℕ) :
      (∑ u ∈ W, ∑ v ∈ W, p u * q v) = (∑ u ∈ W, p u) * (∑ v ∈ W, q v) := by
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
  have core := sum_le_sum (s := W) (fun u hu => sum_le_sum (s := W) (fun v hv => bound u hu v hv))
  simp only [sum_add_distrib, box] at core
  change _ + (t i * t (i + 1) + t (i + 1) * t i) ≤ a i * a (i + 1) + a (i + 1) * a i at core
  rw [Nat.mul_comm (t (i + 1)), Nat.mul_comm (a (i + 1))] at core
  let count (b : Bool) := ∑ u ∈ W, if H.Adj y u ∧ b = col u then (1 : ℕ) else 0
  have rows : ∀ i j : Fin 5,
      (if true = paint i j then 1 else 0) =
        (if j = i then 1 else 0) + (if j = i + 1 then 1 else 0) + (if j = i + 3 then 1 else (0 : ℕ)) ∧
      (if false = paint i j then 1 else 0) =
        (if j = i + 2 then 1 else 0) + (if j = i + 4 then 1 else (0 : ℕ)) := by decide
  have ct : count true = t i + t (i + 1) + t (i + 3) := by
    simp only [count, t, ← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases h : H.Adj y u
    · simpa [col, tag, nbr, h] using (rows i (g u)).1
    · simp [h, nbr]
  have cf : count false = t (i + 2) + t (i + 4) := by
    simp only [count, t, ← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases h : H.Adj y u
    · simpa [col, tag, nbr, h] using (rows i (g u)).2
    · simp [h, nbr]
  obtain ⟨b, hb⟩ : ∃ b, count b = min (t i + t (i + 1) + t (i + 3)) (t (i + 2) + t (i + 4)) := by
    rw [← ct, ← cf]
    rcases le_total (count true) (count false) with h | h
    · exact ⟨true, (min_eq_left h).symm⟩
    · exact ⟨false, (min_eq_right h).symm⟩
  let f (u : Fin 24) := if u = y then b else col u
  let w (u v : Fin 24) : ℕ := if H.Adj u v ∧ f u = f v then 1 else 0
  have sy (u v) : w u v = w v u := by simp [w, H.adj_comm u v, eq_comm]
  have parts := OMA.R_Erdos23_erdos_23_variants_n5_R3.erase_total univ (mem_univ y) w sy (by simp [w])
  have row : (∑ u ∈ W, w y u) = count b := by
    apply sum_congr rfl
    intro u hu
    simp [w, f, (mem_erase.mp hu).1]
  have keep : (∑ u ∈ W, ∑ v ∈ W, w u v) = ∑ u ∈ W, ∑ v ∈ W, cost u v := by
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    simp [w, cost, f, (mem_erase.mp hu).1, (mem_erase.mp hv).1]
  change (∑ u, ∑ v, w u v) = (∑ u ∈ W, ∑ v ∈ W, w u v) + 2 * (∑ u ∈ W, w y u) at parts
  rw [keep, row, hb] at parts
  exact ⟨f, by change (∑ u, ∑ v, w u v) ≤ 42; omega⟩

end FiveCycle24

/- ## Step 2: Wagner ($W_8$) bound on `Fin 24` ($\le 40$) -/

section Wagner24

private def rotateCut8 (s : Fin 4) (i : Fin 8) : Bool := decide ((i.val + 8 - s.val) % 8 < 4)

private def foldClass8 (i j : Fin 8) : Fin 5 := ![0, 0, 2, 2, 4, 1, 1, 3] (j - i)

private theorem omit_ok8 : ∀ i j k : Fin 8, j ≠ i → k ≠ i → Adj8 j k →
    foldClass8 i j + 1 = foldClass8 i k ∨ foldClass8 i k + 1 = foldClass8 i j := by decide +kernel

lemma weighted_sum {α β : Type*} [Fintype β] [DecidableEq β]
    (W : Finset α) (f : α → β) (g : β → ℕ) :
    (∑ x ∈ W, g (f x)) = ∑ i, (W.filter (fun x => f x = i)).card * g i := by
  rw [← sum_fiberwise' W f g]
  simp

private def cutPairs8 (s : Fin 4) : Finset (Fin 8 × Fin 8) := match s with
  | 0 => {(0, 3), (3, 0), (4, 7), (7, 4)}
  | 1 => {(0, 5), (5, 0), (1, 4), (4, 1)}
  | 2 => {(1, 6), (6, 1), (2, 5), (5, 2)}
  | 3 => {(2, 7), (7, 2), (3, 6), (6, 3)}

private theorem membership8 : ∀ s : Fin 4, ∀ i j : Fin 8,
    (i, j) ∈ cutPairs8 s ↔ Adj8 i j ∧ rotateCut8 s i = rotateCut8 s j := by decide +kernel

private def poly8 (a : Fin 8 → ℕ) (s : Fin 4) := ∑ ij ∈ cutPairs8 s, a ij.1 * a ij.2

private theorem expand8 (w : Fin 8 → ℕ) (s : Fin 4) :
    (∑ i, ∑ j, w i * w j * (if Adj8 i j ∧ rotateCut8 s i = rotateCut8 s j then 1 else 0)) =
      poly8 w s := by
  rw [← Fintype.sum_prod_type']
  unfold poly8
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  congr 1
  ext p
  rcases p with ⟨i, j⟩
  simp [membership8]

private theorem sum_eight (f : Fin 8 → ℕ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7)))))) = _
  omega

private theorem small_poly24 (w : Fin 8 → ℕ) (hw : ∑ i, w i = 24) (hmin : ∀ i, 2 ≤ w i) :
    ∃ s : Fin 4, poly8 w s ≤ 40 := by
  let e (i : Fin 8) := w i - 2
  have hi (i : Fin 8) : w i = 2 + e i := by specialize hmin i; dsimp [e]; omega
  rw [sum_eight] at hw
  simp_rw [hi] at hw
  let a := e 0 + e 2 + e 4 + e 6
  let b := e 1 + e 3 + e 5 + e 7
  have total : a + b = 8 := by dsimp [a, b]; omega
  have product : a * b ≤ 16 := by
    have ar : a ≤ 8 := by omega
    have br : b = 8 - a := by omega
    rw [br]; interval_cases a <;> decide
  have extra : e 0 * e 3 + e 4 * e 7 + e 0 * e 5 + e 1 * e 4 +
      e 1 * e 6 + e 2 * e 5 + e 2 * e 7 + e 3 * e 6 ≤ a * b := by
    dsimp [a, b]; ring_nf; omega
  have allCost : poly8 w 0 + poly8 w 1 + poly8 w 2 + poly8 w 3 ≤ 160 := by
    simp (disch := decide) only [poly8, cutPairs8, Finset.sum_insert, Finset.sum_singleton]
    simp_rw [hi]
    nlinarith only [extra, product, hw]
  by_contra! h
  have := h 0; have := h 1; have := h 2; have := h 3
  omega

theorem wagner_cut24 (H : SimpleGraph (Fin 24))
    (hard : ∀ y : Fin 24, ¬ ∃ g : Fin 24 → Fin 5, ∀ u v, u ≠ y → v ≠ y → H.Adj u v →
        g u + 1 = g v ∨ g v + 1 = g u)
    (f : Fin 24 → Fin 8) (hom : ∀ u v, H.Adj u v → Adj8 (f u) (f v)) :
    ∃ c : Fin 24 → Bool, bad24 H c ≤ 40 := by
  let W : Finset (Fin 24) := univ
  let w (i : Fin 8) := (W.filter (fun u => f u = i)).card
  have hw : (∑ i, w i) = 24 := by
    simpa [W, w] using (weighted_sum W f (fun _ => 1)).symm
  have hmin (i : Fin 8) : 2 ≤ w i := by
    by_contra! h
    obtain ⟨y, hy⟩ := Finset.card_le_one_iff_subset_singleton.mp
      (show (W.filter (fun u => f u = i)).card ≤ 1 by change w i ≤ 1; omega)
    have away (u : Fin 24) (hu : u ≠ y) : f u ≠ i := by
      intro he
      exact hu (Finset.mem_singleton.mp (hy (by simp [W, he])))
    exact hard y ⟨fun u => foldClass8 i (f u), fun u v hu hv h =>
      omit_ok8 i _ _ (away u hu) (away v hv) (hom u v h)⟩
  obtain ⟨s, hs⟩ := small_poly24 w hw hmin
  let charge (i j : Fin 8) : ℕ := if Adj8 i j ∧ rotateCut8 s i = rotateCut8 s j then 1 else 0
  refine ⟨fun u => rotateCut8 s (f u), le_trans ?_ ((expand8 w s).le.trans hs)⟩
  calc
    bad24 H (fun u => rotateCut8 s (f u))
      ≤ ∑ u ∈ W, ∑ v ∈ W, charge (f u) (f v) := by
        apply sum_le_sum; intro u _; apply sum_le_sum; intro v _
        by_cases h : H.Adj u v ∧ rotateCut8 s (f u) = rotateCut8 s (f v)
        · simp [charge, h, hom u v h.1]
        · simp [h]
    _ = ∑ i, ∑ j, w i * w j * charge i j := by
        rw [weighted_sum W f (fun i => ∑ v ∈ W, charge i (f v))]
        simp_rw [weighted_sum W f (charge _), mul_sum, mul_assoc]; rfl

end Wagner24


/- ## Step 3: Minimum degree ≥ 8 (bipartite if no C5) and ≥ 9 (impossible!) -/

lemma minDeg10_cut24 (H : SimpleGraph (Fin 24)) (tri : H.CliqueFree 3)
    (h10 : ∀ v : Fin 24, 10 ≤ H.degree v) :
    ∃ c : Fin 24 → Bool, bad24 H c ≤ 42 := by
  have hmd : 10 ≤ H.minDegree := by
    obtain ⟨v, hv⟩ := H.exists_minimal_degree_vertex
    rw [hv]; exact h10 v
  obtain ⟨paint⟩ := colorable_of_cliqueFree_lt_minDegree (G := H) (r := 2) tri
    (by simp only [Fintype.card_fin]; omega)
  let b := (Fintype.equivFin Bool).symm
  refine ⟨fun i => b (paint i), ?_⟩
  have proper (u v : Fin 24) : ¬ (H.Adj u v ∧ b (paint u) = b (paint v)) :=
    fun h => paint.valid h.1 (b.injective h.2)
  have hzero : bad24 H (fun i => b (paint i)) = 0 :=
    sum_eq_zero fun u _ => sum_eq_zero fun v _ => if_neg (proper u v)
  omega
lemma noC5_bipartite24 (H : SimpleGraph (Fin 24)) (tri : H.CliqueFree 3)
    (h8 : ∀ v : Fin 24, 8 ≤ H.degree v)
    (hno : ∀ c : Fin 5 → Fin 24, ¬ ∀ i, H.Adj (c i) (c (i + 1))) :
    ∃ c : Fin 24 → Bool, bad24 H c ≤ 42 := by
  have w5 : ∀ {a b c d e : Fin 24}, H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d e →
      H.Adj e a → False := by
    intro a b c d e h1 h2 h3 h4 h5
    apply hno ![a, b, c, d, e]
    intro i; fin_cases i <;> simpa
  obtain ⟨u, hu⟩ : ∃ u, 0 < H.degree u := ⟨0, by have := h8 0; omega⟩
  obtain ⟨v, huv⟩ := (H.degree_pos_iff_exists_adj u).1 hu
  have F1 : ∀ x, ¬ H.Adj v x → ¬ H.Adj u x → (∃ a, H.Adj v a ∧ H.Adj x a) ∨
      (∃ b, H.Adj u b ∧ H.Adj x b) := by
    intro x hvx hux
    by_contra hcon
    push_neg at hcon
    obtain ⟨hna, hnb⟩ := hcon
    set S : Finset (Fin 24) := univ.filter (fun y => ¬ H.Adj v y ∧ ¬ H.Adj u y) with hS
    have hsub : insert x (H.neighborFinset x) ⊆ S := by
      intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · exact mem_filter.2 ⟨mem_univ _, hvx, hux⟩
      · rw [mem_neighborFinset] at hy
        exact mem_filter.2 ⟨mem_univ _, fun hh => hna y hh hy, fun hh => hnb y hh hy⟩
    have hdis : Disjoint (H.neighborFinset v ∪ H.neighborFinset u) S := by
      rw [Finset.disjoint_left]
      intro y hy hyS
      simp only [hS, mem_filter, mem_univ, true_and] at hyS
      simp only [mem_union, mem_neighborFinset] at hy
      rcases hy with hy | hy
      · exact hyS.1 hy
      · exact hyS.2 hy
    have hdis2 : Disjoint (H.neighborFinset v) (H.neighborFinset u) := by
      rw [Finset.disjoint_left]
      intro y hy hy2
      rw [mem_neighborFinset] at hy hy2
      exact (tf24 tri huv hy2 hy).elim
    have h1 := Finset.card_le_univ (H.neighborFinset v ∪ H.neighborFinset u ∪ S)
    rw [Finset.card_union_of_disjoint hdis, Finset.card_union_of_disjoint hdis2] at h1
    simp only [card_neighborFinset_eq_degree, Fintype.card_fin] at h1
    have h2 := Finset.card_le_card hsub
    rw [card_insert_of_notMem (by simp), card_neighborFinset_eq_degree] at h2
    have := h8 v; have := h8 u; have := h8 x
    omega
  let c : Fin 24 → Bool := fun x => decide (H.Adj v x ∨ ∃ b, H.Adj u b ∧ H.Adj x b)
  have key : ∀ x y, H.Adj x y → ((H.Adj v x ∨ ∃ b, H.Adj u b ∧ H.Adj x b) ↔
      ¬ (H.Adj v y ∨ ∃ b, H.Adj u b ∧ H.Adj y b)) := by
    intro x y hxy
    have i1 : ¬ ((H.Adj v x ∨ ∃ b, H.Adj u b ∧ H.Adj x b) ∧
        (H.Adj v y ∨ ∃ b, H.Adj u b ∧ H.Adj y b)) := by
      rintro ⟨hx | ⟨b1, hb1, hxb1⟩, hy | ⟨b2, hb2, hyb2⟩⟩
      · exact (tf24 tri hxy hx.symm hy.symm).elim
      · exact w5 hxy hyb2 hb2.symm huv hx
      · exact w5 hxy.symm hxb1 hb1.symm huv hy
      · exact w5 hxy hyb2 hb2.symm hb1 hxb1.symm
    have i2 : (H.Adj v x ∨ ∃ b, H.Adj u b ∧ H.Adj x b) ∨
        (H.Adj v y ∨ ∃ b, H.Adj u b ∧ H.Adj y b) := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨⟨hvx, hnx⟩, ⟨hvy, hny⟩⟩ := hcon
      have hux : ¬ H.Adj u x := fun hh => hny x hh hxy.symm
      have huy : ¬ H.Adj u y := fun hh => hnx y hh hxy
      rcases F1 x hvx hux with ⟨a, ha, hxa⟩ | ⟨b, hb, hxb⟩
      · rcases F1 y hvy huy with ⟨a', ha', hya⟩ | ⟨b, hb, hyb⟩
        · exact w5 hxy hya ha'.symm ha hxa.symm
        · exact hny b hb hyb
      · exact hnx b hb hxb
    exact ⟨fun hx hy => i1 ⟨hx, hy⟩, fun hny => i2.resolve_right hny⟩
  refine ⟨c, ?_⟩
  have hzero : bad24 H c = 0 := by
    unfold bad24
    apply sum_eq_zero; intro x _
    apply sum_eq_zero; intro y _
    split_ifs with h
    · exfalso
      have hxy := key x y h.1
      have hc := h.2
      dsimp [c] at hc
      by_cases hx : H.Adj v x ∨ ∃ b, H.Adj u b ∧ H.Adj x b
      · have hy := hxy.1 hx
        simp [hx, hy] at hc
      · have hy : H.Adj v y ∨ ∃ b, H.Adj u b ∧ H.Adj y b := by
          by_contra hh; exact hx (hxy.2 hh)
        simp [hx, hy] at hc
    · rfl
  omega

private lemma fin5_indep_subset : ∀ s : Fin 5 → Bool,
    (∀ i : Fin 5, ¬ (s i = true ∧ s (i + 1) = true)) →
    ∃ j : Fin 5, ∀ i : Fin 5, s i = true → i = j - 1 ∨ i = j + 1 := by
  decide

private lemma fin5_pair_unique : ∀ s : Fin 5 → Bool,
    (∀ i : Fin 5, ¬ (s i = true ∧ s (i + 1) = true)) →
    (Finset.univ.filter (fun i : Fin 5 => s i = true)).card ≤ 2 ∧
    ((Finset.univ.filter (fun i : Fin 5 => s i = true)).card = 2 →
      ∃ j : Fin 5, ∀ i : Fin 5, s i = true ↔ (i = j - 1 ∨ i = j + 1)) := by
  decide

private lemma fin5_ne_shift : ∀ i a b : Fin 5, a ≠ b → i + a ≠ i + b := by decide
private lemma fin5_ne_pm1 : ∀ j : Fin 5, j - 1 ≠ j + 1 := by decide
private lemma fin5_adj_shift : ∀ i k : Fin 5,
    (k = i + 1 ∨ i = k + 1) → k = i + 4 ∨ k = i + 1 := by decide
private lemma fin5_adj_shift1 : ∀ i k : Fin 5,
    (k = (i + 1) + 1 ∨ i + 1 = k + 1) → k = i ∨ k = i + 2 := by decide
private lemma fin5_add_eq : ∀ i : Fin 5,
    i + 1 + 3 = i + 4 ∧ i + 4 + 1 = i ∧ i + 4 + 3 = i + 2 := by decide
private lemma fin5_cases_shift : ∀ i k : Fin 5,
    k = i ∨ k = i + 1 ∨ k = i + 2 ∨ k = i + 3 ∨ k = i + 4 := by decide
private lemma fin5_adj_cases : ∀ i ku kv : Fin 5,
    (kv = ku + 1 ∨ ku = kv + 1) →
    (ku = i ∧ kv = i + 1) ∨ (ku = i ∧ kv = i + 4) ∨
    (ku = i + 1 ∧ kv = i) ∨ (ku = i + 1 ∧ kv = i + 2) ∨
    (ku = i + 2 ∧ kv = i + 1) ∨ (ku = i + 2 ∧ kv = i + 3) ∨
    (ku = i + 3 ∧ kv = i + 2) ∨ (ku = i + 3 ∧ kv = i + 4) ∨
    (ku = i + 4 ∧ kv = i) ∨ (ku = i + 4 ∧ kv = i + 3) := by decide

theorem deg9_impossible (H : SimpleGraph (Fin 24)) (tri : H.CliqueFree 3)
    (h9 : ∀ v : Fin 24, 9 ≤ H.degree v)
    (hcyc : ∃ cyc : Fin 5 → Fin 24, ∀ i : Fin 5, H.Adj (cyc i) (cyc (i + 1)))
    (hnoC5 : ∀ y : Fin 24, ¬ ∃ g : Fin 24 → Fin 5, ∀ u v, u ≠ y → v ≠ y → H.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u)
    (hnoW8 : ¬ ∃ f : Fin 24 → Fin 8, ∀ u v, H.Adj u v → Adj8 (f u) (f v)) :
    False := by
  obtain ⟨cyc, hce⟩ := hcyc
  -- 1. cyc is injective
  have hcyc_inj : Function.Injective cyc := by
    intro a b hab
    by_contra hne
    have hcases : ∀ i j : Fin 5, i ≠ j →
        (j = i + 1 ∨ i = j + 1) ∨ (j = i + 2 ∨ i = j + 2) := by decide
    have hadd : ∀ x : Fin 5, x + 2 + 1 = x + 3 ∧ x + 3 + 1 = x + 4 ∧ x + 4 + 1 = x := by decide
    rcases hcases a b hne with (rfl | rfl) | (rfl | rfl)
    · exact H.loopless.irrefl _ (hab ▸ hce a)
    · exact H.loopless.irrefl _ (hab.symm ▸ hce b)
    · have h1 := hce (a + 2); rw [(hadd a).1] at h1
      have h2 := hce (a + 3); rw [(hadd a).2.1] at h2
      have h3 := hce (a + 4); rw [(hadd a).2.2] at h3
      rw [← hab] at h1
      exact tf24 tri h1 h3.symm h2
    · have h1 := hce (b + 2); rw [(hadd b).1] at h1
      have h2 := hce (b + 3); rw [(hadd b).2.1] at h2
      have h3 := hce (b + 4); rw [(hadd b).2.2] at h3
      rw [hab] at h1
      exact tf24 tri h1 h3.symm h2
  -- 2. S u = neighbors of u on cyc
  let S (u : Fin 24) : Finset (Fin 5) := univ.filter (fun i => H.Adj u (cyc i))
  have hS_no_adj (u : Fin 24) (i : Fin 5) : ¬ (i ∈ S u ∧ i + 1 ∈ S u) := by
    rintro ⟨h1, h2⟩
    rw [mem_filter] at h1 h2
    exact tf24 tri h1.2 h2.2 (hce i)
  have hS_le2 (u : Fin 24) : (S u).card ≤ 2 := by
    have h := (fin5_pair_unique (fun i => decide (H.Adj u (cyc i))) (fun i hi => by
      have h1 := of_decide_eq_true hi.1
      have h2 := of_decide_eq_true hi.2
      exact tf24 tri h1 h2 (hce i))).1
    simpa [S] using h
  have hS_eq2 (u : Fin 24) (h2 : (S u).card = 2) :
      ∃ j : Fin 5, ∀ i : Fin 5, i ∈ S u ↔ i = j - 1 ∨ i = j + 1 := by
    have h := (fin5_pair_unique (fun i => decide (H.Adj u (cyc i))) (fun i hi => by
      have h1 := of_decide_eq_true hi.1
      have h2 := of_decide_eq_true hi.2
      exact tf24 tri h1 h2 (hce i))).2 (by simpa [S] using h2)
    obtain ⟨j, hj⟩ := h
    exact ⟨j, fun i => by simpa [S] using hj i⟩
  -- 3. Define B j and D
  let B (j : Fin 5) : Finset (Fin 24) :=
    univ.filter (fun u => H.Adj u (cyc (j - 1)) ∧ H.Adj u (cyc (j + 1)))
  let D : Finset (Fin 24) := univ.filter (fun u => (S u).card ≤ 1)
  have hB_mem (j : Fin 5) (u : Fin 24) :
      u ∈ B j ↔ H.Adj u (cyc (j - 1)) ∧ H.Adj u (cyc (j + 1)) := by
    simp [B]
  have hB_card2 (j : Fin 5) {u : Fin 24} (hu : u ∈ B j) : (S u).card = 2 := by
    rw [hB_mem] at hu
    have hsub : ({j - 1, j + 1} : Finset (Fin 5)) ⊆ S u := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      simp only [S, mem_filter, mem_univ, true_and]
      rcases hi with rfl | rfl
      · exact hu.1
      · exact hu.2
    have hge : 2 ≤ (S u).card := by
      calc 2 = ({j - 1, j + 1} : Finset (Fin 5)).card := (card_pair (fin5_ne_pm1 j)).symm
        _ ≤ (S u).card := card_le_card hsub
    have hle := hS_le2 u
    omega
  have hB_disj {i j : Fin 5} (hij : i ≠ j) : Disjoint (B i) (B j) := by
    rw [Finset.disjoint_left]
    intro u hui huj
    rw [hB_mem] at hui huj
    have h3 : ∀ a b : Fin 5, a ≠ b →
        ∃ k : Fin 5, (k = a - 1 ∨ k = a + 1 ∨ k = b - 1 ∨ k = b + 1) ∧
          (k + 1 = a - 1 ∨ k + 1 = a + 1 ∨ k + 1 = b - 1 ∨ k + 1 = b + 1) := by decide
    obtain ⟨k, hk1, hk2⟩ := h3 i j hij
    have hm : ∀ r : Fin 5, (r = i - 1 ∨ r = i + 1 ∨ r = j - 1 ∨ r = j + 1) → r ∈ S u := by
      intro r hr
      simp only [S, mem_filter, mem_univ, true_and]
      rcases hr with rfl | rfl | rfl | rfl
      · exact hui.1
      · exact hui.2
      · exact huj.1
      · exact huj.2
    exact hS_no_adj u k ⟨hm k hk1, hm (k + 1) hk2⟩
  have hBD_disj (j : Fin 5) : Disjoint (B j) D := by
    rw [Finset.disjoint_left]
    intro u hu huD
    have h2 := hB_card2 j hu
    have h1 := (mem_filter.1 huD).2
    omega
  have hmem_B_or_D (u : Fin 24) : (∃ j : Fin 5, u ∈ B j) ∨ u ∈ D := by
    by_cases h1 : (S u).card ≤ 1
    · exact Or.inr (mem_filter.2 ⟨mem_univ _, h1⟩)
    · left
      have h2 : (S u).card = 2 := by have := hS_le2 u; omega
      obtain ⟨j, hj⟩ := hS_eq2 u h2
      exact ⟨j, (hB_mem j u).2 ⟨(mem_filter.1 ((hj _).2 (Or.inl rfl))).2,
        (mem_filter.1 ((hj _).2 (Or.inr rfl))).2⟩⟩
  have hcyc_in_B (j : Fin 5) : cyc j ∈ B j := by
    rw [hB_mem]
    refine ⟨?_, hce j⟩
    have h := hce (j - 1)
    rw [sub_add_cancel] at h
    exact h.symm
  -- 4. Edges between B i and B j must have j = i + 1 or i = j + 1
  have hB_adj {i j : Fin 5} {u w : Fin 24} (hu : u ∈ B i) (hw : w ∈ B j) (hadj : H.Adj u w) :
      j = i + 1 ∨ i = j + 1 := by
    rw [hB_mem] at hu hw
    by_contra hnot
    have hcommon : ∀ a b : Fin 5, ¬ (b = a + 1 ∨ a = b + 1) →
        ∃ k : Fin 5, (k = a - 1 ∨ k = a + 1) ∧ (k = b - 1 ∨ k = b + 1) := by decide
    obtain ⟨k, hka, hkb⟩ := hcommon i j hnot
    have huk : H.Adj u (cyc k) := by rcases hka with rfl | rfl; exact hu.1; exact hu.2
    have hwk : H.Adj w (cyc k) := by rcases hkb with rfl | rfl; exact hw.1; exact hw.2
    exact tf24 tri hadj huk hwk
  -- 5. Partition sum and |D| <= 3
  have hpart_card : (∑ j : Fin 5, (B j).card) + D.card = 24 := by
    have hunion : (univ : Finset (Fin 5)).biUnion B ∪ D = univ := by
      ext u; simp only [mem_union, mem_biUnion, mem_univ, true_and, iff_true]
      exact hmem_B_or_D u
    have hdis1 : Disjoint ((univ : Finset (Fin 5)).biUnion B) D := by
      rw [Finset.disjoint_biUnion_left]; intro j _; exact hBD_disj j
    have hcard := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdis1, card_biUnion (fun i _ j _ hij => hB_disj hij),
      card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hsum_S : ∑ u : Fin 24, (S u).card = ∑ i : Fin 5, H.degree (cyc i) := by
    simp only [S, card_filter]
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, card_filter]
    apply sum_congr rfl; intro u _; simp [H.adj_comm u (cyc i)]
  have hsum_S_ge : 45 ≤ ∑ u : Fin 24, (S u).card := by
    rw [hsum_S]
    calc 45 = ∑ _i : Fin 5, (9 : ℕ) := by decide
      _ ≤ ∑ i : Fin 5, H.degree (cyc i) := sum_le_sum (fun i _ => h9 (cyc i))
  have hsum_S_split : ∑ u : Fin 24, (S u).card =
      2 * (24 - D.card) + ∑ u ∈ D, (S u).card := by
    have hs := sum_filter_add_sum_filter_not (univ : Finset (Fin 24))
      (fun u => (S u).card ≤ 1) (fun u => (S u).card)
    have hnot : (univ.filter (fun u : Fin 24 => ¬ (S u).card ≤ 1)).card = 24 - D.card := by
      have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin 24)))
        (fun u => (S u).card ≤ 1)
      rw [card_univ, Fintype.card_fin] at htot
      change D.card + _ = 24 at htot
      omega
    have heq2 : ∑ u ∈ univ.filter (fun u : Fin 24 => ¬ (S u).card ≤ 1), (S u).card =
        2 * (24 - D.card) := by
      rw [← hnot, mul_comm, ← smul_eq_mul, ← sum_const]
      apply sum_congr rfl; intro u hu
      have hgt := (mem_filter.1 hu).2
      have hle := hS_le2 u
      omega
    change (∑ u ∈ D, (S u).card) + _ = _ at hs
    rw [heq2] at hs
    omega
  have hsum_D_le : ∑ u ∈ D, (S u).card ≤ D.card := by
    calc ∑ u ∈ D, (S u).card ≤ ∑ _u ∈ D, (1 : ℕ) :=
          sum_le_sum (fun u hu => (mem_filter.1 hu).2)
      _ = D.card := by simp
  have hD_le3 : D.card ≤ 3 := by
    have hD24 : D.card ≤ 24 := by omega
    omega
  have hD3_eq1 (h3 : D.card = 3) (u : Fin 24) (hu : u ∈ D) : (S u).card = 1 := by
    have hsum3 : ∑ w ∈ D, (S w).card = 3 := by omega
    by_contra hne
    have h0 : (S u).card = 0 := by have := (mem_filter.1 hu).2; omega
    have hrest : ∑ w ∈ D.erase u, (S w).card ≤ (D.erase u).card := by
      calc _ ≤ ∑ _w ∈ D.erase u, (1 : ℕ) :=
            sum_le_sum (fun w hw => (mem_filter.1 (mem_erase.1 hw).2).2)
        _ = (D.erase u).card := by simp
    have hsplit := add_sum_erase D (fun w => (S w).card) hu
    rw [card_erase_of_mem hu] at hrest
    omega
  -- 6. Case split: does some x ∈ D have neighbors in two adjacent B i, B (i + 1)?
  by_cases hadjD : ∃ (i : Fin 5) (x w0 w1 : Fin 24),
      x ∈ D ∧ w0 ∈ B i ∧ w1 ∈ B (i + 1) ∧ H.Adj x w0 ∧ H.Adj x w1
  · -- Core forcing lemma for any triple (x, w0, w1)
    have forces : ∀ (i : Fin 5) (x w0 w1 : Fin 24),
        x ∈ D → w0 ∈ B i → w1 ∈ B (i + 1) → H.Adj x w0 → H.Adj x w1 →
        D.card = 3 ∧ B (i + 3) ⊆ H.neighborFinset x ∧ Disjoint D (H.neighborFinset x) ∧
        D ⊆ H.neighborFinset w0 ∧ D ⊆ H.neighborFinset w1 := by
      intro i x w0 w1 hxD hw0 hw1 hxw0 hxw1
      let Nx := H.neighborFinset x
      have hsub_w0 : H.neighborFinset w0 ⊆ (B (i + 4) \ Nx) ∪ (B (i + 1) \ Nx) ∪ (D \ Nx) := by
        intro z hz
        rw [mem_neighborFinset] at hz
        have hzNx : z ∉ Nx := fun h => tf24 tri hxw0 ((mem_neighborFinset _ _ _).1 h) hz
        rcases hmem_B_or_D z with ⟨k, hk⟩ | hzD
        · rcases fin5_adj_shift i k (hB_adj hw0 hk hz) with rfl | rfl
          · exact mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_sdiff.2 ⟨hk, hzNx⟩))))
          · exact mem_union.2 (Or.inl (mem_union.2 (Or.inr (mem_sdiff.2 ⟨hk, hzNx⟩))))
        · exact mem_union.2 (Or.inr (mem_sdiff.2 ⟨hzD, hzNx⟩))
      have hsub_w1 : H.neighborFinset w1 ⊆ (B i \ Nx) ∪ (B (i + 2) \ Nx) ∪ (D \ Nx) := by
        intro z hz
        rw [mem_neighborFinset] at hz
        have hzNx : z ∉ Nx := fun h => tf24 tri hxw1 ((mem_neighborFinset _ _ _).1 h) hz
        rcases hmem_B_or_D z with ⟨k, hk⟩ | hzD
        · rcases fin5_adj_shift1 i k (hB_adj hw1 hk hz) with rfl | rfl
          · exact mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_sdiff.2 ⟨hk, hzNx⟩))))
          · exact mem_union.2 (Or.inl (mem_union.2 (Or.inr (mem_sdiff.2 ⟨hk, hzNx⟩))))
        · exact mem_union.2 (Or.inr (mem_sdiff.2 ⟨hzD, hzNx⟩))
      have hd_w0_1 : Disjoint (B (i + 4) \ Nx) (B (i + 1) \ Nx) :=
        (hB_disj (fin5_ne_shift i 4 1 (by decide))).mono sdiff_subset sdiff_subset
      have hd_w0_2 : Disjoint ((B (i + 4) \ Nx) ∪ (B (i + 1) \ Nx)) (D \ Nx) :=
        Finset.disjoint_union_left.2
          ⟨(hBD_disj _).mono sdiff_subset sdiff_subset, (hBD_disj _).mono sdiff_subset sdiff_subset⟩
      have hd_w1_1 : Disjoint (B i \ Nx) (B (i + 2) \ Nx) :=
        (hB_disj (by simpa using fin5_ne_shift i 0 2 (by decide))).mono sdiff_subset sdiff_subset
      have hd_w1_2 : Disjoint ((B i \ Nx) ∪ (B (i + 2) \ Nx)) (D \ Nx) :=
        Finset.disjoint_union_left.2
          ⟨(hBD_disj _).mono sdiff_subset sdiff_subset, (hBD_disj _).mono sdiff_subset sdiff_subset⟩
      have hcard_w0 : H.degree w0 ≤ (B (i + 4) \ Nx).card + (B (i + 1) \ Nx).card + (D \ Nx).card := by
        rw [← H.card_neighborFinset_eq_degree]
        calc (H.neighborFinset w0).card
            ≤ ((B (i + 4) \ Nx) ∪ (B (i + 1) \ Nx) ∪ (D \ Nx)).card := card_le_card hsub_w0
          _ = (B (i + 4) \ Nx).card + (B (i + 1) \ Nx).card + (D \ Nx).card := by
            rw [card_union_of_disjoint hd_w0_2, card_union_of_disjoint hd_w0_1]
      have hcard_w1 : H.degree w1 ≤ (B i \ Nx).card + (B (i + 2) \ Nx).card + (D \ Nx).card := by
        rw [← H.card_neighborFinset_eq_degree]
        calc (H.neighborFinset w1).card
            ≤ ((B i \ Nx) ∪ (B (i + 2) \ Nx) ∪ (D \ Nx)).card := card_le_card hsub_w1
          _ = (B i \ Nx).card + (B (i + 2) \ Nx).card + (D \ Nx).card := by
            rw [card_union_of_disjoint hd_w1_2, card_union_of_disjoint hd_w1_1]
      have hNx_part : H.degree x =
          (B i ∩ Nx).card + (B (i + 1) ∩ Nx).card + (B (i + 2) ∩ Nx).card +
          (B (i + 3) ∩ Nx).card + (B (i + 4) ∩ Nx).card + (D ∩ Nx).card := by
        have hunion : Nx = ((univ : Finset (Fin 5)).biUnion (fun k => B k ∩ Nx)) ∪ (D ∩ Nx) := by
          ext z
          simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_inter]
          constructor
          · intro hz
            rcases hmem_B_or_D z with ⟨k, hk⟩ | hzD
            · exact Or.inl ⟨k, hk, hz⟩
            · exact Or.inr ⟨hzD, hz⟩
          · rintro (⟨_, _, hz⟩ | ⟨_, hz⟩) <;> exact hz
        have hdisB : ∀ a ∈ (univ : Finset (Fin 5)), ∀ b ∈ (univ : Finset (Fin 5)), a ≠ b →
            Disjoint (B a ∩ Nx) (B b ∩ Nx) := fun a _ b _ hab =>
          (hB_disj hab).mono inter_subset_left inter_subset_left
        have hdisD : Disjoint ((univ : Finset (Fin 5)).biUnion (fun k => B k ∩ Nx)) (D ∩ Nx) := by
          rw [Finset.disjoint_biUnion_left]; intro k _
          exact (hBD_disj k).mono inter_subset_left inter_subset_left
        have hcard := congrArg Finset.card hunion
        rw [card_union_of_disjoint hdisD, card_biUnion hdisB] at hcard
        have hshift : (∑ k : Fin 5, (B k ∩ Nx).card) =
            (B i ∩ Nx).card + (B (i + 1) ∩ Nx).card + (B (i + 2) ∩ Nx).card +
            (B (i + 3) ∩ Nx).card + (B (i + 4) ∩ Nx).card := by
          rw [← Fintype.sum_equiv (Equiv.addLeft i) (fun k : Fin 5 => (B (i + k) ∩ Nx).card)
            (fun k : Fin 5 => (B k ∩ Nx).card) (fun _ => rfl)]
          rw [Fin.sum_univ_five]
          simp only [add_zero]
        rw [← H.card_neighborFinset_eq_degree, hcard, hshift]
      have hB_sum_shift : (B i).card + (B (i + 1)).card + (B (i + 2)).card +
          (B (i + 3)).card + (B (i + 4)).card + D.card = 24 := by
        have hshift : (∑ k : Fin 5, (B k).card) =
            (B i).card + (B (i + 1)).card + (B (i + 2)).card +
            (B (i + 3)).card + (B (i + 4)).card := by
          rw [← Fintype.sum_equiv (Equiv.addLeft i) (fun k : Fin 5 => (B (i + k)).card)
            (fun k : Fin 5 => (B k).card) (fun _ => rfl)]
          rw [Fin.sum_univ_five]
          simp only [add_zero]
        omega
      have hs0 := card_sdiff_add_card_inter (B i) Nx
      have hs1 := card_sdiff_add_card_inter (B (i + 1)) Nx
      have hs2 := card_sdiff_add_card_inter (B (i + 2)) Nx
      have hs3 := card_sdiff_add_card_inter (B (i + 3)) Nx
      have hs4 := card_sdiff_add_card_inter (B (i + 4)) Nx
      have hsD := card_sdiff_add_card_inter D Nx
      have hd_w0 := h9 w0
      have hd_w1 := h9 w1
      have hd_x := h9 x
      have hD3 : D.card = 3 := by omega
      have hB3_eq : (B (i + 3) ∩ Nx).card = (B (i + 3)).card := by omega
      have hD_inter0 : (D ∩ Nx).card = 0 := by omega
      have hw0_eq : H.degree w0 = (B (i + 4) \ Nx).card + (B (i + 1) \ Nx).card + (D \ Nx).card := by omega
      have hw1_eq : H.degree w1 = (B i \ Nx).card + (B (i + 2) \ Nx).card + (D \ Nx).card := by omega
      have hB3_sub : B (i + 3) ⊆ Nx := by
        have h := Finset.eq_of_subset_of_card_le (inter_subset_left (s₁ := B (i + 3)) (s₂ := Nx)) (by omega)
        intro z hz; rw [← h] at hz; exact (mem_inter.1 hz).2
      have hD_disj_Nx : Disjoint D Nx := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        exact card_eq_zero.1 hD_inter0
      have hD_sdiff : D \ Nx = D := sdiff_eq_self_of_disjoint hD_disj_Nx
      have hw0_full : H.neighborFinset w0 = (B (i + 4) \ Nx) ∪ (B (i + 1) \ Nx) ∪ (D \ Nx) := by
        apply Finset.eq_of_subset_of_card_le hsub_w0
        rw [card_union_of_disjoint hd_w0_2, card_union_of_disjoint hd_w0_1,
          H.card_neighborFinset_eq_degree]
        omega
      have hw1_full : H.neighborFinset w1 = (B i \ Nx) ∪ (B (i + 2) \ Nx) ∪ (D \ Nx) := by
        apply Finset.eq_of_subset_of_card_le hsub_w1
        rw [card_union_of_disjoint hd_w1_2, card_union_of_disjoint hd_w1_1,
          H.card_neighborFinset_eq_degree]
        omega
      refine ⟨hD3, hB3_sub, hD_disj_Nx, ?_, ?_⟩
      · intro z hz; rw [hw0_full, hD_sdiff]; exact mem_union.2 (Or.inr hz)
      · intro z hz; rw [hw1_full, hD_sdiff]; exact mem_union.2 (Or.inr hz)
    -- Apply forces to the witness (i, x, w0, w1)
    obtain ⟨i, x, w0, w1, hxD, hw0, hw1, hxw0, hxw1⟩ := hadjD
    obtain ⟨hD3, _, _, hDw0, hDw1⟩ := forces i x w0 w1 hxD hw0 hw1 hxw0 hxw1
    have hD_indep : ∀ y ∈ D, ∀ z ∈ D, ¬ H.Adj y z := by
      intro y hy z hz hyz
      have hy0 : H.Adj y w0 := (H.adj_comm _ _).1 ((mem_neighborFinset _ _ _).1 (hDw0 hy))
      have hy1 : H.Adj y w1 := (H.adj_comm _ _).1 ((mem_neighborFinset _ _ _).1 (hDw1 hy))
      have hdis := (forces i y w0 w1 hy hw0 hw1 hy0 hy1).2.2.1
      exact Finset.disjoint_left.1 hdis hz ((mem_neighborFinset _ _ _).2 hyz)
    have hD_adj_v3 : ∀ y ∈ D, H.Adj y (cyc (i + 3)) := by
      intro y hy
      have hy0 : H.Adj y w0 := (H.adj_comm _ _).1 ((mem_neighborFinset _ _ _).1 (hDw0 hy))
      have hy1 : H.Adj y w1 := (H.adj_comm _ _).1 ((mem_neighborFinset _ _ _).1 (hDw1 hy))
      have hB3 := (forces i y w0 w1 hy hw0 hw1 hy0 hy1).2.1
      exact (mem_neighborFinset _ _ _).1 (hB3 (hcyc_in_B (i + 3)))
    have hD_no_B2 : ∀ y ∈ D, ∀ z ∈ B (i + 2), ¬ H.Adj y z := by
      intro y hy z hz hyz
      have hy1 : H.Adj y w1 := (H.adj_comm _ _).1 ((mem_neighborFinset _ _ _).1 (hDw1 hy))
      have hz' : z ∈ B (i + 1 + 1) := by
        have heq : i + 1 + 1 = i + 2 := (by decide : ∀ t : Fin 5, t + 1 + 1 = t + 2) i
        rwa [heq]
      have hB4 := (forces (i + 1) y w1 z hy hw1 hz' hy1 hyz).2.1
      have hv4 : H.Adj y (cyc (i + 4)) := by
        have h := (mem_neighborFinset _ _ _).1 (hB4 (hcyc_in_B (i + 1 + 3)))
        rwa [(fin5_add_eq i).1] at h
      have hv3 := hD_adj_v3 y hy
      have h1 := hD3_eq1 hD3 y hy
      have hsub : ({i + 3, i + 4} : Finset (Fin 5)) ⊆ S y := by
        intro k hk
        simp only [mem_insert, mem_singleton] at hk
        simp only [S, mem_filter, mem_univ, true_and]
        rcases hk with rfl | rfl <;> assumption
      have h2 : 2 ≤ (S y).card := by
        calc 2 = ({i + 3, i + 4} : Finset (Fin 5)).card :=
              (card_pair (fin5_ne_shift i 3 4 (by decide))).symm
          _ ≤ (S y).card := card_le_card hsub
      omega
    have hD_no_B4 : ∀ y ∈ D, ∀ z ∈ B (i + 4), ¬ H.Adj y z := by
      intro y hy z hz hyz
      have hy0 : H.Adj y w0 := (H.adj_comm _ _).1 ((mem_neighborFinset _ _ _).1 (hDw0 hy))
      have hw0' : w0 ∈ B (i + 4 + 1) := by rwa [(fin5_add_eq i).2.1]
      have hB2 := (forces (i + 4) y z w0 hy hz hw0' hyz hy0).2.1
      have hv2 : H.Adj y (cyc (i + 2)) := by
        have h := (mem_neighborFinset _ _ _).1 (hB2 (hcyc_in_B (i + 4 + 3)))
        rwa [(fin5_add_eq i).2.2] at h
      have hv3 := hD_adj_v3 y hy
      have h1 := hD3_eq1 hD3 y hy
      have hsub : ({i + 2, i + 3} : Finset (Fin 5)) ⊆ S y := by
        intro k hk
        simp only [mem_insert, mem_singleton] at hk
        simp only [S, mem_filter, mem_univ, true_and]
        rcases hk with rfl | rfl <;> assumption
      have h2 : 2 ≤ (S y).card := by
        calc 2 = ({i + 2, i + 3} : Finset (Fin 5)).card :=
              (card_pair (fin5_ne_shift i 2 3 (by decide))).symm
          _ ≤ (S y).card := card_le_card hsub
      omega
    have hno_cross : ∀ a ∈ B i, ∀ b ∈ B (i + 1),
        (∃ y1 ∈ D, H.Adj y1 a) → (∃ y2 ∈ D, H.Adj y2 b) → ¬ H.Adj a b := by
      rintro a ha b hb ⟨y1, hy1, hy1a⟩ ⟨y2, hy2, hy2b⟩ hab
      have hy1_w1 : H.Adj y1 w1 := (H.adj_comm _ _).1 ((mem_neighborFinset _ _ _).1 (hDw1 hy1))
      have hDa := (forces i y1 a w1 hy1 ha hw1 hy1a hy1_w1).2.2.2.1
      have hay2 : H.Adj a y2 := (mem_neighborFinset _ _ _).1 (hDa hy2)
      exact tf24 tri hab hay2 hy2b.symm
    -- Construct W8 homomorphism!
    let f (u : Fin 24) : Fin 8 :=
      if u ∈ D then 2
      else if u ∈ B (i + 3) then 6
      else if u ∈ B (i + 2) then 3
      else if u ∈ B (i + 4) then 1
      else if u ∈ B i then (if ∃ y ∈ D, H.Adj y u then 5 else 4)
      else (if ∃ y ∈ D, H.Adj y u then 7 else 0)
    have hf_D {u} (hu : u ∈ D) : f u = 2 := by simp [f, hu]
    have hf_B3 {u} (hu : u ∈ B (i + 3)) : f u = 6 := by
      have h1 : u ∉ D := Finset.disjoint_left.1 (hBD_disj _) hu
      simp [f, h1, hu]
    have hf_B2 {u} (hu : u ∈ B (i + 2)) : f u = 3 := by
      have h1 : u ∉ D := Finset.disjoint_left.1 (hBD_disj _) hu
      have h2 : u ∉ B (i + 3) := Finset.disjoint_left.1 (hB_disj (fin5_ne_shift i 2 3 (by decide))) hu
      simp [f, h1, h2, hu]
    have hf_B4 {u} (hu : u ∈ B (i + 4)) : f u = 1 := by
      have h1 : u ∉ D := Finset.disjoint_left.1 (hBD_disj _) hu
      have h2 : u ∉ B (i + 3) := Finset.disjoint_left.1 (hB_disj (fin5_ne_shift i 4 3 (by decide))) hu
      have h3 : u ∉ B (i + 2) := Finset.disjoint_left.1 (hB_disj (fin5_ne_shift i 4 2 (by decide))) hu
      simp [f, h1, h2, h3, hu]
    have hf_B0 {u} (hu : u ∈ B i) : f u = if ∃ y ∈ D, H.Adj y u then 5 else 4 := by
      have h1 : u ∉ D := Finset.disjoint_left.1 (hBD_disj _) hu
      have h2 : u ∉ B (i + 3) := Finset.disjoint_left.1 (hB_disj (by simpa using fin5_ne_shift i 0 3 (by decide))) hu
      have h3 : u ∉ B (i + 2) := Finset.disjoint_left.1 (hB_disj (by simpa using fin5_ne_shift i 0 2 (by decide))) hu
      have h4 : u ∉ B (i + 4) := Finset.disjoint_left.1 (hB_disj (by simpa using fin5_ne_shift i 0 4 (by decide))) hu
      simp [f, h1, h2, h3, h4, hu]
    have hf_B1 {u} (hu : u ∈ B (i + 1)) : f u = if ∃ y ∈ D, H.Adj y u then 7 else 0 := by
      have h1 : u ∉ D := Finset.disjoint_left.1 (hBD_disj _) hu
      have h2 : u ∉ B (i + 3) := Finset.disjoint_left.1 (hB_disj (fin5_ne_shift i 1 3 (by decide))) hu
      have h3 : u ∉ B (i + 2) := Finset.disjoint_left.1 (hB_disj (fin5_ne_shift i 1 2 (by decide))) hu
      have h4 : u ∉ B (i + 4) := Finset.disjoint_left.1 (hB_disj (fin5_ne_shift i 1 4 (by decide))) hu
      have h5 : u ∉ B i := Finset.disjoint_left.1 (hB_disj (by simpa using fin5_ne_shift i 1 0 (by decide))) hu
      simp [f, h1, h2, h3, h4, h5, hu]
    apply hnoW8
    refine ⟨f, fun u v huv => ?_⟩
    have hD_nbr : ∀ u ∈ D, ∀ v, H.Adj u v → Adj8 (f u) (f v) := by
      intro u hu v huv
      rw [hf_D hu]
      rcases hmem_B_or_D v with ⟨k, hk⟩ | hvD
      · rcases fin5_cases_shift i k with rfl | rfl | rfl | rfl | rfl
        · rw [hf_B0 hk, if_pos ⟨u, hu, huv⟩]; decide
        · rw [hf_B1 hk, if_pos ⟨u, hu, huv⟩]; decide
        · exact (hD_no_B2 u hu v hk huv).elim
        · rw [hf_B3 hk]; decide
        · exact (hD_no_B4 u hu v hk huv).elim
      · exact (hD_indep u hu v hvD huv).elim
    have hAdj8_symm : ∀ a b : Fin 8, Adj8 a b → Adj8 b a := by decide
    rcases hmem_B_or_D u with ⟨ku, hku⟩ | huD
    · rcases hmem_B_or_D v with ⟨kv, hkv⟩ | hvD
      · rcases fin5_adj_cases i ku kv (hB_adj hku hkv huv) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hf_B0 hku, hf_B1 hkv]
          split_ifs with h1 h2
          · exact (hno_cross u hku v hkv h1 h2 huv).elim
          · decide
          · decide
          · decide
        · rw [hf_B0 hku, hf_B4 hkv]; split_ifs <;> decide
        · rw [hf_B1 hku, hf_B0 hkv]
          split_ifs with h1 h2
          · exact (hno_cross v hkv u hku h2 h1 huv.symm).elim
          · decide
          · decide
          · decide
        · rw [hf_B1 hku, hf_B2 hkv]; split_ifs <;> decide
        · rw [hf_B2 hku, hf_B1 hkv]; split_ifs <;> decide
        · rw [hf_B2 hku, hf_B3 hkv]; decide
        · rw [hf_B3 hku, hf_B2 hkv]; decide
        · rw [hf_B3 hku, hf_B4 hkv]; decide
        · rw [hf_B4 hku, hf_B0 hkv]; split_ifs <;> decide
        · rw [hf_B4 hku, hf_B3 hkv]; decide
      · exact hAdj8_symm _ _ (hD_nbr v hvD u huv.symm)
    · exact hD_nbr u huD v huv
  · -- Case 1: no x ∈ D has neighbors in two adjacent B i, B (i+1)
    push_neg at hadjD
    have hex_col : ∀ x ∈ D, ∃ j : Fin 5, ∀ k : Fin 5, ∀ w ∈ B k, H.Adj x w →
        k = j - 1 ∨ k = j + 1 := by
      intro x hx
      let s (k : Fin 5) : Bool := decide (∃ w ∈ B k, H.Adj x w)
      have hs : ∀ k : Fin 5, ¬ (s k = true ∧ s (k + 1) = true) := by
        intro k ⟨h1, h2⟩
        obtain ⟨w0, hw0, hxw0⟩ := of_decide_eq_true h1
        obtain ⟨w1, hw1, hxw1⟩ := of_decide_eq_true h2
        exact hadjD k x w0 w1 hx hw0 hw1 hxw0 hxw1
      obtain ⟨j, hj⟩ := fin5_indep_subset s hs
      exact ⟨j, fun k w hw hxw => hj k (decide_eq_true ⟨w, hw, hxw⟩)⟩
    have hex_y : ∃ y : Fin 24, ∀ u ∈ D, ∀ v ∈ D, u ≠ y → v ≠ y → ¬ H.Adj u v := by
      by_cases hD0 : D.card ≤ 1
      · refine ⟨0, fun u hu v hv _ _ huv => ?_⟩
        have heq := Finset.card_le_one.1 hD0 u hu v hv
        exact H.loopless.irrefl _ (heq ▸ huv)
      · by_cases hD2 : D.card = 2
        · obtain ⟨a, b, hab, hDeq⟩ := Finset.card_eq_two.1 hD2
          refine ⟨a, fun u hu v hv huy hvy huv => ?_⟩
          rw [hDeq, mem_insert, mem_singleton] at hu hv
          rcases hu with rfl | rfl
          · exact huy rfl
          · rcases hv with rfl | rfl
            · exact hvy rfl
            · exact H.loopless.irrefl _ huv
        · have hD3 : D.card = 3 := by omega
          obtain ⟨a, b, c, hab, hac, hbc, hDeq⟩ := Finset.card_eq_three.1 hD3
          by_cases h1 : H.Adj a b
          · by_cases h2 : H.Adj a c
            · have h3 : ¬ H.Adj b c := fun h3 => tf24 tri h1 h2 h3
              refine ⟨a, fun u hu v hv huy hvy huv => ?_⟩
              rw [hDeq, mem_insert, mem_insert, mem_singleton] at hu hv
              rcases hu with rfl | rfl | rfl
              · exact huy rfl
              · rcases hv with rfl | rfl | rfl
                · exact hvy rfl
                · exact H.loopless.irrefl _ huv
                · exact h3 huv
              · rcases hv with rfl | rfl | rfl
                · exact hvy rfl
                · exact h3 huv.symm
                · exact H.loopless.irrefl _ huv
            · refine ⟨b, fun u hu v hv huy hvy huv => ?_⟩
              rw [hDeq, mem_insert, mem_insert, mem_singleton] at hu hv
              rcases hu with rfl | rfl | rfl
              · rcases hv with rfl | rfl | rfl
                · exact H.loopless.irrefl _ huv
                · exact hvy rfl
                · exact h2 huv
              · exact huy rfl
              · rcases hv with rfl | rfl | rfl
                · exact h2 huv.symm
                · exact hvy rfl
                · exact H.loopless.irrefl _ huv
          · refine ⟨c, fun u hu v hv huy hvy huv => ?_⟩
            rw [hDeq, mem_insert, mem_insert, mem_singleton] at hu hv
            rcases hu with rfl | rfl | rfl
            · rcases hv with rfl | rfl | rfl
              · exact H.loopless.irrefl _ huv
              · exact h1 huv
              · exact hvy rfl
            · rcases hv with rfl | rfl | rfl
              · exact h1 huv.symm
              · exact H.loopless.irrefl _ huv
              · exact hvy rfl
            · exact huy rfl
    obtain ⟨y, hy⟩ := hex_y
    let g (u : Fin 24) : Fin 5 :=
      if h : u ∈ D then (hex_col u h).choose
      else if u ∈ B 0 then 0
      else if u ∈ B 1 then 1
      else if u ∈ B 2 then 2
      else if u ∈ B 3 then 3
      else 4
    have hg_B (k : Fin 5) {u : Fin 24} (hu : u ∈ B k) : g u = k := by
      have hnotD : u ∉ D := Finset.disjoint_left.1 (hBD_disj k) hu
      rcases (by decide : ∀ t : Fin 5, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) k with
          rfl | rfl | rfl | rfl | rfl
      · simp [g, hnotD, hu]
      · have h0 : u ∉ B 0 := Finset.disjoint_left.1 (hB_disj (by decide)) hu
        simp [g, hnotD, h0, hu]
      · have h0 : u ∉ B 0 := Finset.disjoint_left.1 (hB_disj (by decide)) hu
        have h1 : u ∉ B 1 := Finset.disjoint_left.1 (hB_disj (by decide)) hu
        simp [g, hnotD, h0, h1, hu]
      · have h0 : u ∉ B 0 := Finset.disjoint_left.1 (hB_disj (by decide)) hu
        have h1 : u ∉ B 1 := Finset.disjoint_left.1 (hB_disj (by decide)) hu
        have h2 : u ∉ B 2 := Finset.disjoint_left.1 (hB_disj (by decide)) hu
        simp [g, hnotD, h0, h1, h2, hu]
      · have h0 : u ∉ B 0 := Finset.disjoint_left.1 (hB_disj (by decide)) hu
        have h1 : u ∉ B 1 := Finset.disjoint_left.1 (hB_disj (by decide)) hu
        have h2 : u ∉ B 2 := Finset.disjoint_left.1 (hB_disj (by decide)) hu
        have h3 : u ∉ B 3 := Finset.disjoint_left.1 (hB_disj (by decide)) hu
        simp [g, hnotD, h0, h1, h2, h3]
    apply hnoC5 y
    refine ⟨g, fun u v huy hvy huv => ?_⟩
    rcases hmem_B_or_D u with ⟨ku, hku⟩ | huD
    · rcases hmem_B_or_D v with ⟨kv, hkv⟩ | hvD
      · rw [hg_B ku hku, hg_B kv hkv]
        exact (hB_adj hku hkv huv).imp Eq.symm Eq.symm
      · rw [hg_B ku hku]
        have hgv : g v = (hex_col v hvD).choose := dif_pos hvD
        rw [hgv]
        rcases (hex_col v hvD).choose_spec ku u hku huv.symm with h | h
        · left; rw [h]; exact sub_add_cancel _ _
        · right; exact h.symm
    · rcases hmem_B_or_D v with ⟨kv, hkv⟩ | hvD
      · rw [hg_B kv hkv]
        have hgu : g u = (hex_col u huD).choose := dif_pos huD
        rw [hgu]
        rcases (hex_col u huD).choose_spec kv v hkv huv with h | h
        · right; rw [h]; exact sub_add_cancel _ _
        · left; exact h.symm
      · exact (hy u huD v hvD huy hvy huv).elim


/- ## Step 4: Maximum degree ≥ 13 cuts (Δ ≤ 12) -/

lemma bad24_eq_twice_card (H : SimpleGraph (Fin 24)) (c : Fin 24 → Bool) :
    bad24 H c = 2 * (H.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, c x = c y)).card := by
  let M : SimpleGraph (Fin 24) :=
    { Adj := fun u v => H.Adj u v ∧ c u = c v
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun v h => H.loopless.irrefl v h.1⟩ }
  have hM : M.edgeFinset = H.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, c x = c y) := by
    ext e
    induction e using Sym2.ind with
    | h u v =>
      simp only [mem_edgeFinset, mem_filter, Sym2.mem_iff]
      constructor
      · intro h
        refine ⟨h.1, ?_⟩
        rintro x (rfl | rfl) y (rfl | rfl)
        · rfl
        · exact h.2
        · exact h.2.symm
        · rfl
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2 u (Or.inl rfl) v (Or.inr rfl)⟩
  rw [← hM, ← OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum M]
  rfl

lemma maxDeg14_cut24 (H : SimpleGraph (Fin 24)) (tri : H.CliqueFree 3)
    (v : Fin 24) (hv : 14 ≤ H.degree v) :
    ∃ c : Fin 24 → Bool, bad24 H c ≤ 40 := by
  let c : Fin 24 → Bool := fun u => decide (u ∈ H.neighborFinset v)
  refine ⟨c, ?_⟩
  rw [bad24_eq_twice_card]
  set W := (insert v (H.neighborFinset v))ᶜ with hWdef
  have hsub : H.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, c x = c y)
      ⊆ H.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W) := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [mem_filter, mem_edgeFinset] at he ⊢
      have hcxy : c x = c y := he.2 x (Sym2.mem_mk_left x y) y (Sym2.mem_mk_right x y)
      refine ⟨he.1, fun z hz => ?_⟩
      have hxN : x ∉ H.neighborFinset v := by
        intro hx
        have hy : y ∈ H.neighborFinset v := by
          dsimp [c] at hcxy
          rw [decide_eq_true hx] at hcxy
          exact of_decide_eq_true hcxy.symm
        rw [mem_neighborFinset] at hx hy
        exact tf24 tri hx hy he.1
      have hyN : y ∉ H.neighborFinset v := by
        intro hy
        dsimp [c] at hcxy
        rw [decide_eq_true hy] at hcxy
        exact hxN (of_decide_eq_true hcxy)
      have hxv : x ≠ v := by rintro rfl; exact hyN ((mem_neighborFinset _ _ _).2 he.1)
      have hyv : y ≠ v := by rintro rfl; exact hxN ((mem_neighborFinset _ _ _).2 he.1.symm)
      rw [Sym2.mem_iff] at hz
      rw [hWdef, mem_compl, mem_insert, not_or]
      rcases hz with rfl | rfl
      · exact ⟨hxv, hxN⟩
      · exact ⟨hyv, hyN⟩
  have hWcard : W.card ≤ 9 := by
    rw [hWdef, card_compl, Fintype.card_fin, card_insert_of_notMem (by simp),
      card_neighborFinset_eq_degree]
    omega
  have hmap : H.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W)
      ⊆ (H.induce (W : Set (Fin 24))).edgeFinset.map
        ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [mem_filter, mem_edgeFinset] at he
      have hx : x ∈ W := he.2 x (Sym2.mem_mk_left x y)
      have hy : y ∈ W := he.2 y (Sym2.mem_mk_right x y)
      rw [mem_map]
      exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), mem_edgeFinset.2 he.1, by simp⟩
  have hcf : (H.induce (W : Set (Fin 24))).CliqueFree 3 :=
    tri.comap (Embedding.induce _).isContained
  have hT := CliqueFree.card_edgeFinset_le (r := 2) hcf
  dsimp only at hT
  have hc : Fintype.card ↑(↑W : Set (Fin 24)) = W.card := by simp
  rw [hc] at hT
  have hbound : ∀ n : ℕ, n ≤ 9 →
      (n ^ 2 - (n % 2) ^ 2) * (2 - 1) / (2 * 2) + (n % 2).choose 2 ≤ 20 := by
    intro n hn; interval_cases n <;> decide
  have h1 := card_le_card hsub
  have h2 := card_le_card hmap
  rw [card_map] at h2
  have h3 := hbound _ hWcard
  omega

lemma bipartite_of_tf_fin10_ge22 (K : SimpleGraph (Fin 10)) (tri : K.CliqueFree 3)
    (he : 22 ≤ K.edgeFinset.card) : K.IsBipartite := by
  have tf : ∀ {a b c : Fin 10}, K.Adj a b → K.Adj a c → K.Adj b c → False :=
    fun h1 h2 h3 => tri _ (is3Clique_triple_iff.2 ⟨h1, h2, h3⟩)
  obtain ⟨u, -, humax⟩ := exists_max_image (univ : Finset (Fin 10)) (fun v => K.degree v) univ_nonempty
  let A := K.neighborFinset u
  let B := Aᶜ
  have hAcard : A.card = K.degree u := K.card_neighborFinset_eq_degree u
  have hBcard : B.card + A.card = 10 := by
    rw [card_compl, Fintype.card_fin]
    have := K.degree_lt_card_verts u; simp at this; omega
  have huB : u ∈ B := by simp [B, A]
  have hΔ5 : 5 ≤ K.degree u := by
    have hsum : ∑ v : Fin 10, K.degree v ≤ ∑ _v : Fin 10, K.degree u :=
      sum_le_sum (fun v _ => humax v (mem_univ v))
    rw [K.sum_degrees_eq_twice_card_edges, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  have hA_indep : ∀ a ∈ A, ∀ b ∈ A, ¬ K.Adj a b := fun a ha b hb hab =>
    tf ((mem_neighborFinset _ _ _).1 ha) ((mem_neighborFinset _ _ _).1 hb) hab
  let dA (v : Fin 10) : ℕ := (A.filter (K.Adj v)).card
  have hdA_le (v : Fin 10) : dA v ≤ A.card := card_le_card (filter_subset _ _)
  have hdA_adj {x y : Fin 10} (hxy : K.Adj x y) : dA x + dA y ≤ A.card := by
    have hdis : Disjoint (A.filter (K.Adj x)) (A.filter (K.Adj y)) := by
      rw [Finset.disjoint_left]; intro a hax hay
      exact tf hxy (mem_filter.1 hax).2 (mem_filter.1 hay).2
    rw [← card_union_of_disjoint hdis]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hedge_decomp : 2 * K.edgeFinset.card =
      2 * (∑ v ∈ B, dA v) + ∑ x ∈ B, ∑ y ∈ B, if K.Adj x y then (1 : ℕ) else 0 := by
    rw [← OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum K]
    have hAB_union : A ∪ B = univ := union_compl A
    have hAB_disj : Disjoint A B := disjoint_compl_right
    have hAA : ∑ x ∈ A, ∑ y ∈ A, (if K.Adj x y then (1 : ℕ) else 0) = 0 :=
      sum_eq_zero fun x hx => sum_eq_zero fun y hy => if_neg (hA_indep x hx y hy)
    have hBA : ∑ x ∈ B, ∑ y ∈ A, (if K.Adj x y then (1 : ℕ) else 0) = ∑ x ∈ B, dA x := by
      apply sum_congr rfl; intro x _; simp only [dA, card_filter]
    have hAB : ∑ x ∈ A, ∑ y ∈ B, (if K.Adj x y then (1 : ℕ) else 0) = ∑ x ∈ B, dA x := by
      rw [sum_comm, ← hBA]
      apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; simp [K.adj_comm y x]
    calc (∑ x : Fin 10, ∑ y : Fin 10, if K.Adj x y then (1 : ℕ) else 0)
        = ∑ x ∈ A ∪ B, ∑ y ∈ A ∪ B, if K.Adj x y then (1 : ℕ) else 0 := by rw [hAB_union]
      _ = (∑ x ∈ A, ∑ y ∈ A, if K.Adj x y then (1 : ℕ) else 0) +
          (∑ x ∈ A, ∑ y ∈ B, if K.Adj x y then (1 : ℕ) else 0) +
          (∑ x ∈ B, ∑ y ∈ A, if K.Adj x y then (1 : ℕ) else 0) +
          (∑ x ∈ B, ∑ y ∈ B, if K.Adj x y then (1 : ℕ) else 0) := by
          rw [sum_union hAB_disj]
          simp_rw [sum_union hAB_disj]
          rw [sum_add_distrib, sum_add_distrib]; omega
      _ = _ := by rw [hAA, hAB, hBA]; omega
  -- Helper: if some v0 ∈ B has dA v0 = 0 and B \ {v0} is independent, then K is bipartite!
  have hbip_one : ∀ v0 : Fin 10, dA v0 = 0 →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ v0 → b ≠ v0 → ¬ K.Adj a b) → K.IsBipartite := by
    intro v0 hv0 hind
    refine ⟨SimpleGraph.Coloring.mk (fun v => if v ∈ A ∨ v = v0 then 0 else 1) ?_⟩
    intro a b hab heq
    have hv0A : ∀ t ∈ A, ¬ K.Adj v0 t := fun t ht hvt => by
      have : 0 < dA v0 := card_pos.2 ⟨t, mem_filter.2 ⟨ht, hvt⟩⟩
      omega
    by_cases ha : a ∈ A ∨ a = v0 <;> by_cases hb : b ∈ A ∨ b = v0
    · rcases ha with ha | rfl <;> rcases hb with hb | rfl
      · exact hA_indep a ha b hb hab
      · exact hv0A a ha hab.symm
      · exact hv0A b hb hab
      · exact K.loopless.irrefl _ hab
    · simp [ha, hb] at heq
    · simp [ha, hb] at heq
    · push_neg at ha hb
      exact hind a (mem_compl.2 ha.1) b (mem_compl.2 hb.1) ha.2 hb.2 hab
  by_cases hBindep : ∀ x ∈ B, ∀ y ∈ B, ¬ K.Adj x y
  · refine ⟨SimpleGraph.Coloring.mk (fun v => if v ∈ A then 0 else 1) ?_⟩
    intro x y hxy heq
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · exact hA_indep x hx y hy hxy
    · simp [hx, hy] at heq
    · simp [hx, hy] at heq
    · exact hBindep x (mem_compl.2 hx) y (mem_compl.2 hy) hxy
  · push_neg at hBindep
    obtain ⟨x, hxB, y, hyB, hxy⟩ := hBindep
    have hxu : x ≠ u := by rintro rfl; exact (mem_compl.1 hyB) ((mem_neighborFinset _ _ _).2 hxy)
    have hyu : y ≠ u := by rintro rfl; exact (mem_compl.1 hxB) ((mem_neighborFinset _ _ _).2 hxy.symm)
    have hu_iso : ∀ z ∈ B, ¬ K.Adj u z := fun z hz huz => (mem_compl.1 hz) ((mem_neighborFinset _ _ _).2 huz)
    let B' := B.erase u
    have hB'card : B'.card + A.card = 9 := by
      have hBpos : 0 < B.card := card_pos.2 ⟨u, huB⟩
      rw [card_erase_of_mem huB]; omega
    have hBB_eq : (∑ a ∈ B, ∑ b ∈ B, if K.Adj a b then (1 : ℕ) else 0) =
        ∑ a ∈ B', ∑ b ∈ B', if K.Adj a b then (1 : ℕ) else 0 := by
      have h1 := OMA.R_Erdos23_erdos_23_variants_n5_R3.erase_total B huB
        (fun a b => if K.Adj a b then (1 : ℕ) else 0)
        (fun a b => by simp [K.adj_comm a b]) (by simp)
      have h0 : ∑ b ∈ B', (if K.Adj u b then (1 : ℕ) else 0) = 0 :=
        sum_eq_zero fun b hb => if_neg (hu_iso b (mem_erase.1 hb).2)
      rw [h0] at h1; exact h1
    by_cases hΔ6 : 6 ≤ K.degree u
    · have hB'le3 : B'.card ≤ 3 := by omega
      have hB'edges : (∑ a ∈ B', ∑ b ∈ B', if K.Adj a b then (1 : ℕ) else 0) ≤ 4 := by
        by_contra! hgt
        have h3 : B'.card = 3 := by
          by_contra hne
          have hle2 : B'.card ≤ 2 := by omega
          have hbound : ∑ a ∈ B', ∑ b ∈ B', (if K.Adj a b then (1 : ℕ) else 0) ≤ B'.card * B'.card := by
            calc _ ≤ ∑ _a ∈ B', ∑ _b ∈ B', (1 : ℕ) :=
                  sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split_ifs <;> omega
              _ = B'.card * B'.card := by simp
          nlinarith
        obtain ⟨a, b, c, hab, hac, hbc, hB'eq⟩ := Finset.card_eq_three.1 h3
        rw [hB'eq] at hgt
        have ha_n : a ∉ ({b, c} : Finset (Fin 10)) := by simp [hab, hac]
        have hb_n : b ∉ ({c} : Finset (Fin 10)) := by simp [hbc]
        simp only [sum_insert ha_n, sum_insert hb_n, sum_singleton,
          K.loopless.irrefl, ↓reduceIte, add_zero, zero_add] at hgt
        by_cases h1 : K.Adj a b <;> by_cases h2 : K.Adj a c <;> by_cases h3' : K.Adj b c
        · exact tf h1 h2 h3'
        all_goals
          simp only [K.adj_comm b a, K.adj_comm c a, K.adj_comm c b, h1, h2, h3', ↓reduceIte] at hgt
          omega
      have hxy_ne : x ≠ y := hxy.ne
      have hsub : ({x, y} : Finset (Fin 10)) ⊆ B := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      have hsplit : ∑ v ∈ B, dA v = dA x + dA y + ∑ v ∈ B \ {x, y}, dA v := by
        rw [← sum_sdiff hsub, sum_pair hxy_ne]; omega
      have hcs := card_sdiff_add_card_eq_card hsub
      rw [card_pair hxy_ne] at hcs
      have hxyA := hdA_adj hxy
      have hrest : ∑ v ∈ B \ {x, y}, dA v ≤ (B \ {x, y}).card * A.card := by
        calc _ ≤ ∑ _v ∈ B \ {x, y}, A.card := sum_le_sum fun v _ => hdA_le v
          _ = (B \ {x, y}).card * A.card := by simp
      by_cases hΔ7 : 7 ≤ K.degree u
      · have hle1 : (B \ {x, y}).card ≤ 1 := by omega
        have h1 : (B \ {x, y}).card * A.card ≤ 1 * A.card := Nat.mul_le_mul_right _ hle1
        have hA_le9 : A.card ≤ 9 := by omega
        omega
      · have hle2 : (B \ {x, y}).card ≤ 2 := by omega
        have h2 : (B \ {x, y}).card * A.card ≤ 2 * A.card := Nat.mul_le_mul_right _ hle2
        have hA6 : A.card = 6 := by omega
        omega
    · -- Δ = 5! A.card = 5, B.card = 5, B'.card = 4!
      have hA5 : A.card = 5 := by omega
      have hB'4 : B'.card = 4 := by omega
      have hxB' : x ∈ B' := mem_erase.2 ⟨hxu, hxB⟩
      have hyB' : y ∈ B' := mem_erase.2 ⟨hyu, hyB⟩
      have hxy_ne : x ≠ y := hxy.ne
      have hrest2 : (B' \ {x, y}).card = 2 := by
        have hsub : ({x, y} : Finset (Fin 10)) ⊆ B' := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
        have hcs := card_sdiff_add_card_eq_card hsub
        rw [card_pair hxy_ne] at hcs; omega
      obtain ⟨z, w, hzw_ne, hrest_eq⟩ := Finset.card_eq_two.1 hrest2
      have hz_mem : z ∈ B' \ {x, y} := by rw [hrest_eq]; simp
      have hw_mem : w ∈ B' \ {x, y} := by rw [hrest_eq]; simp
      have hzB' : z ∈ B' := (mem_sdiff.1 hz_mem).1
      have hwB' : w ∈ B' := (mem_sdiff.1 hw_mem).1
      have hzx : z ≠ x := fun h => (mem_sdiff.1 hz_mem).2 (by simp [h])
      have hzy : z ≠ y := fun h => (mem_sdiff.1 hz_mem).2 (by simp [h])
      have hwx : w ≠ x := fun h => (mem_sdiff.1 hw_mem).2 (by simp [h])
      have hwy : w ≠ y := fun h => (mem_sdiff.1 hw_mem).2 (by simp [h])
      have hzu : z ≠ u := (mem_erase.1 hzB').1
      have hwu : w ≠ u := (mem_erase.1 hwB').1
      have hB'_eq : B' = {x, y, z, w} := by
        ext t
        simp only [mem_insert, mem_singleton]
        constructor
        · intro ht
          by_cases h1 : t = x
          · exact Or.inl h1
          · by_cases h2 : t = y
            · exact Or.inr (Or.inl h2)
            · have : t ∈ B' \ {x, y} := mem_sdiff.2 ⟨ht, by simp [h1, h2]⟩
              rw [hrest_eq, mem_insert, mem_singleton] at this
              tauto
        · rintro (rfl | rfl | rfl | rfl) <;> assumption
      have hB_eq : B = {u, x, y, z, w} := by
        rw [← insert_erase huB]; change insert u B' = _; rw [hB'_eq]
      have hu_n : u ∉ ({x, y, z, w} : Finset (Fin 10)) := by simp [hxu.symm, hyu.symm, hzu.symm, hwu.symm]
      have hx_n : x ∉ ({y, z, w} : Finset (Fin 10)) := by simp [hxy_ne, hzx.symm, hwx.symm]
      have hy_n : y ∉ ({z, w} : Finset (Fin 10)) := by simp [hzy.symm, hwy.symm]
      have hz_n : z ∉ ({w} : Finset (Fin 10)) := by simp [hzw_ne]
      have hsum_dA_eq : ∑ v ∈ B, dA v = dA u + dA x + dA y + dA z + dA w := by
        rw [hB_eq, sum_insert hu_n, sum_insert hx_n, sum_insert hy_n, sum_insert hz_n, sum_singleton]
        omega
      have hBB'_eq : (∑ a ∈ B', ∑ b ∈ B', if K.Adj a b then (1 : ℕ) else 0) =
          2 * ((if K.Adj x y then 1 else 0) + (if K.Adj x z then 1 else 0) +
               (if K.Adj x w then 1 else 0) + (if K.Adj y z then 1 else 0) +
               (if K.Adj y w then 1 else 0) + (if K.Adj z w then 1 else 0)) := by
        rw [hB'_eq]
        simp only [sum_insert hx_n, sum_insert hy_n, sum_insert hz_n, sum_singleton,
          K.loopless.irrefl, ↓reduceIte]
        simp only [K.adj_comm y x, K.adj_comm z x, K.adj_comm w x,
          K.adj_comm z y, K.adj_comm w y, K.adj_comm w z]
        omega
      have hdu : dA u ≤ 5 := by have := hdA_le u; omega
      have hdx : dA x ≤ 5 := by have := hdA_le x; omega
      have hdy : dA y ≤ 5 := by have := hdA_le y; omega
      have hdz : dA z ≤ 5 := by have := hdA_le z; omega
      have hdw : dA w ≤ 5 := by have := hdA_le w; omega
      have hxyA : dA x + dA y ≤ 5 := by have := hdA_adj hxy; omega
      have hno1 : ¬ (K.Adj x z ∧ K.Adj y z) := fun h => tf hxy h.1 h.2
      have hno2 : ¬ (K.Adj x w ∧ K.Adj y w) := fun h => tf hxy h.1 h.2
      have hz_deg : (if K.Adj x z then 1 else 0) + (if K.Adj y z then 1 else 0) ≤ 1 := by
        by_cases h1 : K.Adj x z <;> by_cases h2 : K.Adj y z
        · exact (hno1 ⟨h1, h2⟩).elim
        all_goals simp [h1, h2]
      have hw_deg : (if K.Adj x w then 1 else 0) + (if K.Adj y w then 1 else 0) ≤ 1 := by
        by_cases h1 : K.Adj x w <;> by_cases h2 : K.Adj y w
        · exact (hno2 ⟨h1, h2⟩).elim
        all_goals simp [h1, h2]
      -- Helper for when one of x, y has no edges to {z, w} and ¬ z ~ w
      have hstar_x : ¬ K.Adj y z → ¬ K.Adj y w → ¬ K.Adj z w → K.IsBipartite := by
        intro hyz hyw hzw
        by_cases hdx0 : dA x = 0
        · apply hbip_one x hdx0
          intro a ha b hb hax hbx hab
          rw [hB_eq] at ha hb
          simp only [mem_insert, mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl | rfl | rfl
          · exact hu_iso b (by rw [hB_eq]; simp [hb]) hab
          · exact hax rfl
          · rcases hb with rfl | rfl | rfl | rfl | rfl
            · exact hu_iso _ hyB hab.symm
            · exact hbx rfl
            · exact K.loopless.irrefl _ hab
            · exact hyz hab
            · exact hyw hab
          · rcases hb with rfl | rfl | rfl | rfl | rfl
            · exact hu_iso _ (mem_erase.1 hzB').2 hab.symm
            · exact hbx rfl
            · exact hyz hab.symm
            · exact K.loopless.irrefl _ hab
            · exact hzw hab
          · rcases hb with rfl | rfl | rfl | rfl | rfl
            · exact hu_iso _ (mem_erase.1 hwB').2 hab.symm
            · exact hbx rfl
            · exact hyw hab.symm
            · exact hzw hab.symm
            · exact K.loopless.irrefl _ hab
        · have hxz_le : dA z + (if K.Adj x z then dA x else 0) ≤ 5 := by
            by_cases h : K.Adj x z
            · have := hdA_adj h; simp [h]; omega
            · simp [h]; omega
          have hxw_le : dA w + (if K.Adj x w then dA x else 0) ≤ 5 := by
            by_cases h : K.Adj x w
            · have := hdA_adj h; simp [h]; omega
            · simp [h]; omega
          simp only [hxy, hyz, hyw, hzw, ↓reduceIte] at hBB'_eq
          by_cases h1 : K.Adj x z <;> by_cases h2 : K.Adj x w <;>
            simp only [h1, h2, ↓reduceIte] at hxz_le hxw_le hBB'_eq <;> omega
      have hstar_y : ¬ K.Adj x z → ¬ K.Adj x w → ¬ K.Adj z w → K.IsBipartite := by
        intro hxz hxw hzw
        by_cases hdy0 : dA y = 0
        · apply hbip_one y hdy0
          intro a ha b hb hay hby hab
          rw [hB_eq] at ha hb
          simp only [mem_insert, mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl | rfl | rfl
          · exact hu_iso b (by rw [hB_eq]; simp [hb]) hab
          · rcases hb with rfl | rfl | rfl | rfl | rfl
            · exact hu_iso _ hxB hab.symm
            · exact K.loopless.irrefl _ hab
            · exact hby rfl
            · exact hxz hab
            · exact hxw hab
          · exact hay rfl
          · rcases hb with rfl | rfl | rfl | rfl | rfl
            · exact hu_iso _ (mem_erase.1 hzB').2 hab.symm
            · exact hxz hab.symm
            · exact hby rfl
            · exact K.loopless.irrefl _ hab
            · exact hzw hab
          · rcases hb with rfl | rfl | rfl | rfl | rfl
            · exact hu_iso _ (mem_erase.1 hwB').2 hab.symm
            · exact hxw hab.symm
            · exact hby rfl
            · exact hzw hab.symm
            · exact K.loopless.irrefl _ hab
        · have hyz_le : dA z + (if K.Adj y z then dA y else 0) ≤ 5 := by
            by_cases h : K.Adj y z
            · have := hdA_adj h; simp [h]; omega
            · simp [h]; omega
          have hyw_le : dA w + (if K.Adj y w then dA y else 0) ≤ 5 := by
            by_cases h : K.Adj y w
            · have := hdA_adj h; simp [h]; omega
            · simp [h]; omega
          simp only [hxy, hxz, hxw, hzw, ↓reduceIte] at hBB'_eq
          by_cases h1 : K.Adj y z <;> by_cases h2 : K.Adj y w <;>
            simp only [h1, h2, ↓reduceIte] at hyz_le hyw_le hBB'_eq <;> omega
      by_cases hzw : K.Adj z w
      · have hzwA : dA z + dA w ≤ 5 := by have := hdA_adj hzw; omega
        simp only [hxy, hzw, ↓reduceIte] at hBB'_eq
        omega
      · by_cases hxz : K.Adj x z
        · have hyz : ¬ K.Adj y z := fun h => hno1 ⟨hxz, h⟩
          by_cases hyw : K.Adj y w
          · have hxzA : dA x + dA z ≤ 5 := by have := hdA_adj hxz; omega
            have hywA : dA y + dA w ≤ 5 := by have := hdA_adj hyw; omega
            simp only [hxy, hzw, ↓reduceIte] at hBB'_eq
            omega
          · exact hstar_x hyz hyw hzw
        · by_cases hxw : K.Adj x w
          · have hyw : ¬ K.Adj y w := fun h => hno2 ⟨hxw, h⟩
            by_cases hyz : K.Adj y z
            · have hxwA : dA x + dA w ≤ 5 := by have := hdA_adj hxw; omega
              have hyzA : dA y + dA z ≤ 5 := by have := hdA_adj hyz; omega
              simp only [hxy, hzw, ↓reduceIte] at hBB'_eq
              omega
            · exact hstar_x hyz hyw hzw
          · exact hstar_y hxz hxw hzw

theorem maxDeg13_cut24 (H : SimpleGraph (Fin 24)) (tri : H.CliqueFree 3)
    (v : Fin 24) (hv : H.degree v = 13) :
    ∃ c : Fin 24 → Bool, bad24 H c ≤ 42 := by
  let Nv := H.neighborFinset v
  let W := (insert v Nv)ᶜ
  have hNv_card : Nv.card = 13 := by rw [card_neighborFinset_eq_degree]; exact hv
  have hW_card : W.card = 10 := by
    rw [card_compl, Fintype.card_fin, card_insert_of_notMem (by simp [Nv]), hNv_card]
  let c_nbhd : Fin 24 → Bool := fun u => decide (u ∈ Nv)
  have hnbhd_sub : H.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, c_nbhd x = c_nbhd y)
      ⊆ H.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W) := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [mem_filter, mem_edgeFinset] at he ⊢
      have hcxy : c_nbhd x = c_nbhd y := he.2 x (Sym2.mem_mk_left x y) y (Sym2.mem_mk_right x y)
      refine ⟨he.1, fun z hz => ?_⟩
      have hxN : x ∉ Nv := fun hx => by
        have hy : y ∈ Nv := of_decide_eq_true (by dsimp [c_nbhd] at hcxy; rw [decide_eq_true hx] at hcxy; exact hcxy.symm)
        exact tf24 tri ((mem_neighborFinset _ _ _).1 hx) ((mem_neighborFinset _ _ _).1 hy) he.1
      have hyN : y ∉ Nv := fun hy => by
        have hx : x ∈ Nv := of_decide_eq_true (by dsimp [c_nbhd] at hcxy; rw [decide_eq_true hy] at hcxy; exact hcxy)
        exact hxN hx
      have hxv : x ≠ v := by rintro rfl; exact hyN ((mem_neighborFinset _ _ _).2 he.1)
      have hyv : y ≠ v := by rintro rfl; exact hxN ((mem_neighborFinset _ _ _).2 he.1.symm)
      rw [Sym2.mem_iff] at hz
      rw [mem_compl, mem_insert, not_or]
      rcases hz with rfl | rfl
      · exact ⟨hxv, hxN⟩
      · exact ⟨hyv, hyN⟩
  by_cases hW_small : (H.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W)).card ≤ 21
  · refine ⟨c_nbhd, ?_⟩
    rw [bad24_eq_twice_card]
    have h1 := card_le_card hnbhd_sub
    omega
  · have hcardW_type : Fintype.card W = 10 := by simpa using hW_card
    let eW : Fin 10 ≃ W := (Fintype.equivFinOfCardEq hcardW_type).symm
    let incW : Fin 10 ↪ Fin 24 := eW.toEmbedding.trans (Function.Embedding.subtype (fun u => u ∈ W))
    let K : SimpleGraph (Fin 10) := H.comap incW
    have hKcf : K.CliqueFree 3 := tri.comap (Embedding.comap incW H).isContained
    have hKe : 22 ≤ K.edgeFinset.card := by
      have hmap : H.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W) ⊆
          K.edgeFinset.map ⟨Sym2.map incW, Sym2.map.injective incW.injective⟩ := by
        intro e he
        induction e using Sym2.ind with
        | h x y =>
          rw [mem_filter, mem_edgeFinset] at he
          have hxW : x ∈ W := he.2 x (Sym2.mem_mk_left x y)
          have hyW : y ∈ W := he.2 y (Sym2.mem_mk_right x y)
          rw [mem_map]
          refine ⟨s(eW.symm ⟨x, hxW⟩, eW.symm ⟨y, hyW⟩), mem_edgeFinset.2 ?_, ?_⟩
          · show H.Adj (incW (eW.symm ⟨x, hxW⟩)) (incW (eW.symm ⟨y, hyW⟩))
            simp [incW, H.mem_edgeSet.1 he.1]
          · simp [incW]
      have hle := card_le_card hmap
      rw [card_map] at hle
      omega
    obtain ⟨col⟩ := bipartite_of_tf_fin10_ge22 K hKcf hKe
    let L : Finset (Fin 24) := W.filter (fun u => ∃ hu : u ∈ W, col (eW.symm ⟨u, hu⟩) = 0)
    let R : Finset (Fin 24) := W \ L
    have hLsub : L ⊆ W := filter_subset _ _
    have hRsub : R ⊆ W := sdiff_subset
    have hLR_disj : Disjoint L R := disjoint_sdiff
    have hLR_union : L ∪ R = W := union_sdiff_of_subset hLsub
    have hLR_card : L.card + R.card = 10 := by
      rw [← card_union_of_disjoint hLR_disj, hLR_union, hW_card]
    have hL_indep : ∀ a ∈ L, ∀ b ∈ L, ¬ H.Adj a b := by
      intro a ha b hb hab
      obtain ⟨haW, _, ha0⟩ := mem_filter.1 ha
      obtain ⟨hbW, _, hb0⟩ := mem_filter.1 hb
      have hKadj : K.Adj (eW.symm ⟨a, haW⟩) (eW.symm ⟨b, hbW⟩) := by
        show H.Adj (incW (eW.symm ⟨a, haW⟩)) (incW (eW.symm ⟨b, hbW⟩))
        simp [incW, hab]
      exact col.valid hKadj (ha0.trans hb0.symm)
    have hR_indep : ∀ a ∈ R, ∀ b ∈ R, ¬ H.Adj a b := by
      intro a ha b hb hab
      have haW : a ∈ W := (mem_sdiff.1 ha).1
      have hbW : b ∈ W := (mem_sdiff.1 hb).1
      have ha1 : col (eW.symm ⟨a, haW⟩) = 1 := by
        have hna : a ∉ L := (mem_sdiff.1 ha).2
        have hne0 : col (eW.symm ⟨a, haW⟩) ≠ 0 := fun h0 => hna (mem_filter.2 ⟨haW, haW, h0⟩)
        have hlt : (col (eW.symm ⟨a, haW⟩)).val < 2 := (col _).isLt
        have hv0 : (col (eW.symm ⟨a, haW⟩)).val ≠ 0 := fun h0 => hne0 (Fin.ext h0)
        exact Fin.ext (by change (col _).val = 1; omega)
      have hb1 : col (eW.symm ⟨b, hbW⟩) = 1 := by
        have hnb : b ∉ L := (mem_sdiff.1 hb).2
        have hne0 : col (eW.symm ⟨b, hbW⟩) ≠ 0 := fun h0 => hnb (mem_filter.2 ⟨hbW, hbW, h0⟩)
        have hlt : (col (eW.symm ⟨b, hbW⟩)).val < 2 := (col _).isLt
        have hv0 : (col (eW.symm ⟨b, hbW⟩)).val ≠ 0 := fun h0 => hne0 (Fin.ext h0)
        exact Fin.ext (by change (col _).val = 1; omega)
      have hKadj : K.Adj (eW.symm ⟨a, haW⟩) (eW.symm ⟨b, hbW⟩) := by
        show H.Adj (incW (eW.symm ⟨a, haW⟩)) (incW (eW.symm ⟨b, hbW⟩))
        simp [incW, hab]
      exact col.valid hKadj (ha1.trans hb1.symm)
    have hLR_sum : 22 ≤ ∑ a ∈ L, ∑ b ∈ R, if H.Adj a b then (1 : ℕ) else 0 := by
      have hKsum := OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum K
      have hWsum : (∑ a ∈ W, ∑ b ∈ W, if H.Adj a b then (1 : ℕ) else 0) = 2 * K.edgeFinset.card := by
        rw [← hKsum]
        rw [← sum_coe_sort W (fun a => ∑ b ∈ W, if H.Adj a b then (1 : ℕ) else 0)]
        rw [← Equiv.sum_comp eW (fun a : W => ∑ b ∈ W, if H.Adj a.val b then (1 : ℕ) else 0)]
        apply sum_congr rfl; intro i _
        rw [← sum_coe_sort W (fun b => if H.Adj (eW i).val b then (1 : ℕ) else 0)]
        rw [← Equiv.sum_comp eW (fun b : W => if H.Adj (eW i).val b.val then (1 : ℕ) else 0)]
        rfl
      have hLL : (∑ a ∈ L, ∑ b ∈ L, if H.Adj a b then (1 : ℕ) else 0) = 0 :=
        sum_eq_zero fun a ha => sum_eq_zero fun b hb => if_neg (hL_indep a ha b hb)
      have hRR : (∑ a ∈ R, ∑ b ∈ R, if H.Adj a b then (1 : ℕ) else 0) = 0 :=
        sum_eq_zero fun a ha => sum_eq_zero fun b hb => if_neg (hR_indep a ha b hb)
      have hRL : (∑ b ∈ R, ∑ a ∈ L, if H.Adj b a then (1 : ℕ) else 0) =
          ∑ a ∈ L, ∑ b ∈ R, if H.Adj a b then (1 : ℕ) else 0 := by
        rw [sum_comm]
        apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; simp [H.adj_comm b a]
      have hsplit : (∑ a ∈ W, ∑ b ∈ W, if H.Adj a b then (1 : ℕ) else 0) =
          2 * ∑ a ∈ L, ∑ b ∈ R, if H.Adj a b then (1 : ℕ) else 0 := by
        rw [← hLR_union, sum_union hLR_disj]
        simp_rw [sum_union hLR_disj]
        rw [sum_add_distrib, sum_add_distrib, hLL, hRR, hRL]; omega
      omega
    have hLR_prod : L.card * R.card ≤ 25 := by
      have : L.card ≤ 10 := by omega
      have hR : R.card = 10 - L.card := by omega
      rw [hR]; interval_cases L.card <;> decide
    have hmin_le1 : ∀ u ∈ Nv,
        min (L.filter (H.Adj u)).card (R.filter (H.Adj u)).card ≤ 1 := by
      intro u _
      let AL := L.filter (H.Adj u)
      let BR := R.filter (H.Adj u)
      have hnon : ∀ a ∈ AL, ∀ b ∈ BR, ¬ H.Adj a b := fun a ha b hb hab =>
        tf24 tri (mem_filter.1 ha).2 (mem_filter.1 hb).2 hab
      have hmiss : (∑ a ∈ L, ∑ b ∈ R, if a ∈ AL ∧ b ∈ BR then (1 : ℕ) else 0) +
          (∑ a ∈ L, ∑ b ∈ R, if H.Adj a b then (1 : ℕ) else 0) ≤ L.card * R.card := by
        calc _ = ∑ a ∈ L, ∑ b ∈ R, ((if a ∈ AL ∧ b ∈ BR then (1 : ℕ) else 0) +
              (if H.Adj a b then 1 else 0)) := by simp only [sum_add_distrib]
          _ ≤ ∑ _a ∈ L, ∑ _b ∈ R, (1 : ℕ) := by
              apply sum_le_sum; intro a _; apply sum_le_sum; intro b _
              by_cases h1 : a ∈ AL ∧ b ∈ BR
              · simp [h1, hnon a h1.1 b h1.2]
              · simp [h1]; split_ifs <;> omega
          _ = L.card * R.card := by simp
      have hprod : (∑ a ∈ L, ∑ b ∈ R, if a ∈ AL ∧ b ∈ BR then (1 : ℕ) else 0) = AL.card * BR.card := by
        have h1 : ∀ a ∈ L, (∑ b ∈ R, if a ∈ AL ∧ b ∈ BR then (1 : ℕ) else 0) =
            if a ∈ AL then BR.card else 0 := by
          intro a _
          by_cases ha : a ∈ AL
          · simp only [ha, true_and, ↓reduceIte, BR, card_filter]
            apply sum_congr rfl; intro b hb; simp [BR, hb]
          · simp only [ha, false_and, ↓reduceIte, sum_const_zero]
        rw [sum_congr rfl h1, ← sum_filter, sum_const, smul_eq_mul]
        have hfeq : L.filter (fun a => a ∈ AL) = AL := by ext a; simp [AL]
        rw [hfeq]
      have hle3 : AL.card * BR.card ≤ 3 := by omega
      by_contra! hgt
      have ha2 : 2 ≤ AL.card := by dsimp only [AL]; omega
      have hb2 : 2 ≤ BR.card := by dsimp only [BR]; omega
      have : 4 ≤ AL.card * BR.card := Nat.mul_le_mul ha2 hb2
      omega
    let c0 (u : Fin 24) : Bool :=
      if u ∈ L then true
      else if u ∈ R then false
      else decide ((L.filter (H.Adj u)).card < (R.filter (H.Adj u)).card)
    have hNv_disj_W : Disjoint Nv W := by
      rw [Finset.disjoint_left]; intro u hu huW
      exact (mem_compl.1 huW) (mem_insert_of_mem hu)
    have herase_eq : (univ : Finset (Fin 24)).erase v = W ∪ Nv := by
      have hvn : v ∉ Nv := by simp [Nv]
      ext u
      simp only [mem_erase, mem_univ, and_true, mem_union, W, mem_compl, mem_insert, not_or]
      by_cases hu : u ∈ Nv
      · exact ⟨fun _ => Or.inr hu, fun _ he => hvn (he ▸ hu)⟩
      · tauto
    have hNv_indep : ∀ x ∈ Nv, ∀ y ∈ Nv, ¬ H.Adj x y := fun x hx y hy hxy =>
      tf24 tri ((mem_neighborFinset _ _ _).1 hx) ((mem_neighborFinset _ _ _).1 hy) hxy
    have hW_zero : (∑ x ∈ W, ∑ y ∈ W, if H.Adj x y ∧ c0 x = c0 y then (1 : ℕ) else 0) = 0 := by
      apply sum_eq_zero; intro x hx; apply sum_eq_zero; intro y hy
      suffices ¬ (H.Adj x y ∧ c0 x = c0 y) by simp [this]
      rintro ⟨hxy, hcxy⟩
      rw [← hLR_union, mem_union] at hx hy
      rcases hx with hxL | hxR <;> rcases hy with hyL | hyR
      · exact hL_indep x hxL y hyL hxy
      · have hynL : y ∉ L := Finset.disjoint_right.1 hLR_disj hyR
        simp [c0, hxL, hynL, hyR] at hcxy
      · have hxnL : x ∉ L := Finset.disjoint_right.1 hLR_disj hxR
        simp [c0, hxnL, hxR, hyL] at hcxy
      · exact hR_indep x hxR y hyR hxy
    have hNv_zero : (∑ x ∈ Nv, ∑ y ∈ Nv, if H.Adj x y ∧ c0 x = c0 y then (1 : ℕ) else 0) = 0 :=
      sum_eq_zero fun x hx => sum_eq_zero fun y hy => if_neg (fun h => hNv_indep x hx y hy h.1)
    have hNv_W : (∑ u ∈ Nv, ∑ y ∈ W, if H.Adj u y ∧ c0 u = c0 y then (1 : ℕ) else 0) ≤ 13 := by
      calc _ ≤ ∑ _u ∈ Nv, (1 : ℕ) := by
            apply sum_le_sum; intro u hu
            have huW : u ∉ W := Finset.disjoint_left.1 hNv_disj_W hu
            have huL : u ∉ L := fun h => huW (hLsub h)
            have huR : u ∉ R := fun h => huW (hRsub h)
            rw [← hLR_union, sum_union hLR_disj]
            have hcL : ∀ y ∈ L, c0 y = true := fun y hy => by simp [c0, hy]
            have hcR : ∀ y ∈ R, c0 y = false := fun y hy => by
              have hynL : y ∉ L := Finset.disjoint_right.1 hLR_disj hy
              simp [c0, hynL, hy]
            have hcu : c0 u = decide ((L.filter (H.Adj u)).card < (R.filter (H.Adj u)).card) := by
              simp [c0, huL, huR]
            have hLpart : (∑ y ∈ L, if H.Adj u y ∧ c0 u = c0 y then (1 : ℕ) else 0) =
                if c0 u = true then (L.filter (H.Adj u)).card else 0 := by
              by_cases hct : c0 u = true
              · simp only [hct, ↓reduceIte, card_filter]
                apply sum_congr rfl; intro y hy; simp [hcL y hy]
              · simp only [hct, ↓reduceIte]
                apply sum_eq_zero; intro y hy; simp [hcL y hy, hct]
            have hRpart : (∑ y ∈ R, if H.Adj u y ∧ c0 u = c0 y then (1 : ℕ) else 0) =
                if c0 u = false then (R.filter (H.Adj u)).card else 0 := by
              by_cases hcf : c0 u = false
              · simp only [hcf, ↓reduceIte, card_filter]
                apply sum_congr rfl; intro y hy; simp [hcR y hy]
              · simp only [hcf, ↓reduceIte]
                apply sum_eq_zero; intro y hy; simp [hcR y hy, hcf]
            rw [hLpart, hRpart, hcu]
            have hm := hmin_le1 u hu
            by_cases hlt : (L.filter (H.Adj u)).card < (R.filter (H.Adj u)).card
            · simp [hlt]; omega
            · simp [hlt]; omega
        _ = 13 := by simp [hNv_card]
    have hW_Nv : (∑ y ∈ W, ∑ u ∈ Nv, if H.Adj y u ∧ c0 y = c0 u then (1 : ℕ) else 0) =
        ∑ u ∈ Nv, ∑ y ∈ W, if H.Adj u y ∧ c0 u = c0 y then (1 : ℕ) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl; intro u _; apply sum_congr rfl; intro y _
      exact if_congr (by rw [H.adj_comm y u, eq_comm]) rfl rfl
    have herase_bad : (∑ x ∈ (univ : Finset (Fin 24)).erase v,
        ∑ y ∈ (univ : Finset (Fin 24)).erase v, if H.Adj x y ∧ c0 x = c0 y then (1 : ℕ) else 0) ≤ 26 := by
      rw [herase_eq, sum_union hNv_disj_W.symm]
      simp_rw [sum_union hNv_disj_W.symm]
      rw [sum_add_distrib, sum_add_distrib, hW_zero, hNv_zero, hW_Nv]
      omega
    let w (x y : Fin 24) : ℕ := if H.Adj x y then 1 else 0
    have hsym (x y : Fin 24) : w x y = w y x := by simp [w, H.adj_comm x y]
    obtain ⟨f, hf⟩ := OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1.extend_color
      (univ : Finset (Fin 24)) (mem_univ v) w hsym (by simp [w]) c0
    have hdeg_v : (∑ y ∈ (univ : Finset (Fin 24)).erase v, w v y) = 13 := by
      have h1 := sum_erase_add (univ : Finset (Fin 24)) (w v) (mem_univ v)
      have h2 : (∑ y : Fin 24, w v y) = H.degree v := by
        rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, card_filter]
      have hw0 : w v v = 0 := by simp [w]
      rw [hw0, add_zero] at h1
      rw [h1, h2, hv]
    have heq_f (g : Fin 24 → Bool) (x y : Fin 24) :
        (if g x = g y then w x y else 0) = if H.Adj x y ∧ g x = g y then (1 : ℕ) else 0 := by
      by_cases h : g x = g y <;> simp [h, w]
    simp_rw [heq_f] at hf
    rw [hdeg_v] at hf
    exact ⟨f, by change (∑ x, ∑ y, if H.Adj x y ∧ f x = f y then 1 else 0) ≤ 42; omega⟩


/- ## Step 5: Neighborhood and two-neighborhood edge-count bounds -/

lemma neighborhood_cut24 (H : SimpleGraph (Fin 24)) (tri : H.CliqueFree 3) (v : Fin 24) :
    let c (i : Fin 24) := decide (H.Adj v i)
    bad24 H c + 2 * (∑ i ∈ H.neighborFinset v, H.degree i) = 2 * H.edgeFinset.card := by
  intro c
  let w (i j : Fin 24) := if H.Adj i j then (1 : ℕ) else 0
  let P := ∑ i ∈ H.neighborFinset v, H.degree i
  have sym (i j : Fin 24) : w i j = w j i := by simp only [w, H.adj_comm i j]
  have row (i : Fin 24) : (∑ j, w i j) = H.degree i := by
    rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, card_filter]
  have first : (∑ i, ∑ j, w v i * w i j) = P := by
    simp_rw [← mul_sum, row]
    simp only [P, w, H.neighborFinset_eq_filter, sum_filter, ite_mul, one_mul, zero_mul]
  have second : (∑ i, ∑ j, w v j * w i j) = P := by
    rw [sum_comm, ← first]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [sym j i]))
  have edge (i j : Fin 24) :
      (if H.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
        w v i * w i j + w v j * w i j = w i j := by
    by_cases h : H.Adj i j <;> by_cases a : H.Adj v i <;> by_cases b : H.Adj v j <;>
      simp [w, c, h, a, b]
    exact (tf24 tri a b h).elim
  have total := sum_congr (s₁ := (univ : Finset (Fin 24))) rfl
    (fun i _ => sum_congr (s₁ := (univ : Finset (Fin 24))) rfl (fun j _ => edge i j))
  simp only [sum_add_distrib, first, second, row, H.sum_degrees_eq_twice_card_edges] at total
  change bad24 H c + P + P = 2 * H.edgeFinset.card at total
  omega

lemma square_sum24 (H : SimpleGraph (Fin 24)) :
    (∑ v : Fin 24, ∑ i ∈ H.neighborFinset v, H.degree i) = ∑ i : Fin 24, H.degree i ^ 2 := by
  simp_rw [H.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have term (v : Fin 24) : (if H.Adj v i then H.degree i else 0) =
      (if H.Adj i v then (1 : ℕ) else 0) * H.degree i := by
    rw [H.adj_comm v i]
    by_cases h : H.Adj i v <;> simp [h]
  simp_rw [term, ← sum_mul, ← card_filter, ← H.neighborFinset_eq_filter,
    H.card_neighborFinset_eq_degree, pow_two]

lemma square_lower (d b : ℕ) : (2 * b + 1) * d ≤ d ^ 2 + b * (b + 1) := by
  have h : (2 * (b : ℤ) + 1) * (d : ℤ) ≤ (d : ℤ) ^ 2 + (b : ℤ) * ((b : ℤ) + 1) := by
    by_cases small : (d : ℤ) ≤ b
    · nlinarith [mul_nonneg (show 0 ≤ (b : ℤ) - d by omega)
        (show 0 ≤ (b : ℤ) + 1 - d by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ (d : ℤ) - b by omega)
        (show 0 ≤ (d : ℤ) - b - 1 by omega)]
  exact_mod_cast h


lemma nbhd_cap_and_edge_cap24_d (H : SimpleGraph (Fin 24)) (tri : H.CliqueFree 3) (d : ℕ)
    (hd : d ≤ 8) (hcore : ∀ c : Fin 24 → Bool, 50 < bad24 H c + 2 * (d / 2)) :
    (∀ v : Fin 24, (∑ u ∈ H.neighborFinset v, H.degree u) + (26 - d / 2) ≤ H.edgeFinset.card) ∧
      H.edgeFinset.card ≤ 116 := by
  have rootCap : ∀ v : Fin 24,
      (∑ u ∈ H.neighborFinset v, H.degree u) + (26 - d / 2) ≤ H.edgeFinset.card := by
    intro v
    have hnc := neighborhood_cut24 H tri v
    have hb := hcore (fun i => decide (H.Adj v i))
    have heven : 2 ∣ bad24 H (fun i => decide (H.Adj v i)) := by
      rw [bad24_eq_twice_card]; exact dvd_mul_right _ _
    omega
  refine ⟨rootCap, ?_⟩
  have rootCap22 : ∀ v : Fin 24, (∑ u ∈ H.neighborFinset v, H.degree u) + 22 ≤ H.edgeFinset.card :=
    fun v => by have := rootCap v; omega
  have hsum := sum_le_sum (s := (univ : Finset (Fin 24))) (fun v _ => rootCap22 v)
  simp only [sum_add_distrib, square_sum24, sum_const, card_univ, Fintype.card_fin,
    Nat.nsmul_eq_mul, Nat.reduceMul] at hsum
  have hsq := sum_le_sum (s := (univ : Finset (Fin 24))) (fun i _ => square_lower (H.degree i) 9)
  simp only [sum_add_distrib, ← mul_sum, H.sum_degrees_eq_twice_card_edges, sum_const,
    card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.reduceMul, Nat.reduceAdd] at hsq
  omega

lemma extend_subset24 (H : SimpleGraph (Fin 24)) (W : Finset (Fin 24)) (c0 : Fin 24 → Bool) :
    ∃ c : Fin 24 → Bool,
      2 * bad24 H c + (∑ u ∈ W, ∑ v ∈ W, if H.Adj u v then (1 : ℕ) else 0) ≤
        2 * (∑ u ∈ W, ∑ v ∈ W, if H.Adj u v ∧ c0 u = c0 v then (1 : ℕ) else 0) +
        2 * H.edgeFinset.card := by
  let w (u v : Fin 24) : ℕ := if H.Adj u v then 1 else 0
  have sym (u v) : w u v = w v u := by simp [w, H.adj_comm u v]
  have diag (u) : w u u = 0 := by simp [w]
  have step : ∀ (R : Finset (Fin 24)), Disjoint W R →
      ∃ c : Fin 24 → Bool,
        2 * (∑ u ∈ W ∪ R, ∑ v ∈ W ∪ R, if c u = c v then w u v else 0) +
        (∑ u ∈ W, ∑ v ∈ W, w u v) ≤
        2 * (∑ u ∈ W, ∑ v ∈ W, if c0 u = c0 v then w u v else 0) +
        (∑ u ∈ W ∪ R, ∑ v ∈ W ∪ R, w u v) := by
    intro R
    induction R using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨c0, by simp⟩
    | @insert r R hr ih =>
      intro hdis
      have hrW : r ∉ W := Finset.disjoint_right.mp hdis (mem_insert_self r R)
      have hdis' : Disjoint W R :=
        Finset.disjoint_right.mpr fun z hz => Finset.disjoint_right.mp hdis (mem_insert_of_mem hz)
      obtain ⟨c, hc⟩ := ih hdis'
      let T := W ∪ insert r R
      have hrT : r ∈ T := mem_union_right W (mem_insert_self r R)
      have hTerase : T.erase r = W ∪ R := by
        ext z; simp only [T, mem_erase, mem_union, mem_insert]
        constructor
        · rintro ⟨hne, hz | rfl | hz⟩
          · exact Or.inl hz
          · exact (hne rfl).elim
          · exact Or.inr hz
        · rintro (hz | hz)
          · exact ⟨fun h => hrW (h ▸ hz), Or.inl hz⟩
          · exact ⟨fun h => hr (h ▸ hz), Or.inr (Or.inr hz)⟩
      obtain ⟨f, hf⟩ := OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1.extend_color T hrT w sym diag c
      have htot := OMA.R_Erdos23_erdos_23_variants_n5_R3.erase_total T hrT w sym (diag r)
      rw [hTerase] at hf htot
      refine ⟨f, ?_⟩
      change 2 * (∑ u ∈ T, ∑ v ∈ T, if f u = f v then w u v else 0) + _ ≤ _ + ∑ u ∈ T, ∑ v ∈ T, w u v
      omega
  obtain ⟨c, hc⟩ := step (univ \ W) disjoint_sdiff_self_right
  have hunion : W ∪ (univ \ W) = univ := union_sdiff_of_subset (subset_univ W)
  rw [hunion] at hc
  have hbad : (∑ u ∈ (univ : Finset (Fin 24)), ∑ v ∈ univ, if c u = c v then w u v else 0) =
      bad24 H c := by
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
    by_cases h : c u = c v <;> simp [h, w]
  have hbadW : (∑ u ∈ W, ∑ v ∈ W, if c0 u = c0 v then w u v else 0) =
      ∑ u ∈ W, ∑ v ∈ W, if H.Adj u v ∧ c0 u = c0 v then (1 : ℕ) else 0 := by
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
    by_cases h : c0 u = c0 v <;> simp [h, w]
  have htot := OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum H
  rw [hbad, hbadW] at hc
  change 2 * bad24 H c + (∑ u ∈ W, ∑ v ∈ W, if H.Adj u v then 1 else 0) ≤
    2 * (∑ u ∈ W, ∑ v ∈ W, if H.Adj u v ∧ c0 u = c0 v then 1 else 0) +
    (∑ u, ∑ v, if H.Adj u v then 1 else 0) at hc
  rw [htot] at hc
  exact ⟨c, hc⟩

lemma exists_edge_cut24 (H : SimpleGraph (Fin 24)) (tri : H.CliqueFree 3)
    {u v : Fin 24} (huv : H.Adj u v) :
    ∃ c : Fin 24 → Bool,
      bad24 H c + (H.edgeFinset.filter (fun e =>
        ∀ z ∈ e, z ∈ H.neighborFinset u ∪ H.neighborFinset v)).card ≤ H.edgeFinset.card := by
  let A := H.neighborFinset u
  let B := H.neighborFinset v
  let W := A ∪ B
  have hdis : Disjoint A B := by
    rw [Finset.disjoint_left]; intro a ha hb
    exact tf24 tri huv ((mem_neighborFinset _ _ _).1 ha) ((mem_neighborFinset _ _ _).1 hb)
  let c0 (a : Fin 24) : Bool := decide (a ∈ A)
  obtain ⟨c, hc⟩ := extend_subset24 H W c0
  have hzero : (∑ a ∈ W, ∑ b ∈ W, if H.Adj a b ∧ c0 a = c0 b then (1 : ℕ) else 0) = 0 := by
    apply sum_eq_zero; intro a ha; apply sum_eq_zero; intro b hb
    suffices ¬ (H.Adj a b ∧ c0 a = c0 b) by simp [this]
    rintro ⟨hab, hcab⟩
    rcases mem_union.1 ha with haA | haB
    · have hbA : b ∈ A := by
        have : c0 b = true := by rw [← hcab]; simp [c0, haA]
        exact of_decide_eq_true this
      exact tf24 tri ((mem_neighborFinset _ _ _).1 haA) ((mem_neighborFinset _ _ _).1 hbA) hab
    · have ha_notA : a ∉ A := Finset.disjoint_right.1 hdis haB
      have hb_notA : b ∉ A := fun hbA => by
        have : c0 a = true := by rw [hcab]; simp [c0, hbA]
        exact ha_notA (of_decide_eq_true this)
      have hbB : b ∈ B := (mem_union.1 hb).resolve_left hb_notA
      exact tf24 tri ((mem_neighborFinset _ _ _).1 haB) ((mem_neighborFinset _ _ _).1 hbB) hab
  let M : SimpleGraph (Fin 24) :=
    { Adj := fun a b => H.Adj a b ∧ a ∈ W ∧ b ∈ W
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun a h => H.loopless.irrefl a h.1⟩ }
  have hM : M.edgeFinset = H.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ W) := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      simp only [mem_edgeFinset, mem_filter, Sym2.mem_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_⟩
        rintro z (rfl | rfl) <;> assumption
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2 a (Or.inl rfl), h2 b (Or.inr rfl)⟩
  have hWsum : (∑ a ∈ W, ∑ b ∈ W, if H.Adj a b then (1 : ℕ) else 0) = 2 * M.edgeFinset.card := by
    rw [← OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum M]
    rw [← sum_subset (subset_univ W)]
    · apply sum_congr rfl; intro a ha
      rw [← sum_subset (subset_univ W)]
      · apply sum_congr rfl; intro b hb; simp [M, ha, hb]
      · intro b _ hb; simp [M, hb]
    · intro a _ ha
      apply sum_eq_zero; intro b _; simp [M, ha]
  rw [hzero, hWsum, hM] at hc
  dsimp only [W, A, B] at hc
  exact ⟨c, by omega⟩

lemma exists_good_edge24 (H : SimpleGraph (Fin 24)) (hm : 1 ≤ H.edgeFinset.card) :
    ∃ u v : Fin 24, H.Adj u v ∧ H.edgeFinset.card ≤ 6 * (H.degree u + H.degree v) := by
  obtain ⟨u, -, hu⟩ := exists_max_image (univ : Finset (Fin 24))
    (fun u => ∑ w ∈ H.neighborFinset u, H.degree w) univ_nonempty
  have hS : ∑ v : Fin 24, ∑ w ∈ H.neighborFinset v, H.degree w ≤
      24 * ∑ w ∈ H.neighborFinset u, H.degree w := by
    calc
      _ ≤ ∑ _v : Fin 24, ∑ w ∈ H.neighborFinset u, H.degree w :=
        sum_le_sum (fun v _ => hu v (mem_univ v))
      _ = 24 * ∑ w ∈ H.neighborFinset u, H.degree w := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [square_sum24] at hS
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 24))) (f := fun v => H.degree v)
  rw [H.sum_degrees_eq_twice_card_edges] at hcs
  simp only [card_univ, Fintype.card_fin] at hcs
  by_cases hne : (H.neighborFinset u).Nonempty
  · obtain ⟨v, hv, hvmax⟩ := exists_max_image (H.neighborFinset u) (fun w => H.degree w) hne
    have hSle : ∑ w ∈ H.neighborFinset u, H.degree w ≤ H.degree u * H.degree v := by
      calc
        _ ≤ ∑ _w ∈ H.neighborFinset u, H.degree v := sum_le_sum (fun w hw => hvmax w hw)
        _ = H.degree u * H.degree v := by rw [sum_const, card_neighborFinset_eq_degree, smul_eq_mul]
    refine ⟨u, v, (mem_neighborFinset _ _ _).1 hv, ?_⟩
    have key : (H.edgeFinset.card : ℤ) ^ 2 ≤ (6 * ((H.degree u : ℤ) + H.degree v)) ^ 2 := by
      have h1 : (2 * (H.edgeFinset.card : ℤ)) ^ 2 ≤ 24 * (∑ i : Fin 24, (H.degree i : ℤ) ^ 2) := by
        exact_mod_cast hcs
      have h2 : (∑ i : Fin 24, (H.degree i : ℤ) ^ 2) ≤ 24 * (∑ w ∈ H.neighborFinset u, (H.degree w : ℤ)) := by
        exact_mod_cast hS
      have h3 : (∑ w ∈ H.neighborFinset u, (H.degree w : ℤ)) ≤ (H.degree u : ℤ) * H.degree v := by
        exact_mod_cast hSle
      nlinarith [sq_nonneg ((H.degree u : ℤ) - H.degree v)]
    have keyN : H.edgeFinset.card * H.edgeFinset.card ≤
        (6 * (H.degree u + H.degree v)) * (6 * (H.degree u + H.degree v)) := by
      have : (H.edgeFinset.card : ℤ) * H.edgeFinset.card ≤
          (6 * ((H.degree u : ℤ) + H.degree v)) * (6 * ((H.degree u : ℤ) + H.degree v)) := by
        nlinarith
      exact_mod_cast this
    exact Nat.mul_self_le_mul_self_iff.1 keyN
  · exfalso
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, sum_empty, mul_zero] at hS
    have hD0 : ∑ i : Fin 24, H.degree i ^ 2 = 0 := by omega
    rw [hD0] at hcs
    simp at hcs
    rw [hcs] at hm
    simp at hm

lemma sym2_mk_left_inj {α : Type*} (u : α) : Function.Injective (fun w : α => s(u, w)) := by
  intro a b h
  rcases Sym2.eq_iff.1 h with ⟨_, hab⟩ | ⟨rfl, rfl⟩
  · exact hab
  · rfl

lemma edge_in_nbhd_ge24 (H : SimpleGraph (Fin 24)) (tri : H.CliqueFree 3)
    {u v : Fin 24} (huv : H.Adj u v) :
    H.degree u + H.degree v ≤
      (H.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ H.neighborFinset u ∪ H.neighborFinset v)).card + 1 := by
  let A : Finset (Sym2 (Fin 24)) := (H.neighborFinset u).image (fun w => s(u, w))
  let B : Finset (Sym2 (Fin 24)) := ((H.neighborFinset v).erase u).image (fun w => s(v, w))
  have hAcard : A.card = H.degree u := by
    rw [card_image_of_injective _ (sym2_mk_left_inj u), H.card_neighborFinset_eq_degree]
  have huNv : u ∈ H.neighborFinset v := (mem_neighborFinset _ _ _).2 huv.symm
  have hvNu : v ∈ H.neighborFinset u := (mem_neighborFinset _ _ _).2 huv
  have hBcard : B.card + 1 = H.degree v := by
    rw [card_image_of_injective _ (sym2_mk_left_inj v), card_erase_of_mem huNv,
      H.card_neighborFinset_eq_degree]
    have : 0 < H.degree v := by
      rw [← H.card_neighborFinset_eq_degree]; exact card_pos.2 ⟨u, huNv⟩
    omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e heA heB
    obtain ⟨w₁, hw₁, rfl⟩ := mem_image.1 heA
    obtain ⟨w₂, hw₂, heq⟩ := mem_image.1 heB
    have hw₂u : w₂ ≠ u := (mem_erase.1 hw₂).1
    rcases Sym2.eq_iff.1 heq with ⟨hvu, _⟩ | ⟨rfl, rfl⟩
    · exact huv.ne hvu.symm
    · exact hw₂u rfl
  have hsub : A ∪ B ⊆ H.edgeFinset.filter (fun e =>
      ∀ z ∈ e, z ∈ H.neighborFinset u ∪ H.neighborFinset v) := by
    intro e he
    rw [mem_union] at he
    rcases he with heA | heB
    · obtain ⟨w, hw, rfl⟩ := mem_image.1 heA
      rw [mem_filter, mem_edgeFinset]
      refine ⟨(mem_neighborFinset _ _ _).1 hw, fun z hz => ?_⟩
      rw [Sym2.mem_iff] at hz
      rw [mem_union]
      rcases hz with rfl | rfl
      · exact Or.inr huNv
      · exact Or.inl hw
    · obtain ⟨w, hw, rfl⟩ := mem_image.1 heB
      have hwv : w ∈ H.neighborFinset v := (mem_erase.1 hw).2
      rw [mem_filter, mem_edgeFinset]
      refine ⟨(mem_neighborFinset _ _ _).1 hwv, fun z hz => ?_⟩
      rw [Sym2.mem_iff] at hz
      rw [mem_union]
      rcases hz with rfl | rfl
      · exact Or.inl hvNu
      · exact Or.inr hwv
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hAcard] at hle
  omega


lemma edge_floor24_d (H : SimpleGraph (Fin 24)) (tri : H.CliqueFree 3) (d : ℕ)
    (hd : d ≤ 8) (hcore : ∀ c : Fin 24 → Bool, 50 < bad24 H c + 2 * (d / 2)) :
    (∀ u v : Fin 24, H.Adj u v →
      (H.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ H.neighborFinset u ∪ H.neighborFinset v)).card +
        (52 - 2 * (d / 2)) ≤ H.edgeFinset.card) ∧
    6 * (51 - 2 * (d / 2)) ≤ 5 * H.edgeFinset.card := by
  have hedge : ∀ u v : Fin 24, H.Adj u v →
      (H.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ H.neighborFinset u ∪ H.neighborFinset v)).card +
        (52 - 2 * (d / 2)) ≤ H.edgeFinset.card := by
    intro u v huv
    obtain ⟨c, hc⟩ := exists_edge_cut24 H tri huv
    have hb := hcore c
    have heven : 2 ∣ bad24 H c := by rw [bad24_eq_twice_card]; exact dvd_mul_right _ _
    omega
  refine ⟨hedge, ?_⟩
  have hmpos : 1 ≤ H.edgeFinset.card := by
    by_contra h0
    have hcard0 : H.edgeFinset.card = 0 := by omega
    have hb := hcore (fun _ => false)
    have hle : bad24 H (fun _ => false) ≤ 2 * H.edgeFinset.card := by
      rw [bad24_eq_twice_card]
      exact Nat.mul_le_mul_left 2 (card_le_card (filter_subset _ _))
    omega
  obtain ⟨u, v, huv, hgood⟩ := exists_good_edge24 H hmpos
  have h1 := edge_in_nbhd_ge24 H tri huv
  have h2 := hedge u v huv
  omega

lemma deg_sum_floor24 (H : SimpleGraph (Fin 24)) (d : ℕ)
    (hmin : ∀ u : Fin 24, d - 1 ≤ H.degree u)
    (hfew : (univ.filter (fun u : Fin 24 => H.degree u < d)).card ≤ d) :
    23 * d ≤ 2 * H.edgeFinset.card := by
  by_cases hd0 : d = 0
  · simp [hd0]
  · have point (u : Fin 24) : d ≤ H.degree u + if H.degree u < d then 1 else 0 := by
      have := hmin u
      split_ifs <;> omega
    have h := sum_le_sum (s := (univ : Finset (Fin 24))) (fun u _ => point u)
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul,
      H.sum_degrees_eq_twice_card_edges, ← card_filter] at h
    omega


/- ## Step 6: Reduction from `Fin 25` to maximal triangle-free `Fin 24` -/

/- ## Step 5b: Additional `Fin 24` structural kills (`And(4)`, `α ≤ 13`, 3 neighborhood classes, independent-set & quadratic caps) -/

private lemma and4_cut24 (H : SimpleGraph (Fin 24))
    (hnoC5 : ∀ y : Fin 24, ¬ ∃ g : Fin 24 → Fin 5, ∀ u v, u ≠ y → v ≠ y → H.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u)
    (f : Fin 24 → Fin 11) (hf : ∀ u v, H.Adj u v → Adj11 (f u) (f v)) :
    ∃ c : Fin 24 → Bool, bad24 H c ≤ 42 := by
  let w : Fin 11 → ℕ := fun i => (univ.filter (fun u : Fin 24 => f u = i)).card
  by_cases hpos : ∀ i : Fin 11, 1 ≤ w i
  · have hsum : ∑ i : Fin 11, w i = 24 := by
      have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := (univ : Finset (Fin 24)))
        (t := (univ : Finset (Fin 11))) (fun _ _ => mem_univ _)
      simpa [w] using h.symm
    obtain ⟨s, hs⟩ := small_cost11 w hsum hpos
    let c : Fin 24 → Bool := fun u => cut11 s (f u)
    refine ⟨c, ?_⟩
    have hle1 : bad24 H c ≤
        ∑ u : Fin 24, ∑ v : Fin 24,
          if Adj11 (f u) (f v) ∧ cut11 s (f u) = cut11 s (f v) then (1 : ℕ) else 0 := by
      unfold bad24
      apply sum_le_sum; intro u _
      apply sum_le_sum; intro v _
      by_cases h : H.Adj u v ∧ c u = c v
      · simp [h, hf u v h.1, c]
      · simp [h]
    have hgroup : (∑ u : Fin 24, ∑ v : Fin 24,
        if Adj11 (f u) (f v) ∧ cut11 s (f u) = cut11 s (f v) then (1 : ℕ) else 0) =
        ∑ i : Fin 11, ∑ j : Fin 11,
          w i * w j * (if Adj11 i j ∧ cut11 s i = cut11 s j then (1 : ℕ) else 0) := by
      have hinner (u : Fin 24) :
          (∑ v : Fin 24, if Adj11 (f u) (f v) ∧ cut11 s (f u) = cut11 s (f v) then (1 : ℕ) else 0) =
          ∑ j : Fin 11, w j * (if Adj11 (f u) j ∧ cut11 s (f u) = cut11 s j then (1 : ℕ) else 0) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := (univ : Finset (Fin 11)))
          (fun _ _ => mem_univ _)]
        apply sum_congr rfl; intro j _
        have hconst : ∀ v ∈ univ.filter (fun v : Fin 24 => f v = j),
            (if Adj11 (f u) (f v) ∧ cut11 s (f u) = cut11 s (f v) then (1 : ℕ) else 0) =
            (if Adj11 (f u) j ∧ cut11 s (f u) = cut11 s j then (1 : ℕ) else 0) := by
          intro v hv
          have hfv : f v = j := (mem_filter.1 hv).2
          rw [hfv]
        rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
      simp_rw [hinner]
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := (univ : Finset (Fin 11)))
        (fun _ _ => mem_univ _)]
      apply sum_congr rfl; intro i _
      have hconst : ∀ u ∈ univ.filter (fun u : Fin 24 => f u = i),
          (∑ j : Fin 11, w j * (if Adj11 (f u) j ∧ cut11 s (f u) = cut11 s j then (1 : ℕ) else 0)) =
          (∑ j : Fin 11, w j * (if Adj11 i j ∧ cut11 s i = cut11 s j then (1 : ℕ) else 0)) := by
        intro u hu
        have hfu : f u = i := (mem_filter.1 hu).2
        rw [hfu]
      rw [sum_congr rfl hconst, sum_const, smul_eq_mul, mul_sum]
      apply sum_congr rfl; intro j _; ring
    have hexp := expand11 w s
    omega
  · push_neg at hpos
    obtain ⟨k, hk0⟩ := hpos
    have hne : ∀ u : Fin 24, f u ≠ k := by
      intro u hfk
      have : 0 < w k := card_pos.2 ⟨u, mem_filter.2 ⟨mem_univ _, hfk⟩⟩
      omega
    let g : Fin 24 → Fin 8 := fun u => fold11 k (f u)
    have hg : ∀ u v : Fin 24, H.Adj u v →
        (g v = g u + 3 ∨ g v = g u + 4 ∨ g v = g u + 5) := fun u v huv =>
      fold11_ok k (f u) (f v) (hne u) (hne v) (hf u v huv)
    obtain ⟨c, hc⟩ := wagner_cut24 H hnoC5 g hg
    exact ⟨c, by omega⟩

private lemma indep14_cut24 (H : SimpleGraph (Fin 24)) (tri : H.CliqueFree 3)
    (I : Finset (Fin 24)) (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) (hcard : 14 ≤ I.card) :
    ∃ c : Fin 24 → Bool, bad24 H c ≤ 42 := by
  obtain ⟨I₀, hI₀_sub, hI₀_card⟩ := Finset.exists_subset_card_eq hcard
  have hI₀_indep : ∀ u ∈ I₀, ∀ v ∈ I₀, ¬ H.Adj u v :=
    fun u hu v hv => hI u (hI₀_sub hu) v (hI₀_sub hv)
  let W := I₀ᶜ
  have hW_card : W.card = 10 := by
    rw [card_compl, Fintype.card_fin, hI₀_card]
  let c_ind : Fin 24 → Bool := fun u => decide (u ∈ I₀)
  have hind_sub : H.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, c_ind x = c_ind y)
      ⊆ H.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W) := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [mem_filter, mem_edgeFinset] at he ⊢
      have hcxy : c_ind x = c_ind y := he.2 x (Sym2.mem_mk_left x y) y (Sym2.mem_mk_right x y)
      refine ⟨he.1, fun z hz => ?_⟩
      have hxI : x ∉ I₀ := fun hx => by
        have hy : y ∈ I₀ := of_decide_eq_true (by
          dsimp [c_ind] at hcxy; rw [decide_eq_true hx] at hcxy; exact hcxy.symm)
        exact hI₀_indep x hx y hy he.1
      have hyI : y ∉ I₀ := fun hy => by
        have hx : x ∈ I₀ := of_decide_eq_true (by
          dsimp [c_ind] at hcxy; rw [decide_eq_true hy] at hcxy; exact hcxy)
        exact hxI hx
      rw [Sym2.mem_iff] at hz
      rw [mem_compl]
      rcases hz with rfl | rfl <;> assumption
  by_cases hW_small : (H.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W)).card ≤ 21
  · refine ⟨c_ind, ?_⟩
    rw [bad24_eq_twice_card]
    have h1 := card_le_card hind_sub
    omega
  · have hcardW_type : Fintype.card W = 10 := by simpa using hW_card
    let eW : Fin 10 ≃ W := (Fintype.equivFinOfCardEq hcardW_type).symm
    let incW : Fin 10 ↪ Fin 24 := eW.toEmbedding.trans (Function.Embedding.subtype (fun u => u ∈ W))
    let K : SimpleGraph (Fin 10) := H.comap incW
    have hKcf : K.CliqueFree 3 := tri.comap (Embedding.comap incW H).isContained
    have hKe : 22 ≤ K.edgeFinset.card := by
      have hmap : H.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W) ⊆
          K.edgeFinset.map ⟨Sym2.map incW, Sym2.map.injective incW.injective⟩ := by
        intro e he
        induction e using Sym2.ind with
        | h x y =>
          rw [mem_filter, mem_edgeFinset] at he
          have hxW : x ∈ W := he.2 x (Sym2.mem_mk_left x y)
          have hyW : y ∈ W := he.2 y (Sym2.mem_mk_right x y)
          rw [mem_map]
          refine ⟨s(eW.symm ⟨x, hxW⟩, eW.symm ⟨y, hyW⟩), mem_edgeFinset.2 ?_, ?_⟩
          · show H.Adj (incW (eW.symm ⟨x, hxW⟩)) (incW (eW.symm ⟨y, hyW⟩))
            simp [incW, H.mem_edgeSet.1 he.1]
          · simp [incW]
      have hle := card_le_card hmap
      rw [card_map] at hle
      omega
    obtain ⟨col⟩ := bipartite_of_tf_fin10_ge22 K hKcf hKe
    let L : Finset (Fin 24) := W.filter (fun u => ∃ hu : u ∈ W, col (eW.symm ⟨u, hu⟩) = 0)
    let R : Finset (Fin 24) := W \ L
    have hLsub : L ⊆ W := filter_subset _ _
    have hRsub : R ⊆ W := sdiff_subset
    have hLR_disj : Disjoint L R := disjoint_sdiff
    have hLR_union : L ∪ R = W := union_sdiff_of_subset hLsub
    have hLR_card : L.card + R.card = 10 := by
      rw [← card_union_of_disjoint hLR_disj, hLR_union, hW_card]
    have hL_indep : ∀ a ∈ L, ∀ b ∈ L, ¬ H.Adj a b := by
      intro a ha b hb hab
      obtain ⟨haW, _, ha0⟩ := mem_filter.1 ha
      obtain ⟨hbW, _, hb0⟩ := mem_filter.1 hb
      have hKadj : K.Adj (eW.symm ⟨a, haW⟩) (eW.symm ⟨b, hbW⟩) := by
        show H.Adj (incW (eW.symm ⟨a, haW⟩)) (incW (eW.symm ⟨b, hbW⟩))
        simp [incW, hab]
      exact col.valid hKadj (ha0.trans hb0.symm)
    have hR_indep : ∀ a ∈ R, ∀ b ∈ R, ¬ H.Adj a b := by
      intro a ha b hb hab
      have haW : a ∈ W := (mem_sdiff.1 ha).1
      have hbW : b ∈ W := (mem_sdiff.1 hb).1
      have ha1 : col (eW.symm ⟨a, haW⟩) = 1 := by
        have hna : a ∉ L := (mem_sdiff.1 ha).2
        have hne0 : col (eW.symm ⟨a, haW⟩) ≠ 0 := fun h0 => hna (mem_filter.2 ⟨haW, haW, h0⟩)
        have hlt : (col (eW.symm ⟨a, haW⟩)).val < 2 := (col _).isLt
        have hv0 : (col (eW.symm ⟨a, haW⟩)).val ≠ 0 := fun h0 => hne0 (Fin.ext h0)
        exact Fin.ext (by change (col _).val = 1; omega)
      have hb1 : col (eW.symm ⟨b, hbW⟩) = 1 := by
        have hnb : b ∉ L := (mem_sdiff.1 hb).2
        have hne0 : col (eW.symm ⟨b, hbW⟩) ≠ 0 := fun h0 => hnb (mem_filter.2 ⟨hbW, hbW, h0⟩)
        have hlt : (col (eW.symm ⟨b, hbW⟩)).val < 2 := (col _).isLt
        have hv0 : (col (eW.symm ⟨b, hbW⟩)).val ≠ 0 := fun h0 => hne0 (Fin.ext h0)
        exact Fin.ext (by change (col _).val = 1; omega)
      have hKadj : K.Adj (eW.symm ⟨a, haW⟩) (eW.symm ⟨b, hbW⟩) := by
        show H.Adj (incW (eW.symm ⟨a, haW⟩)) (incW (eW.symm ⟨b, hbW⟩))
        simp [incW, hab]
      exact col.valid hKadj (ha1.trans hb1.symm)
    have hLR_sum : 22 ≤ ∑ a ∈ L, ∑ b ∈ R, if H.Adj a b then (1 : ℕ) else 0 := by
      have hKsum := OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum K
      have hWsum : (∑ a ∈ W, ∑ b ∈ W, if H.Adj a b then (1 : ℕ) else 0) = 2 * K.edgeFinset.card := by
        rw [← hKsum]
        rw [← sum_coe_sort W (fun a => ∑ b ∈ W, if H.Adj a b then (1 : ℕ) else 0)]
        rw [← Equiv.sum_comp eW (fun a : W => ∑ b ∈ W, if H.Adj a.val b then (1 : ℕ) else 0)]
        apply sum_congr rfl; intro i _
        rw [← sum_coe_sort W (fun b => if H.Adj (eW i).val b then (1 : ℕ) else 0)]
        rw [← Equiv.sum_comp eW (fun b : W => if H.Adj (eW i).val b.val then (1 : ℕ) else 0)]
        rfl
      have hLL : (∑ a ∈ L, ∑ b ∈ L, if H.Adj a b then (1 : ℕ) else 0) = 0 :=
        sum_eq_zero fun a ha => sum_eq_zero fun b hb => if_neg (hL_indep a ha b hb)
      have hRR : (∑ a ∈ R, ∑ b ∈ R, if H.Adj a b then (1 : ℕ) else 0) = 0 :=
        sum_eq_zero fun a ha => sum_eq_zero fun b hb => if_neg (hR_indep a ha b hb)
      have hRL : (∑ b ∈ R, ∑ a ∈ L, if H.Adj b a then (1 : ℕ) else 0) =
          ∑ a ∈ L, ∑ b ∈ R, if H.Adj a b then (1 : ℕ) else 0 := by
        rw [sum_comm]
        apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; simp [H.adj_comm b a]
      have hsplit : (∑ a ∈ W, ∑ b ∈ W, if H.Adj a b then (1 : ℕ) else 0) =
          2 * ∑ a ∈ L, ∑ b ∈ R, if H.Adj a b then (1 : ℕ) else 0 := by
        rw [← hLR_union, sum_union hLR_disj]
        simp_rw [sum_union hLR_disj]
        rw [sum_add_distrib, sum_add_distrib, hLL, hRR, hRL]; omega
      omega
    have hLR_prod : L.card * R.card ≤ 25 := by
      have : L.card ≤ 10 := by omega
      have hR : R.card = 10 - L.card := by omega
      rw [hR]; interval_cases L.card <;> decide
    have hmin_le1 : ∀ u ∈ I₀,
        min (L.filter (H.Adj u)).card (R.filter (H.Adj u)).card ≤ 1 := by
      intro u _
      let AL := L.filter (H.Adj u)
      let BR := R.filter (H.Adj u)
      have hnon : ∀ a ∈ AL, ∀ b ∈ BR, ¬ H.Adj a b := fun a ha b hb hab =>
        tf24 tri (mem_filter.1 ha).2 (mem_filter.1 hb).2 hab
      have hmiss : (∑ a ∈ L, ∑ b ∈ R, if a ∈ AL ∧ b ∈ BR then (1 : ℕ) else 0) +
          (∑ a ∈ L, ∑ b ∈ R, if H.Adj a b then (1 : ℕ) else 0) ≤ L.card * R.card := by
        calc _ = ∑ a ∈ L, ∑ b ∈ R, ((if a ∈ AL ∧ b ∈ BR then (1 : ℕ) else 0) +
              (if H.Adj a b then 1 else 0)) := by simp only [sum_add_distrib]
          _ ≤ ∑ _a ∈ L, ∑ _b ∈ R, (1 : ℕ) := by
              apply sum_le_sum; intro a _; apply sum_le_sum; intro b _
              by_cases h1 : a ∈ AL ∧ b ∈ BR
              · simp [h1, hnon a h1.1 b h1.2]
              · simp [h1]; split_ifs <;> omega
          _ = L.card * R.card := by simp
      have hprod : (∑ a ∈ L, ∑ b ∈ R, if a ∈ AL ∧ b ∈ BR then (1 : ℕ) else 0) = AL.card * BR.card := by
        have h1 : ∀ a ∈ L, (∑ b ∈ R, if a ∈ AL ∧ b ∈ BR then (1 : ℕ) else 0) =
            if a ∈ AL then BR.card else 0 := by
          intro a _
          by_cases ha : a ∈ AL
          · simp only [ha, true_and, ↓reduceIte, BR, card_filter]
            apply sum_congr rfl; intro b hb; simp [BR, hb]
          · simp only [ha, false_and, ↓reduceIte, sum_const_zero]
        rw [sum_congr rfl h1, ← sum_filter, sum_const, smul_eq_mul]
        have hfeq : L.filter (fun a => a ∈ AL) = AL := by ext a; simp [AL]
        rw [hfeq]
      have hle3 : AL.card * BR.card ≤ 3 := by omega
      by_contra! hgt
      have ha2 : 2 ≤ AL.card := by dsimp only [AL]; omega
      have hb2 : 2 ≤ BR.card := by dsimp only [BR]; omega
      have : 4 ≤ AL.card * BR.card := Nat.mul_le_mul ha2 hb2
      omega
    let c0 (u : Fin 24) : Bool :=
      if u ∈ L then true
      else if u ∈ R then false
      else decide ((L.filter (H.Adj u)).card < (R.filter (H.Adj u)).card)
    have hdisj : Disjoint I₀ W := disjoint_compl_right
    have hunion : W ∪ I₀ = univ := by rw [union_comm]; exact union_compl I₀
    have hW_zero : (∑ x ∈ W, ∑ y ∈ W, if H.Adj x y ∧ c0 x = c0 y then (1 : ℕ) else 0) = 0 := by
      apply sum_eq_zero; intro x hx; apply sum_eq_zero; intro y hy
      suffices ¬ (H.Adj x y ∧ c0 x = c0 y) by simp [this]
      rintro ⟨hxy, hcxy⟩
      rw [← hLR_union, mem_union] at hx hy
      rcases hx with hxL | hxR <;> rcases hy with hyL | hyR
      · exact hL_indep x hxL y hyL hxy
      · have hynL : y ∉ L := Finset.disjoint_right.1 hLR_disj hyR
        simp [c0, hxL, hynL, hyR] at hcxy
      · have hxnL : x ∉ L := Finset.disjoint_right.1 hLR_disj hxR
        simp [c0, hxnL, hxR, hyL] at hcxy
      · exact hR_indep x hxR y hyR hxy
    have hI₀_zero : (∑ x ∈ I₀, ∑ y ∈ I₀, if H.Adj x y ∧ c0 x = c0 y then (1 : ℕ) else 0) = 0 :=
      sum_eq_zero fun x hx => sum_eq_zero fun y hy => if_neg (fun h => hI₀_indep x hx y hy h.1)
    have hI₀_W : (∑ u ∈ I₀, ∑ y ∈ W, if H.Adj u y ∧ c0 u = c0 y then (1 : ℕ) else 0) ≤ 14 := by
      calc _ ≤ ∑ _u ∈ I₀, (1 : ℕ) := by
            apply sum_le_sum; intro u hu
            have huW : u ∉ W := Finset.disjoint_left.1 hdisj hu
            have huL : u ∉ L := fun h => huW (hLsub h)
            have huR : u ∉ R := fun h => huW (hRsub h)
            rw [← hLR_union, sum_union hLR_disj]
            have hcL : ∀ y ∈ L, c0 y = true := fun y hy => by simp [c0, hy]
            have hcR : ∀ y ∈ R, c0 y = false := fun y hy => by
              have hynL : y ∉ L := Finset.disjoint_right.1 hLR_disj hy
              simp [c0, hynL, hy]
            have hcu : c0 u = decide ((L.filter (H.Adj u)).card < (R.filter (H.Adj u)).card) := by
              simp [c0, huL, huR]
            have hLpart : (∑ y ∈ L, if H.Adj u y ∧ c0 u = c0 y then (1 : ℕ) else 0) =
                if c0 u = true then (L.filter (H.Adj u)).card else 0 := by
              by_cases hct : c0 u = true
              · simp only [hct, ↓reduceIte, card_filter]
                apply sum_congr rfl; intro y hy; simp [hcL y hy]
              · simp only [hct, ↓reduceIte]
                apply sum_eq_zero; intro y hy; simp [hcL y hy, hct]
            have hRpart : (∑ y ∈ R, if H.Adj u y ∧ c0 u = c0 y then (1 : ℕ) else 0) =
                if c0 u = false then (R.filter (H.Adj u)).card else 0 := by
              by_cases hcf : c0 u = false
              · simp only [hcf, ↓reduceIte, card_filter]
                apply sum_congr rfl; intro y hy; simp [hcR y hy]
              · simp only [hcf, ↓reduceIte]
                apply sum_eq_zero; intro y hy; simp [hcR y hy, hcf]
            rw [hLpart, hRpart, hcu]
            have hm := hmin_le1 u hu
            by_cases hlt : (L.filter (H.Adj u)).card < (R.filter (H.Adj u)).card
            · simp [hlt]; omega
            · simp [hlt]; omega
        _ = 14 := by simp [hI₀_card]
    have hW_I₀ : (∑ y ∈ W, ∑ u ∈ I₀, if H.Adj y u ∧ c0 y = c0 u then (1 : ℕ) else 0) =
        ∑ u ∈ I₀, ∑ y ∈ W, if H.Adj u y ∧ c0 u = c0 y then (1 : ℕ) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl; intro u _; apply sum_congr rfl; intro y _
      exact if_congr (by rw [H.adj_comm y u, eq_comm]) rfl rfl
    refine ⟨c0, ?_⟩
    unfold bad24
    rw [← hunion, sum_union hdisj.symm]
    simp_rw [sum_union hdisj.symm]
    rw [sum_add_distrib, sum_add_distrib, hW_zero, hI₀_zero, hW_I₀]
    omega

private lemma indep_deg_sum_cap24 (H : SimpleGraph (Fin 24)) (d : ℕ)
    (hcore : ∀ c : Fin 24 → Bool, 50 < bad24 H c + 2 * (d / 2))
    (I : Finset (Fin 24)) (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) :
    (∑ u ∈ I, H.degree u) + (26 - d / 2) ≤ H.edgeFinset.card := by
  let c : Fin 24 → Bool := fun u => decide (u ∈ I)
  have htotal : (∑ u : Fin 24, ∑ v : Fin 24, if H.Adj u v then (1 : ℕ) else 0) =
      2 * H.edgeFinset.card := OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum H
  have hcross : (∑ u : Fin 24, ∑ v : Fin 24, if H.Adj u v ∧ c u ≠ c v then (1 : ℕ) else 0) =
      2 * ∑ u ∈ I, H.degree u := by
    have hsplit : (∑ u : Fin 24, ∑ v : Fin 24, if H.Adj u v ∧ c u ≠ c v then (1 : ℕ) else 0) =
        (∑ u ∈ I, ∑ v : Fin 24, if H.Adj u v ∧ c u ≠ c v then (1 : ℕ) else 0) +
        (∑ u ∈ Iᶜ, ∑ v : Fin 24, if H.Adj u v ∧ c u ≠ c v then (1 : ℕ) else 0) := by
      rw [← sum_union disjoint_compl_right, union_compl]
    have h1 : (∑ u ∈ I, ∑ v : Fin 24, if H.Adj u v ∧ c u ≠ c v then (1 : ℕ) else 0) =
        ∑ u ∈ I, H.degree u := by
      apply sum_congr rfl; intro u hu
      have heq : (∑ v : Fin 24, if H.Adj u v ∧ c u ≠ c v then (1 : ℕ) else 0) =
          ∑ v : Fin 24, if H.Adj u v then (1 : ℕ) else 0 := by
        apply sum_congr rfl; intro v _
        by_cases huv : H.Adj u v
        · have hv : v ∉ I := fun hv => hI u hu v hv huv
          simp [c, hu, hv, huv]
        · simp [huv]
      rw [heq, ← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, card_filter]
    have h2 : (∑ u ∈ Iᶜ, ∑ v : Fin 24, if H.Adj u v ∧ c u ≠ c v then (1 : ℕ) else 0) =
        ∑ v ∈ I, H.degree v := by
      rw [sum_comm]
      have hpart : (∑ v : Fin 24, ∑ u ∈ Iᶜ, if H.Adj u v ∧ c u ≠ c v then (1 : ℕ) else 0) =
          (∑ v ∈ I, ∑ u ∈ Iᶜ, if H.Adj u v ∧ c u ≠ c v then (1 : ℕ) else 0) +
          (∑ v ∈ Iᶜ, ∑ u ∈ Iᶜ, if H.Adj u v ∧ c u ≠ c v then (1 : ℕ) else 0) := by
        rw [← sum_union disjoint_compl_right, union_compl]
      have hzero : (∑ v ∈ Iᶜ, ∑ u ∈ Iᶜ, if H.Adj u v ∧ c u ≠ c v then (1 : ℕ) else 0) = 0 :=
        sum_eq_zero fun v hv => sum_eq_zero fun u hu => by
          have hvn : v ∉ I := mem_compl.1 hv
          have hun : u ∉ I := mem_compl.1 hu
          simp [c, hvn, hun]
      rw [hpart, hzero, add_zero]
      apply sum_congr rfl; intro v hv
      have hcompl : (∑ u ∈ Iᶜ, if H.Adj u v ∧ c u ≠ c v then (1 : ℕ) else 0) =
          ∑ u : Fin 24, if H.Adj v u then (1 : ℕ) else 0 := by
        rw [← sum_subset (subset_univ Iᶜ)]
        · apply sum_congr rfl; intro u hu
          have hun : u ∉ I := mem_compl.1 hu
          simp [c, hv, hun, H.adj_comm u v]
        · intro u _ hu
          have huI : u ∈ I := by simpa using hu
          simp [hI v hv u huI]
      rw [hcompl, ← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, card_filter]
    rw [hsplit, h1, h2]; omega
  have hsum : bad24 H c +
      (∑ u : Fin 24, ∑ v : Fin 24, if H.Adj u v ∧ c u ≠ c v then (1 : ℕ) else 0) =
      ∑ u : Fin 24, ∑ v : Fin 24, if H.Adj u v then (1 : ℕ) else 0 := by
    unfold bad24
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro u _
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro v _
    by_cases h1 : H.Adj u v <;> by_cases h2 : c u = c v <;> simp [h1, h2]
  have hb := hcore c
  have heven : 2 ∣ bad24 H c := by rw [bad24_eq_twice_card]; exact dvd_mul_right _ _
  omega

private lemma edge_cap_quad24 (H : SimpleGraph (Fin 24)) (tri : H.CliqueFree 3) (d : ℕ)
    (hcore : ∀ c : Fin 24 → Bool, 50 < bad24 H c + 2 * (d / 2)) :
    H.edgeFinset.card * H.edgeFinset.card + 144 * (26 - d / 2) ≤ 144 * H.edgeFinset.card := by
  have hnbhd : ∀ v : Fin 24, (∑ u ∈ H.neighborFinset v, H.degree u) + (26 - d / 2) ≤ H.edgeFinset.card := by
    intro v
    exact indep_deg_sum_cap24 H d hcore (H.neighborFinset v) fun a ha b hb hab =>
      tf24 tri ((mem_neighborFinset _ _ _).1 ha) ((mem_neighborFinset _ _ _).1 hb) hab
  have hsum := sum_le_sum (s := (univ : Finset (Fin 24))) (fun v _ => hnbhd v)
  simp only [sum_add_distrib, square_sum24, sum_const, card_univ, Fintype.card_fin,
    Nat.nsmul_eq_mul] at hsum
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 24))) (f := fun v => H.degree v)
  rw [H.sum_degrees_eq_twice_card_edges] at hcs
  simp only [card_univ, Fintype.card_fin] at hcs
  nlinarith

private lemma twin_adj24 {H : SimpleGraph (Fin 24)} {u v : Fin 24}
    (same : H.neighborFinset u = H.neighborFinset v) (w : Fin 24) :
    H.Adj u w ↔ H.Adj v w := by
  simpa only [H.mem_neighborFinset] using
    (show w ∈ H.neighborFinset u ↔ w ∈ H.neighborFinset v by rw [same])

private lemma three_classes_in_nbhd24 (H : SimpleGraph (Fin 24))
    (hmax : H.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), H ≤ K → K.CliqueFree 3 → K = H)
    (hnoC5 : ∀ y : Fin 24, ¬ ∃ g : Fin 24 → Fin 5, ∀ u v, u ≠ y → v ≠ y → H.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u)
    (x : Fin 24) :
    3 ≤ ((H.neighborFinset x).image (fun u => H.neighborFinset u)).card := by
  set S := (H.neighborFinset x).image (fun u => H.neighborFinset u)
  have hNx_ne : (H.neighborFinset x).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hne : x ≠ x + 1 := by intro h; have := congrArg Fin.val h; omega
    have hna : ¬ H.Adj x (x + 1) := fun h => by
      have : x + 1 ∈ H.neighborFinset x := (mem_neighborFinset _ _ _).2 h
      rw [hempty] at this; exact notMem_empty _ this
    obtain ⟨w, hxw, _⟩ := common_nbr_of_max24 hmax hne hna
    have : w ∈ H.neighborFinset x := (mem_neighborFinset _ _ _).2 hxw
    rw [hempty] at this; exact notMem_empty _ this
  by_contra! hlt
  have hS_pos : 1 ≤ S.card := card_pos.2 (hNx_ne.image _)
  have hS_cases : S.card = 1 ∨ S.card = 2 := by omega
  rcases hS_cases with hS1 | hS2
  · obtain ⟨y, hy⟩ := hNx_ne
    have hall : ∀ w ∈ H.neighborFinset x, H.neighborFinset w = H.neighborFinset y := by
      intro w hw
      have h1 : H.neighborFinset w ∈ S := mem_image_of_mem _ hw
      have h2 : H.neighborFinset y ∈ S := mem_image_of_mem _ hy
      exact Finset.card_le_one.1 (by omega) _ h1 _ h2
    have hxy : H.Adj x y := (mem_neighborFinset _ _ _).1 hy
    apply hnoC5 0
    refine ⟨fun u => if H.Adj y u then 0 else 1, fun u v _ _ huv => ?_⟩
    by_cases hu : H.Adj y u <;> by_cases hv : H.Adj y v
    · exact (tf24 hmax.1 hu hv huv).elim
    · simp [hu, hv]
    · simp [hu, hv]
    · exfalso
      have hux : u ≠ x := fun h => hu (h ▸ hxy.symm)
      have hvx : v ≠ x := fun h => hv (h ▸ hxy.symm)
      have huNx : H.Adj x u := by
        by_contra hna
        obtain ⟨w, hxw, huw⟩ := common_nbr_of_max24 hmax hux.symm hna
        have hwy := hall w ((mem_neighborFinset _ _ _).2 hxw)
        exact hu ((twin_adj24 hwy u).1 huw.symm)
      have hvNx : H.Adj x v := by
        by_contra hna
        obtain ⟨w, hxw, hvw⟩ := common_nbr_of_max24 hmax hvx.symm hna
        have hwy := hall w ((mem_neighborFinset _ _ _).2 hxw)
        exact hv ((twin_adj24 hwy v).1 hvw.symm)
      exact tf24 hmax.1 huNx hvNx huv
  · obtain ⟨Aset, Bset, hAB_ne, hSeq⟩ := Finset.card_eq_two.1 hS2
    have hAmem : Aset ∈ S := by rw [hSeq]; simp
    have hBmem : Bset ∈ S := by rw [hSeq]; simp
    obtain ⟨y, hy, hNy⟩ := mem_image.1 hAmem
    obtain ⟨z, hz, hNz⟩ := mem_image.1 hBmem
    have hxy : H.Adj x y := (mem_neighborFinset _ _ _).1 hy
    have hxz : H.Adj x z := (mem_neighborFinset _ _ _).1 hz
    have hdiff : H.neighborFinset y ≠ H.neighborFinset z := by rw [hNy, hNz]; exact hAB_ne
    have hnbrs : ∀ v, H.Adj x v →
        H.neighborFinset v = H.neighborFinset y ∨ H.neighborFinset v = H.neighborFinset z := by
      intro v hxv
      have hvS : H.neighborFinset v ∈ S := mem_image_of_mem _ ((mem_neighborFinset _ _ _).2 hxv)
      rw [hSeq, mem_insert, mem_singleton] at hvS
      rwa [hNy, hNz]
    let A (u : Fin 24) := H.neighborFinset u = H.neighborFinset y
    let B (u : Fin 24) := H.neighborFinset u = H.neighborFinset z
    let L (u : Fin 24) := H.Adj y u
    let R (u : Fin 24) := H.Adj z u
    let g (u : Fin 24) : Fin 5 :=
      if A u then 1 else if B u then 4 else if L u then (if R u then 0 else 2) else 3
    have hyz : ¬ H.Adj y z := fun h => tf24 hmax.1 hxy hxz h
    have hsep (u : Fin 24) (a : A u) (b : B u) : False := hdiff (a.symm.trans b)
    have hAabs (u : Fin 24) (h : A u) : ¬ L u ∧ ¬ R u :=
      ⟨fun e => H.loopless.irrefl y ((twin_adj24 h y).1 e.symm),
       fun e => hyz ((twin_adj24 h z).1 e.symm)⟩
    have hBabs (u : Fin 24) (h : B u) : ¬ L u ∧ ¬ R u :=
      ⟨fun e => hyz ((twin_adj24 h y).1 e.symm).symm,
       fun e => H.loopless.irrefl z ((twin_adj24 h z).1 e.symm)⟩
    have hcov (u : Fin 24) (nA : ¬ A u) (nB : ¬ B u) : L u ∨ R u := by
      by_cases eq : u = x
      · subst eq; exact Or.inl hxy.symm
      · have hno : ¬ H.Adj x u := fun h => (hnbrs u h).elim nA nB
        obtain ⟨w, hxw, huw⟩ := common_nbr_of_max24 hmax (Ne.symm eq) hno
        rcases hnbrs w hxw with h1 | h2
        · exact Or.inl ((twin_adj24 h1 u).1 huw.symm)
        · exact Or.inr ((twin_adj24 h2 u).1 huw.symm)
    have hleft (u v : Fin 24) (au : A u) (e : H.Adj u v) : g u + 1 = g v ∨ g v + 1 = g u := by
      have lv : L v := (twin_adj24 au v).1 e
      have nAv : ¬ A v := fun h => (hAabs v h).1 lv
      have nBv : ¬ B v := fun h => (hBabs v h).1 lv
      by_cases rv : R v <;> simp [g, au, nAv, nBv, lv, rv]
    have hright (u v : Fin 24) (bu : B u) (e : H.Adj u v) : g u + 1 = g v ∨ g v + 1 = g u := by
      have nAu : ¬ A u := fun h => hsep u h bu
      have rv : R v := (twin_adj24 bu v).1 e
      have nAv : ¬ A v := fun h => (hAabs v h).2 rv
      have nBv : ¬ B v := fun h => (hBabs v h).2 rv
      by_cases lv : L v <;> simp [g, bu, nAu, nAv, nBv, rv, lv]
    apply hnoC5 0
    refine ⟨g, fun u v _ _ e => ?_⟩
    by_cases au : A u
    · exact hleft u v au e
    by_cases bu : B u
    · exact hright u v bu e
    by_cases av : A v
    · exact (hleft v u av e.symm).symm
    by_cases bv : B v
    · exact (hright v u bv e.symm).symm
    rcases hcov u au bu with lu | ru
    · have nlv : ¬ L v := fun lv => tf24 hmax.1 lu lv e
      have rv := (hcov v av bv).resolve_left nlv
      have nru : ¬ R u := fun r => tf24 hmax.1 r rv e
      simp [g, au, bu, av, bv, lu, nlv, nru]
    · have nrv : ¬ R v := fun rv => tf24 hmax.1 ru rv e
      have lv := (hcov v av bv).resolve_right nrv
      have nlu : ¬ L u := fun lu => tf24 hmax.1 lu lv e
      simp [g, au, bu, av, bv, nrv, lv, nlu]

/- ## Step 6: Reduction from dense `Fin 25` to maximal triangle-free `Fin 24` -/


private lemma complement_edge_identity (H : SimpleGraph (Fin 24)) (S : Finset (Fin 24)) :
    2 * (H.edgeFinset.card - (H.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ S)).card) +
      (∑ x ∈ Sᶜ, ∑ y ∈ Sᶜ, if H.Adj x y then (1 : ℕ) else 0) =
      2 * (∑ w ∈ Sᶜ, H.degree w) := by
  have hsub : H.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ S) ⊆ H.edgeFinset := filter_subset _ _
  have hcard_le : (H.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ S)).card ≤ H.edgeFinset.card :=
    card_le_card hsub
  have hS_eq : (∑ x ∈ S, ∑ y ∈ S, if H.Adj x y then (1 : ℕ) else 0) =
      2 * (H.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ S)).card := by
    let M : SimpleGraph (Fin 24) :=
      { Adj := fun a b => H.Adj a b ∧ a ∈ S ∧ b ∈ S
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun a h => H.loopless.irrefl a h.1⟩ }
    have hM : M.edgeFinset = H.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ S) := by
      ext e; induction e using Sym2.ind with
      | h a b =>
        simp only [mem_edgeFinset, mem_filter, Sym2.mem_iff]
        constructor
        · rintro ⟨h1, h2, h3⟩; refine ⟨h1, ?_⟩; rintro z (rfl | rfl) <;> assumption
        · rintro ⟨h1, h2⟩; exact ⟨h1, h2 a (Or.inl rfl), h2 b (Or.inr rfl)⟩
    rw [← hM, ← OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum M]
    rw [← sum_subset (subset_univ S)]
    · apply sum_congr rfl; intro a ha
      rw [← sum_subset (subset_univ S)]
      · apply sum_congr rfl; intro b hb; simp [M, ha, hb]
      · intro b _ hb; simp [M, hb]
    · intro a _ ha; apply sum_eq_zero; intro b _; simp [M, ha]
  have htot : (∑ x : Fin 24, ∑ y : Fin 24, if H.Adj x y then (1 : ℕ) else 0) =
      2 * H.edgeFinset.card := OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum H
  have hdisj : Disjoint S Sᶜ := disjoint_compl_right
  have hunion : S ∪ Sᶜ = univ := union_compl S
  have hsplit : (∑ x : Fin 24, ∑ y : Fin 24, if H.Adj x y then (1 : ℕ) else 0) =
      (∑ x ∈ S, ∑ y ∈ S, if H.Adj x y then (1 : ℕ) else 0) +
      (∑ x ∈ S, ∑ y ∈ Sᶜ, if H.Adj x y then (1 : ℕ) else 0) +
      (∑ x ∈ Sᶜ, ∑ y ∈ S, if H.Adj x y then (1 : ℕ) else 0) +
      (∑ x ∈ Sᶜ, ∑ y ∈ Sᶜ, if H.Adj x y then (1 : ℕ) else 0) := by
    rw [← hunion, sum_union hdisj]
    simp_rw [sum_union hdisj]
    rw [sum_add_distrib, sum_add_distrib]; omega
  have hSW : (∑ x ∈ S, ∑ y ∈ Sᶜ, if H.Adj x y then (1 : ℕ) else 0) =
      ∑ x ∈ Sᶜ, ∑ y ∈ S, if H.Adj x y then (1 : ℕ) else 0 := by
    rw [sum_comm]; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; simp [H.adj_comm y x]
  have hWdeg : (∑ x ∈ Sᶜ, ∑ y ∈ S, if H.Adj x y then (1 : ℕ) else 0) +
      (∑ x ∈ Sᶜ, ∑ y ∈ Sᶜ, if H.Adj x y then (1 : ℕ) else 0) = ∑ w ∈ Sᶜ, H.degree w := by
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro w _
    rw [← sum_union hdisj, hunion, ← H.card_neighborFinset_eq_degree,
      H.neighborFinset_eq_filter, card_filter]
  omega

private lemma edge_deg_sum_le20 (H : SimpleGraph (Fin 24)) (tri : H.CliqueFree 3)
    (hmaxdeg : ∀ v : Fin 24, H.degree v ≤ 12)
    (hecut : ∀ u v : Fin 24, H.Adj u v →
      (H.edgeFinset.filter (fun e =>
        ∀ z ∈ e, z ∈ H.neighborFinset u ∪ H.neighborFinset v)).card + 44 ≤ H.edgeFinset.card)
    {u v : Fin 24} (huv : H.Adj u v) : H.degree u + H.degree v ≤ 20 := by
  set S := H.neighborFinset u ∪ H.neighborFinset v
  have hdisj : Disjoint (H.neighborFinset u) (H.neighborFinset v) := by
    rw [Finset.disjoint_left]; intro w hwu hwv
    exact tf24 tri huv ((mem_neighborFinset _ _ _).1 hwu) ((mem_neighborFinset _ _ _).1 hwv)
  have hScard : S.card = H.degree u + H.degree v := by
    rw [card_union_of_disjoint hdisj, H.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree]
  have hWcard : Sᶜ.card + (H.degree u + H.degree v) = 24 := by
    rw [card_compl, Fintype.card_fin, hScard]
    have : S.card ≤ 24 := by simpa using card_le_univ S
    omega
  have hid := complement_edge_identity H S
  have hsum : ∑ w ∈ Sᶜ, H.degree w ≤ Sᶜ.card * 12 := by
    calc _ ≤ ∑ _w ∈ Sᶜ, (12 : ℕ) := sum_le_sum fun w _ => hmaxdeg w
      _ = Sᶜ.card * 12 := by simp
  have he : (H.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ S)).card + 44 ≤ H.edgeFinset.card :=
    hecut u v huv
  omega

private lemma deg8_edge_deg_sum_le19 (H : SimpleGraph (Fin 24)) (tri : H.CliqueFree 3)
    (hmaxdeg11 : ∀ v : Fin 24, H.degree v ≤ 11)
    (hecut44 : ∀ u v : Fin 24, H.Adj u v →
      (H.edgeFinset.filter (fun e =>
        ∀ z ∈ e, z ∈ H.neighborFinset u ∪ H.neighborFinset v)).card + 44 ≤ H.edgeFinset.card)
    (hbad42 : ∀ c : Fin 24 → Bool, 42 < bad24 H c)
    {u v : Fin 24} (huv : H.Adj u v) : H.degree u + H.degree v ≤ 19 := by
  set A := H.neighborFinset u
  set B := H.neighborFinset v
  set S := A ∪ B
  set W := Sᶜ
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro w hwu hwv
    exact tf24 tri huv ((mem_neighborFinset _ _ _).1 hwu) ((mem_neighborFinset _ _ _).1 hwv)
  have hScard : S.card = H.degree u + H.degree v := by
    rw [card_union_of_disjoint hAB_disj, H.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree]
  have hWcard : W.card + (H.degree u + H.degree v) = 24 := by
    rw [card_compl, Fintype.card_fin, hScard]
    have : S.card ≤ 24 := by simpa using card_le_univ S
    omega
  have hid : 2 * (H.edgeFinset.card - (H.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ S)).card) +
      (∑ x ∈ W, ∑ y ∈ W, if H.Adj x y then (1 : ℕ) else 0) = 2 * (∑ w ∈ W, H.degree w) :=
    complement_edge_identity H S
  have hsum : ∑ w ∈ W, H.degree w ≤ W.card * 11 := by
    calc _ ≤ ∑ _w ∈ W, (11 : ℕ) := sum_le_sum fun w _ => hmaxdeg11 w
      _ = W.card * 11 := by simp
  have he : (H.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ S)).card + 44 ≤ H.edgeFinset.card :=
    hecut44 u v huv
  by_contra! hgt
  have hW4 : W.card = 4 := by omega
  have hWW0 : (∑ x ∈ W, ∑ y ∈ W, if H.Adj x y then (1 : ℕ) else 0) = 0 := by omega
  have hW_indep : ∀ x ∈ W, ∀ y ∈ W, ¬ H.Adj x y := by
    intro x hx y hy hxy
    have hpos : 0 < ∑ a ∈ W, ∑ b ∈ W, if H.Adj a b then (1 : ℕ) else 0 :=
      sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, hx, sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨y, hy, by simp [hxy]⟩⟩
    omega
  have hA_indep : ∀ x ∈ A, ∀ y ∈ A, ¬ H.Adj x y := fun x hx y hy hxy =>
    tf24 tri ((mem_neighborFinset _ _ _).1 hx) ((mem_neighborFinset _ _ _).1 hy) hxy
  have hB_indep : ∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y := fun x hx y hy hxy =>
    tf24 tri ((mem_neighborFinset _ _ _).1 hx) ((mem_neighborFinset _ _ _).1 hy) hxy
  let c0 (w : Fin 24) : Bool :=
    if w ∈ A then true
    else if w ∈ B then false
    else decide ((A.filter (H.Adj w)).card < (B.filter (H.Adj w)).card)
  have hSW_disj : Disjoint S W := disjoint_compl_right
  have hSW_union : S ∪ W = univ := union_compl S
  have hS_zero : (∑ x ∈ S, ∑ y ∈ S, if H.Adj x y ∧ c0 x = c0 y then (1 : ℕ) else 0) = 0 := by
    apply sum_eq_zero; intro x hx; apply sum_eq_zero; intro y hy
    suffices ¬ (H.Adj x y ∧ c0 x = c0 y) by simp [this]
    rintro ⟨hxy, hcxy⟩
    rcases mem_union.1 hx with hxA | hxB <;> rcases mem_union.1 hy with hyA | hyB
    · exact hA_indep x hxA y hyA hxy
    · have hynA : y ∉ A := Finset.disjoint_right.1 hAB_disj hyB
      simp [c0, hxA, hynA, hyB] at hcxy
    · have hxnA : x ∉ A := Finset.disjoint_right.1 hAB_disj hxB
      simp [c0, hxnA, hxB, hyA] at hcxy
    · exact hB_indep x hxB y hyB hxy
  have hW_zero : (∑ x ∈ W, ∑ y ∈ W, if H.Adj x y ∧ c0 x = c0 y then (1 : ℕ) else 0) = 0 :=
    sum_eq_zero fun x hx => sum_eq_zero fun y hy => if_neg (fun h => hW_indep x hx y hy h.1)
  have hWS : (∑ w ∈ W, ∑ y ∈ S, if H.Adj w y ∧ c0 w = c0 y then (1 : ℕ) else 0) ≤ 20 := by
    calc _ ≤ ∑ _w ∈ W, (5 : ℕ) := by
          apply sum_le_sum; intro w hw
          have hwS : w ∉ S := mem_compl.1 hw
          have hwA : w ∉ A := fun h => hwS (mem_union_left B h)
          have hwB : w ∉ B := fun h => hwS (mem_union_right A h)
          rw [sum_union hAB_disj]
          have hcA : ∀ y ∈ A, c0 y = true := fun y hy => by simp [c0, hy]
          have hcB : ∀ y ∈ B, c0 y = false := fun y hy => by
            have hynA : y ∉ A := Finset.disjoint_right.1 hAB_disj hy
            simp [c0, hynA, hy]
          have hcw : c0 w = decide ((A.filter (H.Adj w)).card < (B.filter (H.Adj w)).card) := by
            simp [c0, hwA, hwB]
          have hApart : (∑ y ∈ A, if H.Adj w y ∧ c0 w = c0 y then (1 : ℕ) else 0) =
              if c0 w = true then (A.filter (H.Adj w)).card else 0 := by
            by_cases hct : c0 w = true
            · simp only [hct, ↓reduceIte, card_filter]
              apply sum_congr rfl; intro y hy; simp [hcA y hy]
            · simp only [hct]
              apply sum_eq_zero; intro y hy; simp [hcA y hy]
          have hBpart : (∑ y ∈ B, if H.Adj w y ∧ c0 w = c0 y then (1 : ℕ) else 0) =
              if c0 w = false then (B.filter (H.Adj w)).card else 0 := by
            by_cases hcf : c0 w = false
            · simp only [hcf, ↓reduceIte, card_filter]
              apply sum_congr rfl; intro y hy; simp [hcB y hy]
            · simp only [hcf]
              apply sum_eq_zero; intro y hy; simp [hcB y hy]
          have hsumAB : (A.filter (H.Adj w)).card + (B.filter (H.Adj w)).card ≤ 11 := by
            rw [← card_union_of_disjoint (hAB_disj.mono (filter_subset _ _) (filter_subset _ _))]
            have hsub : A.filter (H.Adj w) ∪ B.filter (H.Adj w) ⊆ H.neighborFinset w := by
              intro y hy
              rcases mem_union.1 hy with h | h <;> exact (mem_neighborFinset _ _ _).2 (mem_filter.1 h).2
            have := card_le_card hsub
            rw [H.card_neighborFinset_eq_degree] at this
            have := hmaxdeg11 w
            omega
          rw [hApart, hBpart, hcw]
          by_cases hlt : (A.filter (H.Adj w)).card < (B.filter (H.Adj w)).card <;> simp [hlt] <;> omega
      _ = 20 := by simp [hW4]
  have hSW_eq : (∑ y ∈ S, ∑ w ∈ W, if H.Adj y w ∧ c0 y = c0 w then (1 : ℕ) else 0) =
      ∑ w ∈ W, ∑ y ∈ S, if H.Adj w y ∧ c0 w = c0 y then (1 : ℕ) else 0 := by
    rw [sum_comm]
    apply sum_congr rfl; intro w _; apply sum_congr rfl; intro y _
    exact if_congr (by rw [H.adj_comm y w, eq_comm]) rfl rfl
  have hbad := hbad42 c0
  unfold bad24 at hbad
  rw [← hSW_union, sum_union hSW_disj] at hbad
  simp_rw [sum_union hSW_disj] at hbad
  rw [sum_add_distrib, sum_add_distrib, hS_zero, hW_zero, hSW_eq] at hbad
  omega

private lemma deg8_maxDeg10 (H : SimpleGraph (Fin 24)) (tri : H.CliqueFree 3)
    (h8 : ∀ v : Fin 24, 8 ≤ H.degree v)
    (hmaxdeg11 : ∀ v : Fin 24, H.degree v ≤ 11)
    (hedgesum : ∀ u v : Fin 24, H.Adj u v → H.degree u + H.degree v ≤ 19)
    (hindep22 : ∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) →
      (∑ u ∈ I, H.degree u) + 22 ≤ H.edgeFinset.card) :
    ∀ v : Fin 24, H.degree v ≤ 10 := by
  intro v0
  by_contra! hgt
  have hv0 : H.degree v0 = 11 := by have := hmaxdeg11 v0; omega
  let V11 := univ.filter (fun u : Fin 24 => H.degree u = 11)
  let V10 := univ.filter (fun u : Fin 24 => H.degree u = 10)
  let V9 := univ.filter (fun u : Fin 24 => H.degree u = 9)
  let V8 := univ.filter (fun u : Fin 24 => H.degree u = 8)
  have h11_10_indep : ∀ x ∈ V11 ∪ V10, ∀ y ∈ V11 ∪ V10, ¬ H.Adj x y := by
    intro x hx y hy hxy
    have hs := hedgesum x y hxy
    simp only [V11, V10, mem_union, mem_filter, mem_univ, true_and] at hx hy
    omega
  have hI_cap := hindep22 (V11 ∪ V10) h11_10_indep
  have hd_11_10 : Disjoint V11 V10 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [V11, V10, mem_filter] at h1 h2; omega
  have hI_sum : ∑ u ∈ V11 ∪ V10, H.degree u = 11 * V11.card + 10 * V10.card := by
    rw [sum_union hd_11_10]
    have s11 : ∑ u ∈ V11, H.degree u = 11 * V11.card := by
      rw [sum_congr rfl (fun u hu => (mem_filter.1 hu).2), sum_const, smul_eq_mul]; ring
    have s10 : ∑ u ∈ V10, H.degree u = 10 * V10.card := by
      rw [sum_congr rfl (fun u hu => (mem_filter.1 hu).2), sum_const, smul_eq_mul]; ring
    rw [s11, s10]
  have hNv0_sub : H.neighborFinset v0 ⊆ V8 := by
    intro u hu
    have h1 := hedgesum v0 u ((mem_neighborFinset _ _ _).1 hu)
    have h2 := h8 u
    exact mem_filter.2 ⟨mem_univ _, by omega⟩
  have hd8_ge11 : 11 ≤ V8.card := by
    have := card_le_card hNv0_sub
    rw [H.card_neighborFinset_eq_degree, hv0] at this; exact this
  have he_ge110 : 110 ≤ H.edgeFinset.card := by
    have hN := hindep22 (H.neighborFinset v0) fun a ha b hb hab =>
      tf24 tri ((mem_neighborFinset _ _ _).1 ha) ((mem_neighborFinset _ _ _).1 hb) hab
    have hlo : 88 ≤ ∑ u ∈ H.neighborFinset v0, H.degree u := by
      calc 88 = ∑ _u ∈ H.neighborFinset v0, (8 : ℕ) := by
            rw [sum_const, H.card_neighborFinset_eq_degree, hv0, smul_eq_mul]
        _ ≤ ∑ u ∈ H.neighborFinset v0, H.degree u := sum_le_sum fun u _ => h8 u
    omega
  have hpart_disj : Disjoint (V11 ∪ V10) (V9 ∪ V8) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [V11, V10, V9, V8, mem_union, mem_filter] at h1 h2; omega
  have hd_9_8 : Disjoint V9 V8 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [V9, V8, mem_filter] at h1 h2; omega
  have hunion : (V11 ∪ V10) ∪ (V9 ∪ V8) = univ := by
    ext u
    simp only [V11, V10, V9, V8, mem_union, mem_filter, mem_univ, true_and, iff_true]
    have := h8 u; have := hmaxdeg11 u; omega
  have hcard_tot : V11.card + V10.card + V9.card + V8.card = 24 := by
    have hc := congrArg Finset.card hunion
    rw [card_union_of_disjoint hpart_disj, card_union_of_disjoint hd_11_10,
      card_union_of_disjoint hd_9_8, card_univ, Fintype.card_fin] at hc
    omega
  have hdeg_tot : 11 * V11.card + 10 * V10.card + 9 * V9.card + 8 * V8.card = 2 * H.edgeFinset.card := by
    rw [← H.sum_degrees_eq_twice_card_edges, ← hunion,
      sum_union hpart_disj, hI_sum, sum_union hd_9_8]
    have s9 : ∑ u ∈ V9, H.degree u = 9 * V9.card := by
      rw [sum_congr rfl (fun u hu => (mem_filter.1 hu).2), sum_const, smul_eq_mul]; ring
    have s8 : ∑ u ∈ V8, H.degree u = 8 * V8.card := by
      rw [sum_congr rfl (fun u hu => (mem_filter.1 hu).2), sum_const, smul_eq_mul]; ring
    rw [s9, s8]; omega
  have hV11_to_V8 : (∑ u ∈ V11, ∑ v ∈ V8, if H.Adj u v then (1 : ℕ) else 0) = 11 * V11.card := by
    calc _ = ∑ u ∈ V11, H.degree u := by
            apply sum_congr rfl; intro u hu
            have hu11 : H.degree u = 11 := (mem_filter.1 hu).2
            rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, card_filter]
            exact sum_subset (subset_univ V8) fun v _ hv => if_neg fun huv => by
              have := hedgesum u v huv; have := h8 v
              exact hv (mem_filter.2 ⟨mem_univ _, by omega⟩)
      _ = 11 * V11.card := by
            rw [sum_congr rfl (fun u hu => (mem_filter.1 hu).2), sum_const, smul_eq_mul]; ring
  have hV9_split : 9 * V9.card =
      (∑ u ∈ V9, ∑ v ∈ V9, if H.Adj u v then (1 : ℕ) else 0) +
      (∑ u ∈ V9, ∑ v ∈ V8, if H.Adj u v then (1 : ℕ) else 0) +
      (∑ u ∈ V9, ∑ v ∈ V10, if H.Adj u v then (1 : ℕ) else 0) := by
    have hs : 9 * V9.card = ∑ u ∈ V9, ∑ v : Fin 24, if H.Adj u v then (1 : ℕ) else 0 := by
      have h1 : ∑ u ∈ V9, H.degree u = 9 * V9.card := by
        rw [sum_congr rfl (fun u hu => (mem_filter.1 hu).2), sum_const, smul_eq_mul]; ring
      rw [← h1]
      apply sum_congr rfl; intro u _
      rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, card_filter]
    rw [hs]
    have hV9_V11 : (∑ u ∈ V9, ∑ v ∈ V11, if H.Adj u v then (1 : ℕ) else 0) = 0 :=
      sum_eq_zero fun u hu => sum_eq_zero fun v hv => if_neg fun huv => by
        have := hedgesum u v huv
        have h1 := (mem_filter.1 hu).2; have h2 := (mem_filter.1 hv).2; omega
    have h1 : ∀ u ∈ V9, (∑ v : Fin 24, if H.Adj u v then (1 : ℕ) else 0) =
        (∑ v ∈ V11, if H.Adj u v then (1 : ℕ) else 0) +
        (∑ v ∈ V10, if H.Adj u v then (1 : ℕ) else 0) +
        (∑ v ∈ V9, if H.Adj u v then (1 : ℕ) else 0) +
        (∑ v ∈ V8, if H.Adj u v then (1 : ℕ) else 0) := fun u _ => by
      rw [← hunion, sum_union hpart_disj, sum_union hd_11_10, sum_union hd_9_8]; omega
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, sum_add_distrib, hV9_V11]; omega
  have hV9_in : (∑ u ∈ V9, ∑ v ∈ V9, if H.Adj u v then (1 : ℕ) else 0) ≤ V9.card * (V9.card - 1) := by
    calc _ ≤ ∑ u ∈ V9, ∑ v ∈ V9, (if u = v then (0 : ℕ) else 1) := by
            apply sum_le_sum; intro u _; apply sum_le_sum; intro v _
            by_cases heq : u = v
            · subst heq; simp
            · simp [heq]; split_ifs <;> omega
      _ = ∑ u ∈ V9, (V9.card - 1) := by
            apply sum_congr rfl; intro u hu
            rw [← sum_erase_add _ _ hu, if_pos rfl, add_zero]
            have : ∑ v ∈ V9.erase u, (if u = v then (0 : ℕ) else 1) = ∑ _v ∈ V9.erase u, (1 : ℕ) :=
              sum_congr rfl fun v hv => if_neg (Ne.symm (mem_erase.1 hv).1)
            rw [this, sum_const, card_erase_of_mem hu, smul_eq_mul, mul_one]
      _ = V9.card * (V9.card - 1) := by rw [sum_const, smul_eq_mul]
  have hV8_cap : (∑ u ∈ V11, ∑ v ∈ V8, if H.Adj u v then (1 : ℕ) else 0) +
      (∑ u ∈ V9, ∑ v ∈ V8, if H.Adj u v then (1 : ℕ) else 0) ≤ 8 * V8.card := by
    have hd11_9 : Disjoint V11 V9 := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [V11, V9, mem_filter] at h1 h2; omega
    rw [← sum_union hd11_9, sum_comm]
    calc _ ≤ ∑ v ∈ V8, ∑ u : Fin 24, if H.Adj v u then (1 : ℕ) else 0 := by
            apply sum_le_sum; intro v _
            have hcomm : (∑ u ∈ V11 ∪ V9, if H.Adj u v then (1 : ℕ) else 0) =
                ∑ u ∈ V11 ∪ V9, if H.Adj v u then (1 : ℕ) else 0 :=
              sum_congr rfl fun u _ => by simp [H.adj_comm u v]
            rw [hcomm]; exact sum_le_sum_of_subset (subset_univ _)
      _ = ∑ v ∈ V8, H.degree v := sum_congr rfl fun v _ => by
            rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, card_filter]
      _ = 8 * V8.card := by
            rw [sum_congr rfl (fun v hv => (mem_filter.1 hv).2), sum_const, smul_eq_mul]; ring
  have hV10_cap : (∑ u ∈ V9, ∑ v ∈ V10, if H.Adj u v then (1 : ℕ) else 0) ≤ 10 * V10.card := by
    rw [sum_comm]
    calc _ ≤ ∑ v ∈ V10, ∑ u : Fin 24, if H.Adj v u then (1 : ℕ) else 0 := by
            apply sum_le_sum; intro v _
            have hcomm : (∑ u ∈ V9, if H.Adj u v then (1 : ℕ) else 0) =
                ∑ u ∈ V9, if H.Adj v u then (1 : ℕ) else 0 :=
              sum_congr rfl fun u _ => by simp [H.adj_comm u v]
            rw [hcomm]; exact sum_le_sum_of_subset (subset_univ _)
      _ = ∑ v ∈ V10, H.degree v := sum_congr rfl fun v _ => by
            rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, card_filter]
      _ = 10 * V10.card := by
            rw [sum_congr rfl (fun v hv => (mem_filter.1 hv).2), sum_const, smul_eq_mul]; ring
  have hv9_le5 : V9.card ≤ 5 := by omega
  have hV9_in_lin : V9.card * (V9.card - 1) ≤ 4 * V9.card := by
    have : V9.card * (V9.card - 1) ≤ V9.card * 4 := Nat.mul_le_mul_left V9.card (by omega)
    omega
  omega

private lemma deg8_edge_le112 (H : SimpleGraph (Fin 24))
    (hex8 : ∃ y : Fin 24, H.degree y = 8)
    (hmaxdeg10 : ∀ v : Fin 24, H.degree v ≤ 10)
    (hedgesum : ∀ u v : Fin 24, H.Adj u v → H.degree u + H.degree v ≤ 19)
    (hindep22 : ∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) →
      (∑ u ∈ I, H.degree u) + 22 ≤ H.edgeFinset.card) :
    H.edgeFinset.card ≤ 112 := by
  let V10 := univ.filter (fun u : Fin 24 => H.degree u = 10)
  have hV10_indep : ∀ x ∈ V10, ∀ y ∈ V10, ¬ H.Adj x y := fun x hx y hy hxy => by
    have := hedgesum x y hxy
    have h1 := (mem_filter.1 hx).2; have h2 := (mem_filter.1 hy).2; omega
  have hcap := hindep22 V10 hV10_indep
  have hV10_sum : ∑ u ∈ V10, H.degree u = 10 * V10.card := by
    rw [sum_congr rfl (fun u hu => (mem_filter.1 hu).2), sum_const, smul_eq_mul]; ring
  obtain ⟨y, hy8⟩ := hex8
  have hy_not10 : y ∉ V10 := by simp [V10, hy8]
  have hdeg_le : 2 * H.edgeFinset.card ≤ 215 + V10.card := by
    have hyC : y ∈ V10ᶜ := mem_compl.2 hy_not10
    have hrest : ∑ u ∈ V10ᶜ.erase y, H.degree u ≤ (V10ᶜ.erase y).card * 9 := by
      calc _ ≤ ∑ _u ∈ V10ᶜ.erase y, (9 : ℕ) := by
              apply sum_le_sum; intro u hu
              have huC : u ∉ V10 := mem_compl.1 (mem_erase.1 hu).2
              have hne10 : H.degree u ≠ 10 := fun h => huC (mem_filter.2 ⟨mem_univ _, h⟩)
              have := hmaxdeg10 u; omega
        _ = (V10ᶜ.erase y).card * 9 := by simp
    have hcardC : (V10ᶜ.erase y).card + 1 + V10.card = 24 := by
      have hpos : 0 < V10ᶜ.card := card_pos.2 ⟨y, hyC⟩
      rw [card_compl, Fintype.card_fin] at hpos
      rw [card_erase_of_mem hyC, card_compl, Fintype.card_fin]
      omega
    have htot : 2 * H.edgeFinset.card = 10 * V10.card + (∑ u ∈ V10ᶜ.erase y, H.degree u) + 8 := by
      rw [← H.sum_degrees_eq_twice_card_edges, ← union_compl V10, sum_union disjoint_compl_right,
        hV10_sum, ← sum_erase_add _ _ hyC, hy8]
      omega
    omega
  omega



private lemma reduce_to_24_dense (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (x : Fin 25) (minimal : ∀ u, G.degree x ≤ G.degree u)
    (core : ∀ c : Fin 25 → Bool,
      50 < (∑ u ∈ univ.erase x, ∑ v ∈ univ.erase x, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) +
        2 * (G.degree x / 2))
    (dense : 200 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ)) :
    ∃ (H : SimpleGraph (Fin 24)),
      (H.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), H ≤ K → K.CliqueFree 3 → K = H) ∧
      (∀ u : Fin 24, G.degree x - 1 ≤ H.degree u) ∧
      (univ.filter (fun u : Fin 24 => H.degree u < G.degree x)).card ≤ G.degree x ∧
      100 - G.degree x ≤ H.edgeFinset.card ∧
      (∀ c : Fin 24 → Bool, 50 < bad24 H c + 2 * (G.degree x / 2)) := by
  let U : Finset (Fin 25) := univ.erase x
  have hcardU : Fintype.card U = 24 := by
    simp [U]
  let e : Fin 24 ≃ U := (Fintype.equivFinOfCardEq hcardU).symm
  let inc : Fin 24 ↪ Fin 25 := e.toEmbedding.trans (Function.Embedding.subtype (fun u : Fin 25 => u ∈ U))
  let H₀ : SimpleGraph (Fin 24) := G.comap inc
  have hcf₀ : H₀.CliqueFree 3 := tri.comap (Embedding.comap inc G).isContained
  have hdeg₀ (i : Fin 24) : G.degree (inc i) = H₀.degree i + if G.Adj x (inc i) then 1 else 0 := by
    have h1 : G.degree (inc i) = ∑ j : Fin 25, if G.Adj (inc i) j then 1 else 0 := by
      rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
    have h2 : H₀.degree i = ∑ j : Fin 24, if G.Adj (inc i) (inc j) then 1 else 0 := by
      rw [← H₀.card_neighborFinset_eq_degree, H₀.neighborFinset_eq_filter, card_filter]; rfl
    have h3 : (∑ j : Fin 24, if G.Adj (inc i) (inc j) then 1 else 0) =
        ∑ u ∈ U, if G.Adj (inc i) u then 1 else 0 := by
      exact (Equiv.sum_comp e (fun u : U => if G.Adj (inc i) u.val then (1 : ℕ) else 0)).trans
        (sum_coe_sort U (fun u => if G.Adj (inc i) u then 1 else 0))
    have h4 := sum_erase_add (univ : Finset (Fin 25)) (fun j => if G.Adj (inc i) j then (1 : ℕ) else 0) (mem_univ x)
    rw [h1, h2, h3, ← h4, G.adj_comm (inc i) x]
  have hmin₀ (i : Fin 24) : G.degree x - 1 ≤ H₀.degree i := by
    have hm := minimal (inc i)
    have hd := hdeg₀ i
    split_ifs at hd <;> omega
  have hfew₀ : (univ.filter (fun i : Fin 24 => H₀.degree i < G.degree x)).card ≤ G.degree x := by
    have hsub : (univ.filter (fun i : Fin 24 => H₀.degree i < G.degree x)).image inc ⊆
        G.neighborFinset x := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hu
      have hlt : H₀.degree i < G.degree x := (mem_filter.1 hi).2
      have hm := minimal (inc i)
      have hd := hdeg₀ i
      rw [mem_neighborFinset]
      by_contra hn
      rw [if_neg hn, add_zero] at hd
      omega
    have hcard := card_le_card hsub
    rw [card_image_of_injective _ inc.injective, G.card_neighborFinset_eq_degree] at hcard
    exact hcard
  have hedge₀ : 100 - G.degree x ≤ H₀.edgeFinset.card := by
    have hsum_deg := sum_congr rfl (fun i (_ : i ∈ (univ : Finset (Fin 24))) => hdeg₀ i)
    rw [sum_add_distrib, H₀.sum_degrees_eq_twice_card_edges] at hsum_deg
    have hlhs : (∑ i : Fin 24, G.degree (inc i)) = ∑ u ∈ U, G.degree u :=
      (Equiv.sum_comp e (fun u : U => G.degree u.val)).trans (sum_coe_sort U (fun u => G.degree u))
    have hlhs2 : (∑ u ∈ U, G.degree u) + G.degree x = 2 * G.edgeFinset.card := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      exact sum_erase_add (univ : Finset (Fin 25)) (fun u => G.degree u) (mem_univ x)
    have hrhs : (∑ i : Fin 24, if G.Adj x (inc i) then (1 : ℕ) else 0) = G.degree x := by
      have h1 : (∑ i : Fin 24, if G.Adj x (inc i) then (1 : ℕ) else 0) =
          ∑ u ∈ U, if G.Adj x u then (1 : ℕ) else 0 :=
        (Equiv.sum_comp e (fun u : U => if G.Adj x u.val then (1 : ℕ) else 0)).trans
          (sum_coe_sort U (fun u => if G.Adj x u then (1 : ℕ) else 0))
      have h2 := sum_erase_add (univ : Finset (Fin 25))
        (fun u => if G.Adj x u then (1 : ℕ) else 0) (mem_univ x)
      have h3 : (∑ u : Fin 25, if G.Adj x u then (1 : ℕ) else 0) = G.degree x := by
        rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
      have hdiag : (if G.Adj x x then (1 : ℕ) else 0) = 0 := by simp
      rw [h1]; dsimp [U]; omega
    have hGsum := OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum G
    rw [hlhs, hrhs] at hsum_deg
    have hdense2 : 200 ≤ 2 * G.edgeFinset.card := by
      simpa only [hGsum] using dense
    omega
  have hcore₀ (c : Fin 24 → Bool) : 50 < bad24 H₀ c + 2 * (G.degree x / 2) := by
    let c' (u : Fin 25) : Bool := if h : u ∈ U then c (e.symm ⟨u, h⟩) else false
    have hc' (i : Fin 24) : c' (inc i) = c i := by
      have hi : inc i ∈ U := (e i).property
      dsimp [c', inc]
      rw [dif_pos hi]
      congr 1
      exact e.symm_apply_apply i
    have hsum : (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v ∧ c' u = c' v then (1 : ℕ) else 0) = bad24 H₀ c := by
      have inner (u : U) : (∑ v ∈ U, if G.Adj u.val v ∧ c' u.val = c' v then (1 : ℕ) else 0) =
          ∑ j : Fin 24, if G.Adj u.val (inc j) ∧ c' u.val = c j then (1 : ℕ) else 0 := by
        rw [← sum_coe_sort U (fun v => if G.Adj u.val v ∧ c' u.val = c' v then (1 : ℕ) else 0)]
        rw [← Equiv.sum_comp e (fun v : U => if G.Adj u.val v.val ∧ c' u.val = c' v.val then (1 : ℕ) else 0)]
        apply sum_congr rfl; intro j _
        have hcj : c' (e j).val = c j := hc' j
        simp [inc, hcj]
      rw [← sum_coe_sort U (fun u => ∑ v ∈ U, if G.Adj u v ∧ c' u = c' v then (1 : ℕ) else 0)]
      rw [← Equiv.sum_comp e (fun u : U => ∑ v ∈ U, if G.Adj u.val v ∧ c' u.val = c' v then (1 : ℕ) else 0)]
      unfold bad24
      apply sum_congr rfl; intro i _
      rw [inner (e i)]
      apply sum_congr rfl; intro j _
      have hci : c' (e i).val = c i := hc' i
      simp [H₀, inc, hci]
    have h := core c'
    rw [hsum] at h
    exact h
  obtain ⟨H, hle, hcf, hmax⟩ := exists_maximal_tf24 H₀ hcf₀
  have hedge_mono : H₀.edgeFinset.card ≤ H.edgeFinset.card :=
    card_le_card (fun ed hed => mem_edgeFinset.2 (edgeSet_mono hle (mem_edgeFinset.1 hed)))
  refine ⟨H, ⟨hcf, hmax⟩, fun i => (hmin₀ i).trans (degree_mono24 hle i), ?_, hedge₀.trans hedge_mono, fun c => ?_⟩
  · exact (card_le_card (fun i hi => by
      rw [mem_filter] at hi ⊢
      exact ⟨mem_univ _, lt_of_le_of_lt (degree_mono24 hle i) hi.2⟩)).trans hfew₀
  · have := hcore₀ c
    have := bad24_mono hle c
    omega

end R3H2Dense24
end Dense24Core

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1
open Finset SimpleGraph
open scoped Classical

/-- Subgoal 1 (`Fin 24`, minimum degree 8): maximal triangle-free graph on 24 vertices with
degrees in `[8, 10]`, minimum degree `8`, `d(u) + d(v) ≤ 19` for every edge, containing a `C_5`,
no deleted-`C_5` / `W_8` / `And(4)` homomorphism, at least 3 neighborhood classes per neighborhood,
`96 ≤ e(H) ≤ 112`, independent-set degree-sum cap (giving `8 * |I| + 22 ≤ e(H)` and `α(H) ≤ 11`),
and edge-cut cap. -/
def H1 : Prop := ∀ H : SimpleGraph (Fin 24),
  (H.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), H ≤ K → K.CliqueFree 3 → K = H) →
  (∀ v : Fin 24, 8 ≤ H.degree v) →
  (∃ v : Fin 24, H.degree v = 8) →
  (∀ v : Fin 24, H.degree v ≤ 10) →
  (∀ u v : Fin 24, H.Adj u v → H.degree u + H.degree v ≤ 19) →
  (∃ cyc : Fin 5 → Fin 24, ∀ i : Fin 5, H.Adj (cyc i) (cyc (i + 1))) →
  (∀ y : Fin 24, ¬ ∃ g : Fin 24 → Fin 5, ∀ u v, u ≠ y → v ≠ y → H.Adj u v →
    g u + 1 = g v ∨ g v + 1 = g u) →
  (¬ ∃ f : Fin 24 → Fin 8, ∀ u v, H.Adj u v →
    (f v = f u + 3 ∨ f v = f u + 4 ∨ f v = f u + 5)) →
  (¬ ∃ f : Fin 24 → Fin 11, ∀ u v, H.Adj u v →
    (f v = f u + 4 ∨ f v = f u + 5 ∨ f v = f u + 6 ∨ f v = f u + 7)) →
  (∀ v : Fin 24, 3 ≤ ((H.neighborFinset v).image (fun u => H.neighborFinset u)).card) →
  96 ≤ H.edgeFinset.card →
  H.edgeFinset.card ≤ 112 →
  (∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) →
    (∑ u ∈ I, H.degree u) + 22 ≤ H.edgeFinset.card) →
  (∀ u v : Fin 24, H.Adj u v →
    (H.edgeFinset.filter (fun e =>
      ∀ z ∈ e, z ∈ H.neighborFinset u ∪ H.neighborFinset v)).card + 44 ≤ H.edgeFinset.card) →
  ∃ c : Fin 24 → Bool, (∑ u, ∑ v, if H.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 42

/-- Subgoal 2 (`Fin 24`, dense with minimum degree `≤ 7`): maximal triangle-free graph on 24
vertices with `d ≤ 8`, `100 - d ≤ e(H)`, quadratic edge cap `e(H)^2 + 144*(26 - d/2) ≤ 144*e(H)`,
`δ(H) ≤ 7`, `Δ(H) ≤ 12`, `d(u) + d(v) ≤ 20` for every edge, `α(H) ≤ 13`, no deleted-`C_5` / `W_8` /
`And(4)` homomorphism, at least 3 neighborhood classes per neighborhood, degree bounds from `d`,
independent-set degree-sum cap, and edge-cut cap. -/
def H2 : Prop := ∀ (H : SimpleGraph (Fin 24)) (d : ℕ),
  (H.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), H ≤ K → K.CliqueFree 3 → K = H) →
  d ≤ 8 →
  (∃ y : Fin 24, H.degree y ≤ 7) →
  (∀ v : Fin 24, H.degree v ≤ 12) →
  (∀ u v : Fin 24, H.Adj u v → H.degree u + H.degree v ≤ 20) →
  (∀ y : Fin 24, ¬ ∃ g : Fin 24 → Fin 5, ∀ u v, u ≠ y → v ≠ y → H.Adj u v →
    g u + 1 = g v ∨ g v + 1 = g u) →
  (¬ ∃ f : Fin 24 → Fin 8, ∀ u v, H.Adj u v →
    (f v = f u + 3 ∨ f v = f u + 4 ∨ f v = f u + 5)) →
  (¬ ∃ f : Fin 24 → Fin 11, ∀ u v, H.Adj u v →
    (f v = f u + 4 ∨ f v = f u + 5 ∨ f v = f u + 6 ∨ f v = f u + 7)) →
  (∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) → I.card ≤ 13) →
  (∀ v : Fin 24, 3 ≤ ((H.neighborFinset v).image (fun u => H.neighborFinset u)).card) →
  100 - d ≤ H.edgeFinset.card →
  H.edgeFinset.card * H.edgeFinset.card + 144 * (26 - d / 2) ≤ 144 * H.edgeFinset.card →
  (∀ v : Fin 24, d - 1 ≤ H.degree v) →
  (univ.filter (fun v : Fin 24 => H.degree v < d)).card ≤ d →
  (∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) →
    (∑ u ∈ I, H.degree u) + (26 - d / 2) ≤ H.edgeFinset.card) →
  (∀ u v : Fin 24, H.Adj u v →
    (H.edgeFinset.filter (fun e =>
      ∀ z ∈ e, z ∈ H.neighborFinset u ∪ H.neighborFinset v)).card +
      (52 - 2 * (d / 2)) ≤ H.edgeFinset.card) →
  ∃ c : Fin 24 → Bool,
    (∑ u, ∑ v, if H.Adj u v ∧ c u = c v then 1 else 0 : ℕ) + 2 * (d / 2) ≤ 50

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1.H2 := by
  intro hdeg8 hdense7 G tri _ _ x minimal small core dense
  exfalso
  obtain ⟨H, hmax, hmin, hfew, hedge_lo, hcore⟩ :=
    R3H2Dense24.reduce_to_24_dense G tri x minimal core dense
  have hbad42 : ∀ c : Fin 24 → Bool, 42 < R3H2Dense24.bad24 H c := fun c => by
    have := hcore c; omega
  have hnoC5 : ∀ y : Fin 24, ¬ ∃ g : Fin 24 → Fin 5, ∀ u v, u ≠ y → v ≠ y → H.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u := by
    intro y ⟨g, hg⟩
    obtain ⟨c, hc⟩ := R3H2Dense24.five_cycle_del24 H hmax.1 y g hg
    have := hbad42 c; omega
  have hnoW8 : ¬ ∃ f : Fin 24 → Fin 8, ∀ u v, H.Adj u v →
      (f v = f u + 3 ∨ f v = f u + 4 ∨ f v = f u + 5) := by
    rintro ⟨f, hf⟩
    obtain ⟨c, hc⟩ := R3H2Dense24.wagner_cut24 H hnoC5 f hf
    have := hbad42 c; omega
  have hnoAnd4 : ¬ ∃ f : Fin 24 → Fin 11, ∀ u v, H.Adj u v →
      (f v = f u + 4 ∨ f v = f u + 5 ∨ f v = f u + 6 ∨ f v = f u + 7) := by
    rintro ⟨f, hf⟩
    obtain ⟨c, hc⟩ := R3H2Dense24.and4_cut24 H hnoC5 f hf
    have := hbad42 c; omega
  have halpha13 : ∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) → I.card ≤ 13 := by
    intro I hI
    by_contra! h14
    obtain ⟨c, hc⟩ := R3H2Dense24.indep14_cut24 H hmax.1 I hI (by omega)
    have := hbad42 c; omega
  have h3cls : ∀ v : Fin 24, 3 ≤ ((H.neighborFinset v).image (fun u => H.neighborFinset u)).card :=
    R3H2Dense24.three_classes_in_nbhd24 H hmax hnoC5
  have hmaxdeg : ∀ v : Fin 24, H.degree v ≤ 12 := by
    intro v
    by_contra! hv
    by_cases h14 : 14 ≤ H.degree v
    · obtain ⟨c, hc⟩ := R3H2Dense24.maxDeg14_cut24 H hmax.1 v h14
      have := hbad42 c; omega
    · have h13 : H.degree v = 13 := by omega
      obtain ⟨c, hc⟩ := R3H2Dense24.maxDeg13_cut24 H hmax.1 v h13
      have := hbad42 c; omega
  have hmindeg8 : ∃ y : Fin 24, H.degree y ≤ 8 := by
    by_contra! h9
    have hcyc5 : ∃ cyc : Fin 5 → Fin 24, ∀ i : Fin 5, H.Adj (cyc i) (cyc (i + 1)) := by
      by_contra hno
      obtain ⟨c, hc⟩ := R3H2Dense24.noC5_bipartite24 H hmax.1 (fun v => by have := h9 v; omega) (not_exists.1 hno)
      have := hbad42 c; omega
    exact R3H2Dense24.deg9_impossible H hmax.1 h9 hcyc5 hnoC5 hnoW8
  have hindep_cap : ∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) →
      (∑ u ∈ I, H.degree u) + (26 - G.degree x / 2) ≤ H.edgeFinset.card :=
    R3H2Dense24.indep_deg_sum_cap24 H (G.degree x) hcore
  have hquad := R3H2Dense24.edge_cap_quad24 H hmax.1 (G.degree x) hcore
  obtain ⟨_, hedge_hi⟩ := R3H2Dense24.nbhd_cap_and_edge_cap24_d H hmax.1 (G.degree x) small hcore
  obtain ⟨hecut, _⟩ := R3H2Dense24.edge_floor24_d H hmax.1 (G.degree x) small hcore
  have hecut44 : ∀ u v : Fin 24, H.Adj u v →
      (H.edgeFinset.filter (fun e =>
        ∀ z ∈ e, z ∈ H.neighborFinset u ∪ H.neighborFinset v)).card + 44 ≤ H.edgeFinset.card :=
    fun u v huv => by have := hecut u v huv; omega
  have hedgesum20 : ∀ u v : Fin 24, H.Adj u v → H.degree u + H.degree v ≤ 20 :=
    fun u v huv => R3H2Dense24.edge_deg_sum_le20 H hmax.1 hmaxdeg hecut44 huv
  by_cases h7 : ∃ y : Fin 24, H.degree y ≤ 7
  · obtain ⟨c, hc⟩ := hdense7 H (G.degree x) hmax small h7 hmaxdeg hedgesum20 hnoC5 hnoW8 hnoAnd4
      halpha13 h3cls hedge_lo hquad hmin hfew hindep_cap hecut
    have := hcore c
    dsimp [R3H2Dense24.bad24] at this
    omega
  · push_neg at h7
    have h8 : ∀ v : Fin 24, 8 ≤ H.degree v := fun v => h7 v
    obtain ⟨y, hy8⟩ := hmindeg8
    have hex8 : ∃ v : Fin 24, H.degree v = 8 := ⟨y, by have := h8 y; omega⟩
    have hcyc5 : ∃ cyc : Fin 5 → Fin 24, ∀ i : Fin 5, H.Adj (cyc i) (cyc (i + 1)) := by
      by_contra hno
      obtain ⟨c, hc⟩ := R3H2Dense24.noC5_bipartite24 H hmax.1 h8 (not_exists.1 hno)
      have := hbad42 c; omega
    have h96 : 96 ≤ H.edgeFinset.card := by
      have hsum : ∑ _v : Fin 24, (8 : ℕ) ≤ ∑ v : Fin 24, H.degree v :=
        sum_le_sum (fun v _ => h8 v)
      rw [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul,
        H.sum_degrees_eq_twice_card_edges] at hsum
      omega
    have hindep22 : ∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) →
        (∑ u ∈ I, H.degree u) + 22 ≤ H.edgeFinset.card :=
      fun I hI => by have := hindep_cap I hI; omega
    have hmaxdeg11 : ∀ v : Fin 24, H.degree v ≤ 11 := by
      intro v
      have hNv := hindep22 (H.neighborFinset v) fun a ha b hb hab =>
        R3H2Dense24.tf24 hmax.1 ((mem_neighborFinset _ _ _).1 ha) ((mem_neighborFinset _ _ _).1 hb) hab
      have hlo : 8 * H.degree v ≤ ∑ u ∈ H.neighborFinset v, H.degree u := by
        calc 8 * H.degree v = ∑ _u ∈ H.neighborFinset v, (8 : ℕ) := by
              rw [sum_const, H.card_neighborFinset_eq_degree, smul_eq_mul]; ring
          _ ≤ ∑ u ∈ H.neighborFinset v, H.degree u := sum_le_sum fun u _ => h8 u
      omega
    have hedgesum19 : ∀ u v : Fin 24, H.Adj u v → H.degree u + H.degree v ≤ 19 :=
      fun u v huv => R3H2Dense24.deg8_edge_deg_sum_le19 H hmax.1 hmaxdeg11 hecut44 hbad42 huv
    have hmaxdeg10 : ∀ v : Fin 24, H.degree v ≤ 10 :=
      R3H2Dense24.deg8_maxDeg10 H hmax.1 h8 hmaxdeg11 hedgesum19 hindep22
    have hedge112 : H.edgeFinset.card ≤ 112 :=
      R3H2Dense24.deg8_edge_le112 H hex8 hmaxdeg10 hedgesum19 hindep22
    obtain ⟨c, hc⟩ := hdeg8 H hmax h8 hex8 hmaxdeg10 hedgesum19 hcyc5 hnoC5 hnoW8 hnoAnd4
      h3cls h96 hedge112 hindep22 hecut44
    have := hbad42 c
    dsimp [R3H2Dense24.bad24] at this
    omega

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1
