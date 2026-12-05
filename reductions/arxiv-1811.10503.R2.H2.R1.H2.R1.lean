import OMAReductions.R_arxiv_1811_10503_R2_H2_R1
import Mathlib

-- Reduction arxiv-1811.10503.R2.H2.R1.H2.R1 of step arxiv-1811.10503.R2.H2.R1.H2 (Sun, Conjecture 4.1)
-- Credit: @ethduke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# H2 of arxiv-1811.10503.R2.H2.R1 reduces to classes of size at least 6

Setting of the target (`H2` of arxiv-1811.10503.R2.H2.R1): `n ≥ 8`, `G` a finite commutative group
with no element of order in `[2, n+1]`, `A ⊆ G` with `|A| = n` fully blocked, at least two classes
(the class of `x ∈ A` is the set of `y ∈ A` with `zpowers y = zpowers x`), one of size at least 5.

Proved here: if every class has at most 5 elements, `A` has a good numbering. This extends Theorem B
of the parent (`thmB`, classes of size at most 4) by a size-5 case:
* **CC_5** (`cc5`): for any additive commutative group `Γ` and injective `u, e : Fin 5 → Γ` some
  bijection `σ` makes `i ↦ u i + e (σ i)` injective. Proof: assume every bijection repeats a value.
  Root normalisation by the union bound: a value with `t` cells spoils at most `k(t)` of the 120
  bijections, `k(1) = 0`, `k(2) = 6`, `k(3) = 14` (`kS`, one `decide` after relabelling the columns,
  `k5`), the `t` add up to 25 and `14 · 25 < 3 · 120`, so some value has 4 cells; reindexing puts
  them on the diagonal. Then the certificate `cc5_cert.json` of the s5 branch (164 case splits on
  the 10 pairs of cells of a chosen bijection, 1477 leaves) is replayed in the subgroup of integer
  relations among `u 0, …, u 4, e 0, …, e 4` (`cc5K`): each leaf writes a forbidden relation
  `u i - u k` or `e j - e l` as an explicit integer combination of the path relations, checked by
  `decide +kernel` on integer vectors.
* **Transfer** (`arr5`): for a class `u 0, …, u 4` (one cyclic subgroup of order `m`) and exponents
  `e 0, …, e 4` in `[1, n]`, write `u i = (u 0) ^ c i`; then `u i ^ e = u k ^ e'` iff
  `c i * e = c k * e'` in `ZMod m`, all factors are units (`m` has no prime factor `≤ n + 1`), and
  CC_5 in `Additive (ZMod m)ˣ` gives the bijection. Size 5 is odd, so no symmetry condition on the
  exponent set is needed.
* **Theorem B for classes of size at most 5** (`thmB5`): the parent's induction (smallest class
  first, pool `P ⊆ [1, n]` with `1 ∈ P`) with `classGood5` in place of `classGood`.

What remains (the two hypotheses):
* `H1`: exactly one class has at least 6 elements (some element has a class of size at least 6,
  and any two such elements generate the same subgroup).
* `H2`: two different classes have at least 6 elements each.
-/

namespace OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 8 ≤ n → ∀ (G : Type) [CommGroup G] [Finite G],
  (∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) → ∀ A : Finset G, A.card = n →
  (∀ b ∈ A, ∃ a ∈ A, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b ^ n = a ^ k) →
  (∃ a ∈ A, ∃ b ∈ A, Subgroup.zpowers a ≠ Subgroup.zpowers b) →
  (∃ a ∈ A, ∃ B ⊆ A, 6 ≤ B.card ∧ ∀ b ∈ B, Subgroup.zpowers b = Subgroup.zpowers a) →
  (∀ a ∈ A, ∀ b ∈ A,
    (∃ B ⊆ A, 6 ≤ B.card ∧ ∀ c ∈ B, Subgroup.zpowers c = Subgroup.zpowers a) →
    (∃ B ⊆ A, 6 ≤ B.card ∧ ∀ c ∈ B, Subgroup.zpowers c = Subgroup.zpowers b) →
    Subgroup.zpowers a = Subgroup.zpowers b) →
  ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
    Function.Injective (fun i : Fin n => a i ^ (i.val + 1))

def H2 : Prop := ∀ n : ℕ, 8 ≤ n → ∀ (G : Type) [CommGroup G] [Finite G],
  (∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) → ∀ A : Finset G, A.card = n →
  (∀ b ∈ A, ∃ a ∈ A, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b ^ n = a ^ k) →
  (∃ a ∈ A, ∃ b ∈ A, Subgroup.zpowers a ≠ Subgroup.zpowers b) →
  (∃ a ∈ A, ∃ b ∈ A, Subgroup.zpowers a ≠ Subgroup.zpowers b ∧
    (∃ B ⊆ A, 6 ≤ B.card ∧ ∀ c ∈ B, Subgroup.zpowers c = Subgroup.zpowers a) ∧
    (∃ B ⊆ A, 6 ≤ B.card ∧ ∀ c ∈ B, Subgroup.zpowers c = Subgroup.zpowers b)) →
  ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
    Function.Injective (fun i : Fin n => a i ^ (i.val + 1))

/-! ## CC_5: the certificate replay -/

/-- Closure of a subgroup under addition (short name for the replay). -/
lemma ad {V : Type} [AddCommGroup V] {K : AddSubgroup V} {x y : V} (hx : x ∈ K) (hy : y ∈ K) :
    x + y ∈ K := add_mem hx hy

/-- Closure of a subgroup under subtraction (short name for the replay). -/
lemma sb {V : Type} [AddCommGroup V] {K : AddSubgroup V} {x y : V} (hx : x ∈ K) (hy : y ∈ K) :
    x - y ∈ K := sub_mem hx hy

/-- Closure of a subgroup under negation (short name for the replay). -/
lemma ng {V : Type} [AddCommGroup V] {K : AddSubgroup V} {x : V} (hx : x ∈ K) : -x ∈ K :=
  neg_mem hx

/-- Closure of a subgroup under integer multiples (short name for the replay). -/
lemma zs {V : Type} [AddCommGroup V] {K : AddSubgroup V} {x : V} (hx : x ∈ K) (c : ℤ) :
    c • x ∈ K := zsmul_mem hx c

set_option maxHeartbeats 4000000 in
/-- The replay of the CC_5 certificate in the lattice of integer relations (cells on the
diagonal: the root normalisation). -/
lemma cc5K (K : AddSubgroup ((Fin 5 → ℤ) × (Fin 5 → ℤ)))
    (hU : ∀ (i k : Fin 5) (s : (Fin 5 → ℤ) × (Fin 5 → ℤ)),
      i ≠ k ∧ ((Pi.single i 1 - Pi.single k 1 : Fin 5 → ℤ), (0 : Fin 5 → ℤ)) = s → s ∉ K)
    (hE : ∀ (j l : Fin 5) (s : (Fin 5 → ℤ) × (Fin 5 → ℤ)),
      j ≠ l ∧ ((0 : Fin 5 → ℤ), (Pi.single j 1 - Pi.single l 1 : Fin 5 → ℤ)) = s → s ∉ K)
    (hb : ∀ a b c d f : Fin 5, [a, b, c, d, f].Nodup →
      ((Pi.single 0 1 - Pi.single 1 1 : Fin 5 → ℤ), (Pi.single a 1 - Pi.single b 1 : Fin 5 → ℤ)) ∈ K ∨
      ((Pi.single 0 1 - Pi.single 2 1 : Fin 5 → ℤ), (Pi.single a 1 - Pi.single c 1 : Fin 5 → ℤ)) ∈ K ∨
      ((Pi.single 0 1 - Pi.single 3 1 : Fin 5 → ℤ), (Pi.single a 1 - Pi.single d 1 : Fin 5 → ℤ)) ∈ K ∨
      ((Pi.single 0 1 - Pi.single 4 1 : Fin 5 → ℤ), (Pi.single a 1 - Pi.single f 1 : Fin 5 → ℤ)) ∈ K ∨
      ((Pi.single 1 1 - Pi.single 2 1 : Fin 5 → ℤ), (Pi.single b 1 - Pi.single c 1 : Fin 5 → ℤ)) ∈ K ∨
      ((Pi.single 1 1 - Pi.single 3 1 : Fin 5 → ℤ), (Pi.single b 1 - Pi.single d 1 : Fin 5 → ℤ)) ∈ K ∨
      ((Pi.single 1 1 - Pi.single 4 1 : Fin 5 → ℤ), (Pi.single b 1 - Pi.single f 1 : Fin 5 → ℤ)) ∈ K ∨
      ((Pi.single 2 1 - Pi.single 3 1 : Fin 5 → ℤ), (Pi.single c 1 - Pi.single d 1 : Fin 5 → ℤ)) ∈ K ∨
      ((Pi.single 2 1 - Pi.single 4 1 : Fin 5 → ℤ), (Pi.single c 1 - Pi.single f 1 : Fin 5 → ℤ)) ∈ K ∨
      ((Pi.single 3 1 - Pi.single 4 1 : Fin 5 → ℤ), (Pi.single d 1 - Pi.single f 1 : Fin 5 → ℤ)) ∈ K)
    (r1 : ((Pi.single 0 1 - Pi.single 1 1 : Fin 5 → ℤ), (Pi.single 0 1 - Pi.single 1 1 : Fin 5 → ℤ)) ∈ K)
    (r2 : ((Pi.single 0 1 - Pi.single 2 1 : Fin 5 → ℤ), (Pi.single 0 1 - Pi.single 2 1 : Fin 5 → ℤ)) ∈ K)
    (r3 : ((Pi.single 0 1 - Pi.single 3 1 : Fin 5 → ℤ), (Pi.single 0 1 - Pi.single 3 1 : Fin 5 → ℤ)) ∈ K)
    : False := by
  rcases hb 0 2 1 4 3 (by decide) with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · exact hU 1 2 _ (by decide +kernel) (sb r2 h1)
  · exact hU 1 2 _ (by decide +kernel) (ad (ng r1) h1)
  · exact hE 3 4 _ (by decide +kernel) (ad (ng r3) h1)
  · exact hU 3 4 _ (by decide +kernel) (ad (ng r3) h1)
  · rcases hb 0 2 3 4 1 (by decide) with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
    · exact hU 1 2 _ (by decide +kernel) (sb r2 h2)
    · exact hU 2 3 _ (by decide +kernel) (sb r3 h2)
    · exact hE 3 4 _ (by decide +kernel) (ad (ng r3) h2)
    · exact hU 1 4 _ (by decide +kernel) (ad (ng r1) h2)
    · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r3) h1) h2)
    · rcases hb 0 2 3 1 4 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 1 2 _ (by decide +kernel) (sb r2 h3)
      · exact hE 1 4 _ (by decide +kernel) (ad (ad (sb (ng r3) h1) h2) h3)
      · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h3)
      · rcases hb 1 2 3 0 4 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 2 _ (by decide +kernel) (ad h1 h4)
        · rcases hb 1 0 4 3 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (sb (ad (ad (ng r1) r3) h1) h2) h3) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb r2 r3) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad r1 h2) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad r2 h2) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb r3 h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (sb (ad (ad (ad (zs r1 (-2)) r2) r3) h1) h2) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (ad (sb (ad r1 r2) (zs r3 2)) h2) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (sb r1 r3) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (ad r1 h2) h3) h4) h5)
        · rcases hb 1 2 4 3 0 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad h1 h5)
          · rcases hb 1 0 3 2 4 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad r2 h2) h4) h5) (zs h6 2))
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h2) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (zs r2 3) (zs h1 2)) h2) (zs h4 3)) h5) (zs h6 4))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ad (sb (ng r2) h2) (zs h3 2)) h4) h5) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (ad (ad (ad (zs r1 (-6)) r2) (zs r3 8)) (zs h1 4)) (zs h2 3)) (zs h4 5)) (zs h5 3)) (zs h6 8))
            · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ad (ng r2) h1) h2) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb h3 h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (ad (ad (zs r2 (-3)) (zs r3 2)) (zs h1 2)) (zs h2 3)) h4) (zs h5 3)) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (sb (ad (ad (ng r2) (zs r3 4)) (zs h1 2)) (zs h2 3)) (zs h3 4)) h4) (zs h5 3)) (zs h6 4))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (sb (ad (zs r2 (-5)) (zs h1 2)) (zs h2 3)) (zs h3 4)) h4) (zs h5 3)) (zs h6 4))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad r2 h2) h3) h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (ng r1) h1) h3) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb r2 r3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r2) h1) h2) h3) h4) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (ad (sb r2 r3) h2) h5)
          · rcases hb 1 0 4 3 2 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad (ng r2) h1) (zs h2 2)) h3) (zs h4 2)) h5) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (sb (ad r2 h2) h3) h4) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad (ad (sb (zs r1 (-2)) (zs r2 3)) (zs r3 5)) h1) (zs h2 4)) (zs h3 2)) (zs h4 4)) (zs h5 2)) (zs h6 5))
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (sb (ad (ad (sb (zs r1 3) (zs r2 3)) h1) h2) (zs h3 3)) h4) (zs h5 2)) (zs h6 5))
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (sb (ad (ad (ad (ad (zs r1 (-2)) (zs r2 2)) h1) h2) (zs h3 2)) h4) (zs h5 2)) (zs h6 5))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (ad (sb (ad (ad (zs r1 (-6)) (zs r2 6)) (zs r3 13)) (zs h1 2)) (zs h2 8)) (zs h3 4)) (zs h4 8)) (zs h5 4)) (zs h6 13))
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb (ad (ng r2) h1) h2) h4) h5) h6)
            · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad (ng r3) h1) h2) h3) h4) h5) h6)
            · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad (zs r2 (-2)) (zs h1 2)) (zs h2 2)) h3) (zs h4 2)) (zs h5 3)) (zs h6 2))
            · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (sb (ad (ad (ng r2) r3) h1) h2) h4) h5) h6)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r3) h1) h2) h3) h4) h5)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r3) h1) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (ng h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb r2 h3) h4)
        · rcases hb 3 1 4 0 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (zs r1 (-2)) r3) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h2) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ng h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb h2 h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (ad (ad (sb r1 r2) r3) h1) (zs h2 2)) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (zs r1 2) r3) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (ad (ad (ad (zs r1 (-3)) r2) r3) h1) (zs h2 2)) (zs h3 2)) h4) (zs h5 2))
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (ad (ad (ng r1) r3) h1) (zs h2 2)) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ng h2) h3) h5)
        · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r3) h1) h2) h4)
        · exact hU 0 3 _ (by decide +kernel) (sb h3 h4)
      · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r3) h1) h3)
      · exact hE 1 4 _ (by decide +kernel) (sb h2 h3)
      · exact hU 3 4 _ (by decide +kernel) (ad (ng h2) h3)
      · rcases hb 0 2 4 1 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (sb r2 h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (sb (sb (ad (zs r1 4) (zs r2 5)) (zs r3 3)) h1) (zs h2 6)) (zs h3 3)) (zs h4 6))
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ad r2 r3) h1) h3) (zs h4 2))
        · exact hU 3 4 _ (by decide +kernel) (ad (ng r3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (sb r2 r3) h1) (zs h2 2)) h3) (zs h4 2))
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (sb r2 r3) h1) h3) (zs h4 2))
        · rcases hb 1 0 3 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · rcases hb 1 2 3 0 4 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (zs r2 2) h1) (zs h5 2)) (zs h6 3))
            · exact hU 0 3 _ (by decide +kernel) (ad h3 h6)
            · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ad (ad (ad (zs r1 (-2)) r2) r3) h1) h3) (zs h5 2)) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (ad (ng r2) r3) h1) h2) h4) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (sb r2 r3) h1) h3) (zs h6 2))
            · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (ad (ng r1) r3) h1) h3) h5) h6)
            · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb r2 r3) h2) h4) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (ad h3 h5) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (sb (ad (ad (sb (zs r1 (-2)) r2) (zs r3 3)) (zs h1 3)) (zs h2 2)) h3) (zs h4 2)) (zs h6 2))
            · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (ad (sb (ad (ad (sb (zs r1 (-4)) (zs r2 2)) (zs r3 5)) (zs h1 4)) (zs h2 3)) (zs h3 2)) (zs h4 3)) (zs h5 2)) (zs h6 3))
          · exact hU 0 3 _ (by decide +kernel) (ad h3 h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb r1 r3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (ad (ng r2) r3) h1) h2) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad r2 h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) r3) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (sb (ad r1 r2) r3) h1) h2) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb h1 h3) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (sb (ad (ad (sb (zs r1 (-2)) r2) (zs r3 3)) (zs h1 3)) (zs h2 2)) h3) (zs h4 2)) (zs h5 2))
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb (ad (ad (sb (zs r1 (-8)) r2) (zs r3 9)) (zs h1 5)) (zs h2 6)) (zs h3 3)) (zs h4 6)) (zs h5 6))
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h2) h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h2) h4)
        · exact hU 2 4 _ (by decide +kernel) (ad h3 h4)
      · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r3) h1) h2) h3)
      · rcases hb 0 2 4 1 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (sb r2 h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad r2 h2) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h4)
        · exact hE 1 4 _ (by decide +kernel) (sb (ad r3 h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (ad (ng h1) h4)
        · exact hE 1 4 _ (by decide +kernel) (sb h2 h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (sb (sb r2 r3) h1) h2) h3) h4)
        · exact hU 2 4 _ (by decide +kernel) (ad h3 h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h2) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h2) h3) h4)
    · exact hU 2 4 _ (by decide +kernel) (ad (ng h1) h2)
    · rcases hb 0 3 1 4 2 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 1 3 _ (by decide +kernel) (sb r3 h3)
      · exact hU 1 2 _ (by decide +kernel) (sb (ad r2 h1) h3)
      · exact hU 2 3 _ (by decide +kernel) (sb (ad r3 h2) h3)
      · exact hU 2 4 _ (by decide +kernel) (ad (ng r2) h3)
      · exact hU 2 3 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h1) h3)
      · exact hU 1 2 _ (by decide +kernel) (ad (ng h2) h3)
      · rcases hb 0 3 4 2 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 3 _ (by decide +kernel) (sb r3 h4)
        · exact hE 2 4 _ (by decide +kernel) (ad (ng r2) h4)
        · exact hU 1 4 _ (by decide +kernel) (sb (ad r3 h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ng r1) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) h1) h2) h4)
        · exact hE 1 4 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h2) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad h1 h3) h4)
        · rcases hb 1 3 2 4 0 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (sb r3 h1) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r2) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb (sb r1 r2) h2) h3) h5)
          · rcases hb 1 2 0 4 3 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (ad (sb (sb (zs r2 10) (zs r3 4)) (zs h1 5)) (zs h2 2)) (zs h3 6)) (zs h4 2)) (zs h5 6)) (zs h6 11))
            · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (ad (ad (sb (ad (zs r1 (-2)) (zs r2 4)) (zs r3 2)) (zs h1 2)) h2) (zs h3 3)) h4) (zs h5 3)) (zs h6 3))
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ad (sb (sb (sb (zs r1 3) (zs r2 3)) (zs r3 2)) (zs h2 4)) (zs h3 2)) h4) (zs h5 2)) (zs h6 5))
            · exact hU 0 3 _ (by decide +kernel) (sb (ad r3 h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (ad (ad (sb (ad (zs r1 (-2)) (zs r2 2)) (zs r3 2)) (zs h1 5)) h2) (zs h3 3)) h4) (zs h5 3)) (zs h6 5))
            · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (zs r1 (-2)) (zs r3 2)) (zs h1 2)) (zs h2 2)) h4) (zs h6 3))
            · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb (ad (sb (zs r2 2) (zs r3 2)) h2) h3) h4) (zs h6 2))
            · exact hU 0 3 _ (by decide +kernel) (sb (ad r3 h2) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (sb (ad (sb (sb (ad (sb (zs r1 6) (zs r2 18)) (zs r3 18)) (zs h1 11)) (zs h2 9)) (zs h3 16)) (zs h4 9)) (zs h5 5)) (zs h6 11))
            · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ad (ad (sb (ad (zs r1 (-2)) (zs r2 4)) (zs r3 2)) (zs h1 2)) (zs h2 4)) (zs h3 3)) h4) (zs h6 3))
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (sb (ad (sb r1 (zs r2 3)) (zs r3 2)) h1) h2) h4) (zs h5 3))
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) h1) h2) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (sb r2 h3) h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (ad (ng h2) h3) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad r2 h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad r2 h2) h3) h5)
        · exact hU 1 4 _ (by decide +kernel) (sb (ad (sb (ad (sb r1 (zs r2 2)) r3) h2) (zs h3 2)) h4)
        · exact hE 2 4 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r2) h2) h3) h4)
      · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r3) h2) h3)
      · exact hU 1 4 _ (by decide +kernel) (ad h1 h3)
      · rcases hb 0 3 4 1 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 3 _ (by decide +kernel) (sb r3 h4)
        · exact hE 2 4 _ (by decide +kernel) (ad (ng r2) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h4)
        · exact hU 2 3 _ (by decide +kernel) (sb (ad (ad r3 h2) h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) h1) h2) h4)
        · exact hE 2 4 _ (by decide +kernel) (sb (ad h1 h2) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (ng h2) h3) h4)
        · rcases hb 1 2 4 3 0 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad h1 h5)
          · exact hU 0 3 _ (by decide +kernel) (ad h4 h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h5)
          · rcases hb 1 2 0 4 3 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (ad h1 h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (ad (ad (ad (zs r2 (-2)) (zs r3 2)) h1) (zs h2 2)) (zs h3 3)) h4) (zs h5 3)) (zs h6 3))
            · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad (sb (sb r1 r2) (zs r3 2)) h1) (zs h2 2)) (zs h3 2)) h4) (zs h5 2)) (zs h6 5))
            · exact hU 0 3 _ (by decide +kernel) (sb (ad r3 h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h1) h6)
            · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r3) h1) h2) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (sb (sb (sb (zs r2 4) (zs r3 4)) (zs h1 2)) h2) (zs h3 3)) (zs h4 2)) (zs h6 3))
            · exact hU 0 3 _ (by decide +kernel) (sb (ad r3 h2) h6)
            · exact hU 0 2 _ (by decide +kernel) (ad (ad (ad (sb (sb (sb (sb (ad (zs r1 (-2)) (zs r2 18)) (zs r3 22)) (zs h1 2)) (zs h2 9)) (zs h3 20)) (zs h4 11)) (zs h5 7)) (zs h6 13))
            · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (sb (ad (ad (zs r2 (-2)) (zs r3 2)) h1) h2) (zs h3 3)) h4) (zs h6 3))
          · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (ng r1) r3) (zs h1 3)) h2) (zs h4 2)) (zs h5 3))
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r3) h1) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (ad (ad (ad (ng r2) r3) h1) h2) h3) h4) h5)
          · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb r2 h3) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad r3 h5)
        · exact hU 2 3 _ (by decide +kernel) (ad (ng h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (ad (ng h3) h4)
    · rcases hb 0 3 4 2 1 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 1 3 _ (by decide +kernel) (sb r3 h3)
      · exact hE 2 4 _ (by decide +kernel) (ad (ng r2) h3)
      · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) r3) h2) h3)
      · exact hU 1 4 _ (by decide +kernel) (ad (ng r1) h3)
      · rcases hb 3 0 2 4 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · rcases hb 3 1 0 4 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 1 _ (by decide +kernel) (sb (ad r1 h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (ng h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad r3 h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb r1 r2) h2) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad r1 h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h1) h3) h5)
          · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ad (zs r1 (-2)) r2) r3) h2) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (sb r1 r2) r3) h1) h3) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb h1 h2) h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (ad (ad (ng r2) r3) h3) h5)
        · exact hU 0 3 _ (by decide +kernel) (ad (ad (ng r2) r3) h4)
        · exact hE 0 4 _ (by decide +kernel) (sb (ad (sb (ad (sb r1 r2) r3) h1) (zs h3 2)) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad (ng h2) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb r2 h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad r3 h3) h4)
        · exact hE 0 4 _ (by decide +kernel) (ad (ad (sb (sb (sb r1 r2) h1) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r2) r3) h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (ng r1) r2) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (sb (ad (ad (ad (ng r1) r2) h1) h2) h3) h4)
      · exact hU 3 4 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h2) h3)
      · exact hU 1 2 _ (by decide +kernel) (ad (ng h2) h3)
      · rcases hb 1 0 4 3 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · rcases hb 1 3 0 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 3 _ (by decide +kernel) (sb (ad r3 h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (ng h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (ad (ad (ng r1) r2) r3) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (ad (ad (ad (ng r1) r2) r3) h2) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (ad (ad (ng r1) r2) h1) h2) h4) h5)
          · exact hU 3 4 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h2) h5)
          · exact hU 1 4 _ (by decide +kernel) (sb (sb (ad (ad (ad (zs r1 (-2)) r2) r3) (zs h2 2)) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad h1 h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (sb r3 h1) h2) h3) h5)
          · exact hU 1 3 _ (by decide +kernel) (sb (sb (ad (ad (ng r1) r3) h2) h3) h5)
        · rcases hb 1 4 3 0 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 3 _ (by decide +kernel) (ad (ad h1 h3) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad h2 h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb r2 h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (sb (ad (ad (ng r1) r2) r3) h1) h2) h3) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (sb (ad (ad (ng r1) r2) r3) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb r1 h1) h3) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb r1 r2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (ad (sb (sb r1 r2) r3) h1) (zs h3 2)) (zs h4 2)) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad h2 h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (ad (sb (ad (sb (sb (zs r1 2) (zs r2 2)) r3) h1) h2) (zs h3 2)) (zs h4 2)) h5)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h4)
        · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (sb (ad (ad (ng r1) r2) r3) h1) h2) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (sb (sb (ad (ad (ad (ng r1) r2) r3) h2) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb r3 h4)
        · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) r3) h2) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r2) h2) h3) h4)
        · exact hU 3 4 _ (by decide +kernel) (ad (ng h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h2) h4)
      · exact hE 3 4 _ (by decide +kernel) (sb h2 h3)
      · rcases hb 0 2 3 1 4 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (sb r2 h4)
        · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) r3) h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (sb (ad (ad r3 h1) h2) h3) h4)
        · rcases hb 1 0 3 4 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · rcases hb 1 2 3 0 4 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (ad h1 h6)
            · exact hU 0 4 _ (by decide +kernel) (ad h2 h6)
            · exact hU 1 3 _ (by decide +kernel) (ad (ng h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (ad h4 h5) h6)
            · exact hU 1 3 _ (by decide +kernel) (ad (sb h2 h3) h6)
            · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb r2 h1) h3) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb r2 h4) h6)
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (ad h1 h2) h3) h5) h6)
            · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ad (ad (ng r1) r2) r3) h3) h4) h6)
            · exact hU 0 3 _ (by decide +kernel) (sb h4 h6)
          · exact hU 0 4 _ (by decide +kernel) (ad h2 h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad r2 h3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad (sb r1 r2) h1) h3) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) r3) h3) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb h1 h3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) r3) h2) h5)
          · exact hU 1 3 _ (by decide +kernel) (sb (ad (sb (ad (ad (ng r2) h1) h2) (zs h3 2)) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb h1 h2) h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb (sb (ad (sb (sb (zs r1 2) (zs r2 4)) r3) (zs h1 3)) h2) (zs h3 4)) (zs h4 3)) (zs h5 3))
        · exact hU 1 3 _ (by decide +kernel) (ad (sb h2 h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb (ad (ng r1) r2) h1) h3) h4)
        · exact hE 3 4 _ (by decide +kernel) (ad (sb (sb r1 r3) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad h1 h2) h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (ad (ng h2) h4)
        · exact hE 2 4 _ (by decide +kernel) (ad (sb (ad (sb r1 r2) h1) h3) h4)
    · rcases hb 0 2 4 1 3 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 1 2 _ (by decide +kernel) (sb r2 h3)
      · exact hE 2 4 _ (by decide +kernel) (ad (ng r2) h3)
      · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h3)
      · exact hE 1 4 _ (by decide +kernel) (ad (sb (ng r3) h2) h3)
      · exact hE 1 4 _ (by decide +kernel) (ad (ng h1) h3)
      · exact hU 2 3 _ (by decide +kernel) (ad (ng h1) h3)
      · exact hE 2 4 _ (by decide +kernel) (ad (sb (sb r1 r3) h2) h3)
      · rcases hb 0 3 4 2 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 3 _ (by decide +kernel) (sb r3 h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ad (ng r1) h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (ad (sb (ng r2) h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ng r1) h4)
        · exact hU 2 4 _ (by decide +kernel) (ad (ad (sb (ad (ng r2) r3) h1) h2) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ad (ng r2) r3) h2) h3) h4)
        · rcases hb 1 3 4 0 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 4 _ (by decide +kernel) (ad h4 h5)
          · exact hU 0 3 _ (by decide +kernel) (ad h3 h5)
          · rcases hb 1 0 2 4 3 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb (sb (ad (sb r1 r3) h2) h3) h4) (zs h5 3)) (zs h6 3))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (ad (sb (sb (ad (zs r1 (-2)) (zs r2 10)) (zs r3 2)) h1) (zs h2 2)) (zs h3 2)) (zs h4 2)) (zs h5 6)) (zs h6 11))
            · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (sb (sb (sb (ad (sb r1 r2) (zs r3 2)) h1) h2) (zs h3 2)) (zs h4 2)) (zs h5 2)) (zs h6 3))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (ad (sb (ad (sb (zs r1 (-4)) (zs r2 8)) (zs r3 22)) (zs h1 8)) (zs h2 16)) (zs h3 16)) (zs h4 3)) (zs h5 10)) (zs h6 19))
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad (ad (ad (zs r1 (-18)) (zs r2 27)) (zs r3 4)) (zs h1 2)) (zs h2 4)) (zs h3 4)) (zs h4 4)) (zs h5 12)) (zs h6 25))
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ad (ad (ad (sb (ad (zs r1 10) (zs r2 3)) (zs r3 31)) (zs h1 3)) (zs h2 31)) (zs h3 6)) (zs h4 31)) (zs h5 19)) (zs h6 37))
            · exact hU 0 4 _ (by decide +kernel) (sb (sb (ad (sb (ad (sb (ad (sb (zs r1 (-5)) (zs r2 2)) (zs r3 11)) (zs h1 2)) (zs h2 4)) (zs h3 4)) (zs h4 4)) (zs h5 3)) (zs h6 7))
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (ad (ad (sb (ad (zs r1 (-2)) (zs r2 4)) (zs r3 2)) h1) (zs h2 2)) h3) (zs h4 2)) (zs h6 3))
            · exact hE 1 4 _ (by decide +kernel) (sb (ad (sb (ad (sb (ad (zs r2 (-3)) (zs r3 3)) h1) h2) (zs h3 2)) h4) (zs h6 2))
            · exact hU 1 2 _ (by decide +kernel) (sb (sb (sb (ad (ad (zs r1 (-2)) (zs r3 2)) (zs h2 4)) h3) h4) (zs h6 3))
          · exact hE 0 4 _ (by decide +kernel) (sb (ad (sb (sb r3 h1) h3) h4) h5)
          · exact hE 1 4 _ (by decide +kernel) (ad (sb (ad (sb (ad (ng r2) r3) h1) h2) h4) (zs h5 2))
          · exact hE 0 4 _ (by decide +kernel) (sb (ad (ng h2) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb h1 h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h3) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (sb (ad (sb r1 r3) (zs h1 3)) (zs h2 2)) h3) h4) (zs h5 3))
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (sb (ad (sb r3 h1) h2) h3) h4) h5)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb h1 h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (ad (sb (ng h2) h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ad (sb (ad (ng r1) r2) h2) h3) h4)
      · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h1) h2) h3)
      · rcases hb 0 3 4 1 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 3 _ (by decide +kernel) (sb r3 h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (sb (ad (sb (zs r1 (-2)) r2) r3) h1) (zs h2 2)) h3) (zs h4 2))
        · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h4)
        · exact hU 2 4 _ (by decide +kernel) (ad (ng r2) h4)
        · exact hU 2 4 _ (by decide +kernel) (ad (ad (sb (ad (ng r2) r3) h1) h2) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad h3 h4)
        · rcases hb 1 3 2 4 0 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hE 0 4 _ (by decide +kernel) (sb (ad (sb r1 h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r2) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad h2 h5)
          · rcases hb 1 2 0 4 3 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (ad h1 h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (ad (ad (sb r1 (zs r2 2)) r3) h3) (zs h4 2)) (zs h5 3)) (zs h6 3))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb r1 h2) h5) h6)
            · exact hU 0 3 _ (by decide +kernel) (sb (ad r3 h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h1) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (sb (sb (ad (zs r1 (-2)) (zs r2 3)) r3) (zs h1 2)) (zs h2 3)) h3) (zs h4 2)) (zs h6 3))
            · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (ad (ad (ng r2) r3) h1) h3) h4) h6)
            · exact hU 0 3 _ (by decide +kernel) (sb (ad (sb (ad (sb r1 r2) r3) h2) h4) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (ad (sb (ad (zs r1 (-3)) (zs r2 6)) (zs r3 6)) h1) (zs h3 6)) (zs h4 5)) (zs h5 4)) (zs h6 7))
            · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (ad (zs r1 (-2)) r2) r3) (zs h2 3)) h3) h4) (zs h6 3))
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (ad (sb r1 (zs r2 2)) r3) h3) h4) (zs h5 3))
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r2) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (sb r2 h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (ad (ad (ng r1) r2) h2) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad r2 h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h2) h5)
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ad (sb r2 r3) h1) h2) h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (sb h1 h2) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ad (ng r2) r3) h1) h3) (zs h4 2))
  · rcases hb 0 2 4 1 3 (by decide) with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
    · exact hU 1 2 _ (by decide +kernel) (sb r2 h2)
    · exact hU 1 3 _ (by decide +kernel) (sb (ad r2 h1) h2)
    · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h2)
    · exact hU 3 4 _ (by decide +kernel) (ad (ng r3) h2)
    · exact hU 2 3 _ (by decide +kernel) (sb h1 h2)
    · exact hE 1 4 _ (by decide +kernel) (sb h1 h2)
    · rcases hb 2 1 4 0 3 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng r1) r2) h3)
      · rcases hb 1 0 4 3 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h4)
        · rcases hb 0 3 1 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb r3 h1) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (ad (sb (ng r1) (zs r2 2)) r3) h2) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ng r2) h1) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad r1 h1) h4) h5)
          · exact hE 1 4 _ (by decide +kernel) (sb (ad (sb r2 r3) h1) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (ad (ng r2) r3) h1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb r1 r3) h1) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ng r2) r3) h2) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (sb r2 h4) h5)
          · exact hE 1 4 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h2) h5)
        · exact hU 0 3 _ (by decide +kernel) (sb (ad r2 h1) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb r3 h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (sb (zs r2 2) r3) h1) h2) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb r2 r3) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad h3 h4)
        · exact hU 2 4 _ (by decide +kernel) (ad (ad (ng r2) r3) h4)
      · rcases hb 3 0 2 4 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb r2 r3) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (zs r2 2) r3) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (ng h1) h2) h4)
        · rcases hb 2 0 4 3 1 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb (ad (ng r1) r3) h3) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb (ad r1 (zs r2 2)) (zs r3 2)) h1) h2) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (ad r1 r2) h2) (zs h3 2)) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (ad (ng r1) r2) h2) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 (zs r2 3)) (zs r3 2)) (zs h1 2)) h2) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (sb r3 h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (sb (ad (sb (ng r1) r2) (zs r3 2)) h1) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ng r2) r3) h1) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (ad r1 r2) (zs r3 2)) h2) h4) (zs h5 2))
        · exact hU 0 1 _ (by decide +kernel) (sb r2 h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h1) h4)
        · rcases hb 2 4 0 3 1 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 r2) r3) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (ad r1 r3) h2) h3) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (sb (ad (ng r1) r3) h2) h3) h4) (zs h5 2))
          · exact hU 2 4 _ (by decide +kernel) (sb (ad (ad (sb (ng r1) h1) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r1) r3) h1) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ng h1) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad r1 (zs r2 2)) (zs r3 3)) h2) h3) h4) (zs h5 2))
          · exact hU 1 2 _ (by decide +kernel) (sb h4 h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r3 h4) h5)
        · exact hU 1 2 _ (by decide +kernel) (sb h1 h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (ng r1) r2) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r3) h1) h2) h4)
      · exact hU 0 1 _ (by decide +kernel) (ad (ng h2) h3)
      · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h1) h3)
      · exact hU 0 3 _ (by decide +kernel) (ad r1 h3)
      · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h2) h3)
      · rcases hb 3 1 4 2 0 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (sb (zs r1 (-2)) r2) (zs r3 2)) h1) h3) (zs h4 2))
        · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h1) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (zs r2 2) r3) h1) h3) h4)
        · rcases hb 0 4 1 2 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (sb (ad (zs r2 (-3)) (zs r3 4)) h1) (zs h2 2)) (zs h3 3)) (zs h4 2)) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (sb (ad (sb (ng r1) (zs r2 2)) (zs r3 2)) h1) h2) h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (sb (ng r2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (ad (ng r2) (zs r3 2)) h1) h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb (ad r1 (zs r2 2)) (zs r3 2)) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad r2 h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb r2 h1) (zs h2 2)) h3) (zs h5 2))
          · exact hU 2 4 _ (by decide +kernel) (ad (ad (sb r1 r3) h2) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (sb (ad (sb (ng r1) r2) (zs r3 2)) h1) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ad r2 h1) (zs h2 2)) h3) (zs h5 2))
        · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (zs r1 2) r2) h1) h3) (zs h4 2))
        · exact hE 0 4 _ (by decide +kernel) (ad (sb (sb r1 r2) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad r1 h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb r2 r3) h2) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r3 h2) h4)
      · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h1) h3)
      · exact hE 0 4 _ (by decide +kernel) (ad (sb h1 h2) h3)
    · rcases hb 0 2 3 1 4 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 1 2 _ (by decide +kernel) (sb r2 h3)
      · exact hE 1 4 _ (by decide +kernel) (sb (sb r3 h2) h3)
      · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h3)
      · rcases hb 1 2 4 3 0 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · rcases hb 1 0 3 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad (sb r2 h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (ng r3) h2) h3) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (ng h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h3) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (ad (ad (ad (ng r3) h1) h2) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb h3 h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (ad (sb r2 r3) h1) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (ad (ad (zs r3 (-2)) h1) h2) (zs h3 2)) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (ad (ad (zs r2 2) h1) h2) (zs h3 2)) h4) (zs h5 2))
        · exact hU 0 3 _ (by decide +kernel) (ad h2 h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h4)
        · rcases hb 1 3 0 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (sb (ad r1 r3) h2) h3) h4) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) h2) h3) h4) h5)
          · rcases hb 1 0 2 4 3 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (sb (sb (zs r1 2) r2) h2) h3) h4) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (sb (ad r1 (zs r2 3)) (zs h2 2)) (zs h3 2)) (zs h4 2)) (zs h5 2)) (zs h6 5))
            · exact hU 1 3 _ (by decide +kernel) (sb (ad h1 h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (ad (sb (zs r1 2) (zs r3 2)) h1) h3) h4) h5) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (sb (ad (ad (ad (zs r1 (-3)) (zs r2 5)) h2) h3) h4) h5) (zs h6 4))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad h1 h3) h4) h5) (zs h6 2))
            · exact hU 1 3 _ (by decide +kernel) (ad (ad (sb (ad (sb r1 r3) h1) h3) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (sb (ad (sb (ad (zs r1 (-3)) (zs r2 9)) (zs h1 4)) h2) (zs h3 3)) (zs h4 3)) (zs h5 5)) (zs h6 8))
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb (ad (sb (zs r1 (-3)) (zs r2 7)) (zs r3 8)) (zs h1 4)) h2) (zs h3 5)) (zs h4 3)) (zs h5 5)) (zs h6 8))
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (sb r3 h1) h4) h5) h6)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (sb (ad r1 r2) r3) h1) h3) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r1) (zs r2 2)) r3) h1) h2) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (sb r3 h3) h5)
          · rcases hb 1 0 3 2 4 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (sb (ad (zs r1 3) h1) (zs h2 2)) (zs h3 3)) (zs h4 3)) h5) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (ad r1 r3) h2) h3) h4) h6)
            · exact hU 1 3 _ (by decide +kernel) (ad (sb (sb (ad (ad (ng r1) h2) h3) h4) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h3) h6)
            · exact hU 1 3 _ (by decide +kernel) (ad (ad (ad (sb (ad (sb r1 r3) h1) h3) h4) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (sb (sb (sb (sb (zs r1 12) (zs r2 11)) (zs h1 2)) (zs h2 7)) (zs h3 5)) (zs h4 5)) (zs h5 4)) (zs h6 13))
            · exact hU 0 1 _ (by decide +kernel) (sb h3 h6)
            · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (ad (sb (ad (ng r1) (zs r3 2)) h1) h3) h4) (zs h5 3)) (zs h6 2))
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (ad (ad (sb r1 (zs r3 2)) h1) h3) h4) h5) (zs h6 2))
            · exact hU 0 2 _ (by decide +kernel) (ad (ad (ad (sb (ad (ad r1 (zs r2 2)) h1) (zs h3 3)) h4) h5) (zs h6 2))
          · exact hU 0 2 _ (by decide +kernel) (sb h3 h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (ad (ad (ng r1) r2) h2) h5)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (ad (sb (ng r1) h1) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb r2 r3) h4)
        · rcases hb 2 1 0 4 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng r1) r2) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ng h1) h5)
          · exact hU 1 3 _ (by decide +kernel) (sb (ad r3 h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad r1 h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (sb (zs r1 2) h1) h3) h4) (zs h5 2))
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (sb (ad (zs r1 (-2)) (zs r3 2)) h1) h3) h4) (zs h5 2))
          · exact hU 1 3 _ (by decide +kernel) (sb (sb (ad (ad (ad (ng r1) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ng r2) r3) h1) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (sb r3 h1) h4) h5)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r3) h2) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (ad (ad r1 r2) h1) h2) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad r3 h4)
      · rcases hb 0 3 1 4 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 3 _ (by decide +kernel) (sb r3 h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ad (sb (ad (zs r1 2) (zs r2 3)) (zs r3 2)) h1) h2) (zs h3 2)) (zs h4 3))
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (ad (sb (sb (ng r1) (zs r3 2)) (zs h1 2)) h2) (zs h3 2)) (zs h4 3))
        · exact hU 2 4 _ (by decide +kernel) (ad (ng r2) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ad (sb (zs r2 2) (zs r3 2)) h1) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (ng h1) h3) h4)
        · rcases hb 1 0 2 4 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · rcases hb 1 2 4 0 3 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (ad (ad (sb r1 (zs r3 2)) h1) h2) (zs h3 2)) h5) (zs h6 3))
            · exact hU 0 3 _ (by decide +kernel) (ad h2 h6)
            · exact hU 1 3 _ (by decide +kernel) (ad (ng h5) h6)
            · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (ad (sb (zs r2 2) (zs r3 2)) h1) h2) h4) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb (ad (ng r1) r3) (zs h1 2)) h2) h3) (zs h6 3))
            · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (sb (sb (ad r1 r3) (zs h1 2)) (zs h2 2)) h3) h5) (zs h6 3))
            · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r2) r3) h3) h4) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (ad h2 h5) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (ad (sb (ad (ng r1) (zs r2 6)) (zs r3 5)) (zs h1 4)) h2) h3) (zs h4 3)) (zs h6 3))
            · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (sb (ad (ad (sb (ad (zs r1 (-2)) (zs r2 6)) (zs r3 5)) (zs h1 4)) (zs h2 4)) h3) (zs h4 3)) (zs h5 2)) (zs h6 3))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r2) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (sb (sb r1 r2) h1) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (ad (sb (zs r2 2) (zs r3 2)) h1) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb r2 h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h1) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (sb (sb (ad (sb r1 (zs r2 2)) (zs r3 2)) h1) h2) h3) (zs h4 2)) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb h1 h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (ad (sb (ad (zs r1 (-4)) (zs r2 12)) (zs r3 8)) (zs h1 4)) (zs h2 4)) (zs h3 2)) (zs h4 5)) (zs h5 5))
          · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r2) r3) h1) h3) h4) h5)
        · exact hU 1 3 _ (by decide +kernel) (sb (sb (ad (ad (ng r1) r3) h1) h3) h4)
        · exact hU 3 4 _ (by decide +kernel) (ad (ad (sb r1 r3) h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad h1 h4)
      · exact hE 1 4 _ (by decide +kernel) (sb h1 h3)
      · exact hU 3 4 _ (by decide +kernel) (ad (ng h1) h3)
      · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb r2 r3) h1) h2) h3)
      · rcases hb 0 3 1 2 4 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 3 _ (by decide +kernel) (sb r3 h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ng r1) h4)
        · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (ad (ad (ng r1) (zs r2 2)) r3) h2) h3) (zs h4 2))
        · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (sb (ng r1) r3) h2) h3) (zs h4 2))
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb (sb (ad (sb (ng r1) (zs r2 2)) (zs r3 3)) (zs h1 2)) h2) h3) (zs h4 2))
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r1) (zs r2 2)) r3) h1) h2) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ng h3) h4)
        · exact hU 3 4 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r3) h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (ad (ng r1) r2) h2) h4)
      · exact hU 2 4 _ (by decide +kernel) (ad h2 h3)
    · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h1) h2)
    · rcases hb 2 1 4 0 3 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng r1) r2) h3)
      · rcases hb 1 2 4 0 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · rcases hb 0 3 1 4 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb r3 h1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (ng r2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad r1 h1) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (sb (ad (sb (ng r1) r2) r3) h1) h2) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (ad (ng r2) r3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ad (ng r2) r3) (zs h1 2)) h3) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb (ad (ng r2) r3) h1) h3) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad h1 h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (sb (sb (ad (ng r1) r3) (zs h1 2)) h2) (zs h3 2)) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) h3) h5)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h3) h4)
        · rcases hb 0 2 3 1 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (sb (ad (ad (sb (ad (zs r1 2) r2) r3) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb r3 h1) h3) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (ng r1) h1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (ad (sb (ng r1) r2) r3) (zs h1 2)) h2) h3) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (ad (ng r1) r3) h3) h4) h5)
          · exact hE 1 4 _ (by decide +kernel) (sb h1 h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (sb (ad (ng r1) r3) (zs h1 2)) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (sb (zs r1 2) r3) h1) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (ad (ad (sb (ad (zs r1 2) r2) (zs r3 2)) (zs h1 2)) h2) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (sb (ad (ad (sb (ad (zs r1 2) r2) (zs r3 2)) (zs h1 2)) (zs h2 2)) h3) h4) h5)
        · exact hU 0 3 _ (by decide +kernel) (ad (ng h2) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb h3 h4)
        · exact hE 0 4 _ (by decide +kernel) (sb h1 h4)
        · exact hE 1 4 _ (by decide +kernel) (sb (ad h1 h2) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (sb (ad r1 r2) r3) h1) h2) h4)
        · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (ad r1 h1) h2) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb (ad r1 h2) h4)
      · rcases hb 2 1 0 4 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng r1) r2) h4)
        · exact hU 2 3 _ (by decide +kernel) (sb h3 h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (ng h1) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad r1 h2) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad r1 h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h1) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ng h2) h4)
        · rcases hb 0 2 3 1 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ng r2) h1) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (ad (sb (ng r3) h1) h3) h4) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ad (sb (ad r1 r2) r3) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (ad (sb (sb r2 (zs r3 2)) (zs h1 3)) (zs h3 2)) (zs h4 3)) (zs h5 2))
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (ad (sb (sb r2 r3) h1) h2) h3) h4) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (sb (sb (ad (ng r1) r3) h1) h2) h5)
          · exact hU 2 4 _ (by decide +kernel) (ad h2 h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (sb r3 h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (sb (ad (ng r2) (zs r3 2)) h1) (zs h2 2)) h4) (zs h5 2))
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (sb h2 h4)
      · exact hE 0 4 _ (by decide +kernel) (sb (ad (ad r1 h1) h2) h3)
      · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h1) h3)
      · exact hU 0 3 _ (by decide +kernel) (ad r1 h3)
      · exact hU 1 3 _ (by decide +kernel) (ad (ng h2) h3)
      · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (sb (ad r1 r2) r3) h1) h2) h3)
      · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h1) h3)
      · exact hU 0 1 _ (by decide +kernel) (sb (ad r1 h2) h3)
  · rcases hb 0 2 3 4 1 (by decide) with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
    · exact hU 1 2 _ (by decide +kernel) (sb r2 h2)
    · exact hU 1 4 _ (by decide +kernel) (sb (ad r2 h1) h2)
    · exact hE 3 4 _ (by decide +kernel) (ad (ng r3) h2)
    · exact hU 1 4 _ (by decide +kernel) (ad (ng r1) h2)
    · exact hU 2 4 _ (by decide +kernel) (sb h1 h2)
    · rcases hb 2 1 4 0 3 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng r1) r2) h3)
      · rcases hb 1 0 4 3 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h4)
        · rcases hb 0 3 1 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb r3 h2) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (ad (sb (ng r1) (zs r2 2)) r3) h1) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ng r2) h2) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad r1 h2) h4) h5)
          · exact hE 1 4 _ (by decide +kernel) (sb (ad (sb r2 r3) h2) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (ad (ng r2) r3) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb r1 r3) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ng r2) r3) h1) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (sb r2 h4) h5)
          · exact hE 1 4 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h1) h5)
        · exact hU 0 3 _ (by decide +kernel) (sb (ad r2 h2) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb r3 h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (sb (zs r2 2) r3) h1) h2) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb r2 r3) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad h3 h4)
        · exact hU 2 4 _ (by decide +kernel) (ad (ad (ng r2) r3) h4)
      · rcases hb 3 0 2 4 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb r2 r3) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (zs r2 2) r3) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (sb h1 h2) h4)
        · rcases hb 2 0 4 3 1 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb (ad (ng r1) r3) h3) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb (ad r1 (zs r2 2)) (zs r3 2)) h1) h2) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (ad r1 r2) h1) (zs h3 2)) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (ad (ng r1) r2) h1) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (ad (sb (sb (ad (sb (ng r1) (zs r2 3)) (zs r3 2)) h1) (zs h2 4)) (zs h3 2)) h4) (zs h5 4))
          · exact hU 0 1 _ (by decide +kernel) (sb r3 h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (sb (ad (sb (ng r1) r2) (zs r3 2)) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ng r2) r3) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (ad r1 r2) (zs r3 2)) h1) h4) (zs h5 2))
        · exact hU 0 1 _ (by decide +kernel) (sb r2 h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h2) h4)
        · rcases hb 2 4 0 3 1 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 r2) r3) h1) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (ad r1 r3) h1) h3) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (sb (ad (ng r1) r3) h1) h3) h4) (zs h5 2))
          · exact hU 2 4 _ (by decide +kernel) (sb (ad (ad (sb (ng r1) h2) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r1) r3) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ng h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad r1 (zs r2 2)) (zs r3 3)) h1) h3) h4) (zs h5 2))
          · exact hU 1 2 _ (by decide +kernel) (sb h4 h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r3 h4) h5)
        · exact hU 1 2 _ (by decide +kernel) (sb h2 h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (ng r1) r2) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ad (sb (ad (ng r1) r3) h1) h2) h4)
      · exact hU 0 1 _ (by decide +kernel) (ad (ng h1) h3)
      · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h2) h3)
      · exact hU 0 3 _ (by decide +kernel) (ad r1 h3)
      · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h1) h3)
      · rcases hb 3 1 4 2 0 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (sb (zs r1 (-2)) r2) (zs r3 2)) h2) h3) (zs h4 2))
        · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h2) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (zs r2 2) r3) h2) h3) h4)
        · rcases hb 0 4 1 2 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (sb (ad (zs r2 (-3)) (zs r3 4)) (zs h1 2)) h2) (zs h3 3)) (zs h4 2)) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (sb (ad (sb (ng r1) (zs r2 2)) (zs r3 2)) h1) h2) h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (sb (ng r2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (ad (ng r2) (zs r3 2)) h2) h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb (ad r1 (zs r2 2)) (zs r3 2)) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad r2 h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad r2 (zs h1 2)) h2) h3) (zs h5 2))
          · exact hU 2 4 _ (by decide +kernel) (ad (ad (sb r1 r3) h1) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (sb (ad (sb (ng r1) r2) (zs r3 2)) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (ad (sb r2 (zs h1 2)) h2) h3) (zs h5 2))
        · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (zs r1 2) r2) h2) h3) (zs h4 2))
        · exact hE 0 4 _ (by decide +kernel) (ad (sb (sb r1 r2) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad r1 h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb r2 r3) h1) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r3 h1) h4)
      · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h2) h3)
      · exact hE 0 4 _ (by decide +kernel) (ad (ad (ng h1) h2) h3)
    · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h1) h2)
    · rcases hb 3 0 2 4 1 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · rcases hb 1 0 2 4 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r3) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r2) h4)
        · exact hE 0 4 _ (by decide +kernel) (ad (sb (sb r1 r3) h3) h4)
        · rcases hb 0 2 3 1 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb r1 h1) h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (sb (ad r2 h1) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (ad r2 r3) h1) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (sb (ad (ng r1) r3) h2) h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (ad (sb (ad (sb (sb r1 r3) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad r3 h1) h3) h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (sb r2 r3) (zs h1 2)) h2) h5)
          · exact hE 1 4 _ (by decide +kernel) (sb h2 h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb r1 r3) h2) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (sb r3 h4) h5)
        · exact hU 0 1 _ (by decide +kernel) (sb r2 h4)
        · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng h2) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h1) h4)
        · exact hU 1 4 _ (by decide +kernel) (sb (ad h1 h2) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb h1 h4)
        · exact hU 2 4 _ (by decide +kernel) (ad h2 h4)
      · exact hU 0 3 _ (by decide +kernel) (ad (ad (ng r2) r3) h3)
      · exact hU 0 2 _ (by decide +kernel) (ad (ng h2) h3)
      · exact hE 0 4 _ (by decide +kernel) (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) h3)
      · exact hU 0 1 _ (by decide +kernel) (sb r2 h3)
      · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad r2 h1) h2) h3)
      · rcases hb 1 4 0 2 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 (zs r2 2)) r3) (zs h1 2)) h2) (zs h3 2)) h4)
        · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (ad (ng r2) r3) h1) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb r1 r3) h1) h4)
        · exact hU 2 4 _ (by decide +kernel) (ad (ad (sb (ng r2) h1) h3) h4)
        · rcases hb 0 2 3 1 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hE 0 4 _ (by decide +kernel) (sb (sb r2 h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad r1 r2) h1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ad (zs r1 2) r3) h2) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (ad (zs r2 (-2)) r3) (zs h1 2)) h2) h4) (zs h5 2))
          · exact hU 2 4 _ (by decide +kernel) (sb h1 h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (ad r1 h1) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 r2) r3) (zs h1 2)) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (sb (ad (sb (zs r2 2) r3) (zs h1 2)) h2) (zs h3 2)) h4) (zs h5 2))
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (ad (sb r2 r3) h1) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ad (sb r1 r2) r3) h1) h4) h5)
        · exact hE 0 4 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h3) h4)
        · rcases hb 0 4 1 2 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 3 _ (by decide +kernel) (sb (sb (ad (ad (ad r1 r2) h1) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (zs r1 2) r2) h1) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (sb r1 r3) h1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ng r2) h1) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) (zs h3 2)) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h3) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad r1 h1) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (sb (ad (zs r1 2) r2) (zs r3 2)) (zs h1 3)) (zs h3 2)) h4) (zs h5 2))
        · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (sb (ad r1 r2) r3) (zs h1 2)) h3) h4)
      · exact hU 1 4 _ (by decide +kernel) (sb (ad h1 h2) h3)
      · exact hU 1 4 _ (by decide +kernel) (ad (ad (ng r1) r2) h3)
      · exact hE 2 4 _ (by decide +kernel) (sb (ad (sb r1 r3) h1) h3)
    · rcases hb 0 2 3 1 4 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 1 2 _ (by decide +kernel) (sb r2 h3)
      · exact hU 1 4 _ (by decide +kernel) (ad (ad (ng r1) h2) h3)
      · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h3)
      · rcases hb 1 2 3 0 4 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · rcases hb 1 0 4 3 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad (sb r2 h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad r3 h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (ng h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb (ad h1 h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb r3 h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) r3) h2) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (ad (ad (zs r3 2) h1) h2) (zs h3 2)) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (ad (ad r2 h1) h2) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (ad (sb (zs r2 2) (zs r3 2)) h1) h2) h4) (zs h5 2))
        · exact hU 0 4 _ (by decide +kernel) (ad h2 h4)
        · rcases hb 1 3 0 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · rcases hb 1 0 2 4 3 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb r3 h4) h5) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (zs r2 2) r3) h4) h5) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (sb (ad (zs r2 (-2)) r3) (zs h1 2)) (zs h2 2)) (zs h3 4)) (zs h4 3)) h5) (zs h6 4))
            · exact hU 1 4 _ (by decide +kernel) (ad (ng h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (sb (ad (ad (zs r1 (-2)) (zs r2 4)) r3) h4) h5) (zs h6 4))
            · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb (ad (ad (sb r2 r3) h1) h2) h3) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ad (ad (ad (ng r1) r2) r3) h1) h2) h4) h5) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (ad (ad (sb (zs r2 6) (zs r3 3)) (zs h1 2)) (zs h2 2)) (zs h3 4)) h4) (zs h5 3)) (zs h6 4))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ad (ad (zs r2 (-2)) r3) (zs h1 2)) (zs h2 2)) h4) (zs h5 3)) (zs h6 4))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (ad (ad (sb (zs r2 2) r3) (zs h1 2)) (zs h2 2)) (zs h3 2)) h4) (zs h5 3)) (zs h6 2))
          · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r3) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h3) h5)
          · rcases hb 1 0 4 3 2 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (ad (sb (ad (sb (zs r1 (-4)) (zs r2 2)) (zs r3 9)) (zs h1 2)) (zs h2 2)) (zs h4 9)) (zs h5 5)) (zs h6 7))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (sb r1 r3) h2) h3) h4) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h6)
            · exact hU 1 4 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb (ad (ng r1) (zs r2 2)) r3) h1) h2) h4) h5) h6)
            · exact hU 1 4 _ (by decide +kernel) (sb (ad (sb (ad (ad (ng r1) r3) h3) h4) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (sb (ad (sb (ad (zs r1 10) (zs r2 2)) (zs r3 19)) (zs h1 2)) (zs h2 2)) (zs h4 8)) (zs h5 4)) (zs h6 11))
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (sb (ad (ad (ad (ad (zs r1 (-5)) (zs r2 6)) r3) h1) (zs h2 4)) h4) (zs h5 2)) (zs h6 5))
            · exact hU 0 2 _ (by decide +kernel) (ad (ad (ad (sb (sb r1 r3) h2) h3) h5) h6)
            · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (sb (ad (ad (sb (zs r2 2) r3) h1) h2) h3) h4) h5) h6)
            · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb (zs r2 3) (zs r3 3)) h1) h2) h4) h5) (zs h6 2))
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r1 r3) h1) h2) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (sb r3 h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ad (sb (zs r1 2) (zs r3 2)) h1) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb h3 h5)
          · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (ng r3) h1) h3) h5)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ad (sb (ad (ng r1) r3) h1) h2) h4)
        · rcases hb 2 1 0 4 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng r1) r2) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r3) h2) h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (sb (ad h3 h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ng h1) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad r1 h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r1) r3) h1) h3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb r1 h1) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ng r2) r3) h1) h3) h5)
          · exact hU 1 4 _ (by decide +kernel) (sb (sb (ad (ad (ad (ng r1) r3) h1) h2) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (ng h1) h3) h4) h5)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb r2 h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (sb (ad r1 r2) r3) h1) h2) h4)
        · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (ng r1) h2) h3) h4)
        · exact hU 0 3 _ (by decide +kernel) (sb h3 h4)
      · exact hU 1 3 _ (by decide +kernel) (ad (ad (sb (ad (ng r1) r3) h1) h2) h3)
      · rcases hb 0 4 1 2 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hE 1 4 _ (by decide +kernel) (ad (ng r1) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb (ad (sb (zs r1 (-4)) (zs r2 3)) (zs r3 2)) h1) h2) (zs h3 2)) (zs h4 5))
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (ng r3) h1) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (sb (sb (ng r1) (zs r3 2)) (zs h1 2)) h2) (zs h3 2)) (zs h4 3))
        · exact hE 3 4 _ (by decide +kernel) (sb (ad (sb r2 r3) h3) h4)
        · rcases hb 1 0 2 4 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · rcases hb 1 2 3 0 4 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (sb (ad (sb (sb (zs r1 2) r2) (zs r3 4)) (zs h1 2)) (zs h2 2)) (zs h3 4)) (zs h5 3)) (zs h6 7))
            · exact hU 0 4 _ (by decide +kernel) (ad h2 h6)
            · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ad (sb (ad (ad (zs r1 (-4)) (zs r2 2)) (zs r3 2)) h1) h2) (zs h3 3)) (zs h5 5)) (zs h6 5))
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (sb (zs r1 2) r2) r3) h2) h4) h6)
            · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb (ad (sb r2 r3) h1) h2) h3) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (ad h3 h5) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (sb (sb (sb (sb (zs r1 6) (zs r2 3)) (zs r3 3)) h1) (zs h2 4)) (zs h3 2)) (zs h4 5)) (zs h6 5))
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (ad (sb (ad (sb (zs r1 (-8)) (zs r2 2)) (zs r3 5)) (zs h1 8)) (zs h2 8)) (zs h3 6)) (zs h5 6)) (zs h6 11))
            · exact hU 1 4 _ (by decide +kernel) (sb (sb (ad (ad (ad (zs r1 (-2)) r2) r3) (zs h2 2)) h4) h6)
            · exact hU 0 2 _ (by decide +kernel) (sb (sb (sb (sb (ad (ad (ad (ad (zs r1 (-2)) (zs r2 3)) r3) h1) (zs h2 2)) h3) (zs h4 3)) h5) (zs h6 3))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r2) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (ad (sb (zs r1 2) (zs r3 2)) h1) h2) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (ng h1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb r2 h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad (ad (zs r1 (-2)) r2) (zs r3 2)) h1) h2) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h1) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad (zs r1 (-4)) (zs r3 4)) (zs h1 2)) (zs h2 2)) (zs h3 2)) (zs h4 3)) (zs h5 3))
          · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (sb (sb (ad (ng r1) (zs r2 3)) (zs r3 2)) (zs h1 2)) h2) (zs h3 2)) (zs h5 3))
          · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad (ad (zs r1 (-2)) r2) r3) h1) h2) h3) h4) h5)
        · exact hE 2 4 _ (by decide +kernel) (sb h1 h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (sb (ad (zs r1 (-4)) (zs r3 4)) (zs h1 2)) (zs h2 2)) h3) (zs h4 3))
        · exact hU 1 4 _ (by decide +kernel) (sb (sb (ad (ad (ad (ng r1) r3) h1) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (sb (sb (ad (sb (zs r1 2) (zs r3 2)) (zs h1 4)) h2) h3) (zs h4 3))
      · exact hE 3 4 _ (by decide +kernel) (ad (ng h1) h3)
      · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h1) h2) h3)
      · exact hE 1 4 _ (by decide +kernel) (ad (ng h2) h3)
      · rcases hb 0 3 1 2 4 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 3 _ (by decide +kernel) (sb r3 h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ng r1) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (ng r3) h1) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (sb (ng r1) h3) h4)
        · exact hE 3 4 _ (by decide +kernel) (ad (ad (sb (ad (ng r2) r3) h1) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r1 r3) h1) h2) h4)
        · exact hE 2 4 _ (by decide +kernel) (ad (sb (sb r1 r2) h2) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (sb (ad (zs r1 (-2)) (zs r3 2)) h1) h2) h4)
        · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r3) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (ng r1) r2) h3) h4)
    · exact hE 2 4 _ (by decide +kernel) (sb (ad (sb r1 r3) h1) h2)
  · rcases hb 0 2 3 4 1 (by decide) with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
    · exact hU 1 2 _ (by decide +kernel) (sb r2 h2)
    · exact hE 1 4 _ (by decide +kernel) (ad (ad (ng r3) h1) h2)
    · exact hU 1 2 _ (by decide +kernel) (ad (sb (ng r1) h1) h2)
    · exact hU 1 4 _ (by decide +kernel) (ad (ng r1) h2)
    · exact hE 2 4 _ (by decide +kernel) (ad (ad (sb r1 r3) h1) h2)
    · rcases hb 0 2 3 1 4 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 1 2 _ (by decide +kernel) (sb r2 h3)
      · exact hE 1 4 _ (by decide +kernel) (ad (ad (ng r3) h1) h3)
      · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h3)
      · rcases hb 1 2 3 0 4 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng h1) h2) h4)
        · rcases hb 1 0 4 3 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (sb (ad (ng r1) r3) h1) h3) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb r2 r3) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad r1 h2) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad r2 h2) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb r3 h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ad (sb r1 r3) h2) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (ad (sb (ad r1 r2) (zs r3 2)) h2) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (sb r1 r3) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (ad r1 h2) h3) h4) h5)
        · rcases hb 1 2 4 3 0 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng h1) h2) h5)
          · rcases hb 1 0 3 2 4 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (sb r1 r2) h2) h4) h5) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h2) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (sb r1 (zs r2 2)) h1) h4) h5) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ad (sb (ng r2) h2) (zs h3 2)) h4) h5) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (ad (ng r1) (zs r3 2)) h1) h4) h5) (zs h6 2))
            · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (ng r1) (zs r2 2)) h2) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb h3 h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 r2) r3) h1) h4) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb r1 (zs r3 2)) h1) (zs h3 2)) h4) h5) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (sb (ad (ad r1 (zs r2 2)) h1) (zs h3 2)) h4) h5) (zs h6 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad r2 h2) h3) h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (sb (ng r1) h1) h2) h3) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb r2 r3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (ng r2) h1) h3) h4) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (ad (sb r2 r3) h2) h5)
          · rcases hb 1 0 4 3 2 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (sb (ad (zs r2 2) (zs h2 2)) h3) (zs h4 2)) h5) (zs h6 2))
            · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (sb (ad r2 h2) h3) h4) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ng h2) h3) h4) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb r1 r2) h2) h4) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb r3 h6)
            · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb (ad (ad (ng r1) (zs r2 2)) h2) h4) h5) h6)
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (zs r3 2) h3) h5) (zs h6 2))
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (sb (ad (zs r2 4) (zs h1 2)) h3) (zs h4 2)) (zs h5 5)) (zs h6 4))
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (zs r2 2) (zs r3 2)) h3) h5) (zs h6 2))
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (ng r3) h1) h3) h4) h5)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h2) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (ng h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb r2 h3) h4)
        · rcases hb 3 1 4 0 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (zs r1 (-2)) r3) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h2) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ng h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb h2 h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (sb (ad (sb r1 r2) r3) h1) h2) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (zs r1 2) r3) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (sb (ad (ad (zs r1 (-3)) r2) r3) h1) h2) (zs h3 2)) h4) (zs h5 2))
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (sb (ad (ng r1) r3) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ng h2) h3) h5)
        · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h1) h4)
        · exact hU 0 3 _ (by decide +kernel) (sb h3 h4)
      · exact hU 1 3 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h2) h3)
      · exact hE 1 4 _ (by decide +kernel) (sb h2 h3)
      · exact hU 3 4 _ (by decide +kernel) (ad (ng h2) h3)
      · rcases hb 0 2 4 1 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (sb r2 h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (sb (ad r1 (zs r2 2)) r3) (zs h2 2)) h3) (zs h4 2))
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ng r1) r3) h3) (zs h4 2))
        · exact hU 3 4 _ (by decide +kernel) (ad (ng r3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ad (ng r1) r3) (zs h2 2)) h3) (zs h4 2))
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r1) r3) (zs h1 2)) (zs h2 2)) h3) (zs h4 2))
        · rcases hb 1 0 3 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · rcases hb 1 2 3 0 4 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h5) h6)
            · exact hU 0 3 _ (by decide +kernel) (ad h3 h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (sb r1 r3) h3) (zs h5 2)) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (ng r2) r3) h1) h4) h6)
            · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (sb (ad (ng r1) r3) (zs h1 2)) (zs h2 2)) h3) (zs h6 2))
            · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (sb (ad (ng r1) r3) h1) h2) h3) h5) h6)
            · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb r2 r3) h2) h4) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (ad h3 h5) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (sb (ad (sb (zs r1 (-5)) (zs r2 4)) (zs r3 9)) (zs h1 8)) (zs h2 2)) (zs h3 3)) (zs h4 6)) (zs h6 6))
            · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (ad (ad (sb (ad (sb (zs r1 (-4)) (zs r2 2)) (zs r3 5)) (zs h1 4)) h2) (zs h3 2)) (zs h4 3)) (zs h5 2)) (zs h6 3))
          · exact hU 0 3 _ (by decide +kernel) (ad h3 h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb r1 r3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (ng r2) r3) h1) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad r2 h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) r3) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (ad r1 r2) r3) h1) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h3) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (sb (ad (sb (zs r1 (-5)) (zs r2 4)) (zs r3 9)) (zs h1 8)) (zs h2 2)) (zs h3 3)) (zs h4 6)) (zs h5 6))
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb (ad (zs r1 (-3)) (zs r3 3)) (zs h1 2)) h3) (zs h4 2)) (zs h5 2))
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h2) h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h2) h4)
        · exact hU 2 4 _ (by decide +kernel) (ad h3 h4)
      · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h1) h3)
      · rcases hb 0 2 4 1 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (sb r2 h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad r2 h2) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h4)
        · exact hE 1 4 _ (by decide +kernel) (sb (ad r3 h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (ad (sb h1 h2) h4)
        · exact hE 1 4 _ (by decide +kernel) (sb h2 h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h1) h3) h4)
        · exact hU 2 4 _ (by decide +kernel) (ad h3 h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h2) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h2) h3) h4)
    · rcases hb 3 0 2 4 1 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · rcases hb 3 4 2 0 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h1) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb (ad r2 h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ng h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad r2 h2) h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (sb (ad (ng r1) r2) h4)
        · rcases hb 0 2 3 1 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 1 2 _ (by decide +kernel) (sb r2 h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (sb (ad (ng r1) (zs r3 2)) h1) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (sb (ad (zs r1 (-2)) r3) h1) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (ad (ng r1) r2) r3) h2) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad (zs r1 (-2)) (zs r3 2)) h1) h2) h3) h4) h5)
          · exact hU 3 4 _ (by decide +kernel) (sb h2 h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (ad (ng r1) r3) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (zs r1 2) r3) h1) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb r2 r3) h1) h2) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad r1 h4) h5)
        · exact hE 2 4 _ (by decide +kernel) (sb h2 h4)
        · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ng r2) r3) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb h2 h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (ng r1) r3) h3) h4)
      · exact hU 0 3 _ (by decide +kernel) (ad (ad (ng r2) r3) h3)
      · rcases hb 2 0 3 4 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · rcases hb 0 2 3 1 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (ad (sb (ng r1) r2) r3) h1) h3) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (sb (ad (ad (zs r2 2) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ad (sb r2 r3) h1) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ad (sb (ad r1 (zs r2 2)) r3) (zs h1 2)) h2) h3) h4) h5)
          · exact hE 2 4 _ (by decide +kernel) (ad (ad (sb r1 r3) h1) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ng r2) r3) h1) h3) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (sb (ad (ad (sb (zs r2 2) r3) (zs h1 2)) (zs h2 2)) h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (sb r1 r2) h3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (sb (ad (sb (ng r1) r2) (zs r3 2)) (zs h1 2)) h2) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (sb (ad (ad (sb (zs r2 2) r3) (zs h1 2)) h2) h3) h4) h5)
        · rcases hb 0 4 1 2 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (sb (ad (zs r1 4) (zs r2 2)) (zs r3 3)) (zs h1 4)) h3) (zs h4 2)) (zs h5 3))
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (sb r3 h1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ad (sb (sb r1 r2) (zs r3 3)) h1) h3) (zs h4 2)) (zs h5 3))
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (ng r2) h1) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (sb (ad (sb (zs r1 (-2)) r2) (zs r3 3)) (zs h1 5)) (zs h3 2)) h4) (zs h5 3))
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (ad (sb r1 r3) h1) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (ad r2 h1) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb r1 r3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (ng h1) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad (sb (sb (ad (sb (ng r1) r2) (zs r3 2)) (zs h1 2)) h2) (zs h3 2)) h4) h5)
        · exact hE 1 4 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h1) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (ng h2) h4)
        · exact hE 0 4 _ (by decide +kernel) (ad (ad (sb r1 r3) h1) h4)
        · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad r2 h1) h2) h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h2) h4)
        · exact hU 0 2 _ (by decide +kernel) (sb h3 h4)
        · exact hE 2 4 _ (by decide +kernel) (sb (ad (ad (sb r1 r3) h1) h2) h4)
        · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) h3) h4)
      · exact hE 0 4 _ (by decide +kernel) (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) h3)
      · exact hU 0 1 _ (by decide +kernel) (sb r2 h3)
      · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad r2 h1) h2) h3)
      · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h2) h3)
      · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (ng r1) r2) h1) h3)
      · exact hU 1 2 _ (by decide +kernel) (sb h2 h3)
      · exact hU 2 4 _ (by decide +kernel) (ad h1 h3)
    · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h1) h2)
    · rcases hb 1 4 0 3 2 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb (ad (ng r1) r3) h1) h2) h3)
      · rcases hb 2 1 3 4 0 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (zs r1 2) r2) h3) h4)
        · exact hE 0 4 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h1) h3) h4)
        · rcases hb 1 0 4 3 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (zs r1 2) r2) h1) (zs h3 2)) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (ng h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb r1 r2) (zs r3 2)) h1) (zs h3 2)) h4) (zs h5 2))
          · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb (sb (ng r1) h1) h3) h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ad (ad (ng r2) r3) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb r3 h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) r3) h2) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb r2 r3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (ad (ad (sb r1 r2) (zs r3 2)) h1) (zs h2 2)) (zs h3 2)) (zs h4 3)) (zs h5 2))
          · exact hE 0 4 _ (by decide +kernel) (ad (ad (sb (ng h2) h3) h4) h5)
        · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ng r1) r2) h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad h2 h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ng h1) h4)
        · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r3) h2) h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h1) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h2) h4)
        · rcases hb 1 0 2 4 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad (sb (ad (ng r1) r3) h1) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r2) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad r1 h1) h3) h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (sb (ng r1) h1) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb r2 h5)
          · exact hU 1 4 _ (by decide +kernel) (ad h4 h5)
          · exact hE 2 4 _ (by decide +kernel) (ad (sb (ad (sb (sb r1 r2) r3) h3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (sb (ad (ad (ad (ng r2) r3) h2) h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (sb (sb r2 r3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad r3 h4) h5)
      · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h3)
      · rcases hb 1 0 2 4 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad (ad (ad (ng r1) r2) r3) h2) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r2) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad (ng h1) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r2) h2) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb r2 h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb (ng r2) h1) h3) h4)
        · rcases hb 0 4 1 2 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (sb (ad (zs r1 (-3)) (zs r3 2)) (zs h1 2)) h2) h4) (zs h5 2))
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (ng r2) h3) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (ng r1) (zs r2 2)) (zs r3 2)) h2) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (ng h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ad (sb (sb (zs r1 2) r2) r3) h1) h2) h3) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (sb (ad (ad (zs r1 (-2)) r2) (zs r3 2)) h1) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ng r2) r3) h1) h3) h5)
          · exact hE 2 4 _ (by decide +kernel) (sb h1 h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (sb r1 (zs r2 2)) h2) (zs h3 2)) h4) (zs h5 2))
          · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad (ad (ng r1) r2) r3) h2) h4) h5)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (ng h1) h3) h4)
        · exact hE 0 4 _ (by decide +kernel) (ad (sb (ad (sb (zs r2 2) r3) h1) h3) h4)
        · exact hU 0 3 _ (by decide +kernel) (sb (ad (sb (ad (ng r2) r3) h1) h3) h4)
      · exact hU 0 3 _ (by decide +kernel) (ad (ad r1 h1) h3)
      · exact hU 1 4 _ (by decide +kernel) (sb (ad (sb (ad (zs r1 (-2)) (zs r3 2)) h1) h2) h3)
      · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb (ad (ad (zs r1 (-2)) r2) r3) h1) h2) h3)
      · exact hU 0 2 _ (by decide +kernel) (sb r3 h3)
      · rcases hb 2 1 0 4 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng r1) r2) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad h3 h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb (ng r1) h1) h3) h4)
        · rcases hb 0 3 1 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (ad (zs r1 (-3)) r2) (zs h2 3)) (zs h3 2)) h4) (zs h5 4))
          · exact hU 0 3 _ (by decide +kernel) (sb (sb (ad (ad r2 r3) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (sb r1 r2) (zs r3 2)) h2) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (ad r1 r2) r3) h1) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad r2 h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (ad (sb (sb (sb (zs r1 5) (zs r2 3)) (zs r3 4)) (zs h2 5)) (zs h3 2)) (zs h4 3)) (zs h5 4))
          · exact hE 2 4 _ (by decide +kernel) (ad (sb (sb r1 r2) h2) h5)
          · exact hE 2 4 _ (by decide +kernel) (sb h1 h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (ad (sb (ad r1 r2) (zs r3 4)) (zs h1 4)) h2) (zs h3 2)) (zs h4 3)) (zs h5 4))
          · exact hE 0 4 _ (by decide +kernel) (ad (sb r3 h4) h5)
        · exact hU 0 2 _ (by decide +kernel) (ad r1 h4)
        · exact hU 0 3 _ (by decide +kernel) (sb (sb (ad (ad (ad (ad (ng r1) r2) r3) h1) h2) h3) h4)
        · exact hU 3 4 _ (by decide +kernel) (ad (sb r1 r3) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb (ad r1 h1) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r2) h2) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad r2 h1) h2) h3) h4)
      · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h2) h3)
    · exact hU 2 4 _ (by decide +kernel) (ad h1 h2)
  · rcases hb 0 2 4 1 3 (by decide) with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
    · exact hU 1 2 _ (by decide +kernel) (sb r2 h2)
    · exact hE 2 4 _ (by decide +kernel) (ad (ng r2) h2)
    · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h2)
    · exact hU 1 2 _ (by decide +kernel) (ad (sb (ng r1) h1) h2)
    · rcases hb 2 1 4 0 3 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng r1) r2) h3)
      · exact hU 0 1 _ (by decide +kernel) (ad (ng h2) h3)
      · rcases hb 3 1 4 0 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (ad r1 r2) r3) h3) h4)
        · exact hE 0 4 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h3) h4)
        · exact hU 2 3 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h3) h4)
        · rcases hb 0 2 3 1 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 1 2 _ (by decide +kernel) (sb r2 h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 (zs r2 2)) r3) h1) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (sb r1 r2) (zs r3 2)) h1) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (sb (sb r2 r3) h2) h3) h4) h5)
          · exact hE 3 4 _ (by decide +kernel) (sb h2 h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (ad (sb (ad (sb (ad (zs r2 (-2)) (zs r3 2)) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ad (sb r1 r2) h1) (zs h2 2)) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad r1 (zs r2 5)) (zs r3 4)) (zs h1 3)) (zs h3 2)) (zs h4 3)) (zs h5 2))
          · exact hE 0 4 _ (by decide +kernel) (ad (sb r2 h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb r2 r3) h1) h2) h5)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h2) h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h1) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb (ad (ng h2) h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad h2 h4)
        · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad r1 r2) r3) h1) h4)
      · exact hE 0 4 _ (by decide +kernel) (sb (ad (ad r1 h1) h2) h3)
      · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h2) h3)
      · exact hU 0 3 _ (by decide +kernel) (ad r1 h3)
      · exact hU 1 2 _ (by decide +kernel) (ad (ng h1) h3)
      · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (sb (ad r1 r2) r3) h1) h2) h3)
      · exact hE 1 4 _ (by decide +kernel) (sb h1 h3)
      · rcases hb 2 0 4 1 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · rcases hb 0 2 3 1 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 3 _ (by decide +kernel) (sb (sb (ad (ad r1 r2) h1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (sb r1 r3) h1) h3) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (sb (ad (ad (zs r1 2) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad (zs r1 2) r2) r3) (zs h1 2)) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r1) r3) h1) h3) h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h1) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (sb (ad (ad (sb (zs r1 2) r3) (zs h1 2)) (zs h2 2)) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (ad (ng r1) r2) h3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (ad (sb (sb (ad (zs r1 (-2)) (zs r3 2)) (zs h1 2)) h2) h3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 r2) r3) (zs h1 2)) h2) h3) h5)
        · exact hU 0 1 _ (by decide +kernel) (ad (ng h2) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h1) h4)
        · exact hE 0 4 _ (by decide +kernel) (sb (ad (ad r1 h1) h2) h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h2) h4)
        · rcases hb 0 3 1 4 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad r1 r3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb h1 h3) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (ad r1 r2) h1) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (ng r2) r3) h1) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (sb r3 h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (sb (ad (ad (sb (ad r1 r2) r3) (zs h1 2)) h2) (zs h3 2)) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb (sb (ad (ng r2) (zs r3 2)) h1) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (ad (ng h1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (sb (ad r1 r2) r3) (zs h1 2)) h3) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad r1 h1) h2) h3) h5)
        · exact hU 1 3 _ (by decide +kernel) (ad (ng h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (ad (sb r2 r3) h1) h2) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h3) h4)
    · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h1) h2)
    · rcases hb 0 2 3 1 4 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ng r1) h1) h2) h3)
      · exact hU 1 4 _ (by decide +kernel) (sb (ad r2 h2) h3)
      · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h3)
      · rcases hb 1 2 3 0 4 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng h1) h2) h4)
        · rcases hb 1 0 4 3 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad r2 h2) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (ng r1) h1) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h1) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb r3 h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ng r2) h1) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (ad (sb (ng r3) h1) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (sb (ng r2) h1) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (ad (ng r2) r3) h1) h4) h5)
        · rcases hb 1 2 4 3 0 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng h1) h2) h5)
          · rcases hb 1 0 3 2 4 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (sb (ad (ng r1) r3) h1) h3) h4) h5) (zs h6 2))
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb (ng r1) h1) h3) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad (ad (ad (ng r1) (zs r2 2)) r3) h1) (zs h2 2)) h3) (zs h4 3)) h5) (zs h6 4))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ad (ad (sb r1 r3) h1) h3) h4) h5) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad (sb (sb (zs r1 3) (zs r2 2)) (zs r3 3)) h1) (zs h2 2)) h3) (zs h4 3)) h5) (zs h6 4))
            · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (sb (ad (ad (zs r1 (-2)) r2) r3) h1) h3) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb h3 h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (ng h2) h3) h4) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (ad (ad (ad (ad (zs r1 3) (zs r2 2)) r3) h1) (zs h2 2)) (zs h3 7)) h4) (zs h5 3)) (zs h6 4))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ad (ad (sb (sb (zs r1 3) (zs r2 2)) (zs r3 3)) h1) (zs h2 2)) h3) h4) (zs h5 3)) (zs h6 4))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (ng r1) r3) h1) h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (sb (ng r1) h1) h2) h3) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h2) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb r1 r3) h2) h4) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (ad (sb (ng r1) h1) h3) h5)
          · rcases hb 1 0 4 3 2 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (ad (sb (sb (ad (sb (zs r1 (-10)) (zs r2 2)) (zs r3 10)) (zs h1 8)) (zs h2 2)) (zs h3 5)) (zs h4 10)) (zs h5 5)) (zs h6 8))
            · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (sb (ad (ng r1) r3) h1) h4) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (sb (ad (ad (ad (ad (zs r1 2) r2) r3) (zs h1 3)) h2) (zs h3 2)) (zs h4 4)) (zs h5 2)) (zs h6 5))
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (sb (ad (sb (ad (sb (zs r1 2) (zs r2 4)) r3) (zs h1 2)) h2) (zs h3 2)) h4) (zs h5 2)) (zs h6 5))
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (sb (ad (ad (sb (ad (ad (zs r1 (-3)) r2) r3) (zs h1 2)) h2) (zs h3 3)) h4) (zs h5 2)) (zs h6 5))
            · exact hU 0 1 _ (by decide +kernel) (sb r3 h6)
            · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb (ad (sb (ad (ad (zs r1 (-2)) r2) r3) h1) h3) h4) h5) h6)
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (sb (sb (ad (sb (ng r1) r2) (zs r3 6)) h2) (zs h3 2)) h4) (zs h5 3)) (zs h6 5))
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (ad (sb (ad (ad (zs r1 (-2)) (zs r2 2)) (zs r3 2)) (zs h2 2)) h3) (zs h4 2)) (zs h5 5)) (zs h6 4))
            · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (sb (ad (ad (sb (zs r1 2) (zs r2 2)) (zs r3 2)) (zs h2 2)) (zs h3 3)) (zs h4 2)) (zs h5 3)) (zs h6 4))
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (ad r1 r2) (zs r3 2)) h2) h4) h5)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h2) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb (ad r1 r2) r3) h1) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (ng r1) h1) h2) h3) h4)
        · rcases hb 3 1 4 0 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (zs r1 (-2)) r3) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad r1 h1) h3) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ng h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (zs r2 2) r3) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (ad (ad (sb (ad (zs r1 3) r2) r3) h1) h2) (zs h3 2)) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (zs r1 2) r3) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (ad (sb (ad (ng r1) (zs r2 3)) r3) h1) h2) h4) (zs h5 2))
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb (ng r1) h1) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (ad (ad (sb (ad r1 (zs r2 2)) r3) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad r1 r2) r3) h1) h5)
        · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad r2 h2) h3) h4)
        · exact hU 0 3 _ (by decide +kernel) (sb h3 h4)
      · exact hU 1 3 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h2) h3)
      · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h1) h3)
      · exact hE 3 4 _ (by decide +kernel) (ad (ng h2) h3)
      · rcases hb 0 2 3 4 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ng r1) h1) h2) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ng r1) r3) h3) (zs h4 2))
        · exact hE 3 4 _ (by decide +kernel) (ad (ng r3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (ad r1 (zs r2 2)) r3) (zs h2 2)) h3) (zs h4 2))
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ad (sb r2 r3) h1) h2) h3) (zs h4 2))
        · rcases hb 1 0 3 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · rcases hb 1 2 3 0 4 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (ad (zs r2 3) (zs h1 2)) (zs h2 2)) (zs h5 3)) (zs h6 5))
            · exact hU 0 3 _ (by decide +kernel) (ad h3 h6)
            · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ad (sb (ad (ad (zs r1 (-2)) r2) r3) h1) h2) h3) (zs h5 2)) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (ng r2) r3) h1) h4) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ad (sb r2 r3) h1) h2) h3) (zs h6 2))
            · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (sb (ad (ng r1) r3) h1) h2) h3) h5) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (ng r1) r3) h1) h4) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (ad h3 h5) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (sb (ad (sb (zs r1 (-2)) r2) (zs r3 3)) (zs h1 3)) h2) h3) (zs h4 2)) (zs h6 2))
            · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (ad (ad (sb (ad (sb (zs r1 (-4)) (zs r2 2)) (zs r3 5)) (zs h1 4)) h2) (zs h3 2)) (zs h4 3)) (zs h5 2)) (zs h6 3))
          · exact hU 0 3 _ (by decide +kernel) (ad h3 h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb r1 r3) h2) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (ng r2) r3) h1) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad r2 h2) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) r3) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (ad r1 r2) r3) h1) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h3) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (sb (ad (sb (zs r1 (-2)) r2) (zs r3 3)) (zs h1 3)) h2) h3) (zs h4 2)) (zs h5 2))
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb (sb (ad (sb (zs r1 (-13)) (zs r2 2)) (zs r3 15)) (zs h1 8)) (zs h2 2)) (zs h3 5)) (zs h4 10)) (zs h5 10))
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (ng r1) r3) (zs h2 2)) h3) (zs h4 2))
        · exact hE 1 4 _ (by decide +kernel) (ad (ng h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (ng r1) r3) h1) h3) h4)
        · exact hE 2 4 _ (by decide +kernel) (sb (ad (sb r1 r3) h2) h4)
      · rcases hb 0 2 3 4 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ng r1) h1) h2) h4)
        · exact hU 1 4 _ (by decide +kernel) (sb (ad r2 h2) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) (zs r3 2)) h1) h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ng r1) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h2) h4)
        · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r1) r3) h1) h2) h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h2) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (sb h3 h4)
        · exact hE 2 4 _ (by decide +kernel) (sb (ad (sb r1 r3) h2) h4)
      · exact hE 2 4 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h1) h3)
    · rcases hb 1 4 0 3 2 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · rcases hb 1 0 2 4 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hE 0 4 _ (by decide +kernel) (sb h3 h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r2) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ng h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad (ng h1) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb r2 h4)
        · rcases hb 0 3 1 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (sb (ad r1 (zs r3 2)) h2) h4) (zs h5 2))
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (ad (ng r1) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad r2 h2) h3) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (ad (ng r1) r3) h1) h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (ad h1 h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (sb r1 r2) r3) h2) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (sb r3 h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb r3 h1) h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (ad (ad (ng r1) r2) h2) h5)
        · exact hU 1 3 _ (by decide +kernel) (ad (ad (ad (sb (ng r1) h1) h2) h3) h4)
        · exact hE 3 4 _ (by decide +kernel) (ad (sb r2 r3) h4)
        · exact hU 0 3 _ (by decide +kernel) (ad (ad (ad (sb (ad (ng r1) r2) h1) h2) h3) h4)
        · exact hE 0 4 _ (by decide +kernel) (sb (sb (sb (ad r1 h1) h2) h3) h4)
      · rcases hb 2 1 4 0 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (zs r1 2) r2) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (sb r2 r3) h1) h2) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (ng r1) r2) h3) h4)
        · rcases hb 1 4 2 0 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 1 3 _ (by decide +kernel) (ad (ad (sb (ad (sb (ad (zs r1 (-2)) r2) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r2) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb (sb r2 r3) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad r1 h1) h3) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r1) (zs r2 2)) r3) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad h2 h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) h2) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad r2 h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb r1 r2) h1) h4) (zs h5 2))
          · exact hU 1 3 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r2) h3) h4) h5)
        · exact hU 1 3 _ (by decide +kernel) (ad h2 h4)
        · exact hU 0 3 _ (by decide +kernel) (ad r1 h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ng h1) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h2) h4)
        · exact hE 1 4 _ (by decide +kernel) (sb h1 h4)
        · rcases hb 1 0 2 4 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 3 _ (by decide +kernel) (sb (sb (ad (ad r1 h1) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r2) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (ad (ad (sb (ng r1) h1) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad r1 h1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb r2 h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (ad (ad (ad (ng r3) h2) h3) h4) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (ng h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (ad (sb r2 r3) h2) h3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb r2 h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad h2 h3) h4) h5)
      · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h3)
      · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h1) h3)
      · rcases hb 2 1 0 4 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng r1) r2) h4)
        · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r2) h2) h3) h4)
        · rcases hb 0 3 1 4 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (ad (sb (ad (ng r1) r2) (zs r3 2)) h2) h4) (zs h5 2))
          · exact hE 0 4 _ (by decide +kernel) (ad (sb (ng r1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ad (ng r1) (zs r2 3)) h2) (zs h3 2)) (zs h4 3)) (zs h5 4))
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ad (sb (ad r1 (zs r2 3)) (zs r3 2)) (zs h1 2)) h2) h4) (zs h5 2))
          · exact hU 1 4 _ (by decide +kernel) (ad h1 h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (sb (sb (ad (sb r1 r2) r3) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ad (sb (zs r2 2) (zs r3 2)) h1) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (sb (sb (zs r1 3) r2) h2) (zs h3 2)) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (sb (sb (ad (sb (zs r1 3) (zs r2 5)) (zs r3 4)) (zs h1 4)) (zs h2 3)) (zs h3 2)) h4) (zs h5 4))
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb (ad (zs r1 3) (zs r2 3)) (zs r3 4)) (zs h1 4)) h2) (zs h3 2)) h4) (zs h5 4))
        · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (sb (ad (zs r1 (-2)) r2) h1) h2) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad r1 h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (sb (zs r1 2) r3) h1) h3) h4)
        · exact hE 0 4 _ (by decide +kernel) (ad (sb (ng h1) h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad h3 h4)
        · exact hU 0 1 _ (by decide +kernel) (sb (ad r1 h1) h4)
        · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad r1 h1) h3) h4)
      · exact hE 1 4 _ (by decide +kernel) (sb (ad (ng r1) r3) h3)
      · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (ng r2) r3) h1) h2) h3)
      · exact hU 0 2 _ (by decide +kernel) (sb r3 h3)
      · exact hE 0 4 _ (by decide +kernel) (ad (sb (sb (ad (ng r2) r3) h1) h2) h3)
      · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (sb (ng r1) r2) (zs r3 2)) h1) h3)
    · exact hE 1 4 _ (by decide +kernel) (sb h1 h2)
    · exact hU 2 3 _ (by decide +kernel) (sb h1 h2)
  · rcases hb 0 2 3 4 1 (by decide) with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
    · exact hU 1 2 _ (by decide +kernel) (sb r2 h2)
    · exact hU 2 3 _ (by decide +kernel) (sb r3 h2)
    · exact hU 3 4 _ (by decide +kernel) (ad (ad (ng r3) h1) h2)
    · exact hU 1 4 _ (by decide +kernel) (ad (ng r1) h2)
    · rcases hb 0 2 4 1 3 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 1 2 _ (by decide +kernel) (sb r2 h3)
      · exact hE 2 4 _ (by decide +kernel) (ad (ng r2) h3)
      · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h3)
      · exact hU 3 4 _ (by decide +kernel) (ad (ng r3) h3)
      · exact hU 3 4 _ (by decide +kernel) (ad (sb h1 h2) h3)
      · rcases hb 0 3 4 1 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad r1 r3) h2) h3) (zs h4 2))
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb (ad (ng r1) h1) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad r2 h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (ad (sb (ad (sb (ng r2) h1) h2) h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb h2 h3) h4)
        · exact hU 3 4 _ (by decide +kernel) (ad (sb (ad (sb r1 r2) h2) h3) h4)
        · exact hU 3 4 _ (by decide +kernel) (sb (ad (sb h1 h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb (ad (ad (ng r1) r2) h1) h2) h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad h3 h4)
      · exact hU 2 4 _ (by decide +kernel) (ad (ng h2) h3)
      · rcases hb 0 4 3 1 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (ad (sb (ad (ng r1) r2) r3) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad r2 h2) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h4)
        · exact hU 2 4 _ (by decide +kernel) (ad (ng r2) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ng h3) h4)
        · exact hU 3 4 _ (by decide +kernel) (ad (sb (sb r1 r2) h3) h4)
        · exact hU 3 4 _ (by decide +kernel) (ad (sb h1 h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad h2 h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ad (ad (ng h1) h2) h3) h4)
      · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (sb r2 r3) h1) h2) h3)
      · exact hE 1 4 _ (by decide +kernel) (ad (ng h1) h3)
    · rcases hb 2 1 4 0 3 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng r1) r2) h3)
      · rcases hb 1 0 4 3 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad r1 r2) r3) h1) (zs h2 2)) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h4)
        · rcases hb 0 3 1 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb r3 h2) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (sb (ad (sb (ng r1) (zs r2 2)) r3) h1) h2) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ng r2) h2) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad r1 h2) h4) h5)
          · exact hE 1 4 _ (by decide +kernel) (sb (ad (sb r2 r3) h2) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (ad (ng r2) r3) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb r1 r3) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (ad (ng r2) r3) h1) h2) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (sb r2 h4) h5)
          · exact hE 1 4 _ (by decide +kernel) (ad (sb (sb (ad (ng r1) r3) h1) h2) h5)
        · exact hU 0 3 _ (by decide +kernel) (sb (ad r2 h2) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb r3 h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (sb (zs r2 2) r3) h1) (zs h2 2)) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb r2 r3) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad h3 h4)
        · exact hU 2 4 _ (by decide +kernel) (ad (ad (ng r2) r3) h4)
      · rcases hb 3 0 2 4 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb r2 r3) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (zs r2 2) r3) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad h1 h4)
        · rcases hb 2 0 4 3 1 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb (ad (ng r1) r3) h3) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb (ad r1 (zs r2 2)) (zs r3 2)) h1) (zs h2 2)) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (ad r1 r2) h1) h2) (zs h3 2)) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (sb (ad (ng r1) r2) h1) h2) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb r3 h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (sb (ad (sb (ng r1) r2) (zs r3 2)) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ng r2) r3) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (ad (sb (ad r1 r2) (zs r3 2)) h1) h2) h4) (zs h5 2))
        · exact hU 0 1 _ (by decide +kernel) (sb r2 h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h2) h4)
        · rcases hb 2 4 0 3 1 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 r2) r3) h1) (zs h2 2)) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb (ad r1 r2) r3) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (ad (ad r1 r3) h1) h2) h3) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (sb (sb (ad (ng r1) r3) h1) h2) h3) h4) (zs h5 2))
          · exact hU 2 4 _ (by decide +kernel) (sb (ad (ad (sb (ng r1) h2) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r1) r3) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ng h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ad (ad (sb (ad r1 (zs r2 2)) (zs r3 3)) h1) h2) h3) h4) (zs h5 2))
          · exact hU 1 2 _ (by decide +kernel) (sb h4 h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r3 h4) h5)
        · exact hU 1 2 _ (by decide +kernel) (sb h2 h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (ng r1) r2) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h1) h4)
      · exact hU 0 1 _ (by decide +kernel) (ad (sb (ng h1) h2) h3)
      · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h2) h3)
      · exact hU 0 3 _ (by decide +kernel) (ad r1 h3)
      · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) h1) h2) h3)
      · rcases hb 3 1 4 2 0 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (sb (zs r1 (-2)) r2) (zs r3 2)) h2) h3) (zs h4 2))
        · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h2) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (zs r2 2) r3) h2) h3) h4)
        · rcases hb 0 4 1 2 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (sb (ad (zs r2 (-3)) (zs r3 4)) (zs h1 2)) (zs h2 3)) (zs h3 3)) (zs h4 2)) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (sb (ad (sb (ng r1) (zs r2 2)) (zs r3 2)) h1) (zs h2 2)) h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (sb (ng r2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (ad (ng r2) (zs r3 2)) h2) h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb (ad r1 (zs r2 2)) (zs r3 2)) h1) (zs h2 2)) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad r2 h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ad r2 (zs h1 2)) h2) h3) (zs h5 2))
          · exact hU 2 4 _ (by decide +kernel) (ad (ad (ad (sb r1 r3) h1) h2) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (sb (ad (sb (ng r1) r2) (zs r3 2)) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb r2 (zs h1 2)) h2) h3) (zs h5 2))
        · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (zs r1 2) r2) h2) h3) (zs h4 2))
        · exact hE 0 4 _ (by decide +kernel) (ad (sb (sb r1 r2) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad r1 h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ad (sb r2 r3) h1) h2) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb r3 h1) h2) h4)
      · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h2) h3)
      · exact hE 0 4 _ (by decide +kernel) (ad (ng h1) h3)
    · rcases hb 0 2 4 1 3 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 1 2 _ (by decide +kernel) (sb r2 h3)
      · exact hE 2 4 _ (by decide +kernel) (ad (ng r2) h3)
      · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h3)
      · exact hU 3 4 _ (by decide +kernel) (ad (ng r3) h3)
      · rcases hb 0 3 4 1 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb (ad (ad r1 r3) h1) h2) h3) (zs h4 2))
        · exact hU 1 2 _ (by decide +kernel) (sb (ad r2 h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ad (sb (ng r1) r3) h1) h2) h3) (zs h4 2))
        · exact hE 1 4 _ (by decide +kernel) (ad (ad (sb (ng r2) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (sb (ad (ng r1) (zs r2 2)) r3) h1) h2) h3) (zs h4 2))
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb h1 h2) h3) h4)
        · exact hU 3 4 _ (by decide +kernel) (ad (ad (sb (ad (sb r1 r2) h1) h2) h3) h4)
        · exact hU 3 4 _ (by decide +kernel) (sb (sb h2 h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (ng r1) r2) h2) h3) h4)
        · rcases hb 1 2 0 3 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 4 _ (by decide +kernel) (ad h2 h5)
          · rcases hb 1 0 4 2 3 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 1 2 _ (by decide +kernel) (sb h5 h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (sb (ad (ad (sb (ad (zs r1 (-2)) r2) (zs r3 2)) (zs h1 2)) (zs h2 2)) (zs h3 5)) (zs h4 4)) (zs h5 3)) (zs h6 7))
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (sb (ad (sb (sb (zs r1 2) r2) (zs r3 2)) (zs h1 2)) h2) (zs h3 2)) h4) h5) (zs h6 3))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ad (ad (ad (ad (sb (zs r1 3) (zs r2 7)) (zs r3 10)) h1) h2) h3) (zs h4 9)) (zs h5 6)) (zs h6 11))
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (ad (ad (sb (sb (zs r1 3) (zs r2 7)) r3) h1) h2) (zs h3 10)) (zs h4 2)) (zs h5 6)) (zs h6 11))
            · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb r1 r2) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (sb (sb (sb (sb (zs r1 2) r2) (zs r3 2)) h1) h2) h3) h4) (zs h5 2)) (zs h6 3))
            · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ad (sb r1 r3) h1) h2) (zs h3 3)) (zs h6 2))
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb (sb (sb (zs r2 2) (zs r3 2)) h1) h2) (zs h3 2)) h4) (zs h6 3))
            · exact hU 1 2 _ (by decide +kernel) (sb (ad h1 h3) h6)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (ad (ad (sb (ad (sb r1 r2) r3) h1) h3) (zs h4 2)) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb h3 h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb r2 r3) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (sb (ad (sb (ad (ng r1) (zs r2 2)) r3) h1) h2) h3) (zs h4 2)) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (sb r3 h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (sb (ad (sb r1 r2) r3) h1) h2) (zs h4 2)) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ad (sb (sb r1 r3) h1) h2) h3) (zs h4 2)) (zs h5 2))
      · exact hU 3 4 _ (by decide +kernel) (sb h2 h3)
      · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r3) h2) h3)
      · rcases hb 0 3 4 2 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 3 _ (by decide +kernel) (sb r3 h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ad (ng r1) h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (ad (sb (ng r2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad r2 h2) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r2) h1) h2) h4)
        · exact hU 3 4 _ (by decide +kernel) (ad (sb (ad (sb r1 r2) h1) h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (ad (sb (sb (ad (ng r2) r3) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h3) h4)
        · exact hU 3 4 _ (by decide +kernel) (ad (ng h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb h2 h4)
      · exact hU 2 3 _ (by decide +kernel) (ad (ng h1) h3)
      · exact hE 1 4 _ (by decide +kernel) (ad (ng h1) h3)
    · exact hU 2 4 _ (by decide +kernel) (ad h1 h2)
    · rcases hb 3 0 2 4 1 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · rcases hb 1 0 3 4 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r3) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad h2 h4)
        · exact hE 0 4 _ (by decide +kernel) (ad (sb (sb r1 r3) h3) h4)
        · rcases hb 0 4 3 1 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad (ad (ad (ad (zs r1 (-2)) r2) r3) h1) h2) h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (ad (sb (sb (sb (sb r1 r2) r3) h1) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (sb r1 r2) r3) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (sb (ng r2) h2) h3) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (sb (sb (sb (zs r1 4) (zs r2 3)) (zs r3 2)) (zs h1 2)) h2) h3) (zs h4 3)) (zs h5 2))
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (ad (ad (ng r1) r2) r3) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (ad (ad (zs r1 (-2)) (zs r2 2)) r3) h1) h2) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (ad (ng r1) r2) r3) h2) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad h2 h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad r3 h3) h4) h5)
        · exact hU 0 2 _ (by decide +kernel) (ad h3 h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad h1 h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb r1 r2) h2) h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h2) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h2) h4)
        · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) h1) h2) h4)
      · exact hU 0 3 _ (by decide +kernel) (ad (ad (ng r2) r3) h3)
      · exact hU 0 4 _ (by decide +kernel) (ad h1 h3)
      · exact hU 0 2 _ (by decide +kernel) (ad (ng h2) h3)
      · exact hU 0 1 _ (by decide +kernel) (sb r2 h3)
      · rcases hb 0 3 4 2 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hE 0 4 _ (by decide +kernel) (ad (ad (ng r3) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r3) h2) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (sb (ad (ad (ng r1) (zs r2 2)) (zs r3 2)) h1) h2) h3) (zs h4 2))
        · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (sb (ng r1) h1) h2) h3) (zs h4 2))
        · exact hU 0 2 _ (by decide +kernel) (ad (sb r3 h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (sb (ad (ad (ng r1) r2) r3) h1) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ng h2) h4)
        · rcases hb 1 0 4 3 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 1 2 _ (by decide +kernel) (sb (sb (sb (ad (sb (ad (ad (zs r1 (-2)) r2) (zs r3 2)) h1) h2) (zs h3 2)) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (ad (ad (sb (ad (sb (sb (zs r1 2) r2) (zs r3 2)) h1) h2) (zs h3 2)) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h5)
          · exact hE 1 4 _ (by decide +kernel) (ad (ad (sb (sb (sb r1 r2) r3) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad r2 h3) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (sb r3 h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (sb (ad (ng r2) (zs r3 2)) (zs h1 2)) (zs h3 3)) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ng r2) (zs r3 2)) h3) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (sb r3 h1) h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (ad (sb (sb r1 r2) h2) h3) h5)
        · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad r3 h2) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (ad (ad (ng r1) r2) r3) h1) h3) h4)
      · rcases hb 1 3 2 4 0 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 3 4 _ (by decide +kernel) (ad (ad (ng r3) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r2) h4)
        · exact hE 2 4 _ (by decide +kernel) (ad (ad (sb (sb (sb r1 r2) r3) h2) h3) h4)
        · rcases hb 0 3 4 2 1 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hE 0 4 _ (by decide +kernel) (ad (ad (sb (sb (ng r1) r3) h1) h3) (zs h5 2))
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (sb (sb r1 h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (sb (ad (ad (ad (zs r1 (-2)) (zs r2 4)) (zs r3 4)) (zs h2 4)) (zs h3 3)) h4) (zs h5 4))
          · exact hU 0 1 _ (by decide +kernel) (ad (ng h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (ad (ad (zs r1 (-2)) (zs r3 8)) (zs h1 8)) (zs h2 8)) (zs h3 11)) (zs h4 5)) (zs h5 8))
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (ad (sb (sb (sb (zs r1 2) r2) r3) (zs h2 2)) h3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb r3 h3) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (sb (ad (ad (ad (ad (zs r1 (-3)) (zs r2 2)) (zs r3 3)) h1) (zs h2 4)) (zs h3 3)) (zs h4 2)) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (ad (sb (sb (sb r1 r3) h1) (zs h2 2)) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (ad (ad (zs r1 (-10)) (zs r2 8)) (zs r3 8)) (zs h2 8)) (zs h3 11)) (zs h4 5)) (zs h5 8))
        · exact hE 0 4 _ (by decide +kernel) (sb (ad (sb (sb (ad (ng r1) (zs r2 2)) r3) h1) h3) (zs h4 2))
        · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad r1 h1) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad (sb r1 h2) h4)
        · exact hU 3 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h1) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad r2 h4)
        · exact hU 0 3 _ (by decide +kernel) (ad (sb r3 h1) h4)
      · exact hU 3 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h1) h3)
      · exact hU 1 4 _ (by decide +kernel) (ad (ad (ng r1) r2) h3)
      · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h1) h3)
    · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h1) h2)

/-! ## CC_5 in an arbitrary additive commutative group -/

/-- Pairing a difference of two basis vectors with a family. -/
lemma sP {Γ : Type} [AddCommGroup Γ] (w : Fin 5 → Γ) (i k : Fin 5) :
    ∑ j, (Pi.single i 1 - Pi.single k 1 : Fin 5 → ℤ) j • w j = w i - w k := by
  simp [sub_smul, Finset.sum_sub_distrib, Pi.single_apply]

/-- CC_5 under the root normalisation: four diagonal cells with one value and every bijection
repeating a value contradict injectivity. -/
lemma cc5_abs {Γ : Type} [AddCommGroup Γ] (u e : Fin 5 → Γ) (hu : Function.Injective u)
    (he : Function.Injective e)
    (hbad : ∀ σ : Fin 5 → Fin 5, (∀ i j, σ i = σ j → i = j) →
      ∃ i j, u i + e (σ i) = u j + e (σ j) ∧ i ≠ j)
    (h1 : u 0 + e 0 = u 1 + e 1) (h2 : u 0 + e 0 = u 2 + e 2) (h3 : u 0 + e 0 = u 3 + e 3) :
    False := by
  let φ : (Fin 5 → ℤ) × (Fin 5 → ℤ) →+ Γ :=
    { toFun := fun v => ∑ i, v.1 i • u i + ∑ j, v.2 j • e j
      map_zero' := by simp
      map_add' := by
        intro v w
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel }
  have hφ : ∀ v : (Fin 5 → ℤ) × (Fin 5 → ℤ), φ v = ∑ i, v.1 i • u i + ∑ j, v.2 j • e j :=
    fun v => rfl
  have hcell : ∀ a b c d : Fin 5, u a + e b = u c + e d →
      ((Pi.single a 1 - Pi.single c 1 : Fin 5 → ℤ), (Pi.single b 1 - Pi.single d 1 : Fin 5 → ℤ)) ∈
        φ.ker := by
    intro a b c d h
    rw [AddMonoidHom.mem_ker, hφ, sP, sP]
    rw [← sub_eq_zero] at h
    rw [← h]
    abel
  refine cc5K φ.ker ?_ ?_ ?_ (hcell 0 0 1 1 h1) (hcell 0 0 2 2 h2) (hcell 0 0 3 3 h3)
  · rintro i k s ⟨hik, rfl⟩ hs
    rw [AddMonoidHom.mem_ker, hφ, sP] at hs
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hs
    exact hik (hu (sub_eq_zero.mp hs))
  · rintro j l s ⟨hjl, rfl⟩ hs
    rw [AddMonoidHom.mem_ker, hφ, sP] at hs
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at hs
    exact hjl (he (sub_eq_zero.mp hs))
  · intro a b c d f hnd
    let σ : Fin 5 → Fin 5 := ![a, b, c, d, f]
    have hσ : ∀ i j, σ i = σ j → i = j := by
      have h' : (List.ofFn σ).Nodup := hnd
      exact fun i j h => List.nodup_ofFn.mp h' h
    obtain ⟨i, j, hij, hne⟩ := hbad σ hσ
    have m1 := hcell i (σ i) j (σ j) hij
    have m2 := hcell j (σ j) i (σ i) hij.symm
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hne
      | exact Or.inl m1
      | exact Or.inr (Or.inl m1)
      | exact Or.inr (Or.inr (Or.inl m1))
      | exact Or.inr (Or.inr (Or.inr (Or.inl m1)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl m1))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl m1)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl m1))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl m1)))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl m1))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr m1))))))))
      | exact Or.inl m2
      | exact Or.inr (Or.inl m2)
      | exact Or.inr (Or.inr (Or.inl m2))
      | exact Or.inr (Or.inr (Or.inr (Or.inl m2)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl m2))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl m2)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl m2))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl m2)))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl m2))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr m2))))))))

/-- Extending a map of `Fin 5`, injective on a subset, to a bijection. -/
lemma ext5 (s : Finset (Fin 5)) (g : Fin 5 → Fin 5) (hg : Set.InjOn g s) :
    ∃ β : Fin 5 → Fin 5, Function.Injective β ∧ ∀ i ∈ s, β i = g i := by
  obtain ⟨G, hG⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq
    (t := (Finset.univ : Finset (Fin 5))) (by simp)
    (fun x _ => Finset.mem_coe.mpr (Finset.mem_univ (g x))) hg
  exact ⟨fun i => (G i : Fin 5), fun a b h => G.injective (Subtype.ext h),
    fun i hi => hG i (Finset.mem_coe.mpr hi)⟩

lemma perms5 :
    (Finset.univ.filter (fun σ : Fin 5 → Fin 5 => ∀ i j, σ i = σ j → i = j)).card = 120 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- Kill numbers for a value whose cells lie on the diagonal: `3 k(t) ≤ 14 t` for `t ≤ 3`. -/
lemma kS : ∀ S : Finset (Fin 5), S.card ≤ 3 →
    3 * (Finset.univ.filter (fun τ : Fin 5 → Fin 5 => (∀ i j, τ i = τ j → i = j) ∧
      2 ≤ (S.filter (fun i => τ i = i)).card)).card ≤ 14 * S.card := by
  decide +kernel

/-- Kill numbers for a value with at most three cells (relabel the columns). -/
lemma k5 (q : Fin 5 → Option (Fin 5)) (hq : ∀ i j, q i ≠ none → q i = q j → i = j)
    (ht : (Finset.univ.filter (fun i => q i ≠ none)).card ≤ 3) :
    3 * (Finset.univ.filter (fun σ : Fin 5 → Fin 5 => (∀ i j, σ i = σ j → i = j) ∧
      2 ≤ (Finset.univ.filter (fun i => q i = some (σ i))).card)).card ≤
      14 * (Finset.univ.filter (fun i => q i ≠ none)).card := by
  classical
  set S := Finset.univ.filter (fun i => q i ≠ none) with hS
  have hgS : ∀ i ∈ S, q i = some ((q i).getD 0) := by
    intro i hi
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hi).2
    rw [hc]
    rfl
  obtain ⟨β, hβ, hβg⟩ := ext5 S (fun i => (q i).getD 0) (by
    intro i hi j hj hij
    apply hq i j (Finset.mem_filter.mp hi).2
    rw [hgS i hi, hgS j hj]
    exact congrArg some hij)
  have hqβ : ∀ i y, q i = some y ↔ i ∈ S ∧ β i = y := by
    intro i y
    constructor
    · intro h
      have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h]; simp⟩
      refine ⟨hi, ?_⟩
      rw [hβg i hi, h]
      rfl
    · rintro ⟨hi, rfl⟩
      rw [hgS i hi, hβg i hi]
  let B := Equiv.ofBijective β (Finite.injective_iff_bijective.mp hβ)
  have hB : ∀ i, B i = β i := fun i => rfl
  have hcount : ∀ σ : Fin 5 → Fin 5, (Finset.univ.filter (fun i => q i = some (σ i))) =
      S.filter (fun i => B.symm (σ i) = i) := by
    intro σ
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hqβ]
    constructor
    · rintro ⟨hi, h⟩
      refine ⟨hi, ?_⟩
      rw [← h, ← hB, Equiv.symm_apply_apply]
    · rintro ⟨hi, h⟩
      refine ⟨hi, ?_⟩
      have h' := congrArg B h
      rw [Equiv.apply_symm_apply] at h'
      rw [← hB]
      exact h'.symm
  have heq : (Finset.univ.filter (fun σ : Fin 5 → Fin 5 => (∀ i j, σ i = σ j → i = j) ∧
      2 ≤ (Finset.univ.filter (fun i => q i = some (σ i))).card)).card =
      (Finset.univ.filter (fun τ : Fin 5 → Fin 5 => (∀ i j, τ i = τ j → i = j) ∧
      2 ≤ (S.filter (fun i => τ i = i)).card)).card := by
    apply Finset.card_nbij' (fun σ i => B.symm (σ i)) (fun τ i => B (τ i))
    · intro σ hσ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      refine ⟨fun i j h => hσ.1 i j (B.symm.injective h), ?_⟩
      rw [← hcount σ]
      exact hσ.2
    · intro τ hτ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      refine ⟨fun i j h => hτ.1 i j (B.injective h), ?_⟩
      rw [hcount]
      simp only [Equiv.symm_apply_apply]
      exact hτ.2
    · intro σ _
      funext i
      simp
    · intro τ _
      funext i
      simp
  rw [heq]
  exact kS S ht

/-- The counting frame of `cnt`, also recording which cells carry which value. -/
lemma cntP {X : Type} [DecidableEq X] (s : ℕ) (T : Fin s → Fin s → X)
    (hrow : ∀ i j j', T i j = T i j' → j = j') (hcol : ∀ i i' j, T i j = T i' j → i = i')
    (hbad : ∀ σ : Fin s → Fin s, (∀ i j, σ i = σ j → i = j) →
      ∃ i j, T i (σ i) = T j (σ j) ∧ i ≠ j) :
    ∃ p : X → Fin s → Option (Fin s), (∀ x i j, p x i ≠ none → p x i = p x j → i = j) ∧
      (Finset.univ.filter (fun σ : Fin s → Fin s => ∀ i j, σ i = σ j → i = j)).card ≤
        ∑ x ∈ Finset.univ.image (fun c : Fin s × Fin s => T c.1 c.2),
          (Finset.univ.filter (fun σ : Fin s → Fin s => (∀ i j, σ i = σ j → i = j) ∧
            2 ≤ (Finset.univ.filter (fun i => p x i = some (σ i))).card)).card ∧
      ∑ x ∈ Finset.univ.image (fun c : Fin s × Fin s => T c.1 c.2),
          (Finset.univ.filter (fun i => p x i ≠ none)).card = s * s ∧
      ∀ x i j, p x i = some j ↔ T i j = x := by
  classical
  let p : X → Fin s → Option (Fin s) := fun x i =>
    if h : ∃ j, T i j = x then some (Classical.choose h) else none
  have hp : ∀ x i j, p x i = some j ↔ T i j = x := by
    intro x i j
    constructor
    · intro h
      simp only [p] at h
      split_ifs at h with h'
      · rw [← Option.some_inj.mp h]
        exact Classical.choose_spec h'
    · intro h
      have h' : ∃ j, T i j = x := ⟨j, h⟩
      simp only [p, dif_pos h']
      congr 1
      exact hrow i _ _ ((Classical.choose_spec h').trans h.symm)
  have hpn : ∀ x i, p x i ≠ none ↔ ∃ j, T i j = x := by
    intro x i
    rw [Option.ne_none_iff_exists']
    simp only [hp]
  refine ⟨p, ?_, ?_, ?_, hp⟩
  · intro x i j hi hij
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hi
    have hj : p x j = some c := hij ▸ hc
    exact hcol i j c (((hp x i c).mp hc).trans ((hp x j c).mp hj).symm)
  · apply le_trans _ (Finset.card_biUnion_le)
    apply Finset.card_le_card
    intro σ hσ
    have hσ' := (Finset.mem_filter.mp hσ).2
    obtain ⟨i, j, hij, hne⟩ := hbad σ hσ'
    rw [Finset.mem_biUnion]
    refine ⟨T i (σ i), Finset.mem_image.mpr ⟨(i, σ i), Finset.mem_univ _, rfl⟩, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hσ', ?_⟩
    have hsub : ({i, j} : Finset (Fin s)) ⊆
        Finset.univ.filter (fun k => p (T i (σ i)) k = some (σ k)) := by
      intro k hk
      rw [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_filter, hp]
      rcases hk with rfl | rfl
      · exact ⟨Finset.mem_univ _, rfl⟩
      · exact ⟨Finset.mem_univ _, hij.symm⟩
    calc 2 = ({i, j} : Finset (Fin s)).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  · simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hrow' : ∀ i : Fin s, (∑ x ∈ Finset.univ.image (fun c : Fin s × Fin s => T c.1 c.2),
        if p x i ≠ none then 1 else 0) = s := by
      intro i
      rw [← Finset.card_filter]
      have heq : (Finset.univ.image (fun c : Fin s × Fin s => T c.1 c.2)).filter
          (fun x => p x i ≠ none) = Finset.univ.image (T i) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, hpn]
        constructor
        · rintro ⟨-, h⟩
          exact h
        · rintro ⟨j, hj⟩
          exact ⟨⟨(i, j), hj⟩, ⟨j, hj⟩⟩
      rw [heq, Finset.card_image_of_injective _ (fun j j' h => hrow i j j' h)]
      simp
    rw [Finset.sum_congr rfl (fun i _ => hrow' i)]
    simp

/-- CC_5: for injective `u, e : Fin 5 → Γ` in an additive commutative group some bijection `σ`
makes `i ↦ u i + e (σ i)` injective. -/
theorem cc5 {Γ : Type} [AddCommGroup Γ] (u e : Fin 5 → Γ) (hu : Function.Injective u)
    (he : Function.Injective e) :
    ∃ σ : Fin 5 → Fin 5, (∀ i j, σ i = σ j → i = j) ∧
      ∀ i j, u i + e (σ i) = u j + e (σ j) → i = j := by
  classical
  by_contra hcon
  have hbad : ∀ σ : Fin 5 → Fin 5, (∀ i j, σ i = σ j → i = j) →
      ∃ i j, u i + e (σ i) = u j + e (σ j) ∧ i ≠ j := by
    intro σ hσ
    by_contra h
    push Not at h
    exact hcon ⟨σ, hσ, fun i j hij => h i j hij⟩
  obtain ⟨p, hpinj, h1, h2, hp⟩ := cntP 5 (fun i j => u i + e j)
    (fun i j j' h => he (add_left_cancel h)) (fun i i' j h => hu (add_right_cancel h)) hbad
  rw [perms5] at h1
  set S := Finset.univ.image (fun c : Fin 5 × Fin 5 => u c.1 + e c.2)
  have hx : ∃ x ∈ S, 4 ≤ (Finset.univ.filter (fun i => p x i ≠ none)).card := by
    by_contra hno
    push Not at hno
    have h3 : ∑ x ∈ S,
        3 * (Finset.univ.filter (fun σ : Fin 5 → Fin 5 => (∀ i j, σ i = σ j → i = j) ∧
          2 ≤ (Finset.univ.filter (fun i => p x i = some (σ i))).card)).card ≤
        ∑ x ∈ S, 14 * (Finset.univ.filter (fun i => p x i ≠ none)).card :=
      Finset.sum_le_sum (fun x hx => k5 (p x) (hpinj x) (by have := hno x hx; omega))
    rw [← Finset.mul_sum, ← Finset.mul_sum, h2] at h3
    omega
  obtain ⟨x, -, hx4⟩ := hx
  obtain ⟨R, hRS, hRc⟩ := Finset.exists_subset_card_eq hx4
  obtain ⟨v, hv, hvR, -⟩ := OMA.R_arxiv_1811_10503_R2_H2_R1.enum R hRc
  have hvS : ∀ k, p x (v k) ≠ none := fun k => (Finset.mem_filter.mp (hRS (hvR k))).2
  set s4 := Finset.univ.filter (fun i : Fin 5 => i.val < 4) with hs4
  have hs4m : ∀ i : Fin 5, i ∈ s4 ↔ i.val < 4 := fun i => by simp [hs4]
  obtain ⟨α, hα, hαv⟩ := ext5 s4 (fun i => if h : i.val < 4 then v ⟨i.val, h⟩ else 0) (by
    intro i hi j hj hij
    have hi' := (hs4m i).mp hi
    have hj' := (hs4m j).mp hj
    simp only [dif_pos hi', dif_pos hj'] at hij
    have := hv hij
    exact Fin.ext (by simpa using this))
  have hαS : ∀ i : Fin 5, i.val < 4 → p x (α i) ≠ none := by
    intro i hi
    rw [hαv i ((hs4m i).mpr hi), dif_pos hi]
    exact hvS _
  have hgS : ∀ i : Fin 5, i.val < 4 → p x (α i) = some ((p x (α i)).getD 0) := by
    intro i hi
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (hαS i hi)
    rw [hc]
    rfl
  obtain ⟨β, hβ, hβv⟩ := ext5 s4 (fun i => (p x (α i)).getD 0) (by
    intro i hi j hj hij
    have hi' := (hs4m i).mp hi
    have hj' := (hs4m j).mp hj
    apply hα
    apply hpinj x (α i) (α j) (hαS i hi')
    rw [hgS i hi', hgS j hj']
    exact congrArg some hij)
  have hcell : ∀ i : Fin 5, i.val < 4 → u (α i) + e (β i) = x := by
    intro i hi
    apply (hp x (α i) (β i)).mp
    rw [hβv i ((hs4m i).mpr hi)]
    exact hgS i hi
  have hαb : Function.Bijective α := Finite.injective_iff_bijective.mp hα
  let A := Equiv.ofBijective α hαb
  have hA : ∀ i, α (A.symm i) = i := fun i => A.apply_symm_apply i
  apply cc5_abs (fun i => u (α i)) (fun j => e (β j)) (fun i j h => hα (hu h))
    (fun i j h => hβ (he h)) ?_ ((hcell 0 (by decide)).trans (hcell 1 (by decide)).symm)
    ((hcell 0 (by decide)).trans (hcell 2 (by decide)).symm)
    ((hcell 0 (by decide)).trans (hcell 3 (by decide)).symm)
  intro σ' hσ'
  obtain ⟨i, j, hij, hne⟩ := hbad (fun i => β (σ' (A.symm i)))
    (fun i j h => A.symm.injective (hσ' _ _ (hβ h)))
  refine ⟨A.symm i, A.symm j, ?_, fun h => hne (A.symm.injective h)⟩
  simp only [hA]
  exact hij

/-! ## Transfer to a class of size 5 -/

/-- CC_5 for a class: five elements generating one cyclic subgroup and five exponents in `[1, n]`
have a bijection with pairwise distinct powers. Write `u i = g ^ c i` for `g = u 0`; then
`u i ^ e = u k ^ e'` iff `c i * e = c k * e'` in `ZMod (orderOf g)`, with all factors units. -/
lemma arr5 {G : Type} [CommGroup G] [Finite G] {n : ℕ}
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) (u : Fin 5 → G) (e : Fin 5 → ℕ)
    (hu : Function.Injective u) (hu1 : ∀ i, u i ≠ 1)
    (hz : ∀ i, Subgroup.zpowers (u i) = Subgroup.zpowers (u 0))
    (he1 : ∀ j, 1 ≤ e j) (hen : ∀ j, e j ≤ n) (he : Function.Injective e) :
    ∃ σ : Fin 5 → Fin 5, (∀ i j, σ i = σ j → i = j) ∧
      ∀ i j, u i ^ e (σ i) = u j ^ e (σ j) → i = j := by
  have hc : ∀ i, ∃ c : ℕ, u 0 ^ c = u i := by
    intro i
    have : u i ∈ Subgroup.zpowers (u 0) := by
      rw [← hz i]
      exact Subgroup.mem_zpowers _
    exact (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr this)
  choose c hc using hc
  have hcop : ∀ i, (c i).Coprime (orderOf (u 0)) := by
    intro i
    have : u 0 ∈ Subgroup.zpowers (u i) := by
      rw [hz i]
      exact Subgroup.mem_zpowers _
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr this)
    apply Nat.coprime_of_mul_modEq_one k
    apply pow_eq_pow_iff_modEq.mp
    rw [pow_one, pow_mul, hc i, hk]
  have hecop : ∀ j, (e j).Coprime (orderOf (u 0)) := fun j =>
    OMA.R_arxiv_1811_10503_R2.coprime_of_noSmall hG (u 0) (orderOf_pos _).ne' (he1 j) (hen j)
  let U : Fin 5 → Additive (ZMod (orderOf (u 0)))ˣ := fun i =>
    Additive.ofMul (ZMod.unitOfCoprime (c i) (hcop i))
  let W : Fin 5 → Additive (ZMod (orderOf (u 0)))ˣ := fun j =>
    Additive.ofMul (ZMod.unitOfCoprime (e j) (hecop j))
  have hkey : ∀ i j k l, U i + W j = U k + W l → u i ^ e j = u k ^ e l := by
    intro i j k l h
    have h' : ((c i * e j : ℕ) : ZMod (orderOf (u 0))) = ((c k * e l : ℕ) : ZMod (orderOf (u 0))) := by
      have h2 := congrArg (fun x : Additive (ZMod (orderOf (u 0)))ˣ =>
        ((Additive.toMul x : (ZMod (orderOf (u 0)))ˣ) : ZMod (orderOf (u 0)))) h
      simpa [U, W, ZMod.coe_unitOfCoprime] using h2
    rw [ZMod.natCast_eq_natCast_iff] at h'
    rw [← hc i, ← hc k, ← pow_mul, ← pow_mul]
    exact pow_eq_pow_iff_modEq.mpr h'
  have hU : Function.Injective U := by
    intro i k h
    have h2 := hkey i 0 k 0 (by rw [h])
    exact hu (OMA.R_arxiv_1811_10503_R2_H2_R1.pow_inj_base hG (he1 0) (hen 0) h2)
  have hW : Function.Injective W := by
    intro j l h
    have h2 := hkey 0 j 0 l (by rw [h])
    exact he (OMA.R_arxiv_1811_10503_R2_H2_R1.pow_inj_exp hG (hu1 0) (hen j) (hen l) h2)
  obtain ⟨σ, hσ, hT⟩ := cc5 U W hU hW
  refine ⟨σ, hσ, fun i j h => hT i j ?_⟩
  have key2 : ∀ i j k l, u i ^ e j = u k ^ e l → U i + W j = U k + W l := by
    intro i j k l h
    rw [← hc i, ← hc k, ← pow_mul, ← pow_mul, pow_eq_pow_iff_modEq,
      ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul] at h
    apply Additive.toMul.injective
    apply Units.ext
    simpa [U, W, ZMod.coe_unitOfCoprime] using h
  exact key2 _ _ _ _ h

/-- The size lemmas for classes of size at most 5 (size 5 needs no symmetry condition). -/
lemma classGood5 {G : Type} [CommGroup G] [Finite G] {n : ℕ}
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) (C : Finset G) (x0 : G)
    (hx0 : x0 ∈ C) (hC : ∀ c ∈ C, Subgroup.zpowers c = Subgroup.zpowers x0) (hs : C.card ≤ 5)
    (E : Finset ℕ) (hE : ∀ e ∈ E, 1 ≤ e ∧ e ≤ n) (hEc : E.card = C.card)
    (hsym : 2 ≤ C.card → ¬ ∀ e ∈ E, orderOf x0 - e ∈ E) :
    ∃ f : G → ℕ, (∀ c ∈ C, f c ∈ E) ∧ Set.InjOn f C ∧ Set.InjOn (fun c => c ^ f c) C := by
  rcases Nat.lt_or_ge C.card 5 with h4 | h5
  · exact OMA.R_arxiv_1811_10503_R2_H2_R1.classGood hG C x0 hx0 hC (by omega) E hE hEc hsym
  have h5' : C.card = 5 := by omega
  obtain ⟨u, hu, huC, hCu⟩ := OMA.R_arxiv_1811_10503_R2_H2_R1.enum C h5'
  obtain ⟨e, he, heE, -⟩ := OMA.R_arxiv_1811_10503_R2_H2_R1.enum E (hEc.trans h5')
  have hu1 : ∀ i, u i ≠ 1 := fun i =>
    OMA.R_arxiv_1811_10503_R2_H2_R1.ne_one_of_class C x0 hC (by omega) _ (huC i)
  have hz : ∀ i, Subgroup.zpowers (u i) = Subgroup.zpowers (u 0) := fun i => by
    rw [hC _ (huC i), hC _ (huC 0)]
  obtain ⟨σ, hσ, hT⟩ := arr5 hG u e hu hu1 hz (fun j => (hE _ (heE j)).1)
    (fun j => (hE _ (heE j)).2) he
  exact OMA.R_arxiv_1811_10503_R2_H2_R1.good_of_arr C E u hCu e heE he σ hσ hT

/-! ## Theorem B for classes of size at most 5 -/

/-- Theorem B with classes of size at most 5, with an arbitrary pool `P` of exponents containing `1`
(the induction of the parent's `thmB`, with `classGood5` in place of `classGood`). -/
lemma thmB5 {G : Type} [CommGroup G] [Finite G] {n : ℕ} (hn : 2 ≤ n)
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) :
    ∀ A : Finset G, (∀ x ∈ A, ∀ B ⊆ A,
      (∀ b ∈ B, Subgroup.zpowers b = Subgroup.zpowers x) → B.card ≤ 5) →
    ∀ P : Finset ℕ, (∀ p ∈ P, 1 ≤ p ∧ p ≤ n) → P.card = A.card → (A.Nonempty → 1 ∈ P) →
    ∃ f : G → ℕ, (∀ x ∈ A, f x ∈ P) ∧ Set.InjOn f A ∧ Set.InjOn (fun x => x ^ f x) A := by
  classical
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
  intro hcls P hP hPc h1P
  rcases A.eq_empty_or_nonempty with hA | hne
  · subst hA
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · intro x hx
      simp at hx
    · simp
    · simp
  obtain ⟨x0, hx0, hmin⟩ := A.exists_min_image
    (fun x => (A.filter (fun y => Subgroup.zpowers y = Subgroup.zpowers x)).card) hne
  set C := A.filter (fun y => Subgroup.zpowers y = Subgroup.zpowers x0) with hCdef
  have hCA : C ⊆ A := Finset.filter_subset _ _
  have hx0C : x0 ∈ C := Finset.mem_filter.mpr ⟨hx0, rfl⟩
  have hCcls : ∀ c ∈ C, Subgroup.zpowers c = Subgroup.zpowers x0 := fun c hc =>
    (Finset.mem_filter.mp hc).2
  have hs5 : C.card ≤ 5 := hcls x0 hx0 C hCA hCcls
  have h2s : 2 ≤ C.card → n + 2 ≤ orderOf x0 ∧ ¬ 2 ∣ orderOf x0 := by
    intro h2
    have hx01 : x0 ≠ 1 := OMA.R_arxiv_1811_10503_R2_H2_R1.ne_one_of_class C x0 hCcls h2 x0 hx0C
    refine ⟨OMA.R_arxiv_1811_10503_R2_H2_R1.ord_ge hG hx01, ?_⟩
    have hcop := OMA.R_arxiv_1811_10503_R2.coprime_of_noSmall hG x0 (orderOf_pos x0).ne'
      (r := 2) (by omega) hn
    intro hd
    have := Nat.Coprime.eq_one_of_dvd hcop hd
    omega
  have h1P' : 1 ∈ P := h1P hne
  by_cases hAC : A ⊆ C
  · have hCeq : C = A := Finset.Subset.antisymm hCA hAC
    have hsym : 2 ≤ C.card → ¬ ∀ e ∈ P, orderOf x0 - e ∈ P := by
      intro h2 hall
      have h1 := hall 1 h1P'
      have := (hP _ h1).2
      have := (h2s h2).1
      omega
    obtain ⟨f, hf1, hf2, hf3⟩ := classGood5 hG C x0 hx0C hCcls hs5 P hP (by rw [hPc, hCeq]) hsym
    rw [hCeq] at hf1 hf2 hf3
    exact ⟨f, hf1, hf2, hf3⟩
  · obtain ⟨y, hyA, hyC⟩ := Finset.not_subset.mp hAC
    have hCy : (A.filter (fun z => Subgroup.zpowers z = Subgroup.zpowers y)) ⊆ A \ C := by
      intro z hz
      rw [Finset.mem_filter] at hz
      rw [Finset.mem_sdiff]
      refine ⟨hz.1, fun hzC => hyC ?_⟩
      exact Finset.mem_filter.mpr ⟨hyA, by rw [← hz.2, hCcls z hzC]⟩
    have hmy := hmin y hyA
    have hcardy := Finset.card_le_card hCy
    have hA'c : (A \ C).card + C.card = A.card := Finset.card_sdiff_add_card_eq_card hCA
    have hQc : (P.erase 1).card + 1 = P.card := Finset.card_erase_add_one h1P'
    obtain ⟨E, hEQ, hEc, hEsym⟩ :=
      OMA.R_arxiv_1811_10503_R2_H2_R1.chooseE (P.erase 1) C.card (orderOf x0) (by omega)
      (fun h2 => ⟨by omega, (h2s h2).2, fun q hq => by
        have := (hP q (Finset.mem_of_mem_erase hq)).2
        have := (h2s h2).1
        omega⟩)
    have hEP : E ⊆ P := fun e he => Finset.mem_of_mem_erase (hEQ he)
    obtain ⟨f1, hf1E, hf1inj, hf1pow⟩ :=
      classGood5 hG C x0 hx0C hCcls hs5 E (fun e he => hP e (hEP he)) hEc hEsym
    have hA'A : A \ C ⊂ A := Finset.sdiff_ssubset hCA ⟨x0, hx0C⟩
    obtain ⟨f2, hf2P, hf2inj, hf2pow⟩ := ih (A \ C) hA'A
      (fun x hx B hB hBx => hcls x (Finset.sdiff_subset hx) B (hB.trans Finset.sdiff_subset) hBx)
      (P \ E) (fun p hp => hP p (Finset.sdiff_subset hp))
      (by rw [Finset.card_sdiff_of_subset hEP]; omega)
      (fun _ => Finset.mem_sdiff.mpr ⟨h1P', fun h => (Finset.mem_erase.mp (hEQ h)).1 rfl⟩)
    have hmemA' : ∀ z ∈ A, z ∉ C → z ∈ A \ C := fun z hz hzC => Finset.mem_sdiff.mpr ⟨hz, hzC⟩
    refine ⟨fun z => if z ∈ C then f1 z else f2 z, ?_, ?_, ?_⟩
    · intro z hz
      dsimp only
      by_cases hzC : z ∈ C
      · rw [if_pos hzC]
        exact hEP (hf1E z hzC)
      · rw [if_neg hzC]
        exact Finset.sdiff_subset (hf2P z (hmemA' z hz hzC))
    · intro z hz w hw hzw
      dsimp only at hzw
      by_cases hzC : z ∈ C <;> by_cases hwC : w ∈ C
      · rw [if_pos hzC, if_pos hwC] at hzw
        exact hf1inj hzC hwC hzw
      · rw [if_pos hzC, if_neg hwC] at hzw
        exfalso
        have h1 := hf1E z hzC
        have h2 := hf2P w (hmemA' w hw hwC)
        rw [← hzw] at h2
        exact (Finset.mem_sdiff.mp h2).2 h1
      · rw [if_neg hzC, if_pos hwC] at hzw
        exfalso
        have h1 := hf1E w hwC
        have h2 := hf2P z (hmemA' z hz hzC)
        rw [hzw] at h2
        exact (Finset.mem_sdiff.mp h2).2 h1
      · rw [if_neg hzC, if_neg hwC] at hzw
        exact hf2inj (hmemA' z hz hzC) (hmemA' w hw hwC) hzw
    · intro z hz w hw hzw
      dsimp only at hzw
      by_cases hzC : z ∈ C <;> by_cases hwC : w ∈ C
      · rw [if_pos hzC, if_pos hwC] at hzw
        exact hf1pow hzC hwC hzw
      · rw [if_pos hzC, if_neg hwC] at hzw
        exfalso
        have he1 := hP _ (hEP (hf1E z hzC))
        have he2 := hP _ (Finset.sdiff_subset (hf2P w (hmemA' w hw hwC)))
        have hcz := OMA.R_arxiv_1811_10503_R2.collide hG (orderOf_pos z).ne' (orderOf_pos w).ne'
          he1.1 he1.2 he2.1 he2.2 hzw
        exact hwC (Finset.mem_filter.mpr ⟨hw, by rw [← hcz, hCcls z hzC]⟩)
      · rw [if_neg hzC, if_pos hwC] at hzw
        exfalso
        have he1 := hP _ (hEP (hf1E w hwC))
        have he2 := hP _ (Finset.sdiff_subset (hf2P z (hmemA' z hz hzC)))
        have hcz := OMA.R_arxiv_1811_10503_R2.collide hG (orderOf_pos w).ne' (orderOf_pos z).ne'
          he1.1 he1.2 he2.1 he2.2 hzw.symm
        exact hzC (Finset.mem_filter.mpr ⟨hz, by rw [← hcz, hCcls w hwC]⟩)
      · rw [if_neg hzC, if_neg hwC] at hzw
        exact hf2pow (hmemA' z hz hzC) (hmemA' w hw hwC) hzw

theorem main : H1 → H2 → OMA.R_arxiv_1811_10503_R2_H2_R1.H2 := by
  intro h1 h2 n hn G _ _ hG A hA hblock hmulti _
  classical
  by_cases hbig : ∃ a ∈ A, ∃ B ⊆ A, 6 ≤ B.card ∧
      ∀ b ∈ B, Subgroup.zpowers b = Subgroup.zpowers a
  · by_cases htwo : ∃ a ∈ A, ∃ b ∈ A, Subgroup.zpowers a ≠ Subgroup.zpowers b ∧
        (∃ B ⊆ A, 6 ≤ B.card ∧ ∀ c ∈ B, Subgroup.zpowers c = Subgroup.zpowers a) ∧
        (∃ B ⊆ A, 6 ≤ B.card ∧ ∀ c ∈ B, Subgroup.zpowers c = Subgroup.zpowers b)
    · exact h2 n hn G hG A hA hblock hmulti htwo
    · apply h1 n hn G hG A hA hblock hmulti hbig
      intro a ha b hb hBa hBb
      by_contra hne
      exact htwo ⟨a, ha, b, hb, hne, hBa, hBb⟩
  have hcls : ∀ x ∈ A, ∀ B ⊆ A,
      (∀ b ∈ B, Subgroup.zpowers b = Subgroup.zpowers x) → B.card ≤ 5 := by
    intro x hx B hB hBx
    by_contra hc
    exact hbig ⟨x, hx, B, hB, by omega, hBx⟩
  obtain ⟨f, hfP, hfinj, hfpow⟩ := thmB5 (by omega) hG A hcls (Finset.Icc 1 n)
    (fun p hp => Finset.mem_Icc.mp hp) (by simp [hA]) (fun _ => by
      rw [Finset.mem_Icc]
      omega)
  exact OMA.R_arxiv_1811_10503_R2_H2_R1.toFin A n hA f hfP hfinj hfpow

end OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1
