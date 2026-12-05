import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3
-- Credit: @ancientastronauttheorist

/-!
# Analytic rank versus descent growth over number fields: isolating the divisible two-torsion

Reduction `WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3.R2`.

The parent step asks, for every elliptic curve `E` over a number field `K`, for a meromorphic
continuation of the Hasse-Weil L-function whose order at `s = 1` is the eventual growth exponent
of `#(E(K)/2^n E(K)) * #Sha(E/K)[2^n]`. Here the growth exponent is computed unconditionally from
the groups themselves, so that only one comparison with the L-function remains.

* `H1` (theorem: Mordell-Weil). `E(K)` is finitely generated for every number field `K`.
  Already formalized in this repository in the generality of number fields (the proof of
  `WeierstrassCurve.Affine.Rat.weakBSD.R1.H1`).
* `H2` (theorem: weak descent). `Sha(E/K)[2]` is finite, as it is a quotient of the finite
  `2`-Selmer group. Also formalized in this repository for every number field (the proof of
  `WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H1`).
* `H3` (OPEN). There is a meromorphic continuation `L` with
  `ord_{s=1} L = rank E(K) + dim_{F_2} V`, where `V` is the group of classes of `Sha(E/K)[2]`
  divisible by every power of `2`. Since `rank E(K) + dim V` is the `Z_2`-corank of the
  `2^∞`-Selmer group, this is the statement `analytic rank = 2^∞-Selmer corank`. It follows from
  the Birch and Swinnerton-Dyer rank conjecture together with finiteness of `Sha(E/K)[2^∞]`
  (which gives `V = 0`). Over a general number field neither the continuation nor the equality
  is known: nothing here is claimed as a theorem.

`main`: with `E(K)` finitely generated, `#(E(K)/2^n E(K))` grows eventually by the factor
`2 ^ rank` (lemma of the parent file). With `Sha[2]` finite, `eventual_growth` shows that
`#Sha[2^n]` is finite, nonzero, and grows eventually by exactly `#V = 2 ^ dim V`, whether or not
`Sha[2^∞]` is finite. Multiplying gives the growth factor `2 ^ (rank + dim V)` required by the
parent.

Credit: the purely group-theoretic lemma `eventual_growth` and the shape of this split are taken
from the reduction `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2` over the rationals
(Ilya Polishchuk); this file carries it to arbitrary number fields.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R2

open OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1

theorem eventual_growth {A : Type*} [AddCommGroup A]
    (hfin : Finite {x : A // (2 : ℕ) • x = 0}) :
    let V := {x : A // (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = x}
    ∃ N : ℕ, ∀ n ≥ N,
      Nat.card {x : A // (2 ^ n : ℕ) • x = 0} ≠ 0 ∧
      Nat.card {x : A // (2 ^ (n+1) : ℕ) • x = 0} =
        2 ^ (Nat.log 2 (Nat.card V)) * Nat.card {x : A // (2 ^ n : ℕ) • x = 0} := by
  dsimp only
  let V := {x : A | (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = x}
  let K (n : ℕ) := (nsmulAddMonoidHom (α := A) (2 ^ n)).ker
  let f (n : ℕ) := (nsmulAddMonoidHom (α := A) (2 ^ n)).comp (K (n+1)).subtype
  have hstep (n : ℕ) : K n ≤ K (n+1) := by
    intro x hx
    change 2 ^ n • x = 0 at hx
    change 2 ^ (n+1) • x = 0
    rw [pow_succ', mul_smul, hx, smul_zero]
  have htwo (n : ℕ) (x : (f n).range) : (2 : ℕ) • x.val = 0 := by
    obtain ⟨y, hy⟩ := x.property
    rw [← hy]
    change 2 • (2 ^ n • (y : A)) = 0
    rw [← mul_smul, ← pow_succ']
    exact y.property
  have hfinite (n : ℕ) : Finite (f n).range :=
    Finite.of_injective (fun x : (f n).range => (⟨x.val, htwo n x⟩ : {a : A // (2 : ℕ) • a = 0}))
      (fun _ _ h => Subtype.ext (congrArg (fun y : {a : A // (2 : ℕ) • a = 0} => (y : A)) h))
  have hdown (n : ℕ) : (f (n+1)).range ≤ (f n).range := by
    rintro x ⟨y, rfl⟩
    refine ⟨⟨2 • (y : A), ?_⟩, ?_⟩
    · change (2 ^ (n+1) : ℕ) • (2 • (y : A)) = 0
      rw [← mul_smul, ← pow_succ]
      exact y.property
    · change (2 ^ n : ℕ) • (2 • (y : A)) = (2 ^ (n+1) : ℕ) • (y : A)
      rw [← mul_smul, ← pow_succ]
  let size (n : ℕ) := Nat.card (f n).range
  have hanti : Antitone size := antitone_nat_of_succ_le fun n =>
    Nat.card_le_card_of_injective (Set.inclusion (hdown n)) (Set.inclusion_injective _)
  have hrec (n : ℕ) : Nat.card (K (n+1)) = size n * Nat.card (K n) := by
    have hk : (f n).ker = (K n).addSubgroupOf (K (n+1)) := rfl
    have he := AddSubgroup.addSubgroupOfEquivOfLe (hstep n)
    have hcard : Nat.card (f n).ker = Nat.card (K n) := hk ▸ Nat.card_congr he.toEquiv
    have hh := (f n).ker.card_mul_index
    rw [AddSubgroup.index_ker, hcard, mul_comm] at hh
    exact hh.symm
  have hpos (n : ℕ) : Nat.card (K n) ≠ 0 := by
    induction n with
    | zero =>
      have : Subsingleton (K 0) := ⟨fun x y => by
        have hx := x.property
        have hy := y.property
        change (2 ^ 0 : ℕ) • (x : A) = 0 at hx
        change (2 ^ 0 : ℕ) • (y : A) = 0 at hy
        apply Subtype.ext
        simpa using (hx.trans hy.symm)⟩
      simp
    | succ n ih =>
      rw [hrec]
      exact Nat.mul_ne_zero (Nat.card_pos (α := (f n).range)).ne' ih
  obtain ⟨N, hN⟩ := Nat.sInf_mem (Set.range_nonempty size)
  have hgroup : IsPGroup 2 (Multiplicative (f N).range) := by
    intro x
    refine ⟨1, ?_⟩
    change (2 ^ 1 : ℕ) • x.toAdd = 0
    apply Subtype.ext
    simpa using htwo N x.toAdd
  obtain ⟨r, hr⟩ := hgroup.exists_card_eq
  change size N = 2 ^ r at hr
  have heq (n : ℕ) (hn : N ≤ n) : size n = size N :=
    le_antisymm (hanti hn) (hN ▸ Nat.sInf_le (Set.mem_range_self n))
  have hantiR : Antitone (fun n => (f n).range) := antitone_nat_of_succ_le hdown
  have hstable (n : ℕ) (hn : N ≤ n) : ((f n).range : Set A) = (f N).range := by
    apply (Set.toFinite ((f N).range : Set A)).eq_of_subset_of_card_le (hantiR hn)
    exact (heq n hn).ge
  have hV : ((f N).range : Set A) = V := by
    ext x
    constructor
    · intro hx
      refine ⟨htwo N ⟨x, hx⟩, fun j => ?_⟩
      have hlarge : x ∈ (f (max N j)).range := by
        change x ∈ ((f (max N j)).range : Set A)
        rw [hstable _ (le_max_left N j)]
        exact hx
      obtain ⟨y, hy⟩ := hantiR (le_max_right N j) hlarge
      exact ⟨y.val, hy⟩
    · rintro ⟨ht, hdiv⟩
      obtain ⟨y, rfl⟩ := hdiv N
      refine ⟨⟨y, ?_⟩, rfl⟩
      change (2 ^ (N+1) : ℕ) • y = 0
      rwa [pow_succ', mul_smul]
  have hlog : Nat.log 2 (Nat.card V) = r := by
    have hcard : Nat.card V = 2 ^ r := hV ▸ hr
    rw [hcard, Nat.log_pow (by decide)]
  refine ⟨N, fun n hn => ⟨hpos n, ?_⟩⟩
  change Nat.card (K (n+1)) = 2 ^ (Nat.log 2 (Nat.card V)) * Nat.card (K n)
  rw [hrec, heq n hn, hr, hlog]

/-- Mordell-Weil over number fields: finite generation of `E(K)`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.Finite ℤ E.Point

/-- Finiteness of the two-torsion of the Tate-Shafarevich group over number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Finite {x : E.tateShafarevich // 2 • x = 0}

/-- Open: the analytic rank equals the Mordell-Weil rank plus the `F_2`-dimension of the
two-torsion classes of the Tate-Shafarevich group that are divisible by every power of two. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 =
        ((Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) : ℕ) : WithTop ℤ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1.H3 := by
  intro mw fin analytic K _ _ _ E hE
  have : Module.Finite ℤ E.Point := mw K E
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  let D (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
  let s (n : ℕ) := Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
  obtain ⟨L, hL, horder⟩ := analytic K E
  obtain ⟨M, hM⟩ := card_quotient_range_nsmul_pow_succ (A := E.Point)
  obtain ⟨N, hN⟩ := eventual_growth (fin K E)
  refine ⟨L, Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V), hL, horder, max M N, ?_⟩
  intro n hn
  obtain ⟨hs0, hs⟩ := hN n ((le_max_right _ _).trans hn)
  have hd : D (n+1) = 2 ^ Module.finrank ℤ E.Point * D n := hM n ((le_max_left _ _).trans hn)
  have hq : D n ≠ 0 := by
    change (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).range.index ≠ 0
    rw [index_range_nsmul_eq]
    exact Nat.mul_ne_zero (relIndex_torsion_bound _).1 (by positivity)
  change D n * s n ≠ 0 ∧ D (n+1) * s (n+1) = 2 ^ _ * (D n * s n)
  change s (n+1) = 2 ^ (Nat.log 2 (Nat.card V)) * s n at hs
  refine ⟨Nat.mul_ne_zero hq hs0, ?_⟩
  rw [hd, hs, pow_add]
  ring

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R2
