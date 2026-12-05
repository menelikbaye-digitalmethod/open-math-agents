import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1
import Mathlib

/-!
The algebraic slope can be read from the group itself. In an abelian group
with finite two-torsion, the elements killed by two which admit division by
every power of two form a finite elementary abelian group. Its cardinality is
the eventual ratio of successive torsion counts, whether or not the full
two-primary torsion is finite.

The first two inputs are the already formalized Mordell-Weil and weak descent
statements from weakBSD.R1.H1 and weakBSD.R1.H2.R1.H1 respectively. The
remaining input is the analytic comparison with this explicit algebraic rank.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1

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

/-- Mordell-Weil finite generation. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

/-- Finiteness of the two-torsion in the Tate-Shafarevich group. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

/-- The analytic rank agrees with the rank of rational points plus the
dimension of the infinitely divisible two-torsion classes. -/
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
    meromorphicOrderAt L 1 = ((Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) : ℕ) : WithTop ℤ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H3 := by
  intro mw fin analytic E hE
  have : Module.Finite ℤ E.Point := mw E
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  let D (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
  let s (n : ℕ) := Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
  obtain ⟨L, hL, horder⟩ := analytic E
  obtain ⟨M, hM⟩ := card_quotient_range_nsmul_pow_succ (A := E.Point)
  obtain ⟨N, hN⟩ := eventual_growth (fin E)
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

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2
