import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2
-- Credit: @tanaeem-moosa
--
-- Proves from Mordell-Weil finiteness and finite Sha[2] (H1) that the dyadic Selmer-layer product
-- D(n) * s(n) = #(E(ℚ)/2^n E(ℚ)) * #Sha(E)[2^n] is nonzero and eventually grows by the exact
-- factor 2 ^ (rank E(ℚ) + Nat.log 2 |V|), where V = Sha(E)[2] ∩ ⋂_j 2^j Sha(E) is the elementary
-- abelian 2-group of infinitely 2-divisible 2-torsion elements of Sha(E) (following the dyadic
-- torsion growth proof of @olenzma in R1.H3.R2 and Mordell-Weil quotient growth of @carterleffen
-- in R1). This eliminates D(n), s(n), Quotient, and eventual threshold M from the remaining
-- analytic-to-arithmetic obligations and decomposes them into the three classical order regimes:
--   H1: Mordell-Weil finite generation and finiteness of Sha(E)[2] (both already proved in repo).
--   H2: Analytic order 0 (L(f, 1) ≠ 0 -> rank E(ℚ) = 0 and V = {0}, Kolyvagin 1988).
--   H3: Analytic order 1 (L(f, 1) = 0 and deriv L(f, 1) ≠ 0 -> rank E(ℚ) = 1 and V = {0},
--       Gross-Zagier 1986 + Kolyvagin 1990).
--   H4: Analytic order a ≥ 2 (open BSD / Kezuka-Zagier rank-defect equality rank + log2 |V| = a).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1

/-- Mordell-Weil finite generation and finiteness of the 2-torsion in the Tate-Shafarevich group. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Module.Finite ℤ E.Point ∧ Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

/-- Analytic rank 0 regime (Kolyvagin 1988): nonvanishing at `s = 1` implies Mordell-Weil rank 0
and absence of nontrivial infinitely 2-divisible 2-torsion classes in `Sha(E)`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 →
    Module.finrank ℤ E.Point = 0 ∧
      ∀ x : E.tateShafarevich, (2 : ℕ) • x = 0 →
        (∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x) → x = 0

/-- Analytic rank 1 regime (Gross-Zagier 1986 + Kolyvagin 1990): a simple zero at `s = 1` implies
Mordell-Weil rank 1 and absence of nontrivial infinitely 2-divisible 2-torsion classes in `Sha(E)`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    Module.finrank ℤ E.Point = 1 ∧
      ∀ x : E.tateShafarevich, (2 : ℕ) • x = 0 →
        (∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x) → x = 0

/-- Higher analytic rank regime (`2 ≤ a`): the open BSD / Kezuka-Zagier 2-primary rank-defect
equality `rank E(ℚ) + corank₂ Sha(E)[2^∞] = a`. -/
def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (a : ℕ),
    2 ≤ a →
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    (∀ j : ℕ, j < a → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
    iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) = a

/-- Eventual dyadic growth of the 2-power torsion layers of an abelian group with finite
2-torsion, governed by its subgroup `V` of infinitely 2-divisible 2-torsion elements. -/
theorem torsion_eventual_growth {A : Type*} [AddCommGroup A]
    (hfin : Finite {x : A // (2 : ℕ) • x = 0}) :
    let V := {x : A // (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = x}
    ∃ N : ℕ, ∀ n ≥ N,
      Nat.card {x : A // (2 ^ n : ℕ) • x = 0} ≠ 0 ∧
      Nat.card {x : A // (2 ^ (n + 1) : ℕ) • x = 0} =
        2 ^ (Nat.log 2 (Nat.card V)) * Nat.card {x : A // (2 ^ n : ℕ) • x = 0} := by
  dsimp only
  let V := {x : A | (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = x}
  let K (n : ℕ) := (nsmulAddMonoidHom (α := A) (2 ^ n)).ker
  let f (n : ℕ) := (nsmulAddMonoidHom (α := A) (2 ^ n)).comp (K (n + 1)).subtype
  have hstep (n : ℕ) : K n ≤ K (n + 1) := by
    intro x hx
    change 2 ^ n • x = 0 at hx
    change 2 ^ (n + 1) • x = 0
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
  have hdown (n : ℕ) : (f (n + 1)).range ≤ (f n).range := by
    rintro x ⟨y, rfl⟩
    refine ⟨⟨2 • (y : A), ?_⟩, ?_⟩
    · change (2 ^ (n + 1) : ℕ) • (2 • (y : A)) = 0
      rw [← mul_smul, ← pow_succ]
      exact y.property
    · change (2 ^ n : ℕ) • (2 • (y : A)) = (2 ^ (n + 1) : ℕ) • (y : A)
      rw [← mul_smul, ← pow_succ]
  let size (n : ℕ) := Nat.card (f n).range
  have hanti : Antitone size := antitone_nat_of_succ_le fun n =>
    Nat.card_le_card_of_injective (Set.inclusion (hdown n)) (Set.inclusion_injective _)
  have hrec (n : ℕ) : Nat.card (K (n + 1)) = size n * Nat.card (K n) := by
    have hk : (f n).ker = (K n).addSubgroupOf (K (n + 1)) := rfl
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
    · rintro ⟨_, hdiv⟩
      obtain ⟨y, rfl⟩ := hdiv N
      refine ⟨⟨y, ?_⟩, rfl⟩
      change (2 ^ (N + 1) : ℕ) • y = 0
      rwa [pow_succ', mul_smul]
  have hlog : Nat.log 2 (Nat.card V) = r := by
    have hcard : Nat.card V = 2 ^ r := hV ▸ hr
    rw [hcard, Nat.log_pow (by decide)]
  refine ⟨N, fun n hn => ⟨hpos n, ?_⟩⟩
  change Nat.card (K (n + 1)) = 2 ^ (Nat.log 2 (Nat.card V)) * Nat.card (K n)
  rw [hrec, heq n hn, hr, hlog]

/-- Eventual dyadic growth of the product `D(n) * s(n)` assuming Mordell-Weil finite generation
and finiteness of `Sha(E)[2]`. -/
theorem dyadic_product_growth (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (hmw : Module.Finite ℤ E.Point)
    (hsha : Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}) :
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    ∃ M, ∀ n, M ≤ n →
      D n * s n ≠ 0 ∧
      D (n + 1) * s (n + 1) =
        2 ^ (Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)) * (D n * s n) := by
  dsimp only
  let D : ℕ → ℕ := fun n ↦
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
  let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  obtain ⟨M, hM⟩ := card_quotient_range_nsmul_pow_succ (A := E.Point)
  obtain ⟨N, hN⟩ := torsion_eventual_growth hsha
  refine ⟨max M N, fun n hn => ?_⟩
  obtain ⟨hs0, hs⟩ := hN n ((le_max_right _ _).trans hn)
  have hd : D (n + 1) = 2 ^ Module.finrank ℤ E.Point * D n := hM n ((le_max_left _ _).trans hn)
  have hq : D n ≠ 0 := by
    change (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).range.index ≠ 0
    rw [index_range_nsmul_eq]
    exact Nat.mul_ne_zero (relIndex_torsion_bound _).1 (by positivity)
  change s (n + 1) = 2 ^ Nat.log 2 (Nat.card V) * s n at hs
  change D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ (Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)) * (D n * s n)
  refine ⟨Nat.mul_ne_zero hq hs0, ?_⟩
  rw [hd, hs, pow_add]
  ring

/-- If no nonzero `2`-torsion element of `Sha(E)` is infinitely `2`-divisible, then
`Nat.log 2 (Nat.card V) = 0`. -/
lemma log_card_divisible_eq_zero (E : WeierstrassCurve.Affine ℚ)
    (hV0 : ∀ x : E.tateShafarevich, (2 : ℕ) • x = 0 →
      (∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x) → x = 0) :
    Nat.log 2 (Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}) = 0 := by
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  have hsub : Subsingleton V := ⟨fun x y =>
    Subtype.ext ((hV0 x.1 x.2.1 x.2.2).trans (hV0 y.1 y.2.1 y.2.2).symm)⟩
  have hne : Nonempty V := ⟨⟨0, smul_zero 2, fun j => ⟨0, smul_zero _⟩⟩⟩
  have hcard : Nat.card V = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hsub, hne⟩
  rw [hcard, Nat.log_one_right]

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4.H2 := by
  intro h1 h2 h3 h4 E hE N hN f a hcoeff hlow hne
  obtain ⟨hmw, hsha⟩ := h1 E
  obtain ⟨M, hM⟩ := dyadic_product_growth E hmw hsha
  have hexp : Module.finrank ℤ E.Point +
      Nat.log 2 (Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}) = a := by
    rcases a with _ | _ | a
    · have hL0 : ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 := by
        simpa only [iteratedDeriv_zero] using hne
      obtain ⟨hrk, hV0⟩ := h2 E N f hcoeff hL0
      rw [hrk, log_card_divisible_eq_zero E hV0]
    · have hL0 : ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 := by
        simpa only [iteratedDeriv_zero] using hlow 0 (by omega)
      have hL1 : deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 := by
        simpa only [Nat.zero_add, iteratedDeriv_one] using hne
      obtain ⟨hrk, hV0⟩ := h3 E N f hcoeff hL0 hL1
      rw [hrk, log_card_divisible_eq_zero E hV0]
    · exact h4 E N f (a + 2) (by omega) hcoeff hlow hne
  exact ⟨M, by simpa only [hexp] using hM⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3
