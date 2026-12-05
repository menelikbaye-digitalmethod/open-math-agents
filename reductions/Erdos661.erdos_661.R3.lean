import FormalConjectures.ErdosProblems.«661»
import Mathlib.NumberTheory.SumTwoSquares

/-! Sieve squared distances between lattice sets by residue classes and the
sum-of-two-squares criterion. The construction step must make the surviving
palette small. The planar embedding follows the grid upper-bound argument. -/
namespace OMA.R_Erdos661_erdos_661_R3

open Filter Asymptotics Finset EuclideanGeometry
open scoped Classical EuclideanGeometry

def H1 : Prop :=
  ∀ (A B : Finset (ℕ × ℕ)) (q R : ℕ) (C : Finset ℕ),
    let sq := fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      Nat.dist p.1.1 p.2.1 ^ 2 + Nat.dist p.1.2 p.2.2 ^ 2
    (∀ p ∈ A ×ˢ B, sq p ≤ R ∧ sq p % q ∈ C) →
    ((A ×ˢ B).image sq).card ≤ ((Finset.range (R+1)).filter (fun t =>
      t % q ∈ C ∧ ∀ p ∈ t.primeFactors, p % 4 = 3 → Even (padicValNat p t))).card

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ (A B : Finset (ℕ × ℕ)) (q R : ℕ) (C : Finset ℕ),
      A.card = n ∧ B.card = n ∧ Disjoint A B ∧ 0 < q ∧
      (∀ p ∈ A ×ˢ B,
        let t := Nat.dist p.1.1 p.2.1 ^ 2 + Nat.dist p.1.2 p.2.2 ^ 2
        t ≤ R ∧ t % q ∈ C) ∧
      ((((Finset.range (R+1)).filter (fun t => t % q ∈ C ∧
        ∀ p ∈ t.primeFactors, p % 4 = 3 → Even (padicValNat p t))).card : ℕ) : ℝ) ≤
        ε * ((n : ℝ) / (Real.log n).sqrt)

lemma nat_dist_cast_abs (a b : ℕ) : (Nat.dist a b : ℝ) = |(a : ℝ) - b| := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

theorem main : H1 → H2 → type_of% @Erdos661.erdos_661 := by
  classical
  intro sieve build
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  filter_upwards [build ε hε] with n hn
  obtain ⟨A,B,q,R,C,hA,hB,hd,_hq,hcert,hsmall⟩ := hn
  let sq := fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
    Nat.dist p.1.1 p.2.1 ^ 2 + Nat.dist p.1.2 p.2.2 ^ 2
  let S := (A ×ˢ B).image sq
  let pt (p : ℕ × ℕ) : ℝ² := !₂[(p.1 : ℝ), (p.2 : ℝ)]
  have inj : Function.Injective pt := by
    intro p t h
    apply Prod.ext
    · exact_mod_cast (show (p.1 : ℝ) = t.1 by simpa [pt] using congrArg (fun v : ℝ² => v 0) h)
    · exact_mod_cast (show (p.2 : ℝ) = t.2 by simpa [pt] using congrArg (fun v : ℝ² => v 1) h)
  have metric (i j : ℕ × ℕ) : dist (pt i) (pt j) = Real.sqrt (sq (i,j) : ℝ) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [pt, sq, Real.dist_eq, nat_dist_cast_abs]
  have hmin : Erdos661.minimalCrossDistances ℝ² n ≤ (Erdos661.crossDistanceSet (A.image pt) (B.image pt)).card :=
    Nat.sInf_le ⟨A.image pt, B.image pt, (Finset.card_image_of_injective _ inj).trans hA,
      (Finset.card_image_of_injective _ inj).trans hB, (Finset.disjoint_image inj).2 hd, rfl⟩
  have hdist : (Erdos661.crossDistanceSet (A.image pt) (B.image pt)).card ≤ S.card := by
    refine (Finset.card_le_card (t := S.image (fun t : ℕ => Real.sqrt (t : ℝ))) ?_).trans Finset.card_image_le
    intro d h
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨sq (i,j), Finset.mem_image.mpr ⟨(i,j), Finset.mem_product.mpr ⟨hi,hj⟩, rfl⟩, (metric i j).symm⟩
  have htotal := (hmin.trans hdist).trans (sieve A B q R C hcert)
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))]
  exact (by exact_mod_cast htotal : (Erdos661.minimalCrossDistances ℝ² n : ℝ) ≤ _).trans hsmall

end OMA.R_Erdos661_erdos_661_R3

