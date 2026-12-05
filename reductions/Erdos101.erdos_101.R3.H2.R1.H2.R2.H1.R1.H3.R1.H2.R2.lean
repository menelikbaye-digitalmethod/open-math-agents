import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1

/-!
Sample complete four-point lines when testing whether a polynomial can cover
quadratically many of them. In degree d, start with t=d-2 distinct lines
whose marked blocks are disjoint. Their four evaluation conditions per line
are independent: multiply the other t-1 line equations by three univariate
Lagrange factors. The remaining dimension is D-4t, where D is the dimension
of polynomials of degree at most d. Each additional line contributes one
kernel containing all four of its evaluation conditions.

H3 asks for a positive fraction of samples of D-4t further lines to keep
a nonzero polynomial. H2 turns that local density into one polynomial
covering many whole lines. In total the test uses D-3t lines.
Related sampling of triples on four-point lines appears in bennybuoy's
Erdos101.erdos_101.R2.H1.R1.H1.R4.H1.R2.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2

open EuclideanGeometry MvPolynomial Finset
open scoped Classical BigOperators

/-- Independent evaluation conditions on the initial four-point blocks. -/
def H1 : Prop :=
  ∀ t d : ℕ, t+2 ≤ d →
    ∀ (point : Fin t → Fin 4 → Fin 2 → ℝ) (lineEq : Fin t → MvPolynomial (Fin 2) ℝ),
    (∀ i, (lineEq i).totalDegree ≤ 1) →
    (∀ i k, eval (point i k) (lineEq i)=0) →
    (∀ i j, i ≠ j → ∀ k, eval (point i k) (lineEq j) ≠ 0) →
    (∀ i, Function.Injective (fun k => point i k 0)) →
    ∀ W : Submodule ℝ (restrictTotalDegree (Fin 2) ℝ d),
      (∀ F, F ∈ W ↔ ∀ i k, eval (point i k) F.val=0) →
      Module.finrank ℝ W + 4*t = Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d)

/-- A bound for ordered samples of whole linear conditions. -/
def H2 : Prop :=
  ∀ (ι E : Type) [Fintype ι] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E],
    ∀ (K : ι → Submodule ℝ E) (count : ℕ → Submodule ℝ E → ℕ),
    (∀ W, count 0 W = if W=⊥ then 0 else 1) →
    (∀ r W, count (r+1) W = ∑ i, count r (W ⊓ K i)) →
    ∀ b : ℝ, 0 ≤ b →
    (∀ v : E, v ≠ 0 → ((univ.filter (fun i => v ∈ K i)).card : ℝ) ≤ b) →
    ∀ (r : ℕ) (W : Submodule ℝ E), Module.finrank ℝ W ≤ r →
      (Fintype.card ι : ℝ)*count r W ≤ (r : ℝ)*b*(Fintype.card ι : ℝ)^r

/-- Positive density of singular whole-line samples after the initial interpolation. -/
def H3 : Prop :=
  ∀ K : ℕ, ∀ η : ℝ, 0 < η → ∃ d : ℕ, 4 ≤ d ∧ ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ V B : Finset ℝ²,
    let S : Set ℝ² := ↑(V ∪ B)
    N ≤ V.card → Disjoint V B → NonCollinearFor 5 S →
      (5 ≤ (V ∪ B : Finset ℝ²).card → (linesWithPointsFor 4 S).ncard ≤
        (linesWithPointsFor 2 S).ncard) →
    B.card ^ 2 ≤ K * V.card →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    let lineAB := fun a b : ℝ² => line[ℝ, a, b]
    (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      lineAB a b ≠ lineAB c d ∧ p ∈ lineAB a b ∧ p ∈ lineAB c d) →
    ∀ U : Fin 4 → Finset ℝ², (∀ i, U i ⊆ V) → Pairwise (fun i j => Disjoint (U i) (U j)) →
    ∀ A' : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A', L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      ∀ i, ((U i).filter (fun p => p ∈ L)).card = 1) →
    (∀ L ∈ A', ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
        (∀ p ∈ U 0, η * (V.card : ℝ) ≤ (A'.filter (fun L => p ∈ L)).card) →
        η * (V.card : ℝ) ^ 2 ≤ (A'.card : ℝ) →
    let t := d-2
    let P := restrictTotalDegree (Fin 2) ℝ d
    let r := Module.finrank ℝ P - 4*t
    ∃ (L : Fin t → AffineSubspace ℝ ℝ²) (pt : Fin t → Fin 4 → ℝ²)
      (eqn : Fin t → MvPolynomial (Fin 2) ℝ),
      Function.Injective L ∧ (∀ i, L i ∈ A') ∧
      (∀ i k, pt i k ∈ V ∧ pt i k ∈ L i) ∧
      (∀ i, (eqn i).totalDegree ≤ 1) ∧
      (∀ i k, eval (fun j => pt i k j) (eqn i)=0) ∧
      (∀ i j, i ≠ j → ∀ k, eval (fun a => pt i k a) (eqn j) ≠ 0) ∧
      (∀ i, Function.Injective (fun k => pt i k 0)) ∧
      ∃ (W : Submodule ℝ P) (C : ↥A' → Submodule ℝ P) (count : ℕ → Submodule ℝ P → ℕ),
        (∀ F, F ∈ W ↔ ∀ i k, eval (fun j => pt i k j) F.val=0) ∧
        (∀ l F, F ∈ C l ↔ ∀ p ∈ V, p ∈ l.val → eval (fun j => p j) F.val=0) ∧
        (∀ U, count 0 U = if U=⊥ then 0 else 1) ∧
        (∀ s U, count (s+1) U = ∑ l, count s (U ⊓ C l)) ∧
        β*(A'.card : ℝ)^r ≤ (count r W : ℝ)

section
set_option maxHeartbeats 450000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1.H2 := by
  classical
  intro initial bound geometry K η posη
  obtain ⟨d,hd,β,posβ,N,geo⟩ := geometry K η posη
  let P := restrictTotalDegree (Fin 2) ℝ d
  let D := Module.finrank ℝ P
  let c : ℝ := β*η/((D : ℝ)+1)
  have posc : 0<c := by dsimp [c]; positivity
  refine ⟨d,c,posc,max N 1,?_⟩
  intro V B large dis noncol ordinary budget secants witnesses V0 V1 V2 V3 subsets parts
    A' rainbow separated pencil dense
  have npos : 0 < V.card := (by decide : 0 < 1).trans_le ((le_max_right N 1).trans large)
  have apos : 0 < (A'.card : ℝ) := lt_of_lt_of_le (mul_pos posη (by positivity)) dense
  let U : Fin 4 → Finset ℝ² := ![V0,V1,V2,V3]
  have usub (i : Fin 4) : U i ⊆ V := by
    obtain ⟨a,b,c,d⟩ := subsets
    fin_cases i <;> assumption
  have uparts : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    obtain ⟨a,b,c,d,e,f⟩ := parts
    intro i j different
    fin_cases i <;> fin_cases j <;> first | assumption | exact False.elim (different rfl) | apply Disjoint.symm; assumption
  have ucolors (L) (hl : L ∈ A') : L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      ∀ i, ((U i).filter (fun p => p ∈ L)).card = 1 := by
    obtain ⟨rich,a,b,c₀,e⟩ := rainbow L hl
    refine ⟨rich, fun i => ?_⟩
    fin_cases i <;> assumption
  obtain ⟨L,pt,eqn,_inj,_lines,_points,small,onLine,offLine,sep,W,C,count,kerW,kerC,
    base,step,mass⟩ := geo V B ((le_max_left N 1).trans large) dis noncol ordinary budget
      secants witnesses U usub uparts A' ucolors separated pencil dense
  let t := d-2
  let r := D-4*t
  have rank := initial t d (by dsimp [t]; omega) (fun i k j => pt i k j) eqn
    small onLine offLine sep W kerW
  have wdim : Module.finrank ℝ W ≤ r := by
    change Module.finrank ℝ W + 4*t = D at rank
    dsimp [r]
    omega
  let b := c*(V.card : ℝ)^2
  have posb : 0<b := by dsimp [b]; positivity
  by_contra failure
  have cap (F : P) (nz : F ≠ 0) : ((univ.filter (fun l : ↥A' => F ∈ C l)).card : ℝ) ≤ b := by
    let captured := A'.filter (fun l => ∀ p ∈ V, p ∈ l → eval (fun j => p j) F.val=0)
    have inj := Finset.card_le_card_of_injOn (s:=univ.filter (fun l : ↥A' => F ∈ C l))
      (t:=captured) (fun l : ↥A' => l.val)
      (fun l mem => Finset.mem_filter.mpr ⟨l.property,(kerC l F).mp (Finset.mem_filter.mp mem).2⟩)
      (fun _ _ _ _ equal => Subtype.ext equal)
    have missed : ¬ b ≤ (captured.card : ℝ) := by
      intro many
      exact failure ⟨F.val,(fun zero => nz (Subtype.ext zero)),
        (mem_restrictTotalDegree _ _ _).mp F.property,many⟩
    exact (Nat.cast_le.mpr inj).trans (le_of_lt (not_le.mp missed))
  have upper := bound (↥A') P C count base step b posb.le cap r W wdim
  rw [Fintype.card_coe] at upper
  change β*(A'.card : ℝ)^r ≤ (count r W : ℝ) at mass
  have chain : (β*(A'.card : ℝ))*(A'.card : ℝ)^r ≤ ((r : ℝ)*b)*(A'.card : ℝ)^r := calc
    _ = (A'.card : ℝ)*(β*(A'.card : ℝ)^r) := by ring
    _ ≤ (A'.card : ℝ)*(count r W : ℝ) := mul_le_mul_of_nonneg_left mass apos.le
    _ ≤ _ := upper
  have narrow : β*(A'.card : ℝ) ≤ (r : ℝ)*b := by
    by_contra! bad
    exact (not_lt_of_ge chain) (mul_lt_mul_of_pos_right bad (pow_pos apos r))
  have allowed : ((D : ℝ)+1)*b ≤ β*(A'.card : ℝ) := calc
    _ = β*(η*(V.card : ℝ)^2) := by
      dsimp only [b,c]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left dense posβ.le
  have rd : r ≤ D := Nat.sub_le _ _
  have strict : (r : ℝ) < (D : ℝ)+1 := by exact_mod_cast Nat.lt_succ_of_le rd
  exact (not_lt_of_ge (allowed.trans narrow)) (mul_lt_mul_of_pos_right strict posb)

end

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2
