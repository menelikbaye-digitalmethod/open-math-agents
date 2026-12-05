import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R1

/-! Triangle removal pins a common pencil vertex. Reciprocal abscissas then linearize
the cross-ratio constraint on the two pencil members supporting each bridge. -/
namespace OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R1_H2_R1

open EuclideanGeometry
open scoped Classical

-- In the tripartite shadow on coordinates 0,1,2 the original triangles
-- are edge disjoint. Triangle removal gives cubically many triangles, so
-- some vertex in part 0 sees quadratically many opposite edges outside
-- its original triangles.
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ d N : ℕ, 0 < d ∧ ∀ n ≥ N,
    ∀ (V E : Type) (W : Finset V) (F : Finset E) (q : E → Fin 4 → V),
    W.card ≤ n → n^2 < k^2 * F.card →
    (∀ e ∈ F, ∀ i, q e i ∈ W) →
    (∀ e ∈ F, ∀ f ∈ F, ∀ i j, i ≠ j → q e i = q f i → q e j = q f j → e = f) →
    ∃ v ∈ W, ∃ B : Finset E, B ⊆ F ∧ n^2 < d^2 * B.card ∧
      ∀ e ∈ B, ∃ a ∈ F, ∃ b ∈ F, a ≠ b ∧ q a 0 = v ∧ q b 0 = v ∧
        q a 1 = q e 1 ∧ q b 2 = q e 2

-- Each pencil member has three satellite points. In reciprocal abscissas
-- relative to its vertex, the third satellite is a fixed affine
-- combination of the first two. Count bridges between distinct members.
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ n ≥ N, ∀ W : Finset ℝ²,
    W.card ≤ n → NonCollinearFor 5 (W : Set ℝ²) →
    ∀ (r : ℝ) (v : ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)), v ∈ W →
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
      ∃ q : Fin 4 → ℝ², (∀ i, q i ∈ W ∧ q i ∈ L) ∧
        Function.Injective (fun i => q i 0) ∧
        (q 3 0-q 2 0)*(q 1 0-q 0 0) = r*((q 3 0-q 0 0)*(q 1 0-q 2 0)) ∧
        ∃ A C : AffineSubspace ℝ ℝ², A ≠ C ∧
        ∀ t : Bool, let D := if t then A else C
                    let i : Fin 4 := if t then 1 else 2
                    ∃ p : Fin 4 → ℝ², p 0 = v ∧ p i = q i ∧
                      (∀ j, p j ∈ W ∧ p j ∈ D) ∧ D ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
                      Function.Injective (fun j => p j 0) ∧
                      (p 2 0-v 0)⁻¹ - (p 3 0-v 0)⁻¹ =
                        r*((p 2 0-v 0)⁻¹ - (p 1 0-v 0)⁻¹)) →
    d^2 * B.card ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R1.H2 := by
  classical
  intro count geom k hk
  obtain ⟨d,N,hd,hN⟩ := count k hk
  obtain ⟨M,hM⟩ := geom d hd
  refine ⟨max N M, ?_⟩
  intro n hn W hw hnc r F c hF
  by_contra! dense
  choose pts hpts hinj heq using fun L (h : L ∈ F) => (hF L h).2
  let q (L : AffineSubspace ℝ ℝ²) : Fin 4 → ℝ² :=
    if h : L ∈ F then pts L h else fun _ => 0
  have val (L) (h : L ∈ F) : q L = pts L h := dif_pos h
  have mem (L) (h : L ∈ F) (i) : q L i ∈ W ∧ q L i ∈ L := by
    rw [val L h]
    exact ⟨(hpts L h i).1,(hpts L h i).2.1⟩
  have inj (L) (h : L ∈ F) : Function.Injective (fun i => q L i 0) := by
    simpa only [val L h] using hinj L h
  obtain ⟨v,hv,B,hsub,large,bridges⟩ := hN n (by omega) _ _ W F q hw dense
    (fun L h i => (mem L h i).1) (by
      intro L h K hK i j hij hi hj
      have ne : q L i ≠ q L j := fun eq => hij (inj L h (congrArg (fun p : ℝ² => p 0) eq))
      have left := OMA.R_Erdos101_erdos_101_R7.line_through (hF L h).1
        (mem L h i).2 (mem L h j).2 ne
      have right := OMA.R_Erdos101_erdos_101_R7.line_through (hF K hK).1
        (hi ▸ (mem K hK i).2 : q L i ∈ K) (hj ▸ (mem K hK j).2 : q L j ∈ K) ne
      exact left.symm.trans right)
  apply (Nat.not_lt_of_ge (hM n (by omega) W hw hnc r v B hv ?_)) large
  intro L hL
  have h := hsub hL
  obtain ⟨A,hA,C,hC,hne,ha,hc,hi,hj⟩ := bridges L hL
  refine ⟨(hF L h).1,q L,mem L h,inj L h,?_,A,C,hne,?_⟩
  · simpa only [val L h] using heq L h
  have sat (D) (hD : D ∈ F) (base : q D 0 = v) :
      (q D 2 0-v 0)⁻¹ - (q D 3 0-v 0)⁻¹ =
        r*((q D 2 0-v 0)⁻¹ - (q D 1 0-v 0)⁻¹) := by
    rw [← base, val D hD]
    have nonzero (i : Fin 4) (h0 : i ≠ 0) : pts D hD i 0 - pts D hD 0 0 ≠ 0 :=
      sub_ne_zero.mpr (fun eq => h0 (hinj D hD eq))
    field_simp [nonzero 1 (by decide), nonzero 2 (by decide), nonzero 3 (by decide)]
    linarith only [heq D hD]
  intro t
  cases t
  · exact ⟨q C,hc,hj,mem C hC,(hF C hC).1,inj C hC,sat C hC hc⟩
  · exact ⟨q A,ha,hi,mem A hA,(hF A hA).1,inj A hA,sat A hA ha⟩

end OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R1_H2_R1
