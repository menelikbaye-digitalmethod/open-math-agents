import OMAReductions.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R2
import Mathlib
/- Rectangle count of @bennybuoy, PR #81438. The incidence transposition
reuses our #80749.H1. Cauchy–Schwarz is Finset.sum_mul_sq_le_sq_mul_sq. -/
open EuclideanGeometry Finset
open scoped Classical
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R2.H1 := by
  classical
  intro T U sub dis F lines R rel
  let A := U 0
  let B := U 1
  let edges := (A ×ˢ B).filter fun p => R p.1 p.2
  choose x hx hxL using fun L : ↥F => (lines L L.property).2 0
  choose y hy hyL using fun L : ↥F => (lines L L.property).2 1
  let f (L : ↥F) := (x L,y L)
  have recover (L : ↥F) : line[ℝ,x L,y L] = L.val := by
    obtain ⟨⟨a,_,b,_,_,he⟩,_⟩ := (lines L L.property).1
    rw [← he]
    apply affineSpan_pair_eq_of_mem_of_mem_of_ne
    · rw [he]; exact hxL L
    · rw [he]; exact hyL L
    · exact fun h => Finset.disjoint_left.mp dis (hx L) (h ▸ hy L)
  have inj : Function.Injective f := by
    intro L K h
    apply Subtype.ext
    rw [← recover L,← recover K,show x L=x K from congrArg Prod.fst h,
      show y L=y K from congrArg Prod.snd h]
  have fc : F.card ≤ edges.card := by
    rw [← Fintype.card_coe (s := F),← Fintype.card_coe (s := edges)]
    apply Fintype.card_le_of_injective (fun L : ↥F => (⟨f L,mem_filter.mpr
      ⟨mem_product.mpr ⟨hx L,hy L⟩,(rel _ (hx L) _ (hy L)).mpr ⟨L,L.property,hxL L,hyL L⟩⟩⟩ : ↥edges)) (fun _ _ h => inj (congrArg Subtype.val h))
  let D (s : ℝ²) := (A.filter fun x => R x s).card
  let C (p : ℝ² × ℝ²) := (B.filter fun y => R p.1 y ∧ R p.2 y).card
  have ed : edges.card = ∑ s ∈ B, D s := by
    simp only [edges,D,Finset.card_filter,Finset.sum_product]
    exact Finset.sum_comm
  have inc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A ×ˢ A) (t := B)
    (fun p y => R p.1 y ∧ R p.2 y)
  simp only [Finset.bipartiteAbove,Finset.bipartiteBelow] at inc
  have rect (y : ℝ²) : ((A ×ˢ A).filter (fun p => R p.1 y ∧ R p.2 y)) =
      (A.filter (fun x => R x y)) ×ˢ (A.filter (fun x => R x y)) := by ext; simp; tauto
  simp_rw [rect,card_product] at inc
  have cs (S : Finset _) (g : ℝ² → ℕ) := Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) S (fun _ => 1) g
  have h1 := cs B D
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) (A ×ˢ A) (fun _ => 1) C
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_product] at h1 h2
  have eqm : ∑ s ∈ B, D s^2 = ∑ p ∈ A ×ˢ A, C p := by simpa only [sq] using inc.symm
  rw [← ed,eqm] at h1
  have ab : A.card ≤ T.card := card_le_card (sub 0)
  have bb : B.card ≤ T.card := card_le_card (sub 1)
  change F.card^4 ≤ T.card^4 * ∑ p ∈ A ×ˢ A, C p^2
  calc
    _ ≤ (edges.card^2)^2 := by simpa [← pow_mul] using Nat.pow_le_pow_left fc 4
    _ ≤ (B.card * ∑ p ∈ A ×ˢ A, C p)^2 := Nat.pow_le_pow_left h1 2
    _ = B.card^2 * (∑ p ∈ A ×ˢ A, C p)^2 := mul_pow .. 
    _ ≤ B.card^2 * ((A.card*A.card) * ∑ p ∈ A ×ˢ A, C p^2) := Nat.mul_le_mul_left _ h2
    _ ≤ T.card^2 * ((T.card*T.card) * ∑ p ∈ A ×ˢ A, C p^2) := by gcongr
    _ = _ := by ring
