import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! Even-order cycle decompositions. -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H2_R1

open SimpleGraph AlspachConjecture Multiset
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let K := completeGraph (Fin n)
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    let F := fun w (b : Multiset ℕ) => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ G w ≤ K \ J.spanningCoe ∧ R ((K \ J.spanningCoe) \ G w) b
    ∀ w t q h : ℕ, w=4 → 2≤h → w+3*t+4*q+h=n/2-1 → ¬(n=26 ∧ w=7 ∧ t=1 ∧ h=2) → (¬(w=4 ∧ t=1 ∧ q=0 ∧ h=3) ∧ ¬(w=7 ∧ t=1 ∧ q=0 ∧ h=3) ∧ ¬(w=6 ∧ t=0 ∧ q=0)) → F w (r (t*n) 3+r (q*n) 4+r (0*n) 5+r h n)

def H2 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let K := completeGraph (Fin n)
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    let F := fun w (b : Multiset ℕ) => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ G w ≤ K \ J.spanningCoe ∧ R ((K \ J.spanningCoe) \ G w) b
    ∀ w t q h : ℕ, w=5 → 2≤h → w+3*t+4*q+h=n/2-1 → ¬(n=26 ∧ w=7 ∧ t=1 ∧ h=2) → (¬(w=4 ∧ t=1 ∧ q=0 ∧ h=3) ∧ ¬(w=7 ∧ t=1 ∧ q=0 ∧ h=3) ∧ ¬(w=6 ∧ t=0 ∧ q=0)) → F w (r (t*n) 3+r (q*n) 4+r (0*n) 5+r h n)

def H3 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let K := completeGraph (Fin n)
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    let F := fun w (b : Multiset ℕ) => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ G w ≤ K \ J.spanningCoe ∧ R ((K \ J.spanningCoe) \ G w) b
    ∀ w t q h : ℕ, w=6 → 2≤h → w+3*t+4*q+h=n/2-1 → ¬(n=26 ∧ w=7 ∧ t=1 ∧ h=2) → (¬(w=4 ∧ t=1 ∧ q=0 ∧ h=3) ∧ ¬(w=7 ∧ t=1 ∧ q=0 ∧ h=3) ∧ ¬(w=6 ∧ t=0 ∧ q=0)) → F w (r (t*n) 3+r (q*n) 4+r (0*n) 5+r h n)

def H4 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let K := completeGraph (Fin n)
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    let F := fun w (b : Multiset ℕ) => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ G w ≤ K \ J.spanningCoe ∧ R ((K \ J.spanningCoe) \ G w) b
    ∀ w t q h : ℕ, w=7 → 2≤h → w+3*t+4*q+h=n/2-1 → ¬(n=26 ∧ w=7 ∧ t=1 ∧ h=2) → (¬(w=4 ∧ t=1 ∧ q=0 ∧ h=3) ∧ ¬(w=7 ∧ t=1 ∧ q=0 ∧ h=3) ∧ ¬(w=6 ∧ t=0 ∧ q=0)) → F w (r (t*n) 3+r (q*n) 4+r (0*n) 5+r h n)

theorem main : H1 → H2 → H3 → H4 → OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1.H2 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1.H2]
  intro a b c d n ev hn inst w t q h lo hi
  interval_cases w
  · exact a n ev hn 4 t q h rfl
  · exact b n ev hn 5 t q h rfl
  · exact c n ev hn 6 t q h rfl
  · exact d n ev hn 7 t q h rfl

end OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H2_R1
