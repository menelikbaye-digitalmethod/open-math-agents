import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R1

namespace AstraErdos23

open Finset SimpleGraph
open scoped Classical

def Adj8 (i j : Fin 8) : Prop := j = i + 3 ∨ j = i + 4 ∨ j = i + 5
instance (i j : Fin 8) : Decidable (Adj8 i j) := by unfold Adj8; infer_instance

def rotateCut (s : Bool) (i : Fin 8) : Bool := decide ((i.val + (if s then 6 else 0)) % 8 < 4)

def foldClass (i j : Fin 8) : Fin 5 := ![0,0,2,2,4,1,1,3] (j-i)

private theorem omit_ok : ∀ i j k : Fin 8, j ≠ i → k ≠ i → Adj8 j k →
    foldClass i j + 1 = foldClass i k ∨ foldClass i k + 1 = foldClass i j := by decide +kernel

theorem weighted_sum {α β : Type*} [Fintype β] [DecidableEq β]
    (W : Finset α) (f : α → β) (g : β → ℕ) :
    (∑ x ∈ W, g (f x)) = ∑ i, (W.filter (fun x => f x = i)).card * g i := by
  rw [← sum_fiberwise' W f g]
  simp

def cutPairs (s : Bool) : Finset (Fin 8 × Fin 8) :=
  if s then {(1,6),(6,1),(2,5),(5,2)} else {(0,3),(3,0),(4,7),(7,4)}

private theorem membership : ∀ s : Bool, ∀ i j : Fin 8,
    (i,j) ∈ cutPairs s ↔ Adj8 i j ∧ rotateCut s i = rotateCut s j := by decide +kernel

def poly (a : Fin 8 → ℕ) (s : Bool) := ∑ ij ∈ cutPairs s, a ij.1 * a ij.2

private theorem expand (w : Fin 8 → ℕ) (s : Bool) :
    (∑ i, ∑ j, w i * w j * (if Adj8 i j ∧ rotateCut s i = rotateCut s j then 1 else 0)) =
      poly w s := by
  rw [← Fintype.sum_prod_type']
  unfold poly
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  · congr 1
    ext p
    rcases p with ⟨i,j⟩
    simp [membership]

-- The two cuts leave disjoint four-vertex sets of potentially monochromatic
-- template endpoints. At least one set has total weight at most 12.
private theorem cheap (a b c d : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) (hd : 2 ≤ d) (hs : a+b+c+d ≤ 12) :
    a*b+b*a+c*d+d*c ≤ 40 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hd
  have h : (a+c)*(b+d) ≤ 4 := by
    have h : b+d ≤ 4-(a+c) := by omega
    refine (Nat.mul_le_mul_left _ h).trans ?_
    have ha : a+c ≤ 4 := by omega
    interval_cases a+c <;> decide
  nlinarith only [h, hs, Nat.zero_le (a*d+c*b)]

private theorem small_poly (w : Fin 8 → ℕ) (hw : ∑ i, w i = 25) (hm : ∀ i, 2 ≤ w i) :
    ∃ s, poly w s ≤ 40 := by
  simp [Fin.sum_univ_succ] at hw
  by_cases h : w 0 + w 3 + w 4 + w 7 ≤ 12
  · refine ⟨false, ?_⟩
    simpa (disch := decide) [poly, cutPairs, add_assoc] using cheap _ _ _ _ (hm 0) (hm 3) (hm 4) (hm 7) h
  · refine ⟨true, ?_⟩
    simpa (disch := decide) [poly, cutPairs, add_assoc] using cheap _ _ _ _ (hm 1) (hm 6) (hm 2) (hm 5) (by omega)

/- For a Wagner-graph image, the hard branch of R3 admits a cut with
at most 20 undirected monochromatic edges. -/
end AstraErdos23

open AstraErdos23 Finset SimpleGraph in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1.H4 := by
  intro G hard f hom
  classical
  let W : Finset (Fin 25) := univ
  let w (i : Fin 8) := (W.filter (fun u => f u = i)).card
  have hw : (∑ i, w i) = 25 := by
    simpa [W,w] using (weighted_sum W f (fun _ => 1)).symm
  have hmin (i : Fin 8) : 2 ≤ w i := by
    by_contra! h
    obtain ⟨x,hx⟩ := Finset.card_le_one_iff_subset_singleton.mp
      (show (W.filter (fun u => f u = i)).card ≤ 1 by change w i ≤ 1; omega)
    have away (u : Fin 25) (hu : u ≠ x) : f u ≠ i := by
      intro he
      exact hu (Finset.mem_singleton.mp (hx (by simp [W,he])))
    exact hard x ⟨fun u => foldClass i (f u), fun u v hu hv h =>
      omit_ok i _ _ (away u hu) (away v hv) (hom u v h)⟩
  obtain ⟨s,hs⟩ := small_poly w hw hmin
  let charge (i j : Fin 8) : ℕ := if Adj8 i j ∧ rotateCut s i = rotateCut s j then 1 else 0
  refine ⟨fun u => rotateCut s (f u), le_trans ?_ ((expand w s).le.trans (hs.trans (by decide)))⟩
  calc
    _ ≤ ∑ u ∈ W, ∑ v ∈ W, charge (f u) (f v) := by
      apply sum_le_sum; intro u _; apply sum_le_sum; intro v _
      by_cases h : G.Adj u v ∧ rotateCut s (f u) = rotateCut s (f v)
      · have adj : Adj8 (f u) (f v) := hom u v h.1
        simp [charge,h,adj]
      · simp [h]
    _ = ∑ i, ∑ j, w i * w j * charge i j := by
      rw [weighted_sum W f (fun i => ∑ v ∈ W, charge i (f v))]
      simp_rw [weighted_sum W f (charge _), mul_sum, mul_assoc]; rfl

