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

private theorem pullback {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph (Fin 25)) (f : Fin 25 → α) (A : α → α → Prop)
    [DecidableRel A] (hom : ∀ u v, G.Adj u v → A (f u) (f v))
    (c : α → Bool) :
    (∑ u, ∑ v, if G.Adj u v ∧ c (f u)=c (f v) then 1 else 0 : ℕ) ≤
    ∑ i, ∑ j, (univ.filter (fun u => f u=i)).card * (univ.filter (fun u => f u=j)).card *
      (if A i j ∧ c i=c j then 1 else 0) := by
  let charge (i j : α) : ℕ := if A i j ∧ c i=c j then 1 else 0
  calc
    _ ≤ ∑ u, ∑ v, charge (f u) (f v) := by
      apply sum_le_sum; intro u _; apply sum_le_sum; intro v _
      by_cases h : G.Adj u v ∧ c (f u)=c (f v)
      · simp [charge,h,hom u v h.1]
      · simp [h]
    _ = _ := by
      rw [weighted_sum univ f (fun i => ∑ v, charge i (f v))]
      simp_rw [weighted_sum univ f (charge _), mul_sum, mul_assoc]; rfl

theorem wagner_cut (G : SimpleGraph (Fin 25))
    (hard : ∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
        g u+1=g v ∨ g v+1=g u)
    (f : Fin 25 → Fin 8) (hom : ∀ u v, G.Adj u v → Adj8 (f u) (f v)) :
    ∃ c : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ c u=c v then 1 else 0) ≤ (44:ℕ) := by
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
  exact ⟨_, (pullback G f Adj8 hom (rotateCut s)).trans
    ((expand w s).le.trans (hs.trans (by decide)))⟩

def Adj11 (i j : Fin 11) : Prop := j=i+4 ∨ j=i+5 ∨ j=i+6 ∨ j=i+7
instance (i j : Fin 11) : Decidable (Adj11 i j) := by unfold Adj11; infer_instance
def fold11 (i j : Fin 11) : Fin 8 := ![0,0,1,2,2,3,4,5,5,6,7] (j-i)
private theorem fold11_ok : ∀ i j k : Fin 11, j ≠ i → k ≠ i → Adj11 j k →
    Adj8 (fold11 i j) (fold11 i k) := by decide +kernel

private def bit (p i : Fin 11) : ℕ := if p=i then 1 else 0
private def shape (p i : Fin 11) : ℕ := 2 + bit p (i-4) + bit p i + bit p (i+4)
-- Use natural-number subtraction after adding one whole period.
private def paint11 (p i : Fin 11) : Bool := decide ((i.val+22-p.val-3)%11 < 5)

private theorem cut11 : ∀ p : Fin 11, (∑ i,∑ j, shape p i * shape p j *
    (if Adj11 i j ∧ paint11 p i = paint11 p j then 1 else 0)) = 36 := by decide +kernel

private theorem profile (w : Fin 11 → ℕ) (total : (∑ i, w i) = 25)
    (lower : ∀ i : Fin 11, 9 ≤ ∑ j, if Adj11 i j then w j else 0) :
    ∃ p : Fin 11, ∀ i, w i = shape p i := by
  let d (i : Fin 11) := ∑ j, if Adj11 i j then w j else 0
  let e (i : Fin 11) := d i - 9
  have de (i) : d i = 9 + e i := by have hh : 9 ≤ d i := lower i; dsimp [e]; omega
  have regular : ∀ j : Fin 11, (∑ i : Fin 11, if Adj11 i j then 1 else (0:ℕ)) = 4 := by
    decide +kernel
  have sumD : (∑ i, d i) = 100 := calc
    _ = ∑ j, (∑ i : Fin 11, if Adj11 i j then 1 else (0:ℕ)) * w j := by
      dsimp [d]; rw [sum_comm]; simp only [sum_mul,ite_mul,one_mul,zero_mul]
    _ = _ := by simp_rw [regular]; rw [← mul_sum,total]; decide
  have sumE : (∑ i, e i) = 1 := by
    simp only [de,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sumD
    omega
  obtain ⟨p,hp⟩ : ∃ p, e p ≠ 0 := by
    by_contra! h; simp [h] at sumE
  have parts := sum_erase_add _ e (mem_univ p)
  rw [sumE] at parts
  have zero : (∑ i ∈ univ.erase p, e i) = 0 := by omega
  have hb (i) : e i = bit p i := by
    by_cases h : p=i
    · subst i; simp [bit]; omega
    · simpa [bit,h] using (sum_eq_zero_iff.mp zero i (mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩))
  have cover : ∀ i j : Fin 11,
      (if Adj11 (i-4) j then 1 else (0:ℕ)) + (if Adj11 i j then 1 else 0) +
      (if Adj11 (i+4) j then 1 else 0) = 1 + (if i=j then 1 else 0) := by decide +kernel
  refine ⟨p,fun i => ?_⟩
  have deg3 : d (i-4) + d i + d (i+4) = 25 + w i := by
    dsimp only [d]
    rw [←sum_add_distrib,←sum_add_distrib]
    have terms (j) := congrArg (fun z : ℕ => z * w j) (cover i j)
    simp only [add_mul,ite_mul,one_mul,zero_mul] at terms
    simp_rw [terms]
    simp [total, sum_add_distrib]
  simp only [de,hb] at deg3
  unfold shape; omega

end AstraErdos23

open AstraErdos23 Finset SimpleGraph in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1.H3 := by
  intro G hard mindeg f hom
  change ∀ u v, G.Adj u v → Adj11 (f u) (f v) at hom
  classical
  by_cases hit : Function.Surjective f
  · let W : Finset (Fin 25) := univ
    let w (i : Fin 11) := (W.filter (fun u => f u = i)).card
    have hw : (∑ i, w i) = 25 := by
      simpa [W,w] using (weighted_sum W f (fun _ => 1)).symm
    have degw (i : Fin 11) : 9 ≤ ∑ j, if Adj11 i j then w j else 0 := by
      obtain ⟨u, rfl⟩ := hit i
      calc
        9 ≤ G.degree u := mindeg u
        _ ≤ (W.filter (fun v => Adj11 (f u) (f v))).card := by
          rw [← G.card_neighborFinset_eq_degree]; apply card_le_card
          intro v hv; exact mem_filter.mpr ⟨mem_univ _,hom _ _ ((G.mem_neighborFinset _ _).mp hv)⟩
        _ = ∑ j, if Adj11 (f u) j then w j else 0 := by
          rw [card_filter,weighted_sum W f (fun j => if Adj11 (f u) j then 1 else 0)]
          simp [w,mul_ite]
    obtain ⟨p, hp⟩ := profile w hw degw
    refine ⟨_, (pullback G f Adj11 hom (paint11 p)).trans ?_⟩
    change (∑ i, ∑ j, w i * w j * _) ≤ 44
    simp_rw [hp]
    exact (cut11 p).le.trans (by decide)
  · obtain ⟨i,hi⟩ : ∃ i, ∀ u, f u ≠ i := by simpa [Function.Surjective] using hit
    exact wagner_cut G hard (fun u => fold11 i (f u))
      (fun u v h => fold11_ok i _ _ (hi _) (hi _) (hom u v h))
