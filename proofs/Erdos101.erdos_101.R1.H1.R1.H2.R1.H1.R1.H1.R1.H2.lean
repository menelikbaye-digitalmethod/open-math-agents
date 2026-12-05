import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Derived from the merged proof of Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R1.H1.

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R1
-- Ancestor proof credit: @cristian-frunze
-- This H1 is the parent statement OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1.H1 specialised to F := Q
-- with the extra hypotheses Irreducible Q and 2 <= Q.totalDegree unused. Everything below up to
-- parent_H1 is copied verbatim from the merged proof proofs/Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.lean
-- (its OMA.solution renamed to Erdos101ParentStep.parent_H1).

/-! The matching extraction below is from the proof of Erdos101.erdos_101.R1.H1.R1.H2 by Chad Mazzola. -/
namespace Erdos101OrderedGrid

open scoped Classical

abbrev Pos := ℕ × ℕ

def q82 (n : ℕ) : Finset Pos := Finset.range n ×ˢ Finset.range n
def q117 (k : ℕ) (p : Pos) : Pos := (p.1/k,p.2/k)
def q32 (G : Finset Pos) (k : ℕ) (c : Pos) := G.filter (fun p => q117 k p = c)
def q4 (G : Finset Pos) (k : ℕ) := G.image (q117 k)
def q97 (G : Finset Pos) (k r : ℕ) := (q4 G k).filter (fun c => r ≤ (q32 G k c).card)

lemma q49 (G : Finset Pos) {k : ℕ} (hk : 0 < k) (c : Pos) :
    (q32 G k c).card ≤ k^2 := by
  let rem : Pos → Pos := fun p => (p.1%k,p.2%k)
  have hinj : Set.InjOn rem (q32 G k c : Finset Pos) := by
    intro p hp q hq he
    have h := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change p.1/k = q.1/k at hx
    change p.2/k = q.2/k at hy
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change p.1%k = q.1%k at h₁
    change p.2%k = q.2%k at h₂
    apply Prod.ext
    · rw [← Nat.mod_add_div p.1 k,h₁,hx,Nat.mod_add_div]
    · rw [← Nat.mod_add_div p.2 k,h₂,hy,Nat.mod_add_div]
  have hsub : (q32 G k c).image rem ⊆ q82 k := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hk),
      Finset.mem_range.mpr (Nat.mod_lt _ hk)⟩
  rw [← Finset.card_image_of_injOn hinj]
  simpa [q82,pow_two] using Finset.card_le_card hsub

lemma q66 {G : Finset Pos} {n : ℕ} (h : G ⊆ q82 n) (k : ℕ) :
    q4 G k ⊆ q82 (n/k+1) := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp (h hx)
  exact Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp ha).le)),
     Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp hb).le))⟩

lemma q108 {G : Finset Pos} {k r : ℕ} (hk : 0 < k) :
    G.card ≤ (q4 G k).card*r + (q97 G k r).card*k^2 := by
  have hfib (c : Pos) :
      (q32 G k c).card ≤ r + (if r ≤ (q32 G k c).card then k^2 else 0) := by
    split_ifs
    · exact (q49 G hk c).trans (by omega)
    · omega
  calc
    G.card = ∑ c ∈ q4 G k, (q32 G k c).card := Finset.card_eq_sum_card_image .. 
    _ ≤ ∑ c ∈ q4 G k, (r + (if r ≤ (q32 G k c).card then k^2 else 0)) :=
      Finset.sum_le_sum (fun c _ => hfib c)
    _ = (q4 G k).card*r + (q97 G k r).card*k^2 := by
      simp [Finset.sum_add_distrib,← Finset.sum_filter,q97]

lemma q79 {G : Finset Pos} {n t k r b : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (large : 4*t*r*b ≤ k) (occ : (q4 G k).card ≤ b*(n/k+1)) (hrich : n ≤ t*G.card) :
    n ≤ 2*t*k^2*(q97 G k r).card := by
  have hd : 1 ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hn)
  have hm : 2*(t*((q4 G k).card*r)) ≤ n := calc
    _ ≤ 2*(t*((b*(n/k+1))*r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ occ))
    _ = (2*t*r*b)*(n/k+1) := by ring
    _ ≤ (2*t*r*b)*(n/k+n/k) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hd _)
    _ = (4*t*r*b)*(n/k) := by ring
    _ ≤ k*(n/k) := Nat.mul_le_mul_right _ large
    _ = (n/k)*k := Nat.mul_comm ..
    _ ≤ n := Nat.div_mul_le_self n k
  have bound := Nat.mul_le_mul_left t (q108 (G := G) (r := r) hk)
  nlinarith only [hrich,bound,hm]

lemma q87 {ι : Type*} (A : Finset ι) (graphs : ι → Finset Pos) {n k r M : ℕ}
    (hk : 0 < k) (hg : ∀ i ∈ A, graphs i ⊆ q82 n)
    (hm : ∀ T : Finset Pos, T.card = r → (A.filter (fun i => T ⊆ graphs i)).card ≤ M) (c : Pos) :
    (A.filter (fun i => c ∈ q97 (graphs i) k r)).card ≤ k^(2*r)*M := by
  classical
  let P := q32 (q82 n) k c
  let samples := P.powersetCard r
  have hsub : A.filter (fun i => c ∈ q97 (graphs i) k r) ⊆
      samples.biUnion (fun T => A.filter (fun i => T ⊆ graphs i)) := by
    intro i hi
    obtain ⟨hiA,hgood⟩ := Finset.mem_filter.mp hi
    obtain ⟨T,hT,hsize⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hgood).2
    have hTP : T ⊆ P := hT.trans (Finset.filter_subset_filter _ (hg i hiA))
    exact Finset.mem_biUnion.mpr ⟨T,Finset.mem_powersetCard.mpr ⟨hTP,hsize⟩,
      Finset.mem_filter.mpr ⟨hiA,hT.trans (Finset.filter_subset ..)⟩⟩
  have hnum : samples.card ≤ k^(2*r) := calc
    samples.card = P.card.choose r := Finset.card_powersetCard ..
    _ ≤ P.card^r := Nat.choose_le_pow ..
    _ ≤ (k^2)^r := Nat.pow_le_pow_left (q49 _ hk _) r
    _ = _ := (pow_mul ..).symm
  calc
    _ ≤ _ := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ samples, M := Finset.sum_le_sum (fun T hT => hm T (Finset.mem_powersetCard.mp hT).2)
    _ = samples.card*M := by simp
    _ ≤ _ := Nat.mul_le_mul_right M hnum

/-- A rich family of bounded q117 occupancy has linear size when prescribed
r-point sets lie on at most M family members. -/
theorem q67 (A : Finset ι) (graphs : ι → Finset Pos) {n t k r b M : ℕ}
    (hk : 0 < k) (hn : k ≤ n) (large : 4*t*r*b ≤ k) (hg : ∀ i ∈ A, graphs i ⊆ q82 n)
    (hc : ∀ i ∈ A, (q4 (graphs i) k).card ≤ b*(n/k+1)) (hr : ∀ i ∈ A, n ≤ t*(graphs i).card)
    (hm : ∀ T : Finset Pos, T.card = r → (A.filter (fun i => T ⊆ graphs i)).card ≤ M) :
    A.card ≤ 8*t*k^(2+2*r)*M*n := by
  classical
  let cells := q82 (n/k+1)
  have hn' : 0 < n := by omega
  have cellsub {i : ι} (hi : i ∈ A) : q97 (graphs i) k r ⊆ cells :=
    (Finset.filter_subset ..).trans (q66 (hg i hi) k)
  have decomp {i : ι} (hi : i ∈ A) :
      cells.filter (fun c => c ∈ q97 (graphs i) k r) = q97 (graphs i) k r := by
    ext c
    exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h => cellsub hi h))
  have hsum : ∑ i ∈ A, (q97 (graphs i) k r).card ≤ cells.card*(k^(2*r)*M) := calc
    _ = ∑ i ∈ A, (cells.filter (fun c => c ∈ q97 (graphs i) k r)).card :=
      Finset.sum_congr rfl (fun i hi => by rw [decomp hi])
    _ = ∑ c ∈ cells, (A.filter (fun i => c ∈ q97 (graphs i) k r)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow ..
    _ ≤ ∑ _c ∈ cells, k^(2*r)*M := Finset.sum_le_sum (fun c _ => q87 A graphs hk hg hm c)
    _ = _ := by simp
  have bound : cells.card ≤ 4*n^2 := by
    have hd := Nat.div_le_self n k
    calc
      cells.card = (n/k+1)^2 := by simp [cells,q82,pow_two]
      _ ≤ (2*n)^2 := Nat.pow_le_pow_left (by omega) 2
      _ = _ := by ring
  have htotal : A.card*n ≤ (8*t*k^(2+2*r)*M*n)*n := calc
    _ = ∑ _i ∈ A, n := by simp
    _ ≤ ∑ i ∈ A, (2*t*k^2)*(q97 (graphs i) k r).card :=
      Finset.sum_le_sum (fun i hi => q79 hk hn large (hc i hi) (hr i hi))
    _ = (2*t*k^2)*∑ i ∈ A, (q97 (graphs i) k r).card := (Finset.mul_sum ..).symm
    _ ≤ (2*t*k^2)*(cells.card*(k^(2*r)*M)) := Nat.mul_le_mul_left _ hsum
    _ ≤ (2*t*k^2)*((4*n^2)*(k^(2*r)*M)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ bound)
    _ = _ := by rw [pow_add]; ring
  exact Nat.le_of_mul_le_mul_right htotal hn'

end Erdos101OrderedGrid

noncomputable section
namespace Erdos101Parabola
open EuclideanGeometry Erdos101OrderedGrid
open scoped Classical
def q98 (X : Finset ℝ) (x : ℝ) := (X.filter (· < x)).card
def q50 (X : Finset ℝ) (p : ℝ × ℝ) : Pos := (q98 X p.1,q98 X p.2)
lemma q99 (X : Finset ℝ) : Monotone (q98 X) := by
  intro x y h
  apply Finset.card_le_card
  intro z hz
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.trans_le h⟩

lemma q24 (X : Finset ℝ) {x y : ℝ} (hx : x ∈ X) (h : x < y) : q98 X x < q98 X y := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro z hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.trans h⟩
  · intro he
    have hm : x ∈ X.filter (· < y) := Finset.mem_filter.mpr ⟨hx,h⟩
    rw [← he] at hm
    exact (lt_irrefl x) (Finset.mem_filter.mp hm).2

lemma q30 (X : Finset ℝ) {x : ℝ} (hx : x ∈ X) : q98 X x < X.card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset ..,?_⟩
  intro he
  have hm : x ∈ X.filter (· < x) := by rw [he]; exact hx
  exact (lt_irrefl x) (Finset.mem_filter.mp hm).2

lemma q118 (X : Finset ℝ) : Set.InjOn (q50 X) (↑(X ×ˢ X) : Set (ℝ × ℝ)) := by
  have inj {x y : ℝ} (hx : x ∈ X) (hy : y ∈ X) (he : q98 X x = q98 X y) : x = y := by
    rcases lt_trichotomy x y with h|h|h
    · exact False.elim ((q24 X hx h).ne he)
    · exact h
    · exact False.elim ((q24 X hy h).ne he.symm)
  intro p hp q hq h
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  obtain ⟨hz,hw⟩ := Finset.mem_product.mp hq
  exact Prod.ext (inj hx hz (congrArg Prod.fst h)) (inj hy hw (congrArg Prod.snd h))
def q68 (T : Finset ℝ²) (Y : ℝ² → Finset ℝ) (n t : ℕ) :=
  (T ×ˢ T).filter (fun e => e.1 ≠ e.2 ∧ n ≤ t*(Y e.1 ∩ Y e.2).card)

/-- Dense rows in a bipartite incidence relation force many q116 of rows
with a large common neighborhood. The diagonal contributes only linearly
many q116. -/
lemma q88 (T : Finset ℝ²) (X : Finset ℝ) (Y : ℝ² → Finset ℝ) {n s K : ℕ}
    (hn : 0 < n) (hX : X.card ≤ n) (hT : T.card ≤ n) (hY : ∀ p ∈ T, Y p ⊆ X)
    (many : n ≤ s*T.card) (rows : ∀ p ∈ T, n ≤ s*(Y p).card)
    (few : (q68 T Y n (2*s^4)).card ≤ K*n) : n ≤ (2*s^4)*(1+K) := by
  let t := 2*s^4
  let D := T ×ˢ T
  let A := q68 T Y n t
  let V := fun y => T.filter (fun p => y ∈ Y p)
  let O := fun e : ℝ² × ℝ² => (Y e.1 ∩ Y e.2).card
  let I := ∑ y ∈ X, (V y).card
  let Z := ∑ e ∈ D, O e
  have roweq {p : ℝ²} (hp : p ∈ T) : X.filter (fun y => y ∈ Y p) = Y p := by
    ext y
    exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h => hY p hp h))
  have inc : ∑ p ∈ T, (Y p).card = I := calc
    _ = ∑ p ∈ T, (X.filter (fun y => y ∈ Y p)).card := Finset.sum_congr rfl (fun p hp => by rw [roweq hp])
    _ = I := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p y => y ∈ Y p)
  have rn : T.card*n ≤ s*I := calc
    _ = ∑ _p ∈ T, n := by simp
    _ ≤ ∑ p ∈ T, s*(Y p).card := Finset.sum_le_sum rows
    _ = _ := by rw [← Finset.mul_sum,inc]
  have dense : n^2 ≤ s^2*I := calc
    _ ≤ (s*T.card)*n := by simpa [pow_two] using Nat.mul_le_mul_right n many
    _ = s*(T.card*n) := Nat.mul_assoc ..
    _ ≤ s*(s*I) := Nat.mul_le_mul_left s rn
    _ = _ := by ring
  have squares : ∑ y ∈ X, (V y).card^2 = Z := by
    have byY (y : ℝ) : (V y).card^2 = (D.filter (fun e => y ∈ Y e.1 ∧ y ∈ Y e.2)).card := by
      have eq : (V y ×ˢ V y) = D.filter (fun e => y ∈ Y e.1 ∧ y ∈ Y e.2) := by
        ext e
        simp only [D,V,Finset.mem_product,Finset.mem_filter]
        tauto
      rw [← eq,Finset.card_product,pow_two]
    have byE (e : ℝ² × ℝ²) (he : e ∈ D) :
        X.filter (fun y => y ∈ Y e.1 ∧ y ∈ Y e.2) = Y e.1 ∩ Y e.2 := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_inter]
      exact and_iff_right_of_imp (fun h => hY e.1 (Finset.mem_product.mp he).1 h.1)
    calc
      _ = ∑ y ∈ X, (D.filter (fun e => y ∈ Y e.1 ∧ y ∈ Y e.2)).card :=
        Finset.sum_congr rfl (fun y _ => byY y)
      _ = ∑ e ∈ D, (X.filter (fun y => y ∈ Y e.1 ∧ y ∈ Y e.2)).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun y (e : ℝ² × ℝ²) => y ∈ Y e.1 ∧ y ∈ Y e.2)
      _ = _ := Finset.sum_congr rfl (fun e he => congrArg Finset.card (byE e he))
  have cs : I^2 ≤ X.card*Z := by
    have := Finset.sum_mul_sq_le_sq_mul_sq X (fun _ => (1 : ℕ)) (fun y => (V y).card)
    simpa [squares,I] using this
  have moment : n^3*n ≤ (s^4*Z)*n := calc
    _ = (n^2)^2 := by ring
    _ ≤ (s^2*I)^2 := Nat.pow_le_pow_left dense 2
    _ = s^4*I^2 := by ring
    _ ≤ s^4*(X.card*Z) := Nat.mul_le_mul_left _ cs
    _ ≤ s^4*(n*Z) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hX)
    _ = _ := by ring
  have lower : 2*n^3 ≤ t*Z := by
    change 2*n^3 ≤ (2*s^4)*Z
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right moment hn)
  have heach (e : ℝ² × ℝ²) (he : e ∈ D) :
      t*O e ≤ n + (if e.1 = e.2 then t*n else 0) + (if e ∈ A then t*n else 0) := by
    have bound : t*O e ≤ t*n := Nat.mul_le_mul_left _ ((Finset.card_le_card
      ((Finset.inter_subset_left).trans (hY e.1 (Finset.mem_product.mp he).1))).trans hX)
    by_cases h₁ : e.1 = e.2
    · simp [h₁]
      omega
    · by_cases h₂ : e ∈ A
      · simp [h₁,h₂]
        omega
      · have lt : ¬ n ≤ t*O e := fun hh => h₂ (Finset.mem_filter.mpr ⟨he,h₁,hh⟩)
        simp [h₁,h₂]
        omega
  have hdiag : D.filter (fun e => e.1 = e.2) = T.diag := (Finset.diag_eq_filter ..).symm
  have hA : D ∩ A = A := Finset.inter_eq_right.mpr (Finset.filter_subset ..)
  have small : D.card ≤ n^2 := by
    simpa [D,pow_two] using Nat.mul_le_mul hT hT
  have upper : t*Z ≤ n^3 + t*n^2 + K*t*n^2 := calc
    _ = ∑ e ∈ D, t*O e := Finset.mul_sum ..
    _ ≤ ∑ e ∈ D, (n + (if e.1 = e.2 then t*n else 0) + (if e ∈ A then t*n else 0)) :=
      Finset.sum_le_sum heach
    _ = D.card*n + T.card*(t*n) + A.card*(t*n) := by
      simp [Finset.sum_add_distrib,← Finset.sum_filter,hdiag,hA]
    _ ≤ n^2*n + n*(t*n) + (K*n)*(t*n) := Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right _ small) (Nat.mul_le_mul_right _ hT)) (Nat.mul_le_mul_right _ few)
    _ = _ := by ring
  have finalBound : n*n^2 ≤ (t*(1+K))*n^2 := by nlinarith only [lower,upper]
  exact Nat.le_of_mul_le_mul_right finalBound (pow_pos hn _)
end Erdos101Parabola
end

/-
# A bound on the number of partners of one external secant center

Three noncollinear target endpoints suffice. The proof works over every
field, including the complex field used for generic samples on a curve.
-/

noncomputable section

namespace Erdos101SecantFibers

open MvPolynomial
open scoped Classical

variable {k : Type*} [Field k]

/-- Three pencils with noncollinear centers have at most one common point
for each ordered choice of one line from each q53. -/
theorem q89 {V P : Type*} [AddCommGroup V] [Module k V] [AddTorsor V P]
    (Q A B C : Finset P) (a b c : P) (hn : ¬ Collinear k ({a,b,c} : Set P))
    (hQ : ∀ q ∈ Q, ∃ x ∈ A, ∃ y ∈ B, ∃ z ∈ C,
      q ∈ line[k,a,x] ∧ q ∈ line[k,b,y] ∧ q ∈ line[k,c,z]) :
    Q.card ≤ A.card*B.card*C.card := by
  classical
  choose x hx y hy z hz h using hQ
  let f (q : P) := if hq : q ∈ Q then ((x q hq,y q hq),z q hq) else ((a,b),c)
  have count : Q.card ≤ ((A ×ˢ B) ×ˢ C).card := by
    apply Finset.card_le_card_of_injOn f
    · intro q hq
      change q ∈ Q at hq
      change f q ∈ (A ×ˢ B) ×ˢ C
      simp only [f,dif_pos hq,Finset.mem_product]
      exact ⟨⟨hx q hq,hy q hq⟩,hz q hq⟩
    · intro q hq r hr he
      change q ∈ Q at hq
      change r ∈ Q at hr
      obtain ⟨⟨ex,ey⟩,ez⟩ : (x q hq = x r hr ∧ y q hq = y r hr) ∧ z q hq = z r hr := by
        simpa only [f,dif_pos hq,dif_pos hr,Prod.mk.injEq] using he
      obtain ⟨qa,qb,qc⟩ := h q hq
      obtain ⟨ra,rb,rc⟩ := h r hr
      rw [← ex] at ra
      rw [← ey] at rb
      rw [← ez] at rc
      by_contra qr
      have center {u v : P} (hq' : q ∈ line[k,u,v]) (hr' : r ∈ line[k,u,v]) : u ∈ line[k,q,r] := by
        rw [affineSpan_pair_eq_of_mem_of_mem_of_ne hq' hr' qr]
        exact left_mem_affineSpan_pair .. 
      exact hn (collinear_triple_of_mem_affineSpan_pair (center qa ra) (center qb rb) (center qc rc))
  simpa using count

private lemma q29 {σ : Type*} (F : MvPolynomial σ k) (u : σ → Polynomial k)
    (hu : ∀ i, (u i).natDegree ≤ 1) : ((eval₂Hom Polynomial.C u) F).natDegree ≤ F.totalDegree := by
  let φ := eval₂Hom Polynomial.C u
  have he : φ F = ∑ v ∈ F.support, φ (monomial v (coeff v F)) := by
    simpa only [map_sum] using congrArg φ F.as_sum
  change (φ F).natDegree ≤ _
  rw [he]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro v hv
  change ((eval₂Hom Polynomial.C u) (monomial v (coeff v F))).natDegree ≤ _
  rw [eval₂Hom_monomial]
  calc
    _ ≤ (Polynomial.C (coeff v F)).natDegree + (v.prod (fun i e => (u i)^e)).natDegree :=
      Polynomial.natDegree_mul_le
    _ = (v.prod (fun i e => (u i)^e)).natDegree := by rw [Polynomial.natDegree_C,zero_add]
    _ ≤ ∑ i ∈ v.support, ((u i)^(v i)).natDegree := Polynomial.natDegree_prod_le ..
    _ ≤ ∑ i ∈ v.support, v i := Finset.sum_le_sum (fun i _ =>
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (v i) (hu i)))
    _ ≤ F.totalDegree := le_totalDegree hv

/-- A line q34 a point outside a hypersurface has at most its degree
many distinct intersections in any finite set. -/
theorem q38 {σ : Type*} (F : MvPolynomial σ k) (p x : σ → k)
    (hp : eval p F ≠ 0) (Y : Finset (σ → k))
    (hY : ∀ y ∈ Y, y ∈ line[k,p,x] ∧ eval y F = 0) : Y.card ≤ F.totalDegree := by
  classical
  let u (i : σ) : Polynomial k := Polynomial.C (p i)+Polynomial.C (x i-p i)*Polynomial.X
  let g := (eval₂Hom Polynomial.C u) F
  have hv (t : k) : g.eval t = eval ((AffineMap.lineMap p x) t) F := by
    have comp : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id k := by ext; simp
    change (eval₂ Polynomial.C u F).eval t = _
    rw [polynomial_eval_eval₂,comp,eval₂_id]
    apply congrArg (fun v : σ → k => eval v F)
    funext i
    simp [u,AffineMap.lineMap_apply_module]
    ring
  have hn : g ≠ 0 := by
    intro hz
    apply hp
    simpa [hz] using (hv 0).symm
  have hsub : Y ⊆ g.roots.toFinset.image (fun t => (AffineMap.lineMap p x) t) := by
    intro y hy
    obtain ⟨hline,hzero⟩ := hY y hy
    obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hline
    exact Finset.mem_image.mpr ⟨t,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr
      (by change g.eval t = 0; rw [hv,ht,hzero])),ht⟩
  have hu (i : σ) : (u i).natDegree ≤ 1 := by
    exact (Polynomial.natDegree_add_le ..).trans (max_le (by simp)
      (Polynomial.natDegree_mul_le.trans (by simp)))
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' g).trans (q29 F u hu))))

/-- Each of three fixed source endpoints gives a line q34 the same
external center p. Every possible partner q must join each target endpoint
to a curve intersection on its corresponding source line. -/
theorem three_sample_fiber (F : MvPolynomial (Fin 2) k)
    (p x₁ x₂ x₃ z₁ z₂ z₃ : Fin 2 → k) (hp : eval p F ≠ 0)
    (hn : ¬ Collinear k ({z₁,z₂,z₃} : Set (Fin 2 → k)))
    (Q : Finset (Fin 2 → k))
    (hq : ∀ q ∈ Q, ∃ a b c : Fin 2 → k, eval a F = 0 ∧ eval b F = 0 ∧ eval c F = 0 ∧
      a ∈ line[k,p,x₁] ∧ b ∈ line[k,p,x₂] ∧ c ∈ line[k,p,x₃] ∧
      q ∈ line[k,z₁,a] ∧ q ∈ line[k,z₂,b] ∧ q ∈ line[k,z₃,c]) :
    Q.card ≤ F.totalDegree^3 := by
  classical
  choose a b c ha hb hc la lb lc qa qb qc using hq
  let A := Q.attach.image (fun q => a q.val q.property)
  let B := Q.attach.image (fun q => b q.val q.property)
  let C := Q.attach.image (fun q => c q.val q.property)
  have ha' := q38 F p x₁ hp A (by
    intro v hv
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨la _ q.property,ha _ q.property⟩)
  have hb' := q38 F p x₂ hp B (by
    intro v hv
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨lb _ q.property,hb _ q.property⟩)
  have hc' := q38 F p x₃ hp C (by
    intro v hv
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨lc _ q.property,hc _ q.property⟩)
  have hcount := q89 Q A B C z₁ z₂ z₃ hn (by
    intro q h
    exact ⟨_,Finset.mem_image.mpr ⟨⟨q,h⟩,Finset.mem_attach ..,rfl⟩,
      _,Finset.mem_image.mpr ⟨⟨q,h⟩,Finset.mem_attach ..,rfl⟩,
      _,Finset.mem_image.mpr ⟨⟨q,h⟩,Finset.mem_attach ..,rfl⟩,qa q h,qb q h,qc q h⟩)
  exact hcount.trans ((Nat.mul_le_mul (Nat.mul_le_mul ha' hb') hc').trans_eq (by ring))


end Erdos101SecantFibers
end

noncomputable section

namespace Erdos101SecantSamples

open EuclideanGeometry Erdos101OrderedGrid
open scoped Classical
/-- Some fixed sample attains the multiplicity needed by the ordered-q82 count. -/
theorem q69 (A : Finset ι) (graphs : ι → Finset Pos) {n t k r b : ℕ}
    (hk : 0 < k) (hn : k ≤ n) (large : 4*t*r*b ≤ k) (space : r ≤ (q82 n).card)
    (hg : ∀ i ∈ A, graphs i ⊆ q82 n)
    (hc : ∀ i ∈ A, (q4 (graphs i) k).card ≤ b*(n/k+1))
    (hr : ∀ i ∈ A, n ≤ t*(graphs i).card) :
    ∃ T ⊆ q82 n, T.card=r ∧ A.card ≤ 8*t*k^(2+2*r)*(A.filter (fun i => T ⊆ graphs i)).card*n := by
  classical
  let m (T : Finset Pos) := (A.filter (fun i => T ⊆ graphs i)).card
  obtain ⟨T₀,hs₀,hn₀⟩ := Finset.exists_subset_card_eq space
  obtain ⟨T,hT,hmax⟩ := ((q82 n).powersetCard r).exists_max_image m
    ⟨T₀,Finset.mem_powersetCard.mpr ⟨hs₀,hn₀⟩⟩
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hT
  refine ⟨T,hsub,hcard,q67 A graphs hk hn large hg hc hr ?_⟩
  intro B hB
  by_cases h : B ⊆ q82 n
  · exact hmax B (Finset.mem_powersetCard.mpr ⟨h,hB⟩)
  · have he : A.filter (fun i => B ⊆ graphs i) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun i hi hs => h (hs.trans (hg i hi)))
    simp [he]

private lemma q119 (S : Finset ℝ²) (hcap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨U,hs,hn⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply hcap (U : Set ℝ²) (Finset.coe_subset.mpr (hs.trans (Finset.filter_subset ..))) U.finite_toSet (by simpa using hn)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b -ᵥ a,?_⟩
  intro p hp
  obtain ⟨u,hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hs hp)).2
  exact ⟨u,hu.symm⟩

private lemma q70 (E : Finset ι) (S : Finset ℝ²) (left right : ι → ℝ²)
    (hs : ∀ i ∈ E, left i ∈ S ∧ right i ∈ S) (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (hl : Set.InjOn left E) (hr : Set.InjOn right E) (P : Finset (ι × ι)) (hN : 8*P.card < E.card) :
    ∃ c ∈ E, ∀ z ∈ P, left c ∉ line[ℝ,left z.1,left z.2] ∧ right c ∉ line[ℝ,right z.1,right z.2] := by
  classical
  let hit (f : ι → ℝ²) (z : ι × ι) := E.filter (fun i => f i ∈ line[ℝ,f z.1,f z.2])
  have hcount (f : ι → ℝ²) (hinj : Set.InjOn f E) (hf : ∀ i ∈ E, f i ∈ S) (z) :
      (hit f z).card ≤ 4 := by
    apply le_trans _ (q119 S hcap (f z.1) (f z.2))
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      exact Finset.mem_filter.mpr ⟨hf i (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩
    · exact hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset ..))
  let B := P.biUnion (fun z => hit left z ∪ hit right z)
  have hB : B.card ≤ 8*P.card := calc
    _ ≤ ∑ z ∈ P, (hit left z ∪ hit right z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ P, 8 := Finset.sum_le_sum (fun z _ => (Finset.card_union_le ..).trans
      (Nat.add_le_add (hcount left hl (fun i hi => (hs i hi).1) z)
        (hcount right hr (fun i hi => (hs i hi).2) z)))
    _ = _ := by simp [mul_comm]
  obtain ⟨c,hc⟩ := Finset.sdiff_nonempty_of_card_lt_card (hB.trans_lt hN)
  obtain ⟨hcE,hout⟩ := Finset.mem_sdiff.mp hc
  refine ⟨c,hcE,fun z hz => ⟨fun h => hout ?_,fun h => hout ?_⟩⟩
  · exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hcE,h⟩)⟩
  · exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hcE,h⟩)⟩

def q2 (left right : ι → ℝ²) (a b c : ι) : Prop :=
  (¬ Collinear ℝ ({left a,left b,left c} : Set ℝ²)) ∧
  (¬ Collinear ℝ ({right a,right b,right c} : Set ℝ²))

def q80 (left right : ι → ℝ²) (a b c d : ι) : Prop :=
  q2 left right a b c ∧ q2 left right a b d ∧
  q2 left right a c d ∧ q2 left right b c d

/-- Every specified pair in a matching of size at least 25 can be the first
member of a projective q80 on both sides. -/
theorem q60 (E : Finset ι) (S : Finset ℝ²) (left right : ι → ℝ²)
    (hs : ∀ i ∈ E, left i ∈ S ∧ right i ∈ S) (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (hl : Set.InjOn left E) (hr : Set.InjOn right E) (hN : 25 ≤ E.card) {a : ι} (ha : a ∈ E) :
    ∃ b ∈ E, ∃ c ∈ E, ∃ d ∈ E, q80 left right a b c d := by
  classical
  have noncol {p q r : ℝ²} (hpq : p ≠ q) (hn : r ∉ line[ℝ,p,q]) :
      ¬ Collinear ℝ ({p,q,r} : Set ℝ²) := fun h =>
    hn (h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq)
  have make {i j v} (hi : i ∈ E) (hj : j ∈ E) (hne : i ≠ j)
      (h : left v ∉ line[ℝ,left i,left j] ∧ right v ∉ line[ℝ,right i,right j]) :
      q2 left right i j v :=
    ⟨noncol (fun e => hne (hl hi hj e)) h.1,noncol (fun e => hne (hr hi hj e)) h.2⟩
  obtain ⟨b,hb,hba⟩ := Finset.exists_mem_ne (s := E) (show 1 < E.card by omega) a
  have hab := Ne.symm hba
  obtain ⟨c,hc,off⟩ := q70 E S left right hs hcap hl hr {(a,b)} (by simp; omega)
  have abc := make ha hb hab (off (a,b) (by simp))
  have hac : a ≠ c := fun e => ne₁₃_of_not_collinear abc.1 (congrArg left e)
  have hbc : b ≠ c := fun e => ne₂₃_of_not_collinear abc.1 (congrArg left e)
  let P : Finset (ι × ι) := {(a,b),(a,c),(b,c)}
  have hP : P.card ≤ 3 := Finset.card_le_three
  obtain ⟨d,hd,off'⟩ := q70 E S left right hs hcap hl hr P (by omega)
  exact ⟨b,hb,c,hc,d,hd,abc,make ha hb hab (off' (a,b) (by simp [P])),
    make ha hc hac (off' (a,c) (by simp [P])),make hb hc hbc (off' (b,c) (by simp [P]))⟩

/-- Four matched q116, in general position on both sides. -/
theorem q45 (E : Finset ι) (S : Finset ℝ²) (left right : ι → ℝ²)
    (hs : ∀ i ∈ E, left i ∈ S ∧ right i ∈ S) (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (hl : Set.InjOn left E) (hr : Set.InjOn right E) (hN : 25 ≤ E.card) :
    ∃ a ∈ E, ∃ b ∈ E, ∃ c ∈ E, ∃ d ∈ E,
      q2 left right a b c ∧ q2 left right a b d ∧
      q2 left right a c d ∧ q2 left right b c d := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
  exact ⟨a,ha,q60 E S left right hs hcap hl hr hN ha⟩
abbrev q136 := MvPolynomial (Fin 2) ℝ
/-- One pivot on the curve witnesses an ordered endpoint pair for these centers. -/
def q64 (F : q136) (p q x z : ℝ²) : Prop :=
  ∃ y : ℝ², MvPolynomial.eval (fun i => y i) F=0 ∧ y ∈ line[ℝ,p,x] ∧ q ∈ line[ℝ,z,y]

private def q18 := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)

private lemma q23 {p x y : ℝ²} (h : y ∈ line[ℝ,p,x]) :
    q18 y ∈ line[ℝ,q18 p,q18 x] := by
  obtain ⟨s,hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨s,?_⟩
  rw [← hs]
  simp [AffineMap.lineMap_apply_module]

private lemma q100 {x y z : ℝ²} (h : ¬ Collinear ℝ ({x,y,z} : Set ℝ²)) :
    ¬ Collinear ℝ ({q18 x,q18 y,q18 z} : Set (Fin 2 → ℝ)) := by
  intro h'
  obtain ⟨b,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h'
  apply h ((collinear_iff_exists_forall_eq_smul_vadd _).mpr ?_)
  refine ⟨q18.symm b,q18.symm v,?_⟩
  intro a ha
  have hm : q18 a ∈ ({q18 x,q18 y,q18 z} : Set (Fin 2 → ℝ)) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha ⊢
    rcases ha with rfl | rfl | rfl <;> simp
  obtain ⟨s,hs⟩ := hv _ hm
  refine ⟨s,?_⟩
  apply q18.injective
  simpa [vadd_eq_add] using hs

/-- Count distinct first centers of realizations, accounting for repeated partners. -/
theorem q40 (F : q136) (A : Finset (ℝ² × ℝ²)) (left right : ι → ℝ²)
    (a b c : ι) (hn : ¬ Collinear ℝ ({right a,right b,right c} : Set ℝ²))
    (outside : ∀ e ∈ A, MvPolynomial.eval (fun i => e.1 i) F ≠ 0)
    (hits : ∀ e ∈ A, q64 F e.1 e.2 (left a) (right a) ∧
      q64 F e.1 e.2 (left b) (right b) ∧ q64 F e.1 e.2 (left c) (right c)) :
    A.card ≤ F.totalDegree^3*(A.image Prod.fst).card := by
  classical
  apply Finset.card_le_mul_card_image
  intro p hp
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
  let q32 := A.filter (fun w => w.1=e.1)
  let endpoint (w : ℝ² × ℝ²) := q18 w.2
  have hinj : Set.InjOn endpoint q32 := by
    intro w hw s hs h
    exact Prod.ext ((Finset.mem_filter.mp hw).2.trans (Finset.mem_filter.mp hs).2.symm)
      (q18.injective h)
  change q32.card ≤ _
  rw [← Finset.card_image_of_injOn hinj]
  apply Erdos101SecantFibers.three_sample_fiber F (q18 e.1) (q18 (left a)) (q18 (left b))
    (q18 (left c)) (q18 (right a)) (q18 (right b)) (q18 (right c)) (outside e he) (q100 hn)
  intro q hq
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hwA,hp'⟩ := Finset.mem_filter.mp hw
  obtain ⟨⟨y,hy,ly,ry⟩,⟨u,hu,lu,ru⟩,⟨v,hv,lv,rv⟩⟩ := hits w hwA
  rw [hp'] at ly lu lv
  exact ⟨q18 y,q18 u,q18 v,hy,hu,hv,q23 ly,q23 lu,q23 lv,
    q23 ry,q23 ru,q23 rv⟩
end Erdos101SecantSamples
end

/- Finite derivative-sign tests for comparing the endpoints of algebraic
secant correspondences. The univariate facts are Thom's lemma and the
order on Thom encodings. They apply to different specialized polynomials
of the same bounded degree. -/

noncomputable section
namespace Erdos101SecantOrder

open Polynomial Set
open scoped Classical

/-- The i-th formal derivative, starting with the polynomial itself. -/
def q133 : ℕ → ℝ[X] → ℝ[X]
  | 0, f => f
  | i+1, f => q133 i f.derivative

def q31 (d : ℕ) (f : ℝ[X]) (x : ℝ) (i : Fin (d+1)) : SignType :=
  SignType.sign ((q133 i.val f).eval x)

private lemma q120 {d : ℕ} {f g : ℝ[X]} {x y : ℝ} (h : q31 d f x = q31 d g y) :
    SignType.sign (f.eval x) = SignType.sign (g.eval y) := congrFun h 0

private lemma q132 {d : ℕ} {f g : ℝ[X]} {x y : ℝ} (h : q31 (d+1) f x = q31 (d+1) g y) :
    q31 d f.derivative x = q31 d g.derivative y := funext (fun i => congrFun h i.succ)

private lemma q121 {d : ℕ} {f g : ℝ[X]} {x y : ℝ}
    (h : SignType.sign (f.eval x) = SignType.sign (g.eval y))
    (t : q31 d f.derivative x = q31 d g.derivative y) : q31 (d+1) f x = q31 (d+1) g y := by
  funext i; refine Fin.cases h (fun j => congrFun t j) i

private lemma q12 {f : ℝ[X]} {d : ℕ} (h : f.natDegree ≤ d+1) : f.derivative.natDegree ≤ d :=
  (Polynomial.natDegree_derivative_le _).trans (by omega)

private lemma q51 {f : ℝ[X]} (deg : f.natDegree ≤ 0) (a b : ℝ) : q31 0 f a = q31 0 f b := by
  funext i; fin_cases i; change SignType.sign (f.eval a) = SignType.sign (f.eval b)
  rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero deg)]; simp

private lemma q71 {x y : ℝ} (same : SignType.sign x = SignType.sign y) (hy : 0 ≤ y) : 0 ≤ x := by
  by_contra! hx
  exact (not_lt_of_ge hy) (sign_eq_neg_one_iff.mp (same.symm.trans (sign_neg hx)))

private lemma q72 {x y : ℝ} (same : SignType.sign x = SignType.sign y) (hy : y ≤ 0) : x ≤ 0 := by
  by_contra! hx
  exact (not_lt_of_ge hy) (sign_eq_one_iff.mp (same.symm.trans (sign_pos hx)))

private lemma q56 {f : ℝ[X]} {a b : ℝ}
    (constant : ∀ z ∈ Icc a b, SignType.sign (f.derivative.eval z) = SignType.sign (f.derivative.eval a)) :
    (0 ≤ f.derivative.eval a → MonotoneOn f.eval (Icc a b)) ∧
    (f.derivative.eval a ≤ 0 → AntitoneOn f.eval (Icc a b)) := by
  constructor <;> intro h
  · apply monotoneOn_of_deriv_nonneg (convex_Icc ..) f.continuous.continuousOn f.differentiable.differentiableOn
    intro x hx; rw [f.deriv]; exact q71 (constant _ (interior_subset hx)) h
  · apply antitoneOn_of_deriv_nonpos (convex_Icc ..) f.continuous.continuousOn f.differentiable.differentiableOn
    intro x hx; rw [f.deriv]; exact q72 (constant _ (interior_subset hx)) h

/-- Each complete sign condition on a polynomial and all its derivatives
holds throughout the interval between any two points realizing it. -/
theorem q21 (d : ℕ) {f : ℝ[X]} (deg : f.natDegree ≤ d) {a b : ℝ}
    (same : q31 d f a = q31 d f b) {z : ℝ} (hz : z ∈ Icc a b) : q31 d f a = q31 d f z := by
  induction d generalizing f a b z with
  | zero => exact q51 deg a z
  | succ d ih =>
    have t := q132 same
    have within (x : ℝ) (hx : x ∈ Icc a b) := ih (q12 deg) t hx
    apply q121 _ (within z hz)
    have dir := q56 (fun x hx => (q120 (within x hx)).symm)
    have ab := hz.1.trans hz.2
    obtain pos | neg := le_total 0 (f.derivative.eval a)
    · have mono := dir.1 pos
      have left := SignType.sign.monotone (mono (left_mem_Icc.mpr ab) hz hz.1)
      have right := SignType.sign.monotone (mono hz (right_mem_Icc.mpr ab) hz.2)
      exact le_antisymm left (right.trans (q120 same).symm.le)
    · have anti := dir.2 neg
      have left := SignType.sign.monotone (anti (left_mem_Icc.mpr ab) hz hz.1)
      have right := SignType.sign.monotone (anti hz (right_mem_Icc.mpr ab) hz.2)
      exact le_antisymm ((q120 same).le.trans right) left

/-- If matching sign codes occur in opposite orders for two polynomials,
the two endpoint codes must be identical. -/
theorem q52 (d : ℕ) {f g : ℝ[X]} (df : f.natDegree ≤ d) (dg : g.natDegree ≤ d)
    {a b c e : ℝ} (ab : a ≤ b) (ec : e ≤ c) (ac : q31 d f a = q31 d g c)
    (be : q31 d f b = q31 d g e) : q31 d f a = q31 d f b := by
  induction d generalizing f g with
  | zero => exact q51 df a b
  | succ d ih =>
    have df' := q12 df
    have dg' := q12 dg
    have t := ih df' dg' (q132 ac) (q132 be)
    have tg := (q132 be).symm.trans (t.symm.trans (q132 ac))
    have fdir := q56 (fun x hx => (q120 (q21 d df' t hx)).symm)
    have gdir := q56 (fun x hx => (q120 (q21 d dg' tg hx)).symm)
    have sg := q120 ((q132 be).symm.trans t.symm)
    apply q121 _ t
    obtain pos | neg := le_total 0 (f.derivative.eval a)
    · have h := SignType.sign.monotone (fdir.1 pos (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab)
      have k := SignType.sign.monotone (gdir.1 (q71 sg pos) (left_mem_Icc.mpr ec) (right_mem_Icc.mpr ec) ec)
      exact le_antisymm h ((q120 be).le.trans (k.trans (q120 ac).symm.le))
    · have h := SignType.sign.monotone (fdir.2 neg (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab)
      have k := SignType.sign.monotone (gdir.2 (q72 sg neg) (left_mem_Icc.mpr ec) (right_mem_Icc.mpr ec) ec)
      exact le_antisymm ((q120 ac).le.trans (k.trans (q120 be).symm.le)) h

private lemma q25 {d : ℕ} {f : ℝ[X]} (df : f.natDegree ≤ d) (nonzero : f ≠ 0)
    {a b : ℝ} (ab : a < b) (ra : f.eval a = 0) : q31 d f a ≠ q31 d f b := by
  intro same
  apply nonzero
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.Icc_infinite ab).mono
  intro z hz
  have eq := q120 (q21 d df same hz)
  exact sign_eq_zero_iff.mp (eq.symm.trans (ra ▸ sign_zero))

/-- For roots with a fixed q31, the sign codes at a threshold determine
on which side of that threshold the root lies. -/
theorem q130 {d : ℕ} {f g : ℝ[X]} (df : f.natDegree ≤ d) (dg : g.natDegree ≤ d)
    (nf : f ≠ 0) (ng : g ≠ 0) {u v t : ℝ} (fu : f.eval u = 0) (gv : g.eval v = 0)
    (roots : q31 d f u = q31 d g v) (cuts : q31 d f t = q31 d g t) : u < t ↔ v < t := by
  constructor
  · intro h; by_contra! bad
    exact q25 df nf h fu (q52 d df dg h.le bad roots cuts)
  · intro h; by_contra! bad
    exact q25 dg ng h gv (q52 d dg df h.le bad roots.symm cuts.symm)

end Erdos101SecantOrder
end

/- For a fixed Thom encoding, a q83 threshold on the roots of a
polynomial relation pulls back to finitely many cuts on its q16 axis.
These cut counts multiply when relations are composed. -/

noncomputable section
namespace Erdos101SecantCuts

open Polynomial Set Erdos101SecantOrder
open scoped Classical

/-- Two numbers occupy the same side of t, with equality distinguished. -/
def q90 (a b t : ℝ) : Prop := (a<t ↔ b<t) ∧ (a=t ↔ b=t)

def q14 (B : Finset ℝ) (a b : ℝ) : Prop := ∀ t ∈ B, q90 a b t

private lemma q91 {B : Finset ℝ} {a b : ℝ} (same : q14 B a b) : q14 B b a :=
  fun t ht => ⟨(same t ht).1.symm,(same t ht).2.symm⟩

private lemma q134 {B : Finset ℝ} {a b : ℝ} (ab : a<b) (same : q14 B a b)
    {t : ℝ} (ht : t ∈ B) : t ∉ Icc a b := by
  intro mem
  rcases mem.1.eq_or_lt with eq | lt
  · exact ab.ne (eq.trans (((same t ht).2.mp eq).symm))
  · exact (not_lt_of_ge mem.2) ((same t ht).1.mp lt)

private lemma q15 (f : ℝ[X]) {a b : ℝ} (ab : a<b)
    (same : q14 f.roots.toFinset a b) : SignType.sign (f.eval a) = SignType.sign (f.eval b) := by
  by_cases hz : f=0
  · simp [hz]
  have away (z : ℝ) (mem : z ∈ Icc a b) (zero : f.eval z=0) : False :=
    q134 ab same (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hz).mpr zero)) mem
  rcases lt_or_gt_of_ne (away a (left_mem_Icc.mpr ab.le)) with neg|pos
  · have last : f.eval b < 0 := by
      by_contra! bad
      obtain ⟨z,mem,hz⟩ := intermediate_value_Icc ab.le f.continuous.continuousOn (show (0:ℝ) ∈ Icc (f.eval a) (f.eval b) from ⟨neg.le,bad⟩)
      exact away z mem hz
    rw [sign_neg neg, sign_neg last]
  · have last : 0 < f.eval b := by
      by_contra! bad
      obtain ⟨z,mem,hz⟩ := intermediate_value_Icc' ab.le f.continuous.continuousOn (show (0:ℝ) ∈ Icc (f.eval b) (f.eval a) from ⟨bad,pos.le⟩)
      exact away z mem hz
    rw [sign_pos pos,sign_pos last]

private lemma q92 (f : ℝ[X]) {a b : ℝ} (same : q14 f.roots.toFinset a b) :
    SignType.sign (f.eval a) = SignType.sign (f.eval b) := by
  rcases lt_trichotomy a b with lt|eq|gt
  · exact q15 f lt same
  · rw [eq]
  · exact (q15 f gt (q91 same)).symm

private lemma q73 {d : ℕ} {f : ℝ[X]} (deg : f.natDegree ≤ d) (nonzero : f ≠ 0)
    {u t : ℝ} (root : f.eval u=0) (same : q31 d f u=q31 d f t) : u=t := by
  have sub (a b : ℝ) (lt : a<b) (ra : f.eval a=0) (eq : q31 d f a=q31 d f b) : False := by
    apply nonzero (f.eq_zero_of_infinite_isRoot ((Set.Icc_infinite lt).mono ?_))
    intro z hz
    have h := congrFun (q21 d deg eq hz) 0
    change SignType.sign (f.eval a) = SignType.sign (f.eval z) at h
    exact sign_eq_zero_iff.mp (h.symm.trans (ra ▸ sign_zero))
  rcases lt_trichotomy u t with h|h|h
  · exact False.elim (sub u t h root same)
  · exact h
  · have hh := congrFun same 0
    change SignType.sign (f.eval u) = SignType.sign (f.eval t) at hh
    exact False.elim (sub t u h (sign_eq_zero_iff.mp (hh.symm.trans (root ▸ sign_zero))) same.symm)

private lemma q93 {d : ℕ} {f g : ℝ[X]} (df : f.natDegree ≤ d) (dg : g.natDegree ≤ d)
    (nf : f ≠ 0) (ng : g ≠ 0) {u v t : ℝ} (fu : f.eval u=0) (gv : g.eval v=0)
    (rs : q31 d f u=q31 d g v) (cs : q31 d f t=q31 d g t) : q90 u v t := by
  refine ⟨q130 df dg nf ng fu gv rs cs,?_⟩
  constructor
  · rintro rfl; exact q73 dg ng gv (rs.symm.trans cs)
  · rintro rfl; exact q73 df nf fu (rs.trans cs.symm)

/-- Each q6 threshold needs at most K q16 cuts, independently of the
number of data points and of the q20 of that threshold. -/
def q101 (R : ℝ → ℝ → Prop) (K : ℕ) : Prop :=
  ∀ t : ℝ, ∃ B : Finset ℝ, B.card ≤ K ∧ ∀ {x x' y y' : ℝ}, R x y → R x' y' →
    q14 B x x' → q90 y y' t

def q122 (f : ℝ → ℝ[X]) (d : ℕ) (σ : Fin (d+1) → SignType) (x y : ℝ) : Prop :=
  f x ≠ 0 ∧ (f x).eval y=0 ∧ q31 d (f x) y=σ

/-- For bounded bidegree (e,d), a branch requires at most (d+1)e cuts
per threshold. Pairs may be on unrelated real components of the curve. -/
theorem q102 (f : ℝ → ℝ[X]) (d e : ℕ) (degree : ∀ x, (f x).natDegree ≤ d)
    (profiles : ∀ t : ℝ, ∀ i : Fin (d+1), ∃ P : ℝ[X], P.natDegree ≤ e ∧
      ∀ x : ℝ, (q133 i.val (f x)).eval t = P.eval x) (σ : Fin (d+1) → SignType) :
    q101 (q122 f d σ) ((d+1)*e) := by
  classical
  intro t
  choose P deg val using profiles t
  let B := Finset.univ.biUnion (fun i => (P i).roots.toFinset)
  have bound : B.card ≤ (d+1)*e := calc
    _ ≤ ∑ i : Fin (d+1), (P i).roots.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin (d+1), e := Finset.sum_le_sum (fun i _ => (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (deg i)))
    _ = _ := by simp
  refine ⟨B,bound,?_⟩
  intro x x' y y' h h' same
  refine q93 (degree x) (degree x') h.1 h'.1 h.2.1 h'.2.1 (h.2.2.trans h'.2.2.symm) ?_
  funext i
  simp only [q31,val]
  apply q92
  exact fun u hu => same u (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hu⟩)

/-- Successive algebraic correspondences pull back the same threshold
q34 their actual shared intermediate q20. -/
theorem q123 {R T : ℝ → ℝ → Prop} {k l : ℕ} (first : q101 R k) (second : q101 T l) :
    q101 (fun x z => ∃ y, R x y ∧ T y z) (l*k) := by
  classical
  intro t
  obtain ⟨C,size,after⟩ := second t
  choose B bd before using first
  refine ⟨C.biUnion B,?_,?_⟩
  · calc
      _ ≤ ∑ v ∈ C, (B v).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ C, k := Finset.sum_le_sum (fun v _ => bd v)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right k size
  · intro x x' z z' h h' same
    obtain ⟨y,xy,yz⟩ := h
    obtain ⟨y',xy',yz'⟩ := h'
    apply after yz yz'
    intro c hc
    apply before c xy xy'
    exact fun b hb => same b (Finset.mem_biUnion.mpr ⟨c,hc,hb⟩)

end Erdos101SecantCuts
end

/- A bounded number of one-dimensional cuts per threshold gives a linear
bound for the number of q4 boxes of any ranked Cartesian q82. -/

noncomputable section
namespace Erdos101SecantBlocks

open Erdos101SecantCuts Erdos101Parabola Erdos101OrderedGrid
open scoped Classical

private def key (B : Finset ℝ) (x : ℝ) := (q98 B x,decide (x ∈ B))

private lemma q103 {B : Finset ℝ} {a b : ℝ} (eq : key B a=key B b) : q14 B a b := by
  have r : q98 B a = q98 B b := congrArg Prod.fst eq
  have e : (a ∈ B) ↔ b ∈ B := by simpa only [key,decide_eq_decide] using congrArg Prod.snd eq
  have eqIf {x y : ℝ} (rk : q98 B x=q98 B y) (hx : x∈B) (hy : y∈B) : x=y := by
    rcases lt_trichotomy x y with lt|h|gt
    · exact False.elim ((q24 B hx lt).ne rk)
    · exact h
    · exact False.elim ((q24 B hy gt).ne rk.symm)
  intro z hz
  have threshold {x y : ℝ} (rk : q98 B x=q98 B y) (mem : x∈B ↔ y∈B) (h : x<z) : y<z := by
    by_contra! bad
    rcases bad.eq_or_lt with gz|lt
    · exact h.ne ((eqIf rk (mem.mpr (gz ▸ hz)) (gz ▸ hz)).trans gz.symm)
    · exact ((q99 B h.le).trans_lt (q24 B hz lt)).ne rk
  refine ⟨⟨threshold r e,threshold r.symm e.symm⟩,?_⟩
  constructor
  · rintro rfl; exact (eqIf r hz (e.mp hz)).symm
  · rintro rfl; exact eqIf r (e.mpr hz) hz

private lemma q109 (X : Finset ℝ) (g : ℝ → ℕ) (m : ℕ) (mono : Monotone g)
    (bounded : ∀ x∈X, g x < m) : ∃ V : Finset ℝ, V.card ≤ m ∧
      ∀ x ∈ X, ∀ y ∈ X, q14 V x y → g x = g y := by
  classical
  let J := X.image g
  let q32 (j : J) := X.filter (fun x => g x=j.val)
  have active (j : J) : (q32 j).Nonempty := by
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp j.property
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,e⟩⟩
  let start (j : J) := (q32 j).min' (active j)
  let V := J.attach.image start
  have bound : J ⊆ Finset.range m := by
    intro v hv; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_range.mpr (bounded x hx)
  have small : V.card ≤ m := calc
    _ ≤ J.attach.card := Finset.card_image_le
    _ = J.card := Finset.card_attach
    _ ≤ (Finset.range m).card := Finset.card_le_card bound
    _ = _ := Finset.card_range _
  refine ⟨V,small,?_⟩
  intro x hx y hy cells
  have forbid {a b : ℝ} (hb : b ∈ X) (cuts : ∀ z ∈ V, a<z ↔ b<z) (lt : g a<g b) : False := by
    let j : J := ⟨g b,Finset.mem_image_of_mem g hb⟩
    have hm : start j ∈ q32 j := Finset.min'_mem _ _
    have q20 : g (start j)=g b := (Finset.mem_filter.mp hm).2
    have top : start j ≤ b := Finset.min'_le (q32 j) b (show b ∈ q32 j from Finset.mem_filter.mpr ⟨hb,rfl⟩)
    have bottom : a<start j := by
      by_contra! other; exact (not_lt_of_ge (q20 ▸ mono other)) lt
    have included : start j ∈ V := Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
    exact (not_lt_of_ge top) ((cuts _ included).mp bottom)
  exact le_antisymm (le_of_not_gt (forbid hx (fun z h => (cells z h).1.symm)))
    (le_of_not_gt (forbid hy (fun z h => (cells z h).1)))

/-- For a relation admitting K q16 cuts per q6 cut, any q36
inside X×X occupy at most 2(K+2)(|X|/k+1) boxes of side k q50. -/
theorem q110 {R : ℝ → ℝ → Prop} {K : ℕ} (pull : q101 R K) (X : Finset ℝ)
    (P : Finset (ℝ × ℝ)) (inside : P ⊆ X ×ˢ X) (hits : ∀ p∈P, R p.1 p.2) (k : ℕ) :
    (q4 (P.image (q50 X)) k).card ≤ 2*(K+2)*(X.card/k+1) := by
  classical
  let m := X.card/k+1
  let g (a : ℝ) := q98 X a/k
  have mono : Monotone g := fun _ _ h => Nat.div_le_div_right (q99 X h)
  have bounded (x : ℝ) (hx : x∈X) : g x < m := Nat.lt_succ_of_le (Nat.div_le_div_right (q30 X hx).le)
  obtain ⟨V,small,controls⟩ := q109 X g m mono bounded
  choose B size pulls using pull
  let C := V ∪ V.biUnion B
  have cb : C.card ≤ m + m*K := calc
    _ ≤ V.card+(V.biUnion B).card := Finset.card_union_le ..
    _ ≤ V.card+∑ t ∈ V, (B t).card := Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ V.card+∑ _ ∈ V, K := Nat.add_le_add_left (Finset.sum_le_sum (fun t _ => size t)) _
    _ ≤ _ := by simpa using Nat.add_le_add small (Nat.mul_le_mul_right K small)
  let cells := q4 (P.image (q50 X)) k
  have found (b : cells) : ∃ p ∈ P, q117 k (q50 X p) = b.val := by
    obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp b.property
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨p,hp,eq⟩
  choose pt mem blockEq using found
  let index (j : cells) := key C (pt j).1
  have inj : Function.Injective index := by
    intro i j eq
    have h := q103 eq
    have si := Finset.mem_product.mp (inside (mem i))
    have sj := Finset.mem_product.mp (inside (mem j))
    have inX : q14 V (pt i).1 (pt j).1 := fun t ht => h t (Finset.mem_union_left _ ht)
    have inY : q14 V (pt i).2 (pt j).2 := by
      intro t ht
      apply pulls t (hits _ (mem i)) (hits _ (mem j))
      exact fun z hz => h z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t,ht,hz⟩))
    apply Subtype.ext
    rw [← blockEq i,← blockEq j]
    exact Prod.ext (controls _ si.1 _ sj.1 inX) (controls _ si.2 _ sj.2 inY)
  have bounds : cells.attach.image index ⊆ Finset.range (C.card+1) ×ˢ (Finset.univ : Finset Bool) := by
    intro q hq; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le ..)),Finset.mem_univ _⟩
  have cm := Finset.card_le_card bounds
  rw [Finset.card_image_of_injective _ inj,Finset.card_attach,Finset.card_product,Finset.card_range] at cm
  change cells.card ≤ 2*(K+2)*m
  have mpos : 1 ≤ m := Nat.le_add_left 1 _
  simp only [Finset.card_univ,Fintype.card_bool] at cm
  nlinarith only [cm,cb,mpos]

/-- The bounds for finitely many branches add, allowing a different
branch, or several witnesses, for every individual record. -/
theorem q61 {ι : Type*} [Fintype ι] (R : ι → ℝ → ℝ → Prop) {K : ℕ}
    (pull : ∀ i, q101 (R i) K) (X : Finset ℝ) (P : Finset (ℝ × ℝ))
    (inside : P ⊆ X ×ˢ X) (hits : ∀ p∈P, ∃ i, R i p.1 p.2) (k : ℕ) :
    (q4 (P.image (q50 X)) k).card ≤ (Fintype.card ι*(2*(K+2)))*(X.card/k+1) := by
  classical
  let part (i : ι) := P.filter (fun p => R i p.1 p.2)
  let boxes (i : ι) := q4 ((part i).image (q50 X)) k
  have cover : q4 (P.image (q50 X)) k ⊆ Finset.univ.biUnion boxes := by
    intro b hb
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨i,hi⟩ := hits p hp
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp,hi⟩ : p ∈ part i))⟩
  have bound (i : ι) : (boxes i).card ≤ 2*(K+2)*(X.card/k+1) :=
    q110 (pull i) X (part i) ((Finset.filter_subset ..).trans inside) (fun _ hp => (Finset.mem_filter.mp hp).2) k
  calc
    _ ≤ (Finset.univ.biUnion boxes).card := Finset.card_le_card cover
    _ ≤ ∑ i : ι, (boxes i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : ι, 2*(K+2)*(X.card/k+1) := Finset.sum_le_sum (fun i _ => bound i)
    _ = _ := by simp [Nat.mul_assoc]

end Erdos101SecantBlocks
end

/- Bivariate polynomial q16 for the cut estimate. The two degrees are
bounded by the same integer. The resulting bound is uniform in the real
coefficients of the polynomial and in the chosen threshold. -/

noncomputable section
namespace Erdos101SecantPolynomials

open Polynomial Erdos101SecantOrder Erdos101SecantCuts
open scoped Classical

abbrev Bi := Polynomial (Polynomial ℝ)

def q3 (P : Bi) (x : ℝ) : ℝ[X] := P.map (evalRingHom x)

def q11 (x y : ℝ) : Bi →+* ℝ := (evalRingHom y).comp (mapRingHom (evalRingHom x))

def q9 (a : ℝ) : Bi := C (C a)
def q16 : Bi := C X
def q6 : Bi := X

@[simp] lemma q33 (x y a : ℝ) : q11 x y (q9 a)=a := by simp [q11,q9]
@[simp] lemma q57 (x y : ℝ) : q11 x y q16=x := by simp [q11,q16]
@[simp] lemma q46 (x y : ℝ) : q11 x y q6=y := by simp [q11,q6]

/-- Every monomial has both individual exponents at most d. -/
def Box (d : ℕ) (P : Bi) : Prop := P.natDegree ≤ d ∧ ∀ i, (P.coeff i).natDegree ≤ d

lemma Box.mono {P : Bi} {d e : ℕ} (Pbd : Box d P) (de : d ≤ e) : Box e P :=
  ⟨Pbd.1.trans de,fun i => (Pbd.2 i).trans de⟩

lemma q8 (a : ℝ) : Box 0 (q9 a) := by
  refine ⟨by simp [q9],?_⟩
  intro i; rw [q9,coeff_C]; split <;> simp

lemma q26 : Box 1 q16 := by
  refine ⟨by simp [q16],?_⟩
  intro i; rw [q16,coeff_C]; split <;> simp

lemma q13 : Box 1 q6 := by
  refine ⟨by simp [q6],?_⟩
  intro i; rw [q6,coeff_X]; split <;> simp

lemma Box.add {P Q : Bi} {d : ℕ} (h : Box d P) (k : Box d Q) : Box d (P+Q) := by
  refine ⟨(natDegree_add_le ..).trans (max_le h.1 k.1),?_⟩
  intro i; rw [coeff_add]; exact (natDegree_add_le ..).trans (max_le (h.2 i) (k.2 i))

lemma Box.sub {P Q : Bi} {d : ℕ} (h : Box d P) (k : Box d Q) : Box d (P-Q) := by
  refine ⟨(natDegree_sub_le ..).trans (max_le h.1 k.1),?_⟩
  intro i; rw [coeff_sub]; exact (natDegree_sub_le ..).trans (max_le (h.2 i) (k.2 i))

lemma Box.mul {P Q : Bi} {d e : ℕ} (h : Box d P) (k : Box e Q) : Box (d+e) (P*Q) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.1 k.1),?_⟩
  intro i; rw [coeff_mul]; apply Polynomial.natDegree_sum_le_of_forall_le
  intro u _; exact natDegree_mul_le.trans (Nat.add_le_add (h.2 u.1) (k.2 u.2))

lemma Box.pow {P : Bi} {d : ℕ} (h : Box d P) (n : ℕ) : Box (d*n) (P^n) := by
  induction n with
  | zero => simpa [q9] using q8 1
  | succ n ih => simpa only [Nat.mul_succ,pow_succ] using ih.mul h

lemma q131 {α : Type*} (A : Finset α) {P : α → Bi} {d : ℕ} (bd : ∀ a∈A, Box d (P a)) :
    Box d (∑ a∈A, P a) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa [q9] using (q8 0).mono (Nat.zero_le d)
  | insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact (bd a (Finset.mem_insert_self ..)).add (ih (fun j hj => bd j (Finset.mem_insert_of_mem hj)))

private def q39 : ℕ → Bi → Bi
  | 0, P => P
  | i+1, P => q39 i P.derivative

private lemma q74 (i : ℕ) (P : Bi) (x : ℝ) : q133 i (q3 P x) = q3 (q39 i P) x := by
  induction i generalizing P with
  | zero => rfl
  | succ i ih => simpa only [q133,q39,q3,derivative_map] using ih P.derivative

private lemma q115 (i : ℕ) (P : Bi) {d : ℕ} (bd : ∀ n, (P.coeff n).natDegree ≤ d) :
    ∀ n, ((q39 i P).coeff n).natDegree ≤ d := by
  induction i generalizing P with
  | zero => exact bd
  | succ i ih =>
    apply ih P.derivative
    intro n; rw [coeff_derivative]
    have e : (n : ℝ[X])+1=C ((n : ℝ)+1) := by simp
    rw [e]; exact (natDegree_mul_C_le ..).trans (bd _)

private lemma q83 (P : Bi) {d : ℕ} (bd : ∀ n, (P.coeff n).natDegree ≤ d) (t : ℝ) :
    (P.eval (C t)).natDegree ≤ d := by
  rw [eval_eq_sum_range]; apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _; rw [← map_pow]; exact (natDegree_mul_C_le ..).trans (bd i)

/-- Each fixed derivative-sign branch of a bivariate polynomial of bounded
degree has a uniform number of q16 cuts at every q6 threshold. -/
theorem q19 (P : Bi) {d : ℕ} (bound : Box d P) (σ : Fin (d+1) → SignType) :
    q101 (q122 (q3 P) d σ) ((d+1)*d) := by
  apply q102
  · intro x; exact natDegree_map_le.trans bound.1
  · intro t i
    let Q := q39 i.val P
    refine ⟨Q.eval (C t),q83 Q (q115 i.val _ bound.2) t,?_⟩
    intro x; rw [q74]
    have h := Polynomial.eval_map_apply (p := Q) (f := evalRingHom x) (C t)
    simpa [Q,q3] using h

end Erdos101SecantPolynomials
end

/- Explicit equations for the three plane algebraic relations connecting
two companion endpoints q34 a common pivot on a curve. Their degrees
are bounded before specializing either external center. -/

noncomputable section
namespace Erdos101SecantCoordinates

open Erdos101SecantPolynomials Polynomial
open scoped Classical

abbrev q22 := ℝ × ℝ
abbrev q1 := MvPolynomial (Fin 2) ℝ

def q20 (F : q1) (p : q22) := MvPolynomial.eval ![p.1,p.2] F

def q124 (F : q1) (d : ℕ) (A B D : Bi) : Bi :=
  ∑ m ∈ F.support, q9 (F.coeff m)*A^(m 0)*B^(m 1)*D^(d-(m 0+m 1))

private lemma q43 {F : q1} {d : ℕ} (deg : F.totalDegree ≤ d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 ≤ d := by
  have h := (MvPolynomial.le_totalDegree hm).trans deg
  have exp : (m.sum fun _ e => e) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
  exact exp ▸ h

private lemma q125 (F : q1) (p : q22) :
    q20 F p = ∑ m ∈ F.support, F.coeff m*p.1^(m 0)*p.2^(m 1) := by
  change MvPolynomial.eval ![p.1,p.2] F = _
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  simp [mul_assoc]

lemma q104 {F : q1} {d e : ℕ} (deg : F.totalDegree ≤ d) {A B D : Bi}
    (ha : Box e A) (hb : Box e B) (hd : Box e D) : Box (e*d) (q124 F d A B D) := by
  apply q131
  intro m hm
  have total := q43 deg hm
  have ex : m 0 + m 1 + (d-(m 0+m 1)) = d := by omega
  have sum : 0+e*(m 0)+e*(m 1)+e*(d-(m 0+m 1)) = e*d := by
    rw [zero_add,← Nat.mul_add,← Nat.mul_add,ex]
  rw [← sum]
  exact (((q8 _).mul (ha.pow _)).mul (hb.pow _)).mul (hd.pow _)

lemma q75 {F : q1} {d : ℕ} (deg : F.totalDegree ≤ d) (x y u : ℝ) (p : q22)
    (A B D : Bi) (ha : q11 x y A=u*p.1) (hb : q11 x y B=u*p.2) (hd : q11 x y D=u) :
    q11 x y (q124 F d A B D) = u^d*q20 F p := by
  rw [q124,map_sum,q125,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have total := q43 deg hm
  have powers : u^(m 0)*u^(m 1)*u^(d-(m 0+m 1))=u^d := by
    rw [← pow_add,← pow_add]; congr 1; omega
  simp only [map_mul,map_pow,q33,ha,hb,hd,mul_pow]
  linear_combination (F.coeff m*p.1^(m 0)*p.2^(m 1))*powers

private lemma q111 {d : ℕ} {P : Bi} (bd : Box d P) (c : ℝ) : Box d (P*q9 c) := by
  simpa using bd.mul (q8 c)

def q53 (F : q1) (d : ℕ) (p : q22) (s a : Bi) :=
  q124 F d a (q9 p.2+s*(a-q9 p.1)) (q9 1)

lemma q58 {F : q1} {d : ℕ} (deg : F.totalDegree ≤ d) (p : q22)
    {s a : Bi} (hs : Box 1 s) (ha : Box 1 a) : Box (2*d) (q53 F d p s a) := by
  apply q104 deg (ha.mono (by decide)) _ ((q8 _).mono (by decide))
  exact ((q8 _).mono (by decide)).add (hs.mul (ha.sub ((q8 _).mono (by decide))))

def q54 (p w : q22) (s : ℝ) : Prop := w.2=p.2+s*(w.1-p.1)

lemma q10 {F : q1} {d : ℕ} (deg : F.totalDegree ≤ d) (p w : q22)
    (x y : ℝ) (s a : Bi) (hx : q11 x y a=w.1) (line : q54 p w (q11 x y s)) :
    q11 x y (q53 F d p s a)=q20 F w := by
  have h := q75 deg x y 1 w a (q9 p.2+s*(a-q9 p.1)) (q9 1)
    (by simpa only [one_mul] using hx) (by simpa only [map_add,map_sub,map_mul,q33,hx,one_mul] using line.symm) (by simp)
  simpa only [one_pow,one_mul,q53] using h

def q65 (F : q1) (d : ℕ) (p q : q22) : Bi :=
  q124 F d (q9 q.2-q9 p.2+q16*q9 p.1-q6*q9 q.1)
    (q16*q9 q.2-q6*q9 p.2+(q16*q6)*q9 (p.1-q.1)) (q16-q6)

lemma q105 {F : q1} {d : ℕ} (deg : F.totalDegree ≤ d) (p q : q22) : Box (2*d) (q65 F d p q) := by
  apply q104 deg
  · exact (((((q8 _).sub (q8 _)).mono (by decide : 0 ≤ 1)).add (q111 q26 _)).sub (q111 q13 _)).mono (by decide)
  · exact (((q111 q26 _).sub (q111 q13 _)).mono (by decide : 1 ≤ 2)).add (q111 (q26.mul q13) _)
  · exact (q26.sub q13).mono (by decide)

lemma q44 {F : q1} {d : ℕ} (deg : F.totalDegree ≤ d) (p q w : q22) (s t : ℝ)
    (ps : q54 p w s) (qt : q54 q w t) : q11 s t (q65 F d p q)=(s-t)^d*q20 F w := by
  change w.2 = p.2+s*(w.1-p.1) at ps
  change w.2 = q.2+t*(w.1-q.1) at qt
  apply q75 deg s t (s-t) w
  · simp only [map_add,map_mul,map_sub,q33,q57,q46]
    linear_combination ps-qt
  · simp only [map_add,map_mul,map_sub,q33,q57,q46]
    linear_combination t*ps-s*qt
  · simp

/-- A nonvertical line q34 p and w in these coordinates. -/
def gradient (p w : q22) := (w.2-p.2)/(w.1-p.1)

lemma q34 (p w : q22) (ne : w.1 ≠ p.1) : q54 p w (gradient p w) := by
  unfold q54 gradient; field_simp [sub_ne_zero.mpr ne]; ring

/-- A projected endpoint x at which the original polynomial does not
contain the entire vertical line. -/
def q27 (F : q1) (x : ℝ) : Prop := ∃ v : ℝ, q20 F (x,v) ≠ 0

lemma q94 {F : q1} {d : ℕ} (deg : F.totalDegree ≤ d) (p : q22) (x : ℝ)
    (ne : x ≠ p.1) (regular : q27 F x) : q3 (q53 F d p q6 q16) x ≠ 0 := by
  obtain ⟨v,hv⟩ := regular
  let s := gradient p (x,v)
  have h := q10 deg p (x,v) x s q6 q16 (by simp) (by simpa only [q46] using q34 p (x,v) ne)
  intro hz; apply hv; rw [← h]; change (q3 _ x).eval s=0; rw [hz]; simp

lemma q62 {F : q1} {d : ℕ} (deg : F.totalDegree ≤ d) (p q : q22) (s : ℝ)
    (outside : q20 F p ≠ 0) (diffX : p.1 ≠ q.1) (valid : s ≠ gradient q p) :
    q3 (q65 F d p q) s ≠ 0 := by
  let t := gradient q p
  have h := q44 deg p q p s t (by simp [q54]) (q34 q p diffX)
  intro hz
  apply (mul_ne_zero (pow_ne_zero d (sub_ne_zero.mpr valid)) outside)
  rw [← h]; change (q3 _ s).eval t=0; rw [hz]; simp

lemma q47 {F : q1} {d : ℕ} (deg : F.totalDegree ≤ d) (q : q22) (t : ℝ)
    (outside : q20 F q ≠ 0) : q3 (q53 F d q q16 q6) t ≠ 0 := by
  have h := q10 deg q q t q.1 q16 q6 (by simp) (by simp [q54])
  intro hz; apply outside; rw [← h]; change (q3 _ t).eval q.1=0; rw [hz]; simp

end Erdos101SecantCoordinates
end

/- Endpoint q116 arising from two external centers and a shared point
on a fixed real plane curve occupy only linearly many q98 boxes. -/

noncomputable section
namespace Erdos101PairedSecants

open Erdos101SecantOrder Erdos101SecantCuts Erdos101SecantPolynomials Erdos101SecantCoordinates
open Erdos101SecantBlocks Erdos101Parabola Erdos101OrderedGrid
open scoped Classical

private abbrev Sig (b : ℕ) := Fin (b+1) → SignType
private abbrev q135 (b : ℕ) := Sig b × Sig b × Sig b

/-- The bound depends only on the degree of the q16 curve. -/
def q7 (d : ℕ) :=
  let b := 2*d
  let k := (b+1)*b
  (3^(b+1))^3*(2*(k*(k*k)+2))

/-- Projected endpoints on two pencils with a common curve point. -/
def q35 (F : q1) (p q : q22) (a b : ℝ) : Prop :=
  ∃ u v w : q22, ∃ s t : ℝ, u.1=a ∧ v.1=b ∧ q20 F u=0 ∧ q20 F v=0 ∧ q20 F w=0 ∧
    q54 p u s ∧ q54 p w s ∧ q54 q w t ∧ q54 q v t ∧
    a ≠ p.1 ∧ q27 F a ∧ s ≠ gradient q p

theorem q81 {F : q1} {d : ℕ} (degree : F.totalDegree ≤ d) (p q : q22)
    (outside : q20 F p ≠ 0) (outside' : q20 F q ≠ 0) (diffX : p.1 ≠ q.1)
    (X : Finset ℝ) (P : Finset (ℝ × ℝ)) (inside : P ⊆ X ×ˢ X)
    (q36 : ∀ e ∈ P, q35 F p q e.1 e.2) (k : ℕ) :
    (q4 (P.image (q50 X)) k).card ≤ q7 d*(X.card/k+1) := by
  classical
  let b := 2*d
  let K := (b+1)*b
  let A := q53 F d p q6 q16
  let B := q65 F d p q
  let C := q53 F d q q16 q6
  let link (P : Bi) (c : Sig b) := q122 (q3 P) b c
  let chain (c : q135 b) (a z : ℝ) := ∃ t, (∃ s, link A c.1 a s ∧ link B c.2.1 s t) ∧ link C c.2.2 t z
  have pulls (c : q135 b) : q101 (chain c) (K*(K*K)) := q123
    (q123 (q19 A (q58 degree p q13 q26) c.1)
      (q19 B (q105 degree p q) c.2.1))
    (q19 C (q58 degree q q26 q13) c.2.2)
  have hits (e : ℝ × ℝ) (he : e ∈ P) : ∃ c, chain c e.1 e.2 := by
    obtain ⟨u,v,w,s,t,ua,vb,uf,vf,wf,pu,pw,qw,qv,px,regular,pq⟩ := q36 e he
    have ra : (q3 A e.1).eval s=0 := by
      change q11 e.1 s A=0
      exact (q10 degree p u e.1 s q6 q16 (by simpa using ua.symm) (by simpa using pu)).trans uf
    have rb : (q3 B s).eval t=0 := by
      change q11 s t B=0
      rw [show q11 s t B=(s-t)^d*q20 F w from q44 degree p q w s t pw qw,wf,mul_zero]
    have rc : (q3 C t).eval e.2=0 := by
      change q11 t e.2 C=0
      exact (q10 degree q v t e.2 q16 q6 (by simpa using vb.symm) (by simpa using qv)).trans vf
    refine ⟨(q31 b (q3 A e.1) s,q31 b (q3 B s) t,q31 b (q3 C t) e.2),t,?_,?_⟩
    · exact ⟨s,⟨q94 degree p e.1 px regular,ra,rfl⟩,⟨q62 degree p q s outside diffX pq,rb,rfl⟩⟩
    · exact ⟨q47 degree q t outside',rc,rfl⟩
  have result := q61 chain pulls X P inside hits k
  have tags : Fintype.card (q135 b)=(3^(b+1))^3 := by
    have signs : Fintype.card SignType=3 := by decide
    simp only [q135,Sig,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,signs]
    ring
  simpa only [tags,q7,b,K] using result

/-- Three curve points, with the middle point on both secants. -/
def q128 (F : q1) (p q : q22) (a b : ℝ) : Prop :=
  ∃ u v w : q22, u.1=a ∧ v.1=b ∧ q20 F u=0 ∧ q20 F v=0 ∧ q20 F w=0 ∧
    w ∈ line[ℝ,p,u] ∧ w ∈ line[ℝ,q,v]

private lemma q84 (p u w : q22) (xu : u.1 ≠ p.1) (onLine : w ∈ line[ℝ,p,u]) :
    q54 p w (gradient p u) := by
  have det : (w.2-p.2)*(u.1-p.1)=(u.2-p.2)*(w.1-p.1) := by
    obtain ⟨z,eq⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp onLine
    rw [← eq]; simp only [AffineMap.lineMap_apply_module,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,smul_eq_mul]; ring
  unfold q54 Erdos101SecantCoordinates.gradient
  field_simp [sub_ne_zero.mpr xu]; nlinarith only [det]

private lemma q95 {F : q1} {d : ℕ} (degree : F.totalDegree ≤ d) (p q : q22)
    (outside : q20 F p ≠ 0) : ∃ Z : Finset ℝ, Z.card ≤ 4*d+1 ∧
    ∀ {a b : ℝ}, q128 F p q a b → a ∈ Z ∨ b=q.1 ∨ q35 F p q a b := by
  classical
  let f := fun s => q3 (q53 F d p q16 q6) s
  let t := gradient q p
  have degreeF (s : ℝ) : (f s).natDegree ≤ 2*d := Polynomial.natDegree_map_le.trans (q58 degree p q26 q13).1
  have lim (s : ℝ) : (f s).roots.toFinset.card ≤ 2*d :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (degreeF s))
  let Z := insert p.1 ((f 0).roots.toFinset ∪ (f t).roots.toFinset)
  have bound : Z.card ≤ 4*d+1 := calc
    _ ≤ ((f 0).roots.toFinset ∪ (f t).roots.toFinset).card+1 := Finset.card_insert_le ..
    _ ≤ ((f 0).roots.toFinset.card+(f t).roots.toFinset.card)+1 := Nat.add_le_add_right (Finset.card_union_le ..) _
    _ ≤ _ := by have a := lim 0; have b := lim t; omega
  refine ⟨Z,bound,?_⟩
  intro a b paired
  by_cases bad : a ∈ Z
  · exact Or.inl bad
  by_cases right : b=q.1
  · exact Or.inr (Or.inl right)
  right; right
  obtain ⟨u,v,w,ua,vb,uf,vf,wf,pu,qv⟩ := paired
  have px : a ≠ p.1 := fun e => bad (e ▸ Finset.mem_insert_self ..)
  have xu : u.1 ≠ p.1 := ua ▸ px
  have xv : v.1 ≠ q.1 := vb ▸ right
  have avoids₀ : (f 0).eval a ≠ 0 := by
    intro h
    exact bad (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (q47 degree p 0 outside)).mpr h))))
  have avoids : (f t).eval a ≠ 0 := by
    intro h
    exact bad (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (q47 degree p t outside)).mpr h))))
  have regular : q27 F a := by
    refine ⟨p.2,?_⟩
    have he := q10 degree p (a,p.2) 0 a q16 q6 (by simp) (by simp [q54])
    exact he ▸ avoids₀
  let s := gradient p u
  have actual := q34 p u xu
  have distinct : s ≠ t := by
    intro eq; apply avoids
    have he := q10 degree p u t a q16 q6 (by simpa using ua.symm) (by
      simpa only [q57,← eq] using actual)
    exact he.trans uf
  exact ⟨u,v,w,s,gradient q v,ua,vb,uf,vf,wf,actual,q84 p u w xu pu,
    q84 q v w xv qv,q34 q v xv,px,regular,distinct⟩

/-- Uniform occupancy for actual shared-pivot secants on any plane curve.
Vertical components and the line joining the centers are counted as strips. -/
theorem q41 {F : q1} {d : ℕ} (degree : F.totalDegree ≤ d) (p q : q22)
    (outside : q20 F p ≠ 0) (outside' : q20 F q ≠ 0) (diffX : p.1 ≠ q.1)
    (X : Finset ℝ) (P : Finset (ℝ × ℝ)) (inside : P ⊆ X ×ˢ X)
    (q36 : ∀ e ∈ P, q128 F p q e.1 e.2) (k : ℕ) :
    (q4 (P.image (q50 X)) k).card ≤ (q7 d+4*d+2)*(X.card/k+1) := by
  classical
  obtain ⟨Z,zsmall,classify⟩ := q95 degree p q outside
  let q97 := P.filter (fun e => q35 F p q e.1 e.2)
  let G := q4 (q97.image (q50 X)) k
  have goodCount : G.card ≤ q7 d*(X.card/k+1) := q81 degree p q outside outside' diffX X q97
    ((Finset.filter_subset ..).trans inside) (fun _ h => (Finset.mem_filter.mp h).2) k
  let side := Finset.range (X.card/k+1)
  let bucket (x : ℝ) := q98 X x/k
  have onSide (x : ℝ) (hx : x∈X) : bucket x ∈ side :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (q30 X hx).le))
  let cols := Z.image bucket
  let leftStrip := cols ×ˢ side
  let rightStrip := side ×ˢ {bucket q.1}
  have cover : q4 (P.image (q50 X)) k ⊆ (G ∪ leftStrip) ∪ rightStrip := by
    intro b hb
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hw
    have ends := Finset.mem_product.mp (inside he)
    rcases classify (q36 e he) with hz | eq | regular
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz,onSide _ ends.2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨onSide _ ends.1,Finset.mem_singleton.mpr (congrArg bucket eq)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he,regular⟩ : e∈q97))))
  have leftCount : leftStrip.card ≤ (4*d+1)*(X.card/k+1) := by
    dsimp only [leftStrip,side]; rw [Finset.card_product,Finset.card_range]
    exact Nat.mul_le_mul_right _ (Finset.card_image_le.trans zsmall)
  have rightCount : rightStrip.card=X.card/k+1 := by simp [rightStrip,side]
  have union := (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_right (Finset.card_union_le G leftStrip) rightStrip.card))
  rw [rightCount] at union
  nlinarith only [union,leftCount,goodCount]

end Erdos101PairedSecants
end

/- One affine coordinate order suffices for every pair of external
centers in a finite plane configuration. The q17 preserves degree and
all the actual secants that are counted. -/

noncomputable section
namespace Erdos101SecantShear

open EuclideanGeometry MvPolynomial Erdos101SecantCoordinates Erdos101PairedSecants Erdos101Parabola Erdos101OrderedGrid
open scoped Classical

def q17 (r : ℝ) (p : ℝ²) : q22 := (p 0+r*p 1,p 1)

theorem q85 (S : Finset ℝ²) : ∃ r : ℝ, (S : Set ℝ²).InjOn (fun p => (q17 r p).1) := by
  classical
  let slope (e : ℝ² × ℝ²) := (e.2 0-e.1 0)/(e.1 1-e.2 1)
  obtain ⟨r,avoid⟩ := Infinite.exists_notMem_finset (S.offDiag.image slope)
  refine ⟨r,?_⟩
  intro a ha b hb eq
  change a 0+r*a 1=b 0+r*b 1 at eq
  by_cases second : a 1=b 1
  · have first : a 0=b 0 := by rw [second] at eq; linarith
    ext i; fin_cases i
    · exact first
    · exact second
  · exfalso; apply avoid
    have ne : a ≠ b := fun e => second (e ▸ rfl)
    refine Finset.mem_image.mpr ⟨(a,b),Finset.mem_offDiag.mpr ⟨ha,hb,ne⟩,?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr second)).mpr
    nlinarith only [eq]

def q48 (F : q1) (r : ℝ) : q1 :=
  ∑ m ∈ F.support, C (F.coeff m)*(X 0 + C (-r)*X 1)^(m 0)*(X 1)^(m 1)

theorem q55 (F : q1) (r : ℝ) : (q48 F r).totalDegree ≤ F.totalDegree := by
  have left : (X 0 + C (-r)*X 1 : q1).totalDegree ≤ 1 := by
    apply (totalDegree_add ..).trans (max_le (by simp) _)
    exact (totalDegree_mul ..).trans (by simp)
  apply totalDegree_finsetSum_le
  intro m hm
  have ex : (m.sum fun _ e => e) = m 0 + m 1 := by rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
  have a := (totalDegree_pow (X 0 + C (-r)*X 1 : q1) (m 0)).trans (Nat.mul_le_mul_left _ left)
  have b := totalDegree_pow (X 1 : q1) (m 1)
  have e := (totalDegree_mul (C (F.coeff m)*(X 0+C (-r)*X 1)^(m 0)) ((X 1)^(m 1))).trans
    (Nat.add_le_add (totalDegree_mul ..) b)
  simp only [totalDegree_C,zero_add,totalDegree_X,Nat.mul_one] at a e
  exact e.trans ((Nat.add_le_add_right a _).trans (ex ▸ le_totalDegree hm))

theorem q5 (F : q1) (r : ℝ) (p : ℝ²) : q20 (q48 F r) (q17 r p) = eval (fun i => p i) F := by
  have expanded := congrArg (eval (fun i => p i)) F.as_sum
  rw [expanded,q20,q48,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  simp only [map_mul,map_add,map_pow,eval_C,eval_X,Matrix.cons_val_zero,Matrix.cons_val_one,
    q17,neg_mul]
  ring

lemma q86 {x y z : ℝ²} (r : ℝ) (onLine : z ∈ line[ℝ,x,y]) : q17 r z ∈ line[ℝ,q17 r x,q17 r y] := by
  obtain ⟨s,hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp onLine
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨s,?_⟩
  rw [← hs]
  ext <;> simp [q17,AffineMap.lineMap_apply_module]
  ring

/-- The curve points x and z have a common curve pivot on the indicated
pair of secants. All witnesses live in the original plane. -/
def q129 (F : q1) (p q x z : ℝ²) : Prop :=
  eval (fun i => x i) F = 0 ∧ eval (fun i => z i) F = 0 ∧
  ∃ w : ℝ², eval (fun i => w i) F = 0 ∧ w ∈ line[ℝ,p,x] ∧ w ∈ line[ℝ,q,z]

def q36 (r : ℝ) (E : Finset (ℝ² × ℝ²)) := E.image (fun e => ((q17 r e.1).1,(q17 r e.2).1))

/-- The common real projection is chosen using S alone. It works for all
curves, all distinct external centers in S, all endpoint q36 and all
choices of q117 size. -/
theorem q42 (S : Finset ℝ²) : ∃ r : ℝ,
    (S : Set ℝ²).InjOn (fun p => (q17 r p).1) ∧ ∀ (F : q1) (d : ℕ), F.totalDegree ≤ d →
    ∀ p∈S, ∀ q∈S, p ≠ q → eval (fun i => p i) F ≠ 0 → eval (fun i => q i) F ≠ 0 →
    ∀ E : Finset (ℝ² × ℝ²), E ⊆ S ×ˢ S → (∀ e∈E, q129 F p q e.1 e.2) → ∀ k : ℕ,
      (q4 ((q36 r E).image (q50 (S.image (fun p => (q17 r p).1)))) k).card ≤
        (q7 d+4*d+2)*(S.card/k+1) := by
  classical
  obtain ⟨r,sep⟩ := q85 S
  refine ⟨r,sep,?_⟩
  intro F d deg p hp q hq ne op oq E inside data k
  let X := S.image (fun p => (q17 r p).1)
  have card : X.card=S.card := Finset.card_image_of_injOn sep
  have subset : q36 r E ⊆ X ×ˢ X := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    have ends := Finset.mem_product.mp (inside he)
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ends.1,Finset.mem_image_of_mem _ ends.2⟩
  rw [← card]
  apply q41 ((q55 F r).trans deg) (q17 r p) (q17 r q)
    ((q5 F r p).trans_ne op) ((q5 F r q).trans_ne oq) (fun h => ne (sep hp hq h)) X _ subset
  intro a ha
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨left,right,w,curve,first,second⟩ := data e he
  exact ⟨q17 r e.1,q17 r e.2,q17 r w,rfl,rfl,(q5 ..).trans left,
    (q5 ..).trans right,(q5 ..).trans curve,q86 r first,q86 r second⟩

end Erdos101SecantShear
end

/- The common coordinate order converts a family of actual paired secants
into a fixed sample of any prescribed size at least 25. The q80 and witnesses below
are stated in the original Euclidean coordinates. -/

noncomputable section
namespace Erdos101SecantFrame

open EuclideanGeometry MvPolynomial Erdos101SecantCoordinates Erdos101SecantShear Erdos101PairedSecants
open Erdos101Parabola Erdos101OrderedGrid Erdos101SecantSamples
open scoped Classical

abbrev q37 := ℝ² × ℝ²

def q114 (F : q1) (e v : q37) : Prop :=
  eval (fun i => v.1 i) F = 0 ∧ eval (fun i => v.2 i) F = 0 ∧ ∃ w : ℝ²,
    eval (fun i => w i) F=0 ∧ w ≠ v.1 ∧ w ≠ v.2 ∧ w ∉ line[ℝ,e.1,e.2] ∧
    w ∈ line[ℝ,e.1,v.1] ∧ w ∈ line[ℝ,e.2,v.2]

private lemma q63 {F : q1} {e v : q37} (h : q114 F e v) : q129 F e.1 e.2 v.1 v.2 := by
  obtain ⟨x,z,w,y,_,_,_,a,b⟩ := h
  exact ⟨x,z,w,y,a,b⟩

private lemma q28 {F : q1} {e v : q37} (h : q114 F e v) : q64 F e.1 e.2 v.1 v.2 := by
  obtain ⟨_,_,w,hit,_,distinct,_,first,second⟩ := h
  have eq : line[ℝ,v.2,w] = line[ℝ,e.2,v.2] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) second distinct.symm
  exact ⟨w,hit,first,eq ▸ left_mem_affineSpan_pair ..⟩

def q112 (W : Finset q37) : Prop :=
  ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, ∃ d ∈ W,
    q2 Prod.fst Prod.snd a b c ∧ q2 Prod.fst Prod.snd a b d ∧
    q2 Prod.fst Prod.snd a c d ∧ q2 Prod.fst Prod.snd b c d

/-- A rich family of paired external-center matchings shares a single
sample of any prescribed size at least 25, including a two-sided q80,
at many distinct first centers. -/
theorem q106 (S : Finset ℝ²) (F : q1) {d : ℕ} (degree : F.totalDegree ≤ d)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (A : Finset q37) (active : A.Nonempty)
    (E : q37 → Finset q37) (centers : ∀ e ∈ A, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2 ∧
      eval (fun i => e.1 i) F ≠ 0 ∧ eval (fun i => e.2 i) F ≠ 0)
    (inside : ∀ e∈A, E e ⊆ S ×ˢ S) (data : ∀ e∈A, ∀ v∈E e, q114 F e v)
    (matching : ∀ e∈A, Set.InjOn Prod.fst (E e : Set q37) ∧ Set.InjOn Prod.snd (E e : Set q37))
    {t k m : ℕ} (sample : 25 ≤ m) (hk : 0 < k) (size : k ≤ S.card) (enough : 4*t*m*(q7 d+4*d+2) ≤ k)
    (space : m ≤ (q82 S.card).card) (rich : ∀ e∈A, S.card ≤ t*(E e).card) :
    ∃ W : Finset q37, ∃ J ⊆ A, W ⊆ S ×ˢ S ∧ W.card=m ∧ q112 W ∧
      Set.InjOn Prod.fst (W : Set q37) ∧ Set.InjOn Prod.snd (W : Set q37) ∧
      (∀ e∈J, W ⊆ E e) ∧ A.card ≤ 8*t*k^(2+2*m)*d^3*(J.image Prod.fst).card*S.card := by
  classical
  obtain ⟨r,inj,box⟩ := q42 S
  let X := S.image (fun p => (q17 r p).1)
  let view (v : q37) := ((q17 r v.1).1,(q17 r v.2).1)
  let key (v : q37) := q50 X (view v)
  let G (e : q37) := (E e).image key
  have xc : X.card=S.card := Finset.card_image_of_injOn inj
  have viewIn {v : q37} (hi : v ∈ S ×ˢ S) : view v ∈ X ×ˢ X := by
    have mem := Finset.mem_product.mp hi
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ mem.1,Finset.mem_image_of_mem _ mem.2⟩
  have unique : Set.InjOn key (↑(S ×ˢ S) : Set q37) := by
    intro u hu v hv eq
    have same := q118 X (viewIn hu) (viewIn hv) eq
    have us := Finset.mem_product.mp hu
    have vs := Finset.mem_product.mp hv
    change ((q17 r u.1).1,(q17 r u.2).1)=((q17 r v.1).1,(q17 r v.2).1) at same
    obtain ⟨a,b⟩ := Prod.mk.inj same
    exact Prod.ext (inj us.1 vs.1 a) (inj us.2 vs.2 b)
  have gd (e : q37) (he : e∈A) : G e ⊆ q82 S.card := by
    intro w hw; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    have vv := Finset.mem_product.mp (viewIn (inside e he hv))
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((q30 X vv.1).trans_le xc.le),
      Finset.mem_range.mpr ((q30 X vv.2).trans_le xc.le)⟩
  have small (e : q37) (he : e∈A) : (q4 (G e) k).card ≤ (q7 d+4*d+2)*(S.card/k+1) := by
    obtain ⟨ps,qs,ne,op,oq⟩ := centers e he
    have bound := box F d degree _ ps _ qs ne op oq (E e) (inside e he) (fun v hv => q63 (data e he v hv)) k
    simpa only [G,key,view,X,q36,Finset.image_image,Function.comp_def] using bound
  have many (e : q37) (he : e∈A) : S.card ≤ t*(G e).card := by
    rw [show (G e).card=(E e).card from Finset.card_image_of_injOn (unique.mono (Finset.coe_subset.mpr (inside e he)))]
    exact rich e he
  obtain ⟨T,_,sz,count⟩ := q69 A G hk size enough space gd small many
  let J := A.filter (fun e => T ⊆ G e)
  have jp : J.Nonempty := by
    by_contra! empty
    have z : J.card=0 := Finset.card_eq_zero.mpr empty
    change A.card ≤ 8*t*k^(2+2*m)*J.card*S.card at count
    rw [z,mul_zero,zero_mul] at count
    exact (not_lt_of_ge count) (Finset.card_pos.mpr active)
  obtain ⟨e₀,h₀⟩ := jp
  have inA := (Finset.mem_filter.mp h₀).1
  let W := (E e₀).filter (fun v => key v ∈ T)
  have sub : W ⊆ E e₀ := Finset.filter_subset ..
  have gridW : W.image key=T := by
    ext w
    constructor
    · rintro hw; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw; exact (Finset.mem_filter.mp hv).2
    · intro hw; obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp ((Finset.mem_filter.mp h₀).2 hw)
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,eq ▸ hw⟩,eq⟩
  have inS := sub.trans (inside e₀ inA)
  have ws : W.card=m := by
    rw [← Finset.card_image_of_injOn (s := W) (unique.mono (Finset.coe_subset.mpr inS)),gridW,sz]
  have common (e : q37) (he : e∈J) : W ⊆ E e := by
    intro v hv
    have hev := Finset.mem_filter.mp he
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp (hev.2 (Finset.mem_filter.mp hv).2)
    exact (unique (inside e hev.1 hu) (inS hv) eq) ▸ hu
  have q80 : q112 W := q45 W S Prod.fst Prod.snd (fun v hv => Finset.mem_product.mp (inS hv))
    cap ((matching e₀ inA).1.mono (Finset.coe_subset.mpr sub)) ((matching e₀ inA).2.mono (Finset.coe_subset.mpr sub)) (sample.trans ws.ge)
  have hasFrame := q80
  obtain ⟨a,ha,b,hb,c,hc,u,hu,abc,_,_,_⟩ := q80
  have q32 := q40 F J Prod.fst Prod.snd a b c abc.2
    (fun e he => (centers e (Finset.mem_filter.mp he).1).2.2.2.1) (fun e he =>
      ⟨q28 (data _ (Finset.mem_filter.mp he).1 _ (common e he ha)),
       q28 (data _ (Finset.mem_filter.mp he).1 _ (common e he hb)),
       q28 (data _ (Finset.mem_filter.mp he).1 _ (common e he hc))⟩)
  refine ⟨W,J,Finset.filter_subset ..,inS,ws,hasFrame,(matching e₀ inA).1.mono (Finset.coe_subset.mpr sub),
    (matching e₀ inA).2.mono (Finset.coe_subset.mpr sub),common,?_⟩
  have total := q32.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left degree 3))
  calc
    _ ≤ 8*t*k^(2+2*m)*J.card*S.card := count
    _ ≤ (8*t*k^(2+2*m))*(d^3*(J.image Prod.fst).card)*S.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ total)
    _ = _ := by ring

end Erdos101SecantFrame
end

/- Selecting distinct curve points on actual four-point lines produces
matchings from each external center. The common q76 on the line of
two centers are removed using the original no-five assumption. -/

noncomputable section
namespace Erdos101SecantPencils

open EuclideanGeometry MvPolynomial Erdos101SecantCoordinates Erdos101SecantFrame
open scoped Classical

def Row (S : Finset ℝ²) (F : q1) (p : ℝ²) (D : Finset ℝ²) (c : ℝ² → ℝ²) : Prop :=
  D ⊆ S ∧ Set.InjOn c D ∧ ∀ w∈D, c w ∈ S ∧ eval (fun i => w i) F=0 ∧
    eval (fun i => c w i) F=0 ∧ w ≠ c w ∧ w ∈ line[ℝ,p,c w] ∧
    line[ℝ,p,c w] ∈ linesWithPointsFor 4 (S : Set ℝ²)

/-- The pivot and its companion both identify the original four-point line. -/
theorem q107 (S : Finset ℝ²) (F : q1) (p : ℝ²) (outside : eval (fun i => p i) F ≠ 0)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (lines : ∀ L∈A, p∈L ∧ L∈linesWithPointsFor 4 (S : Set ℝ²) ∧
      2 ≤ (S.filter (fun x => x∈L ∧ eval (fun i => x i) F=0)).card) :
    ∃ D : Finset ℝ², ∃ c : ℝ² → ℝ², D.card=A.card ∧ Row S F p D c := by
  classical
  have endpoints (L : A) : ∃ w∈S, ∃ u∈S, eval (fun i => w i) F=0 ∧ eval (fun i => u i) F=0 ∧
      w ≠ u ∧ w ∈ L.val ∧ u ∈ L.val := by
    obtain ⟨w,hw,u,hu,ne⟩ := Finset.one_lt_card.mp (lines L L.property).2.2
    obtain ⟨sw,lw,fw⟩ := Finset.mem_filter.mp hw
    obtain ⟨su,lu,fu⟩ := Finset.mem_filter.mp hu
    exact ⟨w,sw,u,su,fw,fu,ne,lw,lu⟩
  choose w ws u us fw fu distinct wl ul using endpoints
  have identify (L : A) {x : ℝ²} (mem : x∈L.val) (zero : eval (fun i => x i) F=0) : line[ℝ,p,x]=L.val := by
    obtain ⟨pl,four,_⟩ := lines L L.property
    have ne : p ≠ x := by rintro rfl; exact outside zero
    obtain ⟨⟨a,_,b,_,_,eq⟩,_⟩ := four
    rw [← eq] at pl mem ⊢
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne pl mem ne
  have wi : Function.Injective w := fun L M eq => Subtype.ext <| (identify L (wl L) (fw L)).symm.trans
    ((congrArg (fun x => line[ℝ,p,x]) eq).trans (identify M (wl M) (fw M)))
  have ui : Function.Injective u := fun L M eq => Subtype.ext <| (identify L (ul L) (fu L)).symm.trans
    ((congrArg (fun x => line[ℝ,p,x]) eq).trans (identify M (ul M) (fu M)))
  let D := A.attach.image w
  let c := Function.extend w u (fun _ => p)
  have cv (L : A) : c (w L)=u L := wi.extend_apply ..
  refine ⟨D,c,(Finset.card_image_of_injective _ wi).trans Finset.card_attach,?_,?_,?_⟩
  · intro v hv; obtain ⟨L,_,rfl⟩ := Finset.mem_image.mp hv; exact ws L
  · intro a ha b hb eq
    obtain ⟨L,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨M,_,rfl⟩ := Finset.mem_image.mp hb
    rw [cv,cv] at eq; exact congrArg w (ui eq)
  · intro v hv; obtain ⟨L,_,rfl⟩ := Finset.mem_image.mp hv
    rw [cv,identify L (ul L) (fu L)]
    exact ⟨us L,fw L,fu L,distinct L,wl L,(lines L L.property).2.1⟩

def q76 (e : q37) (D : ℝ² → Finset ℝ²) := (D e.1 ∩ D e.2).filter (fun w => w ∉ line[ℝ,e.1,e.2])
def q116 (e : q37) (D : ℝ² → Finset ℝ²) (c : ℝ² → ℝ² → ℝ²) :=
  (q76 e D).image (fun w => (c e.1 w,c e.2 w))

/-- Both secants are genuine four-point lines, with a common pivot in the
original configuration away from the line joining the centers. -/
def q96 (S : Finset ℝ²) (F : q1) (e v : q37) : Prop :=
  eval (fun i => v.1 i) F=0 ∧ eval (fun i => v.2 i) F=0 ∧
  ∃ w∈S, eval (fun i => w i) F=0 ∧ w ≠ v.1 ∧ w ≠ v.2 ∧ w ∉ line[ℝ,e.1,e.2] ∧
    w ∈ line[ℝ,e.1,v.1] ∧ w ∈ line[ℝ,e.2,v.2] ∧
    line[ℝ,e.1,v.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ,e.2,v.2] ∈ linesWithPointsFor 4 (S : Set ℝ²)

lemma q77 {S F e v} (h : q96 S F e v) : q114 F e v := by
  obtain ⟨af,bf,w,_,wf,wa,wb,off,onP,onQ,_,_⟩ := h
  exact ⟨af,bf,w,wf,wa,wb,off,onP,onQ⟩

lemma q78 {e : q37} {S : Finset ℝ²} {F : q1} {D : ℝ² → Finset ℝ²} {c : ℝ² → ℝ² → ℝ²}
    (p : Row S F e.1 (D e.1) (c e.1)) (q : Row S F e.2 (D e.2) (c e.2)) :
    let E := q116 e D c
    E.card=(q76 e D).card ∧ E ⊆ S ×ˢ S ∧ (∀ v∈E, q96 S F e v) ∧
      Set.InjOn Prod.fst (E : Set q37) ∧ Set.InjOn Prod.snd (E : Set q37) := by
  classical
  let z (w : ℝ²) := (c e.1 w,c e.2 w)
  have both {w} (h : w ∈ q76 e D) := Finset.mem_inter.mp (Finset.mem_filter.mp h).1
  have inj : Set.InjOn z (q76 e D) := fun _ ha _ hb eq => p.2.1 (both ha).1 (both hb).1 (congrArg Prod.fst eq)
  refine ⟨Finset.card_image_of_injOn inj,?_,?_,?_,?_⟩
  · intro v hv; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_product.mpr ⟨(p.2.2 w (both hw).1).1,(q.2.2 w (both hw).2).1⟩
  · intro v hv; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨_,wf,af,wa,pa,fp⟩ := p.2.2 w (both hw).1
    obtain ⟨_,_,bf,wb,qb,fq⟩ := q.2.2 w (both hw).2
    exact ⟨af,bf,w,p.1 (both hw).1,wf,wa,wb,(Finset.mem_filter.mp hw).2,pa,qb,fp,fq⟩
  · intro a ha b hb eq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    exact congrArg z (p.2.1 (both hi).1 (both hj).1 eq)
  · intro a ha b hb eq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    exact congrArg z (q.2.1 (both hi).2 (both hj).2 eq)

private lemma q127 (S : Finset ℝ²) (cap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨U,hs,hn⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply cap (U : Set ℝ²) (Finset.coe_subset.mpr (hs.trans (Finset.filter_subset ..))) U.finite_toSet (by simpa using hn)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b -ᵥ a,?_⟩
  intro p hp
  obtain ⟨u,hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hs hp)).2
  exact ⟨u,hu.symm⟩

lemma q59 {S : Finset ℝ²} (cap : NonCollinearFor 5 (S : Set ℝ²)) (e : q37) (D : ℝ² → Finset ℝ²)
    (sub : D e.1 ⊆ S) : (D e.1 ∩ D e.2).card ≤ (q76 e D).card+4 := by
  classical
  let U := D e.1 ∩ D e.2
  let L := line[ℝ,e.1,e.2]
  have incl : U.filter (fun w => w∈L) ⊆ S.filter (fun w => w∈L) := by
    intro w hw; obtain ⟨mem,onLine⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨sub (Finset.mem_inter.mp mem).1,onLine⟩
  have atMost := (Finset.card_le_card incl).trans (q127 S cap e.1 e.2)
  have sum := Finset.card_filter_add_card_filter_not (s := U) (fun w => w∈L)
  change U.card ≤ (U.filter (fun w => w∉L)).card+4
  omega

end Erdos101SecantPencils
end

/- A fixed matching of curve secants is shared by a positive fraction of
the external centers in the hypotheses of the curve-capture step. -/

noncomputable section
namespace Erdos101RichSecantSamples

open EuclideanGeometry MvPolynomial Erdos101SecantCoordinates Erdos101SecantShear
open Erdos101PairedSecants Erdos101SecantFrame Erdos101SecantPencils Erdos101Parabola Erdos101OrderedGrid
open scoped Classical

/-- Every center in U has a distinct partner in T that realizes every pair
in the same matching W on actual four-point lines. -/
def q126 (S T U : Finset ℝ²) (F : q1) (W : Finset q37) (m : ℕ) : Prop :=
  U ⊆ T ∧ W ⊆ S ×ˢ S ∧ W.card=m ∧ q112 W ∧ Set.InjOn Prod.fst (W : Set q37) ∧
  Set.InjOn Prod.snd (W : Set q37) ∧ ∀ p∈U, ∃ q∈T, p ≠ q ∧ ∀ v∈W, q96 S F (p,q) v

private theorem q113 {d s m : ℕ} (hs : 0 < s) (largeSample : 25 ≤ m) :
    ∃ C : ℕ, 0 < C ∧ ∃ N : ℕ, ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S →
    NonCollinearFor 5 (S : Set ℝ²) → ∀ F : q1, F.totalDegree ≤ d →
    (∀ p∈T, eval (fun i => p i) F ≠ 0) → S.card ≤ s*T.card →
    ∀ (D : ℝ² → Finset ℝ²) (c : ℝ² → ℝ² → ℝ²),
      (∀ p∈T, Row S F p (D p) (c p) ∧ S.card ≤ s*(D p).card) →
      ∃ W U, q126 S T U F W m ∧ S.card ≤ C*U.card := by
  classical
  let t := 2*s^4
  have ht : 0 < t := by dsimp [t]; positivity
  let b := q7 d+4*d+2
  have hb : 0 < b := by dsimp [b]; omega
  let k := 4*(2*t)*m*b
  have hm : 0 < m := by omega
  have hk : 0 < k := by dsimp [k]; positivity
  let L := 8*(2*t)*k^(2+2*m)*d^3
  refine ⟨t*(1+L),Nat.mul_pos ht (by omega),max (max k m) (8*t+1),?_⟩
  intro S T size sub cap F degree outside dense D c rows
  let n := S.card
  have hkN : k ≤ n := (le_max_left k m).trans ((le_max_left ..).trans size)
  have hmN : m ≤ n := (le_max_right k m).trans ((le_max_left ..).trans size)
  have cut : 8*t+1 ≤ n := (le_max_right ..).trans size
  have pos : 0 < n := by omega
  obtain ⟨r,sep⟩ := q85 S
  let h (p : ℝ²) := (q17 r p).1
  let X := S.image h
  let Y (p : ℝ²) := (D p).image h
  have inside (p : ℝ²) (hp : p∈T) : D p ⊆ S := (rows p hp).1.1
  have xc : X.card=n := Finset.card_image_of_injOn sep
  have yc (p : ℝ²) (hp : p∈T) : (Y p).card=(D p).card :=
    Finset.card_image_of_injOn (sep.mono (Finset.coe_subset.mpr (inside p hp)))
  have common (p q : ℝ²) (hp : p∈T) (hq : q∈T) : (Y p ∩ Y q).card=(D p ∩ D q).card := by
    have both := Finset.union_subset (inside p hp) (inside q hq)
    have overlap := Finset.image_inter_of_injOn (D p) (D q) (sep.mono (by simpa using (Finset.coe_subset.mpr both)))
    change ((D p).image h ∩ (D q).image h).card=_
    rw [← overlap]
    exact Finset.card_image_of_injOn (sep.mono (Finset.coe_subset.mpr (Finset.inter_subset_left.trans (inside p hp))))
  let A := q68 T Y n t
  have density {K : ℕ} (few : A.card ≤ K*n) : n ≤ t*(1+K) :=
    q88 T X Y pos xc.le (Finset.card_le_card sub) (fun p hp => Finset.image_subset_image (inside p hp))
      dense (fun p hp => (yc p hp).symm ▸ (rows p hp).2) few
  have active : A.Nonempty := by
    by_contra! empty
    have zero : A.card=0 := Finset.card_eq_zero.mpr empty
    have hn := density (K := 0) (by simp [zero])
    simp at hn; omega
  have ends (e : q37) (he : e∈A) := Finset.mem_product.mp (Finset.mem_filter.mp he).1
  have ne (e : q37) (he : e∈A) : e.1 ≠ e.2 := (Finset.mem_filter.mp he).2.1
  let E (e : q37) := q116 e D c
  have points (e : q37) (he : e∈A) := q78 (rows _ (ends e he).1).1 (rows _ (ends e he).2).1
  have rich (e : q37) (he : e∈A) : n ≤ (2*t)*(E e).card := by
    obtain ⟨hp,hq⟩ := ends e he
    have first : n ≤ t*(Y e.1 ∩ Y e.2).card := (Finset.mem_filter.mp he).2.2
    rw [common _ _ hp hq] at first
    have loss := Nat.mul_le_mul_left t (q59 cap e D (inside _ hp))
    have count : (E e).card=(q76 e D).card := (points e he).1
    rw [count]
    nlinarith only [first,loss,cut]
  have space : m ≤ (q82 n).card := by
    simp only [q82,Finset.card_product,Finset.card_range]
    exact hmN.trans (Nat.le_mul_of_pos_right _ pos)
  obtain ⟨W,J,JA,subW,count,q80,first,last,shared,bound⟩ := q106 S F degree cap A active E
    (fun e he => ⟨sub (ends e he).1,sub (ends e he).2,ne e he,outside _ (ends e he).1,outside _ (ends e he).2⟩)
    (fun e he => (points e he).2.1) (fun e he v hv => q77 ((points e he).2.2.1 v hv))
    (fun e he => (points e he).2.2.2) largeSample hk hkN le_rfl space rich
  let U := J.image Prod.fst
  have upper : n ≤ t*(1+L*U.card) := density bound
  have upos : 0 < U.card := by
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero] at upper
    simp at upper; omega
  refine ⟨W,U,⟨?_,subW,count,q80,first,last,?_⟩,?_⟩
  · intro p hp; obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    exact (ends e (JA he)).1
  · intro p hp; obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨e.2,(ends e (JA he)).2,ne e (JA he),fun v hv => (points e (JA he)).2.2.1 v (shared e he hv)⟩
  · exact upper.trans (by
      calc
        t*(1+L*U.card) ≤ t*(U.card+L*U.card) := Nat.mul_le_mul_left _ (Nat.add_le_add_right upos _)
        _ = t*(1+L)*U.card := by ring)

/-- For each fixed degree, positive density, and prescribed sample size
at least 25, linearly many distinct external centers admit the same
two-sided endpoint q80 and every other pair in the sample. -/
theorem sample_from_four_lines (d m : ℕ) (largeSample : 25 ≤ m) (τ : ℝ) (positive : 0 < τ) :
    ∃ C : ℕ, 0 < C ∧ ∃ N : ℕ, ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S →
    NonCollinearFor 5 (S : Set ℝ²) → ∀ F : q1, F.totalDegree ≤ d →
    (∀ p∈T, eval (fun i => p i) F ≠ 0) → τ*S.card ≤ T.card →
    (∀ p∈T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ*S.card ≤ A.card ∧
      ∀ L∈A, p∈L ∧ L∈linesWithPointsFor 4 (S : Set ℝ²) ∧
        2 ≤ (S.filter (fun x => x∈L ∧ eval (fun i => x i) F=0)).card) →
    ∃ W U, q126 S T U F W m ∧ S.card ≤ C*U.card := by
  classical
  obtain ⟨s,hs⟩ := exists_nat_gt (1/τ)
  have sp : 0 < s := by exact_mod_cast (lt_trans (one_div_pos.mpr positive) hs)
  have q111 : 1 ≤ (s : ℝ)*τ := (div_le_iff₀ positive).mp hs.le
  have natbound {n a : ℕ} (h : τ*n ≤ a) : n ≤ s*a := by
    exact_mod_cast (show (n : ℝ) ≤ (s : ℝ)*a from calc
      (n : ℝ) = 1*n := by ring
      _ ≤ ((s : ℝ)*τ)*n := mul_le_mul_of_nonneg_right q111 (Nat.cast_nonneg n)
      _ = (s : ℝ)*(τ*n) := mul_assoc ..
      _ ≤ _ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg s))
  obtain ⟨C,cp,N,result⟩ := q113 (d := d) sp largeSample
  refine ⟨C,cp,N,?_⟩
  intro S T sn sub cap F deg outside many rich
  have chooseRow (p : ℝ²) (hp : p∈T) : ∃ D : Finset ℝ², ∃ c : ℝ² → ℝ²,
      Row S F p D c ∧ S.card ≤ s*D.card := by
    obtain ⟨A,amount,valid⟩ := rich p hp
    obtain ⟨D,c,sz,row⟩ := q107 S F p (outside p hp) A valid
    exact ⟨D,c,row,sz ▸ natbound amount⟩
  choose! D c rows using chooseRow
  exact result S T sn sub cap F deg outside (natbound many) D c rows

end Erdos101RichSecantSamples
end

namespace Erdos101ParentStep

theorem parent_H1 : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1.H1 := by
  intro d m hm τ hτ
  obtain ⟨C, hC, N, extract⟩ :=
    Erdos101RichSecantSamples.sample_from_four_lines d m hm τ hτ
  refine ⟨C, hC, N, ?_⟩
  intro S T hn hT cap F deg outside dense rich
  obtain ⟨W, U, pattern, many⟩ := extract S T hn hT cap F deg outside dense rich
  obtain ⟨sub, endpoints, size, _, fst, snd, partners⟩ := pattern
  exact ⟨W, U, sub, many, endpoints, size, fst, snd, partners⟩

end Erdos101ParentStep

theorem Erdos101AncestorStep.ancestor_H1 : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro d m hm τ hτ
  obtain ⟨C, hC, N, h⟩ := Erdos101ParentStep.parent_H1 d m hm τ hτ
  refine ⟨C, hC, N, ?_⟩
  intro S T hn hT cap Q _ _ deg outside dense rich
  exact h S T hn hT cap Q deg outside dense rich

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro d m hm τ hτ
  obtain ⟨C, hC, N, h⟩ := Erdos101AncestorStep.ancestor_H1 d m hm τ hτ
  refine ⟨C, hC, N, ?_⟩
  intro S T hn hT cap Q hQ hQ2 deg outside dense rich
  refine h S T hn hT cap Q hQ hQ2 deg outside dense ?_
  intro p hp
  obtain ⟨A, hA, hL⟩ := rich p hp
  exact ⟨A, hA, fun L hL' => ⟨(hL L hL').1, (hL L hL').2.1, (hL L hL').2.2.2⟩⟩
