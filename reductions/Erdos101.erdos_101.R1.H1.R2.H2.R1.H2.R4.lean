import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1

/-!
Restrict the inverse curve problem to four separated vertical strips. Mark the
four points on each line by their original colors. Their first coordinates
fall in consecutive rank blocks with at most four points per rank. A line with
two marks in one block can be charged to that pair. Among the remaining lines
a positive-density family shares one ordered tuple of four distinct blocks.
The theorem `OMA.RainbowSlabs.separated` below proves the extraction step
with output density η/(2K⁴) for any chosen integer K greater than 16/η.
-/
namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- Extract positive-density lines with the four named slots strictly separated
in the first coordinate, uniformly across the whole subfamily. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
      (pt : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²), N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) → η * (S.card : ℝ)^2 ≤ B.card →
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ L ∈ B, Function.Injective (pt L)) →
      (∀ L ∈ B, ∀ i, pt L i ∈ S ∧ pt L i ∈ L) →
      ∃ D ⊆ B, δ * (S.card : ℝ)^2 ≤ D.card ∧ ∀ i j, i ≠ j →
        (∀ L ∈ D, ∀ M ∈ D, pt L i 0 < pt M j 0) ∨
        (∀ L ∈ D, ∀ M ∈ D, pt L j 0 < pt M i 0)

/-- The inverse problem with four separated slots and only slot zero marked for
capture. Individual color-size assumptions are redundant at positive line density. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (S A : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²))
      (pt : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²), N ≤ S.card → A ⊆ S →
      NonCollinearFor 5 (S : Set ℝ²) → δ * (S.card : ℝ)^2 ≤ D.card →
      (∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ L ∈ D, ∀ i, pt L i ∈ S ∧ pt L i ∈ L) → (∀ L ∈ D, pt L 0 ∈ A) →
      (∀ i j, i ≠ j → (∀ L ∈ D, ∀ M ∈ D, pt L i 0 < pt M j 0) ∨
        (∀ L ∈ D, ∀ M ∈ D, pt L j 0 < pt M i 0)) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * S.card ≤ (A.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1.H2 := by
  intro extract capture η hη
  obtain ⟨δ,hδ,N,hex⟩ := extract η hη
  obtain ⟨d,c,hc,M,hcap⟩ := capture δ hδ
  refine ⟨d,c,hc,max N M,?_⟩
  intro S W0 W1 W2 W3 hN h0 h1 h2 h3 h01 h02 h03 h12 h13 h23 hnc _ _ _ _
    B hB hL _
  let W : Fin 4 → Finset ℝ² := ![W0,W1,W2,W3]
  have hw (i : Fin 4) : W i ⊆ S := by fin_cases i <;> assumption
  have hd (i j : Fin 4) (hj : i ≠ j) : Disjoint (W i) (W j) := by
    fin_cases i <;> fin_cases j <;> first | exact (hj rfl).elim | assumption |
      exact Disjoint.symm (by assumption)
  have marks (L) (hl : L ∈ B) (i : Fin 4) : ∃ p ∈ W i, p ∈ L := by
    obtain ⟨_,h0',h1',h2',h3'⟩ := hL L hl
    have h : ((W i).filter (fun p => p ∈ L)).card = 1 := by
      fin_cases i <;> assumption
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (h.symm ▸ Nat.zero_lt_one :
      0 < ((W i).filter (fun p => p ∈ L)).card)
    exact ⟨p,mem_filter.mp hp⟩
  let pt (L) (i) := if hl : L ∈ B then (marks L hl i).choose else 0
  have hm L (hl : L ∈ B) i : pt L i ∈ W i ∧ pt L i ∈ L := by
    simpa only [pt,dif_pos hl] using (marks L hl i).choose_spec
  have hi L (hl : L ∈ B) : Function.Injective (pt L) := by
    intro i j he
    by_contra hj
    exact Finset.disjoint_left.mp (hd i j hj) (hm L hl i).1 (he ▸ (hm L hl j).1)
  have hh L (hl : L ∈ B) i : pt L i ∈ S ∧ pt L i ∈ L :=
    ⟨hw i (hm L hl i).1,(hm L hl i).2⟩
  obtain ⟨D,hDB,hD,hs⟩ := hex S B pt ((le_max_left _ _).trans hN) hnc hB
    (fun L hl => (hL L hl).1) hi hh
  exact hcap S W0 D pt ((le_max_right _ _).trans hN) h0 hnc hD
    (fun L hl => (hL L (hDB hl)).1) (fun L hl => hh L (hDB hl))
    (fun L hl => (hm L (hDB hl) 0).1) hs

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4

open Finset
open scoped Classical

namespace OMA.RainbowSlabs

/-- A line whose marked points repeat a cell is determined by two points from
that cell.  Among the surviving lines choose a largest ordered signature. -/
theorem extract {P L C : Type*} [DecidableEq P] [DecidableEq L] [Fintype C]
    [DecidableEq C] (S : Finset P) (B : Finset L) (pt : L → Fin 4 → P)
    (cell : P → C) (join : P → P → L) (b : ℕ)
    (hpt : ∀ l ∈ B, ∀ i, pt l i ∈ S)
    (hjoin : ∀ l ∈ B, ∀ i j, i ≠ j → join (pt l i) (pt l j) = l)
    (hsize : ∀ x ∈ S, (S.filter (fun y => cell x = cell y)).card ≤ b)
    (hdense : S.card * b < B.card) :
    ∃ (σ : Fin 4 → C) (D : Finset L), Function.Injective σ ∧ D ⊆ B ∧
      (∀ l ∈ D, ∀ i, cell (pt l i) = σ i) ∧
      B.card ≤ S.card * b + Fintype.card C ^ 4 * D.card := by
  classical
  let sig (l : L) (i : Fin 4) := cell (pt l i)
  let R := B.filter (fun l => Function.Injective (sig l))
  let bad := B.filter (fun l => ¬Function.Injective (sig l))
  let hits (x : P) := (S.filter (fun y => cell x = cell y)).image (join x)
  have hbad : bad ⊆ S.biUnion hits := by
    intro l hl
    obtain ⟨hl,hn⟩ := mem_filter.mp hl
    simp only [Function.Injective, not_forall] at hn
    obtain ⟨i,j,he,hn⟩ := hn
    exact mem_biUnion.mpr ⟨pt l i, hpt l hl i, mem_image.mpr
      ⟨pt l j, mem_filter.mpr ⟨hpt l hl j, he⟩, hjoin l hl i j hn⟩⟩
  have lost : bad.card ≤ S.card * b := calc
    _ ≤ _ := card_le_card hbad
    _ ≤ ∑ x ∈ S, (hits x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ S, b := sum_le_sum fun x hx => card_image_le.trans (hsize x hx)
    _ = _ := by simp
  have hpart : R.card + bad.card = B.card := card_filter_add_card_filter_not _
  have hR : R.Nonempty := card_pos.mp (by omega)
  let T := R.image sig
  let D (v : Fin 4 → C) := R.filter (fun l => sig l = v)
  obtain ⟨σ,hσ,hmax⟩ := exists_max_image T (fun v => (D v).card) (hR.image sig)
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hσ
  refine ⟨sig l, D (sig l), (mem_filter.mp hl).2,
    (filter_subset _ _).trans (filter_subset _ _), ?_, ?_⟩
  · intro x hx i
    exact congrFun (mem_filter.mp hx).2 i
  · have bound : R.card ≤ Fintype.card C ^ 4 * (D (sig l)).card := calc
      _ = (R.filter fun x => sig x ∈ T).card := by
        rw [filter_eq_self.mpr fun x hx => mem_image_of_mem _ hx]
      _ = ∑ v ∈ T, (D v).card := (sum_card_fiberwise_eq_card_filter R T sig).symm
      _ ≤ ∑ _v ∈ T, (D (sig l)).card := sum_le_sum fun v hv => hmax v hv
      _ = T.card * (D (sig l)).card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using card_le_univ T)
    omega

/- Divide the sorted list of distinct coordinate values into consecutive
blocks. An interval of b ranks accounts for at most b·h points. -/
theorem coordinate_cells {P X : Type*} [DecidableEq P] [LinearOrder X]
    (S : Finset P) (coord : P → X) (cap b K : ℕ) (hb : 0 < b)
    (hK : S.card < K*b)
    (hcap : ∀ x, (S.filter (fun p => coord p = x)).card ≤ cap) :
    ∃ cell : P → Fin K,
      (∀ p ∈ S, ∀ q ∈ S, cell p < cell q → coord p < coord q) ∧
      (∀ p ∈ S, (S.filter (fun q => cell p = cell q)).card ≤ b*cap) := by
  classical
  let V := S.image coord
  let rank (p : P) := if hp : coord p ∈ V then
    ((V.orderIsoOfFin rfl).symm ⟨coord p,hp⟩).val else 0
  have hpos : 0 < K := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) hK)
  have hrank (p : P) : rank p < K*b := by
    dsimp [rank]
    split
    · exact lt_trans (lt_of_lt_of_le (Fin.isLt _) (card_image_le (f := coord) (s := S))) hK
    · exact lt_of_le_of_lt (Nat.zero_le _) hK
  let cell (p : P) : Fin K := ⟨rank p / b, (Nat.div_lt_iff_lt_mul hb).mpr (hrank p)⟩
  have hr (p : P) (hp : p ∈ S) :
      rank p = ((V.orderIsoOfFin rfl).symm ⟨coord p,mem_image_of_mem _ hp⟩).val :=
    dif_pos (mem_image_of_mem _ hp)
  refine ⟨cell, ?_, ?_⟩
  · intro p hp q hq he
    have hrlt : rank p < rank q := by
      by_contra! hn
      exact he.not_ge (Nat.div_le_div_right hn)
    rw [hr p hp,hr q hq] at hrlt
    exact (V.orderIsoOfFin rfl).symm.strictMono.lt_iff_lt.mp hrlt
  · intro p hp
    let u := rank p / b
    let A := S.filter (fun q => cell p = cell q)
    let T := Ico (u*b) ((u+1)*b)
    have ht (q : P) (hq : q ∈ A) : rank q ∈ T := by
      have h : u = rank q / b := congrArg Fin.val (mem_filter.mp hq).2
      exact mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hb).mp h.le,
        (Nat.div_lt_iff_lt_mul hb).mp (by omega)⟩
    have hf (v : ℕ) : (A.filter (fun q => rank q = v)).card ≤ cap := by
      by_cases h : (A.filter (fun q => rank q = v)).Nonempty
      · obtain ⟨x,hx⟩ := h
        obtain ⟨hx,hrx⟩ := mem_filter.mp hx
        have hxS := (mem_filter.mp hx).1
        apply (card_le_card ?_).trans (hcap (coord x))
        intro y hy
        obtain ⟨hy,hry⟩ := mem_filter.mp hy
        have hyS := (mem_filter.mp hy).1
        refine mem_filter.mpr ⟨hyS, ?_⟩
        have he := hry.trans hrx.symm
        rw [hr y hyS, hr x hxS] at he
        exact congrArg Subtype.val ((V.orderIsoOfFin rfl).symm.injective (Fin.ext he))
      · simp [not_nonempty_iff_eq_empty.mp h]
    change A.card ≤ b*cap
    calc
      _ = (A.filter fun q => rank q ∈ T).card := by rw [filter_eq_self.mpr ht]
      _ = ∑ v ∈ T, (A.filter fun q => rank q = v).card :=
        (sum_card_fiberwise_eq_card_filter A T rank).symm
      _ ≤ ∑ _v ∈ T, cap := sum_le_sum fun v _ => hf v
      _ = b*cap := by simp [T, Nat.add_mul]

end OMA.RainbowSlabs

namespace OMA.RainbowSlabs

open EuclideanGeometry Finset
open scoped Classical

/-- The vertical-fiber argument also appears in the merged R7.H2.R1 reduction. -/
private lemma vertical_cap (S : Finset ℝ²) (hS : NonCollinearFor 5 (S : Set ℝ²)) (x : ℝ) :
    (S.filter (fun p => p 0 = x)).card ≤ 4 := by
  by_contra! h
  obtain ⟨Z,hZ,hn⟩ := exists_subset_card_eq (by omega : 5 ≤ (S.filter (fun p => p 0 = x)).card)
  apply hS (Z : Set ℝ²) (coe_subset.mpr (hZ.trans (filter_subset _ _))) Z.finite_toSet
    (by simpa using hn)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨x • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²), EuclideanSpace.single 1 (1 : ℝ), ?_⟩
  intro p hp
  have hx := (mem_filter.mp (hZ hp)).2
  refine ⟨p 1, ?_⟩
  ext i
  fin_cases i <;> simp [hx]

theorem separated :
    OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4.H1 := by
  intro η hη
  obtain ⟨K,hK⟩ := exists_nat_gt (16 / η)
  have hcoef : (16 : ℝ) < (K : ℝ)*η := (div_lt_iff₀ hη).mp hK
  have hK' : 0 < K := by
    by_contra! h
    norm_num [Nat.eq_zero_of_le_zero h] at hcoef
  have hk : (0 : ℝ) < K := by exact_mod_cast hK'
  refine ⟨η / (2*(K:ℝ)^4), by positivity, K, ?_⟩
  intro S B pt hN hnc hB hL hi hp
  let n := S.card
  let b := n / K + 1
  have hn : 0 < n := hK'.trans_le hN
  have hb : 0 < b := Nat.succ_pos _
  have hupper : n < K*b := (Nat.div_lt_iff_lt_mul hK').mp (Nat.lt_succ_self _)
    |> fun h => by simpa [b,Nat.mul_comm] using h
  have hkb : K*b ≤ 2*n := by
    have h1 := Nat.div_mul_le_self n K
    dsimp [b]
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm K]
    omega
  obtain ⟨cell,hord,hsize⟩ := coordinate_cells S (fun p => p 0) 4 b K hb hupper (vertical_cap S hnc)
  have hbn : (4:ℝ)*b ≤ η*n/2 := by
    have hkb' : (K:ℝ)*b ≤ 2*(n:ℝ) := by exact_mod_cast hkb
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    apply le_of_mul_le_mul_left (a := (K:ℝ)) _ hk
    nlinarith [mul_lt_mul_of_pos_right hcoef hn']
  have hlost : (n:ℝ)*(b*4) ≤ η*(n:ℝ)^2/2 := by
    nlinarith [mul_le_mul_of_nonneg_left hbn (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hd : S.card*(b*4) < B.card := by
    have hpos : (0:ℝ) < η*(n:ℝ)^2 := by positivity
    change η*(n:ℝ)^2 ≤ _ at hB
    exact_mod_cast (show (n:ℝ)*(b*4) < B.card by linarith)
  obtain ⟨σ,D,hinj,hD,hs,ht⟩ := extract S B pt cell (fun p q => line[ℝ,p,q]) (b*4)
    (fun L hl i => (hp L hl i).1)
    (fun L hl i j hij => OMA.R_Erdos101_erdos_101_R1.line_through (hL L hl)
      (hp L hl i).2 (hp L hl j).2 ((hi L hl).ne hij)) hsize hd
  refine ⟨D,hD,?_,?_⟩
  · simp only [Fintype.card_fin] at ht
    have hh : (B.card:ℝ) ≤ (n:ℝ)*(b*4)+(K:ℝ)^4*D.card := by exact_mod_cast ht
    change η*(n:ℝ)^2 ≤ _ at hB
    change η / (2*(K:ℝ)^4) * (n:ℝ)^2 ≤ _
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · intro i j hij
    rcases lt_or_gt_of_ne (hinj.ne hij) with h | h
    · left
      intro L hL M hM
      exact hord _ (hp L (hD hL) i).1 _ (hp M (hD hM) j).1 (by simpa only [hs L hL,hs M hM])
    · right
      intro L hL M hM
      exact hord _ (hp L (hD hL) j).1 _ (hp M (hD hM) i).1 (by simpa only [hs L hL,hs M hM])

end OMA.RainbowSlabs
