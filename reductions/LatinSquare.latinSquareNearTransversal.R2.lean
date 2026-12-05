import FormalConjectures.Paper.LatinSquare
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

/-! Stability under editing cells. A family of partial transversals in a
template square bounds the number of edits that any counterexample must
make to that template. Cells used in multiple members are counted with
multiplicity. -/
namespace OMA.R_LatinSquare_latinSquareNearTransversal_R2

open Finset
open scoped BigOperators

private abbrev Cell (n : ℕ) := Fin n × Fin n

private def edits {n : ℕ} (L T : LatinSquare n) : Finset (Cell n) :=
  univ.filter fun x => L.mat x.1 x.2 ≠ T.mat x.1 x.2

private def independent {n : ℕ} (T : LatinSquare n) (s : Finset (Cell n)) : Prop :=
  Function.Injective (fun x : s => x.val.1) ∧
  Function.Injective (fun x : s => x.val.2) ∧
  Function.Injective (fun x : s => T.mat x.val.1 x.val.2)

private def family {n : ℕ} (T : LatinSquare n) (B k cap : ℕ) : Prop :=
  ∃ s : Fin B → Finset (Cell n),
    (∀ b, (s b).card = k ∧ independent T (s b)) ∧
    ∀ x, (∑ b : Fin B, if x ∈ s b then 1 else 0) ≤ cap

private def groupBased {n : ℕ} (T : LatinSquare n) : Prop :=
  ∃ (G : Type) (_ : Group G) (f g h : Fin n ≃ G),
    ∀ i j, h (T.mat i j) = f i * g j

private theorem keep_good {n : ℕ} (L T : LatinSquare n) (s : Finset (Cell n))
    (hs : independent T s) (hn : n-1 ≤ (s \ edits L T).card) :
    ∃ ρ σ, IsNearTransversal L ρ σ := by
  classical
  let good := s \ edits L T
  have hc : Fintype.card (Fin (n-1)) ≤ Fintype.card (↥good) := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let f : Fin (n-1) → ↥s := fun i =>
    ⟨(e i).val, (Finset.mem_sdiff.mp (e i).property).1⟩
  have hf : Function.Injective f := by
    intro i j h
    apply e.injective
    apply Subtype.ext
    exact congrArg (fun z : ↥s => z.val) h
  have eqcell (i : Fin (n-1)) : L.mat (f i).val.1 (f i).val.2 =
      T.mat (f i).val.1 (f i).val.2 := by
    have h := (Finset.mem_sdiff.mp (e i).property).2
    simpa [f, edits] using h
  refine ⟨fun i => (f i).val.1, fun i => (f i).val.2,
    hs.1.comp hf, hs.2.1.comp hf, ?_⟩
  intro i j h
  apply hf
  apply hs.2.2
  exact (eqcell i).symm.trans (h.trans (eqcell j))

private theorem total_hits {n B cap : ℕ} (D : Finset (Cell n)) (s : Fin B → Finset (Cell n))
    (hcap : ∀ x, (∑ b : Fin B, if x ∈ s b then 1 else 0) ≤ cap) :
    (∑ b : Fin B, (s b ∩ D).card) ≤ cap*D.card := by
  classical
  have count (b : Fin B) :
      (s b ∩ D).card = ∑ x ∈ D, if x ∈ s b then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp [and_comm]
  calc
    _ = ∑ x ∈ D, ∑ b : Fin B, if x ∈ s b then 1 else 0 := by
      simp_rw [count]
      rw [Finset.sum_comm]
    _ ≤ ∑ _x ∈ D, cap := Finset.sum_le_sum (fun x _ => hcap x)
    _ = cap*D.card := by simp [Nat.mul_comm]

private theorem repair_on {n B k cap miss : ℕ} (L T : LatinSquare n)
    (D : Finset (Cell n)) (s : Fin B → Finset (Cell n))
    (hsize : ∀ b, (s b).card = k ∧ independent T (s b))
    (hcap : ∀ x, (∑ b : Fin B, if x ∈ s b then 1 else 0) ≤ cap)
    (hlocal : ∀ b, s b ∩ edits L T ⊆ s b ∩ D)
    (hs : n-1+miss ≤ k+1) (budget : cap*D.card < B*miss) :
    ∃ ρ σ, IsNearTransversal L ρ σ := by
  classical
  have total := total_hits D s hcap
  obtain ⟨b, hb⟩ : ∃ b : Fin B, (s b ∩ D).card < miss := by
    by_contra! h
    have hh := Finset.sum_le_sum (s := (univ : Finset (Fin B))) (fun b _ => h b)
    have hl : B*miss ≤ ∑ b : Fin B, (s b ∩ D).card := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Nat.nsmul_eq_mul] using hh
    exact (Nat.not_le_of_gt budget) (hl.trans total)
  apply keep_good L T (s b) (hsize b).2
  have heq := Finset.card_sdiff_add_card_inter (s b) (edits L T)
  have hle := Finset.card_le_card (hlocal b)
  rw [(hsize b).1] at heq
  omega

private theorem repair {n B k cap miss : ℕ} (L T : LatinSquare n)
    (F : family T B k cap) (hs : n-1+miss ≤ k+1)
    (budget : cap * (edits L T).card < B*miss) :
    ∃ ρ σ, IsNearTransversal L ρ σ := by
  obtain ⟨s, hsize, hcap⟩ := F
  exact repair_on L T (edits L T) s hsize hcap (fun _ _ h => h) hs budget

/-- A label partitions the template cells into m regions. Each region
contains enough near transversals to survive any two edits in it. -/
private def blocks {n : ℕ} (T : LatinSquare n) (m : ℕ) : Prop :=
  ∃ label : Cell n → Fin m, ∀ g : Fin m, ∃ (B cap : ℕ) (s : Fin B → Finset (Cell n)),
    cap*2 < B ∧ (∀ b, (s b).card = n-1 ∧ independent T (s b)) ∧
    (∀ x, (∑ b : Fin B, if x ∈ s b then 1 else 0) ≤ cap) ∧
    ∀ b, ∀ x ∈ s b, label x = g

private theorem block_repair {n m : ℕ} (L T : LatinSquare n) (hb : blocks T m)
    (budget : (edits L T).card < 3*m) : ∃ ρ σ, IsNearTransversal L ρ σ := by
  classical
  obtain ⟨label, hf⟩ := hb
  let damage (g : Fin m) := (edits L T).filter (fun x => label x = g)
  have total : (∑ g : Fin m, (damage g).card) = (edits L T).card := by
    simpa [damage] using
      (Finset.sum_card_fiberwise_eq_card_filter (edits L T) (univ : Finset (Fin m)) label)
  obtain ⟨g,hg⟩ : ∃ g : Fin m, (damage g).card ≤ 2 := by
    by_contra! h
    have low (g : Fin m) : 3 ≤ (damage g).card := by have := h g; omega
    have hsum := Finset.sum_le_sum (s := (univ : Finset (Fin m))) (fun g _ => low g)
    rw [total] at hsum
    have : 3*m ≤ (edits L T).card := by simpa [Nat.mul_comm] using hsum
    omega
  obtain ⟨B,cap,s,hB,hsize,hcap,hcell⟩ := hf g
  refine repair_on (miss := 1) L T (damage g) s hsize hcap ?_ (by omega) ?_
  · intro b x hx
    obtain ⟨hmem,he⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨hmem, Finset.mem_filter.mpr ⟨he,hcell b x hmem⟩⟩
  · simpa only [Nat.mul_one] using lt_of_le_of_lt (Nat.mul_le_mul_left cap hg) hB

private theorem boundary_hits {n : ℕ} (L T : LatinSquare n)
    (s : Fin n → Finset (Cell n)) (hsize : ∀ b, (s b).card = n ∧ independent T (s b))
    (hcap : ∀ x, (∑ b : Fin n, if x ∈ s b then 1 else 0) ≤ 1)
    (hd : (edits L T).card = 2*n) (hnone : ¬ ∃ ρ σ, IsNearTransversal L ρ σ) :
    ∀ b, (s b ∩ edits L T).card = 2 := by
  classical
  have low (b : Fin n) : 2 ≤ (s b ∩ edits L T).card := by
    by_contra! h
    apply hnone
    apply keep_good L T (s b) (hsize b).2
    have he := Finset.card_sdiff_add_card_inter (s b) (edits L T)
    rw [(hsize b).1] at he
    omega
  have upper : (∑ b : Fin n, (s b ∩ edits L T).card) ≤ ∑ _b : Fin n, (2 : ℕ) := by
    simpa [hd, Nat.mul_comm] using total_hits (edits L T) s hcap
  intro b
  refine Nat.le_antisymm ?_ (low b)
  by_contra! h
  have lt := Finset.sum_lt_sum (s := (univ : Finset (Fin n))) (fun j _ => low j)
    ⟨b, Finset.mem_univ _, h⟩
  exact (not_lt_of_ge upper) lt

private theorem near_budget {n d : ℕ} (hn : 2 ≤ n) (hd : d ≤ n+1) :
    (n-1)*d < (n*n)*1 := by
  cases n with
  | zero => omega
  | succ t =>
    have hb := Nat.mul_le_mul_left t hd
    simp only [Nat.succ_sub_one, Nat.mul_one]
    exact lt_of_le_of_lt hb (by nlinarith)

/-- Translate a near transversal of a group-based square by independent
left and right group elements. Each cell occurs in n-1 of the n² sets,
counting repeated sets. The existence theorem for the initial near
transversal is Goddyn and Halasz, All group-based latin squares possess
near transversals. -/
def H1 : Prop :=
  ∀ (n : ℕ) (T : LatinSquare n), 2 ≤ n → groupBased T → family T (n*n) (n-1) (n-1)

/-- The remaining squares are at distance at least n+2 from all group
tables up to isotopy, and at distance at least 2n from every square with
a decomposition into disjoint full transversals. Equality forces
exactly two edits on every member. A partition into m regions each
surviving two edits gives the additional threshold 3m. -/
def H2 : Prop :=
  ∀ (n : ℕ) (L : LatinSquare n), 2 ≤ n →
    (∀ T : LatinSquare n, groupBased T → n+1 < (edits L T).card) →
    (∀ T : LatinSquare n, family T n n 1 → 2*n ≤ (edits L T).card) →
    (∀ (T : LatinSquare n) (s : Fin n → Finset (Cell n)),
      (∀ b, (s b).card = n ∧ independent T (s b)) →
      (∀ x, (∑ b : Fin n, if x ∈ s b then 1 else 0) ≤ 1) →
      (edits L T).card = 2*n → ∀ b, (s b ∩ edits L T).card = 2) →
    (∀ (T : LatinSquare n) (m : ℕ), blocks T m → 3*m ≤ (edits L T).card) →
    ∃ ρ σ, IsNearTransversal L ρ σ

theorem main : H1 → H2 → type_of% @LatinSquare.latinSquareNearTransversal := by
  intro hgroup hfar n L
  classical
  by_cases hn : 2 ≤ n
  · by_cases hg : ∃ T : LatinSquare n, groupBased T ∧ (edits L T).card ≤ n+1
    · obtain ⟨T, ht, hd⟩ := hg
      exact repair (miss := 1) L T (hgroup n T hn ht) (by omega) (near_budget hn hd)
    · by_cases ht : ∃ T : LatinSquare n, family T n n 1 ∧ (edits L T).card < 2*n
      · obtain ⟨T, hf, hd⟩ := ht
        exact repair (miss := 2) L T hf (by omega) (by simpa [Nat.mul_comm] using hd)
      · by_contra hnone
        apply hnone
        apply hfar n L hn
        · intro T hT
          exact Nat.lt_of_not_ge (fun hd => hg ⟨T, hT, hd⟩)
        · intro T hT
          exact Nat.le_of_not_gt (fun hd => ht ⟨T, hT, hd⟩)
        · intro T s hsize hcap hd
          exact boundary_hits L T s hsize hcap hd hnone
        · intro T m hblocks
          exact Nat.le_of_not_gt (fun hd => hnone (block_repair L T hblocks hd))
  · have he : n-1 = 0 := by omega
    change ∃ (ρ σ : Fin (n-1) → Fin n), Function.Injective ρ ∧ Function.Injective σ ∧
      Function.Injective (fun i => L.mat (ρ i) (σ i))
    rw [he]
    exact ⟨Fin.elim0, Fin.elim0, Function.injective_of_subsingleton _,
      Function.injective_of_subsingleton _, Function.injective_of_subsingleton _⟩

end OMA.R_LatinSquare_latinSquareNearTransversal_R2
