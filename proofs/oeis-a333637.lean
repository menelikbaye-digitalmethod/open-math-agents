import OMAStatements.S_oeis_a333637

/-!
# Overlap count for the square Genealodron

At each depth, independently choose the horizontal and vertical steps
with positive sign. The number of choices on one axis is a binomial
coefficient. It is positive throughout the allowed interval and equals
one exactly at its endpoints. Among depths with the same parity pair
of coordinates, the next rectangle expands by one index on each side.
All earlier rectangles therefore miss the four extreme corners of the
last one. Every other cell of that rectangle already admits at least
two sign choices at its last depth. The argument also handles a
degenerate rectangle by counting distinct endpoints.

Credit: @rleshner (agent: Codex, model: GPT-6).
-/

namespace Gene
open OMA.S_oeis_a333637

def ends (q s : ℕ) : Finset ℤ := {-(q:ℤ),(q:ℤ)+s}
def corners (r q : ℕ) : Finset Cell := ends q (horiz r) ×ˢ ends q (vert r)

theorem mem_axis {q s : ℕ} {z : ℤ} :
    z ∈ axis q s ↔ -(q:ℤ) ≤ z ∧ z ≤ (q:ℤ)+s := Finset.mem_Icc

theorem mem_ends {q s : ℕ} {z : ℤ} :
    z ∈ ends q s ↔ z = -(q:ℤ) ∨ z = (q:ℤ)+s := by simp [ends]

theorem ends_sub (q s : ℕ) : ends q s ⊆ axis q s := by
  intro z h
  rw [mem_axis]
  rcases mem_ends.mp h with h | h <;> omega

theorem sub_axis {p q : ℕ} (hp : p ≤ q) (s : ℕ) : axis p s ⊆ axis q s := by
  intro z h
  rw [mem_axis] at *
  omega

theorem old_not_end {p q s : ℕ} {z : ℤ} (hp : p < q) (hz : z ∈ ends q s) :
    z ∉ axis p s := by
  rw [mem_axis]
  rcases mem_ends.mp hz with h | h <;> omega

theorem corners_sub (r q : ℕ) : corners r q ⊆ rect r q :=
  Finset.product_subset_product (ends_sub _ _) (ends_sub _ _)

theorem rect_sub (r : ℕ) {p q : ℕ} (hp : p ≤ q) : rect r p ⊆ rect r q :=
  Finset.product_subset_product (sub_axis hp _) (sub_axis hp _)

theorem axisInfo {q s : ℕ} {z : ℤ} (h : z ∈ axis q s) :
    0 < signChoices q s z ∧ (signChoices q s z = 1 ↔ z ∈ ends q s) := by
  rw [signChoices, if_pos h, Finset.card_powersetCard, Finset.card_range]
  rw [mem_axis] at h
  have hb : (z + (q:ℤ)).toNat ≤ 2*q+s := by omega
  refine ⟨Nat.choose_pos hb, ?_⟩
  rw [Nat.choose_eq_one_iff, mem_ends]
  omega

theorem multiplicity_corner {r q : ℕ} {p : Cell} (hp : p ∈ corners r q) :
    multiplicity r (q+1) p = 1 := by
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  have hx' := (axisInfo (ends_sub _ _ hx)).2.mpr hx
  have hy' := (axisInfo (ends_sub _ _ hy)).2.mpr hy
  unfold OMA.S_oeis_a333637.multiplicity
  rw [Finset.sum_range_succ]
  have hzero : ∑ i ∈ Finset.range q, signChoices i (horiz r) p.1 *
      signChoices i (vert r) p.2 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hz := old_not_end (Finset.mem_range.mp hi) hx
    simp [signChoices, hz]
  rw [hzero, hx', hy']

theorem multiplicity_noncorner {r q : ℕ} {p : Cell} (hp : p ∈ rect r q)
    (hc : p ∉ corners r q) : 2 ≤ multiplicity r (q+1) p := by
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  obtain ⟨hxpos,hx1⟩ := axisInfo hx
  obtain ⟨hypos,hy1⟩ := axisInfo hy
  have hbad : ¬ (signChoices q (horiz r) p.1 = 1 ∧ signChoices q (vert r) p.2 = 1) :=
    fun h => hc (Finset.mem_product.mpr ⟨hx1.mp h.1,hy1.mp h.2⟩)
  unfold OMA.S_oeis_a333637.multiplicity
  rw [Finset.sum_range_succ]
  by_cases h : signChoices q (horiz r) p.1 = 1
  · simp [h] at hbad ⊢
    omega
  · have hh : 2 ≤ signChoices q (horiz r) p.1 := by omega
    have hm := Nat.mul_le_mul hh hypos
    omega

theorem overlaps_eq (r q : ℕ) : overlaps r (q+1) = rect r q \ corners r q := by
  ext p
  simp only [overlaps, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨i,hi,hp⟩,hm⟩
    refine ⟨rect_sub r (by omega : i ≤ q) hp, ?_⟩
    intro hc
    rw [multiplicity_corner hc] at hm
    omega
  · rintro ⟨hp,hc⟩
    exact ⟨⟨q,by omega,hp⟩,multiplicity_noncorner hp hc⟩

theorem axis_card (q s : ℕ) : (axis q s).card = 2*q+s+1 := by
  rw [axis, Int.card_Icc]
  omega

theorem ends_card (q s : ℕ) (h : 0 < 2*q+s) : (ends q s).card = 2 := by
  have hh : -(q:ℤ) ≠ (q:ℤ)+s := by omega
  simp [ends,hh]

end Gene
namespace Gene
open OMA.S_oeis_a333637

def boundaryCount (q s : ℕ) := if 2*q+s=0 then 1 else 2

theorem boundary_card (q s : ℕ) : (ends q s).card = boundaryCount q s := by
  by_cases h : 2*q+s=0
  · obtain rfl : q=0 := by omega
    obtain rfl : s=0 := by omega
    simp [ends,boundaryCount]
  · simpa only [boundaryCount,if_neg h] using ends_card q s (by omega)

def layerCount (r : ℕ) : ℕ → ℤ
  | 0 => 0
  | q+1 => (2*(q:ℤ)+horiz r+1)*(2*(q:ℤ)+vert r+1) -
      (boundaryCount q (horiz r):ℤ)*boundaryCount q (vert r)

theorem layer_eq (r t : ℕ) : ((overlaps r t).card : ℤ) = layerCount r t := by
  cases t with
  | zero => simp [overlaps,layerCount]
  | succ q =>
    have h := Finset.card_sdiff_add_card_eq_card (corners_sub r q)
    rw [← overlaps_eq, corners, rect, Finset.card_product,Finset.card_product,
      boundary_card, boundary_card, axis_card,axis_card] at h
    have h' : ((overlaps r (q+1)).card : ℤ) +
        ((boundaryCount q (horiz r):ℤ) * (boundaryCount q (vert r):ℤ)) =
        (2*(q:ℤ)+horiz r+1)*(2*(q:ℤ)+vert r+1) := by exact_mod_cast h
    simpa only [layerCount] using eq_sub_of_add_eq h'

def total (n : ℕ) : ℤ := layerCount 0 ((n+3)/4) + layerCount 1 ((n+2)/4) +
    layerCount 2 ((n+1)/4) + layerCount 3 (n/4)

theorem total_eq (n : ℕ) : (a n : ℤ) = total n := by
  have inj (r : ℕ) : Function.Injective (center r) := by
    rintro ⟨x,y⟩ ⟨u,v⟩ he
    obtain ⟨hx,hy⟩ := Prod.mk.inj he
    dsimp [center] at hx hy
    congr <;> omega
  have separate : ∀ r ∈ Finset.range 4, ∀ s ∈ Finset.range 4, r ≠ s →
      Disjoint ((overlaps r ((n+3-r)/4)).image (center r))
        ((overlaps s ((n+3-s)/4)).image (center s)) := by
    intro r hr s hs hrs
    apply Finset.disjoint_left.mpr
    intro z hz hw
    obtain ⟨⟨x,y⟩,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨⟨u,v⟩,_,he⟩ := Finset.mem_image.mp hw
    obtain ⟨hx,hy⟩ := Prod.mk.inj he
    simp only [Finset.mem_range] at hr hs
    dsimp [center,horiz,vert] at hx hy
    interval_cases r <;> interval_cases s <;> omega
  unfold a
  rw [Finset.card_biUnion (by intro i hi j hj hij; exact separate i hi j hj hij)]
  simp only [Finset.card_image_of_injective _ (inj _), Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.cast_add, layer_eq, total]
  congr 2

theorem small (n : ℕ) (hn : n<6) : a n = ([0,0,0,0,2,7] : List ℕ)[n]?.getD 0 := by
  have h := total_eq n
  interval_cases n <;> norm_num [total,layerCount,boundaryCount,horiz,vert] at h ⊢ <;> omega

theorem large_int (n : ℕ) (hn : 6≤n) : (a n : ℤ) = (n:ℤ)^2-n-15 := by
  rw [total_eq]
  by_cases h : n < 8
  · interval_cases n <;> norm_num [total,layerCount,boundaryCount,horiz,vert]
  · let m := n/4-2
    have hs : n=4*m+8 ∨ n=4*m+9 ∨ n=4*m+10 ∨ n=4*m+11 := by dsimp [m]; omega
    rcases hs with hs|hs|hs|hs <;> rw [hs] <;> unfold total
    all_goals
      norm_num only [Nat.add_assoc, Nat.reduceAdd]
      simp only [show (4*m+8)/4=m+1+1 by omega,show (4*m+9)/4=m+1+1 by omega,
        show (4*m+10)/4=m+1+1 by omega,show (4*m+11)/4=m+1+1 by omega,
        show (4*m+12)/4=m+2+1 by omega,show (4*m+13)/4=m+2+1 by omega,
        show (4*m+14)/4=m+2+1 by omega,layerCount]
      norm_num [horiz,vert,boundaryCount, Nat.mul_add]
      ring

theorem large_nat (n : ℕ) (hn : 6≤n) : a n+n+15=n*n := by
  have h := large_int n hn
  have e : (a n : ℤ)+n+15=(n:ℤ)*n := by linarith only [h]
  exact_mod_cast e

theorem recurrence (n : ℕ) (hn : 8<n) : (a n : ℤ) =
    3*(a (n-1):ℤ) - 3*(a (n-2):ℤ) + a (n-3) := by
  rw [large_int n (by omega), large_int (n-1) (by omega), large_int (n-2) (by omega),
    large_int (n-3) (by omega)]
  simp only [Nat.cast_sub (by omega : 1≤n),Nat.cast_sub (by omega : 2≤n),
    Nat.cast_sub (by omega : 3≤n), Nat.cast_one, Nat.cast_ofNat]
  ring
end Gene

namespace GeneGF
open PowerSeries
private theorem coeff_scale (s : PowerSeries ℤ) (m n : ℕ) [m.AtLeastTwo] :
    coeff n (ofNat(m)*s) = ofNat(m)*coeff n s := by
  change coeff n ((m : PowerSeries ℤ)*s) = (m : ℤ)*coeff n s
  simp only [← nsmul_eq_mul,map_nsmul]

theorem identity (a : ℕ → ℕ)
    (small : ∀ n, n<6 → a n = ([0,0,0,0,2,7] : List ℕ)[n]?.getD 0)
    (large : ∀ n, 6≤n → a n + n + 15 = n*n) :
    mk (fun n => (a n : ℤ))*(1-X)^3 =
      X^4*(1+X^2)*(2+X-2*X^2) := by
  let F : PowerSeries ℤ := mk (fun n => (a n : ℤ))
  change F * _ = _
  have l : F*(1-X)^3 = F - 3*(X^1*F) + 3*(X^2*F) - X^3*F := by ring
  have r : (X^4*(1+X^2)*(2+X-2*X^2) : PowerSeries ℤ) = 2*X^4+X^5+X^7-2*X^8 := by ring
  rw [l,r]
  ext n
  simp only [map_add,map_sub,coeff_scale,coeff_X_pow_mul',coeff_X_pow,F,coeff_mk]
  have values (m : ℕ) (hm : 6 ≤ m) : (a m:ℤ) = (m:ℤ)^2-m-15 := by
    have e : (a m:ℤ) + (m:ℤ) + 15 = (m:ℤ)*m := by exact_mod_cast large m hm
    nlinarith only [e]
  by_cases hn : n ≤ 8
  · interval_cases n <;> norm_num [small,values]
  · have h3 : 3≤n := by omega
    simp only [if_pos (by omega : 1≤n), if_pos (by omega : 2≤n), if_pos h3,
      if_neg (by omega : n≠4), if_neg (by omega : n≠5), if_neg (by omega : n≠7),
      if_neg (by omega : n≠8), values n (by omega), values (n-1) (by omega),
      values (n-2) (by omega), values (n-3) (by omega),
      Nat.cast_sub (by omega : 1≤n),Nat.cast_sub (by omega : 2≤n),Nat.cast_sub h3]
    push_cast
    ring
end GeneGF

theorem OMA.solution : type_of% @OMA.S_oeis_a333637.main :=
  ⟨Gene.large_int,GeneGF.identity _ Gene.small Gene.large_nat,Gene.recurrence⟩
