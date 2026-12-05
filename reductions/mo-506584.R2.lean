import OMAStatements.S_mo_506584

/-!
# Reduction to the fixed-content RSK coupling

H1 identifies the normalized Kostka sum with a word probability, by the
RSK bijection and Greene's theorem. H2 asks for a monotone coupling of
uniform words of the two fixed contents. O'Donnell and Wright, Efficient
Quantum Tomography (arXiv:1508.01907), Corollary 7.27 gives the binary
fixed-count coupling for substring LIS. RSK and the Bender–Knuth involution
let one move the two changed letters to the first two alphabet positions
while preserving the shape distribution. Condition on the locations and
values of all other letters and apply the binary coupling to the remaining
slots. The argument in Section 7 uses those substring bounds to replace the
two-letter parts of a disjoint increasing-subsequence cover. Compose the
couplings along unit majorization transfers.
-/

namespace OMA.R_mo_506584_R2

open scoped BigOperators
open OMA.S_mo_506584 (Dom g row multinom)

open Classical in
private theorem coupling_event_le {α β : Type} [Fintype α] [Fintype β]
    (A : α → Prop) (B : β → Prop) (s : α → ℚ) (t : β → ℚ) (C : α → β → ℚ)
    (hnonneg : ∀ u v, 0 ≤ C u v)
    (hrow : ∀ u, ∑ v, C u v = s u) (hcol : ∀ v, ∑ u, C u v = t v)
    (hmonotone : ∀ u v, 0 < C u v → A u → B v) :
    (∑ u, if A u then s u else 0) ≤ ∑ v, if B v then t v else 0 := by
  calc
    (∑ u, if A u then s u else 0) = ∑ u, ∑ v, if A u then C u v else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : A u
      · simpa [hu] using (hrow u).symm
      · simp [hu]
    _ ≤ ∑ u, ∑ v, if B v then C u v else 0 := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      by_cases hu : A u <;> by_cases hv : B v
      · simp [hu, hv]
      · have hzero := le_of_not_gt fun hpos => hv (hmonotone u v hpos hu)
        simpa [hu, hv] using hzero
      · simpa [hu, hv] using hnonneg u v
      · simp [hu, hv]
    _ = ∑ v, ∑ u, if B v then C u v else 0 := Finset.sum_comm
    _ = ∑ v, if B v then t v else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : B v
      · simpa [hv] using hcol v
      · simp [hv]

open Classical in
def H1 : Prop :=
  ∀ (n : ℕ) (ν m : Nat.Partition n),
    let weight := fun (m : Nat.Partition n) (w : Fin n → Fin n) =>
      if ∀ k : Fin n, (Finset.univ.filter fun i => w i = k).card = row m k then
        (1 : ℚ) / multinom m else 0
    let enough := fun (w : Fin n → Fin n) =>
      ∀ r ≤ n, ∃ mark : Fin n → Option (Fin r),
        (∀ i j t, i < j → mark i = some t → mark j = some t → w i ≤ w j) ∧
          (∑ i ∈ Finset.range r, row ν i) ≤ (Finset.univ.filter fun i => (mark i).isSome = true).card
    g ν m = ∑ w : Fin n → Fin n,
      @ite ℚ (enough w) (Classical.propDecidable (enough w)) (weight m w) 0

open Classical in
def H2 : Prop :=
  ∀ (n : ℕ) (m m' : Nat.Partition n), Dom m m' →
    let weight := fun (m : Nat.Partition n) (w : Fin n → Fin n) =>
      if ∀ k : Fin n, (Finset.univ.filter fun i => w i = k).card = row m k then
        (1 : ℚ) / multinom m else 0
    let isCover := fun (r : ℕ) (w : Fin n → Fin n) (mark : Fin n → Option (Fin r)) =>
      ∀ i j t, i < j → mark i = some t → mark j = some t → w i ≤ w j
    let covered := fun (r : ℕ) (mark : Fin n → Option (Fin r)) =>
      (Finset.univ.filter fun i => (mark i).isSome = true).card
    ∃ C : (Fin n → Fin n) → (Fin n → Fin n) → ℚ,
      (∀ u v, 0 ≤ C u v) ∧
      (∀ u, ∑ v, C u v = weight m' u) ∧
      (∀ v, ∑ u, C u v = weight m v) ∧
      (∀ u v, 0 < C u v → ∀ r ≤ n, ∀ mark, isCover r u mark →
        ∃ mark', isCover r v mark' ∧ covered r mark ≤ covered r mark')

open Classical in
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_506584.main := by
  intro counts coupling n ν m m' hdom
  let weight := fun (m : Nat.Partition n) (w : Fin n → Fin n) =>
      if ∀ k : Fin n, (Finset.univ.filter fun i => w i = k).card = row m k then
        (1 : ℚ) / multinom m else 0
  let enough := fun (w : Fin n → Fin n) =>
      ∀ r ≤ n, ∃ mark : Fin n → Option (Fin r),
        (∀ i j t, i < j → mark i = some t → mark j = some t → w i ≤ w j) ∧
          (∑ i ∈ Finset.range r, row ν i) ≤ (Finset.univ.filter fun i => (mark i).isSome = true).card
  have count (k : Nat.Partition n) : g ν k = ∑ w,
      @ite ℚ (enough w) (Classical.propDecidable (enough w)) (weight k w) 0 := by
    simpa only [weight, enough] using counts n ν k
  rw [count m', count m]
  obtain ⟨C, hnonneg, hrow, hcol, hmonotone⟩ := coupling n m m' hdom
  refine coupling_event_le enough enough (weight m') (weight m) C hnonneg hrow hcol ?_
  intro u v hpos hu r hr
  obtain ⟨mark, hc, hn⟩ := hu r hr
  obtain ⟨mark', hc', hcc⟩ := hmonotone u v hpos r hr mark hc
  exact ⟨mark', hc', hn.trans hcc⟩

end OMA.R_mo_506584_R2
