import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3

/-!
# Growing sets of centers on four-point lines

An arbitrary positive density of pairs on four-point lines must be visible
from many growing sets of centers. Their size is the square of the integer k
at which the point count is between two consecutive powers of two with cubic
exponents. The two explicit powers in the geometric input allow losses far
larger than any fixed factor. The extraction comes from triangle removal,
binomial counting of common centers, and polynomial simultaneous thinning.
-/
namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R1
open EuclideanGeometry Finset
open scoped Classical

/-- A positive density of marked pairs, on four-point lines, yields more
than an inverse tenth-power fraction of growing root sets. Each supports
more than the nineteen-tenths power of the point count in marked pairs. -/
def H1 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → ∀ E ⊆ T.powersetCard 2,
    (∀ e ∈ E, (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4) →
    T.card^2 ≤ s*E.card →
    ∀ k : ℕ, 1 ≤ k → 2^(k^3) ≤ T.card → T.card < 2^((k+1)^3) →
    ∃ A ⊆ T.powersetCard (k^2), (T.card.choose (k^2))^10 < T.card*A.card^10 ∧
      ∀ R ∈ A, ∃ X ⊆ T \ R,
        (∀ v ∈ R, Set.InjOn (fun x : ℝ² => line[ℝ,v,x]) (X : Set ℝ²)) ∧
        ∃ F ⊆ X.powersetCard 2, T.card^19 < F.card^10 ∧
          ∀ e ∈ F, (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4 ∧
            T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X ∧
            ∀ v ∈ R, ∀ x ∈ e, line[ℝ,v,x] ∈ linesWithPointsFor 4 (T : Set ℝ²)

/-- Outside a proportion at most the inverse tenth power of the point
count, growing root sets support fewer than its nineteen-tenths power in
marked pairs. The marks may be chosen after seeing the roots. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    ∀ k : ℕ, 1 ≤ k → 2^(k^3) ≤ T.card → T.card < 2^((k+1)^3) →
    ∃ Bad ⊆ T.powersetCard (k^2), T.card*Bad.card^10 ≤ (T.card.choose (k^2))^10 ∧
      ∀ R ∈ T.powersetCard (k^2), R ∉ Bad → ∀ X ⊆ T \ R,
        (∀ v ∈ R, Set.InjOn (fun x : ℝ² => line[ℝ,v,x]) (X : Set ℝ²)) →
        ∀ F ⊆ X.powersetCard 2,
          (∀ e ∈ F, (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4 ∧
            T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X ∧
            ∀ v ∈ R, ∀ x ∈ e, line[ℝ,v,x] ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
          F.card^10 < T.card^19

lemma interval_for (n : ℕ) (hn : 2 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ 2^(k^3) ≤ n ∧ n < 2^((k+1)^3) := by
  have hex : ∃ j : ℕ, n < 2^(j^3) := ⟨n,Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) n))⟩
  let j := Nat.find hex
  have hu : n < 2^(j^3) := Nat.find_spec hex
  have hj : 1 < j := by
    by_contra! h
    interval_cases j <;> norm_num at hu <;> omega
  have hlt : j-1 < j := by omega
  have hsucc : j-1+1 = j := by omega
  exact ⟨j-1,by omega,le_of_not_gt (Nat.find_min hex hlt),by simpa [hsucc] using hu⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3.H2 := by
  intro extract sparse
  obtain ⟨M,hM⟩ := sparse
  refine ⟨5,le_rfl,?_⟩
  intro b hb
  obtain ⟨N,hN⟩ := extract b hb
  refine ⟨max 2 (max N M),?_⟩
  intro T hn hcap
  obtain ⟨k,hk,hlo,hhi⟩ := interval_for T.card (by omega)
  obtain ⟨Bad,_hBad,hsmall,hgood⟩ := hM T (by omega) hcap k hk hlo hhi
  refine ⟨∅,by simpa using pow_pos (show 0 < T.card by omega) 5,?_⟩
  intro R _ _ X hX _ F hF hqual
  by_contra! hlarge
  have hFT : F ⊆ T.powersetCard 2 := by
    intro e he
    obtain ⟨hex,hcard⟩ := mem_powersetCard.mp (hF he)
    exact mem_powersetCard.mpr ⟨hex.trans (hX.trans sdiff_subset),hcard⟩
  obtain ⟨A,hA,hcount,hfamily⟩ := hN T (by omega) hcap F hFT
    (fun e he => (hqual e he).2.1) hlarge k hk hlo hhi
  have hlt : Bad.card < A.card := by
    by_contra! hx
    exact (Nat.not_lt_of_ge
      ((Nat.mul_le_mul_left T.card (Nat.pow_le_pow_left hx 10)).trans hsmall)) hcount
  obtain ⟨Q,hQA,hQB⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨Y,hY,hdir,G,hG,hbig,hgeom⟩ := hfamily Q hQA
  exact (Nat.not_lt_of_ge hbig.le) (hgood Q (hA hQA) hQB Y hY hdir G hG hgeom)

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R1
