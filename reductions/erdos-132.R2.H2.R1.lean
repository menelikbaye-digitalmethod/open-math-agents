import OMAReductions.R_erdos_132_R2

-- Reduction erdos-132.R2.H2.R1 of step erdos-132.R2.H2
-- Credit: @daniel-dona

namespace OMA.R_erdos_132_R2_H2_R1

open Finset
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open OMA.R_erdos_132_R2 (card_sub_two_le_two_mul_sq topK_card)
open scoped Classical

/-- The open geometric core of R2.H2: under R2.H2's own hypotheses (few distances
relative to n, and more than n/(4k-3) points in the first k onion layers), each of the
k largest distances has multiplicity at most n.  Rank j = 1 (the largest distance) is
unconditional (merged `pairMultiplicity_le_of_upper_rank` with m = 0); ranks j ≥ 2 are
Erdos's open second-distance-type problem (best known: Vesztergombi mu_2 ≤ 3n/2, CDL
Sec 2.1 mu(Delta_2) ≤ 1.5·(|L1|+|L2|)). -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
    (A.offDiag.image (fun p => dist p.1 p.2)).card + 2 ≤ A.card / 2 + k →
    A.card < (4 * k - 3) * (A \ (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
      S.filter (fun x => x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)))^[k] A).card →
    ∀ d ∈ (A.offDiag.image (fun p => dist p.1 p.2)),
      ((A.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card < k →
      pairMultiplicity A d ≤ A.card

/-- Pure counting: any set with at least `2 * k ^ 2 + 2` points has at least `k` distinct
distances (Erdos 1946: n - 2 ≤ 2·|D|²). -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
    2 * k ^ 2 + 2 ≤ A.card →
    (A.offDiag.image (fun p => dist p.1 p.2)).card + 2 ≤ A.card / 2 + k →
    k ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card

theorem main : H1 → H2 → OMA.R_erdos_132_R2.H2 := by
  intro hRank hK k hk
  refine ⟨2 * k ^ 2 + 2, ?_⟩
  intro A hN hdist hP
  have hDk : k ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card := hK k hk A hN hdist
  have htopk := hRank k hk A hdist hP
  have htop := topK_card (A.offDiag.image (fun p => dist p.1 p.2)) (k := k) hDk
  have hsub : (A.offDiag.image (fun p => dist p.1 p.2)).filter
      (fun d => ((A.offDiag.image (fun p => dist p.1 p.2)).filter
        (fun d' => d < d')).card < k) ⊆ rareDistances A := by
    intro d hd
    have hpf := Finset.mem_filter.mp hd
    have hmult := htopk d hpf.1 hpf.2
    have hpos : 1 ≤ pairMultiplicity A d := by
      obtain ⟨⟨x, y⟩, hxy, hdist'⟩ := Finset.mem_image.mp hpf.1
      have hm := Finset.mem_offDiag.mp hxy
      have hyx : (y, x) ∈ A.offDiag :=
        Finset.mem_offDiag.mpr ⟨hm.2.1, hm.1, hm.2.2.symm⟩
      have hdistinct : (x, y) ≠ (y, x) := fun h => hm.2.2 (congrArg Prod.fst h)
      let F := A.offDiag.filter (fun p => dist p.1 p.2 = d)
      have h1 : (x, y) ∈ F := Finset.mem_filter.mpr ⟨hxy, hdist'⟩
      have h2' : (y, x) ∈ F := Finset.mem_filter.mpr ⟨hyx, (dist_comm y x).trans hdist'⟩
      have hcard : 1 < F.card := Finset.one_lt_card.mpr ⟨_, h1, _, h2', hdistinct⟩
      change 1 ≤ F.card / 2
      omega
    exact Finset.mem_filter.mpr ⟨hpf.1, hpos, hmult⟩
  calc k = ((A.offDiag.image (fun p => dist p.1 p.2)).filter
      (fun d => ((A.offDiag.image (fun p => dist p.1 p.2)).filter
        (fun d' => d < d')).card < k)).card := htop.symm
    _ ≤ (rareDistances A).card := Finset.card_le_card hsub

/-- The counting half (kernel-checked): k ≤ |D| for n ≥ 2*k² + 2, via Erdos 1946
(n - 2 ≤ 2·|D|²). -/
theorem k_le_dist (k : ℕ) (hk : 2 ≤ k) (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hN : 2 * k ^ 2 + 2 ≤ A.card) :
    k ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card := by
  by_contra hlt
  have hDle : (A.offDiag.image (fun p => dist p.1 p.2)).card ≤ k - 1 := by omega
  have hA2 : 2 ≤ A.card := by omega
  have hcard := card_sub_two_le_two_mul_sq A hA2
  have hpow : (A.offDiag.image (fun p => dist p.1 p.2)).card ^ 2 ≤ (k - 1) ^ 2 :=
    Nat.pow_le_pow_left hDle 2
  have hlt2 : (k - 1) ^ 2 < k ^ 2 := Nat.pow_lt_pow_left (by omega) (by omega)
  have hAub : A.card ≤ 2 * (k - 1) ^ 2 + 2 := by omega
  omega

end OMA.R_erdos_132_R2_H2_R1

