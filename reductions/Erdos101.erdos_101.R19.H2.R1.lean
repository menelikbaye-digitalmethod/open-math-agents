import OMAReductions.R_Erdos101_erdos_101_R19

/-!
Count rich triangles by their two-point bases. Squaring the incidence count gives
pairs of apices sharing a base, with a cubic error for repeated apices.

After placing the apices at (0,0) and (1,0), the chart (x/y, (x−1)/y) sends
their pencils to the vertical and horizontal directions. A surviving shared base lies on a four-point
affine graph. At both endpoints the vertical and horizontal fibers have size three.
In a dense family of such graphs, sample a small set of points to determine secants.
The last hypothesis only concerns graphs whose four incidences can all be recovered
as intersections of secants of this one sample.
-/

-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R19_H2_R1

open EuclideanGeometry Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Count pairs of distinct apices over the same base and apply Cauchy–Schwarz. -/
lemma triangle_energy (S : Finset α) (T : Finset (Finset α)) (hT : T ⊆ S.powersetCard 3) :
    T.card ^ 2 ≤ S.card ^ 2 * (S.card ^ 3 +
      ∑ p ∈ S.offDiag, ((S.powersetCard 2).filter fun e => insert p.1 e ∈ T ∧ insert p.2 e ∈ T).card) := by
  let B := S.powersetCard 2
  let A (e : Finset α) := S.filter fun a => insert a e ∈ T
  have hcover : T ⊆ B.biUnion (fun e => (A e).image (fun a => insert a e)) := by
    intro t ht
    obtain ⟨htS, ht3⟩ := mem_powersetCard.mp (hT ht)
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < t.card by omega)
    have he : t.erase a ∈ B := mem_powersetCard.mpr
      ⟨(erase_subset _ _).trans htS, by rw [card_erase_of_mem ha, ht3]⟩
    apply mem_biUnion.mpr
    refine ⟨_, he, mem_image.mpr ⟨a, mem_filter.mpr ⟨htS ha, ?_⟩, ?_⟩⟩
    · simpa [insert_erase ha] using ht
    · exact insert_erase ha
  have htotal : T.card ≤ ∑ e ∈ B, (A e).card := by
    exact (card_le_card hcover).trans (card_biUnion_le.trans
      (sum_le_sum fun _ _ => card_image_le))
  let r (e : Finset α) (p : α × α) := insert p.1 e ∈ T ∧ insert p.2 e ∈ T
  have hrow (e : Finset α) : S.offDiag.bipartiteAbove r e = (A e).offDiag := by
    ext p
    simp only [mem_bipartiteAbove, mem_offDiag, A, mem_filter, r]
    tauto
  have hdouble : (∑ e ∈ B, (A e).offDiag.card) =
      ∑ p ∈ S.offDiag, (B.filter fun e => insert p.1 e ∈ T ∧ insert p.2 e ∈ T).card := by
    simpa only [hrow, bipartiteBelow, r] using
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := B) (t := S.offDiag) r
  have hsq (e : Finset α) : (A e).card ^ 2 = (A e).card + (A e).offDiag.card := by
    rw [offDiag_card, sq]
    have h : (A e).card ≤ (A e).card * (A e).card := by
      rcases Nat.eq_zero_or_pos (A e).card with hz | hp
      · simp [hz]
      · simpa using Nat.mul_le_mul_left (A e).card hp
    omega
  have hB : B.card ≤ S.card ^ 2 := by
    simpa [B] using Nat.choose_le_pow S.card 2
  have hlinear : (∑ e ∈ B, (A e).card) ≤ S.card ^ 3 := calc
    _ ≤ ∑ _ ∈ B, S.card := sum_le_sum fun _ _ => card_filter_le ..
    _ = B.card * S.card := by simp
    _ ≤ S.card ^ 2 * S.card := Nat.mul_le_mul_right _ hB
    _ = _ := by ring
  calc
    _ ≤ (∑ e ∈ B, (A e).card) ^ 2 := Nat.pow_le_pow_left htotal _
    _ ≤ B.card * ∑ e ∈ B, (A e).card ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      simp_rw [hsq, sum_add_distrib, hdouble]
      exact Nat.mul_le_mul hB (Nat.add_le_add_right hlinear _)

/-- Finite two-pencil chart estimate. At most four points are lost on the line at
infinity. Each can spoil at most n base lines, with at most six bases per line. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²), NonCollinearFor 5 (S : Set ℝ²) → ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
    let T := (S.powersetCard 3).filter fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²)
    let bases := (S.powersetCard 2).filter fun e => insert a e ∈ T ∧ insert b e ∈ T
    ∃ P F : Finset (ℝ × ℝ),
      let column (x : ℝ) := (P.filter fun q => q.1 = x).card
      let row (y : ℝ) := (P.filter fun q => q.2 = y).card
      let hits (f : ℝ × ℝ) := P.filter fun q => q.2 = f.1 * q.1 + f.2
      P.card ≤ S.card ∧ S.card ≤ P.card + 4 ∧
      ((∀ x, column x ≤ 3) ∧ (∀ y, row y ≤ 3) ∧ ∀ f, (hits f).card ≤ 4) ∧
      (∀ f ∈ F, (hits f).card = 4 ∧
        2 ≤ ((hits f).filter fun p => column p.1 = 3 ∧ row p.2 = 3).card) ∧
      bases.card ≤ 24 * S.card + 6 * F.card

/-- Sampling lemma for families of four-point affine graphs. Discard graphs meeting
a low-degree point. At each remaining point there are linearly many disjoint pairs
of other points on incident graphs. Sampling with probability one half times
n to the power −1/3 gives order n to the power 1/3 sampled pairs at such a point
in expectation, while keeping the expected sample size at half the allowed size. -/
def H2 : Prop :=
  let onGraph (f p : ℝ × ℝ) := p.2 = f.1 * p.1 + f.2
  let hits (P : Finset (ℝ × ℝ)) (f : ℝ × ℝ) := P.filter (onGraph f)
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ P F : Finset (ℝ × ℝ), N ≤ P.card →
    δ * (P.card : ℝ) ^ 2 ≤ F.card → (∀ f ∈ F, (hits P f).card = 4) →
    ∃ W G : Finset (ℝ × ℝ), W ⊆ P ∧ W.card ^ 3 ≤ P.card ^ 2 ∧ G ⊆ F ∧
      F.card ≤ 2 * G.card ∧ ∀ f ∈ G, ∀ p ∈ hits P f,
        ∃ g ∈ F, ∃ h ∈ F, g ≠ h ∧ onGraph g p ∧ onGraph h p ∧
          2 ≤ (hits (W.erase p) g).card ∧ 2 ≤ (hits (W.erase p) h).card

/-- Algebraic incidence bound on graphs with four seed-determined points and
two contacts where both coordinate fibers are full. -/
def H3 : Prop :=
  let onGraph (f p : ℝ × ℝ) := p.2 = f.1 * p.1 + f.2
  let hits (P : Finset (ℝ × ℝ)) (f : ℝ × ℝ) := P.filter (onGraph f)
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P W G : Finset (ℝ × ℝ),
    let column (x : ℝ) := (P.filter fun q => q.1 = x).card
    let row (y : ℝ) := (P.filter fun q => q.2 = y).card
    N ≤ P.card → ((∀ x, column x ≤ 3) ∧ (∀ y, row y ≤ 3) ∧ ∀ f, (hits P f).card ≤ 4) →
    W ⊆ P → W.card ^ 3 ≤ P.card ^ 2 →
    (∀ f ∈ G, (hits P f).card = 4 ∧
      2 ≤ ((hits P f).filter fun p => column p.1 = 3 ∧ row p.2 = 3).card) →
    (∀ f ∈ G, ∀ p ∈ hits P f, ∃ g h : ℝ × ℝ,
      (hits P g).card = 4 ∧ (hits P h).card = 4 ∧ g ≠ h ∧ onGraph g p ∧ onGraph h p ∧
      2 ≤ (hits (W.erase p) g).card ∧ 2 ≤ (hits (W.erase p) h).card) →
    (G.card : ℝ) < ε * (P.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R19.H2 := by
  intro chart sample sparse c hc
  let δ := c ^ 2 / 12
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨A, hA⟩ := sample δ hδ
  obtain ⟨B, hB⟩ := sparse (δ / 2) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (50 / c ^ 2)
  refine ⟨max (max A B + 4) K, ?_⟩
  intro S hn hcap
  let n : ℝ := S.card
  let T := (S.powersetCard 3).filter fun s : Finset ℝ² =>
    ¬ Collinear ℝ (s : Set ℝ²) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²)
  let bases (a b : ℝ²) := (S.powersetCard 2).filter fun e => insert a e ∈ T ∧ insert b e ∈ T
  have hcut : 50 < c ^ 2 * n := by
    have h := hK.trans_le (Nat.cast_le.mpr ((le_max_right ..).trans hn))
    simpa [n, mul_comm] using (div_lt_iff₀ (sq_pos_of_pos hc)).mp h
  have hnpos : 0 < n := by
    by_contra! hz
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hz]
  let bound := 24 * n + 6 * ((c ^ 2 / 12) * n ^ 2)
  have hbase (p : ℝ² × ℝ²) (hp : p ∈ S.offDiag) :
      ((bases p.1 p.2).card : ℝ) ≤ bound := by
    obtain ⟨ha, hb, hab⟩ := mem_offDiag.mp hp
    obtain ⟨P, F, hle, hloss, hP, hF, hcount⟩ := chart S hcap p.1 ha p.2 hb hab
    have hbig : max A B + 4 ≤ S.card := (le_max_left ..).trans hn
    have hu : (F.card : ℝ) < δ * (P.card : ℝ) ^ 2 := by
      by_contra! dense
      obtain ⟨W, G, hW, hsize, hG, hhalf, hgen⟩ := hA P F (by omega)
        dense (fun f hf => (hF f hf).1)
      have upper := hB P W G (by omega) hP hW hsize (fun f hf => hF f (hG hf)) (by
        intro f hf q hq
        obtain ⟨g, hg, l, hl, hgl⟩ := hgen f hf q hq
        exact ⟨g, l, (hF g hg).1, (hF l hl).1, hgl⟩)
      have lower : (F.card : ℝ) ≤ 2 * (G.card : ℝ) := by exact_mod_cast hhalf
      linarith
    have hpn : (P.card : ℝ) ≤ n := Nat.cast_le.mpr hle
    have hcount' : ((bases p.1 p.2).card : ℝ) ≤ 24 * n + 6 * (F.card : ℝ) := by
      dsimp only [n]
      exact_mod_cast hcount
    apply hcount'.trans
    dsimp only [bound]
    gcongr
    exact hu.le.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hpn 2) (by positivity))
  have hnum : (S.offDiag.card : ℝ) ≤ n ^ 2 := by
    dsimp only [n]
    exact_mod_cast (show S.offDiag.card ≤ S.card ^ 2 by rw [offDiag_card, sq]; omega)
  have hsum : (∑ p ∈ S.offDiag, ((bases p.1 p.2).card : ℝ)) ≤ n ^ 2 * bound := calc
    _ ≤ ∑ _ ∈ S.offDiag, bound := sum_le_sum hbase
    _ = (S.offDiag.card : ℝ) * bound := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hnum (by dsimp [bound]; positivity)
  have hE : (T.card : ℝ) ^ 2 ≤ n ^ 2 *
      (n ^ 3 + ∑ p ∈ S.offDiag, ((bases p.1 p.2).card : ℝ)) := by
    dsimp only [n]
    exact_mod_cast triangle_energy S T (filter_subset ..)
  change (T.card : ℝ) < c * n ^ 3
  by_contra! hbad
  have hsq := pow_le_pow_left₀ (show 0 ≤ c * n ^ 3 by positivity) hbad 2
  dsimp only [bound] at hsum
  nlinarith only [hE, hsq, mul_le_mul_of_nonneg_left hsum (sq_nonneg n),
    mul_lt_mul_of_pos_right hcut (pow_pos hnpos 5)]

end OMA.R_Erdos101_erdos_101_R19_H2_R1
