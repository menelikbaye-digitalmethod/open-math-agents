import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1

/-!
# Bounded triangle ratios from a packing bound

Three triples witness the three pairs of a triangle. On a nonvertical line the first
coordinates determine the affine weights, so a mixed triangle's gain can be tested
using its six points alone. The geometric hypothesis allows exceptional gains, but
bounds how many exceptional configurations can use pairwise disjoint sets of triples.
A maximal such packing meets every exception. Removing its triples costs at most
half the family when the packing uses at most one sixth as many configurations.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- A packing bound for forbidden sets of size at most three leaves a large avoiding set. -/
def H1 : Prop :=
  ∀ (V : Type) (U : Finset V) (bad : Finset V → Prop),
    (∀ E, bad E → E.Nonempty ∧ E.card ≤ 3) →
    (∀ M : Finset (Finset V), (M : Set (Finset V)).Pairwise Disjoint →
      (∀ E ∈ M, E ⊆ U ∧ bad E) → 6 * M.card ≤ U.card) →
    ∃ T ⊆ U, U.card ≤ 2 * T.card ∧ ∀ E ⊆ T, ¬ bad E

/-- In a dense subfamily, bound the packing of mixed triangles whose coordinate
ratio is outside a finite set. Disjointness here concerns the witnessing triples. -/
def H2 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ F : Finset (S × S × S), ExplicitDisjoint F → η₀ * (S.card : ℝ) ^ 2 ≤ F.card →
      (F : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ F, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
        (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1) →
      (∀ e ∈ F, (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    let c : S → ℝ := fun s => (s : ℝ²) 0
    ∃ U ⊆ F, η * (S.card : ℝ) ^ 2 ≤ U.card ∧ ∃ K : Finset ℝˣ, K.card ≤ k ∧
      ∀ M : Finset (Finset (S × S × S)), (M : Set (Finset (S × S × S))).Pairwise Disjoint →
        (∀ E ∈ M, E ⊆ U ∧ ∃ x y z p q r : S,
          E = {(x, y, p), (x, q, z), (r, y, z)} ∧ (x, y, z) ∉ F ∧
          (c q - c z) / (c q - c x) * ((c p - c x) / (c y - c p)) /
            ((c z - c r) / (c y - c r)) ∉ K.image (fun u : ℝˣ => (u : ℝ))) →
        6 * M.card ≤ U.card

lemma weights_of_coordinate {x y z : ℝ} {A B D : ℝˣ} (hxy : x ≠ y)
    (hs : (A : ℝ) + (B : ℝ) = 1) (hz : (A : ℝ) * x + (B : ℝ) * y = z)
    (hd : D = B / A) :
    (A : ℝ) = (y - z) / (y - x) ∧ (B : ℝ) = (z - x) / (y - x) ∧
      (D : ℝ) = (z - x) / (y - z) := by
  have hΔ : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have ha : (A : ℝ) * (y - x) = y - z := by linear_combination y * hs - hz
  have hb : (B : ℝ) * (y - x) = z - x := by linear_combination hz - x * hs
  refine ⟨(eq_div_iff hΔ).mpr ha, (eq_div_iff hΔ).mpr hb, ?_⟩
  rw [hd, Units.val_div_eq_div_val]
  rw [← hb, ← ha, mul_div_mul_right _ _ hΔ]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1.H3 := by
  intro hpack hgeom η₀ hη₀
  obtain ⟨k, η, hη, N, extract⟩ := hgeom η₀ hη₀
  refine ⟨k + 1, η / 2, by positivity, N, ?_⟩
  intro S hN hcap F hdis hdens hinj hel a b d habd
  have hline (e : S × S × S) (he : e ∈ F) :
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := by
    obtain ⟨hs, hz, _⟩ := habd e he
    have ha : 1 - (b e.2.1 e.2.2 : ℝ) = (a e.1 e.2.2 : ℝ) := by linarith
    simpa only [AffineMap.lineMap_apply_module, ha, hz] using
      AffineMap.lineMap_mem_affineSpan_pair (b e.2.1 e.2.2 : ℝ) (e.1 : ℝ²) (e.2.1 : ℝ²)
  obtain ⟨U, hUF, hU, K, hK, hmatching⟩ := extract S hN hcap F hdis hdens hinj hel hline
  let c : S → ℝ := fun s => (s : ℝ²) 0
  let ratio (x y z p q r : S) : ℝ :=
    (c q - c z) / (c q - c x) * ((c p - c x) / (c y - c p)) /
      ((c z - c r) / (c y - c r))
  let bad (E : Finset (S × S × S)) : Prop := ∃ x y z p q r : S,
    E = {(x, y, p), (x, q, z), (r, y, z)} ∧ (x, y, z) ∉ F ∧
      ratio x y z p q r ∉ K.image (fun u : ℝˣ => (u : ℝ))
  have hsmall (E) (hE : bad E) : E.Nonempty ∧ E.card ≤ 3 := by
    obtain ⟨x, y, z, p, q, r, rfl, _, _⟩ := hE
    refine ⟨Finset.insert_nonempty _ _, ?_⟩
    calc
      _ ≤ ({(x, q, z), (r, y, z)} : Finset (S × S × S)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({(r, y, z)} : Finset (S × S × S)).card + 1) + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp
  obtain ⟨T, hTU, hhalf, hgood⟩ := hpack _ U bad hsmall hmatching
  have hTF := hTU.trans hUF
  refine ⟨T, hTF, ?_, insert 1 K, (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hK 1), ?_⟩
  · have hc : (U.card : ℝ) ≤ 2 * (T.card : ℝ) := by exact_mod_cast hhalf
    linarith
  · have weights (x y z : S) (h : (x, y, z) ∈ F) :
        (a x z : ℝ) = (c y - c z) / (c y - c x) ∧
        (b y z : ℝ) = (c z - c x) / (c y - c x) ∧
        (d x y : ℝ) = (c z - c x) / (c y - c z) := by
      obtain ⟨hs, hz, hd⟩ := habd _ h
      exact weights_of_coordinate (hel _ h).2.2.2.2.1 hs
        (congrArg (fun v : ℝ² => v 0) hz) hd
    rintro x y z ⟨p, hp⟩ ⟨q, hq⟩ ⟨r, hr⟩
    -- uses note #248178
    -- On an original triple the defining quotient gives gain one.
    by_cases horig : (x, y, z) ∈ F
    · have hd : d x y = b y z / a x z := (habd _ horig).2.2
      have hone : a x z * d x y / b y z = 1 := by
        simp [hd]
      simp [hone]
    · apply Finset.mem_insert_of_mem
      by_contra hout
      have hg : ((a x z * d x y / b y z : ℝˣ) : ℝ) = ratio x y z p q r := by
        rw [Units.val_div_eq_div_val, Units.val_mul]
        rw [(weights x q z (hTF hq)).1, (weights x y p (hTF hp)).2.2,
          (weights r y z (hTF hr)).2.1]
      apply hgood {(x, y, p), (x, q, z), (r, y, z)}
      · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hp ⟨hq, hr⟩
      · refine ⟨x, y, z, p, q, r, rfl, horig, ?_⟩
        intro hmem
        obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hmem
        have he : v = a x z * d x y / b y z := Units.ext (heq.trans hg.symm)
        exact hout (he ▸ hv)

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1
