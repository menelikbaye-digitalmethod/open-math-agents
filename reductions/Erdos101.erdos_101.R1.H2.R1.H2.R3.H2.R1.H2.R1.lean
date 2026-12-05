import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1

/-!
# Counting concurrent secants by proper collinear triples

If there are at most four points on a line, a fixed center lies on at most
`4 * n` ordered bichromatic secants. Pairing secants at their centers bounds
the quadruple count by `4 * n` times the total number of proper triples.
When any one curve has at most `B` real points, the same argument bounds
the quadruple count by `16 * B * n ^ 2`.
-/

-- uses note #251193
-- uses note #254477

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- A real irreducible curve that splits over the complex numbers has uniformly
boundedly many real zeros. Its real points lie on conjugate components. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ B : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ,
    Irreducible F → F.totalDegree ≤ d → ¬ Irreducible (map (algebraMap ℝ ℂ) F) →
    ∀ S : Finset ℝ², (∀ p ∈ S, eval (fun i => p i) F = 0) → S.card ≤ B

/-- The proper collinear triple estimate on absolutely irreducible curves.
The two nonassociated nonlinear curves exclude the common cubic exception
in the incidence theorem of Raz, Sharir and de Zeeuw. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ F G H : MvPolynomial (Fin 2) ℝ,
      Irreducible (map (algebraMap ℝ ℂ) F) → Irreducible (map (algebraMap ℝ ℂ) G) →
      Irreducible (map (algebraMap ℝ ℂ) H) → ¬ Associated F G →
      2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
      F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
      ∀ U V W : Finset ℝ², U.card ≤ n → V.card ≤ n → W.card ≤ n → Disjoint U V →
        (∀ u ∈ U, eval (fun i => u i) F = 0) →
        (∀ v ∈ V, eval (fun i => v i) G = 0) →
        (∀ z ∈ W, eval (fun i => z i) H = 0) →
        ((∑ z ∈ W, ((U ×ˢ V).filter (fun p =>
          z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ, p.1, p.2])).card : ℕ) : ℝ) ≤ ε * (n : ℝ) ^ 2

lemma points_on_line_le (S : Finset ℝ²) (hS : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply hS (T : Set ℝ²) (Finset.coe_subset.mpr (hT.trans (Finset.filter_subset ..)))
    T.finite_toSet (by simpa using hcard)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hT hp)).2
  exact ⟨r, hr.symm⟩

/-- Fixing the center and the first endpoint confines the second endpoint to one line.
An injective encoding lets us count with either endpoint first. -/
lemma pencil_card_le {ι : Type*} (E : Finset ι) (encode : ι → ℝ² × ℝ²)
    (hinj : Function.Injective encode) (S A : Finset ℝ²) (z : ℝ²)
    (hS : NonCollinearFor 5 (S : Set ℝ²))
    (hE : ∀ e ∈ E, (encode e).1 ∈ A ∧ (encode e).2 ∈ S ∧
      (encode e).2 ∈ line[ℝ, z, (encode e).1]) :
    E.card ≤ 4 * A.card := by
  let partners a := S.filter (fun p => p ∈ line[ℝ, z, a])
  let fiber (a : ℝ²) := ({a} : Finset ℝ²) ×ˢ partners a
  calc
    E.card ≤ (A.biUnion fiber).card := by
      apply Finset.card_le_card_of_injOn encode _ hinj.injOn
      intro e he
      obtain ⟨ha, hb, hline⟩ := hE e he
      exact Finset.mem_biUnion.mpr ⟨_, ha, Finset.mem_product.mpr
        ⟨Finset.mem_singleton_self _, Finset.mem_filter.mpr ⟨hb, hline⟩⟩⟩
    _ ≤ ∑ a ∈ A, (fiber a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ A, 4 := Finset.sum_le_sum fun a _ => by
      simpa [fiber, partners] using points_on_line_le S hS z a
    _ = 4 * A.card := by simp [Nat.mul_comm]

/-- A quadruple witnessed at z comes from an ordered pair of secants through z.
Taking a union over witnesses counts each quadruple at least once. -/
lemma count_two_secants {α β γ : Type*} (Q : Finset ((α × α) × (β × β)))
    (W : Finset γ) (P : γ → Finset (α × β)) (K : ℕ)
    (hw : ∀ q ∈ Q, ∃ z ∈ W, (q.1.1, q.2.1) ∈ P z ∧ (q.1.2, q.2.2) ∈ P z)
    (hk : ∀ z ∈ W, (P z).card ≤ K) :
    Q.card ≤ (∑ z ∈ W, (P z).card) * K := by
  classical
  let regroup (r : (α × β) × (α × β)) := ((r.1.1, r.2.1), (r.1.2, r.2.2))
  let boxes z := ((P z) ×ˢ (P z)).image regroup
  calc
    Q.card ≤ (W.biUnion boxes).card := by
      apply Finset.card_le_card
      intro q hq
      obtain ⟨z, hz, hp, hp'⟩ := hw q hq
      exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image.mpr
        ⟨((q.1.1, q.2.1), (q.1.2, q.2.2)), Finset.mem_product.mpr ⟨hp, hp'⟩, rfl⟩⟩
    _ ≤ ∑ z ∈ W, (boxes z).card := Finset.card_biUnion_le
    _ ≤ ∑ z ∈ W, (P z).card * K := by
      apply Finset.sum_le_sum
      intro z hz
      exact Finset.card_image_le.trans ((Finset.card_product _ _).le.trans
        (Nat.mul_le_mul_left _ (hk z hz)))
    _ = _ := (Finset.sum_mul ..).symm

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1.H2 := by
  intro hsplit hinc d η hη
  obtain ⟨B, hB⟩ := hsplit d
  obtain ⟨N, hN⟩ := hinc d (η / 4) (by positivity)
  refine ⟨max N ⌈16 * (B : ℝ) / η⌉₊, ?_⟩
  intro n hn F G H hF hG hH hFG hF₂ hG₂ hH₂ hFd hGd hHd U V W hU hV hW hdisj hcap hUF hVG hWH
  let S := U ∪ V ∪ W
  let P (z : ℝ²) := (U ×ˢ V).filter (fun p => z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ, p.1, p.2])
  have pencil (z : ℝ²) : (P z).card ≤ 4 * U.card ∧ (P z).card ≤ 4 * V.card := by
    constructor
    · apply pencil_card_le _ id Function.injective_id S U z hcap
      intro p hp
      obtain ⟨hpUV, hzu, _, hline⟩ := Finset.mem_filter.mp hp
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp hpUV
      refine ⟨hu, Finset.mem_union_left _ (Finset.mem_union_right _ hv), ?_⟩
      change p.2 ∈ line[ℝ, z, p.1]
      rw [affineSpan_pair_eq_of_mem_of_mem_of_ne hline (left_mem_affineSpan_pair _ _ _) hzu]
      exact right_mem_affineSpan_pair _ _ _
    · apply pencil_card_le _ Prod.swap Prod.swap_injective S V z hcap
      intro p hp
      obtain ⟨hpUV, _, hzv, hline⟩ := Finset.mem_filter.mp hp
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp hpUV
      refine ⟨hv, Finset.mem_union_left _ (Finset.mem_union_left _ hu), ?_⟩
      change p.1 ∈ line[ℝ, z, p.2]
      rw [affineSpan_pair_eq_of_mem_of_mem_of_ne hline (right_mem_affineSpan_pair _ _ _) hzv]
      exact left_mem_affineSpan_pair _ _ _
  have pinned (z : ℝ²) : (P z).card ≤ 4 * n :=
    (pencil z).1.trans (Nat.mul_le_mul_left _ hU)
  have small (hs : U.card ≤ B ∨ V.card ≤ B ∨ W.card ≤ B) :
      ((∑ z ∈ W, (P z).card : ℕ) : ℝ) ≤ η / 4 * (n : ℝ) ^ 2 := by
    have sum_bound (m : ℕ) (hm : ∀ z ∈ W, (P z).card ≤ m) :
        (∑ z ∈ W, (P z).card) ≤ W.card * m := by
      simpa using Finset.sum_le_sum hm
    have ht : (∑ z ∈ W, (P z).card) ≤ 4 * B * n := by
      rcases hs with hu | hv | hw
      · exact (sum_bound _ (fun z _ => (pencil z).1)).trans (by
          calc W.card * (4 * U.card) ≤ n * (4 * B) := by gcongr
               _ = _ := by ring)
      · exact (sum_bound _ (fun z _ => (pencil z).2)).trans (by
          calc W.card * (4 * V.card) ≤ n * (4 * B) := by gcongr
               _ = _ := by ring)
      · exact (sum_bound _ (fun z _ => pinned z)).trans (by
          calc W.card * (4 * n) ≤ B * (4 * n) := by gcongr
               _ = _ := by ring)
    have hscale : 16 * (B : ℝ) ≤ (n : ℝ) * η := by
      apply (div_le_iff₀ hη).mp
      exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
    calc
      _ ≤ 4 * (B : ℝ) * n := by exact_mod_cast ht
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg (α := ℝ) n)]
  have htotal : ((∑ z ∈ W, (P z).card : ℕ) : ℝ) ≤ η / 4 * (n : ℝ) ^ 2 := by
    by_cases hf : Irreducible (map (algebraMap ℝ ℂ) F)
    · by_cases hg : Irreducible (map (algebraMap ℝ ℂ) G)
      · by_cases hh : Irreducible (map (algebraMap ℝ ℂ) H)
        · exact hN n ((le_max_left ..).trans hn) F G H hf hg hh hFG hF₂ hG₂ hH₂ hFd hGd hHd
            U V W hU hV hW hdisj hUF hVG hWH
        · exact small (Or.inr (Or.inr (hB H hH hHd hh W hWH)))
      · exact small (Or.inr (Or.inl (hB G hG hGd hg V hVG)))
    · exact small (Or.inl (hB F hF hFd hf U hUF))
  calc
    _ ≤ ((∑ z ∈ W, (P z).card : ℕ) : ℝ) * (4 * n) := by
      norm_cast
      apply count_two_secants _ W P (4 * n) _ (fun z _ => pinned z)
      intro q hq
      obtain ⟨hmem, _, _, _, _, _, z, hz, hzu, hzv, hzu', hzv', hl, hl'⟩ := Finset.mem_filter.mp hq
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp hmem
      obtain ⟨hu₁, hu₂⟩ := Finset.mem_product.mp hu
      obtain ⟨hv₁, hv₂⟩ := Finset.mem_product.mp hv
      exact ⟨z, hz, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu₁, hv₁⟩, hzu, hzv, hl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu₂, hv₂⟩, hzu', hzv', hl'⟩⟩
    _ ≤ (η / 4 * (n : ℝ) ^ 2) * (4 * n) := mul_le_mul_of_nonneg_right htotal (by positivity)
    _ = η * (n : ℝ) ^ 3 := by ring

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R1
