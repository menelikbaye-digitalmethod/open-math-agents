import FormalConjectures.ErdosProblems.«101»

/-!
# Oriented-matroid chirotope, Grassmann-Plücker syzygy, and convex-ordered linear-space sparsity

Reduces `Erdos101.erdos_101` to the oriented-matroid chirotope and convex order-type
geometry of finite planar point sets `S ⊆ ℝ²`.

Unconditionally proved below:
1. Alternating `S_3`-antisymmetry (`chirotope_swap_last`, `chirotope_cyclic`), the exact
   four-point affine boundary identity (`chirotope_affine_syzygy`), and the five-point
   three-term Grassmann-Plücker syzygy (`grassmann_plucker_syzygy`) for the signed-area
   chirotope `χ(p, q, r) = (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)`.
2. Exact linear-space (`C_4`-free) four-block uniqueness (`four_block_unique_of_two_common`):
   in any five-free point set `S ⊆ ℝ²`, two zero-chirotope four-element subsets sharing at
   least two distinct points must coincide.
3. Canonical open-segment betweenness ordering (`collinear_four_canonical_order`): every
   zero-chirotope four-element subset `F ⊆ ℝ²` (including vertical lines, with no coordinate
   exceptions) admits an explicit strict convex ordering `(p0, p1, p2, p3)` with
   `0 < t1 < t2 < 1`, `p1 = (1 - t1) • p0 + t1 • p3`, and `p2 = (1 - t2) • p0 + t2 • p3`.

This splits `Erdos101.erdos_101` into:
- `H1`: minimum-degree canonically convex-ordered four-block linear-space core extraction;
- `H2`: subquadratic sparsity of minimum-degree five-free, `C_4`-free, canonically
  convex-ordered four-tuple linear spaces satisfying the Grassmann-Plücker syzygy.
-/

namespace OMA.R_Erdos101_erdos_101_R12

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset

/-- Minimum-degree canonically convex-ordered four-block linear-space core extraction: from
any sufficiently large five-free planar set `S ⊆ ℝ²` carrying `≥ δ |S|^2` zero-chirotope
four-element subsets `L`, extract a linear-sized core `S' ⊆ S` and a `C_4`-free family `Q'`
of canonically convex-ordered four-tuples `(p0, p1, p2, p3)` with `|Q'| ≥ η |S'|^2` and
every `p ∈ S'` lying in at least `η |S'|` quadruples of `Q'`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (L : Finset (Finset ℝ²)), N ≤ S.card →
      (∀ G : Finset ℝ², G ⊆ S → G.card = 5 →
        ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G,
          (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0)) →
      (∀ F ∈ L, F ⊆ S ∧ F.card = 4 ∧
        ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F,
          (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0) →
      δ * (S.card : ℝ) ^ 2 ≤ L.card →
      ∃ (S' : Finset ℝ²) (Q' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
        S' ⊆ S ∧
        η * (S.card : ℝ) ≤ S'.card ∧
        η * (S'.card : ℝ) ^ 2 ≤ Q'.card ∧
        (∀ q ∈ Q',
          q.1 ∈ S' ∧ q.2.1 ∈ S' ∧ q.2.2.1 ∈ S' ∧ q.2.2.2 ∈ S' ∧
          q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
          q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 ∧
          ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
            q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2 ∧
            q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2) ∧
        (∀ q ∈ Q', ∀ r ∈ Q',
          2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
               ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r) ∧
        (∀ p ∈ S', η * (S'.card : ℝ) ≤
          (Q'.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card)

/-- Sparsity of minimum-degree five-free, `C_4`-free, canonically convex-ordered four-tuple
linear spaces in `ℝ²` satisfying the five-point Grassmann-Plücker syzygy. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)), N ≤ S.card →
      (∀ G : Finset ℝ², G ⊆ S → G.card = 5 →
        ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G,
          (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0)) →
      (∀ o ∈ S, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
        ((a 0 - o 0) * (b 1 - o 1) - (a 1 - o 1) * (b 0 - o 0)) *
          ((c 0 - o 0) * (d 1 - o 1) - (c 1 - o 1) * (d 0 - o 0)) -
        ((a 0 - o 0) * (c 1 - o 1) - (a 1 - o 1) * (c 0 - o 0)) *
          ((b 0 - o 0) * (d 1 - o 1) - (b 1 - o 1) * (d 0 - o 0)) +
        ((a 0 - o 0) * (d 1 - o 1) - (a 1 - o 1) * (d 0 - o 0)) *
          ((b 0 - o 0) * (c 1 - o 1) - (b 1 - o 1) * (c 0 - o 0)) = 0) →
      (∀ q ∈ Q,
        q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
        q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
        q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 ∧
        ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
          q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2 ∧
          q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2) →
      (∀ q ∈ Q, ∀ r ∈ Q,
        2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
             ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r) →
      (∀ p ∈ S, η * (S.card : ℝ) ≤
        (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card) →
      (Q.card : ℝ) < η * (S.card : ℝ) ^ 2

/-- Antisymmetry of the planar signed-area chirotope under swapping the last two arguments. -/
theorem chirotope_swap_last (p q r : ℝ²) :
    (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) =
    - ((r 0 - p 0) * (q 1 - p 1) - (r 1 - p 1) * (q 0 - p 0)) := by
  ring

/-- Cyclic invariance of the planar signed-area chirotope. -/
theorem chirotope_cyclic (p q r : ℝ²) :
    (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) =
    (r 0 - q 0) * (p 1 - q 1) - (r 1 - q 1) * (p 0 - q 0) := by
  ring

/-- Exact four-point affine boundary syzygy for the planar signed-area chirotope. -/
theorem chirotope_affine_syzygy (a b c d : ℝ²) :
    ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) -
    ((b 0 - a 0) * (d 1 - a 1) - (b 1 - a 1) * (d 0 - a 0)) +
    ((c 0 - a 0) * (d 1 - a 1) - (c 1 - a 1) * (d 0 - a 0)) -
    ((c 0 - b 0) * (d 1 - b 1) - (c 1 - b 1) * (d 0 - b 0)) = 0 := by
  ring

/-- Exact five-point three-term Grassmann-Plücker syzygy for the rank-3 oriented matroid of `ℝ²`. -/
theorem grassmann_plucker_syzygy (o a b c d : ℝ²) :
    ((a 0 - o 0) * (b 1 - o 1) - (a 1 - o 1) * (b 0 - o 0)) *
      ((c 0 - o 0) * (d 1 - o 1) - (c 1 - o 1) * (d 0 - o 0)) -
    ((a 0 - o 0) * (c 1 - o 1) - (a 1 - o 1) * (c 0 - o 0)) *
      ((b 0 - o 0) * (d 1 - o 1) - (b 1 - o 1) * (d 0 - o 0)) +
    ((a 0 - o 0) * (d 1 - o 1) - (a 1 - o 1) * (d 0 - o 0)) *
      ((b 0 - o 0) * (c 1 - o 1) - (b 1 - o 1) * (c 0 - o 0)) = 0 := by
  ring

/-- Projection coordinate recovery on any line determined by distinct `u, v ∈ ℝ²`:
whenever `χ(u, v, x) = 0`, `x` is reconstructed exactly as `u + t • (v - u)`. -/
lemma eq_add_proj_smul_of_chirotope_zero {u v x : ℝ²} (huv : u ≠ v)
    (hdet : (v 0 - u 0) * (x 1 - u 1) - (v 1 - u 1) * (x 0 - u 0) = 0) :
    let d : ℝ² := v - u
    let n2 : ℝ := (d 0) ^ 2 + (d 1) ^ 2
    let t : ℝ := ((x 0 - u 0) * d 0 + (x 1 - u 1) * d 1) / n2
    0 < n2 ∧ x = u + t • d := by
  intro d n2 t
  have hpos : 0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
    by_contra hle
    apply huv
    ext i; fin_cases i
    · exact (sub_eq_zero.mp (by nlinarith : v 0 - u 0 = 0)).symm
    · exact (sub_eq_zero.mp (by nlinarith : v 1 - u 1 = 0)).symm
  have hpos_n2 : 0 < n2 := by
    dsimp only [n2, d]
    simpa only [PiLp.sub_apply] using hpos
  refine ⟨hpos_n2, ?_⟩
  have hne : (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 ≠ 0 := ne_of_gt hpos
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      t, n2, d, PiLp.sub_apply]
    field_simp [hne]
    linear_combination -(v 1 - u 1) * hdet
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      t, n2, d, PiLp.sub_apply]
    field_simp [hne]
    linear_combination (v 0 - u 0) * hdet

/-- Exact linear-space (`C_4`-free) four-block uniqueness: in any five-free planar point set `S`,
two zero-chirotope four-element subsets sharing two distinct points must be equal. -/
theorem four_block_unique_of_two_common {S F1 F2 : Finset ℝ²}
    (h5 : ∀ G : Finset ℝ², G ⊆ S → G.card = 5 →
      ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G,
        (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0))
    (hF1S : F1 ⊆ S) (hF1card : F1.card = 4)
    (hF1col : ∀ a ∈ F1, ∀ b ∈ F1, ∀ c ∈ F1,
      (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0)
    (hF2S : F2 ⊆ S) (hF2card : F2.card = 4)
    (hF2col : ∀ a ∈ F2, ∀ b ∈ F2, ∀ c ∈ F2,
      (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0)
    {u v : ℝ²} (huv : u ≠ v) (hu1 : u ∈ F1) (hv1 : v ∈ F1) (hu2 : u ∈ F2) (hv2 : v ∈ F2) :
    F1 = F2 := by
  by_contra hne
  have hnot_sub : ¬ F2 ⊆ F1 := by
    intro hsub
    apply hne
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  obtain ⟨w, hw2, hw1⟩ := Finset.not_subset.mp hnot_sub
  let G : Finset ℝ² := insert w F1
  have hGS : G ⊆ S := Finset.insert_subset_iff.mpr ⟨hF2S hw2, hF1S⟩
  have hGcard : G.card = 5 := by
    rw [Finset.card_insert_of_notMem hw1, hF1card]
  apply h5 G hGS hGcard
  intro a ha b hb c hc
  have hparam : ∀ x ∈ G, ∃ t : ℝ, x = u + t • (v - u) := by
    intro x hx
    have hdet : (v 0 - u 0) * (x 1 - u 1) - (v 1 - u 1) * (x 0 - u 0) = 0 := by
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact hF2col u hu2 v hv2 x hw2
      · exact hF1col u hu1 v hv1 x hx1
    have hrec := eq_add_proj_smul_of_chirotope_zero huv hdet
    exact ⟨_, hrec.2⟩
  obtain ⟨ta, rfl⟩ := hparam a ha
  obtain ⟨tb, rfl⟩ := hparam b hb
  obtain ⟨tc, rfl⟩ := hparam c hc
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
  ring

/-- Canonical convex open-segment betweenness ordering: every zero-chirotope four-element subset
`F ⊆ ℝ²` (including vertical lines, with no coordinate exceptions) can be ordered as
`F = {p0, p1, p2, p3}` with `p1 = (1 - t1) • p0 + t1 • p3` and `p2 = (1 - t2) • p0 + t2 • p3`
for strictly ordered interior barycentric parameters `0 < t1 < t2 < 1`. -/
theorem collinear_four_canonical_order {F : Finset ℝ²} (hFcard : F.card = 4)
    (hFcol : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F,
      (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0) :
    ∃ p0 p1 p2 p3 : ℝ²,
      F = {p0, p1, p2, p3} ∧
      p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 ∧
      ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
        p1 = (1 - t1) • p0 + t1 • p3 ∧
        p2 = (1 - t2) • p0 + t2 • p3 := by
  have h1lt : 1 < F.card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
  let d : ℝ² := v - u
  let n2 : ℝ := (d 0) ^ 2 + (d 1) ^ 2
  let proj : ℝ² → ℝ := fun x => ((x 0 - u 0) * d 0 + (x 1 - u 1) * d 1) / n2
  have hrec : ∀ x ∈ F, x = u + proj x • d := by
    intro x hx
    exact (eq_add_proj_smul_of_chirotope_zero huv (hFcol u hu v hv x hx)).2
  have hinj : Set.InjOn proj (F : Set ℝ²) := by
    intro x hx y hy hxy
    rw [hrec x hx, hrec y hy, hxy]
  let T : Finset ℝ := F.image proj
  have hTcard : T.card = 4 := (Finset.card_image_of_injOn hinj).trans hFcard
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  let m0 : ℝ := T.min' hTne
  let m3 : ℝ := T.max' hTne
  have hm0_mem : m0 ∈ T := Finset.min'_mem T hTne
  have hm3_mem : m3 ∈ T := Finset.max'_mem T hTne
  have hm03_lt : m0 < m3 := by
    have hle : m0 ≤ m3 := Finset.min'_le T m3 hm3_mem
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hsub : T ⊆ {m0} := by
        intro t ht
        have h1 : m0 ≤ t := Finset.min'_le T t ht
        have h2 : t ≤ m3 := Finset.le_max' T t ht
        exact Finset.mem_singleton.mpr (by linarith)
      have := Finset.card_le_card hsub
      simp [hTcard] at this
  let T' : Finset ℝ := (T.erase m0).erase m3
  have hm3_er : m3 ∈ T.erase m0 := Finset.mem_erase.mpr ⟨ne_of_gt hm03_lt, hm3_mem⟩
  have hT'card : T'.card = 2 := by
    rw [Finset.card_erase_of_mem hm3_er, Finset.card_erase_of_mem hm0_mem, hTcard]
  have hT'ne : T'.Nonempty := Finset.card_pos.mp (by omega)
  let m1 : ℝ := T'.min' hT'ne
  let m2 : ℝ := T'.max' hT'ne
  have hm1_mem' : m1 ∈ T' := Finset.min'_mem T' hT'ne
  have hm2_mem' : m2 ∈ T' := Finset.max'_mem T' hT'ne
  have hm1_mem : m1 ∈ T := Finset.erase_subset _ _ (Finset.erase_subset _ _ hm1_mem')
  have hm2_mem : m2 ∈ T := Finset.erase_subset _ _ (Finset.erase_subset _ _ hm2_mem')
  have hm1_ne0 : m1 ≠ m0 := (Finset.mem_erase.mp (Finset.erase_subset _ _ hm1_mem')).1
  have hm1_ne3 : m1 ≠ m3 := (Finset.mem_erase.mp hm1_mem').1
  have hm2_ne0 : m2 ≠ m0 := (Finset.mem_erase.mp (Finset.erase_subset _ _ hm2_mem')).1
  have hm2_ne3 : m2 ≠ m3 := (Finset.mem_erase.mp hm2_mem').1
  have hm01 : m0 < m1 := lt_of_le_of_ne (Finset.min'_le T m1 hm1_mem) hm1_ne0.symm
  have hm23 : m2 < m3 := lt_of_le_of_ne (Finset.le_max' T m2 hm2_mem) hm2_ne3
  have hm12 : m1 < m2 := by
    have hle : m1 ≤ m2 := Finset.min'_le T' m2 hm2_mem'
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hsub : T' ⊆ {m1} := by
        intro t ht
        have h1 : m1 ≤ t := Finset.min'_le T' t ht
        have h2 : t ≤ m2 := Finset.le_max' T' t ht
        exact Finset.mem_singleton.mpr (by linarith)
      have := Finset.card_le_card hsub
      simp [hT'card] at this
  obtain ⟨p0, hp0, hpm0⟩ := Finset.mem_image.mp hm0_mem
  obtain ⟨p1, hp1, hpm1⟩ := Finset.mem_image.mp hm1_mem
  obtain ⟨p2, hp2, hpm2⟩ := Finset.mem_image.mp hm2_mem
  obtain ⟨p3, hp3, hpm3⟩ := Finset.mem_image.mp hm3_mem
  have h01 : p0 ≠ p1 := fun h => by rw [h, hpm1] at hpm0; linarith
  have h02 : p0 ≠ p2 := fun h => by rw [h, hpm2] at hpm0; linarith
  have h03 : p0 ≠ p3 := fun h => by rw [h, hpm3] at hpm0; linarith
  have h12 : p1 ≠ p2 := fun h => by rw [h, hpm2] at hpm1; linarith
  have h13 : p1 ≠ p3 := fun h => by rw [h, hpm3] at hpm1; linarith
  have h23 : p2 ≠ p3 := fun h => by rw [h, hpm3] at hpm2; linarith
  have hFeq : F = {p0, p1, p2, p3} := by
    have hsub : ({p0, p1, p2, p3} : Finset ℝ²) ⊆ F := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h4 : ({p0, p1, p2, p3} : Finset ℝ²).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
      · simp [h01, h02, h03]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  let t1 : ℝ := (m1 - m0) / (m3 - m0)
  let t2 : ℝ := (m2 - m0) / (m3 - m0)
  have hden : 0 < m3 - m0 := by linarith
  have hden_ne : m3 - m0 ≠ 0 := ne_of_gt hden
  have ht1_pos : 0 < t1 := div_pos (by linarith) hden
  have ht12 : t1 < t2 := div_lt_div_of_pos_right (by linarith) hden
  have ht2_lt1 : t2 < 1 := (div_lt_one hden).mpr (by linarith)
  have hp1_eq : p1 = (1 - t1) • p0 + t1 • p3 := by
    rw [hrec p1 hp1, hrec p0 hp0, hrec p3 hp3, hpm0, hpm1, hpm3]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t1]
    field_simp [hden_ne]
    ring
  have hp2_eq : p2 = (1 - t2) • p0 + t2 • p3 := by
    rw [hrec p2 hp2, hrec p0 hp0, hrec p3 hp3, hpm0, hpm2, hpm3]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t2]
    field_simp [hden_ne]
    ring
  exact ⟨p0, p1, p2, p3, hFeq, h01, h02, h03, h12, h13, h23,
    t1, t2, ht1_pos, ht12, ht2_lt1, hp1_eq, hp2_eq⟩

lemma four_lines_finite (T : Finset ℝ²) : (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
  have hsub : linesWithPointsFor 4 (T : Set ℝ²) ⊆
      ((T ×ˢ T).image (fun pq => line[ℝ, pq.1, pq.2]) : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL
    obtain ⟨⟨a, ha, b, hb, _, rfl⟩, _⟩ := hL
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)
  exact ((T ×ˢ T).image (fun pq => line[ℝ, pq.1, pq.2])).finite_toSet.subset hsub

/-- Main reduction: oriented-matroid chirotope core extraction (`H1`) and Grassmann-Plücker
convex-ordered linear-space sparsity (`H2`) imply Erdős Problem 101. -/
theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  intro h1 h2
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨η, hη, N1, hcore⟩ := h1 ε hε
  obtain ⟨N2, hsparse⟩ := h2 η hη
  let N0 : ℕ := max N1 (⌈(N2 : ℝ) / η⌉₊ + 1)
  filter_upwards [eventually_ge_atTop N0] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hmax : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
    apply csSup_le'
    rintro b ⟨S, hcard, hfin, hS, rfl⟩
    let T : Finset ℝ² := hfin.toFinset
    have he : (T : Set ℝ²) = S := hfin.coe_toFinset
    have hTcard : T.card = n := (Set.ncard_eq_toFinset_card S hfin).symm.trans hcard
    have hTnc : NonCollinearFor 5 (T : Set ℝ²) := he.symm ▸ hS
    apply Nat.le_floor
    by_contra hgt
    push Not at hgt
    have hT5 : ∀ G : Finset ℝ², G ⊆ T → G.card = 5 →
        ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G,
          (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0) := by
      intro G hGT hG5 hGcol
      have hGcol' : Collinear ℝ (G : Set ℝ²) := by
        have h1lt : 1 < G.card := by omega
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
        rw [collinear_iff_of_mem hu]
        refine ⟨v - u, fun x hx => ?_⟩
        have hrec := eq_add_proj_smul_of_chirotope_zero huv (hGcol u hu v hv x hx)
        refine ⟨((x 0 - u 0) * (v - u) 0 + (x 1 - u 1) * (v - u) 1) /
            (((v - u) 0) ^ 2 + ((v - u) 1) ^ 2), ?_⟩
        rw [vadd_eq_add, add_comm]
        exact hrec.2
      exact hTnc (G : Set ℝ²) (Finset.coe_subset.mpr hGT) G.finite_toSet
        (by simpa [Set.ncard_coe_finset] using hG5) hGcol'
    let Lfin : Finset (AffineSubspace ℝ ℝ²) := (four_lines_finite T).toFinset
    have hLfin_card : Lfin.card = (linesWithPointsFor 4 S).ncard := by
      rw [← he, ← Set.ncard_coe_finset]
      congr 1
      exact (four_lines_finite T).coe_toFinset
    let blockOf (L : AffineSubspace ℝ ℝ²) : Finset ℝ² := T.filter (fun p => p ∈ L)
    have hblock_card : ∀ L ∈ Lfin, (blockOf L).card = 4 := by
      intro L hL
      have hL4 : L ∈ linesWithPointsFor 4 (T : Set ℝ²) := (four_lines_finite T).mem_toFinset.mp hL
      have hset : ((blockOf L : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
        ext p; simp [blockOf, and_comm]
      rw [← Set.ncard_coe_finset, hset]
      exact hL4.2
    have hblock_inj : Set.InjOn blockOf (Lfin : Set (AffineSubspace ℝ ℝ²)) := by
      intro L1 hL1 L2 hL2 heq
      have h1card : 1 < (blockOf L1).card := by rw [hblock_card L1 hL1]; omega
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h1card
      have hpL1 : p ∈ L1 := (Finset.mem_filter.mp hp).2
      have hqL1 : q ∈ L1 := (Finset.mem_filter.mp hq).2
      have hpL2 : p ∈ L2 := (Finset.mem_filter.mp (heq ▸ hp)).2
      have hqL2 : q ∈ L2 := (Finset.mem_filter.mp (heq ▸ hq)).2
      obtain ⟨⟨a1, _, b1, _, _, h1rfl⟩, _⟩ := (four_lines_finite T).mem_toFinset.mp hL1
      obtain ⟨⟨a2, _, b2, _, _, h2rfl⟩, _⟩ := (four_lines_finite T).mem_toFinset.mp hL2
      have e1 : line[ℝ, p, q] = L1 := by
        rw [← h1rfl] at hpL1 hqL1 ⊢
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL1 hqL1 hpq
      have e2 : line[ℝ, p, q] = L2 := by
        rw [← h2rfl] at hpL2 hqL2 ⊢
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL2 hqL2 hpq
      exact e1.symm.trans e2
    let B : Finset (Finset ℝ²) := Lfin.image blockOf
    have hBcard : B.card = (linesWithPointsFor 4 S).ncard :=
      (Finset.card_image_of_injOn hblock_inj).trans hLfin_card
    have hBprop : ∀ F ∈ B, F ⊆ T ∧ F.card = 4 ∧
        ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F,
          (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
      intro F hF
      obtain ⟨L, hLL, rfl⟩ := Finset.mem_image.mp hF
      refine ⟨Finset.filter_subset _ T, hblock_card L hLL, ?_⟩
      intro a ha b hb c hc
      obtain ⟨⟨u, _, v, _, _, rfl⟩, _⟩ := (four_lines_finite T).mem_toFinset.mp hLL
      obtain ⟨ta, hta⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp ha).2
      obtain ⟨tb, htb⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp hb).2
      obtain ⟨tc, htc⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp hc).2
      rw [← hta, ← htb, ← htc]
      simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      ring
    have hBge : ε * (T.card : ℝ) ^ 2 ≤ (B.card : ℝ) := by
      rw [hTcard, hBcard]; exact le_of_lt hgt
    have hTN1 : N1 ≤ T.card := by rw [hTcard]; exact (le_max_left _ _).trans hn
    obtain ⟨S', Q', hS'T, hS'ge, hQ'ge, hQ'ord, hQ'uniq, hS'deg⟩ :=
      hcore T B hTN1 hT5 hBprop hBge
    have hS'5 : ∀ G : Finset ℝ², G ⊆ S' → G.card = 5 →
        ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G,
          (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0) :=
      fun G hGS' hG5 => hT5 G (hGS'.trans hS'T) hG5
    have hS'N2 : N2 ≤ S'.card := by
      have hN2real : (N2 : ℝ) / η ≤ (T.card : ℝ) := by
        have h1 : (⌈(N2 : ℝ) / η⌉₊ : ℝ) ≤ (T.card : ℝ) := by
          have : ⌈(N2 : ℝ) / η⌉₊ ≤ T.card := by
            rw [hTcard]
            have := (le_max_right N1 (⌈(N2 : ℝ) / η⌉₊ + 1)).trans hn
            omega
          exact_mod_cast this
        exact (Nat.le_ceil _).trans h1
      have hmul : (N2 : ℝ) ≤ η * (T.card : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hN2real (le_of_lt hη)
        have heq : η * ((N2 : ℝ) / η) = (N2 : ℝ) := by field_simp [ne_of_gt hη]
        linarith
      have hleR : (N2 : ℝ) ≤ (S'.card : ℝ) := hmul.trans hS'ge
      exact_mod_cast hleR
    have hGP : ∀ o ∈ S', ∀ a ∈ S', ∀ b ∈ S', ∀ c ∈ S', ∀ d ∈ S',
        ((a 0 - o 0) * (b 1 - o 1) - (a 1 - o 1) * (b 0 - o 0)) *
          ((c 0 - o 0) * (d 1 - o 1) - (c 1 - o 1) * (d 0 - o 0)) -
        ((a 0 - o 0) * (c 1 - o 1) - (a 1 - o 1) * (c 0 - o 0)) *
          ((b 0 - o 0) * (d 1 - o 1) - (b 1 - o 1) * (d 0 - o 0)) +
        ((a 0 - o 0) * (d 1 - o 1) - (a 1 - o 1) * (d 0 - o 0)) *
          ((b 0 - o 0) * (c 1 - o 1) - (b 1 - o 1) * (c 0 - o 0)) = 0 :=
      fun o _ a _ b _ c _ d _ => grassmann_plucker_syzygy o a b c d
    have hlt := hsparse S' Q' hS'N2 hS'5 hGP hQ'ord hQ'uniq hS'deg
    exact hlt.not_ge hQ'ge
  exact (Nat.cast_le.mpr hmax).trans (Nat.floor_le (mul_nonneg hε.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R12
