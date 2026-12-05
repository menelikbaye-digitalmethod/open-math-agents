import OMAReductions.R_Erdos1086_erdos_1086_variants_raz_sharir_R2
import Mathlib

/-! References.
* O. E. Raz, M. Sharir, F. de Zeeuw, Polynomials vanishing on Cartesian products: The Elekes-Szabo theorem revisited,
  Duke Math. J. 165 (2016), no. 18, 3517-3566, doi:10.1215/00127094-3674103, arXiv:1504.05012.
  The proper collinear triple bound used here is a self-contained proof of the qualitative real-sample form of that theorem. -/

/-! Uniform bounds for unit-area triangles with a rich side and with all sides poor imply
the natural-power formulation of the Raz–Sharir estimate. The incidence and scaling
arguments are from the alternate reduction and its two proof sources. -/

namespace OMA.UnitArea1086Bounds

open Filter Asymptotics
open scoped EuclideanGeometry

/-- Rich-line unit-area triangles: unit-area triangles having at least one side whose affine line
contains at least `n^(5/9)` points of `P`. -/
def H1 : Prop :=
  open scoped Classical in
  ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Finset ℝ²,
    (((P.powersetCard 3).filter fun T =>
      (∃ p q r : ℝ², T = {p, q, r} ∧ |EuclideanGeometry.triangle_area p q r| = 1) ∧
      (∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧
        ((P.card : ℝ) ^ (5 / 9 : ℝ)) ≤
          ((P.filter fun w => w ∈ affineSpan ℝ ({u, v} : Set ℝ²)).card : ℝ))).card : ℝ) ≤
      C * (P.card : ℝ) ^ (20 / 9 : ℝ)

/-- Poor-line unit-area triangles: unit-area triangles whose every side line contains fewer than
`n^(5/9)` points of `P` (the generic Raz-Sharir polynomial-partitioning core). -/
def H2 : Prop :=
  open scoped Classical in
  ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Finset ℝ²,
    (((P.powersetCard 3).filter fun T =>
      (∃ p q r : ℝ², T = {p, q, r} ∧ |EuclideanGeometry.triangle_area p q r| = 1) ∧
      ¬ (∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧
        ((P.card : ℝ) ^ (5 / 9 : ℝ)) ≤
          ((P.filter fun w => w ∈ affineSpan ℝ ({u, v} : Set ℝ²)).card : ℝ))).card : ℝ) ≤
      C * (P.card : ℝ) ^ (20 / 9 : ℝ)

lemma triangle_area_smul (t : ℝ) (p q r : ℝ²) :
    EuclideanGeometry.triangle_area (t • p) (t • q) (t • r) =
      t ^ 2 * EuclideanGeometry.triangle_area p q r := by
  simp only [EuclideanGeometry.triangle_area, vsub_eq_sub, ← smul_sub,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

lemma abs_triangle_area_inv_sqrt {a : ℝ} (ha : 0 < a) (p q r : ℝ²) :
    |EuclideanGeometry.triangle_area ((Real.sqrt a)⁻¹ • p) ((Real.sqrt a)⁻¹ • q)
      ((Real.sqrt a)⁻¹ • r)| = 1 ↔ |EuclideanGeometry.triangle_area p q r| = a := by
  rw [triangle_area_smul, abs_mul, abs_of_nonneg (sq_nonneg _), inv_pow, Real.sq_sqrt ha.le]
  constructor
  · intro h
    calc |EuclideanGeometry.triangle_area p q r|
        = a * (a⁻¹ * |EuclideanGeometry.triangle_area p q r|) := by
          rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
      _ = a := by rw [h, mul_one]
  · intro h
    rw [h, inv_mul_cancel₀ ha.ne']

lemma triangleAreaCount_scale_to_one (P : Finset ℝ²) {a : ℝ} (ha : 0 < a) :
    Erdos1086.triangleAreaCount P a =
      Erdos1086.triangleAreaCount (P.image ((Real.sqrt a)⁻¹ • ·)) 1 := by
  classical
  let t : ℝ := (Real.sqrt a)⁻¹
  have ht : t ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 ha).ne'
  have hinj : Function.Injective (fun x : ℝ² => t • x) := smul_right_injective ℝ² ht
  unfold Erdos1086.triangleAreaCount
  refine Finset.card_bij (fun T _ => T.image (t • ·)) ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
    obtain ⟨⟨hTP, hTcard⟩, p, q, r, rfl, harea⟩ := hT
    refine ⟨⟨Finset.image_subset_image hTP, ?_⟩, t • p, t • q, t • r, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, hTcard]
    · simp
    · exact (abs_triangle_area_inv_sqrt ha p q r).2 harea
  · intro T₁ _ T₂ _ heq
    exact Finset.image_injective hinj heq
  · intro T' hT'
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT'
    obtain ⟨⟨hT'P, hT'card⟩, p', q', r', hT'eq, harea'⟩ := hT'
    obtain ⟨T, hTP, rfl⟩ := Finset.subset_image_iff.1 hT'P
    have hTcard : T.card = 3 := by
      rwa [Finset.card_image_of_injective _ hinj] at hT'card
    have hp' : p' ∈ T.image (t • ·) := by rw [hT'eq]; simp
    have hq' : q' ∈ T.image (t • ·) := by rw [hT'eq]; simp
    have hr' : r' ∈ T.image (t • ·) := by rw [hT'eq]; simp
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hp'
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hq'
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hr'
    have hTeq : T = {p, q, r} := by
      apply Finset.image_injective hinj
      simpa using hT'eq
    refine ⟨T, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨hTP, hTcard⟩, p, q, r, hTeq, (abs_triangle_area_inv_sqrt ha p q r).1 harea'⟩

lemma unit_area_bound_of_hyp (h1 : H1) (h2 : H2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Finset ℝ²,
      (Erdos1086.triangleAreaCount P 1 : ℝ) ≤ C * (P.card : ℝ) ^ (20 / 9 : ℝ) := by
  classical
  obtain ⟨C₁, hC₁, hH₁⟩ := h1
  obtain ⟨C₂, hC₂, hH₂⟩ := h2
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun P => ?_⟩
  let S := (P.powersetCard 3).filter fun T =>
    ∃ p q r : ℝ², T = {p, q, r} ∧ |EuclideanGeometry.triangle_area p q r| = 1
  let rich : Finset ℝ² → Prop := fun T =>
    ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧
      ((P.card : ℝ) ^ (5 / 9 : ℝ)) ≤
        ((P.filter fun w => w ∈ affineSpan ℝ ({u, v} : Set ℝ²)).card : ℝ)
  have hsplit : S.card = (S.filter rich).card + (S.filter fun T => ¬ rich T).card :=
    (Finset.card_filter_add_card_filter_not rich).symm
  have hS1 : S.filter rich = (P.powersetCard 3).filter fun T =>
      (∃ p q r : ℝ², T = {p, q, r} ∧ |EuclideanGeometry.triangle_area p q r| = 1) ∧ rich T := by
    ext T; simp only [S, Finset.mem_filter, and_assoc]
  have hS2 : (S.filter fun T => ¬ rich T) = (P.powersetCard 3).filter fun T =>
      (∃ p q r : ℝ², T = {p, q, r} ∧ |EuclideanGeometry.triangle_area p q r| = 1) ∧ ¬ rich T := by
    ext T; simp only [S, Finset.mem_filter, and_assoc]
  have hbound1 : ((S.filter rich).card : ℝ) ≤ C₁ * (P.card : ℝ) ^ (20 / 9 : ℝ) := by
    rw [hS1]; exact hH₁ P
  have hbound2 : ((S.filter fun T => ¬ rich T).card : ℝ) ≤ C₂ * (P.card : ℝ) ^ (20 / 9 : ℝ) := by
    rw [hS2]; exact hH₂ P
  have hcount : (Erdos1086.triangleAreaCount P 1 : ℝ) = (S.card : ℝ) := by
    unfold Erdos1086.triangleAreaCount
    congr 1
  rw [hcount, hsplit, Nat.cast_add]
  linarith

theorem uniform_bound (h1 : H1) (h2 : H2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (Erdos1086.g n : ℝ) ≤ C * (n : ℝ) ^ (20 / 9 : ℝ) := by
  obtain ⟨C, hC, hU⟩ := unit_area_bound_of_hyp h1 h2
  refine ⟨C, hC, fun n => ?_⟩
  have hg : (Erdos1086.g n : ℝ) ≤ C * (n : ℝ) ^ (20 / 9 : ℝ) := by
    unfold Erdos1086.g
    by_cases hne : {m : ℕ | ∃ (P : Finset ℝ²) (a : ℝ),
        P.card = n ∧ 0 < a ∧ Erdos1086.triangleAreaCount P a = m}.Nonempty
    · have hle : ∀ m ∈ {m : ℕ | ∃ (P : Finset ℝ²) (a : ℝ),
          P.card = n ∧ 0 < a ∧ Erdos1086.triangleAreaCount P a = m},
          (m : ℝ) ≤ C * (n : ℝ) ^ (20 / 9 : ℝ) := by
        rintro m ⟨P, a, hPcard, ha, rfl⟩
        rw [triangleAreaCount_scale_to_one P ha]
        have hinj : Function.Injective (fun x : ℝ² => (Real.sqrt a)⁻¹ • x) :=
          smul_right_injective ℝ² (inv_ne_zero (Real.sqrt_pos.2 ha).ne')
        have hcard : (P.image ((Real.sqrt a)⁻¹ • ·)).card = n := by
          rw [Finset.card_image_of_injective _ hinj, hPcard]
        simpa [hcard] using hU (P.image ((Real.sqrt a)⁻¹ • ·))
      have hnat : ∀ m ∈ {m : ℕ | ∃ (P : Finset ℝ²) (a : ℝ),
          P.card = n ∧ 0 < a ∧ Erdos1086.triangleAreaCount P a = m},
          m ≤ ⌊C * (n : ℝ) ^ (20 / 9 : ℝ)⌋₊ := fun m hm =>
        Nat.le_floor (hle m hm)
      have hsup : sSup {m : ℕ | ∃ (P : Finset ℝ²) (a : ℝ),
          P.card = n ∧ 0 < a ∧ Erdos1086.triangleAreaCount P a = m} ≤
          ⌊C * (n : ℝ) ^ (20 / 9 : ℝ)⌋₊ := csSup_le hne hnat
      exact (Nat.cast_le.2 hsup).trans (Nat.floor_le (by positivity))
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, csSup_empty]
      simp only [Nat.bot_eq_zero, Nat.cast_zero]
      positivity
  exact hg

end OMA.UnitArea1086Bounds

-- Step Erdos1086.erdos_1086.variants.raz_sharir.R1.H1: hypothesis H1 of reduction Erdos1086.erdos_1086.variants.raz_sharir.R1
-- Credit: @RiverMint78

open Finset EuclideanGeometry Filter
open scoped EuclideanGeometry

-- Each new set overlaps the earlier union in at most one point per earlier set.
private lemma sum_card_le_card_biUnion_add_sq {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (f a ∩ f b).card ≤ 1) :
    (∑ a ∈ s, (f a).card) ≤ (s.biUnion f).card + s.card ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hi : f a ∩ s.biUnion f = s.biUnion (fun b => f a ∩ f b) := by
      ext x
      simp only [mem_inter, mem_biUnion]
      aesop
    have hcard : (f a ∩ s.biUnion f).card ≤ s.card := by
      rw [hi]
      calc
        _ ≤ ∑ b ∈ s, (f a ∩ f b).card := card_biUnion_le
        _ ≤ ∑ _ ∈ s, 1 := sum_le_sum fun b hb =>
          h a (mem_insert_self a s) b (mem_insert_of_mem hb) (fun e => ha (e ▸ hb))
        _ = s.card := by simp
    have hind := ih (fun x hx y hy hxy => h x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy)
    have hcnt := card_union_add_card_inter (f a) (s.biUnion f)
    rw [sum_insert ha, biUnion_insert, card_insert_of_notMem ha]
    nlinarith

-- A family of m rich sets would already require at least m² points.
private lemma rich_cover_sum {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → Finset β) (P : Finset β) (m : ℕ) (hsmall : P.card < m ^ 2)
    (hsub : ∀ a ∈ s, f a ⊆ P) (hrich : ∀ a ∈ s, 2 * m ≤ (f a).card)
    (hpair : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (f a ∩ f b).card ≤ 1) :
    (∑ a ∈ s, (f a).card) ≤ 2 * P.card := by
  classical
  have est (t : Finset α) (ht : t ⊆ s) :
      2 * m * t.card ≤ (∑ a ∈ t, (f a).card) ∧
      (∑ a ∈ t, (f a).card) ≤ P.card + t.card ^ 2 := by
    constructor
    · simpa [mul_comm] using (sum_le_sum (s := t) fun a ha => hrich a (ht ha))
    · have hc : (t.biUnion f).card ≤ P.card :=
        card_le_card (fun _ hx => by
          obtain ⟨a, ha, hx⟩ := mem_biUnion.mp hx
          exact hsub a (ht ha) hx)
      exact (sum_card_le_card_biUnion_add_sq t f fun a ha b hb => hpair a (ht ha) b (ht hb)).trans
        (Nat.add_le_add_right hc _)
  have ht : s.card < m := by
    by_contra! h
    obtain ⟨t, hts, ht⟩ := exists_subset_card_eq h
    obtain ⟨hlo, hhi⟩ := est t hts
    rw [ht] at hlo hhi
    nlinarith
  obtain ⟨hlo, hhi⟩ := est s (Subset.refl s)
  have hsq := Nat.mul_le_mul_left s.card ht.le
  nlinarith

private lemma area_on_line_map (a b r : ℝ²) (s t : ℝ) :
    triangle_area (AffineMap.lineMap a b s) (AffineMap.lineMap a b t) r =
    (t - s) * triangle_area a b r := by
  simp [triangle_area_eq_det, Matrix.det_fin_three, AffineMap.lineMap_apply_module',
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma area_inj_on_line {a b p r q q' : ℝ²}
    (hp : p ∈ affineSpan ℝ ({a, b} : Set ℝ²))
    (hq : q ∈ affineSpan ℝ ({a, b} : Set ℝ²))
    (hq' : q' ∈ affineSpan ℝ ({a, b} : Set ℝ²))
    (h : triangle_area p q r = triangle_area p q' r)
    (hn : triangle_area p q r ≠ 0) : q = q' := by
  obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  obtain ⟨t', rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq'
  rw [area_on_line_map, area_on_line_map] at h
  rw [area_on_line_map] at hn
  have nz : triangle_area a b r ≠ 0 := (mul_ne_zero_iff.mp hn).2
  exact congrArg (AffineMap.lineMap a b) (sub_left_inj.mp (mul_right_cancel₀ nz h))

private lemma area_abs_of_triple_eq {a b c p q r : ℝ²}
    (h : ({a, b, c} : Finset ℝ²) = {p, q, r})
    (hcard : ({p, q, r} : Finset ℝ²).card = 3) :
    |triangle_area a b c| = |triangle_area p q r| := by
  classical
  have hs : ({a, b, c} : Finset ℝ²).card = 3 := h ▸ hcard
  have pair_le (x y : ℝ²) : ({x, y} : Finset ℝ²).card ≤ 2 :=
    (Finset.card_insert_le x {y}).trans (by simp)
  have hab : a ≠ b := by
    intro e
    subst b
    rw [Finset.insert_idem] at hs
    have := pair_le a c
    omega
  have hac : a ≠ c := by
    intro e
    subst c
    rw [Finset.insert_comm a b ({a} : Finset ℝ²),
      show (insert a {a} : Finset ℝ²) = {a} by simp] at hs
    have := pair_le b a
    omega
  have hbc : b ≠ c := by
    intro e
    subst c
    rw [show (insert b {b} : Finset ℝ²) = {b} by simp] at hs
    have := pair_le a b
    omega
  have left_mem (x : ℝ²) (hx : x ∈ ({a, b, c} : Finset ℝ²)) :
      x = p ∨ x = q ∨ x = r := by
    rw [h] at hx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have ha := left_mem a (by simp)
  have hb := left_mem b (by simp)
  have hc := left_mem c (by simp)
  rcases ha with e | e | e <;> subst a <;>
    rcases hb with e | e | e <;> subst b <;>
    rcases hc with e | e | e <;> subst c <;>
    try contradiction
  all_goals
    rw [← sq_eq_sq_iff_abs_eq_abs] <;>
      simp [triangle_area_eq_det, Matrix.det_fin_three] <;> ring

private noncomputable def spanLine (u v : ℝ²) : AffineSubspace ℝ ℝ² := affineSpan ℝ ({u, v} : Set ℝ²)

private lemma count_partners (u v p r : ℝ²) (S : Finset ℝ²)
    (hp : p ∈ spanLine u v) (hS : ∀ q ∈ S, q ∈ spanLine u v) :
    (S.filter (fun q => |triangle_area p q r| = 1)).card ≤ 2 := by
  classical
  let B := S.filter (fun q => |triangle_area p q r| = 1)
  calc
    B.card ≤ ({(1 : ℝ), -1} : Finset ℝ).card := by
      apply card_le_card_of_injOn (fun q => triangle_area p q r)
      · intro q hq
        have ha := (mem_filter.mp hq).2
        simpa using (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ha
      · intro q hq q' hq' heq
        obtain ⟨hqS, hqA⟩ := mem_filter.mp hq
        exact area_inj_on_line hp (hS q hqS) (hS q' (mem_filter.mp hq').1) heq
          (fun hz => by simp [hz] at hqA)
    _ ≤ 2 := card_le_two

open scoped Classical in
private lemma rich_triangles_le {P : Finset ℝ²} (m : ℕ) (hsmall : P.card < m ^ 2)
    (hm : (2 * m : ℝ) ≤ (P.card : ℝ) ^ (5 / 9 : ℝ)) :
    ((P.powersetCard 3).filter fun T =>
      (∃ p q r : ℝ², T = {p, q, r} ∧ |triangle_area p q r| = 1) ∧
      (∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧
        ((P.card : ℝ) ^ (5 / 9 : ℝ)) ≤
          ((P.filter fun w => w ∈ affineSpan ℝ ({u, v} : Set ℝ²)).card : ℝ))).card ≤
    4 * P.card ^ 2 := by
  classical
  let pts (l : AffineSubspace ℝ ℝ²) := P.filter fun w => w ∈ l
  let lines := (P.offDiag.image (fun uv => spanLine uv.1 uv.2)).filter
    (fun l => (P.card : ℝ) ^ (5 / 9 : ℝ) ≤ ((pts l).card : ℝ))
  let choices (l : AffineSubspace ℝ ℝ²) (pr : ℝ² × ℝ²) : Finset (Finset ℝ²) :=
    ((pts l).filter fun q => |triangle_area pr.1 q pr.2| = 1).image
      (fun q => {pr.1, q, pr.2})
  -- An apex and a base vertex leave at most two partners on a fixed line.
  let cover (l : AffineSubspace ℝ ℝ²) := ((pts l) ×ˢ P).biUnion (choices l)
  have hline (l : AffineSubspace ℝ ℝ²) (hl : l ∈ lines) : ∃ u v, l = spanLine u v := by
    obtain ⟨⟨u,v⟩, _, h⟩ := mem_image.mp (mem_filter.mp hl).1
    exact ⟨u, v, h.symm⟩
  have hpts (l : AffineSubspace ℝ ℝ²) : pts l ⊆ P := filter_subset _ _
  have hpts_line {l : AffineSubspace ℝ ℝ²} {p : ℝ²} (hp : p ∈ pts l) : p ∈ l :=
    (mem_filter.mp hp).2
  have hcount : (∑ l ∈ lines, (pts l).card) ≤ 2 * P.card := by
    apply rich_cover_sum lines pts P m hsmall (fun l _ => hpts l)
    · intro l hl
      exact_mod_cast hm.trans (mem_filter.mp hl).2
    · intro l hl l' hl' hne
      apply card_le_one_iff.mpr
      intro p p' hp hp'
      by_contra hpp'
      obtain ⟨u, v, rfl⟩ := hline l hl
      obtain ⟨u', v', rfl⟩ := hline l' hl'
      obtain ⟨hp1, hp2⟩ := mem_inter.mp hp
      obtain ⟨hp1', hp2'⟩ := mem_inter.mp hp'
      exact hne ((affineSpan_pair_eq_of_mem_of_mem_of_ne (hpts_line hp1) (hpts_line hp1') hpp').symm.trans
        (affineSpan_pair_eq_of_mem_of_mem_of_ne (hpts_line hp2) (hpts_line hp2') hpp'))
  have hcover_size (l : AffineSubspace ℝ ℝ²) (hl : l ∈ lines) :
      (cover l).card ≤ (2 * P.card) * (pts l).card := by
    calc
      _ ≤ ∑ pr ∈ (pts l) ×ˢ P, (choices l pr).card := card_biUnion_le
      _ ≤ ∑ _ ∈ (pts l) ×ˢ P, 2 := by
        apply sum_le_sum
        intro pr hpr
        obtain ⟨u, v, rfl⟩ := hline l hl
        exact card_image_le.trans (count_partners u v pr.1 pr.2 (pts (spanLine u v))
          (hpts_line (mem_product.mp hpr).1) (fun _ => hpts_line))
      _ = _ := by simp [card_product, mul_assoc, mul_comm]
  calc
    _ ≤ (lines.biUnion cover).card := by
      apply card_le_card
      intro T hT
      obtain ⟨hT0, ⟨a,b,c,hT1,hA⟩, ⟨u,hu,v,hv,huv,hrich⟩⟩ := mem_filter.mp hT
      obtain ⟨hTP,hcard⟩ := mem_powersetCard.mp hT0
      let l := spanLine u v
      have hl : l ∈ lines := mem_filter.mpr ⟨mem_image.mpr
        ⟨(u,v), mem_offDiag.mpr ⟨hTP hu, hTP hv, huv⟩, rfl⟩, hrich⟩
      have hthird : (T \ {u,v}).Nonempty := by
        by_contra! hempty
        have hsub : T ⊆ {u,v} := sdiff_eq_empty_iff_subset.mp hempty
        have hbad := card_le_card hsub
        simp [hcard, huv] at hbad
      obtain ⟨r, hrT⟩ := hthird
      obtain ⟨hr, hruv⟩ := mem_sdiff.mp hrT
      have hru : r ≠ u := fun h => hruv (by simp [h])
      have hrv : r ≠ v := fun h => hruv (by simp [h])
      have hTr : T = {u,v,r} := by
        symm
        apply eq_of_subset_of_card_le
        · simp [insert_subset, hu, hv, hr]
        · simp [hcard, huv, hru.symm, hrv.symm]
      have hArea : |triangle_area u v r| = 1 := by
        rw [← area_abs_of_triple_eq (hT1.symm.trans hTr) (hTr ▸ hcard)]
        exact hA
      have hpu : u ∈ pts l := mem_filter.mpr ⟨hTP hu, left_mem_affineSpan_pair ℝ u v⟩
      have hpv : v ∈ pts l := mem_filter.mpr ⟨hTP hv, right_mem_affineSpan_pair ℝ u v⟩
      exact mem_biUnion.mpr ⟨l, hl, mem_biUnion.mpr ⟨(u,r), mem_product.mpr ⟨hpu,hTP hr⟩,
        mem_image.mpr ⟨v, mem_filter.mpr ⟨hpv,hArea⟩, hTr.symm⟩⟩⟩
    _ ≤ ∑ l ∈ lines, (cover l).card := card_biUnion_le
    _ ≤ ∑ l ∈ lines, (2 * P.card) * (pts l).card := sum_le_sum hcover_size
    _ = (2 * P.card) * (∑ l ∈ lines, (pts l).card) := by rw [mul_sum]
    _ ≤ (2 * P.card) * (2 * P.card) := Nat.mul_le_mul_left _ hcount
    _ = 4 * P.card ^ 2 := by ring

set_option maxHeartbeats 500000 in
theorem OMA.UnitArea1086Bounds.case1 : OMA.UnitArea1086Bounds.H1 := by
  classical
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 18 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (4 : ℝ)))
  refine ⟨(N : ℝ) + 4, by positivity, ?_⟩
  intro P
  let T := (P.powersetCard 3).filter fun T =>
    (∃ p q r : ℝ², T = {p, q, r} ∧ |triangle_area p q r| = 1) ∧
    (∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧
      ((P.card : ℝ) ^ (5 / 9 : ℝ)) ≤
        ((P.filter fun w => w ∈ affineSpan ℝ ({u, v} : Set ℝ²)).card : ℝ))
  change (T.card : ℝ) ≤ ((N : ℝ) + 4) * (P.card : ℝ) ^ (20 / 9 : ℝ)
  by_cases hzero : P.card = 0
  · have hT : T.card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun t ht => by
      have hs := (mem_powersetCard.mp (mem_filter.mp ht).1)
      have hb := card_le_card hs.1
      omega))
    simp only [hT, Nat.cast_zero]
    positivity
  have hn : 1 ≤ (P.card : ℝ) := by exact_mod_cast (show 1 ≤ P.card by omega)
  have hpow : (P.card : ℝ)^2 ≤ (P.card : ℝ) ^ (20 / 9 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  by_cases hlarge : N ≤ P.card
  · let m := P.card.sqrt + 1
    have hsmall : P.card < m ^ 2 := Nat.lt_succ_sqrt' _
    have hsqrt : (P.card.sqrt : ℝ) ≤ Real.sqrt (P.card : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast Nat.sqrt_le' P.card
    have hsqrt_one : 1 ≤ Real.sqrt (P.card : ℝ) := by
      simpa using Real.sqrt_le_sqrt hn
    have hm : (2 * m : ℝ) ≤ (P.card : ℝ) ^ (5 / 9 : ℝ) := by
      calc
        _ ≤ 4 * Real.sqrt (P.card : ℝ) := by dsimp [m]; push_cast; linarith
        _ ≤ (P.card : ℝ) ^ (1 / 18 : ℝ) * Real.sqrt (P.card : ℝ) :=
          mul_le_mul_of_nonneg_right (hN _ hlarge) (Real.sqrt_nonneg _)
        _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]; norm_num
    have hbound : T.card ≤ 4 * P.card ^ 2 := rich_triangles_le m hsmall hm
    calc
      _ ≤ 4 * (P.card : ℝ) ^ 2 := by exact_mod_cast hbound
      _ ≤ ((N : ℝ) + 4) * (P.card : ℝ) ^ (20 / 9 : ℝ) := by
        exact mul_le_mul (le_add_of_nonneg_left (Nat.cast_nonneg N)) hpow (sq_nonneg _) (by positivity)
  · have hbound : T.card ≤ P.card ^ 3 := by
      calc
        _ ≤ (P.powersetCard 3).card := card_filter_le _ _
        _ = P.card.choose 3 := card_powersetCard _ _
        _ ≤ _ := Nat.choose_le_pow _ _
    have hsmall : (P.card : ℝ) ≤ N := by exact_mod_cast (show P.card ≤ N by omega)
    calc
      _ ≤ (P.card : ℝ) ^ 3 := by exact_mod_cast hbound
      _ ≤ (N : ℝ) * (P.card : ℝ) ^ 2 := by
        rw [pow_succ, mul_comm ((P.card : ℝ) ^ 2)]
        exact mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ ≤ ((N : ℝ) + 4) * (P.card : ℝ) ^ (20 / 9 : ℝ) := by
        exact mul_le_mul (le_add_of_nonneg_right (by norm_num)) hpow (sq_nonneg _) (by positivity)

namespace OMA.UnitArea1086

open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical

def bracket (u v : ℝ²) : ℝ := u 0 * v 1 - u 1 * v 0

lemma bracket_self (u : ℝ²) : bracket u u = 0 := by simp [bracket, mul_comm]

lemma bracket_sub_right (u v w : ℝ²) : bracket u (v - w) = bracket u v - bracket u w := by
  simp [bracket, PiLp.sub_apply]
  ring

lemma bracket_smul_right (u v : ℝ²) (t : ℝ) : bracket u (t • v) = t * bracket u v := by
  simp [bracket, PiLp.smul_apply, smul_eq_mul]
  ring

lemma bracket_antisymm (u v : ℝ²) : bracket u v = -bracket v u := by
  unfold bracket
  ring

lemma bracket_smul_left (u v : ℝ²) (t : ℝ) : bracket (t • u) v = t * bracket u v := by
  simp [bracket, PiLp.smul_apply, smul_eq_mul]
  ring

lemma area_formula (p q r : ℝ²) : 2 * triangle_area p q r = bracket (q - p) (r - p) := by
  rw [triangle_area_eq_det, Matrix.det_fin_three]
  simp [bracket, PiLp.sub_apply]
  ring

lemma area_swap (p q r : ℝ²) : triangle_area q p r = -triangle_area p q r := by
  have h₁ := area_formula p q r
  have h₂ := area_formula q p r
  simp [bracket, PiLp.sub_apply] at h₁ h₂
  linarith only [h₁, h₂]

lemma area_cyclic (p q r : ℝ²) : triangle_area q r p = triangle_area p q r := by
  have h₁ := area_formula p q r
  have h₂ := area_formula q r p
  simp [bracket, PiLp.sub_apply] at h₁ h₂
  linarith only [h₁, h₂]

lemma bracket_eq_zero_iff {d w : ℝ²} (hd : d ≠ 0) :
    bracket d w = 0 ↔ ∃ t : ℝ, w = t • d := by
  constructor
  · intro h
    unfold bracket at h
    by_cases hx : d 0 = 0
    · have hy : d 1 ≠ 0 := by
        intro hy
        apply hd
        ext i
        fin_cases i <;> assumption
      have hw : w 0 = 0 := by
        rw [hx, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
        exact h.resolve_left hy
      refine ⟨w 1 / d 1, ?_⟩
      ext i
      fin_cases i
      · simp [PiLp.smul_apply, smul_eq_mul, hw, hx]
      · simp [PiLp.smul_apply, smul_eq_mul, hy]
    · refine ⟨w 0 / d 0, ?_⟩
      ext i
      fin_cases i
      · simp [PiLp.smul_apply, smul_eq_mul, hx]
      · simp only [PiLp.smul_apply, smul_eq_mul]
        change w 1 = (w 0 / d 0) * d 1
        rw [div_mul_eq_mul_div]
        apply (eq_div_iff hx).mpr
        linarith only [h]
  · rintro ⟨t, rfl⟩
    rw [bracket_smul_right, bracket_self, mul_zero]

lemma mem_span_iff {p q r : ℝ²} (hpq : p ≠ q) :
    r ∈ affineSpan ℝ ({p, q} : Set ℝ²) ↔ bracket (q - p) (r - p) = 0 := by
  rw [bracket_eq_zero_iff (sub_ne_zero.mpr hpq.symm), mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [AffineMap.lineMap_apply_module']
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, add_sub_cancel_right _ _⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, (sub_eq_iff_eq_add.mp ht).symm⟩

def apexLine (p q : ℝ²) : Set ℝ² := {r | triangle_area p q r = 1}

lemma mem_apexLine_iff (p q r : ℝ²) : r ∈ apexLine p q ↔ bracket (q - p) (r - p) = 2 := by
  rw [← area_formula]
  change triangle_area p q r = 1 ↔ 2 * triangle_area p q r = 2
  constructor <;> intro h <;> linarith only [h]

lemma apexLine_eq_span {p q r : ℝ²} (hr : r ∈ apexLine p q) :
    apexLine p q = (affineSpan ℝ ({r, r + (q - p)} : Set ℝ²) : Set ℝ²) := by
  have hpq : p ≠ q := by
    intro h
    subst q
    norm_num [mem_apexLine_iff, bracket, PiLp.zero_apply] at hr
  have hne : r ≠ r + (q - p) := by
    intro h
    apply hpq.symm
    exact sub_eq_zero.mp (add_left_cancel (by simpa using h.symm : r + (q - p) = r + 0))
  ext z
  rw [SetLike.mem_coe, mem_span_iff hne, mem_apexLine_iff, add_sub_cancel_left]
  rw [mem_apexLine_iff] at hr
  have h := bracket_sub_right (q - p) (z - p) (r - p)
  rw [sub_sub_sub_cancel_right, hr] at h
  constructor <;> intro hz <;> linarith only [h, hz]

lemma eq_of_common_apices {p q q' r s : ℝ²} (hrs : r ≠ s)
    (hr : r ∈ apexLine p q) (hs : s ∈ apexLine p q)
    (hr' : r ∈ apexLine p q') (hs' : s ∈ apexLine p q') : q = q' := by
  have slope (v : ℝ²) (h₁ : r ∈ apexLine p v) (h₂ : s ∈ apexLine p v) :
      ∃ t : ℝ, v - p = t • (s - r) := by
    rw [mem_apexLine_iff] at h₁ h₂
    apply (bracket_eq_zero_iff (sub_ne_zero.mpr hrs.symm)).mp
    simp [bracket, PiLp.sub_apply] at *
    linarith only [h₁, h₂]
  obtain ⟨t, ht⟩ := slope q hr hs
  obtain ⟨u, hu⟩ := slope q' hr' hs'
  rw [mem_apexLine_iff, ht] at hr
  rw [mem_apexLine_iff, hu] at hr'
  rw [bracket_smul_left] at hr hr'
  have hb : bracket (s - r) (r - p) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hr
    norm_num at hr
  have htu : t = u := mul_right_cancel₀ hb (hr.trans hr'.symm)
  exact sub_left_injective (show q - p = q' - p from ht.trans (htu ▸ hu.symm))

lemma target_covered (P : Finset ℝ²) :
    ((P.powersetCard 3).filter fun T =>
      ∃ p q r : ℝ², T = {p, q, r} ∧ |triangle_area p q r| = 1).card ≤
    ∑ e ∈ P.offDiag, (P.filter fun r => r ∈ apexLine e.1 e.2).card := by
  classical
  let family (e : ℝ² × ℝ²) := (P.filter fun r => r ∈ apexLine e.1 e.2).image
    (fun r => ({e.1, e.2, r} : Finset ℝ²))
  calc
    _ ≤ (P.offDiag.biUnion family).card := by
      apply card_le_card
      intro T hT
      obtain ⟨hcard, p, q, r, rfl, ha⟩ := mem_filter.mp hT
      have hsub := (mem_powersetCard.mp hcard).1
      have hp : p ∈ P := hsub (by simp)
      have hq : q ∈ P := hsub (by simp)
      have hr : r ∈ P := hsub (by simp)
      have hne : p ≠ q := by
        intro h
        have hc := (mem_powersetCard.mp hcard).2
        simp [h] at hc
        have hle : ({q, r} : Finset ℝ²).card ≤ 2 := card_le_two
        omega
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ha with ha | ha
      · exact mem_biUnion.mpr ⟨(p, q), mem_offDiag.mpr ⟨hp, hq, hne⟩,
          mem_image.mpr ⟨r, mem_filter.mpr ⟨hr, ha⟩, rfl⟩⟩
      · have hs : triangle_area q p r = 1 := by rw [area_swap, ha]; norm_num
        exact mem_biUnion.mpr ⟨(q, p), mem_offDiag.mpr ⟨hq, hp, hne.symm⟩,
          mem_image.mpr ⟨r, mem_filter.mpr ⟨hr, hs⟩, insert_comm _ _ _⟩⟩
    _ ≤ ∑ e ∈ P.offDiag, (family e).card := card_biUnion_le
    _ ≤ _ := sum_le_sum fun _ _ => card_image_le

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical

lemma shift_apex {p q r : ℝ²} (hr : r ∈ apexLine p q) :
    r + (q - p) ∈ apexLine p q := by
  rw [mem_apexLine_iff] at hr ⊢
  have he : bracket (q - p) ((r + (q - p)) - p) = bracket (q - p) (r - p) := by
    simp [bracket, PiLp.add_apply, PiLp.sub_apply]
    ring
  exact he.trans hr

/-- Coincident signed apex lines give a projective relation between the base endpoints. -/
lemma offset_eq_formula {p u q v r : ℝ²} (hp : p ≠ u)
    (hr : r ∈ apexLine p u) (he : apexLine p u = apexLine q v) :
    let den := 2 - bracket (u - p) (q - p)
    den ≠ 0 ∧ v = q + (2 / den) • (u - p) := by
  dsimp
  have hq : r ∈ apexLine q v := he ▸ hr
  have hq' : r + (u - p) ∈ apexLine q v := he ▸ (shift_apex hr)
  rw [mem_apexLine_iff] at hr hq hq'
  have hparallel : bracket (u - p) (v - q) = 0 := by
    simp [bracket, PiLp.add_apply, PiLp.sub_apply] at hq hq' ⊢
    linarith only [hq, hq']
  obtain ⟨t, ht⟩ := (bracket_eq_zero_iff (sub_ne_zero.mpr hp.symm)).mp hparallel
  rw [ht, bracket_smul_left] at hq
  have hrel := bracket_sub_right (u - p) (r - p) (q - p)
  rw [sub_sub_sub_cancel_right, hr] at hrel
  rw [hrel] at hq
  have hden : 2 - bracket (u - p) (q - p) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hq
    norm_num at hq
  refine ⟨hden, ?_⟩
  have htd := (eq_div_iff hden).mpr hq
  rw [htd] at ht
  exact (sub_eq_iff_eq_add.mp ht).trans (add_comm _ _)

lemma collinear_offset_eq {p u q v r : ℝ²} (hp : p ≠ u)
    (hr : r ∈ apexLine p u) (he : apexLine p u = apexLine q v)
    (hq : q ∈ affineSpan ℝ ({p, u} : Set ℝ²)) : v = q + (u - p) := by
  obtain ⟨_, hv⟩ := offset_eq_formula hp hr he
  rw [mem_span_iff hp] at hq
  simpa [hq] using hv

noncomputable def depth (P : Finset ℝ²) (L : Set ℝ²) : ℕ :=
  (P.filter fun r => r ∈ L).card

noncomputable def baseDepth (P : Finset ℝ²) (e : ℝ² × ℝ²) : ℕ :=
  depth P (affineSpan ℝ ({e.1, e.2} : Set ℝ²) : Set ℝ²)

def offset (e : ℝ² × ℝ²) : Set ℝ² := apexLine e.1 e.2

/-- Retain pairs with a small baseline and at least one possible apex. -/
noncomputable def bases (P : Finset ℝ²) (m : ℕ) : Finset (ℝ² × ℝ²) :=
  P.offDiag.filter fun e => baseDepth P e < m ∧ 0 < depth P (offset e)

noncomputable def offsets (P : Finset ℝ²) (m : ℕ) : Finset (Set ℝ²) :=
  (bases P m).image offset

noncomputable def weight (P : Finset ℝ²) (m : ℕ) (L : Set ℝ²) : ℕ :=
  ((bases P m).filter fun e => offset e = L).card

lemma offset_nonempty_on_bases {P : Finset ℝ²} {m : ℕ} {e : ℝ² × ℝ²}
    (he : e ∈ bases P m) : ∃ r ∈ P, r ∈ offset e := by
  obtain ⟨r, hr⟩ := card_pos.mp (mem_filter.mp he).2.2
  exact ⟨r, (mem_filter.mp hr).1, (mem_filter.mp hr).2⟩

lemma weight_le_card (P : Finset ℝ²) (m : ℕ) (L : Set ℝ²) : weight P m L ≤ P.card := by
  classical
  apply card_le_card_of_injOn Prod.fst
  · intro e he
    exact (mem_offDiag.mp (mem_filter.mp (mem_filter.mp he).1).1).1
  · intro e he f hf hef
    have hel : offset e = L := (mem_filter.mp he).2
    have hfl : offset f = L := (mem_filter.mp hf).2
    have he' := (mem_filter.mp he).1
    obtain ⟨r, -, hr⟩ := offset_nonempty_on_bases he'
    have hs := shift_apex hr
    have hrs : r ≠ r + (e.2 - e.1) := by
      intro h
      have hzero : e.2 - e.1 = 0 := add_left_cancel (show r + (e.2 - e.1) = r + 0 by simpa using h.symm)
      exact (mem_offDiag.mp (mem_filter.mp he').1).2.2 (sub_eq_zero.mp hzero).symm
    have hr' : r ∈ apexLine e.1 f.2 := by
      have hmem : r ∈ offset f := by rw [hfl, ← hel]; exact hr
      simpa only [offset, ← hef] using hmem
    have hs' : r + (e.2 - e.1) ∈ apexLine e.1 f.2 := by
      have hmem : r + (e.2 - e.1) ∈ offset f := by rw [hfl, ← hel]; exact hs
      simpa only [offset, ← hef] using hmem
    exact Prod.ext hef (eq_of_common_apices hrs hr hs hr' hs')

lemma sum_weights (P : Finset ℝ²) (m : ℕ) : ∑ L ∈ offsets P m, weight P m L = (bases P m).card := by
  classical
  exact (card_eq_sum_card_fiberwise (f := offset) (fun _ he => mem_image_of_mem _ he)).symm

lemma collinear_coincidences (P : Finset ℝ²) (m : ℕ) :
    (∑ e ∈ bases P m, ((bases P m).filter fun f =>
      offset e = offset f ∧ f.1 ∈ affineSpan ℝ ({e.1, e.2} : Set ℝ²)).card) ≤
        m * P.card ^ 2 := by
  classical
  have hbound (e : ℝ² × ℝ²) (he : e ∈ bases P m) :
      ((bases P m).filter fun f =>
        offset e = offset f ∧ f.1 ∈ affineSpan ℝ ({e.1, e.2} : Set ℝ²)).card ≤
          baseDepth P e := by
    apply card_le_card_of_injOn Prod.fst
    · intro f hf
      obtain ⟨hf, -, hfline⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨(mem_offDiag.mp (mem_filter.mp hf).1).1, hfline⟩
    · intro f hf g hg hfg
      have hne := (mem_offDiag.mp (mem_filter.mp he).1).2.2
      obtain ⟨r, -, hr⟩ := offset_nonempty_on_bases he
      obtain ⟨_, hfeq, hfline⟩ := mem_filter.mp hf
      obtain ⟨_, hgeq, hgline⟩ := mem_filter.mp hg
      have hvf := collinear_offset_eq hne hr hfeq hfline
      have hvg := collinear_offset_eq hne hr hgeq hgline
      exact Prod.ext hfg (hvf.trans (by rw [← hfg] at hvg; exact hvg.symm))
  calc
    _ ≤ ∑ _ ∈ bases P m, m := sum_le_sum fun e he =>
      (hbound e he).trans (mem_filter.mp he).2.1.le
    _ = m * (bases P m).card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ ((card_filter_le _ _).trans (by rw [offDiag_card, sq]; omega))

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Finset EuclideanGeometry
open scoped EuclideanGeometry

private lemma sum_card_le_card_biUnion_add_sq {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (f a ∩ f b).card ≤ 1) :
    (∑ a ∈ s, (f a).card) ≤ (s.biUnion f).card + s.card ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hi : f a ∩ s.biUnion f = s.biUnion (fun b => f a ∩ f b) := by
      ext x
      simp only [mem_inter, mem_biUnion]
      aesop
    have hcard : (f a ∩ s.biUnion f).card ≤ s.card := by
      rw [hi]
      calc
        _ ≤ ∑ b ∈ s, (f a ∩ f b).card := card_biUnion_le
        _ ≤ ∑ _ ∈ s, 1 := sum_le_sum fun b hb =>
          h a (mem_insert_self a s) b (mem_insert_of_mem hb) (fun e => ha (e ▸ hb))
        _ = s.card := by simp
    have hind := ih (fun x hx y hy hxy => h x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy)
    have hcnt := card_union_add_card_inter (f a) (s.biUnion f)
    rw [sum_insert ha, biUnion_insert, card_insert_of_notMem ha]
    nlinarith

-- A family of m rich sets would already require at least m² points.
private lemma rich_cover_sum {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → Finset β) (P : Finset β) (m : ℕ) (hsmall : P.card < m ^ 2)
    (hsub : ∀ a ∈ s, f a ⊆ P) (hrich : ∀ a ∈ s, 2 * m ≤ (f a).card)
    (hpair : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (f a ∩ f b).card ≤ 1) :
    (∑ a ∈ s, (f a).card) ≤ 2 * P.card := by
  classical
  have est (t : Finset α) (ht : t ⊆ s) :
      2 * m * t.card ≤ (∑ a ∈ t, (f a).card) ∧
      (∑ a ∈ t, (f a).card) ≤ P.card + t.card ^ 2 := by
    constructor
    · simpa [mul_comm] using (sum_le_sum (s := t) fun a ha => hrich a (ht ha))
    · have hc : (t.biUnion f).card ≤ P.card :=
        card_le_card (fun _ hx => by
          obtain ⟨a, ha, hx⟩ := mem_biUnion.mp hx
          exact hsub a (ht ha) hx)
      exact (sum_card_le_card_biUnion_add_sq t f fun a ha b hb => hpair a (ht ha) b (ht hb)).trans
        (Nat.add_le_add_right hc _)
  have ht : s.card < m := by
    by_contra! h
    obtain ⟨t, hts, ht⟩ := exists_subset_card_eq h
    obtain ⟨hlo, hhi⟩ := est t hts
    rw [ht] at hlo hhi
    nlinarith
  obtain ⟨hlo, hhi⟩ := est s (Subset.refl s)
  have hsq := Nat.mul_le_mul_left s.card ht.le
  nlinarith

private lemma area_on_line_map (a b r : ℝ²) (s t : ℝ) :
    triangle_area (AffineMap.lineMap a b s) (AffineMap.lineMap a b t) r =
    (t - s) * triangle_area a b r := by
  simp [triangle_area_eq_det, Matrix.det_fin_three, AffineMap.lineMap_apply_module',
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma area_inj_on_line {a b p r q q' : ℝ²}
    (hp : p ∈ affineSpan ℝ ({a, b} : Set ℝ²))
    (hq : q ∈ affineSpan ℝ ({a, b} : Set ℝ²))
    (hq' : q' ∈ affineSpan ℝ ({a, b} : Set ℝ²))
    (h : triangle_area p q r = triangle_area p q' r)
    (hn : triangle_area p q r ≠ 0) : q = q' := by
  obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  obtain ⟨t', rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq'
  rw [area_on_line_map, area_on_line_map] at h
  rw [area_on_line_map] at hn
  have nz : triangle_area a b r ≠ 0 := (mul_ne_zero_iff.mp hn).2
  exact congrArg (AffineMap.lineMap a b) (sub_left_inj.mp (mul_right_cancel₀ nz h))

private lemma area_abs_of_triple_eq {a b c p q r : ℝ²}
    (h : ({a, b, c} : Finset ℝ²) = {p, q, r})
    (hcard : ({p, q, r} : Finset ℝ²).card = 3) :
    |triangle_area a b c| = |triangle_area p q r| := by
  classical
  have hs : ({a, b, c} : Finset ℝ²).card = 3 := h ▸ hcard
  have pair_le (x y : ℝ²) : ({x, y} : Finset ℝ²).card ≤ 2 :=
    (Finset.card_insert_le x {y}).trans (by simp)
  have hab : a ≠ b := by
    intro e
    subst b
    rw [Finset.insert_idem] at hs
    have := pair_le a c
    omega
  have hac : a ≠ c := by
    intro e
    subst c
    rw [Finset.insert_comm a b ({a} : Finset ℝ²),
      show (insert a {a} : Finset ℝ²) = {a} by simp] at hs
    have := pair_le b a
    omega
  have hbc : b ≠ c := by
    intro e
    subst c
    rw [show (insert b {b} : Finset ℝ²) = {b} by simp] at hs
    have := pair_le a b
    omega
  have left_mem (x : ℝ²) (hx : x ∈ ({a, b, c} : Finset ℝ²)) :
      x = p ∨ x = q ∨ x = r := by
    rw [h] at hx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have ha := left_mem a (by simp)
  have hb := left_mem b (by simp)
  have hc := left_mem c (by simp)
  rcases ha with e | e | e <;> subst a <;>
    rcases hb with e | e | e <;> subst b <;>
    rcases hc with e | e | e <;> subst c <;>
    try contradiction
  all_goals
    rw [← sq_eq_sq_iff_abs_eq_abs] <;>
      simp [triangle_area_eq_det, Matrix.det_fin_three] <;> ring

private noncomputable def spanLine (u v : ℝ²) : AffineSubspace ℝ ℝ² := affineSpan ℝ ({u, v} : Set ℝ²)

private lemma count_partners (u v p r : ℝ²) (S : Finset ℝ²)
    (hp : p ∈ spanLine u v) (hS : ∀ q ∈ S, q ∈ spanLine u v) :
    (S.filter (fun q => |triangle_area p q r| = 1)).card ≤ 2 := by
  classical
  let B := S.filter (fun q => |triangle_area p q r| = 1)
  calc
    B.card ≤ ({(1 : ℝ), -1} : Finset ℝ).card := by
      apply card_le_card_of_injOn (fun q => triangle_area p q r)
      · intro q hq
        have ha := (mem_filter.mp hq).2
        simpa using (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ha
      · intro q hq q' hq' heq
        obtain ⟨hqS, hqA⟩ := mem_filter.mp hq
        exact area_inj_on_line hp (hS q hqS) (hS q' (mem_filter.mp hq').1) heq
          (fun hz => by simp [hz] at hqA)
    _ ≤ 2 := card_le_two

open scoped Classical in
lemma rich_triangles_le {P : Finset ℝ²} (m : ℕ) (hsmall : P.card < m ^ 2) :
    ((P.powersetCard 3).filter fun T =>
      (∃ p q r : ℝ², T = {p, q, r} ∧ |triangle_area p q r| = 1) ∧
      (∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧
        2 * m ≤ (P.filter fun w => w ∈ affineSpan ℝ ({u, v} : Set ℝ²)).card)).card ≤
    4 * P.card ^ 2 := by
  classical
  let pts (l : AffineSubspace ℝ ℝ²) := P.filter fun w => w ∈ l
  let lines := (P.offDiag.image (fun uv => spanLine uv.1 uv.2)).filter
    (fun l => 2 * m ≤ (pts l).card)
  let choices (l : AffineSubspace ℝ ℝ²) (pr : ℝ² × ℝ²) : Finset (Finset ℝ²) :=
    ((pts l).filter fun q => |triangle_area pr.1 q pr.2| = 1).image
      (fun q => {pr.1, q, pr.2})
  -- An apex and a base vertex leave at most two partners on a fixed line.
  let cover (l : AffineSubspace ℝ ℝ²) := ((pts l) ×ˢ P).biUnion (choices l)
  have hline (l : AffineSubspace ℝ ℝ²) (hl : l ∈ lines) : ∃ u v, l = spanLine u v := by
    obtain ⟨⟨u,v⟩, _, h⟩ := mem_image.mp (mem_filter.mp hl).1
    exact ⟨u, v, h.symm⟩
  have hpts (l : AffineSubspace ℝ ℝ²) : pts l ⊆ P := filter_subset _ _
  have hpts_line {l : AffineSubspace ℝ ℝ²} {p : ℝ²} (hp : p ∈ pts l) : p ∈ l :=
    (mem_filter.mp hp).2
  have hcount : (∑ l ∈ lines, (pts l).card) ≤ 2 * P.card := by
    apply rich_cover_sum lines pts P m hsmall (fun l _ => hpts l)
    · intro l hl
      exact (mem_filter.mp hl).2
    · intro l hl l' hl' hne
      apply card_le_one_iff.mpr
      intro p p' hp hp'
      by_contra hpp'
      obtain ⟨u, v, rfl⟩ := hline l hl
      obtain ⟨u', v', rfl⟩ := hline l' hl'
      obtain ⟨hp1, hp2⟩ := mem_inter.mp hp
      obtain ⟨hp1', hp2'⟩ := mem_inter.mp hp'
      exact hne ((affineSpan_pair_eq_of_mem_of_mem_of_ne (hpts_line hp1) (hpts_line hp1') hpp').symm.trans
        (affineSpan_pair_eq_of_mem_of_mem_of_ne (hpts_line hp2) (hpts_line hp2') hpp'))
  have hcover_size (l : AffineSubspace ℝ ℝ²) (hl : l ∈ lines) :
      (cover l).card ≤ (2 * P.card) * (pts l).card := by
    calc
      _ ≤ ∑ pr ∈ (pts l) ×ˢ P, (choices l pr).card := card_biUnion_le
      _ ≤ ∑ _ ∈ (pts l) ×ˢ P, 2 := by
        apply sum_le_sum
        intro pr hpr
        obtain ⟨u, v, rfl⟩ := hline l hl
        exact card_image_le.trans (count_partners u v pr.1 pr.2 (pts (spanLine u v))
          (hpts_line (mem_product.mp hpr).1) (fun _ => hpts_line))
      _ = _ := by simp [card_product, mul_assoc, mul_comm]
  calc
    _ ≤ (lines.biUnion cover).card := by
      apply card_le_card
      intro T hT
      obtain ⟨hT0, ⟨a,b,c,hT1,hA⟩, ⟨u,hu,v,hv,huv,hrich⟩⟩ := mem_filter.mp hT
      obtain ⟨hTP,hcard⟩ := mem_powersetCard.mp hT0
      let l := spanLine u v
      have hl : l ∈ lines := mem_filter.mpr ⟨mem_image.mpr
        ⟨(u,v), mem_offDiag.mpr ⟨hTP hu, hTP hv, huv⟩, rfl⟩, hrich⟩
      have hthird : (T \ {u,v}).Nonempty := by
        by_contra! hempty
        have hsub : T ⊆ {u,v} := sdiff_eq_empty_iff_subset.mp hempty
        have hbad := card_le_card hsub
        simp [hcard, huv] at hbad
      obtain ⟨r, hrT⟩ := hthird
      obtain ⟨hr, hruv⟩ := mem_sdiff.mp hrT
      have hru : r ≠ u := fun h => hruv (by simp [h])
      have hrv : r ≠ v := fun h => hruv (by simp [h])
      have hTr : T = {u,v,r} := by
        symm
        apply eq_of_subset_of_card_le
        · simp [insert_subset, hu, hv, hr]
        · simp [hcard, huv, hru.symm, hrv.symm]
      have hArea : |triangle_area u v r| = 1 := by
        rw [← area_abs_of_triple_eq (hT1.symm.trans hTr) (hTr ▸ hcard)]
        exact hA
      have hpu : u ∈ pts l := mem_filter.mpr ⟨hTP hu, left_mem_affineSpan_pair ℝ u v⟩
      have hpv : v ∈ pts l := mem_filter.mpr ⟨hTP hv, right_mem_affineSpan_pair ℝ u v⟩
      exact mem_biUnion.mpr ⟨l, hl, mem_biUnion.mpr ⟨(u,r), mem_product.mpr ⟨hpu,hTP hr⟩,
        mem_image.mpr ⟨v, mem_filter.mpr ⟨hpv,hArea⟩, hTr.symm⟩⟩⟩
    _ ≤ ∑ l ∈ lines, (cover l).card := card_biUnion_le
    _ ≤ ∑ l ∈ lines, (2 * P.card) * (pts l).card := sum_le_sum hcover_size
    _ = (2 * P.card) * (∑ l ∈ lines, (pts l).card) := by rw [mul_sum]
    _ ≤ (2 * P.card) * (2 * P.card) := Nat.mul_le_mul_left _ hcount
    _ = 4 * P.card ^ 2 := by ring

end OMA.UnitArea1086

namespace Erdos211

open EuclideanGeometry Filter

open scoped Classical in
/-- Distinct lines containing two distinct points of the configuration. -/
noncomputable def determinedLines (s : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
  s.offDiag.image fun p => line[ℝ, p.1, p.2]

/-- Membership means that two distinct points of the configuration generate the line. -/
theorem mem_determinedLines {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ determinedLines s ↔ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ line[ℝ, a, b] = L := by
  classical
  simp only [determinedLines, Finset.mem_image, Finset.mem_offDiag]
  aesop

/-- A span of two distinct points is a geometric line. -/
theorem isLine_pair {a b : ℝ²} (hab : a ≠ b) : IsLine (line[ℝ, a, b]) := by
  unfold IsLine
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr hab)

/-- Two distinct points on a geometric line span the whole line. -/
theorem line_pair_eq {a b : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : IsLine L) (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hb)
  · exact (isLine_pair hab).trans hL.symm

/-- Every determined line is one-dimensional. -/
theorem isLine_of_mem_determinedLines {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ determinedLines s) : IsLine L := by
  obtain ⟨a, _, b, _, hab, rfl⟩ := mem_determinedLines.mp hL
  exact isLine_pair hab

/-- The finite image counts precisely all geometric lines containing at least two points. -/
theorem determinedLines_eq {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ determinedLines s ↔ IsLine L ∧ 2 ≤ ((s : Set ℝ²) ∩ (L : Set ℝ²)).ncard := by
  classical
  have hcard : ((s : Set ℝ²) ∩ (L : Set ℝ²)).ncard =
      (s.filter fun p => p ∈ L).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp
  rw [hcard]
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, hab, heq⟩ := mem_determinedLines.mp h
    refine ⟨isLine_of_mem_determinedLines h, ?_⟩
    apply Nat.succ_le_iff.mpr
    apply Finset.one_lt_card.mpr
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, heq ▸ left_mem_affineSpan_pair ℝ a b⟩,
      b, Finset.mem_filter.mpr ⟨hb, heq ▸ right_mem_affineSpan_pair ℝ a b⟩, hab⟩
  · rintro ⟨hL, hcard⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_succ_le hcard)
    exact mem_determinedLines.mpr ⟨a, (Finset.mem_filter.mp ha).1,
      b, (Finset.mem_filter.mp hb).1,
      hab, line_pair_eq hL (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab⟩

open scoped Classical in
/-- The fiber over a geometric line consists of the ordered pairs of distinct incident points. -/
theorem pair_fiber_eq {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} (hL : IsLine L) :
    (s.offDiag.filter fun p => line[ℝ, p.1, p.2] = L) =
      (s.filter fun p => p ∈ L).offDiag := by
  classical
  ext p
  simp only [Finset.mem_filter, Finset.mem_offDiag]
  constructor
  · rintro ⟨⟨ha, hb, hab⟩, heq⟩
    exact ⟨⟨ha, heq ▸ left_mem_affineSpan_pair ℝ p.1 p.2⟩,
      ⟨hb, heq ▸ right_mem_affineSpan_pair ℝ p.1 p.2⟩, hab⟩
  · rintro ⟨⟨ha, haL⟩, ⟨hb, hbL⟩, hab⟩
    exact ⟨⟨ha, hb, hab⟩, line_pair_eq hL haL hbL hab⟩

open scoped Classical in
/-- Exact double counting: each ordered pair belongs to its unique determined line. -/
theorem ordered_pair_count (s : Finset ℝ²) :
    s.card * (s.card - 1) = ∑ L ∈ determinedLines s,
      (s.filter fun p => p ∈ L).card * ((s.filter fun p => p ∈ L).card - 1) := by
  classical
  have h := Finset.card_eq_sum_card_image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2]) s.offDiag
  have hoff : s.offDiag.card = s.card * (s.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hoff] at h
  calc
    s.card * (s.card - 1) = _ := h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro L hL
      rw [pair_fiber_eq (isLine_of_mem_determinedLines hL), Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]


end Erdos211


/- # Euler's edge bound for simple graphs drawn by arcs in the plane

Split each arc into two vertex branches and a middle connector. Rounding the compact pieces
together to a fine square grid preserves their intersections and connectedness. This realizes
the graph as a minor of a finite grid subgraph. Discrete integration identifies grid circulations
with the differences of face potentials, a property preserved by contracting connected branch
sets. Rank-nullity and counting the nonzero entries of face boundaries give `E ≤ 3V`.
Credit: @JaviSoto. -/

section

/- Discretization of compact connected drawings by connected subgraphs of the square lattice. -/

open Set Filter Topology

namespace OMA.Grid652

/-- Integer lattice with the four axis-aligned unit steps. -/
def squareGrid : SimpleGraph (ℤ × ℤ) where
  Adj v w := (v.1 = w.1 ∧ |v.2 - w.2| = 1) ∨ (v.2 = w.2 ∧ |v.1 - w.1| = 1)
  symm := ⟨by
    intro v w h
    rcases h with ⟨h,k⟩ | ⟨h,k⟩
    · exact Or.inl ⟨h.symm, (abs_sub_comm _ _).trans k⟩
    · exact Or.inr ⟨h.symm, (abs_sub_comm _ _).trans k⟩⟩
  loopless := ⟨by intro v; simp⟩

noncomputable def snap (p : ℝ × ℝ) : ℤ × ℤ := (⌊p.1⌋, ⌊p.2⌋)

/-- The nine grid vertices centered on the lower-left corner of the unit square containing p. -/
def pixel (p : ℝ × ℝ) : Set (ℤ × ℤ) :=
  {v | |v.1 - (snap p).1| ≤ 1 ∧ |v.2 - (snap p).2| ≤ 1}

def raster (K : Set (ℝ × ℝ)) : Set (ℤ × ℤ) := {v | ∃ p ∈ K, v ∈ pixel p}

lemma snap_mem (p : ℝ × ℝ) : snap p ∈ pixel p := by simp [pixel]

lemma floor_close {a b : ℝ} (hab : |a - b| < 1) : |⌊a⌋ - ⌊b⌋| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hab
  have h₃ := Int.floor_le a
  have h₄ := Int.floor_le b
  have h₅ := Int.lt_floor_add_one a
  have h₆ := Int.lt_floor_add_one b
  have h₇ : (⌊a⌋ : ℝ) < (⌊b⌋ : ℝ) + 2 := by linarith
  have h₈ : (⌊b⌋ : ℝ) < (⌊a⌋ : ℝ) + 2 := by linarith
  have h₉ : ⌊a⌋ < ⌊b⌋ + 2 := by exact_mod_cast h₇
  have h₁₀ : ⌊b⌋ < ⌊a⌋ + 2 := by exact_mod_cast h₈
  rw [abs_le]
  omega

lemma snap_mem_of_close {p q : ℝ × ℝ} (h : dist q p < 1) : snap q ∈ pixel p := by
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h
  exact ⟨floor_close h.1, floor_close h.2⟩

lemma pixel_reachable {S : Set (ℤ × ℤ)} {p : ℝ × ℝ} (hS : pixel p ⊆ S)
    {v : ℤ × ℤ} (hv : v ∈ pixel p) :
    (squareGrid.induce S).Reachable ⟨snap p, hS (snap_mem p)⟩ ⟨v, hS hv⟩ := by
  obtain ⟨hx,hy⟩ := hv
  let m : ℤ × ℤ := (v.1, (snap p).2)
  have hm : m ∈ pixel p := ⟨hx, by simp [m]⟩
  have h₁ : (squareGrid.induce S).Reachable ⟨snap p, hS (snap_mem p)⟩ ⟨m, hS hm⟩ := by
    by_cases h : v.1 = (snap p).1
    · have he : (⟨snap p, hS (snap_mem p)⟩ : S) = ⟨m, hS hm⟩ :=
        Subtype.ext (Prod.ext h.symm rfl)
      rw [he]
    · apply SimpleGraph.Adj.reachable
      rw [SimpleGraph.induce_adj]
      apply Or.inr
      have hpos := abs_pos.mpr (sub_ne_zero.mpr h)
      exact ⟨rfl, by rw [abs_sub_comm]; change |v.1 - (snap p).1| = 1; omega⟩
  apply h₁.trans
  by_cases h : v.2 = (snap p).2
  · have he : (⟨m, hS hm⟩ : S) = ⟨v, hS ⟨hx,hy⟩⟩ := Subtype.ext (Prod.ext rfl h.symm)
    rw [he]
  · apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.induce_adj]
    apply Or.inl
    have hpos := abs_pos.mpr (sub_ne_zero.mpr h)
    exact ⟨rfl, by rw [abs_sub_comm]; change |v.2 - (snap p).2| = 1; omega⟩

lemma raster_preconnected {K : Set (ℝ × ℝ)} (hK : IsPreconnected K) :
    (squareGrid.induce (raster K)).Preconnected := by
  let toVertex (p : K) : raster K := ⟨snap p.val, p.val, p.property, snap_mem _⟩
  have sameComponent (p q : K) (h : dist q.val p.val < 1) :
      (squareGrid.induce (raster K)).Reachable (toVertex p) (toVertex q) :=
    pixel_reachable (S := raster K) (p := p.val) (fun _ hv => ⟨p.val, p.property,hv⟩)
      (snap_mem_of_close h)
  intro a b
  obtain ⟨x,hx,hax⟩ := a.property
  obtain ⟨y,hy,hby⟩ := b.property
  let P (z : K) := (squareGrid.induce (raster K)).Reachable (toVertex ⟨x,hx⟩) (toVertex z)
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro z
    filter_upwards [Metric.ball_mem_nhds z (show (0 : ℝ) < 1 by norm_num)] with w hw
    have h := sameComponent z w hw
    exact propext ⟨(·.trans h.symm), (·.trans h)⟩
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK
  have hxy : P ⟨y,hy⟩ := (hl.apply_eq_of_preconnectedSpace ⟨y,hy⟩ ⟨x,hx⟩).symm ▸
    SimpleGraph.Reachable.refl _
  exact (pixel_reachable (S := raster K) (p := x) (fun _ hv => ⟨x,hx,hv⟩) hax).symm.trans
    (hxy.trans (pixel_reachable (S := raster K) (p := y) (fun _ hv => ⟨y,hy,hv⟩) hby))

lemma raster_finite {K : Set (ℝ × ℝ)} (hK : IsCompact K) : (raster K).Finite := by
  obtain ⟨lx,hlx⟩ := (hK.image continuous_fst).bddBelow
  obtain ⟨ly,hly⟩ := (hK.image continuous_snd).bddBelow
  obtain ⟨ux,hux⟩ := (hK.image continuous_fst).bddAbove
  obtain ⟨uy,huy⟩ := (hK.image continuous_snd).bddAbove
  apply (Set.finite_Icc (⌊lx⌋ - 1, ⌊ly⌋ - 1) (⌊ux⌋ + 1, ⌊uy⌋ + 1)).subset
  rintro v ⟨p,hp,hx,hy⟩
  have ax' : ⌊lx⌋ ≤ ⌊p.1⌋ := Int.floor_mono (hlx ⟨p,hp,rfl⟩)
  have ay' : ⌊ly⌋ ≤ ⌊p.2⌋ := Int.floor_mono (hly ⟨p,hp,rfl⟩)
  have bx' : ⌊p.1⌋ ≤ ⌊ux⌋ := Int.floor_mono (hux ⟨p,hp,rfl⟩)
  have by'' : ⌊p.2⌋ ≤ ⌊uy⌋ := Int.floor_mono (huy ⟨p,hp,rfl⟩)
  change |v.1 - ⌊p.1⌋| ≤ 1 at hx
  change |v.2 - ⌊p.2⌋| ≤ 1 at hy
  rw [abs_le] at hx hy
  exact ⟨⟨by dsimp; omega, by dsimp; omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩

noncomputable def scale (h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1/h, p.2/h)

lemma scale_continuous (h : ℝ) : Continuous (scale h) :=
  (continuous_fst.div_const h).prodMk (continuous_snd.div_const h)

def rasterAt (h : ℝ) (K : Set (ℝ × ℝ)) := raster (scale h '' K)

private lemma pixel_error {z : ℤ} {p h : ℝ} (hh : 0 < h) (hz : |z - ⌊p/h⌋| ≤ 1) :
    |h * z - p| < 2*h := by
  have h₁ := Int.floor_le (p/h)
  have h₂ := Int.lt_floor_add_one (p/h)
  obtain ⟨hx,hy⟩ := abs_le.mp hz
  have hx' : (-1 : ℝ) ≤ z - (⌊p/h⌋ : ℤ) := by exact_mod_cast hx
  have hy' : (z : ℝ) - (⌊p/h⌋ : ℤ) ≤ 1 := by exact_mod_cast hy
  have h₃ := (le_div_iff₀ hh).mp h₁
  have h₄ := (div_lt_iff₀ hh).mp h₂
  rw [abs_lt]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hx' hh.le,
    mul_le_mul_of_nonneg_right hy' hh.le]

lemma rasterAt_thickening {z : ℤ × ℤ} {h : ℝ} {K : Set (ℝ × ℝ)}
    (hh : 0 < h) (hz : z ∈ rasterAt h K) :
    (h * z.1, h * z.2) ∈ Metric.thickening (2*h) K := by
  obtain ⟨_,⟨p,hp,rfl⟩,hx,hy⟩ := hz
  apply Metric.mem_thickening_iff.mpr
  refine ⟨p,hp,?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨pixel_error hh hx, pixel_error hh hy⟩

lemma eventually_rasterAt_disjoint_iff {K L : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hL : IsCompact L) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), Disjoint (rasterAt h K) (rasterAt h L) ↔ Disjoint K L := by
  by_cases hd : Disjoint K L
  · obtain ⟨r,hr,hsep⟩ := hd.exists_thickenings hK hL.isClosed
    have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < r/2 :=
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, hsmall] with h hh hhr
    refine ⟨fun _ => hd,fun _ => Set.disjoint_left.mpr ?_⟩
    intro z hz hw
    have hlt : 2*h ≤ r := by linarith
    exact Set.disjoint_left.mp hsep
      (Metric.thickening_mono hlt _ (rasterAt_thickening hh hz))
      (Metric.thickening_mono hlt _ (rasterAt_thickening hh hw))
  · filter_upwards with h
    refine ⟨fun hgrid => ?_, fun hdis => (hd hdis).elim⟩
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact Set.disjoint_left.mp hgrid
      (show snap (scale h p) ∈ rasterAt h K from ⟨_,⟨p,hp,rfl⟩,snap_mem _⟩)
      (show snap (scale h p) ∈ rasterAt h L from ⟨_,⟨p,hq,rfl⟩,snap_mem _⟩)

/-- A finite family of compact connected plane sets admits finite connected lattice models
    with exactly the same intersection relation, and the mesh may be chosen arbitrarily fine. -/
theorem finite_grid_realization {ι : Type*} [Finite ι] (K : ι → Set (ℝ × ℝ))
    (hc : ∀ i, IsCompact (K i)) (hp : ∀ i, IsPreconnected (K i)) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (∀ i, (rasterAt h (K i)).Finite ∧ (squareGrid.induce (rasterAt h (K i))).Preconnected) ∧
      (∀ i j, Disjoint (rasterAt h (K i)) (rasterAt h (K j)) ↔ Disjoint (K i) (K j)) := by
  have pairs : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ i j, Disjoint (rasterAt h (K i)) (rasterAt h (K j)) ↔ Disjoint (K i) (K j) := by
    exact Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      eventually_rasterAt_disjoint_iff (hc i) (hc j)
  filter_upwards [pairs] with h hh
  exact ⟨fun i => ⟨raster_finite ((hc i).image (scale_continuous h)),
    raster_preconnected ((hp i).image _ (scale_continuous h).continuousOn)⟩, hh⟩

open scoped EuclideanGeometry

def coords (p : ℝ²) : ℝ × ℝ := (p 0, p 1)

lemma coords_injective : Function.Injective coords := by
  intro p q h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

lemma coords_continuous : Continuous coords :=
  (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)

/-- Joint rasterization for the formal conjecture's Euclidean-space model, including empty sets. -/
theorem plane_grid_realization {ι : Type*} [Finite ι] (K : ι → Set ℝ²)
    (hc : ∀ i, IsCompact (K i)) (hp : ∀ i, IsPreconnected (K i)) :
    ∃ A : ι → Set (ℤ × ℤ),
      (∀ i, (A i).Finite ∧ (squareGrid.induce (A i)).Preconnected) ∧
      (∀ i j, Disjoint (A i) (A j) ↔ Disjoint (K i) (K j)) := by
  obtain ⟨h, h₁, h₂⟩ := (finite_grid_realization (fun i => coords '' K i)
    (fun i => (hc i).image coords_continuous)
    (fun i => (hp i).image _ coords_continuous.continuousOn)).exists
  exact ⟨_,h₁,fun i j => (h₂ i j).trans (Set.disjoint_image_iff coords_injective)⟩


end OMA.Grid652

/- Face potentials under deletion and contraction of finite directed networks. -/

open scoped BigOperators

namespace OMA.Grid652

variable {W V E J F : Type*}

noncomputable def atom (w : W) (u : W) : ℚ := by classical exact if w = u then 1 else 0

/-- Push a function of finite support forward, summing its coefficients over each fiber. -/
noncomputable def push [Fintype W] (f : W → V) : (W → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun z := ∑ w, z w • atom (f w)
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a z := by simp [Finset.smul_sum, mul_smul]

lemma push_atom [Fintype W] (f : W → V) (w : W) : push f (atom w) = atom (f w) := by
  classical
  change (∑ u, (if w = u then (1 : ℚ) else 0) • atom (f u)) = _
  simp [ite_smul]

lemma push_comp [Fintype W] [Fintype V] {U : Type*} (f : W → V) (g : V → U)
    (z : W → ℚ) : push g (push f z) = push (g ∘ f) z := by
  change push g (∑ w, z w • atom (f w)) = _
  simp only [map_sum, map_smul, push_atom]
  rfl

lemma push_id [Fintype W] (z : W → ℚ) : push id z = z := by
  classical
  ext w
  simp [push, atom]

noncomputable def net [Fintype E] (s t : E → V) : (E → ℚ) →ₗ[ℚ] (V → ℚ) :=
  push t - push s

lemma net_atom [Fintype E] (s t : E → V) (e : E) : net s t (atom e) = atom (t e) - atom (s e) := by
  simp [net, push_atom]

lemma net_push [Fintype W] [Fintype E] (s t : E → W) (π : W → V) (z : E → ℚ) :
    push π (net s t z) = net (π ∘ s) (π ∘ t) z := by simp [net, map_sub, push_comp]

lemma net_sum [Fintype E] [Fintype J] (s t : E ⊕ J → W) (z : E → ℚ) (w : J → ℚ) :
    net s t (Sum.elim z w) =
      net (s ∘ Sum.inl) (t ∘ Sum.inl) z + net (s ∘ Sum.inr) (t ∘ Sum.inr) w := by
  simp [net, push, Fintype.sum_sum_type]
  abel

/-- An exact dual means the divergence-free flows are exactly the edge differences of
    face potentials. The face on either side need not be different. -/
def ExactDual [Fintype E] (s t : E → V) (l r : E → F) : Prop :=
  ∀ z : E → ℚ, net s t z = 0 ↔ ∃ c : F → ℚ, ∀ e, z e = c (l e) - c (r e)

/-- Connectedness of a fiber is needed only to route the difference of two unit sources
    along its internal edges. The equivalence closure of edge endpoint pairs suffices. -/
lemma atom_sub_mem_range_of_joined [Fintype J] (s t : J → W) {a b : W}
    (h : Relation.EqvGen (fun x y => ∃ j, s j = x ∧ t j = y) a b) :
    atom b - atom a ∈ LinearMap.range (net s t) := by
  induction h with
  | rel a b h =>
    obtain ⟨j,rfl,rfl⟩ := h
    exact ⟨atom j,net_atom s t j⟩
  | refl a => simp
  | symm a b _ ih => simpa using (LinearMap.range (net s t)).neg_mem ih
  | trans a b c _ _ ih₁ ih₂ =>
    convert (LinearMap.range (net s t)).add_mem ih₂ ih₁ using 1
    abel

lemma mem_internal_range [Fintype J] [Fintype W] [Fintype V] (s t : J → W)
    (π : W → V) (anchor : V → W)
    (joined : ∀ w, Relation.EqvGen (fun x y => ∃ j, s j = x ∧ t j = y) (anchor (π w)) w)
    {b : W → ℚ} (hb : push π b = 0) :
    b ∈ LinearMap.range (net s t) := by
  have h₁ : (∑ w, b w • (atom w - atom (anchor (π w)))) ∈ LinearMap.range (net s t) :=
    Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (atom_sub_mem_range_of_joined s t (joined w))
  have h₂ : push (anchor ∘ π) b = 0 := by rw [← push_comp, hb, map_zero]
  simp only [smul_sub, Finset.sum_sub_distrib] at h₁
  change push id b - push (anchor ∘ π) b ∈ _ at h₁
  simpa [push_id, h₂] using h₁

/-- Contract connected internal branch sets by forgetting their edges in the dual. -/
theorem exactDual_contract [Fintype E] [Fintype J] [Fintype W] [Fintype V]
    (s t : E ⊕ J → W) (l r : E ⊕ J → F) (hD : ExactDual s t l r)
    (π : W → V) (anchor : V → W) (internal : ∀ j : J, π (s (.inr j)) = π (t (.inr j)))
    (joined : ∀ w, Relation.EqvGen
      (fun x y => ∃ j : J, s (.inr j) = x ∧ t (.inr j) = y) (anchor (π w)) w) :
    ExactDual (π ∘ s ∘ Sum.inl) (π ∘ t ∘ Sum.inl) (l ∘ Sum.inl) (r ∘ Sum.inl) := by
  have collapsed (w : J → ℚ) : push π (net (s ∘ Sum.inr) (t ∘ Sum.inr) w) = 0 := by
    rw [net_push]
    have heq : π ∘ s ∘ Sum.inr = π ∘ t ∘ Sum.inr := funext internal
    simp [heq, net]
  intro z
  constructor
  · intro hz
    obtain ⟨w,hw⟩ := mem_internal_range (s ∘ Sum.inr) (t ∘ Sum.inr) π anchor joined
      (b := -net (s ∘ Sum.inl) (t ∘ Sum.inl) z) (by rw [map_neg, net_push, hz, neg_zero])
    have hfull : net s t (Sum.elim z w) = 0 := by rw [net_sum, hw, add_neg_cancel]
    obtain ⟨c,hc⟩ := (hD _).mp hfull
    exact ⟨c,fun e => hc (.inl e)⟩
  · rintro ⟨c,hc⟩
    let w (j : J) := c (l (.inr j)) - c (r (.inr j))
    have hfull : net s t (Sum.elim z w) = 0 :=
      (hD _).mpr ⟨c,fun e => by cases e with | inl e => exact hc e | inr j => rfl⟩
    have hh := congrArg (push π) hfull
    simpa only [net_sum, map_add, collapsed, add_zero, net_push, map_zero] using hh

abbrev GridPoint := ℤ × ℤ
abbrev GridEdge := GridPoint ⊕ GridPoint

/-- Each oriented edge is indexed by its head, with horizontal edges in the left summand. -/
def gridHead : GridEdge → GridPoint := Sum.elim id id
def gridTail : GridEdge → GridPoint :=
  Sum.elim (fun p => (p.1-1,p.2)) (fun p => (p.1,p.2-1))
def faceLeft : GridEdge → GridPoint :=
  Sum.elim id (fun p => (p.1+1,p.2))
def faceRight : GridEdge → GridPoint :=
  Sum.elim (fun p => (p.1,p.2+1)) id

/-- A discrete integral on all integer coordinates, based at zero. -/
def primitive (f : ℤ → ℚ) (x : ℤ) : ℚ :=
  x.inductionOn' 0 0 (fun i _ a => a + f i) (fun i _ a => a - f (i-1))

lemma primitive_zero (f : ℤ → ℚ) : primitive f 0 = 0 := Int.inductionOn'_self

lemma primitive_succ (f : ℤ → ℚ) (x : ℤ) : primitive f (x+1) = primitive f x + f x := by
  by_cases hx : 0 ≤ x
  · exact Int.inductionOn'_add_one hx
  · have he : primitive f (x+1-1) = primitive f (x+1) - f (x+1-1) :=
      Int.inductionOn'_sub_one (by omega : x+1 ≤ (0:ℤ))
    simp only [add_sub_cancel_right] at he
    linarith

lemma grid_integral (H V : ℤ → ℤ → ℚ)
    (hdiv : ∀ i j, H (i+1) j + V i (j+1) = H i j + V i j) :
    ∃ c : GridPoint → ℚ, (∀ i j, H i j = c (i,j) - c (i,j+1)) ∧
      (∀ i j, V i j = c (i+1,j) - c (i,j)) := by
  let c (p : GridPoint) := primitive (fun i => V i p.2) p.1 - primitive (H 0) p.2
  have hv (i j : ℤ) : c (i+1,j) = c (i,j) + V i j := by simp [c, primitive_succ]; ring
  refine ⟨c,?_,fun i j => by rw [hv]; ring⟩
  intro i j
  have step (i : ℤ) :
      (H i j = c (i,j) - c (i,j+1)) ↔ (H (i+1) j = c (i+1,j) - c (i+1,j+1)) := by
    rw [hv, hv]
    constructor <;> intro hh <;> linarith [hdiv i j]
  refine Int.inductionOn' i 0 ?_ (fun n _ => (step n).mp) ?_
  · simp [c,primitive_zero,primitive_succ]
  · intro n _ ih
    apply (step (n-1)).mpr
    simpa using ih

lemma push_inj_apply [Fintype E] (f : E → W) (hf : Function.Injective f) (z : E → ℚ) (e : E) :
    push f z (f e) = z e := by
  classical
  simp [push, atom, hf.eq_iff, mul_ite]

lemma push_outside [Fintype E] (f : E → W) (z : E → ℚ) (w : W) (hw : w ∉ Set.range f) :
    push f z w = 0 := by
  classical
  have hn : ∀ e, f e ≠ w := fun e he => hw ⟨e,he⟩
  simp [push,atom,hn]

private lemma head_atom (e : GridEdge) (i j : ℤ) :
    atom (gridHead e) (i,j) = atom e (.inl (i,j)) + atom e (.inr (i,j)) := by
  classical
  cases e with
  | inl p => by_cases h : p = (i,j) <;> simp [gridHead,atom,h]
  | inr p => by_cases h : p = (i,j) <;> simp [gridHead,atom,h]

private lemma tail_atom (e : GridEdge) (i j : ℤ) :
    atom (gridTail e) (i,j) = atom e (.inl (i+1,j)) + atom e (.inr (i,j+1)) := by
  classical
  rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;> simp [gridTail,atom,Prod.mk.injEq,sub_eq_iff_eq_add]

lemma grid_net_apply [Fintype E] (key : E → GridEdge) (z : E → ℚ) (i j : ℤ) :
    net (gridTail ∘ key) (gridHead ∘ key) z (i,j) =
      (push key z (.inl (i,j)) + push key z (.inr (i,j))) -
      (push key z (.inl (i+1,j)) + push key z (.inr (i,j+1))) := by
  classical
  simp [net, push, head_atom, tail_atom, mul_add, Finset.sum_add_distrib]

def missing (key : E → GridEdge) (a b : GridPoint) : Prop :=
  ∃ d ∉ Set.range key, faceLeft d = a ∧ faceRight d = b

/-- Every finite subgraph of the infinite square lattice has an exact dual. Faces are
    obtained by identifying neighboring unit squares across all omitted grid edges. -/
theorem grid_exactDual [Fintype E] (key : E → GridEdge) (inj : Function.Injective key) :
    ExactDual (gridTail ∘ key) (gridHead ∘ key)
      (Quot.mk (missing key) ∘ faceLeft ∘ key) (Quot.mk (missing key) ∘ faceRight ∘ key) := by
  classical
  intro z
  let H (i j : ℤ) := push key z (.inl (i,j))
  let V (i j : ℤ) := push key z (.inr (i,j))
  have diviff : net (gridTail ∘ key) (gridHead ∘ key) z = 0 ↔
      ∀ i j, H (i+1) j + V i (j+1) = H i j + V i j := by
    constructor
    · intro hz i j
      have he := congrFun hz (i,j)
      rw [grid_net_apply] at he
      exact (sub_eq_zero.mp he).symm
    · intro he
      funext ⟨i,j⟩
      exact (grid_net_apply key z i j).trans (sub_eq_zero.mpr (he i j).symm)
  rw [diviff]
  constructor
  · intro hdiv
    obtain ⟨c,hH,hV⟩ := grid_integral H V hdiv
    have hgrad (e : GridEdge) : push key z e = c (faceLeft e) - c (faceRight e) := by
      rcases e with ⟨i,j⟩ | ⟨i,j⟩
      · exact hH i j
      · exact hV i j
    have compat : ∀ a b, missing key a b → c a = c b := by
      rintro _ _ ⟨e,he,rfl,rfl⟩
      exact sub_eq_zero.mp ((hgrad e).symm.trans (push_outside key z e he))
    exact ⟨Quot.lift c compat,fun e => (push_inj_apply key inj z e).symm.trans (hgrad (key e))⟩
  · rintro ⟨c,hc⟩
    let q := Quot.mk (missing key)
    have he (d : GridEdge) : push key z d = c (q (faceLeft d)) - c (q (faceRight d)) := by
      by_cases hd : d ∈ Set.range key
      · obtain ⟨e,rfl⟩ := hd
        exact (push_inj_apply key inj z e).trans (hc e)
      · have hq : q (faceLeft d) = q (faceRight d) := Quot.sound ⟨d,hd,rfl,rfl⟩
        simp [hq, push_outside key z d hd]
    intro i j
    dsimp only [H,V]
    rw [he,he,he,he]
    simp [faceLeft,faceRight]

end OMA.Grid652

/- A linear-algebraic Euler bound from the two faces on either side of an edge.
    Neither facial walks nor a choice of spanning trees are required. -/

open Set Matrix Module
open scoped BigOperators

namespace OMA.Grid652

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
variable {k : Type*} [Field k]

omit [Fintype V] in
/-- A nonzero circulation on a finite simple graph uses at least three edges. Both the
    ordinary oriented incidence matrix and the unsigned matrix over ZMod 2 satisfy this. -/
lemma circulation_support_card [DecidableEq k] (edge : E → Finset V)
    (two : ∀ e, (edge e).card = 2) (simple : Function.Injective edge)
    (M : Matrix V E k) (suppM : ∀ v e, M v e ≠ 0 ↔ v ∈ edge e)
    {z : E → k} (hne : z ≠ 0) (hcycle : M.mulVec z = 0) :
    3 ≤ (Finset.univ.filter fun e => z e ≠ 0).card := by
  classical
  let S := Finset.univ.filter fun e => z e ≠ 0
  have hs {e : E} : e ∈ S ↔ z e ≠ 0 := by simp [S]
  have another {e : E} (he : e ∈ S) {v : V} (hv : v ∈ edge e) :
      ∃ f ∈ S.erase e, v ∈ edge f := by
    by_contra! no
    have eq : (M.mulVec z) v = M v e * z e := by
      apply Finset.sum_eq_single e
      · intro f _ hfe
        by_cases hf : f ∈ S
        · have hvf := no f (Finset.mem_erase.mpr ⟨hfe,hf⟩)
          have hM : M v f = 0 := not_ne_iff.mp (fun hp => hvf ((suppM v f).mp hp))
          simp [hM]
        · have hz : z f = 0 := by simpa [S] using hf
          simp [hz]
      · simp
    have hzero : (M.mulVec z) v = 0 := congrFun hcycle v
    exact (mul_ne_zero ((suppM v e).mpr hv) (hs.mp he)) (eq.symm.trans hzero)
  by_contra! hcard
  have hz : ∃ e, z e ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨e,he⟩ := hz
  have hem := hs.mpr he
  have hone : (S.erase e).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hem]
    change S.card < 3 at hcard
    omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [two]; decide : 0 < (edge e).card)
  obtain ⟨f,hf,_⟩ := another hem hv
  have sub : edge e ⊆ edge f := by
    intro w hw
    obtain ⟨g,hg,hwg⟩ := another hem hw
    exact (Finset.card_le_one.mp hone g hg f hf) ▸ hwg
  have heq : e = f := simple (Finset.eq_of_subset_of_card_le sub (by rw [two,two]))
  exact (Finset.mem_erase.mp hf).1 heq.symm

/-- Boundary of one dual face. Its value on a primal edge is determined by the two
    adjacent faces, which may coincide. -/
noncomputable def faceBoundary (l r : E → F) (f : F) (e : E) : k := by
  classical exact (if l e = f then 1 else 0) - (if r e = f then 1 else 0)

/-- Euler's weak edge bound for graphs whose cycle space is generated by edge differences
    of face potentials and whose individual face boundaries have zero divergence. -/
theorem euler_of_face_potentials (edge : E → Finset V) (two : ∀ e, (edge e).card = 2)
    (simple : Function.Injective edge) (M : Matrix V E k) (suppM : ∀ v e, M v e ≠ 0 ↔ v ∈ edge e)
    (l r : E → F) (hface : ∀ f, M.mulVec (faceBoundary l r f) = 0)
    (hfill : ∀ z : E → k, M.mulVec z = 0 → ∃ c : F → k, ∀ e, z e = c (l e) - c (r e)) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  classical
  let B := faceBoundary (k := k) l r
  let A : Finset F := Finset.univ.filter fun f => B f ≠ 0
  have doubleCount : A.card • (3 : ℕ) ≤ (Finset.univ : Finset E).card • 2 := by
    apply Finset.card_nsmul_le_card_nsmul (fun f e => B f e ≠ 0)
    · intro f hf
      exact circulation_support_card edge two simple M suppM
        (Finset.mem_filter.mp hf).2 (hface f)
    · intro e _
      apply le_trans (Finset.card_le_card (t := {l e,r e}) ?_) Finset.card_le_two
      intro f hf
      by_contra! hn
      have hz := (Finset.mem_filter.mp hf).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact hz (by simp [B, faceBoundary, Ne.symm hn.1, Ne.symm hn.2])
  let column (f : A) := B f.val
  have hspan : LinearMap.ker M.mulVecLin ≤ Submodule.span k (Set.range column) := by
    intro z hz
    obtain ⟨c,hc⟩ := hfill z (by exact hz)
    have hcomb : z = ∑ f : F, c f • B f := by
      ext e
      rw [hc]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B, faceBoundary,
        mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
      simp
    rw [hcomb]
    apply Submodule.sum_mem
    intro f _
    by_cases hf : f ∈ A
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨f,hf⟩,rfl⟩)
    · have hzero : B f = 0 := by simpa [A] using hf
      simp [hzero]
  have hker := (Submodule.finrank_mono hspan).trans (finrank_range_le_card (R := k) column)
  have hrange := (LinearMap.range M.mulVecLin).finrank_le
  have htotal := M.mulVecLin.finrank_range_add_finrank_ker
  simp only [finrank_pi, Fintype.card_coe] at hker hrange htotal
  have hcount : A.card * 3 ≤ Fintype.card E * 2 := by simpa using doubleCount
  omega

end OMA.Grid652

/- Every simple graph represented by disjoint connected branch sets in a finite square-grid
    subgraph has at most three times as many edges as vertices. -/

open Set Matrix Module

namespace OMA.Grid652

variable {W V E J F : Type*}

lemma exactDual_bound [DecidableEq V] [Fintype V] [Fintype E] (s t : E → V)
    (different : ∀ e, s e ≠ t e)
    (simple : Function.Injective (fun e => ({s e,t e} : Finset V)))
    (l r : E → F) (hD : ExactDual s t l r) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  classical
  let D := Finset.univ.image l ∪ Finset.univ.image r
  let L (e : E) : D := ⟨l e,Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let R (e : E) : D := ⟨r e,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let M (v : V) (e : E) := atom (t e) v - atom (s e) v
  have eq (z : E → ℚ) : Matrix.mulVec M z = net s t z := by
    ext v
    simp [Matrix.mulVec,dotProduct,M,net,push,mul_comm,mul_sub,Finset.sum_sub_distrib]
  apply euler_of_face_potentials (fun e => ({s e,t e} : Finset V)) (fun e => by simp [different e])
    simple M _ L R
  · intro f
    rw [eq]
    apply (hD _).mpr
    refine ⟨fun p => atom p f.val,fun e => ?_⟩
    simp only [faceBoundary,atom]
    have h₁ : (L e = f) ↔ l e = f.val := Subtype.ext_iff
    have h₂ : (R e = f) ↔ r e = f.val := Subtype.ext_iff
    simp [h₁,h₂]
  · intro z hz
    obtain ⟨c,hc⟩ := (hD _).mp ((eq z).symm.trans hz)
    exact ⟨fun p => c p.val,hc⟩
  · intro v e
    by_cases h : s e = v
    · subst v
      simp [M,atom,(different e).symm]
    · by_cases h' : t e = v
      · subst v
        simp [M,atom,h]
      · simp [M,atom,h,h',Ne.symm h,Ne.symm h']

/-- Extending a finite network along an injective vertex map leaves its cycle space unchanged. -/
lemma injective_net [Fintype E] [Fintype W] (s t : E → W) (p : W → V)
    (hp : Function.Injective p) (z : E → ℚ) :
    net (p ∘ s) (p ∘ t) z = 0 ↔ net s t z = 0 := by
  rw [← net_push]
  refine ⟨fun h => funext fun w => ?_,fun h => by simp [h]⟩
  exact (push_inj_apply p hp _ w).symm.trans (congrFun h (p w))

/-- Exact planar edge bound for any simple grid minor: the finite network has one
    extra edge per desired graph edge and arbitrary connected internal branch edges. -/
theorem euler_grid_minor [DecidableEq V] [Fintype E] [Fintype J] [Fintype W] [Fintype V]
    (s t : E ⊕ J → W) (p : W → GridPoint) (hp : Function.Injective p)
    (key : E ⊕ J → GridEdge) (inj : Function.Injective key)
    (tail : gridTail ∘ key = p ∘ s) (head : gridHead ∘ key = p ∘ t)
    (π : W → V) (anchor : V → W)
    (internal : ∀ j : J, π (s (.inr j)) = π (t (.inr j)))
    (joined : ∀ w, Relation.EqvGen
      (fun x y => ∃ j : J, s (.inr j) = x ∧ t (.inr j) = y) (anchor (π w)) w)
    (different : ∀ e : E, π (s (.inl e)) ≠ π (t (.inl e)))
    (simple : Function.Injective (fun e : E => ({π (s (.inl e)),π (t (.inl e))} : Finset V))) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  let l := Quot.mk (missing key) ∘ faceLeft ∘ key
  let r := Quot.mk (missing key) ∘ faceRight ∘ key
  have hD : ExactDual s t l r := by
    intro z
    have hD := grid_exactDual key inj z
    rw [tail,head,injective_net s t p hp] at hD
    exact hD
  exact exactDual_bound _ _ different simple _ _ (exactDual_contract s t l r hD π anchor internal joined)

end OMA.Grid652

/- Turn a family of disjoint vertex patches and disjoint edge connectors into a grid minor. -/

open Set

namespace OMA.Grid652

variable {X V E : Type*}

/-- Follow a walk until it first touches the target, retaining its connected prefix. -/
lemma before_target (G : SimpleGraph X) {C T : Set X} {a b : C}
    (p : (G.induce C).Walk a b) (ha : a.val ∉ T) (hb : b.val ∈ T) :
    ∃ D : Set X, D ⊆ C ∧ a.val ∈ D ∧ Disjoint D T ∧ (G.induce D).Preconnected ∧
      ∃ x ∈ D, ∃ y ∈ T, G.Adj x y := by
  classical
  induction p with
  | nil => exact (ha hb).elim
  | @cons a u b au p ih =>
    by_cases hu : u.val ∈ T
    · refine ⟨{a.val},Set.singleton_subset_iff.mpr a.property,rfl,?_,?_,a.val,rfl,u.val,hu,au⟩
      · simpa using ha
      · intro x y
        have he : x = y := Subtype.ext (x.property.trans y.property.symm)
        rw [he]
    · obtain ⟨D,hDC,huD,hd,hc,tail⟩ := ih hu hb
      let S : Set X := {a.val,u.val}
      have aS : a.val ∈ S := by simp [S]
      have uS : u.val ∈ S := by simp [S]
      refine ⟨S ∪ D,Set.union_subset ?_ hDC, Or.inl aS,disjoint_union_left.mpr ⟨?_,hd⟩,?_,?_⟩
      · intro x hx
        rcases hx with rfl | h
        · exact a.property
        · exact h ▸ u.property
      · intro I hS hT x hx
        rcases hS hx with he | he
        · exact ha (he ▸ hT hx)
        · exact hu (he ▸ hT hx)
      · exact (G.induce_union_connected (G.induce_pair_connected_of_adj au).preconnected hc
          ⟨u.val,uS,huD⟩).preconnected
      · obtain ⟨x,hx,y,hy,hxy⟩ := tail
        exact ⟨x,Or.inr hx,y,hy,hxy⟩

lemma patches_reach {G : SimpleGraph X} {A B : Set X} (h : A ⊆ B)
    {x y : A} (p : (G.induce A).Reachable x y) :
    (G.induce B).Reachable ⟨x.val,h x.property⟩ ⟨y.val,h y.property⟩ := by
  exact p.map (⟨Set.inclusion h,fun {a b} ha => ha⟩ : G.induce A →g G.induce B)

/-- A bipartite incidence model whose connector patches meet only their two prescribed
    end patches can be refined to disjoint connected branch sets with a single adjacency
    for each edge. -/
theorem shrink_connectors [Finite E] (G : SimpleGraph X) (s t : E → V)
    (hne : ∀ e, s e ≠ t e) (B : V → Set X) (C : E → Set X)
    (Bfin : ∀ v, (B v).Finite) (Cfin : ∀ e, (C e).Finite)
    (Bne : ∀ v, (B v).Nonempty) (Bconn : ∀ v, (G.induce (B v)).Preconnected)
    (Cconn : ∀ e, (G.induce (C e)).Preconnected)
    (BB : ∀ v w, v ≠ w → Disjoint (B v) (B w)) (CC : ∀ e f, e ≠ f → Disjoint (C e) (C f))
    (touch : ∀ e v, ¬Disjoint (C e) (B v) ↔ s e = v ∨ t e = v) :
    ∃ R : V → Set X, (∀ v, (R v).Finite ∧ (R v).Nonempty ∧ (G.induce (R v)).Preconnected) ∧
      (∀ v w, v ≠ w → Disjoint (R v) (R w)) ∧
      ∀ e, ∃ x ∈ R (s e), ∃ y ∈ R (t e), G.Adj x y := by
  classical
  have expandBranch (e : E) : ∃ D : Set X, D ⊆ C e ∧ (D ∩ B (s e)).Nonempty ∧
      Disjoint D (B (t e)) ∧ (G.induce D).Preconnected ∧ ∃ x ∈ D, ∃ y ∈ B (t e), G.Adj x y := by
    obtain ⟨x,hx,hxs⟩ := Set.not_disjoint_iff.mp ((touch e (s e)).mpr (Or.inl rfl))
    obtain ⟨y,hy,hyt⟩ := Set.not_disjoint_iff.mp ((touch e (t e)).mpr (Or.inr rfl))
    have hxt := Set.disjoint_left.mp (BB _ _ (hne e)) hxs
    obtain ⟨p⟩ := Cconn e ⟨x,hx⟩ ⟨y,hy⟩
    obtain ⟨D,hDC,hxD,hdt,hD,htouch⟩ := before_target G p hxt hyt
    exact ⟨D,hDC,⟨x,hxD,hxs⟩,hdt,hD,htouch⟩
  choose D sub inter avoid conn bridge using expandBranch
  let R (v : V) := B v ∪ ⋃ e : {e // s e = v}, D e.val
  have Bsub (v : V) : B v ⊆ R v := Set.subset_union_left
  have Dsub (e : E) : D e ⊆ R (s e) := fun x hx => Or.inr (Set.mem_iUnion.mpr ⟨⟨e,rfl⟩,hx⟩)
  have avoid' (e : E) (v : V) (h : s e ≠ v) : Disjoint (D e) (B v) := by
    by_cases ht : t e = v
    · exact ht ▸ avoid e
    · apply Disjoint.mono_left (sub e)
      by_contra! hh
      exact ((touch e v).mp hh).elim h ht
  refine ⟨R,?_,?_,?_⟩
  · intro v
    refine ⟨(Bfin v).union (Set.finite_iUnion fun e => (Cfin e.val).subset (sub e.val)),
      (Bne v).mono (Bsub v),?_⟩
    obtain ⟨a,ha⟩ := Bne v
    have reaches (p : R v) : (G.induce (R v)).Reachable ⟨a,Bsub v ha⟩ p := by
      rcases p with ⟨p,hp | hp⟩
      · exact patches_reach (Bsub v) (Bconn v ⟨a,ha⟩ ⟨p,hp⟩)
      · obtain ⟨⟨e,rfl⟩,he⟩ := Set.mem_iUnion.mp hp
        obtain ⟨d,hd,hb⟩ := inter e
        exact (patches_reach (Bsub _) (Bconn _ ⟨a,ha⟩ ⟨d,hb⟩)).trans
          (patches_reach (Dsub e) (conn e ⟨d,hd⟩ ⟨p,he⟩))
    exact fun p q => (reaches p).symm.trans (reaches q)
  · intro v w hvw
    apply Set.disjoint_left.mpr
    rintro x (hx | hx) (hy | hy)
    · exact Set.disjoint_left.mp (BB _ _ hvw) hx hy
    · obtain ⟨⟨e,he⟩,hy'⟩ := Set.mem_iUnion.mp hy
      exact Set.disjoint_left.mp (avoid' e v (he ▸ hvw.symm)) hy' hx
    · obtain ⟨⟨e,he⟩,hx'⟩ := Set.mem_iUnion.mp hx
      exact Set.disjoint_left.mp (avoid' e w (he ▸ hvw)) hx' hy
    · obtain ⟨⟨e,he⟩,hx'⟩ := Set.mem_iUnion.mp hx
      obtain ⟨⟨f,hf⟩,hy'⟩ := Set.mem_iUnion.mp hy
      have hef : e ≠ f := fun h => hvw (he.symm.trans ((congrArg s h).trans hf))
      exact Set.disjoint_left.mp (CC _ _ hef) (sub _ hx') (sub _ hy')
  · intro e
    obtain ⟨x,hx,y,hy,h⟩ := bridge e
    exact ⟨x,Dsub e hx,y,Bsub _ hy,h⟩

/-- An undirected grid adjacency has a canonical horizontal or vertical orientation. -/
lemma grid_arrow {x y : GridPoint} (h : squareGrid.Adj x y) :
    (∃ d, gridTail d = x ∧ gridHead d = y) ∨ (∃ d, gridTail d = y ∧ gridHead d = x) := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,m⟩ := y
  rcases h with ⟨h,hd⟩ | ⟨h,hd⟩
  · change i = k at h
    subst k
    change |j - m| = 1 at hd
    rcases abs_choice (j-m) with hab | hab
    · exact Or.inr ⟨.inr (i,j),Prod.ext rfl (by dsimp [gridTail]; omega),rfl⟩
    · exact Or.inl ⟨.inr (i,m),Prod.ext rfl (by dsimp [gridTail]; omega),rfl⟩
  · change j = m at h
    subst m
    change |i - k| = 1 at hd
    rcases abs_choice (i-k) with hab | hab
    · exact Or.inr ⟨.inl (i,j),Prod.ext (by dsimp [gridTail]; omega) rfl,rfl⟩
    · exact Or.inl ⟨.inl (k,j),Prod.ext (by dsimp [gridTail]; omega) rfl,rfl⟩

/-- Construct the finite grid minor from the branch-set formulation. The orientation of
    each selected bridge follows the canonical orientation of its lattice edge. -/
theorem grid_branch_bound [DecidableEq V] [Fintype V] [Fintype E] (s t : E → V)
    (hne : ∀ e, s e ≠ t e) (simple : Function.Injective (fun e => ({s e,t e} : Finset V)))
    (R : V → Set GridPoint)
    (Rprop : ∀ v, (R v).Finite ∧ (R v).Nonempty ∧ (squareGrid.induce (R v)).Preconnected)
    (Rdis : ∀ v w, v ≠ w → Disjoint (R v) (R w))
    (bridge : ∀ e, ∃ x ∈ R (s e), ∃ y ∈ R (t e), squareGrid.Adj x y) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  classical
  let (v : V) : Fintype (R v) := (Rprop v).1.fintype
  let W := (v : V) × R v
  let pos (w : W) : GridPoint := w.2.val
  have posinj : Function.Injective pos := by
    rintro ⟨v,x⟩ ⟨w,y⟩ he
    have hvw : v = w := by
      by_contra h
      exact Set.disjoint_left.mp (Rdis _ _ h) x.property ((show x.val = y.val from he) ▸ y.property)
    subst w
    exact congrArg (Sigma.mk v) (Subtype.ext he)
  have chooseBridge (e : E) : ∃ (a b : W) (d : GridEdge),
      (a.1 = s e ∧ b.1 = t e ∨ a.1 = t e ∧ b.1 = s e) ∧
      gridTail d = pos a ∧ gridHead d = pos b := by
    obtain ⟨x,hx,y,hy,hxy⟩ := bridge e
    rcases grid_arrow hxy with ⟨d,hd1,hd2⟩ | ⟨d,hd1,hd2⟩
    · exact ⟨⟨_,x,hx⟩,⟨_,y,hy⟩,d,Or.inl ⟨rfl,rfl⟩,hd1,hd2⟩
    · exact ⟨⟨_,y,hy⟩,⟨_,x,hx⟩,d,Or.inr ⟨rfl,rfl⟩,hd1,hd2⟩
  choose a b d owners tail head using chooseBridge
  have pairEq (e : E) : ({(a e).1,(b e).1} : Finset V) = {s e,t e} := by
    rcases owners e with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simp [ha,hb]
    · rw [ha,hb,Finset.pair_comm]
  have distinct (e : E) : (a e).1 ≠ (b e).1 := by
    rcases owners e with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simpa [ha,hb] using hne e
    · simpa [ha,hb] using (hne e).symm
  let J := {p : W × W // p.1.1 = p.2.1 ∧ ∃ k, gridTail k = pos p.1 ∧ gridHead k = pos p.2}
  have hJ (j : J) := j.property.2
  choose d' jt jh using hJ
  let src : E ⊕ J → W := Sum.elim a (fun j => j.val.1)
  let dst : E ⊕ J → W := Sum.elim b (fun j => j.val.2)
  let key : E ⊕ J → GridEdge := Sum.elim d d'
  have T (k : E ⊕ J) : gridTail (key k) = pos (src k) := by
    rcases k with e | j
    · exact tail e
    · exact jt j
  have H (k : E ⊕ J) : gridHead (key k) = pos (dst k) := by
    rcases k with e | j
    · exact head e
    · exact jh j
  have inj : Function.Injective key := by
    intro k k' he
    have hs := posinj ((T k).symm.trans ((congrArg gridTail he).trans (T k')))
    have ht := posinj ((H k).symm.trans ((congrArg gridHead he).trans (H k')))
    rcases k with e | j <;> rcases k' with f | i
    · apply congrArg Sum.inl
      apply simple
      exact (pairEq e).symm.trans ((congrArg₂ (fun x y : W => ({x.1,y.1} : Finset V)) hs ht).trans
        (pairEq f))
    · exfalso
      exact distinct e ((congrArg Sigma.fst hs).trans (i.property.1.trans (congrArg Sigma.fst ht).symm))
    · exfalso
      exact distinct f ((congrArg Sigma.fst hs).symm.trans (j.property.1.trans (congrArg Sigma.fst ht)))
    · exact congrArg Sum.inr (Subtype.ext (Prod.ext hs ht))
  let anchor (v : V) : W := ⟨v, Classical.choose (Rprop v).2.1, Classical.choose_spec (Rprop v).2.1⟩
  let rel (x y : W) := ∃ j : J, src (.inr j) = x ∧ dst (.inr j) = y
  have step {v : V} {x y : R v} (adj : (squareGrid.induce (R v)).Adj x y) :
      Relation.EqvGen rel (⟨v,x⟩ : W) ⟨v,y⟩ := by
    rcases grid_arrow adj with h | h
    · exact .rel _ _ ⟨⟨(⟨v,x⟩,⟨v,y⟩),rfl,h⟩,rfl,rfl⟩
    · exact .symm _ _ (.rel _ _ ⟨⟨(⟨v,y⟩,⟨v,x⟩),rfl,h⟩,rfl,rfl⟩)
  have joins {v : V} {x y : R v} (p : (squareGrid.induce (R v)).Walk x y) :
      Relation.EqvGen rel (⟨v,x⟩ : W) ⟨v,y⟩ := by
    induction p with
    | nil => exact .refl _
    | cons adj _ ih => exact .trans _ _ _ (step adj) ih
  apply euler_grid_minor src dst pos posinj key inj (funext T) (funext H) Sigma.fst anchor
    (fun j => j.property.1) _ distinct
  · intro e f he
    exact simple ((pairEq e).symm.trans (he.trans (pairEq f)))
  · rintro ⟨v,w⟩
    obtain ⟨p⟩ := (Rprop v).2.2 (anchor v).2 w
    exact joins p

open scoped EuclideanGeometry

/-- The Euler edge bound directly in terms of disjoint compact connected Euclidean patches
    and disjoint compact connected edge corridors with the prescribed incidence relation. -/
theorem grid_patch_bound [DecidableEq V] [Fintype V] [Fintype E] (s t : E → V)
    (hne : ∀ e, s e ≠ t e) (simple : Function.Injective (fun e => ({s e,t e} : Finset V)))
    (B : V → Set ℝ²) (C : E → Set ℝ²)
    (Bprop : ∀ v, (B v).Nonempty ∧ IsCompact (B v) ∧ IsPreconnected (B v))
    (Cprop : ∀ e, IsCompact (C e) ∧ IsPreconnected (C e))
    (BB : ∀ v w, v ≠ w → Disjoint (B v) (B w)) (CC : ∀ e f, e ≠ f → Disjoint (C e) (C f))
    (touch : ∀ e v, ¬Disjoint (C e) (B v) ↔ s e = v ∨ t e = v) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  let K : V ⊕ E → Set ℝ² := Sum.elim B C
  obtain ⟨A,info,dis⟩ := plane_grid_realization K
    (fun i => by cases i with | inl v => exact (Bprop v).2.1 | inr e => exact (Cprop e).1)
    (fun i => by cases i with | inl v => exact (Bprop v).2.2 | inr e => exact (Cprop e).2)
  have nonempty (v : V) : (A (.inl v)).Nonempty := by
    by_contra! hn
    have hD := (dis (.inl v) (.inl v)).mp (by simp [hn])
    exact (Bprop v).1.ne_empty (disjoint_self.mp hD)
  obtain ⟨R,hR,hdis,hbridge⟩ := shrink_connectors squareGrid s t hne (A ∘ Sum.inl) (A ∘ Sum.inr)
    (fun v => (info (.inl v)).1) (fun e => (info (.inr e)).1) nonempty
    (fun v => (info (.inl v)).2) (fun e => (info (.inr e)).2)
    (fun v w h => (dis _ _).mpr (BB v w h)) (fun e f h => (dis _ _).mpr (CC e f h))
    (fun e v => (not_congr (dis (.inr e) (.inl v))).trans (touch e v))
  exact grid_branch_bound s t hne simple R hR hdis hbridge

end OMA.Grid652

/- Splitting a finite plane drawing into disjoint vertex stars and the
middle thirds of its arcs, with exactly the original incidence relation. -/
namespace OMA.Grid652
open Set
open scoped EuclideanGeometry Classical

private noncomputable def loCut : unitInterval := ⟨1/3, by constructor <;> norm_num⟩
private noncomputable def hiCut : unitInterval := ⟨2/3, by constructor <;> norm_num⟩

private lemma cuts : (0 : unitInterval) < loCut ∧ loCut < hiCut ∧ hiCut < 1 := by
  change (0:ℝ) < 1/3 ∧ (1:ℝ)/3 < 2/3 ∧ (2:ℝ)/3 < 1
  norm_num

private structure DrawArc (Q : Finset ℝ²) where
  src : Q
  dst : Q
  path : Path (src : ℝ²) (dst : ℝ²)
  inj : Function.Injective path
  vertex : ∀ (v : Q), (v : ℝ²) ∈ range path → v = src ∨ v = dst

private def DrawArc.tip {Q} (d : DrawArc Q) : Bool → Q
  | false => d.src
  | true => d.dst

private def outerTimes : Bool → Set unitInterval
  | false => Icc 0 loCut
  | true => Icc hiCut 1

private def DrawArc.outer {Q} (d : DrawArc Q) (b : Bool) : Set ℝ² :=
  d.path '' outerTimes b

private def DrawArc.middle {Q} (d : DrawArc Q) : Set ℝ² :=
  d.path '' Icc loCut hiCut

private lemma DrawArc.outer_props {Q} (d : DrawArc Q) (b : Bool) :
    (d.tip b : ℝ²) ∈ d.outer b ∧ IsCompact (d.outer b) ∧ IsPreconnected (d.outer b) := by
  cases b
  · exact ⟨⟨0, ⟨le_rfl, cuts.1.le⟩, d.path.source⟩, isCompact_Icc.image d.path.continuous,
      isPreconnected_Icc.image _ d.path.continuous.continuousOn⟩
  · exact ⟨⟨1, ⟨cuts.2.2.le, le_rfl⟩, d.path.target⟩, isCompact_Icc.image d.path.continuous,
      isPreconnected_Icc.image _ d.path.continuous.continuousOn⟩

private lemma DrawArc.outer_vertex {Q} (d : DrawArc Q) (b : Bool) (v : Q)
    (h : (v : ℝ²) ∈ d.outer b) : v = d.tip b := by
  obtain ⟨t, ht, hv⟩ := h
  rcases d.vertex v ⟨t, hv⟩ with hx | hy
  · cases b
    · exact hx
    · have he : t = 0 := d.inj (hv.trans ((congrArg Subtype.val hx).trans d.path.source.symm))
      have hle : hiCut ≤ 0 := he ▸ ht.1
      exact ((cuts.1.trans cuts.2.1).not_ge hle).elim
  · cases b
    · have he : t = 1 := d.inj (hv.trans ((congrArg Subtype.val hy).trans d.path.target.symm))
      have hle : 1 ≤ loCut := he ▸ ht.2
      exact ((cuts.2.1.trans cuts.2.2).not_ge hle).elim
    · exact hy

private lemma DrawArc.middle_avoids {Q} (d : DrawArc Q) (v : Q) :
    (v : ℝ²) ∉ d.middle := by
  rintro ⟨t, ht, hv⟩
  rcases d.vertex v ⟨t, hv⟩ with hx | hy
  · have he : t = 0 := d.inj (hv.trans ((congrArg Subtype.val hx).trans d.path.source.symm))
    exact cuts.1.not_ge (he ▸ ht.1)
  · have he : t = 1 := d.inj (hv.trans ((congrArg Subtype.val hy).trans d.path.target.symm))
    exact cuts.2.2.not_ge (he ▸ ht.2)

private lemma DrawArc.side_unique {Q} (d : DrawArc Q) {b c : Bool} {z : ℝ²}
    (hb : z ∈ d.outer b) (hc : z ∈ d.outer c) : b = c := by
  obtain ⟨t, ht, rfl⟩ := hb
  obtain ⟨u, hu, he⟩ := hc
  have := d.inj he
  subst u
  cases b <;> cases c
  · rfl
  · exact (cuts.2.1.not_ge (le_trans hu.1 ht.2)).elim
  · exact (cuts.2.1.not_ge (le_trans ht.1 hu.2)).elim
  · rfl

private lemma DrawArc.middle_meets {Q} (d : DrawArc Q) (b : Bool) :
    (d.middle ∩ d.outer b).Nonempty := by
  cases b
  · exact ⟨d.path loCut, ⟨loCut, ⟨le_rfl, cuts.2.1.le⟩, rfl⟩,
      ⟨loCut, ⟨cuts.1.le, le_rfl⟩, rfl⟩⟩
  · exact ⟨d.path hiCut, ⟨hiCut, ⟨cuts.2.1.le, le_rfl⟩, rfl⟩,
      ⟨hiCut, ⟨le_rfl, cuts.2.2.le⟩, rfl⟩⟩

/-- Each branch set consists of its vertex and the adjacent outer thirds. Each
connector is a middle third. The compact pieces can then be rasterized jointly. -/
theorem split_drawing (Q : Finset ℝ²) (S : Finset Q) (E : Finset ℕ)
    (edge : ℕ → Finset Q) (curve : ℕ → Set ℝ²)
    (hd : ∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
      ∃ γ : Path (x : ℝ²) (y : ℝ²), Function.Injective γ ∧ curve i = range γ ∧
        ∀ v : Q, (v : ℝ²) ∈ curve i → v ∈ edge i)
    (hcross : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → curve i ∩ curve j ⊆
      Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q)) :
    ∃ (B : S → Set ℝ²) (C : E → Set ℝ²),
      (∀ v, (B v).Nonempty ∧ IsCompact (B v) ∧ IsPreconnected (B v)) ∧
      (∀ e, IsCompact (C e) ∧ IsPreconnected (C e)) ∧
      (∀ v w, v ≠ w → Disjoint (B v) (B w)) ∧
      (∀ e f, e ≠ f → Disjoint (C e) (C f)) ∧
      (∀ e v, ¬ Disjoint (C e) (B v) ↔ v.val ∈ edge e.val) := by
  classical
  have arcs (e : E) : ∃ d : DrawArc Q, edge e.val = {d.src,d.dst} ∧
      curve e.val = range d.path := by
    obtain ⟨x,y,_,hed,γ,hi,hγ,hv⟩ := hd e e.2
    refine ⟨⟨x,y,γ,hi,fun v h => ?_⟩, hed, hγ⟩
    simpa only [hed, Finset.mem_insert, Finset.mem_singleton] using hv v (hγ ▸ h)
  choose d ends full using arcs
  have crossing {e f : E} (hef : e ≠ f) {z : ℝ²} (he : z ∈ range (d e).path)
      (hf : z ∈ range (d f).path) : ∃ v : Q, (v : ℝ²) = z := by
    have h := hcross e e.2 f f.2 (fun h => hef (Subtype.ext h))
      ⟨(full e).symm ▸ he, (full f).symm ▸ hf⟩
    exact ⟨h.choose,h.choose_spec.2⟩
  let tips (v : S) := {p : E × Bool // (d p.1).tip p.2 = v.val}
  let part (v : S) : Option (tips v) → Set ℝ²
    | none => {(v.val : ℝ²)}
    | some p => (d p.val.1).outer p.val.2
  let B (v : S) := ⋃ k, part v k
  have piece (v : S) (k : Option (tips v)) :
      (v.val : ℝ²) ∈ part v k ∧ IsCompact (part v k) ∧ IsPreconnected (part v k) := by
    cases k with
    | none => exact ⟨mem_singleton _, isCompact_singleton, isPreconnected_singleton⟩
    | some p => simpa only [part, ← p.property] using (d p.val.1).outer_props p.val.2
  have memB {v : S} {z : ℝ²} (h : z ∈ B v) :
      z = (v.val : ℝ²) ∨ ∃ e b, (d e).tip b = v.val ∧ z ∈ (d e).outer b := by
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    cases k with
    | none => exact Or.inl hk
    | some p => exact Or.inr ⟨_,_,p.property,hk⟩
  have vertexB {v : S} (x : Q) (h : (x : ℝ²) ∈ B v) : x = v.val := by
    rcases memB h with hx | ⟨e,b,ht,hx⟩
    · exact Subtype.ext hx
    · exact ((d e).outer_vertex b x hx).trans ht
  have wholeOuter {e : E} {b z} (h : z ∈ (d e).outer b) : z ∈ range (d e).path :=
    ⟨h.choose, h.choose_spec.2⟩
  have wholeMiddle {e : E} {z} (h : z ∈ (d e).middle) : z ∈ range (d e).path :=
    ⟨h.choose, h.choose_spec.2⟩
  refine ⟨B,fun e => (d e).middle, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact ⟨⟨_,mem_iUnion.mpr ⟨none,(piece v none).1⟩⟩,
      isCompact_iUnion (fun k => (piece v k).2.1),
      isPreconnected_iUnion ⟨_,mem_iInter.mpr (fun k => (piece v k).1)⟩
        (fun k => (piece v k).2.2)⟩
  · exact fun e => ⟨isCompact_Icc.image (d e).path.continuous,
      isPreconnected_Icc.image _ (d e).path.continuous.continuousOn⟩
  · intro v w hne
    apply Set.disjoint_left.mpr
    intro z hv hw
    apply hne
    apply Subtype.ext
    rcases memB hv with rfl | ⟨e,b,ht,he⟩
    · exact vertexB _ hw
    rcases memB hw with rfl | ⟨f,c,hu,hf⟩
    · exact (vertexB _ hv).symm
    by_cases h : e = f
    · subst f
      rw [← ht, ← hu, (d e).side_unique he hf]
    · obtain ⟨x,rfl⟩ := crossing h (wholeOuter he) (wholeOuter hf)
      exact (vertexB x hv).symm.trans (vertexB x hw)
  · intro e f hne
    apply Set.disjoint_left.mpr
    intro z he hf
    obtain ⟨x,rfl⟩ := crossing hne (wholeMiddle he) (wholeMiddle hf)
    exact (d e).middle_avoids x he
  · intro e v
    constructor
    · intro hn
      obtain ⟨z, he, hv⟩ := not_disjoint_iff.mp hn
      rcases memB hv with rfl | ⟨f,b,ht,hf⟩
      · exact ((d e).middle_avoids _ he).elim
      by_cases h : e = f
      · subst f
        rw [ends, ← ht]
        cases b <;> simp [DrawArc.tip]
      · obtain ⟨x,rfl⟩ := crossing h (wholeMiddle he) (wholeOuter hf)
        exact ((d e).middle_avoids x he).elim
    · intro hv
      have side : ∃ b, (d e).tip b = v.val := by
        rw [ends, Finset.mem_insert, Finset.mem_singleton] at hv
        exact hv.elim (fun h => ⟨false,h.symm⟩) (fun h => ⟨true,h.symm⟩)
      obtain ⟨b,hb⟩ := side
      obtain ⟨z,hz,hleg⟩ := (d e).middle_meets b
      exact not_disjoint_iff.mpr ⟨z,hz,mem_iUnion.mpr ⟨some (⟨(e,b),hb⟩ : tips v),hleg⟩⟩

end OMA.Grid652

namespace OMA.Grid652
open Set
open scoped EuclideanGeometry Classical

theorem plane_drawing_bound (Q : Finset ℝ²) (S : Finset Q) (E : Finset ℕ)
    (edge : ℕ → Finset Q) (curve : ℕ → Set ℝ²)
    (hd : ∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
      ∃ γ : Path (x : ℝ²) (y : ℝ²), Function.Injective γ ∧ curve i = range γ ∧
        ∀ v : Q, (v : ℝ²) ∈ curve i → v ∈ edge i)
    (inside : ∀ i ∈ E, edge i ⊆ S) (inj : Set.InjOn edge (E : Set ℕ))
    (cross : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → curve i ∩ curve j ⊆
      Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q)) : E.card ≤ 3 * S.card := by
  classical
  have ep (e : E) : ∃ s t : S, s ≠ t ∧ edge e.val = {s.val,t.val} := by
    obtain ⟨x,y,hne,hed,_⟩ := hd e e.2
    have hx := inside e e.2 (show x ∈ edge e.val by simp [hed])
    have hy := inside e e.2 (show y ∈ edge e.val by simp [hed])
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,fun h => hne (congrArg Subtype.val h),hed⟩
  choose s t hne hed using ep
  have simple : Function.Injective (fun e => ({s e,t e} : Finset S)) := by
    intro e f h
    apply Subtype.ext
    apply inj e.2 f.2
    rw [hed e, hed f]
    simpa using congrArg (Finset.image (Subtype.val : S → Q)) h
  obtain ⟨B,C,hB,hC,hBB,hCC,ht⟩ := split_drawing Q S E edge curve hd cross
  have touch (e : E) (v : S) : ¬ Disjoint (C e) (B v) ↔ s e = v ∨ t e = v := by
    rw [ht, hed e, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.imp (fun h => Subtype.ext h.symm) (fun h => Subtype.ext h.symm)
    · exact fun h => h.imp (fun h => congrArg Subtype.val h.symm) (fun h => congrArg Subtype.val h.symm)
  simpa using grid_patch_bound s t hne simple B C hB hC hBB hCC touch

end OMA.Grid652

end


namespace OMA.Crossing

open Finset

private theorem samples_containing {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) (A : Finset V) :
    (univ.filter (fun f : V → Fin (r+1) => A ⊆ (univ.filter (fun v => f v = 0)))).card =
      (r+1)^(Fintype.card V-A.card) := by
  classical
  let t (v : V) : Finset (Fin (r+1)) := if v ∈ A then {0} else univ
  have he : univ.filter (fun f : V → Fin (r+1) => A ⊆ (univ.filter (fun v => f v = 0))) = Fintype.piFinset t := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h v
      by_cases hv : v ∈ A
      · have hv' := h hv
        simpa [t,hv] using hv'
      · simp [t,hv]
    · intro h v hv
      have hv' := h v
      simpa [t,hv] using hv'
  rw [he, Fintype.card_piFinset]
  have hc (v : V) : (t v).card = if v ∈ A then 1 else r+1 := by
    by_cases hv : v ∈ A <;> simp [t,hv]
  simp_rw [hc]
  rw [prod_ite]
  simp [show (univ.filter fun v => v ∉ A) = Aᶜ by ext; simp, card_compl]

private theorem sum_surviving {V α : Type*} [Fintype V] [DecidableEq V]
    (r j : ℕ) (E : Finset α) (verts : α → Finset V) (hj : ∀ e ∈ E, (verts e).card = j) :
    ∑ f : V → Fin (r+1), (E.filter (fun e => verts e ⊆ (univ.filter (fun v => f v = 0)))).card =
      E.card * (r+1)^(Fintype.card V-j) := by
  classical
  calc
    _ = ∑ e ∈ E, (univ.filter (fun f : V → Fin (r+1) => verts e ⊆ (univ.filter (fun v => f v = 0)))).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := (univ : Finset (V → Fin (r+1)))) (t := E)
        (fun (f : V → Fin (r+1)) (e : α) => verts e ⊆ univ.filter (fun v => f v = 0))
    _ = _ := by
      simp only [samples_containing]
      rw [sum_congr rfl (fun e he => by rw [hj e he])]
      simp

/-- Suppose every induced subdrawing satisfies the linear planarization inequality:
the number of surviving edges is at most three times the vertices plus the surviving
crossings. For edges supported on pairs and crossings supported on four distinct vertices,
sampling a 1/r fraction of the vertices amplifies this to a cubic crossing bound. -/
theorem sample_crossing_bound {V α β : Type*} [Fintype V] [DecidableEq V]
    (E : Finset α) (C : Finset β) (edge : α → Finset V) (cross : β → Finset V)
    (he : ∀ e ∈ E, (edge e).card = 2) (hc : ∀ c ∈ C, (cross c).card = 4)
    (hV : 4 ≤ Fintype.card V)
    (planar : ∀ S : Finset V, (E.filter (fun e => edge e ⊆ S)).card ≤
        3 * S.card + (C.filter (fun c => cross c ⊆ S)).card)
    (r : ℕ) (hr : 1 ≤ r) :
    E.card * r^2 ≤ 3 * Fintype.card V * r^3 + C.card := by
  classical
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  let n := Fintype.card V
  have h := sum_le_sum (s := (univ : Finset (V → Fin (r+1)))) (fun f _ => planar ((univ.filter (fun v => f v = 0))))
  have hvertex (f : V → Fin (r+1)) :
      (univ.filter (fun e : V => ({e} : Finset V) ⊆ (univ.filter (fun v => f v = 0)))).card = ((univ.filter (fun v => f v = 0))).card := by simp
  have hvertices := sum_surviving (V := V) r 1 univ (fun e : V => {e}) (by simp)
  simp_rw [hvertex,card_univ] at hvertices
  rw [sum_add_distrib, ← mul_sum, hvertices, sum_surviving _ _ _ _ he, sum_surviving _ _ _ _ hc] at h
  have hpow (j : ℕ) (hj : j ≤ 4) :
      (r+1)^(Fintype.card V-j) = (r+1)^(4-j) * (r+1)^(Fintype.card V-4) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow 2 (by decide), hpow 1 (by decide)] at h
  norm_num at h
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < r+1) (n-4))
  simpa only [n, Nat.succ_eq_add_one, add_mul, mul_assoc] using h

/-- A drawing with at least 12 edges per vertex and the planarization inequality
has at least e³/(288 v²) crossings. -/
theorem cubic_crossing_bound {V α β : Type*} [Fintype V] [DecidableEq V]
    (E : Finset α) (C : Finset β) (edge : α → Finset V) (cross : β → Finset V)
    (he : ∀ e ∈ E, (edge e).card = 2) (hc : ∀ c ∈ C, (cross c).card = 4)
    (hV : 4 ≤ Fintype.card V) (hdense : 12 * Fintype.card V ≤ E.card)
    (planar : ∀ S : Finset V, (E.filter (fun e => edge e ⊆ S)).card ≤
        3 * S.card + (C.filter (fun c => cross c ⊆ S)).card) :
    E.card^3 ≤ 288 * (Fintype.card V)^2 * C.card := by
  let n := Fintype.card V
  let r := E.card / (6*n)
  have hn : 0 < n := by dsimp [n]; omega
  have hr : 1 ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (by dsimp [n] at *; omega)
  have hsplit := sample_crossing_bound E C edge cross he hc hV planar r hr
  have hu : r * (6*n) ≤ E.card := Nat.div_mul_le_self _ _
  have hq : E.card ≤ 12*n*r := by
    have hlt : E.card < (r+1)*(6*n) := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self r)
    have hrr : r+1 ≤ 2*r := by omega
    exact hlt.le.trans ((Nat.mul_le_mul_right _ hrr).trans_eq (by ring))
  have hcross : E.card*r^2 ≤ 2*C.card := by
    change E.card * r^2 ≤ 3*n*r^3 + C.card at hsplit
    nlinarith only [hsplit, Nat.mul_le_mul_right (r^2) hu]
  calc
    E.card^3 = E.card^2 * E.card := by ring
    _ ≤ (12*n*r)^2 * E.card := by gcongr
    _ = (144*n^2) * (E.card*r^2) := by ring
    _ ≤ (144*n^2) * (2*C.card) := Nat.mul_le_mul_left _ hcross
    _ = _ := by change _ = 288*n^2*C.card; ring

end OMA.Crossing

namespace OMA.UnitAreaStraightDrawings

open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical

/-- Euler's linear edge bound for a straight-line drawing with disjoint edge interiors. -/
def H1 : Prop :=
  ∀ (Q : Finset ℝ²) (S : Finset Q) (E : Finset ℕ) (edge : ℕ → Finset Q) (curve : ℕ → Set ℝ²),
  (∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
    curve i = segment ℝ (x : ℝ²) (y : ℝ²) ∧
      ∀ v : Q, (v : ℝ²) ∈ curve i → v ∈ edge i) →
  (∀ i ∈ E, edge i ⊆ S) → Set.InjOn edge (E : Set ℕ) →
  (∀ i ∈ E, ∀ j ∈ E, i ≠ j → curve i ∩ curve j ⊆ Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q)) →
  E.card ≤ 3 * S.card

/-- Removing the first edge of each crossing suffices for every induced subdrawing. -/
theorem induced_edges {Q : Finset ℝ²} (planar : H1) (E : Finset ℕ) (edge : ℕ → Finset Q)
    (curve : ℕ → Set ℝ²) (C : Finset (ℕ × ℕ))
    (drawn : ∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
      curve i = segment ℝ (x : ℝ²) (y : ℝ²) ∧
        ∀ v : Q, (v : ℝ²) ∈ curve i → v ∈ edge i)
    (inj : Set.InjOn edge (E : Set ℕ))
    (meet : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → (i,j) ∉ C → curve i ∩ curve j ⊆ Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q))
    (S : Finset Q) : (E.filter (fun i => edge i ⊆ S)).card ≤ 3 * S.card +
      (C.filter (fun ij => edge ij.1 ∪ edge ij.2 ⊆ S)).card := by
  let F := E.filter (fun i => edge i ⊆ S)
  let K := C.filter (fun ij => edge ij.1 ∪ edge ij.2 ⊆ S)
  let G := F \ K.image Prod.fst
  have hsub {i} (hi : i ∈ G) : i ∈ F := (mem_sdiff.mp hi).1
  have hE {i} (hi : i ∈ G) : i ∈ E := (mem_filter.mp (hsub hi)).1
  have hgood : G.card ≤ 3 * S.card := by
    apply planar Q S G edge curve (fun i hi => drawn i (hE hi))
      (fun _ hi => (mem_filter.mp (hsub hi)).2) (fun _ hi _ hj eq => inj (hE hi) (hE hj) eq)
    intro i hi j hj hij
    apply meet i (hE hi) j (hE hj) hij
    intro hc
    exact (mem_sdiff.mp hi).2 (mem_image.mpr ⟨(i,j), mem_filter.mpr
      ⟨hc, union_subset (mem_filter.mp (hsub hi)).2 (mem_filter.mp (hsub hj)).2⟩, rfl⟩)
  calc F.card ≤ G.card + (K.image Prod.fst).card := card_le_card_sdiff_add_card
       _ ≤ 3 * S.card + K.card := Nat.add_le_add hgood card_image_le


end OMA.UnitAreaStraightDrawings


/- Consecutive points on rich lines give the straight-line incidence drawing
in Székely's proof of the Szemerédi–Trotter theorem. -/

namespace OMA.Segments1069
open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical

structure Chain (Q : Finset ℝ²) (l : AffineSubspace ℝ ℝ²) where
  n : ℕ
  map : ℝ →ᵃ[ℝ] ℝ²
  inj : Function.Injective map
  onLine : ∀ t, map t ∈ l
  param : Fin (n+1) ↪o ℝ
  vertex_mem : ∀ i, map (param i) ∈ Q
  covers : ∀ x ∈ Q, x ∈ l → ∃ i, map (param i) = x

noncomputable def build (Q : Finset ℝ²) (l : AffineSubspace ℝ ℝ²)
    (hl : IsLine l) (hcard : 2 ≤ ((Q : Set ℝ²) ∩ (l : Set ℝ²)).ncard) :
    {A : Chain Q l // A.n + 1 = ((Q : Set ℝ²) ∩ (l : Set ℝ²)).ncard} := by
  classical
  apply Classical.choice
  let U := Q.filter (fun p => p ∈ l)
  have size : ((Q : Set ℝ²) ∩ (l : Set ℝ²)).ncard = U.card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext; simp [U]
  obtain ⟨a,_,b,_,hab,heq⟩ := Erdos211.mem_determinedLines.mp
    (Erdos211.determinedLines_eq.mpr ⟨hl,hcard⟩)
  let φ : ℝ →ᵃ[ℝ] ℝ² := AffineMap.lineMap a b
  have inj : Function.Injective φ := AffineMap.lineMap_injective _ hab
  have rep (x : U) : ∃ t : ℝ, φ t = x.val := by
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    exact heq ▸ (mem_filter.mp x.property).2
  let t (x : U) := (rep x).choose
  have ht (x : U) : φ (t x) = x.val := (rep x).choose_spec
  have hinj : Function.Injective t := fun x y h => Subtype.ext ((ht x).symm.trans ((congrArg φ h).trans (ht y)))
  let F := (univ : Finset U).image t
  have count : F.card = U.card := (card_image_of_injective _ hinj).trans (by simp)
  let m := U.card - 1
  have hm : m+1 = U.card := by dsimp [m]; omega
  let θ := F.orderEmbOfFin (count.trans hm.symm)
  refine ⟨⟨⟨m,φ,inj,fun z => heq ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _,θ,?_,?_⟩,hm.trans size.symm⟩⟩
  · intro i
    obtain ⟨x,_,hx⟩ := mem_image.mp (F.orderEmbOfFin_mem (count.trans hm.symm) i)
    change φ (θ i) ∈ Q
    rw [← hx,ht]
    exact (mem_filter.mp x.property).1
  · intro x hx hxl
    let v : U := ⟨x,mem_filter.mpr ⟨hx,hxl⟩⟩
    have hf : t v ∈ F := mem_image.mpr ⟨v,mem_univ _,rfl⟩
    obtain ⟨i,hi⟩ := (F.orderIsoOfFin (count.trans hm.symm)).surjective ⟨t v,hf⟩
    exact ⟨i,(congrArg φ (congrArg Subtype.val hi)).trans (ht v)⟩

namespace Chain
variable {Q : Finset ℝ²} {l : AffineSubspace ℝ ℝ²} (A : Chain Q l)

noncomputable def pt (i : Fin (A.n+1)) : Q := ⟨_,A.vertex_mem i⟩

noncomputable def edge (i : Fin A.n) : Finset Q := {A.pt i.castSucc, A.pt i.succ}

def curve (i : Fin A.n) : Set ℝ² := segment ℝ (A.pt i.castSucc : ℝ²) (A.pt i.succ : ℝ²)

theorem pt_inj : Function.Injective A.pt := fun _ _ h => A.param.injective (A.inj (congrArg Subtype.val h))

theorem ends_ne (i : Fin A.n) : A.pt i.castSucc ≠ A.pt i.succ :=
  fun e => Fin.castSucc_lt_succ.ne (A.pt_inj e)

theorem edge_card (i : Fin A.n) : (A.edge i).card = 2 := by simp [edge,A.ends_ne]

theorem asInterval (i : Fin A.n) :
    A.curve i = A.map '' Set.Icc (A.param i.castSucc) (A.param i.succ) := by
  rw [← segment_eq_Icc (A.param.monotone Fin.castSucc_lt_succ.le), image_segment]
  rfl

theorem on (i : Fin A.n) {x : ℝ²} (hx : x ∈ A.curve i) : x ∈ l := by
  obtain ⟨r,_,rfl⟩ := A.asInterval i ▸ hx
  exact A.onLine r

theorem mem_iff (i : Fin A.n) (v : Q) : (v : ℝ²) ∈ A.curve i ↔ v ∈ A.edge i := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := A.covers v v.property (A.on i h)
    obtain ⟨r,hr,he⟩ := A.asInterval i ▸ h
    obtain rfl : r = A.param j := A.inj (he.trans hj.symm)
    have h₁ := A.param.le_iff_le.mp hr.1
    have h₂ := A.param.le_iff_le.mp hr.2
    have alleq : j = i.castSucc ∨ j = i.succ := by
      change i.val ≤ j.val at h₁
      change j.val ≤ i.val + 1 at h₂
      by_cases hj' : j.val = i.val
      · exact Or.inl (Fin.ext hj')
      · exact Or.inr (Fin.ext (by change j.val = i.val+1; omega))
    have e : A.pt j = v := Subtype.ext hj
    rcases alleq with rfl | rfl <;> simp [edge,← e]
  · intro h
    rcases mem_insert.mp h with rfl | h
    · exact left_mem_segment _ _ _
    obtain rfl := mem_singleton.mp h
    exact right_mem_segment _ _ _

theorem uniqueOutside {i j : Fin A.n} {x : ℝ²} (hx : x ∉ Q)
    (hi : x ∈ A.curve i) (hj : x ∈ A.curve j) : i = j := by
  obtain ⟨r,hr,rfl⟩ := A.asInterval i ▸ hi
  obtain ⟨s,hs,eq⟩ := A.asInterval j ▸ hj
  obtain rfl := A.inj eq
  have forbid {u v : Fin A.n} (hlt : u < v) (hu : s ≤ A.param u.succ)
      (hv : A.param v.castSucc ≤ s) : False := by
    have ord : A.param u.succ ≤ A.param v.castSucc := A.param.monotone (by simpa using hlt)
    have heq := le_antisymm hv (hu.trans ord)
    exact hx (heq ▸ A.vertex_mem v.castSucc)
  rcases lt_trichotomy i j with h | h | h
  · exact (forbid h hr.2 hs.1).elim
  · exact h
  · exact (forbid h hs.2 hr.1).elim

theorem simple {i j : Fin A.n} (he : A.edge i = A.edge j) : i = j := by
  have low (u v : Fin A.n) (h : A.edge u = A.edge v) : v ≤ u := by
    have hh : A.pt u.castSucc ∈ A.edge v := h ▸ mem_insert_self _ _
    rcases mem_insert.mp hh with hh | hh
    · exact le_of_eq ((Fin.castSucc_inj.mp (A.pt_inj hh)).symm)
    · have hv := congrArg Fin.val (A.pt_inj (mem_singleton.mp hh))
      change u.val = v.val + 1 at hv
      exact Fin.le_def.mpr (by omega)
  exact le_antisymm (low j i he.symm) (low i j he)

end Chain

private theorem unique_meet {l r : AffineSubspace ℝ ℝ²} (hl : IsLine l) (hr : IsLine r)
    (hne : l ≠ r) {x y : ℝ²} (xl : x ∈ l) (xr : x ∈ r) (yl : y ∈ l) (yr : y ∈ r) : x = y := by
  by_contra hxy
  exact hne ((Erdos211.line_pair_eq hl xl yl hxy).symm.trans (Erdos211.line_pair_eq hr xr yr hxy))

variable {Q : Finset ℝ²} {L : Finset (AffineSubspace ℝ ℝ²)}
  (A : (l : L) → Chain Q l.val)

private abbrev Tag := (l : L) × Fin (A l).n
private noncomputable abbrev endpoints (e : Tag A) := (A e.1).edge e.2
private abbrev carrier (e : Tag A) := (A e.1).curve e.2

private lemma tagged_simple (lines : ∀ l : L, IsLine l.val) : Function.Injective (endpoints A) := by
  rintro ⟨l,i⟩ ⟨r,j⟩ eq
  change (A l).edge i = (A r).edge j at eq
  have same : l = r := by
    by_contra h
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < ((A l).edge i).card by rw [Chain.edge_card]; decide)
    have onl (v : Q) (hv : v ∈ (A l).edge i) : v.val ∈ l.val := (A l).on i (((A l).mem_iff i v).mpr hv)
    have onr (v : Q) (hv : v ∈ (A l).edge i) : v.val ∈ r.val := (A r).on j (((A r).mem_iff j v).mpr (eq ▸ hv))
    exact hxy (Subtype.ext (unique_meet (lines l) (lines r) (fun e => h (Subtype.ext e))
      (onl x hx) (onr x hx) (onl y hy) (onr y hy)))
  subst r
  obtain rfl := (A l).simple eq
  rfl

private noncomputable def bad : Finset (Tag A × Tag A) :=
  univ.filter fun e => e.1 ≠ e.2 ∧ ∃ z : ℝ², z ∉ Q ∧ z ∈ carrier A e.1 ∧ z ∈ carrier A e.2

private lemma lines_ne {a b : Tag A} (h : (a,b) ∈ bad A) : a.1 ≠ b.1 := by
  rcases a with ⟨l,i⟩; rcases b with ⟨r,j⟩
  obtain ⟨hne,z,hz,hi,hj⟩ := (mem_filter.mp h).2
  change l ≠ r
  rintro rfl
  have eq : i = j := (A l).uniqueOutside hz hi hj
  subst j
  exact hne rfl

private lemma bad_card (lines : ∀ l : L, IsLine l.val) : (bad A).card ≤ L.card^2 := by
  let code (u : bad A) : L × L := (u.val.1.1,u.val.2.1)
  have inj : Function.Injective code := by
    rintro ⟨⟨⟨l,i⟩,⟨r,j⟩⟩,hu⟩ ⟨⟨⟨l',i'⟩,⟨r',j'⟩⟩,hv⟩ eq
    obtain ⟨e₁,e₂⟩ : l = l' ∧ r = r' := Prod.mk.inj eq
    subst l'; subst r'
    obtain ⟨_,x,hx,hi,hj⟩ := (mem_filter.mp hu).2
    obtain ⟨_,y,hy,hi',hj'⟩ := (mem_filter.mp hv).2
    have hne : l ≠ r := lines_ne A hu
    obtain rfl := unique_meet (lines l) (lines r) (fun e => hne (Subtype.ext e))
      ((A l).on i hi) ((A r).on j hj) ((A l).on i' hi') ((A r).on j' hj')
    obtain rfl := (A l).uniqueOutside hy hi hi'
    obtain rfl := (A r).uniqueOutside hy hj hj'
    rfl
  simpa [sq] using Fintype.card_le_of_injective code inj

private lemma four {a b : Tag A} (lines : ∀ l : L, IsLine l.val) (hab : (a,b) ∈ bad A) :
    (endpoints A a ∪ endpoints A b).card = 4 := by
  obtain ⟨_,z,hz,ha,hb⟩ := (mem_filter.mp hab).2
  have hd : Disjoint (endpoints A a) (endpoints A b) := by
    refine disjoint_left.mpr fun v hv hw => ?_
    have e : (v : ℝ²) = z := unique_meet (lines a.1) (lines b.1)
      (fun e => lines_ne A hab (Subtype.ext e))
      ((A _).on a.2 (((A _).mem_iff a.2 v).mpr hv)) ((A _).on b.2 (((A _).mem_iff b.2 v).mpr hw))
      ((A _).on a.2 ha) ((A _).on b.2 hb)
    exact hz (e ▸ v.property)
  rw [card_union_of_disjoint hd,Chain.edge_card,Chain.edge_card]


/-- Draw all segments and number them by natural numbers, as required by the reduction. -/
theorem drawing : ∀ (Q : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)) (k : ℕ), 2 ≤ k →
  (∀ l ∈ L, IsLine l ∧ k ≤ ((Q : Set ℝ²) ∩ (l : Set ℝ²)).ncard) →
  ∃ (E : Finset ℕ) (edge : ℕ → Finset Q) (curve : ℕ → Set ℝ²) (C : Finset (ℕ × ℕ)),
  (∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
    curve i = segment ℝ (x : ℝ²) (y : ℝ²) ∧
    ∀ v : Q, (v : ℝ²) ∈ curve i → v ∈ edge i) ∧
  Set.InjOn edge (E : Set ℕ) ∧
  (∀ i ∈ E, ∀ j ∈ E, i ≠ j → (i,j) ∉ C → curve i ∩ curve j ⊆ Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q)) ∧
  (∀ ij ∈ C, (edge ij.1 ∪ edge ij.2).card = 4) ∧
  (k-1)*L.card ≤ E.card ∧ C.card ≤ L.card^2 := by
  intro Q L k hk hl
  let A (l : L) := (build Q l.val (hl l.val l.property).1 (hk.trans (hl l.val l.property).2)).val
  have hline (l : L) := (hl l.val l.property).1
  have count (l : L) : k-1 ≤ (A l).n := by
    have h := (build Q l.val (hl l.val l.property).1 (hk.trans (hl l.val l.property).2)).property
    change (A l).n + 1 = _ at h
    have := (hl l.val l.property).2
    omega
  let encode (e : Tag A) : ℕ := (Fintype.equivFin (Tag A) e).val
  have inj : Function.Injective encode := Fin.val_injective.comp (Fintype.equivFin _).injective
  let both := Prod.map encode encode
  let E := univ.image encode
  let C := (bad A).image both
  let edge := Function.extend encode (endpoints A) (fun _ => ∅)
  let curve := Function.extend encode (carrier A) (fun _ => ∅)
  have e_eq (x : Tag A) : edge (encode x) = endpoints A x := inj.extend_apply _ _ x
  have c_eq (x : Tag A) : curve (encode x) = carrier A x := inj.extend_apply _ _ x
  have hE : E.card = Fintype.card (Tag A) := (card_image_of_injective univ inj).trans card_univ
  refine ⟨E,edge,curve,C,?_,?_,?_,?_,?_,card_image_le.trans (bad_card A hline)⟩
  · intro i hi
    obtain ⟨⟨l,j⟩,_,rfl⟩ := mem_image.mp hi
    rw [e_eq,c_eq]
    exact ⟨_,_,(A l).ends_ne j,rfl,rfl,fun v => ((A l).mem_iff j v).mp⟩
  · intro i hi j hj he
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hj
    rw [e_eq,e_eq] at he
    exact congrArg encode (tagged_simple A hline he)
  · intro i hi j hj hne he z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    obtain ⟨ha,hb⟩ := hz
    rw [c_eq] at ha hb
    have hzQ : z ∈ Q := by
      by_contra h
      exact he (mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,fun eq => hne (congrArg encode eq),z,h,ha,hb⟩,rfl⟩)
    refine ⟨⟨z,hzQ⟩,?_,rfl⟩
    rw [e_eq,e_eq]
    exact mem_inter.mpr ⟨((A a.1).mem_iff _ _).mp ha,((A b.1).mem_iff _ _).mp hb⟩
  · intro ij hij
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hij
    change (edge (encode a) ∪ edge (encode b)).card = 4
    rw [e_eq,e_eq]
    exact four A hline hab
  · rw [hE,Fintype.card_sigma]
    calc (k-1)*L.card = ∑ _l : L, (k-1) := by simp [Nat.mul_comm]
         _ ≤ ∑ l : L, Fintype.card (Fin (A l).n) := sum_le_sum fun l _ => by simpa using count l

end OMA.Segments1069


namespace OMA.ST105
open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical

theorem straight : OMA.UnitAreaStraightDrawings.H1 := by
  intro Q S E edge curve drawn
  apply OMA.Grid652.plane_drawing_bound Q S E edge curve
  intro i hi
  obtain ⟨x,y,hne,he,hc,hv⟩ := drawn i hi
  refine ⟨x,y,hne,he,Path.segment x.val y.val,?_,hc.trans (Path.range_segment _ _).symm,hv⟩
  exact (AffineMap.lineMap_injective ℝ (fun h => hne (Subtype.ext h))).comp Subtype.val_injective

/-- Uniform rich-line estimate, including the sparse regime where k exceeds √n. -/
theorem rich (Q : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)) (k : ℕ) (hk : 2 ≤ k)
    (hl : ∀ l ∈ L, IsLine l ∧ k ≤ ((Q : Set ℝ²) ∩ (l : Set ℝ²)).ncard) :
    k^3 * L.card ≤ 2304 * (Q.card^2 + k^2 * Q.card) := by
  classical
  by_cases hm : L.card = 0
  · simp [hm]
  obtain ⟨l,hlL⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
  have kn : k ≤ Q.card := (hl l hlL).2.trans (by
    simpa only [Set.ncard_coe_finset] using
      (Set.ncard_le_ncard (Set.inter_subset_left : (Q : Set ℝ²) ∩ (l : Set ℝ²) ⊆ Q) Q.finite_toSet))
  by_cases hv : 4 ≤ Q.card
  · obtain ⟨E,edge,curve,C,drawn,inj,meet,four,he,hc⟩ := OMA.Segments1069.drawing Q L k hk hl
    have hkm : k * L.card ≤ 2 * E.card := by
      have h := Nat.mul_le_mul_right L.card (show k ≤ 2*(k-1) by omega)
      nlinarith only [he,h]
    by_cases dense : 12 * Q.card ≤ E.card
    · have two (i) (hi : i ∈ E) : (edge i).card = 2 := by
        obtain ⟨x,y,hne,hed,_⟩ := drawn i hi
        simp [hed,hne]
      have cross := OMA.Crossing.cubic_crossing_bound E C edge
        (fun ij => edge ij.1 ∪ edge ij.2) two four
        (by simpa only [Fintype.card_coe] using hv) (by simpa only [Fintype.card_coe] using dense)
        (OMA.UnitAreaStraightDrawings.induced_edges straight E edge curve C drawn inj meet)
      simp only [Fintype.card_coe] at cross
      have hbound := cross.trans (Nat.mul_le_mul_left _ hc)
      have hpow := Nat.pow_le_pow_left hkm 3
      have main : k^3 * L.card ≤ 2304 * Q.card^2 := by
        apply Nat.le_of_mul_le_mul_left (c := L.card^2) _ (by positivity)
        nlinarith only [hpow,hbound]
      omega
    · have hs : k * L.card ≤ 24 * Q.card := by omega
      calc k^3 * L.card = (k*L.card) * k^2 := by ring
           _ ≤ (24*Q.card) * k^2 := Nat.mul_le_mul_right _ hs
           _ ≤ _ := by nlinarith only [Nat.zero_le (k^2*Q.card), Nat.zero_le (Q.card^2)]
  · have ks : k^3 ≤ 3^3 := Nat.pow_le_pow_left (by omega) 3
    have hsub : L ⊆ Erdos211.determinedLines Q := fun l h =>
      Erdos211.determinedLines_eq.mpr ⟨(hl l h).1,hk.trans (hl l h).2⟩
    have hm' : L.card ≤ Q.card^2 := calc
      L.card ≤ (Erdos211.determinedLines Q).card := Finset.card_le_card hsub
      _ ≤ Q.offDiag.card := Finset.card_image_le
      _ ≤ Q.card^2 := by rw [Finset.offDiag_card, pow_two]; omega
    have small := Nat.mul_le_mul ks hm'
    nlinarith only [small, Nat.zero_le (Q.card^2), Nat.zero_le (k^2*Q.card)]
end OMA.ST105



namespace OMA.UnitArea1086

open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical

noncomputable def noncollinearEnergy (P : Finset ℝ²) (m : ℕ) : ℕ :=
  ∑ e ∈ bases P m, ((bases P m).filter fun f =>
    offset e = offset f ∧ f.1 ∉ affineSpan ℝ ({e.1, e.2} : Set ℝ²)).card

lemma sum_weight_squares (P : Finset ℝ²) (m : ℕ) :
    (∑ L ∈ offsets P m, weight P m L ^ 2) =
      ∑ e ∈ bases P m, weight P m (offset e) := by
  classical
  have hmap (e : ℝ² × ℝ²) (he : e ∈ bases P m) : offset e ∈ offsets P m :=
    mem_image_of_mem _ he
  rw [← sum_fiberwise_of_maps_to hmap (fun e => weight P m (offset e))]
  apply sum_congr rfl
  intro L _
  calc
    _ = ∑ _e ∈ (bases P m).filter (fun e => offset e = L), weight P m L := by
      simp [weight, sq]
    _ = _ := by
      apply sum_congr rfl
      intro e he
      rw [(mem_filter.mp he).2]

lemma energy_le (P : Finset ℝ²) (m : ℕ) :
    (∑ L ∈ offsets P m, weight P m L ^ 2) ≤ noncollinearEnergy P m + m * P.card ^ 2 := by
  classical
  rw [sum_weight_squares]
  unfold noncollinearEnergy
  have hsplit (e : ℝ² × ℝ²) :
      weight P m (offset e) =
        ((bases P m).filter (fun f => offset e = offset f ∧
          f.1 ∉ affineSpan ℝ ({e.1, e.2} : Set ℝ²))).card +
        ((bases P m).filter (fun f => offset e = offset f ∧
          f.1 ∈ affineSpan ℝ ({e.1, e.2} : Set ℝ²))).card := by
    unfold weight
    simp_rw [eq_comm (a := offset e), ← filter_filter]
    rw [add_comm, card_filter_add_card_filter_not]
  simp_rw [hsplit]
  rw [sum_add_distrib]
  exact Nat.add_le_add_left (collinear_coincidences P m) _

lemma weighted_count (P : Finset ℝ²) (m : ℕ) :
    (∑ L ∈ offsets P m, depth P L * weight P m L) =
      ∑ e ∈ bases P m, depth P (offset e) := by
  classical
  have hmap (e : ℝ² × ℝ²) (he : e ∈ bases P m) : offset e ∈ offsets P m :=
    mem_image_of_mem _ he
  rw [← sum_fiberwise_of_maps_to hmap (fun e => depth P (offset e))]
  apply sum_congr rfl
  intro L _
  calc
    _ = ∑ _e ∈ (bases P m).filter (fun e => offset e = L), depth P L := by
      simp [weight, mul_comm]
    _ = _ := by
      apply sum_congr rfl
      intro e he
      rw [(mem_filter.mp he).2]

noncomputable def unitTriangles (P : Finset ℝ²) : Finset (Finset ℝ²) :=
  (P.powersetCard 3).filter fun T =>
    ∃ p q r : ℝ², T = {p, q, r} ∧ |triangle_area p q r| = 1

def hasRichSide (P : Finset ℝ²) (m : ℕ) (T : Finset ℝ²) : Prop :=
  ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ m ≤ baseDepth P (u, v)

lemma count_with_small_bases (P : Finset ℝ²) (m : ℕ) :
    ((unitTriangles P).filter fun T => ¬ hasRichSide P m T).card ≤
      ∑ e ∈ bases P m, depth P (offset e) := by
  classical
  let family (e : ℝ² × ℝ²) := (P.filter fun r => r ∈ offset e).image
    (fun r => ({e.1, e.2, r} : Finset ℝ²))
  have orient (p q r : ℝ²) (hP : ({p,q,r} : Finset ℝ²) ⊆ P)
      (hpoor : ¬hasRichSide P m {p,q,r}) (ha : r ∈ apexLine p q) :
      ({p,q,r} : Finset ℝ²) ∈ (bases P m).biUnion family := by
    have hpq : p ≠ q := by
      intro he
      subst q
      norm_num [mem_apexLine_iff, bracket, PiLp.zero_apply] at ha
    apply mem_biUnion.mpr
    refine ⟨(p,q), mem_filter.mpr ⟨mem_offDiag.mpr ⟨hP (by simp), hP (by simp), hpq⟩, ?_, ?_⟩,
      mem_image.mpr ⟨r, mem_filter.mpr ⟨hP (by simp), ha⟩, rfl⟩⟩
    · exact Nat.lt_of_not_ge (fun h => hpoor ⟨p, by simp, q, by simp, hpq, h⟩)
    · exact card_pos.mpr ⟨r, mem_filter.mpr ⟨hP (by simp), ha⟩⟩
  calc
    _ ≤ ((bases P m).biUnion family).card := by
      apply card_le_card
      intro T hT
      obtain ⟨hT, hp⟩ := mem_filter.mp hT
      obtain ⟨hT, p, q, r, rfl, ha⟩ := mem_filter.mp hT
      have hP := (mem_powersetCard.mp hT).1
      rcases (abs_eq (show (0 : ℝ) ≤ 1 by norm_num)).mp ha with ha | ha
      · exact orient p q r hP hp ha
      · have he : ({q,p,r} : Finset ℝ²) = {p,q,r} := insert_comm _ _ _
        rw [← he] at hP hp ⊢
        apply orient q p r hP hp
        change triangle_area q p r = 1
        rw [area_swap, ha]
        norm_num
    _ ≤ ∑ e ∈ bases P m, (family e).card := card_biUnion_le
    _ ≤ _ := sum_le_sum fun _ _ => card_image_le

lemma count_split (P : Finset ℝ²) :
    Erdos1086.triangleAreaCount P 1 ≤
      4 * P.card ^ 2 +
        ∑ L ∈ offsets P (2 * (P.card.sqrt + 1)), depth P L * weight P (2 * (P.card.sqrt + 1)) L := by
  classical
  let t := P.card.sqrt + 1
  let m := 2 * t
  let S := unitTriangles P
  have hr : (S.filter (hasRichSide P m)).card ≤ 4 * P.card ^ 2 := by
    have heq : S.filter (hasRichSide P m) =
        (P.powersetCard 3).filter fun T =>
          (∃ p q r : ℝ², T = {p, q, r} ∧ |triangle_area p q r| = 1) ∧
          (∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧
            2 * t ≤ (P.filter fun w => w ∈ affineSpan ℝ ({u, v} : Set ℝ²)).card) := by
      ext T
      simp [S, m, unitTriangles, hasRichSide, baseDepth, depth, and_assoc]
    rw [heq]
    exact rich_triangles_le t (Nat.lt_succ_sqrt' _)
  change S.card ≤ _
  rw [← card_filter_add_card_filter_not (hasRichSide P m), weighted_count]
  exact Nat.add_le_add hr (count_with_small_bases P m)

lemma offsets_tail (P : Finset ℝ²) (m j : ℕ) (hj : 2 ≤ j) :
    (((offsets P m).filter fun L => j ≤ depth P L).card : ℝ) ≤
      2304 * ((P.card : ℝ)^2 / (j : ℝ)^3 + (P.card : ℝ) / (j : ℝ)) := by
  classical
  let F := (offsets P m).filter fun L => j ≤ depth P L
  have ha (a : F) : ∃ l : AffineSubspace ℝ ℝ², IsLine l ∧ (l : Set ℝ²) = a.val := by
    obtain ⟨e, he, heq⟩ := mem_image.mp (mem_filter.mp a.property).1
    obtain ⟨r, _, hr⟩ := offset_nonempty_on_bases he
    have hne : r ≠ r + (e.2 - e.1) := by
      intro h
      have heq : e.2 - e.1 = 0 :=
        add_left_cancel (show r + (e.2 - e.1) = r + 0 by simpa using h.symm)
      exact (mem_offDiag.mp (mem_filter.mp he).1).2.2 (sub_eq_zero.mp heq).symm
    refine ⟨affineSpan ℝ ({r, r + (e.2 - e.1)} : Set ℝ²),
      Erdos211.isLine_pair hne, ?_⟩
    exact (apexLine_eq_span hr).symm.trans heq
  let f (a : F) := (ha a).choose
  let G := F.attach.image f
  have hf (a : F) : (f a : Set ℝ²) = a.val := (ha a).choose_spec.2
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact (hf a).symm.trans ((congrArg (fun l : AffineSubspace ℝ ℝ² => (l : Set ℝ²)) h).trans (hf b))
  have hcard : G.card = F.card := by
    rw [card_image_of_injective _ hi, card_attach]
  have hgeom (l : AffineSubspace ℝ ℝ²) (hl : l ∈ G) :
      IsLine l ∧ j ≤ ((P : Set ℝ²) ∩ (l : Set ℝ²)).ncard := by
    obtain ⟨a, _, rfl⟩ := mem_image.mp hl
    refine ⟨(ha a).choose_spec.1, ?_⟩
    rw [hf a]
    have hset : (P : Set ℝ²) ∩ a.val = ↑(P.filter fun r => r ∈ a.val) := by ext r; simp
    rw [hset, Set.ncard_coe_finset]
    exact (mem_filter.mp a.property).2
  have h := OMA.ST105.rich P G j hj hgeom
  rw [hcard] at h
  have hcast : (j : ℝ)^3 * (F.card : ℝ) ≤
      2304 * ((P.card : ℝ)^2 + (j : ℝ)^2 * (P.card : ℝ)) := by exact_mod_cast h
  have jp : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  calc
    (F.card : ℝ) ≤ 2304 * ((P.card : ℝ)^2 + (j : ℝ)^2 * (P.card : ℝ)) / (j : ℝ)^3 := by
      rw [le_div_iff₀ (by positivity)]
      simpa [mul_comm] using hcast
    _ = _ := by field_simp

lemma target_count_le (P : Finset ℝ²) :
    ((P.powersetCard 3).filter fun T =>
      (∃ p q r : ℝ², T = {p,q,r} ∧ |triangle_area p q r| = 1) ∧
      ¬ (∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧
        (P.card : ℝ) ^ (5 / 9 : ℝ) ≤
          ((P.filter fun w => w ∈ affineSpan ℝ ({u,v} : Set ℝ²)).card : ℝ))).card ≤
        Erdos1086.triangleAreaCount P 1 := by
  classical
  apply card_le_card
  intro _ h
  exact mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩

end OMA.UnitArea1086
namespace OMA.UnitArea1086

open Finset

private lemma sum_recip_sq_le (k t : ℕ) (hk : 0 < k) :
    (∑ i ∈ range t, 1 / ((k + i + 1 : ℕ) : ℝ) ^ 2) ≤
      1 / (k : ℝ) - 1 / ((k + t : ℕ) : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ]
    have hs : (0 : ℝ) < ((k + t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + t)
    have hp : (0 : ℝ) < ((k + t : ℕ) : ℝ) + 1 := by positivity
    have hstep : 1 / (((k + t : ℕ) : ℝ) + 1) ^ 2 ≤
        1 / ((k + t : ℕ) : ℝ) - 1 / (((k + t : ℕ) : ℝ) + 1) := by
      field_simp
      nlinarith only [hs]
    push_cast at ih ⊢
    push_cast at hstep
    simp only [← add_assoc]
    linarith only [ih, hstep]

private lemma sum_odd_layer (k t d : ℕ) (hk : k ≤ d) (hd : d ≤ k + t) :
    (∑ i ∈ range t, if k + i + 1 ≤ d then (2 * ((k + i + 1 : ℕ) : ℝ) - 1) else 0)
      = (d : ℝ) ^ 2 - (k : ℝ) ^ 2 := by
  induction t generalizing d with
  | zero =>
    have he : d = k := by omega
    simp [he]
  | succ t ih =>
    rw [sum_range_succ]
    by_cases h : k + t + 1 ≤ d
    · have he : d = k + t + 1 := by omega
      have hinner :
          (∑ i ∈ range t, if k + i + 1 ≤ d then (2 * ((k + i + 1 : ℕ) : ℝ) - 1) else 0) =
            (∑ i ∈ range t, if k + i + 1 ≤ k + t then (2 * ((k + i + 1 : ℕ) : ℝ) - 1) else 0) := by
        apply sum_congr rfl
        intro i hi
        have hit := mem_range.mp hi
        rw [if_pos (by omega), if_pos (by omega)]
      rw [hinner, ih (k + t) (by omega) le_rfl, if_pos h, he]
      push_cast
      ring
    · rw [if_neg h, add_zero, ih d hk (by omega)]

theorem middle_moment {ι : Type*} (s : Finset ι) (d : ι → ℕ) (k t : ℕ)
    (n A : ℝ) (hn : 0 ≤ n) (hA : 0 ≤ A) (hk : 0 < k)
    (hsmall : (k : ℝ) ^ 2 ≤ n) (hcut : ((k + t : ℕ) : ℝ) ≤ n / k)
    (hM : ∀ i ∈ s, k ≤ d i ∧ d i ≤ k + t)
    (htail : ∀ j : ℕ, k ≤ j →
      ((s.filter fun i => j ≤ d i).card : ℝ) ≤ A * (n ^ 2 / (j : ℝ) ^ 3 + n / j)) :
    ∑ i ∈ s, (d i : ℝ) ^ 2 ≤ 6 * A * (n ^ 2 / k) := by
  classical
  have kpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : (s.filter fun i => k ≤ d i) = s := filter_eq_self.mpr fun i hi => (hM i hi).1
  have hbase := htail k le_rfl
  rw [hs] at hbase
  have hbase' : (s.card : ℝ) * (k : ℝ) ^ 2 ≤ 2 * A * (n ^ 2 / k) := by
    calc
      _ ≤ (A * (n ^ 2 / (k : ℝ) ^ 3 + n / k)) * (k : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hbase (sq_nonneg _)
      _ = A * (n ^ 2 / k + n * k) := by field_simp
      _ ≤ _ := by
        have hh : n * (k : ℝ) ≤ n ^ 2 / k := by
          rw [le_div_iff₀ kpos]
          have := mul_le_mul_of_nonneg_left hsmall hn
          nlinarith only [this]
        have h := mul_le_mul_of_nonneg_left hh hA
        linarith only [h]
  let F (i : ℕ) : ℝ := ((s.filter fun p => k + i + 1 ≤ d p).card : ℝ)
  have hsum :
      (∑ p ∈ s, (d p : ℝ)^2) =
        (s.card : ℝ) * (k : ℝ)^2 +
          ∑ i ∈ range t, (2 * ((k + i + 1 : ℕ) : ℝ) - 1) * F i := by
    calc
      _ = ∑ p ∈ s, ((k : ℝ)^2 + ∑ i ∈ range t,
          if k + i + 1 ≤ d p then (2 * ((k + i + 1 : ℕ) : ℝ) - 1) else 0) := by
        apply sum_congr rfl
        intro p hp
        rw [sum_odd_layer k t (d p) (hM p hp).1 (hM p hp).2]
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_comm]
        congr 1
        · simp [nsmul_eq_mul]
        · apply sum_congr rfl
          intro i _
          rw [← sum_filter]
          simp [F, nsmul_eq_mul, mul_comm]
          ring
  have hinc :
      (∑ i ∈ range t, (2 * ((k + i + 1 : ℕ) : ℝ) - 1) * F i) ≤
        4 * A * (n ^ 2 / k) := by
    calc
      _ ≤ ∑ i ∈ range t, (2 * A) * (n ^ 2 * (1 / ((k + i + 1 : ℕ) : ℝ)^2) + n) := by
        apply sum_le_sum
        intro i _
        let j := k + i + 1
        have hj : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < k + i + 1)
        calc
          _ ≤ (2 * (j : ℝ)) * (A * (n ^ 2 / (j : ℝ) ^ 3 + n / j)) := by
            apply mul_le_mul _ (htail j (by dsimp [j]; omega)) (by positivity) (by positivity)
            linarith
          _ = _ := by change _ = (2 * A) * (n ^ 2 * (1 / (j : ℝ)^2) + n); field_simp
      _ = (2 * A) * (n ^ 2 * (∑ i ∈ range t, 1 / ((k + i + 1 : ℕ) : ℝ)^2) + (t : ℝ) * n) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum]
        simp [nsmul_eq_mul]
      _ ≤ _ := by
        have hrec := sum_recip_sq_le k t hk
        have hrec' : (∑ i ∈ range t, 1 / ((k + i + 1 : ℕ) : ℝ)^2) ≤ 1 / (k : ℝ) :=
          hrec.trans (sub_le_self _ (by positivity))
        have hlen : (t : ℝ) ≤ n / k := by
          exact (Nat.cast_le.mpr (by omega : t ≤ k + t)).trans hcut
        apply (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 2 * A)).trans_eq
          (show 2 * A * (2 * (n ^ 2 / k)) = _ by ring)
        have h1 := mul_le_mul_of_nonneg_left hrec' (sq_nonneg n)
        have h2 := mul_le_mul_of_nonneg_right hlen hn
        exact (add_le_add h1 h2).trans_eq (by ring)
  rw [hsum]
  linarith only [hbase', hinc]

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Finset

theorem weighted_incidence_large {ι : Type*} (s : Finset ι)
    (d w : ι → ℕ) (n A B : ℝ) (hn : 16 ≤ n) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd : ∀ i ∈ s, (d i : ℝ) ≤ n) (hw : ∀ i ∈ s, (w i : ℝ) ≤ n)
    (hw₁ : (∑ i ∈ s, (w i : ℝ)) ≤ n ^ 2)
    (hw₂ : (∑ i ∈ s, (w i : ℝ) ^ 2) ≤ B * n ^ (8 / 3 : ℝ))
    (htail : ∀ j : ℕ, 2 ≤ j →
      ((s.filter fun i => j ≤ d i).card : ℝ) ≤ A * (n ^ 2 / (j : ℝ) ^ 3 + n / j)) :
    (∑ i ∈ s, (d i : ℝ) * (w i : ℝ)) ≤ (3 + 10 * A + B) * n ^ (20 / 9 : ℝ) := by
  classical
  have npos : 0 < n := by linarith
  let r := n ^ (2 / 9 : ℝ)
  have hr : 1 ≤ r := Real.one_le_rpow (by linarith) (by norm_num)
  let k := max 2 ⌈r⌉₊
  have hk : 2 ≤ k := le_max_left _ _
  have kp : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkr : r ≤ (k : ℝ) := (Nat.le_ceil r).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hk₂ : (k : ℝ) ≤ 2 * r := by
    dsimp [k]
    push_cast
    refine max_le ?_ ?_
    · linarith
    · have he := Nat.ceil_lt_add_one (show 0 ≤ r by linarith)
      linarith
  have hsmall : (k : ℝ) ^ 2 ≤ n := by
    have hpow : 4 ≤ n ^ (5 / 9 : ℝ) := by
      calc
        _ = Real.sqrt 16 := by norm_num
        _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hn
        _ ≤ _ := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc
      (k : ℝ) ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ kp.le hk₂ _
      _ = 4 * n ^ (4 / 9 : ℝ) := by
        dsimp [r]
        rw [mul_pow, ← Real.rpow_natCast (n ^ (2 / 9 : ℝ)), ← Real.rpow_mul npos.le]
        norm_num
      _ ≤ n ^ (5 / 9 : ℝ) * n ^ (4 / 9 : ℝ) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = n := by rw [← Real.rpow_add npos]; norm_num
  have hpower : n ^ 2 * r = n ^ (20 / 9 : ℝ) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_add npos]
    norm_num
  let N := ⌊n / (k : ℝ)⌋₊
  have hN : (N : ℝ) ≤ n / k := Nat.floor_le (by positivity)
  have hNk : k ≤ N := Nat.le_floor (by
    rw [le_div_iff₀ kp]
    simpa [sq] using hsmall)
  let lo := s.filter fun i => d i < k
  let mid := (s.filter fun i => k ≤ d i).filter fun i => d i ≤ N
  let hi := (s.filter fun i => k ≤ d i).filter fun i => N < d i
  let f (i : ι) := (d i : ℝ) * (w i : ℝ)
  have hsplit : (∑ i ∈ lo, f i) + (∑ i ∈ mid, f i) + (∑ i ∈ hi, f i) = ∑ i ∈ s, f i := by
    have h₁ := sum_filter_add_sum_filter_not s (fun i => d i < k) f
    have h₂ := sum_filter_add_sum_filter_not (s.filter fun i => k ≤ d i) (fun i => d i ≤ N) f
    rw [add_assoc]
    simp only [not_le] at h₂
    rw [show (∑ i ∈ mid, f i) + (∑ i ∈ hi, f i) =
      ∑ i ∈ s.filter (fun i => k ≤ d i), f i from h₂]
    simpa only [not_lt] using h₁
  have hlo : (∑ i ∈ lo, f i) ≤ 2 * n ^ (20 / 9 : ℝ) := by
    calc
      _ ≤ ∑ i ∈ lo, (k : ℝ) * (w i : ℝ) := by
        apply sum_le_sum
        intro i h
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_filter.mp h).2.le) (by positivity)
      _ = (k : ℝ) * (∑ i ∈ lo, (w i : ℝ)) := by rw [mul_sum]
      _ ≤ (2 * r) * n ^ 2 := mul_le_mul hk₂
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans hw₁)
        (sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 2 * n ^ (20 / 9 : ℝ) := by rw [← hpower]; ring
  have hhi : (∑ i ∈ hi, f i) ≤ (4 * A) * n ^ (20 / 9 : ℝ) := by
    let j := N + 1
    have hj : 2 ≤ j := by dsimp [j]; omega
    have hjp : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hjbig : n / (k : ℝ) ≤ (j : ℝ) := by
      exact (Nat.lt_floor_add_one _).le.trans_eq (by simp [j, N])
    have hjratio : n / (j : ℝ) ≤ k := by
      rw [div_le_iff₀ hjp]
      have hh := (div_le_iff₀ kp).mp hjbig
      nlinarith only [hh]
    have hjcube : n ^ 2 / (j : ℝ)^3 ≤ k := by
      calc
        _ = (n / (j : ℝ)) ^ 3 / n := by field_simp
        _ ≤ (k : ℝ)^3 / n := div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hjratio _) npos.le
        _ ≤ (k : ℝ) := by
          rw [div_le_iff₀ npos]
          have hh := mul_le_mul_of_nonneg_left hsmall kp.le
          nlinarith only [hh]
    have hjtail : (hi.card : ℝ) ≤ A * (2 * k) := by
      apply (Nat.cast_le.mpr (card_le_card (t := s.filter fun i => j ≤ d i) ?_)).trans
        ((htail j hj).trans (mul_le_mul_of_nonneg_left ?_ hA))
      · intro i hi'
        have h := mem_filter.mp hi'
        exact mem_filter.mpr ⟨(mem_filter.mp h.1).1, by dsimp [j]; omega⟩
      · linarith only [hjratio, hjcube]
    calc
      _ ≤ ∑ _ ∈ hi, n ^ 2 := by
        apply sum_le_sum
        intro i hi'
        have hs := (mem_filter.mp (mem_filter.mp hi').1).1
        simpa [sq] using mul_le_mul (hd i hs) (hw i hs) (by positivity) npos.le
      _ = (hi.card : ℝ) * n ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ (A * (2 * k)) * n ^ 2 := mul_le_mul_of_nonneg_right hjtail (sq_nonneg _)
      _ ≤ (A * (2 * (2 * r))) * n ^ 2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hk₂]) hA) (sq_nonneg _)
      _ = _ := by rw [← hpower]; ring
  have hmid : (∑ i ∈ mid, f i) ≤ (6 * A + B) * n ^ (20 / 9 : ℝ) := by
    have hmoment : (∑ i ∈ mid, (d i : ℝ)^2) ≤ 6 * A * (n^2 / (k : ℝ)) := by
      apply middle_moment mid d k (N - k) n A npos.le hA (by omega) hsmall
      · rw [Nat.add_sub_of_le hNk]
        exact hN
      · intro i hi'
        obtain ⟨hi', hN'⟩ := mem_filter.mp hi'
        exact ⟨(mem_filter.mp hi').2, by rwa [Nat.add_sub_of_le hNk]⟩
      · intro j hj
        apply (Nat.cast_le.mpr (card_le_card (t := s.filter fun i => j ≤ d i) ?_)).trans
          (htail j (hk.trans hj))
        intro i hi'
        obtain ⟨hi', hj'⟩ := mem_filter.mp hi'
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi').1).1, hj'⟩
    have hdiv : n^2 / (k : ℝ) ≤ n ^ (16 / 9 : ℝ) := by
      calc
        _ ≤ n^2 / r := div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) hkr
        _ = _ := by dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_sub npos]; norm_num
    have hmomentW : (∑ i ∈ mid, (w i : ℝ)^2) ≤ B * n ^ (8 / 3 : ℝ) :=
      (sum_le_sum_of_subset_of_nonneg (fun _ hi' => (mem_filter.mp (mem_filter.mp hi').1).1)
        (fun _ _ _ => by positivity)).trans hw₂
    have hsq : (∑ i ∈ mid, f i)^2 ≤ ((6 * A + B) * n ^ (20 / 9 : ℝ))^2 := by
      calc
        _ ≤ (∑ i ∈ mid, (d i : ℝ)^2) * ∑ i ∈ mid, (w i : ℝ)^2 :=
          sum_mul_sq_le_sq_mul_sq mid _ _
        _ ≤ (6 * A * n ^ (16 / 9 : ℝ)) * (B * n ^ (8 / 3 : ℝ)) :=
          mul_le_mul (hmoment.trans (mul_le_mul_of_nonneg_left hdiv (by positivity)))
            hmomentW (sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = (6 * A * B) * (n ^ (20 / 9 : ℝ))^2 := by
          have he : (n ^ (20 / 9 : ℝ)) ^ (2 : ℕ) = n ^ (16 / 9 : ℝ) * n ^ (8 / 3 : ℝ) := by
            rw [← Real.rpow_natCast (n ^ (20 / 9 : ℝ)), ← Real.rpow_mul npos.le, ← Real.rpow_add npos]
            norm_num
          rw [he]
          ring
        _ ≤ _ := by
          rw [mul_pow]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          nlinarith only [sq_nonneg (6 * A), sq_nonneg B, mul_nonneg hA hB]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  rw [← hsplit]
  linarith only [hlo, hhi, hmid, show 0 ≤ n ^ (20 / 9 : ℝ) by positivity]

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical

def NoncollinearApexEnergy : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ P : Finset ℝ²,
    (noncollinearEnergy P (2 * (P.card.sqrt + 1)) : ℝ) ≤
      B * (P.card : ℝ) ^ (8 / 3 : ℝ)

theorem h2_of_noncollinear_apex_energy (h : NoncollinearApexEnergy) :
    OMA.UnitArea1086Bounds.H2 := by
  classical
  obtain ⟨B, hB, hE⟩ := h
  let A : ℝ := 2304
  let D : ℝ := B + 4
  let C : ℝ := 16 + 4 + (3 + 10 * A + D)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : (16 : ℝ) ≤ C := by dsimp [C, A, D]; linarith only [hB]
  refine ⟨C, by linarith only [hC], fun P => ?_⟩
  apply (Nat.cast_le.mpr (target_count_le P)).trans
  let n : ℝ := P.card
  let m : ℕ := 2 * (P.card.sqrt + 1)
  have hn0 : 0 ≤ n := by positivity
  change (Erdos1086.triangleAreaCount P 1 : ℝ) ≤ C * n ^ (20 / 9 : ℝ)
  have hpowNat (hn : 1 ≤ n) : n ^ (2 : ℕ) ≤ n ^ (20 / 9 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  by_cases hn : 16 ≤ n
  · have hn1 : 1 ≤ n := by linarith
    have hnpos : 0 < n := by linarith
    have hsqrt : (P.card.sqrt : ℝ) ≤ Real.sqrt n := by
      apply Real.le_sqrt_of_sq_le
      dsimp [n]
      exact_mod_cast Nat.sqrt_le' P.card
    have h1 : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn1
    have hm : (m : ℝ) ≤ 4 * Real.sqrt n := by
      dsimp [m]
      push_cast
      linarith only [hsqrt, h1]
    have hm' : (m : ℝ) * n^2 ≤ 4 * n ^ (8 / 3 : ℝ) := by
      calc
        _ ≤ (4 * Real.sqrt n) * n^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
        _ = 4 * (n ^ (1 / 2 : ℝ) * n ^ (2 : ℕ)) := by rw [Real.sqrt_eq_rpow]; ring
        _ = 4 * n ^ (5 / 2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_add hnpos]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num)
    have hw : ∑ L ∈ offsets P m, (weight P m L : ℝ)^2 ≤ D * n ^ (8 / 3 : ℝ) := by
      calc
        _ ≤ (noncollinearEnergy P m : ℝ) + (m : ℝ) * n ^ 2 := by
          dsimp [n]
          exact_mod_cast energy_le P m
        _ ≤ B * n ^ (8 / 3 : ℝ) + 4 * n ^ (8 / 3 : ℝ) := add_le_add (hE P) hm'
        _ = _ := by dsimp [D]; ring
    have hw₁ : ∑ L ∈ offsets P m, (weight P m L : ℝ) ≤ n ^ 2 := by
      dsimp [n]
      exact_mod_cast (sum_weights P m).trans_le
        ((card_filter_le _ _).trans (show P.offDiag.card ≤ P.card ^ 2 by rw [offDiag_card, sq]; omega))
    have hh := weighted_incidence_large (offsets P m) (depth P) (weight P m) n A D hn
      (by dsimp [A]; positivity) hD
      (fun L _ => Nat.cast_le.mpr (card_filter_le _ _))
      (fun L _ => Nat.cast_le.mpr (weight_le_card P m L))
      hw₁ hw (offsets_tail P m)
    calc
      _ ≤ 4 * n ^ 2 + ∑ L ∈ offsets P m, (depth P L : ℝ) * (weight P m L : ℝ) := by
        dsimp [n, m]
        exact_mod_cast count_split P
      _ ≤ 4 * n ^ (20 / 9 : ℝ) + (3 + 10 * A + D) * n ^ (20 / 9 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (hpowNat hn1) (by norm_num)) hh
      _ ≤ C * n ^ (20 / 9 : ℝ) := by
        dsimp [C]
        rw [add_mul, add_mul]
        linarith only [show 0 ≤ 16 * n ^ (20 / 9 : ℝ) by positivity]
  · by_cases hz : P.card = 0
    · have he := Finset.card_eq_zero.mp hz
      simp [Erdos1086.triangleAreaCount, n, he]
    · have h1 : 1 ≤ n := by
        dsimp [n]
        exact_mod_cast (show 1 ≤ P.card by omega)
      calc
        _ ≤ n ^ (3 : ℕ) := by
          dsimp [n]
          exact_mod_cast (Erdos1086.triangleAreaCount_le P 1).trans (Nat.choose_le_pow _ _)
        _ ≤ 16 * n ^ 2 := by
          rw [pow_succ, mul_comm (n ^ 2)]
          exact mul_le_mul_of_nonneg_right (le_of_not_ge hn) (sq_nonneg _)
        _ ≤ C * n ^ (20 / 9 : ℝ) :=
          mul_le_mul hC (hpowNat h1) (sq_nonneg _) (by linarith only [hC])

end OMA.UnitArea1086


namespace OMA.UnitArea1086

open scoped EuclideanGeometry

noncomputable def areaLinear (scale : ℝ) (D : ℝ²) : ℝ² →ₗ[ℝ] ℝ where
  toFun x := bracket D x / scale
  map_add' x y := by simp [bracket, PiLp.add_apply]; ring
  map_smul' c x := by simp [bracket_smul_right, smul_eq_mul]; ring

@[simp] lemma areaLinear_apply (scale : ℝ) (D x : ℝ²) : areaLinear scale D x = bracket D x / scale := rfl

lemma areaLinear_add_left (scale : ℝ) (D E x : ℝ²) : areaLinear scale (D + E) x = areaLinear scale D x + areaLinear scale E x := by
  simp [bracket, PiLp.add_apply]
  ring

lemma areaLinear_sub_left (scale : ℝ) (D E x : ℝ²) : areaLinear scale (D - E) x = areaLinear scale D x - areaLinear scale E x := by
  simp [bracket, PiLp.sub_apply]
  ring

lemma areaLinear_smul_left (scale : ℝ) (c : ℝ) (D x : ℝ²) : areaLinear scale (c • D) x = c * areaLinear scale D x := by
  simp [bracket_smul_left]
  ring

lemma areaLinear_self (scale : ℝ) (D : ℝ²) : areaLinear scale D D = 0 := by simp [bracket_self]

lemma areaLinear_swap (scale : ℝ) (D x : ℝ²) : areaLinear scale D x = -areaLinear scale x D := by
  rw [areaLinear_apply, areaLinear_apply, bracket_antisymm D x, neg_div]

lemma areaLinear_zero_iff {scale : ℝ} (hs : scale ≠ 0) {D x : ℝ²} (hD : D ≠ 0) :
    areaLinear scale D x = 0 ↔ ∃ t : ℝ, x = t • D := by
  rw [areaLinear_apply, div_eq_zero_iff]
  simpa only [hs, or_false] using bracket_eq_zero_iff (w := x) hD

/-- At most one noncollinear match can have a given projective scale. -/
theorem same_scale_forces_collinear {scale : ℝ} (hs : scale ≠ 0) {a b D x y : ℝ²} {c : ℝ}
    (hD : D ≠ 0) (hab : a ≠ 0 ∨ b ≠ 0) (hxy : x ≠ y)
    (hx : (1 - c) • x + (c * (1 + areaLinear scale D x)) • b = a)
    (hy : (1 - c) • y + (c * (1 + areaLinear scale D y)) • b = a)
    (hcx : 1 + areaLinear scale (D + b - a) (x - a) = c * (1 + areaLinear scale D x))
    (hcy : 1 + areaLinear scale (D + b - a) (y - a) = c * (1 + areaLinear scale D y)) :
    areaLinear scale D x = 0 := by
  let L := areaLinear scale D
  let M := areaLinear scale (D + b - a)
  let d := y - x
  have hd : d ≠ 0 := sub_ne_zero.mpr hxy.symm
  change (1 - c) • x + (c * (1 + L x)) • b = a at hx
  change (1 - c) • y + (c * (1 + L y)) • b = a at hy
  change 1 + M (x - a) = c * (1 + L x) at hcx
  change 1 + M (y - a) = c * (1 + L y) at hcy
  have hvd : (1 - c) • d + (c * L d) • b = 0 := by
    dsimp only [d]
    rw [map_sub]
    calc
      _ = ((1 - c) • y + (c * (1 + L y)) • b) -
          ((1 - c) • x + (c * (1 + L x)) • b) := by module
      _ = _ := by rw [hy, hx, sub_self]
  have hcd : M d = c * L d := by
    dsimp only [d]
    simp only [map_sub] at hcx hcy ⊢
    linarith only [hcx, hcy]
  by_cases hc : c = 1
  · subst c
    change L x = 0
    have ha : a = (1 + L x) • b := by simpa using hx.symm
    have hb : b ≠ 0 := by
      intro hz
      have hz' : a = 0 := by simp [ha, hz]
      exact hab.elim (fun h => h hz') (fun h => h hz)
    have hld : L d = 0 := by
      have h : L d • b = 0 := by simpa using hvd
      exact (smul_eq_zero.mp h).resolve_right hb
    by_contra hLx
    have hbd : areaLinear scale b d = 0 := by
      have h := hcd
      change areaLinear scale (D + b - a) d = 1 * L d at h
      rw [areaLinear_sub_left, areaLinear_add_left, ha, areaLinear_smul_left] at h
      change L d + areaLinear scale b d - (1 + L x) * areaLinear scale b d = 1 * L d at h
      have hp : L x * areaLinear scale b d = 0 := by linarith only [h]
      exact (mul_eq_zero.mp hp).resolve_left hLx
    obtain ⟨t, ht⟩ := (areaLinear_zero_iff hs hD).mp hld
    have htn : t ≠ 0 := by intro h; exact hd (by simp [ht, h])
    have hLb : L b = 0 := by
      rw [ht, map_smul, smul_eq_mul, areaLinear_swap scale b D] at hbd
      exact neg_eq_zero.mp ((mul_eq_zero.mp hbd).resolve_left htn)
    have hMa : M a = 0 := by
      change areaLinear scale (D + b - a) a = 0
      rw [areaLinear_sub_left, areaLinear_add_left, areaLinear_self, ha, map_smul, map_smul,
        areaLinear_self]
      change (1 + L x) • L b + (1 + L x) • (0 : ℝ) - 0 = 0
      simp [hLb]
    have hbx : areaLinear scale b x = 0 := by
      rw [map_sub, hMa, sub_zero] at hcx
      change 1 + areaLinear scale (D + b - a) x = 1 * (1 + L x) at hcx
      rw [areaLinear_sub_left, areaLinear_add_left, ha, areaLinear_smul_left] at hcx
      change 1 + (L x + areaLinear scale b x - (1 + L x) * areaLinear scale b x) = 1 * (1 + L x) at hcx
      have hp : L x * areaLinear scale b x = 0 := by linarith only [hcx]
      exact (mul_eq_zero.mp hp).resolve_left hLx
    obtain ⟨k, hk⟩ := (areaLinear_zero_iff hs hD).mp hLb
    have hkn : k ≠ 0 := by intro h; exact hb (by simp [hk, h])
    rw [hk, areaLinear_smul_left] at hbx
    exact hLx ((mul_eq_zero.mp hbx).resolve_left hkn)
  · have hc1 : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
    have hld : L d ≠ 0 := by
      intro h
      rw [h, mul_zero, zero_smul, add_zero] at hvd
      exact hd ((smul_eq_zero.mp hvd).resolve_left hc1)
    have hscalar : 1 - c + c * L b = 0 := by
      have h := congrArg L hvd
      simp only [map_add, map_smul, smul_eq_mul, map_zero] at h
      have hmul : L d * (1 - c + c * L b) = 0 := by linarith only [h]
      exact (mul_eq_zero.mp hmul).resolve_left hld
    have hclb : c * L b ≠ 0 := by intro h; exact hc1 (by simpa [h] using hscalar)
    have hlb : L b ≠ 0 := (mul_ne_zero_iff.mp hclb).2
    have hb : b ≠ 0 := fun h => hlb (by simp [h])
    have hcoef : c * L d ≠ 0 := mul_ne_zero (mul_ne_zero_iff.mp hclb).1 hld
    have hbexpr : b = ((c - 1) / (c * L d)) • d := by
      apply smul_right_injective ℝ² hcoef
      change (c * L d) • b = (c * L d) • (((c - 1) / (c * L d)) • d)
      rw [smul_smul, mul_div_cancel₀ _ hcoef]
      have hh := eq_neg_of_add_eq_zero_right hvd
      calc
        _ = -((1 - c) • d) := hh
        _ = _ := by module
    have hMb : M b = c * L b := by
      rw [hbexpr, map_smul, map_smul, hcd]
      simp only [smul_eq_mul]
      ring
    have hLa : L a = c * L b := by
      have hh := congrArg L hx
      simp only [map_add, map_smul, smul_eq_mul] at hh
      calc
        L a = L x * (1 - c + c * L b) + c * L b := by linarith only [hh]
        _ = _ := by simp [hscalar]
    have ha : a = c • b + (1 - c) • D := by
      have hzero : L (a - c • b) = 0 := by simp [hLa, smul_eq_mul]
      obtain ⟨t, ht⟩ := (areaLinear_zero_iff hs hD).mp hzero
      have h := congrArg (fun q => areaLinear scale q b) ht
      simp only [areaLinear_sub_left, areaLinear_smul_left, areaLinear_self, mul_zero, sub_zero] at h
      change areaLinear scale a b = t * L b at h
      have hh : L b - areaLinear scale a b = c * L b := by
        simpa only [M, areaLinear_sub_left, areaLinear_add_left, areaLinear_self, add_zero] using hMb
      have ht' : t = 1 - c := mul_right_cancel₀ hlb (by linarith only [h, hh])
      rw [ht'] at ht
      exact (sub_eq_iff_eq_add.mp ht).trans (add_comm _ _)
    have hx' : (1 - c) • (x - D) + (c * L x) • b = 0 := by
      calc
        _ = ((1 - c) • x + (c * (1 + L x)) • b) - (c • b + (1 - c) • D) := by module
        _ = _ := by rw [hx, ← ha, sub_self]
    have hbx : areaLinear scale b (x - D) = 0 := by
      have hh := congrArg (areaLinear scale b) hx'
      simp only [map_add, map_smul, smul_eq_mul, areaLinear_self, mul_zero, add_zero, map_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left hc1
    obtain ⟨s, hsx⟩ := (areaLinear_zero_iff hs hb).mp hbx
    have hxcoord : x = D + s • b := (sub_eq_iff_eq_add.mp hsx).trans (add_comm _ _)
    have hM : D + b - a = c • D + (1 - c) • b := by rw [ha]; module
    have hMd : M (D - a) = -(c * L b) := by
      change areaLinear scale (D + b - a) (D - a) = _
      rw [hM, show D - a = c • D - c • b by rw [ha]; module]
      simp only [areaLinear_add_left, areaLinear_smul_left, map_sub, map_smul, smul_eq_mul,
        areaLinear_self, areaLinear_swap scale b D, mul_zero, zero_add, add_zero]
      change c * ((1 - c) * -L b) - c * (c * L b) = -(c * L b)
      ring
    have hLxz : L x = s * L b := by
      rw [hxcoord, map_add, map_smul]
      change areaLinear scale D D + s * L b = _
      rw [areaLinear_self, zero_add]
    have hMx : M (x - a) = -(c * L b) + s * (c * L b) := by
      rw [hxcoord, show D + s • b - a = (D - a) + s • b by abel, map_add, map_smul, hMd, hMb]
      rfl
    rw [hLxz, hMx] at hcx
    have hzero : c * L b = 0 := by linarith only [hscalar, hcx]
    exact (hclb hzero).elim

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Finset
open scoped EuclideanGeometry Classical

noncomputable def translateH (p : ℝ²) : (ℝ² × ℝ) →ₗ[ℝ] (ℝ² × ℝ) where
  toFun X := (X.1 + X.2 • p, X.2)
  map_add' X Y := by
    apply Prod.ext
    · change X.1 + Y.1 + (X.2 + Y.2) • p = X.1 + X.2 • p + (Y.1 + Y.2 • p)
      module
    · rfl
  map_smul' s X := by
    apply Prod.ext
    · change s • X.1 + (s * X.2) • p = s • (X.1 + X.2 • p)
      module
    · rfl

noncomputable def shearH (scale : ℝ) (D : ℝ²) : (ℝ² × ℝ) →ₗ[ℝ] (ℝ² × ℝ) where
  toFun X := (X.1, X.2 + areaLinear scale D X.1)
  map_add' X Y := by
    apply Prod.ext
    · rfl
    · change X.2 + Y.2 + areaLinear scale D (X.1 + Y.1) =
        (X.2 + areaLinear scale D X.1) + (Y.2 + areaLinear scale D Y.1)
      rw [map_add]
      ring
  map_smul' s X := by
    apply Prod.ext
    · rfl
    · change s * X.2 + areaLinear scale D (s • X.1) = s * (X.2 + areaLinear scale D X.1)
      rw [map_smul, smul_eq_mul, mul_add]

noncomputable def projective (scale : ℝ) (p q : ℝ²) : (ℝ² × ℝ) →ₗ[ℝ] (ℝ² × ℝ) :=
  (translateH q).comp ((shearH scale (q - p)).comp (translateH (-p)))

lemma projective_apply (scale : ℝ) (p q u : ℝ²) (z : ℝ) :
    projective scale p q (u, z) =
      let x := u - z • p
      let d := z + areaLinear scale (q - p) x
      (x + d • q, d) := by
  simp only [projective, LinearMap.comp_apply]
  change (u + z • (-p) + (z + areaLinear scale (q - p) (u + z • (-p))) • q,
    z + areaLinear scale (q - p) (u + z • (-p))) = _
  rw [smul_neg, ← sub_eq_add_neg]

lemma projective_inverse (scale : ℝ) (p q : ℝ²) (X : ℝ² × ℝ) :
    projective scale q p (projective scale p q X) = X := by
  obtain ⟨u, z⟩ := X
  rw [projective_apply scale p q u z]
  let x := u - z • p
  let d := z + areaLinear scale (q - p) x
  change projective scale q p (x + d • q, d) = (u, z)
  rw [projective_apply, add_sub_cancel_right]
  dsimp only
  have hd : d + areaLinear scale (p - q) x = z := by
    change z + areaLinear scale (q - p) x + areaLinear scale (p - q) x = z
    rw [areaLinear_sub_left, areaLinear_sub_left]
    ring
  rw [hd]
  exact Prod.ext (sub_add_cancel _ _) rfl

noncomputable def projDen (scale : ℝ) (pq : ℝ² × ℝ²) (u : ℝ²) : ℝ :=
  1 + areaLinear scale (pq.2 - pq.1) (u - pq.1)

def projectiveIncidence (scale : ℝ) (pq uv : ℝ² × ℝ²) : Prop :=
  areaLinear scale (pq.2 - pq.1) (uv.1 - pq.1) ≠ 0 ∧
  projDen scale pq uv.1 ≠ 0 ∧
  projDen scale pq uv.1 • (uv.2 - pq.2) = uv.1 - pq.1

lemma projective_incidence_unique {scale : ℝ} {pq uv uv' : ℝ² × ℝ²}
    (h : projectiveIncidence scale pq uv) (h' : projectiveIncidence scale pq uv')
    (he : uv.1 = uv'.1) : uv = uv' := by
  unfold projectiveIncidence at h h'
  apply Prod.ext he
  apply sub_left_injective (b := pq.2)
  apply smul_right_injective ℝ² h.2.1
  exact h.2.2.trans (he ▸ h'.2.2.symm)

lemma projective_incidence_flip {scale : ℝ} {pq uv : ℝ² × ℝ²}
    (h : projectiveIncidence scale pq uv) : projectiveIncidence (-scale) uv pq := by
  let d := projDen scale pq uv.1
  let x := uv.1 - pq.1
  let D := pq.2 - pq.1
  have hy : uv.2 - pq.2 = d⁻¹ • x := by
    apply smul_right_injective ℝ² h.2.1
    change d • (uv.2 - pq.2) = d • (d⁻¹ • x)
    rw [smul_smul, mul_inv_cancel₀ h.2.1, one_smul]
    exact h.2.2
  have hD : uv.2 - uv.1 = D + (d⁻¹ - 1) • x := by
    dsimp only [D, x]
    calc
      _ = (uv.2 - pq.2) + (pq.2 - pq.1) - (uv.1 - pq.1) := by abel
      _ = _ := by rw [hy]; module
  have hsign : areaLinear (-scale) (uv.2 - uv.1) (pq.1 - uv.1) = areaLinear scale D x := by
    rw [hD, show pq.1 - uv.1 = -x from (neg_sub _ _).symm, map_neg,
      areaLinear_add_left, areaLinear_smul_left, areaLinear_self, mul_zero, add_zero]
    rw [areaLinear_apply, areaLinear_apply, div_neg, neg_neg]
  have hden : projDen (-scale) uv pq.1 = d := by
    unfold projDen
    rw [hsign]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hsign]
    exact h.1
  · rw [hden]
    exact h.2.1
  · rw [hden, show pq.2 - uv.2 = -(uv.2 - pq.2) by abel, smul_neg, h.2.2, neg_sub]

lemma projective_image {scale : ℝ} {pq uv : ℝ² × ℝ²}
    (h : projectiveIncidence scale pq uv) :
    projective scale pq.1 pq.2 (uv.1, 1) = projDen scale pq uv.1 • (uv.2, 1) := by
  rw [projective_apply, one_smul]
  apply Prod.ext
  · change (uv.1 - pq.1) + (projDen scale pq uv.1) • pq.2 =
      (projDen scale pq uv.1) • uv.2
    rw [← h.2.2]
    module
  · change projDen scale pq uv.1 = projDen scale pq uv.1 * 1
    rw [mul_one]

noncomputable def comparisonScale (scale : ℝ) (a b : ℝ² × ℝ²) (u : ℝ²) : ℝ :=
  projDen scale b u / projDen scale a u

lemma projective_agreement {scale : ℝ} {a b u : ℝ² × ℝ²}
    (ha : projectiveIncidence scale a u) (hb : projectiveIncidence scale b u) :
    projective scale b.1 b.2 (u.1, 1) =
      comparisonScale scale a b u.1 • projective scale a.1 a.2 (u.1, 1) := by
  rw [projective_image ha, projective_image hb, smul_smul, comparisonScale,
    div_mul_cancel₀ _ ha.2.1]

lemma comparison_equations {scale : ℝ} {a b u : ℝ² × ℝ²}
    (ha : projectiveIncidence scale a u) (hb : projectiveIncidence scale b u) :
    let c := comparisonScale scale a b u.1
    let x := u.1 - a.1
    let A := b.1 - a.1
    let B := b.2 - a.2
    let D := a.2 - a.1
    ((1 - c) • x + (c * (1 + areaLinear scale D x)) • B = A) ∧
      (1 + areaLinear scale (D + B - A) (x - A) = c * (1 + areaLinear scale D x)) := by
  dsimp only
  let c := comparisonScale scale a b u.1
  let x := u.1 - a.1
  let A := b.1 - a.1
  let B := b.2 - a.2
  let D := a.2 - a.1
  have h := projective_agreement ha hb
  rw [projective_apply, projective_apply] at h
  simp only [one_smul] at h
  have hd : projDen scale b u.1 = c * projDen scale a u.1 := by
    exact congrArg Prod.snd h
  have hv : (u.1 - b.1) + (projDen scale b u.1) • b.2 =
      c • ((u.1 - a.1) + (projDen scale a u.1) • a.2) := congrArg Prod.fst h
  have hvec : (1 - c) • x + (c * projDen scale a u.1) • B = A := by
    refine sub_eq_zero.mp ?_
    calc
      _ = ((u.1 - b.1) + (c * projDen scale a u.1) • b.2) -
          c • ((u.1 - a.1) + (projDen scale a u.1) • a.2) := by dsimp only [x, A, B]; module
      _ = 0 := by rw [← hd, hv, sub_self]
  refine ⟨hvec, ?_⟩
  change 1 + areaLinear scale (D + B - A) (x - A) = c * projDen scale a u.1
  rw [← hd, projDen, show D + B - A = b.2 - b.1 by dsimp only [D, B, A]; abel,
    show x - A = u.1 - b.1 by dsimp only [x, A]; abel]

theorem common_projective_incidence_le_three (scale : ℝ) (hs : scale ≠ 0)
    (X : Finset (ℝ² × ℝ²)) (a b : ℝ² × ℝ²) (hab : a ≠ b) :
    (X.filter fun u => projectiveIncidence scale a u ∧ projectiveIncidence scale b u).card ≤ 3 := by
  classical
  let F := X.filter fun u => projectiveIncidence scale a u ∧ projectiveIncidence scale b u
  let μ (u : F) := comparisonScale scale a b u.val.1
  have hinc (u : F) : projectiveIncidence scale a u.val ∧ projectiveIncidence scale b u.val :=
    (mem_filter.mp u.property).2
  have hμ : Function.Injective μ := by
    intro u v huv
    by_contra hne
    have hn : u.val.1 ≠ v.val.1 := by
      intro h
      exact hne (Subtype.ext (projective_incidence_unique (hinc u).1 (hinc v).1 h))
    have hD : a.2 - a.1 ≠ 0 := by
      intro hD
      exact (hinc u).1.1 (by simp [hD, bracket, PiLp.zero_apply])
    have hA : b.1 - a.1 ≠ 0 ∨ b.2 - a.2 ≠ 0 := by
      by_contra! h
      exact hab (Prod.ext (sub_eq_zero.mp h.1).symm (sub_eq_zero.mp h.2).symm)
    obtain ⟨hxu, hcu⟩ := comparison_equations (hinc u).1 (hinc u).2
    obtain ⟨hxv, hcv⟩ := comparison_equations (hinc v).1 (hinc v).2
    change comparisonScale scale a b u.val.1 = comparisonScale scale a b v.val.1 at huv
    rw [← huv] at hxv hcv
    exact (hinc u).1.1 (same_scale_forces_collinear hs hD hA
      (fun h => hn (sub_left_injective h)) hxu hxv hcu hcv)
  let f : Module.End ℝ (ℝ² × ℝ) := (projective scale a.2 a.1).comp (projective scale b.1 b.2)
  let w (u : F) : ℝ² × ℝ := (u.val.1, 1)
  have he (u : F) : f.HasEigenvector (μ u) (w u) := by
    refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · change projective scale a.2 a.1 (projective scale b.1 b.2 (u.val.1, 1)) = μ u • _
      rw [projective_agreement (hinc u).1 (hinc u).2, map_smul, projective_inverse]
    · intro h
      have he := congrArg Prod.snd h
      change (1 : ℝ) = 0 at he
      norm_num at he
  have hind := f.eigenvectors_linearIndependent' μ hμ w he
  have h := hind.fintype_card_le_finrank
  rw [Fintype.card_coe, Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self] at h
  exact h

theorem common_projective_labels_le_three (scale : ℝ) (hs : scale ≠ 0)
    (X : Finset (ℝ² × ℝ²)) (u v : ℝ² × ℝ²) (huv : u ≠ v) :
    (X.filter fun a => projectiveIncidence scale a u ∧ projectiveIncidence scale a v).card ≤ 3 := by
  classical
  refine (card_le_card (t := X.filter fun a =>
    projectiveIncidence (-scale) u a ∧ projectiveIncidence (-scale) v a) ?_).trans
    (common_projective_incidence_le_three (-scale) (neg_ne_zero.mpr hs) X u v huv)
  intro a ha
  obtain ⟨ha, h₁, h₂⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha, projective_incidence_flip h₁, projective_incidence_flip h₂⟩

end OMA.UnitArea1086
namespace OMA.UnitArea1086

open Finset

open scoped Classical in
noncomputable def incidenceCount {V L : Type*} (P : Finset V) (S : Finset L)
    (inc : L → V → Prop) : ℕ :=
  ∑ l ∈ S, (P.filter (inc l)).card

open scoped Classical in
theorem incidence_le_of_codegree {V L : Type*} (P : Finset V) (S : Finset L)
    (inc : L → V → Prop)
    (hcodeg : ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      (S.filter fun l => inc l x ∧ inc l y).card ≤ 3) :
    (incidenceCount P S inc : ℝ) ≤ (S.card : ℝ) + 2 * P.card * Real.sqrt (S.card : ℝ) := by
  classical
  let F (l : L) := P.filter (inc l)
  have hpairs (l : L) : (F l).offDiag = P.offDiag.filter (fun p => inc l p.1 ∧ inc l p.2) := by
    ext p
    simp only [F, mem_offDiag, mem_filter]
    tauto
  have hsumPairs :
      (∑ l ∈ S, (F l).offDiag.card) ≤ 3 * P.card ^ 2 := by
    calc
      _ = ∑ p ∈ P.offDiag, (S.filter fun l => inc l p.1 ∧ inc l p.2).card := by
        simp_rw [hpairs, card_eq_sum_ones, sum_filter]
        exact sum_comm
      _ ≤ ∑ _ ∈ P.offDiag, 3 := sum_le_sum fun p hp =>
        hcodeg _ (mem_offDiag.mp hp).1 _ (mem_offDiag.mp hp).2.1 (mem_offDiag.mp hp).2.2
      _ = 3 * P.offDiag.card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (by rw [offDiag_card, sq]; omega)
  have hsqSum : (∑ l ∈ S, (F l).card ^ 2) ≤ 3 * P.card ^ 2 + incidenceCount P S inc := by
    have heq (l : L) : (F l).card ^ 2 = (F l).offDiag.card + (F l).card := by
      have hle : (F l).card ≤ (F l).card * (F l).card := by
        by_cases hz : (F l).card = 0
        · simp [hz]
        · exact le_mul_of_one_le_right' (by omega)
      rw [offDiag_card, sq, Nat.sub_add_cancel hle]
    simp_rw [heq]
    rw [sum_add_distrib]
    exact Nat.add_le_add_right hsumPairs _
  have hsqSumR : (∑ l ∈ S, ((F l).card : ℝ)^2) ≤
      3 * (P.card : ℝ)^2 + (incidenceCount P S inc : ℝ) := by exact_mod_cast hsqSum
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun l => ((F l).card : ℝ))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum] at hcs
  change (incidenceCount P S inc : ℝ)^2 ≤ (S.card : ℝ) * ∑ l ∈ S, ((F l).card : ℝ)^2 at hcs
  have hquad := hcs.trans (mul_le_mul_of_nonneg_left hsqSumR (Nat.cast_nonneg _))
  let E : ℝ := incidenceCount P S inc
  let n : ℝ := S.card
  let m : ℝ := P.card
  change E ^ 2 ≤ n * (3 * m ^ 2 + E) at hquad
  change E ≤ n + 2 * m * Real.sqrt n
  have hn : 0 ≤ n := by positivity
  have hm : 0 ≤ m := by positivity
  by_cases hE : E ≤ n
  · exact hE.trans (le_add_of_nonneg_right (by positivity))
  · have hEn : 0 ≤ E - n := sub_nonneg.mpr (le_of_not_ge hE)
    have hdelta : (E - n)^2 ≤ 3 * m ^ 2 * n := by
      have h₁ := mul_le_mul_of_nonneg_right (sub_le_self E hn) hEn
      nlinarith only [hquad, h₁]
    have hδ : (E - n)^2 ≤ (2 * m * Real.sqrt n)^2 := by
      rw [mul_pow, Real.sq_sqrt hn]
      calc
        _ ≤ 3 * m ^ 2 * n := hdelta
        _ ≤ _ := by gcongr <;> nlinarith only [sq_nonneg m]
    have h := (sq_le_sq₀ hEn (by positivity)).mp hδ
    linarith only [h]

open scoped Classical in
noncomputable def cellPoints {V C : Type*} (P : Finset V) (c : V → C) (i : C) : Finset V :=
  P.filter fun p => c p = i

open scoped Classical in
noncomputable def cellLabels {V L C : Type*} (P : Finset V) (S : Finset L)
    (inc : L → V → Prop) (c : V → C) (i : C) : Finset L :=
  S.filter fun l => ∃ p ∈ cellPoints P c i, inc l p

open scoped Classical in
theorem incidence_partition {V L C : Type*} (P : Finset V) (S : Finset L)
    (cells : Finset C) (c : V → C) (inc : L → V → Prop)
    (hcover : ∀ p ∈ P, c p ∈ cells) (M N : ℝ) (hM : 0 ≤ M)
    (hcap : ∀ i ∈ cells, ((cellPoints P c i).card : ℝ) ≤ M)
    (hcost : (∑ i ∈ cells, ((cellLabels P S inc c i).card : ℝ)) ≤ N)
    (hcodeg : ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      (S.filter fun l => inc l x ∧ inc l y).card ≤ 3) :
    (incidenceCount P S inc : ℝ) ≤ N + 2 * M * Real.sqrt ((cells.card : ℝ) * N) := by
  classical
  let Pᵢ := cellPoints P c
  let Sᵢ := cellLabels P S inc c
  have hp (i : C) : Pᵢ i ⊆ P := filter_subset _ _
  have hs (i : C) : Sᵢ i ⊆ S := filter_subset _ _
  have hfib (l : L) :
      ∑ i ∈ cells, ((Pᵢ i).filter (inc l)).card = (P.filter (inc l)).card := by
    have hh : Set.MapsTo c (P.filter (inc l) : Finset V) cells :=
      fun _ h => hcover _ (mem_filter.mp h).1
    rw [card_eq_sum_card_fiberwise hh]
    apply sum_congr rfl
    intro i _
    congr 1
    ext p
    simp only [Pᵢ, cellPoints, mem_filter]
    tauto
  have hcell (i : C) :
      ∑ l ∈ S, ((Pᵢ i).filter (inc l)).card = incidenceCount (Pᵢ i) (Sᵢ i) inc := by
    unfold incidenceCount
    symm
    apply sum_subset (hs i)
    intro l hl hnot
    have hempty : ((Pᵢ i).filter (inc l)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hP
      exact hnot (mem_filter.mpr ⟨hl, p, (mem_filter.mp hP).1, (mem_filter.mp hP).2⟩)
    rw [hempty, card_empty]
  have hsum : incidenceCount P S inc = ∑ i ∈ cells, incidenceCount (Pᵢ i) (Sᵢ i) inc := by
    unfold incidenceCount
    simp_rw [← hfib]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => hcell i
  have hlocal (i : C) : (incidenceCount (Pᵢ i) (Sᵢ i) inc : ℝ) ≤
      ((Sᵢ i).card : ℝ) + 2 * ((Pᵢ i).card : ℝ) * Real.sqrt ((Sᵢ i).card : ℝ) := by
    apply incidence_le_of_codegree
    intro x hx y hy hxy
    apply (card_le_card ?_).trans (hcodeg x (hp i hx) y (hp i hy) hxy)
    intro l hl
    exact mem_filter.mpr ⟨hs i (mem_filter.mp hl).1, (mem_filter.mp hl).2⟩
  have hroot : (∑ i ∈ cells, Real.sqrt ((Sᵢ i).card : ℝ)) ≤ Real.sqrt ((cells.card : ℝ) * N) := by
    apply Real.le_sqrt_of_sq_le
    have hh := sum_mul_sq_le_sq_mul_sq cells (fun _ => (1 : ℝ))
      (fun i => Real.sqrt ((Sᵢ i).card : ℝ))
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one,
      Real.sq_sqrt (Nat.cast_nonneg _)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _))
  calc
    _ = ∑ i ∈ cells, (incidenceCount (Pᵢ i) (Sᵢ i) inc : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ i ∈ cells, (((Sᵢ i).card : ℝ) + 2 * M * Real.sqrt ((Sᵢ i).card : ℝ)) := by
      apply sum_le_sum
      intro i hi
      apply (hlocal i).trans
      apply add_le_add (le_refl _)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hcap i hi) (by norm_num)) (Real.sqrt_nonneg _)
    _ = (∑ i ∈ cells, ((Sᵢ i).card : ℝ)) +
        2 * M * (∑ i ∈ cells, Real.sqrt ((Sᵢ i).card : ℝ)) := by
      rw [sum_add_distrib, mul_sum]
    _ ≤ _ := add_le_add hcost (mul_le_mul_of_nonneg_left hroot (by positivity))

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Finset
open scoped EuclideanGeometry Classical

lemma offset_projective_incidence {p u q v r : ℝ²}
    (hne : p ≠ u) (hr : r ∈ apexLine p u) (h : apexLine p u = apexLine q v)
    (hq : q ∉ affineSpan ℝ ({p, u} : Set ℝ²)) :
    projectiveIncidence 2 (p, q) (u, v) := by
  obtain ⟨hD, hv⟩ := offset_eq_formula hne hr h
  have hn : bracket (u - p) (q - p) ≠ 0 := fun he => hq ((mem_span_iff hne).mpr he)
  let d := projDen 2 (p, q) u
  have hd : 2 - bracket (u - p) (q - p) = 2 * d := by
    dsimp [d, projDen]
    rw [bracket_antisymm (u - p) (q - p)]
    ring
  have hd0 : d ≠ 0 := by
    intro hz
    apply hD
    rw [hd, hz, mul_zero]
  refine ⟨?_, hd0, ?_⟩
  · rw [areaLinear_apply, bracket_antisymm (q - p)]
    exact div_ne_zero (neg_ne_zero.mpr hn) (by norm_num)
  · change d • (v - q) = u - p
    rw [hv, add_sub_cancel_left, smul_smul, hd,
      show d * (2 / (2 * d)) = 1 by field_simp, one_smul]

lemma incidence_eq_card {α β : Type*} (S : Finset α) (P : Finset β) (h : α → β → Prop) :
    incidenceCount P S h = ((S ×ˢ P).filter fun ij => h ij.1 ij.2).card := by
  classical
  simp only [incidenceCount, card_eq_sum_ones, sum_filter, sum_product]

lemma projective_bounds_energy (P : Finset ℝ²) (m : ℕ) :
    noncollinearEnergy P m ≤ incidenceCount (P ×ˢ P) (P ×ˢ P) (projectiveIncidence 2) := by
  classical
  let E := bases P m
  let S := P ×ˢ P
  let h (e f : ℝ² × ℝ²) := offset e = offset f ∧
    f.1 ∉ affineSpan ℝ ({e.1, e.2} : Set ℝ²)
  have hE : E ⊆ S := by
    intro e he
    obtain ⟨he₁, he₂, _⟩ := mem_offDiag.mp (mem_filter.mp he).1
    exact mem_product.mpr ⟨he₁, he₂⟩
  have heq : noncollinearEnergy P m = incidenceCount E E h := by
    unfold noncollinearEnergy incidenceCount
    apply sum_congr rfl
    intro e _
    congr 1
    ext f
    simp [h, E]
  rw [heq]
  change incidenceCount E E h ≤ incidenceCount S S (projectiveIncidence 2)
  rw [incidence_eq_card, incidence_eq_card]
  let shuffle (ef : (ℝ² × ℝ²) × (ℝ² × ℝ²)) := ((ef.1.1, ef.2.1), (ef.1.2, ef.2.2))
  have hinj : Function.Injective shuffle := fun _ _ he => congrArg shuffle he
  apply card_le_card_of_injOn shuffle
  · rintro ⟨e, f⟩ hef
    simp only [Finset.mem_coe, Finset.mem_filter] at hef ⊢
    obtain ⟨hef, heq, hnot⟩ := hef
    obtain ⟨he, hf⟩ := mem_product.mp hef
    obtain ⟨r, _, hr⟩ := offset_nonempty_on_bases he
    have he' := mem_product.mp (hE he)
    have hf' := mem_product.mp (hE hf)
    have hne := (mem_offDiag.mp (mem_filter.mp he).1).2.2
    exact ⟨mem_product.mpr ⟨mem_product.mpr ⟨he'.1, hf'.1⟩,
      mem_product.mpr ⟨he'.2, hf'.2⟩⟩, offset_projective_incidence hne hr heq hnot⟩
  · exact hinj.injOn

def BoundedProjectivePartition : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ P : Finset ℝ², P.Nonempty →
    ∃ (Cell : Type) (cells : Finset Cell) (c : ℝ² × ℝ² → Cell),
      let n : ℝ := P.card
      let X := P ×ˢ P
      (∀ u ∈ X, c u ∈ cells) ∧
      (cells.card : ℝ) ≤ K * n ^ (4 / 3 : ℝ) ∧
      (∀ i ∈ cells, ((cellPoints X c i).card : ℝ) ≤ K * n ^ (2 / 3 : ℝ)) ∧
      (∑ i ∈ cells, ((cellLabels X X (projectiveIncidence 2) c i).card : ℝ)) ≤ K * n ^ (8 / 3 : ℝ)

theorem energy_of_projective_partition (h : BoundedProjectivePartition) : NoncollinearApexEnergy := by
  classical
  obtain ⟨K, hK, hpart⟩ := h
  have hK0 : 0 ≤ K := by linarith
  refine ⟨K + 2 * K^2, by positivity, fun P => ?_⟩
  by_cases hP : P.Nonempty
  · obtain ⟨Cell, cells, c, hcover, hcells, hcap, hcost⟩ := hpart P hP
    let n : ℝ := P.card
    let X := P ×ˢ P
    have hn : 0 < n := by
      dsimp [n]
      exact_mod_cast card_pos.mpr hP
    have inc := incidence_partition X X cells c (projectiveIncidence 2) hcover
      (K * n ^ (2 / 3 : ℝ)) (K * n ^ (8 / 3 : ℝ)) (by positivity) hcap hcost
      (fun u _ v _ huv => common_projective_labels_le_three 2 (by norm_num) X u v huv)
    apply (Nat.cast_le.mpr (projective_bounds_energy P _)).trans (inc.trans ?_)
    have hroot : Real.sqrt ((cells.card : ℝ) * (K * n ^ (8 / 3 : ℝ))) ≤ K * n^2 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      calc
        _ ≤ (K * n ^ (4 / 3 : ℝ)) * (K * n ^ (8 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcells (by positivity)
        _ = (K * n^2)^2 := by
          have he : n ^ (4 / 3 : ℝ) * n ^ (8 / 3 : ℝ) = n ^ (4 : ℕ) := by
            rw [← Real.rpow_add hn, ← Real.rpow_natCast]
            norm_num
          calc
            _ = K^2 * (n ^ (4 / 3 : ℝ) * n ^ (8 / 3 : ℝ)) := by ring
            _ = _ := by rw [he]; ring
    calc
      _ ≤ K * n ^ (8 / 3 : ℝ) + (2 * (K * n ^ (2 / 3 : ℝ))) * (K * n^2) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hroot (by positivity))
      _ = (K + 2 * K^2) * n ^ (8 / 3 : ℝ) := by
        have he : n ^ (2 / 3 : ℝ) * n ^ (2 : ℕ) = n ^ (8 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hn]
          norm_num
        calc
          _ = K * n ^ (8 / 3 : ℝ) + (2 * K^2) * (n ^ (2 / 3 : ℝ) * n^2) := by ring
          _ = _ := by rw [he]; ring
  · have he := not_nonempty_iff_eq_empty.mp hP
    simp [he, noncollinearEnergy, bases, Real.zero_rpow (by norm_num : (8 / 3 : ℝ) ≠ 0)]

theorem h2_of_projective_partition (h : BoundedProjectivePartition) :
    OMA.UnitArea1086Bounds.H2 :=
  h2_of_noncollinear_apex_energy (energy_of_projective_partition h)

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Set Filter
open scoped Topology

/-- A set whose points have relatively open neighborhoods that are graphs over horizontal intervals. -/
def LocallyGraph (S : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, ∃ (I J : Set ℝ) (g : ℝ → ℝ),
    IsOpen I ∧ OrdConnected I ∧ IsOpen J ∧ p.1 ∈ I ∧ p.2 ∈ J ∧
    ContinuousOn g I ∧ MapsTo g I J ∧
    ∀ x ∈ I, ∀ y ∈ J, (x,y) ∈ S ↔ y = g x

private def GraphJoin (S : Set (ℝ × ℝ)) (p q : ℝ × ℝ) : Prop :=
  ∃ (I : Set ℝ) (f : ℝ → ℝ),
    IsOpen I ∧ OrdConnected I ∧ p.1 ∈ I ∧ q.1 ∈ I ∧
    ContinuousOn f I ∧ MapsTo (fun t => (t, f t)) I S ∧ p.2 = f p.1 ∧ q.2 = f q.1

private theorem graph_join_near {S : Set (ℝ × ℝ)} (hS : LocallyGraph S) {p : ℝ × ℝ}
    (hp : p ∈ S) : ∀ᶠ q in 𝓝 p, q ∈ S → GraphJoin S p q := by
  obtain ⟨I, J, f, hI, hc, hJ, hpI, hpJ, hf, hfJ, hgraph⟩ := hS p hp
  have hN : I ×ˢ J ∈ 𝓝 p := (hI.prod hJ).mem_nhds ⟨hpI, hpJ⟩
  filter_upwards [hN] with q hq hqS
  exact ⟨I, f, hI, hc, hpI, hq.1, hf, fun x hx => (hgraph x hx _ (hfJ hx)).mpr rfl,
    (hgraph _ hpI _ hpJ).mp hp, (hgraph _ hq.1 _ hq.2).mp hqS⟩

private theorem graph_agree_on_overlap {S : Set (ℝ × ℝ)} (hS : LocallyGraph S)
    {I J : Set ℝ} {f g : ℝ → ℝ} (hI : OrdConnected I) (hJ : OrdConnected J)
    (hf : ContinuousOn f I) (hg : ContinuousOn g J)
    (fh : MapsTo (fun t => (t, f t)) I S) (gh : MapsTo (fun t => (t, g t)) J S)
    (q : ℝ) (hqI : q ∈ I) (hqJ : q ∈ J) (hq : f q = g q) :
    EqOn f g (I ∩ J) := by
  let K := I ∩ J
  let T : Set K := {t | f t = g t}
  have hf' : Continuous (fun t : K => f t) :=
    continuousOn_iff_continuous_domRestrict.mp (hf.mono inter_subset_left)
  have hg' : Continuous (fun t : K => g t) :=
    continuousOn_iff_continuous_domRestrict.mp (hg.mono inter_subset_right)
  have hc : IsClosed T := isClosed_eq hf' hg'
  have ho : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hs' : (x.val, f x) ∈ S := fh x.property.1
    obtain ⟨U, W, h, hU, _, hW, hxu, hxw, _, _, hh⟩ := hS _ hs'
    have hnu : {t : K | t.val ∈ U} ∈ 𝓝 x :=
      (hU.preimage continuous_subtype_val).mem_nhds hxu
    have hnf : {t : K | f t ∈ W} ∈ 𝓝 x := (hW.preimage hf').mem_nhds hxw
    have hxg : g x ∈ W := (show f x = g x from hx) ▸ hxw
    have hng : {t : K | g t ∈ W} ∈ 𝓝 x := (hW.preimage hg').mem_nhds hxg
    filter_upwards [hnu, hnf, hng] with t hu hw hw'
    exact ((hh _ hu _ hw).mp (fh t.property.1)).trans (((hh _ hu _ hw').mp (gh t.property.2)).symm)
  have hp : IsPreconnected K := isPreconnected_iff_ordConnected.mpr (hI.inter hJ)
  letI : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hp
  have hT : T = univ := (show IsClopen T from ⟨hc, ho⟩).eq_univ ⟨⟨q, hqI, hqJ⟩, hq⟩
  intro t ht
  have ht' : (⟨t, ht⟩ : K) ∈ T := by rw [hT]; trivial
  exact ht'

private theorem graph_join_symm {S : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (h : GraphJoin S p q) : GraphJoin S q p := by
  obtain ⟨I, f, ho, hc, hp, hq, hf, hs, hpf, hqf⟩ := h
  exact ⟨I, f, ho, hc, hq, hp, hf, hs, hqf, hpf⟩

private theorem graph_join_trans {S : Set (ℝ × ℝ)} (hS : LocallyGraph S) {p q r : ℝ × ℝ}
    (hpq : GraphJoin S p q) (hqr : GraphJoin S q r) : GraphJoin S p r := by
  classical
  obtain ⟨I, f, hI, hIc, hpI, hqI, hf, hfS, hp, hq⟩ := hpq
  obtain ⟨J, g, hJ, hJc, hqJ, hrJ, hg, hgS, hq', hr⟩ := hqr
  have he := graph_agree_on_overlap hS hIc hJc hf hg hfS hgS q.1 hqI hqJ (hq.symm.trans hq')
  let u (x : ℝ) := if x ∈ I then f x else g x
  have huI : EqOn u f I := fun x hx => if_pos hx
  have huJ : EqOn u g J := by
    intro x hx
    by_cases hxI : x ∈ I
    · exact (if_pos hxI).trans (he ⟨hxI, hx⟩)
    · exact if_neg hxI
  have hU : OrdConnected (I ∪ J) := isPreconnected_iff_ordConnected.mp
    (IsPreconnected.union q.1 hqI hqJ (isPreconnected_iff_ordConnected.mpr hIc)
      (isPreconnected_iff_ordConnected.mpr hJc))
  refine ⟨I ∪ J, u, hI.union hJ, hU, Or.inl hpI, Or.inr hrJ,
    (hf.congr huI).union_of_isOpen (hg.congr huJ) hI hJ, ?_, hp.trans (huI hpI).symm,
    hr.trans (huJ hrJ).symm⟩
  intro x hx
  change (x, u x) ∈ S
  rcases hx with hx | hx
  · rw [huI hx]; exact hfS hx
  · rw [huJ hx]; exact hgS hx

theorem graph_join_on_preconnected {S U : Set (ℝ × ℝ)} (hS : LocallyGraph S)
    (hU : IsPreconnected U) (hsub : U ⊆ S) {p q : ℝ × ℝ} (hp : p ∈ U) (hq : q ∈ U) :
    GraphJoin S p q := by
  let T : Set U := {x | GraphJoin S p x.val}
  have hopen : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hloc := graph_join_near hS (hsub x.property)
    have hloc' := (continuous_subtype_val.continuousAt (x := x)).tendsto.eventually hloc
    filter_upwards [hloc'] with y hy
    exact graph_join_trans hS hx (hy (hsub y.property))
  have hclosed : IsClosed T := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hloc := graph_join_near hS (hsub x.property)
    have hloc' := (continuous_subtype_val.continuousAt (x := x)).tendsto.eventually hloc
    filter_upwards [hloc'] with y hy
    intro hy'
    exact hx (graph_join_trans hS hy' (graph_join_symm (hy (hsub y.property))))
  have hpp := (graph_join_near hS (hsub hp)).self_of_nhds (hsub hp)
  letI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
  have hT : T = univ := (show IsClopen T from ⟨hclosed, hopen⟩).eq_univ ⟨⟨p, hp⟩, hpp⟩
  have hmem : (⟨q, hq⟩ : U) ∈ T := by rw [hT]; trivial
  exact hmem

theorem proj_injOn_preconnected_graph {S U : Set (ℝ × ℝ)}
    (hS : LocallyGraph S) (hU : IsPreconnected U) (hsub : U ⊆ S) :
    InjOn Prod.fst U := by
  intro p hp q hq he
  obtain ⟨I, f, _, _, _, _, _, _, hp', hq'⟩ := graph_join_on_preconnected hS hU hsub hp hq
  exact Prod.ext he (hp'.trans (he ▸ hq'.symm))

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Set Filter MvPolynomial
open scoped Topology

abbrev XYPolynomial := MvPolynomial (Fin 2) ℝ

noncomputable def evalXY (F : XYPolynomial) (x y : ℝ) : ℝ :=
  eval ![x, y] F

theorem evalXY_cont (F : XYPolynomial) : Continuous (fun p : ℝ × ℝ => evalXY F p.1 p.2) := by
  apply F.continuous_eval.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

theorem eval_update_deriv (F : XYPolynomial) (p : Fin 2 → ℝ) (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun s => eval (Function.update p i s) F)
      (eval (Function.update p i t) (pderiv i F)) t := by
  classical
  induction F using MvPolynomial.induction_on with
  | C c =>
    simpa only [pderiv_C, map_zero, eval_C] using hasDerivAt_const t c
  | add F G hF hG =>
    convert hF.add hG using 1 <;>
      first | rfl | (funext x; simp) | simp
  | mul_X F j hF =>
    by_cases h : j = i
    · subst j
      convert hF.mul (hasDerivAt_id t) using 1 <;>
        first | rfl | (funext x; simp) | simp [pderiv_mul, mul_comm, add_comm]
    · convert hF.mul (hasDerivAt_const t (p j)) using 1 <;>
        first | rfl | (funext x; simp [Function.update_of_ne h]) |
          simp [pderiv_mul, pderiv_X_of_ne h, Function.update_of_ne h, mul_comm]

theorem evalXY_deriv_x (F : XYPolynomial) (x y : ℝ) :
    HasDerivAt (fun t => evalXY F t y) (evalXY (pderiv 0 F) x y) x := by
  have h (t : ℝ) : Function.update (![x, y] : Fin 2 → ℝ) 0 t = ![t, y] := by
    funext i
    fin_cases i <;> simp [Function.update]
  simpa only [evalXY, h] using eval_update_deriv F ![x, y] 0 x

theorem evalXY_deriv_y (F : XYPolynomial) (x y : ℝ) :
    HasDerivAt (fun t => evalXY F x t) (evalXY (pderiv 1 F) x y) y := by
  have h (t : ℝ) : Function.update (![x, y] : Fin 2 → ℝ) 1 t = ![x, t] := by
    funext i
    fin_cases i <;> simp [Function.update]
  simpa only [evalXY, h] using eval_update_deriv F ![x, y] 1 y

def regCurve (F : XYPolynomial) : Set (ℝ × ℝ) :=
  {p | evalXY F p.1 p.2 = 0 ∧ evalXY (pderiv 1 F) p.1 p.2 ≠ 0}

theorem regCurve_locallyGraph (F : XYPolynomial) : LocallyGraph (regCurve F) := by
  classical
  intro p hp
  let fx (x y : ℝ) := (evalXY (pderiv 0 F) x y) • ContinuousLinearMap.id ℝ ℝ
  let fy (x y : ℝ) := (evalXY (pderiv 1 F) x y) • ContinuousLinearMap.id ℝ ℝ
  have hx : ∀ᶠ v in 𝓝 p, HasFDerivAt (fun x => evalXY F x v.2) (fx v.1 v.2) v.1 :=
    Filter.Eventually.of_forall fun v => by
      have hmap : ContinuousLinearMap.toSpanSingleton ℝ (evalXY (pderiv 0 F) v.1 v.2) =
          fx v.1 v.2 := by
        ext
        simp [fx]
      rw [← hmap]
      exact (evalXY_deriv_x F v.1 v.2).hasFDerivAt
  have hy : ∀ᶠ v in 𝓝 p, HasFDerivAt (fun y => evalXY F v.1 y) (fy v.1 v.2) v.2 :=
    Filter.Eventually.of_forall fun v => by
      have hmap : ContinuousLinearMap.toSpanSingleton ℝ (evalXY (pderiv 1 F) v.1 v.2) =
          fy v.1 v.2 := by
        ext
        simp [fy]
      rw [← hmap]
      exact (evalXY_deriv_y F v.1 v.2).hasFDerivAt
  have hfx : ContinuousAt (fun v : ℝ × ℝ => fx v.1 v.2) p :=
    ((evalXY_cont (pderiv 0 F)).smul continuous_const).continuousAt
  have hfy : ContinuousAt (fun v : ℝ × ℝ => fy v.1 v.2) p :=
    ((evalXY_cont (pderiv 1 F)).smul continuous_const).continuousAt
  have hfyI : (fy p.1 p.2).IsInvertible := by
    let c : ℝˣ := Units.mk0 _ hp.2
    refine ⟨(ContinuousLinearEquiv.smulLeft c : ℝ ≃L[ℝ] ℝ), ?_⟩
    ext
    rfl
  let hd := hasStrictFDerivAt_uncurry_coprod (f := evalXY F) (f₁ := fx) (f₂ := fy)
    hx hy hfx hfy
  let H := hd.implicitFunctionDataOfProdDomain (by
    change (((fx p.1 p.2).coprod (fy p.1 p.2)).comp
      (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible
    rw [ContinuousLinearMap.coprod_comp_inr]
    exact hfyI)
  let e := H.toOpenPartialHomeomorph
  have hfun (v : ℝ × ℝ) : e v = (evalXY F v.1 v.2, v.1) := rfl
  have hps : p ∈ e.source := H.pt_mem_toOpenPartialHomeomorph_source
  have hpt : (0, p.1) ∈ e.target := by
    have ht := e.map_source hps
    rw [hfun, hp.1] at ht
    exact ht
  have hneOpen : IsOpen {v : ℝ × ℝ | evalXY (pderiv 1 F) v.1 v.2 ≠ 0} :=
    isOpen_ne_fun (evalXY_cont _) continuous_const
  have hN : (e.source ∩ {v : ℝ × ℝ | evalXY (pderiv 1 F) v.1 v.2 ≠ 0}) ∈ 𝓝 p :=
    (e.open_source.inter hneOpen).mem_nhds ⟨hps, hp.2⟩
  obtain ⟨U, W, hU, hpU, hW, hpW, hUW⟩ := mem_nhds_prod_iff'.mp hN
  let j (x : ℝ) : ℝ × ℝ := (0, x)
  have hj : Continuous j := continuous_const.prodMk continuous_id
  have hpInv : e.symm (j p.1) = p := by
    change e.symm (0, p.1) = p
    rw [← hp.1, ← hfun, e.left_inv hps]
  have htarget : ∀ᶠ x in 𝓝 p.1, j x ∈ e.target :=
    hj.continuousAt.tendsto.eventually (e.open_target.mem_nhds hpt)
  have hinv : ContinuousAt (fun x : ℝ => e.symm (j x)) p.1 :=
    (e.open_target.continuousOn_iff.mp e.symm.continuousOn hpt).comp hj.continuousAt
  have hinside : ∀ᶠ x in 𝓝 p.1, e.symm (j x) ∈ U ×ˢ W := by
    apply hinv.tendsto.eventually
    rw [hpInv]
    exact (hU.prod hW).mem_nhds ⟨hpU, hpW⟩
  have hsmall : ∀ᶠ x in 𝓝 p.1, x ∈ U ∧ j x ∈ e.target ∧ e.symm (j x) ∈ U ×ˢ W := by
    filter_upwards [hU.mem_nhds hpU, htarget, hinside] with x hx ht hs using ⟨hx, ht, hs⟩
  obtain ⟨l, r, hlr, hh⟩ := hsmall.exists_Ioo_subset
  let g (x : ℝ) := (e.symm (j x)).2
  refine ⟨Ioo l r, W, g, isOpen_Ioo, ordConnected_Ioo, hW, hlr, hpW, ?_, ?_, ?_⟩
  · exact (e.symm.continuousOn.comp hj.continuousOn (fun x hx => (hh hx).2.1)).snd
  · intro x hx
    exact (hh hx).2.2.2
  · intro x hx y hy'
    have hsource := (hUW (show (x,y) ∈ U ×ˢ W from ⟨(hh hx).1, hy'⟩)).1
    constructor
    · intro hmem
      have ea : e (x,y) = j x := by simp only [hfun, hmem.1, j]
      have eb := e.left_inv hsource
      rw [ea] at eb
      exact (congrArg Prod.snd eb).symm
    · intro hey
      have hright := e.right_inv (hh hx).2.1
      have eta : e.symm (j x) = (x, y) := by
        apply Prod.ext _ hey.symm
        have hf := congrArg Prod.snd hright
        rwa [hfun] at hf
      rw [eta, hfun] at hright
      exact ⟨congrArg Prod.fst hright, (hUW (show (x,y) ∈ U ×ˢ W from ⟨(hh hx).1, hy'⟩)).2⟩

end OMA.UnitArea1086

noncomputable section

namespace Erdos101CurveIntersections

open EuclideanGeometry MvPolynomial
open scoped Classical

private abbrev Poly := MvPolynomial (Fin 2) ℝ
private abbrev V (n : ℕ) := restrictTotalDegree (Fin 2) ℝ n

private lemma exponent_sum (m : Fin 2 →₀ ℕ) :
    (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

private def exponentEquiv (t : ℕ) :
    {m : Fin 2 →₀ ℕ // (m.sum fun _ e => e) ≤ t} ≃
      (Σ k : Fin (t+1), Fin (k.val+1)) where
  toFun m :=
    ⟨⟨m.val 0 + m.val 1, by have := m.property; rw [exponent_sum] at this; omega⟩,
     ⟨m.val 0, by dsimp; omega⟩⟩
  invFun p :=
    ⟨Finsupp.equivFunOnFinite.symm ![p.2.val,p.1.val-p.2.val], by
      rw [exponent_sum]
      change p.2.val + (p.1.val - p.2.val) ≤ t
      have := p.2.isLt
      have := p.1.isLt
      omega⟩
  left_inv m := by
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · change m.val 0 + m.val 1 - m.val 0 = m.val 1
      omega
  right_inv p := by
    rcases p with ⟨⟨k,hk⟩,⟨j,hj⟩⟩
    change j < k+1 at hj
    have he : j + (k-j) = k := by omega
    apply Sigma.ext
    · exact Fin.ext he
    · exact (Fin.heq_ext_iff (congrArg (· + 1) he)).2 rfl

lemma twice_dimension (t : ℕ) :
    2 * Module.finrank ℝ (V t) = (t+1)*(t+2) := by
  classical
  change 2 * Module.finrank ℝ (restrictSupport ℝ {m : Fin 2 →₀ ℕ | (m.sum fun _ e => e) ≤ t}) = _
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _)]
  change 2 * Nat.card {m : Fin 2 →₀ ℕ // (m.sum fun _ e => e) ≤ t} = _
  rw [Nat.card_congr (exponentEquiv t), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    nlinarith only [ih]

private lemma pair_indicator {p q : ℝ²} (hne : p ≠ q) :
    ∃ F : Poly, eval (fun i => p i) F = 1 ∧ eval (fun i => q i) F = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ q i := by
    by_contra! h
    exact hne (by ext i; exact h i)
  exact ⟨C ((p i-q i)⁻¹) * (X i - C (q i)), by simp [sub_ne_zero.mpr hi], by simp⟩

private lemma indicator (S : Finset ℝ²) (p : S) :
    ∃ F : Poly, ∀ q : S, eval (fun i => q.val i) F = if p = q then 1 else 0 := by
  classical
  have factors (q : {q : S // q ≠ p}) :=
    pair_indicator (p := p.val) (q := q.val.val) (fun h => q.property (Subtype.ext h.symm))
  let L := fun q => (factors q).choose
  refine ⟨∏ q, L q, ?_⟩
  intro q
  rw [map_prod]
  by_cases he : p = q
  · subst q
    simp [show ∀ q, eval (fun i => p.val i) (L q) = 1 from fun q => (factors q).choose_spec.1]
  · rw [if_neg he]
    let j : {r : S // r ≠ p} := ⟨q, Ne.symm he⟩
    have hz : eval (fun i => q.val i) (L j) = 0 := (factors j).choose_spec.2
    exact Finset.prod_eq_zero (f := fun r => eval (fun i => q.val i) (L r)) (Finset.mem_univ j) hz

private def evaluation (S : Finset ℝ²) (n : ℕ) : V n →ₗ[ℝ] (S → ℝ) :=
  LinearMap.pi (fun p => (aeval (fun i => p.val i) : Poly →ₐ[ℝ] ℝ).toLinearMap.comp (V n).subtype)

private lemma interpolation (S : Finset ℝ²) :
    ∃ k : ℕ, ∀ n : ℕ, k ≤ n → Function.Surjective (evaluation S n) := by
  classical
  choose Q hQ using indicator S
  refine ⟨Finset.univ.sup (fun p => (Q p).totalDegree),?_⟩
  intro n hn f
  let P (p : S) : V n := ⟨Q p, (mem_restrictTotalDegree _ _ _).mpr
    ((Finset.le_sup (f := fun p => (Q p).totalDegree) (Finset.mem_univ p)).trans hn)⟩
  have hP (p q : S) : evaluation S n (P p) q = if p = q then 1 else 0 := hQ p q
  refine ⟨∑ p : S, f p • P p, ?_⟩
  ext q
  simp [map_sum,Finset.sum_apply,hP]

def multiples (F : Poly) (s n : ℕ) (h : F.totalDegree + s ≤ n) : V s →ₗ[ℝ] V n :=
  (((Algebra.lmul ℝ Poly) F).comp (V s).subtype).codRestrict (V n) (fun Q =>
    (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul F Q.val).trans
      ((Nat.add_le_add_left ((mem_restrictTotalDegree _ _ _).mp Q.property) _).trans h)))

private lemma multiples_injective (F : Poly) (hF : F ≠ 0) (s n : ℕ) (h : F.totalDegree + s ≤ n) :
    Function.Injective (multiples F s n h) := by
  intro A B he
  exact Subtype.ext (mul_left_cancel₀ hF (congrArg Subtype.val he))

private lemma multiples_vanish (S : Finset ℝ²) (F : Poly)
    (hzero : ∀ p ∈ S, eval (fun i => p i) F = 0)
    (s n : ℕ) (h : F.totalDegree + s ≤ n) :
    LinearMap.range (multiples F s n h) ≤ LinearMap.ker (evaluation S n) := by
  rintro _ ⟨Q,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext p
  change eval (fun i => p.val i) (F * Q.val) = 0
  simp [hzero p p.property]

/-- The affine Bézout bound on distinct real points. The first polynomial
is irreducible and does not divide the second. No general-position or
smoothness assumptions on the points are required. -/
theorem card_common_zeros_le (S : Finset ℝ²) (F G : MvPolynomial (Fin 2) ℝ)
    (hF : Irreducible F) (hdiv : ¬ F ∣ G)
    (hzF : ∀ p ∈ S, eval (fun i => p i) F = 0)
    (hzG : ∀ p ∈ S, eval (fun i => p i) G = 0) :
    S.card ≤ F.totalDegree * G.totalDegree := by
  classical
  obtain ⟨k,hk⟩ := interpolation S
  let d := F.totalDegree
  let e := G.totalDegree
  let t := d+e+k
  have hG : G ≠ 0 := by rintro rfl; exact hdiv (dvd_zero _)
  have hp : (F*G).totalDegree + k ≤ t := by
    rw [totalDegree_mul_of_isDomain hF.ne_zero hG]
  let f := multiples F (e+k) t (by dsimp [t,d]; omega)
  let g := multiples G (d+k) t (by dsimp [t,e]; omega)
  let j := multiples (F*G) k t hp
  have hinter : LinearMap.range f ⊓ LinearMap.range g ≤ LinearMap.range j := by
    rintro P ⟨⟨A,hA⟩,⟨B,hB⟩⟩
    have hAB : F * A.val = G * B.val := congrArg Subtype.val (hA.trans hB.symm)
    have hFB : F ∣ G * B.val := ⟨A.val,hAB.symm⟩
    obtain ⟨R,hR⟩ := ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hF).dvd_mul.mp hFB).resolve_left hdiv
    have hdegR : R.totalDegree ≤ k := by
      by_cases hR0 : R = 0
      · simp [hR0]
      have hdegB := (mem_restrictTotalDegree _ _ _).mp B.property
      rw [hR,totalDegree_mul_of_isDomain hF.ne_zero hR0] at hdegB
      exact Nat.le_of_add_le_add_left hdegB
    refine ⟨⟨R,(mem_restrictTotalDegree _ _ _).mpr hdegR⟩,Subtype.ext ?_⟩
    change (F*G)*R = P.val
    calc
      _ = G * B.val := by rw [hR]; ring
      _ = _ := congrArg Subtype.val hB
  have hker : LinearMap.range f ⊔ LinearMap.range g ≤ LinearMap.ker (evaluation S t) :=
    sup_le (multiples_vanish S F hzF ..) (multiples_vanish S G hzG ..)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) (LinearMap.range g)
  have hf : Function.Injective f := multiples_injective F hF.ne_zero ..
  have hg : Function.Injective g := multiples_injective G hG ..
  rw [LinearMap.finrank_range_of_inj hf, LinearMap.finrank_range_of_inj hg] at hsum
  have heval := (evaluation S t).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (hk t (by dsimp [t]; omega)), finrank_top,
    Module.finrank_pi, Fintype.card_coe] at heval
  have hint := (Submodule.finrank_mono hinter).trans (LinearMap.finrank_range_le j)
  have hsub := Submodule.finrank_mono hker
  have hdim : S.card + Module.finrank ℝ (V (e+k)) + Module.finrank ℝ (V (d+k)) ≤
      Module.finrank ℝ (V t) + Module.finrank ℝ (V k) := by omega
  change S.card ≤ d*e
  dsimp [t] at hdim
  nlinarith only [hdim,twice_dimension (e+k),twice_dimension (d+k),twice_dimension (d+e+k),
    twice_dimension k]
end Erdos101CurveIntersections
end

namespace OMA.UnitArea1086

open Set Finset MvPolynomial
open scoped Classical

lemma pderiv_degree_drop (F : XYPolynomial) (i : Fin 2) (h : pderiv i F ≠ 0) :
    (pderiv i F).totalDegree < F.totalDegree := by
  have hpos : 0 < F.totalDegree := by
    by_contra! hzero
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hzero)
    exact h (by rw [hc, pderiv_C])
  apply (Nat.le_pred_iff_lt hpos).mp
  unfold totalDegree
  apply Finset.sup_le
  intro m hm
  have hc : F.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro hc
    exact (mem_support_iff.mp hm) (by rw [coeff_pderiv, hc, zero_mul])
  have hh := le_totalDegree (mem_support_iff.mpr hc)
  have hs : ((m + Finsupp.single i 1).sum fun _ a => a) = (m.sum fun _ a => a) + 1 := by
    rw [Finsupp.sum_add_index' (by simp) (by intros; rfl), Finsupp.sum_single_index (by simp)]
  rw [hs] at hh
  change (m.sum fun _ a => a) ≤ F.totalDegree.pred
  rw [Nat.pred_eq_sub_one]
  omega

lemma abs_evalXY_growth (F : XYPolynomial) (p : ℝ × ℝ) :
    |evalXY F p.1 p.2| ≤
      (∑ e ∈ F.support, |F.coeff e|) * (max 1 ‖p‖) ^ F.totalDegree := by
  let r := max 1 ‖p‖
  have hr : 1 ≤ r := le_max_left _ _
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hc (i : Fin 2) : |(![p.1,p.2] : Fin 2 → ℝ) i| ≤ r := by
    fin_cases i
    · change |p.1| ≤ r
      exact (by simpa [Real.norm_eq_abs] using norm_fst_le p : |p.1| ≤ ‖p‖).trans (le_max_right _ _)
    · change |p.2| ≤ r
      exact (by simpa [Real.norm_eq_abs] using norm_snd_le p : |p.2| ≤ ‖p‖).trans (le_max_right _ _)
  rw [evalXY, eval_eq']
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro e he
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simp only [Fin.prod_univ_two, abs_mul, abs_pow]
  calc
    _ ≤ r ^ e 0 * r ^ e 1 := mul_le_mul
      (pow_le_pow_left₀ (abs_nonneg _) (hc 0) _)
      (pow_le_pow_left₀ (abs_nonneg _) (hc 1) _) (by positivity) (pow_nonneg hr0 _)
    _ = r ^ (e 0 + e 1) := (pow_add ..).symm
    _ ≤ _ := by
      apply pow_le_pow_right₀ hr
      have hh := le_totalDegree he
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hh
      exact hh

noncomputable def radialPenalty (d : ℕ) : XYPolynomial :=
  1 + X 0 ^ (2*(d+1)) + X 1 ^ (2*(d+1))

lemma radialPenalty_eval (d : ℕ) (x y : ℝ) :
    evalXY (radialPenalty d) x y = 1 + x^(2*(d+1)) + y^(2*(d+1)) := by
  simp [radialPenalty, evalXY]

lemma radialPenalty_degree (d : ℕ) : (radialPenalty d).totalDegree ≤ 2*(d+1) := by
  unfold radialPenalty
  apply (totalDegree_add _ _).trans
  apply max_le _ (totalDegree_X_pow _ _).le
  exact (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_X_pow _ _).le)

lemma radialPenalty_ge (d : ℕ) (p : ℝ × ℝ) :
    (max 1 ‖p‖)^(d+1) ≤ evalXY (radialPenalty d) p.1 p.2 := by
  rw [radialPenalty_eval]
  have hnon (x : ℝ) : 0 ≤ x^(2*(d+1)) := by rw [mul_comm 2, pow_mul]; positivity
  have hh : (max 1 ‖p‖)^(d+1) ≤ (max 1 ‖p‖)^(2*(d+1)) :=
    pow_le_pow_right₀ (le_max_left _ _) (by omega)
  apply hh.trans
  rcases le_total ‖p‖ 1 with h | h
  · rw [max_eq_left h, one_pow]
    linarith only [hnon p.1, hnon p.2]
  · rw [max_eq_right h, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have hab (x : ℝ) : |x|^(2*(d+1)) = x^(2*(d+1)) := by
      rw [pow_mul, pow_mul, sq_abs]
    rcases le_total |p.1| |p.2| with h | h
    · rw [max_eq_right h, hab]
      linarith only [hnon p.1]
    · rw [max_eq_left h, hab]
      linarith only [hnon p.2]

lemma radialPenalty_pos (d : ℕ) (p : ℝ × ℝ) :
    0 < evalXY (radialPenalty d) p.1 p.2 :=
  (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _).trans_le (radialPenalty_ge d p)

theorem compact_poly_superlevel (F : XYPolynomial) (d : ℕ) (hd : F.totalDegree ≤ d)
    {ε a : ℝ} (he : 0 < ε) (ha : 0 ≤ a) :
    IsCompact {p : ℝ × ℝ | a ≤ evalXY (F - C ε * radialPenalty d) p.1 p.2} := by
  let S : Set (ℝ × ℝ) := {p | a ≤ evalXY (F - C ε * radialPenalty d) p.1 p.2}
  let B := ∑ m ∈ F.support, |F.coeff m|
  have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  apply Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_const (evalXY_cont _))
  apply (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := B / ε)).subset
  intro p hp
  let r := max 1 ‖p‖
  have hr : 1 ≤ r := le_max_left _ _
  have hrp : 0 < r := zero_lt_one.trans_le hr
  have hp' : ε * evalXY (radialPenalty d) p.1 p.2 ≤ evalXY F p.1 p.2 := by
    change a ≤ evalXY (F - C ε * radialPenalty d) p.1 p.2 at hp
    simp only [evalXY, map_sub, map_mul, eval_C] at hp
    change a ≤ evalXY F p.1 p.2 - ε * evalXY (radialPenalty d) p.1 p.2 at hp
    linarith
  have hbound : ε * r^(d+1) ≤ B * r^d := by
    calc
      _ ≤ ε * evalXY (radialPenalty d) p.1 p.2 :=
        mul_le_mul_of_nonneg_left (radialPenalty_ge d p) he.le
      _ ≤ evalXY F p.1 p.2 := hp'
      _ ≤ |evalXY F p.1 p.2| := le_abs_self _
      _ ≤ B * r^F.totalDegree := abs_evalXY_growth F p
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hd) hB
  have hdiv : r ≤ B / ε := by
    rw [le_div_iff₀ he]
    apply le_of_mul_le_mul_right _ (pow_pos hrp d)
    simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hbound
  exact Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]
    exact (le_max_right _ _).trans hdiv)

lemma common_zeros_irreducible (S : Finset (ℝ × ℝ)) (F G : XYPolynomial)
    (hF : Irreducible F) (hn : ¬ F ∣ G)
    (hf : ∀ p ∈ S, evalXY F p.1 p.2 = 0)
    (hg : ∀ p ∈ S, evalXY G p.1 p.2 = 0) :
    S.card ≤ F.totalDegree * G.totalDegree := by
  open scoped EuclideanGeometry in
  classical
  let mapXY (p : ℝ × ℝ) : ℝ² := WithLp.toLp 2 ![p.1,p.2]
  have hinj : Function.Injective mapXY := by
    intro p q h
    exact Prod.ext (congrArg (fun v : ℝ² => v 0) h) (congrArg (fun v : ℝ² => v 1) h)
  have h := Erdos101CurveIntersections.card_common_zeros_le (S.image mapXY) F G hF hn
    (by rintro _ hm; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm; exact hf p hp)
    (by rintro _ hm; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm; exact hg p hp)
  rwa [Finset.card_image_of_injective _ hinj] at h

theorem common_zeros_coprime (S : Finset (ℝ × ℝ)) (F G : XYPolynomial)
    (hF : F ≠ 0) (hcop : ∀ Q : XYPolynomial, Irreducible Q → Q ∣ F → ¬ Q ∣ G)
    (hf : ∀ p ∈ S, evalXY F p.1 p.2 = 0)
    (hg : ∀ p ∈ S, evalXY G p.1 p.2 = 0) :
    S.card ≤ F.totalDegree * G.totalDegree := by
  classical
  generalize hd : F.totalDegree = d
  induction d using Nat.strong_induction_on generalizing S F with
  | h d ih =>
    by_cases hunit : IsUnit F
    · have he : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
        ((hunit.map (eval ![p.1,p.2])).ne_zero) (hf p hp)
      simp [he]
    by_cases hirr : Irreducible F
    · simpa only [← hd] using common_zeros_irreducible S F G hirr (hcop F hirr (dvd_refl _)) hf hg
    have hbad : ¬ ∀ A B : XYPolynomial, F = A * B → IsUnit A ∨ IsUnit B := by
      intro h
      exact hirr ⟨hunit, fun {_ _} => h _ _⟩
    push Not at hbad
    obtain ⟨A, B, hFprod, hAunit, hBunit⟩ := hbad
    have hA : A ≠ 0 := by intro h; exact hF (by simp [hFprod, h])
    have hB : B ≠ 0 := by intro h; exact hF (by simp [hFprod, h])
    have hAd : 0 < A.totalDegree := by
      apply Nat.pos_of_ne_zero
      intro h
      have hc := totalDegree_eq_zero_iff_eq_C.mp h
      have hn : A.coeff 0 ≠ 0 := fun hz => hA (hc.trans (by simp [hz]))
      exact hAunit (isUnit_iff_totalDegree_of_isReduced.mpr ⟨isUnit_iff_ne_zero.mpr hn, h⟩)
    have hBd : 0 < B.totalDegree := by
      apply Nat.pos_of_ne_zero
      intro h
      have hc := totalDegree_eq_zero_iff_eq_C.mp h
      have hn : B.coeff 0 ≠ 0 := fun hz => hB (hc.trans (by simp [hz]))
      exact hBunit (isUnit_iff_totalDegree_of_isReduced.mpr ⟨isUnit_iff_ne_zero.mpr hn, h⟩)
    have hdeg : A.totalDegree + B.totalDegree = d := by
      rw [← totalDegree_mul_of_isDomain hA hB, ← hFprod, hd]
    let U := S.filter fun p => evalXY A p.1 p.2 = 0
    let V := S.filter fun p => evalXY B p.1 p.2 = 0
    have hU := ih A.totalDegree (by omega) U A hA
      (fun Q hQ hqa => hcop Q hQ (dvd_trans hqa (hFprod ▸ dvd_mul_right A B)))
      (fun p hp => (Finset.mem_filter.mp hp).2) (fun p hp => hg p (Finset.mem_filter.mp hp).1) rfl
    have hV := ih B.totalDegree (by omega) V B hB
      (fun Q hQ hqb => hcop Q hQ (dvd_trans hqb (hFprod ▸ dvd_mul_left B A)))
      (fun p hp => (Finset.mem_filter.mp hp).2) (fun p hp => hg p (Finset.mem_filter.mp hp).1) rfl
    have heq : S = U ∪ V := by
      ext p
      simp only [U, V, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        have h := hf p hp
        simp only [hFprod, evalXY, map_mul, mul_eq_zero] at h
        exact h.imp (fun h => ⟨hp, h⟩) (fun h => ⟨hp, h⟩)
      · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
    calc
      _ ≤ U.card + V.card := by rw [heq]; exact Finset.card_union_le _ _
      _ ≤ A.totalDegree * G.totalDegree + B.totalDegree * G.totalDegree := Nat.add_le_add hU hV
      _ = _ := by rw [← add_mul, hdeg]

theorem exists_shift_coprime (F G : XYPolynomial) (hG : G ≠ 0)
    {b : ℝ} (hb : 0 < b) : ∃ a ∈ Ioo (0 : ℝ) b,
    ∀ Q : XYPolynomial, Irreducible Q → Q ∣ F - C a → ¬ Q ∣ G := by
  classical
  letI : StrongNormalizationMonoid XYPolynomial := UniqueFactorizationMonoid.strongNormalizationMonoid
  let K := (UniqueFactorizationMonoid.normalizedFactors G).toFinset
  let bad (Q : XYPolynomial) : Set ℝ := {a | Q ∣ F - C a}
  have hs (Q : XYPolynomial) (hQ : Q ∈ K) : (bad Q).Subsingleton := by
    have irre := (UniqueFactorizationMonoid.prime_of_normalized_factor Q (Multiset.mem_toFinset.mp hQ)).irreducible
    intro a ha c hc
    by_contra han
    have hh : Q ∣ C (c - a) := by
      rw [map_sub, show C c - C a = (F - C a) - (F - C c) by ring]
      exact dvd_sub ha hc
    exact irre.not_isUnit (isUnit_of_dvd_unit hh
      ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm han))).map C))
  have hf : (⋃ Q ∈ (↑K : Set XYPolynomial), bad Q).Finite :=
    K.finite_toSet.biUnion (fun Q hQ => (hs Q hQ).finite)
  obtain ⟨a, ha, han⟩ := ((Set.Ioo_infinite hb).sdiff hf).nonempty
  refine ⟨a, ha, fun Q hir hQa hQg => ?_⟩
  obtain ⟨q, hq, hass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hG hir hQg
  apply han
  exact mem_iUnion₂.mpr ⟨q, Multiset.mem_toFinset.mpr hq, hass.dvd'.trans hQa⟩

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Set Filter
open scoped Topology

lemma component_compact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {p : X} (hp : p ∈ K) : IsCompact (connectedComponentIn K p) := by
  rw [connectedComponentIn_eq_image hp]
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

lemma exists_left_of_nhds {x : ℝ} {S : Set ℝ} (hs : S ∈ 𝓝 x) :
    ∃ y ∈ S, y < x := by
  obtain ⟨ε, hp, hh⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨x - ε/2, hh ?_, by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq]
  rw [abs_of_nonpos (by linarith)]
  linarith

lemma left_in_component_of_interior {K : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : K ∈ 𝓝 p) : ∃ q ∈ connectedComponentIn K p, q.1 < p.1 := by
  have hC := connectedComponentIn_mem_nhds hp
  have hfun : Continuous (fun x : ℝ => (x, p.2)) := continuous_id.prodMk continuous_const
  have hnear := hfun.continuousAt.tendsto.eventually hC
  obtain ⟨x, hx, hlt⟩ := exists_left_of_nhds hnear
  exact ⟨(x, p.2), hx, hlt⟩

private lemma exists_above_of_deriv_pos (g g' : ℝ → ℝ) (hcont : Continuous g')
    (hd : ∀ x, HasDerivAt g (g' x) x) (y : ℝ) (hy : 0 < g' y) :
    ∃ t : ℝ, y < t ∧ g y < g t ∧ ∀ s ∈ Icc y t, g y ≤ g s := by
  have hnear : {s | 0 < g' s} ∈ 𝓝 y :=
    (isOpen_lt continuous_const hcont).mem_nhds hy
  obtain ⟨ε, hp, hh⟩ := Metric.mem_nhds_iff.mp hnear
  let t := y + ε / 2
  have hyt : y < t := by dsimp [t]; linarith
  have hmono : StrictMonoOn g (Icc y t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun z _ => (hd z).continuousAt.continuousWithinAt)
    intro z hz
    rw [(hd z).deriv]
    have hz' : z ∈ Icc y t := interior_subset hz
    have hh' : z ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz'.1)]
      have hle := hz'.2
      dsimp [t] at hle
      linarith
    exact hh hh'
  have hyl : y ∈ Icc y t := ⟨le_rfl, hyt.le⟩
  exact ⟨t, hyt, hmono hyl ⟨hyt.le, le_rfl⟩ hyt, fun s hs => hmono.monotoneOn hyl hs hs.1⟩

lemma vertical_rise (f gy : ℝ × ℝ → ℝ) (hgy : Continuous gy)
    (hd : ∀ x y : ℝ, HasDerivAt (fun t => f (x,t)) (gy (x,y)) y)
    (p : ℝ × ℝ) (hp : gy p ≠ 0) :
    ∃ (S : Set (ℝ × ℝ)) (q : ℝ × ℝ), IsPreconnected S ∧ p ∈ S ∧ q ∈ S ∧
      (∀ z ∈ S, f p ≤ f z) ∧ f p < f q ∧ q.1 = p.1 := by
  obtain ⟨x,y⟩ := p
  let g (t : ℝ) := f (x,t)
  let g' (t : ℝ) := gy (x,t)
  have hcont : Continuous g' := hgy.comp (continuous_const.prodMk continuous_id)
  rcases lt_or_gt_of_ne hp with hneg | hpos
  · let v (t : ℝ) := g (-t)
    let v' (t : ℝ) := -g' (-t)
    have hvcont : Continuous v' := (hcont.comp continuous_neg).neg
    have hv (t : ℝ) : HasDerivAt v (v' t) t := by
      have h := (hd x (-t)).comp t (hasDerivAt_neg t)
      simpa [v, v', g', g, Function.comp_def] using h
    have hpos : 0 < v' (-y) := by dsimp [v', g']; simpa using neg_pos.mpr hneg
    obtain ⟨t, ht, hvt, hs⟩ := exists_above_of_deriv_pos v v' hvcont hv (-y) hpos
    let w (r : ℝ) := (x, -r)
    refine ⟨w '' Icc (-y) t, (x,-t), isPreconnected_Icc.image _ ?_, ?_, ?_, ?_, ?_, rfl⟩
    · exact (continuous_const.prodMk continuous_neg).continuousOn
    · exact ⟨-y, ⟨le_rfl, ht.le⟩, by simp [w]⟩
    · exact ⟨t, ⟨ht.le, le_rfl⟩, rfl⟩
    · rintro _ ⟨r, hr, rfl⟩
      simpa [v, g, w] using hs r hr
    · simpa [v, g] using hvt
  · obtain ⟨t, ht, hvt, hs⟩ := exists_above_of_deriv_pos g g' hcont (hd x) y hpos
    let w (r : ℝ) := (x, r)
    refine ⟨w '' Icc y t, (x,t), isPreconnected_Icc.image _ ?_, ?_, ?_, ?_, hvt, rfl⟩
    · exact (continuous_const.prodMk continuous_id).continuousOn
    · exact ⟨y, ⟨le_rfl, ht.le⟩, rfl⟩
    · exact ⟨t, ⟨ht.le, le_rfl⟩, rfl⟩
    · rintro _ ⟨r, hr, rfl⟩
      exact hs r hr

theorem critical_in_compact_superlevel (f gy : ℝ × ℝ → ℝ) (hf : Continuous f) (hgy : Continuous gy)
    (hd : ∀ x y : ℝ, HasDerivAt (fun t => f (x,t)) (gy (x,y)) y) (a : ℝ)
    (hK : IsCompact {x | a ≤ f x}) (p : ℝ × ℝ) (hp : a ≤ f p) :
    ∃ q ∈ connectedComponentIn {x | a ≤ f x} p, f q = a ∧ gy q = 0 := by
  let K := {x | a ≤ f x}
  have hpK : p ∈ K := hp
  have hCK := component_compact hK hpK
  obtain ⟨q, hq, hmin⟩ := hCK.exists_isMinOn ⟨p, mem_connectedComponentIn hpK⟩ continuous_fst.continuousOn
  have hstop (r : ℝ × ℝ) (hr : r ∈ connectedComponentIn K p) (he : r.1 = q.1) : f r ≤ a := by
    by_contra! hf'
    have hk : K ∈ 𝓝 r :=
      mem_of_superset ((isOpen_lt continuous_const hf).mem_nhds hf') fun z hz => (show a < f z from hz).le
    obtain ⟨z, hz, hz'⟩ := left_in_component_of_interior hk
    rw [← connectedComponentIn_eq hr] at hz
    rw [he] at hz'
    exact (not_le_of_gt hz') (hmin hz)
  have hqeq : f q = a := le_antisymm (hstop q hq rfl) (show q ∈ K from connectedComponentIn_subset K p hq)
  refine ⟨q, hq, hqeq, ?_⟩
  by_contra hn
  obtain ⟨S, r, hS, hqS, hrS, hlevel, hstrict, he⟩ := vertical_rise f gy hgy hd q hn
  have hsub : S ⊆ K := by
    intro x hx
    change a ≤ f x
    rw [← hqeq]
    exact hlevel x hx
  have hr := hS.subset_connectedComponentIn hqS hsub hrS
  rw [← connectedComponentIn_eq hq] at hr
  exact (not_le_of_gt (hqeq ▸ hstrict)) (hstop r hr he)

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Set Filter Finset MvPolynomial
open scoped Topology Classical

lemma exists_below_finset {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ p ∈ S, 0 < f p) : ∃ a : ℝ, 0 < a ∧ ∀ p ∈ S, a < f p := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | insert x S hx ih =>
    obtain ⟨a, ha, h⟩ := ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))
    have hx' : 0 < f x := hf x (Finset.mem_insert_self _ _)
    refine ⟨min a (f x / 2), lt_min ha (by positivity), ?_⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · exact lt_of_le_of_lt (min_le_left _ _) (h p hp)

lemma same_sign_on_preconnected {X : Type*} [TopologicalSpace X] (U : Set X) (hU : IsPreconnected U)
    (f : X → ℝ) (hf : ContinuousOn f U) (hne : ∀ p ∈ U, f p ≠ 0)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) : 0 < f x ↔ 0 < f y := by
  have h := isPreconnected_iff_ordConnected.mp (hU.image _ hf)
  have claim (p q : X) (hp : p ∈ U) (hq : q ∈ U) (hpos : 0 < f p) (hneg : ¬ 0 < f q) : False := by
    have hz : (0 : ℝ) ∈ f '' U :=
      h.out (mem_image_of_mem _ hq) (mem_image_of_mem _ hp) ⟨le_of_not_gt hneg, hpos.le⟩
    obtain ⟨r, hr, hzero⟩ := hz
    exact hne r hr hzero
  constructor
  · intro hp
    by_contra hn
    exact claim x y hx hy hp hn
  · intro hp
    by_contra hn
    exact claim y x hy hx hp hn

noncomputable def polySigns {ι : Type*} (F : ι → XYPolynomial) (p : ℝ × ℝ) : ι → Bool :=
  fun i => decide (0 < evalXY (F i) p.1 p.2)

lemma polySigns_eq_of_preconnected {ι : Type*} (F : ι → XYPolynomial)
    (U : Set (ℝ × ℝ)) (hU : IsPreconnected U)
    (hU0 : ∀ p ∈ U, ∀ i, evalXY (F i) p.1 p.2 ≠ 0)
    {p q : ℝ × ℝ} (hp : p ∈ U) (hq : q ∈ U) : polySigns F p = polySigns F q := by
  classical
  funext i
  have hi := same_sign_on_preconnected U hU (fun x : ℝ × ℝ => evalXY (F i) x.1 x.2)
    (evalXY_cont _).continuousOn (fun x hx => hU0 x hx i) hp hq
  by_cases h : 0 < evalXY (F i) p.1 p.2
  · simp [polySigns, h, hi.mp h]
  · have hq' : ¬ 0 < evalXY (F i) q.1 q.2 := fun hq' => h (hi.mpr hq')
    simp [polySigns, h, hq']

lemma nonzero_partial_of_nonempty_compact (Q : XYPolynomial) (a : ℝ)
    (hK : IsCompact {p : ℝ × ℝ | a ≤ evalXY Q p.1 p.2})
    (hP : ∃ p : ℝ × ℝ, a ≤ evalXY Q p.1 p.2) :
    pderiv 1 Q ≠ 0 := by
  intro h
  obtain ⟨p, hp⟩ := hP
  have he (y : ℝ) : evalXY Q p.1 y = evalXY Q p.1 p.2 := by
    apply is_const_of_deriv_eq_zero (fun t => (evalXY_deriv_y Q p.1 t).differentiableAt)
    intro t
    rw [(evalXY_deriv_y Q p.1 t).deriv, h]
    simp [evalXY]
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let y := max R 0 + 1
  have hy : (p.1, y) ∈ {p : ℝ × ℝ | a ≤ evalXY Q p.1 p.2} := by
    change a ≤ evalXY Q p.1 y
    simpa [he y] using hp
  have hn := Metric.mem_closedBall.mp (hR hy)
  rw [dist_zero_right] at hn
  have := (norm_snd_le (p.1, y)).trans hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ y by dsimp [y]; positivity)] at this
  have hR' : R ≤ max R (0 : ℝ) := le_max_left _ _
  dsimp [y] at this
  linarith only [this, hR']

lemma signs_count_le_common_zeros {ι : Type*} [DecidableEq (ι → Bool)] (F : ι → XYPolynomial)
    (P : Finset (ℝ × ℝ)) (K : Set (ℝ × ℝ)) (G H : XYPolynomial)
    (hG : G ≠ 0) (hcop : ∀ Q : XYPolynomial, Irreducible Q → Q ∣ G → ¬ Q ∣ H)
    (hPK : ∀ p ∈ P, p ∈ K)
    (hex : ∀ z ∈ K, ∀ i, evalXY (F i) z.1 z.2 ≠ 0)
    (hc : ∀ p ∈ P, ∃ z ∈ connectedComponentIn K p,
        evalXY G z.1 z.2 = 0 ∧ evalXY H z.1 z.2 = 0) :
    (P.image (polySigns F)).card ≤ G.totalDegree * H.totalDegree := by
  classical
  let W := P.image (polySigns F)
  have hm (s : W) : ∃ p ∈ P, polySigns F p = s.val := Finset.mem_image.mp s.property
  let p (s : W) := (hm s).choose
  have hps (s : W) : p s ∈ P ∧ polySigns F (p s) = s.val := (hm s).choose_spec
  let φ (s : W) := (hc (p s) (hps s).1).choose
  have hφ (s : W) : φ s ∈ connectedComponentIn K (p s) ∧
      evalXY G (φ s).1 (φ s).2 = 0 ∧ evalXY H (φ s).1 (φ s).2 = 0 :=
    (hc (p s) (hps s).1).choose_spec
  have hinj : Function.Injective φ := by
    intro s s' he
    apply Subtype.ext
    rw [← (hps s).2, ← (hps s').2]
    let U := connectedComponentIn K (φ s)
    have hs : p s ∈ U := by
      dsimp [U]
      rw [← connectedComponentIn_eq (hφ s).1]
      exact mem_connectedComponentIn (hPK _ (hps s).1)
    have hs' : p s' ∈ U := by
      change p s' ∈ connectedComponentIn K (φ s)
      rw [he, ← connectedComponentIn_eq (hφ s').1]
      exact mem_connectedComponentIn (hPK _ (hps s').1)
    exact polySigns_eq_of_preconnected F U isPreconnected_connectedComponentIn
      (fun z hz => hex z (connectedComponentIn_subset _ _ hz)) hs hs'
  let T := W.attach.image φ
  have hh := common_zeros_coprime T G H hG hcop
    (by rintro z hz; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hz; exact (hφ s).2.1)
    (by rintro z hz; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hz; exact (hφ s).2.2)
  rwa [show T.card = W.card by rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]] at hh

theorem positive_region_signs_bound {ι : Type*} [DecidableEq (ι → Bool)] (F : ι → XYPolynomial)
    (P : Finset (ℝ × ℝ)) (Q : XYPolynomial) (d : ℕ) (hdeg : Q.totalDegree ≤ d)
    (hP : ∀ p ∈ P, 0 < evalXY Q p.1 p.2)
    (hQ : ∀ p : ℝ × ℝ, 0 < evalXY Q p.1 p.2 → ∀ i, evalXY (F i) p.1 p.2 ≠ 0) :
    (P.image (polySigns F)).card ≤ (2 * (d + 1)) ^ 2 := by
  classical
  by_cases hn : P.Nonempty
  · obtain ⟨ε, hε, hε'⟩ := exists_below_finset P
      (fun p => evalXY Q p.1 p.2 / evalXY (radialPenalty d) p.1 p.2)
      (fun p hp => div_pos (hP p hp) (radialPenalty_pos d p))
    let V := Q - C ε * radialPenalty d
    have hpos : ∀ p ∈ P, 0 < evalXY V p.1 p.2 := by
      intro p hp
      have h := (lt_div_iff₀ (radialPenalty_pos d p)).mp (hε' p hp)
      simpa only [V, evalXY, map_sub, map_mul, eval_C, sub_pos] using h
    have H := pderiv 1 V
    have hH : pderiv 1 V ≠ 0 := by
      apply nonzero_partial_of_nonempty_compact V 0 (compact_poly_superlevel Q d hdeg hε le_rfl)
      obtain ⟨p, hp⟩ := hn
      exact ⟨p, (hpos p hp).le⟩
    obtain ⟨b, hb, hb'⟩ := exists_below_finset P (fun p => evalXY V p.1 p.2) hpos
    obtain ⟨a, ha, hcop⟩ := exists_shift_coprime V (pderiv 1 V) hH hb
    let K : Set (ℝ × ℝ) := {p | a ≤ evalXY V p.1 p.2}
    have hK : IsCompact K := compact_poly_superlevel Q d hdeg hε ha.1.le
    have hPK (p : ℝ × ℝ) (hp : p ∈ P) : p ∈ K :=
      (ha.2.trans (hb' p hp)).le
    have hex (z : ℝ × ℝ) (hz : z ∈ K) : ∀ i, evalXY (F i) z.1 z.2 ≠ 0 := by
      apply hQ
      change a ≤ evalXY V z.1 z.2 at hz
      simp only [V, evalXY, map_sub, map_mul, eval_C] at hz
      change a ≤ evalXY Q z.1 z.2 - ε * evalXY (radialPenalty d) z.1 z.2 at hz
      have hpen := mul_nonneg hε.le (radialPenalty_pos d z).le
      linarith only [ha.1, hz, hpen]
    have hc (p : ℝ × ℝ) (hp : p ∈ P) : ∃ z ∈ connectedComponentIn K p,
        evalXY (V - C a) z.1 z.2 = 0 ∧ evalXY (pderiv 1 V) z.1 z.2 = 0 := by
      obtain ⟨z, hz, hza, hdz⟩ := critical_in_compact_superlevel
        (fun z => evalXY V z.1 z.2) (fun z => evalXY (pderiv 1 V) z.1 z.2)
        (evalXY_cont _) (evalXY_cont _) (evalXY_deriv_y _) a hK p (hPK p hp)
      refine ⟨z, hz, ?_, hdz⟩
      simp only [evalXY, map_sub, eval_C, sub_eq_zero]
      exact hza
    have hV0 : V - C a ≠ 0 := by
      intro h
      exact hH (by simpa only [map_sub, pderiv_C, sub_zero, map_zero] using congrArg (pderiv 1) h)
    have hh := signs_count_le_common_zeros F P K (V - C a) (pderiv 1 V) hV0 hcop hPK hex hc
    have hdegV : V.totalDegree ≤ 2*(d+1) := by
      dsimp [V]
      rw [sub_eq_add_neg]
      apply (totalDegree_add _ _).trans
      apply max_le (hdeg.trans (by omega))
      rw [totalDegree_neg]
      exact (totalDegree_mul _ _).trans (by simpa using radialPenalty_degree d)
    have hdegVa : (V - C a).totalDegree ≤ 2*(d+1) := by
      rw [sub_eq_add_neg]
      apply (totalDegree_add _ _).trans
      apply max_le hdegV
      simp [totalDegree_neg]
    exact hh.trans (by
      rw [sq]
      exact Nat.mul_le_mul hdegVa ((pderiv_degree_drop V 1 hH).le.trans hdegV))
  · rw [Finset.not_nonempty_iff_eq_empty] at hn
    simp [hn]

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Set Filter Finset MvPolynomial
open scoped Topology Classical

lemma left_of_reg_neighborhood {S K W : Set (ℝ × ℝ)} (hS : LocallyGraph S)
    {p : ℝ × ℝ} (hPS : p ∈ S) (hW : IsOpen W) (hPW : p ∈ W) (hWK : S ∩ W ⊆ K) :
    ∃ q ∈ connectedComponentIn K p, q.1 < p.1 := by
  obtain ⟨I, J, g, hI, _, _, hpI, hpJ, hg, hgJ, hloc⟩ := hS p hPS
  let f (x : ℝ) := (x, g x)
  have hp : f p.1 = p := Prod.ext rfl ((hloc _ hpI _ hpJ).mp hPS).symm
  have hf : ContinuousOn f I := continuous_id.continuousOn.prodMk hg
  have hnear : ∀ᶠ x in 𝓝 p.1, f x ∈ W := by
    apply (hI.continuousOn_iff.mp hf hpI).tendsto.eventually
    rw [hp]
    exact hW.mem_nhds hPW
  have hnear' : ∀ᶠ x in 𝓝 p.1, x ∈ I ∧ f x ∈ W := by
    filter_upwards [hI.mem_nhds hpI, hnear] using fun _ h₁ h₂ => ⟨h₁,h₂⟩
  obtain ⟨a,b,hab,hsub⟩ := hnear'.exists_Ioo_subset
  let U := f '' Ioo a b
  have hUI : Ioo a b ⊆ I := fun _ hx => (hsub hx).1
  have hU : IsPreconnected U := isPreconnected_Ioo.image _ (hf.mono hUI)
  have hPK : p ∈ U := ⟨p.1,hab,hp⟩
  have hUK : U ⊆ K := by
    rintro _ ⟨x,hx,rfl⟩
    refine hWK ⟨?_, (hsub hx).2⟩
    exact (hloc _ (hUI hx) _ (hgJ (hUI hx))).mpr rfl
  let x := (a+p.1)/2
  have hx : x ∈ Ioo a b := by constructor <;> dsimp [x] <;> linarith only [hab.1,hab.2]
  refine ⟨f x, hU.subset_connectedComponentIn hPK hUK ⟨x,hx,rfl⟩, ?_⟩
  change x < p.1
  dsimp [x]
  linarith only [hab.1]

lemma reg_component_min_boundary (F Q : XYPolynomial) (p : ℝ × ℝ)
    (K : Set (ℝ × ℝ))
    (hdef : K = {z : ℝ × ℝ | evalXY F z.1 z.2 = 0 ∧ 0 ≤ evalXY Q z.1 z.2})
    (hK : IsCompact K) (hp : p ∈ K) (hsub : K ⊆ regCurve F) :
    ∃ q ∈ connectedComponentIn K p, evalXY Q q.1 q.2 = 0 := by
  have hc := component_compact hK hp
  obtain ⟨q,hq,hmin⟩ := hc.exists_isMinOn ⟨p,mem_connectedComponentIn hp⟩
    continuous_fst.continuousOn
  have hqK := connectedComponentIn_subset K p hq
  have hqle : (0 : ℝ) ≤ evalXY Q q.1 q.2 := by rw [hdef] at hqK; exact hqK.2
  refine ⟨q,hq, le_antisymm ?_ hqle⟩
  by_contra! hqpos
  let W : Set (ℝ × ℝ) := {z | 0 < evalXY Q z.1 z.2}
  have hW : IsOpen W := isOpen_lt continuous_const (evalXY_cont Q)
  have hWK : regCurve F ∩ W ⊆ K := by
    intro z hz
    rw [hdef]
    exact ⟨hz.1.1, (show 0 < evalXY Q z.1 z.2 from hz.2).le⟩
  obtain ⟨r,hr,hrq⟩ := left_of_reg_neighborhood (regCurve_locallyGraph F) (hsub hqK) hW hqpos hWK
  rw [← connectedComponentIn_eq hq] at hr
  exact (not_le_of_gt hrq) (hmin hr)

theorem regular_components_bound (F : XYPolynomial) (hir : Irreducible F)
    (hder : pderiv 1 F ≠ 0) (P : Finset (ℝ × ℝ))
    (hP : ∀ p ∈ P, p ∈ regCurve F) :
    (P.image (connectedComponentIn (regCurve F))).card ≤
      F.totalDegree * (4 * F.totalDegree + 2) := by
  classical
  let S := regCurve F
  let T := (pderiv 1 F)^2
  let d := 2*F.totalDegree
  have hT : T.totalDegree ≤ d := by
    apply (totalDegree_pow _ _).trans
    dsimp [d]
    have := (pderiv_degree_drop F 1 hder).le
    omega
  have hnodiv : ¬ F ∣ T := by
    intro h
    have h' : F ∣ pderiv 1 F := by
      have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hir
      rw [show T = pderiv 1 F * pderiv 1 F by simp [T, sq]] at h
      exact (hp.dvd_mul.mp h).elim id id
    exact (not_le_of_gt (pderiv_degree_drop F 1 hder))
      (totalDegree_le_of_dvd_of_isDomain h' hder)
  obtain ⟨b,hb,hbP⟩ := exists_below_finset P
    (fun z => evalXY T z.1 z.2 / evalXY (radialPenalty d) z.1 z.2) (fun z hz => by
      apply div_pos _ (radialPenalty_pos d z)
      change 0 < eval ![z.1,z.2] ((pderiv 1 F)^2)
      rw [map_pow]
      exact sq_pos_of_ne_zero (hP z hz).2)
  let R := radialPenalty d
  have hε : ∃ ε : ℝ, 0 < ε ∧ ε ≤ b ∧ ¬ F ∣ T - C ε * R := by
    by_cases h₁ : F ∣ T - C b * R
    · refine ⟨b/2, by linarith, by linarith, ?_⟩
      intro h₂
      apply hnodiv
      have hmul : F ∣ C (2 : ℝ) * (T - C (b/2) * R) := dvd_mul_of_dvd_right h₂ _
      have heq : C (2 : ℝ) * (T - C (b/2) * R) - (T - C b * R) = T := by
        have he : (C (2 : ℝ) : XYPolynomial) * C (b/2) = C b := by rw [← map_mul]; congr 1; ring
        rw [mul_sub, ← mul_assoc, he, map_ofNat]
        ring
      exact heq ▸ dvd_sub hmul h₁
    · exact ⟨b,hb,le_rfl,h₁⟩
  obtain ⟨ε,hεp,hεb,hFdiv⟩ := hε
  let Q := T - C ε * R
  let K : Set (ℝ × ℝ) := {z | evalXY F z.1 z.2 = 0 ∧ 0 ≤ evalXY Q z.1 z.2}
  have hK : IsCompact K := (compact_poly_superlevel T d hT hεp le_rfl).inter_left
    (isClosed_eq (evalXY_cont _) continuous_const)
  have hKreg : K ⊆ S := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    intro h
    have hzq := hz.2
    change 0 ≤ eval ![z.1,z.2] (T - C ε * R) at hzq
    simp only [T, map_sub, map_mul, map_pow, eval_C, show eval ![z.1,z.2] (pderiv 1 F) = 0 from h,
      zero_pow two_ne_zero, zero_sub] at hzq
    exact (not_le_of_gt (mul_pos hεp (radialPenalty_pos d z))) (neg_nonneg.mp hzq)
  have hPK (p : ℝ × ℝ) (hp : p ∈ P) : p ∈ K := by
    refine ⟨(hP p hp).1, ?_⟩
    have hh := (lt_div_iff₀ (radialPenalty_pos d p)).mp (hεb.trans_lt (hbP p hp))
    change 0 ≤ eval ![p.1,p.2] (T - C ε * R)
    rw [map_sub, map_mul, eval_C, sub_nonneg]
    change ε * evalXY (radialPenalty d) p.1 p.2 ≤ evalXY T p.1 p.2
    exact hh.le
  let W := P.image (connectedComponentIn S)
  have hrep (u : W) : ∃ p ∈ P, connectedComponentIn S p = u.val :=
    Finset.mem_image.mp u.property
  let f (u : W) := (hrep u).choose
  have hf (u : W) : f u ∈ P ∧ connectedComponentIn S (f u) = u.val :=
    (hrep u).choose_spec
  have hcrit (u : W) := reg_component_min_boundary F Q (f u) K rfl hK
    (hPK _ (hf u).1) hKreg
  let φ (u : W) := (hcrit u).choose
  have hφ (u : W) := (hcrit u).choose_spec
  have hcomp (u : W) : φ u ∈ connectedComponentIn S (f u) :=
    connectedComponentIn_mono _ hKreg (hφ u).1
  have hinj : Function.Injective φ := by
    intro x y h
    apply Subtype.ext
    rw [← (hf x).2, ← (hf y).2, connectedComponentIn_eq (hcomp x),
      connectedComponentIn_eq (hcomp y), h]
  let V := W.attach.image φ
  have hV₁ (z : ℝ × ℝ) (hz : z ∈ V) : evalXY F z.1 z.2 = 0 := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hz
    exact (hKreg (connectedComponentIn_subset _ _ (hφ u).1)).1
  have hV₂ (z : ℝ × ℝ) (hz : z ∈ V) : evalXY Q z.1 z.2 = 0 := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hz
    exact (hφ u).2
  have hab := common_zeros_irreducible V F Q hir hFdiv hV₁ hV₂
  rw [show V.card = W.card by rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]] at hab
  refine hab.trans (Nat.mul_le_mul_left _ ?_)
  dsimp [Q]
  rw [sub_eq_add_neg]
  apply (totalDegree_add _ _).trans
  apply max_le (hT.trans (by dsimp [d]; omega))
  rw [totalDegree_neg]
  have hh := (totalDegree_mul (C ε) R).trans
    (by simpa [R] using radialPenalty_degree d : _ ≤ 2*(d+1))
  exact hh.trans (by dsimp [d]; omega)

end OMA.UnitArea1086

namespace VCDimAllNProof

noncomputable section

open scoped Classical

/- ## Section 1: Self-Contained Combinatorial Borsuk-Ulam via Ky Fan Parity -/

section BorsukUlam

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private def posSign (t : ℕ) (x : ℤ) : Prop :=
  if Even t then 0 < x else x < 0

private def IsPosAlt (r : ℕ) (S : Finset ℤ) : Prop :=
  S.card = r ∧ ∀ x ∈ S, posSign (S.filter (fun y => y.natAbs < x.natAbs)).card x

private def IsNegAlt (r : ℕ) (S : Finset ℤ) : Prop :=
  IsPosAlt r (S.image (fun x => -x))

private lemma neg_inj_int : Function.Injective (fun x : ℤ => -x) := neg_injective

private lemma isNegAlt_iff (r : ℕ) (S : Finset ℤ) :
    IsNegAlt r S ↔
      S.card = r ∧ ∀ x ∈ S, posSign ((S.filter (fun y => y.natAbs < x.natAbs)).card + 1) x := by
  unfold IsNegAlt IsPosAlt
  rw [Finset.card_image_of_injective _ neg_inj_int]
  have hfilt_eq : ∀ x : ℤ,
      ((S.image (fun y => -y)).filter (fun y => y.natAbs < (-x).natAbs)).card =
      (S.filter (fun y => y.natAbs < x.natAbs)).card := by
    intro x
    have heq : (S.image (fun y => -y)).filter (fun y => y.natAbs < (-x).natAbs) =
        (S.filter (fun y => y.natAbs < x.natAbs)).image (fun y => -y) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image, Int.natAbs_neg]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hlt⟩
        exact ⟨y, ⟨hy, by simpa using hlt⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hlt⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, by simpa using hlt⟩
    rw [heq, Finset.card_image_of_injective _ neg_inj_int]
  constructor
  · rintro ⟨hcard, h⟩
    refine ⟨hcard, fun x hx => ?_⟩
    have hx' := h (-x) (Finset.mem_image_of_mem _ hx)
    rw [hfilt_eq x] at hx'
    unfold posSign at hx' ⊢
    by_cases hev : Even (S.filter (fun y => y.natAbs < x.natAbs)).card
    · have hodd : ¬ Even ((S.filter (fun y => y.natAbs < x.natAbs)).card + 1) := by
        rw [Nat.even_add_one]; exact not_not.mpr hev
      rw [if_pos hev] at hx'
      rw [if_neg hodd]
      omega
    · have hev' : Even ((S.filter (fun y => y.natAbs < x.natAbs)).card + 1) := by
        rw [Nat.even_add_one]; exact hev
      rw [if_neg hev] at hx'
      rw [if_pos hev']
      omega
  · rintro ⟨hcard, h⟩
    refine ⟨hcard, fun z hz => ?_⟩
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    have hx' := h x hx
    rw [hfilt_eq x]
    unfold posSign at hx' ⊢
    by_cases hev : Even (S.filter (fun y => y.natAbs < x.natAbs)).card
    · have hodd : ¬ Even ((S.filter (fun y => y.natAbs < x.natAbs)).card + 1) := by
        rw [Nat.even_add_one]; exact not_not.mpr hev
      rw [if_neg hodd] at hx'
      rw [if_pos hev]
      omega
    · have hev' : Even ((S.filter (fun y => y.natAbs < x.natAbs)).card + 1) := by
        rw [Nat.even_add_one]; exact hev
      rw [if_pos hev'] at hx'
      rw [if_neg hev]
      omega

private lemma natAbs_inj_of_nocomp {S : Finset ℤ}
    (hnocomp : ∀ x ∈ S, -x ∉ S) {x y : ℤ} (hx : x ∈ S) (hy : y ∈ S)
    (habs : x.natAbs = y.natAbs) : x = y := by
  rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
  · exact h
  · exfalso
    exact hnocomp y hy (h ▸ hx)

private lemma kyFan_finset_parity : ∀ (k : ℕ) (S : Finset ℤ),
    S.card = k + 1 →
    (∀ x ∈ S, x ≠ 0) →
    (∀ x ∈ S, -x ∉ S) →
    (∑ x ∈ S, (if IsPosAlt k (S.erase x) then (1 : ZMod 2) else 0)) =
      (if IsPosAlt (k + 1) S ∨ IsNegAlt (k + 1) S then 1 else 0)
  | 0, S, hcard, hnz, _ => by
    rcases Finset.card_eq_one.mp hcard with ⟨m, rfl⟩
    have hm : m ≠ 0 := hnz m (Finset.mem_singleton_self m)
    have h0 : IsPosAlt 0 (({m} : Finset ℤ).erase m) := by simp [IsPosAlt]
    have h1 : IsPosAlt 1 {m} ∨ IsNegAlt 1 {m} := by
      rw [isNegAlt_iff]
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · right
        refine ⟨Finset.card_singleton m, fun x hx => ?_⟩
        rcases Finset.mem_singleton.mp hx with rfl
        have hfilt : (({x} : Finset ℤ).filter (fun y => y.natAbs < x.natAbs)).card = 0 := by simp
        rw [hfilt]; simp [posSign, hlt]
      · left
        refine ⟨Finset.card_singleton m, fun x hx => ?_⟩
        rcases Finset.mem_singleton.mp hx with rfl
        have hfilt : (({x} : Finset ℤ).filter (fun y => y.natAbs < x.natAbs)).card = 0 := by simp
        rw [hfilt]; simp [posSign, hgt]
    rw [Finset.sum_singleton, if_pos h0, if_pos h1]
  | k + 1, S, hcard, hnz, hnocomp => by
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hmS, hm_max⟩ := Finset.exists_max_image S Int.natAbs hne
    let T := S.erase m
    have hTcard : T.card = k + 1 := by rw [Finset.card_erase_of_mem hmS, hcard]; omega
    have hTnz : ∀ x ∈ T, x ≠ 0 := fun x hx => hnz x (Finset.mem_of_mem_erase hx)
    have hTnocomp : ∀ x ∈ T, -x ∉ T := fun x hx hneg =>
      hnocomp x (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hneg)
    have hlt_m : ∀ y ∈ T, y.natAbs < m.natAbs := by
      intro y hy
      have hyS := Finset.mem_of_mem_erase hy
      have hne_ym := Finset.ne_of_mem_erase hy
      exact lt_of_le_of_ne (hm_max y hyS) (fun heq => hne_ym (natAbs_inj_of_nocomp hnocomp hyS hmS heq))
    have hfilt_T_eq : ∀ y ∈ T,
        S.filter (fun z => z.natAbs < y.natAbs) = T.filter (fun z => z.natAbs < y.natAbs) := by
      intro y hy
      ext z
      simp only [Finset.mem_filter, T, Finset.mem_erase]
      constructor
      · rintro ⟨hzS, hlt⟩
        exact ⟨⟨by rintro rfl; have := hlt_m y hy; omega, hzS⟩, hlt⟩
      · rintro ⟨⟨_, hzS⟩, hlt⟩
        exact ⟨hzS, hlt⟩
    have hfilt_m : S.filter (fun z => z.natAbs < m.natAbs) = T := by
      ext z
      simp only [Finset.mem_filter, T, Finset.mem_erase]
      constructor
      · rintro ⟨hzS, hlt⟩; exact ⟨by rintro rfl; omega, hzS⟩
      · rintro ⟨hzm, hzS⟩; exact ⟨hzS, hlt_m z (Finset.mem_erase.mpr ⟨hzm, hzS⟩)⟩
    have hPos_iff : IsPosAlt (k + 2) S ↔ IsPosAlt (k + 1) T ∧ posSign (k + 1) m := by
      constructor
      · rintro ⟨_, hS⟩
        refine ⟨⟨hTcard, fun y hy => ?_⟩, ?_⟩
        · rw [← hfilt_T_eq y hy]; exact hS y (Finset.mem_of_mem_erase hy)
        · have hm' := hS m hmS; rwa [hfilt_m, hTcard] at hm'
      · rintro ⟨⟨_, hT⟩, hm'⟩
        refine ⟨hcard, fun y hy => ?_⟩
        by_cases hym : y = m
        · subst hym; rwa [hfilt_m, hTcard]
        · have hyT : y ∈ T := Finset.mem_erase.mpr ⟨hym, hy⟩
          rw [hfilt_T_eq y hyT]; exact hT y hyT
    have hNeg_iff : IsNegAlt (k + 2) S ↔ IsNegAlt (k + 1) T ∧ posSign k m := by
      rw [isNegAlt_iff, isNegAlt_iff]
      have hpar : posSign (k + 2) m ↔ posSign k m := by
        unfold posSign
        have : Even (k + 2) ↔ Even k := by rw [Nat.even_add]; simp
        simp [this]
      constructor
      · rintro ⟨_, hS⟩
        refine ⟨⟨hTcard, fun y hy => ?_⟩, ?_⟩
        · rw [← hfilt_T_eq y hy]; exact hS y (Finset.mem_of_mem_erase hy)
        · have hm' := hS m hmS; rw [hfilt_m, hTcard] at hm'; exact hpar.mp hm'
      · rintro ⟨⟨_, hT⟩, hm'⟩
        refine ⟨hcard, fun y hy => ?_⟩
        by_cases hym : y = m
        · subst hym; rw [hfilt_m, hTcard]; exact hpar.mpr hm'
        · have hyT : y ∈ T := Finset.mem_erase.mpr ⟨hym, hy⟩
          rw [hfilt_T_eq y hyT]; exact hT y hyT
    have hErase_iff : ∀ x ∈ T,
        IsPosAlt (k + 1) (S.erase x) ↔ IsPosAlt k (T.erase x) ∧ posSign k m := by
      intro x hxT
      have hxS := Finset.mem_of_mem_erase hxT
      have hxm := Finset.ne_of_mem_erase hxT
      have hSx_card : (S.erase x).card = k + 1 := by rw [Finset.card_erase_of_mem hxS, hcard]; omega
      have hTx_card : (T.erase x).card = k := by rw [Finset.card_erase_of_mem hxT, hTcard]; omega
      have hmSx : m ∈ S.erase x := Finset.mem_erase.mpr ⟨hxm.symm, hmS⟩
      have hfilt_m_x : (S.erase x).filter (fun z => z.natAbs < m.natAbs) = T.erase x := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, T]
        constructor
        · rintro ⟨⟨hzx, hzS⟩, hlt⟩; exact ⟨hzx, by rintro rfl; omega, hzS⟩
        · rintro ⟨hzx, hzm, hzS⟩; exact ⟨⟨hzx, hzS⟩, hlt_m z (Finset.mem_erase.mpr ⟨hzm, hzS⟩)⟩
      have hfilt_y_x : ∀ y ∈ T.erase x,
          (S.erase x).filter (fun z => z.natAbs < y.natAbs) =
          (T.erase x).filter (fun z => z.natAbs < y.natAbs) := by
        intro y hy
        have hyT := Finset.mem_of_mem_erase hy
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, T]
        constructor
        · rintro ⟨⟨hzx, hzS⟩, hlt⟩
          exact ⟨⟨hzx, by rintro rfl; have := hlt_m y hyT; omega, hzS⟩, hlt⟩
        · rintro ⟨⟨hzx, _, hzS⟩, hlt⟩; exact ⟨⟨hzx, hzS⟩, hlt⟩
      constructor
      · rintro ⟨_, hSx⟩
        refine ⟨⟨hTx_card, fun y hy => ?_⟩, ?_⟩
        · rw [← hfilt_y_x y hy]
          exact hSx y (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hy,
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)⟩)
        · have hm' := hSx m hmSx; rwa [hfilt_m_x, hTx_card] at hm'
      · rintro ⟨⟨_, hTx⟩, hm'⟩
        refine ⟨hSx_card, fun y hy => ?_⟩
        by_cases hym : y = m
        · subst hym; rwa [hfilt_m_x, hTx_card]
        · have hyTx : y ∈ T.erase x := Finset.mem_erase.mpr
            ⟨Finset.ne_of_mem_erase hy, Finset.mem_erase.mpr ⟨hym, Finset.mem_of_mem_erase hy⟩⟩
          rw [hfilt_y_x y hyTx]; exact hTx y hyTx
    have hsum_split :
        (∑ x ∈ S, (if IsPosAlt (k + 1) (S.erase x) then (1 : ZMod 2) else 0)) =
        (if IsPosAlt (k + 1) T then (1 : ZMod 2) else 0) +
        ∑ x ∈ T, (if IsPosAlt (k + 1) (S.erase x) then (1 : ZMod 2) else 0) :=
      (Finset.add_sum_erase S
        (fun x => if IsPosAlt (k + 1) (S.erase x) then (1 : ZMod 2) else 0) hmS).symm
    have hm_nz : m ≠ 0 := hnz m hmS
    have hpos_xor : posSign (k + 1) m ↔ ¬ posSign k m := by
      unfold posSign
      have hev : Even (k + 1) ↔ ¬ Even k := Nat.even_add_one
      by_cases h : Even k <;> simp [h, hev] <;> omega
    have hdisj_T : ¬ (IsPosAlt (k + 1) T ∧ IsNegAlt (k + 1) T) := by
      rintro ⟨hP, hN⟩
      rw [isNegAlt_iff] at hN
      obtain ⟨y, hyT⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
      have hp1 := hP.2 y hyT
      have hp2 := hN.2 y hyT
      unfold posSign at hp1 hp2
      by_cases hev : Even (T.filter (fun z => z.natAbs < y.natAbs)).card
      · have hodd : ¬ Even ((T.filter (fun z => z.natAbs < y.natAbs)).card + 1) := by
          rw [Nat.even_add_one]; exact not_not.mpr hev
        rw [if_pos hev] at hp1; rw [if_neg hodd] at hp2; omega
      · have hev' : Even ((T.filter (fun z => z.natAbs < y.natAbs)).card + 1) := by
          rw [Nat.even_add_one]; exact hev
        rw [if_neg hev] at hp1; rw [if_pos hev'] at hp2; omega
    rw [hsum_split, hPos_iff, hNeg_iff]
    by_cases hmk : posSign k m
    · have hmk1 : ¬ posSign (k + 1) m := fun h => hpos_xor.mp h hmk
      have hTsum : (∑ x ∈ T, (if IsPosAlt (k + 1) (S.erase x) then (1 : ZMod 2) else 0)) =
          ∑ x ∈ T, (if IsPosAlt k (T.erase x) then (1 : ZMod 2) else 0) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp [hErase_iff x hx, hmk]
      rw [hTsum, kyFan_finset_parity k T hTcard hTnz hTnocomp]
      by_cases hPT : IsPosAlt (k + 1) T
      · have hNT : ¬ IsNegAlt (k + 1) T := fun h => hdisj_T ⟨hPT, h⟩
        simp [hPT, hNT, hmk, hmk1, zmod2_add_self]
      · by_cases hNT : IsNegAlt (k + 1) T <;> simp [hPT, hNT, hmk, hmk1]
    · have hmk1 : posSign (k + 1) m := hpos_xor.mpr hmk
      have hTsum : (∑ x ∈ T, (if IsPosAlt (k + 1) (S.erase x) then (1 : ZMod 2) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        simp [hErase_iff x hx, hmk]
      rw [hTsum, add_zero]
      simp [hmk, hmk1]

private lemma kyFan_simplex_parity {k : ℕ} (f : Fin (k + 1) → ℤ)
    (hnz : ∀ i, f i ≠ 0) (hnocomp : ∀ i j, f i + f j ≠ 0) :
    (∑ r : Fin (k + 1),
      (if IsPosAlt k ((Finset.univ.erase r).image f) then (1 : ZMod 2) else 0)) =
      (if IsPosAlt (k + 1) (Finset.univ.image f) ∨ IsNegAlt (k + 1) (Finset.univ.image f)
       then 1 else 0) := by
  let S := Finset.univ.image f
  have hSnz : ∀ x ∈ S, x ≠ 0 := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hnz i
  have hSnocomp : ∀ x ∈ S, -x ∉ S := by
    intro x hx hnx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hnx with ⟨j, _, hj⟩
    exact hnocomp i j (by omega)
  by_cases hinj : Function.Injective f
  · have hScard : S.card = k + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hsum :
        (∑ r : Fin (k + 1),
          (if IsPosAlt k ((Finset.univ.erase r).image f) then (1 : ZMod 2) else 0)) =
        ∑ x ∈ S, (if IsPosAlt k (S.erase x) then (1 : ZMod 2) else 0) := by
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      refine Finset.sum_congr rfl fun r _ => ?_
      have heq : (Finset.univ.erase r).image f = S.erase (f r) := by
        ext y
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and, S]
        constructor
        · rintro ⟨i, hir, rfl⟩; exact ⟨fun h => hir (hinj h), ⟨i, rfl⟩⟩
        · rintro ⟨hy, ⟨i, rfl⟩⟩; exact ⟨i, fun h => hy (congr_arg f h), rfl⟩
      rw [heq]
    rw [hsum]
    exact kyFan_finset_parity k S hScard hSnz hSnocomp
  · have hScard_lt : S.card < k + 1 := by
      by_contra hge
      have hle : S.card ≤ k + 1 := Finset.card_image_le.trans (by simp)
      have heq : S.card = (Finset.univ : Finset (Fin (k + 1))).card := by simp; omega
      have hbij : Set.InjOn f (Finset.univ : Finset (Fin (k + 1))) :=
        Finset.injOn_of_card_image_eq heq
      exact hinj (fun a b h => hbij (Finset.mem_univ a) (Finset.mem_univ b) h)
    have hRHS : ¬ (IsPosAlt (k + 1) S ∨ IsNegAlt (k + 1) S) := by
      rintro (h | h)
      · exact absurd h.1 (by omega)
      · rw [isNegAlt_iff] at h; exact absurd h.1 (by omega)
    rw [if_neg hRHS]
    by_cases hSk : S.card < k
    · refine Finset.sum_eq_zero fun r _ => ?_
      rw [if_neg]
      intro hPA
      have hle : ((Finset.univ.erase r).image f).card ≤ S.card :=
        Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset _ _))
      have := hPA.1; omega
    · have hScard : S.card = k := by omega
      have hnotinj : ∃ i j : Fin (k + 1), i ≠ j ∧ f i = f j := by
        unfold Function.Injective at hinj; push Not at hinj
        rcases hinj with ⟨i, j, hij, hne⟩; exact ⟨i, j, hne, hij⟩
      rcases hnotinj with ⟨i₁, i₂, hi12, hfi⟩
      have huniq : ∀ r : Fin (k + 1), r ≠ i₁ → r ≠ i₂ →
          ((Finset.univ.erase r).image f).card < k := by
        intro r hr1 hr2
        have hfr_not : f r ∉ (Finset.univ.erase r).image f := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨j, hj, hfj⟩
          have hjr : j ≠ r := Finset.ne_of_mem_erase hj
          have hsub : S ⊆ ((Finset.univ.erase i₁).erase r).image f := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
            by_cases ht1 : t = i₁
            · subst ht1
              exact Finset.mem_image.mpr ⟨i₂, Finset.mem_erase.mpr
                ⟨hr2.symm, Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ _⟩⟩, hfi.symm⟩
            · by_cases htr : t = r
              · subst htr
                by_cases hj1 : j = i₁
                · subst hj1
                  exact Finset.mem_image.mpr ⟨i₂, Finset.mem_erase.mpr
                    ⟨hr2.symm, Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ _⟩⟩, hfi.symm.trans hfj⟩
                · exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr
                    ⟨hjr, Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ _⟩⟩, hfj⟩
              · exact Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr
                  ⟨htr, Finset.mem_erase.mpr ⟨ht1, Finset.mem_univ _⟩⟩, rfl⟩
          have hcard_le : S.card ≤ ((Finset.univ.erase i₁).erase r).card :=
            (Finset.card_le_card hsub).trans Finset.card_image_le
          have hr_in : r ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hr1, Finset.mem_univ _⟩
          rw [Finset.card_erase_of_mem hr_in, Finset.card_erase_of_mem (Finset.mem_univ i₁),
            Finset.card_univ, Fintype.card_fin] at hcard_le
          omega
        have hss : (Finset.univ.erase r).image f ⊂ S :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.image_subset_image (Finset.erase_subset _ _),
            fun heq => hfr_not (heq ▸ Finset.mem_image_of_mem f (Finset.mem_univ r))⟩
        have := Finset.card_lt_card hss; omega
      have himg1 : (Finset.univ.erase i₁).image f = S := by
        apply Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset _ _))
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
        by_cases ht : t = i₁
        · subst ht
          exact Finset.mem_image.mpr ⟨i₂, Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ _⟩, hfi.symm⟩
        · exact Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨ht, Finset.mem_univ _⟩, rfl⟩
      have himg2 : (Finset.univ.erase i₂).image f = S := by
        apply Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset _ _))
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
        by_cases ht : t = i₂
        · subst ht
          exact Finset.mem_image.mpr ⟨i₁, Finset.mem_erase.mpr ⟨hi12, Finset.mem_univ _⟩, hfi⟩
        · exact Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨ht, Finset.mem_univ _⟩, rfl⟩
      let term : Fin (k + 1) → ZMod 2 :=
        fun r => if IsPosAlt k ((Finset.univ.erase r).image f) then (1 : ZMod 2) else 0
      have hsum_pair : ∑ r : Fin (k + 1), term r = term i₁ + term i₂ := by
        rw [← Finset.sum_pair hi12]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        simp only [term]
        rw [if_neg]
        intro hPA
        have := huniq r hr.1 hr.2; have := hPA.1; omega
      change ∑ r : Fin (k + 1), term r = 0
      rw [hsum_pair]
      simp only [term, himg1, himg2, zmod2_add_self]

private structure CubeSimplex (k N : ℕ) where
  a : Fin (k + 1)
  v : Fin (k + 1) → Fin (N + 1)
  s : Fin (k + 1) → Bool
  pi : Fin k → Fin (k + 1)
  hv_a : (v a).val = N
  hv_lt : ∀ i, i ≠ a → (v i).val < N
  hpi_inj : Function.Injective pi
  hpi_ne : ∀ j, pi j ≠ a

private def CubeSimplex.toRaw {k N : ℕ} (σ : CubeSimplex k N) :=
  (σ.a, σ.v, σ.s, σ.pi)

private lemma CubeSimplex.toRaw_inj {k N : ℕ} : Function.Injective (@CubeSimplex.toRaw k N) := by
  rintro ⟨a1, v1, s1, pi1, _, _, _, _⟩ ⟨a2, v2, s2, pi2, _, _, _, _⟩ h
  simp only [CubeSimplex.toRaw, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

private instance (k N : ℕ) : Fintype (CubeSimplex k N) := by
  haveI : Finite (CubeSimplex k N) := Finite.of_injective CubeSimplex.toRaw CubeSimplex.toRaw_inj
  exact Fintype.ofFinite (CubeSimplex k N)

private lemma CubeSimplex.ext_raw {k N : ℕ} {σ₁ σ₂ : CubeSimplex k N}
    (ha : σ₁.a = σ₂.a) (hv : σ₁.v = σ₂.v) (hs : σ₁.s = σ₂.s) (hpi : σ₁.pi = σ₂.pi) :
    σ₁ = σ₂ :=
  CubeSimplex.toRaw_inj (by simp [CubeSimplex.toRaw, ha, hv, hs, hpi])

private def boolSign (b : Bool) : ℤ := if b then 1 else -1

private lemma boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by cases b <;> rfl

private def vert {k N : ℕ} (σ : CubeSimplex k N) (j : Fin (k + 1)) (i : Fin (k + 1)) : ℤ :=
  boolSign (σ.s i) * ((σ.v i).val + if ∃ t : Fin k, t.val < j.val ∧ σ.pi t = i then 1 else 0)

private def CubeSimplex.neg {k N : ℕ} (σ : CubeSimplex k N) : CubeSimplex k N where
  a := σ.a
  v := σ.v
  s := fun i => !σ.s i
  pi := σ.pi
  hv_a := σ.hv_a
  hv_lt := σ.hv_lt
  hpi_inj := σ.hpi_inj
  hpi_ne := σ.hpi_ne

private lemma CubeSimplex.neg_involutive {k N : ℕ} (σ : CubeSimplex k N) : σ.neg.neg = σ :=
  CubeSimplex.ext_raw rfl rfl (by funext i; simp [CubeSimplex.neg]) rfl

private lemma vert_neg {k N : ℕ} (σ : CubeSimplex k N) (j : Fin (k + 1)) :
    vert σ.neg j = -vert σ j := by
  funext i; simp only [vert, CubeSimplex.neg, Pi.neg_apply, boolSign_not, neg_mul]
  rfl

private lemma vert_abs_le {k N : ℕ} (σ : CubeSimplex k N) (j i : Fin (k + 1)) :
    |vert σ j i| ≤ N := by
  unfold vert
  have hs : |boolSign (σ.s i)| = 1 := by cases σ.s i <;> simp [boolSign]
  rw [abs_mul, hs, one_mul]
  by_cases hi : i = σ.a
  · subst hi
    have hno : ¬ ∃ t : Fin k, t.val < j.val ∧ σ.pi t = σ.a := by
      rintro ⟨t, _, ht⟩; exact σ.hpi_ne t ht
    rw [if_neg hno, add_zero, σ.hv_a]; simp
  · have hlt := σ.hv_lt i hi
    split_ifs <;> rw [abs_of_nonneg (by omega)] <;> omega

private lemma vert_abs_a {k N : ℕ} (σ : CubeSimplex k N) (j : Fin (k + 1)) :
    |vert σ j σ.a| = N := by
  unfold vert
  have hs : |boolSign (σ.s σ.a)| = 1 := by cases σ.s σ.a <;> simp [boolSign]
  have hno : ¬ ∃ t : Fin k, t.val < j.val ∧ σ.pi t = σ.a := by
    rintro ⟨t, _, ht⟩; exact σ.hpi_ne t ht
  rw [abs_mul, hs, one_mul, if_neg hno, add_zero, σ.hv_a]; simp

private lemma vert_diff_le_one {k N : ℕ} (σ : CubeSimplex k N) (j₁ j₂ i : Fin (k + 1)) :
    |vert σ j₁ i - vert σ j₂ i| ≤ 1 := by
  unfold vert
  rw [← mul_sub]
  have hs : |boolSign (σ.s i)| = 1 := by cases σ.s i <;> simp [boolSign]
  rw [abs_mul, hs, one_mul]
  split_ifs <;> simp

private abbrev UpperSimplex (k N : ℕ) :=
  {σ : CubeSimplex (k + 1) N // σ.s (Fin.last (k + 1)) = true}

private abbrev FacePair (k N : ℕ) := UpperSimplex k N × Fin (k + 2)

private def isEquator {k N : ℕ} (p : FacePair k N) : Prop :=
  p.2 = Fin.last (k + 1) ∧
  p.1.1.pi (Fin.last k) = Fin.last (k + 1) ∧
  (p.1.1.v (Fin.last (k + 1))).val = 0

private def pairSwapMid {k N : ℕ} (σ : UpperSimplex k N) (r : Fin (k + 2))
    (hr0 : 0 < r.val) (hrk : r.val < k + 1) : FacePair k N :=
  let t1 : Fin (k + 1) := ⟨r.val - 1, by omega⟩
  let t2 : Fin (k + 1) := ⟨r.val, hrk⟩
  let e := Equiv.swap t1 t2
  (⟨{ a := σ.1.a
      v := σ.1.v
      s := σ.1.s
      pi := σ.1.pi ∘ e
      hv_a := σ.1.hv_a
      hv_lt := σ.1.hv_lt
      hpi_inj := σ.1.hpi_inj.comp e.injective
      hpi_ne := fun j => σ.1.hpi_ne (e j) }, σ.2⟩, r)

private def pairZeroStep {k N : ℕ} (σ : UpperSimplex k N)
    (hvb : (σ.1.v (σ.1.pi 0)).val + 1 < N) : FacePair k N :=
  let b := σ.1.pi 0
  let v' : Fin (k + 2) → Fin (N + 1) := fun i =>
    if i = b then ⟨(σ.1.v b).val + 1, by dsimp [b]; omega⟩ else σ.1.v i
  let pi' : Fin (k + 1) → Fin (k + 2) := fun t =>
    if ht : t.val + 1 < k + 1 then σ.1.pi ⟨t.val + 1, ht⟩ else b
  (⟨{ a := σ.1.a
      v := v'
      s := σ.1.s
      pi := pi'
      hv_a := by
        have hba : σ.1.a ≠ b := (σ.1.hpi_ne 0).symm
        simp [v', hba, σ.1.hv_a]
      hv_lt := by
        intro i hi
        by_cases hib : i = b
        · rw [hib]; simpa [v', b] using hvb
        · simp [v', hib, σ.1.hv_lt i hi]
      hpi_inj := by
        intro t1 t2 h
        simp only [pi'] at h
        split_ifs at h with h1 h2 h2
        · have := σ.1.hpi_inj h; ext; have := congr_arg Fin.val this; dsimp at this; omega
        · have := σ.1.hpi_inj h; have := congr_arg Fin.val this; dsimp at this; omega
        · have := σ.1.hpi_inj h.symm; have := congr_arg Fin.val this; dsimp at this; omega
        · ext; omega
      hpi_ne := by
        intro t; simp only [pi']
        split_ifs with ht
        · exact σ.1.hpi_ne _
        · exact σ.1.hpi_ne 0 }, σ.2⟩, Fin.last (k + 1))

private def pairZeroCorner {k N : ℕ} (hN : 1 ≤ N) (σ : UpperSimplex k N)
    (hvb : (σ.1.v (σ.1.pi 0)).val + 1 = N) : FacePair k N :=
  let b := σ.1.pi 0
  let a0 := σ.1.a
  let v' : Fin (k + 2) → Fin (N + 1) := fun i =>
    if i = b then ⟨N, by omega⟩
    else if i = a0 then ⟨N - 1, by omega⟩
    else σ.1.v i
  let pi' : Fin (k + 1) → Fin (k + 2) := fun t =>
    if t.val = 0 then a0 else σ.1.pi t
  (⟨{ a := b
      v := v'
      s := σ.1.s
      pi := pi'
      hv_a := by simp [v']
      hv_lt := by
        intro i hi
        by_cases hia : i = a0
        · subst hia; simp [v', hi]; omega
        · simp [v', hi, hia, σ.1.hv_lt i hia]
      hpi_inj := by
        intro t1 t2 h
        simp only [pi'] at h
        split_ifs at h with h1 h2 h2
        · ext; omega
        · exact absurd h.symm (σ.1.hpi_ne t2)
        · exact absurd h (σ.1.hpi_ne t1)
        · exact σ.1.hpi_inj h
      hpi_ne := by
        intro t; simp only [pi']
        split_ifs with ht
        · exact (σ.1.hpi_ne 0).symm
        · intro heq
          have := σ.1.hpi_inj heq
          have := congr_arg Fin.val this; dsimp at this; omega }, σ.2⟩, 0)

private def pairLastStep {k N : ℕ} (σ : UpperSimplex k N)
    (hvb : 0 < (σ.1.v (σ.1.pi (Fin.last k))).val) : FacePair k N :=
  let b := σ.1.pi (Fin.last k)
  let v' : Fin (k + 2) → Fin (N + 1) := fun i =>
    if i = b then ⟨(σ.1.v b).val - 1, by have := (σ.1.v b).isLt; omega⟩ else σ.1.v i
  let pi' : Fin (k + 1) → Fin (k + 2) := fun t =>
    if ht : t.val = 0 then b else σ.1.pi ⟨t.val - 1, by omega⟩
  (⟨{ a := σ.1.a
      v := v'
      s := σ.1.s
      pi := pi'
      hv_a := by
        have hba : σ.1.a ≠ b := (σ.1.hpi_ne (Fin.last k)).symm
        simp [v', hba, σ.1.hv_a]
      hv_lt := by
        intro i hi
        by_cases hib : i = b
        · subst hib
          have hlt := σ.1.hv_lt b (σ.1.hpi_ne (Fin.last k))
          simp [v']; omega
        · simp [v', hib, σ.1.hv_lt i hi]
      hpi_inj := by
        intro t1 t2 h
        simp only [pi'] at h
        split_ifs at h with h1 h2 h2
        · ext; omega
        · have := σ.1.hpi_inj h.symm
          have := congr_arg Fin.val this; dsimp [Fin.last] at this; omega
        · have := σ.1.hpi_inj h
          have := congr_arg Fin.val this; dsimp [Fin.last] at this; omega
        · have := σ.1.hpi_inj h; ext; have := congr_arg Fin.val this; dsimp at this; omega
      hpi_ne := by
        intro t; simp only [pi']
        split_ifs with ht
        · exact σ.1.hpi_ne (Fin.last k)
        · exact σ.1.hpi_ne _ }, σ.2⟩, 0)

private def pairLastFlip {k N : ℕ} (σ : UpperSimplex k N)
    (hbne : σ.1.pi (Fin.last k) ≠ Fin.last (k + 1)) : FacePair k N :=
  let b := σ.1.pi (Fin.last k)
  (⟨{ a := σ.1.a
      v := σ.1.v
      s := fun i => if i = b then !σ.1.s i else σ.1.s i
      pi := σ.1.pi
      hv_a := σ.1.hv_a
      hv_lt := σ.1.hv_lt
      hpi_inj := σ.1.hpi_inj
      hpi_ne := σ.1.hpi_ne }, by simp [b, hbne.symm, σ.2]⟩, Fin.last (k + 1))

private def pairStep {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N) : FacePair k N :=
  let σ := p.1
  let r := p.2
  if hr0 : r.val = 0 then
    if hvb : (σ.1.v (σ.1.pi 0)).val + 1 < N then
      pairZeroStep σ hvb
    else
      pairZeroCorner hN σ (by have := σ.1.hv_lt (σ.1.pi 0) (σ.1.hpi_ne 0); omega)
  else if hrk : r.val < k + 1 then
    pairSwapMid σ r (by omega) hrk
  else
    if hvb : 0 < (σ.1.v (σ.1.pi (Fin.last k))).val then
      pairLastStep σ hvb
    else if hbne : σ.1.pi (Fin.last k) ≠ Fin.last (k + 1) then
      pairLastFlip σ hbne
    else
      p

private lemma pairStep_zeroStep {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N)
    (hr0 : p.2.val = 0) (hvb : (p.1.1.v (p.1.1.pi 0)).val + 1 < N) :
    pairStep hN p = pairZeroStep p.1 hvb := by
  unfold pairStep; rw [dif_pos hr0, dif_pos hvb]

private lemma pairStep_zeroCorner {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N)
    (hr0 : p.2.val = 0) (hvb : ¬ (p.1.1.v (p.1.1.pi 0)).val + 1 < N) :
    pairStep hN p = pairZeroCorner hN p.1 (by have := p.1.1.hv_lt (p.1.1.pi 0) (p.1.1.hpi_ne 0); omega) := by
  unfold pairStep; rw [dif_pos hr0, dif_neg hvb]

private lemma pairStep_swapMid {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N)
    (hr0 : p.2.val ≠ 0) (hrk : p.2.val < k + 1) :
    pairStep hN p = pairSwapMid p.1 p.2 (by omega) hrk := by
  unfold pairStep; rw [dif_neg hr0, dif_pos hrk]

private lemma pairStep_lastStep {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N)
    (hr0 : p.2.val ≠ 0) (hrk : ¬ p.2.val < k + 1)
    (hvb : 0 < (p.1.1.v (p.1.1.pi (Fin.last k))).val) :
    pairStep hN p = pairLastStep p.1 hvb := by
  unfold pairStep; rw [dif_neg hr0, dif_neg hrk, dif_pos hvb]

private lemma pairStep_lastFlip {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N)
    (hr0 : p.2.val ≠ 0) (hrk : ¬ p.2.val < k + 1)
    (hvb : ¬ 0 < (p.1.1.v (p.1.1.pi (Fin.last k))).val)
    (hbne : p.1.1.pi (Fin.last k) ≠ Fin.last (k + 1)) :
    pairStep hN p = pairLastFlip p.1 hbne := by
  unfold pairStep; rw [dif_neg hr0, dif_neg hrk, dif_neg hvb, dif_pos hbne]

private lemma pairStep_equator {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N) (hp : isEquator p) :
    pairStep hN p = p := by
  rcases hp with ⟨hr, hpi, hv⟩
  have hr0 : p.2.val ≠ 0 := by rw [hr]; simp
  have hrk : ¬ p.2.val < k + 1 := by rw [hr]; simp
  have hvb : ¬ 0 < (p.1.1.v (p.1.1.pi (Fin.last k))).val := by rw [hpi]; omega
  have hbne : ¬ p.1.1.pi (Fin.last k) ≠ Fin.last (k + 1) := not_not.mpr hpi
  unfold pairStep; rw [dif_neg hr0, dif_neg hrk, dif_neg hvb, dif_neg hbne]

private lemma pairStep_involutive {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N) :
    pairStep hN (pairStep hN p) = p := by
  rcases p with ⟨σ, r⟩
  by_cases hr0 : r.val = 0
  · have hr_eq : r = 0 := Fin.ext hr0
    by_cases hvb : (σ.1.v (σ.1.pi 0)).val + 1 < N
    · rw [pairStep_zeroStep hN (σ, r) hr0 hvb]
      set q := pairZeroStep σ hvb
      have hq_r : q.2.val ≠ 0 := by simp [q, pairZeroStep]
      have hq_rk : ¬ q.2.val < k + 1 := by simp [q, pairZeroStep]
      have hq_pilast : q.1.1.pi (Fin.last k) = σ.1.pi 0 := by simp [q, pairZeroStep]
      have hq_vb : 0 < (q.1.1.v (q.1.1.pi (Fin.last k))).val := by
        rw [hq_pilast]; simp [q, pairZeroStep]
      rw [pairStep_lastStep hN q hq_r hq_rk hq_vb]
      ext1
      · apply Subtype.ext
        refine CubeSimplex.ext_raw rfl ?_ rfl ?_
        · funext i; apply Fin.ext; dsimp only [pairLastStep]
          by_cases hib : i = σ.1.pi 0
          · rw [if_pos (by rw [hq_pilast]; exact hib)]
            dsimp only; rw [hq_pilast]; simp [q, pairZeroStep, hib]
          · rw [if_neg (by rw [hq_pilast]; exact hib)]
            simp [q, pairZeroStep, hib]
        · funext t
          dsimp only [pairLastStep]; rw [hq_pilast]
          split_ifs with ht
          · have : t = 0 := Fin.ext ht; subst this; rfl
          · simp only [q, pairZeroStep]
            have hlt : t.val - 1 + 1 < k + 1 := by omega
            simp only [hlt, ↓reduceDIte]
            congr 1; ext; dsimp; omega
      · exact hr_eq.symm
    · rw [pairStep_zeroCorner hN (σ, r) hr0 hvb]
      have hvb_eq : (σ.1.v (σ.1.pi 0)).val + 1 = N := by
        have := σ.1.hv_lt (σ.1.pi 0) (σ.1.hpi_ne 0); omega
      set q := pairZeroCorner hN σ hvb_eq
      have hq_r : q.2.val = 0 := by simp [q, pairZeroCorner]
      have hq_pi0 : q.1.1.pi 0 = σ.1.a := by simp [q, pairZeroCorner]
      have hq_a : q.1.1.a = σ.1.pi 0 := rfl
      have hq_vb : ¬ (q.1.1.v (q.1.1.pi 0)).val + 1 < N := by
        rw [hq_pi0]
        have hab : σ.1.a ≠ σ.1.pi 0 := (σ.1.hpi_ne 0).symm
        simp [q, pairZeroCorner, hab]; omega
      rw [pairStep_zeroCorner hN q hq_r hq_vb]
      ext1
      · apply Subtype.ext
        refine CubeSimplex.ext_raw (by simp [pairZeroCorner, hq_pi0]) ?_ rfl ?_
        · funext i; apply Fin.ext
          unfold pairZeroCorner; dsimp only
          by_cases hia : i = σ.1.a
          · rw [if_pos (by rw [hq_pi0]; exact hia)]
            dsimp only; simp [hia, σ.1.hv_a]
          · rw [if_neg (by rw [hq_pi0]; exact hia)]
            by_cases hib : i = σ.1.pi 0
            · rw [if_pos (by rw [hq_a]; exact hib)]
              dsimp only; rw [hib]; omega
            · rw [if_neg (by rw [hq_a]; exact hib)]
              simp [q, pairZeroCorner, hia, hib]
        · funext t
          unfold pairZeroCorner; dsimp only
          rw [hq_a]
          by_cases ht : t.val = 0
          · have ht0 : t = 0 := Fin.ext ht; subst ht0; simp
          · rw [if_neg ht]; dsimp only [q, pairZeroCorner]; rw [if_neg ht]
      · exact hr_eq.symm
  · by_cases hrk : r.val < k + 1
    · rw [pairStep_swapMid hN (σ, r) hr0 hrk]
      set q := pairSwapMid σ r (by omega) hrk
      have hq_r : q.2 = r := rfl
      rw [pairStep_swapMid hN q (by rwa [hq_r]) (by rwa [hq_r])]
      ext1
      · apply Subtype.ext
        dsimp only [pairSwapMid, q]
        refine CubeSimplex.ext_raw rfl rfl rfl ?_
        funext t; simp [Function.comp_apply]
      · rfl
    · have hr_last : r = Fin.last (k + 1) := by ext; simp [Fin.last]; omega
      by_cases hvb : 0 < (σ.1.v (σ.1.pi (Fin.last k))).val
      · rw [pairStep_lastStep hN (σ, r) hr0 hrk hvb]
        set q := pairLastStep σ hvb
        have hq_r : q.2.val = 0 := by simp [q, pairLastStep]
        have hq_pi0 : q.1.1.pi 0 = σ.1.pi (Fin.last k) := by simp [q, pairLastStep]
        have hq_vb : (q.1.1.v (q.1.1.pi 0)).val + 1 < N := by
          rw [hq_pi0]
          have hlt := σ.1.hv_lt (σ.1.pi (Fin.last k)) (σ.1.hpi_ne (Fin.last k))
          simp [q, pairLastStep]; omega
        rw [pairStep_zeroStep hN q hq_r hq_vb]
        ext1
        · apply Subtype.ext
          refine CubeSimplex.ext_raw rfl ?_ rfl ?_
          · funext i; apply Fin.ext; dsimp only [pairZeroStep]
            by_cases hib : i = σ.1.pi (Fin.last k)
            · rw [if_pos (by rw [hq_pi0]; exact hib)]
              dsimp only; rw [hq_pi0]; simp [q, pairLastStep, hib]; omega
            · rw [if_neg (by rw [hq_pi0]; exact hib)]
              simp [q, pairLastStep, hib]
          · funext t
            dsimp only [pairZeroStep]; rw [hq_pi0]
            split_ifs with ht
            · simp only [q, pairLastStep]
              have hne0 : (t.val + 1) ≠ 0 := by omega
              simp only [hne0, ↓reduceDIte]
              rfl
            · have : t = Fin.last k := by ext; simp [Fin.last]; omega
              rw [this]
        · exact hr_last.symm
      · by_cases hbne : σ.1.pi (Fin.last k) ≠ Fin.last (k + 1)
        · rw [pairStep_lastFlip hN (σ, r) hr0 hrk hvb hbne]
          set q := pairLastFlip σ hbne
          have hq_r : q.2.val ≠ 0 := by simp [q, pairLastFlip]
          have hq_rk : ¬ q.2.val < k + 1 := by simp [q, pairLastFlip]
          have hq_vb : ¬ 0 < (q.1.1.v (q.1.1.pi (Fin.last k))).val := hvb
          have hq_bne : q.1.1.pi (Fin.last k) ≠ Fin.last (k + 1) := hbne
          rw [pairStep_lastFlip hN q hq_r hq_rk hq_vb hq_bne]
          ext1
          · apply Subtype.ext
            refine CubeSimplex.ext_raw rfl rfl ?_ rfl
            funext i; simp only [pairLastFlip, q]; split_ifs <;> simp
          · exact hr_last.symm
        · push Not at hbne
          have heq : isEquator (σ, r) := ⟨hr_last, hbne, by dsimp only; rw [hbne] at hvb; omega⟩
          rw [pairStep_equator hN (σ, r) heq, pairStep_equator hN (σ, r) heq]

private lemma pairStep_ne_of_not_equator {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N)
    (hneq : ¬ isEquator p) : pairStep hN p ≠ p := by
  rcases p with ⟨σ, r⟩
  intro heq
  by_cases hr0 : r.val = 0
  · by_cases hvb : (σ.1.v (σ.1.pi 0)).val + 1 < N
    · rw [pairStep_zeroStep hN (σ, r) hr0 hvb] at heq
      have hr2 := congr_arg (fun q : FacePair k N => q.2.val) heq
      simp [pairZeroStep] at hr2; omega
    · rw [pairStep_zeroCorner hN (σ, r) hr0 hvb] at heq
      have ha := congr_arg (fun q : FacePair k N => q.1.1.a) heq
      simp [pairZeroCorner] at ha
      exact σ.1.hpi_ne 0 ha
  · by_cases hrk : r.val < k + 1
    · rw [pairStep_swapMid hN (σ, r) hr0 hrk] at heq
      have hpi := congr_arg (fun q : FacePair k N => q.1.1.pi ⟨r.val, hrk⟩) heq
      simp [pairSwapMid] at hpi
      have := congr_arg Fin.val (σ.1.hpi_inj hpi); dsimp at this; omega
    · by_cases hvb : 0 < (σ.1.v (σ.1.pi (Fin.last k))).val
      · rw [pairStep_lastStep hN (σ, r) hr0 hrk hvb] at heq
        have hr2 := congr_arg (fun q : FacePair k N => q.2.val) heq
        simp [pairLastStep] at hr2; omega
      · by_cases hbne : σ.1.pi (Fin.last k) ≠ Fin.last (k + 1)
        · rw [pairStep_lastFlip hN (σ, r) hr0 hrk hvb hbne] at heq
          have hs := congr_arg (fun q : FacePair k N => q.1.1.s (σ.1.pi (Fin.last k))) heq
          simp [pairLastFlip] at hs
        · push Not at hbne
          apply hneq
          refine ⟨by ext; simp [Fin.last]; omega, hbne, ?_⟩
          dsimp only; rw [hbne] at hvb; omega

private def faceVerts {k N : ℕ} (p : FacePair k N) : Finset (Fin (k + 2) → ℤ) :=
  (Finset.univ.erase p.2).image (vert p.1.1)

private lemma pairStep_preserves_faceVerts {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N) :
    faceVerts (pairStep hN p) = faceVerts p := by
  have hZeroStep : ∀ (σ : UpperSimplex k N) (hvb : (σ.1.v (σ.1.pi 0)).val + 1 < N),
      faceVerts (pairZeroStep σ hvb) = faceVerts (σ, 0) := by
    intro σ hvb
    set q := pairZeroStep σ hvb
    have hvert_shift : ∀ j : Fin (k + 1), vert q.1.1 j.castSucc = vert σ.1 j.succ := by
      intro j; funext i; unfold vert
      have hs : q.1.1.s i = σ.1.s i := rfl
      rw [hs]; congr 1
      by_cases hib : i = σ.1.pi 0
      · subst hib
        have hno : ¬ ∃ t : Fin (k + 1), t.val < j.castSucc.val ∧ q.1.1.pi t = σ.1.pi 0 := by
          rintro ⟨t, htj, ht⟩
          have hlt : t.val + 1 < k + 1 := by have := j.isLt; simp at htj; omega
          simp only [q, pairZeroStep, hlt, ↓reduceDIte] at ht
          have := congr_arg Fin.val (σ.1.hpi_inj ht); dsimp at this; omega
        have hyes : ∃ t : Fin (k + 1), t.val < j.succ.val ∧ σ.1.pi t = σ.1.pi 0 :=
          ⟨0, by simp, rfl⟩
        rw [if_neg hno, if_pos hyes]; simp [q, pairZeroStep]
      · have hv : (q.1.1.v i).val = (σ.1.v i).val := by simp [q, pairZeroStep, hib]
        rw [hv]; congr 1
        have heq : (∃ t : Fin (k + 1), t.val < j.castSucc.val ∧ q.1.1.pi t = i) ↔
            (∃ t : Fin (k + 1), t.val < j.succ.val ∧ σ.1.pi t = i) := by
          constructor
          · rintro ⟨t, htj, ht⟩
            have hlt : t.val + 1 < k + 1 := by have := j.isLt; simp at htj; omega
            simp only [q, pairZeroStep, hlt, ↓reduceDIte] at ht
            exact ⟨⟨t.val + 1, hlt⟩, by simp at htj ⊢; omega, ht⟩
          · rintro ⟨t, htj, ht⟩
            have ht0 : t.val ≠ 0 := by
              intro h0; have : t = 0 := Fin.ext h0; rw [this] at ht; exact hib ht.symm
            refine ⟨⟨t.val - 1, by omega⟩, by simp at htj ⊢; omega, ?_⟩
            have hlt : t.val - 1 + 1 < k + 1 := by have := t.isLt; omega
            simp only [q, pairZeroStep, hlt, ↓reduceDIte]
            convert ht using 2; ext; dsimp; omega
        rw [if_congr heq rfl rfl]
    ext x
    simp only [faceVerts, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hjlt : j.val < k + 1 := by
        have := j.isLt
        have hne : j.val ≠ k + 1 := fun h => hj (by ext; simp [q, pairZeroStep, Fin.last, h])
        omega
      let j0 : Fin (k + 1) := ⟨j.val, hjlt⟩
      exact ⟨j0.succ, Fin.succ_ne_zero _, (hvert_shift j0).symm⟩
    · rintro ⟨j, hj, rfl⟩
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
      let j0 : Fin (k + 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
      refine ⟨j0.castSucc, ?_, ?_⟩
      · intro heq; have := congr_arg Fin.val heq; simp [q, pairZeroStep, Fin.last, j0] at this; omega
      · have hj_eq : j0.succ = j := by ext; simp [j0]; omega
        rw [hvert_shift j0, hj_eq]
  rcases p with ⟨σ, r⟩
  by_cases hr0 : r.val = 0
  · have hr_eq : r = 0 := Fin.ext hr0; subst hr_eq
    by_cases hvb : (σ.1.v (σ.1.pi 0)).val + 1 < N
    · rw [pairStep_zeroStep hN (σ, 0) rfl hvb]; exact hZeroStep σ hvb
    · rw [pairStep_zeroCorner hN (σ, 0) rfl hvb]
      have hvb_eq : (σ.1.v (σ.1.pi 0)).val + 1 = N := by
        have := σ.1.hv_lt (σ.1.pi 0) (σ.1.hpi_ne 0); omega
      set q := pairZeroCorner hN σ hvb_eq
      have hq_r : q.2 = 0 := rfl
      suffices h : ∀ j : Fin (k + 2), j ≠ 0 → vert q.1.1 j = vert σ.1 j by
        ext x
        simp only [faceVerts, hq_r, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun ⟨j, hj, hx⟩ => ⟨j, hj, hx ▸ (h j hj).symm⟩,
               fun ⟨j, hj, hx⟩ => ⟨j, hj, hx ▸ h j hj⟩⟩
      intro j hj
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h0 => hj (Fin.ext h0))
      funext i; unfold vert
      have hs : q.1.1.s i = σ.1.s i := rfl
      rw [hs]; congr 1
      by_cases hib : i = σ.1.pi 0
      · subst hib
        have hno : ¬ ∃ t : Fin (k + 1), t.val < j.val ∧ q.1.1.pi t = σ.1.pi 0 := by
          rintro ⟨t, _, ht⟩; exact q.1.1.hpi_ne t ht
        have hyes : ∃ t : Fin (k + 1), t.val < j.val ∧ σ.1.pi t = σ.1.pi 0 := ⟨0, hjpos, rfl⟩
        rw [if_neg hno, if_pos hyes]; simp [q, pairZeroCorner]; omega
      · by_cases hia : i = σ.1.a
        · subst hia
          have hyes : ∃ t : Fin (k + 1), t.val < j.val ∧ q.1.1.pi t = σ.1.a :=
            ⟨0, hjpos, by simp [q, pairZeroCorner]⟩
          have hno : ¬ ∃ t : Fin (k + 1), t.val < j.val ∧ σ.1.pi t = σ.1.a := by
            rintro ⟨t, _, ht⟩; exact σ.1.hpi_ne t ht
          rw [if_pos hyes, if_neg hno]; simp [q, pairZeroCorner, hib, σ.1.hv_a]; omega
        · have hv : (q.1.1.v i).val = (σ.1.v i).val := by simp [q, pairZeroCorner, hib, hia]
          rw [hv]; congr 1
          have heq : (∃ t : Fin (k + 1), t.val < j.val ∧ q.1.1.pi t = i) ↔
              (∃ t : Fin (k + 1), t.val < j.val ∧ σ.1.pi t = i) := by
            constructor
            · rintro ⟨t, htj, ht⟩
              simp only [q, pairZeroCorner] at ht
              split_ifs at ht with ht0
              · exact absurd ht.symm hia
              · exact ⟨t, htj, ht⟩
            · rintro ⟨t, htj, ht⟩
              have ht0 : t ≠ 0 := fun h0 => hib (h0 ▸ ht).symm
              exact ⟨t, htj, by simp [q, pairZeroCorner, ht0, ht]⟩
          rw [if_congr heq rfl rfl]
  · by_cases hrk : r.val < k + 1
    · rw [pairStep_swapMid hN (σ, r) hr0 hrk]
      set q := pairSwapMid σ r (by omega) hrk
      have hq_r : q.2 = r := rfl
      suffices h : ∀ j : Fin (k + 2), j ≠ r → vert q.1.1 j = vert σ.1 j by
        ext x
        simp only [faceVerts, hq_r, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun ⟨j, hj, hx⟩ => ⟨j, hj, hx ▸ (h j hj).symm⟩,
               fun ⟨j, hj, hx⟩ => ⟨j, hj, hx ▸ h j hj⟩⟩
      intro j hj
      have hjr : j.val ≠ r.val := fun h => hj (Fin.ext h)
      let t1 : Fin (k + 1) := ⟨r.val - 1, by omega⟩
      let t2 : Fin (k + 1) := ⟨r.val, hrk⟩
      let e := Equiv.swap t1 t2
      funext i; unfold vert
      have hs : q.1.1.s i = σ.1.s i := rfl
      have hv : q.1.1.v i = σ.1.v i := rfl
      rw [hs, hv]; congr 2
      have heq : (∃ t : Fin (k + 1), t.val < j.val ∧ σ.1.pi (e t) = i) ↔
          (∃ t : Fin (k + 1), t.val < j.val ∧ σ.1.pi t = i) := by
        have hlt_inv : ∀ t : Fin (k + 1), (e t).val < j.val ↔ t.val < j.val := by
          intro t
          by_cases h1 : t = t1
          · subst h1; simp [e, t1, t2]; omega
          · by_cases h2 : t = t2
            · subst h2; simp [e, t1, t2]; omega
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact ⟨fun ⟨t, htj, ht⟩ => ⟨e t, (hlt_inv t).mpr htj, ht⟩,
               fun ⟨t, htj, ht⟩ => ⟨e t, (hlt_inv t).mpr htj, by simpa [e] using ht⟩⟩
      simp only [q, pairSwapMid, Function.comp_apply]
      rw [if_congr heq rfl rfl]
    · have hr_last : r = Fin.last (k + 1) := by ext; simp [Fin.last]; omega
      subst hr_last
      by_cases hvb : 0 < (σ.1.v (σ.1.pi (Fin.last k))).val
      · rw [pairStep_lastStep hN (σ, Fin.last (k + 1)) hr0 hrk hvb]
        set q := pairLastStep σ hvb
        have hq_vb : (q.1.1.v (q.1.1.pi 0)).val + 1 < N := by
          have hlt := σ.1.hv_lt (σ.1.pi (Fin.last k)) (σ.1.hpi_ne (Fin.last k))
          simp [q, pairLastStep]; omega
        have hback : pairZeroStep q.1 hq_vb = (σ, Fin.last (k + 1)) := by
          have hinv := pairStep_involutive hN (σ, Fin.last (k + 1))
          have h1 : pairStep hN (σ, Fin.last (k + 1)) = q :=
            pairStep_lastStep hN (σ, Fin.last (k + 1)) hr0 hrk hvb
          rw [h1] at hinv
          have h2 : pairStep hN q = pairZeroStep q.1 hq_vb :=
            pairStep_zeroStep hN q rfl hq_vb
          rw [← h2]; exact hinv
        have hq0 : q = (q.1, 0) := rfl
        rw [hq0, ← hZeroStep q.1 hq_vb, hback]
      · by_cases hbne : σ.1.pi (Fin.last k) ≠ Fin.last (k + 1)
        · rw [pairStep_lastFlip hN (σ, Fin.last (k + 1)) hr0 hrk hvb hbne]
          set q := pairLastFlip σ hbne
          have hq_r : q.2 = Fin.last (k + 1) := rfl
          suffices h : ∀ j : Fin (k + 2), j ≠ Fin.last (k + 1) → vert q.1.1 j = vert σ.1 j by
            ext x
            simp only [faceVerts, hq_r, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun ⟨j, hj, hx⟩ => ⟨j, hj, hx ▸ (h j hj).symm⟩,
                   fun ⟨j, hj, hx⟩ => ⟨j, hj, hx ▸ h j hj⟩⟩
          intro j hj
          have hjlt : j.val < k + 1 := by
            have := j.isLt; have : j.val ≠ k + 1 := fun h => hj (by ext; simp [Fin.last, h]); omega
          funext i; unfold vert
          by_cases hib : i = σ.1.pi (Fin.last k)
          · subst hib
            have hno : ¬ ∃ t : Fin (k + 1), t.val < j.val ∧ σ.1.pi t = σ.1.pi (Fin.last k) := by
              rintro ⟨t, htj, ht⟩
              have := congr_arg Fin.val (σ.1.hpi_inj ht); simp [Fin.last] at this; omega
            have hv0 : (σ.1.v (σ.1.pi (Fin.last k))).val = 0 := by omega
            simp [q, pairLastFlip, hno, hv0]
          · simp [q, pairLastFlip, hib]
        · push Not at hbne
          have heq : isEquator (σ, Fin.last (k + 1)) := ⟨rfl, hbne, by dsimp only; rw [hbne] at hvb; omega⟩
          rw [pairStep_equator hN (σ, Fin.last (k + 1)) heq]

private def embedEquator {k N : ℕ} (hN : 1 ≤ N) (τ : CubeSimplex k N) : FacePair k N :=
  (⟨{ a := τ.a.castSucc
      v := Fin.snoc τ.v ⟨0, by omega⟩
      s := Fin.snoc τ.s true
      pi := Fin.snoc (fun t => (τ.pi t).castSucc) (Fin.last (k + 1))
      hv_a := by simp [Fin.snoc_castSucc, τ.hv_a]
      hv_lt := by
        intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · intro _; simp [Fin.snoc_last]; omega
        · intro hi; simp only [Fin.snoc_castSucc]
          exact τ.hv_lt i' (fun h => hi (congr_arg Fin.castSucc h))
      hpi_inj := by
        intro t1 t2
        refine Fin.lastCases ?_ (fun t1' => ?_) t1 <;> refine Fin.lastCases ?_ (fun t2' => ?_) t2
        · intro _; rfl
        · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
          exact absurd h.symm (Fin.castSucc_ne_last _)
        · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
          exact absurd h (Fin.castSucc_ne_last _)
        · intro h; simp only [Fin.snoc_castSucc] at h
          exact congr_arg Fin.castSucc (τ.hpi_inj (Fin.castSucc_injective _ h))
      hpi_ne := by
        intro t
        refine Fin.lastCases ?_ (fun t' => ?_) t
        · simp only [Fin.snoc_last]; exact (Fin.castSucc_ne_last _).symm
        · simp only [Fin.snoc_castSucc]
          exact fun h => τ.hpi_ne t' (Fin.castSucc_injective _ h) }, by simp⟩, Fin.last (k + 1))

private lemma embedEquator_isEquator {k N : ℕ} (hN : 1 ≤ N) (τ : CubeSimplex k N) :
    isEquator (embedEquator hN τ) := ⟨rfl, by simp [embedEquator], by simp [embedEquator]⟩

private lemma embedEquator_inj {k N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (@embedEquator k N hN) := by
  intro τ₁ τ₂ h
  have ha : τ₁.a = τ₂.a :=
    Fin.castSucc_injective _ (congr_arg (fun p : FacePair k N => p.1.1.a) h)
  have hv : τ₁.v = τ₂.v := by
    funext i; simpa [embedEquator] using congr_arg (fun p : FacePair k N => p.1.1.v i.castSucc) h
  have hs : τ₁.s = τ₂.s := by
    funext i; simpa [embedEquator] using congr_arg (fun p : FacePair k N => p.1.1.s i.castSucc) h
  have hpi : τ₁.pi = τ₂.pi := by
    funext t
    have ht := congr_arg (fun p : FacePair k N => p.1.1.pi t.castSucc) h
    simp only [embedEquator, Fin.snoc_castSucc] at ht
    exact Fin.castSucc_injective _ ht
  exact CubeSimplex.ext_raw ha hv hs hpi

private lemma embedEquator_surj {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N) (hp : isEquator p) :
    ∃ τ : CubeSimplex k N, embedEquator hN τ = p := by
  rcases p with ⟨⟨σ, hs_last⟩, r⟩
  rcases hp with ⟨rfl, hpi_last, hv_last⟩
  have ha_lt : σ.a.val < k + 1 := by
    have hne : σ.a ≠ Fin.last (k + 1) := by rw [← hpi_last]; exact (σ.hpi_ne (Fin.last k)).symm
    have := σ.a.isLt; have : σ.a.val ≠ k + 1 := fun h => hne (by ext; simp [Fin.last, h]); omega
  have hpi_lt : ∀ t : Fin k, (σ.pi t.castSucc).val < k + 1 := by
    intro t
    have hne : σ.pi t.castSucc ≠ Fin.last (k + 1) := by
      rw [← hpi_last]; intro h; exact Fin.castSucc_ne_last t (σ.hpi_inj h)
    have := (σ.pi t.castSucc).isLt
    have : (σ.pi t.castSucc).val ≠ k + 1 := fun h => hne (by ext; simp [Fin.last, h]); omega
  let τ : CubeSimplex k N :=
    { a := ⟨σ.a.val, ha_lt⟩
      v := fun i => σ.v i.castSucc
      s := fun i => σ.s i.castSucc
      pi := fun t => ⟨(σ.pi t.castSucc).val, hpi_lt t⟩
      hv_a := by
        have : (⟨σ.a.val, ha_lt⟩ : Fin (k + 1)).castSucc = σ.a := by ext; rfl
        rw [this]; exact σ.hv_a
      hv_lt := fun i hi => σ.hv_lt i.castSucc (fun h => hi (Fin.ext (by simpa using congr_arg Fin.val h)))
      hpi_inj := fun t1 t2 h => by
        have h1 : σ.pi t1.castSucc = σ.pi t2.castSucc := Fin.ext (by simpa using congr_arg Fin.val h)
        exact Fin.castSucc_injective _ (σ.hpi_inj h1)
      hpi_ne := fun t h => σ.hpi_ne t.castSucc (Fin.ext (by simpa using congr_arg Fin.val h)) }
  dsimp at hpi_last hv_last
  refine ⟨τ, ?_⟩
  ext1
  · apply Subtype.ext
    apply CubeSimplex.ext_raw (by ext; rfl)
    · funext i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · ext; simp [embedEquator, hv_last]
      · simp [embedEquator, τ]
    · funext i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp [embedEquator, hs_last]
      · simp [embedEquator, τ]
    · funext t
      refine Fin.lastCases ?_ (fun t' => ?_) t
      · simp [embedEquator, hpi_last]
      · ext; simp [embedEquator, τ]
  · rfl

private lemma embedEquator_faceVerts {k N : ℕ} (hN : 1 ≤ N) (τ : CubeSimplex k N) :
    faceVerts (embedEquator hN τ) =
      (Finset.univ.image (vert τ)).image (fun x => Fin.snoc x (0 : ℤ)) := by
  have hv_eq : ∀ j : Fin (k + 1),
      vert (embedEquator hN τ).1.1 j.castSucc = Fin.snoc (vert τ j) 0 := by
    intro j; funext i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [Fin.snoc_last]; unfold vert
      have hno : ¬ ∃ t : Fin (k + 1), t.val < j.castSucc.val ∧
          (embedEquator hN τ).1.1.pi t = Fin.last (k + 1) := by
        rintro ⟨t, htj, ht⟩
        have hlt : t.val < k := by have := j.isLt; simp at htj; omega
        let t' : Fin k := ⟨t.val, hlt⟩
        have hteq : t = t'.castSucc := by ext; rfl
        rw [hteq] at ht; simp only [embedEquator, Fin.snoc_castSucc] at ht
        exact Fin.castSucc_ne_last _ ht
      rw [if_neg hno]; simp [embedEquator]
    · simp only [Fin.snoc_castSucc]; unfold vert
      have hs : (embedEquator hN τ).1.1.s i'.castSucc = τ.s i' := by simp [embedEquator]
      have hv : ((embedEquator hN τ).1.1.v i'.castSucc).val = (τ.v i').val := by simp [embedEquator]
      rw [hs, hv]; congr 2
      have heq : (∃ t : Fin (k + 1), t.val < j.castSucc.val ∧ (embedEquator hN τ).1.1.pi t = i'.castSucc) ↔
          (∃ t : Fin k, t.val < j.val ∧ τ.pi t = i') := by
        constructor
        · rintro ⟨t, htj, ht⟩
          have hlt : t.val < k := by have := j.isLt; simp at htj; omega
          let t' : Fin k := ⟨t.val, hlt⟩
          have hteq : t = t'.castSucc := by ext; rfl
          rw [hteq] at ht; simp only [embedEquator, Fin.snoc_castSucc] at ht
          exact ⟨t', by simpa [t'] using htj, Fin.castSucc_injective _ ht⟩
        · rintro ⟨t, htj, ht⟩; exact ⟨t.castSucc, by simpa using htj, by simp [embedEquator, ht]⟩
      rw [if_congr heq rfl rfl]
  ext x
  simp only [faceVerts, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hjlt : j.val < k + 1 := by
      have := j.isLt; have hne : j.val ≠ k + 1 := fun h => hj (by ext; simp [embedEquator, Fin.last, h]); omega
    let j0 : Fin (k + 1) := ⟨j.val, hjlt⟩
    exact ⟨vert τ j0, ⟨j0, rfl⟩, (hv_eq j0).symm⟩
  · rintro ⟨_, ⟨j0, rfl⟩, rfl⟩
    exact ⟨j0.castSucc, by simp [embedEquator, Fin.castSucc_ne_last], hv_eq j0⟩

private lemma sum_involution_zmod2 {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (g : α → ZMod 2) (S : Finset α)
    (hmem : ∀ a ∈ S, f a ∈ S) (hinv : ∀ a ∈ S, f (f a) = a)
    (hne : ∀ a ∈ S, f a ≠ a) (hg : ∀ a ∈ S, g (f a) = g a) :
    ∑ a ∈ S, g a = 0 := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hE : S = ∅
    · subst hE; simp
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have hfa : f a ∈ S := hmem a ha
      have hnea : f a ≠ a := hne a ha
      let S' := (S.erase a).erase (f a)
      have hS'_sub : S' ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr
          ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _), fun heq => ?_⟩
        have : a ∉ S' := fun h => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h)) rfl
        exact this (heq ▸ ha)
      have hS'_mem : ∀ x ∈ S', f x ∈ S' := by
        intro x hx
        have hx1 := Finset.ne_of_mem_erase hx
        have hx2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
        have hxS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem x hxS⟩⟩
        · intro heq; have := congr_arg f heq; rw [hinv x hxS, hinv a ha] at this; exact hx2 this
        · intro heq; have := congr_arg f heq; rw [hinv x hxS] at this; exact hx1 this
      have hS'_sum : ∑ x ∈ S', g x = 0 :=
        ih S' hS'_sub hS'_mem
          (fun x hx => hinv x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
          (fun x hx => hne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
          (fun x hx => hg x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
      have hfa_in : f a ∈ S.erase a := Finset.mem_erase.mpr ⟨hnea, hfa⟩
      rw [← Finset.add_sum_erase S g ha, ← Finset.add_sum_erase (S.erase a) g hfa_in]
      change g a + (g (f a) + ∑ x ∈ S', g x) = 0
      rw [hS'_sum, add_zero, hg a ha, zmod2_add_self]

private lemma kyFan_cube_parity (k N : ℕ) (hN : 1 ≤ N)
    (L : (Fin (k + 1) → ℤ) → ℤ)
    (hL_odd : ∀ x, L (-x) = -L x)
    (hL_nz : ∀ x, (∀ i, |x i| ≤ (N : ℤ)) → (∃ i, |x i| = (N : ℤ)) → L x ≠ 0)
    (hL_nocomp : ∀ (σ : CubeSimplex k N) (i j : Fin (k + 1)),
      L (vert σ i) + L (vert σ j) ≠ 0) :
    (∑ σ : CubeSimplex k N,
      (if IsPosAlt (k + 1) (Finset.univ.image (L ∘ vert σ)) then (1 : ZMod 2) else 0)) = 1 := by
  induction k with
  | zero =>
    have hfin1 : ∀ a b : Fin (0 + 1), a = b := fun a b => Fin.ext (by omega)
    let σpos : CubeSimplex 0 N :=
      { a := 0
        v := fun _ => ⟨N, by omega⟩
        s := fun _ => true
        pi := fun t => Fin.elim0 t
        hv_a := rfl
        hv_lt := fun i hi => absurd (hfin1 i 0) hi
        hpi_inj := fun t => Fin.elim0 t
        hpi_ne := fun t => Fin.elim0 t }
    let σneg : CubeSimplex 0 N := σpos.neg
    have hne : σpos ≠ σneg := by
      intro h; have := congr_arg (fun σ : CubeSimplex 0 N => σ.s 0) h
      simp [σpos, σneg, CubeSimplex.neg] at this
    have huniv : (Finset.univ : Finset (CubeSimplex 0 N)) = {σpos, σneg} := by
      ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have ha : σ.a = 0 := hfin1 _ _
      have hv : σ.v = fun _ => ⟨N, by omega⟩ := by
        funext i; ext; rw [hfin1 i σ.a, σ.hv_a]
      have hpi : σ.pi = fun t => Fin.elim0 t := by funext t; exact Fin.elim0 t
      cases hs : σ.s 0
      · right; exact CubeSimplex.ext_raw ha hv (by funext i; rw [hfin1 i 0, hs]; rfl) hpi
      · left; exact CubeSimplex.ext_raw ha hv (by funext i; rw [hfin1 i 0, hs]) hpi
    rw [huniv, Finset.sum_pair hne]
    have hvn : vert σneg 0 = -vert σpos 0 := vert_neg σpos 0
    have hLp_nz : L (vert σpos 0) ≠ 0 :=
      hL_nz (vert σpos 0) (vert_abs_le σpos 0) ⟨0, vert_abs_a σpos 0⟩
    have hLn : L (vert σneg 0) = -L (vert σpos 0) := by rw [hvn, hL_odd]
    have himg : ∀ σ : CubeSimplex 0 N, Finset.univ.image (L ∘ vert σ) = {L (vert σ 0)} := by
      intro σ; ext y; simp
    have hPA1 : ∀ x : ℤ, IsPosAlt 1 {x} ↔ 0 < x := by
      intro x; constructor
      · intro h
        have hx := h.2 x (Finset.mem_singleton_self x)
        have hfilt : (({x} : Finset ℤ).filter (fun y => y.natAbs < x.natAbs)).card = 0 := by simp
        rw [hfilt] at hx; simpa [posSign] using hx
      · intro hx
        refine ⟨Finset.card_singleton x, fun y hy => ?_⟩
        rcases Finset.mem_singleton.mp hy with rfl
        have hfilt : (({y} : Finset ℤ).filter (fun z => z.natAbs < y.natAbs)).card = 0 := by simp
        rw [hfilt]; simpa [posSign] using hx
    rw [himg σpos, himg σneg, hPA1, hPA1, hLn]
    rcases lt_or_gt_of_ne hLp_nz with hlt | hgt
    · have h1 : ¬ (0 < L (vert σpos 0)) := by omega
      have h2 : 0 < -L (vert σpos 0) := by omega
      rw [if_neg h1, if_pos h2]; simp
    · have h1 : ¬ (0 < -L (vert σpos 0)) := by omega
      rw [if_pos hgt, if_neg h1]; simp
  | succ k ih =>
    have hUpper_eq :
        (∑ σ : UpperSimplex k N,
          ∑ r : Fin (k + 2),
            (if IsPosAlt (k + 1) ((Finset.univ.erase r).image (L ∘ vert σ.1))
             then (1 : ZMod 2) else 0)) =
        ∑ σ : UpperSimplex k N,
          (if IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1)) ∨
              IsNegAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1))
           then (1 : ZMod 2) else 0) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      exact kyFan_simplex_parity (L ∘ vert σ.1)
        (fun i => hL_nz (vert σ.1 i) (vert_abs_le σ.1 i) ⟨σ.1.a, vert_abs_a σ.1 i⟩)
        (fun i j => hL_nocomp σ.1 i j)
    have hLHS :
        (∑ σ : UpperSimplex k N,
          ∑ r : Fin (k + 2),
            (if IsPosAlt (k + 1) ((Finset.univ.erase r).image (L ∘ vert σ.1))
             then (1 : ZMod 2) else 0)) = 1 := by
      let g : FacePair k N → ZMod 2 :=
        fun p => if IsPosAlt (k + 1) ((faceVerts p).image L) then 1 else 0
      have hprod :
          (∑ σ : UpperSimplex k N,
            ∑ r : Fin (k + 2),
              (if IsPosAlt (k + 1) ((Finset.univ.erase r).image (L ∘ vert σ.1))
               then (1 : ZMod 2) else 0)) =
          ∑ p : FacePair k N, g p := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun r _ => ?_
        simp only [g, faceVerts, Finset.image_image]
      rw [hprod]
      let EqSet : Finset (FacePair k N) := Finset.univ.filter (fun p => isEquator p)
      let IntSet : Finset (FacePair k N) := Finset.univ.filter (fun p => ¬ isEquator p)
      have hsplit : ∑ p : FacePair k N, g p = (∑ p ∈ EqSet, g p) + ∑ p ∈ IntSet, g p := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => isEquator p) g]
      have hInt_zero : ∑ p ∈ IntSet, g p = 0 := by
        refine sum_involution_zmod2 (pairStep hN) g IntSet ?_ ?_ ?_ ?_
        · intro p hp
          simp only [IntSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          intro heq_p2
          have hfix : pairStep hN (pairStep hN p) = pairStep hN p :=
            pairStep_equator hN (pairStep hN p) heq_p2
          rw [pairStep_involutive hN p] at hfix
          exact pairStep_ne_of_not_equator hN p hp hfix.symm
        · intro p _; exact pairStep_involutive hN p
        · intro p hp
          simp only [IntSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact pairStep_ne_of_not_equator hN p hp
        · intro p _; simp only [g, pairStep_preserves_faceVerts hN p]
      have hEq_img : EqSet = Finset.univ.image (embedEquator hN) := by
        ext p
        simp only [EqSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨embedEquator_surj hN p, fun ⟨τ, hτ⟩ => hτ ▸ embedEquator_isEquator hN τ⟩
      have hEq_one : ∑ p ∈ EqSet, g p = 1 := by
        rw [hEq_img, Finset.sum_image (fun a _ b _ h => embedEquator_inj hN h)]
        let L' : (Fin (k + 1) → ℤ) → ℤ := fun x => L (Fin.snoc (α := fun _ => ℤ) x 0)
        have hL'_odd : ∀ x, L' (-x) = -L' x := by
          intro x
          have hsn : Fin.snoc (α := fun _ => ℤ) (-x) 0 = -Fin.snoc (α := fun _ => ℤ) x 0 := by
            funext i; refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp
          simp only [L', hsn, hL_odd]
        have hL'_nz : ∀ x, (∀ i, |x i| ≤ (N : ℤ)) → (∃ i, |x i| = (N : ℤ)) → L' x ≠ 0 := by
          intro x hle ⟨i, hi⟩
          refine hL_nz (Fin.snoc (α := fun _ => ℤ) x 0) ?_ ⟨i.castSucc, by simpa using hi⟩
          intro j; refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp
          · simpa using hle j'
        have hL'_nocomp : ∀ (τ : CubeSimplex k N) (i j : Fin (k + 1)),
            L' (vert τ i) + L' (vert τ j) ≠ 0 := by
          intro τ i j
          have hv : ∀ t : Fin (k + 1), Fin.snoc (vert τ t) 0 ∈ faceVerts (embedEquator hN τ) := by
            intro t; rw [embedEquator_faceVerts hN τ]
            exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
          obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp (hv i)
          obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp (hv j)
          simp only [L', ← hi', ← hj']
          exact hL_nocomp (embedEquator hN τ).1.1 i' j'
        have hcongr : (∑ τ : CubeSimplex k N, g (embedEquator hN τ)) =
            ∑ τ : CubeSimplex k N,
              (if IsPosAlt (k + 1) (Finset.univ.image (L' ∘ vert τ)) then (1 : ZMod 2) else 0) := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          simp only [g, embedEquator_faceVerts hN τ, Finset.image_image]; rfl
        rw [hcongr]; exact ih L' hL'_odd hL'_nz hL'_nocomp
      rw [hsplit, hEq_one, hInt_zero, add_zero]
    have hRHS :
        (∑ σ : UpperSimplex k N,
          (if IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1)) ∨
              IsNegAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1))
           then (1 : ZMod 2) else 0)) =
        ∑ σ : CubeSimplex (k + 1) N,
          (if IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ)) then (1 : ZMod 2) else 0) := by
      have hdisj : ∀ σ : CubeSimplex (k + 1) N,
          ¬ (IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ)) ∧
             IsNegAlt (k + 2) (Finset.univ.image (L ∘ vert σ))) := by
        intro σ ⟨hP, hN'⟩
        rw [isNegAlt_iff] at hN'
        have hmem : L (vert σ 0) ∈ Finset.univ.image (L ∘ vert σ) :=
          Finset.mem_image_of_mem _ (Finset.mem_univ 0)
        have h1 := hP.2 _ hmem; have h2 := hN'.2 _ hmem
        unfold posSign at h1 h2
        by_cases hev : Even (((Finset.univ.image (L ∘ vert σ)).filter
            (fun y => y.natAbs < (L (vert σ 0)).natAbs)).card)
        · have hodd : ¬ Even (((Finset.univ.image (L ∘ vert σ)).filter
              (fun y => y.natAbs < (L (vert σ 0)).natAbs)).card + 1) := by
            rw [Nat.even_add_one]; exact not_not.mpr hev
          rw [if_pos hev] at h1; rw [if_neg hodd] at h2; omega
        · have hev' : Even (((Finset.univ.image (L ∘ vert σ)).filter
              (fun y => y.natAbs < (L (vert σ 0)).natAbs)).card + 1) := by
            rw [Nat.even_add_one]; exact hev
          rw [if_neg hev] at h1; rw [if_pos hev'] at h2; omega
      have hneg_img : ∀ σ : CubeSimplex (k + 1) N,
          Finset.univ.image (L ∘ vert σ.neg) =
            (Finset.univ.image (L ∘ vert σ)).image (fun x => -x) := by
        intro σ; ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, vert_neg, hL_odd]
        exact ⟨fun ⟨i, hi⟩ => ⟨L (vert σ i), ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, hi⟩, hy⟩ => ⟨i, hi ▸ hy⟩⟩
      have hsplit_or :
          (∑ σ : UpperSimplex k N,
            (if IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1)) ∨
                IsNegAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1))
             then (1 : ZMod 2) else 0)) =
          (∑ σ : UpperSimplex k N,
            (if IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1)) then (1 : ZMod 2) else 0)) +
          (∑ σ : UpperSimplex k N,
            (if IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1.neg)) then (1 : ZMod 2) else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hNA : IsNegAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1)) ↔
            IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1.neg)) := by
          unfold IsNegAlt; rw [hneg_img]
        rw [hNA]
        by_cases h1 : IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1))
        · have h2 : ¬ IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1.neg)) :=
            fun h => hdisj σ.1 ⟨h1, hNA.mpr h⟩
          simp [h1, h2]
        · by_cases h2 : IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1.neg)) <;> simp [h1, h2]
      rw [hsplit_or]
      let P : CubeSimplex (k + 1) N → Prop := fun σ => σ.s (Fin.last (k + 1)) = true
      let hfun : CubeSimplex (k + 1) N → ZMod 2 :=
        fun σ => if IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ)) then 1 else 0
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P hfun]
      congr 1
      · refine Finset.sum_bij (fun σ _ => σ.1)
          (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun σ hσ => ⟨⟨σ, (Finset.mem_filter.mp hσ).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      · refine Finset.sum_bij (fun σ _ => σ.1.neg)
          (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [P, CubeSimplex.neg, σ.2]⟩)
          (fun _ _ _ _ h => Subtype.ext (by
            have := congr_arg CubeSimplex.neg h
            rwa [CubeSimplex.neg_involutive, CubeSimplex.neg_involutive] at this))
          (fun σ hσ => by
            have hfalse : σ.s (Fin.last (k + 1)) = false := by
              have := (Finset.mem_filter.mp hσ).2
              cases hs : σ.s (Fin.last (k + 1))
              · rfl
              · exact absurd hs this
            exact ⟨⟨σ.neg, by simp [CubeSimplex.neg, hfalse]⟩, Finset.mem_univ _,
              CubeSimplex.neg_involutive σ⟩)
          (fun _ _ => rfl)
    rw [← hRHS, ← hUpper_eq, hLHS]

private def cubeBdry (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  {x | (∀ i, |x i| ≤ 1) ∧ ∃ i, |x i| = 1}

private lemma mem_cubeBdry_iff_norm_eq_one {m : ℕ} (x : Fin (m + 1) → ℝ) :
    x ∈ cubeBdry m ↔ ‖x‖ = 1 := by
  have hne : (Finset.univ : Finset (Fin (m + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  constructor
  · rintro ⟨hle, i, hi⟩
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro j; simpa [Real.norm_eq_abs] using hle j
    · have h1 := norm_le_pi_norm x i
      simpa [Real.norm_eq_abs, hi] using h1
  · intro hn
    refine ⟨fun j => ?_, ?_⟩
    · have h1 := norm_le_pi_norm x j
      simpa [Real.norm_eq_abs, hn] using h1
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin (m + 1) => ‖x j‖₊)
      refine ⟨i, ?_⟩
      have hsup : ‖x‖ = |x i| := by
        rw [Pi.norm_def, ← Finset.sup'_eq_sup hne, hi]
        simp [Real.norm_eq_abs]
      linarith

private lemma neg_mem_cubeBdry {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : x ∈ cubeBdry m) :
    -x ∈ cubeBdry m := by
  rw [mem_cubeBdry_iff_norm_eq_one] at hx ⊢
  rwa [norm_neg]

private lemma cubeBdry_isCompact (m : ℕ) : IsCompact (cubeBdry m) := by
  have heq : cubeBdry m = Metric.sphere (0 : Fin (m + 1) → ℝ) 1 := by
    ext x; simp [mem_cubeBdry_iff_norm_eq_one]
  rw [heq]
  exact isCompact_sphere 0 1

private theorem borsuk_ulam (m : ℕ) (g : (Fin (m + 1) → ℝ) → (Fin m → ℝ))
    (hg_cont : ContinuousOn g (cubeBdry m)) (hg_odd : ∀ x ∈ cubeBdry m, g (-x) = -g x) :
    ∃ x ∈ cubeBdry m, g x = 0 := by
  by_contra hno
  push Not at hno
  have hBne : (cubeBdry m).Nonempty := ⟨fun _ => 1, fun _ => by simp, ⟨0, by simp⟩⟩
  have hBcomp : IsCompact (cubeBdry m) := cubeBdry_isCompact m
  obtain ⟨x₀, hx₀B, hx₀min⟩ :=
    hBcomp.exists_isMinOn hBne (continuous_norm.comp_continuousOn hg_cont)
  have hε : 0 < ‖g x₀‖ := norm_pos_iff.mpr (hno x₀ hx₀B)
  set ε := ‖g x₀‖
  have hge_ε : ∀ x ∈ cubeBdry m, ε ≤ ‖g x‖ := fun x hx => hx₀min hx
  have huc : UniformContinuousOn g (cubeBdry m) :=
    hBcomp.uniformContinuousOn_of_continuous hg_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc ε hε
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN1 : 1 ≤ N := by
    have : (0 : ℝ) < N := lt_trans (div_pos zero_lt_one hδpos) hN_gt
    exact Nat.pos_of_ne_zero (fun h0 => by rw [h0] at this; simp at this)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hinv_lt : (1 : ℝ) / N < δ := by
    have h1 : 1 / δ * δ < N * δ := mul_lt_mul_of_pos_right hN_gt hδpos
    rw [div_mul_cancel₀ _ hδpos.ne'] at h1
    exact (div_lt_iff₀ hNpos).mpr (by linarith)
  let scale : (Fin (m + 1) → ℤ) → (Fin (m + 1) → ℝ) := fun p i => (p i : ℝ) / N
  have hscale_neg : ∀ p, scale (-p) = -scale p := by
    intro p; funext i; simp [scale, neg_div]
  have hscale_mem : ∀ p : Fin (m + 1) → ℤ,
      (∀ i, |p i| ≤ (N : ℤ)) → (∃ i, |p i| = (N : ℤ)) → scale p ∈ cubeBdry m := by
    intro p hle ⟨i, hi⟩
    refine ⟨fun j => ?_, ⟨i, ?_⟩⟩
    · simp only [scale, abs_div, abs_of_pos hNpos]
      rw [div_le_one hNpos]
      exact_mod_cast hle j
    · simp only [scale, abs_div, abs_of_pos hNpos]
      have : |(p i : ℝ)| = (N : ℝ) := by exact_mod_cast hi
      rw [this, div_self hNpos.ne']
  have hex_coord : ∀ p : Fin (m + 1) → ℤ,
      scale p ∈ cubeBdry m → ∃ i : Fin m, ε ≤ |g (scale p) i| := by
    intro p hpB
    have hnorm : ε ≤ ‖g (scale p)‖ := hge_ε (scale p) hpB
    by_cases hm0 : m = 0
    · subst hm0
      have hgz : g (scale p) = 0 := Subsingleton.elim _ _
      rw [hgz, norm_zero] at hnorm; linarith
    · have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne_fin (fun i => ‖g (scale p) i‖₊)
      have hsup : ‖g (scale p)‖ = |g (scale p) i| := by
        rw [Pi.norm_def, ← Finset.sup'_eq_sup hne_fin, hi]; simp [Real.norm_eq_abs]
      exact ⟨i, by linarith⟩
  let idxOf : ∀ (p : Fin (m + 1) → ℤ), scale p ∈ cubeBdry m → Fin m := fun p hB =>
    let hex_nat : ∃ k : ℕ, ∃ hk : k < m, ε ≤ |g (scale p) ⟨k, hk⟩| :=
      let ⟨j, hj⟩ := hex_coord p hB; ⟨j.val, j.isLt, hj⟩
    ⟨Nat.find hex_nat, (Nat.find_spec hex_nat).1⟩
  have hidxOf_ge : ∀ (p : Fin (m + 1) → ℤ) (hB : scale p ∈ cubeBdry m),
      ε ≤ |g (scale p) (idxOf p hB)| := fun p hB =>
    (Nat.find_spec (show ∃ k : ℕ, ∃ hk : k < m, ε ≤ |g (scale p) ⟨k, hk⟩| from
      let ⟨j, hj⟩ := hex_coord p hB; ⟨j.val, j.isLt, hj⟩)).2
  let L : (Fin (m + 1) → ℤ) → ℤ := fun p =>
    if hB : scale p ∈ cubeBdry m then
      let j := idxOf p hB
      if 0 < g (scale p) j then (j.val + 1 : ℤ) else -((j.val + 1 : ℤ))
    else 0
  have hL_odd : ∀ p, L (-p) = -L p := by
    intro p
    by_cases hB : scale p ∈ cubeBdry m
    · have hB' : scale (-p) ∈ cubeBdry m := by rw [hscale_neg]; exact neg_mem_cubeBdry hB
      have hval_eq : ∀ j : Fin m, g (scale (-p)) j = -g (scale p) j := by
        intro j; rw [hscale_neg, hg_odd _ hB, Pi.neg_apply]
      have habs_eq : ∀ j : Fin m, |g (scale (-p)) j| = |g (scale p) j| := by
        intro j; rw [hval_eq, abs_neg]
      have hidx : idxOf (-p) hB' = idxOf p hB := by
        apply Fin.ext
        dsimp only [idxOf]
        congr 1; funext k; simp only [habs_eq]
      simp only [L, hB, hB', ↓reduceDIte, hidx, hval_eq]
      have hge := hidxOf_ge p hB
      have hne0 : g (scale p) (idxOf p hB) ≠ 0 := fun hz => by rw [hz, abs_zero] at hge; linarith
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · have hpos : 0 < -g (scale p) (idxOf p hB) := by linarith
        have hnot : ¬ (0 < g (scale p) (idxOf p hB)) := by linarith
        simp [hpos, hnot]
      · have hnot : ¬ (0 < -g (scale p) (idxOf p hB)) := by linarith
        simp [hgt, hnot]
    · have hB' : scale (-p) ∉ cubeBdry m := fun h =>
        hB (by have := neg_mem_cubeBdry h; rwa [hscale_neg, neg_neg] at this)
      simp [L, hB, hB']
  have hL_nz : ∀ p, (∀ i, |p i| ≤ (N : ℤ)) → (∃ i, |p i| = (N : ℤ)) → L p ≠ 0 := by
    intro p hle hex
    have hB := hscale_mem p hle hex
    simp only [L, hB, ↓reduceDIte]
    split_ifs <;> omega
  have hL_bound : ∀ p, (L p).natAbs ≤ m := by
    intro p
    by_cases hB : scale p ∈ cubeBdry m
    · simp only [L, hB, ↓reduceDIte]
      have hlt := (idxOf p hB).isLt
      split_ifs <;> omega
    · simp [L, hB]
  have hL_nocomp : ∀ (σ : CubeSimplex m N) (j₁ j₂ : Fin (m + 1)),
      L (vert σ j₁) + L (vert σ j₂) ≠ 0 := by
    intro σ j₁ j₂ hsum
    have hp1B : scale (vert σ j₁) ∈ cubeBdry m :=
      hscale_mem _ (vert_abs_le σ j₁) ⟨σ.a, vert_abs_a σ j₁⟩
    have hp2B : scale (vert σ j₂) ∈ cubeBdry m :=
      hscale_mem _ (vert_abs_le σ j₂) ⟨σ.a, vert_abs_a σ j₂⟩
    have hdist : dist (scale (vert σ j₁)) (scale (vert σ j₂)) < δ := by
      rw [dist_eq_norm]
      refine lt_of_le_of_lt ?_ hinv_lt
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      simp only [Pi.sub_apply, Real.norm_eq_abs, scale, ← sub_div, abs_div, abs_of_pos hNpos]
      rw [div_le_div_iff_of_pos_right hNpos]
      exact_mod_cast vert_diff_le_one σ j₁ j₂ i
    have hgdist : dist (g (scale (vert σ j₁))) (g (scale (vert σ j₂))) < ε :=
      hδ _ hp1B _ hp2B hdist
    simp only [L, hp1B, hp2B, ↓reduceDIte] at hsum
    set i1 := idxOf (vert σ j₁) hp1B
    set i2 := idxOf (vert σ j₂) hp2B
    have hge1' : ε ≤ |g (scale (vert σ j₁)) i1| := hidxOf_ge (vert σ j₁) hp1B
    have hge2' : ε ≤ |g (scale (vert σ j₂)) i2| := hidxOf_ge (vert σ j₂) hp2B
    split_ifs at hsum with hs1 hs2 hs2
    · omega
    · have hi_eq : i1 = i2 := Fin.ext (by omega)
      rw [hi_eq] at hs1 hge1'
      have hge1 : ε ≤ g (scale (vert σ j₁)) i2 := by rwa [abs_of_pos hs1] at hge1'
      have hge2 : g (scale (vert σ j₂)) i2 ≤ -ε := by
        rw [abs_of_nonpos (not_lt.mp hs2)] at hge2'; linarith
      have hcoord : |g (scale (vert σ j₁)) i2 - g (scale (vert σ j₂)) i2| < ε := by
        have hle := norm_le_pi_norm (g (scale (vert σ j₁)) - g (scale (vert σ j₂))) i2
        rw [dist_eq_norm] at hgdist
        simpa [Real.norm_eq_abs] using lt_of_le_of_lt hle hgdist
      rw [abs_of_pos (by linarith)] at hcoord; linarith
    · have hi_eq : i1 = i2 := Fin.ext (by omega)
      rw [hi_eq] at hs1 hge1'
      have hge1 : g (scale (vert σ j₁)) i2 ≤ -ε := by
        rw [abs_of_nonpos (not_lt.mp hs1)] at hge1'; linarith
      have hge2 : ε ≤ g (scale (vert σ j₂)) i2 := by rwa [abs_of_pos hs2] at hge2'
      have hcoord : |g (scale (vert σ j₁)) i2 - g (scale (vert σ j₂)) i2| < ε := by
        have hle := norm_le_pi_norm (g (scale (vert σ j₁)) - g (scale (vert σ j₂))) i2
        rw [dist_eq_norm] at hgdist
        simpa [Real.norm_eq_abs] using lt_of_le_of_lt hle hgdist
      rw [abs_of_neg (by linarith)] at hcoord; linarith
    · omega
  have hparity := kyFan_cube_parity m N hN1 L hL_odd hL_nz hL_nocomp
  have hzero : (∑ σ : CubeSimplex m N,
      (if IsPosAlt (m + 1) (Finset.univ.image (L ∘ vert σ)) then (1 : ZMod 2) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [if_neg]; intro hPA
    let S := Finset.univ.image (L ∘ vert σ)
    have hSsub : S.image Int.natAbs ⊆ Finset.Icc 1 m := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr
        (hL_nz (vert σ j) (vert_abs_le σ j) ⟨σ.a, vert_abs_a σ j⟩), hL_bound (vert σ j)⟩
    have hinj_abs : Set.InjOn Int.natAbs (S : Set ℤ) := by
      intro x hx y hy habs
      refine natAbs_inj_of_nocomp (fun z hz hnz' => ?_) hx hy habs
      rcases Finset.mem_image.mp hz with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hnz' with ⟨j₂, _, hj₂⟩
      dsimp only [Function.comp_apply] at hj₂
      exact hL_nocomp σ j₁ j₂ (by omega)
    have hcard_eq : (S.image Int.natAbs).card = S.card := Finset.card_image_of_injOn hinj_abs
    have hle_m : (S.image Int.natAbs).card ≤ m :=
      (Finset.card_le_card hSsub).trans (by simp)
    have hSm : S.card = m + 1 := hPA.1
    omega
  rw [hzero] at hparity
  exact absurd hparity (by decide)

end BorsukUlam

open Finset

noncomputable def majorityMass {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  ∑ t ∈ s.powersetCard (s.card / 2 + 1), ∏ p ∈ t, max 0 (f p)

lemma majorityMass_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ majorityMass s f :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => le_max_left _ _

lemma majorityMass_pos {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 < majorityMass s f ↔ s.card / 2 < (s.filter fun x => 0 < f x).card := by
  classical
  unfold majorityMass
  rw [sum_pos_iff_of_nonneg (fun _ _ => prod_nonneg fun _ _ => le_max_left _ _)]
  constructor
  · rintro ⟨t, ht, hprod⟩
    obtain ⟨hts, htc⟩ := mem_powersetCard.mp ht
    have hsub : t ⊆ s.filter (fun x => 0 < f x) := by
      intro p hp
      refine mem_filter.mpr ⟨hts hp, ?_⟩
      by_contra! h
      have hz : (∏ j ∈ t, max 0 (f j)) = 0 :=
        prod_eq_zero_iff.mpr ⟨p, hp, max_eq_left h⟩
      exact hprod.ne' hz
    have hc := card_le_card hsub
    omega
  · intro h
    obtain ⟨t, ht, htc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
    refine ⟨t, mem_powersetCard.mpr ⟨ht.trans (filter_subset _ _), htc⟩, ?_⟩
    exact prod_pos fun p hp => lt_of_lt_of_le (mem_filter.mp (ht hp)).2 (le_max_right _ _)

lemma two_majorities_impossible {α : Type*} (s : Finset α) (f : α → ℝ) :
    ¬ (s.card / 2 < (s.filter fun x => 0 < f x).card ∧
        s.card / 2 < (s.filter fun x => f x < 0).card) := by
  classical
  let a := s.filter fun x => 0 < f x
  let b := s.filter fun x => f x < 0
  have hab : Disjoint a b := by
    refine disjoint_left.mpr fun p hp hp' => ?_
    exact lt_asymm (mem_filter.mp hp).2 (mem_filter.mp hp').2
  have hsub : a ∪ b ⊆ s := union_subset (filter_subset _ _) (filter_subset _ _)
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hab] at hc
  change ¬ (s.card / 2 < a.card ∧ s.card / 2 < b.card)
  omega

/-- A continuous odd family of real evaluations has a nonzero coefficient vector
for which every given finite group is weakly bisected. -/
theorem finite_weak_bisection {α : Type*} (m : ℕ) (sets : Fin m → Finset α)
    (f : α → (Fin (m + 1) → ℝ) → ℝ)
    (hcont : ∀ p, Continuous (f p))
    (hodd : ∀ p u, f p (-u) = -f p u) :
    ∃ u : Fin (m + 1) → ℝ, u ≠ 0 ∧ ∀ i,
      ((sets i).filter fun p => 0 < f p u).card ≤ (sets i).card / 2 ∧
      ((sets i).filter fun p => f p u < 0).card ≤ (sets i).card / 2 := by
  classical
  let mass (i : Fin m) (u : Fin (m + 1) → ℝ) := majorityMass (sets i) fun p => f p u
  let g (u : Fin (m + 1) → ℝ) (i : Fin m) := mass i u - mass i (-u)
  have hmass (i : Fin m) : Continuous (mass i) := by
    unfold mass majorityMass
    apply continuous_finsetSum
    intro s _
    apply continuous_finsetProd
    intro p _
    exact continuous_const.max (hcont p)
  have hg : Continuous g := continuous_pi (fun i => (hmass i).sub ((hmass i).comp continuous_neg))
  have hneg (u : Fin (m + 1) → ℝ) : g (-u) = -g u := by
    funext i
    change mass i (-u) - mass i (-(-u)) = -(mass i u - mass i (-u))
    rw [neg_neg, neg_sub]
  obtain ⟨u, hu, hzero⟩ := borsuk_ulam m g hg.continuousOn (fun u _ => hneg u)
  refine ⟨u, ?_, fun i => ?_⟩
  · intro hz
    have hnorm := (mem_cubeBdry_iff_norm_eq_one _).mp hu
    rw [hz, norm_zero] at hnorm
    norm_num at hnorm
  have hz : mass i u = mass i (-u) := sub_eq_zero.mp (congrFun hzero i)
  have hzero' : mass i u = 0 := by
    by_contra hne
    have hpos : 0 < mass i u := lt_of_le_of_ne (majorityMass_nonneg _ _) (Ne.symm hne)
    have hneg : 0 < mass i (-u) := hz ▸ hpos
    apply two_majorities_impossible (sets i) (fun p => f p u)
    refine ⟨(majorityMass_pos _ _).mp hpos, ?_⟩
    have hmajor := (majorityMass_pos _ _).mp hneg
    simpa only [hodd, Left.neg_pos_iff] using hmajor
  have hn' : ¬ 0 < mass i (-u) := by simpa [← hz, hzero']
  refine ⟨Nat.le_of_not_gt (fun hp => ?_), Nat.le_of_not_gt (fun hp => ?_)⟩
  · have hh : 0 < mass i u := (majorityMass_pos _ _).mpr hp
    rw [hzero'] at hh
    exact (lt_irrefl 0) hh
  · apply hn'
    apply (majorityMass_pos _ _).mpr
    simpa only [hodd, Left.neg_pos_iff] using hp

end

end VCDimAllNProof

namespace OMA.UnitArea1086

open Finset MvPolynomial
open scoped EuclideanGeometry Classical

abbrev PlanePolynomial := MvPolynomial (Fin 2) ℝ

noncomputable def planeEval (f : PlanePolynomial) (p : ℝ²) : ℝ := eval (fun i => p i) f

theorem polynomial_bisects {ι : Type*} [Fintype ι] (s : ι → Finset ℝ²) (d : ℕ)
    (hd : 2 * (Fintype.card ι + 1) ≤ (d + 1) * (d + 2)) :
    ∃ f : PlanePolynomial, f ≠ 0 ∧ f.totalDegree ≤ d ∧ ∀ i,
      ((s i).filter fun p => 0 < planeEval f p).card ≤ (s i).card / 2 ∧
      ((s i).filter fun p => planeEval f p < 0).card ≤ (s i).card / 2 := by
  classical
  let m := Fintype.card ι
  let equiv : ι ≃ Fin m := Fintype.equivFin ι
  let V := restrictTotalDegree (Fin 2) ℝ d
  have hdim := Erdos101CurveIntersections.twice_dimension d
  have hfin : m + 1 ≤ Module.finrank ℝ V := by
    change 2 * Module.finrank ℝ V = _ at hdim
    dsimp [m]
    omega
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := ℝ) (M := V) hfin
  let F (a : Fin (m + 1) → ℝ) : V := ∑ i, a i • v i
  let ev (p : ℝ²) (a : Fin (m + 1) → ℝ) := ∑ i, a i * planeEval (v i : PlanePolynomial) p
  have hcont (p : ℝ²) : Continuous (ev p) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  have hodd (p : ℝ²) (a : Fin (m + 1) → ℝ) : ev p (-a) = -ev p a := by
    simp only [ev, Pi.neg_apply, neg_mul, sum_neg_distrib]
  obtain ⟨a, ha, hcuts⟩ := VCDimAllNProof.finite_weak_bisection m (fun i => s (equiv.symm i))
    ev hcont hodd
  let f : PlanePolynomial := F a
  have hf0 : f ≠ 0 := by
    intro h
    apply ha
    funext i
    change a i = 0
    exact (Fintype.linearIndependent_iff.mp hv) a (Subtype.ext h) i
  have hf : ∀ p : ℝ², planeEval f p = ev p a := by
    intro p
    change (eval (fun i : Fin 2 => p i)) (V.subtype (∑ i, a i • v i)) = _
    rw [map_sum, map_sum]
    simp only [ev, map_smul, Submodule.subtype_apply]
    apply sum_congr rfl
    intro i _
    rw [← C_mul', map_mul, eval_C]
    rfl
  refine ⟨f, hf0, (mem_restrictTotalDegree _ _ _).mp (F a).property, ?_⟩
  intro i
  simpa only [Equiv.symm_apply_apply, hf] using hcuts (equiv i)

noncomputable def signCell {k : ℕ} (P : Finset ℝ²) (F : Fin k → PlanePolynomial)
    (b : Fin k → Bool) : Finset ℝ² :=
  P.filter fun p => ∀ i, if b i then 0 < planeEval (F i) p else planeEval (F i) p < 0

lemma sign_cell_snoc {k : ℕ} (P : Finset ℝ²) (F : Fin k → PlanePolynomial)
    (f : PlanePolynomial) (b : Fin (k+1) → Bool) :
    signCell P (Fin.snoc F f) b =
      (signCell P F (fun i => b i.castSucc)).filter fun p =>
        if b (Fin.last k) then 0 < planeEval f p else planeEval f p < 0 := by
  classical
  ext p
  simp only [signCell, mem_filter]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨⟨hp, fun i => by simpa only [Fin.snoc_castSucc] using h i.castSucc⟩,
      by simpa only [Fin.snoc_last] using h (Fin.last k)⟩
  · rintro ⟨⟨hp, h⟩, hl⟩
    refine ⟨hp, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using hl
    · simpa only [Fin.snoc_castSucc] using h j

lemma sign_cell_refine {k : ℕ} (P : Finset ℝ²) (F : Fin k → PlanePolynomial)
    (d : ℕ) (hd : 2 * (2^k + 1) ≤ (d+1)*(d+2))
    (hcap : ∀ b, (signCell P F b).card ≤ P.card / 2^k) :
    ∃ f : PlanePolynomial, f ≠ 0 ∧ f.totalDegree ≤ d ∧
      ∀ b, (signCell P (Fin.snoc F f) b).card ≤ P.card / 2^(k+1) := by
  classical
  have he : Fintype.card (Fin k → Bool) = 2^k := by simp
  obtain ⟨f, hf, hdeg, hhalf⟩ := polynomial_bisects (signCell P F) d (by rwa [he])
  refine ⟨f, hf, hdeg, fun b => ?_⟩
  rw [sign_cell_snoc]
  let c (i : Fin k) := b i.castSucc
  have hh : ((signCell P F c).filter (fun p =>
      if b (Fin.last k) then 0 < planeEval f p else planeEval f p < 0)).card ≤
        (signCell P F c).card / 2 := by
    cases hb : b (Fin.last k)
    · simpa [hb] using (hhalf c).2
    · simpa [hb] using (hhalf c).1
  apply hh.trans
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  exact Nat.div_le_div_right (hcap c)

theorem balanced_sign_cells (P : Finset ℝ²) (t : ℕ) :
    ∃ F : Fin (2*t) → PlanePolynomial, (∀ i, F i ≠ 0) ∧
      (∑ i, (F i).totalDegree) ≤ 4 * (2^t - 1) ∧
      ∀ b, (signCell P F b).card ≤ P.card / 2^(2*t) := by
  induction t with
  | zero =>
    refine ⟨fun z => Fin.elim0 z, fun i => Fin.elim0 i, ?_, fun _ => ?_⟩
    · simp
    · simp
      exact card_filter_le _ _
  | succ t ih =>
    obtain ⟨F, hf, hdeg, hcap⟩ := ih
    let d := 2 * 2^t
    have hpow : 2^(2*t) = (2^t : ℕ)^2 := by rw [mul_comm 2 t, pow_mul]
    have hpow' : 2^(2*t+1) = 2 * (2^t : ℕ)^2 := by rw [pow_succ, hpow, mul_comm]
    obtain ⟨f, hf0, hfdeg, hfCap⟩ := sign_cell_refine P F d
      (by rw [hpow]; dsimp [d]; nlinarith [show 0 < (2:ℕ)^t by positivity]) hcap
    obtain ⟨g, hg0, hgdeg, hgCap⟩ := sign_cell_refine P (Fin.snoc F f) d
      (by rw [hpow']; dsimp [d]; nlinarith [show 0 < (2:ℕ)^t by positivity]) hfCap
    rw [show 2*(t+1) = 2*t+1+1 by omega]
    refine ⟨Fin.snoc (Fin.snoc F f) g, ?_, ?_, hgCap⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using hg0
      · rw [Fin.snoc_castSucc]
        refine Fin.lastCases ?_ (fun l => ?_) j
        · simpa only [Fin.snoc_last] using hf0
        · simpa only [Fin.snoc_castSucc] using hf l
    · rw [Fin.sum_univ_castSucc, Fin.snoc_last]
      simp only [Fin.snoc_castSucc]
      rw [Fin.sum_univ_castSucc, Fin.snoc_last]
      simp only [Fin.snoc_castSucc]
      dsimp [d] at hfdeg hgdeg
      rw [pow_succ]
      have hp : 0 < (2 : ℕ)^t := by positivity
      omega

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Set Finset MvPolynomial
open scoped Classical

theorem common_zeros_finset (F G : XYPolynomial) (hF : Irreducible F) (hG : ¬ F ∣ G) :
    ∃ Z : Finset (ℝ × ℝ), Z.card ≤ F.totalDegree * G.totalDegree ∧
      ∀ p : ℝ × ℝ, p ∈ Z ↔ evalXY F p.1 p.2 = 0 ∧ evalXY G p.1 p.2 = 0 := by
  classical
  let Z : Set (ℝ × ℝ) := {p | evalXY F p.1 p.2 = 0 ∧ evalXY G p.1 p.2 = 0}
  have hz : Z.Finite := by
    by_contra hi
    obtain ⟨T, hsub, hcard⟩ := (show Z.Infinite from hi).exists_subset_card_eq
      (F.totalDegree * G.totalDegree + 1)
    have h := common_zeros_irreducible T F G hF hG
      (fun p hp => (hsub hp).1) (fun p hp => (hsub hp).2)
    omega
  let W := hz.toFinset
  have hex (p : ℝ × ℝ) : p ∈ W ↔ p ∈ Z := hz.mem_toFinset
  exact ⟨W, common_zeros_irreducible W F G hF hG (fun p hp => ((hex p).mp hp).1)
    (fun p hp => ((hex p).mp hp).2), hex⟩

theorem irreducible_degree_pos {F : XYPolynomial} (hF : Irreducible F) : 0 < F.totalDegree := by
  apply Nat.pos_of_ne_zero
  intro h
  have hEq := totalDegree_eq_zero_iff_eq_C.mp h
  have hne : F.coeff 0 ≠ 0 := fun hz => hF.ne_zero (hEq.trans (by simp [hz]))
  exact hF.not_isUnit (isUnit_iff_totalDegree_of_isReduced.mpr ⟨isUnit_iff_ne_zero.mpr hne,h⟩)

lemma irreducible_nonzero_partial {F : XYPolynomial} (hF : Irreducible F) :
    pderiv 0 F ≠ 0 ∨ pderiv 1 F ≠ 0 := by
  by_contra! h
  have hzero (i : Fin 2) : pderiv i F = 0 := by
    fin_cases i
    · exact h.1
    · exact h.2
  have heq : F = C (F.coeff 0) := by
    ext e
    by_cases he : e = 0
    · simp [he]
    · rw [coeff_C, if_neg (Ne.symm he)]
      obtain ⟨i, hi⟩ : ∃ i : Fin 2, 0 < e i := by
        by_contra! h
        apply he
        ext j
        exact Nat.eq_zero_of_le_zero (h j)
      let m := e - Finsupp.single i 1
      have hm : m + Finsupp.single i 1 = e := by
        apply tsub_add_cancel_of_le
        exact Finsupp.single_le_iff.mpr hi
      have hcoeff := coeff_pderiv (i := i) F m
      rw [hzero i, coeff_zero, hm] at hcoeff
      exact (mul_eq_zero.mp hcoeff.symm).resolve_right (by positivity)
  exact (irreducible_degree_pos hF).ne' (totalDegree_eq_zero_iff_eq_C.mpr heq)

def polarAxes (swap : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  if swap then (p.2,p.1) else p

lemma polarAxes_involutive (swap : Bool) : Function.Involutive (polarAxes swap) := by
  cases swap <;> intro p <;> rfl

lemma polarAxes_continuous (swap : Bool) : Continuous (polarAxes swap) := by
  cases swap
  · exact continuous_id
  · exact continuous_snd.prodMk continuous_fst

noncomputable def orientedPolynomial (swap : Bool) (F : XYPolynomial) : XYPolynomial :=
  if swap then rename (Equiv.swap (0 : Fin 2) 1) F else F

theorem oriented_eval (F : XYPolynomial) (b : Bool) (p : ℝ × ℝ) :
    evalXY (orientedPolynomial b F) (polarAxes b p).1 (polarAxes b p).2 = evalXY F p.1 p.2 := by
  cases b
  · rfl
  · change eval ![p.2,p.1] (rename (Equiv.swap (0 : Fin 2) 1) F) = _
    rw [eval_rename]
    have he : (![(p.2 : ℝ),p.1] : Fin 2 → ℝ) ∘ Equiv.swap (0 : Fin 2) 1 = ![p.1,p.2] := by
      funext i
      fin_cases i <;> simp
    rw [he]
    rfl

theorem oriented_degree (F : XYPolynomial) (b : Bool) : (orientedPolynomial b F).totalDegree = F.totalDegree := by
  cases b
  · rfl
  · change (rename (Equiv.swap (0 : Fin 2) 1) F).totalDegree = _
    refine le_antisymm (totalDegree_rename_le _ _) ?_
    have h := totalDegree_rename_le (Equiv.swap (0 : Fin 2) 1)
      (rename (Equiv.swap (0 : Fin 2) 1) F)
    rw [rename_rename] at h
    have hEq : (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) ∘ (Equiv.swap (0 : Fin 2) 1) = id := by
      funext i
      exact Equiv.swap_apply_self _ _ _
    rw [hEq, rename_id_apply] at h
    exact h

theorem oriented_irreducible {F : XYPolynomial} (hF : Irreducible F) (b : Bool) :
    Irreducible (orientedPolynomial b F) := by
  cases b
  · exact hF
  · exact (MulEquiv.irreducible_iff (renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)).toRingEquiv.toMulEquiv).mpr hF

theorem choose_orientation {F : XYPolynomial} (hF : Irreducible F) :
    ∃ b : Bool, pderiv 1 (orientedPolynomial b F) ≠ 0 := by
  rcases irreducible_nonzero_partial hF with h | h
  · refine ⟨true, ?_⟩
    change pderiv 1 (rename (Equiv.swap (0 : Fin 2) 1) F) ≠ 0
    have he := pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective (x := (0 : Fin 2)) (p := F)
    have he' : pderiv 1 (rename (Equiv.swap (0 : Fin 2) 1) F) =
        rename (Equiv.swap (0 : Fin 2) 1) (pderiv 0 F) := by
      simpa only [Equiv.swap_apply_left] using he
    rw [he']
    intro he
    apply h
    apply (renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)).injective
    simpa using he
  · exact ⟨false,h⟩

theorem ordinary_curve_charts (F : XYPolynomial) (hF : Irreducible F) :
    ∃ (b : Bool) (B : Finset (ℝ × ℝ)),
      B.card ≤ F.totalDegree^2 ∧ pderiv 1 (orientedPolynomial b F) ≠ 0 ∧
      (∀ p : ℝ × ℝ, evalXY F p.1 p.2 = 0 → p ∉ B →
        polarAxes b p ∈ regCurve (orientedPolynomial b F)) ∧
      (∀ p ∈ B, evalXY F p.1 p.2 = 0) := by
  classical
  obtain ⟨b, hder⟩ := choose_orientation hF
  let G := orientedPolynomial b F
  have hG := oriented_irreducible hF b
  have hdiv : ¬ G ∣ pderiv 1 G := fun h =>
    (not_le_of_gt (pderiv_degree_drop G 1 hder)) (totalDegree_le_of_dvd_of_isDomain h hder)
  obtain ⟨Z, hZ, hz⟩ := common_zeros_finset G (pderiv 1 G) hG hdiv
  let B := Z.image (polarAxes b)
  have hdeg : G.totalDegree = F.totalDegree := oriented_degree F b
  have hcard : B.card ≤ F.totalDegree^2 := by
    apply Finset.card_image_le.trans (hZ.trans ?_)
    rw [sq, ← hdeg]
    apply Nat.mul_le_mul_left
    exact (pderiv_degree_drop G 1 hder).le
  refine ⟨b,B,hcard,hder,?_,?_⟩
  · intro p hp hn
    have hg : evalXY G (polarAxes b p).1 (polarAxes b p).2 = 0 := (oriented_eval F b p).trans hp
    refine ⟨hg,fun hd => hn ?_⟩
    exact Finset.mem_image.mpr ⟨polarAxes b p, (hz _).mpr ⟨hg,hd⟩,polarAxes_involutive b p⟩
  · intro p hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
    have he := ((hz _).mp hv).1
    rw [← oriented_eval F b (polarAxes b v), polarAxes_involutive b v]
    exact he

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Finset
open scoped Classical

noncomputable def rankAt (X : Finset ℝ) (x : ℝ) : ℕ :=
  if hx : x ∈ X then ((X.orderIsoOfFin rfl).symm ⟨x, hx⟩).val else 0

lemma rankAt_lt {X : Finset ℝ} {x : ℝ} (hx : x ∈ X) : rankAt X x < X.card := by
  simpa only [rankAt, dif_pos hx] using ((X.orderIsoOfFin rfl).symm ⟨x,hx⟩).isLt

lemma rankAt_strict_iff {X : Finset ℝ} {x y : ℝ} (hx : x ∈ X) (hy : y ∈ X) :
    rankAt X x < rankAt X y ↔ x < y := by
  simp only [rankAt, dif_pos hx, dif_pos hy]
  exact (X.orderIsoOfFin rfl).symm.lt_iff_lt

lemma rankAt_injOn (X : Finset ℝ) : Set.InjOn (rankAt X) X := by
  intro x hx y hy he
  rcases lt_trichotomy x y with h | h | h
  · exact False.elim ((ne_of_lt ((rankAt_strict_iff hx hy).mpr h)) he)
  · exact h
  · exact False.elim ((ne_of_lt ((rankAt_strict_iff hy hx).mpr h)) he.symm)

lemma exists_rankAt (X : Finset ℝ) {n : ℕ} (hn : n < X.card) :
    ∃ x ∈ X, rankAt X x = n := by
  let i : Fin X.card := ⟨n, hn⟩
  let z := (X.orderIsoOfFin rfl) i
  refine ⟨z.val, z.property, ?_⟩
  rw [rankAt, dif_pos z.property]
  change ((X.orderIsoOfFin rfl).symm z).val = n
  rw [show z = (X.orderIsoOfFin rfl) i from rfl, OrderIso.symm_apply_apply]

noncomputable def orderedCuts (X : Finset ℝ) (g : ℕ) : Finset ℝ :=
  X.filter fun x => 0 < rankAt X x ∧ rankAt X x % g = 0

noncomputable def orderedChunk (X : Finset ℝ) (g : ℕ) (x : ℝ) : ℕ :=
  rankAt X x / g

theorem ordered_cuts_size (X : Finset ℝ) (g : ℕ) (hg : 0 < g) :
    (orderedCuts X g).card ≤ X.card/g := by
  classical
  rw [← card_range (X.card/g)]
  let q (x : ℝ) := orderedChunk X g x
  have hrep (x : ℝ) (hx : x ∈ orderedCuts X g) :
      rankAt X x = q x * g := by
    have hm := (mem_filter.mp hx).2.2
    have hh := Nat.div_add_mod (rankAt X x) g
    rw [hm, add_zero, mul_comm] at hh
    exact hh.symm
  have hpos (x : ℝ) (hx : x ∈ orderedCuts X g) : 0 < q x := by
    by_contra! h
    have hz : q x = 0 := by omega
    have hr := hrep x hx
    rw [hz, zero_mul] at hr
    exact (Nat.ne_of_gt (mem_filter.mp hx).2.1) hr
  apply card_le_card_of_injOn (fun x => q x - 1)
  · intro x hx
    apply mem_range.mpr
    change q x - 1 < X.card / g
    have hl := Nat.div_le_div_right (rankAt_lt (mem_filter.mp hx).1).le (c := g)
    change q x ≤ X.card/g at hl
    have := hpos x hx
    omega
  · intro x hx y hy h
    apply rankAt_injOn X (mem_filter.mp hx).1 (mem_filter.mp hy).1
    change q x - 1 = q y - 1 at h
    have hx' := hpos x hx
    have hy' := hpos y hy
    have hxy : q x = q y := by omega
    rw [hrep x hx, hrep y hy, hxy]

theorem ordered_chunk_size (X : Finset ℝ) (g i : ℕ) (hg : 0 < g) :
    (X.filter fun x => orderedChunk X g x = i).card ≤ g := by
  classical
  have hgcard : (range g).card = g := card_range _
  apply (le_trans ?_ hgcard.le)
  apply card_le_card_of_injOn (fun x => rankAt X x % g)
  · intro x _
    exact mem_range.mpr (Nat.mod_lt _ hg)
  · intro x hx y hy he
    obtain ⟨hx, hx'⟩ := mem_filter.mp hx
    obtain ⟨hy, hy'⟩ := mem_filter.mp hy
    have hx'' := Nat.div_add_mod (rankAt X x) g
    have hy'' := Nat.div_add_mod (rankAt X y) g
    change rankAt X x / g = i at hx'
    change rankAt X y / g = i at hy'
    change rankAt X x % g = rankAt X y % g at he
    rw [hx', he] at hx''
    rw [hy'] at hy''
    exact rankAt_injOn X hx hy (hx''.symm.trans hy'')

theorem ordered_chunk_same_of_no_cut_between {X : Finset ℝ} {g : ℕ} (hg : 0 < g)
    {x y : ℝ} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≤ y) (hy' : y ∉ orderedCuts X g)
    (hno : ∀ z ∈ orderedCuts X g, ¬ (x < z ∧ z < y)) :
    orderedChunk X g x = orderedChunk X g y := by
  classical
  let a := rankAt X x
  let b := rankAt X y
  have hab : a ≤ b := by
    rcases hxy.lt_or_eq with h | rfl
    · exact ((rankAt_strict_iff hx hy).mpr h).le
    · rfl
  change a/g = b/g
  have hdiv : a/g ≤ b/g := Nat.div_le_div_right hab
  by_contra h
  let t := (a/g+1)*g
  have ha : a < t := (Nat.div_lt_iff_lt_mul hg).mp (by omega)
  have hb : t ≤ b := (Nat.le_div_iff_mul_le hg).mp (by omega)
  have htb : t < X.card := hb.trans_lt (rankAt_lt hy)
  obtain ⟨z, hz, hr⟩ := exists_rankAt X htb
  have htz : 0 < t := by dsimp [t]; positivity
  have htm : t % g = 0 := by simp [t]
  have hzc : z ∈ orderedCuts X g := mem_filter.mpr ⟨hz, by rw [hr]; exact ⟨htz,htm⟩⟩
  have hxb : x < z := (rankAt_strict_iff hx hz).mp (by rw [hr]; exact ha)
  have hyb : t < b := by
    apply lt_of_le_of_ne hb
    intro he
    have hey : z = y := rankAt_injOn X hz hy (hr.trans he)
    exact hy' (hey ▸ hzc)
  have hzb : z < y := (rankAt_strict_iff hz hy).mp (by rw [hr]; exact hyb)
  exact hno z hzc ⟨hxb,hzb⟩

theorem card_image_le_if_gap_colors {α β : Type*} (P : Finset α) (B : Finset ℝ)
    (x : α → ℝ) (f : α → β)
    (h : ∀ p ∈ P, ∀ q ∈ P, ((B.filter fun z => z < x p).card) =
      ((B.filter fun z => z < x q).card) → f p = f q) :
    (P.image f).card ≤ B.card + 1 := by
  classical
  let C := P.image f
  have hh (c : C) : ∃ p ∈ P, f p = c.val := mem_image.mp c.property
  let p (c : C) := (hh c).choose
  have hp (c : C) : p c ∈ P ∧ f (p c) = c.val := (hh c).choose_spec
  let j (c : C) := (B.filter fun z => z < x (p c)).card
  have hinj : Function.Injective j := by
    intro c c' he
    exact Subtype.ext ((hp c).2.symm.trans ((h _ (hp c).1 _ (hp c').1 he).trans (hp c').2))
  have hcard : C.attach.card ≤ (range (B.card+1)).card := by
    apply card_le_card_of_injOn j
    · intro c _
      exact mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _))
    · exact hinj.injOn
  simpa only [card_attach, card_range] using hcard

lemma no_inside_of_gap_eq {B : Finset ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hgap : (B.filter (fun z => z < x)).card = (B.filter (fun z => z < y)).card) :
    ∀ z ∈ B, ¬ (x < z ∧ z < y) := by
  classical
  have hsub : B.filter (fun z => z < x) ⊆ B.filter (fun z => z < y) :=
    fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans_le hxy⟩
  have he := eq_of_subset_of_card_le hsub hgap.ge
  intro z hz h
  have hm : z ∈ B.filter (fun z => z < x) := he ▸ mem_filter.mpr ⟨hz, h.2⟩
  exact (not_lt_of_gt h.1) (mem_filter.mp hm).2

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Set Finset
open scoped Classical

lemma sum_div_le_of_sum_le {α : Type*} (s : Finset α) (f : α → ℕ) {n g : ℕ}
    (hg : 0 < g) (h : ∑ x ∈ s, f x ≤ n) : (∑ x ∈ s, f x / g) ≤ n / g := by
  apply (Nat.le_div_iff_mul_le hg).mpr
  rw [sum_mul]
  exact (sum_le_sum fun x _ => (Nat.le_div_iff_mul_le hg).mp le_rfl).trans h

theorem split_regular_curve (F : XYPolynomial) (P : Finset (ℝ × ℝ)) (g : ℕ)
    (hg : 0 < g) (hP : ∀ p ∈ P, p ∈ regCurve F) :
    ∃ (B : Finset (ℝ × ℝ)) (color : ℝ × ℝ → (Set (ℝ × ℝ)) × ℕ),
      B ⊆ P ∧ B.card ≤ P.card / g ∧
      (P.image color).card ≤ (P.image (connectedComponentIn (regCurve F))).card + P.card / g ∧
      (∀ i, (P.filter fun p => color p = i).card ≤ g) ∧
      (∀ U : Set (ℝ × ℝ), U ⊆ regCurve F \ (↑B : Set (ℝ × ℝ)) → IsPreconnected U →
        ∀ p ∈ P, ∀ q ∈ P, p ∈ U → q ∈ U → color p = color q) := by
  classical
  let S := regCurve F
  let comp := connectedComponentIn S
  let C := P.image comp
  let parts (U : Set (ℝ × ℝ)) := P.filter fun p => comp p = U
  let coords (U : Set (ℝ × ℝ)) := (parts U).image Prod.fst
  let cut (U : Set (ℝ × ℝ)) := (parts U).filter fun p => p.1 ∈ orderedCuts (coords U) g
  let B := C.biUnion cut
  let color (p : ℝ × ℝ) := (comp p, orderedChunk (coords (comp p)) g p.1)
  have hparts {U : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ parts U) : p ∈ U := by
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
    rw [← he]
    exact mem_connectedComponentIn (hP _ hp)
  have hcoordsInj (U : Set (ℝ × ℝ)) : InjOn Prod.fst (parts U : Set (ℝ × ℝ)) := by
    by_cases h : U ∈ C
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      exact (proj_injOn_preconnected_graph (regCurve_locallyGraph F) isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _)).mono (fun _ hu => hparts hu)
    · intro p hp q hq _
      exact (h ((Finset.mem_filter.mp hp).2 ▸ Finset.mem_image_of_mem comp (Finset.mem_filter.mp hp).1)).elim
  have hcoordCard (U : Set (ℝ × ℝ)) : (coords U).card = (parts U).card :=
    card_image_of_injOn (hcoordsInj U)
  have hBsub : B ⊆ P := by
    intro p hp
    obtain ⟨U, _, hp⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hsum : ∑ U ∈ C, (parts U).card = P.card :=
    (Finset.card_eq_sum_card_fiberwise (f := comp) (fun _ h => Finset.mem_image_of_mem _ h)).symm
  have hdiv : (∑ U ∈ C, (parts U).card / g) ≤ P.card / g :=
    sum_div_le_of_sum_le C _ hg hsum.le
  refine ⟨B, color, hBsub, ?_, ?_, ?_, ?_⟩
  · calc
      B.card ≤ ∑ U ∈ C, (cut U).card := Finset.card_biUnion_le
      _ ≤ ∑ U ∈ C, (parts U).card / g := by
        apply sum_le_sum
        intro U _
        have hi : (cut U).card ≤ (orderedCuts (coords U) g).card := by
          apply card_le_card_of_injOn Prod.fst
          · intro p hp
            exact (Finset.mem_filter.mp hp).2
          · exact (hcoordsInj U).mono (Finset.filter_subset _ _)
        exact hi.trans ((ordered_cuts_size _ _ hg).trans_eq (congrArg (· / g) (hcoordCard U)))
      _ ≤ _ := hdiv
  · let L (U : Set (ℝ × ℝ)) := (range ((parts U).card / g + 1)).image
      (fun i => (U,i))
    have hsubset : P.image color ⊆ C.biUnion L := by
      intro i hi
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
      have hp' : p ∈ parts (comp p) := Finset.mem_filter.mpr ⟨hp,rfl⟩
      have hpx := Finset.mem_image_of_mem Prod.fst hp'
      have hlt : orderedChunk (coords (comp p)) g p.1 ≤ (parts (comp p)).card / g := by
        exact (Nat.div_le_div_right (rankAt_lt hpx).le).trans_eq (congrArg (·/g) (hcoordCard _))
      exact Finset.mem_biUnion.mpr ⟨comp p, Finset.mem_image_of_mem _ hp,
        Finset.mem_image.mpr ⟨_, mem_range.mpr (Nat.lt_succ_of_le hlt), rfl⟩⟩
    calc
      _ ≤ (C.biUnion L).card := card_le_card hsubset
      _ ≤ ∑ U ∈ C, (L U).card := Finset.card_biUnion_le
      _ ≤ ∑ U ∈ C, ((parts U).card/g+1) := by
        apply sum_le_sum
        intro _ _
        exact Finset.card_image_le.trans_eq (card_range _)
      _ ≤ _ := by rw [sum_add_distrib]; simpa [add_comm] using Nat.add_le_add_right hdiv C.card
  · rintro ⟨U,i⟩
    have hh : (P.filter fun p => color p = (U,i)).card ≤
        ((coords U).filter fun x => orderedChunk (coords U) g x = i).card := by
      apply card_le_card_of_injOn Prod.fst
      · intro p hp
        obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
        have hU : comp p = U := congrArg Prod.fst he
        have hi : orderedChunk (coords (comp p)) g p.1 = i := congrArg Prod.snd he
        rw [hU] at hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp,hU⟩),hi⟩
      · intro p hp q hq he
        have h₁ : p ∈ parts U := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
          congrArg Prod.fst (Finset.mem_filter.mp hp).2⟩
        have h₂ : q ∈ parts U := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,
          congrArg Prod.fst (Finset.mem_filter.mp hq).2⟩
        exact hcoordsInj U h₁ h₂ he
    exact hh.trans (ordered_chunk_size _ _ _ hg)
  · intro U hU hpre p hp q hq hpU hqU
    have hUS : U ⊆ S := fun _ h => (hU h).1
    have hUC : U ⊆ comp p := hpre.subset_connectedComponentIn hpU hUS
    have he : comp p = comp q := connectedComponentIn_eq (hUC hqU)
    have hcomp (r : ℝ × ℝ) (hr : r ∈ P) (hrU : r ∈ U) : r ∈ parts (comp p) :=
      Finset.mem_filter.mpr ⟨hr, (connectedComponentIn_eq (hUC hrU)).symm⟩
    have hx (r : ℝ × ℝ) (hr : r ∈ P) (hrU : r ∈ U) : r.1 ∈ coords (comp p) :=
      Finset.mem_image_of_mem _ (hcomp r hr hrU)
    have hnc (r : ℝ × ℝ) (hr : r ∈ P) (hrU : r ∈ U) : r.1 ∉ orderedCuts (coords (comp p)) g := by
      intro h'
      exact (hU hrU).2 (Finset.mem_biUnion.mpr ⟨comp p, Finset.mem_image_of_mem _ hp,
        Finset.mem_filter.mpr ⟨hcomp r hr hrU,h'⟩⟩)
    have hno (r s : ℝ × ℝ) (hr : r ∈ U) (hs : s ∈ U) :
        ∀ z ∈ orderedCuts (coords (comp p)) g, ¬ (r.1 < z ∧ z < s.1) := by
      intro z hz hzs
      have hz' := (Finset.mem_filter.mp hz).1
      obtain ⟨v,hv,hvz⟩ := Finset.mem_image.mp hz'
      have hords := isPreconnected_iff_ordConnected.mp (hpre.image _ continuous_fst.continuousOn)
      obtain ⟨w,hw,hwz⟩ := hords.out (mem_image_of_mem _ hr) (mem_image_of_mem _ hs)
        (show z ∈ Icc r.1 s.1 from ⟨hzs.1.le,hzs.2.le⟩)
      have hi := proj_injOn_preconnected_graph (regCurve_locallyGraph F) isPreconnected_connectedComponentIn
        (connectedComponentIn_subset S p)
      have heq : v = w := hi (hparts hv) (hUC hw) (hvz.trans hwz.symm)
      have hvB : v ∈ B := Finset.mem_biUnion.mpr ⟨comp p, Finset.mem_image_of_mem _ hp,
        Finset.mem_filter.mpr ⟨hv, hvz ▸ hz⟩⟩
      exact (hU hw).2 (heq ▸ hvB)
    apply Prod.ext he
    change orderedChunk (coords (comp p)) g p.1 = orderedChunk (coords (comp q)) g q.1
    rw [← he]
    rcases le_total p.1 q.1 with h | h
    · exact ordered_chunk_same_of_no_cut_between hg (hx p hp hpU) (hx q hq hqU) h
        (hnc q hq hqU) (hno p q hpU hqU)
    · exact (ordered_chunk_same_of_no_cut_between hg (hx q hq hqU) (hx p hp hpU) h
        (hnc p hp hpU) (hno q p hqU hpU)).symm

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Set Filter
open scoped Topology

theorem preconnected_segment_in_graph {S U : Set (ℝ × ℝ)} (hS : LocallyGraph S)
    (hU : IsPreconnected U) (hsub : U ⊆ S) {p q : ℝ × ℝ}
    (hp : p ∈ U) (hq : q ∈ U) (hle : p.1 ≤ q.1) :
    ∃ J : Set (ℝ × ℝ), J ⊆ U ∧ IsPreconnected J ∧ p ∈ J ∧ q ∈ J ∧
      ∀ z ∈ J, z.1 ∈ Icc p.1 q.1 := by
  obtain ⟨I, f, _, hIc, hpI, hqI, hf, hfs, hpf, hqf⟩ :=
    graph_join_on_preconnected hS hU hsub hp hq
  let C := connectedComponentIn S p
  have hUC : U ⊆ C := hU.subset_connectedComponentIn hp hsub
  have hCinj : InjOn Prod.fst C := proj_injOn_preconnected_graph hS
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
  let g (x : ℝ) := (x, f x)
  have hgc : ContinuousOn g I := continuous_id.continuousOn.prodMk hf
  have hp' : g p.1 = p := Prod.ext rfl hpf.symm
  have hq' : g q.1 = q := Prod.ext rfl hqf.symm
  have hpre : IsPreconnected (g '' I) := (isPreconnected_iff_ordConnected.mpr hIc).image _ hgc
  have hgC : g '' I ⊆ C :=
    hpre.subset_connectedComponentIn ⟨p.1, hpI, hp'⟩ (image_subset_iff.mpr hfs)
  have hinterval : Icc p.1 q.1 ⊆ I := hIc.out hpI hqI
  let J := g '' Icc p.1 q.1
  refine ⟨J, ?_, isPreconnected_Icc.image _ (hgc.mono hinterval),
    ⟨p.1, ⟨le_rfl, hle⟩, hp'⟩, ⟨q.1, ⟨hle, le_rfl⟩, hq'⟩, ?_⟩
  · rintro z ⟨x,hx,rfl⟩
    have him := isPreconnected_iff_ordConnected.mp (hU.image _ continuous_fst.continuousOn)
    have hxU := him.out (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) hx
    obtain ⟨w,hw,he⟩ := hxU
    have hw' : w = g x := hCinj (hUC hw) (hgC ⟨x, hinterval hx, rfl⟩) he
    exact hw' ▸ hw
  · rintro _ ⟨x,hx,rfl⟩
    exact hx

open scoped Classical in
theorem colors_on_cut_graph {S U : Set (ℝ × ℝ)} (hS : LocallyGraph S)
    (hU : IsPreconnected U) (hsub : U ⊆ S) {α : Type*}
    (P B : Finset (ℝ × ℝ)) (color : ℝ × ℝ → α)
    (hP : ∀ p ∈ P, p ∈ U ∧ p ∉ B)
    (hB : ∀ p ∈ B, p ∈ U)
    (hcol : ∀ J : Set (ℝ × ℝ), J ⊆ U \ ↑B → IsPreconnected J →
      ∀ p ∈ P, ∀ q ∈ P, p ∈ J → q ∈ J → color p = color q) :
    (P.image color).card ≤ B.card + 1 := by
  classical
  let E := B.image Prod.fst
  apply (card_image_le_if_gap_colors P E Prod.fst color ?_).trans
    (Nat.succ_le_succ Finset.card_image_le)
  intro p hp q hq he
  have hi := proj_injOn_preconnected_graph hS hU hsub
  have step (p q : ℝ × ℝ) (hp : p ∈ P) (hq : q ∈ P) (hle : p.1 ≤ q.1)
      (he : (E.filter fun z => z < p.1).card = (E.filter fun z => z < q.1).card) :
      color p = color q := by
    obtain ⟨J, hJU, hJ, hpJ, hqJ, hrange⟩ :=
      preconnected_segment_in_graph hS hU hsub (hP p hp).1 (hP q hq).1 hle
    apply hcol J ?_ hJ p hp q hq hpJ hqJ
    intro z hz
    refine ⟨hJU hz, ?_⟩
    intro hzB
    have hzB' : z ∈ B := hzB
    have hr := hrange z hz
    have ha : p.1 ≠ z.1 := by
      intro h
      exact (hP p hp).2 (hi (hP p hp).1 (hB z hzB') h ▸ hzB')
    have hb : z.1 ≠ q.1 := by
      intro h
      exact (hP q hq).2 (hi (hB z hzB') (hP q hq).1 h ▸ hzB')
    exact no_inside_of_gap_eq hle he z.1 (Finset.mem_image_of_mem _ hzB')
      ⟨lt_of_le_of_ne hr.1 ha, lt_of_le_of_ne hr.2 hb⟩
  rcases le_total p.1 q.1 with h | h
  · exact step p q hp hq h he
  · exact (step q p hq hp h he.symm).symm

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Set Finset MvPolynomial
open scoped Classical

lemma totalDegree_sum_bound {α : Type*} (s : Finset α) (f : α → XYPolynomial)
    (d : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (totalDegree_add _ _).trans
      (max_le (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma totalDegree_prod_bound {α : Type*} (s : Finset α) (f : α → XYPolynomial) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

lemma strict_sign_patterns_bound {ι : Type*} [Fintype ι] [DecidableEq (ι → Bool)] (f : ι → XYPolynomial)
    (P : Finset (ℝ × ℝ)) (hP : ∀ p ∈ P, ∀ i, evalXY (f i) p.1 p.2 ≠ 0) :
    (P.image (polySigns f)).card ≤ 2 * (2 * ((∑ i, (f i).totalDegree) + 1)) ^ 2 := by
  classical
  let Q := ∏ i, f i
  let d := ∑ i, (f i).totalDegree
  have hdeg : Q.totalDegree ≤ d := totalDegree_prod_bound Finset.univ f
  have hne (p : ℝ × ℝ) (hp : p ∈ P) : evalXY Q p.1 p.2 ≠ 0 := by
    simp only [Q, evalXY, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hP p hp i
  have hfactor (p : ℝ × ℝ) (hp : evalXY Q p.1 p.2 ≠ 0) (i : ι) : evalXY (f i) p.1 p.2 ≠ 0 := by
    simp only [Q, evalXY, map_prod] at hp
    exact Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ i)
  let A := P.filter fun p => 0 < evalXY Q p.1 p.2
  let B := P.filter fun p => evalXY Q p.1 p.2 < 0
  have hsplit : P = A ∪ B := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_or_gt_of_ne (hne p hp) with h | h
      · exact Or.inr ⟨hp, h⟩
      · exact Or.inl ⟨hp, h⟩
    · rintro (⟨hp,_⟩ | ⟨hp,_⟩) <;> exact hp
  have hA := positive_region_signs_bound f A Q d hdeg
    (fun p hp => (Finset.mem_filter.mp hp).2) (fun p hp => hfactor p hp.ne')
  have hB := positive_region_signs_bound f B (-Q) d (by simpa only [totalDegree_neg] using hdeg)
    (fun p hp => by
      simp only [evalXY, map_neg, Left.neg_pos_iff]
      exact (Finset.mem_filter.mp hp).2)
    (fun p hp => by
      simp only [evalXY, map_neg, Left.neg_pos_iff] at hp
      exact hfactor p hp.ne)
  calc
    _ ≤ (A.image (polySigns f)).card + (B.image (polySigns f)).card := by
      rw [hsplit, Finset.image_union]
      exact Finset.card_union_le _ _
    _ ≤ _ := by
      change _ ≤ 2 * (2 * (d + 1))^2
      rw [two_mul]
      exact Nat.add_le_add hA hB

noncomputable def clearPullback (A B D F : XYPolynomial) : XYPolynomial :=
  ∑ e ∈ F.support, C (F.coeff e) * A ^ (e 0) * B ^ (e 1) * D ^ (2*F.totalDegree - (e 0+e 1))

lemma exponents_le_degree (F : XYPolynomial) {e : Fin 2 →₀ ℕ} (he : e ∈ F.support) :
    e 0 + e 1 ≤ F.totalDegree := by
  have h := le_totalDegree he
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
  exact h

lemma clearPullback_degree (A B D F : XYPolynomial)
    (hA : A.totalDegree ≤ 1) (hB : B.totalDegree ≤ 1) (hD : D.totalDegree ≤ 1) :
    (clearPullback A B D F).totalDegree ≤ 2 * F.totalDegree := by
  apply totalDegree_sum_bound
  intro e he
  have h₁ : (A ^ e 0).totalDegree ≤ e 0 := by
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e 0) hA)
  have h₂ : (B ^ e 1).totalDegree ≤ e 1 := by
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e 1) hB)
  have h₃ : (D ^ (2*F.totalDegree-(e 0+e 1))).totalDegree ≤ 2*F.totalDegree-(e 0+e 1) := by
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left _ hD)
  have hsum := exponents_le_degree F he
  have hc : (C (F.coeff e) * A^e 0).totalDegree ≤ e 0 :=
    (totalDegree_mul _ _).trans (by simpa using h₁)
  have hab : (C (F.coeff e) * A^e 0 * B^e 1).totalDegree ≤ e 0 + e 1 :=
    (totalDegree_mul _ _).trans (Nat.add_le_add hc h₂)
  exact (totalDegree_mul _ _).trans ((Nat.add_le_add hab h₃).trans (by omega))

lemma clearPullback_eval (A B D F : XYPolynomial) (p : ℝ × ℝ)
    (hD : evalXY D p.1 p.2 ≠ 0) :
    evalXY (clearPullback A B D F) p.1 p.2 =
      (evalXY D p.1 p.2)^(2*F.totalDegree) *
        evalXY F (evalXY A p.1 p.2 / evalXY D p.1 p.2) (evalXY B p.1 p.2 / evalXY D p.1 p.2) := by
  let a := evalXY A p.1 p.2
  let b := evalXY B p.1 p.2
  let d := evalXY D p.1 p.2
  have hd : d ≠ 0 := hD
  have he : evalXY F (a/d) (b/d) =
      ∑ e ∈ F.support, F.coeff e * ((a/d)^(e 0)*(b/d)^(e 1)) := by
    rw [evalXY, eval_eq']
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [he, mul_sum]
  simp only [clearPullback, evalXY, map_sum, map_mul, map_pow, eval_C]
  apply sum_congr rfl
  intro e he
  change F.coeff e * a^e 0 * b^e 1 * d^(2*F.totalDegree-(e 0+e 1)) =
    d^(2*F.totalDegree) * (F.coeff e * ((a/d)^e 0 * (b/d)^e 1))
  rw [div_pow, div_pow]
  have hde : 2*F.totalDegree - (e 0+e 1) + (e 0+e 1) = 2*F.totalDegree := by
    have := exponents_le_degree F he
    omega
  nth_rw 2 [← hde]
  rw [pow_add d _ (e 0+e 1), pow_add d (e 0) (e 1)]
  field_simp

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Set Finset MvPolynomial
open scoped Classical

lemma eval_eq_zero_of_dvd {F G : XYPolynomial} (h : F ∣ G) {p : ℝ × ℝ}
    (hp : evalXY F p.1 p.2 = 0) : evalXY G p.1 p.2 = 0 := by
  obtain ⟨H,rfl⟩ := h
  simp only [evalXY, map_mul]
  change evalXY F p.1 p.2 * evalXY H p.1 p.2 = 0
  rw [hp, zero_mul]

theorem polynomial_curve_exceptions {ι : Type*} [Fintype ι]
    (F : XYPolynomial) (hF : Irreducible F) (G : ι → XYPolynomial) :
    ∃ B : Finset (ℝ × ℝ), B.card ≤ F.totalDegree * (∑ i, (G i).totalDegree) ∧
      ∀ p : ℝ × ℝ, evalXY F p.1 p.2 = 0 → p ∉ B →
        ∀ i, evalXY (G i) p.1 p.2 = 0 ↔ F ∣ G i := by
  classical
  have hx (i : ι) : ∃ Z : Finset (ℝ × ℝ), Z.card ≤ F.totalDegree * (G i).totalDegree ∧
      ∀ p, p ∈ Z ↔ ¬F ∣ G i ∧ evalXY F p.1 p.2 = 0 ∧ evalXY (G i) p.1 p.2 = 0 := by
    by_cases hd : F ∣ G i
    · exact ⟨∅, by simp, fun _ => by simp [hd]⟩
    · obtain ⟨Z, hZ, hZ'⟩ := common_zeros_finset F (G i) hF hd
      exact ⟨Z,hZ,fun p => by simpa only [hd, not_false_eq_true, true_and] using hZ' p⟩
  choose H hH using hx
  let B := Finset.univ.biUnion H
  refine ⟨B, ?_, fun p hp hn i => ?_⟩
  · calc
      _ ≤ ∑ i, (H i).card := Finset.card_biUnion_le
      _ ≤ ∑ i, F.totalDegree * (G i).totalDegree := sum_le_sum fun i _ => (hH i).1
      _ = _ := (mul_sum ..).symm
  · refine ⟨fun h => ?_, fun hd => eval_eq_zero_of_dvd hd hp⟩
    by_contra hd
    exact hn (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ((hH i).2 p).mpr ⟨hd,hp,h⟩⟩)

noncomputable def rationalXY (A B D : XYPolynomial) (p : ℝ × ℝ) : ℝ × ℝ :=
  (evalXY A p.1 p.2 / evalXY D p.1 p.2, evalXY B p.1 p.2 / evalXY D p.1 p.2)

lemma rationalXY_continuousOn (A B D : XYPolynomial) :
    ContinuousOn (rationalXY A B D) {p | evalXY D p.1 p.2 ≠ 0} := by
  apply ContinuousOn.prodMk
  · exact (evalXY_cont A).continuousOn.div (evalXY_cont D).continuousOn (fun _ h => h)
  · exact (evalXY_cont B).continuousOn.div (evalXY_cont D).continuousOn (fun _ h => h)

lemma rational_pullback_zeros {A B D Q : XYPolynomial} {p : ℝ × ℝ}
    (hp : evalXY D p.1 p.2 ≠ 0) :
    evalXY (clearPullback A B D Q) p.1 p.2 = 0 ↔
      evalXY Q (rationalXY A B D p).1 (rationalXY A B D p).2 = 0 := by
  rw [clearPullback_eval _ _ _ _ _ hp, mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ hp)

structure BoundaryColorData (P : Finset (ℝ × ℝ)) {ι κ γ : Type*}
    (F : ι → XYPolynomial) (factors : κ → XYPolynomial)
    (bad : Finset (ℝ × ℝ)) (color : ℝ × ℝ → γ) : Prop where
  sign_stable : ∀ x ∈ P, ∀ y ∈ P,
    x ∉ bad → y ∉ bad → (∀ i, evalXY (F i) x.1 x.2 ≠ 0) →
    (∀ i, evalXY (F i) y.1 y.2 ≠ 0) →
    polySigns F x = polySigns F y → color x = color y
  factor_cover : ∀ x ∈ P, (∃ i, evalXY (F i) x.1 x.2 = 0) → ∃ j, evalXY (factors j) x.1 x.2 = 0
  curve_stable : ∀ j (W : Set (ℝ × ℝ)), IsPreconnected W →
    (∀ x ∈ W, x ∉ bad ∧ evalXY (factors j) x.1 x.2 = 0) →
    ∀ x ∈ P, ∀ y ∈ P, x ∈ W → y ∈ W → color x = color y

lemma rational_target_color_const {ι κ γ : Type*} [Fintype ι] [Fintype κ]
    (P : Finset (ℝ × ℝ)) (F : ι → XYPolynomial) (factors : κ → XYPolynomial)
    (bad : Finset (ℝ × ℝ)) (color : ℝ × ℝ → γ)
    (hdata : BoundaryColorData P F factors bad color)
    (A B D : XYPolynomial) (Q : XYPolynomial) (J : Set (ℝ × ℝ))
    (hJ : IsPreconnected J)
    (hD : ∀ x ∈ J, evalXY D x.1 x.2 ≠ 0)
    (hB : ∀ x ∈ J, rationalXY A B D x ∉ bad)
    (hpol : ∀ x ∈ J, ∀ i, evalXY (clearPullback A B D (F i)) x.1 x.2 = 0 ↔
      Q ∣ clearPullback A B D (F i))
    (hfac : ∀ x ∈ J, ∀ i, evalXY (clearPullback A B D (factors i)) x.1 x.2 = 0 ↔
      Q ∣ clearPullback A B D (factors i))
    {u v : ℝ × ℝ} (hu : u ∈ J) (hv : v ∈ J)
    (huP : rationalXY A B D u ∈ P) (hvP : rationalXY A B D v ∈ P) :
    color (rationalXY A B D u) = color (rationalXY A B D v) := by
  classical
  let r := rationalXY A B D
  let W := r '' J
  have hW : IsPreconnected W := hJ.image _ ((rationalXY_continuousOn _ _ _).mono hD)
  have huW : r u ∈ W := Set.mem_image_of_mem _ hu
  have hvW : r v ∈ W := Set.mem_image_of_mem _ hv
  by_cases h : ∃ i, evalXY (F i) (r u).1 (r u).2 = 0
  · obtain ⟨j,hj⟩ := hdata.factor_cover (r u) huP h
    have hh : Q ∣ clearPullback A B D (factors j) :=
      (hfac u hu j).mp ((rational_pullback_zeros (hD u hu)).mpr hj)
    apply hdata.curve_stable j W hW _ (r u) huP (r v) hvP huW hvW
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hB x hx, (rational_pullback_zeros (hD x hx)).mp ((hfac x hx j).mpr hh)⟩
  · have hnone (y : ℝ × ℝ) (hy : y ∈ W) (i : ι) : evalXY (F i) y.1 y.2 ≠ 0 := by
      obtain ⟨x,hx,rfl⟩ := hy
      intro he
      have hh := (hpol x hx i).mp ((rational_pullback_zeros (hD x hx)).mpr he)
      exact h ⟨i, (rational_pullback_zeros (hD u hu)).mp ((hpol u hu i).mpr hh)⟩
    exact hdata.sign_stable (r u) huP (r v) hvP (hB u hu) (hB v hv) (hnone _ huW)
      (hnone _ hvW) (polySigns_eq_of_preconnected F W hW hnone huW hvW)

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Set Finset MvPolynomial
open scoped Classical

lemma totalDegree_prod_eq_of_nonzero {α : Type*} (S : Finset α) (f : α → XYPolynomial)
    (hn : ∀ i ∈ S, f i ≠ 0) : (∏ i ∈ S, f i).totalDegree = ∑ i ∈ S, (f i).totalDegree := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have hs : ∀ j ∈ S, f j ≠ 0 := fun j hj => hn j (Finset.mem_insert_of_mem hj)
    rw [prod_insert hi, totalDegree_mul_of_isDomain (hn i (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr hs), ih hs, sum_insert hi]

theorem factor_cover_of_nonzero_polynomials {ι : Type*} [Fintype ι]
    (F : ι → XYPolynomial) (hF : ∀ i, F i ≠ 0) :
    ∃ K : Finset XYPolynomial,
      (∀ f ∈ K, Irreducible f) ∧
      (∀ f ∈ K, ∀ g ∈ K, f ≠ g → ¬ f ∣ g) ∧
      (∑ f ∈ K, f.totalDegree) ≤ ∑ i, (F i).totalDegree ∧
      ∀ p : ℝ × ℝ, (∃ i, evalXY (F i) p.1 p.2 = 0) ↔
        ∃ f ∈ K, evalXY f p.1 p.2 = 0 := by
  classical
  letI : StrongNormalizationMonoid XYPolynomial := UniqueFactorizationMonoid.strongNormalizationMonoid
  let G := ∏ i, F i
  have hG : G ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hF i)
  let S := UniqueFactorizationMonoid.normalizedFactors G
  let K := S.toFinset
  have hS := UniqueFactorizationMonoid.prod_normalizedFactors hG
  have hK (f : XYPolynomial) (hf : f ∈ K) : Irreducible f :=
    (UniqueFactorizationMonoid.prime_of_normalized_factor _ (Multiset.mem_toFinset.mp hf)).irreducible
  refine ⟨K,hK,?_,?_,?_⟩
  · intro f hf g hg hne hd
    exact hne (UniqueFactorizationMonoid.normalizedFactors_eq_of_dvd G f
      (Multiset.mem_toFinset.mp hf) g (Multiset.mem_toFinset.mp hg) hd)
  · have hd : (∏ f ∈ K, f) ∣ G := S.toFinset_prod_dvd_prod.trans hS.dvd
    have h := totalDegree_le_of_dvd_of_isDomain hd hG
    rw [totalDegree_prod_eq_of_nonzero K (fun f => f) (fun f hf => (hK f hf).ne_zero)] at h
    exact h.trans (totalDegree_prod_bound Finset.univ F)
  · intro p
    have hEval : evalXY G p.1 p.2 = 0 ↔ ∃ i, evalXY (F i) p.1 p.2 = 0 := by
      simp only [G, evalXY, map_prod, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
    rw [← hEval]
    constructor
    · intro h
      have hprod := eval_eq_zero_of_dvd hS.dvd' h
      simp only [evalXY, map_multiset_prod, Multiset.prod_eq_zero_iff] at hprod
      obtain ⟨q,hq,hzero⟩ := Multiset.mem_map.mp hprod
      exact ⟨q,Multiset.mem_toFinset.mpr hq,hzero⟩
    · rintro ⟨q,hq,he⟩
      exact eval_eq_zero_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
        (Multiset.mem_toFinset.mp hq)) he

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Set Finset MvPolynomial
open scoped EuclideanGeometry Classical

def xy (p : ℝ²) : ℝ × ℝ := (p 0,p 1)

lemma xy_injective : Function.Injective xy := by
  intro p q h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

noncomputable def affDen (a : ℝ² × ℝ²) : XYPolynomial :=
  1 + C ((a.2 0 - a.1 0)/2) * (X 1 - C (a.1 1)) -
    C ((a.2 1 - a.1 1)/2) * (X 0 - C (a.1 0))

noncomputable def affNum (a : ℝ² × ℝ²) (i : Fin 2) : XYPolynomial :=
  X i - C (a.1 i) + C (a.2 i) * affDen a

lemma affDen_eval (a : ℝ² × ℝ²) (u : ℝ²) :
    evalXY (affDen a) (xy u).1 (xy u).2 = projDen 2 a u := by
  simp [affDen, evalXY, xy, projDen, bracket, PiLp.sub_apply]
  ring

lemma affSub_degree (i : Fin 2) (r : ℝ) : (X i - C r : XYPolynomial).totalDegree ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (totalDegree_add _ _).trans (max_le (by simp) (by simp))

lemma affScalar_degree (a : ℝ) (F : XYPolynomial) (hF : F.totalDegree ≤ 1) :
    (C a * F).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (by simpa using hF)

lemma affDen_degree (a : ℝ² × ℝ²) : (affDen a).totalDegree ≤ 1 := by
  unfold affDen
  rw [sub_eq_add_neg]
  apply (totalDegree_add _ _).trans
  apply max_le _ (by rw [totalDegree_neg]; exact affScalar_degree _ _ (affSub_degree _ _))
  exact (totalDegree_add _ _).trans (max_le (by simp) (affScalar_degree _ _ (affSub_degree _ _)))

lemma affNum_degree (a : ℝ² × ℝ²) (i : Fin 2) : (affNum a i).totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (max_le (affSub_degree _ _) (affScalar_degree _ _ (affDen_degree _)))

lemma affNum_eval_of_incidence {a u : ℝ² × ℝ²} (h : projectiveIncidence 2 a u) (i : Fin 2) :
    evalXY (affNum a i) (xy u.1).1 (xy u.1).2 / evalXY (affDen a) (xy u.1).1 (xy u.1).2 = u.2 i := by
  have hnum : evalXY (affNum a i) (xy u.1).1 (xy u.1).2 =
      u.1 i - a.1 i + a.2 i * projDen 2 a u.1 := by
    have hpoly : evalXY (affNum a i) (xy u.1).1 (xy u.1).2 =
        evalXY (X i - C (a.1 i)) (xy u.1).1 (xy u.1).2 +
          a.2 i * evalXY (affDen a) (xy u.1).1 (xy u.1).2 := by
      simp only [affNum, evalXY, map_add, map_mul, eval_C]
    rw [hpoly, affDen_eval]
    fin_cases i <;> simp [evalXY, xy]
  rw [hnum, affDen_eval]
  apply (div_eq_iff h.2.1).mpr
  have hcoord := congrArg (fun z : ℝ² => z i) h.2.2
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hcoord
  linarith only [hcoord]

noncomputable def graphPullback (a : ℝ² × ℝ²) (Q : XYPolynomial) : XYPolynomial :=
  clearPullback (affNum a 0) (affNum a 1) (affDen a) Q

lemma graphPullback_degree (a : ℝ² × ℝ²) (Q : XYPolynomial) :
    (graphPullback a Q).totalDegree ≤ 2*Q.totalDegree :=
  clearPullback_degree _ _ _ _ (affNum_degree _ _) (affNum_degree _ _) (affDen_degree _)

lemma graphPullback_eval {a uv : ℝ² × ℝ²} (h : projectiveIncidence 2 a uv) (Q : XYPolynomial) :
    evalXY (graphPullback a Q) (xy uv.1).1 (xy uv.1).2 =
      (projDen 2 a uv.1)^(2*Q.totalDegree) * evalXY Q (xy uv.2).1 (xy uv.2).2 := by
  have hd : evalXY (affDen a) (xy uv.1).1 (xy uv.1).2 ≠ 0 := by
    rw [affDen_eval]
    exact h.2.1
  rw [graphPullback, clearPullback_eval _ _ _ _ _ hd, affNum_eval_of_incidence h 0,
    affNum_eval_of_incidence h 1, affDen_eval]
  rfl

lemma card_image_le_of_refines {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (S : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ p ∈ S, ∀ q ∈ S, f p = f q → g p = g q) :
    (S.image g).card ≤ (S.image f).card := by
  classical
  let T := S.image g
  have hex (i : T) : ∃ x ∈ S, g x = i.val := Finset.mem_image.mp i.property
  let x (i : T) := (hex i).choose
  have hx (i : T) : x i ∈ S ∧ g (x i) = i.val := (hex i).choose_spec
  have hi : T.attach.card ≤ (S.image f).card := by
    apply card_le_card_of_injOn (fun i => f (x i))
    · intro i _
      exact Finset.mem_image_of_mem _ (hx i).1
    · intro i _ j _ he
      exact Subtype.ext ((hx i).2.symm.trans ((h _ (hx i).1 _ (hx j).1 he).trans (hx j).2))
  simpa only [Finset.card_attach] using hi

lemma decide_eq_iff_logical_iff (p q : Prop) [Decidable p] [Decidable q] :
    decide p = decide q ↔ (p ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

noncomputable def jointPolys {ι : Type*} (F : ι → XYPolynomial) (a : ℝ² × ℝ²) :
    ι ⊕ ι → XYPolynomial := Sum.elim F (fun i => graphPullback a (F i))

lemma graphPullback_eval_pos {a uv : ℝ² × ℝ²} (h : projectiveIncidence 2 a uv) (F : XYPolynomial) :
    0 < evalXY (graphPullback a F) (xy uv.1).1 (xy uv.1).2 ↔
      0 < evalXY F (xy uv.2).1 (xy uv.2).2 := by
  rw [graphPullback_eval h]
  have hp : 0 < (projDen 2 a uv.1)^(2*F.totalDegree) := by
    rw [mul_comm 2, pow_mul]
    exact sq_pos_of_ne_zero (pow_ne_zero _ h.2.1)
  exact mul_pos_iff_of_pos_left hp

lemma joint_sign_refines {ι : Type*} (F : ι → XYPolynomial) (a uv uw : ℝ² × ℝ²)
    (huv : projectiveIncidence 2 a uv) (huw : projectiveIncidence 2 a uw)
    (he : polySigns (jointPolys F a) (xy uv.1) = polySigns (jointPolys F a) (xy uw.1)) :
    (polySigns F (xy uv.1), polySigns F (xy uv.2)) =
      (polySigns F (xy uw.1), polySigns F (xy uw.2)) := by
  apply Prod.ext <;> funext i
  · exact congrFun he (Sum.inl i)
  · have he' := congrFun he (Sum.inr i)
    change decide (_ < _) = decide (_ < _) at he' ⊢
    exact (decide_eq_iff_logical_iff _ _).mpr
      ((graphPullback_eval_pos huv (F i)).symm.trans
        (((decide_eq_iff_logical_iff _ _).mp he').trans (graphPullback_eval_pos huw (F i))))

lemma jointPolys_degree_sum {ι : Type*} [Fintype ι] (F : ι → XYPolynomial) (a : ℝ² × ℝ²) :
    (∑ i, (jointPolys F a i).totalDegree) ≤ 3 * ∑ i, (F i).totalDegree := by
  rw [Fintype.sum_sum_type]
  have hh : (∑ i, (jointPolys F a (Sum.inr i)).totalDegree) ≤ ∑ i, 2*(F i).totalDegree :=
    sum_le_sum fun i _ => graphPullback_degree a (F i)
  rw [← mul_sum] at hh
  change (∑ i, (F i).totalDegree) + (∑ i, (jointPolys F a (Sum.inr i)).totalDegree) ≤ _
  omega

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Set Finset MvPolynomial
open scoped EuclideanGeometry Classical

lemma joint_nozeros {ι : Type*} (F : ι → XYPolynomial)
    (Z : Finset (ℝ² × ℝ²)) (a : ℝ² × ℝ²)
    (hZ : ∀ uv ∈ Z, projectiveIncidence 2 a uv)
    (hN : ∀ uv ∈ Z, ∀ i,
      evalXY (F i) (xy uv.1).1 (xy uv.1).2 ≠ 0 ∧ evalXY (F i) (xy uv.2).1 (xy uv.2).2 ≠ 0) :
    ∀ p ∈ Z.image (fun uv => xy uv.1), ∀ i,
      evalXY (jointPolys F a i) p.1 p.2 ≠ 0 := by
  classical
  intro p hp i
  obtain ⟨uv, huv, rfl⟩ := Finset.mem_image.mp hp
  cases i with
  | inl i => exact (hN uv huv i).1
  | inr i =>
    change evalXY (graphPullback a (F i)) _ _ ≠ 0
    rw [graphPullback_eval (hZ uv huv)]
    exact mul_ne_zero (pow_ne_zero _ (hZ uv huv).2.1) (hN uv huv i).2

lemma interior_sign_image_refines {ι : Type*} [Fintype ι] (F : ι → XYPolynomial)
    (Z : Finset (ℝ² × ℝ²)) (a : ℝ² × ℝ²)
    (hZ : ∀ uv ∈ Z, projectiveIncidence 2 a uv) :
    (Z.image (fun uv => (polySigns F (xy uv.1), polySigns F (xy uv.2)))).card ≤
      ((Z.image (fun uv => xy uv.1)).image (polySigns (jointPolys F a))).card := by
  classical
  rw [Finset.image_image]
  exact card_image_le_of_refines Z _ _ (fun uv huv uw huw he =>
    joint_sign_refines F a uv uw (hZ uv huv) (hZ uw huw) he)

theorem interior_joint_signs_bound {ι : Type*} [Fintype ι] (F : ι → XYPolynomial)
    (Z : Finset (ℝ² × ℝ²)) (a : ℝ² × ℝ²)
    (hZ : ∀ uv ∈ Z, projectiveIncidence 2 a uv)
    (hN : ∀ uv ∈ Z, ∀ i,
      evalXY (F i) (xy uv.1).1 (xy uv.1).2 ≠ 0 ∧ evalXY (F i) (xy uv.2).1 (xy uv.2).2 ≠ 0) :
    (Z.image (fun uv => (polySigns F (xy uv.1), polySigns F (xy uv.2)))).card ≤
      2 * (2 * (3 * (∑ i, (F i).totalDegree) + 1))^2 := by
  classical
  have h₁ := interior_sign_image_refines F Z a hZ
  have h₂ := strict_sign_patterns_bound (jointPolys F a) (Z.image (fun uv => xy uv.1))
    (joint_nozeros F Z a hZ hN)
  have h₃ := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (jointPolys_degree_sum F a) 1)) 2)
  exact h₁.trans (h₂.trans h₃)

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Set Finset MvPolynomial
open scoped Classical

abbrev TileTag (ι κ : Type*) :=
  (ι → Bool) ⊕ ((ℝ × ℝ) ⊕ (κ × (Set (ℝ × ℝ) × ℕ)))

structure TileGeometry (P : Finset (ℝ × ℝ)) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → XYPolynomial) (q : κ → XYPolynomial) (g : ℕ) where
  bad : Finset (ℝ × ℝ)
  color : ℝ × ℝ → TileTag ι κ
  card_bad : bad.card ≤ 2*(∑ i, (q i).totalDegree)^2 + P.card/g
  card_tiles : (P.image color).card ≤ 2^Fintype.card ι + 8*(∑ i, (q i).totalDegree)^2 + 2*(P.card/g)
  tile_cap : ∀ i, (P.filter fun p => color p = i).card ≤ g
  boundary : BoundaryColorData P f q bad color
  color_off : ∀ p, p ∉ bad → (∀ i, evalXY (f i) p.1 p.2 ≠ 0) → color p = Sum.inl (polySigns f p)
  comp_data : κ → Bool
  part_samples : κ → Finset (ℝ × ℝ)
  curve_samples : ∀ i, ∀ p ∈ part_samples i, polarAxes (comp_data i) p ∈
    regCurve (orientedPolynomial (comp_data i) (q i))
  sample_cap : ∑ i, ((part_samples i).image
    (fun p => connectedComponentIn (regCurve (orientedPolynomial (comp_data i) (q i)))
      (polarAxes (comp_data i) p))).card ≤ 6*(∑ i, (q i).totalDegree)^2
  cover_boundary : ∀ p ∈ P, p ∉ bad → (∃ i, evalXY (f i) p.1 p.2 = 0) → ∃ j, p ∈ part_samples j

lemma mul_sum_square_bound {κ : Type*} [Fintype κ] (d : κ → ℕ) :
    (∑ i, d i * d i) ≤ (∑ i, d i)^2 := by
  rw [pow_two, sum_mul]
  exact sum_le_sum fun i hi => Nat.mul_le_mul_left _ (single_le_sum (fun _ _ => Nat.zero_le _) hi)

theorem construct_planar_tiles {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Finset (ℝ × ℝ)) (f : ι → XYPolynomial) (q : κ → XYPolynomial) (g : ℕ)
    (hg : 0 < g)
    (hir : ∀ i, Irreducible (q i))
    (hnd : ∀ i j, i ≠ j → ¬ q i ∣ q j)
    (heq : ∀ p : ℝ × ℝ, (∃ i, evalXY (f i) p.1 p.2 = 0) ↔ (∃ i, evalXY (q i) p.1 p.2 = 0))
    (hcap : ∀ s : ι → Bool, ((P.filter fun p =>
      (∀ i, evalXY (f i) p.1 p.2 ≠ 0) ∧ polySigns f p = s).card) ≤ g) :
    Nonempty (TileGeometry P f q g) := by
  classical
  let dg (i : κ) := (q i).totalDegree
  let Q := ∑ i, dg i
  have hcharts (i : κ) : ∃ (b : Bool) (B : Finset (ℝ × ℝ)),
      B.card ≤ dg i ^ 2 ∧ pderiv 1 (orientedPolynomial b (q i)) ≠ 0 ∧
      (∀ p : ℝ × ℝ, evalXY (q i) p.1 p.2 = 0 → p ∉ B →
        polarAxes b p ∈ regCurve (orientedPolynomial b (q i))) := by
    obtain ⟨b,B,hB,hder,hchart,_⟩ := ordinary_curve_charts (q i) (hir i)
    exact ⟨b,B,hB,hder,hchart⟩
  choose b crit hcrit using hcharts
  have hint (i j : κ) : ∃ T : Finset (ℝ × ℝ), T.card ≤ dg i * dg j ∧
      ∀ p, p ∈ T ↔ i ≠ j ∧ evalXY (q i) p.1 p.2 = 0 ∧ evalXY (q j) p.1 p.2 = 0 := by
    by_cases h : i = j
    · exact ⟨∅,by simp,fun _ => by simp [h]⟩
    · obtain ⟨T,hT,hT'⟩ := common_zeros_finset (q i) (q j) (hir i) (hnd _ _ h)
      exact ⟨T,hT,fun p => by simpa [h] using hT' p⟩
  choose cross hcross using hint
  let C := Finset.univ.biUnion crit
  let X := (Finset.univ ×ˢ Finset.univ).biUnion (fun ij : κ × κ => cross ij.1 ij.2)
  let B0 := C ∪ X
  have hc : C.card ≤ Q^2 := by
    calc
      _ ≤ ∑ i, (crit i).card := Finset.card_biUnion_le
      _ ≤ ∑ i, dg i * dg i := sum_le_sum fun i _ => by simpa [sq] using (hcrit i).1
      _ ≤ _ := mul_sum_square_bound dg
  have hX : X.card ≤ Q^2 := by
    calc
      _ ≤ ∑ ij ∈ (Finset.univ ×ˢ Finset.univ : Finset (κ×κ)), (cross ij.1 ij.2).card := Finset.card_biUnion_le
      _ ≤ ∑ ij ∈ (Finset.univ ×ˢ Finset.univ : Finset (κ×κ)), dg ij.1 * dg ij.2 :=
        sum_le_sum fun ij _ => (hcross ij.1 ij.2).1
      _ = _ := by rw [Finset.sum_product]; simp_rw [← mul_sum]; rw [← sum_mul, sq]
  have hb0 : B0.card ≤ 2*Q^2 := (Finset.card_union_le _ _).trans
    (by rw [two_mul]; exact Nat.add_le_add hc hX)
  have hcritB (i : κ) (p : ℝ × ℝ) (hp : p ∈ crit i) : p ∈ B0 :=
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,mem_univ _,hp⟩)
  have huniq {i j : κ} {p : ℝ × ℝ} (hB : p ∉ B0)
      (hi : evalXY (q i) p.1 p.2 = 0) (hj : evalXY (q j) p.1 p.2 = 0) : i = j := by
    by_contra h
    exact hB (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i,j),
      Finset.mem_product.mpr ⟨mem_univ _,mem_univ _⟩, ((hcross i j).2 p).mpr ⟨h,hi,hj⟩⟩))
  let part (i : κ) := P.filter fun p => p ∉ B0 ∧ evalXY (q i) p.1 p.2 = 0
  let imagePart (i : κ) := (part i).image (polarAxes (b i))
  have hdisj : ((Finset.univ : Finset κ) : Set κ).PairwiseDisjoint part := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    have hi := (Finset.mem_filter.mp hp).2
    have hj := (Finset.mem_filter.mp hp').2
    exact hij (huniq hi.1 hi.2 hj.2)
  have hsum : (∑ i, (imagePart i).card) ≤ P.card := by
    have h := (Finset.card_biUnion (s := (Finset.univ : Finset κ)) hdisj)
    calc
      _ ≤ ∑ i, (part i).card := sum_le_sum fun _ _ => Finset.card_image_le
      _ = _ := h.symm
      _ ≤ _ := Finset.card_le_card (fun _ hm =>
        let ⟨_,_,hx⟩ := Finset.mem_biUnion.mp hm
        (Finset.mem_filter.mp hx).1)
  have hpart (i : κ) (p : ℝ × ℝ) (hp : p ∈ imagePart i) :
      p ∈ regCurve (orientedPolynomial (b i) (q i)) := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    have h := (Finset.mem_filter.mp hx).2
    exact (hcrit i).2.2 x h.2 (fun hc => h.1 (hcritB i x hc))
  choose cuts hc0 hsplit using fun i => split_regular_curve (orientedPolynomial (b i) (q i)) (imagePart i) g hg (hpart i)
  let BC (i : κ) := (cuts i).image (polarAxes (b i))
  let B := B0 ∪ Finset.univ.biUnion BC
  have hBsum : (∑ i, (BC i).card) ≤ P.card / g := by
    apply le_trans (sum_le_sum fun i _ => Finset.card_image_le.trans (hsplit i).2.1)
    exact sum_div_le_of_sum_le _ _ hg hsum
  have hB : B.card ≤ 2*Q^2 + P.card/g := by
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add hb0 (Finset.card_biUnion_le.trans hBsum))
  have hB0 : B0 ⊆ B := Finset.subset_union_left
  have hBC (i : κ) : BC i ⊆ B := fun p hp =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,mem_univ _,hp⟩)
  have hcomp (i : κ) : ((imagePart i).image (connectedComponentIn
      (regCurve (orientedPolynomial (b i) (q i))))).card ≤ 6 * dg i^2 := by
    have h := regular_components_bound _ (oriented_irreducible (hir i) (b i)) (hcrit i).2.1 _ (hpart i)
    rw [oriented_degree] at h
    have hi := irreducible_degree_pos (hir i)
    exact h.trans (by dsimp [dg]; nlinarith only [hi])
  have hCsum : (∑ i, ((imagePart i).image (connectedComponentIn
      (regCurve (orientedPolynomial (b i) (q i))))).card) ≤ 6*Q^2 := by
    calc
      _ ≤ ∑ i, 6*(dg i*dg i) := sum_le_sum fun i _ => by simpa only [sq] using hcomp i
      _ = 6*∑ i, dg i*dg i := (mul_sum ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (mul_sum_square_bound dg)
  let isZero (p : ℝ × ℝ) := ∃ i, evalXY (q i) p.1 p.2 = 0
  let color (p : ℝ × ℝ) : TileTag ι κ :=
    if p ∈ B then Sum.inr (Sum.inl p) else
    if h : isZero p then
      Sum.inr (Sum.inr (h.choose,hc0 h.choose (polarAxes (b h.choose) p)))
    else Sum.inl (polySigns f p)
  have hcolor_reg {p : ℝ × ℝ} (hB' : p ∉ B) (i : κ) (hp : evalXY (q i) p.1 p.2 = 0) :
      color p = Sum.inr (Sum.inr (i,hc0 i (polarAxes (b i) p))) := by
    have hi : isZero p := ⟨i,hp⟩
    have he := huniq (fun h => hB' (hB0 h)) hi.choose_spec hp
    simp only [color, if_neg hB', dif_pos hi]
    rw [he]
  have hcolor_off (p : ℝ × ℝ) (hp : p ∉ B) (h : ∀ i, evalXY (f i) p.1 p.2 ≠ 0) :
      color p = Sum.inl (polySigns f p) := by
    have hn : ¬ isZero p := fun a => let ⟨i,hi⟩ := (heq p).mpr a; h i hi
    simp [color, hp, hn]
  have hbc : BoundaryColorData P f q B color := by
    refine ⟨?_,?_,?_⟩
    · intro x _ y _ hx hy hx' hy' he
      rw [hcolor_off x hx hx',hcolor_off y hy hy',he]
    · intro p _ hp
      exact (heq p).mp hp
    · intro i W hW hh x hx y hy hxW hyW
      have hx' := hh x hxW
      have hy' := hh y hyW
      rw [hcolor_reg hx'.1 i hx'.2,hcolor_reg hy'.1 i hy'.2]
      have hW' : IsPreconnected (polarAxes (b i) '' W) :=
        hW.image _ (polarAxes_continuous (b i)).continuousOn
      have hsub : polarAxes (b i) '' W ⊆ regCurve (orientedPolynomial (b i) (q i)) \ ↑(cuts i) := by
        rintro _ ⟨z,hz,rfl⟩
        obtain ⟨hzB,hzz⟩ := hh z hz
        refine ⟨(hcrit i).2.2 z hzz (fun h => hzB (hB0 (hcritB i z h))),?_⟩
        intro hc
        exact hzB (hBC i (Finset.mem_image.mpr ⟨polarAxes (b i) z,hc,polarAxes_involutive _ _⟩))
      have hpx : polarAxes (b i) x ∈ imagePart i := Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨hx,fun h => hx'.1 (hB0 h),hx'.2⟩)
      have hpy : polarAxes (b i) y ∈ imagePart i := Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨hy,fun h => hy'.1 (hB0 h),hy'.2⟩)
      rw [(hsplit i).2.2.2.2 _ hsub hW' _ hpx _ hpy
        (Set.mem_image_of_mem _ hxW) (Set.mem_image_of_mem _ hyW)]
  have hcases (p : ℝ × ℝ) (hp : p ∈ P) :
      (p ∈ B ∧ color p = Sum.inr (Sum.inl p)) ∨
      ((∀ i, evalXY (f i) p.1 p.2 ≠ 0) ∧ color p = Sum.inl (polySigns f p)) ∨
      ∃ i, p ∈ part i ∧ color p = Sum.inr (Sum.inr (i,hc0 i (polarAxes (b i) p))) := by
    by_cases hB' : p ∈ B
    · exact Or.inl ⟨hB',by simp [color,hB']⟩
    by_cases hz : isZero p
    · obtain ⟨i,hi⟩ := hz
      exact Or.inr (Or.inr ⟨i,Finset.mem_filter.mpr ⟨hp,fun h => hB' (hB0 h),hi⟩,hcolor_reg hB' i hi⟩)
    · have h : ∀ i, evalXY (f i) p.1 p.2 ≠ 0 := fun i h => hz ((heq p).mp ⟨i,h⟩)
      exact Or.inr (Or.inl ⟨h,hcolor_off p hB' h⟩)
  refine ⟨⟨B,color, hB, ?_, ?_, hbc,hcolor_off,b,part,?_,?_,?_⟩⟩
  · let I := (Finset.univ : Finset (ι → Bool)).image (Sum.inl : (ι → Bool) → TileTag ι κ)
    let E := B.image (fun p => (Sum.inr (Sum.inl p) : TileTag ι κ))
    let R := Finset.univ.biUnion (fun i => ((imagePart i).image (hc0 i)).image
      (fun z => (Sum.inr (Sum.inr (i,z)) : TileTag ι κ)))
    have hS : P.image color ⊆ (I ∪ E) ∪ R := by
      intro c hc
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
      rcases hcases p hp with ⟨hb,he⟩ | ⟨_,he⟩ | ⟨i,hi,he⟩
      · exact mem_union_left _ (mem_union_right _ (Finset.mem_image.mpr ⟨p,hb,he.symm⟩))
      · exact mem_union_left _ (mem_union_left _ (Finset.mem_image.mpr ⟨_,mem_univ _,he.symm⟩))
      · exact mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,mem_univ _,
          Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _
            (Finset.mem_image_of_mem _ hi),he.symm⟩⟩)
    have hR : R.card ≤ 6*Q^2 + P.card/g := by
      calc
        _ ≤ ∑ i, ((imagePart i).image (hc0 i)).card :=
          Finset.card_biUnion_le.trans (sum_le_sum fun i _ => Finset.card_image_le)
        _ ≤ ∑ i, (((imagePart i).image (connectedComponentIn
              (regCurve (orientedPolynomial (b i) (q i))))).card + (imagePart i).card/g) :=
          sum_le_sum fun i _ => (hsplit i).2.2.1
        _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add hCsum (sum_div_le_of_sum_le _ _ hg hsum)
    have hI : I.card ≤ 2^Fintype.card ι := Finset.card_image_le.trans (by simp)
    have hE : E.card ≤ 2*Q^2+ P.card/g := Finset.card_image_le.trans hB
    have hh := (Finset.card_le_card hS).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hI hE)) hR))
    dsimp [Q,dg] at hh
    omega
  · intro c
    cases c with
    | inl s =>
      apply (Finset.card_le_card ?_).trans (hcap s)
      intro p hp
      obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
      rcases hcases p hp with ⟨_,hb⟩ | ⟨h,hi⟩ | ⟨i,_,hi⟩
      · rw [he] at hb
        contradiction
      · exact Finset.mem_filter.mpr ⟨hp,h,Sum.inl.inj (hi.symm.trans he)⟩
      · rw [he] at hi
        contradiction
    | inr z =>
      cases z with
      | inl z =>
        apply (Finset.card_le_card (t := {z}) ?_).trans (by simpa only [Finset.card_singleton] using Nat.succ_le_of_lt hg)
        intro p hp
        obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
        rcases hcases p hp with ⟨_,hb⟩ | ⟨_,hi⟩ | ⟨i,_,hi⟩
        · exact Finset.mem_singleton.mpr (Sum.inl.inj (Sum.inr.inj (hb.symm.trans he)))
        · rw [he] at hi
          contradiction
        · rw [he] at hi
          cases Sum.inr.inj hi
      | inr z =>
        obtain ⟨i,c⟩ := z
        apply (Finset.card_le_card_of_injOn (polarAxes (b i)) ?_
          (polarAxes_involutive (b i)).injective.injOn).trans ((hsplit i).2.2.2.1 c)
        intro p hp
        obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
        rcases hcases p hp with ⟨_,hb⟩ | ⟨_,hi⟩ | ⟨j,hj,hcol⟩
        · rw [he] at hb
          cases Sum.inr.inj hb
        · rw [he] at hi
          contradiction
        · have h := Sum.inr.inj (Sum.inr.inj (hcol.symm.trans he))
          have hj' : j = i := congrArg Prod.fst h
          subst j
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hj,congrArg Prod.snd h⟩
  · intro i p hp
    exact hpart i _ (Finset.mem_image_of_mem _ hp)
  · have hh (i : κ) : (part i).image (fun p =>
        connectedComponentIn (regCurve (orientedPolynomial (b i) (q i))) (polarAxes (b i) p)) =
        (imagePart i).image (connectedComponentIn (regCurve (orientedPolynomial (b i) (q i)))) := by

      dsimp only [imagePart]
      rw [Finset.image_image]
      rfl
    simp_rw [hh]
    exact hCsum
  · intro p hp hb hz
    obtain ⟨i,hi⟩ := (heq p).mp hz
    exact ⟨i,Finset.mem_filter.mpr ⟨hp,fun h => hb (hB0 h),hi⟩⟩

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Set Finset MvPolynomial
open scoped EuclideanGeometry Classical

noncomputable def fromXY (p : ℝ × ℝ) : ℝ² := WithLp.toLp 2 ![p.1,p.2]

lemma xy_fromXY (p : ℝ × ℝ) : xy (fromXY p) = p := by cases p; rfl

lemma fromXY_xy (p : ℝ²) : fromXY (xy p) = p := xy_injective (xy_fromXY _)

noncomputable def actualProjective (a : ℝ² × ℝ²) (p : ℝ²) : ℝ² :=
  a.2 + (projDen 2 a p)⁻¹ • (p - a.1)

lemma actual_projective_image (a : ℝ² × ℝ²) (p : ℝ²) (h : projDen 2 a p ≠ 0) :
    projective 2 a.1 a.2 (p,1) = projDen 2 a p • (actualProjective a p,1) := by
  rw [projective_apply, one_smul]
  apply Prod.ext
  · change p - a.1 + projDen 2 a p • a.2 = projDen 2 a p • actualProjective a p
    rw [actualProjective, smul_add, smul_smul, mul_inv_cancel₀ h, one_smul, add_comm]
  · change projDen 2 a p = projDen 2 a p * 1
    rw [mul_one]

lemma actualProjective_injOn (a : ℝ² × ℝ²) :
    InjOn (actualProjective a) {p | projDen 2 a p ≠ 0} := by
  intro p hp q hq he
  let c := projDen 2 a p / projDen 2 a q
  have hh : projective 2 a.1 a.2 (p,1) = c • projective 2 a.1 a.2 (q,1) := by
    rw [actual_projective_image _ _ hp, actual_projective_image _ _ hq, he, smul_smul]
    change projDen 2 a p • _ = (projDen 2 a p / projDen 2 a q * projDen 2 a q) • _
    rw [div_mul_cancel₀ _ hq]
  have hs := congrArg (projective 2 a.2 a.1) hh
  rw [map_smul, projective_inverse, projective_inverse] at hs
  have hc : (1 : ℝ) = c := by simpa using congrArg Prod.snd hs
  rw [← hc, one_smul] at hs
  exact congrArg Prod.fst hs

lemma actualProjective_eq_of_incidence {a u : ℝ² × ℝ²} (h : projectiveIncidence 2 a u) :
    actualProjective a u.1 = u.2 := by
  have hD := h.2.1
  have hvec := congrArg (fun v : ℝ² => (projDen 2 a u.1)⁻¹ • v) h.2.2
  rw [smul_smul, inv_mul_cancel₀ hD, one_smul] at hvec
  rw [actualProjective, ← hvec, add_comm, sub_add_cancel]

lemma rationalXY_of_projectivity (a : ℝ² × ℝ²) (x : ℝ × ℝ)
    (h : evalXY (affDen a) x.1 x.2 ≠ 0) :
    rationalXY (affNum a 0) (affNum a 1) (affDen a) x = xy (actualProjective a (fromXY x)) := by
  have hden : evalXY (affDen a) x.1 x.2 = projDen 2 a (fromXY x) := by
    rw [← affDen_eval, xy_fromXY]
  apply Prod.ext
  · change evalXY (affNum a 0) x.1 x.2 / evalXY (affDen a) x.1 x.2 = _
    simp only [affNum, evalXY, map_add, map_sub, map_mul, eval_C, eval_X, Matrix.cons_val_zero]
    change (x.1 - a.1 0 + a.2 0 * evalXY (affDen a) x.1 x.2) / evalXY (affDen a) x.1 x.2 = _
    rw [hden]
    have hn : projDen 2 a (fromXY x) ≠ 0 := hden ▸ h
    simp [xy, actualProjective, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, fromXY]
    change (_ + _ * projDen 2 a (fromXY x)) / projDen 2 a (fromXY x) =
      _ + (projDen 2 a (fromXY x))⁻¹ * _
    rw [add_div, mul_div_cancel_right₀ _ hn, add_comm, div_eq_mul_inv, mul_comm (_ - _)]
  · change evalXY (affNum a 1) x.1 x.2 / evalXY (affDen a) x.1 x.2 = _
    simp only [affNum, evalXY, map_add, map_sub, map_mul, eval_C, eval_X, Matrix.cons_val_one]
    change (x.2 - a.1 1 + a.2 1 * evalXY (affDen a) x.1 x.2) / evalXY (affDen a) x.1 x.2 = _
    rw [hden]
    have hn : projDen 2 a (fromXY x) ≠ 0 := hden ▸ h
    simp [xy, actualProjective, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, fromXY]
    change (_ + _ * projDen 2 a (fromXY x)) / projDen 2 a (fromXY x) =
      _ + (projDen 2 a (fromXY x))⁻¹ * _
    rw [add_div, mul_div_cancel_right₀ _ hn, add_comm, div_eq_mul_inv, mul_comm (_ - _)]

lemma projective_rational_injOn (a : ℝ² × ℝ²) :
    InjOn (rationalXY (affNum a 0) (affNum a 1) (affDen a))
      {x | evalXY (affDen a) x.1 x.2 ≠ 0} := by
  intro x hx y hy he
  rw [rationalXY_of_projectivity a x hx, rationalXY_of_projectivity a y hy] at he
  have hx' : projDen 2 a (fromXY x) ≠ 0 := by rw [← affDen_eval, xy_fromXY]; exact hx
  have hy' : projDen 2 a (fromXY y) ≠ 0 := by rw [← affDen_eval, xy_fromXY]; exact hy
  have h := actualProjective_injOn a hx' hy' (xy_injective he)
  simpa only [xy_fromXY] using congrArg xy h

lemma incidence_at_rational {a uv : ℝ² × ℝ²} (h : projectiveIncidence 2 a uv) :
    rationalXY (affNum a 0) (affNum a 1) (affDen a) (xy uv.1) = xy uv.2 := by
  exact Prod.ext (affNum_eval_of_incidence h 0) (affNum_eval_of_incidence h 1)

lemma projective_incidence_reverse {a uv : ℝ² × ℝ²} (h : projectiveIncidence 2 a uv) :
    projectiveIncidence 2 a.swap uv.swap := by
  let d := projDen 2 a uv.1
  have hd : d ≠ 0 := h.2.1
  have hm := projective_image h
  have hinv : projective 2 a.2 a.1 (uv.2,1) = d⁻¹ • (uv.1,1) := by
    have hs := congrArg (projective 2 a.2 a.1) hm
    rw [projective_inverse, map_smul] at hs
    apply smul_right_injective (ℝ² × ℝ) hd
    change d • _ = d • (d⁻¹ • _)
    rw [smul_smul, mul_inv_cancel₀ hd, one_smul]
    exact hs.symm
  have hd' : projDen 2 a.swap uv.2 = d⁻¹ := by
    have hs := congrArg Prod.snd hinv
    rw [projective_apply, one_smul] at hs
    change projDen 2 a.swap uv.2 = d⁻¹ * 1 at hs
    simpa using hs
  have hv : uv.2 - a.2 = d⁻¹ • (uv.1 - a.1) := by
    have hs := congrArg (fun v : ℝ² => d⁻¹ • v) h.2.2
    change d⁻¹ • (d • (uv.2 - a.2)) = _ at hs
    simpa [smul_smul, inv_mul_cancel₀ hd] using hs
  refine ⟨?_, ?_, ?_⟩
  · change areaLinear 2 (a.1-a.2) (uv.2-a.2) ≠ 0
    rw [show a.1-a.2 = (-1 : ℝ) • (a.2-a.1) by simp, hv, map_smul, areaLinear_smul_left,
      smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hd) (mul_ne_zero (by norm_num) h.1)
  · change projDen 2 a.swap uv.2 ≠ 0
    rw [hd']
    exact inv_ne_zero hd
  · change projDen 2 a.swap uv.2 • (uv.1-a.1) = uv.2-a.2
    rw [hd', hv]

theorem finite_restricted_preimage {X Y : Type*} (f : X → Y) (A : Set X) (h : InjOn f A)
    (B : Finset Y) : ∃ W : Finset X, W.card ≤ B.card ∧ ∀ x, x ∈ W ↔ x ∈ A ∧ f x ∈ B := by
  classical
  let S := A ∩ f ⁻¹' (B : Set Y)
  let H : S ↪ B := ⟨fun x => ⟨f x,x.property.2⟩, fun x y he =>
    Subtype.ext (h x.property.1 y.property.1 (congrArg Subtype.val he))⟩
  letI : Finite S := Finite.of_injective H H.injective
  letI := Fintype.ofFinite S
  have hfin : S.Finite := Set.toFinite _
  refine ⟨hfin.toFinset, ?_, fun p => hfin.mem_toFinset⟩
  have hh : Fintype.card S ≤ Fintype.card B := Fintype.card_le_of_injective H H.injective
  rw [Fintype.card_coe] at hh
  rw [← Set.ncard_eq_toFinset_card S hfin, ← Set.fintypeCard_eq_ncard S]
  exact hh

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Set Finset MvPolynomial
open scoped EuclideanGeometry Classical

lemma active_cells_double_count {V L C : Type*} [DecidableEq C] (X : Finset V) (S : Finset L)
    (cells : Finset C) (c : V → C) (rel : L → V → Prop)
    (hcover : ∀ u ∈ X, c u ∈ cells) :
    (∑ i ∈ cells, (cellLabels X S rel c i).card) =
      ∑ a ∈ S, ((X.filter fun u => rel a u).image c).card := by
  classical
  have h (i : C) (a : L) :
      (∃ p ∈ cellPoints X c i, rel a p) ↔ i ∈ (X.filter fun u => rel a u).image c := by
    rw [Finset.mem_image]
    simp only [cellPoints, Finset.mem_filter]
    constructor
    · rintro ⟨p,⟨hp,hc⟩,hr⟩
      exact ⟨p,⟨hp,hr⟩,hc⟩
    · rintro ⟨p,⟨hp,hr⟩,hc⟩
      exact ⟨p,⟨hp,hc⟩,hr⟩
  simp only [cellLabels, Finset.card_eq_sum_ones, Finset.sum_filter, h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.sum_filter]
  congr 1
  ext i
  rw [Finset.mem_filter]
  constructor
  · exact And.right
  · intro hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨hcover p (mem_filter.mp hp).1,hi⟩

lemma sign_cell_coordinates {k : ℕ} (P : Finset ℝ²) (F : Fin k → PlanePolynomial)
    (b : Fin k → Bool) :
    ((P.image xy).filter fun p => (∀ i, evalXY (F i) p.1 p.2 ≠ 0) ∧ polySigns F p = b) =
      (signCell P F b).image xy := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨hp,hno,hc⟩ := mem_filter.mp hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    refine mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,?_⟩,rfl⟩
    intro i
    have he : evalXY (F i) (xy v).1 (xy v).2 = planeEval (F i) v := by
      unfold evalXY planeEval
      apply congrArg (fun h : Fin 2 → ℝ => MvPolynomial.eval h (F i))
      funext j
      fin_cases j <;> rfl
    have hs := congrFun hc i
    have hn := hno i
    change decide (0 < evalXY (F i) (xy v).1 (xy v).2) = b i at hs
    rw [he] at hs hn
    cases hb : b i
    · rw [hb] at hs
      have hnot := of_decide_eq_false hs
      exact lt_of_le_of_ne (le_of_not_gt hnot) hn
    · rw [hb] at hs
      exact of_decide_eq_true hs
  · intro hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    obtain ⟨hv,hsgn⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨mem_image_of_mem xy hv,?_,?_⟩
    · intro i
      have he : evalXY (F i) (xy v).1 (xy v).2 = planeEval (F i) v := by
        unfold evalXY planeEval
        apply congrArg (fun h : Fin 2 → ℝ => MvPolynomial.eval h (F i))
        funext j
        fin_cases j <;> rfl
      rw [he]
      specialize hsgn i
      split at hsgn
      · exact hsgn.ne'
      · exact hsgn.ne
    · funext i
      have he : evalXY (F i) (xy v).1 (xy v).2 = planeEval (F i) v := by
        unfold evalXY planeEval
        apply congrArg (fun h : Fin 2 → ℝ => MvPolynomial.eval h (F i))
        funext j
        fin_cases j <;> rfl
      change decide (0 < evalXY (F i) (xy v).1 (xy v).2) = b i
      rw [he]
      specialize hsgn i
      cases hb : b i
      · have hh : planeEval (F i) v < 0 := by simpa [hb] using hsgn
        exact decide_eq_false (not_lt_of_gt hh)
      · have hh : 0 < planeEval (F i) v := by simpa [hb] using hsgn
        exact decide_eq_true hh

lemma balanced_scale (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ, let r := (2:ℕ)^t; let g := n / r^2 + 1
      0 < r ∧ n/g ≤ r^2 ∧ (r : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) ∧
      (g : ℝ) ≤ 9 * (n : ℝ) ^ (1 / 3 : ℝ) := by
  let x := (n:ℝ)^(1/3:ℝ)
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx : 1 ≤ x := Real.one_le_rpow hn₁ (by norm_num)
  obtain ⟨t,ht₀,ht₁⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ) < 2)
  let r := (2:ℕ)^t
  let g := n / r^2 + 1
  have hr : 0 < r := by positivity
  have hr₀ : (r : ℝ) ≤ x := by exact_mod_cast ht₀
  have hr₁ : x < 2*(r : ℝ) := by
    rw [pow_succ, mul_comm] at ht₁
    exact_mod_cast ht₁
  have hx3 : x^3 = (n : ℝ) := by
    rw [show x^3 = x^(3:ℕ) by rfl, ← Real.rpow_natCast]
    dsimp [x]
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  have hn8 : (n : ℝ) < 8*(r : ℝ)^3 := by
    have h := pow_lt_pow_left₀ hr₁ (by positivity : 0 ≤ x) (by norm_num : (3:ℕ) ≠ 0)
    rw [hx3, mul_pow] at h
    norm_num at h
    exact h
  have hg0 : 0 < g := Nat.succ_pos _
  have hgup : (g : ℝ) ≤ 8*(r : ℝ)+1 := by
    have h := (Nat.div_mul_le_self n (r^2))
    have h' : (n/r^2 : ℕ) ≤ 8*r := by
      have hcast : (n : ℝ) < ((8*r^3 : ℕ) : ℝ) := by exact_mod_cast hn8
      have hnat : n < 8*r^3 := by exact_mod_cast hcast
      have hh : n/r^2 < 8*r := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
        convert hnat using 1 <;> ring)
      exact hh.le
    exact_mod_cast Nat.add_le_add_right h' 1
  refine ⟨t,hr,?_,hr₀,?_⟩
  · have hh : n < g*r^2 := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
    have hh' : n/g < r^2+1 := (Nat.div_lt_iff_lt_mul hg0).mpr
      (hh.trans_le (by rw [Nat.mul_comm g, Nat.add_mul]; omega))
    exact Nat.lt_succ_iff.mp hh'
  · linarith only [hgup,hr₀,hx]

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Set Finset MvPolynomial
open scoped Classical

lemma card_images_cover {α β κ : Type*} [DecidableEq α] [DecidableEq β] (P : Finset α) (s : Finset κ) (f : α → β)
    (parts : κ → Finset α) (hp : P ⊆ s.biUnion parts) :
    (P.image f).card ≤ ∑ i ∈ s, ((parts i).image f).card := by
  classical
  apply le_trans _ (Finset.card_biUnion_le (s := s) (t := fun i => (parts i).image f))
  apply Finset.card_le_card
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp (hp hx)
  exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image_of_mem _ hxi⟩

theorem sum_set_overlap {α κ : Type*} [DecidableEq α] (s : Finset κ) (P : Finset α) (B : κ → Finset α)
    (w : κ → ℕ) (hP : ∀ i ∈ s, B i ⊆ P)
    (hB : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (B i ∩ B j).card ≤ w i * w j) :
    (∑ i ∈ s, (B i).card) ≤ P.card + (∑ i ∈ s, w i)^2 := by
  classical
  suffices h : (∑ i ∈ s, (B i).card) ≤ (s.biUnion B).card + (∑ i ∈ s, w i)^2 from
    h.trans (Nat.add_le_add_right (Finset.card_le_card fun a ha =>
      let ⟨i,hi,hai⟩ := Finset.mem_biUnion.mp ha
      hP i hi hai) _)
  clear hP
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hiss : B i ∩ s.biUnion B = s.biUnion (fun j => B i ∩ B j) := by
      ext a
      simp only [Finset.mem_inter, Finset.mem_biUnion]
      aesop
    have hh : (B i ∩ s.biUnion B).card ≤ w i * (∑ j ∈ s, w j) := by
      rw [hiss, mul_sum]
      exact Finset.card_biUnion_le.trans (sum_le_sum fun j hj =>
        hB i (mem_insert_self _ _) j (mem_insert_of_mem hj) (fun e => hi (e ▸ hj)))
    have hold := ih (fun j hj k hk hne => hB j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hne)
    have hc := card_union_add_card_inter (B i) (s.biUnion B)
    have hu : (insert i s).biUnion B = B i ∪ s.biUnion B := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj,hBj⟩ := Finset.mem_biUnion.mp hx
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Finset.mem_union_left _ hBj
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,hj,hBj⟩)
      · intro hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_insert_self _ _,hx⟩
        · obtain ⟨j,hj,hBj⟩ := Finset.mem_biUnion.mp hx
          exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_insert_of_mem hj,hBj⟩
    rw [sum_insert hi, sum_insert hi, hu]
    nlinarith only [hh, hold, hc, Nat.zero_le (w i * (∑ j ∈ s, w j)), Nat.zero_le ((w i)^2)]

theorem sum_cut_roots {κ : Type*} [Fintype κ] (q : κ → XYPolynomial)
    (hir : ∀ i, Irreducible (q i))
    (hnd : ∀ i j, i ≠ j → ¬ q i ∣ q j) (T : Finset (ℝ × ℝ)) :
    (∑ i, (T.filter fun p => evalXY (q i) p.1 p.2 = 0).card) ≤
      T.card + (∑ i, (q i).totalDegree)^2 := by
  classical
  apply sum_set_overlap Finset.univ T _ (fun i => (q i).totalDegree)
    (fun _ _ => Finset.filter_subset _ _)
  intro i _ j _ hij
  apply common_zeros_irreducible _ _ _ (hir i) (hnd i j hij)
  · intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2
  · intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).2

theorem colors_on_regular_curve {γ : Type*} (F : XYPolynomial)
    (W B : Finset (ℝ × ℝ)) (color : ℝ × ℝ → γ)
    (hW : ∀ p ∈ W, p ∈ regCurve F)
    (hstable : ∀ J : Set (ℝ × ℝ), J ⊆ regCurve F \ ↑B → IsPreconnected J →
      ∀ p ∈ W, ∀ q ∈ W, p ∈ J → q ∈ J → color p = color q) :
    (W.image color).card ≤ 2*B.card + (W.image (connectedComponentIn (regCurve F))).card := by
  classical
  let S := regCurve F
  let comp := connectedComponentIn S
  let C := W.image comp
  let V (U : Set (ℝ × ℝ)) := W.filter fun p => comp p = U
  let B₀ (U : Set (ℝ × ℝ)) := B.filter fun x => x ∈ U
  have hf (U : Set (ℝ × ℝ)) (p : ℝ × ℝ) (hp : p ∈ V U) : p ∈ U := by
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    rw [← he]
    exact mem_connectedComponentIn (hW p hp)
  have hcap (U : Set (ℝ × ℝ)) (hU : U ∈ C) : ((V U).image color).card ≤ 2*(B₀ U).card+1 := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hU
    let U := comp p
    let G := (V U).filter fun x => x ∉ B₀ U
    let H := (V U).filter fun x => x ∈ B₀ U
    have hEq : V U = G ∪ H := by
      ext x
      simp only [G,H,Finset.mem_union,Finset.mem_filter]
      tauto
    have hG : (G.image color).card ≤ (B₀ U).card + 1 := by
      apply colors_on_cut_graph (regCurve_locallyGraph F) isPreconnected_connectedComponentIn
        (connectedComponentIn_subset S p) G (B₀ U) color
      · intro x hx
        exact ⟨hf U x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
      · intro x hx
        exact (Finset.mem_filter.mp hx).2
      · intro J hJ hpre x hx y hy hxJ hyJ
        apply hstable J _ hpre x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
          y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1 hxJ hyJ
        intro z hz
        obtain ⟨h₁,h₂⟩ := hJ hz
        exact ⟨connectedComponentIn_subset S p h₁,fun h => h₂ (Finset.mem_filter.mpr ⟨h,h₁⟩)⟩
    have hH : (H.image color).card ≤ (B₀ U).card :=
      Finset.card_image_le.trans (Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2)
    rw [hEq, Finset.image_union]
    change _ ≤ 2*(B₀ U).card+1
    exact (Finset.card_union_le _ _).trans (by omega)
  have hcover : W ⊆ C.biUnion V := by
    intro p hp
    exact Finset.mem_biUnion.mpr ⟨comp p,Finset.mem_image_of_mem _ hp,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  have hd : (C : Set (Set (ℝ × ℝ))).PairwiseDisjoint B₀ := by
    intro U hU V hV hne
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hV
    exact hne ((connectedComponentIn_eq ((Finset.mem_filter.mp hx).2)).trans
      (connectedComponentIn_eq ((Finset.mem_filter.mp hx').2)).symm)
  have hs : (∑ U ∈ C, (B₀ U).card) ≤ B.card := by
    rw [← Finset.card_biUnion hd]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨U,_,hx⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hx).1
  calc
    _ ≤ ∑ U ∈ C, ((V U).image color).card := card_images_cover W C color V hcover
    _ ≤ ∑ U ∈ C, (2*(B₀ U).card+1) := sum_le_sum hcap
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      change 2 * (∑ i ∈ C, (B₀ i).card) + C.card ≤ 2 * B.card + C.card
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hs) C.card

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Set Finset MvPolynomial
open scoped EuclideanGeometry Classical

noncomputable def planePairColor {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Finset (ℝ × ℝ)} {f : ι → XYPolynomial} {q : κ → XYPolynomial} {g : ℕ}
    (tiles : TileGeometry P f q g) (a : ℝ² × ℝ²) (x : ℝ × ℝ) :
    TileTag ι κ × TileTag ι κ :=
  (tiles.color x, tiles.color (rationalXY (affNum a 0) (affNum a 1) (affDen a) x))

theorem one_factor_boundary_colors {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Finset (ℝ × ℝ)) (f : ι → XYPolynomial) (q : κ → XYPolynomial) (g : ℕ)
    (tiles : TileGeometry P f q g) (a : ℝ² × ℝ²) (i : κ)
    (hir : Irreducible (q i)) (W Bpre : Finset (ℝ × ℝ))
    (hpre : ∀ x : ℝ × ℝ, evalXY (affDen a) x.1 x.2 ≠ 0 →
      rationalXY (affNum a 0) (affNum a 1) (affDen a) x ∈ tiles.bad → x ∈ Bpre)
    (hW : ∀ x ∈ W, x ∈ tiles.part_samples i ∧ x ∈ P ∧
      rationalXY (affNum a 0) (affNum a 1) (affDen a) x ∈ P ∧ evalXY (affDen a) x.1 x.2 ≠ 0) :
    (W.image (planePairColor tiles a)).card ≤
      2 * ((q i).totalDegree * (1+2*(∑ j, (f j).totalDegree)+2*(∑ j, (q j).totalDegree)) +
        (tiles.bad.filter fun x => evalXY (q i) x.1 x.2 = 0).card +
        (Bpre.filter fun x => evalXY (q i) x.1 x.2 = 0).card) +
      ((tiles.part_samples i).image (fun p =>
        connectedComponentIn (regCurve (orientedPolynomial (tiles.comp_data i) (q i)))
          (polarAxes (tiles.comp_data i) p))).card := by
  classical
  by_cases hne : W.Nonempty
  · let A := affNum a 0
    let B := affNum a 1
    let D := affDen a
    let col := planePairColor tiles a
    let R := rationalXY A B D
    let b := tiles.comp_data i
    let G := orientedPolynomial b (q i)
    let Gfam : Unit ⊕ (ι ⊕ κ) → XYPolynomial :=
      Sum.elim (fun _ => D) (Sum.elim (fun j => clearPullback A B D (f j))
        (fun j => clearPullback A B D (q j)))
    obtain ⟨K, hKcard, hKspec⟩ := polynomial_curve_exceptions (q i) hir Gfam
    let C0 := tiles.bad.filter fun x => evalXY (q i) x.1 x.2 = 0
    let C1 := Bpre.filter fun x => evalXY (q i) x.1 x.2 = 0
    let E := (K ∪ C0 ∪ C1).image (polarAxes b)
    let V := W.image (polarAxes b)
    have hV (x : ℝ × ℝ) (hx : x ∈ V) : x ∈ regCurve G := by
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact tiles.curve_samples i y (hW y hy).1
    have hDivD : ¬ q i ∣ D := by
      intro h
      obtain ⟨x,hx⟩ := hne
      have hz := (tiles.curve_samples i x (hW x hx).1).1
      rw [oriented_eval] at hz
      exact (hW x hx).2.2.2 (eval_eq_zero_of_dvd h hz)
    have hcolors (J : Set (ℝ × ℝ)) (hJ : J ⊆ regCurve G \ ↑E) (hconn : IsPreconnected J)
        (x : ℝ × ℝ) (hx : x ∈ V) (y : ℝ × ℝ) (hy : y ∈ V) (hxJ : x ∈ J) (hyJ : y ∈ J) :
        col (polarAxes b x) = col (polarAxes b y) := by
      let J0 := polarAxes b '' J
      have hJ0 : IsPreconnected J0 := hconn.image _ (polarAxes_continuous b).continuousOn
      have hzero (p : ℝ × ℝ) (hp : p ∈ J0) :
          evalXY (q i) p.1 p.2 = 0 ∧ p ∉ K ∪ C0 ∪ C1 := by
        obtain ⟨z,hz,rfl⟩ := hp
        have he := (oriented_eval (q i) b (polarAxes b z))
        rw [polarAxes_involutive b z] at he
        exact ⟨he.symm.trans (hJ hz).1.1,fun hm =>
          (hJ hz).2 (Finset.mem_image.mpr ⟨_,hm,polarAxes_involutive b z⟩)⟩
      have hnotK (p : ℝ × ℝ) (hp : p ∈ J0) : p ∉ K := fun h =>
        (hzero p hp).2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hnD (p : ℝ × ℝ) (hp : p ∈ J0) : evalXY D p.1 p.2 ≠ 0 := fun h =>
        hDivD ((hKspec p (hzero p hp).1 (hnotK p hp) (Sum.inl ())).mp h)
      have hnB (p : ℝ × ℝ) (hp : p ∈ J0) : R p ∉ tiles.bad := fun h =>
        (hzero p hp).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpre p (hnD p hp) h,(hzero p hp).1⟩))
      have hnotBad (p : ℝ × ℝ) (hp : p ∈ J0) : p ∉ tiles.bad := fun h =>
        (hzero p hp).2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,(hzero p hp).1⟩)))
      have hxP : polarAxes b x ∈ W := by
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
        simpa only [polarAxes_involutive b z] using hz
      have hyP : polarAxes b y ∈ W := by
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
        simpa only [polarAxes_involutive b z] using hz
      have hx0 : polarAxes b x ∈ J0 := Set.mem_image_of_mem _ hxJ
      have hy0 : polarAxes b y ∈ J0 := Set.mem_image_of_mem _ hyJ
      apply Prod.ext
      · exact tiles.boundary.curve_stable i J0 hJ0 (fun z hz => ⟨hnotBad z hz,(hzero z hz).1⟩)
          _ (hW _ hxP).2.1 _ (hW _ hyP).2.1 hx0 hy0
      · exact rational_target_color_const P f q tiles.bad tiles.color tiles.boundary A B D (q i)
          J0 hJ0 hnD hnB (fun z hz j => hKspec z (hzero z hz).1 (hnotK z hz) (Sum.inr (Sum.inl j)))
          (fun z hz j => hKspec z (hzero z hz).1 (hnotK z hz) (Sum.inr (Sum.inr j)))
          hx0 hy0 (hW _ hxP).2.2.1 (hW _ hyP).2.2.1
    have hcol := colors_on_regular_curve G V E (col ∘ polarAxes b) hV hcolors
    have hved : V.image (col ∘ polarAxes b) = W.image col := by
      dsimp only [V]
      rw [Finset.image_image]
      apply Finset.image_congr
      intro p _
      exact congrArg col (polarAxes_involutive b p)
    rw [hved] at hcol
    have hs : (∑ j, (Gfam j).totalDegree) ≤
        1 + 2*(∑ j, (f j).totalDegree) + 2*(∑ j, (q j).totalDegree) := by
      simp only [Fintype.sum_sum_type]
      have h₁ : totalDegree (Gfam (Sum.inl ())) ≤ 1 := affDen_degree a
      have h₂ : (∑ j, (Gfam (Sum.inr (Sum.inl j))).totalDegree) ≤ 2 * ∑ j, (f j).totalDegree := by
        rw [mul_sum]
        exact sum_le_sum fun j _ => graphPullback_degree a (f j)
      have h₃ : (∑ j, (Gfam (Sum.inr (Sum.inr j))).totalDegree) ≤ 2 * ∑ j, (q j).totalDegree := by
        rw [mul_sum]
        exact sum_le_sum fun j _ => graphPullback_degree a (q j)
      simp only [Fintype.sum_unique]
      have hu : (default : Unit) = () := rfl
      rw [hu]
      omega
    have hE : E.card ≤ (q i).totalDegree * (1+2*(∑ j,(f j).totalDegree)+2*(∑ j,(q j).totalDegree)) +
        C0.card + C1.card := Finset.card_image_le.trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (hKcard.trans (Nat.mul_le_mul_left _ hs)) _)) _))
    have hC : (V.image (connectedComponentIn (regCurve G))).card ≤
        ((tiles.part_samples i).image (fun p => connectedComponentIn (regCurve G) (polarAxes b p))).card := by
      dsimp only [V]
      rw [Finset.image_image]
      exact Finset.card_le_card (Finset.image_subset_image (fun _ h => (hW _ h).1))
    exact hcol.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 hE) hC)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Set Finset MvPolynomial
open scoped EuclideanGeometry Classical

theorem all_source_boundary_colors {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Finset (ℝ × ℝ)) (f : ι → XYPolynomial) (q : κ → XYPolynomial) (g : ℕ)
    (tiles : TileGeometry P f q g) (a : ℝ² × ℝ²)
    (hir : ∀ i, Irreducible (q i)) (hnd : ∀ i j, i ≠ j → ¬q i ∣ q j)
    (hdegree : (∑ i, (q i).totalDegree) ≤ ∑ i, (f i).totalDegree)
    (W : Finset (ℝ × ℝ))
    (hW : ∀ x ∈ W, x ∈ P ∧
      rationalXY (affNum a 0) (affNum a 1) (affDen a) x ∈ P ∧
      x ∉ tiles.bad ∧ evalXY (affDen a) x.1 x.2 ≠ 0 ∧
      ∃ j, evalXY (f j) x.1 x.2 = 0) :
    (W.image (planePairColor tiles a)).card ≤
      30 * (∑ i, (f i).totalDegree)^2 + 4 * (P.card/g) := by
  classical
  let R := rationalXY (affNum a 0) (affNum a 1) (affDen a)
  let F := ∑ i, (f i).totalDegree
  let Q := ∑ i, (q i).totalDegree
  obtain ⟨Bpre, hBpre, hpre⟩ := finite_restricted_preimage R _ (projective_rational_injOn a) tiles.bad
  let V (i : κ) := W.filter fun x => x ∈ tiles.part_samples i
  have hcover : W ⊆ Finset.univ.biUnion V := by
    intro x hx
    obtain ⟨i,hi⟩ := tiles.cover_boundary x (hW x hx).1 (hW x hx).2.2.1 (hW x hx).2.2.2.2
    exact Finset.mem_biUnion.mpr ⟨i,mem_univ _,Finset.mem_filter.mpr ⟨hx,hi⟩⟩
  let C (i : κ) := ((tiles.part_samples i).image (fun p =>
      connectedComponentIn (regCurve (orientedPolynomial (tiles.comp_data i) (q i)))
        (polarAxes (tiles.comp_data i) p))).card
  let R₀ (i : κ) := (tiles.bad.filter fun x => evalXY (q i) x.1 x.2 = 0).card
  let R₁ (i : κ) := (Bpre.filter fun x => evalXY (q i) x.1 x.2 = 0).card
  have hper (i : κ) : ((V i).image (planePairColor tiles a)).card ≤
      2 * ((q i).totalDegree * (1+2*F+2*Q) + R₀ i + R₁ i) + C i := by
    apply one_factor_boundary_colors P f q g tiles a i (hir i) (V i) Bpre
      (fun x h₁ h₂ => (hpre x).mpr ⟨h₁,h₂⟩)
    intro x hx
    obtain ⟨hx,hix⟩ := Finset.mem_filter.mp hx
    have h := hW x hx
    exact ⟨hix,h.1,h.2.1,h.2.2.2.1⟩
  have h₀ := sum_cut_roots q hir hnd tiles.bad
  have h₁ := sum_cut_roots q hir hnd Bpre
  have hc := tiles.sample_cap
  have hb := tiles.card_bad
  have hsum := (card_images_cover W Finset.univ (planePairColor tiles a) V hcover).trans
    (sum_le_sum fun i _ => hper i)
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at hsum
  change (W.image (planePairColor tiles a)).card ≤
    2 * (Q * (1+2*F+2*Q) + (∑ i, R₀ i) + (∑ i, R₁ i)) + ∑ i, C i at hsum
  have hQF : Q ≤ F := hdegree
  have hQsq := Nat.pow_le_pow_left hQF 2
  have hQprod : Q * F ≤ F * F := Nat.mul_le_mul_right _ hQF
  have hQpp : Q ≤ F^2 := by
    have h : F ≤ F*F := by
      by_cases h : F = 0
      · simp [h]
      · exact le_mul_of_one_le_right' (by omega)
    exact hQF.trans (by simpa [sq] using h)
  change (∑ i, R₀ i) ≤ tiles.bad.card + Q^2 at h₀
  change (∑ i, R₁ i) ≤ Bpre.card + Q^2 at h₁
  change (∑ i, C i) ≤ 6*Q^2 at hc
  change tiles.bad.card ≤ 2*Q^2+P.card/g at hb
  change (W.image (planePairColor tiles a)).card ≤ 30*F^2+4*(P.card/g)
  nlinarith only [hsum,h₀,h₁,hc,hb,hBpre,hQsq,hQprod,hQpp,Nat.zero_le (F^2)]

end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Set Finset MvPolynomial
open scoped EuclideanGeometry Classical

noncomputable def productTileColor {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Finset (ℝ × ℝ)} {f : ι → XYPolynomial} {q : κ → XYPolynomial} {g : ℕ}
    (tiles : TileGeometry P f q g) (uv : ℝ² × ℝ²) : TileTag ι κ × TileTag ι κ :=
  (tiles.color (xy uv.1), tiles.color (xy uv.2))

lemma source_bad_count {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Finset (ℝ × ℝ)} {f : ι → XYPolynomial} {q : κ → XYPolynomial} {g : ℕ}
    (tiles : TileGeometry P f q g) (a : ℝ² × ℝ²) (Z : Finset (ℝ² × ℝ²))
    (hZ : ∀ uv ∈ Z, projectiveIncidence 2 a uv)
    (hbad : ∀ uv ∈ Z, xy uv.1 ∈ tiles.bad) :
    (Z.image (productTileColor tiles)).card ≤ tiles.bad.card := by
  classical
  refine Finset.card_image_le.trans (Finset.card_le_card_of_injOn (fun uv => xy uv.1) hbad ?_)
  intro uv huv uw huw he
  have he' := xy_injective he
  exact Prod.ext he' ((actualProjective_eq_of_incidence (hZ uv huv)).symm.trans
    ((congrArg (actualProjective a) he').trans (actualProjective_eq_of_incidence (hZ uw huw))))

lemma swap_color_count {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Finset (ℝ × ℝ)} {f : ι → XYPolynomial} {q : κ → XYPolynomial} {g : ℕ}
    (tiles : TileGeometry P f q g) (Z : Finset (ℝ² × ℝ²)) :
    ((Z.image Prod.swap).image (productTileColor tiles)).card =
      (Z.image (productTileColor tiles)).card := by
  classical
  calc
    _ = (Z.image (Prod.swap ∘ productTileColor tiles)).card := by
      rw [Finset.image_image]
      rfl
    _ = _ := by
      rw [← Finset.image_image, Finset.card_image_of_injective _ Prod.swap_injective]

lemma source_boundary_count {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Finset (ℝ × ℝ)} {f : ι → XYPolynomial} {q : κ → XYPolynomial} {g : ℕ}
    (tiles : TileGeometry P f q g) (a : ℝ² × ℝ²) (Z : Finset (ℝ² × ℝ²))
    (hir : ∀ i, Irreducible (q i)) (hnd : ∀ i j, i ≠ j → ¬q i ∣ q j)
    (hdegree : (∑ i, (q i).totalDegree) ≤ ∑ i, (f i).totalDegree)
    (hZ : ∀ uv ∈ Z, projectiveIncidence 2 a uv)
    (hP : ∀ uv ∈ Z, xy uv.1 ∈ P ∧ xy uv.2 ∈ P)
    (hB : ∀ uv ∈ Z, xy uv.1 ∉ tiles.bad ∧ ∃ j, evalXY (f j) (xy uv.1).1 (xy uv.1).2 = 0) :
    (Z.image (productTileColor tiles)).card ≤ 30*(∑ i, (f i).totalDegree)^2 + 4*(P.card/g) := by
  classical
  let W := Z.image (fun uv => xy uv.1)
  have hW := all_source_boundary_colors P f q g tiles a hir hnd hdegree W (by
    intro x hx
    obtain ⟨uv,huv,rfl⟩ := Finset.mem_image.mp hx
    rw [incidence_at_rational (hZ uv huv), affDen_eval]
    exact ⟨(hP uv huv).1, (hP uv huv).2, (hB uv huv).1, (hZ uv huv).2.1, (hB uv huv).2⟩)
  convert hW using 1
  dsimp only [W]
  rw [Finset.image_image]
  congr 1
  apply Finset.image_congr
  intro uv huv
  change (tiles.color (xy uv.1), tiles.color (xy uv.2)) =
    (tiles.color (xy uv.1), tiles.color (rationalXY _ _ _ (xy uv.1)))
  rw [incidence_at_rational (hZ uv huv)]

lemma interior_color_count {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Finset (ℝ × ℝ)} {f : ι → XYPolynomial} {q : κ → XYPolynomial} {g : ℕ}
    (tiles : TileGeometry P f q g) (a : ℝ² × ℝ²) (Z : Finset (ℝ² × ℝ²))
    (hZ : ∀ uv ∈ Z, projectiveIncidence 2 a uv)
    (hbad : ∀ uv ∈ Z, xy uv.1 ∉ tiles.bad ∧ xy uv.2 ∉ tiles.bad)
    (hN : ∀ uv ∈ Z, ∀ i,
      evalXY (f i) (xy uv.1).1 (xy uv.1).2 ≠ 0 ∧ evalXY (f i) (xy uv.2).1 (xy uv.2).2 ≠ 0) :
    (Z.image (productTileColor tiles)).card ≤ 2 * (2 * (3 * (∑ i, (f i).totalDegree) + 1))^2 := by
  classical
  apply le_trans _ (interior_joint_signs_bound f Z a hZ hN)
  apply card_image_le_of_refines Z
  intro uv huv uw huw he
  change (tiles.color (xy uv.1), tiles.color (xy uv.2)) =
    (tiles.color (xy uw.1), tiles.color (xy uw.2))
  rw [tiles.color_off _ (hbad uv huv).1 (fun i => (hN uv huv i).1),
    tiles.color_off _ (hbad uv huv).2 (fun i => (hN uv huv i).2),
    tiles.color_off _ (hbad uw huw).1 (fun i => (hN uw huw i).1),
    tiles.color_off _ (hbad uw huw).2 (fun i => (hN uw huw i).2)]
  exact Prod.ext (congrArg Sum.inl (congrArg Prod.fst he)) (congrArg Sum.inl (congrArg Prod.snd he))

theorem projective_tile_cost {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Finset (ℝ × ℝ)} {f : ι → XYPolynomial} {q : κ → XYPolynomial} {g : ℕ}
    (tiles : TileGeometry P f q g) (a : ℝ² × ℝ²) (Z : Finset (ℝ² × ℝ²))
    (hir : ∀ i, Irreducible (q i)) (hnd : ∀ i j, i ≠ j → ¬q i ∣ q j)
    (hdegree : (∑ i, (q i).totalDegree) ≤ ∑ i, (f i).totalDegree)
    (hZ : ∀ uv ∈ Z, projectiveIncidence 2 a uv)
    (hP : ∀ uv ∈ Z, xy uv.1 ∈ P ∧ xy uv.2 ∈ P) :
    (Z.image (productTileColor tiles)).card ≤
      200 * ((∑ i, (f i).totalDegree)^2 + P.card/g + 1) := by
  classical
  let B (p : ℝ²) := xy p ∈ tiles.bad
  let N (p : ℝ²) := ∀ j, evalXY (f j) (xy p).1 (xy p).2 ≠ 0
  let T₀ := Z.filter fun uv => B uv.1
  let T₁ := Z.filter fun uv => B uv.2
  let T₂ := Z.filter fun uv => ¬B uv.1 ∧ ¬B uv.2 ∧ N uv.1 ∧ N uv.2
  let T₃ := Z.filter fun uv => ¬B uv.1 ∧ ¬N uv.1
  let T₄ := Z.filter fun uv => ¬B uv.2 ∧ ¬N uv.2
  let c := productTileColor tiles
  have h₀ : (T₀.image c).card ≤ tiles.bad.card :=
    source_bad_count tiles a T₀ (fun uv h => hZ uv (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2)
  have h₁ : (T₁.image c).card ≤ tiles.bad.card := by
    rw [← swap_color_count tiles T₁]
    apply source_bad_count tiles a.swap
    · intro _ h
      obtain ⟨uv,hh,rfl⟩ := mem_image.mp h
      exact projective_incidence_reverse (hZ uv (mem_filter.mp hh).1)
    · intro _ h
      obtain ⟨uv,hh,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hh).2
  have h₂ : (T₂.image c).card ≤ 2 * (2 * (3 * (∑ i, (f i).totalDegree) + 1))^2 :=
    interior_color_count tiles a T₂ (fun uv h => hZ uv (mem_filter.mp h).1)
      (fun _ h => ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1⟩)
      (fun _ h j => ⟨(mem_filter.mp h).2.2.2.1 j,(mem_filter.mp h).2.2.2.2 j⟩)
  have h₃ : (T₃.image c).card ≤ 30*(∑ i,(f i).totalDegree)^2 + 4*(P.card/g) := by
    apply source_boundary_count tiles a T₃ hir hnd hdegree
      (fun uv h => hZ uv (mem_filter.mp h).1) (fun uv h => hP uv (mem_filter.mp h).1)
    intro uv huv
    have hb := (mem_filter.mp huv).2
    exact ⟨hb.1, by simpa [N] using hb.2⟩
  have h₄ : (T₄.image c).card ≤ 30*(∑ i,(f i).totalDegree)^2 + 4*(P.card/g) := by
    rw [← swap_color_count tiles T₄]
    apply source_boundary_count tiles a.swap _ hir hnd hdegree
    · intro _ h
      obtain ⟨uv,hh,rfl⟩ := mem_image.mp h
      exact projective_incidence_reverse (hZ uv (mem_filter.mp hh).1)
    · intro _ h
      obtain ⟨uv,hh,rfl⟩ := mem_image.mp h
      exact (hP uv (mem_filter.mp hh).1).symm
    · intro _ h
      obtain ⟨uv,hh,rfl⟩ := mem_image.mp h
      have hb := (mem_filter.mp hh).2
      exact ⟨hb.1, by simpa [N] using hb.2⟩
  have hcover : Z ⊆ T₀ ∪ T₁ ∪ T₂ ∪ T₃ ∪ T₄ := by
    intro uv huv
    simp only [T₀,T₁,T₂,T₃,T₄,Finset.mem_union,Finset.mem_filter,huv,true_and]
    tauto
  have hsum := Finset.card_le_card (Finset.image_subset_image (f := c) hcover)
  simp only [Finset.image_union] at hsum
  have hsum' := hsum.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        (Finset.card_union_le _ _) (le_refl _))) (le_refl _))) (le_refl _)))
  let D := ∑ i, (f i).totalDegree
  have hds : (∑ i, (q i).totalDegree)^2 ≤ D^2 := Nat.pow_le_pow_left hdegree 2
  have hb := tiles.card_bad
  have hD : D ≤ D^2 + 1 := by
    by_cases hh : D = 0
    · simp [hh]
    · nlinarith only [Nat.mul_le_mul_left D (show 1 ≤ D by omega)]
  change (Z.image c).card ≤ 200*(D^2+P.card/g+1)
  change (T₂.image c).card ≤ 2 * (2 * (3 * D + 1))^2 at h₂
  change (T₃.image c).card ≤ 30*D^2+4*(P.card/g) at h₃
  change (T₄.image c).card ≤ 30*D^2+4*(P.card/g) at h₄
  have hp : 2 * (2 * (3 * D + 1))^2 ≤ 120 * D^2 + 56 := by
    zify [Nat.zero_le D] at hD ⊢
    nlinarith only [hD]
  have h₂' := h₂.trans hp
  omega
end OMA.UnitArea1086

namespace OMA.UnitArea1086

open Set Finset MvPolynomial
open scoped EuclideanGeometry Classical

lemma finset_filter_dec_eq {α : Type*} (S : Finset α) (p : α → Prop)
    (d e : DecidablePred p) : @Finset.filter α p d S = @Finset.filter α p e S := by
  rw [show d = e from Subsingleton.elim _ _]

lemma finset_image_dec_eq {α β : Type*} (S : Finset α) (f : α → β)
    (d e : DecidableEq β) : @Finset.image α β d f S = @Finset.image α β e f S := by
  rw [show d = e from Subsingleton.elim _ _]

lemma planar_product_cap {ι κ : Type*} [Fintype ι] [Fintype κ] {P : Finset ℝ²}
    {f : ι → XYPolynomial} {q : κ → XYPolynomial} {g : ℕ}
    (tiles : TileGeometry (P.image xy) f q g) (i : TileTag ι κ × TileTag ι κ) :
    (cellPoints (P ×ˢ P) (productTileColor tiles) i).card ≤ g^2 := by
  classical
  let S (j : TileTag ι κ) := P.filter fun u => tiles.color (xy u) = j
  have hS (j : TileTag ι κ) : (S j).card ≤ g := by
    have hh : (S j).image xy = (P.image xy).filter fun p => tiles.color p = j := by
      ext p
      constructor
      · intro hp
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
        exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩
      · intro hp
        obtain ⟨hp,hc⟩ := mem_filter.mp hp
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
        exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,hc⟩,rfl⟩
    have h := tiles.tile_cap j
    rw [← hh, Finset.card_image_of_injective _ xy_injective] at h
    exact h
  have hh : cellPoints (P ×ˢ P) (productTileColor tiles) i = S i.1 ×ˢ S i.2 := by
    ext uv
    rcases i with ⟨i,j⟩
    unfold cellPoints
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    change (_ ∧ (_,_) = (i,j)) ↔ _
    rw [Prod.mk.injEq]
    tauto
  rw [hh, Finset.card_product, pow_two]
  exact Nat.mul_le_mul (hS _) (hS _)

theorem bounded_projective_partition : BoundedProjectivePartition := by
  classical
  refine ⟨20000, by norm_num, ?_⟩
  intro P hP
  let n := P.card
  have hn : 0 < n := card_pos.mpr hP
  obtain ⟨t,hr,hdiv,hrx,hgx⟩ := balanced_scale n hn
  let r := (2:ℕ)^t
  let g := n / r^2 + 1
  let x := (n:ℝ)^(1/3:ℝ)
  change 0 < r at hr
  change n/g ≤ r^2 at hdiv
  change (r : ℝ) ≤ x at hrx
  change (g : ℝ) ≤ 9*x at hgx
  let Q := P.image xy
  have hQ : Q.card = n := Finset.card_image_of_injective _ xy_injective
  obtain ⟨f,hf,hdegree,hfCap⟩ := balanced_sign_cells P t
  obtain ⟨K,hKir,hKnd,hKdegree,hKeq⟩ := factor_cover_of_nonzero_polynomials f hf
  let κ := {u // u ∈ K}
  let q : κ → XYPolynomial := Subtype.val
  let D := ∑ i,(f i).totalDegree
  have hD : D ≤ 4*r := hdegree.trans (Nat.mul_le_mul_left 4 (Nat.sub_le _ _))
  have hpow : 2^(2*t) = r^2 := by rw [mul_comm 2 t, pow_mul]
  have hir (i : κ) : Irreducible (q i) := hKir i.val i.property
  have hnd (i j : κ) (hne : i ≠ j) : ¬ q i ∣ q j :=
    hKnd i.val i.property j.val j.property (fun h => hne (Subtype.ext h))
  have hqd : (∑ i, (q i).totalDegree) ≤ D := by
    change (∑ i ∈ K.attach, (i.val : XYPolynomial).totalDegree) ≤ _
    rw [Finset.sum_attach]
    exact hKdegree
  have heq (p : ℝ × ℝ) : (∃ i, evalXY (f i) p.1 p.2 = 0) ↔
      ∃ j, evalXY (q j) p.1 p.2 = 0 := by
    rw [hKeq p]
    exact ⟨fun ⟨u,hu,hz⟩ => ⟨⟨u,hu⟩,hz⟩,fun ⟨u,h⟩ => ⟨u.val,u.property,h⟩⟩
  have hcap (b : Fin (2*t) → Bool) : (Q.filter fun p =>
      (∀ i, evalXY (f i) p.1 p.2 ≠ 0) ∧ polySigns f p = b).card ≤ g := by
    rw [show Q = P.image xy from rfl, sign_cell_coordinates,
      Finset.card_image_of_injective _ xy_injective]
    exact (hfCap b).trans (by rw [hpow]; exact Nat.le_succ _)
  have hex : Nonempty (TileGeometry Q f q g) := by
    apply construct_planar_tiles Q f q g (Nat.succ_pos _) hir hnd heq
    intro b
    convert hcap b using 2 <;> apply finset_filter_dec_eq
  obtain ⟨tiles⟩ := hex
  let S := Q.image tiles.color
  let cells := S ×ˢ S
  let c := productTileColor tiles
  let E := P ×ˢ P
  have hmem : ∀ u ∈ E, c u ∈ cells := by
    intro u hu
    obtain ⟨h₁,h₂⟩ := mem_product.mp hu
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_image_of_mem _ h₁),
      mem_image_of_mem _ (mem_image_of_mem _ h₂)⟩
  have hDsq : D^2 ≤ 16*r^2 := by
    simpa [mul_pow] using Nat.pow_le_pow_left hD 2
  have hqds : (∑ i, (q i).totalDegree)^2 ≤ 16*r^2 :=
    (Nat.pow_le_pow_left hqd 2).trans hDsq
  have hS : S.card ≤ 131*r^2 := by
    have hh := tiles.card_tiles
    rw [Fintype.card_fin,hpow,hQ] at hh
    have hh' : S.card ≤ r^2 + 8*(∑ i, (q i).totalDegree)^2 + 2*(n/g) := by
      convert hh using 2 <;> apply finset_image_dec_eq
    omega
  have hlabels (a : ℝ² × ℝ²) (ha : a ∈ E) :
      ((E.filter fun u => projectiveIncidence 2 a u).image c).card ≤ 3600*r^2 := by
    have h := projective_tile_cost tiles a (E.filter fun u => projectiveIncidence 2 a u)
      hir hnd hqd (fun u hu => (mem_filter.mp hu).2) (fun u hu =>
        let hh := mem_product.mp (mem_filter.mp hu).1
        ⟨mem_image_of_mem _ hh.1,mem_image_of_mem _ hh.2⟩)
    rw [hQ] at h
    have h' : ((E.filter fun u => projectiveIncidence 2 a u).image c).card ≤
        200*(D^2+n/g+1) := by
      convert h using 2 <;> apply finset_image_dec_eq
    have hr₂ : 1 ≤ r^2 := Nat.one_le_pow 2 r hr
    omega
  have hcost : (∑ i ∈ cells, (cellLabels E E (projectiveIncidence 2) c i).card) ≤ n^2 * (3600*r^2) := by
    rw [active_cells_double_count E E cells c _ hmem]
    calc
      _ ≤ ∑ _ ∈ E, 3600*r^2 := sum_le_sum hlabels
      _ = n^2 * (3600*r^2) := by simp [E, Finset.card_product, n, pow_two]
  have hnx : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hnpos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hx : 0 ≤ x := Real.rpow_nonneg hnx _
  have hx₂ : x^2 = (n:ℝ)^(2/3:ℝ) := by
    have hh : (x^2 : ℝ) = x^(2:ℕ) := rfl
    rw [hh, ← Real.rpow_natCast]
    dsimp [x]
    rw [← Real.rpow_mul hnx]
    norm_num
  have hx₄ : x^4 = (n:ℝ)^(4/3:ℝ) := by
    have hh : (x^4 : ℝ) = x^(4:ℕ) := rfl
    rw [hh, ← Real.rpow_natCast]
    dsimp [x]
    rw [← Real.rpow_mul hnx]
    norm_num
  have hnx₂ : (n:ℝ)^2 * x^2 = (n:ℝ)^(8/3:ℝ) := by
    rw [hx₂, ← Real.rpow_natCast, ← Real.rpow_add hnpos]
    norm_num
  refine ⟨_,cells,c,hmem,?_,?_,?_⟩
  · have hc : cells.card ≤ (131*r^2)^2 := by
      change (S ×ˢ S).card ≤ _
      rw [Finset.card_product,pow_two]
      exact Nat.mul_le_mul hS hS
    have hh : (cells.card : ℝ) ≤ (131*(r:ℝ)^2)^2 := by exact_mod_cast hc
    have hr₄ := pow_le_pow_left₀ (Nat.cast_nonneg r) hrx (4:ℕ)
    rw [← hx₄]
    calc
      _ ≤ (131*(r:ℝ)^2)^2 := hh
      _ = 17161*(r:ℝ)^4 := by ring
      _ ≤ 17161*x^4 := mul_le_mul_of_nonneg_left hr₄ (by positivity)
      _ ≤ _ := by nlinarith only [show 0 ≤ x^4 by positivity]
  · intro i hi
    have hh : ((cellPoints E c i).card : ℝ) ≤ (g:ℝ)^2 := by
      exact_mod_cast planar_product_cap tiles i
    have hg₂ := pow_le_pow_left₀ (Nat.cast_nonneg g) hgx (2:ℕ)
    rw [← hx₂]
    calc
      _ ≤ (g:ℝ)^2 := hh
      _ ≤ (9*x)^2 := hg₂
      _ = 81*x^2 := by ring
      _ ≤ _ := by nlinarith only [sq_nonneg x]
  · change (∑ i ∈ cells, ((cellLabels E E (projectiveIncidence 2) c i).card : ℝ)) ≤ _
    have hh : (∑ i ∈ cells, ((cellLabels E E (projectiveIncidence 2) c i).card : ℝ)) ≤
        (n:ℝ)^2 * (3600*(r:ℝ)^2) := by exact_mod_cast hcost
    have hr₂ := pow_le_pow_left₀ (Nat.cast_nonneg r) hrx (2:ℕ)
    rw [← hnx₂]
    calc
      _ ≤ (n:ℝ)^2 * (3600*(r:ℝ)^2) := hh
      _ ≤ (n:ℝ)^2 * (3600*x^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr₂ (by positivity)) (by positivity)
      _ = 3600*((n:ℝ)^2*x^2) := by ring
      _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg (n:ℝ)) (sq_nonneg x)]

end OMA.UnitArea1086

theorem OMA.UnitArea1086Bounds.case2 : OMA.UnitArea1086Bounds.H2 := by
  exact OMA.UnitArea1086.h2_of_projective_partition OMA.UnitArea1086.bounded_projective_partition

theorem OMA.solution : OMA.R_Erdos1086_erdos_1086_variants_raz_sharir_R2.H2 := by
  obtain ⟨C, hC, bound⟩ := OMA.UnitArea1086Bounds.uniform_bound
    OMA.UnitArea1086Bounds.case1 OMA.UnitArea1086Bounds.case2
  let K := ⌈C^9⌉₊
  refine ⟨K, fun n => ?_⟩
  have hK : C^9 ≤ (K : ℝ) := Nat.le_ceil _
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg (Erdos1086.g n)) (bound n) 9
  have exponent : ((n : ℝ) ^ (20 / 9 : ℝ)) ^ (9 : ℕ) = (n : ℝ) ^ (20 : ℕ) := by
    calc
      _ = (n : ℝ) ^ ((20 / 9 : ℝ) * (9 : ℝ)) := by
        rw [Real.rpow_mul (Nat.cast_nonneg n)]
        simpa only [Nat.cast_ofNat] using (Real.rpow_natCast ((n : ℝ) ^ (20 / 9 : ℝ)) 9).symm
      _ = _ := by norm_num
  rw [mul_pow, exponent] at hp
  have result := hp.trans (mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ (n : ℝ)^20))
  exact_mod_cast result
