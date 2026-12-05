import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R1

/-!
Represent a point set with distinct abscissas as the graph of a single
function. At each marked point its four-point lines have distinct slopes.
The fiber of each such slope consists of precisely three other abscissas.
-/

open EuclideanGeometry Finset
open scoped Classical
open OMA.R_Erdos101_erdos_101_R1 (four_points)

namespace OMA.GraphSecants

/-- Removing the marked abscissa leaves exactly the other points with slope m. -/
theorem graph_fiber {X : Finset ℝ} {f : ℝ → ℝ} {x m : ℝ} (hx : x ∈ X) :
    ((X.erase x).filter (fun z => f z - f x = m * (z - x))).card + 1 =
      (X.filter (fun z => f z = m * z + (f x - m * x))).card := by
  rw [filter_erase]
  have he : X.filter (fun z => f z - f x = m * (z - x)) =
      X.filter (fun z => f z = m * z + (f x - m * x)) := by
    apply filter_congr
    intro z _
    constructor <;> intro h <;> linarith only [h]
  rw [he]
  exact card_erase_add_one (mem_filter.mpr ⟨hx, by ring⟩)

private theorem graph_collinear (m b : ℝ) :
    Collinear ℝ {z : ℝ² | z 1 = m * z 0 + b} := by
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨!₂[0, b], !₂[1, m], ?_⟩
  intro z hz
  refine ⟨z 0, ?_⟩
  ext i
  fin_cases i
  · change z 0 = z 0 * 1 + 0
    ring
  · change z 1 = z 0 * m + b
    exact (show z 1 = m * z 0 + b from hz).trans (by ring)

private theorem slope_chart {p q : ℝ²} (hx : p 0 ≠ q 0) :
    ∃ m b : ℝ, ∀ z : ℝ², z ∈ line[ℝ, p, q] ↔ z 1 = m * z 0 + b := by
  let m := (q 1 - p 1) / (q 0 - p 0)
  let b := p 1 - m * p 0
  have hp : p 1 = m * p 0 + b := by dsimp [b]; ring
  have hq : q 1 = m * q 0 + b := by
    dsimp [m, b]
    field_simp [sub_ne_zero.mpr hx.symm]
    ring
  refine ⟨m, b, fun z => ⟨?_, ?_⟩⟩
  · intro hz
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (1 - t) * hp + t * hq
  · intro hz
    exact (graph_collinear m b).mem_affineSpan_of_mem_of_ne hp hq hz
      (fun e => hx (congrArg (fun z : ℝ² => z 0) e))

private abbrev abscissa (p : ℝ²) : ℝ := p 0

private theorem graph_count {S : Finset ℝ²} {f : ℝ → ℝ}
    (inj : Set.InjOn abscissa (↑S : Set ℝ²)) (hf : ∀ p ∈ S, p 1 = f (p 0)) (m b : ℝ) :
    ((S.image abscissa).filter fun x => f x = m * x + b).card =
      (S.filter fun p => p 1 = m * p 0 + b).card := by
  rw [filter_image, card_image_of_injOn (inj.mono (coe_subset.mpr (filter_subset _ S)))]
  apply congrArg Finset.card
  exact filter_congr fun p hp => by rw [hf p hp]

private theorem graph_cap {S : Finset ℝ²} (cap : NonCollinearFor 5 (↑S : Set ℝ²)) (m b : ℝ) :
    (S.filter (fun z => z 1 = m * z 0 + b)).card ≤ 4 := by
  by_contra h
  obtain ⟨V, sub, count⟩ := exists_subset_card_eq
    (show 5 ≤ (S.filter fun z => z 1 = m * z 0 + b).card by omega)
  exact cap (↑V : Set ℝ²) (coe_subset.mpr (sub.trans (filter_subset _ S))) V.finite_toSet
    (by simpa using count) ((graph_collinear m b).subset (fun z hz => (mem_filter.mp (sub hz)).2))

/-- At a fixed point, the lines of any four-point pencil admit distinct slope
labels, each realized by exactly three other abscissas of the graph. -/
theorem slope_pencil {S : Finset ℝ²} {p : ℝ²} {f : ℝ → ℝ}
    (hp : p ∈ S) (inj : Set.InjOn (fun z : ℝ² => z 0) (↑S : Set ℝ²))
    (hf : ∀ z ∈ S, z 1 = f (z 0)) (A : Finset (AffineSubspace ℝ ℝ²))
    (rich : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (↑S : Set ℝ²)) :
    ∃ D : Finset ℝ, D.card = A.card ∧ ∀ m ∈ D,
      (((S.image (fun z => z 0)).erase (p 0)).filter
        (fun u => f u - f (p 0) = m * (u - p 0))).card = 3 := by
  have code (L : ↥A) : ∃ m : ℝ, ∀ z : ℝ²,
      z ∈ L.val ↔ z 1 = m * z 0 + (f (p 0) - m * p 0) := by
    obtain ⟨focus, hL⟩ := rich L.val L.property
    obtain ⟨a, ha, b, hb, hab, he⟩ := hL.1
    obtain ⟨m, c, chart⟩ := slope_chart (fun e => hab (inj ha hb e))
    have line_eq (z : ℝ²) : z ∈ L.val ↔ z 1 = m * z 0 + c := he ▸ chart z
    have at_p := (line_eq p).mp focus
    rw [hf p hp] at at_p
    refine ⟨m, fun z => ?_⟩
    rw [line_eq]
    constructor <;> intro h <;> linarith only [at_p, h]
  choose label chart using code
  have unique : Function.Injective label := by
    intro L K eq
    apply Subtype.ext
    ext z
    exact (chart L z).trans (eq ▸ (chart K z).symm)
  refine ⟨A.attach.image label, by simp [card_image_of_injective _ unique], ?_⟩
  intro m hm
  obtain ⟨L, _, rfl⟩ := mem_image.mp hm
  have hfilter : (S.filter fun z => z 1 = label L * z 0 + (f (p 0) - label L * p 0)) =
      S.filter (fun z => z ∈ L.val) := filter_congr fun z _ => (chart L z).symm
  have four := graph_count inj hf (label L) (f (p 0) - label L * p 0)
  rw [hfilter, four_points (rich L.val L.property).2] at four
  have fiber := graph_fiber (f := f) (m := label L) (mem_image_of_mem abscissa hp)
  rw [four] at fiber
  exact Nat.add_right_cancel (show _ + 1 = 3 + 1 from fiber)

end OMA.GraphSecants

open OMA.GraphSecants in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R1.H1 := by
  intro τ _ S T sub vertical cap _ stars
  let xcoord (p : ↥S) : ℝ := p.val 0
  let ycoord (p : ↥S) : ℝ := p.val 1
  have inj : Set.InjOn abscissa (↑S : Set ℝ²) := by
    intro p hp q hq eq
    exact vertical p hp q hq eq
  have xinj : Function.Injective xcoord := fun a b eq => Subtype.ext (inj a.prop b.prop eq)
  let f := Function.extend xcoord ycoord (fun _ => 0)
  have hf (p : ℝ²) (hp : p ∈ S) : p 1 = f (p 0) :=
    (xinj.extend_apply ycoord (fun _ => 0) ⟨p, hp⟩).symm
  refine ⟨f, hf, fun m b => (graph_count inj hf m b).le.trans (graph_cap cap m b), ?_⟩
  intro x hx
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  obtain ⟨A, large, rich⟩ := stars p hp
  obtain ⟨D, count, three⟩ := slope_pencil (sub hp) inj hf A rich
  let pair (m : ℝ) := (m, f (p 0) - m * p 0)
  have pinj : Function.Injective pair := fun a b e => congrArg Prod.fst e
  refine ⟨D.image pair, ?_, ?_⟩
  · rw [card_image_of_injOn inj, card_image_of_injective _ pinj, count]
    exact large
  · intro mb hmb
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hmb
    refine ⟨by dsimp [pair]; ring, ?_⟩
    have fiber := graph_fiber (f := f) (m := m) (mem_image_of_mem abscissa (sub hp))
    rw [three m hm] at fiber
    exact fiber.le
