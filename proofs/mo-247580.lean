import OMAStatements.S_mo_247580
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.Abel

open Matrix
open OMA.S_mo_247580

private abbrev Vertex := ZMod 72
private abbrev Color := Fin 16
private abbrev Mat := Matrix Vertex Vertex ℝ

private def color (d : Vertex) : Color :=
  let u := d.val % 8
  let v := d.val % 9
  let vLevel := if v = 0 then 0 else if v % 3 = 0 then 1 else 2
  if u = 0 then
    if vLevel = 0 then 0 else if vLevel = 1 then 1 else 2
  else if u = 4 then
    if vLevel = 0 then 3 else if vLevel = 1 then 4 else 5
  else if vLevel = 0 then
    if u % 2 = 0 then 6 else 11
  else
    let up := if u % 2 = 0 then decide (u = 2) else decide (u % 4 = 1)
    let vp := if vLevel = 1 then decide (v = 3) else decide (v % 3 = 1)
    if u % 2 = 0 then
      if vLevel = 1 then (if up = vp then 7 else 8) else (if up = vp then 9 else 10)
    else
      if vLevel = 1 then (if up = vp then 12 else 13) else (if up = vp then 14 else 15)

private def representative (c : Color) : Vertex :=
  (#[0, 24, 8, 36, 12, 4, 18, 6, 30, 10, 2, 9, 15, 3, 1, 5] : Array Vertex)[c.val]!

private def swap (c : Color) : Color :=
  if c = 14 then 15 else if c = 15 then 14 else c

private theorem color_representative : ∀ c, color (representative c) = c := by decide

private theorem color_zero : ∀ d, color d = 0 ↔ d = 0 := by decide

private theorem color_neg : ∀ d, color (-d) = color d := by decide

private theorem swap_involutive : ∀ c, swap (swap c) = c := by decide

private theorem swap_zero : ∀ c, swap c = 0 ↔ c = 0 := by decide

private def vertices : List Vertex := List.finRange 72

private theorem vertices_nodup : vertices.Nodup := List.nodup_finRange 72

private theorem vertices_toFinset : vertices.toFinset = (Finset.univ : Finset Vertex) :=
  List.toFinset_finRange 72

private def labels (d : Vertex) : List (Color × Color) :=
  vertices.map fun t => (color t, color (d - t))

private def multiplier (i : Fin 12) : ℕ :=
  (#[1, 11, 13, 23, 25, 35, 37, 47, 49, 59, 61, 71] : Array ℕ)[i.val]!

private theorem multiplier_coprime : ∀ i, (multiplier i).Coprime 72 := by decide

set_option maxRecDepth 4000 in
private theorem multiplier_color : ∀ (i : Fin 12) (d : Vertex),
    color ((multiplier i : Vertex) * d) = color d := by decide +kernel

private theorem orbit_representative : ∀ d : Vertex,
    ∃ i : Fin 12, (multiplier i : Vertex) * d = representative (color d) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem representative_swap : ∀ c : Color,
    ((labels (representative c)).map (Prod.map swap swap)).Perm
      (labels (representative (swap c))) := by decide +kernel

private def entryMatrix (f : Color → ℝ) : Mat :=
  Matrix.of fun u v => f (color (v - u))

private def entryAt (A : Mat) (c : Color) : ℝ := A 0 (representative c)

private theorem entryAt_matrix (f : Color → ℝ) (c : Color) :
    entryAt (entryMatrix f) c = f c := by
  simp [entryAt, entryMatrix, color_representative]

private noncomputable def entryProduct (f g : Color → ℝ) (d : Vertex) : ℝ :=
  ((labels d).map fun c => f c.1 * g c.2).sum

private theorem entryProduct_eq_sum (f g : Color → ℝ) (d : Vertex) :
    (∑ t : Vertex, f (color t) * g (color (d - t))) = entryProduct f g d := by
  rw [← vertices_toFinset, List.sum_toFinset _ vertices_nodup]
  unfold entryProduct labels
  rw [List.map_map]
  rfl

private theorem entryProduct_at_representative (f g : Color → ℝ) (d : Vertex) :
    entryProduct f g (representative (color d)) = entryProduct f g d := by
  obtain ⟨i, hi⟩ := orbit_representative d
  rw [← hi, ← entryProduct_eq_sum, ← entryProduct_eq_sum]
  symm
  let unit := ZMod.unitOfCoprime (multiplier i) (multiplier_coprime i)
  refine Fintype.sum_equiv (Units.mulLeft unit) _ _ fun t => ?_
  change f (color t) * g (color (d - t)) =
    f (color ((multiplier i : Vertex) * t)) *
      g (color ((multiplier i : Vertex) * d - (multiplier i : Vertex) * t))
  rw [← mul_sub, multiplier_color, multiplier_color]

private theorem matrix_product_at (f g : Color → ℝ) (u v : Vertex) :
    (entryMatrix f * entryMatrix g) u v = entryProduct f g (v - u) := by
  rw [Matrix.mul_apply]
  change (∑ t : Vertex, f (color (t - u)) * g (color (v - t))) = _
  calc
    _ = ∑ t : Vertex, f (color t) * g (color ((v - u) - t)) := by
      refine Fintype.sum_equiv (Equiv.addRight (-u)) _ _ fun t => ?_
      change f (color (t - u)) * g (color (v - t)) =
        f (color (t + -u)) * g (color (v - u - (t + -u)))
      rw [← sub_eq_add_neg]
      rw [show v - u - (t - u) = v - t by abel]
    _ = _ := entryProduct_eq_sum f g (v - u)

private theorem matrix_product (f g : Color → ℝ) :
    entryMatrix (fun c => entryProduct f g (representative c)) =
      entryMatrix f * entryMatrix g := by
  ext u v
  rw [matrix_product_at]
  exact entryProduct_at_representative f g (v - u)

private def scalarEntries (x : ℝ) (c : Color) : ℝ := if c = 0 then x else 0

private theorem matrix_scalar (x : ℝ) :
    entryMatrix (scalarEntries x) = algebraMap ℝ Mat x := by
  ext u v
  rw [Matrix.algebraMap_matrix_apply]
  change (if color (v - u) = 0 then x else 0) = if u = v then x else 0
  simp only [color_zero, sub_eq_zero, eq_comm]

private noncomputable def fullScheme : Subalgebra ℝ Mat where
  carrier := Set.range entryMatrix
  mul_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨_, matrix_product f g⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨fun c => f c + g c, rfl⟩
  zero_mem' := ⟨fun _ => 0, rfl⟩
  one_mem' := ⟨scalarEntries 1, by simp [matrix_scalar]⟩
  algebraMap_mem' := fun x => ⟨scalarEntries x, matrix_scalar x⟩

private theorem full_is_scheme : SymmetricScheme fullScheme := by
  refine ⟨⟨fun _ => 1, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩
    ext u v
    change f (color (u - v)) = f (color (v - u))
    rw [← neg_sub v u, color_neg]
  · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
    exact ⟨fun c => f c * g c, rfl⟩

private def exchange (A : Mat) : Mat :=
  entryMatrix fun c => entryAt A (swap c)

private theorem exchange_matrix (f : Color → ℝ) :
    exchange (entryMatrix f) = entryMatrix (f ∘ swap) := by
  simp only [exchange, entryAt_matrix, Function.comp_def]

private theorem exchange_twice (A : Mat) (hA : A ∈ fullScheme) : exchange (exchange A) = A := by
  obtain ⟨f, rfl⟩ := hA
  simp only [exchange_matrix, Function.comp_def, swap_involutive]

private theorem exchange_add (A B : Mat) :
    exchange (A + B) = exchange A + exchange B := rfl

private theorem exchange_scalar (x : ℝ) :
    exchange (algebraMap ℝ Mat x) = algebraMap ℝ Mat x := by
  rw [← matrix_scalar, exchange_matrix]
  congr 1
  funext c
  simp [scalarEntries, swap_zero]

private theorem exchange_multiply {A B : Mat} (hA : A ∈ fullScheme) (hB : B ∈ fullScheme) :
    exchange (A * B) = exchange A * exchange B := by
  obtain ⟨f, rfl⟩ := hA
  obtain ⟨g, rfl⟩ := hB
  rw [← matrix_product, exchange_matrix, exchange_matrix, exchange_matrix]
  ext u v
  rw [matrix_product_at]
  change entryProduct f g (representative (swap (color (v - u)))) =
    entryProduct (f ∘ swap) (g ∘ swap) (v - u)
  rw [← entryProduct_at_representative (f ∘ swap) (g ∘ swap) (v - u)]
  symm
  simpa only [entryProduct, List.map_map, Prod.map_fst, Prod.map_snd, Function.comp_def] using
    (((representative_swap (color (v - u))).map fun c => f c.1 * g c.2).sum_eq)

private theorem exchange_hadamard (A B : Mat) :
    exchange (Matrix.hadamard A B) = Matrix.hadamard (exchange A) (exchange B) := rfl

private theorem exchange_ones :
    exchange (Matrix.of (fun _ _ => (1 : ℝ)) : Mat) = Matrix.of (fun _ _ => (1 : ℝ)) := rfl

private def selected (b : Bool) (c : Color) : Bool :=
  let c := if b then swap c else c
  decide (c = 7 ∨ c = 9 ∨ c = 12 ∨ c = 14)

private def edge (b : Bool) (d : Vertex) : Bool := selected b (color d)

private def connectionSet (b : Bool) : Set Vertex := {d | edge b d}

private theorem connection_zero : ∀ b, (0 : Vertex) ∉ connectionSet b := by
  change ∀ b, ¬ (edge b 0 = true)
  decide

private theorem connection_neg (b : Bool) (d : Vertex) :
    d ∈ connectionSet b ↔ -d ∈ connectionSet b := by
  change edge b d = true ↔ edge b (-d) = true
  simp [edge, color_neg]

private def graph (b : Bool) : SimpleGraph Vertex :=
  circulant (connectionSet b) (connection_zero b) (connection_neg b)

private noncomputable def adjacencyEntries (b : Bool) (c : Color) : ℝ :=
  if selected b c then 1 else 0

private theorem adjacency_matrix (b : Bool) :
    adjacency (graph b) = entryMatrix (adjacencyEntries b) := by
  classical
  ext u v
  simp only [adjacency, SimpleGraph.adjMatrix_apply]
  change (if (graph b).Adj u v then (1 : ℝ) else 0) =
    if selected b (color (v - u)) then 1 else 0
  by_cases h : (graph b).Adj u v
  · rw [if_pos h, if_pos (show selected b (color (v - u)) = true from h)]
  · rw [if_neg h, if_neg (show ¬ selected b (color (v - u)) = true from h)]

private theorem exchange_adjacency (b : Bool) :
    exchange (adjacency (graph b)) = adjacency (graph (!b)) := by
  rw [adjacency_matrix, adjacency_matrix, exchange_matrix]
  congr 1
  funext c
  cases b <;> simp [adjacencyEntries, selected, swap_involutive]

private noncomputable def preimageScheme (D : Subalgebra ℝ Mat) : Subalgebra ℝ Mat where
  carrier := {A | A ∈ fullScheme ∧ exchange A ∈ D}
  add_mem' := by
    rintro A B ⟨hA, hTA⟩ ⟨hB, hTB⟩
    exact ⟨fullScheme.add_mem hA hB, exchange_add A B ▸ D.add_mem hTA hTB⟩
  mul_mem' := by
    rintro A B ⟨hA, hTA⟩ ⟨hB, hTB⟩
    exact ⟨fullScheme.mul_mem hA hB, exchange_multiply hA hB ▸ D.mul_mem hTA hTB⟩
  zero_mem' := ⟨fullScheme.zero_mem, D.zero_mem⟩
  one_mem' := by
    refine ⟨fullScheme.one_mem, ?_⟩
    simpa using (exchange_scalar 1).symm ▸ D.algebraMap_mem 1
  algebraMap_mem' := by
    intro x
    refine ⟨fullScheme.algebraMap_mem x, ?_⟩
    rw [exchange_scalar]
    exact D.algebraMap_mem x

private theorem preimage_is_scheme {D : Subalgebra ℝ Mat} (hD : SymmetricScheme D) :
    SymmetricScheme (preimageScheme D) := by
  refine ⟨⟨full_is_scheme.1, exchange_ones ▸ hD.1⟩, ?_, ?_⟩
  · rintro A ⟨hA, _⟩
    exact full_is_scheme.2.1 A hA
  · rintro A ⟨hA, hTA⟩ B ⟨hB, hTB⟩
    exact ⟨full_is_scheme.2.2 A hA B hB, exchange_hadamard A B ▸ hD.2.2 _ hTA _ hTB⟩

private theorem min_le_full (b : Bool) : minimalScheme (adjacency (graph b)) ≤ fullScheme :=
  sInf_le ⟨full_is_scheme, ⟨_, (adjacency_matrix b).symm⟩⟩

private theorem min_is_scheme (b : Bool) :
    SymmetricScheme (minimalScheme (adjacency (graph b))) := by
  refine ⟨Algebra.mem_sInf.mpr fun _ h => h.1.1, ?_, ?_⟩
  · exact fun A hA => full_is_scheme.2.1 A (min_le_full b hA)
  · intro A hA B hB
    exact Algebra.mem_sInf.mpr fun D hD =>
      hD.1.2.2 A (Algebra.mem_sInf.mp hA D hD) B (Algebra.mem_sInf.mp hB D hD)

private theorem exchange_in_min (b : Bool) {A : Mat}
    (hA : A ∈ minimalScheme (adjacency (graph b))) :
    exchange A ∈ minimalScheme (adjacency (graph (!b))) := by
  let D := minimalScheme (adjacency (graph (!b)))
  have h : A ∈ preimageScheme D :=
    Algebra.mem_sInf.mp hA _ ⟨preimage_is_scheme (min_is_scheme (!b)),
      ⟨min_le_full b (markedAdjacency (adjacency (graph b))).property,
        (exchange_adjacency b).symm ▸ (markedAdjacency (adjacency (graph (!b)))).property⟩⟩
  exact h.2

private noncomputable def schemeEquiv :
    minimalScheme (adjacency (graph false)) ≃ₐ[ℝ] minimalScheme (adjacency (graph true)) where
  toFun A := ⟨exchange A.val, exchange_in_min false A.property⟩
  invFun A := ⟨exchange A.val, exchange_in_min true A.property⟩
  left_inv A := Subtype.ext (exchange_twice A.val (min_le_full false A.property))
  right_inv A := Subtype.ext (exchange_twice A.val (min_le_full true A.property))
  map_mul' A B := Subtype.ext (exchange_multiply (min_le_full false A.property)
    (min_le_full false B.property))
  map_add' A B := Subtype.ext (exchange_add A.val B.val)
  commutes' x := Subtype.ext (exchange_scalar x)

private def pathCount (left right : Vertex → Bool) (d : Vertex) : ℕ :=
  vertices.countP (fun t => left t && right (d - t))

private theorem countP_sum (f : Vertex → Bool) (items : List Vertex) :
    items.countP f = (items.map fun t => if f t then (1 : ℕ) else 0).sum := by
  induction items with
  | nil => rfl
  | cons a tail ih =>
    cases h : f a <;> simp [h, ← ih, Nat.add_comm]

private theorem pathCount_eq_sum (left right : Vertex → Bool) (d : Vertex) :
    pathCount left right d = ∑ t : Vertex, if left t && right (d - t) then 1 else 0 := by
  rw [← vertices_toFinset, List.sum_toFinset _ vertices_nodup]
  exact countP_sum _ _

private def commonTable (b : Bool) (d : Vertex) : ℕ :=
  let counts : Array ℕ :=
    if b then #[
      24, 6, 10, 6, 9, 8, 2, 8, 6, 8, 10, 6,
      13, 6, 10, 8, 6, 8, 0, 8, 9, 8, 10, 6,
      18, 6, 10, 8, 9, 8, 2, 8, 6, 6, 10, 6,
      16, 6, 10, 6, 6, 8, 2, 8, 9, 8, 10, 6,
      18, 6, 10, 8, 9, 8, 0, 8, 6, 8, 10, 6,
      13, 6, 10, 8, 6, 8, 2, 8, 9, 6, 10, 6]
    else #[
      24, 8, 10, 6, 9, 6, 2, 6, 6, 8, 10, 8,
      13, 8, 10, 8, 6, 6, 0, 6, 9, 8, 10, 8,
      18, 8, 10, 8, 9, 6, 2, 6, 6, 6, 10, 8,
      16, 8, 10, 6, 6, 6, 2, 6, 9, 8, 10, 8,
      18, 8, 10, 8, 9, 6, 0, 6, 6, 8, 10, 8,
      13, 8, 10, 8, 6, 6, 2, 6, 9, 6, 10, 8]
  counts[d.val]!

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem common_checked : ∀ (b : Bool) (d : Vertex),
    commonTable b d = pathCount (edge b) (edge b) d := by decide +kernel

private def nonedgeWith (b : Bool) (n : ℕ) (d : Vertex) : Bool :=
  (!edge b d) && decide (commonTable b d = n)

private def mixed (b : Bool) (d : Vertex) : ℕ :=
  pathCount (nonedgeWith b 0) (nonedgeWith b 10) d

private def firstSignature (b : Bool) (d : Vertex) : Bool :=
  (!edge b d) && decide (commonTable b d = 18 ∨ commonTable b d = 24 ∨
    (commonTable b d = 6 ∧ mixed b d = 1))

private def secondSignature (b : Bool) (d : Vertex) : Bool :=
  (!edge b d) && decide (commonTable b d = 0 ∨ commonTable b d = 8 ∨
    commonTable b d = 16 ∨ commonTable b d = 24)

private def first : Vertex →+* ZMod 8 := ZMod.castHom (by decide) _
private def second : Vertex →+* ZMod 9 := ZMod.castHom (by decide) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem first_checked : ∀ (b : Bool) (d : Vertex),
    firstSignature b d = true ↔ first d = 0 := by decide +kernel

private theorem second_checked : ∀ (b : Bool) (d : Vertex),
    secondSignature b d = true ↔ second d = 0 := by decide

private theorem coordinates_injective {x y : Vertex}
    (h₁ : first x = first y) (h₂ : second x = second y) : x = y :=
  (ZMod.chineseRemainder (by decide : Nat.Coprime 8 9)).injective (Prod.ext h₁ h₂)

private theorem pathCount_at (left right : Vertex → Bool) (u v : Vertex) :
    (∑ z : Vertex, if left (z - u) && right (v - z) then 1 else 0) =
      pathCount left right (v - u) := by
  rw [pathCount_eq_sum]
  refine Fintype.sum_equiv (Equiv.addRight (-u)) _ _ fun t => ?_
  change (if left (t - u) && right (v - t) then (1 : ℕ) else 0) =
    if left (t + -u) && right ((v - u) - (t + -u)) then 1 else 0
  rw [← sub_eq_add_neg]
  rw [show v - u - (t - u) = v - t by abel]

private theorem pathCount_invariant (g : Equiv.Perm Vertex) {left right left' right' : Vertex → Bool}
    (hL : ∀ x y, left' (g y - g x) = left (y - x))
    (hR : ∀ x y, right' (g y - g x) = right (y - x)) (x y : Vertex) :
    pathCount left' right' (g y - g x) = pathCount left right (y - x) := by
  rw [← pathCount_at left' right', ← pathCount_at left right]
  symm
  exact Fintype.sum_equiv g _ _ fun t => by rw [hL x t, hR t y]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem rectangle_impossible :
    ∀ (a : Vertex), (second a = 0 ∧ commonTable true a = 0) →
    ∀ (b : Vertex), (second b = 0 ∧ commonTable true b = 8) →
    ∀ (c : Vertex), (first c = 0 ∧ commonTable true c = 18) →
    ∀ (d : Vertex), (first d = 0 ∧ commonTable true d = 6) →
      ¬ (edge true (a+c) = true ∧ edge true (a+d) = true ∧
        edge true (b+c) = true ∧ edge true (b+d) = true) := by decide +kernel

private theorem graphs_nonisomorphic : ¬ Nonempty (graph false ≃g graph true) := by
  rintro ⟨g⟩
  have he (x y : Vertex) : edge true (g y - g x) = edge false (y - x) := by
    have h : (edge true (g y - g x) = true) ↔ (edge false (y - x) = true) := g.map_adj_iff
    cases hx : edge true (g y - g x) <;> cases hy : edge false (y - x) <;> simp_all
  have hc (x y : Vertex) : commonTable true (g y - g x) = commonTable false (y - x) := by
    simp only [common_checked]
    exact pathCount_invariant g.toEquiv he he x y
  have hn (n : ℕ) (x y : Vertex) :
      nonedgeWith true n (g y - g x) = nonedgeWith false n (y - x) := by
    simp only [nonedgeWith, he, hc]
  have hm (x y : Vertex) : mixed true (g y - g x) = mixed false (y - x) :=
    pathCount_invariant g.toEquiv (hn 0) (hn 10) x y
  have hf (x y : Vertex) : first (g y) = first (g x) ↔ first y = first x := by
    have h : firstSignature true (g y - g x) = firstSignature false (y - x) := by
      simp only [firstSignature, he, hc, hm]
    simpa only [map_sub, sub_eq_zero] using
      (first_checked true (g y - g x)).symm.trans
        ((congrArg (· = true) h).to_iff.trans (first_checked false (y - x)))
  have hs (x y : Vertex) : second (g y) = second (g x) ↔ second y = second x := by
    have h : secondSignature true (g y - g x) = secondSignature false (y - x) := by
      simp only [secondSignature, he, hc]
    simpa only [map_sub, sub_eq_zero] using
      (second_checked true (g y - g x)).symm.trans
        ((congrArg (· = true) h).to_iff.trans (second_checked false (y - x)))
  have rectangle (a b : Vertex) (ha : second a = 0) (hb : first b = 0) :
      g (a + b) - g 0 = (g a - g 0) + (g b - g 0) := by
    have hfa : first (g (a + b)) = first (g a) := (hf a (a + b)).mpr (by simp [hb])
    have hfb : first (g b) = first (g 0) := (hf 0 b).mpr (by simp [hb])
    have hsb : second (g (a + b)) = second (g b) := (hs b (a + b)).mpr (by simp [ha])
    have hsa : second (g a) = second (g 0) := (hs 0 a).mpr (by simp [ha])
    apply coordinates_injective
    · simp only [map_sub, map_add, hfa, hfb, sub_self, add_zero]
    · simp only [map_sub, map_add, hsb, hsa, sub_self, zero_add]
  let a : Vertex := g 18 - g 0
  let b : Vertex := g 9 - g 0
  let c : Vertex := g 48 - g 0
  let d : Vertex := g 64 - g 0
  have ha : second a = 0 ∧ commonTable true a = 0 := by
    refine ⟨map_sub second _ _ ▸ sub_eq_zero.mpr ((hs 0 18).mpr (by decide)), ?_⟩
    exact (hc 0 18).trans (by decide)
  have hb : second b = 0 ∧ commonTable true b = 8 := by
    refine ⟨map_sub second _ _ ▸ sub_eq_zero.mpr ((hs 0 9).mpr (by decide)), ?_⟩
    exact (hc 0 9).trans (by decide)
  have hcc : first c = 0 ∧ commonTable true c = 18 := by
    refine ⟨map_sub first _ _ ▸ sub_eq_zero.mpr ((hf 0 48).mpr (by decide)), ?_⟩
    exact (hc 0 48).trans (by decide)
  have hd : first d = 0 ∧ commonTable true d = 6 := by
    refine ⟨map_sub first _ _ ▸ sub_eq_zero.mpr ((hf 0 64).mpr (by decide)), ?_⟩
    exact (hc 0 64).trans (by decide)
  have corner (u v : Vertex) (hu : second u = 0) (hv : first v = 0)
      (h : edge false (u + v) = true) : edge true ((g u - g 0) + (g v - g 0)) = true := by
    simpa only [rectangle u v hu hv, sub_zero, h] using he 0 (u + v)
  exact rectangle_impossible a ha b hb c hcc d hd
    ⟨corner 18 48 (by decide) (by decide) (by decide),
      corner 18 64 (by decide) (by decide) (by decide),
      corner 9 48 (by decide) (by decide) (by decide),
      corner 9 64 (by decide) (by decide) (by decide)⟩

theorem OMA.solution : type_of% @OMA.S_mo_247580.main := by
  refine ⟨72, inferInstance, connectionSet false, connectionSet true,
    connection_zero false, connection_zero true, connection_neg false, connection_neg true,
    min_is_scheme false, min_is_scheme true, ⟨schemeEquiv, ?_, ?_⟩, graphs_nonisomorphic⟩
  · constructor
    · intro A B _
      exact exchange_hadamard A.val B.val
    · intro A _
      change exchange ((A.val)ᵀ) = (exchange A.val)ᵀ
      rw [(min_is_scheme false).2.1 _ A.property]
      exact ((min_is_scheme true).2.1 _ (schemeEquiv A).property).symm
  · exact Subtype.ext (exchange_adjacency false)
