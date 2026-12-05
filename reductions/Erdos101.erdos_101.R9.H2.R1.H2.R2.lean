import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-!
Choose the first three colored points on each four-point line. Their three pairs
determine the line, so these triples give edge-disjoint triangles. Triangle removal
gives a cubic number of triangles in their tripartite graph. The edge between the
last two colors identifies a base line. The opposite vertex is an anchor joined to
both endpoints by four-point lines.

The first remaining step is a finite averaging lemma for this anchor-line relation.
The second asks for sparsity when the same five anchors see both endpoints of every
base line. The cap of four ensures the anchors span the projective plane.
-/

namespace OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2

open scoped Classical
open SimpleGraph SimpleGraph.TripartiteFromTriangles

/-- Five vertices on the left of a dense bipartite relation have quadratically
many common neighbors when the right side has size at most the square of the left. -/
def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ (A E : Type) [Fintype A] [Fintype E] (G : Finset (A × E)),
      N ≤ Fintype.card A → Fintype.card E ≤ (Fintype.card A) ^ 2 →
      τ * (Fintype.card A : ℝ) ^ 3 ≤ G.card →
      ∃ S : Finset A, S.card = 5 ∧ ∃ F : Finset E,
        η * (Fintype.card A : ℝ) ^ 2 ≤ F.card ∧ ∀ a ∈ S, ∀ e ∈ F, (a, e) ∈ G

/-- Sparsity for four-point lines carrying two distinct points both joined by
four-point lines to each member of a fixed five-point set. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ V : Finset (Fin 3 → ℝ),
    let inc := fun (w v : Fin 3 → ℝ) => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
    let four := fun w => w ≠ 0 ∧ (V.filter (inc w)).card = 4
    N ≤ V.card → (∀ v ∈ V, v ≠ 0) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w, w ≠ 0 → (V.filter (inc w)).card ≤ 4) →
    ∀ S ⊆ V, S.card = 5 → ∀ L : Finset (Fin 3 → ℝ),
      (∀ w ∈ L, ∀ z ∈ L, w ≠ z → ∀ t : ℝ, w ≠ t • z) →
      (∀ w ∈ L, four w ∧ ∃ b ∈ V, ∃ c ∈ V, b ≠ c ∧ inc w b ∧ inc w c ∧
        ∀ a ∈ S, ∀ v ∈ ({b, c} : Finset (Fin 3 → ℝ)), a ≠ v ∧
          ∃ l, four l ∧ inc l a ∧ inc l v) →
      (L.card : ℝ) < η * (V.card : ℝ) ^ 2

/-- Count anchor-line pairs using the triangle removal lemma. -/
theorem count_anchors {A E : Type} [Fintype A] [Fintype E]
    (x y z : E → A)
    (hxy : Function.Injective fun e => (x e, y e))
    (hxz : Function.Injective fun e => (x e, z e))
    (hyz : Function.Injective fun e => (y e, z e))
    {δ : ℝ} (hδ : 0 < δ) (hd : δ * (Fintype.card A : ℝ) ^ 2 ≤ Fintype.card E) :
    ∃ G : Finset (A × E), triangleRemovalBound (δ / 9) * (Fintype.card A : ℝ) ^ 3 ≤ G.card ∧
      ∀ a e, (a, e) ∈ G ↔ (∃ f, x f = a ∧ y f = y e) ∧ (∃ g, x g = a ∧ z g = z e) := by
  classical
  let triple := fun e => (x e, y e, z e)
  let T := Finset.univ.image triple
  have mem (a b c : A) : (a, b, c) ∈ T ↔ ∃ e, x e = a ∧ y e = b ∧ z e = c := by
    simp [T, triple]
  let : ExplicitDisjoint T := {
    inj₀ := by
      intro a b c a' h h'
      obtain ⟨e, rfl, rfl, rfl⟩ := (mem _ _ _).mp h
      obtain ⟨f, ha, hb, hc⟩ := (mem _ _ _).mp h'
      exact (congrArg x (hyz (Prod.ext hb hc))).symm.trans ha
    inj₁ := by
      intro a b c b' h h'
      obtain ⟨e, rfl, rfl, rfl⟩ := (mem _ _ _).mp h
      obtain ⟨f, ha, hb, hc⟩ := (mem _ _ _).mp h'
      exact (congrArg y (hxz (Prod.ext ha hc))).symm.trans hb
    inj₂ := by
      intro a b c c' h h'
      obtain ⟨e, rfl, rfl, rfl⟩ := (mem _ _ _).mp h
      obtain ⟨f, ha, hb, hc⟩ := (mem _ _ _).mp h'
      exact (congrArg z (hxy (Prod.ext ha hb))).symm.trans hc }
  have tinj : Function.Injective triple := fun _ _ h =>
    hyz (congrArg Prod.snd h)
  have tcard : T.card = Fintype.card E := by
    simp [T, Finset.card_image_of_injective _ tinj]
  have far : (graph T).FarFromTriangleFree (δ / 9) := by
    apply farFromTriangleFree
    rw [tcard]
    push_cast
    linarith only [hd]
  let pairs := Finset.univ.filter fun p : A × E =>
    (∃ f, x f = p.1 ∧ y f = y p.2) ∧ (∃ g, x g = p.1 ∧ z g = z p.2)
  let tri := fun p : A × E => toTriangle (p.1, y p.2, z p.2)
  have covered : (graph T).cliqueFinset 3 ⊆ pairs.image tri := by
    intro s hs
    obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ :=
      SimpleGraph.is3Clique_iff.mp (SimpleGraph.mem_cliqueFinset_iff.mp hs)
    obtain ⟨a, b, c, heq, hab, hac, hbc⟩ := graph_triple hij hik hjk
    obtain ⟨a', ha'⟩ := Graph.in₁₂_iff.mp hbc
    obtain ⟨e, _, rfl, rfl⟩ := (mem _ _ _).mp ha'
    obtain ⟨c', hc'⟩ := Graph.in₀₁_iff.mp hab
    obtain ⟨b', hb'⟩ := Graph.in₀₂_iff.mp hac
    obtain ⟨f, hf, hfy, _⟩ := (mem _ _ _).mp hc'
    obtain ⟨g, hg, _, hgz⟩ := (mem _ _ _).mp hb'
    exact Finset.mem_image.mpr ⟨(a, e),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨f, hf, hfy⟩, g, hg, hgz⟩, heq⟩
  refine ⟨pairs, ?_, fun a e => by simp [pairs]⟩
  have upper := (Finset.card_le_card covered).trans Finset.card_image_le
  calc
    _ ≤ triangleRemovalBound (δ / 9) * (Fintype.card (A ⊕ A ⊕ A) : ℝ) ^ 3 := by
      gcongr
      simp
    _ ≤ _ := far.le_card_cliqueFinset
    _ ≤ _ := by exact_mod_cast upper

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R1.H2 := by
  classical
  intro average sparse δ hδ
  let τ := triangleRemovalBound (δ / 9)
  obtain ⟨η, hη, M, extract⟩ := average τ (triangleRemovalBound_pos (by positivity))
  obtain ⟨N, bound⟩ := sparse η hη
  refine ⟨max M N, ?_⟩
  intro V hN hn hi hcap P hP hd _ W hw hwuniq _
  by_contra! dense
  choose pick hp hon using fun (w : W) (i : Fin 4) => (hw w w.property).2.2 i
  let p (i : Fin 4) (w : W) : V := ⟨pick w i, hP i (hp w i)⟩
  have diff {i j : Fin 4} (hij : i ≠ j) (w z : W) : pick w i ≠ pick z j :=
    fun he => Finset.disjoint_left.mp (hd i j hij) (hp w i) (he ▸ hp z j)
  have determines {i j : Fin 4} (hij : i ≠ j) :
      Function.Injective (fun w : W => (p i w, p j w)) := by
    intro w z he
    by_contra h
    have hnz : w.val ≠ z.val := fun h' => h (Subtype.ext h')
    have h₁ : pick w i = pick z i := congrArg (fun t => t.1.val) he
    have h₂ : pick w j = pick z j := congrArg (fun t => t.2.val) he
    obtain ⟨t, ht⟩ := OMA.R_Erdos101_erdos_101_R9_H2_R1.central_plane_unique_of_indep_pair
      (u := pick w i) (v := pick w j) (hn _ (p j w).property)
      (hi _ (p i w).property _ (p j w).property (diff hij w w))
      (hw z z.property).1 (hon w i) (hon w j) (h₁.symm ▸ hon z i) (h₂.symm ▸ hon z j)
    exact hwuniq w w.property z z.property hnz t ht
  have hxy := determines (by decide : (0 : Fin 4) ≠ 1)
  have hxz := determines (by decide : (0 : Fin 4) ≠ 2)
  have hyz := determines (by decide : (1 : Fin 4) ≠ 2)
  obtain ⟨G, counted, edge⟩ := count_anchors (p 0) (p 1) (p 2) hxy hxz hyz hδ
    (by simpa only [Fintype.card_coe] using dense)
  have hM : M ≤ Fintype.card V := by simpa only [Fintype.card_coe] using (le_max_left M N).trans hN
  have hE : Fintype.card W ≤ (Fintype.card V) ^ 2 := by
    simpa only [Fintype.card_prod, sq] using Fintype.card_le_of_injective (fun e : W => (p 1 e, p 2 e)) hyz
  obtain ⟨S, hS, F, large, complete⟩ := extract V W G hM hE counted
  let anchors := S.map (Function.Embedding.subtype _)
  let lines := F.map (Function.Embedding.subtype _)
  have inV : anchors ⊆ V := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hv
    exact a.property
  have inW : lines ⊆ W := by
    intro v hv
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hv
    exact e.property
  have small := bound V ((le_max_right M N).trans hN) hn hi hcap anchors inV
    (by simpa [anchors] using hS) lines
    (fun w hw' z hz => hwuniq w (inW hw') z (inW hz)) (by
      intro w hwl
      obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hwl
      refine ⟨⟨(hw e e.property).1, (hw e e.property).2.1⟩,
        pick e 1, (p 1 e).property, pick e 2, (p 2 e).property,
        diff (by decide) e e, hon e 1, hon e 2, ?_⟩
      intro a ha v hv
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨⟨f, hfa, hfb⟩, ⟨g, hga, hgc⟩⟩ := (edge a' e).mp (complete a' ha' e he)
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · have hb : pick f 1 = pick e 1 := congrArg Subtype.val hfb
        rw [← hfa]
        exact ⟨diff (by decide) f e, f, ⟨(hw f f.property).1, (hw f f.property).2.1⟩,
          hon f 0, hb ▸ hon f 1⟩
      · obtain rfl := Finset.mem_singleton.mp hv'
        have hc : pick g 2 = pick e 2 := congrArg Subtype.val hgc
        rw [← hga]
        exact ⟨diff (by decide) g e, g, ⟨(hw g g.property).1, (hw g g.property).2.1⟩,
          hon g 0, hc ▸ hon g 2⟩)
  exact small.not_ge (by simpa [lines] using large)

end OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2
