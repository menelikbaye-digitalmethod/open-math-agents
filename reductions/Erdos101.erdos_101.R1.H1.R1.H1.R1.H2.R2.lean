import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-!
# From collinear triples to triangles with a marked point on every side

Put the three pairs from each line-distinct collinear triple into a
tripartite graph. The specified triangles are edge-disjoint. Graph triangle
removal supplies a positive cubic density of other triangles, after
subtracting at most quadratically many specified triples. Each new triangle
is geometrically noncollinear, and each side carries a point of the
remaining color. The side points are either collinear on a transversal
or form a second noncollinear triangle.

The two hypotheses ask for bounded-degree curve capture from the two types
of six-point configuration. The transfer of density is unconditional.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2

open EuclideanGeometry MvPolynomial SimpleGraph SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Capture from triangles whose three side points lie on a transversal. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      N ≤ (W1 ∪ W2 ∪ W3).card →
      NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
      ∀ C : Finset (W1 × W2 × W3),
        δ * ((W1 ∪ W2 ∪ W3).card : ℝ)^3 ≤ C.card →
        (∀ e ∈ C, (e.2.2 : ℝ²) ∉ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∧
          ∃ x : W1, ∃ y : W2, ∃ z : W3,
            (x : ℝ²) ∈ line[ℝ,(e.2.1 : ℝ²),(e.2.2 : ℝ²)] ∧
            (y : ℝ²) ∈ line[ℝ,(e.1 : ℝ²),(e.2.2 : ℝ²)] ∧
            (z : ℝ²) ∈ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∧
            (z : ℝ²) ∈ line[ℝ,(x : ℝ²),(y : ℝ²)]) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
            ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card

/-- Capture from triangles whose three side points are noncollinear. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      N ≤ (W1 ∪ W2 ∪ W3).card →
      NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
      ∀ C : Finset (W1 × W2 × W3),
        δ * ((W1 ∪ W2 ∪ W3).card : ℝ)^3 ≤ C.card →
        (∀ e ∈ C, (e.2.2 : ℝ²) ∉ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∧
          ∃ x : W1, ∃ y : W2, ∃ z : W3,
            (x : ℝ²) ∈ line[ℝ,(e.2.1 : ℝ²),(e.2.2 : ℝ²)] ∧
            (y : ℝ²) ∈ line[ℝ,(e.1 : ℝ²),(e.2.2 : ℝ²)] ∧
            (z : ℝ²) ∈ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∧
            (z : ℝ²) ∉ line[ℝ,(x : ℝ²),(y : ℝ²)]) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
            ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card

theorem finite_predicate_support {α : Type*} [Fintype α] (P : α → Prop) :
    ∃ A : Finset α, ∀ e, e ∈ A ↔ P e := by
  classical
  refine ⟨Finset.univ.filter P, fun e => ?_⟩
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

/- Count the accidental triangles in the shadow of a linear tripartite triple system. -/
set_option maxHeartbeats 400000 in
theorem accidental_triangles {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (t : Finset (α × β × γ)) [ExplicitDisjoint t] {η : ℝ}
    (n : ℕ) (size : Fintype.card α + Fintype.card β + Fintype.card γ = n)
    (dense : η * (n:ℝ)^2 ≤ t.card) (large : 2 ≤ triangleRemovalBound η * n) :
    ∃ D : Finset (α × β × γ), triangleRemovalBound η / 2 * (n:ℝ)^3 ≤ D.card ∧
      ∀ e ∈ D, e ∉ t ∧ ∃ a b c, (a,e.2.1,e.2.2) ∈ t ∧
        (e.1,b,e.2.2) ∈ t ∧ (e.1,e.2.1,c) ∈ t := by
  classical
  obtain ⟨A,memA⟩ := finite_predicate_support (fun e : α × β × γ =>
    ∃ a b c, (a,e.2.1,e.2.2) ∈ t ∧ (e.1,b,e.2.2) ∈ t ∧ (e.1,e.2.1,c) ∈ t)
  have far : (graph t).FarFromTriangleFree η := TripartiteFromTriangles.farFromTriangleFree t
    (by rw [size]; exact_mod_cast dense)
  have incl : (graph t).cliqueFinset 3 ⊆ A.map toTriangle := by
    intro s hs
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ :=
      SimpleGraph.is3Clique_iff.mp (SimpleGraph.mem_cliqueFinset_iff.mp hs)
    obtain ⟨a,b,c,eq,ab,ac,bc⟩ := graph_triple hxy hxz hyz
    obtain ⟨c',hc⟩ := Graph.in₀₁_iff.mp ab
    obtain ⟨b',hb⟩ := Graph.in₀₂_iff.mp ac
    obtain ⟨a',ha⟩ := Graph.in₁₂_iff.mp bc
    have inA := (memA (a,b,c)).mpr ⟨a',b',c',ha,hb,hc⟩
    exact Finset.mem_map.mpr ⟨(a,b,c), inA, eq⟩
  have all : triangleRemovalBound η * (n:ℝ)^3 ≤ A.card := by
    have graphsize : Fintype.card (α ⊕ β ⊕ γ) = n := by simpa [Fintype.card_sum, add_assoc] using size
    have lower := far.le_card_cliqueFinset
    rw [graphsize] at lower
    exact lower.trans (Nat.cast_le.mpr (by simpa using Finset.card_le_card incl))
  have orig : t.card ≤ n^2 := by
    have inj : (t : Set (α × β × γ)).InjOn (fun e => (e.1,e.2.1)) := by
      rintro ⟨a,b,c⟩ habc ⟨a',b',c'⟩ habc' eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rw [ExplicitDisjoint.inj₂ habc habc']
    have h := Finset.card_le_card_of_injOn (fun e : α × β × γ => (e.1,e.2.1))
      (t := (Finset.univ : Finset (α × β))) (fun _ _ => Finset.mem_univ _) inj
    rw [Finset.card_univ,Fintype.card_prod] at h
    exact h.trans (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega))
  have old : t ⊆ A := by
    rintro ⟨a,b,c⟩ he
    exact (memA _).mpr ⟨a,b,c,he,he,he⟩
  have sum := Finset.card_sdiff_add_card_eq_card old
  have count : ((A \ t).card:ℝ) + t.card = A.card := by exact_mod_cast sum
  have cheap : (t.card : ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast orig
  refine ⟨A \ t, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right large (sq_nonneg (n:ℝ))]
  · intro e he
    obtain ⟨ha,ht⟩ := Finset.mem_sdiff.mp he
    exact ⟨ht,(memA e).mp ha⟩

/-- A line-distinct family of collinear triples cannot repeat a pair of vertices. -/
theorem pair_uniqueness {W1 W2 W3 : Finset ℝ²} {t : Finset (W1 × W2 × W3)}
    (d13 : Disjoint W1 W3) (d23 : Disjoint W2 W3)
    (onLine : ∀ e ∈ t, (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])
    (uniqueLine : (t : Set (W1 × W2 × W3)).InjOn
      (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])) : ExplicitDisjoint t := by
  have ac (a : W1) (b : W2) (c : W3) (h : (a,b,c) ∈ t) :
      line[ℝ,(a:ℝ²),(c:ℝ²)] = line[ℝ,(a:ℝ²),(b:ℝ²)] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) (onLine _ h)
      (fun eq => Finset.disjoint_left.mp d13 a.property (eq ▸ c.property))
  have bc (a : W1) (b : W2) (c : W3) (h : (a,b,c) ∈ t) :
      line[ℝ,(b:ℝ²),(c:ℝ²)] = line[ℝ,(a:ℝ²),(b:ℝ²)] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) (onLine _ h)
      (fun eq => Finset.disjoint_left.mp d23 b.property (eq ▸ c.property))
  constructor
  · intro a b c a' h k
    exact congrArg Prod.fst (uniqueLine h k ((bc a b c h).symm.trans (bc a' b c k)))
  · intro a b c b' h k
    exact congrArg (fun e : W1 × W2 × W3 => e.2.1)
      (uniqueLine h k ((ac a b c h).symm.trans (ac a b' c k)))
  · intro a b c c' h k
    exact congrArg (fun e : W1 × W2 × W3 => e.2.2) (uniqueLine h k rfl)

/-- The three shadow edges of an accidental triangle give three distinct geometric sides.
    The designated points of the missing colors are side witnesses. -/
theorem side_witnesses {W1 W2 W3 : Finset ℝ²} {t : Finset (W1 × W2 × W3)}
    (d13 : Disjoint W1 W3) (d23 : Disjoint W2 W3)
    (onLine : ∀ e ∈ t, (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])
    (uniqueLine : (t : Set (W1 × W2 × W3)).InjOn
      (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    {a x : W1} {b y : W2} {c z : W3} (acc : (a,b,c) ∉ t)
    (hx : (x,b,c) ∈ t) (hy : (a,y,c) ∈ t) (hz : (a,b,z) ∈ t) :
    (c:ℝ²) ∉ line[ℝ,(a:ℝ²),(b:ℝ²)] ∧
    (x:ℝ²) ∈ line[ℝ,(b:ℝ²),(c:ℝ²)] ∧
    (y:ℝ²) ∈ line[ℝ,(a:ℝ²),(c:ℝ²)] ∧ (z:ℝ²) ∈ line[ℝ,(a:ℝ²),(b:ℝ²)] := by
  have ac : (a:ℝ²) ≠ (c:ℝ²) := fun eq => Finset.disjoint_left.mp d13 a.property (eq ▸ c.property)
  have bc : (b:ℝ²) ≠ (c:ℝ²) := fun eq => Finset.disjoint_left.mp d23 b.property (eq ▸ c.property)
  have ay : line[ℝ,(a:ℝ²),(c:ℝ²)] = line[ℝ,(a:ℝ²),(y:ℝ²)] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) (onLine _ hy) ac
  have xb : line[ℝ,(b:ℝ²),(c:ℝ²)] = line[ℝ,(x:ℝ²),(b:ℝ²)] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) (onLine _ hx) bc
  refine ⟨?_, xb ▸ left_mem_affineSpan_pair _ _ _, ay ▸ right_mem_affineSpan_pair _ _ _, onLine _ hz⟩
  intro col
  have ab : line[ℝ,(a:ℝ²),(c:ℝ²)] = line[ℝ,(a:ℝ²),(b:ℝ²)] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) col ac
  have eq := uniqueLine hy hz (ay.symm.trans ab)
  have yb := congrArg (fun e : W1 × W2 × W3 => e.2.1) eq
  change y = b at yb
  exact acc (yb ▸ hy)

/-- Transfer the cubic count back to six-point configurations in the original plane. -/
theorem geometric_triangles {W1 W2 W3 : Finset ℝ²} (d12 : Disjoint W1 W2)
    (d13 : Disjoint W1 W3) (d23 : Disjoint W2 W3)
    (T : Finset (ℝ² × ℝ² × ℝ²)) {η : ℝ}
    (n : ℕ) (hn : n = (W1 ∪ W2 ∪ W3).card)
    (dense : η * (n:ℝ)^2 ≤ T.card) (large : 2 ≤ triangleRemovalBound η * n)
    (marked : ∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ,e.1,e.2.1])
    (unique : (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ,e.1,e.2.1])) :
    ∃ D : Finset (W1 × W2 × W3), triangleRemovalBound η / 2 * (n:ℝ)^3 ≤ D.card ∧
      ∀ e ∈ D, (e.2.2 : ℝ²) ∉ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∧
        ∃ x : W1, ∃ y : W2, ∃ z : W3,
          (x:ℝ²) ∈ line[ℝ,(e.2.1:ℝ²),(e.2.2:ℝ²)] ∧
          (y:ℝ²) ∈ line[ℝ,(e.1:ℝ²),(e.2.2:ℝ²)] ∧
          (z:ℝ²) ∈ line[ℝ,(e.1:ℝ²),(e.2.1:ℝ²)] := by
  classical
  let emb : W1 × W2 × W3 ↪ ℝ² × ℝ² × ℝ² :=
    (Function.Embedding.subtype (· ∈ W1)).prodMap
      ((Function.Embedding.subtype (· ∈ W2)).prodMap (Function.Embedding.subtype (· ∈ W3)))
  let t := T.preimage emb emb.injective.injOn
  have tmem (e : W1 × W2 × W3) : e ∈ t ↔ emb e ∈ T := Finset.mem_preimage
  have card : t.card = T.card := by
    change (T.preimage emb _).card = T.card
    rw [Finset.card_preimage]
    apply congrArg Finset.card
    apply Finset.filter_eq_self.mpr
    rintro ⟨a,b,c⟩ h
    obtain ⟨ha,hb,hc,_⟩ := marked _ h
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩), rfl⟩
  have onLine (e) (he : e ∈ t) : (e.2.2:ℝ²) ∈ line[ℝ,(e.1:ℝ²),(e.2.1:ℝ²)] :=
    (marked _ ((tmem e).mp he)).2.2.2
  have uniqueLine : (t : Set (W1 × W2 × W3)).InjOn
      (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) :=
    fun e he f hf eq => emb.injective (unique ((tmem e).mp he) ((tmem f).mp hf) eq)
  let _ : ExplicitDisjoint t := pair_uniqueness d13 d23 onLine uniqueLine
  have size : Fintype.card W1 + Fintype.card W2 + Fintype.card W3 = n := by
    rw [hn, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d13,d23⟩),
      Finset.card_union_of_disjoint d12]
    simp
  obtain ⟨D,hd,conf⟩ := accidental_triangles t n size (card ▸ dense) large
  refine ⟨D,hd,?_⟩
  rintro ⟨a,b,c⟩ he
  obtain ⟨acc,x,y,z,hx,hy,hz⟩ := conf _ he
  have geom := side_witnesses d13 d23 onLine uniqueLine acc hx hy hz
  exact ⟨geom.1,x,y,z,geom.2⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1.H2 := by
  classical
  intro transversals triangles η hη
  let ρ := triangleRemovalBound η
  have hρ : 0 < ρ := triangleRemovalBound_pos hη
  have hδ : 0 < ρ/4 := by positivity
  obtain ⟨d₁,c₁,hc₁,N₁,one⟩ := transversals (ρ/4) hδ
  obtain ⟨d₂,c₂,hc₂,N₂,two⟩ := triangles (ρ/4) hδ
  refine ⟨max d₁ d₂, min c₁ c₂, lt_min hc₁ hc₂, max (max N₁ N₂) ⌈2/ρ⌉₊, ?_⟩
  intro W1 W2 W3 d12 d13 d23 hn cap T dense marked unique
  let n := (W1 ∪ W2 ∪ W3).card
  have both : max N₁ N₂ ≤ n := (le_max_left ..).trans hn
  have nceil : ⌈2/ρ⌉₊ ≤ n := (le_max_right ..).trans hn
  have bound : 2/ρ ≤ (n:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr nceil)
  have large : 2 ≤ triangleRemovalBound η * n := by
    calc 2 ≤ (n:ℝ)*ρ := (div_le_iff₀ hρ).mp bound
         _ = _ := mul_comm _ _
  obtain ⟨D,count,config⟩ := geometric_triangles d12 d13 d23 T n rfl dense large marked unique
  let Side := fun (e : W1 × W2 × W3) (x : W1) (y : W2) (z : W3) =>
    (x:ℝ²) ∈ line[ℝ,(e.2.1:ℝ²),(e.2.2:ℝ²)] ∧
    (y:ℝ²) ∈ line[ℝ,(e.1:ℝ²),(e.2.2:ℝ²)] ∧
    (z:ℝ²) ∈ line[ℝ,(e.1:ℝ²),(e.2.1:ℝ²)]
  let Col := fun e => ∃ x y z, Side e x y z ∧ (z:ℝ²) ∈ line[ℝ,(x:ℝ²),(y:ℝ²)]
  let A := D.filter Col
  let B := D.filter (fun e => ¬Col e)
  have partition : A.card + B.card = D.card := Finset.card_filter_add_card_filter_not ..
  have partitionR : (A.card:ℝ) + B.card = D.card := by exact_mod_cast partition
  change ρ/2*(n:ℝ)^3 ≤ D.card at count
  by_cases big : ρ/4*(n:ℝ)^3 ≤ A.card
  · have data (e) (he : e ∈ A) := Finset.mem_filter.mp he
    have properties (e) (he : e ∈ A) := config e (data e he).1
    have geometry (e) (he : e ∈ A) : ∃ x y z, Side e x y z ∧
        (z:ℝ²) ∈ line[ℝ,(x:ℝ²),(y:ℝ²)] := (data e he).2
    obtain ⟨F,nonzero,degree,mass⟩ := one W1 W2 W3 d12 d13 d23
      ((le_max_left ..).trans both) cap A big (by
        intro e he
        obtain ⟨x,y,z,⟨hx,hy,hz⟩,col⟩ := geometry e he
        exact ⟨(properties e he).1,x,y,z,hx,hy,hz,col⟩)
    exact ⟨F,nonzero,degree.trans (le_max_left ..),
      (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)).trans mass⟩
  · have bigB : ρ/4*(n:ℝ)^3 ≤ B.card := by linarith
    obtain ⟨F,nonzero,degree,mass⟩ := two W1 W2 W3 d12 d13 d23
      ((le_max_right ..).trans both) cap B bigB (by
        intro e he
        obtain ⟨hd,no⟩ := Finset.mem_filter.mp he
        obtain ⟨outer,x,y,z,hx,hy,hz⟩ := config e hd
        exact ⟨outer,x,y,z,hx,hy,hz,fun col => no ⟨x,y,z,⟨hx,hy,hz⟩,col⟩⟩)
    exact ⟨F,nonzero,degree.trans (le_max_right ..),
      (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _)).trans mass⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2
