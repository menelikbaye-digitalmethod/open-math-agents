import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3

-- Credit: @mattdorman
/-! # The conic boundary of the three-slice generic-rank problem

For complex three-slice tensors with level h=2b−r, the independent cubic
components cover widths at or above h(h−2), apart from the finite seed
already listed below. At the immediately preceding width b=h(h−2)−1,
a conic component supplies the final block on every odd level h≥5.
The proof checks the parent's clipped rank-interval endpoint before using
this construction. For example it gives ranks 61 and 115 in
3 × 34 × 52 and 3 × 62 × 102.

The reduction leaves four explicit seeds, the still-uncovered even
sharp boundary and the strict interior. Both infinite steps retain the
registered endpoint restrictions and the independent-component capacity
tests. The equivalence is proved in both directions.

The rank predicate follows Formal Conjectures. Mathematical context:
Friedland, Conjecture 5.1 (arXiv:0805.3777), and Abo, Ottaviani and
Peterson (arXiv:math/0607191, section 3). The compiled ancestors supply
the dimension and dominance bounds assembled from project PR 3300 and
the endpoint reduction in PR 18795.
-/

namespace CriticalHigher.Blocks

/-- Reindex a full tangent plus an external-product supplement onto any
finite point set, allowing the first two variations only on its marked set. -/
private theorem restricted_tangent_of_split {A B C P M N : Type*}
    [Fintype P] [Fintype M] [Fintype N] (active : P → Prop) [DecidablePred active]
    (e : (M ⊕ N) ≃ P) (marked : ∀ t : M, active (e (.inl t)))
    (one : ∃ x : M → A → ℂ, ∃ y : M → B → ℂ, ∃ z : M → C → ℂ,
      ∃ x' : N → A → ℂ, ∃ y' : N → B → ℂ,
      ∀ T : A → B → C → ℂ, ∃ u : M → A → ℂ, ∃ v : M → B → ℂ, ∃ w : M → C → ℂ,
      ∃ w' : N → C → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))) +
          ∑ t, x' t i*(y' t j*w' t k)) :
    ∃ X : P → A → ℂ, ∃ Y : P → B → ℂ, ∃ Z : P → C → ℂ,
      ∀ T : A → B → C → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → C → ℂ, ∀ i j k,
      T i j k = ∑ t, ((if active t then u t i*(Y t j*Z t k)+X t i*(v t j*Z t k) else 0) +
        X t i*(Y t j*w t k)) := by
  obtain ⟨x,y,z,x',y',hit⟩ := one
  let X (p : P) := (e.symm p).elim x x'
  let Y (p : P) := (e.symm p).elim y y'
  let Z (p : P) := (e.symm p).elim z 0
  refine ⟨X,Y,Z,?_⟩
  intro T
  obtain ⟨u,v,w,w',cover⟩ := hit T
  refine ⟨fun p => (e.symm p).elim u 0,fun p => (e.symm p).elim v 0,fun p => (e.symm p).elim w w',?_⟩
  intro i j k
  rw [cover i j k,← e.sum_comp,Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    simp only [X,Y,Z,Equiv.symm_apply_apply,Sum.elim_inl,if_pos (marked t)]
  · apply Finset.sum_congr rfl
    intro t _
    simp [X,Y,Z]

end CriticalHigher.Blocks

namespace CriticalHigher.Blocks

open MvPolynomial

/-- The open full-rank conditions for independent coordinate blocks
remain compatible when their dimensions differ. An unassigned point
contributes only its freely chosen last-factor variation. -/
theorem different_common_tangents {A B P G : Type*} {C : G → Type*}
    [Fintype A] [Fintype B] [Fintype P] [Fintype G] [∀ g,Fintype (C g)] [DecidableEq G]
    (label : P → Option G) :
    let D (g : G) (x : P→A→ℂ) (y : P→B→ℂ) (z : P→C g→ℂ) :=
      ∀ T : A→B→C g→ℂ, ∃ u : P→A→ℂ, ∃ v : P→B→ℂ, ∃ w : P→C g→ℂ, ∀ i j k,
        T i j k=∑ t, ((if label t=some g then u t i*(y t j*z t k)+x t i*(v t j*z t k) else 0)
          +x t i*(y t j*w t k))
    (∀ g,∃ x y z,D g x y z) → ∃ x y, ∃ z : ∀ g,P→C g→ℂ, ∀ g,D g x y (z g) := by
  classical
  intro D each
  let V := (P×A) ⊕ (P×B) ⊕ ((g : G) × (P×C g))
  let J (g : G) := P × (A ⊕ B ⊕ C g)
  let M (g : G) : Matrix ((A×B)×C g) (J g) (MvPolynomial V ℂ) := fun row col => col.2.elim
    (fun i => if label col.1=some g ∧ i=row.1.1 then
      X (.inr (.inl (col.1,row.1.2)))*X (.inr (.inr ⟨g,col.1,row.2⟩)) else 0)
    (Sum.elim (fun j => if label col.1=some g ∧ j=row.1.2 then
      X (.inl (col.1,row.1.1))*X (.inr (.inr ⟨g,col.1,row.2⟩)) else 0)
      (fun k => if k=row.2 then X (.inl (col.1,row.1.1))*X (.inr (.inl (col.1,row.1.2))) else 0))
  let x (p : V → ℂ) (t : P) (i : A) := p (.inl (t,i))
  let y (p : V → ℂ) (t : P) (j : B) := p (.inr (.inl (t,j)))
  let z (p : V → ℂ) (g : G) (t : P) (k : C g) := p (.inr (.inr ⟨g,t,k⟩))
  have action (g : G) (p : V→ℂ) (q : J g→ℂ) (i : A) (j : B) (k : C g) :
      ((M g).map (eval p)).mulVec q ((i,j),k)=∑ t,
        ((if label t=some g then q (t,.inl i)*(y p t j*z p g t k)+
           x p t i*(q (t,.inr (.inl j))*z p g t k) else 0)+
           x p t i*(y p t j*q (t,.inr (.inr k)))) := by
    change (∑ s : J g, eval p (M g ((i,j),k) s)*q s)=_
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    by_cases hit : label t=some g <;> simp [M,hit,x,y,z,apply_ite,ite_mul,Finset.sum_ite_eq'] <;> ring
  have full (g : G) : ∃ p : V→ℂ, Function.Surjective ((M g).map (eval p)).mulVec := by
    obtain ⟨X₀,Y₀,Z₀,good⟩ := each g
    let Zs : ∀ g,P→C g→ℂ := Function.update (fun _ _ _ => 0) g Z₀
    let p : V→ℂ := Sum.elim (fun t => X₀ t.1 t.2)
      (Sum.elim (fun t => Y₀ t.1 t.2) (fun t => Zs t.1 t.2.1 t.2.2))
    have back (t : P) (k : C g) : z p g t k=Z₀ t k := by simp [z,p,Zs]
    refine ⟨p,?_⟩
    intro T
    obtain ⟨u,v,w,repr⟩ := good fun i j k => T ((i,j),k)
    let q : J g→ℂ := fun s => s.2.elim (u s.1) (Sum.elim (v s.1) (w s.1))
    refine ⟨q,?_⟩
    funext ⟨⟨i,j⟩,k⟩
    rw [action]
    simpa only [back,q,x,y,p,Sum.elim_inl,Sum.elim_inr] using (repr i j k).symm
  obtain ⟨p,onto⟩ := common_surjective M full
  refine ⟨x p,y p,z p,?_⟩
  intro g T
  obtain ⟨q,hq⟩ := onto g fun row => T row.1.1 row.1.2 row.2
  exact ⟨fun t i => q (t,.inl i),fun t j => q (t,.inr (.inl j)),fun t k => q (t,.inr (.inr k)),
    fun i j k => (congrFun hq ((i,j),k)).symm.trans (action g p q i j k)⟩

/-- Spanning in each coordinate block gives a spanning tangent in the full
tensor. Both the block widths and the numbers of assigned points may vary. -/
theorem spans_of_different_blocks {A B P G : Type*} {C : G→Type*} [Fintype A] [Fintype B]
    [Fintype P] [Fintype G] [∀ g,Fintype (C g)] [DecidableEq G] (label : P→Option G)
    (one : ∀ g, ∃ x : P→A→ℂ, ∃ y : P→B→ℂ, ∃ z : P→C g→ℂ,
      ∀ T : A→B→C g→ℂ, ∃ u : P→A→ℂ, ∃ v : P→B→ℂ, ∃ w : P→C g→ℂ, ∀ i j k,
        T i j k=∑ t,((if label t=some g then u t i*(y t j*z t k)+x t i*(v t j*z t k) else 0)+
          x t i*(y t j*w t k))) :
    ∃ x : P→A→ℂ, ∃ y : P→B→ℂ, ∃ Z : P→((g : G) × C g)→ℂ,
      ∀ T : A→B→((g : G) × C g)→ℂ, ∃ u : P→A→ℂ, ∃ v : P→B→ℂ,
        ∃ w : P→((g : G) × C g)→ℂ, ∀ i j k,
          T i j k=∑ t,(u t i*(y t j*Z t k)+x t i*(v t j*Z t k)+x t i*(y t j*w t k)) := by
  classical
  obtain ⟨x,y,z,good⟩ := different_common_tangents label one
  let Z (t : P) (p : (g : G) × C g) := if label t=some p.1 then z p.1 t p.2 else 0
  refine ⟨x,y,Z,?_⟩
  intro T
  choose U V W repr using fun g => good g fun i j k => T i j ⟨g,k⟩
  refine ⟨fun t => (label t).elim 0 (fun g => U g t),fun t => (label t).elim 0 (fun g => V g t),
    fun t k => W k.1 t k.2,?_⟩
  rintro i j ⟨g,k⟩
  apply (repr g i j k).trans
  apply Finset.sum_congr rfl
  intro t _
  by_cases hit : label t=some g <;> simp [Z,hit]

end CriticalHigher.Blocks

namespace CriticalHigher.Blocks

/-- Enumerate the complement of any fixed embedded family of m marks.
Under the equivalence each initial mark keeps its specified image. -/
private theorem block_complement_fin {P : Type*} [Fintype P] (m r : ℕ)
    (points : Fintype.card P=r) (f : Fin m → P) (inj : Function.Injective f) :
    ∃ e : (Fin m ⊕ Fin (r-m)) ≃ P, ∀ j, e (.inl j)=f j := by
  classical
  let first := Equiv.ofInjective f inj
  have count : Fintype.card {p : P // p∈Set.range f}=m := by
    rw [← Fintype.card_congr first,Fintype.card_fin]
  let last : {p : P // p∉Set.range f} ≃ Fin (r-m) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl,count,points])
  exact ⟨(Equiv.sumCongr first last.symm).trans (Equiv.sumCompl (fun p => p ∈ Set.range f)),fun _ => rfl⟩

/-- Dissimilar blocks can be assembled using independent local tests, each
with its prescribed full marks and all remaining points as external products. -/
theorem different_block_tangent (a b g r : ℕ) (width mark : Fin g → ℕ)
    (slots : (∑ q, mark q) ≤ r)
    (each : ∀ q : Fin g,
      ∃ x : Fin (mark q) → Fin a → ℂ, ∃ y : Fin (mark q) → Fin b → ℂ, ∃ z : Fin (mark q) → Fin (width q) → ℂ,
      ∃ x' : Fin (r-mark q) → Fin a → ℂ, ∃ y' : Fin (r-mark q) → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin (width q) → ℂ, ∃ u : Fin (mark q) → Fin a → ℂ, ∃ v : Fin (mark q) → Fin b → ℂ,
      ∃ w : Fin (mark q) → Fin (width q) → ℂ, ∃ w' : Fin (r-mark q) → Fin (width q) → ℂ, ∀ i j k,
        T i j k=(∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))) +
          ∑ t, x' t i*(y' t j*w' t k)) :
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin (∑ q, width q) → ℂ,
      ∀ T : Fin a → Fin b → Fin (∑ q, width q) → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin (∑ q, width q) → ℂ, ∀ i j k,
        T i j k=∑ t, (u t i*(Y t j*Z t k)+X t i*(v t j*Z t k)+X t i*(Y t j*w t k)) := by
  classical
  let P := (Σ q : Fin g, Fin (mark q)) ⊕ Fin (r-∑ q,mark q)
  let label : P → Option (Fin g) := Sum.elim (fun p => some p.1) (fun _ => none)
  have size : Fintype.card P=r := by
    simp only [P,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
    omega
  have localPoint (q : Fin g) :
      ∃ X : P → Fin a → ℂ, ∃ Y : P → Fin b → ℂ, ∃ Z : P → Fin (width q) → ℂ,
      ∀ T : Fin a → Fin b → Fin (width q) → ℂ, ∃ u : P → Fin a → ℂ, ∃ v : P → Fin b → ℂ,
      ∃ w : P → Fin (width q) → ℂ, ∀ i j k,
        T i j k=∑ t, ((if label t=some q then u t i*(Y t j*Z t k)+X t i*(v t j*Z t k) else 0) +
          X t i*(Y t j*w t k)) := by
    let f : Fin (mark q) → P := fun j => .inl ⟨q,j⟩
    have inject : Function.Injective f := by
      intro u v eq
      have pair : (⟨q,u⟩ : Σ i : Fin g, Fin (mark i)) = ⟨q,v⟩ := Sum.inl.inj eq
      exact eq_of_heq (Sigma.mk.inj_iff.mp pair).2
    obtain ⟨e,marked⟩ := block_complement_fin (mark q) r size f inject
    apply restricted_tangent_of_split (fun s => label s=some q) e _ (each q)
    intro j
    rw [marked]
    rfl
  obtain ⟨x,y,z,hit⟩ := spans_of_different_blocks (C:=fun q => Fin (width q)) label localPoint
  let points : P ≃ Fin r := Fintype.equivFinOfCardEq size
  let coords : (Σ q : Fin g, Fin (width q)) ≃ Fin (∑ q,width q) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun t => x (points.symm t),fun t => y (points.symm t),
    fun t k => z (points.symm t) (coords.symm k),?_⟩
  intro T
  obtain ⟨u,v,w,cover⟩ := hit fun i j k => T i j (coords k)
  refine ⟨fun t => u (points.symm t),fun t => v (points.symm t),
    fun t k => w (points.symm t) (coords.symm k),?_⟩
  intro i j k
  have eq := cover i j (coords.symm k)
  simp only [Equiv.apply_symm_apply] at eq
  rw [eq,←points.sum_comp]
  simp only [Equiv.symm_apply_apply]

end CriticalHigher.Blocks

namespace CriticalThreeQuotient

/-- Enumerate exactly the samples outside the chosen marks. -/
private lemma exterior_embedding {A M : Type*} [Fintype A] [Fintype M] (e : M ↪ A) :
    ∃ f : Fin (Fintype.card A-Fintype.card M) ↪ A, Set.range f = (Set.range e)ᶜ := by
  classical
  let C := {s : A // s ∉ Set.range e}
  let g : C ≃ Fin (Fintype.card A-Fintype.card M) := Fintype.equivFinOfCardEq (by
    change Fintype.card {s : A // s ∉ Set.range e} = _
    rw [Fintype.card_subtype_compl,← Fintype.card_congr e.toEquivRange])
  let f := g.symm.toEmbedding.trans (Function.Embedding.subtype (fun s : A => s ∉ Set.range e))
  refine ⟨f, Set.ext fun s => ⟨?_,?_⟩⟩
  · rintro ⟨p,rfl⟩
    exact (g.symm p).property
  · intro hs
    refine ⟨g ⟨s,hs⟩,?_⟩
    change (g.symm (g ⟨s,hs⟩)).val = s
    rw [Equiv.symm_apply_apply]

/-- Contract the physical normal against the marked third factors. All
samples impose product equations, while only marks impose the two arm
equations. Every relation of the third factors couples the contracted forms. -/
lemma augmented_of_contracted {K I J A M N G : Type*} [Field K]
    [Fintype I] [Fintype J] [Fintype A] [Fintype M] [Fintype N]
    (e : M ↪ A) (x : A → I → K) (y : A → J → K) (Z : Matrix M N K)
    (Q : Matrix G M K) (qZ : Q*Z=0)
    (detect : ∀ (H : I → J → N → K) (F : M → I×J → K),
      (∀ t i j, F t (i,j) = ∑ k, Z t k*H i j k) →
      (∀ t s, (∑ ij, (x s ij.1*y s ij.2)*F t ij)=0) →
      (∀ t i, (∑ j, y (e t) j*F t (i,j))=0) →
      (∀ t j, (∑ i, x (e t) i*F t (i,j))=0) →
      (∀ q, (∑ t, Q q t • F t)=0) → H=0) :
    ∃ f : Fin (Fintype.card A-Fintype.card M) ↪ A, Set.range f = (Set.range e)ᶜ ∧
      ∀ T : I → J → N → K,
      ∃ u : M → I → K, ∃ v : M → J → K, ∃ w : M → N → K,
      ∃ w' : Fin (Fintype.card A-Fintype.card M) → N → K, ∀ i j k,
        T i j k = (∑ t, (u t i*(y (e t) j*Z t k)+x (e t) i*(v t j*Z t k)+x (e t) i*(y (e t) j*w t k))) +
          ∑ t, x (f t) i*(y (f t) j*w' t k) := by
  classical
  obtain ⟨f,hf⟩ := exterior_embedding e
  refine ⟨f,hf,HigherPencil.augmented_span_of_annihilator (fun t => x (e t)) (fun t => y (e t))
    Z (fun p => x (f p)) (fun p => y (f p)) ?_⟩
  intro H xarm yarm marked exterior
  let F (t : M) (ij : I×J) := ∑ k, Z t k*H ij.1 ij.2 k
  have allprod (s : A) (k : N) : (∑ ij : I×J, (x s ij.1*y s ij.2)*H ij.1 ij.2 k)=0 := by
    rw [Fintype.sum_prod_type]
    by_cases hs : s ∈ Set.range e
    · obtain ⟨t,rfl⟩ := hs
      exact marked t k
    · have hm : s ∈ Set.range f := by rw [hf]; exact hs
      obtain ⟨p,rfl⟩ := hm
      exact exterior p k
  refine detect H F (fun _ _ _ => rfl) ?_ ?_ ?_ ?_
  · intro t s
    calc
      _ = ∑ k, Z t k*(∑ ij : I×J, (x s ij.1*y s ij.2)*H ij.1 ij.2 k) := by
        simp only [F,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro ij _
        ring
      _ = 0 := by simp [allprod]
  · intro t i
    simpa only [F,Finset.mul_sum,mul_assoc] using xarm t i
  · intro t j
    simpa only [F,Finset.mul_sum,mul_assoc] using yarm t j
  · intro q
    funext ij
    have zero (k : N) : (∑ t, Q q t*Z t k)=0 := congrFun (congrFun qZ q) k
    change (∑ t, Q q t • F t) ij = 0
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    calc
      _ = ∑ k, (∑ t, Q q t*Z t k)*H ij.1 ij.2 k := by
        simp only [F,Finset.mul_sum,Finset.sum_mul,mul_assoc]
        rw [Finset.sum_comm]
      _ = 0 := by simp [zero]

/-- Coupled normal forms certify an augmented tangent for an arbitrary
embedding of the marks into the full sample set. -/
lemma augmented_of_normal_relations {K I J A M N G : Type*} [Field K]
    [Fintype I] [Fintype J] [Fintype A] [Fintype M] [Fintype N]
    (e : M ↪ A) (x : A → I → K) (y : A → J → K) (Z : Matrix M N K)
    (Q : Matrix G M K) (qZ : Q*Z=0) (frame : Function.Injective Z.mulVec)
    (detect : ∀ F : M → I×J → K,
      (∀ t s, (∑ ij, (x s ij.1*y s ij.2)*F t ij)=0) →
      (∀ t i, (∑ j, y (e t) j*F t (i,j))=0) →
      (∀ t j, (∑ i, x (e t) i*F t (i,j))=0) →
      (∀ q, (∑ t, Q q t • F t)=0) → F=0) :
    ∃ f : Fin (Fintype.card A-Fintype.card M) ↪ A, ∀ T : I → J → N → K,
      ∃ u : M → I → K, ∃ v : M → J → K, ∃ w : M → N → K,
      ∃ w' : Fin (Fintype.card A-Fintype.card M) → N → K, ∀ i j k,
        T i j k = (∑ t, (u t i*(y (e t) j*Z t k)+x (e t) i*(v t j*Z t k)+x (e t) i*(y (e t) j*w t k))) +
          ∑ t, x (f t) i*(y (f t) j*w' t k) := by
  obtain ⟨f,_,span⟩ := augmented_of_contracted e x y Z Q qZ (by
    intro H F value outer row col coupled
    have zero := detect F outer row col coupled
    funext i j k
    apply congrFun (frame (a₁:=H i j) (a₂:=0) ?_) k
    rw [Matrix.mulVec_zero]
    funext t
    exact (value t i j).symm.trans (congrFun (congrFun zero t) (i,j)))
  exact ⟨f,span⟩

end CriticalThreeQuotient

namespace CriticalThreeQuotient

/-- Select independent columns in the kernel with arbitrary finite row and column
labels. The selected columns have an explicit matrix left inverse. -/
lemma kernel_frame_finite {K M N G : Type*} [Field K] [Fintype M] [Fintype N] [Fintype G]
    [DecidableEq N] (Q : Matrix G M K)
    (room : Fintype.card N ≤ Fintype.card M-Fintype.card G) :
    ∃ Z : Matrix M N K, ∃ L : Matrix N M K, Q*Z=0 ∧ L*Z=1 := by
  classical
  let F := Q.mulVecLin
  have dims : Module.finrank K F.range+Module.finrank K F.ker=Fintype.card M := by
    simpa only [Module.finrank_fintype_fun_eq_card] using F.finrank_range_add_finrank_ker
  have height : Module.finrank K F.range ≤ Fintype.card G := by
    simpa only [Module.finrank_fintype_fun_eq_card] using F.range.finrank_le
  have fit : Module.finrank K (N → K) ≤ Module.finrank K F.ker := by
    rw [Module.finrank_fintype_fun_eq_card]
    omega
  obtain ⟨g,hg⟩ := finrank_le_iff_exists_linearMap.mp fit
  let f := F.ker.subtype.comp g
  have injective : Function.Injective f := Subtype.val_injective.comp hg
  obtain ⟨L,hL⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr injective)
  refine ⟨LinearMap.toMatrix' f,LinearMap.toMatrix' L,?_,?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',map_zero]
    change F.comp f = 0
    apply LinearMap.ext
    intro v
    exact (g v).property
  · rw [← LinearMap.toMatrix'_comp,hL,LinearMap.toMatrix'_id]

/-- A coupling matrix on the marked labels supplies the third-mode frame
and an augmented spanning witness of width `card M - u`. -/
lemma augmented_of_relation_matrix {K I J A M : Type*} [Field K]
    [Fintype I] [Fintype J] [Fintype A] [Fintype M] {u : ℕ}
    (e : M ↪ A) (x : A → I → K) (y : A → J → K) (Q : Matrix (Fin u) M K)
    (detect : ∀ F : M → I×J → K,
      (∀ t s, (∑ ij, (x s ij.1*y s ij.2)*F t ij)=0) →
      (∀ t i, (∑ j, y (e t) j*F t (i,j))=0) →
      (∀ t j, (∑ i, x (e t) i*F t (i,j))=0) →
      (∀ q, (∑ t, Q q t • F t)=0) → F=0) :
    let N := Fin (Fintype.card M-u)
    ∃ Z : Matrix M N K, ∃ f : Fin (Fintype.card A-Fintype.card M) ↪ A, ∀ T : I → J → N → K,
      ∃ U : M → I → K, ∃ V : M → J → K, ∃ W : M → N → K,
      ∃ W' : Fin (Fintype.card A-Fintype.card M) → N → K, ∀ i j k,
        T i j k = (∑ t, (U t i*(y (e t) j*Z t k)+x (e t) i*(V t j*Z t k)+x (e t) i*(y (e t) j*W t k))) +
          ∑ t, x (f t) i*(y (f t) j*W' t k) := by
  classical
  intro N
  obtain ⟨Z,L,qZ,left⟩ := kernel_frame_finite (N:=N) Q (by simp [N])
  refine ⟨Z,augmented_of_normal_relations e x y Z Q qZ ?_ detect⟩
  have recover (v : N→K) : L.mulVec (Z.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec,left,Matrix.one_mulVec]
  intro s t h
  exact (recover s).symm.trans ((congrArg L.mulVec h).trans (recover t))

end CriticalThreeQuotient

namespace CriticalThreeQuotient

/-- Each off-diagonal entry of the three sampled matrices is governed by one
scalar. Marking only some samples leaves the row and column index types distinct. -/
private lemma rectangular_sample_zero {K A M U V : Type*} [Field K] [Fintype A] [Fintype M]
    (e : M ↪ A) (l d : A → K) (distinct : Function.Injective l)
    (P : Matrix U A K) (Q : Matrix V M K)
    (exactPair : ∀ E : A → M → K,
      (∀ u t, (∑ s, P u s*((l s-l (e t))*E s t))=0) →
      (∀ u t, (∑ s, P u s*((d s-d (e t))*E s t))=0) →
      (∀ v s, (∑ t, ((l s-l (e t))*E s t)*Q v t)=0) →
      (∀ v s, (∑ t, ((d s-d (e t))*E s t)*Q v t)=0) →
      ∀ s t, s≠e t → E s t=0)
    (X B C : Matrix A M K)
    (diag : ∀ t, X (e t) t=0 ∧ B (e t) t=0 ∧ C (e t) t=0)
    (row : ∀ s t, X s t+l s*B s t+d s*C s t=0)
    (col : ∀ s t, X s t+l (e t)*B s t+d (e t)*C s t=0)
    (leftB : P*B=0) (leftC : P*C=0) (rightB : B*Q.transpose=0) (rightC : C*Q.transpose=0) :
    ∀ s t, X s t=0 ∧ B s t=0 ∧ C s t=0 := by
  let E (s : A) (t : M) := C s t/(l s-l (e t))
  have entries (s : A) (t : M) :
      C s t=(l s-l (e t))*E s t ∧ (d s-d (e t))*E s t= -B s t := by
    by_cases eq : s=e t
    · subst s
      simp [diag t]
    · have gap : l s-l (e t)≠0 := sub_ne_zero.mpr (distinct.ne eq)
      have hC : C s t=(l s-l (e t))*E s t := by dsimp only [E]; field_simp
      refine ⟨hC,?_⟩
      apply mul_left_cancel₀ gap
      linear_combination (row s t)-(col s t)-(d s-d (e t))*hC
  have left (N : Matrix A M K) (h : P*N=0) (u : U) (t : M) : (∑ s, P u s*N s t)=0 :=
    congrFun (congrFun h u) t
  have right (N : Matrix A M K) (h : N*Q.transpose=0) (v : V) (s : A) : (∑ t, N s t*Q v t)=0 :=
    congrFun (congrFun h s) v
  have eC (s : A) (t : M) := (entries s t).1
  have eB (s : A) (t : M) := (entries s t).2
  have zero := exactPair E
    (fun u t => by simpa only [← eC] using left C leftC u t)
    (fun u t => by simp only [eB,mul_neg,Finset.sum_neg_distrib,left B leftB,neg_zero])
    (fun v s => by simpa only [← eC] using right C rightC v s)
    (fun v s => by simp only [eB,neg_mul,Finset.sum_neg_distrib,right B rightB,neg_zero])
  intro s t
  by_cases eq : s=e t
  · subst s
    exact diag t
  · have zz := entries s t
    rw [zero s t eq,mul_zero,mul_zero] at zz
    have bzero : B s t=0 := by linear_combination zz.2
    exact ⟨by simpa only [bzero,zz.1,mul_zero,add_zero] using row s t,bzero,zz.1⟩

/-- Rectangular commutator certificates suffice for augmented three-slice
tangents. The full sample set and the set of marks have independent index types. -/
lemma rectangular_tangent_of_samples {K A M B N U V : Type*} [Field K]
    [Fintype A] [Fintype M] [Fintype B] [Fintype N]
    (e : M ↪ A) (l d : A → K) (distinct : Function.Injective l)
    (Y : Matrix A B K) (Z : Matrix M N K) (P : Matrix U A K) (Q : Matrix V M K)
    (pY : P*Y=0) (qZ : Q*Z=0) (embed : Function.Injective (fun H : Matrix B N K => Y*H*Z.transpose))
    (exactPair : ∀ E : A → M → K,
      (∀ u t, (∑ s, P u s*((l s-l (e t))*E s t))=0) →
      (∀ u t, (∑ s, P u s*((d s-d (e t))*E s t))=0) →
      (∀ v s, (∑ t, ((l s-l (e t))*E s t)*Q v t)=0) →
      (∀ v s, (∑ t, ((d s-d (e t))*E s t)*Q v t)=0) →
      ∀ s t, s≠e t → E s t=0) :
    let x (s : A) : Fin 3 → K := ![1,l s,d s]
    ∃ f : Fin (Fintype.card A-Fintype.card M) ↪ A, Set.range f = (Set.range e)ᶜ ∧
      ∀ T : Fin 3 → B → N → K,
      ∃ u : M → Fin 3 → K, ∃ v : M → B → K, ∃ w : M → N → K,
      ∃ w' : Fin (Fintype.card A-Fintype.card M) → N → K, ∀ i j k,
        T i j k = (∑ t, (u t i*(Y (e t) j*Z t k)+x (e t) i*(v t j*Z t k)+x (e t) i*(Y (e t) j*w t k))) +
          ∑ t, x (f t) i*(Y (f t) j*w' t k) := by
  classical
  intro x
  apply augmented_of_contracted e x Y Z Q qZ
  intro H F value outer row col coupled
  let D (i : Fin 3) : Matrix B N K := H i
  let R (i : Fin 3) : Matrix B M K := fun j t => F t (i,j)
  let S (i : Fin 3) := Y*R i
  have repr (i : Fin 3) : R i=D i*Z.transpose := by
    ext j t
    change F t (i,j) = ∑ k, H i j k * Z t k
    simpa only [mul_comm] using value t i j
  have entry (i : Fin 3) (s : A) (t : M) : S i s t=∑ j, Y s j*F t (i,j) := rfl
  have sample (s : A) (t : M) : (∑ i, x s i*S i s t)=0 := by
    have h := outer t s
    rw [Fintype.sum_prod_type] at h
    simpa only [entry,Finset.mul_sum,mul_assoc] using h
  have mark (s : A) (t : M) : (∑ i, x (e t) i*S i s t)=0 := by
    simp only [entry,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    calc
      _ = Y s j*(∑ i, x (e t) i*F t (i,j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [col,mul_zero]
  have left (i : Fin 3) : P*S i=0 := by simp [S,← Matrix.mul_assoc,pY]
  have right (i : Fin 3) : S i*Q.transpose=0 := by
    have h : R i*Q.transpose=0 := by
      ext j q
      change (∑ t, F t (i,j)*Q q t)=0
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_comm] using
        congrFun (coupled q) (i,j)
    simp only [S,Matrix.mul_assoc,h,Matrix.mul_zero]
  have vanish := rectangular_sample_zero e l d distinct P Q exactPair (S 0) (S 1) (S 2)
    (fun t => ⟨row t 0,row t 1,row t 2⟩)
    (fun s t => by simpa [x,Fin.sum_univ_succ,add_assoc] using sample s t)
    (fun s t => by simpa [x,Fin.sum_univ_succ,add_assoc] using mark s t)
    (left 1) (left 2) (right 1) (right 2)
  have allZero (i : Fin 3) : D i=0 := by
    have z : S i=0 := by
      ext s t
      fin_cases i
      · exact (vanish s t).1
      · exact (vanish s t).2.1
      · exact (vanish s t).2.2
    apply embed
    change Y*D i*Z.transpose=Y*0*Z.transpose
    simpa only [Matrix.mul_zero,Matrix.zero_mul,S,repr,Matrix.mul_assoc] using z
  funext i j k
  exact congrFun (congrFun (allZero i) j) k

/-- Numeric form with `m` ordinary points and `r-m` exterior samples. -/
lemma rectangular_tangent_of_commutators {K U V : Type*} [Field K] {b n r m : ℕ}
    (e : (Fin m) ↪ (Fin r)) (l d : (Fin r) → K) (distinct : Function.Injective l)
    (Y : Matrix (Fin r) (Fin b) K) (Z : Matrix (Fin m) (Fin n) K) (P : Matrix U (Fin r) K) (Q : Matrix V (Fin m) K)
    (pY : P*Y=0) (qZ : Q*Z=0) (embed : Function.Injective (fun H : Matrix (Fin b) (Fin n) K => Y*H*Z.transpose))
    (exactPair : ∀ E : (Fin r) → (Fin m) → K,
      (∀ u t, (∑ s, P u s*((l s-l (e t))*E s t))=0) →
      (∀ u t, (∑ s, P u s*((d s-d (e t))*E s t))=0) →
      (∀ v s, (∑ t, ((l s-l (e t))*E s t)*Q v t)=0) →
      (∀ v s, (∑ t, ((d s-d (e t))*E s t)*Q v t)=0) →
      ∀ s t, s≠e t → E s t=0) :
    let x (s : (Fin r)) : Fin 3 → K := ![1,l s,d s]
    ∃ f : Fin (r-m) ↪ (Fin r), ∀ T : Fin 3 → (Fin b) → (Fin n) → K,
      ∃ u : (Fin m) → Fin 3 → K, ∃ v : (Fin m) → (Fin b) → K, ∃ w : (Fin m) → (Fin n) → K,
      ∃ w' : Fin (r-m) → (Fin n) → K, ∀ i j k,
        T i j k = (∑ t, (u t i*(Y (e t) j*Z t k)+x (e t) i*(v t j*Z t k)+x (e t) i*(Y (e t) j*w t k))) +
          ∑ t, x (f t) i*(Y (f t) j*w' t k) := by
  have h := rectangular_tangent_of_samples e l d distinct Y Z P Q pY qZ embed exactPair
  dsimp only at h
  rw [Fintype.card_fin,Fintype.card_fin] at h
  obtain ⟨f,_,span⟩ := h
  exact ⟨f,span⟩

end CriticalThreeQuotient

namespace CriticalThreeQuotient

/-- Choose both rectangular frames from the two relation matrices. The
bounds are on the number of relation rows, with no independence assumption. -/
lemma rectangular_tangent_of_kernel_samples {K A M B N U V : Type*} [Field K]
    [Fintype A] [Fintype M] [Fintype B] [Fintype N] [Fintype U] [Fintype V]
    (hb : Fintype.card B ≤ Fintype.card A-Fintype.card U)
    (hn : Fintype.card N ≤ Fintype.card M-Fintype.card V)
    (e : M ↪ A) (l d : A → K) (distinct : Function.Injective l) (P : Matrix U A K) (Q : Matrix V M K)
    (exactPair : ∀ E : A → M → K,
      (∀ u t, (∑ s, P u s*((l s-l (e t))*E s t))=0) →
      (∀ u t, (∑ s, P u s*((d s-d (e t))*E s t))=0) →
      (∀ v s, (∑ t, ((l s-l (e t))*E s t)*Q v t)=0) →
      (∀ v s, (∑ t, ((d s-d (e t))*E s t)*Q v t)=0) →
      ∀ s t, s≠e t → E s t=0) :
    let x (s : A) : Fin 3 → K := ![1,l s,d s]
    ∃ Y : Matrix A B K, ∃ Z : Matrix M N K, ∃ f : Fin (Fintype.card A-Fintype.card M) ↪ A, ∀ T : Fin 3 → B → N → K,
      ∃ u : M → Fin 3 → K, ∃ v : M → B → K, ∃ w : M → N → K,
      ∃ w' : Fin (Fintype.card A-Fintype.card M) → N → K, ∀ i j k,
        T i j k = (∑ t, (u t i*(Y (e t) j*Z t k)+x (e t) i*(v t j*Z t k)+x (e t) i*(Y (e t) j*w t k))) +
          ∑ t, x (f t) i*(Y (f t) j*w' t k) := by
  classical
  intro x
  obtain ⟨Y,L,pY,left⟩ := kernel_frame_finite P hb
  obtain ⟨Z,R,qZ,right⟩ := kernel_frame_finite Q hn
  have recover (H : Matrix B N K) : L*(Y*H*Z.transpose)*R.transpose=H := by
    calc
      _ = (L*Y)*H*(R*Z).transpose := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = H := by rw [left,right,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
  have embed : Function.Injective (fun H : Matrix B N K => Y*H*Z.transpose) :=
    fun H J h => (recover H).symm.trans ((congrArg (fun C => L*C*R.transpose) h).trans (recover J))
  obtain ⟨f,_,span⟩ := rectangular_tangent_of_samples e l d distinct Y Z P Q pY qZ embed exactPair
  exact ⟨Y,Z,f,span⟩

/-- A rectangular commutator kernel test gives the local augmented three-slice
tangent with `m` full marks, `r-m` exterior points, and third width `n`. -/
lemma rectangular_tangent_of_kernel_commutators {K : Type*} [Field K] {b n r m : ℕ}
    (hb : b ≤ r) (hn : n ≤ m) (e : Fin m ↪ Fin r) (l d : Fin r → K) (distinct : Function.Injective l)
    (P : Matrix (Fin (r-b)) (Fin r) K) (Q : Matrix (Fin (m-n)) (Fin m) K)
    (exactPair : ∀ E : (Fin r) → (Fin m) → K,
      (∀ u t, (∑ s, P u s*((l s-l (e t))*E s t))=0) →
      (∀ u t, (∑ s, P u s*((d s-d (e t))*E s t))=0) →
      (∀ v s, (∑ t, ((l s-l (e t))*E s t)*Q v t)=0) →
      (∀ v s, (∑ t, ((d s-d (e t))*E s t)*Q v t)=0) →
      ∀ s t, s≠e t → E s t=0) :
    let x (s : (Fin r)) : Fin 3 → K := ![1,l s,d s]
    ∃ Y : Matrix (Fin r) (Fin b) K, ∃ Z : Matrix (Fin m) (Fin n) K, ∃ f : Fin (r-m) ↪ (Fin r), ∀ T : Fin 3 → (Fin b) → (Fin n) → K,
      ∃ u : (Fin m) → Fin 3 → K, ∃ v : (Fin m) → (Fin b) → K, ∃ w : (Fin m) → (Fin n) → K,
      ∃ w' : Fin (r-m) → (Fin n) → K, ∀ i j k,
        T i j k = (∑ t, (u t i*(Y (e t) j*Z t k)+x (e t) i*(v t j*Z t k)+x (e t) i*(Y (e t) j*w t k))) +
          ∑ t, x (f t) i*(Y (f t) j*w' t k) := by
  have hb' : Fintype.card (Fin b) ≤ Fintype.card (Fin r)-Fintype.card (Fin (r-b)) := by simp; omega
  have hn' : Fintype.card (Fin n) ≤ Fintype.card (Fin m)-Fintype.card (Fin (m-n)) := by simp; omega
  have h := rectangular_tangent_of_kernel_samples hb' hn' e l d distinct P Q exactPair
  dsimp only at h
  rw [Fintype.card_fin,Fintype.card_fin] at h
  exact h

end CriticalThreeQuotient

namespace CriticalThreeBatch

/-- Removing one sample and one pole keeps the same quadratic row with
the updated coefficient `a+x+v`. The removed entry of the new vector is zero. -/
private theorem shift_private_vector {K I : Type*} [Field K] [Fintype I]
    (t f : I → K) (a x v : K) (regular : ∀ i, t i+v≠0)
    (mass : (∑ i, f i)=0) (hub : (∑ i, (t i^2+a*t i)*f i)=0)
    (atPole : (∑ i, f i/(t i+v))=0) :
    let d (i : I) := (t i-x)/(t i+v)*f i
    (∑ i, d i)=0 ∧ (∑ i, (t i^2+(a+x+v)*t i)*d i)=0 ∧
      ∀ y : K, y≠v → (∀ i, t i+y≠0) → (∑ i, f i/(t i+y))=0 → (∑ i, d i/(t i+y))=0 := by
  intro d
  have scale (i : I) : (t i+v)*d i=(t i-x)*f i := by
    dsimp only [d]
    field_simp [regular i]
  have first : (∑ i, d i)=0 := by
    calc
      _ = ∑ i, (f i-(x+v)*(f i/(t i+v))) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [d]
        field_simp [regular i]
        ring
      _ = 0 := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,mass,atPole,mul_zero,sub_zero]
  refine ⟨first,?_,?_⟩
  · calc
      _ = ∑ i, ((t i^2+a*t i)*f i-x*(a+x)*f i-v*(a+x)*d i) := by
        apply Finset.sum_congr rfl
        intro i _
        linear_combination (t i+a+x)*scale i
      _ = 0 := by
        rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,hub,mass,first]
        ring
  · intro y different off hit
    have eq : (y-v)*(∑ i, d i/(t i+y))=0 := by
      calc
        _ = ∑ i, ((y+x)*(f i/(t i+y))-(v+x)*(f i/(t i+v))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          dsimp only [d]
          field_simp [regular i,off i]
          ring
        _ = 0 := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,hit,atPole,mul_zero,mul_zero,sub_zero]
    exact (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr different)

private theorem private_no_poles {K : Type*} [Field K] {n : ℕ} (t : Fin n → K) (a : K)
    (inj : Function.Injective t) (size : n≤2) (edge : n=2 → a+(∑ i,t i)≠0)
    (f : Fin n → K) (mass : (∑ i, f i)=0) (hub : (∑ i, (t i^2+a*t i)*f i)=0) : f=0 := by
  interval_cases n
  · exact Subsingleton.elim _ _
  · funext i
    fin_cases i
    change f 0=0
    simpa only [Fin.sum_univ_one] using mass
  · rw [Fin.sum_univ_two] at hub mass
    have sumne : a+t 0+t 1≠0 := by simpa only [Fin.sum_univ_two,add_assoc] using edge rfl
    have difference : (t 0-t 1)*(a+t 0+t 1)*f 0=0 := by
      linear_combination hub-(t 1^2+a*t 1)*mass
    have x : f 0=0 := (mul_eq_zero.mp difference).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr (inj.ne (by decide))) sumne)
    have y : f 1=0 := by simpa only [x,zero_add] using mass
    funext i
    fin_cases i
    · exact x
    · exact y

end CriticalThreeBatch

namespace CriticalThreeBatch

private theorem private_spark_fin {K : Type*} [Field K] (g : ℕ) :
    ∀ (n : ℕ) (t : Fin n → K) (w : Fin g → K) (a : K), Function.Injective t → Function.Injective w →
      (∀ i j, t i+w j≠0) → n≤g+2 → (n=g+2 → a+(∑ i,t i)+(∑ j,w j)≠0) → ∀ f : Fin n → K,
      (∑ i,f i)=0 → (∑ i,(t i^2+a*t i)*f i)=0 → (∀ j,(∑ i,f i/(t i+w j))=0) → f=0 := by
  classical
  induction g with
  | zero =>
    intro n t w a ti _ _ size edge f mass hub _
    exact private_no_poles t a ti size (fun h => by simpa using edge h) f mass hub
  | succ g ih =>
    intro n t w a ti wi regular size edge f mass hub poles
    cases n with
    | zero => exact Subsingleton.elim _ _
    | succ n =>
      let x := t (Fin.last n)
      let v := w (Fin.last g)
      let d (i : Fin (n+1)) := (t i-x)/(t i+v)*f i
      have bottom : d (Fin.last n)=0 := by simp [d,x]
      obtain ⟨zm,zh,zp⟩ := shift_private_vector t f a x v (fun i => regular i (Fin.last g)) mass hub (poles (Fin.last g))
      have trim (F : Fin (n+1) → K) (last : F (Fin.last n)=0) (sum : (∑ i,F i)=0) :
          (∑ i : Fin n,F i.castSucc)=0 := by
        rw [Fin.sum_univ_castSucc,last,add_zero] at sum
        exact sum
      have dt : Function.Injective (fun i : Fin n => t i.castSucc) := fun _ _ h =>
        Fin.ext (congrArg (fun u : Fin (n+1) => u.val) (ti h))
      have dw : Function.Injective (fun j : Fin g => w j.castSucc) := fun _ _ h =>
        Fin.ext (congrArg (fun u : Fin (g+1) => u.val) (wi h))
      have newEdge (eq : n=g+2) : a+x+v+(∑ i : Fin n,t i.castSucc)+(∑ j : Fin g,w j.castSucc)≠0 := by
        have e := edge (by omega)
        rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc] at e
        dsimp only [x,v]
        convert e using 1
        ring
      have killed := ih n (fun i => t i.castSucc) (fun j => w j.castSucc) (a+x+v) dt dw
        (fun i j => regular i.castSucc j.castSucc) (by omega) newEdge (fun i => d i.castSucc)
        (trim d bottom zm)
        (trim (fun i => (t i^2+(a+x+v)*t i)*d i) (by rw [bottom,mul_zero]) zh)
        (fun j => trim (fun i => d i/(t i+w j.castSucc)) (by rw [bottom,zero_div])
          (zp (w j.castSucc) (fun eq => Fin.castSucc_ne_last j (wi eq))
            (fun i => regular i j.castSucc) (poles j.castSucc)))
      have head (i : Fin n) : f i.castSucc=0 := by
        have ne : t i.castSucc≠x := fun eq => Fin.castSucc_ne_last i (ti eq)
        have eq : (t i.castSucc-x)/(t i.castSucc+v)*f i.castSucc=0 := congrFun killed i
        exact (mul_eq_zero.mp eq).resolve_left (div_ne_zero (sub_ne_zero.mpr ne) (regular i.castSucc (Fin.last g)))
      have last : f (Fin.last n)=0 := by
        rw [Fin.sum_univ_castSucc] at mass
        simpa only [head,Finset.sum_const_zero,zero_add] using mass
      funext i
      exact Fin.lastCases last head i

/-- The constant row, the quadratic hub row and the reciprocal pole rows
detect every coefficient vector through two samples beyond the pole count.
Only at that last size is the indicated scalar condition needed. -/
theorem private_full_spark {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (t : I → K) (w : J → K) (a : K) (tinj : Function.Injective t) (winj : Function.Injective w)
    (regular : ∀ i j, t i+w j≠0) (size : Fintype.card I≤Fintype.card J+2)
    (edge : Fintype.card I=Fintype.card J+2 → a+(∑ i,t i)+(∑ j,w j)≠0) (f : I → K)
    (mass : (∑ i,f i)=0) (hub : (∑ i,(t i^2+a*t i)*f i)=0)
    (poles : ∀ j,(∑ i,f i/(t i+w j))=0) : f=0 := by
  classical
  let E := (Fintype.equivFin I).symm
  let D := (Fintype.equivFin J).symm
  have result := private_spark_fin (Fintype.card J) (Fintype.card I) (fun i => t (E i)) (fun j => w (D j)) a
    (tinj.comp E.injective) (winj.comp D.injective) (fun i j => regular (E i) (D j)) size
    (fun h => by rw [E.sum_comp,D.sum_comp]; exact edge h) (fun i => f (E i))
    ((E.sum_comp f).trans mass) ((E.sum_comp (fun i => (t i^2+a*t i)*f i)).trans hub)
    (fun j => (E.sum_comp (fun i => f i/(t i+w (D j)))).trans (poles (D j)))
  funext i
  change f i=0
  simpa only [Equiv.apply_symm_apply,Pi.zero_apply] using congrFun result (E.symm i)

/-- Positive real nodes, positive poles and a positive hub parameter
automatically satisfy both nonvanishing conditions over the complex field. -/
theorem private_full_spark_positive {I J : Type*} [Fintype I] [Fintype J]
    (t : I → ℝ) (w : J → ℝ) (a : ℝ) (tinj : Function.Injective t) (winj : Function.Injective w)
    (posT : ∀ i,0<t i) (posW : ∀ j,0<w j) (posA : 0<a)
    (size : Fintype.card I≤Fintype.card J+2) (f : I → ℂ) (mass : (∑ i,f i)=0)
    (hub : (∑ i,((t i : ℂ)^2+(a : ℂ)*(t i : ℂ))*f i)=0)
    (poles : ∀ j,(∑ i,f i/((t i : ℂ)+(w j : ℂ)))=0) : f=0 := by
  apply private_full_spark (fun i => (t i : ℂ)) (fun j => (w j : ℂ)) (a : ℂ)
    (Complex.ofReal_injective.comp tinj) (Complex.ofReal_injective.comp winj) _ size _ f mass hub poles
  · intro i j
    exact_mod_cast (ne_of_gt (add_pos (posT i) (posW j)))
  · intro _
    have h : 0<a+(∑ i,t i)+(∑ j,w j) := add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg posA (Finset.sum_nonneg fun i _ => (posT i).le))
      (Finset.sum_nonneg fun j _ => (posW j).le)
    exact_mod_cast (ne_of_gt h)

end CriticalThreeBatch


namespace CriticalThreeBatch

/-- For one hub, distribute its outside marks among u color classes. Each
class has capacity ≤k and its own weighted test recovers its coefficients. -/
theorem one_right_coloring {I M S : Type*} [Fintype M] [DecidableEq I]
    (label : M → I) (i : I) (u k : ℕ) (features : S → M → ℂ)
    (room : Fintype.card {m : M // label m≠i} ≤ u*k)
    (spark : ∀ T : Finset M,(∀ m∈T,label m≠i) → T.card≤k →
      ∀ f : T → ℂ,(∀ z,∑ m : T, features z m.val*f m=0) → f=0) :
    ∃ Q : Matrix (Fin u) M ℂ, ∀ f : M→ℂ,(∀ m,label m=i → f m=0) →
      (∀ q z,∑ m,Q q m*(features z m*f m)=0) → f=0 := by
  classical
  let O := {m : M // label m≠i}
  obtain ⟨slot⟩ : Nonempty (O ↪ Fin u × Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_prod,Fintype.card_fin] using room)
  let color (m : M) : Option (Fin u) := if h : label m≠i then some (slot ⟨m,h⟩).1 else none
  let cluster (q : Fin u) := Finset.univ.filter (fun m : M => color m=some q)
  let Q : Matrix (Fin u) M ℂ := fun q m => if color m=some q then 1 else 0
  have outside (q : Fin u) (m : M) (hm : m∈cluster q) : label m≠i := by
    have h := (Finset.mem_filter.mp hm).2
    intro eq
    simp only [color,dif_neg (not_not.mpr eq),reduceCtorEq] at h
  have size (q : Fin u) : (cluster q).card≤k := by
    let idx (m : cluster q) : O := ⟨m.val,outside q m.val m.property⟩
    have lab (m : cluster q) : (slot (idx m)).1=q := by
      have hm := (Finset.mem_filter.mp m.property).2
      exact Option.some.inj (by simpa only [color,dif_pos (outside q m.val m.property)] using hm)
    have inj : Function.Injective (fun m : cluster q => (slot (idx m)).2) := by
      intro x y eq
      have both := slot.injective (Prod.ext ((lab x).trans (lab y).symm) eq)
      exact Subtype.ext (congrArg (fun v : O => v.val) both)
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective _ inj
  have restrict (q : Fin u) (v : M → ℂ) :
      (∑ m : cluster q,v m.val) = ∑ m : M,Q q m*v m := by
    calc
      _ = ∑ m ∈ cluster q,v m := Finset.sum_coe_sort _ _
      _ = _ := by simp [cluster,Q,Finset.sum_filter,ite_mul]
  refine ⟨Q,?_⟩
  intro f own test
  funext m
  by_cases h : label m=i
  · exact own m h
  · let q := (slot ⟨m,h⟩).1
    have mem : m∈cluster q := by simp [cluster,color,h,q]
    have zero := spark (cluster q) (outside q) (size q) (fun n => f n.val)
      (fun z => (restrict q (fun n => features z n*f n)).trans (test q z))
    exact congrFun zero ⟨m,mem⟩

end CriticalThreeBatch

namespace CriticalThreeBatch

open MvPolynomial

private theorem colors_reindex_injective {A B A' B' : Type*} [Fintype B] [Fintype B']
    (M : Matrix A B ℂ) (e : A'≃A) (f : B'≃B) :
    Function.Injective (M.submatrix e f).mulVec ↔ Function.Injective M.mulVec := by
  constructor
  · intro inj x y h
    have eq : (M.submatrix e f).mulVec (x ∘ f)=(M.submatrix e f).mulVec (y ∘ f) := by
      rw [Matrix.submatrix_mulVec_equiv,Matrix.submatrix_mulVec_equiv]
      simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using congrArg (· ∘ e) h
    funext b
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using congrFun (inj eq) (f.symm b)
  · intro inj x y h
    rw [Matrix.submatrix_mulVec_equiv,Matrix.submatrix_mulVec_equiv] at h
    have eq : M.mulVec (x ∘ f.symm)=M.mulVec (y ∘ f.symm) := by
      funext a
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using congrFun h (e.symm a)
    funext b
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun (inj eq) (f b)

/-- Simultaneous injectivity with one additional square test. Reindexing by
Fin lets the square and rectangular systems have unrelated index types. -/
private theorem common_colors_with_square {I R C V : Type*} [Fintype I] [Fintype R] [Fintype C]
    {u : ℕ} (H : I → Matrix R C (MvPolynomial V ℂ)) (T : Matrix (Fin u) (Fin u) (MvPolynomial V ℂ))
    (one : ∀ i,∃ p : V→ℂ,Function.Injective ((H i).map (eval p)).mulVec)
    (square : ∃ p : V→ℂ,Function.Injective (T.map (eval p)).mulVec) :
    ∃ p : V→ℂ,Function.Injective (T.map (eval p)).mulVec ∧
      ∀ i,Function.Injective ((H i).map (eval p)).mulVec := by
  classical
  let rows : Option I → ℕ := Option.elim' u (fun _ => Fintype.card R)
  let cols : Option I → ℕ := Option.elim' u (fun _ => Fintype.card C)
  let er := (Fintype.equivFin R).symm
  let ec := (Fintype.equivFin C).symm
  let test : (i : Option I) → Matrix (Fin (rows i)) (Fin (cols i)) (MvPolynomial V ℂ)
    | none => T
    | some i => (H i).submatrix er ec
  have each : ∀ i : Option I, ∃ p : V→ℂ,Function.Injective ((test i).map (eval p)).mulVec := by
    intro i
    cases i with
    | none => exact square
    | some i =>
      obtain ⟨p,hp⟩ := one i
      exact ⟨p,(colors_reindex_injective ((H i).map (eval p)) er ec).mpr hp⟩
  obtain ⟨p,hp⟩ := LastSliceBatch.common_injective test each
  exact ⟨p,hp none,fun i => (colors_reindex_injective ((H i).map (eval p)) er ec).mp (hp (some i))⟩

private theorem right_system_iff {I M S : Type*} [Fintype M] [DecidableEq M] [DecidableEq I]
    {u : ℕ} (label : M→I) (i : I) (feature : S→M→ℂ) (Q : Matrix (Fin u) M ℂ)
    (H : Matrix (M ⊕ (Fin u × S)) M ℂ)
    (entries : ∀ row m,H row m=row.elim
      (fun c => if m=c ∧ label c=i then 1 else 0)
      (fun e => Q e.1 m * feature e.2 m)) :
    Function.Injective H.mulVec ↔
      ∀ f : M→ℂ,(∀ m,label m=i → f m=0) →
        (∀ q z,∑ m,Q q m*(feature z m*f m)=0) → f=0 := by
  classical
  have own (f : M→ℂ) (m : M) : H.mulVec f (.inl m)=if label m=i then f m else 0 := by
    change (∑ x : M,H (.inl m) x*f x)=_
    by_cases same : label m=i <;> simp [entries,same,ite_mul,Finset.sum_ite_eq']
  have rest (f : M→ℂ) (q : Fin u) (z : S) :
      H.mulVec f (.inr (q,z))=∑ m,Q q m*(feature z m*f m) := by
    change (∑ x : M,H (.inr (q,z)) x*f x)=_
    simp only [entries,Sum.elim_inr,mul_assoc]
  constructor
  · intro inj f atzero test
    have ker : H.mulVec f=0 := by
      funext row
      rcases row with m | ⟨q,z⟩
      · by_cases eq : label m=i <;> simp [own,eq,atzero]
      · exact (rest f q z).trans (test q z)
    exact inj (ker.trans (Matrix.mulVec_zero _).symm)
  · intro direct
    change Function.Injective H.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro f zero
    apply direct f
    · intro m eq
      have h := congrFun zero (.inl m)
      change H.mulVec f (.inl m)=0 at h
      rwa [own,if_pos eq] at h
    · intro q z
      exact (rest f q z).symm.trans (congrFun zero (.inr (q,z)))

/-- If every small outside subset is detected by its local scalar functions,
one right matrix of full row rank supplies all required hub equations.
The per-hub colorings may use different partitions. -/
theorem common_colored_functionals {I M S : Type*} [Fintype I] [Fintype M] [Fintype S] [DecidableEq I]
    (u : ℕ) (label : M→I) (capacity : I→ℕ) (feature : I→S→M→ℂ)
    (rankRoom : u≤Fintype.card M)
    (room : ∀ i,Fintype.card {m : M // label m≠i}≤u*capacity i)
    (spark : ∀ i,∀ T : Finset M,(∀ m∈T,label m≠i) → T.card≤capacity i →
      ∀ f : T→ℂ,(∀ z,∑ m : T,feature i z m.val*f m=0) → f=0) :
    ∃ Q : Matrix (Fin u) M ℂ,Function.Surjective Q.mulVec ∧
      ∀ i,∀ f : M→ℂ,(∀ m,label m=i → f m=0) →
        (∀ q z,∑ m,Q q m*(feature i z m*f m)=0) → f=0 := by
  classical
  let V := Fin u × M
  let R := M ⊕ (Fin u × S)
  let H (i : I) : Matrix R M (MvPolynomial V ℂ) := fun row m => row.elim
    (fun c => if m=c ∧ label c=i then 1 else 0)
    (fun e => X (e.1,m)*C (feature i e.2 m))
  have action (i : I) (p : V→ℂ) :
      Function.Injective ((H i).map (eval p)).mulVec ↔
      ∀ f : M→ℂ,(∀ m,label m=i → f m=0) →
        (∀ q z,∑ m,p (q,m)*(feature i z m*f m)=0) → f=0 := by
    apply right_system_iff label i (feature i) (fun q m => p (q,m))
    intro row m
    change eval p (H i row m)=_
    rcases row with c|⟨q,z⟩
    · by_cases h : m=c ∧ label c=i <;> simp [H,h]
    · simp [H]
  have possible (i : I) : ∃ p : V→ℂ,Function.Injective ((H i).map (eval p)).mulVec := by
    obtain ⟨Q,hQ⟩ := one_right_coloring label i u (capacity i) (feature i) (room i) (spark i)
    exact ⟨fun v => Q v.1 v.2,(action i _).mpr hQ⟩
  obtain ⟨pivot⟩ : Nonempty (Fin u ↪ M) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using rankRoom)
  let minor : Matrix (Fin u) (Fin u) (MvPolynomial V ℂ) := fun q j => X (q,pivot j)
  have rankTest : ∃ p : V→ℂ,Function.Injective (minor.map (eval p)).mulVec := by
    let seed (v : V) : ℂ := if v.2=pivot v.1 then 1 else 0
    have ident : minor.map (eval seed)=1 := by
      apply Matrix.ext
      intro i j
      rw [Matrix.one_apply]
      change eval seed (X (i,pivot j))=_
      rw [eval_X]
      change (if pivot j=pivot i then (1:ℂ) else 0)=_
      rw [pivot.injective.eq_iff]
      by_cases e : i=j
      · subst j; simp
      · simp [e,Ne.symm e]
    refine ⟨seed,?_⟩
    rw [ident]
    intro x y eq
    simpa only [Matrix.one_mulVec] using eq
  obtain ⟨p,ind,localTests⟩ := common_colors_with_square H minor possible rankTest
  let Q : Matrix (Fin u) M ℂ := fun q m => p (q,m)
  have evalMinor : minor.map (eval p)=Q.submatrix id pivot := by
    apply Matrix.ext
    intro i j
    change eval p (X (i,pivot j))=p (i,pivot j)
    rw [eval_X]
  rw [evalMinor] at ind
  have surj : Function.Surjective (Q.submatrix id pivot).mulVecLin :=
    Matrix.mulVec_surjective_iff_isUnit.mpr (Matrix.mulVec_injective_iff_isUnit.mp ind)
  have top := LinearMap.range_eq_top.mpr surj
  rw [Matrix.range_mulVecLin] at top
  have full : Function.Surjective Q.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    rw [Matrix.range_mulVecLin]
    apply top_unique
    rw [← top]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨pivot i,rfl⟩
  exact ⟨Q,full,fun i => (action i p).mp (localTests i)⟩

end CriticalThreeBatch

namespace CriticalThreeBatch

/-- One right relation matrix detects the mass, quadratic hub and private
pole equations at every hub. The number of outside marks may be as large
as the number of right relations times the local interpolation dimension. -/
theorem common_right_colors {I J M : Type*} [Fintype I] [Fintype J] [Fintype M] [DecidableEq I]
    (u : ℕ) (owner : J→I) (label : M→I) (t : M→ℂ) (a : I→ℂ) (w : J→ℂ)
    (rankRoom : u≤Fintype.card M)
    (room : ∀ i,Fintype.card {m : M // label m≠i} ≤ u*(Fintype.card {j : J // owner j=i}+2))
    (spark : ∀ i,∀ B : Finset M,(∀ m∈B,label m≠i) →
      B.card≤Fintype.card {j : J // owner j=i}+2 →
      ∀ f : B→ℂ,(∑ m,f m)=0 → (∑ m,(t m.val^2+a i*t m.val)*f m)=0 →
        (∀ j,owner j=i → (∑ m,f m/(t m.val+w j))=0) → f=0) :
    ∃ Q : Matrix (Fin u) M ℂ,Function.Surjective Q.mulVec ∧
      ∀ i,∀ f : M→ℂ,(∀ m,label m=i → f m=0) →
        (∀ q,∑ m,Q q m*f m=0) →
        (∀ q,∑ m,(Q q m*f m)*(t m^2+a i*t m)=0) →
        (∀ j,owner j=i → ∀ q,∑ m,(Q q m*f m)/(t m+w j)=0) → f=0 := by
  classical
  let S := Unit ⊕ Unit ⊕ J
  let feature (i : I) (s : S) (m : M) : ℂ := s.elim (fun _ => 1)
    (Sum.elim (fun _ => t m^2+a i*t m) (fun j => if owner j=i then (t m+w j)⁻¹ else 0))
  let cap (i : I) := Fintype.card {j : J // owner j=i}+2
  obtain ⟨Q,onto,good⟩ := common_colored_functionals u label cap feature rankRoom room (by
    intro i B outside size f test
    apply spark i B outside size f
    · simpa only [feature,Sum.elim_inl,one_mul] using test (.inl ())
    · exact test (.inr (.inl ()))
    · intro j hj
      simpa only [feature,Sum.elim_inr,if_pos hj,div_eq_mul_inv,mul_comm (t _+_)⁻¹] using test (.inr (.inr j)))
  refine ⟨Q,onto,?_⟩
  intro i f own mass hub poles
  apply good i f own
  intro q s
  rcases s with ⟨⟩|⟨⟩|j
  · simpa only [feature,Sum.elim_inl,one_mul] using mass q
  · simpa [feature,mul_assoc,mul_comm,mul_left_comm] using hub q
  · by_cases eq : owner j=i
    · simpa [feature,eq,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using poles j eq q
    · simp [feature,eq]

/-- Positive real nodes and distinct private poles give the required local
tests over ℂ, so the common right matrix requires only the count assumptions. -/
theorem common_right_colors_positive {I J M : Type*} [Fintype I] [Fintype J] [Fintype M] [DecidableEq I]
    (u : ℕ) (owner : J→I) (label : M→I) (t : M→ℝ) (a : I→ℝ) (w : J→ℝ)
    (tinj : Function.Injective t)
    (winj : ∀ i,Function.Injective (fun j : {j : J // owner j=i} => w j.val))
    (posT : ∀ m,0<t m) (posA : ∀ i,0<a i) (posW : ∀ j,0<w j)
    (rankRoom : u≤Fintype.card M)
    (room : ∀ i,Fintype.card {m : M // label m≠i} ≤ u*(Fintype.card {j : J // owner j=i}+2)) :
    ∃ Q : Matrix (Fin u) M ℂ,Function.Surjective Q.mulVec ∧
      ∀ i,∀ f : M→ℂ,(∀ m,label m=i → f m=0) →
        (∀ q,∑ m,Q q m*f m=0) →
        (∀ q,∑ m,(Q q m*f m)*((t m:ℂ)^2+(a i:ℂ)*(t m:ℂ))=0) →
        (∀ j,owner j=i → ∀ q,∑ m,(Q q m*f m)/((t m:ℂ)+(w j:ℂ))=0) → f=0 := by
  apply common_right_colors u owner label (fun m => (t m:ℂ)) (fun i => (a i:ℂ)) (fun j => (w j:ℂ)) rankRoom room
  intro i B _ size f mass hub poles
  exact private_full_spark_positive (fun m : B => t m.val) (fun j : {j : J // owner j=i} => w j.val) (a i)
    (tinj.comp Subtype.val_injective) (winj i) (fun m => posT m.val) (fun j => posW j.val) (posA i)
    (by simpa only [Fintype.card_coe] using size) f mass hub (fun j => poles j.val j.property)

end CriticalThreeBatch

namespace CriticalThreeCubic

/-- With first factors (1,t,t³), the two commutators differ entrywise by
a quadratic divided difference. Eliminating one row from a pair leaves
only one pole, at −u−v. -/
theorem cubic_pair {I K : Type*} [Fintype I] [Field K]
    (a p b : I → K) (u v t x y : K) (pole : t+u+v≠0)
    (linear : x+y+∑ i,p i*b i=0)
    (cubic : (u^2+u*t+t^2)*x+(v^2+v*t+t^2)*y+
      ∑ i,p i*(a i^2+a i*t+t^2)*b i=0) :
    let R := (∑ i,p i*(a i-u)*(a i-v)*b i)/(t+u+v)
    (u-v)*x=-(∑ i,p i*(a i-v)*b i)-R ∧
    (u-v)*((u^2+u*t+t^2)*x)=-(∑ i,p i*(a i-v)*((a i^2+a i*t+t^2)*b i))+
      (∑ i,p i*(a i-u)*(a i-v)*(a i+(u+v))*b i)+(u*v-(u+v)^2)*R := by
  intro R
  have elim : (u-v)*(t+u+v)*x=-(∑ i,p i*(a i-v)*(t+a i+v)*b i) := by
    have sub : (∑ i,p i*(a i-v)*(t+a i+v)*b i)=
        (∑ i,p i*(a i^2+a i*t+t^2)*b i)-(v^2+v*t+t^2)*(∑ i,p i*b i) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [sub]
    linear_combination cubic - (v^2+v*t+t^2)*linear
  have split : (∑ i,p i*(a i-v)*(t+a i+v)*b i)=
      (t+u+v)*(∑ i,p i*(a i-v)*b i)+(∑ i,p i*(a i-u)*(a i-v)*b i) := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have clear : R*(t+u+v)=(∑ i,p i*(a i-u)*(a i-v)*b i) := div_mul_cancel₀ _ pole
  have first : (u-v)*x=-(∑ i,p i*(a i-v)*b i)-R := by
    apply mul_right_cancel₀ pole
    rw [split] at elim
    linear_combination elim + clear
  refine ⟨first,?_⟩
  have changeRows : (u^2+u*t+t^2)*(∑ i,p i*(a i-v)*b i)-
      (∑ i,p i*(a i-v)*((a i^2+a i*t+t^2)*b i)) =
      -((t-v)*(∑ i,p i*(a i-u)*(a i-v)*b i)+
        (∑ i,p i*(a i-u)*(a i-v)*(a i+(u+v))*b i)) := by
    rw [Finset.mul_sum,←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linear_combination (u^2+u*t+t^2)*first - changeRows - (t-v)*clear

end CriticalThreeCubic

namespace CriticalThreeBatch

/-- In a component with several right relations, each pair belongs to
one hub. Its two physical diagonals force that hub coordinate to vanish
at either member of the pair. All remaining tests are scalar. -/
theorem rectangular_private_kernel {K I J A M V : Type*} [Field K] [Fintype A] [Fintype M]
    (node : A→K) (distinct : Function.Injective node) (mark : M↪A)
    (hub : I→A) (left right : J→A) (owner : J→I) (attach : A→I)
    (covers : ∀ s,(∃ i,hub i=s) ∨ (∃ j,left j=s) ∨ ∃ j,right j=s)
    (hubGroup : ∀ i,attach (hub i)=i) (leftGroup : ∀ j,attach (left j)=owner j)
    (rightGroup : ∀ j,attach (right j)=owner j)
    (awayU : ∀ j,hub (owner j)≠left j) (awayV : ∀ j,hub (owner j)≠right j)
    (pairwise : ∀ j,left j≠right j)
    (regular : ∀ j s,node s+node (left j)+node (right j)≠0)
    (Q : Matrix V M K) :
    let a (i : I) := node (hub i)
    let u (j : J) := node (left j)
    let v (j : J) := node (right j)
    let t (k : M) := node (mark k)
    (∀ i : I, ∀ f : M→K, (∀ k, attach (mark k)=i → f k=0) →
      (∀ q,(∑ k,f k*Q q k)=0) → (∀ q,(∑ k,(((t k)^2+a i*t k)*f k)*Q q k)=0) →
      (∀ j, owner j=i → ∀ q,(∑ k,(f k/(t k+u j+v j))*Q q k)=0) → f=0) →
    ∃ P : Matrix J A K, ∀ E : A→M→K,
      (∀ j k,(∑ s,P j s*((node s-t k)*E s k))=0) →
      (∀ j k,(∑ s,P j s*(((node s)^3-(t k)^3)*E s k))=0) →
      (∀ q s,(∑ k,((node s-t k)*E s k)*Q q k)=0) →
      (∀ q s,(∑ k,(((node s)^3-(t k)^3)*E s k)*Q q k)=0) →
      ∀ s k,s≠mark k → E s k=0 := by
  classical
  intro a u v t scalar
  let P : Matrix J A K := fun j s =>
    (if s=left j then 1 else 0)+(if s=right j then 1 else 0)+(if s=hub (owner j) then 1 else 0)
  have row (j : J) (f : A→K) :
      (∑ s,P j s*f s)=f (left j)+f (right j)+f (hub (owner j)) := by
    simp [P,add_mul,Finset.sum_add_distrib,ite_mul]
  refine ⟨P,?_⟩
  intro E leftB leftC rightB rightC
  let B (s : A) (k : M) := (node s-t k)*E s k
  let C (s : A) (k : M) := ((node s)^2+node s*t k+(t k)^2)*B s k
  let S (i : I) := B (hub i)
  have cube (s : A) (k : M) : C s k=((node s)^3-(t k)^3)*E s k := by dsimp [C,B]; ring
  have diag (k : M) : B (mark k) k=0 := by simp [B,t]
  have lin (j : J) (k : M) : B (left j) k+B (right j) k+S (owner j) k=0 :=
    (row j (fun s => B s k)).symm.trans (leftB j k)
  have cub (j : J) (k : M) :
      ((u j)^2+u j*t k+(t k)^2)*B (left j) k+
      ((v j)^2+v j*t k+(t k)^2)*B (right j) k+
      ((a (owner j))^2+a (owner j)*t k+(t k)^2)*S (owner j) k=0 := by
    have z : (∑ s,P j s*C s k)=0 := by simp only [cube,leftC]
    exact (row j (fun s => C s k)).symm.trans z
  have aU (j : J) : a (owner j)-u j≠0 := sub_ne_zero.mpr (distinct.ne (awayU j))
  have aV (j : J) : a (owner j)-v j≠0 := sub_ne_zero.mpr (distinct.ne (awayV j))
  have aSum (j : J) : a (owner j)+u j+v j≠0 := regular j (hub (owner j))
  let G (j : J) := (a (owner j)-u j)*(a (owner j)-v j)
  have pair (j : J) (k : M) :
      (u j-v j)*B (left j) k+(a (owner j)-v j)*S (owner j) k+
      G j*(S (owner j) k/(t k+u j+v j))=0 := by
    have e := (CriticalThreeCubic.cubic_pair (I:=Unit) (fun _ => a (owner j)) (fun _ => 1)
      (fun _ => S (owner j) k) (u j) (v j) (t k) (B (left j) k) (B (right j) k)
      (regular j (mark k)) (by simpa using lin j k) (by simpa using cub j k)).1
    simp only [Fintype.sum_unique,one_mul] at e
    dsimp only [G]
    linear_combination e
  have own (k : M) : S (attach (mark k)) k=0 := by
    rcases covers (mark k) with ⟨i,atI⟩ | ⟨j,atU⟩ | ⟨j,atV⟩
    · rw [← atI,hubGroup]
      exact (congrArg (fun s => B s k) atI).trans (diag k)
    · rw [← atU,leftGroup]
      have z : B (left j) k=0 := atU ▸ diag k
      have lk := lin j k
      have ck := cub j k
      rw [z,zero_add] at lk
      rw [z,mul_zero,zero_add] at ck
      have val : t k=u j := congrArg node atU.symm
      rw [val] at ck
      apply (mul_eq_zero.mp (show ((a (owner j)-v j)*(a (owner j)+u j+v j))*S (owner j) k=0 by
        linear_combination ck-((v j)^2+v j*u j+(u j)^2)*lk)).resolve_left
      exact mul_ne_zero (aV j) (aSum j)
    · rw [← atV,rightGroup]
      have z : B (right j) k=0 := atV ▸ diag k
      have lk := lin j k
      have ck := cub j k
      rw [z,add_zero] at lk
      rw [z,mul_zero,add_zero] at ck
      have val : t k=v j := congrArg node atV.symm
      rw [val] at ck
      apply (mul_eq_zero.mp (show ((a (owner j)-u j)*(a (owner j)+u j+v j))*S (owner j) k=0 by
        linear_combination ck-((u j)^2+u j*v j+(v j)^2)*lk)).resolve_left
      exact mul_ne_zero (aU j) (aSum j)
  let L (q : V) : (M→K) →ₗ[K] K := ∑ k,(Q q k) • (LinearMap.proj k : (M→K) →ₗ[K] K)
  have readL (q : V) (f : M→K) : L q f=∑ k,f k*Q q k := by
    simp [L,LinearMap.sum_apply,mul_comm]
  have hB (q : V) (s : A) : L q (B s)=0 := (readL q _).trans (rightB q s)
  have hC (q : V) (s : A) : L q (C s)=0 := by rw [readL]; simp only [cube,rightC]
  have hubZero (i : I) : S i=0 := by
    apply scalar i _ (fun k eq => eq ▸ own k)
    · exact fun q => (readL q _).symm.trans (hB q (hub i))
    · intro q
      have split : (fun k => ((t k)^2+a i*t k)*S i k)=C (hub i)-(a i)^2 • S i := by
        funext k
        change _=(((a i)^2+a i*t k+(t k)^2)*S i k)-(a i)^2*S i k
        ring
      rw [← readL,split,map_sub,map_smul,hC,hB q (hub i)]
      simp
    · intro j eq q
      subst i
      let f (k : M) := S (owner j) k/(t k+u j+v j)
      have e : (u j-v j) • B (left j)+(a (owner j)-v j) • S (owner j)+G j • f=0 := by
        funext k
        exact pair j k
      have he := congrArg (L q) e
      simp only [map_add,map_smul,map_zero,smul_eq_mul,hB,
        show L q (S (owner j))=0 from hB q _,mul_zero,zero_add] at he
      exact (readL q _).symm.trans ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (aU j) (aV j)))
  intro s k ne
  have all (j : J) : B (left j) k=0 ∧ B (right j) k=0 := by
    have hs : S (owner j) k=0 := congrFun (hubZero _) k
    have e := pair j k
    rw [hs,zero_div,mul_zero,mul_zero,add_zero,add_zero] at e
    have e₁ := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (distinct.ne (pairwise j)))
    exact ⟨e₁,by simpa only [hs,e₁,zero_add,add_zero] using lin j k⟩
  have zero : B s k=0 := by
    rcases covers s with ⟨i,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact congrFun (hubZero i) k
    · exact (all j).1
    · exact (all j).2
  exact (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr (distinct.ne ne))

end CriticalThreeBatch

namespace CriticalThreeBatch

private theorem sigma_fiber_card {I T : Type*} [Fintype I] [Fintype T] [DecidableEq I]
    (slots : I→ℕ) (idx : T ≃ Σ i,Fin (slots i)) (i : I) :
    Fintype.card {z : T // (idx z).1=i}=slots i := by
  classical
  let a : {z : T // (idx z).1=i} ≃ {z : Σ j,Fin (slots j) // z.1=i} :=
    idx.subtypeEquiv fun _ => Iff.rfl
  let b : {z : Σ j,Fin (slots j) // z.1=i} ≃ Fin (slots i) :=
    { toFun := fun z => finCongr (congrArg slots z.property) z.val.2
      invFun := fun x => ⟨⟨i,x⟩,rfl⟩
      left_inv := by rintro ⟨⟨j,x⟩,rfl⟩;rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_fin] using Fintype.card_congr (a.trans b)

/-- Private pairs and component marks with arbitrary prescribed quotas.
Each hub owns itself and both samples of every assigned pair. -/
theorem private_marks {h p m : ℕ} (g e : Fin h→ℕ)
    (pairs : ∑ i,g i=p) (marks : ∑ i,e i=m) (room : ∀ i,e i≤2*g i+1) :
    ∃ owner : Fin p→Fin h, ∃ mark : Fin m ↪ (Fin h ⊕ (Fin p ⊕ Fin p)),
      let attach : Fin h ⊕ (Fin p ⊕ Fin p) → Fin h := Sum.elim id (Sum.elim owner owner)
      (∀ i,Fintype.card {j : Fin p // owner j=i}=g i) ∧
      (∀ i,Fintype.card {k : Fin m // attach (mark k)≠i}=m-e i) := by
  classical
  let pg : (Σ i : Fin h,Fin (g i)) ≃ Fin p := Fintype.equivOfCardEq (by simpa using pairs)
  let me : Fin m ≃ (Σ i : Fin h,Fin (e i)) := Fintype.equivOfCardEq (by simpa using marks.symm)
  let owner (j : Fin p) := (pg.symm j).1
  let Pos (i : Fin h) := Unit ⊕ (Fin (g i) ⊕ Fin (g i))
  let attach : Fin h ⊕ (Fin p ⊕ Fin p) → Fin h := Sum.elim id (Sum.elim owner owner)
  let localSlot (i : Fin h) : Fin (e i) ↪ Pos i := Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Pos,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
    have := room i
    omega))
  let represent (z : Σ i : Fin h,Pos i) : Fin h ⊕ (Fin p ⊕ Fin p) :=
    z.2.elim (fun _ => .inl z.1) (Sum.elim
      (fun j => .inr (.inl (pg ⟨z.1,j⟩))) (fun j => .inr (.inr (pg ⟨z.1,j⟩))))
  have allocated (i : Fin h) (s : Pos i) : attach (represent ⟨i,s⟩)=i := by
    rcases s with _ | j | j <;> simp [represent,attach,owner]
  have atOne (i : Fin h) : Function.Injective (fun s : Pos i => represent ⟨i,s⟩) := by
    rintro (⟨⟩|a|a) (⟨⟩|b|b) eq <;> simp [represent] at eq <;> subst_vars <;> rfl
  have inj : Function.Injective represent := by
    rintro ⟨i,z⟩ ⟨j,w⟩ eq
    have same := congrArg attach eq
    rw [allocated,allocated] at same
    subst j
    exact congrArg (Sigma.mk i) (atOne i eq)
  let lift := Function.Embedding.sigmaMap (Function.Embedding.refl (Fin h)) localSlot
  let mark := (me.toEmbedding.trans lift).trans (show (Σ i,Pos i) ↪ _ from ⟨represent,inj⟩)
  have group (k : Fin m) : attach (mark k)=(me k).1 := allocated _ _
  refine ⟨owner,mark,sigma_fiber_card g pg.symm,?_⟩
  intro i
  change Fintype.card {k : Fin m // ¬attach (mark k)=i}=_
  rw [Fintype.card_subtype_compl,Fintype.card_fin]
  simp only [group,sigma_fiber_card e me]

/-- Natural sample parameters give distinct positive first coordinates
and distinct positive denominators on all the private pairs. -/
theorem private_nodes (h p : ℕ) :
    ∃ node : Fin h ⊕ (Fin p ⊕ Fin p) → ℕ, Function.Injective node ∧ (∀ s,0<node s) ∧
      Function.Injective (fun j : Fin p => node (.inr (.inl j))+node (.inr (.inr j))) := by
  let node : Fin h ⊕ (Fin p ⊕ Fin p)→ℕ := Sum.elim (fun i => i.val+1)
    (Sum.elim (fun j => h+j.val+1) (fun j => h+p+j.val+1))
  refine ⟨node,?_,?_,?_⟩
  · rintro (i|j|j) (i'|j'|j') eq <;> dsimp [node] at eq
    all_goals first | exact congrArg Sum.inl (Fin.ext (by omega))
                    | exact congrArg (fun x => Sum.inr (Sum.inl x)) (Fin.ext (by omega))
                    | exact congrArg (fun x => Sum.inr (Sum.inr x)) (Fin.ext (by omega))
                    | omega
  · rintro (i|j|j) <;> dsimp [node] <;> omega
  · intro j k eq
    dsimp [node] at eq
    exact Fin.ext (by omega)

end CriticalThreeBatch

namespace CriticalThreeBatch

/-- Local CP tangent for a component with u independent right relations.
The numbers eᵢ count marks on the 2gᵢ+1 physical labels belonging to hub
i. Every label outside that hub is detected by its private scalar functions. -/
theorem local_cubic_component {h p m u : ℕ} (hu : u≤ m) (g e : Fin h→ℕ)
    (pairs : (∑ i,g i)=p) (marks : (∑ i,e i)=m)
    (room : ∀ i,e i≤2*g i+1) (fit : ∀ i,m-e i≤u*(g i+2)) :
    let r := 2*p+h
    let b := p+h
    let n := m-u
    ∃ x : Fin m→Fin 3→ℂ, ∃ y : Fin m→Fin b→ℂ, ∃ z : Fin m→Fin n→ℂ,
    ∃ x' : Fin (r-m)→Fin 3→ℂ, ∃ y' : Fin (r-m)→Fin b→ℂ,
    ∀ T : Fin 3→Fin b→Fin n→ℂ, ∃ U : Fin m→Fin 3→ℂ,
      ∃ V : Fin m→Fin b→ℂ, ∃ W : Fin m→Fin n→ℂ, ∃ W' : Fin (r-m)→Fin n→ℂ,
      ∀ i j k,T i j k=(∑ s,(U s i*(y s j*z s k)+x s i*(V s j*z s k)+x s i*(y s j*W s k)))+
        ∑ s,x' s i*(y' s j*W' s k) := by
  classical
  intro r b n
  obtain ⟨owner,mark,fiber,outside⟩ := private_marks g e pairs marks room
  let A := Fin h ⊕ (Fin p ⊕ Fin p)
  let H (i : Fin h) : A := .inl i
  let L (j : Fin p) : A := .inr (.inl j)
  let R (j : Fin p) : A := .inr (.inr j)
  let attach : A→Fin h := Sum.elim id (Sum.elim owner owner)
  let label (k : Fin m) := attach (mark k)
  obtain ⟨natNode,distinct,positive,poleDistinct⟩ := private_nodes h p
  let re (s : A) : ℝ := natNode s
  let node (s : A) : ℂ := re s
  let pole (j : Fin p) : ℝ := re (L j)+re (R j)
  have injReal : Function.Injective re := by
    intro s t eq
    apply distinct
    dsimp only [re] at eq
    exact_mod_cast eq
  have injC : Function.Injective node := Complex.ofReal_injective.comp injReal
  have posReal (s : A) : 0<re s := by dsimp only [re]; exact_mod_cast positive s
  have injPole : Function.Injective pole := by
    intro a b eq
    apply poleDistinct
    dsimp only [pole,re,L,R] at eq
    exact_mod_cast eq
  have reg (j : Fin p) (s : A) : node s+node (L j)+node (R j)≠0 := by
    dsimp only [node]
    exact_mod_cast (ne_of_gt (add_pos (add_pos (posReal s) (posReal (L j))) (posReal (R j))))
  obtain ⟨Q,_,detect⟩ := common_right_colors_positive u owner label (fun k => re (mark k))
    (fun i => re (H i)) pole (injReal.comp mark.injective)
    (fun _ => injPole.comp Subtype.val_injective)
    (fun k => posReal (mark k)) (fun i => posReal (H i)) (fun j => add_pos (posReal _) (posReal _))
    (by simpa only [Fintype.card_fin] using hu)
    (fun i => by
      change Fintype.card {k : Fin m // attach (mark k)≠i}≤_
      rw [outside i,fiber i];exact fit i)
  have cover (s : A) : (∃ i,H i=s) ∨ (∃ j,L j=s) ∨ ∃ j,R j=s := by
    rcases s with i | j | j
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr (Or.inl ⟨j,rfl⟩)
    · exact Or.inr (Or.inr ⟨j,rfl⟩)
  obtain ⟨P,kernel⟩ := rectangular_private_kernel node injC mark H L R owner attach cover
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => by simp [H,L])
    (fun _ => by simp [H,R]) (fun _ eq => nomatch Sum.inr.inj eq) reg Q (by
      intro i f own mass quad poles
      apply detect i f own
      · intro q
        simpa only [mul_comm] using mass q
      · intro q
        simpa only [node,mul_assoc,mul_left_comm,mul_comm] using quad q
      · intro j assigned q
        simpa only [node,pole,Complex.ofReal_add,add_assoc,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
          using poles j assigned q)
  have countA : Fintype.card A=r := by
    simp only [A,Fintype.card_sum,Fintype.card_fin,r]
    omega
  have hb : Fintype.card (Fin b) ≤ Fintype.card A-Fintype.card (Fin p) := by
    simp only [countA,Fintype.card_fin,b,r]
    omega
  have hn : Fintype.card (Fin n) ≤ Fintype.card (Fin m)-Fintype.card (Fin u) := by
    simp only [Fintype.card_fin,n,le_refl]
  have tangent := CriticalThreeQuotient.rectangular_tangent_of_kernel_samples
    hb hn mark node (fun s => (node s)^3) injC P Q kernel
  dsimp only at tangent
  rw [countA,Fintype.card_fin] at tangent
  obtain ⟨Y,Z,other,span⟩ := tangent
  exact ⟨fun s => ![1,node (mark s),(node (mark s))^3],fun s => Y (mark s),Z,
    fun s => ![1,node (other s),(node (other s))^3],fun s => Y (other s),span⟩

end CriticalThreeBatch

namespace CriticalThreeCubic

private theorem distribute {n M : ℕ} (lo hi : Fin n → ℕ)
    (ordered : ∀ i, lo i ≤ hi i) (below : (∑ i, lo i) ≤ M) (above : M ≤ ∑ i, hi i) :
    ∃ e : Fin n → ℕ, (∑ i, e i) = M ∧ ∀ i, lo i ≤ e i ∧ e i ≤ hi i := by
  induction n generalizing M with
  | zero =>
    simp at above
    exact ⟨fun i => i.elim0, by simp [above], fun i => i.elim0⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ] at below above
    let pick := max (lo 0) (M - ∑ i : Fin n, hi i.succ)
    have ord₀ := ordered 0
    have tails := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ => ordered i.succ)
    have good₀ : lo 0 ≤ pick ∧ pick ≤ hi 0 := by dsimp [pick]; omega
    have len : pick ≤ M := by dsimp [pick]; omega
    obtain ⟨e, size, ok⟩ := ih (M:=M-pick) (fun i => lo i.succ) (fun i => hi i.succ)
      (fun i => ordered i.succ) (by dsimp [pick]; omega) (by dsimp [pick]; omega)
    refine ⟨Fin.cons pick e, ?_, Fin.cases good₀ (fun i => ok i)⟩
    rw [Fin.sum_univ_succ]
    simpa only [Fin.cons_zero, Fin.cons_succ, size] using (Nat.add_sub_of_le len)

private theorem hub_sum {h s : ℕ} (hs : s ≤ h) (a b : ℕ) :
    (∑ i : Fin h, if i.val < s then a else b) = s*a+(h-s)*b := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Fin.sum_univ_add]
  simp

private theorem deficit_iff {l s M A B : ℕ} (hl : 1 ≤ l) (ab : A ≤ B) :
    s*(M-B)+l*(M-A) ≤ M ↔
      (s+l-1)*M ≤ s*B+l*A ∧ (l-1)*M ≤ l*A := by
  have total := congrArg (fun k : ℕ => k*M) (Nat.sub_add_cancel (show 1 ≤ s+l by omega))
  have short := congrArg (fun k : ℕ => k*M) (Nat.sub_add_cancel hl)
  constructor
  · intro cover
    have p := Nat.mul_le_mul_left s (show M ≤ M-B+B by omega)
    have q := Nat.mul_le_mul_left l (show M ≤ M-A+A by omega)
    constructor <;> nlinarith only [p,q,cover,short,total,Nat.zero_le (s*(M-B))]
  · rintro ⟨full,part⟩
    by_cases lo : M ≤ A
    · simp [Nat.sub_eq_zero_of_le lo, Nat.sub_eq_zero_of_le (lo.trans ab)]
    have q := congrArg (fun k : ℕ => l*k) (Nat.sub_add_cancel (show A ≤ M by omega))
    by_cases mid : M ≤ B
    · simp only [Nat.sub_eq_zero_of_le mid, Nat.mul_zero, Nat.zero_add]
      nlinarith only [q,short,part]
    have p := congrArg (fun k : ℕ => s*k) (Nat.sub_add_cancel (show B ≤ M by omega))
    nlinarith only [p,q,full,total]

/-- Cardinalities of the long and short private hubs in a balanced specialization. -/
theorem hub_totals {h d s : ℕ} (hs : s ≤ h) (hd : 1 ≤ d) :
    let g (i : Fin h) := if i.val < s then d else d-1
    (∑ i, g i) = h*d+s-h ∧ (∑ i, (2*g i+1)) = 2*(h*d+s)-h := by
  intro g
  have len := Nat.sub_add_cancel hs
  have mulLen := congrArg (fun k : ℕ => k*d) len
  have sh := congrArg (fun k : ℕ => (h-s)*k) (Nat.sub_add_cancel hd)
  have hmul := Nat.mul_le_mul_left h hd
  simp only [Nat.mul_one] at hmul
  have bound₁ := Nat.sub_add_cancel (show h ≤ h*d+s by omega)
  have bound₂ := Nat.sub_add_cancel (show h ≤ 2*(h*d+s) by omega)
  constructor
  · change (∑ i : Fin h, if i.val < s then d else d-1) = _
    rw [hub_sum hs]
    nlinarith only [len,mulLen,sh,bound₁]
  · have eq (i : Fin h) : 2*g i+1 = if i.val < s then 2*d+1 else 2*(d-1)+1 := by
      split <;> simp_all [g]
    simp_rw [eq]
    rw [hub_sum hs]
    nlinarith only [len,mulLen,sh,bound₂]

/-- Exact integer capacities for one component with u independent relations. -/
theorem component_marks_iff {h d s u M : ℕ} (_hh : 2 ≤ h) (hd : 1 ≤ d) (hs : s < h) :
    let g (i : Fin h) := if i.val < s then d else d-1
    (∃ e : Fin h → ℕ, (∑ i, e i)=M ∧ ∀ i, e i ≤ 2*g i+1 ∧ M-e i ≤ u*(g i+2)) ↔
      M ≤ 2*(h*d+s)-h ∧ M ≤ u*(d+1)+2*d-1 ∧
      (h-1)*M ≤ u*(h*d+s+h) ∧ (h-s-1)*M ≤ u*(h-s)*(d+1) := by
  intro g
  let lo (i : Fin h) := M-u*(g i+2)
  let hi (i : Fin h) := 2*g i+1
  have short (i : Fin h) (hit : ¬i.val < s) : g i = d-1 := if_neg hit
  have long (i : Fin h) (hit : i.val < s) : g i = d := if_pos hit
  have gap : d-1+2=d+1 := by omega
  have edge : 2*(d-1)+1+u*(d+1)=u*(d+1)+2*d-1 := by omega
  have big := hub_totals hs.le hd |>.2
  change (∑ i, hi i)=2*(h*d+s)-h at big
  have len := Nat.sub_add_cancel hs.le
  have formula : (s+(h-s)-1)*M=(h-1)*M := by rw [Nat.add_comm s, len]
  have volumes : s*(u*(d+2))+(h-s)*(u*(d+1))=u*(h*d+s+h) := by
    calc
      _ = u*((h-s+s)*d+s+(h-s+s)) := by ring
      _ = _ := by rw [len]
  have cost : (∑ i,lo i) ≤ M ↔ (h-1)*M ≤ u*(h*d+s+h) ∧
      (h-s-1)*M ≤ u*(h-s)*(d+1) := by
    have term (i : Fin h) : lo i = if i.val<s then M-u*(d+2) else M-u*(d+1) := by
      by_cases hit : i.val<s <;> simp [lo,g,hit,gap]
    simp_rw [term]
    rw [hub_sum hs.le, deficit_iff (by omega) (by gcongr; omega), formula, volumes]
    ring_nf
  have interval : (∀ i,lo i ≤ hi i) ↔ M ≤ u*(d+1)+2*d-1 := by
    constructor
    · intro all
      let i : Fin h := ⟨s,hs⟩
      have z := all i
      simp only [lo,hi,short i (show ¬i.val < s by simp [i]),gap] at z
      omega
    · intro test i
      by_cases hit : i.val<s
      · simp only [lo,hi,long i hit]
        have ub : u*(d+1) ≤ u*(d+2) := by gcongr; omega
        omega
      · simp only [lo,hi,short i hit,gap]
        omega
  constructor
  · rintro ⟨e, sumE, constraint⟩
    have ends (i) : lo i ≤ e i ∧ e i ≤ hi i := by
      obtain ⟨cap,rel⟩ := constraint i
      exact ⟨by dsimp [lo]; omega,cap⟩
    have lower := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (ends i).1)
    have upper := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (ends i).2)
    rw [sumE] at lower upper
    exact ⟨upper.trans_eq big,interval.mp (fun i => (ends i).1.trans (ends i).2),cost.mp lower⟩
  · rintro ⟨points,width,alls,shorts⟩
    obtain ⟨e,eq,ok⟩ := distribute lo hi (interval.mpr width) (cost.mpr ⟨alls,shorts⟩)
      (by rwa [big])
    refine ⟨e,eq,fun i => ⟨(ok i).2,?_⟩⟩
    have bound := (ok i).1
    dsimp [lo] at bound
    omega

end CriticalThreeCubic

namespace CriticalThreeCubic

/-- Full blocks of D relations and at most one shorter block preserve the
sum of the pro rata floors. The zero remainder contributes no component. -/
theorem floor_partition (D V q : ℕ) (hD : 0 < D) :
    ∃ C : ℕ, ∃ u : Fin C → ℕ, (∑ i, u i)=q ∧
      (∑ i, u i*V/D)=q*V/D ∧ ∀ i, 0<u i ∧ u i≤D := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases zero : q=0
    · exact ⟨0,Fin.elim0,by simp [zero],by simp [zero],fun i => i.elim0⟩
    by_cases last : q ≤ D
    · exact ⟨1,fun _ => q,by simp,by simp,fun _ => ⟨Nat.pos_of_ne_zero zero,last⟩⟩
    obtain ⟨C,u,qu,sizes,pos⟩ := ih (q-D) (by omega)
    refine ⟨C+1, Fin.cons D u, ?_, ?_, Fin.cases ⟨hD,le_rfl⟩ pos⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,qu]
      omega
    · have parts : q*V=(q-D)*V+V*D := by
        calc q*V = (q-D+D)*V := by congr 1; omega
             _ = _ := by ring
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,sizes]
      rw [parts,Nat.add_mul_div_right _ _ hD,Nat.mul_div_cancel_left _ hD]
      omega

private theorem distribute_components {ok : ℕ → ℕ → Prop} {r q C : ℕ}
    (u cap : Fin C → ℕ) (total : (∑ i,u i)=q) (supply : r ≤ ∑ i,cap i)
    (budget : q ≤ r) (sizes : ∀ i, 0<u i ∧ u i≤cap i)
    (test : ∀ i M, M≤cap i → ok (u i) M) :
    ∃ G : ℕ, ∃ rel marks : Fin G → ℕ, (∑ i,rel i)=q ∧ (∑ i,marks i)=r ∧
      ∀ i, 0<rel i ∧ rel i≤ marks i ∧ ok (rel i) (marks i) := by
  obtain ⟨M,eq,fit⟩ := distribute u cap (fun i => (sizes i).2) (total.le.trans budget) supply
  exact ⟨C,u,M,total,eq,fun i => ⟨(sizes i).1,(fit i).1,test i _ (fit i).2⟩⟩

/-- In this range both local hub restrictions hold at the exact pro rata
floor, for every relation block of size at most h−1. -/
theorem floor_capacity {h d s u : ℕ} (hh : 2≤h) (hd : 2≤d) (hs : s<h)
    (size : u≤h-1) (shorts : h≤d+s+2) (longs : s+2≤d) :
    let M := u*(h*d+s+h)/(h-1)
    u≤M ∧ M≤2*(h*d+s)-h ∧ M≤u*(d+1)+2*d-1 ∧
    (h-1)*M≤u*(h*d+s+h) ∧ (h-s-1)*M≤u*(h-s)*(d+1) := by
  intro M
  have den : 0<h-1 := by omega
  have denEq : h-1+1=h := by omega
  have len := Nat.sub_add_cancel hs.le
  have edge : h-s-1+1=h-s := by omega
  have effective : h*d+s+h=(h-1)*(d+1)+(d+1+s) := by
    have e := congrArg (fun H : ℕ => H*(d+1)) denEq
    nlinarith only [e]
  have lower : u*(d+2) ≤ M := by
    apply (Nat.le_div_iff_mul_le den).mpr
    have slope : (d+2)*(h-1) ≤ h*d+s+h := by rw [effective]; nlinarith only [shorts,denEq]
    nlinarith only [Nat.mul_le_mul_left u slope]
  have upper : M*(h-1)≤u*(h*d+s+h) := Nat.div_mul_le_self _ _
  have cap : M ≤ h*d+s+h := by
    apply Nat.le_of_mul_le_mul_right _ den
    have z := Nat.mul_le_mul_right (h*d+s+h) size
    nlinarith only [z,upper]
  have twice : 2*h ≤ h*d := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left h hd
  have full : u*(d+1+s) ≤ (h-1)*(2*d-1) := Nat.mul_le_mul size (by omega)
  have left : u*(d+1)+2*d-1 = u*(d+1)+(2*d-1) := by omega
  have localWidth : M≤u*(d+1)+2*d-1 := by
    apply Nat.le_of_mul_le_mul_right _ den
    rw [effective] at upper
    rw [left]
    nlinarith only [full,upper]
  have volume : u*(h*d+s+h)=s*(u*(d+2))+(h-s)*(u*(d+1)) := by
    calc _ = u*((h-s+s)*d+s+(h-s+s)) := by rw [len]
         _ = _ := by ring
  have peel : h-1=s+(h-s-1) := by omega
  have comp := Nat.mul_le_mul_left s lower
  rw [volume] at upper
  rw [peel] at upper
  have paid : u ≤ u*(d+2) := by simpa using Nat.mul_le_mul_left u (show 1≤d+2 by omega)
  exact ⟨paid.trans lower,by omega,localWidth,by simpa [M,Nat.mul_comm] using Nat.div_mul_le_self (u*(h*d+s+h)) (h-1),
    by nlinarith only [upper,comp]⟩

private theorem realize_caps {h d s q r : ℕ} (hh : 2≤h) (hd : 2≤d) (hs : s<h)
    (points : r=2*(h*d+s)-h) (members : q≤r) {C : ℕ} (u cap : Fin C → ℕ)
    (total : (∑ i,u i)=q) (supply : r≤∑ i,cap i)
    (sizes : ∀ i, 0<u i ∧ u i≤cap i) (caps : ∀ i,
      cap i≤r ∧ cap i≤u i*(d+1)+2*d-1 ∧ (h-1)*cap i≤u i*(h*d+s+h) ∧
      (h-s-1)*cap i≤u i*(h-s)*(d+1)) :
    let g (i : Fin h) := if i.val<s then d else d-1
    ∃ G : ℕ, ∃ rel marks : Fin G → ℕ, (∑ i,rel i)=q ∧ (∑ i,marks i)=r ∧
      ∀ i, 0<rel i ∧ rel i≤ marks i ∧ ∃ e : Fin h→ℕ,
        (∑ j,e j)=marks i ∧ ∀ j, e j≤2*g j+1 ∧ marks i-e j≤rel i*(g j+2) := by
  intro g
  apply distribute_components (ok:=fun U M => ∃ e : Fin h→ℕ, (∑ j,e j)=M ∧
    ∀ j, e j≤2*g j+1 ∧ M-e j≤U*(g j+2)) u cap total supply members sizes
  intro i M below
  apply (component_marks_iff (u:=u i) (M:=M) hh (by omega) hs).mpr
  obtain ⟨all,localWidth,ratio,short⟩ := caps i
  refine ⟨below.trans (all.trans_eq points),below.trans localWidth,
    (Nat.mul_le_mul_left _ below).trans ratio,(Nat.mul_le_mul_left _ below).trans short⟩

/-- The true global dimension budget suffices when the two local slope
bounds hold for the residue s modulo h. -/
theorem component_packing_of_slopes {h d s b r q : ℕ} (hh : 2≤h) (hd : 2≤d) (hs : s<h)
    (base : b=h*d+s) (points : r=2*b-h) (members : q≤r) (budget : (h-1)*r≤q*(b+h))
    (shorts : h≤d+s+2) (longs : s+2≤d) :
    let g (i : Fin h) := if i.val<s then d else d-1
    ∃ G : ℕ, ∃ rel marks : Fin G → ℕ, (∑ i,rel i)=q ∧ (∑ i,marks i)=r ∧
      ∀ i, 0<rel i ∧ rel i≤ marks i ∧ ∃ e : Fin h→ℕ,
        (∑ j,e j)=marks i ∧ ∀ j, e j≤2*g j+1 ∧ marks i-e j≤rel i*(g j+2) := by
  subst b
  obtain ⟨C,u,total,floorSum,sizes⟩ := floor_partition (h-1) (h*d+s+h) q (by omega)
  have cover : r≤q*(h*d+s+h)/(h-1) := (Nat.le_div_iff_mul_le (by omega)).mpr
    (by simpa [Nat.mul_comm] using budget)
  have each (i) := floor_capacity hh hd hs (sizes i).2 shorts longs
  apply realize_caps hh hd hs points members u (fun i => u i*(h*d+s+h)/(h-1)) total
    (floorSum.ge.trans' cover)
  · exact fun i => ⟨(sizes i).1,(each i).1⟩
  · intro i
    simpa only [points] using (each i).2

end CriticalThreeCubic

namespace CriticalThreeCubic

private theorem single_capacity {h d s : ℕ} (hh : 2≤h) (hd : 2≤d) (hs : s<h)
    (range : h≤d+1) (edge : d≤ s+1) :
    let M := d+3
    M≤2*(h*d+s)-h ∧ M≤1*(d+1)+2*d-1 ∧ (h-1)*M≤1*(h*d+s+h) ∧
      (h-s-1)*M≤1*(h-s)*(d+1) := by
  intro M
  simp only [M,Nat.one_mul]
  have base := Nat.mul_le_mul_right d hh
  have unit := Nat.mul_le_mul_left h hd
  have bound : d+3+h≤2*(h*d+s) := by nlinarith
  have den := congrArg (fun v : ℕ => v*(d+3)) (Nat.sub_add_cancel (show 1≤h by omega))
  have short : h-s=1 ∨ h-s=2 := by omega
  refine ⟨by omega,by omega,by nlinarith only [den,show 2*h≤d+s+3 by omega],?_⟩
  rcases short with e|e <;> rw [e] <;> omega

private theorem abundant_singletons {h d s b r q : ℕ} (hh : 10≤h) (hs : s<h)
    (range : h≤d+1) (edge : d≤ s+1)
    (base : b=h*d+s) (points : r=2*b-h) (budget : (h-1)*r≤q*(b+h)) :
    r≤q*(d+3) := by
  have dim : h*h≤b+h := by
    rw [base]
    nlinarith only [Nat.mul_le_mul_left h range,Nat.zero_le s]
  have big : h≤b := by nlinarith only [dim,Nat.mul_le_mul_left h (show 2≤h by omega)]
  have rk : r+h=2*b := by rw [points,Nat.sub_add_cancel (by omega)]
  have den := congrArg (fun v : ℕ => v*r) (Nat.sub_add_cancel (show 1≤h by omega))
  have weight := congrArg (fun v : ℕ => h*v) rk
  have enough : 2*h≤q+4 := by
    by_contra! small
    have bad := Nat.mul_le_mul_right (b+h) (show q+5≤2*h by omega)
    nlinarith only [bad,budget,den,weight,rk,dim,hh]
  have paid := Nat.mul_le_mul_right (d+3) enough
  have slack : 4*d+2*s+12≤7*h := by omega
  rw [base] at rk
  nlinarith only [slack,paid,rk]

private theorem single_exceptions {h d s b r q : ℕ} (hh : 2≤h) (hd : 2≤d)
    (hs : s<h) (range : h≤d+1) (edge : d≤ s+1) (base : b=h*d+s)
    (points : r=2*b-h) (budget : (h-1)*r≤q*(b+h)) (scarce : ¬ r≤q*(d+3)) :
    (h=3 ∧ d=3 ∧ s=2 ∧ q=3) ∨ (h=5 ∧ d=4 ∧ s=4 ∧ q=6) ∨
    (h=7 ∧ d=7 ∧ s=6 ∧ q=10) ∨ (h=8 ∧ d=8 ∧ s=7 ∧ q=12) ∨
    (h=9 ∧ d=9 ∧ s=8 ∧ q=14) := by
  have small : h<10 := by
    by_contra! hlarge
    exact scarce (abundant_singletons hlarge hs range edge base points budget)
  have cases : (d=h ∧ s=h-1) ∨ (d=h-1 ∧ s=h-1) ∨ (d=h-1 ∧ s=h-2) := by omega
  subst b r
  rcases cases with ⟨wd,ws⟩|⟨wd,ws⟩|⟨wd,ws⟩ <;> subst d <;> subst s <;>
    interval_cases h <;> norm_num at * <;> omega

/-- Balanced hub components attain the exact dimension budget for
d≥h−1, apart from the single obstructed quadruple (5,4,4,6). -/
theorem component_packing {h d s b r q : ℕ} (hh : 2≤h) (hd : 2≤d) (hs : s<h)
    (base : b=h*d+s) (points : r=2*b-h) (members : q≤r) (budget : (h-1)*r≤q*(b+h))
    (range : h≤d+1) (exception : ¬(h=5 ∧ d=4 ∧ s=4 ∧ q=6)) :
    let g (i : Fin h) := if i.val<s then d else d-1
    ∃ G : ℕ, ∃ rel marks : Fin G → ℕ, (∑ i,rel i)=q ∧ (∑ i,marks i)=r ∧
      ∀ i, 0<rel i ∧ rel i≤ marks i ∧ ∃ e : Fin h→ℕ,
        (∑ j,e j)=marks i ∧ ∀ j, e j≤2*g j+1 ∧ marks i-e j≤rel i*(g j+2) := by
  by_cases slopes : s+2≤d
  · exact component_packing_of_slopes hh hd hs base points members budget (by omega) slopes
  have edge : d≤ s+1 := by omega
  by_cases enough : r≤q*(d+3)
  · subst b
    apply realize_caps hh hd hs points members (C:=q) (fun _ => 1) (fun _ => d+3)
      (by simp) (by simpa using enough) (fun _ => ⟨by decide,by omega⟩)
    intro _
    simpa only [points] using single_capacity hh hd hs range edge
  obtain c|c|c|c|c := single_exceptions hh hd hs range edge base points budget enough
  · rcases c with ⟨rfl,rfl,rfl,rfl⟩
    subst b r
    exact realize_caps hh hd hs rfl members ![1,1,1] ![7,6,6]
      (by decide) (by decide) (by decide) (by decide)
  · exact (exception c).elim
  · rcases c with ⟨rfl,rfl,rfl,rfl⟩
    subst b r
    exact realize_caps hh hd hs rfl members ![4,3,3] ![41,31,31]
      (by decide) (by decide) (by decide) (by decide)
  · rcases c with ⟨rfl,rfl,rfl,rfl⟩
    subst b r
    exact realize_caps hh hd hs rfl members ![4,4,4] ![45,45,44]
      (by decide) (by decide) (by decide) (by decide)
  · rcases c with ⟨rfl,rfl,rfl,rfl⟩
    subst b r
    exact realize_caps hh hd hs rfl members ![6,4,4] ![73,48,48]
      (by decide) (by decide) (by decide) (by decide)

/-- At h=5, b=24, each independent component carries at most seven
marks per relation. Six relations therefore carry at most 42 of the 43 marks. -/
theorem obstructed_packing {C : ℕ} (rel marks : Fin C → ℕ)
    (q : (∑ i,rel i)=6)
    (parts : ∀ i, ∃ e : Fin 5→ℕ, (∑ j,e j)=marks i ∧ ∀ j,
      let g := if j.val<4 then 4 else 3
      e j≤2*g+1 ∧ marks i-e j≤rel i*(g+2)) :
    (∑ i,marks i) ≤ 42 := by
  have bound (i) : marks i≤7*rel i := by
    obtain ⟨_,width,ratio,_⟩ := (component_marks_iff (h:=5) (d:=4) (s:=4)
      (u:=rel i) (M:=marks i) (by decide) (by decide) (by decide)).mp (parts i)
    norm_num at width ratio
    by_cases small : rel i≤3
    · interval_cases v : rel i <;> omega
    · omega
  have sum := Finset.sum_le_sum (s:=Finset.univ) fun i _ => bound i
  rwa [← Finset.mul_sum,q] at sum

end CriticalThreeCubic

namespace CriticalThreeCubic

/-- Additional relations can be distributed among the existing marks. -/
theorem increase_relations {h r q₀ q : ℕ} (g : Fin h → ℕ) (more : q₀≤q) (limit : q≤r) :
    let packed (k : ℕ) := ∃ G : ℕ, ∃ rel marks : Fin G → ℕ,
      (∑ i,rel i)=k ∧ (∑ i,marks i)=r ∧ ∀ i, 0<rel i ∧ rel i≤ marks i ∧
        ∃ e : Fin h→ℕ, (∑ j,e j)=marks i ∧ ∀ j, e j≤2*g j+1 ∧ marks i-e j≤rel i*(g j+2)
    packed q₀ → packed q := by
  rintro packed ⟨G,u,M,t,tot,hit⟩
  obtain ⟨v,eq,fit⟩ := distribute u M (fun i => (hit i).2.1) (t.le.trans more)
    (limit.trans tot.ge)
  refine ⟨G,v,M,eq,tot,?_⟩
  intro i
  obtain ⟨pos,_,e,num,good⟩ := hit i
  exact ⟨pos.trans_le (fit i).1,(fit i).2,e,num,fun j => ⟨(good j).1,
    (good j).2.trans (Nat.mul_le_mul_right _ (fit i).1)⟩⟩

private theorem two_component_cutoff {h d s b r q : ℕ} (hd : 2≤d) (hs : s<h)
    (height : h=d+2) (high : d≤ s+1) (base : b=h*d+s) (points : r=2*b-h)
    (members : q≤r) (budget : (h-1)*r≤q*(b+h)) :
    let g (i : Fin h) := if i.val<s then d else d-1
    ∃ G : ℕ, ∃ rel marks : Fin G → ℕ, (∑ i,rel i)=q ∧ (∑ i,marks i)=r ∧
      ∀ i, 0<rel i ∧ rel i≤ marks i ∧ ∃ e : Fin h→ℕ,
        (∑ j,e j)=marks i ∧ ∀ j, e j≤2*g j+1 ∧ marks i-e j≤rel i*(g j+2) := by
  intro g
  subst h
  have den : d+2-1=d+1 := by omega
  rw [den] at budget
  have hdim : d+2≤b := by
    rw [base]
    nlinarith only [Nat.mul_le_mul_left (d+2) hd,Nat.zero_le s]
  have rk : r+(d+2)=2*b := by rw [points,Nat.sub_add_cancel (by omega)]
  have weighted := congrArg (fun k : ℕ => d*k) rk
  have rels : 2*d≤q := by
    by_contra! small
    have bad := Nat.mul_le_mul_right (b+(d+2)) (show q+1≤2*d by omega)
    nlinarith only [bad,budget,rk,weighted,base,show 0<s by omega]
  let K := b-2
  have Kval : K+2=b := by dsimp [K]; omega
  have covered : r≤2*K := by omega
  have Ksize : d≤K := by omega
  have Kr : K≤r := by omega
  have width : K≤d*(d+1)+2*d-1 := by
    have pos : K+1≤d*(d+1)+2*d := by nlinarith only [Kval,base,hs]
    omega
  have rate : (d+2-1)*K≤d*(b+(d+2)) := by
    rw [den]
    have z := congrArg (fun t : ℕ => d*t) Kval
    nlinarith only [z,Kval,base,hs,hd]
  have sum : d+2-s=1 ∨ d+2-s=2 ∨ d+2-s=3 := by omega
  have convex : 3*d≤d*d+2 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hd
    nlinarith only [Nat.zero_le t,Nat.zero_le (t*t)]
  have short : (d+2-s-1)*K≤d*(d+2-s)*(d+1) := by
    rcases sum with t|t|t <;> rw [t] <;> norm_num <;> nlinarith only [Kval,base,hs,hd,convex]
  apply increase_relations g rels members
  apply realize_caps (by omega) hd hs (by simpa only [←base] using points) (rels.trans members)
    (C:=2) (fun _ => d) (fun _ => K) (by simp) (by simpa using covered)
    (fun _ => ⟨by omega,Ksize⟩)
  intro _
  rw [←base]
  exact ⟨Kr,width,rate,short⟩

/-- The dimension budget is sufficient for every width with d≥h−2,
apart from the explicitly obstructed balanced-hub case. -/
theorem threshold_packing {h d s b r q : ℕ} (hh : 2≤h) (hd : 2≤d) (hs : s<h)
    (base : b=h*d+s) (points : r=2*b-h) (members : q≤r) (budget : (h-1)*r≤q*(b+h))
    (range : h≤d+2) (exception : ¬(h=5 ∧ d=4 ∧ s=4 ∧ q=6)) :
    let g (i : Fin h) := if i.val<s then d else d-1
    ∃ G : ℕ, ∃ rel marks : Fin G → ℕ, (∑ i,rel i)=q ∧ (∑ i,marks i)=r ∧
      ∀ i, 0<rel i ∧ rel i≤ marks i ∧ ∃ e : Fin h→ℕ,
        (∑ j,e j)=marks i ∧ ∀ j, e j≤2*g j+1 ∧ marks i-e j≤rel i*(g j+2) := by
  by_cases higher : h≤d+1
  · exact component_packing hh hd hs base points members budget higher exception
  by_cases slope : s+2≤d
  · exact component_packing_of_slopes hh hd hs base points members budget (by omega) slope
  exact two_component_cutoff hd hs (by omega) (by omega) base points members budget

/-- Direct form for a third dimension at or below its clipped endpoint.
The natural threshold b≥h(h−2) applies to every residue class. -/
theorem endpoint_packing {h b r N : ℕ} (hh : 2≤h) (order : 2*h≤b)
    (wide : h*(h-2)≤b) (points : r=2*b-h) (endSize : N≤r*(b+1)/(b+h))
    (exception : ¬(h=5 ∧ b=24 ∧ N=37)) :
    let g (i : Fin h) := if i.val<b%h then b/h else b/h-1
    ∃ G : ℕ, ∃ rel marks : Fin G → ℕ, (∑ i,rel i)=r-N ∧ (∑ i,marks i)=r ∧
      ∀ i, 0<rel i ∧ rel i≤ marks i ∧ ∃ e : Fin h→ℕ,
        (∑ j,e j)=marks i ∧ ∀ j, e j≤2*g j+1 ∧ marks i-e j≤rel i*(g j+2) := by
  have pos : 0<h := by omega
  have base := (Nat.div_add_mod b h).symm
  have quotient : 2≤b/h := (Nat.le_div_iff_mul_le pos).mpr order
  have height : h-2≤b/h := (Nat.le_div_iff_mul_le pos).mpr (by simpa [Nat.mul_comm] using wide)
  have den : 0<b+h := by omega
  have count := (Nat.le_div_iff_mul_le den).mp endSize
  have nr : N≤r := Nat.le_of_mul_le_mul_right
    (count.trans (Nat.mul_le_mul_left r (show b+1≤b+h by omega))) den
  have qeq := congrArg (fun k : ℕ => k*(b+h)) (Nat.sub_add_cancel nr)
  have heq := congrArg (fun k : ℕ => k*r) (Nat.sub_add_cancel (show 1≤h by omega))
  have budget : (h-1)*r≤(r-N)*(b+h) := by nlinarith only [count,qeq,heq]
  apply threshold_packing hh quotient (Nat.mod_lt b pos) base points (Nat.sub_le _ _) budget
    (by omega)
  rintro ⟨hp,hd,hs,qn⟩
  rw [hd,hs,hp] at base
  norm_num at base
  exact exception ⟨hp,base,by rw [hp,base] at points; omega⟩

end CriticalThreeCubic

namespace CriticalThreeComponents

open Arxiv.«0805.3777»

/-- Each group of relations may use its own arrangement of paired physical
labels. The number of third coordinates for a group is its mark count
minus its relation count. After the common specialization those coordinates
exhaust the entire third factor. -/
theorem tangent_of_components {h b n r C : ℕ} (hb : h≤b) (hn : n≤r) (level : r+h=2*b)
    (rel marks : Fin C→ℕ) (rows : (∑ c,rel c)=r-n) (points : (∑ c,marks c)=r)
    (localCount : ∀ c,rel c ≤ marks c)
    (geometry : ∀ c,∃ g e : Fin h→ℕ, (∑ i,g i)=b-h ∧ (∑ i,e i)=marks c ∧
      ∀ i,e i ≤ 2*g i+1 ∧ marks c-e i ≤ rel c*(g i+2)) :
    ∃ X : Fin r→Fin 3→ℂ, ∃ Y : Fin r→Fin b→ℂ, ∃ Z : Fin r→Fin n→ℂ,
    ∀ T : Fin 3→Fin b→Fin n→ℂ, ∃ U : Fin r→Fin 3→ℂ, ∃ V : Fin r→Fin b→ℂ,
      ∃ W : Fin r→Fin n→ℂ, ∀ i j k,
        T i j k=∑ t,(U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k)) := by
  let width (c : Fin C) := marks c-rel c
  have dimensions : (∑ c,width c)=n := by
    have total : (∑ c,width c)+(∑ c,rel c)=∑ c,marks c := by
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun c _ => Nat.sub_add_cancel (localCount c))
    rw [rows,points] at total
    omega
  rw [←dimensions]
  apply CriticalHigher.Blocks.different_block_tangent 3 b C r width marks points.le
  intro c
  obtain ⟨g,e,gSize,eSize,assign⟩ := geometry c
  have hit := CriticalThreeBatch.local_cubic_component (p:=b-h) (localCount c) g e
    gSize eSize (fun i => (assign i).1) (fun i => (assign i).2)
  dsimp only at hit
  rwa [Nat.sub_add_cancel hb,show 2*(b-h)+h=r by omega] at hit

/-- A component can be checked entirely by four integer inequalities;
the occupancy of each local hub is eliminated. -/
theorem rank_of_partition {h b n r C : ℕ} (hh : 2≤h) (hb : 3≤b) (order : b≤n) (hn : n≤r)
    (level : r+h=2*b) (decomp : 2*h≤b) (count : 3*b*n ⌈/⌉ (b+n+1)=r)
    (rel marks : Fin C→ℕ) (rows : (∑ c,rel c)=r-n) (points : (∑ c,marks c)=r)
    (each : ∀ c, let u := rel c; let M := marks c; let d := b/h; let s := b%h
      u ≤ M ∧ M ≤ r ∧ M ≤ u*(d+1)+2*d-1 ∧
        (h-1)*M ≤ u*(b+h) ∧ (h-s-1)*M ≤ u*(h-s)*(d+1)) :
    IsGenericRank [3,b,n] r := by
  let d := b/h
  let s := b%h
  have positive : 0<h := by omega
  have hd : 2≤d := (Nat.le_div_iff_mul_le positive).mpr decomp
  have hs : s<h := Nat.mod_lt _ positive
  have dim : h*d+s=b := Nat.div_add_mod b h
  let g (i : Fin h) := if i.val<s then d else d-1
  have gSize : (∑ i,g i)=b-h := by
    simpa only [dim] using (CriticalThreeCubic.hub_totals hs.le (by omega : 1≤d)).1
  refine CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) hb order ?_ ?_
  · rw [show 3+b+n-2=b+n+1 by omega]
    exact count.symm
  · apply tangent_of_components (by omega : h≤b) hn level rel marks rows points (fun c => (each c).1)
    intro c
    obtain ⟨_,bound,block,all,small⟩ := each c
    obtain ⟨e,tot,fit⟩ := (CriticalThreeCubic.component_marks_iff (M:=marks c) (u:=rel c) hh
      (by omega : 1≤d) hs).mpr (by
        rw [dim,show 2*b-h=r by omega]
        exact ⟨bound,block,all,small⟩)
    exact ⟨g,e,gSize,tot,fit⟩

end CriticalThreeComponents

namespace CriticalThreeComponents

open Arxiv.«0805.3777»

theorem component_length_bound {b n r h : ℕ} (hh : 2≤h) (level : r+h=2*b)
    (count : 3*b*n ⌈/⌉ (b+n+1)=r) :
    n ≤ r*(b+1)/(b+h) ∧ n ≤ r := by
  have mass := (ceilDiv_le_iff_le_mul (by omega : 0<b+n+1)).mp count.le
  have product := congrArg (fun t : ℕ => t*n) level
  have weighted : n*(b+h) ≤ r*(b+1) := by nlinarith only [mass,product]
  have pos : 0<b+h := by omega
  refine ⟨(Nat.le_div_iff_mul_le pos).mpr weighted, ?_⟩
  exact Nat.le_of_mul_le_mul_right
    (weighted.trans (Nat.mul_le_mul_left r (show b+1≤b+h by omega))) pos

/-- For all rank levels at once, the parameter count suffices from
width h(h−2) on. The one marked-allocation exception at 3×24×37 has an
independent finite certificate. -/
theorem rank_above_threshold {h b n r : ℕ} (hh : 2≤h) (ordered : b≤n) (minWidth : 2*h≤b)
    (wide : h*(h-2)≤b) (level : r+h=2*b)
    (count : 3*b*n ⌈/⌉ (b+n+1)=r) (except : ¬(h=5 ∧ b=24 ∧ n=37)) :
    IsGenericRank [3,b,n] r := by
  have positive : 0<h := by omega
  have dpos : 2≤b/h := (Nat.le_div_iff_mul_le positive).mpr minWidth
  have rem := Nat.mod_lt b positive
  have dim := Nat.div_add_mod b h
  have total := (CriticalThreeCubic.hub_totals rem.le (by omega : 1≤b/h)).1
  rw [dim] at total
  obtain ⟨clip,nr⟩ := component_length_bound hh level count
  obtain ⟨C,u,M,rows,marks,fit⟩ :=
    CriticalThreeCubic.endpoint_packing hh minWidth wide (by omega : r=2*b-h) clip except
  refine CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by omega) ordered ?_ ?_
  · simpa only [show 3+b+n-2=b+n+1 by omega] using count.symm
  · apply tangent_of_components (by omega : h≤b) nr level u M rows marks (fun c => (fit c).2.1)
    intro c
    obtain ⟨e,sum,localFit⟩ := (fit c).2.2
    exact ⟨_,e,total,sum,localFit⟩

end CriticalThreeComponents

namespace CriticalThreeComponents

open Arxiv.«0805.3777»

private theorem sixth_partition {b n C : ℕ} (u M : Fin C→ℕ) (ok :
    let r := 2*b-6
    let d := b/6
    let s := b%6
    12≤b ∧ b≤n ∧ n≤r ∧ 3*b*n ⌈/⌉ (b+n+1)=r ∧ (∑ c,u c)=r-n ∧ (∑ c,M c)=r ∧
    ∀ c, u c ≤ M c ∧ M c ≤ r ∧ M c ≤ u c*(d+1)+2*d-1 ∧
      5*M c ≤ u c*(b+6) ∧ (6-s-1)*M c ≤ u c*(6-s)*(d+1)) :
    IsGenericRank [3,b,n] (2*b-6) := by
  obtain ⟨width,order,third,count,rows,marks,each⟩ := ok
  exact rank_of_partition (h:=6) (by decide) (by omega) order third (by omega) width
    count u M rows marks each

set_option maxRecDepth 8192 in
private theorem sixth_small_cases (b n : ℕ) (hb : 3≤b) (order : b≤n) (small : b<24)
    (nr : n≤2*b-6) (exc : ¬(b=11 ∧ n=11))
    (count : 3*b*n ⌈/⌉ (b+n+1)=2*b-6) : (b,n) ∈ [(12,12),(12,13),(13,14),(14,16),(15,17),(15,18),(16,19),(16,20),(17,21),(18,23),(19,24),(19,25),(20,26),(20,27),(21,28),(21,29),(22,30),(22,31),(23,32),(23,33)] := by
  have finite : ∀ B : Fin 24, ∀ N : Fin 41, 3≤B.val → B.val≤N.val →
      ¬(B.val=11 ∧ N.val=11) → 3*B.val*N.val ⌈/⌉ (B.val+N.val+1)=2*B.val-6 →
      (B.val,N.val) ∈ [(12,12),(12,13),(13,14),(14,16),(15,17),(15,18),(16,19),(16,20),(17,21),(18,23),(19,24),(19,25),(20,26),(20,27),(21,28),(21,29),(22,30),(22,31),(23,32),(23,33)] := by decide
  exact finite ⟨b,small⟩ ⟨n,by omega⟩ hb order exc count

/-- The entire sixth rank level follows from its two exceptional finite
tangents. Every other shape is handled by the analytic component proof. -/
theorem sixth_rank_of_two_seeds
    (at16 : IsGenericRank [3,16,20] 26) (at23 : IsGenericRank [3,23,33] 40)
    {b n : ℕ} (hb : 3≤b) (ord : b≤n) (exc : ¬(b=11 ∧ n=11))
    (count : 3*b*n ⌈/⌉ (b+n+1)=2*b-6) : IsGenericRank [3,b,n] (2*b-6) := by
  have level : 2*b-6+6=2*b := by omega
  by_cases wide : 24≤b
  · exact rank_above_threshold (h:=6) (by decide) ord (by omega) wide level count (by omega)
  have nr := (component_length_bound (h:=6) (by decide) level count).2
  have mem := sixth_small_cases b n hb ord (by omega) nr exc count
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact sixth_partition (C:=2) ![5,1] ![17,1] (by decide)
  · exact sixth_partition (C:=1) ![5] ![18] (by decide)
  · exact sixth_partition (C:=2) ![4,2] ![15,5] (by decide)
  · exact sixth_partition (C:=2) ![3,3] ![12,10] (by decide)
  · exact sixth_partition (C:=3) ![3,3,1] ![12,11,1] (by decide)
  · exact sixth_partition (C:=2) ![3,3] ![12,12] (by decide)
  · exact sixth_partition (C:=3) ![3,3,1] ![12,12,2] (by decide)
  · exact at16
  · exact sixth_partition (C:=4) ![2,2,2,1] ![9,9,9,1] (by decide)
  · exact sixth_partition (C:=2) ![5,2] ![24,6] (by decide)
  · exact sixth_partition (C:=2) ![5,3] ![25,7] (by decide)
  · exact sixth_partition (C:=2) ![5,2] ![25,7] (by decide)
  · exact sixth_partition (C:=2) ![5,3] ![25,9] (by decide)
  · exact sixth_partition (C:=2) ![5,2] ![25,9] (by decide)
  · exact sixth_partition (C:=2) ![4,4] ![21,15] (by decide)
  · exact sixth_partition (C:=2) ![4,3] ![21,15] (by decide)
  · exact sixth_partition (C:=4) ![2,2,2,2] ![11,11,11,5] (by decide)
  · exact sixth_partition (C:=3) ![3,2,2] ![16,11,11] (by decide)
  · exact sixth_partition (C:=3) ![3,3,2] ![17,17,6] (by decide)
  · exact at23

end CriticalThreeComponents

namespace R3EndpointFinite

/-- When one unsplit axis has dimension three, only two or three marks can
occur in a two-slice block, and an axis of dimension three cannot split. -/
theorem pencil_three_iff (b n r : ℕ) :
    let pencil (u v w : ℕ) := ∃ k m : ℕ, w=2*k ∧ k*m ≤ r ∧ 2 ≤ m ∧ m ≤ u ∧
      m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
    let test (v w : ℕ) := w%2=0 ∧
      ((w/2)*2 ≤ r ∧ 2 ≤ v ∧ 2 ≤ r ∧ 2*(3*v-r) ≤ 2*(3+v-2) ∨
       (w/2)*3 ≤ r ∧ 3 ≤ v ∧ 3 ≤ r ∧ 2*(3*v-r) ≤ 3*(3+v-2))
    (pencil 3 b n ∨ pencil b n 3 ∨ pencil 3 n b) ↔ (test b n ∨ test n b) := by
  intro pencil test
  have eq (v w : ℕ) : pencil 3 v w ↔ test v w := by
    constructor
    · rintro ⟨k,m,hw,room,lo,hi,lv,lr,budget⟩
      have hk : w/2=k := by omega
      refine ⟨by omega,?_⟩
      rcases (show m=2 ∨ m=3 by omega) with rfl|rfl
      · exact Or.inl ⟨hk ▸ room,lv,lr,budget⟩
      · exact Or.inr ⟨hk ▸ room,lv,lr,budget⟩
    · rintro ⟨par,⟨room,lv,lr,budget⟩|⟨room,lv,lr,budget⟩⟩
      · exact ⟨w/2,2,by omega,room,by decide,by decide,lv,lr,budget⟩
      · exact ⟨w/2,3,by omega,room,by decide,le_rfl,lv,lr,budget⟩
  constructor
  · rintro (first|middle|last)
    · exact Or.inl ((eq b n).mp first)
    · obtain ⟨k,m,hw,_⟩ := middle
      omega
    · exact Or.inr ((eq n b).mp last)
  · rintro (first|last)
    · exact Or.inl ((eq b n).mpr first)
    · exact Or.inr (Or.inr ((eq n b).mpr last))

end R3EndpointFinite

namespace CriticalThreeCubic

/-- Immediately below the quadratic cutoff, the actual endpoint has
three spare scalar equations and its predicted rank is 2b−h. -/
theorem preceding_endpoint (d : ℕ) (hd : 2≤d) :
    let h := d+3
    let b := h*d+(d+2)
    let r := 2*b-h
    let q := 2*d+1
    let N := r-q
    b+1=h*(h-2) ∧ (h-1)*r+3=q*(b+h) ∧ N=r*(b+1)/(b+h) ∧
      3*b*N ⌈/⌉ (b+N+1)=r := by
  intro h b r q N
  have hp : h=d+3 := rfl
  have bp : b=d*d+4*d+2 := by dsimp [b,h]; ring
  have rp : r=2*(d*d)+7*d+1 := by dsimp [r]; rw [bp,hp]; omega
  have np : N=2*(d*d)+5*d := by dsimp [N,q]; rw [rp]; omega
  have qp : q=2*d+1 := rfl
  have div : r*(b+1)=3+N*(b+h) := by rw [rp,bp,np,hp]; ring
  have raw : b+N+1>3 := by omega
  have den : b+h>3 := by omega
  have span : (b+N+1)*r=3*b*N+3 := by rw [bp,np,rp]; ring
  refine ⟨?_,?_,?_,le_antisymm ?_ ?_⟩
  · rw [hp,bp,show d+3-2=d+1 by omega]
    ring
  · rw [hp,bp,rp,qp,show d+3-1=d+2 by omega]
    ring
  · rw [div,Nat.add_mul_div_right _ _ (by omega : 0<b+h),Nat.div_eq_of_lt den]
    omega
  · exact (ceilDiv_le_iff_le_mul (by omega : 0<b+N+1)).mpr (by omega)
  · by_contra! small
    have inc := Nat.mul_le_mul_left (b+N+1) (show (3*b*N ⌈/⌉ (b+N+1))+1≤r by omega)
    have cover := (ceilDiv_le_iff_le_mul (by omega : 0<b+N+1)).mp
      (le_refl (3*b*N ⌈/⌉ (b+N+1)))
    nlinarith only [span,inc,cover,raw]

end CriticalThreeCubic

namespace CriticalConic

open Arxiv.«0805.3777»

/-- At the width immediately below the quadratic cutoff, the balanced cubic
block fills the first set of marks. A conic block at the remaining marks
therefore settles the exact generic rank at the endpoint. -/
lemma boundary_rank_of_local (h : ℕ) (hh : 5 ≤ h) :
    let b := h*(h-2)-1
    let r := 2*b-h
    let N := r-(2*h-5)
    (∃ x : Fin b → Fin 3 → ℂ, ∃ y : Fin b → Fin b → ℂ, ∃ z : Fin b → Fin (b-(h-2)) → ℂ,
      ∃ x' : Fin (b-h) → Fin 3 → ℂ, ∃ y' : Fin (b-h) → Fin b → ℂ,
      ∀ T : Fin 3 → Fin b → Fin (b-(h-2)) → ℂ,
        ∃ U : Fin b → Fin 3 → ℂ, ∃ V : Fin b → Fin b → ℂ,
        ∃ W : Fin b → Fin (b-(h-2)) → ℂ, ∃ W' : Fin (b-h) → Fin (b-(h-2)) → ℂ, ∀ i j k,
          T i j k=(∑ t, (U t i*(y t j*z t k)+x t i*(V t j*z t k)+x t i*(y t j*W t k))) +
            ∑ t, x' t i*(y' t j*W' t k)) → IsGenericRank [3,b,N] r := by
  classical
  obtain ⟨d,rfl⟩ : ∃ d, h=d+3 := ⟨h-3,by omega⟩
  intro b r N conic
  let h := d+3
  let s := d+2
  let p := b-h
  have hd : 2≤d := by omega
  have hs : s<h := by dsimp only [s,h]; omega
  have endpoint := CriticalThreeCubic.preceding_endpoint d hd
  have fitWidth : h*d+s=b := by
    have eq := endpoint.1
    change h*d+s+1=h*(h-2) at eq
    change h*d+s=h*(h-2)-1
    omega
  have bp : b = d*d+4*d+2 := by rw [←fitWidth]; dsimp only [h,s]; ring
  have pp : p+1 = d*d+3*d := by dsimp only [p,h]; rw [bp]; omega
  have rp : r = 2*(d*d)+7*d+1 := by change 2*b-(d+3)=_; rw [bp]; omega
  have np : N = 2*(d*d)+5*d := by change r-(2*(d+3)-5)=_; rw [rp]; omega
  have short : h-s-1=0 := by dsimp only [h,s]; omega
  let g (i : Fin h) := if i.val<s then d else d-1
  have gSize : (∑ i, g i)=p := by
    simpa only [g,p,fitWidth] using (CriticalThreeCubic.hub_totals hs.le (by omega : 1≤d)).1
  have cap : p≤d*(d+1)+2*d-1 := by rw [show d*(d+1)=d*d+d by ring]; omega
  have total : (h-1)*p+2=d*(b+h) := by
    have eq := congrArg (fun x : ℕ => (d+2)*x) pp
    rw [show h-1=d+2 by dsimp only [h]; omega,bp]
    dsimp only [h]
    nlinarith only [eq]
  obtain ⟨take,takeSize,bounds⟩ := (CriticalThreeCubic.component_marks_iff (h:=h) (d:=d)
    (s:=s) (u:=d) (M:=p) (by dsimp only [h]; omega) (by omega) hs).mpr (by
      rw [fitWidth,short,Nat.zero_mul]
      refine ⟨?_,cap,by omega,Nat.zero_le _⟩
      dsimp only [h]; omega)
  have cubic := CriticalThreeBatch.local_cubic_component (p:=p) (m:=p) (u:=d) (by omega) g take
    gSize takeSize (fun i => (bounds i).1) (fun i => (bounds i).2)
  dsimp only at cubic
  rw [show p+h=b by dsimp only [h]; omega,show 2*p+h=r by dsimp only [h]; omega] at cubic
  have count : 3*b*N ⌈/⌉ (b+N+1)=r := by
    have he := endpoint.2.2.2
    change 3*(h*d+s)*(2*(h*d+s)-h-(2*d+1)) ⌈/⌉
      ((h*d+s)+(2*(h*d+s)-h-(2*d+1))+1) = 2*(h*d+s)-h at he
    rw [fitWidth] at he
    have gap : 2*h-5=2*d+1 := by dsimp only [h]; omega
    change 3*b*(r-(2*h-5)) ⌈/⌉ (b+(r-(2*h-5))+1)=r
    rw [gap]
    exact he
  refine CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by omega) (by omega) ?_ ?_
  · simpa only [show 3+b+N-2=b+N+1 by omega] using count.symm
  · let width : Fin 2 → ℕ := ![p-d,b-(h-2)]
    let marks : Fin 2 → ℕ := ![p,b]
    have dimensions : (∑ q, width q)=N := by
      rw [Fin.sum_univ_two]
      change p-d+(b-(h-2))=N
      dsimp only [h]; omega
    have points : (∑ q, marks q)≤r := by rw [Fin.sum_univ_two]; change p+b≤r; omega
    rw [←dimensions]
    apply CriticalHigher.Blocks.different_block_tangent 3 b 2 r width marks points
    intro q
    fin_cases q
    · exact cubic
    · rw [show b-(d+3)=r-b by omega] at conic
      exact conic

end CriticalConic

namespace CriticalConic

/-- A basis of the quotient by the column span gives exactly its defining
exterior linear equations. -/
lemma exterior_rows {K : Type*} [Field K] {b h : ℕ}
    (L : Matrix (Fin b) (Fin h) K) (inject : Function.Injective L.mulVec) :
    ∃ P : Matrix (Fin (b-h)) (Fin b) K, ∀ v : Fin b → K,
      P.mulVec v=0 ↔ ∃ w : Fin h → K, L.mulVec w=v := by
  classical
  let W := LinearMap.range L.mulVecLin
  have dimW : Module.finrank K W=h := by
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using
      LinearMap.finrank_range_of_inj (f:=L.mulVecLin) inject
  have dimQ : Module.finrank K ((Fin b→K) ⧸ W)=b-h := by
    have total := W.finrank_quotient_add_finrank
    rw [dimW,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at total
    omega
  let coord := (Module.finBasisOfFinrankEq K ((Fin b→K) ⧸ W) dimQ).equivFun
  let π := coord.toLinearMap.comp W.mkQ
  refine ⟨LinearMap.toMatrix' π,fun v => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  change coord (W.mkQ v)=0 ↔ v∈W
  rw [← coord.map_zero,coord.injective.eq_iff]
  exact Submodule.Quotient.mk_eq_zero W

/-- Two distinct conic nodes determine the last row from the middle row.
The marked diagonals vanish by their own first-mode variations. -/
private lemma conic_normal_zero {K : Type*} [Field K] {b h u : ℕ}
    (t : Fin b → K) (distinct : Function.Injective t) (pole : ∀ i j, t i+t j≠0)
    (L : Matrix (Fin b) (Fin h) K) (inject : Function.Injective L.mulVec)
    (P : Matrix (Fin (b-h)) (Fin b) K)
    (cut : ∀ v : Fin b → K, P.mulVec v=0 ↔ ∃ w : Fin h → K, L.mulVec w=v)
    (Q : Matrix (Fin u) (Fin b) K)
    (test : ∀ f : Fin b → Fin h → K, (∀ i, L.mulVec (f i) i=0) →
      (∀ k l, (∑ i, Q k i*f i l)=0) →
      (∀ k j, (∑ i, Q k i*(L.mulVec (f i) j/(t i+t j)))=0) → f=0)
    (F : Fin b → Fin 3 × Fin b → K)
    (diag : ∀ i a, F i (a,i)=0)
    (sample : ∀ i j, F i (0,j)+t j*F i (1,j)+(t j)^2*F i (2,j)=0)
    (mark : ∀ i j, F i (0,j)+t i*F i (1,j)+(t i)^2*F i (2,j)=0)
    (exterior : ∀ i, P.mulVec (fun j => F i (1,j))=0)
    (coupled : ∀ k a j, (∑ i, Q k i*F i (a,j))=0) : F=0 := by
  classical
  choose f preimage using fun i => (cut _).mp (exterior i)
  have middle (i j : Fin b) : L.mulVec (f i) j=F i (1,j) := congrFun (preimage i) j
  have last (i j : Fin b) : F i (2,j)= -(L.mulVec (f i) j/(t i+t j)) := by
    rw [middle]
    by_cases eq : i=j
    · subst j
      simp only [diag,zero_div,neg_zero]
    · have prod : (t i-t j)*(F i (1,j)+(t i+t j)*F i (2,j))=0 := by
        linear_combination mark i j-sample i j
      have lin := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr (distinct.ne eq))
      field_simp [pole i j]
      linear_combination lin
  have sumvec (k : Fin u) : (∑ i, Q k i • f i)=0 := by
    apply inject
    rw [Matrix.mulVec_zero]
    change L.mulVecLin (∑ i, Q k i • f i)=0
    rw [map_sum]
    funext j
    simpa only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,Matrix.mulVecLin_apply,middle,Pi.zero_apply]
      using coupled k 1 j
  have hzero := test f (fun i => (middle i i).trans (diag i 1))
    (fun k l => by simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun (sumvec k) l)
    (fun k j => by simpa only [last,mul_neg,Finset.sum_neg_distrib,neg_eq_zero] using coupled k 2 j)
  have z₁ (i j : Fin b) : F i (1,j)=0 := by
    rw [← middle,hzero]
    exact congrFun (Matrix.mulVec_zero L) j
  have z₂ (i j : Fin b) : F i (2,j)=0 := by rw [last,middle,z₁,zero_div,neg_zero]
  funext i ⟨a,j⟩
  fin_cases a
  · change F i ((0 : Fin 3),j) = 0
    simpa only [z₁,z₂,mul_zero,add_zero] using mark i j
  · exact z₁ i j
  · exact z₂ i j

/-- Swap the contractions in a finite bilinear sum. -/
private lemma swap_sums {K J N : Type*} [Field K] [Fintype J] [Fintype N]
    (a : J → K) (v : N → K) (H : J → N → K) :
    (∑ j, a j*(∑ k, v k*H j k)) = ∑ k, v k*(∑ j, a j*H j k) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The marked vectors are the conic samples and their coordinate vectors.
The exterior first factors select only the middle slice. The exterior second
factors cut out the column span of the prescribed matrix `L`. -/
lemma fixed_component {K : Type*} [Field K] {b h u : ℕ}
    (t : Fin b → K) (distinct : Function.Injective t) (pole : ∀ i j, t i+t j≠0)
    (L : Matrix (Fin b) (Fin h) K) (inject : Function.Injective L.mulVec)
    (Q : Matrix (Fin u) (Fin b) K)
    (test : ∀ f : Fin b → Fin h → K, (∀ i, L.mulVec (f i) i=0) →
      (∀ k l, (∑ i, Q k i*f i l)=0) →
      (∀ k j, (∑ i, Q k i*(L.mulVec (f i) j/(t i+t j)))=0) → f=0) :
    let x (i : Fin b) : Fin 3 → K := ![1,t i,(t i)^2]
    let y (i : Fin b) : Fin b → K := Pi.single i 1
    let x' (_ : Fin (b-h)) : Fin 3 → K := ![0,1,0]
    ∃ P : Matrix (Fin (b-h)) (Fin b) K, (∀ v : Fin b → K,
      P.mulVec v=0 ↔ ∃ w : Fin h → K, L.mulVec w=v) ∧
    ∃ Z : Matrix (Fin b) (Fin (b-u)) K, Q*Z=0 ∧ Function.Injective Z.mulVec ∧
    ∀ T : Fin 3 → Fin b → Fin (b-u) → K,
      ∃ U : Fin b → Fin 3 → K, ∃ V : Fin b → Fin b → K,
      ∃ W : Fin b → Fin (b-u) → K, ∃ W' : Fin (b-h) → Fin (b-u) → K, ∀ i j k,
        T i j k=(∑ p, (U p i*(y p j*Z p k)+x p i*(V p j*Z p k)+x p i*(y p j*W p k))) +
          ∑ p, x' p i*(P p j*W' p k) := by
  classical
  intro x y x'
  obtain ⟨P,cut⟩ := exterior_rows L inject
  obtain ⟨Z,R,qZ,left⟩ := CriticalThreeQuotient.kernel_frame_finite (N:=Fin (b-u)) Q (by simp)
  have split (v : Fin (b-u) → K) : R.mulVec (Z.mulVec v)=v := by
    rw [Matrix.mulVec_mulVec,left,Matrix.one_mulVec]
  have frame : Function.Injective Z.mulVec := fun v w he =>
    (split v).symm.trans ((congrArg R.mulVec he).trans (split w))
  refine ⟨P,cut,Z,qZ,frame,HigherPencil.augmented_span_of_annihilator x y Z x' P ?_⟩
  intro H first second marked ext
  let F (i : Fin b) (aj : Fin 3 × Fin b) := ∑ k, Z i k*H aj.1 aj.2 k
  have diag (i : Fin b) (a : Fin 3) : F i (a,i)=0 := by
    simpa [F,y,Pi.single_apply,ite_mul,zero_mul] using first i a
  have markedH (j : Fin b) (k : Fin (b-u)) : (∑ a, x j a*H a j k)=0 := by
    simpa [y,Pi.single_apply,mul_ite,ite_mul,zero_mul] using marked j k
  have exteriorH (p : Fin (b-h)) (k : Fin (b-u)) : (∑ j, P p j*H 1 j k)=0 := by
    simpa [x',Fin.sum_univ_three,Matrix.cons_val_two] using ext p k
  have atSample (i j : Fin b) : (∑ a, x j a*F i (a,j))=0 := by
    change (∑ a, x j a*(∑ k, Z i k*H a j k))=0
    rw [swap_sums (x j) (Z i) (fun a k => H a j k)]
    simp [markedH]
  have atMark (i j : Fin b) : (∑ a, x i a*F i (a,j))=0 := by
    simpa only [F,Finset.mul_sum,mul_assoc] using second i j
  have exterior (i : Fin b) : P.mulVec (fun j => F i (1,j))=0 := by
    funext p
    change (∑ j, P p j*(∑ k, Z i k*H 1 j k))=0
    rw [swap_sums (P p) (Z i) (H 1)]
    simp [exteriorH]
  have coupled (q : Fin u) (a : Fin 3) (j : Fin b) : (∑ i, Q q i*F i (a,j))=0 := by
    have vanish (k : Fin (b-u)) : (∑ i, Q q i*Z i k)=0 := congrFun (congrFun qZ q) k
    calc
      _ = ∑ k, (∑ i, Q q i*Z i k)*H a j k := by
        simp only [F,Finset.mul_sum,Finset.sum_mul,mul_assoc]
        rw [Finset.sum_comm]
      _ = 0 := by simp [vanish]
  have zero := conic_normal_zero t distinct pole L inject P cut Q test F diag
    (fun i j => by simpa [x,Fin.sum_univ_three,Matrix.cons_val_two] using atSample i j)
    (fun i j => by simpa [x,Fin.sum_univ_three,Matrix.cons_val_two] using atMark i j) exterior coupled
  funext a j k
  apply congrFun (frame (a₁:=H a j) (a₂:=0) ?_) k
  rw [Matrix.mulVec_zero]
  funext i
  exact congrFun (congrFun zero i) (a,j)

/-- The grouped local witness used by the different-width block assembly. -/
lemma local_component {b h u : ℕ}
    (t : Fin b → ℂ) (distinct : Function.Injective t) (pole : ∀ i j, t i+t j≠0)
    (L : Matrix (Fin b) (Fin h) ℂ) (inject : Function.Injective L.mulVec)
    (Q : Matrix (Fin u) (Fin b) ℂ)
    (test : ∀ f : Fin b → Fin h → ℂ, (∀ i, L.mulVec (f i) i=0) →
      (∀ k l, (∑ i, Q k i*f i l)=0) →
      (∀ k j, (∑ i, Q k i*(L.mulVec (f i) j/(t i+t j)))=0) → f=0) :
    ∃ x : Fin b → Fin 3 → ℂ, ∃ y : Fin b → Fin b → ℂ, ∃ z : Fin b → Fin (b-u) → ℂ,
    ∃ x' : Fin (b-h) → Fin 3 → ℂ, ∃ y' : Fin (b-h) → Fin b → ℂ,
    ∀ T : Fin 3 → Fin b → Fin (b-u) → ℂ, ∃ U : Fin b → Fin 3 → ℂ, ∃ V : Fin b → Fin b → ℂ,
      ∃ W : Fin b → Fin (b-u) → ℂ, ∃ W' : Fin (b-h) → Fin (b-u) → ℂ, ∀ i j k,
        T i j k=(∑ p, (U p i*(y p j*z p k)+x p i*(V p j*z p k)+x p i*(y p j*W p k))) +
          ∑ p, x' p i*(y' p j*W' p k) := by
  obtain ⟨P,_,Z,_,_,span⟩ := fixed_component t distinct pole L inject Q test
  exact ⟨fun i => ![1,t i,(t i)^2], fun i => Pi.single i 1, Z, fun _ => ![0,1,0], P, span⟩

/-- The alternating geometric sum has the odd-power sum as its numerator. -/
theorem boundary_geometric {L : ℕ} (evenL : Even L) (x y : ℂ) :
    (x+y)*(∑ l : Fin (L+1), (-1 : ℂ)^l.val*x^(L-l.val)*y^l.val)=x^(L+1)+y^(L+1) := by
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => (-1 : ℂ)^l*x^(L-l)*y^l)]
  have terms : (∑ l ∈ Finset.range (L+1), (-1 : ℂ)^l*x^(L-l)*y^l) =
      ∑ l ∈ Finset.range (L+1), (-y)^l*x^(L-l) := by
    apply Finset.sum_congr rfl
    intro l _
    rw [show -y=(-1 : ℂ)*y by ring,mul_pow]
    ring
  rw [terms]
  simpa only [Nat.add_sub_cancel,evenL.add_one.neg_pow,sub_neg_eq_add] using
    (Commute.all (-y) x).mul_neg_geom_sum₂ (L+1)

/-- At distinct roots of unity of odd order the geometric matrix is twice
a Cauchy matrix, so every square restriction of the stated form is nonsingular. -/
theorem boundary_root_specialization {L u : ℕ} (evenL : Even L) (room : u≤L+1) :
    ∃ z : Fin u → ℂ, Function.Injective z ∧ (∀ i,z i^(L+1)=1) ∧
      (Matrix.of (fun i j : Fin u => ∑ l : Fin (L+1), (-1 : ℂ)^l.val*z i^(L-l.val)*z j^l.val)).det≠0 := by
  let key := (Fin.castLEEmb room).trans (ZMod.finEquiv (L+1)).toEquiv.toEmbedding
  let z (i : Fin u) := ZMod.stdAddChar (key i)
  have injective : Function.Injective z := ZMod.injective_stdAddChar.comp key.injective
  have unity (i : Fin u) : z i^(L+1)=1 := by
    change ZMod.stdAddChar (key i)^(L+1)=1
    rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,AddChar.map_zero_eq_one]
  have opposite (i j : Fin u) : z i≠ -z j := by
    intro eq
    have h := congrArg (fun t : ℂ => t^(L+1)) eq
    change z i^(L+1)=(-z j)^(L+1) at h
    rw [evenL.add_one.neg_pow,unity,unity] at h
    norm_num at h
  let G := Matrix.of (fun i j : Fin u => ∑ l : Fin (L+1), (-1 : ℂ)^l.val*z i^(L-l.val)*z j^l.val)
  have evalG (i j : Fin u) : G i j=2/(z i+z j) := by
    have nonzero : z i+z j≠0 := fun h => opposite i j (eq_neg_of_add_eq_zero_left h)
    apply (eq_div_iff nonzero).mpr
    rw [mul_comm]
    have e := boundary_geometric evenL (z i) (z j)
    rw [unity,unity] at e
    exact e.trans (by norm_num)
  have null (f : Fin u → ℂ) (zero : G.mulVec f=0) : f=0 := by
    apply CriticalHigher.CauchyPulses.cauchy_separates z (fun j => -z j) injective
      (neg_injective.comp injective) opposite le_rfl f
    intro i
    have eq := congrFun zero i
    change (∑ j,G i j*f j)=0 at eq
    have half : (∑ j,G i j*f j) = 2*(∑ j,f j/(z i-(-z j))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [evalG,sub_neg_eq_add]
      ring
    rw [half] at eq
    exact (mul_eq_zero.mp eq).resolve_left two_ne_zero
  have rank : Function.Injective G.mulVec := by
    intro f g eq
    apply sub_eq_zero.mp
    apply null
    rw [Matrix.mulVec_sub,eq,sub_self]
  exact ⟨z,injective,unity,((Matrix.isUnit_iff_isUnit_det G).mp (Matrix.mulVec_injective_iff_isUnit.mp rank)).ne_zero⟩

end CriticalConic

namespace CriticalConic

open MvPolynomial

/-- The determinant is also nonzero at some list of distinct, positive
integer nodes. Their positive powers are automatically distinct. -/
theorem boundary_positive_nodes {L u : ℕ} (evenL : Even L) (room : u≤L+1) :
    ∃ s : Fin u → ℕ, (∀ i,0<s i) ∧ Function.Injective s ∧
      (Matrix.of (fun i j : Fin u => ∑ l : Fin (L+1), (-1 : ℂ)^l.val*(s i : ℂ)^(L-l.val)*(s j : ℂ)^l.val)).det≠0 := by
  classical
  let R := MvPolynomial (Fin u) ℂ
  let M : Matrix (Fin u) (Fin u) R := Matrix.of (fun i j => ∑ l : Fin (L+1), (-1 : R)^l.val*X i^(L-l.val)*X j^l.val)
  have specialize (x : Fin u → ℂ) : eval x M.det =
      (Matrix.of (fun i j : Fin u => ∑ l : Fin (L+1), (-1 : ℂ)^l.val*x i^(L-l.val)*x j^l.val)).det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    congr 1
    ext i j
    change eval x (∑ l : Fin (L+1), (-1 : R)^l.val*X i^(L-l.val)*X j^l.val)=_
    simp only [map_sum,map_mul,map_pow,map_neg,map_one,eval_X,Matrix.of_apply]
  obtain ⟨z,_,_,det⟩ := boundary_root_specialization (u:=u) evenL room
  have nonzero : M.det≠0 := fun h => det (by rw [← specialize z,h,map_zero])
  let P := {a : Fin u × Fin u // a.1≠a.2}
  let V : R := ∏ a : P, (X a.val.1-X a.val.2)
  have differences : V≠0 := Finset.prod_ne_zero_iff.mpr fun a _ =>
    sub_ne_zero.mpr (fun h => a.property (MvPolynomial.X_injective h))
  let positive (n : ℕ) : ℂ := ((n+1 : ℕ) : ℂ)
  have inj : Function.Injective positive := by
    intro a b e
    have eq : a+1=b+1 := by exact_mod_cast (show ((a+1 : ℕ) : ℂ)=((b+1 : ℕ) : ℂ) from e)
    omega
  let S := fun _ : Fin u => Set.range positive
  have large (i : Fin u) : (S i).Infinite := Set.infinite_range_of_injective inj
  obtain ⟨x,inside,good⟩ : ∃ x ∈ Set.pi Set.univ S, eval x (M.det*V)≠0 := by
    by_contra! vanish
    exact (mul_ne_zero nonzero differences) (MvPolynomial.funext_set S large (fun x hx => by rw [vanish x hx,map_zero]))
  choose n hn using fun i => inside i (Set.mem_univ i)
  let s (i : Fin u) := n i+1
  have node (i : Fin u) : (s i : ℂ)=x i := hn i
  rw [map_mul] at good
  obtain ⟨rank,ds⟩ := mul_ne_zero_iff.mp good
  have sinj : Function.Injective s := by
    intro i j eq
    by_contra ne
    simp only [V,map_prod,map_sub,eval_X] at ds
    have sep := Finset.prod_ne_zero_iff.mp ds (⟨(i,j),ne⟩ : P) (Finset.mem_univ _)
    exact sep (sub_eq_zero.mpr ((node i).symm.trans ((congrArg (fun a : ℕ => (a : ℂ)) eq).trans (node j))))
  refine ⟨s,fun i => Nat.succ_pos _,sinj,?_⟩
  simpa only [node] using (specialize x ▸ rank)

theorem boundary_nodes {L u : ℕ} (positive : 0<L) (evenL : Even L) (room : u≤L+1) :
    ∃ x : Fin u → ℂ, (∀ i,x i≠0) ∧ Function.Injective (fun i => x i^L) ∧
      Function.Injective (fun i => x i^(L+1)) ∧
      (Matrix.of (fun i j : Fin u => ∑ l : Fin (L+1), (-1 : ℂ)^l.val*x i^(L-l.val)*x j^l.val)).det≠0 := by
  obtain ⟨s,nonzero,inj,det⟩ := boundary_positive_nodes evenL room
  have powers (n : ℕ) (hn : 0<n) : Function.Injective (fun i => (s i : ℂ)^n) := by
    intro i j eq
    apply inj
    apply Nat.pow_left_injective hn.ne'
    exact_mod_cast (show (s i : ℂ)^n=(s j : ℂ)^n from eq)
  exact ⟨fun i => (s i : ℂ),fun i => Nat.cast_ne_zero.mpr (nonzero i).ne',powers L positive,powers (L+1) (by omega),det⟩

end CriticalConic

namespace CriticalThreeConic

/-- A zero sum of the weights supplies the coefficient at index −1.
The two rectangular power matrices combine into the alternating kernel. -/
theorem moment_factorization {L u : ℕ} (x w : Fin u → ℂ) (zero : (∑ i,w i)=0) :
    let d (j : ℕ) := ∑ i,w i*x i^(j+1)
    let V := Matrix.vandermonde (fun i => x i^L)
    let W := Matrix.vandermonde (fun i => x i^(L+1))
    let K := Matrix.of (fun i j : Fin u => ∑ l : Fin (L+1),
      (-1:ℂ)^l.val*x i^(L-l.val)*x j^l.val)
    Matrix.of (fun s k : Fin u => ∑ l : Fin (L+1),
      (-1:ℂ)^l.val*d ((L+1)*k.val+l.val)*
        (if l.val<L*(s.val+1) then d (L*(s.val+1)-(l.val+1)) else 0)) =
      (V.transpose * Matrix.diagonal w) * K * (Matrix.diagonal (fun i => w i*x i) * W) := by
  classical
  intro d V W K
  let P := Matrix.of (fun (i : Fin u) (l : Fin (L+1)) => x i^(L-l.val))
  let Q := Matrix.of (fun (l : Fin (L+1)) (i : Fin u) => x i^l.val)
  let S := Matrix.diagonal (fun l : Fin (L+1) => (-1:ℂ)^l.val)
  let A := Matrix.of (fun (s : Fin u) (l : Fin (L+1)) =>
    if l.val<L*(s.val+1) then d (L*(s.val+1)-(l.val+1)) else 0)
  let B := Matrix.of (fun (l : Fin (L+1)) (k : Fin u) => d ((L+1)*k.val+l.val))
  have row (s : Fin u) (l : Fin (L+1)) :
      A s l=∑ i,w i*x i^(L*s.val+(L-l.val)) := by
    have hl := l.isLt
    change (if l.val<L*(s.val+1) then d (L*(s.val+1)-(l.val+1)) else 0)=_
    by_cases good : l.val<L*(s.val+1)
    · rw [if_pos good]
      change (∑ i,w i*x i^(L*(s.val+1)-(l.val+1)+1))=_
      have exp : L*(s.val+1)-(l.val+1)+1=L*s.val+(L-l.val) := by
        rw [Nat.mul_add,Nat.mul_one] at good ⊢
        omega
      rw [exp]
    · rw [if_neg good]
      have exp : L*s.val+(L-l.val)=0 := by rw [Nat.mul_add,Nat.mul_one] at good; omega
      simp [exp,zero]
  have left : A=(V.transpose * Matrix.diagonal w)*P := by
    ext s l
    rw [row,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_diagonal]
    change w i*x i^(L*s.val+(L-l.val))=(x i^L)^s.val*w i*x i^(L-l.val)
    rw [pow_add,pow_mul]
    ring
  have right : B=Q*(Matrix.diagonal (fun i => w i*x i) * W) := by
    ext l k
    rw [Matrix.mul_apply]
    change (∑ i,w i*x i^((L+1)*k.val+l.val+1))=_
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diagonal_mul]
    change w i*x i^((L+1)*k.val+l.val+1)=x i^l.val*((w i*x i)*(x i^(L+1))^k.val)
    rw [pow_succ,pow_add,pow_mul]
    ring
  have kernel : K=(P*S)*Q := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ l : Fin (L+1),(-1:ℂ)^l.val*x i^(L-l.val)*x j^l.val)=_
    apply Finset.sum_congr rfl
    intro l _
    rw [show S=Matrix.diagonal (fun l : Fin (L+1) => (-1:ℂ)^l.val) from rfl,Matrix.mul_diagonal]
    change (-1:ℂ)^l.val*x i^(L-l.val)*x j^l.val=x i^(L-l.val)*(-1:ℂ)^l.val*x j^l.val
    ring
  calc
    _ = (A*S)*B := by
      ext s k
      rw [Matrix.of_apply,Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro l _
      rw [show S=Matrix.diagonal (fun l : Fin (L+1) => (-1:ℂ)^l.val) from rfl,Matrix.mul_diagonal]
      change (-1:ℂ)^l.val*B l k*A s l=A s l*(-1:ℂ)^l.val*B l k
      ring
    _ = _ := by rw [left,right,kernel]; simp only [Matrix.mul_assoc]

/-- Both square Vandermonde determinants are nonzero at distinct power nodes. -/
theorem moment_det_of_nodes {L u : ℕ} (x w : Fin u → ℂ)
    (weights : ∀ i,w i≠0) (nonzero : ∀ i,x i≠0) (zero : (∑ i,w i)=0)
    (first : Function.Injective (fun i => x i^L)) (second : Function.Injective (fun i => x i^(L+1)))
    (kernel : (Matrix.of (fun i j : Fin u => ∑ l : Fin (L+1),
      (-1:ℂ)^l.val*x i^(L-l.val)*x j^l.val)).det≠0) :
    let d (j : ℕ) := ∑ i,w i*x i^(j+1)
    (Matrix.of (fun s k : Fin u => ∑ l : Fin (L+1),
      (-1:ℂ)^l.val*d ((L+1)*k.val+l.val)*
        (if l.val<L*(s.val+1) then d (L*(s.val+1)-(l.val+1)) else 0))).det≠0 := by
  intro d
  have fact := moment_factorization (L:=L) x w zero
  dsimp only at fact
  rw [fact]
  simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr first)
    (Finset.prod_ne_zero_iff.mpr (fun i _ => weights i))) kernel) (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr (fun i _ => mul_ne_zero (weights i) (nonzero i)))
    (Matrix.det_vandermonde_ne_zero_iff.mpr second))

private theorem zero_sum_weights {u : ℕ} (dim : 2≤u) :
    ∃ w : Fin u→ℂ, (∀ i,w i≠0) ∧ (∑ i,w i)=0 := by
  let j : Fin u := ⟨0,by omega⟩
  let w (i : Fin u) : ℂ := 1-(if i=j then (u:ℂ) else 0)
  refine ⟨w,?_,?_⟩
  · intro i
    by_cases hit : i=j
    · simp only [w,if_pos hit,sub_ne_zero]
      exact_mod_cast (show (1:ℕ)≠u by omega)
    · simp [w,hit]
  · simp [w,Finset.sum_sub_distrib]

/-- The moments only use coefficients up through L²−2. The second
index is used only on its nonnegative branch. -/
theorem moment_indices {L : ℕ} (four : 4≤L) (s k : Fin (L-1)) (l : Fin (L+1)) :
    (L+1)*k.val+l.val≤L^2-2 ∧ L*(s.val+1)-(l.val+1)≤L^2-2 := by
  have hl := l.isLt
  have kp : k.val+2≤L := by have := k.isLt; omega
  have sp : s.val+2≤L := by have := s.isLt; omega
  have first : (L+1)*k.val+l.val+2≤L^2 := by nlinarith only [hl,Nat.mul_le_mul_left (L+1) kp]
  have second : L*(s.val+1)+2≤L^2 := by nlinarith only [four,Nat.mul_le_mul_left L sp]
  omega

/-- Truncating a geometric coefficient sequence to the specified
degree keeps the determinant nonzero. -/
theorem bounded_moments_of_nodes {L : ℕ} (four : 4≤L) (x : Fin (L-1)→ℂ)
    (nonzero : ∀ i,x i≠0) (first : Function.Injective (fun i => x i^L))
    (second : Function.Injective (fun i => x i^(L+1)))
    (kernel : (Matrix.of (fun i j : Fin (L-1) => ∑ l : Fin (L+1),
      (-1:ℂ)^l.val*x i^(L-l.val)*x j^l.val)).det≠0) :
    ∃ d : ℕ→ℂ, (∀ j, L^2-2<j → d j=0) ∧
      (Matrix.of (fun s k : Fin (L-1) => ∑ l : Fin (L+1),
        (-1:ℂ)^l.val*d ((L+1)*k.val+l.val)*
          (if l.val<L*(s.val+1) then d (L*(s.val+1)-(l.val+1)) else 0))).det≠0 := by
  obtain ⟨w,weights,zero⟩ := zero_sum_weights (show 2≤L-1 by omega)
  let raw (j : ℕ) := ∑ i,w i*x i^(j+1)
  let d (j : ℕ) := if j≤L^2-2 then raw j else 0
  have det := moment_det_of_nodes (L:=L) x w weights nonzero zero first second kernel
  change (Matrix.of (fun s k : Fin (L-1) => ∑ l : Fin (L+1), (-1:ℂ)^l.val*raw ((L+1)*k.val+l.val)*
    (if l.val<L*(s.val+1) then raw (L*(s.val+1)-(l.val+1)) else 0))).det≠0 at det
  refine ⟨d,fun j above => if_neg (Nat.not_le_of_lt above),?_⟩
  convert det using 2
  ext s k
  simp only [Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro l _
  obtain ⟨a,b⟩ := moment_indices four s k l
  simp only [d,if_pos a,if_pos b]

/-- Finite coefficients witnessing the boundary moment determinant. -/
theorem moment_matrix_exists (L : ℕ) (four : 4≤L) (evenL : Even L) :
    ∃ d : ℕ→ℂ, (∀ j,L^2-2<j → d j=0) ∧
      (Matrix.of (fun s k : Fin (L-1) => ∑ l : Fin (L+1),
        (-1:ℂ)^l.val*d ((L+1)*k.val+l.val)*
          (if l.val<L*(s.val+1) then d (L*(s.val+1)-(l.val+1)) else 0))).det≠0 := by
  obtain ⟨x,hx,first,second,kernel⟩ := CriticalConic.boundary_nodes (L:=L) (u:=L-1)
    (by omega) evenL (by omega)
  exact bounded_moments_of_nodes four x hx first second kernel

end CriticalThreeConic

namespace CriticalHigher.ConicBoundary

/-- Scaling all variables of a homogeneous polynomial scales its value by
the corresponding power. -/
theorem homogeneous_scale {K σ : Type*} [CommSemiring K] {m : ℕ}
    {P : MvPolynomial σ K} (hom : P.IsHomogeneous m) (c : K) (x : σ → K) :
    MvPolynomial.eval (fun i => c*x i) P = c^m * MvPolynomial.eval x P := by
  classical
  change P.IsWeightedHomogeneous (1 : σ → ℕ) m at hom
  induction hom using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => simp only [map_add,hp,hq,mul_add]
  | monomial d r degree =>
    have deg : ∑ i ∈ d.support, d i = m := by
      change Finsupp.degree d = m
      rw [Finsupp.degree_eq_weight_one]
      exact degree
    rw [MvPolynomial.eval_monomial,MvPolynomial.eval_monomial]
    simp only [Finsupp.prod,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,deg]
    ac_rfl

/-- Any nonzero homogeneous coefficient test can be made nonzero on the
monic affine chart, including when its first known witness is outside that chart. -/
theorem homogeneous_monic_chart {K : Type*} [Field K] [Infinite K] {b m : ℕ}
    (P : MvPolynomial (Fin (b+1)) K) (hom : P.IsHomogeneous m) (nonzero : P ≠ 0) :
    ∃ d : Fin (b+1) → K, d (Fin.last b)=1 ∧ MvPolynomial.eval d P ≠ 0 := by
  classical
  have nonzeroProduct : P*MvPolynomial.X (Fin.last b) ≠ 0 := mul_ne_zero nonzero (MvPolynomial.X_ne_zero _)
  obtain ⟨x,hx⟩ : ∃ x : Fin (b+1) → K, MvPolynomial.eval x (P*MvPolynomial.X (Fin.last b)) ≠ 0 := by
    by_contra! vanishes
    exact nonzeroProduct (MvPolynomial.funext fun x => by rw [vanishes x,map_zero])
  rw [map_mul,MvPolynomial.eval_X] at hx
  obtain ⟨good,last⟩ := mul_ne_zero_iff.mp hx
  refine ⟨fun i => (x (Fin.last b))⁻¹*x i,inv_mul_cancel₀ last,?_⟩
  rw [homogeneous_scale hom]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero last)) good

/-- Every monic coefficient vector occurs as the coefficients of a product
of exactly b linear factors, counted with multiplicity. -/
theorem monic_root_parameters {K : Type*} [Field K] [IsAlgClosed K] {b : ℕ}
    (d : Fin (b+1) → K) (top : d (Fin.last b)=1) :
    ∃ t : Fin b → K, ∀ i : Fin (b+1),
      (∏ j, (Polynomial.X-Polynomial.C (t j))).coeff i.val = d i := by
  classical
  let p := Polynomial.ofFn (b+1) d
  have coeff (i : Fin (b+1)) : p.coeff i.val=d i := Polynomial.ofFn_coeff_eq_val_of_lt d i.isLt
  have highest : p.coeff b=1 := (coeff (Fin.last b)).trans top
  have upper : p.natDegree ≤ b := Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) d)
  have degree := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero upper (ne_of_eq_of_ne highest one_ne_zero)
  have monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one b upper highest
  have splits := IsAlgClosed.splits p
  let l := p.roots.toList
  have len : l.length=b := (Multiset.length_toList _).trans (splits.natDegree_eq_card_roots.symm.trans degree)
  let e : Fin b ≃ Fin l.length := finCongr len.symm
  let t : Fin b → K := fun i => l[(e i).val]
  have prod : (∏ i : Fin b, (Polynomial.X-Polynomial.C (t i))) = p := by
    calc
      _ = ∏ j : Fin l.length, (Polynomial.X-Polynomial.C l[j.val]) :=
        e.prod_comp (fun j : Fin l.length => Polynomial.X-Polynomial.C l[j.val])
      _ = (l.map fun z => Polynomial.X - Polynomial.C z).prod :=
        Fin.prod_univ_fun_getElem l (fun z : K => (Polynomial.X : Polynomial K)-Polynomial.C z)
      _ = (p.roots.map fun z => Polynomial.X - Polynomial.C z).prod := Multiset.prod_map_toList _ _
      _ = p := (splits.eq_prod_roots_of_monic monic).symm
  exact ⟨t,fun i => (congrArg (fun q : Polynomial K => q.coeff i.val) prod).trans (coeff i)⟩

/-- Vanishing at all distinct, strictly positive integral tuples would imply
vanishing on a product of infinite grids. -/
theorem disjoint_natural_grid {K : Type*} [Field K] [CharZero K] {b : ℕ}
    (Q : MvPolynomial (Fin b) K) (nonzero : Q≠0) :
    ∃ v : Fin b → ℕ, (∀ i, 0<v i) ∧ Function.Injective v ∧
      MvPolynomial.eval (fun i => (v i : K)) Q≠0 := by
  classical
  let code (p : Fin b × ℕ) := Encodable.encode p+1
  have code_inj : Function.Injective code := fun p q h => Encodable.encode_injective (Nat.succ.inj h)
  let box (i : Fin b) : Set K := Set.range fun n : ℕ => (code (i,n) : K)
  have infinite (i : Fin b) : (box i).Infinite := by
    apply Set.infinite_range_of_injective
    intro n m equal
    have he : code (i,n)=code (i,m) := Nat.cast_injective equal
    exact congrArg Prod.snd (code_inj he)
  obtain ⟨x,within,good⟩ : ∃ x : Fin b → K, x∈Set.pi Set.univ box ∧ MvPolynomial.eval x Q≠0 := by
    by_contra! vanishes
    exact nonzero (MvPolynomial.funext_set box infinite fun x hx => by rw [vanishes x hx,map_zero])
  choose n agree using fun i => within i (Set.mem_univ _)
  let v (i : Fin b) := code (i,n i)
  have cast : (fun i => (v i : K))=x := funext agree
  exact ⟨v,fun i => Nat.succ_pos _,fun i j he => congrArg Prod.fst (code_inj he),cast ▸ good⟩

/-- A coefficient test nonzero at one monic polynomial is also nonzero on
the coefficients of a polynomial with distinct strictly positive integral roots. -/
theorem integral_roots_of_monic {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {b : ℕ}
    (P : MvPolynomial (Fin (b+1)) K) (d : Fin (b+1) → K)
    (top : d (Fin.last b)=1) (good : MvPolynomial.eval d P≠0) :
    ∃ v : Fin b → ℕ, (∀ i, 0<v i) ∧ Function.Injective v ∧
      MvPolynomial.eval (fun i : Fin (b+1) =>
        (∏ j, (Polynomial.X-Polynomial.C (v j : K))).coeff i.val) P≠0 := by
  classical
  let S := MvPolynomial (Fin b) K
  let universal : Polynomial S := ∏ j : Fin b, (Polynomial.X-Polynomial.C (MvPolynomial.X j : S))
  let coordinates (i : Fin (b+1)) := universal.coeff i.val
  let Q := MvPolynomial.aeval coordinates P
  have specialize (x : Fin b → K) :
      MvPolynomial.eval x Q = MvPolynomial.eval (fun i : Fin (b+1) =>
        (∏ j, (Polynomial.X-Polynomial.C (x j))).coeff i.val) P := by
    have mapped : universal.map (MvPolynomial.eval x) = ∏ j, (Polynomial.X-Polynomial.C (x j)) := by
      simp [universal,Polynomial.map_prod]
    have eq (i : Fin (b+1)) : MvPolynomial.eval x (coordinates i) =
        (∏ j, (Polynomial.X-Polynomial.C (x j))).coeff i.val := by
      rw [←mapped,Polynomial.coeff_map]
    have twice : (MvPolynomial.aeval x).comp (MvPolynomial.aeval coordinates) =
        MvPolynomial.aeval (fun j => MvPolynomial.eval x (coordinates j)) := by
      ext j
      simp [MvPolynomial.aeval_eq_eval]
    exact (DFunLike.congr_fun twice P).trans (congrArg (fun v : Fin (b+1) → K => MvPolynomial.eval v P) (funext eq))
  obtain ⟨t,factor⟩ := monic_root_parameters d top
  have nonzero : Q≠0 := by
    intro zero
    have atRoots := specialize t
    rw [zero,map_zero,funext factor] at atRoots
    exact good atRoots.symm
  obtain ⟨v,positive,distinct,hit⟩ := disjoint_natural_grid Q nonzero
  exact ⟨v,positive,distinct,(specialize (fun i => (v i : K))).symm ▸ hit⟩

/-- The same integral tuple is nonzero, avoids opposite pairs, and has
distinct L-th powers for every positive L. -/
theorem good_roots_of_monic {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {b L : ℕ}
    (hL : 0<L) (P : MvPolynomial (Fin (b+1)) K) (d : Fin (b+1) → K)
    (top : d (Fin.last b)=1) (good : MvPolynomial.eval d P≠0) :
    ∃ t : Fin b → K, (∀ i, t i≠0) ∧ (∀ i j, t i+t j≠0) ∧ Function.Injective (fun i => t i^L) ∧
      MvPolynomial.eval (fun i : Fin (b+1) => (∏ j : Fin b, (Polynomial.X-Polynomial.C (t j))).coeff i.val) P≠0 := by
  obtain ⟨v,positive,unique,hit⟩ := integral_roots_of_monic P d top good
  refine ⟨fun i => (v i : K),fun i => Nat.cast_ne_zero.mpr (positive i).ne',?_,?_,hit⟩
  · intro i j
    rw [←Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (add_pos (positive i) (positive j)).ne'
  · intro i j eq
    change (v i : K)^L=(v j : K)^L at eq
    have he : v i^L=v j^L := by exact_mod_cast eq
    exact unique ((Nat.pow_left_inj hL.ne').mp he)

/-- Every nonzero homogeneous coefficient test admits distinct suitable
nodes, including the boundary chart of binary forms. -/
theorem good_roots_of_homogeneous {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {b m L : ℕ}
    (hL : 0<L) (P : MvPolynomial (Fin (b+1)) K) (hom : P.IsHomogeneous m) (nonzero : P≠0) :
    ∃ t : Fin b → K, (∀ i, t i≠0) ∧ (∀ i j, t i+t j≠0) ∧ Function.Injective (fun i => t i^L) ∧
      MvPolynomial.eval (fun i : Fin (b+1) => (∏ j : Fin b, (Polynomial.X-Polynomial.C (t j))).coeff i.val) P≠0 := by
  obtain ⟨d,top,good⟩ := homogeneous_monic_chart P hom nonzero
  exact good_roots_of_monic hL P d top good

end CriticalHigher.ConicBoundary

namespace CriticalConicBoundary

open Polynomial

private lemma block_sum {u L : ℕ} (v : ℕ→ℂ) :
    (∑ k : Fin u, ∑ l : Fin (L+1), v ((L+1)*k.val+l.val)) =
      ∑ j ∈ Finset.range (u*(L+1)), v j := by
  have reindex := (finProdFinEquiv : Fin u × Fin (L+1) ≃ Fin (u*(L+1))).sum_comp
    (fun j => v j.val)
  rw [Fintype.sum_prod_type] at reindex
  rw [←Fin.sum_univ_eq_sum_range]
  change (∑ k : Fin u, ∑ l : Fin (L+1), v (l.val+(L+1)*k.val))= _ at reindex
  simpa only [Nat.add_comm] using reindex

/-- The nodal polynomial supplies the one dependence between the b+1
ordinary moments in one row of the coefficient system. -/
private lemma nodal_relation {u L b : ℕ} (size : u*(L+1)=b+1) (t : Fin b→ℂ)
    (D : ℂ[X]) (deg : D.natDegree≤b) (roots : ∀ i,D.eval (t i)=0) (g : Fin b→ℂ) :
    (∑ k : Fin u, ∑ l : Fin (L+1),D.coeff ((L+1)*k.val+l.val)*
      (∑ i,t i^((L+1)*k.val+l.val)*g i))=0 := by
  rw [block_sum (u:=u) (L:=L) (fun n => D.coeff n * (∑ i,t i^n*g i)),size]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have ev := congrArg (fun p : ℂ[X] => p.eval (t i))
    (D.as_sum_range_C_mul_X_pow' (by omega : D.natDegree < b+1))
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] at ev
  simp_rw [←mul_assoc]
  rw [←Finset.sum_mul,←ev,roots,zero_mul]

/-- Coefficient comparisons from the conic packet reduce its physical
kernel to an (L−1)-square matrix. Once the common vector B vanishes,
the first b ordinary moments give an invertible Vandermonde system. -/
theorem zero_of_nodal_moments {L u b : ℕ} (size : u*(L+1)=b+1) (inside : u≤L)
    (t : Fin b→ℂ) (distinct : Function.Injective t)
    (D : ℂ[X]) (deg : D.natDegree≤b) (roots : ∀ i,D.eval (t i)=0)
    (g : Fin b→Fin L→ℂ) (B : Fin u→ℂ)
    (mom : ∀ (s : Fin L) (k : Fin u) (l : Fin (L+1)),
      (∑ i,t i^((L+1)*k.val+l.val)*g i s)=(-1:ℂ)^l.val*B k*
        (if l.val<L*(s.val+1) then D.coeff (L*(s.val+1)-(l.val+1)) else 0))
    (det : (Matrix.of (fun (s k : Fin u) => ∑ l : Fin (L+1),(-1:ℂ)^l.val*
      D.coeff ((L+1)*k.val+l.val)*
      (if l.val<L*(s.val+1) then D.coeff (L*(s.val+1)-(l.val+1)) else 0))).det≠0) :
    g=0 := by
  let M := Matrix.of (fun (s k : Fin u) => ∑ l : Fin (L+1),(-1:ℂ)^l.val*
      D.coeff ((L+1)*k.val+l.val)*
      (if l.val<L*(s.val+1) then D.coeff (L*(s.val+1)-(l.val+1)) else 0))
  have killed : M.mulVec B=0 := by
    funext s
    let j : Fin L := ⟨s.val,s.isLt.trans_le inside⟩
    have rel := nodal_relation size t D deg roots (fun i => g i j)
    change (∑ k,M s k*B k)=0
    calc
      _=∑ k : Fin u, ∑ l : Fin (L+1),D.coeff ((L+1)*k.val+l.val)*
            (∑ i,t i^((L+1)*k.val+l.val)*g i j) := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp [M]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro l _
        rw [mom]
        dsimp only [j]
        ring
      _=0 := rel
  have Bzero : B=0 := Matrix.eq_zero_of_mulVec_eq_zero det killed
  have column (s : Fin L) : (fun i => g i s)=0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero distinct
    intro j
    let k : Fin u := ⟨j.val/(L+1),(Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)⟩
    let l : Fin (L+1) := ⟨j.val%(L+1),Nat.mod_lt _ (by omega)⟩
    have ordinal : (L+1)*k.val+l.val=j.val := Nat.div_add_mod _ _
    have z := mom s k l
    rw [ordinal,Bzero] at z
    simpa only [mul_comm (g _ _),Pi.zero_apply,mul_zero,zero_mul] using z
  funext i s
  exact congrFun (column s) i

end CriticalConicBoundary

namespace CriticalConicBoundary

open MvPolynomial

/-- Model the determinant in the independent coefficients of the nodal
polynomial. Scaling those coefficients scales the determinant in degree 2u. -/
theorem moment_polynomial (L u b : ℕ) :
    let M (d : ℕ → ℂ) : Matrix (Fin u) (Fin u) ℂ :=
      Matrix.of (fun s k => ∑ l : Fin (L+1),(-1 : ℂ)^l.val*d ((L+1)*k.val+l.val)*
        (if l.val<L*(s.val+1) then d (L*(s.val+1)-(l.val+1)) else 0))
    ∃ P : MvPolynomial (Fin (b+1)) ℂ,
    P.IsHomogeneous (u*2) ∧ ∀ y : Fin (b+1)→ℂ,
    eval y P=(M (fun j => if h : j<b+1 then y ⟨j,h⟩ else 0)).det := by
  classical
  intro M
  let x (j : ℕ) : MvPolynomial (Fin (b+1)) ℂ := if h : j<b+1 then X ⟨j,h⟩ else 0
  let A : Matrix (Fin u) (Fin u) (MvPolynomial (Fin (b+1)) ℂ) := Matrix.of (fun s k =>
    ∑ l : Fin (L+1),C ((-1:ℂ)^l.val)*x ((L+1)*k.val+l.val)*
      (if l.val<L*(s.val+1) then x (L*(s.val+1)-(l.val+1)) else 0))
  have linear (j : ℕ) : (x j).IsHomogeneous 1 := by
    dsimp only [x]
    split
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _
  have quad (s k : Fin u) : (A s k).IsHomogeneous 2 := by
    dsimp only [A,Matrix.of_apply]
    apply IsHomogeneous.sum
    intro l _
    apply IsHomogeneous.mul (m:=1) (n:=1) ((linear _).C_mul _)
    split
    · exact linear _
    · exact isHomogeneous_zero _ _ _
  refine ⟨A.det,?_,?_⟩
  · rw [Matrix.det_apply']
    apply IsHomogeneous.sum
    intro σ _
    have prod := IsHomogeneous.prod (Finset.univ : Finset (Fin u)) (fun i => A (σ i) i)
      (fun _ => 2) (fun i _ => quad _ _)
    have card : (∑ _ : Fin u,2)=u*2 := by simp
    rw [card] at prod
    simpa only [map_intCast] using prod.C_mul (((Equiv.Perm.sign σ : ℤ) : ℂ))
  · intro y
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    congr 1
    ext s k
    simp only [Matrix.map_apply,A,Matrix.of_apply,M,map_sum,map_mul,eval_C]
    apply Finset.sum_congr rfl
    intro l _
    have hx (n : ℕ) : eval y (x n) = if h : n<b+1 then y ⟨n,h⟩ else 0 := by
      dsimp only [x]
      split <;> simp
    by_cases c : l.val<L*(s.val+1) <;> simp only [c,if_true,if_false,map_zero,hx]

end CriticalConicBoundary

namespace CriticalConicBoundary

open Polynomial

/-- Realize a nonzero coefficient determinant at the coefficients of the
actual nodal polynomial while keeping all its Cauchy denominators nonzero. -/
theorem physical_nodes {L : ℕ} (four : 4≤L) (evenL : Even L) :
    let b := L^2-2
    let M (d : ℕ → ℂ) : Matrix (Fin (L-1)) (Fin (L-1)) ℂ :=
      Matrix.of (fun s k => ∑ l : Fin (L+1),(-1 : ℂ)^l.val*d ((L+1)*k.val+l.val)*
        (if l.val<L*(s.val+1) then d (L*(s.val+1)-(l.val+1)) else 0))
    ∃ t : Fin b→ℂ, Function.Injective (fun i => t i^L) ∧ (∀ i j,t i+t j≠0) ∧
      (M (∏ i,(X-C (t i))).coeff).det≠0 := by
  intro b M
  obtain ⟨P,hom,ev⟩ := moment_polynomial L (L-1) b
  obtain ⟨d,support,det⟩ := CriticalThreeConic.moment_matrix_exists L four evenL
  have extend (d : ℕ→ℂ) (zero : ∀ j,b<j→d j=0) :
      (fun j => if h : j<b+1 then (fun i : Fin (b+1) => d i.val) ⟨j,h⟩ else 0)=d := by
    funext j
    split
    · rfl
    · exact (zero j (by omega)).symm
  have hit : MvPolynomial.eval (fun i : Fin (b+1) => d i.val) P ≠ 0 := by
    rw [ev,extend _ support]
    exact det
  have nz : P≠0 := fun eq => hit (by rw [eq,map_zero])
  obtain ⟨t,_,poles,diff,y⟩ := CriticalHigher.ConicBoundary.good_roots_of_homogeneous
    (by omega : 0<L) P hom nz
  let D : ℂ[X] := ∏ i,(X-C (t i))
  have deg : D.natDegree=b := by
    dsimp only [D]
    rw [natDegree_finsetProd_X_sub_C_eq_card,Finset.card_univ,Fintype.card_fin]
  rw [ev] at y
  change (M
    (fun j => if h : j<b+1 then (fun i : Fin (b+1) => D.coeff i.val) ⟨j,h⟩ else 0)).det≠0 at y
  rw [extend _ (fun j hj => coeff_eq_zero_of_natDegree_lt (deg.trans_lt hj))] at y
  exact ⟨t,diff,poles,y⟩

/-- Taking the first h rows gives a square Vandermonde matrix. -/
theorem powers_frame {b h L : ℕ} (room : h≤b) (t : Fin b→ℂ)
    (distinct : Function.Injective (fun i => t i^L)) :
    Function.Injective (Matrix.of (fun (i : Fin b) (j : Fin h) => t i^(L*j.val))).mulVec := by
  let a (i : Fin h) := t (Fin.castLE room i)^L
  have inj : Function.Injective a := by
    intro i j eq
    exact Fin.ext (congrArg (fun w : Fin b => w.val) (distinct eq))
  intro x y same
  have small : (Matrix.vandermonde a).mulVec x=(Matrix.vandermonde a).mulVec y := by
    funext i
    simpa only [Matrix.mulVec,dotProduct,Matrix.vandermonde_apply,a,←pow_mul,Matrix.of_apply]
      using congrFun same (Fin.castLE room i)
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_mulVec_eq_zero (Matrix.det_vandermonde_ne_zero_iff.mpr inj)
  rw [Matrix.mulVec_sub,small,sub_self]

end CriticalConicBoundary

namespace CriticalConic

open Polynomial

/-- Divide one diagonal-vanishing row polynomial by Z−a, retaining all
coefficient identities, including the lower and upper boundary terms. -/
theorem boundary_row_factor {K : Type*} [Field K] {L : ℕ} (hL : 0<L) (a : K)
    (f : Fin (L+1)→K) (vanish : (∑ j,a^j.val*f j)=0) :
    ∃ g : Fin L→K,
      (g=0 → f=0) ∧
      (∀ z : K,(∑ j,z^j.val*f j)=(z-a)*(∑ s,z^s.val*g s)) ∧
      let padded (n : ℕ) := if h : n<L then g ⟨n,h⟩ else 0
      ∀ j : Fin (L+1),f j=(if j.val=0 then 0 else padded (j.val-1))-a*padded j.val := by
  classical
  let P : K[X] := ∑ j : Fin (L+1),monomial j.val (f j)
  have coef (j : Fin (L+1)) : P.coeff j.val=f j := by
    simp only [P,finsetSum_coeff,coeff_monomial,Fin.val_inj]
    simp
  have peval (z : K) : P.eval z=∑ j,z^j.val*f j := by
    simp only [P,eval_finsetSum,eval_monomial,mul_comm]
  have pdeg : P.natDegree≤L := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_monomial_le _).trans (by have := j.isLt; omega)
  let G := P /ₘ (X-C a)
  have degg : G.natDegree<L := by
    change (P /ₘ (X-C a)).natDegree<L
    rw [natDegree_divByMonic P (monic_X_sub_C a),natDegree_X_sub_C]
    omega
  have factor : P=(X-C a)*G := by
    have id := modByMonic_add_div P (X-C a)
    rw [modByMonic_X_sub_C_eq_C_eval,peval,vanish,map_zero,zero_add] at id
    exact id.symm
  let g (s : Fin L) := G.coeff s.val
  let padded (n : ℕ) := if h : n<L then g ⟨n,h⟩ else 0
  have pad (n : ℕ) : padded n=G.coeff n := by
    by_cases h : n<L
    · simp [padded,h,g]
    · simp [padded,h,coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree<n)]
  have ge (z : K) : G.eval z=∑ s : Fin L,z^s.val*g s := by
    calc
      _ = (∑ j ∈ Finset.range L,C (G.coeff j)*X^j).eval z :=
        congrArg (eval z) (G.as_sum_range_C_mul_X_pow' degg)
      _ = _ := by
        rw [eval_finsetSum,← Fin.sum_univ_eq_sum_range]
        simp only [g,eval_mul,eval_C,eval_pow,eval_X,mul_comm]
  have formula (j : Fin (L+1)) :
      f j=(if j.val=0 then 0 else padded (j.val-1))-a*padded j.val := by
    rw [← coef j,factor,pad]
    by_cases zero : j.val=0
    · rw [zero]
      simp [sub_mul,pad]
    · rw [if_neg zero,pad]
      have rec' := coeff_X_sub_C_mul (p:=G) (r:=a) (a:=j.val-1)
      rwa [show j.val-1+1=j.val by omega] at rec'
  refine ⟨g,?_,?_,formula⟩
  · intro hz
    funext j
    have zero (n : ℕ) : padded n=0 := by simp [padded,hz]
    simpa only [zero,ite_self,mul_zero,sub_zero,Pi.zero_apply] using formula j
  · intro z
    rw [← peval,factor,eval_mul,eval_sub,eval_X,eval_C,ge]

/-- The even difference of powers divided by x+a has the indicated
alternating coefficients in the second node. -/
theorem boundary_geometric_sum {K : Type*} [Field K] {L : ℕ} (even : Even L)
    (a z : K) (plus : a+z≠0) :
    (z^L-a^L)/(a+z)=∑ l : Fin L,(-a)^l.val*z^(L-1-l.val) := by
  apply (div_eq_iff plus).mpr
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => (-a)^l*z^(L-1-l)) L]
  have eq := geom_sum₂_mul (-a) z L
  rw [even.neg_pow] at eq
  linear_combination eq

/-- The divided pole equations are the values at the physical nodes of
the polynomial whose coefficient slots are the signed weighted moments. -/
theorem boundary_tile_roots {K : Type*} [Field K] {L b : ℕ} (even : Even L)
    (t q : Fin b→K) (regular : ∀ i j,t i+t j≠0)
    (f : Fin b→Fin (L+1)→K) (g : Fin b→Fin L→K)
    (factor : ∀ i (x : K),(∑ j,x^j.val*f i j)=(x-t i^L)*(∑ s,x^s.val*g i s))
    (poles : ∀ j,(∑ i,q i*((∑ s,t j^(L*s.val)*f i s)/(t i+t j)))=0) :
    let c (s l : Fin L) := ∑ i,q i*(-t i)^l.val*g i s
    let P := ∑ s : Fin L,∑ l : Fin L,monomial (L*s.val+(L-1-l.val)) (c s l)
    ∀ j,P.eval (t j)=0 := by
  classical
  intro c P j
  let x := t j
  have row (i : Fin b) :
      (∑ s,x^(L*s.val)*f i s)/(t i+x)=
        (∑ s,x^(L*s.val)*g i s)*(∑ l : Fin L,(-t i)^l.val*x^(L-1-l.val)) := by
    have h := factor i (x^L)
    simp only [← pow_mul] at h
    rw [h,← boundary_geometric_sum even (t i) x (regular i j)]
    ring
  have commute3 (v : Fin L→Fin L→Fin b→K) :
      (∑ s,∑ l,∑ i,v s l i)=(∑ i,∑ s,∑ l,v s l i) := by
    calc
      _ = ∑ s,∑ i,∑ l,v s l i := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  change P.eval x=0
  simp only [P,c,eval_finsetSum,eval_monomial,pow_add,Finset.sum_mul]
  rw [commute3]
  calc
    _ = ∑ i,q i*((∑ s,x^(L*s.val)*g i s)*(∑ l : Fin L,(-t i)^l.val*x^(L-1-l.val))) := by
      simp only [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = ∑ i,q i*((∑ s,x^(L*s.val)*f i s)/(t i+x)) := by simp_rw [row]
    _ = 0 := poles j

/-- The blocks of length L are disjoint; reversing an index inside a
block preserves uniqueness of the associated monomial exponent. -/
theorem boundary_index_eq {L : ℕ} (positive : 0 < L) (u v s l : Fin L) :
    L*u.val+(L-1-v.val) = L*s.val+(L-1-l.val) ↔ u=s ∧ v=l := by
  have quotient (x y : Fin L) :
      (L*x.val+(L-1-y.val))/L=x.val := by
    rw [Nat.mul_add_div positive,Nat.div_eq_of_lt (by omega : L-1-y.val<L),Nat.add_zero]
  constructor
  · intro eq
    have blocks := congrArg (fun n : ℕ => n/L) eq
    simp only [quotient] at blocks
    have first := Fin.ext blocks
    subst u
    have reversed := Nat.add_left_cancel eq
    exact ⟨rfl,Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Read one of the L-by-L coefficients from the single encoded polynomial. -/
theorem boundary_monomial_coefficient {L : ℕ} (positive : 0 < L) (c : Fin L → Fin L → ℂ)
    (s l : Fin L) :
    (∑ u : Fin L, ∑ v : Fin L, Polynomial.monomial (L*u.val+(L-1-v.val)) (c u v)).coeff
        (L*s.val+(L-1-l.val)) = c s l := by
  classical
  simp only [finsetSum_coeff,coeff_monomial,boundary_index_eq positive]
  simp [ite_and,Finset.sum_ite_irrel]

/-- The unique would-be term of degree L²−1 is zero, leaving a polynomial
of degree at most the number b=L²−2 of distinct interpolation nodes. -/
theorem boundary_polynomial_degree {L b : ℕ} (positive : 0 < L) (hb : b=L^2-2)
    (c : Fin L → Fin L → ℂ)
    (top : ∀ s l : Fin L, s.val+1=L → l.val=0 → c s l=0) :
    (∑ s : Fin L, ∑ l : Fin L, Polynomial.monomial (L*s.val+(L-1-l.val)) (c s l)).natDegree ≤ b := by
  classical
  apply natDegree_sum_le_of_forall_le
  intro s _
  apply natDegree_sum_le_of_forall_le
  intro l _
  by_cases small : L*s.val+(L-1-l.val) ≤ b
  · exact (natDegree_monomial_le (c s l)).trans small
  have block : L*s.val+(L-1-l.val)+l.val+1=L*(s.val+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have last : s.val+1=L := by
    by_contra h
    have lt : s.val+1<L := by omega
    have upper := Nat.mul_lt_mul_of_pos_left lt positive
    rw [←block,←pow_two] at upper
    omega
  have high : L*s.val+(L-1-l.val)+l.val+1=L^2 := by rw [block,last,pow_two]
  have zero : l.val=0 := by omega
  rw [top s l last zero]
  simp

/-- Vanishing at all b nodes determines every coefficient up to the
single common multiple of the monic polynomial with these roots. -/
theorem boundary_polynomial_readout {L b : ℕ} (hL : 4 ≤ L) (hb : b=L^2-2)
    (t : Fin b → ℂ) (distinct : Function.Injective t) (c : Fin L → Fin L → ℂ)
    (top : ∀ s l : Fin L, s.val+1=L → l.val=0 → c s l=0) :
    let P := ∑ s : Fin L, ∑ l : Fin L, Polynomial.monomial (L*s.val+(L-1-l.val)) (c s l)
    (∀ i, P.eval (t i)=0) → ∃ B : ℂ, ∀ s l, c s l =
      B*(∏ i, (Polynomial.X-Polynomial.C (t i))).coeff (L*s.val+(L-1-l.val)) := by
  classical
  intro P vanish
  let D : Polynomial ℂ := ∏ i, (X-C (t i))
  have degree : P.natDegree ≤ b := boundary_polynomial_degree (by omega) hb c top
  have divisor : D ∣ P :=
    Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C distinct)
      (fun i => dvd_iff_isRoot.mpr (vanish i))
  have factor : P = C P.leadingCoeff * D := by
    apply eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C t _) divisor
    simpa [D] using degree
  refine ⟨P.leadingCoeff,?_⟩
  intro s l
  have atCoeff := congrArg (fun p : Polynomial ℂ => p.coeff (L*s.val+(L-1-l.val))) factor
  calc
    c s l = P.coeff (L*s.val+(L-1-l.val)) :=
      (boundary_monomial_coefficient (by omega) c s l).symm
    _ = _ := by simpa only [coeff_C_mul] using atCoeff

/-- The three conic tangent equations give the signed coefficient moments
of one common multiple of the node polynomial for each right row. The last
moment in each block follows from the unweighted column equations. -/
theorem sharp_boundary_interpolation (L : ℕ) (hL : 4≤L) (even : Even L) :
    let b := L^2-2
    let u := L-1
    ∀ t : Fin b→ℂ,Function.Injective t → (∀ i j,t i+t j≠0) →
    let M : Matrix (Fin b) (Fin (L+1)) ℂ := fun j s => t j^(L*s.val)
    let Q : Matrix (Fin u) (Fin b) ℂ := fun k i => t i^((L+1)*k.val)
    let D := ∏ i : Fin b,(X-C (t i))
    ∀ f : Fin b→Fin (L+1)→ℂ,(∀ i,M.mulVec (f i) i=0) →
      (∀ k j,(∑ i,Q k i*f i j)=0) →
      (∀ k j,(∑ i,Q k i*(M.mulVec (f i) j/(t i+t j)))=0) →
      ∃ g : Fin b→Fin L→ℂ,∃ B : Fin u→ℂ,(g=0 → f=0) ∧
        ∀ s : Fin L,∀ k : Fin u,∀ l : Fin (L+1),
          (∑ i,t i^((L+1)*k.val+l.val)*g i s)=(-1:ℂ)^l.val*B k*
            (if l.val<L*(s.val+1) then D.coeff (L*(s.val+1)-(l.val+1)) else 0) := by
  classical
  intro b u t distinct regular M Q D f diag mass poles
  have root (i : Fin b) : (∑ j,(t i^L)^j.val*f i j)=0 := by
    simp only [← pow_mul]
    exact diag i
  choose g kill factor rows using fun i => boundary_row_factor (by omega : 0<L) (t i^L) (f i) (root i)
  let pad (i : Fin b) (n : ℕ) := if h : n<L then g i ⟨n,h⟩ else 0
  have padAt (i : Fin b) (s : Fin L) : pad i s.val=g i s := by simp [pad,s.isLt]
  have padEnd (i : Fin b) : pad i L=0 := by simp [pad]
  have coeffRow (i : Fin b) (j : Fin (L+1)) :
      f i j=(if j.val=0 then 0 else pad i (j.val-1))-t i^L*pad i j.val := rows i j
  have topRow (s : Fin L) (hs : s.val+1=L) (i : Fin b) : f i (Fin.last L)=g i s := by
    have ce := coeffRow i (Fin.last L)
    simpa only [Fin.val_last,if_neg (by omega : L≠0),show L-1=s.val by omega,
      padAt,padEnd,mul_zero,sub_zero] using ce
  let tile (k : Fin u) (s l : Fin L) := ∑ i,Q k i*(-t i)^l.val*g i s
  have crest (k : Fin u) (s l : Fin L) (hs : s.val+1=L) (hl : l.val=0) : tile k s l=0 := by
    have z := mass k (Fin.last L)
    simpa only [tile,hl,pow_zero,mul_one,topRow s hs] using z
  have vanish (k : Fin u) := boundary_tile_roots even t (Q k) regular f g factor (fun j => poles k j)
  choose B lookup using fun k : Fin u =>
    boundary_polynomial_readout hL (show b=L^2-2 from rfl) t distinct (tile k) (crest k) (vanish k)
  let moment (k : Fin u) (s : Fin L) (l : ℕ) := ∑ i,t i^((L+1)*k.val+l)*g i s
  have signed (k : Fin u) (s l : Fin L) :
      moment k s l.val=(-1:ℂ)^l.val*B k*D.coeff (L*s.val+(L-1-l.val)) := by
    have untwist : (-1:ℂ)^l.val*tile k s l=moment k s l.val := by
      dsimp only [tile,moment]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have sq : (-1:ℂ)^l.val*(-1:ℂ)^l.val=1 := by rw [← mul_pow]; simp
      rw [show -t i=(-1:ℂ)*t i by ring,mul_pow,pow_add]
      change (-1:ℂ)^l.val*((t i^((L+1)*k.val))*((-1)^l.val*t i^l.val)*g i s)=_
      linear_combination (t i^((L+1)*k.val)*t i^l.val*g i s)*sq
    calc
      _ = (-1:ℂ)^l.val*tile k s l := untwist.symm
      _ = _ := by rw [lookup]; ring
  have lag (k : Fin u) (s : Fin L) :
      moment k s L=∑ i,Q k i*(if s.val=0 then 0 else pad i (s.val-1)) := by
    calc
      _ = (∑ i,Q k i*(if s.val=0 then 0 else pad i (s.val-1))) -
          (∑ i,Q k i*f i s.castSucc) := by
        change (∑ i,t i^((L+1)*k.val+L)*g i s)=_
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [coeffRow i s.castSucc,Fin.val_castSucc,padAt,pow_add]
        dsimp only [Q]
        ring
      _ = _ := by rw [mass,sub_zero]
  refine ⟨g,B,fun hz => funext fun i => kill i (congrFun hz i),?_⟩
  intro s k l
  change moment k s l.val=_
  by_cases low : l.val<L
  · let ell : Fin L := ⟨l.val,low⟩
    have index : L*s.val+(L-1-l.val)=L*(s.val+1)-(l.val+1) := by
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have guard : l.val<L*(s.val+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    have h := signed k s ell
    change moment k s l.val=(-1:ℂ)^l.val*B k*D.coeff (L*s.val+(L-1-l.val)) at h
    simpa only [if_pos guard,index] using h
  · have endval : l.val=L := by have := l.isLt; omega
    rw [endval,even.neg_one_pow,one_mul,lag]
    by_cases zero : s.val=0
    · simp [zero]
    · let prev : Fin L := ⟨s.val-1,by have := s.isLt; omega⟩
      have pprev : prev.val+1=s.val := by dsimp [prev]; omega
      have index : L*prev.val+(L-1)=L*(s.val+1)-(L+1) := by
        have hmul := congrArg (L*·) pprev
        change L*(prev.val+1)=L*s.val at hmul
        rw [Nat.mul_add,Nat.mul_one] at hmul ⊢
        omega
      have guard : L<L*(s.val+1) := by
        simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1<s.val+1 by omega) (by omega : 0<L)
      rw [if_pos guard]
      simp only [if_neg zero]
      change (∑ i,Q k i*pad i prev.val)=_
      simp_rw [padAt]
      let z : Fin L := ⟨0,by omega⟩
      have row0 := signed k prev z
      simpa only [moment,Q,z,pow_zero,one_mul,Nat.add_zero,Nat.sub_zero,index] using row0

end CriticalConic

namespace CriticalConicBoundary

open Arxiv.«0805.3777» Polynomial

/-- Every odd level h≥5 attains its predicted generic rank at the
sharp boundary b=h(h−2)−1. This is the first middle width not covered
by the independent private-pair construction. -/
theorem odd_boundary_rank (h : ℕ) (five : 5≤h) (odd : Odd h) :
    let b := h*(h-2)-1
    let r := 2*b-h
    IsGenericRank [3,b,r-(2*h-5)] r := by
  obtain ⟨k,rfl⟩ := odd
  let L := 2*k
  have four : 4≤L := by dsimp [L]; omega
  have evenL : Even L := ⟨k,by dsimp [L]; omega⟩
  let b := L^2-2
  have tile : (L+1)*(L+1-2)-1=b := by
    have inc := congrArg (fun n : ℕ => (L+1)*n) (show (L+1-2)+1=L by omega)
    have e : (L+1)*(L+1-2)+1=L^2 := by nlinarith only [inc]
    dsimp only [b]
    omega
  have blocks : (L-1)*(L+1)=b+1 := by
    have inc := congrArg (fun n : ℕ => n*(L+1)) (Nat.sub_add_cancel (by omega : 1≤L))
    have e : (L-1)*(L+1)+1=L^2 := by nlinarith only [inc]
    have sq : 2≤L^2 := by nlinarith only [Nat.mul_le_mul_left L four,four]
    dsimp only [b]
    omega
  have room : L+1≤b := by
    have sq : 4*L≤L^2 := by nlinarith only [Nat.mul_le_mul_left L four]
    dsimp only [b]
    omega
  apply CriticalConic.boundary_rank_of_local (2*k+1) five
  rw [show (2*k+1)*(2*k+1-2)-1=b from tile,show 2*k+1-2=L-1 by dsimp [L]; omega]
  obtain ⟨t,powers,poles,det⟩ := physical_nodes four evenL
  have distinct : Function.Injective t := by
    intro i j same
    exact powers (congrArg (fun z : ℂ => z^L) same)
  let M : Matrix (Fin b) (Fin (L+1)) ℂ := fun i j => t i^(L*j.val)
  let Q : Matrix (Fin (L-1)) (Fin b) ℂ := fun j i => t i^((L+1)*j.val)
  apply CriticalConic.local_component t distinct poles M (powers_frame room t powers) Q
  intro f diag mass pole
  obtain ⟨g,B,recovers,mom⟩ := CriticalConic.sharp_boundary_interpolation L four evenL
    t distinct poles f diag mass pole
  let D : ℂ[X] := ∏ i,(X-C (t i))
  have degree : D.natDegree=b := by
    dsimp only [D]
    rw [natDegree_finsetProd_X_sub_C_eq_card,Finset.card_univ,Fintype.card_fin]
  have zero (i : Fin b) : D.eval (t i)=0 := by
    simp only [D,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  exact recovers (zero_of_nodal_moments blocks (Nat.sub_le _ _) t distinct D degree.le zero g B mom det)

theorem boundary_h7 : IsGenericRank [3,34,52] 61 := odd_boundary_rank 7 (by decide) (by decide)

theorem boundary_h9 : IsGenericRank [3,62,102] 115 := odd_boundary_rank 9 (by decide) (by decide)

end CriticalConicBoundary

namespace ComponentFrontier

open Arxiv.«0805.3777»

/-- On the first width below the quadratic threshold, the parent's clipped
endpoint agrees exactly with the width used by the conic construction. -/
theorem clipped_preceding_endpoint {b h : ℕ} (large : 5 ≤ h) (edge : b+1=h*(h-2)) :
    let r := 2*b-h
    min (2*(b-1)) (r*(b+1)/(b+h))=r-(2*h-5) := by
  intro r
  let d := h-3
  have hd : 2 ≤ d := by dsimp only [d]; omega
  have hh : d+3=h := by dsimp only [d]; omega
  have preceding := CriticalThreeCubic.preceding_endpoint d hd
  dsimp only at preceding
  rw [hh] at preceding
  have bsize : h*d+(d+2)=b := by omega
  rw [bsize] at preceding
  have quotient : r-(2*d+1)=r*(b+1)/(b+h) := preceding.2.2.1
  have qsize : 2*d+1=2*h-5 := by dsimp only [d]; omega
  rw [qsize] at quotient
  rw [←quotient]
  apply Nat.min_eq_right
  dsimp only [r]
  omega

/-- The full odd sharp-boundary family at the exact clipped endpoint of the
registered R3.H2 problem. -/
theorem odd_rank_at_clipped_boundary {b h : ℕ} (large : 5 ≤ h)
    (parity : Odd h) (edge : b+1=h*(h-2)) :
    let r := 2*b-h
    let n := min (2*(b-1)) (r*(b+1)/(b+h))
    IsGenericRank [3,b,n] r := by
  intro r n
  have size : h*(h-2)-1=b := by omega
  have hit := CriticalConicBoundary.odd_boundary_rank h large parity
  dsimp only at hit
  rw [size] at hit
  have same : n=r-(2*h-5) := clipped_preceding_endpoint large edge
  rw [same]
  exact hit

end ComponentFrontier

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H2_R1
open Arxiv.«0805.3777»

/-- Four exceptional formats close the small levels of the uniform construction. -/
def H1 : Prop :=
  IsGenericRank [3,14,18] 23 ∧ IsGenericRank [3,24,37] 43 ∧
  IsGenericRank [3,16,20] 26 ∧ IsGenericRank [3,23,33] 40

/-- The top remaining middle width on the even rank levels from eight upwards. All odd levels on this sharp boundary have the predicted rank from the conic construction. -/
def H2 : Prop :=
  ∀ b h : ℕ, 7≤h → Even h → 2*h≤b → b%h≠0 → b+1=h*(h-2) →
    let r := 2*b-h
    let n := min (2*(b-1)) (r*(b+1)/(b+h))
    b<n → n≠b+2 → 3*b*n ⌈/⌉ (b+n+1)=r →
    let pencil (x y z : ℕ) := ∃ k m : ℕ, z=2*k ∧ k*m≤r ∧ 2≤ m ∧ m≤x ∧
      m≤y ∧ m≤r ∧ 2*(x*y-r)≤ m*(x+y-2)
    ¬(pencil 3 b n ∨ pencil b n 3 ∨ pencil 3 n b) →
    ¬(n≤r ∧ r+1≤(r-n+2)*(b/h)+(r-n)) →
    ¬(∃ C : ℕ, ∃ u M : Fin C→ℕ, (∑ c,u c)=r-n ∧ (∑ c,M c)=r ∧
        ∀ c, u c≤M c ∧ M c≤r ∧ M c≤u c*(b/h+1)+2*(b/h)-1 ∧
          (h-1)*M c≤u c*(b+h) ∧ (h-b%h-1)*M c≤u c*(h-b%h)*(b/h+1)) →
    IsGenericRank [3,b,n] r

/-- The strict interior of the same remaining range. -/
def H3 : Prop :=
  ∀ b h : ℕ, 7≤h → 2*h≤b → b%h≠0 → b+1<h*(h-2) →
    let r := 2*b-h
    let n := min (2*(b-1)) (r*(b+1)/(b+h))
    b<n → n≠b+2 → 3*b*n ⌈/⌉ (b+n+1)=r →
    let pencil (x y z : ℕ) := ∃ k m : ℕ, z=2*k ∧ k*m≤r ∧ 2≤ m ∧ m≤x ∧
      m≤y ∧ m≤r ∧ 2*(x*y-r)≤ m*(x+y-2)
    ¬(pencil 3 b n ∨ pencil b n 3 ∨ pencil 3 n b) →
    ¬(n≤r ∧ r+1≤(r-n+2)*(b/h)+(r-n)) →
    ¬(∃ C : ℕ, ∃ u M : Fin C→ℕ, (∑ c,u c)=r-n ∧ (∑ c,M c)=r ∧
        ∀ c, u c≤M c ∧ M c≤r ∧ M c≤u c*(b/h+1)+2*(b/h)-1 ∧
          (h-1)*M c≤u c*(b+h) ∧ (h-b%h-1)*M c≤u c*(h-b%h)*(b/h+1)) →
    IsGenericRank [3,b,n] r

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H2_R1

namespace ComponentFrontier
open Arxiv.«0805.3777»

private theorem five_partition {b n C : ℕ} (u M : Fin C → ℕ)
    (ok : let r := 2*b-5
          10≤b ∧ b≤n ∧ n≤r ∧ 3*b*n ⌈/⌉ (b+n+1)=r ∧ (∑ i,u i)=r-n ∧ (∑ i,M i)=r ∧
          ∀ i, u i≤M i ∧ M i≤r ∧ M i≤u i*(b/5+1)+2*(b/5)-1 ∧
            4*M i≤u i*(b+5) ∧ (5-b%5-1)*M i≤u i*(5-b%5)*(b/5+1)) :
    IsGenericRank [3,b,n] (2*b-5) := by
  obtain ⟨width,ord,nr,count,rows,marks,localFit⟩ := ok
  exact CriticalThreeComponents.rank_of_partition (h:=5) (by decide) (by omega) ord nr (by omega) width
    count u M rows marks localFit

/-- Below the width threshold on level five there are only five possible
maxima. Four follow from explicit component partitions. -/
theorem fifth_below (seed : IsGenericRank [3,14,18] 23) (b : ℕ) (width : 10≤b) (small : b<15) :
    let r := 2*b-5
    IsGenericRank [3,b,min (2*(b-1)) (r*(b+1)/(b+5))] r := by
  interval_cases b
  · exact five_partition (b:=10) (n:=11) (C:=1) ![4] ![15] (by decide)
  · exact five_partition (b:=11) (n:=12) (C:=2) ![3,2] ![10,7] (by decide)
  · exact five_partition (b:=12) (n:=14) (C:=2) ![3,2] ![12,7] (by decide)
  · exact five_partition (b:=13) (n:=16) (C:=3) ![2,2,1] ![9,8,4] (by decide)
  · exact seed

theorem narrow_bounds {b h : ℕ} (large : 7≤h) (narrow : b<h*(h-2)) :
    b<h^2 ∧ b<3*h*(h-1)-h+1 := by
  have m := Nat.mul_le_mul_left h (show h-2≤h by omega)
  have p := Nat.mul_le_mul_left h (show h-2≤h-1 by omega)
  have t : h≤h*(h-1) := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left h (show 1≤h-1 by omega)
  rw [show h^2=h*h by ring,show 3*h*(h-1)=3*(h*(h-1)) by ring]
  omega

/-- A finite arithmetic test confirms individual membership in the exact
frozen parent, including its three-axis pencil exclusion. -/
theorem seed_from_parent (parent : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3.H2) (b h : ℕ) :
    let r := 2*b-h
    let n := min (2*(b-1)) (r*(b+1)/(b+h))
    let test (v w : ℕ) := w%2=0 ∧
      ((w/2)*2≤r ∧ 2≤v ∧ 2≤r ∧ 2*(3*v-r)≤2*(3+v-2) ∨
       (w/2)*3≤r ∧ 3≤v ∧ 3≤r ∧ 2*(3*v-r)≤3*(3+v-2))
    (3≤b ∧ 3≤h ∧ 2*h≤b ∧ ¬h∣b ∧ b<3*h*(h-1)-h+1 ∧ b<n ∧ n≠b+2 ∧
      3*b*n ⌈/⌉ (b+n+1)=r ∧ (b<h^2 ∨ n=2*b-3*h+3 ∨ n=2*b-3*h+4) ∧
      ¬(test b n ∨ test n b) ∧ ¬(n≤r ∧ r+1≤(r-n+2)*(b/h)+(r-n))) →
      IsGenericRank [3,b,n] r := by
  intro r n test feasible
  obtain ⟨hb,hh,width,nd,cut,ord,gap,count,size,screen,cauchy⟩ := feasible
  exact parent b h hb hh width nd cut ord gap count size
    (fun p => screen ((R3EndpointFinite.pencil_three_iff b n r).mp p)) cauchy

end ComponentFrontier

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H2_R1
open Arxiv.«0805.3777» ComponentFrontier

theorem seeds_of_parent (parent : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3.H2) : H1 :=
  ⟨seed_from_parent parent 14 5 (by decide),seed_from_parent parent 24 5 (by decide),
   seed_from_parent parent 16 6 (by decide),seed_from_parent parent 23 6 (by decide)⟩

theorem boundary_of_parent (parent : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3.H2) : H2 := by
  intro b h hh even width rem border r n ord gap count pencil screen cauchy _
  obtain ⟨small,cut⟩ := narrow_bounds hh (show b<h*(h-2) by omega)
  exact parent b h (by omega) (by omega) width (fun d => rem (Nat.mod_eq_zero_of_dvd d)) cut
    ord gap count (.inl small) screen cauchy

theorem interior_of_parent (parent : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3.H2) : H3 := by
  intro b h hh width rem inside r n ord gap count pencil screen cauchy _
  obtain ⟨small,cut⟩ := narrow_bounds hh (show b<h*(h-2) by omega)
  exact parent b h (by omega) (by omega) width (fun d => rem (Nat.mod_eq_zero_of_dvd d)) cut
    ord gap count (.inl small) screen cauchy

/-- The wide family, all levels through six and every feasible component
partition are discharged before invoking either of the two remaining families. -/
theorem main : H1 → H2 → H3 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3.H2 := by
  intro seeds border interior b h hb hh width nd cutoff r n ord gap count shape pencil screen cauchy
  have level : r+h=2*b := Nat.sub_add_cancel (by omega : h≤2*b)
  by_cases wide : h*(h-2)≤b
  · by_cases special : h=5 ∧ b=24 ∧ n=37
    · obtain ⟨eh,eb,en⟩ := special
      rw [eb,en,show r=43 by omega]
      exact seeds.2.1
    · exact CriticalThreeComponents.rank_above_threshold (by omega) ord.le width wide level count special
  by_cases five : h=5
  · subst h
    exact fifth_below seeds.1 b width (by norm_num at wide;omega)
  by_cases six : h=6
  · subst h
    exact CriticalThreeComponents.sixth_rank_of_two_seeds seeds.2.2.1 seeds.2.2.2 hb ord.le (by omega) count
  have high : 7≤h := by
    by_contra! lower
    interval_cases h <;> norm_num at wide width <;> omega
  have rem : b%h≠0 := fun z => nd (Nat.dvd_of_mod_eq_zero z)
  by_cases part : ∃ C : ℕ, ∃ u M : Fin C→ℕ, (∑ c,u c)=r-n ∧ (∑ c,M c)=r ∧
        ∀ c, u c≤M c ∧ M c≤r ∧ M c≤u c*(b/h+1)+2*(b/h)-1 ∧
          (h-1)*M c≤u c*(b+h) ∧ (h-b%h-1)*M c≤u c*(h-b%h)*(b/h+1)
  · obtain ⟨C,u,M,rows,marks,each⟩ := part
    exact CriticalThreeComponents.rank_of_partition (by omega) hb ord.le
      (CriticalThreeComponents.component_length_bound (h:=h) (by omega) level count).2
      level width count u M rows marks each
  · by_cases edge : b+1=h*(h-2)
    · rcases Nat.even_or_odd h with even|odd
      · exact border b h high even width rem edge ord gap count screen cauchy part
      · exact ComponentFrontier.odd_rank_at_clipped_boundary (by omega) odd edge
    · exact interior b h high width rem (by omega) ord gap count screen cauchy part

theorem equivalent : H1 ∧ H2 ∧ H3 ↔ OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3.H2 :=
  ⟨fun h => main h.1 h.2.1 h.2.2,fun p => ⟨seeds_of_parent p,boundary_of_parent p,interior_of_parent p⟩⟩

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H2_R1
