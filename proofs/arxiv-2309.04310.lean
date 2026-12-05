import OMAStatements.S_arxiv_2309_04310
import Mathlib

namespace OMA.S_arxiv_2309_04310

private lemma unary_comp_congr {A : Type} {ops : Operations A} {p : A → A}
    (hp : UnaryPolynomial ops p) (c : Congruence ops) {x y : A} (hxy : c.eqv.r x y) :
    c.eqv.r (p x) (p y) := by
  induction hp with
  | seed hf =>
    rcases Set.mem_singleton_iff.mp hf with rfl
    exact hxy
  | constant a =>
    exact c.eqv.refl a
  | apply ho f _ ih =>
    exact c.compatible ho (fun i => f i x) (fun i => f i y) ih

private lemma generated_restrict {A : Type} {ops : Operations A} {S : Set A} {p : A → A}
    (hp : UnaryPolynomial ops p) :
    Generated ops ({Subtype.val} : Set (S → A)) (fun a => p a.val) := by
  induction hp with
  | seed hf =>
    rcases Set.mem_singleton_iff.mp hf with rfl
    exact Generated.seed (Set.mem_singleton _)
  | constant a =>
    exact Generated.constant a
  | apply ho f _ ih =>
    exact Generated.apply ho (fun i (a : S) => f i a.val) ih

private lemma generated_lift {A : Type} {ops : Operations A} {S : Set A} {g : S → A}
    (hg : Generated ops ({Subtype.val} : Set (S → A)) g) :
    ∃ p : A → A, UnaryPolynomial ops p ∧ ∀ a : S, p a.val = g a := by
  induction hg with
  | seed hf =>
    rcases Set.mem_singleton_iff.mp hf with rfl
    exact ⟨id, Generated.seed (Set.mem_singleton _), fun _ => rfl⟩
  | constant a =>
    exact ⟨fun _ => a, Generated.constant a, fun _ => rfl⟩
  | @apply _ o ho f _ ih =>
    choose p hp hpeq using ih
    refine ⟨fun x => o (fun i => p i x), Generated.apply ho p hp, fun a => ?_⟩
    dsimp only
    congr 1
    funext i
    exact hpeq i a

private lemma generated_comp3 {A : Type} {ops : Operations A} {m : (Fin 3 → A) → A}
    (hm : Generated ops (Set.range (fun i : Fin 3 => fun x : Fin 3 → A => x i)) m)
    {p : Fin 3 → A → A} (hp : ∀ i, UnaryPolynomial ops (p i)) :
    UnaryPolynomial ops (fun a => m (fun i => p i a)) := by
  induction hm with
  | seed hf =>
    rcases hf with ⟨i, rfl⟩
    exact hp i
  | constant a =>
    exact Generated.constant a
  | apply ho f _ ih =>
    exact Generated.apply ho (fun j a => f j (fun i => p i a)) ih

private theorem w_main : ∀ (A : Type) [Fintype A] (ops : Operations A),
    HasMalcevPolynomial ops →
    (StrictUnary ops ↔ ∀ x u v, TripleTest ops x u v) := by
  intro A _ ops ⟨m, hm_gen, hm_r, hm_l⟩
  classical
  constructor
  · intro hsu x u v
    let D : Finset A := (TripleDomain ops x u v).toFinset
    have hprin : ∀ a ∈ D, ∀ b ∈ D, Principal ops a b (spike x u v a) (spike x u v b) := by
      intro a ha b hb c hab
      have ha' : a ∈ TripleDomain ops x u v := Set.mem_toFinset.mp ha
      have hb' : b ∈ TripleDomain ops x u v := Set.mem_toFinset.mp hb
      unfold spike
      by_cases hax : a = x <;> by_cases hbx : b = x <;> simp only [hax, hbx, ↓reduceIte]
      · exact c.eqv.refl v
      · rcases hb' with rfl | hpb
        · exact absurd rfl hbx
        · subst hax
          exact c.eqv.symm (hpb c hab)
      · rcases ha' with rfl | hpa
        · exact absurd rfl hax
        · subst hbx
          exact hpa c (c.eqv.symm hab)
      · exact c.eqv.refl u
    obtain ⟨p, hp_gen, hp_eq⟩ := hsu D (spike x u v) hprin
    have hfun : (fun a : TripleDomain ops x u v => p a.val) =
        (fun a : TripleDomain ops x u v => spike x u v a.val) := by
      funext a
      exact hp_eq a.val (Set.mem_toFinset.mpr a.property)
    rw [TripleTest, ← hfun]
    exact generated_restrict hp_gen
  · intro htt D f hf
    induction D using Finset.induction_on with
    | empty =>
      exact ⟨id, Generated.seed (Set.mem_singleton _), fun x hx => absurd hx (Finset.notMem_empty x)⟩
    | @insert x D' hxD' ih =>
      have hf' : ∀ a ∈ D', ∀ b ∈ D', Principal ops a b (f a) (f b) := fun a ha b hb =>
        hf a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
      obtain ⟨q, hq_gen, hq_eq⟩ := ih hf'
      obtain ⟨s, hs_gen, hs_eq⟩ := generated_lift (htt x (q x) (f x))
      have hx_mem : x ∈ TripleDomain ops x (q x) (f x) := Or.inl rfl
      have hsx : s x = f x := by
        have := hs_eq ⟨x, hx_mem⟩
        simpa [spike] using this
      have hsy : ∀ y ∈ D', s y = q x := by
        intro y hy
        have hyx : y ≠ x := fun h => hxD' (h ▸ hy)
        have hy_mem : y ∈ TripleDomain ops x (q x) (f x) := by
          right
          intro c hc
          have h1 : c.eqv.r (q x) (q y) := unary_comp_congr hq_gen c hc
          rw [hq_eq y hy] at h1
          have h2 : c.eqv.r (f x) (f y) :=
            hf x (Finset.mem_insert_self x D') y (Finset.mem_insert_of_mem hy) c hc
          exact c.eqv.trans h1 (c.eqv.symm h2)
        have := hs_eq ⟨y, hy_mem⟩
        simpa [spike, hyx] using this
      let p : A → A := fun a => m ![q a, q x, s a]
      have hp_gen : UnaryPolynomial ops p := by
        have h3 : ∀ i : Fin 3, UnaryPolynomial ops (fun a => ![q, fun _ => q x, s] i a) := by
          intro i
          fin_cases i
          · exact hq_gen
          · exact Generated.constant (q x)
          · exact hs_gen
        have heq : p = fun a => m (fun i => ![q, fun _ => q x, s] i a) := by
          funext a
          dsimp only [p]
          congr 1
          funext i
          fin_cases i <;> rfl
        rw [heq]
        exact generated_comp3 hm_gen h3
      refine ⟨p, hp_gen, fun a ha => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · show m ![q a, q a, s a] = f a
        rw [hsx, hm_l]
      · show m ![q a, q x, s a] = f a
        rw [hq_eq a ha', hsy a ha', hm_r]

end OMA.S_arxiv_2309_04310

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_04310.main := OMA.S_arxiv_2309_04310.w_main
