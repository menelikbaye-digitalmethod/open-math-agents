import OMAStatements.S_arxiv_1901_03112

/-!
The minimum nowhere-zero cyclic group is ZMod 5 on the disjoint union of K3,3 and
the Petersen graph. Extend the flow in Figure 1 of Hušek–Šámal (arXiv:1901.03112)
by zero on the Petersen component and use the universal map of Definition 11.
-/
namespace OMA.P_arxiv_1901_03112

open OMA.S_arxiv_1901_03112
open scoped BigOperators

private theorem sumFlow {V W E F A : Type} [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq W] [AddCommGroup A]
    (t h : E → V) (t' h' : F → W) (f : E ⊕ F → A) :
    IsFlow (Sum.map t t') (Sum.map h h') f ↔
      IsFlow t h (fun e => f (Sum.inl e)) ∧ IsFlow t' h' (fun e => f (Sum.inr e)) := by
  simp only [IsFlow, Sum.forall, Fintype.sum_sum_type, Sum.map_inl, Sum.map_inr,
    Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, if_false,
    Finset.sum_const_zero, zero_add, add_zero]

private abbrev CayleyVertex := Fin 3 ⊕ Fin 3
private abbrev CayleyEdge := Fin 3 × Fin 3

private def cTail (e : CayleyEdge) : CayleyVertex := Sum.inl e.1
private def cHead (e : CayleyEdge) : CayleyVertex := Sum.inr e.2

private theorem cayleyFlow {A : Type} [AddCommGroup A] (f : CayleyEdge → A) :
    IsFlow cTail cHead f ↔
      (∀ i : Fin 3, ∑ j : Fin 3, f (i, j) = 0) ∧
      (∀ j : Fin 3, ∑ i : Fin 3, f (i, j) = 0) := by
  simp only [IsFlow, Sum.forall, cTail, cHead, Fintype.sum_prod_type, Sum.inl.injEq,
    Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, if_false, Finset.sum_const_zero]
  constructor
  · rintro ⟨left, right⟩
    refine ⟨?_, ?_⟩
    · intro i
      simpa [Finset.sum_ite_irrel]
        using left i
    · intro j
      simpa only [Finset.sum_ite_eq', Finset.mem_univ, if_true] using (right j).symm
  · rintro ⟨left, right⟩
    refine ⟨?_, ?_⟩
    · intro i
      simpa [Finset.sum_ite_irrel]
        using left i
    · intro j
      simpa only [Finset.sum_ite_eq', Finset.mem_univ, if_true] using (right j).symm

private def cValues (e : CayleyEdge) : ZMod 5 :=
  (![![1, 2, 2], ![1, 2, 2], ![3, 1, 1]] : Fin 3 → Fin 3 → ZMod 5) e.1 e.2

private abbrev PetersenVertex := Fin 5 ⊕ Fin 5
private abbrev PetersenEdge := Fin 5 ⊕ (Fin 5 ⊕ Fin 5)

private def pTail : PetersenEdge → PetersenVertex
  | .inl i => .inl i
  | .inr (.inl i) => .inl i
  | .inr (.inr i) => .inr i

private def pHead : PetersenEdge → PetersenVertex
  | .inl i => .inl (i + 1)
  | .inr (.inl i) => .inr i
  | .inr (.inr i) => .inr (i + 2)

private def pValues : PetersenEdge → ZMod 5
  | .inl i => ![1, 2, 1, 2, 3] i
  | .inr (.inl i) => ![2, 4, 1, 4, 4] i
  | .inr (.inr i) => ![3, 2, 4, 1, 3] i

private theorem petersenEquations {A : Type} [AddCommGroup A] (f : PetersenEdge → A)
    (hf : IsFlow pTail pHead f) :
    (∀ i : Fin 5, f (.inl i) + f (.inr (.inl i)) = f (.inl (i - 1))) ∧
    (∀ i : Fin 5, f (.inr (.inr i)) = f (.inr (.inl i)) + f (.inr (.inr (i - 2)))) := by
  constructor
  · intro i
    have hv := hf (Sum.inl i)
    fin_cases i <;>
      simpa [Fintype.sum_sum_type, Fin.sum_univ_succ, pTail, pHead,
        show (-(1 : Fin 5)) = 4 by decide, show (-(2 : Fin 5)) = 3 by decide,
        show (1 : Fin 5) - 2 = 4 by decide] using hv
  · intro i
    have hv := hf (Sum.inr i)
    fin_cases i <;>
      simpa [Fintype.sum_sum_type, Fin.sum_univ_succ, pTail, pHead,
        show (-(1 : Fin 5)) = 4 by decide, show (-(2 : Fin 5)) = 3 by decide,
        show (1 : Fin 5) - 2 = 4 by decide] using hv

private def spoke {A : Type} [AddCommGroup A] (o : Fin 5 → A) (i : Fin 5) : A :=
  o (i - 1) - o i

private def inner {A : Type} [AddCommGroup A] (o : Fin 5 → A) (t : A) : Fin 5 → A :=
  let t2 := spoke o 2 + t
  let t4 := spoke o 4 + t2
  let t1 := spoke o 1 + t4
  let t3 := spoke o 3 + t1
  ![t, t1, t2, t3, t4]

private def viable {A : Type} [AddCommGroup A] (o : Fin 5 → A) (t : A) : Prop :=
  ∀ i, o i ≠ 0 ∧ spoke o i ≠ 0 ∧ inner o t i ≠ 0

private instance {A : Type} [AddCommGroup A] [DecidableEq A] (o : Fin 5 → A) (t : A) :
    Decidable (viable o t) := inferInstanceAs (Decidable (∀ i, o i ≠ 0 ∧ spoke o i ≠ 0 ∧ inner o t i ≠ 0))

private theorem petersenViable {k : ℕ} (f : PetersenEdge → ZMod k)
    (hf : IsFlow pTail pHead f) (hne : ∀ e, f e ≠ 0) :
    viable (fun i => f (.inl i)) (f (.inr (.inr 0))) := by
  obtain ⟨ho, hi⟩ := petersenEquations f hf
  have hs (i : Fin 5) : spoke (fun j => f (.inl j)) i = f (.inr (.inl i)) := by
    dsimp [spoke]
    rw [← ho i]
    abel
  have h2 := hi 2
  have h4 := hi 4
  have h1 := hi 1
  have h3 := hi 3
  change f (.inr (.inr 2)) = f (.inr (.inl 2)) + f (.inr (.inr 0)) at h2
  change f (.inr (.inr 4)) = f (.inr (.inl 4)) + f (.inr (.inr 2)) at h4
  change f (.inr (.inr 1)) = f (.inr (.inl 1)) + f (.inr (.inr 4)) at h1
  change f (.inr (.inr 3)) = f (.inr (.inl 3)) + f (.inr (.inr 1)) at h3
  intro i
  refine ⟨hne _, by rw [hs]; exact hne _, ?_⟩
  fin_cases i <;> simp [inner, hs, ← h2, ← h4, ← h1, ← h3, hne]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem petersenLeast (k : ℕ) (hk : 0 < k) (hk' : k < 5) :
    ¬ HasNZFlow pTail pHead k := by
  have cert1 : ∀ (o : Fin 5 → ZMod 1) (t : ZMod 1), ¬ viable o t := by decide +kernel
  have cert2 : ∀ (o : Fin 5 → ZMod 2) (t : ZMod 2), ¬ viable o t := by decide +kernel
  have cert3 : ∀ (o : Fin 5 → ZMod 3) (t : ZMod 3), ¬ viable o t := by decide +kernel
  have cert4 : ∀ (o : Fin 5 → ZMod 4) (t : ZMod 4), ¬ viable o t := by decide +kernel
  rintro ⟨f, hf, hne⟩
  have h := petersenViable f hf hne
  interval_cases k
  · exact cert1 _ _ h
  · exact cert2 _ _ h
  · exact cert3 _ _ h
  · exact cert4 _ _ h

private def unitVector (a : ZMod 5) (i : ZMod 5) : ℤ := if a = i then 1 else 0

private def imageOf (x a : ZMod 5) : ZMod 5 → ℤ :=
  unitVector (a + x) - unitVector a

private def zeroVector (f : ZMod 5 → ℤ) : Prop := ∀ i, f i = 0

private instance (f : ZMod 5 → ℤ) : Decidable (zeroVector f) :=
  inferInstanceAs (Decidable (∀ i : ZMod 5, f i = 0))

private def allowed (x : ZMod 5) (f : ZMod 5 → ℤ) : Prop :=
  ∃ a : ZMod 5, ∀ i : ZMod 5, f i = imageOf x a i

private instance (x : ZMod 5) (f : ZMod 5 → ℤ) : Decidable (allowed x f) :=
  inferInstanceAs (Decidable (∃ a : ZMod 5, ∀ i : ZMod 5, f i = imageOf x a i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cayleyCertificate :
    ∀ a b c d e f : ZMod 5,
      zeroVector (imageOf 1 a + imageOf 2 b + imageOf 2 c) →
      zeroVector (imageOf 1 d + imageOf 2 e + imageOf 2 f) →
      ¬ (allowed 3 (-(imageOf 1 a + imageOf 1 d)) ∧
         allowed 1 (-(imageOf 2 b + imageOf 2 e)) ∧
         allowed 1 (-(imageOf 2 c + imageOf 2 f))) := by
  decide +kernel

private theorem cayleyObstruction (g : CayleyEdge → ZMod 5 → ℤ)
    (hg : IsFlow cTail cHead g)
    (hmap : ∀ e, ∃ a, g e = imageOf (cValues e) a) : False := by
  obtain ⟨r, s⟩ := (cayleyFlow g).mp hg
  obtain ⟨a, ha⟩ := hmap (0, 0)
  obtain ⟨b, hb⟩ := hmap (0, 1)
  obtain ⟨c, hc⟩ := hmap (0, 2)
  obtain ⟨d, hd⟩ := hmap (1, 0)
  obtain ⟨e, he⟩ := hmap (1, 1)
  obtain ⟨f, hf⟩ := hmap (1, 2)
  have rr0 : imageOf 1 a + imageOf 2 b + imageOf 2 c = 0 := by
    simpa [Fin.sum_univ_three, cValues, ha, hb, hc] using r 0
  have rr1 : imageOf 1 d + imageOf 2 e + imageOf 2 f = 0 := by
    simpa [Fin.sum_univ_three, cValues, hd, he, hf] using r 1
  have col0 : g (2, 0) = -(imageOf 1 a + imageOf 1 d) := by
    have h := s 0
    rw [Fin.sum_univ_three, ha, hd] at h
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm]
    exact h
  have col1 : g (2, 1) = -(imageOf 2 b + imageOf 2 e) := by
    have h := s 1
    rw [Fin.sum_univ_three, hb, he] at h
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm]
    exact h
  have col2 : g (2, 2) = -(imageOf 2 c + imageOf 2 f) := by
    have h := s 2
    rw [Fin.sum_univ_three, hc, hf] at h
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm]
    exact h
  apply cayleyCertificate a b c d e f (fun i => congrFun rr0 i) (fun i => congrFun rr1 i)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hmap (2, 0)
    exact ⟨x, fun i => congrFun (col0.symm.trans hx) i⟩
  · obtain ⟨x, hx⟩ := hmap (2, 1)
    exact ⟨x, fun i => congrFun (col1.symm.trans hx) i⟩
  · obtain ⟨x, hx⟩ := hmap (2, 2)
    exact ⟨x, fun i => congrFun (col2.symm.trans hx) i⟩

end OMA.P_arxiv_1901_03112

open OMA.S_arxiv_1901_03112 OMA.P_arxiv_1901_03112

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1901_03112.main) := by
  intro h
  have hc : IsFlow cTail cHead cValues := by
    unfold IsFlow
    decide +kernel
  have hp : IsFlow pTail pHead pValues := by
    unfold IsFlow
    decide +kernel
  have hnz : HasNZFlow (Sum.map cTail pTail) (Sum.map cHead pHead) 5 := by
    refine ⟨Sum.elim cValues pValues, (sumFlow _ _ _ _ _).mpr ⟨hc, hp⟩, ?_⟩
    decide +kernel
  have hleast (k : ℕ) (hk : 0 < k) (hk' : k < 5) :
      ¬ HasNZFlow (Sum.map cTail pTail) (Sum.map cHead pHead) k := by
    rintro ⟨g, hg, hgne⟩
    exact petersenLeast k hk hk'
      ⟨fun e => g (Sum.inr e), ((sumFlow _ _ _ _ _).mp hg).2, fun e => hgne (Sum.inr e)⟩
  obtain ⟨g, hg, hm⟩ :=
    h (CayleyVertex ⊕ PetersenVertex) (CayleyEdge ⊕ PetersenEdge)
      (Sum.map cTail pTail) (Sum.map cHead pHead) 5 (by decide) hnz hleast
      (ZMod 5 → ℤ) unitVector (Sum.elim cValues (fun _ => 0))
      ((sumFlow _ _ _ _ _).mpr ⟨hc, by simp [IsFlow]⟩)
  exact cayleyObstruction (fun e => g (Sum.inl e)) ((sumFlow _ _ _ _ _).mp hg).1
    (fun e => hm (Sum.inl e))
