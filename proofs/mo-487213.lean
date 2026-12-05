import OMAStatements.S_mo_487213
import Mathlib

/-!
# A double-ended-fork antichain of finite interval orders

Richard Stanley asks whether finite interval orders are well-quasi-ordered
under induced containment (MathOverflow 487213). We use the classical
double-ended-fork graph antichain, described for instance by Brignall and
Vatter, and represent the forks by explicit closed intervals.
Lozin and Mayhill (2011) obtained a stronger result for unit interval graphs,
using a different family.
-/


abbrev Vertex (n : ℕ) := Fin (n + 2) ⊕ (Bool × Bool)

/-- Two branching spine p13 joined by a path of length n+1, with two leaves at each end. -/
def adj (n : ℕ) : Vertex n → Vertex n → Prop
  | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .inl i, .inr t | .inr t, .inl i => if t.1 then i.val = n+1 else i.val = 0
  | .inr _, .inr _ => False



private def p1 (n : ℕ) : Vertex n := .inl ⟨0, by omega⟩
private def p2 (n : ℕ) : Vertex n := .inl ⟨n+1, by omega⟩

private def p3 (n : ℕ) (x : Vertex n) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ adj n x a ∧ adj n x b ∧ adj n x c

private lemma p4 (n : ℕ) : p3 n (p1 n) := by
  refine ⟨.inr (false,false), .inr (false,true), .inl ⟨1, by omega⟩, ?_⟩
  simp [p1, adj]

private lemma p5 (n : ℕ) : p3 n (p2 n) := by
  refine ⟨.inr (true,false), .inr (true,true), .inl ⟨n, by omega⟩, ?_⟩
  simp [p2, adj]

private lemma p6 {n : ℕ} (s t : Bool) {x y : Vertex n}
    (hx : adj n (.inr (s,t)) x) (hy : adj n (.inr (s,t)) y) : x = y := by
  cases x with
  | inr => exact hx.elim
  | inl i =>
    cases y with
    | inr => exact hy.elim
    | inl j =>
      apply congrArg Sum.inl
      apply Fin.ext
      cases s <;> simp_all [adj]

private lemma p7 {n : ℕ} {i : Fin (n+2)}
    (h0 : i.val ≠ 0) (he : i.val ≠ n+1) {y : Vertex n} (h : adj n (.inl i) y) :
    ∃ j : Fin (n+2), y = .inl j ∧ (i.val+1=j.val ∨ j.val+1=i.val) := by
  cases y with
  | inl j => exact ⟨j, rfl, h⟩
  | inr t =>
    obtain ⟨s,b⟩ := t
    cases s <;> simp_all [adj]

private lemma p8 {n : ℕ} {x : Vertex n} (h : p3 n x) :
    x = p1 n ∨ x = p2 n := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  cases x with
  | inr t => exact (hab (p6 t.1 t.2 ha hb)).elim
  | inl i =>
    by_cases h0 : i.val = 0
    · exact Or.inl (congrArg Sum.inl (Fin.ext h0))
    by_cases he : i.val = n+1
    · exact Or.inr (congrArg Sum.inl (Fin.ext he))
    obtain ⟨ia,rfl,hai⟩ := p7 h0 he ha
    obtain ⟨ib,rfl,hbi⟩ := p7 h0 he hb
    obtain ⟨ic,rfl,hci⟩ := p7 h0 he hc
    have h1 : ia.val ≠ ib.val := fun h => hab (congrArg Sum.inl (Fin.ext h))
    have h2 : ia.val ≠ ic.val := fun h => hac (congrArg Sum.inl (Fin.ext h))
    have h3 : ib.val ≠ ic.val := fun h => hbc (congrArg Sum.inl (Fin.ext h))
    omega

private lemma p9 {n m : ℕ} {f : Vertex n → Vertex m} (hf : Function.Injective f)
    (h : ∀ x y, adj n x y → adj m (f x) (f y)) {x : Vertex n} (hx : p3 n x) :
    p3 m (f x) := by
  obtain ⟨a,b,c,h1,h2,h3,ha,hb,hc⟩ := hx
  exact ⟨f a, f b, f c, fun hh => h1 (hf hh), fun hh => h2 (hf hh), fun hh => h3 (hf hh),
    h _ _ ha, h _ _ hb, h _ _ hc⟩

/-- Collapse the two leaves at each end to the endpoint coordinate. -/
private def p10 (n : ℕ) : Vertex n → ℕ
  | .inl i => i.val
  | .inr t => if t.1 then n+1 else 0

private lemma p11 {n : ℕ} {x y : Vertex n} (h : adj n x y) :
    Nat.dist (p10 n x) (p10 n y) ≤ 1 := by
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      change i.val+1=j.val ∨ j.val+1=i.val at h
      change Nat.dist i.val j.val ≤ 1
      unfold Nat.dist
      omega
    | inr t =>
      obtain ⟨s,b⟩ := t
      cases s <;> simp_all [adj, p10, Nat.dist]
  | inr t =>
    cases y with
    | inl i =>
      obtain ⟨s,b⟩ := t
      cases s <;> simp_all [adj, p10, Nat.dist]
    | inr => exact h.elim

private lemma p12 {n m : ℕ} (f : Vertex n → Vertex m)
    (h : ∀ x y, adj n x y → adj m (f x) (f y)) :
    Nat.dist (p10 m (f (p1 n))) (p10 m (f (p2 n))) ≤ n+1 := by
  have bound (k : ℕ) (hk : k < n+2) : Nat.dist (p10 m (f (p1 n)))
      (p10 m (f (.inl ⟨k,hk⟩))) ≤ k := by
    induction k with
    | zero => exact (Nat.dist_self _).le
    | succ k ih =>
      have hk' : k < n+2 := by omega
      let x : Vertex n := .inl ⟨k,hk'⟩
      let y : Vertex n := .inl ⟨k+1,hk⟩
      have hxy : adj n x y := Or.inl rfl
      have ht := Nat.dist.triangle_inequality (p10 m (f (p1 n))) (p10 m (f x)) (p10 m (f y))
      exact ht.trans (Nat.add_le_add (ih hk') (p11 (h x y hxy)))
  exact bound (n+1) (by omega)

/-- Injective graph homomorphisms between double-ended forks preserve the length of their spine. -/
theorem parameter_eq {n m : ℕ} (f : Vertex n → Vertex m) (hf : Function.Injective f)
    (h : ∀ x y, adj n x y → adj m (f x) (f y)) : n = m := by
  have hcard := Fintype.card_le_of_injective f hf
  simp [Vertex] at hcard
  have hsep : f (p1 n) ≠ f (p2 n) := by
    intro he
    have h' := hf he
    simp [p1, p2, Fin.ext_iff] at h'
  have hL := p8 (p9 hf h (p4 n))
  have hR := p8 (p9 hf h (p5 n))
  have hd := p12 f h
  rcases hL with hL | hL <;> rcases hR with hR | hR <;>
    rw [hL, hR] at hd hsep <;> simp_all [p1, p2, p10, Nat.dist] <;> omega



open OMA.S_mo_487213

abbrev V := Vertex

private def p13 (n : ℕ) : V n → ℕ × ℕ
  | .inl i => (12*i.val, 12*i.val+12)
  | .inr (side,leaf) =>
    let center := if side then n+1 else 0
    let start := 12*center + if leaf then 3 else 1
    (start,start+1)

private theorem p14 (n : ℕ) : Function.Injective (p13 n) := by
  rintro (i | ⟨s,b⟩) (j | ⟨t,c⟩) h
  · simp only [p13, Prod.mk.injEq, Sum.inl.injEq] at h ⊢
    exact Fin.ext (by omega)
  · cases t <;> cases c <;> simp [p13] at h <;> omega
  · cases s <;> cases b <;> simp [p13] at h <;> omega
  · cases s <;> cases b <;> cases t <;> cases c <;> simp_all [p13] <;> omega

/-- The spine uses intervals of length twelve. The leaves at each end are
two disjoint intervals of length one inside their respective spine interval. -/
noncomputable def order (n : ℕ) : FiniteIntervalOrder where
  Vertex := V n
  finite := inferInstance
  left x := ((p13 n x).1 : ℝ)
  right x := ((p13 n x).2 : ℝ)
  valid := by
    rintro (i | ⟨s,b⟩)
    · simp [p13]
    · simp [p13]
  distinct := by
    intro i j h
    apply p14 n
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    exact Prod.ext h.1 h.2

/-- Edges in the incomparability graph of a finite interval order. -/
def overlaps (P : FiniteIntervalOrder) (i j : P.Vertex) : Prop :=
  i ≠ j ∧ ¬ P.right i < P.left j ∧ ¬ P.right j < P.left i

theorem overlaps_map {P Q : FiniteIntervalOrder} (f : P.Vertex ↪ Q.Vertex)
    (hf : ∀ x y, P.right x < P.left y ↔ Q.right (f x) < Q.left (f y))
    {x y : P.Vertex} : overlaps P x y ↔ overlaps Q (f x) (f y) := by
  simp only [overlaps, f.injective.ne_iff, ← hf]

theorem overlaps_iff (n : ℕ) (i j : V n) :
    overlaps (order n) i j ↔ adj n i j := by
  change (i ≠ j ∧ ¬ ((p13 n i).2 : ℝ) < (p13 n j).1 ∧
    ¬ ((p13 n j).2 : ℝ) < (p13 n i).1) ↔ _
  simp only [Nat.cast_lt]
  rcases i with i | ⟨s,b⟩ <;> rcases j with j | ⟨t,c⟩
  · change (Sum.inl i ≠ (Sum.inl j : V n) ∧ _ ∧ _) ↔ _
    simp only [p13, adj, ne_eq, Sum.inl.injEq, ← Fin.val_inj]
    omega
  · change ((Sum.inl i : V n) ≠ Sum.inr (t,c) ∧ _ ∧ _) ↔ _
    rw [and_iff_right (by simp)]
    cases t <;> cases c <;> simp only [adj, p13, reduceIte, Bool.false_eq_true,
      Nat.mul_zero, zero_add] <;> omega
  · change ((Sum.inr (s,b) : V n) ≠ Sum.inl j ∧ _ ∧ _) ↔ _
    rw [and_iff_right (by simp)]
    cases s <;> cases b <;> simp only [adj, p13, reduceIte, Bool.false_eq_true,
      Nat.mul_zero, zero_add] <;> omega
  · cases s <;> cases b <;> cases t <;> cases c <;> simp [adj,p13] <;> omega


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487213.main) := by
  intro h
  obtain ⟨i, j, hij, f, hf⟩ := h order
  have same : i = j := parameter_eq f f.injective fun x y hxy =>
    (overlaps_iff j (f x) (f y)).mp <|
      (overlaps_map f hf).mp <| (overlaps_iff i x y).mpr hxy
  omega
