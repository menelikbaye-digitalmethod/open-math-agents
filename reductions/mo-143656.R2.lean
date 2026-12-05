import OMAStatements.S_mo_143656

/-!
# Removing a repeated pair of coordinates in Royle's three-layer problem

Two distinct triples agreeing in two coordinates belong to a unique maximal set
of triples with those two fixed labels. Its size m is 2, 3 or 4. Keep only the
linear subfamilies (in which distinct triples agree in at most one coordinate)
as the first problem. Two layers always admit four colors by an integral
permutation-matrix decomposition. Splitting the four old color classes along
the third layer settles every core with total required width at most six. The second problem concerns colors on the boundary of
one removed set.

The two fixed labels have altogether at most 8 - 2m exterior incidences.
Each distinct third label has at most three. Thus a Hall obstruction of size s
requires s + (8 - 2m) ≥ 4. For m = 4 it can only involve all four private
labels. For m = 3 only pairs and triples need to be considered.

Gordon Royle's problem: https://mathoverflow.net/questions/143656.
-/

namespace OMA.R_mo_143656_R2
open Finset

namespace Factor

open Finset
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Hall's condition for the positive entries of a regular integral matrix. -/
theorem transversal (M : A → A → ℕ) (d : ℕ)
    (row : ∀ i, ∑ j, M i j = d + 1) (col : ∀ j, ∑ i, M i j = d + 1) :
    ∃ σ : Equiv.Perm A, ∀ i, 0 < M i (σ i) := by
  let f (i : A) := univ.filter (fun j => M i j ≠ 0)
  have hf (S : Finset A) : S.card ≤ (S.biUnion f).card := by
    have oneRow (i : A) : ∑ j ∈ f i, M i j = d + 1 := by
      simpa [f, sum_subset (filter_subset _ _)] using row i
    have rows : ∑ i ∈ S, ∑ j ∈ f i, M i j = S.card * (d + 1) := by simp [oneRow]
    have cols : ∑ i, ∑ j ∈ S.biUnion f, M i j = (S.biUnion f).card * (d + 1) := by
      simp [sum_comm (t := S.biUnion f), col]
    have count : S.card * (d + 1) ≤ (S.biUnion f).card * (d + 1) := by
      rw [← rows, ← cols]
      calc ∑ i ∈ S, ∑ j ∈ f i, M i j
          ≤ ∑ i ∈ S, ∑ j ∈ S.biUnion f, M i j :=
            sum_le_sum fun i hi => sum_le_sum_of_subset (subset_biUnion_of_mem f hi)
        _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
    exact Nat.le_of_mul_le_mul_right count (Nat.zero_lt_succ d)
  obtain ⟨g, hg, support⟩ := (all_card_le_biUnion_card_iff_exists_injective f).1 hf
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg),
    fun i => Nat.pos_of_ne_zero (mem_filter.1 (support i)).2⟩

/-- A nonnegative integral matrix with constant row and column sums is a sum
of that many permutation matrices. Occurrences of parallel incidences are retained. -/
theorem decompose (d : ℕ) (M : A → A → ℕ) (row : ∀ i, ∑ j, M i j = d)
    (col : ∀ j, ∑ i, M i j = d) :
    ∃ p : Fin d → Equiv.Perm A,
      ∀ i j, (∑ c, if p c i = j then 1 else 0) = M i j := by
  induction d generalizing M with
  | zero =>
    refine ⟨Fin.elim0, fun i j => ?_⟩
    have h := single_le_sum (f := M i) (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [row] at h
    simpa using (Nat.eq_zero_of_le_zero h).symm
  | succ d ih =>
    obtain ⟨σ, positive⟩ := transversal M d row col
    let N (i j : A) := if σ i = j then M i j - 1 else M i j
    have splitEntry (i j : A) : (if σ i = j then 1 else 0) + N i j = M i j := by
      by_cases h : σ i = j
      · subst j
        simp [N]
        have := positive i
        omega
      · simp [N, h]
    have rowN (i : A) : ∑ j, N i j = d := by
      have eq := congrArg (fun g : A → ℕ => ∑ j, g j) (funext (splitEntry i))
      change (∑ j, ((if σ i = j then 1 else 0) + N i j)) = _ at eq
      simp [sum_add_distrib, row] at eq
      omega
    have colN (j : A) : ∑ i, N i j = d := by
      have eq := congrArg (fun g : A → ℕ => ∑ i, g i) (funext (fun i => splitEntry i j))
      change (∑ i, ((if σ i = j then 1 else 0) + N i j)) = _ at eq
      simp [sum_add_distrib, col, ← σ.eq_symm_apply] at eq
      omega
    obtain ⟨p, hp⟩ := ih N rowN colN
    refine ⟨Fin.cases σ p, fun i j => ?_⟩
    rw [Fin.sum_univ_succ]
    change (if σ i = j then 1 else 0) + (∑ c, if p c i = j then 1 else 0) = M i j
    exact (congrArg ((if σ i = j then 1 else 0) + ·) (hp i j)).trans (splitEntry i j)


open Finset
variable {E L R : Type*} [Fintype E] [Fintype L] [Fintype R]
  [DecidableEq L] [DecidableEq R]

/-- König's edge coloring theorem for two finite endpoint maps. Distinct edges
are allowed to have the same pair of endpoints. -/
theorem colorPorts (l : E → L) (r : E → R) (d : ℕ)
    (hl : ∀ a, (univ.filter (fun e => l e = a)).card ≤ d)
    (hr : ∀ b, (univ.filter (fun e => r e = b)).card ≤ d) :
    ∃ color : E → Fin d, ∀ e f, color e = color f → l e = l f ∨ r e = r f → e = f := by
  classical
  let w (a : L) (b : R) := ∑ e, if l e = a ∧ r e = b then 1 else 0
  let W : L ⊕ R → L ⊕ R → ℕ
    | .inl a, .inr b | .inr b, .inl a => w a b
    | _, _ => 0
  have symm (u v : L ⊕ R) : W u v = W v u := by cases u <;> cases v <;> rfl
  have degree (u : L ⊕ R) : ∑ v, W u v ≤ d := by
    cases u with
    | inl a =>
      rw [Fintype.sum_sum_type]
      change (∑ _ : L, 0) + (∑ b : R, ∑ e, if l e = a ∧ r e = b then 1 else 0) ≤ d
      rw [sum_comm (t := (univ : Finset E))]
      simpa [ite_and, sum_ite_irrel] using hl a
    | inr b =>
      rw [Fintype.sum_sum_type]
      change (∑ a : L, ∑ e, if l e = a ∧ r e = b then 1 else 0) + (∑ _ : R, 0) ≤ d
      rw [sum_comm (t := (univ : Finset E))]
      simpa [and_comm (a := l _ = _), ite_and, sum_ite_irrel] using hr b
  let M (u v : L ⊕ R) := W u v + if u = v then d - ∑ t, W u t else 0
  have reg (u : L ⊕ R) : ∑ v, M u v = d := by
    simp only [M, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
    exact Nat.add_sub_of_le (degree u)
  have ms (u v : L ⊕ R) : M u v = M v u := by
    by_cases h : u = v
    · rw [h]
    · simp [M, h, Ne.symm h, symm u v]
  have reg' (v : L ⊕ R) : ∑ u, M u v = d := by simpa only [ms _ v] using reg v
  obtain ⟨p, hp⟩ := decompose d M reg reg'
  let Source (a : L) (b : R) := {e : E // l e = a ∧ r e = b}
  let Slots (a : L) (b : R) := {c : Fin d // p c (.inl a) = .inr b}
  have same (a : L) (b : R) : Fintype.card (Source a b) = Fintype.card (Slots a b) := by
    have h := hp (.inl a) (.inr b)
    simpa [Source, Slots, Fintype.card_subtype, M, W, w] using h.symm
  let assign (a : L) (b : R) : Source a b ≃ Slots a b := Fintype.equivOfCardEq (same a b)
  let color (e : E) : Fin d := (assign (l e) (r e) ⟨e, rfl, rfl⟩).val
  have edge (e : E) : p (color e) (.inl (l e)) = .inr (r e) :=
    (assign (l e) (r e) ⟨e, rfl, rfl⟩).property
  have assign_at (e : E) (a : L) (b : R) (ha : l e = a) (hb : r e = b) :
      (assign a b ⟨e, ha, hb⟩).val = color e := by subst a b; rfl
  have full (e f : E) (he : l e = l f) (hr' : r e = r f) (hc : color e = color f) : e = f := by
    let x : Source (l f) (r f) := ⟨e, he, hr'⟩
    let y : Source (l f) (r f) := ⟨f, rfl, rfl⟩
    have hx : (assign (l f) (r f) x).val = color e := assign_at e _ _ he hr'
    have hxy : assign (l f) (r f) x = assign (l f) (r f) y := Subtype.ext (hx.trans hc)
    exact congrArg Subtype.val ((assign (l f) (r f)).injective hxy)
  refine ⟨color, fun e f hc share => ?_⟩
  have a := edge e
  rw [hc] at a
  rcases share with h | h
  · rw [h, edge] at a
    exact full e f h (Sum.inr.inj a.symm) hc
  · rw [h, ← edge f] at a
    exact full e f (Sum.inl.inj ((p (color f)).injective a)) h hc

end Factor


/-- Any two layers admit four colors. Distinct triples may agree in both
of the retained coordinates, hence the multigraph form of König's theorem. -/
theorem four_on_two {k : ℕ} (L : Fin 3 → Fin (4*k) → Fin k)
    (size : ∀ i a, Nat.card {v // L i v = a} = 4)
    (i j : Fin 3) :
    ∃ b : Fin (4*k) → Fin 4, ∀ v w, b v = b w → L i v = L i w ∨ L j v = L j w → v = w := by
  have bound (t : Fin 3) (a : Fin k) : (univ.filter (fun v => L t v = a)).card ≤ 4 := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using (size t a).le
  exact Factor.colorPorts (L i) (L j) 4 (bound i) (bound j)

/-- Split each old color into as many colors as its greatest multiplicity
in a third-layer fiber. The same new colors can be reused at other fibers. -/
theorem refine_four {k : ℕ} (L : Fin 3 → Fin (4*k) → Fin k)
    (S : Finset (Fin (4*k))) (b : Fin (4*k) → Fin 4)
    (base : (S : Set _).Pairwise (fun v w => L 0 v = L 0 w ∨ L 1 v = L 1 w → b v ≠ b w))
    (width : Fin 4 → ℕ)
    (sufficesAt : ∀ g a, (S.filter (fun v => b v = g ∧ L 2 v = a)).card ≤ width g)
    (budget : ∑ g, width g ≤ 6) :
    ∃ c : Fin (4*k) → Fin 6,
        (S : Set _).Pairwise (fun v w => (∃ i, L i v = L i w) → c v ≠ c w) := by
  classical
  let F (g : Fin 4) (a : Fin k) := S.filter (fun v => b v = g ∧ L 2 v = a)
  let rank (g : Fin 4) (a : Fin k) : F g a ↪ Fin (width g) :=
    (Fintype.equivFin _).toEmbedding.trans
      (Fin.castLEEmb (by simpa only [Fintype.card_coe] using sufficesAt g a))
  have count : Fintype.card (Σ g, Fin (width g)) ≤ 6 := by simpa using budget
  let merge : (Σ g, Fin (width g)) ↪ Fin 6 :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb count)
  let key (v : S) : Σ g, Fin (width g) := ⟨b v, rank (b v) (L 2 v) ⟨v, mem_filter.mpr ⟨v.property,rfl,rfl⟩⟩⟩
  have atFiber (v : S) (g : Fin 4) (a : Fin k) (hg : b v = g) (ha : L 2 v = a) :
      key v = ⟨g, rank g a ⟨v, mem_filter.mpr ⟨v.property,hg,ha⟩⟩⟩ := by subst g a; rfl
  refine ⟨fun v => if h : v ∈ S then merge (key ⟨v,h⟩) else 0, ?_⟩
  intro v hv w hw vw h eq
  change v ∈ S at hv
  change w ∈ S at hw
  change (if h : v ∈ S then merge (key ⟨v,h⟩) else 0) =
    (if h : w ∈ S then merge (key ⟨w,h⟩) else 0) at eq
  rw [dif_pos hv, dif_pos hw] at eq
  have equalKeys := merge.injective eq
  have old : b v = b w := congrArg (fun z : Σ g, Fin (width g) => z.1) equalKeys
  obtain ⟨i, same⟩ := h
  fin_cases i
  · exact base hv hw vw (Or.inl same) old
  · exact base hv hw vw (Or.inr same) old
  · let x : F (b w) (L 2 w) := ⟨v, mem_filter.mpr ⟨hv,old,same⟩⟩
    let y : F (b w) (L 2 w) := ⟨w, mem_filter.mpr ⟨hw,rfl,rfl⟩⟩
    have heq : Sigma.mk (β := fun g => Fin (width g)) (b w) (rank _ _ x) =
        Sigma.mk (b w) (rank _ _ y) :=
      (atFiber ⟨v,hv⟩ _ _ old same).symm.trans equalKeys
    have ranks : rank (b w) (L 2 w) x = rank (b w) (L 2 w) y :=
      sigma_mk_injective (β := fun g => Fin (width g)) heq
    exact vw (congrArg Subtype.val ((rank (b w) (L 2 w)).injective ranks))

/-- Color linear subfamilies whose two-layer four-colorings all require at least
seven colors when each old color is refined separately along the third layer. -/
def H1 : Prop :=
  ∀ (k : ℕ) (L : Fin 3 → Fin (4*k) → Fin k),
    (∀ i a, Nat.card {v // L i v = a} = 4) →
    Function.Injective (fun v i => L i v) →
    ∀ S : Finset (Fin (4*k)),
      ((S : Set _).Pairwise (fun v w => ∀ i j, L i v = L i w → L j v = L j w → i = j)) →
      (let two (b : Fin (4*k) → Fin 4) :=
         (S : Set _).Pairwise (fun v w => L 0 v = L 0 w ∨ L 1 v = L 1 w → b v ≠ b w)
       (∃ b, two b) ∧
       ∀ (b : Fin (4*k) → Fin 4), two b → ∀ width : Fin 4 → ℕ,
         (∀ g a, (S.filter (fun v => b v = g ∧ L 2 v = a)).card ≤ width g) →
         7 ≤ ∑ g, width g) →
      ∃ c : Fin (4*k) → Fin 6,
        (S : Set _).Pairwise (fun v w => (∃ i, L i v = L i w) → c v ≠ c w)

/-- Recolor a smaller subfamily to avoid Hall obstructions at two fixed labels
and m distinct third labels. Only subsets large enough to obstruct extension
are tested. No new vertices are colored by this hypothesis. -/
def H2 : Prop :=
  ∀ (k : ℕ) (L : Fin 3 → Fin (4*k) → Fin k),
    (∀ i a, Nat.card {v // L i v = a} = 4) →
    Function.Injective (fun v i => L i v) →
    ∀ (R Q : Finset (Fin (4*k))) (i j t : Fin 3) (a b : Fin k),
      i ≠ j → t ≠ i → t ≠ j → Disjoint Q R →
      2 ≤ Q.card → Q.card ≤ 4 →
      (∀ v ∈ Q, L i v = a ∧ L j v = b) →
      (∀ v ∈ R, ¬ (L i v = a ∧ L j v = b)) →
      Set.InjOn (L t) (Q : Set _) →
      (∃ c : Fin (4*k) → Fin 6,
        (R : Set _).Pairwise (fun v w => (∃ h, L h v = L h w) → c v ≠ c w)) →
      ∃ c : Fin (4*k) → Fin 6,
        (R : Set _).Pairwise (fun v w => (∃ h, L h v = L h w) → c v ≠ c w) ∧
        (let common := (R.filter (fun w => L i w = a ∨ L j w = b)).image c
         let privateColors (v : Q) := (R.filter (fun w => L t w = L t v.val)).image c
         ∀ T : Finset Q, T.Nonempty → 4 ≤ T.card + common.card →
           T.card ≤ (T.biUnion (fun v => (common ∪ privateColors v)ᶜ)).card)

/-- Incidences in R at a label used by all of a disjoint set Q. -/
theorem exterior_count {V A : Type*} [Fintype V] [DecidableEq A] (f : V → A)
    (size : ∀ a, Nat.card {w // f w = a} = 4) (R Q : Finset V)
    (disj : Disjoint Q R) (a : A) (inside : ∀ v ∈ Q, f v = a) :
    (R.filter (fun w => f w = a)).card + Q.card ≤ 4 := by
  classical
  let F := R.filter (fun w => f w = a)
  have df : Disjoint F Q := disjoint_left.mpr fun x hx hq =>
    disjoint_left.mp disj hq (mem_filter.mp hx).1
  have sub : F ∪ Q ⊆ univ.filter (fun w => f w = a) := by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _, (mem_union.mp hw).elim
      (fun h => (mem_filter.mp h).2) (inside w)⟩
  have h := card_le_card sub
  rw [card_union_of_disjoint df] at h
  simpa only [F, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, size a] using h

/-- Actual common palettes, even after recoloring, contain at most 8 - 2m colors. -/
theorem shared_palette_bound {V A C : Type*} [Fintype V] [DecidableEq A] [DecidableEq C]
    (f g : V → A) (sf : ∀ a, Nat.card {w // f w = a} = 4)
    (sg : ∀ a, Nat.card {w // g w = a} = 4) (R Q : Finset V) (disj : Disjoint Q R)
    (a b : A) (inside : ∀ v ∈ Q, f v = a ∧ g v = b) (c : V → C) :
    ((R.filter (fun w => f w = a ∨ g w = b)).image c).card + 2 * Q.card ≤ 8 := by
  classical
  have h₁ := exterior_count f sf R Q disj a fun v hv => (inside v hv).1
  have h₂ := exterior_count g sg R Q disj b fun v hv => (inside v hv).2
  have split : R.filter (fun w => f w = a ∨ g w = b) =
      R.filter (fun w => f w = a) ∪ R.filter (fun w => g w = b) := by ext; simp; tauto
  have hu := card_union_le (R.filter (fun w => f w = a)) (R.filter (fun w => g w = b))
  rw [split]
  exact (Nat.add_le_add_right card_image_le _).trans (by omega)

/-- Three private exclusions per vertex discharge the small Hall inequalities. -/
theorem palette_matching {X : Type*} [Fintype X] (C : Finset (Fin 6))
    (B : X → Finset (Fin 6)) (cap : ∀ x, (B x).card ≤ 3)
    (large : ∀ T : Finset X, T.Nonempty → 4 ≤ T.card + C.card →
      T.card ≤ (T.biUnion (fun x => (C ∪ B x)ᶜ)).card) :
    ∃ f : X → Fin 6, Function.Injective f ∧ ∀ x, f x ∉ C ∪ B x := by
  classical
  let A (x : X) := (C ∪ B x)ᶜ
  have hall (T : Finset X) : T.card ≤ (T.biUnion A).card := by
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp
    by_cases crowded : 4 ≤ T.card + C.card
    · exact large T hT crowded
    obtain ⟨x, hx⟩ := hT
    have unionBound := card_union_le C (B x)
    have total := card_add_card_compl (C ∪ B x)
    rw [Fintype.card_fin] at total
    have hcap := cap x
    have lower : T.card ≤ (A x).card := by dsimp [A]; omega
    exact lower.trans (card_le_card (subset_biUnion_of_mem A hx))
  obtain ⟨f, hinj, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  exact ⟨f, hinj, fun x => mem_compl.mp (hmem x)⟩


theorem assemble (linear : H1) (boundary : H2) (k : ℕ)
    (L : Fin 3 → Fin (4*k) → Fin k) (size : ∀ i a, Nat.card {v // L i v = a} = 4)
    (inj : Function.Injective (fun v i => L i v)) (S : Finset (Fin (4*k))) :
    ∃ c : Fin (4*k) → Fin 6,
      (S : Set _).Pairwise (fun v w => (∃ i, L i v = L i w) → c v ≠ c w) := by
  classical
  induction S using Finset.strongInduction with | H S ih =>
  by_cases lin : (S : Set _).Pairwise (fun v w => ∀ i j, L i v = L i w → L j v = L j w → i = j)
  · let two (b : Fin (4*k) → Fin 4) :=
      (S : Set _).Pairwise (fun v w => L 0 v = L 0 w ∨ L 1 v = L 1 w → b v ≠ b w)
    by_cases cheap : ∃ (b : Fin (4*k) → Fin 4) (width : Fin 4 → ℕ), two b ∧
        (∀ g a, (S.filter (fun v => b v = g ∧ L 2 v = a)).card ≤ width g) ∧ ∑ g, width g ≤ 6
    · obtain ⟨b, width, hb, fits, budget⟩ := cheap
      exact refine_four L S b hb width fits budget
    · apply linear k L size inj S lin
      constructor
      · obtain ⟨base, hb⟩ := four_on_two L size 0 1
        exact ⟨base, fun _ _ _ _ ne near eq => ne (hb _ _ eq near)⟩
      · intro b hb width fits
        exact Nat.le_of_not_gt (fun low => cheap ⟨b, width, hb, fits, by omega⟩)
  simp only [Set.Pairwise, not_forall] at lin
  obtain ⟨v, hv, w, hw, vw, i, j, hi, hj, ij⟩ := lin
  obtain ⟨t, ti, tj⟩ := (by decide : ∀ i j : Fin 3, ∃ t : Fin 3, t ≠ i ∧ t ≠ j) i j
  have coords (h : Fin 3) : h = i ∨ h = j ∨ h = t := by omega
  let a := L i v
  let b := L j v
  let Q := S.filter (fun x => L i x = a ∧ L j x = b)
  let R := S \ Q
  have vin : v ∈ Q := mem_filter.mpr ⟨hv, rfl, rfl⟩
  have win : w ∈ Q := mem_filter.mpr ⟨hw, hi.symm, hj.symm⟩
  have two : 2 ≤ Q.card := one_lt_card.mpr ⟨v, vin, w, win, vw⟩
  have sub : Q ⊆ S := filter_subset _ _
  have disj : Disjoint Q R := disjoint_left.mpr fun _ hx hr => (mem_sdiff.mp hr).2 hx
  have inside (x) (hx : x ∈ Q) : L i x = a ∧ L j x = b := (mem_filter.mp hx).2
  have outside (x) (hx : x ∈ R) : ¬ (L i x = a ∧ L j x = b) :=
    fun eq => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, eq⟩)
  have four : Q.card ≤ 4 := by
    have := exterior_count (L i) (size i) R Q disj a fun x hx => (inside x hx).1
    omega
  have distinct : Set.InjOn (L t) (Q : Set _) := by
    intro x hx y hy eq
    apply inj
    funext h
    rcases coords h with rfl | rfl | rfl
    · exact (inside x hx).1.trans (inside y hy).1.symm
    · exact (inside x hx).2.trans (inside y hy).2.symm
    · exact eq
  have smaller : R ⊂ S := sdiff_ssubset sub ⟨v, vin⟩
  obtain ⟨c, hc, score⟩ := boundary k L size inj R Q i j t a b ij ti tj disj two four
    inside outside distinct (ih R smaller)
  let C := (R.filter (fun x => L i x = a ∨ L j x = b)).image c
  let B (x : Q) := (R.filter (fun y => L t y = L t x.val)).image c
  have cap (x : Q) : (B x).card ≤ 3 := by
    have df : Disjoint {x.val} R := disjoint_singleton_left.mpr (disjoint_left.mp disj x.property)
    have bound := exterior_count (L t) (size t) R {x.val} df (L t x.val)
      (fun y hy => congrArg (L t) (mem_singleton.mp hy))
    rw [card_singleton] at bound
    exact card_image_le.trans (by omega)
  obtain ⟨f, fi, free⟩ := palette_matching C B cap score
  have compatible (x : Q) (y : Fin (4*k)) (hy : y ∈ R) (h : ∃ i, L i x.val = L i y) :
      c y ≠ f x := by
    rintro eq
    apply free x
    obtain ⟨h, eqh⟩ := h
    rcases coords h with rfl | rfl | rfl
    · apply mem_union_left
      exact mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, Or.inl (eqh.symm.trans (inside x x.property).1)⟩, eq⟩
    · apply mem_union_left
      exact mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, Or.inr (eqh.symm.trans (inside x x.property).2)⟩, eq⟩
    · apply mem_union_right
      exact mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, eqh.symm⟩, eq⟩
  refine ⟨fun x => if h : x ∈ Q then f ⟨x,h⟩ else c x, ?_⟩
  intro x hx y hy xy contact
  by_cases xq : x ∈ Q <;> by_cases yq : y ∈ Q
  · simpa [xq,yq] using fun h : f ⟨x,xq⟩ = f ⟨y,yq⟩ => xy (congrArg Subtype.val (fi h))
  · simpa [xq,yq] using (compatible ⟨x,xq⟩ y (mem_sdiff.mpr ⟨hy,yq⟩) contact).symm
  · obtain ⟨i,hi⟩ := contact
    simpa [xq,yq] using compatible ⟨y,yq⟩ x (mem_sdiff.mpr ⟨hx,xq⟩) ⟨i,hi.symm⟩
  · simpa [xq,yq] using hc (mem_sdiff.mpr ⟨hx,xq⟩) (mem_sdiff.mpr ⟨hy,yq⟩) xy contact

theorem main : H1 → H2 → type_of% @OMA.S_mo_143656.main := by
  intro linear boundary k L size inj
  obtain ⟨c,hc⟩ := assemble linear boundary k L size inj univ
  exact ⟨c, fun i v w vw eq => hc (mem_univ v) (mem_univ w) vw ⟨i,eq⟩⟩

end OMA.R_mo_143656_R2
