import OMAStatements.S_mo_295163
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Order.Module.Synonym
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.ULift
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.NormNum

/-!
The counterexample is the lexicographically ordered rational plane. Eliminating each
quantified variable by sampling the cells cut out by finitely many affine roots shows
that unary definable sets have finitely many thresholds. This gives definable
completeness and finiteness of definable discrete sets. The cover by intervals of
infinitesimal radius then requires infinitely many first coordinates among the centers.
-/

namespace OMA.S_mo_295163

open FirstOrder FirstOrder.Language Set

universe w u v

/-- The lift lets the same counterexample inhabit any carrier universe. -/
private abbrev G := ULift.{w} (ℚ ×ₗ ℚ)

private instance : LinearOrder G.{w} :=
  LinearOrder.lift ULift.down ULift.down_injective (fun _ _ => rfl) (fun _ _ => rfl)

private instance : IsOrderedCancelAddMonoid G.{w} where
  add_le_add_left a b h c :=
    show a.down + c.down ≤ b.down + c.down from
      add_le_add_left (show a.down ≤ b.down from h) c.down
  le_of_add_le_add_left a b c h :=
    show b.down ≤ c.down from
      le_of_add_le_add_left (show a.down + b.down ≤ a.down + c.down from h)

private instance : NoMaxOrder G.{w} where
  exists_gt x := let ⟨y, hy⟩ := exists_gt x.down; ⟨ULift.up y, hy⟩

private instance : NoMinOrder G.{w} where
  exists_lt x := let ⟨y, hy⟩ := exists_lt x.down; ⟨ULift.up y, hy⟩

private instance : DenselyOrdered G.{w} where
  dense x y h := let ⟨z, hz⟩ := exists_between (show x.down < y.down from h); ⟨ULift.up z, hz⟩

private def small : G.{w} := ULift.up (toLex (0, 1))

private theorem small_pos : 0 < small := by
  exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, zero_lt_one⟩)

private instance : PosSMulStrictMono ℚ G.{w} where
  smul_lt_smul_of_pos_left c hc x y h := by
    change x.down < y.down at h
    change c • x.down < c • y.down
    rw [Prod.Lex.lt_iff] at h ⊢
    rcases h with h | ⟨h₁, h₂⟩
    · exact Or.inl (mul_lt_mul_of_pos_left h hc)
    · exact Or.inr ⟨congrArg (c * ·) h₁, mul_lt_mul_of_pos_left h₂ hc⟩

private instance : PosSMulReflectLT ℚ G.{w} :=
  PosSMulReflectLT.of_pos fun _ hc _ _ => (strictMono_smul_left_of_pos hc).lt_iff_lt.mp

private instance : TopologicalSpace G.{w} := Preorder.topology G.{w}
private instance : OrderTopology G.{w} := ⟨rfl⟩

/-- Expressions for affine rational linear combinations of variables and parameters. -/
private inductive Affine.{i} (ι : Type i)
  | var : ι → Affine ι
  | const : G.{w} → Affine ι
  | add : Affine ι → Affine ι → Affine ι
  | scale : ℚ → Affine ι → Affine ι

private def Affine.eval {ι : Type*} (v : ι → G.{w}) : Affine.{w, _} ι → G.{w}
  | .var i => v i
  | .const a => a
  | .add a b => a.eval v + b.eval v
  | .scale c a => c • a.eval v

private def Affine.subst {ι κ : Type*} (f : ι → Affine.{w, _} κ) : Affine.{w, _} ι → Affine.{w, _} κ
  | .var i => f i
  | .const a => .const a
  | .add a b => .add (a.subst f) (b.subst f)
  | .scale c a => .scale c (a.subst f)

@[simp] private theorem Affine.eval_subst {ι κ : Type*} (a : Affine.{w, _} ι)
    (f : ι → Affine.{w, _} κ) (v : κ → G.{w}) :
    (a.subst f).eval v = a.eval (fun i => (f i).eval v) := by
  induction a <;> simp [Affine.subst, Affine.eval, *]

/-- Separate the coefficient of the one coordinate that is being quantified. -/
private def Affine.split {ι : Type*} : Affine.{w, _} (ι ⊕ Unit) → Affine.{w, _} ι × ℚ
  | .var (.inl i) => (.var i, 0)
  | .var (.inr _) => (.const 0, 1)
  | .const a => (.const a, 0)
  | .add a b => (.add a.split.1 b.split.1, a.split.2 + b.split.2)
  | .scale c a => (.scale c a.split.1, c * a.split.2)

private theorem Affine.eval_split {ι : Type*} (a : Affine.{w, _} (ι ⊕ Unit)) (v : ι → G.{w}) (z : G.{w}) :
    a.eval (Sum.elim v (fun _ => z)) = a.split.1.eval v + a.split.2 • z := by
  induction a with
  | var i => cases i <;> simp [Affine.eval, Affine.split]
  | const x => simp [Affine.eval, Affine.split]
  | add a b ha hb => simp [Affine.eval, Affine.split, ha, hb, add_smul, add_add_add_comm]
  | scale c a ha => simp [Affine.eval, Affine.split, ha, smul_add, mul_smul]

private def Affine.sub {ι : Type*} (a b : Affine.{w, _} ι) : Affine.{w, _} ι :=
  .add a (.scale (-1) b)

@[simp] private theorem Affine.eval_sub {ι : Type*} (a b : Affine.{w, _} ι) (v : ι → G.{w}) :
    (a.sub b).eval v = a.eval v - b.eval v := by
  simp [Affine.sub, Affine.eval, sub_eq_add_neg]

private def Affine.root {ι : Type*} (a : Affine.{w, _} (ι ⊕ Unit)) : Affine.{w, _} ι :=
  .scale (-a.split.2⁻¹) a.split.1

/-- Truth of a strict affine inequality in one variable is determined by its root. -/
private theorem Affine.test_congr {ι : Type*} (a : Affine.{w, _} (ι ⊕ Unit))
    (v : ι → G.{w}) (x y : G.{w})
    (h : a.split.2 ≠ 0 → (x < a.root.eval v ↔ y < a.root.eval v) ∧
      (a.root.eval v < x ↔ a.root.eval v < y)) :
    a.eval (Sum.elim v (fun _ => x)) < 0 ↔ a.eval (Sum.elim v (fun _ => y)) < 0 := by
  rw [a.eval_split, a.eval_split]
  by_cases hc : a.split.2 = 0
  · simp [hc]
  have hr : a.split.2 • a.root.eval v = -a.split.1.eval v := by
    rw [Affine.root, Affine.eval, smul_smul, mul_neg, mul_inv_cancel₀ hc, neg_smul, one_smul]
  have htest (z : G.{w}) :
      a.split.1.eval v + a.split.2 • z < 0 ↔ a.split.2 • z < a.split.2 • a.root.eval v := by
    rw [hr]
    calc
      _ ↔ a.split.1.eval v + a.split.2 • z < a.split.1.eval v + -a.split.1.eval v := by
        rw [add_neg_cancel]
      _ ↔ _ := add_lt_add_iff_left _
  rw [htest, htest]
  rcases lt_or_gt_of_ne hc with hc' | hc'
  · rw [smul_lt_smul_iff_of_neg_left hc', smul_lt_smul_iff_of_neg_left hc']
    exact (h hc).2
  · rw [smul_lt_smul_iff_of_pos_left hc', smul_lt_smul_iff_of_pos_left hc']
    exact (h hc).1

/-- Boolean combinations of strict affine inequalities. -/
private inductive Semi.{i} (ι : Type i)
  | bot : Semi ι
  | lt : Affine.{w, _} ι → Semi ι
  | imp : Semi ι → Semi ι → Semi ι
  | and : Semi ι → Semi ι → Semi ι

private def Semi.eval {ι : Type*} (v : ι → G.{w}) : Semi.{w, _} ι → Prop
  | .bot => False
  | .lt a => a.eval v < 0
  | .imp p q => p.eval v → q.eval v
  | .and p q => p.eval v ∧ q.eval v

private def Semi.eq {ι : Type*} (a b : Affine.{w, _} ι) : Semi.{w, _} ι :=
  .and (.imp (.lt (a.sub b)) .bot) (.imp (.lt (b.sub a)) .bot)

@[simp] private theorem Semi.eval_eq {ι : Type*} (a b : Affine.{w, _} ι) (v : ι → G.{w}) :
    (Semi.eq a b).eval v ↔ a.eval v = b.eval v := by
  simp only [Semi.eq, Semi.eval, Affine.eval_sub, sub_lt_zero]
  exact ⟨fun h => le_antisymm (le_of_not_gt h.2) (le_of_not_gt h.1),
    fun h => ⟨not_lt_of_ge h.ge, not_lt_of_ge h.le⟩⟩

private def Semi.subst {ι κ : Type*} (f : ι → Affine.{w, _} κ) : Semi.{w, _} ι → Semi.{w, _} κ
  | .bot => .bot
  | .lt a => .lt (a.subst f)
  | .imp p q => .imp (p.subst f) (q.subst f)
  | .and p q => .and (p.subst f) (q.subst f)

@[simp] private theorem Semi.eval_subst {ι κ : Type*} (p : Semi.{w, _} ι)
    (f : ι → Affine.{w, _} κ) (v : κ → G.{w}) :
    (p.subst f).eval v ↔ p.eval (fun i => (f i).eval v) := by
  induction p <;> simp [Semi.subst, Semi.eval, *]

private def Semi.roots {ι : Type*} : Semi.{w, _} (ι ⊕ Unit) → List (Affine.{w, _} ι)
  | .bot => []
  | .lt a => if a.split.2 = 0 then [] else [a.root]
  | .imp p q | .and p q => p.roots ++ q.roots

private theorem Semi.eval_congr {ι : Type*} (p : Semi.{w, _} (ι ⊕ Unit))
    (v : ι → G.{w}) (x y : G.{w})
    (h : ∀ r ∈ p.roots, (x < r.eval v ↔ y < r.eval v) ∧
      (r.eval v < x ↔ r.eval v < y)) :
    p.eval (Sum.elim v (fun _ => x)) ↔ p.eval (Sum.elim v (fun _ => y)) := by
  induction p with
  | bot => rfl
  | lt a =>
    exact a.test_congr v x y fun hc => h a.root (by simp [Semi.roots, hc])
  | imp p q hp hq =>
    exact imp_congr (hp fun r hr => h r (by simp [Semi.roots, hr]))
      (hq fun r hr => h r (by simp [Semi.roots, hr]))
  | and p q hp hq =>
    exact and_congr (hp fun r hr => h r (by simp [Semi.roots, hr]))
      (hq fun r hr => h r (by simp [Semi.roots, hr]))

private def lowerSample {ι : Type*} (a : Affine.{w, _} ι) : Affine.{w, _} ι := .add a (.const (-small))
private def upperSample {ι : Type*} (a : Affine.{w, _} ι) : Affine.{w, _} ι := .add a (.const small)
private def midpoint {ι : Type*} (a b : Affine.{w, _} ι) : Affine.{w, _} ι := .scale (1 / 2) (.add a b)

private theorem between_mid (a b : G.{w}) (h : a < b) :
    a < (1 / 2 : ℚ) • (a + b) ∧ (1 / 2 : ℚ) • (a + b) < b := by
  have left (x : G.{w}) : (1 / 2 : ℚ) • (x + x) = x := by
    rw [← two_smul ℚ, smul_smul]
    norm_num
  constructor
  · conv_lhs => rw [← left a]
    exact smul_lt_smul_of_pos_left (add_lt_add_right h a) (by norm_num)
  · conv_rhs => rw [← left b]
    exact smul_lt_smul_of_pos_left (add_lt_add_left h b) (by norm_num)

/-- Roots and a sample point in each open interval between consecutive roots. -/
private def samples {ι : Type*} (rs : List (Affine.{w, _} ι)) : List (Affine.{w, _} ι) :=
  .const 0 :: (rs ++ rs.map lowerSample ++ rs.map upperSample ++ rs.flatMap fun a => rs.map (midpoint a))

private theorem exists_sample {ι : Type*} (rs : List (Affine.{w, _} ι)) (v : ι → G.{w}) (x : G.{w}) :
    ∃ w ∈ samples rs, ∀ r ∈ rs,
      (x < r.eval v ↔ w.eval v < r.eval v) ∧ (r.eval v < x ↔ r.eval v < w.eval v) := by
  classical
  let s := rs.toFinset.image (Affine.eval v)
  have hs (y : G.{w}) : y ∈ s ↔ ∃ r ∈ rs, r.eval v = y := by simp [s]
  have hroot (r : Affine.{w, _} ι) (hr : r ∈ rs) : r.eval v ∈ s := (hs _).mpr ⟨r, hr, rfl⟩
  by_cases hx : x ∈ s
  · obtain ⟨r, hr, he⟩ := (hs x).mp hx
    exact ⟨r, by simp [samples, hr], by simp [he]⟩
  let l := s.filter (· < x)
  let u := s.filter (x < ·)
  have bounds (w : G.{w})
      (hl : ∀ y ∈ l, y < w) (hu : ∀ y ∈ u, w < y) (r : Affine.{w, _} ι) (hr : r ∈ rs) :
      (x < r.eval v ↔ w < r.eval v) ∧ (r.eval v < x ↔ r.eval v < w) := by
    have hne : r.eval v ≠ x := fun h => hx (h ▸ hroot r hr)
    rcases lt_or_gt_of_ne hne with h | h
    · have h' := hl _ (Finset.mem_filter.mpr ⟨hroot r hr, h⟩)
      simp [h, h', h.asymm, h'.asymm]
    · have h' := hu _ (Finset.mem_filter.mpr ⟨hroot r hr, h⟩)
      simp [h, h', h.asymm, h'.asymm]
  by_cases hl : l.Nonempty
  · obtain ⟨a, ha, ea⟩ := (hs _).mp (Finset.mem_filter.mp (Finset.max'_mem l hl)).1
    have hal : ∀ y ∈ l, y ≤ a.eval v := fun y hy => ea.symm ▸ Finset.le_max' l y hy
    have hax : a.eval v < x := ea.symm ▸ (Finset.mem_filter.mp (Finset.max'_mem l hl)).2
    by_cases hu : u.Nonempty
    · obtain ⟨b, hb, eb⟩ := (hs _).mp (Finset.mem_filter.mp (Finset.min'_mem u hu)).1
      have hbu : ∀ y ∈ u, b.eval v ≤ y := fun y hy => eb.symm ▸ Finset.min'_le u y hy
      have hxb : x < b.eval v := eb.symm ▸ (Finset.mem_filter.mp (Finset.min'_mem u hu)).2
      obtain ⟨h₁, h₂⟩ := between_mid _ _ (hax.trans hxb)
      refine ⟨midpoint a b, ?_, bounds _ (fun y hy => (hal y hy).trans_lt h₁)
        (fun y hy => h₂.trans_le (hbu y hy))⟩
      simp only [samples, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap]
      exact Or.inr (Or.inr ⟨a, ha, b, hb, rfl⟩)
    · refine ⟨upperSample a, ?_, bounds _ (fun y hy => (hal y hy).trans_lt ?_)
        (fun y hy => (hu ⟨y, hy⟩).elim)⟩
      · simp [samples, ha, List.mem_map_of_mem]
      · exact lt_add_of_pos_right _ small_pos
  · by_cases hu : u.Nonempty
    · obtain ⟨b, hb, eb⟩ := (hs _).mp (Finset.mem_filter.mp (Finset.min'_mem u hu)).1
      have hbu : ∀ y ∈ u, b.eval v ≤ y := fun y hy => eb.symm ▸ Finset.min'_le u y hy
      refine ⟨lowerSample b, ?_, bounds _ (fun y hy => (hl ⟨y, hy⟩).elim)
        (fun y hy => LT.lt.trans_le ?_ (hbu y hy))⟩
      · simp [samples, hb, List.mem_map_of_mem]
      · exact add_lt_of_neg_right _ (neg_lt_zero.mpr small_pos)
    · exact ⟨.const 0, by simp [samples],
        bounds _ (fun y hy => (hl ⟨y, hy⟩).elim) (fun y hy => (hu ⟨y, hy⟩).elim)⟩

private def Semi.conj {ι : Type*} : List (Semi.{w, _} ι) → Semi.{w, _} ι
  | [] => .imp .bot .bot
  | p :: ps => .and p (Semi.conj ps)

@[simp] private theorem Semi.eval_conj {ι : Type*} (ps : List (Semi.{w, _} ι)) (v : ι → G.{w}) :
    (Semi.conj ps).eval v ↔ ∀ p ∈ ps, p.eval v := by
  induction ps <;> simp [Semi.conj, Semi.eval, *]

private def Semi.all {ι : Type*} (p : Semi.{w, _} (ι ⊕ Unit)) : Semi.{w, _} ι :=
  Semi.conj ((samples p.roots).map fun a => p.subst (Sum.elim Affine.var (fun _ => a)))

private theorem Semi.eval_all {ι : Type*} (p : Semi.{w, _} (ι ⊕ Unit)) (v : ι → G.{w}) :
    p.all.eval v ↔ ∀ z : G.{w}, p.eval (Sum.elim v (fun _ => z)) := by
  have he (a : Affine.{w, _} ι) :
      (fun i => ((Sum.elim Affine.var (fun _ : Unit => a)) i).eval v) =
        Sum.elim v (fun _ => a.eval v) := by
    funext i
    cases i <;> rfl
  simp only [Semi.all, Semi.eval_conj, List.forall_mem_map, Semi.eval_subst, he]
  constructor
  · intro h z
    obtain ⟨w, hw, hz⟩ := exists_sample p.roots v z
    exact (p.eval_congr v z (w.eval v) hz).mpr (h w hw)
  · exact fun h a _ => h (a.eval v)

/-- Use the relational presentation of the pure ordered group language. -/
private inductive GroupRel : ℕ → Type v
  | add : GroupRel 3
  | lt : GroupRel 2

private def groupLanguage : Language.{u, v} := ⟨fun _ => PEmpty, GroupRel⟩

private def groupRelMap : ∀ {n}, GroupRel n → (Fin n → G.{w}) → Prop
  | _, .add, v => v 0 + v 1 = v 2
  | _, .lt, v => v 0 < v 1

private instance : groupLanguage.Structure G.{w} where
  funMap f := f.elim
  RelMap := groupRelMap

private def termAffine {ι : Type*} : groupLanguage.Term ι → Affine.{w, _} ι
  | .var i => .var i
  | .func f _ => f.elim

@[simp] private theorem eval_termAffine {ι : Type*} (t : groupLanguage.Term ι) (v : ι → G.{w}) :
    (termAffine t).eval v = t.realize v := by
  cases t with
  | var => rfl
  | func f _ => exact f.elim

private def splitLast {ι : Type*} {n : ℕ} : ι ⊕ Fin (n + 1) → (ι ⊕ Fin n) ⊕ Unit
  | .inl i => .inl (.inl i)
  | .inr i => Fin.lastCases (.inr ()) (fun j => .inl (.inr j)) i

private theorem eval_splitLast {ι : Type*} {n : ℕ} (v : ι → G.{w}) (xs : Fin n → G.{w}) (z : G.{w}) :
    (fun i => (Affine.var (splitLast i)).eval (Sum.elim (Sum.elim v xs) (fun _ => z))) =
      Sum.elim v (Fin.snoc xs z) := by
  funext i
  rcases i with i | i
  · rfl
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [splitLast, Affine.eval]
    · simp [splitLast, Affine.eval]

private theorem represent_formula {ι : Type*} {n : ℕ} (φ : groupLanguage.BoundedFormula ι n) :
    ∃ p : Semi.{w, _} (ι ⊕ Fin n), ∀ (v : ι → G.{w}) (xs : Fin n → G.{w}),
      φ.Realize v xs ↔ p.eval (Sum.elim v xs) := by
  induction φ with
  | falsum => exact ⟨.bot, fun _ _ => Iff.rfl⟩
  | equal a b =>
    exact ⟨Semi.eq (termAffine a) (termAffine b), fun v xs => by
      simp [BoundedFormula.Realize]⟩
  | @rel n k R ts =>
    change GroupRel k at R
    cases R with
    | add =>
      refine ⟨Semi.eq (.add (termAffine (ts 0)) (termAffine (ts 1))) (termAffine (ts 2)),
        fun v xs => ?_⟩
      change ((ts 0).realize (Sum.elim v xs) + (ts 1).realize (Sum.elim v xs) =
        (ts 2).realize (Sum.elim v xs)) ↔ _
      simp [Affine.eval]
    | lt =>
      refine ⟨.lt ((termAffine (ts 0)).sub (termAffine (ts 1))), fun v xs => ?_⟩
      change (ts 0).realize (Sum.elim v xs) < (ts 1).realize (Sum.elim v xs) ↔ _
      simp [Semi.eval]
  | imp φ ψ hφ hψ =>
    obtain ⟨p, hp⟩ := hφ
    obtain ⟨q, hq⟩ := hψ
    exact ⟨.imp p q, fun v xs => imp_congr (hp v xs) (hq v xs)⟩
  | all φ hφ =>
    obtain ⟨p, hp⟩ := hφ
    refine ⟨(p.subst fun i => .var (splitLast i)).all, fun v xs => ?_⟩
    simp only [BoundedFormula.Realize, Semi.eval_all, Semi.eval_subst, eval_splitLast, hp]

/-- Every unary definable set has constant membership on each open interval between
its finitely many thresholds. -/
private theorem unary_thresholds {S : Set G.{w}} (hS : (univ : Set G.{w}).Definable₁ groupLanguage S) :
    ∃ rs : Finset G.{w}, ∀ x y : G.{w},
      (∀ r ∈ rs, (x < r ↔ y < r) ∧ (r < x ↔ r < y)) → (x ∈ S ↔ y ∈ S) := by
  classical
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hS
  obtain ⟨p, hp⟩ := represent_formula φ
  let f : ((univ : Set G.{w}) ⊕ Fin 1) ⊕ Fin 0 → Affine.{w, _} (Unit ⊕ Unit)
    | .inl (.inl a) => .const a
    | .inl (.inr _) => .var (.inr ())
    | .inr i => i.elim0
  let q := p.subst f
  let v : Unit → G.{w} := fun _ => 0
  have eq (z : G.{w}) : z ∈ S ↔ q.eval (Sum.elim v (fun _ => z)) := by
    have hf : (fun i => (f i).eval (Sum.elim v (fun _ => z))) =
        Sum.elim (Sum.elim Subtype.val (fun _ => z)) Fin.elim0 := by
      funext i
      rcases i with (a | j) | j
      · rfl
      · rfl
      · exact j.elim0
    have hφz := Set.ext_iff.mp hφ (fun _ => z)
    exact hφz.trans ((hp _ Fin.elim0).trans ((Semi.eval_subst p f _).trans (by rw [hf])).symm)
  refine ⟨q.roots.toFinset.image (Affine.eval v), fun x y h => ?_⟩
  rw [eq, eq]
  exact q.eval_congr v x y fun r hr =>
    h _ (Finset.mem_image.mpr ⟨r, List.mem_toFinset.mpr hr, rfl⟩)

private theorem complete : DefinablyComplete G.{w} groupLanguage := by
  classical
  intro S hS hne hbd
  obtain ⟨rs, hcell⟩ := unary_thresholds hS
  obtain ⟨b, hb⟩ := hbd
  have hroot (x : G.{w}) (hx : x ∈ S) : ∃ r ∈ rs, x ≤ r := by
    by_contra! h
    let y := max x b + small
    have hy : max x b < y := lt_add_of_pos_right _ small_pos
    have hxy := (le_max_left x b).trans_lt hy
    have hby := (le_max_right x b).trans_lt hy
    have hyS : y ∈ S := (hcell x y (fun r hr => by
      have hrx := h r hr
      have hry := hrx.trans hxy
      simp [hrx, hry, hrx.asymm, hry.asymm])).mp hx
    exact hby.not_ge (hb hyS)
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r₀, hr₀, _⟩ := hroot x₀ hx₀
  let us := rs.filter (· ∈ upperBounds S)
  have hu : us.Nonempty := by
    have hn : rs.Nonempty := ⟨r₀, hr₀⟩
    refine ⟨rs.max' hn, Finset.mem_filter.mpr ⟨Finset.max'_mem rs hn, ?_⟩⟩
    intro x hx
    obtain ⟨r, hr, hxr⟩ := hroot x hx
    exact hxr.trans (Finset.le_max' rs r hr)
  let c := us.min' hu
  have hc := (Finset.mem_filter.mp (Finset.min'_mem us hu) : c ∈ rs ∧ c ∈ upperBounds S)
  refine ⟨c, hc.2, fun b hb => ?_⟩
  by_contra! hbc
  let ls := rs.filter (· < c)
  have hleft : ∃ x ∈ S, ∀ r ∈ ls, r < x := by
    by_cases hl : ls.Nonempty
    · let d := ls.max' hl
      have hd := (Finset.mem_filter.mp (Finset.max'_mem ls hl) : d ∈ rs ∧ d < c)
      have hnot : d ∉ upperBounds S := fun h =>
        hd.2.not_ge (Finset.min'_le us d (Finset.mem_filter.mpr ⟨hd.1, h⟩))
      simp only [upperBounds, mem_ofPred_eq, not_forall, not_le, exists_prop] at hnot
      obtain ⟨x, hx, hdx⟩ := hnot
      exact ⟨x, hx, fun r hr => (Finset.le_max' ls r hr).trans_lt hdx⟩
    · exact ⟨x₀, hx₀, fun r hr => (hl ⟨r, hr⟩).elim⟩
  obtain ⟨x, hx, hxl⟩ := hleft
  obtain ⟨y, hby, hyc⟩ := exists_between hbc
  have hxy := (hb hx).trans_lt hby
  have hyS : y ∈ S := (hcell x y (fun r hr => by
    rcases lt_or_ge r c with hrc | hcr
    · have hrx := hxl r (Finset.mem_filter.mpr ⟨hr, hrc⟩)
      have hry := hrx.trans hxy
      simp [hrx, hry, hrx.asymm, hry.asymm]
    · have hyr := hyc.trans_le hcr
      have hxr := hxy.trans hyr
      simp [hxr, hyr, hxr.asymm, hyr.asymm])).mp hx
  exact hby.not_ge (hb hyS)

private theorem finite_of_definable_discrete {S : Set G.{w}}
    (hS : (univ : Set G.{w}).Definable₁ groupLanguage S) (hd : IsDiscrete S) : S.Finite := by
  classical
  obtain ⟨rs, hcell⟩ := unary_thresholds hS
  refine rs.finite_toSet.subset fun x hx => ?_
  change x ∈ rs
  by_contra hxr
  obtain ⟨U, ho, he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd x hx
  have hxU : x ∈ U ∩ S := he.symm ▸ Set.mem_singleton x
  obtain ⟨a, b, hxab, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hxU.1)
  let us := insert b (rs.filter (x < ·))
  have hu : us.Nonempty := ⟨b, Finset.mem_insert_self b _⟩
  let c := us.min' hu
  have hc : x < c := by
    rcases Finset.mem_insert.mp (Finset.min'_mem us hu) with h | h
    · change x < us.min' hu
      rw [h]
      exact hxab.2
    · exact (Finset.mem_filter.mp h).2
  obtain ⟨y, hxy, hyc⟩ := exists_between hc
  have hyS := (hcell x y (fun r hr => by
    have hne : r ≠ x := fun h => hxr (h ▸ hr)
    rcases lt_or_gt_of_ne hne with hrx | hxr
    · have hry := hrx.trans hxy
      simp [hrx, hry, hrx.asymm, hry.asymm]
    · have hcr : c ≤ r := Finset.min'_le us r
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hr, hxr⟩))
      have hyr := hyc.trans_le hcr
      simp [hxr, hyr, hxr.asymm, hyr.asymm])).mp hx
  have hyU := hab ⟨hxab.1.trans hxy, hyc.trans_le (Finset.min'_le us b
    (Finset.mem_insert_self b _))⟩
  exact hxy.ne (Set.mem_singleton_iff.mp (he ▸ (show y ∈ U ∩ S from ⟨hyU, hyS⟩))).symm

private theorem ordered_group_definable : OrderedGroupDefinable G.{w} groupLanguage := by
  constructor
  · apply Set.Definable.mono (A := (∅ : Set G.{w})) (B := univ) _ (Set.empty_subset _)
    apply Set.empty_definable_iff.mpr
    exact ⟨Relations.formula GroupRel.add (fun i => .var i), by ext v; rfl⟩
  · apply Set.Definable.mono (A := (∅ : Set G.{w})) (B := univ) _ (Set.empty_subset _)
    apply Set.empty_definable_iff.mpr
    exact ⟨Relations.formula GroupRel.lt (fun i => .var i), by ext v; rfl⟩

private def cover : Set (G.{w} × G.{w}) := {p | p.2 < p.1 + small ∧ p.1 < p.2 + small}

private def ltAdd {ι : Type*} (x y e : ι) : groupLanguage.Formula ι :=
  ((Relations.boundedFormula GroupRel.add ![.var (.inl y), .var (.inl e), .var (.inr 0)]) ⊓
    (Relations.boundedFormula GroupRel.lt ![.var (.inl x), .var (.inr 0)])).ex

@[simp] private theorem realize_ltAdd {ι : Type*} (x y e : ι) (v : ι → G.{w}) :
    (ltAdd x y e).Realize v ↔ v x < v y + v e := by
  rw [ltAdd, Formula.Realize, BoundedFormula.realize_ex]
  simp only [BoundedFormula.realize_inf]
  change (∃ a : G.{w}, v y + v e = a ∧ v x < a) ↔ _
  simp

private theorem cover_definable : (univ : Set G.{w}).Definable₂ groupLanguage cover := by
  apply Set.definable_iff_exists_formula_sum.mpr
  let e : (univ : Set G.{w}) := ⟨small, mem_univ _⟩
  refine ⟨ltAdd (.inr 1) (.inr 0) (.inl e) ⊓
    ltAdd (.inr 0) (.inr 1) (.inl e), ?_⟩
  ext v
  simp [cover, e]

private theorem cover_open (a : G.{w}) : IsOpen {x : G.{w} | (a, x) ∈ cover} := by
  have he : {x : G.{w} | (a, x) ∈ cover} = Ioo (a - small) (a + small) := by
    ext x
    change (x < a + small ∧ a < x + small) ↔ a - small < x ∧ x < a + small
    rw [sub_lt_iff_lt_add, and_comm]
  rw [he]
  exact isOpen_Ioo

private def rightEnd : G.{w} := ULift.up (toLex (1, 0))

private theorem no_subcover (P : Set G.{w}) (hp : P.Finite) :
    ¬ (∀ x ∈ Icc (0 : G.{w}) rightEnd, ∃ a ∈ P, (a, x) ∈ cover) := by
  intro hc
  let proj : G.{w} → ℚ := fun a => (ofLex a.down).1
  have hi : (Ioo (0 : ℚ) 1).Infinite := Set.Ioo_infinite zero_lt_one
  obtain ⟨r, hr, hrP⟩ := (hi.sdiff (hp.image proj)).nonempty
  let x : G.{w} := ULift.up (toLex (r, 0))
  have hx : x ∈ Icc (0 : G.{w}) rightEnd := ⟨Prod.Lex.le_iff.mpr (Or.inl hr.1),
    Prod.Lex.le_iff.mpr (Or.inl hr.2)⟩
  obtain ⟨a, ha, hax⟩ := hc x hx
  have h₁ : proj x ≤ proj a := by
    have h : proj x ≤ proj (a + small) := Prod.Lex.monotone_fst_ofLex (show x.down ≤ (a + small).down from hax.1.le)
    simpa [proj, small] using h
  have h₂ : proj a ≤ proj x := by
    have h : proj a ≤ proj (x + small) := Prod.Lex.monotone_fst_ofLex (show a.down ≤ (x + small).down from hax.2.le)
    simpa [proj, small] using h
  exact hrP ⟨a, ha, le_antisymm h₂ h₁⟩

end OMA.S_mo_295163

open OMA.S_mo_295163 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295163.main) := by
  intro h
  obtain ⟨P, hp, hc⟩ := h G groupLanguage ordered_group_definable complete 0 rightEnd
    cover cover_definable cover_open
    (fun x _ => ⟨x, lt_add_of_pos_right x small_pos, lt_add_of_pos_right x small_pos⟩)
  exact no_subcover P (finite_of_definable_discrete hp.1 hp.2.2.2.2) hc
