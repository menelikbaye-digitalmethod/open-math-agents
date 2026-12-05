import OMAStatements.S_mo_510072
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Ring

open scoped BigOperators commutatorElement

namespace OMA.S_mo_510072

noncomputable section

variable {α Q : Type*} [Group Q]

private abbrev EdgeFlow (Q α : Type*) := (Q × α) →₀ ℤ

private def translate (q : Q) : EdgeFlow Q α ≃+ EdgeFlow Q α :=
  Finsupp.domCongr ((Equiv.mulLeft q).prodCongr (Equiv.refl α))

private theorem translate_apply (q : Q) (c : EdgeFlow Q α) (e : Q × α) :
    translate q c e = c (q⁻¹ * e.1, e.2) := by
  rw [translate, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  rfl

private theorem translate_one (c : EdgeFlow Q α) : translate (1 : Q) c = c := by
  ext e
  simp [translate_apply]

private theorem translate_mul (q r : Q) (c : EdgeFlow Q α) :
    translate (q * r) c = translate q (translate r c) := by
  ext e
  simp [translate_apply, mul_assoc]

private theorem translate_single (q : Q) (e : Q × α) (z : ℤ) :
    translate q (Finsupp.single e z) = Finsupp.single (q * e.1, e.2) z := by
  rw [translate, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
  rfl

private def action (Q α : Type*) [Group Q] : Q →* MulAut (Multiplicative (EdgeFlow Q α)) where
  toFun q :=
    { toEquiv := (translate q : EdgeFlow Q α ≃+ _).toEquiv
      map_mul' := (translate q : EdgeFlow Q α ≃+ _).map_add }
  map_one' := MulEquiv.ext translate_one
  map_mul' q r := MulEquiv.ext (translate_mul q r)

private def pathHom (f : FreeGroup α →* Q) :
    FreeGroup α →* Multiplicative (EdgeFlow Q α) ⋊[action Q α] Q :=
  FreeGroup.lift fun a =>
    ⟨Multiplicative.ofAdd (Finsupp.single (1, a) 1), f (FreeGroup.of a)⟩

private theorem path_right (f : FreeGroup α →* Q) (x : FreeGroup α) :
    (pathHom f x).right = f x := by
  have h : SemidirectProduct.rightHom.comp (pathHom f) = f :=
    FreeGroup.ext_hom _ _ (fun a => by simp [pathHom, SemidirectProduct.rightHom])
  exact DFunLike.congr_fun h x

private def flow (f : FreeGroup α →* Q) (x : FreeGroup α) : EdgeFlow Q α :=
  (pathHom f x).left.toAdd

private theorem flow_one (f : FreeGroup α →* Q) : flow f 1 = 0 := by
  simp [flow]

private theorem flow_mul (f : FreeGroup α →* Q) (x y : FreeGroup α) :
    flow f (x * y) = flow f x + translate (f x) (flow f y) := by
  rw [flow, map_mul, SemidirectProduct.mul_left, path_right]
  rfl

private theorem flow_inv (f : FreeGroup α →* Q) (x : FreeGroup α) :
    flow f x⁻¹ = -translate (f x)⁻¹ (flow f x) := by
  rw [flow, map_inv, SemidirectProduct.inv_left, path_right]
  exact map_neg (translate (f x)⁻¹ : EdgeFlow Q α ≃+ _) _

private theorem flow_of (f : FreeGroup α →* Q) (a : α) :
    flow f (FreeGroup.of a) = Finsupp.single (1, a) 1 := by
  simp [flow, pathHom]

-- A choice of representatives lets a path be rewritten as a product of elements of the kernel.
private def pathLoop (f : FreeGroup α →* Q) (t : Q → FreeGroup α)
    (ht : Function.RightInverse t f) (q : Q) (x : FreeGroup α) : f.ker :=
  ⟨t q * x * (t (q * f x))⁻¹, by
    simp only [MonoidHom.mem_ker, map_mul, map_inv, ht q, ht (q * f x), mul_inv_cancel]⟩

private theorem pathLoop_mul (f : FreeGroup α →* Q) (t : Q → FreeGroup α)
    (ht : Function.RightInverse t f) (q : Q) (x y : FreeGroup α) :
    pathLoop f t ht q (x * y) =
      pathLoop f t ht q x * pathLoop f t ht (q * f x) y := by
  apply Subtype.ext
  change t q * (x * y) * (t (q * f (x * y)))⁻¹ =
    (t q * x * (t (q * f x))⁻¹) * (t (q * f x) * y * (t ((q * f x) * f y))⁻¹)
  simp [mul_assoc]

private theorem pathLoop_one (f : FreeGroup α →* Q) (t : Q → FreeGroup α)
    (ht : Function.RightInverse t f) (q : Q) : pathLoop f t ht q 1 = 1 := by
  apply Subtype.ext
  change t q * 1 * (t (q * f 1))⁻¹ = 1
  simp

private theorem pathLoop_inv (f : FreeGroup α →* Q) (t : Q → FreeGroup α)
    (ht : Function.RightInverse t f) (q : Q) (x : FreeGroup α) :
    pathLoop f t ht q x⁻¹ = (pathLoop f t ht (q * (f x)⁻¹) x)⁻¹ := by
  have h := pathLoop_mul f t ht q x⁻¹ x
  rw [inv_mul_cancel, pathLoop_one, map_inv] at h
  exact eq_inv_of_mul_eq_one_left h.symm

private def decode (f : FreeGroup α →* Q) (t : Q → FreeGroup α)
    (ht : Function.RightInverse t f) : EdgeFlow Q α →+ Additive (Abelianization f.ker) :=
  Finsupp.liftAddHom fun e =>
    { toFun := fun z => z • Additive.ofMul (Abelianization.of (pathLoop f t ht e.1 (FreeGroup.of e.2)))
      map_zero' := zero_zsmul _
      map_add' := fun m n => add_zsmul _ m n }

private theorem decode_single (f : FreeGroup α →* Q) (t : Q → FreeGroup α)
    (ht : Function.RightInverse t f) (q : Q) (a : α) :
    decode f t ht (Finsupp.single (q, a) 1) =
      Additive.ofMul (Abelianization.of (pathLoop f t ht q (FreeGroup.of a))) := by
  classical
  simp [decode]

private theorem decode_flow (f : FreeGroup α →* Q) (t : Q → FreeGroup α)
    (ht : Function.RightInverse t f) (x : FreeGroup α) (q : Q) :
    decode f t ht (translate q (flow f x)) =
      Additive.ofMul (Abelianization.of (pathLoop f t ht q x)) := by
  induction x using FreeGroup.induction_on generalizing q with
  | C1 => simp [flow_one, pathLoop_one]
  | of a => simpa [flow_of, translate_single] using decode_single f t ht q a
  | inv_of a ih =>
    rw [flow_inv, map_neg, map_neg, ← translate_mul, ih, pathLoop_inv, map_inv]
    rfl
  | mul x y hx hy =>
    rw [flow_mul, map_add, map_add, ← translate_mul, hx, hy, pathLoop_mul, map_mul]
    rfl

private theorem pathHom_eq_one_iff (f : FreeGroup α →* Q) (hf : Function.Surjective f)
    (x : FreeGroup α) :
    pathHom f x = 1 ↔ x ∈ ⁅f.ker, f.ker⁆ := by
  rw [← f.ker.map_subtype_commutator]
  constructor
  · intro hx
    have hfx : f x = 1 := by rw [← path_right, hx]; rfl
    have hc : flow f x = 0 := by rw [flow, hx]; rfl
    classical
    let t : Q → FreeGroup α := fun q => if q = 1 then 1 else Function.surjInv hf q
    have ht : Function.RightInverse t f := by
      intro q
      by_cases hq : q = 1
      · simp [t, hq]
      · simp [t, hq, Function.rightInverse_surjInv hf q]
    let k := pathLoop f t ht 1 x
    have hk : (k : FreeGroup α) = x := by
      change t 1 * x * (t (1 * f x))⁻¹ = x
      simp [t, hfx]
    have hz := decode_flow f t ht x 1
    rw [hc, map_zero, map_zero] at hz
    have hab : Abelianization.of k = 1 := hz.symm
    refine ⟨k, ?_, hk⟩
    rw [← Abelianization.ker_of]
    exact hab
  · rintro ⟨k, hk, rfl⟩
    let hom : f.ker →* Multiplicative (EdgeFlow Q α) :=
      { toFun := fun z => Multiplicative.ofAdd (flow f (z : FreeGroup α))
        map_one' := flow_one f
        map_mul' := fun a b => by
          change flow f ((a : FreeGroup α) * (b : FreeGroup α)) =
            flow f (a : FreeGroup α) + flow f (b : FreeGroup α)
          rw [flow_mul, MonoidHom.mem_ker.mp a.prop, translate_one] }
    have hz : hom k = 1 := Abelianization.commutator_subset_ker hom hk
    apply SemidirectProduct.ext
    · exact hz
    · rw [path_right, SemidirectProduct.one_right]
      exact k.prop


private theorem quotient_compare {α : Type*} (N : Subgroup (FreeGroup α)) [N.Normal]
    (x y : FreeGroup α) :
    QuotientGroup.mk' ⁅N, N⁆ x = QuotientGroup.mk' ⁅N, N⁆ y ↔
      QuotientGroup.mk' N x = QuotientGroup.mk' N y ∧
        flow (QuotientGroup.mk' N) x = flow (QuotientGroup.mk' N) y := by
  let f := QuotientGroup.mk' N
  let g := QuotientGroup.mk' ⁅N, N⁆
  change g x = g y ↔ f x = f y ∧ flow f x = flow f y
  have hf : f.ker = N := QuotientGroup.ker_mk' N
  calc
    g x = g y ↔ g (x * y⁻¹) = 1 := by rw [map_mul, map_inv, mul_inv_eq_one]
    _ ↔ x * y⁻¹ ∈ ⁅N, N⁆ := QuotientGroup.eq_one_iff _
    _ ↔ pathHom f (x * y⁻¹) = 1 := by
      rw [pathHom_eq_one_iff f (QuotientGroup.mk'_surjective N), hf]
    _ ↔ pathHom f x = pathHom f y := by rw [map_mul, map_inv, mul_inv_eq_one]
    _ ↔ _ := by
      constructor
      · intro h
        exact ⟨by simpa only [path_right] using congrArg SemidirectProduct.right h,
          congrArg (fun z => z.left.toAdd) h⟩
      · rintro ⟨hr, hc⟩
        exact SemidirectProduct.ext hc (by simpa only [path_right] using hr)

variable {α Q : Type*} [Group Q]

private def wordArray (w : List (α × Bool)) : Vector (α × Bool) w.length :=
  ⟨w.toArray, List.size_toArray⟩

private theorem tabulate_get {β : Type*} {n : ℕ} (f : Fin n → Counted β) (i : ℕ) (hi : i < n) :
    (tabulate f).value[i] = (f ⟨i, hi⟩).value := by
  simp [tabulate]

private def prefixWord (w : List (α × Bool)) (i : Fin (w.length + 1)) : FreeGroup α :=
  FreeGroup.mk (w.take i.val)

private def pathEdge (f : FreeGroup α →* Q) (w : List (α × Bool)) (j : Fin w.length) :
    Q × α :=
  (f (prefixWord w (positiveSource (w.get j).2 j)), (w.get j).1)

private theorem prefixWord_succ (w : List (α × Bool)) (j : Fin w.length) :
    prefixWord w j.succ = prefixWord w j.castSucc * FreeGroup.mk [w.get j] := by
  simp only [prefixWord, Fin.val_succ, Fin.val_castSucc, FreeGroup.mul_mk]
  rw [List.take_succ_eq_append_getElem j.isLt, List.get_eq_getElem]

private theorem flow_prefix_succ (f : FreeGroup α →* Q) (w : List (α × Bool))
    (j : Fin w.length) :
    flow f (prefixWord w j.succ) =
      flow f (prefixWord w j.castSucc) + Finsupp.single (pathEdge f w j) (edgeSign (w.get j).2) := by
  have hstep := prefixWord_succ w j
  rw [hstep, flow_mul]
  unfold pathEdge positiveSource edgeSign
  generalize hletter : w.get j = l at hstep ⊢
  rcases l with ⟨a, b⟩
  cases b
  · simp only [Bool.false_eq_true, if_false]
    have hneg : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := rfl
    rw [hneg, hstep, hneg, map_mul, flow_inv, map_neg, ← translate_mul, flow_of,
      translate_single, mul_one, ← Finsupp.single_neg, map_inv]
  · simp only [if_true]
    change _ + translate _ (flow f (FreeGroup.of a)) = _
    rw [flow_of, translate_single, mul_one]

private theorem flow_prefix (f : FreeGroup α →* Q) (w : List (α × Bool))
    (i : Fin (w.length + 1)) :
    flow f (prefixWord w i) =
      ∑ j : Fin w.length,
        if j.val < i.val then Finsupp.single (pathEdge f w j) (edgeSign (w.get j).2) else 0 := by
  classical
  induction i using Fin.induction with
  | zero => simp [prefixWord, ← FreeGroup.one_eq_mk, flow_one]
  | succ j ih =>
    rw [flow_prefix_succ, ih]
    let term (k : Fin w.length) := Finsupp.single (pathEdge f w k) (edgeSign (w.get k).2)
    change (∑ k : Fin w.length, if k.val < j.val then term k else 0) + term j =
      ∑ k : Fin w.length, if k.val < j.val + 1 then term k else 0
    have hsingle : (∑ k : Fin w.length, if k = j then term k else 0) = term j := by simp
    rw [← hsingle, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k = j
    · subst k
      simp
    · have hne : k.val ≠ j.val := fun hh => h (Fin.ext hh)
      have hlt : k.val < j.val + 1 ↔ k.val < j.val := by omega
      simp [h, hlt]

private theorem counts_correct {α Q : Type*} [DecidableEq α] [Group Q]
    (f : FreeGroup α →* Q) (w : List (α × Bool)) (t : PrefixTable w.length)
    (ht : ∀ i j : Fin (w.length + 1),
      t[i.val][j.val] = true ↔ f (prefixWord w i) = f (prefixWord w j))
    (i : Fin (w.length + 1)) (e : Fin w.length) :
    (counts (wordArray w) t).value[i.val][e.val] = flow f (prefixWord w i) (pathEdge f w e) := by
  classical
  simp only [counts, tabulate_get, wordArray, Vector.getElem_mk, List.getElem_toArray,
    ← List.get_eq_getElem, List.sum_ofFn, flow_prefix, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.val < i.val
  · simp only [h, true_and, if_true, ht (positiveSource (w.get j).2 j) (positiveSource (w.get e).2 e),
      Finsupp.single_apply, pathEdge, Prod.mk.injEq]
    by_cases hf : f (prefixWord w (positiveSource (w.get j).2 j)) = f (prefixWord w (positiveSource (w.get e).2 e))
    <;> simp only [List.get_eq_getElem] at hf <;> simp [hf]
  · simp [h]

private theorem flow_eq_on_edges (f : FreeGroup α →* Q) (w : List (α × Bool))
    (i j : Fin (w.length + 1)) :
    (∀ e : Fin w.length,
      flow f (prefixWord w i) (pathEdge f w e) = flow f (prefixWord w j) (pathEdge f w e)) ↔
      flow f (prefixWord w i) = flow f (prefixWord w j) := by
  classical
  refine ⟨fun h => ?_, fun h e => congrArg (fun c : EdgeFlow Q α => c (pathEdge f w e)) h⟩
  ext p
  by_cases hp : ∃ e : Fin w.length, pathEdge f w e = p
  · obtain ⟨e, rfl⟩ := hp
    exact h e
  · have zero_at (k : Fin (w.length + 1)) : flow f (prefixWord w k) p = 0 := by
      rw [flow_prefix, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro e _
      by_cases he : e.val < k.val
      · simp [he, show pathEdge f w e ≠ p from fun hh => hp ⟨e, hh⟩]
      · simp [he]
    rw [zero_at i, zero_at j]

private theorem table_correct {α : Type*} [DecidableEq α] (w : List (α × Bool)) (d : ℕ)
    (i j : Fin (w.length + 1)) :
    (prefixTables (wordArray w) d).value[i.val][j.val] = true ↔
      QuotientGroup.mk' (derivedSeries (FreeGroup α) d) (prefixWord w i) =
        QuotientGroup.mk' (derivedSeries (FreeGroup α) d) (prefixWord w j) := by
  induction d generalizing i j with
  | zero =>
    change _ ↔ (QuotientGroup.mk' ⊤) (prefixWord w i) =
      (QuotientGroup.mk' ⊤) (prefixWord w j)
    simp only [prefixTables, tabulate_get, true_iff]
    exact QuotientGroup.eq.mpr (Subgroup.mem_top _)
  | succ d ih =>
    let N := derivedSeries (FreeGroup α) d
    change _ ↔ (QuotientGroup.mk' ⁅N, N⁆) (prefixWord w i) =
      (QuotientGroup.mk' ⁅N, N⁆) (prefixWord w j)
    rw [quotient_compare N]
    simp only [prefixTables, refine, tabulate_get, Bool.and_eq_true, List.all_eq_true,
      List.mem_finRange, forall_const, beq_iff_eq]
    rw [ih i j]
    simp_rw [counts_correct (QuotientGroup.mk' (derivedSeries (FreeGroup α) d)) w
      (prefixTables (wordArray w) d).value ih]
    exact and_congr_right (fun _ => flow_eq_on_edges (QuotientGroup.mk' N) w i j)

-- Refinement can only remove true entries. A repeated table is a fixed point.
private def trueEntries {n : ℕ} (t : PrefixTable n) :
    Finset (Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun e => t[e.1.val][e.2.val] = true

private theorem trueEntries_injective {n : ℕ} : Function.Injective (@trueEntries n) := by
  intro s t h
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  rw [Bool.eq_iff_iff]
  let e : Fin (n + 1) × Fin (n + 1) := (⟨i, hi⟩, ⟨j, hj⟩)
  have he : e ∈ trueEntries s ↔ e ∈ trueEntries t := by rw [h]
  simpa only [trueEntries, Finset.mem_filter, Finset.mem_univ, true_and, e] using he

private theorem refine_subset {n : ℕ} [DecidableEq α] (letters : Vector (α × Bool) n)
    (t : PrefixTable n) : trueEntries (refine letters t).value ⊆ trueEntries t := by
  intro e he
  simp only [trueEntries, Finset.mem_filter, Finset.mem_univ, true_and, refine,
    tabulate_get, Bool.and_eq_true] at he ⊢
  exact he.1

private theorem table_fixed_later {n : ℕ} [DecidableEq α] (letters : Vector (α × Bool) n)
    {d e : ℕ} (h : (prefixTables letters (d + 1)).value = (prefixTables letters d).value)
    (hde : d ≤ e) : (prefixTables letters e).value = (prefixTables letters d).value := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hde
  clear hde
  induction k with
  | zero => rfl
  | succ k ih =>
    change (refine letters (prefixTables letters (d + k)).value).value =
      (prefixTables letters d).value
    rw [ih]
    exact h

private theorem table_cap {n : ℕ} [DecidableEq α] (letters : Vector (α × Bool) n) (d : ℕ) :
    (prefixTables letters (min d ((n + 1)^2))).value = (prefixTables letters d).value := by
  let bound := (n + 1)^2
  let table := fun k => (prefixTables letters k).value
  let cells := fun k => trueEntries (table k)
  have hmax : (cells 0).card ≤ bound := calc
    _ ≤ (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = bound := by simp [bound, pow_two, Fintype.card_prod]
  have hfixed : table (bound + 1) = table bound := by
    by_contra hbad
    have hdec (k : ℕ) (hk : k ≤ bound) : (cells (k + 1)).card < (cells k).card := by
      have hs : cells (k + 1) ⊆ cells k := refine_subset letters (table k)
      by_contra hle
      have heq := Finset.eq_of_subset_of_card_le hs (Nat.le_of_not_gt hle)
      have hh : table (k + 1) = table k := trueEntries_injective heq
      have h₁ := table_fixed_later letters hh hk
      have h₂ := table_fixed_later letters hh (by omega : k ≤ bound + 1)
      exact hbad (h₂.trans h₁.symm)
    have hb (k : ℕ) (hk : k ≤ bound + 1) : (cells k).card + k ≤ bound := by
      induction k with
      | zero => simpa using hmax
      | succ k ih =>
        have h := hdec k (by omega)
        have h' := ih (by omega)
        omega
    have h := hb (bound + 1) (Nat.le_refl _)
    omega
  change table (min d bound) = table d
  by_cases hd : d ≤ bound
  · rw [Nat.min_eq_left hd]
  · rw [Nat.min_eq_right (by omega)]
    exact (table_fixed_later letters hfixed (by omega)).symm

private theorem tabulate_const_steps {β : Type*} {n k : ℕ}
    (f : Fin n → Counted β) (h : ∀ i, (f i).steps = k) :
    (tabulate f).steps = n * (1 + k) := by
  simp [tabulate, Vector.toList_ofFn, List.map_ofFn, List.sum_ofFn, h, Nat.mul_add]

private theorem counts_steps {n : ℕ} [DecidableEq α] (letters : Vector (α × Bool) n)
    (t : PrefixTable n) :
    (counts letters t).steps = (n + 1) * (1 + n * (1 + n)) := by
  unfold counts
  apply tabulate_const_steps
  intro i
  apply tabulate_const_steps
  intro e
  simp

private theorem refine_steps {n : ℕ} [DecidableEq α] (letters : Vector (α × Bool) n)
    (t : PrefixTable n) :
    (refine letters t).steps =
      (n + 1) * (1 + n * (1 + n)) + (n + 1) * (1 + (n + 1) * (1 + n)) := by
  simp only [refine, counts_steps]
  apply congrArg (fun k : ℕ => (n + 1) * (1 + n * (1 + n)) + k)
  apply tabulate_const_steps
  intro i
  apply tabulate_const_steps
  intro j
  simp

private theorem prefixTables_steps {n : ℕ} [DecidableEq α] (letters : Vector (α × Bool) n)
    (d : ℕ) :
    (prefixTables letters d).steps = (n + 1) * (1 + (n + 1)) +
      d * ((n + 1) * (1 + n * (1 + n)) + (n + 1) * (1 + (n + 1) * (1 + n))) := by
  induction d with
  | zero =>
    simp only [prefixTables, zero_mul, add_zero]
    apply tabulate_const_steps
    intro i
    simpa only [add_zero, Nat.mul_one] using
      (tabulate_const_steps (fun _ : Fin (n + 1) => (⟨true, 0⟩ : Counted Bool)) fun _ => rfl)
  | succ d ih =>
    simp only [prefixTables, ih, refine_steps]
    ring

private theorem recognize_steps [DecidableEq α] (w : List (α × Bool)) (d : ℕ) :
    (recognize d w).steps ≤ 6 * (min d ((w.length + 1)^2) + 1) * (w.length + 1)^3 := by
  let n := w.length
  let m := n + 1
  let k := min d (m^2)
  change (prefixTables (wordArray w) k).steps + m ≤ 6 * (k + 1) * m^3
  rw [prefixTables_steps, Nat.add_comm 1 w.length]
  change m * (1 + m) + k * (m * (1 + n * m) + m * (1 + m * m)) + m ≤ _
  have hm : 1 ≤ m := Nat.succ_pos _
  have hs : m * m ≤ m^3 := by
    rw [show m^3 = (m * m) * m by ring]
    exact Nat.le_mul_of_pos_right _ hm
  have h₁ : m ≤ m^3 := (Nat.le_mul_of_pos_right _ hm).trans hs
  have hbase : m * (1 + m) ≤ 2 * m^3 := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hr : m * (1 + m * m) ≤ 2 * m^3 := by
    rw [show m * (1 + m * m) = m + m^3 by ring]
    omega
  have hc : m * (1 + n * m) ≤ m * (1 + m * m) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ n)) _)
  have hround : m * (1 + n * m) + m * (1 + m * m) ≤ 4 * m^3 := by
    have h := hc.trans hr
    omega
  calc
    _ ≤ 2 * m^3 + k * (4 * m^3) + m^3 :=
      Nat.add_le_add (Nat.add_le_add hbase (Nat.mul_le_mul_left _ hround)) h₁
    _ ≤ 6 * (k + 1) * m^3 := by
      rw [show 6 * (k + 1) * m^3 =
        (2 * m^3 + k * (4 * m^3) + m^3) + (2 * k + 3) * m^3 by ring]
      exact Nat.le_add_right _ _

end

end OMA.S_mo_510072

open OMA.S_mo_510072

theorem OMA.solution : type_of% @OMA.S_mo_510072.main := by
  intro α _ d w
  refine ⟨?_, recognize_steps w d⟩
  have h := table_correct w d 0 (Fin.last w.length)
  have hi : prefixWord w (0 : Fin (w.length + 1)) = 1 := rfl
  have hj : prefixWord w (Fin.last w.length) = FreeGroup.mk w := by simp [prefixWord]
  rw [hi, hj, map_one] at h
  change (prefixTables (wordArray w) (min d ((w.length + 1)^2))).value[0][w.length] = true ↔ _
  rw [table_cap]
  exact h.trans (Iff.trans eq_comm (QuotientGroup.eq_one_iff _))
