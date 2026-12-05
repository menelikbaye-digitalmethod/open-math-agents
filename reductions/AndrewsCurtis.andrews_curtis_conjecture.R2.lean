import FormalConjectures.Wikipedia.AndrewsCurtis
import Mathlib.GroupTheory.FreeGroup.Reduce

/-! Minimize the sum of the reduced relator lengths and use the
conjugation and product inequalities at a shortest representative. -/

open AndrewsCurtis Function Relation

namespace OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R2

private theorem step {n} {r s : RelatorTuple n} (h : Move r s) : Equivalent r s :=
  EqvGen.rel _ _ h

private theorem chain {n} {r s t : RelatorTuple n} (h : Equivalent r s)
    (k : Equivalent s t) : Equivalent r t := EqvGen.trans _ _ _ h k

private theorem back {n} {r s : RelatorTuple n} (h : Equivalent r s) : Equivalent s r :=
  EqvGen.symm _ _ h

private theorem move_mem {n} {r s : RelatorTuple n} (h : Move r s)
    (N : Subgroup (FreeGroup (Fin n))) [hn : N.Normal] :
    (∀ k, r k ∈ N) ↔ (∀ k, s k ∈ N) := by
  have upd (a : RelatorTuple n) (i : Fin n) (v : FreeGroup (Fin n)) :
      (∀ k, update a i v k ∈ N) ↔ v ∈ N ∧ ∀ k, k ≠ i → a k ∈ N := by
    constructor
    · intro h
      exact ⟨by simpa using h i, fun k hk => by simpa [hk] using h k⟩
    · rintro ⟨hv, ho⟩ k
      by_cases hk : k = i
      · simpa [hk] using hv
      · simpa [hk] using ho k hk
  cases h with
  | invert i => rw [upd, Subgroup.inv_mem_iff]; grind
  | multiply i j hij =>
    rw [upd]
    constructor
    · intro hr
      exact ⟨N.mul_mem (hr i) (hr j), fun k _ => hr k⟩
    · rintro ⟨hp, ho⟩ k
      by_cases hk : k = i
      · subst k
        simpa using N.mul_mem hp (N.inv_mem (ho j hij.symm))
      · exact ho k hk
  | swap i j => exact (Equiv.swap i j).surjective.forall
  | conjugate i w =>
    rw [upd]
    have hc : w * r i * w⁻¹ ∈ N ↔ r i ∈ N := by
      constructor
      · intro h
        simpa [mul_assoc] using hn.conj_mem _ h w⁻¹
      · intro h
        exact hn.conj_mem _ h w
    rw [hc]
    grind

private theorem normal_eq {n} {r s : RelatorTuple n} (h : Equivalent r s) :
    Subgroup.normalClosure (Set.range r) = Subgroup.normalClosure (Set.range s) := by
  induction h with
  | rel r s h =>
    apply le_antisymm <;> apply Subgroup.normalClosure_le_normal <;> rintro _ ⟨k, rfl⟩
    · exact ((move_mem h (Subgroup.normalClosure (Set.range s))).mpr
        (fun j => Subgroup.subset_normalClosure ⟨j, rfl⟩)) k
    · exact ((move_mem h (Subgroup.normalClosure (Set.range r))).mp
        (fun j => Subgroup.subset_normalClosure ⟨j, rfl⟩)) k
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

private def totalLength {n} (r : RelatorTuple n) : ℕ :=
  ∑ i, (r i).norm

private theorem update_length_iff {n} (r : RelatorTuple n) (i : Fin n)
    (a : FreeGroup (Fin n)) :
    totalLength r ≤ totalLength (update r i a) ↔ (r i).norm ≤ a.norm := by
  unfold totalLength
  have heq :
      (fun k => (update r i a k).norm) = update (fun k => (r k).norm) i a.norm := by
    funext k
    by_cases hk : k = i <;> simp [hk]
  rw [heq, Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  omega

private theorem signed_conjugation {n} (r : RelatorTuple n) (j : Fin n)
    (u : FreeGroup (Fin n)) (inv : Bool) :
    Equivalent r (update r j (u * (if inv then (r j)⁻¹ else r j) * u⁻¹)) := by
  cases inv
  · simpa using step (Move.conjugate r j u)
  · let s := update r j (r j)⁻¹
    have hs : Equivalent r s := step (Move.invert r j)
    simpa [s] using chain hs (step (Move.conjugate s j u))

private theorem multiply_conjugate {n} (r : RelatorTuple n) (i j : Fin n) (hij : i ≠ j)
    (u v : FreeGroup (Fin n)) (inv : Bool) :
    Equivalent r
      (update r i (v * (r i * (u * (if inv then (r j)⁻¹ else r j) * u⁻¹)) * v⁻¹)) := by
  let b := u * (if inv then (r j)⁻¹ else r j) * u⁻¹
  let s := update r j b
  let t := update r i (r i * b)
  have hs : Equivalent r s := signed_conjugation r j u inv
  have ht : Equivalent s (update t j b) := by
    have hm := step (Move.multiply s i j hij)
    simpa [s, t, hij, update_comm hij] using hm
  have hb : Equivalent t (update t j b) := by
    simpa [t, hij.symm, b] using signed_conjugation t j u inv
  have hv := step (Move.conjugate t i v)
  exact chain hs (chain ht (chain (back hb) (by simpa [t, b] using hv)))

private def localConditions {n} (r : RelatorTuple n) : Prop :=
  (∀ i : Fin n, ∀ w : FreeGroup (Fin n), (r i).norm ≤ (w * r i * w⁻¹).norm) ∧
  (∀ i j : Fin n, i ≠ j → ∀ (u v : FreeGroup (Fin n)) (inv : Bool),
    (r i).norm ≤ (v * (r i * (u * (if inv then (r j)⁻¹ else r j) * u⁻¹)) * v⁻¹).norm)

private theorem find_local {n} (r : RelatorTuple n) (hr : NormallyGenerates r) :
    ∃ s, Equivalent r s ∧ NormallyGenerates s ∧ localConditions s := by
  classical
  let P := fun k : ℕ => ∃ t : RelatorTuple n, Equivalent r t ∧ totalLength t = k
  have hP : ∃ k, P k := ⟨totalLength r, r, .refl _, rfl⟩
  obtain ⟨s, hs, hlen⟩ := Nat.find_spec hP
  have hmin (t : RelatorTuple n) (ht : Equivalent s t) : totalLength s ≤ totalLength t := by
    rw [hlen]
    exact Nat.find_min' hP ⟨t, chain hs ht, rfl⟩
  refine ⟨s, hs, (normal_eq hs).symm.trans hr, ?_, ?_⟩
  · intro i w
    exact (update_length_iff _ _ _).mp (hmin _ (step (Move.conjugate s i w)))
  · intro i j hij u v inv
    exact (update_length_iff _ _ _).mp (hmin _ (multiply_conjugate s i j hij u v inv))

private theorem rank_one (r : RelatorTuple 1) (hr : NormallyGenerates r) :
    Equivalent r (standardRelators 1) := by
  let g := FreeGroup.of (0 : Fin 1)
  have hgen : Subgroup.zpowers g = ⊤ := by
    apply top_unique
    intro x _
    exact ⟨FreeGroup.equivIntOfUnique x, FreeGroup.equivIntOfUnique.left_inv x⟩
  have hrgen : Subgroup.zpowers (r 0) = ⊤ := by
    rw [← top_le_iff, ← hr]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    rw [Subsingleton.elim i 0]
    exact Subgroup.mem_zpowers _
  have hinj : Injective (fun k : ℤ => g ^ k) := FreeGroup.equivIntOfUnique.symm.injective
  rcases (Subgroup.zpowers_eq_zpowers_iff (injective_zpow_iff_not_isOfFinOrder.mp hinj)).mp
      (hgen.trans hrgen.symm) with h | h
  · have heq : r = standardRelators 1 := by
      funext i
      rw [Subsingleton.elim i 0]
      exact h.symm
    rw [heq]
    exact .refl _
  · have heq : update r 0 (r 0)⁻¹ = standardRelators 1 := by
      funext i
      rw [Subsingleton.elim i 0, update_self, ← h, inv_inv]
      rfl
    rw [← heq]
    exact step (Move.invert r 0)

/-- Resolve rank-two tuples that are minimal under the specified conjugations
and replacements of one relator by a product with a signed conjugate. -/
def H1 : Prop :=
  ∀ r : RelatorTuple 2, NormallyGenerates r → localConditions r →
    Equivalent r (standardRelators 2)

/-- Resolve the length-constrained tuples in ranks three and above. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ r : RelatorTuple n, NormallyGenerates r →
    localConditions r → Equivalent r (standardRelators n)

theorem main : H1 → H2 → type_of% @AndrewsCurtis.andrews_curtis_conjecture := by
  intro hTwo hHigh n r hr
  rcases n with _ | _ | _ | n
  · have heq : r = standardRelators 0 := funext fun i => Fin.elim0 i
    rw [heq]
    exact .refl _
  · exact rank_one r hr
  · obtain ⟨s, hs, hsN, hlocal⟩ := find_local r hr
    exact chain hs (hTwo s hsN hlocal)
  · obtain ⟨s, hs, hsN, hlocal⟩ := find_local r hr
    exact chain hs (hHigh _ (by omega) s hsN hlocal)

end OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R2
