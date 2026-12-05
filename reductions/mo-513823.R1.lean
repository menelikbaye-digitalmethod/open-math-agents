import OMAStatements.S_mo_513823
import Mathlib

/-!
Wiesner's question (MathOverflow 513823) asks for a large partial matching
between two rows in a commutative self-distributive magma. Replace the
matching by the sum of common fiber multiplicities. Only two regimes require
such a numerical bound: idempotent magmas and magmas of low square-map rank.
Indeed a nonsquare-fixed element a and its square form a suitable row pair
as soon as the square map has more than the required number of values.
-/
namespace OMA.R_mo_513823_R1

open Finset

/-- Row-overlap inequality for idempotent operations. -/
def H1 : Prop := ∀ (n : ℕ), 3 ≤ n → ∀ op : Fin n → Fin n → Fin n,
  (∀ a b, op a b = op b a) →
  (∀ a b c, op (op a b) c = op (op a c) (op b c)) →
  (∀ a, op a a = a) → ∃ a b : Fin n, a ≠ b ∧
    (n-1)/2 ≤ ∑ z : Fin n, min
      (univ.filter (fun x => x ≠ b ∧ op a x = z)).card
      (univ.filter (fun y => y ≠ a ∧ op b y = z)).card

/-- Row-overlap inequality when the operation is not idempotent and has
at most floor((n-1)/2) distinct squares. -/
def H2 : Prop := ∀ (n : ℕ), 3 ≤ n → ∀ op : Fin n → Fin n → Fin n,
  (∀ a b, op a b = op b a) →
  (∀ a b c, op (op a b) c = op (op a c) (op b c)) →
  (∃ a, op a a ≠ a) → (univ.image (fun a => op a a)).card ≤ (n-1)/2 →
  ∃ a b : Fin n, a ≠ b ∧ (n-1)/2 ≤ ∑ z : Fin n, min
      (univ.filter (fun x => x ≠ b ∧ op a x = z)).card
      (univ.filter (fun y => y ≠ a ∧ op b y = z)).card

lemma row_match {n m : ℕ} (op : Fin n → Fin n → Fin n) (a b : Fin n)
    (h : m ≤ ∑ z : Fin n, min
      (univ.filter (fun x => x ≠ b ∧ op a x = z)).card
      (univ.filter (fun y => y ≠ a ∧ op b y = z)).card) :
    ∃ x y : Fin m → Fin n, Function.Injective x ∧ Function.Injective y ∧
      ∀ i, x i ≠ b ∧ y i ≠ a ∧ op a (x i) = op b (y i) := by
  classical
  let L (z : Fin n) := univ.filter (fun x => x ≠ b ∧ op a x = z)
  let R (z : Fin n) := univ.filter (fun y => y ≠ a ∧ op b y = z)
  let d (z : Fin n) := min (L z).card (R z).card
  let T := (z : Fin n) × Fin (d z)
  have hc : m ≤ Fintype.card T := by simpa [T,d,L,R,Fintype.card_sigma] using h
  let e : Fin m ↪ T := (Fin.castLEEmb hc).trans (Fintype.equivFin T).symm.toEmbedding
  let l (z : Fin n) : Fin (d z) ↪ ↥(L z) :=
    (Fin.castLEEmb (by rw [Fintype.card_coe]; exact min_le_left _ _)).trans
      (Fintype.equivFin ↥(L z)).symm.toEmbedding
  let r (z : Fin n) : Fin (d z) ↪ ↥(R z) :=
    (Fin.castLEEmb (by rw [Fintype.card_coe]; exact min_le_right _ _)).trans
      (Fintype.equivFin ↥(R z)).symm.toEmbedding
  have hl (z : Fin n) (j : Fin (d z)) : (l z j).val ≠ b ∧ op a (l z j).val = z :=
    (mem_filter.mp (l z j).property).2
  have hr (z : Fin n) (j : Fin (d z)) : (r z j).val ≠ a ∧ op b (r z j).val = z :=
    (mem_filter.mp (r z j).property).2
  have inj (f : Fin n → Fin n) (g : T → Fin n) (key : ∀ z j, f (g ⟨z,j⟩) = z)
      (fiber : ∀ z, Function.Injective (fun j => g ⟨z,j⟩)) : Function.Injective g := by
    rintro ⟨z,j⟩ ⟨w,k⟩ eq
    have zw := (key z j).symm.trans ((congrArg f eq).trans (key w k))
    subst w
    exact congrArg (Sigma.mk z) (fiber z eq)
  refine ⟨fun i => l (e i).1 (e i).2, fun i => r (e i).1 (e i).2, ?_, ?_, ?_⟩
  · exact (inj (op a) (fun i => (l i.1 i.2).val) (fun z j => (hl z j).2)
      (fun z => Subtype.val_injective.comp (l z).injective)).comp e.injective
  · exact (inj (op b) (fun i => (r i.1 i.2).val) (fun z j => (hr z j).2)
      (fun z => Subtype.val_injective.comp (r z).injective)).comp e.injective
  · intro i
    exact ⟨(hl _ _).1,(hr _ _).1,(hl _ _).2.trans (hr _ _).2.symm⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_513823.main := by
  classical
  intro idem small n hn op comm dist
  by_cases hn3 : 3 ≤ n
  · right
    by_cases hi : ∀ a, op a a = a
    · obtain ⟨a,b,hab,h⟩ := idem n hn3 op comm dist hi
      exact ⟨a,b,hab,row_match op a b h⟩
    · push Not at hi
      let sq := fun a : Fin n => op a a
      let I := univ.image sq
      by_cases hs : I.card ≤ (n-1)/2
      · obtain ⟨a,b,hab,h⟩ := small n hn3 op comm dist hi hs
        exact ⟨a,b,hab,row_match op a b h⟩
      · obtain ⟨a,ha⟩ := hi
        have hm : sq a ∈ I := mem_image.mpr ⟨a,mem_univ _,rfl⟩
        let J := I.erase (sq a)
        have hc : (n-1)/2 ≤ Fintype.card ↥J := by
          rw [Fintype.card_coe,show J.card = I.card - 1 from card_erase_of_mem hm]
          omega
        let e : Fin ((n-1)/2) ↪ ↥J := (Fin.castLEEmb hc).trans (Fintype.equivFin ↥J).symm.toEmbedding
        have pre (u : ↥J) : ∃ t, sq t = u.val := by
          obtain ⟨t,_,h⟩ := mem_image.mp (mem_erase.mp u.property).2
          exact ⟨t,h⟩
        choose t ht using pre
        have ti : Function.Injective t := by
          intro u v h
          exact Subtype.ext ((ht u).symm.trans ((congrArg sq h).trans (ht v)))
        refine ⟨a,sq a,Ne.symm ha,fun i => (e i).val,fun i => t (e i),
          Subtype.val_injective.comp e.injective,ti.comp e.injective,?_⟩
        intro i
        have hne := (mem_erase.mp (e i).property).1
        refine ⟨hne,fun h => hne ((ht _).symm.trans (congrArg sq h)),?_⟩
        change op a (e i).val = op (op a a) (t (e i))
        calc
          op a (e i).val = op a (sq (t (e i))) := congrArg (op a) (ht _).symm
          _ = op (sq (t (e i))) a := comm _ _
          _ = op (op (t (e i)) a) (op (t (e i)) a) := dist _ _ _
          _ = op (op a (t (e i))) (op a (t (e i))) := by rw [comm (t (e i)) a]
          _ = op (op a a) (t (e i)) := (dist _ _ _).symm
  · left
    omega

end OMA.R_mo_513823_R1
