import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

section RedScope
namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1

private theorem pad {a b r h : ℕ}
    (mark : Fin h ↪ Fin r) (x : Fin r → Fin (a + 1) → ℂ) (y : Fin r → Fin b → ℂ)
    (nonzero : ∀ t, x (mark t) 0 ≠ 0)
    (independent : ∀ F : Fin h → Fin (a + 1) × Fin b → ℂ,
      (∀ t s, ∑ ij : Fin (a + 1) × Fin b, (x s ij.1 * y s ij.2) * F t ij = 0) →
      (∀ t i, ∑ j, y (mark t) j * F t (i,j) = 0) →
      (∀ t j, ∑ i, x (mark t) i * F t (i,j) = 0) →
      (∑ t, F t) = 0 → F = 0) :
    (∃ mark : Fin h ↪ (Fin r ⊕ Fin a), ∃ x : (Fin r ⊕ Fin a) → Fin (a + 1) → ℂ, ∃ y : (Fin r ⊕ Fin a) → (Fin b ⊕ Unit) → ℂ,
      ∀ F : Fin h → Fin (a + 1) × (Fin b ⊕ Unit) → ℂ,
        (∀ t s, ∑ ij : Fin (a + 1) × (Fin b ⊕ Unit), (x s ij.1 * y s ij.2) * F t ij = 0) →
        (∀ t i, ∑ j, y (mark t) j * F t (i,j) = 0) →
        (∀ t j, ∑ i, x (mark t) i * F t (i,j) = 0) →
        (∑ t, F t) = 0 → F = 0) := by
  classical
  let X : Fin r ⊕ Fin a → Fin (a + 1) → ℂ :=
    Sum.elim x (fun p i => if i = p.succ then 1 else 0)
  let Y : Fin r ⊕ Fin a → Fin b ⊕ Unit → ℂ :=
    Sum.elim (fun s => Sum.elim (y s) (fun _ => 0)) (fun _ => Sum.elim (fun _ => 0) (fun _ => 1))
  refine ⟨mark.trans Function.Embedding.inl, X, Y, ?_⟩
  intro F prod rows cols total
  let G (t : Fin h) (ij : Fin (a + 1) × Fin b) := F t (ij.1, Sum.inl ij.2)
  have leftZero : G = 0 := by
    apply independent
    · intro t s
      have he := prod t (.inl s)
      rw [Fintype.sum_prod_type] at he ⊢
      simpa [X, Y, G, Fintype.sum_sum_type] using he
    · intro t i
      simpa [Y, G, Fintype.sum_sum_type] using rows t i
    · intro t j
      simpa [X, G] using cols t (.inl j)
    · funext ij
      simpa [G, Finset.sum_apply] using congrFun total (ij.1, Sum.inl ij.2)
  have rightZero (t : Fin h) (i : Fin (a + 1)) : F t (i, .inr ()) = 0 := by
    have high (p : Fin a) : F t (p.succ, .inr ()) = 0 := by
      have he := prod t (.inr p)
      rw [Fintype.sum_prod_type] at he
      simpa [X, Y, Fintype.sum_sum_type, ite_mul] using he
    refine Fin.cases ?_ high i
    have he := cols t (.inr ())
    change (∑ j : Fin (a + 1), x (mark t) j * F t (j, .inr ())) = 0 at he
    rw [Fin.sum_univ_succ] at he
    simp only [high, mul_zero, Finset.sum_const_zero, add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (nonzero t)
  funext t ij
  obtain ⟨i, j|j⟩ := ij
  · exact congrFun (congrFun leftZero t) (i, j)
  · cases j
    exact rightZero t i

private theorem transport {A B P Q A' B' P' Q' : Type*}
    [Fintype A] [Fintype B] [Fintype P] [Fintype Q]
    [Fintype A'] [Fintype B'] [Fintype P'] [Fintype Q']
    (ea : A ≃ A') (eb : B ≃ B') (ep : P ≃ P') (eq : Q ≃ Q') :
    (∃ mark : Q ↪ P, ∃ x : P → A → ℂ, ∃ y : P → B → ℂ,
      ∀ F : Q → A × B → ℂ,
        (∀ t s, ∑ ij : A × B, (x s ij.1 * y s ij.2) * F t ij = 0) →
        (∀ t i, ∑ j, y (mark t) j * F t (i,j) = 0) →
        (∀ t j, ∑ i, x (mark t) i * F t (i,j) = 0) →
        (∑ t, F t) = 0 → F = 0) → (∃ mark : Q' ↪ P', ∃ x : P' → A' → ℂ, ∃ y : P' → B' → ℂ,
      ∀ F : Q' → A' × B' → ℂ,
        (∀ t s, ∑ ij : A' × B', (x s ij.1 * y s ij.2) * F t ij = 0) →
        (∀ t i, ∑ j, y (mark t) j * F t (i,j) = 0) →
        (∀ t j, ∑ i, x (mark t) i * F t (i,j) = 0) →
        (∑ t, F t) = 0 → F = 0) := by
  rintro ⟨mark, x, y, indep⟩
  let newMark := (eq.symm.toEmbedding.trans mark).trans ep.toEmbedding
  let X (s : P') (i : A') := x (ep.symm s) (ea.symm i)
  let Y (s : P') (j : B') := y (ep.symm s) (eb.symm j)
  refine ⟨newMark, X, Y, ?_⟩
  intro F prods rows cols total
  let G (t : Q) (ij : A × B) := F (eq t) (ea ij.1, eb ij.2)
  have hprod (t : Q) (s : P) :
      ∑ ij : A × B, (x s ij.1 * y s ij.2) * G t ij = 0 := by
    have h := prods (eq t) (ep s)
    rw [← (ea.prodCongr eb).sum_comp] at h
    simpa [X, Y, G, Equiv.prodCongr_apply, Prod.map] using h
  have hrows (t : Q) (i : A) : ∑ j, y (mark t) j * G t (i,j) = 0 := by
    have h := rows (eq t) (ea i)
    rw [← eb.sum_comp] at h
    simpa [newMark, Y, G] using h
  have hcols (t : Q) (j : B) : ∑ i, x (mark t) i * G t (i,j) = 0 := by
    have h := cols (eq t) (eb j)
    rw [← ea.sum_comp] at h
    simpa [newMark, X, G] using h
  have htotal : (∑ t, G t) = 0 := by
    rw [← eq.sum_comp] at total
    funext ij
    simpa [G, Finset.sum_apply] using congrFun total (ea ij.1, eb ij.2)
  have z := indep G hprod hrows hcols htotal
  funext t ij
  simpa [G] using congrFun (congrFun z (eq.symm t)) (ea.symm ij.1, eb.symm ij.2)

/-- Square witnesses with a nonzero first coordinate at each mark also
supply the one-column rectangles by padding. -/
def H1 : Prop :=
  ∀ (a : ℕ) (_ha : 4 ≤ a),
    let r := (a-1)*(a-1)-1
    ∃ mark : Fin a ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin a → ℂ,
      (∀ t, x (mark t) ⟨0, by omega⟩ ≠ 0) ∧
      ∀ F : Fin a → Fin a × Fin a → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin a, (x s ij.1*y s ij.2)*F t ij=0) →
        (∀ t i, ∑ j, y (mark t) j*F t (i,j)=0) →
        (∀ t j, ∑ i, x (mark t) i*F t (i,j)=0) → (∑ t,F t)=0 → F=0

/-- In the two-column-gap family, all a+1 marks are needed. -/
def H2 : Prop :=
  ∀ a : ℕ, 4 ≤ a →
    let r := (a-1)*(a+1)-1
    ∃ mark : Fin (a+1) ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin (a+2) → ℂ,
      ∀ F : Fin (a+1) → Fin a × Fin (a+2) → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin (a+2), (x s ij.1 * y s ij.2) * F t ij = 0) →
        (∀ t i, ∑ j, y (mark t) j * F t (i,j) = 0) →
        (∀ t j, ∑ i, x (mark t) i * F t (i,j) = 0) →
        (∑ t, F t) = 0 → F = 0

/-- A square core with one more independent normal line than the
unperturbed conic construction provides. The cross construction
extends this core to the b=3a-2 family. -/
def H3 : Prop :=
  ∀ a : ℕ, 4 ≤ a →
    let r := (a-1)*(a-1)
    let m := 2*a-1
    ∃ mark : Fin m ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin a → ℂ,
      (∀ t, x (mark t) ≠ 0) ∧
      (∀ s t, s ≠ t → x (mark s) ∉ Submodule.span ℂ {x (mark t)}) ∧
      ∀ F : Fin m → Fin a × Fin a → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin a, (x s ij.1*y s ij.2)*F t ij=0) →
        (∀ t i, ∑ j, y (mark t) j*F t (i,j)=0) →
        (∀ t j, ∑ i, x (mark t) i*F t (i,j)=0) → (∑ t,F t)=0 → F=0

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro square two core a b ha _ formats
  rcases formats with ⟨eq, _⟩ | rfl | rfl | tall
  · subst b
    dsimp only
    rw [show (a+a)/2=a by omega]
    obtain ⟨mark,x,y,_,h⟩ := square a ha
    exact ⟨mark,x,y,h⟩
  · obtain ⟨d,rfl⟩ : ∃ d, a=d+1 := ⟨a-1,by omega⟩
    dsimp only
    rw [show (d+1+(d+1+1))/2=d+1 by omega]
    obtain ⟨mark,x,y,nz,h⟩ := square (d+1) ha
    have cardCols : Fintype.card (Fin (d+1) ⊕ Unit) = d+1+1 := by simp
    have hr : ((d+1-1)*(d+1-1)-1)+d=(d+1-1)*(d+1+1-1)-1 := by
      simp only [Nat.add_sub_cancel]
      have hpos : 1 ≤ d*d := Nat.mul_pos (by omega) (by omega)
      rw [Nat.mul_add]
      omega
    exact transport (Equiv.refl _) (Fintype.equivFinOfCardEq cardCols)
      (finSumFinEquiv.trans (finCongr hr)) (Equiv.refl _) (pad mark x y nz h)
  · dsimp only
    rw [show (a+(a+2))/2=a+1 by omega,show a+2-1=a+1 by omega]
    exact two a ha
  · have hb : b = a+(2*a-2) := by omega
    subst b
    dsimp only
    rw [show (a+(a+(2*a-2)))/2=2*a-1 by omega]
    obtain ⟨mark,x,y,nz,sep,h⟩ := core a ha
    exact CriticalLastSlice.TwoPlanes.Cross.split_marked
      (by omega) (by omega) (by omega) (by omega) mark x y h nz sep

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
end RedScope

namespace ChildH1
/-!
# Marked bilinear normals for square formats of size at least four

We prove `OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1`
via the cyclic character-fiber construction `CriticalLastSlice.TwoPlanes.bipartite_character_batch`:
- Odd `a >= 5` reuses `CriticalLastSlice.TwoPlanes.square_color_detects`.
- `a = 4` uses an explicit 12-edge bipartite graph on `Fin 4 x Fin 4`.
- Even `a = 2 * m >= 6` uses a 6m-edge graph whose balanced flows have constant diagonal `A`,
  step-constant subdiagonal `D`, and explicit `B`/`C` values determined by two parameters, so
  vanishing on any single color fiber forces the entire flow to vanish.
Because the row label of index `0` is `0 : ZMod a`, every marked vector has first coordinate `1 != 0`.
-/

namespace OMA.SquareMarkedH1

open Finset CriticalLastSlice.TwoPlanes

private lemma stdAddChar_zero (k : ℕ) [NeZero k] :
    (ZMod.stdAddChar (0 : ZMod k) : ℂ) = 1 :=
  AddChar.map_zero_eq_one ZMod.stdAddChar

private def finEquivZMod (a : ℕ) [NeZero a] : Fin a ≃ ZMod a where
  toFun i := (i.val : ZMod a)
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv z := ZMod.natCast_zmod_val z

private theorem from_character_fiber (a : ℕ) (ha : 4 ≤ a) [NeZero a]
    (edge : Fin a × Fin a → Prop) [DecidablePred edge]
    (hcard : (Finset.univ.filter edge).card = 3 * a)
    (hfiber : ∀ (s : ZMod a) (w : Fin a × Fin a → ℂ),
      (∀ ij, ¬edge ij → w ij = 0) →
      (∀ i, ∑ j, w (i, j) = 0) →
      (∀ j, ∑ i, w (i, j) = 0) →
      (∀ c : ZMod a, (∑ ij : Fin a × Fin a,
        if (ij.1.val : ZMod a) + (ij.2.val : ZMod a) = c then w ij else 0) = 0) →
      (∀ ij, (ij.1.val : ZMod a) + (ij.2.val : ZMod a) = s → w ij = 0) → w = 0) :
    let r := (a - 1) * (a - 1) - 1
    ∃ mark : Fin a ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin a → ℂ,
      (∀ t, x (mark t) ⟨0, by omega⟩ ≠ 0) ∧
      ∀ F : Fin a → Fin a × Fin a → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin a, (x s ij.1 * y s ij.2) * F t ij = 0) →
        (∀ t i, ∑ j, y (mark t) j * F t (i, j) = 0) →
        (∀ t j, ∑ i, x (mark t) i * F t (i, j) = 0) → (∑ t, F t) = 0 → F = 0 := by
  classical
  let r := (a - 1) * (a - 1) - 1
  let P := {ij : Fin a × Fin a // ¬edge ij} ⊕ ZMod a
  have hnonedge : Fintype.card {ij : Fin a × Fin a // ¬edge ij} = a * a - 3 * a := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin]
    have hs : Fintype.card {ij : Fin a × Fin a // edge ij} = 3 * a := by
      rw [Fintype.card_subtype]
      convert hcard
    rw [hs]
  have hPcard : Fintype.card P = r := by
    rw [Fintype.card_sum, hnonedge, ZMod.card]
    have hmul : (a - 1) * (a - 1) + 2 * a = a * a + 1 := by
      have h1 : a = (a - 1) + 1 := by omega
      calc
        (a - 1) * (a - 1) + 2 * a
            = (a - 1) * (a - 1) + 2 * ((a - 1) + 1) := by nth_rw 3 [h1]
        _ = ((a - 1) + 1) * ((a - 1) + 1) + 1 := by ring
        _ = a * a + 1 := by rw [← h1]
    have h3a : 3 * a ≤ a * a := by nlinarith
    dsimp [r]
    omega
  let ep : P ≃ Fin r := (Fintype.equivFin P).trans (finCongr hPcard)
  let eqv : Fin a ≃ ZMod a := finEquivZMod a
  let mark : Fin a ↪ Fin r := (eqv.toEmbedding.trans Function.Embedding.inr).trans ep.toEmbedding
  let afn : Fin a → ZMod a := fun i => (i.val : ZMod a)
  let bfn : Fin a → ZMod a := fun j => (j.val : ZMod a)
  let X : P → Fin a → ℂ :=
    Sum.elim (fun p i => if i = p.val.1 then 1 else 0) (fun t i => ZMod.stdAddChar (t * afn i))
  let Y : P → Fin a → ℂ :=
    Sum.elim (fun p j => if j = p.val.2 then 1 else 0) (fun t j => ZMod.stdAddChar (t * bfn j))
  let x : Fin r → Fin a → ℂ := fun s i => X (ep.symm s) i
  let y : Fin r → Fin a → ℂ := fun s j => Y (ep.symm s) j
  refine ⟨mark, x, y, ?_, ?_⟩
  · intro t
    simp only [x, mark, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Function.Embedding.inr_apply, Equiv.symm_apply_apply, X, Sum.elim_inr, afn, Nat.cast_zero,
      mul_zero, stdAddChar_zero, ne_eq, one_ne_zero, not_false_eq_true]
  · intro F prods rows cols total
    let G : ZMod a → Fin a × Fin a → ℂ := fun t ij => F (eqv.symm t) ij
    have hG : G = 0 := by
      apply bipartite_character_batch edge afn bfn hfiber G
      · intro t s
        simpa only [G, x, y, Equiv.symm_apply_apply] using prods (eqv.symm t) (ep s)
      · intro t i
        have h := rows (eqv.symm t) i
        simpa only [G, y, mark, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          Function.Embedding.inr_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using h
      · intro t j
        have h := cols (eqv.symm t) j
        simpa only [G, x, mark, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          Function.Embedding.inr_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using h
      · intro ij
        have h := congrFun total ij
        simp only [Finset.sum_apply, Pi.zero_apply] at h
        dsimp only [G]
        rw [eqv.symm.sum_comp (fun t => F t ij)]
        exact h
    funext t ij
    have ht := congrFun (congrFun hG (eqv t)) ij
    simpa only [G, Equiv.symm_apply_apply, Pi.zero_apply] using ht

-- Case 1: Odd a >= 5
private theorem case_odd (a : ℕ) (ha : 4 ≤ a) (hodd : Odd a) :
    let r := (a - 1) * (a - 1) - 1
    ∃ mark : Fin a ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin a → ℂ,
      (∀ t, x (mark t) ⟨0, by omega⟩ ≠ 0) ∧
      ∀ F : Fin a → Fin a × Fin a → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin a, (x s ij.1 * y s ij.2) * F t ij = 0) →
        (∀ t i, ∑ j, y (mark t) j * F t (i, j) = 0) →
        (∀ t j, ∑ i, x (mark t) i * F t (i, j) = 0) → (∑ t, F t) = 0 → F = 0 := by
  classical
  let _ : NeZero a := ⟨by omega⟩
  let eqv : Fin a ≃ ZMod a := finEquivZMod a
  have heqv_val (i : Fin a) : eqv i = (i.val : ZMod a) := rfl
  let edgeZ : ZMod a × ZMod a → Prop := fun p => p.2 = p.1 ∨ p.2 = p.1 + 1 ∨ p.2 = p.1 + 2
  let edge : Fin a × Fin a → Prop := fun ij => edgeZ (eqv ij.1, eqv ij.2)
  have hcard : (Finset.univ.filter edge).card = 3 * a := by
    have ha3 : a * (a - 3) + 3 * a = a * a := by
      have : a - 3 + 3 = a := by omega
      calc
        a * (a - 3) + 3 * a = a * ((a - 3) + 3) := by ring
        _ = a * a := by rw [this]
    have hnon : Fintype.card {p : ZMod a × ZMod a // ¬edgeZ p} = a * (a - 3) := by
      have h := square_point_card a (by omega)
      rw [Fintype.card_sum, ZMod.card] at h
      change Fintype.card {p : ZMod a × ZMod a // ¬edgeZ p} + a = a * a - 2 * a at h
      omega
    have hZ : Fintype.card {p : ZMod a × ZMod a // edgeZ p} = 3 * a := by
      have htot := Fintype.card_subtype_compl (p := edgeZ)
      rw [Fintype.card_prod, ZMod.card, hnon] at htot
      have hle : Fintype.card {p : ZMod a × ZMod a // edgeZ p} ≤ a * a := by
        simpa [Fintype.card_prod, ZMod.card] using Fintype.card_subtype_le edgeZ
      omega
    have hE : Fintype.card {ij : Fin a × Fin a // edge ij} =
        Fintype.card {p : ZMod a × ZMod a // edgeZ p} :=
      Fintype.card_congr (Equiv.subtypeEquiv (eqv.prodCongr eqv) fun _ => Iff.rfl)
    rw [← Fintype.card_subtype, hE, hZ]
  refine from_character_fiber a ha edge hcard ?_
  intro s w hoff hrow hcol hcolor hvan
  let wZ : ZMod a × ZMod a → ℂ := fun p => w (eqv.symm p.1, eqv.symm p.2)
  have hwZ : wZ = 0 := by
    apply square_color_detects (by omega) hodd s wZ
    · intro p hp
      exact hoff (eqv.symm p.1, eqv.symm p.2) (by simpa only [edge, Equiv.apply_symm_apply] using hp)
    · intro i
      have h := hrow (eqv.symm i)
      dsimp only [wZ]
      rw [eqv.symm.sum_comp (fun j => w (eqv.symm i, j))]
      exact h
    · intro j
      have h := hcol (eqv.symm j)
      dsimp only [wZ]
      rw [eqv.symm.sum_comp (fun i => w (i, eqv.symm j))]
      exact h
    · intro c
      have h := hcolor c
      rw [← (eqv.symm.prodCongr eqv.symm).sum_comp] at h
      convert h using 2 with p
      rcases p with ⟨p1, p2⟩
      simp only [wZ, Equiv.prodCongr_apply, Prod.map_apply, ← heqv_val, Equiv.apply_symm_apply]
    · intro p hp
      apply hvan (eqv.symm p.1, eqv.symm p.2)
      rw [← heqv_val, ← heqv_val, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hp
  funext ij
  have h := congrFun hwZ (eqv ij.1, eqv ij.2)
  simpa only [wZ, Equiv.symm_apply_apply, Pi.zero_apply] using h

-- Case 2: a = 4
private def edge4 (ij : Fin 4 × Fin 4) : Prop :=
  ij.1.val = 1 ∨ ij.1.val = 3 ∨ ij.2.val = 0 ∨ ij.2.val = 1

private instance : DecidablePred edge4 := fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

private theorem case_four :
    let r := (4 - 1) * (4 - 1) - 1
    ∃ mark : Fin 4 ↪ Fin r, ∃ x : Fin r → Fin 4 → ℂ, ∃ y : Fin r → Fin 4 → ℂ,
      (∀ t, x (mark t) ⟨0, by omega⟩ ≠ 0) ∧
      ∀ F : Fin 4 → Fin 4 × Fin 4 → ℂ,
        (∀ t s, ∑ ij : Fin 4 × Fin 4, (x s ij.1 * y s ij.2) * F t ij = 0) →
        (∀ t i, ∑ j, y (mark t) j * F t (i, j) = 0) →
        (∀ t j, ∑ i, x (mark t) i * F t (i, j) = 0) → (∑ t, F t) = 0 → F = 0 := by
  refine from_character_fiber 4 (by omega) edge4 (by decide) ?_
  intro s w hoff hrow hcol hcolor hvan
  have w02 : w (0, 2) = 0 := hoff (0, 2) (by decide)
  have w03 : w (0, 3) = 0 := hoff (0, 3) (by decide)
  have w22 : w (2, 2) = 0 := hoff (2, 2) (by decide)
  have w23 : w (2, 3) = 0 := hoff (2, 3) (by decide)
  have r0 : w (0, 0) + w (0, 1) = 0 := by
    have h := hrow 0; simp [Fin.sum_univ_four, w02, w03] at h; exact h
  have r1 : w (1, 0) + w (1, 1) + w (1, 2) + w (1, 3) = 0 := by
    have h := hrow 1; simp [Fin.sum_univ_four] at h; linear_combination h
  have r2 : w (2, 0) + w (2, 1) = 0 := by
    have h := hrow 2; simp [Fin.sum_univ_four, w22, w23] at h; exact h
  have r3 : w (3, 0) + w (3, 1) + w (3, 2) + w (3, 3) = 0 := by
    have h := hrow 3; simp [Fin.sum_univ_four] at h; linear_combination h
  have c0 : w (0, 0) + w (1, 0) + w (2, 0) + w (3, 0) = 0 := by
    have h := hcol 0; simp [Fin.sum_univ_four] at h; linear_combination h
  have c1 : w (0, 1) + w (1, 1) + w (2, 1) + w (3, 1) = 0 := by
    have h := hcol 1; simp [Fin.sum_univ_four] at h; linear_combination h
  have c2 : w (1, 2) + w (3, 2) = 0 := by
    have h := hcol 2; simp [Fin.sum_univ_four, w02, w22] at h; exact h
  have c3 : w (1, 3) + w (3, 3) = 0 := by
    have h := hcol 3; simp [Fin.sum_univ_four, w03, w23] at h; exact h
  have k0 : w (0, 0) + w (1, 3) + w (3, 1) = 0 := by
    have h := hcolor 0
    rw [Fintype.sum_prod_type] at h
    simp only [Fin.sum_univ_four] at h
    repeat (first | rw [if_pos (by decide)] at h | rw [if_neg (by decide)] at h)
    simp only [w22, add_zero, zero_add] at h
    linear_combination h
  have k1 : w (0, 1) + w (1, 0) + w (3, 2) = 0 := by
    have h := hcolor 1
    rw [Fintype.sum_prod_type] at h
    simp only [Fin.sum_univ_four] at h
    repeat (first | rw [if_pos (by decide)] at h | rw [if_neg (by decide)] at h)
    simp only [w23, add_zero, zero_add] at h
    linear_combination h
  have k2 : w (1, 1) + w (2, 0) + w (3, 3) = 0 := by
    have h := hcolor 2
    rw [Fintype.sum_prod_type] at h
    simp only [Fin.sum_univ_four] at h
    repeat (first | rw [if_pos (by decide)] at h | rw [if_neg (by decide)] at h)
    simp only [w02, add_zero, zero_add] at h
    linear_combination h
  have k3 : w (1, 2) + w (2, 1) + w (3, 0) = 0 := by
    have h := hcolor 3
    rw [Fintype.sum_prod_type] at h
    simp only [Fin.sum_univ_four] at h
    repeat (first | rw [if_pos (by decide)] at h | rw [if_neg (by decide)] at h)
    simp only [w03, add_zero, zero_add] at h
    linear_combination h
  have h00_20 : w (0, 0) + w (2, 0) = 0 := by
    linear_combination (k0 + k2 - c1 - c3 + r0 + r2) / 2
  have h10_30 : w (1, 0) + w (3, 0) = 0 := by linear_combination c0 - h00_20
  have h11_31 : w (1, 1) + w (3, 1) = 0 := by linear_combination c1 - r0 - r2 + h00_20
  have h11_12 : w (1, 1) + w (1, 2) = 0 := by
    linear_combination (r1 - k0 - k1 + r0 + c2 + h11_31) / 2
  have h10_13 : w (1, 0) + w (1, 3) = 0 := by linear_combination r1 - h11_12
  have hpq : w (1, 1) = 0 ∧ w (1, 0) = 0 := by
    fin_cases s <;> dsimp only at hvan
    · have ha : w (1, 3) = 0 := hvan (1, 3) rfl
      have hb : w (3, 1) = 0 := hvan (3, 1) rfl
      exact ⟨by linear_combination h11_31 - hb, by linear_combination h10_13 - ha⟩
    · have ha : w (1, 0) = 0 := hvan (1, 0) rfl
      have hb : w (3, 2) = 0 := hvan (3, 2) rfl
      exact ⟨by linear_combination h11_12 - c2 + hb, ha⟩
    · have ha : w (1, 1) = 0 := hvan (1, 1) rfl
      have hb : w (3, 3) = 0 := hvan (3, 3) rfl
      exact ⟨ha, by linear_combination h10_13 - c3 + hb⟩
    · have ha : w (1, 2) = 0 := hvan (1, 2) rfl
      have hb : w (3, 0) = 0 := hvan (3, 0) rfl
      exact ⟨by linear_combination h11_12 - ha, by linear_combination h10_30 - hb⟩
  obtain ⟨hp, hq⟩ := hpq
  funext ⟨i, j⟩
  rw [Pi.zero_apply]
  fin_cases i <;> fin_cases j
  · change w (0, 0) = 0; linear_combination k0 - h10_13 + hq - h11_31 + hp
  · change w (0, 1) = 0; linear_combination r0 - (k0 - h10_13 + hq - h11_31 + hp)
  · exact w02
  · exact w03
  · exact hq
  · exact hp
  · change w (1, 2) = 0; linear_combination h11_12 - hp
  · change w (1, 3) = 0; linear_combination h10_13 - hq
  · change w (2, 0) = 0; linear_combination h00_20 - (k0 - h10_13 + hq - h11_31 + hp)
  · change w (2, 1) = 0; linear_combination r2 - (h00_20 - (k0 - h10_13 + hq - h11_31 + hp))
  · exact w22
  · exact w23
  · change w (3, 0) = 0; linear_combination h10_30 - hq
  · change w (3, 1) = 0; linear_combination h11_31 - hp
  · change w (3, 2) = 0; linear_combination c2 - (h11_12 - hp)
  · change w (3, 3) = 0; linear_combination c3 - (h10_13 - hq)

-- Case 3: Even a = 2 * m >= 6, factored into small fast lemmas
private def edgeEven (m : ℕ) (ij : Fin (2 * m) × Fin (2 * m)) : Prop :=
  (ij.2.val = ij.1.val + 1 ∨ (ij.1.val + 1 = 2 * m ∧ ij.2.val = 0)) ∨
  (ij.1.val ≠ m - 2 ∧ (ij.2.val = ij.1.val + 2 ∨ ij.1.val + 2 = 2 * m + ij.2.val)) ∨
  (1 ≤ ij.1.val ∧ ij.1.val ≤ m ∧ ij.2.val + 1 = ij.1.val) ∨
  (m ≤ ij.1.val ∧ ij.2.val = ij.1.val) ∨
  (ij.1.val = 0 ∧ ij.2.val = 2 * m - 2)

private instance (m : ℕ) : DecidablePred (edgeEven m) :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _))

private lemma mod_eq_sub_of_lt {n x : ℕ} (h1 : n ≤ x) (h2 : x < 2 * n) : x % n = x - n := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

private lemma mod_eq_iff_two {n x c : ℕ} (hx : x < 2 * n) (hc : c < n) :
    x % n = c ↔ x = c ∨ x = n + c := by
  by_cases h : x < n
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [mod_eq_sub_of_lt (by omega) hx]; omega

private lemma edgeEven_card (m : ℕ) (hm : 3 ≤ m) :
    (Finset.univ.filter (edgeEven m)).card = 3 * (2 * m) := by
  classical
  let sB : Finset (Fin (2 * m) × Fin (2 * m)) :=
    Finset.univ.image (fun i : Fin (2 * m) => (i, ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩))
  let sC : Finset (Fin (2 * m) × Fin (2 * m)) :=
    (Finset.univ.filter (fun i : Fin (2 * m) => i.val ≠ m - 2)).image
      (fun i : Fin (2 * m) => (i, ⟨(i.val + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩))
  let sD : Finset (Fin (2 * m) × Fin (2 * m)) :=
    (Finset.univ.filter (fun i : Fin (2 * m) => 1 ≤ i.val ∧ i.val ≤ m)).image
      (fun i : Fin (2 * m) => (i, ⟨i.val - 1, by omega⟩))
  let sA : Finset (Fin (2 * m) × Fin (2 * m)) :=
    (Finset.univ.filter (fun i : Fin (2 * m) => m ≤ i.val)).image
      (fun i : Fin (2 * m) => (i, i))
  let sE : Finset (Fin (2 * m) × Fin (2 * m)) :=
    {(⟨0, by omega⟩, ⟨2 * m - 2, by omega⟩)}
  have hB_iff (i j : Fin (2 * m)) :
      (i, j) ∈ sB ↔ j.val = i.val + 1 ∨ (i.val + 1 = 2 * m ∧ j.val = 0) := by
    simp only [sB, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨i', hi, hj⟩
      have h := (mod_eq_iff_two (n := 2 * m) (x := i'.val + 1) (c := j.val) (by omega) j.isLt).mp hj
      omega
    · intro h
      refine ⟨i, rfl, ?_⟩
      exact (mod_eq_iff_two (n := 2 * m) (x := i.val + 1) (c := j.val) (by omega) j.isLt).mpr (by omega)
  have hC_iff (i j : Fin (2 * m)) :
      (i, j) ∈ sC ↔ i.val ≠ m - 2 ∧ (j.val = i.val + 2 ∨ i.val + 2 = 2 * m + j.val) := by
    simp only [sC, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨i', hne, hi, hj⟩
      have h := (mod_eq_iff_two (n := 2 * m) (x := i'.val + 2) (c := j.val) (by omega) j.isLt).mp hj
      exact ⟨by omega, by omega⟩
    · rintro ⟨hne, h⟩
      refine ⟨i, hne, rfl, ?_⟩
      exact (mod_eq_iff_two (n := 2 * m) (x := i.val + 2) (c := j.val) (by omega) j.isLt).mpr (by omega)
  have hD_iff (i j : Fin (2 * m)) :
      (i, j) ∈ sD ↔ 1 ≤ i.val ∧ i.val ≤ m ∧ j.val + 1 = i.val := by
    simp only [sD, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨i', ⟨h1, h2⟩, hi, hj⟩; omega
    · rintro ⟨h1, h2, hj⟩; exact ⟨i, ⟨h1, h2⟩, rfl, by omega⟩
  have hA_iff (i j : Fin (2 * m)) :
      (i, j) ∈ sA ↔ m ≤ i.val ∧ j.val = i.val := by
    simp only [sA, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨i', h1, hi, hj⟩; exact ⟨by omega, by omega⟩
    · rintro ⟨h1, hj⟩; exact ⟨i, h1, rfl, hj.symm⟩
  have hE_iff (i j : Fin (2 * m)) :
      (i, j) ∈ sE ↔ i.val = 0 ∧ j.val = 2 * m - 2 := by
    simp only [sE, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
  have hunion : Finset.univ.filter (edgeEven m) = sB ∪ sC ∪ sD ∪ sA ∪ sE := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeEven, Finset.mem_union,
      hB_iff, hC_iff, hD_iff, hA_iff, hE_iff]
    tauto
  have dBC : Disjoint sB sC := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
    rw [hB_iff] at h1; rw [hC_iff] at h2; omega
  have dBCD : Disjoint (sB ∪ sC) sD := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
    rw [hD_iff] at h2
    rcases Finset.mem_union.mp h1 with hB | hC
    · rw [hB_iff] at hB; omega
    · rw [hC_iff] at hC; omega
  have dBCDA : Disjoint (sB ∪ sC ∪ sD) sA := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
    rw [hA_iff] at h2
    rcases Finset.mem_union.mp h1 with hBC | hD
    · rcases Finset.mem_union.mp hBC with hB | hC
      · rw [hB_iff] at hB; omega
      · rw [hC_iff] at hC; omega
    · rw [hD_iff] at hD; omega
  have dBCDAE : Disjoint (sB ∪ sC ∪ sD ∪ sA) sE := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
    rw [hE_iff] at h2
    rcases Finset.mem_union.mp h1 with hBCD | hA
    · rcases Finset.mem_union.mp hBCD with hBC | hD
      · rcases Finset.mem_union.mp hBC with hB | hC
        · rw [hB_iff] at hB; omega
        · rw [hC_iff] at hC; omega
      · rw [hD_iff] at hD; omega
    · rw [hA_iff] at hA; omega
  have cB : sB.card = 2 * m := by
    rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]; simp
  have cC : sC.card = 2 * m - 1 := by
    rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
    have heq : Finset.univ.filter (fun i : Fin (2 * m) => i.val ≠ m - 2) =
        Finset.univ.erase ⟨m - 2, by omega⟩ := by ext i; simp [Fin.ext_iff]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have cD : sD.card = m := by
    rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
    let f : Fin m → Fin (2 * m) := fun k => ⟨k.val + 1, by omega⟩
    have hf : Function.Injective f := fun x y h => by
      ext; have := congrArg Fin.val h; dsimp [f] at this; omega
    have heq : Finset.univ.filter (fun i : Fin (2 * m) => 1 ≤ i.val ∧ i.val ≤ m) =
        Finset.univ.image f := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff, f]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨⟨i.val - 1, by omega⟩, by dsimp; omega⟩
      · rintro ⟨k, hk⟩; omega
    rw [heq, Finset.card_image_of_injective _ hf, Finset.card_fin]
  have cA : sA.card = m := by
    rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
    let f : Fin m → Fin (2 * m) := fun k => ⟨k.val + m, by omega⟩
    have hf : Function.Injective f := fun x y h => by
      ext; have := congrArg Fin.val h; dsimp [f] at this; omega
    have heq : Finset.univ.filter (fun i : Fin (2 * m) => m ≤ i.val) = Finset.univ.image f := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff, f]
      constructor
      · intro h1; exact ⟨⟨i.val - m, by omega⟩, by dsimp; omega⟩
      · rintro ⟨k, hk⟩; omega
    rw [heq, Finset.card_image_of_injective _ hf, Finset.card_fin]
  have cE : sE.card = 1 := Finset.card_singleton _
  rw [hunion, Finset.card_union_of_disjoint dBCDAE, Finset.card_union_of_disjoint dBCDA,
    Finset.card_union_of_disjoint dBCD, Finset.card_union_of_disjoint dBC, cB, cC, cD, cA, cE]
  omega

private lemma sum_eq_three {I : Type*} [Fintype I] [DecidableEq I] (f : I → ℂ)
    (a b c : I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hoff : ∀ x, x ≠ a → x ≠ b → x ≠ c → f x = 0) :
    ∑ x, f x = f a + f b + f c := by
  have hsub : ∀ x ∈ Finset.univ, x ∉ ({a, b, c} : Finset I) → f x = 0 := by
    intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hoff x hx.1 hx.2.1 hx.2.2
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, c}) hsub]
  simp [Finset.sum_insert, hab, hac, hbc, add_assoc]

private lemma sum_eq_two {I : Type*} [Fintype I] [DecidableEq I] (f : I → ℂ)
    (a b : I) (hab : a ≠ b)
    (hoff : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x, f x = f a + f b := by
  have hsub : ∀ x ∈ Finset.univ, x ∉ ({a, b} : Finset I) → f x = 0 := by
    intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hoff x hx.1 hx.2
  rw [← Finset.sum_subset (Finset.subset_univ {a, b}) hsub]
  simp [Finset.sum_insert, hab]

private lemma sum_eq_four {I : Type*} [Fintype I] [DecidableEq I] (f : I → ℂ)
    (a b c d : I) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hoff : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → f x = 0) :
    ∑ x, f x = f a + f b + f c + f d := by
  have hsub : ∀ x ∈ Finset.univ, x ∉ ({a, b, c, d} : Finset I) → f x = 0 := by
    intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hoff x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, c, d}) hsub]
  simp [Finset.sum_insert, hab, hac, had, hbc, hbd, hcd, add_assoc]

private def eIdx (m : ℕ) (hm : 3 ≤ m) (k : ℕ) : Fin (2 * m) :=
  ⟨k % (2 * m), Nat.mod_lt _ (by omega)⟩

private lemma eIdx_lt {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : k < 2 * m) :
    (eIdx m hm k).val = k := Nat.mod_eq_of_lt hk

private lemma eIdx_sub {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (h1 : 2 * m ≤ k) (h2 : k < 4 * m) :
    (eIdx m hm k).val = k - 2 * m := mod_eq_sub_of_lt h1 (by omega)

private lemma eIdx_val_cases {m : ℕ} (hm : 3 ≤ m) (k : ℕ) (hk : k < 4 * m) :
    (k < 2 * m ∧ (eIdx m hm k).val = k) ∨ (2 * m ≤ k ∧ (eIdx m hm k).val = k - 2 * m) := by
  by_cases h : k < 2 * m
  · exact Or.inl ⟨h, eIdx_lt hm h⟩
  · exact Or.inr ⟨by omega, eIdx_sub hm (by omega) hk⟩

private lemma eIdx_eq_add {m : ℕ} (hm : 3 ≤ m) {x y : ℕ} (h : x = y + 2 * m) :
    eIdx m hm x = eIdx m hm y := by
  ext; simp [eIdx, h]

private lemma zmod_add_eq_even {m : ℕ} (hm : 3 ≤ m) (i j : Fin (2 * m)) (c : ℕ) (hc : c < 2 * m) :
    ((i.val : ZMod (2 * m)) + (j.val : ZMod (2 * m)) = (c : ZMod (2 * m))) ↔
      i.val + j.val = c ∨ i.val + j.val = 2 * m + c := by
  let _ : NeZero (2 * m) := ⟨by omega⟩
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hc]
  exact mod_eq_iff_two (by omega) hc

private def eB (m : ℕ) (hm : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ) (k : ℕ) : ℂ :=
  w (eIdx m hm k, eIdx m hm (k + 1))

private def eC (m : ℕ) (hm : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ) (k : ℕ) : ℂ :=
  w (eIdx m hm k, eIdx m hm (k + 2))

private def eD (m : ℕ) (hm : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ) (k : ℕ) : ℂ :=
  w (eIdx m hm k, eIdx m hm (k - 1))

private def eA (m : ℕ) (hm : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ) (k : ℕ) : ℂ :=
  w (eIdx m hm k, eIdx m hm k)

private def eEx (m : ℕ) (hm : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ) : ℂ :=
  w (eIdx m hm 0, eIdx m hm (2 * m - 2))

private lemma eB_per {m : ℕ} (hm : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ) (k : ℕ) :
    eB m hm w (k + 2 * m) = eB m hm w k := by
  simp only [eB, eIdx, Nat.add_mod_right, show k + 2 * m + 1 = (k + 1) + 2 * m by omega]

private lemma eC_per {m : ℕ} (hm : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ) (k : ℕ) :
    eC m hm w (k + 2 * m) = eC m hm w k := by
  simp only [eC, eIdx, Nat.add_mod_right, show k + 2 * m + 2 = (k + 2) + 2 * m by omega]

-- Part 3a: Row equations
private lemma even_row_eqs {m : ℕ} (hm : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ)
    (hoff : ∀ ij, ¬edgeEven m ij → w ij = 0)
    (hrow : ∀ i, ∑ j, w (i, j) = 0) :
    (eB m hm w 0 + eC m hm w 0 + eEx m hm w = 0) ∧
    (∀ i, 1 ≤ i → i ≤ m - 1 → i ≠ m - 2 → eD m hm w i + eB m hm w i + eC m hm w i = 0) ∧
    (eD m hm w (m - 2) + eB m hm w (m - 2) = 0) ∧
    (eA m hm w m + eD m hm w m + eB m hm w m + eC m hm w m = 0) ∧
    (∀ i, m + 1 ≤ i → i ≤ 2 * m - 1 → eA m hm w i + eB m hm w i + eC m hm w i = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := hrow (eIdx m hm 0)
    have hs := sum_eq_three (fun j => w (eIdx m hm 0, j))
      (eIdx m hm 1) (eIdx m hm 2) (eIdx m hm (2 * m - 2))
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (fun j h1 h2 h3 => hoff (eIdx m hm 0, j) (by
        have h1' : j.val ≠ 1 := fun e => h1 (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have h2' : j.val ≠ 2 := fun e => h2 (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have h3' : j.val ≠ 2 * m - 2 := fun e => h3 (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        simp only [edgeEven, eIdx_lt hm (show 0 < 2 * m by omega)]; omega))
    rw [hs] at h; exact h
  · intro i h1 h2 hne
    have h := hrow (eIdx m hm i)
    have hs := sum_eq_three (fun j => w (eIdx m hm i, j))
      (eIdx m hm (i - 1)) (eIdx m hm (i + 1)) (eIdx m hm (i + 2))
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (fun j ha hb hc => hoff (eIdx m hm i, j) (by
        have ha' : j.val ≠ i - 1 := fun e => ha (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hb' : j.val ≠ i + 1 := fun e => hb (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hc' : j.val ≠ i + 2 := fun e => hc (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        simp only [edgeEven, eIdx_lt hm (show i < 2 * m by omega)]; omega))
    rw [hs] at h; exact h
  · have h := hrow (eIdx m hm (m - 2))
    have hs := sum_eq_two (fun j => w (eIdx m hm (m - 2), j))
      (eIdx m hm (m - 3)) (eIdx m hm (m - 1))
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (fun j ha hb => hoff (eIdx m hm (m - 2), j) (by
        have ha' : j.val ≠ m - 3 := fun e => ha (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hb' : j.val ≠ m - 1 := fun e => hb (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        simp only [edgeEven, eIdx_lt hm (show m - 2 < 2 * m by omega)]; omega))
    rw [hs] at h
    have e1 : eIdx m hm (m - 2 - 1) = eIdx m hm (m - 3) := congrArg (eIdx m hm) (by omega)
    have e2 : eIdx m hm (m - 2 + 1) = eIdx m hm (m - 1) := congrArg (eIdx m hm) (by omega)
    simpa only [eD, eB, e1, e2] using h
  · have h := hrow (eIdx m hm m)
    have hs := sum_eq_four (fun j => w (eIdx m hm m, j))
      (eIdx m hm m) (eIdx m hm (m - 1)) (eIdx m hm (m + 1)) (eIdx m hm (m + 2))
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (fun j ha hb hc hd => hoff (eIdx m hm m, j) (by
        have ha' : j.val ≠ m := fun e => ha (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hb' : j.val ≠ m - 1 := fun e => hb (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hc' : j.val ≠ m + 1 := fun e => hc (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hd' : j.val ≠ m + 2 := fun e => hd (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        simp only [edgeEven, eIdx_lt hm (show m < 2 * m by omega)]; omega))
    rw [hs] at h; exact h
  · intro i h1 h2
    have h := hrow (eIdx m hm i)
    have hs := sum_eq_three (fun j => w (eIdx m hm i, j))
      (eIdx m hm i) (eIdx m hm (i + 1)) (eIdx m hm (i + 2))
      (by intro e; have := congrArg Fin.val e
          rcases eIdx_val_cases hm (i + 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
            rw [eIdx_lt hm (by omega), h'] at this <;> omega)
      (by intro e; have := congrArg Fin.val e
          rcases eIdx_val_cases hm (i + 2) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
            rw [eIdx_lt hm (by omega), h'] at this <;> omega)
      (by intro e; have := congrArg Fin.val e
          rcases eIdx_val_cases hm (i + 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
          rcases eIdx_val_cases hm (i + 2) (by omega) with ⟨_, h''⟩ | ⟨_, h''⟩ <;>
            rw [h', h''] at this <;> omega)
      (fun j ha hb hc => hoff (eIdx m hm i, j) (by
        have ha' : j.val ≠ (eIdx m hm i).val := fun e => ha (Fin.ext e)
        have hb' : j.val ≠ (eIdx m hm (i + 1)).val := fun e => hb (Fin.ext e)
        have hc' : j.val ≠ (eIdx m hm (i + 2)).val := fun e => hc (Fin.ext e)
        rw [eIdx_lt hm (by omega)] at ha'
        rcases eIdx_val_cases hm (i + 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
        rcases eIdx_val_cases hm (i + 2) (by omega) with ⟨_, h''⟩ | ⟨_, h''⟩ <;>
        · rw [h'] at hb'; rw [h''] at hc'
          simp only [edgeEven, eIdx_lt hm (show i < 2 * m by omega)]; omega))
    rw [hs] at h; exact h

-- Part 3b: Column equations
private lemma even_col_eqs {m : ℕ} (hm : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ)
    (hoff : ∀ ij, ¬edgeEven m ij → w ij = 0)
    (hcol : ∀ j, ∑ i, w (i, j) = 0) :
    (∀ j, j ≤ m - 1 → eD m hm w (j + 1) + eB m hm w (j + 2 * m - 1) + eC m hm w (j + 2 * m - 2) = 0) ∧
    (eA m hm w m + eB m hm w (m - 1) = 0) ∧
    (∀ j, m + 1 ≤ j → j ≤ 2 * m - 1 → j ≠ 2 * m - 2 →
      eA m hm w j + eB m hm w (j - 1) + eC m hm w (j - 2) = 0) ∧
    (eA m hm w (2 * m - 2) + eB m hm w (2 * m - 3) + eC m hm w (2 * m - 4) + eEx m hm w = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have h := hcol (eIdx m hm j)
    have hs := sum_eq_three (fun i => w (i, eIdx m hm j))
      (eIdx m hm (j + 1)) (eIdx m hm (j + 2 * m - 1)) (eIdx m hm (j + 2 * m - 2))
      (by intro e; have := congrArg Fin.val e
          rcases eIdx_val_cases hm (j + 2 * m - 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
            rw [eIdx_lt hm (by omega), h'] at this <;> omega)
      (by intro e; have := congrArg Fin.val e
          rcases eIdx_val_cases hm (j + 2 * m - 2) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
            rw [eIdx_lt hm (by omega), h'] at this <;> omega)
      (by intro e; have := congrArg Fin.val e
          rcases eIdx_val_cases hm (j + 2 * m - 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
          rcases eIdx_val_cases hm (j + 2 * m - 2) (by omega) with ⟨_, h''⟩ | ⟨_, h''⟩ <;>
            rw [h', h''] at this <;> omega)
      (fun i ha hb hc => hoff (i, eIdx m hm j) (by
        have ha' : i.val ≠ (eIdx m hm (j + 1)).val := fun e => ha (Fin.ext e)
        have hb' : i.val ≠ (eIdx m hm (j + 2 * m - 1)).val := fun e => hb (Fin.ext e)
        have hc' : i.val ≠ (eIdx m hm (j + 2 * m - 2)).val := fun e => hc (Fin.ext e)
        rw [eIdx_lt hm (by omega)] at ha'
        rcases eIdx_val_cases hm (j + 2 * m - 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
        rcases eIdx_val_cases hm (j + 2 * m - 2) (by omega) with ⟨_, h''⟩ | ⟨_, h''⟩ <;>
        · rw [h'] at hb'; rw [h''] at hc'
          simp only [edgeEven, eIdx_lt hm (show j < 2 * m by omega)]; omega))
    rw [hs] at h
    have e1 : eIdx m hm (j + 1 - 1) = eIdx m hm j := congrArg (eIdx m hm) (by omega)
    have e2 : eIdx m hm (j + 2 * m - 1 + 1) = eIdx m hm j := eIdx_eq_add hm (by omega)
    have e3 : eIdx m hm (j + 2 * m - 2 + 2) = eIdx m hm j := eIdx_eq_add hm (by omega)
    simpa only [eD, eB, eC, e1, e2, e3] using h
  · have h := hcol (eIdx m hm m)
    have hs := sum_eq_two (fun i => w (i, eIdx m hm m)) (eIdx m hm m) (eIdx m hm (m - 1))
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (fun i ha hb => hoff (i, eIdx m hm m) (by
        have ha' : i.val ≠ m := fun e => ha (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hb' : i.val ≠ m - 1 := fun e => hb (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        simp only [edgeEven, eIdx_lt hm (show m < 2 * m by omega)]; omega))
    rw [hs] at h
    have e1 : eIdx m hm (m - 1 + 1) = eIdx m hm m := congrArg (eIdx m hm) (by omega)
    simpa only [eA, eB, e1] using h
  · intro j h1 h2 hne
    have h := hcol (eIdx m hm j)
    have hs := sum_eq_three (fun i => w (i, eIdx m hm j))
      (eIdx m hm j) (eIdx m hm (j - 1)) (eIdx m hm (j - 2))
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (fun i ha hb hc => hoff (i, eIdx m hm j) (by
        have ha' : i.val ≠ j := fun e => ha (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hb' : i.val ≠ j - 1 := fun e => hb (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hc' : i.val ≠ j - 2 := fun e => hc (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        simp only [edgeEven, eIdx_lt hm (show j < 2 * m by omega)]; omega))
    rw [hs] at h
    have e1 : eIdx m hm (j - 1 + 1) = eIdx m hm j := congrArg (eIdx m hm) (by omega)
    have e2 : eIdx m hm (j - 2 + 2) = eIdx m hm j := congrArg (eIdx m hm) (by omega)
    simpa only [eA, eB, eC, e1, e2] using h
  · have h := hcol (eIdx m hm (2 * m - 2))
    have hs := sum_eq_four (fun i => w (i, eIdx m hm (2 * m - 2)))
      (eIdx m hm (2 * m - 2)) (eIdx m hm (2 * m - 3)) (eIdx m hm (2 * m - 4)) (eIdx m hm 0)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (fun i ha hb hc hd => hoff (i, eIdx m hm (2 * m - 2)) (by
        have ha' : i.val ≠ 2 * m - 2 := fun e => ha (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hb' : i.val ≠ 2 * m - 3 := fun e => hb (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hc' : i.val ≠ 2 * m - 4 := fun e => hc (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hd' : i.val ≠ 0 := fun e => hd (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        simp only [edgeEven, eIdx_lt hm (show 2 * m - 2 < 2 * m by omega)]; omega))
    rw [hs] at h
    have e1 : eIdx m hm (2 * m - 3 + 1) = eIdx m hm (2 * m - 2) := congrArg (eIdx m hm) (by omega)
    have e2 : eIdx m hm (2 * m - 4 + 2) = eIdx m hm (2 * m - 2) := congrArg (eIdx m hm) (by omega)
    simpa only [eA, eB, eC, eEx, e1, e2] using h

-- Part 3c: Color equations
private lemma even_color_eqs {m : ℕ} (hm : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ)
    (hoff : ∀ ij, ¬edgeEven m ij → w ij = 0)
    (hcolor : ∀ c : ZMod (2 * m), (∑ ij : Fin (2 * m) × Fin (2 * m),
      if (ij.1.val : ZMod (2 * m)) + (ij.2.val : ZMod (2 * m)) = c then w ij else 0) = 0) :
    (∀ t, t ≤ m - 1 → eB m hm w t + eB m hm w (t + m) + eD m hm w (t + 1) = 0) ∧
    (∀ t, t ≤ m - 2 → eC m hm w (t + 2 * m - 1) + eC m hm w (t + m - 1) + eA m hm w (t + m) = 0) ∧
    (eEx m hm w + eC m hm w (2 * m - 2) + eA m hm w (2 * m - 1) = 0) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have h := hcolor ((2 * t + 1 : ℕ) : ZMod (2 * m))
    have hs := sum_eq_three
      (fun ij : Fin (2 * m) × Fin (2 * m) =>
        if (ij.1.val : ZMod (2 * m)) + (ij.2.val : ZMod (2 * m)) = ((2 * t + 1 : ℕ) : ZMod (2 * m))
        then w ij else 0)
      (eIdx m hm t, eIdx m hm (t + 1)) (eIdx m hm (t + m), eIdx m hm (t + m + 1))
      (eIdx m hm (t + 1), eIdx m hm t)
      (by intro e; have := congrArg (fun p => p.1.val) e
          rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg (fun p => p.1.val) e
          rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg (fun p => p.1.val) e
          rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (fun ij ha hb hc => by
        split_ifs with hcond
        · apply hoff ij
          rw [zmod_add_eq_even hm ij.1 ij.2 (2 * t + 1) (by omega)] at hcond
          have ha' : ij.1.val ≠ t ∨ ij.2.val ≠ t + 1 := by
            by_contra h'; push Not at h'
            exact ha (Prod.ext (Fin.ext (by rw [h'.1, eIdx_lt hm (by omega)]))
                               (Fin.ext (by rw [h'.2, eIdx_lt hm (by omega)])))
          have hc' : ij.1.val ≠ t + 1 ∨ ij.2.val ≠ t := by
            by_contra h'; push Not at h'
            exact hc (Prod.ext (Fin.ext (by rw [h'.1, eIdx_lt hm (by omega)]))
                               (Fin.ext (by rw [h'.2, eIdx_lt hm (by omega)])))
          have hb' : ij.1.val ≠ t + m ∨ ij.2.val ≠ (eIdx m hm (t + m + 1)).val := by
            by_contra h'; push Not at h'
            exact hb (Prod.ext (Fin.ext (by rw [h'.1, eIdx_lt hm (by omega)])) (Fin.ext h'.2))
          rcases eIdx_val_cases hm (t + m + 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
          · rw [h'] at hb'; simp only [edgeEven]; omega
        · rfl)
    rw [hs] at h
    have c1 : ((eIdx m hm t).val : ZMod (2 * m)) + ((eIdx m hm (t + 1)).val : ZMod (2 * m)) =
        ((2 * t + 1 : ℕ) : ZMod (2 * m)) := by
      rw [zmod_add_eq_even hm _ _ (2 * t + 1) (by omega), eIdx_lt hm (by omega), eIdx_lt hm (by omega)]
      omega
    have c2 : ((eIdx m hm (t + m)).val : ZMod (2 * m)) + ((eIdx m hm (t + m + 1)).val : ZMod (2 * m)) =
        ((2 * t + 1 : ℕ) : ZMod (2 * m)) := by
      rw [zmod_add_eq_even hm _ _ (2 * t + 1) (by omega), eIdx_lt hm (k := t + m) (by omega)]
      rcases eIdx_val_cases hm (t + m + 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [h'] <;> omega
    have c3 : ((eIdx m hm (t + 1)).val : ZMod (2 * m)) + ((eIdx m hm t).val : ZMod (2 * m)) =
        ((2 * t + 1 : ℕ) : ZMod (2 * m)) := by
      rw [zmod_add_eq_even hm _ _ (2 * t + 1) (by omega), eIdx_lt hm (by omega), eIdx_lt hm (by omega)]
      omega
    simp only [c1, c2, c3, ↓reduceIte] at h
    have e3 : eIdx m hm (t + 1 - 1) = eIdx m hm t := congrArg (eIdx m hm) (by omega)
    simpa only [eB, eD, e3] using h
  · intro t ht
    have h := hcolor ((2 * t : ℕ) : ZMod (2 * m))
    have hs := sum_eq_three
      (fun ij : Fin (2 * m) × Fin (2 * m) =>
        if (ij.1.val : ZMod (2 * m)) + (ij.2.val : ZMod (2 * m)) = ((2 * t : ℕ) : ZMod (2 * m))
        then w ij else 0)
      (eIdx m hm (t + 2 * m - 1), eIdx m hm (t + 1))
      (eIdx m hm (t + m - 1), eIdx m hm (t + m + 1))
      (eIdx m hm (t + m), eIdx m hm (t + m))
      (by intro e; have := congrArg (fun p => p.1.val) e
          rcases eIdx_val_cases hm (t + 2 * m - 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
            rw [h', eIdx_lt hm (by omega)] at this <;> omega)
      (by intro e; have := congrArg (fun p => p.1.val) e
          rcases eIdx_val_cases hm (t + 2 * m - 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
            rw [h', eIdx_lt hm (by omega)] at this <;> omega)
      (by intro e; have := congrArg (fun p => p.1.val) e
          rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (fun ij ha hb hc => by
        split_ifs with hcond
        · apply hoff ij
          rw [zmod_add_eq_even hm ij.1 ij.2 (2 * t) (by omega)] at hcond
          have ha' : ij.1.val ≠ (eIdx m hm (t + 2 * m - 1)).val ∨ ij.2.val ≠ t + 1 := by
            by_contra h'; push Not at h'
            exact ha (Prod.ext (Fin.ext h'.1) (Fin.ext (by rw [h'.2, eIdx_lt hm (by omega)])))
          have hb' : ij.1.val ≠ t + m - 1 ∨ ij.2.val ≠ t + m + 1 := by
            by_contra h'; push Not at h'
            exact hb (Prod.ext (Fin.ext (by rw [h'.1, eIdx_lt hm (by omega)]))
                               (Fin.ext (by rw [h'.2, eIdx_lt hm (by omega)])))
          have hc' : ij.1.val ≠ t + m ∨ ij.2.val ≠ t + m := by
            by_contra h'; push Not at h'
            exact hc (Prod.ext (Fin.ext (by rw [h'.1, eIdx_lt hm (by omega)]))
                               (Fin.ext (by rw [h'.2, eIdx_lt hm (by omega)])))
          rcases eIdx_val_cases hm (t + 2 * m - 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
          · rw [h'] at ha'; simp only [edgeEven]; omega
        · rfl)
    rw [hs] at h
    have c1 : ((eIdx m hm (t + 2 * m - 1)).val : ZMod (2 * m)) +
        ((eIdx m hm (t + 1)).val : ZMod (2 * m)) = ((2 * t : ℕ) : ZMod (2 * m)) := by
      rw [zmod_add_eq_even hm _ _ (2 * t) (by omega), eIdx_lt hm (k := t + 1) (by omega)]
      rcases eIdx_val_cases hm (t + 2 * m - 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [h'] <;> omega
    have c2 : ((eIdx m hm (t + m - 1)).val : ZMod (2 * m)) +
        ((eIdx m hm (t + m + 1)).val : ZMod (2 * m)) = ((2 * t : ℕ) : ZMod (2 * m)) := by
      rw [zmod_add_eq_even hm _ _ (2 * t) (by omega),
        eIdx_lt hm (k := t + m - 1) (by omega), eIdx_lt hm (k := t + m + 1) (by omega)]
      omega
    have c3 : ((eIdx m hm (t + m)).val : ZMod (2 * m)) +
        ((eIdx m hm (t + m)).val : ZMod (2 * m)) = ((2 * t : ℕ) : ZMod (2 * m)) := by
      rw [zmod_add_eq_even hm _ _ (2 * t) (by omega), eIdx_lt hm (k := t + m) (by omega)]
      omega
    simp only [c1, c2, c3, ↓reduceIte] at h
    have e1 : eIdx m hm (t + 2 * m - 1 + 2) = eIdx m hm (t + 1) := eIdx_eq_add hm (by omega)
    have e2 : eIdx m hm (t + m - 1 + 2) = eIdx m hm (t + m + 1) := congrArg (eIdx m hm) (by omega)
    simpa only [eC, eA, e1, e2] using h
  · have h := hcolor ((2 * m - 2 : ℕ) : ZMod (2 * m))
    have hs := sum_eq_three
      (fun ij : Fin (2 * m) × Fin (2 * m) =>
        if (ij.1.val : ZMod (2 * m)) + (ij.2.val : ZMod (2 * m)) = ((2 * m - 2 : ℕ) : ZMod (2 * m))
        then w ij else 0)
      (eIdx m hm 0, eIdx m hm (2 * m - 2)) (eIdx m hm (2 * m - 2), eIdx m hm 0)
      (eIdx m hm (2 * m - 1), eIdx m hm (2 * m - 1))
      (by intro e; have := congrArg (fun p => p.1.val) e
          rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg (fun p => p.1.val) e
          rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg (fun p => p.1.val) e
          rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (fun ij ha hb hc => by
        split_ifs with hcond
        · apply hoff ij
          rw [zmod_add_eq_even hm ij.1 ij.2 (2 * m - 2) (by omega)] at hcond
          have ha' : ij.1.val ≠ 0 ∨ ij.2.val ≠ 2 * m - 2 := by
            by_contra h'; push Not at h'
            exact ha (Prod.ext (Fin.ext (by rw [h'.1, eIdx_lt hm (by omega)]))
                               (Fin.ext (by rw [h'.2, eIdx_lt hm (by omega)])))
          have hb' : ij.1.val ≠ 2 * m - 2 ∨ ij.2.val ≠ 0 := by
            by_contra h'; push Not at h'
            exact hb (Prod.ext (Fin.ext (by rw [h'.1, eIdx_lt hm (by omega)]))
                               (Fin.ext (by rw [h'.2, eIdx_lt hm (by omega)])))
          have hc' : ij.1.val ≠ 2 * m - 1 ∨ ij.2.val ≠ 2 * m - 1 := by
            by_contra h'; push Not at h'
            exact hc (Prod.ext (Fin.ext (by rw [h'.1, eIdx_lt hm (by omega)]))
                               (Fin.ext (by rw [h'.2, eIdx_lt hm (by omega)])))
          simp only [edgeEven]; omega
        · rfl)
    rw [hs] at h
    have c1 : ((eIdx m hm 0).val : ZMod (2 * m)) + ((eIdx m hm (2 * m - 2)).val : ZMod (2 * m)) =
        ((2 * m - 2 : ℕ) : ZMod (2 * m)) := by
      rw [zmod_add_eq_even hm _ _ (2 * m - 2) (by omega),
        eIdx_lt hm (k := 0) (by omega), eIdx_lt hm (k := 2 * m - 2) (by omega)]
      omega
    have c2 : ((eIdx m hm (2 * m - 2)).val : ZMod (2 * m)) + ((eIdx m hm 0).val : ZMod (2 * m)) =
        ((2 * m - 2 : ℕ) : ZMod (2 * m)) := by
      rw [zmod_add_eq_even hm _ _ (2 * m - 2) (by omega),
        eIdx_lt hm (k := 2 * m - 2) (by omega), eIdx_lt hm (k := 0) (by omega)]
      omega
    have c3 : ((eIdx m hm (2 * m - 1)).val : ZMod (2 * m)) + ((eIdx m hm (2 * m - 1)).val : ZMod (2 * m)) =
        ((2 * m - 2 : ℕ) : ZMod (2 * m)) := by
      rw [zmod_add_eq_even hm _ _ (2 * m - 2) (by omega), eIdx_lt hm (k := 2 * m - 1) (by omega)]
      omega
    simp only [c1, c2, c3, ↓reduceIte] at h
    have e2 : eIdx m hm (2 * m - 2 + 2) = eIdx m hm 0 := eIdx_eq_add hm (by omega)
    simpa only [eEx, eC, eA, e2] using h

-- Part 3d: Solve A, D, B, C in terms of alpha = ex and beta = A m
private lemma even_solve_AD {m : ℕ} (hm : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ)
    (hoff : ∀ ij, ¬edgeEven m ij → w ij = 0)
    (hrow : ∀ i, ∑ j, w (i, j) = 0)
    (hcol : ∀ j, ∑ i, w (i, j) = 0)
    (hcolor : ∀ c : ZMod (2 * m), (∑ ij : Fin (2 * m) × Fin (2 * m),
      if (ij.1.val : ZMod (2 * m)) + (ij.2.val : ZMod (2 * m)) = c then w ij else 0) = 0) :
    let α := eEx m hm w
    let β := eA m hm w m
    (∀ j, m ≤ j → j ≤ 2 * m - 1 → eA m hm w j = β) ∧
    (eD m hm w m = α + β) ∧
    (eD m hm w (m - 1) = α + β) ∧
    (∀ t, 1 ≤ t → t ≤ m - 2 → eD m hm w t = 2 * α + β) := by
  obtain ⟨hrow0, hrow_mid, hrow_m2, hrow_m, hrow_hi⟩ := even_row_eqs hm w hoff hrow
  obtain ⟨hcol_lo, hcol_m, hcol_hi, hcol_2m2⟩ := even_col_eqs hm w hoff hcol
  obtain ⟨hodd_col, heven_col, heven_col_last⟩ := even_color_eqs hm w hoff hcolor
  set B := eB m hm w
  set C := eC m hm w
  set D := eD m hm w
  set A := eA m hm w
  set ex := eEx m hm w
  have hRP_mid (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ m - 3) :
      D t - D (t + 1) + A (t + m) - A (t + m + 1) = 0 := by
    have hr1 := hrow_mid t h1 (by omega) (by omega)
    have hr2 := hrow_hi (t + m) (by omega) (by omega)
    have ho := hodd_col t (by omega)
    have he := heven_col (t + 1) (by omega)
    have he1 : C (t + 1 + 2 * m - 1) = C t := by
      dsimp only [C]; rw [show t + 1 + 2 * m - 1 = t + 2 * m by omega, eC_per]
    have he2 : C (t + 1 + m - 1) = C (t + m) := by congr 1; omega
    have he3 : A (t + 1 + m) = A (t + m + 1) := by congr 1; omega
    rw [he1, he2, he3] at he
    linear_combination hr1 + hr2 - ho - he
  have hRP_m2 : D (m - 2) - D (m - 1) + A (2 * m - 2) - A (2 * m - 1) - ex = 0 := by
    have hr2 := hrow_hi (2 * m - 2) (by omega) (by omega)
    have ho := hodd_col (m - 2) (by omega)
    rw [show m - 2 + m = 2 * m - 2 by omega, show m - 2 + 1 = m - 1 by omega] at ho
    linear_combination hrow_m2 + hr2 - ho - heven_col_last
  have hRP_m1 : D (m - 1) - D m + A (2 * m - 1) - A m = 0 := by
    have hr1 := hrow_mid (m - 1) (by omega) (by omega) (by omega)
    have hr2 := hrow_hi (2 * m - 1) (by omega) (by omega)
    have ho := hodd_col (m - 1) (by omega)
    have he := heven_col 0 (by omega)
    rw [show m - 1 + m = 2 * m - 1 by omega, show m - 1 + 1 = m by omega] at ho
    rw [show 0 + 2 * m - 1 = 2 * m - 1 by omega, show 0 + m - 1 = m - 1 by omega, Nat.zero_add] at he
    linear_combination hr1 + hr2 - ho - he
  have hCP_mid (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ m - 3) :
      D (t + 1) - D t + A (t + m) - A (t + m - 1) = 0 := by
    have hc1 := hcol_lo t (by omega)
    have hc2 := hcol_hi (t + m) (by omega) (by omega) (by omega)
    have ho := hodd_col (t - 1) (by omega)
    have he := heven_col (t - 1) (by omega)
    have eb1 : B (t + 2 * m - 1) = B (t - 1) := by
      dsimp only [B]; rw [show t + 2 * m - 1 = (t - 1) + 2 * m by omega, eB_per]
    have ec1 : C (t + 2 * m - 2) = C (t - 1 + 2 * m - 1) := by congr 1; omega
    have eb2 : B (t + m - 1) = B (t - 1 + m) := by congr 1; omega
    have ec2 : C (t + m - 2) = C (t - 1 + m - 1) := by congr 1; omega
    have ed : D (t - 1 + 1) = D t := by congr 1; omega
    have ea : A (t - 1 + m) = A (t + m - 1) := by congr 1; omega
    rw [eb1, ec1] at hc1; rw [eb2, ec2] at hc2; rw [ed] at ho; rw [ea] at he
    linear_combination hc1 + hc2 - ho - he
  have hCP_m2 : D (m - 1) - D (m - 2) + A (2 * m - 2) - A (2 * m - 3) + ex = 0 := by
    have hc1 := hcol_lo (m - 2) (by omega)
    have ho := hodd_col (m - 3) (by omega)
    have he := heven_col (m - 3) (by omega)
    have ed1 : D (m - 2 + 1) = D (m - 1) := by congr 1; omega
    have eb1 : B (m - 2 + 2 * m - 1) = B (m - 3) := by
      dsimp only [B]; rw [show m - 2 + 2 * m - 1 = (m - 3) + 2 * m by omega, eB_per]
    have ec1 : C (m - 2 + 2 * m - 2) = C (m - 3 + 2 * m - 1) := by congr 1; omega
    have eb2 : B (m - 3 + m) = B (2 * m - 3) := by congr 1; omega
    have ec2 : C (m - 3 + m - 1) = C (2 * m - 4) := by congr 1; omega
    have ed2 : D (m - 3 + 1) = D (m - 2) := by congr 1; omega
    have ea : A (m - 3 + m) = A (2 * m - 3) := by congr 1; omega
    rw [ed1, eb1, ec1] at hc1; rw [eb2, ed2] at ho; rw [ec2, ea] at he
    linear_combination hc1 + hcol_2m2 - ho - he
  have hCP_m1 : D m - D (m - 1) + A (2 * m - 1) - A (2 * m - 2) = 0 := by
    have hc1 := hcol_lo (m - 1) (by omega)
    have hc2 := hcol_hi (2 * m - 1) (by omega) (by omega) (by omega)
    have ho := hodd_col (m - 2) (by omega)
    have he := heven_col (m - 2) (by omega)
    have ed1 : D (m - 1 + 1) = D m := by congr 1; omega
    have eb1 : B (m - 1 + 2 * m - 1) = B (m - 2) := by
      dsimp only [B]; rw [show m - 1 + 2 * m - 1 = (m - 2) + 2 * m by omega, eB_per]
    have ec1 : C (m - 1 + 2 * m - 2) = C (m - 2 + 2 * m - 1) := by congr 1; omega
    have eb2 : B (2 * m - 1 - 1) = B (m - 2 + m) := by congr 1; omega
    have ec2 : C (2 * m - 1 - 2) = C (m - 2 + m - 1) := by congr 1; omega
    have ed2 : D (m - 2 + 1) = D (m - 1) := by congr 1; omega
    have ea : A (m - 2 + m) = A (2 * m - 2) := by congr 1; omega
    rw [ed1, eb1, ec1] at hc1; rw [eb2, ec2] at hc2; rw [ed2] at ho; rw [ea] at he
    linear_combination hc1 + hc2 - ho - he
  let δ : ℂ := A (m + 1) - A m
  have hA_step (t : ℕ) (ht : t ≤ m - 2) : A (t + m + 1) - A (t + m) = δ := by
    induction t with
    | zero => simp only [Nat.zero_add, δ]
    | succ k ih =>
      have ihk := ih (by omega)
      have hdiff : A (k + 1 + m + 1) - A (k + 1 + m) = A (k + 1 + m) - A (k + 1 + m - 1) := by
        by_cases hk : k + 1 ≤ m - 3
        · linear_combination -hRP_mid (k + 1) (by omega) hk - hCP_mid (k + 1) (by omega) hk
        · have hkm : k + 1 = m - 2 := by omega
          rw [hkm, show m - 2 + m + 1 = 2 * m - 1 by omega,
            show m - 2 + m - 1 = 2 * m - 3 by omega, show m - 2 + m = 2 * m - 2 by omega]
          linear_combination -hRP_m2 - hCP_m2
      rw [hdiff, show k + 1 + m - 1 = k + m by omega, show k + 1 + m = k + m + 1 by omega]
      exact ihk
  have hA_wrap : A m - A (2 * m - 1) = δ := by
    have h1 := hA_step (m - 2) (le_refl _)
    rw [show m - 2 + m + 1 = 2 * m - 1 by omega, show m - 2 + m = 2 * m - 2 by omega] at h1
    linear_combination h1 - hRP_m1 - hCP_m1
  have hA_lin (t : ℕ) (ht : t ≤ m - 1) : A (t + m) = A m + (t : ℂ) * δ := by
    induction t with
    | zero => simp
    | succ k ih =>
      have ihk := ih (by omega)
      have hs := hA_step k (by omega)
      rw [show k + 1 + m = k + m + 1 by omega]
      push_cast
      linear_combination ihk + hs
  have hδ0 : δ = 0 := by
    have hlast := hA_lin (m - 1) (le_refl _)
    rw [show m - 1 + m = 2 * m - 1 by omega] at hlast
    have hmδ : (m : ℂ) * δ = 0 := by
      have hcast : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
      linear_combination -hlast - hA_wrap - congrArg (· * δ) hcast
    exact (mul_eq_zero.mp hmδ).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  let β : ℂ := A m
  let α : ℂ := ex
  have hA_eq (j : ℕ) (h1 : m ≤ j) (h2 : j ≤ 2 * m - 1) : A j = β := by
    have := hA_lin (j - m) (by omega)
    rw [show j - m + m = j by omega, hδ0, mul_zero, add_zero] at this
    exact this
  let d : ℂ := D m
  have hD_m1 : D (m - 1) = d := by
    linear_combination hRP_m1 - hA_eq (2 * m - 1) (by omega) (by omega)
  have hD_m2 : D (m - 2) = d + α := by
    linear_combination hRP_m2 + hD_m1 - hA_eq (2 * m - 2) (by omega) (by omega) +
      hA_eq (2 * m - 1) (by omega) (by omega)
  have hD_lo (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ m - 2) : D t = d + α := by
    have hstep (k : ℕ) (hk : k ≤ m - 3) : D (m - 2 - k) = d + α := by
      induction k with
      | zero => simpa using hD_m2
      | succ j ih =>
        have ihj := ih (by omega)
        have hr := hRP_mid (m - 2 - (j + 1)) (by omega) (by omega)
        rw [show m - 2 - (j + 1) + 1 = m - 2 - j by omega] at hr
        linear_combination hr + ihj - hA_eq (m - 2 - (j + 1) + m) (by omega) (by omega) +
          hA_eq (m - 2 - (j + 1) + m + 1) (by omega) (by omega)
    have := hstep (m - 2 - t) (by omega)
    rwa [show m - 2 - (m - 2 - t) = t by omega] at this
  have hBm1 : B (m - 1) = -β := by linear_combination hcol_m
  have hB2m1 : B (2 * m - 1) = β - d := by
    have ho := hodd_col (m - 1) (by omega)
    rw [show m - 1 + m = 2 * m - 1 by omega, show m - 1 + 1 = m by omega] at ho
    linear_combination ho - hBm1
  have hC2m2 : C (2 * m - 2) = -α - β := by
    linear_combination heven_col_last - hA_eq (2 * m - 1) (by omega) (by omega)
  have hB2m2 : B (2 * m - 2) = α := by
    linear_combination hrow_hi (2 * m - 2) (by omega) (by omega) -
      hA_eq (2 * m - 2) (by omega) (by omega) - hC2m2
  have hC2m1 : C (2 * m - 1) = d - 2 * β := by
    linear_combination hrow_hi (2 * m - 1) (by omega) (by omega) -
      hA_eq (2 * m - 1) (by omega) (by omega) - hB2m1
  have hCm1 : C (m - 1) = β - d := by
    have he := heven_col 0 (by omega)
    rw [show 0 + 2 * m - 1 = 2 * m - 1 by omega, show 0 + m - 1 = m - 1 by omega, Nat.zero_add] at he
    linear_combination he - hC2m1
  have hC2m3 : C (2 * m - 3) = -α - β := by
    have hc := hcol_hi (2 * m - 1) (by omega) (by omega) (by omega)
    rw [show 2 * m - 1 - 1 = 2 * m - 2 by omega, show 2 * m - 1 - 2 = 2 * m - 3 by omega] at hc
    linear_combination hc - hA_eq (2 * m - 1) (by omega) (by omega) - hB2m2
  have hd_eq : d = α + β := by
    by_cases hm3 : m = 3
    · subst hm3
      have hB3 : B 3 = d - 2 * β - α := by
        linear_combination hcol_2m2 - hA_eq 4 (by omega) (by omega) - hCm1
      have hC3 : C 3 = β - 2 * d + α := by linear_combination hrow_m - hB3
      linear_combination (hC3 - hC2m3) / 2
    · have hcm1 := hcol_hi (m + 1) (by omega) (by omega) (by omega)
      rw [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega] at hcm1
      have hBm : B m = d - 2 * β := by
        linear_combination hcm1 - hA_eq (m + 1) (by omega) (by omega) - hCm1
      have hCm : C m = β - 2 * d := by linear_combination hrow_m - hBm
      have hC_band (k : ℕ) (hk : k ≤ m - 4) : C (m + k) = β - 2 * d := by
        induction k with
        | zero => simpa using hCm
        | succ j ih =>
          have ihj := ih (by omega)
          have hcj := hcol_hi (m + j + 2) (by omega) (by omega) (by omega)
          have hrj := hrow_hi (m + j + 1) (by omega) (by omega)
          rw [show m + j + 2 - 1 = m + j + 1 by omega, show m + j + 2 - 2 = m + j by omega] at hcj
          rw [show m + (j + 1) = m + j + 1 by omega]
          linear_combination hrj - hcj + hA_eq (m + j + 2) (by omega) (by omega) -
            hA_eq (m + j + 1) (by omega) (by omega) + ihj
      have hC2m4 : C (2 * m - 4) = β - 2 * d := by
        have := hC_band (m - 4) (le_refl _)
        rwa [show m + (m - 4) = 2 * m - 4 by omega] at this
      have hB2m3 : B (2 * m - 3) = 2 * d - 2 * β - α := by
        linear_combination hcol_2m2 - hA_eq (2 * m - 2) (by omega) (by omega) - hC2m4
      have hC2m3' : C (2 * m - 3) = β - 2 * d + α := by
        linear_combination hrow_hi (2 * m - 3) (by omega) (by omega) -
          hA_eq (2 * m - 3) (by omega) (by omega) - hB2m3
      linear_combination (hC2m3' - hC2m3) / 2
  refine ⟨hA_eq, hd_eq, by linear_combination hD_m1 + hd_eq, ?_⟩
  intro t h1 h2
  linear_combination hD_lo t h1 h2 + hd_eq

-- Part 3e: Finish even fiber detection
private theorem case_even (m : ℕ) (hm : 3 ≤ m) :
    let a := 2 * m
    let r := (a - 1) * (a - 1) - 1
    ∃ mark : Fin a ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin a → ℂ,
      (∀ t, x (mark t) ⟨0, by omega⟩ ≠ 0) ∧
      ∀ F : Fin a → Fin a × Fin a → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin a, (x s ij.1 * y s ij.2) * F t ij = 0) →
        (∀ t i, ∑ j, y (mark t) j * F t (i, j) = 0) →
        (∀ t j, ∑ i, x (mark t) i * F t (i, j) = 0) → (∑ t, F t) = 0 → F = 0 := by
  classical
  let _ : NeZero (2 * m) := ⟨by omega⟩
  refine from_character_fiber (2 * m) (by omega) (edgeEven m) (edgeEven_card m hm) ?_
  intro s w hoff hrow hcol hcolor hvan
  obtain ⟨hrow0, hrow_mid, hrow_m2, hrow_m, hrow_hi⟩ := even_row_eqs hm w hoff hrow
  obtain ⟨_, hcol_m, hcol_hi, _⟩ := even_col_eqs hm w hoff hcol
  obtain ⟨hodd_col, heven_col, heven_col_last⟩ := even_color_eqs hm w hoff hcolor
  obtain ⟨hA_eq, hDm, hDm1, hD_lo⟩ := even_solve_AD hm w hoff hrow hcol hcolor
  let B := eB m hm w
  let C := eC m hm w
  let D := eD m hm w
  let A := eA m hm w
  let α : ℂ := eEx m hm w
  let β : ℂ := eA m hm w m
  have hC_miss : C (m - 2) = 0 := by
    apply hoff
    simp only [edgeEven, eIdx_lt hm (show m - 2 < 2 * m by omega),
      eIdx_lt hm (show m - 2 + 2 < 2 * m by omega)]
    omega
  have hBm1 : B (m - 1) = -β := by linear_combination hcol_m
  have hB2m1 : B (2 * m - 1) = -α := by
    have ho := hodd_col (m - 1) (by omega)
    rw [show m - 1 + m = 2 * m - 1 by omega, show m - 1 + 1 = m by omega] at ho
    linear_combination ho - hBm1 - hDm
  have hC2m2 : C (2 * m - 2) = -α - β := by
    linear_combination heven_col_last - hA_eq (2 * m - 1) (by omega) (by omega)
  have hB2m2 : B (2 * m - 2) = α := by
    linear_combination hrow_hi (2 * m - 2) (by omega) (by omega) -
      hA_eq (2 * m - 2) (by omega) (by omega) - hC2m2
  have hC2m1 : C (2 * m - 1) = α - β := by
    linear_combination hrow_hi (2 * m - 1) (by omega) (by omega) -
      hA_eq (2 * m - 1) (by omega) (by omega) - hB2m1
  have hCm1 : C (m - 1) = -α := by
    have he := heven_col 0 (by omega)
    rw [show 0 + 2 * m - 1 = 2 * m - 1 by omega, show 0 + m - 1 = m - 1 by omega, Nat.zero_add] at he
    linear_combination he - hC2m1
  have hC2m3 : C (2 * m - 3) = -α - β := by
    have hc := hcol_hi (2 * m - 1) (by omega) (by omega) (by omega)
    rw [show 2 * m - 1 - 1 = 2 * m - 2 by omega, show 2 * m - 1 - 2 = 2 * m - 3 by omega] at hc
    linear_combination hc - hA_eq (2 * m - 1) (by omega) (by omega) - hB2m2
  have hC_hi (j : ℕ) (h1 : m ≤ j) (h2 : j ≤ 2 * m - 4) : C j = -2 * α - β := by
    have hcm1 := hcol_hi (m + 1) (by omega) (by omega) (by omega)
    rw [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega] at hcm1
    have hBm : B m = α - β := by
      linear_combination hcm1 - hA_eq (m + 1) (by omega) (by omega) - hCm1
    have hCm : C m = -2 * α - β := by linear_combination hrow_m - hBm - hDm
    have hband (k : ℕ) (hk : k ≤ m - 4) : C (m + k) = -2 * α - β := by
      induction k with
      | zero => simpa using hCm
      | succ t ih =>
        have iht := ih (by omega)
        have hct := hcol_hi (m + t + 2) (by omega) (by omega) (by omega)
        have hrt := hrow_hi (m + t + 1) (by omega) (by omega)
        rw [show m + t + 2 - 1 = m + t + 1 by omega, show m + t + 2 - 2 = m + t by omega] at hct
        rw [show m + (t + 1) = m + t + 1 by omega]
        linear_combination hrt - hct + hA_eq (m + t + 2) (by omega) (by omega) -
          hA_eq (m + t + 1) (by omega) (by omega) + iht
    have := hband (j - m) (by omega)
    rwa [show m + (j - m) = j by omega] at this
  have hB_hi (j : ℕ) (h1 : m + 1 ≤ j) (h2 : j ≤ 2 * m - 4) : B j = 2 * α := by
    linear_combination hrow_hi j (by omega) (by omega) - hA_eq j (by omega) (by omega) -
      hC_hi j (by omega) h2
  have hB2m3_eq (hm4 : 4 ≤ m) : B (2 * m - 3) = α := by
    linear_combination hrow_hi (2 * m - 3) (by omega) (by omega) -
      hA_eq (2 * m - 3) (by omega) (by omega) - hC2m3
  have hvan_nat (i j : ℕ) (hi : i < 2 * m) (hj : j < 2 * m)
      (hcol_s : i + j = s.val ∨ i + j = 2 * m + s.val) :
      w (eIdx m hm i, eIdx m hm j) = 0 := by
    apply hvan (eIdx m hm i, eIdx m hm j)
    rw [← ZMod.natCast_zmod_val s, zmod_add_eq_even hm _ _ s.val s.val_lt, eIdx_lt hm hi, eIdx_lt hm hj]
    exact hcol_s
  have hαβ : α = 0 ∧ β = 0 := by
    let sv : ℕ := s.val
    have hsv_lt : sv < 2 * m := s.val_lt
    rcases Nat.even_or_odd sv with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hβ : β = 0 := by
        have h1 : A (t + m) = 0 := hvan_nat (t + m) (t + m) (by omega) (by omega) (by omega)
        linear_combination h1 - hA_eq (t + m) (by omega) (by omega)
      refine ⟨?_, hβ⟩
      by_cases htm : t = m - 1
      · exact hvan_nat 0 (2 * m - 2) (by omega) (by omega) (by omega)
      · have hC0 : C (t + m - 1) = 0 := by
          have h1 := hvan_nat (t + m - 1) (t + m + 1) (by omega) (by omega) (by omega)
          have e : eIdx m hm (t + m - 1 + 2) = eIdx m hm (t + m + 1) := congrArg (eIdx m hm) (by omega)
          simpa only [C, eC, e] using h1
        by_cases ht0 : t = 0
        · rw [ht0, show 0 + m - 1 = m - 1 by omega] at hC0
          linear_combination -hC0 + hCm1
        · by_cases htm2 : t = m - 2
          · rw [htm2, show m - 2 + m - 1 = 2 * m - 3 by omega] at hC0
            linear_combination -hC0 + hC2m3 - hβ
          · linear_combination (-hC0 + hC_hi (t + m - 1) (by omega) (by omega) - hβ) / 2
    · have hD0 : D (t + 1) = 0 := by
        have h1 := hvan_nat (t + 1) t (by omega) (by omega) (by omega)
        have e : eIdx m hm (t + 1 - 1) = eIdx m hm t := congrArg (eIdx m hm) (by omega)
        simpa only [D, eD, e] using h1
      have hB_van (i : ℕ) (hi : i < 2 * m)
          (hsum : i + (eIdx m hm (i + 1)).val = sv ∨ i + (eIdx m hm (i + 1)).val = 2 * m + sv) :
          B i = 0 := by
        have h1 := hvan_nat i (eIdx m hm (i + 1)).val hi (eIdx m hm (i + 1)).isLt hsum
        have e : eIdx m hm (eIdx m hm (i + 1)).val = eIdx m hm (i + 1) := by ext; simp [eIdx]
        simpa only [B, eB, e] using h1
      have hα : α = 0 := by
        by_cases ht0 : t = 0
        · have hB0 : B 0 = 0 := hB_van 0 (by omega) (by rw [eIdx_lt hm (by omega)]; omega)
          have he1 := heven_col 1 (by omega)
          rw [show 1 + 2 * m - 1 = 0 + 2 * m by omega, eC_per,
            show 1 + m - 1 = m by omega, show 1 + m = m + 1 by omega] at he1
          have ha1 := hA_eq (m + 1) (by omega) (by omega)
          by_cases hm3 : m = 3
          · subst hm3
            have hC0 : C 0 = α := by linear_combination he1 - hC2m3 - ha1
            linear_combination (hrow0 - hB0 - hC0) / 2
          · have hC0 : C 0 = 2 * α := by
              linear_combination he1 - hC_hi m (by omega) (by omega) - ha1
            linear_combination (hrow0 - hB0 - hC0) / 3
        · by_cases htm1 : t = m - 1
          · have hBm := hB_van (2 * m - 1) (by omega) (by rw [eIdx_sub hm (by omega) (by omega)]; omega)
            linear_combination -hBm + hB2m1
          · by_cases htm2 : t = m - 2
            · have hBm := hB_van (2 * m - 2) (by omega) (by rw [eIdx_lt hm (by omega)]; omega)
              linear_combination hBm - hB2m2
            · by_cases htm3 : t = m - 3
              · have hBm := hB_van (2 * m - 3) (by omega) (by rw [eIdx_lt hm (by omega)]; omega)
                linear_combination hBm - hB2m3_eq (by omega)
              · have hBm := hB_van (t + m) (by omega) (by rw [eIdx_lt hm (by omega)]; omega)
                linear_combination (hBm - hB_hi (t + m) (by omega) (by omega)) / 2
      refine ⟨hα, ?_⟩
      by_cases htm1 : t + 1 ≤ m - 2
      · linear_combination hD0 - hD_lo (t + 1) (by omega) htm1 - 2 * hα
      · by_cases htm2 : t + 1 = m - 1
        · rw [htm2] at hD0; linear_combination hD0 - hDm1 - hα
        · have htm3 : t + 1 = m := by omega
          rw [htm3] at hD0; linear_combination hD0 - hDm - hα
  obtain ⟨hα, hβ⟩ := hαβ
  have hA0 (i : ℕ) (h1 : m ≤ i) (h2 : i ≤ 2 * m - 1) : A i = 0 := by
    linear_combination hA_eq i h1 h2 + hβ
  have hD0 (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ m) : D i = 0 := by
    by_cases hle : i ≤ m - 2
    · linear_combination hD_lo i h1 hle + 2 * hα + hβ
    · by_cases hm1 : i = m - 1
      · rw [hm1]; linear_combination hDm1 + hα + hβ
      · rw [show i = m by omega]; linear_combination hDm + hα + hβ
  have hC_upper (j : ℕ) (h1 : m - 1 ≤ j) (h2 : j ≤ 2 * m - 1) : C j = 0 := by
    by_cases hj1 : j = m - 1
    · rw [hj1]; linear_combination hCm1 - hα
    · by_cases hj2 : j = 2 * m - 1
      · rw [hj2]; linear_combination hC2m1 + hα - hβ
      · by_cases hj3 : j = 2 * m - 2
        · rw [hj3]; linear_combination hC2m2 - hα - hβ
        · by_cases hj4 : j = 2 * m - 3
          · rw [hj4]; linear_combination hC2m3 - hα - hβ
          · linear_combination hC_hi j (by omega) (by omega) - 2 * hα - hβ
  have hC0 (i : ℕ) (hi : i ≤ 2 * m - 1) : C i = 0 := by
    by_cases hge : m - 1 ≤ i
    · exact hC_upper i hge hi
    · by_cases hm2 : i = m - 2
      · rw [hm2]; exact hC_miss
      · have he := heven_col (i + 1) (by omega)
        rw [show i + 1 + 2 * m - 1 = i + 2 * m by omega, eC_per,
          show i + 1 + m - 1 = i + m by omega, show i + 1 + m = i + m + 1 by omega] at he
        linear_combination he - hC_upper (i + m) (by omega) (by omega) -
          hA0 (i + m + 1) (by omega) (by omega)
  have hB0 (i : ℕ) (hi : i ≤ 2 * m - 1) : B i = 0 := by
    by_cases h0 : i = 0
    · rw [h0]; linear_combination hrow0 - hC0 0 (by omega) - hα
    · by_cases hmid : i ≤ m - 1
      · by_cases hm2 : i = m - 2
        · rw [hm2]; linear_combination hrow_m2 - hD0 (m - 2) (by omega) (by omega)
        · linear_combination hrow_mid i (by omega) hmid hm2 -
            hD0 i (by omega) (by omega) - hC0 i hi
      · by_cases hm0 : i = m
        · rw [hm0]
          linear_combination hrow_m - hA0 m (by omega) (by omega) -
            hD0 m (by omega) (by omega) - hC0 m (by omega)
        · linear_combination hrow_hi i (by omega) hi - hA0 i (by omega) hi - hC0 i hi
  funext ⟨i, j⟩
  rw [Pi.zero_apply]
  by_cases he : edgeEven m (i, j)
  · dsimp only [edgeEven] at he
    rcases he with hB | ⟨_, hC⟩ | ⟨h1, h2, hD⟩ | ⟨h1, hA⟩ | ⟨h1, h2⟩
    · have := hB0 i.val (by omega)
      have e1 : eIdx m hm i.val = i := Fin.ext (eIdx_lt hm i.isLt)
      have e2 : eIdx m hm (i.val + 1) = j := Fin.ext (by
        rcases hB with h | ⟨h1, h2⟩
        · rw [eIdx_lt hm (by omega), h]
        · rw [eIdx_sub hm (by omega) (by omega)]; omega)
      simpa only [B, eB, e1, e2] using this
    · have := hC0 i.val (by omega)
      have e1 : eIdx m hm i.val = i := Fin.ext (eIdx_lt hm i.isLt)
      have e2 : eIdx m hm (i.val + 2) = j := Fin.ext (by
        rcases hC with h | h
        · rw [eIdx_lt hm (by omega), h]
        · rw [eIdx_sub hm (by omega) (by omega)]; omega)
      simpa only [C, eC, e1, e2] using this
    · have := hD0 i.val h1 h2
      have e1 : eIdx m hm i.val = i := Fin.ext (eIdx_lt hm i.isLt)
      have e2 : eIdx m hm (i.val - 1) = j := Fin.ext (by rw [eIdx_lt hm (by omega)]; omega)
      simpa only [D, eD, e1, e2] using this
    · have := hA0 i.val h1 (by omega)
      have e1 : eIdx m hm i.val = i := Fin.ext (eIdx_lt hm i.isLt)
      have e2 : i = j := Fin.ext hA.symm
      simpa only [A, eA, e1, ← e2] using this
    · have e1 : eIdx m hm 0 = i := Fin.ext (by rw [eIdx_lt hm (by omega)]; omega)
      have e2 : eIdx m hm (2 * m - 2) = j := Fin.ext (by rw [eIdx_lt hm (by omega)]; omega)
      simpa only [α, eEx, e1, e2] using hα
  · exact hoff (i, j) he

end OMA.SquareMarkedH1

theorem solution :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro a ha
  rcases Nat.even_or_odd a with ⟨m, hm⟩ | hodd
  · have hm2 : a = 2 * m := by omega
    subst hm2
    by_cases h2 : m = 2
    · subst h2
      exact OMA.SquareMarkedH1.case_four
    · exact OMA.SquareMarkedH1.case_even m (by omega)
  · exact OMA.SquareMarkedH1.case_odd a ha hodd
end ChildH1

namespace ChildH2
/-!
# Marked bilinear normals for the two-column-gap family `a x (a + 2)`

We prove `OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2`
via `CriticalLastSlice.TwoPlanes.bipartite_character_batch` with `k = a + 1` cyclic marks and
`3 * (a + 1)` graph edges:
- For even `a = 2 * m >= 4` (`k = 2 * m + 1` odd): take the 3-diagonal odd cyclic graph on
  `Fin (2 * m) x Fin (2 * m + 1)` plus 3 edges `(m, k)`, `(m + 1, k)`, `(0, 2 * m - 1)` with
  column label `b(k) = m`. Any balanced flow is a combination of two explicit flows modulo the
  odd cyclic 3-diagonal kernel (killed by `CyclicFlow.fiber_sums_iff_constants`).
- For odd `a = 2 * m - 1 >= 5` (`k = 2 * m` even): delete row `m - 2` from the 6m-edge even
  square graph and add 2 edges in column `k`. Finite cases `a = 4, 5, 7` use kernel-decided
  integer basis checks; general `m >= 5` uses two explicit flows (differing from the even square
  basis by 20 point masses) and the even-square uniqueness lemma.
-/

namespace OMA.TwoColGapH2

open Finset CriticalLastSlice CriticalLastSlice.TwoPlanes

private def finEquivZMod (a : ℕ) [NeZero a] : Fin a ≃ ZMod a where
  toFun i := (i.val : ZMod a)
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv z := ZMod.natCast_zmod_val z

private theorem from_character_fiber_H2 (a : ℕ) (ha : 4 ≤ a)
    (edge : Fin a × Fin (a + 2) → Prop) [DecidablePred edge]
    (afn : Fin a → ZMod (a + 1)) (bfn : Fin (a + 2) → ZMod (a + 1))
    (hcard : (Finset.univ.filter edge).card = 3 * (a + 1))
    (hfiber : ∀ (s : ZMod (a + 1)) (w : Fin a × Fin (a + 2) → ℂ),
      (∀ ij, ¬edge ij → w ij = 0) →
      (∀ i, ∑ j, w (i, j) = 0) →
      (∀ j, ∑ i, w (i, j) = 0) →
      (∀ c : ZMod (a + 1), (∑ ij : Fin a × Fin (a + 2),
        if afn ij.1 + bfn ij.2 = c then w ij else 0) = 0) →
      (∀ ij, afn ij.1 + bfn ij.2 = s → w ij = 0) → w = 0) :
    let r := (a - 1) * (a + 1) - 1
    ∃ mark : Fin (a + 1) ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin (a + 2) → ℂ,
      ∀ F : Fin (a + 1) → Fin a × Fin (a + 2) → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin (a + 2), (x s ij.1 * y s ij.2) * F t ij = 0) →
        (∀ t i, ∑ j, y (mark t) j * F t (i, j) = 0) →
        (∀ t j, ∑ i, x (mark t) i * F t (i, j) = 0) → (∑ t, F t) = 0 → F = 0 := by
  classical
  let _ : NeZero (a + 1) := ⟨by omega⟩
  let r := (a - 1) * (a + 1) - 1
  let P := {ij : Fin a × Fin (a + 2) // ¬edge ij} ⊕ ZMod (a + 1)
  have hnonedge : Fintype.card {ij : Fin a × Fin (a + 2) // ¬edge ij} = a * (a + 2) - 3 * (a + 1) := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hs : Fintype.card {ij : Fin a × Fin (a + 2) // edge ij} = 3 * (a + 1) := by
      rw [Fintype.card_subtype]; convert hcard
    rw [hs]
  have hPcard : Fintype.card P = r := by
    rw [Fintype.card_sum, hnonedge, ZMod.card]
    have hmul : a * (a + 2) = (a - 1) * (a + 1) + 2 * a + 1 := by
      zify [show 1 ≤ a by omega]; ring
    have hge : 3 * (a + 1) ≤ a * (a + 2) := by nlinarith
    dsimp [r]; omega
  let ep : P ≃ Fin r := (Fintype.equivFin P).trans (finCongr hPcard)
  let eqv : Fin (a + 1) ≃ ZMod (a + 1) := finEquivZMod (a + 1)
  let mark : Fin (a + 1) ↪ Fin r := (eqv.toEmbedding.trans Function.Embedding.inr).trans ep.toEmbedding
  let X : P → Fin a → ℂ :=
    Sum.elim (fun p i => if i = p.val.1 then 1 else 0) (fun t i => ZMod.stdAddChar (t * afn i))
  let Y : P → Fin (a + 2) → ℂ :=
    Sum.elim (fun p j => if j = p.val.2 then 1 else 0) (fun t j => ZMod.stdAddChar (t * bfn j))
  let x : Fin r → Fin a → ℂ := fun s i => X (ep.symm s) i
  let y : Fin r → Fin (a + 2) → ℂ := fun s j => Y (ep.symm s) j
  refine ⟨mark, x, y, ?_⟩
  intro F prods rows cols total
  let G : ZMod (a + 1) → Fin a × Fin (a + 2) → ℂ := fun t ij => F (eqv.symm t) ij
  have hG : G = 0 := by
    apply bipartite_character_batch edge afn bfn hfiber G
    · intro t s
      simpa only [G, x, y, Equiv.symm_apply_apply] using prods (eqv.symm t) (ep s)
    · intro t i
      have h := rows (eqv.symm t) i
      simpa only [G, y, mark, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
        Function.Embedding.inr_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using h
    · intro t j
      have h := cols (eqv.symm t) j
      simpa only [G, x, mark, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
        Function.Embedding.inr_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using h
    · intro ij
      have h := congrFun total ij
      simp only [Finset.sum_apply, Pi.zero_apply] at h
      dsimp only [G]
      rw [eqv.symm.sum_comp (fun t => F t ij)]
      exact h
  funext t ij
  have ht := congrFun (congrFun hG (eqv t)) ij
  simpa only [G, Equiv.symm_apply_apply, Pi.zero_apply] using ht

private lemma mod_eq_sub_of_lt {n x : ℕ} (h1 : n ≤ x) (h2 : x < 2 * n) : x % n = x - n := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

private lemma mod_eq_iff_two {n x c : ℕ} (hx : x < 2 * n) (hc : c < n) :
    x % n = c ↔ x = c ∨ x = n + c := by
  by_cases h : x < n
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [mod_eq_sub_of_lt (by omega) hx]; omega

private lemma sum_eq_two {I : Type*} [Fintype I] [DecidableEq I] (f : I → ℂ)
    (a b : I) (hab : a ≠ b) (hoff : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x, f x = f a + f b := by
  have hsub : ∀ x ∈ Finset.univ, x ∉ ({a, b} : Finset I) → f x = 0 := by
    intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hoff x hx.1 hx.2
  rw [← Finset.sum_subset (Finset.subset_univ {a, b}) hsub]
  simp [Finset.sum_insert, hab]

private lemma sum_eq_three {I : Type*} [Fintype I] [DecidableEq I] (f : I → ℂ)
    (a b c : I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hoff : ∀ x, x ≠ a → x ≠ b → x ≠ c → f x = 0) :
    ∑ x, f x = f a + f b + f c := by
  have hsub : ∀ x ∈ Finset.univ, x ∉ ({a, b, c} : Finset I) → f x = 0 := by
    intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hoff x hx.1 hx.2.1 hx.2.2
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, c}) hsub]
  simp [Finset.sum_insert, hab, hac, hbc, add_assoc]

private lemma sum_eq_four {I : Type*} [Fintype I] [DecidableEq I] (f : I → ℂ)
    (a b c d : I) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hoff : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → f x = 0) :
    ∑ x, f x = f a + f b + f c + f d := by
  have hsub : ∀ x ∈ Finset.univ, x ∉ ({a, b, c, d} : Finset I) → f x = 0 := by
    intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hoff x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, c, d}) hsub]
  simp [Finset.sum_insert, hab, hac, had, hbc, hbd, hcd, add_assoc]

-- Odd 3-diagonal uniqueness when row (2*m) is zero
private lemma odd_tri_zero_of_last_row {m : ℕ} (hm : 2 ≤ m)
    (w : ZMod (2 * m + 1) × ZMod (2 * m + 1) → ℂ)
    (hoff : ∀ ij, ¬(ij.2 = ij.1 ∨ ij.2 = ij.1 + 1 ∨ ij.2 = ij.1 + 2) → w ij = 0)
    (hrow : ∀ i, ∑ j, w (i, j) = 0)
    (hcol : ∀ j, ∑ i, w (i, j) = 0)
    (hcolor : ∀ c : ZMod (2 * m + 1),
      (∑ ij : ZMod (2 * m + 1) × ZMod (2 * m + 1), if ij.1 + ij.2 = c then w ij else 0) = 0)
    (hlast : ∀ j, w ((2 * m : ZMod (2 * m + 1)), j) = 0) : w = 0 := by
  classical
  let k := 2 * m + 1
  have hodd : Odd k := ⟨m, rfl⟩
  let h : ZMod k := (2 : ZMod k)⁻¹
  have half : h + h = 1 := CyclicFlow.inverse_two_add_self hodd
  let A (i : ZMod k) := w (i, i)
  let B (i : ZMod k) := w (i, i + 1)
  let C (i : ZMod k) := w (i, i + 2)
  have small (d : ℕ) (pos : 0 < d) (lt : d < k) : (d : ZMod k) ≠ 0 := by
    intro z
    exact (Nat.not_le_of_lt lt) (Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff d k).mp z))
  have nz1 : (1 : ZMod k) ≠ 0 := by simpa using small 1 (by decide) (by omega)
  have nz2 : (2 : ZMod k) ≠ 0 := by simpa using small 2 (by decide) (by omega)
  have e01 (i : ZMod k) : i ≠ i + 1 := fun eq => nz1 (by linear_combination -eq)
  have e02 (i : ZMod k) : i ≠ i + 2 := fun eq => nz2 (by linear_combination -eq)
  have e12 (i : ZMod k) : i + 1 ≠ i + 2 := fun eq => nz1 (by linear_combination -eq)
  have split (i j : ZMod k) : w (i, j) =
      (if i = j then A i else 0) + (if i + 1 = j then B i else 0) + (if i + 2 = j then C i else 0) := by
    by_cases v : i = j
    · subst j; simp [A, (e01 i).symm, (e02 i).symm]
    by_cases u : i + 1 = j
    · subst j; rw [if_neg (e01 i), if_pos rfl, if_neg (e12 i).symm, zero_add, add_zero]
    by_cases q : i + 2 = j
    · subst j; simp [C, e02, e12]
    · simp [v, u, q, hoff (i, j) (by simp [Ne.symm v, Ne.symm u, Ne.symm q])]
  have left' (i : ZMod k) : A i + B i + C i = 0 := by
    have eq := sum_eq_three (fun j => w (i, j)) i (i + 1) (i + 2) (e01 i) (e02 i) (e12 i)
      (fun j h0 h1 h2 => hoff (i, j) (by simp [h0, h1, h2]))
    exact eq.symm.trans (hrow i)
  have right' (j : ZMod k) : (∑ i : ZMod k, ((if i = j then A i else 0) +
      (if i + 1 = j then B i else 0) + (if i + 2 = j then C i else 0))) = 0 :=
    (Finset.sum_congr rfl fun i _ => (split i j).symm).trans (hcol j)
  have color' (z : ZMod k) : (∑ i : ZMod k, ((if i + i = z then A i else 0) +
      (if i + (i + 1) = z then B i else 0) + (if i + (i + 2) = z then C i else 0))) = 0 := by
    have each (i : ZMod k) : (∑ j : ZMod k, if i + j = z then w (i, j) else 0) =
        (if i + i = z then A i else 0) + (if i + (i + 1) = z then B i else 0) +
          (if i + (i + 2) = z then C i else 0) := by
      apply sum_eq_three (fun j => if i + j = z then w (i, j) else 0) i (i + 1) (i + 2)
        (e01 i) (e02 i) (e12 i)
      intro j h0 h1 h2; simp [hoff (i, j) (by simp [h0, h1, h2])]
    have hz := hcolor z
    rw [Fintype.sum_prod_type] at hz
    exact (Finset.sum_congr rfl fun i _ => (each i).symm).trans hz
  have constants := (CyclicFlow.fiber_sums_iff_constants h half A B C).mp ⟨left', right', color'⟩
  let r0 : ZMod k := (2 * m : ZMod k)
  have a0 : A 0 = 0 := (constants.1 r0).1.symm.trans (hlast r0)
  have b0 : B 0 = 0 := (constants.1 r0).2.1.symm.trans (hlast (r0 + 1))
  have c0 : C 0 = 0 := (constants.1 r0).2.2.symm.trans (hlast (r0 + 2))
  funext ij
  rw [split ij.1 ij.2, (constants.1 ij.1).1, (constants.1 ij.1).2.1, (constants.1 ij.1).2.2, a0, b0, c0]
  simp

-- =========================================================================
-- Section 1: Even a = 2 * m >= 4 (k = 2 * m + 1 odd)
-- =========================================================================

private def edgeEvenH2 (m : ℕ) (ij : Fin (2 * m) × Fin (2 * m + 2)) : Prop :=
  (ij.2.val < 2 * m + 1 ∧
    (ij.2.val = ij.1.val ∨ ij.2.val = ij.1.val + 1 ∨
     ij.2.val = ij.1.val + 2 ∨ ij.1.val + 2 = (2 * m + 1) + ij.2.val)) ∨
  (ij.1.val = m ∧ ij.2.val = 2 * m + 1) ∨
  (ij.1.val = m + 1 ∧ ij.2.val = 2 * m + 1) ∨
  (ij.1.val = 0 ∧ ij.2.val = 2 * m - 1)

private instance (m : ℕ) : DecidablePred (edgeEvenH2 m) :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

private def afnEvenH2 (m : ℕ) (i : Fin (2 * m)) : ZMod (2 * m + 1) := (i.val : ZMod (2 * m + 1))

private def bfnEvenH2 (m : ℕ) (j : Fin (2 * m + 2)) : ZMod (2 * m + 1) :=
  if j.val < 2 * m + 1 then (j.val : ZMod (2 * m + 1)) else (m : ZMod (2 * m + 1))

private lemma edgeEvenH2_card (m : ℕ) (hm : 2 ≤ m) :
    (Finset.univ.filter (edgeEvenH2 m)).card = 3 * (2 * m + 1) := by
  classical
  let s0 : Finset (Fin (2 * m) × Fin (2 * m + 2)) :=
    Finset.univ.image (fun i : Fin (2 * m) => (i, ⟨i.val, by omega⟩))
  let s1 : Finset (Fin (2 * m) × Fin (2 * m + 2)) :=
    Finset.univ.image (fun i : Fin (2 * m) => (i, ⟨i.val + 1, by omega⟩))
  let s2 : Finset (Fin (2 * m) × Fin (2 * m + 2)) :=
    Finset.univ.image (fun i : Fin (2 * m) => (i, ⟨(i.val + 2) % (2 * m + 1), by
      have := Nat.mod_lt (i.val + 2) (show 0 < 2 * m + 1 by omega); omega⟩))
  let sE : Finset (Fin (2 * m) × Fin (2 * m + 2)) :=
    {(⟨m, by omega⟩, ⟨2 * m + 1, by omega⟩),
     (⟨m + 1, by omega⟩, ⟨2 * m + 1, by omega⟩),
     (⟨0, by omega⟩, ⟨2 * m - 1, by omega⟩)}
  have h0 (i : Fin (2 * m)) (j : Fin (2 * m + 2)) : (i, j) ∈ s0 ↔ j.val = i.val := by
    simp only [s0, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨i', hi', h⟩; omega
    · intro h; exact ⟨i, rfl, h.symm⟩
  have h1 (i : Fin (2 * m)) (j : Fin (2 * m + 2)) : (i, j) ∈ s1 ↔ j.val = i.val + 1 := by
    simp only [s1, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨i', hi', h⟩; omega
    · intro h; exact ⟨i, rfl, h.symm⟩
  have h2 (i : Fin (2 * m)) (j : Fin (2 * m + 2)) :
      (i, j) ∈ s2 ↔ j.val < 2 * m + 1 ∧ (j.val = i.val + 2 ∨ i.val + 2 = (2 * m + 1) + j.val) := by
    simp only [s2, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨i', hi', h⟩
      have hlt : j.val < 2 * m + 1 := by rw [← h]; exact Nat.mod_lt _ (by omega)
      have hm2 := (mod_eq_iff_two (n := 2 * m + 1) (x := i'.val + 2) (c := j.val) (by omega) hlt).mp h
      exact ⟨hlt, by omega⟩
    · rintro ⟨hlt, h⟩
      refine ⟨i, rfl, ?_⟩
      exact (mod_eq_iff_two (n := 2 * m + 1) (x := i.val + 2) (c := j.val) (by omega) hlt).mpr (by omega)
  have hE (i : Fin (2 * m)) (j : Fin (2 * m + 2)) :
      (i, j) ∈ sE ↔ (i.val = m ∧ j.val = 2 * m + 1) ∨
        (i.val = m + 1 ∧ j.val = 2 * m + 1) ∨ (i.val = 0 ∧ j.val = 2 * m - 1) := by
    simp only [sE, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
  have hunion : Finset.univ.filter (edgeEvenH2 m) = s0 ∪ s1 ∪ s2 ∪ sE := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeEvenH2, Finset.mem_union,
      h0, h1, h2, hE]
    constructor
    · rintro (⟨hlt, h | h | h | h⟩ | h | h | h)
      · left; left; left; exact h
      · left; left; right; exact h
      · left; right; exact ⟨hlt, Or.inl h⟩
      · left; right; exact ⟨hlt, Or.inr h⟩
      · right; exact Or.inl h
      · right; exact Or.inr (Or.inl h)
      · right; exact Or.inr (Or.inr h)
    · rintro (((h | h) | ⟨hlt, h⟩) | h)
      · left; exact ⟨by omega, Or.inl h⟩
      · left; exact ⟨by omega, Or.inr (Or.inl h)⟩
      · left; exact ⟨hlt, Or.inr (Or.inr h)⟩
      · exact Or.inr h
  have d01 : Disjoint s0 s1 := Finset.disjoint_left.mpr fun ⟨i, j⟩ ha hb => by
    rw [h0] at ha; rw [h1] at hb; omega
  have d012 : Disjoint (s0 ∪ s1) s2 := Finset.disjoint_left.mpr fun ⟨i, j⟩ ha hb => by
    rw [h2] at hb
    rcases Finset.mem_union.mp ha with h | h
    · rw [h0] at h; omega
    · rw [h1] at h; omega
  have d012E : Disjoint (s0 ∪ s1 ∪ s2) sE := Finset.disjoint_left.mpr fun ⟨i, j⟩ ha hb => by
    rw [hE] at hb
    rcases Finset.mem_union.mp ha with h01 | h
    · rcases Finset.mem_union.mp h01 with h | h
      · rw [h0] at h; omega
      · rw [h1] at h; omega
    · rw [h2] at h; omega
  have c0 : s0.card = 2 * m := by
    rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]; simp
  have c1 : s1.card = 2 * m := by
    rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]; simp
  have c2 : s2.card = 2 * m := by
    rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]; simp
  have cE : sE.card = 3 := by
    simp only [sE]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Prod.mk.injEq, Fin.ext_iff]
    · simp [Prod.mk.injEq, Fin.ext_iff]; omega
  rw [hunion, Finset.card_union_of_disjoint d012E, Finset.card_union_of_disjoint d012,
    Finset.card_union_of_disjoint d01, c0, c1, c2, cE]
  omega

-- Extend a balanced flow on edgeEvenH2 with zero extra edges to ZMod (2*m+1)^2 and show it is 0
private lemma evenH2_zero_of_extras {m : ℕ} (hm : 2 ≤ m)
    (w : Fin (2 * m) × Fin (2 * m + 2) → ℂ)
    (hoff : ∀ ij, ¬edgeEvenH2 m ij → w ij = 0)
    (hrow : ∀ i, ∑ j, w (i, j) = 0)
    (hcol : ∀ j, ∑ i, w (i, j) = 0)
    (hcolor : ∀ c : ZMod (2 * m + 1), (∑ ij : Fin (2 * m) × Fin (2 * m + 2),
      if afnEvenH2 m ij.1 + bfnEvenH2 m ij.2 = c then w ij else 0) = 0)
    (he1 : w (⟨0, by omega⟩, ⟨2 * m - 1, by omega⟩) = 0)
    (he2 : w (⟨m, by omega⟩, ⟨2 * m + 1, by omega⟩) = 0) : w = 0 := by
  classical
  let k := 2 * m + 1
  have he3 : w (⟨m + 1, by omega⟩, ⟨2 * m + 1, by omega⟩) = 0 := by
    have h := hcol ⟨2 * m + 1, by omega⟩
    have hs := sum_eq_two (fun i => w (i, ⟨2 * m + 1, by omega⟩))
      ⟨m, by omega⟩ ⟨m + 1, by omega⟩ (by simp [Fin.ext_iff])
      (fun i ha hb => hoff (i, ⟨2 * m + 1, by omega⟩) (by
        have h1 : i.val ≠ m := fun e => ha (Fin.ext e)
        have h2 : i.val ≠ m + 1 := fun e => hb (Fin.ext e)
        dsimp only [edgeEvenH2]; omega))
    rw [hs, he2, zero_add] at h; exact h
  have hcolk (i : Fin (2 * m)) : w (i, ⟨2 * m + 1, by omega⟩) = 0 := by
    by_cases h1 : i.val = m
    · convert he2 using 1; exact congrArg w (Prod.ext (Fin.ext h1) rfl)
    by_cases h2 : i.val = m + 1
    · convert he3 using 1; exact congrArg w (Prod.ext (Fin.ext h2) rfl)
    exact hoff (i, ⟨2 * m + 1, by omega⟩) (by dsimp only [edgeEvenH2]; omega)
  let wZ : ZMod k × ZMod k → ℂ := fun p =>
    if h : p.1.val < 2 * m then w (⟨p.1.val, h⟩, ⟨p.2.val, by have := p.2.val_lt; omega⟩) else 0
  have htri_iff (i j : ZMod k) (hi : i.val < 2 * m) :
      (j = i ∨ j = i + 1 ∨ j = i + 2) ↔
      (j.val = i.val ∨ j.val = i.val + 1 ∨ j.val = i.val + 2 ∨ i.val + 2 = k + j.val) := by
    have hjlt := j.val_lt
    have eq0 : j = i ↔ j.val = i.val := ⟨congrArg ZMod.val, fun h => by
      rw [← ZMod.natCast_zmod_val j, ← ZMod.natCast_zmod_val i, h]⟩
    have eq1 : j = i + 1 ↔ j.val = i.val + 1 := by
      constructor
      · intro h
        have h1v : (1 : ZMod k).val = 1 := by
          simpa using ZMod.val_natCast_of_lt (show 1 < k by omega)
        have hv : (i + 1).val = (i.val + 1) % k := by rw [ZMod.val_add, h1v]
        rw [h, hv, Nat.mod_eq_of_lt (by omega)]
      · intro h
        rw [← ZMod.natCast_zmod_val j, ← ZMod.natCast_zmod_val i, h, Nat.cast_add, Nat.cast_one]
    have eq2 : j = i + 2 ↔ (j.val = i.val + 2 ∨ i.val + 2 = k + j.val) := by
      constructor
      · intro h
        have h2v : (2 : ZMod k).val = 2 := by
          simpa using ZMod.val_natCast_of_lt (show 2 < k by omega)
        have hv : (i + 2).val = (i.val + 2) % k := by rw [ZMod.val_add, h2v]
        have hmod : (i.val + 2) % k = j.val := by rw [← hv, ← h]
        have hm2 := (mod_eq_iff_two (n := k) (x := i.val + 2) (c := j.val) (by omega) hjlt).mp hmod
        omega
      · intro h
        have hmod : (i.val + 2) % k = j.val :=
          (mod_eq_iff_two (n := k) (x := i.val + 2) (c := j.val) (by omega) hjlt).mpr (by omega)
        rw [← ZMod.natCast_zmod_val j, ← ZMod.natCast_zmod_val i, ← hmod,
          ZMod.natCast_mod, Nat.cast_add, Nat.cast_ofNat]
    rw [eq0, eq1, eq2]
  have hwZ : wZ = 0 := by
    apply odd_tri_zero_of_last_row hm wZ
    · intro ⟨i, j⟩ hnot
      dsimp only [wZ]
      split_ifs with hi
      · by_cases h0 : i.val = 0 ∧ j.val = 2 * m - 1
        · convert he1 using 1; exact congrArg w (Prod.ext (Fin.ext h0.1) (Fin.ext h0.2))
        · apply hoff
          rw [htri_iff i j hi] at hnot
          have hjlt := j.val_lt
          dsimp only [edgeEvenH2]; omega
      · rfl
    · intro i
      dsimp only [wZ]
      split_ifs with hi
      · have h := hrow ⟨i.val, hi⟩
        rw [Fin.sum_univ_castSucc] at h
        have hlast0 : w (⟨i.val, hi⟩, Fin.last (2 * m + 1)) = 0 := hcolk ⟨i.val, hi⟩
        rw [hlast0, add_zero] at h
        rw [← (finEquivZMod k).sum_comp]
        convert h using 2 with j
        have hv : ((finEquivZMod k) j).val = j.val := ZMod.val_natCast_of_lt j.isLt
        exact congrArg w (Prod.ext rfl (Fin.ext hv))
      · simp
    · intro j
      have h := hcol ⟨j.val, by have := j.val_lt; omega⟩
      have hsum : ∑ i : ZMod k, wZ (i, j) = ∑ i : Fin (2 * m), w (i, ⟨j.val, by have := j.val_lt; omega⟩) := by
        rw [← (finEquivZMod k).sum_comp, Fin.sum_univ_castSucc]
        have hlast0 : wZ ((finEquivZMod k) (Fin.last (2 * m)), j) = 0 := by
          dsimp only [wZ]
          have hv : ((finEquivZMod k) (Fin.last (2 * m))).val = 2 * m :=
            ZMod.val_natCast_of_lt (show 2 * m < k by omega)
          simp [hv]
        rw [hlast0, add_zero]
        apply Finset.sum_congr rfl
        intro i _
        have hv : ((finEquivZMod k) i.castSucc).val = i.val :=
          ZMod.val_natCast_of_lt (show i.val < k by omega)
        dsimp only [wZ]
        rw [dif_pos (by omega)]
        exact congrArg w (Prod.ext (Fin.ext hv) rfl)
      rw [hsum]; exact h
    · intro c
      have h := hcolor c
      rw [Fintype.sum_prod_type] at h ⊢
      have hsum : ∑ x : ZMod k, ∑ y : ZMod k, (if x + y = c then wZ (x, y) else 0) =
          ∑ x : Fin (2 * m), ∑ y : Fin (2 * m + 2), (if afnEvenH2 m x + bfnEvenH2 m y = c then w (x, y) else 0) := by
        rw [← (finEquivZMod k).sum_comp, Fin.sum_univ_castSucc]
        have hlast0 : ∑ y : ZMod k, (if (finEquivZMod k) (Fin.last (2 * m)) + y = c then
            wZ ((finEquivZMod k) (Fin.last (2 * m)), y) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro y _
          dsimp only [wZ]
          have hv : ((finEquivZMod k) (Fin.last (2 * m))).val = 2 * m :=
            ZMod.val_natCast_of_lt (show 2 * m < k by omega)
          simp [hv]
        rw [hlast0, add_zero]
        apply Finset.sum_congr rfl; intro i _
        rw [Fin.sum_univ_castSucc]
        have hylast : (if afnEvenH2 m i + bfnEvenH2 m (Fin.last (2 * m + 1)) = c then
            w (i, Fin.last (2 * m + 1)) else 0) = 0 := by
          have h0 : w (i, Fin.last (2 * m + 1)) = 0 := hcolk i
          simp [h0]
        rw [hylast, add_zero, ← (finEquivZMod k).sum_comp]
        apply Finset.sum_congr rfl; intro j _
        have hxi : ((finEquivZMod k) i.castSucc).val = i.val :=
          ZMod.val_natCast_of_lt (show i.val < k by omega)
        have hxj : ((finEquivZMod k) j).val = j.val :=
          ZMod.val_natCast_of_lt (show j.val < k by omega)
        have hx1 : (finEquivZMod k) i.castSucc = afnEvenH2 m i := rfl
        have hx2 : (finEquivZMod k) j = bfnEvenH2 m j.castSucc := by
          dsimp only [finEquivZMod, bfnEvenH2]
          rw [if_pos (show j.castSucc.val < 2 * m + 1 from j.isLt)]
          rfl
        dsimp only [wZ]
        rw [dif_pos (by omega)]
        have harg : w (⟨((finEquivZMod k) i.castSucc).val, by omega⟩,
            ⟨((finEquivZMod k) j).val, by have := ((finEquivZMod k) j).val_lt; omega⟩) =
            w (i, j.castSucc) := congrArg w (Prod.ext (Fin.ext hxi) (Fin.ext hxj))
        rw [harg]
        simp only [hx1, hx2]
      rw [hsum]; exact h
    · intro j
      dsimp only [wZ]
      have hv : ((2 * m : ℕ) : ZMod k).val = 2 * m := ZMod.val_natCast_of_lt (show 2 * m < k by omega)
      push_cast at hv
      simp [hv]
  funext ⟨i, j⟩
  rw [Pi.zero_apply]
  by_cases hj : j.val < 2 * m + 1
  · have h := congrFun hwZ ((i.val : ZMod k), (j.val : ZMod k))
    dsimp only [wZ, Pi.zero_apply] at h
    have hi' : (i.val : ZMod k).val = i.val := ZMod.val_natCast_of_lt (by omega)
    have hj' : (j.val : ZMod k).val = j.val := ZMod.val_natCast_of_lt hj
    rw [dif_pos (by omega)] at h
    convert h using 1; exact congrArg w (Prod.ext (Fin.ext hi'.symm) (Fin.ext hj'.symm))
  · have : j = ⟨2 * m + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [this]; exact hcolk i

-- Finite case a = 4 (m = 2, k = 5) using decide on integer basis!
private def v0_4 (ij : Fin 4 × Fin 6) : ℤ :=
  match ij.1.val, ij.2.val with
  | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => -1 | 0, 3 => 1
  | 1, 1 => 1 | 1, 3 => -1
  | 2, 2 => 1 | 2, 3 => -1
  | 3, 3 => 1 | 3, 0 => -1
  | _, _ => 0

private def v1_4 (ij : Fin 4 × Fin 6) : ℤ :=
  match ij.1.val, ij.2.val with
  | 0, 0 => 1 | 0, 2 => -1
  | 1, 2 => 1 | 1, 3 => -1
  | 2, 4 => -1 | 2, 5 => 1
  | 3, 3 => 1 | 3, 4 => 1 | 3, 0 => -1 | 3, 5 => -1
  | _, _ => 0

private theorem case_four_H2 :
    let r := (4 - 1) * (4 + 1) - 1
    ∃ mark : Fin 5 ↪ Fin r, ∃ x : Fin r → Fin 4 → ℂ, ∃ y : Fin r → Fin 6 → ℂ,
      ∀ F : Fin 5 → Fin 4 × Fin 6 → ℂ,
        (∀ t s, ∑ ij : Fin 4 × Fin 6, (x s ij.1 * y s ij.2) * F t ij = 0) →
        (∀ t i, ∑ j, y (mark t) j * F t (i, j) = 0) →
        (∀ t j, ∑ i, x (mark t) i * F t (i, j) = 0) → (∑ t, F t) = 0 → F = 0 := by
  refine from_character_fiber_H2 4 (by omega) (edgeEvenH2 2) (afnEvenH2 2) (bfnEvenH2 2)
    (edgeEvenH2_card 2 (by omega)) ?_
  intro s w hoff hrow hcol hcolor hvan
  have hv0_off : ∀ ij, ¬edgeEvenH2 2 ij → v0_4 ij = 0 := by decide
  have hv1_off : ∀ ij, ¬edgeEvenH2 2 ij → v1_4 ij = 0 := by decide
  have hv0_row : ∀ i : Fin 4, ∑ j : Fin 6, v0_4 (i, j) = 0 := by decide
  have hv1_row : ∀ i : Fin 4, ∑ j : Fin 6, v1_4 (i, j) = 0 := by decide
  have hv0_col : ∀ j : Fin 6, ∑ i : Fin 4, v0_4 (i, j) = 0 := by decide
  have hv1_col : ∀ j : Fin 6, ∑ i : Fin 4, v1_4 (i, j) = 0 := by decide
  have hv0_color : ∀ c : ZMod 5, (∑ ij : Fin 4 × Fin 6,
      if afnEvenH2 2 ij.1 + bfnEvenH2 2 ij.2 = c then v0_4 ij else 0) = 0 := by decide
  have hv1_color : ∀ c : ZMod 5, (∑ ij : Fin 4 × Fin 6,
      if afnEvenH2 2 ij.1 + bfnEvenH2 2 ij.2 = c then v1_4 ij else 0) = 0 := by decide
  let α : ℂ := w (⟨0, by omega⟩, ⟨3, by omega⟩)
  let β : ℂ := w (⟨2, by omega⟩, ⟨5, by omega⟩)
  let w' : Fin 4 × Fin 6 → ℂ := fun ij => w ij - α * (v0_4 ij : ℂ) - β * (v1_4 ij : ℂ)
  have hw'0 : w' = 0 := by
    apply evenH2_zero_of_extras (m := 2) (by omega) w'
    · intro ij h; simp [w', hoff ij h, hv0_off ij h, hv1_off ij h]
    · intro i
      have h0 : ∑ j : Fin 6, (v0_4 (i, j) : ℂ) = 0 := by exact_mod_cast hv0_row i
      have h1 : ∑ j : Fin 6, (v1_4 (i, j) : ℂ) = 0 := by exact_mod_cast hv1_row i
      simp only [w', Finset.sum_sub_distrib, ← Finset.mul_sum, hrow i, h0, h1, mul_zero, sub_zero]
    · intro j
      have h0 : ∑ i : Fin 4, (v0_4 (i, j) : ℂ) = 0 := by exact_mod_cast hv0_col j
      have h1 : ∑ i : Fin 4, (v1_4 (i, j) : ℂ) = 0 := by exact_mod_cast hv1_col j
      simp only [w', Finset.sum_sub_distrib, ← Finset.mul_sum, hcol j, h0, h1, mul_zero, sub_zero]
    · intro c
      have h0 : ∑ ij : Fin 4 × Fin 6, (if afnEvenH2 2 ij.1 + bfnEvenH2 2 ij.2 = c then (v0_4 ij : ℂ) else 0) = 0 := by
        have := congrArg (Int.cast (R := ℂ)) (hv0_color c)
        simpa [apply_ite (Int.cast (R := ℂ))] using this
      have h1 : ∑ ij : Fin 4 × Fin 6, (if afnEvenH2 2 ij.1 + bfnEvenH2 2 ij.2 = c then (v1_4 ij : ℂ) else 0) = 0 := by
        have := congrArg (Int.cast (R := ℂ)) (hv1_color c)
        simpa [apply_ite (Int.cast (R := ℂ))] using this
      have hsp (ij : Fin 4 × Fin 6) : (if afnEvenH2 2 ij.1 + bfnEvenH2 2 ij.2 = c then w' ij else 0) =
          (if afnEvenH2 2 ij.1 + bfnEvenH2 2 ij.2 = c then w ij else 0) -
          α * (if afnEvenH2 2 ij.1 + bfnEvenH2 2 ij.2 = c then (v0_4 ij : ℂ) else 0) -
          β * (if afnEvenH2 2 ij.1 + bfnEvenH2 2 ij.2 = c then (v1_4 ij : ℂ) else 0) := by
        split_ifs <;> simp [w']
      simp only [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum, hcolor c, h0, h1, mul_zero, sub_zero]
    · simp [w', α, β, v0_4, v1_4]
    · simp [w', α, β, v0_4, v1_4]
  have hw_eq (ij : Fin 4 × Fin 6) : w ij = α * (v0_4 ij : ℂ) + β * (v1_4 ij : ℂ) := by
    have h := congrFun hw'0 ij
    simp only [w', Pi.zero_apply] at h; linear_combination h
  have hdet : ∀ c : ZMod 5, ∃ e1 e2 : Fin 4 × Fin 6,
      afnEvenH2 2 e1.1 + bfnEvenH2 2 e1.2 = c ∧
      afnEvenH2 2 e2.1 + bfnEvenH2 2 e2.2 = c ∧
      v0_4 e1 * v1_4 e2 - v0_4 e2 * v1_4 e1 ≠ 0 := by decide
  obtain ⟨e1, e2, hc1, hc2, hne⟩ := hdet s
  have hz1 : α * (v0_4 e1 : ℂ) + β * (v1_4 e1 : ℂ) = 0 := (hw_eq e1).symm.trans (hvan e1 hc1)
  have hz2 : α * (v0_4 e2 : ℂ) + β * (v1_4 e2 : ℂ) = 0 := (hw_eq e2).symm.trans (hvan e2 hc2)
  have hdetC : ((v0_4 e1 : ℂ) * (v1_4 e2 : ℂ) - (v0_4 e2 : ℂ) * (v1_4 e1 : ℂ)) ≠ 0 := by
    exact_mod_cast hne
  have hα : α = 0 := (mul_eq_zero.mp (show ((v0_4 e1 : ℂ) * (v1_4 e2 : ℂ) -
      (v0_4 e2 : ℂ) * (v1_4 e1 : ℂ)) * α = 0 by linear_combination (v1_4 e2 : ℂ) * hz1 - (v1_4 e1 : ℂ) * hz2)).resolve_left hdetC
  have hβ : β = 0 := (mul_eq_zero.mp (show ((v0_4 e1 : ℂ) * (v1_4 e2 : ℂ) -
      (v0_4 e2 : ℂ) * (v1_4 e1 : ℂ)) * β = 0 by linear_combination (v0_4 e1 : ℂ) * hz2 - (v0_4 e2 : ℂ) * hz1)).resolve_left hdetC
  funext ij; rw [Pi.zero_apply, hw_eq ij, hα, hβ]; ring

-- General even a = 2 * m >= 6 (m >= 3, k = 2 * m + 1 odd)
private def ptEvenH2 (m : ℕ) (r c : ℕ) (v : ℂ) (ij : Fin (2 * m) × Fin (2 * m + 2)) : ℂ :=
  if ij.1.val = r ∧ ij.2.val = c then v else 0

private lemma sum_ptEvenH2_row {m r c : ℕ} (hc : c < 2 * m + 2) (v : ℂ) (i : Fin (2 * m)) :
    ∑ j : Fin (2 * m + 2), ptEvenH2 m r c v (i, j) = if i.val = r then v else 0 := by
  by_cases hi : i.val = r
  · rw [if_pos hi, Finset.sum_eq_single ⟨c, hc⟩]
    · simp [ptEvenH2, hi]
    · intro j _ hne; simp [ptEvenH2, Fin.ext_iff] at hne ⊢; intro _ h; exact False.elim (hne h)
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · rw [if_neg hi]; apply Finset.sum_eq_zero; intro j _; simp [ptEvenH2, hi]

private lemma sum_ptEvenH2_col {m r c : ℕ} (hr : r < 2 * m) (v : ℂ) (j : Fin (2 * m + 2)) :
    ∑ i : Fin (2 * m), ptEvenH2 m r c v (i, j) = if j.val = c then v else 0 := by
  by_cases hj : j.val = c
  · rw [if_pos hj, Finset.sum_eq_single ⟨r, hr⟩]
    · simp [ptEvenH2, hj]
    · intro i _ hne; simp [ptEvenH2, Fin.ext_iff] at hne ⊢; intro h; exact False.elim (hne h)
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · rw [if_neg hj]; apply Finset.sum_eq_zero; intro i _; simp [ptEvenH2, hj]

private lemma sum_ptEvenH2_color {m r c : ℕ} (hr : r < 2 * m) (hc : c < 2 * m + 2)
    (v : ℂ) (s : ZMod (2 * m + 1)) :
    (∑ ij : Fin (2 * m) × Fin (2 * m + 2),
      if afnEvenH2 m ij.1 + bfnEvenH2 m ij.2 = s then ptEvenH2 m r c v ij else 0) =
      if afnEvenH2 m ⟨r, hr⟩ + bfnEvenH2 m ⟨c, hc⟩ = s then v else 0 := by
  rw [Finset.sum_eq_single (⟨r, hr⟩, ⟨c, hc⟩)]
  · simp [ptEvenH2]
  · intro ij _ hne
    split_ifs
    · simp only [ptEvenH2]; rw [if_neg (fun h => hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))]
    · rfl
  · intro h; exact False.elim (h (Finset.mem_univ _))

private def baseTriH2 (m : ℕ) (A B C : ℂ) (ij : Fin (2 * m) × Fin (2 * m + 2)) : ℂ :=
  (if ij.2.val = ij.1.val then A else 0) +
  (if ij.2.val = ij.1.val + 1 then B else 0) +
  (if ij.2.val < 2 * m + 1 ∧ (ij.2.val = ij.1.val + 2 ∨ ij.1.val + 2 = (2 * m + 1) + ij.2.val) then C else 0)

private lemma baseTriH2_row {m : ℕ} (hm : 3 ≤ m) (A B C : ℂ) (hABC : A + B + C = 0)
    (i : Fin (2 * m)) : ∑ j : Fin (2 * m + 2), baseTriH2 m A B C (i, j) = 0 := by
  have h1 : (∑ j : Fin (2 * m + 2), if j.val = i.val then A else 0) = A := by
    rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
    · simp
    · intro j _ hne; rw [if_neg]; intro h; exact hne (Fin.ext h)
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have h2 : (∑ j : Fin (2 * m + 2), if j.val = i.val + 1 then B else 0) = B := by
    rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
    · simp
    · intro j _ hne; rw [if_neg]; intro h; exact hne (Fin.ext h)
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have h3 : (∑ j : Fin (2 * m + 2),
      if j.val < 2 * m + 1 ∧ (j.val = i.val + 2 ∨ i.val + 2 = (2 * m + 1) + j.val) then C else 0) = C := by
    let jc : Fin (2 * m + 2) := ⟨(i.val + 2) % (2 * m + 1), by
      have := Nat.mod_lt (i.val + 2) (show 0 < 2 * m + 1 by omega); omega⟩
    rw [Finset.sum_eq_single jc]
    · have hlt : jc.val < 2 * m + 1 := Nat.mod_lt _ (by omega)
      have hcond := (mod_eq_iff_two (n := 2 * m + 1) (x := i.val + 2) (c := jc.val) (by omega) hlt).mp rfl
      rw [if_pos ⟨hlt, by omega⟩]
    · intro j _ hne
      rw [if_neg]; rintro ⟨hlt, hc⟩
      apply hne; ext
      exact ((mod_eq_iff_two (n := 2 * m + 1) (x := i.val + 2) (c := j.val) (by omega) hlt).mpr (by omega)).symm
    · intro h; exact False.elim (h (Finset.mem_univ _))
  simp only [baseTriH2, Finset.sum_add_distrib, h1, h2, h3, hABC]

private lemma baseTriH2_col {m : ℕ} (hm : 3 ≤ m) (A B C : ℂ) (hABC : A + B + C = 0)
    (j : Fin (2 * m + 2)) :
    ∑ i : Fin (2 * m), baseTriH2 m A B C (i, j) =
      (if j.val = 2 * m then -A else 0) + (if j.val = 0 then -B else 0) +
      (if j.val = 1 then -C else 0) := by
  by_cases hj : j.val = 2 * m + 1
  · have hz : ∀ i : Fin (2 * m), baseTriH2 m A B C (i, j) = 0 := fun i => by
      dsimp only [baseTriH2]; split_ifs <;> first | omega | ring
    simp [hz, hj]; omega
  have hjlt : j.val < 2 * m + 1 := by omega
  have h1 : (∑ i : Fin (2 * m), if j.val = i.val then A else 0) = if j.val = 2 * m then 0 else A := by
    by_cases h2m : j.val = 2 * m
    · rw [if_pos h2m]; apply Finset.sum_eq_zero; intro i _; rw [if_neg]; omega
    · rw [if_neg h2m, Finset.sum_eq_single ⟨j.val, by omega⟩]
      · simp
      · intro i _ hne; rw [if_neg]; intro h; exact hne (Fin.ext h.symm)
      · intro h; exact False.elim (h (Finset.mem_univ _))
  have h2 : (∑ i : Fin (2 * m), if j.val = i.val + 1 then B else 0) = if j.val = 0 then 0 else B := by
    by_cases h0 : j.val = 0
    · rw [if_pos h0]; apply Finset.sum_eq_zero; intro i _; rw [if_neg]; omega
    · rw [if_neg h0, Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
      · simp; omega
      · intro i _ hne; rw [if_neg]; intro h; exact hne (Fin.ext (by dsimp; omega))
      · intro h; exact False.elim (h (Finset.mem_univ _))
  have h3 : (∑ i : Fin (2 * m),
      if j.val < 2 * m + 1 ∧ (j.val = i.val + 2 ∨ i.val + 2 = (2 * m + 1) + j.val) then C else 0) =
      if j.val = 1 then 0 else C := by
    by_cases h1j : j.val = 1
    · rw [if_pos h1j]; apply Finset.sum_eq_zero; intro i _; rw [if_neg]; omega
    · rw [if_neg h1j]
      let ic : Fin (2 * m) := ⟨if 2 ≤ j.val then j.val - 2 else 2 * m - 1, by split_ifs <;> omega⟩
      rw [Finset.sum_eq_single ic]
      · rw [if_pos ⟨hjlt, by dsimp [ic]; split_ifs <;> omega⟩]
      · intro i _ hne; rw [if_neg]; rintro ⟨_, hc⟩
        apply hne; ext; dsimp [ic]; split_ifs <;> omega
      · intro h; exact False.elim (h (Finset.mem_univ _))
  simp only [baseTriH2, Finset.sum_add_distrib, h1, h2, h3]
  split_ifs <;> linear_combination hABC

private lemma baseTriH2_color {m : ℕ} (hm : 3 ≤ m) (A B C : ℂ) (hABC : A + B + C = 0)
    (s : ZMod (2 * m + 1)) :
    (∑ ij : Fin (2 * m) × Fin (2 * m + 2),
      if afnEvenH2 m ij.1 + bfnEvenH2 m ij.2 = s then baseTriH2 m A B C ij else 0) =
      (if s = (2 * m - 1 : ℕ) then -A else 0) + (if s = (2 * m : ℕ) then -B else 0) +
      (if s = 0 then -C else 0) := by
  let k := 2 * m + 1
  have hodd : Odd k := ⟨m, rfl⟩
  let h : ZMod k := (2 : ZMod k)⁻¹
  have half : h + h = 1 := CyclicFlow.inverse_two_add_self hodd
  have hcast (i : Fin (2 * m)) (j : Fin (2 * m + 2)) (hj : j.val < k) :
      afnEvenH2 m i + bfnEvenH2 m j = (i.val : ZMod k) + (j.val : ZMod k) := by
    simp only [afnEvenH2, bfnEvenH2, k, hj, ↓reduceIte]
  have hsum_d (d : ℕ) (hd : d ≤ 2) (val : ℂ) (hs : ZMod k)
      (hval : hs = ((2 * m + (2 * m + d) % k : ℕ) : ZMod k)) :
      (∑ ij : Fin (2 * m) × Fin (2 * m + 2),
        if afnEvenH2 m ij.1 + bfnEvenH2 m ij.2 = s then
          (if ij.2.val < k ∧ (ij.2.val = ij.1.val + d ∨ ij.1.val + d = k + ij.2.val) then val else 0)
        else 0) = if s = hs then 0 else val := by
    rw [Fintype.sum_prod_type]
    have hinner (i : Fin (2 * m)) :
        (∑ j : Fin (2 * m + 2),
          if afnEvenH2 m i + bfnEvenH2 m j = s then
            (if j.val < k ∧ (j.val = i.val + d ∨ i.val + d = k + j.val) then val else 0)
          else 0) =
        if (i.val : ZMod k) + ((i.val + d : ℕ) : ZMod k) = s then val else 0 := by
      let jc : Fin (2 * m + 2) := ⟨(i.val + d) % k, by
        have := Nat.mod_lt (i.val + d) (show 0 < k by omega); omega⟩
      rw [Finset.sum_eq_single jc]
      · have hlt : jc.val < k := Nat.mod_lt _ (by omega)
        have hcond := (mod_eq_iff_two (n := k) (x := i.val + d) (c := jc.val) (by omega) hlt).mp rfl
        have hcol_eq : afnEvenH2 m i + bfnEvenH2 m jc = (i.val : ZMod k) + ((i.val + d : ℕ) : ZMod k) := by
          rw [hcast i jc hlt]; simp [jc, ZMod.natCast_mod]
        have hpred : jc.val < k ∧ (jc.val = i.val + d ∨ i.val + d = k + jc.val) := ⟨hlt, by omega⟩
        rw [hcol_eq, if_pos hpred]
      · intro j _ hne
        split_ifs with _ h2
        · exfalso; apply hne; ext
          exact ((mod_eq_iff_two (n := k) (x := i.val + d) (c := j.val) (by omega) h2.1).mpr (by omega)).symm
        · rfl
        · rfl
      · intro h0; exact False.elim (h0 (Finset.mem_univ _))
    simp only [hinner]
    let t0 : ZMod k := h * (s - (d : ZMod k))
    have ht0_eq : t0 + (t0 + (d : ZMod k)) = s := by linear_combination (s - (d : ZMod k)) * half
    have ht0_uniq (x : ZMod k) (hx : x + (x + (d : ZMod k)) = s) : x = t0 := by
      have h2 : (2 : ZMod k) * (x - t0) = 0 := by linear_combination hx - ht0_eq
      have hmul : h * ((2 : ZMod k) * (x - t0)) = x - t0 := by linear_combination (x - t0) * half
      rw [h2, mul_zero] at hmul; linear_combination -hmul
    have hhs_iff : t0 = (2 * m : ZMod k) ↔ s = hs := by
      rw [hval, Nat.cast_add, ZMod.natCast_mod]
      constructor
      · intro he; rw [← ht0_eq, he]; push_cast; ring
      · intro he; symm; apply ht0_uniq; rw [he]; push_cast; ring
    by_cases hlast : s = hs
    · rw [if_pos hlast]; apply Finset.sum_eq_zero; intro i _
      rw [if_neg]; intro he
      have hi_eq : (i.val : ZMod k) = (2 * m : ZMod k) := by
        rw [← hhs_iff.mpr hlast]
        apply ht0_uniq; push_cast at he; exact he
      have hv1 : (i.val : ZMod k).val = i.val := ZMod.val_natCast_of_lt (by omega)
      have hv2 : ((2 * m : ℕ) : ZMod k).val = 2 * m := ZMod.val_natCast_of_lt (by omega)
      push_cast at hv2
      have := congrArg ZMod.val hi_eq; omega
    · rw [if_neg hlast]
      have ht0_ne : t0.val ≠ 2 * m := by
        intro hv; apply hlast; apply hhs_iff.mp
        rw [← ZMod.natCast_zmod_val t0, hv]; push_cast; rfl
      have ht0_lt : t0.val < 2 * m := by have := t0.val_lt; omega
      rw [Finset.sum_eq_single ⟨t0.val, ht0_lt⟩]
      · rw [if_pos]; push_cast; rw [ZMod.natCast_zmod_val]; exact ht0_eq
      · intro i _ hne; rw [if_neg]; intro he
        apply hne; ext
        have hi_eq : (i.val : ZMod k) = t0 := ht0_uniq _ (by push_cast at he; exact he)
        have hv1 : (i.val : ZMod k).val = i.val := ZMod.val_natCast_of_lt (by omega)
        dsimp; rw [← hi_eq, hv1]
      · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  have hsplit (ij : Fin (2 * m) × Fin (2 * m + 2)) :
      (if afnEvenH2 m ij.1 + bfnEvenH2 m ij.2 = s then baseTriH2 m A B C ij else 0) =
      (if afnEvenH2 m ij.1 + bfnEvenH2 m ij.2 = s then
        (if ij.2.val < k ∧ (ij.2.val = ij.1.val + 0 ∨ ij.1.val + 0 = k + ij.2.val) then A else 0) else 0) +
      (if afnEvenH2 m ij.1 + bfnEvenH2 m ij.2 = s then
        (if ij.2.val < k ∧ (ij.2.val = ij.1.val + 1 ∨ ij.1.val + 1 = k + ij.2.val) then B else 0) else 0) +
      (if afnEvenH2 m ij.1 + bfnEvenH2 m ij.2 = s then
        (if ij.2.val < k ∧ (ij.2.val = ij.1.val + 2 ∨ ij.1.val + 2 = k + ij.2.val) then C else 0) else 0) := by
    by_cases hc : afnEvenH2 m ij.1 + bfnEvenH2 m ij.2 = s
    · simp only [hc, ↓reduceIte, baseTriH2]; split_ifs <;> first | omega | ring
    · simp only [hc, ↓reduceIte]; ring
  simp only [hsplit, Finset.sum_add_distrib]
  have hs0 := hsum_d 0 (by omega) A ((2 * m - 1 : ℕ) : ZMod k) (by
    rw [Nat.mod_eq_of_lt (by omega)]
    rw [ZMod.natCast_eq_natCast_iff']
    rw [Nat.mod_eq_of_lt (by omega), mod_eq_sub_of_lt (by omega) (by omega)]; omega)
  have hs1 := hsum_d 1 (by omega) B ((2 * m : ℕ) : ZMod k) (by
    rw [Nat.mod_self, add_zero])
  have hs2 := hsum_d 2 (by omega) C 0 (by
    rw [mod_eq_sub_of_lt (by omega) (by omega), show 2 * m + 2 - (2 * m + 1) = 1 by omega]
    exact ZMod.natCast_self k |>.symm)
  rw [hs0, hs1, hs2]
  split_ifs <;> linear_combination hABC

private def v0EvenH2 (m : ℕ) (ij : Fin (2 * m) × Fin (2 * m + 2)) : ℂ :=
  baseTriH2 m 2 (-2) 0 ij +
  ptEvenH2 m 0 0 (-1) ij + ptEvenH2 m (m - 1) (m - 1) (-1) ij +
  ptEvenH2 m m m (-1) ij + ptEvenH2 m (2 * m - 1) (2 * m - 1) (-1) ij +
  ptEvenH2 m (m - 2) (m - 1) 1 ij + ptEvenH2 m m (m + 1) 1 ij +
  ptEvenH2 m (m - 1) m 2 ij + ptEvenH2 m (2 * m - 1) (2 * m) 2 ij +
  ptEvenH2 m (m - 2) m (-1) ij + ptEvenH2 m (m - 1) (m + 1) (-1) ij +
  ptEvenH2 m (2 * m - 1) 0 (-1) ij + ptEvenH2 m 0 (2 * m - 1) 1 ij

private def v1EvenH2 (m : ℕ) (ij : Fin (2 * m) × Fin (2 * m + 2)) : ℂ :=
  baseTriH2 m 0 1 (-1) ij +
  ptEvenH2 m 0 0 1 ij + ptEvenH2 m (m + 1) (m + 1) 1 ij +
  ptEvenH2 m 0 1 (-1) ij + ptEvenH2 m m (m + 1) (-1) ij +
  ptEvenH2 m m (2 * m + 1) 1 ij + ptEvenH2 m (m + 1) (2 * m + 1) (-1) ij

private def ind (P : Prop) [Decidable P] : ℂ := if P then 1 else 0

private lemma ind_true {P : Prop} [Decidable P] (h : P) : ind P = 1 := if_pos h
private lemma ind_false {P : Prop} [Decidable P] (h : ¬P) : ind P = 0 := if_neg h

private lemma ite_eq_mul_ind {P : Prop} [Decidable P] (v : ℂ) :
    (if P then v else 0) = v * ind P := by
  dsimp [ind]; split_ifs <;> ring

private lemma ite_add_zero {P : Prop} [Decidable P] (a b : ℂ) :
    (if P then a + b else 0) = (if P then a else 0) + (if P then b else 0) := by
  split_ifs <;> ring

private lemma v0EvenH2_balanced {m : ℕ} (hm : 3 ≤ m) :
    (∀ ij, ¬edgeEvenH2 m ij → v0EvenH2 m ij = 0) ∧
    (∀ i, ∑ j, v0EvenH2 m (i, j) = 0) ∧
    (∀ j, ∑ i, v0EvenH2 m (i, j) = 0) ∧
    (∀ s : ZMod (2 * m + 1), (∑ ij : Fin (2 * m) × Fin (2 * m + 2),
      if afnEvenH2 m ij.1 + bfnEvenH2 m ij.2 = s then v0EvenH2 m ij else 0) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨i, j⟩ h
    dsimp only [edgeEvenH2] at h
    have hpt (r c : ℕ) (v : ℂ) (hn : ¬(i.val = r ∧ j.val = c)) : ptEvenH2 m r c v (i, j) = 0 := if_neg hn
    have hbt : baseTriH2 m 2 (-2) 0 (i, j) = 0 := by
      dsimp only [baseTriH2]
      have h1 : ¬(j.val = i.val) := fun e => h (Or.inl ⟨by omega, Or.inl e⟩)
      have h2 : ¬(j.val = i.val + 1) := fun e => h (Or.inl ⟨by omega, Or.inr (Or.inl e)⟩)
      simp only [h1, h2, ↓reduceIte]; split_ifs <;> ring
    dsimp only [v0EvenH2]
    rw [hbt,
        hpt 0 0 (-1) (fun ⟨e1, e2⟩ => h (Or.inl ⟨by omega, Or.inl (by omega)⟩)),
        hpt (m - 1) (m - 1) (-1) (fun ⟨e1, e2⟩ => h (Or.inl ⟨by omega, Or.inl (by omega)⟩)),
        hpt m m (-1) (fun ⟨e1, e2⟩ => h (Or.inl ⟨by omega, Or.inl (by omega)⟩)),
        hpt (2 * m - 1) (2 * m - 1) (-1) (fun ⟨e1, e2⟩ => h (Or.inl ⟨by omega, Or.inl (by omega)⟩)),
        hpt (m - 2) (m - 1) 1 (fun ⟨e1, e2⟩ => h (Or.inl ⟨by omega, Or.inr (Or.inl (by omega))⟩)),
        hpt m (m + 1) 1 (fun ⟨e1, e2⟩ => h (Or.inl ⟨by omega, Or.inr (Or.inl (by omega))⟩)),
        hpt (m - 1) m 2 (fun ⟨e1, e2⟩ => h (Or.inl ⟨by omega, Or.inr (Or.inl (by omega))⟩)),
        hpt (2 * m - 1) (2 * m) 2 (fun ⟨e1, e2⟩ => h (Or.inl ⟨by omega, Or.inr (Or.inl (by omega))⟩)),
        hpt (m - 2) m (-1) (fun ⟨e1, e2⟩ => h (Or.inl ⟨by omega, Or.inr (Or.inr (Or.inl (by omega)))⟩)),
        hpt (m - 1) (m + 1) (-1) (fun ⟨e1, e2⟩ => h (Or.inl ⟨by omega, Or.inr (Or.inr (Or.inl (by omega)))⟩)),
        hpt (2 * m - 1) 0 (-1) (fun ⟨e1, e2⟩ => h (Or.inl ⟨by omega, Or.inr (Or.inr (Or.inr (by omega)))⟩)),
        hpt 0 (2 * m - 1) 1 (fun ⟨e1, e2⟩ => h (Or.inr (Or.inr (Or.inr ⟨e1, e2⟩))))]
    ring
  · intro i
    simp (disch := omega) only [v0EvenH2, Finset.sum_add_distrib, baseTriH2_row hm 2 (-2) 0 (by ring),
      sum_ptEvenH2_row, ite_eq_mul_ind]
    ring
  · intro j
    simp (disch := omega) only [v0EvenH2, Finset.sum_add_distrib, baseTriH2_col hm 2 (-2) 0 (by ring),
      sum_ptEvenH2_col, ite_eq_mul_ind]
    ring
  · intro s
    simp (disch := omega) only [v0EvenH2, ite_add_zero, Finset.sum_add_distrib, baseTriH2_color hm 2 (-2) 0 (by ring),
      sum_ptEvenH2_color]
    have hc (a b : ℕ) (ha : a < 2 * m) (hb : b < 2 * m + 1) (c : ℕ) (hc' : c < 2 * m + 1)
        (heq : a + b = c ∨ a + b = (2 * m + 1) + c) :
        afnEvenH2 m ⟨a, ha⟩ + bfnEvenH2 m ⟨b, by omega⟩ = (c : ZMod (2 * m + 1)) := by
      simp only [afnEvenH2, bfnEvenH2, hb, ↓reduceIte, ← Nat.cast_add]
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hc']
      exact (mod_eq_iff_two (by omega) hc').mpr heq
    simp only [hc 0 0 (by omega) (by omega) 0 (by omega) (by omega),
        hc (m - 1) (m - 1) (by omega) (by omega) (2 * m - 2) (by omega) (by omega),
        hc m m (by omega) (by omega) (2 * m) (by omega) (by omega),
        hc (2 * m - 1) (2 * m - 1) (by omega) (by omega) (2 * m - 3) (by omega) (by omega),
        hc (m - 2) (m - 1) (by omega) (by omega) (2 * m - 3) (by omega) (by omega),
        hc m (m + 1) (by omega) (by omega) 0 (by omega) (by omega),
        hc (m - 1) m (by omega) (by omega) (2 * m - 1) (by omega) (by omega),
        hc (2 * m - 1) (2 * m) (by omega) (by omega) (2 * m - 2) (by omega) (by omega),
        hc (m - 2) m (by omega) (by omega) (2 * m - 2) (by omega) (by omega),
        hc (m - 1) (m + 1) (by omega) (by omega) (2 * m) (by omega) (by omega),
        hc (2 * m - 1) 0 (by omega) (by omega) (2 * m - 1) (by omega) (by omega),
        hc 0 (2 * m - 1) (by omega) (by omega) (2 * m - 1) (by omega) (by omega)]
    have hsym (x : ZMod (2 * m + 1)) : (x = s) ↔ (s = x) := eq_comm
    simp only [hsym, Nat.cast_zero, ite_eq_mul_ind]
    ring

private lemma v1EvenH2_balanced {m : ℕ} (hm : 3 ≤ m) :
    (∀ ij, ¬edgeEvenH2 m ij → v1EvenH2 m ij = 0) ∧
    (∀ i, ∑ j, v1EvenH2 m (i, j) = 0) ∧
    (∀ j, ∑ i, v1EvenH2 m (i, j) = 0) ∧
    (∀ s : ZMod (2 * m + 1), (∑ ij : Fin (2 * m) × Fin (2 * m + 2),
      if afnEvenH2 m ij.1 + bfnEvenH2 m ij.2 = s then v1EvenH2 m ij else 0) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨i, j⟩ h
    dsimp only [edgeEvenH2] at h
    have hpt (r c : ℕ) (v : ℂ) (hn : ¬(i.val = r ∧ j.val = c)) : ptEvenH2 m r c v (i, j) = 0 := if_neg hn
    have hbt : baseTriH2 m 0 1 (-1) (i, j) = 0 := by
      dsimp only [baseTriH2]
      have h2 : ¬(j.val = i.val + 1) := fun e => h (Or.inl ⟨by omega, Or.inr (Or.inl e)⟩)
      have h3 : ¬(j.val < 2 * m + 1 ∧ (j.val = i.val + 2 ∨ i.val + 2 = (2 * m + 1) + j.val)) :=
        fun e => h (Or.inl ⟨e.1, Or.inr (Or.inr e.2)⟩)
      simp only [h2, h3, ↓reduceIte]; split_ifs <;> ring
    dsimp only [v1EvenH2]
    rw [hbt,
        hpt 0 0 1 (fun ⟨e1, e2⟩ => h (Or.inl ⟨by omega, Or.inl (by omega)⟩)),
        hpt (m + 1) (m + 1) 1 (fun ⟨e1, e2⟩ => h (Or.inl ⟨by omega, Or.inl (by omega)⟩)),
        hpt 0 1 (-1) (fun ⟨e1, e2⟩ => h (Or.inl ⟨by omega, Or.inr (Or.inl (by omega))⟩)),
        hpt m (m + 1) (-1) (fun ⟨e1, e2⟩ => h (Or.inl ⟨by omega, Or.inr (Or.inl (by omega))⟩)),
        hpt m (2 * m + 1) 1 (fun ⟨e1, e2⟩ => h (Or.inr (Or.inl ⟨e1, e2⟩))),
        hpt (m + 1) (2 * m + 1) (-1) (fun ⟨e1, e2⟩ => h (Or.inr (Or.inr (Or.inl ⟨e1, e2⟩))))]
    ring
  · intro i
    simp (disch := omega) only [v1EvenH2, Finset.sum_add_distrib, baseTriH2_row hm 0 1 (-1) (by ring),
      sum_ptEvenH2_row, ite_eq_mul_ind]
    ring
  · intro j
    simp (disch := omega) only [v1EvenH2, Finset.sum_add_distrib, baseTriH2_col hm 0 1 (-1) (by ring),
      sum_ptEvenH2_col, ite_eq_mul_ind]
    ring
  · intro s
    simp (disch := omega) only [v1EvenH2, ite_add_zero, Finset.sum_add_distrib, baseTriH2_color hm 0 1 (-1) (by ring),
      sum_ptEvenH2_color]
    have hc (a b : ℕ) (ha : a < 2 * m) (hb : b < 2 * m + 1) (c : ℕ) (hc' : c < 2 * m + 1)
        (heq : a + b = c ∨ a + b = (2 * m + 1) + c) :
        afnEvenH2 m ⟨a, ha⟩ + bfnEvenH2 m ⟨b, by omega⟩ = (c : ZMod (2 * m + 1)) := by
      simp only [afnEvenH2, bfnEvenH2, hb, ↓reduceIte, ← Nat.cast_add]
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hc']
      exact (mod_eq_iff_two (by omega) hc').mpr heq
    have hck (a : ℕ) (ha : a < 2 * m) (c : ℕ) (hc' : c < 2 * m + 1)
        (heq : a + m = c ∨ a + m = (2 * m + 1) + c) :
        afnEvenH2 m ⟨a, ha⟩ + bfnEvenH2 m ⟨2 * m + 1, by omega⟩ = (c : ZMod (2 * m + 1)) := by
      simp only [afnEvenH2, bfnEvenH2, lt_irrefl, ↓reduceIte, ← Nat.cast_add]
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hc']
      exact (mod_eq_iff_two (by omega) hc').mpr heq
    simp only [hc 0 0 (by omega) (by omega) 0 (by omega) (by omega),
        hc (m + 1) (m + 1) (by omega) (by omega) 1 (by omega) (by omega),
        hc 0 1 (by omega) (by omega) 1 (by omega) (by omega),
        hc m (m + 1) (by omega) (by omega) 0 (by omega) (by omega),
        hck m (by omega) (2 * m) (by omega) (by omega),
        hck (m + 1) (by omega) 0 (by omega) (by omega)]
    have hsym (x : ZMod (2 * m + 1)) : (x = s) ↔ (s = x) := eq_comm
    simp only [hsym, Nat.cast_zero, ite_eq_mul_ind]
    ring

private lemma evenH2_solve_odd {m : ℕ} (hm : 3 ≤ m) (s : ZMod (2 * m + 1)) (α β : ℂ)
    (t : ℕ) (ht : s.val = 2 * t + 1) (hs0 : s.val ≠ 0) (hs2m : s.val ≠ 2 * m)
    (hvan_at : ∀ (r c : ℕ) (hr : r < 2 * m) (hc : c < 2 * m + 2),
      afnEvenH2 m ⟨r, hr⟩ + bfnEvenH2 m ⟨c, hc⟩ = s →
      α * v0EvenH2 m (⟨r, hr⟩, ⟨c, hc⟩) + β * v1EvenH2 m (⟨r, hr⟩, ⟨c, hc⟩) = 0)
    (hcol_std : ∀ (r c : ℕ) (hr : r < 2 * m) (hc : c < 2 * m + 1),
      (r + c = s.val ∨ r + c = (2 * m + 1) + s.val) →
      afnEvenH2 m ⟨r, hr⟩ + bfnEvenH2 m ⟨c, by omega⟩ = s) :
    α = 0 ∧ β = 0 := by
  have hsv : s.val < 2 * m + 1 := s.val_lt
  by_cases ht0 : t = 0
  · have e1 := hvan_at 0 1 (by omega) (by omega) (hcol_std 0 1 (by omega) (by omega) (by omega))
    have e2 := hvan_at (m + 1) (m + 1) (by omega) (by omega) (hcol_std (m + 1) (m + 1) (by omega) (by omega) (by omega))
    dsimp only [v0EvenH2, v1EvenH2, baseTriH2, ptEvenH2] at e1 e2
    repeat (first | rw [if_pos (by omega)] at e1 | rw [if_neg (by omega)] at e1)
    repeat (first | rw [if_pos (by omega)] at e2 | rw [if_neg (by omega)] at e2)
    exact ⟨by linear_combination -e1 / 2, by linear_combination e2 + e1⟩
  by_cases htm1 : t = m - 1
  · have e1 := hvan_at 0 (2 * m - 1) (by omega) (by omega) (hcol_std 0 (2 * m - 1) (by omega) (by omega) (by omega))
    have e2 := hvan_at (m - 1) m (by omega) (by omega) (hcol_std (m - 1) m (by omega) (by omega) (by omega))
    dsimp only [v0EvenH2, v1EvenH2, baseTriH2, ptEvenH2] at e1 e2
    repeat (first | rw [if_pos (by omega)] at e1 | rw [if_neg (by omega)] at e1)
    repeat (first | rw [if_pos (by omega)] at e2 | rw [if_neg (by omega)] at e2)
    exact ⟨by linear_combination e1, by linear_combination e2⟩
  · have e1 := hvan_at (t + m + 1) (t + m + 1) (by omega) (by omega)
      (hcol_std (t + m + 1) (t + m + 1) (by omega) (by omega) (by omega))
    have e2 := hvan_at (t + m) (t + m + 2) (by omega) (by omega)
      (hcol_std (t + m) (t + m + 2) (by omega) (by omega) (by omega))
    dsimp only [v0EvenH2, v1EvenH2, baseTriH2, ptEvenH2] at e1 e2
    by_cases htm2 : t = m - 2
    · repeat (first | rw [if_pos (by omega)] at e1 | rw [if_neg (by omega)] at e1)
      repeat (first | rw [if_pos (by omega)] at e2 | rw [if_neg (by omega)] at e2)
      exact ⟨by linear_combination e1, by linear_combination -e2⟩
    · repeat (first | rw [if_pos (by omega)] at e1 | rw [if_neg (by omega)] at e1)
      repeat (first | rw [if_pos (by omega)] at e2 | rw [if_neg (by omega)] at e2)
      exact ⟨by linear_combination e1 / 2, by linear_combination -e2⟩

private lemma evenH2_solve_αβ {m : ℕ} (hm : 3 ≤ m) (s : ZMod (2 * m + 1)) (α β : ℂ)
    (hvan_at : ∀ (r c : ℕ) (hr : r < 2 * m) (hc : c < 2 * m + 2),
      afnEvenH2 m ⟨r, hr⟩ + bfnEvenH2 m ⟨c, hc⟩ = s →
      α * v0EvenH2 m (⟨r, hr⟩, ⟨c, hc⟩) + β * v1EvenH2 m (⟨r, hr⟩, ⟨c, hc⟩) = 0) :
    α = 0 ∧ β = 0 := by
  have hcol_std (r c : ℕ) (hr : r < 2 * m) (hc : c < 2 * m + 1)
      (hsum : r + c = s.val ∨ r + c = (2 * m + 1) + s.val) :
      afnEvenH2 m ⟨r, hr⟩ + bfnEvenH2 m ⟨c, by omega⟩ = s := by
    rw [← ZMod.natCast_zmod_val s]
    simp only [afnEvenH2, bfnEvenH2, hc, ↓reduceIte, ← Nat.cast_add]
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt s.val_lt]
    exact (mod_eq_iff_two (by omega) s.val_lt).mpr hsum
  have hcol_k (r : ℕ) (hr : r < 2 * m)
      (hsum : r + m = s.val ∨ r + m = (2 * m + 1) + s.val) :
      afnEvenH2 m ⟨r, hr⟩ + bfnEvenH2 m ⟨2 * m + 1, by omega⟩ = s := by
    rw [← ZMod.natCast_zmod_val s]
    simp only [afnEvenH2, bfnEvenH2, lt_irrefl, ↓reduceIte, ← Nat.cast_add]
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt s.val_lt]
    exact (mod_eq_iff_two (by omega) s.val_lt).mpr hsum
  let sv := s.val
  have hsv : sv < 2 * m + 1 := s.val_lt
  by_cases hs0 : sv = 0
  · have e1 := hvan_at 0 0 (by omega) (by omega) (hcol_std 0 0 (by omega) (by omega) (by omega))
    have e2 := hvan_at (m + 1) (2 * m + 1) (by omega) (by omega) (hcol_k (m + 1) (by omega) (by omega))
    dsimp only [v0EvenH2, v1EvenH2, baseTriH2, ptEvenH2] at e1 e2
    repeat (first | rw [if_pos (by omega)] at e1 | rw [if_neg (by omega)] at e1)
    repeat (first | rw [if_pos (by omega)] at e2 | rw [if_neg (by omega)] at e2)
    exact ⟨by linear_combination e1 + e2, by linear_combination -e2⟩
  by_cases hs2m : sv = 2 * m
  · have e1 := hvan_at m (2 * m + 1) (by omega) (by omega) (hcol_k m (by omega) (by omega))
    have e2 := hvan_at (m - 1) (m + 1) (by omega) (by omega) (hcol_std (m - 1) (m + 1) (by omega) (by omega) (by omega))
    dsimp only [v0EvenH2, v1EvenH2, baseTriH2, ptEvenH2] at e1 e2
    repeat (first | rw [if_pos (by omega)] at e1 | rw [if_neg (by omega)] at e1)
    repeat (first | rw [if_pos (by omega)] at e2 | rw [if_neg (by omega)] at e2)
    exact ⟨by linear_combination -e1 - e2, by linear_combination e1⟩
  rcases Nat.even_or_odd sv with ⟨t, ht⟩ | ⟨t, ht⟩
  · have e1 := hvan_at t t (by omega) (by omega) (hcol_std t t (by omega) (by omega) (by omega))
    have e2 := hvan_at (t - 1) (t + 1) (by omega) (by omega) (hcol_std (t - 1) (t + 1) (by omega) (by omega) (by omega))
    dsimp only [v0EvenH2, v1EvenH2, baseTriH2, ptEvenH2] at e1 e2
    by_cases htm1 : t = m - 1
    · repeat (first | rw [if_pos (by omega)] at e1 | rw [if_neg (by omega)] at e1)
      repeat (first | rw [if_pos (by omega)] at e2 | rw [if_neg (by omega)] at e2)
      exact ⟨by linear_combination e1, by linear_combination -e2 - e1⟩
    · repeat (first | rw [if_pos (by omega)] at e1 | rw [if_neg (by omega)] at e1)
      repeat (first | rw [if_pos (by omega)] at e2 | rw [if_neg (by omega)] at e2)
      exact ⟨by linear_combination e1 / 2, by linear_combination -e2⟩
  · exact evenH2_solve_odd hm s α β t ht hs0 hs2m hvan_at hcol_std

private theorem case_even_H2 (m : ℕ) (hm : 3 ≤ m) :
    let a := 2 * m
    let r := (a - 1) * (a + 1) - 1
    ∃ mark : Fin (a + 1) ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin (a + 2) → ℂ,
      ∀ F : Fin (a + 1) → Fin a × Fin (a + 2) → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin (a + 2), (x s ij.1 * y s ij.2) * F t ij = 0) →
        (∀ t i, ∑ j, y (mark t) j * F t (i, j) = 0) →
        (∀ t j, ∑ i, x (mark t) i * F t (i, j) = 0) → (∑ t, F t) = 0 → F = 0 := by
  refine from_character_fiber_H2 (2 * m) (by omega) (edgeEvenH2 m) (afnEvenH2 m) (bfnEvenH2 m)
    (edgeEvenH2_card m (by omega)) ?_
  intro s w hoff hrow hcol hcolor hvan
  obtain ⟨hv0_off, hv0_row, hv0_col, hv0_color⟩ := v0EvenH2_balanced hm
  obtain ⟨hv1_off, hv1_row, hv1_col, hv1_color⟩ := v1EvenH2_balanced hm
  let α : ℂ := w (⟨0, by omega⟩, ⟨2 * m - 1, by omega⟩)
  let β : ℂ := w (⟨m, by omega⟩, ⟨2 * m + 1, by omega⟩)
  let w' : Fin (2 * m) × Fin (2 * m + 2) → ℂ := fun ij => w ij - α * v0EvenH2 m ij - β * v1EvenH2 m ij
  have hw'0 : w' = 0 := by
    apply evenH2_zero_of_extras (by omega) w'
    · intro ij h; simp [w', hoff ij h, hv0_off ij h, hv1_off ij h]
    · intro i; simp only [w', Finset.sum_sub_distrib, ← Finset.mul_sum, hrow i, hv0_row i, hv1_row i, mul_zero, sub_zero]
    · intro j; simp only [w', Finset.sum_sub_distrib, ← Finset.mul_sum, hcol j, hv0_col j, hv1_col j, mul_zero, sub_zero]
    · intro c
      have hsp (ij : Fin (2 * m) × Fin (2 * m + 2)) :
          (if afnEvenH2 m ij.1 + bfnEvenH2 m ij.2 = c then w' ij else 0) =
          (if afnEvenH2 m ij.1 + bfnEvenH2 m ij.2 = c then w ij else 0) -
          α * (if afnEvenH2 m ij.1 + bfnEvenH2 m ij.2 = c then v0EvenH2 m ij else 0) -
          β * (if afnEvenH2 m ij.1 + bfnEvenH2 m ij.2 = c then v1EvenH2 m ij else 0) := by
        split_ifs <;> simp [w']
      simp only [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum, hcolor c, hv0_color c, hv1_color c, mul_zero, sub_zero]
    · dsimp only [w', α, β, v0EvenH2, v1EvenH2, baseTriH2, ptEvenH2]
      repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
      ring
    · dsimp only [w', α, β, v0EvenH2, v1EvenH2, baseTriH2, ptEvenH2]
      repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
      ring
  have hw_eq (ij : Fin (2 * m) × Fin (2 * m + 2)) : w ij = α * v0EvenH2 m ij + β * v1EvenH2 m ij := by
    have h := congrFun hw'0 ij; simp only [w', Pi.zero_apply] at h; linear_combination h
  obtain ⟨hα, hβ⟩ := evenH2_solve_αβ hm s α β (fun r c hr hc hcol_eq =>
    (hw_eq (⟨r, hr⟩, ⟨c, hc⟩)).symm.trans (hvan (⟨r, hr⟩, ⟨c, hc⟩) hcol_eq))
  funext ij; rw [Pi.zero_apply, hw_eq ij, hα, hβ]; ring


private def edgeEven (m : ℕ) (ij : Fin (2 * m) × Fin (2 * m)) : Prop :=
  (ij.2.val = ij.1.val + 1 ∨ (ij.1.val + 1 = 2 * m ∧ ij.2.val = 0)) ∨
  (ij.1.val ≠ m - 2 ∧ (ij.2.val = ij.1.val + 2 ∨ ij.1.val + 2 = 2 * m + ij.2.val)) ∨
  (1 ≤ ij.1.val ∧ ij.1.val ≤ m ∧ ij.2.val + 1 = ij.1.val) ∨
  (m ≤ ij.1.val ∧ ij.2.val = ij.1.val) ∨
  (ij.1.val = 0 ∧ ij.2.val = 2 * m - 2)

private instance (m : ℕ) : DecidablePred (edgeEven m) :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _))


private lemma edgeEven_card (m : ℕ) (hm : 3 ≤ m) :
    (Finset.univ.filter (edgeEven m)).card = 3 * (2 * m) := by
  classical
  let sB : Finset (Fin (2 * m) × Fin (2 * m)) :=
    Finset.univ.image (fun i : Fin (2 * m) => (i, ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩))
  let sC : Finset (Fin (2 * m) × Fin (2 * m)) :=
    (Finset.univ.filter (fun i : Fin (2 * m) => i.val ≠ m - 2)).image
      (fun i : Fin (2 * m) => (i, ⟨(i.val + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩))
  let sD : Finset (Fin (2 * m) × Fin (2 * m)) :=
    (Finset.univ.filter (fun i : Fin (2 * m) => 1 ≤ i.val ∧ i.val ≤ m)).image
      (fun i : Fin (2 * m) => (i, ⟨i.val - 1, by omega⟩))
  let sA : Finset (Fin (2 * m) × Fin (2 * m)) :=
    (Finset.univ.filter (fun i : Fin (2 * m) => m ≤ i.val)).image
      (fun i : Fin (2 * m) => (i, i))
  let sE : Finset (Fin (2 * m) × Fin (2 * m)) :=
    {(⟨0, by omega⟩, ⟨2 * m - 2, by omega⟩)}
  have hB_iff (i j : Fin (2 * m)) :
      (i, j) ∈ sB ↔ j.val = i.val + 1 ∨ (i.val + 1 = 2 * m ∧ j.val = 0) := by
    simp only [sB, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨i', hi, hj⟩
      have h := (mod_eq_iff_two (n := 2 * m) (x := i'.val + 1) (c := j.val) (by omega) j.isLt).mp hj
      omega
    · intro h
      refine ⟨i, rfl, ?_⟩
      exact (mod_eq_iff_two (n := 2 * m) (x := i.val + 1) (c := j.val) (by omega) j.isLt).mpr (by omega)
  have hC_iff (i j : Fin (2 * m)) :
      (i, j) ∈ sC ↔ i.val ≠ m - 2 ∧ (j.val = i.val + 2 ∨ i.val + 2 = 2 * m + j.val) := by
    simp only [sC, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨i', hne, hi, hj⟩
      have h := (mod_eq_iff_two (n := 2 * m) (x := i'.val + 2) (c := j.val) (by omega) j.isLt).mp hj
      exact ⟨by omega, by omega⟩
    · rintro ⟨hne, h⟩
      refine ⟨i, hne, rfl, ?_⟩
      exact (mod_eq_iff_two (n := 2 * m) (x := i.val + 2) (c := j.val) (by omega) j.isLt).mpr (by omega)
  have hD_iff (i j : Fin (2 * m)) :
      (i, j) ∈ sD ↔ 1 ≤ i.val ∧ i.val ≤ m ∧ j.val + 1 = i.val := by
    simp only [sD, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨i', ⟨h1, h2⟩, hi, hj⟩; omega
    · rintro ⟨h1, h2, hj⟩; exact ⟨i, ⟨h1, h2⟩, rfl, by omega⟩
  have hA_iff (i j : Fin (2 * m)) :
      (i, j) ∈ sA ↔ m ≤ i.val ∧ j.val = i.val := by
    simp only [sA, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨i', h1, hi, hj⟩; exact ⟨by omega, by omega⟩
    · rintro ⟨h1, hj⟩; exact ⟨i, h1, rfl, hj.symm⟩
  have hE_iff (i j : Fin (2 * m)) :
      (i, j) ∈ sE ↔ i.val = 0 ∧ j.val = 2 * m - 2 := by
    simp only [sE, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
  have hunion : Finset.univ.filter (edgeEven m) = sB ∪ sC ∪ sD ∪ sA ∪ sE := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeEven, Finset.mem_union,
      hB_iff, hC_iff, hD_iff, hA_iff, hE_iff]
    tauto
  have dBC : Disjoint sB sC := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
    rw [hB_iff] at h1; rw [hC_iff] at h2; omega
  have dBCD : Disjoint (sB ∪ sC) sD := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
    rw [hD_iff] at h2
    rcases Finset.mem_union.mp h1 with hB | hC
    · rw [hB_iff] at hB; omega
    · rw [hC_iff] at hC; omega
  have dBCDA : Disjoint (sB ∪ sC ∪ sD) sA := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
    rw [hA_iff] at h2
    rcases Finset.mem_union.mp h1 with hBC | hD
    · rcases Finset.mem_union.mp hBC with hB | hC
      · rw [hB_iff] at hB; omega
      · rw [hC_iff] at hC; omega
    · rw [hD_iff] at hD; omega
  have dBCDAE : Disjoint (sB ∪ sC ∪ sD ∪ sA) sE := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
    rw [hE_iff] at h2
    rcases Finset.mem_union.mp h1 with hBCD | hA
    · rcases Finset.mem_union.mp hBCD with hBC | hD
      · rcases Finset.mem_union.mp hBC with hB | hC
        · rw [hB_iff] at hB; omega
        · rw [hC_iff] at hC; omega
      · rw [hD_iff] at hD; omega
    · rw [hA_iff] at hA; omega
  have cB : sB.card = 2 * m := by
    rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]; simp
  have cC : sC.card = 2 * m - 1 := by
    rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
    have heq : Finset.univ.filter (fun i : Fin (2 * m) => i.val ≠ m - 2) =
        Finset.univ.erase ⟨m - 2, by omega⟩ := by ext i; simp [Fin.ext_iff]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have cD : sD.card = m := by
    rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
    let f : Fin m → Fin (2 * m) := fun k => ⟨k.val + 1, by omega⟩
    have hf : Function.Injective f := fun x y h => by
      ext; have := congrArg Fin.val h; dsimp [f] at this; omega
    have heq : Finset.univ.filter (fun i : Fin (2 * m) => 1 ≤ i.val ∧ i.val ≤ m) =
        Finset.univ.image f := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff, f]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨⟨i.val - 1, by omega⟩, by dsimp; omega⟩
      · rintro ⟨k, hk⟩; omega
    rw [heq, Finset.card_image_of_injective _ hf, Finset.card_fin]
  have cA : sA.card = m := by
    rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
    let f : Fin m → Fin (2 * m) := fun k => ⟨k.val + m, by omega⟩
    have hf : Function.Injective f := fun x y h => by
      ext; have := congrArg Fin.val h; dsimp [f] at this; omega
    have heq : Finset.univ.filter (fun i : Fin (2 * m) => m ≤ i.val) = Finset.univ.image f := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff, f]
      constructor
      · intro h1; exact ⟨⟨i.val - m, by omega⟩, by dsimp; omega⟩
      · rintro ⟨k, hk⟩; omega
    rw [heq, Finset.card_image_of_injective _ hf, Finset.card_fin]
  have cE : sE.card = 1 := Finset.card_singleton _
  rw [hunion, Finset.card_union_of_disjoint dBCDAE, Finset.card_union_of_disjoint dBCDA,
    Finset.card_union_of_disjoint dBCD, Finset.card_union_of_disjoint dBC, cB, cC, cD, cA, cE]
  omega


private def eIdx (m : ℕ) (hm : 3 ≤ m) (k : ℕ) : Fin (2 * m) :=
  ⟨k % (2 * m), Nat.mod_lt _ (by omega)⟩

private lemma eIdx_lt {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : k < 2 * m) :
    (eIdx m hm k).val = k := Nat.mod_eq_of_lt hk

private lemma eIdx_sub {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (h1 : 2 * m ≤ k) (h2 : k < 4 * m) :
    (eIdx m hm k).val = k - 2 * m := mod_eq_sub_of_lt h1 (by omega)

private lemma eIdx_val_cases {m : ℕ} (hm : 3 ≤ m) (k : ℕ) (hk : k < 4 * m) :
    (k < 2 * m ∧ (eIdx m hm k).val = k) ∨ (2 * m ≤ k ∧ (eIdx m hm k).val = k - 2 * m) := by
  by_cases h : k < 2 * m
  · exact Or.inl ⟨h, eIdx_lt hm h⟩
  · exact Or.inr ⟨by omega, eIdx_sub hm (by omega) hk⟩

private lemma eIdx_eq_add {m : ℕ} (hm : 3 ≤ m) {x y : ℕ} (h : x = y + 2 * m) :
    eIdx m hm x = eIdx m hm y := by
  ext; simp [eIdx, h]

private lemma zmod_add_eq_even {m : ℕ} (hm : 3 ≤ m) (i j : Fin (2 * m)) (c : ℕ) (hc : c < 2 * m) :
    ((i.val : ZMod (2 * m)) + (j.val : ZMod (2 * m)) = (c : ZMod (2 * m))) ↔
      i.val + j.val = c ∨ i.val + j.val = 2 * m + c := by
  let _ : NeZero (2 * m) := ⟨by omega⟩
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hc]
  exact mod_eq_iff_two (by omega) hc

private def eB (m : ℕ) (hm : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ) (k : ℕ) : ℂ :=
  w (eIdx m hm k, eIdx m hm (k + 1))

private def eC (m : ℕ) (hm : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ) (k : ℕ) : ℂ :=
  w (eIdx m hm k, eIdx m hm (k + 2))

private def eD (m : ℕ) (hm : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ) (k : ℕ) : ℂ :=
  w (eIdx m hm k, eIdx m hm (k - 1))

private def eA (m : ℕ) (hm : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ) (k : ℕ) : ℂ :=
  w (eIdx m hm k, eIdx m hm k)

private def eEx (m : ℕ) (hm : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ) : ℂ :=
  w (eIdx m hm 0, eIdx m hm (2 * m - 2))

private lemma eB_per {m : ℕ} (hm : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ) (k : ℕ) :
    eB m hm w (k + 2 * m) = eB m hm w k := by
  simp only [eB, eIdx, Nat.add_mod_right, show k + 2 * m + 1 = (k + 1) + 2 * m by omega]

private lemma eC_per {m : ℕ} (hm : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ) (k : ℕ) :
    eC m hm w (k + 2 * m) = eC m hm w k := by
  simp only [eC, eIdx, Nat.add_mod_right, show k + 2 * m + 2 = (k + 2) + 2 * m by omega]

-- Part 3a: Row equations
private lemma even_row_eqs {m : ℕ} (hm : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ)
    (hoff : ∀ ij, ¬edgeEven m ij → w ij = 0)
    (hrow : ∀ i, ∑ j, w (i, j) = 0) :
    (eB m hm w 0 + eC m hm w 0 + eEx m hm w = 0) ∧
    (∀ i, 1 ≤ i → i ≤ m - 1 → i ≠ m - 2 → eD m hm w i + eB m hm w i + eC m hm w i = 0) ∧
    (eD m hm w (m - 2) + eB m hm w (m - 2) = 0) ∧
    (eA m hm w m + eD m hm w m + eB m hm w m + eC m hm w m = 0) ∧
    (∀ i, m + 1 ≤ i → i ≤ 2 * m - 1 → eA m hm w i + eB m hm w i + eC m hm w i = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := hrow (eIdx m hm 0)
    have hs := sum_eq_three (fun j => w (eIdx m hm 0, j))
      (eIdx m hm 1) (eIdx m hm 2) (eIdx m hm (2 * m - 2))
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (fun j h1 h2 h3 => hoff (eIdx m hm 0, j) (by
        have h1' : j.val ≠ 1 := fun e => h1 (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have h2' : j.val ≠ 2 := fun e => h2 (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have h3' : j.val ≠ 2 * m - 2 := fun e => h3 (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        simp only [edgeEven, eIdx_lt hm (show 0 < 2 * m by omega)]; omega))
    rw [hs] at h; exact h
  · intro i h1 h2 hne
    have h := hrow (eIdx m hm i)
    have hs := sum_eq_three (fun j => w (eIdx m hm i, j))
      (eIdx m hm (i - 1)) (eIdx m hm (i + 1)) (eIdx m hm (i + 2))
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (fun j ha hb hc => hoff (eIdx m hm i, j) (by
        have ha' : j.val ≠ i - 1 := fun e => ha (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hb' : j.val ≠ i + 1 := fun e => hb (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hc' : j.val ≠ i + 2 := fun e => hc (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        simp only [edgeEven, eIdx_lt hm (show i < 2 * m by omega)]; omega))
    rw [hs] at h; exact h
  · have h := hrow (eIdx m hm (m - 2))
    have hs := sum_eq_two (fun j => w (eIdx m hm (m - 2), j))
      (eIdx m hm (m - 3)) (eIdx m hm (m - 1))
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (fun j ha hb => hoff (eIdx m hm (m - 2), j) (by
        have ha' : j.val ≠ m - 3 := fun e => ha (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hb' : j.val ≠ m - 1 := fun e => hb (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        simp only [edgeEven, eIdx_lt hm (show m - 2 < 2 * m by omega)]; omega))
    rw [hs] at h
    have e1 : eIdx m hm (m - 2 - 1) = eIdx m hm (m - 3) := congrArg (eIdx m hm) (by omega)
    have e2 : eIdx m hm (m - 2 + 1) = eIdx m hm (m - 1) := congrArg (eIdx m hm) (by omega)
    simpa only [eD, eB, e1, e2] using h
  · have h := hrow (eIdx m hm m)
    have hs := sum_eq_four (fun j => w (eIdx m hm m, j))
      (eIdx m hm m) (eIdx m hm (m - 1)) (eIdx m hm (m + 1)) (eIdx m hm (m + 2))
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (fun j ha hb hc hd => hoff (eIdx m hm m, j) (by
        have ha' : j.val ≠ m := fun e => ha (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hb' : j.val ≠ m - 1 := fun e => hb (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hc' : j.val ≠ m + 1 := fun e => hc (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hd' : j.val ≠ m + 2 := fun e => hd (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        simp only [edgeEven, eIdx_lt hm (show m < 2 * m by omega)]; omega))
    rw [hs] at h; exact h
  · intro i h1 h2
    have h := hrow (eIdx m hm i)
    have hs := sum_eq_three (fun j => w (eIdx m hm i, j))
      (eIdx m hm i) (eIdx m hm (i + 1)) (eIdx m hm (i + 2))
      (by intro e; have := congrArg Fin.val e
          rcases eIdx_val_cases hm (i + 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
            rw [eIdx_lt hm (by omega), h'] at this <;> omega)
      (by intro e; have := congrArg Fin.val e
          rcases eIdx_val_cases hm (i + 2) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
            rw [eIdx_lt hm (by omega), h'] at this <;> omega)
      (by intro e; have := congrArg Fin.val e
          rcases eIdx_val_cases hm (i + 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
          rcases eIdx_val_cases hm (i + 2) (by omega) with ⟨_, h''⟩ | ⟨_, h''⟩ <;>
            rw [h', h''] at this <;> omega)
      (fun j ha hb hc => hoff (eIdx m hm i, j) (by
        have ha' : j.val ≠ (eIdx m hm i).val := fun e => ha (Fin.ext e)
        have hb' : j.val ≠ (eIdx m hm (i + 1)).val := fun e => hb (Fin.ext e)
        have hc' : j.val ≠ (eIdx m hm (i + 2)).val := fun e => hc (Fin.ext e)
        rw [eIdx_lt hm (by omega)] at ha'
        rcases eIdx_val_cases hm (i + 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
        rcases eIdx_val_cases hm (i + 2) (by omega) with ⟨_, h''⟩ | ⟨_, h''⟩ <;>
        · rw [h'] at hb'; rw [h''] at hc'
          simp only [edgeEven, eIdx_lt hm (show i < 2 * m by omega)]; omega))
    rw [hs] at h; exact h

-- Part 3b: Column equations
private lemma even_col_eqs {m : ℕ} (hm : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ)
    (hoff : ∀ ij, ¬edgeEven m ij → w ij = 0)
    (hcol : ∀ j, ∑ i, w (i, j) = 0) :
    (∀ j, j ≤ m - 1 → eD m hm w (j + 1) + eB m hm w (j + 2 * m - 1) + eC m hm w (j + 2 * m - 2) = 0) ∧
    (eA m hm w m + eB m hm w (m - 1) = 0) ∧
    (∀ j, m + 1 ≤ j → j ≤ 2 * m - 1 → j ≠ 2 * m - 2 →
      eA m hm w j + eB m hm w (j - 1) + eC m hm w (j - 2) = 0) ∧
    (eA m hm w (2 * m - 2) + eB m hm w (2 * m - 3) + eC m hm w (2 * m - 4) + eEx m hm w = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have h := hcol (eIdx m hm j)
    have hs := sum_eq_three (fun i => w (i, eIdx m hm j))
      (eIdx m hm (j + 1)) (eIdx m hm (j + 2 * m - 1)) (eIdx m hm (j + 2 * m - 2))
      (by intro e; have := congrArg Fin.val e
          rcases eIdx_val_cases hm (j + 2 * m - 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
            rw [eIdx_lt hm (by omega), h'] at this <;> omega)
      (by intro e; have := congrArg Fin.val e
          rcases eIdx_val_cases hm (j + 2 * m - 2) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
            rw [eIdx_lt hm (by omega), h'] at this <;> omega)
      (by intro e; have := congrArg Fin.val e
          rcases eIdx_val_cases hm (j + 2 * m - 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
          rcases eIdx_val_cases hm (j + 2 * m - 2) (by omega) with ⟨_, h''⟩ | ⟨_, h''⟩ <;>
            rw [h', h''] at this <;> omega)
      (fun i ha hb hc => hoff (i, eIdx m hm j) (by
        have ha' : i.val ≠ (eIdx m hm (j + 1)).val := fun e => ha (Fin.ext e)
        have hb' : i.val ≠ (eIdx m hm (j + 2 * m - 1)).val := fun e => hb (Fin.ext e)
        have hc' : i.val ≠ (eIdx m hm (j + 2 * m - 2)).val := fun e => hc (Fin.ext e)
        rw [eIdx_lt hm (by omega)] at ha'
        rcases eIdx_val_cases hm (j + 2 * m - 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
        rcases eIdx_val_cases hm (j + 2 * m - 2) (by omega) with ⟨_, h''⟩ | ⟨_, h''⟩ <;>
        · rw [h'] at hb'; rw [h''] at hc'
          simp only [edgeEven, eIdx_lt hm (show j < 2 * m by omega)]; omega))
    rw [hs] at h
    have e1 : eIdx m hm (j + 1 - 1) = eIdx m hm j := congrArg (eIdx m hm) (by omega)
    have e2 : eIdx m hm (j + 2 * m - 1 + 1) = eIdx m hm j := eIdx_eq_add hm (by omega)
    have e3 : eIdx m hm (j + 2 * m - 2 + 2) = eIdx m hm j := eIdx_eq_add hm (by omega)
    simpa only [eD, eB, eC, e1, e2, e3] using h
  · have h := hcol (eIdx m hm m)
    have hs := sum_eq_two (fun i => w (i, eIdx m hm m)) (eIdx m hm m) (eIdx m hm (m - 1))
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (fun i ha hb => hoff (i, eIdx m hm m) (by
        have ha' : i.val ≠ m := fun e => ha (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hb' : i.val ≠ m - 1 := fun e => hb (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        simp only [edgeEven, eIdx_lt hm (show m < 2 * m by omega)]; omega))
    rw [hs] at h
    have e1 : eIdx m hm (m - 1 + 1) = eIdx m hm m := congrArg (eIdx m hm) (by omega)
    simpa only [eA, eB, e1] using h
  · intro j h1 h2 hne
    have h := hcol (eIdx m hm j)
    have hs := sum_eq_three (fun i => w (i, eIdx m hm j))
      (eIdx m hm j) (eIdx m hm (j - 1)) (eIdx m hm (j - 2))
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (fun i ha hb hc => hoff (i, eIdx m hm j) (by
        have ha' : i.val ≠ j := fun e => ha (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hb' : i.val ≠ j - 1 := fun e => hb (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hc' : i.val ≠ j - 2 := fun e => hc (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        simp only [edgeEven, eIdx_lt hm (show j < 2 * m by omega)]; omega))
    rw [hs] at h
    have e1 : eIdx m hm (j - 1 + 1) = eIdx m hm j := congrArg (eIdx m hm) (by omega)
    have e2 : eIdx m hm (j - 2 + 2) = eIdx m hm j := congrArg (eIdx m hm) (by omega)
    simpa only [eA, eB, eC, e1, e2] using h
  · have h := hcol (eIdx m hm (2 * m - 2))
    have hs := sum_eq_four (fun i => w (i, eIdx m hm (2 * m - 2)))
      (eIdx m hm (2 * m - 2)) (eIdx m hm (2 * m - 3)) (eIdx m hm (2 * m - 4)) (eIdx m hm 0)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (fun i ha hb hc hd => hoff (i, eIdx m hm (2 * m - 2)) (by
        have ha' : i.val ≠ 2 * m - 2 := fun e => ha (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hb' : i.val ≠ 2 * m - 3 := fun e => hb (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hc' : i.val ≠ 2 * m - 4 := fun e => hc (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        have hd' : i.val ≠ 0 := fun e => hd (Fin.ext (by rw [e, eIdx_lt hm (by omega)]))
        simp only [edgeEven, eIdx_lt hm (show 2 * m - 2 < 2 * m by omega)]; omega))
    rw [hs] at h
    have e1 : eIdx m hm (2 * m - 3 + 1) = eIdx m hm (2 * m - 2) := congrArg (eIdx m hm) (by omega)
    have e2 : eIdx m hm (2 * m - 4 + 2) = eIdx m hm (2 * m - 2) := congrArg (eIdx m hm) (by omega)
    simpa only [eA, eB, eC, eEx, e1, e2] using h

-- Part 3c: Color equations
private lemma even_color_eqs {m : ℕ} (hm : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ)
    (hoff : ∀ ij, ¬edgeEven m ij → w ij = 0)
    (hcolor : ∀ c : ZMod (2 * m), (∑ ij : Fin (2 * m) × Fin (2 * m),
      if (ij.1.val : ZMod (2 * m)) + (ij.2.val : ZMod (2 * m)) = c then w ij else 0) = 0) :
    (∀ t, t ≤ m - 1 → eB m hm w t + eB m hm w (t + m) + eD m hm w (t + 1) = 0) ∧
    (∀ t, t ≤ m - 2 → eC m hm w (t + 2 * m - 1) + eC m hm w (t + m - 1) + eA m hm w (t + m) = 0) ∧
    (eEx m hm w + eC m hm w (2 * m - 2) + eA m hm w (2 * m - 1) = 0) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have h := hcolor ((2 * t + 1 : ℕ) : ZMod (2 * m))
    have hs := sum_eq_three
      (fun ij : Fin (2 * m) × Fin (2 * m) =>
        if (ij.1.val : ZMod (2 * m)) + (ij.2.val : ZMod (2 * m)) = ((2 * t + 1 : ℕ) : ZMod (2 * m))
        then w ij else 0)
      (eIdx m hm t, eIdx m hm (t + 1)) (eIdx m hm (t + m), eIdx m hm (t + m + 1))
      (eIdx m hm (t + 1), eIdx m hm t)
      (by intro e; have := congrArg (fun p => p.1.val) e
          rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg (fun p => p.1.val) e
          rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg (fun p => p.1.val) e
          rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (fun ij ha hb hc => by
        split_ifs with hcond
        · apply hoff ij
          rw [zmod_add_eq_even hm ij.1 ij.2 (2 * t + 1) (by omega)] at hcond
          have ha' : ij.1.val ≠ t ∨ ij.2.val ≠ t + 1 := by
            by_contra h'; push Not at h'
            exact ha (Prod.ext (Fin.ext (by rw [h'.1, eIdx_lt hm (by omega)]))
                               (Fin.ext (by rw [h'.2, eIdx_lt hm (by omega)])))
          have hc' : ij.1.val ≠ t + 1 ∨ ij.2.val ≠ t := by
            by_contra h'; push Not at h'
            exact hc (Prod.ext (Fin.ext (by rw [h'.1, eIdx_lt hm (by omega)]))
                               (Fin.ext (by rw [h'.2, eIdx_lt hm (by omega)])))
          have hb' : ij.1.val ≠ t + m ∨ ij.2.val ≠ (eIdx m hm (t + m + 1)).val := by
            by_contra h'; push Not at h'
            exact hb (Prod.ext (Fin.ext (by rw [h'.1, eIdx_lt hm (by omega)])) (Fin.ext h'.2))
          rcases eIdx_val_cases hm (t + m + 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
          · rw [h'] at hb'; simp only [edgeEven]; omega
        · rfl)
    rw [hs] at h
    have c1 : ((eIdx m hm t).val : ZMod (2 * m)) + ((eIdx m hm (t + 1)).val : ZMod (2 * m)) =
        ((2 * t + 1 : ℕ) : ZMod (2 * m)) := by
      rw [zmod_add_eq_even hm _ _ (2 * t + 1) (by omega), eIdx_lt hm (by omega), eIdx_lt hm (by omega)]
      omega
    have c2 : ((eIdx m hm (t + m)).val : ZMod (2 * m)) + ((eIdx m hm (t + m + 1)).val : ZMod (2 * m)) =
        ((2 * t + 1 : ℕ) : ZMod (2 * m)) := by
      rw [zmod_add_eq_even hm _ _ (2 * t + 1) (by omega), eIdx_lt hm (k := t + m) (by omega)]
      rcases eIdx_val_cases hm (t + m + 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [h'] <;> omega
    have c3 : ((eIdx m hm (t + 1)).val : ZMod (2 * m)) + ((eIdx m hm t).val : ZMod (2 * m)) =
        ((2 * t + 1 : ℕ) : ZMod (2 * m)) := by
      rw [zmod_add_eq_even hm _ _ (2 * t + 1) (by omega), eIdx_lt hm (by omega), eIdx_lt hm (by omega)]
      omega
    simp only [c1, c2, c3, ↓reduceIte] at h
    have e3 : eIdx m hm (t + 1 - 1) = eIdx m hm t := congrArg (eIdx m hm) (by omega)
    simpa only [eB, eD, e3] using h
  · intro t ht
    have h := hcolor ((2 * t : ℕ) : ZMod (2 * m))
    have hs := sum_eq_three
      (fun ij : Fin (2 * m) × Fin (2 * m) =>
        if (ij.1.val : ZMod (2 * m)) + (ij.2.val : ZMod (2 * m)) = ((2 * t : ℕ) : ZMod (2 * m))
        then w ij else 0)
      (eIdx m hm (t + 2 * m - 1), eIdx m hm (t + 1))
      (eIdx m hm (t + m - 1), eIdx m hm (t + m + 1))
      (eIdx m hm (t + m), eIdx m hm (t + m))
      (by intro e; have := congrArg (fun p => p.1.val) e
          rcases eIdx_val_cases hm (t + 2 * m - 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
            rw [h', eIdx_lt hm (by omega)] at this <;> omega)
      (by intro e; have := congrArg (fun p => p.1.val) e
          rcases eIdx_val_cases hm (t + 2 * m - 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
            rw [h', eIdx_lt hm (by omega)] at this <;> omega)
      (by intro e; have := congrArg (fun p => p.1.val) e
          rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (fun ij ha hb hc => by
        split_ifs with hcond
        · apply hoff ij
          rw [zmod_add_eq_even hm ij.1 ij.2 (2 * t) (by omega)] at hcond
          have ha' : ij.1.val ≠ (eIdx m hm (t + 2 * m - 1)).val ∨ ij.2.val ≠ t + 1 := by
            by_contra h'; push Not at h'
            exact ha (Prod.ext (Fin.ext h'.1) (Fin.ext (by rw [h'.2, eIdx_lt hm (by omega)])))
          have hb' : ij.1.val ≠ t + m - 1 ∨ ij.2.val ≠ t + m + 1 := by
            by_contra h'; push Not at h'
            exact hb (Prod.ext (Fin.ext (by rw [h'.1, eIdx_lt hm (by omega)]))
                               (Fin.ext (by rw [h'.2, eIdx_lt hm (by omega)])))
          have hc' : ij.1.val ≠ t + m ∨ ij.2.val ≠ t + m := by
            by_contra h'; push Not at h'
            exact hc (Prod.ext (Fin.ext (by rw [h'.1, eIdx_lt hm (by omega)]))
                               (Fin.ext (by rw [h'.2, eIdx_lt hm (by omega)])))
          rcases eIdx_val_cases hm (t + 2 * m - 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
          · rw [h'] at ha'; simp only [edgeEven]; omega
        · rfl)
    rw [hs] at h
    have c1 : ((eIdx m hm (t + 2 * m - 1)).val : ZMod (2 * m)) +
        ((eIdx m hm (t + 1)).val : ZMod (2 * m)) = ((2 * t : ℕ) : ZMod (2 * m)) := by
      rw [zmod_add_eq_even hm _ _ (2 * t) (by omega), eIdx_lt hm (k := t + 1) (by omega)]
      rcases eIdx_val_cases hm (t + 2 * m - 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [h'] <;> omega
    have c2 : ((eIdx m hm (t + m - 1)).val : ZMod (2 * m)) +
        ((eIdx m hm (t + m + 1)).val : ZMod (2 * m)) = ((2 * t : ℕ) : ZMod (2 * m)) := by
      rw [zmod_add_eq_even hm _ _ (2 * t) (by omega),
        eIdx_lt hm (k := t + m - 1) (by omega), eIdx_lt hm (k := t + m + 1) (by omega)]
      omega
    have c3 : ((eIdx m hm (t + m)).val : ZMod (2 * m)) +
        ((eIdx m hm (t + m)).val : ZMod (2 * m)) = ((2 * t : ℕ) : ZMod (2 * m)) := by
      rw [zmod_add_eq_even hm _ _ (2 * t) (by omega), eIdx_lt hm (k := t + m) (by omega)]
      omega
    simp only [c1, c2, c3, ↓reduceIte] at h
    have e1 : eIdx m hm (t + 2 * m - 1 + 2) = eIdx m hm (t + 1) := eIdx_eq_add hm (by omega)
    have e2 : eIdx m hm (t + m - 1 + 2) = eIdx m hm (t + m + 1) := congrArg (eIdx m hm) (by omega)
    simpa only [eC, eA, e1, e2] using h
  · have h := hcolor ((2 * m - 2 : ℕ) : ZMod (2 * m))
    have hs := sum_eq_three
      (fun ij : Fin (2 * m) × Fin (2 * m) =>
        if (ij.1.val : ZMod (2 * m)) + (ij.2.val : ZMod (2 * m)) = ((2 * m - 2 : ℕ) : ZMod (2 * m))
        then w ij else 0)
      (eIdx m hm 0, eIdx m hm (2 * m - 2)) (eIdx m hm (2 * m - 2), eIdx m hm 0)
      (eIdx m hm (2 * m - 1), eIdx m hm (2 * m - 1))
      (by intro e; have := congrArg (fun p => p.1.val) e
          rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg (fun p => p.1.val) e
          rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (by intro e; have := congrArg (fun p => p.1.val) e
          rw [eIdx_lt hm (by omega), eIdx_lt hm (by omega)] at this; omega)
      (fun ij ha hb hc => by
        split_ifs with hcond
        · apply hoff ij
          rw [zmod_add_eq_even hm ij.1 ij.2 (2 * m - 2) (by omega)] at hcond
          have ha' : ij.1.val ≠ 0 ∨ ij.2.val ≠ 2 * m - 2 := by
            by_contra h'; push Not at h'
            exact ha (Prod.ext (Fin.ext (by rw [h'.1, eIdx_lt hm (by omega)]))
                               (Fin.ext (by rw [h'.2, eIdx_lt hm (by omega)])))
          have hb' : ij.1.val ≠ 2 * m - 2 ∨ ij.2.val ≠ 0 := by
            by_contra h'; push Not at h'
            exact hb (Prod.ext (Fin.ext (by rw [h'.1, eIdx_lt hm (by omega)]))
                               (Fin.ext (by rw [h'.2, eIdx_lt hm (by omega)])))
          have hc' : ij.1.val ≠ 2 * m - 1 ∨ ij.2.val ≠ 2 * m - 1 := by
            by_contra h'; push Not at h'
            exact hc (Prod.ext (Fin.ext (by rw [h'.1, eIdx_lt hm (by omega)]))
                               (Fin.ext (by rw [h'.2, eIdx_lt hm (by omega)])))
          simp only [edgeEven]; omega
        · rfl)
    rw [hs] at h
    have c1 : ((eIdx m hm 0).val : ZMod (2 * m)) + ((eIdx m hm (2 * m - 2)).val : ZMod (2 * m)) =
        ((2 * m - 2 : ℕ) : ZMod (2 * m)) := by
      rw [zmod_add_eq_even hm _ _ (2 * m - 2) (by omega),
        eIdx_lt hm (k := 0) (by omega), eIdx_lt hm (k := 2 * m - 2) (by omega)]
      omega
    have c2 : ((eIdx m hm (2 * m - 2)).val : ZMod (2 * m)) + ((eIdx m hm 0).val : ZMod (2 * m)) =
        ((2 * m - 2 : ℕ) : ZMod (2 * m)) := by
      rw [zmod_add_eq_even hm _ _ (2 * m - 2) (by omega),
        eIdx_lt hm (k := 2 * m - 2) (by omega), eIdx_lt hm (k := 0) (by omega)]
      omega
    have c3 : ((eIdx m hm (2 * m - 1)).val : ZMod (2 * m)) + ((eIdx m hm (2 * m - 1)).val : ZMod (2 * m)) =
        ((2 * m - 2 : ℕ) : ZMod (2 * m)) := by
      rw [zmod_add_eq_even hm _ _ (2 * m - 2) (by omega), eIdx_lt hm (k := 2 * m - 1) (by omega)]
      omega
    simp only [c1, c2, c3, ↓reduceIte] at h
    have e2 : eIdx m hm (2 * m - 2 + 2) = eIdx m hm 0 := eIdx_eq_add hm (by omega)
    simpa only [eEx, eC, eA, e2] using h

-- Part 3d: Solve A, D, B, C in terms of alpha = ex and beta = A m
private lemma even_solve_AD {m : ℕ} (hm : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ)
    (hoff : ∀ ij, ¬edgeEven m ij → w ij = 0)
    (hrow : ∀ i, ∑ j, w (i, j) = 0)
    (hcol : ∀ j, ∑ i, w (i, j) = 0)
    (hcolor : ∀ c : ZMod (2 * m), (∑ ij : Fin (2 * m) × Fin (2 * m),
      if (ij.1.val : ZMod (2 * m)) + (ij.2.val : ZMod (2 * m)) = c then w ij else 0) = 0) :
    let α := eEx m hm w
    let β := eA m hm w m
    (∀ j, m ≤ j → j ≤ 2 * m - 1 → eA m hm w j = β) ∧
    (eD m hm w m = α + β) ∧
    (eD m hm w (m - 1) = α + β) ∧
    (∀ t, 1 ≤ t → t ≤ m - 2 → eD m hm w t = 2 * α + β) := by
  obtain ⟨hrow0, hrow_mid, hrow_m2, hrow_m, hrow_hi⟩ := even_row_eqs hm w hoff hrow
  obtain ⟨hcol_lo, hcol_m, hcol_hi, hcol_2m2⟩ := even_col_eqs hm w hoff hcol
  obtain ⟨hodd_col, heven_col, heven_col_last⟩ := even_color_eqs hm w hoff hcolor
  set B := eB m hm w
  set C := eC m hm w
  set D := eD m hm w
  set A := eA m hm w
  set ex := eEx m hm w
  have hRP_mid (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ m - 3) :
      D t - D (t + 1) + A (t + m) - A (t + m + 1) = 0 := by
    have hr1 := hrow_mid t h1 (by omega) (by omega)
    have hr2 := hrow_hi (t + m) (by omega) (by omega)
    have ho := hodd_col t (by omega)
    have he := heven_col (t + 1) (by omega)
    have he1 : C (t + 1 + 2 * m - 1) = C t := by
      dsimp only [C]; rw [show t + 1 + 2 * m - 1 = t + 2 * m by omega, eC_per]
    have he2 : C (t + 1 + m - 1) = C (t + m) := by congr 1; omega
    have he3 : A (t + 1 + m) = A (t + m + 1) := by congr 1; omega
    rw [he1, he2, he3] at he
    linear_combination hr1 + hr2 - ho - he
  have hRP_m2 : D (m - 2) - D (m - 1) + A (2 * m - 2) - A (2 * m - 1) - ex = 0 := by
    have hr2 := hrow_hi (2 * m - 2) (by omega) (by omega)
    have ho := hodd_col (m - 2) (by omega)
    rw [show m - 2 + m = 2 * m - 2 by omega, show m - 2 + 1 = m - 1 by omega] at ho
    linear_combination hrow_m2 + hr2 - ho - heven_col_last
  have hRP_m1 : D (m - 1) - D m + A (2 * m - 1) - A m = 0 := by
    have hr1 := hrow_mid (m - 1) (by omega) (by omega) (by omega)
    have hr2 := hrow_hi (2 * m - 1) (by omega) (by omega)
    have ho := hodd_col (m - 1) (by omega)
    have he := heven_col 0 (by omega)
    rw [show m - 1 + m = 2 * m - 1 by omega, show m - 1 + 1 = m by omega] at ho
    rw [show 0 + 2 * m - 1 = 2 * m - 1 by omega, show 0 + m - 1 = m - 1 by omega, Nat.zero_add] at he
    linear_combination hr1 + hr2 - ho - he
  have hCP_mid (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ m - 3) :
      D (t + 1) - D t + A (t + m) - A (t + m - 1) = 0 := by
    have hc1 := hcol_lo t (by omega)
    have hc2 := hcol_hi (t + m) (by omega) (by omega) (by omega)
    have ho := hodd_col (t - 1) (by omega)
    have he := heven_col (t - 1) (by omega)
    have eb1 : B (t + 2 * m - 1) = B (t - 1) := by
      dsimp only [B]; rw [show t + 2 * m - 1 = (t - 1) + 2 * m by omega, eB_per]
    have ec1 : C (t + 2 * m - 2) = C (t - 1 + 2 * m - 1) := by congr 1; omega
    have eb2 : B (t + m - 1) = B (t - 1 + m) := by congr 1; omega
    have ec2 : C (t + m - 2) = C (t - 1 + m - 1) := by congr 1; omega
    have ed : D (t - 1 + 1) = D t := by congr 1; omega
    have ea : A (t - 1 + m) = A (t + m - 1) := by congr 1; omega
    rw [eb1, ec1] at hc1; rw [eb2, ec2] at hc2; rw [ed] at ho; rw [ea] at he
    linear_combination hc1 + hc2 - ho - he
  have hCP_m2 : D (m - 1) - D (m - 2) + A (2 * m - 2) - A (2 * m - 3) + ex = 0 := by
    have hc1 := hcol_lo (m - 2) (by omega)
    have ho := hodd_col (m - 3) (by omega)
    have he := heven_col (m - 3) (by omega)
    have ed1 : D (m - 2 + 1) = D (m - 1) := by congr 1; omega
    have eb1 : B (m - 2 + 2 * m - 1) = B (m - 3) := by
      dsimp only [B]; rw [show m - 2 + 2 * m - 1 = (m - 3) + 2 * m by omega, eB_per]
    have ec1 : C (m - 2 + 2 * m - 2) = C (m - 3 + 2 * m - 1) := by congr 1; omega
    have eb2 : B (m - 3 + m) = B (2 * m - 3) := by congr 1; omega
    have ec2 : C (m - 3 + m - 1) = C (2 * m - 4) := by congr 1; omega
    have ed2 : D (m - 3 + 1) = D (m - 2) := by congr 1; omega
    have ea : A (m - 3 + m) = A (2 * m - 3) := by congr 1; omega
    rw [ed1, eb1, ec1] at hc1; rw [eb2, ed2] at ho; rw [ec2, ea] at he
    linear_combination hc1 + hcol_2m2 - ho - he
  have hCP_m1 : D m - D (m - 1) + A (2 * m - 1) - A (2 * m - 2) = 0 := by
    have hc1 := hcol_lo (m - 1) (by omega)
    have hc2 := hcol_hi (2 * m - 1) (by omega) (by omega) (by omega)
    have ho := hodd_col (m - 2) (by omega)
    have he := heven_col (m - 2) (by omega)
    have ed1 : D (m - 1 + 1) = D m := by congr 1; omega
    have eb1 : B (m - 1 + 2 * m - 1) = B (m - 2) := by
      dsimp only [B]; rw [show m - 1 + 2 * m - 1 = (m - 2) + 2 * m by omega, eB_per]
    have ec1 : C (m - 1 + 2 * m - 2) = C (m - 2 + 2 * m - 1) := by congr 1; omega
    have eb2 : B (2 * m - 1 - 1) = B (m - 2 + m) := by congr 1; omega
    have ec2 : C (2 * m - 1 - 2) = C (m - 2 + m - 1) := by congr 1; omega
    have ed2 : D (m - 2 + 1) = D (m - 1) := by congr 1; omega
    have ea : A (m - 2 + m) = A (2 * m - 2) := by congr 1; omega
    rw [ed1, eb1, ec1] at hc1; rw [eb2, ec2] at hc2; rw [ed2] at ho; rw [ea] at he
    linear_combination hc1 + hc2 - ho - he
  let δ : ℂ := A (m + 1) - A m
  have hA_step (t : ℕ) (ht : t ≤ m - 2) : A (t + m + 1) - A (t + m) = δ := by
    induction t with
    | zero => simp only [Nat.zero_add, δ]
    | succ k ih =>
      have ihk := ih (by omega)
      have hdiff : A (k + 1 + m + 1) - A (k + 1 + m) = A (k + 1 + m) - A (k + 1 + m - 1) := by
        by_cases hk : k + 1 ≤ m - 3
        · linear_combination -hRP_mid (k + 1) (by omega) hk - hCP_mid (k + 1) (by omega) hk
        · have hkm : k + 1 = m - 2 := by omega
          rw [hkm, show m - 2 + m + 1 = 2 * m - 1 by omega,
            show m - 2 + m - 1 = 2 * m - 3 by omega, show m - 2 + m = 2 * m - 2 by omega]
          linear_combination -hRP_m2 - hCP_m2
      rw [hdiff, show k + 1 + m - 1 = k + m by omega, show k + 1 + m = k + m + 1 by omega]
      exact ihk
  have hA_wrap : A m - A (2 * m - 1) = δ := by
    have h1 := hA_step (m - 2) (le_refl _)
    rw [show m - 2 + m + 1 = 2 * m - 1 by omega, show m - 2 + m = 2 * m - 2 by omega] at h1
    linear_combination h1 - hRP_m1 - hCP_m1
  have hA_lin (t : ℕ) (ht : t ≤ m - 1) : A (t + m) = A m + (t : ℂ) * δ := by
    induction t with
    | zero => simp
    | succ k ih =>
      have ihk := ih (by omega)
      have hs := hA_step k (by omega)
      rw [show k + 1 + m = k + m + 1 by omega]
      push_cast
      linear_combination ihk + hs
  have hδ0 : δ = 0 := by
    have hlast := hA_lin (m - 1) (le_refl _)
    rw [show m - 1 + m = 2 * m - 1 by omega] at hlast
    have hmδ : (m : ℂ) * δ = 0 := by
      have hcast : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
      linear_combination -hlast - hA_wrap - congrArg (· * δ) hcast
    exact (mul_eq_zero.mp hmδ).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  let β : ℂ := A m
  let α : ℂ := ex
  have hA_eq (j : ℕ) (h1 : m ≤ j) (h2 : j ≤ 2 * m - 1) : A j = β := by
    have := hA_lin (j - m) (by omega)
    rw [show j - m + m = j by omega, hδ0, mul_zero, add_zero] at this
    exact this
  let d : ℂ := D m
  have hD_m1 : D (m - 1) = d := by
    linear_combination hRP_m1 - hA_eq (2 * m - 1) (by omega) (by omega)
  have hD_m2 : D (m - 2) = d + α := by
    linear_combination hRP_m2 + hD_m1 - hA_eq (2 * m - 2) (by omega) (by omega) +
      hA_eq (2 * m - 1) (by omega) (by omega)
  have hD_lo (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ m - 2) : D t = d + α := by
    have hstep (k : ℕ) (hk : k ≤ m - 3) : D (m - 2 - k) = d + α := by
      induction k with
      | zero => simpa using hD_m2
      | succ j ih =>
        have ihj := ih (by omega)
        have hr := hRP_mid (m - 2 - (j + 1)) (by omega) (by omega)
        rw [show m - 2 - (j + 1) + 1 = m - 2 - j by omega] at hr
        linear_combination hr + ihj - hA_eq (m - 2 - (j + 1) + m) (by omega) (by omega) +
          hA_eq (m - 2 - (j + 1) + m + 1) (by omega) (by omega)
    have := hstep (m - 2 - t) (by omega)
    rwa [show m - 2 - (m - 2 - t) = t by omega] at this
  have hBm1 : B (m - 1) = -β := by linear_combination hcol_m
  have hB2m1 : B (2 * m - 1) = β - d := by
    have ho := hodd_col (m - 1) (by omega)
    rw [show m - 1 + m = 2 * m - 1 by omega, show m - 1 + 1 = m by omega] at ho
    linear_combination ho - hBm1
  have hC2m2 : C (2 * m - 2) = -α - β := by
    linear_combination heven_col_last - hA_eq (2 * m - 1) (by omega) (by omega)
  have hB2m2 : B (2 * m - 2) = α := by
    linear_combination hrow_hi (2 * m - 2) (by omega) (by omega) -
      hA_eq (2 * m - 2) (by omega) (by omega) - hC2m2
  have hC2m1 : C (2 * m - 1) = d - 2 * β := by
    linear_combination hrow_hi (2 * m - 1) (by omega) (by omega) -
      hA_eq (2 * m - 1) (by omega) (by omega) - hB2m1
  have hCm1 : C (m - 1) = β - d := by
    have he := heven_col 0 (by omega)
    rw [show 0 + 2 * m - 1 = 2 * m - 1 by omega, show 0 + m - 1 = m - 1 by omega, Nat.zero_add] at he
    linear_combination he - hC2m1
  have hC2m3 : C (2 * m - 3) = -α - β := by
    have hc := hcol_hi (2 * m - 1) (by omega) (by omega) (by omega)
    rw [show 2 * m - 1 - 1 = 2 * m - 2 by omega, show 2 * m - 1 - 2 = 2 * m - 3 by omega] at hc
    linear_combination hc - hA_eq (2 * m - 1) (by omega) (by omega) - hB2m2
  have hd_eq : d = α + β := by
    by_cases hm3 : m = 3
    · subst hm3
      have hB3 : B 3 = d - 2 * β - α := by
        linear_combination hcol_2m2 - hA_eq 4 (by omega) (by omega) - hCm1
      have hC3 : C 3 = β - 2 * d + α := by linear_combination hrow_m - hB3
      linear_combination (hC3 - hC2m3) / 2
    · have hcm1 := hcol_hi (m + 1) (by omega) (by omega) (by omega)
      rw [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega] at hcm1
      have hBm : B m = d - 2 * β := by
        linear_combination hcm1 - hA_eq (m + 1) (by omega) (by omega) - hCm1
      have hCm : C m = β - 2 * d := by linear_combination hrow_m - hBm
      have hC_band (k : ℕ) (hk : k ≤ m - 4) : C (m + k) = β - 2 * d := by
        induction k with
        | zero => simpa using hCm
        | succ j ih =>
          have ihj := ih (by omega)
          have hcj := hcol_hi (m + j + 2) (by omega) (by omega) (by omega)
          have hrj := hrow_hi (m + j + 1) (by omega) (by omega)
          rw [show m + j + 2 - 1 = m + j + 1 by omega, show m + j + 2 - 2 = m + j by omega] at hcj
          rw [show m + (j + 1) = m + j + 1 by omega]
          linear_combination hrj - hcj + hA_eq (m + j + 2) (by omega) (by omega) -
            hA_eq (m + j + 1) (by omega) (by omega) + ihj
      have hC2m4 : C (2 * m - 4) = β - 2 * d := by
        have := hC_band (m - 4) (le_refl _)
        rwa [show m + (m - 4) = 2 * m - 4 by omega] at this
      have hB2m3 : B (2 * m - 3) = 2 * d - 2 * β - α := by
        linear_combination hcol_2m2 - hA_eq (2 * m - 2) (by omega) (by omega) - hC2m4
      have hC2m3' : C (2 * m - 3) = β - 2 * d + α := by
        linear_combination hrow_hi (2 * m - 3) (by omega) (by omega) -
          hA_eq (2 * m - 3) (by omega) (by omega) - hB2m3
      linear_combination (hC2m3' - hC2m3) / 2
  refine ⟨hA_eq, hd_eq, by linear_combination hD_m1 + hd_eq, ?_⟩
  intro t h1 h2
  linear_combination hD_lo t h1 h2 + hd_eq


-- =========================================================================
-- Section 2: Odd a = 2 * m - 1 >= 5 (k = 2 * m even)
-- =========================================================================

private lemma even_zero_of_ex_Dm2 {m : ℕ} (hm : 3 ≤ m)
    (w : Fin (2 * m) × Fin (2 * m) → ℂ)
    (hoff : ∀ ij, ¬edgeEven m ij → w ij = 0)
    (hrow : ∀ i, ∑ j, w (i, j) = 0)
    (hcol : ∀ j, ∑ i, w (i, j) = 0)
    (hcolor : ∀ c : ZMod (2 * m), (∑ ij : Fin (2 * m) × Fin (2 * m),
      if (ij.1.val : ZMod (2 * m)) + (ij.2.val : ZMod (2 * m)) = c then w ij else 0) = 0)
    (hex : eEx m hm w = 0) (hdm2 : eD m hm w (m - 2) = 0) : w = 0 := by
  obtain ⟨hrow0, hrow_mid, hrow_m2, hrow_m, hrow_hi⟩ := even_row_eqs hm w hoff hrow
  obtain ⟨_, hcol_m, hcol_hi, _⟩ := even_col_eqs hm w hoff hcol
  obtain ⟨hodd_col, heven_col, heven_col_last⟩ := even_color_eqs hm w hoff hcolor
  obtain ⟨hA_eq, hDm, hDm1, hD_lo⟩ := even_solve_AD hm w hoff hrow hcol hcolor
  have hβ : eA m hm w m = 0 := by
    have h1 := hD_lo (m - 2) (by omega) (le_refl _)
    linear_combination hdm2 - h1 - 2 * hex
  have hA0 (i : ℕ) (h1 : m ≤ i) (h2 : i ≤ 2 * m - 1) : eA m hm w i = 0 := by
    linear_combination hA_eq i h1 h2 + hβ
  have hD0 (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ m) : eD m hm w i = 0 := by
    by_cases hle : i ≤ m - 2
    · linear_combination hD_lo i h1 hle + 2 * hex + hβ
    · by_cases hm1 : i = m - 1
      · rw [hm1]; linear_combination hDm1 + hex + hβ
      · rw [show i = m by omega]; linear_combination hDm + hex + hβ
  have hBm1 : eB m hm w (m - 1) = 0 := by linear_combination hcol_m - hβ
  have hB2m1 : eB m hm w (2 * m - 1) = 0 := by
    have ho := hodd_col (m - 1) (by omega)
    rw [show m - 1 + m = 2 * m - 1 by omega, show m - 1 + 1 = m by omega] at ho
    linear_combination ho - hBm1 - hD0 m (by omega) (le_refl _)
  have hC2m2 : eC m hm w (2 * m - 2) = 0 := by
    linear_combination heven_col_last - hex - hA0 (2 * m - 1) (by omega) (by omega)
  have hB2m2 : eB m hm w (2 * m - 2) = 0 := by
    linear_combination hrow_hi (2 * m - 2) (by omega) (by omega) -
      hA0 (2 * m - 2) (by omega) (by omega) - hC2m2
  have hC2m1 : eC m hm w (2 * m - 1) = 0 := by
    linear_combination hrow_hi (2 * m - 1) (by omega) (by omega) -
      hA0 (2 * m - 1) (by omega) (by omega) - hB2m1
  have hCm1 : eC m hm w (m - 1) = 0 := by
    have he := heven_col 0 (by omega)
    rw [show 0 + 2 * m - 1 = 2 * m - 1 by omega, show 0 + m - 1 = m - 1 by omega, Nat.zero_add] at he
    linear_combination he - hC2m1 - hβ
  have hC2m3 : eC m hm w (2 * m - 3) = 0 := by
    have hc := hcol_hi (2 * m - 1) (by omega) (by omega) (by omega)
    rw [show 2 * m - 1 - 1 = 2 * m - 2 by omega, show 2 * m - 1 - 2 = 2 * m - 3 by omega] at hc
    linear_combination hc - hA0 (2 * m - 1) (by omega) (by omega) - hB2m2
  have hC_hi (j : ℕ) (h1 : m ≤ j) (h2 : j ≤ 2 * m - 4) : eC m hm w j = 0 := by
    have hcm1 := hcol_hi (m + 1) (by omega) (by omega) (by omega)
    rw [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega] at hcm1
    have hBm : eB m hm w m = 0 := by
      linear_combination hcm1 - hA0 (m + 1) (by omega) (by omega) - hCm1
    have hCm : eC m hm w m = 0 := by
      linear_combination hrow_m - hβ - hD0 m (by omega) (le_refl _) - hBm
    have hband (k : ℕ) (hk : k ≤ m - 4) : eC m hm w (m + k) = 0 := by
      induction k with
      | zero => simpa using hCm
      | succ t ih =>
        have iht := ih (by omega)
        have hct := hcol_hi (m + t + 2) (by omega) (by omega) (by omega)
        have hrt := hrow_hi (m + t + 1) (by omega) (by omega)
        rw [show m + t + 2 - 1 = m + t + 1 by omega, show m + t + 2 - 2 = m + t by omega] at hct
        rw [show m + (t + 1) = m + t + 1 by omega]
        linear_combination hrt - hct + hA0 (m + t + 2) (by omega) (by omega) -
          hA0 (m + t + 1) (by omega) (by omega) + iht
    have := hband (j - m) (by omega)
    rwa [show m + (j - m) = j by omega] at this
  have hC_upper (j : ℕ) (h1 : m - 1 ≤ j) (h2 : j ≤ 2 * m - 1) : eC m hm w j = 0 := by
    by_cases hj1 : j = m - 1
    · rw [hj1]; exact hCm1
    by_cases hj2 : j = 2 * m - 1
    · rw [hj2]; exact hC2m1
    by_cases hj3 : j = 2 * m - 2
    · rw [hj3]; exact hC2m2
    by_cases hj4 : j = 2 * m - 3
    · rw [hj4]; exact hC2m3
    exact hC_hi j (by omega) (by omega)
  have hC_miss : eC m hm w (m - 2) = 0 := by
    apply hoff
    simp only [edgeEven, eIdx_lt hm (show m - 2 < 2 * m by omega),
      eIdx_lt hm (show m - 2 + 2 < 2 * m by omega)]
    omega
  have hC0 (i : ℕ) (hi : i ≤ 2 * m - 1) : eC m hm w i = 0 := by
    by_cases hge : m - 1 ≤ i
    · exact hC_upper i hge hi
    by_cases hm2 : i = m - 2
    · rw [hm2]; exact hC_miss
    have he := heven_col (i + 1) (by omega)
    rw [show i + 1 + 2 * m - 1 = i + 2 * m by omega, eC_per,
      show i + 1 + m - 1 = i + m by omega, show i + 1 + m = i + m + 1 by omega] at he
    linear_combination he - hC_upper (i + m) (by omega) (by omega) -
      hA0 (i + m + 1) (by omega) (by omega)
  have hB0 (i : ℕ) (hi : i ≤ 2 * m - 1) : eB m hm w i = 0 := by
    by_cases h0 : i = 0
    · rw [h0]; linear_combination hrow0 - hC0 0 (by omega) - hex
    by_cases hmid : i ≤ m - 1
    · by_cases hm2 : i = m - 2
      · rw [hm2]; linear_combination hrow_m2 - hD0 (m - 2) (by omega) (by omega)
      · linear_combination hrow_mid i (by omega) hmid hm2 -
          hD0 i (by omega) (by omega) - hC0 i hi
    by_cases hm0 : i = m
    · rw [hm0]
      linear_combination hrow_m - hA0 m (by omega) (by omega) -
        hD0 m (by omega) (by omega) - hC0 m (by omega)
    exact by linear_combination hrow_hi i (by omega) hi - hA0 i (by omega) hi - hC0 i hi
  funext ⟨i, j⟩
  rw [Pi.zero_apply]
  by_cases he : edgeEven m (i, j)
  · dsimp only [edgeEven] at he
    rcases he with hB | ⟨_, hC⟩ | ⟨h1, h2, hD⟩ | ⟨h1, hA⟩ | ⟨h1, h2⟩
    · have := hB0 i.val (by omega)
      have e1 : eIdx m hm i.val = i := Fin.ext (eIdx_lt hm i.isLt)
      have e2 : eIdx m hm (i.val + 1) = j := Fin.ext (by
        rcases hB with h | ⟨h1, h2⟩
        · rw [eIdx_lt hm (by omega), h]
        · rw [eIdx_sub hm (by omega) (by omega)]; omega)
      simpa only [eB, e1, e2] using this
    · have := hC0 i.val (by omega)
      have e1 : eIdx m hm i.val = i := Fin.ext (eIdx_lt hm i.isLt)
      have e2 : eIdx m hm (i.val + 2) = j := Fin.ext (by
        rcases hC with h | h
        · rw [eIdx_lt hm (by omega), h]
        · rw [eIdx_sub hm (by omega) (by omega)]; omega)
      simpa only [eC, e1, e2] using this
    · have := hD0 i.val h1 h2
      have e1 : eIdx m hm i.val = i := Fin.ext (eIdx_lt hm i.isLt)
      have e2 : eIdx m hm (i.val - 1) = j := Fin.ext (by rw [eIdx_lt hm (by omega)]; omega)
      simpa only [eD, e1, e2] using this
    · have := hA0 i.val h1 (by omega)
      have e1 : eIdx m hm i.val = i := Fin.ext (eIdx_lt hm i.isLt)
      have e2 : i = j := Fin.ext hA.symm
      simpa only [eA, e1, ← e2] using this
    · have e1 : eIdx m hm 0 = i := Fin.ext (by rw [eIdx_lt hm (by omega)]; omega)
      have e2 : eIdx m hm (2 * m - 2) = j := Fin.ext (by rw [eIdx_lt hm (by omega)]; omega)
      simpa only [eEx, e1, e2] using hex
  · exact hoff (i, j) he

private def oddRow (m : ℕ) (i : Fin (2 * m - 1)) : ℕ :=
  if i.val < m - 2 then i.val else i.val + 1

private lemma oddRow_lt {m : ℕ} (hm : 3 ≤ m) (i : Fin (2 * m - 1)) : oddRow m i < 2 * m := by
  dsimp [oddRow]; split_ifs <;> omega

private lemma oddRow_ne {m : ℕ} (hm : 3 ≤ m) (i : Fin (2 * m - 1)) : oddRow m i ≠ m - 2 := by
  dsimp [oddRow]; split_ifs <;> omega

private lemma oddRow_inj {m : ℕ} (hm : 3 ≤ m) : Function.Injective (oddRow m) := by
  intro i1 i2 h; dsimp [oddRow] at h; ext; split_ifs at h <;> omega

private def oddRowInv (m : ℕ) (hm : 3 ≤ m) (r : ℕ) (hr : r < 2 * m) (hne : r ≠ m - 2) :
    Fin (2 * m - 1) :=
  ⟨if r < m - 2 then r else r - 1, by split_ifs <;> omega⟩

private lemma oddRow_inv {m : ℕ} (hm : 3 ≤ m) (r : ℕ) (hr : r < 2 * m) (hne : r ≠ m - 2) :
    oddRow m (oddRowInv m hm r hr hne) = r := by
  dsimp [oddRow, oddRowInv]; split_ifs <;> omega

private def edgeOddH2 (m r1 r2 : ℕ) (hm : 3 ≤ m) (ij : Fin (2 * m - 1) × Fin (2 * m + 1)) : Prop :=
  (∃ hj : ij.2.val < 2 * m, edgeEven m (⟨oddRow m ij.1, oddRow_lt hm ij.1⟩, ⟨ij.2.val, hj⟩)) ∨
  (oddRow m ij.1 = r1 ∧ ij.2.val = 2 * m) ∨
  (oddRow m ij.1 = r2 ∧ ij.2.val = 2 * m)

private instance (m r1 r2 : ℕ) (hm : 3 ≤ m) : DecidablePred (edgeOddH2 m r1 r2 hm) :=
  fun ⟨i, j⟩ =>
    if hj : j.val < 2 * m then
      if he : edgeEven m (⟨oddRow m i, oddRow_lt hm i⟩, ⟨j.val, hj⟩) then
        isTrue (Or.inl ⟨hj, he⟩)
      else
        isFalse (by rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> first | exact he h | (dsimp at h; omega))
    else
      if h1 : oddRow m i = r1 ∧ j.val = 2 * m then isTrue (Or.inr (Or.inl h1))
      else if h2 : oddRow m i = r2 ∧ j.val = 2 * m then isTrue (Or.inr (Or.inr h2))
      else isFalse (by rintro (⟨h, _⟩ | h | h) <;> first | exact hj h | exact h1 h | exact h2 h)

private def afnOddH2 (m : ℕ) (i : Fin (2 * m - 1)) : ZMod (2 * m) := (oddRow m i : ZMod (2 * m))

private def bfnOddH2 (m L : ℕ) (j : Fin (2 * m + 1)) : ZMod (2 * m) :=
  if j.val < 2 * m then (j.val : ZMod (2 * m)) else (L : ZMod (2 * m))

private lemma edgeOddH2_card (m r1 r2 : ℕ) (hm : 3 ≤ m)
    (hr1 : r1 < 2 * m) (hr2 : r2 < 2 * m) (h1ne : r1 ≠ m - 2) (h2ne : r2 ≠ m - 2) (h12 : r1 ≠ r2) :
    (Finset.univ.filter (edgeOddH2 m r1 r2 hm)).card = 3 * (2 * m) := by
  classical
  let sMain : Finset (Fin (2 * m - 1) × Fin (2 * m + 1)) :=
    Finset.univ.filter (fun ij => ∃ hj : ij.2.val < 2 * m,
      edgeEven m (⟨oddRow m ij.1, oddRow_lt hm ij.1⟩, ⟨ij.2.val, hj⟩))
  let sExtra : Finset (Fin (2 * m - 1) × Fin (2 * m + 1)) :=
    {(oddRowInv m hm r1 hr1 h1ne, ⟨2 * m, by omega⟩),
     (oddRowInv m hm r2 hr2 h2ne, ⟨2 * m, by omega⟩)}
  have hunion : Finset.univ.filter (edgeOddH2 m r1 r2 hm) = sMain ∪ sExtra := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeOddH2, Finset.mem_union,
      sMain, sExtra, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl h
      · right; left; exact ⟨by have := oddRow_inj hm (h1.trans (oddRow_inv hm r1 hr1 h1ne).symm); exact congrArg Fin.val this, h2⟩
      · right; right; exact ⟨by have := oddRow_inj hm (h1.trans (oddRow_inv hm r2 hr2 h2ne).symm); exact congrArg Fin.val this, h2⟩
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl h
      · right; left; exact ⟨by rw [show i = oddRowInv m hm r1 hr1 h1ne from Fin.ext h1, oddRow_inv], h2⟩
      · right; right; exact ⟨by rw [show i = oddRowInv m hm r2 hr2 h2ne from Fin.ext h1, oddRow_inv], h2⟩
  have hdisj : Disjoint sMain sExtra := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
    simp only [sMain, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    simp only [sExtra, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff] at h2
    rcases h1 with ⟨hj, _⟩; rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have cExtra : sExtra.card = 2 := by
    simp only [sExtra]
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    simp only [Finset.mem_singleton, Prod.mk.injEq]
    intro h; exact h12 (by rw [← oddRow_inv hm r1 hr1 h1ne, ← oddRow_inv hm r2 hr2 h2ne, h.1])
  -- Biject sMain with (Finset.univ.filter (edgeEven m)) \ {(m-2, m-3), (m-2, m-1)}
  let sDrop : Finset (Fin (2 * m) × Fin (2 * m)) :=
    {(⟨m - 2, by omega⟩, ⟨m - 3, by omega⟩), (⟨m - 2, by omega⟩, ⟨m - 1, by omega⟩)}
  have hdrop_sub : sDrop ⊆ Finset.univ.filter (edgeEven m) := by
    intro p hp
    simp only [sDrop, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeEven]
    rcases hp with rfl | rfl <;> dsimp <;> omega
  have cDrop : sDrop.card = 2 := by
    simp only [sDrop]
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    simp [Prod.mk.injEq, Fin.ext_iff]; omega
  let f : Fin (2 * m - 1) × Fin (2 * m + 1) → Fin (2 * m) × Fin (2 * m) :=
    fun ij => (⟨oddRow m ij.1, oddRow_lt hm ij.1⟩, ⟨ij.2.val % (2 * m), Nat.mod_lt _ (by omega)⟩)
  have hMain_eq : sMain.image f = Finset.univ.filter (edgeEven m) \ sDrop := by
    ext ⟨r, c⟩
    simp only [Finset.mem_image, sMain, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, sDrop, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, f]
    constructor
    · rintro ⟨⟨i, j⟩, ⟨hj, he⟩, hr, hc⟩
      have hne : r.val ≠ m - 2 := by rw [← hr]; exact oddRow_ne hm i
      refine ⟨?_, ?_⟩
      · convert he using 1; exact Prod.ext (Fin.ext hr.symm) (Fin.ext (by rw [← hc, Nat.mod_eq_of_lt hj]))
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact hne h
    · rintro ⟨he, hnd⟩
      have hne : r.val ≠ m - 2 := by
        intro hrm
        apply hnd
        simp only [edgeEven, hrm] at he
        rcases he with (h | ⟨h, _⟩) | ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · right; exact ⟨hrm, by omega⟩
        · omega
        · omega
        · left; exact ⟨hrm, by omega⟩
        · omega
        · omega
      refine ⟨(oddRowInv m hm r.val r.isLt hne, ⟨c.val, by omega⟩), ⟨c.isLt, ?_⟩, ?_, ?_⟩
      · convert he using 1; exact Prod.ext (Fin.ext (oddRow_inv hm r.val r.isLt hne)) rfl
      · exact oddRow_inv hm r.val r.isLt hne
      · exact Nat.mod_eq_of_lt c.isLt
  have hMain_inj : Set.InjOn f (sMain : Set (Fin (2 * m - 1) × Fin (2 * m + 1))) := by
    intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
    simp only [Finset.mem_coe, sMain, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    simp only [f, Prod.mk.injEq, Fin.ext_iff] at heq
    have hi : i1 = i2 := oddRow_inj hm heq.1
    have hj : j1 = j2 := Fin.ext (by
      rw [Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] at heq; exact heq.2)
    exact Prod.ext hi hj
  have cMain : sMain.card = 3 * (2 * m) - 2 := by
    rw [← Finset.card_image_of_injOn hMain_inj, hMain_eq, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hdrop_sub, edgeEven_card m hm, cDrop]
  rw [hunion, Finset.card_union_of_disjoint hdisj, cMain, cExtra]
  omega

private lemma oddH2_zero_of_extras {m r1 r2 L : ℕ} (hm : 3 ≤ m)
    (hr1 : r1 < 2 * m) (hr2 : r2 < 2 * m) (h1ne : r1 ≠ m - 2) (h2ne : r2 ≠ m - 2) (h12 : r1 ≠ r2)
    (w : Fin (2 * m - 1) × Fin (2 * m + 1) → ℂ)
    (hoff : ∀ ij, ¬edgeOddH2 m r1 r2 hm ij → w ij = 0)
    (hrow : ∀ i, ∑ j, w (i, j) = 0)
    (hcol : ∀ j, ∑ i, w (i, j) = 0)
    (hcolor : ∀ c : ZMod (2 * m), (∑ ij : Fin (2 * m - 1) × Fin (2 * m + 1),
      if afnOddH2 m ij.1 + bfnOddH2 m L ij.2 = c then w ij else 0) = 0)
    (hex : w (oddRowInv m hm 0 (by omega) (by omega), ⟨2 * m - 2, by omega⟩) = 0)
    (hck : w (oddRowInv m hm r1 hr1 h1ne, ⟨2 * m, by omega⟩) = 0) : w = 0 := by
  classical
  have hck2 : w (oddRowInv m hm r2 hr2 h2ne, ⟨2 * m, by omega⟩) = 0 := by
    have h := hcol ⟨2 * m, by omega⟩
    have hs := sum_eq_two (fun i => w (i, ⟨2 * m, by omega⟩))
      (oddRowInv m hm r1 hr1 h1ne) (oddRowInv m hm r2 hr2 h2ne)
      (fun e => h12 (by rw [← oddRow_inv hm r1 hr1 h1ne, ← oddRow_inv hm r2 hr2 h2ne, e]))
      (fun i ha hb => hoff (i, ⟨2 * m, by omega⟩) (by
        rintro (⟨hlt, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩)
        · dsimp at hlt; omega
        · exact ha (oddRow_inj hm (h1.trans (oddRow_inv hm r1 hr1 h1ne).symm))
        · exact hb (oddRow_inj hm (h2.trans (oddRow_inv hm r2 hr2 h2ne).symm))))
    rw [hs, hck, zero_add] at h; exact h
  have hcolk (i : Fin (2 * m - 1)) : w (i, ⟨2 * m, by omega⟩) = 0 := by
    by_cases h1 : oddRow m i = r1
    · convert hck using 1; exact congrArg w (Prod.ext (oddRow_inj hm (h1.trans (oddRow_inv hm r1 hr1 h1ne).symm)) rfl)
    by_cases h2 : oddRow m i = r2
    · convert hck2 using 1; exact congrArg w (Prod.ext (oddRow_inj hm (h2.trans (oddRow_inv hm r2 hr2 h2ne).symm)) rfl)
    exact hoff (i, ⟨2 * m, by omega⟩) (by
      rintro (⟨hlt, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · dsimp at hlt; omega
      · exact h1 h
      · exact h2 h)
  let wE : Fin (2 * m) × Fin (2 * m) → ℂ := fun p =>
    if h : p.1.val = m - 2 then 0
    else w (oddRowInv m hm p.1.val p.1.isLt h, ⟨p.2.val, by omega⟩)
  have hsum_rows (f : Fin (2 * m) → ℂ) (hf : f ⟨m - 2, by omega⟩ = 0) :
      ∑ r : Fin (2 * m), f r = ∑ i : Fin (2 * m - 1), f ⟨oddRow m i, oddRow_lt hm i⟩ := by
    have h1 : ∑ r : Fin (2 * m), f r = ∑ r ∈ Finset.univ.erase ⟨m - 2, by omega⟩, f r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨m - 2, by omega⟩), hf, zero_add]
    rw [h1]
    symm
    apply Finset.sum_nbij (fun i : Fin (2 * m - 1) => (⟨oddRow m i, oddRow_lt hm i⟩ : Fin (2 * m)))
    · intro i _; exact Finset.mem_erase.mpr ⟨fun e => oddRow_ne hm i (congrArg Fin.val e), Finset.mem_univ _⟩
    · intro i1 _ i2 _ h; exact oddRow_inj hm (congrArg Fin.val h)
    · intro r hr
      have hne : r.val ≠ m - 2 := fun e => (Finset.mem_erase.mp hr).1 (Fin.ext e)
      exact ⟨oddRowInv m hm r.val r.isLt hne, Finset.mem_univ _, Fin.ext (oddRow_inv hm r.val r.isLt hne)⟩
    · intro i _; rfl
  have hwE0 : wE = 0 := by
    apply even_zero_of_ex_Dm2 hm wE
    · intro ⟨r, c⟩ hnot
      dsimp only [wE]; split_ifs with hr
      · rfl
      · apply hoff; rintro (⟨_, he⟩ | ⟨_, h2⟩ | ⟨_, h2⟩)
        · apply hnot; convert he using 1
          exact Prod.ext (Fin.ext (oddRow_inv hm r.val r.isLt hr).symm) rfl
        · dsimp at h2; omega
        · dsimp at h2; omega
    · intro r
      by_cases hr : r.val = m - 2
      · apply Finset.sum_eq_zero; intro c _; simp [wE, hr]
      · have h := hrow (oddRowInv m hm r.val r.isLt hr)
        rw [Fin.sum_univ_castSucc] at h
        have hlast : w (oddRowInv m hm r.val r.isLt hr, Fin.last (2 * m)) = 0 := hcolk _
        rw [hlast, add_zero] at h
        convert h using 2 with c
        simp only [wE, dif_neg hr]; rfl
    · intro c
      rw [hsum_rows _ (by simp [wE])]
      have h := hcol ⟨c.val, by omega⟩
      convert h using 2 with i
      simp only [wE, dif_neg (oddRow_ne hm i)]
      exact congrArg w (Prod.ext (oddRow_inj hm (oddRow_inv hm (oddRow m i) (oddRow_lt hm i) (oddRow_ne hm i))) rfl)
    · intro s
      rw [Fintype.sum_prod_type]
      rw [hsum_rows _ (by apply Finset.sum_eq_zero; intro c _; simp [wE])]
      have h := hcolor s
      rw [Fintype.sum_prod_type] at h
      convert h using 2 with i
      rw [Fin.sum_univ_castSucc]
      have hlast0 : (if afnOddH2 m i + bfnOddH2 m L (Fin.last (2 * m)) = s then w (i, Fin.last (2 * m)) else 0) = 0 := by
        have h0 : w (i, Fin.last (2 * m)) = 0 := hcolk i
        simp [h0]
      rw [hlast0, add_zero]
      apply Finset.sum_congr rfl; intro c _
      simp only [wE, dif_neg (oddRow_ne hm i), afnOddH2, bfnOddH2, Fin.val_castSucc, c.isLt, ↓reduceIte]
      have hi_eq : oddRowInv m hm (oddRow m i) (oddRow_lt hm i) (oddRow_ne hm i) = i :=
        oddRow_inj hm (oddRow_inv hm (oddRow m i) (oddRow_lt hm i) (oddRow_ne hm i))
      rw [hi_eq]; rfl
    · simp only [eEx, wE, eIdx_lt hm (show 0 < 2 * m by omega),
        eIdx_lt hm (show 2 * m - 2 < 2 * m by omega), dif_neg (show (0 : ℕ) ≠ m - 2 by omega)]
      exact hex
    · dsimp only [eD, wE]; rw [dif_pos (eIdx_lt hm (show m - 2 < 2 * m by omega))]
  funext ⟨i, j⟩
  rw [Pi.zero_apply]
  by_cases hj : j.val < 2 * m
  · have h := congrFun hwE0 (⟨oddRow m i, oddRow_lt hm i⟩, ⟨j.val, hj⟩)
    simp only [wE, dif_neg (oddRow_ne hm i), Pi.zero_apply] at h
    have hi_eq : oddRowInv m hm (oddRow m i) (oddRow_lt hm i) (oddRow_ne hm i) = i :=
      oddRow_inj hm (oddRow_inv hm (oddRow m i) (oddRow_lt hm i) (oddRow_ne hm i))
    rw [hi_eq] at h
    exact h
  · have : j = ⟨2 * m, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [this]; exact hcolk i

-- Finite case a = 5 (m = 3, k = 6, L = 4, r1 = 3, r2 = 5)
private def w1_5 (ij : Fin 5 × Fin 7) : ℤ :=
  match ij.1.val, ij.2.val with
  | 0, 1 => -2 | 0, 2 => 1 | 0, 4 => 1
  | 1, 1 => -1 | 1, 3 => 2 | 1, 4 => -1
  | 2, 2 => -1 | 2, 3 => -2 | 2, 4 => 2 | 2, 5 => 1
  | 3, 0 => 1 | 3, 4 => -2 | 3, 5 => 1
  | 4, 0 => -1 | 4, 1 => 3 | 4, 5 => -2
  | _, _ => 0

private def w2_5 (ij : Fin 5 × Fin 7) : ℤ :=
  match ij.1.val, ij.2.val with
  | 1, 1 => 1 | 1, 3 => -1
  | 2, 3 => 1 | 2, 4 => -1 | 2, 5 => -1 | 2, 6 => 1
  | 3, 0 => -1 | 3, 4 => 1
  | 4, 0 => 1 | 4, 1 => -1 | 4, 5 => 1 | 4, 6 => -1
  | _, _ => 0

private theorem case_five_H2 :
    let r := (5 - 1) * (5 + 1) - 1
    ∃ mark : Fin 6 ↪ Fin r, ∃ x : Fin r → Fin 5 → ℂ, ∃ y : Fin r → Fin 7 → ℂ,
      ∀ F : Fin 6 → Fin 5 × Fin 7 → ℂ,
        (∀ t s, ∑ ij : Fin 5 × Fin 7, (x s ij.1 * y s ij.2) * F t ij = 0) →
        (∀ t i, ∑ j, y (mark t) j * F t (i, j) = 0) →
        (∀ t j, ∑ i, x (mark t) i * F t (i, j) = 0) → (∑ t, F t) = 0 → F = 0 := by
  refine from_character_fiber_H2 5 (by omega) (edgeOddH2 3 3 5 (by omega)) (afnOddH2 3) (bfnOddH2 3 4)
    (edgeOddH2_card 3 3 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  intro s w hoff hrow hcol hcolor hvan
  have hw1_off : ∀ ij, ¬edgeOddH2 3 3 5 (by omega) ij → w1_5 ij = 0 := by decide
  have hw2_off : ∀ ij, ¬edgeOddH2 3 3 5 (by omega) ij → w2_5 ij = 0 := by decide
  have hw1_row : ∀ i : Fin 5, ∑ j : Fin 7, w1_5 (i, j) = 0 := by decide
  have hw2_row : ∀ i : Fin 5, ∑ j : Fin 7, w2_5 (i, j) = 0 := by decide
  have hw1_col : ∀ j : Fin 7, ∑ i : Fin 5, w1_5 (i, j) = 0 := by decide
  have hw2_col : ∀ j : Fin 7, ∑ i : Fin 5, w2_5 (i, j) = 0 := by decide
  have hw1_color : ∀ c : ZMod 6, (∑ ij : Fin 5 × Fin 7,
      if afnOddH2 3 ij.1 + bfnOddH2 3 4 ij.2 = c then w1_5 ij else 0) = 0 := by decide
  have hw2_color : ∀ c : ZMod 6, (∑ ij : Fin 5 × Fin 7,
      if afnOddH2 3 ij.1 + bfnOddH2 3 4 ij.2 = c then w2_5 ij else 0) = 0 := by decide
  let α : ℂ := w (oddRowInv 3 (by omega) 0 (by omega) (by omega), ⟨4, by omega⟩)
  let β : ℂ := w (oddRowInv 3 (by omega) 3 (by omega) (by omega), ⟨6, by omega⟩)
  let w' : Fin 5 × Fin 7 → ℂ := fun ij => w ij - α * (w1_5 ij : ℂ) - β * (w2_5 ij : ℂ)
  have hw'0 : w' = 0 := by
    apply oddH2_zero_of_extras (m := 3) (r1 := 3) (r2 := 5) (L := 4) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) w'
    · intro ij h; simp [w', hoff ij h, hw1_off ij h, hw2_off ij h]
    · intro i
      have h1 : ∑ j : Fin 7, (w1_5 (i, j) : ℂ) = 0 := by exact_mod_cast hw1_row i
      have h2 : ∑ j : Fin 7, (w2_5 (i, j) : ℂ) = 0 := by exact_mod_cast hw2_row i
      simp only [w', Finset.sum_sub_distrib, ← Finset.mul_sum, hrow i, h1, h2, mul_zero, sub_zero]
    · intro j
      have h1 : ∑ i : Fin 5, (w1_5 (i, j) : ℂ) = 0 := by exact_mod_cast hw1_col j
      have h2 : ∑ i : Fin 5, (w2_5 (i, j) : ℂ) = 0 := by exact_mod_cast hw2_col j
      simp only [w', Finset.sum_sub_distrib, ← Finset.mul_sum, hcol j, h1, h2, mul_zero, sub_zero]
    · intro c
      have h1 : ∑ ij : Fin 5 × Fin 7, (if afnOddH2 3 ij.1 + bfnOddH2 3 4 ij.2 = c then (w1_5 ij : ℂ) else 0) = 0 := by
        simpa [apply_ite (Int.cast (R := ℂ))] using congrArg (Int.cast (R := ℂ)) (hw1_color c)
      have h2 : ∑ ij : Fin 5 × Fin 7, (if afnOddH2 3 ij.1 + bfnOddH2 3 4 ij.2 = c then (w2_5 ij : ℂ) else 0) = 0 := by
        simpa [apply_ite (Int.cast (R := ℂ))] using congrArg (Int.cast (R := ℂ)) (hw2_color c)
      have hsp (ij : Fin 5 × Fin 7) : (if afnOddH2 3 ij.1 + bfnOddH2 3 4 ij.2 = c then w' ij else 0) =
          (if afnOddH2 3 ij.1 + bfnOddH2 3 4 ij.2 = c then w ij else 0) -
          α * (if afnOddH2 3 ij.1 + bfnOddH2 3 4 ij.2 = c then (w1_5 ij : ℂ) else 0) -
          β * (if afnOddH2 3 ij.1 + bfnOddH2 3 4 ij.2 = c then (w2_5 ij : ℂ) else 0) := by
        split_ifs <;> simp [w']
      simp only [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum, hcolor c, h1, h2, mul_zero, sub_zero]
    · simp [w', α, β, w1_5, w2_5, oddRowInv]
    · simp [w', α, β, w1_5, w2_5, oddRowInv]
  have hw_eq (ij : Fin 5 × Fin 7) : w ij = α * (w1_5 ij : ℂ) + β * (w2_5 ij : ℂ) := by
    have h := congrFun hw'0 ij; simp only [w', Pi.zero_apply] at h; linear_combination h
  have hdet : ∀ c : ZMod 6, ∃ e1 e2 : Fin 5 × Fin 7,
      afnOddH2 3 e1.1 + bfnOddH2 3 4 e1.2 = c ∧
      afnOddH2 3 e2.1 + bfnOddH2 3 4 e2.2 = c ∧
      w1_5 e1 * w2_5 e2 - w1_5 e2 * w2_5 e1 ≠ 0 := by decide
  obtain ⟨e1, e2, hc1, hc2, hne⟩ := hdet s
  have hz1 : α * (w1_5 e1 : ℂ) + β * (w2_5 e1 : ℂ) = 0 := (hw_eq e1).symm.trans (hvan e1 hc1)
  have hz2 : α * (w1_5 e2 : ℂ) + β * (w2_5 e2 : ℂ) = 0 := (hw_eq e2).symm.trans (hvan e2 hc2)
  have hdetC : ((w1_5 e1 : ℂ) * (w2_5 e2 : ℂ) - (w1_5 e2 : ℂ) * (w2_5 e1 : ℂ)) ≠ 0 := by exact_mod_cast hne
  have hα : α = 0 := (mul_eq_zero.mp (show ((w1_5 e1 : ℂ) * (w2_5 e2 : ℂ) -
      (w1_5 e2 : ℂ) * (w2_5 e1 : ℂ)) * α = 0 by linear_combination (w2_5 e2 : ℂ) * hz1 - (w2_5 e1 : ℂ) * hz2)).resolve_left hdetC
  have hβ : β = 0 := (mul_eq_zero.mp (show ((w1_5 e1 : ℂ) * (w2_5 e2 : ℂ) -
      (w1_5 e2 : ℂ) * (w2_5 e1 : ℂ)) * β = 0 by linear_combination (w1_5 e1 : ℂ) * hz2 - (w1_5 e2 : ℂ) * hz1)).resolve_left hdetC
  funext ij; rw [Pi.zero_apply, hw_eq ij, hα, hβ]; ring

-- Finite case a = 7 (m = 4, k = 8, L = 0, r1 = 3, r2 = 5)
private def w1_7 (ij : Fin 7 × Fin 9) : ℤ :=
  match ij.1.val, ij.2.val with
  | 0, 1 => -3 | 0, 2 => 2 | 0, 6 => 1
  | 1, 2 => -1 | 1, 3 => 1
  | 2, 2 => -1 | 2, 4 => 2 | 2, 5 => -1
  | 3, 3 => -1 | 3, 4 => -2 | 3, 5 => 3
  | 4, 5 => -2 | 4, 6 => 1 | 4, 7 => 1
  | 5, 0 => 1 | 5, 6 => -2 | 5, 7 => 1
  | 6, 0 => -1 | 6, 1 => 3 | 6, 7 => -2
  | _, _ => 0

private def w2_7 (ij : Fin 7 × Fin 9) : ℤ :=
  match ij.1.val, ij.2.val with
  | 0, 1 => 3 | 0, 2 => -3
  | 1, 0 => 1 | 1, 2 => 1 | 1, 3 => -2
  | 2, 2 => 2 | 2, 4 => -3 | 2, 8 => 1
  | 3, 3 => 2 | 3, 4 => 3 | 3, 5 => -4 | 3, 6 => -1
  | 4, 5 => 4 | 4, 6 => -2 | 4, 7 => -1 | 4, 8 => -1
  | 5, 0 => -2 | 5, 6 => 3 | 5, 7 => -1
  | 6, 0 => 1 | 6, 1 => -3 | 6, 7 => 2
  | _, _ => 0

private theorem case_seven_H2 :
    let r := (7 - 1) * (7 + 1) - 1
    ∃ mark : Fin 8 ↪ Fin r, ∃ x : Fin r → Fin 7 → ℂ, ∃ y : Fin r → Fin 9 → ℂ,
      ∀ F : Fin 8 → Fin 7 × Fin 9 → ℂ,
        (∀ t s, ∑ ij : Fin 7 × Fin 9, (x s ij.1 * y s ij.2) * F t ij = 0) →
        (∀ t i, ∑ j, y (mark t) j * F t (i, j) = 0) →
        (∀ t j, ∑ i, x (mark t) i * F t (i, j) = 0) → (∑ t, F t) = 0 → F = 0 := by
  refine from_character_fiber_H2 7 (by omega) (edgeOddH2 4 3 5 (by omega)) (afnOddH2 4) (bfnOddH2 4 0)
    (edgeOddH2_card 4 3 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  intro s w hoff hrow hcol hcolor hvan
  have hw1_off : ∀ ij, ¬edgeOddH2 4 3 5 (by omega) ij → w1_7 ij = 0 := by decide
  have hw2_off : ∀ ij, ¬edgeOddH2 4 3 5 (by omega) ij → w2_7 ij = 0 := by decide
  have hw1_row : ∀ i : Fin 7, ∑ j : Fin 9, w1_7 (i, j) = 0 := by decide
  have hw2_row : ∀ i : Fin 7, ∑ j : Fin 9, w2_7 (i, j) = 0 := by decide
  have hw1_col : ∀ j : Fin 9, ∑ i : Fin 7, w1_7 (i, j) = 0 := by decide
  have hw2_col : ∀ j : Fin 9, ∑ i : Fin 7, w2_7 (i, j) = 0 := by decide
  have hw1_color : ∀ c : ZMod 8, (∑ ij : Fin 7 × Fin 9,
      if afnOddH2 4 ij.1 + bfnOddH2 4 0 ij.2 = c then w1_7 ij else 0) = 0 := by decide
  have hw2_color : ∀ c : ZMod 8, (∑ ij : Fin 7 × Fin 9,
      if afnOddH2 4 ij.1 + bfnOddH2 4 0 ij.2 = c then w2_7 ij else 0) = 0 := by decide
  let α : ℂ := w (oddRowInv 4 (by omega) 0 (by omega) (by omega), ⟨6, by omega⟩)
  let β : ℂ := w (oddRowInv 4 (by omega) 3 (by omega) (by omega), ⟨8, by omega⟩)
  let w' : Fin 7 × Fin 9 → ℂ := fun ij => w ij - α * (w1_7 ij : ℂ) - β * (w2_7 ij : ℂ)
  have hw'0 : w' = 0 := by
    apply oddH2_zero_of_extras (m := 4) (r1 := 3) (r2 := 5) (L := 0) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) w'
    · intro ij h; simp [w', hoff ij h, hw1_off ij h, hw2_off ij h]
    · intro i
      have h1 : ∑ j : Fin 9, (w1_7 (i, j) : ℂ) = 0 := by exact_mod_cast hw1_row i
      have h2 : ∑ j : Fin 9, (w2_7 (i, j) : ℂ) = 0 := by exact_mod_cast hw2_row i
      simp only [w', Finset.sum_sub_distrib, ← Finset.mul_sum, hrow i, h1, h2, mul_zero, sub_zero]
    · intro j
      have h1 : ∑ i : Fin 7, (w1_7 (i, j) : ℂ) = 0 := by exact_mod_cast hw1_col j
      have h2 : ∑ i : Fin 7, (w2_7 (i, j) : ℂ) = 0 := by exact_mod_cast hw2_col j
      simp only [w', Finset.sum_sub_distrib, ← Finset.mul_sum, hcol j, h1, h2, mul_zero, sub_zero]
    · intro c
      have h1 : ∑ ij : Fin 7 × Fin 9, (if afnOddH2 4 ij.1 + bfnOddH2 4 0 ij.2 = c then (w1_7 ij : ℂ) else 0) = 0 := by
        simpa [apply_ite (Int.cast (R := ℂ))] using congrArg (Int.cast (R := ℂ)) (hw1_color c)
      have h2 : ∑ ij : Fin 7 × Fin 9, (if afnOddH2 4 ij.1 + bfnOddH2 4 0 ij.2 = c then (w2_7 ij : ℂ) else 0) = 0 := by
        simpa [apply_ite (Int.cast (R := ℂ))] using congrArg (Int.cast (R := ℂ)) (hw2_color c)
      have hsp (ij : Fin 7 × Fin 9) : (if afnOddH2 4 ij.1 + bfnOddH2 4 0 ij.2 = c then w' ij else 0) =
          (if afnOddH2 4 ij.1 + bfnOddH2 4 0 ij.2 = c then w ij else 0) -
          α * (if afnOddH2 4 ij.1 + bfnOddH2 4 0 ij.2 = c then (w1_7 ij : ℂ) else 0) -
          β * (if afnOddH2 4 ij.1 + bfnOddH2 4 0 ij.2 = c then (w2_7 ij : ℂ) else 0) := by
        split_ifs <;> simp [w']
      simp only [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum, hcolor c, h1, h2, mul_zero, sub_zero]
    · simp [w', α, β, w1_7, w2_7, oddRowInv]
    · simp [w', α, β, w1_7, w2_7, oddRowInv]
  have hw_eq (ij : Fin 7 × Fin 9) : w ij = α * (w1_7 ij : ℂ) + β * (w2_7 ij : ℂ) := by
    have h := congrFun hw'0 ij; simp only [w', Pi.zero_apply] at h; linear_combination h
  have hdet : ∀ c : ZMod 8, ∃ e1 e2 : Fin 7 × Fin 9,
      afnOddH2 4 e1.1 + bfnOddH2 4 0 e1.2 = c ∧
      afnOddH2 4 e2.1 + bfnOddH2 4 0 e2.2 = c ∧
      w1_7 e1 * w2_7 e2 - w1_7 e2 * w2_7 e1 ≠ 0 := by decide
  obtain ⟨e1, e2, hc1, hc2, hne⟩ := hdet s
  have hz1 : α * (w1_7 e1 : ℂ) + β * (w2_7 e1 : ℂ) = 0 := (hw_eq e1).symm.trans (hvan e1 hc1)
  have hz2 : α * (w1_7 e2 : ℂ) + β * (w2_7 e2 : ℂ) = 0 := (hw_eq e2).symm.trans (hvan e2 hc2)
  have hdetC : ((w1_7 e1 : ℂ) * (w2_7 e2 : ℂ) - (w1_7 e2 : ℂ) * (w2_7 e1 : ℂ)) ≠ 0 := by exact_mod_cast hne
  have hα : α = 0 := (mul_eq_zero.mp (show ((w1_7 e1 : ℂ) * (w2_7 e2 : ℂ) -
      (w1_7 e2 : ℂ) * (w2_7 e1 : ℂ)) * α = 0 by linear_combination (w2_7 e2 : ℂ) * hz1 - (w2_7 e1 : ℂ) * hz2)).resolve_left hdetC
  have hβ : β = 0 := (mul_eq_zero.mp (show ((w1_7 e1 : ℂ) * (w2_7 e2 : ℂ) -
      (w1_7 e2 : ℂ) * (w2_7 e1 : ℂ)) * β = 0 by linear_combination (w1_7 e1 : ℂ) * hz2 - (w1_7 e2 : ℂ) * hz1)).resolve_left hdetC
  funext ij; rw [Pi.zero_apply, hw_eq ij, hα, hβ]; ring

private def bandPlus (m lo hi d : ℕ) (v : ℂ) (ij : Fin (2 * m) × Fin (2 * m + 1)) : ℂ :=
  if lo ≤ ij.1.val ∧ ij.1.val ≤ hi ∧ ij.2.val = ij.1.val + d then v else 0

private def bandMinus (m lo hi : ℕ) (v : ℂ) (ij : Fin (2 * m) × Fin (2 * m + 1)) : ℂ :=
  if lo ≤ ij.1.val ∧ ij.1.val ≤ hi ∧ ij.2.val + 1 = ij.1.val then v else 0

private def ptFull (m r c : ℕ) (v : ℂ) (ij : Fin (2 * m) × Fin (2 * m + 1)) : ℂ :=
  if ij.1.val = r ∧ ij.2.val = c then v else 0

private lemma bandPlus_row {m lo hi d : ℕ} (hhi : hi + d < 2 * m + 1) (v : ℂ) (i : Fin (2 * m)) :
    ∑ j : Fin (2 * m + 1), bandPlus m lo hi d v (i, j) = v * ind (lo ≤ i.val ∧ i.val ≤ hi) := by
  by_cases h : lo ≤ i.val ∧ i.val ≤ hi
  · rw [ind_true h, mul_one, Finset.sum_eq_single (⟨i.val + d, by omega⟩ : Fin (2 * m + 1))]
    · simp [bandPlus, h]
    · intro j _ hj; simp only [bandPlus]; split_ifs with h2
      · exfalso; exact hj (Fin.ext h2.2.2)
      · rfl
    · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  · rw [ind_false h, mul_zero]; apply Finset.sum_eq_zero; intro j _
    simp only [bandPlus]; split_ifs with h2
    · exact False.elim (h ⟨h2.1, h2.2.1⟩)
    · rfl

private lemma bandPlus_col {m lo hi d : ℕ} (hhi : hi < 2 * m) (v : ℂ) (j : Fin (2 * m + 1)) :
    ∑ i : Fin (2 * m), bandPlus m lo hi d v (i, j) = v * ind (lo + d ≤ j.val ∧ j.val ≤ hi + d) := by
  by_cases h : lo + d ≤ j.val ∧ j.val ≤ hi + d
  · rw [ind_true h, mul_one, Finset.sum_eq_single (⟨j.val - d, by omega⟩ : Fin (2 * m))]
    · simp only [bandPlus]; rw [if_pos (by omega)]
    · intro i _ hi'; simp only [bandPlus]; split_ifs with h2
      · exfalso; exact hi' (Fin.ext (by dsimp; omega))
      · rfl
    · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  · rw [ind_false h, mul_zero]; apply Finset.sum_eq_zero; intro i _
    simp only [bandPlus]; split_ifs with h2
    · exfalso; exact h (by omega)
    · rfl

private lemma bandMinus_row {m lo hi : ℕ} (hlo : 1 ≤ lo) (v : ℂ) (i : Fin (2 * m)) :
    ∑ j : Fin (2 * m + 1), bandMinus m lo hi v (i, j) = v * ind (lo ≤ i.val ∧ i.val ≤ hi) := by
  by_cases h : lo ≤ i.val ∧ i.val ≤ hi
  · rw [ind_true h, mul_one, Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin (2 * m + 1))]
    · simp only [bandMinus]; rw [if_pos (by omega)]
    · intro j _ hj; simp only [bandMinus]; split_ifs with h2
      · exfalso; exact hj (Fin.ext (by dsimp; omega))
      · rfl
    · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  · rw [ind_false h, mul_zero]; apply Finset.sum_eq_zero; intro j _
    simp only [bandMinus]; split_ifs with h2
    · exact False.elim (h ⟨h2.1, h2.2.1⟩)
    · rfl

private lemma bandMinus_col {m lo hi : ℕ} (hhi : hi < 2 * m) (v : ℂ) (j : Fin (2 * m + 1)) :
    ∑ i : Fin (2 * m), bandMinus m lo hi v (i, j) = v * ind (lo ≤ j.val + 1 ∧ j.val + 1 ≤ hi) := by
  by_cases h : lo ≤ j.val + 1 ∧ j.val + 1 ≤ hi
  · rw [ind_true h, mul_one, Finset.sum_eq_single (⟨j.val + 1, by omega⟩ : Fin (2 * m))]
    · dsimp only [bandMinus]; exact if_pos ⟨h.1, h.2, rfl⟩
    · intro i _ hi'; simp only [bandMinus]; split_ifs with h2
      · exfalso; exact hi' (Fin.ext (by dsimp; omega))
      · rfl
    · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  · rw [ind_false h, mul_zero]; apply Finset.sum_eq_zero; intro i _
    simp only [bandMinus]; split_ifs with h2
    · exfalso; exact h (by omega)
    · rfl

private lemma ptFull_row {m r c : ℕ} (hc : c < 2 * m + 1) (v : ℂ) (i : Fin (2 * m)) :
    ∑ j : Fin (2 * m + 1), ptFull m r c v (i, j) = v * ind (i.val = r) := by
  rw [Finset.sum_eq_single (⟨c, hc⟩ : Fin (2 * m + 1))]
  · simp [ptFull, ind]
  · intro j _ hj; simp only [ptFull]; split_ifs with h2
    · exfalso; exact hj (Fin.ext h2.2)
    · rfl
  · intro h0; exact False.elim (h0 (Finset.mem_univ _))

private lemma ptFull_col {m r c : ℕ} (hr : r < 2 * m) (v : ℂ) (j : Fin (2 * m + 1)) :
    ∑ i : Fin (2 * m), ptFull m r c v (i, j) = v * ind (j.val = c) := by
  rw [Finset.sum_eq_single (⟨r, hr⟩ : Fin (2 * m))]
  · simp [ptFull, ind]
  · intro i _ hi; simp only [ptFull]; split_ifs with h2
    · exfalso; exact hi (Fin.ext h2.1)
    · rfl
  · intro h0; exact False.elim (h0 (Finset.mem_univ _))

private lemma zmod_sum_eq_iff_val {m : ℕ} (hm : 1 ≤ m) (r c : ℕ) (hr : r < 2 * m) (hc : c < 2 * m)
    (s : ZMod (2 * m)) :
    ((r : ZMod (2 * m)) + (c : ZMod (2 * m)) = s) ↔
      (r + c = s.val ∨ r + c = 2 * m + s.val) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  nth_rw 1 [← ZMod.natCast_zmod_val s]
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt s.val_lt]
  exact mod_eq_iff_two (n := 2 * m) (x := r + c) (c := s.val) (by omega) s.val_lt

private lemma bandPlus_color {m lo hi d : ℕ} (hm : 3 ≤ m) (hhi : hi + d < 2 * m) (v : ℂ)
    (s : ZMod (2 * m)) :
    (∑ ij : Fin (2 * m) × Fin (2 * m + 1),
      if (ij.1.val : ZMod (2 * m)) + bfnOddH2 m 0 ij.2 = s then bandPlus m lo hi d v ij else 0) =
    v * ind (s.val % 2 = d % 2 ∧ 2 * lo + d ≤ s.val ∧ s.val ≤ 2 * hi + d) +
    v * ind (s.val % 2 = d % 2 ∧ 2 * lo + d ≤ s.val + 2 * m ∧ s.val + 2 * m ≤ 2 * hi + d) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hs : s.val < 2 * m := s.val_lt
  rw [Fintype.sum_prod_type]
  have hinner (i : Fin (2 * m)) :
      (∑ j : Fin (2 * m + 1),
        if (i.val : ZMod (2 * m)) + bfnOddH2 m 0 j = s then bandPlus m lo hi d v (i, j) else 0) =
      (if lo ≤ i.val ∧ i.val ≤ hi ∧ 2 * i.val + d = s.val then v else 0) +
      (if lo ≤ i.val ∧ i.val ≤ hi ∧ 2 * i.val + d = s.val + 2 * m then v else 0) := by
    by_cases h : lo ≤ i.val ∧ i.val ≤ hi
    · rw [Finset.sum_eq_single (⟨i.val + d, by omega⟩ : Fin (2 * m + 1))]
      · have hlt : i.val + d < 2 * m := by omega
        simp only [bfnOddH2, hlt, ↓reduceIte, bandPlus, h.1, h.2, true_and,
          zmod_sum_eq_iff_val (by omega) i.val (i.val + d) i.isLt hlt s]
        split_ifs <;> first | omega | ring
      · intro j _ hj; split_ifs
        · simp only [bandPlus]; split_ifs with h3
          · exfalso; exact hj (Fin.ext h3.2.2)
          · rfl
        · rfl
      · intro h0; exact False.elim (h0 (Finset.mem_univ _))
    · have h0 : ∑ j : Fin (2 * m + 1),
          (if (i.val : ZMod (2 * m)) + bfnOddH2 m 0 j = s then bandPlus m lo hi d v (i, j) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        split_ifs
        · simp only [bandPlus]; rw [if_neg (fun h2 => h ⟨h2.1, h2.2.1⟩)]
        · rfl
      rw [h0]; split_ifs <;> first | tauto | ring
  simp only [hinner, Finset.sum_add_distrib]
  have hpart1 : (∑ i : Fin (2 * m), if lo ≤ i.val ∧ i.val ≤ hi ∧ 2 * i.val + d = s.val then v else 0) =
      v * ind (s.val % 2 = d % 2 ∧ 2 * lo + d ≤ s.val ∧ s.val ≤ 2 * hi + d) := by
    by_cases hp : s.val % 2 = d % 2 ∧ 2 * lo + d ≤ s.val ∧ s.val ≤ 2 * hi + d
    · rw [ind_true hp, mul_one, Finset.sum_eq_single (⟨(s.val - d) / 2, by omega⟩ : Fin (2 * m))]
      · rw [if_pos (by dsimp; omega)]
      · intro i _ hi'; rw [if_neg]; intro h2; exact hi' (Fin.ext (by dsimp; omega))
      · intro h0; exact False.elim (h0 (Finset.mem_univ _))
    · rw [ind_false hp, mul_zero]; apply Finset.sum_eq_zero; intro i _
      rw [if_neg]; intro h2; exact hp (by omega)
  have hpart2 : (∑ i : Fin (2 * m), if lo ≤ i.val ∧ i.val ≤ hi ∧ 2 * i.val + d = s.val + 2 * m then v else 0) =
      v * ind (s.val % 2 = d % 2 ∧ 2 * lo + d ≤ s.val + 2 * m ∧ s.val + 2 * m ≤ 2 * hi + d) := by
    by_cases hp : s.val % 2 = d % 2 ∧ 2 * lo + d ≤ s.val + 2 * m ∧ s.val + 2 * m ≤ 2 * hi + d
    · rw [ind_true hp, mul_one, Finset.sum_eq_single (⟨(s.val + 2 * m - d) / 2, by omega⟩ : Fin (2 * m))]
      · rw [if_pos (by dsimp; omega)]
      · intro i _ hi'; rw [if_neg]; intro h2; exact hi' (Fin.ext (by dsimp; omega))
      · intro h0; exact False.elim (h0 (Finset.mem_univ _))
    · rw [ind_false hp, mul_zero]; apply Finset.sum_eq_zero; intro i _
      rw [if_neg]; intro h2; exact hp (by omega)
  rw [hpart1, hpart2]

private lemma bandMinus_color {m lo hi : ℕ} (hm : 3 ≤ m) (hlo : 1 ≤ lo) (hhi : hi < 2 * m) (v : ℂ)
    (s : ZMod (2 * m)) :
    (∑ ij : Fin (2 * m) × Fin (2 * m + 1),
      if (ij.1.val : ZMod (2 * m)) + bfnOddH2 m 0 ij.2 = s then bandMinus m lo hi v ij else 0) =
    v * ind (s.val % 2 = 1 ∧ 2 * lo ≤ s.val + 1 ∧ s.val + 1 ≤ 2 * hi) +
    v * ind (s.val % 2 = 1 ∧ 2 * lo ≤ s.val + 2 * m + 1 ∧ s.val + 2 * m + 1 ≤ 2 * hi) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hs : s.val < 2 * m := s.val_lt
  rw [Fintype.sum_prod_type]
  have hinner (i : Fin (2 * m)) :
      (∑ j : Fin (2 * m + 1),
        if (i.val : ZMod (2 * m)) + bfnOddH2 m 0 j = s then bandMinus m lo hi v (i, j) else 0) =
      (if lo ≤ i.val ∧ i.val ≤ hi ∧ 2 * i.val = s.val + 1 then v else 0) +
      (if lo ≤ i.val ∧ i.val ≤ hi ∧ 2 * i.val = s.val + 2 * m + 1 then v else 0) := by
    by_cases h : lo ≤ i.val ∧ i.val ≤ hi
    · rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin (2 * m + 1))]
      · have hlt : i.val - 1 < 2 * m := by omega
        have hi1 : 1 ≤ i.val := by omega
        simp only [bfnOddH2, hlt, ↓reduceIte, bandMinus,
          zmod_sum_eq_iff_val (by omega) i.val (i.val - 1) i.isLt hlt s]
        have hpred : lo ≤ i.val ∧ i.val ≤ hi ∧ i.val - 1 + 1 = i.val := ⟨h.1, h.2, by omega⟩
        simp only [hpred, h.1, h.2, true_and, ↓reduceIte]
        split_ifs <;> first | omega | ring
      · intro j _ hj; split_ifs
        · simp only [bandMinus]; split_ifs with h3
          · exfalso; exact hj (Fin.ext (by dsimp; omega))
          · rfl
        · rfl
      · intro h0; exact False.elim (h0 (Finset.mem_univ _))
    · have h0 : ∑ j : Fin (2 * m + 1),
          (if (i.val : ZMod (2 * m)) + bfnOddH2 m 0 j = s then bandMinus m lo hi v (i, j) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        split_ifs
        · simp only [bandMinus]; rw [if_neg (fun h2 => h ⟨h2.1, h2.2.1⟩)]
        · rfl
      rw [h0]; split_ifs <;> first | tauto | ring
  simp only [hinner, Finset.sum_add_distrib]
  have hpart1 : (∑ i : Fin (2 * m), if lo ≤ i.val ∧ i.val ≤ hi ∧ 2 * i.val = s.val + 1 then v else 0) =
      v * ind (s.val % 2 = 1 ∧ 2 * lo ≤ s.val + 1 ∧ s.val + 1 ≤ 2 * hi) := by
    by_cases hp : s.val % 2 = 1 ∧ 2 * lo ≤ s.val + 1 ∧ s.val + 1 ≤ 2 * hi
    · rw [ind_true hp, mul_one, Finset.sum_eq_single (⟨(s.val + 1) / 2, by omega⟩ : Fin (2 * m))]
      · rw [if_pos (by dsimp; omega)]
      · intro i _ hi'; rw [if_neg]; intro h2; exact hi' (Fin.ext (by dsimp; omega))
      · intro h0; exact False.elim (h0 (Finset.mem_univ _))
    · rw [ind_false hp, mul_zero]; apply Finset.sum_eq_zero; intro i _
      rw [if_neg]; intro h2; exact hp (by omega)
  have hpart2 : (∑ i : Fin (2 * m), if lo ≤ i.val ∧ i.val ≤ hi ∧ 2 * i.val = s.val + 2 * m + 1 then v else 0) =
      v * ind (s.val % 2 = 1 ∧ 2 * lo ≤ s.val + 2 * m + 1 ∧ s.val + 2 * m + 1 ≤ 2 * hi) := by
    by_cases hp : s.val % 2 = 1 ∧ 2 * lo ≤ s.val + 2 * m + 1 ∧ s.val + 2 * m + 1 ≤ 2 * hi
    · rw [ind_true hp, mul_one, Finset.sum_eq_single (⟨(s.val + 2 * m + 1) / 2, by omega⟩ : Fin (2 * m))]
      · rw [if_pos (by dsimp; omega)]
      · intro i _ hi'; rw [if_neg]; intro h2; exact hi' (Fin.ext (by dsimp; omega))
      · intro h0; exact False.elim (h0 (Finset.mem_univ _))
    · rw [ind_false hp, mul_zero]; apply Finset.sum_eq_zero; intro i _
      rw [if_neg]; intro h2; exact hp (by omega)
  rw [hpart1, hpart2]

private lemma ptFull_color_std {m r c s0 : ℕ} (hm : 3 ≤ m) (hr : r < 2 * m) (hc : c < 2 * m)
    (hs0 : s0 < 2 * m) (hrc : r + c = s0 ∨ r + c = 2 * m + s0) (v : ℂ) (s : ZMod (2 * m)) :
    (∑ ij : Fin (2 * m) × Fin (2 * m + 1),
      if (ij.1.val : ZMod (2 * m)) + bfnOddH2 m 0 ij.2 = s then ptFull m r c v ij else 0) =
    v * ind (s.val = s0) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  rw [Finset.sum_eq_single ((⟨r, hr⟩, ⟨c, by omega⟩) : Fin (2 * m) × Fin (2 * m + 1))]
  · have hs := s.val_lt
    simp only [bfnOddH2, hc, ↓reduceIte, ptFull, true_and,
      zmod_sum_eq_iff_val (by omega) r c hr hc s, ind]
    split_ifs <;> first | omega | ring
  · intro ⟨i, j⟩ _ hne; split_ifs
    · simp only [ptFull]; rw [if_neg (fun h => hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))]
    · rfl
  · intro h0; exact False.elim (h0 (Finset.mem_univ _))

private lemma ptFull_color_last {m r : ℕ} (hm : 3 ≤ m) (hr : r < 2 * m) (v : ℂ) (s : ZMod (2 * m)) :
    (∑ ij : Fin (2 * m) × Fin (2 * m + 1),
      if (ij.1.val : ZMod (2 * m)) + bfnOddH2 m 0 ij.2 = s then ptFull m r (2 * m) v ij else 0) =
    v * ind (s.val = r) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  rw [Finset.sum_eq_single ((⟨r, hr⟩, ⟨2 * m, by omega⟩) : Fin (2 * m) × Fin (2 * m + 1))]
  · have heq : ((r : ZMod (2 * m)) = s) ↔ s.val = r := by
      nth_rw 1 [← ZMod.natCast_zmod_val s]
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt s.val_lt]; exact eq_comm
    simp only [bfnOddH2, lt_irrefl, ↓reduceIte, Nat.cast_zero, add_zero, ptFull, true_and, heq, ind]
    split_ifs <;> ring
  · intro ⟨i, j⟩ _ hne; split_ifs
    · simp only [ptFull]; rw [if_neg (fun h => hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))]
    · rfl
  · intro h0; exact False.elim (h0 (Finset.mem_univ _))

private def w1Full (m : ℕ) (ij : Fin (2 * m) × Fin (2 * m + 1)) : ℂ :=
  bandPlus m m (2 * m - 1) 0 (-2) ij +
  bandPlus m 0 (m - 3) 1 (-2) ij +
  bandPlus m (m - 1) (2 * m - 2) 1 2 ij +
  bandPlus m 0 (m - 3) 2 2 ij +
  ptFull m (m - 1) (m - 2) (-1) ij + ptFull m m (m - 1) (-1) ij +
  ptFull m 0 1 (-1) ij + ptFull m (m - 3) (m - 2) 1 ij + ptFull m m (m + 1) 1 ij +
  ptFull m (2 * m - 3) (2 * m - 2) (-1) ij + ptFull m (2 * m - 2) (2 * m - 1) (-1) ij +
  ptFull m (2 * m - 1) 0 (-1) ij +
  ptFull m (m - 3) (m - 1) (-1) ij + ptFull m (m - 1) (m + 1) (-1) ij +
  ptFull m (2 * m - 3) (2 * m - 1) 1 ij + ptFull m (2 * m - 2) 0 1 ij +
  ptFull m (2 * m - 1) 1 3 ij +
  ptFull m 0 (2 * m - 2) 1 ij

private def w2Full (m : ℕ) (ij : Fin (2 * m) × Fin (2 * m + 1)) : ℂ :=
  bandPlus m m (2 * m - 1) 0 2 ij +
  bandMinus m 1 m 2 ij +
  bandPlus m 1 m 1 (-2) ij +
  bandPlus m m (2 * m - 3) 2 (-2) ij +
  ptFull m (2 * m - 2) 0 (-2) ij + ptFull m (2 * m - 1) 1 (-2) ij +
  ptFull m (m - 5) (m - 4) 1 ij + ptFull m (m - 5) (m - 3) (-1) ij +
  ptFull m (m - 4) (m - 3) 3 ij + ptFull m (m - 4) (m - 2) (-3) ij +
  ptFull m (m - 3) (m - 4) (-1) ij + ptFull m (m - 3) (m - 2) 3 ij + ptFull m (m - 3) (m - 1) (-2) ij +
  ptFull m (m - 2) (m - 3) (-2) ij + ptFull m (m - 2) (m - 1) 2 ij +
  ptFull m (2 * m - 5) (2 * m - 4) (-1) ij + ptFull m (2 * m - 5) (2 * m) 1 ij +
  ptFull m (2 * m - 4) (2 * m - 4) 1 ij + ptFull m (2 * m - 4) (2 * m - 3) (-2) ij +
  ptFull m (2 * m - 4) (2 * m - 2) 1 ij +
  ptFull m (2 * m - 3) (2 * m - 3) 2 ij + ptFull m (2 * m - 3) (2 * m - 2) (-2) ij +
  ptFull m (2 * m - 3) (2 * m - 1) 1 ij + ptFull m (2 * m - 3) (2 * m) (-1) ij +
  ptFull m (2 * m - 2) (2 * m - 2) 1 ij + ptFull m (2 * m - 2) (2 * m - 1) (-1) ij

private def uFull (m : ℕ) (ij : Fin (2 * m) × Fin (2 * m + 1)) : ℂ :=
  bandPlus m m (2 * m - 1) 0 2 ij +
  bandMinus m 1 m 2 ij +
  bandPlus m 1 m 1 (-2) ij +
  bandPlus m m (2 * m - 3) 2 (-2) ij +
  ptFull m (2 * m - 2) 0 (-2) ij + ptFull m (2 * m - 1) 1 (-2) ij

private def diff20Full (m : ℕ) (ij : Fin (2 * m) × Fin (2 * m + 1)) : ℂ :=
  ptFull m (m - 5) (m - 4) 1 ij + ptFull m (m - 5) (m - 3) (-1) ij +
  ptFull m (m - 4) (m - 3) 3 ij + ptFull m (m - 4) (m - 2) (-3) ij +
  ptFull m (m - 3) (m - 4) (-1) ij + ptFull m (m - 3) (m - 2) 3 ij + ptFull m (m - 3) (m - 1) (-2) ij +
  ptFull m (m - 2) (m - 3) (-2) ij + ptFull m (m - 2) (m - 1) 2 ij +
  ptFull m (2 * m - 5) (2 * m - 4) (-1) ij + ptFull m (2 * m - 5) (2 * m) 1 ij +
  ptFull m (2 * m - 4) (2 * m - 4) 1 ij + ptFull m (2 * m - 4) (2 * m - 3) (-2) ij +
  ptFull m (2 * m - 4) (2 * m - 2) 1 ij +
  ptFull m (2 * m - 3) (2 * m - 3) 2 ij + ptFull m (2 * m - 3) (2 * m - 2) (-2) ij +
  ptFull m (2 * m - 3) (2 * m - 1) 1 ij + ptFull m (2 * m - 3) (2 * m) (-1) ij +
  ptFull m (2 * m - 2) (2 * m - 2) 1 ij + ptFull m (2 * m - 2) (2 * m - 1) (-1) ij

private lemma w2Full_eq_add (m : ℕ) (ij : Fin (2 * m) × Fin (2 * m + 1)) :
    w2Full m ij = uFull m ij + diff20Full m ij := by
  dsimp only [w2Full, uFull, diff20Full]; ring

private lemma w1Full_balanced {m : ℕ} (hm : 5 ≤ m) :
    (∀ i, ∑ j, w1Full m (i, j) = 0) ∧
    (∀ j, ∑ i, w1Full m (i, j) = 0) ∧
    (∀ s : ZMod (2 * m), (∑ ij : Fin (2 * m) × Fin (2 * m + 1),
      if (ij.1.val : ZMod (2 * m)) + bfnOddH2 m 0 ij.2 = s then w1Full m ij else 0) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp (disch := omega) only [w1Full, Finset.sum_add_distrib, bandPlus_row, ptFull_row]
    have h1 : ind (m ≤ i.val ∧ i.val ≤ 2 * m - 1) - ind (m - 1 ≤ i.val ∧ i.val ≤ 2 * m - 2) =
        ind (i.val = 2 * m - 1) - ind (i.val = m - 1) := by
      have := i.isLt; dsimp [ind]; split_ifs <;> first | omega | ring
    linear_combination -2 * h1
  · intro j
    simp (disch := omega) only [w1Full, Finset.sum_add_distrib, bandPlus_col, ptFull_col]
    have h1 : ind (0 + 2 ≤ j.val ∧ j.val ≤ m - 3 + 2) - ind (0 + 1 ≤ j.val ∧ j.val ≤ m - 3 + 1) =
        ind (j.val = m - 1) - ind (j.val = 1) := by
      have := j.isLt; dsimp [ind]; split_ifs <;> first | omega | ring
    have h2 : ind (m + 0 ≤ j.val ∧ j.val ≤ 2 * m - 1 + 0) =
        ind (m - 1 + 1 ≤ j.val ∧ j.val ≤ 2 * m - 2 + 1) := by
      dsimp [ind]; split_ifs <;> first | omega | ring
    linear_combination 2 * h1 - 2 * h2
  · intro s
    have : NeZero (2 * m) := ⟨by omega⟩
    have hs : s.val < 2 * m := s.val_lt
    simp only [w1Full, ite_add_zero, Finset.sum_add_distrib]
    rw [bandPlus_color (by omega) (by omega), bandPlus_color (by omega) (by omega),
        bandPlus_color (by omega) (by omega), bandPlus_color (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 3) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 1) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 1) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 5) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 1) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 5) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 3) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 1) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 4) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 0) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 4) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 2) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 0) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 2) (by omega) (by omega)]
    have heven :
        ind (s.val % 2 = 0 % 2 ∧ 2 * m + 0 ≤ s.val ∧ s.val ≤ 2 * (2 * m - 1) + 0) +
        ind (s.val % 2 = 0 % 2 ∧ 2 * m + 0 ≤ s.val + 2 * m ∧ s.val + 2 * m ≤ 2 * (2 * m - 1) + 0) -
        (ind (s.val % 2 = 2 % 2 ∧ 2 * 0 + 2 ≤ s.val ∧ s.val ≤ 2 * (m - 3) + 2) +
         ind (s.val % 2 = 2 % 2 ∧ 2 * 0 + 2 ≤ s.val + 2 * m ∧ s.val + 2 * m ≤ 2 * (m - 3) + 2)) =
        ind (s.val = 0) + ind (s.val = 2 * m - 2) := by
      dsimp [ind]; split_ifs <;> first | omega | ring
    have hodd :
        ind (s.val % 2 = 1 % 2 ∧ 2 * (m - 1) + 1 ≤ s.val ∧ s.val ≤ 2 * (2 * m - 2) + 1) +
        ind (s.val % 2 = 1 % 2 ∧ 2 * (m - 1) + 1 ≤ s.val + 2 * m ∧ s.val + 2 * m ≤ 2 * (2 * m - 2) + 1) -
        (ind (s.val % 2 = 1 % 2 ∧ 2 * 0 + 1 ≤ s.val ∧ s.val ≤ 2 * (m - 3) + 1) +
         ind (s.val % 2 = 1 % 2 ∧ 2 * 0 + 1 ≤ s.val + 2 * m ∧ s.val + 2 * m ≤ 2 * (m - 3) + 1)) =
        ind (s.val = 2 * m - 3) + ind (s.val = 2 * m - 1) := by
      dsimp [ind]; split_ifs <;> first | omega | ring
    linear_combination -2 * heven + 2 * hodd

private lemma uFull_balanced {m : ℕ} (hm : 5 ≤ m) :
    (∀ i, ∑ j, uFull m (i, j) = 0) ∧
    (∀ j, ∑ i, uFull m (i, j) = 0) ∧
    (∀ s : ZMod (2 * m), (∑ ij : Fin (2 * m) × Fin (2 * m + 1),
      if (ij.1.val : ZMod (2 * m)) + bfnOddH2 m 0 ij.2 = s then uFull m ij else 0) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp (disch := omega) only [uFull, Finset.sum_add_distrib, bandPlus_row, bandMinus_row, ptFull_row]
    have h1 : ind (m ≤ i.val ∧ i.val ≤ 2 * m - 1) - ind (m ≤ i.val ∧ i.val ≤ 2 * m - 3) =
        ind (i.val = 2 * m - 2) + ind (i.val = 2 * m - 1) := by
      have := i.isLt; dsimp [ind]; split_ifs <;> first | omega | ring
    linear_combination 2 * h1
  · intro j
    simp (disch := omega) only [uFull, Finset.sum_add_distrib, bandPlus_col, bandMinus_col, ptFull_col]
    have h1 : ind (m + 0 ≤ j.val ∧ j.val ≤ 2 * m - 1 + 0) + ind (1 ≤ j.val + 1 ∧ j.val + 1 ≤ m) -
        ind (1 + 1 ≤ j.val ∧ j.val ≤ m + 1) - ind (m + 2 ≤ j.val ∧ j.val ≤ 2 * m - 3 + 2) =
        ind (j.val = 0) + ind (j.val = 1) := by
      have := j.isLt; dsimp [ind]; split_ifs <;> first | omega | ring
    linear_combination 2 * h1
  · intro s
    have : NeZero (2 * m) := ⟨by omega⟩
    have hs : s.val < 2 * m := s.val_lt
    simp only [uFull, ite_add_zero, Finset.sum_add_distrib]
    rw [bandPlus_color (by omega) (by omega), bandMinus_color (by omega) (by omega) (by omega),
        bandPlus_color (by omega) (by omega), bandPlus_color (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 2) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 0) (by omega) (by omega)]
    have heven :
        ind (s.val % 2 = 0 % 2 ∧ 2 * m + 0 ≤ s.val ∧ s.val ≤ 2 * (2 * m - 1) + 0) +
        ind (s.val % 2 = 0 % 2 ∧ 2 * m + 0 ≤ s.val + 2 * m ∧ s.val + 2 * m ≤ 2 * (2 * m - 1) + 0) -
        (ind (s.val % 2 = 2 % 2 ∧ 2 * m + 2 ≤ s.val ∧ s.val ≤ 2 * (2 * m - 3) + 2) +
         ind (s.val % 2 = 2 % 2 ∧ 2 * m + 2 ≤ s.val + 2 * m ∧ s.val + 2 * m ≤ 2 * (2 * m - 3) + 2)) =
        ind (s.val = 2 * m - 2) + ind (s.val = 0) := by
      dsimp [ind]; split_ifs <;> first | omega | ring
    have hodd :
        ind (s.val % 2 = 1 ∧ 2 * 1 ≤ s.val + 1 ∧ s.val + 1 ≤ 2 * m) +
        ind (s.val % 2 = 1 ∧ 2 * 1 ≤ s.val + 2 * m + 1 ∧ s.val + 2 * m + 1 ≤ 2 * m) -
        (ind (s.val % 2 = 1 % 2 ∧ 2 * 1 + 1 ≤ s.val ∧ s.val ≤ 2 * m + 1) +
         ind (s.val % 2 = 1 % 2 ∧ 2 * 1 + 1 ≤ s.val + 2 * m ∧ s.val + 2 * m ≤ 2 * m + 1)) = 0 := by
      dsimp [ind]; split_ifs <;> first | omega | ring
    linear_combination 2 * heven + 2 * hodd

private lemma diff20Full_balanced {m : ℕ} (hm : 5 ≤ m) :
    (∀ i, ∑ j, diff20Full m (i, j) = 0) ∧
    (∀ j, ∑ i, diff20Full m (i, j) = 0) ∧
    (∀ s : ZMod (2 * m), (∑ ij : Fin (2 * m) × Fin (2 * m + 1),
      if (ij.1.val : ZMod (2 * m)) + bfnOddH2 m 0 ij.2 = s then diff20Full m ij else 0) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp (disch := omega) only [diff20Full, Finset.sum_add_distrib, ptFull_row]
    ring
  · intro j
    simp (disch := omega) only [diff20Full, Finset.sum_add_distrib, ptFull_col]
    ring
  · intro s
    simp only [diff20Full, ite_add_zero, Finset.sum_add_distrib]
    rw [ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 9) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 8) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 7) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 6) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 7) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 5) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 4) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 5) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 3) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 9) (by omega) (by omega),
        ptFull_color_last (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 8) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 7) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 6) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 6) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 5) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 4) (by omega) (by omega),
        ptFull_color_last (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 4) (by omega) (by omega),
        ptFull_color_std (by omega) (by omega) (by omega) (s0 := 2 * m - 3) (by omega) (by omega)]
    ring

private lemma w1Full_row_m2 {m : ℕ} (hm : 5 ≤ m) (j : Fin (2 * m + 1)) :
    w1Full m (⟨m - 2, by omega⟩, j) = 0 := by
  have hj := j.isLt
  dsimp only [w1Full, bandPlus, ptFull]
  repeat (first | rw [if_neg (by omega)] | rw [if_pos (by omega)])
  ring

private lemma w2Full_row_m2 {m : ℕ} (hm : 5 ≤ m) (j : Fin (2 * m + 1)) :
    w2Full m (⟨m - 2, by omega⟩, j) = 0 := by
  have hj := j.isLt
  dsimp only [w2Full, bandPlus, bandMinus, ptFull]
  by_cases h1 : j.val = m - 3
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    ring
  by_cases h2 : j.val = m - 1
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    ring
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    ring

private lemma w1Full_off {m : ℕ} (hm : 5 ≤ m) (i : Fin (2 * m - 1)) (j : Fin (2 * m + 1))
    (hnot : ¬edgeOddH2 m (2 * m - 5) (2 * m - 3) (by omega) (i, j)) :
    w1Full m (⟨oddRow m i, oddRow_lt (by omega) i⟩, j) = 0 := by
  have hlt := oddRow_lt (by omega : 3 ≤ m) i
  have hne := oddRow_ne (by omega : 3 ≤ m) i
  have hj := j.isLt
  have hnoEven (hjc : j.val < 2 * m) :
      ¬((j.val = oddRow m i + 1 ∨ (oddRow m i + 1 = 2 * m ∧ j.val = 0)) ∨
        (oddRow m i ≠ m - 2 ∧ (j.val = oddRow m i + 2 ∨ oddRow m i + 2 = 2 * m + j.val)) ∨
        (1 ≤ oddRow m i ∧ oddRow m i ≤ m ∧ j.val + 1 = oddRow m i) ∨
        (m ≤ oddRow m i ∧ j.val = oddRow m i) ∨
        (oddRow m i = 0 ∧ j.val = 2 * m - 2)) :=
    fun he => hnot (Or.inl ⟨hjc, he⟩)
  have hbp (lo hi d : ℕ) (v : ℂ) (h : ¬(lo ≤ oddRow m i ∧ oddRow m i ≤ hi ∧ j.val = oddRow m i + d)) :
      bandPlus m lo hi d v (⟨oddRow m i, hlt⟩, j) = 0 := if_neg h
  have hpt (r c : ℕ) (v : ℂ) (h : ¬(oddRow m i = r ∧ j.val = c)) :
      ptFull m r c v (⟨oddRow m i, hlt⟩, j) = 0 := if_neg h
  dsimp only [w1Full]
  rw [hbp _ _ _ _ (fun ⟨h1, h2, h3⟩ => hnoEven (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))),
      hbp _ _ _ _ (fun ⟨h1, h2, h3⟩ => hnoEven (by omega) (Or.inl (Or.inl (by omega)))),
      hbp _ _ _ _ (fun ⟨h1, h2, h3⟩ => hnoEven (by omega) (Or.inl (Or.inl (by omega)))),
      hbp _ _ _ _ (fun ⟨h1, h2, h3⟩ => hnoEven (by omega) (Or.inr (Or.inl ⟨by omega, Or.inl (by omega)⟩))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inl (Or.inl (by omega)))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inl (Or.inl (by omega)))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inl (Or.inl (by omega)))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inl (Or.inl (by omega)))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inl (Or.inl (by omega)))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inl (Or.inr ⟨by omega, by omega⟩))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inr (Or.inl ⟨by omega, Or.inl (by omega)⟩))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inr (Or.inl ⟨by omega, Or.inl (by omega)⟩))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inr (Or.inl ⟨by omega, Or.inl (by omega)⟩))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inr (Or.inl ⟨by omega, Or.inr (by omega)⟩))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inr (Or.inl ⟨by omega, Or.inr (by omega)⟩))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))]
  ring

private lemma w2Full_off {m : ℕ} (hm : 5 ≤ m) (i : Fin (2 * m - 1)) (j : Fin (2 * m + 1))
    (hnot : ¬edgeOddH2 m (2 * m - 5) (2 * m - 3) (by omega) (i, j)) :
    w2Full m (⟨oddRow m i, oddRow_lt (by omega) i⟩, j) = 0 := by
  have hlt := oddRow_lt (by omega : 3 ≤ m) i
  have hne := oddRow_ne (by omega : 3 ≤ m) i
  have hj := j.isLt
  have hnoEven (hjc : j.val < 2 * m) :
      ¬((j.val = oddRow m i + 1 ∨ (oddRow m i + 1 = 2 * m ∧ j.val = 0)) ∨
        (oddRow m i ≠ m - 2 ∧ (j.val = oddRow m i + 2 ∨ oddRow m i + 2 = 2 * m + j.val)) ∨
        (1 ≤ oddRow m i ∧ oddRow m i ≤ m ∧ j.val + 1 = oddRow m i) ∨
        (m ≤ oddRow m i ∧ j.val = oddRow m i) ∨
        (oddRow m i = 0 ∧ j.val = 2 * m - 2)) :=
    fun he => hnot (Or.inl ⟨hjc, he⟩)
  have hno1 : ¬(oddRow m i = 2 * m - 5 ∧ j.val = 2 * m) := fun h => hnot (Or.inr (Or.inl h))
  have hno2 : ¬(oddRow m i = 2 * m - 3 ∧ j.val = 2 * m) := fun h => hnot (Or.inr (Or.inr h))
  have hbp (lo hi d : ℕ) (v : ℂ) (h : ¬(lo ≤ oddRow m i ∧ oddRow m i ≤ hi ∧ j.val = oddRow m i + d)) :
      bandPlus m lo hi d v (⟨oddRow m i, hlt⟩, j) = 0 := if_neg h
  have hbm (lo hi : ℕ) (v : ℂ) (h : ¬(lo ≤ oddRow m i ∧ oddRow m i ≤ hi ∧ j.val + 1 = oddRow m i)) :
      bandMinus m lo hi v (⟨oddRow m i, hlt⟩, j) = 0 := if_neg h
  have hpt (r c : ℕ) (v : ℂ) (h : ¬(oddRow m i = r ∧ j.val = c)) :
      ptFull m r c v (⟨oddRow m i, hlt⟩, j) = 0 := if_neg h
  dsimp only [w2Full]
  rw [hbp _ _ _ _ (fun ⟨h1, h2, h3⟩ => hnoEven (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))),
      hbm _ _ _ (fun ⟨h1, h2, h3⟩ => hnoEven (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))),
      hbp _ _ _ _ (fun ⟨h1, h2, h3⟩ => hnoEven (by omega) (Or.inl (Or.inl (by omega)))),
      hbp _ _ _ _ (fun ⟨h1, h2, h3⟩ => hnoEven (by omega) (Or.inr (Or.inl ⟨by omega, Or.inl (by omega)⟩))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inr (Or.inl ⟨by omega, Or.inr (by omega)⟩))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inr (Or.inl ⟨by omega, Or.inr (by omega)⟩))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inl (Or.inl (by omega)))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inr (Or.inl ⟨by omega, Or.inl (by omega)⟩))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inl (Or.inl (by omega)))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inr (Or.inl ⟨by omega, Or.inl (by omega)⟩))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inl (Or.inl (by omega)))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inr (Or.inl ⟨by omega, Or.inl (by omega)⟩))),
      hpt _ _ _ (fun ⟨h1, _⟩ => hne h1),
      hpt _ _ _ (fun ⟨h1, _⟩ => hne h1),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inl (Or.inl (by omega)))),
      hpt _ _ _ hno1,
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inl (Or.inl (by omega)))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inr (Or.inl ⟨by omega, Or.inl (by omega)⟩))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inl (Or.inl (by omega)))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inr (Or.inl ⟨by omega, Or.inl (by omega)⟩))),
      hpt _ _ _ hno2,
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))),
      hpt _ _ _ (fun ⟨h1, h2⟩ => hnoEven (by omega) (Or.inl (Or.inl (by omega))))]
  ring

private lemma sum_rows_drop_m2 {m : ℕ} (hm : 3 ≤ m) (f : Fin (2 * m) → ℂ)
    (hf : f ⟨m - 2, by omega⟩ = 0) :
    ∑ i : Fin (2 * m - 1), f ⟨oddRow m i, oddRow_lt hm i⟩ = ∑ r : Fin (2 * m), f r := by
  have h1 : ∑ r : Fin (2 * m), f r = ∑ r ∈ Finset.univ.erase ⟨m - 2, by omega⟩, f r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨m - 2, by omega⟩), hf, zero_add]
  rw [h1]
  apply Finset.sum_nbij (fun i : Fin (2 * m - 1) => (⟨oddRow m i, oddRow_lt hm i⟩ : Fin (2 * m)))
  · intro i _; exact Finset.mem_erase.mpr ⟨fun e => oddRow_ne hm i (congrArg Fin.val e), Finset.mem_univ _⟩
  · intro i1 _ i2 _ h; exact oddRow_inj hm (congrArg Fin.val h)
  · intro r hr
    have hne : r.val ≠ m - 2 := fun e => (Finset.mem_erase.mp hr).1 (Fin.ext e)
    exact ⟨oddRowInv m hm r.val r.isLt hne, Finset.mem_univ _, Fin.ext (oddRow_inv hm r.val r.isLt hne)⟩
  · intro i _; rfl

private lemma cast_zmod_add {n₁ n₂ : ℕ} (h : n₁ = n₂) (a b : ZMod n₂) (c : ZMod n₁) :
    (Equiv.cast (congrArg ZMod h.symm) a + Equiv.cast (congrArg ZMod h.symm) b = c) ↔
    (a + b = Equiv.cast (congrArg ZMod h) c) := by
  subst h; rfl

private lemma cast_zmod_inv {n₁ n₂ : ℕ} (h : n₁ = n₂) (c : ZMod n₂) :
    Equiv.cast (congrArg ZMod h) (Equiv.cast (congrArg ZMod h.symm) c) = c := by
  subst h; rfl

private lemma oddH2_solve_even_mid {m : ℕ} (hm : 5 ≤ m) (s : ZMod (2 * m)) (α β : ℂ)
    (t : ℕ) (ht : s.val = t + t) (ht0 : t ≠ 0) (htm1 : t ≠ m - 1) (htm2 : t ≠ m - 2)
    (hvan_at : ∀ (r c : ℕ) (hr : r < 2 * m) (hne : r ≠ m - 2) (hc : c < 2 * m + 1),
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, hc⟩ = s →
      α * w1Full m (⟨r, hr⟩, ⟨c, hc⟩) + β * w2Full m (⟨r, hr⟩, ⟨c, hc⟩) = 0)
    (hcol_std : ∀ (r c : ℕ) (hr : r < 2 * m) (hc : c < 2 * m),
      (r + c = s.val ∨ r + c = 2 * m + s.val) →
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, by omega⟩ = s) :
    α = 0 ∧ β = 0 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hsv : s.val < 2 * m := s.val_lt
  have e1 := hvan_at (t + m) (t + m) (by omega) (by omega) (by omega) (hcol_std (t + m) (t + m) (by omega) (by omega) (by omega))
  have e2 := hvan_at (t + m - 1) (t + m + 1) (by omega) (by omega) (by omega) (hcol_std (t + m - 1) (t + m + 1) (by omega) (by omega) (by omega))
  have hw1_e1 : w1Full m (⟨t + m, by omega⟩, ⟨t + m, by omega⟩) = -2 := by
    dsimp only [w1Full, bandPlus, ptFull]
    repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    ring
  have hw1_e2 : w1Full m (⟨t + m - 1, by omega⟩, ⟨t + m + 1, by omega⟩) = 0 := by
    dsimp only [w1Full, bandPlus, ptFull]
    repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    ring
  have hβ : β = 0 := by
    by_cases htm3 : t = m - 3
    · have hw2_e2 : w2Full m (⟨t + m - 1, by omega⟩, ⟨t + m + 1, by omega⟩) = -1 := by
        dsimp only [w2Full, bandPlus, bandMinus, ptFull]
        repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
        ring
      rw [hw1_e2, hw2_e2] at e2; linear_combination -e2
    · have hw2_e2 : w2Full m (⟨t + m - 1, by omega⟩, ⟨t + m + 1, by omega⟩) = -2 := by
        dsimp only [w2Full, bandPlus, bandMinus, ptFull]
        repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
        ring
      rw [hw1_e2, hw2_e2] at e2; linear_combination -e2 / 2
  rw [hw1_e1, hβ] at e1
  exact ⟨by linear_combination -e1 / 2, hβ⟩

private lemma oddH2_solve_even_0 {m : ℕ} (hm : 5 ≤ m) (s : ZMod (2 * m)) (α β : ℂ)
    (hs : s.val = 0)
    (hvan_at : ∀ (r c : ℕ) (hr : r < 2 * m) (hne : r ≠ m - 2) (hc : c < 2 * m + 1),
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, hc⟩ = s →
      α * w1Full m (⟨r, hr⟩, ⟨c, hc⟩) + β * w2Full m (⟨r, hr⟩, ⟨c, hc⟩) = 0)
    (hcol_std : ∀ (r c : ℕ) (hr : r < 2 * m) (hc : c < 2 * m),
      (r + c = s.val ∨ r + c = 2 * m + s.val) →
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, by omega⟩ = s) :
    α = 0 ∧ β = 0 := by
  have e1 := hvan_at m m (by omega) (by omega) (by omega) (hcol_std m m (by omega) (by omega) (by omega))
  have e2 := hvan_at (m - 1) (m + 1) (by omega) (by omega) (by omega) (hcol_std (m - 1) (m + 1) (by omega) (by omega) (by omega))
  dsimp only [w1Full, w2Full, bandPlus, bandMinus, ptFull] at e1 e2
  repeat (first | rw [if_pos (by omega)] at e1 | rw [if_neg (by omega)] at e1)
  repeat (first | rw [if_pos (by omega)] at e2 | rw [if_neg (by omega)] at e2)
  exact ⟨by linear_combination -e2, by linear_combination (e1 - 2 * e2) / 2⟩

private lemma oddH2_solve_even_m1 {m : ℕ} (hm : 5 ≤ m) (s : ZMod (2 * m)) (α β : ℂ)
    (hs : s.val = 2 * m - 2)
    (hvan_at : ∀ (r c : ℕ) (hr : r < 2 * m) (hne : r ≠ m - 2) (hc : c < 2 * m + 1),
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, hc⟩ = s →
      α * w1Full m (⟨r, hr⟩, ⟨c, hc⟩) + β * w2Full m (⟨r, hr⟩, ⟨c, hc⟩) = 0)
    (hcol_std : ∀ (r c : ℕ) (hr : r < 2 * m) (hc : c < 2 * m),
      (r + c = s.val ∨ r + c = 2 * m + s.val) →
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, by omega⟩ = s) :
    α = 0 ∧ β = 0 := by
  have e1 := hvan_at (2 * m - 1) (2 * m - 1) (by omega) (by omega) (by omega) (hcol_std (2 * m - 1) (2 * m - 1) (by omega) (by omega) (by omega))
  have e2 := hvan_at 0 (2 * m - 2) (by omega) (by omega) (by omega) (hcol_std 0 (2 * m - 2) (by omega) (by omega) (by omega))
  dsimp only [w1Full, w2Full, bandPlus, bandMinus, ptFull] at e1 e2
  repeat (first | rw [if_pos (by omega)] at e1 | rw [if_neg (by omega)] at e1)
  repeat (first | rw [if_pos (by omega)] at e2 | rw [if_neg (by omega)] at e2)
  exact ⟨by linear_combination e2, by linear_combination (e1 + 2 * e2) / 2⟩

private lemma oddH2_solve_even_m2 {m : ℕ} (hm : 5 ≤ m) (s : ZMod (2 * m)) (α β : ℂ)
    (hs : s.val = 2 * m - 4)
    (hvan_at : ∀ (r c : ℕ) (hr : r < 2 * m) (hne : r ≠ m - 2) (hc : c < 2 * m + 1),
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, hc⟩ = s →
      α * w1Full m (⟨r, hr⟩, ⟨c, hc⟩) + β * w2Full m (⟨r, hr⟩, ⟨c, hc⟩) = 0)
    (hcol_std : ∀ (r c : ℕ) (hr : r < 2 * m) (hc : c < 2 * m),
      (r + c = s.val ∨ r + c = 2 * m + s.val) →
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, by omega⟩ = s) :
    α = 0 ∧ β = 0 := by
  have e1 := hvan_at (2 * m - 2) (2 * m - 2) (by omega) (by omega) (by omega) (hcol_std (2 * m - 2) (2 * m - 2) (by omega) (by omega) (by omega))
  have e2 := hvan_at (2 * m - 3) (2 * m - 1) (by omega) (by omega) (by omega) (hcol_std (2 * m - 3) (2 * m - 1) (by omega) (by omega) (by omega))
  dsimp only [w1Full, w2Full, bandPlus, bandMinus, ptFull] at e1 e2
  repeat (first | rw [if_pos (by omega)] at e1 | rw [if_neg (by omega)] at e1)
  repeat (first | rw [if_pos (by omega)] at e2 | rw [if_neg (by omega)] at e2)
  exact ⟨by linear_combination e1 + 3 * e2, by linear_combination e1 + 2 * e2⟩

private lemma oddH2_solve_even {m : ℕ} (hm : 5 ≤ m) (s : ZMod (2 * m)) (α β : ℂ)
    (t : ℕ) (ht : s.val = t + t)
    (hvan_at : ∀ (r c : ℕ) (hr : r < 2 * m) (hne : r ≠ m - 2) (hc : c < 2 * m + 1),
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, hc⟩ = s →
      α * w1Full m (⟨r, hr⟩, ⟨c, hc⟩) + β * w2Full m (⟨r, hr⟩, ⟨c, hc⟩) = 0)
    (hcol_std : ∀ (r c : ℕ) (hr : r < 2 * m) (hc : c < 2 * m),
      (r + c = s.val ∨ r + c = 2 * m + s.val) →
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, by omega⟩ = s) :
    α = 0 ∧ β = 0 := by
  by_cases ht0 : t = 0
  · exact oddH2_solve_even_0 hm s α β (by omega) hvan_at hcol_std
  by_cases htm1 : t = m - 1
  · exact oddH2_solve_even_m1 hm s α β (by omega) hvan_at hcol_std
  by_cases htm2 : t = m - 2
  · exact oddH2_solve_even_m2 hm s α β (by omega) hvan_at hcol_std
  · exact oddH2_solve_even_mid hm s α β t ht ht0 htm1 htm2 hvan_at hcol_std

private lemma oddH2_solve_odd_0 {m : ℕ} (hm : 5 ≤ m) (s : ZMod (2 * m)) (α β : ℂ)
    (hs : s.val = 1)
    (hvan_at : ∀ (r c : ℕ) (hr : r < 2 * m) (hne : r ≠ m - 2) (hc : c < 2 * m + 1),
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, hc⟩ = s →
      α * w1Full m (⟨r, hr⟩, ⟨c, hc⟩) + β * w2Full m (⟨r, hr⟩, ⟨c, hc⟩) = 0)
    (hcol_std : ∀ (r c : ℕ) (hr : r < 2 * m) (hc : c < 2 * m),
      (r + c = s.val ∨ r + c = 2 * m + s.val) →
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, by omega⟩ = s) :
    α = 0 ∧ β = 0 := by
  have e1 := hvan_at 0 1 (by omega) (by omega) (by omega) (hcol_std 0 1 (by omega) (by omega) (by omega))
  have e2 := hvan_at 1 0 (by omega) (by omega) (by omega) (hcol_std 1 0 (by omega) (by omega) (by omega))
  have hw1_e1 : w1Full m (⟨0, by omega⟩, ⟨1, by omega⟩) = -3 := by
    dsimp only [w1Full, bandPlus, ptFull]
    repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    ring
  have hw1_e2 : w1Full m (⟨1, by omega⟩, ⟨0, by omega⟩) = 0 := by
    dsimp only [w1Full, bandPlus, ptFull]
    repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    ring
  have hw2_e2 : w2Full m (⟨1, by omega⟩, ⟨0, by omega⟩) = 2 := by
    dsimp only [w2Full, bandPlus, bandMinus, ptFull]
    repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    ring
  rw [hw1_e2, hw2_e2] at e2
  have hβ : β = 0 := by linear_combination e2 / 2
  rw [hw1_e1, hβ] at e1
  exact ⟨by linear_combination -e1 / 3, hβ⟩

private lemma oddH2_solve_odd_m3 {m : ℕ} (hm : 5 ≤ m) (s : ZMod (2 * m)) (α β : ℂ)
    (hs : s.val = 2 * m - 5)
    (hvan_at : ∀ (r c : ℕ) (hr : r < 2 * m) (hne : r ≠ m - 2) (hc : c < 2 * m + 1),
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, hc⟩ = s →
      α * w1Full m (⟨r, hr⟩, ⟨c, hc⟩) + β * w2Full m (⟨r, hr⟩, ⟨c, hc⟩) = 0)
    (hcol_std : ∀ (r c : ℕ) (hr : r < 2 * m) (hc : c < 2 * m),
      (r + c = s.val ∨ r + c = 2 * m + s.val) →
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, by omega⟩ = s)
    (hcol_last : ∀ (r : ℕ) (hr : r < 2 * m), r = s.val →
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨2 * m, by omega⟩ = s) :
    α = 0 ∧ β = 0 := by
  have e1 := hvan_at (2 * m - 5) (2 * m) (by omega) (by omega) (by omega) (hcol_last (2 * m - 5) (by omega) (by omega))
  have e2 := hvan_at (m - 3) (m - 2) (by omega) (by omega) (by omega) (hcol_std (m - 3) (m - 2) (by omega) (by omega) (by omega))
  dsimp only [w1Full, w2Full, bandPlus, bandMinus, ptFull] at e1 e2
  repeat (first | rw [if_pos (by omega)] at e1 | rw [if_neg (by omega)] at e1)
  repeat (first | rw [if_pos (by omega)] at e2 | rw [if_neg (by omega)] at e2)
  exact ⟨by linear_combination e1 - e2, by linear_combination e1⟩

private lemma oddH2_solve_odd_m2 {m : ℕ} (hm : 5 ≤ m) (s : ZMod (2 * m)) (α β : ℂ)
    (hs : s.val = 2 * m - 3)
    (hvan_at : ∀ (r c : ℕ) (hr : r < 2 * m) (hne : r ≠ m - 2) (hc : c < 2 * m + 1),
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, hc⟩ = s →
      α * w1Full m (⟨r, hr⟩, ⟨c, hc⟩) + β * w2Full m (⟨r, hr⟩, ⟨c, hc⟩) = 0)
    (hcol_std : ∀ (r c : ℕ) (hr : r < 2 * m) (hc : c < 2 * m),
      (r + c = s.val ∨ r + c = 2 * m + s.val) →
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, by omega⟩ = s)
    (hcol_last : ∀ (r : ℕ) (hr : r < 2 * m), r = s.val →
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨2 * m, by omega⟩ = s) :
    α = 0 ∧ β = 0 := by
  have e1 := hvan_at (2 * m - 3) (2 * m) (by omega) (by omega) (by omega) (hcol_last (2 * m - 3) (by omega) (by omega))
  have e2 := hvan_at (m - 1) (m - 2) (by omega) (by omega) (by omega) (hcol_std (m - 1) (m - 2) (by omega) (by omega) (by omega))
  dsimp only [w1Full, w2Full, bandPlus, bandMinus, ptFull] at e1 e2
  repeat (first | rw [if_pos (by omega)] at e1 | rw [if_neg (by omega)] at e1)
  repeat (first | rw [if_pos (by omega)] at e2 | rw [if_neg (by omega)] at e2)
  exact ⟨by linear_combination -2 * e1 - e2, by linear_combination -e1⟩

private lemma oddH2_solve_odd_m1 {m : ℕ} (hm : 5 ≤ m) (s : ZMod (2 * m)) (α β : ℂ)
    (hs : s.val = 2 * m - 1)
    (hvan_at : ∀ (r c : ℕ) (hr : r < 2 * m) (hne : r ≠ m - 2) (hc : c < 2 * m + 1),
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, hc⟩ = s →
      α * w1Full m (⟨r, hr⟩, ⟨c, hc⟩) + β * w2Full m (⟨r, hr⟩, ⟨c, hc⟩) = 0)
    (hcol_std : ∀ (r c : ℕ) (hr : r < 2 * m) (hc : c < 2 * m),
      (r + c = s.val ∨ r + c = 2 * m + s.val) →
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, by omega⟩ = s) :
    α = 0 ∧ β = 0 := by
  have e1 := hvan_at (2 * m - 1) 0 (by omega) (by omega) (by omega) (hcol_std (2 * m - 1) 0 (by omega) (by omega) (by omega))
  have e2 := hvan_at m (m - 1) (by omega) (by omega) (by omega) (hcol_std m (m - 1) (by omega) (by omega) (by omega))
  dsimp only [w1Full, w2Full, bandPlus, bandMinus, ptFull] at e1 e2
  repeat (first | rw [if_pos (by omega)] at e1 | rw [if_neg (by omega)] at e1)
  repeat (first | rw [if_pos (by omega)] at e2 | rw [if_neg (by omega)] at e2)
  exact ⟨by linear_combination -e1, by linear_combination (e2 - e1) / 2⟩

private lemma oddH2_solve_odd_mid {m : ℕ} (hm : 5 ≤ m) (s : ZMod (2 * m)) (α β : ℂ)
    (t : ℕ) (ht : s.val = 2 * t + 1) (ht0 : t ≠ 0) (htm3 : t ≠ m - 3) (htm2 : t ≠ m - 2) (htm1 : t ≠ m - 1)
    (hvan_at : ∀ (r c : ℕ) (hr : r < 2 * m) (hne : r ≠ m - 2) (hc : c < 2 * m + 1),
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, hc⟩ = s →
      α * w1Full m (⟨r, hr⟩, ⟨c, hc⟩) + β * w2Full m (⟨r, hr⟩, ⟨c, hc⟩) = 0)
    (hcol_std : ∀ (r c : ℕ) (hr : r < 2 * m) (hc : c < 2 * m),
      (r + c = s.val ∨ r + c = 2 * m + s.val) →
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, by omega⟩ = s) :
    α = 0 ∧ β = 0 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hsv : s.val < 2 * m := s.val_lt
  have e1 := hvan_at (t + m) (t + m + 1) (by omega) (by omega) (by omega) (hcol_std (t + m) (t + m + 1) (by omega) (by omega) (by omega))
  have e2 := hvan_at (t + 1) t (by omega) (by omega) (by omega) (hcol_std (t + 1) t (by omega) (by omega) (by omega))
  have hw1_e1 : w1Full m (⟨t + m, by omega⟩, ⟨t + m + 1, by omega⟩) = 2 := by
    dsimp only [w1Full, bandPlus, ptFull]
    repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    ring
  have hw1_e2 : w1Full m (⟨t + 1, by omega⟩, ⟨t, by omega⟩) = 0 := by
    dsimp only [w1Full, bandPlus, ptFull]
    repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    ring
  have hβ : β = 0 := by
    by_cases htm4 : t = m - 4
    · have hw2_e2 : w2Full m (⟨t + 1, by omega⟩, ⟨t, by omega⟩) = 1 := by
        dsimp only [w2Full, bandPlus, bandMinus, ptFull]
        repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
        ring
      rw [hw1_e2, hw2_e2] at e2; linear_combination e2
    · have hw2_e2 : w2Full m (⟨t + 1, by omega⟩, ⟨t, by omega⟩) = 2 := by
        dsimp only [w2Full, bandPlus, bandMinus, ptFull]
        repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
        ring
      rw [hw1_e2, hw2_e2] at e2; linear_combination e2 / 2
  rw [hw1_e1, hβ] at e1
  exact ⟨by linear_combination e1 / 2, hβ⟩

private lemma oddH2_solve_odd {m : ℕ} (hm : 5 ≤ m) (s : ZMod (2 * m)) (α β : ℂ)
    (t : ℕ) (ht : s.val = 2 * t + 1)
    (hvan_at : ∀ (r c : ℕ) (hr : r < 2 * m) (hne : r ≠ m - 2) (hc : c < 2 * m + 1),
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, hc⟩ = s →
      α * w1Full m (⟨r, hr⟩, ⟨c, hc⟩) + β * w2Full m (⟨r, hr⟩, ⟨c, hc⟩) = 0)
    (hcol_std : ∀ (r c : ℕ) (hr : r < 2 * m) (hc : c < 2 * m),
      (r + c = s.val ∨ r + c = 2 * m + s.val) →
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, by omega⟩ = s)
    (hcol_last : ∀ (r : ℕ) (hr : r < 2 * m), r = s.val →
      (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨2 * m, by omega⟩ = s) :
    α = 0 ∧ β = 0 := by
  by_cases ht0 : t = 0
  · exact oddH2_solve_odd_0 hm s α β (by omega) hvan_at hcol_std
  by_cases htm3 : t = m - 3
  · exact oddH2_solve_odd_m3 hm s α β (by omega) hvan_at hcol_std hcol_last
  by_cases htm2 : t = m - 2
  · exact oddH2_solve_odd_m2 hm s α β (by omega) hvan_at hcol_std hcol_last
  by_cases htm1 : t = m - 1
  · exact oddH2_solve_odd_m1 hm s α β (by omega) hvan_at hcol_std
  · exact oddH2_solve_odd_mid hm s α β t ht ht0 htm3 htm2 htm1 hvan_at hcol_std

private theorem case_odd_H2 (m : ℕ) (hm : 5 ≤ m) :
    let a := 2 * m - 1
    let r := (a - 1) * (a + 1) - 1
    ∃ mark : Fin (a + 1) ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin (a + 2) → ℂ,
      ∀ F : Fin (a + 1) → Fin a × Fin (a + 2) → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin (a + 2), (x s ij.1 * y s ij.2) * F t ij = 0) →
        (∀ t i, ∑ j, y (mark t) j * F t (i, j) = 0) →
        (∀ t j, ∑ i, x (mark t) i * F t (i, j) = 0) → (∑ t, F t) = 0 → F = 0 := by
  have heq_a1 : (2 * m - 1) + 1 = 2 * m := by omega
  have heq_a2 : (2 * m - 1) + 2 = 2 * m + 1 := by omega
  have hcard : (Finset.univ.filter (edgeOddH2 m (2 * m - 5) (2 * m - 3) (by omega))).card =
      3 * (2 * m) :=
    edgeOddH2_card m (2 * m - 5) (2 * m - 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine from_character_fiber_H2 (2 * m - 1) (by omega)
    (fun ij => edgeOddH2 m (2 * m - 5) (2 * m - 3) (by omega) (ij.1, Fin.cast heq_a2 ij.2))
    (fun i => Equiv.cast (congrArg ZMod heq_a1.symm) (afnOddH2 m i))
    (fun j => Equiv.cast (congrArg ZMod heq_a1.symm) (bfnOddH2 m 0 (Fin.cast heq_a2 j))) ?_ ?_
  · let e : Fin (2 * m - 1) × Fin (2 * m - 1 + 2) ≃ Fin (2 * m - 1) × Fin (2 * m + 1) :=
      Equiv.prodCongr (Equiv.refl _) (Fin.castOrderIso heq_a2).toEquiv
    have hfilt : (Finset.univ.filter (fun ij : Fin (2 * m - 1) × Fin (2 * m - 1 + 2) =>
        edgeOddH2 m (2 * m - 5) (2 * m - 3) (by omega) (ij.1, Fin.cast heq_a2 ij.2))).card =
        (Finset.univ.filter (edgeOddH2 m (2 * m - 5) (2 * m - 3) (by omega))).card := by
      apply Finset.card_bij (fun ij _ => e ij)
      · intro ij hij; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢; exact hij
      · intro a _ b _ h; exact e.injective h
      · intro ij hij; exact ⟨e.symm ij, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢; simpa [e] using hij, e.apply_symm_apply ij⟩
    rw [hfilt, hcard, heq_a1]
  · intro s0 w0 hoff0 hrow0 hcol0 hcolor0 hvan0
    let w : Fin (2 * m - 1) × Fin (2 * m + 1) → ℂ := fun ij => w0 (ij.1, Fin.cast heq_a2.symm ij.2)
    let s : ZMod (2 * m) := Equiv.cast (congrArg ZMod heq_a1) s0
    have hcast_fin (j : Fin (2 * m + 1)) : Fin.cast heq_a2 (Fin.cast heq_a2.symm j) = j := Fin.ext rfl
    have hoff : ∀ ij, ¬edgeOddH2 m (2 * m - 5) (2 * m - 3) (by omega) ij → w ij = 0 := by
      intro ⟨i, j⟩ h; exact hoff0 (i, Fin.cast heq_a2.symm j) (by simpa [hcast_fin] using h)
    have hrow : ∀ i, ∑ j, w (i, j) = 0 := by
      intro i
      exact ((finCongr heq_a2.symm).sum_comp (fun j => w0 (i, j))).trans (hrow0 i)
    have hcol : ∀ j, ∑ i, w (i, j) = 0 := fun j => hcol0 (Fin.cast heq_a2.symm j)
    have hcolor : ∀ c : ZMod (2 * m), (∑ ij : Fin (2 * m - 1) × Fin (2 * m + 1),
        if afnOddH2 m ij.1 + bfnOddH2 m 0 ij.2 = c then w ij else 0) = 0 := by
      intro c
      have h := hcolor0 (Equiv.cast (congrArg ZMod heq_a1.symm) c)
      let e : Fin (2 * m - 1) × Fin (2 * m + 1) ≃ Fin (2 * m - 1) × Fin (2 * m - 1 + 2) :=
        Equiv.prodCongr (Equiv.refl _) (finCongr heq_a2.symm)
      rw [← e.sum_comp] at h
      convert h using 2 with ij
      rcases ij with ⟨i, j⟩
      simp only [e, w, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, finCongr_apply,
        hcast_fin, cast_zmod_add heq_a1, cast_zmod_inv heq_a1]
    have hvan : ∀ ij, afnOddH2 m ij.1 + bfnOddH2 m 0 ij.2 = s → w ij = 0 := by
      intro ⟨i, j⟩ h
      apply hvan0 (i, Fin.cast heq_a2.symm j)
      simp only [hcast_fin]
      exact (cast_zmod_add heq_a1 _ _ s0).mpr h
    let w1 : Fin (2 * m - 1) × Fin (2 * m + 1) → ℂ :=
      fun ij => w1Full m (⟨oddRow m ij.1, oddRow_lt (by omega) ij.1⟩, ij.2)
    let w2 : Fin (2 * m - 1) × Fin (2 * m + 1) → ℂ :=
      fun ij => w2Full m (⟨oddRow m ij.1, oddRow_lt (by omega) ij.1⟩, ij.2)
    obtain ⟨hw1_row, hw1_col, hw1_color⟩ := w1Full_balanced hm
    obtain ⟨hu_row, hu_col, hu_color⟩ := uFull_balanced hm
    obtain ⟨hd_row, hd_col, hd_color⟩ := diff20Full_balanced hm
    have hw2_row (r : Fin (2 * m)) : ∑ j, w2Full m (r, j) = 0 := by
      simp only [w2Full_eq_add, Finset.sum_add_distrib, hu_row r, hd_row r, add_zero]
    have hw2_col (j : Fin (2 * m + 1)) : ∑ r, w2Full m (r, j) = 0 := by
      simp only [w2Full_eq_add, Finset.sum_add_distrib, hu_col j, hd_col j, add_zero]
    have hw2_color (c : ZMod (2 * m)) : (∑ ij : Fin (2 * m) × Fin (2 * m + 1),
        if (ij.1.val : ZMod (2 * m)) + bfnOddH2 m 0 ij.2 = c then w2Full m ij else 0) = 0 := by
      simp only [w2Full_eq_add, ite_add_zero, Finset.sum_add_distrib, hu_color c, hd_color c, add_zero]
    let α : ℂ := w (oddRowInv m (by omega) 0 (by omega) (by omega), ⟨2 * m - 2, by omega⟩)
    let β : ℂ := w (oddRowInv m (by omega) (2 * m - 5) (by omega) (by omega), ⟨2 * m, by omega⟩)
    let w' : Fin (2 * m - 1) × Fin (2 * m + 1) → ℂ := fun ij => w ij - α * w1 ij - β * w2 ij
    have hw1_ex : w1 (oddRowInv m (by omega) 0 (by omega) (by omega), ⟨2 * m - 2, by omega⟩) = 1 := by
      have hr : (⟨oddRow m (oddRowInv m (by omega) 0 (by omega) (by omega)),
          oddRow_lt (by omega) _⟩ : Fin (2 * m)) = ⟨0, by omega⟩ :=
        Fin.ext (oddRow_inv (by omega) 0 (by omega) (by omega))
      dsimp only [w1]; rw [hr]; dsimp only [w1Full, bandPlus, ptFull]
      repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
      ring
    have hw2_ex : w2 (oddRowInv m (by omega) 0 (by omega) (by omega), ⟨2 * m - 2, by omega⟩) = 0 := by
      have hr : (⟨oddRow m (oddRowInv m (by omega) 0 (by omega) (by omega)),
          oddRow_lt (by omega) _⟩ : Fin (2 * m)) = ⟨0, by omega⟩ :=
        Fin.ext (oddRow_inv (by omega) 0 (by omega) (by omega))
      dsimp only [w2]; rw [hr]; dsimp only [w2Full, bandPlus, bandMinus, ptFull]
      repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
      ring
    have hw1_ck : w1 (oddRowInv m (by omega) (2 * m - 5) (by omega) (by omega), ⟨2 * m, by omega⟩) = 0 := by
      have hr : (⟨oddRow m (oddRowInv m (by omega) (2 * m - 5) (by omega) (by omega)),
          oddRow_lt (by omega) _⟩ : Fin (2 * m)) = ⟨2 * m - 5, by omega⟩ :=
        Fin.ext (oddRow_inv (by omega) (2 * m - 5) (by omega) (by omega))
      dsimp only [w1]; rw [hr]; dsimp only [w1Full, bandPlus, ptFull]
      repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
      ring
    have hw2_ck : w2 (oddRowInv m (by omega) (2 * m - 5) (by omega) (by omega), ⟨2 * m, by omega⟩) = 1 := by
      have hr : (⟨oddRow m (oddRowInv m (by omega) (2 * m - 5) (by omega) (by omega)),
          oddRow_lt (by omega) _⟩ : Fin (2 * m)) = ⟨2 * m - 5, by omega⟩ :=
        Fin.ext (oddRow_inv (by omega) (2 * m - 5) (by omega) (by omega))
      dsimp only [w2]; rw [hr]; dsimp only [w2Full, bandPlus, bandMinus, ptFull]
      repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
      ring
    have hw'0 : w' = 0 := by
      apply oddH2_zero_of_extras (m := m) (r1 := 2 * m - 5) (r2 := 2 * m - 3) (L := 0) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) w'
      · intro ⟨i, j⟩ h; simp [w', hoff (i, j) h, w1, w1Full_off hm i j h, w2, w2Full_off hm i j h]
      · intro i
        simp only [w', Finset.sum_sub_distrib, ← Finset.mul_sum, hrow i,
          w1, hw1_row ⟨oddRow m i, oddRow_lt (by omega) i⟩,
          w2, hw2_row ⟨oddRow m i, oddRow_lt (by omega) i⟩, mul_zero, sub_zero]
      · intro j
        have h1 : ∑ i : Fin (2 * m - 1), w1 (i, j) = 0 := by
          dsimp only [w1]
          rw [sum_rows_drop_m2 (by omega) (fun r => w1Full m (r, j)) (w1Full_row_m2 hm j)]
          exact hw1_col j
        have h2 : ∑ i : Fin (2 * m - 1), w2 (i, j) = 0 := by
          dsimp only [w2]
          rw [sum_rows_drop_m2 (by omega) (fun r => w2Full m (r, j)) (w2Full_row_m2 hm j)]
          exact hw2_col j
        simp only [w', Finset.sum_sub_distrib, ← Finset.mul_sum, hcol j, h1, h2, mul_zero, sub_zero]
      · intro c
        have h1 : (∑ ij : Fin (2 * m - 1) × Fin (2 * m + 1),
            if afnOddH2 m ij.1 + bfnOddH2 m 0 ij.2 = c then w1 ij else 0) = 0 := by
          rw [Fintype.sum_prod_type]
          change (∑ x : Fin (2 * m - 1), (fun r : Fin (2 * m) =>
            ∑ y : Fin (2 * m + 1), if (r.val : ZMod (2 * m)) + bfnOddH2 m 0 y = c then w1Full m (r, y) else 0)
            ⟨oddRow m x, oddRow_lt (by omega) x⟩) = 0
          rw [sum_rows_drop_m2 (by omega)
            (fun r => ∑ y : Fin (2 * m + 1), if (r.val : ZMod (2 * m)) + bfnOddH2 m 0 y = c then w1Full m (r, y) else 0)
            (by apply Finset.sum_eq_zero; intro y _; simp [w1Full_row_m2 hm y])]
          simpa only [Fintype.sum_prod_type] using hw1_color c
        have h2 : (∑ ij : Fin (2 * m - 1) × Fin (2 * m + 1),
            if afnOddH2 m ij.1 + bfnOddH2 m 0 ij.2 = c then w2 ij else 0) = 0 := by
          rw [Fintype.sum_prod_type]
          change (∑ x : Fin (2 * m - 1), (fun r : Fin (2 * m) =>
            ∑ y : Fin (2 * m + 1), if (r.val : ZMod (2 * m)) + bfnOddH2 m 0 y = c then w2Full m (r, y) else 0)
            ⟨oddRow m x, oddRow_lt (by omega) x⟩) = 0
          rw [sum_rows_drop_m2 (by omega)
            (fun r => ∑ y : Fin (2 * m + 1), if (r.val : ZMod (2 * m)) + bfnOddH2 m 0 y = c then w2Full m (r, y) else 0)
            (by apply Finset.sum_eq_zero; intro y _; simp [w2Full_row_m2 hm y])]
          simpa only [Fintype.sum_prod_type] using hw2_color c
        have hsp (ij : Fin (2 * m - 1) × Fin (2 * m + 1)) :
            (if afnOddH2 m ij.1 + bfnOddH2 m 0 ij.2 = c then w' ij else 0) =
            (if afnOddH2 m ij.1 + bfnOddH2 m 0 ij.2 = c then w ij else 0) -
            α * (if afnOddH2 m ij.1 + bfnOddH2 m 0 ij.2 = c then w1 ij else 0) -
            β * (if afnOddH2 m ij.1 + bfnOddH2 m 0 ij.2 = c then w2 ij else 0) := by
          split_ifs <;> simp [w']
        simp only [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum, hcolor c, h1, h2, mul_zero, sub_zero]
      · dsimp only [w']; rw [hw1_ex, hw2_ex]; ring
      · dsimp only [w']; rw [hw1_ck, hw2_ck]; ring
    have hw_eq (ij : Fin (2 * m - 1) × Fin (2 * m + 1)) : w ij = α * w1 ij + β * w2 ij := by
      have h := congrFun hw'0 ij; simp only [w', Pi.zero_apply] at h; linear_combination h
    have hvan_at (r c : ℕ) (hr : r < 2 * m) (hne : r ≠ m - 2) (hc : c < 2 * m + 1)
        (hcol_eq : (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, hc⟩ = s) :
        α * w1Full m (⟨r, hr⟩, ⟨c, hc⟩) + β * w2Full m (⟨r, hr⟩, ⟨c, hc⟩) = 0 := by
      let i := oddRowInv m (by omega) r hr hne
      have hi : oddRow m i = r := oddRow_inv (by omega) r hr hne
      have hv := hvan (i, ⟨c, hc⟩) (by simpa only [afnOddH2, hi] using hcol_eq)
      have he := hw_eq (i, ⟨c, hc⟩)
      have h1 : w1 (i, ⟨c, hc⟩) = w1Full m (⟨r, hr⟩, ⟨c, hc⟩) := by
        dsimp only [w1]; congr 2; exact Fin.ext hi
      have h2 : w2 (i, ⟨c, hc⟩) = w2Full m (⟨r, hr⟩, ⟨c, hc⟩) := by
        dsimp only [w2]; congr 2; exact Fin.ext hi
      rw [h1, h2] at he
      exact he.symm.trans hv
    have : NeZero (2 * m) := ⟨by omega⟩
    have hcol_std (r c : ℕ) (hr : r < 2 * m) (hc : c < 2 * m)
        (hsum : r + c = s.val ∨ r + c = 2 * m + s.val) :
        (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨c, by omega⟩ = s := by
      simp only [bfnOddH2, hc, ↓reduceIte]
      exact (zmod_sum_eq_iff_val (by omega) r c hr hc s).mpr hsum
    have hcol_last (r : ℕ) (hr : r < 2 * m) (hsum : r = s.val) :
        (r : ZMod (2 * m)) + bfnOddH2 m 0 ⟨2 * m, by omega⟩ = s := by
      simp only [bfnOddH2, lt_irrefl, ↓reduceIte, Nat.cast_zero, add_zero, hsum, ZMod.natCast_zmod_val]
    have hαβ : α = 0 ∧ β = 0 := by
      rcases Nat.even_or_odd s.val with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact oddH2_solve_even hm s α β t ht hvan_at hcol_std
      · exact oddH2_solve_odd hm s α β t ht hvan_at hcol_std hcol_last
    obtain ⟨hα, hβ⟩ := hαβ
    funext ⟨i, j⟩
    rw [Pi.zero_apply]
    have h := hw_eq (i, Fin.cast heq_a2 j)
    have hfin2 : Fin.cast heq_a2.symm (Fin.cast heq_a2 j) = j := Fin.ext rfl
    simpa only [w, hfin2, hα, hβ, zero_mul, add_zero] using h

end OMA.TwoColGapH2

theorem solution :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro a ha
  rcases Nat.even_or_odd a with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h2m : a = 2 * m := by omega
    subst h2m
    by_cases hm2 : m = 2
    · subst hm2; exact OMA.TwoColGapH2.case_four_H2
    · exact OMA.TwoColGapH2.case_even_H2 m (by omega)
  · by_cases ha5 : a = 5
    · subst ha5; exact OMA.TwoColGapH2.case_five_H2
    by_cases ha7 : a = 7
    · subst ha7; exact OMA.TwoColGapH2.case_seven_H2
    have h2m : a = 2 * (m + 1) - 1 := by omega
    rw [h2m]
    exact OMA.TwoColGapH2.case_odd_H2 (m + 1) (by omega)
end ChildH2

namespace ChildH3
/-! # Perturbed conic square core with `2a - 1` independent normal lines

Perturbing a single entry `y (0, inr 0) (some 1) := 1` of the `LastSliceTwo` conic construction
yields `2a - 1` marked points with pairwise non-collinear row factors and linearly independent
normal lines for every `a ≥ 4`.
-/

namespace OMA.PerturbedConicH3

/-- A real lacunary polynomial with strictly increasing exponents that vanishes at
`n` strictly increasing positive real numbers must have all coefficients zero. -/
private lemma lacunary_real_zero :
    ∀ (n : ℕ) (d : Fin n → ℕ) (_hd : StrictMono d)
      (xs : Fin n → ℝ) (_hxs : StrictMono xs) (_hpos : ∀ i, 0 < xs i)
      (c : Fin n → ℝ),
      (∀ i : Fin n, (∑ j : Fin n, c j * (xs i) ^ (d j)) = 0) →
      c = 0
  | 0, _, _, _, _, _, _, _ => by
      funext j; exact j.elim0
  | n + 1, d, hd, xs, hxs, hpos, c, hvan => by
      let f : ℝ → ℝ := fun t => ∑ j : Fin (n + 1), c j * t ^ (d j - d 0)
      have hf_zero : ∀ i : Fin (n + 1), f (xs i) = 0 := by
        intro i
        have hmul : (xs i) ^ (d 0) * f (xs i) = 0 := by
          dsimp only [f]
          rw [Finset.mul_sum]
          have hterm : ∀ j : Fin (n + 1),
              (xs i) ^ (d 0) * (c j * (xs i) ^ (d j - d 0)) = c j * (xs i) ^ (d j) := by
            intro j
            have hle : d 0 ≤ d j := hd.monotone (Fin.zero_le j)
            rw [show (xs i) ^ (d 0) * (c j * (xs i) ^ (d j - d 0)) =
              c j * ((xs i) ^ (d 0) * (xs i) ^ (d j - d 0)) by ring, ← pow_add,
              Nat.add_sub_of_le hle]
          simp_rw [hterm]
          exact hvan i
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ (ne_of_gt (hpos i)))
      let df : ℝ → ℝ := fun t =>
        ∑ k : Fin n, ((d k.succ - d 0 : ℕ) : ℝ) * c k.succ * t ^ (d k.succ - d 0 - 1)
      have hderiv : ∀ t : ℝ, HasDerivAt f (df t) t := by
        intro t
        have hsum : HasDerivAt f
            (∑ j : Fin (n + 1), c j * (((d j - d 0 : ℕ) : ℝ) * t ^ (d j - d 0 - 1))) t := by
          dsimp only [f]
          simpa using HasDerivAt.fun_sum (u := Finset.univ)
            (fun j _ => (hasDerivAt_pow (d j - d 0) t).const_mul (c j))
        have hEq : (∑ j : Fin (n + 1), c j * (((d j - d 0 : ℕ) : ℝ) * t ^ (d j - d 0 - 1))) = df t := by
          rw [Fin.sum_univ_succ]
          simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, zero_add, df]
          apply Finset.sum_congr rfl
          intro k _
          ring
        rwa [hEq] at hsum
      have hrolle : ∀ i : Fin n, ∃ y : ℝ, xs i.castSucc < y ∧ y < xs i.succ ∧ df y = 0 := by
        intro i
        have hlt : xs i.castSucc < xs i.succ := hxs Fin.castSucc_lt_succ
        have hcont : ContinuousOn f (Set.Icc (xs i.castSucc) (xs i.succ)) :=
          (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        have hd_open : ∀ t ∈ Set.Ioo (xs i.castSucc) (xs i.succ), HasDerivAt f (df t) t :=
          fun t _ => hderiv t
        obtain ⟨y, hy_mem, hy_zero⟩ :=
          exists_hasDerivAt_eq_zero hlt hcont ((hf_zero i.castSucc).trans (hf_zero i.succ).symm) hd_open
        exact ⟨y, hy_mem.1, hy_mem.2, hy_zero⟩
      choose ys hys_lo hys_hi hys_zero using hrolle
      let d' : Fin n → ℕ := fun k => d k.succ - d 0 - 1
      have hd' : StrictMono d' := by
        intro a b hab
        dsimp only [d']
        have h0a : d 0 < d a.succ := hd (Fin.succ_pos a)
        have hab' : d a.succ < d b.succ := hd (Fin.succ_lt_succ_iff.mpr hab)
        omega
      have hys_mono : StrictMono ys := by
        intro a b hab
        have hle : xs a.succ ≤ xs b.castSucc :=
          hxs.monotone (Fin.succ_le_castSucc_iff.mpr hab)
        linarith [hys_hi a, hys_lo b]
      have hys_pos : ∀ i : Fin n, 0 < ys i := fun i => lt_trans (hpos i.castSucc) (hys_lo i)
      let c' : Fin n → ℝ := fun k => ((d k.succ - d 0 : ℕ) : ℝ) * c k.succ
      have hc' : c' = 0 := lacunary_real_zero n d' hd' ys hys_mono hys_pos c' hys_zero
      have hsucc : ∀ k : Fin n, c k.succ = 0 := by
        intro k
        have hk := congrFun hc' k
        dsimp only [c', Pi.zero_apply] at hk
        have hpos_d : (0 : ℝ) < ((d k.succ - d 0 : ℕ) : ℝ) := by
          have h0k : d 0 < d k.succ := hd (Fin.succ_pos k)
          exact_mod_cast (show 0 < d k.succ - d 0 by omega)
        exact (mul_eq_zero.mp hk).resolve_left (ne_of_gt hpos_d)
      have hc0 : c 0 = 0 := by
        have h0 := hf_zero 0
        dsimp only [f] at h0
        rw [Fin.sum_univ_succ] at h0
        simp only [Nat.sub_self, pow_zero, mul_one, hsucc, zero_mul, Finset.sum_const_zero,
          add_zero] at h0
        exact h0
      funext j
      refine Fin.cases hc0 hsucc j

/-- Column-space version over `ℂ` for any real generalized Vandermonde matrix with
strictly increasing exponents and strictly increasing positive real nodes. -/
private lemma lacunary_complex_col_zero {n : ℕ} (d : Fin n → ℕ) (hd : StrictMono d)
    (xs : Fin n → ℝ) (hxs : StrictMono xs) (hpos : ∀ i, 0 < xs i)
    (q : Fin n → ℂ)
    (hvan : ∀ r : Fin n, (∑ k : Fin n, q k * (xs k : ℂ) ^ (d r)) = 0) :
    q = 0 := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun r k => (xs k) ^ (d r))
  have hker : LinearMap.ker (Matrix.mulVecLin M.transpose) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    apply lacunary_real_zero n d hd xs hxs hpos c
    intro i
    have hi := congrFun hc i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply, M, Pi.zero_apply] at hi
    simpa only [mul_comm] using hi
  have hdet_t : M.transpose.det ≠ 0 := by
    intro h0
    have hnot : ¬ LinearMap.ker (Matrix.mulVecLin M.transpose) = ⊥ := by
      intro hbot
      have hinj : Function.Injective (Matrix.mulVecLin M.transpose) :=
        LinearMap.ker_eq_bot.mp hbot
      have hunit : IsUnit M.transpose := Matrix.mulVec_injective_iff_isUnit.mp hinj
      exact (Matrix.isUnit_iff_isUnit_det M.transpose).mp hunit |>.ne_zero h0
    exact hnot hker
  have hdet : M.det ≠ 0 := by rwa [Matrix.det_transpose] at hdet_t
  let MC : Matrix (Fin n) (Fin n) ℂ := Complex.ofRealHom.mapMatrix M
  have hdetC : MC.det ≠ 0 := by
    dsimp only [MC]
    rw [← RingHom.map_det Complex.ofRealHom M]
    exact Complex.ofReal_ne_zero.mpr hdet
  have hmul : MC.mulVec q = 0 := by
    funext r
    simp only [Matrix.mulVec, dotProduct, MC, M, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_pow, Pi.zero_apply]
    simpa only [mul_comm] using hvan r
  have hunitC : IsUnit MC := (Matrix.isUnit_iff_isUnit_det MC).mpr (isUnit_iff_ne_zero.mpr hdetC)
  have hinjC : Function.Injective MC.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hunitC
  exact hinjC (hmul.trans (Matrix.mulVec_zero MC).symm)

section Model

private abbrev B (A : ℕ) : ℕ := A + 2
private abbrev Row (A : ℕ) := Fin 3 ⊕ Fin A
private abbrev Col (A : ℕ) := Option (Fin (B A))
private abbrev Pts (A : ℕ) := Fin (B A) × (Fin 2 ⊕ Fin A)
private abbrev Marks (A : ℕ) := Fin (B A) ⊕ Fin (B A) ⊕ Unit

private def zeroB (A : ℕ) : Fin (B A) := ⟨0, by unfold B; omega⟩
private def oneB (A : ℕ) : Fin (B A) := ⟨1, by unfold B; omega⟩
private def zeroA {A : ℕ} (hA : 1 ≤ A) : Fin A := ⟨0, by omega⟩

private def lam (A : ℕ) : Fin 2 ⊕ Fin A → ℂ :=
  Sum.elim (fun v => if v = 0 then 1 else 0) (fun _ => 2)

private def xVec (A : ℕ) (p : Pts A) : Row A → ℂ :=
  match p.2 with
  | .inl v => Sum.elim (if v = 0 then ![1, (p.1.val : ℂ), (p.1.val : ℂ) ^ 2] else ![0, 1, 2 * (p.1.val : ℂ)]) 0
  | .inr l => Sum.elim ![0, 0, -((p.1.val : ℂ) ^ (l.val + 3))] (fun u => if u = l then 1 else 0)

private def yVec {A : ℕ} (hA : 1 ≤ A) (p : Pts A) : Col A → ℂ
  | none => lam A p.2
  | some j =>
      if j = p.1 then 1
      else if p = (zeroB A, .inr (zeroA hA)) ∧ j = oneB A then 1
      else 0

private def labelEmb {A : ℕ} (hA : 1 ≤ A) : Marks A ↪ Pts A where
  toFun
    | .inl i => (i, .inl 0)
    | .inr (.inl i) => (i, .inl 1)
    | .inr (.inr ()) => (zeroB A, .inr (zeroA hA))
  inj' := by
    rintro (i | i | u) (j | j | v) h
    · exact congrArg Sum.inl (congrArg Prod.fst h)
    · exact ((zero_ne_one : (0 : Fin 2) ≠ 1) (Sum.inl.inj (congrArg Prod.snd h))).elim
    · exact (Sum.inl_ne_inr (congrArg Prod.snd h)).elim
    · exact ((one_ne_zero : (1 : Fin 2) ≠ 0) (Sum.inl.inj (congrArg Prod.snd h))).elim
    · exact congrArg (fun k => Sum.inr (Sum.inl k)) (congrArg Prod.fst h)
    · exact (Sum.inl_ne_inr (congrArg Prod.snd h)).elim
    · exact (Sum.inr_ne_inl (congrArg Prod.snd h)).elim
    · exact (Sum.inr_ne_inl (congrArg Prod.snd h)).elim
    · cases u; cases v; rfl

private lemma second_action_std {A : ℕ} (hA : 1 ≤ A) (p : Pts A)
    (hp : p ≠ (zeroB A, .inr (zeroA hA))) (w : Col A → ℂ) :
    (∑ k, yVec hA p k * w k) = lam A p.2 * w none + w (some p.1) := by
  rw [Fintype.sum_option]
  simp only [yVec, hp, false_and, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private lemma second_action_star {A : ℕ} (hA : 1 ≤ A) (w : Col A → ℂ) :
    (∑ k, yVec hA (zeroB A, .inr (zeroA hA)) k * w k) =
      2 * w none + w (some (zeroB A)) + w (some (oneB A)) := by
  rw [Fintype.sum_option]
  have hne : oneB A ≠ zeroB A := by
    intro h; have := congrArg Fin.val h; simp [oneB, zeroB] at this
  have hsum : (∑ j : Fin (B A), yVec hA (zeroB A, .inr (zeroA hA)) (some j) * w (some j)) =
      w (some (zeroB A)) + w (some (oneB A)) := by
    have hsplit : ∀ j : Fin (B A),
        yVec hA (zeroB A, .inr (zeroA hA)) (some j) * w (some j) =
          (if j = zeroB A then w (some j) else 0) + (if j = oneB A then w (some j) else 0) := by
      intro j
      dsimp only [yVec]
      by_cases h0 : j = zeroB A
      · subst h0; simp [hne.symm]
      · by_cases h1 : j = oneB A
        · subst h1; simp [hne]
        · simp [h0, h1]
    simp_rw [hsplit]
    simp [Finset.sum_add_distrib]
  rw [hsum]
  simp only [yVec, lam, Sum.elim_inr]
  ring

private lemma product_action_std {A : ℕ} (hA : 1 ≤ A) (p : Pts A)
    (hp : p ≠ (zeroB A, .inr (zeroA hA))) (H : Row A × Col A → ℂ) :
    (∑ ij, (xVec A p ij.1 * yVec hA p ij.2) * H ij) =
      ∑ u, xVec A p u * (lam A p.2 * H (u, none) + H (u, some p.1)) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [← second_action_std hA p hp (fun k => H (u, k)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma product_action_star {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ) :
    (∑ ij, (xVec A (zeroB A, .inr (zeroA hA)) ij.1 *
        yVec hA (zeroB A, .inr (zeroA hA)) ij.2) * H ij) =
      2 * H (.inr (zeroA hA), none) + H (.inr (zeroA hA), some (zeroB A)) +
        H (.inr (zeroA hA), some (oneB A)) := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ u : Row A,
      (∑ k, (xVec A (zeroB A, .inr (zeroA hA)) u *
          yVec hA (zeroB A, .inr (zeroA hA)) k) * H (u, k)) =
        xVec A (zeroB A, .inr (zeroA hA)) u *
          (2 * H (u, none) + H (u, some (zeroB A)) + H (u, some (oneB A))) := by
    intro u
    rw [← second_action_star hA (fun k => H (u, k)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [hinner]
  rw [Fintype.sum_sum_type]
  have hleft : (∑ k : Fin 3, xVec A (zeroB A, .inr (zeroA hA)) (.inl k) *
      (2 * H (.inl k, none) + H (.inl k, some (zeroB A)) + H (.inl k, some (oneB A)))) = 0 := by
    simp [Fin.sum_univ_three, xVec, zeroB]
  have hright : (∑ u : Fin A, xVec A (zeroB A, .inr (zeroA hA)) (.inr u) *
      (2 * H (.inr u, none) + H (.inr u, some (zeroB A)) + H (.inr u, some (oneB A)))) =
      2 * H (.inr (zeroA hA), none) + H (.inr (zeroA hA), some (zeroB A)) +
        H (.inr (zeroA hA), some (oneB A)) := by
    simp [xVec, ite_mul]
  rw [hleft, zero_add, hright]

private lemma first_action {A : ℕ} (j : Fin (B A)) (w : Row A → ℂ) :
    (∑ u, xVec A (j, .inl 0) u * w u) =
      w (.inl 0) + (j.val : ℂ) * w (.inl 1) + (j.val : ℂ) ^ 2 * w (.inl 2) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_three, xVec, Matrix.cons_val_two]

private lemma slope_action {A : ℕ} (j : Fin (B A)) (w : Row A → ℂ) :
    (∑ u, xVec A (j, .inl 1) u * w u) =
      w (.inl 1) + 2 * (j.val : ℂ) * w (.inl 2) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_three, xVec, Matrix.cons_val_two]

private lemma extra_action {A : ℕ} (j : Fin (B A)) (l : Fin A) (w : Row A → ℂ) :
    (∑ u, xVec A (j, .inr l) u * w u) =
      w (.inr l) - (j.val : ℂ) ^ (l.val + 3) * w (.inl 2) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_three, xVec, Matrix.cons_val_two, ite_mul,
    Finset.sum_ite_eq']
  ring

private lemma anchor_eq {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (xVec A p ij.1 * yVec hA p ij.2) * H ij = 0) (j : Fin (B A)) :
    (H (.inl 0, none) + H (.inl 0, some j)) +
      (j.val : ℂ) * (H (.inl 1, none) + H (.inl 1, some j)) +
      (j.val : ℂ) ^ 2 * (H (.inl 2, none) + H (.inl 2, some j)) = 0 := by
  have hp : (j, (.inl 0 : Fin 2 ⊕ Fin A)) ≠ (zeroB A, .inr (zeroA hA)) := by
    intro h; exact Sum.inl_ne_inr (congrArg Prod.snd h)
  apply (first_action j (fun u => H (u, none) + H (u, some j))).symm.trans
  simpa only [lam, Sum.elim_inl, if_true, one_mul] using
    (product_action_std hA (j, .inl 0) hp H).symm.trans (prod (j, .inl 0))

private lemma slope_eq {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (xVec A p ij.1 * yVec hA p ij.2) * H ij = 0) (j : Fin (B A)) :
    H (.inl 1, some j) + 2 * (j.val : ℂ) * H (.inl 2, some j) = 0 := by
  have hp : (j, (.inl 1 : Fin 2 ⊕ Fin A)) ≠ (zeroB A, .inr (zeroA hA)) := by
    intro h; exact Sum.inl_ne_inr (congrArg Prod.snd h)
  apply (slope_action j (fun u => H (u, some j))).symm.trans
  simpa [lam] using (product_action_std hA (j, .inl 1) hp H).symm.trans (prod (j, .inl 1))

private lemma extra_eq {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (xVec A p ij.1 * yVec hA p ij.2) * H ij = 0)
    (j : Fin (B A)) (l : Fin A) (hne : ¬(j = zeroB A ∧ l = zeroA hA)) :
    (2 * H (.inr l, none) + H (.inr l, some j)) -
      (j.val : ℂ) ^ (l.val + 3) * (2 * H (.inl 2, none) + H (.inl 2, some j)) = 0 := by
  have hp : (j, (.inr l : Fin 2 ⊕ Fin A)) ≠ (zeroB A, .inr (zeroA hA)) := by
    intro h
    exact hne ⟨congrArg Prod.fst h, Sum.inr.inj (congrArg Prod.snd h)⟩
  apply (extra_action j l (fun u => 2 * H (u, none) + H (u, some j))).symm.trans
  simpa only [lam, Sum.elim_inr] using
    (product_action_std hA (j, .inr l) hp H).symm.trans (prod (j, .inr l))

private lemma extra00_eq {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (xVec A p ij.1 * yVec hA p ij.2) * H ij = 0) :
    2 * H (.inr (zeroA hA), none) + H (.inr (zeroA hA), some (zeroB A)) +
      H (.inr (zeroA hA), some (oneB A)) = 0 :=
  (product_action_star hA H).symm.trans (prod (zeroB A, .inr (zeroA hA)))

private lemma zero_of_none_and_two {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (xVec A p ij.1 * yVec hA p ij.2) * H ij = 0)
    (hnone : ∀ u, H (u, none) = 0) (htwo : ∀ j, H (.inl 2, some j) = 0) :
    H = 0 := by
  have h1 (j : Fin (B A)) : H (.inl 1, some j) = 0 := by
    have hs := slope_eq hA H prod j
    rw [htwo j] at hs; linear_combination hs
  have h0 (j : Fin (B A)) : H (.inl 0, some j) = 0 := by
    have ha := anchor_eq hA H prod j
    rw [hnone (.inl 0), hnone (.inl 1), hnone (.inl 2), h1 j, htwo j] at ha
    linear_combination ha
  have hne10 : oneB A ≠ zeroB A := by
    intro h; have := congrArg Fin.val h; simp [oneB, zeroB] at this
  have hrinr (j : Fin (B A)) (l : Fin A) (hne : ¬(j = zeroB A ∧ l = zeroA hA)) :
      H (.inr l, some j) = 0 := by
    have he := extra_eq hA H prod j l hne
    rw [hnone (.inr l), hnone (.inl 2), htwo j] at he
    linear_combination he
  have h00 : H (.inr (zeroA hA), some (zeroB A)) = 0 := by
    have he := extra00_eq hA H prod
    have h10 := hrinr (oneB A) (zeroA hA) (fun h => hne10 h.1)
    rw [hnone (.inr (zeroA hA)), h10] at he
    linear_combination he
  funext ⟨u, k⟩
  cases k with
  | none => exact hnone u
  | some j =>
      rcases u with r | l
      · fin_cases r
        · exact h0 j
        · exact h1 j
        · exact htwo j
      · by_cases hjl : j = zeroB A ∧ l = zeroA hA
        · rcases hjl with ⟨rfl, rfl⟩; exact h00
        · exact hrinr j l hjl

private lemma formula_inl0 {A : ℕ} (hA : 1 ≤ A) (i : Fin (B A)) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (xVec A p ij.1 * yVec hA p ij.2) * H ij = 0)
    (row : ∀ u, ∑ k, yVec hA (i, .inl 0) k * H (u, k) = 0)
    (col : ∀ k, ∑ u, xVec A (i, .inl 0) u * H (u, k) = 0) :
    let s := H (.inl 2, none)
    (∀ j, H (.inl 2, some j) = if i = j then -s else s) ∧ (s = 0 → H = 0) := by
  intro s
  let I : ℂ := i.val
  have hp : (i, (.inl 0 : Fin 2 ⊕ Fin A)) ≠ (zeroB A, .inr (zeroA hA)) := by
    intro h; exact Sum.inl_ne_inr (congrArg Prod.snd h)
  have selected (u : Row A) : H (u, none) + H (u, some i) = 0 := by
    have h := (second_action_std hA (i, .inl 0) hp (fun k => H (u, k))).symm.trans (row u)
    simpa only [lam, Sum.elim_inl, if_true, one_mul] using h
  have Xarm (k : Col A) : H (.inl 0, k) + I * H (.inl 1, k) + I ^ 2 * H (.inl 2, k) = 0 :=
    (first_action i (fun u => H (u, k))).symm.trans (col k)
  have lastSlope : H (.inl 1, none) + 2 * I * s = 0 := by
    linear_combination selected (.inl 1) + 2 * I * selected (.inl 2) - slope_eq hA H prod i
  have last₁ : H (.inl 1, none) = -2 * I * s := by linear_combination lastSlope
  have last₀ : H (.inl 0, none) = I ^ 2 * s := by
    linear_combination Xarm none - I * lastSlope
  have old₁ (j : Fin (B A)) : H (.inl 1, some j) = -2 * (j.val : ℂ) * H (.inl 2, some j) := by
    linear_combination slope_eq hA H prod j
  have old₀ (j : Fin (B A)) : H (.inl 0, some j) = (j.val : ℂ) ^ 2 * H (.inl 2, some j) -
      (H (.inl 0, none) + (j.val : ℂ) * H (.inl 1, none) + (j.val : ℂ) ^ 2 * s) := by
    linear_combination anchor_eq hA H prod j - (j.val : ℂ) * slope_eq hA H prod j
  have signs (j : Fin (B A)) : H (.inl 2, some j) = if i = j then -s else s := by
    by_cases h : i = j
    · subst j; rw [if_pos rfl]; linear_combination selected (.inl 2)
    · rw [if_neg h]
      have diff : (j.val : ℂ) ≠ I := by
        intro eq; apply h; apply Fin.ext; dsimp only [I] at eq; exact_mod_cast eq.symm
      have fact : ((j.val : ℂ) - I) ^ 2 * (s - H (.inl 2, some j)) = 0 := by
        have hy := Xarm (some j)
        rw [old₀, old₁, last₀, last₁] at hy
        linear_combination -hy
      exact (sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_left
        (pow_ne_zero _ (sub_ne_zero.mpr diff)))).symm
  refine ⟨signs, fun hs => ?_⟩
  apply zero_of_none_and_two hA H prod
  · intro u
    rcases u with r | l
    · fin_cases r
      · change H (.inl (0 : Fin 3), none) = 0; rw [last₀, hs, mul_zero]
      · change H (.inl (1 : Fin 3), none) = 0; rw [last₁, hs, mul_zero]
      · exact hs
    · by_cases hil : i = zeroB A ∧ l = zeroA hA
      · rcases hil with ⟨rfl, rfl⟩
        have hne10 : oneB A ≠ zeroB A := by
          intro h; have := congrArg Fin.val h; simp [oneB, zeroB] at this
        have hsel := selected (.inr (zeroA hA))
        have he1 := extra_eq hA H prod (oneB A) (zeroA hA) (fun h => hne10 h.1)
        have he0 := extra00_eq hA H prod
        have hs1 : H (.inl 2, some (oneB A)) = 0 := by
          rw [signs (oneB A), if_neg hne10.symm, hs]
        have hs' : H (.inl 2, none) = 0 := hs
        rw [hs', hs1] at he1
        linear_combination he1 - he0 + hsel
      · have he := extra_eq hA H prod i l hil
        have hsel_l := selected (.inr l)
        have hsel_2 := selected (.inl 2)
        have hs' : H (.inl 2, none) = 0 := hs
        rw [hs'] at he hsel_2
        linear_combination he - hsel_l + (i.val : ℂ) ^ (l.val + 3) * hsel_2
  · intro j
    rw [signs j, hs, neg_zero, ite_self]

private lemma formula_inl1_ne {A : ℕ} (hA : 1 ≤ A) (i : Fin (B A)) (hi : i ≠ zeroB A)
    (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (xVec A p ij.1 * yVec hA p ij.2) * H ij = 0)
    (row : ∀ u, ∑ k, yVec hA (i, .inl 1) k * H (u, k) = 0)
    (col : ∀ k, ∑ u, xVec A (i, .inl 1) u * H (u, k) = 0) :
    let q := H (.inl 2, none)
    (∀ j, H (.inl 2, some j) = 0) ∧
    (H (.inl 1, none) = -2 * (i.val : ℂ) * q) ∧
    (H (.inl 2, none) = q) ∧
    (∀ l : Fin A, H (.inr l, none) = (i.val : ℂ) ^ (l.val + 3) * q) ∧
    (q = 0 → H = 0) := by
  intro q
  let I : ℂ := i.val
  have hp : (i, (.inl 1 : Fin 2 ⊕ Fin A)) ≠ (zeroB A, .inr (zeroA hA)) := by
    intro h; exact Sum.inl_ne_inr (congrArg Prod.snd h)
  have selected (u : Row A) : H (u, some i) = 0 := by
    have h := (second_action_std hA (i, .inl 1) hp (fun k => H (u, k))).symm.trans (row u)
    simpa [lam] using h
  have Darm (k : Col A) : H (.inl 1, k) + 2 * I * H (.inl 2, k) = 0 :=
    (slope_action i (fun u => H (u, k))).symm.trans (col k)
  have last₁ : H (.inl 1, none) = -2 * I * q := by linear_combination Darm none
  have last₀ : H (.inl 0, none) = I ^ 2 * q := by
    have ha := anchor_eq hA H prod i
    rw [selected (.inl 0), selected (.inl 1), selected (.inl 2)] at ha
    linear_combination ha - I * Darm none
  have signs (j : Fin (B A)) : H (.inl 2, some j) = 0 := by
    by_cases h : i = j
    · subst j; exact selected (.inl 2)
    · have diff : (j.val : ℂ) ≠ I := by
        intro eq; apply h; apply Fin.ext; dsimp only [I] at eq; exact_mod_cast eq.symm
      have fact : (2 * (I - (j.val : ℂ))) * H (.inl 2, some j) = 0 := by
        linear_combination Darm (some j) - slope_eq hA H prod j
      exact (mul_eq_zero.mp fact).resolve_left
        (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm diff)))
  have lastExtra (l : Fin A) : H (.inr l, none) = I ^ (l.val + 3) * q := by
    have he := extra_eq hA H prod i l (fun h => hi h.1)
    rw [selected (.inr l), selected (.inl 2)] at he
    linear_combination he / 2
  refine ⟨signs, last₁, rfl, lastExtra, fun hq => ?_⟩
  apply zero_of_none_and_two hA H prod _ signs
  intro u
  rcases u with r | l
  · fin_cases r
    · change H (.inl (0 : Fin 3), none) = 0; rw [last₀, hq, mul_zero]
    · change H (.inl (1 : Fin 3), none) = 0; rw [last₁, hq, mul_zero]
    · exact hq
  · rw [lastExtra l, hq, mul_zero]

private lemma formula_inl1_zero {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (xVec A p ij.1 * yVec hA p ij.2) * H ij = 0)
    (row : ∀ u, ∑ k, yVec hA (zeroB A, .inl 1) k * H (u, k) = 0)
    (col : ∀ k, ∑ u, xVec A (zeroB A, .inl 1) u * H (u, k) = 0) :
    let q0 := H (.inr (zeroA hA), none)
    (∀ j, H (.inl 2, some j) = 0) ∧
    (∀ u : Row A, H (u, none) = if u = .inr (zeroA hA) then q0 else 0) ∧
    (q0 = 0 → H = 0) := by
  intro q0
  have hp : (zeroB A, (.inl 1 : Fin 2 ⊕ Fin A)) ≠ (zeroB A, .inr (zeroA hA)) := by
    intro h; exact Sum.inl_ne_inr (congrArg Prod.snd h)
  have selected (u : Row A) : H (u, some (zeroB A)) = 0 := by
    have h := (second_action_std hA (zeroB A, .inl 1) hp (fun k => H (u, k))).symm.trans (row u)
    simpa [lam] using h
  have Darm (k : Col A) : H (.inl 1, k) = 0 := by
    have h := (slope_action (zeroB A) (fun u => H (u, k))).symm.trans (col k)
    simpa [zeroB] using h
  have signs (j : Fin (B A)) : H (.inl 2, some j) = 0 := by
    by_cases h : j = zeroB A
    · subst h; exact selected (.inl 2)
    · have hne : (j.val : ℂ) ≠ 0 := by
        intro eq; apply h; apply Fin.ext
        have : j.val = 0 := by exact_mod_cast eq
        simpa [zeroB] using this
      have hs := slope_eq hA H prod j
      rw [Darm (some j), zero_add] at hs
      exact (mul_eq_zero.mp hs).resolve_left (mul_ne_zero (by norm_num) hne)
  have h2none : H (.inl 2, none) = 0 := by
    have hne10 : oneB A ≠ zeroB A := by
      intro h; have := congrArg Fin.val h; simp [oneB, zeroB] at this
    have he1 := extra_eq hA H prod (oneB A) (zeroA hA) (fun h => hne10 h.1)
    have he0 := extra00_eq hA H prod
    rw [selected (.inr (zeroA hA))] at he0
    rw [signs (oneB A)] at he1
    have h1v : ((oneB A).val : ℂ) = 1 := by simp [oneB]
    rw [h1v, one_pow, one_mul, add_zero] at he1
    linear_combination (he0 - he1) / 2
  have h0none : H (.inl 0, none) = 0 := by
    have ha := anchor_eq hA H prod (zeroB A)
    rw [selected (.inl 0)] at ha
    simpa [zeroB] using ha
  have hnone (u : Row A) : H (u, none) = if u = .inr (zeroA hA) then q0 else 0 := by
    rcases u with r | l
    · fin_cases r
      · simp [h0none]
      · simp [Darm none]
      · simp [h2none]
    · by_cases hl : l = zeroA hA
      · subst hl; simp [q0]
      · rw [if_neg (by intro h; exact hl (Sum.inr.inj h))]
        have he := extra_eq hA H prod (zeroB A) l (fun h => hl h.2)
        rw [selected (.inr l), h2none, signs (zeroB A)] at he
        linear_combination he / 2
  refine ⟨signs, hnone, fun hq => ?_⟩
  apply zero_of_none_and_two hA H prod _ signs
  intro u; rw [hnone u, hq, ite_self]

private lemma formula_star {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (xVec A p ij.1 * yVec hA p ij.2) * H ij = 0)
    (row : ∀ u, ∑ k, yVec hA (zeroB A, .inr (zeroA hA)) k * H (u, k) = 0)
    (col : ∀ k, ∑ u, xVec A (zeroB A, .inr (zeroA hA)) u * H (u, k) = 0) :
    let c := H (.inl 0, none)
    (∀ j, H (.inl 2, some j) = 0) ∧
    (∀ u : Row A, H (u, none) = if u = .inl 0 then c else 0) ∧
    (c = 0 → H = 0) := by
  intro c
  have hne10 : oneB A ≠ zeroB A := by
    intro h; have := congrArg Fin.val h; simp [oneB, zeroB] at this
  have hrow (u : Row A) :
      2 * H (u, none) + H (u, some (zeroB A)) + H (u, some (oneB A)) = 0 :=
    (second_action_star hA (fun k => H (u, k))).symm.trans (row u)
  have hcol (k : Col A) : H (.inr (zeroA hA), k) = 0 := by
    have h := (extra_action (zeroB A) (zeroA hA) (fun u => H (u, k))).symm.trans (col k)
    simpa [zeroB] using h
  have h2ne (j : Fin (B A)) (hj : j ≠ zeroB A) : H (.inl 2, some j) = -2 * H (.inl 2, none) := by
    have he := extra_eq hA H prod j (zeroA hA) (fun h => hj h.1)
    rw [hcol none, hcol (some j)] at he
    have hj_ne : (j.val : ℂ) ≠ 0 := by
      intro eq; apply hj; apply Fin.ext
      have : j.val = 0 := by exact_mod_cast eq
      simpa [zeroB] using this
    have hfact : (j.val : ℂ) ^ ((zeroA hA).val + 3) * (2 * H (.inl 2, none) + H (.inl 2, some j)) = 0 := by
      linear_combination -he
    have hsum := (mul_eq_zero.mp hfact).resolve_left (pow_ne_zero _ hj_ne)
    linear_combination hsum
  have h2_0 : H (.inl 2, some (zeroB A)) = 0 := by
    have hr := hrow (.inl 2)
    rw [h2ne (oneB A) hne10] at hr
    linear_combination hr
  have h1_0 : H (.inl 1, some (zeroB A)) = 0 := by
    have hs := slope_eq hA H prod (zeroB A)
    simpa [zeroB] using hs
  have h0v : ((zeroB A).val : ℂ) = 0 := by simp [zeroB]
  have h1v : ((oneB A).val : ℂ) = 1 := by simp [oneB]
  have h1_1 : H (.inl 1, some (oneB A)) = 4 * H (.inl 2, none) := by
    have hs := slope_eq hA H prod (oneB A)
    rw [h2ne (oneB A) hne10, h1v] at hs
    linear_combination hs
  have h1_none : H (.inl 1, none) = -2 * H (.inl 2, none) := by
    have hr := hrow (.inl 1)
    rw [h1_0, h1_1] at hr
    linear_combination hr / 2
  have h0_0 : H (.inl 0, some (zeroB A)) = -H (.inl 0, none) := by
    have ha := anchor_eq hA H prod (zeroB A)
    rw [h0v] at ha
    linear_combination ha
  have h0_1 : H (.inl 0, some (oneB A)) = -H (.inl 0, none) - H (.inl 2, none) := by
    have ha := anchor_eq hA H prod (oneB A)
    rw [h1_none, h1_1, h2ne (oneB A) hne10, h1v] at ha
    linear_combination ha
  have h2_none : H (.inl 2, none) = 0 := by
    have hr := hrow (.inl 0)
    rw [h0_0, h0_1] at hr
    linear_combination -hr
  have signs (j : Fin (B A)) : H (.inl 2, some j) = 0 := by
    by_cases hj : j = zeroB A
    · subst hj; exact h2_0
    · rw [h2ne j hj, h2_none, mul_zero]
  have hnone (u : Row A) : H (u, none) = if u = .inl 0 then c else 0 := by
    rcases u with r | l
    · fin_cases r
      · simp [c]
      · simp [h1_none, h2_none]
      · simp [h2_none]
    · rw [if_neg (by intro h; exact Sum.inr_ne_inl h)]
      by_cases hl : l = zeroA hA
      · subst hl; exact hcol none
      · have hr := hrow (.inr l)
        have he0 := extra_eq hA H prod (zeroB A) l (fun h => hl h.2)
        have he1 := extra_eq hA H prod (oneB A) l (fun h => hne10 h.1)
        rw [h2_none, signs (zeroB A)] at he0
        rw [h2_none, signs (oneB A)] at he1
        linear_combination (he0 + he1 - hr) / 2
  refine ⟨signs, hnone, fun hc => ?_⟩
  apply zero_of_none_and_two hA H prod _ signs
  intro u; rw [hnone u, hc, ite_self]

private lemma signed_zero {n : ℕ} (hn : n ≠ 2) (s : Fin n → ℂ)
    (h : ∀ j : Fin n, (∑ i : Fin n, if i = j then -s i else s i) = 0) :
    s = 0 := by
  have hrew (j : Fin n) : (∑ i : Fin n, s i) - 2 * s j = 0 := by
    have hj := h j
    have hpt (i : Fin n) : (if i = j then -s i else s i) = s i - (if i = j then 2 * s i else 0) := by
      by_cases hij : i = j <;> simp [hij] <;> ring
    simp_rw [hpt] at hj
    simp [Finset.sum_sub_distrib] at hj
    exact hj
  have htot : ((n : ℂ) - 2) * (∑ i : Fin n, s i) = 0 := by
    have hsum : (∑ j : Fin n, ((∑ i : Fin n, s i) - 2 * s j)) = 0 :=
      Finset.sum_eq_zero fun j _ => hrew j
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at hsum
    linear_combination hsum
  have hne : ((n : ℂ) - 2) ≠ 0 := by
    intro eq
    have : (n : ℂ) = 2 := sub_eq_zero.mp eq
    exact hn (by exact_mod_cast this)
  have hS : (∑ i : Fin n, s i) = 0 := (mul_eq_zero.mp htot).resolve_left hne
  funext j
  have hj := hrew j
  rw [hS] at hj
  change s j = 0
  linear_combination -hj / 2

private theorem model_direct {A : ℕ} (hA : 1 ≤ A) :
    (∀ H : Marks A → Row A × Col A → ℂ,
      (∀ t p, ∑ ij, (xVec A p ij.1 * yVec hA p ij.2) * H t ij = 0) →
      (∀ t u, ∑ k, yVec hA (labelEmb hA t) k * H t (u, k) = 0) →
      (∀ t k, ∑ u, xVec A (labelEmb hA t) u * H t (u, k) = 0) →
      (∑ t, H t) = 0 → H = 0) ∧
    (∀ t, xVec A (labelEmb hA t) ≠ 0) ∧
    (∀ s t, s ≠ t → xVec A (labelEmb hA s) ∉ Submodule.span ℂ {xVec A (labelEmb hA t)}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H outer rows cols total
    let s : Fin (B A) → ℂ := fun i => H (.inl i) (.inl 2, none)
    have h0 (i : Fin (B A)) :=
      formula_inl0 hA i (H (.inl i)) (outer (.inl i)) (rows (.inl i)) (cols (.inl i))
    have h1ne (i : Fin (B A)) (hi : i ≠ zeroB A) :=
      formula_inl1_ne hA i hi (H (.inr (.inl i))) (outer (.inr (.inl i)))
        (rows (.inr (.inl i))) (cols (.inr (.inl i)))
    have h1z :=
      formula_inl1_zero hA (H (.inr (.inl (zeroB A)))) (outer (.inr (.inl (zeroB A))))
        (rows (.inr (.inl (zeroB A)))) (cols (.inr (.inl (zeroB A))))
    have hst :=
      formula_star hA (H (.inr (.inr ()))) (outer (.inr (.inr ())))
        (rows (.inr (.inr ()))) (cols (.inr (.inr ())))
    have h1_signs (i : Fin (B A)) (j : Fin (B A)) : H (.inr (.inl i)) (.inl 2, some j) = 0 := by
      by_cases hi : i = zeroB A
      · subst hi; exact h1z.1 j
      · exact (h1ne i hi).1 j
    have hsigned : ∀ j : Fin (B A), (∑ i : Fin (B A), if i = j then -s i else s i) = 0 := by
      intro j
      have he := congrFun total (.inl 2, some j)
      simp only [Finset.sum_apply, Pi.zero_apply, Fintype.sum_sum_type, Fintype.sum_unique] at he
      have hL : ∀ i : Fin (B A), H (.inl i) (.inl 2, some j) = if i = j then -s i else s i :=
        fun i => (h0 i).1 j
      simp only [hL, h1_signs, hst.1, Finset.sum_const_zero, add_zero] at he
      exact he
    have hs0 : s = 0 := signed_zero (by unfold B; omega) s hsigned
    have hH0 (i : Fin (B A)) : H (.inl i) = 0 := (h0 i).2 (congrFun hs0 i)
    -- Now solve for q_k (k : Fin (A + 1)), corresponding to i = k.succ != zeroB A!
    let q : Fin (A + 1) → ℂ := fun k => H (.inr (.inl k.succ)) (.inl 2, none)
    have hsucc_ne (k : Fin (A + 1)) : (k.succ : Fin (B A)) ≠ zeroB A := by
      intro h; have := congrArg Fin.val h; simp [zeroB] at this
    have htotal_none (u : Row A) :
        H (.inr (.inl (zeroB A))) (u, none) +
          (∑ k : Fin (A + 1), H (.inr (.inl k.succ)) (u, none)) +
          H (.inr (.inr ())) (u, none) = 0 := by
      have he := congrFun total (u, none)
      simp only [Finset.sum_apply, Pi.zero_apply, Fintype.sum_sum_type, Fintype.sum_unique,
        hH0, Finset.sum_const_zero, zero_add] at he
      have hsplit : (∑ i : Fin (B A), H (.inr (.inl i)) (u, none)) =
          H (.inr (.inl (zeroB A))) (u, none) +
            ∑ k : Fin (A + 1), H (.inr (.inl k.succ)) (u, none) := by
        simpa [B, zeroB] using Fin.sum_univ_succ (fun i : Fin (A + 2) => H (.inr (.inl i)) (u, none))
      rw [hsplit] at he
      exact he
    let d : Fin (A + 1) → ℕ := fun r =>
      if r.val = 0 then 0 else if r.val = 1 then 1 else r.val + 2
    have hd : StrictMono d := by
      intro r1 r2 hlt
      dsimp only [d]
      split_ifs <;> omega
    let xs : Fin (A + 1) → ℝ := fun k => (k.val + 1 : ℝ)
    have hxs : StrictMono xs := by
      intro k1 k2 hlt; dsimp only [xs]; exact_mod_cast (show k1.val + 1 < k2.val + 1 by omega)
    have hpos : ∀ k : Fin (A + 1), 0 < xs k := by
      intro k; dsimp only [xs]; positivity
    have hq_zero : q = 0 := by
      apply lacunary_complex_col_zero d hd xs hxs hpos q
      intro r
      by_cases hr0 : r.val = 0
      · have hdr : d r = 0 := by dsimp only [d]; rw [if_pos hr0]
        rw [hdr]
        have he := htotal_none (.inl 2)
        have hz : H (.inr (.inl (zeroB A))) (.inl 2, none) = 0 := by
          rw [h1z.2.1 (.inl 2)]; simp
        have hstz : H (.inr (.inr ())) (.inl 2, none) = 0 := by
          rw [hst.2.1 (.inl 2)]; simp
        rw [hz, hstz, zero_add, add_zero] at he
        simpa [q] using he
      · by_cases hr1 : r.val = 1
        · have hdr : d r = 1 := by dsimp only [d]; rw [if_neg hr0, if_pos hr1]
          rw [hdr]
          have he := htotal_none (.inl 1)
          have hz : H (.inr (.inl (zeroB A))) (.inl 1, none) = 0 := by
            rw [h1z.2.1 (.inl 1)]; simp
          have hstz : H (.inr (.inr ())) (.inl 1, none) = 0 := by
            rw [hst.2.1 (.inl 1)]; simp
          rw [hz, hstz, zero_add, add_zero] at he
          have hterm : ∀ k : Fin (A + 1),
              H (.inr (.inl k.succ)) (.inl 1, none) =
                (-2 : ℂ) * (q k * (xs k : ℂ) ^ 1) := by
            intro k
            rw [(h1ne k.succ (hsucc_ne k)).2.1]
            dsimp only [q, xs]; simp only [Fin.val_succ]; push_cast; ring
          simp_rw [hterm, ← Finset.mul_sum] at he
          exact (mul_eq_zero.mp he).resolve_left (by norm_num)
        · have hdr : d r = r.val + 2 := by dsimp only [d]; rw [if_neg hr0, if_neg hr1]
          rw [hdr]
          have hrl : r.val - 1 < A := by omega
          let l : Fin A := ⟨r.val - 1, hrl⟩
          have hl_ne : l ≠ zeroA hA := by
            intro h; have := congrArg Fin.val h; simp [l, zeroA] at this; omega
          have he := htotal_none (.inr l)
          have hz : H (.inr (.inl (zeroB A))) (.inr l, none) = 0 := by
            rw [h1z.2.1 (.inr l), if_neg (fun h => hl_ne (Sum.inr.inj h))]
          have hstz : H (.inr (.inr ())) (.inr l, none) = 0 := by
            rw [hst.2.1 (.inr l)]; simp
          rw [hz, hstz, zero_add, add_zero] at he
          have hterm : ∀ k : Fin (A + 1),
              H (.inr (.inl k.succ)) (.inr l, none) = q k * (xs k : ℂ) ^ (r.val + 2) := by
            intro k
            rw [(h1ne k.succ (hsucc_ne k)).2.2.2.1 l]
            have hexp : l.val + 3 = r.val + 2 := by dsimp only [l]; omega
            rw [hexp]
            dsimp only [q, xs]; simp only [Fin.val_succ]; push_cast; ring
          simpa only [hterm] using he
    have hH1ne (k : Fin (A + 1)) : H (.inr (.inl k.succ)) = 0 :=
      (h1ne k.succ (hsucc_ne k)).2.2.2.2 (congrFun hq_zero k)
    have hq0_zero : H (.inr (.inl (zeroB A))) (.inr (zeroA hA), none) = 0 := by
      have he := htotal_none (.inr (zeroA hA))
      have hstz : H (.inr (.inr ())) (.inr (zeroA hA), none) = 0 := by
        rw [hst.2.1 (.inr (zeroA hA))]; simp
      simp only [hH1ne, Pi.zero_apply, Finset.sum_const_zero, add_zero, hstz] at he
      exact he
    have hH1z : H (.inr (.inl (zeroB A))) = 0 := h1z.2.2 hq0_zero
    have hc_zero : H (.inr (.inr ())) (.inl 0, none) = 0 := by
      have he := htotal_none (.inl 0)
      simp only [hH1z, hH1ne, Pi.zero_apply, Finset.sum_const_zero, zero_add] at he
      exact he
    have hHst : H (.inr (.inr ())) = 0 := hst.2.2 hc_zero
    funext t
    rcases t with i | i | u
    · exact hH0 i
    · refine Fin.cases hH1z hH1ne i
    · cases u; exact hHst
  · rintro (i | i | u) he
    · exact one_ne_zero (congrFun he (.inl (0 : Fin 3)))
    · exact one_ne_zero (congrFun he (.inl (1 : Fin 3)))
    · cases u
      have h := congrFun he (.inr (zeroA hA))
      change (if zeroA hA = zeroA hA then (1 : ℂ) else 0) = 0 at h
      simp at h
  · intro s t hne hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    -- hc : c • xVec A (labelEmb hA t) = xVec A (labelEmb hA s)
    have he : xVec A (labelEmb hA s) = c • xVec A (labelEmb hA t) := hc.symm
    rcases s with i | i | u <;> rcases t with j | j | v
    · have h0 := congrFun he (.inl (0 : Fin 3))
      have h1 := congrFun he (.inl (1 : Fin 3))
      change (1 : ℂ) = c * 1 at h0
      change (i.val : ℂ) = c * (j.val : ℂ) at h1
      rw [mul_one] at h0; rw [← h0, one_mul] at h1
      exact hne (congrArg Sum.inl (Fin.ext (by exact_mod_cast h1)))
    · have h0 := congrFun he (.inl (0 : Fin 3))
      change (1 : ℂ) = c * 0 at h0
      exact one_ne_zero (h0.trans (mul_zero c))
    · cases v
      have h0 := congrFun he (.inl (0 : Fin 3))
      change (1 : ℂ) = c * 0 at h0
      exact one_ne_zero (h0.trans (mul_zero c))
    · have h0 := congrFun he (.inl (0 : Fin 3))
      have h1 := congrFun he (.inl (1 : Fin 3))
      change (0 : ℂ) = c * 1 at h0
      change (1 : ℂ) = c * (j.val : ℂ) at h1
      rw [mul_one] at h0; rw [← h0, zero_mul] at h1
      exact one_ne_zero h1
    · have h1 := congrFun he (.inl (1 : Fin 3))
      have h2 := congrFun he (.inl (2 : Fin 3))
      change (1 : ℂ) = c * 1 at h1
      change 2 * (i.val : ℂ) = c * (2 * (j.val : ℂ)) at h2
      rw [mul_one] at h1; rw [← h1, one_mul] at h2
      have h : (i.val : ℂ) = (j.val : ℂ) := by linear_combination h2 / 2
      exact hne (congrArg (fun k => Sum.inr (Sum.inl k)) (Fin.ext (by exact_mod_cast h)))
    · cases v
      have h1 := congrFun he (.inl (1 : Fin 3))
      change (1 : ℂ) = c * 0 at h1
      exact one_ne_zero (h1.trans (mul_zero c))
    · cases u
      have h := congrFun he (.inr (zeroA hA))
      change (if zeroA hA = zeroA hA then (1 : ℂ) else 0) = c * 0 at h
      simp at h
    · cases u
      have h := congrFun he (.inr (zeroA hA))
      change (if zeroA hA = zeroA hA then (1 : ℂ) else 0) = c * 0 at h
      simp at h
    · cases u; cases v; exact hne rfl

end Model

end OMA.PerturbedConicH3

theorem solution :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  classical
  intro a ha
  obtain ⟨A, rfl⟩ : ∃ A, a = A + 3 := ⟨a - 3, by omega⟩
  have hA : 1 ≤ A := by omega
  let ea : OMA.PerturbedConicH3.Row A ≃ Fin (A + 3) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 3 A))
  let eb : OMA.PerturbedConicH3.Col A ≃ Fin (A + 3) :=
    (finSuccEquiv (A + 2)).symm
  have hP : Fintype.card (OMA.PerturbedConicH3.Pts A) = (A + 3 - 1) * (A + 3 - 1) := by
    simp [OMA.PerturbedConicH3.Pts, OMA.PerturbedConicH3.B]; omega
  have hQ : Fintype.card (OMA.PerturbedConicH3.Marks A) = 2 * (A + 3) - 1 := by
    simp [OMA.PerturbedConicH3.Marks, OMA.PerturbedConicH3.B]; omega
  let ep : OMA.PerturbedConicH3.Pts A ≃ Fin ((A + 3 - 1) * (A + 3 - 1)) :=
    (Fintype.equivFin _).trans (finCongr hP)
  let eq : OMA.PerturbedConicH3.Marks A ≃ Fin (2 * (A + 3) - 1) :=
    (Fintype.equivFin _).trans (finCongr hQ)
  obtain ⟨hdirect, hnz, hsep⟩ := OMA.PerturbedConicH3.model_direct hA
  let mark : Fin (2 * (A + 3) - 1) ↪ Fin ((A + 3 - 1) * (A + 3 - 1)) :=
    (eq.symm.toEmbedding.trans (OMA.PerturbedConicH3.labelEmb hA)).trans ep.toEmbedding
  let X (s : Fin ((A + 3 - 1) * (A + 3 - 1))) (i : Fin (A + 3)) : ℂ :=
    OMA.PerturbedConicH3.xVec A (ep.symm s) (ea.symm i)
  let Y (s : Fin ((A + 3 - 1) * (A + 3 - 1))) (j : Fin (A + 3)) : ℂ :=
    OMA.PerturbedConicH3.yVec hA (ep.symm s) (eb.symm j)
  refine ⟨mark, X, Y, ?_, ?_, ?_⟩
  · intro t he
    apply hnz (eq.symm t)
    funext u
    have h := congrFun he (ea u)
    simpa [X, mark] using h
  · intro s t hne hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    apply hsep (eq.symm s) (eq.symm t) (fun h => hne (eq.symm.injective h))
    rw [Submodule.mem_span_singleton]
    refine ⟨c, ?_⟩
    funext u
    have h := congrFun hc (ea u)
    simpa [X, mark] using h
  · intro F prods rows cols total
    let G (t : OMA.PerturbedConicH3.Marks A)
        (ij : OMA.PerturbedConicH3.Row A × OMA.PerturbedConicH3.Col A) : ℂ :=
      F (eq t) (ea ij.1, eb ij.2)
    have hprod (t : OMA.PerturbedConicH3.Marks A) (p : OMA.PerturbedConicH3.Pts A) :
        ∑ ij, (OMA.PerturbedConicH3.xVec A p ij.1 * OMA.PerturbedConicH3.yVec hA p ij.2) * G t ij = 0 := by
      have h := prods (eq t) (ep p)
      rw [← (ea.prodCongr eb).sum_comp] at h
      simpa [X, Y, G, Equiv.prodCongr_apply, Prod.map] using h
    have hrows (t : OMA.PerturbedConicH3.Marks A) (u : OMA.PerturbedConicH3.Row A) :
        ∑ k, OMA.PerturbedConicH3.yVec hA (OMA.PerturbedConicH3.labelEmb hA t) k * G t (u, k) = 0 := by
      have h := rows (eq t) (ea u)
      rw [← eb.sum_comp] at h
      simpa [mark, Y, G] using h
    have hcols (t : OMA.PerturbedConicH3.Marks A) (k : OMA.PerturbedConicH3.Col A) :
        ∑ u, OMA.PerturbedConicH3.xVec A (OMA.PerturbedConicH3.labelEmb hA t) u * G t (u, k) = 0 := by
      have h := cols (eq t) (eb k)
      rw [← ea.sum_comp] at h
      simpa [mark, X, G] using h
    have htotal : (∑ t, G t) = 0 := by
      rw [← eq.sum_comp] at total
      funext ij
      simpa [G, Finset.sum_apply] using congrFun total (ea ij.1, eb ij.2)
    have hz := hdirect G hprod hrows hcols htotal
    funext t ij
    simpa [G] using congrFun (congrFun hz (eq.symm t)) (ea.symm ij.1, eb.symm ij.2)
end ChildH3

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 :=
  OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.main ChildH1.solution ChildH2.solution ChildH3.solution
