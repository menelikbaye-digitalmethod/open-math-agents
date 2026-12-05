import OMAStatements.S_oeis_a259762

/-!
Jon E. Schoenfield's product-order universality conjecture (OEIS A259762)
fails at eight points. The integer tuple (318,186,148,127,122,118,115,109)
has 36 distinct pair products, yet seven of its comparisons already require
maximum at least 318. Schoenfield's extremal recurrence gives a candidate
maximum 307. The certified inequality argument only needs its upper bound.
-/


namespace Schoenfield
private abbrev I := Fin 8
private def core (x : I → ℕ) : Prop :=
  x 5*x 5<x 4*x 6 ∧ x 2*x 2<x 1*x 5 ∧ x 4*x 4<x 3*x 5 ∧
  x 3*x 3<x 2*x 7 ∧ x 1*x 1<x 0*x 7 ∧ x 6*x 6<x 4*x 7 ∧ x 3*x 7<x 5*x 5

private def ceilingRoot (n : ℕ) := Nat.sqrt (n-1)
private lemma root_bound {k a b A B : ℕ} (h : k*k < a*b) (ha : a ≤ A) (hb : b ≤ B) :
    k ≤ ceilingRoot (A*B) :=
  Nat.le_sqrt.mpr (Nat.le_sub_one_of_lt (h.trans_le (Nat.mul_le_mul ha hb)))

private def bounds (l h L H : ℕ) : Bool := Id.run do
  if l+1 ≥ H then return true
  let b := ceilingRoot (317*h)
  let c := ceilingRoot (b*H)
  let d := min (ceilingRoot (c*h)) ((H*H-1)/l)
  let e := ceilingRoot (d*H)
  let g := ceilingRoot (e*h)
  return decide (e*g ≤ L*L ∨ g ≤ l ∨ e ≤ L)

private theorem bounds_fail {x : I → ℕ} (_hp : ∀ i, 0 < x i) (dec : StrictAnti x)
    (top : x 0 ≤ 317) (hc : core x) {l h L H : ℕ}
    (hl : 0 < l) (a1 : l ≤ x 7) (a2 : x 7 ≤ h) (a3 : L ≤ x 5) (a4 : x 5 ≤ H) :
    bounds l h L H = false := by
  obtain ⟨s1,s2,s3,s4,s5,s6,s7⟩ := hc
  have z1 := dec (show (5:I)<6 by decide)
  have z2 := dec (show (6:I)<7 by decide)
  have bl := root_bound s5 top a2
  have cl := root_bound s2 bl a4
  have dl := root_bound s4 cl a2
  have dr : x 3 ≤ (H*H-1)/l := (Nat.le_div_iff_mul_le hl).mpr
    (Nat.le_sub_one_of_lt (((Nat.mul_le_mul_left (x 3) a1).trans_lt s7).trans_le
      (Nat.mul_le_mul a4 a4)))
  have el := root_bound s3 (le_min dl dr) a4
  have gl := root_bound s6 el a2
  have hw := (Nat.mul_le_mul a3 a3).trans_lt (s1.trans_le (Nat.mul_le_mul el gl))
  have impossible : ¬ l+1 ≥ H := by omega
  simp only [bounds, Id.run, impossible, if_false, pure, Pure.pure, decide_eq_false_iff_not]
  have z3 := dec (show (4:I)<5 by decide)
  omega

private def passes : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, l,h,L,H => bounds l h L H
  | n+1,l,h,L,H =>
    if bounds l h L H then true
    else if h-l > H-L then
      let m := (l+h)/2
      passes n l m L H && passes n (m+1) h L H
    else
      let m := (L+H)/2
      passes n l h L m && passes n l h (m+1) H

private theorem passes_fail {x : I → ℕ} (hp : ∀ i, 0<x i) (dec : StrictAnti x)
    (top : x 0 ≤ 317) (hc : core x) (n l h L H : ℕ)
    (hl : 0 < l) (a1 : l ≤ x 7) (a2 : x 7 ≤ h) (a3 : L ≤ x 5) (a4 : x 5 ≤ H) :
    passes n l h L H = false := by
  induction n generalizing l h L H with
  | zero => exact bounds_fail hp dec top hc hl a1 a2 a3 a4
  | succ n ih =>
    simp only [passes, bounds_fail hp dec top hc hl a1 a2 a3 a4, Bool.false_eq_true, if_false]
    split
    · by_cases e : x 7 ≤ (l+h)/2
      · simp [ih _ _ _ _ hl a1 e a3 a4]
      · simp [ih _ _ _ _ (by omega : 0 < (l+h)/2+1) (by omega : (l+h)/2+1 ≤ x 7) a2 a3 a4]
    · by_cases e : x 5 ≤ (L+H)/2
      · simp [ih _ _ _ _ hl a1 a2 a3 e]
      · simp [ih _ _ _ _ hl a1 a2 (by omega : (L+H)/2+1 ≤ x 5) a4]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem checked : passes 20 1 317 1 317 = true := by decide +kernel

theorem noEight317 (x : Fin 8 → ℕ) (hpos : ∀ i, 0 < x i) (hdec : StrictAnti x)
    (htop : x 0 ≤ 317)
    (c1 : x 5*x 5 < x 4*x 6) (c2 : x 2*x 2 < x 1*x 5)
    (c3 : x 4*x 4 < x 3*x 5) (c4 : x 3*x 3 < x 2*x 7)
    (c5 : x 1*x 1 < x 0*x 7) (c6 : x 6*x 6 < x 4*x 7)
    (c7 : x 3*x 7 < x 5*x 5) : False := by
  have e := passes_fail hpos hdec htop ⟨c1,c2,c3,c4,c5,c6,c7⟩ 20 1 317 1 317
    (by decide) (hpos 7) ((hdec.antitone (show (0:I)≤7 by decide)).trans htop)
    (hpos 5) ((hdec.antitone (show (0:I)≤5 by decide)).trans htop)
  rw [checked] at e
  contradiction
theorem noEight (x : Fin 8 → ℕ) (hpos : ∀ i, 0 < x i) (hdec : StrictAnti x)
    (htop : x 0 ≤ 307)
    (c1 : x 5*x 5 < x 4*x 6) (c2 : x 2*x 2 < x 1*x 5)
    (c3 : x 4*x 4 < x 3*x 5) (c4 : x 3*x 3 < x 2*x 7)
    (c5 : x 1*x 1 < x 0*x 7) (c6 : x 6*x 6 < x 4*x 7)
    (c7 : x 3*x 7 < x 5*x 5) : False :=
  noEight317 x hpos hdec (htop.trans (by decide)) c1 c2 c3 c4 c5 c6 c7
end Schoenfield

namespace Schoenfield
open OMA.S_oeis_a259762
private def extremal : Fin 8 → ℕ := ![307, 187, 146, 129, 121, 117, 115, 114]
private def exampleRow : Fin 8 → ℕ := ![318, 186, 148, 127, 122, 118, 115, 109]
private def restrictIndex (n : ℕ) : Fin 8 := ⟨(n-1)%8,Nat.mod_lt _ (by decide)⟩
private theorem stepIndex {i : ℕ} (hi : 1 ≤ i) (ei : i < 8) :
    restrictIndex i < restrictIndex (i+1) := by
  change (i-1)%8 < (i+1-1)%8
  omega
private theorem boundsIndex {i : ℕ} (hi : 1 ≤ i) (ei : i ≤ 8) :
    (restrictIndex i).val + 1 = i := by
  change (i-1)%8+1=i
  omega
theorem eight_top_le : a 8 ≤ 307 := by
  apply Nat.sInf_le
  refine ⟨fun i => extremal (restrictIndex i), ?_, ?_, rfl, ?_⟩
  · intro i hi ei
    exact (show ∀ x, 0 < extremal x by decide) _
  · intro i hi ei
    exact (show StrictAnti extremal by decide) (stepIndex hi ei)
  · intro j hj ej
    interval_cases j <;> decide
private def witness (i : ℕ) : ℝ := exampleRow (restrictIndex i)
private theorem w_pos (i : ℕ) : 0 < witness i := by unfold witness; exact_mod_cast (show ∀ a, 0 < exampleRow a by decide) (restrictIndex i)
private theorem w_dec {i : ℕ} (hi : 1 ≤ i) (ei : i < 8) : witness (i+1) < witness i := by
  unfold witness
  exact_mod_cast ((show StrictAnti exampleRow by decide) (stepIndex hi ei))
private theorem uniqueProducts : ∀ i j p q : Fin 8, i ≤ j → p ≤ q →
    exampleRow i * exampleRow j = exampleRow p * exampleRow q → i=p ∧ j=q := by decide
private theorem w_distinct (i j p q : ℕ) (hi : 1 ≤ i) (ij : i ≤ j) (hj : j ≤ 8)
    (hp : 1 ≤ p) (pq : p ≤ q) (hq : q ≤ 8) (eq : witness i * witness j = witness p * witness q) :
    i = p ∧ j = q := by
  unfold witness at eq
  have he : exampleRow (restrictIndex i) * exampleRow (restrictIndex j) =
      exampleRow (restrictIndex p) * exampleRow (restrictIndex q) := by exact_mod_cast eq
  have h1 := boundsIndex hi (by omega : i ≤ 8)
  have h2 := boundsIndex (by omega : 1 ≤ j) hj
  have h3 := boundsIndex hp (by omega : p ≤ 8)
  have h4 := boundsIndex (by omega : 1 ≤ q) hq
  have e := uniqueProducts (restrictIndex i) (restrictIndex j) (restrictIndex p) (restrictIndex q)
    (show (restrictIndex i).val ≤ (restrictIndex j).val by omega)
    (show (restrictIndex p).val ≤ (restrictIndex q).val by omega) he
  rw [e.1] at h1
  rw [e.2] at h2
  omega
private def Impossible := ∀ (x : Fin 8 → ℕ), (∀ i, 0 < x i) → StrictAnti x → x 0 ≤ 307 →
  x 5*x 5 < x 4*x 6 → x 2*x 2 < x 1*x 5 → x 4*x 4 < x 3*x 5 →
  x 3*x 3 < x 2*x 7 → x 1*x 1 < x 0*x 7 → x 6*x 6 < x 4*x 7 →
  x 3*x 7 < x 5*x 5 → False

theorem of_no_eight (noEight' : Impossible) : ¬ (type_of% @OMA.S_oeis_a259762.main) := by
  intro h
  obtain ⟨m,hp,hd,ht,ho⟩ := h 8 (by decide) witness (fun i _ _ => w_pos i)
    (fun _ hi ei => w_dec hi ei) w_distinct
  let x (i : Fin 8) := m (i.val+1)
  have pos (i : Fin 8) : 0 < x i := hp _ (by omega) (by have := i.isLt; omega)
  have dec : StrictAnti x := by
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro i
    exact hd (i.val+1) (by omega) (by have := i.isLt; omega)
  have top : x 0 ≤ 307 := ht.trans_le eight_top_le
  apply noEight' x pos dec top
  all_goals
    change m _ * m _ < m _ * m _
    exact_mod_cast ((ho _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mp (by norm_num [witness,exampleRow,restrictIndex]))
end Schoenfield

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a259762.main) :=
  Schoenfield.of_no_eight Schoenfield.noEight
