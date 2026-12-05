import OMAStatements.S_mo_43900
import Mathlib

open FirstOrder Filter OMA.S_mo_43900
open scoped Topology

private abbrev F (i : ℕ) := GaloisField 2 (i + 3)

private structure A (i : ℕ) where
  s : (F i)ˣ
  o : F i

private lemma A.ext {i} {x y : A i} (hs : x.s = y.s) (ho : x.o = y.o) : x = y := by
  cases x; cases y; cases hs; cases ho; rfl

private def eqP (i : ℕ) : A i ≃ (F i)ˣ × F i := ⟨fun x => (x.s, x.o), fun x => ⟨x.1, x.2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
private instance (i : ℕ) : Finite (A i) := Finite.of_injective (eqP i) (eqP i).injective

private noncomputable instance (i : ℕ) : Group (A i) where
  mul x y := ⟨x.s * y.s, x.o + (x.s : F i) * y.o⟩
  one := ⟨1, 0⟩
  inv x := ⟨x.s⁻¹, -((x.s : F i)⁻¹ * x.o)⟩
  mul_assoc x y z := A.ext (mul_assoc _ _ _) (by change (x.o + ↑x.s * y.o) + ↑(x.s * y.s) * z.o = x.o + ↑x.s * (y.o + ↑y.s * z.o); simp only [Units.val_mul]; ring)
  one_mul x := A.ext (one_mul _) (by change 0 + (1 : F i) * x.o = x.o; ring)
  mul_one x := A.ext (mul_one _) (by change x.o + (x.s : F i) * 0 = x.o; ring)
  inv_mul_cancel x := A.ext (inv_mul_cancel _) (by change -((x.s : F i)⁻¹ * x.o) + ↑(x.s⁻¹) * x.o = 0; simp)

private noncomputable def V (i : ℕ) : Subgroup (A i) where
  carrier := {x | x.s = 1}
  one_mem' := rfl
  mul_mem' {x y} hx hy := by change x.s * y.s = 1; rw [hx, hy, mul_one]
  inv_mem' {x} hx := by change x.s⁻¹ = 1; rw [hx, inv_one]

private lemma sqIff (i : ℕ) (x : A i) : IsSquare x ↔ x ∉ V i ∨ x = 1 := by
  refine ⟨fun ⟨y, hy⟩ => by
    subst hy; by_cases h : y * y ∈ V i
    · right
      have hs : y.s * y.s = 1 := h
      have hy1 : y.s = 1 := Units.ext (frobenius_inj (F i) 2 (by simpa [frobenius_def, sq] using congrArg Units.val hs))
      exact A.ext hs (by change y.o + (y.s : F i) * y.o = 0; simp [hy1, CharTwo.add_self_eq_zero])
    · exact Or.inl h, fun h => h.elim (fun hx => by
    obtain ⟨r, hr⟩ := isSquare_of_charTwo' (x.s : F i)
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr
    have hden : 1 + r ≠ 0 := fun h0 => hx (Units.ext (by
      have hr1 : r = 1 := by rw [add_eq_zero_iff_eq_neg] at h0; simpa [CharTwo.neg_eq] using h0.symm
      simpa [hr1] using hr))
    exact ⟨⟨Units.mk0 r hr0, x.o / (1 + r)⟩, A.ext (Units.ext hr) (by
      change x.o = x.o / (1 + r) + r * (x.o / (1 + r)); rw [← one_add_mul, mul_div_cancel₀ _ hden])⟩) (fun e => ⟨1, by simp [e]⟩)⟩

private noncomputable def R : Subgroup (∀ i, A i) where
  carrier := {f | ∃ k, ∀ i, k ≤ i → f i = 1}
  one_mem' := ⟨0, fun _ _ => rfl⟩
  mul_mem' {f g} := fun ⟨k, hf⟩ ⟨l, hg⟩ => ⟨max k l, fun i hi => by
    change f i * g i = 1; rw [hf i ((le_max_left _ _).trans hi), hg i ((le_max_right _ _).trans hi), mul_one]⟩
  inv_mem' {f} := fun ⟨k, hf⟩ => ⟨k, fun i hi => by change (f i)⁻¹ = 1; rw [hf i hi, inv_one]⟩

private abbrev G := ↥R

private noncomputable def ev (k : ℕ) : Subgroup G where
  carrier := {x | ∀ i, k ≤ i → x.1 i = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' {x y} hx hy i hi := by change x.1 i * y.1 i = 1; rw [hx i hi, hy i hi, mul_one]
  inv_mem' {x} hx i hi := by change (x.1 i)⁻¹ = 1; rw [hx i hi, inv_one]

private noncomputable def od (k : ℕ) : Subgroup G where
  carrier := {x | x.1 k ∈ V k ∧ ∀ i, k < i → x.1 i = 1}
  one_mem' := ⟨(V k).one_mem, fun _ _ => rfl⟩
  mul_mem' {x y} hx hy := ⟨(V k).mul_mem hx.1 hy.1, fun i hi => by change x.1 i * y.1 i = 1; rw [hx.2 i hi, hy.2 i hi, mul_one]⟩
  inv_mem' {x} hx := ⟨(V k).inv_mem hx.1, fun i hi => by change (x.1 i)⁻¹ = 1; rw [hx.2 i hi, inv_one]⟩

private noncomputable def lv (i : ℕ) : Subgroup G := if i % 2 = 0 then ev (i / 2) else od (i / 2)

private noncomputable def extF (k : ℕ) (f : ∀ i : Fin k, A i) (i : ℕ) : A i := if h : i < k then f ⟨i, h⟩ else 1

private noncomputable def evE (k : ℕ) : ↥(ev k) ≃ ∀ i : Fin k, A i where
  toFun x i := x.1.1 i
  invFun f := ⟨⟨extF k f, ⟨k, fun _ hi => dif_neg (Nat.not_lt_of_ge hi)⟩⟩, fun _ hi => dif_neg (Nat.not_lt_of_ge hi)⟩
  left_inv x := Subtype.ext (Subtype.ext (funext fun i => by
    dsimp [extF]
    by_cases h : i < k
    · simp [h]
    · simp [h, x.2 i (Nat.le_of_not_gt h)]))
  right_inv f := funext fun i => by simp [extF, i.2]

private noncomputable def odE (k : ℕ) : ↥(od k) ≃ (∀ i : Fin k, A i) × ↥(V k) where
  toFun x := (fun i => x.1.1 i, ⟨x.1.1 k, x.2.1⟩)
  invFun f :=
    let g := Function.update (extF k f.1) k f.2.1
    have hg : ∀ i, k < i → g i = 1 := fun i hi => by simp [g, Function.update_of_ne (Nat.ne_of_gt hi), extF, Nat.not_lt_of_ge hi.le]
    ⟨⟨g, ⟨k + 1, hg⟩⟩, ⟨by simp [g], hg⟩⟩
  left_inv x := Subtype.ext (Subtype.ext (funext fun i => by
    dsimp; by_cases e : i = k; · subst e; simp
    rw [Function.update_of_ne e]; by_cases h : i < k; · simp [extF, h]
    exact (dif_neg h).trans (x.2.2 i (by omega)).symm))
  right_inv f := Prod.ext (funext fun i => by dsimp; rw [Function.update_of_ne (Nat.ne_of_lt i.2)]; simp [extF, i.2]) (Subtype.ext (by simp))

private noncomputable def bf {B : Type*} (P : B → Prop) : ℝ := ({b | ¬P b} : Set B).ncard / (Nat.card B : ℝ)

private lemma bfE {X Y : Type*} (e : X ≃ Y) (P : Y → Prop) : bf (P ∘ e) = bf P := by
  change ((e ⁻¹' {b | ¬P b}).ncard : ℝ) / Nat.card X = _
  rw [Set.ncard_preimage_of_injective_subset_range e.injective (by simp [e.surjective.range_eq]), Nat.card_congr e]; rfl

private lemma bfPi {k : ℕ} {B : Fin k → Type*} [∀ i, Finite (B i)] [∀ i, Nonempty (B i)] (P : ∀ i, B i → Prop) :
    bf (fun x : ∀ i, B i => ∀ i, P i (x i)) ≤ ∑ i, bf (P i) := by
  induction k with
  | zero => simp [bf]
  | succ k ih =>
    let Q (ys : ∀ i : Fin k, B i.succ) := ∀ i, P i.succ (ys i)
    rw [← bfE (Fin.consEquiv B), show ((fun x : ∀ i, B i => ∀ i, P i (x i)) ∘ Fin.consEquiv B) = fun x => P 0 x.1 ∧ Q x.2 by
      funext x; simp [Q, Fin.consEquiv_apply, Fin.forall_fin_succ], Fin.sum_univ_succ]
    refine le_trans ?_ (add_le_add le_rfl (ih fun i => P i.succ))
    let s : Set (B 0) := {a | ¬P 0 a}; let t : Set (∀ i : Fin k, B i.succ) := {b | ¬Q b}
    have hcard := Set.ncard_union_le (s ×ˢ (Set.univ : Set _)) ((Set.univ : Set _) ×ˢ t)
    rw [show (s ×ˢ (Set.univ : Set _)) ∪ ((Set.univ : Set _) ×ˢ t) = {x : B 0 × _ | ¬(P 0 x.1 ∧ Q x.2)} by ext; simp [s, t]; tauto,
      Set.ncard_prod, Set.ncard_prod, Set.ncard_univ, Set.ncard_univ] at hcard
    have ha : (0 : ℝ) < Nat.card (B 0) := by exact_mod_cast Nat.card_pos (α := B 0)
    have hb : (0 : ℝ) < Nat.card (∀ i : Fin k, B i.succ) := by exact_mod_cast Nat.card_pos (α := ∀ i : Fin k, B i.succ)
    unfold bf; rw [Nat.card_prod, Nat.cast_mul]
    calc _ ≤ ((s.ncard : ℝ) * Nat.card (∀ i : Fin k, B i.succ) + (Nat.card (B 0) : ℝ) * t.ncard) / ((Nat.card (B 0) : ℝ) * Nat.card _) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by rw [add_div, mul_div_mul_right _ _ hb.ne', mul_div_mul_left _ _ ha.ne']

theorem OMA.solution : type_of% @OMA.S_mo_43900.main := by
  let φ : groupLanguage.Formula (Fin 1) :=
    (Language.BoundedFormula.equal (.var (.inl 0)) (.func GroupFunction.product fun _ => .var (.inr 0)) :
      groupLanguage.BoundedFormula (Fin 1) 1).ex.not
  have hfin (i : ℕ) : Finite ↥(lv i) := by
    unfold lv; split
    · letI (j : Fin (i / 2)) : Fintype (A j) := Fintype.ofFinite _; exact Finite.of_equiv _ (evE _).symm
    · letI (j : Fin (i / 2)) : Fintype (A j) := Fintype.ofFinite _; exact Finite.of_equiv _ (odE _).symm
  refine ⟨G, inferInstance, lv, 1, φ, monotone_nat_of_le_succ fun i => ?_, hfin, fun x => ⟨2 * x.2.choose, by
    simp [lv, show 2 * x.2.choose % 2 = 0 by omega]; exact x.2.choose_spec⟩, fun L hL => ?_⟩
  · by_cases hi : i % 2 = 0
    · rw [show lv i = ev (i / 2) from by simp [lv, hi], show lv (i + 1) = od (i / 2) from by simp [lv, show (i + 1) % 2 ≠ 0 by omega, show (i + 1) / 2 = i / 2 by omega] ]
      intro x hx; exact ⟨by rw [hx (i / 2) le_rfl]; exact (V _).one_mem, fun j hj => hx j hj.le⟩
    · rw [show lv i = od (i / 2) from by simp [lv, hi], show lv (i + 1) = ev (i / 2 + 1) from by simp [lv, show (i + 1) % 2 = 0 by omega, show (i + 1) / 2 = i / 2 + 1 by omega] ]
      exact fun x hx j hj => hx.2 j hj
  · letI := groupInterpretation G
    have hfd (H : Subgroup G) : ({t : Fin 1 → H | φ.Realize fun j => (t j : G)}.ncard : ℝ) / (Nat.card (Fin 1 → H) : ℝ) = bf (fun x : H => IsSquare (x : G)) := by
      let e := Equiv.funUnique (Fin 1) H
      have hs : {t : Fin 1 → H | φ.Realize fun j => (t j : G)} = e ⁻¹' {x : H | ¬IsSquare (x : G)} := by
        ext t; change φ.Realize _ ↔ ¬IsSquare ((e t : H) : G)
        rw [Language.Formula.realize_not]; change (¬Language.BoundedFormula.Realize _ _ default) ↔ _
        rw [Language.BoundedFormula.realize_ex]; change (¬IsSquare (t 0 : G)) ↔ ¬IsSquare (t default : G)
        rw [show (default : Fin 1) = 0 from Subsingleton.elim _ _]
      rw [hs, Set.ncard_preimage_of_injective_subset_range e.injective fun x _ => e.surjective x, Nat.card_congr e]; rfl
    simp only [hfd] at hL
    have sqC (x : G) : IsSquare x ↔ ∀ i, IsSquare (x.1 i) := ⟨fun ⟨y, hy⟩ i => ⟨y.1 i, congrArg (fun z : G => z.1 i) hy⟩, fun h => by
      obtain ⟨k, hk⟩ := x.2
      refine ⟨⟨fun i => if i < k then (h i).choose else 1, ⟨k, fun i hi => if_neg (Nat.not_lt_of_ge hi)⟩⟩, Subtype.ext (funext fun i => ?_)⟩
      by_cases hi : i < k
      · simpa [hi] using (h i).choose_spec
      · simpa [hi] using hk i (Nat.le_of_not_gt hi)⟩
    have cF (i : ℕ) : Nat.card (F i) = 2 ^ (i + 3) := GaloisField.card 2 (i + 3) (by omega)
    have cV (i : ℕ) : Nat.card ↥(V i) = 2 ^ (i + 3) := (Nat.card_congr ⟨fun x => x.1.o, fun b => ⟨⟨1, b⟩, rfl⟩,
      fun x => Subtype.ext (A.ext x.2.symm rfl), fun _ => rfl⟩).trans (cF i)
    have hev (k : ℕ) : bf (fun x : ↥(lv (2 * k)) => IsSquare (x : G)) ≤ 1 / 4 := by
      rw [show lv (2 * k) = ev k from by simp [lv, show 2 * k % 2 = 0 by omega] ]
      have hp : (fun x : ↥(ev k) => IsSquare (x : G)) = (fun x : ∀ i : Fin k, A i => ∀ i, IsSquare (x i)) ∘ evE k := by
        funext x; exact propext (by
          rw [sqC]
          exact ⟨fun h i => h i, fun h i => by
            by_cases hi : i < k
            · exact h ⟨i, hi⟩
            · rw [x.2 i (Nat.le_of_not_gt hi)]; exact ⟨1, by simp⟩⟩)
      rw [hp, bfE]
      refine (bfPi fun _ x => IsSquare x).trans ?_
      have hab (i : ℕ) : bf (fun x : A i => IsSquare x) = 1 / (2 : ℝ) ^ (i + 3) := by
        let q := 2 ^ (i + 3)
        have hq : 4 ≤ q := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
        have hn : {x : A i | ¬IsSquare x}.ncard = q - 1 := by
          rw [show {x : A i | ¬IsSquare x} = (V i : Set (A i)) \ {1} by ext x; simp [sqIff],
            Set.ncard_sdiff_singleton_of_mem (V i).one_mem]; exact congrArg (· - 1) (cV i)
        have ha : Nat.card (A i) = q * (q - 1) := by rw [Nat.card_congr (eqP i), Nat.card_prod, Nat.card_units, cF, Nat.mul_comm]
        rw [bf, hn, ha]; change ((q - 1 : ℕ) : ℝ) / ((q * (q - 1) : ℕ) : ℝ) = _
        have hq1 : (0 : ℝ) < (q : ℝ) - 1 := sub_pos.2 (by exact_mod_cast (show 1 < q by omega))
        have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
        push_cast [Nat.cast_sub (show 1 ≤ q by omega)]; rw [show (2 : ℝ) ^ (i + 3) = (q : ℝ) by norm_cast]; field_simp
      simp only [hab]
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => 1 / (2 : ℝ) ^ (i + 3)) k]
      have hg (n : ℕ) : ∑ i ∈ Finset.range n, 1 / (2 : ℝ) ^ (i + 3) = 1 / 4 - 1 / (2 : ℝ) ^ (n + 2) := by
        induction n with | zero => norm_num | succ n ih =>
          rw [Finset.sum_range_succ, ih, show n + 3 = n + 2 + 1 by omega, pow_succ]; field_simp; ring
      rw [hg]; exact sub_le_self _ (by positivity)
    have hod (k : ℕ) : 3 / 4 ≤ bf (fun x : ↥(lv (2 * k + 1)) => IsSquare (x : G)) := by
      rw [show lv (2 * k + 1) = od k from by simp [lv, show (2 * k + 1) / 2 = k by omega] ]
      let P (x : ∀ i : Fin k, A i) := ∀ i, IsSquare (x i); let Q (x : ↥(V k)) := IsSquare (x : A k)
      have hp : (fun x : ↥(od k) => IsSquare (x : G)) = (fun t => P t.1 ∧ Q t.2) ∘ odE k := by
        funext x; exact propext (by
          rw [sqC]
          exact ⟨fun h => ⟨fun i => h i, h k⟩, fun ⟨h1, h2⟩ i => by
            rcases lt_trichotomy i k with hi | rfl | hi
            · exact h1 ⟨i, hi⟩
            · exact h2
            · rw [x.2.2 i hi]; exact ⟨1, by simp⟩⟩)
      rw [hp, bfE]
      have htb : 3 / 4 ≤ bf Q := by
        let q := 2 ^ (k + 3)
        have hq : 4 ≤ q := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
        have hs : {x : ↥(V k) | ¬Q x} = ({1} : Set ↥(V k))ᶜ := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_singleton_iff, Q, sqIff]
          exact ⟨fun h e => h (Or.inr (congrArg Subtype.val e)), fun h c => c.elim (fun h' => h' x.2) fun e => h (Subtype.ext e)⟩
        rw [bf, hs, Set.ncard_compl, Set.ncard_singleton, cV]
        have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
        have hq4 : (4 : ℝ) ≤ q := by exact_mod_cast hq
        rw [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one, le_div_iff₀ hq0]; linarith
      refine htb.trans ?_
      letI (j : Fin k) : Fintype (A j) := Fintype.ofFinite _
      let t : Set ↥(V k) := {b | ¬Q b}
      have hc := Set.ncard_le_ncard (show (Set.univ : Set (∀ i : Fin k, A i)) ×ˢ t ⊆ {x | ¬(P x.1 ∧ Q x.2)} from fun _ hx hg => hx.2 hg.2)
      rw [Set.ncard_prod, Set.ncard_univ] at hc
      have ha : (0 : ℝ) < Nat.card (∀ i : Fin k, A i) := by exact_mod_cast Nat.card_pos (α := ∀ i : Fin k, A i)
      unfold bf; rw [Nat.card_prod, Nat.cast_mul, ← mul_div_mul_left _ _ ha.ne']
      exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    by_cases hl : L < 1 / 2
    · obtain ⟨k, hk⟩ := eventually_atTop.1 (hL.eventually_lt_const (by linarith : L < 3 / 4))
      exact (not_lt_of_ge (hod k)) (hk (2 * k + 1) (by omega))
    · obtain ⟨k, hk⟩ := eventually_atTop.1 (hL.eventually_const_lt (by linarith : 1 / 4 < L))
      exact (not_lt_of_ge (hev k)) (hk (2 * k) (by omega))
