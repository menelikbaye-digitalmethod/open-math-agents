import OMAStatements.S_oeis_a268461
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace A268461Proof

open OMA.S_oeis_a268461

open scoped Classical BigOperators

abbrev Word (n : ℕ) := Fin 7 → Fin (n + 1)

private def pairs : List (Fin 6 × Fin 6) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4),
   (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]

private noncomputable def ind (p : Prop) : ℤ := if p then 1 else 0

private noncomputable def prodInd {n : ℕ} (w : Word n) : List (Fin 6 × Fin 6) → ℤ
  | [] => 1
  | p :: ps => (1 - ind (reversed w p.1 p.2)) * prodInd w ps

private theorem prodInd_eq {n : ℕ} (w : Word n) (l : List (Fin 6 × Fin 6)) :
    prodInd w l = ind (∀ p ∈ l, ¬ reversed w p.1 p.2) := by
  induction l with
  | nil => simp [prodInd, ind]
  | cons p ps ih =>
    by_cases hp : reversed w p.1 p.2 <;> simp [prodInd, ih, ind, hp]

private theorem valid_eq_pairs {n : ℕ} (w : Word n) :
    (∀ i j : Fin 6, i < j → ¬ reversed w i j) ↔ ∀ p ∈ pairs, ¬ reversed w p.1 p.2 := by
  constructor
  · intro h p hp
    apply h
    fin_cases p <;> simp_all [pairs]
  · intro h i j hij
    apply h (i, j)
    fin_cases i <;> fin_cases j <;> simp_all [pairs]

abbrev State := Fin 7 → ℕ × ℤ

private def initState : State := fun x => (x.val, 0)

private def Sat {n : ℕ} (w : Word n) (s : State) : Prop :=
  ∃ base : ℕ → ℤ, ∀ x : Fin 7, ((w x : ℕ) : ℤ) = base (s x).1 + (s x).2

private theorem sat_init {n : ℕ} (w : Word n) : Sat w initState :=
  ⟨fun c => if h : c < 7 then ((w ⟨c, h⟩ : ℕ) : ℤ) else 0, fun x => by simp [initState, x.isLt]⟩

private def merge (u v : Fin 7) (d : ℤ) (s : State) : Option State :=
  let (ru, ou) := s u
  let (rv, ov) := s v
  if ru = rv then if ou - ov = d then some s else none
  else some fun x => if (s x).1 = ru then (rv, (s x).2 + (ov + d - ou)) else s x

private theorem merge_spec {n : ℕ} (w : Word n) (u v : Fin 7) (d : ℤ) (s : State) :
    (Sat w s ∧ ((w u : ℕ) : ℤ) - ((w v : ℕ) : ℤ) = d) ↔
      ∃ s', merge u v d s = some s' ∧ Sat w s' := by
  dsimp [merge]
  split_ifs with h1 h2
  · refine ⟨fun ⟨hs, _⟩ => ⟨s, rfl, hs⟩, ?_⟩
    rintro ⟨_, h, ⟨b, hb⟩⟩
    cases h
    refine ⟨⟨b, hb⟩, ?_⟩
    have hu := hb u
    have hv := hb v
    rw [h1] at hu
    omega
  · refine ⟨fun ⟨⟨b, hb⟩, hd⟩ => False.elim ?_, fun ⟨_, h, _⟩ => by cases h⟩
    have hu := hb u
    have hv := hb v
    rw [h1] at hu
    omega
  · constructor
    · rintro ⟨⟨b, hb⟩, hd⟩
      refine ⟨_, rfl, b, fun x => ?_⟩
      have hu := hb u
      have hv := hb v
      have hx := hb x
      dsimp
      split_ifs with hxc
      · rw [hxc] at hx; dsimp; omega
      · omega
    · rintro ⟨_, h, b', hb'⟩
      cases h
      refine ⟨⟨fun c => if c = (s u).1 then b' (s v).1 + (s v).2 + d - (s u).2 else b' c, fun x => ?_⟩, ?_⟩
      · have hx := hb' x
        dsimp at hx ⊢
        split_ifs at hx ⊢ with hxc <;> simp_all
        omega
      · have hu := hb' u
        have hv := hb' v
        dsimp at hu hv
        rw [if_pos rfl] at hu
        rw [if_neg (Ne.symm h1)] at hv
        dsimp at hu hv
        omega

private def addPair (p : Fin 6 × Fin 6) (s : State) : Option State :=
  (merge p.1.succ p.1.castSucc 1 s).bind
    (fun s1 => (merge p.2.castSucc p.1.castSucc 1 s1).bind
      (merge p.2.succ p.1.castSucc 0))

private theorem addPair_spec {n : ℕ} (w : Word n) (p : Fin 6 × Fin 6) (s : State) :
    (Sat w s ∧ reversed w p.1 p.2) ↔ ∃ s', addPair p s = some s' ∧ Sat w s' := by
  have hrev : reversed w p.1 p.2 ↔
      ((w p.1.succ : ℕ) : ℤ) - ((w p.1.castSucc : ℕ) : ℤ) = 1 ∧
      ((w p.2.castSucc : ℕ) : ℤ) - ((w p.1.castSucc : ℕ) : ℤ) = 1 ∧
      ((w p.2.succ : ℕ) : ℤ) - ((w p.1.castSucc : ℕ) : ℤ) = 0 := by
    simp only [reversed, Fin.ext_iff]
    omega
  rw [hrev]
  unfold addPair
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨hs, h1, h2, h3⟩
    obtain ⟨s1, hs1, hsat1⟩ := (merge_spec w _ _ _ s).mp ⟨hs, h1⟩
    obtain ⟨s2, hs2, hsat2⟩ := (merge_spec w _ _ _ s1).mp ⟨hsat1, h2⟩
    obtain ⟨s3, hs3, hsat3⟩ := (merge_spec w _ _ _ s2).mp ⟨hsat2, h3⟩
    exact ⟨s3, ⟨s1, hs1, s2, hs2, hs3⟩, hsat3⟩
  · rintro ⟨s3, ⟨s1, hs1, s2, hs2, hs3⟩, hsat3⟩
    obtain ⟨hsat2, h3⟩ := (merge_spec w _ _ _ s2).mpr ⟨s3, hs3, hsat3⟩
    obtain ⟨hsat1, h2⟩ := (merge_spec w _ _ _ s1).mpr ⟨s2, hs2, hsat2⟩
    obtain ⟨hs, h1⟩ := (merge_spec w _ _ _ s).mpr ⟨s1, hs1, hsat1⟩
    exact ⟨hs, h1, h2, h3⟩

private def comps (s : State) : List ℕ :=
  ((List.finRange 7).map fun x => (s x).1).dedup

private def offs (s : State) (c : ℕ) : List ℤ :=
  ((List.finRange 7).filter fun x => (s x).1 == c).map fun x => (s x).2

private def minOff (s : State) (c : ℕ) : ℤ :=
  match offs s c with
  | [] => 0
  | h :: t => t.foldl min h

private def maxOff (s : State) (c : ℕ) : ℤ :=
  match offs s c with
  | [] => 0
  | h :: t => t.foldl max h

private def width (s : State) (c : ℕ) : ℕ :=
  (maxOff s c - minOff s c).toNat

private theorem mem_offs_of_eq (s : State) (x : Fin 7) :
    (s x).2 ∈ offs s (s x).1 := by
  simp only [offs, List.mem_map, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
  exact ⟨x, rfl, rfl⟩

private theorem foldl_min_le (l : List ℤ) (a : ℤ) :
    l.foldl min a ≤ a ∧ ∀ z ∈ l, l.foldl min a ≤ z := by
  induction l generalizing a with
  | nil => simp
  | cons y ys ih =>
    rcases ih (min a y) with ⟨h1, h2⟩
    refine ⟨h1.trans (min_le_left a y), fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hy
    · exact h1.trans (min_le_right a _)
    · exact h2 z hy

private theorem le_foldl_max (l : List ℤ) (a : ℤ) :
    a ≤ l.foldl max a ∧ ∀ z ∈ l, z ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons y ys ih =>
    rcases ih (max a y) with ⟨h1, h2⟩
    refine ⟨(le_max_left a y).trans h1, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hy
    · exact (le_max_right a _).trans h1
    · exact h2 z hy

private theorem minOff_le (s : State) {x : Fin 7} {c : ℕ} (h : (s x).1 = c) :
    minOff s c ≤ (s x).2 := by
  have hm : (s x).2 ∈ offs s c := h ▸ mem_offs_of_eq s x
  unfold minOff
  cases ho : offs s c with
  | nil => simp [ho] at hm
  | cons a t =>
    rw [ho] at hm
    rcases List.mem_cons.mp hm with rfl | ht
    · exact (foldl_min_le t _).1
    · exact (foldl_min_le t a).2 _ ht

private theorem le_maxOff (s : State) {x : Fin 7} {c : ℕ} (h : (s x).1 = c) :
    (s x).2 ≤ maxOff s c := by
  have hm : (s x).2 ∈ offs s c := h ▸ mem_offs_of_eq s x
  unfold maxOff
  cases ho : offs s c with
  | nil => simp [ho] at hm
  | cons a t =>
    rw [ho] at hm
    rcases List.mem_cons.mp hm with rfl | ht
    · exact (le_foldl_max t _).1
    · exact (le_foldl_max t a).2 _ ht

private theorem minOff_attained (s : State) {c : ℕ} (hc : c ∈ comps s) :
    ∃ x : Fin 7, (s x).1 = c ∧ (s x).2 = minOff s c := by
  have hne : offs s c ≠ [] := by
    simp only [comps, List.mem_dedup, List.mem_map, List.mem_finRange, true_and] at hc
    rcases hc with ⟨x, hx⟩
    intro he
    have := hx ▸ mem_offs_of_eq s x
    simp [he] at this
  have hmem : minOff s c ∈ offs s c := by
    have : ∀ (l : List ℤ) (a : ℤ), l.foldl min a ∈ a :: l := by
      intro l
      induction l with
      | nil => intro a; simp
      | cons y ys ih =>
        intro a
        have h := ih (min a y)
        rcases List.mem_cons.mp h with h | h
        · rw [List.foldl_cons, h]
          rcases min_cases a y with ⟨hm, _⟩ | ⟨hm, _⟩ <;> simp [hm]
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    unfold minOff
    cases ho : offs s c with
    | nil => exact (hne ho).elim
    | cons a t => exact this t a
  simp only [offs, List.mem_map, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq] at hmem
  rcases hmem with ⟨x, hx, h2⟩
  exact ⟨x, hx, h2⟩

private theorem maxOff_attained (s : State) {c : ℕ} (hc : c ∈ comps s) :
    ∃ x : Fin 7, (s x).1 = c ∧ (s x).2 = maxOff s c := by
  have hne : offs s c ≠ [] := by
    simp only [comps, List.mem_dedup, List.mem_map, List.mem_finRange, true_and] at hc
    rcases hc with ⟨x, hx⟩
    intro he
    have := hx ▸ mem_offs_of_eq s x
    simp [he] at this
  have hmem : maxOff s c ∈ offs s c := by
    have : ∀ (l : List ℤ) (a : ℤ), l.foldl max a ∈ a :: l := by
      intro l
      induction l with
      | nil => intro a; simp
      | cons y ys ih =>
        intro a
        have h := ih (max a y)
        rcases List.mem_cons.mp h with h | h
        · rw [List.foldl_cons, h]
          rcases max_cases a y with ⟨hm, _⟩ | ⟨hm, _⟩ <;> simp [hm]
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    unfold maxOff
    cases ho : offs s c with
    | nil => exact (hne ho).elim
    | cons a t => exact this t a
  simp only [offs, List.mem_map, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq] at hmem
  rcases hmem with ⟨x, hx, h2⟩
  exact ⟨x, hx, h2⟩

private def lead (s : State) (c : ℕ) : Fin 7 :=
  ((List.finRange 7).find? fun x => (s x).1 == c).getD 0

private theorem lead_eq (s : State) {c : ℕ} (hc : c ∈ comps s) :
    (s (lead s c)).1 = c := by
  unfold lead
  cases h : (List.finRange 7).find? fun x => (s x).1 == c with
  | none =>
    simp only [comps, List.mem_dedup, List.mem_map, List.mem_finRange, true_and] at hc
    rcases hc with ⟨x, hx⟩
    have := List.find?_eq_none.mp h x (List.mem_finRange x)
    simp [hx] at this
  | some x =>
    have := List.find?_some h
    simpa [beq_iff_eq] using this

private theorem card_sat (n : ℕ) (s : State) :
    Nat.card {w : Word n // Sat w s} = ((comps s).map fun c => n + 1 - width s c).prod := by
  let C := {c : ℕ // c ∈ comps s}
  have e : {w : Word n // Sat w s} ≃ (∀ c : C, Fin (n + 1 - width s c.1)) := {
    toFun := fun w c =>
      let y := lead s c.1
      ⟨(((w.1 y : ℕ) : ℤ) - (s y).2 + minOff s c.1).toNat, by
        rcases w.2 with ⟨b, hb⟩
        rcases minOff_attained s c.2 with ⟨x1, hx1, hmin⟩
        rcases maxOff_attained s c.2 with ⟨x2, hx2, hmax⟩
        have hy := hb y
        have h1 := hb x1
        have h2 := hb x2
        have hye := lead_eq s c.2
        rw [hye] at hy
        rw [hx1, hmin] at h1
        rw [hx2, hmax] at h2
        have hw1 := (w.1 x1).isLt
        have hw2 := (w.1 x2).isLt
        dsimp [width]
        omega⟩
    invFun := fun f =>
      ⟨fun x =>
        ⟨(f ⟨(s x).1, by simp [comps, List.mem_dedup, List.mem_map]⟩).val +
            ((s x).2 - minOff s (s x).1).toNat, by
          have hc : (s x).1 ∈ comps s := by simp [comps, List.mem_dedup, List.mem_map]
          have hf := (f ⟨(s x).1, hc⟩).isLt
          have hmin := minOff_le s (x := x) rfl
          have hmax := le_maxOff s (x := x) rfl
          dsimp [width] at hf
          omega⟩,
        fun c => if h : c ∈ comps s then (f ⟨c, h⟩).val - minOff s c else 0,
        fun x => by
          have hc : (s x).1 ∈ comps s := by simp [comps, List.mem_dedup, List.mem_map]
          have hmin := minOff_le s (x := x) rfl
          simp [hc]
          omega⟩
    left_inv := fun w => by
      apply Subtype.ext
      funext x
      apply Fin.ext
      rcases w.2 with ⟨b, hb⟩
      have hc : (s x).1 ∈ comps s := by simp [comps, List.mem_dedup, List.mem_map]
      have hye := lead_eq s hc
      have hy := hb (lead s (s x).1)
      have hx := hb x
      rw [hye] at hy
      have hmin := minOff_le s (x := x) rfl
      rcases minOff_attained s hc with ⟨x1, hx1, hmn⟩
      have h1 := hb x1
      rw [hx1, hmn] at h1
      dsimp
      omega
    right_inv := fun f => by
      funext c
      apply Fin.ext
      have hye := lead_eq s c.2
      have hmin := minOff_le s (x := lead s c.1) hye
      have hsub : (⟨(s (lead s c.1)).1, by simp [comps, List.mem_dedup, List.mem_map]⟩ : C) = c :=
        Subtype.ext hye
      have hf : (f ⟨(s (lead s c.1)).1, by simp [comps, List.mem_dedup, List.mem_map]⟩).val = (f c).val :=
        congrArg (fun k => (f k).val) hsub
      have hmo : minOff s (s (lead s c.1)).1 = minOff s c.1 := congrArg (minOff s) hye
      dsimp
      rw [hf, hmo]
      omega }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  have hnd : (comps s).Nodup := List.nodup_dedup _
  have h1 : (∏ c : C, (n + 1 - width s c.1)) =
      ∏ c ∈ (comps s).toFinset, (n + 1 - width s c) := by
    rw [← Finset.prod_coe_sort (comps s).toFinset]
    refine Fintype.prod_equiv
      ⟨fun c => ⟨c.1, List.mem_toFinset.mpr c.2⟩,
       fun c => ⟨c.1, List.mem_toFinset.mp c.2⟩,
       fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => rfl)
  rw [h1, List.prod_toFinset _ hnd]

private def leafProd (n : ℕ) (s : State) : ℤ :=
  ((comps s).map fun c => ((n + 1 - width s c : ℕ) : ℤ)).prod

private def ieEval (n : ℕ) : List (Fin 6 × Fin 6) → State → ℤ
  | [], s => leafProd n s
  | p :: ps, s => ieEval n ps s - match addPair p s with | none => 0 | some s' => ieEval n ps s'

private theorem sum_prodInd (n : ℕ) (l : List (Fin 6 × Fin 6)) (s : State) :
    (∑ w : Word n, if Sat w s then prodInd w l else 0) = ieEval n l s := by
  induction l generalizing s with
  | nil =>
    simp only [ieEval, prodInd, leafProd]
    have hsum : (∑ w : Word n, if Sat w s then (1 : ℤ) else 0) = (Nat.card {w : Word n // Sat w s} : ℤ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
    rw [hsum, card_sat]
    induction (comps s) with
    | nil => simp
    | cons c cs ih => simp [ih]
  | cons p ps ih =>
    have hsplit : ∀ w : Word n,
        (if Sat w s then prodInd w (p :: ps) else 0) =
        (if Sat w s then prodInd w ps else 0) -
        (if Sat w s ∧ reversed w p.1 p.2 then prodInd w ps else 0) := by
      intro w
      by_cases hs : Sat w s <;> by_cases hr : reversed w p.1 p.2 <;> simp [prodInd, ind, hs, hr]
    simp_rw [hsplit, Finset.sum_sub_distrib, ih, ieEval]
    congr 1
    cases ha : addPair p s with
    | none =>
      have h0 : ∀ w : Word n, ¬ (Sat w s ∧ reversed w p.1 p.2) := by
        intro w hw
        rcases (addPair_spec w p s).mp hw with ⟨s', hs', _⟩
        simp [ha] at hs'
      simp [h0]
    | some s' =>
      have heq : ∀ w : Word n, (Sat w s ∧ reversed w p.1 p.2) ↔ Sat w s' := by
        intro w
        rw [addPair_spec w p s]
        constructor
        · rintro ⟨s'', hs'', hw⟩
          rw [ha] at hs''
          cases hs''
          exact hw
        · intro hw
          exact ⟨s', ha, hw⟩
      simp_rw [heq]
      exact ih s'

private def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

private def polySub (p q : List ℤ) : List ℤ :=
  polyAdd p (q.map (-·))

private def polyMulLin (c : ℤ) (p : List ℤ) : List ℤ :=
  polyAdd (p.map (c * ·)) (0 :: p)

private def evalPoly (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: p => a + x * evalPoly x p

private theorem eval_polyAdd (x : ℤ) (p q : List ℤ) :
    evalPoly x (polyAdd p q) = evalPoly x p + evalPoly x q := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, evalPoly]
    | cons b q => simp [polyAdd, evalPoly, ih]; ring

private theorem eval_polySub (x : ℤ) (p q : List ℤ) :
    evalPoly x (polySub p q) = evalPoly x p - evalPoly x q := by
  unfold polySub
  rw [eval_polyAdd]
  have hneg : ∀ q : List ℤ, evalPoly x (q.map (-·)) = -evalPoly x q := by
    intro q
    induction q with
    | nil => simp [evalPoly]
    | cons b q ih => simp [evalPoly, ih]; ring
  rw [hneg, sub_eq_add_neg]

private theorem eval_polyMulLin (x c : ℤ) (p : List ℤ) :
    evalPoly x (polyMulLin c p) = (x + c) * evalPoly x p := by
  unfold polyMulLin
  rw [eval_polyAdd]
  have hsc : ∀ p : List ℤ, evalPoly x (p.map (c * ·)) = c * evalPoly x p := by
    intro p
    induction p with
    | nil => simp [evalPoly]
    | cons a p ih => simp [evalPoly, ih]; ring
  rw [hsc]
  simp [evalPoly]
  ring

private def leafPoly (s : State) : List ℤ :=
  (comps s).foldl (fun p c => polyMulLin (1 - (width s c : ℤ)) p) [1]

private def iePoly : List (Fin 6 × Fin 6) → State → List ℤ
  | [], s => leafPoly s
  | p :: ps, s => polySub (iePoly ps s) (match addPair p s with | none => [] | some s' => iePoly ps s')

private def maxW (s : State) : ℕ :=
  (comps s).foldl (fun m c => max m (width s c)) 0

private def ieMaxW : List (Fin 6 × Fin 6) → State → ℕ
  | [], s => maxW s
  | p :: ps, s => max (ieMaxW ps s) (match addPair p s with | none => 0 | some s' => ieMaxW ps s')

private theorem iePoly_eq (n : ℕ) (hn : 2 ≤ n) (l : List (Fin 6 × Fin 6)) (s : State)
    (hm : ieMaxW l s ≤ 3) :
    evalPoly (n : ℤ) (iePoly l s) = ieEval n l s := by
  induction l generalizing s with
  | nil =>
    dsimp [iePoly, ieEval, leafPoly, leafProd]
    have hfold : ∀ (cs : List ℕ) (p : List ℤ),
        (∀ c ∈ cs, width s c ≤ 3) →
        evalPoly (n : ℤ) (cs.foldl (fun q c => polyMulLin (1 - (width s c : ℤ)) q) p) =
          evalPoly (n : ℤ) p * (cs.map fun c => ((n + 1 - width s c : ℕ) : ℤ)).prod := by
      intro cs
      induction cs with
      | nil => intro p _; simp
      | cons c cs ih =>
        intro p hcs
        rw [List.foldl_cons, ih _ (fun d hd => hcs d (List.mem_cons_of_mem _ hd)), eval_polyMulLin]
        have hc := hcs c (List.mem_cons_self ..)
        have hcast : ((n + 1 - width s c : ℕ) : ℤ) = (n : ℤ) + (1 - (width s c : ℤ)) := by omega
        simp [hcast]
        ring
    have hall : ∀ c ∈ comps s, width s c ≤ 3 := by
      intro c hc
      have : ∀ (cs : List ℕ) (a : ℕ), c ∈ cs → width s c ≤ cs.foldl (fun m x => max m (width s x)) a := by
        intro cs
        induction cs with
        | nil => intro _ h; simp at h
        | cons y ys ih =>
          intro a hy
          have hle : ∀ (zs : List ℕ) (u : ℕ), u ≤ zs.foldl (fun m x => max m (width s x)) u := by
            intro zs
            induction zs with
            | nil => intro u; simp
            | cons z zs ihz => intro u; rw [List.foldl_cons]; exact (le_max_left _ _).trans (ihz _)
          rcases List.mem_cons.mp hy with rfl | hy
          · rw [List.foldl_cons]; exact (le_max_right _ _).trans (hle ys _)
          · rw [List.foldl_cons]; exact ih _ hy
      exact (this (comps s) 0 hc).trans hm
    rw [hfold _ _ hall]
    simp [evalPoly]
  | cons p ps ih =>
    dsimp [iePoly, ieEval, ieMaxW] at hm ⊢
    rw [eval_polySub, ih s (le_trans (le_max_left _ _) hm)]
    congr 1
    cases ha : addPair p s with
    | none => simp [evalPoly]
    | some s' =>
      have hm' : ieMaxW ps s' ≤ 3 := le_trans (by simp [ha] at hm; exact hm.2) le_rfl
      exact ih s' hm'

private theorem ieMaxW_le : ieMaxW pairs initState ≤ 3 := by decide +kernel
private theorem iePoly_val : iePoly pairs initState = [-5, -5, 18, -7, 5, 16, 7, 1] := by decide +kernel
private theorem ieEval_one : ieEval 1 pairs initState = 29 := by decide +kernel

private def poly (x : ℤ) : ℤ :=
  x ^ 7 + 7 * x ^ 6 + 16 * x ^ 5 + 5 * x ^ 4 - 7 * x ^ 3 + 18 * x ^ 2 - 5 * x - 5

private theorem a_at_all (n : ℕ) : a n = if n = 0 then 0 else if n = 1 then 29 else poly n := by
  by_cases hn : n = 0
  · simp [hn, a]
  simp only [if_neg hn]
  rw [a, if_neg hn, Nat.card_eq_fintype_card]
  have h1 : (Fintype.card {w : Word n // ∀ i j : Fin 6, i < j → ¬ reversed w i j} : ℤ) =
      ∑ w : Word n, ind (∀ i j : Fin 6, i < j → ¬ reversed w i j) := by
    rw [Fintype.card_subtype]
    unfold ind
    convert (Finset.sum_boole (R := ℤ) (fun w => ∀ i j : Fin 6, i < j → ¬ reversed w i j) Finset.univ).symm
  rw [h1]
  have h2 : ∀ w : Word n, ind (∀ i j : Fin 6, i < j → ¬ reversed w i j) =
      if Sat w initState then prodInd w pairs else 0 := by
    intro w
    simp [sat_init w, prodInd_eq, valid_eq_pairs]
  simp_rw [h2, sum_prodInd]
  by_cases h1n : n = 1
  · subst n
    exact ieEval_one
  · simp only [if_neg h1n]
    have hge : 2 ≤ n := by omega
    rw [← iePoly_eq n hge pairs initState ieMaxW_le, iePoly_val]
    simp [evalPoly, poly]
    ring

private theorem a_poly (n : ℕ) (h : 2 ≤ n) : a n = poly n := by
  rw [a_at_all, if_neg (by omega), if_neg (by omega)]

private theorem recurrence (n : ℕ) (hn : 9 < n) :
    a n = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) -
      70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
  rw [a_poly n (by omega), a_poly (n - 1) (by omega), a_poly (n - 2) (by omega),
    a_poly (n - 3) (by omega), a_poly (n - 4) (by omega), a_poly (n - 5) (by omega),
    a_poly (n - 6) (by omega), a_poly (n - 7) (by omega), a_poly (n - 8) (by omega)]
  simp only [Int.natCast_sub (show 1 ≤ n by omega),
    Int.natCast_sub (show 2 ≤ n by omega), Int.natCast_sub (show 3 ≤ n by omega),
    Int.natCast_sub (show 4 ≤ n by omega), Int.natCast_sub (show 5 ≤ n by omega),
    Int.natCast_sub (show 6 ≤ n by omega), Int.natCast_sub (show 7 ≤ n by omega),
    Int.natCast_sub (show 8 ≤ n by omega), Nat.cast_ofNat]
  unfold poly
  ring

open PowerSeries

private theorem generating_function :
    (1 - X) ^ 8 * mk a = X *
      (29 + 937 * X + 2996 * X ^ 2 + 1355 * X ^ 3 - 536 * X ^ 4 + 335 * X ^ 5 -
        88 * X ^ 6 + 13 * X ^ 7 - X ^ 8) := by
  have hd : ((1 - X) : PowerSeries ℤ) ^ 8 =
      1 - C 8 * X ^ 1 + C 28 * X ^ 2 - C 56 * X ^ 3 + C 70 * X ^ 4 -
        C 56 * X ^ 5 + C 28 * X ^ 6 - C 8 * X ^ 7 + X ^ 8 := by
    norm_num
    ring
  have hq : X *
      (29 + 937 * X + 2996 * X ^ 2 + 1355 * X ^ 3 - 536 * X ^ 4 + 335 * X ^ 5 -
        88 * X ^ 6 + 13 * X ^ 7 - X ^ 8) =
      (C 29 * X ^ 1 + C 937 * X ^ 2 + C 2996 * X ^ 3 + C 1355 * X ^ 4 -
        C 536 * X ^ 5 + C 335 * X ^ 6 - C 88 * X ^ 7 + C 13 * X ^ 8 - X ^ 9 :
        PowerSeries ℤ) := by
    norm_num
    ring
  rw [hd, hq]
  ext n
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub,
    coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  by_cases hn : n < 10
  · interval_cases n <;> norm_num [a_at_all, poly]
  · simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega),
      if_pos (show 5 ≤ n by omega), if_pos (show 6 ≤ n by omega),
      if_pos (show 7 ≤ n by omega), if_pos (show 8 ≤ n by omega),
      if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 2 by omega),
      if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega),
      if_neg (show n ≠ 5 by omega), if_neg (show n ≠ 6 by omega),
      if_neg (show n ≠ 7 by omega), if_neg (show n ≠ 8 by omega),
      if_neg (show n ≠ 9 by omega), mul_zero, add_zero, sub_zero]
    have hr := recurrence n (by omega)
    omega

end A268461Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a268461.main :=
  ⟨A268461Proof.generating_function, A268461Proof.recurrence⟩
