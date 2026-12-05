import OMAStatements.S_oeis_a395531
import Mathlib

/-!
# OEIS A395531: the greedy brick wall satisfies a(a(m)) = a(m)(a(m)+3)/2 - m

The source proof works with the gaps between consecutive row lengths (capacities). A brick
placement on capacities is conjugate to the literal row rule of the statement, and an
unbounded rest-block trace of the capacity process determines every row birth time.

Source of the Lean proof: the-omega-institute/trureturing, files
D5/S3/Combinatorics/GreedyBrick/SuccessorBand.lean,
D5/S3/ArithSums/GreedyBrickCapacityTotality.lean,
D5/S3/Combinatorics/GreedyBrick/RestBlock.lean,
D5/S3/Combinatorics/GreedyBrick/EventRealization.lean,
D5/S3/Combinatorics/GreedyBrick/LiteralRestTrace.lean and
D5/S3/Combinatorics/GreedyBrick/OriginalIdentity.lean at commit
2f6852af52bff80c0ef75470fe248a9cc2b8e2b6.
Copyright the trureturing contributors. Used and adapted under the Apache License, Version 2.0
(http://www.apache.org/licenses/LICENSE-2.0). Changes: modules concatenated, metadata headers,
documentation comments and axiom printouts removed, and a final bridge added from the row-length
wall and infimum of the statement to the capacity trajectory and least birth of the source.
-/

section

namespace D5.S3.Combinatorics.GreedyBrick.SuccessorBand

structure RestState where
  endpoint : ℕ
  capacity : List ℕ
  bounded : ∀ c ∈ capacity, c ≤ endpoint

structure RestEventStep (s t : RestState) (k : ℕ) : Prop where
  label_pos : 0 < k
  label_le : k ≤ s.capacity.length + 1
  endpoint_eq : t.endpoint = s.endpoint + k
  height_eq : t.capacity.length = max s.capacity.length k
  prefix_pos : ∀ j : Fin s.capacity.length, j.val + 1 < k →
    0 < s.capacity.get j
  first_zero : k ≤ s.capacity.length → s.capacity[k - 1]? = some 0
  prefix_decrement : ∀ j : Fin s.capacity.length, j.val + 1 < k →
    t.capacity[j.val]? = some (s.capacity.get j - 1)
  reset : t.capacity[k - 1]? = some t.endpoint
  suffix_unchanged : ∀ j : Fin s.capacity.length, k < j.val + 1 →
    t.capacity[j.val]? = some (s.capacity.get j)

structure EventSequence where
  endpoint : ℕ → ℕ
  bin : ℕ → ℕ
  height : ℕ → ℕ
  birth : ℕ → ℕ
  pred : ℕ → ℕ

def EventSequence.Renewal (E : EventSequence) (t : ℕ) : Prop :=
  t ≠ E.birth (E.bin t)

noncomputable def higherRenewals (E : EventSequence) (i t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range t).filter fun g => i < E.bin g ∧ E.Renewal g

structure EventLaws (E : EventSequence) : Prop where
  bin_pos : ∀ t, 0 < E.bin t
  bin_le_height : ∀ t, E.bin t ≤ E.height t
  height_mono : Monotone E.height
  birth_height : ∀ h, 0 < h → E.height (E.birth h) = h
  birth_bin : ∀ h, 0 < h → E.bin (E.birth h) = h
  birth_cut : ∀ h, 0 < h → ∀ t, E.height t < h ↔ t < E.birth h
  endpoint_step : ∀ t, E.endpoint (t + 1) = E.endpoint t + E.bin (t + 1)
  pred_lt : ∀ f, E.Renewal f → E.pred f < f
  pred_bin : ∀ f, E.Renewal f → E.bin (E.pred f) = E.bin f
  pred_immediate : ∀ f, E.Renewal f → ∀ g,
    E.pred f < g → g < f → E.bin g ≠ E.bin f
  reset_balance : ∀ f, E.Renewal f →
    E.endpoint (E.pred f) + E.height (E.pred f) +
      (higherRenewals E (E.bin f) (E.pred f)).card =
    E.height f + (higherRenewals E (E.bin f) f).card

theorem successor_band (E : EventSequence) (L : EventLaws E)
    (f : ℕ) (hf : E.Renewal f) :
    E.endpoint (E.birth (E.height (E.pred f))) ≤ E.height f ∧
      E.height f < E.endpoint (E.birth (E.height (E.pred f) + 1)) := by
  classical
  have endpoint_mono : Monotone E.endpoint :=
    monotone_nat_of_le_succ fun t => by rw [L.endpoint_step]; omega
  have height_pos (t : ℕ) : 0 < E.height t :=
    lt_of_lt_of_le (L.bin_pos t) (L.bin_le_height t)
  have birth_before (t : ℕ) : E.birth (E.height t) ≤ t := by
    by_contra hh
    have ht : t < E.birth (E.height t) := by omega
    have := (L.birth_cut (E.height t) (height_pos t) t).mpr ht
    omega
  have pred_injective : ∀ a, E.Renewal a → ∀ b, E.Renewal b →
      E.pred a = E.pred b → a = b := by
    intro a ha b hb hab
    have hbins : E.bin a = E.bin b := by
      rw [← L.pred_bin a ha, ← L.pred_bin b hb, hab]
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact False.elim ((L.pred_immediate b hb a
        (by rw [← hab]; exact L.pred_lt a ha) hlt) hbins)
    · exact heq
    · exact False.elim ((L.pred_immediate a ha b
        (by rw [hab]; exact L.pred_lt b hb) hgt) hbins.symm)
  have lower : ∀ t, E.Renewal t →
      E.endpoint (E.birth (E.height (E.pred t))) ≤ E.height t := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      by_contra bad
      let e := E.pred t
      let i := E.bin t
      let h := E.height e
      have hh : 0 < h := height_pos e
      have hbad : E.height t < E.endpoint (E.birth h) := by
        change ¬ E.endpoint (E.birth h) ≤ E.height t at bad
        omega
      have he : e < t := L.pred_lt t ht
      have hi : 0 < i := L.bin_pos t
      have hih : i ≤ h := by
        have := L.bin_le_height e
        have := L.pred_bin t ht
        change E.bin e = i at this
        omega
      have heheight : h ≤ E.height t := L.height_mono (Nat.le_of_lt he)
      let sources := (Finset.range (E.birth h)).filter fun g => i < E.bin g
      have pairing : (higherRenewals E i t).card ≤ sources.card := by
        apply Finset.card_le_card_of_injOn E.pred
        · intro g hg
          obtain ⟨hgt, hig, hgr⟩ := Finset.mem_filter.mp hg
          have hgt' : g < t := Finset.mem_range.mp hgt
          have hgLower := ih g hgt' hgr
          have hgHeight := L.height_mono (Nat.le_of_lt hgt')
          have hp : 0 < E.height (E.pred g) := height_pos (E.pred g)
          have hp_lt : E.height (E.pred g) < h := by
            by_contra hn
            have hle : h ≤ E.height (E.pred g) := by omega
            have hbirth : E.birth h ≤ E.birth (E.height (E.pred g)) := by
              by_contra hb
              have hb' : E.birth (E.height (E.pred g)) < E.birth h := by omega
              have hx := (L.birth_cut h hh _).mpr hb'
              rw [L.birth_height _ hp] at hx
              omega
            have hm := endpoint_mono hbirth
            omega
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_range.mpr ((L.birth_cut h hh _).mp hp_lt), ?_⟩
          simpa only [L.pred_bin g hgr] using hig
        · intro a ha b hb hab
          exact pred_injective a (Finset.mem_filter.mp ha).2.2
            b (Finset.mem_filter.mp hb).2.2 hab
      let births := sources.filter fun g => ¬ E.Renewal g
      let renewals := sources.filter E.Renewal
      have hsplit : births.card + renewals.card = sources.card := by
        simpa only [births, renewals, Nat.add_comm] using
          (Finset.card_filter_add_card_filter_not (s := sources) E.Renewal)
      have births_bound : births.card ≤ h - i := by
        have hcard : births.card ≤ (Finset.Ico (i + 1) h).card := by
          apply Finset.card_le_card_of_injOn E.bin
          · intro g hg
            obtain ⟨hgs, hgb⟩ := Finset.mem_filter.mp hg
            obtain ⟨hgr, hig⟩ := Finset.mem_filter.mp hgs
            have gh : E.height g < h :=
              (L.birth_cut h hh g).mpr (Finset.mem_range.mp hgr)
            have bg : g = E.birth (E.bin g) := by simpa [EventSequence.Renewal] using hgb
            have hbheight : E.height g = E.bin g := by
              exact (congrArg E.height bg).trans (L.birth_height _ (L.bin_pos g))
            apply Finset.mem_Ico.mpr
            omega
          · intro a ha b hb hab
            have ba : a = E.birth (E.bin a) := by
              simpa [EventSequence.Renewal] using (Finset.mem_filter.mp ha).2
            have bb : b = E.birth (E.bin b) := by
              simpa [EventSequence.Renewal] using (Finset.mem_filter.mp hb).2
            exact ba.trans ((congrArg E.birth hab).trans bb.symm)
        rw [Nat.card_Ico] at hcard
        omega
      have renewals_bound : renewals.card ≤ (higherRenewals E i e).card := by
        apply Finset.card_le_card
        intro g hg
        obtain ⟨hgs, hgr⟩ := Finset.mem_filter.mp hg
        obtain ⟨hgb, hig⟩ := Finset.mem_filter.mp hgs
        have hge : g < e := lt_of_lt_of_le (Finset.mem_range.mp hgb) (birth_before e)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hge, hig, hgr⟩
      have balance := L.reset_balance t ht
      have nlower := endpoint_mono (birth_before e)
      change E.endpoint e + h + (higherRenewals E i e).card =
        E.height t + (higherRenewals E i t).card at balance
      change E.endpoint (E.birth h) ≤ E.endpoint e at nlower
      omega
  refine ⟨lower f hf, ?_⟩
  let e := E.pred f
  let h := E.height e
  have he : e < f := L.pred_lt f hf
  have hheight : h ≤ E.height f := L.height_mono (Nat.le_of_lt he)
  have rho_mono : (higherRenewals E (E.bin f) e).card ≤
      (higherRenewals E (E.bin f) f).card := by
    apply Finset.card_le_card
    intro g hg
    obtain ⟨hge, hgi⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hge) he), hgi⟩
  have balance := L.reset_balance f hf
  change E.endpoint e + h + (higherRenewals E (E.bin f) e).card =
    E.height f + (higherRenewals E (E.bin f) f).card at balance
  have upper_reset : E.height f ≤ E.endpoint e + h := by omega
  let q := E.birth (h + 1)
  have heq : e < q := (L.birth_cut (h + 1) (by omega) e).mp (by omega)
  have hq : 0 < q := by omega
  have hpq : q - 1 + 1 = q := by omega
  have heprev : e ≤ q - 1 := by omega
  have htime := endpoint_mono heprev
  have hstep := L.endpoint_step (q - 1)
  rw [hpq] at hstep
  have hbin : E.bin q = h + 1 := L.birth_bin _ (by omega)
  rw [hbin] at hstep
  change E.height f < E.endpoint q
  omega

end D5.S3.Combinatorics.GreedyBrick.SuccessorBand

end

section

namespace D5.S3.ArithSums.GreedyBrickCapacityTotality

def transfer (n : ℕ) : List ℕ → List ℕ × Bool
  | [] => ([], true)
  | c :: cs =>
    if n ≤ c then ((c - n) :: cs, true)
    else
      let t := transfer n cs
      if t.2 then ((c + n) :: t.1, false) else (c :: t.1, false)

def step (n : ℕ) (cs : List ℕ) : List ℕ :=
  let t := transfer n cs
  if t.2 then n :: t.1 else t.1

def area : List ℕ → ℕ
  | [] => 0
  | c :: cs => (cs.length + 1) * c + area cs

def widths : List ℕ → List ℕ
  | [] => []
  | c :: cs => c :: (widths cs).map (fun w => c + w)

def capacities : List ℕ → List ℕ
  | [] => []
  | w :: ws => w :: capacities (ws.map (fun v => v - w))
termination_by ws => ws.length
decreasing_by simp

def extendRow (n : ℕ) : List ℕ → List ℕ
  | [] => [n]
  | [w] => [w + n]
  | w :: v :: ws =>
    if w + n ≤ v then (w + n) :: v :: ws
    else w :: extendRow n (v :: ws)

def sourceRowStep (n : ℕ) : List ℕ → List ℕ
  | [] => [n]
  | w :: ws => if n ≤ w then n :: w :: ws else extendRow n (w :: ws)

def RowTransitionCorrespondence : Prop :=
  ∀ n cs, 0 < n → widths (step n cs) = sourceRowStep n (widths cs)

def trajectory : ℕ → List ℕ
  | 0 => []
  | N + 1 => step (N + 1) (trajectory N)

private theorem transfer_invariants (n : ℕ) (hn : 0 < n) (cs : List ℕ)
    (hc : ∀ c ∈ cs, c ≤ 2 * n - 1) :
    (transfer n cs).1.length = cs.length ∧
    (∀ c ∈ (transfer n cs).1, c ≤ 2 * n - 1) ∧
    area (transfer n cs).1 + (if (transfer n cs).2 then cs.length * n else 0) =
      area cs + (if (transfer n cs).2 then 0 else n) := by
  induction cs with
  | nil => simp [transfer, area]
  | cons c cs ih =>
    have hcs : ∀ d ∈ cs, d ≤ 2 * n - 1 := by
      intro d hd
      exact hc d (List.mem_cons_of_mem c hd)
    have hc' := hc c (by simp)
    obtain ⟨hl, hb, ha⟩ := ih hcs
    by_cases he : n ≤ c
    · simp only [transfer, if_pos he, List.length_cons,
        ↓reduceIte, area]
      refine ⟨by trivial, ?_, ?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · omega
        · exact hcs d hd
      · have hex := Nat.sub_add_cancel he
        nlinarith
    · simp only [transfer, if_neg he]
      cases ht : (transfer n cs).2
      · simp only [ht, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, area] at *
        refine ⟨by omega, ?_, ?_⟩
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact hc'
          · exact hb d hd
        · rw [hl]
          omega
      · simp only [ht, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, area] at *
        refine ⟨by omega, ?_, ?_⟩
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · omega
          · exact hb d hd
        · rw [hl]
          nlinarith

theorem step_invariants (n : ℕ) (hn : 0 < n) (cs : List ℕ)
    (hc : ∀ c ∈ cs, c ≤ 2 * n - 1) :
    cs.length ≤ (step n cs).length ∧
    (step n cs).length ≤ cs.length + 1 ∧
    (∀ c ∈ step n cs, c ≤ 2 * n - 1) ∧
    area (step n cs) = area cs + n := by
  obtain ⟨hl, hb, ha⟩ := transfer_invariants n hn cs hc
  unfold step
  cases ht : (transfer n cs).2
  · simp only [ht, Bool.false_eq_true, ↓reduceIte] at *
    exact ⟨by omega, by omega, hb, by omega⟩
  · simp only [ht, ↓reduceIte, List.length_cons, area] at *
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · omega
      · exact hb c hc
    · nlinarith

theorem reachable_invariants (N : ℕ) :
    (∀ c ∈ trajectory N, c ≤ 2 * N - 1) ∧
    area (trajectory N) = ∑ i ∈ Finset.range (N + 1), i ∧
    (trajectory N).length ≤ (trajectory (N + 1)).length ∧
    (trajectory (N + 1)).length ≤ (trajectory N).length + 1 := by
  have base : ∀ N, (∀ c ∈ trajectory N, c ≤ 2 * N - 1) ∧
      area (trajectory N) = ∑ i ∈ Finset.range (N + 1), i := by
    intro N
    induction N with
    | zero => simp [trajectory, area]
    | succ N ih =>
      have hc : ∀ c ∈ trajectory N, c ≤ 2 * (N + 1) - 1 := by
        intro c hc
        have := ih.1 c hc
        omega
      obtain ⟨_, _, hb, ha⟩ := step_invariants (N + 1) (by omega) (trajectory N) hc
      refine ⟨hb, ?_⟩
      change area (step (N + 1) (trajectory N)) = _
      rw [ha, ih.2]
      exact (Finset.sum_range_succ (fun i : ℕ => i) (N + 1)).symm
  obtain ⟨hb, ha⟩ := base N
  have hc : ∀ c ∈ trajectory N, c ≤ 2 * (N + 1) - 1 := by
    intro c hc
    have := hb c hc
    omega
  obtain ⟨hl, hu, _, _⟩ := step_invariants (N + 1) (by omega) (trajectory N) hc
  exact ⟨hb, ha, hl, hu⟩

theorem birth_totality (m : ℕ) (hm : 1 ≤ m) :
    ∃ B : ℕ, 0 < B ∧ (trajectory B).length = m ∧
      (∀ K < B, (trajectory K).length < m) ∧
      B ≤ if m = 1 then 1 else 2 * m * (m - 1) - 1 := by
  have area_bound : ∀ (cs : List ℕ) (cap : ℕ),
      (∀ c ∈ cs, c ≤ cap) →
      area cs ≤ cap * (∑ i ∈ Finset.range (cs.length + 1), i) := by
    intro cs
    induction cs with
    | nil => intro cap hc; simp [area]
    | cons c cs ih =>
      intro cap hc
      have hc' := hc c (by simp)
      have hb := ih cap (fun d hd => hc d (List.mem_cons_of_mem c hd))
      simp only [area, List.length_cons]
      rw [Finset.sum_range_succ (fun i : ℕ => i) (cs.length + 1)]
      nlinarith
  have obstruction : ∀ N, 0 < N →
      N + 1 < 2 * (trajectory N).length * ((trajectory N).length + 1) := by
    intro N hn
    let cs := trajectory N
    let t := ∑ i ∈ Finset.range (cs.length + 1), i
    obtain ⟨hc, ha, _, _⟩ := reachable_invariants N
    have hab := area_bound cs (2 * N - 1) hc
    have har : area cs * 2 = N * (N + 1) := by
      rw [ha]
      have h := Finset.sum_range_id_mul_two (N + 1)
      simpa [Nat.add_sub_cancel, Nat.mul_comm] using h
    have ht : t * 2 = cs.length * (cs.length + 1) := by
      have h := Finset.sum_range_id_mul_two (cs.length + 1)
      simpa [t, Nat.add_sub_cancel, Nat.mul_comm] using h
    have htp : 0 < t := by
      change area cs ≤ (2 * N - 1) * t at hab
      by_contra h
      have hz : t = 0 := by omega
      rw [hz, Nat.mul_zero] at hab
      have hz' : area cs = 0 := by omega
      rw [hz'] at har
      nlinarith
    have hsub : 2 * N - 1 + 1 = 2 * N := by omega
    have has : area cs < (2 * N) * t := by
      change area cs ≤ (2 * N - 1) * t at hab
      nlinarith
    have hs : N * (N + 1) < N * (2 * cs.length * (cs.length + 1)) := by
      nlinarith
    exact (Nat.mul_lt_mul_left hn).mp hs
  let bound := if m = 1 then 1 else 2 * m * (m - 1) - 1
  have crosses : m ≤ (trajectory bound).length := by
    by_cases hm1 : m = 1
    · subst m
      simp [bound, trajectory, step, transfer]
    · have hm2 : 2 ≤ m := by omega
      have hprod : 0 < 2 * m * (m - 1) := by
        have hpred : 0 < m - 1 := by omega
        positivity
      have hp2 : 2 ≤ 2 * m * (m - 1) := by
        have hpred : 1 ≤ m - 1 := by omega
        nlinarith
      have hbound : bound = 2 * m * (m - 1) - 1 := by simp [bound, hm1]
      have hbpos : 0 < bound := by omega
      have ho := obstruction bound hbpos
      by_contra h
      have hh : (trajectory bound).length ≤ m - 1 := by omega
      have hsum : (trajectory bound).length + 1 ≤ m := by omega
      have hmult := Nat.mul_le_mul hh hsum
      have heq : bound + 1 = 2 * m * (m - 1) := by omega
      nlinarith
  have exists_cross : ∃ N, m ≤ (trajectory N).length := ⟨bound, crosses⟩
  let B := Nat.find exists_cross
  have hB := Nat.find_spec exists_cross
  have hmin : ∀ K < B, (trajectory K).length < m := by
    intro K hK
    have h := Nat.find_min exists_cross hK
    omega
  have hpos : 0 < B := by
    by_contra h
    have hb0 : B = 0 := by omega
    change m ≤ (trajectory B).length at hB
    rw [hb0] at hB
    simp [trajectory] at hB
    omega
  have heq : (trajectory B).length = m := by
    have hpre := hmin (B - 1) (by omega)
    have hu := (reachable_invariants (B - 1)).2.2.2
    have hsucc : B - 1 + 1 = B := by omega
    rw [hsucc] at hu
    change m ≤ (trajectory B).length at hB
    omega
  exact ⟨B, hpos, heq, hmin, Nat.find_min' exists_cross crosses⟩

noncomputable def birth (m : ℕ) (hm : 1 ≤ m) : ℕ :=
  Nat.find (birth_totality m hm)

theorem row_transition_correspondence : RowTransitionCorrespondence := by
  intro n cs _hn
  have scan : ∀ ds : List ℕ, ∀ a : ℕ,
      extendRow n (a :: (widths ds).map (fun w => a + w)) =
        if (transfer n ds).2 then
          (a + n) :: (widths (transfer n ds).1).map (fun w => a + n + w)
        else a :: (widths (transfer n ds).1).map (fun w => a + w) := by
    intro ds
    induction ds with
    | nil => intro a; simp [widths, transfer, extendRow]
    | cons c ds ih =>
      intro a
      have shifted : (widths (c :: ds)).map (fun w => a + w) =
          (a + c) :: (widths ds).map (fun w => a + c + w) := by
        simp [widths, List.map_map, Function.comp_def, Nat.add_assoc]
      rw [shifted]
      by_cases he : n ≤ c
      · have ha : a + n ≤ a + c := by omega
        simp only [extendRow, if_pos ha, transfer, if_pos he, widths,
          List.map_cons, List.map_map, Function.comp_def, ↓reduceIte]
        have hsub : a + n + (c - n) = a + c := by omega
        simp only [hsub, ← Nat.add_assoc]
      · have ha : ¬ a + n ≤ a + c := by omega
        simp only [extendRow, if_neg ha, transfer, if_neg he]
        rw [ih]
        cases ht : (transfer n ds).2 <;>
          simp [widths, List.map_map, Function.comp_def,
            Nat.add_comm, Nat.add_left_comm]
  cases cs with
  | nil => simp [step, transfer, widths, sourceRowStep]
  | cons c cs =>
    by_cases he : n ≤ c
    · simp only [step, transfer, if_pos he, ↓reduceIte, widths,
        List.map_cons, List.map_map, Function.comp_def, sourceRowStep]
      have hsub : n + (c - n) = c := by omega
      simp only [hsub, ← Nat.add_assoc]
    · simp only [step, transfer, if_neg he, widths, sourceRowStep]
      rw [scan cs c]
      cases ht : (transfer n cs).2 <;>
        simp [widths, Nat.add_assoc]

def occupied : List ℕ → ℕ → ℕ → Prop
  | [], _, _ => False
  | w :: ws, u, y => (y = ws.length ∧ u < w) ∨ occupied ws u y

def AppendSite (n : ℕ) : List ℕ → ℕ → ℕ → Prop
  | [], _, _ => False
  | [w], x, y => x = w ∧ y = 0
  | w :: v :: ws, x, y =>
      (x = w ∧ y = ws.length + 1 ∧ w + n ≤ v) ∨ AppendSite n (v :: ws) x y

def PlacementSite (n : ℕ) (ws : List ℕ) (x y : ℕ) : Prop :=
  (x = 0 ∧ y = ws.length ∧
    (ws = [] ∨ ∃ w vs, ws = w :: vs ∧ n ≤ w)) ∨ AppendSite n ws x y

def LegalBrick (n : ℕ) (ws : List ℕ) (x y : ℕ) : Prop :=
  (∀ u, x ≤ u → u < x + n → ¬ occupied ws u y) ∧
  (y = 0 ∨ ∀ u, x ≤ u → u < x + n → occupied ws u (y - 1)) ∧
  (x = 0 ∨ occupied ws (x - 1) y)

def BrickAddition (ws vs : List ℕ) (n x y : ℕ) : Prop :=
  (∀ u z, occupied vs u z ↔
    occupied ws u z ∨ (z = y ∧ x ≤ u ∧ u < x + n)) ∧
  (∀ u, x ≤ u → u < x + n → ¬ occupied ws u y) ∧
  (y = 0 ∨ ∀ u, x ≤ u → u < x + n → occupied ws u (y - 1)) ∧
  (x = 0 ∨ occupied ws (x - 1) y)

-- The nested interval and selector inductions share one elaboration budget.

end D5.S3.ArithSums.GreedyBrickCapacityTotality

end

section

namespace D5.S3.Combinatorics.GreedyBrick.RestBlock

open SuccessorBand
open D5.S3.ArithSums.GreedyBrickCapacityTotality

def firstZeroBin : List ℕ → ℕ
  | [] => 1
  | c :: cs => if c = 0 then 1 else firstZeroBin cs + 1

def placeBricks (N : ℕ) (cs : List ℕ) : ℕ → List ℕ
  | 0 => cs
  | k + 1 => placeBricks (N + 1) (step (N + 1) cs) k

def restCapacity (N : ℕ) : List ℕ → List ℕ
  | [] => [N + 1]
  | c :: cs => if c = 0 then (N + 1) :: cs else (c - 1) :: restCapacity (N + 1) cs

theorem literal_rest_block (s : RestState) :
    ∃ t : RestState, RestEventStep s t (firstZeroBin s.capacity) ∧
      placeBricks s.endpoint s.capacity.reverse (firstZeroBin s.capacity) =
        t.capacity.reverse := by
  have pass (n : ℕ) (us ds : List ℕ)
      (hu : ∀ c ∈ us, c < n) (hf : (transfer n ds).2 = false) :
      transfer n (us ++ ds) = (us ++ (transfer n ds).1, false) := by
    induction us with
    | nil => apply Prod.ext <;> simp [hf]
    | cons c us ih =>
      have hc : ¬ n ≤ c := by have := hu c (by simp); omega
      have ht := ih (fun d hd => hu d (by simp [hd]))
      simp [transfer, hc, ht]
  have relay : ∀ (cs : List ℕ) (N a : ℕ) (lower : List ℕ),
      0 < a → (∀ c ∈ cs, c ≤ N) →
      placeBricks N (cs.reverse ++ (N + a) :: lower) (firstZeroBin cs) =
        (restCapacity N cs).reverse ++ (a - 1) :: lower := by
    intro cs
    induction cs with
    | nil =>
      intro N a lower ha _
      have he : N + 1 ≤ N + a := by omega
      have hd : N + a - (N + 1) = a - 1 := by omega
      simp [firstZeroBin, restCapacity, placeBricks, step, transfer, he, hd]
    | cons c cs ih =>
      intro N a lower ha hb
      have hc := hb c (by simp)
      have hn : ¬ N + 1 ≤ c := by omega
      have he : N + 1 ≤ N + a := by omega
      have hd : N + a - (N + 1) = a - 1 := by omega
      have hbase : transfer (N + 1) (c :: (N + a) :: lower) =
          ((c + (N + 1)) :: (a - 1) :: lower, false) := by
        simp [transfer, hn, he, hd]
      have hp := pass (N + 1) cs.reverse (c :: (N + a) :: lower)
        (by intro d hd'; have := hb d (by simp only [List.mem_reverse] at hd'; simp [hd']); omega)
        (by rw [hbase])
      have hs : step (N + 1) (cs.reverse ++ c :: (N + a) :: lower) =
          cs.reverse ++ (c + (N + 1)) :: (a - 1) :: lower := by
        unfold step
        rw [hp, hbase]
        simp
      by_cases hz : c = 0
      · subst c
        simpa [firstZeroBin, restCapacity, placeBricks, List.reverse_cons,
          List.append_assoc] using hs
      · have hi := ih (N + 1) c ((a - 1) :: lower) (by omega)
          (by intro d hd'; have := hb d (by simp [hd']); omega)
        simp only [firstZeroBin, if_neg hz, restCapacity, placeBricks,
          List.reverse_cons, List.append_assoc, List.singleton_append]
        rw [hs]
        simpa [Nat.add_comm] using hi
  have realization : ∀ (cs : List ℕ) (N : ℕ),
      (∀ c ∈ cs, c ≤ N) →
      placeBricks N cs.reverse (firstZeroBin cs) = (restCapacity N cs).reverse := by
    intro cs N hb
    cases cs with
    | nil => simp [firstZeroBin, restCapacity, placeBricks, step, transfer]
    | cons c cs =>
      have hc := hb c (by simp)
      have hn : ¬ N + 1 ≤ c := by omega
      have hbase : transfer (N + 1) [c] = ([c + (N + 1)], false) := by
        simp [transfer, hn]
      have hp := pass (N + 1) cs.reverse [c]
        (by intro d hd; have := hb d (by simp only [List.mem_reverse] at hd; simp [hd]); omega)
        (by rw [hbase])
      have hs : step (N + 1) (cs.reverse ++ [c]) =
          cs.reverse ++ [c + (N + 1)] := by
        unfold step
        rw [hp, hbase]
        simp
      by_cases hz : c = 0
      · subst c
        simpa [firstZeroBin, restCapacity, placeBricks] using hs
      · have hi := relay cs (N + 1) c [] (by omega)
          (by intro d hd; have := hb d (by simp [hd]); omega)
        simp only [firstZeroBin, if_neg hz, restCapacity, placeBricks,
          List.reverse_cons]
        rw [hs]
        simpa [Nat.add_comm] using hi
  have facts : ∀ (cs : List ℕ) (N : ℕ), (∀ c ∈ cs, c ≤ N) →
      0 < firstZeroBin cs ∧ firstZeroBin cs ≤ cs.length + 1 ∧
      (∀ c ∈ restCapacity N cs, c ≤ N + firstZeroBin cs) ∧
      (restCapacity N cs).length = max cs.length (firstZeroBin cs) ∧
      (∀ i (hi : i < cs.length), i + 1 < firstZeroBin cs → 0 < cs[i]'hi) ∧
      (firstZeroBin cs ≤ cs.length → cs[firstZeroBin cs - 1]? = some 0) ∧
      (∀ i (hi : i < cs.length), i + 1 < firstZeroBin cs →
        (restCapacity N cs)[i]? = some (cs[i]'hi - 1)) ∧
      (restCapacity N cs)[firstZeroBin cs - 1]? = some (N + firstZeroBin cs) ∧
      (∀ i (hi : i < cs.length), firstZeroBin cs < i + 1 →
        (restCapacity N cs)[i]? = some (cs[i]'hi)) := by
    intro cs
    induction cs with
    | nil => intro N hb; simp [firstZeroBin, restCapacity]
    | cons c cs ih =>
      intro N hb
      have hc := hb c (by simp)
      have hb' : ∀ d ∈ cs, d ≤ N + 1 := by
        intro d hd
        have := hb d (by simp [hd])
        omega
      obtain ⟨hpos, hle, hbound, hlength, hprefix, hzero, hdec, hreset, hsuffix⟩ := ih (N + 1) hb'
      by_cases hz : c = 0
      · subst c
        simp only [firstZeroBin, restCapacity, ↓reduceIte, List.length_cons]
        refine ⟨by omega, by omega, ?_, by simp, ?_, by simp, ?_, by simp, ?_⟩
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · omega
          · have := hb d (by simp [hd]); omega
        · intro i hi hik; omega
        · intro i hi hik; omega
        · intro i hi hik
          cases i with
          | zero => omega
          | succ i => simp
      · simp only [firstZeroBin, if_neg hz, restCapacity, List.length_cons]
        refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · omega
          · have := hbound d hd; omega
        · rw [hlength]
          omega
        · intro i hi hik
          cases i with
          | zero => simp; omega
          | succ i => simpa using hprefix i (by omega) (by omega)
        · intro hk
          have := hzero (by omega)
          have heq : firstZeroBin cs + 1 - 1 = (firstZeroBin cs - 1) + 1 := by omega
          rw [heq]
          simpa using this
        · intro i hi hik
          cases i with
          | zero => simp
          | succ i => simpa using hdec i (by omega) (by omega)
        · have heq : firstZeroBin cs + 1 - 1 = (firstZeroBin cs - 1) + 1 := by omega
          rw [heq]
          simpa only [List.getElem?_cons_succ, Nat.add_assoc,
            Nat.add_comm 1 (firstZeroBin cs)] using hreset
        · intro i hi hik
          cases i with
          | zero => omega
          | succ i => simpa using hsuffix i (by omega) (by omega)
  obtain ⟨hpos, hle, hbound, hlength, hprefix, hzero, hdec, hreset, hsuffix⟩ :=
    facts s.capacity s.endpoint s.bounded
  let t : RestState := ⟨s.endpoint + firstZeroBin s.capacity,
    restCapacity s.endpoint s.capacity, hbound⟩
  refine ⟨t, ?_, realization s.capacity s.endpoint s.bounded⟩
  refine ⟨hpos, hle, rfl, hlength, ?_, hzero, ?_, hreset, ?_⟩
  · intro j hj
    exact hprefix j.val j.isLt hj
  · intro j hj
    simpa using hdec j.val j.isLt hj
  · intro j hj
    simpa using hsuffix j.val j.isLt hj

end D5.S3.Combinatorics.GreedyBrick.RestBlock

end

section

namespace D5.S3.Combinatorics.GreedyBrick.EventRealization
open D5.S3.Combinatorics.GreedyBrick.SuccessorBand

structure RestHistory where
  state : ℕ → RestState
  bin : ℕ → ℕ
  step : ∀ t, RestEventStep (state t) (state (t + 1)) (bin (t + 1))

structure RestTrace extends RestHistory where
  initial_endpoint : (state 0).endpoint = 1
  initial_capacity : (state 0).capacity = [1]
  initial_bin : bin 0 = 1
  unbounded : ∀ h, ∃ t, h ≤ (state t).capacity.length

instance : Coe RestTrace RestHistory := ⟨RestTrace.toRestHistory⟩

def higherSteps (T : RestHistory) (i e d : ℕ) : Finset ℕ :=
  (Finset.range d).filter fun q => i < T.bin (e + q + 1)

theorem no_reset_budget (T : RestHistory) (i e d c : ℕ)
    (hi : 0 < i)
    (hc : (T.state e).capacity[i - 1]? = some c)
    (hn : ∀ g, e < g → g ≤ e + d → T.bin g ≠ i) :
    ∃ r, (T.state (e + d)).capacity[i - 1]? = some r ∧
      r + (higherSteps T i e d).card = c ∧
      (T.state (e + d)).capacity.length ≤
        (T.state e).capacity.length + (higherSteps T i e d).card := by
  classical
  induction d with
  | zero => exact ⟨c, by simpa using hc, by simp [higherSteps], by simp [higherSteps]⟩
  | succ d ih =>
    obtain ⟨r, hr, hbudget, hheight⟩ := ih (fun g hg hgd => hn g hg (by omega))
    let s := T.state (e + d)
    let t := T.state (e + d + 1)
    let k := T.bin (e + d + 1)
    have step : RestEventStep s t k := T.step (e + d)
    have hlen : i ≤ s.capacity.length := by
      have hmem := List.getElem?_eq_some_iff.mp hr
      obtain ⟨hlt, _⟩ := hmem
      dsimp [s]
      omega
    have hik : k ≠ i := hn _ (by omega) (by omega)
    have hcard : (higherSteps T i e (d + 1)).card =
        (higherSteps T i e d).card + (if i < k then 1 else 0) := by
      simp only [higherSteps, Finset.range_add_one, Finset.filter_insert]
      by_cases h : i < k
      · rw [if_pos h, Finset.card_insert_of_notMem]
        · rw [if_pos h]
        · simp
      · rw [if_neg h, if_neg h]
        omega
    let j : Fin s.capacity.length := ⟨i - 1, by omega⟩
    have hget : s.capacity.get j = r := by
      have hj : s.capacity[j.val]? = some (s.capacity.get j) := by simp
      have : some (s.capacity.get j) = some r := hj.symm.trans hr
      exact Option.some.inj this
    by_cases h : i < k
    · have hp := step.prefix_pos j (by dsimp [j]; omega)
      have hd := step.prefix_decrement j (by dsimp [j]; omega)
      rw [hget] at hp hd
      refine ⟨r - 1, ?_, ?_, ?_⟩
      · simpa [t, j, Nat.add_assoc] using hd
      · rw [hcard, if_pos h]
        omega
      · have ht : t.capacity.length ≤ s.capacity.length + 1 := by
          rw [step.height_eq]
          exact max_le (by omega) step.label_le
        have hh : s.capacity.length ≤ (T.state e).capacity.length +
            (higherSteps T i e d).card := hheight
        have hb : t.capacity.length ≤ (T.state e).capacity.length +
            (higherSteps T i e d).card + 1 := by omega
        rw [hcard, if_pos h]
        simpa only [t, Nat.add_assoc] using hb
    · have hs := step.suffix_unchanged j (by dsimp [j]; omega)
      rw [hget] at hs
      refine ⟨r, ?_, ?_, ?_⟩
      · simpa [t, j, Nat.add_assoc] using hs
      · rw [hcard, if_neg h]
        omega
      · have ht := step.height_eq
        have hk : k ≤ s.capacity.length := by omega
        rw [max_eq_left hk] at ht
        rw [hcard, if_neg h]
        simpa only [t, Nat.add_assoc, Nat.add_zero] using ht.le.trans hheight

theorem future_same_bin (T : RestTrace) (e : ℕ) :
    ∃ f, e < f ∧ T.bin f = T.bin e := by
  have hpos : ∀ t, 0 < T.bin t := by
    intro t
    cases t with
    | zero => rw [T.initial_bin]; omega
    | succ t => exact (T.step t).label_pos
  have hbin : ∀ t, T.bin t ≤ (T.state t).capacity.length := by
    intro t
    cases t with
    | zero => simp [T.initial_bin, T.initial_capacity]
    | succ t =>
      rw [(T.step t).height_eq]
      exact Nat.le_max_right _ _
  have hmono : Monotone (fun t => (T.state t).capacity.length) :=
    monotone_nat_of_le_succ fun t => by
      rw [(T.step t).height_eq]
      exact Nat.le_max_left _ _
  obtain ⟨c, hc⟩ : ∃ c, (T.state e).capacity[T.bin e - 1]? = some c := by
    have hb : T.bin e - 1 < (T.state e).capacity.length := by
      have := hpos e; have := hbin e; omega
    exact ⟨(T.state e).capacity[T.bin e - 1], List.getElem?_eq_getElem hb⟩
  by_contra hn
  have hn' : ∀ g, e < g → T.bin g ≠ T.bin e := by
    intro g hg heq
    exact hn ⟨g, hg, heq⟩
  obtain ⟨n, hlarge⟩ := T.unbounded ((T.state e).capacity.length + c + 1)
  have hen : e ≤ n := by
    by_contra bad
    have hm : (T.state n).capacity.length ≤ (T.state e).capacity.length :=
      hmono (show n ≤ e by omega)
    omega
  have hadd : e + (n - e) = n := by omega
  obtain ⟨r, _, hb, hh⟩ := no_reset_budget T (T.bin e) e (n - e) c
    (hpos e) hc (fun g hg _ => hn' g hg)
  rw [hadd] at hh
  omega

noncomputable def events (T : RestTrace) : EventSequence where
  endpoint t := (T.state t).endpoint
  bin := T.bin
  height t := (T.state t).capacity.length
  birth h := Nat.find (T.unbounded h)
  pred f := Nat.findGreatest (fun e => T.bin e = T.bin f) (f - 1)

structure Chronology (E : EventSequence) : Prop where
  bin_pos : ∀ t, 0 < E.bin t
  bin_le_height : ∀ t, E.bin t ≤ E.height t
  height_mono : Monotone E.height
  birth_height : ∀ h, 0 < h → E.height (E.birth h) = h
  birth_bin : ∀ h, 0 < h → E.bin (E.birth h) = h
  birth_cut : ∀ h, 0 < h → ∀ t, E.height t < h ↔ t < E.birth h
  endpoint_step : ∀ t, E.endpoint (t + 1) = E.endpoint t + E.bin (t + 1)
  pred_lt : ∀ f, E.Renewal f → E.pred f < f
  pred_bin : ∀ f, E.Renewal f → E.bin (E.pred f) = E.bin f
  pred_immediate : ∀ f, E.Renewal f → ∀ g,
    E.pred f < g → g < f → E.bin g ≠ E.bin f

noncomputable def successor (T : RestTrace) (e : ℕ) : ℕ :=
  Nat.find (future_same_bin T e)

theorem event_laws_realization (T : RestTrace) : EventLaws (events T) := by
  classical
  let E := events T
  have C : Chronology E := by
    have hp : ∀ t, 0 < E.bin t := by
      intro t
      cases t with
      | zero => simpa only [E, events, T.initial_bin] using (show 0 < 1 by decide)
      | succ t => exact (T.step t).label_pos
    have hb : ∀ t, E.bin t ≤ E.height t := by
      intro t
      cases t with
      | zero => simp [E, events, T.initial_bin, T.initial_capacity]
      | succ t =>
        change T.bin (t + 1) ≤ (T.state (t + 1)).capacity.length
        rw [(T.step t).height_eq]
        exact Nat.le_max_right _ _
    have hm : Monotone E.height := monotone_nat_of_le_succ fun t => by
      change (T.state t).capacity.length ≤ (T.state (t + 1)).capacity.length
      rw [(T.step t).height_eq]
      exact Nat.le_max_left _ _
    have cut : ∀ h, 0 < h → ∀ t, E.height t < h ↔ t < E.birth h := by
      intro h _ t
      constructor
      · intro ht
        by_contra hn
        have hs : h ≤ E.height (E.birth h) := Nat.find_spec (T.unbounded h)
        have hh : E.height (E.birth h) ≤ E.height t := hm (by omega)
        omega
      · intro ht
        have hn := Nat.find_min (T.unbounded h) ht
        change ¬ h ≤ E.height t at hn
        omega
    have birth : ∀ h, 0 < h → E.height (E.birth h) = h ∧ E.bin (E.birth h) = h := by
      intro h hh
      have hs : h ≤ E.height (E.birth h) := Nat.find_spec (T.unbounded h)
      cases hq : E.birth h with
      | zero =>
        have hheight : E.height 0 = 1 := by simp [E, events, T.initial_capacity]
        have hbin : E.bin 0 = 1 := T.initial_bin
        rw [hq] at hs
        constructor <;> omega
      | succ q =>
        have hprev : E.height q < h := (cut h hh q).mpr (by omega)
        have hs' := (T.step q).height_eq
        have hl := (T.step q).label_le
        change E.height (q + 1) = max (E.height q) (E.bin (q + 1)) at hs'
        change E.bin (q + 1) ≤ E.height q + 1 at hl
        rw [hq] at hs
        constructor <;> omega
    have earlier : ∀ f, E.Renewal f → ∃ e, e < f ∧ E.bin e = E.bin f := by
      intro f hf
      let b := E.birth (E.bin f)
      have hbl : b ≤ f := by
        by_contra hn
        have hc := (cut (E.bin f) (hp f) f).mpr (show f < b by omega)
        have := hb f
        omega
      have hne : f ≠ b := hf
      exact ⟨b, by omega, (birth _ (hp f)).2⟩
    refine ⟨hp, hb, hm, (fun h hh => (birth h hh).1),
      (fun h hh => (birth h hh).2), cut, ?_, ?_, ?_, ?_⟩
    · intro t
      exact (T.step t).endpoint_eq
    · intro f hf
      obtain ⟨e, he, _⟩ := earlier f hf
      have hpred : E.pred f ≤ f - 1 := Nat.findGreatest_le _
      omega
    · intro f hf
      obtain ⟨e, he, heb⟩ := earlier f hf
      exact Nat.findGreatest_spec (P := fun e => T.bin e = T.bin f)
        (show e ≤ f - 1 by omega) heb
    · intro f _ g hg hgf
      exact (Nat.findGreatest_eq_iff (P := fun e => T.bin e = T.bin f)
        (k := f - 1) (m := E.pred f) |>.mp rfl).2.2 hg (by omega)
  let A (i t : ℕ) := ((Finset.range t).filter fun g => i < T.bin g).card
  have update (i t : ℕ) : A i (t + 1) = A i t + (if i < T.bin t then 1 else 0) := by
    dsimp [A]
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : i < T.bin t
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp)]
    · rw [if_neg h, if_neg h]
      omega
  have cumulative (i e d : ℕ) : A i (e + d + 1) =
      A i (e + 1) + (higherSteps T i e d).card := by
    induction d with
    | zero => simp [higherSteps]
    | succ d ih =>
      have hc : (higherSteps T i e (d + 1)).card =
          (higherSteps T i e d).card + (if i < T.bin (e + d + 1) then 1 else 0) := by
        simp only [higherSteps, Finset.range_add_one, Finset.filter_insert]
        by_cases h : i < T.bin (e + d + 1)
        · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp)]
        · rw [if_neg h, if_neg h]
          omega
      rw [show e + (d + 1) + 1 = (e + d + 1) + 1 by omega, update, ih, hc]
      omega
  have split (i t : ℕ) (ht : E.bin t = i) :
      A i t = E.height t - i + (higherRenewals E i t).card := by
    let S := (Finset.range t).filter fun g => i < E.bin g
    let B := S.filter fun g => ¬ E.Renewal g
    have hB : B.card = (Finset.Ico (i + 1) (E.height t + 1)).card := by
      apply Finset.card_bij (fun g _ => E.bin g)
      · intro g hg
        obtain ⟨hs, hr⟩ := Finset.mem_filter.mp hg
        obtain ⟨hgt, hgi⟩ := Finset.mem_filter.mp hs
        have hlt : g < t := Finset.mem_range.mp hgt
        have hbirth : g = E.birth (E.bin g) := by
          simpa [EventSequence.Renewal] using hr
        have hh : E.height g = E.bin g := by
          exact (congrArg E.height hbirth).trans (C.birth_height _ (C.bin_pos g))
        have hm : E.height g ≤ E.height t := C.height_mono (by omega)
        apply Finset.mem_Ico.mpr
        omega
      · intro a ha b hb hab
        have hba : a = E.birth (E.bin a) := by
          simpa [EventSequence.Renewal] using (Finset.mem_filter.mp ha).2
        have hbb : b = E.birth (E.bin b) := by
          simpa [EventSequence.Renewal] using (Finset.mem_filter.mp hb).2
        exact hba.trans ((congrArg E.birth hab).trans hbb.symm)
      · intro h hh
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hh
        have hp : 0 < h := by omega
        have hb : E.birth h ≤ t := by
          by_contra bad
          have hh' := (C.birth_cut h hp t).mpr (by omega)
          omega
        have hbin := C.birth_bin h hp
        have hbt : E.birth h < t := by
          by_contra bad
          have heq : E.birth h = t := by omega
          rw [heq, ht] at hbin
          omega
        refine ⟨E.birth h, ?_, hbin⟩
        apply Finset.mem_filter.mpr
        constructor
        · apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_range.mpr hbt, by omega⟩
        · simp only [EventSequence.Renewal, hbin, not_not]
    have hcard : B.card = E.height t - i := by
      rw [Nat.card_Ico] at hB
      omega
    have hr : S.filter E.Renewal = higherRenewals E i t := by
      ext g
      simp [S, higherRenewals, and_assoc]
    have hs := Finset.card_filter_add_card_filter_not (s := S) E.Renewal
    rw [hr] at hs
    change (higherRenewals E i t).card + B.card = A i t at hs
    omega
  refine {
    bin_pos := C.bin_pos
    bin_le_height := C.bin_le_height
    height_mono := C.height_mono
    birth_height := C.birth_height
    birth_bin := C.birth_bin
    birth_cut := C.birth_cut
    endpoint_step := C.endpoint_step
    pred_lt := C.pred_lt
    pred_bin := C.pred_bin
    pred_immediate := C.pred_immediate
    reset_balance := ?_ }
  intro f hf
  let e := E.pred f
  let i := E.bin f
  have hef : e < f := C.pred_lt f hf
  have hei : E.bin e = i := C.pred_bin f hf
  have hip : 0 < i := C.bin_pos f
  have hil : i ≤ E.height e := by rw [← hei]; exact C.bin_le_height e
  have hreset : (T.state e).capacity[i - 1]? = some (E.endpoint e) := by
    cases hx : e with
    | zero =>
      have hi1 : i = 1 := by
        rw [hx] at hei
        exact hei.symm.trans T.initial_bin
      simp [hi1, E, events, T.initial_capacity, T.initial_endpoint]
    | succ q =>
      have hres := (T.step q).reset
      have hbin : T.bin (q + 1) = i := by simpa only [hx, E, events] using hei
      rw [hbin] at hres
      simpa [hx, E, events] using hres
  have hfirst : (T.state (f - 1)).capacity[i - 1]? = some 0 := by
    have hfpos : 0 < f := by omega
    have hsucc : f - 1 + 1 = f := by omega
    have hs := T.step (f - 1)
    have hmono : E.height e ≤ E.height (f - 1) := C.height_mono (by omega)
    have hle : i ≤ (T.state (f - 1)).capacity.length := by
      change i ≤ E.height (f - 1)
      omega
    simpa [hsucc, i, E, events] using hs.first_zero (by simpa [hsucc, i, E, events] using hle)
  let d := f - 1 - e
  have hde : e + d = f - 1 := by dsimp [d]; omega
  obtain ⟨r, hr, hbudget, _⟩ := no_reset_budget T i e d (E.endpoint e) hip hreset (by
    intro g heg hgd
    exact C.pred_immediate f hf g heg (by omega))
  rw [hde, hfirst] at hr
  have hr0 : r = 0 := (Option.some.inj hr).symm
  rw [hr0, Nat.zero_add] at hbudget
  have hcum := cumulative i e d
  have hfde : e + d + 1 = f := by omega
  have heib : T.bin e = i := hei
  rw [hfde, update, heib, if_neg (by omega : ¬ i < i), Nat.add_zero, hbudget] at hcum
  have se := split i e hei
  have sf := split i f rfl
  have hif : i ≤ E.height f := C.bin_le_height f
  change E.endpoint e + E.height e + (higherRenewals E i e).card =
    E.height f + (higherRenewals E i f).card
  omega

theorem successor_inverse_laws (T : RestTrace) :
    (∀ e, e < successor T e ∧ (events T).bin (successor T e) = (events T).bin e ∧
      (events T).Renewal (successor T e) ∧ (events T).pred (successor T e) = e ∧
      ∀ g, e < g → g < successor T e → (events T).bin g ≠ (events T).bin e) ∧
    (∀ f, (events T).Renewal f → successor T ((events T).pred f) = f) := by
  classical
  let E := events T
  have C : EventLaws E := event_laws_realization T
  have spec (e : ℕ) : e < successor T e ∧ E.bin (successor T e) = E.bin e :=
    Nat.find_spec (future_same_bin T e)
  have immediate (e g : ℕ) (heg : e < g) (hgs : g < successor T e) :
      E.bin g ≠ E.bin e := by
    intro heq
    exact Nat.find_min (future_same_bin T e) hgs ⟨heg, heq⟩
  have sr (e : ℕ) : E.Renewal (successor T e) := by
    have hs := spec e
    have hb : E.birth (E.bin e) ≤ e := by
      by_contra hn
      have hc := (C.birth_cut (E.bin e) (C.bin_pos e) e).mpr (by omega)
      have hh := C.bin_le_height e
      omega
    change successor T e ≠ E.birth (E.bin (successor T e))
    rw [hs.2]
    omega
  have ps (e : ℕ) : E.pred (successor T e) = e := by
    have hs := spec e
    have hp := C.pred_lt _ (sr e)
    have hb := C.pred_bin _ (sr e)
    have he : e ≤ E.pred (successor T e) :=
      Nat.le_findGreatest (by omega) hs.2.symm
    by_contra hn
    exact immediate e _ (by omega) hp (hb.trans hs.2)
  constructor
  · intro e
    exact ⟨(spec e).1, (spec e).2, sr e, ps e, immediate e⟩
  · intro f hf
    change successor T (E.pred f) = f
    have hp := C.pred_lt f hf
    have hb := C.pred_bin f hf
    have hle : successor T (E.pred f) ≤ f :=
      Nat.find_min' (future_same_bin T (E.pred f)) ⟨hp, hb.symm⟩
    have hs := spec (E.pred f)
    by_contra hn
    exact C.pred_immediate f hf _ hs.1 (by omega) (hs.2.trans hb)

end D5.S3.Combinatorics.GreedyBrick.EventRealization

end

section

namespace D5.S3.Combinatorics.GreedyBrick.LiteralRestTrace

open SuccessorBand RestBlock EventRealization
open D5.S3.ArithSums.GreedyBrickCapacityTotality

theorem literal_trace_realization :
    ∃ T : RestTrace,
      (∀ e, T.bin (e + 1) = firstZeroBin (T.state e).capacity) ∧
      (∀ e, (T.state e).capacity.reverse = trajectory (T.state e).endpoint) ∧
      StrictMono (fun e => (T.state e).endpoint) ∧
      (∀ N, ∃ e, N ≤ (T.state e).endpoint) ∧
      (∀ e d, placeBricks (T.state e).endpoint (T.state e).capacity.reverse d =
        trajectory ((T.state e).endpoint + d)) ∧
      (∀ N, 1 ≤ N → ∃ e d, d < T.bin (e + 1) ∧
        N = (T.state e).endpoint + d ∧
        trajectory N = placeBricks (T.state e).endpoint (T.state e).capacity.reverse d) := by
  classical
  let initial : RestState := ⟨1, [1], by simp⟩
  let next (s : RestState) : RestState := (literal_rest_block s).choose
  have next_spec (s : RestState) :
      RestEventStep s (next s) (firstZeroBin s.capacity) ∧
      placeBricks s.endpoint s.capacity.reverse (firstZeroBin s.capacity) =
        (next s).capacity.reverse := (literal_rest_block s).choose_spec
  let state : ℕ → RestState := fun e => Nat.rec initial (fun _ s => next s) e
  have state_zero : state 0 = initial := rfl
  have state_succ (e : ℕ) : state (e + 1) = next (state e) := rfl
  let bin : ℕ → ℕ := fun e => match e with
    | 0 => 1
    | e + 1 => firstZeroBin (state e).capacity
  have block (e : ℕ) :
      RestEventStep (state e) (state (e + 1)) (bin (e + 1)) ∧
      placeBricks (state e).endpoint (state e).capacity.reverse (bin (e + 1)) =
        (state (e + 1)).capacity.reverse := by
    simpa only [state_succ, bin] using next_spec (state e)
  have run (d N : ℕ) : placeBricks N (trajectory N) d = trajectory (N + d) := by
    induction d generalizing N with
    | zero => simp [placeBricks]
    | succ d ih =>
      change placeBricks (N + 1) (trajectory (N + 1)) d = trajectory (N + (d + 1))
      simpa only [Nat.add_assoc, Nat.add_comm 1 d] using ih (N + 1)
  have coupling (e : ℕ) :
      (state e).capacity.reverse = trajectory (state e).endpoint := by
    induction e with
    | zero => simp [state_zero, initial, trajectory, step, transfer]
    | succ e ih =>
      have hb := (block e).2
      rw [ih, run] at hb
      rw [← hb, (block e).1.endpoint_eq]
  have clock : StrictMono (fun e => (state e).endpoint) :=
    strictMono_nat_of_lt_succ fun e => by
      rw [(block e).1.endpoint_eq]
      have := (block e).1.label_pos
      omega
  have cofinal (N : ℕ) : ∃ e, N ≤ (state e).endpoint :=
    ⟨N, clock.id_le N⟩
  have height_mono : Monotone (fun N => (trajectory N).length) :=
    monotone_nat_of_le_succ fun N => (reachable_invariants N).2.2.1
  have unbounded (h : ℕ) : ∃ e, h ≤ (state e).capacity.length := by
    obtain ⟨B, _, hB, _, _⟩ := birth_totality (h + 1) (by omega)
    obtain ⟨e, he⟩ := cofinal B
    have hm := height_mono he
    change (trajectory B).length ≤ (trajectory (state e).endpoint).length at hm
    rw [hB, ← coupling e, List.length_reverse] at hm
    exact ⟨e, by omega⟩
  let T : RestTrace := {
    state := state
    bin := bin
    step := fun e => (block e).1
    initial_endpoint := rfl
    initial_capacity := rfl
    initial_bin := rfl
    unbounded := unbounded }
  refine ⟨T, (fun _ => rfl), coupling, clock, cofinal, ?_, ?_⟩
  · intro e d
    change placeBricks (state e).endpoint (state e).capacity.reverse d = _
    rw [coupling e]
    exact run d (state e).endpoint
  · intro N hN
    have above : ∃ e, N < (state e).endpoint := by
      obtain ⟨e, he⟩ := cofinal (N + 1)
      exact ⟨e, by omega⟩
    let f := Nat.find above
    have hf : N < (state f).endpoint := Nat.find_spec above
    have hfpos : 0 < f := by
      by_contra hn
      have hz : f = 0 := by omega
      rw [hz, state_zero] at hf
      change N < 1 at hf
      omega
    let e := f - 1
    have hef : e + 1 = f := by dsimp [e]; omega
    have he : (state e).endpoint ≤ N := by
      have hm := Nat.find_min above (show e < f by dsimp [e]; omega)
      omega
    let d := N - (state e).endpoint
    have hd : d < bin (e + 1) := by
      rw [← hef, (block e).1.endpoint_eq] at hf
      dsimp [d]
      omega
    have hNd : N = (state e).endpoint + d := by dsimp [d]; omega
    refine ⟨e, d, hd, hNd, ?_⟩
    change trajectory N = placeBricks (state e).endpoint (state e).capacity.reverse d
    rw [coupling e, run, ← hNd]

end D5.S3.Combinatorics.GreedyBrick.LiteralRestTrace

end

section

namespace D5.S3.Combinatorics.GreedyBrick.OriginalIdentity
open SuccessorBand EventRealization RestBlock LiteralRestTrace
open D5.S3.ArithSums.GreedyBrickCapacityTotality

noncomputable def a (m : ℕ) : ℕ := if hm : 1 ≤ m then birth m hm else 0

theorem result (m : ℕ) (hm : 1 ≤ m) : a (a m) = a m * (a m + 3) / 2 - m := by
  have restPrefix (s : RestState) (d : ℕ) (hd : d < firstZeroBin s.capacity) :
      (placeBricks s.endpoint s.capacity.reverse d).length = s.capacity.length := by
    have pass (n : ℕ) (us ds : List ℕ)
        (hu : ∀ c ∈ us, c < n) (hf : (transfer n ds).2 = false) :
        transfer n (us ++ ds) = (us ++ (transfer n ds).1, false) := by
      induction us with
      | nil => apply Prod.ext <;> simp [hf]
      | cons c us ih =>
        have hc : ¬ n ≤ c := by have := hu c (by simp); omega
        have ht := ih (fun d hd => hu d (by simp [hd]))
        simp [transfer, hc, ht]
    have relay : ∀ (cs : List ℕ) (N a : ℕ) (lower : List ℕ) (d : ℕ),
        0 < a → (∀ c ∈ cs, c ≤ N) → d < firstZeroBin cs →
        (placeBricks N (cs.reverse ++ (N + a) :: lower) d).length =
          cs.length + 1 + lower.length := by
      intro cs
      induction cs with
      | nil =>
        intro N a lower d ha hb hd
        have : d = 0 := by simp [firstZeroBin] at hd; omega
        subst d
        simp [placeBricks, Nat.add_comm]
      | cons c cs ih =>
        intro N a lower d ha hb hd
        cases d with
        | zero => simp [placeBricks, Nat.add_comm, Nat.add_left_comm]
        | succ d =>
          have hc := hb c (by simp)
          have hz : c ≠ 0 := by
            intro hz
            simp [firstZeroBin, hz] at hd
          have hds : d < firstZeroBin cs := by simpa [firstZeroBin, hz] using hd
          have hn : ¬ N + 1 ≤ c := by omega
          have he : N + 1 ≤ N + a := by omega
          have hsub : N + a - (N + 1) = a - 1 := by omega
          have hbase : transfer (N + 1) (c :: (N + a) :: lower) =
              ((c + (N + 1)) :: (a - 1) :: lower, false) := by
            simp [transfer, hn, he, hsub]
          have hp := pass (N + 1) cs.reverse (c :: (N + a) :: lower)
            (by intro x hx; have := hb x (by simp only [List.mem_reverse] at hx; simp [hx]); omega)
            (by rw [hbase])
          have hs : step (N + 1) (cs.reverse ++ c :: (N + a) :: lower) =
              cs.reverse ++ (c + (N + 1)) :: (a - 1) :: lower := by
            unfold step
            rw [hp, hbase]
            simp
          have hi := ih (N + 1) c ((a - 1) :: lower) d (by omega)
            (by intro x hx; have := hb x (by simp [hx]); omega) hds
          simp only [placeBricks, List.reverse_cons, List.append_assoc,
            List.singleton_append, List.length_cons]
          rw [hs]
          simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hi
    cases hcs : s.capacity with
    | nil =>
      have : d = 0 := by simp [hcs, firstZeroBin] at hd; omega
      subst d
      simp [placeBricks]
    | cons c cs =>
      cases d with
      | zero => simp [placeBricks]
      | succ d =>
        have hb : ∀ x ∈ c :: cs, x ≤ s.endpoint := by simpa [hcs] using s.bounded
        have hc := hb c (by simp)
        have hz : c ≠ 0 := by intro hz; simp [hcs, firstZeroBin, hz] at hd
        have hds : d < firstZeroBin cs := by simpa [hcs, firstZeroBin, hz] using hd
        have hn : ¬ s.endpoint + 1 ≤ c := by omega
        have hbase : transfer (s.endpoint + 1) [c] =
            ([c + (s.endpoint + 1)], false) := by simp [transfer, hn]
        have hp := pass (s.endpoint + 1) cs.reverse [c]
          (by intro x hx; have := hb x (by simp only [List.mem_reverse] at hx; simp [hx]); omega)
          (by rw [hbase])
        have hs : step (s.endpoint + 1) (cs.reverse ++ [c]) =
            cs.reverse ++ [c + (s.endpoint + 1)] := by
          unfold step
          rw [hp, hbase]
          simp
        have hi := relay cs (s.endpoint + 1) c [] d (by omega)
          (by intro x hx; have := hb x (by simp [hx]); omega) hds
        simp only [placeBricks, List.reverse_cons, List.length_cons]
        rw [hs]
        simpa [Nat.add_comm] using hi
  have eventIdentity (T : RestTrace) (m : ℕ) (hm : 0 < m) :
      (events T).endpoint ((events T).birth ((events T).endpoint ((events T).birth m))) =
        (events T).endpoint ((events T).birth m) *
          ((events T).endpoint ((events T).birth m) + 3) / 2 - m := by
    classical
    let E := events T
    let b := fun h => E.endpoint (E.birth h)
    have L : EventLaws E := event_laws_realization T
    obtain ⟨S, I⟩ := successor_inverse_laws T
    have nmono : StrictMono E.endpoint := strictMono_nat_of_lt_succ fun t => by
      rw [L.endpoint_step]
      have := L.bin_pos (t + 1)
      omega
    have bm : ∀ h j, 0 < h → h < j → E.birth h < E.birth j := by
      intro h j hh hj
      apply (L.birth_cut j (by omega) _).mp
      rw [L.birth_height h hh]
      exact hj
    have bmono : ∀ h j, 0 < h → h ≤ j → b h ≤ b j := by
      intro h j hh hj
      rcases lt_or_eq_of_le hj with hj | rfl
      · exact (nmono (bm h j hh hj)).le
      · rfl
    have bp : ∀ h, 0 < h → 0 < b h := by
      intro h hh
      have init : E.endpoint 0 = 1 := T.initial_endpoint
      have hx := nmono.monotone (Nat.zero_le (E.birth h))
      dsimp [b]
      omega
    have cut (f : ℕ) (hf : E.Renewal f) :
        f < E.birth (b m) ↔ E.pred f < E.birth m := by
      have band := successor_band E L f hf
      change b (E.height (E.pred f)) ≤ E.height f ∧
        E.height f < b (E.height (E.pred f) + 1) at band
      have hp : 0 < E.height (E.pred f) :=
        lt_of_lt_of_le (L.bin_pos _) (L.bin_le_height _)
      rw [← L.birth_cut (b m) (bp m hm) f, ← L.birth_cut m hm (E.pred f)]
      constructor
      · intro h
        by_contra hn
        have hn' : m ≤ E.height (E.pred f) := by omega
        have hb := bmono m _ hm hn'
        omega
      · intro h
        have hb := bmono (E.height (E.pred f) + 1) m (by omega) (by omega)
        omega
    have sums (q : ℕ) : ∑ e ∈ Finset.range (q + 1), E.bin e = E.endpoint q := by
      induction q with
      | zero => simp [E, events, T.initial_endpoint, T.initial_bin]
      | succ q ih => rw [Finset.sum_range_succ, ih, L.endpoint_step]
    have before : ∑ e ∈ Finset.range (E.birth m), E.bin e + m = b m := by
      have h := sums (E.birth m)
      rw [Finset.sum_range_succ, L.birth_bin m hm] at h
      exact h
    let q := E.birth (b m)
    let renewals := (Finset.range (q + 1)).filter E.Renewal
    let births := (Finset.range (q + 1)).filter (fun f => ¬ E.Renewal f)
    have renewal_sum : ∑ f ∈ renewals, E.bin f =
        ∑ e ∈ Finset.range (E.birth m), E.bin e := by
      apply Finset.sum_bij (fun f _ => E.pred f)
      · intro f hf
        obtain ⟨hfr, hfn⟩ := Finset.mem_filter.mp hf
        have hfle : f ≤ q := by simpa using hfr
        have hne : f ≠ q := by
          intro heq
          subst f
          have hbin := L.birth_bin (b m) (bp m hm)
          exact hfn (by simp [q, hbin])
        exact Finset.mem_range.mpr ((cut f hfn).mp (by omega))
      · intro f hf g hg heq
        have hrf := (Finset.mem_filter.mp hf).2
        have hrg := (Finset.mem_filter.mp hg).2
        have hfI := I f hrf
        have hgI := I g hrg
        rw [heq] at hfI
        exact hfI.symm.trans hgI
      · intro e he
        have he' := Finset.mem_range.mp he
        have hs := S e
        have hc := (cut (successor T e) hs.2.2.1).mpr (by
          change (events T).pred (successor T e) < E.birth m
          rw [hs.2.2.2.1]
          exact he')
        refine ⟨successor T e, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs.2.2.1⟩,
          hs.2.2.2.1⟩
      · intro f hf
        exact (L.pred_bin f (Finset.mem_filter.mp hf).2).symm
    have birth_sum : ∑ f ∈ births, E.bin f =
        ∑ h ∈ Finset.range (b m), (h + 1) := by
      apply Finset.sum_bij (fun f _ => E.bin f - 1)
      · intro f hf
        obtain ⟨hfr, hfn⟩ := Finset.mem_filter.mp hf
        have hfle : f ≤ q := by simpa using hfr
        have hh := L.height_mono hfle
        have hq : E.height q = b m := L.birth_height _ (bp m hm)
        have hi := L.bin_le_height f
        have hip := L.bin_pos f
        apply Finset.mem_range.mpr
        omega
      · intro f hf g hg heq
        have hbf : f = E.birth (E.bin f) := by
          simpa [EventSequence.Renewal] using (Finset.mem_filter.mp hf).2
        have hbg : g = E.birth (E.bin g) := by
          simpa [EventSequence.Renewal] using (Finset.mem_filter.mp hg).2
        have hfp := L.bin_pos f
        have hgp := L.bin_pos g
        have hb : E.bin f = E.bin g := by omega
        exact hbf.trans ((congrArg E.birth hb).trans hbg.symm)
      · intro h hh
        have hh' := Finset.mem_range.mp hh
        have hc : E.birth (h + 1) ≤ q := by
          by_contra hn
          have hx := (L.birth_cut (h + 1) (by omega) q).mpr (by omega)
          rw [L.birth_height (b m) (bp m hm)] at hx
          omega
        have hi := L.birth_bin (h + 1) (by omega)
        refine ⟨E.birth (h + 1), ?_, ?_⟩
        · apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_range.mpr (by omega), by simp [EventSequence.Renewal, hi]⟩
        · rw [hi]
          omega
      · intro f hf
        have := L.bin_pos f
        omega
    have split := Finset.sum_filter_add_sum_filter_not (Finset.range (q + 1)) E.Renewal E.bin
    change (∑ f ∈ renewals, E.bin f) + (∑ f ∈ births, E.bin f) = _ at split
    rw [renewal_sum, birth_sum, sums] at split
    have triangle : (∑ h ∈ Finset.range (b m), (h + 1)) * 2 = b m * (b m + 1) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.mul_one]
      have hx := Finset.sum_range_id_mul_two (b m)
      have hb := bp m hm
      have hpred : b m - 1 + 1 = b m := by omega
      nlinarith
    have twice : E.endpoint q * 2 + m * 2 = b m * (b m + 3) := by
      nlinarith [before, split, triangle]
    have div : b m * (b m + 3) / 2 = E.endpoint q + m := by
      rw [show b m * (b m + 3) = (E.endpoint q + m) * 2 by nlinarith,
        Nat.mul_div_cancel _ (by decide : 0 < 2)]
    change E.endpoint q = b m * (b m + 3) / 2 - m
    omega
  classical
  obtain ⟨T, hbin, hcouple, hclock, _, hrun, hcover⟩ := literal_trace_realization
  let E := events T
  have L : EventLaws E := event_laws_realization T
  have align (r : ℕ) (hr : 1 ≤ r) : a r = E.endpoint (E.birth r) := by
    have spec : 0 < a r ∧ (trajectory (a r)).length = r ∧
        (∀ K < a r, (trajectory K).length < r) ∧
        a r ≤ if r = 1 then 1 else 2 * r * (r - 1) - 1 := by
      simpa only [a, dif_pos hr, birth] using Nat.find_spec (birth_totality r hr)
    have atbirth : (trajectory (E.endpoint (E.birth r))).length = r := by
      change (trajectory (T.state (E.birth r)).endpoint).length = r
      rw [← hcouple (E.birth r), List.length_reverse]
      exact L.birth_height r (by omega)
    have earlier (K : ℕ) (hK : K < E.endpoint (E.birth r)) :
        (trajectory K).length < r := by
      by_cases hzero : K = 0
      · subst K
        simp [trajectory]
        omega
      · obtain ⟨e, d, hd, hKd, hrunK⟩ := hcover K (by omega)
        have he : e < E.birth r := by
          by_contra hn
          have hx := hclock.monotone (show E.birth r ≤ e by omega)
          change E.endpoint (E.birth r) ≤ (T.state e).endpoint at hx
          omega
        have hp := restPrefix (T.state e) d (by simpa only [hbin e] using hd)
        rw [hrunK, hp]
        exact (L.birth_cut r (by omega) e).mpr he
    rcases lt_trichotomy (a r) (E.endpoint (E.birth r)) with hlt | heq | hgt
    · have hx := earlier (a r) hlt
      omega
    · exact heq
    · have hx := spec.2.2.1 _ hgt
      omega
  have ampos : 1 ≤ a m := by
    have spec := Nat.find_spec (birth_totality m hm)
    have : 0 < a m := by simpa only [a, dif_pos hm, birth] using spec.1
    omega
  calc
    a (a m) = E.endpoint (E.birth (a m)) := align (a m) ampos
    _ = a m * (a m + 3) / 2 - m := by
      rw [align m hm]
      exact eventIdentity T m (by omega)

end D5.S3.Combinatorics.GreedyBrick.OriginalIdentity

end

namespace OMA.P_oeis_a395531

open D5.S3.ArithSums.GreedyBrickCapacityTotality

theorem place_eq (n : ℕ) : ∀ (t : List ℕ) (x : ℕ),
    OMA.S_oeis_a395531.place n (x :: t) = extendRow n (x :: t)
  | [], x => by simp [OMA.S_oeis_a395531.place, extendRow]
  | y :: t, x => by
      simp only [OMA.S_oeis_a395531.place, extendRow]
      rw [place_eq n t y]

theorem widths_length : ∀ l : List ℕ, (widths l).length = l.length
  | [] => rfl
  | c :: cs => by simp [widths, widths_length cs]

theorem wall_eq : ∀ N, OMA.S_oeis_a395531.wall N = widths (trajectory N)
  | 0 => by simp [OMA.S_oeis_a395531.wall, trajectory, widths]
  | N + 1 => by
      rw [trajectory, row_transition_correspondence (N + 1) _ (Nat.succ_pos N), ← wall_eq N]
      rw [OMA.S_oeis_a395531.wall]
      rcases hw : OMA.S_oeis_a395531.wall N with _ | ⟨x, t⟩
      · simp [sourceRowStep]
      · simp only [sourceRowStep]
        split_ifs <;> simp [place_eq]

theorem len_eq (N : ℕ) : (OMA.S_oeis_a395531.wall N).length = (trajectory N).length := by
  rw [wall_eq, widths_length]

theorem a_eq (m : ℕ) (hm : 1 ≤ m) :
    OMA.S_oeis_a395531.a m = D5.S3.Combinatorics.GreedyBrick.OriginalIdentity.a m := by
  rw [D5.S3.Combinatorics.GreedyBrick.OriginalIdentity.a, dif_pos hm, birth]
  have hs := Nat.find_spec (birth_totality m hm)
  have hmem : Nat.find (birth_totality m hm) ∈
      {n : ℕ | (OMA.S_oeis_a395531.wall n).length = m} := by
    show (OMA.S_oeis_a395531.wall _).length = m
    rw [len_eq]
    exact hs.2.1
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨_, hmem⟩
    intro K hK
    by_contra hlt
    push_neg at hlt
    have h1 := hs.2.2.1 K hlt
    change (OMA.S_oeis_a395531.wall K).length = m at hK
    rw [len_eq] at hK
    omega

theorem a_pos (m : ℕ) (hm : 1 ≤ m) :
    1 ≤ D5.S3.Combinatorics.GreedyBrick.OriginalIdentity.a m := by
  rw [D5.S3.Combinatorics.GreedyBrick.OriginalIdentity.a, dif_pos hm, birth]
  exact (Nat.find_spec (birth_totality m hm)).1

end OMA.P_oeis_a395531

theorem OMA.solution : type_of% @OMA.S_oeis_a395531.main := by
  intro m hm
  have ham := OMA.P_oeis_a395531.a_pos m hm
  rw [OMA.P_oeis_a395531.a_eq m hm,
    OMA.P_oeis_a395531.a_eq _ ham]
  have hr := D5.S3.Combinatorics.GreedyBrick.OriginalIdentity.result m hm
  set k := D5.S3.Combinatorics.GreedyBrick.OriginalIdentity.a m with hk
  have hpos := OMA.P_oeis_a395531.a_pos k ham
  have hev : 2 ∣ k * (k + 3) := by
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨r * (k + 3), by rw [hr]; ring⟩
    · exact ⟨k * (r + 2), by rw [hr]; ring⟩
  obtain ⟨q, hq⟩ := hev
  have hdiv : k * (k + 3) / 2 = q := by
    rw [hq]
    exact Nat.mul_div_cancel_left q (by norm_num)
  rw [hdiv] at hr
  have hle : m ≤ q := by omega
  rw [hr, Nat.cast_sub hle]
  have hq' : (k : ℚ) * (k + 3) = 2 * q := by exact_mod_cast hq
  linarith
