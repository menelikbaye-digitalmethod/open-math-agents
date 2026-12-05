import FormalConjectures.Paper.CatchUpConjecture

/-!
Reduction CatchUp.value_of_even_mul_succ_self_div_two.R3 of The Catch-Up game and conjecture
Each H becomes its own step once this file is accepted. Proving both of them closes the problem.

Single-opening reduction. For N at least 6, if the second player cannot win after the first
player opens with the top card N, the game on 1..N is a draw: the first player then draws by
opening N, and an exchange lemma plus a top-third non-loss argument (both proved below) show
that no opening wins for the first player. The total N (N + 1) / 2 is even exactly when
N % 4 is 0 or 3, which gives the two hypotheses below for N at least 11.
The remaining eligible N (0, 3, 4, 7, 8) are checked by the Lean kernel with plain decide,
through a computable evaluator (an explicit Nat.rec term) proved equal to CatchUp.valueAux.

Evidence (exhaustive computation, not part of this proof): H1 and H2 hold for every N in their
range up to N = 24. Note that SO(7) is false (opening 7 loses on I_7), which is why N = 7 is a
kernel-checked base case and the hypotheses start at N = 11.
-/

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R3

open CatchUp

/-- For every `N ≥ 11` with `N % 4 = 3`: after P1 opens with the top card `N`, P2 (to move,
behind by `N`, on `{1, …, N - 1}`) cannot win. -/
def H1 : Prop :=
  ∀ N : ℕ, 11 ≤ N → N % 4 = 3 →
    CatchUp.valueAux (Finset.Icc 1 (N - 1)) 0 N false ≠ CatchUp.Outcome.win

/-- For every `N ≥ 12` with `N % 4 = 0`: after P1 opens with the top card `N`, P2 (to move,
behind by `N`, on `{1, …, N - 1}`) cannot win. -/
def H2 : Prop :=
  ∀ N : ℕ, 12 ≤ N → N % 4 = 0 →
    CatchUp.valueAux (Finset.Icc 1 (N - 1)) 0 N false ≠ CatchUp.Outcome.win

/- ## Exchange lemma (copied from `TwoOpenings.lean`) -/

namespace Exchange

/-- Translation invariance of `valueAux`: adding the same offset `k` to both scores
leaves the game outcome unchanged. -/
lemma valueAux_add_right (S : Finset ℕ) :
    ∀ (s_me s_opp k : ℕ) (isFirst : Bool),
      valueAux S (s_me + k) (s_opp + k) isFirst = valueAux S s_me s_opp isFirst := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro s_me s_opp k isFirst
    rw [valueAux, valueAux]
    by_cases hE : S = ∅
    · simp [hE]
    · simp only [hE, ↓reduceIte]
      have hsum : (s_me + k + S.sum (fun x => x) < s_opp + k) ↔
          (s_me + S.sum (fun x => x) < s_opp) := by omega
      by_cases hlt : s_me + S.sum (fun x => x) < s_opp
      · have hlt' : s_me + k + S.sum (fun x => x) < s_opp + k := hsum.mpr hlt
        simp [hlt, hlt']
      · have hlt' : ¬ (s_me + k + S.sum (fun x => x) < s_opp + k) := by omega
        simp only [hlt, hlt', ↓reduceIte]
        congr 1
        apply List.map_congr_left
        intro x _
        have hlt_card : S.erase x.1 ⊂ S := Finset.erase_ssubset x.2
        cases isFirst with
        | true =>
          simp only [↓reduceIte]
          have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
          rw [hme, ih (S.erase x.1) hlt_card s_opp (s_me + x.1) k false]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hge : (s_me + k + x.1 ≥ s_opp + k) ↔ (s_me + x.1 ≥ s_opp) := by omega
          by_cases hc : s_me + x.1 ≥ s_opp
          · have hc' : s_me + k + x.1 ≥ s_opp + k := hge.mpr hc
            simp only [hc, hc', ↓reduceIte]
            have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
            rw [hme, ih (S.erase x.1) hlt_card s_opp (s_me + x.1) k false]
          · have hc' : ¬ (s_me + k + x.1 ≥ s_opp + k) := by omega
            simp only [hc, hc', ↓reduceIte]
            have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
            rw [hme, ih (S.erase x.1) hlt_card (s_me + x.1) s_opp k false]


lemma outcomeLe_refl (o : Outcome) : (fun a b : Outcome => (a = .win → b = .win) ∧ (a = .draw → b ≠ .loss)) o o := by
  cases o <;> trivial

lemma outcomeLe_trans {a b c : Outcome} (h1 : (fun a b : Outcome => (a = .win → b = .win) ∧ (a = .draw → b ≠ .loss)) a b) (h2 : (fun a b : Outcome => (a = .win → b = .win) ∧ (a = .draw → b ≠ .loss)) b c) :
    (fun a b : Outcome => (a = .win → b = .win) ∧ (a = .draw → b ≠ .loss)) a c := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma best_ge_mem_aux (os : List Outcome) :
    ∀ acc : Outcome,
      (fun a b : Outcome => (a = .win → b = .win) ∧ (a = .draw → b ≠ .loss)) acc (os.foldl (fun
        | .win,  _     => .win
        | _,     .win  => .win
        | .draw, _     => .draw
        | _,     .draw => .draw
        | _,     _     => .loss) acc) ∧
      ∀ o ∈ os, (fun a b : Outcome => (a = .win → b = .win) ∧ (a = .draw → b ≠ .loss)) o (os.foldl (fun
        | .win,  _     => .win
        | _,     .win  => .win
        | .draw, _     => .draw
        | _,     .draw => .draw
        | _,     _     => .loss) acc) := by
  induction os with
  | nil =>
    intro acc
    exact ⟨outcomeLe_refl acc, by simp⟩
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons]
    let step := match acc, x with
      | .win,  _     => Outcome.win
      | _,     .win  => Outcome.win
      | .draw, _     => Outcome.draw
      | _,     .draw => Outcome.draw
      | _,     _     => Outcome.loss
    have hih := ih step
    have hacc : (fun a b : Outcome => (a = .win → b = .win) ∧ (a = .draw → b ≠ .loss)) acc step := by cases acc <;> cases x <;> trivial
    have hx : (fun a b : Outcome => (a = .win → b = .win) ∧ (a = .draw → b ≠ .loss)) x step := by cases acc <;> cases x <;> trivial
    refine ⟨outcomeLe_trans hacc hih.1, ?_⟩
    intro o ho
    simp only [List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact outcomeLe_trans hx hih.1
    · exact hih.2 o ho

lemma best_ge_mem {os : List Outcome} {o : Outcome} (ho : o ∈ os) :
    (fun a b : Outcome => (a = .win → b = .win) ∧ (a = .draw → b ≠ .loss)) o (Outcome.best os) :=
  (best_ge_mem_aux os .loss).2 o ho

lemma best_ne_win_aux (os : List Outcome) : ∀ acc : Outcome, acc ≠ .win →
    (∀ o ∈ os, o ≠ .win) →
    os.foldl (fun
      | .win,  _     => .win
      | _,     .win  => .win
      | .draw, _     => .draw
      | _,     .draw => .draw
      | _,     _     => .loss) acc ≠ .win := by
  induction os with
  | nil => intro acc h _; simpa using h
  | cons o os ih =>
    intro acc hacc hall
    simp only [List.foldl_cons]
    apply ih
    · have := hall o (by simp)
      cases acc <;> cases o <;> simp_all
    · intro o' ho'; exact hall o' (by simp [ho'])

lemma best_ne_win {os : List Outcome} (h : ∀ o ∈ os, o ≠ .win) : Outcome.best os ≠ .win :=
  best_ne_win_aux os .loss (by decide) h

/-- Picking any available move `x ∈ S` at `isFirst = false` gives a lower bound on `valueAux`. -/
lemma valueAux_ge_move {S : Finset ℕ} {s_me s_opp x : ℕ} (hx : x ∈ S) :
    (fun a b : Outcome => (a = .win → b = .win) ∧ (a = .draw → b ≠ .loss))
      (if s_me + x ≥ s_opp then (valueAux (S.erase x) s_opp (s_me + x) false).neg
       else valueAux (S.erase x) (s_me + x) s_opp false)
      (valueAux S s_me s_opp false) := by
  have hne : S ≠ ∅ := Finset.ne_empty_of_mem hx
  conv_rhs => rw [valueAux]
  simp only [hne, ↓reduceIte]
  by_cases hlt : s_me + S.sum (fun y => y) < s_opp
  · -- Even taking all of `S` cannot catch up, so `s_me + x < s_opp` and `valueAux (S.erase x) ... = .loss`.
    have hx_le : x ≤ S.sum (fun y => y) :=
      Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
    have hnx : ¬ (s_me + x ≥ s_opp) := by omega
    simp only [hlt, ↓reduceIte, hnx]
    have hsum_er : (S.erase x).sum (fun y => y) + x = S.sum (fun y => y) :=
      Finset.sum_erase_add S (fun y => y) hx
    rw [valueAux]
    by_cases he : S.erase x = ∅
    · have hlt2 : s_me + x < s_opp := by omega
      have hng : ¬ (s_me + x > s_opp) := by omega
      simp [he, hng, hlt2]
    · have hlt2 : s_me + x + (S.erase x).sum (fun y => y) < s_opp := by omega
      simp [he, hlt2]
  · simp only [hlt, ↓reduceIte]
    apply best_ge_mem
    rw [List.mem_map]
    refine ⟨⟨x, hx⟩, by simp, ?_⟩
    simp

/-- **Exchange Lemma (von Stengel for Catch-Up Outcomes):**
For any `S` and `a < b` in `S`, P2's outcomes after P1 opens `a` vs `b` satisfy
`valueAux (S.erase a) 0 a false ≥ o.neg` and `valueAux (S.erase b) 0 b false ≥ o`,
where `o = valueAux ((S.erase a).erase b) 0 (b - a) false`.
In particular, one cannot be `.loss` while the other is `≠ .win`. -/
lemma opening_exchange_lt {S : Finset ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
    ¬ (valueAux (S.erase a) 0 a false = .loss ∧ valueAux (S.erase b) 0 b false ≠ .win) ∧
    ¬ (valueAux (S.erase b) 0 b false = .loss ∧ valueAux (S.erase a) 0 a false ≠ .win) := by
  have hb_in : b ∈ S.erase a := Finset.mem_erase.mpr ⟨by omega, hb⟩
  have ha_in : a ∈ S.erase b := Finset.mem_erase.mpr ⟨by omega, ha⟩
  have hcomm : (S.erase a).erase b = (S.erase b).erase a := Finset.erase_right_comm
  -- Move 1: after P1 opens a, P2 replies b > a (passes turn to P1 with score diff b - a).
  have h1 := valueAux_ge_move (S := S.erase a) (s_me := 0) (s_opp := a) (x := b) hb_in
  have hge : b ≥ a := by omega
  simp only [Nat.zero_add, hge, ↓reduceIte] at h1
  -- Move 2: after P1 opens b, P2 replies a < b (keeps turn with score diff b - a).
  have h2 := valueAux_ge_move (S := S.erase b) (s_me := 0) (s_opp := b) (x := a) ha_in
  have hlt : ¬ (a ≥ b) := by omega
  simp only [Nat.zero_add, hlt, ↓reduceIte] at h2
  -- Shift both down by `a` using translation invariance!
  have hshift : valueAux ((S.erase a).erase b) a b false =
      valueAux ((S.erase a).erase b) 0 (b - a) false := by
    have := valueAux_add_right ((S.erase a).erase b) 0 (b - a) a false
    have hba : b - a + a = b := Nat.sub_add_cancel (by omega)
    simpa [Nat.zero_add, hba] using this
  rw [hshift] at h1
  rw [← hcomm, hshift] at h2
  generalize valueAux ((S.erase a).erase b) 0 (b - a) false = o at h1 h2
  cases o <;> cases hA : valueAux (S.erase a) 0 a false <;>
    cases hB : valueAux (S.erase b) 0 b false <;>
    simp_all [Outcome.neg]

lemma opening_exchange {S : Finset ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hb_nw : valueAux (S.erase b) 0 b false ≠ .win) :
    valueAux (S.erase a) 0 a false ≠ .loss := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · intro hloss
    exact (opening_exchange_lt ha hb hlt).1 ⟨hloss, hb_nw⟩
  · intro hloss
    exact (opening_exchange_lt hb ha hgt).2 ⟨hloss, hb_nw⟩

end Exchange

/- ## Top-third opening exclusion (copied from `TopThirdExclusion.lean`) -/

namespace TopThird

/- ### Self-contained helper lemmas on `valueAux` and `Outcome.best` -/

lemma valueAux_add_right (S : Finset ℕ) :
    ∀ (s_me s_opp k : ℕ) (isFirst : Bool),
      valueAux S (s_me + k) (s_opp + k) isFirst = valueAux S s_me s_opp isFirst := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro s_me s_opp k isFirst
    rw [valueAux, valueAux]
    by_cases hE : S = ∅
    · simp [hE]
    · simp only [hE, ↓reduceIte]
      have hsum : (s_me + k + S.sum (fun x => x) < s_opp + k) ↔
          (s_me + S.sum (fun x => x) < s_opp) := by omega
      by_cases hlt : s_me + S.sum (fun x => x) < s_opp
      · have hlt' : s_me + k + S.sum (fun x => x) < s_opp + k := hsum.mpr hlt
        simp [hlt, hlt']
      · have hlt' : ¬ (s_me + k + S.sum (fun x => x) < s_opp + k) := by omega
        simp only [hlt, hlt', ↓reduceIte]
        congr 1
        apply List.map_congr_left
        intro x _
        have hlt_card : S.erase x.1 ⊂ S := Finset.erase_ssubset x.2
        cases isFirst with
        | true =>
          simp only [↓reduceIte]
          have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
          rw [hme, ih (S.erase x.1) hlt_card s_opp (s_me + x.1) k false]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hge : (s_me + k + x.1 ≥ s_opp + k) ↔ (s_me + x.1 ≥ s_opp) := by omega
          by_cases hc : s_me + x.1 ≥ s_opp
          · have hc' : s_me + k + x.1 ≥ s_opp + k := hge.mpr hc
            simp only [hc, hc', ↓reduceIte]
            have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
            rw [hme, ih (S.erase x.1) hlt_card s_opp (s_me + x.1) k false]
          · have hc' : ¬ (s_me + k + x.1 ≥ s_opp + k) := by omega
            simp only [hc, hc', ↓reduceIte]
            have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
            rw [hme, ih (S.erase x.1) hlt_card (s_me + x.1) s_opp k false]

lemma valueAux_shift_sub (S : Finset ℕ) (s_me s_opp : ℕ) (h : s_me ≤ s_opp)
    (isFirst : Bool) :
    valueAux S s_me s_opp isFirst = valueAux S 0 (s_opp - s_me) isFirst := by
  have h1 : s_me = 0 + s_me := by omega
  have h2 : s_opp = (s_opp - s_me) + s_me := by omega
  conv_lhs => rw [h1, h2]
  exact valueAux_add_right S 0 (s_opp - s_me) s_me isFirst

lemma foldl_eq_win_of_spec {f : Outcome → Outcome → Outcome}
    (hf : ∀ a b, f a b = .win ↔ a = .win ∨ b = .win) (os : List Outcome) (acc : Outcome) :
    os.foldl f acc = .win ↔ (acc = .win ∨ .win ∈ os) := by
  induction os generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, ih, hf]
    tauto

lemma best_eq_win_iff (os : List Outcome) :
    Outcome.best os = .win ↔ .win ∈ os := by
  unfold Outcome.best
  rw [foldl_eq_win_of_spec (by intro a b; cases a <;> cases b <;> simp)]
  simp

lemma foldl_eq_loss_of_spec {f : Outcome → Outcome → Outcome}
    (hf : ∀ a b, f a b = .loss ↔ a = .loss ∧ b = .loss) (os : List Outcome) (acc : Outcome) :
    os.foldl f acc = .loss ↔ (acc = .loss ∧ ∀ o ∈ os, o = .loss) := by
  induction os generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, ih, hf]
    tauto

lemma best_eq_loss_iff (os : List Outcome) :
    Outcome.best os = .loss ↔ ∀ o ∈ os, o = .loss := by
  unfold Outcome.best
  rw [foldl_eq_loss_of_spec (by intro a b; cases a <;> cases b <;> simp)]
  simp

lemma neg_eq_loss_iff {o : Outcome} : o.neg = .loss ↔ o = .win := by
  cases o <;> simp [Outcome.neg]

lemma neg_eq_win_iff {o : Outcome} : o.neg = .win ↔ o = .loss := by
  cases o <;> simp [Outcome.neg]

/- ### Move primitives (state value `valueAux S 0 d false`) -/

lemma sum_id_eq (S : Finset ℕ) : S.sum (fun x => x) = S.sum id := rfl

lemma loss_underpick {S : Finset ℕ} {d x : ℕ}
    (hL : valueAux S 0 d false = .loss) (hx : x ∈ S) (hlt : x < d) :
    valueAux (S.erase x) 0 (d - x) false = .loss := by
  rw [valueAux] at hL
  have hne : S ≠ ∅ := Finset.ne_empty_of_mem hx
  simp only [hne, ↓reduceIte] at hL
  by_cases hsum : 0 + S.sum (fun y => y) < d
  · rw [valueAux]
    by_cases hE : S.erase x = ∅
    · simp only [hE, ↓reduceIte]
      have hgt : d - x > 0 := by omega
      simp [hgt]
    · simp only [hE, ↓reduceIte]
      have hsum' : 0 + (S.erase x).sum (fun y => y) < d - x := by
        have hadd := Finset.add_sum_erase S (fun y => y) hx
        omega
      simp only [hsum', ↓reduceIte]
  · simp only [hsum, ↓reduceIte] at hL
    rw [best_eq_loss_iff] at hL
    have hmem : (⟨x, hx⟩ : {y // y ∈ S}) ∈ S.attach.toList := by simp
    have hout := hL _ (List.mem_map_of_mem hmem)
    simp only [Bool.false_eq_true, ↓reduceIte] at hout
    have hnotge : ¬ (0 + x ≥ d) := by omega
    simp only [hnotge, ↓reduceIte] at hout
    rw [valueAux_shift_sub (S.erase x) (0 + x) d (by omega) false] at hout
    simpa using hout

lemma loss_underpick_set {S U : Finset ℕ} {d : ℕ}
    (hL : valueAux S 0 d false = .loss) (hsub : U ⊆ S) (hlt : U.sum id < d) :
    valueAux (S \ U) 0 (d - U.sum id) false = .loss := by
  induction U using Finset.induction_on generalizing S d with
  | empty =>
    simpa using hL
  | @insert x U' hxU' ih =>
    have hxS : x ∈ S := hsub (Finset.mem_insert_self x U')
    have hsum_ins : (insert x U').sum id = x + U'.sum id := Finset.sum_insert hxU'
    have hxlt : x < d := by omega
    have hL1 : valueAux (S.erase x) 0 (d - x) false = .loss := loss_underpick hL hxS hxlt
    have hsub' : U' ⊆ S.erase x := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun h => hxU' (h ▸ hy), hsub (Finset.mem_insert_of_mem hy)⟩
    have hlt' : U'.sum id < d - x := by omega
    have hL2 := ih hL1 hsub' hlt'
    have hset : (S.erase x) \ U' = S \ insert x U' := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      tauto
    have hdiff : d - x - U'.sum id = d - (insert x U').sum id := by omega
    rw [hset, hdiff] at hL2
    exact hL2

lemma loss_catch_pick {S : Finset ℕ} {d x : ℕ}
    (hL : valueAux S 0 d false = .loss) (hx : x ∈ S) (hge : d ≤ x) :
    valueAux (S.erase x) 0 (x - d) false = .win := by
  rw [valueAux] at hL
  have hne : S ≠ ∅ := Finset.ne_empty_of_mem hx
  have hnotlt : ¬ (0 + S.sum (fun y => y) < d) := by
    have hle : x ≤ S.sum (fun y => y) :=
      Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
    omega
  simp only [hne, ↓reduceIte, hnotlt] at hL
  rw [best_eq_loss_iff] at hL
  have hmem : (⟨x, hx⟩ : {y // y ∈ S}) ∈ S.attach.toList := by simp
  have hout := hL _ (List.mem_map_of_mem hmem)
  simp only [Bool.false_eq_true, ↓reduceIte] at hout
  have hge' : 0 + x ≥ d := by omega
  simp only [hge', ↓reduceIte, neg_eq_loss_iff] at hout
  rw [valueAux_shift_sub (S.erase x) d (0 + x) (by omega) false] at hout
  simpa using hout

lemma win_of_catch_pick_loss {S : Finset ℕ} {d x : ℕ}
    (hx : x ∈ S) (hge : d ≤ x) (hL : valueAux (S.erase x) 0 (x - d) false = .loss) :
    valueAux S 0 d false = .win := by
  rw [valueAux]
  have hne : S ≠ ∅ := Finset.ne_empty_of_mem hx
  have hnotlt : ¬ (0 + S.sum (fun y => y) < d) := by
    have hle : x ≤ S.sum (fun y => y) :=
      Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
    omega
  simp only [hne, ↓reduceIte, hnotlt]
  rw [best_eq_win_iff]
  apply List.mem_map.mpr
  refine ⟨⟨x, hx⟩, by simp, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hge' : 0 + x ≥ d := by omega
  simp only [hge', ↓reduceIte, neg_eq_win_iff]
  rw [valueAux_shift_sub (S.erase x) d (0 + x) (by omega) false]
  simpa using hL

lemma loss_completed_turn {S A : Finset ℕ} {d z : ℕ}
    (hL : valueAux S 0 d false = .loss) (hsub : A ⊆ S) (hz : z ∈ A)
    (hge : d ≤ A.sum id) (hlt : (A.erase z).sum id < d) :
    valueAux (S \ A) 0 (A.sum id - d) false = .win := by
  have hPsub : A.erase z ⊆ S := Finset.Subset.trans (Finset.erase_subset z A) hsub
  have hL1 : valueAux (S \ A.erase z) 0 (d - (A.erase z).sum id) false = .loss :=
    loss_underpick_set hL hPsub hlt
  have hzmem : z ∈ S \ A.erase z :=
    Finset.mem_sdiff.mpr ⟨hsub hz, Finset.notMem_erase z A⟩
  have hsumA : z + (A.erase z).sum id = A.sum id := Finset.add_sum_erase A id hz
  have hzge : d - (A.erase z).sum id ≤ z := by omega
  have hW := loss_catch_pick hL1 hzmem hzge
  have hset : (S \ A.erase z).erase z = S \ A := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_sdiff]
    by_cases hyz : y = z
    · subst hyz; simp [hz]
    · simp [hyz]
  have hdiff : z - (d - (A.erase z).sum id) = A.sum id - d := by omega
  rw [hset, hdiff] at hW
  exact hW

lemma exists_winning_turn_of_win (S : Finset ℕ) :
    ∀ {d : ℕ}, 0 < d → valueAux S 0 d false = .win →
      ∃ Y ⊆ S, ∃ z ∈ Y, d ≤ Y.sum id ∧ (Y.erase z).sum id < d ∧
        valueAux (S \ Y) 0 (Y.sum id - d) false = .loss := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro d hd hW
    rw [valueAux] at hW
    by_cases hE : S = ∅
    · simp only [hE, ↓reduceIte] at hW
      have hgt : d > 0 := hd
      simp [hgt] at hW
    · simp only [hE, ↓reduceIte] at hW
      by_cases hsum : 0 + S.sum (fun y => y) < d
      · simp only [hsum, ↓reduceIte] at hW
        exact Outcome.noConfusion hW
      · simp only [hsum, ↓reduceIte] at hW
        rw [best_eq_win_iff] at hW
        rcases List.mem_map.mp hW with ⟨⟨x, hx⟩, _, hout⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hout
        by_cases hge : 0 + x ≥ d
        · simp only [hge, ↓reduceIte, neg_eq_win_iff] at hout
          rw [valueAux_shift_sub (S.erase x) d (0 + x) (by omega) false] at hout
          refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, x, Finset.mem_singleton_self x,
            by simpa using hge, by simp [hd], ?_⟩
          have hset : S \ {x} = S.erase x := Finset.sdiff_singleton_eq_erase x S
          rw [hset]
          simpa using hout
        · simp only [hge, ↓reduceIte] at hout
          rw [valueAux_shift_sub (S.erase x) (0 + x) d (by omega) false] at hout
          have hlt : x < d := by omega
          have hW' : valueAux (S.erase x) 0 (d - x) false = .win := by simpa using hout
          rcases ih (S.erase x) (Finset.erase_ssubset hx) (by omega) hW' with
            ⟨Y', hY'sub, z, hzY', hY'ge, hY'lt, hY'L⟩
          have hxY' : x ∉ Y' := fun h => (Finset.mem_erase.mp (hY'sub h)).1 rfl
          have hxz : x ≠ z := fun h => hxY' (h ▸ hzY')
          refine ⟨insert x Y', Finset.insert_subset hx (Finset.Subset.trans hY'sub (Finset.erase_subset x S)),
            z, Finset.mem_insert_of_mem hzY', ?_, ?_, ?_⟩
          · have hsum_ins : (insert x Y').sum id = x + Y'.sum id := Finset.sum_insert hxY'
            omega
          · have herase : (insert x Y').erase z = insert x (Y'.erase z) :=
              Finset.erase_insert_of_ne hxz
            have hsum_er : ((insert x Y').erase z).sum id = x + (Y'.erase z).sum id := by
              rw [herase, Finset.sum_insert (fun h => hxY' (Finset.mem_of_mem_erase h))]; rfl
            omega
          · have hset : S \ insert x Y' = (S.erase x) \ Y' := by
              ext y
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
              tauto
            have hsum_ins : (insert x Y').sum id = x + Y'.sum id := Finset.sum_insert hxY'
            have hdiff : (insert x Y').sum id - d = Y'.sum id - (d - x) := by omega
            rw [hset, hdiff]
            exact hY'L

lemma exists_winning_opening_of_zero_win {S : Finset ℕ} (hW : valueAux S 0 0 false = .win) :
    ∃ w ∈ S, valueAux (S.erase w) 0 w false = .loss := by
  rw [valueAux] at hW
  by_cases hE : S = ∅
  · simp [hE] at hW
  · simp only [hE, ↓reduceIte] at hW
    have hnotlt : ¬ (0 + S.sum (fun y => y) < 0) := by omega
    simp only [hnotlt, ↓reduceIte] at hW
    rw [best_eq_win_iff] at hW
    rcases List.mem_map.mp hW with ⟨⟨w, hw⟩, _, hout⟩
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ge_iff_le, Nat.zero_le,
      neg_eq_win_iff] at hout
    exact ⟨w, hw, hout⟩

lemma exact_sum_gt {S : Finset ℕ} {b w : ℕ}
    (hb : b ∈ S) (hLb : valueAux S 0 b false = .loss)
    (hw : w ∈ S.erase b) (hLw : valueAux ((S.erase b).erase w) 0 w false = .loss) :
    b < w := by
  by_contra hle
  have hne : w ≠ b := (Finset.mem_erase.mp hw).1
  have hwlt : w < b := by omega
  have hwS : w ∈ S := Finset.mem_of_mem_erase hw
  have hL1 : valueAux (S.erase w) 0 (b - w) false = .loss := loss_underpick hLb hwS hwlt
  have hb' : b ∈ S.erase w := Finset.mem_erase.mpr ⟨hne.symm, hb⟩
  have hW : valueAux ((S.erase w).erase b) 0 (b - (b - w)) false = .win :=
    loss_catch_pick hL1 hb' (by omega)
  have hcomm : (S.erase w).erase b = (S.erase b).erase w := Finset.erase_right_comm
  have hdiff : b - (b - w) = w := by omega
  rw [hcomm, hdiff] at hW
  rw [hLw] at hW
  exact Outcome.noConfusion hW

/- ### Gap-Coupling Lemma -/

/-- **Gap-Coupling Lemma.**
Suppose `b ∈ S`, `V(S, b) = .loss`, `w ∈ S.erase b`, `b < w`, `V((S.erase b).erase w, w) = .loss`,
and `c := w - b < b`. If `C := (S.erase b).erase w` contains a block `A ⊆ C` with `A.sum id = b`
and every `x ∈ A` strictly greater than `c`, then there exist `z ∈ C` with `b < z < w` and
`U ⊆ C.erase z` with `U.sum id = w - z < c`. -/
theorem gap_coupling {S A : Finset ℕ} {b w : ℕ}
    (hb : b ∈ S) (hLb : valueAux S 0 b false = .loss)
    (hw : w ∈ S.erase b) (hbw : b < w)
    (hLw : valueAux ((S.erase b).erase w) 0 w false = .loss)
    (hcb : w - b < b)
    (hAsub : A ⊆ (S.erase b).erase w) (hAsum : A.sum id = b)
    (hAgt : ∀ x ∈ A, w - b < x) :
    ∃ z ∈ (S.erase b).erase w, b < z ∧ z < w ∧
      ∃ U ⊆ ((S.erase b).erase w).erase z, U.sum id = w - z ∧ U.sum id < w - b := by
  set C : Finset ℕ := (S.erase b).erase w
  set c : ℕ := w - b
  have hc_pos : 0 < c := by omega
  have hwS : w ∈ S := Finset.mem_of_mem_erase hw
  have hne_wb : w ≠ b := (Finset.mem_erase.mp hw).1
  have hbC : b ∉ C := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
  have hSw : S.erase w = insert b C := by
    ext x
    simp only [C, Finset.mem_erase, Finset.mem_insert]
    by_cases hxb : x = b
    · subst hxb; simp [hne_wb.symm, hb]
    · simp [hxb]
  have hWc : valueAux (insert b C) 0 c false = .win := by
    have h1 := loss_catch_pick hLb hwS (by omega)
    rw [hSw] at h1
    exact h1
  rcases exists_winning_turn_of_win (insert b C) hc_pos hWc with
    ⟨Y, hYsub, z, hzY, hYge, hYlt, hYL⟩
  by_cases hbY : b ∈ Y
  · -- Case 2: `b ∈ Y`. Since `b > c`, `b` must be the final pick `z`.
    have hbz : b = z := by
      by_contra hne
      have hb_er : b ∈ Y.erase z := Finset.mem_erase.mpr ⟨hne, hbY⟩
      have hble : b ≤ (Y.erase z).sum id :=
        Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hb_er
      omega
    subst hbz
    set P : Finset ℕ := Y.erase b
    have hPsub : P ⊆ C := by
      intro x hx
      have hne : x ≠ b := (Finset.mem_erase.mp hx).1
      have hmem := hYsub (Finset.mem_of_mem_erase hx)
      exact (Finset.mem_insert.mp hmem).resolve_left hne
    have hPt : P.sum id < c := hYlt
    have hSdiff : insert b C \ Y = C \ P := by
      ext x
      simp only [P, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      by_cases hxb : x = b
      · subst hxb; simp [hbY, hbC]
      · simp [hxb]
    have hYsum : Y.sum id = b + P.sum id := (Finset.add_sum_erase Y id hbY).symm
    have hLe : valueAux (C \ P) 0 (b + P.sum id - c) false = .loss := by
      rw [hSdiff, hYsum] at hYL
      exact hYL
    have hL2 : valueAux (C \ P) 0 (w - P.sum id) false = .loss :=
      loss_underpick_set hLw hPsub (by omega)
    -- Show `A` is disjoint from `P`, hence `A ⊆ C \ P`.
    have hAsubCP : A ⊆ C \ P := by
      intro x hxA
      refine Finset.mem_sdiff.mpr ⟨hAsub hxA, fun hxP => ?_⟩
      have hxgt : c < x := hAgt x hxA
      have hxle : x ≤ P.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hxP
      omega
    -- `A` is nonempty since `A.sum id = b > 0`.
    have hAne : A.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty] at hAsum
      simp at hAsum
      omega
    rcases hAne with ⟨a0, ha0⟩
    have ha0_gt : c < a0 := hAgt a0 ha0
    have hA_er_lt : (A.erase a0).sum id < b + P.sum id - c := by
      have hadd : a0 + (A.erase a0).sum id = A.sum id := Finset.add_sum_erase A id ha0
      omega
    have hW_cross : valueAux ((C \ P) \ A) 0 (A.sum id - (b + P.sum id - c)) false = .win :=
      loss_completed_turn hLe hAsubCP ha0 (by omega) hA_er_lt
    have hL_cross : valueAux ((C \ P) \ A) 0 ((w - P.sum id) - A.sum id) false = .loss :=
      loss_underpick_set hL2 hAsubCP (by omega)
    have heq_def : A.sum id - (b + P.sum id - c) = (w - P.sum id) - A.sum id := by omega
    rw [heq_def, hL_cross] at hW_cross
    exact Outcome.noConfusion hW_cross
  · -- Case 1: `b ∉ Y`, so `Y ⊆ C`.
    have hYsubC : Y ⊆ C := by
      intro x hx
      have hne : x ≠ b := fun h => hbY (h ▸ hx)
      exact (Finset.mem_insert.mp (hYsub hx)).resolve_left hne
    have hSdiff : insert b C \ Y = insert b (C \ Y) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      by_cases hxb : x = b
      · subst hxb; simp [hbY]
      · simp [hxb]
    rw [hSdiff] at hYL
    by_cases hltw : Y.sum id < w
    · -- Subcase 1a: `Y.sum id < w` — underpick `Y` from `V(C, w) = .loss`, then `{b}` wins!
      have hL1 : valueAux (C \ Y) 0 (w - Y.sum id) false = .loss := loss_underpick_set hLw hYsubC hltw
      have hb_not_CY : b ∉ C \ Y := fun h => hbC (Finset.mem_sdiff.mp h).1
      have herase_b : (insert b (C \ Y)).erase b = C \ Y := Finset.erase_insert hb_not_CY
      have hW1 : valueAux (insert b (C \ Y)) 0 (Y.sum id - c) false = .win := by
        apply win_of_catch_pick_loss (Finset.mem_insert_self b (C \ Y)) (by omega)
        rw [herase_b]
        have hdiff : b - (Y.sum id - c) = w - Y.sum id := by omega
        rw [hdiff]
        exact hL1
      rw [hYL] at hW1
      exact Outcome.noConfusion hW1
    · by_cases hgtw : w < Y.sum id
      · -- Subcase 1b: `w < Y.sum id` — `Y` is a legal completed turn from `(C, w)`, contradicting subsum of `b`!
        have hW1 : valueAux (C \ Y) 0 (Y.sum id - w) false = .win :=
          loss_completed_turn hLw hYsubC hzY (by omega) (by omega)
        have hb_not_CY : b ∉ C \ Y := fun h => hbC (Finset.mem_sdiff.mp h).1
        have hL1 : valueAux ((insert b (C \ Y)).erase b) 0 ((Y.sum id - c) - b) false = .loss :=
          loss_underpick hYL (Finset.mem_insert_self b (C \ Y)) (by omega)
        rw [Finset.erase_insert hb_not_CY] at hL1
        have hdiff : (Y.sum id - c) - b = Y.sum id - w := by omega
        rw [hdiff, hW1] at hL1
        exact Outcome.noConfusion hL1
      · -- Subcase 1c: `Y.sum id = w` — extract `z` and `U = Y.erase z`!
        have hYeq : Y.sum id = w := by omega
        have hzC : z ∈ C := hYsubC hzY
        have hadd : z + (Y.erase z).sum id = w := by
          rw [← hYeq]; exact Finset.add_sum_erase Y id hzY
        have hzb : b < z := by omega
        have hzw : z < w := by
          have hz_ne_w : z ≠ w := (Finset.mem_erase.mp hzC).1
          omega
        refine ⟨z, hzC, hzb, hzw, Y.erase z, ?_, by omega, by omega⟩
        intro x hx
        exact Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hx).1, hYsubC (Finset.mem_of_mem_erase hx)⟩

/- ### Disjoint-Pair Pigeonhole & Universal Dense Top-Third Non-Loss -/

/-- If `C ⊆ Icc 1 N` misses at most `h` elements of the middle band `Icc (B + 1) (N - B - 1)`,
and `3 * B + 2 * h + 3 ≤ N`, then every `b ∈ [N - B, N]` is the sum of a pair `{p, q} ⊆ C`
with `B + 1 ≤ p < q ≤ N - B - 1`. -/
lemma exists_middle_pair_in_dense (N B h b : ℕ) (C : Finset ℕ)
    (hNB : 3 * B + 2 * h + 3 ≤ N) (hb_lo : N - B ≤ b) (hb_hi : b ≤ N)
    (hmid : (Finset.Icc (B + 1) (N - B - 1) \ C).card ≤ h) :
    ∃ p q, B + 1 ≤ p ∧ p < q ∧ q ≤ N - B - 1 ∧ p ∈ C ∧ q ∈ C ∧ p + q = b := by
  classical
  by_contra hnone
  let dom : Finset ℕ := Finset.Icc (B + 1) ((b - 1) / 2)
  let miss : Finset ℕ := Finset.Icc (B + 1) (N - B - 1) \ C
  let f : ℕ → ℕ := fun p => if p ∈ C then b - p else p
  have hmaps : Set.MapsTo f dom miss := by
    intro p hp
    have hpI := Finset.mem_Icc.mp hp
    have hlt : p < b - p := by omega
    have hqle : b - p ≤ N - B - 1 := by omega
    by_cases hpC : p ∈ C
    · have hqC : b - p ∉ C := fun hq =>
        hnone ⟨p, b - p, hpI.1, hlt, hqle, hpC, hq, by omega⟩
      simp only [f, if_pos hpC, miss]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hqle⟩, hqC⟩
    · simp only [f, if_neg hpC, miss]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hpI.1, by omega⟩, hpC⟩
  have hinj : Set.InjOn f dom := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := Finset.mem_Icc.mp hp₁
    have h2 := Finset.mem_Icc.mp hp₂
    dsimp [f] at heq
    split_ifs at heq <;> omega
  have hcard : dom.card ≤ (Finset.Icc (B + 1) (N - B - 1) \ C).card :=
    Finset.card_le_card_of_injOn f hmaps hinj
  have hdom : dom.card = (b - 1) / 2 + 1 - (B + 1) := by
    simp [dom, Nat.card_Icc]
  omega

/-- **Strong Induction on High Offset `j` with Bounded Middle Holes.**
If `3 * B + 2 * h + 3 ≤ N`, then no subset `S ⊆ Icc 1 N` with at most `h` holes in the middle
band `Icc (B + 1) (N - B - 1)` can satisfy `V(S, N - j) = .loss` with `j ≤ B` and `N - j ∈ S`. -/
theorem dense_top_third_mem_ne_loss (N B h : ℕ) (hNB : 3 * B + 2 * h + 3 ≤ N) :
    ∀ j ≤ B, ∀ (S : Finset ℕ),
      S ⊆ Finset.Icc 1 N →
      (Finset.Icc (B + 1) (N - B - 1) \ S).card ≤ h →
      N - j ∈ S →
      valueAux S 0 (N - j) false ≠ .loss := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hjB S hSI hmid hNj hL
    set b : ℕ := N - j
    have hL' : valueAux S 0 b false = .loss := hL
    -- 1. Exact-sum singleton `{b}` gives a residual winning opening `w > b`.
    have hW0 : valueAux (S.erase b) 0 (b - b) false = .win := loss_catch_pick hL' hNj (le_refl b)
    rw [Nat.sub_self] at hW0
    rcases exists_winning_opening_of_zero_win hW0 with ⟨w, hw, hLw⟩
    have hbw : b < w := exact_sum_gt hNj hL' hw hLw
    have hw_le_N : w ≤ N :=
      (Finset.mem_Icc.mp (hSI (Finset.mem_of_mem_erase hw))).2
    set C : Finset ℕ := (S.erase b).erase w
    -- 2. Erasing `b, w ≥ N - B` does not add holes inside `Icc (B + 1) (N - B - 1)`.
    have hmidC_eq : Finset.Icc (B + 1) (N - B - 1) \ C =
        Finset.Icc (B + 1) (N - B - 1) \ S := by
      ext x
      simp only [C, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_Icc]
      constructor
      · intro ⟨hxI, hxC⟩; exact ⟨hxI, fun hxS => hxC ⟨by omega, by omega, hxS⟩⟩
      · intro ⟨hxI, hxS⟩; exact ⟨hxI, fun hxC => hxS hxC.2.2⟩
    have hmidC : (Finset.Icc (B + 1) (N - B - 1) \ C).card ≤ h := by
      rw [hmidC_eq]; exact hmid
    -- 3. Extract a surviving middle pair `A = {p, q} ⊆ C` with sum `b` and `p, q > B ≥ w - b`.
    rcases exists_middle_pair_in_dense N B h b C hNB (by omega) (by omega) hmidC with
      ⟨p, q, hp_ge, hp_lt_q, hq_le, hpC, hqC, hpq_sum⟩
    have hpq_ne : p ≠ q := by omega
    set A : Finset ℕ := {p, q}
    have hAsubC : A ⊆ C := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hpC
      · rw [Finset.mem_singleton.mp hx']; exact hqC
    have hAsum : A.sum id = b := by
      rw [Finset.sum_pair hpq_ne]; simp only [id]; exact hpq_sum
    have hAgt : ∀ x ∈ A, w - b < x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · omega
      · rw [Finset.mem_singleton.mp hx']; omega
    -- 4. Apply Gap-Coupling to `(S, A, b, w)` to get `z ∈ C`, `b < z < w`, and `U ⊆ C.erase z`.
    rcases gap_coupling hNj hL' hw hbw hLw (by omega) hAsubC hAsum hAgt with
      ⟨z, hzC, hbz, hzw, U, hUsub, hUsum, hUltc⟩
    -- 5. Underpick `U` from `V(C, w) = .loss` to reach `V(C \ U, z) = .loss`.
    have hUsubC : U ⊆ C := Finset.Subset.trans hUsub (Finset.erase_subset z C)
    have hLnext : valueAux (C \ U) 0 (w - U.sum id) false = .loss :=
      loss_underpick_set hLw hUsubC (by omega)
    have hUleB : ∀ x ∈ U, x ≤ B := by
      intro x hx
      have hle : x ≤ U.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
      omega
    set j' : ℕ := N - z
    have hj'_lt : j' < j := by omega
    have hCSI : C \ U ⊆ Finset.Icc 1 N :=
      Finset.Subset.trans Finset.sdiff_subset
        (Finset.Subset.trans (Finset.erase_subset w _)
          (Finset.Subset.trans (Finset.erase_subset b _) hSI))
    have hmidCU_eq : Finset.Icc (B + 1) (N - B - 1) \ (C \ U) =
        Finset.Icc (B + 1) (N - B - 1) \ C := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_Icc]
      constructor
      · intro ⟨hxI, hxCU⟩
        refine ⟨hxI, fun hxC => hxCU ⟨hxC, fun hxU => ?_⟩⟩
        have := hUleB x hxU; omega
      · intro ⟨hxI, hxC⟩; exact ⟨hxI, fun h => hxC h.1⟩
    have hmidCU : (Finset.Icc (B + 1) (N - B - 1) \ (C \ U)).card ≤ h := by
      rw [hmidCU_eq]; exact hmidC
    have hNj' : N - j' ∈ C \ U := by
      have hz_eq : N - j' = z := by omega
      rw [hz_eq]
      exact Finset.mem_sdiff.mpr ⟨hzC, fun hzU => by have := hUleB z hzU; omega⟩
    have hLnext' : valueAux (C \ U) 0 (N - j') false = .loss := by
      have hdef : w - U.sum id = N - j' := by omega
      rw [hdef] at hLnext; exact hLnext
    exact ih j' hj'_lt (by omega) (C \ U) hCSI hmidCU hNj' hLnext'

/-- Pigeonhole small complement pair: if `S ⊆ Icc 1 N` has at most `h` holes total and
`2 * h + 1 ≤ d ≤ N` with `d ∉ S`, then there exists `i ∈ [1, h]` with `i ∈ S` and `d - i ∈ S`. -/
lemma exists_small_complement_pair (N h d : ℕ) (S : Finset ℕ)
    (hholes : (Finset.Icc 1 N \ S).card ≤ h) (hlarge : 2 * h + 1 ≤ d)
    (hdN : d ≤ N) (hdS : d ∉ S) :
    ∃ i, 1 ≤ i ∧ i ≤ h ∧ i ∈ S ∧ d - i ∈ S := by
  classical
  by_contra hnone
  let holes : Finset ℕ := Finset.Icc 1 N \ S
  let f : ℕ → ℕ := fun i => if i ∈ S then d - i else i
  have hd_mem : d ∈ holes :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hdN⟩, hdS⟩
  have hmaps : Set.MapsTo f (Finset.Icc 1 h) (holes.erase d) := by
    intro i hi
    have hiI := Finset.mem_Icc.mp hi
    by_cases hiS : i ∈ S
    · have hdiS : d - i ∉ S := fun hdi => hnone ⟨i, hiI.1, hiI.2, hiS, hdi⟩
      simp only [f, if_pos hiS, holes]
      exact Finset.mem_erase.mpr
        ⟨by omega, Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hdiS⟩⟩
    · simp only [f, if_neg hiS, holes]
      exact Finset.mem_erase.mpr
        ⟨by omega, Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hiI.1, by omega⟩, hiS⟩⟩
  have hinj : Set.InjOn f (Finset.Icc 1 h) := by
    intro i hi j hj heq
    have hiI := Finset.mem_Icc.mp hi
    have hjI := Finset.mem_Icc.mp hj
    dsimp [f] at heq
    split_ifs at heq <;> omega
  have hcard : (Finset.Icc 1 h).card ≤ ((Finset.Icc 1 N \ S).erase d).card :=
    Finset.card_le_card_of_injOn f hmaps hinj
  have hdom : (Finset.Icc 1 h).card = h := by simp
  have her : ((Finset.Icc 1 N \ S).erase d).card + 1 = (Finset.Icc 1 N \ S).card :=
    Finset.card_erase_add_one hd_mem
  omega

/-- **Universal Dense Top-Third Non-Loss Theorem.**
For EVERY `N`, EVERY subset `S ⊆ Icc 1 N` with at most `h` total holes anywhere in `Icc 1 N`,
and EVERY deficit `d ≤ N` with `3 * (N - d) + 5 * h + 3 ≤ N`, the state `(S, d)` is NOT a loss. -/
theorem dense_top_third_ne_loss (N h d : ℕ) (S : Finset ℕ)
    (hSI : S ⊆ Finset.Icc 1 N) (hholes : (Finset.Icc 1 N \ S).card ≤ h)
    (hdN : d ≤ N) (hband : 3 * (N - d) + 5 * h + 3 ≤ N) :
    valueAux S 0 d false ≠ .loss := by
  by_cases hdS : d ∈ S
  · set B : ℕ := N - d
    have hmid : (Finset.Icc (B + 1) (N - B - 1) \ S).card ≤ h :=
      le_trans (Finset.card_le_card (Finset.sdiff_subset_sdiff
        (Finset.Icc_subset_Icc (by omega) (by omega)) (le_refl S))) hholes
    have hd_eq : N - B = d := by omega
    rw [← hd_eq]
    exact dense_top_third_mem_ne_loss N B h (by omega) B (le_refl B) S hSI hmid (hd_eq.symm ▸ hdS)
  · intro hL
    rcases exists_small_complement_pair N h d S hholes (by omega) hdN hdS with
      ⟨i, hi1, hih, hiS, hdiS⟩
    have hL1 : valueAux (S.erase i) 0 (d - i) false = .loss := loss_underpick hL hiS (by omega)
    set B : ℕ := N - (d - i)
    have hSiI : S.erase i ⊆ Finset.Icc 1 N := Finset.Subset.trans (Finset.erase_subset i S) hSI
    have hmid_eq : Finset.Icc (B + 1) (N - B - 1) \ S.erase i =
        Finset.Icc (B + 1) (N - B - 1) \ S := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_Icc]
      constructor
      · intro ⟨hxI, hx⟩; exact ⟨hxI, fun hxS => hx ⟨by omega, hxS⟩⟩
      · intro ⟨hxI, hxS⟩; exact ⟨hxI, fun h => hxS h.2⟩
    have hmid : (Finset.Icc (B + 1) (N - B - 1) \ S.erase i).card ≤ h := by
      rw [hmid_eq]
      exact le_trans (Finset.card_le_card (Finset.sdiff_subset_sdiff
        (Finset.Icc_subset_Icc (by omega) (by omega)) (le_refl S))) hholes
    have hdi_eq : N - B = d - i := by omega
    have hdi_mem : N - B ∈ S.erase i :=
      Finset.mem_erase.mpr ⟨by omega, hdi_eq.symm ▸ hdiS⟩
    exact dense_top_third_mem_ne_loss N B h (by omega) B (le_refl B) (S.erase i)
      hSiI hmid hdi_mem (hdi_eq.symm ▸ hL1)

/- ### Main Corollaries on `I_N` -/

/-- **Uniform Top-Third Opening Exclusion on `I_N`.**
For every `N` and every opening `a ≤ N` satisfying `3 * (N - a) + 6 ≤ N`
(equivalently `a ≥ (2 * N + 6) / 3`), opening `a` cannot be a winning opening on `I_N`. -/
theorem top_third_opening_ne_win
    (N a : ℕ) (ha_le : a ≤ N) (hband : 3 * (N - a) + 6 ≤ N) :
    valueAux ((Finset.Icc 1 N).erase a) 0 a false ≠ .loss := by
  intro hL
  set S₀ : Finset ℕ := (Finset.Icc 1 N).erase a
  have h1S₀ : (1 : ℕ) ∈ S₀ :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩
  have hL1 : valueAux (S₀.erase 1) 0 (a - 1) false = .loss := loss_underpick hL h1S₀ (by omega)
  set B : ℕ := N - a + 1
  have hmid : (Finset.Icc (B + 1) (N - B - 1) \ S₀.erase 1).card ≤ 0 := by
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro x hx
    have hxI := Finset.mem_Icc.mp hx
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr
      ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
  have hNB : N - B ∈ S₀.erase 1 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr
      ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
  have heq : N - B = a - 1 := by omega
  exact dense_top_third_mem_ne_loss N B 0 (by omega) B (le_refl B) (S₀.erase 1)
    (Finset.Subset.trans (Finset.erase_subset 1 S₀) (Finset.erase_subset a _))
    hmid hNB (heq.symm ▸ hL1)

end TopThird


/- ## 1. The single-opening reduction -/

/-- If P2 cannot win after P1 opens `N` on `{1, …, N}` (`N ≥ 6`), the game is a draw.
No parity hypothesis is needed. -/
theorem draw_of_top_opening_ne_win (N : ℕ) (hN : 6 ≤ N)
    (hP1 : valueAux (Finset.Icc 1 (N - 1)) 0 N false ≠ .win) :
    value (Finset.Icc 1 N) = .draw := by
  have herase : (Finset.Icc 1 N).erase N = Finset.Icc 1 (N - 1) := by
    ext x; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [← herase] at hP1
  have hNmem : N ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hP2 : valueAux ((Finset.Icc 1 N).erase N) 0 N false ≠ .loss :=
    TopThird.top_third_opening_ne_win N N le_rfl (by omega)
  have hall : ∀ a ∈ Finset.Icc 1 N,
      valueAux ((Finset.Icc 1 N).erase a) 0 a false ≠ .loss := by
    intro a ha
    by_cases haN : a = N
    · subst haN; exact hP2
    · exact Exchange.opening_exchange ha hNmem haN hP1
  have hS : Finset.Icc 1 N ≠ ∅ := Finset.ne_empty_of_mem hNmem
  have hunfold : value (Finset.Icc 1 N) =
      Outcome.best ((Finset.Icc 1 N).attach.toList.map (fun x =>
        (valueAux ((Finset.Icc 1 N).erase x.1) 0 (0 + x.1) false).neg)) := by
    rw [value, valueAux]; simp [hS]
  have hne_loss : value (Finset.Icc 1 N) ≠ .loss := by
    rw [hunfold]
    have hmem : (valueAux ((Finset.Icc 1 N).erase N) 0 (0 + N) false).neg ∈
        (Finset.Icc 1 N).attach.toList.map (fun x =>
          (valueAux ((Finset.Icc 1 N).erase x.1) 0 (0 + x.1) false).neg) := by
      rw [List.mem_map]; exact ⟨⟨N, hNmem⟩, by simp, rfl⟩
    have hge := Exchange.best_ge_mem hmem
    rw [Nat.zero_add] at hge
    intro hloss
    rw [hloss] at hge
    cases h : valueAux ((Finset.Icc 1 N).erase N) 0 N false <;>
      simp_all [Outcome.neg]
  have hne_win : value (Finset.Icc 1 N) ≠ .win := by
    rw [hunfold]
    apply Exchange.best_ne_win
    intro o ho
    rw [List.mem_map] at ho
    obtain ⟨⟨x, hx⟩, _, rfl⟩ := ho
    have := hall x hx
    rw [Nat.zero_add]
    cases h : valueAux ((Finset.Icc 1 N).erase x) 0 x false <;> simp_all [Outcome.neg]
  cases h : value (Finset.Icc 1 N) with
  | win => exact absurd h hne_win
  | loss => exact absurd h hne_loss
  | draw => rfl

/-- The requested form (the parity hypothesis is not used by the proof). -/
theorem single_opening_draw (N : ℕ) (hN : 6 ≤ N) (_heven : Even (N * (N + 1) / 2))
    (hP1 : CatchUp.valueAux (Finset.Icc 1 (N - 1)) 0 N false ≠ .win) :
    CatchUp.value (Finset.Icc 1 N) = .draw :=
  draw_of_top_opening_ne_win N hN hP1

/- ## 2. A computable evaluator and the base cases -/

/- ## 2. A computable evaluator (an explicit `Nat.rec` term) and the base cases -/

lemma best_perm {os os' : List Outcome} (h : os.Perm os') :
    Outcome.best os = Outcome.best os' := by
  unfold Outcome.best
  have : RightCommutative (fun (a b : Outcome) =>
      match a, b with
      | .win,  _     => Outcome.win
      | _,     .win  => .win
      | .draw, _     => .draw
      | _,     .draw => .draw
      | _,     _     => .loss) :=
    ⟨fun a b c => by cases a <;> cases b <;> cases c <;> rfl⟩
  exact h.foldl_eq _

/-- The evaluator, with `fuel` equal to the length of the duplicate-free list `l`, computes
`valueAux` on `l.toFinset`. -/
theorem evalL_eq_valueAux (fuel : ℕ) :
    ∀ (l : List ℕ), l.Nodup → l.length = fuel → ∀ (s_me s_opp : ℕ) (isFirst : Bool),
      (Nat.rec (motive := fun _ => List ℕ → ℕ → ℕ → Bool → Outcome)
        (fun _ s_me s_opp _ =>
          if s_me > s_opp then Outcome.win else if s_opp > s_me then .loss else .draw)
        (fun _ ev l s_me s_opp isFirst =>
          if s_me + l.sum < s_opp then Outcome.loss
          else Outcome.best (l.map (fun x =>
            if isFirst then (ev (l.erase x) s_opp (s_me + x) false).neg
            else if s_me + x ≥ s_opp then (ev (l.erase x) s_opp (s_me + x) false).neg
            else ev (l.erase x) (s_me + x) s_opp false)))
        fuel) l s_me s_opp isFirst = valueAux l.toFinset s_me s_opp isFirst := by
  induction fuel with
  | zero =>
    intro l _ hlen s_me s_opp isFirst
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    rw [valueAux]
    simp
  | succ n ih =>
    intro l hnd hlen s_me s_opp isFirst
    have hne : l.toFinset ≠ ∅ := by
      rw [Ne, List.toFinset_eq_empty_iff]
      rintro rfl
      simp at hlen
    have hsum : l.toFinset.sum (fun x => x) = l.sum := by
      rw [List.sum_toFinset _ hnd, List.map_id']
    rw [valueAux]
    simp only [hne, ↓reduceIte, hsum]
    by_cases hlt : s_me + l.sum < s_opp
    · simp only [hlt, ↓reduceIte]
    · simp only [hlt, ↓reduceIte]
      apply best_perm
      have hperm : (l.toFinset.attach.toList.map Subtype.val).Perm l := by
        apply (List.perm_ext_iff_of_nodup ?_ hnd).mpr
        · intro a; simp
        · exact (Finset.nodup_toList _).map Subtype.val_injective
      refine (hperm.symm.map _).trans (List.Perm.of_eq ?_)
      rw [List.map_map]
      apply List.map_congr_left
      rintro ⟨x, hx⟩ _
      have hxl : x ∈ l := List.mem_toFinset.mp hx
      have hnd' : (l.erase x).Nodup := hnd.erase x
      have hlen' : (l.erase x).length = n := by
        rw [List.length_erase_of_mem hxl]; omega
      have hfs : (l.erase x).toFinset = l.toFinset.erase x := by
        ext y
        simp [hnd.mem_erase_iff]
      simp only [Function.comp_apply, ih _ hnd' hlen', hfs]

/-- `value (Icc 1 N)` is computed by the evaluator on the list `[1, …, N]`. -/
theorem value_Icc_eq_evalL (N : ℕ) :
    value (Finset.Icc 1 N) =
      (Nat.rec (motive := fun _ => List ℕ → ℕ → ℕ → Bool → Outcome)
        (fun _ s_me s_opp _ =>
          if s_me > s_opp then Outcome.win else if s_opp > s_me then .loss else .draw)
        (fun _ ev l s_me s_opp isFirst =>
          if s_me + l.sum < s_opp then Outcome.loss
          else Outcome.best (l.map (fun x =>
            if isFirst then (ev (l.erase x) s_opp (s_me + x) false).neg
            else if s_me + x ≥ s_opp then (ev (l.erase x) s_opp (s_me + x) false).neg
            else ev (l.erase x) (s_me + x) s_opp false)))
        N) (List.range' 1 N) 0 0 true := by
  have hfs : (List.range' 1 N).toFinset = Finset.Icc 1 N := by
    ext x
    simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]
    omega
  rw [value, evalL_eq_valueAux N _ List.nodup_range' List.length_range', hfs]

theorem value_Icc_0 : value (Finset.Icc 1 0) = .draw := by
  rw [value_Icc_eq_evalL]; decide

theorem value_Icc_3 : value (Finset.Icc 1 3) = .draw := by
  rw [value_Icc_eq_evalL]; decide

theorem value_Icc_4 : value (Finset.Icc 1 4) = .draw := by
  rw [value_Icc_eq_evalL]; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem value_Icc_7 : value (Finset.Icc 1 7) = .draw := by
  rw [value_Icc_eq_evalL]; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem value_Icc_8 : value (Finset.Icc 1 8) = .draw := by
  rw [value_Icc_eq_evalL]; decide

/- ## 3. Combined statements -/

theorem catchup_base_cases (N : ℕ) (hN : N ∈ ({0, 3, 4, 7, 8} : Finset ℕ)) :
    value (Finset.Icc 1 N) = .draw := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl
  exacts [value_Icc_0, value_Icc_3, value_Icc_4, value_Icc_7, value_Icc_8]

/-- The conjecture, assuming only that P2 cannot win after the opening `N`, for eligible `N ≥ 11`. -/
theorem catchup_of_top_opening (N : ℕ) (heven : Even (N * (N + 1) / 2))
    (hP1 : 11 ≤ N → valueAux (Finset.Icc 1 (N - 1)) 0 N false ≠ .win) :
    value (Finset.Icc 1 N) = .draw := by
  by_cases h11 : 11 ≤ N
  · exact single_opening_draw N (by omega) heven (hP1 h11)
  · apply catchup_base_cases
    have : N < 11 := by omega
    interval_cases N <;> revert heven <;> decide

/-- The total `N (N + 1) / 2` is even only when `N % 4` is `0` or `3`. -/
lemma mod_four_of_even (N : ℕ) (heven : Even (N * (N + 1) / 2)) : N % 4 = 0 ∨ N % 4 = 3 := by
  rw [Nat.even_div] at heven
  have e : N * (N + 1) % (2 * 2) = (N % 4) * ((N % 4) + 1) % 4 := by
    rw [show 2 * 2 = 4 from rfl, Nat.mul_mod, Nat.add_mod N 1 4]
    have h := Nat.mod_lt N (show 4 > 0 by norm_num)
    generalize N % 4 = r at h ⊢
    interval_cases r <;> rfl
  rw [e] at heven
  have h := Nat.mod_lt N (show 4 > 0 by norm_num)
  generalize N % 4 = r at h heven ⊢
  interval_cases r <;> simp_all

theorem main : H1 → H2 → type_of% @CatchUp.value_of_even_mul_succ_self_div_two := by
  intro h1 h2 N heven
  apply catchup_of_top_opening N heven
  intro h11
  rcases mod_four_of_even N heven with h0 | h3
  · exact h2 N (by omega) h0
  · exact h1 N h11 h3

end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R3
