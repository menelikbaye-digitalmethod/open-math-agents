import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R1

/-! Reduction of the arbitrary-opening second-player defense to two unit-deficit tests.
The move and dense upper-band lemmas below are adapted from the public
parent reduction proposed by @louis-co in lefttosolve2/open-math-agents PR 117541.
The adapted lemmas are checked here from the merged R1 import.
The two-threshold evaluator, interval reduction and bound through 14 are proved below. -/

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1_H2_R1

open CatchUp

/-- The reply 2 to opening 1 passes the turn, so the new mover must be unable to win. -/
def H1 : Prop :=
  ∀ N : ℕ, 15 ≤ N → Even (N * (N + 1) / 2) →
    valueAux (Finset.Icc 3 N) 0 1 false ≠ .win

/-- From an interior opening below the upper band, allow any selection that
leaves the mover one behind, or passes the turn one ahead. In the latter case
a final card of size at least two ensures the preceding picks were strictly short. -/
def H2 : Prop :=
  ∀ N x : ℕ, 15 ≤ N → Even (N * (N + 1) / 2) → 2 ≤ x → x < N →
    N < 3 * (N - x) + 6 →
    let R := (Finset.Icc 1 N).erase x
    (∀ A ⊆ R, A.sum id = x - 1 → valueAux (R \ A) 0 1 false = .loss) →
    ∃ B ⊆ R, B.sum id = x + 1 ∧ (∃ z ∈ B, 2 ≤ z) ∧ valueAux (R \ B) 0 1 false ≠ .win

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

/-- The two threshold tests are exact: the current player is nonlosing, or
the current player is nonwinning. The latter test quantifies over every move. -/
lemma thresholds_exact
    (ev : ℕ → List ℕ → ℕ → Bool → Bool)
    (zero : ∀ l d t, ev 0 l d t = (!t || d == 0))
    (succ : ∀ n (l : List ℕ) d (t : Bool), ev (n+1) l d t =
      if l.sum < d then !t else
      let next := fun x =>
        if d ≤ x then ev n (l.erase x) (x-d) (!t)
        else ev n (l.erase x) (d-x) t
      if t then l.any next else l.all next)
    (n : ℕ) : ∀ (l : List ℕ), l.Nodup → l.length = n → ∀ d (t : Bool),
    ev n l d t = true ↔
    valueAux l.toFinset 0 d false ≠ (if t then .loss else .win) := by
  induction n with
  | zero =>
    intro l _ hlen d t
    obtain rfl := List.length_eq_zero_iff.mp hlen
    rw [zero, valueAux]
    cases t <;> cases d <;> simp
  | succ n ih =>
    intro l hn hlen d t
    have ne : l.toFinset ≠ ∅ := by
      rw [Ne, List.toFinset_eq_empty_iff]
      rintro rfl
      simp at hlen
    have sum : l.toFinset.sum (fun x => x) = l.sum := by
      rw [List.sum_toFinset _ hn, List.map_id']
    rw [succ, valueAux]
    simp only [ne, if_false, Nat.zero_add, sum, Bool.false_eq_true]
    by_cases prune : l.sum < d
    · cases t <;> simp [prune]
    simp only [prune, if_false]
    have step (x : ℕ) (hx : x ∈ l) (u : Bool) :
        (if d ≤ x then ev n (l.erase x) (x-d) (!u)
         else ev n (l.erase x) (d-x) u) = true ↔
        (if x ≥ d then (valueAux (l.toFinset.erase x) d x false).neg
         else valueAux (l.toFinset.erase x) x d false) ≠ (if u then .loss else .win) := by
      have len : (l.erase x).length = n := by rw [List.length_erase_of_mem hx]; omega
      have seteq : (l.erase x).toFinset = l.toFinset.erase x := by
        ext y
        simp [hn.mem_erase_iff]
      by_cases h : d ≤ x
      · rw [if_pos h, if_pos h, ih _ (hn.erase _) len, seteq,
            TopThird.valueAux_shift_sub _ _ _ h false]
        cases u <;> cases valueAux (l.toFinset.erase x) 0 (x-d) false <;> decide
      · rw [if_neg h, if_neg h, ih _ (hn.erase _) len, seteq,
            TopThird.valueAux_shift_sub _ x d (by omega) false]
    cases t with
    | true =>
      simp only [if_true, List.any_eq_true, ne_eq, TopThird.best_eq_loss_iff,
        List.forall_mem_map, Finset.mem_toList, Finset.mem_attach, forall_const]
      constructor
      · rintro ⟨x,hx,ok⟩ h
        exact ((step x hx true).1 ok) (h ⟨x, List.mem_toFinset.mpr hx⟩)
      · intro h
        by_contra none
        apply h
        rintro ⟨x,hx⟩
        by_contra good
        exact none ⟨x, List.mem_toFinset.mp hx, (step x (List.mem_toFinset.mp hx) true).2 good⟩
    | false =>
      simp only [Bool.false_eq_true, if_false, List.all_eq_true, ne_eq, TopThird.best_eq_win_iff,
        List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and]
      constructor
      · rintro h ⟨⟨x,hx⟩,eq⟩
        exact ((step x (List.mem_toFinset.mp hx) false).1 (h x (List.mem_toFinset.mp hx))) eq
      · intro h x hx
        apply (step x hx false).2
        intro eq
        exact h ⟨⟨x,List.mem_toFinset.mpr hx⟩,eq⟩

lemma checked_openings (N : ℕ) (ok :
    (List.range' 1 N).all (fun x => (Nat.rec (motive := fun _ => List ℕ → ℕ → Bool → Bool)
  (fun _ d t => !t || d == 0)
  (fun _ prev l d t =>
    if l.sum < d then !t else
    let next := fun x => if d ≤ x then prev (l.erase x) (x-d) (!t)
                         else prev (l.erase x) (d-x) t
    if t then l.any next else l.all next))
      (N-1) ((List.range' 1 N).erase x) x true) = true) :
    ∀ x ∈ Finset.Icc 1 N, valueAux ((Finset.Icc 1 N).erase x) 0 x false ≠ .loss := by
  intro x hx
  let l := List.range' 1 N
  have fs : l.toFinset = Finset.Icc 1 N := by
    ext a
    simp only [l, List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]
    omega
  have hnd : l.Nodup := List.nodup_range'
  have hm : x ∈ l := List.mem_toFinset.mp (fs.symm ▸ hx)
  have el : (l.erase x).toFinset = (Finset.Icc 1 N).erase x := by
    rw [← fs]
    ext y
    simp [hnd.mem_erase_iff]
  have len : (l.erase x).length = N-1 := by
    rw [List.length_erase_of_mem hm]; simp [l]
  have h := (thresholds_exact (Nat.rec (motive := fun _ => List ℕ → ℕ → Bool → Bool)
  (fun _ d t => !t || d == 0)
  (fun _ prev l d t =>
    if l.sum < d then !t else
    let next := fun x => if d ≤ x then prev (l.erase x) (x-d) (!t)
                         else prev (l.erase x) (d-x) t
    if t then l.any next else l.all next)) (by intros; rfl) (by intros; rfl)
    (N-1) (l.erase x) (hnd.erase x) len x true).1 (List.all_eq_true.mp ok x hm)
  simpa only [el, if_true] using h

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem small_openings (N : ℕ) (hN : N ≤ 14) (even : Even (N * (N + 1) / 2)) :
    ∀ x ∈ Finset.Icc 1 N, valueAux ((Finset.Icc 1 N).erase x) 0 x false ≠ .loss := by
  have eligible : N = 0 ∨ N = 3 ∨ N = 4 ∨ N = 7 ∨ N = 8 ∨ N = 11 ∨ N = 12 := by
    interval_cases N <;> first | omega | norm_num [Nat.even_iff] at even
  apply checked_openings
  rcases eligible with h|h|h|h|h|h|h <;> subst N <;> decide

/-- A losing opening forces opposite strict outcomes on its two unit-deficit replies. -/
theorem adjacent_obstruction {S : Finset ℕ} {x : ℕ} (hx : 1 ≤ x)
    (hl : x - 1 ∈ S.erase x) (hr : x + 1 ∈ S.erase x)
    (h : valueAux (S.erase x) 0 x false = .loss) :
    valueAux ((S.erase x).erase (x - 1)) 0 1 false = .loss ∧
    valueAux ((S.erase x).erase (x + 1)) 0 1 false = .win := by
  have a := TopThird.loss_underpick h hl (by omega)
  have b := TopThird.loss_catch_pick h hr (by omega)
  simpa [show x - (x - 1) = 1 by omega] using And.intro a b

/-- Both parts of the one-point obstruction hold simultaneously for every
legal selection with the specified sum. No interval or parity assumption is needed. -/
theorem one_point_obstruction {R : Finset ℕ} {d : ℕ} (hd : 1 ≤ d)
    (loss : valueAux R 0 d false = .loss) :
    (∀ A ⊆ R, A.sum id = d - 1 → valueAux (R \ A) 0 1 false = .loss) ∧
    (∀ B ⊆ R, B.sum id = d + 1 → ∀ z ∈ B, 2 ≤ z → valueAux (R \ B) 0 1 false = .win) := by
  constructor
  · intro A sub tot
    have h := TopThird.loss_underpick_set loss sub (by omega)
    rwa [show d - A.sum id = 1 by omega] at h
  · intro B sub tot z hz large
    have hzsum : z + (B.erase z).sum id = B.sum id := Finset.add_sum_erase B id hz
    have h := TopThird.loss_completed_turn loss sub hz (by omega) (by omega)
    rwa [show B.sum id - d = 1 by omega] at h

/-- The simpler adjacent-card comparison suffices for the second hypothesis.
It can be used without enumerating collections of smaller picks. -/
theorem interior_of_neighbors
    (compare : ∀ N x : ℕ, 15 ≤ N → Even (N * (N + 1) / 2) → 2 ≤ x → x < N →
      N < 3 * (N - x) + 6 →
      valueAux (((Finset.Icc 1 N).erase x).erase (x - 1)) 0 1 false = .loss →
      valueAux (((Finset.Icc 1 N).erase x).erase (x + 1)) 0 1 false ≠ .win) : H2 := by
  intro N x hN par hlo hhi band R allShort
  have hl : x - 1 ∈ (Finset.Icc 1 N).erase x := by
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  have hr : x + 1 ∈ (Finset.Icc 1 N).erase x := by
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  have left := allShort {x-1} (Finset.singleton_subset_iff.mpr hl) (by simp)
  refine ⟨{x+1}, Finset.singleton_subset_iff.mpr hr, by simp, ⟨x+1, by simp, by omega⟩, ?_⟩
  simpa [Finset.sdiff_singleton_eq_erase] using compare N x hN par hlo hhi band
    (by simpa [Finset.sdiff_singleton_eq_erase] using left)

theorem main : H1 → H2 → OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1.H2 := by
  intro first interior N hEven x hx
  have hbounds := Finset.mem_Icc.mp hx
  by_cases hN : 15 ≤ N
  · by_cases high : 3 * (N - x) + 6 ≤ N
    · exact TopThird.top_third_opening_ne_win N x hbounds.2 high
    · intro loss
      have hr : x + 1 ∈ (Finset.Icc 1 N).erase x :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      by_cases one : x = 1
      · subst x
        have h := TopThird.loss_catch_pick loss hr (by omega)
        have eq : ((Finset.Icc 1 N).erase 1).erase (1 + 1) = Finset.Icc 3 N := by
          ext y
          simp only [Finset.mem_erase, Finset.mem_Icc]
          omega
        rw [eq] at h
        exact first N hN hEven h
      · obtain ⟨short,passed⟩ := one_point_obstruction hbounds.1 loss
        obtain ⟨B,sub,total,⟨z,hz,large⟩,safe⟩ :=
          interior N x hN hEven (by omega) (by omega) (by omega) short
        exact safe (passed B sub total z hz large)
  · exact small_openings N (by omega) hEven x hx

end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1_H2_R1
