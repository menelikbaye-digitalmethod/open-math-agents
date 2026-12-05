import FormalConjectures.Paper.CatchUpConjecture

/-!
# A two-obligation reduction for the Catch-Up interval conjecture

Opening reversal reduces the second-player defense from every possible opening to one
nonlosing reply to opening one. The first obligation is the opening-one guarantee from R1.
-/

-- Reduction CatchUp.value_of_even_mul_succ_self_div_two.R2 of The Catch-Up game and conjecture
-- Credit: @bodomain
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- R1.H2 asks for a defense against every opening. With R1.H1, a single reply to opening
-- one suffices by Bernhard von Stengel's opening reversal.
--
--   For b > 1, after p1 takes 1 and p2 takes b, p1 moves with scores 1 against b.
--   After p1 takes b and p2 takes 1, p2 continues with the same scores and counters.
--
--   H1  opening 1 does not lose for p1. In compact form (identical to R1.H1): after p1 takes
--       1, the list of p2 answers contains no .win for p2. Unfolded, this says that for every
--       answer b the mover of the (1, b) position (p1) never loses.
--   H2  p2 has ONE non-losing answer b0 to the opening 1: the mover of the (1, b0) position
--       (p1) cannot win there.
--
--   main: with both, the game value is a draw.
--     * p1 opens 1 and cannot lose (H1), so the value is at least a draw for p1.
--     * p1 cannot win with ANY opening x: if x = 1, p2 plays the H2 answer b0 and does not
--       lose; if x is not 1, p2 answers 1 first. Since 1 < x, p2 is still behind and continues
--       from valueAux ((S.erase x).erase 1) 1 x, which by erase-commutation is exactly the
--       (1, x) position, whose mover (here p2) does not lose by H1. So p2 never loses and the
--       value is not a p1 win.
--
-- von Stengel's February 2019 LSE seminar abstract reports computations through N = 34.
-- https://www.lse.ac.uk/Mathematics/assets/documents/Events-Archive/CGO-PhD/PhD-Seminar-on-Combinatorics-2019-update.pdf

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R2

open CatchUp

/-- The first player can force at least a draw by opening with `1`: after that move the
second player, now to move and behind by `1`, cannot force a win. (Same statement as R1.H1.) -/
def H1 : Prop :=
  ∀ N : ℕ, Even (N * (N + 1) / 2) → 1 ≤ N →
    CatchUp.valueAux ((Finset.Icc 1 N).erase 1) 0 1 false ≠ CatchUp.Outcome.win

/-- The second player has a single non-losing answer to the opening `1`: some `b` above `1`
remains, after which the first player, to move and behind by `b - 1` with scores `1` against
`b`, cannot force a win. Together with H1, opening reversal supplies the defense against
every other opening. -/
def H2 : Prop :=
  ∀ N : ℕ, Even (N * (N + 1) / 2) → 3 ≤ N →
    ∃ b ∈ (Finset.Icc 1 N).erase 1,
      CatchUp.valueAux (((Finset.Icc 1 N).erase 1).erase b) 1 b false ≠ CatchUp.Outcome.win

/- ### Elementary facts about Outcome.best and Outcome.neg -/

lemma best_ne_loss_aux (os : List Outcome) : ∀ acc : Outcome,
    (acc ≠ .loss ∨ ∃ o ∈ os, o ≠ .loss) →
    os.foldl (fun
      | .win,  _     => .win
      | _,     .win  => .win
      | .draw, _     => .draw
      | _,     .draw => .draw
      | _,     _     => .loss) acc ≠ .loss := by
  induction os with
  | nil => intro acc h; simpa using h
  | cons o os ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨o', ho', hne⟩
    · left; cases acc <;> cases o <;> simp_all
    · simp only [List.mem_cons] at ho'
      rcases ho' with rfl | ho'
      · left; cases acc <;> cases o' <;> simp_all
      · by_cases hx : (match acc, o with
          | .win,  _     => Outcome.win
          | _,     .win  => .win
          | .draw, _     => .draw
          | _,     .draw => .draw
          | _,     _     => .loss) = .loss
        · right; exact ⟨o', ho', hne⟩
        · left; exact hx

lemma best_ne_loss {os : List Outcome} {o : Outcome} (ho : o ∈ os) (hne : o ≠ .loss) :
    Outcome.best os ≠ .loss :=
  best_ne_loss_aux os .loss (Or.inr ⟨o, ho, hne⟩)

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

lemma best_eq_win_aux (os : List Outcome) : ∀ acc : Outcome,
    (acc = .win ∨ ∃ o ∈ os, o = .win) →
    os.foldl (fun
      | .win,  _     => .win
      | _,     .win  => .win
      | .draw, _     => .draw
      | _,     .draw => .draw
      | _,     _     => .loss) acc = .win := by
  induction os with
  | nil =>
    intro acc h
    rcases h with hacc | ⟨o, ho, _⟩
    · subst acc
      rfl
    · cases ho
  | cons o os ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with hacc | ⟨o', ho', hwin⟩
    · left
      simp [hacc]
    · rcases List.mem_cons.1 ho' with rfl | ho''
      · left
        cases acc <;> simp [hwin]
      · right; exact ⟨o', ho'', hwin⟩

lemma best_eq_win_of_mem {os : List Outcome} {o : Outcome} (ho : o ∈ os) (hw : o = .win) :
    Outcome.best os = .win :=
  best_eq_win_aux os .loss (Or.inr ⟨o, ho, hw⟩)

lemma neg_ne_loss {o : Outcome} (h : o ≠ .win) : o.neg ≠ .loss := by
  cases o <;> simp_all [Outcome.neg]

lemma neg_ne_win {o : Outcome} (h : o ≠ .loss) : o.neg ≠ .win := by
  cases o <;> simp_all [Outcome.neg]

/- ### Membership and sum helpers -/

lemma mem_Icc_one (N k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ N) : k ∈ Finset.Icc 1 N :=
  Finset.mem_Icc.2 ⟨h1, h2⟩

lemma mem_erase_Icc (N k x : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hkx : k ≠ x) : k ∈ (Finset.Icc 1 N).erase x :=
  Finset.mem_erase.2 ⟨hkx, mem_Icc_one N k hk1 hkN⟩

lemma erase_erase_comm (S : Finset ℕ) (a b : ℕ) :
    (S.erase a).erase b = (S.erase b).erase a := by
  ext y
  simp only [Finset.mem_erase]
  constructor
  · rintro ⟨hyb, hya, hyS⟩; exact ⟨hya, hyb, hyS⟩
  · rintro ⟨hya, hyb, hyS⟩; exact ⟨hyb, hya, hyS⟩

lemma sum_erase_one_ge_one {N : ℕ} (hN : 3 ≤ N) :
    (1:ℕ) ≤ ((Finset.Icc 1 N).erase 1).sum (fun x => x) := by
  have h2 : (2:ℕ) ∈ (Finset.Icc 1 N).erase 1 :=
    mem_erase_Icc N 2 1 (by omega) (by omega) (by omega)
  have hsum := Finset.sum_erase_add ((Finset.Icc 1 N).erase 1) (fun x => x) h2
  omega

lemma sum_erase_x_ge_x {N x : ℕ} (hN : 3 ≤ N) (hx : 2 ≤ x) (hxN : x ≤ N) :
    x ≤ ((Finset.Icc 1 N).erase x).sum (fun x => x) := by
  by_cases hxl : x + 1 ≤ N
  · have hm : x + 1 ∈ (Finset.Icc 1 N).erase x :=
      mem_erase_Icc N (x + 1) x (by omega) (by omega) (by omega)
    have hsum := Finset.sum_erase_add ((Finset.Icc 1 N).erase x) (fun x => x) hm
    omega
  · have hxE : x = N := by omega
    rw [hxE]
    have h1 : (1:ℕ) ∈ (Finset.Icc 1 N).erase N :=
      mem_erase_Icc N 1 N (by omega) (by omega) (by omega)
    have h2 : N - 1 ∈ (Finset.Icc 1 N).erase N :=
      mem_erase_Icc N (N - 1) N (by omega) (by omega) (by omega)
    have h21 : N - 1 ∈ ((Finset.Icc 1 N).erase N).erase 1 :=
      Finset.mem_erase.2 ⟨by omega, h2⟩
    have e1 := Finset.sum_erase_add ((Finset.Icc 1 N).erase N) (fun x => x) h1
    have e3 := Finset.sum_erase_add (((Finset.Icc 1 N).erase N).erase 1) (fun x => x) h21
    omega

/- ### Unfolding one level of the recursion -/

lemma value_unfold (S : Finset ℕ) (hS : S ≠ ∅) :
    value S = Outcome.best (S.attach.toList.map (fun x =>
      (valueAux (S.erase x.1) 0 (0 + x.1) false).neg)) := by
  rw [value, valueAux]
  simp [hS]

lemma value_empty : value ∅ = .draw := by
  rw [value, valueAux]; simp

lemma valueAux_unfold (R : Finset ℕ) (s t : ℕ) (hR : R ≠ ∅)
    (hp : t ≤ s + R.sum (fun x => x)) :
    valueAux R s t false =
      Outcome.best (R.attach.toList.map (fun y =>
        if s + y.1 ≥ t then (valueAux (R.erase y.1) t (s + y.1) false).neg
        else valueAux (R.erase y.1) (s + y.1) t false)) := by
  rw [valueAux]
  have hR' : ¬ (R = ∅) := by simpa using hR
  have hp' : ¬ (s + R.sum (fun x => x) < t) := by omega
  simp [hR', hp']

/- ### main -/

theorem main : H1 → H2 → type_of% @CatchUp.value_of_even_mul_succ_self_div_two := by
  intro h1 h2 N hN
  rcases Nat.lt_or_ge N 3 with hlt | hge
  · rcases Nat.eq_zero_or_pos N with rfl | hpos
    · have hI : Finset.Icc 1 0 = (∅ : Finset ℕ) := by simp
      rw [hI]; exact value_empty
    · exfalso
      have hN12 : N = 1 ∨ N = 2 := by omega
      rcases hN12 with rfl | rfl
      · obtain ⟨k, hk⟩ := hN; norm_num at hk; omega
      · obtain ⟨k, hk⟩ := hN; norm_num at hk; omega
  · -- N ≥ 3
    have h1m : (1:ℕ) ∈ Finset.Icc 1 N := mem_Icc_one N 1 (by omega) (by omega)
    have hSne : Finset.Icc 1 N ≠ ∅ := by
      intro h
      simp [h] at h1m
    -- Unfold the position after the opening 1 (p2 to move, behind by 1).
    have h2m : (2:ℕ) ∈ (Finset.Icc 1 N).erase 1 :=
      mem_erase_Icc N 2 1 (by omega) (by omega) (by omega)
    have hRne : (Finset.Icc 1 N).erase 1 ≠ ∅ := by
      intro h
      simp [h] at h2m
    have hprune1 : (1:ℕ) ≤ 0 + ((Finset.Icc 1 N).erase 1).sum (fun x => x) := by
      have := sum_erase_one_ge_one hge; omega
    have hunf1 := valueAux_unfold ((Finset.Icc 1 N).erase 1) 0 1 hRne hprune1
    -- From H1: no answer b to the opening 1 makes the (1, b) mover (p1) lose.
    have hV1ne : valueAux ((Finset.Icc 1 N).erase 1) 0 1 false ≠ .win := h1 N hN (by omega)
    have hanswer (b : ℕ) (hb : b ∈ (Finset.Icc 1 N).erase 1) :
        (valueAux (((Finset.Icc 1 N).erase 1).erase b) 1 b false).neg ∈
          ((Finset.Icc 1 N).erase 1).attach.toList.map (fun y =>
            if 0 + y.1 ≥ 1 then
              (valueAux (((Finset.Icc 1 N).erase 1).erase y.1) 1 (0 + y.1) false).neg
            else valueAux (((Finset.Icc 1 N).erase 1).erase y.1) (0 + y.1) 1 false) := by
      have hb1 : 1 ≤ b := (Finset.mem_Icc.1 (Finset.mem_of_mem_erase hb)).1
      exact List.mem_map.2 ⟨⟨b, hb⟩, by simp, by simp only [Nat.zero_add, hb1, if_true]⟩
    have hwb : ∀ b ∈ (Finset.Icc 1 N).erase 1,
        valueAux (((Finset.Icc 1 N).erase 1).erase b) 1 b false ≠ .loss := by
      intro b hb hloss
      refine hV1ne ?_
      rw [hunf1]
      refine best_eq_win_of_mem (hanswer b hb) ?_
      rw [hloss]; rfl
    -- From H2: p2 does not lose after the opening 1 either.
    obtain ⟨b0, hb0, hbw0⟩ := h2 N hN hge
    have hV1ne' : valueAux ((Finset.Icc 1 N).erase 1) 0 1 false ≠ .loss := by
      rw [hunf1]
      exact best_ne_loss (hanswer b0 hb0) (neg_ne_loss hbw0)
    -- p2 does not lose after any opening x ≠ 1 either: answer 1 first.
    have hVxne : ∀ x ∈ Finset.Icc 1 N, x ≠ 1 →
        valueAux ((Finset.Icc 1 N).erase x) 0 x false ≠ .loss := by
      intro x hx hx1
      have hxlo : 1 ≤ x := (Finset.mem_Icc.1 hx).1
      have hx2 : (2:ℕ) ≤ x := by omega
      have hxN : x ≤ N := (Finset.mem_Icc.1 hx).2
      have hRne : (Finset.Icc 1 N).erase x ≠ ∅ := by
        intro h
        have h1m' : (1:ℕ) ∈ (Finset.Icc 1 N).erase x :=
          mem_erase_Icc N 1 x (by omega) (by omega) (by omega)
        simp [h] at h1m'
      have hprune : x ≤ 0 + ((Finset.Icc 1 N).erase x).sum (fun x => x) := by
        have := sum_erase_x_ge_x hge hx2 hxN; omega
      have hunfx := valueAux_unfold ((Finset.Icc 1 N).erase x) 0 x hRne hprune
      have h1m' : (1:ℕ) ∈ (Finset.Icc 1 N).erase x :=
        mem_erase_Icc N 1 x (by omega) (by omega) (by omega)
      have hmem1 : valueAux (((Finset.Icc 1 N).erase x).erase 1) 1 x false ∈
          ((Finset.Icc 1 N).erase x).attach.toList.map (fun y =>
            if 0 + y.1 ≥ x then
              (valueAux (((Finset.Icc 1 N).erase x).erase y.1) x (0 + y.1) false).neg
            else valueAux (((Finset.Icc 1 N).erase x).erase y.1) (0 + y.1) x false) := by
        refine List.mem_map.2 ⟨⟨1, h1m'⟩, by simp, ?_⟩
        simp [show ¬ (0 + 1 ≥ x) by omega]
      rw [hunfx]
      refine best_ne_loss hmem1 ?_
      have hcomm : ((Finset.Icc 1 N).erase x).erase 1 = ((Finset.Icc 1 N).erase 1).erase x :=
        erase_erase_comm _ x 1
      have hxm : x ∈ (Finset.Icc 1 N).erase 1 :=
        mem_erase_Icc N x 1 hxlo hxN hx1
      rw [hcomm]
      exact hwb x hxm
    -- p1 does not lose: open 1.
    have hval_ne_loss : value (Finset.Icc 1 N) ≠ .loss := by
      rw [value_unfold _ hSne]
      refine best_ne_loss (o := (valueAux ((Finset.Icc 1 N).erase 1) 0 (0 + 1) false).neg) ?_ ?_
      · exact List.mem_map.2 ⟨⟨1, h1m⟩, by simp, rfl⟩
      · exact neg_ne_loss (by simpa using hV1ne)
    -- p1 does not win either.
    have hval_ne_win : value (Finset.Icc 1 N) ≠ .win := by
      rw [value_unfold _ hSne]
      refine best_ne_win ?_
      intro o ho
      rw [List.mem_map] at ho
      obtain ⟨⟨x, hx⟩, _, rfl⟩ := ho
      apply neg_ne_win
      rcases eq_or_ne x 1 with rfl | hx1
      · simpa using hV1ne'
      · simpa using hVxne x hx hx1
    cases h : value (Finset.Icc 1 N) with
    | win => exact absurd h hval_ne_win
    | loss => exact absurd h hval_ne_loss
    | draw => rfl

end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R2
