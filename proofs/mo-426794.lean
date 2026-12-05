import OMAStatements.S_mo_426794
import Mathlib

namespace MO426794H

open OMA.S_mo_426794
open scoped BigOperators Topology
open Filter

lemma bm_mono (a b c : ℕ) (h : b ≤ c) : blockMass a b ≤ blockMass a c := by
  unfold blockMass
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl h)
  intro i _ _
  positivity

lemma bm_anti (a a' b : ℕ) (h : a ≤ a') : blockMass a' b ≤ blockMass a b := by
  unfold blockMass
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico h le_rfl)
  intro i _ _
  positivity

lemma bm_single (c : ℕ) : blockMass c (c + 1) = ((c : ℝ) + 1)⁻¹ := by
  simp [blockMass]

lemma bm_two (c : ℕ) : blockMass c (c + 2) = ((c : ℝ) + 1)⁻¹ + ((c : ℝ) + 2)⁻¹ := by
  unfold blockMass
  rw [Finset.sum_Ico_eq_sum_range]
  simp [Finset.sum_range_succ]
  ring

lemma bm_last (a c : ℕ) (h : a < c + 1) : ((c : ℝ) + 1)⁻¹ ≤ blockMass a (c + 1) := by
  rw [← bm_single]
  exact bm_anti a c (c + 1) (by omega)

lemma allowed_single (p : Position) (h : p.before < p.cut) : Allowed p (p.cut + 1) := by
  refine ⟨by omega, ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, p.cut = c + 1 := ⟨p.cut - 1, by omega⟩
  rw [hc, bm_single]
  have h1 := bm_last p.before c (by omega)
  have h2 : ((((c + 1 : ℕ) : ℝ) + 1))⁻¹ < ((c : ℝ) + 1)⁻¹ := by
    apply inv_strictAnti₀ (by positivity)
    push_cast
    linarith
  linarith

lemma forced (p : Position) (k : ℕ) (h1 : 1 ≤ p.before) (h2 : p.before + 1 = p.cut)
    (h : Allowed p k) : k = p.cut + 1 := by
  obtain ⟨hlt, hm⟩ := h
  by_contra hne
  have hk : p.cut + 2 ≤ k := by omega
  have e1 := bm_mono p.cut (p.cut + 2) k hk
  rw [bm_two] at e1
  rw [show blockMass p.before p.cut = ((p.before : ℝ) + 1)⁻¹ by rw [← h2, bm_single]] at hm
  have hb : (1 : ℝ) ≤ p.before := by exact_mod_cast h1
  have hc : ((p.cut : ℕ) : ℝ) = (p.before : ℝ) + 1 := by rw [← h2]; push_cast; ring
  rw [hc] at e1
  have key : ((p.before : ℝ) + 1)⁻¹ ≤ ((p.before : ℝ) + 1 + 1)⁻¹ + ((p.before : ℝ) + 1 + 2)⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div, div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

lemma finite_allowed (p : Position) : ∃ K, ∀ k, Allowed p k → k < K := by
  have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hev := ht.eventually_ge_atTop
    ((∑ i ∈ Finset.range p.cut, (1 / ((i : ℝ) + 1))) + blockMass p.before p.cut)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  refine ⟨max K (p.cut + 1), fun k hk => ?_⟩
  by_contra hc
  have hkK : K ≤ k := by omega
  have := hK k hkK
  have hsplit : blockMass p.cut k = (∑ i ∈ Finset.range k, (1 / ((i : ℝ) + 1)))
      - ∑ i ∈ Finset.range p.cut, (1 / ((i : ℝ) + 1)) := by
    unfold blockMass
    rw [Finset.sum_Ico_eq_sub _ (by omega)]
    simp only [one_div]
  have := hk.2
  linarith

lemma W_succ {A : Set ℝ} {n : ℕ} {p : Position} (h : WinsWithin A n p) :
    WinsWithin A (n + 1) p := by
  simp only [WinsWithin]
  exact Or.inl h

lemma W_mono {A : Set ℝ} {m n : ℕ} {p : Position} (hmn : m ≤ n) (h : WinsWithin A m p) :
    WinsWithin A n p := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact W_succ ih

lemma pigeon (A : Set ℝ) (p : Position)
    (h : ∀ m, ∃ k, Allowed p k ∧ ¬ WinsWithin A m (advance p k)) :
    ∃ k, Allowed p k ∧ ∀ m, ¬ WinsWithin A m (advance p k) := by
  by_contra hc
  push_neg at hc
  obtain ⟨K, hK⟩ := finite_allowed p
  have hev : ∀ᶠ m in atTop, ∀ k ∈ Finset.range K, Allowed p k → WinsWithin A m (advance p k) := by
    rw [Filter.eventually_all_finset]
    intro k _
    by_cases ha : Allowed p k
    · obtain ⟨m, hm⟩ := hc k ha
      filter_upwards [eventually_ge_atTop m] with n hn _ using W_mono hn hm
    · exact Eventually.of_forall (fun _ h => absurd h ha)
  obtain ⟨m, hm⟩ := hev.exists
  obtain ⟨k, hk, hnk⟩ := h m
  exact hnk (hm k (Finset.mem_range.2 (hK k hk)) hk)

noncomputable def altS (c : ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * ((c : ℝ) + i + 1)⁻¹

lemma alt_tendsto (c : ℕ) :
    ∃ l, Tendsto (altS c) atTop (𝓝 l) ∧ 0 ≤ l ∧ l ≤ ((c : ℝ) + 1)⁻¹ := by
  have hanti : Antitone (fun i : ℕ => ((c : ℝ) + i + 1)⁻¹) := by
    intro a b hab
    dsimp
    apply inv_anti₀ (by positivity)
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  have h0 : Tendsto (fun i : ℕ => ((c : ℝ) + i + 1)⁻¹) atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    apply tendsto_atTop_add_const_right
    apply tendsto_atTop_add_const_left
    exact tendsto_natCast_atTop_atTop
  obtain ⟨l, hl⟩ := hanti.tendsto_alternating_series_of_tendsto_zero h0
  refine ⟨l, hl, ?_, ?_⟩
  · have := hanti.alternating_series_le_tendsto hl 0
    simpa using this
  · have := hanti.tendsto_le_alternating_series hl 0
    simpa using this

lemma stop_eq (p : Position) : ∃ l, stopValue p = p.value + (-1) ^ p.blocks * l ∧
    Tendsto (altS p.cut) atTop (𝓝 l) ∧ 0 ≤ l ∧ l ≤ ((p.cut : ℝ) + 1)⁻¹ := by
  obtain ⟨l, hl, h1, h2⟩ := alt_tendsto p.cut
  refine ⟨l, ?_, hl, h1, h2⟩
  unfold stopValue
  apply Tendsto.limUnder_eq
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul hl)

end MO426794H

namespace MO426794H

open OMA.S_mo_426794
open scoped BigOperators Topology
open Filter

open Classical in
noncomputable def goodPol (A : Set ℝ) : List Position → ℕ
  | [] => 0
  | p :: _ => if WinsWithin A 0 p then p.cut + 1 else
      if h : ∃ n k, Allowed p k ∧ WinsWithin A n (advance p k) then
        Classical.choose (Nat.find_spec h) else p.cut + 1

open Classical in
lemma goodPol_legal (A : Set ℝ) : IsLegalPolicy (goodPol A) := by
  intro p earlier hbc _
  simp only [goodPol]
  split_ifs with h0 h
  · exact allowed_single p hbc
  · exact (Classical.choose_spec (Nat.find_spec h)).1
  · exact allowed_single p hbc

open Classical in
lemma reach (A : Set ℝ) (play : ℕ → Position)
    (hP : ∀ n, Allowed (play n) (play (n + 1)).cut ∧ play (n + 1) = advance (play n) (play (n + 1)).cut)
    (hF : Follows (goodPol A) play) :
    ∀ n m, WinsWithin A n (play m) → ∃ j, WinsWithin A 0 (play j) := by
  intro n
  induction n with
  | zero => intro m h; exact ⟨m, h⟩
  | succ n ih =>
    intro m h
    simp only [WinsWithin] at h
    rcases h with h | h
    · exact ih m h
    · by_cases he : Even (play m).blocks
      · rw [if_pos he] at h
        by_cases h0 : WinsWithin A 0 (play m)
        · exact ⟨m, h0⟩
        · have hc := hF m he
          have hex : ∃ n k, Allowed (play m) k ∧ WinsWithin A n (advance (play m) k) := ⟨n, h⟩
          simp only [goodPol, if_neg h0, dif_pos hex] at hc
          have hspec := Classical.choose_spec (Nat.find_spec hex)
          have hle : Nat.find hex ≤ n := Nat.find_min' hex h
          apply ih (m + 1)
          rw [(hP m).2, hc]
          exact W_mono hle hspec.2
      · rw [if_neg he] at h
        apply ih (m + 1)
        rw [(hP m).2]
        exact h _ (hP m).1

lemma before_lt (k : ℕ) (hk : 0 < k) (play : ℕ → Position) (hP : IsPlay (opening k) play) :
    ∀ n, (play n).blocks = n + 1 ∧ n + 1 ≤ (play n).cut ∧ (play n).before < (play n).cut := by
  intro n
  induction n with
  | zero => rw [hP.1]; exact ⟨rfl, hk, hk⟩
  | succ n ih =>
    have h1 := (hP.2 n).1
    have h1' := h1.1
    rw [(hP.2 n).2]
    exact ⟨by simp [advance, ih.1], by simp only [advance]; omega, h1.1⟩

lemma tail (A : Set ℝ) (play : ℕ → Position)
    (hP : ∀ n, Allowed (play n) (play (n + 1)).cut ∧ play (n + 1) = advance (play n) (play (n + 1)).cut)
    (hF : Follows (goodPol A) play) (j : ℕ) (h0 : WinsWithin A 0 (play j))
    (hbc : (play j).before < (play j).cut) :
    ∀ i, (play (j + i)).cut = (play j).cut + i ∧ (play (j + i)).blocks = (play j).blocks + i ∧
      (play (j + i)).value = (play j).value + (-1) ^ (play j).blocks * altS (play j).cut i ∧
      (0 < i → 1 ≤ (play (j + i)).before ∧ (play (j + i)).before + 1 = (play (j + i)).cut) := by
  intro i
  induction i with
  | zero => simp [altS]
  | succ i ih =>
    have e : j + (i + 1) = (j + i) + 1 := by omega
    rw [e]
    have hk : (play (j + i + 1)).cut = (play (j + i)).cut + 1 := by
      rcases Nat.eq_zero_or_pos i with hi | hi
      · subst hi
        have hc := hF j h0.1
        simp only [Nat.add_zero] at hc ⊢
        rw [hc]
        simp only [goodPol, if_pos h0]
      · have h3 := ih.2.2.2 hi
        exact forced _ _ h3.1 h3.2 (hP (j + i)).1
    have hadv := (hP (j + i)).2
    rw [hk] at hadv
    rw [hadv]
    obtain ⟨ih1, ih2, ih3, _⟩ := ih
    have hc1 : 1 ≤ (play (j + i)).cut := by rw [ih1]; omega
    simp only [advance]
    refine ⟨by omega, by omega, ?_, fun _ => ⟨hc1, trivial⟩⟩
    rw [ih3, ih2, ih1, bm_single, altS, altS, Finset.sum_range_succ]
    push_cast
    ring

lemma rtl (A : Set ℝ) (k : ℕ) (hk : 0 < k) (n : ℕ) (hW : WinsWithin A n (opening k)) :
    PlayerOneWins A := by
  refine ⟨k, hk, goodPol A, goodPol_legal A, ?_⟩
  intro play hP hF
  obtain ⟨j, hj⟩ := reach A play hP.2 hF n 0 (by rw [hP.1]; exact hW)
  have hbc := (before_lt k hk play hP j).2.2
  have ht := tail A play hP.2 hF j hj hbc
  refine ⟨stopValue (play j), hj.2, ?_⟩
  obtain ⟨l, hl, hlt, _, _⟩ := stop_eq (play j)
  rw [hl]
  have h1 : Tendsto (fun i => (play (i + j)).value) atTop
      (𝓝 ((play j).value + (-1) ^ (play j).blocks * l)) := by
    have : (fun i => (play (i + j)).value) =
        fun i => (play j).value + (-1) ^ (play j).blocks * altS (play j).cut i := by
      funext i
      rw [Nat.add_comm]
      exact (ht i).2.2.1
    rw [this]
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul hlt)
  exact (Filter.tendsto_add_atTop_iff_nat j).1 h1

end MO426794H

namespace MO426794H

open OMA.S_mo_426794
open scoped BigOperators Topology
open Filter

open Classical in
noncomputable def badNext (A : Set ℝ) (policy : List Position → ℕ) : List Position → Position
  | [] => opening 1
  | p :: l => if Even p.blocks then advance p (policy (p :: l)) else
      advance p (if h : ∃ k, Allowed p k ∧ ∀ m, ¬ WinsWithin A m (advance p k) then
        Classical.choose h else p.cut + 1)

noncomputable def badHist (A : Set ℝ) (policy : List Position → ℕ) (k : ℕ) : ℕ → List Position
  | 0 => [opening k]
  | n + 1 => badNext A policy (badHist A policy k n) :: badHist A policy k n

noncomputable def badPlay (A : Set ℝ) (policy : List Position → ℕ) (k n : ℕ) : Position :=
  (badHist A policy k n).headD (opening k)

lemma hist_eq (A : Set ℝ) (policy : List Position → ℕ) (k : ℕ) :
    ∀ n, badHist A policy k n = badPlay A policy k n :: past (badPlay A policy k) n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show badNext A policy (badHist A policy k n) :: badHist A policy k n =
      badPlay A policy k (n + 1) :: (badPlay A policy k n :: past (badPlay A policy k) n)
    rw [← ih]
    rfl

lemma bad_step (A : Set ℝ) (policy : List Position → ℕ) (k n : ℕ) :
    badPlay A policy k (n + 1) =
      badNext A policy (badPlay A policy k n :: past (badPlay A policy k) n) := by
  rw [← hist_eq]
  rfl

open Classical in
lemma bad_move (A : Set ℝ) (policy : List Position → ℕ) (hleg : IsLegalPolicy policy)
    (p : Position) (l : List Position) (hbc : p.before < p.cut) :
    ∃ c, badNext A policy (p :: l) = advance p c ∧ Allowed p c ∧
      (Even p.blocks → c = policy (p :: l)) ∧
      ((∀ m, ¬ WinsWithin A m p) → ∀ m, ¬ WinsWithin A m (advance p c)) := by
  simp only [badNext]
  by_cases he : Even p.blocks
  · rw [if_pos he]
    have hal := hleg p l hbc he
    refine ⟨_, rfl, hal, fun _ => rfl, fun hb m hm => hb (m + 1) ?_⟩
    simp only [WinsWithin, if_pos he]
    exact Or.inr ⟨_, hal, hm⟩
  · rw [if_neg he]
    by_cases hex : ∃ k, Allowed p k ∧ ∀ m, ¬ WinsWithin A m (advance p k)
    · rw [dif_pos hex]
      have hs := Classical.choose_spec hex
      exact ⟨_, rfl, hs.1, fun h => absurd h he, fun _ => hs.2⟩
    · rw [dif_neg hex]
      refine ⟨_, rfl, allowed_single p hbc, fun h => absurd h he, fun hb => ?_⟩
      exfalso
      apply hex
      apply pigeon
      intro m
      by_contra hc
      push_neg at hc
      apply hb (m + 1)
      simp only [WinsWithin, if_neg he]
      exact Or.inr hc

lemma ltr (A : Set ℝ) (hA : IsOpen A) (h : PlayerOneWins A) :
    ∃ k, 0 < k ∧ ∃ n, WinsWithin A n (opening k) := by
  obtain ⟨k, hk, policy, hleg, hwin⟩ := h
  refine ⟨k, hk, ?_⟩
  by_contra hno
  push_neg at hno
  set play := badPlay A policy k with hplay
  have hinv : ∀ n, (play n).before < (play n).cut ∧ ∀ m, ¬ WinsWithin A m (play n) := by
    intro n
    induction n with
    | zero => exact ⟨hk, hno⟩
    | succ n ih =>
      obtain ⟨c, hc1, hc2, _, hc4⟩ := bad_move A policy hleg (play n) (past play n) ih.1
      have hs : play (n + 1) = badNext A policy (play n :: past play n) := bad_step A policy k n
      rw [hs, hc1]
      exact ⟨hc2.1, hc4 ih.2⟩
  have hmove : ∀ n, Allowed (play n) (play (n + 1)).cut ∧
      play (n + 1) = advance (play n) (play (n + 1)).cut ∧
      (Even (play n).blocks → (play (n + 1)).cut = policy (play n :: past play n)) := by
    intro n
    obtain ⟨c, hc1, hc2, hc3, _⟩ := bad_move A policy hleg (play n) (past play n) (hinv n).1
    have hs : play (n + 1) = badNext A policy (play n :: past play n) := bad_step A policy k n
    have e : play (n + 1) = advance (play n) c := by rw [hs, hc1]
    rw [e]
    exact ⟨hc2, rfl, hc3⟩
  have hIP : IsPlay (opening k) play := ⟨rfl, fun n => ⟨(hmove n).1, (hmove n).2.1⟩⟩
  have hFo : Follows policy play := fun n he => (hmove n).2.2 he
  obtain ⟨x, hx, hconv⟩ := hwin play hIP hFo
  have hbl := before_lt k hk play hIP
  have herr : Tendsto (fun n => stopValue (play n) - (play n).value) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    obtain ⟨l, hl, _, h0, h1⟩ := stop_eq (play n)
    rw [hl, add_sub_cancel_left, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_eq_abs, abs_of_nonneg h0]
    have hc : ((n : ℝ) + 1) ≤ ((play n).cut : ℝ) + 1 := by
      have := (hbl n).2.1
      have : (n : ℝ) + 1 ≤ ((play n).cut : ℝ) := by exact_mod_cast this
      linarith
    calc l ≤ (((play n).cut : ℝ) + 1)⁻¹ := h1
      _ ≤ ((n : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) hc
      _ = 1 / ((n : ℝ) + 1) := by rw [one_div]
  have hsv : Tendsto (fun n => stopValue (play n)) atTop (𝓝 x) := by
    have := hconv.add herr
    simp only [add_zero, add_sub_cancel] at this
    exact this
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hsv.eventually (hA.mem_nhds hx))
  have hmem := hN (2 * N + 1) (by omega)
  apply (hinv (2 * N + 1)).2 0
  refine ⟨?_, hmem⟩
  rw [(hbl (2 * N + 1)).1]
  exact ⟨N + 1, by ring⟩

end MO426794H

theorem OMA.solution : type_of% @OMA.S_mo_426794.main := by
  intro A _ hA
  constructor
  · exact MO426794H.ltr A hA
  · rintro ⟨k, hk, n, hW⟩
    exact MO426794H.rtl A k hk n hW
