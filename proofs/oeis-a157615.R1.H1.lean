import OMAReductions.R_oeis_a157615_R1

open OMA.S_oeis_a157615

private def GoodPath (n m : ℕ) (p : ℕ → Cell) : Prop :=
  (∀ i < m, (p i).1 < n ∧ (p i).2 < n) ∧
  (∀ i < m, ∀ j < m, p i = p j → i = j) ∧
  (∀ i, i + 1 < m → if i % 2 = 0 then HStep (p i) (p (i + 1)) else VStep (p i) (p (i + 1)))

private lemma covers_of_goodPath {n m : ℕ} {p : ℕ → Cell} (h : GoodPath n m p) : Covers n m := by
  refine ⟨p, h.1, h.2.1, ?_, ?_⟩
  · intro i hi
    have hstep := h.2.2 i hi
    by_cases hp : i % 2 = 0
    · rw [if_pos hp] at hstep; exact Or.inr hstep
    · rw [if_neg hp] at hstep; exact Or.inl hstep
  · intro i hi
    have h1 := h.2.2 i (by omega)
    have h2 := h.2.2 (i + 1) (by omega)
    by_cases hp : i % 2 = 0
    · rw [if_pos hp] at h1
      rw [if_neg (by omega : (i + 1) % 2 ≠ 0)] at h2
      exact Or.inr ⟨h1, h2⟩
    · rw [if_neg hp] at h1
      rw [if_pos (by omega : (i + 1) % 2 = 0)] at h2
      exact Or.inl ⟨h1, h2⟩

private def partB (n t : ℕ) : Cell :=
  (if (t / 2) % 2 = 0 then (if t % 2 = 0 then n - 2 else n - 1)
   else (if t % 2 = 0 then n - 1 else n - 2),
   t / 2 + 1)

private def border (even : Bool) (n i : ℕ) : Cell :=
  if i < 2 * (n - 1) then
    if even then
      (i / 2, if (i / 2) % 2 = 0 then i % 2 else 1 - i % 2)
    else
      (i / 2, if (i / 2) % 2 = 0 then 1 - i % 2 else i % 2)
  else
    partB n (i - (2 * n - 3))

private lemma border_bounds {even : Bool} {n L : ℕ} (hn : 4 ≤ n) (hL : L ≤ 4 * n - 6) :
    ∀ i < L, (border even n i).1 < n ∧ (border even n i).2 < n := by
  intro i hi
  unfold border
  by_cases hA : i < 2 * (n - 1)
  · rw [if_pos hA]; cases even <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> omega
  · rw [if_neg hA]; unfold partB; split_ifs <;> omega

private lemma border_region {even : Bool} {n L : ℕ} (hn : 4 ≤ n) (hL : L ≤ 4 * n - 6) :
    ∀ i < L, (border even n i).2 ≤ 1 ∨ n - 2 ≤ (border even n i).1 := by
  intro i hi
  unfold border
  by_cases hA : i < 2 * (n - 1)
  · left; rw [if_pos hA]; cases even <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> omega
  · right; rw [if_neg hA]; unfold partB; split_ifs <;> omega

private lemma border_inj {even : Bool} {n L : ℕ} (hn : 4 ≤ n) (hL : L ≤ 4 * n - 6) :
    ∀ i < L, ∀ j < L, border even n i = border even n j → i = j := by
  intro i hi j hj heq
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  unfold border at h1 h2
  by_cases hiA : i < 2 * (n - 1) <;> by_cases hjA : j < 2 * (n - 1)
  · simp only [hiA, hjA, ↓reduceIte] at h1 h2
    cases even <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
      split_ifs at h2 <;> omega
  · simp only [hiA, hjA, ↓reduceIte] at h1 h2
    unfold partB at h1 h2
    cases even <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
      split_ifs at h1 h2 <;> omega
  · simp only [hiA, hjA, ↓reduceIte] at h1 h2
    unfold partB at h1 h2
    cases even <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
      split_ifs at h1 h2 <;> omega
  · simp only [hiA, hjA, ↓reduceIte] at h1 h2
    unfold partB at h1 h2
    split_ifs at h1 <;> omega

private lemma border_step {even : Bool} {n L : ℕ} (hn : 4 ≤ n) (hL : L ≤ 4 * n - 6)
    (hpar : even = true → n % 2 = 0) (hpar' : even = false → n % 2 = 1) :
    ∀ i, i + 1 < L →
      if i % 2 = 0 then HStep (border even n i) (border even n (i + 1))
      else VStep (border even n i) (border even n (i + 1)) := by
  intro i hi
  by_cases h1 : i + 1 < 2 * (n - 1)
  · have h0 : i < 2 * (n - 1) := by omega
    unfold border
    simp only [h0, h1, ↓reduceIte]
    cases even
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hp : i % 2 = 0
      · rw [if_pos hp]; unfold HStep Step; split_ifs <;> omega
      · rw [if_neg hp]; unfold VStep Step; split_ifs <;> omega
    · simp only [↓reduceIte]
      by_cases hp : i % 2 = 0
      · rw [if_pos hp]; unfold HStep Step; split_ifs <;> omega
      · rw [if_neg hp]; unfold VStep Step; split_ifs <;> omega
  · by_cases h0 : i < 2 * (n - 1)
    · have hi_eq : i = 2 * n - 3 := by omega
      have hodd : i % 2 ≠ 0 := by omega
      rw [if_neg hodd]
      unfold border
      simp only [h0, h1, ↓reduceIte]
      unfold VStep Step partB
      cases even
      · have hnp := hpar' rfl
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
      · have hnp := hpar rfl
        simp only [↓reduceIte]
        split_ifs <;> omega
    · unfold border
      simp only [h0, h1, ↓reduceIte]
      unfold partB
      by_cases hp : i % 2 = 0
      · rw [if_pos hp]; unfold HStep Step; split_ifs <;> omega
      · rw [if_neg hp]; unfold VStep Step; split_ifs <;> omega

private lemma step_rotate {n L m : ℕ} {even : Bool} {q : ℕ → Cell}
    (hn : 4 ≤ n) (hL : L ≤ 4 * n - 6) (hLeven : L % 2 = 0) (hLpos : 1 ≤ L)
    (hpar : even = true → n % 2 = 0) (hpar' : even = false → n % 2 = 1)
    (hq : GoodPath (n - 2) m q) (hm : 1 ≤ m)
    (hjoin : VStep (border even n (L - 1)) (n - 3 - (q 0).1, n - 1 - (q 0).2)) :
    GoodPath n (L + m)
      (fun i => if i < L then border even n i else (n - 3 - (q (i - L)).1, n - 1 - (q (i - L)).2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    dsimp only
    by_cases h : i < L
    · rw [if_pos h]; exact border_bounds hn hL i h
    · rw [if_neg h]
      have hqb := hq.1 (i - L) (by omega)
      omega
  · intro i hi j hj heq
    dsimp only at heq
    by_cases hiL : i < L <;> by_cases hjL : j < L
    · rw [if_pos hiL, if_pos hjL] at heq
      exact border_inj hn hL i hiL j hjL heq
    · rw [if_pos hiL, if_neg hjL] at heq
      have hreg := border_region (even := even) hn hL i hiL
      have hqb := hq.1 (j - L) (by omega)
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp at h1 h2
      omega
    · rw [if_neg hiL, if_pos hjL] at heq
      have hreg := border_region (even := even) hn hL j hjL
      have hqb := hq.1 (i - L) (by omega)
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp at h1 h2
      omega
    · rw [if_neg hiL, if_neg hjL] at heq
      have hqbi := hq.1 (i - L) (by omega)
      have hqbj := hq.1 (j - L) (by omega)
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp at h1 h2
      have hqeq : q (i - L) = q (j - L) := Prod.ext (by omega) (by omega)
      have hsub := hq.2.1 (i - L) (by omega) (j - L) (by omega) hqeq
      omega
  · intro i hi
    by_cases h1 : i + 1 < L
    · have h0 : i < L := by omega
      simp only [h0, h1, ↓reduceIte]
      exact border_step hn hL hpar hpar' i h1
    · by_cases h0 : i < L
      · have hi_eq : i = L - 1 := by omega
        have hodd : i % 2 ≠ 0 := by omega
        rw [if_neg hodd]
        simp only [h0, h1, ↓reduceIte]
        have hsub : i + 1 - L = 0 := by omega
        rw [hsub, hi_eq]
        exact hjoin
      · simp only [h0, h1, ↓reduceIte]
        have hsub : i + 1 - L = (i - L) + 1 := by omega
        rw [hsub]
        have hqstep := hq.2.2 (i - L) (by omega)
        have hqb1 := hq.1 (i - L) (by omega)
        have hqb2 := hq.1 (i - L + 1) (by omega)
        have hmod : i % 2 = (i - L) % 2 := by omega
        by_cases hp : i % 2 = 0
        · rw [if_pos hp]
          rw [if_pos (by omega : (i - L) % 2 = 0)] at hqstep
          rcases hqstep with ⟨hs, heq⟩
          refine ⟨?_, by omega⟩
          rcases hs with hlt | hgt
          · right; omega
          · left; omega
        · rw [if_neg hp]
          rw [if_neg (by omega : (i - L) % 2 ≠ 0)] at hqstep
          rcases hqstep with ⟨hs, heq⟩
          refine ⟨?_, by omega⟩
          rcases hs with hlt | hgt
          · right; omega
          · left; omega

private lemma wf_even (k : ℕ) : wf (2 * k + 2) = (2 * k + 2) ^ 2 - (2 * k + 2) + 2 := by
  unfold wf
  have h1 : 2 * k + 2 ≠ 1 := by omega
  have h2 : 2 ∣ 2 * k + 2 := ⟨k + 1, by omega⟩
  rw [if_neg h1, if_pos h2]

private lemma wf_odd (k : ℕ) : wf (2 * k + 3) = (2 * k + 3) ^ 2 - 2 * (2 * k + 3) + 4 := by
  unfold wf
  have h1 : 2 * k + 3 ≠ 1 := by omega
  have h2 : ¬ (2 ∣ 2 * k + 3) := by omega
  rw [if_neg h1, if_neg h2]

private lemma goodPath_even : ∀ k : ℕ, ∃ p, GoodPath (2 * k + 2) (wf (2 * k + 2)) p ∧ p 0 = (0, 0) := by
  intro k
  induction k with
  | zero =>
    let p : ℕ → Cell := fun | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 1) | _ => (1, 0)
    refine ⟨p, ?_, rfl⟩
    rw [wf_even 0]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi; rcases i with _ | _ | _ | _ | i <;> simp [p] <;> omega
    · intro i hi j hj heq
      rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;> simp [p] at heq ⊢ <;> omega
    · intro i hi
      rcases i with _ | _ | _ | i <;> simp [p, HStep, VStep, Step] <;> omega
  | succ k ih =>
    rcases ih with ⟨q, hq, hq0⟩
    set n := 2 * (k + 1) + 2
    set L := 4 * n - 6
    have hn : 4 ≤ n := by omega
    have hnm2 : n - 2 = 2 * k + 2 := by omega
    have hwf : wf n = L + wf (2 * k + 2) := by
      rw [wf_even (k + 1), wf_even k]
      have h1 : 2 * k + 2 ≤ (2 * k + 2) ^ 2 := by nlinarith
      have h2 : (2 * (k + 1) + 2) ^ 2 = (2 * k + 2) ^ 2 + 8 * k + 12 := by ring
      omega
    have hwf_pos : 1 ≤ wf (2 * k + 2) := by rw [wf_even k]; nlinarith
    have hq' : GoodPath (n - 2) (wf (2 * k + 2)) q := by rwa [hnm2]
    have hjoin : VStep (border true n (L - 1)) (n - 3 - (q 0).1, n - 1 - (q 0).2) := by
      rw [hq0]
      unfold border
      rw [if_neg (by omega : ¬ (L - 1 < 2 * (n - 1)))]
      unfold partB VStep Step
      split_ifs <;> omega
    refine ⟨fun i => if i < L then border true n i else (n - 3 - (q (i - L)).1, n - 1 - (q (i - L)).2),
      ?_, ?_⟩
    · rw [hwf]
      exact step_rotate hn le_rfl (by omega) (by omega) (fun _ => by omega) (fun h => by cases h) hq' hwf_pos hjoin
    · simp [border, show 0 < L by omega, show 0 < 2 * (n - 1) by omega]

private lemma goodPath_odd : ∀ k : ℕ, ∃ p, GoodPath (2 * k + 3) (wf (2 * k + 3)) p ∧ p 0 = (0, 1) := by
  intro k
  induction k with
  | zero =>
    let p : ℕ → Cell := fun
      | 0 => (0, 1) | 1 => (0, 0) | 2 => (1, 0) | 3 => (1, 1)
      | 4 => (2, 1) | 5 => (2, 2) | _ => (1, 2)
    refine ⟨p, ?_, rfl⟩
    rw [wf_odd 0]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp [p] <;> omega
    · intro i hi j hj heq
      rcases i with _ | _ | _ | _ | _ | _ | _ | i <;>
        rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> simp [p] at heq ⊢ <;> omega
    · intro i hi
      rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [p, HStep, VStep, Step] <;> omega
  | succ k ih =>
    rcases ih with ⟨q, hq, hq0⟩
    set n := 2 * (k + 1) + 3
    set L := 4 * n - 8
    have hn : 4 ≤ n := by omega
    have hnm2 : n - 2 = 2 * k + 3 := by omega
    have hwf : wf n = L + wf (2 * k + 3) := by
      rw [wf_odd (k + 1), wf_odd k]
      have h1 : 2 * (2 * k + 3) ≤ (2 * k + 3) ^ 2 := by nlinarith
      have h2 : (2 * (k + 1) + 3) ^ 2 = (2 * k + 3) ^ 2 + 8 * k + 16 := by ring
      omega
    have hwf_pos : 1 ≤ wf (2 * k + 3) := by rw [wf_odd k]; nlinarith
    have hq' : GoodPath (n - 2) (wf (2 * k + 3)) q := by rwa [hnm2]
    have hjoin : VStep (border false n (L - 1)) (n - 3 - (q 0).1, n - 1 - (q 0).2) := by
      rw [hq0]
      unfold border
      rw [if_neg (by omega : ¬ (L - 1 < 2 * (n - 1)))]
      unfold partB VStep Step
      split_ifs <;> omega
    refine ⟨fun i => if i < L then border false n i else (n - 3 - (q (i - L)).1, n - 1 - (q (i - L)).2),
      ?_, ?_⟩
    · rw [hwf]
      exact step_rotate hn (by omega) (by omega) (by omega) (fun h => by cases h) (fun _ => by omega) hq' hwf_pos hjoin
    · simp [border, show 0 < L by omega, show 0 < 2 * (n - 1) by omega]

theorem OMA.solution : OMA.R_oeis_a157615_R1.H1 := by
  intro n hn
  change Covers n (wf n)
  rcases eq_or_lt_of_le hn with rfl | hgt
  · have hwf1 : wf 1 = 1 := rfl
    rw [hwf1]
    exact covers_of_goodPath (p := fun _ => (0, 0)) ⟨by intro i hi; simp, by intro i hi j hj _; omega,
      by intro i hi; omega⟩
  · by_cases heven : n % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 2 := ⟨n / 2 - 1, by omega⟩
      obtain ⟨p, hp, _⟩ := goodPath_even k
      exact covers_of_goodPath hp
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 3 := ⟨(n - 3) / 2, by omega⟩
      obtain ⟨p, hp, _⟩ := goodPath_odd k
      exact covers_of_goodPath hp
