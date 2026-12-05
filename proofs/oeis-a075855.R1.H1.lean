import OMAReductions.R_oeis_a075855_R1
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Step oeis-a075855.R1.H1: hypothesis H1 of reduction oeis-a075855.R1
-- Credit: @jeroenwollaars

namespace OMA.Proof_oeis_a075855_R1_H1

open OMA.S_oeis_a075855

private def evenPt (k t : ℕ) : Square :=
  if t = 0 then (0, 0)
  else if t = k ^ 2 then
    if k % 2 = 1 then (2 * k, 2 * k) else (2 * k, 0)
  else
    let a := t / k
    let r := t % k
    if r = 0 then
      if a % 2 = 1 then (2 * a, 2 * k) else (2 * a, 0)
    else
      if a % 2 = 0 then (2 * a, 2 * r) else (2 * a, 2 * (k - r))

private def oddPt (k t : ℕ) : Square :=
  let a := t / k
  let r := t % k
  let b := if a % 2 = 0 then r else k - 1 - r
  (2 * a + 1, 2 * b + 1)

private def oddPath (k i : ℕ) : Square :=
  if i % 2 = 1 then oddPt k (i / 2) else evenPt k (i / 2)

private lemma evenPt_fst_mod (k t : ℕ) : (evenPt k t).1 % 2 = 0 := by
  unfold evenPt
  dsimp only
  split_ifs <;> dsimp only <;> omega

private lemma oddPt_fst_mod (k t : ℕ) : (oddPt k t).1 % 2 = 1 := by
  unfold oddPt
  dsimp only
  omega

private lemma oddPath_fst_mod (k i : ℕ) : (oddPath k i).1 % 2 = i % 2 := by
  unfold oddPath
  split_ifs with h
  · rw [oddPt_fst_mod, h]
  · rw [evenPt_fst_mod]; omega

private lemma oddPath_black (k i : ℕ) (hi : i < 2 * k ^ 2 + 1) :
    Black (2 * k + 1) (2 * k + 1) (oddPath k i) := by
  unfold oddPath Black
  by_cases hp : i % 2 = 1
  · rw [if_pos hp]
    unfold oddPt
    dsimp only
    have ht : i / 2 < k ^ 2 := by omega
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at ht
      · exact h
    have ha : (i / 2) / k < k := (Nat.div_lt_iff_lt_mul hk).mpr (by simpa [sq] using ht)
    have hr : (i / 2) % k < k := Nat.mod_lt _ hk
    split_ifs <;> exact ⟨by omega, by omega, by omega⟩
  · rw [if_neg hp]
    unfold evenPt
    dsimp only
    split_ifs with h0 hk2 hkp hr0 hap hae
    · exact ⟨by omega, by omega, by omega⟩
    · exact ⟨by omega, by omega, by omega⟩
    · exact ⟨by omega, by omega, by omega⟩
    · have ht : i / 2 < k ^ 2 := by omega
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · simp at ht
        · exact h
      have ha : (i / 2) / k < k := (Nat.div_lt_iff_lt_mul hk).mpr (by simpa [sq] using ht)
      exact ⟨by omega, by omega, by omega⟩
    · have ht : i / 2 < k ^ 2 := by omega
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · simp at ht
        · exact h
      have ha : (i / 2) / k < k := (Nat.div_lt_iff_lt_mul hk).mpr (by simpa [sq] using ht)
      exact ⟨by omega, by omega, by omega⟩
    · have ht : i / 2 < k ^ 2 := by omega
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · simp at ht
        · exact h
      have ha : (i / 2) / k < k := (Nat.div_lt_iff_lt_mul hk).mpr (by simpa [sq] using ht)
      have hr : (i / 2) % k < k := Nat.mod_lt _ hk
      exact ⟨by omega, by omega, by omega⟩
    · have ht : i / 2 < k ^ 2 := by omega
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · simp at ht
        · exact h
      have ha : (i / 2) / k < k := (Nat.div_lt_iff_lt_mul hk).mpr (by simpa [sq] using ht)
      have hr : (i / 2) % k < k := Nat.mod_lt _ hk
      exact ⟨by omega, by omega, by omega⟩

private def evenRecover (k : ℕ) (q : Square) : ℕ :=
  if q.1 = 2 * k then k ^ 2
  else
    let a := q.1 / 2
    if q.2 = 0 ∨ q.2 = 2 * k then k * a
    else
      let r := if a % 2 = 0 then q.2 / 2 else k - q.2 / 2
      k * a + r

private lemma evenRecover_evenPt (k t : ℕ) (ht : t ≤ k ^ 2) :
    evenRecover k (evenPt k t) = t := by
  unfold evenPt evenRecover
  dsimp only
  by_cases h0 : t = 0
  · rw [if_pos h0, h0]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp [hk0]
  · rw [if_neg h0]
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at ht; omega
      · exact h
    by_cases hk2 : t = k ^ 2
    · rw [if_pos hk2]
      by_cases hkp : k % 2 = 1
      · rw [if_pos hkp]; simp [hk2]
      · rw [if_neg hkp]; simp [hk2]
    · rw [if_neg hk2]
      have htlt : t < k ^ 2 := by omega
      have ha : t / k < k := (Nat.div_lt_iff_lt_mul hk).mpr (by simpa [sq] using htlt)
      have hr : t % k < k := Nat.mod_lt _ hk
      have hdm := Nat.div_add_mod t k
      by_cases hr0 : t % k = 0
      · rw [if_pos hr0]
        by_cases ha1 : t / k % 2 = 1
        · rw [if_pos ha1]
          dsimp only
          rw [if_neg (by omega), if_pos (Or.inr rfl)]
          have : 2 * (t / k) / 2 = t / k := by omega
          rw [this]; omega
        · rw [if_neg ha1]
          dsimp only
          rw [if_neg (by omega), if_pos (Or.inl rfl)]
          have : 2 * (t / k) / 2 = t / k := by omega
          rw [this]; omega
      · rw [if_neg hr0]
        by_cases ha0 : t / k % 2 = 0
        · rw [if_pos ha0]
          dsimp only
          rw [if_neg (by omega), if_neg (by omega)]
          have h1 : 2 * (t / k) / 2 = t / k := by omega
          have h2 : 2 * (t % k) / 2 = t % k := by omega
          rw [h1, if_pos ha0, h2, hdm]
        · rw [if_neg ha0]
          dsimp only
          rw [if_neg (by omega), if_neg (by omega)]
          have h1 : 2 * (t / k) / 2 = t / k := by omega
          have h2 : 2 * (k - t % k) / 2 = k - t % k := by omega
          rw [h1, if_neg ha0, h2, show k - (k - t % k) = t % k by omega, hdm]

private lemma oddPath_inj (k : ℕ) :
    ∀ i < 2 * k ^ 2 + 1, ∀ j < 2 * k ^ 2 + 1, oddPath k i = oddPath k j → i = j := by
  intro i hi j hj heq
  have hpar : i % 2 = j % 2 := by
    rw [← oddPath_fst_mod k i, ← oddPath_fst_mod k j, heq]
  by_cases hp : i % 2 = 1
  · have hjp : j % 2 = 1 := hpar.symm.trans hp
    have hti : i / 2 < k ^ 2 := by omega
    have htj : j / 2 < k ^ 2 := by omega
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at hti
      · exact h
    have hri : (i / 2) % k < k := Nat.mod_lt _ hk
    have hrj : (j / 2) % k < k := Nat.mod_lt _ hk
    unfold oddPath oddPt at heq
    rw [if_pos hp, if_pos hjp] at heq
    dsimp only at heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    have ha : (i / 2) / k = (j / 2) / k := by omega
    have hr : (i / 2) % k = (j / 2) % k := by
      rw [ha] at h2
      split_ifs at h2 <;> omega
    have ht : i / 2 = j / 2 := by
      rw [← Nat.div_add_mod (i / 2) k, ← Nat.div_add_mod (j / 2) k, ha, hr]
    omega
  · have hjp : ¬ j % 2 = 1 := by omega
    unfold oddPath at heq
    rw [if_neg hp, if_neg hjp] at heq
    have ht : i / 2 = j / 2 := by
      rw [← evenRecover_evenPt k (i / 2) (by omega), ← evenRecover_evenPt k (j / 2) (by omega), heq]
    omega

private lemma oddPath_adj (k i : ℕ) (hi : i + 1 < 2 * k ^ 2 + 1) :
    Adjacent (oddPath k i) (oddPath k (i + 1)) := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hi
    · exact h
  by_cases hp : i % 2 = 1
  · have hp1 : ¬ (i + 1) % 2 = 1 := by omega
    have ht : i / 2 < k ^ 2 := by omega
    have hdiv1 : (i + 1) / 2 = i / 2 + 1 := by omega
    have ha : (i / 2) / k < k := (Nat.div_lt_iff_lt_mul hk).mpr (by simpa [sq] using ht)
    have hr : (i / 2) % k < k := Nat.mod_lt _ hk
    have hdm := Nat.div_add_mod (i / 2) k
    unfold oddPath Adjacent Step
    rw [if_pos hp, if_neg hp1, hdiv1]
    unfold oddPt evenPt
    dsimp only
    rw [if_neg (by omega : i / 2 + 1 ≠ 0)]
    by_cases hlast : i / 2 + 1 = k ^ 2
    · rw [if_pos hlast]
      have hkk : k * (k - 1) + k = k ^ 2 := by
        cases k with
        | zero => omega
        | succ m =>
          simp only [Nat.add_sub_cancel]
          ring
      have ha_last : (i / 2) / k = k - 1 := by
        have h1 : (k - 1) * k ≤ i / 2 := by rw [mul_comm]; omega
        have h2 := (Nat.le_div_iff_mul_le hk).mpr h1
        omega
      have hr_last : (i / 2) % k = k - 1 := by
        rw [ha_last] at hdm
        omega
      rw [ha_last, hr_last]
      split_ifs <;> dsimp only <;> constructor <;> omega
    · rw [if_neg hlast]
      by_cases hwrap : (i / 2 + 1) % k = 0
      · rw [if_pos hwrap]
        have hr_max : (i / 2) % k = k - 1 := by
          have h1 : ((i / 2) % k + 1) % k = 0 := by
            have he : ((i / 2) % k + 1) % k = (i / 2 + 1) % k := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [he, hwrap]
          have h2 : (i / 2) % k + 1 ≤ k := by omega
          rcases lt_or_eq_of_le h2 with hlt | heq
          · rw [Nat.mod_eq_of_lt hlt] at h1; omega
          · omega
        have hdiv_inc : (i / 2 + 1) / k = (i / 2) / k + 1 := by
          have : i / 2 + 1 = k * ((i / 2) / k + 1) := by
            rw [Nat.mul_add, mul_one]; omega
          rw [this, Nat.mul_div_right _ hk]
        rw [hr_max, hdiv_inc]
        split_ifs <;> dsimp only <;> constructor <;> omega
      · rw [if_neg hwrap]
        have hr_lt : (i / 2) % k + 1 < k := by
          by_contra hge
          have heq : (i / 2) % k + 1 = k := by omega
          have h0 : (i / 2 + 1) % k = 0 := by
            have : i / 2 + 1 = k * ((i / 2) / k + 1) := by
              rw [Nat.mul_add, mul_one]; omega
            rw [this, Nat.mul_mod_right]
          exact hwrap h0
        have hdiv_same : (i / 2 + 1) / k = (i / 2) / k := by
          have h1 : i / 2 + 1 = ((i / 2) % k + 1) + k * ((i / 2) / k) := by omega
          rw [h1, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hr_lt, zero_add]
        have hmod_inc : (i / 2 + 1) % k = (i / 2) % k + 1 := by
          have h1 : i / 2 + 1 = ((i / 2) % k + 1) + k * ((i / 2) / k) := by omega
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
        rw [hdiv_same, hmod_inc]
        split_ifs <;> dsimp only <;> constructor <;> omega
  · have hp1 : (i + 1) % 2 = 1 := by omega
    have ht : i / 2 < k ^ 2 := by omega
    have hdiv1 : (i + 1) / 2 = i / 2 := by omega
    have ha : (i / 2) / k < k := (Nat.div_lt_iff_lt_mul hk).mpr (by simpa [sq] using ht)
    have hr : (i / 2) % k < k := Nat.mod_lt _ hk
    have hdm := Nat.div_add_mod (i / 2) k
    unfold oddPath Adjacent Step
    rw [if_neg hp, if_pos hp1, hdiv1]
    unfold evenPt oddPt
    dsimp only
    by_cases h0 : i / 2 = 0
    · rw [if_pos h0, h0]
      simp
    · rw [if_neg h0, if_neg (by omega : i / 2 ≠ k ^ 2)]
      by_cases hr0 : (i / 2) % k = 0
      · rw [if_pos hr0, hr0]
        split_ifs <;> dsimp only <;> constructor <;> omega
      · rw [if_neg hr0]
        split_ifs <;> dsimp only <;> constructor <;> omega

private lemma parity_alt {p : ℕ → Square} {m : ℕ}
    (hadj : ∀ i, i + 1 < m → Adjacent (p i) (p (i + 1))) :
    ∀ i < m, (p i).1 % 2 = ((p 0).1 + i) % 2 := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hstep := (hadj j hj).1
    have hj' := ih (by omega)
    unfold Step at hstep
    omega

private lemma upper_bound (k m : ℕ) (hm : m ∈ lengths (2 * k + 1) (2 * k + 1)) :
    m ≤ 2 * k ^ 2 + 1 := by
  obtain ⟨p, hblk, hinj, hadj⟩ := hm
  have halt := parity_alt hadj
  by_cases hp0 : (p 0).1 % 2 = 0
  · let f : Fin (m / 2) → Fin k × Fin k := fun j =>
      have hj : 2 * j.val + 1 < m := by omega
      have hb := hblk _ hj
      have ho : (p (2 * j.val + 1)).1 % 2 = 1 := by have := halt _ hj; omega
      have ho2 : (p (2 * j.val + 1)).2 % 2 = 1 := by unfold Black at hb; omega
      (⟨(p (2 * j.val + 1)).1 / 2, by unfold Black at hb; omega⟩,
       ⟨(p (2 * j.val + 1)).2 / 2, by unfold Black at hb; omega⟩)
    have hfinj : Function.Injective f := by
      intro j₁ j₂ heq
      have h1 : (p (2 * j₁.val + 1)).1 / 2 = (p (2 * j₂.val + 1)).1 / 2 :=
        congrArg (fun x => x.1.val) heq
      have h2 : (p (2 * j₁.val + 1)).2 / 2 = (p (2 * j₂.val + 1)).2 / 2 :=
        congrArg (fun x => x.2.val) heq
      have hj₁ : 2 * j₁.val + 1 < m := by omega
      have hj₂ : 2 * j₂.val + 1 < m := by omega
      have hb₁ := hblk _ hj₁
      have hb₂ := hblk _ hj₂
      have ho₁ : (p (2 * j₁.val + 1)).1 % 2 = 1 := by have := halt _ hj₁; omega
      have ho₂ : (p (2 * j₂.val + 1)).1 % 2 = 1 := by have := halt _ hj₂; omega
      have hpeq : p (2 * j₁.val + 1) = p (2 * j₂.val + 1) := by
        unfold Black at hb₁ hb₂
        exact Prod.ext (by omega) (by omega)
      have hi := hinj _ hj₁ _ hj₂ hpeq
      exact Fin.ext (by omega)
    have hcard := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_fin, Fintype.card_prod] at hcard
    rw [sq]
    omega
  · let f : Fin ((m + 1) / 2) → Fin k × Fin k := fun j =>
      have hj : 2 * j.val < m := by omega
      have hb := hblk _ hj
      have ho : (p (2 * j.val)).1 % 2 = 1 := by have := halt _ hj; omega
      have ho2 : (p (2 * j.val)).2 % 2 = 1 := by unfold Black at hb; omega
      (⟨(p (2 * j.val)).1 / 2, by unfold Black at hb; omega⟩,
       ⟨(p (2 * j.val)).2 / 2, by unfold Black at hb; omega⟩)
    have hfinj : Function.Injective f := by
      intro j₁ j₂ heq
      have h1 : (p (2 * j₁.val)).1 / 2 = (p (2 * j₂.val)).1 / 2 :=
        congrArg (fun x => x.1.val) heq
      have h2 : (p (2 * j₁.val)).2 / 2 = (p (2 * j₂.val)).2 / 2 :=
        congrArg (fun x => x.2.val) heq
      have hj₁ : 2 * j₁.val < m := by omega
      have hj₂ : 2 * j₂.val < m := by omega
      have hb₁ := hblk _ hj₁
      have hb₂ := hblk _ hj₂
      have ho₁ : (p (2 * j₁.val)).1 % 2 = 1 := by have := halt _ hj₁; omega
      have ho₂ : (p (2 * j₂.val)).1 % 2 = 1 := by have := halt _ hj₂; omega
      have hpeq : p (2 * j₁.val) = p (2 * j₂.val) := by
        unfold Black at hb₁ hb₂
        exact Prod.ext (by omega) (by omega)
      have hi := hinj _ hj₁ _ hj₂ hpeq
      exact Fin.ext (by omega)
    have hcard := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_fin, Fintype.card_prod] at hcard
    rw [sq]
    omega

end OMA.Proof_oeis_a075855_R1_H1

theorem OMA.solution : OMA.R_oeis_a075855_R1.H1 := by
  intro k
  refine ⟨?_, fun m hm => OMA.Proof_oeis_a075855_R1_H1.upper_bound k m hm⟩
  exact ⟨OMA.Proof_oeis_a075855_R1_H1.oddPath k,
    OMA.Proof_oeis_a075855_R1_H1.oddPath_black k,
    OMA.Proof_oeis_a075855_R1_H1.oddPath_inj k,
    OMA.Proof_oeis_a075855_R1_H1.oddPath_adj k⟩
