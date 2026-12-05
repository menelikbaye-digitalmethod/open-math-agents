import OMAStatements.S_oeis_a246317
import Mathlib

namespace OMA.A246317Proof

open OMA.S_oeis_a246317

/-- The rule `r` agrees with rule 324 on every bit except bits 3, 5, 7 and 9. -/
def Good (r : ℕ) : Prop :=
  ∀ m : ℕ, m ≠ 3 → m ≠ 5 → m ≠ 7 → m ≠ 9 → r.testBit m = (324 : ℕ).testBit m

/-- Checkerboard invariant at stage `t`: every ON cell `(x, y)` has `x + y + t` even. -/
def Inv (t : ℕ) (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ S, (p.1 + p.2 + (t : ℤ)) % 2 = 0

lemma good_of_lt (r : ℕ) (hr : r < 1024)
    (h : ∀ m < 10, m ≠ 3 → m ≠ 5 → m ≠ 7 → m ≠ 9 → r.testBit m = (324 : ℕ).testBit m) : Good r := by
  intro m h3 h5 h7 h9
  by_cases hm : m < 10
  · exact h m hm h3 h5 h7 h9
  · have h2 : 2 ^ 10 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2' : (1024 : ℕ) ≤ 2 ^ m := by simpa using h2
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hr h2'),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num) h2')]

lemma nbr_sum {p q : ℤ × ℤ} (h : q ∈ nbrs p) :
    q.1 + q.2 = p.1 + p.2 + 1 ∨ q.1 + q.2 = p.1 + p.2 - 1 := by
  simp only [nbrs, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at h
  omega

lemma card_zero_of_mem {t : ℕ} {S : Finset (ℤ × ℤ)} {p : ℤ × ℤ} (hS : Inv t S) (hp : p ∈ S) :
    (nbrs p ∩ S).card = 0 := by
  by_contra h
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  rw [Finset.mem_inter] at hq
  have h1 := hS q hq.2
  have h2 := hS p hp
  have h3 := nbr_sum hq.1
  omega

lemma step_eq (r : ℕ) (hr : Good r) (t : ℕ) (S : Finset (ℤ × ℤ)) (hS : Inv t S) :
    step r S = step 324 S := by
  unfold step
  apply Finset.filter_congr
  intro p _
  rw [hr] <;> by_cases hp : p ∈ S <;> simp [hp, card_zero_of_mem hS] <;> omega

lemma step_inv (t : ℕ) (S : Finset (ℤ × ℤ)) (hS : Inv t S) : Inv (t + 1) (step 324 S) := by
  intro p hp
  obtain ⟨-, hb⟩ := Finset.mem_filter.mp hp
  have hk : 0 < (nbrs p ∩ S).card := by
    by_contra hn
    have hz : (nbrs p ∩ S).card = 0 := by omega
    rw [hz] at hb
    split at hb <;> exact absurd hb (by decide)
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hk
  rw [Finset.mem_inter] at hq
  have h1 := hS q hq.2
  have h2 := nbr_sum hq.1
  push_cast
  omega

lemma stage_eq (r : ℕ) (hr : Good r) (t : ℕ) : stage r t = stage 324 t ∧ Inv t (stage 324 t) := by
  induction t with
  | zero => exact ⟨rfl, by simp [Inv, stage]⟩
  | succ t ih =>
    have hs (s : ℕ) : stage s (t + 1) = step s (stage s t) :=
      Function.iterate_succ_apply' _ _ _
    simpa only [hs, ih.1] using ⟨step_eq r hr t _ ih.2, step_inv t _ ih.2⟩

lemma good_of_mem (r : ℕ)
    (hr : r ∈ ({332, 356, 364, 452, 460, 484, 492, 836, 844, 868, 876, 964, 972, 996, 1004} : Finset ℕ)) :
    Good r := by
  fin_cases hr <;> exact good_of_lt _ (by norm_num) (by decide)

end OMA.A246317Proof

open OMA.S_oeis_a246317 OMA.A246317Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a246317.main := by
  intro r hr n
  change (stage r (2 ^ n - 1)).card = (stage 452 (2 ^ n - 1)).card
  rw [(stage_eq r (good_of_mem r hr) _).1, (stage_eq 452 (good_of_mem 452 (by decide)) _).1]
