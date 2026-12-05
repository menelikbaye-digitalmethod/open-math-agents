import OMAStatements.S_mo_405893
import Mathlib

namespace OMA.MO405893Orbit

open Pell

/- The witness `5 * √3`, the norm-one reduction, and the fundamental-unit
classification below are from @marcusbuffett's proof in upstream PR #77310.
This replacement only uses the finite orbit of `2 + √3` modulo 19. -/
abbrev ε : Solution₁ 3 := Solution₁.mk 2 1 (by norm_num)

lemma ε_fund : IsFundamental ε := by
  refine ⟨by simp [ε], by simp [ε], fun {b} hb => ?_⟩
  simp only [ε, Solution₁.x_mk]
  omega

lemma norm_unit (u : (ℤ√3)ˣ) : (u : ℤ√3).norm = 1 := by
  have h := (Zsqrtd.isUnit_iff_norm_isUnit (u : ℤ√3)).1 u.isUnit
  rcases Int.isUnit_iff.1 h with h | h
  · exact h
  · exfalso
    rw [Zsqrtd.norm_def] at h
    have h3 := congrArg (Int.cast : ℤ → ZMod 3) h
    push_cast at h3
    generalize ((u : ℤ√3).re : ZMod 3) = a at h3
    generalize ((u : ℤ√3).im : ZMod 3) = b at h3
    revert a b
    decide

def toSol (u : (ℤ√3)ˣ) : Solution₁ 3 :=
  ⟨u, by
    have h := norm_unit u
    have h' : (u : ℤ√3) * star (u : ℤ√3) = 1 := by
      rw [← Zsqrtd.norm_eq_mul_conj, h]
      rfl
    exact Unitary.mem_iff_self_mul_star.2 h'⟩

/- The five states below are the orbit of `(1, 0)` under multiplication by
`2 + √3` modulo 19. -/
def Good (a b : ZMod 19) : Prop :=
  (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨ (a = 7 ∧ b = 4) ∨
    (a = 7 ∧ b = 15) ∨ (a = 2 ∧ b = 18)

lemma good_step {a b : ZMod 19} (h : Good a b) :
    Good (2 * a + 3 * b) (a + 2 * b) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    unfold Good <;> decide

lemma eps_pow_good : ∀ n : ℕ, Good (((ε ^ n).x : ℤ) : ZMod 19) (((ε ^ n).y : ℤ) : ZMod 19) := by
  intro n
  induction n with
  | zero => norm_num [Good, ε]
  | succ n ih =>
    rw [pow_succ, Solution₁.x_mul, Solution₁.y_mul]
    have hs := good_step ih
    norm_num [ε] at hs ⊢
    simpa [mul_comm] using hs

lemma good_ne_zero {a b : ZMod 19} (h : Good a b) : a ≠ 0 := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    decide

lemma eps_pow_re_ne_zero (n : ℕ) : (((ε ^ n).x : ℤ) : ZMod 19) ≠ 0 :=
  good_ne_zero (eps_pow_good n)

lemma eps_zpow_re_ne_zero (n : ℤ) : (((ε ^ n).x : ℤ) : ZMod 19) ≠ 0 := by
  cases n with
  | ofNat n => simpa [zpow_natCast] using eps_pow_re_ne_zero n
  | negSucc n =>
    rw [zpow_negSucc, Solution₁.x_inv]
    exact eps_pow_re_ne_zero (n + 1)

lemma unit_re_ne_zero (u : (ℤ√3)ˣ) : ((u : ℤ√3).re : ZMod 19) ≠ 0 := by
  obtain ⟨n, hn | hn⟩ := ε_fund.eq_zpow_or_neg_zpow (toSol u)
  · have hx := congrArg Solution₁.x hn
    change (((toSol u).x : ℤ) : ZMod 19) ≠ 0
    rw [hx]
    exact eps_zpow_re_ne_zero n
  · have hx := congrArg Solution₁.x hn
    change (((toSol u).x : ℤ) : ZMod 19) ≠ 0
    rw [hx]
    simpa using eps_zpow_re_ne_zero n

end OMA.MO405893Orbit

open OMA.MO405893Orbit in
theorem OMA.solution : type_of% @OMA.S_mo_405893.main := by
  intro h
  obtain ⟨u, hu⟩ := h ⟨0, 5⟩ (by
    rw [Zsqrtd.norm_def]
    norm_num [Int.ModEq])
  obtain ⟨c, hc⟩ := hu
  have hr := congrArg Zsqrtd.re hc
  have hz : ((u : ℤ√3).re : ZMod 19) = 0 := by
    have hr' := congrArg (Int.cast : ℤ → ZMod 19) hr
    norm_num at hr'
    have h19 : (19 : ZMod 19) = 0 := by decide
    rw [h19, zero_mul] at hr'
    simpa using neg_eq_zero.mp hr'
  exact unit_re_ne_zero u hz
