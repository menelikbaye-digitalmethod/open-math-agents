import OMAStatements.S_oeis_a363957
import Mathlib
open OMA.S_oeis_a363957

theorem OMA.solution : type_of% @OMA.S_oeis_a363957.main := by
  have spec : ∀ N n, n ∈ termsUpTo N ↔ n ≤ N ∧ ∃ a b c z : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 3 ≤ z ∧ a^5+b^3 = n ∧ c^z = n := by
    intro N n
    simp only [termsUpTo, List.mem_filter, List.mem_range, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hn, ⟨⟨a, _, b, _, ⟨ha,hb⟩, hab⟩, c, _, z, _, ⟨hc,hz⟩, hcz⟩⟩
      exact ⟨hn,a,b,c,z,ha,hb,hc,hz,hab,hcz⟩
    · rintro ⟨hn,a,b,c,z,ha,hb,hc,hz,hab,hcz⟩
      have ha' : a ≤ a^5 := Nat.le_self_pow (by decide) a
      have hb' : b ≤ b^3 := Nat.le_self_pow (by decide) b
      have hc' : c ≤ c^z := Nat.le_self_pow (by omega) c
      have h2 : 2 ≤ c := by
        by_contra! h
        have : c = 1 := by omega
        simp [this] at hcz
        omega
      have hz' : z ≤ c^z := (Nat.lt_pow_self h2).le
      exact ⟨hn, ⟨a,by omega,b,by omega,⟨ha,hb⟩,hab⟩, c,by omega,z,by omega,⟨hc,hz⟩,hcz⟩
  refine ⟨spec, ?_⟩
  intro N
  let t := N+1
  refine ⟨65536*t^60, ?_, (spec _ _).2 ⟨le_rfl, 8*t^12,32*t^20,16*t^15,4,by positivity,by positivity,by positivity,by decide,?_,?_⟩⟩
  · have h := Nat.le_self_pow (by decide : 60 ≠ 0) t
    dsimp [t] at *
    omega
  · ring
  · ring
